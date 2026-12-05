/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Topology.MetricSpace.PiNat

import Mathlib.Data.Int.Interval

/-!
# Explicit Topologically Strongly Mixing Minimal Subshift

This module constructs under standard Lean axioms an explicit infinite compact metric dynamical
system `(Dynamics.WeissMixingSpace, Dynamics.weissShift)` that is simultaneously minimal and
two-sided topologically strongly mixing, via Weiss's contiguous-length block-padding subshift.

## Main definitions

- `Dynamics.padBlocks`: Frobenius contiguous-length block padding concatenating words from
  `{B i | i < L}` (`(B i).length = L + i`) to achieve any prescribed total length `m ≥ L`.
- `Dynamics.weissStage`, `Dynamics.weissWord`, `Dynamics.weissLen`, `Dynamics.weissBlock`:
  recursive Weiss stage triples $(W_k, L_k, B_k)$.
- `Dynamics.IsWeissFactor`, `Dynamics.weissSet`, `Dynamics.weissBaseSeq`: factor language, closed
  shift-invariant configuration locus in `ℤ → Bool`, and explicit canonical bi-infinite witness.
- `Dynamics.WeissMixingSpace`, `Dynamics.WeissMixingSpace.basePoint`, `Dynamics.weissShift`:
  compact, totally disconnected, infinite metric subshift space and its two-sided shift
  homeomorphism.

## Main results

- `Dynamics.padBlocks_length`, `Dynamics.exists_flatten_padBlocks`: exact length and block-tiling
  decomposition of Frobenius block padding.
- `Dynamics.two_le_weissLen`, `Dynamics.weissLen_strictMono`, `Dynamics.weissBlock_length`,
  `Dynamics.weissWord_isPrefix_weissBlock`, `Dynamics.weissWord_isPrefix_of_le`,
  `Dynamics.weissWord_isInfix_of_isWeissFactor`: stage invariants, stabilizing prefixes/suffixes,
  and uniform syndeticity of Weiss words in long factors.
- `Dynamics.exists_double_weissWord_prefix_drop`: two-occurrence exact-distance lemma realizing
  every separation `t ≥ weissLen k` between occurrences of `weissWord k` inside a later
  `weissWord m`.
- `Dynamics.isClosed_weissSet`, `Dynamics.weissBaseSeq_mem_weissSet`,
  `Dynamics.isClosedEmbedding_weissMixingSpace_toSeq`: closedness, nonemptiness, compactness, and
  total disconnectedness of `Dynamics.WeissMixingSpace`.
- `Dynamics.dense_forwardOrbit_weissShift`, `Dynamics.dense_orbit_weissShift`,
  `Dynamics.instIsMinimalZPowersWeissShift`, `Dynamics.isMinimalSubset_univ_weissShift`,
  `Dynamics.finite_compl_hitting_weissShift`, `Dynamics.isTopologicallyMixing_weissShift`,
  `Dynamics.IsTopologicallyMixing.infinite`: minimality, two-sided topological strong mixing, and
  infiniteness.

## References

- Karl Petersen, *A Topologically Strongly Mixing Symbolic Minimal Set*, Transactions of the
  American Mathematical Society 148(2) (1970), 603–612, doi:10.1090/s0002-9947-1970-0259884-8.
- Benjamin Weiss, *Subshifts of finite type and sofic systems*, Monatshefte für Mathematik 77(5)
  (1973), 462–474, doi:10.1007/bf01295322.
- Frederik Michel Dekking and Michaël Keane, *Mixing properties of substitutions*, Probability
  Theory and Related Fields 42(1) (1978), 23–33, doi:10.1007/bf00534205.
- Hillel Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton
  University Press, 1981, doi:10.1515/9781400855162.
- Douglas Lind and Brian H. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge
  University Press, 1995, doi:10.1017/9781108899727.

## Tags

symbolic dynamics, subshift, minimal dynamical system, topologically strongly mixing, Weiss subshift
-/

public section

namespace Dynamics

open Set Function Filter Topology

/-! ### 1. List Slice Helpers and Frobenius Contiguous-Length Block Padding -/

section BlockPadding

private lemma drop_append_add_length {α : Type*} (l₁ l₂ : List α) (k : ℕ) :
    (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k := by
  induction l₁ with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_right_comm]

private lemma isPrefix_drop_trans {α : Type*} {u w z : List α} {i j : ℕ}
    (hu : u <+: w.drop i) (hw : w <+: z.drop j) : u <+: z.drop (j + i) := by
  rcases hw with ⟨rest, hrest⟩
  rw [show z.drop (j + i) = (w ++ rest).drop i by rw [← List.drop_drop, hrest]]
  by_cases hi : i ≤ w.length
  · rw [List.drop_append_of_le_length hi]; exact hu.trans (List.prefix_append _ _)
  · rw [List.drop_eq_nil_of_le (by omega), List.prefix_nil] at hu; subst hu; exact List.nil_prefix

private lemma isInfix_iff_exists_isPrefix_drop {α : Type*} {u w : List α} :
    u <:+: w ↔ ∃ i : ℕ, u <+: w.drop i :=
  ⟨fun ⟨s, t, hst⟩ ↦ ⟨s.length, t, by
      simpa only [List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length,
        List.nil_append] using congrArg (List.drop s.length) hst⟩,
    fun ⟨i, r, hr⟩ ↦ ⟨w.take i, r, by rw [List.append_assoc, hr, List.take_append_drop]⟩⟩

private lemma add_lt_length_of_isPrefix_drop {α : Type*} {u w : List α} {i j : ℕ}
    (hu : u <+: w.drop i) (hj : j < u.length) : i + j < w.length := by
  have hle := hu.length_le; rw [List.length_drop] at hle; omega

private lemma getElem_of_isPrefix_drop {α : Type*} {u w : List α} {i j : ℕ}
    (hu : u <+: w.drop i) (hj : j < u.length) :
    u[j]'hj = w[i + j]'(add_lt_length_of_isPrefix_drop hu hj) := by
  rcases hu with ⟨r, hr⟩
  have h1 : u[j]'hj = (u ++ r)[j]'(by rw [List.length_append]; omega) :=
    (List.getElem_append_left hj).symm
  have h2 : (u ++ r)[j]'(by rw [List.length_append]; omega) =
      (w.drop i)[j]'(by rw [← hr, List.length_append]; omega) := by simp only [hr]
  rw [h1, h2, List.getElem_drop]

private lemma replicate_flatten_length {α : Type*} (R : ℕ) (w : List α) :
    (List.replicate R w).flatten.length = R * w.length := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

private lemma isPrefix_drop_replicate_flatten {α : Type*} {R a : ℕ} (ha : a < R)
    (w rest : List α) : w <+: ((List.replicate R w).flatten ++ rest).drop (a * w.length) := by
  induction a generalizing R with
  | zero =>
    rcases R with _ | R'; · omega
    simp only [Nat.zero_mul, List.drop_zero, List.replicate_succ, List.flatten_cons,
      List.append_assoc]
    exact List.prefix_append _ _
  | succ a ih =>
    rcases R with _ | R'; · omega
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (a * w.length) w.length, drop_append_add_length]
    exact ih (by omega)

private lemma isInfix_flatMap_of_mem {α β : Type*} {x : α} {l : List α} (hx : x ∈ l)
    (f : α → List β) : f x <:+: l.flatMap f := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  exact ⟨s.flatMap f, t.flatMap f, by simp [List.append_assoc]⟩

private lemma isInfix_of_flatten_tiles {W : List Bool} {L : ℕ} (hL : 2 ≤ L) (hW : W.length ≤ L)
    {T : List (List Bool)} (hT : ∀ u ∈ T, u.length < 2 * L ∧ W <+: u) {v : List Bool}
    (hv : v <:+: T.flatten) (hv_len : 3 * L ≤ v.length) : W <:+: v := by
  induction T generalizing v with
  | nil =>
    rcases hv with ⟨s, t, hst⟩
    have hl := congrArg List.length hst
    simp only [List.flatten_nil, List.length_nil, List.length_append] at hl; omega
  | cons w rest ih =>
    have hw := hT w List.mem_cons_self
    rcases hv with ⟨s, t, hst⟩; rw [List.flatten_cons] at hst
    by_cases hs : w.length ≤ s.length
    · refine ih (fun u hu ↦ hT u (List.mem_cons_of_mem _ hu)) ⟨s.drop w.length, t, ?_⟩ hv_len
      have hd := congrArg (List.drop w.length) hst
      rwa [List.append_assoc, List.drop_append_of_le_length hs,
        List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
        ← List.append_assoc] at hd
    · push Not at hs
      let p : List Bool := w.drop s.length
      have hp_len : p.length = w.length - s.length := List.length_drop
      rcases rest with _ | ⟨w₂, rest'⟩
      · have hl := congrArg List.length hst
        simp only [List.flatten_nil, List.append_nil, List.length_append] at hl; omega
      · obtain ⟨q, hq⟩ := (hT w₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        have hw_eq : s ++ p = w := by
          have ht := congrArg (List.take s.length) hst
          rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length,
            List.take_append_of_le_length hs.le] at ht
          simpa only [p, ht.symm] using List.take_append_drop s.length w
        have hst' : s ++ (v ++ t) = s ++ (p ++ W ++ (q ++ rest'.flatten)) := by
          calc s ++ (v ++ t) = w ++ (w₂ :: rest').flatten := by rw [← List.append_assoc, hst]
            _ = (s ++ p) ++ (W ++ q ++ rest'.flatten) := by rw [hw_eq, List.flatten_cons, hq]
            _ = s ++ (p ++ W ++ (q ++ rest'.flatten)) := by simp only [List.append_assoc]
        have hvt : v ++ t = p ++ W ++ (q ++ rest'.flatten) := List.append_cancel_left hst'
        have hv_take : (p ++ W).length ≤ v.length := by rw [List.length_append]; omega
        have hpref := congrArg (List.take (p ++ W).length) hvt
        rw [List.take_append_of_le_length hv_take, List.take_append_of_le_length le_rfl,
          List.take_length] at hpref
        exact ⟨p, v.drop (p ++ W).length, by
          conv_rhs => rw [← List.take_append_drop (p ++ W).length v, hpref]⟩

/-- Frobenius contiguous-length block-padding word: given `L ≥ 2` and blocks `B : ℕ → List α`
of lengths `(B i).length = L + i` (`i < L`), `padBlocks L B m` concatenates blocks from
`{B i | i < L}` to form a word of exact length `m` for every `m ≥ L`. -/
@[expose]
def padBlocks {α : Type*} (L : ℕ) (B : ℕ → List α) (m : ℕ) : List α :=
  if L ≤ 1 then []
  else if m < 2 * L then B (m - L)
  else if m < 3 * L then B 0 ++ B (m - 2 * L)
  else B 0 ++ padBlocks L B (m - L)
termination_by m
decreasing_by omega

/-- Definitional unfolding of `Dynamics.padBlocks`. -/
theorem padBlocks_def {α : Type*} (L : ℕ) (B : ℕ → List α) (m : ℕ) :
    padBlocks L B m = if L ≤ 1 then [] else if m < 2 * L then B (m - L)
      else if m < 3 * L then B 0 ++ B (m - 2 * L) else B 0 ++ padBlocks L B (m - L) := by
  rw [padBlocks]

/-- At the base length `m = L`, `padBlocks L B L` reduces to `B 0`. -/
@[simp, grind =]
theorem padBlocks_self {α : Type*} {L : ℕ} (hL : 2 ≤ L) (B : ℕ → List α) :
    padBlocks L B L = B 0 := by
  rw [padBlocks_def, ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self]

/-- Exact length `(padBlocks L B m).length = m` for `2 ≤ L`, `L ≤ m`, and
`(B i).length = L + i` (`i < L`). -/
theorem padBlocks_length {α : Type*} {L : ℕ} (hL : 2 ≤ L) {B : ℕ → List α}
    (hB : ∀ i < L, (B i).length = L + i) {m : ℕ} (hm : L ≤ m) :
    (padBlocks L B m).length = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [padBlocks_def, ite_eq_right (by omega)]
    split_ifs with h2 h3
    · rw [hB (m - L) (by omega)]; omega
    · rw [List.length_append, hB 0 (by omega), hB (m - 2 * L) (by omega)]; omega
    · rw [List.length_append, hB 0 (by omega), ih (m - L) (by omega) (by omega)]; omega

/-- Every `padBlocks L B m` (`2 ≤ L`, `L ≤ m`) is the `.flatten` of a nonempty list of blocks
drawn from `{B i | i < L}`. -/
theorem exists_flatten_padBlocks {α : Type*} {L : ℕ} (hL : 2 ≤ L) (B : ℕ → List α) {m : ℕ}
    (hm : L ≤ m) :
    ∃ T : List (List α), T ≠ [] ∧ (∀ u ∈ T, ∃ i < L, u = B i) ∧ T.flatten = padBlocks L B m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [padBlocks_def, ite_eq_right (by omega)]
    split_ifs with h2 h3
    · exact ⟨[B (m - L)], List.cons_ne_nil _ _, fun _ hu ↦
        ⟨m - L, by omega, List.mem_singleton.mp hu⟩, List.append_nil _⟩
    · refine ⟨[B 0, B (m - 2 * L)], List.cons_ne_nil _ _, fun u hu ↦ ?_, by simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      exact hu.elim (fun h ↦ ⟨0, by omega, h⟩) (fun h ↦ ⟨m - 2 * L, by omega, h⟩)
    · obtain ⟨T', _, hT'_mem, hT'_eq⟩ := ih (m - L) (by omega) (by omega)
      refine ⟨B 0 :: T', List.cons_ne_nil _ _, fun u hu ↦ ?_, by rw [List.flatten_cons, hT'_eq]⟩
      exact (List.mem_cons.mp hu).elim (fun h ↦ ⟨0, by omega, h⟩) (hT'_mem u)

end BlockPadding

/-! ### 2. Recursive Weiss Stage Words, Block Invariants, and Two-Occurrence Exact Distance -/

section StageWords

/-- Recursive Weiss stage triple `(W_k, L_k, B_k)` consisting of the stage-`k` word, base block
length, and contiguous-length block family. -/
@[expose]
def weissStage : ℕ → List Bool × ℕ × (ℕ → List Bool)
  | 0 => ([false, true], 2, fun i ↦ match i with
      | 0 => [false, true]
      | 1 => [false, true, true]
      | _ => [])
  | k + 1 =>
    let (_, L, B) := weissStage k
    let raw := (List.range L).flatMap (fun i ↦ B i ++ B 0)
    let S := raw ++ padBlocks L B (2 * L - raw.length % L)
    let W' := S ++ (List.replicate (S.length / L + 2) (B 0)).flatten
    (W', W'.length + L, fun j ↦ W' ++ padBlocks L B (L + j))

/-- The stage-`k` Weiss word $W_k \in \{0, 1\}^*$. -/
@[expose]
def weissWord (k : ℕ) : List Bool := (weissStage k).1

/-- Stage-`0` Weiss word $W_0 = 01$. -/
@[simp, grind =] theorem weissWord_zero : weissWord 0 = [false, true] := rfl

/-- The stage-`k` Weiss base block length $L_k \ge 2$. -/
@[expose]
def weissLen (k : ℕ) : ℕ := (weissStage k).2.1

/-- Stage-`0` Weiss base block length $L_0 = 2$. -/
@[simp, grind =] theorem weissLen_zero : weissLen 0 = 2 := rfl

/-- The stage-`k` Weiss block family $B_k : \mathbb{N} \to \{0, 1\}^*$. -/
@[expose]
def weissBlock (k : ℕ) : ℕ → List Bool := (weissStage k).2.2

/-- Stage-`0` initial Weiss block $B_0(0) = 01$. -/
@[simp, grind =] theorem weissBlock_zero_zero : weissBlock 0 0 = [false, true] := rfl

/-- Stage-`0` second Weiss block $B_0(1) = 011$. -/
@[simp, grind =] theorem weissBlock_zero_one : weissBlock 0 1 = [false, true, true] := rfl

private def weissRawSweep (k : ℕ) : List Bool :=
  (List.range (weissLen k)).flatMap (fun i ↦ weissBlock k i ++ weissBlock k 0)

private def weissSweep (k : ℕ) : List Bool :=
  weissRawSweep k ++ padBlocks (weissLen k) (weissBlock k)
    (2 * weissLen k - (weissRawSweep k).length % weissLen k)

private def weissMult (k : ℕ) : ℕ := (weissSweep k).length / weissLen k

private def weissRep (k : ℕ) : ℕ := weissMult k + 2

private lemma weissWord_succ (k : ℕ) : weissWord (k + 1) =
    weissSweep k ++ (List.replicate (weissRep k) (weissBlock k 0)).flatten := rfl

private lemma weissLen_succ (k : ℕ) :
    weissLen (k + 1) = (weissWord (k + 1)).length + weissLen k := rfl

private lemma weissBlock_succ (k j : ℕ) : weissBlock (k + 1) j =
    weissWord (k + 1) ++ padBlocks (weissLen k) (weissBlock k) (weissLen k + j) := rfl

private lemma weissStage_invariants (k : ℕ) :
    2 ≤ weissLen k ∧ (∀ i < weissLen k, (weissBlock k i).length = weissLen k + i) ∧
      (∀ i < weissLen k, weissWord k <+: weissBlock k i) := by
  induction k with
  | zero =>
    rw [weissLen_zero]; refine ⟨le_rfl, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases i with _ | ⟨_ | i⟩ <;> first | rfl | omega
    · rcases i with _ | ⟨_ | i⟩; · exact List.prefix_refl _
      · exact ⟨[true], rfl⟩
      · omega
  | succ k ih =>
    obtain ⟨hL, hBlen, _⟩ := ih; have hWL := weissLen_succ k
    refine ⟨by omega, fun j _ ↦ ?_, fun _ _ ↦ List.prefix_append _ _⟩
    rw [weissBlock_succ, List.length_append,
      padBlocks_length hL hBlen (Nat.le_add_right (weissLen k) j), hWL, Nat.add_assoc]

/-- Every stage base length satisfies `2 ≤ weissLen k`. -/
theorem two_le_weissLen (k : ℕ) : 2 ≤ weissLen k := (weissStage_invariants k).1

/-- For every `i < weissLen k`, `(weissBlock k i).length = weissLen k + i`. -/
theorem weissBlock_length {k i : ℕ} (hi : i < weissLen k) :
    (weissBlock k i).length = weissLen k + i := (weissStage_invariants k).2.1 i hi

/-- At index `0`, the stage-`k` block `weissBlock k 0` has exact length `weissLen k`. -/
@[simp, grind =] theorem weissBlock_zero_length (k : ℕ) : (weissBlock k 0).length = weissLen k := by
  simpa using weissBlock_length (k := k) (i := 0) (by have := two_le_weissLen k; omega)

/-- For every `i < weissLen k`, `weissWord k` is a prefix of `weissBlock k i`. -/
theorem weissWord_isPrefix_weissBlock {k i : ℕ} (hi : i < weissLen k) :
    weissWord k <+: weissBlock k i := (weissStage_invariants k).2.2 i hi

/-- At index `0`, `weissWord k` is a prefix of `weissBlock k 0`. -/
theorem weissWord_isPrefix_weissBlock_zero (k : ℕ) : weissWord k <+: weissBlock k 0 :=
  weissWord_isPrefix_weissBlock (by have := two_le_weissLen k; omega)

/-- Every `weissWord k` has length at most `weissLen k`. -/
theorem weissWord_length_le_weissLen (k : ℕ) : (weissWord k).length ≤ weissLen k := by
  simpa [weissBlock_zero_length] using (weissWord_isPrefix_weissBlock_zero k).length_le

private lemma weissSweep_length (k : ℕ) :
    (weissSweep k).length = weissMult k * weissLen k ∧ 2 ≤ weissMult k := by
  have hL := two_le_weissLen k; dsimp only [weissMult, weissSweep]; set raw := weissRawSweep k
  have hmod : raw.length % weissLen k < weissLen k := Nat.mod_lt _ (by omega)
  have hlen : (raw ++ padBlocks (weissLen k) (weissBlock k)
      (2 * weissLen k - raw.length % weissLen k)).length =
      (raw.length / weissLen k + 2) * weissLen k := by
    rw [List.length_append, padBlocks_length hL (fun _ hi ↦ weissBlock_length hi) (by omega),
      Nat.add_mul, Nat.mul_comm (raw.length / weissLen k) (weissLen k)]
    have hdiv := Nat.div_add_mod raw.length (weissLen k); omega
  rw [hlen, Nat.mul_div_cancel _ (by omega)]
  exact ⟨rfl, Nat.le_add_left 2 (raw.length / weissLen k)⟩

private lemma weissWord_succ_length (k : ℕ) :
    (weissWord (k + 1)).length = (weissMult k + weissRep k) * weissLen k := by
  rw [weissWord_succ, List.length_append, (weissSweep_length k).1, replicate_flatten_length,
    weissBlock_zero_length, Nat.add_mul]

private lemma weissLen_succ_eq_mul (k : ℕ) :
    weissLen (k + 1) = (weissMult k + weissRep k + 1) * weissLen k := by
  rw [weissLen_succ, weissWord_succ_length]; ring

/-- Every `weissWord k` has length at least `2`. -/
theorem two_le_weissWord_length (k : ℕ) : 2 ≤ (weissWord k).length := by
  cases k with
  | zero => simp
  | succ k =>
    rw [weissWord_succ_length]; have := two_le_weissLen k; have := (weissSweep_length k).2
    nlinarith

/-- Strict monotonicity of `k ↦ weissLen k`. -/
theorem weissLen_strictMono : StrictMono weissLen :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [weissLen_succ]; have := two_le_weissWord_length (k + 1); omega

/-- Linear lower bound `k + 2 ≤ weissLen k`. -/
theorem add_two_le_weissLen (k : ℕ) : k + 2 ≤ weissLen k := by
  induction k with
  | zero => simp
  | succ k ih => have : weissLen k < weissLen (k + 1) := weissLen_strictMono (by omega); omega

/-- `weissBlock k 0 ++ weissBlock k 0` is a prefix of `weissWord (k + 1)`. -/
theorem weissBlock_zero_append_isPrefix_weissWord_succ (k : ℕ) :
    weissBlock k 0 ++ weissBlock k 0 <+: weissWord (k + 1) := by
  have hL := two_le_weissLen k
  obtain ⟨m, hm⟩ : ∃ m, weissLen k = m + 1 := ⟨weissLen k - 1, by omega⟩
  have hsweep : weissBlock k 0 ++ weissBlock k 0 <+: weissSweep k := by
    dsimp only [weissSweep, weissRawSweep]
    rw [hm, List.range_succ_eq_map, List.flatMap_cons, List.append_assoc]
    exact List.prefix_append _ _
  exact hsweep.trans (by rw [weissWord_succ]; exact List.prefix_append _ _)

/-- `weissBlock k 0` is a prefix of `weissBlock (k + 1) 0`. -/
theorem weissBlock_zero_isPrefix_succ (k : ℕ) : weissBlock k 0 <+: weissBlock (k + 1) 0 :=
  ((List.prefix_append _ _).trans (weissBlock_zero_append_isPrefix_weissWord_succ k)).trans
    (weissWord_isPrefix_weissBlock_zero (k + 1))

/-- `weissBlock k 0` is a suffix of `weissBlock (k + 1) 0`. -/
theorem weissBlock_zero_isSuffix_succ (k : ℕ) : weissBlock k 0 <:+ weissBlock (k + 1) 0 := by
  rw [weissBlock_succ, Nat.add_zero (weissLen k), padBlocks_self (two_le_weissLen k)]
  exact List.suffix_append _ _

/-- `weissWord k` is a prefix of `weissWord (k + 1)`. -/
theorem weissWord_isPrefix_succ (k : ℕ) : weissWord k <+: weissWord (k + 1) :=
  (weissWord_isPrefix_weissBlock_zero k).trans
    ((List.prefix_append _ _).trans (weissBlock_zero_append_isPrefix_weissWord_succ k))

/-- `weissWord k` is a prefix of `weissWord m` whenever `k ≤ m`. -/
theorem weissWord_isPrefix_of_le {k m : ℕ} (hkm : k ≤ m) : weissWord k <+: weissWord m := by
  induction m, hkm using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (weissWord_isPrefix_succ n)

private def IsStageTiled (k : ℕ) (w : List Bool) : Prop :=
  ∃ T : List (List Bool), T ≠ [] ∧ (∀ u ∈ T, ∃ i < weissLen k, u = weissBlock k i) ∧ T.flatten = w

private lemma isStageTiled_append {k : ℕ} {w₁ w₂ : List Bool}
    (h₁ : IsStageTiled k w₁) (h₂ : IsStageTiled k w₂) : IsStageTiled k (w₁ ++ w₂) := by
  obtain ⟨T₁, hT₁_ne, hT₁, rfl⟩ := h₁; obtain ⟨T₂, _, hT₂, rfl⟩ := h₂
  exact ⟨T₁ ++ T₂, List.append_ne_nil_of_left_ne_nil hT₁_ne T₂,
    fun u hu ↦ (List.mem_append.mp hu).elim (hT₁ u) (hT₂ u), List.flatten_append⟩

private lemma isStageTiled_flatten {k : ℕ} {T : List (List Bool)} (hT_ne : T ≠ [])
    (hT : ∀ u ∈ T, IsStageTiled k u) : IsStageTiled k T.flatten := by
  induction T with
  | nil => exact (hT_ne rfl).elim
  | cons u rest ih =>
    rcases rest with _ | ⟨v, rest'⟩; · simpa using hT u List.mem_cons_self
    exact isStageTiled_append (hT u List.mem_cons_self)
      (ih (List.cons_ne_nil _ _) fun w hw ↦ hT w (List.mem_cons_of_mem _ hw))

private lemma isStageTiled_weissWord_succ (k : ℕ) : IsStageTiled k (weissWord (k + 1)) := by
  have hL := two_le_weissLen k
  have hraw : IsStageTiled k (weissRawSweep k) := by
    let T_raw := (List.range (weissLen k)).flatMap (fun i ↦ [weissBlock k i, weissBlock k 0])
    refine ⟨T_raw, ?_, fun u hu ↦ ?_, ?_⟩
    · obtain ⟨m, hm⟩ : ∃ m, weissLen k = m + 1 := ⟨weissLen k - 1, by omega⟩
      simp [T_raw, hm, List.range_succ_eq_map]
    · simp only [T_raw, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      rcases hu with ⟨i, hi, rfl | rfl⟩; exacts [⟨i, hi, rfl⟩, ⟨0, by omega, rfl⟩]
    · dsimp only [T_raw, weissRawSweep]
      induction (List.range (weissLen k)) with
      | nil => simp
      | cons _ _ ih => simp [ih, List.append_assoc]
  have hmod : (weissRawSweep k).length % weissLen k < weissLen k := Nat.mod_lt _ (by omega)
  obtain ⟨T_pad, hTp_ne, hTp_mem, hTp_eq⟩ := exists_flatten_padBlocks hL (weissBlock k)
    (m := 2 * weissLen k - (weissRawSweep k).length % weissLen k) (by omega)
  rw [weissWord_succ]
  refine isStageTiled_append (isStageTiled_append hraw ⟨T_pad, hTp_ne, hTp_mem, hTp_eq⟩)
    ⟨List.replicate (weissRep k) (weissBlock k 0), List.cons_ne_nil _ _, fun u hu ↦ ?_, rfl⟩
  rw [List.eq_of_mem_replicate hu]; exact ⟨0, by omega, rfl⟩

private lemma isStageTiled_of_le {k m : ℕ} (hkm : k ≤ m) {w : List Bool}
    (hw : IsStageTiled m w) : IsStageTiled k w := by
  induction m, hkm using Nat.le_induction generalizing w with
  | base => exact hw
  | succ n _ ih =>
    obtain ⟨T, hT_ne, hT_mem, rfl⟩ := hw
    refine ih (isStageTiled_flatten hT_ne fun u hu ↦ ?_)
    obtain ⟨j, _, rfl⟩ := hT_mem u hu; rw [weissBlock_succ]
    obtain ⟨Tp, hTp_ne, hTp_mem, hTp_eq⟩ :=
      exists_flatten_padBlocks (two_le_weissLen n) (weissBlock n) (Nat.le_add_right (weissLen n) j)
    exact isStageTiled_append (isStageTiled_weissWord_succ n) ⟨Tp, hTp_ne, hTp_mem, hTp_eq⟩

private lemma isPrefix_of_isStageTiled {k : ℕ} {w : List Bool} (hw : IsStageTiled k w) :
    weissWord k <+: w := by
  obtain ⟨T, hT_ne, hT_mem, rfl⟩ := hw; rcases T with _ | ⟨u, _⟩; · exact (hT_ne rfl).elim
  obtain ⟨i, hi, rfl⟩ := hT_mem u List.mem_cons_self
  exact (weissWord_isPrefix_weissBlock hi).trans (List.prefix_append _ _)

private lemma exists_double_weissWord_step {k t : ℕ} (ht1 : weissLen k ≤ t)
    (ht2 : t ≤ weissLen (k + 1)) :
    ∃ P : ℕ, weissWord k <+: (weissWord (k + 2)).drop P ∧
      weissWord k <+: (weissWord (k + 2)).drop (P + t) := by
  -- Step 1: Decompose `t = q * L + j` with `1 ≤ q ≤ C + R + 1` and `j < L`, and locate
  -- `U = B_{k+1}(j) ++ B_{k+1}(0)` inside `W_{k+2}`.
  have hL := two_le_weissLen k
  let L := weissLen k; let C := weissMult k; let R := weissRep k; have hR_def : R = C + 2 := rfl
  let q := t / L; let j := t % L; have hj_lt : j < L := Nat.mod_lt t (by omega)
  have ht_eq : t = q * L + j := by dsimp only [q, j]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hL1_eq : weissLen (k + 1) = (C + R + 1) * L := weissLen_succ_eq_mul k
  have hq_ge : 1 ≤ q := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · rw [hq0, Nat.zero_mul, Nat.zero_add] at ht_eq
      exact absurd ht1 (by dsimp only [L] at hj_lt ht_eq; omega)
    · exact Nat.pos_of_ne_zero hq0
  have hq_le : q ≤ C + R + 1 := by
    by_contra hq_gt
    have hmul : (C + R + 2) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
    have hmul' : (C + R + 1) * L + L ≤ (C + R + 2) * L := by ring_nf; omega
    omega
  have hj_lt1 : j < weissLen (k + 1) := lt_trans hj_lt (weissLen_strictMono (by omega))
  let U := weissBlock (k + 1) j ++ weissBlock (k + 1) 0
  have hU_infix : U <:+: weissWord (k + 2) :=
    (isInfix_flatMap_of_mem (List.mem_range.mpr hj_lt1)
      (fun i ↦ weissBlock (k + 1) i ++ weissBlock (k + 1) 0)).trans
      (by rw [weissWord_succ]
          exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix)
  obtain ⟨prefIdx, hU_drop⟩ := isInfix_iff_exists_isPrefix_drop.mp hU_infix
  -- Step 2: Record occurrences of `W_k` in `U` at offsets `(C + a) * L` (`0 ≤ a ≤ R`),
  -- `(C + R + 1) * L + j`, and `(2 * C + R + 1) * L + j`.
  let S := weissSweep k; let rep := (List.replicate R (weissBlock k 0)).flatten
  let Ej := padBlocks L (weissBlock k) (L + j)
  have hS_len : S.length = C * L := (weissSweep_length k).1
  have hrep_len : rep.length = R * L := by
    dsimp only [rep, L]; rw [replicate_flatten_length, weissBlock_zero_length]
  have hB1j_len : (weissBlock (k + 1) j).length = (C + R + 1) * L + j := by
    rw [weissBlock_length hj_lt1, hL1_eq]
  have hp_occ : ∀ a ≤ R, weissWord k <+: U.drop (C * L + a * L) := fun a ha ↦ by
    have hU_exp : U = S ++ (rep ++ (Ej ++ weissBlock (k + 1) 0)) := by
      dsimp only [U, S, rep, Ej, R, L]; rw [weissBlock_succ, weissWord_succ]
      simp only [List.append_assoc]
    rw [hU_exp, ← hS_len, drop_append_add_length]
    rcases lt_or_eq_of_le ha with ha_lt | rfl
    · exact (weissWord_isPrefix_weissBlock_zero k).trans (by
        simpa only [rep, L, weissBlock_zero_length] using
          isPrefix_drop_replicate_flatten ha_lt (weissBlock k 0) (Ej ++ weissBlock (k + 1) 0))
    · rw [← hrep_len, ← Nat.add_zero rep.length, drop_append_add_length, List.drop_zero]
      obtain ⟨T_E, hTE_ne, hTE_mem, hTE_eq⟩ :=
        exists_flatten_padBlocks hL (weissBlock k) (Nat.le_add_right L j)
      exact (isPrefix_of_isStageTiled ⟨T_E, hTE_ne, hTE_mem, hTE_eq⟩).trans (List.prefix_append _ _)
  have hq0_occ : weissWord k <+: U.drop ((C + R + 1) * L + j) := by
    dsimp only [U]
    rw [← hB1j_len, ← Nat.add_zero (weissBlock (k + 1) j).length, drop_append_add_length,
      List.drop_zero]
    exact (weissWord_isPrefix_succ k).trans (weissWord_isPrefix_weissBlock_zero (k + 1))
  have hq1_occ : weissWord k <+: U.drop ((2 * C + R + 1) * L + j) := by
    have hU_exp2 : U = (weissBlock (k + 1) j ++ S) ++
        (rep ++ padBlocks L (weissBlock k) (L + 0)) := by
      dsimp only [U, S, rep, R, L]; rw [weissBlock_succ k 0, weissWord_succ]
      simp only [List.append_assoc]
    have hlen2 : (weissBlock (k + 1) j ++ S).length = (2 * C + R + 1) * L + j := by
      rw [List.length_append, hB1j_len, hS_len]; ring
    rw [hU_exp2, ← hlen2, ← Nat.add_zero (weissBlock (k + 1) j ++ S).length,
      drop_append_add_length, List.drop_zero]
    exact (weissWord_isPrefix_weissBlock_zero k).trans (by
      simpa only [rep, Nat.zero_mul, List.drop_zero] using
        isPrefix_drop_replicate_flatten (by omega : 0 < R)
          (weissBlock k 0) (padBlocks L (weissBlock k) (L + 0)))
  -- Step 3: Match `t` via the two overlapping quotient ranges `q ≤ R + 1` and `q > R + 1`.
  by_cases hq_case : q ≤ R + 1
  · let a := R + 1 - q
    have hpt : C * L + a * L + t = (C + R + 1) * L + j := by
      dsimp only [a]; rw [ht_eq]; have hsub := Nat.sub_add_cancel hq_case
      calc C * L + (R + 1 - q) * L + (q * L + j) = (C + (R + 1 - q + q)) * L + j := by ring
        _ = (C + R + 1) * L + j := by rw [hsub]; ring
    refine ⟨prefIdx + (C * L + a * L), isPrefix_drop_trans (hp_occ a (by omega)) hU_drop, ?_⟩
    rw [Nat.add_assoc, hpt]; exact isPrefix_drop_trans hq0_occ hU_drop
  · let a := C + R + 1 - q
    have hpt : C * L + a * L + t = (2 * C + R + 1) * L + j := by
      dsimp only [a]; rw [ht_eq]; have hsub := Nat.sub_add_cancel hq_le
      calc C * L + (C + R + 1 - q) * L + (q * L + j) = (C + (C + R + 1 - q + q)) * L + j := by ring
        _ = (2 * C + R + 1) * L + j := by rw [hsub]; ring
    refine ⟨prefIdx + (C * L + a * L), isPrefix_drop_trans (hp_occ a (by omega)) hU_drop, ?_⟩
    rw [Nat.add_assoc, hpt]; exact isPrefix_drop_trans hq1_occ hU_drop

private lemma exists_stage_interval {k t : ℕ} (ht : weissLen k ≤ t) :
    ∃ r ≥ k, weissLen r ≤ t ∧ t < weissLen (r + 1) := by
  suffices ∀ d : ℕ, t < weissLen (k + d) → ∃ r ≥ k, weissLen r ≤ t ∧ t < weissLen (r + 1) from
    this (t + 1) (by have := add_two_le_weissLen (k + (t + 1)); omega)
  intro d hd; induction d with
  | zero => rw [Nat.add_zero] at hd; omega
  | succ d ih =>
    exact if hlt : t < weissLen (k + d) then ih hlt
      else ⟨k + d, Nat.le_add_right k d, Nat.le_of_not_lt hlt, hd⟩

/-- **Two-occurrence exact-distance theorem**: for every stage `k : ℕ` and every integer distance
`t ≥ weissLen k`, some later Weiss word `weissWord m` contains `weissWord k` simultaneously at
two offsets `P` and `P + t`. -/
theorem exists_double_weissWord_prefix_drop {k t : ℕ} (ht : weissLen k ≤ t) :
    ∃ m P : ℕ, weissWord k <+: (weissWord m).drop P ∧
      weissWord k <+: (weissWord m).drop (P + t) := by
  obtain ⟨r, hkr, hrt1, hrt2⟩ := exists_stage_interval ht
  obtain ⟨P, hP1, hP2⟩ := exists_double_weissWord_step hrt1 hrt2.le
  have hpref := weissWord_isPrefix_of_le hkr
  exact ⟨r + 2, P, hpref.trans hP1, hpref.trans hP2⟩

end StageWords

/-! ### 3. Weiss Factor Language, Closed Configuration Locus, and Canonical Witness -/

section FactorLanguage

/-- A binary word `u : List Bool` is a Weiss factor if it occurs as a prefix of some dropped
suffix `(weissWord m).drop i` (equivalently, as a contiguous subword of some `weissWord m`). -/
@[expose]
def IsWeissFactor (u : List Bool) : Prop := ∃ m i : ℕ, u <+: (weissWord m).drop i

/-- Definitional unfolding of `Dynamics.IsWeissFactor`. -/
theorem isWeissFactor_def (u : List Bool) :
    IsWeissFactor u = (∃ m i : ℕ, u <+: (weissWord m).drop i) := rfl

/-- Characterization of `Dynamics.IsWeissFactor` via dropped suffixes of `weissWord m`. -/
theorem isWeissFactor_iff {u : List Bool} :
    IsWeissFactor u ↔ ∃ m i : ℕ, u <+: (weissWord m).drop i := Iff.rfl

/-- Contiguous-subword (`List.IsInfix`) characterization of `Dynamics.IsWeissFactor`. -/
theorem isWeissFactor_iff_exists_isInfix {u : List Bool} :
    IsWeissFactor u ↔ ∃ m : ℕ, u <:+: weissWord m := by
  simp only [isWeissFactor_iff, isInfix_iff_exists_isPrefix_drop]

/-- Every Weiss factor `v` of length `≥ 3 * weissLen k` contains `weissWord k` as a contiguous
subword (`weissWord k <:+: v`). -/
theorem weissWord_isInfix_of_isWeissFactor {k : ℕ} {v : List Bool} (hv : IsWeissFactor v)
    (hlen : 3 * weissLen k ≤ v.length) : weissWord k <:+: v := by
  obtain ⟨n, hvn⟩ := isWeissFactor_iff_exists_isInfix.mp hv; let m := max n (k + 1)
  have hvm := hvn.trans (weissWord_isPrefix_of_le (le_max_left n (k + 1))).isInfix
  have hm_eq : m - 1 + 1 = m := by dsimp only [m]; omega
  obtain ⟨T, _, hT_mem, hT_eq⟩ := hm_eq ▸ isStageTiled_of_le (k := k) (by dsimp only [m]; omega)
    (isStageTiled_weissWord_succ (m - 1))
  rw [← hT_eq] at hvm
  refine isInfix_of_flatten_tiles (two_le_weissLen k) (weissWord_length_le_weissLen k)
    (fun u hu ↦ ?_) hvm hlen
  obtain ⟨i, hi, rfl⟩ := hT_mem u hu
  exact ⟨by rw [weissBlock_length hi]; omega, weissWord_isPrefix_weissBlock hi⟩

/-- The closed shift-invariant locus of bi-infinite binary sequences whose finite contiguous words
all satisfy `Dynamics.IsWeissFactor`. -/
@[expose]
def weissSet : Set (ℤ → Bool) :=
  {x : ℤ → Bool | ∀ (a : ℤ) (n : ℕ), IsWeissFactor ((List.range n).map fun j : ℕ ↦ x (a + j))}

/-- Definitional unfolding of `Dynamics.weissSet`. -/
theorem weissSet_def : weissSet = {x : ℤ → Bool |
    ∀ (a : ℤ) (n : ℕ), IsWeissFactor ((List.range n).map fun j : ℕ ↦ x (a + j))} := rfl

/-- Membership characterization of `Dynamics.weissSet`. -/
theorem mem_weissSet_iff {x : ℤ → Bool} :
    x ∈ weissSet ↔ ∀ (a : ℤ) (n : ℕ), IsWeissFactor ((List.range n).map fun j : ℕ ↦ x (a + j)) :=
  Iff.rfl

/-- `Dynamics.weissSet` is closed in the product topology on `ℤ → Bool`. -/
theorem isClosed_weissSet : IsClosed weissSet := by
  rw [show weissSet = ⋂ (a : ℤ) (n : ℕ),
    {x : ℤ → Bool | IsWeissFactor ((List.range n).map fun j : ℕ ↦ x (a + j))} from Set.ext fun _ ↦
      by simp only [mem_weissSet_iff, mem_iInter, mem_ofPred_eq]]
  refine isClosed_iInter fun a ↦ isClosed_iInter fun n ↦ ?_
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
  let C : Set (ℤ → Bool) := ⋂ j ∈ Finset.range n, (fun y : ℤ → Bool ↦ y (a + j)) ⁻¹' {x (a + j)}
  refine ⟨C, fun y hy hfac ↦ hx ?_, (Finset.range n).finite_toSet.isOpen_biInter fun j _ ↦
      (isOpen_discrete _).preimage (continuous_apply (a + j)),
    by simp only [C, mem_iInter, mem_preimage, mem_singleton_iff, implies_true]⟩
  have hmap : (List.range n).map (fun j : ℕ ↦ y (a + j)) =
      (List.range n).map (fun j : ℕ ↦ x (a + j)) := List.map_congr_left fun j hj ↦ by
    have hj' : j ∈ Finset.range n := Finset.mem_range.mpr (List.mem_range.mp hj)
    simp only [C, mem_iInter, mem_preimage, mem_singleton_iff] at hy; exact hy j hj'
  simpa only [mem_ofPred_eq, ← hmap] using hfac

private lemma getElem_weissBlock_zero_of_le {k m j : ℕ} (hkm : k ≤ m) (hj : j < weissLen k) :
    (weissBlock k 0)[j]'(by rwa [weissBlock_zero_length]) =
      (weissBlock m 0)[j]'(by
        rw [weissBlock_zero_length]
        exact lt_of_lt_of_le hj (weissLen_strictMono.monotone hkm)) := by
  have hpref : weissBlock k 0 <+: (weissBlock m 0).drop 0 := by
    induction m, hkm using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih => exact ih.trans (weissBlock_zero_isPrefix_succ n)
  simpa only [Nat.zero_add] using getElem_of_isPrefix_drop hpref (by rwa [weissBlock_zero_length])

private lemma getElem_weissBlock_zero_sub_of_le {k m d : ℕ} (hkm : k ≤ m) (hd1 : 1 ≤ d)
    (hd : d ≤ weissLen k) :
    (weissBlock k 0)[weissLen k - d]'(by rw [weissBlock_zero_length]; omega) =
      (weissBlock m 0)[weissLen m - d]'(by
        rw [weissBlock_zero_length]; have := weissLen_strictMono.monotone hkm; omega) := by
  have hsuf : weissBlock k 0 <:+ weissBlock m 0 := by
    induction m, hkm using Nat.le_induction with
    | base => exact List.suffix_refl _
    | succ n _ ih => exact ih.trans (weissBlock_zero_isSuffix_succ n)
  rcases hsuf with ⟨p, hp⟩
  have hplen : p.length + weissLen k = weissLen m := by
    simpa only [List.length_append, weissBlock_zero_length] using congrArg List.length hp
  have hidx : weissLen m - d = p.length + (weissLen k - d) := by omega
  have hget : (weissBlock m 0)[weissLen m - d]'(by rw [weissBlock_zero_length]; omega) =
      (p ++ weissBlock k 0)[p.length + (weissLen k - d)]'(by
        rw [List.length_append, weissBlock_zero_length]; omega) := by simp only [hp, hidx]
  rw [hget, List.getElem_append_right (Nat.le_add_right p.length _)]; congr 1; omega

/-- Explicit canonical bi-infinite sequence in `Dynamics.weissSet`, pasting the stabilizing
prefixes `weissBlock k 0` on `[0, ∞)` with the stabilizing suffixes `weissBlock k 0` on
`(-∞, -1]`. -/
@[expose]
def weissBaseSeq (i : ℤ) : Bool :=
  if hi : 0 ≤ i then (weissBlock i.toNat 0)[i.toNat]'(by
    rw [weissBlock_zero_length]; have := add_two_le_weissLen i.toNat; omega)
  else (weissBlock (-i).toNat 0)[weissLen (-i).toNat - (-i).toNat]'(by
    rw [weissBlock_zero_length]; have := add_two_le_weissLen (-i).toNat; omega)

/-- Definitional unfolding of `Dynamics.weissBaseSeq`. -/
theorem weissBaseSeq_def (i : ℤ) :
    weissBaseSeq i = if hi : 0 ≤ i then (weissBlock i.toNat 0)[i.toNat]'(by
        rw [weissBlock_zero_length]; have := add_two_le_weissLen i.toNat; omega)
      else (weissBlock (-i).toNat 0)[weissLen (-i).toNat - (-i).toNat]'(by
        rw [weissBlock_zero_length]; have := add_two_le_weissLen (-i).toNat; omega) := rfl

private lemma weissBaseSeq_natCast_eq {k j : ℕ} (hj : j < weissLen k) :
    weissBaseSeq (j : ℤ) = (weissBlock k 0)[j]'(by rwa [weissBlock_zero_length]) := by
  rw [weissBaseSeq_def, dite_eq_left (Int.natCast_nonneg j)]; simp only [Int.toNat_natCast]
  exact (le_total j k).elim
    (fun hle ↦ getElem_weissBlock_zero_of_le hle (by have := add_two_le_weissLen j; omega))
    (fun hle ↦ (getElem_weissBlock_zero_of_le hle hj).symm)

private lemma weissBaseSeq_neg_natCast_eq {k d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ weissLen k) :
    weissBaseSeq (-(d : ℤ)) =
      (weissBlock k 0)[weissLen k - d]'(by rw [weissBlock_zero_length]; omega) := by
  rw [weissBaseSeq_def, dite_eq_right (by omega : ¬ (0 ≤ -(d : ℤ)))]
  have hd_eq : (- -(d : ℤ)).toNat = d := by omega
  have hcongr : (weissBlock (- -(d : ℤ)).toNat 0)[weissLen (- -(d : ℤ)).toNat -
      (- -(d : ℤ)).toNat]'(by
        rw [weissBlock_zero_length]; have := add_two_le_weissLen (- -(d : ℤ)).toNat; omega) =
      (weissBlock d 0)[weissLen d - d]'(by
        rw [weissBlock_zero_length]; have := add_two_le_weissLen d; omega) := by simp only [hd_eq]
  rw [hcongr]
  exact (le_total d k).elim
    (fun hle ↦ getElem_weissBlock_zero_sub_of_le hle hd1 (by have := add_two_le_weissLen d; omega))
    (fun hle ↦ (getElem_weissBlock_zero_sub_of_le hle hd1 hd).symm)

/-- On `[0, (weissWord k).length)`, `weissBaseSeq` coincides letter-by-letter with `weissWord k`. -/
theorem weissBaseSeq_natCast_eq_weissWord {k j : ℕ} (hj : j < (weissWord k).length) :
    weissBaseSeq (j : ℤ) = (weissWord k)[j]'hj := by
  have hpref : weissWord k <+: (weissBlock k 0).drop 0 := weissWord_isPrefix_weissBlock_zero k
  rw [weissBaseSeq_natCast_eq (lt_of_lt_of_le hj (weissWord_length_le_weissLen k))]
  simpa only [Nat.zero_add] using (getElem_of_isPrefix_drop hpref hj).symm

private lemma map_weissBaseSeq_centered (k : ℕ) :
    (List.range (2 * weissLen k)).map (fun j : ℕ ↦ weissBaseSeq (-(weissLen k : ℤ) + j)) =
      weissBlock k 0 ++ weissBlock k 0 := by
  refine List.ext_getElem (by simp; omega) fun j hj1 _ ↦ ?_
  rw [List.length_map, List.length_range] at hj1; rw [List.getElem_map, List.getElem_range]
  by_cases hj_lt : j < weissLen k
  · let d := weissLen k - j
    rw [show -(weissLen k : ℤ) + (j : ℤ) = -(d : ℤ) by dsimp only [d]; omega,
      weissBaseSeq_neg_natCast_eq (k := k) (by dsimp only [d]; omega) (by dsimp only [d]; omega),
      List.getElem_append_left (by rwa [weissBlock_zero_length])]
    congr 1; dsimp only [d]; omega
  · rw [show -(weissLen k : ℤ) + (j : ℤ) = ((j - weissLen k : ℕ) : ℤ) by omega,
      weissBaseSeq_natCast_eq (k := k) (by omega),
      List.getElem_append_right (by rw [weissBlock_zero_length]; omega)]
    congr 1; rw [weissBlock_zero_length]

/-- The explicit configuration `Dynamics.weissBaseSeq` belongs to `Dynamics.weissSet`. -/
theorem weissBaseSeq_mem_weissSet : weissBaseSeq ∈ weissSet := by
  intro a n
  let k := a.natAbs + n; have hkL : a.natAbs + n + 2 ≤ weissLen k := add_two_le_weissLen k
  let off := (a + (weissLen k : ℤ)).toNat
  have hoff_eq : -(weissLen k : ℤ) + (off : ℤ) = a := by dsimp only [off]; omega
  have hoff_le : off + n ≤ 2 * weissLen k := by dsimp only [off]; omega
  have hsub : (List.range n).map (fun j : ℕ ↦ weissBaseSeq (a + j)) <+:
      ((List.range (2 * weissLen k)).map
        (fun j : ℕ ↦ weissBaseSeq (-(weissLen k : ℤ) + j))).drop off := by
    refine ⟨(List.range (2 * weissLen k - (off + n))).map
      (fun j : ℕ ↦ weissBaseSeq (a + (n : ℤ) + j)),
      List.ext_getElem (by simp; omega) fun j hj1 _ ↦ ?_⟩
    rw [List.getElem_drop, List.getElem_map, List.getElem_range]
    by_cases hjn : j < n
    · rw [List.getElem_append_left (by simp [hjn]), List.getElem_map, List.getElem_range]
      congr 1; omega
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
      congr 1; simp only [List.length_map, List.length_range]; omega
  rw [map_weissBaseSeq_centered] at hsub
  have hpref : weissBlock k 0 ++ weissBlock k 0 <+: (weissWord (k + 1)).drop 0 :=
    weissBlock_zero_append_isPrefix_weissWord_succ k
  exact ⟨k + 1, off, by simpa only [Nat.zero_add] using isPrefix_drop_trans hsub hpref⟩

end FactorLanguage

/-! ### 4. The Subshift Space `WeissMixingSpace`, Shift Homeomorphism, Minimality, and Mixing -/

section MixingSubshift

/-- The two-sided Weiss block subshift space of bi-infinite binary sequences whose finite
contiguous factors all satisfy `Dynamics.IsWeissFactor`. -/
@[ext]
structure WeissMixingSpace : Type where
  /-- The underlying bi-infinite binary sequence `ℤ → Bool`. -/
  toSeq : ℤ → Bool
  /-- Every finite contiguous factor of `toSeq` belongs to `IsWeissFactor`. -/
  mem_weissSet' : toSeq ∈ weissSet

namespace WeissMixingSpace

/-- Configurations in `WeissMixingSpace` coerce directly to functions `ℤ → Bool`. -/
instance : FunLike WeissMixingSpace ℤ Bool where
  coe := WeissMixingSpace.toSeq
  coe_injective _ _ h := WeissMixingSpace.ext h

/-- Function coercion of a constructed point `WeissMixingSpace.mk x hx` recovers `x`. -/
@[simp, grind =]
theorem coe_mk (x : ℤ → Bool) (hx : x ∈ weissSet) : ⇑(WeissMixingSpace.mk x hx) = x := rfl

/-- The underlying sequence field `x.toSeq` coincides with the function coercion `⇑x`. -/
@[simp, grind =] theorem toSeq_eq_coe (x : WeissMixingSpace) : x.toSeq = ⇑x := rfl

/-- Every point `x : WeissMixingSpace` belongs to `Dynamics.weissSet`. -/
theorem mem_weissSet (x : WeissMixingSpace) : (x : ℤ → Bool) ∈ weissSet := x.mem_weissSet'

/-- Canonical point in `Dynamics.WeissMixingSpace` wrapped from `Dynamics.weissBaseSeq`. -/
@[expose]
def basePoint : WeissMixingSpace := ⟨weissBaseSeq, weissBaseSeq_mem_weissSet⟩

/-- Coercion of `WeissMixingSpace.basePoint` to `ℤ → Bool` is `Dynamics.weissBaseSeq`. -/
@[simp, grind =] theorem coe_basePoint : (basePoint : ℤ → Bool) = weissBaseSeq := rfl

instance : Inhabited WeissMixingSpace := ⟨basePoint⟩

end WeissMixingSpace

/-- Compact metric space structure on `Dynamics.WeissMixingSpace`, pulled back from the Cantor
combinatorial metric `PiNat.metricSpace` on `ℕ → Bool` along `Equiv.intEquivNat`. -/
noncomputable instance : MetricSpace WeissMixingSpace :=
  MetricSpace.induced (fun (x : WeissMixingSpace) (n : ℕ) ↦ x (Equiv.intEquivNat.symm n))
    (fun _ _ hxy ↦ WeissMixingSpace.ext <| funext fun i ↦ by
      simpa only [WeissMixingSpace.toSeq_eq_coe, Equiv.symm_apply_apply] using
        congrFun hxy (Equiv.intEquivNat i)) PiNat.metricSpace

/-- The forgetful map `WeissMixingSpace.toSeq : WeissMixingSpace → (ℤ → Bool)` is topological
inducing. -/
theorem isInducing_weissMixingSpace_toSeq : Topology.IsInducing WeissMixingSpace.toSeq := by
  let enc : WeissMixingSpace → (ℕ → Bool) := fun x n ↦ x (Equiv.intEquivNat.symm n)
  let h : (ℤ → Bool) ≃ₜ (ℕ → Bool) := Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) Equiv.intEquivNat
  have hcomp : h ∘ WeissMixingSpace.toSeq = enc := by
    ext x n; simp [h, enc, Homeomorph.piCongrLeft, Equiv.piCongrLeft]
  have hind_enc : Topology.IsInducing enc :=
    ⟨TopologicalSpace.ext_iff.mpr fun s ↦ by rw [Metric.isOpen_iff]⟩
  rw [← hcomp] at hind_enc; exact h.isInducing.of_comp_iff.mp hind_enc

/-- The forgetful map `WeissMixingSpace.toSeq : WeissMixingSpace → (ℤ → Bool)` is a closed
topological embedding. -/
theorem isClosedEmbedding_weissMixingSpace_toSeq :
    Topology.IsClosedEmbedding WeissMixingSpace.toSeq := by
  refine ⟨⟨isInducing_weissMixingSpace_toSeq, fun _ _ ↦ WeissMixingSpace.ext⟩, ?_⟩
  rw [show Set.range WeissMixingSpace.toSeq = weissSet from Set.ext fun x ↦
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.mem_weissSet', fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩]
  exact isClosed_weissSet

/-- `Dynamics.WeissMixingSpace` is a compact space. -/
instance : CompactSpace WeissMixingSpace := isClosedEmbedding_weissMixingSpace_toSeq.compactSpace

/-- `Dynamics.WeissMixingSpace` is totally disconnected. -/
instance : TotallyDisconnectedSpace WeissMixingSpace :=
  isClosedEmbedding_weissMixingSpace_toSeq.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

private lemma exists_cylinder_subset_of_isOpen {U : Set WeissMixingSpace} (hUo : IsOpen U)
    {x : WeissMixingSpace} (hx : x ∈ U) :
    ∃ N : ℕ, ∀ z : WeissMixingSpace,
      (∀ i : ℤ, -(N : ℤ) ≤ i → i ≤ (N : ℤ) → z i = x i) → z ∈ U := by
  obtain ⟨W, hWo, rfl⟩ := isInducing_weissMixingSpace_toSeq.isOpen_iff.mp hUo
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hWo x.toSeq hx
  refine ⟨I.sup Int.natAbs, fun z hz ↦ hsub fun i hi ↦ ?_⟩
  have habs : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup hi
  rw [show z.toSeq i = x.toSeq i from hz i (by omega) (by omega)]; exact (hu i hi).2

/-- `Dynamics.weissSet` is invariant under arbitrary integer translations. -/
theorem shift_mem_weissSet {x : ℤ → Bool} (hx : x ∈ weissSet) (k : ℤ) :
    (fun i : ℤ ↦ x (i + k)) ∈ weissSet := fun a n ↦ by
  have hmap : (List.range n).map (fun j : ℕ ↦ x (a + (j : ℤ) + k)) =
      (List.range n).map (fun j : ℕ ↦ x (a + k + (j : ℤ))) :=
    List.map_congr_left fun _ _ ↦ congrArg x (by ring)
  simpa only [hmap] using hx (a + k) n

/-- The two-sided unit left-shift homeomorphism `(weissShift x) i = x (i + 1)` on
`Dynamics.WeissMixingSpace`. -/
@[expose]
def weissShift : WeissMixingSpace ≃ₜ WeissMixingSpace where
  toFun x := ⟨fun i ↦ x (i + 1), shift_mem_weissSet x.mem_weissSet 1⟩
  invFun x := ⟨fun i ↦ x (i - 1), by
    simpa only [sub_eq_add_neg] using shift_mem_weissSet x.mem_weissSet (-1)⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  continuous_toFun := isInducing_weissMixingSpace_toSeq.continuous_iff.mpr <|
    continuous_pi fun i ↦ (continuous_apply (i + 1)).comp
      isInducing_weissMixingSpace_toSeq.continuous
  continuous_invFun := isInducing_weissMixingSpace_toSeq.continuous_iff.mpr <|
    continuous_pi fun i ↦ (continuous_apply (i - 1)).comp
      isInducing_weissMixingSpace_toSeq.continuous

/-- Evaluation of the unit left shift `weissShift` at coordinate `i`. -/
@[simp, grind =] theorem weissShift_apply (x : WeissMixingSpace) (i : ℤ) :
    weissShift x i = x (i + 1) := rfl

/-- Evaluation of the inverse shift `weissShift.symm` at coordinate `i`. -/
@[simp, grind =] theorem weissShift_symm_apply (x : WeissMixingSpace) (i : ℤ) :
    weissShift.symm x i = x (i - 1) := rfl

/-- Evaluation of the `n`-th forward iterate of `weissShift` at coordinate `i`. -/
@[simp, grind =] theorem weissShift_iterate_apply (n : ℕ) (x : WeissMixingSpace) (i : ℤ) :
    ((⇑weissShift)^[n] x) i = x (i + (n : ℤ)) := by
  induction n generalizing x with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply, ih, weissShift_apply]; congr 1; omega

/-- Evaluation of the integer power `weissShift ^ m` at coordinate `i`. -/
@[simp, grind =] theorem weissShift_zpow_apply (m : ℤ) (x : WeissMixingSpace) (i : ℤ) :
    ((weissShift ^ m) x) i = x (i + m) := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ _ ih => rw [zpow_add_one, Homeomorph.mul_apply, ih, weissShift_apply]; congr 1; omega
  | pred _ ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, Homeomorph.inv_apply, ih, weissShift_symm_apply]
    congr 1; omega

/-- Natural-number iterates of `⇑weissShift` agree with nonnegative integer powers of
`weissShift`. -/
theorem weissShift_iterate_eq_zpow (n : ℕ) : (⇑weissShift)^[n] = ⇑(weissShift ^ (n : ℤ)) := by
  funext x; exact WeissMixingSpace.ext <| funext fun i ↦ by
    simp only [WeissMixingSpace.toSeq_eq_coe, weissShift_iterate_apply, weissShift_zpow_apply]

/-- `Dynamics.WeissMixingSpace` has at least two distinct configurations. -/
instance : Nontrivial WeissMixingSpace := by
  refine ⟨⟨WeissMixingSpace.basePoint, weissShift WeissMixingSpace.basePoint, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : WeissMixingSpace ↦ x 0) h
  have hb0 : WeissMixingSpace.basePoint 0 = false := by
    simpa using weissBaseSeq_natCast_eq_weissWord (k := 0) (j := 0) (by simp)
  have hb1 : weissShift WeissMixingSpace.basePoint 0 = true := by
    simpa using weissBaseSeq_natCast_eq_weissWord (k := 0) (j := 1) (by simp)
  rw [hb0, hb1] at h0; exact Bool.false_ne_true h0

/-- Every point `x : WeissMixingSpace` has a dense forward orbit under `weissShift`. -/
theorem dense_forwardOrbit_weissShift (x : WeissMixingSpace) :
    Dense (Set.range fun n : ℕ ↦ (⇑weissShift)^[n] x) := by
  rw [dense_iff_inter_open]; intro U hUo ⟨y, hy⟩
  obtain ⟨N, hcyl⟩ := exists_cylinder_subset_of_isOpen hUo hy
  let u := (List.range (2 * N + 1)).map (fun j : ℕ ↦ y (-(N : ℤ) + j))
  obtain ⟨k, hu_inf⟩ := isWeissFactor_iff_exists_isInfix.mp (y.mem_weissSet (-(N : ℤ)) (2 * N + 1))
  have hWk_inf := weissWord_isInfix_of_isWeissFactor (k := k)
    (x.mem_weissSet (N : ℤ) (3 * weissLen k)) (by simp)
  obtain ⟨d, hu_drop⟩ := isInfix_iff_exists_isPrefix_drop.mp (hu_inf.trans hWk_inf)
  refine ⟨(⇑weissShift)^[2 * N + d] x, hcyl _ fun i hi1 hi2 ↦ ?_, 2 * N + d, rfl⟩
  let j := (i + (N : ℤ)).toNat
  have hj_lt : j < u.length := by simp only [u, List.length_map, List.length_range, j]; omega
  have hget := getElem_of_isPrefix_drop hu_drop hj_lt
  simp only [u, List.getElem_map, List.getElem_range] at hget
  rw [weissShift_iterate_apply,
    show i + ((2 * N + d : ℕ) : ℤ) = (N : ℤ) + ((d + j : ℕ) : ℤ) by dsimp only [j]; omega,
    ← hget, show -(N : ℤ) + (j : ℤ) = i by dsimp only [j]; omega]

/-- Every point `x : WeissMixingSpace` has a dense two-sided `ℤ`-orbit under `weissShift`. -/
theorem dense_orbit_weissShift (x : WeissMixingSpace) :
    Dense (Set.range fun m : ℤ ↦ (weissShift ^ m) x) := by
  refine (dense_forwardOrbit_weissShift x).mono ?_
  rintro _ ⟨n, rfl⟩; exact ⟨(n : ℤ), (congrFun (weissShift_iterate_eq_zpow n) x).symm⟩

/-- The `ℤ`-action generated by `weissShift` on `WeissMixingSpace` is minimal. -/
instance instIsMinimalZPowersWeissShift :
    MulAction.IsMinimal (Subgroup.zpowers weissShift) WeissMixingSpace where
  dense_orbit x := by
    rw [show MulAction.orbit (Subgroup.zpowers weissShift) x =
        Set.range (fun m : ℤ ↦ (weissShift ^ m) x) from Set.ext fun y ↦ by
      simp only [MulAction.mem_orbit_iff, Set.mem_range, Subtype.exists, Subgroup.mem_zpowers_iff]
      exact ⟨fun ⟨_, ⟨m, rfl⟩, h⟩ ↦ ⟨m, h⟩, fun ⟨m, h⟩ ↦ ⟨weissShift ^ m, ⟨m, rfl⟩, h⟩⟩]
    exact dense_orbit_weissShift x

/-- The full space `Set.univ` is a minimal subset for `⇑weissShift`. -/
theorem isMinimalSubset_univ_weissShift :
    IsMinimalSubset (⇑weissShift) (Set.univ : Set WeissMixingSpace) :=
  (isMinimalSubset_univ_iff weissShift.continuous).mpr
    ⟨⟨WeissMixingSpace.basePoint⟩, dense_forwardOrbit_weissShift⟩

private lemma eval_zpow_basePoint_of_isPrefix_drop {r off N : ℕ} {x : WeissMixingSpace}
    (hw : ((List.range (2 * N + 1)).map fun j : ℕ ↦ x (-(N : ℤ) + j)) <+: (weissWord r).drop off)
    {i : ℤ} (hi1 : -(N : ℤ) ≤ i) (hi2 : i ≤ (N : ℤ)) :
    ((weissShift ^ ((off : ℤ) + (N : ℤ))) WeissMixingSpace.basePoint) i = x i := by
  let j := (i + (N : ℤ)).toNat
  have hj_lt : j < ((List.range (2 * N + 1)).map fun j : ℕ ↦ x (-(N : ℤ) + j)).length := by
    simp only [List.length_map, List.length_range, j]; omega
  have hidx_lt := add_lt_length_of_isPrefix_drop hw hj_lt
  have hget := getElem_of_isPrefix_drop hw hj_lt
  simp only [List.getElem_map, List.getElem_range] at hget
  rw [weissShift_zpow_apply,
    show i + ((off : ℤ) + (N : ℤ)) = ((off + j : ℕ) : ℤ) by dsimp only [j]; omega,
    WeissMixingSpace.coe_basePoint, weissBaseSeq_natCast_eq_weissWord hidx_lt, ← hget,
    show -(N : ℤ) + (j : ℤ) = i by dsimp only [j]; omega]

private lemma exists_nat_threshold_hitting_weissShift {U V : Set WeissMixingSpace}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hVo : IsOpen V) (hVne : V.Nonempty) :
    ∃ M : ℕ, ∀ n ≥ M, (U ∩ ⇑(weissShift ^ (n : ℤ)) ⁻¹' V).Nonempty := by
  obtain ⟨xU, hxU⟩ := hUne; obtain ⟨xV, hxV⟩ := hVne
  obtain ⟨N₁, hcylU⟩ := exists_cylinder_subset_of_isOpen hUo hxU
  obtain ⟨N₂, hcylV⟩ := exists_cylinder_subset_of_isOpen hVo hxV
  let N := max N₁ N₂
  obtain ⟨k₁, i₁, hu_p⟩ := xU.mem_weissSet (-(N : ℤ)) (2 * N + 1)
  obtain ⟨k₂, i₂, hv_p⟩ := xV.mem_weissSet (-(N : ℤ)) (2 * N + 1)
  let k := max k₁ k₂
  have hu : ((List.range (2 * N + 1)).map fun j : ℕ ↦ xU (-(N : ℤ) + j)) <+:
      (weissWord k).drop i₁ := by
    simpa only [Nat.zero_add] using isPrefix_drop_trans hu_p
      (show weissWord k₁ <+: (weissWord k).drop 0 from weissWord_isPrefix_of_le (le_max_left _ _))
  have hv : ((List.range (2 * N + 1)).map fun j : ℕ ↦ xV (-(N : ℤ) + j)) <+:
      (weissWord k).drop i₂ := by
    simpa only [Nat.zero_add] using isPrefix_drop_trans hv_p
      (show weissWord k₂ <+: (weissWord k).drop 0 from weissWord_isPrefix_of_le (le_max_right _ _))
  refine ⟨weissLen k + i₁ + i₂, fun n hn ↦ ?_⟩
  let t := n + i₁ - i₂
  obtain ⟨r, P, hP1, hP2⟩ := exists_double_weissWord_prefix_drop (k := k) (t := t)
    (by dsimp only [t]; omega)
  have hu_r := isPrefix_drop_trans hu hP1
  have hv_r : ((List.range (2 * N + 1)).map fun j : ℕ ↦ xV (-(N : ℤ) + j)) <+:
      (weissWord r).drop (P + i₁ + n) := by
    have hv_r' := isPrefix_drop_trans hv hP2
    rwa [show P + t + i₂ = P + i₁ + n by dsimp only [t]; omega] at hv_r'
  let z := (weissShift ^ (((P + i₁ : ℕ) : ℤ) + (N : ℤ))) WeissMixingSpace.basePoint
  refine ⟨z, hcylU z fun _ hi1 hi2 ↦ eval_zpow_basePoint_of_isPrefix_drop hu_r
      (le_trans (by simp [N]) hi1) (le_trans hi2 (by simp [N])),
    hcylV ((weissShift ^ (n : ℤ)) z) fun i hi1 hi2 ↦ ?_⟩
  have hz_shift : (weissShift ^ (n : ℤ)) z =
      (weissShift ^ (((P + i₁ + n : ℕ) : ℤ) + (N : ℤ))) WeissMixingSpace.basePoint := by
    dsimp only [z]; rw [← Homeomorph.mul_apply, ← zpow_add]
    rw [show (n : ℤ) + (((P + i₁ : ℕ) : ℤ) + (N : ℤ)) = ((P + i₁ + n : ℕ) : ℤ) + (N : ℤ) by omega]
  rw [hz_shift]
  exact eval_zpow_basePoint_of_isPrefix_drop hv_r
    (le_trans (by simp [N]) hi1) (le_trans hi2 (by simp [N]))

/-- **Two-sided topological strong mixing**: for any two nonempty open subsets `U` and `V` of
`Dynamics.WeissMixingSpace`, the set of integer times `m : ℤ` for which `U ∩ (weissShift ^ m)⁻¹(V)`
is empty is finite. -/
theorem finite_compl_hitting_weissShift {U V : Set WeissMixingSpace}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hVo : IsOpen V) (hVne : V.Nonempty) :
    {m : ℤ | (U ∩ ⇑(weissShift ^ m) ⁻¹' V).Nonempty}ᶜ.Finite := by
  obtain ⟨M₁, hM₁⟩ := exists_nat_threshold_hitting_weissShift hUo hUne hVo hVne
  obtain ⟨M₂, hM₂⟩ := exists_nat_threshold_hitting_weissShift hVo hVne hUo hUne
  let M := max M₁ M₂
  refine (Finset.Icc (-(M : ℤ)) (M : ℤ)).finite_toSet.subset fun m hm ↦ ?_
  rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hbounds; apply hm; rw [mem_ofPred_eq]
  rcases le_or_gt 0 m with hm0 | hm0
  · have hhit := hM₁ m.toNat (by dsimp only [M] at hbounds; omega)
    rwa [Int.toNat_of_nonneg hm0] at hhit
  · obtain ⟨w, hwV, hwU⟩ := hM₂ (-m).toNat (by dsimp only [M] at hbounds; omega)
    rw [Int.toNat_of_nonneg (by omega)] at hwU
    refine ⟨(weissShift ^ (-m)) w, hwU, ?_⟩
    simpa only [mem_preimage, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Homeomorph.one_apply] using hwV

/-- `(WeissMixingSpace, weissShift)` is topologically strongly mixing. -/
theorem isTopologicallyMixing_weissShift : Dynamics.IsTopologicallyMixing ⇑weissShift := by
  rw [isTopologicallyMixing_iff_preimage]; intro U V hUo hUne hVo hVne
  obtain ⟨M, hM⟩ := exists_nat_threshold_hitting_weissShift hUo hUne hVo hVne
  exact ⟨M, fun n hn ↦ by rw [weissShift_iterate_eq_zpow]; exact hM n hn⟩

/-- Every nontrivial $T_1$ topological space admitting a topologically strongly mixing self-map is
infinite. -/
theorem IsTopologicallyMixing.infinite {X : Type*} [TopologicalSpace X] [T1Space X]
    [Nontrivial X] {f : X → X} (hf : IsTopologicallyMixing f) : Infinite X := by
  rw [← not_finite_iff_infinite]; intro hfin
  have : DiscreteTopology X := Finite.instDiscreteTopology
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨N₁, hN₁⟩ := hf {x} {x} (isOpen_discrete _) (singleton_nonempty x)
    (isOpen_discrete _) (singleton_nonempty x)
  obtain ⟨N₂, hN₂⟩ := hf {x} {y} (isOpen_discrete _) (singleton_nonempty x)
    (isOpen_discrete _) (singleton_nonempty y)
  obtain ⟨_, ⟨_, rfl, rfl⟩, hx_eq⟩ := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
  obtain ⟨_, ⟨_, rfl, rfl⟩, hy_eq⟩ := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
  exact hxy ((mem_singleton_iff.mp hx_eq).symm.trans (mem_singleton_iff.mp hy_eq))

/-- `Dynamics.WeissMixingSpace` is infinite. -/
instance : Infinite WeissMixingSpace := isTopologicallyMixing_weissShift.infinite

end MixingSubshift

end Dynamics
