module

public import CslibFrontier.Foundations.Relation.RelatesWithinSteps
public import PaperLib.Computability.Complexity.STCONLogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Savitch Short-Path Directed Reachability in Polynomial Time and Sublinear Space

Simultaneous polynomial-time, sublinear-space deterministic short-path reachability for directed
graphs (`Cslib.Complexity.STCONInstance`), implementing the block-partitioned recursive Savitch
procedure of Barnes, Buss, Ruzzo, and Schieber (1998) via an explicit stack machine iterated over a
read-only graph input, proved under standard Lean axioms.

Given an `n`-vertex directed graph `I`, set recursion depth `r = ⌊√(log₂ n)⌋`, block count
`b = 2 ^ r`, and block size `q = ⌈n / b⌉` (`PaperLib.Computability.bbrsDepth`, `bbrsBlocks`,
`bbrsBlockSize`). Partitioning `{0, …, n - 1}` into `b` blocks of size `q`, the `r`-level
recursive procedure `PaperLib.Computability.blockReach` propagates length-`q` reachability
bitvectors across blocks by halving the step budget `L ≤ b = 2 ^ r` at each level and branching
across all `b` intermediate blocks. Its explicit stack simulation terminates in at most `2 n ^ 3`
logarithmic-space steps with stack size `O((r + 1) (b + q))`, yielding the simultaneous
polynomial-time and `O((r + 1) (b + q + 1))`-space short-path reachability predicate
`PaperLib.Computability.shortReach`.

## Main definitions

* `PaperLib.Computability.bitsOr`, `PaperLib.Computability.blockStep`,
  `PaperLib.Computability.blockReach`: functional specification of block-partitioned recursive
  short-path reachability.
* `PaperLib.Computability.shortReach`: deterministic short-path reachability predicate for paths
  of length at most `bbrsBlocks I.n`.

## Main results

* `PaperLib.Computability.getD_blockReach_eq_true_iff`,
  `PaperLib.Computability.shortReach_eq_true_iff`: soundness and completeness of
  `PaperLib.Computability.blockReach` and `PaperLib.Computability.shortReach` with respect to
  `Relation.RelatesWithinSteps I.Adj`.
* `PaperLib.Computability.computableInTimeAndSpace_shortReach`: simultaneous polynomial-time and
  `O((bbrsDepth I.n + 1) * (bbrsBlocks I.n + bbrsBlockSize I.n + 1) + log |q|)` work-tape space
  decidability of `PaperLib.Computability.shortReach`.

## References

* G. Barnes, J. F. Buss, W. L. Ruzzo, and B. Schieber, "A sublinear space, polynomial time
  algorithm for directed s-t connectivity", *SIAM Journal on Computing* 27 (1998), no. 5,
  1273–1282, Section 2 (`doi:10.1137/S0097539793256272`).
* W. J. Savitch, "Relationships between nondeterministic and deterministic tape complexities",
  *Journal of Computer and System Sciences* 4 (1970), no. 2, 177–192
  (`doi:10.1016/S0022-0000(70)80006-X`).
-/

public section

noncomputable section

namespace PaperLib.Computability

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### 1. Functional Specification of Block-Savitch Short-Path Reachability -/

/-- Length-`q` bitwise disjunction of two bit vectors (zero-padded beyond their lengths). -/
def bitsOr (q : ℕ) (a b : List Bool) : List Bool :=
  (List.range q).map fun o ↦ a.getD o false || b.getD o false

@[simp] theorem length_bitsOr (q : ℕ) (a b : List Bool) : (bitsOr q a b).length = q := by
  simp [bitsOr]

theorem getD_bitsOr {q o : ℕ} (ho : o < q) (a b : List Bool) :
    (bitsOr q a b).getD o false = (a.getD o false || b.getD o false) := by
  simp [bitsOr, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ho]

/-- Base step (`L = 0` or `L = 1`) propagating a length-`q` source-block bitvector `A` from
block `i` to block `j` in `I`. -/
def blockStep (I : STCONInstance) (L i j : ℕ) (A : List Bool) : List Bool :=
  let q := bbrsBlockSize I.n
  if L = 0 then
    (List.range q).map fun o ↦
      decide (i = j) && A.getD o false && decide (j * q + o < I.n)
  else
    (List.range q).map fun o₂ ↦
      decide (j * q + o₂ < I.n) &&
        (List.range q).any fun o₁ ↦
          A.getD o₁ false && decide (i * q + o₁ < I.n) &&
            (decide (i * q + o₁ = j * q + o₂) || stconEdge I (i * q + o₁) (j * q + o₂))

@[simp] theorem length_blockStep (I : STCONInstance) (L i j : ℕ) (A : List Bool) :
    (blockStep I L i j A).length = bbrsBlockSize I.n := by
  dsimp only [blockStep]
  split_ifs <;> simp

private lemma block_idx_unique {q i₁ o₁ i₂ o₂ : ℕ}
    (h₁ : o₁ < q) (h₂ : o₂ < q) (heq : i₁ * q + o₁ = i₂ * q + o₂) :
    i₁ = i₂ ∧ o₁ = o₂ := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) h₁
  have hd1 : (i₁ * q + o₁) / q = i₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt h₁, Nat.zero_add]
  have hd2 : (i₂ * q + o₂) / q = i₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt h₂, Nat.zero_add]
  have hi : i₁ = i₂ := by rw [← hd1, ← hd2, heq]
  exact ⟨hi, by subst hi; omega⟩

theorem getD_blockStep_eq_true_iff (I : STCONInstance) {L i j o₂ : ℕ} (hL : L ≤ 1)
    (ho₂ : o₂ < bbrsBlockSize I.n) (A : List Bool) :
    (blockStep I L i j A).getD o₂ false = true ↔
      ∃ (h₂ : j * bbrsBlockSize I.n + o₂ < I.n),
        ∃ o₁ < bbrsBlockSize I.n,
          A.getD o₁ false = true ∧
          ∃ (h₁ : i * bbrsBlockSize I.n + o₁ < I.n),
            Relation.RelatesWithinSteps I.Adj
              ⟨i * bbrsBlockSize I.n + o₁, h₁⟩
              ⟨j * bbrsBlockSize I.n + o₂, h₂⟩ L := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL with rfl | rfl
  · dsimp only [blockStep]
    simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ho₂,
      Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨rfl, hA⟩, h₂⟩
      refine ⟨h₂, o₂, ho₂, hA, h₂, ?_⟩
      rw [Relation.relatesWithinSteps_iff_relatesInSteps_reflGen]
      exact Relation.relatesInSteps_self _ 0
    · rintro ⟨h₂, o₁, ho₁, hA, h₁, hrel⟩
      rw [Relation.relatesWithinSteps_iff_relatesInSteps_reflGen] at hrel
      have hfin := Relation.RelatesInSteps.zero hrel
      have hval : i * bbrsBlockSize I.n + o₁ = j * bbrsBlockSize I.n + o₂ :=
        congrArg Fin.val hfin
      obtain ⟨rfl, rfl⟩ := block_idx_unique ho₁ ho₂ hval
      exact ⟨⟨rfl, hA⟩, h₂⟩
  · dsimp only [blockStep]
    simp only [one_ne_zero, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range ho₂, Option.map_some, Option.getD_some, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.or_eq_true]
    constructor
    · rintro ⟨h₂, o₁, ho₁, ⟨hA, h₁⟩, hstep⟩
      refine ⟨h₂, o₁, ho₁, hA, h₁, ?_⟩
      rw [Relation.RelatesWithinSteps.one_iff]
      rcases hstep with heq | hedge
      · have hfin : (⟨i * bbrsBlockSize I.n + o₁, h₁⟩ : Fin I.n) =
            ⟨j * bbrsBlockSize I.n + o₂, h₂⟩ := Fin.ext heq
        rw [hfin]
      · rw [stconEdge_of_lt h₁ h₂] at hedge
        exact Relation.ReflGen.single hedge
    · rintro ⟨h₂, o₁, ho₁, hA, h₁, hrel⟩
      rw [Relation.RelatesWithinSteps.one_iff] at hrel
      refine ⟨h₂, o₁, ho₁, ⟨hA, h₁⟩, ?_⟩
      generalize hv1 : (⟨i * bbrsBlockSize I.n + o₁, h₁⟩ : Fin I.n) = v₁ at hrel
      generalize hv2 : (⟨j * bbrsBlockSize I.n + o₂, h₂⟩ : Fin I.n) = v₂ at hrel
      cases hrel with
      | refl =>
        left
        exact congrArg Fin.val (hv1.trans hv2.symm)
      | single hedge =>
        right
        rw [← hv1, ← hv2] at hedge
        rw [stconEdge_of_lt h₁ h₂]
        exact hedge

/-- Recursive block-Savitch reachability: at depth `k`, propagates a length-`q` bitvector `A`
from block `i` to block `j` over paths of length at most `L` (exact when `L ≤ 2 ^ k`). -/
def blockReach (I : STCONInstance) : ℕ → ℕ → ℕ → ℕ → List Bool → List Bool
  | 0, L, i, j, A => blockStep I L i j A
  | k + 1, L, i, j, A =>
    let b := bbrsBlocks I.n
    let q := bbrsBlockSize I.n
    let L₁ := L / 2
    let L₂ := L - L₁
    (List.range b).foldl
      (fun acc c ↦ bitsOr q acc (blockReach I k L₂ c j (blockReach I k L₁ i c A)))
      (List.replicate q false)

private lemma foldl_bitsOr_length {q : ℕ} (f : ℕ → List Bool) (l : List ℕ) (init : List Bool)
    (hinit : init.length = q) :
    (l.foldl (fun acc c ↦ bitsOr q acc (f c)) init).length = q := by
  induction l generalizing init with
  | nil => exact hinit
  | cons c cs ih => exact ih _ (length_bitsOr q _ _)

private lemma foldl_bitsOr_getD {q o : ℕ} (ho : o < q) (f : ℕ → List Bool) (l : List ℕ)
    (init : List Bool) :
    (l.foldl (fun acc c ↦ bitsOr q acc (f c)) init).getD o false = true ↔
      init.getD o false = true ∨ ∃ c ∈ l, (f c).getD o false = true := by
  induction l generalizing init with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, getD_bitsOr ho, Bool.or_eq_true]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem length_blockReach (I : STCONInstance) (k L i j : ℕ) (A : List Bool) :
    (blockReach I k L i j A).length = bbrsBlockSize I.n := by
  cases k with
  | zero => exact length_blockStep I L i j A
  | succ k => exact foldl_bitsOr_length _ _ _ List.length_replicate

theorem getD_blockReach_eq_true_iff (I : STCONInstance) :
    ∀ (k L i j : ℕ) (A : List Bool) {o₂ : ℕ},
      L ≤ 2 ^ k → o₂ < bbrsBlockSize I.n →
      ((blockReach I k L i j A).getD o₂ false = true ↔
        ∃ (h₂ : j * bbrsBlockSize I.n + o₂ < I.n),
          ∃ o₁ < bbrsBlockSize I.n,
            A.getD o₁ false = true ∧
            ∃ (h₁ : i * bbrsBlockSize I.n + o₁ < I.n),
              Relation.RelatesWithinSteps I.Adj
                ⟨i * bbrsBlockSize I.n + o₁, h₁⟩
                ⟨j * bbrsBlockSize I.n + o₂, h₂⟩ L)
  | 0, L, i, j, A, o₂, hL, ho₂ => getD_blockStep_eq_true_iff I hL ho₂ A
  | k + 1, L, i, j, A, o₂, hL, ho₂ => by
    set b := bbrsBlocks I.n
    set q := bbrsBlockSize I.n
    set L₁ := L / 2
    set L₂ := L - L₁
    have hL₁ : L₁ ≤ 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hL₂ : L₂ ≤ 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hLsum : L₁ + L₂ = L := by omega
    have hq_pos : 0 < q := bbrsBlockSize_pos I.n_pos
    have hnbq : I.n ≤ b * q := le_bbrsBlocks_mul_bbrsBlockSize I.n
    dsimp only [blockReach]
    rw [foldl_bitsOr_getD ho₂]
    have hrep : (List.replicate q false).getD o₂ false = false := by
      simp [List.getD_eq_getElem?_getD, ho₂]
    rw [hrep]
    simp only [Bool.false_eq_true, false_or, List.mem_range]
    constructor
    · rintro ⟨c, _, hc⟩
      rw [getD_blockReach_eq_true_iff I k L₂ c j _ hL₂ ho₂] at hc
      obtain ⟨h₂, om, hom, hmid, hm, hrel₂⟩ := hc
      rw [getD_blockReach_eq_true_iff I k L₁ i c A hL₁ hom] at hmid
      obtain ⟨_, o₁, ho₁, hA, h₁, hrel₁⟩ := hmid
      refine ⟨h₂, o₁, ho₁, hA, h₁, ?_⟩
      rw [← hLsum, Relation.RelatesWithinSteps.add_iff]
      exact ⟨⟨c * q + om, hm⟩, hrel₁, hrel₂⟩
    · rintro ⟨h₂, o₁, ho₁, hA, h₁, hrel⟩
      rw [← hLsum, Relation.RelatesWithinSteps.add_iff] at hrel
      obtain ⟨m, hrel₁, hrel₂⟩ := hrel
      set c := m.1 / q
      set om := m.1 % q
      have hom : om < q := Nat.mod_lt m.1 hq_pos
      have hcm : c * q + om = m.1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod m.1 q
      have hc_lt : c < b := by
        by_contra hge
        have : b * q ≤ c * q := Nat.mul_le_mul_right q (not_lt.mp hge)
        have := m.isLt
        omega
      refine ⟨c, hc_lt, ?_⟩
      rw [getD_blockReach_eq_true_iff I k L₂ c j _ hL₂ ho₂]
      refine ⟨h₂, om, hom, ?_, hcm ▸ m.isLt, ?_⟩
      · rw [getD_blockReach_eq_true_iff I k L₁ i c A hL₁ hom]
        refine ⟨hcm ▸ m.isLt, o₁, ho₁, hA, h₁, ?_⟩
        convert hrel₁ using 1
        exact Fin.ext hcm
      · convert hrel₂ using 1
        exact Fin.ext hcm

/-! ### 2. Explicit Stack Machine, Exact Step Count, and Trajectory Bounds -/

private structure ShortFrame where
  k : ℕ
  L : ℕ
  i : ℕ
  j : ℕ
  c : ℕ
  phase : Bool
  A : List Bool
  acc : List Bool

private inductive ShortReg
  | call (k L i j : ℕ) (A : List Bool)
  | ret (res : List Bool)

private structure ShortState where
  stack : List ShortFrame
  reg : ShortReg

private def shortStep (I : STCONInstance) (st : ShortState) : ShortState :=
  let b := bbrsBlocks I.n
  let q := bbrsBlockSize I.n
  match st.reg with
  | .call 0 L i j A =>
    { stack := st.stack, reg := .ret (blockStep I L i j A) }
  | .call (k + 1) L i j A =>
    let f : ShortFrame := ⟨k, L, i, j, 0, false, A, List.replicate q false⟩
    { stack := f :: st.stack, reg := .call k (L / 2) i 0 A }
  | .ret R =>
    match st.stack with
    | [] => { stack := [], reg := .ret R }
    | f :: rest =>
      if !f.phase then
        { stack := { f with phase := true } :: rest
          reg := .call f.k (f.L - f.L / 2) f.c f.j R }
      else
        let acc' := bitsOr q f.acc R
        if f.c + 1 < b then
          { stack := { f with c := f.c + 1, phase := false, acc := acc' } :: rest
            reg := .call f.k (f.L / 2) f.i (f.c + 1) f.A }
        else
          { stack := rest, reg := .ret acc' }

private def shortSteps (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + b * (2 * shortSteps b k + 2)

private lemma shortSteps_le_two_mul_pow {b : ℕ} (hb : 1 ≤ b) :
    ∀ k : ℕ, shortSteps b k ≤ 2 * (4 * b) ^ k
  | 0 => by simp [shortSteps]
  | k + 1 => by
    have ih := shortSteps_le_two_mul_pow hb k
    have hpow : 1 ≤ (4 * b) ^ k := Nat.one_le_pow k (4 * b) (by omega)
    dsimp only [shortSteps]
    calc 1 + b * (2 * shortSteps b k + 2)
        ≤ 1 + b * (2 * (2 * (4 * b) ^ k) + 2) := by gcongr
      _ = (4 * b) * (4 * b) ^ k + (2 * b + 1) := by ring
      _ ≤ (4 * b) * (4 * b) ^ k + (4 * b) * (4 * b) ^ k := by nlinarith
      _ = 2 * (4 * b) ^ (k + 1) := by ring

private lemma shortSteps_bbrs_le (n : ℕ) (hn : 1 ≤ n) :
    shortSteps (bbrsBlocks n) (bbrsDepth n) ≤ 2 * n ^ 3 := by
  set r := bbrsDepth n
  set b := bbrsBlocks n
  have hb_pos : 1 ≤ b := bbrsBlocks_pos n
  have hb_le : b ≤ n := bbrsBlocks_le_self hn
  have h1 := shortSteps_le_two_mul_pow hb_pos r
  have hsq : r * r ≤ Nat.log2 n := bbrsDepth_sq_le n
  have hpow1 : 2 ^ (r * r) ≤ n :=
    (Nat.pow_le_pow_right (by decide) hsq).trans (Nat.log2_self_le (by omega))
  have hb_eq : b = 2 ^ r := bbrsBlocks_eq n
  have hpow2 : (4 * b) ^ r = 2 ^ (r * r) * b ^ 2 := by
    have h4b : 4 * b = 2 ^ (r + 2) := by
      rw [hb_eq, Nat.pow_add]; ring
    rw [h4b, ← Nat.pow_mul, show (r + 2) * r = r * r + 2 * r by ring, Nat.pow_add,
      show 2 ^ (2 * r) = (2 ^ r) ^ 2 by rw [← Nat.pow_mul, Nat.mul_comm], ← hb_eq]
  have hb2 : b ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hb_le 2
  calc shortSteps b r ≤ 2 * (4 * b) ^ r := h1
    _ = 2 * (2 ^ (r * r) * b ^ 2) := by rw [hpow2]
    _ ≤ 2 * (n * n ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hpow1 hb2)
    _ = 2 * n ^ 3 := by ring

private def shortFrameValid (I : STCONInstance) (f : ShortFrame) : Prop :=
  f.k ≤ bbrsDepth I.n ∧ f.L ≤ bbrsBlocks I.n ∧ f.i < bbrsBlocks I.n ∧
    f.j < bbrsBlocks I.n ∧ f.c < bbrsBlocks I.n ∧
    f.A.length = bbrsBlockSize I.n ∧ f.acc.length = bbrsBlockSize I.n

private def shortRegValid (I : STCONInstance) : ShortReg → Prop
  | .call k L i j A =>
    k ≤ bbrsDepth I.n ∧ L ≤ bbrsBlocks I.n ∧ i < bbrsBlocks I.n ∧
      j < bbrsBlocks I.n ∧ A.length = bbrsBlockSize I.n
  | .ret R => R.length = bbrsBlockSize I.n

private def shortStateValid (I : STCONInstance) (maxDepth : ℕ) (st : ShortState) : Prop :=
  st.stack.length ≤ maxDepth ∧ (∀ f ∈ st.stack, shortFrameValid I f) ∧ shortRegValid I st.reg

private lemma shortStep_ret_nil_iterate (I : STCONInstance) (R : List Bool) :
    ∀ t : ℕ, (shortStep I)^[t] ⟨[], .ret R⟩ = ⟨[], .ret R⟩
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply]
    exact shortStep_ret_nil_iterate I R t

private lemma shortStep_call_spec (I : STCONInstance) :
    ∀ (k : ℕ) (L i j : ℕ) (A : List Bool) (stk : List ShortFrame),
      k ≤ bbrsDepth I.n → L ≤ bbrsBlocks I.n → i < bbrsBlocks I.n → j < bbrsBlocks I.n →
      A.length = bbrsBlockSize I.n → (∀ f ∈ stk, shortFrameValid I f) →
      (shortStep I)^[shortSteps (bbrsBlocks I.n) k] ⟨stk, .call k L i j A⟩ =
        ⟨stk, .ret (blockReach I k L i j A)⟩ ∧
      ∀ t ≤ shortSteps (bbrsBlocks I.n) k,
        shortStateValid I (stk.length + k) ((shortStep I)^[t] ⟨stk, .call k L i j A⟩)
  | 0, L, i, j, A, stk, hk, hL, hi, hj, hA, hstk => by
    refine ⟨rfl, fun t ht ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · simp only [Function.iterate_zero, id_eq]
      exact ⟨le_rfl, hstk, hk, hL, hi, hj, hA⟩
    · simp only [Function.iterate_one, shortStep]
      exact ⟨le_rfl, hstk, length_blockStep I L i j A⟩
  | k + 1, L, i, j, A, stk, hk, hL, hi, hj, hA, hstk => by
    set b := bbrsBlocks I.n
    set q := bbrsBlockSize I.n
    set L₁ := L / 2
    set L₂ := L - L₁
    set T := shortSteps b k
    set stepF := fun acc c ↦ bitsOr q acc (blockReach I k L₂ c j (blockReach I k L₁ i c A))
    let accAt (m : ℕ) : List Bool := (List.range m).foldl stepF (List.replicate q false)
    let mkF (c : ℕ) (ph : Bool) (acc : List Bool) : ShortFrame := ⟨k, L, i, j, c, ph, A, acc⟩
    let S₀ : ShortState := ⟨mkF 0 false (accAt 0) :: stk, .call k L₁ i 0 A⟩
    have hacc_len : ∀ m, (accAt m).length = q :=
      fun m ↦ foldl_bitsOr_length _ _ _ List.length_replicate
    have hL₁ : L₁ ≤ b := Nat.div_le_self L 2 |>.trans hL
    have hL₂ : L₂ ≤ b := Nat.sub_le L L₁ |>.trans hL
    have hloop : ∀ m ≤ b,
        (∀ t ≤ m * (2 * T + 2),
          shortStateValid I (stk.length + (k + 1)) ((shortStep I)^[t] S₀)) ∧
        (if m < b then
          (shortStep I)^[m * (2 * T + 2)] S₀ = ⟨mkF m false (accAt m) :: stk, .call k L₁ i m A⟩
        else
          (shortStep I)^[m * (2 * T + 2)] S₀ = ⟨stk, .ret (accAt b)⟩) := by
      intro m hm
      induction m with
      | zero =>
        have hb : 0 < b := bbrsBlocks_pos I.n
        refine ⟨fun t ht ↦ ?_, by simp [hb, S₀]⟩
        have ht0 : t = 0 := by omega
        subst ht0
        simp only [Function.iterate_zero]
        refine ⟨by simp [S₀], ?_, by omega, hL₁, hi, hb, hA⟩
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact ⟨by dsimp only [mkF]; omega, hL, hi, hj, hb, hA, hacc_len 0⟩
        · exact hstk f hf'
      | succ m ih =>
        have hm_lt : m < b := hm
        obtain ⟨hprev_v, hprev_eq⟩ := ih (Nat.le_of_succ_le hm)
        simp only [hm_lt, ↓reduceIte] at hprev_eq
        set t₀ := m * (2 * T + 2)
        have hfm_v : ∀ f ∈ mkF m false (accAt m) :: stk, shortFrameValid I f := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact ⟨by dsimp only [mkF]; omega, hL, hi, hj, hm_lt, hA, hacc_len m⟩
          · exact hstk f hf'
        obtain ⟨hcall1_eq, hcall1_v⟩ :=
          shortStep_call_spec I k L₁ i m A (mkF m false (accAt m) :: stk)
            (by omega) hL₁ hi hm_lt hA hfm_v
        set B := blockReach I k L₁ i m A
        have hB_len : B.length = q := length_blockReach I k L₁ i m A
        have hfm'_v : ∀ f ∈ mkF m true (accAt m) :: stk, shortFrameValid I f := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact ⟨by dsimp only [mkF]; omega, hL, hi, hj, hm_lt, hA, hacc_len m⟩
          · exact hstk f hf'
        obtain ⟨hcall2_eq, hcall2_v⟩ :=
          shortStep_call_spec I k L₂ m j B (mkF m true (accAt m) :: stk)
            (by omega) hL₂ hm_lt hj hB_len hfm'_v
        set R := blockReach I k L₂ m j B
        have hstep_mid :
            shortStep I ⟨mkF m false (accAt m) :: stk, .ret B⟩ =
              ⟨mkF m true (accAt m) :: stk, .call k L₂ m j B⟩ := rfl
        have hacc_succ : bitsOr (bbrsBlockSize I.n) (accAt m) R = accAt (m + 1) := by
          simp [accAt, List.range_succ, List.foldl_append, stepF, R, B, q]
        have hstep_end :
            shortStep I ⟨mkF m true (accAt m) :: stk, .ret R⟩ =
              if m + 1 < b then ⟨mkF (m + 1) false (accAt (m + 1)) :: stk, .call k L₁ i (m + 1) A⟩
              else ⟨stk, .ret (accAt b)⟩ := by
          dsimp only [shortStep, mkF]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hacc_succ]
          split_ifs with hlt
          · rfl
          · have hmb : m + 1 = b := by omega
            rw [hmb]
        have htime_eq : (m + 1) * (2 * T + 2) = 1 + (T + (1 + (T + t₀))) := by
          dsimp only [t₀]; ring
        have hreach_end :
            (shortStep I)^[(m + 1) * (2 * T + 2)] S₀ =
              if m + 1 < b then ⟨mkF (m + 1) false (accAt (m + 1)) :: stk, .call k L₁ i (m + 1) A⟩
              else ⟨stk, .ret (accAt b)⟩ := by
          rw [htime_eq, Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_add_apply, hprev_eq,
            show T = shortSteps (bbrsBlocks I.n) k from rfl, hcall1_eq,
            Function.iterate_one, hstep_mid, hcall2_eq, hstep_end]
        refine ⟨fun t ht ↦ ?_, ?_⟩
        · by_cases ht1 : t ≤ t₀
          · exact hprev_v t ht1
          · by_cases ht2 : t ≤ t₀ + T
            · rw [show t = (t - t₀) + t₀ by omega, Function.iterate_add_apply, hprev_eq]
              have hv := hcall1_v (t - t₀) (by dsimp only [T, b] at *; omega)
              simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 k] using hv
            · by_cases ht3 : t ≤ t₀ + T + 1 + T
              · rw [show t = (t - (t₀ + T + 1)) + (1 + (T + t₀)) by omega,
                  Function.iterate_add_apply, Function.iterate_add_apply,
                  Function.iterate_add_apply, hprev_eq,
                  show T = shortSteps (bbrsBlocks I.n) k from rfl, hcall1_eq,
                  Function.iterate_one, hstep_mid]
                have hv := hcall2_v (t - (t₀ + T + 1)) (by dsimp only [T, b] at *; omega)
                simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 k] using hv
              · have hteq : t = (m + 1) * (2 * T + 2) := by
                  have : (m + 1) * (2 * T + 2) = t₀ + T + 1 + T + 1 := by dsimp only [t₀]; ring
                  omega
                rw [hteq, hreach_end]
                split_ifs with hlt
                · refine ⟨by simp, ?_, by omega, hL₁, hi, hlt, hA⟩
                  intro f hf
                  rcases List.mem_cons.mp hf with rfl | hf'
                  · exact ⟨by dsimp only [mkF]; omega, hL, hi, hj, hlt, hA, hacc_len (m + 1)⟩
                  · exact hstk f hf'
                · exact ⟨by dsimp only; omega, hstk, hacc_len b⟩
        · split_ifs with hlt
          · simp only [hlt, ↓reduceIte] at hreach_end; exact hreach_end
          · simp only [hlt, ↓reduceIte] at hreach_end; exact hreach_end
    obtain ⟨hloop_v, hloop_eq⟩ := hloop b le_rfl
    simp only [lt_irrefl, ↓reduceIte] at hloop_eq
    have hstep0 : shortStep I ⟨stk, .call (k + 1) L i j A⟩ = S₀ := rfl
    refine ⟨?_, fun t ht ↦ ?_⟩
    · dsimp only [shortSteps]
      rw [show 1 + b * (2 * T + 2) = b * (2 * T + 2) + 1 by omega,
        Function.iterate_add_apply, Function.iterate_one, hstep0]
      exact hloop_eq
    · cases t with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        exact ⟨by dsimp only; omega, hstk, hk, hL, hi, hj, hA⟩
      | succ t' =>
        rw [Function.iterate_succ_apply, hstep0]
        exact hloop_v t' (by dsimp only [shortSteps, T, b] at ht ⊢; omega)

/-! ### 3. Bit-Level Stack Encoding and Logspace Step Transducer -/

private def encShortFrame : ShortFrame ↪ List Bool :=
  encOfEquiv
    { toFun := fun f ↦ (f.k, f.L, f.i, f.j, f.c, f.phase, f.A, f.acc)
      invFun := fun (k, L, i, j, c, phase, A, acc) ↦ ⟨k, L, i, j, c, phase, A, acc⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair encBool (encPair encBits encBits)))))))

private lemma length_encShortFrame (f : ShortFrame) :
    (encShortFrame f).length =
      2 * (f.k + f.L + f.i + f.j + f.c) + 2 * f.A.length + f.acc.length + 9 := by
  simp only [encShortFrame, encOfEquiv_apply, Equiv.coe_fn_mk, length_encPair, encUnary_apply,
    encBool_apply, encBits_apply, List.length_replicate, List.length_singleton]
  omega

private def encShortRegFun : ShortReg → List Bool
  | .call k L i j A =>
    true :: encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encBits)))
      (k, L, i, j, A)
  | .ret R => false :: R

private lemma encShortRegFun_injective : Function.Injective encShortRegFun := by
  intro r₁ r₂ h
  cases r₁ <;> cases r₂ <;> simp only [encShortRegFun, List.cons.injEq, true_and,
    Bool.true_eq_false, Bool.false_eq_true, false_and] at h
  · have hpair := (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encUnary encBits)))).injective h
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpair
    rfl
  · rw [h]

private def encShortReg : ShortReg ↪ List Bool :=
  ⟨encShortRegFun, encShortRegFun_injective⟩

private lemma length_encShortReg_call (k L i j : ℕ) (A : List Bool) :
    (encShortReg (.call k L i j A)).length = 2 * (k + L + i + j) + A.length + 5 := by
  simp only [encShortReg, Function.Embedding.coeFn_mk, encShortRegFun, List.length_cons,
    length_encPair, encUnary_apply, encBits_apply, List.length_replicate]
  omega

private lemma length_encShortReg_ret (R : List Bool) :
    (encShortReg (.ret R)).length = R.length + 1 := by
  simp [encShortReg, encShortRegFun]

private def encShortState : ShortState ↪ List Bool :=
  encOfEquiv
    { toFun := fun st ↦ (st.reg, st.stack)
      invFun := fun (reg, stack) ↦ ⟨stack, reg⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (encPair encShortReg (encList encShortFrame))

private lemma length_encList_le {α : Type*} (enc : α ↪ List Bool) (B : ℕ) (l : List α)
    (hl : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have hx : (enc x).length ≤ B := hl x (by simp)
    have hxs := ih (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
    have : (xs.length + 1) * (2 * B + 1) = (2 * B + 1) + xs.length * (2 * B + 1) := by ring
    omega

private lemma length_encShortState_of_valid {I : STCONInstance} {st : ShortState}
    (h : shortStateValid I (bbrsDepth I.n) st) :
    (encShortState st).length ≤
      (bbrsDepth I.n + 1) * (20 * bbrsBlocks I.n + 6 * bbrsBlockSize I.n + 20) := by
  set r := bbrsDepth I.n
  set b := bbrsBlocks I.n
  set q := bbrsBlockSize I.n
  obtain ⟨hlen, hfr, hreg⟩ := h
  have hrb : r ≤ b := bbrsDepth_le_bbrsBlocks I.n
  have hstack : (encList encShortFrame st.stack).length ≤ r * (20 * b + 6 * q + 19) := by
    have h1 := length_encList_le encShortFrame (10 * b + 3 * q + 9) st.stack fun f hf ↦ by
      obtain ⟨hk, hL, hi, hj, hc, hA, hacc⟩ := hfr f hf
      have hkr : f.k ≤ b := hk.trans hrb
      rw [length_encShortFrame]
      omega
    have h2 : 2 * (10 * b + 3 * q + 9) + 1 = 20 * b + 6 * q + 19 := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hlen)
  have hreg_len : (encShortReg st.reg).length ≤ 8 * b + q + 5 := by
    cases hst : st.reg with
    | call k L i j A =>
      rw [hst] at hreg
      obtain ⟨hk, hL, hi, hj, hA⟩ := hreg
      have hkr : k ≤ b := hk.trans hrb
      rw [length_encShortReg_call]
      omega
    | ret R =>
      rw [hst] at hreg
      rw [length_encShortReg_ret, hreg]
      omega
  have hmain : (encShortState st).length =
      2 * (encShortReg st.reg).length + 1 + (encList encShortFrame st.stack).length := by
    change (frame (encShortReg st.reg) ++ encList encShortFrame st.stack).length = _
    rw [List.length_append, length_frame]
  have hrhs : (r + 1) * (20 * b + 6 * q + 20) =
      r * (20 * b + 6 * q + 20) + (20 * b + 6 * q + 20) := by ring
  have hrm : r * (20 * b + 6 * q + 19) ≤ r * (20 * b + 6 * q + 20) :=
    Nat.mul_le_mul_left r (by omega)
  omega

private def mkCallBits (k L i j : ℕ) (A : List Bool) : List Bool :=
  true :: (frame (List.replicate k true) ++ (frame (List.replicate L true) ++
    (frame (List.replicate i true) ++ (frame (List.replicate j true) ++ A))))

private def mkFrameBits (k L i j c : ℕ) (ph : Bool) (A acc : List Bool) : List Bool :=
  frame (List.replicate k true) ++ (frame (List.replicate L true) ++
    (frame (List.replicate i true) ++ (frame (List.replicate j true) ++
      (frame (List.replicate c true) ++ (frame [ph] ++ (frame A ++ acc))))))

private def shortStepBits (w : List Bool) (I : STCONInstance) : List Bool :=
  let b := bbrsBlocks I.n
  let q := bbrsBlockSize I.n
  let regBits := unframe w
  let stkBits := dropFrame w
  if regBits.headD false then
    let body := regBits.tail
    let k := (unframe body).length
    let t1 := dropFrame body
    let L := (unframe t1).length
    let t2 := dropFrame t1
    let i := (unframe t2).length
    let t3 := dropFrame t2
    let j := (unframe t3).length
    let A := dropFrame t3
    if decide (k = 0) then
      frame (false :: blockStep I L i j A) ++ stkBits
    else
      let k' := k - 1
      let fBits := mkFrameBits k' L i j 0 false A (List.replicate q false)
      frame (mkCallBits k' (L / 2) i 0 A) ++ (frame fBits ++ stkBits)
  else
    let R := regBits.tail
    if stkBits.isEmpty then w
    else
      let fBits := unframe stkBits
      let restBits := dropFrame stkBits
      let fk := (unframe fBits).length
      let s1 := dropFrame fBits
      let fL := (unframe s1).length
      let s2 := dropFrame s1
      let fi := (unframe s2).length
      let s3 := dropFrame s2
      let fj := (unframe s3).length
      let s4 := dropFrame s3
      let fc := (unframe s4).length
      let s5 := dropFrame s4
      let fph := (unframe s5).headD false
      let s6 := dropFrame s5
      let fA := unframe s6
      let facc := dropFrame s6
      if !fph then
        let fBits' := mkFrameBits fk fL fi fj fc true fA facc
        frame (mkCallBits fk (fL - fL / 2) fc fj R) ++ (frame fBits' ++ restBits)
      else
        let acc' := bitsOr q facc R
        if decide (fc + 1 < b) then
          let fBits' := mkFrameBits fk fL fi fj (fc + 1) false fA acc'
          frame (mkCallBits fk (fL / 2) fi (fc + 1) fA) ++ (frame fBits' ++ restBits)
        else
          frame (false :: acc') ++ restBits

private lemma encShortState_eq (st : ShortState) :
    encShortState st = frame (encShortReg st.reg) ++ encList encShortFrame st.stack := rfl

private lemma encShortFrame_eq (f : ShortFrame) :
    encShortFrame f = mkFrameBits f.k f.L f.i f.j f.c f.phase f.A f.acc := rfl

private lemma encShortReg_call (k L i j : ℕ) (A : List Bool) :
    encShortReg (.call k L i j A) = mkCallBits k L i j A := rfl

private lemma encShortReg_ret (R : List Bool) :
    encShortReg (.ret R) = false :: R := rfl

private lemma shortStepBits_encShortState (I : STCONInstance) (st : ShortState) :
    shortStepBits (encShortState st) I = encShortState (shortStep I st) := by
  rcases st with ⟨stk, reg⟩
  cases reg with
  | call k L i j A =>
    cases k with
    | zero =>
      dsimp only [shortStepBits, shortStep]
      rw [encShortState_eq, encShortState_eq, encShortReg_call, encShortReg_ret]
      simp only [mkCallBits, unframe_frame_append, dropFrame_frame_append, List.headD_cons,
        ↓reduceIte, List.tail_cons, List.length_replicate, decide_true]
    | succ k' =>
      dsimp only [shortStepBits, shortStep]
      rw [encShortState_eq, encShortState_eq, encShortReg_call, encShortReg_call, encList_cons,
        encShortFrame_eq]
      simp only [mkCallBits, unframe_frame_append, dropFrame_frame_append, List.headD_cons,
        ↓reduceIte, List.tail_cons, List.length_replicate, Nat.succ_ne_zero, decide_false,
        Bool.false_eq_true, Nat.add_sub_cancel]
  | ret R =>
    cases stk with
    | nil =>
      dsimp only [shortStepBits, shortStep]
      rw [encShortState_eq, encShortReg_ret, encList_nil]
      simp only [unframe_frame_append, dropFrame_frame_append, List.headD_cons,
        Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
    | cons f rest =>
      rcases f with ⟨fk, fL, fi, fj, fc, fph, fA, facc⟩
      have hne : (frame (mkFrameBits fk fL fi fj fc fph fA facc) ++
          encList encShortFrame rest).isEmpty = false := by
        cases hfr : frame (mkFrameBits fk fL fi fj fc fph fA facc) with
        | nil => exact absurd hfr (frame_ne_nil _)
        | cons _ _ => rfl
      cases fph
      · dsimp only [shortStepBits, shortStep]
        simp only [Bool.not_false, ↓reduceIte]
        rw [encShortState_eq, encShortState_eq]
        dsimp only
        rw [encShortReg_ret, encShortReg_call, encList_cons, encList_cons, encShortFrame_eq,
          encShortFrame_eq]
        simp only [unframe_frame_append, dropFrame_frame_append, List.headD_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, hne]
        simp only [mkFrameBits, unframe_frame_append, dropFrame_frame_append, List.headD_cons,
          List.length_replicate, Bool.not_false, ↓reduceIte]
      · dsimp only [shortStepBits, shortStep]
        rw [encShortState_eq]
        dsimp only
        rw [encShortReg_ret, encList_cons, encShortFrame_eq]
        simp only [unframe_frame_append, dropFrame_frame_append, List.headD_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, hne]
        simp only [mkFrameBits, unframe_frame_append, dropFrame_frame_append, List.headD_cons,
          List.length_replicate, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : fc + 1 < bbrsBlocks I.n
        · simp only [hlt, decide_true, ↓reduceIte]
          rw [encShortState_eq]; dsimp only
          rw [encShortReg_call, encList_cons, encShortFrame_eq]
          rfl
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [encShortState_eq]; dsimp only
          rw [encShortReg_ret]

private lemma computableInLogSpace_bitsOr {α : Type} {encA : α ↪ List Bool}
    {q : α → ℕ} {a b : α → List Bool}
    (hq : ComputableInLogSpace q encA encUnary)
    (ha : ComputableInLogSpace a encA encBits)
    (hb : ComputableInLogSpace b encA encBits) :
    ComputableInLogSpace (fun x ↦ bitsOr (q x) (a x) (b x)) encA encBits := by
  have h1 := computableInLogSpace_bitsGetD
    (ha.comp (ComputableInLogSpace.fst encA encUnary))
    (ComputableInLogSpace.snd encA encUnary)
  have h2 := computableInLogSpace_bitsGetD
    (hb.comp (ComputableInLogSpace.fst encA encUnary))
    (ComputableInLogSpace.snd encA encUnary)
  exact computableInLogSpace_mapToBits_range hq (ComputableInLogSpace.bool_or h1 h2)

private lemma computableInLogSpace_blockStep {α : Type} {encA : α ↪ List Bool}
    {I : α → STCONInstance} {L i j : α → ℕ} {A : α → List Bool}
    (hI : ComputableInLogSpace I encA encSTCON)
    (hL : ComputableInLogSpace L encA encUnary)
    (hi : ComputableInLogSpace i encA encUnary)
    (hj : ComputableInLogSpace j encA encUnary)
    (hA : ComputableInLogSpace A encA encBits) :
    ComputableInLogSpace (fun x ↦ blockStep (I x) (L x) (i x) (j x) (A x)) encA encBits := by
  have hn : ComputableInLogSpace (fun x ↦ (I x).n) encA encUnary :=
    computableInLogSpace_stconNumVerts.comp hI
  have hq : ComputableInLogSpace (fun x ↦ bbrsBlockSize (I x).n) encA encUnary :=
    computableInLogSpace_bbrsBlockSize hn (fun x ↦ (I x).n_pos)
  have hL0 : ComputableInLogSpace (fun x ↦ decide (L x = 0)) encA encBool :=
    ComputableInLogSpace.unaryEq hL (ComputableInLogSpace.const 0)
  have h0 : ComputableInLogSpace
      (fun x ↦ (List.range (bbrsBlockSize (I x).n)).map fun o ↦
        decide (i x = j x) && (A x).getD o false &&
          decide (j x * bbrsBlockSize (I x).n + o < (I x).n)) encA encBits := by
    let p1 := ComputableInLogSpace.fst encA encUnary
    let p2 := ComputableInLogSpace.snd encA encUnary
    have heq := ComputableInLogSpace.unaryEq (hi.comp p1) (hj.comp p1)
    have hget := computableInLogSpace_bitsGetD (hA.comp p1) p2
    have hlt := ComputableInLogSpace.unaryLt
      (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMul (hj.comp p1) (hq.comp p1)) p2)
      (hn.comp p1)
    exact computableInLogSpace_mapToBits_range hq
      (ComputableInLogSpace.bool_and (ComputableInLogSpace.bool_and heq hget) hlt)
  have h1 : ComputableInLogSpace
      (fun x ↦ (List.range (bbrsBlockSize (I x).n)).map fun o₂ ↦
        decide (j x * bbrsBlockSize (I x).n + o₂ < (I x).n) &&
          (List.range (bbrsBlockSize (I x).n)).any fun o₁ ↦
            (A x).getD o₁ false && decide (i x * bbrsBlockSize (I x).n + o₁ < (I x).n) &&
              (decide (i x * bbrsBlockSize (I x).n + o₁ = j x * bbrsBlockSize (I x).n + o₂) ||
                stconEdge (I x) (i x * bbrsBlockSize (I x).n + o₁)
                  (j x * bbrsBlockSize (I x).n + o₂))) encA encBits := by
    let encO := encPair encA encUnary
    let o1 := ComputableInLogSpace.fst encA encUnary
    let o2 := ComputableInLogSpace.snd encA encUnary
    have hv2_lt := ComputableInLogSpace.unaryLt
      (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMul (hj.comp o1) (hq.comp o1)) o2)
      (hn.comp o1)
    let q1 := ComputableInLogSpace.fst encO encUnary
    let q2 := ComputableInLogSpace.snd encO encUnary
    have hIx := (hI.comp o1).comp q1
    have hnx := (hn.comp o1).comp q1
    have hqx := (hq.comp o1).comp q1
    have hv1 : ComputableInLogSpace (fun r : (α × ℕ) × ℕ ↦
        i r.1.1 * bbrsBlockSize (I r.1.1).n + r.2) (encPair encO encUnary) encUnary :=
      ComputableInLogSpace.unaryAdd
        (ComputableInLogSpace.unaryMul ((hi.comp o1).comp q1) hqx) q2
    have hv2 : ComputableInLogSpace (fun r : (α × ℕ) × ℕ ↦
        j r.1.1 * bbrsBlockSize (I r.1.1).n + r.1.2) (encPair encO encUnary) encUnary :=
      ComputableInLogSpace.unaryAdd
        (ComputableInLogSpace.unaryMul ((hj.comp o1).comp q1) hqx) (o2.comp q1)
    have hget1 := computableInLogSpace_bitsGetD ((hA.comp o1).comp q1) q2
    have hv1_lt := ComputableInLogSpace.unaryLt hv1 hnx
    have heqv := ComputableInLogSpace.unaryEq hv1 hv2
    have hedge := computableInLogSpace_stconEdge.comp
      (ComputableInLogSpace.pair hIx (ComputableInLogSpace.pair hv1 hv2))
    have hinner := computableInLogSpace_any_range (hq.comp o1)
      (ComputableInLogSpace.bool_and (ComputableInLogSpace.bool_and hget1 hv1_lt)
        (ComputableInLogSpace.bool_or heqv hedge))
    exact computableInLogSpace_mapToBits_range hq
      (ComputableInLogSpace.bool_and hv2_lt hinner)
  refine (ComputableInLogSpace.ite hL0 h0 h1).congr_fun fun x ↦ ?_
  dsimp only [blockStep]
  by_cases hLx : L x = 0 <;> simp [hLx]

private lemma computableInLogSpace_mkCallBits {α : Type} {encA : α ↪ List Bool}
    {k L i j : α → ℕ} {A : α → List Bool}
    (hk : ComputableInLogSpace k encA encUnary)
    (hL : ComputableInLogSpace L encA encUnary)
    (hi : ComputableInLogSpace i encA encUnary)
    (hj : ComputableInLogSpace j encA encUnary)
    (hA : ComputableInLogSpace A encA encBits) :
    ComputableInLogSpace (fun x ↦ mkCallBits (k x) (L x) (i x) (j x) (A x)) encA encBits := by
  have fU := fun {g : α → ℕ} (hg : ComputableInLogSpace g encA encUnary) ↦
    ComputableInLogSpace.frame.comp hg.encoding_comp
  exact ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const [true])
    (ComputableInLogSpace.bitsAppend (fU hk)
      (ComputableInLogSpace.bitsAppend (fU hL)
        (ComputableInLogSpace.bitsAppend (fU hi)
          (ComputableInLogSpace.bitsAppend (fU hj) hA))))

private lemma computableInLogSpace_mkFrameBits {α : Type} {encA : α ↪ List Bool}
    {k L i j c : α → ℕ} {ph : α → Bool} {A acc : α → List Bool}
    (hk : ComputableInLogSpace k encA encUnary)
    (hL : ComputableInLogSpace L encA encUnary)
    (hi : ComputableInLogSpace i encA encUnary)
    (hj : ComputableInLogSpace j encA encUnary)
    (hc : ComputableInLogSpace c encA encUnary)
    (hph : ComputableInLogSpace ph encA encBool)
    (hA : ComputableInLogSpace A encA encBits)
    (hacc : ComputableInLogSpace acc encA encBits) :
    ComputableInLogSpace
      (fun x ↦ mkFrameBits (k x) (L x) (i x) (j x) (c x) (ph x) (A x) (acc x)) encA encBits := by
  have fU := fun {g : α → ℕ} (hg : ComputableInLogSpace g encA encUnary) ↦
    ComputableInLogSpace.frame.comp hg.encoding_comp
  exact ComputableInLogSpace.bitsAppend (fU hk)
    (ComputableInLogSpace.bitsAppend (fU hL)
      (ComputableInLogSpace.bitsAppend (fU hi)
        (ComputableInLogSpace.bitsAppend (fU hj)
          (ComputableInLogSpace.bitsAppend (fU hc)
            (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.frame.comp hph.encoding_comp)
              (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.frame.comp hA) hacc))))))

private lemma computableInLogSpace_shortStepBits :
    ComputableInLogSpace (fun p : List Bool × STCONInstance ↦ shortStepBits p.1 p.2)
      (encPair encBits encSTCON) encBits := by
  let encP := encPair encBits encSTCON
  have hw := ComputableInLogSpace.fst encBits encSTCON
  have hI := ComputableInLogSpace.snd encBits encSTCON
  have hn := computableInLogSpace_stconNumVerts.comp hI
  have hb := computableInLogSpace_bbrsBlocks hn (fun p ↦ p.2.n_pos)
  have hq := computableInLogSpace_bbrsBlockSize hn (fun p ↦ p.2.n_pos)
  have hreg := ComputableInLogSpace.unframe.comp hw
  have hstk := computableInLogSpace_dropFrame.comp hw
  have hisCall := (ComputableInLogSpace.bitsHeadD false).comp hreg
  have hbody := computableInLogSpace_tailBits.comp hreg
  have hk := ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.unframe.comp hbody)
  have ht1 := computableInLogSpace_dropFrame.comp hbody
  have hL := ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.unframe.comp ht1)
  have ht2 := computableInLogSpace_dropFrame.comp ht1
  have hi := ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.unframe.comp ht2)
  have ht3 := computableInLogSpace_dropFrame.comp ht2
  have hj := ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.unframe.comp ht3)
  have hA := computableInLogSpace_dropFrame.comp ht3
  have hcall0 := ComputableInLogSpace.bitsAppend
    (ComputableInLogSpace.frame.comp
      (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const [false])
        (computableInLogSpace_blockStep hI hL hi hj hA)))
    hstk
  have hk' := ComputableInLogSpace.unarySub hk (ComputableInLogSpace.const 1)
  have hLhalf := ComputableInLogSpace.unaryDiv hL (ComputableInLogSpace.const 2)
  have hzeroVec := ComputableInLogSpace.bitsReplicate hq (ComputableInLogSpace.const false)
  have hcallS := ComputableInLogSpace.bitsAppend
    (ComputableInLogSpace.frame.comp
      (computableInLogSpace_mkCallBits hk' hLhalf hi (ComputableInLogSpace.const 0) hA))
    (ComputableInLogSpace.bitsAppend
      (ComputableInLogSpace.frame.comp
        (computableInLogSpace_mkFrameBits hk' hL hi hj (ComputableInLogSpace.const 0)
          (ComputableInLogSpace.const false) hA hzeroVec))
      hstk)
  have hcallBranch := ComputableInLogSpace.ite
    (ComputableInLogSpace.unaryEq hk (ComputableInLogSpace.const 0)) hcall0 hcallS
  have hR := hbody
  have hEmpty := computableInLogSpace_isEmptyBits.comp hstk
  have hfBits := ComputableInLogSpace.unframe.comp hstk
  have hrest := computableInLogSpace_dropFrame.comp hstk
  have hfk := ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.unframe.comp hfBits)
  have hs1 := computableInLogSpace_dropFrame.comp hfBits
  have hfL := ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.unframe.comp hs1)
  have hs2 := computableInLogSpace_dropFrame.comp hs1
  have hfi := ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.unframe.comp hs2)
  have hs3 := computableInLogSpace_dropFrame.comp hs2
  have hfj := ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.unframe.comp hs3)
  have hs4 := computableInLogSpace_dropFrame.comp hs3
  have hfc := ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.unframe.comp hs4)
  have hs5 := computableInLogSpace_dropFrame.comp hs4
  have hfph := (ComputableInLogSpace.bitsHeadD false).comp (ComputableInLogSpace.unframe.comp hs5)
  have hs6 := computableInLogSpace_dropFrame.comp hs5
  have hfA := ComputableInLogSpace.unframe.comp hs6
  have hfacc := computableInLogSpace_dropFrame.comp hs6
  have hfLhalf := ComputableInLogSpace.unaryDiv hfL (ComputableInLogSpace.const 2)
  have hfLrem := ComputableInLogSpace.unarySub hfL hfLhalf
  have hretPh0 := ComputableInLogSpace.bitsAppend
    (ComputableInLogSpace.frame.comp
      (computableInLogSpace_mkCallBits hfk hfLrem hfc hfj hR))
    (ComputableInLogSpace.bitsAppend
      (ComputableInLogSpace.frame.comp
        (computableInLogSpace_mkFrameBits hfk hfL hfi hfj hfc
          (ComputableInLogSpace.const true) hfA hfacc))
      hrest)
  have hacc' := computableInLogSpace_bitsOr hq hfacc hR
  have hfc1 := ComputableInLogSpace.unaryAdd hfc (ComputableInLogSpace.const 1)
  have hretNext := ComputableInLogSpace.bitsAppend
    (ComputableInLogSpace.frame.comp
      (computableInLogSpace_mkCallBits hfk hfLhalf hfi hfc1 hfA))
    (ComputableInLogSpace.bitsAppend
      (ComputableInLogSpace.frame.comp
        (computableInLogSpace_mkFrameBits hfk hfL hfi hfj hfc1
          (ComputableInLogSpace.const false) hfA hacc'))
      hrest)
  have hretDone := ComputableInLogSpace.bitsAppend
    (ComputableInLogSpace.frame.comp
      (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const [false]) hacc'))
    hrest
  have hretPh1 := ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hfc1 hb) hretNext hretDone
  have hnotPh : ComputableInLogSpace
      (fun p : List Bool × STCONInstance ↦ !((unframe (dropFrame (dropFrame (dropFrame
        (dropFrame (dropFrame (unframe (dropFrame p.1)))))))).headD false)) encP encBool :=
    (ComputableInLogSpace.of_finite (encIn := encBool) Bool.not).comp hfph
  have hretNonEmpty := ComputableInLogSpace.ite hnotPh hretPh0 hretPh1
  have hretBranch := ComputableInLogSpace.ite hEmpty hw hretNonEmpty
  exact (ComputableInLogSpace.ite hisCall hcallBranch hretBranch).congr_fun fun _ ↦ rfl

/-! ### 4. Short-Path Reachability Predicate and Complexity Theorem -/

/-- Short-path reachability predicate: returns `true` iff `u, v < I.n`, `L ≤ bbrsBlocks I.n`,
and `v` is reachable from `u` in `I` within `L` directed steps. -/
def shortReach (I : STCONInstance) (u v L : ℕ) : Bool :=
  let q := bbrsBlockSize I.n
  if u < I.n ∧ v < I.n ∧ L ≤ bbrsBlocks I.n then
    let initA := (List.range q).map fun o ↦ decide (o = u % q)
    (blockReach I (bbrsDepth I.n) L (u / q) (v / q) initA).getD (v % q) false
  else false

/-- Soundness and completeness of `shortReach` for paths of length at most `bbrsBlocks I.n`. -/
theorem shortReach_eq_true_iff {I : STCONInstance} {u v L : ℕ}
    (hu : u < I.n) (hv : v < I.n) (hL : L ≤ bbrsBlocks I.n) :
    shortReach I u v L = true ↔ Relation.RelatesWithinSteps I.Adj ⟨u, hu⟩ ⟨v, hv⟩ L := by
  have hq_pos : 0 < bbrsBlockSize I.n := bbrsBlockSize_pos I.n_pos
  have hv_mod : v % bbrsBlockSize I.n < bbrsBlockSize I.n := Nat.mod_lt v hq_pos
  have hu_mod : u % bbrsBlockSize I.n < bbrsBlockSize I.n := Nat.mod_lt u hq_pos
  have hu_eq : u / bbrsBlockSize I.n * bbrsBlockSize I.n + u % bbrsBlockSize I.n = u := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod u (bbrsBlockSize I.n)
  have hv_eq : v / bbrsBlockSize I.n * bbrsBlockSize I.n + v % bbrsBlockSize I.n = v := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod v (bbrsBlockSize I.n)
  simp only [shortReach, hu, hv, hL, and_self, ↓reduceIte]
  rw [getD_blockReach_eq_true_iff I (bbrsDepth I.n) L
    (u / bbrsBlockSize I.n) (v / bbrsBlockSize I.n) _ (bbrsBlocks_eq I.n ▸ hL) hv_mod]
  constructor
  · rintro ⟨h₂, o₁, ho₁, hA, h₁, hrel⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ho₁,
      Option.map_some, Option.getD_some, decide_eq_true_eq] at hA
    subst hA
    convert hrel using 1
    · exact Fin.ext hu_eq.symm
    · exact Fin.ext hv_eq.symm
  · intro hrel
    refine ⟨by omega, u % bbrsBlockSize I.n, hu_mod, ?_, by omega, ?_⟩
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu_mod]
    · convert hrel using 1
      · exact Fin.ext hu_eq
      · exact Fin.ext hv_eq

private lemma exists_log_poly_bound_spr (p : Polynomial ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, (encNat (p.eval n + 1)).length ≤ C * (Nat.log2 n + 1) := by
  have hpb : PolyBounded (fun n : ℕ ↦ n) (fun n ↦ p.eval n + 1) :=
    PolyBounded.of_polynomiallyBounded id
      ((poly_polynomiallyBounded p).add (PolynomiallyBounded.const 1))
  obtain ⟨T, hT, hle⟩ := hpb
  obtain ⟨A, D, hAD⟩ := polynomiallyBounded_iff_le.mp hT
  refine ⟨Nat.size A + 2 * D + 1, by omega, fun n ↦ ?_⟩
  exact length_encNat_le_of_le_mul_pow ((hle n).trans (hAD n))

/-- **Simultaneous polynomial-time, sublinear-space short-path reachability**:
`shortReach I u v L` is computable on a deterministic multi-tape Turing machine in time polynomial
in the encoded query length and work-tape space
`O((bbrsDepth I.n + 1) * (bbrsBlocks I.n + bbrsBlockSize I.n + 1) + log |q|)`. -/
theorem computableInTimeAndSpace_shortReach :
    ∃ (pTime : Polynomial ℕ) (cSpace : ℕ),
      ComputableInTimeAndSpace
        (fun q : STCONInstance × ℕ × ℕ × ℕ ↦ shortReach q.1 q.2.1 q.2.2.1 q.2.2.2)
        (encPair encSTCON (encPair encUnary (encPair encUnary encUnary))) encBool
        (fun q ↦ pTime.eval
          (encPair encSTCON (encPair encUnary (encPair encUnary encUnary)) q).length)
        (fun q ↦ cSpace *
          ((bbrsDepth q.1.n + 1) * (bbrsBlocks q.1.n + bbrsBlockSize q.1.n + 1) +
            Nat.log2 (encPair encSTCON (encPair encUnary (encPair encUnary encUnary)) q).length +
            1)) := by
  let encQ := encPair encSTCON (encPair encUnary (encPair encUnary encUnary))
  let Q := STCONInstance × ℕ × ℕ × ℕ
  have hI : ComputableInLogSpace (fun x : Q ↦ x.1) encQ encSTCON :=
    ComputableInLogSpace.fst encSTCON _
  have hu : ComputableInLogSpace (fun x : Q ↦ x.2.1) encQ encUnary :=
    (ComputableInLogSpace.fst encUnary _).comp (ComputableInLogSpace.snd encSTCON _)
  have hv : ComputableInLogSpace (fun x : Q ↦ x.2.2.1) encQ encUnary :=
    (ComputableInLogSpace.fst encUnary encUnary).comp
      ((ComputableInLogSpace.snd encUnary _).comp (ComputableInLogSpace.snd encSTCON _))
  have hL : ComputableInLogSpace (fun x : Q ↦ x.2.2.2) encQ encUnary :=
    (ComputableInLogSpace.snd encUnary encUnary).comp
      ((ComputableInLogSpace.snd encUnary _).comp (ComputableInLogSpace.snd encSTCON _))
  have hn := computableInLogSpace_stconNumVerts.comp hI
  have hr := computableInLogSpace_bbrsDepth hn
  have hb := computableInLogSpace_bbrsBlocks hn (fun x ↦ x.1.n_pos)
  have hq := computableInLogSpace_bbrsBlockSize hn (fun x ↦ x.1.n_pos)
  let valid (x : Q) : Bool :=
    decide (x.2.1 < x.1.n) && decide (x.2.2.1 < x.1.n) && decide (x.2.2.2 ≤ bbrsBlocks x.1.n)
  have hvalid : ComputableInLogSpace valid encQ encBool :=
    ComputableInLogSpace.bool_and
      (ComputableInLogSpace.bool_and (ComputableInLogSpace.unaryLt hu hn)
        (ComputableInLogSpace.unaryLt hv hn))
      (ComputableInLogSpace.unaryLe hL hb)
  let initA (x : Q) : List Bool :=
    (List.range (bbrsBlockSize x.1.n)).map fun o ↦ decide (o = x.2.1 % bbrsBlockSize x.1.n)
  have hinitA : ComputableInLogSpace initA encQ encBits :=
    computableInLogSpace_mapToBits_range hq
      (ComputableInLogSpace.unaryEq (ComputableInLogSpace.snd encQ encUnary)
        ((ComputableInLogSpace.unaryMod hu hq).comp (ComputableInLogSpace.fst encQ encUnary)))
  let initState (x : Q) : ShortState :=
    if valid x then
      ⟨[], .call (bbrsDepth x.1.n) x.2.2.2
        (x.2.1 / bbrsBlockSize x.1.n) (x.2.2.1 / bbrsBlockSize x.1.n) (initA x)⟩
    else ⟨[], .ret []⟩
  let initMem (x : Q) : List Bool :=
    if valid x then
      frame (List.replicate (x.2.2.1 % bbrsBlockSize x.1.n) true) ++
        (frame (mkCallBits (bbrsDepth x.1.n) x.2.2.2
          (x.2.1 / bbrsBlockSize x.1.n) (x.2.2.1 / bbrsBlockSize x.1.n) (initA x)) ++ [])
    else
      frame (List.replicate 0 true) ++ (frame [false] ++ [])
  have hinit_eq : ∀ x : Q,
      initMem x = frame (List.replicate (if valid x then x.2.2.1 % bbrsBlockSize x.1.n else 0) true)
        ++ encShortState (initState x) := by
    intro x
    by_cases hvx : valid x = true
    · simp only [initMem, initState, hvx, ↓reduceIte]
      rw [encShortState_eq, encShortReg_call, encList_nil]
    · have hvf : valid x = false := Bool.eq_false_iff.mpr hvx
      simp only [initMem, initState, hvf, Bool.false_eq_true, ↓reduceIte]
      rw [encShortState_eq, encShortReg_ret, encList_nil]
  have hinitMem_log : ComputableInLogSpace initMem encQ encBits := by
    have hvmod := ComputableInLogSpace.unaryMod hv hq
    have huDiv := ComputableInLogSpace.unaryDiv hu hq
    have hvDiv := ComputableInLogSpace.unaryDiv hv hq
    have htrue := ComputableInLogSpace.bitsAppend
      (ComputableInLogSpace.frame.comp hvmod.encoding_comp)
      (ComputableInLogSpace.bitsAppend
        (ComputableInLogSpace.frame.comp
          (computableInLogSpace_mkCallBits hr hL huDiv hvDiv hinitA))
        (ComputableInLogSpace.const []))
    have hfalse : ComputableInLogSpace
        (fun _ : Q ↦ frame (List.replicate 0 true) ++ (frame [false] ++ [])) encQ encBits :=
      ComputableInLogSpace.const _
    exact ComputableInLogSpace.ite hvalid htrue hfalse
  let stepMem (p : List Bool × Q) : List Bool :=
    frame (unframe p.1) ++ shortStepBits (dropFrame p.1) p.2.1
  have hstepMem_log : ComputableInLogSpace stepMem (encPair encBits encQ) encBits :=
    ComputableInLogSpace.bitsAppend
      (ComputableInLogSpace.frame.comp
        (ComputableInLogSpace.unframe.comp (ComputableInLogSpace.fst encBits encQ)))
      (computableInLogSpace_shortStepBits.comp
        (ComputableInLogSpace.pair
          (computableInLogSpace_dropFrame.comp (ComputableInLogSpace.fst encBits encQ))
          (hI.comp (ComputableInLogSpace.snd encBits encQ))))
  have hiter_eq : ∀ (x : Q) (t : ℕ),
      (fun m ↦ stepMem (m, x))^[t] (initMem x) =
        frame (List.replicate (if valid x then x.2.2.1 % bbrsBlockSize x.1.n else 0) true) ++
          encShortState ((shortStep x.1)^[t] (initState x)) := by
    intro x t
    induction t with
    | zero => exact hinit_eq x
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [stepMem]
      rw [unframe_frame_append, dropFrame_frame_append, shortStepBits_encShortState]
  let rounds (x : Q) : ℕ := x.1.n ^ 3 * 2
  have hrounds_log : ComputableInLogSpace rounds encQ encUnary :=
    ComputableInLogSpace.unaryMulConst 2 (ComputableInLogSpace.unaryPowConst 3 hn)
  let memBound (x : Q) : ℕ :=
    (bbrsDepth x.1.n + 1) * (bbrsBlocks x.1.n * 20 + bbrsBlockSize x.1.n * 8 + 24)
  have hmemBound_log : ComputableInLogSpace memBound encQ encUnary :=
    ComputableInLogSpace.unaryMul
      (ComputableInLogSpace.unaryAdd hr (ComputableInLogSpace.const 1))
      (ComputableInLogSpace.unaryAdd
        (ComputableInLogSpace.unaryAdd
          (ComputableInLogSpace.unaryMulConst 20 hb)
          (ComputableInLogSpace.unaryMulConst 8 hq))
        (ComputableInLogSpace.const 24))
  have hstate_len : ∀ (x : Q) (t : ℕ),
      ((fun m ↦ stepMem (m, x))^[t] (initMem x)).length ≤ memBound x := by
    intro x t
    rw [hiter_eq x t, List.length_append, length_frame, List.length_replicate]
    set r := bbrsDepth x.1.n
    set b := bbrsBlocks x.1.n
    set q := bbrsBlockSize x.1.n
    have hq_pos : 0 < q := bbrsBlockSize_pos x.1.n_pos
    have hnbq : x.1.n ≤ b * q := le_bbrsBlocks_mul_bbrsBlockSize x.1.n
    by_cases hvx : valid x = true
    · simp only [hvx, ↓reduceIte]
      have hv_parts : x.2.1 < x.1.n ∧ x.2.2.1 < x.1.n ∧ x.2.2.2 ≤ b := by
        simpa [valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hvx
      have hu_div : x.2.1 / q < b := by
        by_contra hge
        have : b * q ≤ x.2.1 / q * q := Nat.mul_le_mul_right q (not_lt.mp hge)
        have := Nat.div_mul_le_self x.2.1 q
        omega
      have hv_div : x.2.2.1 / q < b := by
        by_contra hge
        have : b * q ≤ x.2.2.1 / q * q := Nat.mul_le_mul_right q (not_lt.mp hge)
        have := Nat.div_mul_le_self x.2.2.1 q
        omega
      have hv_mod : x.2.2.1 % q < q := Nat.mod_lt _ hq_pos
      have hA_len : (initA x).length = q := by simp [initA, q]
      obtain ⟨hfin, hvall⟩ := shortStep_call_spec x.1 r x.2.2.2 (x.2.1 / q) (x.2.2.1 / q)
        (initA x) [] le_rfl hv_parts.2.2 hu_div hv_div hA_len (by simp)
      have hst_v : shortStateValid x.1 r ((shortStep x.1)^[t] (initState x)) := by
        dsimp only [initState]; simp only [hvx, ↓reduceIte]
        by_cases ht : t ≤ shortSteps b r
        · simpa using hvall t ht
        · rw [show t = (t - shortSteps b r) + shortSteps b r by omega,
            Function.iterate_add_apply, hfin, shortStep_ret_nil_iterate]
          exact ⟨Nat.zero_le _, by simp, length_blockReach x.1 _ _ _ _ _⟩
      have hst_len := length_encShortState_of_valid hst_v
      have h1 : (r + 1) * (20 * b + 6 * q + 20) + (2 * q + 1) ≤
          (r + 1) * (b * 20 + q * 8 + 24) := by nlinarith
      dsimp only [memBound, r, b, q] at h1 hv_mod ⊢; omega
    · have hvf : valid x = false := Bool.eq_false_iff.mpr hvx
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, initState]
      rw [shortStep_ret_nil_iterate]
      have hlen0 : (encShortState ⟨[], .ret []⟩).length = 3 := by
        rw [encShortState_eq, encShortReg_ret, encList_nil]; rfl
      rw [hlen0]
      dsimp only [memBound]
      have : 1 ≤ r + 1 := Nat.succ_pos r
      nlinarith
  obtain ⟨pIter, cIter, hIter⟩ := computableInTimeAndSpace_iterate_logSpace_step
    hrounds_log hmemBound_log hinitMem_log hstepMem_log
    (fun x ↦ hstate_len x 0)
    (fun x k _ ↦ by
      have := hstate_len x (k + 1)
      rwa [Function.iterate_succ_apply'] at this)
  let extract (w : List Bool) : Bool :=
    ((unframe (dropFrame w)).tail).getD (unframe w).length false
  have hextract_log : ComputableInLogSpace extract encBits encBool :=
    computableInLogSpace_bitsGetD
      (computableInLogSpace_tailBits.comp
        (ComputableInLogSpace.unframe.comp computableInLogSpace_dropFrame))
      (ComputableInLogSpace.bitsLength.comp ComputableInLogSpace.unframe)
  obtain ⟨pExt, cExt, hExt⟩ := computableInTimeAndSpace_of_logSpace hextract_log
  obtain ⟨cComp, hComp⟩ := hIter.comp_space hExt
  have hfn_eq : (extract ∘ fun x : Q ↦ (fun m ↦ stepMem (m, x))^[rounds x] (initMem x)) =
      (fun x : Q ↦ shortReach x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    funext x
    dsimp only [Function.comp_apply]
    rw [hiter_eq x (rounds x)]
    set r := bbrsDepth x.1.n
    set b := bbrsBlocks x.1.n
    set q := bbrsBlockSize x.1.n
    have hq_pos : 0 < q := bbrsBlockSize_pos x.1.n_pos
    have hnbq : x.1.n ≤ b * q := le_bbrsBlocks_mul_bbrsBlockSize x.1.n
    by_cases hvx : valid x = true
    · have hv_parts : x.2.1 < x.1.n ∧ x.2.2.1 < x.1.n ∧ x.2.2.2 ≤ b := by
        simpa [valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hvx
      have hu_div : x.2.1 / q < b := by
        by_contra hge
        have : b * q ≤ x.2.1 / q * q := Nat.mul_le_mul_right q (not_lt.mp hge)
        have := Nat.div_mul_le_self x.2.1 q
        omega
      have hv_div : x.2.2.1 / q < b := by
        by_contra hge
        have : b * q ≤ x.2.2.1 / q * q := Nat.mul_le_mul_right q (not_lt.mp hge)
        have := Nat.div_mul_le_self x.2.2.1 q
        omega
      have hA_len : (initA x).length = q := by simp [initA, q]
      obtain ⟨hfin, _⟩ := shortStep_call_spec x.1 r x.2.2.2 (x.2.1 / q) (x.2.2.1 / q)
        (initA x) [] le_rfl hv_parts.2.2 hu_div hv_div hA_len (by simp)
      have hsteps_le : shortSteps b r ≤ rounds x := by
        have := shortSteps_bbrs_le x.1.n x.1.n_pos
        dsimp only [rounds, b, r]; omega
      have hfinal_st : (shortStep x.1)^[rounds x] (initState x) =
          ⟨[], .ret (blockReach x.1 r x.2.2.2 (x.2.1 / q) (x.2.2.1 / q) (initA x))⟩ := by
        dsimp only [initState]; simp only [hvx, ↓reduceIte]
        rw [show rounds x = (rounds x - shortSteps b r) + shortSteps b r by omega,
          Function.iterate_add_apply, hfin, shortStep_ret_nil_iterate]
      simp only [hvx, ↓reduceIte, hfinal_st, extract]
      rw [encShortState_eq]; dsimp only
      rw [encShortReg_ret, encList_nil]
      simp only [unframe_frame_append, dropFrame_frame_append, List.tail_cons,
        List.length_replicate, shortReach]
      dsimp only [r, b, q, initA] at hv_parts ⊢
      simp only [hv_parts, and_self, ↓reduceIte]
    · have hvf : valid x = false := Bool.eq_false_iff.mpr hvx
      have hnot : ¬(x.2.1 < x.1.n ∧ x.2.2.1 < x.1.n ∧ x.2.2.2 ≤ bbrsBlocks x.1.n) := by
        intro h
        exact hvx (by simpa [valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h)
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, initState, shortStep_ret_nil_iterate, extract]
      rw [encShortState_eq]; dsimp only
      rw [encShortReg_ret, encList_nil]
      simp only [unframe_frame_append, dropFrame_frame_append, List.tail_cons,
        List.length_replicate, shortReach, hnot, ↓reduceIte]
      rfl
  obtain ⟨pM, hpM⟩ := exists_poly_length_of_logSpace hmemBound_log
  obtain ⟨C_M, _, hCM⟩ := exists_log_poly_bound_spr pM
  let tEnv (n : ℕ) : ℕ :=
    cComp * ((pExt.eval (pM.eval n) + 1) * (pIter.eval n + 1) * (n + 1) ^ 2 *
      (cIter * (pM.eval n + n + 1) + cExt * (pM.eval n + 1) + (n + 2) + (pM.eval n + 2) + 1) ^ 3)
  have hpb_t : PolynomiallyBounded tEnv := by
    have hl1 : PolynomiallyBounded (fun n ↦ n + 1) :=
      PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
    have hl2 : PolynomiallyBounded (fun n ↦ n + 2) :=
      PolynomiallyBounded.id.add (PolynomiallyBounded.const 2)
    have hpm := poly_polynomiallyBounded pM
    have hsp : PolynomiallyBounded (fun n ↦
        cIter * (pM.eval n + n + 1) + cExt * (pM.eval n + 1) + (n + 2) + (pM.eval n + 2) + 1) :=
      (((((PolynomiallyBounded.const cIter).mul ((hpm.add PolynomiallyBounded.id).add
        (PolynomiallyBounded.const 1))).add
        ((PolynomiallyBounded.const cExt).mul (hpm.add (PolynomiallyBounded.const 1)))).add
        hl2).add (hpm.add (PolynomiallyBounded.const 2))).add (PolynomiallyBounded.const 1)
    exact (PolynomiallyBounded.const cComp).mul
      (((((poly_polynomiallyBounded pExt).comp hpm |>.add (PolynomiallyBounded.const 1)).mul
        ((poly_polynomiallyBounded pIter).add (PolynomiallyBounded.const 1))).mul
        (hl1.pow 2)).mul (hsp.pow 3))
  obtain ⟨pFinal, hpFinal⟩ := exists_poly_of_polyBounded
    (PolyBounded.of_polynomiallyBounded (fun x : Q ↦ (encQ x).length) hpb_t)
  have hcomp_eq : ComputableInTimeAndSpace
      (fun q : Q ↦ shortReach q.1 q.2.1 q.2.2.1 q.2.2.2) encQ encBool _ _ :=
    hfn_eq ▸ hComp
  refine ⟨pFinal, (cComp + 1) * (24 * cIter + cExt * C_M + C_M + 4),
    hcomp_eq.mono (fun x ↦ ?_) (fun x ↦ ?_)⟩
  · refine le_trans ?_ (hpFinal x)
    set n := (encQ x).length
    have hmb_le : memBound x ≤ pM.eval n := by simpa [encUnary_apply] using hpM x
    have hfin_le : ((fun m ↦ stepMem (m, x))^[rounds x] (initMem x)).length ≤ pM.eval n :=
      (hstate_len x (rounds x)).trans hmb_le
    have hlog_n : Nat.log2 n ≤ n := Nat.log2_le_self n
    have hlog_fin : Nat.log2 ((fun m ↦ stepMem (m, x))^[rounds x] (initMem x)).length + 1 ≤
        pM.eval n + 1 := by
      have := Nat.log2_le_self ((fun m ↦ stepMem (m, x))^[rounds x] (initMem x)).length; omega
    have he_n : (encNat (n + 1)).length ≤ n + 2 :=
      (length_encNat_le_log2 (le_refl (n + 1))).trans (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have he_fin : (encNat (((fun m ↦ stepMem (m, x))^[rounds x] (initMem x)).length + 1)).length ≤
        pM.eval n + 2 :=
      (length_encNat_le_log2 (Nat.add_le_add_right hfin_le 1)).trans
        (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have hpExt_le := poly_eval_mono hfin_le pExt
    have hbase : cIter * (memBound x + Nat.log2 n + 1) +
        cExt * (Nat.log2 ((fun m ↦ stepMem (m, x))^[rounds x] (initMem x)).length + 1) +
        (encNat (n + 1)).length +
        (encNat (((fun m ↦ stepMem (m, x))^[rounds x] (initMem x)).length + 1)).length + 1 ≤
        cIter * (pM.eval n + n + 1) + cExt * (pM.eval n + 1) + (n + 2) + (pM.eval n + 2) + 1 := by
      have := Nat.mul_le_mul_left cIter (show memBound x + Nat.log2 n + 1 ≤ pM.eval n + n + 1 by
        omega)
      have := Nat.mul_le_mul_left cExt hlog_fin
      omega
    dsimp only [Function.comp_apply, encBits_apply, tEnv]
    gcongr
  · set n := (encQ x).length
    set U := (bbrsDepth x.1.n + 1) * (bbrsBlocks x.1.n + bbrsBlockSize x.1.n + 1) +
      Nat.log2 n + 1
    have hmb_le : memBound x ≤ pM.eval n := by simpa [encUnary_apply] using hpM x
    have hfin_le : ((fun m ↦ stepMem (m, x))^[rounds x] (initMem x)).length ≤ pM.eval n :=
      (hstate_len x (rounds x)).trans hmb_le
    have hLU : Nat.log2 n + 1 ≤ U := by dsimp only [U]; omega
    have hmb_U : memBound x + Nat.log2 n + 1 ≤ 24 * U := by
      have h24 : 24 * U = 24 * ((bbrsDepth x.1.n + 1) *
          (bbrsBlocks x.1.n + bbrsBlockSize x.1.n + 1)) + 24 * (Nat.log2 n + 1) := by
        dsimp only [U]; ring
      have hmul : memBound x ≤ 24 * ((bbrsDepth x.1.n + 1) *
          (bbrsBlocks x.1.n + bbrsBlockSize x.1.n + 1)) := by
        dsimp only [memBound]
        have : bbrsBlocks x.1.n * 20 + bbrsBlockSize x.1.n * 8 + 24 ≤
            24 * (bbrsBlocks x.1.n + bbrsBlockSize x.1.n + 1) := by omega
        calc (bbrsDepth x.1.n + 1) * (bbrsBlocks x.1.n * 20 + bbrsBlockSize x.1.n * 8 + 24)
            ≤ (bbrsDepth x.1.n + 1) * (24 * (bbrsBlocks x.1.n + bbrsBlockSize x.1.n + 1)) :=
              Nat.mul_le_mul_left _ this
          _ = 24 * ((bbrsDepth x.1.n + 1) * (bbrsBlocks x.1.n + bbrsBlockSize x.1.n + 1)) := by
              ring
      omega
    have he_fin := ((length_encNat_mono (Nat.add_le_add_right hfin_le 1)).trans (hCM n)).trans
      (Nat.mul_le_mul_left C_M hLU)
    have hlog_fin := (log2_succ_le_length_encNat _).trans he_fin
    have he_n : (encNat (n + 1)).length ≤ 2 * U := by
      have h1 := length_encNat_le_log2_add_two (j := n + 1) (N := n) (le_refl _)
      omega
    have hiter_U : cIter * (memBound x + Nat.log2 n + 1) ≤ (24 * cIter) * U :=
      (Nat.mul_le_mul_left cIter hmb_U).trans_eq (by ring)
    have hext_U : cExt * (Nat.log2 ((fun m ↦ stepMem (m, x))^[rounds x] (initMem x)).length + 1) ≤
        (cExt * C_M) * U :=
      (Nat.mul_le_mul_left cExt hlog_fin).trans_eq (Nat.mul_assoc _ _ _).symm
    have hdist : (24 * cIter + cExt * C_M + C_M + 4) * U =
        (24 * cIter) * U + (cExt * C_M) * U + C_M * U + 4 * U := by ring
    dsimp only [Function.comp_apply, encBits_apply]
    exact (Nat.mul_le_mul (Nat.le_succ cComp) (by dsimp only [U] at *; omega)).trans_eq
      (Nat.mul_assoc _ _ _).symm

end PaperLib.Computability
