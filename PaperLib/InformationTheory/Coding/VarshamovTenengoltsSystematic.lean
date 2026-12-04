module

public import PaperLib.InformationTheory.Coding.VarshamovTenengoltsCoding

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Systematic Linear-Time Encoder for Generalized Varshamov–Tenengolts Codes

This module constructs an explicit $O(k)$ systematic encoder `CodingTheory.vtSystematicEncode`
into generalized binary Varshamov–Tenengolts codes `CodingTheory.vtCodeMod m k a` for any
$k \ge 1$ and $1 \le m \le 2 k$ (in particular $m = k + 1$ and $m = 2 k$), using dyadic parity
positions $\{2^j : 2^j \le k\}$ together with coordinate $k$ whenever
$2^{\lfloor \log_2 k \rfloor + 1} < m$.

## Main declarations

* `CodingTheory.vtParityCount`, `CodingTheory.vtDataCount`, `CodingTheory.vtIsParityPos`:
  canonical parity-bit count $\lceil \log_2 m \rceil$ (for $m \in \{k + 1, 2 k\}$), message-bit
  capacity, and parity-coordinate predicate.
* `CodingTheory.vtExtractMsg`, `CodingTheory.vtSystematicEncode`,
  `CodingTheory.vtSystematicEncodeWithCost`: constructive $O(k)$ encoder and inverse message
  projection.
* `CodingTheory.vtSystematicEncode_length`, `CodingTheory.vtSystematicEncode_mem`,
  `CodingTheory.vtSystematicEncode_extractMsg`, `CodingTheory.vtSystematicEncode_injective`,
  `CodingTheory.vtSystematicEncodeSteps_le`: length preservation, membership in `vtCodeMod m k a`,
  systematic message recovery, injectivity, and the exact linear step bound $\le 3 k$.
-/

public section

open scoped List

namespace CodingTheory

section SystematicEncoder

/-- Number of parity positions used by `vtSystematicEncode` for length $k$ and modulus $m$. -/
def vtParityCount (m k : ℕ) : ℕ :=
  if k = 0 then 0
  else
    let p := Nat.log 2 k
    p + 1 + if 2 ^ (p + 1) < m then 1 else 0

/-- Number of message bits accepted by `vtSystematicEncode` for length $k$ and modulus $m$. -/
def vtDataCount (m k : ℕ) : ℕ :=
  k - vtParityCount m k

/-- Boolean predicate testing whether 1-based position `pos ∈ {1, ..., k}` is a parity position
(a power of $2$, or $pos = k$ when $2^{\lfloor \log_2 k \rfloor + 1} < m$). -/
def vtIsParityPos (m k pos : ℕ) : Bool :=
  (0 < pos && 2 ^ Nat.log 2 pos == pos) ||
    (0 < k && 2 ^ (Nat.log 2 k + 1) < m && pos == k)

private def vtPlaceMsgAux (m k i : ℕ) : ℕ → List (ZMod 2) → List (ZMod 2) × ℕ
  | 0, _ => ([], 0)
  | rem + 1, msg =>
    if vtIsParityPos m k (i + 1) then
      let r := vtPlaceMsgAux m k (i + 1) rem msg
      (0 :: r.1, r.2 + 1)
    else
      let r := vtPlaceMsgAux m k (i + 1) rem msg.tail
      (msg.headD 0 :: r.1, r.2 + 1)

private def vtFillParityAux (m k d p i : ℕ) : List (ZMod 2) → List (ZMod 2) × ℕ
  | [] => ([], 0)
  | b :: l =>
    let pos := i + 1
    let r := vtFillParityAux m k d p (i + 1) l
    let bit : ZMod 2 :=
      if 2 ^ (p + 1) < m ∧ pos = k then
        if 2 ^ (p + 1) ≤ d then 1 else 0
      else if 0 < pos ∧ 2 ^ Nat.log 2 pos = pos then
        let d' := if 2 ^ (p + 1) < m ∧ 2 ^ (p + 1) ≤ d then d - k else d
        if (d' / 2 ^ Nat.log 2 pos) % 2 = 1 then 1 else 0
      else b
    (bit :: r.1, r.2 + 1)

private def vtExtractMsgAux (m k i : ℕ) : List (ZMod 2) → List (ZMod 2) × ℕ
  | [] => ([], 0)
  | b :: l =>
    let r := vtExtractMsgAux m k (i + 1) l
    if vtIsParityPos m k (i + 1) then (r.1, r.2 + 1) else (b :: r.1, r.2 + 1)

/-- Extracts the `vtDataCount m k` systematic message bits from a length-$k$ word in $O(k)$
time. -/
def vtExtractMsg (m k : ℕ) (w : List (ZMod 2)) : List (ZMod 2) :=
  (vtExtractMsgAux m k 0 w).1

/-- Cost-instrumented $O(k)$ systematic VT encoder mapping a message list to a codeword in
`vtCodeMod m k a`, returning `(codeword, steps)`. -/
def vtSystematicEncodeWithCost (m k : ℕ) (a : ZMod m) (msg : List (ZMod 2)) :
    List (ZMod 2) × ℕ :=
  let placed := vtPlaceMsgAux m k 0 k msg
  let sc := vtScanWithCost placed.1
  let d := (a.val + m - sc.1.1 % m) % m
  let p := Nat.log 2 k
  let filled := vtFillParityAux m k d p 0 placed.1
  (filled.1, placed.2 + sc.2 + filled.2)

/-- Constructive $O(k)$ systematic VT encoder mapping a message list to `vtCodeMod m k a`. -/
def vtSystematicEncode (m k : ℕ) (a : ZMod m) (msg : List (ZMod 2)) : List (ZMod 2) :=
  (vtSystematicEncodeWithCost m k a msg).1

@[simp]
theorem vtParityCount_zero (m : ℕ) : vtParityCount m 0 = 0 := by
  simp [vtParityCount]

@[simp]
theorem vtDataCount_zero (m : ℕ) : vtDataCount m 0 = 0 := by
  simp [vtDataCount]

theorem vtDataCount_def (m k : ℕ) : vtDataCount m k = k - vtParityCount m k := by
  unfold vtDataCount
  rfl

@[simp]
theorem vtIsParityPos_zero (m k : ℕ) : vtIsParityPos m k 0 = false := by
  cases k <;> simp [vtIsParityPos]

@[simp]
theorem vtExtractMsg_nil (m k : ℕ) : vtExtractMsg m k [] = [] := by
  unfold vtExtractMsg vtExtractMsgAux
  rfl

@[simp]
theorem vtSystematicEncodeWithCost_fst (m k : ℕ) (a : ZMod m) (msg : List (ZMod 2)) :
    (vtSystematicEncodeWithCost m k a msg).1 = vtSystematicEncode m k a msg := by
  unfold vtSystematicEncode
  rfl

private lemma vtPlaceMsgAux_len_steps (m k i rem : ℕ) (msg : List (ZMod 2)) :
    (vtPlaceMsgAux m k i rem msg).1.length = rem ∧ (vtPlaceMsgAux m k i rem msg).2 = rem := by
  induction rem generalizing i msg with
  | zero => simp [vtPlaceMsgAux]
  | succ r ih =>
    simp only [vtPlaceMsgAux]
    split_ifs
    · obtain ⟨h1, h2⟩ := ih (i + 1) msg
      exact ⟨by simp [h1], by simp [h2]⟩
    · obtain ⟨h1, h2⟩ := ih (i + 1) msg.tail
      exact ⟨by simp [h1], by simp [h2]⟩

private lemma vtFillParityAux_len_steps (m k d p i : ℕ) (l : List (ZMod 2)) :
    (vtFillParityAux m k d p i l).1.length = l.length ∧
      (vtFillParityAux m k d p i l).2 = l.length := by
  induction l generalizing i with
  | nil => simp [vtFillParityAux]
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (i + 1)
    simp only [vtFillParityAux, List.length_cons]
    exact ⟨by simp [h1], by simp [h2]⟩

@[simp]
theorem vtSystematicEncode_length (m k : ℕ) (a : ZMod m) (msg : List (ZMod 2)) :
    (vtSystematicEncode m k a msg).length = k := by
  simp only [vtSystematicEncode, vtSystematicEncodeWithCost]
  rw [(vtFillParityAux_len_steps _ _ _ _ _ _).1, (vtPlaceMsgAux_len_steps _ _ _ _ _).1]

theorem vtSystematicEncodeSteps_le (m k : ℕ) (a : ZMod m) (msg : List (ZMod 2)) :
    (vtSystematicEncodeWithCost m k a msg).2 ≤ 3 * k := by
  simp only [vtSystematicEncodeWithCost]
  have h1 := vtPlaceMsgAux_len_steps m k 0 k msg
  have h2 := vtScanWithCost_snd (vtPlaceMsgAux m k 0 k msg).1
  set d := (a.val + m - (vtScanWithCost (vtPlaceMsgAux m k 0 k msg).1).1.1 % m) % m
  have h3 := vtFillParityAux_len_steps m k d (Nat.log 2 k) 0 (vtPlaceMsgAux m k 0 k msg).1
  omega

private def countNonParity (m k i : ℕ) : ℕ → ℕ
  | 0 => 0
  | rem + 1 => (if vtIsParityPos m k (i + 1) then 0 else 1) + countNonParity m k (i + 1) rem

private def countParity (m k i : ℕ) : ℕ → ℕ
  | 0 => 0
  | rem + 1 => (if vtIsParityPos m k (i + 1) then 1 else 0) + countParity m k (i + 1) rem

private lemma countParity_add_nonParity (m k i rem : ℕ) :
    countParity m k i rem + countNonParity m k i rem = rem := by
  induction rem generalizing i with
  | zero => simp [countParity, countNonParity]
  | succ r ih =>
    simp only [countParity, countNonParity]
    have := ih (i + 1)
    split_ifs <;> omega

private lemma vtExtractMsgAux_place (m k i rem : ℕ) (msg : List (ZMod 2))
    (hlen : msg.length = countNonParity m k i rem) :
    (vtExtractMsgAux m k i (vtPlaceMsgAux m k i rem msg).1).1 = msg := by
  induction rem generalizing i msg with
  | zero =>
    have hm0 : msg = [] := List.eq_nil_of_length_eq_zero (by simpa [countNonParity] using hlen)
    subst hm0; rfl
  | succ r ih =>
    simp only [vtPlaceMsgAux]
    by_cases hp : vtIsParityPos m k (i + 1) = true
    · simp only [hp, ↓reduceIte, vtExtractMsgAux]
      apply ih (i + 1) msg
      simpa [countNonParity, hp] using hlen
    · have hpf : vtIsParityPos m k (i + 1) = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, vtExtractMsgAux]
      cases msg with
      | nil =>
        simp only [countNonParity, hpf, Bool.false_eq_true, ↓reduceIte, List.length_nil] at hlen
        omega
      | cons b rest =>
        simp only [List.headD_cons, List.tail_cons]
        congr 1
        apply ih (i + 1) rest
        simp only [countNonParity, hpf, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
        omega

private lemma vtExtractMsgAux_fill (m k d i : ℕ) (l : List (ZMod 2)) :
    (vtExtractMsgAux m k i (vtFillParityAux m k d (Nat.log 2 k) i l).1).1 =
      (vtExtractMsgAux m k i l).1 := by
  induction l generalizing i with
  | nil => simp [vtFillParityAux, vtExtractMsgAux]
  | cons b l ih =>
    simp only [vtFillParityAux, vtExtractMsgAux]
    by_cases hp : vtIsParityPos m k (i + 1) = true
    · simp only [hp, ↓reduceIte]
      exact ih (i + 1)
    · have h1 : ¬ (2 ^ (Nat.log 2 k + 1) < m ∧ i + 1 = k) := by
        intro ⟨hlt, heq⟩
        apply hp
        simp only [vtIsParityPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        right
        exact ⟨⟨by omega, hlt⟩, heq⟩
      have h2 : ¬ (0 < i + 1 ∧ 2 ^ Nat.log 2 (i + 1) = i + 1) := by
        intro ⟨hpos, heq⟩
        apply hp
        simp only [vtIsParityPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        left
        exact ⟨hpos, heq⟩
      simp only [hp, ↓reduceIte, h1, h2]
      exact congrArg (b :: ·) (ih (i + 1))

private lemma countParity_eq_vtParityCount {m k : ℕ} (hk : 1 ≤ k) (hm : m ≤ 2 * k) :
    countParity m k 0 k = vtParityCount m k := by
  have hkne : k ≠ 0 := by omega
  let p := Nat.log 2 k
  have hp_le : 2 ^ p ≤ k := Nat.pow_log_le_self 2 hkne
  have hlt_p1 : k < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by omega) k
  have hsum : countParity m k 0 k =
      ∑ i ∈ Finset.range k, if vtIsParityPos m k (i + 1) then 1 else 0 := by
    suffices ∀ j rem : ℕ, countParity m k j rem =
        ∑ i ∈ Finset.range rem, if vtIsParityPos m k (j + i + 1) then 1 else 0 from by
      simpa using this 0 k
    intro j rem
    induction rem generalizing j with
    | zero => simp [countParity]
    | succ r ih =>
      rw [countParity, ih (j + 1), Finset.sum_range_succ']
      simp only [Nat.add_zero, add_assoc]
      ring_nf
  rw [hsum]
  have hpow_set : ∀ j ≤ p, (2 ^ j - 1) ∈ Finset.range k ∧
      0 < (2 ^ j - 1) + 1 ∧ 2 ^ Nat.log 2 ((2 ^ j - 1) + 1) = (2 ^ j - 1) + 1 := by
    intro j hj
    have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpow_le : 2 ^ j ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hj
    have hadd : (2 ^ j - 1) + 1 = 2 ^ j := by omega
    refine ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
    rw [hadd, Nat.log_pow (by omega)]
  have hsplit : (∑ i ∈ Finset.range k, if vtIsParityPos m k (i + 1) then 1 else 0) =
      (Finset.filter (fun i ↦ vtIsParityPos m k (i + 1) = true) (Finset.range k)).card := by
    rw [Finset.card_filter]
  rw [hsplit]
  let powSet : Finset ℕ := (Finset.range (p + 1)).image (fun j ↦ 2 ^ j - 1)
  have hpow_inj : Set.InjOn (fun j ↦ 2 ^ j - 1) (Finset.range (p + 1)) := by
    intro a _ b _ hab
    dsimp only at hab
    have ha1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hpow_eq : (2 : ℕ) ^ a = 2 ^ b := by omega
    exact Nat.pow_right_injective (by omega) hpow_eq
  have hpow_card : powSet.card = p + 1 := by
    rw [Finset.card_image_of_injOn hpow_inj, Finset.card_range]
  by_cases hbig : 2 ^ (p + 1) < m
  · have hk_gt : 2 ^ p < k := by
      by_contra hle
      have hkeq : k = 2 ^ p := by omega
      have h2k : 2 * k = 2 ^ (p + 1) := by rw [hkeq, pow_succ']
      omega
    have hk_not_pow : k - 1 ∉ powSet := by
      intro hmem
      simp only [powSet, Finset.mem_image, Finset.mem_range] at hmem
      rcases hmem with ⟨j, hj, hj_eq⟩
      have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hk_eq : k = 2 ^ j := by omega
      have hjp : j < p ∨ j = p := by omega
      rcases hjp with hlt | rfl
      · have : 2 ^ j < 2 ^ p := Nat.pow_lt_pow_right (by omega) hlt
        omega
      · omega
    have hfilt_eq : Finset.filter (fun i ↦ vtIsParityPos m k (i + 1) = true) (Finset.range k) =
        insert (k - 1) powSet := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, powSet, Finset.mem_image,
        vtIsParityPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨hi_lt, (⟨_, heq⟩ | ⟨⟨_, _⟩, rfl⟩)⟩
        · right
          have hlog_le : Nat.log 2 (i + 1) ≤ Nat.log 2 k := Nat.log_mono_right (by omega)
          exact ⟨Nat.log 2 (i + 1), by omega, by omega⟩
        · left; omega
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · refine ⟨by omega, Or.inr ⟨⟨by omega, hbig⟩, by omega⟩⟩
        · obtain ⟨hmem, hpos, hlog⟩ := hpow_set j (by omega)
          exact ⟨Finset.mem_range.mp hmem, Or.inl ⟨hpos, hlog⟩⟩
    rw [hfilt_eq, Finset.card_insert_of_notMem hk_not_pow, hpow_card]
    simp [vtParityCount, hkne, p, hbig]
  · have hfilt_eq : Finset.filter (fun i ↦ vtIsParityPos m k (i + 1) = true) (Finset.range k) =
        powSet := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, powSet, Finset.mem_image,
        vtIsParityPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨hi_lt, (⟨_, heq⟩ | ⟨⟨_, hgt⟩, _⟩)⟩
        · have hlog_le : Nat.log 2 (i + 1) ≤ Nat.log 2 k := Nat.log_mono_right (by omega)
          exact ⟨Nat.log 2 (i + 1), by omega, by omega⟩
        · exact absurd hgt hbig
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨hmem, hpos, hlog⟩ := hpow_set j (by omega)
        exact ⟨Finset.mem_range.mp hmem, Or.inl ⟨hpos, hlog⟩⟩
    rw [hfilt_eq, hpow_card]
    simp [vtParityCount, hkne, p, hbig]

private lemma binary_sum_pow_two (n p : ℕ) (hn : n < 2 ^ (p + 1)) :
    ∑ j ∈ Finset.range (p + 1), 2 ^ j * ((n / 2 ^ j) % 2) = n := by
  induction p generalizing n with
  | zero =>
    have hn2 : n < 2 := by simpa using hn
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one, one_mul]
    exact Nat.mod_eq_of_lt hn2
  | succ q ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, one_mul]
    have hq_lt : n / 2 < 2 ^ (q + 1) := by
      rw [pow_succ'] at hn
      omega
    have hih := ih (n / 2) hq_lt
    have hmul : (∑ x ∈ Finset.range (q + 1), 2 ^ (x + 1) * ((n / 2 ^ (x + 1)) % 2)) =
        2 * ∑ x ∈ Finset.range (q + 1), 2 ^ x * (((n / 2) / 2 ^ x) % 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ x)]
      ring
    rw [hmul, hih]
    omega

private lemma vtPlaceMsgAux_getElem_parity_zero (m k i rem : ℕ) (msg : List (ZMod 2))
    (j : ℕ) (hj : j < rem) (hp : vtIsParityPos m k (i + j + 1) = true) :
    (vtPlaceMsgAux m k i rem msg).1[j]'(by
      rw [(vtPlaceMsgAux_len_steps _ _ _ _ _).1]; exact hj) = 0 := by
  induction rem generalizing i j msg with
  | zero => omega
  | succ r ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hp
      simp [vtPlaceMsgAux, hp]
    | succ q =>
      simp only [vtPlaceMsgAux]
      split_ifs
      · simpa [Nat.add_assoc] using ih (i + 1) msg q (by omega) (by ring_nf at hp ⊢; exact hp)
      · simpa [Nat.add_assoc] using ih (i + 1) msg.tail q (by omega) (by ring_nf at hp ⊢; exact hp)

private lemma vtFillParityAux_syndrome_add {m k d : ℕ} (hk : 1 ≤ k) (hm : m ≤ 2 * k)
    (hd : d < m) (msg : List (ZMod 2)) :
    let base := (vtPlaceMsgAux m k 0 k msg).1
    let enc := (vtFillParityAux m k d (Nat.log 2 k) 0 base).1
    vtSyndromeList enc = vtSyndromeList base + d := by
  intro base enc
  have hblen : base.length = k := (vtPlaceMsgAux_len_steps m k 0 k msg).1
  have helen : enc.length = k := by
    simpa [enc, hblen] using (vtFillParityAux_len_steps m k d (Nat.log 2 k) 0 base).1
  let fb : Fin k → ZMod 2 := fun i ↦ base[i.val]'(by omega)
  let fe : Fin k → ZMod 2 := fun i ↦ enc[i.val]'(by omega)
  have hfb : List.ofFn fb = base := List.ext_getElem (by simp [hblen]) fun i _ _ ↦ by simp [fb]
  have hfe : List.ofFn fe = enc := List.ext_getElem (by simp [helen]) fun i _ _ ↦ by simp [fe]
  rw [← hfb, ← hfe, vtSyndromeList_ofFn fb, vtSyndromeList_ofFn fe,
    TauCeti.vtSyndrome_one_eq, TauCeti.vtSyndrome_one_eq]
  have hfill_get : ∀ (l : List (ZMod 2)) (i₀ j : ℕ) (hj : j < l.length),
      (vtFillParityAux m k d (Nat.log 2 k) i₀ l).1[j]'(by
        rw [(vtFillParityAux_len_steps _ _ _ _ _ _).1]; exact hj) =
        if 2 ^ (Nat.log 2 k + 1) < m ∧ i₀ + j + 1 = k then
          if 2 ^ (Nat.log 2 k + 1) ≤ d then 1 else 0
        else if 0 < i₀ + j + 1 ∧ 2 ^ Nat.log 2 (i₀ + j + 1) = i₀ + j + 1 then
          let d' := if 2 ^ (Nat.log 2 k + 1) < m ∧ 2 ^ (Nat.log 2 k + 1) ≤ d then d - k else d
          if (d' / 2 ^ Nat.log 2 (i₀ + j + 1)) % 2 = 1 then 1 else 0
        else l[j]'hj := by
    intro l i₀ j hj
    induction l generalizing i₀ j with
    | nil => simp at hj
    | cons b l ih =>
      cases j with
      | zero => simp [vtFillParityAux]
      | succ q =>
        simp only [vtFillParityAux, List.getElem_cons_succ]
        have h1 := ih (i₀ + 1) q (by simpa using hj)
        have ha : i₀ + 1 + q + 1 = i₀ + (q + 1) + 1 := by omega
        simpa [ha] using h1
  let p := Nat.log 2 k
  have hp_le : 2 ^ p ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hp1_gt : k < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by omega) k
  have hterm : ∀ i : Fin k,
      (i.val + 1) * (fe i).val =
        (i.val + 1) * (fb i).val +
        if vtIsParityPos m k (i.val + 1) then (i.val + 1) * (fe i).val else 0 := by
    intro i
    by_cases hp : vtIsParityPos m k (i.val + 1) = true
    · have hfb0 : fb i = 0 := by
        simpa [fb] using vtPlaceMsgAux_getElem_parity_zero m k 0 k msg i.val i.isLt
          (by simpa using hp)
      have hfbv : (fb i).val = 0 := by rw [hfb0]; rfl
      simp [hp, hfbv]
    · have hpf : vtIsParityPos m k (i.val + 1) = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      have h1 : (2 ^ (Nat.log 2 k + 1) < m ∧ i.val + 1 = k) = False := eq_false fun ⟨hbig, heq⟩ ↦ by
        apply hp
        simp only [vtIsParityPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        right
        exact ⟨⟨by omega, hbig⟩, heq⟩
      have h2 : (0 < i.val + 1 ∧ 2 ^ Nat.log 2 (i.val + 1) = i.val + 1) = False :=
        eq_false fun ⟨hpos, heq⟩ ↦ by
          apply hp
          simp only [vtIsParityPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq]
          left
          exact ⟨hpos, heq⟩
      have hfe_eq : fe i = fb i := by
        have hfg := hfill_get base 0 i.val (by omega)
        simp only [zero_add] at hfg
        simp only [h1, h2, ↓reduceIte] at hfg
        exact hfg
      rw [hfe_eq, add_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
  congr 1
  let d' := if 2 ^ (p + 1) < m ∧ 2 ^ (p + 1) ≤ d then d - k else d
  have hd'_lt : d' < 2 ^ (p + 1) := by
    by_cases huse : 2 ^ (p + 1) < m ∧ 2 ^ (p + 1) ≤ d
    · have hcond : (2 ^ (p + 1) < m ∧ 2 ^ (p + 1) ≤ d) = True := eq_true huse
      simp only [d', hcond, ↓reduceIte]
      omega
    · have hcond : (2 ^ (p + 1) < m ∧ 2 ^ (p + 1) ≤ d) = False := eq_false huse
      simp only [d', hcond, ↓reduceIte]
      by_cases hbig : 2 ^ (p + 1) < m <;> omega
  have hsum_d' : ∑ j ∈ Finset.range (p + 1), 2 ^ j * ((d' / 2 ^ j) % 2) = d' :=
    binary_sum_pow_two d' p hd'_lt
  have hpow_term : ∀ j (hj : j ∈ Finset.range (p + 1)),
      let idx : Fin k := ⟨2 ^ j - 1, by
        have hjl : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow_le : 2 ^ j ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hjl
        omega⟩
      (idx.val + 1) * (fe idx).val = 2 ^ j * ((d' / 2 ^ j) % 2) := by
    intro j hj
    have hjl : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpow_le : 2 ^ j ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hjl
    have idx_add : (2 ^ j - 1) + 1 = 2 ^ j := by omega
    have hnot_k : (2 ^ (Nat.log 2 k + 1) < m ∧ (2 ^ j - 1) + 1 = k) = False :=
      eq_false fun ⟨hbig, heq⟩ ↦ by
        have hk_eq : k = 2 ^ j := by omega
        have h2k : 2 * k ≤ 2 ^ (p + 1) := by
          rw [hk_eq]
          calc 2 * 2 ^ j = 2 ^ (j + 1) := by ring
            _ ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hbig' : 2 ^ (p + 1) < m := hbig
        omega
    have hpow2_eq :
        (0 < (2 ^ j - 1) + 1 ∧ 2 ^ Nat.log 2 ((2 ^ j - 1) + 1) = (2 ^ j - 1) + 1) = True :=
      eq_true ⟨by omega, by rw [idx_add, Nat.log_pow (by omega)]⟩
    have hfg := hfill_get base 0 (2 ^ j - 1) (by omega)
    simp only [zero_add] at hfg
    simp only [hnot_k, hpow2_eq, ↓reduceIte] at hfg
    have hlog_idx : Nat.log 2 ((2 ^ j - 1) + 1) = j := by
      rw [idx_add, Nat.log_pow (by omega)]
    have hfe_val : fe ⟨2 ^ j - 1, by omega⟩ = if (d' / 2 ^ j) % 2 = 1 then 1 else 0 := by
      rw [hlog_idx] at hfg
      exact hfg
    dsimp only
    rw [hfe_val, idx_add]
    rcases Nat.mod_two_eq_zero_or_one (d' / 2 ^ j) with h0 | h1
    · simp [h0]
    · simp [h1]; rfl
  let powFin : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ 2 ^ Nat.log 2 (i.val + 1) = i.val + 1
  have hpow_sum : (∑ i ∈ powFin,
      if vtIsParityPos m k (i.val + 1) then (i.val + 1) * (fe i).val else 0) = d' := by
    rw [← hsum_d']
    symm
    refine Finset.sum_bij (fun j hj ↦ ⟨2 ^ j - 1, by
        have hjl := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow_le := Nat.pow_le_pow_right (n := 2) (by omega) hjl
        omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      have hjl := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hadd : (2 ^ j - 1) + 1 = 2 ^ j := by omega
      simp only [powFin, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hadd, Nat.log_pow (by omega)]
    · intro a _ b _ hab
      simp only [Fin.mk.injEq] at hab
      have ha1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      have hpow_eq : (2 : ℕ) ^ a = 2 ^ b := by omega
      exact Nat.pow_right_injective (by omega) hpow_eq
    · intro i hi
      simp only [powFin, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlog_le : Nat.log 2 (i.val + 1) ≤ p := Nat.log_mono_right (by omega)
      refine ⟨Nat.log 2 (i.val + 1), Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
      dsimp only
      omega
    · intro j hj
      have hjl := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hpow_le := Nat.pow_le_pow_right (n := 2) (by omega) hjl
      have hadd : (2 ^ j - 1) + 1 = 2 ^ j := by omega
      have hp_true : vtIsParityPos m k ((2 ^ j - 1) + 1) = true := by
        simp only [vtIsParityPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        left
        refine ⟨by omega, ?_⟩
        rw [hadd, Nat.log_pow (by omega)]
      dsimp only
      simp only [hp_true, ↓reduceIte]
      exact (hpow_term j hj).symm
  by_cases hbig : 2 ^ (p + 1) < m
  · have h2k : 2 ^ p < k := by
      by_contra hle
      have hkeq : k = 2 ^ p := by omega
      have h2keq : 2 * k = 2 ^ (p + 1) := by rw [hkeq, pow_succ']
      omega
    let ik : Fin k := ⟨k - 1, by omega⟩
    have hik_not_pow : ik ∉ powFin := by
      intro hmem
      simp only [powFin, Finset.mem_filter, Finset.mem_univ, true_and, ik] at hmem
      have hik_add : k - 1 + 1 = k := by omega
      rw [hik_add] at hmem
      change 2 ^ p = k at hmem
      omega
    have huniv : ∀ i : Fin k, i ∉ insert ik powFin → vtIsParityPos m k (i.val + 1) = false := by
      intro i hi
      by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      apply hi
      simp only [vtIsParityPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at htrue
      rcases htrue with ⟨_, heq⟩ | ⟨_, heq⟩
      · rw [Finset.mem_insert]
        right
        simp only [powFin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact heq
      · rw [Finset.mem_insert]
        left
        exact Fin.ext (by dsimp only [ik]; omega)
    have hsum_all : (∑ i : Fin k, if vtIsParityPos m k (i.val + 1) then (i.val + 1) * (fe i).val
        else 0) =
        ∑ i ∈ insert ik powFin,
          if vtIsParityPos m k (i.val + 1) then (i.val + 1) * (fe i).val else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro i _ hi
      simp only [huniv i hi, Bool.false_eq_true, ↓reduceIte]
    rw [hsum_all, Finset.sum_insert hik_not_pow, hpow_sum]
    have hik_p : vtIsParityPos m k (ik.val + 1) = true := by
      simp only [vtIsParityPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        ik]
      right; exact ⟨⟨hk, hbig⟩, by omega⟩
    have hfg := hfill_get base 0 (k - 1) (by omega)
    have hcond_k : (2 ^ (Nat.log 2 k + 1) < m ∧ 0 + (k - 1) + 1 = k) = True :=
      eq_true ⟨hbig, by omega⟩
    simp only [hcond_k, ↓reduceIte] at hfg
    have hfe_k : fe ik = if 2 ^ (p + 1) ≤ d then 1 else 0 := hfg
    simp only [hik_p, ↓reduceIte, hfe_k]
    have hik_add : ik.val + 1 = k := by simp [ik]; omega
    rw [hik_add]
    by_cases hdle : 2 ^ (p + 1) ≤ d
    · have h1v : (1 : ZMod 2).val = 1 := rfl
      have hpair : (2 ^ (p + 1) < m ∧ 2 ^ (p + 1) ≤ d) = True := eq_true ⟨hbig, hdle⟩
      simp only [hdle, ↓reduceIte, h1v, mul_one]
      simp only [d', hpair, ↓reduceIte]
      omega
    · have h0v : (0 : ZMod 2).val = 0 := rfl
      have hnpair : (2 ^ (p + 1) < m ∧ 2 ^ (p + 1) ≤ d) = False := eq_false (by omega)
      simp only [hdle, ↓reduceIte, h0v, mul_zero, zero_add]
      simp only [d', hnpair, ↓reduceIte]
  · have huniv : ∀ i : Fin k, i ∉ powFin → vtIsParityPos m k (i.val + 1) = false := by
      intro i hi
      by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      apply hi
      simp only [vtIsParityPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at htrue
      rcases htrue with ⟨_, heq⟩ | ⟨⟨_, hgt⟩, _⟩
      · simp only [powFin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact heq
      · exact absurd hgt hbig
    have hsum_all : (∑ i : Fin k, if vtIsParityPos m k (i.val + 1) then (i.val + 1) * (fe i).val
        else 0) =
        ∑ i ∈ powFin,
          if vtIsParityPos m k (i.val + 1) then (i.val + 1) * (fe i).val else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro i _ hi
      simp only [huniv i hi, Bool.false_eq_true, ↓reduceIte]
    rw [hsum_all, hpow_sum]
    have hnpair : (2 ^ (p + 1) < m ∧ 2 ^ (p + 1) ≤ d) = False := eq_false (by omega)
    simp only [d', hnpair, ↓reduceIte]

private lemma mod_add_deficit {m s a : ℕ} (hm : 0 < m) (ha : a < m) :
    (s + (a + m - s % m) % m) % m = a := by
  have hs : s % m < m := Nat.mod_lt _ hm
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
    show s % m + (a + m - s % m) = a + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem vtSystematicEncode_mem {m k : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * k)
    (a : ZMod m) (msg : List (ZMod 2)) :
    (fun i : Fin k ↦
      (vtSystematicEncode m k a msg)[i.val]'(by rw [vtSystematicEncode_length]; exact i.isLt)) ∈
        vtCodeMod m k a := by
  let _ : NeZero m := ⟨by omega⟩
  have hlen : (vtSystematicEncode m k a msg).length = k := vtSystematicEncode_length m k a msg
  let encFn : Fin k → ZMod 2 := fun i ↦
    (vtSystematicEncode m k a msg)[i.val]'(by rw [hlen]; exact i.isLt)
  have hofFn : List.ofFn encFn = vtSystematicEncode m k a msg :=
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [encFn]
  rw [mem_vtCodeMod_iff, ← vtSyndromeList_ofFn encFn, hofFn]
  simp only [vtSystematicEncode, vtSystematicEncodeWithCost, vtScanWithCost_fst]
  set base := (vtPlaceMsgAux m k 0 k msg).1
  set d := (a.val + m - vtSyndromeList base % m) % m
  have hd : d < m := Nat.mod_lt _ hm1
  have hadd := vtFillParityAux_syndrome_add (msg := msg) hk hm2 hd
  have hmod_enc : vtSyndromeList (vtFillParityAux m k d (Nat.log 2 k) 0 base).1 % m = a.val := by
    rw [hadd]
    exact mod_add_deficit hm1 a.val_lt
  exact ZMod.val_injective m (by rw [ZMod.val_natCast, hmod_enc])

theorem vtSystematicEncode_extractMsg {m k : ℕ} (hk : 1 ≤ k) (hm : m ≤ 2 * k)
    (a : ZMod m) (msg : List (ZMod 2)) (hmsg : msg.length = vtDataCount m k) :
    vtExtractMsg m k (vtSystematicEncode m k a msg) = msg := by
  simp only [vtExtractMsg, vtSystematicEncode, vtSystematicEncodeWithCost]
  rw [vtExtractMsgAux_fill, vtExtractMsgAux_place]
  have h1 := countParity_add_nonParity m k 0 k
  have h2 := countParity_eq_vtParityCount hk hm
  simp only [vtDataCount] at hmsg
  omega

theorem vtSystematicEncode_injective {m k : ℕ} (hk : 1 ≤ k) (hm : m ≤ 2 * k) (a : ZMod m) :
    Set.InjOn (vtSystematicEncode m k a) {msg : List (ZMod 2) | msg.length = vtDataCount m k} := by
  intro u hu v hv huv
  have hu' := vtSystematicEncode_extractMsg hk hm a u hu
  have hv' := vtSystematicEncode_extractMsg hk hm a v hv
  rw [← hu', huv, hv']

end SystematicEncoder

end CodingTheory
