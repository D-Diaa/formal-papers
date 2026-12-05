module

public import PaperLib.Analysis.Asymptotics.Degree
public import PaperLib.Optimization.Convex.ConvexBifunction.UpperAdd
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.PiLex

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Iterated Logarithmic and Logexponential Asymptotic Degrees

This module defines the iterated logarithmic asymptotic degree (`logDegreeOn`, `logDegree`),
the logexponential asymptotic degree (`logExpDegreeOn`, `logExpDegree`), and the lower
logexponential asymptotic degree (`lowerLogExpDegreeOn`, `lowerLogExpDegree`) of real-valued
functions along an unbounded subset `X ⊆ ℝ`, valued in `Lex (ℕ → EReal)`, together with
sequence order, canonical logexponential sequence addition (`logExpSeqAdd`, `logExpLexAdd`),
restricted product characterizations, congruence laws, and the bridge between iterated
logarithmic and logexponential degrees.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Topology

namespace Asymptotics

section SequenceOrderAndArithmetic

/-- The smallest index `k : ℕ` where `d k ≠ e k`, or `⊤ : ℕ∞` when `d = e`. -/
noncomputable def firstDiffIdx (d e : ℕ → EReal) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | d k ≠ e k})

/-- Definitional formula for `firstDiffIdx`. -/
theorem firstDiffIdx_def (d e : ℕ → EReal) :
    firstDiffIdx d e = sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | d k ≠ e k}) := by rfl

/-- `firstDiffIdx d e = ⊤` if and only if `d = e`. -/
theorem firstDiffIdx_eq_top_iff {d e : ℕ → EReal} : firstDiffIdx d e = ⊤ ↔ d = e := by
  rw [firstDiffIdx_def, sInf_eq_top]
  refine ⟨fun h ↦ funext fun k ↦ by_contra fun hne ↦
    ENat.natCast_ne_top k (h (k : ℕ∞) ⟨k, hne, rfl⟩), ?_⟩
  rintro rfl a ⟨k, hk, _⟩; exact absurd rfl hk

/-- The first difference index of a sequence with itself is `⊤`. -/
@[simp] theorem firstDiffIdx_self (d : ℕ → EReal) : firstDiffIdx d d = ⊤ :=
  firstDiffIdx_eq_top_iff.mpr rfl

/-- `firstDiffIdx` is symmetric in its two arguments. -/
theorem firstDiffIdx_symm (d e : ℕ → EReal) : firstDiffIdx d e = firstDiffIdx e d := by
  rw [firstDiffIdx_def, firstDiffIdx_def]; congr 1; ext k; simp [ne_comm]

/-- If `k < firstDiffIdx d e`, then `d k = e k`. -/
theorem eq_of_lt_firstDiffIdx {d e : ℕ → EReal} {k : ℕ} (hk : (k : ℕ∞) < firstDiffIdx d e) :
    d k = e k :=
  by_contra fun hne ↦ not_lt_of_ge (by rw [firstDiffIdx_def]; exact sInf_le ⟨k, hne, rfl⟩) hk

/-- `(k : ℕ∞) < firstDiffIdx d e` if and only if `d` and `e` agree on all indices `j ≤ k`. -/
theorem lt_firstDiffIdx_iff {d e : ℕ → EReal} {k : ℕ} :
    (k : ℕ∞) < firstDiffIdx d e ↔ ∀ j ≤ k, d j = e j := by
  refine ⟨fun hk j hj ↦ eq_of_lt_firstDiffIdx (lt_of_le_of_lt (Nat.cast_le.mpr hj) hk), fun h ↦ ?_⟩
  refine lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) ?_
  rw [firstDiffIdx_def]; refine le_sInf ?_
  rintro _ ⟨j, hj, rfl⟩
  by_contra hlt; push Not at hlt
  exact hj (h j (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)))

private lemma exists_firstDiffIdx_of_ne {d e : ℕ → EReal} (hne : d ≠ e) :
    ∃ n : ℕ, (∀ j < n, d j = e j) ∧ d n ≠ e n := by
  classical
  have hex : ∃ k : ℕ, d k ≠ e k := by_contra fun hall ↦ by push Not at hall; exact hne (funext hall)
  exact ⟨Nat.find hex, fun j hj ↦ not_not.mp (Nat.find_min hex hj), Nat.find_spec hex⟩

private lemma toLex_lt_iff_exists {d e : ℕ → EReal} :
    toLex d < toLex e ↔ ∃ n : ℕ, (∀ j < n, d j = e j) ∧ d n < e n := by rfl

/-- Characterization of non-strict lexicographic inequality via first differences. -/
theorem toLex_le_iff_forall_first {d e : ℕ → EReal} :
    toLex d ≤ toLex e ↔ ∀ n : ℕ, (∀ j < n, d j = e j) → d n ≤ e n := by
  constructor
  · intro hle n hpre
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hde : d = e := congrArg ofLex heq; rw [hde]
    · obtain ⟨m, hmpre, hmlt⟩ := toLex_lt_iff_exists.mp hlt
      rcases lt_trichotomy n m with hnm | rfl | hmn
      · exact (hmpre n hnm).le
      · exact hmlt.le
      · exact absurd (hpre m hmn) hmlt.ne
  · intro h
    by_cases heq : d = e
    · rw [heq]
    · obtain ⟨n, hpre, hne⟩ := exists_firstDiffIdx_of_ne heq
      exact le_of_lt (toLex_lt_iff_exists.mpr ⟨n, hpre, lt_of_le_of_ne (h n hpre) hne⟩)

/-- Coordinatewise upper-semicontinuous addition on `ℕ → EReal`. -/
noncomputable def seqUpperAdd (d e : ℕ → EReal) : ℕ → EReal :=
  fun k ↦ PaperLib.EReal.upperAdd (d k) (e k)

/-- Coordinatewise lower-semicontinuous subtraction on `ℕ → EReal`. -/
noncomputable def seqLowerSub (d e : ℕ → EReal) : ℕ → EReal := fun k ↦ d k - e k

/-- Coordinatewise negation on `ℕ → EReal`. -/
noncomputable def seqNeg (d : ℕ → EReal) : ℕ → EReal := fun k ↦ -(d k)

/-- Sequence agreeing with `v : List EReal` on `k < v.length` and taking value `c` thereafter. -/
def constTailSeq (v : List EReal) (c : EReal) : ℕ → EReal := fun k ↦ v.getD k c

/-- Sequence agreeing with `v : List EReal` on `k < v.length` and equal to `0` thereafter. -/
noncomputable def finTailSeq (v : List EReal) : ℕ → EReal := constTailSeq v 0

/-- Definitional formula for `seqUpperAdd`. -/
theorem seqUpperAdd_def (d e : ℕ → EReal) :
    seqUpperAdd d e = fun k ↦ PaperLib.EReal.upperAdd (d k) (e k) := by rfl

/-- Evaluation of `seqUpperAdd` at coordinate `k`. -/
@[simp] theorem seqUpperAdd_apply (d e : ℕ → EReal) (k : ℕ) :
    seqUpperAdd d e k = PaperLib.EReal.upperAdd (d k) (e k) := by rfl

/-- Definitional formula for `seqLowerSub`. -/
theorem seqLowerSub_def (d e : ℕ → EReal) :
    seqLowerSub d e = fun k ↦ d k - e k := by rfl

/-- Evaluation of `seqLowerSub` at coordinate `k`. -/
@[simp] theorem seqLowerSub_apply (d e : ℕ → EReal) (k : ℕ) :
    seqLowerSub d e k = d k - e k := by rfl

/-- Definitional formula for `seqNeg`. -/
theorem seqNeg_def (d : ℕ → EReal) : seqNeg d = fun k ↦ -(d k) := by rfl

/-- Evaluation of `seqNeg` at coordinate `k`. -/
@[simp] theorem seqNeg_apply (d : ℕ → EReal) (k : ℕ) : seqNeg d k = -(d k) := by rfl

/-- Definitional formula for `constTailSeq`. -/
theorem constTailSeq_def (v : List EReal) (c : EReal) :
    constTailSeq v c = fun k ↦ v.getD k c := by rfl

/-- Evaluation of `constTailSeq` at coordinate `k`. -/
@[simp] theorem constTailSeq_apply (v : List EReal) (c : EReal) (k : ℕ) :
    constTailSeq v c k = v.getD k c := by rfl

/-- Definitional formula for `finTailSeq`. -/
theorem finTailSeq_def (v : List EReal) : finTailSeq v = constTailSeq v 0 := by rfl

/-- Evaluation of `finTailSeq` at coordinate `k`. -/
@[simp] theorem finTailSeq_apply (v : List EReal) (k : ℕ) : finTailSeq v k = v.getD k 0 := by rfl

/-- `finTailSeq` shifts under list `cons`. -/
theorem finTailSeq_cons_succ (a : EReal) (v : List EReal) (k : ℕ) :
    finTailSeq (a :: v) (k + 1) = finTailSeq v k := by simp [finTailSeq_apply]

/-- `seqUpperAdd` is commutative. -/
theorem seqUpperAdd_comm (d e : ℕ → EReal) : seqUpperAdd d e = seqUpperAdd e d := by
  ext k; exact PaperLib.EReal.upperAdd_comm (d k) (e k)

/-- `seqUpperAdd` on real sequences agrees with real addition. -/
theorem seqUpperAdd_coe_apply (d e : ℕ → ℝ) (k : ℕ) :
    seqUpperAdd (fun j ↦ (d j : EReal)) (fun j ↦ (e j : EReal)) k =
      ((d k + e k : ℝ) : EReal) := by
  simp [seqUpperAdd_apply]

/-- `seqLowerSub` on real sequences agrees with real subtraction. -/
theorem seqLowerSub_coe_apply (d e : ℕ → ℝ) (k : ℕ) :
    seqLowerSub (fun j ↦ (d j : EReal)) (fun j ↦ (e j : EReal)) k =
      ((d k - e k : ℝ) : EReal) := by
  simp [seqLowerSub_apply, EReal.coe_sub]

/-- `seqNeg` is an involution. -/
theorem seqNeg_involutive : Function.Involutive seqNeg := fun d ↦ by ext k; simp [seqNeg_apply]

/-- Double coordinatewise negation is the identity. -/
@[simp] theorem seqNeg_seqNeg (d : ℕ → EReal) : seqNeg (seqNeg d) = d := seqNeg_involutive d

section LogExpSeqAddition

/-- Canonical logexponential addition on extended-real sequences `ℕ → EReal`.
If all entries of `d` and `e` are finite, it acts coordinatewise as `d k + e k`.
Otherwise, at the least index `n` where either sequence hits `⊥` or `⊤`, coordinates
`k < n` are added as `d k + e k`, while the tail `k ≥ n` is taken from the lexicographically
larger shifted tail when `d n = ⊤ ∨ e n = ⊤` and the smaller shifted tail otherwise. -/
noncomputable def logExpSeqAdd (d e : ℕ → EReal) : ℕ → EReal := by
  classical
  exact if h : ∃ k : ℕ, d k = ⊥ ∨ d k = ⊤ ∨ e k = ⊥ ∨ e k = ⊤ then
    let n := Nat.find h
    fun k ↦
      if k < n then d k + e k
      else if d n = ⊤ ∨ e n = ⊤ then
        ofLex (max (toLex (fun j ↦ d (n + j))) (toLex (fun j ↦ e (n + j)))) (k - n)
      else
        ofLex (min (toLex (fun j ↦ d (n + j))) (toLex (fun j ↦ e (n + j)))) (k - n)
  else
    fun k ↦ d k + e k

/-- Canonical logexponential addition on `Lex (ℕ → EReal)`. -/
noncomputable def logExpLexAdd (d e : Lex (ℕ → EReal)) : Lex (ℕ → EReal) :=
  toLex (logExpSeqAdd (ofLex d) (ofLex e))

/-- Definitional formula for `logExpSeqAdd`. -/
theorem logExpSeqAdd_def (d e : ℕ → EReal) :
    logExpSeqAdd d e = by
      classical
      exact if h : ∃ k : ℕ, d k = ⊥ ∨ d k = ⊤ ∨ e k = ⊥ ∨ e k = ⊤ then
        let n := Nat.find h
        fun k ↦
          if k < n then d k + e k
          else if d n = ⊤ ∨ e n = ⊤ then
            ofLex (max (toLex (fun j ↦ d (n + j))) (toLex (fun j ↦ e (n + j)))) (k - n)
          else
            ofLex (min (toLex (fun j ↦ d (n + j))) (toLex (fun j ↦ e (n + j)))) (k - n)
      else
        fun k ↦ d k + e k := by rfl

/-- Definitional formula for `logExpLexAdd`. -/
theorem logExpLexAdd_def (d e : Lex (ℕ → EReal)) :
    logExpLexAdd d e = toLex (logExpSeqAdd (ofLex d) (ofLex e)) := by rfl

/-- When all coordinates of `d` and `e` are finite, `logExpSeqAdd` acts coordinatewise. -/
theorem logExpSeqAdd_of_forall_finite {d e : ℕ → EReal}
    (hd : ∀ k, d k ≠ ⊥ ∧ d k ≠ ⊤) (he : ∀ k, e k ≠ ⊥ ∧ e k ≠ ⊤) (k : ℕ) :
    logExpSeqAdd d e k = d k + e k := by
  classical
  have hnot : ¬ ∃ m : ℕ, d m = ⊥ ∨ d m = ⊤ ∨ e m = ⊥ ∨ e m = ⊤ := by
    rintro ⟨m, hm | hm | hm | hm⟩
    · exact (hd m).1 hm
    · exact (hd m).2 hm
    · exact (he m).1 hm
    · exact (he m).2 hm
  rw [logExpSeqAdd_def]; simp only [hnot, ↓reduceDIte]

/-- `logExpSeqAdd` is commutative. -/
theorem logExpSeqAdd_comm (d e : ℕ → EReal) : logExpSeqAdd d e = logExpSeqAdd e d := by
  classical
  ext k
  rw [logExpSeqAdd_def, logExpSeqAdd_def]
  have hiff : ∀ m : ℕ, (d m = ⊥ ∨ d m = ⊤ ∨ e m = ⊥ ∨ e m = ⊤) ↔
      (e m = ⊥ ∨ e m = ⊤ ∨ d m = ⊥ ∨ d m = ⊤) := fun _ ↦ by tauto
  by_cases h1 : ∃ m : ℕ, d m = ⊥ ∨ d m = ⊤ ∨ e m = ⊥ ∨ e m = ⊤
  · have h2 : ∃ m : ℕ, e m = ⊥ ∨ e m = ⊤ ∨ d m = ⊥ ∨ d m = ⊤ :=
      let ⟨m, hm⟩ := h1; ⟨m, (hiff m).mp hm⟩
    simp only [h1, h2, ↓reduceDIte]
    have hfind : Nat.find h1 = Nat.find h2 := Nat.find_congr' (hiff _)
    rw [hfind]
    split_ifs with hlt htop1 htop2
    · exact add_comm _ _
    · rw [max_comm]
    · exact absurd (by tauto) htop2
    · exact absurd (by tauto) htop1
    · rw [min_comm]
  · have h2 : ¬ ∃ m : ℕ, e m = ⊥ ∨ e m = ⊤ ∨ d m = ⊥ ∨ d m = ⊤ :=
      fun ⟨m, hm⟩ ↦ h1 ⟨m, (hiff m).mpr hm⟩
    simp only [h1, h2, ↓reduceDIte]
    exact add_comm _ _

/-- `logExpLexAdd` is commutative. -/
theorem logExpLexAdd_comm (d e : Lex (ℕ → EReal)) : logExpLexAdd d e = logExpLexAdd e d := by
  rw [logExpLexAdd_def, logExpLexAdd_def, logExpSeqAdd_comm]

/-- For `k < n` where all coordinates below `n` of both `d` and `e` are finite,
`logExpSeqAdd d e k = d k + e k`. -/
theorem logExpSeqAdd_apply_lt {d e : ℕ → EReal} {n k : ℕ}
    (hd : ∀ j < n, d j ≠ ⊥ ∧ d j ≠ ⊤) (he : ∀ j < n, e j ≠ ⊥ ∧ e j ≠ ⊤) (hk : k < n) :
    logExpSeqAdd d e k = d k + e k := by
  classical
  rw [logExpSeqAdd_def]
  split_ifs with h
  · have hle : n ≤ Nat.find h := by
      by_contra hlt; push Not at hlt
      rcases Nat.find_spec h with hm | hm | hm | hm
      · exact (hd _ hlt).1 hm
      · exact (hd _ hlt).2 hm
      · exact (he _ hlt).1 hm
      · exact (he _ hlt).2 hm
    simp only [lt_of_lt_of_le hk hle, ↓reduceIte]
  · rfl

/-- At or past the first non-finite index `n`, when `d n = ⊤ ∨ e n = ⊤`,
`logExpSeqAdd d e` follows the lexicographically larger shifted tail. -/
theorem logExpSeqAdd_apply_ge_of_top {d e : ℕ → EReal} {n k : ℕ}
    (hd : ∀ j < n, d j ≠ ⊥ ∧ d j ≠ ⊤) (he : ∀ j < n, e j ≠ ⊥ ∧ e j ≠ ⊤)
    (htop : d n = ⊤ ∨ e n = ⊤) (hk : n ≤ k) :
    logExpSeqAdd d e k =
      ofLex (max (toLex (fun j ↦ d (n + j))) (toLex (fun j ↦ e (n + j)))) (k - n) := by
  classical
  have hex : ∃ m : ℕ, d m = ⊥ ∨ d m = ⊤ ∨ e m = ⊥ ∨ e m = ⊤ :=
    ⟨n, htop.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))⟩
  have hfind : Nat.find hex = n := by
    rw [Nat.find_eq_iff]
    refine ⟨htop.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h))),
      fun m hm hbad ↦ ?_⟩
    rcases hbad with h | h | h | h
    · exact (hd m hm).1 h
    · exact (hd m hm).2 h
    · exact (he m hm).1 h
    · exact (he m hm).2 h
  rw [logExpSeqAdd_def]; simp only [hex, ↓reduceDIte, hfind, not_lt.mpr hk, ↓reduceIte, htop]

/-- At or past the first non-finite index `n`, when neither `d n` nor `e n` is `⊤` and
`d n = ⊥ ∨ e n = ⊥`, `logExpSeqAdd d e` follows the lexicographically smaller shifted tail. -/
theorem logExpSeqAdd_apply_ge_of_bot {d e : ℕ → EReal} {n k : ℕ}
    (hd : ∀ j < n, d j ≠ ⊥ ∧ d j ≠ ⊤) (he : ∀ j < n, e j ≠ ⊥ ∧ e j ≠ ⊤)
    (hntop : d n ≠ ⊤ ∧ e n ≠ ⊤) (hbot : d n = ⊥ ∨ e n = ⊥) (hk : n ≤ k) :
    logExpSeqAdd d e k =
      ofLex (min (toLex (fun j ↦ d (n + j))) (toLex (fun j ↦ e (n + j)))) (k - n) := by
  classical
  have hex : ∃ m : ℕ, d m = ⊥ ∨ d m = ⊤ ∨ e m = ⊥ ∨ e m = ⊤ :=
    ⟨n, hbot.elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inl h)))⟩
  have hfind : Nat.find hex = n := by
    rw [Nat.find_eq_iff]
    refine ⟨hbot.elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inl h))), fun m hm hbad ↦ ?_⟩
    rcases hbad with h | h | h | h
    · exact (hd m hm).1 h
    · exact (hd m hm).2 h
    · exact (he m hm).1 h
    · exact (he m hm).2 h
  rw [logExpSeqAdd_def]
  simp only [hex, ↓reduceDIte, hfind, not_lt.mpr hk, ↓reduceIte, not_or.mpr hntop]

/-- Adding the zero sequence on the right leaves any sequence `d : ℕ → EReal` unchanged. -/
@[simp] theorem logExpSeqAdd_zero_right (d : ℕ → EReal) :
    logExpSeqAdd d (fun _ ↦ 0) = d := by
  classical
  ext k
  rw [logExpSeqAdd_def]
  by_cases hex : ∃ m : ℕ, d m = ⊥ ∨ d m = ⊤ ∨ (0 : EReal) = ⊥ ∨ (0 : EReal) = ⊤
  · simp only [hex, ↓reduceDIte]
    set n := Nat.find hex
    split_ifs with hlt htop
    · exact add_zero _
    · have hdn : d n = ⊤ := htop.resolve_right EReal.zero_ne_top
      have hgt : toLex (fun _ : ℕ ↦ (0 : EReal)) < toLex (fun j ↦ d (n + j)) :=
        toLex_lt_iff_exists.mpr ⟨0, fun _ h ↦ absurd h (Nat.not_lt_zero _), by simp [hdn]⟩
      rw [max_eq_left hgt.le]
      exact congrArg d (Nat.add_sub_of_le (not_lt.mp hlt))
    · have hspec : d n = ⊥ ∨ d n = ⊤ ∨ (0 : EReal) = ⊥ ∨ (0 : EReal) = ⊤ := Nat.find_spec hex
      have hdn : d n = ⊥ := by
        rcases hspec with hb | ht | h0b | h0t
        · exact hb
        · exact absurd (Or.inl ht) htop
        · exact absurd h0b EReal.zero_ne_bot
        · exact absurd h0t EReal.zero_ne_top
      have hlt_lex : toLex (fun j ↦ d (n + j)) < toLex (fun _ : ℕ ↦ (0 : EReal)) :=
        toLex_lt_iff_exists.mpr ⟨0, fun _ h ↦ absurd h (Nat.not_lt_zero _), by simp [hdn]⟩
      rw [min_eq_left hlt_lex.le]
      exact congrArg d (Nat.add_sub_of_le (not_lt.mp hlt))
  · simp only [hex, ↓reduceDIte]; exact add_zero _

/-- Adding the zero sequence on the left leaves any sequence `d : ℕ → EReal` unchanged. -/
@[simp] theorem logExpSeqAdd_zero_left (d : ℕ → EReal) :
    logExpSeqAdd (fun _ ↦ 0) d = d := by
  rw [logExpSeqAdd_comm, logExpSeqAdd_zero_right]

/-- Adding the zero sequence on the right leaves any element of `Lex (ℕ → EReal)` unchanged. -/
@[simp] theorem logExpLexAdd_zero_right (d : Lex (ℕ → EReal)) :
    logExpLexAdd d (toLex (fun _ ↦ 0)) = d := by
  rw [logExpLexAdd_def, ofLex_toLex, logExpSeqAdd_zero_right, toLex_ofLex]

/-- Adding the zero sequence on the left leaves any element of `Lex (ℕ → EReal)` unchanged. -/
@[simp] theorem logExpLexAdd_zero_left (d : Lex (ℕ → EReal)) :
    logExpLexAdd (toLex (fun _ ↦ 0)) d = d := by
  rw [logExpLexAdd_comm, logExpLexAdd_zero_right]

/-- On finitely-supported lists of finite extended reals, `logExpSeqAdd` acts coordinatewise. -/
theorem logExpSeqAdd_finTailSeq {u v : List EReal}
    (hu : ∀ a ∈ u, a ≠ ⊥ ∧ a ≠ ⊤) (hv : ∀ b ∈ v, b ≠ ⊥ ∧ b ≠ ⊤) (k : ℕ) :
    logExpSeqAdd (finTailSeq u) (finTailSeq v) k = finTailSeq u k + finTailSeq v k := by
  refine logExpSeqAdd_of_forall_finite (fun j ↦ ?_) (fun j ↦ ?_) k
  · rw [finTailSeq_apply, List.getD_eq_getElem?_getD]
    rcases h : u[j]? with _ | a
    · exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
    · exact hu a (List.mem_of_getElem? h)
  · rw [finTailSeq_apply, List.getD_eq_getElem?_getD]
    rcases h : v[j]? with _ | b
    · exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
    · exact hv b (List.mem_of_getElem? h)

end LogExpSeqAddition

/-- Restricted product predicate for iterated logarithmic degree sequences: once a coordinate
hits `⊤` (respectively `⊥`), all subsequent coordinates remain `⊤` (respectively `⊥`). -/
def IsRestrictedLogSeq (d : ℕ → EReal) : Prop :=
  ∀ k : ℕ, (d k = ⊤ → ∀ l ≥ k, d l = ⊤) ∧ (d k = ⊥ → ∀ l ≥ k, d l = ⊥)

/-- Equivalence characterization of `IsRestrictedLogSeq`. -/
theorem isRestrictedLogSeq_iff (d : ℕ → EReal) :
    IsRestrictedLogSeq d ↔
      ∀ k : ℕ, (d k = ⊤ → ∀ l ≥ k, d l = ⊤) ∧ (d k = ⊥ → ∀ l ≥ k, d l = ⊥) := by rfl

/-- A sequence lies in the restricted logarithmic product iff either all entries are finite or
it is finite before some threshold `k` and identically `⊤` or `⊥` from `k` onward. -/
theorem isRestrictedLogSeq_iff_finite_or_const_tail (d : ℕ → EReal) :
    IsRestrictedLogSeq d ↔
      (∀ n, d n ≠ ⊥ ∧ d n ≠ ⊤) ∨
        ∃ k, (∀ j < k, d j ≠ ⊥ ∧ d j ≠ ⊤) ∧ ((∀ j ≥ k, d j = ⊤) ∨ (∀ j ≥ k, d j = ⊥)) := by
  classical
  rw [isRestrictedLogSeq_iff]; constructor
  · intro h
    by_cases hfin : ∀ n, d n ≠ ⊥ ∧ d n ≠ ⊤
    · exact Or.inl hfin
    · right
      have hex : ∃ n, d n = ⊥ ∨ d n = ⊤ := by
        push Not at hfin; obtain ⟨n, hn⟩ := hfin
        exact by_cases (fun hb : d n = ⊥ ↦ ⟨n, Or.inl hb⟩) (fun hb ↦ ⟨n, Or.inr (hn hb)⟩)
      refine ⟨Nat.find hex, fun j hj ↦ ?_, ?_⟩
      · have hmin := Nat.find_min hex hj; push Not at hmin; exact hmin
      · rcases Nat.find_spec hex with hb | ht
        · exact Or.inr ((h (Nat.find hex)).2 hb)
        · exact Or.inl ((h (Nat.find hex)).1 ht)
  · rintro (hfin | ⟨k, hlt, htail⟩) n
    · exact ⟨fun ht ↦ absurd ht (hfin n).2, fun hb ↦ absurd hb (hfin n).1⟩
    · have hkn_of : d n = ⊤ ∨ d n = ⊥ → k ≤ n := fun h ↦ by
        by_contra hlt'; push Not at hlt'
        rcases h with ht | hb
        · exact (hlt n hlt').2 ht
        · exact (hlt n hlt').1 hb
      refine ⟨fun ht l hl ↦ ?_, fun hb l hl ↦ ?_⟩
      · have hkn := hkn_of (Or.inl ht)
        rcases htail with htop | hbot
        · exact htop l (hkn.trans hl)
        · exact absurd (ht.symm.trans (hbot n hkn)) top_ne_bot
      · have hkn := hkn_of (Or.inr hb)
        rcases htail with htop | hbot
        · exact absurd (hb.symm.trans (htop n hkn)) bot_ne_top
        · exact hbot l (hkn.trans hl)

/-- Restricted product predicate for logexponential degree sequences, encoding the tail bounds
forced after `⊤` or `⊥` entries. -/
def IsRestrictedLogExpSeq (d : ℕ → EReal) : Prop :=
  ∀ n : ℕ,
    (d n = ⊤ → toLex (finTailSeq [0, 1]) ≤ toLex (fun k ↦ d (n + 1 + k))) ∧
    (d n = ⊥ → toLex (fun k ↦ d (n + 1 + k)) ≤ toLex (finTailSeq [0, -1])) ∧
    ((d n ≠ ⊥ ∧ d n ≠ ⊤) → d (n + 1) = ⊤ →
      toLex (fun k ↦ d (n + 2 + k)) ≤ toLex (finTailSeq [1])) ∧
    ((d n ≠ ⊥ ∧ d n ≠ ⊤) → d (n + 1) = ⊥ →
      toLex (finTailSeq [-1]) ≤ toLex (fun k ↦ d (n + 2 + k)))

/-- Equivalence characterization of `IsRestrictedLogExpSeq`. -/
theorem isRestrictedLogExpSeq_iff (d : ℕ → EReal) :
    IsRestrictedLogExpSeq d ↔
      ∀ n : ℕ,
        (d n = ⊤ → toLex (finTailSeq [0, 1]) ≤ toLex (fun k ↦ d (n + 1 + k))) ∧
        (d n = ⊥ → toLex (fun k ↦ d (n + 1 + k)) ≤ toLex (finTailSeq [0, -1])) ∧
        ((d n ≠ ⊥ ∧ d n ≠ ⊤) → d (n + 1) = ⊤ →
          toLex (fun k ↦ d (n + 2 + k)) ≤ toLex (finTailSeq [1])) ∧
        ((d n ≠ ⊥ ∧ d n ≠ ⊤) → d (n + 1) = ⊥ →
          toLex (finTailSeq [-1]) ≤ toLex (fun k ↦ d (n + 2 + k))) := by rfl

private lemma toLex_splice_le_splice_iff (d t₁ t₂ : ℕ → EReal) (m : ℕ) :
    toLex (fun k ↦ if k < m then d k else t₁ (k - m)) ≤
      toLex (fun k ↦ if k < m then d k else t₂ (k - m)) ↔ toLex t₁ ≤ toLex t₂ := by
  rw [toLex_le_iff_forall_first, toLex_le_iff_forall_first]
  refine ⟨fun h n hpre ↦ ?_, fun h n hpre ↦ ?_⟩
  · have hmn := h (m + n) fun j hj ↦ by
      split_ifs with hjm
      · rfl
      · exact hpre (j - m) (by omega)
    simpa [show ¬ (m + n < m) by omega, Nat.add_sub_cancel_left] using hmn
  · split_ifs with hnm
    · exact le_rfl
    · exact h (n - m) fun j hj ↦ by
        simpa [show ¬ (m + j < m) by omega, Nat.add_sub_cancel_left] using hpre (m + j) (by omega)

private lemma splice_self (d : ℕ → EReal) (m : ℕ) :
    (fun k ↦ if k < m then d k else d (m + (k - m))) = d :=
  funext fun k ↦ by
    split_ifs with h
    · rfl
    · simp [show m + (k - m) = k by omega]

/-- Full-sequence lexicographic formulation of `IsRestrictedLogExpSeq`. -/
theorem isRestrictedLogExpSeq_iff_full_lex (d : ℕ → EReal) :
    IsRestrictedLogExpSeq d ↔
      ∀ n : ℕ,
        (d n = ⊤ →
          toLex (fun k ↦ if k < n + 1 then d k else finTailSeq [0, 1] (k - (n + 1))) ≤ toLex d) ∧
        (d n = ⊥ →
          toLex d ≤ toLex (fun k ↦ if k < n + 1 then d k else finTailSeq [0, -1] (k - (n + 1)))) ∧
        ((d n ≠ ⊥ ∧ d n ≠ ⊤) → d (n + 1) = ⊤ →
          toLex d ≤ toLex (fun k ↦ if k < n + 2 then d k else finTailSeq [1] (k - (n + 2)))) ∧
        ((d n ≠ ⊥ ∧ d n ≠ ⊤) → d (n + 1) = ⊥ →
          toLex (fun k ↦ if k < n + 2 then d k else finTailSeq [-1] (k - (n + 2))) ≤ toLex d) := by
  rw [isRestrictedLogExpSeq_iff]; refine forall_congr' fun n ↦ ?_
  have h1 := toLex_splice_le_splice_iff d (finTailSeq [0, 1]) (fun k ↦ d (n + 1 + k)) (n + 1)
  have h2 := toLex_splice_le_splice_iff d (fun k ↦ d (n + 1 + k)) (finTailSeq [0, -1]) (n + 1)
  have h3 := toLex_splice_le_splice_iff d (fun k ↦ d (n + 2 + k)) (finTailSeq [1]) (n + 2)
  have h4 := toLex_splice_le_splice_iff d (finTailSeq [-1]) (fun k ↦ d (n + 2 + k)) (n + 2)
  rw [splice_self d (n + 1)] at h1 h2; rw [splice_self d (n + 2)] at h3 h4; rw [h1, h2, h3, h4]

end SequenceOrderAndArithmetic

section Definitions

/-- Iterated logarithmic degree recurrence on pairs `(X, f) : Set ℝ × (ℝ → ℝ)`. -/
noncomputable def logDegreeStepOn (X : Set ℝ) (f : ℝ → ℝ) : ℕ → Set ℝ × (ℝ → ℝ)
  | 0 => (X, f)
  | k + 1 =>
    let prev := logDegreeStepOn X f k
    let d := asymptoticDegreeOn prev.1 prev.2
    if d = ⊥ ∨ d = ⊤ then prev
    else (Real.exp ⁻¹' prev.1, fun x ↦ prev.2 (Real.exp x) * Real.exp (-(d.toReal) * x))

/-- The `k`-th coordinate of the iterated logarithmic degree of `f` along `X`. -/
noncomputable def logDegreeCoordOn (X : Set ℝ) (f : ℝ → ℝ) (k : ℕ) : EReal :=
  asymptoticDegreeOn (logDegreeStepOn X f k).1 (logDegreeStepOn X f k).2

/-- The iterated logarithmic degree of `f` along `X`, in `Lex (ℕ → EReal)`. -/
noncomputable def logDegreeOn (X : Set ℝ) (f : ℝ → ℝ) : Lex (ℕ → EReal) :=
  toLex (logDegreeCoordOn X f)

/-- Iterated logarithmic degree recurrence along `atTop`. -/
noncomputable def logDegreeStep (f : ℝ → ℝ) (k : ℕ) : Set ℝ × (ℝ → ℝ) :=
  logDegreeStepOn Set.univ f k

/-- The `k`-th coordinate of the iterated logarithmic degree of `f` as `x → +∞`. -/
noncomputable def logDegreeCoord (f : ℝ → ℝ) (k : ℕ) : EReal := logDegreeCoordOn Set.univ f k

/-- The iterated logarithmic degree of `f` as `x → +∞`, in `Lex (ℕ → EReal)`. -/
noncomputable def logDegree (f : ℝ → ℝ) : Lex (ℕ → EReal) := logDegreeOn Set.univ f

/-- `f` has finite iterated logarithmic degree through coordinate `n` along `X`. -/
def HasFiniteLogDegreeToOn (X : Set ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ k ≤ n, logDegreeCoordOn X f k ≠ ⊥ ∧ logDegreeCoordOn X f k ≠ ⊤

/-- `f` has finite iterated logarithmic degree at all coordinates along `X`. -/
def HasFiniteLogDegreeOn (X : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, logDegreeCoordOn X f k ≠ ⊥ ∧ logDegreeCoordOn X f k ≠ ⊤

/-- `f` has exact iterated logarithmic degree through coordinate `n` along `X`. -/
def HasExactLogDegreeToOn (X : Set ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ k ≤ n, HasExactDegreeOn (logDegreeStepOn X f k).1 (logDegreeStepOn X f k).2

/-- `f` has exact iterated logarithmic degree at all coordinates along `X`. -/
def HasExactLogDegreeOn (X : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, HasExactDegreeOn (logDegreeStepOn X f k).1 (logDegreeStepOn X f k).2

/-- `f` has finite iterated logarithmic degree through coordinate `n` as `x → +∞`. -/
def HasFiniteLogDegreeTo (f : ℝ → ℝ) (n : ℕ) : Prop := HasFiniteLogDegreeToOn Set.univ f n

/-- `f` has finite iterated logarithmic degree at all coordinates as `x → +∞`. -/
def HasFiniteLogDegree (f : ℝ → ℝ) : Prop := HasFiniteLogDegreeOn Set.univ f

/-- `f` has exact iterated logarithmic degree through coordinate `n` as `x → +∞`. -/
def HasExactLogDegreeTo (f : ℝ → ℝ) (n : ℕ) : Prop := HasExactLogDegreeToOn Set.univ f n

/-- `f` has exact iterated logarithmic degree at all coordinates as `x → +∞`. -/
def HasExactLogDegree (f : ℝ → ℝ) : Prop := HasExactLogDegreeOn Set.univ f

/-- Logexponential degree recurrence on pairs `(X, f) : Set ℝ × (ℝ → ℝ)`. -/
noncomputable def logExpDegreeStepOn (X : Set ℝ) (f : ℝ → ℝ) : ℕ → Set ℝ × (ℝ → ℝ)
  | 0 => (X, f)
  | k + 1 =>
    let prev := logExpDegreeStepOn X f k
    let d := asymptoticDegreeOn prev.1 prev.2
    if d = ⊤ then (prev.1, fun x ↦ max (Real.log |prev.2 x|) 0)
    else if d = ⊥ then (prev.1, fun x ↦ -(Real.log |prev.2 x|)⁻¹)
    else (Real.exp ⁻¹' prev.1, fun x ↦ prev.2 (Real.exp x) * Real.exp (-(d.toReal) * x))

/-- The `k`-th coordinate of the logexponential degree of `f` along `X`. -/
noncomputable def logExpDegreeCoordOn (X : Set ℝ) (f : ℝ → ℝ) (k : ℕ) : EReal :=
  asymptoticDegreeOn (logExpDegreeStepOn X f k).1 (logExpDegreeStepOn X f k).2

/-- The logexponential degree of `f` along `X`, in `Lex (ℕ → EReal)`. -/
noncomputable def logExpDegreeOn (X : Set ℝ) (f : ℝ → ℝ) : Lex (ℕ → EReal) :=
  toLex (logExpDegreeCoordOn X f)

/-- Logexponential degree recurrence along `atTop`. -/
noncomputable def logExpDegreeStep (f : ℝ → ℝ) (k : ℕ) : Set ℝ × (ℝ → ℝ) :=
  logExpDegreeStepOn Set.univ f k

/-- The `k`-th coordinate of the logexponential degree of `f` as `x → +∞`. -/
noncomputable def logExpDegreeCoord (f : ℝ → ℝ) (k : ℕ) : EReal := logExpDegreeCoordOn Set.univ f k

/-- The logexponential degree of `f` as `x → +∞`, in `Lex (ℕ → EReal)`. -/
noncomputable def logExpDegree (f : ℝ → ℝ) : Lex (ℕ → EReal) := logExpDegreeOn Set.univ f

/-- `f` has exact logexponential degree through coordinate `n` along `X`. -/
def HasExactLogExpDegreeToOn (X : Set ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ k ≤ n, HasExactDegreeOn (logExpDegreeStepOn X f k).1 (logExpDegreeStepOn X f k).2

/-- `f` has exact logexponential degree at all coordinates along `X`. -/
def HasExactLogExpDegreeOn (X : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, HasExactDegreeOn (logExpDegreeStepOn X f k).1 (logExpDegreeStepOn X f k).2

/-- `f` has exact logexponential degree through coordinate `n` as `x → +∞`. -/
def HasExactLogExpDegreeTo (f : ℝ → ℝ) (n : ℕ) : Prop := HasExactLogExpDegreeToOn Set.univ f n

/-- `f` has exact logexponential degree at all coordinates as `x → +∞`. -/
def HasExactLogExpDegree (f : ℝ → ℝ) : Prop := HasExactLogExpDegreeOn Set.univ f

/-- Lower logexponential degree recurrence on pairs `(X, f) : Set ℝ × (ℝ → ℝ)`. -/
noncomputable def lowerLogExpDegreeStepOn (X : Set ℝ) (f : ℝ → ℝ) : ℕ → Set ℝ × (ℝ → ℝ)
  | 0 => (X, f)
  | k + 1 =>
    let prev := lowerLogExpDegreeStepOn X f k
    let d := lowerAsymptoticDegreeOn prev.1 prev.2
    if d = ⊤ then (prev.1, fun x ↦ Real.log |prev.2 x|)
    else if d = ⊥ then ({x ∈ prev.1 | |prev.2 x| < 1}, fun x ↦ -(Real.log |prev.2 x|)⁻¹)
    else (Real.exp ⁻¹' prev.1, fun x ↦ prev.2 (Real.exp x) * Real.exp (-(d.toReal) * x))

/-- The `k`-th coordinate of the lower logexponential degree of `f` along `X`. -/
noncomputable def lowerLogExpDegreeCoordOn (X : Set ℝ) (f : ℝ → ℝ) (k : ℕ) : EReal :=
  lowerAsymptoticDegreeOn (lowerLogExpDegreeStepOn X f k).1 (lowerLogExpDegreeStepOn X f k).2

/-- The lower logexponential degree of `f` along `X`, in `Lex (ℕ → EReal)`. -/
noncomputable def lowerLogExpDegreeOn (X : Set ℝ) (f : ℝ → ℝ) : Lex (ℕ → EReal) :=
  toLex (lowerLogExpDegreeCoordOn X f)

/-- Lower logexponential degree recurrence along `atTop`. -/
noncomputable def lowerLogExpDegreeStep (f : ℝ → ℝ) (k : ℕ) : Set ℝ × (ℝ → ℝ) :=
  lowerLogExpDegreeStepOn Set.univ f k

/-- The `k`-th coordinate of the lower logexponential degree of `f` as `x → +∞`. -/
noncomputable def lowerLogExpDegreeCoord (f : ℝ → ℝ) (k : ℕ) : EReal :=
  lowerLogExpDegreeCoordOn Set.univ f k

/-- The lower logexponential degree of `f` as `x → +∞`, in `Lex (ℕ → EReal)`. -/
noncomputable def lowerLogExpDegree (f : ℝ → ℝ) : Lex (ℕ → EReal) :=
  lowerLogExpDegreeOn Set.univ f

section Unfolding
variable (X : Set ℝ) (f : ℝ → ℝ)

/-- Base step of `logDegreeStepOn`. -/
@[simp] theorem logDegreeStepOn_zero : logDegreeStepOn X f 0 = (X, f) := by rfl

/-- Successor step of `logDegreeStepOn`. -/
theorem logDegreeStepOn_succ (k : ℕ) :
    logDegreeStepOn X f (k + 1) =
      let prev := logDegreeStepOn X f k
      let d := asymptoticDegreeOn prev.1 prev.2
      if d = ⊥ ∨ d = ⊤ then prev
      else (Real.exp ⁻¹' prev.1, fun x ↦ prev.2 (Real.exp x) * Real.exp (-(d.toReal) * x)) := by
  rfl

/-- Definitional formula for `logDegreeCoordOn`. -/
theorem logDegreeCoordOn_def (k : ℕ) :
    logDegreeCoordOn X f k =
      asymptoticDegreeOn (logDegreeStepOn X f k).1 (logDegreeStepOn X f k).2 := by rfl

/-- Coordinate `0` of `logDegreeCoordOn` is `asymptoticDegreeOn`. -/
@[simp] theorem logDegreeCoordOn_zero : logDegreeCoordOn X f 0 = asymptoticDegreeOn X f := by rfl

/-- Definitional formula for `logDegreeOn`. -/
theorem logDegreeOn_def : logDegreeOn X f = toLex (logDegreeCoordOn X f) := by rfl

/-- `logDegreeStep` equals `logDegreeStepOn Set.univ`. -/
theorem logDegreeStep_def (k : ℕ) : logDegreeStep f k = logDegreeStepOn Set.univ f k := by rfl

/-- `logDegreeCoord` equals `logDegreeCoordOn Set.univ`. -/
theorem logDegreeCoord_def (k : ℕ) : logDegreeCoord f k = logDegreeCoordOn Set.univ f k := by rfl

/-- Coordinate `0` of `logDegreeCoord` is `asymptoticDegree`. -/
@[simp] theorem logDegreeCoord_zero : logDegreeCoord f 0 = asymptoticDegree f := by
  rw [logDegreeCoord_def, logDegreeCoordOn_zero, asymptoticDegree_eq_on_univ]

/-- `logDegree` equals `logDegreeOn Set.univ`. -/
theorem logDegree_def : logDegree f = logDegreeOn Set.univ f := by rfl

/-- Equivalence characterization for `HasFiniteLogDegreeToOn`. -/
theorem hasFiniteLogDegreeToOn_iff (n : ℕ) :
    HasFiniteLogDegreeToOn X f n ↔
      ∀ k ≤ n, logDegreeCoordOn X f k ≠ ⊥ ∧ logDegreeCoordOn X f k ≠ ⊤ := by rfl

/-- Equivalence characterization for `HasFiniteLogDegreeOn`. -/
theorem hasFiniteLogDegreeOn_iff :
    HasFiniteLogDegreeOn X f ↔
      ∀ k : ℕ, logDegreeCoordOn X f k ≠ ⊥ ∧ logDegreeCoordOn X f k ≠ ⊤ := by rfl

/-- Equivalence characterization for `HasExactLogDegreeToOn`. -/
theorem hasExactLogDegreeToOn_iff (n : ℕ) :
    HasExactLogDegreeToOn X f n ↔
      ∀ k ≤ n, HasExactDegreeOn (logDegreeStepOn X f k).1 (logDegreeStepOn X f k).2 := by rfl

/-- Equivalence characterization for `HasExactLogDegreeOn`. -/
theorem hasExactLogDegreeOn_iff :
    HasExactLogDegreeOn X f ↔
      ∀ k : ℕ, HasExactDegreeOn (logDegreeStepOn X f k).1 (logDegreeStepOn X f k).2 := by rfl

/-- Equivalence characterization for `HasFiniteLogDegreeTo`. -/
theorem hasFiniteLogDegreeTo_iff (n : ℕ) :
    HasFiniteLogDegreeTo f n ↔ HasFiniteLogDegreeToOn Set.univ f n := by rfl

/-- Equivalence characterization for `HasFiniteLogDegree`. -/
theorem hasFiniteLogDegree_iff : HasFiniteLogDegree f ↔ HasFiniteLogDegreeOn Set.univ f := by rfl

/-- Equivalence characterization for `HasExactLogDegreeTo`. -/
theorem hasExactLogDegreeTo_iff (n : ℕ) :
    HasExactLogDegreeTo f n ↔ HasExactLogDegreeToOn Set.univ f n := by rfl

/-- Equivalence characterization for `HasExactLogDegree`. -/
theorem hasExactLogDegree_iff : HasExactLogDegree f ↔ HasExactLogDegreeOn Set.univ f := by rfl

/-- Base step of `logExpDegreeStepOn`. -/
@[simp] theorem logExpDegreeStepOn_zero : logExpDegreeStepOn X f 0 = (X, f) := by rfl

/-- Successor step of `logExpDegreeStepOn`. -/
theorem logExpDegreeStepOn_succ (k : ℕ) :
    logExpDegreeStepOn X f (k + 1) =
      let prev := logExpDegreeStepOn X f k
      let d := asymptoticDegreeOn prev.1 prev.2
      if d = ⊤ then (prev.1, fun x ↦ max (Real.log |prev.2 x|) 0)
      else if d = ⊥ then (prev.1, fun x ↦ -(Real.log |prev.2 x|)⁻¹)
      else (Real.exp ⁻¹' prev.1, fun x ↦ prev.2 (Real.exp x) * Real.exp (-(d.toReal) * x)) := by
  rfl

/-- Definitional formula for `logExpDegreeCoordOn`. -/
theorem logExpDegreeCoordOn_def (k : ℕ) :
    logExpDegreeCoordOn X f k =
      asymptoticDegreeOn (logExpDegreeStepOn X f k).1 (logExpDegreeStepOn X f k).2 := by rfl

/-- Coordinate `0` of `logExpDegreeCoordOn` is `asymptoticDegreeOn`. -/
@[simp] theorem logExpDegreeCoordOn_zero :
    logExpDegreeCoordOn X f 0 = asymptoticDegreeOn X f := by rfl

/-- Definitional formula for `logExpDegreeOn`. -/
theorem logExpDegreeOn_def : logExpDegreeOn X f = toLex (logExpDegreeCoordOn X f) := by rfl

/-- `logExpDegreeStep` equals `logExpDegreeStepOn Set.univ`. -/
theorem logExpDegreeStep_def (k : ℕ) :
    logExpDegreeStep f k = logExpDegreeStepOn Set.univ f k := by rfl

/-- `logExpDegreeCoord` equals `logExpDegreeCoordOn Set.univ`. -/
theorem logExpDegreeCoord_def (k : ℕ) :
    logExpDegreeCoord f k = logExpDegreeCoordOn Set.univ f k := by rfl

/-- Coordinate `0` of `logExpDegreeCoord` is `asymptoticDegree`. -/
@[simp] theorem logExpDegreeCoord_zero : logExpDegreeCoord f 0 = asymptoticDegree f := by
  rw [logExpDegreeCoord_def, logExpDegreeCoordOn_zero, asymptoticDegree_eq_on_univ]

/-- `logExpDegree` equals `logExpDegreeOn Set.univ`. -/
theorem logExpDegree_def : logExpDegree f = logExpDegreeOn Set.univ f := by rfl

/-- Equivalence characterization for `HasExactLogExpDegreeToOn`. -/
theorem hasExactLogExpDegreeToOn_iff (n : ℕ) :
    HasExactLogExpDegreeToOn X f n ↔
      ∀ k ≤ n, HasExactDegreeOn (logExpDegreeStepOn X f k).1 (logExpDegreeStepOn X f k).2 := by rfl

/-- Equivalence characterization for `HasExactLogExpDegreeOn`. -/
theorem hasExactLogExpDegreeOn_iff :
    HasExactLogExpDegreeOn X f ↔
      ∀ k : ℕ, HasExactDegreeOn (logExpDegreeStepOn X f k).1 (logExpDegreeStepOn X f k).2 := by rfl

/-- Equivalence characterization for `HasExactLogExpDegreeTo`. -/
theorem hasExactLogExpDegreeTo_iff (n : ℕ) :
    HasExactLogExpDegreeTo f n ↔ HasExactLogExpDegreeToOn Set.univ f n := by rfl

/-- Equivalence characterization for `HasExactLogExpDegree`. -/
theorem hasExactLogExpDegree_iff :
    HasExactLogExpDegree f ↔ HasExactLogExpDegreeOn Set.univ f := by rfl

/-- Base step of `lowerLogExpDegreeStepOn`. -/
@[simp] theorem lowerLogExpDegreeStepOn_zero : lowerLogExpDegreeStepOn X f 0 = (X, f) := by rfl

/-- Successor step of `lowerLogExpDegreeStepOn`. -/
theorem lowerLogExpDegreeStepOn_succ (k : ℕ) :
    lowerLogExpDegreeStepOn X f (k + 1) =
      let prev := lowerLogExpDegreeStepOn X f k
      let d := lowerAsymptoticDegreeOn prev.1 prev.2
      if d = ⊤ then (prev.1, fun x ↦ Real.log |prev.2 x|)
      else if d = ⊥ then ({x ∈ prev.1 | |prev.2 x| < 1}, fun x ↦ -(Real.log |prev.2 x|)⁻¹)
      else (Real.exp ⁻¹' prev.1, fun x ↦ prev.2 (Real.exp x) * Real.exp (-(d.toReal) * x)) := by
  rfl

/-- Definitional formula for `lowerLogExpDegreeCoordOn`. -/
theorem lowerLogExpDegreeCoordOn_def (k : ℕ) :
    lowerLogExpDegreeCoordOn X f k =
      lowerAsymptoticDegreeOn (lowerLogExpDegreeStepOn X f k).1
        (lowerLogExpDegreeStepOn X f k).2 := by rfl

/-- Coordinate `0` of `lowerLogExpDegreeCoordOn` is `lowerAsymptoticDegreeOn`. -/
@[simp] theorem lowerLogExpDegreeCoordOn_zero :
    lowerLogExpDegreeCoordOn X f 0 = lowerAsymptoticDegreeOn X f := by rfl

/-- Definitional formula for `lowerLogExpDegreeOn`. -/
theorem lowerLogExpDegreeOn_def :
    lowerLogExpDegreeOn X f = toLex (lowerLogExpDegreeCoordOn X f) := by rfl

/-- `lowerLogExpDegreeStep` equals `lowerLogExpDegreeStepOn Set.univ`. -/
theorem lowerLogExpDegreeStep_def (k : ℕ) :
    lowerLogExpDegreeStep f k = lowerLogExpDegreeStepOn Set.univ f k := by rfl

/-- `lowerLogExpDegreeCoord` equals `lowerLogExpDegreeCoordOn Set.univ`. -/
theorem lowerLogExpDegreeCoord_def (k : ℕ) :
    lowerLogExpDegreeCoord f k = lowerLogExpDegreeCoordOn Set.univ f k := by rfl

/-- Coordinate `0` of `lowerLogExpDegreeCoord` is `lowerAsymptoticDegree`. -/
@[simp] theorem lowerLogExpDegreeCoord_zero :
    lowerLogExpDegreeCoord f 0 = lowerAsymptoticDegree f := by
  rw [lowerLogExpDegreeCoord_def, lowerLogExpDegreeCoordOn_zero, lowerAsymptoticDegree_eq_on_univ]

/-- `lowerLogExpDegree` equals `lowerLogExpDegreeOn Set.univ`. -/
theorem lowerLogExpDegree_def : lowerLogExpDegree f = lowerLogExpDegreeOn Set.univ f := by rfl

/-- Semigroup shift property for `logDegreeStepOn`. -/
theorem logDegreeStepOn_add (m n : ℕ) :
    logDegreeStepOn X f (m + n) =
      logDegreeStepOn (logDegreeStepOn X f m).1 (logDegreeStepOn X f m).2 n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, logDegreeStepOn_succ, logDegreeStepOn_succ, ih]

/-- Shift property for `logDegreeCoordOn`. -/
theorem logDegreeCoordOn_add (m n : ℕ) :
    logDegreeCoordOn X f (m + n) =
      logDegreeCoordOn (logDegreeStepOn X f m).1 (logDegreeStepOn X f m).2 n := by
  rw [logDegreeCoordOn_def, logDegreeCoordOn_def, logDegreeStepOn_add]

/-- Semigroup shift property for `logExpDegreeStepOn`. -/
theorem logExpDegreeStepOn_add (m n : ℕ) :
    logExpDegreeStepOn X f (m + n) =
      logExpDegreeStepOn (logExpDegreeStepOn X f m).1 (logExpDegreeStepOn X f m).2 n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, logExpDegreeStepOn_succ, logExpDegreeStepOn_succ, ih]

/-- Shift property for `logExpDegreeCoordOn`. -/
theorem logExpDegreeCoordOn_add (m n : ℕ) :
    logExpDegreeCoordOn X f (m + n) =
      logExpDegreeCoordOn (logExpDegreeStepOn X f m).1 (logExpDegreeStepOn X f m).2 n := by
  rw [logExpDegreeCoordOn_def, logExpDegreeCoordOn_def, logExpDegreeStepOn_add]

/-- Semigroup shift property for `lowerLogExpDegreeStepOn`. -/
theorem lowerLogExpDegreeStepOn_add (m n : ℕ) :
    lowerLogExpDegreeStepOn X f (m + n) =
      lowerLogExpDegreeStepOn (lowerLogExpDegreeStepOn X f m).1
        (lowerLogExpDegreeStepOn X f m).2 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, lowerLogExpDegreeStepOn_succ, lowerLogExpDegreeStepOn_succ, ih]

/-- Shift property for `lowerLogExpDegreeCoordOn`. -/
theorem lowerLogExpDegreeCoordOn_add (m n : ℕ) :
    lowerLogExpDegreeCoordOn X f (m + n) =
      lowerLogExpDegreeCoordOn (lowerLogExpDegreeStepOn X f m).1
        (lowerLogExpDegreeStepOn X f m).2 n := by
  rw [lowerLogExpDegreeCoordOn_def, lowerLogExpDegreeCoordOn_def, lowerLogExpDegreeStepOn_add]

end Unfolding
end Definitions

section DomainAndRestrictedSeq

/-- Pullback along `Real.exp` preserves unboundedness of a subset `X ⊆ ℝ`. -/
theorem neBot_atTop_inf_principal_exp_preimage {X : Set ℝ} (hX : (atTop ⊓ 𝓟 X).NeBot) :
    (atTop ⊓ 𝓟 (Real.exp ⁻¹' X)).NeBot := by
  rw [neBot_atTop_inf_principal_iff] at hX ⊢
  intro M; obtain ⟨x, hxX, hxM⟩ := hX (Real.exp M)
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos M) hxM
  exact ⟨Real.log x, by simpa [Set.mem_preimage, Real.exp_log hxpos] using hxX,
    (Real.le_log_iff_exp_le hxpos).mpr hxM⟩

/-- Every step of `logDegreeStepOn` preserves unboundedness of the domain. -/
theorem neBot_logDegreeStepOn {X : Set ℝ} (hX : (atTop ⊓ 𝓟 X).NeBot) (f : ℝ → ℝ) (k : ℕ) :
    (atTop ⊓ 𝓟 (logDegreeStepOn X f k).1).NeBot := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [logDegreeStepOn_succ]; dsimp only
    split_ifs
    · exact ih
    · exact neBot_atTop_inf_principal_exp_preimage ih

/-- Every step of `logExpDegreeStepOn` preserves unboundedness of the domain. -/
theorem neBot_logExpDegreeStepOn {X : Set ℝ} (hX : (atTop ⊓ 𝓟 X).NeBot) (f : ℝ → ℝ) (k : ℕ) :
    (atTop ⊓ 𝓟 (logExpDegreeStepOn X f k).1).NeBot := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [logExpDegreeStepOn_succ]; dsimp only
    split_ifs
    · exact ih
    · exact ih
    · exact neBot_atTop_inf_principal_exp_preimage ih

private lemma neBot_filter_abs_lt_one_of_lower_bot {X : Set ℝ} {f : ℝ → ℝ}
    (hbot : lowerAsymptoticDegreeOn X f = ⊥) : (atTop ⊓ 𝓟 {x ∈ X | |f x| < 1}).NeBot := by
  have hfreq : ∃ᶠ x in atTop ⊓ 𝓟 X, |f x| < 1 := by
    by_contra hnot; rw [Filter.not_frequently] at hnot
    have hle : ∀ᶠ x in atTop ⊓ 𝓟 X, (0 : EReal) ≤ logNormDivLog f x := by
      filter_upwards [(Filter.eventually_gt_atTop (1 : ℝ)).filter_mono inf_le_left, hnot]
        with x hx hge
      have h1 : (1 : ℝ) ≤ |f x| := not_lt.mp hge
      have hne : ‖f x‖ ≠ 0 := by rw [Real.norm_eq_abs]; linarith
      rw [logNormDivLog_of_norm_ne_zero hne, Real.norm_eq_abs]
      exact_mod_cast div_nonneg (Real.log_nonneg h1) (Real.log_pos hx).le
    have h0le : (0 : EReal) ≤ lowerAsymptoticDegreeOn X f := by
      rw [lowerAsymptoticDegreeOn_def]; exact Filter.le_liminf_of_le (by isBoundedDefault) hle
    exact not_lt_of_ge (hbot ▸ h0le) (EReal.bot_lt_coe 0)
  have hinf : ((atTop ⊓ 𝓟 X) ⊓ 𝓟 {x : ℝ | |f x| < 1}).NeBot :=
    Filter.frequently_mem_iff_neBot.mp hfreq
  rw [inf_assoc, inf_principal] at hinf; exact hinf

/-- Every step of `lowerLogExpDegreeStepOn` preserves unboundedness of the domain. -/
theorem neBot_lowerLogExpDegreeStepOn {X : Set ℝ} (hX : (atTop ⊓ 𝓟 X).NeBot) (f : ℝ → ℝ)
    (k : ℕ) : (atTop ⊓ 𝓟 (lowerLogExpDegreeStepOn X f k).1).NeBot := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [lowerLogExpDegreeStepOn_succ]; dsimp only
    split_ifs with _ hbot
    · exact ih
    · exact neBot_filter_abs_lt_one_of_lower_bot hbot
    · exact neBot_atTop_inf_principal_exp_preimage ih

/-- When starting on `Set.univ`, every step of `logDegreeStepOn` keeps domain `Set.univ`. -/
@[simp] theorem logDegreeStepOn_fst_univ (f : ℝ → ℝ) (k : ℕ) :
    (logDegreeStepOn Set.univ f k).1 = Set.univ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [logDegreeStepOn_succ]; dsimp only; split_ifs <;> simp [ih]

/-- When starting on `Set.univ`, every step of `logExpDegreeStepOn` keeps domain `Set.univ`. -/
@[simp] theorem logExpDegreeStepOn_fst_univ (f : ℝ → ℝ) (k : ℕ) :
    (logExpDegreeStepOn Set.univ f k).1 = Set.univ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [logExpDegreeStepOn_succ]; dsimp only; split_ifs <;> simp [ih]

private lemma logDegreeStepOn_eq_of_bot_or_top {X : Set ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hk : logDegreeCoordOn X f k = ⊥ ∨ logDegreeCoordOn X f k = ⊤) :
    ∀ n : ℕ, logDegreeStepOn X f (k + n) = logDegreeStepOn X f k := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, logDegreeStepOn_succ]; dsimp only; rw [ih]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot

/-- Once a coordinate of `logDegreeCoordOn` equals `⊤`, all subsequent coordinates equal `⊤`. -/
theorem logDegreeCoordOn_eq_top_of_le {X : Set ℝ} {f : ℝ → ℝ} {k l : ℕ}
    (hk : logDegreeCoordOn X f k = ⊤) (hkl : k ≤ l) : logDegreeCoordOn X f l = ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [logDegreeCoordOn_def, logDegreeStepOn_eq_of_bot_or_top (Or.inr hk) n]; exact hk

/-- Once a coordinate of `logDegreeCoordOn` equals `⊥`, all subsequent coordinates equal `⊥`. -/
theorem logDegreeCoordOn_eq_bot_of_le {X : Set ℝ} {f : ℝ → ℝ} {k l : ℕ}
    (hk : logDegreeCoordOn X f k = ⊥) (hkl : k ≤ l) : logDegreeCoordOn X f l = ⊥ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [logDegreeCoordOn_def, logDegreeStepOn_eq_of_bot_or_top (Or.inl hk) n]; exact hk

/-- The coordinate sequence of `logDegreeOn` always lies in the restricted logarithmic product. -/
theorem isRestrictedLogSeq_logDegreeCoordOn (X : Set ℝ) (f : ℝ → ℝ) :
    IsRestrictedLogSeq (logDegreeCoordOn X f) := fun _ ↦
  ⟨fun ht _ hl ↦ logDegreeCoordOn_eq_top_of_le ht hl,
   fun hb _ hl ↦ logDegreeCoordOn_eq_bot_of_le hb hl⟩

end DomainAndRestrictedSeq

section CongruenceAndSymmetry

private lemma tendsto_exp_atTop_inf_principal (X : Set ℝ) :
    Tendsto Real.exp (atTop ⊓ 𝓟 (Real.exp ⁻¹' X)) (atTop ⊓ 𝓟 X) :=
  tendsto_inf.mpr ⟨Real.tendsto_exp_atTop.mono_left inf_le_left,
    tendsto_principal.mpr (Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h))⟩

private lemma eventually_gt_on (X : Set ℝ) (a : ℝ) : ∀ᶠ x in atTop ⊓ 𝓟 X, a < x :=
  (Filter.eventually_gt_atTop a).filter_mono inf_le_left

private lemma abs_mul_exp (a b : ℝ) : |a * Real.exp b| = |a| * Real.exp b := by
  rw [abs_mul, abs_of_pos (Real.exp_pos b)]

private lemma filter_inf_principal_eq_of_iff {A B : Set ℝ}
    (h : ∀ᶠ x in atTop, x ∈ A ↔ x ∈ B) : atTop ⊓ 𝓟 A = atTop ⊓ 𝓟 B :=
  le_antisymm
    (le_inf inf_le_left (le_principal_iff.mpr (Filter.mem_inf_principal.mpr
      (h.mono fun _ hx hA ↦ hx.mp hA))))
    (le_inf inf_le_left (le_principal_iff.mpr (Filter.mem_inf_principal.mpr
      (h.mono fun _ hx hB ↦ hx.mpr hB))))

private lemma eventually_mem_iff_of_filter_eq {X Y : Set ℝ}
    (hXY : atTop ⊓ 𝓟 X = atTop ⊓ 𝓟 Y) : ∀ᶠ x in atTop, x ∈ X ↔ x ∈ Y := by
  have hX : X ∈ atTop ⊓ 𝓟 Y := hXY ▸ Filter.mem_inf_of_right (mem_principal_self X)
  have hY : Y ∈ atTop ⊓ 𝓟 X := hXY.symm ▸ Filter.mem_inf_of_right (mem_principal_self Y)
  filter_upwards [Filter.mem_inf_principal.mp hX, Filter.mem_inf_principal.mp hY] with _ hx hy
  exact ⟨hy, hx⟩

private lemma lowerAsymptoticDegreeOn_eq_of_filter_eq {X Y : Set ℝ} {f g : ℝ → ℝ}
    (hXY : atTop ⊓ 𝓟 X = atTop ⊓ 𝓟 Y) (hfg : f =ᶠ[atTop ⊓ 𝓟 X] g) :
    lowerAsymptoticDegreeOn X f = lowerAsymptoticDegreeOn Y g := by
  rw [lowerAsymptoticDegreeOn_def, lowerAsymptoticDegreeOn_def, ← hXY]
  exact Filter.liminf_congr (hfg.mono fun _ hx ↦ by simp [logNormDivLog_def, hx])

/-- `f =O[atTop ⊓ 𝓟 X] g` implies `logDegreeOn X f ≤ logDegreeOn X g`. -/
theorem logDegreeOn_le_of_isBigO {X : Set ℝ} {f g : ℝ → ℝ} (h : f =O[atTop ⊓ 𝓟 X] g) :
    logDegreeOn X f ≤ logDegreeOn X g := by
  rw [logDegreeOn_def, logDegreeOn_def, toLex_le_iff_forall_first]
  have hstep : ∀ n : ℕ, (∀ j < n, logDegreeCoordOn X f j = logDegreeCoordOn X g j) →
      (logDegreeStepOn X f n).1 = (logDegreeStepOn X g n).1 ∧
      (logDegreeStepOn X f n).2 =O[atTop ⊓ 𝓟 (logDegreeStepOn X f n).1]
        (logDegreeStepOn X g n).2 := by
    intro n; induction n with
    | zero => intro _; exact ⟨rfl, h⟩
    | succ n ih =>
      intro hpre
      obtain ⟨hdom, hO⟩ := ih (fun j hj ↦ hpre j (Nat.lt_succ_of_lt hj))
      have hd : asymptoticDegreeOn (logDegreeStepOn X f n).1 (logDegreeStepOn X f n).2 =
          asymptoticDegreeOn (logDegreeStepOn X g n).1 (logDegreeStepOn X g n).2 :=
        hpre n (Nat.lt_succ_self n)
      rw [logDegreeStepOn_succ, logDegreeStepOn_succ]; dsimp only; rw [← hd]
      split_ifs
      · exact ⟨hdom, hO⟩
      · exact ⟨by rw [hdom],
          (hO.comp_tendsto (tendsto_exp_atTop_inf_principal _)).mul (isBigO_refl _ _)⟩
  intro n hpre
  obtain ⟨hdom, hO⟩ := hstep n hpre
  rw [logDegreeCoordOn_def, logDegreeCoordOn_def, ← hdom]
  exact asymptoticDegreeOn_le_of_isBigO hO

/-- `f =Θ[atTop ⊓ 𝓟 X] g` implies `logDegreeOn X f = logDegreeOn X g`. -/
theorem logDegreeOn_eq_of_isTheta {X : Set ℝ} {f g : ℝ → ℝ} (h : f =Θ[atTop ⊓ 𝓟 X] g) :
    logDegreeOn X f = logDegreeOn X g :=
  le_antisymm (logDegreeOn_le_of_isBigO h.isBigO) (logDegreeOn_le_of_isBigO h.symm.isBigO)

/-- Iterated logarithmic degree is invariant under eventual equality along `atTop ⊓ 𝓟 X`. -/
theorem logDegreeOn_congr {X : Set ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[atTop ⊓ 𝓟 X] g) :
    logDegreeOn X f = logDegreeOn X g :=
  logDegreeOn_eq_of_isTheta ⟨IsBigO.of_bound 1 (h.mono fun _ hx ↦ by simp [hx]),
    IsBigO.of_bound 1 (h.mono fun _ hx ↦ by simp [hx])⟩

/-- Taking absolute values preserves `logDegreeOn`. -/
@[simp] theorem logDegreeOn_abs (X : Set ℝ) (f : ℝ → ℝ) :
    logDegreeOn X (fun x ↦ |f x|) = logDegreeOn X f :=
  logDegreeOn_eq_of_isTheta ⟨IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by simp),
    IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by simp)⟩

/-- Negating `f` preserves `logDegreeOn`. -/
@[simp] theorem logDegreeOn_neg (X : Set ℝ) (f : ℝ → ℝ) : logDegreeOn X (-f) = logDegreeOn X f := by
  rw [← logDegreeOn_abs X (-f), ← logDegreeOn_abs X f]; congr 1; ext x; exact abs_neg (f x)

/-- Logexponential degree is invariant under eventual equality along `atTop ⊓ 𝓟 X`. -/
theorem logExpDegreeOn_congr {X : Set ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[atTop ⊓ 𝓟 X] g) :
    logExpDegreeOn X f = logExpDegreeOn X g := by
  have hstep : ∀ k : ℕ, (logExpDegreeStepOn X f k).1 = (logExpDegreeStepOn X g k).1 ∧
      (logExpDegreeStepOn X f k).2 =ᶠ[atTop ⊓ 𝓟 (logExpDegreeStepOn X f k).1]
        (logExpDegreeStepOn X g k).2 := by
    intro k; induction k with
    | zero => exact ⟨rfl, h⟩
    | succ k ih =>
      obtain ⟨hdom, hfun⟩ := ih
      have hd : asymptoticDegreeOn (logExpDegreeStepOn X f k).1 (logExpDegreeStepOn X f k).2 =
          asymptoticDegreeOn (logExpDegreeStepOn X g k).1 (logExpDegreeStepOn X g k).2 := by
        rw [← hdom]; exact asymptoticDegreeOn_congr hfun
      rw [logExpDegreeStepOn_succ, logExpDegreeStepOn_succ]; dsimp only; rw [← hd]
      split_ifs
      · exact ⟨hdom, hfun.mono fun _ hx ↦ by simp [hx]⟩
      · exact ⟨hdom, hfun.mono fun _ hx ↦ by simp [hx]⟩
      · exact ⟨by rw [hdom],
          ((tendsto_exp_atTop_inf_principal _).eventually hfun).mono fun _ hx ↦ by
            dsimp only; rw [hx]⟩
  rw [logExpDegreeOn_def, logExpDegreeOn_def]; congr 1; ext k
  obtain ⟨hdom, hfun⟩ := hstep k
  rw [logExpDegreeCoordOn_def, logExpDegreeCoordOn_def, ← hdom]; exact asymptoticDegreeOn_congr hfun

/-- Lower logexponential degree is invariant under eventual equality along `atTop ⊓ 𝓟 X`. -/
theorem lowerLogExpDegreeOn_congr {X : Set ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[atTop ⊓ 𝓟 X] g) :
    lowerLogExpDegreeOn X f = lowerLogExpDegreeOn X g := by
  have hstep : ∀ k : ℕ,
      atTop ⊓ 𝓟 (lowerLogExpDegreeStepOn X f k).1 =
        atTop ⊓ 𝓟 (lowerLogExpDegreeStepOn X g k).1 ∧
      (lowerLogExpDegreeStepOn X f k).2 =ᶠ[atTop ⊓ 𝓟 (lowerLogExpDegreeStepOn X f k).1]
        (lowerLogExpDegreeStepOn X g k).2 := by
    intro k; induction k with
    | zero => exact ⟨rfl, h⟩
    | succ k ih =>
      obtain ⟨hfil, hfun⟩ := ih
      have hd := lowerAsymptoticDegreeOn_eq_of_filter_eq hfil hfun
      rw [lowerLogExpDegreeStepOn_succ, lowerLogExpDegreeStepOn_succ]; dsimp only; rw [← hd]
      split_ifs
      · exact ⟨hfil, hfun.mono fun _ hx ↦ by simp [hx]⟩
      · refine ⟨filter_inf_principal_eq_of_iff ?_,
          (hfun.filter_mono (inf_le_inf_left atTop (principal_mono.mpr (Set.sep_subset _ _)))).mono
            fun _ hx ↦ by simp [hx]⟩
        filter_upwards [eventually_mem_iff_of_filter_eq hfil, Filter.mem_inf_principal.mp hfun]
          with x hxy hfx
        exact ⟨fun ⟨hxX, hlt⟩ ↦ ⟨hxy.mp hxX, by rw [← hfx hxX]; exact hlt⟩,
          fun ⟨hxY, hlt⟩ ↦ ⟨hxy.mpr hxY, by rw [hfx (hxy.mpr hxY)]; exact hlt⟩⟩
      · exact ⟨filter_inf_principal_eq_of_iff
          (Real.tendsto_exp_atTop.eventually (eventually_mem_iff_of_filter_eq hfil)),
          ((tendsto_exp_atTop_inf_principal _).eventually hfun).mono fun _ hx ↦ by
            dsimp only; rw [hx]⟩
  rw [lowerLogExpDegreeOn_def, lowerLogExpDegreeOn_def]; congr 1; ext k
  obtain ⟨hfil, hfun⟩ := hstep k
  rw [lowerLogExpDegreeCoordOn_def, lowerLogExpDegreeCoordOn_def]
  exact lowerAsymptoticDegreeOn_eq_of_filter_eq hfil hfun

/-- Taking absolute values preserves `logExpDegreeOn`. -/
@[simp] theorem logExpDegreeOn_abs (X : Set ℝ) (f : ℝ → ℝ) :
    logExpDegreeOn X (fun x ↦ |f x|) = logExpDegreeOn X f := by
  have hstep : ∀ k : ℕ, (logExpDegreeStepOn X (fun x ↦ |f x|) k).1 = (logExpDegreeStepOn X f k).1 ∧
      ∀ x, |(logExpDegreeStepOn X (fun x ↦ |f x|) k).2 x| = |(logExpDegreeStepOn X f k).2 x| := by
    intro k; induction k with
    | zero => exact ⟨rfl, fun x ↦ abs_abs (f x)⟩
    | succ k ih =>
      obtain ⟨hdom, habs⟩ := ih
      have hd : asymptoticDegreeOn (logExpDegreeStepOn X (fun x ↦ |f x|) k).1
          (logExpDegreeStepOn X (fun x ↦ |f x|) k).2 =
          asymptoticDegreeOn (logExpDegreeStepOn X f k).1 (logExpDegreeStepOn X f k).2 := by
        rw [hdom]
        exact asymptoticDegreeOn_congr_norm
          (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using habs x)
      rw [logExpDegreeStepOn_succ, logExpDegreeStepOn_succ]; dsimp only; rw [hd]
      split_ifs
      · exact ⟨hdom, fun x ↦ by simp [habs x]⟩
      · exact ⟨hdom, fun x ↦ by simp [habs x]⟩
      · exact ⟨by rw [hdom], fun x ↦ by simp [abs_mul, habs (Real.exp x)]⟩
  rw [logExpDegreeOn_def, logExpDegreeOn_def]; congr 1; ext k
  obtain ⟨hdom, habs⟩ := hstep k
  rw [logExpDegreeCoordOn_def, logExpDegreeCoordOn_def, hdom]
  exact asymptoticDegreeOn_congr_norm
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using habs x)

/-- Negating `f` preserves `logExpDegreeOn`. -/
@[simp] theorem logExpDegreeOn_neg (X : Set ℝ) (f : ℝ → ℝ) :
    logExpDegreeOn X (-f) = logExpDegreeOn X f := by
  rw [← logExpDegreeOn_abs X (-f), ← logExpDegreeOn_abs X f]; congr 1; ext x; exact abs_neg (f x)

/-- Iterated logarithmic degree along `atTop` is invariant under eventual equality. -/
theorem logDegree_congr {f g : ℝ → ℝ} (h : f =ᶠ[atTop] g) : logDegree f = logDegree g :=
  logDegreeOn_congr (by simpa using h)

/-- Logexponential degree along `atTop` is invariant under eventual equality. -/
theorem logExpDegree_congr {f g : ℝ → ℝ} (h : f =ᶠ[atTop] g) : logExpDegree f = logExpDegree g :=
  logExpDegreeOn_congr (by simpa using h)

/-- Lower logexponential degree along `atTop` is invariant under eventual equality. -/
theorem lowerLogExpDegree_congr {f g : ℝ → ℝ} (h : f =ᶠ[atTop] g) :
    lowerLogExpDegree f = lowerLogExpDegree g := lowerLogExpDegreeOn_congr (by simpa using h)

end CongruenceAndSymmetry

section BridgeBetweenLogAndLogExp

private lemma logExpDegreeStepOn_eq_logDegreeStepOn_of_lt_finite {X : Set ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hfin : ∀ j < k, logDegreeCoordOn X f j ≠ ⊥ ∧ logDegreeCoordOn X f j ≠ ⊤) :
    logExpDegreeStepOn X f k = logDegreeStepOn X f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (fun j hj ↦ hfin j (Nat.lt_succ_of_lt hj))
    have hfk := hfin k (Nat.lt_succ_self k)
    rw [logExpDegreeStepOn_succ, logDegreeStepOn_succ]; dsimp only; rw [hprev]
    have hbot : asymptoticDegreeOn (logDegreeStepOn X f k).1 (logDegreeStepOn X f k).2 ≠ ⊥ := hfk.1
    have htop : asymptoticDegreeOn (logDegreeStepOn X f k).1 (logDegreeStepOn X f k).2 ≠ ⊤ := hfk.2
    simp [hbot, htop]

/-- If `HasFiniteLogDegreeToOn X f n`, then `logExpDegreeStepOn` and `logDegreeStepOn` agree
for every `k ≤ n + 1`. -/
theorem logExpDegreeStepOn_eq_logDegreeStepOn_of_finite {X : Set ℝ} {f : ℝ → ℝ} {n k : ℕ}
    (hfin : HasFiniteLogDegreeToOn X f n) (hk : k ≤ n + 1) :
    logExpDegreeStepOn X f k = logDegreeStepOn X f k :=
  logExpDegreeStepOn_eq_logDegreeStepOn_of_lt_finite
    (fun j hj ↦ hfin j (Nat.lt_succ_iff.mp (lt_of_lt_of_le hj hk)))

/-- If `HasFiniteLogDegreeToOn X f n`, then `logExpDegreeCoordOn` and `logDegreeCoordOn` agree
for every `k ≤ n + 1`. -/
theorem logExpDegreeCoordOn_eq_logDegreeCoordOn_of_finite {X : Set ℝ} {f : ℝ → ℝ} {n k : ℕ}
    (hfin : HasFiniteLogDegreeToOn X f n) (hk : k ≤ n + 1) :
    logExpDegreeCoordOn X f k = logDegreeCoordOn X f k := by
  rw [logExpDegreeCoordOn_def, logDegreeCoordOn_def,
    logExpDegreeStepOn_eq_logDegreeStepOn_of_finite hfin hk]

/-- If all iterated logarithmic degree coordinates are finite, `logDegreeOn` and
`logExpDegreeOn` coincide. -/
theorem logDegreeOn_eq_logExpDegreeOn_of_hasFiniteLogDegreeOn {X : Set ℝ} {f : ℝ → ℝ}
    (hfin : HasFiniteLogDegreeOn X f) : logDegreeOn X f = logExpDegreeOn X f := by
  rw [logDegreeOn_def, logExpDegreeOn_def]; congr 1; ext k
  exact (logExpDegreeCoordOn_eq_logDegreeCoordOn_of_finite
    (n := k) (fun j _ ↦ hfin j) (Nat.le_succ k)).symm

/-- Strict inequality in `logDegreeOn` implies strict inequality in `logExpDegreeOn`. -/
theorem logExpDegreeOn_lt_of_logDegreeOn_lt {X Y : Set ℝ} {f g : ℝ → ℝ}
    (h : logDegreeOn X f < logDegreeOn Y g) : logExpDegreeOn X f < logExpDegreeOn Y g := by
  rw [logDegreeOn_def, logDegreeOn_def, toLex_lt_iff_exists] at h
  obtain ⟨n, hpre, hlt⟩ := h
  have hfin_f : ∀ j < n, logDegreeCoordOn X f j ≠ ⊥ ∧ logDegreeCoordOn X f j ≠ ⊤ := fun j hj ↦
    ⟨fun hb ↦ not_lt_bot (logDegreeCoordOn_eq_bot_of_le ((hpre j hj).symm.trans hb) hj.le ▸ hlt),
     fun ht ↦ not_top_lt (logDegreeCoordOn_eq_top_of_le ht hj.le ▸ hlt)⟩
  have hfin_g : ∀ j < n, logDegreeCoordOn Y g j ≠ ⊥ ∧ logDegreeCoordOn Y g j ≠ ⊤ := fun j hj ↦ by
    rw [← hpre j hj]; exact hfin_f j hj
  rw [logExpDegreeOn_def, logExpDegreeOn_def, toLex_lt_iff_exists]
  refine ⟨n, fun j hj ↦ ?_, ?_⟩
  · rw [logExpDegreeCoordOn_def, logExpDegreeCoordOn_def,
      logExpDegreeStepOn_eq_logDegreeStepOn_of_lt_finite (fun i hi ↦ hfin_f i (hi.trans hj)),
      logExpDegreeStepOn_eq_logDegreeStepOn_of_lt_finite (fun i hi ↦ hfin_g i (hi.trans hj))]
    exact hpre j hj
  · rw [logExpDegreeCoordOn_def, logExpDegreeCoordOn_def,
      logExpDegreeStepOn_eq_logDegreeStepOn_of_lt_finite hfin_f,
      logExpDegreeStepOn_eq_logDegreeStepOn_of_lt_finite hfin_g]
    exact hlt

/-- Non-strict inequality in `logExpDegreeOn` implies non-strict inequality in `logDegreeOn`. -/
theorem logDegreeOn_le_of_logExpDegreeOn_le {X Y : Set ℝ} {f g : ℝ → ℝ}
    (h : logExpDegreeOn X f ≤ logExpDegreeOn Y g) : logDegreeOn X f ≤ logDegreeOn Y g :=
  by_contra fun hnot ↦ by
    push Not at hnot; exact not_lt_of_ge h (logExpDegreeOn_lt_of_logDegreeOn_lt hnot)

end BridgeBetweenLogAndLogExp

end Asymptotics
