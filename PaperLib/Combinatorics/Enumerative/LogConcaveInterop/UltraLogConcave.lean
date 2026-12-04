module

public import TauCeti.Analysis.Convex.LogConcave
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Order.Monotone.UnimodalSequence
public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Log-Concave Sequences, Ultra-Log-Concavity, and Real-Rooted Bridges

This module develops paper-independent interoperability foundations bridging continuous
log-concave functions (`TauCeti.Analysis.Convex.LogConcave`), discrete nonnegative log-concave
sequences on `ℕ`, Pemantle–Liggett ultra-log-concave sequences of finite and infinite order,
unimodality with mode-plateau and at-most-two-adjacent-modes theorems, and Newton's real-rooted
polynomial coefficient inequalities.

## Main Definitions

- `Combinatorics.LogConcaveInterop.HasNoInternalZerosSeq`: absence of internal zeros for a
  sequence `a : ℕ → R`, i.e., `i ≤ j ≤ k` and `0 < a i`, `0 < a k` imply `0 < a j`.
- `Combinatorics.LogConcaveInterop.IsLogConcaveSeq`: nonnegative log-concave sequence on `ℕ`,
  requiring `∀ k, 0 ≤ a k` and `∀ k, a k * a (k + 2) ≤ a (k + 1) ^ 2`.
- `Combinatorics.LogConcaveInterop.IsModeSeq` and `Combinatorics.LogConcaveInterop.IsUnimodalSeq`:
  unimodality of sequences on `ℕ`.
- `Combinatorics.LogConcaveInterop.IsUltraLogConcaveSeq`: Pemantle–Liggett order-`n`
  ultra-log-concavity (`a_k / n.choose k` log-concave on `{0, ..., n}`, supported on `{0, ..., n}`,
  nonnegative, with no internal zeros).
- `Combinatorics.LogConcaveInterop.IsUltraLogConcaveInfSeq`: infinite-order ultra-log-concavity
  (`k! * a_k` log-concave, nonnegative, with no internal zeros).

## Main Results

- `Combinatorics.LogConcaveInterop.isLogConcaveSeq_of_tauCetiLogConcave`: restriction of a
  continuous `TauCeti.LogConcave` profile `f : ℝ → ℝ≥0∞` (and more generally along any arithmetic
  progression in a real module) yields a discrete log-concave sequence with no internal zeros.
- `Combinatorics.LogConcaveInterop.ultraLogConcave_implies_logConcave_noInternalZeros`: every
  order-`n` ultra-log-concave sequence is log-concave with no internal zeros.
- `Combinatorics.LogConcaveInterop.unimodal_of_logConcaveSeq_noInternalZeros`: every finitely
  supported log-concave sequence with no internal zeros is unimodal, with a contiguous mode
  plateau, and at most two adjacent modes under strict or ultra-log-concavity.
- `Combinatorics.LogConcaveInterop.newton_realRooted_ultraLogConcave`: Newton's theorem that the
  coefficients of a real-rooted polynomial over `ℝ` with nonnegative coefficients form an
  ultra-log-concave sequence of order `d` for any `d ≥ p.natDegree`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

open scoped ENNReal Polynomial

public section

namespace Combinatorics.LogConcaveInterop

/-! ### 1. Sequences Without Internal Zeros -/

/-- A sequence `a : ℕ → R` has no internal zeros if whenever `i ≤ j ≤ k` and both `a i` and `a k`
are strictly positive, `a j` is also strictly positive. -/
def HasNoInternalZerosSeq {R : Type*} [Zero R] [Preorder R] (a : ℕ → R) : Prop :=
  ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j

/-- Definitional unfolding of `HasNoInternalZerosSeq`. -/
lemma hasNoInternalZerosSeq_def {R : Type*} [Zero R] [Preorder R] (a : ℕ → R) :
    HasNoInternalZerosSeq a =
      (∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j) := by rfl

/-- Characterization of `HasNoInternalZerosSeq`. -/
@[simp]
lemma hasNoInternalZerosSeq_iff {R : Type*} [Zero R] [Preorder R] {a : ℕ → R} :
    HasNoInternalZerosSeq a ↔
      ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j := by rfl

/-- Every strictly positive sequence has no internal zeros. -/
theorem hasNoInternalZerosSeq_of_pos {R : Type*} [Zero R] [Preorder R] {a : ℕ → R}
    (ha : ∀ k, 0 < a k) : HasNoInternalZerosSeq a :=
  fun _ j _ _ _ _ _ ↦ ha j

/-- Every constant sequence has no internal zeros. -/
theorem hasNoInternalZerosSeq_const {R : Type*} [Zero R] [Preorder R] (c : R) :
    HasNoInternalZerosSeq (fun _ : ℕ ↦ c) :=
  fun _ _ _ _ _ hi _ ↦ hi

/-- The zero sequence has no internal zeros. -/
theorem hasNoInternalZerosSeq_zero {R : Type*} [Zero R] [Preorder R] :
    HasNoInternalZerosSeq (fun _ : ℕ ↦ (0 : R)) :=
  hasNoInternalZerosSeq_const 0

/-- Shifting a sequence with no internal zeros preserves the property. -/
theorem HasNoInternalZerosSeq.shift {R : Type*} [Zero R] [Preorder R] {a : ℕ → R}
    (ha : HasNoInternalZerosSeq a) (s : ℕ) :
    HasNoInternalZerosSeq (fun k ↦ a (k + s)) := by
  intro i j k hij hjk hi hk
  exact ha (Nat.add_le_add_right hij s) (Nat.add_le_add_right hjk s) hi hk

/-- Restricting a sequence with no internal zeros to any finite prefix `Fin n` has no internal
zeros. -/
theorem HasNoInternalZerosSeq.hasNoInternalZerosFin {R : Type*} [Zero R] [Preorder R] {a : ℕ → R}
    (ha : HasNoInternalZerosSeq a) (n : ℕ) :
    HasNoInternalZerosFin (fun i : Fin n ↦ a i.val) := by
  intro i j k hij hjk hi hk
  exact ha hij hjk hi hk

/-- A sequence on `ℕ` has no internal zeros iff every finite prefix `Fin n` has no internal
zeros. -/
theorem hasNoInternalZerosSeq_iff_forall_hasNoInternalZerosFin {R : Type*} [Zero R] [Preorder R]
    (a : ℕ → R) :
    HasNoInternalZerosSeq a ↔ ∀ n : ℕ, HasNoInternalZerosFin (fun i : Fin n ↦ a i.val) := by
  constructor
  · intro ha n
    exact ha.hasNoInternalZerosFin n
  · intro h i j k hij hjk hi hk
    exact h (k + 1) (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (k := ⟨k, by omega⟩) hij hjk hi hk

/-- The positive support `{k : ℕ | 0 < a k}` of a sequence with no internal zeros is
order-convex. -/
theorem HasNoInternalZerosSeq.ordConnected_posSupport {R : Type*} [Zero R] [Preorder R]
    {a : ℕ → R} (ha : HasNoInternalZerosSeq a) :
    Set.OrdConnected {k : ℕ | 0 < a k} := by
  constructor
  intro i hi k hk j hj
  exact ha hj.1 hj.2 hi hk

/-- Pointwise multiplication preserves `HasNoInternalZerosSeq` for nonnegative sequences in a
strictly ordered semiring. -/
theorem HasNoInternalZerosSeq.mul {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : ℕ → R} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha : HasNoInternalZerosSeq a) (hb : HasNoInternalZerosSeq b) :
    HasNoInternalZerosSeq (fun k ↦ a k * b k) := by
  intro i j k hij hjk hi hk
  have hai : 0 < a i := lt_of_le_of_ne (ha0 i) (fun h ↦ by simp [← h] at hi)
  have hbi : 0 < b i := lt_of_le_of_ne (hb0 i) (fun h ↦ by simp [← h] at hi)
  have hak : 0 < a k := lt_of_le_of_ne (ha0 k) (fun h ↦ by simp [← h] at hk)
  have hbk : 0 < b k := lt_of_le_of_ne (hb0 k) (fun h ↦ by simp [← h] at hk)
  exact mul_pos (ha hij hjk hai hak) (hb hij hjk hbi hbk)

/-- Scalar multiplication by a nonnegative constant preserves `HasNoInternalZerosSeq`. -/
theorem HasNoInternalZerosSeq.const_mul {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : ℕ → R} (ha0 : ∀ k, 0 ≤ a k) (ha : HasNoInternalZerosSeq a)
    {c : R} (hc : 0 ≤ c) :
    HasNoInternalZerosSeq (fun k ↦ c * a k) :=
  (hasNoInternalZerosSeq_const c).mul (fun _ ↦ hc) ha0 ha

/-- An order embedding preserving `0` reflects and preserves `HasNoInternalZerosSeq`. -/
theorem hasNoInternalZerosSeq_orderEmbedding_iff {R S : Type*} [Zero R] [Preorder R]
    [Zero S] [Preorder S] (e : R ↪o S) (h0 : e 0 = 0) (a : ℕ → R) :
    HasNoInternalZerosSeq (e ∘ a) ↔ HasNoInternalZerosSeq a := by
  constructor
  · intro h i j k hij hjk hi hk
    have h' : 0 < (e ∘ a) j :=
      h hij hjk (by simpa [h0] using e.lt_iff_lt.mpr hi)
        (by simpa [h0] using e.lt_iff_lt.mpr hk)
    have h'' : e 0 < e (a j) := by simpa [h0] using h'
    exact e.lt_iff_lt.mp h''
  · intro h i j k hij hjk hi hk
    have hi' : 0 < a i := e.lt_iff_lt.mp (by simpa [h0] using hi)
    have hk' : 0 < a k := e.lt_iff_lt.mp (by simpa [h0] using hk)
    simpa [h0] using e.lt_iff_lt.mpr (h hij hjk hi' hk')

/-- Casting a `ℕ`-valued sequence into a strictly ordered semiring preserves and reflects
`HasNoInternalZerosSeq`. -/
theorem hasNoInternalZerosSeq_natCast_iff {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] (a : ℕ → ℕ) :
    HasNoInternalZerosSeq (fun k ↦ (a k : R)) ↔ HasNoInternalZerosSeq a := by
  constructor
  · intro h i j k hij hjk hi hk
    exact Nat.cast_pos.mp (h hij hjk (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hk))
  · intro h i j k hij hjk hi hk
    exact Nat.cast_pos.mpr (h hij hjk (Nat.cast_pos.mp hi) (Nat.cast_pos.mp hk))

/-! ### 2. Discrete Nonnegative Log-Concave Sequences -/

/-- A sequence `a : ℕ → R` is log-concave (`IsLogConcaveSeq a`) if every entry is nonnegative and
`a k * a (k + 2) ≤ a (k + 1) ^ 2` for all `k : ℕ`. -/
def IsLogConcaveSeq {R : Type*} [Monoid R] [Zero R] [Preorder R] (a : ℕ → R) : Prop :=
  (∀ k : ℕ, 0 ≤ a k) ∧ ∀ k : ℕ, a k * a (k + 2) ≤ a (k + 1) ^ 2

/-- Definitional unfolding of `IsLogConcaveSeq`. -/
lemma isLogConcaveSeq_def {R : Type*} [Monoid R] [Zero R] [Preorder R] (a : ℕ → R) :
    IsLogConcaveSeq a =
      ((∀ k : ℕ, 0 ≤ a k) ∧ ∀ k : ℕ, a k * a (k + 2) ≤ a (k + 1) ^ 2) := by rfl

/-- Characterization of `IsLogConcaveSeq`. -/
@[simp]
lemma isLogConcaveSeq_iff {R : Type*} [Monoid R] [Zero R] [Preorder R] {a : ℕ → R} :
    IsLogConcaveSeq a ↔
      (∀ k : ℕ, 0 ≤ a k) ∧ ∀ k : ℕ, a k * a (k + 2) ≤ a (k + 1) ^ 2 := by rfl

/-- Nonnegativity of entries of a log-concave sequence. -/
lemma IsLogConcaveSeq.nonneg {R : Type*} [Monoid R] [Zero R] [Preorder R] {a : ℕ → R}
    (ha : IsLogConcaveSeq a) (k : ℕ) : 0 ≤ a k := ha.1 k

/-- Consecutive three-term log-concavity inequality `a k * a (k + 2) ≤ a (k + 1) ^ 2`. -/
lemma IsLogConcaveSeq.sq_ge {R : Type*} [Monoid R] [Zero R] [Preorder R] {a : ℕ → R}
    (ha : IsLogConcaveSeq a) (k : ℕ) : a k * a (k + 2) ≤ a (k + 1) ^ 2 := ha.2 k

/-- Indexed three-term log-concavity inequality for `1 ≤ n`. -/
lemma IsLogConcaveSeq.sq_ge_of_one_le {R : Type*} [Monoid R] [Zero R] [Preorder R] {a : ℕ → R}
    (ha : IsLogConcaveSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a (n - 1) * a (n + 1) ≤ a n ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using ha.2 k

/-- Bidirectional bridge between `Combinatorics.LogConcaveInterop.IsLogConcaveSeq` and the
unsigned `_root_.IsLogConcaveSeq` from `PaperLib.Combinatorics.Enumerative.LogConcaveSeq`. -/
theorem isLogConcaveSeq_iff_nonneg_and_root {R : Type*} [Monoid R] [Zero R] [Preorder R]
    (a : ℕ → R) :
    IsLogConcaveSeq a ↔ (∀ k : ℕ, 0 ≤ a k) ∧ _root_.IsLogConcaveSeq a := by
  rw [isLogConcaveSeq_iff, _root_.isLogConcaveSeq_iff_succ]

/-- Every finite prefix of a log-concave sequence satisfies `IsLogConcaveFin`. -/
theorem IsLogConcaveSeq.isLogConcaveFin {R : Type*} [Monoid R] [Zero R] [Preorder R] {a : ℕ → R}
    (ha : IsLogConcaveSeq a) (m : ℕ) :
    IsLogConcaveFin (fun i : Fin m ↦ a i.val) := by
  intro k _
  exact ha.2 k

/-- Bidirectional characterization of `IsLogConcaveSeq` via all finite prefixes. -/
theorem isLogConcaveSeq_iff_nonneg_and_forall_isLogConcaveFin {R : Type*} [Monoid R] [Zero R]
    [Preorder R] (a : ℕ → R) :
    IsLogConcaveSeq a ↔
      (∀ k : ℕ, 0 ≤ a k) ∧ ∀ m : ℕ, IsLogConcaveFin (fun i : Fin m ↦ a i.val) := by
  rw [isLogConcaveSeq_iff_nonneg_and_root, _root_.isLogConcaveSeq_iff_forall_isLogConcaveFin]

/-- Every nonnegative constant sequence is log-concave. -/
theorem isLogConcaveSeq_const {R : Type*} [Monoid R] [Zero R] [Preorder R] {c : R} (hc : 0 ≤ c) :
    IsLogConcaveSeq (fun _ : ℕ ↦ c) :=
  ⟨fun _ ↦ hc, fun _ ↦ by rw [sq]⟩

/-- The zero sequence is log-concave. -/
theorem isLogConcaveSeq_zero {R : Type*} [Monoid R] [Zero R] [Preorder R] :
    IsLogConcaveSeq (fun _ : ℕ ↦ (0 : R)) :=
  isLogConcaveSeq_const le_rfl

/-- Every nonnegative geometric sequence `k ↦ c * r ^ k` is log-concave. -/
theorem isLogConcaveSeq_geom {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {c r : R} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    IsLogConcaveSeq (fun k : ℕ ↦ c * r ^ k) := by
  refine ⟨fun k ↦ mul_nonneg hc (pow_nonneg hr k), fun k ↦ le_of_eq ?_⟩
  ring

/-- Shifting a log-concave sequence preserves log-concavity. -/
theorem IsLogConcaveSeq.shift {R : Type*} [Monoid R] [Zero R] [Preorder R] {a : ℕ → R}
    (ha : IsLogConcaveSeq a) (s : ℕ) :
    IsLogConcaveSeq (fun k ↦ a (k + s)) := by
  refine ⟨fun k ↦ ha.1 (k + s), fun k ↦ ?_⟩
  have h := ha.2 (k + s)
  simpa [Nat.add_right_comm, Nat.add_assoc] using h

/-- Pointwise multiplication preserves `IsLogConcaveSeq`. -/
theorem IsLogConcaveSeq.mul {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {a b : ℕ → R} (ha : IsLogConcaveSeq a) (hb : IsLogConcaveSeq b) :
    IsLogConcaveSeq (fun k ↦ a k * b k) := by
  refine ⟨fun k ↦ mul_nonneg (ha.1 k) (hb.1 k), fun k ↦ ?_⟩
  have hsq : 0 ≤ a (k + 1) ^ 2 := by
    rw [sq]; exact mul_nonneg (ha.1 _) (ha.1 _)
  have hmul := mul_le_mul (ha.2 k) (hb.2 k) (mul_nonneg (hb.1 k) (hb.1 (k + 2))) hsq
  calc
    a k * b k * (a (k + 2) * b (k + 2))
        = (a k * a (k + 2)) * (b k * b (k + 2)) := by ring
    _ ≤ a (k + 1) ^ 2 * b (k + 1) ^ 2 := hmul
    _ = (a (k + 1) * b (k + 1)) ^ 2 := by ring

/-- Nonnegative scalar multiplication preserves `IsLogConcaveSeq`. -/
theorem IsLogConcaveSeq.const_mul {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {a : ℕ → R} (ha : IsLogConcaveSeq a) {c : R} (hc : 0 ≤ c) :
    IsLogConcaveSeq (fun k ↦ c * a k) :=
  (isLogConcaveSeq_const hc).mul ha

/-- Exponential tilting `k ↦ r ^ k * a k` for `0 ≤ r` preserves `IsLogConcaveSeq`. -/
theorem IsLogConcaveSeq.pow_mul {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {a : ℕ → R} (ha : IsLogConcaveSeq a) {r : R} (hr : 0 ≤ r) :
    IsLogConcaveSeq (fun k ↦ r ^ k * a k) := by
  have hg : IsLogConcaveSeq (fun k : ℕ ↦ 1 * r ^ k) := isLogConcaveSeq_geom zero_le_one hr
  simpa using hg.mul ha

/-- An order embedding preserving `0` and `*` preserves and reflects `IsLogConcaveSeq`. -/
theorem isLogConcaveSeq_orderEmbedding_iff {R S : Type*} [Monoid R] [Zero R] [Preorder R]
    [Monoid S] [Zero S] [Preorder S] (e : R ↪o S) (h0 : e 0 = 0)
    (hmul : ∀ x y, e (x * y) = e x * e y) (a : ℕ → R) :
    IsLogConcaveSeq (e ∘ a) ↔ IsLogConcaveSeq a := by
  constructor
  · intro h
    refine ⟨fun k ↦ e.le_iff_le.mp (by simpa [h0] using h.1 k), fun k ↦ ?_⟩
    have hk := h.2 k
    simp only [Function.comp_apply, sq] at hk ⊢
    rw [← hmul, ← hmul] at hk
    exact e.le_iff_le.mp hk
  · intro h
    refine ⟨fun k ↦ by simpa [h0] using e.le_iff_le.mpr (h.1 k), fun k ↦ ?_⟩
    simp only [Function.comp_apply, sq]
    rw [← hmul, ← hmul]
    exact e.le_iff_le.mpr (by simpa [sq] using h.2 k)

/-- Casting a `ℕ`-valued sequence into a strictly ordered semiring preserves and reflects
`IsLogConcaveSeq`. -/
theorem isLogConcaveSeq_natCast_iff {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] (a : ℕ → ℕ) :
    IsLogConcaveSeq (fun k ↦ (a k : R)) ↔ IsLogConcaveSeq a := by
  rw [isLogConcaveSeq_iff_nonneg_and_root, isLogConcaveSeq_iff_nonneg_and_root,
    _root_.isLogConcaveSeq_natCast_iff]
  simp

/-- Non-adjacent `2 × 2` minor inequality for a log-concave sequence without internal zeros:
for `1 ≤ i ≤ j`, `a (i - 1) * a (j + 1) ≤ a i * a j`. -/
theorem IsLogConcaveSeq.mul_sub_one_add_one_le {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : ℕ → R} (hlc : IsLogConcaveSeq a) (hnoz : HasNoInternalZerosSeq a)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    a (i - 1) * a (j + 1) ≤ a i * a j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero =>
    simpa [sq] using hlc.sq_ge_of_one_le hi
  | succ d ih =>
    have hidx : i + (d + 1) + 1 = i + d + 2 := by omega
    rw [hidx]
    by_cases hmid : a (i + d) = 0
    · have hzero : a (i - 1) = 0 ∨ a (i + d + 2) = 0 := by
        by_contra hboth
        push Not at hboth
        have hpos1 : 0 < a (i - 1) := lt_of_le_of_ne (hlc.1 _) (Ne.symm hboth.1)
        have hpos2 : 0 < a (i + d + 2) := lt_of_le_of_ne (hlc.1 _) (Ne.symm hboth.2)
        have hposm : 0 < a (i + d) := hnoz (by omega) (by omega) hpos1 hpos2
        exact (ne_of_gt hposm) hmid
      rcases hzero with h1 | h2
      · rw [h1, zero_mul]
        exact mul_nonneg (hlc.1 _) (hlc.1 _)
      · rw [h2, mul_zero]
        exact mul_nonneg (hlc.1 _) (hlc.1 _)
    · have hmid_pos : 0 < a (i + d) := lt_of_le_of_ne (hlc.1 _) (Ne.symm hmid)
      have h1 : a (i - 1) * a (i + d + 1) ≤ a i * a (i + d) := ih
      have h2 : a (i + d) * a (i + d + 2) ≤ a (i + d + 1) ^ 2 := hlc.2 (i + d)
      have hprod :
          a (i + d) * (a (i - 1) * a (i + d + 2)) * a (i + d + 1) ≤
            a (i + d) * (a i * a (i + d + 1)) * a (i + d + 1) := by
        calc
          a (i + d) * (a (i - 1) * a (i + d + 2)) * a (i + d + 1)
              = (a (i - 1) * a (i + d + 1)) * (a (i + d) * a (i + d + 2)) := by ring
          _ ≤ (a i * a (i + d)) * (a (i + d + 1) ^ 2) :=
            mul_le_mul h1 h2 (mul_nonneg (hlc.1 _) (hlc.1 _)) (mul_nonneg (hlc.1 _) (hlc.1 _))
          _ = a (i + d) * (a i * a (i + d + 1)) * a (i + d + 1) := by ring
      by_cases hmid1 : a (i + d + 1) = 0
      · have hzero : a (i - 1) = 0 ∨ a (i + d + 2) = 0 := by
          by_contra hboth
          push Not at hboth
          have hpos1 : 0 < a (i - 1) := lt_of_le_of_ne (hlc.1 _) (Ne.symm hboth.1)
          have hpos2 : 0 < a (i + d + 2) := lt_of_le_of_ne (hlc.1 _) (Ne.symm hboth.2)
          have hposm : 0 < a (i + d + 1) := hnoz (by omega) (by omega) hpos1 hpos2
          exact (ne_of_gt hposm) hmid1
        rcases hzero with h' | h'
        · rw [h', zero_mul]
          exact mul_nonneg (hlc.1 _) (hlc.1 _)
        · rw [h', mul_zero]
          exact mul_nonneg (hlc.1 _) (hlc.1 _)
      · have hmid1_pos : 0 < a (i + d + 1) := lt_of_le_of_ne (hlc.1 _) (Ne.symm hmid1)
        have h' : a (i + d) * (a (i - 1) * a (i + d + 2)) ≤
            a (i + d) * (a i * a (i + d + 1)) :=
          le_of_mul_le_mul_right hprod hmid1_pos
        have hres := le_of_mul_le_mul_left h' hmid_pos
        simpa [Nat.add_assoc] using hres

/-- Spread inequality for log-concave sequences with no internal zeros: moving two indices closer
together with fixed sum increases the product `a i * a j`. -/
theorem IsLogConcaveSeq.mul_le_mul_of_sum_eq {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : ℕ → R} (hlc : IsLogConcaveSeq a) (hnoz : HasNoInternalZerosSeq a)
    {i₁ i₂ j₂ j₁ : ℕ} (hi : i₁ ≤ i₂) (hm : i₂ ≤ j₂) (hsum : i₁ + j₁ = i₂ + j₂) :
    a i₁ * a j₁ ≤ a i₂ * a j₂ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction t generalizing j₂ j₁ with
  | zero =>
    have hj : j₁ = j₂ := by omega
    subst hj
    simp
  | succ t ih =>
    have hstep : a (i₁ + t) * a (j₂ + 1) ≤ a (i₁ + (t + 1)) * a j₂ := by
      have h := hlc.mul_sub_one_add_one_le hnoz (i := i₁ + t + 1) (j := j₂) (by omega) (by omega)
      simpa [Nat.add_assoc] using h
    have hprev : a i₁ * a j₁ ≤ a (i₁ + t) * a (j₂ + 1) :=
      ih (j₂ := j₂ + 1) (j₁ := j₁) (by omega) (by omega)
    exact le_trans hprev hstep

/-! ### 3. Restriction Bridge from Continuous `TauCeti.LogConcave` Profiles -/

/-- Restricting a continuous `TauCeti.LogConcave` profile `f : E → ℝ≥0∞` along any arithmetic
progression `k ↦ f (x₀ + k • v)` yields a discrete log-concave sequence in `ℝ≥0∞`. -/
theorem isLogConcaveSeq_arithmeticProg_of_tauCetiLogConcave {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {f : E → ℝ≥0∞} (hf : TauCeti.LogConcave f) (x₀ v : E) :
    IsLogConcaveSeq (fun k : ℕ ↦ f (x₀ + (k : ℝ) • v)) := by
  refine ⟨fun _ ↦ bot_le, fun k ↦ ?_⟩
  have hmid :
      (1 / 2 : ℝ) • (x₀ + (k : ℝ) • v) + (1 / 2 : ℝ) • (x₀ + ((k + 2 : ℕ) : ℝ) • v) =
        x₀ + ((k + 1 : ℕ) : ℝ) • v := by
    rw [smul_add, smul_add, smul_smul, smul_smul]
    calc
      (1 / 2 : ℝ) • x₀ + ((1 / 2 : ℝ) * (k : ℝ)) • v +
          ((1 / 2 : ℝ) • x₀ + ((1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ)) • v)
          = ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀) +
              (((1 / 2 : ℝ) * (k : ℝ)) • v + ((1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ)) • v) := by abel
      _ = ((1 / 2 : ℝ) + 1 / 2) • x₀ +
            ((1 / 2 : ℝ) * (k : ℝ) + (1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ)) • v := by
        rw [← add_smul, ← add_smul]
      _ = x₀ + ((k + 1 : ℕ) : ℝ) • v := by
        have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
        have h2 : (1 / 2 : ℝ) * (k : ℝ) + (1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [h1, one_smul, h2]
  have hlc := hf.rpow_mul_rpow_le (x := x₀ + (k : ℝ) • v) (y := x₀ + ((k + 2 : ℕ) : ℝ) • v)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [hmid] at hlc
  have hsq :
      (f (x₀ + (k : ℝ) • v) ^ (1 / 2 : ℝ) * f (x₀ + ((k + 2 : ℕ) : ℝ) • v) ^ (1 / 2 : ℝ)) ^ 2 ≤
        f (x₀ + ((k + 1 : ℕ) : ℝ) • v) ^ 2 := by
    simpa [sq] using mul_le_mul' hlc hlc
  have hlhs :
      (f (x₀ + (k : ℝ) • v) ^ (1 / 2 : ℝ) * f (x₀ + ((k + 2 : ℕ) : ℝ) • v) ^ (1 / 2 : ℝ)) ^ 2 =
        f (x₀ + (k : ℝ) • v) * f (x₀ + ((k + 2 : ℕ) : ℝ) • v) := by
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]
    norm_num
  rw [hlhs] at hsq
  exact hsq

/-- Restricting a continuous `TauCeti.LogConcave` profile along any arithmetic progression has no
internal zeros (from convexity of its support). -/
theorem hasNoInternalZerosSeq_arithmeticProg_of_tauCetiLogConcave {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {f : E → ℝ≥0∞} (hf : TauCeti.LogConcave f) (x₀ v : E) :
    HasNoInternalZerosSeq (fun k : ℕ ↦ f (x₀ + (k : ℝ) • v)) := by
  intro i j k hij hjk hi hk
  by_cases hik : i = k
  · have hji : j = i := by omega
    simpa [hji] using hi
  · have hiltk : i < k := lt_of_le_of_ne (le_trans hij hjk) hik
    have hdenom_pos : (0 : ℝ) < (k : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hiltk
      linarith
    set a : ℝ := ((k : ℝ) - (j : ℝ)) / ((k : ℝ) - (i : ℝ))
    set b : ℝ := ((j : ℝ) - (i : ℝ)) / ((k : ℝ) - (i : ℝ))
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjk)) (le_of_lt hdenom_pos)
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)) (le_of_lt hdenom_pos)
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div]
      have hnum : (k : ℝ) - (j : ℝ) + ((j : ℝ) - (i : ℝ)) = (k : ℝ) - (i : ℝ) := by ring
      rw [hnum, div_self (ne_of_gt hdenom_pos)]
    have hcomb : a • (x₀ + (i : ℝ) • v) + b • (x₀ + (k : ℝ) • v) = x₀ + (j : ℝ) • v := by
      rw [smul_add, smul_add, smul_smul, smul_smul]
      calc
        a • x₀ + (a * (i : ℝ)) • v + (b • x₀ + (b * (k : ℝ)) • v)
            = (a • x₀ + b • x₀) + ((a * (i : ℝ)) • v + (b * (k : ℝ)) • v) := by abel
        _ = (a + b) • x₀ + (a * (i : ℝ) + b * (k : ℝ)) • v := by
          rw [← add_smul, ← add_smul]
        _ = x₀ + (j : ℝ) • v := by
          rw [hab, one_smul]
          have hscalar : a * (i : ℝ) + b * (k : ℝ) = (j : ℝ) := by
            dsimp [a, b]
            field_simp [ne_of_gt hdenom_pos]
            ring
          rw [hscalar]
    have hmem : x₀ + (j : ℝ) • v ∈ Function.support f := by
      rw [← hcomb]
      exact hf.convex_support (ne_of_gt hi) (ne_of_gt hk) ha hb hab
    exact pos_iff_ne_zero.mpr hmem

/-- Restriction transfer from a continuous `TauCeti.LogConcave` function `f : ℝ → ℝ≥0∞` to the
integer lattice `ℕ`: the sampled sequence `k ↦ f (k : ℝ)` is discrete log-concave with no internal
zeros. -/
theorem isLogConcaveSeq_of_tauCetiLogConcave {f : ℝ → ℝ≥0∞} (hf : TauCeti.LogConcave f) :
    IsLogConcaveSeq (fun k : ℕ ↦ f (k : ℝ)) ∧ HasNoInternalZerosSeq (fun k : ℕ ↦ f (k : ℝ)) := by
  have h1 := isLogConcaveSeq_arithmeticProg_of_tauCetiLogConcave hf (0 : ℝ) (1 : ℝ)
  have h2 := hasNoInternalZerosSeq_arithmeticProg_of_tauCetiLogConcave hf (0 : ℝ) (1 : ℝ)
  have heq : (fun k : ℕ ↦ f ((0 : ℝ) + (k : ℝ) • (1 : ℝ))) = (fun k : ℕ ↦ f (k : ℝ)) := by
    funext k
    simp
  rw [heq] at h1 h2
  exact ⟨h1, h2⟩

/-- Real-valued restriction transfer: sampling a finite-valued `TauCeti.LogConcave` function
`f : ℝ → ℝ≥0∞` along an arithmetic progression `x₀ + k * h` yields a discrete real log-concave
sequence with no internal zeros. -/
theorem isLogConcaveSeq_toReal_of_tauCetiLogConcave {f : ℝ → ℝ≥0∞} (hf : TauCeti.LogConcave f)
    (x₀ h : ℝ) (hfin : ∀ k : ℕ, f (x₀ + (k : ℝ) * h) ≠ ⊤) :
    IsLogConcaveSeq (fun k : ℕ ↦ (f (x₀ + (k : ℝ) * h)).toReal) ∧
      HasNoInternalZerosSeq (fun k : ℕ ↦ (f (x₀ + (k : ℝ) * h)).toReal) := by
  have hlc := isLogConcaveSeq_arithmeticProg_of_tauCetiLogConcave hf x₀ h
  have hnoz := hasNoInternalZerosSeq_arithmeticProg_of_tauCetiLogConcave hf x₀ h
  simp only [smul_eq_mul] at hlc hnoz
  refine ⟨⟨fun k ↦ ENNReal.toReal_nonneg, fun k ↦ ?_⟩, ?_⟩
  · have hk := hlc.2 k
    have hsq_ne : f (x₀ + ((k + 1 : ℕ) : ℝ) * h) ^ 2 ≠ ⊤ :=
      ENNReal.pow_ne_top (hfin (k + 1))
    have hle := ENNReal.toReal_mono hsq_ne hk
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at hle
    exact hle
  · intro i j k hij hjk hi hk
    have hi' : 0 < f (x₀ + (i : ℝ) * h) := (ENNReal.toReal_pos_iff.mp hi).1
    have hk' : 0 < f (x₀ + (k : ℝ) * h) := (ENNReal.toReal_pos_iff.mp hk).1
    have hj' : 0 < f (x₀ + (j : ℝ) * h) := hnoz hij hjk hi' hk'
    exact ENNReal.toReal_pos (ne_of_gt hj') (hfin j)

/-- Exponential of a globally concave real function restricts to a real discrete log-concave
sequence without internal zeros via `TauCeti.logConcave_ofReal_exp_iff`. -/
theorem isLogConcaveSeq_exp_of_concaveOn {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) (x₀ h : ℝ) :
    IsLogConcaveSeq (fun k : ℕ ↦ Real.exp (g (x₀ + (k : ℝ) * h))) ∧
      HasNoInternalZerosSeq (fun k : ℕ ↦ Real.exp (g (x₀ + (k : ℝ) * h))) := by
  have htau : TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (g x))) :=
    TauCeti.logConcave_ofReal_exp_iff.mpr hg
  have htr := isLogConcaveSeq_toReal_of_tauCetiLogConcave htau x₀ h (fun _ ↦ ENNReal.ofReal_ne_top)
  have heq : (fun k : ℕ ↦ (ENNReal.ofReal (Real.exp (g (x₀ + (k : ℝ) * h)))).toReal) =
      (fun k : ℕ ↦ Real.exp (g (x₀ + (k : ℝ) * h))) := by
    funext k
    exact ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))
  rwa [heq] at htr

/-- Discrete Gaussian weights `k ↦ Real.exp (-c * (k - μ) ^ 2)` for `0 ≤ c` form a discrete
log-concave sequence with no internal zeros. -/
theorem isLogConcaveSeq_gaussian_discrete {c : ℝ} (hc : 0 ≤ c) (μ : ℝ) :
    IsLogConcaveSeq (fun k : ℕ ↦ Real.exp (-c * ((k : ℝ) - μ) ^ 2)) ∧
      HasNoInternalZerosSeq (fun k : ℕ ↦ Real.exp (-c * ((k : ℝ) - μ) ^ 2)) := by
  have htau : TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2))) :=
    TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm hc
  have htr := isLogConcaveSeq_toReal_of_tauCetiLogConcave htau (-μ) 1
    (fun _ ↦ ENNReal.ofReal_ne_top)
  have heq : (fun k : ℕ ↦ (ENNReal.ofReal (Real.exp (-c * ‖-μ + (k : ℝ) * 1‖ ^ 2))).toReal) =
      (fun k : ℕ ↦ Real.exp (-c * ((k : ℝ) - μ) ^ 2)) := by
    funext k
    rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _)), Real.norm_eq_abs, sq_abs]
    congr 2
    ring
  rwa [heq] at htr

/-! ### 4. Unimodality, Mode Plateaus, and At-Most-Two-Adjacent Modes -/

/-- Index `m : ℕ` is a mode of `a : ℕ → R` if `a` is nondecreasing on `[0, m]` and nonincreasing on
`[m, ∞)`. -/
def IsModeSeq {R : Type*} [Preorder R] (a : ℕ → R) (m : ℕ) : Prop :=
  (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → a i ≤ a j) ∧
  (∀ ⦃i j : ℕ⦄, m ≤ i → i ≤ j → a j ≤ a i)

/-- Definitional unfolding of `IsModeSeq`. -/
lemma isModeSeq_def {R : Type*} [Preorder R] (a : ℕ → R) (m : ℕ) :
    IsModeSeq a m =
      ((∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → a i ≤ a j) ∧
        (∀ ⦃i j : ℕ⦄, m ≤ i → i ≤ j → a j ≤ a i)) := by rfl

/-- Characterization of `IsModeSeq`. -/
@[simp]
lemma isModeSeq_iff {R : Type*} [Preorder R] {a : ℕ → R} {m : ℕ} :
    IsModeSeq a m ↔
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → a i ≤ a j) ∧
      (∀ ⦃i j : ℕ⦄, m ≤ i → i ≤ j → a j ≤ a i) := by rfl

/-- Left monotonicity up to a mode. -/
lemma IsModeSeq.mono_left {R : Type*} [Preorder R] {a : ℕ → R} {m : ℕ} (h : IsModeSeq a m)
    {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) : a i ≤ a j := h.1 hij hjm

/-- Right antitonicity past a mode. -/
lemma IsModeSeq.anti_right {R : Type*} [Preorder R] {a : ℕ → R} {m : ℕ} (h : IsModeSeq a m)
    {i j : ℕ} (hmi : m ≤ i) (hij : i ≤ j) : a j ≤ a i := h.2 hmi hij

/-- Every entry is bounded above by the value at a mode. -/
theorem IsModeSeq.le_mode {R : Type*} [Preorder R] {a : ℕ → R} {m : ℕ} (h : IsModeSeq a m)
    (k : ℕ) : a k ≤ a m := by
  rcases le_total k m with hkm | hmk
  · exact h.1 hkm le_rfl
  · exact h.2 le_rfl hmk

/-- A sequence `a : ℕ → R` is unimodal if it possesses a mode `m : ℕ`. -/
def IsUnimodalSeq {R : Type*} [Preorder R] (a : ℕ → R) : Prop :=
  ∃ m : ℕ, IsModeSeq a m

/-- Definitional unfolding of `IsUnimodalSeq`. -/
lemma isUnimodalSeq_def {R : Type*} [Preorder R] (a : ℕ → R) :
    IsUnimodalSeq a = (∃ m : ℕ, IsModeSeq a m) := by rfl

/-- Characterization of `IsUnimodalSeq`. -/
@[simp]
lemma isUnimodalSeq_iff {R : Type*} [Preorder R] {a : ℕ → R} :
    IsUnimodalSeq a ↔ ∃ m : ℕ, IsModeSeq a m := by rfl

/-- Adjacent-step criterion for `IsModeSeq`. -/
theorem isModeSeq_iff_adjacent {R : Type*} [Preorder R] {a : ℕ → R} {m : ℕ} :
    IsModeSeq a m ↔
      (∀ i : ℕ, i < m → a i ≤ a (i + 1)) ∧ (∀ j : ℕ, m ≤ j → a (j + 1) ≤ a j) := by
  constructor
  · intro h
    exact ⟨fun i hi ↦ h.1 (Nat.le_succ i) hi, fun j hj ↦ h.2 hj (Nat.le_succ j)⟩
  · rintro ⟨hL, hR⟩
    refine ⟨?_, ?_⟩
    · intro i j hij hjm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero => simp
      | succ d ih =>
        exact le_trans (ih (by omega) (by omega)) (hL (i + d) (by omega))
    · intro i j hmi hij
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero => simp
      | succ d ih =>
        exact le_trans (hR (i + d) (by omega)) (ih (by omega))

/-- Restricting a unimodal sequence on `ℕ` to any nonempty prefix `Fin (n + 1)` yields a
`IsUnimodalFin` sequence. -/
theorem IsUnimodalSeq.isUnimodalFin {R : Type*} [Preorder R] {a : ℕ → R} (h : IsUnimodalSeq a)
    (n : ℕ) : IsUnimodalFin (fun i : Fin (n + 1) ↦ a i.val) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨⟨min m n, by omega⟩, ?_, ?_⟩
  · intro i j hij hjm
    exact hm.1 hij (le_trans hjm (Nat.min_le_left m n))
  · intro i j hmi hij
    by_cases hmn : m ≤ n
    · have hmin : min m n = m := Nat.min_eq_left hmn
      have hmi' : m ≤ i.val := by
        have h1 : min m n ≤ i.val := hmi
        omega
      exact hm.2 hmi' hij
    · have hmin : min m n = n := Nat.min_eq_right (by omega)
      have hi : i.val = n := by
        have h1 : min m n ≤ i.val := hmi
        omega
      have hj : j.val = n := by omega
      simp [hi, hj]

/-- Every finite prefix of a log-concave sequence without internal zeros is unimodal. -/
theorem isUnimodalFin_of_isLogConcaveSeq_noInternalZeros {R : Type*} [CommSemiring R]
    [LinearOrder R] [IsStrictOrderedRing R] {a : ℕ → R} (hlc : IsLogConcaveSeq a)
    (hnoz : HasNoInternalZerosSeq a) (n : ℕ) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦ a i.val) := by
  have hstep_dec : ∀ {i j : ℕ}, i ≤ j → a (i + 1) < a i → a (j + 1) ≤ a j := by
    intro i j hij hlt
    rcases eq_or_lt_of_le hij with rfl | hij'
    · exact le_of_lt hlt
    · have hpos : 0 < a i := lt_of_le_of_lt (hlc.1 (i + 1)) hlt
      have hle : a i * a (j + 1) ≤ a (i + 1) * a j := by
        have h := hlc.mul_sub_one_add_one_le hnoz (i := i + 1) (j := j) (by omega) (by omega)
        simpa using h
      have hmul : a i * a (j + 1) ≤ a i * a j :=
        le_trans hle (mul_le_mul_of_nonneg_right (le_of_lt hlt) (hlc.1 j))
      exact le_of_mul_le_mul_left hmul hpos
  classical
  by_cases hdec : ∃ i : Fin (n + 1), ∃ hi : i.val + 1 < n + 1, a (i.val + 1) < a i.val
  · have hex : ∃ k : ℕ, k + 1 < n + 1 ∧ a (k + 1) < a k := by
      obtain ⟨i, hi, hlt⟩ := hdec
      exact ⟨i.val, hi, hlt⟩
    let m := Nat.find hex
    have hm_spec : m + 1 < n + 1 ∧ a (m + 1) < a m := Nat.find_spec hex
    refine ⟨⟨m, by omega⟩, ?_⟩
    apply IsModeOfFin.of_adjacent
    · intro i hi him
      by_contra hnot
      push Not at hnot
      exact Nat.find_min hex him ⟨hi, hnot⟩
    · intro j hj hmj
      exact hstep_dec hmj hm_spec.2
  · push Not at hdec
    refine ⟨Fin.last n, ?_⟩
    apply IsModeOfFin.of_adjacent
    · intro i hi _
      exact hdec i hi
    · intro j hj hnj
      exfalso
      have : n ≤ j.val := hnj
      omega

/-- Every log-concave sequence without internal zeros on `ℕ` is either globally monotone
(nondecreasing forever) or unimodal. -/
theorem monotone_or_isUnimodalSeq_of_isLogConcaveSeq {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : ℕ → R} (hlc : IsLogConcaveSeq a) (hnoz : HasNoInternalZerosSeq a) :
    Monotone a ∨ IsUnimodalSeq a := by
  classical
  by_cases hdec : ∃ k : ℕ, a (k + 1) < a k
  · right
    let m := Nat.find hdec
    have hm : a (m + 1) < a m := Nat.find_spec hdec
    refine ⟨m, isModeSeq_iff_adjacent.mpr ⟨?_, ?_⟩⟩
    · intro i hi
      by_contra hnot
      push Not at hnot
      exact Nat.find_min hdec hi hnot
    · intro j hmj
      rcases eq_or_lt_of_le hmj with rfl | hmj'
      · exact le_of_lt hm
      · have hpos : 0 < a m := lt_of_le_of_lt (hlc.1 (m + 1)) hm
        have hle : a m * a (j + 1) ≤ a (m + 1) * a j := by
          have h := hlc.mul_sub_one_add_one_le hnoz (i := m + 1) (j := j) (by omega) (by omega)
          simpa using h
        exact le_of_mul_le_mul_left
          (le_trans hle (mul_le_mul_of_nonneg_right (le_of_lt hm) (hlc.1 j))) hpos
  · left
    push Not at hdec
    exact monotone_nat_of_le_succ hdec

/-- Every finitely supported log-concave sequence without internal zeros is unimodal on `ℕ`. -/
theorem unimodal_of_logConcaveSeq_noInternalZeros {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : ℕ → R} (hlc : IsLogConcaveSeq a) (hnoz : HasNoInternalZerosSeq a)
    {N : ℕ} (hsupp : ∀ k : ℕ, N < k → a k = 0) :
    IsUnimodalSeq a := by
  rcases monotone_or_isUnimodalSeq_of_isLogConcaveSeq hlc hnoz with hmono | huni
  · refine ⟨0, isModeSeq_iff_adjacent.mpr ⟨fun _ hi ↦ by omega, fun j _ ↦ ?_⟩⟩
    have h0 : a (j + 1) ≤ a (N + 1) := by
      rcases le_or_gt (j + 1) (N + 1) with hle | hgt
      · exact hmono hle
      · rw [hsupp (j + 1) (by omega), hsupp (N + 1) (by omega)]
    rw [hsupp (N + 1) (by omega)] at h0
    have hj1 : a (j + 1) = 0 := le_antisymm h0 (hlc.1 (j + 1))
    rw [hj1]
    exact hlc.1 j
  · exact huni

/-- Mode plateau theorem: any index between two modes of a sequence is itself a mode with the same
maximum value. -/
theorem isModeSeq_plateau {R : Type*} [PartialOrder R] {a : ℕ → R} {m₁ m₂ k : ℕ}
    (hm₁ : IsModeSeq a m₁) (hm₂ : IsModeSeq a m₂) (h1 : m₁ ≤ k) (h2 : k ≤ m₂) :
    a k = a m₁ ∧ IsModeSeq a k := by
  have heq1 : a m₁ ≤ a m₂ := hm₂.le_mode m₁
  have heq2 : a m₂ ≤ a m₁ := hm₁.le_mode m₂
  have hmax : a m₁ = a m₂ := le_antisymm heq1 heq2
  have hak1 : a k ≤ a m₁ := hm₁.le_mode k
  have hak2 : a m₁ ≤ a k := hm₂.mono_left h1 h2
  have hak : a k = a m₁ := le_antisymm hak1 hak2
  refine ⟨hak, ?_, ?_⟩
  · intro i j hij hjk
    exact hm₂.mono_left hij (le_trans hjk h2)
  · intro i j hki hij
    exact hm₁.anti_right (le_trans h1 hki) hij

/-- At-most-two-adjacent-modes theorem: if a unimodal sequence is strictly log-concave at every
strictly positive entry and achieves a positive maximum, then any two global maximizers are either
equal or adjacent (`m₁ = m₂ ∨ m₁ + 1 = m₂ ∨ m₂ + 1 = m₁`). -/
theorem modes_adjacent_of_strictLogConcave {R : Type*} [CommSemiring R] [LinearOrder R]
    {a : ℕ → R} (huni : IsUnimodalSeq a)
    (hstrict : ∀ k : ℕ, 0 < a (k + 1) → a k * a (k + 2) < a (k + 1) ^ 2)
    (hpos : ∃ k : ℕ, 0 < a k) {m₁ m₂ : ℕ}
    (hm₁ : ∀ k : ℕ, a k ≤ a m₁) (hm₂ : ∀ k : ℕ, a k ≤ a m₂) :
    m₁ = m₂ ∨ m₁ + 1 = m₂ ∨ m₂ + 1 = m₁ := by
  have hmax_eq : a m₁ = a m₂ := le_antisymm (hm₂ m₁) (hm₁ m₂)
  obtain ⟨k₀, hk₀⟩ := hpos
  have hmax_pos : 0 < a m₁ := lt_of_lt_of_le hk₀ (hm₁ k₀)
  obtain ⟨m, hm⟩ := huni
  have hM_eq : a m = a m₁ := le_antisymm (hm₁ m) (hm.le_mode m₁)
  have hbetween : ∀ {u v w : ℕ}, u ≤ v → v ≤ w → a u = a m₁ → a w = a m₁ → a v = a m₁ := by
    intro u v w huv hvw hu hw
    apply le_antisymm (hm₁ v)
    rcases le_total v m with hvm | hmv
    · calc
        a m₁ = a u := hu.symm
        _ ≤ a v := hm.mono_left huv hvm
    · calc
        a m₁ = a w := hw.symm
        _ ≤ a v := hm.anti_right hmv hvw
  by_contra hnot
  push Not at hnot
  rcases lt_or_gt_of_ne hnot.1 with hlt | hgt
  · have hgap : m₁ + 2 ≤ m₂ := by omega
    have hmid1 : a (m₁ + 1) = a m₁ := hbetween (by omega) (by omega) rfl hmax_eq.symm
    have hmid2 : a (m₁ + 2) = a m₁ := hbetween (by omega) hgap rfl hmax_eq.symm
    have hlt' := hstrict m₁ (by rw [hmid1]; exact hmax_pos)
    rw [hmid1, hmid2, sq] at hlt'
    exact lt_irrefl _ hlt'
  · have hgap : m₂ + 2 ≤ m₁ := by omega
    have hmid1 : a (m₂ + 1) = a m₁ := hbetween (by omega) (by omega) hmax_eq.symm rfl
    have hmid2 : a (m₂ + 2) = a m₁ := hbetween (by omega) hgap hmax_eq.symm rfl
    have hlt' := hstrict m₂ (by rw [hmid1]; exact hmax_pos)
    rw [hmid1, hmid2, ← hmax_eq, sq] at hlt'
    exact lt_irrefl _ hlt'

/-! ### 5. Pemantle–Liggett Ultra-Log-Concavity (`ULC(n)` and `ULC(∞)`) -/

/-- A sequence `a : ℕ → R` is ultra-log-concave of order `n` (`IsUltraLogConcaveSeq n a`) if it is
nonnegative, supported on `{0, ..., n}`, has no internal zeros, and satisfies the
cleared-denominator Pemantle–Liggett inequality
`C(n, k + 1) ^ 2 * (a k * a (k + 2)) ≤ C(n, k) * C(n, k + 2) * a (k + 1) ^ 2`
for all `k + 2 ≤ n`. -/
def IsUltraLogConcaveSeq {R : Type*} [CommSemiring R] [Preorder R] (n : ℕ) (a : ℕ → R) : Prop :=
  (∀ k : ℕ, 0 ≤ a k) ∧
  (∀ k : ℕ, n < k → a k = 0) ∧
  HasNoInternalZerosSeq a ∧
  ∀ k : ℕ, k + 2 ≤ n →
    ((n.choose (k + 1) : R) ^ 2) * (a k * a (k + 2)) ≤
      ((n.choose k : R) * (n.choose (k + 2) : R)) * a (k + 1) ^ 2

/-- Definitional unfolding of `IsUltraLogConcaveSeq`. -/
lemma isUltraLogConcaveSeq_def {R : Type*} [CommSemiring R] [Preorder R] (n : ℕ) (a : ℕ → R) :
    IsUltraLogConcaveSeq n a =
      ((∀ k : ℕ, 0 ≤ a k) ∧
        (∀ k : ℕ, n < k → a k = 0) ∧
        HasNoInternalZerosSeq a ∧
        ∀ k : ℕ, k + 2 ≤ n →
          ((n.choose (k + 1) : R) ^ 2) * (a k * a (k + 2)) ≤
            ((n.choose k : R) * (n.choose (k + 2) : R)) * a (k + 1) ^ 2) := by rfl

/-- Characterization of `IsUltraLogConcaveSeq`. -/
@[simp]
lemma isUltraLogConcaveSeq_iff {R : Type*} [CommSemiring R] [Preorder R] {n : ℕ} {a : ℕ → R} :
    IsUltraLogConcaveSeq n a ↔
      (∀ k : ℕ, 0 ≤ a k) ∧
      (∀ k : ℕ, n < k → a k = 0) ∧
      HasNoInternalZerosSeq a ∧
      ∀ k : ℕ, k + 2 ≤ n →
        ((n.choose (k + 1) : R) ^ 2) * (a k * a (k + 2)) ≤
          ((n.choose k : R) * (n.choose (k + 2) : R)) * a (k + 1) ^ 2 := by rfl

/-- Bidirectional bridge between `IsUltraLogConcaveSeq` on `ℕ → R` and `IsUltraLogConcaveFin` on
`Fin (n + 1) → R`. -/
theorem isUltraLogConcaveSeq_iff_fin {R : Type*} [CommSemiring R] [Preorder R] {n : ℕ}
    {a : ℕ → R} :
    IsUltraLogConcaveSeq n a ↔
      (∀ k : ℕ, 0 ≤ a k) ∧
      (∀ k : ℕ, n < k → a k = 0) ∧
      HasNoInternalZerosFin (fun i : Fin (n + 1) ↦ a i.val) ∧
      IsUltraLogConcaveFin (fun i : Fin (n + 1) ↦ a i.val) := by
  constructor
  · rintro ⟨h0, hsupp, hnoz, hulc⟩
    exact ⟨h0, hsupp, hnoz.hasNoInternalZerosFin (n + 1), hulc⟩
  · rintro ⟨h0, hsupp, hnozfin, hulcfin⟩
    refine ⟨h0, hsupp, ?_, hulcfin⟩
    intro i j k hij hjk hi hk
    have hkn : k ≤ n := by
      by_contra hgt
      push Not at hgt
      rw [hsupp k hgt] at hk
      exact lt_irrefl _ hk
    exact hnozfin (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (k := ⟨k, by omega⟩) hij hjk hi hk

/-- Cleared linear-factor characterization of `IsUltraLogConcaveSeq`:
`((k + 2) * (n - k)) * (a k * a (k + 2)) ≤ ((k + 1) * (n - k - 1)) * a (k + 1) ^ 2`. -/
theorem isUltraLogConcaveSeq_iff_cleared {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {a : ℕ → R} :
    IsUltraLogConcaveSeq n a ↔
      (∀ k : ℕ, 0 ≤ a k) ∧
      (∀ k : ℕ, n < k → a k = 0) ∧
      HasNoInternalZerosSeq a ∧
      ∀ k : ℕ, k + 2 ≤ n →
        (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) * (a k * a (k + 2)) ≤
          (((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R)) * a (k + 1) ^ 2 := by
  have hbridge : ∀ k : ℕ, k + 2 ≤ n →
      (((n.choose (k + 1) : R) ^ 2) * (a k * a (k + 2)) ≤
        ((n.choose k : R) * (n.choose (k + 2) : R)) * a (k + 1) ^ 2 ↔
      (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) * (a k * a (k + 2)) ≤
        (((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R)) * a (k + 1) ^ 2) := by
    intro k hk
    have hbin_nat := Nat.binomial_ratio_sq_eq n k
    have hbin : (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) *
          ((n.choose k : R) * (n.choose (k + 2) : R)) =
        (((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R)) * (n.choose (k + 1) : R) ^ 2 := by
      exact_mod_cast hbin_nat
    have hpos_c1 : (0 : R) < (n.choose (k + 1) : R) ^ 2 :=
      pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) 2
    have hpos_f1 : (0 : R) < ((k + 2 : ℕ) : R) * ((n - k : ℕ) : R) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hpos_f1)
      have hmul' :
          ((n.choose (k + 1) : R) ^ 2) *
            ((((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) * (a k * a (k + 2))) ≤
          ((n.choose (k + 1) : R) ^ 2) *
            ((((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R)) * a (k + 1) ^ 2) := by
        calc
          ((n.choose (k + 1) : R) ^ 2) *
              ((((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) * (a k * a (k + 2)))
              = (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) *
                  (((n.choose (k + 1) : R) ^ 2) * (a k * a (k + 2))) := by ring
          _ ≤ (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) *
                (((n.choose k : R) * (n.choose (k + 2) : R)) * a (k + 1) ^ 2) := hmul
          _ = ((((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) *
                ((n.choose k : R) * (n.choose (k + 2) : R))) * a (k + 1) ^ 2 := by ring
          _ = ((((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R)) *
                (n.choose (k + 1) : R) ^ 2) * a (k + 1) ^ 2 := by rw [hbin]
          _ = ((n.choose (k + 1) : R) ^ 2) *
                ((((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R)) * a (k + 1) ^ 2) := by ring
      exact le_of_mul_le_mul_left hmul' hpos_c1
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hpos_c1)
      have hmul' :
          (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) *
            (((n.choose (k + 1) : R) ^ 2) * (a k * a (k + 2))) ≤
          (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) *
            (((n.choose k : R) * (n.choose (k + 2) : R)) * a (k + 1) ^ 2) := by
        calc
          (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) *
              (((n.choose (k + 1) : R) ^ 2) * (a k * a (k + 2)))
              = ((n.choose (k + 1) : R) ^ 2) *
                  ((((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) * (a k * a (k + 2))) := by ring
          _ ≤ ((n.choose (k + 1) : R) ^ 2) *
                ((((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R)) * a (k + 1) ^ 2) := hmul
          _ = ((((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R)) *
                (n.choose (k + 1) : R) ^ 2) * a (k + 1) ^ 2 := by ring
          _ = ((((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) *
                ((n.choose k : R) * (n.choose (k + 2) : R))) * a (k + 1) ^ 2 := by rw [← hbin]
          _ = (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) *
                (((n.choose k : R) * (n.choose (k + 2) : R)) * a (k + 1) ^ 2) := by ring
      exact le_of_mul_le_mul_left hmul' hpos_f1
  simp only [isUltraLogConcaveSeq_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun k hk ↦ hbridge k hk

/-- Field-division characterization of Pemantle–Liggett ultra-log-concavity: over a linearly ordered
field, `a` is `IsUltraLogConcaveSeq n` iff it is nonnegative, supported on `{0, ..., n}`, has no
internal zeros, and `i ↦ a i / C(n, i)` is log-concave on `Fin (n + 1)`. -/
theorem isUltraLogConcaveSeq_iff_div_logConcave {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {a : ℕ → K} :
    IsUltraLogConcaveSeq n a ↔
      (∀ k : ℕ, 0 ≤ a k) ∧
      (∀ k : ℕ, n < k → a k = 0) ∧
      HasNoInternalZerosSeq a ∧
      IsLogConcaveFin (fun i : Fin (n + 1) ↦ a i.val / (n.choose i.val : K)) := by
  simp only [isUltraLogConcaveSeq_iff, isLogConcaveFin_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h k hk
    have hk' : k + 2 ≤ n := by omega
    have hc0 : (0 : K) < (n.choose k : K) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hc1 : (0 : K) < (n.choose (k + 1) : K) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hc2 : (0 : K) < (n.choose (k + 2) : K) := Nat.cast_pos.mpr (Nat.choose_pos hk')
    have hmain := h k hk'
    rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hc0 hc2) (pow_pos hc1 2)]
    linarith
  · intro h k hk
    have hc0 : (0 : K) < (n.choose k : K) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hc1 : (0 : K) < (n.choose (k + 1) : K) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hc2 : (0 : K) < (n.choose (k + 2) : K) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hmain := h k (by omega)
    rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hc0 hc2) (pow_pos hc1 2)] at hmain
    linarith

/-- Every order-`n` ultra-log-concave sequence is strictly log-concave at every strictly positive
interior entry `a (k + 1) > 0`. -/
theorem IsUltraLogConcaveSeq.strictLogConcave_of_pos {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {a : ℕ → R} (ha : IsUltraLogConcaveSeq n a) {k : ℕ}
    (hpos : 0 < a (k + 1)) :
    a k * a (k + 2) < a (k + 1) ^ 2 := by
  by_cases hk : k + 2 ≤ n
  · have hcleared := (isUltraLogConcaveSeq_iff_cleared.mp ha).2.2.2 k hk
    have hfac_lt : ((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R) <
        ((k + 2 : ℕ) : R) * ((n - k : ℕ) : R) := by
      have hnat : (k + 1) * (n - k - 1) < (k + 2) * (n - k) := by
        set r := n - k - 1
        have hsub : n - k = r + 1 := by omega
        rw [hsub]
        nlinarith
      exact_mod_cast hnat
    have hfac_pos : (0 : R) < ((k + 2 : ℕ) : R) * ((n - k : ℕ) : R) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hlt_mul :
        (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) * (a k * a (k + 2)) <
          (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) * a (k + 1) ^ 2 :=
      lt_of_le_of_lt hcleared (mul_lt_mul_of_pos_right hfac_lt (pow_pos hpos 2))
    exact lt_of_mul_lt_mul_left hlt_mul (le_of_lt hfac_pos)
  · have hzero : a (k + 2) = 0 := ha.2.1 (k + 2) (by omega)
    rw [hzero, mul_zero]
    exact pow_pos hpos 2

/-- Every order-`n` ultra-log-concave sequence is log-concave and has no internal zeros. -/
theorem ultraLogConcave_implies_logConcave_noInternalZeros {R : Type*} [CommSemiring R]
    [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ} {a : ℕ → R} (ha : IsUltraLogConcaveSeq n a) :
    IsLogConcaveSeq a ∧ HasNoInternalZerosSeq a := by
  refine ⟨⟨ha.1, fun k ↦ ?_⟩, ha.2.2.1⟩
  by_cases hpos : 0 < a (k + 1)
  · exact le_of_lt (ha.strictLogConcave_of_pos hpos)
  · have hzero : a (k + 1) = 0 := le_antisymm (not_lt.mp hpos) (ha.1 (k + 1))
    have hprod : a k = 0 ∨ a (k + 2) = 0 := by
      by_contra hboth
      push Not at hboth
      have h1 : 0 < a k := lt_of_le_of_ne (ha.1 k) (Ne.symm hboth.1)
      have h2 : 0 < a (k + 2) := lt_of_le_of_ne (ha.1 (k + 2)) (Ne.symm hboth.2)
      have hm : 0 < a (k + 1) := ha.2.2.1 (by omega) (by omega) h1 h2
      exact (ne_of_gt hm) hzero
    rcases hprod with h | h <;> simp [h, hzero]

/-- Every order-`n` ultra-log-concave sequence is unimodal on `ℕ`, and if nonzero has at most two
global maximizers which must be equal or adjacent. -/
theorem IsUltraLogConcaveSeq.isUnimodalSeq_and_modes_adjacent {R : Type*} [CommSemiring R]
    [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ} {a : ℕ → R} (ha : IsUltraLogConcaveSeq n a)
    (hpos : ∃ k : ℕ, 0 < a k) :
    IsUnimodalSeq a ∧
      ∀ {m₁ m₂ : ℕ}, (∀ k, a k ≤ a m₁) → (∀ k, a k ≤ a m₂) →
        m₁ = m₂ ∨ m₁ + 1 = m₂ ∨ m₂ + 1 = m₁ := by
  have ⟨hlc, hnoz⟩ := ultraLogConcave_implies_logConcave_noInternalZeros ha
  have huni := unimodal_of_logConcaveSeq_noInternalZeros hlc hnoz ha.2.1
  exact ⟨huni, fun hm₁ hm₂ ↦
    modes_adjacent_of_strictLogConcave huni (fun _ h ↦ ha.strictLogConcave_of_pos h) hpos hm₁ hm₂⟩

/-- Order monotonicity of ultra-log-concavity: `ULC(n) ⊆ ULC(m)` whenever `n ≤ m`. -/
theorem IsUltraLogConcaveSeq.mono_order {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n m : ℕ} (hnm : n ≤ m) {a : ℕ → R} (ha : IsUltraLogConcaveSeq n a) :
    IsUltraLogConcaveSeq m a := by
  rw [isUltraLogConcaveSeq_iff_cleared] at ha ⊢
  refine ⟨ha.1, fun k hk ↦ ha.2.1 k (by omega), ha.2.2.1, fun k hk ↦ ?_⟩
  have hsq_nonneg : 0 ≤ a (k + 1) ^ 2 := by
    rw [sq]; exact mul_nonneg (ha.1 _) (ha.1 _)
  by_cases hkn : k + 2 ≤ n
  · have hstep := ha.2.2.2 k hkn
    have hfac_pos : (0 : R) < ((n - k : ℕ) : R) := Nat.cast_pos.mpr (by omega)
    have hcross_nat : (n - k - 1) * (m - k) ≤ (n - k) * (m - k - 1) := by
      set r := n - k - 1
      set s := m - k - 1
      have h1 : n - k = r + 1 := by omega
      have h2 : m - k = s + 1 := by omega
      have h3 : r ≤ s := by omega
      rw [h1, h2]
      nlinarith
    have hcross : (((n - k - 1 : ℕ) : R) * ((m - k : ℕ) : R)) ≤
        (((n - k : ℕ) : R) * ((m - k - 1 : ℕ) : R)) := by
      exact_mod_cast hcross_nat
    have hmul :
        ((n - k : ℕ) : R) * ((((k + 2 : ℕ) : R) * ((m - k : ℕ) : R)) * (a k * a (k + 2))) ≤
          ((n - k : ℕ) : R) *
            ((((k + 1 : ℕ) : R) * ((m - k - 1 : ℕ) : R)) * a (k + 1) ^ 2) := by
      calc
        ((n - k : ℕ) : R) * ((((k + 2 : ℕ) : R) * ((m - k : ℕ) : R)) * (a k * a (k + 2)))
            = ((m - k : ℕ) : R) *
                ((((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) * (a k * a (k + 2))) := by ring
        _ ≤ ((m - k : ℕ) : R) *
              ((((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R)) * a (k + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ = ((k + 1 : ℕ) : R) * (((n - k - 1 : ℕ) : R) * ((m - k : ℕ) : R)) * a (k + 1) ^ 2 := by
          ring
        _ ≤ ((k + 1 : ℕ) : R) * (((n - k : ℕ) : R) * ((m - k - 1 : ℕ) : R)) * a (k + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcross (Nat.cast_nonneg _)) hsq_nonneg
        _ = ((n - k : ℕ) : R) *
              ((((k + 1 : ℕ) : R) * ((m - k - 1 : ℕ) : R)) * a (k + 1) ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul hfac_pos
  · have hzero : a (k + 2) = 0 := ha.2.1 (k + 2) (by omega)
    rw [hzero, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hsq_nonneg

/-- Pointwise multiplication of an order-`n` ultra-log-concave sequence by a log-concave sequence
with no internal zeros remains order-`n` ultra-log-concave. -/
theorem IsUltraLogConcaveSeq.mul_logConcave {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {a b : ℕ → R} (ha : IsUltraLogConcaveSeq n a)
    (hb : IsLogConcaveSeq b) (hb_noz : HasNoInternalZerosSeq b) :
    IsUltraLogConcaveSeq n (fun k ↦ a k * b k) := by
  refine ⟨fun k ↦ mul_nonneg (ha.1 k) (hb.1 k),
    fun k hk ↦ by dsimp; rw [ha.2.1 k hk, zero_mul],
    ha.2.2.1.mul ha.1 hb.1 hb_noz, fun k hk ↦ ?_⟩
  have h1 := ha.2.2.2 k hk
  have h2 := hb.2 k
  have hsq_nonneg : 0 ≤ a (k + 1) ^ 2 := by
    rw [sq]; exact mul_nonneg (ha.1 _) (ha.1 _)
  have hmul := mul_le_mul h1 h2 (mul_nonneg (hb.1 k) (hb.1 (k + 2)))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hsq_nonneg)
  calc
    ((n.choose (k + 1) : R) ^ 2) * ((a k * b k) * (a (k + 2) * b (k + 2)))
        = (((n.choose (k + 1) : R) ^ 2) * (a k * a (k + 2))) * (b k * b (k + 2)) := by ring
    _ ≤ (((n.choose k : R) * (n.choose (k + 2) : R)) * a (k + 1) ^ 2) * b (k + 1) ^ 2 := hmul
    _ = ((n.choose k : R) * (n.choose (k + 2) : R)) * (a (k + 1) * b (k + 1)) ^ 2 := by ring

/-- Nonnegative scalar multiplication preserves `IsUltraLogConcaveSeq`. -/
theorem IsUltraLogConcaveSeq.const_mul {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {a : ℕ → R} (ha : IsUltraLogConcaveSeq n a) {c : R}
    (hc : 0 ≤ c) :
    IsUltraLogConcaveSeq n (fun k ↦ c * a k) := by
  have h := ha.mul_logConcave (isLogConcaveSeq_const hc) (hasNoInternalZerosSeq_const c)
  simpa [mul_comm] using h

/-- Exponential tilting `k ↦ r ^ k * a k` for `0 ≤ r` preserves `IsUltraLogConcaveSeq`. -/
theorem IsUltraLogConcaveSeq.pow_mul {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {a : ℕ → R} (ha : IsUltraLogConcaveSeq n a) {r : R}
    (hr : 0 ≤ r) :
    IsUltraLogConcaveSeq n (fun k ↦ r ^ k * a k) := by
  have hnoz_pow : HasNoInternalZerosSeq (fun k : ℕ ↦ r ^ k) := by
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · intro i j k hij hjk hi hk
      rcases k with _ | k
      · have hj : j = 0 := by omega
        simp [hj]
      · simp at hk
    · exact hasNoInternalZerosSeq_of_pos (fun k ↦ pow_pos hrpos k)
  have hlc_pow : IsLogConcaveSeq (fun k : ℕ ↦ r ^ k) := by
    simpa using isLogConcaveSeq_geom zero_le_one hr
  have h := ha.mul_logConcave hlc_pow hnoz_pow
  simpa [mul_comm] using h

/-- The `n`-th binomial row `k ↦ (n.choose k : R)` is ultra-log-concave of order `n`. -/
theorem isUltraLogConcaveSeq_choose {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) :
    IsUltraLogConcaveSeq n (fun k ↦ (n.choose k : R)) := by
  refine ⟨fun k ↦ Nat.cast_nonneg _, fun k hk ↦ by simp [Nat.choose_eq_zero_of_lt hk], ?_,
    fun k _ ↦ le_of_eq (by ring)⟩
  intro i j k hij hjk _ hk
  have hkn : k ≤ n := by
    by_contra hgt
    push Not at hgt
    simp [Nat.choose_eq_zero_of_lt hgt] at hk
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

/-- Casting a `ℕ`-valued sequence into a strictly ordered semiring preserves and reflects
`IsUltraLogConcaveSeq`. -/
theorem isUltraLogConcaveSeq_natCast_iff {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] (n : ℕ) (a : ℕ → ℕ) :
    IsUltraLogConcaveSeq n (fun k ↦ (a k : R)) ↔ IsUltraLogConcaveSeq n a := by
  simp only [isUltraLogConcaveSeq_iff, hasNoInternalZerosSeq_natCast_iff]
  constructor
  · rintro ⟨_, hsupp, hnoz, hulc⟩
    refine ⟨fun _ ↦ Nat.zero_le _, fun k hk ↦ Nat.cast_eq_zero.mp (hsupp k hk), hnoz,
      fun k hk ↦ ?_⟩
    have h := hulc k hk
    exact_mod_cast h
  · rintro ⟨_, hsupp, hnoz, hulc⟩
    refine ⟨fun _ ↦ Nat.cast_nonneg _, fun k hk ↦ by simp [hsupp k hk], hnoz, fun k hk ↦ ?_⟩
    have h := hulc k hk
    exact_mod_cast h

/-- Infinite-order ultra-log-concavity (`ULC(∞)`): `a` is nonnegative, has no internal zeros, and
`(k + 2) * (a k * a (k + 2)) ≤ (k + 1) * a (k + 1) ^ 2` for all `k` (equivalently `k! * a k` is
log-concave). -/
def IsUltraLogConcaveInfSeq {R : Type*} [CommSemiring R] [Preorder R] (a : ℕ → R) : Prop :=
  (∀ k : ℕ, 0 ≤ a k) ∧
  HasNoInternalZerosSeq a ∧
  ∀ k : ℕ, ((k + 2 : ℕ) : R) * (a k * a (k + 2)) ≤ ((k + 1 : ℕ) : R) * a (k + 1) ^ 2

/-- Definitional unfolding of `IsUltraLogConcaveInfSeq`. -/
lemma isUltraLogConcaveInfSeq_def {R : Type*} [CommSemiring R] [Preorder R] (a : ℕ → R) :
    IsUltraLogConcaveInfSeq a =
      ((∀ k : ℕ, 0 ≤ a k) ∧
        HasNoInternalZerosSeq a ∧
        ∀ k : ℕ, ((k + 2 : ℕ) : R) * (a k * a (k + 2)) ≤
          ((k + 1 : ℕ) : R) * a (k + 1) ^ 2) := by rfl

/-- Characterization of `IsUltraLogConcaveInfSeq`. -/
@[simp]
lemma isUltraLogConcaveInfSeq_iff {R : Type*} [CommSemiring R] [Preorder R] {a : ℕ → R} :
    IsUltraLogConcaveInfSeq a ↔
      (∀ k : ℕ, 0 ≤ a k) ∧
      HasNoInternalZerosSeq a ∧
      ∀ k : ℕ, ((k + 2 : ℕ) : R) * (a k * a (k + 2)) ≤
        ((k + 1 : ℕ) : R) * a (k + 1) ^ 2 := by rfl

/-- Every finite-order ultra-log-concave sequence is infinite-order ultra-log-concave
(`ULC(n) ⊆ ULC(∞)`). -/
theorem IsUltraLogConcaveSeq.isUltraLogConcaveInfSeq {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {a : ℕ → R} (ha : IsUltraLogConcaveSeq n a) :
    IsUltraLogConcaveInfSeq a := by
  rw [isUltraLogConcaveSeq_iff_cleared] at ha
  refine ⟨ha.1, ha.2.2.1, fun k ↦ ?_⟩
  have hsq_nonneg : 0 ≤ a (k + 1) ^ 2 := by
    rw [sq]; exact mul_nonneg (ha.1 _) (ha.1 _)
  by_cases hk : k + 2 ≤ n
  · have hstep := ha.2.2.2 k hk
    have hpos : (0 : R) < ((n - k : ℕ) : R) := Nat.cast_pos.mpr (by omega)
    have hle : ((n - k - 1 : ℕ) : R) ≤ ((n - k : ℕ) : R) := Nat.cast_le.mpr (by omega)
    have hmul :
        ((n - k : ℕ) : R) * (((k + 2 : ℕ) : R) * (a k * a (k + 2))) ≤
          ((n - k : ℕ) : R) * (((k + 1 : ℕ) : R) * a (k + 1) ^ 2) := by
      calc
        ((n - k : ℕ) : R) * (((k + 2 : ℕ) : R) * (a k * a (k + 2)))
            = (((k + 2 : ℕ) : R) * ((n - k : ℕ) : R)) * (a k * a (k + 2)) := by ring
        _ ≤ (((k + 1 : ℕ) : R) * ((n - k - 1 : ℕ) : R)) * a (k + 1) ^ 2 := hstep
        _ ≤ (((k + 1 : ℕ) : R) * ((n - k : ℕ) : R)) * a (k + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) hsq_nonneg
        _ = ((n - k : ℕ) : R) * (((k + 1 : ℕ) : R) * a (k + 1) ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul hpos
  · rw [ha.2.1 (k + 2) (by omega), mul_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hsq_nonneg

/-- Every infinite-order ultra-log-concave sequence is log-concave. -/
theorem IsUltraLogConcaveInfSeq.isLogConcaveSeq {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : ℕ → R} (ha : IsUltraLogConcaveInfSeq a) :
    IsLogConcaveSeq a := by
  refine ⟨ha.1, fun k ↦ ?_⟩
  have hstep := ha.2.2 k
  have hpos : (0 : R) < ((k + 2 : ℕ) : R) := Nat.cast_pos.mpr (by omega)
  have hle : ((k + 1 : ℕ) : R) ≤ ((k + 2 : ℕ) : R) := Nat.cast_le.mpr (by omega)
  have hsq_nonneg : 0 ≤ a (k + 1) ^ 2 := by
    rw [sq]; exact mul_nonneg (ha.1 _) (ha.1 _)
  exact le_of_mul_le_mul_left
    (le_trans hstep (mul_le_mul_of_nonneg_right hle hsq_nonneg)) hpos

/-- Equivalence between `IsUltraLogConcaveInfSeq a` and log-concavity (with no internal zeros) of
the factorial-scaled sequence `k ↦ (k.factorial : R) * a k`. -/
theorem isUltraLogConcaveInfSeq_iff_factorial_mul_logConcave {R : Type*} [CommSemiring R]
    [LinearOrder R] [IsStrictOrderedRing R] (a : ℕ → R) :
    IsUltraLogConcaveInfSeq a ↔
      IsLogConcaveSeq (fun k ↦ (k.factorial : R) * a k) ∧
      HasNoInternalZerosSeq (fun k ↦ (k.factorial : R) * a k) := by
  have hfac_pos : ∀ k : ℕ, (0 : R) < (k.factorial : R) := fun k ↦
    Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hnonneg_iff : (∀ k, 0 ≤ a k) ↔ ∀ k, 0 ≤ (k.factorial : R) * a k := by
    constructor
    · intro h k; exact mul_nonneg (le_of_lt (hfac_pos k)) (h k)
    · intro h k; exact nonneg_of_mul_nonneg_right (h k) (hfac_pos k)
  have hnoz_iff : HasNoInternalZerosSeq a ↔
      HasNoInternalZerosSeq (fun k ↦ (k.factorial : R) * a k) := by
    constructor
    · intro h i j k hij hjk hi hk
      exact mul_pos (hfac_pos j)
        (h hij hjk (pos_of_mul_pos_right hi (le_of_lt (hfac_pos i)))
          (pos_of_mul_pos_right hk (le_of_lt (hfac_pos k))))
    · intro h i j k hij hjk hi hk
      exact pos_of_mul_pos_right
        (h hij hjk (mul_pos (hfac_pos i) hi) (mul_pos (hfac_pos k) hk))
        (le_of_lt (hfac_pos j))
  have hineq_iff : ∀ k : ℕ,
      (((k + 2 : ℕ) : R) * (a k * a (k + 2)) ≤ ((k + 1 : ℕ) : R) * a (k + 1) ^ 2 ↔
      ((k.factorial : R) * a k) * (((k + 2).factorial : R) * a (k + 2)) ≤
        (((k + 1).factorial : R) * a (k + 1)) ^ 2) := by
    intro k
    have hfac1 : ((k + 1).factorial : R) = ((k + 1 : ℕ) : R) * (k.factorial : R) := by
      exact_mod_cast Nat.factorial_succ k
    have hfac2 : ((k + 2).factorial : R) =
        ((k + 2 : ℕ) : R) * (((k + 1 : ℕ) : R) * (k.factorial : R)) := by
      have : (k + 2).factorial = (k + 2) * ((k + 1) * k.factorial) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
      exact_mod_cast this
    have hc_pos : (0 : R) < ((k + 1 : ℕ) : R) * (k.factorial : R) ^ 2 :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (hfac_pos k) 2)
    have hL :
        ((k.factorial : R) * a k) * (((k + 2).factorial : R) * a (k + 2)) =
          (((k + 1 : ℕ) : R) * (k.factorial : R) ^ 2) *
            (((k + 2 : ℕ) : R) * (a k * a (k + 2))) := by
      rw [hfac2]; ring
    have hR :
        (((k + 1).factorial : R) * a (k + 1)) ^ 2 =
          (((k + 1 : ℕ) : R) * (k.factorial : R) ^ 2) *
            (((k + 1 : ℕ) : R) * a (k + 1) ^ 2) := by
      rw [hfac1]; ring
    rw [hL, hR]
    exact (mul_le_mul_iff_right₀ hc_pos).symm
  simp only [isUltraLogConcaveInfSeq_iff, isLogConcaveSeq_iff]
  constructor
  · rintro ⟨h0, hnoz, hineq⟩
    exact ⟨⟨hnonneg_iff.mp h0, fun k ↦ (hineq_iff k).mp (hineq k)⟩, hnoz_iff.mp hnoz⟩
  · rintro ⟨⟨h0, hineq⟩, hnoz⟩
    exact ⟨hnonneg_iff.mpr h0, hnoz_iff.mpr hnoz, fun k ↦ (hineq_iff k).mpr (hineq k)⟩

/-! ### 6. Newton's Real-Rooted Polynomial Ultra-Log-Concavity Theorem -/

/-- A polynomial over `ℝ` with nonnegative coefficients that splits over `ℝ` has all roots `≤ 0`. -/
private theorem root_nonpos_of_coeff_nonneg {p : ℝ[X]} (hp0 : p ≠ 0)
    (hcoeff : ∀ k : ℕ, 0 ≤ p.coeff k) {r : ℝ} (hr : r ∈ p.roots) : r ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have heval_zero : p.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
  have hsum_pos : 0 < p.eval r := by
    rw [Polynomial.eval_eq_sum_range]
    have hlead_pos : 0 < p.coeff p.natDegree :=
      lt_of_le_of_ne (hcoeff p.natDegree) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hp0))
    have hterm_pos : 0 < p.coeff p.natDegree * r ^ p.natDegree :=
      mul_pos hlead_pos (pow_pos hpos p.natDegree)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hcoeff i) (pow_nonneg (le_of_lt hpos) i))
        (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  linarith

/-- Every real-rooted polynomial `p : ℝ[X]` with nonnegative coefficients and `p.natDegree ≤ d`
satisfies `p.HasUltraLogConcaveCoeffsAt d`. -/
theorem hasUltraLogConcaveCoeffsAt_of_splits_nonneg {p : ℝ[X]} (hs : p.Splits)
    (hcoeff : ∀ k : ℕ, 0 ≤ p.coeff k) {d : ℕ} (hd : p.natDegree ≤ d) :
    p.HasUltraLogConcaveCoeffsAt d := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [Polynomial.hasUltraLogConcaveCoeffsAt_iff]
    refine ⟨by simp, fun _ ↦ by simp, fun _ _ _ _ _ hi _ ↦ by simp at hi, fun _ _ ↦ by simp⟩
  · have hlead_pos : 0 < p.leadingCoeff :=
      lt_of_le_of_ne (hcoeff p.natDegree) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hp0))
    have hroots_nonpos : ∀ r ∈ p.roots, r ≤ 0 := fun _ hr ↦
      root_nonpos_of_coeff_nonneg hp0 hcoeff hr
    have hfac : p = Polynomial.C p.leadingCoeff * (p.roots.map fun a ↦ Polynomial.X -
        Polynomial.C a).prod :=
      hs.eq_prod_roots
    have hcard : p.roots.card = p.natDegree := hs.natDegree_eq_card_roots.symm
    let L : List ℝ := p.roots.toList
    have hL_len : L.length = p.natDegree := by
      rw [Multiset.length_toList, hcard]
    have hprod_list : (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        ∏ s : Fin p.natDegree, (Polynomial.C (1 : ℝ) * Polynomial.X +
          Polynomial.C (-L[s.val]'(by omega))) := by
      have h1 : (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
          (L.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
        have hcoe : (L : Multiset ℝ) = p.roots := Multiset.coe_toList p.roots
        conv_lhs => rw [← hcoe]
        simp
      rw [h1, ← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [hL_len]
      · intro i hi1 hi2
        simp [sub_eq_add_neg, map_neg]
    let u : Fin d → ℝ := fun s ↦ if s.val < p.natDegree then 1 else 0
    let v : Fin d → ℝ := fun s ↦
      if h : s.val < p.natDegree then -L[s.val]'(by omega) else 1
    have hu : ∀ s, 0 ≤ u s := fun s ↦ by
      dsimp [u]; split_ifs <;> norm_num
    have hv : ∀ s, 0 ≤ v s := fun s ↦ by
      dsimp [v]
      split_ifs with hs_lt
      · have hmem : L[s.val]'(by omega) ∈ p.roots :=
          Multiset.mem_toList.mp (List.getElem_mem _)
        linarith [hroots_nonpos _ hmem]
      · norm_num
    have hprod_d :
        ∏ s : Fin d, (Polynomial.C (u s) * Polynomial.X + Polynomial.C (v s)) =
          ∏ s : Fin p.natDegree, (Polynomial.C (1 : ℝ) * Polynomial.X +
            Polynomial.C (-L[s.val]'(by omega))) := by
      rw [← Finset.prod_subset (s₁ := Finset.univ.filter (fun s : Fin d ↦ s.val < p.natDegree))
        (s₂ := Finset.univ) (Finset.subset_univ _)]
      · refine Finset.prod_bij (fun s hs' ↦ ⟨s.val, (Finset.mem_filter.mp hs').2⟩)
          ?_ ?_ ?_ ?_
        · intro s _; exact Finset.mem_univ _
        · intro s₁ _ s₂ _ heq
          exact Fin.ext (congrArg (Fin.val : Fin p.natDegree → ℕ) heq)
        · intro t _
          exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩
        · intro s hs'
          have hlt : s.val < p.natDegree := (Finset.mem_filter.mp hs').2
          simp [u, v, hlt]
      · intro s _ hs'
        have hge : ¬ s.val < p.natDegree := by
          simpa [Finset.mem_filter] using hs'
        simp [u, v, hge]
    have hmonic_ulc :
        (∏ s : Fin d, (Polynomial.C (u s) * Polynomial.X +
          Polynomial.C (v s))).HasUltraLogConcaveCoeffsAt d :=
      Polynomial.hasUltraLogConcaveCoeffsAt_prod_linear d u v hu hv
    set q := ∏ s : Fin d, (Polynomial.C (u s) * Polynomial.X + Polynomial.C (v s))
    have hp_eq : p = Polynomial.C p.leadingCoeff * q := by
      rw [hprod_d, ← hprod_list, ← hfac]
    rw [hp_eq, Polynomial.hasUltraLogConcaveCoeffsAt_iff]
    rw [Polynomial.hasUltraLogConcaveCoeffsAt_iff] at hmonic_ulc
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        (Polynomial.C p.leadingCoeff * q).degree
            ≤ (Polynomial.C p.leadingCoeff).degree + q.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (d : WithBot ℕ) := add_le_add Polynomial.degree_C_le hmonic_ulc.1
        _ = (d : WithBot ℕ) := zero_add _
    · intro i
      rw [Polynomial.coeff_C_mul]
      exact mul_nonneg (le_of_lt hlead_pos) (hmonic_ulc.2.1 i)
    · intro i j k hij hjk hi hk
      dsimp only at hi hk ⊢
      rw [Polynomial.coeff_C_mul] at hi hk ⊢
      exact mul_pos hlead_pos
        (hmonic_ulc.2.2.1 hij hjk (pos_of_mul_pos_right hi (le_of_lt hlead_pos))
          (pos_of_mul_pos_right hk (le_of_lt hlead_pos)))
    · intro k hk
      simp only [Polynomial.coeff_C_mul]
      have hq := hmonic_ulc.2.2.2 k hk
      have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg p.leadingCoeff)
      linarith

/-- **Newton's real-rooted ultra-log-concavity theorem**: if `p : ℝ[X]` splits over `ℝ`, has
nonnegative coefficients, and satisfies `p.natDegree ≤ d`, then its coefficient sequence
`k ↦ p.coeff k` is order-`d` ultra-log-concave (`IsUltraLogConcaveSeq d p.coeff`). -/
theorem newton_realRooted_ultraLogConcave {p : ℝ[X]} (hs : p.Splits)
    (hcoeff : ∀ k : ℕ, 0 ≤ p.coeff k) {d : ℕ} (hd : p.natDegree ≤ d) :
    IsUltraLogConcaveSeq d p.coeff := by
  have hulc := hasUltraLogConcaveCoeffsAt_of_splits_nonneg hs hcoeff hd
  rw [Polynomial.hasUltraLogConcaveCoeffsAt_iff] at hulc
  rw [isUltraLogConcaveSeq_iff_fin]
  refine ⟨hcoeff, fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    hulc.2.2.1, hulc.2.2.2⟩

/-- Corollary of Newton's theorem: the coefficient sequence of any nonzero real-rooted polynomial
with nonnegative coefficients is log-concave, has no internal zeros, is unimodal, and has at most
two adjacent modes. -/
theorem newton_realRooted_logConcave_unimodal {p : ℝ[X]} (hp0 : p ≠ 0) (hs : p.Splits)
    (hcoeff : ∀ k : ℕ, 0 ≤ p.coeff k) :
    IsLogConcaveSeq p.coeff ∧ HasNoInternalZerosSeq p.coeff ∧ IsUnimodalSeq p.coeff ∧
      ∀ {m₁ m₂ : ℕ}, (∀ k, p.coeff k ≤ p.coeff m₁) → (∀ k, p.coeff k ≤ p.coeff m₂) →
        m₁ = m₂ ∨ m₁ + 1 = m₂ ∨ m₂ + 1 = m₁ := by
  have hulc := newton_realRooted_ultraLogConcave hs hcoeff (d := p.natDegree) le_rfl
  have ⟨hlc, hnoz⟩ := ultraLogConcave_implies_logConcave_noInternalZeros hulc
  have hpos : ∃ k : ℕ, 0 < p.coeff k :=
    ⟨p.natDegree, lt_of_le_of_ne (hcoeff p.natDegree)
      (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hp0))⟩
  have ⟨huni, hadj⟩ := hulc.isUnimodalSeq_and_modes_adjacent hpos
  exact ⟨hlc, hnoz, huni, hadj⟩

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

/-- Positive and sharpness witnesses for `IsUltraLogConcaveSeq`, `IsLogConcaveSeq`,
`HasNoInternalZerosSeq`, `IsUnimodalSeq`, and mode-count separation between log-concave and
ultra-log-concave sequences. -/
theorem exists_nontrivial_logConcaveInterop_witnesses :
    (IsUltraLogConcaveSeq 3 (fun k ↦ ((3).choose k : ℤ)) ∧
      IsLogConcaveSeq (fun k ↦ ((3).choose k : ℤ)) ∧
      IsModeSeq (fun k ↦ ((3).choose k : ℤ)) 1 ∧
      IsModeSeq (fun k ↦ ((3).choose k : ℤ)) 2) ∧
    (IsLogConcaveSeq (fun k : ℕ ↦ if k ≤ 2 then (1 : ℤ) else 0) ∧
      HasNoInternalZerosSeq (fun k : ℕ ↦ if k ≤ 2 then (1 : ℤ) else 0) ∧
      ¬ IsUltraLogConcaveSeq 2 (fun k : ℕ ↦ if k ≤ 2 then (1 : ℤ) else 0)) ∧
    (IsLogConcaveSeq (fun k : ℕ ↦ if k = 0 ∨ k = 3 then (1 : ℤ) else 0) ∧
      ¬ HasNoInternalZerosSeq (fun k : ℕ ↦ if k = 0 ∨ k = 3 then (1 : ℤ) else 0) ∧
      ¬ IsUnimodalSeq (fun k : ℕ ↦ if k = 0 ∨ k = 3 then (1 : ℤ) else 0)) ∧
    ¬ IsLogConcaveSeq (fun k : ℕ ↦ (k.factorial : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨isUltraLogConcaveSeq_choose 3,
      (ultraLogConcave_implies_logConcave_noInternalZeros (isUltraLogConcaveSeq_choose 3)).1,
      isModeSeq_iff_adjacent.mpr ⟨?_, ?_⟩, isModeSeq_iff_adjacent.mpr ⟨?_, ?_⟩⟩
    · intro i hi
      rcases i with _ | i
      · norm_num [Nat.choose]
      · omega
    · intro j hj
      rcases j with _ | _ | _ | j
      · omega
      · norm_num [Nat.choose]
      · norm_num [Nat.choose]
      · simp [Nat.choose_eq_zero_of_lt (by omega : 3 < j + 4)]
    · intro i hi
      rcases i with _ | _ | i
      · norm_num [Nat.choose]
      · norm_num [Nat.choose]
      · omega
    · intro j hj
      rcases j with _ | _ | _ | j
      · omega
      · omega
      · norm_num [Nat.choose]
      · simp [Nat.choose_eq_zero_of_lt (by omega : 3 < j + 4)]
  · refine ⟨⟨fun k ↦ by dsimp only; split_ifs <;> norm_num, fun k ↦ ?_⟩, ?_, ?_⟩
    · rcases k with _ | _ | k <;> simp
    · intro i j k hij hjk hi hk
      dsimp only at hi hk ⊢
      split_ifs at hi hk ⊢ <;> omega
    · intro h
      have h0 := h.2.2.2 0 (by omega)
      norm_num [Nat.choose] at h0
  · refine ⟨⟨fun k ↦ by dsimp only; split_ifs <;> norm_num, fun k ↦ ?_⟩, ?_, ?_⟩
    · rcases k with _ | _ | _ | _ | k <;> simp
    · intro h
      have h1 := h (i := 0) (j := 1) (k := 3) (by omega) (by omega) (by simp) (by simp)
      simp at h1
    · rintro ⟨m, hm⟩
      rcases le_total m 1 with hm1 | hm1
      · have hle := hm.anti_right hm1 (by omega : 1 ≤ 3)
        simp at hle
      · have hle := hm.mono_left (by omega : 0 ≤ 1) hm1
        simp at hle
  · intro h
    have h0 := h.2 0
    norm_num [Nat.factorial] at h0

/-- Continuous-to-discrete witness via `isLogConcaveSeq_of_tauCetiLogConcave` on the standard
Gaussian profile `x ↦ ENNReal.ofReal (Real.exp (-‖x‖ ^ 2))`. -/
theorem tauCeti_gaussian_seq_witness :
    IsLogConcaveSeq (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2)))) ∧
      HasNoInternalZerosSeq (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2)))) := by
  have h := isLogConcaveSeq_of_tauCetiLogConcave
    (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (G := ℝ) (c := 1) zero_le_one)
  have heq : (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-(1 : ℝ) * ‖(k : ℝ)‖ ^ 2))) =
      (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-((k : ℝ) ^ 2)))) := by
    funext k
    simp
  rwa [heq] at h

end Combinatorics.LogConcaveInterop
