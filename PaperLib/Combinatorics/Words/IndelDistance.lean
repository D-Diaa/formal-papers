module

public import PaperLib.Combinatorics.Words.EditDistance
public import Mathlib.InformationTheory.Hamming

/-!
# Insertion-Deletion Distance, Longest Common Subsequences, and Distance-Two Structure

This module formalizes single-character insertion-deletion (indel) steps, $k$-step indel sequences,
and the insertion-deletion edit distance `List.indelDist` on finite words over an arbitrary
alphabet, proves the exact longest common subsequence identity
$d_{\mathrm{id}}(u, v) + 2\,\mathrm{LCS}(u, v) = |u| + |v|$ together with its operational
characterization, parity and metric properties, `List.WithIndelDist` `MetricSpace` structure, and
Levenshtein/Hamming comparisons, and establishes the structural classification of equal-length and
permutation-equivalent words at indel distance $2$.

## Main declarations

- `List.SingleIndelStep`, `List.HasIndelSeq`, `List.indelDist`, `List.indelDistReal`,
  `List.isLeast_hasIndelSeq`: single-character insertion-deletion operations, $k$-step indel
  sequences, recursive indel distance, real-valued cast, and operational characterization as the
  least length of an indel sequence.
- `List.indelDist_add_two_mul_lcsLength`,
  `List.indelDist_eq_length_add_length_sub_two_mul_lcsLength`,
  `List.indelDist_eq_two_mul_length_sub_lcsLength_of_length_eq`,
  `List.even_indelDist_of_length_eq`, `List.two_le_indelDist_of_length_eq_of_ne`: exact longest
  common subsequence identity, parity congruence, and evenness for equal-length words.
- `List.indelDist_comm`, `List.indelDist_triangle`, `List.indelDist_append_left`,
  `List.indelDist_append_right`, `List.indelDist_append_le`,
  `List.editDist_le_indelDist`, `List.indelDist_le_two_mul_editDist`,
  `List.indelDist_ofFn_le_two_mul_hammingDist`: metric axioms, prefix/suffix invariance,
  concatenation subadditivity, block-shift bounds, and Levenshtein/Hamming comparisons.
- `List.sublist_of_length_eq_succ`, `List.eq_block_shift_of_length_eq_of_indelDist_eq_two`,
  `List.indelDist_eq_two_of_eq_block_shift_of_ne`,
  `List.eq_same_char_shift_of_perm_of_indelDist_eq_two`: codimension-one subsequence factorization
  and complete structural classification of equal-length and permutation-equivalent words at indel
  distance $2$.
- `List.WithIndelDist`, `List.WithIndelDist.instMetricSpace`: finite words over $\alpha$ equipped
  with the insertion-deletion `MetricSpace` structure.
-/

@[expose] public section

section IndelOperations

open scoped List

namespace List

variable {α : Type*}

/-- A single-character insertion-deletion (indel) operation (deletion, insertion, or tail
congruence, with no substitutions) transforming one finite word over $\alpha$ into another. -/
inductive SingleIndelStep : List α → List α → Prop
  /-- Delete the head character $a$ from $a :: u$. -/
  | delete (a : α) (u : List α) : SingleIndelStep (a :: u) u
  /-- Insert a character $a$ at the head of $u$. -/
  | insert (a : α) (u : List α) : SingleIndelStep u (a :: u)
  /-- Perform a single indel step inside the tail of $a :: u$. -/
  | cons (a : α) {u v : List α} (h : SingleIndelStep u v) : SingleIndelStep (a :: u) (a :: v)

/-- Every single-character indel step is reversible: deleting reverses inserting and vice versa. -/
theorem SingleIndelStep.symm {u v : List α} (h : SingleIndelStep u v) : SingleIndelStep v u := by
  induction h with
  | delete a u => exact .insert a u
  | insert a u => exact .delete a u
  | cons a _ ih => exact .cons a ih

/-- Symmetry equivalence for `List.SingleIndelStep`. -/
theorem SingleIndelStep.symm_iff {u v : List α} :
    SingleIndelStep u v ↔ SingleIndelStep v u :=
  ⟨SingleIndelStep.symm, SingleIndelStep.symm⟩

/-- Every single-character indel step is in particular a single-character Levenshtein edit step. -/
theorem SingleIndelStep.toSingleEditStep {u v : List α} (h : SingleIndelStep u v) :
    SingleEditStep u v := by
  induction h with
  | delete a u => exact .delete a u
  | insert a u => exact .insert a u
  | cons a _ ih => exact .cons a ih

/-- Every single-character indel step changes word length by exactly $\pm 1$. -/
theorem SingleIndelStep.length_eq {u v : List α} (h : SingleIndelStep u v) :
    u.length = v.length + 1 ∨ v.length = u.length + 1 := by
  induction h with
  | delete a u => left; rfl
  | insert a u => right; rfl
  | cons a _ ih =>
    simp only [List.length_cons]
    omega

/-- Every single-character indel step from $u$ to $v$ increases word length by at most $1$. -/
theorem SingleIndelStep.length_le_succ {u v : List α} (h : SingleIndelStep u v) :
    v.length ≤ u.length + 1 := by
  rcases h.length_eq with hlen | hlen <;> omega

/-- Words related by a single-character indel step have distinct lengths. -/
theorem SingleIndelStep.length_ne {u v : List α} (h : SingleIndelStep u v) :
    u.length ≠ v.length := by
  rcases h.length_eq with hlen | hlen <;> omega

/-- No word admits a single-character indel step to itself, and more generally $u \ne v$ whenever
`SingleIndelStep u v`. -/
theorem SingleIndelStep.ne {u v : List α} (h : SingleIndelStep u v) : u ≠ v :=
  fun huv ↦ h.length_ne (congrArg List.length huv)

/-- No two words of equal length are related by a single-character indel step. -/
theorem not_singleIndelStep_of_length_eq {u v : List α} (h : u.length = v.length) :
    ¬ SingleIndelStep u v :=
  fun hstep ↦ hstep.length_ne h

/-- Prepending any prefix word $w$ on the left preserves a single-character indel step. -/
theorem SingleIndelStep.append_left (w : List α) {u v : List α} (h : SingleIndelStep u v) :
    SingleIndelStep (w ++ u) (w ++ v) := by
  induction w with
  | nil => exact h
  | cons a w ih => exact .cons a ih

/-- Appending any suffix word $w$ on the right preserves a single-character indel step. -/
theorem SingleIndelStep.append_right {u v : List α} (h : SingleIndelStep u v) (w : List α) :
    SingleIndelStep (u ++ w) (v ++ w) := by
  induction h with
  | delete a u => exact .delete a (u ++ w)
  | insert a u => exact .insert a (u ++ w)
  | cons a _ ih => exact .cons a ih

/-- Predicate asserting that word $u$ can be transformed into word $v$ by a sequence of $k$
single-character deletions and insertions (`List.SingleIndelStep`). -/
inductive HasIndelSeq : List α → List α → ℕ → Prop
  /-- Zero indel steps transform any word $u$ into itself. -/
  | refl (u : List α) : HasIndelSeq u u 0
  /-- One indel step from $u$ to $v$ followed by $k$ steps from $v$ to $w$ gives $k + 1$ steps. -/
  | step {u v w : List α} {k : ℕ} (hstep : SingleIndelStep u v) (hrest : HasIndelSeq v w k) :
      HasIndelSeq u w (k + 1)

/-- Zero single-character indel steps transform $u$ into $v$ if and only if $u = v$. -/
@[simp, grind =] lemma hasIndelSeq_zero_iff {u v : List α} : HasIndelSeq u v 0 ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ HasIndelSeq.refl u⟩

/-- Word $u$ transforms into $w$ in $k + 1$ indel steps if and only if there is an intermediate
word $v$ reached from $u$ in one indel step that transforms into $w$ in $k$ indel steps. -/
@[grind =] lemma hasIndelSeq_succ_iff {u w : List α} {k : ℕ} :
    HasIndelSeq u w (k + 1) ↔ ∃ v : List α, SingleIndelStep u v ∧ HasIndelSeq v w k :=
  ⟨fun h ↦ by cases h with | step hs hr => exact ⟨_, hs, hr⟩,
    fun ⟨_, hs, hr⟩ ↦ HasIndelSeq.step hs hr⟩

/-- Prepending a common head symbol $a$ to both words preserves any $k$-step indel sequence. -/
theorem HasIndelSeq.cons (a : α) {u v : List α} {k : ℕ} (h : HasIndelSeq u v k) :
    HasIndelSeq (a :: u) (a :: v) k := by
  induction h with
  | refl u => exact .refl (a :: u)
  | step hstep _ ih => exact .step (.cons a hstep) ih

/-- Appending a single-character indel step from $v$ to $w$ at the end of a $k$-step indel sequence
from $u$ to $v$ yields a $(k + 1)$-step indel sequence from $u$ to $w$. -/
theorem HasIndelSeq.snoc {u v w : List α} {k : ℕ} (h : HasIndelSeq u v k)
    (hstep : SingleIndelStep v w) : HasIndelSeq u w (k + 1) := by
  induction h with
  | refl _ => exact .step hstep (.refl w)
  | step hfirst _ ih => exact .step hfirst (ih hstep)

/-- Reversing every step of a $k$-step indel sequence from $u$ to $v$ gives a $k$-step indel
sequence from $v$ to $u$. -/
theorem HasIndelSeq.symm {u v : List α} {k : ℕ} (h : HasIndelSeq u v k) : HasIndelSeq v u k := by
  induction h with
  | refl u => exact .refl u
  | step hstep _ ih => exact ih.snoc hstep.symm

/-- Concatenating a $k$-step indel sequence from $u$ to $v$ with an $l$-step indel sequence from
$v$ to $w$ produces a $(k + l)$-step indel sequence from $u$ to $w$. -/
theorem HasIndelSeq.trans {u v w : List α} {k l : ℕ} (h₁ : HasIndelSeq u v k)
    (h₂ : HasIndelSeq v w l) : HasIndelSeq u w (k + l) := by
  induction h₁ with
  | refl _ => simpa only [Nat.zero_add] using h₂
  | @step _ _ _ k' hstep _ ih =>
    rw [Nat.add_right_comm k' 1 l]
    exact .step hstep (ih h₂)

/-- Prepending a common prefix $w$ preserves any $k$-step indel sequence. -/
theorem HasIndelSeq.append_left (w : List α) {u v : List α} {k : ℕ} (h : HasIndelSeq u v k) :
    HasIndelSeq (w ++ u) (w ++ v) k := by
  induction h with
  | refl u => exact .refl (w ++ u)
  | step hstep _ ih => exact .step (hstep.append_left w) ih

/-- Appending a common suffix $w$ preserves any $k$-step indel sequence. -/
theorem HasIndelSeq.append_right {u v : List α} {k : ℕ} (h : HasIndelSeq u v k) (w : List α) :
    HasIndelSeq (u ++ w) (v ++ w) k := by
  induction h with
  | refl u => exact .refl (u ++ w)
  | step hstep _ ih => exact .step (hstep.append_right w) ih

/-- Every $k$-step indel sequence is in particular a $k$-step Levenshtein edit sequence. -/
theorem HasIndelSeq.toHasEditSeq {u v : List α} {k : ℕ} (h : HasIndelSeq u v k) :
    HasEditSeq u v k := by
  induction h with
  | refl u => exact .refl u
  | step hstep _ ih => exact .step hstep.toSingleEditStep ih

/-- Any $k$-step indel sequence from $u$ to $v$ increases word length by at most $k$. -/
theorem HasIndelSeq.length_le_add {u v : List α} {k : ℕ} (h : HasIndelSeq u v k) :
    v.length ≤ u.length + k :=
  h.toHasEditSeq.length_le_add

/-- If $w$ is a subsequence (`List.Sublist`) of $u$ and $|u| = |w| + 1$, then $u$ is obtained from
$w$ by inserting a single character $a$ between a prefix $p$ and suffix $s$ of $w$. -/
theorem sublist_of_length_eq_succ {w u : List α} (hw : w <+ u) (hlen : u.length = w.length + 1) :
    ∃ (p s : List α) (a : α), w = p ++ s ∧ u = p ++ [a] ++ s := by
  induction hw with
  | slnil => simp at hlen
  | @cons w' u' a h _ =>
    simp only [List.length_cons] at hlen
    have hwu : w' = u' := h.eq_of_length (by omega)
    subst hwu
    exact ⟨[], w', a, rfl, rfl⟩
  | @cons_cons w' u' c _ ih =>
    simp only [List.length_cons] at hlen
    obtain ⟨p, s, a, rfl, rfl⟩ := ih (by omega)
    exact ⟨c :: p, s, a, rfl, rfl⟩

private lemma eq_of_count_block_shift {u v : List α} (hperm : u.Perm v) {p m s : List α}
    {a b : α} (hu : u = p ++ [a] ++ m ++ s) (hv : v = p ++ m ++ [b] ++ s) : a = b := by
  classical
  by_contra hne
  have hc := hperm.count_eq a
  rw [hu, hv] at hc
  simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
    beq_iff_eq, Ne.symm hne] at hc
  omega

end List

end IndelOperations

section IndelDistance

open scoped List

namespace List

variable {α : Type*} [DecidableEq α]

/-- The insertion-deletion (indel) edit distance $d_{\mathrm{id}}(u, v) \in \mathbb{N}$ between two
finite words $u, v \in \alpha^*$, defined recursively as the minimum number of single-character
deletions and insertions transforming $u$ into $v$. -/
def indelDist : List α → List α → ℕ
  | [], v => v.length
  | a :: u, [] => (a :: u).length
  | a :: u, b :: v =>
    if a = b then indelDist u v
    else min (indelDist u (b :: v) + 1) (indelDist (a :: u) v + 1)

/-- The indel distance from the empty word $[]$ to $v$ is $|v|$. -/
@[simp, grind =] lemma indelDist_nil_left (v : List α) : indelDist [] v = v.length := by
  unfold indelDist; rfl

/-- The indel distance from $u$ to the empty word $[]$ is $|u|$. -/
@[simp, grind =] lemma indelDist_nil_right (u : List α) : indelDist u [] = u.length := by
  cases u <;> (unfold indelDist; rfl)

/-- Recursive unfolding of `List.indelDist` on two non-empty words $a :: u$ and $b :: v$. -/
@[simp, grind =] lemma indelDist_cons_cons (a b : α) (u v : List α) :
    indelDist (a :: u) (b :: v) =
      if a = b then indelDist u v
      else min (indelDist u (b :: v) + 1) (indelDist (a :: u) v + 1) := by
  conv_lhs => unfold indelDist

/-- Prepending a common head character $a$ to both words leaves `List.indelDist` unchanged. -/
@[grind =] lemma indelDist_cons_same (a : α) (u v : List α) :
    indelDist (a :: u) (a :: v) = indelDist u v := by
  simp [indelDist_cons_cons]

/-- Recursive step of `List.indelDist` when the head characters $a$ and $b$ are distinct. -/
@[grind =] lemma indelDist_cons_cons_of_ne {a b : α} (hab : a ≠ b) (u v : List α) :
    indelDist (a :: u) (b :: v) =
      min (indelDist u (b :: v) + 1) (indelDist (a :: u) v + 1) := by
  simp [indelDist_cons_cons, hab]

/-- Exact additive identity coupling insertion-deletion distance and longest common subsequence
length: $d_{\mathrm{id}}(u, v) + 2\,\mathrm{LCS}(u, v) = |u| + |v|$. -/
theorem indelDist_add_two_mul_lcsLength (u v : List α) :
    indelDist u v + 2 * lcsLength u v = u.length + v.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih_u =>
    induction v with
    | nil => simp
    | cons b v ih_v =>
      have h1 := ih_u (b :: v)
      have h2 := ih_u v
      simp only [List.length_cons] at h1 ih_v ⊢
      rw [indelDist_cons_cons, lcsLength_cons_cons]
      split_ifs with hab <;> omega

/-- Exact formula for insertion-deletion distance in terms of word lengths and longest common
subsequence length: $d_{\mathrm{id}}(u, v) = |u| + |v| - 2\,\mathrm{LCS}(u, v)$. -/
theorem indelDist_eq_length_add_length_sub_two_mul_lcsLength (u v : List α) :
    indelDist u v = u.length + v.length - 2 * lcsLength u v := by
  have h := indelDist_add_two_mul_lcsLength u v
  omega

/-- Parity congruence of insertion-deletion distance: $d_{\mathrm{id}}(u, v)$ has the same parity
modulo $2$ as $|u| + |v|$. -/
theorem indelDist_mod_two (u v : List α) :
    indelDist u v % 2 = (u.length + v.length) % 2 := by
  have h := indelDist_add_two_mul_lcsLength u v
  omega

/-- For equal-length words $|u| = |v|$, the insertion-deletion distance satisfies
$d_{\mathrm{id}}(u, v) = 2\bigl(|u| - \mathrm{LCS}(u, v)\bigr)$. -/
theorem indelDist_eq_two_mul_length_sub_lcsLength_of_length_eq {u v : List α}
    (h : u.length = v.length) :
    indelDist u v = 2 * (u.length - lcsLength u v) := by
  have hid := indelDist_add_two_mul_lcsLength u v
  have hle := lcsLength_le_length_left u v
  omega

/-- For equal-length words $|u| = |v|$, the insertion-deletion distance $d_{\mathrm{id}}(u, v)$ is
always even. -/
theorem even_indelDist_of_length_eq {u v : List α} (h : u.length = v.length) :
    Even (indelDist u v) := by
  rw [indelDist_eq_two_mul_length_sub_lcsLength_of_length_eq h]
  exact even_two_mul _

/-- The insertion-deletion distance from any word to itself is $0$. -/
@[simp, grind =] lemma indelDist_self (u : List α) : indelDist u u = 0 := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

/-- The insertion-deletion distance between $u$ and $v$ is $0$ if and only if $u = v$. -/
@[simp, grind =] lemma indelDist_eq_zero {u v : List α} : indelDist u v = 0 ↔ u = v := by
  refine ⟨?_, fun h ↦ h ▸ indelDist_self u⟩
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [indelDist_cons_cons]
      split_ifs with hab
      · subst hab
        intro huv
        rw [ih huv]
      · omega

/-- The insertion-deletion distance between $u$ and $v$ is strictly positive if and only if
$u \ne v$. -/
lemma indelDist_pos {u v : List α} : 0 < indelDist u v ↔ u ≠ v :=
  Nat.pos_iff_ne_zero.trans (not_congr indelDist_eq_zero)

/-- Any two distinct words have insertion-deletion distance at least $1$. -/
lemma one_le_indelDist_of_ne {u v : List α} (h : u ≠ v) : 1 ≤ indelDist u v :=
  indelDist_pos.mpr h

/-- Any two distinct words of equal length have insertion-deletion distance at least $2$. -/
theorem two_le_indelDist_of_length_eq_of_ne {u v : List α} (hlen : u.length = v.length)
    (hne : u ≠ v) : 2 ≤ indelDist u v := by
  rcases even_indelDist_of_length_eq hlen with ⟨k, hk⟩
  have hpos := indelDist_pos.mpr hne
  omega

/-- Insertion-deletion distance is symmetric: $d_{\mathrm{id}}(u, v) = d_{\mathrm{id}}(v, u)$. -/
theorem indelDist_comm (u v : List α) : indelDist u v = indelDist v u := by
  have h1 := indelDist_add_two_mul_lcsLength u v
  have h2 := indelDist_add_two_mul_lcsLength v u
  have hc := lcsLength_comm u v
  omega

/-- Insertion-deletion distance is bounded above by the sum of word lengths $|u| + |v|$. -/
theorem indelDist_le_length_add_length (u v : List α) :
    indelDist u v ≤ u.length + v.length := by
  have h := indelDist_add_two_mul_lcsLength u v
  omega

/-- For any words $u, v \in \alpha^*$, there exists an indel sequence of length
$d_{\mathrm{id}}(u, v)$ transforming $u$ into $v$. -/
theorem hasIndelSeq_indelDist (u v : List α) : HasIndelSeq u v (indelDist u v) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp
    | cons b v ih_v => simpa using HasIndelSeq.step (.insert b []) (ih_v.cons b)
  | cons a u ih_u =>
    induction v with
    | nil => simpa using HasIndelSeq.step (.delete a u) (ih_u [])
    | cons b v ih_v =>
      rw [indelDist_cons_cons]
      split_ifs with hab
      · subst hab
        exact (ih_u v).cons a
      · rcases min_cases (indelDist u (b :: v) + 1) (indelDist (a :: u) v + 1) with
          ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]
          exact .step (.delete a u) (ih_u (b :: v))
        · rw [hm]
          exact ih_v.snoc (.insert b v)

private lemma lcsLength_cons_le_succ_left (a : α) (u w : List α) :
    lcsLength (a :: u) w ≤ lcsLength u w + 1 := by
  have hzu : lcs (a :: u) w <+ a :: u := lcs_sublist_left (a :: u) w
  have hzw : lcs (a :: u) w <+ w := lcs_sublist_right (a :: u) w
  have hzlen : (lcs (a :: u) w).length = lcsLength (a :: u) w := length_lcs (a :: u) w
  rcases List.sublist_cons_iff.mp hzu with hzu' | ⟨r, hr_eq, hru⟩
  · have hle := length_le_lcsLength_of_sublist hzu' hzw
    omega
  · rw [hr_eq] at hzw hzlen
    have hrw : r <+ w := (List.sublist_cons_self a r).trans hzw
    have hle := length_le_lcsLength_of_sublist hru hrw
    simp only [List.length_cons] at hzlen
    omega

private lemma SingleIndelStep.indelDist_le_succ_left {u v : List α} (h : SingleIndelStep u v)
    (w : List α) : indelDist u w ≤ indelDist v w + 1 := by
  induction h generalizing w with
  | delete a u =>
    have hsub : lcs u w <+ a :: u := (lcs_sublist_left u w).cons a
    have hle : lcsLength u w ≤ lcsLength (a :: u) w := by
      rw [← length_lcs u w]
      exact length_le_lcsLength_of_sublist hsub (lcs_sublist_right u w)
    have h1 := indelDist_add_two_mul_lcsLength (a :: u) w
    have h2 := indelDist_add_two_mul_lcsLength u w
    simp only [List.length_cons] at h1
    omega
  | insert a u =>
    have hle := lcsLength_cons_le_succ_left a u w
    have h1 := indelDist_add_two_mul_lcsLength u w
    have h2 := indelDist_add_two_mul_lcsLength (a :: u) w
    simp only [List.length_cons] at h2
    omega
  | cons a hstep ih =>
    induction w with
    | nil =>
      simp only [indelDist_nil_right, List.length_cons]
      have hlen := hstep.symm.length_le_succ
      omega
    | cons b w' ih_w =>
      rw [indelDist_cons_cons, indelDist_cons_cons]
      split_ifs with hab
      · exact ih w'
      · have h1 := ih (b :: w')
        omega

/-- Every $k$-step indel sequence from $u$ to $v$ has length at least $d_{\mathrm{id}}(u, v)$. -/
theorem indelDist_le_of_hasIndelSeq {u v : List α} {k : ℕ} (h : HasIndelSeq u v k) :
    indelDist u v ≤ k := by
  induction h with
  | refl _ => simp
  | @step _ _ w' _ hstep _ ih =>
    have h1 := hstep.indelDist_le_succ_left w'
    omega

/-- Operational characterization of `List.indelDist`: for all words $u$ and $v$, `indelDist u v` is
the least length of an indel sequence (`List.HasIndelSeq`) transforming $u$ into $v$. -/
theorem isLeast_hasIndelSeq (u v : List α) :
    IsLeast {k : ℕ | HasIndelSeq u v k} (indelDist u v) :=
  ⟨hasIndelSeq_indelDist u v, fun _ hk ↦ indelDist_le_of_hasIndelSeq hk⟩

/-- Insertion-deletion distance satisfies the triangle inequality:
$d_{\mathrm{id}}(u, w) \le d_{\mathrm{id}}(u, v) + d_{\mathrm{id}}(v, w)$. -/
theorem indelDist_triangle (u v w : List α) :
    indelDist u w ≤ indelDist u v + indelDist v w :=
  indelDist_le_of_hasIndelSeq ((hasIndelSeq_indelDist u v).trans (hasIndelSeq_indelDist v w))

private lemma lcsLength_reverse_le (u v : List α) :
    lcsLength u.reverse v.reverse ≤ lcsLength u v := by
  have h1 : (lcs u.reverse v.reverse).reverse <+ u := by
    simpa using (lcs_sublist_left u.reverse v.reverse).reverse
  have h2 : (lcs u.reverse v.reverse).reverse <+ v := by
    simpa using (lcs_sublist_right u.reverse v.reverse).reverse
  have hle := length_le_lcsLength_of_sublist h1 h2
  simpa only [List.length_reverse, length_lcs] using hle

/-- Reversing both words preserves insertion-deletion distance:
$d_{\mathrm{id}}(u^{\mathrm{rev}}, v^{\mathrm{rev}}) = d_{\mathrm{id}}(u, v)$. -/
theorem indelDist_reverse (u v : List α) :
    indelDist u.reverse v.reverse = indelDist u v := by
  have hlcs : lcsLength u.reverse v.reverse = lcsLength u v :=
    le_antisymm (lcsLength_reverse_le u v) (by
      simpa using lcsLength_reverse_le u.reverse v.reverse)
  have h1 := indelDist_add_two_mul_lcsLength u.reverse v.reverse
  have h2 := indelDist_add_two_mul_lcsLength u v
  simp only [List.length_reverse] at h1
  omega

/-- Prepending a common prefix $w$ leaves insertion-deletion distance invariant:
$d_{\mathrm{id}}(w ++ u, w ++ v) = d_{\mathrm{id}}(u, v)$. -/
@[simp, grind =] theorem indelDist_append_left (w u v : List α) :
    indelDist (w ++ u) (w ++ v) = indelDist u v := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

/-- Appending a common suffix $w$ leaves insertion-deletion distance invariant:
$d_{\mathrm{id}}(u ++ w, v ++ w) = d_{\mathrm{id}}(u, v)$. -/
@[simp, grind =] theorem indelDist_append_right (u v w : List α) :
    indelDist (u ++ w) (v ++ w) = indelDist u v := by
  rw [← indelDist_reverse (u ++ w) (v ++ w), List.reverse_append, List.reverse_append,
    indelDist_append_left, indelDist_reverse]

/-- Prepending a common prefix $p$ and appending a common suffix $s$ leaves insertion-deletion
distance invariant: $d_{\mathrm{id}}(p ++ u ++ s, p ++ v ++ s) = d_{\mathrm{id}}(u, v)$. -/
theorem indelDist_append_left_append_right (p u v s : List α) :
    indelDist (p ++ u ++ s) (p ++ v ++ s) = indelDist u v := by
  rw [indelDist_append_right, indelDist_append_left]

/-- Subadditivity of insertion-deletion distance under word concatenation:
$d_{\mathrm{id}}(u_1 ++ u_2, v_1 ++ v_2) \le d_{\mathrm{id}}(u_1, v_1) +
d_{\mathrm{id}}(u_2, v_2)$. -/
theorem indelDist_append_le (u₁ u₂ v₁ v₂ : List α) :
    indelDist (u₁ ++ u₂) (v₁ ++ v₂) ≤ indelDist u₁ v₁ + indelDist u₂ v₂ :=
  indelDist_le_of_hasIndelSeq <|
    ((hasIndelSeq_indelDist u₁ v₁).append_right u₂).trans
      ((hasIndelSeq_indelDist u₂ v₂).append_left v₁)

/-- Deleting $a$ at the front of $m$ and inserting $b$ at the back of $m$ has indel distance at
most $2$: $d_{\mathrm{id}}([a] ++ m, m ++ [b]) \le 2$. -/
theorem indelDist_singleton_append_le_two (a b : α) (m : List α) :
    indelDist ([a] ++ m) (m ++ [b]) ≤ 2 := by
  have hm1 : m <+ [a] ++ m := List.sublist_cons_self a m
  have hm2 : m <+ m ++ [b] := List.sublist_append_left m [b]
  have hle := length_le_lcsLength_of_sublist hm1 hm2
  have hid := indelDist_add_two_mul_lcsLength ([a] ++ m) (m ++ [b])
  simp only [List.length_append, List.length_cons, List.length_nil] at hid
  omega

/-- Deleting $a$ at the back of $m$ and inserting $b$ at the front of $m$ has indel distance at
most $2$: $d_{\mathrm{id}}(m ++ [a], [b] ++ m) \le 2$. -/
theorem indelDist_append_singleton_le_two (a b : α) (m : List α) :
    indelDist (m ++ [a]) ([b] ++ m) ≤ 2 := by
  rw [indelDist_comm]
  exact indelDist_singleton_append_le_two b a m

/-- Shifting a two-character block across an intermediate factor $e$ after a common prefix $p$ has
indel distance at most $4$:
$d_{\mathrm{id}}(p ++ [a_1, a_2] ++ e, p ++ e ++ [b_1, b_2]) \le 4$. -/
theorem indelDist_two_shift_le_four (p e : List α) (a₁ a₂ b₁ b₂ : α) :
    indelDist (p ++ [a₁, a₂] ++ e) (p ++ e ++ [b₁, b₂]) ≤ 4 := by
  rw [List.append_assoc p [a₁, a₂] e, List.append_assoc p e [b₁, b₂], indelDist_append_left]
  have he1 : e <+ [a₁, a₂] ++ e :=
    (List.sublist_cons_self a₂ e).trans (List.sublist_cons_self a₁ (a₂ :: e))
  have he2 : e <+ e ++ [b₁, b₂] := List.sublist_append_left e [b₁, b₂]
  have hle := length_le_lcsLength_of_sublist he1 he2
  have hid := indelDist_add_two_mul_lcsLength ([a₁, a₂] ++ e) (e ++ [b₁, b₂])
  simp only [List.length_append, List.length_cons, List.length_nil] at hid
  omega

/-- Levenshtein edit distance is bounded above by insertion-deletion distance:
$\mathrm{ED}(u, v) \le d_{\mathrm{id}}(u, v)$. -/
theorem editDist_le_indelDist (u v : List α) : editDist u v ≤ indelDist u v :=
  (hasIndelSeq_indelDist u v).toHasEditSeq.editDist_le

private lemma SingleEditStep.indelDist_le_two {u v : List α} (h : SingleEditStep u v) :
    indelDist u v ≤ 2 := by
  induction h with
  | delete a u =>
    have h1 := indelDist_le_of_hasIndelSeq (.step (.delete a u) (.refl u))
    omega
  | insert a u =>
    have h1 := indelDist_le_of_hasIndelSeq (.step (.insert a u) (.refl (a :: u)))
    omega
  | substitute a b u =>
    exact indelDist_le_of_hasIndelSeq (.step (.delete a u) (.step (.insert b u) (.refl (b :: u))))
  | cons a _ ih =>
    simpa using ih

private lemma HasEditSeq.indelDist_le_two_mul {u v : List α} {k : ℕ} (h : HasEditSeq u v k) :
    indelDist u v ≤ 2 * k := by
  induction h with
  | refl _ => simp
  | @step u v w k hstep _ ih =>
    have htri := indelDist_triangle u v w
    have htwo := hstep.indelDist_le_two
    omega

/-- Insertion-deletion distance is at most twice the Levenshtein edit distance:
$d_{\mathrm{id}}(u, v) \le 2\,\mathrm{ED}(u, v)$. -/
theorem indelDist_le_two_mul_editDist (u v : List α) :
    indelDist u v ≤ 2 * editDist u v :=
  (hasEditSeq_editDist u v).indelDist_le_two_mul

private lemma hammingDist_fin_succ {n : ℕ} (x y : Fin (n + 1) → α) :
    hammingDist x y =
      (if x 0 = y 0 then 0 else 1) +
        hammingDist (fun i : Fin n ↦ x i.succ) (fun i ↦ y i.succ) := by
  unfold hammingDist
  rw [Fin.univ_succ, Finset.filter_cons]
  by_cases h0 : x 0 = y 0
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [Finset.filter_map, Finset.card_map]
    rfl
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, Finset.card_cons]
    rw [Finset.filter_map, Finset.card_map]
    exact Nat.add_comm _ 1

/-- For length-$n$ words given by tuples $x, y : \mathrm{Fin}\,n \to \alpha$, the Levenshtein edit
distance is at most the Hamming distance $d_{\mathrm{H}}(x, y)$. -/
theorem editDist_ofFn_le_hammingDist {n : ℕ} (x y : Fin n → α) :
    editDist (List.ofFn x) (List.ofFn y) ≤ hammingDist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, hammingDist_fin_succ]
    have hcons := editDist_cons_cons_le (x 0) (y 0)
      (List.ofFn fun i : Fin n ↦ x i.succ) (List.ofFn fun i : Fin n ↦ y i.succ)
    have htail := ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    omega

/-- For length-$n$ words given by tuples $x, y : \mathrm{Fin}\,n \to \alpha$, the
insertion-deletion distance is at most twice the Hamming distance:
$d_{\mathrm{id}}(\mathrm{ofFn}\,x, \mathrm{ofFn}\,y) \le 2\,d_{\mathrm{H}}(x, y)$. -/
theorem indelDist_ofFn_le_two_mul_hammingDist {n : ℕ} (x y : Fin n → α) :
    indelDist (List.ofFn x) (List.ofFn y) ≤ 2 * hammingDist x y :=
  (indelDist_le_two_mul_editDist _ _).trans
    (Nat.mul_le_mul_left 2 (editDist_ofFn_le_hammingDist x y))

/-- If $u$ and $v$ have equal length and indel distance $2$, then their longest common subsequence
has length $|u| - 1$. -/
theorem lcsLength_eq_sub_one_of_length_eq_of_indelDist_eq_two {u v : List α}
    (hlen : u.length = v.length) (hd : indelDist u v = 2) :
    lcsLength u v = u.length - 1 := by
  have hid := indelDist_add_two_mul_lcsLength u v
  omega

/-- Structural classification of equal-length words at indel distance $2$ over an arbitrary
alphabet: if $|u| = |v|$ and $d_{\mathrm{id}}(u, v) = 2$, then there exist words
$p, m, s \in \alpha^*$ and symbols $a, b \in \alpha$ such that either
$(u = p ++ [a] ++ m ++ s \land v = p ++ m ++ [b] ++ s)$ or
$(u = p ++ m ++ [a] ++ s \land v = p ++ [b] ++ m ++ s)$. -/
theorem eq_block_shift_of_length_eq_of_indelDist_eq_two {u v : List α}
    (hlen : u.length = v.length) (hd : indelDist u v = 2) :
    ∃ (p m s : List α) (a b : α),
      (u = p ++ [a] ++ m ++ s ∧ v = p ++ m ++ [b] ++ s) ∨
        (u = p ++ m ++ [a] ++ s ∧ v = p ++ [b] ++ m ++ s) := by
  set w := lcs u v
  have hwu : w <+ u := lcs_sublist_left u v
  have hwv : w <+ v := lcs_sublist_right u v
  have hwlen : w.length = lcsLength u v := length_lcs u v
  have hid := indelDist_add_two_mul_lcsLength u v
  have hu_len : u.length = w.length + 1 := by omega
  have hv_len : v.length = w.length + 1 := by omega
  obtain ⟨p₁, s₁, a, hw₁, hu⟩ := sublist_of_length_eq_succ hwu hu_len
  obtain ⟨p₂, s₂, b, hw₂, hv⟩ := sublist_of_length_eq_succ hwv hv_len
  have hps : p₁ ++ s₁ = p₂ ++ s₂ := hw₁.symm.trans hw₂
  rcases List.append_eq_append_iff.mp hps with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · refine ⟨p₁, m, s₂, a, b, Or.inl ⟨?_, hv⟩⟩
    simpa only [List.append_assoc] using hu
  · refine ⟨p₂, m, s₁, a, b, Or.inr ⟨hu, ?_⟩⟩
    simpa only [List.append_assoc] using hv

/-- Converse block-shift exactness: any two distinct words admitting a single-character block-shift
factorization have insertion-deletion distance exactly $2$. -/
theorem indelDist_eq_two_of_eq_block_shift_of_ne {u v p m s : List α} {a b : α}
    (huv : (u = p ++ [a] ++ m ++ s ∧ v = p ++ m ++ [b] ++ s) ∨
      (u = p ++ m ++ [a] ++ s ∧ v = p ++ [b] ++ m ++ s))
    (hne : u ≠ v) : indelDist u v = 2 := by
  have hlen : u.length = v.length := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Nat.add_assoc]
  have hlow : 2 ≤ indelDist u v := two_le_indelDist_of_length_eq_of_ne hlen hne
  have hupp : indelDist u v ≤ 2 := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [indelDist_append_right, List.append_assoc p [a] m, List.append_assoc p m [b],
        indelDist_append_left]
      exact indelDist_singleton_append_le_two a b m
    · rw [indelDist_append_right, List.append_assoc p m [a], List.append_assoc p [b] m,
        indelDist_append_left]
      exact indelDist_append_singleton_le_two a b m
  omega

/-- Structural classification of multiset-equivalent (`List.Perm`) words at indel distance $2$
(such as binary words of equal length and equal Hamming weight): if $u$ is a permutation of $v$
and $d_{\mathrm{id}}(u, v) = 2$, then $u$ and $v$ differ by shifting a single character $a$ across
a nonempty intermediate factor $m \ne []$. -/
theorem eq_same_char_shift_of_perm_of_indelDist_eq_two {u v : List α}
    (hperm : u.Perm v) (hd : indelDist u v = 2) :
    ∃ (p m s : List α) (a : α),
      m ≠ [] ∧
        ((u = p ++ [a] ++ m ++ s ∧ v = p ++ m ++ [a] ++ s) ∨
          (u = p ++ m ++ [a] ++ s ∧ v = p ++ [a] ++ m ++ s)) := by
  obtain ⟨p, m, s, a, b, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ :=
    eq_block_shift_of_length_eq_of_indelDist_eq_two hperm.length_eq hd
  · have hab : a = b := eq_of_count_block_shift hperm hu hv
    rw [← hab] at hv
    have hm : m ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hu hv
      rw [hu, hv, indelDist_self] at hd
      omega
    exact ⟨p, m, s, a, hm, Or.inl ⟨hu, hv⟩⟩
  · have hab : b = a := eq_of_count_block_shift hperm.symm hv hu
    rw [hab] at hv
    have hm : m ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hu hv
      rw [hu, hv, indelDist_self] at hd
      omega
    exact ⟨p, m, s, a, hm, Or.inr ⟨hu, hv⟩⟩

/-- The real-valued insertion-deletion distance
$d_{\mathrm{id},\mathbb{R}}(u, v) \in \mathbb{R}$. -/
def indelDistReal (u v : List α) : ℝ := (indelDist u v : ℝ)

/-- Definitional unfolding of `List.indelDistReal` as the real cast of `List.indelDist`. -/
@[grind =] lemma indelDistReal_def (u v : List α) : indelDistReal u v = (indelDist u v : ℝ) := rfl

/-- The real-valued insertion-deletion distance is nonnegative. -/
lemma indelDistReal_nonneg (u v : List α) : 0 ≤ indelDistReal u v :=
  Nat.cast_nonneg (indelDist u v)

/-- The real-valued insertion-deletion distance from a word to itself is $0$. -/
@[simp, grind =] lemma indelDistReal_self (u : List α) : indelDistReal u u = 0 := by
  rw [indelDistReal_def, indelDist_self, Nat.cast_zero]

/-- The real-valued insertion-deletion distance vanishes if and only if the two words are equal. -/
@[simp, grind =] lemma indelDistReal_eq_zero {u v : List α} : indelDistReal u v = 0 ↔ u = v :=
  Nat.cast_eq_zero.trans indelDist_eq_zero

/-- The real-valued insertion-deletion distance is strictly positive if and only if the two words
are distinct. -/
lemma indelDistReal_pos {u v : List α} : 0 < indelDistReal u v ↔ u ≠ v :=
  Nat.cast_pos.trans indelDist_pos

/-- Any two distinct words have real-valued insertion-deletion distance at least $1$. -/
lemma one_le_indelDistReal_of_ne {u v : List α} (h : u ≠ v) : 1 ≤ indelDistReal u v :=
  Nat.one_le_cast.mpr (one_le_indelDist_of_ne h)

/-- Any two distinct words of equal length have real-valued insertion-deletion distance at least
$2$. -/
lemma two_le_indelDistReal_of_length_eq_of_ne {u v : List α} (hlen : u.length = v.length)
    (hne : u ≠ v) : 2 ≤ indelDistReal u v := by
  rw [indelDistReal_def]
  exact_mod_cast two_le_indelDist_of_length_eq_of_ne hlen hne

/-- The real-valued insertion-deletion distance is symmetric. -/
lemma indelDistReal_comm (u v : List α) : indelDistReal u v = indelDistReal v u :=
  congrArg Nat.cast (indelDist_comm u v)

/-- The real-valued insertion-deletion distance satisfies the triangle inequality. -/
lemma indelDistReal_triangle (u v w : List α) :
    indelDistReal u w ≤ indelDistReal u v + indelDistReal v w := by
  rw [indelDistReal_def, indelDistReal_def, indelDistReal_def]
  exact_mod_cast indelDist_triangle u v w

/-- Real-valued Levenshtein edit distance is bounded above by real-valued insertion-deletion
distance. -/
lemma editDistReal_le_indelDistReal (u v : List α) :
    editDistReal u v ≤ indelDistReal u v := by
  rw [editDistReal_def, indelDistReal_def]
  exact_mod_cast editDist_le_indelDist u v

/-- Real-valued insertion-deletion distance is at most twice the real-valued Levenshtein edit
distance. -/
lemma indelDistReal_le_two_mul_editDistReal (u v : List α) :
    indelDistReal u v ≤ 2 * editDistReal u v := by
  rw [indelDistReal_def, editDistReal_def]
  exact_mod_cast indelDist_le_two_mul_editDist u v

end List

end IndelDistance

section WithIndelDistCarrier

namespace List

/-- Type synonym around `List` equipping finite words over $\alpha$ with the real-valued
insertion-deletion metric (`MetricSpace`). -/
def WithIndelDist (α : Type*) : Type _ := List α

namespace WithIndelDist

variable {α : Type*}

/-- The empty word inhabits `List.WithIndelDist`. -/
instance instInhabited : Inhabited (WithIndelDist α) := ⟨([] : List α)⟩

/-- Over any nonempty alphabet $\alpha$, `List.WithIndelDist` is nontrivial. -/
instance instNontrivial [Nonempty α] : Nontrivial (WithIndelDist α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨([] : List α), ([a] : List α), (List.cons_ne_nil a []).symm⟩

/-- Equivalence wrapping a word `List` into `List.WithIndelDist`. -/
@[match_pattern] def toWithIndelDist : List α ≃ WithIndelDist α := Equiv.refl _

/-- Equivalence unwrapping a `List.WithIndelDist` word back to `List`. -/
@[match_pattern] def ofWithIndelDist : WithIndelDist α ≃ List α := Equiv.refl _

/-- Inverse of `List.WithIndelDist.toWithIndelDist`. -/
@[simp, grind =] theorem toWithIndelDist_symm_eq : (@toWithIndelDist α).symm = ofWithIndelDist :=
  rfl

/-- Inverse of `List.WithIndelDist.ofWithIndelDist`. -/
@[simp, grind =] theorem ofWithIndelDist_symm_eq : (@ofWithIndelDist α).symm = toWithIndelDist :=
  rfl

/-- Wrapping after unwrapping on `List.WithIndelDist` is the identity. -/
@[simp, grind =] theorem toWithIndelDist_ofWithIndelDist (x : WithIndelDist α) :
    toWithIndelDist (ofWithIndelDist x) = x := rfl

/-- Unwrapping after wrapping on `List.WithIndelDist` is the identity. -/
@[simp, grind =] theorem ofWithIndelDist_toWithIndelDist (x : List α) :
    ofWithIndelDist (toWithIndelDist x) = x := rfl

/-- Injectivity equivalence for `List.WithIndelDist.toWithIndelDist`. -/
theorem toWithIndelDist_inj {x y : List α} : toWithIndelDist x = toWithIndelDist y ↔ x = y :=
  Iff.rfl

/-- Injectivity equivalence for `List.WithIndelDist.ofWithIndelDist`. -/
theorem ofWithIndelDist_inj {x y : WithIndelDist α} :
    ofWithIndelDist x = ofWithIndelDist y ↔ x = y :=
  Iff.rfl

end WithIndelDist

end List

end WithIndelDistCarrier

section WithIndelDistMetricSpace

namespace List.WithIndelDist

variable {α : Type*} [DecidableEq α]

/-- Decidable equality on `List.WithIndelDist` inherited from `List`. -/
instance instDecidableEq : DecidableEq (WithIndelDist α) :=
  fun x y ↦ decidable_of_iff (ofWithIndelDist x = ofWithIndelDist y) ofWithIndelDist_inj

/-- Distance on `List.WithIndelDist` given by `List.indelDistReal` on underlying words. -/
instance instDist : Dist (WithIndelDist α) where
  dist x y := List.indelDistReal (ofWithIndelDist x) (ofWithIndelDist y)

/-- Distance on `List.WithIndelDist` unfolds to `List.indelDistReal` on the underlying `List`
words. -/
@[simp, grind =] lemma dist_eq (x y : WithIndelDist α) :
    dist x y = List.indelDistReal (ofWithIndelDist x) (ofWithIndelDist y) := rfl

/-- Pseudo-metric space structure on `List.WithIndelDist`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (WithIndelDist α) where
  dist_self x := List.indelDistReal_self (ofWithIndelDist x)
  dist_comm x y := List.indelDistReal_comm (ofWithIndelDist x) (ofWithIndelDist y)
  dist_triangle x y z :=
    List.indelDistReal_triangle (ofWithIndelDist x) (ofWithIndelDist y) (ofWithIndelDist z)

/-- Metric space structure on `List.WithIndelDist`. -/
instance instMetricSpace : MetricSpace (WithIndelDist α) where
  eq_of_dist_eq_zero h := ofWithIndelDist_inj.mp (List.indelDistReal_eq_zero.mp h)

end List.WithIndelDist

end WithIndelDistMetricSpace

section IndelDistanceWitnesses

namespace List

/-- Negative witness over $\mathbb{N}$: $[0]$ cannot be transformed into $[1]$ in a single indel
step, contrasting with `List.singleEditStep_singleton_nat`. -/
theorem not_singleIndelStep_singleton_zero_one : ¬ SingleIndelStep [0] [1] :=
  not_singleIndelStep_of_length_eq rfl

/-- Positive witness over $\mathbb{N}$: $[0]$ transforms into $[1]$ in $2$ indel steps via $[]$. -/
theorem hasIndelSeq_singleton_zero_one : HasIndelSeq [0] [1] 2 :=
  .step (.delete 0 []) (.step (.insert 1 []) (.refl [1]))

/-- Benchmark witness over $\mathbb{N}$: the Levenshtein edit distance between $[0]$ and $[1]$ is
$1$. -/
theorem editDist_singleton_zero_one : editDist [0] [1] = 1 := by
  simp [editDist_cons_cons]

/-- Benchmark witness over $\mathbb{N}$: the insertion-deletion distance between $[0]$ and $[1]$
is $2$. -/
theorem indelDist_singleton_zero_one : indelDist [0] [1] = 2 := by
  simp [indelDist_cons_cons]

/-- Strict separation witness: $\mathrm{ED}([0], [1]) = 1 < 2 = d_{\mathrm{id}}([0], [1])$,
simultaneously witnessing tightness of $d_{\mathrm{id}}(u, v) \le 2\,\mathrm{ED}(u, v)$. -/
theorem editDist_lt_indelDist_singleton_zero_one :
    editDist [0] [1] < indelDist [0] [1] := by
  rw [editDist_singleton_zero_one, indelDist_singleton_zero_one]
  omega

/-- Tightness witness for `List.indelDist_ofFn_le_two_mul_hammingDist` on $1$-tuples: the distinct
vectors $(0), (1) : \mathrm{Fin}\,1 \to \mathbb{N}$ satisfy
$d_{\mathrm{id}}(\mathrm{ofFn}\,(0), \mathrm{ofFn}\,(1)) = 2 = 2\,d_{\mathrm{H}}((0), (1))$. -/
theorem indelDist_ofFn_singleton_zero_one :
    indelDist (List.ofFn fun _ : Fin 1 ↦ 0) (List.ofFn fun _ : Fin 1 ↦ 1) =
      2 * hammingDist (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) := by
  have h0 : (List.ofFn fun _ : Fin 1 ↦ 0) = [0] := rfl
  have h1 : (List.ofFn fun _ : Fin 1 ↦ 1) = [1] := rfl
  have hh : hammingDist (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) = 1 := by decide
  rw [h0, h1, indelDist_singleton_zero_one, hh]

/-- Equal-weight permutation witness over $\mathbb{N}$: swapping $[0, 1]$ and $[1, 0]$ has
insertion-deletion distance $2$. -/
theorem indelDist_pair_zero_one_swap : indelDist [0, 1] [1, 0] = 2 := by
  simp [indelDist_cons_cons]

/-- Block-shift sharpness witness over $\mathbb{N}$: $[0, 1, 2]$ and $[2, 3, 4]$ have
insertion-deletion distance $4$, attaining the upper bound of `List.indelDist_two_shift_le_four`
with $p = []$ and $e = [2]$. -/
theorem indelDist_three_shift_eq_four : indelDist [0, 1, 2] [2, 3, 4] = 4 := by
  simp [indelDist_cons_cons]

end List

end IndelDistanceWitnesses
