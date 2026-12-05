module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.WellFoundedSet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sigma

/-!
# Higman Subword Well-Quasi-Order and Linear Max-Weight Avoidance

Word-combinatorial engine behind Nagel's theorem on `OI`-ideals over a finite preordered alphabet
`α` (e.g. `Finset (Fin d)` ordered by `⊆`):

1. **Higman WQO & finite basis (`List`)**: Reuses Mathlib's
   `Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂` to show that
   `List.SublistForall₂ (· ≤ ·)` is a WQO on `List α`
   (`List.partiallyWellOrderedOn_sublistForall₂_le`), deducing finite generating bases for
   upward-closed sets (`List.exists_finset_basis_sublistForall₂`), reversal/snoc identities, and
   the `OI` bridge (`List.sublistForall₂_ofFn_iff`).
2. **Greedy prefix-matching monotone DFA (`SubwordAvoidance`)**: For `F : Finset (List α)`,
   `State F := ∀ u : F, Fin (u.1.length + 1)` tracks the maximal prefix length of each `u ∈ F`
   embedded in `w` (`sublistForall₂_take_iff_le_prefixMatch`). Since `q ≤ stepDFA F q c`
   (`le_stepDFA`), the transition graph is a finite DAG with self-loops only, and
   `Avoids F w ↔ IsAccepting F (runDFA F w)` (`avoids_iff_isAccepting_runDFA`).
3. **Eventual linearity of maximum weight**: Compressing self-loops (`compress`) decomposes runs
   into strict accepting runs of length `≤ maxRank F` plus self-loop dwells. Optimizing affine
   profiles across strict accepting runs proves the dichotomy
   (`eventually_empty_or_linear_max_weight`, `eventually_empty_or_linear_max_weight_nat`),
   uniqueness (`linear_max_weight_unique`), and intercept nonnegativity
   (`nonneg_intercept_of_upwardClosed`).
4. **Order-embedding (`OI`) bridge**: Transports finite bases and eventual linearity to
   upward-closed families `U : ∀ n : ℕ, Set (Fin n → α)` under `Fin m ↪o Fin n`.
5. **Nontrivial witnesses**: Empty-tail (`{[(0 : Fin 2)]}`), positive-intercept (`B = 2`),
   zero-intercept (`B = 0`), and negative *local* strict-chain intercept (`-2 < 0`).

## Main declarations

- `List.partiallyWellOrderedOn_sublistForall₂_le`, `List.exists_finset_basis_sublistForall₂`,
  `List.sublistForall₂_reverse_iff`, `List.sublistForall₂_append_singleton_iff`,
  `List.sublistForall₂_ofFn_iff`
- `SubwordAvoidance.Avoids`, `SubwordAvoidance.wordWeight`, `SubwordAvoidance.nextPrefix`,
  `SubwordAvoidance.prefixMatch`, `SubwordAvoidance.sublistForall₂_take_iff_le_prefixMatch`,
  `SubwordAvoidance.State`, `SubwordAvoidance.initState`, `SubwordAvoidance.IsAccepting`,
  `SubwordAvoidance.stepDFA`, `SubwordAvoidance.runFrom`, `SubwordAvoidance.runDFA`,
  `SubwordAvoidance.le_stepDFA`, `SubwordAvoidance.stepDFA_eq_self_iff`,
  `SubwordAvoidance.avoids_iff_isAccepting_runDFA`
- `SubwordAvoidance.stateRank`, `SubwordAvoidance.maxRank`, `SubwordAvoidance.IsStrictRun`,
  `SubwordAvoidance.visitedStates`, `SubwordAvoidance.compress`,
  `SubwordAvoidance.wordWeight_le_of_compress_loop_bound`,
  `SubwordAvoidance.exists_word_of_selfLoop`
- `SubwordAvoidance.eventually_empty_or_linear_max_weight_avoids`,
  `SubwordAvoidance.eventually_empty_or_linear_max_weight_nat`,
  `SubwordAvoidance.eventually_empty_or_linear_max_weight`,
  `SubwordAvoidance.linear_max_weight_unique`, `SubwordAvoidance.nonneg_intercept_of_upwardClosed`
- `SubwordAvoidance.exists_finset_basis_orderEmbedding`,
  `SubwordAvoidance.eventually_empty_or_linear_max_weight_orderEmbedding_nat`,
  `SubwordAvoidance.eventually_empty_or_linear_max_weight_orderEmbedding`
- `SubwordAvoidance.avoids_fin2_singleton_zero_nil`,
  `SubwordAvoidance.not_avoids_fin2_singleton_zero_of_pos`,
  `SubwordAvoidance.linear_witness_fin2_pos_intercept`,
  `SubwordAvoidance.linear_witness_fin2_zero_intercept`,
  `SubwordAvoidance.exists_strictRun_neg_local_intercept`
-/

@[expose] public section

namespace List

private lemma exists_finset_basis_of_partiallyWellOrderedOn {α : Type*} {r : α → α → Prop}
    (hpwo : (Set.univ : Set α).PartiallyWellOrderedOn r) {U : Set α}
    (hU : ∀ u ∈ U, ∀ v, r u v → v ∈ U) :
    ∃ F : Finset α, (F : Set α) ⊆ U ∧ ∀ v : α, v ∈ U ↔ ∃ u ∈ F, r u v := by
  classical
  by_contra hno
  have hstep : ∀ F : Finset α, (F : Set α) ⊆ U → ∃ v ∈ U, ∀ u ∈ F, ¬ r u v := fun F hFU ↦ by
    by_contra hcov; push Not at hcov
    exact hno ⟨F, hFU, fun v ↦ ⟨fun hv ↦ hcov v hv, fun ⟨u, huF, huv⟩ ↦ hU u (hFU huF) v huv⟩⟩
  let acc : ℕ → { F : Finset α // (F : Set α) ⊆ U } :=
    Nat.rec ⟨∅, by simp⟩ fun _ s ↦ ⟨insert (hstep s.1 s.2).choose s.1, fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ (hstep s.1 s.2).choose_spec.1) (fun h ↦ s.2 h)⟩
  let f : ℕ → α := fun n ↦ (hstep (acc n).1 (acc n).2).choose
  have hmono : ∀ m n, m ≤ n → (acc m).1 ⊆ (acc n).1 := fun m n hmn ↦ by
    induction hmn with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (Finset.subset_insert _ _)
  obtain ⟨m, n, hmn, hrmn⟩ :=
    (Set.partiallyWellOrderedOn_iff_exists_lt.mp hpwo) f (fun _ ↦ Set.mem_univ _)
  exact (hstep (acc n).1 (acc n).2).choose_spec.2 (f m)
    (hmono (m + 1) n hmn (Finset.mem_insert_self _ _)) hrmn

/-- Higman's lemma specialized to `(· ≤ ·)` on a finite preordered alphabet `α`. -/
theorem partiallyWellOrderedOn_sublistForall₂_le {α : Type*} [Finite α] [Preorder α] :
    (Set.univ : Set (List α)).PartiallyWellOrderedOn (List.SublistForall₂ (· ≤ ·)) := by
  have h := Set.Finite.partiallyWellOrderedOn (r := (· ≤ ·)) (Set.finite_univ (α := α))
  simpa using h.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)

/-- Every upward-closed `U : Set (List α)` over a finite preordered alphabet `α` admits a finite
generating basis `F : Finset (List α)` contained in `U`. -/
theorem exists_finset_basis_sublistForall₂ {α : Type*} [Finite α] [Preorder α]
    {U : Set (List α)} (hU : ∀ u ∈ U, ∀ v, List.SublistForall₂ (· ≤ ·) u v → v ∈ U) :
    ∃ F : Finset (List α), (F : Set (List α)) ⊆ U ∧
      ∀ v : List α, v ∈ U ↔ ∃ u ∈ F, List.SublistForall₂ (· ≤ ·) u v :=
  exists_finset_basis_of_partiallyWellOrderedOn partiallyWellOrderedOn_sublistForall₂_le hU

/-- `List.SublistForall₂` is invariant under reversing both lists. -/
theorem sublistForall₂_reverse_iff {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} :
    List.SublistForall₂ R l₁.reverse l₂.reverse ↔ List.SublistForall₂ R l₁ l₂ := by
  simp only [List.sublistForall₂_iff]
  constructor <;> rintro ⟨l, hl₁, hl₂⟩
  · exact ⟨l.reverse, List.forall₂_reverse_iff.mp (by simpa using hl₁),
      List.reverse_sublist.mp (by simpa using hl₂)⟩
  · exact ⟨l.reverse, List.forall₂_reverse_iff.mpr hl₁, List.reverse_sublist.mpr hl₂⟩

/-- Right-snoc characterization of `List.SublistForall₂`. -/
theorem sublistForall₂_append_singleton_iff {α β : Type*} {R : α → β → Prop}
    {p : List α} {w : List β} {a : α} {c : β} :
    List.SublistForall₂ R (p ++ [a]) (w ++ [c]) ↔
      List.SublistForall₂ R (p ++ [a]) w ∨ (List.SublistForall₂ R p w ∧ R a c) := by
  rw [← sublistForall₂_reverse_iff, List.reverse_append, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with
    | cons hac hpw => exact Or.inr ⟨sublistForall₂_reverse_iff.mp hpw, hac⟩
    | cons_right hpw =>
      exact Or.inl <| sublistForall₂_reverse_iff.mp <| by simpa [List.reverse_append] using hpw
  · rcases h with h | ⟨hpw, hac⟩
    · exact List.SublistForall₂.cons_right <| by
        simpa [List.reverse_append] using sublistForall₂_reverse_iff.mpr h
    · exact List.SublistForall₂.cons hac (sublistForall₂_reverse_iff.mpr hpw)

/-- Order-embedding (`OI`) characterization of `List.SublistForall₂` on `List.ofFn`. -/
theorem sublistForall₂_ofFn_iff {α β : Type*} {R : α → β → Prop} {m n : ℕ}
    {u : Fin m → α} {v : Fin n → β} :
    List.SublistForall₂ R (List.ofFn u) (List.ofFn v) ↔
      ∃ f : Fin m ↪o Fin n, ∀ i : Fin m, R (u i) (v (f i)) := by
  rw [List.sublistForall₂_iff]
  constructor
  · rintro ⟨l, hl₁, hl₂⟩
    have hlen : l.length = m := by simpa using hl₁.length_eq.symm
    obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hl₂
    let f : Fin m ↪o Fin n :=
      ((Fin.castOrderIso hlen.symm).toOrderEmbedding.trans g).trans
        (Fin.castOrderIso (List.length_ofFn (f := v))).toOrderEmbedding
    refine ⟨f, fun i ↦ ?_⟩
    have hi := (List.forall₂_iff_get.mp hl₁).2 i.1 (by simp) (by omega)
    have hgi := hg ⟨i.1, by omega⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn] at hi hgi
    have hveq : v (f i) = v ⟨(g ⟨i.1, by omega⟩ : ℕ),
        (g ⟨i.1, by omega⟩).isLt.trans_eq (List.length_ofFn (f := v))⟩ := congrArg v (Fin.ext rfl)
    rwa [hveq, ← hgi]
  · rintro ⟨f, hf⟩
    refine ⟨List.ofFn (v ∘ f), ?_, ?_⟩
    · rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i hi₁ _ ↦ ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
      exact hf ⟨i, by simpa using hi₁⟩
    · rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
      let g : Fin (List.ofFn (v ∘ f)).length ↪o Fin (List.ofFn v).length :=
        ((Fin.castOrderIso (List.length_ofFn (f := v ∘ f))).toOrderEmbedding.trans f).trans
          (Fin.castOrderIso (List.length_ofFn (f := v)).symm).toOrderEmbedding
      refine ⟨g, fun ix ↦ ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]; rfl

end List

namespace SubwordAvoidance

section Basic

variable {α : Type*}

/-- A word `w : List α` avoids a finite set `F` of forbidden patterns under
`List.SublistForall₂ (· ≤ ·)`. -/
def Avoids [Preorder α] (F : Finset (List α)) (w : List α) : Prop :=
  ∀ u ∈ F, ¬ List.SublistForall₂ (· ≤ ·) u w

lemma avoids_def [Preorder α] (F : Finset (List α)) (w : List α) :
    Avoids F w = ∀ u ∈ F, ¬ List.SublistForall₂ (· ≤ ·) u w := rfl

lemma avoids_iff [Preorder α] {F : Finset (List α)} {w : List α} :
    Avoids F w ↔ ∀ u ∈ F, ¬ List.SublistForall₂ (· ≤ ·) u w := Iff.rfl

@[simp] lemma avoids_empty [Preorder α] (w : List α) : Avoids (∅ : Finset (List α)) w := by
  simp [Avoids]

lemma avoids_insert [Preorder α] [DecidableEq α] {F : Finset (List α)} {u w : List α} :
    Avoids (insert u F) w ↔ ¬ List.SublistForall₂ (· ≤ ·) u w ∧ Avoids F w := by simp [Avoids]

/-- `Avoids F` is downward-closed under `List.SublistForall₂ (· ≤ ·)`. -/
theorem avoids_of_sublistForall₂ [Preorder α] {F : Finset (List α)} {w₁ w₂ : List α}
    (hsub : List.SublistForall₂ (· ≤ ·) w₁ w₂) (h₂ : Avoids F w₂) : Avoids F w₁ :=
  fun u hu h₁ ↦ h₂ u hu (_root_.trans h₁ hsub)

/-- `Avoids F` is downward-closed under ordinary sublists `List.Sublist`. -/
theorem avoids_of_sublist [Preorder α] {F : Finset (List α)} {w₁ w₂ : List α}
    (hsub : List.Sublist w₁ w₂) (h₂ : Avoids F w₂) : Avoids F w₁ :=
  avoids_of_sublistForall₂ hsub.sublistForall₂ h₂

/-- Additive weight of a word `w : List α` with respect to `wt : α → ℕ`. -/
def wordWeight (wt : α → ℕ) (w : List α) : ℕ := (w.map wt).sum

lemma wordWeight_def (wt : α → ℕ) (w : List α) : wordWeight wt w = (w.map wt).sum := rfl

@[simp, grind =] lemma wordWeight_nil (wt : α → ℕ) : wordWeight wt [] = 0 := rfl

@[simp, grind =] lemma wordWeight_cons (wt : α → ℕ) (c : α) (w : List α) :
    wordWeight wt (c :: w) = wt c + wordWeight wt w := rfl

@[simp, grind =] lemma wordWeight_append (wt : α → ℕ) (w₁ w₂ : List α) :
    wordWeight wt (w₁ ++ w₂) = wordWeight wt w₁ + wordWeight wt w₂ := by simp [wordWeight]

lemma wordWeight_singleton (wt : α → ℕ) (c : α) : wordWeight wt [c] = wt c := by
  simp [wordWeight]

@[simp, grind =] lemma wordWeight_replicate (wt : α → ℕ) (k : ℕ) (c : α) :
    wordWeight wt (List.replicate k c) = k * wt c := by simp [wordWeight]

lemma wordWeight_ofFn {n : ℕ} (wt : α → ℕ) (v : Fin n → α) :
    wordWeight wt (List.ofFn v) = ∑ i : Fin n, wt (v i) := by
  rw [wordWeight, List.map_ofFn, List.sum_ofFn]; rfl

/-- State space of the greedy prefix-matching DFA for a finite forbidden set `F`. -/
abbrev State (F : Finset (List α)) : Type _ := ∀ u : F, Fin (u.1.length + 1)

/-- Initial DFA state matching `0` characters of every forbidden pattern `u ∈ F`. -/
def initState (F : Finset (List α)) : State F := fun _ ↦ 0

lemma initState_def (F : Finset (List α)) : initState F = fun _ ↦ 0 := rfl

@[simp, grind =] lemma initState_apply (F : Finset (List α)) (u : F) : initState F u = 0 := rfl

/-- Acceptance predicate: every pattern `u ∈ F` has `< u.1.length` matched prefix symbols. -/
def IsAccepting (F : Finset (List α)) (q : State F) : Prop := ∀ u : F, (q u : ℕ) < u.1.length

lemma isAccepting_def (F : Finset (List α)) (q : State F) :
    IsAccepting F q = ∀ u : F, (q u : ℕ) < u.1.length := rfl

lemma isAccepting_iff (F : Finset (List α)) (q : State F) :
    IsAccepting F q ↔ ∀ u : F, (q u : ℕ) < u.1.length := Iff.rfl

/-- Total matched prefix length across all patterns in `F`. -/
def stateRank {F : Finset (List α)} (q : State F) : ℕ := ∑ u : F, (q u : ℕ)

lemma stateRank_def {F : Finset (List α)} (q : State F) : stateRank q = ∑ u : F, (q u : ℕ) := rfl

/-- Maximum possible state rank for `F`: the sum of lengths of all forbidden patterns. -/
def maxRank (F : Finset (List α)) : ℕ := ∑ u : F, u.1.length

lemma maxRank_def (F : Finset (List α)) : maxRank F = ∑ u : F, u.1.length := rfl

lemma stateRank_le_maxRank {F : Finset (List α)} (q : State F) : stateRank q ≤ maxRank F :=
  Finset.sum_le_sum fun u _ ↦ Nat.lt_succ_iff.mp (q u).isLt

lemma stateRank_lt_of_lt {F : Finset (List α)} {q₁ q₂ : State F} (h : q₁ < q₂) :
    stateRank q₁ < stateRank q₂ := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  have hex : ∃ u : F, (q₁ u : ℕ) < (q₂ u : ℕ) := by
    by_contra hnot; push Not at hnot
    exact hne (funext fun u ↦ Fin.ext (le_antisymm (hle u) (hnot u)))
  obtain ⟨u₀, hu₀⟩ := hex
  exact Finset.sum_lt_sum (fun u _ ↦ hle u) ⟨u₀, Finset.mem_univ u₀, hu₀⟩

end Basic

section GreedyDFA

variable {α : Type*} [Preorder α]

/-- Single-pattern greedy prefix transition: advances `k ≤ u.length` by `1` if `k < u.length`
and `u[k] ≤ c`, and otherwise stays at `k`. -/
noncomputable def nextPrefix (u : List α) (k : Fin (u.length + 1)) (c : α) :
    Fin (u.length + 1) := by
  classical
  exact if h : (k : ℕ) < u.length then
    if u[k] ≤ c then ⟨(k : ℕ) + 1, Nat.succ_lt_succ h⟩ else k
  else k

lemma nextPrefix_def (u : List α) (k : Fin (u.length + 1)) (c : α) :
    nextPrefix u k c = (by
      classical
      exact if h : (k : ℕ) < u.length then
        if u[k] ≤ c then ⟨(k : ℕ) + 1, Nat.succ_lt_succ h⟩ else k
      else k) := rfl

lemma le_nextPrefix (u : List α) (k : Fin (u.length + 1)) (c : α) : k ≤ nextPrefix u k c := by
  classical
  rw [nextPrefix_def]; split_ifs <;> simp [Fin.le_def]

lemma nextPrefix_val_le_succ (u : List α) (k : Fin (u.length + 1)) (c : α) :
    (nextPrefix u k c : ℕ) ≤ (k : ℕ) + 1 := by
  classical
  rw [nextPrefix_def]; split_ifs <;> simp

lemma nextPrefix_val_eq_succ_of_le {u : List α} {k : Fin (u.length + 1)} {c : α}
    (hk : (k : ℕ) < u.length) (hle : u[k.1] ≤ c) : (nextPrefix u k c : ℕ) = (k : ℕ) + 1 := by
  classical
  simp [nextPrefix_def, hk, hle]

lemma nextPrefix_eq_self_of_not_le {u : List α} {k : Fin (u.length + 1)} {c : α}
    (hk : (k : ℕ) < u.length) (hnle : ¬ u[k.1] ≤ c) : nextPrefix u k c = k := by
  classical
  simp [nextPrefix_def, hk, hnle]

lemma nextPrefix_eq_self_iff {u : List α} {k : Fin (u.length + 1)} {c : α} :
    nextPrefix u k c = k ↔ ∀ h : (k : ℕ) < u.length, ¬ u[k] ≤ c := by
  classical
  refine ⟨fun heq hk hle ↦ ?_, fun h ↦ ?_⟩
  · have hval := nextPrefix_val_eq_succ_of_le hk hle; rw [heq] at hval; omega
  · by_cases hk : (k : ℕ) < u.length
    · exact nextPrefix_eq_self_of_not_le hk (h hk)
    · simp [nextPrefix_def, hk]

/-- Maximum prefix length of `u` matched inside `w`, computed greedily left-to-right. -/
noncomputable def prefixMatch (u w : List α) : Fin (u.length + 1) := w.foldl (nextPrefix u) 0

lemma prefixMatch_def (u w : List α) : prefixMatch u w = w.foldl (nextPrefix u) 0 := rfl

@[simp, grind =] lemma prefixMatch_nil (u : List α) : prefixMatch u [] = 0 := rfl

@[simp, grind =] lemma prefixMatch_append_singleton (u w : List α) (c : α) :
    prefixMatch u (w ++ [c]) = nextPrefix u (prefixMatch u w) c := by simp [prefixMatch]

/-- Exact invariant of the greedy prefix matcher: for every `k ≤ u.length`, `u.take k` is
subword-embedded in `w` iff `k ≤ (prefixMatch u w : ℕ)`. -/
theorem sublistForall₂_take_iff_le_prefixMatch (u w : List α) {k : ℕ} (hk : k ≤ u.length) :
    List.SublistForall₂ (· ≤ ·) (u.take k) w ↔ k ≤ (prefixMatch u w : ℕ) := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    simp only [prefixMatch_nil, Fin.val_zero, Nat.le_zero]
    refine ⟨fun h ↦ ?_, by rintro rfl; simpa using List.SublistForall₂.nil⟩
    obtain ⟨l, hl₁, hl₂⟩ := List.sublistForall₂_iff.mp h
    have hlen : (u.take k).length = 0 := by simpa [List.sublist_nil.mp hl₂] using hl₁.length_eq
    simp only [List.length_take] at hlen; omega
  | append_singleton w c ih =>
    rw [prefixMatch_append_singleton]
    set m : Fin (u.length + 1) := prefixMatch u w
    cases k with
    | zero => simp [List.SublistForall₂.nil]
    | succ k' =>
      have hk' : k' < u.length := Nat.lt_of_succ_le hk
      rw [List.take_succ_eq_append_getElem hk', List.sublistForall₂_append_singleton_iff,
        ← List.take_succ_eq_append_getElem hk', ih hk, ih hk'.le]
      have hle_next : (m : ℕ) ≤ (nextPrefix u m c : ℕ) := le_nextPrefix u m c
      have hnext_le : (nextPrefix u m c : ℕ) ≤ (m : ℕ) + 1 := nextPrefix_val_le_succ u m c
      rcases lt_trichotomy k' (m : ℕ) with hlt | heq | hgt
      · exact ⟨fun _ ↦ by omega, fun _ ↦ Or.inl hlt⟩
      · subst heq
        refine ⟨?_, fun hstep ↦ Or.inr ⟨le_rfl, ?_⟩⟩
        · rintro (h | ⟨_, huc⟩)
          · omega
          · rw [nextPrefix_val_eq_succ_of_le hk' huc]
        · by_contra hnle; rw [nextPrefix_eq_self_of_not_le hk' hnle] at hstep; omega
      · exact ⟨by rintro (h | ⟨h, _⟩) <;> omega, fun h ↦ by omega⟩

/-- Full-pattern matching via `prefixMatch`. -/
theorem sublistForall₂_iff_prefixMatch_eq_length (u w : List α) :
    List.SublistForall₂ (· ≤ ·) u w ↔ (prefixMatch u w : ℕ) = u.length := by
  have h := sublistForall₂_take_iff_le_prefixMatch u w (k := u.length) le_rfl
  rw [List.take_length] at h
  have hle : (prefixMatch u w : ℕ) ≤ u.length := Nat.lt_succ_iff.mp (prefixMatch u w).isLt
  exact h.trans ⟨fun hge ↦ le_antisymm hle hge, fun heq ↦ heq.symm.le⟩

/-- Pattern avoidance via `prefixMatch`. -/
theorem not_sublistForall₂_iff_prefixMatch_lt_length (u w : List α) :
    ¬ List.SublistForall₂ (· ≤ ·) u w ↔ (prefixMatch u w : ℕ) < u.length := by
  rw [sublistForall₂_iff_prefixMatch_eq_length]
  have hle : (prefixMatch u w : ℕ) ≤ u.length := Nat.lt_succ_iff.mp (prefixMatch u w).isLt
  omega

/-- One-letter transition function of the monotone DFA for `F`. -/
noncomputable def stepDFA (F : Finset (List α)) (q : State F) (c : α) : State F :=
  fun u ↦ nextPrefix u.1 (q u) c

lemma stepDFA_def (F : Finset (List α)) (q : State F) (c : α) :
    stepDFA F q c = fun u ↦ nextPrefix u.1 (q u) c := rfl

@[simp, grind =] lemma stepDFA_apply (F : Finset (List α)) (q : State F) (c : α) (u : F) :
    stepDFA F q c u = nextPrefix u.1 (q u) c := rfl

/-- Every transition is monotone in the pointwise order on `State F`, so the DFA transition
graph is a finite DAG with self-loops only. -/
theorem le_stepDFA (F : Finset (List α)) (q : State F) (c : α) : q ≤ stepDFA F q c :=
  fun u ↦ le_nextPrefix u.1 (q u) c

/-- Characterization of self-loop transitions in `stepDFA`. -/
theorem stepDFA_eq_self_iff (F : Finset (List α)) (q : State F) (c : α) :
    stepDFA F q c = q ↔ ∀ u : F, ∀ h : (q u : ℕ) < u.1.length, ¬ u.1[q u] ≤ c :=
  ⟨fun heq u hu ↦ nextPrefix_eq_self_iff.mp (congrFun heq u) hu,
    fun h ↦ funext fun u ↦ nextPrefix_eq_self_iff.mpr (h u)⟩

/-- Run the DFA for `F` starting from an arbitrary state `q`. -/
noncomputable def runFrom (F : Finset (List α)) (q : State F) (w : List α) : State F :=
  w.foldl (stepDFA F) q

lemma runFrom_def (F : Finset (List α)) (q : State F) (w : List α) :
    runFrom F q w = w.foldl (stepDFA F) q := rfl

@[simp, grind =] lemma runFrom_nil (F : Finset (List α)) (q : State F) : runFrom F q [] = q := rfl

@[simp, grind =] lemma runFrom_cons (F : Finset (List α)) (q : State F) (c : α) (w : List α) :
    runFrom F q (c :: w) = runFrom F (stepDFA F q c) w := rfl

@[simp, grind =] lemma runFrom_append (F : Finset (List α)) (q : State F) (w₁ w₂ : List α) :
    runFrom F q (w₁ ++ w₂) = runFrom F (runFrom F q w₁) w₂ := by simp [runFrom]

lemma runFrom_apply (F : Finset (List α)) (q : State F) (w : List α) (u : F) :
    runFrom F q w u = w.foldl (nextPrefix u.1) (q u) := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih => exact ih (stepDFA F q c)

lemma runFrom_replicate_eq_self {F : Finset (List α)} {q : State F} {c : α}
    (hloop : stepDFA F q c = q) (k : ℕ) : runFrom F q (List.replicate k c) = q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, runFrom_cons, hloop, ih]

/-- Run the DFA for `F` from `initState F` on a word `w`. -/
noncomputable def runDFA (F : Finset (List α)) (w : List α) : State F := runFrom F (initState F) w

lemma runDFA_def (F : Finset (List α)) (w : List α) : runDFA F w = runFrom F (initState F) w := rfl

@[simp, grind =] lemma runDFA_nil (F : Finset (List α)) : runDFA F [] = initState F := rfl

@[simp, grind =] lemma runDFA_apply (F : Finset (List α)) (w : List α) (u : F) :
    runDFA F w u = prefixMatch u.1 w := by
  rw [runDFA, runFrom_apply, initState_apply, prefixMatch_def]

/-- Exactness of the greedy prefix-matching DFA: a word avoids `F` iff its run is accepting. -/
theorem avoids_iff_isAccepting_runDFA (F : Finset (List α)) (w : List α) :
    Avoids F w ↔ IsAccepting F (runDFA F w) := by
  refine ⟨fun h u ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [runDFA_apply]
    exact (not_sublistForall₂_iff_prefixMatch_lt_length u.1 w).mp (h u.1 u.2)
  · exact (not_sublistForall₂_iff_prefixMatch_lt_length u w).mpr
      (by simpa [runDFA_apply] using h ⟨u, hu⟩)

end GreedyDFA

section DAGCompression

variable {α : Type*} [Preorder α]

/-- A word `s` is a strict run from `q` if every transition strictly advances the DFA state. -/
def IsStrictRun (F : Finset (List α)) : State F → List α → Prop
  | _, [] => True
  | q, c :: s => stepDFA F q c ≠ q ∧ IsStrictRun F (stepDFA F q c) s

@[simp] lemma isStrictRun_nil (F : Finset (List α)) (q : State F) : IsStrictRun F q [] := trivial

@[simp, grind =] lemma isStrictRun_cons (F : Finset (List α)) (q : State F) (c : α) (s : List α) :
    IsStrictRun F q (c :: s) ↔ stepDFA F q c ≠ q ∧ IsStrictRun F (stepDFA F q c) s := Iff.rfl

lemma stateRank_add_length_le_of_isStrictRun {F : Finset (List α)} {q : State F} {s : List α}
    (hs : IsStrictRun F q s) : stateRank q + s.length ≤ stateRank (runFrom F q s) := by
  induction s generalizing q with
  | nil => simp
  | cons c s ih =>
    have := stateRank_lt_of_lt (lt_of_le_of_ne (le_stepDFA F q c) hs.1.symm)
    have := ih hs.2; simp only [List.length_cons, runFrom_cons]; omega

/-- Every strict run has length at most `maxRank F`. -/
theorem length_le_maxRank_of_isStrictRun {F : Finset (List α)} {q : State F} {s : List α}
    (hs : IsStrictRun F q s) : s.length ≤ maxRank F := by
  have := stateRank_add_length_le_of_isStrictRun hs
  have := stateRank_le_maxRank (runFrom F q s); omega

/-- List of DFA states visited when running `s` from `q` (endpoints included). -/
noncomputable def visitedStates (F : Finset (List α)) : State F → List α → List (State F)
  | q, [] => [q]
  | q, c :: s => q :: visitedStates F (stepDFA F q c) s

@[simp, grind =] lemma visitedStates_nil (F : Finset (List α)) (q : State F) :
    visitedStates F q [] = [q] := rfl

@[simp, grind =] lemma visitedStates_cons (F : Finset (List α)) (q : State F) (c : α) (s : List α) :
    visitedStates F q (c :: s) = q :: visitedStates F (stepDFA F q c) s := rfl

lemma mem_visitedStates_self (F : Finset (List α)) (q : State F) (s : List α) :
    q ∈ visitedStates F q s := by cases s <;> simp

/-- Delete all self-loop transitions from a word `w` along its run from `q`. -/
noncomputable def compress (F : Finset (List α)) : State F → List α → List α
  | _, [] => []
  | q, c :: w =>
    if _ : stepDFA F q c = q then compress F q w else c :: compress F (stepDFA F q c) w

@[simp, grind =] lemma compress_nil (F : Finset (List α)) (q : State F) :
    compress F q [] = [] := rfl

lemma compress_cons_of_eq {F : Finset (List α)} {q : State F} {c : α} {w : List α}
    (h : stepDFA F q c = q) : compress F q (c :: w) = compress F q w := by simp [compress, h]

lemma compress_cons_of_ne {F : Finset (List α)} {q : State F} {c : α} {w : List α}
    (h : stepDFA F q c ≠ q) :
    compress F q (c :: w) = c :: compress F (stepDFA F q c) w := by simp [compress, h]

lemma runFrom_compress (F : Finset (List α)) (q : State F) (w : List α) :
    runFrom F q (compress F q w) = runFrom F q w := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    by_cases h : stepDFA F q c = q
    · rw [compress_cons_of_eq h, runFrom_cons, h, ih q]
    · rw [compress_cons_of_ne h, runFrom_cons, runFrom_cons, ih (stepDFA F q c)]

lemma isStrictRun_compress (F : Finset (List α)) (q : State F) (w : List α) :
    IsStrictRun F q (compress F q w) := by
  induction w generalizing q with
  | nil => trivial
  | cons c w ih =>
    by_cases h : stepDFA F q c = q
    · rw [compress_cons_of_eq h]; exact ih q
    · rw [compress_cons_of_ne h]; exact ⟨h, ih (stepDFA F q c)⟩

lemma length_compress_le (F : Finset (List α)) (q : State F) (w : List α) :
    (compress F q w).length ≤ w.length := by
  induction w generalizing q with
  | nil => simp
  | cons c w ih =>
    by_cases h : stepDFA F q c = q
    · rw [compress_cons_of_eq h]; exact (ih q).trans (Nat.le_succ _)
    · rw [compress_cons_of_ne h, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (ih (stepDFA F q c))

lemma compress_eq_self_of_no_loop {F : Finset (List α)} {q : State F} {w : List α}
    (hno : ∀ q' ∈ visitedStates F q (compress F q w), ∀ c : α, stepDFA F q' c ≠ q') :
    compress F q w = w := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    by_cases h : stepDFA F q c = q
    · exact absurd h (hno q (mem_visitedStates_self F q _) c)
    · rw [compress_cons_of_ne h]
      refine congrArg (c :: ·) (ih fun q' hq' c' ↦ hno q' ?_ c')
      rw [compress_cons_of_ne h, visitedStates_cons]; exact List.mem_cons_of_mem q hq'

/-- Weight upper bound in terms of the compressed strict skeleton and a bound `M` on the weights
of self-loop letters along visited states. -/
theorem wordWeight_le_of_compress_loop_bound {F : Finset (List α)} (wt : α → ℕ)
    {q : State F} {w : List α} {M : ℕ}
    (hM : ∀ q' ∈ visitedStates F q (compress F q w), ∀ c : α,
      stepDFA F q' c = q' → wt c ≤ M) :
    wordWeight wt w ≤
      wordWeight wt (compress F q w) + (w.length - (compress F q w).length) * M := by
  induction w generalizing q with
  | nil => simp
  | cons c w ih =>
    by_cases h : stepDFA F q c = q
    · rw [compress_cons_of_eq h] at hM ⊢
      have := length_compress_le F q w; have := hM q (mem_visitedStates_self F q _) c h
      have := ih hM
      have hsub : (c :: w).length - (compress F q w).length =
          w.length - (compress F q w).length + 1 := by simp only [List.length_cons]; omega
      rw [wordWeight_cons, hsub, Nat.add_mul, Nat.one_mul]; omega
    · have := ih fun q' hq' c' hc' ↦ hM q' (by
        rw [compress_cons_of_ne h, visitedStates_cons]; exact List.mem_cons_of_mem q hq') c' hc'
      rw [compress_cons_of_ne h, wordWeight_cons, wordWeight_cons,
        List.length_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]; omega

/-- Pumping lemma at a self-loop state: inserting `k` copies of a self-loop letter `c` preserves
the final DFA state, adds `k` to length and `k * wt c` to weight, and embeds `replicate k c`. -/
theorem exists_word_of_selfLoop {F : Finset (List α)} (wt : α → ℕ)
    {q q' : State F} {s : List α} {c : α}
    (hq' : q' ∈ visitedStates F q s) (hloop : stepDFA F q' c = q') (k : ℕ) :
    ∃ w : List α, w.length = s.length + k ∧ runFrom F q w = runFrom F q s ∧
      wordWeight wt w = wordWeight wt s + k * wt c ∧ List.Sublist (List.replicate k c) w := by
  induction s generalizing q with
  | nil =>
    simp only [visitedStates_nil, List.mem_singleton] at hq'; subst hq'
    exact ⟨List.replicate k c, by simp, runFrom_replicate_eq_self hloop k, by simp, .refl _⟩
  | cons a s ih =>
    simp only [visitedStates_cons, List.mem_cons] at hq'
    rcases hq' with rfl | hmem
    · refine ⟨List.replicate k c ++ (a :: s), by simp; omega, ?_, ?_, List.sublist_append_left _ _⟩
      · rw [runFrom_append, runFrom_replicate_eq_self hloop k]
      · rw [wordWeight_append, wordWeight_replicate, Nat.add_comm]
    · obtain ⟨w', hlen, hrun, hwt, hsub⟩ := ih hmem
      exact ⟨a :: w', by simp [hlen]; omega, by rw [runFrom_cons, runFrom_cons, hrun],
        by rw [wordWeight_cons, wordWeight_cons, hwt, Nat.add_assoc], hsub.cons a⟩

end DAGCompression

section EventualLinearity

private lemma finite_lists_length_le {α : Type*} [Finite α] (M : ℕ) :
    { s : List α | s.length ≤ M }.Finite := by
  let g : (Σ k : Fin (M + 1), Fin k.1 → α) → List α := fun p ↦ List.ofFn p.2
  exact (Set.finite_range g).subset fun s hs ↦
    ⟨⟨⟨s.length, Nat.lt_succ_of_le hs⟩, fun i ↦ s[i.1]⟩, List.ofFn_getElem⟩

private lemma int_affine_upper_bound {A M : ℕ} {B b : ℤ} {n : ℕ}
    (hlt : M < A) (hn : (b - B).toNat ≤ n) :
    (M : ℤ) * (n : ℤ) + b ≤ (A : ℤ) * (n : ℤ) + B := by
  have hdiff : (1 : ℤ) ≤ (A : ℤ) - (M : ℤ) := by omega
  have hmul : (n : ℤ) ≤ ((A : ℤ) - (M : ℤ)) * (n : ℤ) := by
    simpa [one_mul] using Int.mul_le_mul_of_nonneg_right hdiff (Int.natCast_nonneg n)
  have h1 : ((b - B).toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have h2 : b - B ≤ ((b - B).toNat : ℤ) := Int.self_le_toNat (b - B)
  rw [sub_mul] at hmul; omega

private lemma cast_linear_nat {α : Type*} {P : α → Prop} {wt : α → ℕ} {A B n : ℕ}
    (h : (∃ w, P w ∧ wt w = A * n + B) ∧ (∀ w, P w → wt w ≤ A * n + B)) :
    (∃ w, P w ∧ (wt w : ℤ) = (A : ℤ) * n + (B : ℤ)) ∧
    (∀ w, P w → (wt w : ℤ) ≤ (A : ℤ) * n + (B : ℤ)) :=
  let ⟨⟨w, hp, hw⟩, hub⟩ := h
  ⟨⟨w, hp, by exact_mod_cast hw⟩, fun w' hp' ↦ by exact_mod_cast hub w' hp'⟩

/-- **Eventual linearity for finite forbidden sets (strong `ℕ` form)**: either no sufficiently
long word avoids `F`, or the maximum weight of a length-`n` word avoiding `F` is eventually
attained and equals `A * n + B` (`A, B : ℕ`). -/
theorem eventually_empty_or_linear_max_weight_avoids {α : Type*} [Finite α] [Preorder α]
    (F : Finset (List α)) (wt : α → ℕ) :
    (∃ N : ℕ, ∀ n ≥ N, ∀ w : List α, w.length = n → ¬ Avoids F w) ∨
      ∃ (A B N : ℕ), ∀ n ≥ N,
        (∃ w : List α, w.length = n ∧ Avoids F w ∧ wordWeight wt w = A * n + B) ∧
        (∀ w : List α, w.length = n → Avoids F w → wordWeight wt w ≤ A * n + B) := by
  classical
  have hSfin : { s : List α | IsStrictRun F (initState F) s ∧
      IsAccepting F (runDFA F s) }.Finite :=
    (finite_lists_length_le (maxRank F)).subset fun s hs ↦ length_le_maxRank_of_isStrictRun hs.1
  let hasLoop : List α → Prop := fun s ↦
    ∃ q' ∈ visitedStates F (initState F) s, ∃ c : α, stepDFA F q' c = q'
  let Sloop : Finset (List α) := hSfin.toFinset.filter hasLoop
  by_cases hne : Sloop.Nonempty
  · right
    let loopSet : List α → Finset α := fun s ↦
      (Set.toFinite { c : α |
        ∃ q' ∈ visitedStates F (initState F) s, stepDFA F q' c = q' }).toFinset
    have hloop_ne : ∀ s ∈ Sloop, (loopSet s).Nonempty := fun s hs ↦ by
      obtain ⟨q', hq', c, hc⟩ := (Finset.mem_filter.mp hs).2
      exact ⟨c, (Set.Finite.mem_toFinset _).mpr ⟨q', hq', hc⟩⟩
    let M : List α → ℕ := fun s ↦
      if h : (loopSet s).Nonempty then wt (Finset.exists_max_image (loopSet s) wt h).choose else 0
    have hM_mem : ∀ s ∈ Sloop, ∃ c ∈ loopSet s, wt c = M s := fun s hs ↦ by
      have h' := hloop_ne s hs
      exact ⟨_, (Finset.exists_max_image (loopSet s) wt h').choose_spec.1, by simp [M, h']⟩
    have hM_ge : ∀ s ∈ Sloop, ∀ c ∈ loopSet s, wt c ≤ M s := fun s hs c hc ↦ by
      have h' := hloop_ne s hs
      simpa [M, h'] using (Finset.exists_max_image (loopSet s) wt h').choose_spec.2 c hc
    obtain ⟨sA, hsA, hAmax⟩ := Finset.exists_max_image Sloop M hne
    let A : ℕ := M sA
    let b : List α → ℤ := fun s ↦ (wordWeight wt s : ℤ) - (s.length : ℤ) * (M s : ℤ)
    obtain ⟨sB, hsB, hBmax⟩ := Finset.exists_max_image (Sloop.filter fun s ↦ M s = A) b
      ⟨sA, Finset.mem_filter.mpr ⟨hsA, rfl⟩⟩
    let Bz : ℤ := b sB
    let N : ℕ := max (maxRank F + 1) (Sloop.sup fun s ↦ (b s - Bz).toNat)
    have hSbest_loop : sB ∈ Sloop := (Finset.mem_filter.mp hsB).1
    have hMB : M sB = A := (Finset.mem_filter.mp hsB).2
    have hS_sB := hSfin.mem_toFinset.mp (Finset.mem_filter.mp hSbest_loop).1
    obtain ⟨cB, hcB_mem, hcB_wt⟩ := hM_mem sB hSbest_loop
    obtain ⟨qB, hqB_mem, hqB_loop⟩ := (Set.Finite.mem_toFinset _).mp hcB_mem
    have hcB_A : wt cB = A := hcB_wt.trans hMB
    have hupper : ∀ n ≥ N, ∀ w : List α, w.length = n → Avoids F w →
        (wordWeight wt w : ℤ) ≤ (A : ℤ) * (n : ℤ) + Bz := by
      intro n hn w hwlen hav
      set s : List α := compress F (initState F) w
      have hs_strict : IsStrictRun F (initState F) s := isStrictRun_compress F (initState F) w
      have hs_acc : IsAccepting F (runDFA F s) := by
        rw [runDFA_def, runFrom_compress]; exact (avoids_iff_isAccepting_runDFA F w).mp hav
      have hs_len : s.length ≤ maxRank F := length_le_maxRank_of_isStrictRun hs_strict
      have hN1 : maxRank F + 1 ≤ N := le_max_left _ _
      have hs_loop : hasLoop s := by
        by_contra hno; dsimp only [hasLoop] at hno; push Not at hno
        have hcomp : s = w := compress_eq_self_of_no_loop hno
        rw [← hcomp] at hwlen; omega
      have hs_mem : s ∈ Sloop :=
        Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr ⟨hs_strict, hs_acc⟩, hs_loop⟩
      have hw_bound := wordWeight_le_of_compress_loop_bound wt (q := initState F) (w := w)
        (M := M s) fun q' hq' c hc ↦
          hM_ge s hs_mem c ((Set.Finite.mem_toFinset _).mpr ⟨q', hq', hc⟩)
      have h1 : (wordWeight wt w : ℤ) ≤
          (wordWeight wt s : ℤ) + ((n - s.length : ℕ) : ℤ) * (M s : ℤ) := by
        rw [← hwlen]; exact_mod_cast hw_bound
      rw [Nat.cast_sub (by omega : s.length ≤ n), sub_mul, mul_comm (n : ℤ)] at h1
      have hz_bound : (wordWeight wt w : ℤ) ≤ (M s : ℤ) * (n : ℤ) + b s := by dsimp only [b]; omega
      rcases lt_or_eq_of_le (hAmax s hs_mem) with hlt | heq
      · exact hz_bound.trans <| int_affine_upper_bound hlt <|
          (Finset.le_sup (f := fun t ↦ (b t - Bz).toNat) hs_mem).trans ((le_max_right _ _).trans hn)
      · have hb_le : b s ≤ Bz := hBmax s (Finset.mem_filter.mpr ⟨hs_mem, heq⟩)
        have : (M s : ℤ) * (n : ℤ) = (A : ℤ) * (n : ℤ) := by rw [heq]
        omega
    have hBz_nonneg : 0 ≤ Bz := by
      obtain ⟨wrep, -, hrun, -, hsub⟩ := exists_word_of_selfLoop wt hqB_mem hqB_loop N
      have hav_w := (avoids_iff_isAccepting_runDFA F wrep).mpr
        (by rw [runDFA_def, hrun]; exact hS_sB.2)
      have hub := hupper N le_rfl (List.replicate N cB) List.length_replicate
        (avoids_of_sublist hsub hav_w)
      rw [wordWeight_replicate, hcB_A] at hub; push_cast at hub
      rw [mul_comm (N : ℤ) (A : ℤ)] at hub; omega
    let B : ℕ := Bz.toNat
    have hB_cast : (B : ℤ) = Bz := Int.toNat_of_nonneg hBz_nonneg
    refine ⟨A, B, N, fun n hn ↦ ⟨?_, fun w hwlen hav ↦ by
      have hz := hupper n hn w hwlen hav; rw [← hB_cast] at hz; exact_mod_cast hz⟩⟩
    have := length_le_maxRank_of_isStrictRun hS_sB.1; have : maxRank F + 1 ≤ N := le_max_left _ _
    obtain ⟨w, hwlen, hrun, hwt, -⟩ := exists_word_of_selfLoop wt hqB_mem hqB_loop (n - sB.length)
    refine ⟨w, by omega,
      (avoids_iff_isAccepting_runDFA F w).mpr (by rw [runDFA_def, hrun]; exact hS_sB.2), ?_⟩
    have hw_int : (wordWeight wt w : ℤ) = (A : ℤ) * (n : ℤ) + (B : ℤ) := by
      rw [hwt, hcB_A, hB_cast]; dsimp only [Bz, b]; rw [hMB]
      have hcast : ((wordWeight wt sB + (n - sB.length) * A : ℕ) : ℤ) =
          (wordWeight wt sB : ℤ) + ((n : ℤ) - (sB.length : ℤ)) * (A : ℤ) := by
        push_cast [Nat.cast_sub (by omega : sB.length ≤ n)]; rfl
      rw [hcast, sub_mul, mul_comm (n : ℤ) (A : ℤ)]; omega
    exact_mod_cast hw_int
  · left
    refine ⟨maxRank F + 1, fun n hn w hwlen hav ↦ ?_⟩
    set s : List α := compress F (initState F) w
    have hs_strict : IsStrictRun F (initState F) s := isStrictRun_compress F (initState F) w
    have hs_acc : IsAccepting F (runDFA F s) := by
      rw [runDFA_def, runFrom_compress]; exact (avoids_iff_isAccepting_runDFA F w).mp hav
    have hno : ¬ hasLoop s := fun hl ↦
      hne ⟨s, Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr ⟨hs_strict, hs_acc⟩, hl⟩⟩
    dsimp only [hasLoop] at hno; push Not at hno
    have hcomp : s = w := compress_eq_self_of_no_loop hno
    have hs_len : s.length ≤ maxRank F := length_le_maxRank_of_isStrictRun hs_strict
    rw [← hcomp] at hwlen; omega

/-- Uniqueness of the eventual affine linear max-weight parameters `(A, B)`. -/
theorem linear_max_weight_unique {α : Type*} {P : List α → Prop} {wt : α → ℕ}
    {A₁ A₂ : ℕ} {B₁ B₂ : ℤ} {N₁ N₂ : ℕ}
    (h₁ : ∀ n ≥ N₁,
      (∃ w : List α, w.length = n ∧ P w ∧ (wordWeight wt w : ℤ) = A₁ * n + B₁) ∧
      (∀ w : List α, w.length = n → P w → (wordWeight wt w : ℤ) ≤ A₁ * n + B₁))
    (h₂ : ∀ n ≥ N₂,
      (∃ w : List α, w.length = n ∧ P w ∧ (wordWeight wt w : ℤ) = A₂ * n + B₂) ∧
      (∀ w : List α, w.length = n → P w → (wordWeight wt w : ℤ) ≤ A₂ * n + B₂)) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have heq : ∀ n ≥ max N₁ N₂, (A₁ : ℤ) * n + B₁ = (A₂ : ℤ) * n + B₂ := fun n hn ↦ by
    obtain ⟨⟨w₁, hl₁, hp₁, hw₁⟩, hub₁⟩ := h₁ n (le_trans (le_max_left _ _) hn)
    obtain ⟨⟨w₂, hl₂, hp₂, hw₂⟩, hub₂⟩ := h₂ n (le_trans (le_max_right _ _) hn)
    have := hw₁ ▸ hub₂ w₁ hl₁ hp₁; have := hw₂ ▸ hub₁ w₂ hl₂ hp₂; omega
  have e0 := heq (max N₁ N₂) le_rfl
  have e1 := heq (max N₁ N₂ + 1) (Nat.le_succ _)
  push_cast at e1; rw [mul_add, mul_add, mul_one, mul_one] at e1
  have hAn : A₁ = A₂ := by omega
  subst hAn; exact ⟨rfl, by omega⟩

/-- **Eventual linearity for upward-closed sets (`ℕ` form)**: either `U` contains all sufficiently
long words, or the maximum weight outside `U` equals `A * n + B` (`A, B : ℕ`). -/
theorem eventually_empty_or_linear_max_weight_nat {α : Type*} [Finite α] [Preorder α]
    {U : Set (List α)} (hU : ∀ u ∈ U, ∀ v, List.SublistForall₂ (· ≤ ·) u v → v ∈ U)
    (wt : α → ℕ) :
    (∃ N : ℕ, ∀ n ≥ N, ∀ w : List α, w.length = n → w ∈ U) ∨
      ∃ (A B N : ℕ), ∀ n ≥ N,
        (∃ w : List α, w.length = n ∧ w ∉ U ∧ wordWeight wt w = A * n + B) ∧
        (∀ w : List α, w.length = n → w ∉ U → wordWeight wt w ≤ A * n + B) := by
  obtain ⟨F, -, hF⟩ := List.exists_finset_basis_sublistForall₂ hU
  have hmem : ∀ w : List α, w ∉ U ↔ Avoids F w := fun w ↦ by rw [hF w, avoids_iff]; push Not; rfl
  rcases eventually_empty_or_linear_max_weight_avoids F wt with ⟨N, hN⟩ | ⟨A, B, N, hlin⟩
  · exact Or.inl ⟨N, fun n hn w hwlen ↦ by
      by_contra hnot; exact hN n hn w hwlen ((hmem w).mp hnot)⟩
  · refine Or.inr ⟨A, B, N, fun n hn ↦ ?_⟩
    obtain ⟨⟨w, hwlen, hav, hwt⟩, hub⟩ := hlin n hn
    exact ⟨⟨w, hwlen, (hmem w).mpr hav, hwt⟩, fun w' hl' hnot' ↦ hub w' hl' ((hmem w').mp hnot')⟩

/-- **Eventual linearity for upward-closed sets (`ℤ` form)**: either `U` contains all sufficiently
long words, or there exist `A : ℕ`, `B : ℤ`, `N : ℕ` such that for all `n ≥ N`, the maximum
weight `(wordWeight wt w : ℤ)` of length-`n` words `w ∉ U` is attained and equals `A * n + B`. -/
theorem eventually_empty_or_linear_max_weight {α : Type*} [Finite α] [Preorder α]
    {U : Set (List α)} (hU : ∀ u ∈ U, ∀ v, List.SublistForall₂ (· ≤ ·) u v → v ∈ U)
    (wt : α → ℕ) :
    (∃ N : ℕ, ∀ n ≥ N, ∀ w : List α, w.length = n → w ∈ U) ∨
      ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
        (∃ w : List α, w.length = n ∧ w ∉ U ∧ (wordWeight wt w : ℤ) = A * n + B) ∧
        (∀ w : List α, w.length = n → w ∉ U → (wordWeight wt w : ℤ) ≤ A * n + B) := by
  rcases eventually_empty_or_linear_max_weight_nat hU wt with h | ⟨A, B, N, hlin⟩
  · exact Or.inl h
  · refine Or.inr ⟨A, (B : ℤ), N, fun n hn ↦ ?_⟩
    have hc := cast_linear_nat (P := fun w : List α ↦ w.length = n ∧ w ∉ U)
      (wt := wordWeight wt) ⟨let ⟨w, hl, hnot, hwt⟩ := (hlin n hn).1; ⟨w, ⟨hl, hnot⟩, hwt⟩,
        fun w hw ↦ (hlin n hn).2 w hw.1 hw.2⟩
    exact ⟨let ⟨w, ⟨hl, hnot⟩, hwt⟩ := hc.1; ⟨w, hl, hnot, hwt⟩,
      fun w hl hnot ↦ hc.2 w ⟨hl, hnot⟩⟩

/-- Every eventual linear max-weight intercept `B : ℤ` for an upward-closed `U` is nonnegative. -/
theorem nonneg_intercept_of_upwardClosed {α : Type*} [Finite α] [Preorder α]
    {U : Set (List α)} (hU : ∀ u ∈ U, ∀ v, List.SublistForall₂ (· ≤ ·) u v → v ∈ U)
    {wt : α → ℕ} {A : ℕ} {B : ℤ} {N : ℕ}
    (h : ∀ n ≥ N,
      (∃ w : List α, w.length = n ∧ w ∉ U ∧ (wordWeight wt w : ℤ) = A * n + B) ∧
      (∀ w : List α, w.length = n → w ∉ U → (wordWeight wt w : ℤ) ≤ A * n + B)) :
    0 ≤ B := by
  rcases eventually_empty_or_linear_max_weight_nat hU wt with ⟨N₀, hN₀⟩ | ⟨A₀, B₀, N₀, hlin⟩
  · obtain ⟨⟨w, hwlen, hnot, -⟩, -⟩ := h (max N N₀) (le_max_left _ _)
    exact absurd (hN₀ (max N N₀) (le_max_right _ _) w hwlen) hnot
  · have hlinz : ∀ n ≥ N₀,
        (∃ w : List α, w.length = n ∧ w ∉ U ∧ (wordWeight wt w : ℤ) = A₀ * n + (B₀ : ℤ)) ∧
        (∀ w : List α, w.length = n → w ∉ U → (wordWeight wt w : ℤ) ≤ A₀ * n + (B₀ : ℤ)) := by
      intro n hn
      have hc := cast_linear_nat (P := fun w : List α ↦ w.length = n ∧ w ∉ U)
        (wt := wordWeight wt) ⟨let ⟨w, hl, hnot, hwt⟩ := (hlin n hn).1; ⟨w, ⟨hl, hnot⟩, hwt⟩,
          fun w hw ↦ (hlin n hn).2 w hw.1 hw.2⟩
      exact ⟨let ⟨w, ⟨hl, hnot⟩, hwt⟩ := hc.1; ⟨w, hl, hnot, hwt⟩,
        fun w hl hnot ↦ hc.2 w ⟨hl, hnot⟩⟩
    obtain ⟨-, hBeq⟩ := linear_max_weight_unique h hlinz
    rw [hBeq]; exact Int.natCast_nonneg B₀

end EventualLinearity

section OrderEmbeddingBridge

private def listOfFamily {α : Type*} (U : ∀ n : ℕ, Set (Fin n → α)) : Set (List α) :=
  { w : List α | ∃ (n : ℕ) (v : Fin n → α), v ∈ U n ∧ w = List.ofFn v }

private lemma ofFn_mem_listOfFamily_iff {α : Type*} {U : ∀ n : ℕ, Set (Fin n → α)}
    {n : ℕ} (v : Fin n → α) : List.ofFn v ∈ listOfFamily U ↔ v ∈ U n := by
  refine ⟨?_, fun hv ↦ ⟨n, v, hv, rfl⟩⟩
  rintro ⟨m, u, hu, hEq⟩
  have hmn : n = m := by simpa using congrArg List.length hEq
  subst hmn; rwa [List.ofFn_injective hEq]

private lemma listOfFamily_upwardClosed {α : Type*} [Preorder α] {U : ∀ n : ℕ, Set (Fin n → α)}
    (hU : ∀ {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (f : Fin m ↪o Fin n),
      u ∈ U m → (∀ i : Fin m, u i ≤ v (f i)) → v ∈ U n) :
    ∀ w₁ ∈ listOfFamily U, ∀ w₂, List.SublistForall₂ (· ≤ ·) w₁ w₂ → w₂ ∈ listOfFamily U := by
  rintro w₁ ⟨m, u, hu, rfl⟩ w₂ hsub
  let v : Fin w₂.length → α := fun i ↦ w₂[i.1]
  have hw₂ : List.ofFn v = w₂ := List.ofFn_getElem
  rw [← hw₂] at hsub ⊢
  obtain ⟨f, hf⟩ := List.sublistForall₂_ofFn_iff.mp hsub
  exact ⟨w₂.length, v, hU u v f hu hf, rfl⟩

variable {α : Type*} [Finite α] [Preorder α]

/-- Finite basis theorem for `OI`-upward-closed families `U : ∀ n : ℕ, Set (Fin n → α)`. -/
theorem exists_finset_basis_orderEmbedding {U : ∀ n : ℕ, Set (Fin n → α)}
    (hU : ∀ {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (f : Fin m ↪o Fin n),
      u ∈ U m → (∀ i : Fin m, u i ≤ v (f i)) → v ∈ U n) :
    ∃ F : Finset (Σ n : ℕ, Fin n → α),
      (∀ p ∈ F, p.2 ∈ U p.1) ∧
      ∀ (n : ℕ) (v : Fin n → α), v ∈ U n ↔
        ∃ p ∈ F, ∃ f : Fin p.1 ↪o Fin n, ∀ i : Fin p.1, p.2 i ≤ v (f i) := by
  classical
  obtain ⟨F, hFU, hgen⟩ := List.exists_finset_basis_sublistForall₂ (listOfFamily_upwardClosed hU)
  let toSigma : List α → (Σ n : ℕ, Fin n → α) := fun l ↦ ⟨l.length, fun i ↦ l[i.1]⟩
  refine ⟨F.image toSigma, ?_, ?_⟩
  · intro p hp; obtain ⟨l, hlF, rfl⟩ := Finset.mem_image.mp hp
    rw [← ofFn_mem_listOfFamily_iff]; simpa [toSigma, List.ofFn_getElem] using hFU hlF
  · intro n v; rw [← ofFn_mem_listOfFamily_iff, hgen (List.ofFn v)]
    refine ⟨?_, ?_⟩
    · rintro ⟨l, hlF, hsub⟩
      exact ⟨toSigma l, Finset.mem_image_of_mem toSigma hlF,
        List.sublistForall₂_ofFn_iff.mp (by simpa [toSigma, List.ofFn_getElem] using hsub)⟩
    · rintro ⟨p, hp, f, hf⟩; obtain ⟨l, hlF, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨l, hlF,
        by simpa [toSigma, List.ofFn_getElem] using List.sublistForall₂_ofFn_iff.mpr ⟨f, hf⟩⟩

/-- Eventual linear max-weight dichotomy for `OI`-upward-closed families (`ℕ` form). -/
theorem eventually_empty_or_linear_max_weight_orderEmbedding_nat {U : ∀ n : ℕ, Set (Fin n → α)}
    (hU : ∀ {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (f : Fin m ↪o Fin n),
      u ∈ U m → (∀ i : Fin m, u i ≤ v (f i)) → v ∈ U n) (wt : α → ℕ) :
    (∃ N : ℕ, ∀ n ≥ N, ∀ w : Fin n → α, w ∈ U n) ∨
      ∃ (A B N : ℕ), ∀ n ≥ N,
        (∃ w : Fin n → α, w ∉ U n ∧ ∑ i : Fin n, wt (w i) = A * n + B) ∧
        (∀ w : Fin n → α, w ∉ U n → ∑ i : Fin n, wt (w i) ≤ A * n + B) := by
  rcases eventually_empty_or_linear_max_weight_nat (listOfFamily_upwardClosed hU) wt with
    ⟨N, hN⟩ | ⟨A, B, N, hlin⟩
  · exact Or.inl ⟨N, fun n hn w ↦
      (ofFn_mem_listOfFamily_iff w).mp (hN n hn (List.ofFn w) List.length_ofFn)⟩
  · refine Or.inr ⟨A, B, N, fun n hn ↦ ?_⟩
    obtain ⟨⟨w, hwlen, hnot, hwt⟩, hub⟩ := hlin n hn
    have hEq : List.ofFn (fun i : Fin n ↦ w[i.1]'(by omega)) = w := by
      subst hwlen; exact List.ofFn_getElem
    refine ⟨⟨fun i : Fin n ↦ w[i.1]'(by omega),
      fun hmem ↦ hnot (hEq ▸ (ofFn_mem_listOfFamily_iff _).mpr hmem),
      by rw [← wordWeight_ofFn, hEq]; exact hwt⟩, ?_⟩
    intro v hv; rw [← wordWeight_ofFn]
    exact hub (List.ofFn v) List.length_ofFn (fun hm ↦ hv ((ofFn_mem_listOfFamily_iff v).mp hm))

/-- Eventual linear max-weight dichotomy for `OI`-upward-closed families (`ℤ` form). -/
theorem eventually_empty_or_linear_max_weight_orderEmbedding {U : ∀ n : ℕ, Set (Fin n → α)}
    (hU : ∀ {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (f : Fin m ↪o Fin n),
      u ∈ U m → (∀ i : Fin m, u i ≤ v (f i)) → v ∈ U n) (wt : α → ℕ) :
    (∃ N : ℕ, ∀ n ≥ N, ∀ w : Fin n → α, w ∈ U n) ∨
      ∃ (A : ℕ) (B : ℤ) (N : ℕ), ∀ n ≥ N,
        (∃ w : Fin n → α, w ∉ U n ∧ ((∑ i : Fin n, wt (w i) : ℕ) : ℤ) = A * n + B) ∧
        (∀ w : Fin n → α, w ∉ U n → ((∑ i : Fin n, wt (w i) : ℕ) : ℤ) ≤ A * n + B) := by
  rcases eventually_empty_or_linear_max_weight_orderEmbedding_nat hU wt with h | ⟨A, B, N, hlin⟩
  · exact Or.inl h
  · exact Or.inr ⟨A, (B : ℤ), N, fun n hn ↦ cast_linear_nat (hlin n hn)⟩

end OrderEmbeddingBridge

section Witnesses

/-- Empty-tail positive witness over `Fin 2`: the empty word avoids `{[(0 : Fin 2)]}`. -/
theorem avoids_fin2_singleton_zero_nil : Avoids ({[(0 : Fin 2)]} : Finset (List (Fin 2))) [] := by
  intro u hu hsub; simp only [Finset.mem_singleton] at hu; subst hu; cases hsub

/-- Empty-tail negative witness over `Fin 2`: every nonempty word contains an element `≥ 0`. -/
theorem not_avoids_fin2_singleton_zero_of_pos :
    ∀ n ≥ 1, ∀ w : List (Fin 2), w.length = n →
      ¬ Avoids ({[(0 : Fin 2)]} : Finset (List (Fin 2))) w := by
  intro n hn w hwlen hav
  cases w with
  | nil => simp at hwlen; omega
  | cons c w' =>
    exact hav [(0 : Fin 2)] (Finset.mem_singleton_self _)
      (List.SublistForall₂.cons (Fin.zero_le c) List.SublistForall₂.nil)

private lemma fin2_count_one_mul (w : List (Fin 2)) :
    wordWeight (fun x : Fin 2 ↦ if x = 0 then 1 else 3) w = w.length + 2 * w.count 1 := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rcases (by omega : c.1 = 0 ∨ c.1 = 1) with hc | hc
    · have hc0 : c = 0 := Fin.ext hc; subst hc0
      have hne : (0 : Fin 2) ≠ 1 := by decide
      simp [wordWeight_cons, hne, ih]; omega
    · have hc1 : c = 1 := Fin.ext hc; subst hc1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [wordWeight_cons, hne, ih]; omega

private lemma avoids_replicate_one_iff (k : ℕ) (w : List (Fin 2)) :
    Avoids ({List.replicate k (1 : Fin 2)} : Finset (List (Fin 2))) w ↔ w.count 1 < k := by
  have hiff : List.SublistForall₂ (· ≤ ·) (List.replicate k (1 : Fin 2)) w ↔ k ≤ w.count 1 := by
    rw [List.sublistForall₂_iff]
    refine ⟨?_, fun hk ↦ ⟨_, List.forall₂_refl _, List.replicate_sublist_iff.mpr hk⟩⟩
    rintro ⟨l, hl₁, hl₂⟩
    have hlen : l.length = k := by simpa using hl₁.length_eq.symm
    have hl : l = List.replicate k 1 := List.eq_replicate_iff.mpr
      ⟨hlen, fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hle := (List.forall₂_iff_get.mp hl₁).2 i (by simp; omega) hi
        simp only [List.get_eq_getElem, List.getElem_replicate] at hle
        exact le_antisymm (Fin.le_last _) hle⟩
    subst hl; exact List.replicate_sublist_iff.mp hl₂
  simp only [avoids_iff, Finset.mem_singleton, forall_eq, hiff, not_le]

/-- Linear witness with positive intercept `B = 2 > 0`: over `Fin 2`, forbidding `{[1, 1]}`
with weights `wt 0 = 1, wt 1 = 3` gives exact max weight `1 * n + 2` for every `n ≥ 1`. -/
theorem linear_witness_fin2_pos_intercept :
    let F : Finset (List (Fin 2)) := {[(1 : Fin 2), 1]}
    let wt : Fin 2 → ℕ := fun x ↦ if x = 0 then 1 else 3
    ∀ n ≥ 1,
      (∃ w : List (Fin 2), w.length = n ∧ Avoids F w ∧
        (wordWeight wt w : ℤ) = (1 : ℕ) * (n : ℤ) + 2) ∧
      (∀ w : List (Fin 2), w.length = n → Avoids F w →
        (wordWeight wt w : ℤ) ≤ (1 : ℕ) * (n : ℤ) + 2) := by
  intro F wt n hn
  have hF : F = {List.replicate 2 (1 : Fin 2)} := rfl
  refine ⟨⟨(1 : Fin 2) :: List.replicate (n - 1) 0, by simp; omega, ?_, ?_⟩, fun w hl hav ↦ ?_⟩
  · rw [hF, avoids_replicate_one_iff]; simp [List.count_replicate]
  · rw [fin2_count_one_mul]
    have hcnt : ((1 : Fin 2) :: List.replicate (n - 1) 0).count 1 = 1 := by
      simp [List.count_replicate]
    rw [hcnt, List.length_cons, List.length_replicate]; push_cast; omega
  · rw [hF, avoids_replicate_one_iff] at hav
    rw [fin2_count_one_mul, hl]; exact_mod_cast (by omega : n + 2 * w.count 1 ≤ 1 * n + 2)

/-- Linear witness with zero intercept `B = 0`: over `Fin 2`, forbidding `{[1]}` with weights
`wt 0 = 1, wt 1 = 3` gives exact max weight `1 * n + 0` for every `n : ℕ`. -/
theorem linear_witness_fin2_zero_intercept :
    let F : Finset (List (Fin 2)) := {[(1 : Fin 2)]}
    let wt : Fin 2 → ℕ := fun x ↦ if x = 0 then 1 else 3
    ∀ n : ℕ,
      (∃ w : List (Fin 2), w.length = n ∧ Avoids F w ∧
        (wordWeight wt w : ℤ) = (1 : ℕ) * (n : ℤ) + 0) ∧
      (∀ w : List (Fin 2), w.length = n → Avoids F w →
        (wordWeight wt w : ℤ) ≤ (1 : ℕ) * (n : ℤ) + 0) := by
  intro F wt n
  have hF : F = {List.replicate 1 (1 : Fin 2)} := rfl
  refine ⟨⟨List.replicate n (0 : Fin 2), List.length_replicate, ?_,
    by rw [wordWeight_replicate]; simp [wt]⟩, fun w hl hav ↦ ?_⟩
  · rw [hF, avoids_replicate_one_iff]; simp [List.count_replicate]
  · rw [hF, avoids_replicate_one_iff] at hav
    have hcnt : w.count 1 = 0 := by omega
    rw [fin2_count_one_mul, hl, hcnt]; simp

/-- Local negative-intercept witness over `Finset (Fin 2)` ordered by `⊆`: with `F = {[∅, {1}]}`,
`wt a = 2 * a.card`, `s = [∅]`, and self-loop `c = {0}`, the local affine intercept is `-2 < 0`
even though the global intercept is always nonnegative (`nonneg_intercept_of_upwardClosed`). -/
theorem exists_strictRun_neg_local_intercept :
    ∃ (F : Finset (List (Finset (Fin 2)))) (wt : Finset (Fin 2) → ℕ)
      (s : List (Finset (Fin 2))) (q' : State F) (c : Finset (Fin 2)),
      IsStrictRun F (initState F) s ∧ IsAccepting F (runDFA F s) ∧
      q' ∈ visitedStates F (initState F) s ∧ stepDFA F q' c = q' ∧
      (wordWeight wt s : ℤ) - (s.length : ℤ) * (wt c : ℤ) < 0 := by
  let p : List (Finset (Fin 2)) := [∅, {1}]
  let F : Finset (List (Finset (Fin 2))) := {p}
  let q₁ : State F := stepDFA F (initState F) ∅
  have hq₁ : (q₁ ⟨p, Finset.mem_singleton_self p⟩ : ℕ) = 1 :=
    nextPrefix_val_eq_succ_of_le (by simp [p]) (Finset.empty_subset _)
  refine ⟨F, fun a ↦ 2 * a.card, [∅], q₁, {0}, ?_, ?_, by simp [q₁], ?_, by simp [wordWeight]⟩
  · refine ⟨fun heq ↦ ?_, trivial⟩
    have : (q₁ ⟨p, Finset.mem_singleton_self p⟩ : ℕ) = 0 := by simp [q₁, heq]
    omega
  · intro u; obtain rfl : u = ⟨p, Finset.mem_singleton_self p⟩ :=
      Subtype.ext (Finset.mem_singleton.mp u.2)
    change (q₁ ⟨p, Finset.mem_singleton_self p⟩ : ℕ) < p.length; simp [hq₁, p]
  · rw [stepDFA_eq_self_iff]
    intro u hu; obtain rfl : u = ⟨p, Finset.mem_singleton_self p⟩ :=
      Subtype.ext (Finset.mem_singleton.mp u.2)
    have hget : p[(q₁ ⟨p, Finset.mem_singleton_self p⟩ : ℕ)]'(hu) = ({1} : Finset (Fin 2)) := by
      simp [hq₁, p]
    dsimp only; change ¬ p[(q₁ ⟨p, Finset.mem_singleton_self p⟩ : ℕ)]'(hu) ⊆ {0}
    rw [hget]; decide

end Witnesses

end SubwordAvoidance
