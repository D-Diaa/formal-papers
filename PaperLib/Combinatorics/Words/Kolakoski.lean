module

public import PaperLib.Combinatorics.Words.Balanced
public import PaperLib.Combinatorics.Words.BlockSubstitution
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.Smirnov

import Mathlib.Tactic.Ring

/-!
# Directed Run-Length Sequences, Oldenburger–Kolakoski Sequences, and Letter Densities

This module develops finite and infinite directed run-length sequences $\mathcal{O}_T$,
generalized Oldenburger–Kolakoski sequences $\mathcal{O}_{a,b}$, finite-prefix empirical letter
counts and densities bridged to `InfiniteWord.HasLetterDensity`
(`PaperLib.Combinatorics.Words.Balanced`), and the canonical open conjectures of Keane (1991)
and Boisson–Jamet–Marcovici (2023):

1. **Finite directed run-length words (`List.directedWord`)**:
   iteratively reading the $k$-th entry of the partially constructed word to determine the length
   of the $k$-th constant run of letter $T_k$, together with prefix monotonicity, length bounds,
   alphabet containment, `List.expandRuns` representation, `List.collapse` recovery, and
   `List.runLengths` prefix self-similarity.
2. **Infinite directed sequences and generalized Oldenburger–Kolakoski sequences
   (`InfiniteWord.directedSeq`, `InfiniteWord.generalizedKolakoski`,
   `InfiniteWord.oldenburgerKolakoski`)**:
   projective limit of finite directed words, stream-concatenation fixed-point property via
   `InfiniteWord.ConcatStreamsTo`, run-length invariance on prefix sums, and exact initial prefixes
   of $\mathcal{O}_{1,2}$ and $\mathcal{O}_{1,3}$.
3. **Empirical prefix letter densities and periodicity (`InfiniteWord.letterCount`,
   `InfiniteWord.prefixLetterDensity`)**:
   bridge to `InfiniteWord.letterSliceCount`, `InfiniteWord.HasLetterDensity`, and
   `InfiniteWord.wordFrequency`, unit-interval bounds, and rationality of asymptotic letter
   densities for eventually periodic and strictly periodic infinite words.
4. **Open conjectures (`InfiniteWord.KeaneKolakoskiConjecture`,
   `InfiniteWord.PeriodicDirectedDensityConjecture`)**:
   canonical predicate definitions and the reduction showing that the periodic directed-density
   conjecture of Boisson, Jamet, and Marcovici implies Keane's $1/2$-density conjecture for the
   classical Oldenburger–Kolakoski sequence.

## Main declarations

* `List.directedWord`, `List.directedWord_def`, `List.directedWord_nil`,
  `List.directedWord_singleton`, `List.directedWord_append_singleton`,
  `List.directedWord_prefix_append`, `List.directedWord_prefix_of_prefix`,
  `List.length_le_length_directedWord`, `List.one_le_of_mem_directedWord`,
  `List.mem_directedWord_subset`, `List.length_directedWord_le_sum`,
  `List.length_directedWord_append_singleton`, `List.collapse_directedWord`,
  `List.runLengths_directedWord`.
* `InfiniteWord.directedSeq`, `InfiniteWord.directedSeq_def`,
  `InfiniteWord.directedSeq_eq_getElem`, `InfiniteWord.infPrefix_directedSeq_length_directedWord`,
  `InfiniteWord.directedWord_infPrefix_eq_flatMap`, `InfiniteWord.concatStreamsTo_directedSeq`,
  `InfiniteWord.length_directedWord_infPrefix_eq_sum`,
  `InfiniteWord.sum_directedWord_infPrefix_eq_length`, `InfiniteWord.mem_range_directedSeq`,
  `InfiniteWord.directedSeq_congr_infPrefix`.
* `InfiniteWord.altSeq`, `InfiniteWord.generalizedKolakoski`, `InfiniteWord.oldenburgerKolakoski`,
  `InfiniteWord.runLengths_infPrefix_generalizedKolakoski`,
  `InfiniteWord.oldenburgerKolakoski_prefix_fifteen`,
  `InfiniteWord.generalizedKolakoski_one_three_prefix_fourteen`.
* `InfiniteWord.letterCount`, `InfiniteWord.letterCount_eq_letterSliceCount`,
  `InfiniteWord.prefixLetterDensity`, `InfiniteWord.prefixLetterDensity_eq_div_letterSliceCount`,
  `InfiniteWord.prefixLetterDensity_eq_wordFrequency`, `InfiniteWord.prefixLetterDensity_nonneg`,
  `InfiniteWord.prefixLetterDensity_le_one`,
  `InfiniteWord.hasLetterDensity_iff_tendsto_prefixLetterDensity`,
  `InfiniteWord.HasLetterDensity.rational_of_isEventuallyPeriodicOneSided`,
  `InfiniteWord.HasLetterDensity.rational_of_isPeriodicOneSided`,
  `InfiniteWord.isPeriodicOneSided_const`, `InfiniteWord.directedSeq_const_one`,
  `InfiniteWord.hasLetterDensity_const_eq_one`,
  `InfiniteWord.hasLetterDensity_directedSeq_const_one`,
  `InfiniteWord.letterCount_one_eq_two_mul_sub_sum`.
* `InfiniteWord.KeaneKolakoskiConjecture`, `InfiniteWord.PeriodicDirectedDensityConjecture`,
  `InfiniteWord.keaneKolakoskiConjecture_of_periodicDirectedDensityConjecture`.
-/

@[expose] public section

namespace List

section DirectedWord

private def directedStep (state : ℕ × List ℕ) (x : ℕ) : ℕ × List ℕ :=
  let k := state.1
  let acc := state.2
  let len := (acc ++ [x]).getD k x
  (k + 1, acc ++ List.replicate len x)

/-- The finite directed run-length word $\mathcal{O}_t$ associated with a finite sequence of
run letters `t : List ℕ`, where the `k`-th run of letter `t[k]` has length determined by the
`k`-th letter of the word constructed so far (defaulting to `t[k]` when `k` reaches the current
length). -/
def directedWord (t : List ℕ) : List ℕ :=
  (t.foldl
    (fun state x ↦
      (state.1 + 1, state.2 ++ replicate ((state.2 ++ [x]).getD state.1 x) x))
    (0, [])).2

private lemma directedWord_eq_foldl (t : List ℕ) :
    directedWord t = (t.foldl directedStep (0, [])).2 :=
  rfl

/-- Definitional unfolding of `List.directedWord`. -/
theorem directedWord_def (t : List ℕ) :
    directedWord t =
      (t.foldl
        (fun state x ↦
          (state.1 + 1, state.2 ++ replicate ((state.2 ++ [x]).getD state.1 x) x))
        (0, [])).2 :=
  rfl

@[simp, grind =]
theorem directedWord_nil : directedWord [] = [] := rfl

@[simp, grind =]
theorem directedWord_singleton (a : ℕ) : directedWord [a] = replicate a a := by
  simp [directedWord]

private lemma foldl_directedStep_fst (t : List ℕ) (k : ℕ) (acc : List ℕ) :
    (t.foldl directedStep (k, acc)).1 = k + t.length := by
  induction t generalizing k acc with
  | nil => simp
  | cons x xs ih =>
    simp only [foldl_cons, directedStep, length_cons]
    rw [ih]
    omega

/-- Appending a single letter `a` to `t` extends `directedWord t` by a constant run of `a`s of
length `(directedWord t ++ [a]).getD t.length a`. -/
theorem directedWord_append_singleton (t : List ℕ) (a : ℕ) :
    directedWord (t ++ [a]) =
      directedWord t ++ replicate ((directedWord t ++ [a]).getD t.length a) a := by
  rw [directedWord_eq_foldl, directedWord_eq_foldl, foldl_append, foldl_cons, foldl_nil]
  have hfst : (t.foldl directedStep (0, [])).1 = t.length := by
    simpa only [zero_add] using foldl_directedStep_fst t 0 []
  rcases hstate : t.foldl directedStep (0, []) with ⟨k, acc⟩
  rw [hstate] at hfst
  dsimp only at hfst
  subst hfst
  rfl

/-- Appending any suffix `u` to `t` yields a word having `directedWord t` as a prefix. -/
theorem directedWord_prefix_append (t u : List ℕ) :
    directedWord t <+: directedWord (t ++ u) := by
  induction u generalizing t with
  | nil => simp
  | cons x xs ih =>
    rw [← singleton_append, ← append_assoc]
    have h1 : directedWord t <+: directedWord (t ++ [x]) := by
      rw [directedWord_append_singleton]
      exact prefix_append _ _
    exact h1.trans (ih (t ++ [x]))

/-- Monotonicity of `List.directedWord` with respect to the prefix order. -/
theorem directedWord_prefix_of_prefix {t₁ t₂ : List ℕ} (h : t₁ <+: t₂) :
    directedWord t₁ <+: directedWord t₂ := by
  rcases h with ⟨u, rfl⟩
  exact directedWord_prefix_append t₁ u

private lemma foldl_directedStep_inv (t : List ℕ) (k : ℕ) (acc : List ℕ)
    (hk : k ≤ acc.length) (hacc : ∀ x ∈ acc, 1 ≤ x) (ht : ∀ a ∈ t, 1 ≤ a) :
    (t.foldl directedStep (k, acc)).1 ≤ (t.foldl directedStep (k, acc)).2.length ∧
      (∀ x ∈ (t.foldl directedStep (k, acc)).2, 1 ≤ x) ∧
      (∀ x ∈ (t.foldl directedStep (k, acc)).2, x ∈ acc ∨ x ∈ t) := by
  induction t generalizing k acc with
  | nil => exact ⟨hk, hacc, fun _ hx ↦ Or.inl hx⟩
  | cons a t' ih =>
    simp only [foldl_cons]
    have ha : 1 ≤ a := ht a mem_cons_self
    have ht' : ∀ x ∈ t', 1 ≤ x := fun x hx ↦ ht x (mem_cons_of_mem a hx)
    let len := (acc ++ [a]).getD k a
    have hlt : k < (acc ++ [a]).length := by
      simp only [length_append, length_cons, length_nil]; omega
    have hlen_eq : len = (acc ++ [a])[k]'hlt := getD_eq_getElem (acc ++ [a]) a hlt
    have hlen : 1 ≤ len := by
      rw [hlen_eq]
      rcases mem_append.mp (getElem_mem hlt) with hx | hx
      · exact hacc _ hx
      · simp only [mem_singleton] at hx; omega
    have hk' : k + 1 ≤ (acc ++ replicate len a).length := by
      simp only [length_append, length_replicate]; omega
    have hacc' : ∀ x ∈ acc ++ replicate len a, 1 ≤ x := fun x hx ↦ by
      rcases mem_append.mp hx with hx | hx
      · exact hacc x hx
      · rw [eq_of_mem_replicate hx]; exact ha
    have ih' := ih (k + 1) (acc ++ replicate len a) hk' hacc' ht'
    refine ⟨ih'.1, ih'.2.1, fun x hx ↦ ?_⟩
    rcases ih'.2.2 x hx with hx' | hx'
    · rcases mem_append.mp hx' with hx'' | hx''
      · exact Or.inl hx''
      · exact Or.inr (by rw [eq_of_mem_replicate hx'']; exact mem_cons_self)
    · exact Or.inr (mem_cons_of_mem a hx')

/-- When every entry of `t` is at least `1`, `t.length ≤ (directedWord t).length`. -/
theorem length_le_length_directedWord {t : List ℕ} (ht : ∀ a ∈ t, 1 ≤ a) :
    t.length ≤ (directedWord t).length := by
  have hinv := foldl_directedStep_inv t 0 [] (by simp) (fun _ h ↦ by simp at h) ht
  have hfst : (t.foldl directedStep (0, [])).1 = t.length := by
    simpa only [zero_add] using foldl_directedStep_fst t 0 []
  rw [directedWord_eq_foldl, ← hfst]
  exact hinv.1

/-- When every entry of `t` is at least `1`, every entry of `directedWord t` is at least `1`. -/
theorem one_le_of_mem_directedWord {t : List ℕ} (ht : ∀ a ∈ t, 1 ≤ a) {x : ℕ}
    (hx : x ∈ directedWord t) : 1 ≤ x := by
  rw [directedWord_eq_foldl] at hx
  exact (foldl_directedStep_inv t 0 [] (by simp) (fun _ h ↦ by simp at h) ht).2.1 x hx

/-- Every letter appearing in `directedWord t` already appears in `t`. -/
theorem mem_directedWord_subset {t : List ℕ} (ht : ∀ a ∈ t, 1 ≤ a) {x : ℕ}
    (hx : x ∈ directedWord t) : x ∈ t := by
  rw [directedWord_eq_foldl] at hx
  rcases (foldl_directedStep_inv t 0 [] (by simp) (fun _ h ↦ by simp at h) ht).2.2 x hx with
    h | h
  · simp at h
  · exact h

/-- The length of `directedWord t` is at most the sum of its entries when `∀ a ∈ t, 1 ≤ a`. -/
theorem length_directedWord_le_sum {t : List ℕ} (ht : ∀ a ∈ t, 1 ≤ a) :
    (directedWord t).length ≤ (directedWord t).sum :=
  length_le_sum_of_one_le (directedWord t) (fun _ hx ↦ one_le_of_mem_directedWord ht hx)

/-- Length recurrence for `directedWord (t ++ [a])` when `∀ a ∈ t, 1 ≤ a`. -/
theorem length_directedWord_append_singleton {t : List ℕ} (ht : ∀ a ∈ t, 1 ≤ a) (a : ℕ) :
    (directedWord (t ++ [a])).length =
      (directedWord t).length +
        (directedWord t ++ [a])[t.length]'(by
          have := length_le_length_directedWord ht; simp; omega) := by
  have hlt : t.length < (directedWord t ++ [a]).length := by
    have := length_le_length_directedWord ht; simp; omega
  rw [directedWord_append_singleton, length_append, length_replicate,
    getD_eq_getElem (directedWord t ++ [a]) a hlt]

private lemma expandRuns_append_singleton {α : Type*} (t : List α) (a : α)
    (ρ : Fin (t ++ [a]).length → ℕ) :
    expandRuns (t ++ [a]) ρ =
      expandRuns t (fun i : Fin t.length ↦ ρ (i.castSucc.cast (by simp))) ++
        replicate (ρ ⟨t.length, by simp⟩) a := by
  rw [expandRuns_def, expandRuns_def]
  have hlen : (t ++ [a]).length = t.length + 1 := by simp
  rw [show finRange (t ++ [a]).length =
      (finRange t.length).map (fun i : Fin t.length ↦ i.castSucc.cast hlen.symm) ++
        [⟨t.length, by omega⟩] from by
    refine ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
    simp only [length_finRange, hlen] at hj₁
    rw [getElem_append]
    split_ifs with hj
    · rw [length_map, length_finRange] at hj
      rw [getElem_map, getElem_finRange, getElem_finRange]
      ext; simp
    · rw [length_map, length_finRange] at hj
      have hj_eq : j = t.length := by omega
      subst hj_eq
      simp]
  rw [flatMap_append, flatMap_map, flatMap_singleton]
  congr 1
  · congr 1
    funext i
    congr 1
    exact getElem_append_left i.isLt
  · simp

private lemma directedWord_eq_expandRuns {t : List ℕ} (ht : ∀ a ∈ t, 1 ≤ a) :
    directedWord t =
      expandRuns t (fun i : Fin t.length ↦
        (directedWord t)[i.1]'(lt_of_lt_of_le i.isLt (length_le_length_directedWord ht))) := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t₀ a ih =>
    have ht₀ : ∀ x ∈ t₀, 1 ≤ x := fun x hx ↦ ht x (mem_append_left [a] hx)
    have ha : 1 ≤ a := ht a (mem_append_right t₀ mem_cons_self)
    have hlen₀ : t₀.length ≤ (directedWord t₀).length := length_le_length_directedWord ht₀
    have hlt_app : t₀.length < (directedWord t₀ ++ [a]).length := by simp; omega
    let len := (directedWord t₀ ++ [a]).getD t₀.length a
    have hlen_eq : len = (directedWord t₀ ++ [a])[t₀.length]'hlt_app :=
      getD_eq_getElem (directedWord t₀ ++ [a]) a hlt_app
    have hlen_pos : 1 ≤ len := by
      rw [hlen_eq]
      rcases mem_append.mp (getElem_mem hlt_app) with hx | hx
      · exact one_le_of_mem_directedWord ht₀ hx
      · simp only [mem_singleton] at hx; omega
    have happ : directedWord (t₀ ++ [a]) = directedWord t₀ ++ replicate len a :=
      directedWord_append_singleton t₀ a
    have hlast : (directedWord (t₀ ++ [a]))[t₀.length]'(by
        rw [happ, length_append, length_replicate]; omega) = len := by
      simp only [happ]
      by_cases hlt : t₀.length < (directedWord t₀).length
      · rw [getElem_append_left hlt, hlen_eq, getElem_append_left hlt]
      · have heq : t₀.length = (directedWord t₀).length := by omega
        simp [heq, hlen_eq]
    rw [expandRuns_append_singleton]
    have hexp_eq :
        expandRuns t₀ (fun i : Fin t₀.length ↦
          (directedWord (t₀ ++ [a]))[(i.castSucc.cast (by simp)).1]'(lt_of_lt_of_le
            (i.castSucc.cast (by simp)).isLt (length_le_length_directedWord ht))) =
        expandRuns t₀ (fun i : Fin t₀.length ↦
          (directedWord t₀)[i.1]'(lt_of_lt_of_le i.isLt hlen₀)) := by
      congr 1
      funext i
      exact ((directedWord_prefix_append t₀ [a]).getElem
        (lt_of_lt_of_le i.isLt hlen₀)).symm
    rw [hexp_eq, ← ih ht₀]
    calc
      directedWord (t₀ ++ [a]) = directedWord t₀ ++ replicate len a := happ
      _ = directedWord t₀ ++ replicate ((directedWord (t₀ ++ [a]))[t₀.length]'_) a := by
        rw [hlast]

/-- Collapsing consecutive duplicates in `directedWord t` recovers `t` whenever `∀ a ∈ t, 1 ≤ a`
and adjacent entries of `t` are distinct. -/
theorem collapse_directedWord {t : List ℕ} (ht : ∀ a ∈ t, 1 ≤ a) (hc : t.IsChain (· ≠ ·)) :
    (directedWord t).collapse = t := by
  rw [directedWord_eq_expandRuns ht]
  exact collapse_expandRuns hc fun i ↦ one_le_of_mem_directedWord ht (getElem_mem _)

/-- The run-length list of `directedWord t` equals the prefix of `directedWord t` of length
`t.length` whenever `∀ a ∈ t, 1 ≤ a` and adjacent entries of `t` are distinct. -/
theorem runLengths_directedWord {t : List ℕ} (ht : ∀ a ∈ t, 1 ≤ a) (hc : t.IsChain (· ≠ ·)) :
    (directedWord t).runLengths = (directedWord t).take t.length := by
  have hlen : t.length ≤ (directedWord t).length := length_le_length_directedWord ht
  have hexp :
      (directedWord t).runLengths =
        ofFn (fun i : Fin t.length ↦ (directedWord t)[i.1]'(lt_of_lt_of_le i.isLt hlen)) := by
    conv_lhs => rw [directedWord_eq_expandRuns ht]
    exact runLengths_expandRuns hc fun i ↦ one_le_of_mem_directedWord ht (getElem_mem _)
  rw [hexp]
  refine ext_getElem (by simp [Nat.min_eq_left hlen]) fun j hj₁ hj₂ ↦ ?_
  simp only [length_ofFn] at hj₁
  simp

end DirectedWord

end List

namespace InfiniteWord

section DirectedSequence

private lemma sum_map_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- The infinite directed run-length sequence $\mathcal{O}_T : \mathbb{N} \to \mathbb{N}$
associated with `T : ℕ → ℕ`, defined at index `n` as the `n`-th entry of
`List.directedWord (List.infPrefix T (n + 1))`. -/
def directedSeq (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  (List.directedWord (List.infPrefix T (n + 1))).getD n 1

/-- Definitional unfolding of `InfiniteWord.directedSeq`. -/
theorem directedSeq_def (T : ℕ → ℕ) (n : ℕ) :
    directedSeq T n = (List.directedWord (List.infPrefix T (n + 1))).getD n 1 := rfl

/-- For `n < m`, `directedSeq T n` agrees with the `n`-th entry of
`List.directedWord (List.infPrefix T m)`. -/
theorem directedSeq_eq_getElem {T : ℕ → ℕ} (hT : ∀ i, 1 ≤ T i) {m n : ℕ} (hnm : n < m) :
    directedSeq T n =
      (List.directedWord (List.infPrefix T m))[n]'(by
        have := List.length_le_length_directedWord (t := List.infPrefix T m)
          (fun a ha ↦ by obtain ⟨i, _, rfl⟩ := List.mem_infPrefix.mp ha; exact hT i)
        simp only [List.length_infPrefix] at this
        omega) := by
  have hlt1 : n < (List.directedWord (List.infPrefix T (n + 1))).length := by
    have := List.length_le_length_directedWord (t := List.infPrefix T (n + 1))
      (fun a ha ↦ by obtain ⟨i, _, rfl⟩ := List.mem_infPrefix.mp ha; exact hT i)
    simp only [List.length_infPrefix] at this
    omega
  have hpref : List.directedWord (List.infPrefix T (n + 1)) <+:
      List.directedWord (List.infPrefix T m) :=
    List.directedWord_prefix_of_prefix (List.infPrefix_prefix_of_le (by omega))
  rw [directedSeq_def, List.getD_eq_getElem _ _ hlt1]
  exact hpref.getElem hlt1

/-- Every finite directed word `List.directedWord (List.infPrefix T m)` is a prefix of
`directedSeq T`. -/
theorem infPrefix_directedSeq_length_directedWord {T : ℕ → ℕ} (hT : ∀ i, 1 ≤ T i) (m : ℕ) :
    List.infPrefix (directedSeq T) (List.directedWord (List.infPrefix T m)).length =
      List.directedWord (List.infPrefix T m) := by
  refine List.ext_getElem (by simp) fun n hn₁ hn₂ ↦ ?_
  rw [List.length_infPrefix] at hn₁
  rw [List.getElem_infPrefix, directedSeq_eq_getElem hT (m := max m (n + 1)) (by omega)]
  have hpref : List.directedWord (List.infPrefix T m) <+:
      List.directedWord (List.infPrefix T (max m (n + 1))) :=
    List.directedWord_prefix_of_prefix (List.infPrefix_prefix_of_le (le_max_left m (n + 1)))
  exact (hpref.getElem hn₂).symm

/-- Block-concatenation decomposition of `List.directedWord (List.infPrefix T m)`. -/
theorem directedWord_infPrefix_eq_flatMap {T : ℕ → ℕ} (hT : ∀ i, 1 ≤ T i) (m : ℕ) :
    List.directedWord (List.infPrefix T m) =
      (List.range m).flatMap (fun i ↦ List.replicate (directedSeq T i) (T i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hseq_eq :
        directedSeq T m =
          (List.directedWord (List.infPrefix T m) ++ [T m]).getD m (T m) := by
      set w := List.directedWord (List.infPrefix T m)
      have hmw : m ≤ w.length := by
        simpa only [List.length_infPrefix] using
          List.length_le_length_directedWord (t := List.infPrefix T m)
            (fun a ha ↦ by obtain ⟨i, _, rfl⟩ := List.mem_infPrefix.mp ha; exact hT i)
      have hlt : m < (w ++ [T m]).length := by simp; omega
      set len := (w ++ [T m]).getD m (T m)
      have hlen_eq : len = (w ++ [T m])[m]'hlt := List.getD_eq_getElem (w ++ [T m]) (T m) hlt
      have hlen_pos : 1 ≤ len := by
        rw [hlen_eq]
        rcases List.mem_append.mp (List.getElem_mem hlt) with hx | hx
        · exact List.one_le_of_mem_directedWord
            (fun a ha ↦ by obtain ⟨i, _, rfl⟩ := List.mem_infPrefix.mp ha; exact hT i) hx
        · simp only [List.mem_singleton] at hx; rw [hx]; exact hT m
      have hseq : directedSeq T m = (w ++ List.replicate len (T m)).getD m 1 := by
        rw [directedSeq_def, List.infPrefix_succ, List.directedWord_append_singleton,
          List.length_infPrefix]
      have hlt' : m < (w ++ List.replicate len (T m)).length := by
        simp only [List.length_append, List.length_replicate]; omega
      rw [hseq, List.getD_eq_getElem _ _ hlt']
      by_cases hm : m < w.length
      · rw [List.getElem_append_left hm, hlen_eq, List.getElem_append_left hm]
      · have heq : m = w.length := by omega
        simp [heq, hlen_eq]
    rw [List.infPrefix_succ, List.directedWord_append_singleton, List.length_infPrefix, ← hseq_eq,
      ih, List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma one_le_directedSeq {T : ℕ → ℕ} (hT : ∀ i, 1 ≤ T i) (n : ℕ) :
    1 ≤ directedSeq T n := by
  rw [directedSeq_eq_getElem hT (m := n + 1) (Nat.lt_succ_self n)]
  exact List.one_le_of_mem_directedWord
    (fun a ha ↦ by obtain ⟨i, _, rfl⟩ := List.mem_infPrefix.mp ha; exact hT i)
    (List.getElem_mem _)

/-- `directedSeq T` is the infinite block concatenation of
`i ↦ List.replicate (directedSeq T i) (T i)`. -/
theorem concatStreamsTo_directedSeq {T : ℕ → ℕ} (hT : ∀ i, 1 ≤ T i) :
    ConcatStreamsTo (fun i ↦ List.replicate (directedSeq T i) (T i)) (directedSeq T) := by
  refine (concatStreamsTo_iff_of_ne_nil fun m ↦ ?_).mpr fun M ↦ ?_
  · have hpos := one_le_directedSeq hT m
    exact List.ne_nil_of_length_pos (by simp; omega)
  · rw [← directedWord_infPrefix_eq_flatMap hT M]
    exact infPrefix_directedSeq_length_directedWord hT M

/-- The length of `List.directedWord (List.infPrefix T m)` equals
`∑ i ∈ Finset.range m, directedSeq T i`. -/
theorem length_directedWord_infPrefix_eq_sum {T : ℕ → ℕ} (hT : ∀ i, 1 ≤ T i) (m : ℕ) :
    (List.directedWord (List.infPrefix T m)).length = ∑ i ∈ Finset.range m, directedSeq T i := by
  rw [directedWord_infPrefix_eq_flatMap hT m, List.length_flatMap]
  simp_rw [List.length_replicate]
  exact sum_map_range (directedSeq T) m

/-- Self-referential length-sum identity for finite prefixes of `directedSeq T`. -/
theorem sum_directedWord_infPrefix_eq_length {T : ℕ → ℕ} (hT : ∀ i, 1 ≤ T i) (m : ℕ) :
    (List.directedWord (List.infPrefix T m)).sum =
      (List.directedWord
        (List.infPrefix T (List.directedWord (List.infPrefix T m)).length)).length := by
  set N := (List.directedWord (List.infPrefix T m)).length
  rw [length_directedWord_infPrefix_eq_sum hT N, ← infPrefix_directedSeq_length_directedWord hT m,
    List.infPrefix_def]
  exact sum_map_range (directedSeq T) N

/-- Every value `directedSeq T n` occurs among `T 0, ..., T n`. -/
theorem mem_range_directedSeq {T : ℕ → ℕ} (hT : ∀ i, 1 ≤ T i) (n : ℕ) :
    ∃ i ≤ n, directedSeq T n = T i := by
  have ht : ∀ a ∈ List.infPrefix T (n + 1), 1 ≤ a := fun a ha ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_infPrefix.mp ha
    exact hT i
  have hlt : n < (List.directedWord (List.infPrefix T (n + 1))).length := by
    have := List.length_le_length_directedWord ht
    simp only [List.length_infPrefix] at this
    omega
  rw [directedSeq_eq_getElem hT (m := n + 1) (Nat.lt_succ_self n)]
  have hmem := List.mem_directedWord_subset ht (List.getElem_mem hlt)
  obtain ⟨i, hi, heq⟩ := List.mem_infPrefix.mp hmem
  exact ⟨i, Nat.lt_succ_iff.mp hi, heq.symm⟩

/-- Prefix congruence: `directedSeq T n` depends only on `List.infPrefix T (n + 1)`. -/
theorem directedSeq_congr_infPrefix {T₁ T₂ : ℕ → ℕ} (n : ℕ)
    (h : List.infPrefix T₁ (n + 1) = List.infPrefix T₂ (n + 1)) :
    directedSeq T₁ n = directedSeq T₂ n := by
  simp only [directedSeq, h]

end DirectedSequence

section GeneralizedKolakoski

/-- The period-`2` alternating sequence `a, b, a, b, ...` on `ℕ`. -/
def altSeq (a b : ℕ) (i : ℕ) : ℕ := if i % 2 = 0 then a else b

/-- Definitional unfolding of `InfiniteWord.altSeq`. -/
theorem altSeq_def (a b : ℕ) (i : ℕ) : altSeq a b i = if i % 2 = 0 then a else b := rfl

@[simp, grind =]
theorem altSeq_apply (a b i : ℕ) : altSeq a b i = if i % 2 = 0 then a else b := rfl

/-- The generalized Oldenburger–Kolakoski sequence $\mathcal{O}_{a,b}$ generated by alternating
runs of `a` and `b`. -/
def generalizedKolakoski (a b : ℕ) : ℕ → ℕ := directedSeq (altSeq a b)

/-- Definitional unfolding of `InfiniteWord.generalizedKolakoski`. -/
theorem generalizedKolakoski_def (a b : ℕ) :
    generalizedKolakoski a b = directedSeq (altSeq a b) := rfl

@[simp, grind =]
theorem generalizedKolakoski_apply (a b i : ℕ) :
    generalizedKolakoski a b i = directedSeq (altSeq a b) i := rfl

/-- The classical Oldenburger–Kolakoski sequence
$\mathcal{O}_{1,2} = 1, 2, 2, 1, 1, 2, 1, \dots$. -/
def oldenburgerKolakoski : ℕ → ℕ := generalizedKolakoski 1 2

/-- Definitional unfolding of `InfiniteWord.oldenburgerKolakoski`. -/
theorem oldenburgerKolakoski_def : oldenburgerKolakoski = generalizedKolakoski 1 2 := rfl

@[simp, grind =]
theorem oldenburgerKolakoski_apply (i : ℕ) :
    oldenburgerKolakoski i = generalizedKolakoski 1 2 i := rfl

private lemma one_le_altSeq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (i : ℕ) :
    1 ≤ altSeq a b i := by
  dsimp [altSeq]
  split_ifs <;> assumption

private lemma isChain_ne_infPrefix_altSeq {a b : ℕ} (hab : a ≠ b) (m : ℕ) :
    (List.infPrefix (altSeq a b) m).IsChain (· ≠ ·) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_infPrefix] at hi
  rw [List.getElem_infPrefix, List.getElem_infPrefix]
  dsimp [altSeq]
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · have hsucc : (i + 1) % 2 = 1 := by omega
    simp [h0, hsucc, hab]
  · have hsucc : (i + 1) % 2 = 0 := by omega
    simp [h1, hsucc, hab.symm]

/-- Self-describing run-length property on prefix sums of `generalizedKolakoski a b` for `a ≠ b`
and `1 ≤ a, b`. -/
theorem runLengths_infPrefix_generalizedKolakoski {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ≠ b) (m : ℕ) :
    (List.infPrefix (generalizedKolakoski a b)
      (∑ i ∈ Finset.range m, generalizedKolakoski a b i)).runLengths =
      List.infPrefix (generalizedKolakoski a b) m := by
  have hT : ∀ i, 1 ≤ altSeq a b i := one_le_altSeq ha hb
  have ht : ∀ x ∈ List.infPrefix (altSeq a b) m, 1 ≤ x := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_infPrefix.mp hx
    exact hT i
  have hc : (List.infPrefix (altSeq a b) m).IsChain (· ≠ ·) := isChain_ne_infPrefix_altSeq hab m
  have hlen_sum :
      (List.directedWord (List.infPrefix (altSeq a b) m)).length =
        ∑ i ∈ Finset.range m, generalizedKolakoski a b i :=
    length_directedWord_infPrefix_eq_sum hT m
  have hpref_w :
      List.infPrefix (generalizedKolakoski a b)
          (∑ i ∈ Finset.range m, generalizedKolakoski a b i) =
        List.directedWord (List.infPrefix (altSeq a b) m) := by
    rw [← hlen_sum]
    exact infPrefix_directedSeq_length_directedWord hT m
  have hle_m : m ≤ (List.directedWord (List.infPrefix (altSeq a b) m)).length := by
    simpa only [List.length_infPrefix] using List.length_le_length_directedWord ht
  rw [hpref_w, List.runLengths_directedWord ht hc, List.length_infPrefix, ← hpref_w,
    List.infPrefix_take, Nat.min_eq_left (by omega)]

/-- The first 15 terms of the classical Oldenburger–Kolakoski sequence $\mathcal{O}_{1,2}$. -/
theorem oldenburgerKolakoski_prefix_fifteen :
    List.infPrefix oldenburgerKolakoski 15 =
      [1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2] := by
  decide

/-- The first 14 terms of the generalized Oldenburger–Kolakoski sequence $\mathcal{O}_{1,3}$. -/
theorem generalizedKolakoski_one_three_prefix_fourteen :
    List.infPrefix (generalizedKolakoski 1 3) 14 =
      [1, 3, 3, 3, 1, 1, 1, 3, 3, 3, 1, 3, 1, 3] := by
  decide

end GeneralizedKolakoski

section LetterDensity

private lemma infSlice_zero_eq_infPrefix {α : Type*} (w : ℕ → α) (n : ℕ) :
    infSlice w 0 n = List.infPrefix w n := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [length_infSlice] at hi₁
  simp [getElem_infSlice, List.getElem_infPrefix]

/-- Number of occurrences of letter `a` in the length-`n` prefix of `w : ℕ → α`. -/
def letterCount {α : Type*} [DecidableEq α] (a : α) (w : ℕ → α) (n : ℕ) : ℕ :=
  (List.infPrefix w n).count a

/-- Definitional unfolding of `InfiniteWord.letterCount`. -/
theorem letterCount_def {α : Type*} [DecidableEq α] (a : α) (w : ℕ → α) (n : ℕ) :
    letterCount a w n = (List.infPrefix w n).count a := rfl

@[simp, grind =]
theorem letterCount_zero {α : Type*} [DecidableEq α] (a : α) (w : ℕ → α) :
    letterCount a w 0 = 0 := rfl

@[simp, grind =]
theorem letterCount_succ {α : Type*} [DecidableEq α] (a : α) (w : ℕ → α) (n : ℕ) :
    letterCount a w (n + 1) = letterCount a w n + if w n = a then 1 else 0 := by
  rw [letterCount_def, List.infPrefix_succ, List.count_append, List.count_singleton]
  by_cases h : w n = a <;> simp [h, letterCount_def]

/-- Bridge between prefix `letterCount a w n` and `letterSliceCount w a 0 n`. -/
theorem letterCount_eq_letterSliceCount {α : Type*} [DecidableEq α]
    (a : α) (w : ℕ → α) (n : ℕ) :
    letterCount a w n = letterSliceCount w a 0 n := by
  rw [letterCount_def, letterSliceCount_eq_count_infSlice, infSlice_zero_eq_infPrefix]

/-- Finite-prefix empirical density `(letterCount a w n : ℝ) / (n : ℝ)` of letter `a` in
`List.infPrefix w n`. -/
noncomputable def prefixLetterDensity {α : Type*} [DecidableEq α]
    (a : α) (w : ℕ → α) (n : ℕ) : ℝ :=
  (letterCount a w n : ℝ) / (n : ℝ)

/-- Definitional unfolding of `InfiniteWord.prefixLetterDensity`. -/
theorem prefixLetterDensity_def {α : Type*} [DecidableEq α] (a : α) (w : ℕ → α) (n : ℕ) :
    prefixLetterDensity a w n = (letterCount a w n : ℝ) / (n : ℝ) := rfl

@[simp, grind =]
theorem prefixLetterDensity_zero {α : Type*} [DecidableEq α] (a : α) (w : ℕ → α) :
    prefixLetterDensity a w 0 = 0 := by
  simp [prefixLetterDensity_def]

/-- Bridge expressing `prefixLetterDensity a w n` via `letterSliceCount w a 0 n`. -/
theorem prefixLetterDensity_eq_div_letterSliceCount {α : Type*} [DecidableEq α]
    (a : α) (w : ℕ → α) (n : ℕ) :
    prefixLetterDensity a w n = (letterSliceCount w a 0 n : ℝ) / (n : ℝ) := by
  rw [prefixLetterDensity_def, letterCount_eq_letterSliceCount]

private lemma wordOccurrenceCount_singleton_eq_count {α : Type*} [DecidableEq α]
    (a : α) (l : List α) : wordOccurrenceCount [a] l = l.count a := by
  have h1 : ∀ w : List α,
      ((Finset.range w.length).filter
        fun i ↦ i + [a].length ≤ w.length ∧ (w.drop i).take [a].length = [a]).card =
        ((Finset.range w.length).filter fun i ↦ w[i]? = some a).card := fun w ↦ by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.length_singleton]
    constructor
    · rintro ⟨hi, _, htake⟩
      refine ⟨hi, ?_⟩
      rw [List.getElem?_eq_getElem hi, Option.some.injEq]
      have hdrop : (w.drop i).take 1 = [w[i]'hi] := by
        rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
      rw [hdrop, List.cons.injEq] at htake
      exact htake.1
    · rintro ⟨hi, hget⟩
      refine ⟨hi, by omega, ?_⟩
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget
      rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero, hget]
  rw [wordOccurrenceCount_def, h1 l]
  induction l with
  | nil => simp
  | cons b bs ih =>
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.getElem?_cons_zero,
      List.count_cons]
    have hsum : ∑ i ∈ Finset.range bs.length, (if (b :: bs)[i + 1]? = some a then 1 else 0) =
        bs.count a := by
      rw [← ih, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.getElem?_cons_succ]
    rw [hsum]
    by_cases hab : b = a <;> simp [hab]

/-- `prefixLetterDensity a w n` coincides with `wordFrequency [a] (List.infPrefix w n)`. -/
theorem prefixLetterDensity_eq_wordFrequency {α : Type*} [DecidableEq α]
    (a : α) (w : ℕ → α) (n : ℕ) :
    prefixLetterDensity a w n = wordFrequency [a] (List.infPrefix w n) := by
  rw [prefixLetterDensity_def, wordFrequency_def, List.length_infPrefix, letterCount_def,
    wordOccurrenceCount_singleton_eq_count]

/-- Every empirical prefix letter density is nonnegative. -/
theorem prefixLetterDensity_nonneg {α : Type*} [DecidableEq α] (a : α) (w : ℕ → α) (n : ℕ) :
    0 ≤ prefixLetterDensity a w n := by
  rw [prefixLetterDensity_eq_wordFrequency]
  exact wordFrequency_nonneg [a] (List.infPrefix w n)

/-- Every empirical prefix letter density is at most `1`. -/
theorem prefixLetterDensity_le_one {α : Type*} [DecidableEq α] (a : α) (w : ℕ → α) (n : ℕ) :
    prefixLetterDensity a w n ≤ 1 := by
  rw [prefixLetterDensity_eq_wordFrequency]
  exact wordFrequency_le_one [a] (List.infPrefix w n)

/-- Equivalence between `HasLetterDensity w a d` and convergence of `prefixLetterDensity a w`. -/
theorem hasLetterDensity_iff_tendsto_prefixLetterDensity {α : Type*} [DecidableEq α]
    {w : ℕ → α} {a : α} {d : ℝ} :
    HasLetterDensity w a d ↔ Filter.Tendsto (prefixLetterDensity a w) Filter.atTop (nhds d) := by
  have hfn : (fun n : ℕ ↦ (letterSliceCount w a 0 n : ℝ) / (n : ℝ)) =
      prefixLetterDensity a w := by
    funext n
    exact (prefixLetterDensity_eq_div_letterSliceCount a w n).symm
  rw [hasLetterDensity_iff, hfn]

/-- Any existing asymptotic letter density of an eventually periodic one-sided word is
rational. -/
theorem HasLetterDensity.rational_of_isEventuallyPeriodicOneSided
    {α : Type*} {w : ℕ → α} {a : α} {d : ℝ}
    (hw : IsEventuallyPeriodicOneSided w) (hd : HasLetterDensity w a d) :
    ∃ q : ℚ, d = (q : ℝ) := by
  obtain ⟨p, hp, N, hN⟩ := hw
  refine ⟨(letterSliceCount w a N p : ℚ) / (p : ℚ), ?_⟩
  have hper := hasLetterDensity_of_eventually_periodic hp hN a
  push_cast
  exact hd.unique hper

/-- Any existing asymptotic letter density of a strictly periodic one-sided word is rational. -/
theorem HasLetterDensity.rational_of_isPeriodicOneSided
    {α : Type*} {w : ℕ → α} {a : α} {d : ℝ}
    (hw : IsPeriodicOneSided w) (hd : HasLetterDensity w a d) :
    ∃ q : ℚ, d = (q : ℝ) :=
  hd.rational_of_isEventuallyPeriodicOneSided hw.isEventuallyPeriodicOneSided

end LetterDensity

section Conjectures

/-- **Keane's Conjecture (1991)**: the asymptotic density of `1`s in the classical
Oldenburger–Kolakoski sequence $\mathcal{O}_{1,2}$ exists and equals $1/2$.

Reference: M. S. Keane, *Ergodic theory and subshifts of finite type*, in *Ergodic Theory,
Symbolic Dynamics, and Hyperbolic Spaces* (Trieste, 1989), Oxford Univ. Press, 1991, pp. 35–70. -/
def KeaneKolakoskiConjecture : Prop :=
  HasLetterDensity oldenburgerKolakoski 1 (1 / 2)

/-- Definitional unfolding of `InfiniteWord.KeaneKolakoskiConjecture`. -/
theorem keaneKolakoskiConjecture_def :
    KeaneKolakoskiConjecture = HasLetterDensity oldenburgerKolakoski 1 (1 / 2) := rfl

@[simp, grind =]
theorem keaneKolakoskiConjecture_iff :
    KeaneKolakoskiConjecture ↔ HasLetterDensity oldenburgerKolakoski 1 (1 / 2) := Iff.rfl

/-- **Periodic Directed-Density Conjecture (Boisson–Jamet–Marcovici, 2023)**: for every
strictly periodic sequence $T : \mathbb{N} \to \{1, 2\}$, the asymptotic density of `1`s in
$\mathcal{O}_T$ exists and coincides with the asymptotic density of `1`s in $T$.

Reference: C. Boisson, D. Jamet, and I. Marcovici, *On a probabilistic extension of the
Oldenburger–Kolakoski sequence*, 2023. -/
def PeriodicDirectedDensityConjecture : Prop :=
  ∀ T : ℕ → ℕ, IsPeriodicOneSided T → (∀ i, T i = 1 ∨ T i = 2) →
    ∃ d : ℝ, HasLetterDensity T 1 d ∧ HasLetterDensity (directedSeq T) 1 d

/-- Definitional unfolding of `InfiniteWord.PeriodicDirectedDensityConjecture`. -/
theorem periodicDirectedDensityConjecture_def :
    PeriodicDirectedDensityConjecture =
      (∀ T : ℕ → ℕ, IsPeriodicOneSided T → (∀ i, T i = 1 ∨ T i = 2) →
        ∃ d : ℝ, HasLetterDensity T 1 d ∧ HasLetterDensity (directedSeq T) 1 d) :=
  rfl

@[simp, grind =]
theorem periodicDirectedDensityConjecture_iff :
    PeriodicDirectedDensityConjecture ↔
      ∀ T : ℕ → ℕ, IsPeriodicOneSided T → (∀ i, T i = 1 ∨ T i = 2) →
        ∃ d : ℝ, HasLetterDensity T 1 d ∧ HasLetterDensity (directedSeq T) 1 d :=
  Iff.rfl

private lemma isPeriodicOneSided_altSeq_one_two : IsPeriodicOneSided (altSeq 1 2) :=
  ⟨2, by decide, fun i ↦ by simp [altSeq]⟩

private lemma altSeq_one_two_mem : ∀ i, altSeq 1 2 i = 1 ∨ altSeq 1 2 i = 2 := fun i ↦ by
  dsimp [altSeq]
  split_ifs <;> simp

private lemma hasLetterDensity_altSeq_one_two :
    HasLetterDensity (altSeq 1 2) 1 (1 / 2) := by
  have hper := hasLetterDensity_of_periodic (w := altSeq 1 2) (p := 2) (by decide)
    (fun i ↦ by simp [altSeq]) 1
  have hcnt : letterSliceCount (altSeq 1 2) 1 0 2 = 1 := by
    rw [letterSliceCount_eq_count_infSlice]
    have hslice : infSlice (altSeq 1 2) 0 2 = [1, 2] := by
      simp [infSlice_def, List.ofFn_succ, altSeq]
    rw [hslice]
    decide
  rw [hcnt] at hper
  simpa using hper

/-- The periodic directed-density conjecture of Boisson, Jamet, and Marcovici implies Keane's
conjecture for the classical Oldenburger–Kolakoski sequence. -/
theorem keaneKolakoskiConjecture_of_periodicDirectedDensityConjecture
    (h : PeriodicDirectedDensityConjecture) : KeaneKolakoskiConjecture := by
  obtain ⟨d, hdT, hdSeq⟩ := h (altSeq 1 2) isPeriodicOneSided_altSeq_one_two altSeq_one_two_mem
  have hd_eq : d = 1 / 2 := hdT.unique hasLetterDensity_altSeq_one_two
  rw [keaneKolakoskiConjecture_iff, oldenburgerKolakoski_def, generalizedKolakoski_def, ← hd_eq]
  exact hdSeq

/-- Every constant one-sided infinite word `(fun _ ↦ a)` is strictly periodic of period `1`. -/
theorem isPeriodicOneSided_const {α : Type*} (a : α) :
    IsPeriodicOneSided (fun _ : ℕ ↦ a) :=
  ⟨1, by decide, fun _ ↦ rfl⟩

private lemma directedWord_replicate_one (n : ℕ) :
    List.directedWord (List.replicate n 1) = List.replicate n 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', List.directedWord_append_singleton, ih, List.length_replicate]
    have hlt : n < (List.replicate n 1 ++ [1]).length := by simp
    have hget : (List.replicate n 1 ++ [1]).getD n 1 = 1 := by
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (by simp)]
      simp
    rw [hget]
    rfl

/-- Directing by the constant sequence `(fun _ ↦ 1)` yields the constant sequence `(fun _ ↦ 1)`. -/
@[simp, grind =]
theorem directedSeq_const_one :
    directedSeq (fun _ : ℕ ↦ (1 : ℕ)) = fun _ ↦ 1 := by
  funext n
  have hpref : List.infPrefix (fun _ : ℕ ↦ (1 : ℕ)) (n + 1) = List.replicate (n + 1) 1 := by
    rw [List.infPrefix_def, List.map_const', List.length_range]
  rw [directedSeq_def, hpref, directedWord_replicate_one]
  have hlt : n < (List.replicate (n + 1) 1).length := by simp
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_replicate]

/-- Every constant one-sided infinite word `(fun _ ↦ a)` has asymptotic `a`-density equal to `1`. -/
theorem hasLetterDensity_const_eq_one {α : Type*} (a : α) :
    HasLetterDensity (fun _ : ℕ ↦ a) a 1 := by
  have h := hasLetterDensity_of_periodic (w := fun _ : ℕ ↦ a) Nat.zero_lt_one (fun _ ↦ rfl) a
  classical
  simpa [letterSliceCount_one] using h

/-- Letter-`1` density is conserved under direction for the constant periodic sequence
`(fun _ ↦ 1)`. -/
theorem hasLetterDensity_directedSeq_const_one :
    HasLetterDensity (directedSeq (fun _ : ℕ ↦ (1 : ℕ))) 1 1 := by
  rw [directedSeq_const_one]
  exact hasLetterDensity_const_eq_one 1

/-- For any `{1, 2}`-valued word `w`, the count of `1`s among the first `n` letters satisfies
`(letterCount 1 w n : ℝ) = 2 * n - ∑ k ∈ Finset.Icc 1 n, (w (k - 1) : ℝ)`. -/
theorem letterCount_one_eq_two_mul_sub_sum {w : ℕ → ℕ} {n : ℕ}
    (hw : ∀ i < n, w i = 1 ∨ w i = 2) :
    (letterCount 1 w n : ℝ) =
      2 * (n : ℝ) - ∑ k ∈ Finset.Icc 1 n, (w (k - 1) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [letterCount_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
      Nat.cast_add, Nat.cast_succ, Nat.add_sub_cancel,
      ih (fun i hi ↦ hw i (Nat.lt_succ_of_lt hi))]
    rcases hw n (Nat.lt_succ_self n) with hn | hn <;> simp [hn] <;> ring

end Conjectures

end InfiniteWord
