module

public import PaperLib.Combinatorics.Words.EditDistance
public import PaperLib.Combinatorics.Words.Standardization

/-!
# Common Supersequences, Shortest Common Supersequences, and Word Interleavings

This module develops the combinatorics of binary and finite-family common supersequences and
multi-word interleavings (shuffles) on `List α` over arbitrary alphabets:

1. **Binary shortest common supersequence and SCS–LCS duality**:
   `List.scsLength u v` and `List.scs u v` compute the shortest common supersequence length and a
   canonical common supersequence witness of two finite words `u, v : List α` (`[DecidableEq α]`),
   satisfying the `IsLeast` characterization `List.isLeast_common_superseq_length_scsLength` and
   exact subtraction-free SCS–LCS duality `List.scsLength_add_lcsLength`:
   $$\mathrm{SCS}(u, v) + \mathrm{LCS}(u, v) = |u| + |v|.$$
2. **Finite-family common supersequences and guarded `sInf` minimum length**:
   without decidability assumptions on `α`, `List.IsCommonSuperseq xs s` asserts `∀ i, xs i <+ s`.
   On finite tuples `xs : Fin k → List α`, `List.concatFamily xs` witnesses unconditional
   nonemptiness of common supersequences, guarding `List.familySCSLength xs` with
   `List.isLeast_common_superseq_length_familySCSLength`, sharp length bounds, reindexing invariance
   `List.familySCSLength_comp_equiv`, and binary bridge `List.familySCSLength_two`.
3. **Multi-word interleavings (shuffles) and computable shuffle finsets**:
   `List.IsInterleavingOf xs w` characterizes shuffles via pairwise disjoint index partitions
   `I : Fin n → Finset (Fin w.length)` covering `Finset.univ` with `w.extractSubword (I c) = xs c`.
   We establish length additivity, subsequence embedding, `List.isInterleavingOf_concatFamily`,
   permutation invariance `w.Perm (concatFamily xs)`, the head-step decomposition
   `List.isInterleavingOf_cons_iff`, the computable finset `List.interleavings xs` with exact
   membership `List.mem_interleavings`, Lothaire's binary shuffle recurrences, and concrete
   nontrivial benchmarks over `Fin 4` (`List.interleavings_witness_fin4`).

## Main declarations

- `List.scsLength`, `List.scs`, `List.sublist_scs_left`, `List.sublist_scs_right`,
  `List.length_scs`, `List.scsLength_le_length_of_sublist`,
  `List.isLeast_common_superseq_length_scsLength`, `List.scsLength_add_lcsLength`,
  `List.scsLength_eq_length_add_length_sub_lcsLength`: binary shortest common supersequence,
  constructive witness, `IsLeast` optimality, and exact SCS–LCS length duality.
- `List.IsCommonSuperseq`, `List.concatFamily`, `List.familySCSLength`,
  `List.exists_isCommonSuperseq_length_eq_familySCSLength`,
  `List.isLeast_common_superseq_length_familySCSLength`, `List.familySCSLength_comp_equiv`,
  `List.familySCSLength_two`: finite-family common supersequences and guarded `sInf` minimum length.
- `List.IsInterleavingOf`, `List.IsInterleavingOf.length_eq_sum`,
  `List.IsInterleavingOf.sublist`, `List.IsInterleavingOf.perm_concatFamily`,
  `List.isInterleavingOf_concatFamily`, `List.isInterleavingOf_cons_iff`: multi-word interleavings,
  length additivity, permutation invariance, and head-step characterization.
- `List.interleavings`, `List.mem_interleavings`, `List.interleavings_nonempty`,
  `List.interleavings_pair_cons_cons`, `List.interleavings_witness_fin4`: computable finset of
  interleavings, binary shuffle recurrence, and concrete `Fin 4` witness.
-/

@[expose] public section

open scoped List

namespace List

section BinarySCS

variable {α : Type*} [DecidableEq α]

/-- The length $\mathrm{SCS}(u, v) \in \mathbb{N}$ of a shortest common supersequence of two finite
words $u, v \in \alpha^*$, defined recursively. -/
def scsLength : List α → List α → ℕ
  | [], v => v.length
  | a :: u, [] => (a :: u).length
  | a :: u, b :: v =>
    if a = b then scsLength u v + 1 else min (scsLength u (b :: v)) (scsLength (a :: u) v) + 1

/-- Definitional case decomposition of `List.scsLength`. -/
lemma scsLength_def (u v : List α) :
    scsLength u v =
      match u, v with
      | [], v => v.length
      | a :: u, [] => (a :: u).length
      | a :: u, b :: v =>
        if a = b then scsLength u v + 1
        else min (scsLength u (b :: v)) (scsLength (a :: u) v) + 1 := by
  cases u <;> cases v <;> rw [scsLength]

@[simp, grind =] lemma scsLength_nil_left (v : List α) : scsLength [] v = v.length := by
  unfold scsLength; rfl

@[simp, grind =] lemma scsLength_nil_right (u : List α) : scsLength u [] = u.length := by
  cases u <;> (unfold scsLength; rfl)

@[simp, grind =] lemma scsLength_cons_cons (a b : α) (u v : List α) :
    scsLength (a :: u) (b :: v) =
      if a = b then scsLength u v + 1
      else min (scsLength u (b :: v)) (scsLength (a :: u) v) + 1 := by
  conv_lhs => unfold scsLength

/-- When `a = b`, prepending `a` and `b` increases `List.scsLength` by `1` over the tails. -/
lemma scsLength_cons_cons_of_eq {a b : α} (hab : a = b) (u v : List α) :
    scsLength (a :: u) (b :: v) = scsLength u v + 1 := by simp [scsLength_cons_cons, hab]

/-- When `a ≠ b`, `List.scsLength (a :: u) (b :: v)` takes `min` of the two branches plus `1`. -/
lemma scsLength_cons_cons_of_ne {a b : α} (hab : a ≠ b) (u v : List α) :
    scsLength (a :: u) (b :: v) = min (scsLength u (b :: v)) (scsLength (a :: u) v) + 1 := by
  simp [scsLength_cons_cons, hab]

/-- The shortest common supersequence length of any word with itself equals its length. -/
@[simp, grind =] theorem scsLength_self (u : List α) : scsLength u u = u.length := by
  induction u with | nil => simp | cons _ _ ih => simp [ih]

/-- Binary shortest common supersequence length is symmetric. -/
theorem scsLength_comm (u v : List α) : scsLength u v = scsLength v u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih_u =>
    induction v with
    | nil => simp
    | cons b v ih_v =>
      have h1 := ih_u (b :: v); have h2 := ih_u v
      rw [scsLength_cons_cons, scsLength_cons_cons]
      by_cases hab : a = b
      · subst hab; simp [h2]
      · simp only [hab, Ne.symm hab, ↓reduceIte]; omega

/-- Canonical shortest common supersequence witness $S(u, v) \in \alpha^*$ of `u` and `v`. -/
def scs : List α → List α → List α
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v =>
    if a = b then a :: scs u v
    else if scsLength u (b :: v) ≤ scsLength (a :: u) v then a :: scs u (b :: v)
    else b :: scs (a :: u) v

/-- Definitional case decomposition of `List.scs`. -/
lemma scs_def (u v : List α) :
    scs u v =
      match u, v with
      | [], v => v
      | a :: u, [] => a :: u
      | a :: u, b :: v =>
        if a = b then a :: scs u v
        else if scsLength u (b :: v) ≤ scsLength (a :: u) v then a :: scs u (b :: v)
        else b :: scs (a :: u) v := by
  cases u <;> cases v <;> rw [scs]

@[simp, grind =] lemma scs_nil_left (v : List α) : scs [] v = v := by unfold scs; rfl

@[simp, grind =] lemma scs_nil_right (u : List α) : scs u [] = u := by cases u <;> (unfold scs; rfl)

@[simp, grind =] lemma scs_cons_cons (a b : α) (u v : List α) :
    scs (a :: u) (b :: v) =
      if a = b then a :: scs u v
      else if scsLength u (b :: v) ≤ scsLength (a :: u) v then a :: scs u (b :: v)
      else b :: scs (a :: u) v := by conv_lhs => unfold scs

/-- For all words `u` and `v`, `u` is a scattered subsequence (`<+`) of `List.scs u v`. -/
theorem sublist_scs_left (u v : List α) : u <+ scs u v := by
  induction u generalizing v with
  | nil => exact nil_sublist _
  | cons a u ih_u =>
    induction v with
    | nil => simp
    | cons b v ih_v =>
      rw [scs_cons_cons]; split_ifs with hab hle
      · exact (ih_u v).cons_cons a
      · exact (ih_u (b :: v)).cons_cons a
      · exact ih_v.cons b

/-- For all words `u` and `v`, `v` is a scattered subsequence (`<+`) of `List.scs u v`. -/
theorem sublist_scs_right (u v : List α) : v <+ scs u v := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih_u =>
    induction v with
    | nil => exact nil_sublist _
    | cons b v ih_v =>
      rw [scs_cons_cons]; split_ifs with hab hle
      · subst hab; exact (ih_u v).cons_cons a
      · exact (ih_u (b :: v)).cons a
      · exact ih_v.cons_cons b

/-- The length of `List.scs u v` equals `List.scsLength u v`. -/
@[simp, grind =] theorem length_scs (u v : List α) : (scs u v).length = scsLength u v := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih_u =>
    induction v with
    | nil => simp
    | cons b v ih_v =>
      have h1 := ih_u (b :: v); have h2 := ih_u v
      rw [scs_cons_cons, scsLength_cons_cons]; split_ifs with hab hle
      · simp [h2]
      · simp [h1, hle]
      · simp only [length_cons, ih_v]; omega

/-- Existence of a common supersequence of `u` and `v` of length `List.scsLength u v`. -/
theorem exists_superseq_length_eq_scsLength (u v : List α) :
    ∃ s : List α, u <+ s ∧ v <+ s ∧ s.length = scsLength u v :=
  ⟨scs u v, sublist_scs_left u v, sublist_scs_right u v, length_scs u v⟩

/-- The shortest common supersequence length of `u` and `v` is at least `u.length`. -/
theorem length_le_scsLength_left (u v : List α) : u.length ≤ scsLength u v := by
  rw [← length_scs]; exact (sublist_scs_left u v).length_le

/-- The shortest common supersequence length of `u` and `v` is at least `v.length`. -/
theorem length_le_scsLength_right (u v : List α) : v.length ≤ scsLength u v := by
  rw [← length_scs]; exact (sublist_scs_right u v).length_le

/-- **Exact SCS–LCS length duality**: $\mathrm{SCS}(u, v) + \mathrm{LCS}(u, v) = |u| + |v|$. -/
theorem scsLength_add_lcsLength (u v : List α) :
    scsLength u v + lcsLength u v = u.length + v.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih_u =>
    induction v with
    | nil => simp
    | cons b v ih_v =>
      have h1 := ih_u (b :: v)
      have h2 := ih_u v
      simp only [length_cons] at h1 ih_v ⊢
      rw [scsLength_cons_cons, lcsLength_cons_cons]
      split_ifs with hab <;> omega

/-- Explicit formula for `List.scsLength` in terms of word lengths and `List.lcsLength`. -/
theorem scsLength_eq_length_add_length_sub_lcsLength (u v : List α) :
    scsLength u v = u.length + v.length - lcsLength u v := by
  have := scsLength_add_lcsLength u v; omega

/-- `List.scsLength u v` never exceeds `u.length + v.length`. -/
theorem scsLength_le_length_add_length (u v : List α) :
    scsLength u v ≤ u.length + v.length := by
  have := scsLength_add_lcsLength u v; omega

/-- The Levenshtein edit distance between `u` and `v` is at most `List.scsLength u v`. -/
theorem editDist_le_scsLength (u v : List α) : editDist u v ≤ scsLength u v := by
  have := editDist_add_lcsLength_le_length_add_length u v
  have := scsLength_add_lcsLength u v
  omega

/-- Every common supersequence `s` of `u` and `v` has length at least `List.scsLength u v`. -/
theorem scsLength_le_length_of_sublist {u v s : List α} (hu : u <+ s) (hv : v <+ s) :
    scsLength u v ≤ s.length := by
  induction s generalizing u v with
  | nil =>
    cases sublist_nil.mp hu; cases sublist_nil.mp hv; simp
  | cons c s ih =>
    cases u with
    | nil => rw [scsLength_nil_left]; exact hv.length_le
    | cons a u =>
      cases v with
      | nil => rw [scsLength_nil_right]; exact hu.length_le
      | cons b v =>
        rw [scsLength_cons_cons]
        cases hu with
        | cons _ hu' =>
          cases hv with
          | cons _ hv' =>
            have := ih hu' hv'
            have := ih ((sublist_cons_self a u).trans hu') ((sublist_cons_self b v).trans hv')
            have := ih ((sublist_cons_self a u).trans hu') hv'
            simp only [length_cons]; split_ifs <;> omega
          | cons_cons _ hv' =>
            by_cases hab : a = c
            · subst hab; simp only [↓reduceIte, length_cons]
              exact Nat.succ_le_succ (ih ((sublist_cons_self a u).trans hu') hv')
            · simp only [hab, ↓reduceIte, length_cons]; have := ih hu' hv'; omega
        | cons_cons _ hu' =>
          cases hv with
          | cons _ hv' =>
            by_cases hcb : c = b
            · subst hcb; simp only [↓reduceIte, length_cons]
              exact Nat.succ_le_succ (ih hu' ((sublist_cons_self c v).trans hv'))
            · simp only [hcb, ↓reduceIte, length_cons]; have := ih hu' hv'; omega
          | cons_cons _ hv' =>
            simp only [↓reduceIte, length_cons]; exact Nat.succ_le_succ (ih hu' hv')

/-- `List.scsLength u v` is the least length of a common supersequence of `u` and `v`. -/
theorem isLeast_common_superseq_length_scsLength (u v : List α) :
    IsLeast {k : ℕ | ∃ s : List α, u <+ s ∧ v <+ s ∧ s.length = k} (scsLength u v) :=
  ⟨exists_superseq_length_eq_scsLength u v,
    fun _ ⟨_, hu, hv, hk⟩ ↦ hk ▸ scsLength_le_length_of_sublist hu hv⟩

end BinarySCS

section FamilyCommonSuperseq

variable {α : Type*}

/-- Predicate asserting that `s : List α` is a common supersequence of `xs : ι → List α`. -/
def IsCommonSuperseq {ι : Type*} (xs : ι → List α) (s : List α) : Prop := ∀ i, xs i <+ s

/-- Definitional unfolding of `List.IsCommonSuperseq`. -/
lemma isCommonSuperseq_def {ι : Type*} (xs : ι → List α) (s : List α) :
    IsCommonSuperseq xs s ↔ ∀ i, xs i <+ s := Iff.rfl

@[simp, grind =] theorem isCommonSuperseq_iff {ι : Type*} {xs : ι → List α} {s : List α} :
    IsCommonSuperseq xs s ↔ ∀ i, xs i <+ s := Iff.rfl

/-- `[]` is a common supersequence of `xs` iff every `xs i` is empty. -/
theorem isCommonSuperseq_nil_iff {ι : Type*} {xs : ι → List α} :
    IsCommonSuperseq xs [] ↔ ∀ i, xs i = [] := by simp [isCommonSuperseq_iff]

/-- Every member of `xs` has length at most the length of any common supersequence `s`. -/
theorem IsCommonSuperseq.length_le {ι : Type*} {xs : ι → List α} {s : List α}
    (h : IsCommonSuperseq xs s) (i : ι) : (xs i).length ≤ s.length := (h i).length_le

/-- Precomposing `xs` with any index map `f : ι' → ι` preserves `List.IsCommonSuperseq`. -/
theorem IsCommonSuperseq.comp {ι ι' : Type*} {xs : ι → List α} {s : List α}
    (h : IsCommonSuperseq xs s) (f : ι' → ι) : IsCommonSuperseq (xs ∘ f) s := fun j ↦ h (f j)

/-- Concatenation `(List.finRange k).flatMap xs` of a finite tuple `xs : Fin k → List α`. -/
def concatFamily {k : ℕ} (xs : Fin k → List α) : List α := (List.finRange k).flatMap xs

/-- Definitional unfolding of `List.concatFamily`. -/
lemma concatFamily_def {k : ℕ} (xs : Fin k → List α) :
    concatFamily xs = (List.finRange k).flatMap xs := rfl

@[simp, grind =] theorem concatFamily_zero (xs : Fin 0 → List α) : concatFamily xs = [] := rfl

@[simp, grind =] theorem concatFamily_one (xs : Fin 1 → List α) : concatFamily xs = xs 0 := by
  simp [concatFamily_def, finRange_succ]

/-- Head-tail decomposition of `List.concatFamily` on `Fin (k + 1)`. -/
theorem concatFamily_succ {k : ℕ} (xs : Fin (k + 1) → List α) :
    concatFamily xs = xs 0 ++ concatFamily (xs ∘ Fin.succ) := by
  rw [concatFamily_def, finRange_succ, flatMap_cons, flatMap_map, concatFamily_def]; rfl

/-- `List.concatFamily xs` is unconditionally a common supersequence of `xs : Fin k → List α`. -/
theorem isCommonSuperseq_concatFamily {k : ℕ} (xs : Fin k → List α) :
    IsCommonSuperseq xs (concatFamily xs) := by
  intro i; induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [concatFamily_succ]; refine Fin.cases (sublist_append_left (xs 0) _) (fun j ↦ ?_) i
    exact (ih (xs ∘ Fin.succ) j).trans (sublist_append_right (xs 0) _)

/-- The length of `List.concatFamily xs` equals `∑ i, (xs i).length`. -/
@[simp, grind =] theorem length_concatFamily {k : ℕ} (xs : Fin k → List α) :
    (concatFamily xs).length = ∑ i, (xs i).length := by
  induction k with
  | zero => simp
  | succ k ih => rw [concatFamily_succ, length_append, ih, Fin.sum_univ_succ]; rfl

/-- Minimum length of a common supersequence of a finite family `xs : Fin k → List α`, defined via
`sInf` and guarded unconditionally by `List.concatFamily xs`. -/
noncomputable def familySCSLength {k : ℕ} (xs : Fin k → List α) : ℕ :=
  sInf {m : ℕ | ∃ s : List α, IsCommonSuperseq xs s ∧ s.length = m}

/-- Definitional unfolding of `List.familySCSLength`. -/
lemma familySCSLength_def {k : ℕ} (xs : Fin k → List α) :
    familySCSLength xs = sInf {m : ℕ | ∃ s : List α, IsCommonSuperseq xs s ∧ s.length = m} := rfl

/-- Attainability of `List.familySCSLength` by a genuine common supersequence of `xs`. -/
theorem exists_isCommonSuperseq_length_eq_familySCSLength {k : ℕ} (xs : Fin k → List α) :
    ∃ s : List α, IsCommonSuperseq xs s ∧ s.length = familySCSLength xs :=
  Nat.sInf_mem (s := {m : ℕ | ∃ s : List α, IsCommonSuperseq xs s ∧ s.length = m})
    ⟨(concatFamily xs).length, concatFamily xs, isCommonSuperseq_concatFamily xs, rfl⟩

/-- Every common supersequence `s` of `xs` has length at least `List.familySCSLength xs`. -/
theorem familySCSLength_le_of_isCommonSuperseq {k : ℕ} {xs : Fin k → List α} {s : List α}
    (h : IsCommonSuperseq xs s) : familySCSLength xs ≤ s.length := Nat.sInf_le ⟨s, h, rfl⟩

/-- `IsLeast` characterization of `List.familySCSLength`. -/
theorem isLeast_common_superseq_length_familySCSLength {k : ℕ} (xs : Fin k → List α) :
    IsLeast {m : ℕ | ∃ s : List α, IsCommonSuperseq xs s ∧ s.length = m} (familySCSLength xs) :=
  ⟨exists_isCommonSuperseq_length_eq_familySCSLength xs,
    fun _ ⟨_, hs, hm⟩ ↦ hm ▸ familySCSLength_le_of_isCommonSuperseq hs⟩

/-- Every member word `xs i` has length at most `List.familySCSLength xs`. -/
theorem length_le_familySCSLength {k : ℕ} (xs : Fin k → List α) (i : Fin k) :
    (xs i).length ≤ familySCSLength xs := by
  obtain ⟨s, hs, hlen⟩ := exists_isCommonSuperseq_length_eq_familySCSLength xs
  exact hlen ▸ hs.length_le i

/-- `List.familySCSLength xs` never exceeds `∑ i, (xs i).length`. -/
theorem familySCSLength_le_sum_length {k : ℕ} (xs : Fin k → List α) :
    familySCSLength xs ≤ ∑ i, (xs i).length := by
  rw [← length_concatFamily]
  exact familySCSLength_le_of_isCommonSuperseq (isCommonSuperseq_concatFamily xs)

@[simp, grind =] theorem familySCSLength_zero (xs : Fin 0 → List α) : familySCSLength xs = 0 :=
  le_antisymm ((familySCSLength_le_sum_length xs).trans (by simp)) (Nat.zero_le _)

@[simp, grind =] theorem familySCSLength_one (xs : Fin 1 → List α) :
    familySCSLength xs = (xs 0).length :=
  le_antisymm ((familySCSLength_le_sum_length xs).trans (by simp))
    (length_le_familySCSLength xs 0)

/-- `List.familySCSLength` is invariant under reindexing by any bijection `e : Fin k₁ ≃ Fin k₂`. -/
theorem familySCSLength_comp_equiv {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (xs : Fin k₂ → List α) :
    familySCSLength (xs ∘ e) = familySCSLength xs := by
  have hle {a b : ℕ} (f : Fin a → Fin b) (ys : Fin b → List α) :
      familySCSLength (ys ∘ f) ≤ familySCSLength ys := by
    obtain ⟨s, hs, hlen⟩ := exists_isCommonSuperseq_length_eq_familySCSLength ys
    exact hlen ▸ familySCSLength_le_of_isCommonSuperseq (hs.comp f)
  exact le_antisymm (hle e xs) (by simpa [Function.comp_def] using hle e.symm (xs ∘ e))

/-- **Binary bridge**: on `![u, v] : Fin 2 → List α`, `familySCSLength ![u, v] = scsLength u v`. -/
theorem familySCSLength_two [DecidableEq α] (u v : List α) :
    familySCSLength ![u, v] = scsLength u v := by
  refine (isLeast_common_superseq_length_familySCSLength ![u, v]).unique ?_
  convert isLeast_common_superseq_length_scsLength u v using 1
  ext m
  exact ⟨fun ⟨s, hs, hm⟩ ↦ ⟨s, hs 0, hs 1, hm⟩,
    fun ⟨s, hu, hv, hm⟩ ↦ ⟨s, isCommonSuperseq_iff.mpr (Fin.forall_fin_two.mpr ⟨hu, hv⟩), hm⟩⟩

end FamilyCommonSuperseq

section WordInterleavings

variable {α : Type*}

/-- Extracting from `a :: w` along `I` shifted by `Fin.succ` recovers `w.extractSubword I`. -/
theorem extractSubword_cons_map_succ (a : α) (w : List α) (I : Finset (Fin w.length)) :
    (a :: w).extractSubword (I.map ⟨Fin.succ, Fin.succ_injective _⟩) = w.extractSubword I := by
  let K : Finset (Fin (a :: w).length) := I.map ⟨Fin.succ, Fin.succ_injective _⟩
  have hcard : K.card = I.card := Finset.card_map _
  let succOrd : Fin w.length ↪o Fin (a :: w).length :=
    OrderEmbedding.ofStrictMono Fin.succ fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h
  have hord : K.orderEmbOfFin hcard = (I.orderEmbOfFin rfl).trans succOrd :=
    (Finset.orderEmbOfFin_unique' hcard fun k ↦ Finset.mem_map.mpr
      ⟨I.orderEmbOfFin rfl k, Finset.orderEmbOfFin_mem I rfl k, rfl⟩).symm
  have hlen : ((a :: w).extractSubword K).length = (w.extractSubword I).length := by
    rw [length_extractSubword, length_extractSubword, hcard]
  refine ext_getElem hlen fun k hk₁ hk₂ ↦ ?_
  rw [getElem_extractSubword, getElem_extractSubword]; rw [length_extractSubword] at hk₁ hk₂
  have hlhs : K.orderEmbOfFin rfl ⟨k, hk₁⟩ = K.orderEmbOfFin hcard ⟨k, hk₂⟩ := by
    simp [Finset.orderEmbOfFin_apply]
  rw [hlhs, congrArg (fun g : Fin I.card ↪o Fin (a :: w).length ↦ g ⟨k, hk₂⟩) hord]; rfl

/-- Extracting from `a :: w` along `insert 0 (I.map Fin.succ)` yields `a :: w.extractSubword I`. -/
theorem extractSubword_cons_insert_zero_map_succ (a : α) (w : List α)
    (I : Finset (Fin w.length)) :
    (a :: w).extractSubword (insert 0 (I.map ⟨Fin.succ, Fin.succ_injective _⟩)) =
      a :: w.extractSubword I := by
  let S : Finset (Fin (a :: w).length) := I.map ⟨Fin.succ, Fin.succ_injective _⟩
  let K : Finset (Fin (a :: w).length) := insert 0 S
  have h0 : (0 : Fin (a :: w).length) ∉ S := by simp [S]
  have hcard : K.card = I.card + 1 := by rw [Finset.card_insert_of_notMem h0, Finset.card_map]
  let f : Fin (I.card + 1) → Fin (a :: w).length := Fin.cases 0 fun j ↦ (I.orderEmbOfFin rfl j).succ
  have hf_mono : StrictMono f := by
    intro x y; refine Fin.cases ?_ (fun i ↦ ?_) x <;> refine Fin.cases ?_ (fun j ↦ ?_) y <;> intro h
    · exact absurd h (lt_irrefl _)
    · exact Fin.succ_pos _
    · exact absurd h (Fin.not_lt_zero _)
    · exact Fin.succ_lt_succ_iff.mpr ((I.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp h))
  have hord : K.orderEmbOfFin hcard = OrderEmbedding.ofStrictMono f hf_mono :=
    (Finset.orderEmbOfFin_unique' hcard fun k ↦ Fin.cases (Finset.mem_insert_self 0 S)
      (fun j ↦ Finset.mem_insert_of_mem (Finset.mem_map.mpr
        ⟨I.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem I rfl j, rfl⟩)) k).symm
  have hlen : ((a :: w).extractSubword K).length = (a :: w.extractSubword I).length := by
    change ((a :: w).extractSubword K).length = (w.extractSubword I).length + 1
    rw [length_extractSubword, length_extractSubword, hcard]
  refine ext_getElem hlen fun k hk₁ hk₂ ↦ ?_
  rw [getElem_extractSubword]; rw [length_extractSubword] at hk₁
  have hkI : k < I.card + 1 := by simpa using hk₂
  have hlhs : K.orderEmbOfFin rfl ⟨k, hk₁⟩ = K.orderEmbOfFin hcard ⟨k, hkI⟩ := by
    simp [Finset.orderEmbOfFin_apply]
  rw [hlhs, congrArg (fun g : Fin (I.card + 1) ↪o Fin (a :: w).length ↦ g ⟨k, hkI⟩) hord]
  cases k with
  | zero => rfl
  | succ m =>
    have hm : m < I.card := Nat.lt_of_succ_lt_succ hkI
    change (a :: w).get (f (⟨m, hm⟩ : Fin I.card).succ) = (a :: w.extractSubword I)[m + 1]
    simp only [f, Fin.cases_succ, getElem_cons_succ, getElem_extractSubword]; rfl

/-- Predicate asserting that `w : List α` is an interleaving (shuffle) of `xs : Fin n → List α`:
`Fin w.length` partitions into pairwise disjoint sets `I c` with `w.extractSubword (I c) = xs c`. -/
def IsInterleavingOf {n : ℕ} (xs : Fin n → List α) (w : List α) : Prop :=
  ∃ I : Fin n → Finset (Fin w.length),
    (Set.univ : Set (Fin n)).PairwiseDisjoint I ∧
      Finset.univ.biUnion I = Finset.univ ∧
      ∀ c : Fin n, w.extractSubword (I c) = xs c

/-- Definitional unfolding of `List.IsInterleavingOf`. -/
lemma isInterleavingOf_def {n : ℕ} (xs : Fin n → List α) (w : List α) :
    IsInterleavingOf xs w ↔
      ∃ I : Fin n → Finset (Fin w.length),
        (Set.univ : Set (Fin n)).PairwiseDisjoint I ∧
          Finset.univ.biUnion I = Finset.univ ∧
          ∀ c : Fin n, w.extractSubword (I c) = xs c := Iff.rfl

/-- Every interleaving `w` of `xs : Fin n → List α` has length `∑ c, (xs c).length`. -/
theorem IsInterleavingOf.length_eq_sum {n : ℕ} {xs : Fin n → List α} {w : List α}
    (h : IsInterleavingOf xs w) : w.length = ∑ c, (xs c).length := by
  obtain ⟨I, hdisj, hunion, hext⟩ := h
  calc
    w.length = (Finset.univ : Finset (Fin w.length)).card := by simp
    _ = (Finset.univ.biUnion I).card := by rw [hunion]
    _ = ∑ c, (I c).card :=
      Finset.card_biUnion fun c _ d _ hne ↦ hdisj (Set.mem_univ c) (Set.mem_univ d) hne
    _ = ∑ c, (xs c).length :=
      Finset.sum_congr rfl fun c _ ↦ by rw [← hext c, length_extractSubword]

/-- Every component word `xs c` is a scattered subsequence (`<+`) of any interleaving `w`. -/
theorem IsInterleavingOf.sublist {n : ℕ} {xs : Fin n → List α} {w : List α}
    (h : IsInterleavingOf xs w) (c : Fin n) : xs c <+ w := by
  obtain ⟨I, _, _, hext⟩ := h; rw [← hext c]; exact w.extractSubword_sublist (I c)

/-- Every interleaving `w` of `xs` is a common supersequence of `xs`. -/
theorem IsInterleavingOf.isCommonSuperseq {n : ℕ} {xs : Fin n → List α} {w : List α}
    (h : IsInterleavingOf xs w) : IsCommonSuperseq xs w := h.sublist

/-- `List.familySCSLength xs` is bounded above by the length of any interleaving `w` of `xs`. -/
theorem familySCSLength_le_of_isInterleavingOf {n : ℕ} {xs : Fin n → List α} {w : List α}
    (h : IsInterleavingOf xs w) : familySCSLength xs ≤ w.length :=
  familySCSLength_le_of_isCommonSuperseq h.isCommonSuperseq

/-- `[]` is an interleaving of `xs : Fin n → List α` iff every `xs c` is empty. -/
theorem isInterleavingOf_nil_iff {n : ℕ} {xs : Fin n → List α} :
    IsInterleavingOf xs [] ↔ ∀ c, xs c = [] :=
  ⟨fun h c ↦ sublist_nil.mp (h.sublist c), fun h ↦
    ⟨fun _ ↦ ∅, fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _, by ext i; exact Fin.elim0 i,
      fun c ↦ by rw [extractSubword_empty, h c]⟩⟩

/-- Over `Fin 0`, `w` is an interleaving of `xs` iff `w = []`. -/
@[simp] theorem isInterleavingOf_zero_iff {xs : Fin 0 → List α} {w : List α} :
    IsInterleavingOf xs w ↔ w = [] :=
  ⟨fun h ↦ length_eq_zero_iff.mp (by simpa using h.length_eq_sum),
    fun h ↦ h ▸ isInterleavingOf_nil_iff.mpr fun c ↦ Fin.elim0 c⟩

/-- Over `Fin 1`, `w` is an interleaving of `xs` iff `w = xs 0`. -/
@[simp] theorem isInterleavingOf_one_iff (xs : Fin 1 → List α) {w : List α} :
    IsInterleavingOf xs w ↔ w = xs 0 := by
  refine ⟨fun h ↦ ((h.sublist 0).eq_of_length (by simpa using h.length_eq_sum.symm)).symm, ?_⟩
  rintro rfl
  exact ⟨fun _ ↦ Finset.univ, fun c₁ _ c₂ _ hne ↦ absurd (Subsingleton.elim c₁ c₂) hne,
    by ext; simp, fun c ↦ by rw [extractSubword_univ, Fin.eq_zero c]⟩

/-- **Head-step characterization of multi-word interleavings**: `a :: w` is an interleaving of
`xs : Fin n → List α` iff `xs c = a :: tl` for some `c` and `w` interleaves
`Function.update xs c tl`. -/
theorem isInterleavingOf_cons_iff {n : ℕ} {xs : Fin n → List α} {a : α} {w : List α} :
    IsInterleavingOf xs (a :: w) ↔
      ∃ c : Fin n, ∃ tl : List α, xs c = a :: tl ∧
        IsInterleavingOf (Function.update xs c tl) w := by
  constructor
  · rintro ⟨I, hdisj, hunion, hext⟩
    obtain ⟨c, _, hc0⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ (0 : Fin (a :: w).length))
    let I' : Fin n → Finset (Fin w.length) :=
      fun d ↦ Finset.univ.filter fun j : Fin w.length ↦ j.succ ∈ I d
    have hId_eq : ∀ d : Fin n, (0 : Fin (a :: w).length) ∉ I d →
        I d = (I' d).map ⟨Fin.succ, Fin.succ_injective _⟩ := fun d hd0 ↦ by
      ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [I', hd0]
    have hIc_eq : I c = insert 0 ((I' c).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
      ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [I', hc0]
    refine ⟨c, w.extractSubword (I' c), ?_, I', ?_, ?_, ?_⟩
    · rw [← hext c, hIc_eq, extractSubword_cons_insert_zero_map_succ]
    · intro d₁ _ d₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, I', Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact fun _ hj₁ hj₂ ↦
        Finset.disjoint_left.mp (hdisj (Set.mem_univ d₁) (Set.mem_univ d₂) hne) hj₁ hj₂
    · ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, I',
        Finset.mem_filter]
      obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ j.succ)
      exact ⟨d, hd⟩
    · intro d; rcases eq_or_ne d c with rfl | hdc
      · simp
      · have hd0 : (0 : Fin (a :: w).length) ∉ I d :=
          Finset.disjoint_left.mp (hdisj (Set.mem_univ c) (Set.mem_univ d) (Ne.symm hdc)) hc0
        rw [Function.update_of_ne hdc, ← hext d, hId_eq d hd0, extractSubword_cons_map_succ]
  · rintro ⟨c, tl, hxc, I', hdisj', hunion', hext'⟩
    let S : Fin n → Finset (Fin (a :: w).length) :=
      fun d ↦ (I' d).map ⟨Fin.succ, Fin.succ_injective _⟩
    let I : Fin n → Finset (Fin (a :: w).length) :=
      fun d ↦ if d = c then insert 0 (S d) else S d
    refine ⟨I, ?_, ?_, ?_⟩
    · intro d₁ _ d₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]
      intro i hi₁ hi₂; refine Fin.cases ?_ (fun j ↦ ?_) i hi₁ hi₂
      · intro h0₁ h0₂
        have hd₁ : d₁ = c := by by_contra hnc; simp [I, S, hnc] at h0₁
        have hd₂ : d₂ = c := by by_contra hnc; simp [I, S, hnc] at h0₂
        exact hne (hd₁.trans hd₂.symm)
      · intro hj₁ hj₂
        have hmem₁ : j ∈ I' d₁ := by
          rcases eq_or_ne d₁ c with rfl | hd₁
          · simpa [I, S] using hj₁
          · simpa [I, S, hd₁] using hj₁
        have hmem₂ : j ∈ I' d₂ := by
          rcases eq_or_ne d₂ c with rfl | hd₂
          · simpa [I, S] using hj₂
          · simpa [I, S, hd₂] using hj₂
        exact Finset.disjoint_left.mp (hdisj' (Set.mem_univ d₁) (Set.mem_univ d₂) hne) hmem₁ hmem₂
    · ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      refine Fin.cases ⟨c, by simp [I]⟩ (fun j ↦ ?_) i
      obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp (hunion' ▸ Finset.mem_univ j)
      refine ⟨d, ?_⟩; rcases eq_or_ne d c with rfl | hdc
      · simp [I, S, hd]
      · simp [I, S, hdc, hd]
    · intro d; rcases eq_or_ne d c with rfl | hdc
      · simp only [I, S, ↓reduceIte]
        rw [extractSubword_cons_insert_zero_map_succ, hext' d, Function.update_self, hxc]
      · simp only [I, S, hdc, ↓reduceIte]
        rw [extractSubword_cons_map_succ, hext' d, Function.update_of_ne hdc]

/-- Binary specialization of `isInterleavingOf_nil_iff` on `![u, v] : Fin 2 → List α`. -/
theorem isInterleavingOf_pair_nil {u v : List α} :
    IsInterleavingOf ![u, v] [] ↔ u = [] ∧ v = [] := by
  rw [isInterleavingOf_nil_iff, Fin.forall_fin_two]; rfl

/-- Binary head-step characterization on `![u, v] : Fin 2 → List α`. -/
theorem isInterleavingOf_pair_cons {u v : List α} {a : α} {w : List α} :
    IsInterleavingOf ![u, v] (a :: w) ↔
      (∃ u' : List α, u = a :: u' ∧ IsInterleavingOf ![u', v] w) ∨
        (∃ v' : List α, v = a :: v' ∧ IsInterleavingOf ![u, v'] w) := by
  have hupd0 (u' : List α) : Function.update ![u, v] 0 u' = ![u', v] := by
    funext i; refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  have hupd1 (v' : List α) : Function.update ![u, v] 1 v' = ![u, v'] := by
    funext i; refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  rw [isInterleavingOf_cons_iff, Fin.exists_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hupd0, hupd1]

private lemma isInterleavingOf_cons_nil {k : ℕ} {ys : Fin k → List α} {w : List α}
    (h : IsInterleavingOf ys w) : IsInterleavingOf (Fin.cons [] ys) w := by
  obtain ⟨I, hdisj, hunion, hext⟩ := h
  refine ⟨Fin.cons ∅ I, ?_, ?_,
    fun c ↦ Fin.cases (by simp [extractSubword_empty]) (fun j ↦ by simpa using hext j) c⟩
  · intro c₁ _ c₂ _ hne; refine Fin.cases ?_ (fun j₁ ↦ ?_) c₁ hne
    · intro _; simp [Function.onFun]
    · refine Fin.cases (fun _ ↦ by simp [Function.onFun]) (fun j₂ hne' ↦ ?_) c₂
      exact hdisj (Set.mem_univ j₁) (Set.mem_univ j₂) fun h ↦ hne' (congrArg Fin.succ h)
  · ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ i)
    exact ⟨j.succ, by simpa using hj⟩

private lemma isInterleavingOf_cons_append_concatFamily {k : ℕ} (u : List α)
    (ys : Fin k → List α) (h : IsInterleavingOf ys (concatFamily ys)) :
    IsInterleavingOf (Fin.cons u ys) (u ++ concatFamily ys) := by
  induction u with
  | nil => simpa using isInterleavingOf_cons_nil h
  | cons a tl ih =>
    exact isInterleavingOf_cons_iff.mpr ⟨0, tl, rfl, by simpa [Fin.update_cons_zero] using ih⟩

/-- The ordered concatenation `List.concatFamily xs` is always an interleaving of `xs`. -/
theorem isInterleavingOf_concatFamily {n : ℕ} (xs : Fin n → List α) :
    IsInterleavingOf xs (concatFamily xs) := by
  induction n with
  | zero => exact isInterleavingOf_zero_iff.mpr rfl
  | succ k ih =>
    rw [concatFamily_succ]
    have h := isInterleavingOf_cons_append_concatFamily (xs 0) (xs ∘ Fin.succ) (ih (xs ∘ Fin.succ))
    rwa [show Fin.cons (xs 0) (xs ∘ Fin.succ) = xs from Fin.cons_self_tail xs] at h

/-- Every finite family of words `xs : Fin n → List α` admits at least one interleaving. -/
theorem exists_isInterleavingOf {n : ℕ} (xs : Fin n → List α) :
    ∃ w : List α, IsInterleavingOf xs w := ⟨concatFamily xs, isInterleavingOf_concatFamily xs⟩

private lemma perm_cons_concatFamily_update {n : ℕ} (xs : Fin n → List α) (c : Fin n)
    (a : α) (tl : List α) (hxc : xs c = a :: tl) :
    (a :: concatFamily (Function.update xs c tl)).Perm (concatFamily xs) := by
  induction n with
  | zero => exact Fin.elim0 c
  | succ k ih =>
    rw [concatFamily_succ, concatFamily_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) c hxc
    · intro h0
      have htail : Function.update xs 0 tl ∘ Fin.succ = xs ∘ Fin.succ := by ext r; simp
      rw [Function.update_self, htail, h0, cons_append]
    · intro hj
      have h0 : Function.update xs j.succ tl 0 = xs 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j).symm tl xs
      have htail : Function.update xs j.succ tl ∘ Fin.succ =
          Function.update (xs ∘ Fin.succ) j tl := by
        ext r
        rcases eq_or_ne r j with rfl | hr
        · simp
        · simp [Function.comp_apply, Function.update_of_ne hr,
            Function.update_of_ne ((Fin.succ_injective _).ne hr)]
      rw [h0, htail]
      exact perm_middle.symm.trans ((ih (xs ∘ Fin.succ) j hj).append_left (xs 0))

/-- Every interleaving `w` of `xs` is a letter permutation (`List.Perm`) of `concatFamily xs`. -/
theorem IsInterleavingOf.perm_concatFamily {n : ℕ} {xs : Fin n → List α} {w : List α}
    (h : IsInterleavingOf xs w) : w.Perm (concatFamily xs) := by
  induction w generalizing xs with
  | nil =>
    have hnil := isInterleavingOf_nil_iff.mp h
    have hc : concatFamily xs = [] :=
      length_eq_zero_iff.mp (by rw [length_concatFamily]; simp [hnil])
    rw [hc]
  | cons a w ih =>
    obtain ⟨c, tl, hxc, hrest⟩ := isInterleavingOf_cons_iff.mp h
    exact ((ih hrest).cons a).trans (perm_cons_concatFamily_update xs c a tl hxc)

private lemma sum_length_update_cons {n : ℕ} (xs : Fin n → List α) (c : Fin n)
    (a : α) (tl : List α) (hxc : xs c = a :: tl) :
    ∑ d, (Function.update xs c tl d).length + 1 = ∑ d, (xs d).length := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun d ↦ (Function.update xs c tl d).length) (Finset.mem_univ c)
  have h2 := Finset.add_sum_erase Finset.univ (fun d ↦ (xs d).length) (Finset.mem_univ c)
  have herase :
      ∑ d ∈ Finset.univ.erase c, (Function.update xs c tl d).length =
        ∑ d ∈ Finset.univ.erase c, (xs d).length :=
    Finset.sum_congr rfl fun d hd ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
  simp only [Function.update_self, hxc, length_cons] at h1 h2
  omega

section ComputableInterleavings

variable [DecidableEq α]

/-- Fuel-indexed recursive builder for `List.interleavings`: steps each nonempty coordinate
`xs c = a :: tl` by prepending `a` to the recursive interleavings of `Function.update xs c tl`. -/
def interleavingsFuel {n : ℕ} : ℕ → (Fin n → List α) → Finset (List α)
  | 0, _ => {[]}
  | m + 1, xs =>
    Finset.univ.biUnion fun c : Fin n ↦
      match xs c with
      | [] => ∅
      | a :: tl =>
        (interleavingsFuel m (Function.update xs c tl)).map
          ⟨(a :: ·), fun _ _ h ↦ (List.cons.inj h).2⟩

/-- Computable finite set of all interleavings (shuffles) of `xs : Fin n → List α`, built
recursively via the head-step rule over exact fuel `∑ c, (xs c).length`. -/
def interleavings {n : ℕ} (xs : Fin n → List α) : Finset (List α) :=
  interleavingsFuel (∑ c, (xs c).length) xs

/-- Definitional unfolding of `List.interleavings` in terms of `List.interleavingsFuel`. -/
lemma interleavings_def {n : ℕ} (xs : Fin n → List α) :
    interleavings xs = interleavingsFuel (∑ c, (xs c).length) xs := rfl

private lemma mem_interleavingsFuel {n : ℕ} :
    ∀ (m : ℕ) (xs : Fin n → List α), ∑ c, (xs c).length = m →
      ∀ w : List α, w ∈ interleavingsFuel m xs ↔ IsInterleavingOf xs w
  | 0, xs, hm, w => by
    have hnil : ∀ c : Fin n, xs c = [] := fun c ↦
      length_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hm c (Finset.mem_univ c))
    change w ∈ ({[]} : Finset (List α)) ↔ IsInterleavingOf xs w
    rw [Finset.mem_singleton]
    exact ⟨fun h ↦ h ▸ isInterleavingOf_nil_iff.mpr hnil,
      fun hw ↦ length_eq_zero_iff.mp (hw.length_eq_sum.trans hm)⟩
  | m + 1, xs, hm, w => by
    have hnotnil : ¬ ∀ c : Fin n, xs c = [] := fun hall ↦ by
      have : ∑ c, (xs c).length = 0 := by simp [hall]
      omega
    cases w with
    | nil =>
      change [] ∈ (Finset.univ.biUnion _) ↔ IsInterleavingOf xs []
      rw [Finset.mem_biUnion]
      refine ⟨?_, fun hw ↦ absurd (isInterleavingOf_nil_iff.mp hw) hnotnil⟩
      rintro ⟨c, _, hmem⟩
      cases hxc : xs c <;> simp [hxc] at hmem
    | cons b u =>
      change b :: u ∈ (Finset.univ.biUnion _) ↔ IsInterleavingOf xs (b :: u)
      rw [Finset.mem_biUnion, isInterleavingOf_cons_iff]
      constructor
      · rintro ⟨c, _, hmem⟩
        cases hxc : xs c with
        | nil => simp [hxc] at hmem
        | cons a tl =>
          simp only [hxc, Finset.mem_map] at hmem
          obtain ⟨v, hv, hcons⟩ := hmem
          obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
          have hsum := sum_length_update_cons xs c a tl hxc
          exact ⟨c, tl, hxc, (mem_interleavingsFuel m _ (by omega) v).mp hv⟩
      · rintro ⟨c, tl, hxc, hu⟩
        have hsum := sum_length_update_cons xs c b tl hxc
        refine ⟨c, Finset.mem_univ c, ?_⟩
        simp only [hxc, Finset.mem_map]
        exact ⟨u, (mem_interleavingsFuel m _ (by omega) u).mpr hu, rfl⟩

/-- Exact membership characterization of `List.interleavings`: `w ∈ interleavings xs` iff
`IsInterleavingOf xs w`. -/
@[simp, grind =] theorem mem_interleavings {n : ℕ} {xs : Fin n → List α} {w : List α} :
    w ∈ interleavings xs ↔ IsInterleavingOf xs w :=
  mem_interleavingsFuel (∑ c, (xs c).length) xs rfl w

/-- `List.concatFamily xs` always belongs to `List.interleavings xs`. -/
theorem concatFamily_mem_interleavings {n : ℕ} (xs : Fin n → List α) :
    concatFamily xs ∈ interleavings xs := mem_interleavings.mpr (isInterleavingOf_concatFamily xs)

/-- For every finite tuple of words `xs : Fin n → List α`, `List.interleavings xs` is nonempty. -/
theorem interleavings_nonempty {n : ℕ} (xs : Fin n → List α) : (interleavings xs).Nonempty :=
  ⟨concatFamily xs, concatFamily_mem_interleavings xs⟩

@[simp, grind =] theorem interleavings_zero (xs : Fin 0 → List α) : interleavings xs = {[]} := by
  ext; simp

@[simp, grind =] theorem interleavings_one (xs : Fin 1 → List α) : interleavings xs = {xs 0} := by
  ext; simp

/-- When every word in `xs` is empty, `List.interleavings xs` equals `{[]}`. -/
theorem interleavings_eq_singleton_nil_of_forall_nil {n : ℕ} {xs : Fin n → List α}
    (h : ∀ c, xs c = []) : interleavings xs = {[]} := by
  ext w; rw [mem_interleavings, Finset.mem_singleton]
  exact ⟨fun hw ↦ length_eq_zero_iff.mp (hw.length_eq_sum.trans (by simp [h])),
    fun hw ↦ hw ▸ isInterleavingOf_nil_iff.mpr h⟩

/-- Left identity for the binary shuffle finset: `interleavings ![[], v] = {v}`. -/
@[simp, grind =] theorem interleavings_pair_nil_left (v : List α) :
    interleavings ![[], v] = {v} := by
  have hv : IsInterleavingOf ![[], v] v := by
    simpa [concatFamily_succ, concatFamily_one] using isInterleavingOf_concatFamily ![[], v]
  ext w; rw [mem_interleavings, Finset.mem_singleton]
  exact ⟨fun hw ↦ ((hw.sublist 1).eq_of_length
    (by simpa [Fin.sum_univ_two] using hw.length_eq_sum.symm)).symm, fun heq ↦ heq ▸ hv⟩

/-- Right identity for the binary shuffle finset: `interleavings ![u, []] = {u}`. -/
@[simp, grind =] theorem interleavings_pair_nil_right (u : List α) :
    interleavings ![u, []] = {u} := by
  have hu : IsInterleavingOf ![u, []] u := by
    simpa [concatFamily_succ, concatFamily_one] using isInterleavingOf_concatFamily ![u, []]
  ext w; rw [mem_interleavings, Finset.mem_singleton]
  exact ⟨fun hw ↦ ((hw.sublist 0).eq_of_length
    (by simpa [Fin.sum_univ_two] using hw.length_eq_sum.symm)).symm, fun heq ↦ heq ▸ hu⟩

/-- Lothaire's binary shuffle recurrence on `interleavings ![a :: u, b :: v]`. -/
theorem interleavings_pair_cons_cons (a b : α) (u v : List α) :
    interleavings ![a :: u, b :: v] =
      (interleavings ![u, b :: v]).image (a :: ·) ∪
        (interleavings ![a :: u, v]).image (b :: ·) := by
  ext w; cases w with
  | nil => simp [isInterleavingOf_pair_nil]
  | cons c t =>
    simp only [mem_interleavings, isInterleavingOf_pair_cons, Finset.mem_union, Finset.mem_image,
      cons.injEq]
    constructor
    · rintro (⟨_, ⟨rfl, rfl⟩, ht⟩ | ⟨_, ⟨rfl, rfl⟩, ht⟩)
      · exact Or.inl ⟨t, ht, rfl, rfl⟩
      · exact Or.inr ⟨t, ht, rfl, rfl⟩
    · rintro (⟨t', ht', rfl, rfl⟩ | ⟨t', ht', rfl, rfl⟩)
      · exact Or.inl ⟨u, ⟨rfl, rfl⟩, ht'⟩
      · exact Or.inr ⟨v, ⟨rfl, rfl⟩, ht'⟩

end ComputableInterleavings

end WordInterleavings

section ConcreteWitnesses

/-- Concrete nontrivial benchmark on `xs = ![[0, 1], [0, 2]] : Fin 2 → List (Fin 4)` demonstrating
multiple distinct interleavings (`card = 4`), a common supersequence `[0, 1, 2]` outside
`interleavings xs`, strict separation `familySCSLength xs = 3 < 4 = ∑ c, (xs c).length`, and
exact SCS–LCS duality `3 + 1 = 2 + 2`. -/
theorem interleavings_witness_fin4 :
    let xs : Fin 2 → List (Fin 4) := ![[0, 1], [0, 2]]
    ([0, 1, 0, 2] : List (Fin 4)) ∈ interleavings xs ∧
      ([0, 2, 0, 1] : List (Fin 4)) ∈ interleavings xs ∧
      ([0, 1, 0, 2] : List (Fin 4)) ≠ [0, 2, 0, 1] ∧
      (interleavings xs).card = 4 ∧
      IsCommonSuperseq xs [0, 1, 2] ∧
      ([0, 1, 2] : List (Fin 4)) ∉ interleavings xs ∧
      familySCSLength xs = 3 ∧
      familySCSLength xs < ∑ c, (xs c).length ∧
      scsLength ([0, 1] : List (Fin 4)) [0, 2] = 3 ∧
      lcsLength ([0, 1] : List (Fin 4)) [0, 2] = 1 := by
  intro xs
  have heq : interleavings xs =
      ({[0, 1, 0, 2], [0, 0, 1, 2], [0, 0, 2, 1], [0, 2, 0, 1]} : Finset (List (Fin 4))) := by
    simp only [xs, interleavings_pair_cons_cons, interleavings_pair_nil_left,
      interleavings_pair_nil_right]; decide
  have hcs : IsCommonSuperseq xs [0, 1, 2] := by
    rw [isCommonSuperseq_iff, Fin.forall_fin_two]; decide
  have hscs : scsLength ([0, 1] : List (Fin 4)) [0, 2] = 3 := by simp
  have hlcs : lcsLength ([0, 1] : List (Fin 4)) [0, 2] = 1 := by simp
  have hfscs : familySCSLength xs = 3 := (familySCSLength_two [0, 1] [0, 2]).trans hscs
  have hsum : ∑ c, (xs c).length = 4 := by simp [xs, Fin.sum_univ_two]
  exact ⟨by rw [heq]; decide, by rw [heq]; decide, by decide, by rw [heq]; decide,
    hcs, by rw [heq]; decide, hfscs, by omega, hscs, hlcs⟩

end ConcreteWitnesses

end List
