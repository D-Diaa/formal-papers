module

public import PaperLib.Topology.Instances.SequenceMetric
public import Mathlib.Algebra.Free

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite Nonempty Words and the Extended Word Ultrametric Space

Foundational definitions and theorems for finite nonempty words (`FreeSemigroup A`) and the
extended word space `WordExt A` (`A⁺ ∪ A^ℕ`) equipped with its complete dyadic ultrametric:

1. **Finite nonempty word utilities (`FreeSemigroup A`)**: conversions `Combinatorics.wordToList`
   and `Combinatorics.wordOfList`, word reversal `Combinatorics.wordReverse`, prefix splitting
   `Combinatorics.exists_eq_mul_of_lt_length`, the prefix relation `Combinatorics.IsWordPrefix`
   and its factorization characterization `Combinatorics.isWordPrefix_iff_eq_or_exists_mul`, and
   pigeonhole subsequence extractions `Combinatorics.exists_subseq_prefix_mul` and
   `Combinatorics.exists_subseq_mul_reverse_prefix` over finite alphabets.
2. **Extended word space (`Combinatorics.WordExt A`)**: disjoint union of finite nonempty words
   `WordExt.finite w` and one-sided infinite words `WordExt.infinite x`, single-letter embedding
   `WordExt.ofLetter`, `0`-indexed coordinate map `WordExt.coord`, first-letter projection
   `WordExt.firstLetter`, injectivity `WordExt.coord_injective`, and exact image characterization
   `WordExt.range_coord` in `ℕ → Option A`.
3. **Dyadic ultrametric and topology**: complete ultrametric space `WordExt.instMetricSpace`
   induced via `WordExt.coord` from `PiNat.metricSpace`, compactness `WordExt.instCompactSpace`
   over finite alphabets, isolation of finite words (`WordExt.eq_finite_of_dist_lt`,
   `WordExt.isOpen_singleton_finite`, `WordExt.isOpen_range_finite`,
   `WordExt.isClosed_range_infinite`), coordinatewise convergence characterization
   `WordExt.tendsto_iff_forall_coord`, length divergence
   `WordExt.tendsto_length_atTop_of_tendsto_infinite`,
   and the isometric closed embedding `WordExt.isClosedEmbedding_infinite` of `ℕ → A` over a
   discrete alphabet `A`.

## Main declarations

- `Combinatorics.wordToList`, `Combinatorics.wordOfList`, `Combinatorics.wordReverse`,
  `Combinatorics.exists_eq_mul_of_lt_length`, `Combinatorics.IsWordPrefix`,
  `Combinatorics.isWordPrefix_iff_eq_or_exists_mul`, `Combinatorics.exists_subseq_prefix_mul`,
  `Combinatorics.exists_subseq_mul_reverse_prefix`.
- `Combinatorics.WordExt`, `Combinatorics.WordExt.ofLetter`, `Combinatorics.WordExt.coord`,
  `Combinatorics.WordExt.firstLetter`, `Combinatorics.WordExt.coord_injective`,
  `Combinatorics.WordExt.range_coord`.
- `Combinatorics.WordExt.instMetricSpace`, `Combinatorics.WordExt.dist_eq_piNat`,
  `Combinatorics.WordExt.dist_eq_of_ne`, `Combinatorics.WordExt.instIsUltrametricDist`,
  `Combinatorics.WordExt.instCompleteSpace`, `Combinatorics.WordExt.instCompactSpace`,
  `Combinatorics.WordExt.eq_finite_of_dist_lt`, `Combinatorics.WordExt.isOpen_singleton_finite`,
  `Combinatorics.WordExt.isOpen_range_finite`, `Combinatorics.WordExt.isClosed_range_infinite`,
  `Combinatorics.WordExt.tendsto_iff_forall_coord`,
  `Combinatorics.WordExt.eventually_firstLetter_eq_of_tendsto`,
  `Combinatorics.WordExt.tendsto_length_atTop_of_tendsto_infinite`,
  `Combinatorics.WordExt.isometry_infinite`, `Combinatorics.WordExt.continuous_infinite`,
  `Combinatorics.WordExt.isClosedEmbedding_infinite`, `Combinatorics.WordExt.tendsto_infinite_iff`.
-/

public section

open Filter Function Set Topology

namespace Combinatorics

/-! ### 1. Finite Nonempty Words (`FreeSemigroup A`) and Prefixes -/

section Words
variable {A : Type*}

/-- Underlying nonempty list of letters of a finite word `w : FreeSemigroup A`. -/
@[expose] def wordToList (w : FreeSemigroup A) : List A := w.head :: w.tail

/-- Definitional unfolding of `Combinatorics.wordToList`. -/
theorem wordToList_def (w : FreeSemigroup A) : wordToList w = w.head :: w.tail := rfl

@[simp, grind =] theorem wordToList_of (a : A) : wordToList (.of a) = [a] := rfl

@[simp, grind =] theorem wordToList_mul (u v : FreeSemigroup A) :
    wordToList (u * v) = wordToList u ++ wordToList v := rfl

@[simp, grind =] theorem length_wordToList (w : FreeSemigroup A) :
    (wordToList w).length = w.length := by
  simp [wordToList_def, FreeSemigroup.length]

@[simp] theorem wordToList_ne_nil (w : FreeSemigroup A) : wordToList w ≠ [] :=
  List.cons_ne_nil _ _

/-- `Combinatorics.wordToList` is injective. -/
theorem wordToList_injective : Injective (wordToList (A := A)) := fun _ _ h ↦
  FreeSemigroup.ext (List.cons.inj h).1 (List.cons.inj h).2

@[simp, grind =] theorem wordToList_inj {u v : FreeSemigroup A} :
    wordToList u = wordToList v ↔ u = v := wordToList_injective.eq_iff

/-- Construct a finite word in `FreeSemigroup A` from a nonempty list `l : List A`. -/
@[expose] def wordOfList (l : List A) (hl : l ≠ []) : FreeSemigroup A := ⟨l.head hl, l.tail⟩

/-- Definitional unfolding of `Combinatorics.wordOfList`. -/
theorem wordOfList_def (l : List A) (hl : l ≠ []) : wordOfList l hl = ⟨l.head hl, l.tail⟩ := rfl

@[simp, grind =] theorem wordToList_wordOfList (l : List A) (hl : l ≠ []) :
    wordToList (wordOfList l hl) = l := by
  cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl

@[simp, grind =] theorem wordOfList_wordToList (w : FreeSemigroup A) :
    wordOfList (wordToList w) (wordToList_ne_nil w) = w :=
  wordToList_injective (wordToList_wordOfList _ _)

@[simp, grind =] theorem length_wordOfList (l : List A) (hl : l ≠ []) :
    (wordOfList l hl).length = l.length := by
  rw [← length_wordToList, wordToList_wordOfList]

@[simp, grind =] theorem head_wordOfList (l : List A) (hl : l ≠ []) :
    (wordOfList l hl).head = l.head hl := rfl

/-- Reversal of a finite nonempty word `w : FreeSemigroup A`. -/
@[expose] def wordReverse (w : FreeSemigroup A) : FreeSemigroup A :=
  wordOfList (wordToList w).reverse (List.reverse_ne_nil_iff.mpr (wordToList_ne_nil w))

/-- Definitional unfolding of `Combinatorics.wordReverse`. -/
theorem wordReverse_def (w : FreeSemigroup A) :
    wordReverse w =
      wordOfList (wordToList w).reverse (List.reverse_ne_nil_iff.mpr (wordToList_ne_nil w)) := rfl

@[simp, grind =] theorem wordToList_wordReverse (w : FreeSemigroup A) :
    wordToList (wordReverse w) = (wordToList w).reverse := wordToList_wordOfList _ _

@[simp, grind =] theorem wordReverse_of (a : A) : wordReverse (.of a) = .of a :=
  wordToList_injective (by simp)

@[simp, grind =] theorem wordReverse_mul (u v : FreeSemigroup A) :
    wordReverse (u * v) = wordReverse v * wordReverse u := wordToList_injective (by simp)

@[simp] theorem wordReverse_wordReverse (w : FreeSemigroup A) : wordReverse (wordReverse w) = w :=
  wordToList_injective (by simp)

@[simp, grind =] theorem length_wordReverse (w : FreeSemigroup A) :
    (wordReverse w).length = w.length := by
  rw [← length_wordToList, wordToList_wordReverse, List.length_reverse, length_wordToList]

/-- Split a finite word `u` with `0 < n < u.length` into a length-`n` prefix and suffix. -/
theorem exists_eq_mul_of_lt_length {u : FreeSemigroup A} {n : ℕ} (hn0 : 0 < n) (hn : n < u.length) :
    ∃ v w : FreeSemigroup A, v.length = n ∧ u = v * w := by
  have htake : (wordToList u).take n ≠ [] := fun h ↦ by
    have hlen := congrArg List.length h
    simp only [List.length_take, length_wordToList, List.length_nil] at hlen; omega
  have hdrop : (wordToList u).drop n ≠ [] := fun h ↦ by
    have hlen := congrArg List.length h
    simp only [List.length_drop, length_wordToList, List.length_nil] at hlen; omega
  exact ⟨wordOfList ((wordToList u).take n) htake, wordOfList ((wordToList u).drop n) hdrop,
    by simp [Nat.min_eq_left hn.le], wordToList_injective (by simp [List.take_append_drop])⟩

/-- A finite nonempty word `u` is a prefix of `v` if `wordToList u <+: wordToList v`. -/
@[expose] def IsWordPrefix (u v : FreeSemigroup A) : Prop := wordToList u <+: wordToList v

/-- Definitional unfolding of `Combinatorics.IsWordPrefix`. -/
theorem isWordPrefix_def (u v : FreeSemigroup A) :
    IsWordPrefix u v = (wordToList u <+: wordToList v) := rfl

@[simp, grind =] theorem isWordPrefix_iff {u v : FreeSemigroup A} :
    IsWordPrefix u v ↔ wordToList u <+: wordToList v := Iff.rfl

/-- A word `u` is a prefix of `v` iff `v = u` or `v = u * c` for some `c : FreeSemigroup A`. -/
theorem isWordPrefix_iff_eq_or_exists_mul {u v : FreeSemigroup A} :
    IsWordPrefix u v ↔ v = u ∨ ∃ c : FreeSemigroup A, v = u * c := by
  rw [isWordPrefix_iff]; constructor
  · rintro ⟨t, ht⟩; cases t with
    | nil => rw [List.append_nil] at ht; exact .inl (wordToList_injective ht.symm)
    | cons a l => exact .inr ⟨wordOfList (a :: l) (List.cons_ne_nil a l),
        wordToList_injective (by simpa using ht.symm)⟩
  · rintro (rfl | ⟨c, rfl⟩)
    · exact List.prefix_refl _
    · rw [wordToList_mul]; exact List.prefix_append _ _

/-- From any sequence `u` of words over a finite alphabet `X` with `(u n).length → ∞`, extract a
subsequence factoring as `x_0 ... x_n * w_n`. -/
theorem exists_subseq_prefix_mul {X : Type*} [Finite X] {u : ℕ → FreeSemigroup X}
    (hu : Tendsto (fun n ↦ (u n).length) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → X) (w : ℕ → FreeSemigroup X),
      StrictMono φ ∧
      ∀ n : ℕ, u (φ n) = wordOfList (List.ofFn fun i : Fin (n + 1) ↦ x i) (by simp) * w n := by
  classical
  have hstep : ∀ (m : ℕ) (S : {S : Set ℕ // S.Infinite}),
      ∃ (T : {T : Set ℕ // T.Infinite}) (a : X),
        T.1 ⊆ S.1 ∧ ∀ k ∈ T.1, m + 2 ≤ (u k).length ∧ (wordToList (u k))[m]? = some a := by
    intro m ⟨S, hS⟩; obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually_ge_atTop (m + 2))
    let S' := S \ Set.Iio N; have hS' : S'.Infinite := hS.sdiff (Set.finite_Iio N)
    have hlen_ge : ∀ k ∈ S', m + 2 ≤ (u k).length := fun k hk ↦ hN k (Nat.le_of_not_lt hk.2)
    have _ : Infinite S' := hS'.to_subtype
    let letterAt : S' → X := fun k ↦
      (wordToList (u k.1))[m]'(by rw [length_wordToList]; have := hlen_ge k.1 k.2; omega)
    obtain ⟨a, ha_inf⟩ := Finite.exists_infinite_fiber letterAt
    let T : Set ℕ := Subtype.val '' (letterAt ⁻¹' {a})
    refine ⟨⟨T, (Set.infinite_coe_iff.mp ha_inf).image Subtype.coe_injective.injOn⟩, a, ?_, ?_⟩
    · rintro _ ⟨k, -, rfl⟩; exact k.2.1
    · rintro _ ⟨k, hk, rfl⟩; refine ⟨hlen_ge k.1 k.2, ?_⟩
      rw [List.getElem?_eq_getElem (by rw [length_wordToList]; have := hlen_ge k.1 k.2; omega)]
      exact congrArg some (mem_preimage.mp hk)
  choose nextSet nextLetter hsub hprop using hstep
  let chain : ℕ → {S : Set ℕ // S.Infinite} :=
    Nat.rec ⟨univ, infinite_univ⟩ fun m S ↦ nextSet m S
  let x : ℕ → X := fun m ↦ nextLetter m (chain m)
  have hchain_anti : ∀ {i j : ℕ}, i ≤ j → (chain j).1 ⊆ (chain i).1 := by
    intro i j hij; induction j, hij using Nat.le_induction with
    | base => exact Subset.rfl | succ j _ ih => exact (hsub j (chain j)).trans ih
  let φ : ℕ → ℕ := Nat.rec (chain 1).2.nonempty.some fun n prev ↦
    ((chain (n + 2)).2.sdiff (Set.finite_Iic prev)).nonempty.some
  have hφ_mem : ∀ n : ℕ, φ n ∈ (chain (n + 1)).1 := fun n ↦ by
    cases n with
    | zero => exact (chain 1).2.nonempty.some_mem
    | succ n => exact (((chain (n + 2)).2.sdiff (Set.finite_Iic (φ n))).nonempty.some_mem).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_not_ge (((chain (n + 2)).2.sdiff (Set.finite_Iic (φ n))).nonempty.some_mem).2
  have hlen_φ : ∀ n : ℕ, n + 2 ≤ (u (φ n)).length := fun n ↦
    (hprop n (chain n) (φ n) (hφ_mem n)).1
  have hdrop_ne : ∀ n : ℕ, (wordToList (u (φ n))).drop (n + 1) ≠ [] := fun n hnil ↦ by
    have hlen := congrArg List.length hnil
    simp only [List.length_drop, length_wordToList, List.length_nil] at hlen
    have := hlen_φ n; omega
  refine ⟨φ, x, fun n ↦ wordOfList ((wordToList (u (φ n))).drop (n + 1)) (hdrop_ne n),
    hφ_mono, fun n ↦ wordToList_injective ?_⟩
  rw [wordToList_mul, wordToList_wordOfList, wordToList_wordOfList]
  have hlen_u : n + 1 ≤ (wordToList (u (φ n))).length := by
    rw [length_wordToList]; have := hlen_φ n; omega
  have htake : List.ofFn (fun i : Fin (n + 1) ↦ x i) =
      (wordToList (u (φ n))).take (n + 1) := by
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_take, Nat.min_eq_left hlen_u])
      fun i hi1 _ ↦ ?_
    rw [List.length_ofFn] at hi1
    have hcoord := (hprop i (chain i) (φ n) (hchain_anti (Nat.succ_le_of_lt hi1) (hφ_mem n))).2
    rw [List.getElem?_eq_getElem (by omega)] at hcoord
    rw [List.getElem_ofFn, List.getElem_take]; exact (Option.some.inj hcoord).symm
  rw [htake, List.take_append_drop]

/-- Reverse form of `Combinatorics.exists_subseq_prefix_mul`: extract a subsequence factoring as
`w_n * x_n ... x_0`. -/
theorem exists_subseq_mul_reverse_prefix {X : Type*} [Finite X] {u : ℕ → FreeSemigroup X}
    (hu : Tendsto (fun n ↦ (u n).length) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → X) (w : ℕ → FreeSemigroup X),
      StrictMono φ ∧
      ∀ n : ℕ, u (φ n) =
        w n * wordReverse (wordOfList (List.ofFn fun i : Fin (n + 1) ↦ x i) (by simp)) := by
  obtain ⟨φ, x, w', hφ, hw'⟩ := exists_subseq_prefix_mul (u := fun n ↦ wordReverse (u n))
    (by simpa only [length_wordReverse] using hu)
  exact ⟨φ, x, fun n ↦ wordReverse (w' n), hφ, fun n ↦ by
    simpa only [wordReverse_wordReverse, wordReverse_mul] using congrArg wordReverse (hw' n)⟩

end Words

/-! ### 2. Extended Word Space (`WordExt A`) -/

/-- Extended word space `A⁺ ∪ A^ℕ` consisting of finite nonempty words (`FreeSemigroup A`) and
one-sided infinite words (`ℕ → A`). -/
inductive WordExt (A : Type*)
  | /-- Embedding of a finite nonempty word into `WordExt A`. -/ finite (w : FreeSemigroup A)
  | /-- Embedding of a one-sided infinite word into `WordExt A`. -/ infinite (x : ℕ → A)

namespace WordExt

section Coords
variable {A : Type*}

/-- A single letter `a : A` viewed as a length-`1` finite word in `WordExt A`. -/
@[expose] def ofLetter (a : A) : WordExt A := .finite (.of a)

/-- Definitional unfolding of `Combinatorics.WordExt.ofLetter`. -/
theorem ofLetter_def (a : A) : ofLetter a = .finite (.of a) := rfl

/-- The `0`-indexed `k`-th coordinate of an extended word (`none` past the end of a finite word). -/
@[expose] def coord : WordExt A → ℕ → Option A
  | .finite w, k => (wordToList w)[k]? | .infinite x, k => some (x k)

/-- Definitional unfolding of `Combinatorics.WordExt.coord`. -/
theorem coord_def (u : WordExt A) (k : ℕ) :
    u.coord k =
      match u with | .finite w => (wordToList w)[k]? | .infinite x => some (x k) := by
  cases u <;> rfl

@[simp, grind =] theorem coord_finite (w : FreeSemigroup A) (k : ℕ) :
    (finite w).coord k = (wordToList w)[k]? := rfl

@[simp, grind =] theorem coord_infinite (x : ℕ → A) (k : ℕ) :
    (infinite x).coord k = some (x k) := rfl

/-- First letter (`0`-th coordinate) of an extended word `u : WordExt A`. -/
@[expose] def firstLetter : WordExt A → A
  | .finite w => w.head | .infinite x => x 0

/-- Definitional unfolding of `Combinatorics.WordExt.firstLetter`. -/
theorem firstLetter_def (u : WordExt A) :
    u.firstLetter = match u with | .finite w => w.head | .infinite x => x 0 := rfl

@[simp, grind =] theorem firstLetter_finite (w : FreeSemigroup A) :
    (finite w).firstLetter = w.head := rfl

@[simp, grind =] theorem firstLetter_infinite (x : ℕ → A) :
    (infinite x).firstLetter = x 0 := rfl

@[simp, grind =] theorem firstLetter_ofLetter (a : A) : (ofLetter a).firstLetter = a := rfl

@[simp, grind =] theorem coord_zero_eq_some_firstLetter (u : WordExt A) :
    u.coord 0 = some u.firstLetter := by cases u <;> rfl

private lemma coord_eq_none_of_le {u : WordExt A} {m k : ℕ} (hm : u.coord m = none)
    (hmk : m ≤ k) : u.coord k = none := by
  cases u with
  | finite w => simp only [coord_finite, List.getElem?_eq_none_iff] at hm ⊢; exact hm.trans hmk
  | infinite _ => simp at hm

/-- `WordExt.coord` is injective. -/
theorem coord_injective : Injective (coord (A := A)) := by
  intro u v h; cases u with
  | finite w₁ => cases v with
    | finite w₂ =>
      exact congrArg finite (wordToList_injective (List.ext_getElem? fun k ↦ congrFun h k))
    | infinite _ => have hk := congrFun h (wordToList w₁).length; simp at hk
  | infinite x => cases v with
    | finite w₂ => have hk := congrFun h (wordToList w₂).length; simp at hk
    | infinite y => exact congrArg infinite (funext fun k ↦ Option.some.inj (congrFun h k))

@[simp, grind =] theorem coord_inj {u v : WordExt A} : u.coord = v.coord ↔ u = v :=
  coord_injective.eq_iff

/-- Exact range of `WordExt.coord` inside `ℕ → Option A`. -/
theorem range_coord :
    range (coord (A := A)) =
      {z : ℕ → Option A | z 0 ≠ none ∧ ∀ k, z k = none → z (k + 1) = none} := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩; refine ⟨?_, fun k hk ↦ coord_eq_none_of_le hk (Nat.le_succ k)⟩
    rw [coord_zero_eq_some_firstLetter]; simp
  · rintro z ⟨hz0, hstep⟩
    have hnone_le : ∀ {m k : ℕ}, z m = none → m ≤ k → z k = none := by
      intro m k hm hmk; induction k, hmk using Nat.le_induction with
      | base => exact hm | succ k _ ih => exact hstep k ih
    classical
    by_cases hex : ∃ k, z k = none
    · set N := Nat.find hex; have hN_none : z N = none := Nat.find_spec hex
      have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ hz0 (h0 ▸ hN_none)
      have hlt_some : ∀ i : Fin N, (z i.1).isSome := fun i ↦
        Option.isSome_iff_ne_none.mpr (Nat.find_min hex i.2)
      let a : Fin N → A := fun i ↦ (z i.1).get (hlt_some i)
      refine ⟨.finite (wordOfList (List.ofFn a) (by simp [hN_pos.ne'])), funext fun k ↦ ?_⟩
      simp only [coord_finite, wordToList_wordOfList]; rcases lt_or_ge k N with hk | hk
      · rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_ofFn]
        exact Option.some_get (hlt_some ⟨k, hk⟩)
      · rw [List.getElem?_eq_none (by simpa using hk), hnone_le hN_none hk]
    · push Not at hex
      have hsome : ∀ k, (z k).isSome := fun k ↦ Option.isSome_iff_ne_none.mpr (hex k)
      exact ⟨.infinite fun k ↦ (z k).get (hsome k),
        funext fun k ↦ by simp [Option.some_get (hsome k)]⟩
end Coords

section Metric

@[instance_reducible]
private noncomputable def coordAmbientMetric (A : Type*) : MetricSpace (ℕ → Option A) :=
  @PiNat.metricSpace (fun _ : ℕ ↦ Option A) (fun _ ↦ ⊥)
    (fun _ ↦ @DiscreteTopology.mk (Option A) ⊥ rfl)

private lemma isClosed_range_coord_ambient (A : Type*) :
    @IsClosed (ℕ → Option A) (coordAmbientMetric A).toUniformSpace.toTopologicalSpace
      (range (coord (A := A))) := by
  change @IsClosed (ℕ → Option A) (@Pi.topologicalSpace ℕ (fun _ ↦ Option A) (fun _ ↦ ⊥))
    (range (coord (A := A)))
  let _ : TopologicalSpace (Option A) := ⊥; have _ : DiscreteTopology (Option A) := ⟨rfl⟩
  rw [range_coord]
  have h0 : IsClosed {z : ℕ → Option A | z 0 ≠ none} := by
    change IsClosed ((fun z : ℕ → Option A ↦ z 0) ⁻¹' ({none}ᶜ : Set (Option A)))
    exact (isClosed_discrete _).preimage (continuous_apply 0)
  have hstep : IsClosed {z : ℕ → Option A | ∀ k, z k = none → z (k + 1) = none} := by
    have heq : {z : ℕ → Option A | ∀ k, z k = none → z (k + 1) = none} =
        ⋂ k : ℕ, (fun z : ℕ → Option A ↦ (z k, z (k + 1))) ⁻¹'
          {p : Option A × Option A | p.1 = none → p.2 = none} := by ext z; simp
    rw [heq]; exact isClosed_iInter fun k ↦
      (isClosed_discrete _).preimage ((continuous_apply k).prodMk (continuous_apply (k + 1)))
  exact h0.inter hstep

/-- Complete dyadic word ultrametric on `WordExt A`, induced by `WordExt.coord` from
`PiNat.metricSpace` on `ℕ → Option A` with discrete fiber topology. -/
noncomputable instance instMetricSpace (A : Type*) : MetricSpace (WordExt A) :=
  MetricSpace.induced (coord (A := A)) coord_injective
    (@PiNat.metricSpace (fun _ : ℕ ↦ Option A) (fun _ ↦ ⊥)
      (fun _ ↦ @DiscreteTopology.mk (Option A) ⊥ rfl))

variable {A : Type*}

/-- Distance in `WordExt A` coincides definitionally with `PiNat.dist` on `coord`. -/
theorem dist_eq_piNat (u v : WordExt A) :
    dist u v = @dist (ℕ → Option A) PiNat.dist u.coord v.coord := rfl

/-- For distinct extended words `u ≠ v`, `dist u v = 1 / 2 ^ PiNat.firstDiff u.coord v.coord`. -/
theorem dist_eq_of_ne {u v : WordExt A} (h : u ≠ v) :
    dist u v = 1 / 2 ^ PiNat.firstDiff u.coord v.coord := by
  rw [dist_eq_piNat, PiNat.dist_eq_of_ne (coord_injective.ne h), one_div_pow]

/-- `WordExt A` is an ultrametric space. -/
instance instIsUltrametricDist : IsUltrametricDist (WordExt A) :=
  ⟨fun u v w ↦ PiNat.dist_triangle_nonarch u.coord v.coord w.coord⟩

private lemma isometry_coord :
    @Isometry (WordExt A) (ℕ → Option A) _ (coordAmbientMetric A).toPseudoEMetricSpace
      (coord (A := A)) :=
  @Isometry.of_dist_eq (WordExt A) (ℕ → Option A) _ (coordAmbientMetric A).toPseudoMetricSpace
    (coord (A := A)) fun _ _ ↦ rfl

private lemma isClosedEmbedding_coord :
    @Topology.IsClosedEmbedding (WordExt A) (ℕ → Option A) _
      (coordAmbientMetric A).toUniformSpace.toTopologicalSpace (coord (A := A)) := by
  let _ : MetricSpace (ℕ → Option A) := coordAmbientMetric A
  exact ⟨isometry_coord.isEmbedding, isClosed_range_coord_ambient A⟩

/-- `WordExt A` is a complete metric space. -/
instance instCompleteSpace : CompleteSpace (WordExt A) := by
  let _ : MetricSpace (ℕ → Option A) := coordAmbientMetric A
  have _ : CompleteSpace (ℕ → Option A) := @PiNat.completeSpace (fun _ ↦ Option A) (fun _ ↦ ⊥)
    (fun _ ↦ @DiscreteTopology.mk (Option A) ⊥ rfl)
  exact (completeSpace_iff_isComplete_range isometry_coord.isUniformInducing).mpr
    (isClosed_range_coord_ambient A).isComplete

/-- Over a finite alphabet `A`, the extended word space `WordExt A` is compact. -/
instance instCompactSpace [Finite A] : CompactSpace (WordExt A) := by
  have _ : @CompactSpace (ℕ → Option A)
      (coordAmbientMetric A).toUniformSpace.toTopologicalSpace :=
    @Pi.compactSpace ℕ (fun _ ↦ Option A) (fun _ ↦ ⊥) (fun _ ↦ @Finite.compactSpace _ ⊥ _)
  let _ : TopologicalSpace (ℕ → Option A) :=
    (coordAmbientMetric A).toUniformSpace.toTopologicalSpace
  exact isClosedEmbedding_coord.compactSpace

private lemma coord_eq_of_dist_lt {u v : WordExt A} {n : ℕ} (h : dist u v < (1 / 2 : ℝ) ^ n)
    {i : ℕ} (hi : i ≤ n) : u.coord i = v.coord i := PiNat.apply_eq_of_dist_lt h hi

/-- Every open ball of radius `(1 / 2) ^ w.length` around `.finite w` reduces to `{.finite w}`. -/
theorem eq_finite_of_dist_lt {w : FreeSemigroup A} {v : WordExt A}
    (h : dist (.finite w) v < (1 / 2 : ℝ) ^ w.length) : v = .finite w := by
  apply coord_injective; funext k; rcases le_or_gt k w.length with hk | hk
  · exact (coord_eq_of_dist_lt h hk).symm
  · have hnone_w : (finite w).coord w.length = none := by simp
    have hnone_v : v.coord w.length = none := by rw [← coord_eq_of_dist_lt h le_rfl, hnone_w]
    rw [coord_eq_none_of_le hnone_v hk.le, coord_eq_none_of_le hnone_w hk.le]

/-- Every finite-word singleton `{.finite w}` is open in `WordExt A`. -/
theorem isOpen_singleton_finite (w : FreeSemigroup A) :
    IsOpen ({WordExt.finite w} : Set (WordExt A)) := by
  refine Metric.isOpen_iff.mpr fun u hu ↦ ?_
  rcases eq_of_mem_singleton hu with rfl
  refine ⟨(1 / 2 : ℝ) ^ w.length, by positivity, fun v hv ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hv; exact mem_singleton_iff.mpr (eq_finite_of_dist_lt hv)

/-- The set of all finite words is open in `WordExt A`. -/
theorem isOpen_range_finite : IsOpen (range (finite (A := A))) := by
  have heq : range (finite (A := A)) = ⋃ w : FreeSemigroup A, {finite w} := by
    ext u; simp [eq_comm]
  rw [heq]; exact isOpen_iUnion isOpen_singleton_finite

/-- The set of infinite words is closed in `WordExt A`. -/
theorem isClosed_range_infinite : IsClosed (range (infinite (A := A))) := by
  have heq : range (infinite (A := A)) = (range (finite (A := A)))ᶜ := by
    ext u; cases u <;> simp
  rw [heq]; exact isOpen_range_finite.isClosed_compl

/-- Convergence in `WordExt A` is equivalent to eventual coordinatewise stationarity. -/
theorem tendsto_iff_forall_coord {ι : Type*} {seq : ι → WordExt A} {l : Filter ι}
    {v : WordExt A} :
    Tendsto seq l (𝓝 v) ↔ ∀ k, ∀ᶠ n in l, (seq n).coord k = v.coord k := by
  let _ : TopologicalSpace (Option A) := ⊥
  have _ : DiscreteTopology (Option A) := ⟨rfl⟩
  let _ : TopologicalSpace (ℕ → Option A) :=
    (coordAmbientMetric A).toUniformSpace.toTopologicalSpace
  rw [isClosedEmbedding_coord.isEmbedding.tendsto_nhds_iff]
  change @Tendsto ι (ℕ → Option A) (coord ∘ seq) l
    (@nhds (ℕ → Option A) Pi.topologicalSpace v.coord) ↔ _
  rw [tendsto_pi_nhds]; exact forall_congr' fun _ ↦ by rw [nhds_discrete, tendsto_pure]; rfl

/-- If `seq` converges to `v` in `WordExt A`, then `(seq n).firstLetter = v.firstLetter`
eventually. -/
theorem eventually_firstLetter_eq_of_tendsto {ι : Type*} {seq : ι → WordExt A} {l : Filter ι}
    {v : WordExt A} (h : Tendsto seq l (𝓝 v)) :
    ∀ᶠ n in l, (seq n).firstLetter = v.firstLetter := by
  filter_upwards [(tendsto_iff_forall_coord.mp h) 0] with n hn; simpa using hn

/-- If a sequence of finite words `.finite (w n)` converges to an infinite word `.infinite x`,
then `(w n).length` tends to infinity. -/
theorem tendsto_length_atTop_of_tendsto_infinite {w : ℕ → FreeSemigroup A} {x : ℕ → A}
    (h : Tendsto (fun n ↦ finite (w n)) atTop (𝓝 (.infinite x))) :
    Tendsto (fun n ↦ (w n).length) atTop atTop := by
  refine tendsto_atTop.mpr fun K ↦ ?_
  filter_upwards [(tendsto_iff_forall_coord.mp h) K] with n hn
  simp only [coord_finite, coord_infinite] at hn
  have hlt : K < (wordToList (w n)).length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hn; simp at hn
  rw [length_wordToList] at hlt; exact hlt.le

section DiscreteAlphabet
variable [TopologicalSpace A] [DiscreteTopology A]

/-- `WordExt.infinite` is an isometry from `(ℕ → A, PiNat.metricSpace)` into `WordExt A`. -/
theorem isometry_infinite :
    @Isometry (ℕ → A) (WordExt A) PiNat.metricSpace.toPseudoEMetricSpace _
      (infinite (A := A)) := by
  refine @Isometry.of_dist_eq (ℕ → A) (WordExt A) PiNat.metricSpace.toPseudoMetricSpace _
    (infinite (A := A)) fun x y ↦ ?_
  rcases eq_or_ne x y with rfl | hne
  · exact (dist_self _).trans (PiNat.dist_self x).symm
  · have hne' : (infinite x).coord ≠ (infinite y).coord :=
      coord_injective.ne fun h ↦ hne (by cases h; rfl)
    rw [dist_eq_piNat, PiNat.dist_eq_of_ne hne']
    change _ = @dist (ℕ → A) PiNat.dist x y
    rw [PiNat.dist_eq_of_ne hne]; congr 1; apply le_antisymm
    · rw [← PiNat.mem_cylinder_iff_le_firstDiff hne]
      intro i hi; exact Option.some.inj (PiNat.apply_eq_of_lt_firstDiff hi)
    · rw [← PiNat.mem_cylinder_iff_le_firstDiff hne']
      intro i hi; simp [PiNat.apply_eq_of_lt_firstDiff hi]

/-- Over a discrete alphabet `A`, `WordExt.infinite : (ℕ → A) → WordExt A` is continuous. -/
@[fun_prop] theorem continuous_infinite : Continuous (infinite (A := A)) := by
  let _ : MetricSpace (ℕ → A) := PiNat.metricSpace
  exact isometry_infinite.continuous

/-- Over a discrete alphabet `A`, `WordExt.infinite : (ℕ → A) → WordExt A` is a closed
topological embedding. -/
theorem isClosedEmbedding_infinite : Topology.IsClosedEmbedding (infinite (A := A)) := by
  let _ : MetricSpace (ℕ → A) := PiNat.metricSpace
  exact ⟨isometry_infinite.isEmbedding, isClosed_range_infinite⟩

/-- Over a discrete alphabet `A`, convergence of infinite words in `WordExt A` is equivalent to
convergence in `ℕ → A`. -/
@[simp] theorem tendsto_infinite_iff {ι : Type*} {seq : ι → ℕ → A} {l : Filter ι} {x : ℕ → A} :
    Tendsto (fun n ↦ infinite (seq n)) l (𝓝 (.infinite x)) ↔ Tendsto seq l (𝓝 x) :=
  isClosedEmbedding_infinite.isEmbedding.tendsto_nhds_iff.symm

end DiscreteAlphabet
end Metric
end WordExt
end Combinatorics
