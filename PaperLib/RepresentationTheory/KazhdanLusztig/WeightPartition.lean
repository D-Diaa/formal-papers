module

public import PaperLib.Combinatorics.Young.HookSum

/-!
# Weight Compositions, Dominance Orders, and Horizontal-Cut Block-Shifted Partitions

This module develops weak weight compositions, ordered weight partitions, partial-sum dominance
orders, canonical `Nat.Partition` and `YoungDiagram` equivalences (bridging directly to
`Nat.Partition.Dominates` in `TauCeti`), adjacent-row raising operations, and Lyle–Mathas / Donkin
horizontal-cut block-shifted partitions:

1. **Weight compositions and adjacent-row raising (`WeightComp`, `raisedWeightComp`)**: weak
   compositions `WeightComp n` represented by nonnegative part lists summing to `n`, partial-sum
   dominance `WeightComp.Dominates`, strict `Composition` embedding, nontriviality and non-tautology
   witnesses, and adjacent-row raising `raisedWeightComp`.
2. **Ordered weight partitions and `YoungDiagram` / `TauCeti` dominance bridges
   (`WeightPart`, `WeightPart.toYoungDiagram_dominates_iff`,
   `WeightPart.toPartition_dominates_iff`)**: ordered partitions `WeightPart n` with canonical
   equivalences `WeightPart.equivPartition : WeightPart n ≃ Nat.Partition n` and
   `WeightPart.equivYoungDiagram : WeightPart n ≃ {μ : YoungDiagram // μ.card = n}`, direct
   compatibility `ξ.toPartition.Dominates μ.toPartition ↔ ξ.Dominates μ` with
   `Nat.Partition.Dominates` from `TauCeti.Combinatorics.Enumerative.Partition.Dominance`, and
   antisymmetry `WeightPart.Dominates.antisymm`.
3. **Horizontal-cut block-shifted partitions (`blockShiftSize`, `blockAlpha`, `blockBeta`)**:
   Lyle–Mathas / Donkin source and target partitions of size `2 * n + μ.length * ξ.part 0` for
   `ξ.Dominates μ`, their closed-form length and part formulas, and dominance preservation
   `blockBeta_dominates_blockAlpha` (and `toPartition_blockBeta_dominates_blockAlpha`).

## Main declarations

* `WeightComp`, `WeightComp.ofComposition`, `WeightComp.length`, `WeightComp.part`,
  `WeightComp.Dominates`, `raisedWeightComp`: weak compositions of `n`, dominance, and adjacent-row
  raising operations.
* `WeightPart`, `WeightPart.equivPartition`, `WeightPart.toYoungDiagram`,
  `WeightPart.equivYoungDiagram`, `WeightPart.Dominates`,
  `WeightPart.toYoungDiagram_dominates_iff`, `WeightPart.toPartition_dominates_iff`,
  `WeightPart.Dominates.antisymm`: ordered partitions of `n`, canonical `Nat.Partition` and
  `YoungDiagram` bijections, and direct bridges to `YoungDiagram` and `TauCeti` dominance.
* `blockShiftSize`, `blockAlpha`, `blockBeta`, `blockBeta_dominates_blockAlpha`,
  `toPartition_blockBeta_dominates_blockAlpha`: horizontal-cut block-shifted partitions and
  dominance preservation.
-/

@[expose] public section

section WeightCompositions

/-- A weight composition (weak composition) `ν = (ν₀, …, ν_{ℓ(ν) - 1})` of `n ∈ ℕ`, represented by
a list of nonnegative integer parts whose sum equals `n`. -/
@[ext]
structure WeightComp (n : ℕ) where
  /-- The list of nonnegative integer parts of the weight composition. -/
  parts : List ℕ
  /-- The parts of the weight composition sum to `n`. -/
  sum_parts : parts.sum = n

namespace WeightComp

variable {n : ℕ}

/-- Explicit kernel-reducible `DecidableEq` instance on `WeightComp`. -/
@[instance_reducible, instance]
def instDecidableEq : DecidableEq (WeightComp n) :=
  fun a b ↦ decidable_of_iff (a.parts = b.parts) WeightComp.ext_iff.symm

/-- Canonical embedding of a strict Mathlib `Composition` of `n` into `WeightComp`. -/
def ofComposition (c : Composition n) : WeightComp n := ⟨c.blocks, c.blocks_sum⟩

/-- The parts list of `WeightComp.ofComposition c` equals `c.blocks`. -/
@[simp, grind =]
lemma parts_ofComposition (c : Composition n) :
    (ofComposition c).parts = c.blocks := rfl

/-- The length `ℓ(ν)` of a weight composition `ν`, equal to the number of its parts. -/
def length (ν : WeightComp n) : ℕ := ν.parts.length

/-- Definitional formula for `WeightComp.length`. -/
lemma length_def (ν : WeightComp n) : ν.length = ν.parts.length := rfl

/-- The length of `WeightComp.ofComposition c` equals `c.length`. -/
@[simp, grind =]
lemma length_ofComposition (c : Composition n) :
    (ofComposition c).length = c.length := rfl

/-- The `i`-th part `νᵢ` (`0`-indexed) of a weight composition `ν`, defaulting to `0` for
`i ≥ ℓ(ν)`. -/
def part (ν : WeightComp n) (i : ℕ) : ℕ := ν.parts.getD i 0

/-- Definitional formula for `WeightComp.part`. -/
lemma part_def (ν : WeightComp n) (i : ℕ) : ν.part i = ν.parts.getD i 0 := rfl

/-- Within bounds `i < ν.parts.length`, `ν.part i` equals the indexed list element `ν.parts[i]`. -/
lemma part_eq_getElem (ν : WeightComp n) {i : ℕ} (hi : i < ν.parts.length) :
    ν.part i = ν.parts[i] := by
  simp [part_def, hi]

/-- Beyond the length `ν.length ≤ i`, the part `ν.part i` vanishes. -/
@[simp]
lemma part_eq_zero_of_le (ν : WeightComp n) {i : ℕ} (hi : ν.length ≤ i) : ν.part i = 0 := by
  have hi' : ν.parts.length ≤ i := ν.length_def ▸ hi
  simp [part, hi']

private lemma sum_range_getD_eq_sum (l : List ℕ) :
    ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
  rw [Finset.sum_range, ← Fin.sum_univ_getElem]
  simp

/-- The sum of parts over `ℓ(ν)` of a weight composition `ν` of `n` equals `n`. -/
theorem sum_range_length (ν : WeightComp n) :
    ∑ i ∈ Finset.range ν.length, ν.part i = n := by
  simp_rw [ν.length_def, ν.part_def]
  rw [sum_range_getD_eq_sum, ν.sum_parts]

/-- For `k ≥ ℓ(ν)`, the partial sum of parts of `ν` up to `k` equals `n`. -/
theorem sum_range_eq_of_length_le (ν : WeightComp n) {k : ℕ}
    (hk : ν.length ≤ k) : ∑ i ∈ Finset.range k, ν.part i = n := by
  refine Eq.trans ?_ ν.sum_range_length
  symm
  refine Finset.sum_subset (Finset.range_mono hk) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  exact ν.part_eq_zero_of_le hi

/-- Every partial sum of parts of a weight composition `ν` of `n` is bounded above by `n`. -/
theorem sum_range_le (ν : WeightComp n) (k : ℕ) :
    ∑ i ∈ Finset.range k, ν.part i ≤ n := by
  rcases le_or_gt ν.length k with hk | hk
  · rw [ν.sum_range_eq_of_length_le hk]
  · exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (le_of_lt hk)))
      (le_of_eq ν.sum_range_length)

/-- The dominance relation `ξ ⊵ μ` on weight compositions of `n`: every partial sum of `μ` is
bounded above by the corresponding partial sum of `ξ`. -/
def Dominates (ξ μ : WeightComp n) : Prop :=
  ∀ k : ℕ, ∑ i ∈ Finset.range k, μ.part i ≤ ∑ i ∈ Finset.range k, ξ.part i

/-- Partial-sum characterization of dominance `ξ.Dominates μ` on `WeightComp n`. -/
@[simp, grind =]
lemma dominates_iff {ξ μ : WeightComp n} :
    ξ.Dominates μ ↔ ∀ k : ℕ, ∑ i ∈ Finset.range k, μ.part i ≤ ∑ i ∈ Finset.range k, ξ.part i :=
  Iff.rfl

/-- Reflexivity of dominance on `WeightComp n`. -/
@[refl]
lemma dominates_refl (ν : WeightComp n) : ν.Dominates ν := fun _ ↦ le_rfl

/-- Transitivity of dominance on `WeightComp n`. -/
lemma Dominates.trans {ξ μ ν : WeightComp n} (h₁ : ξ.Dominates μ) (h₂ : μ.Dominates ν) :
    ξ.Dominates ν := fun k ↦ le_trans (h₂ k) (h₁ k)

/-- The one-part weight composition `(m + 2)` of `m + 2`. -/
def singleSucc (m : ℕ) : WeightComp (m + 2) where
  parts := [m + 2]
  sum_parts := by simp

/-- The parts list of `WeightComp.singleSucc m` is `[m + 2]`. -/
@[simp, grind =]
lemma parts_singleSucc (m : ℕ) : (singleSucc m).parts = [m + 2] := rfl

/-- The two-part weight composition `(m + 1, 1)` of `m + 2`. -/
def splitSucc (m : ℕ) : WeightComp (m + 2) where
  parts := [m + 1, 1]
  sum_parts := by simp

/-- The parts list of `WeightComp.splitSucc m` is `[m + 1, 1]`. -/
@[simp, grind =]
lemma parts_splitSucc (m : ℕ) : (splitSucc m).parts = [m + 1, 1] := rfl

/-- Distinctness of the weight compositions `(m + 2)` and `(m + 1, 1)` of `m + 2`. -/
theorem singleSucc_ne_splitSucc (m : ℕ) : singleSucc m ≠ splitSucc m := by
  intro h
  have hlen := congrArg (fun ν : WeightComp (m + 2) ↦ ν.parts.length) h
  simp [singleSucc, splitSucc] at hlen

/-- For every `m ∈ ℕ`, `WeightComp (m + 2)` is nontrivial. -/
instance instNontrivial (m : ℕ) : Nontrivial (WeightComp (m + 2)) :=
  ⟨singleSucc m, splitSucc m, singleSucc_ne_splitSucc m⟩

/-- Positive dominance witness: `(m + 2)` dominates `(m + 1, 1)`. -/
theorem dominates_singleSucc_splitSucc (m : ℕ) :
    (singleSucc m).Dominates (splitSucc m) := fun k ↦ by
  rcases k with _ | k
  · rfl
  · rw [(singleSucc m).sum_range_eq_of_length_le (Nat.succ_pos k)]
    exact (splitSucc m).sum_range_le (k + 1)

/-- Non-tautology dominance witness: `(m + 1, 1)` does not dominate `(m + 2)`. -/
theorem not_dominates_splitSucc_singleSucc (m : ℕ) :
    ¬(splitSucc m).Dominates (singleSucc m) := by
  intro h
  have h1 := h 1
  simp only [Finset.sum_range_one, part_def, splitSucc, singleSucc, List.getD_cons_zero] at h1
  omega

end WeightComp

end WeightCompositions

section WeightPartitions

/-- A weight partition `λ = (λ₀, …, λ_{ℓ(λ) - 1})` of `n ∈ ℕ`, represented by its weakly decreasing
list of strictly positive integer parts summing to `n`. -/
@[ext]
structure WeightPart (n : ℕ) where
  /-- The weakly decreasing list of strictly positive parts of the partition. -/
  parts : List ℕ
  /-- The parts of the partition sum to `n`. -/
  sum_parts : parts.sum = n
  /-- The parts of the partition are weakly decreasing. -/
  sorted : parts.Pairwise (· ≥ ·)
  /-- Every part of the partition is strictly positive. -/
  parts_pos : ∀ {x : ℕ}, x ∈ parts → 0 < x

private lemma sum_take_eq_sum_range_getD (l : List ℕ) (k : ℕ) :
    (l.take k).sum = ∑ i ∈ Finset.range k, l.getD i 0 := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a s =>
      rw [List.take_succ_cons, List.sum_cons, Finset.sum_range_succ', ih s, add_comm]
      simp

namespace WeightPart

variable {n : ℕ}

/-- Explicit kernel-reducible `DecidableEq` instance on `WeightPart`. -/
@[instance_reducible, instance]
def instDecidableEq : DecidableEq (WeightPart n) :=
  fun a b ↦ decidable_of_iff (a.parts = b.parts) WeightPart.ext_iff.symm

/-- Underlying `WeightComp` of a `WeightPart`. -/
def toWeightComp (ξ : WeightPart n) : WeightComp n := ⟨ξ.parts, ξ.sum_parts⟩

/-- The underlying `WeightComp` of `ξ : WeightPart n` has the same `parts` list as `ξ`. -/
@[simp, grind =]
lemma parts_toWeightComp (ξ : WeightPart n) : ξ.toWeightComp.parts = ξ.parts := rfl

/-- Canonical conversion of a `WeightPart` of `n` to a strict Mathlib `Composition` of `n`. -/
def toComposition (ξ : WeightPart n) : Composition n :=
  ⟨ξ.parts, fun hx ↦ ξ.parts_pos hx, ξ.sum_parts⟩

/-- The `blocks` list of `ξ.toComposition` equals `ξ.parts`. -/
@[simp, grind =]
lemma blocks_toComposition (ξ : WeightPart n) :
    ξ.toComposition.blocks = ξ.parts := rfl

/-- Canonical conversion of a `WeightPart` of `n` to a Mathlib `Nat.Partition` of `n`. -/
def toPartition (ξ : WeightPart n) : Nat.Partition n where
  parts := ξ.parts
  parts_pos hx := ξ.parts_pos (Multiset.mem_coe.mp hx)
  parts_sum := by rw [Multiset.sum_coe, ξ.sum_parts]

/-- The multiset of parts of `ξ.toPartition` is the coercion `(ξ.parts : Multiset ℕ)`. -/
@[simp, grind =]
lemma parts_toPartition (ξ : WeightPart n) :
    ξ.toPartition.parts = (ξ.parts : Multiset ℕ) := rfl

/-- Sorting the multiset of parts of `ξ.toPartition` in weakly decreasing order recovers `ξ.parts`.
Not tagged `@[simp]` because `parts_toPartition` rewrites `ξ.toPartition.parts` first (`simpNF`). -/
theorem sort_parts_toPartition (ξ : WeightPart n) :
    ξ.toPartition.parts.sort (· ≥ ·) = ξ.parts := by
  rw [parts_toPartition]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Multiset.pairwise_sort _ (· ≥ ·)) ξ.sorted
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (ξ.parts : Multiset ℕ) (· ≥ ·)))

/-- Canonical conversion of a Mathlib `Nat.Partition` of `n` to a `WeightPart` of `n`. -/
noncomputable def ofPartition (p : Nat.Partition n) : WeightPart n where
  parts := p.parts.sort (· ≥ ·)
  sum_parts := by rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  sorted := p.parts.pairwise_sort (· ≥ ·)
  parts_pos hx := p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)

/-- The parts list of `WeightPart.ofPartition p` is `p.parts.sort (· ≥ ·)`. -/
@[simp, grind =]
lemma parts_ofPartition (p : Nat.Partition n) :
    (ofPartition p).parts = p.parts.sort (· ≥ ·) := rfl

/-- Canonical bijection between `WeightPart n` and Mathlib's `Nat.Partition n`. -/
noncomputable def equivPartition (n : ℕ) : WeightPart n ≃ Nat.Partition n where
  toFun := toPartition
  invFun := ofPartition
  left_inv ξ := WeightPart.ext (sort_parts_toPartition ξ)
  right_inv p := Nat.Partition.ext (Multiset.sort_eq p.parts (· ≥ ·))

/-- Applying `WeightPart.equivPartition n` coincides with `WeightPart.toPartition`. -/
@[simp, grind =]
lemma equivPartition_apply (ξ : WeightPart n) :
    equivPartition n ξ = ξ.toPartition := rfl

/-- Applying `(WeightPart.equivPartition n).symm` coincides with `WeightPart.ofPartition`. -/
@[simp, grind =]
lemma equivPartition_symm_apply (p : Nat.Partition n) :
    (equivPartition n).symm p = ofPartition p := rfl

/-- Canonical conversion of a `WeightPart` of `n` to a Mathlib `YoungDiagram`. -/
def toYoungDiagram (ξ : WeightPart n) : YoungDiagram :=
  YoungDiagram.ofRowLens ξ.parts ξ.sorted.sortedGE

/-- Canonical conversion of a Mathlib `YoungDiagram` `μ` to a `WeightPart` of size `μ.card`. -/
def ofYoungDiagram (μ : YoungDiagram) : WeightPart μ.card where
  parts := μ.rowLens
  sum_parts := μ.sum_rowLens_eq_card
  sorted := μ.rowLens_sorted.pairwise
  parts_pos hx := μ.pos_of_mem_rowLens _ hx

/-- The parts list of `WeightPart.ofYoungDiagram μ` equals `μ.rowLens`. -/
@[simp, grind =]
lemma parts_ofYoungDiagram (μ : YoungDiagram) : (ofYoungDiagram μ).parts = μ.rowLens := rfl

/-- Row lengths of `WeightPart.toYoungDiagram` recover `WeightPart.parts`. -/
@[simp, grind =]
theorem rowLens_toYoungDiagram (ξ : WeightPart n) :
    ξ.toYoungDiagram.rowLens = ξ.parts :=
  YoungDiagram.rowLens_ofRowLens_eq_self (hw := ξ.sorted.sortedGE) fun _ hx ↦ ξ.parts_pos hx

/-- The box count `YoungDiagram.card` of `WeightPart.toYoungDiagram` equals `n`. -/
@[simp, grind =]
theorem card_toYoungDiagram (ξ : WeightPart n) :
    ξ.toYoungDiagram.card = n := by
  rw [← YoungDiagram.sum_rowLens_eq_card, ξ.rowLens_toYoungDiagram, ξ.sum_parts]

/-- Canonical bijection between `WeightPart n` and Young diagrams with `n` cells. -/
def equivYoungDiagram (n : ℕ) :
    WeightPart n ≃ {μ : YoungDiagram // μ.card = n} where
  toFun ξ := ⟨ξ.toYoungDiagram, ξ.card_toYoungDiagram⟩
  invFun μ := ⟨μ.1.rowLens, μ.1.sum_rowLens_eq_card.trans μ.2, μ.1.rowLens_sorted.pairwise,
    fun hx ↦ μ.1.pos_of_mem_rowLens _ hx⟩
  left_inv ξ := WeightPart.ext ξ.rowLens_toYoungDiagram
  right_inv _ := Subtype.ext YoungDiagram.ofRowLens_to_rowLens_eq_self

/-- The underlying `YoungDiagram` of `WeightPart.equivYoungDiagram n ξ` is `ξ.toYoungDiagram`. -/
@[simp, grind =]
lemma equivYoungDiagram_apply_coe (ξ : WeightPart n) :
    ((equivYoungDiagram n ξ) : YoungDiagram) = ξ.toYoungDiagram := rfl

/-- The parts list of `(WeightPart.equivYoungDiagram n).symm μ` is `μ.1.rowLens`. -/
@[simp, grind =]
lemma equivYoungDiagram_symm_apply_parts (μ : {μ : YoungDiagram // μ.card = n}) :
    ((equivYoungDiagram n).symm μ).parts = μ.1.rowLens := rfl

/-- The length `ℓ(λ)` of a partition `λ`. -/
def length (ξ : WeightPart n) : ℕ := ξ.toWeightComp.length

/-- Definitional formula for `WeightPart.length`. -/
lemma length_def (ξ : WeightPart n) : ξ.length = ξ.parts.length := rfl

/-- The length of `ξ.toWeightComp` equals `ξ.length`. -/
@[simp, grind =]
lemma length_toWeightComp (ξ : WeightPart n) : ξ.toWeightComp.length = ξ.length := rfl

/-- The `i`-th part `λᵢ` (`0`-indexed) of a partition `λ`, defaulting to `0` for `i ≥ ℓ(λ)`. -/
def part (ξ : WeightPart n) (i : ℕ) : ℕ := ξ.toWeightComp.part i

/-- Definitional formula for `WeightPart.part`. -/
lemma part_def (ξ : WeightPart n) (i : ℕ) : ξ.part i = ξ.parts.getD i 0 := rfl

/-- The `i`-th part of `ξ.toWeightComp` equals `ξ.part i`. -/
@[simp, grind =]
lemma part_toWeightComp (ξ : WeightPart n) (i : ℕ) : ξ.toWeightComp.part i = ξ.part i := rfl

/-- Row length `YoungDiagram.rowLen` of `WeightPart.toYoungDiagram` at row `i` equals `ξ.part i`. -/
@[simp, grind =]
theorem rowLen_toYoungDiagram (ξ : WeightPart n) (i : ℕ) :
    ξ.toYoungDiagram.rowLen i = ξ.part i := by
  rw [← YoungDiagram.getD_rowLens, ξ.rowLens_toYoungDiagram, ← ξ.part_def]

/-- Within bounds `i < ξ.parts.length`, `ξ.part i` equals the indexed list element `ξ.parts[i]`. -/
lemma part_eq_getElem (ξ : WeightPart n) {i : ℕ} (hi : i < ξ.parts.length) :
    ξ.part i = ξ.parts[i] := by
  simp [part_def, hi]

/-- Every part `ξ.part i` at index `i < ξ.length` is strictly positive. -/
lemma part_pos (ξ : WeightPart n) {i : ℕ} (hi : i < ξ.length) :
    0 < ξ.part i := by
  have hi' : i < ξ.parts.length := ξ.length_def ▸ hi
  rw [ξ.part_eq_getElem hi']
  exact ξ.parts_pos (List.getElem_mem hi')

/-- Beyond the length `ξ.length ≤ i`, the part `ξ.part i` vanishes. -/
@[simp]
lemma part_eq_zero_of_le (ξ : WeightPart n) {i : ℕ} (hi : ξ.length ≤ i) : ξ.part i = 0 :=
  ξ.toWeightComp.part_eq_zero_of_le (ξ.length_toWeightComp.symm ▸ hi)

/-- Parts of a `WeightPart` are weakly decreasing (`i ≤ j → ξ.part j ≤ ξ.part i`). -/
lemma part_antitone (ξ : WeightPart n) {i j : ℕ} (hij : i ≤ j) :
    ξ.part j ≤ ξ.part i := by
  rcases le_or_gt ξ.length j with hj | hj
  · rw [ξ.part_eq_zero_of_le hj]
    exact Nat.zero_le _
  · have hj' : j < ξ.parts.length := ξ.length_def ▸ hj
    have hi : i < ξ.parts.length := lt_of_le_of_lt hij hj'
    rw [ξ.part_eq_getElem hi, ξ.part_eq_getElem hj']
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp ξ.sorted i j hi hj' hlt

/-- The sum of parts over `ℓ(ξ)` of a weight partition `ξ` of `n` equals `n`. -/
theorem sum_range_length (ξ : WeightPart n) :
    ∑ i ∈ Finset.range ξ.length, ξ.part i = n := by
  rw [← ξ.length_toWeightComp]
  exact ξ.toWeightComp.sum_range_length

/-- The hook partition `(2, 1)` of `3`. -/
def twoOne : WeightPart 3 where
  parts := [2, 1]
  sum_parts := rfl
  sorted := by decide
  parts_pos := by decide

/-- The parts list of `WeightPart.twoOne` is `[2, 1]`. -/
@[simp, grind =]
lemma parts_twoOne : twoOne.parts = [2, 1] := rfl

/-- The rectangular two-row partition `(2, 2)` of `4`. -/
def twoTwo : WeightPart 4 where
  parts := [2, 2]
  sum_parts := rfl
  sorted := by decide
  parts_pos := by decide

/-- The parts list of `WeightPart.twoTwo` is `[2, 2]`. -/
@[simp, grind =]
lemma parts_twoTwo : twoTwo.parts = [2, 2] := rfl

/-- The one-part partition `(m + 2)` of `m + 2`. -/
def singleSucc (m : ℕ) : WeightPart (m + 2) where
  parts := [m + 2]
  sum_parts := by simp
  sorted := by simp
  parts_pos := by
    intro x hx
    simp only [List.mem_singleton] at hx
    omega

/-- The parts list of `WeightPart.singleSucc m` is `[m + 2]`. -/
@[simp, grind =]
lemma parts_singleSucc (m : ℕ) : (singleSucc m).parts = [m + 2] := rfl

/-- The two-part hook partition `(m + 1, 1)` of `m + 2`. -/
def splitSucc (m : ℕ) : WeightPart (m + 2) where
  parts := [m + 1, 1]
  sum_parts := by simp
  sorted := by simp
  parts_pos := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega

/-- The parts list of `WeightPart.splitSucc m` is `[m + 1, 1]`. -/
@[simp, grind =]
lemma parts_splitSucc (m : ℕ) : (splitSucc m).parts = [m + 1, 1] := rfl

/-- Distinctness of the partitions `(m + 2)` and `(m + 1, 1)` of `m + 2`. -/
theorem singleSucc_ne_splitSucc (m : ℕ) : singleSucc m ≠ splitSucc m := by
  intro h
  have hlen := congrArg (fun ξ : WeightPart (m + 2) ↦ ξ.parts.length) h
  simp [singleSucc, splitSucc] at hlen

/-- For every `m ∈ ℕ`, `WeightPart (m + 2)` is nontrivial. -/
instance instNontrivial (m : ℕ) : Nontrivial (WeightPart (m + 2)) :=
  ⟨singleSucc m, splitSucc m, singleSucc_ne_splitSucc m⟩

/-- Dominance relation `ξ ⊵ μ` on partitions of `n`. -/
def Dominates (ξ μ : WeightPart n) : Prop := ξ.toWeightComp.Dominates μ.toWeightComp

/-- Partial-sum characterization of dominance `ξ.Dominates μ` on `WeightPart n`. -/
@[simp, grind =]
lemma dominates_iff {ξ μ : WeightPart n} :
    ξ.Dominates μ ↔ ∀ k : ℕ, ∑ i ∈ Finset.range k, μ.part i ≤ ∑ i ∈ Finset.range k, ξ.part i :=
  Iff.rfl

/-- Dominance on `WeightPart n` agrees with `YoungDiagram.Dominates` under
`WeightPart.toYoungDiagram`. -/
theorem toYoungDiagram_dominates_iff (ξ μ : WeightPart n) :
    ξ.toYoungDiagram.Dominates μ.toYoungDiagram ↔ ξ.Dominates μ := by
  simp [YoungDiagram.dominates_iff, dominates_iff]

/-- Direct bridge to `TauCeti`: `Nat.Partition.Dominates` on `ξ.toPartition` and `μ.toPartition`
agrees with `WeightPart.Dominates`. -/
@[simp, grind =]
theorem toPartition_dominates_iff (ξ μ : WeightPart n) :
    ξ.toPartition.Dominates μ.toPartition ↔ ξ.Dominates μ := by
  rw [Nat.Partition.dominates_iff, dominates_iff]
  simp only [sort_parts_toPartition, sum_take_eq_sum_range_getD, part_def]

/-- Reflexivity of dominance on `WeightPart n`. -/
@[refl]
lemma dominates_refl (ξ : WeightPart n) : ξ.Dominates ξ := ξ.toWeightComp.dominates_refl

/-- Transitivity of dominance on `WeightPart n`. -/
lemma Dominates.trans {ξ μ ν : WeightPart n} (h₁ : ξ.Dominates μ) (h₂ : μ.Dominates ν) :
    ξ.Dominates ν := WeightComp.Dominates.trans h₁ h₂

/-- Dominance on `WeightPart n` is antisymmetric, deduced directly from
`Nat.Partition.Dominates.antisymm` in `TauCeti`. -/
theorem Dominates.antisymm {ξ μ : WeightPart n} (h₁ : ξ.Dominates μ) (h₂ : μ.Dominates ξ) :
    ξ = μ :=
  (equivPartition n).injective <|
    Nat.Partition.Dominates.antisymm
      ((toPartition_dominates_iff ξ μ).mpr h₁)
      ((toPartition_dominates_iff μ ξ).mpr h₂)

/-- Positive partition dominance witness: `(m + 2)` dominates `(m + 1, 1)`. -/
theorem dominates_singleSucc_splitSucc (m : ℕ) :
    (singleSucc m).Dominates (splitSucc m) :=
  WeightComp.dominates_singleSucc_splitSucc m

/-- Non-tautology partition dominance witness: `(m + 1, 1)` does not dominate `(m + 2)`. -/
theorem not_dominates_splitSucc_singleSucc (m : ℕ) :
    ¬(splitSucc m).Dominates (singleSucc m) :=
  WeightComp.not_dominates_splitSucc_singleSucc m

/-- The one-row partition `(4)` dominates `(2, 2)`. -/
theorem dominates_four_twoTwo : (singleSucc 2).Dominates twoTwo := fun k ↦ by
  rcases k with _ | k
  · rfl
  · rw [(singleSucc 2).toWeightComp.sum_range_eq_of_length_le (Nat.succ_pos k)]
    exact twoTwo.toWeightComp.sum_range_le (k + 1)

/-- If `ξ ⊵ μ` for partitions `ξ, μ` of `n`, then `μ.part 0 ≤ ξ.part 0`. -/
theorem part_zero_le_of_dominates {ξ μ : WeightPart n} (h : ξ.Dominates μ) :
    μ.part 0 ≤ ξ.part 0 := by
  simpa using h 1

/-- If `ξ ⊵ μ` for partitions `ξ, μ` of `n`, then `ξ.length ≤ μ.length`. -/
theorem length_le_of_dominates {ξ μ : WeightPart n} (h : ξ.Dominates μ) :
    ξ.length ≤ μ.length := by
  by_contra hlt
  rw [not_le] at hlt
  have hsum : ∑ i ∈ Finset.range μ.length, μ.part i ≤ ∑ i ∈ Finset.range μ.length, ξ.part i :=
    h μ.length
  rw [μ.sum_range_length] at hsum
  have hpos : 0 < ξ.part μ.length := ξ.part_pos hlt
  have hle : ∑ i ∈ Finset.range (μ.length + 1), ξ.part i ≤ n :=
    ξ.toWeightComp.sum_range_le (μ.length + 1)
  rw [Finset.sum_range_succ] at hle
  omega

end WeightPart

/-- The part function of the raised weight composition `ν(d, t)`. -/
def raisedWeightPartFn {n : ℕ} (μ : WeightComp n) (d t i : ℕ) : ℕ :=
  if i = d then μ.part d + t else if i = d + 1 then μ.part (d + 1) - t else μ.part i

/-- Evaluation of the raised part function `raisedWeightPartFn μ d t` at index `i`. -/
@[simp, grind =]
lemma raisedWeightPartFn_apply {n : ℕ} (μ : WeightComp n) (d t i : ℕ) :
    raisedWeightPartFn μ d t i =
      if i = d then μ.part d + t else if i = d + 1 then μ.part (d + 1) - t else μ.part i := rfl

/-- When `d + 1 < μ.length` and `t ≤ μ.part (d + 1)`, the parts of the raised sequence `ν(d, t)`
sum to `n`. -/
theorem sum_ofFn_raisedWeightPartFn {n : ℕ} (μ : WeightComp n) {d t : ℕ}
    (hd : d + 1 < μ.length) (ht : t ≤ μ.part (d + 1)) :
    (List.ofFn fun i : Fin μ.length ↦ raisedWeightPartFn μ d t i.1).sum = n := by
  rw [Fin.sum_ofFn, ← Finset.sum_range]
  have hpoint : ∀ i ∈ Finset.range μ.length,
      raisedWeightPartFn μ d t i + (if i = d + 1 then t else 0) =
        μ.part i + (if i = d then t else 0) := fun i _ ↦ by
    rw [raisedWeightPartFn_apply]
    rcases eq_or_ne i d with rfl | hid
    · simp
    rcases eq_or_ne i (d + 1) with rfl | hid1
    · simp [ht]
    · simp [hid, hid1]
  have hd0 : d < μ.length := by omega
  have hite1 : (∑ i ∈ Finset.range μ.length, if i = d + 1 then t else 0) = t := by simp [hd]
  have hite2 : (∑ i ∈ Finset.range μ.length, if i = d then t else 0) = t := by simp [hd0]
  have hsum := Finset.sum_congr rfl hpoint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, μ.sum_range_length, hite1, hite2] at hsum
  exact Nat.add_right_cancel hsum

/-- The raised weight composition `ν(d, t) = (μ₀, …, μ_d + t, μ_{d+1} - t, …)` of `n` when
`d + 1 < μ.length` and `t ≤ μ.part (d + 1)`. -/
def raisedWeightComp {n : ℕ} (μ : WeightComp n) (d t : ℕ) (hd : d + 1 < μ.length)
    (ht : t ≤ μ.part (d + 1)) : WeightComp n where
  parts := List.ofFn fun i : Fin μ.length ↦ raisedWeightPartFn μ d t i.1
  sum_parts := sum_ofFn_raisedWeightPartFn μ hd ht

/-- The parts list of `raisedWeightComp μ d t hd ht` equals
`List.ofFn fun i : Fin μ.length ↦ raisedWeightPartFn μ d t i.1`. -/
@[simp, grind =]
lemma parts_raisedWeightComp {n : ℕ} (μ : WeightComp n) (d t : ℕ) (hd : d + 1 < μ.length)
    (ht : t ≤ μ.part (d + 1)) :
    (raisedWeightComp μ d t hd ht).parts =
      List.ofFn fun i : Fin μ.length ↦ raisedWeightPartFn μ d t i.1 := rfl

/-- The length of `raisedWeightComp μ d t hd ht` equals `μ.length`. -/
@[simp, grind =]
lemma length_raisedWeightComp {n : ℕ} (μ : WeightComp n) (d t : ℕ) (hd : d + 1 < μ.length)
    (ht : t ≤ μ.part (d + 1)) :
    (raisedWeightComp μ d t hd ht).length = μ.length := by
  simp [WeightComp.length_def]

/-- For `i < μ.length`, the `i`-th part of `raisedWeightComp μ d t hd ht` equals
`raisedWeightPartFn μ d t i`. -/
@[simp, grind =]
lemma part_raisedWeightComp_of_lt {n : ℕ} (μ : WeightComp n) (d t : ℕ) (hd : d + 1 < μ.length)
    (ht : t ≤ μ.part (d + 1)) {i : ℕ} (hi : i < μ.length) :
    (raisedWeightComp μ d t hd ht).part i = raisedWeightPartFn μ d t i := by
  simp [WeightComp.part_def, hi]

end WeightPartitions

section BlockShifted

private lemma pairwise_ge_map_range {k : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i j, i ≤ j → j < k → f j ≤ f i) :
    ((List.range k).map f).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  exact fun i j _ hj hij ↦ hf i j (le_of_lt hij) hj

variable {n : ℕ}

/-- The total size `m = 2 * n + μ.length * ξ.part 0` of the Lyle–Mathas / Donkin horizontal-cut
block-shifted partitions `blockAlpha` and `blockBeta`. -/
def blockShiftSize (μ ξ : WeightPart n) : ℕ := 2 * n + μ.length * ξ.part 0

/-- The Lyle–Mathas / Donkin horizontal-cut block-shifted source partition `α(μ, ξ)` of size
`2 * n + μ.length * ξ.part 0` for `ξ.Dominates μ`. -/
def blockAlpha {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) : WeightPart (blockShiftSize μ ξ) where
  parts := (List.range μ.length).map (fun i ↦ μ.part i + ξ.part 0) ++ μ.parts
  sum_parts := by
    have hmap : ((List.range μ.length).map (fun i ↦ μ.part i + ξ.part 0)).sum =
        ∑ i ∈ Finset.range μ.length, (μ.part i + ξ.part 0) := by
      simp [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range]
    rw [List.sum_append, hmap, Finset.sum_add_distrib,
      μ.sum_range_length, Finset.sum_const, Finset.card_range, smul_eq_mul, μ.sum_parts,
      blockShiftSize]
    omega
  sorted := by
    rw [List.pairwise_append]
    refine ⟨pairwise_ge_map_range fun i j hij _ ↦ Nat.add_le_add_right (μ.part_antitone hij) _,
      μ.sorted, fun x hx y hy ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, _, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [← μ.part_eq_getElem hj]
    exact le_trans (μ.part_antitone (Nat.zero_le j))
      (le_trans (WeightPart.part_zero_le_of_dominates hdom) (Nat.le_add_left _ _))
  parts_pos hx := by
    simp only [List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩ | hx
    · exact Nat.add_pos_left (μ.part_pos hi) _
    · exact μ.parts_pos hx

/-- Explicit parts list of `blockAlpha hdom`. -/
@[simp, grind =]
lemma blockAlpha_parts {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) :
    (blockAlpha hdom).parts =
      (List.range μ.length).map (fun i ↦ μ.part i + ξ.part 0) ++ μ.parts := rfl

/-- The Lyle–Mathas / Donkin horizontal-cut block-shifted target partition `β(μ, ξ)` of size
`2 * n + μ.length * ξ.part 0` for `ξ.Dominates μ`. -/
def blockBeta {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) : WeightPart (blockShiftSize μ ξ) where
  parts := (List.range μ.length).map (fun i ↦ ξ.part i + ξ.part 0) ++ ξ.parts
  sum_parts := by
    have hlen_le : ξ.toWeightComp.length ≤ μ.length :=
      ξ.length_toWeightComp ▸ WeightPart.length_le_of_dominates hdom
    have hξsum : ∑ i ∈ Finset.range μ.length, ξ.part i = n :=
      ξ.toWeightComp.sum_range_eq_of_length_le hlen_le
    have hmap : ((List.range μ.length).map (fun i ↦ ξ.part i + ξ.part 0)).sum =
        ∑ i ∈ Finset.range μ.length, (ξ.part i + ξ.part 0) := by
      simp [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range]
    rw [List.sum_append, hmap, Finset.sum_add_distrib, hξsum,
      Finset.sum_const, Finset.card_range, smul_eq_mul, ξ.sum_parts, blockShiftSize]
    omega
  sorted := by
    rw [List.pairwise_append]
    refine ⟨pairwise_ge_map_range fun i j hij _ ↦ Nat.add_le_add_right (ξ.part_antitone hij) _,
      ξ.sorted, fun x hx y hy ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, _, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [← ξ.part_eq_getElem hj]
    exact le_trans (ξ.part_antitone (Nat.zero_le j)) (Nat.le_add_left _ _)
  parts_pos hx := by
    simp only [List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩ | hx
    · have hμ0 : 0 < μ.part 0 := μ.part_pos (by omega)
      have hξ0 := WeightPart.part_zero_le_of_dominates hdom
      omega
    · exact ξ.parts_pos hx

/-- Explicit parts list of `blockBeta hdom`. -/
@[simp, grind =]
lemma blockBeta_parts {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) :
    (blockBeta hdom).parts =
      (List.range μ.length).map (fun i ↦ ξ.part i + ξ.part 0) ++ ξ.parts := rfl

/-- The length of `blockAlpha` equals `2 * μ.length`. -/
@[simp]
theorem blockAlpha_length {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) :
    (blockAlpha hdom).length = 2 * μ.length := by
  rw [WeightPart.length_def, blockAlpha_parts, List.length_append, List.length_map,
    List.length_range, ← WeightPart.length_def, two_mul]

/-- Formula for the `i`-th part of `blockAlpha` when `i < μ.length`. -/
theorem blockAlpha_part_of_lt {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) {i : ℕ}
    (hi : i < μ.length) :
    (blockAlpha hdom).part i = μ.part i + ξ.part 0 := by
  have hlen : i < ((List.range μ.length).map (fun k ↦ μ.part k + ξ.part 0)).length := by simp [hi]
  rw [WeightPart.part_def, blockAlpha_parts, List.getD, List.getElem?_append_left hlen]
  simp [hi]

/-- Formula for the `i`-th part of `blockAlpha` when `μ.length ≤ i`. -/
lemma blockAlpha_part_of_ge {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) {i : ℕ}
    (hi : μ.length ≤ i) :
    (blockAlpha hdom).part i = μ.part (i - μ.length) := by
  have hlen : ((List.range μ.length).map (fun k ↦ μ.part k + ξ.part 0)).length ≤ i := by simp [hi]
  rw [WeightPart.part_def, blockAlpha_parts, List.getD, List.getElem?_append_right hlen,
    List.length_map, List.length_range, ← List.getD, ← WeightPart.part_def]

/-- Formula for the `(μ.length + i)`-th part of `blockAlpha`. -/
@[simp]
theorem blockAlpha_part_add {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) (i : ℕ) :
    (blockAlpha hdom).part (μ.length + i) = μ.part i := by
  rw [blockAlpha_part_of_ge hdom (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The length of `blockBeta` equals `μ.length + ξ.length`. -/
@[simp]
theorem blockBeta_length {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) :
    (blockBeta hdom).length = μ.length + ξ.length := by
  rw [WeightPart.length_def, blockBeta_parts, List.length_append, List.length_map,
    List.length_range, ← WeightPart.length_def]

/-- Formula for the `i`-th part of `blockBeta` when `i < μ.length`. -/
theorem blockBeta_part_of_lt {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) {i : ℕ}
    (hi : i < μ.length) :
    (blockBeta hdom).part i = ξ.part i + ξ.part 0 := by
  have hlen : i < ((List.range μ.length).map (fun k ↦ ξ.part k + ξ.part 0)).length := by simp [hi]
  rw [WeightPart.part_def, blockBeta_parts, List.getD, List.getElem?_append_left hlen]
  simp [hi]

/-- Formula for the `i`-th part of `blockBeta` when `μ.length ≤ i`. -/
lemma blockBeta_part_of_ge {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) {i : ℕ}
    (hi : μ.length ≤ i) :
    (blockBeta hdom).part i = ξ.part (i - μ.length) := by
  have hlen : ((List.range μ.length).map (fun k ↦ ξ.part k + ξ.part 0)).length ≤ i := by simp [hi]
  rw [WeightPart.part_def, blockBeta_parts, List.getD, List.getElem?_append_right hlen,
    List.length_map, List.length_range, ← List.getD, ← WeightPart.part_def]

/-- Formula for the `(μ.length + i)`-th part of `blockBeta`. -/
@[simp]
theorem blockBeta_part_add {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) (i : ℕ) :
    (blockBeta hdom).part (μ.length + i) = ξ.part i := by
  rw [blockBeta_part_of_ge hdom (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- If `ξ ⊵ μ`, then the horizontal-cut block-shifted partition `blockBeta hdom` dominates
`blockAlpha hdom`. -/
theorem blockBeta_dominates_blockAlpha {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) :
    (blockBeta hdom).Dominates (blockAlpha hdom) := by
  intro k
  simp only [WeightPart.part_toWeightComp]
  rcases le_or_gt k μ.length with hk | hk
  · have hα : ∑ i ∈ Finset.range k, (blockAlpha hdom).part i =
        (∑ i ∈ Finset.range k, μ.part i) + k * ξ.part 0 := by
      rw [Finset.sum_congr rfl fun i hi ↦
        blockAlpha_part_of_lt hdom (lt_of_lt_of_le (Finset.mem_range.mp hi) hk),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hβ : ∑ i ∈ Finset.range k, (blockBeta hdom).part i =
        (∑ i ∈ Finset.range k, ξ.part i) + k * ξ.part 0 := by
      rw [Finset.sum_congr rfl fun i hi ↦
        blockBeta_part_of_lt hdom (lt_of_lt_of_le (Finset.mem_range.mp hi) hk),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hα, hβ]
    exact Nat.add_le_add_right (hdom k) _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hk)
    rw [Finset.sum_range_add, Finset.sum_range_add]
    have hα1 : ∑ i ∈ Finset.range μ.length, (blockAlpha hdom).part i =
        n + μ.length * ξ.part 0 := by
      rw [Finset.sum_congr rfl fun i hi ↦ blockAlpha_part_of_lt hdom (Finset.mem_range.mp hi),
        Finset.sum_add_distrib, μ.sum_range_length, Finset.sum_const, Finset.card_range,
        smul_eq_mul]
    have hβ1 : ∑ i ∈ Finset.range μ.length, (blockBeta hdom).part i =
        n + μ.length * ξ.part 0 := by
      have hlen_le : ξ.toWeightComp.length ≤ μ.length :=
        ξ.length_toWeightComp ▸ WeightPart.length_le_of_dominates hdom
      have hξsum : ∑ i ∈ Finset.range μ.length, ξ.part i = n :=
        ξ.toWeightComp.sum_range_eq_of_length_le hlen_le
      rw [Finset.sum_congr rfl fun i hi ↦ blockBeta_part_of_lt hdom (Finset.mem_range.mp hi),
        Finset.sum_add_distrib, hξsum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    simp only [blockAlpha_part_add, blockBeta_part_add]
    rw [hα1, hβ1]
    exact Nat.add_le_add_left (hdom m) _

/-- `TauCeti` `Nat.Partition.Dominates` comparison for horizontal-cut block-shifted partitions:
`(blockBeta hdom).toPartition` dominates `(blockAlpha hdom).toPartition`. -/
theorem toPartition_blockBeta_dominates_blockAlpha {μ ξ : WeightPart n} (hdom : ξ.Dominates μ) :
    (blockBeta hdom).toPartition.Dominates (blockAlpha hdom).toPartition :=
  (WeightPart.toPartition_dominates_iff (blockBeta hdom) (blockAlpha hdom)).mpr
    (blockBeta_dominates_blockAlpha hdom)

end BlockShifted
