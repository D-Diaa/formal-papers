module

public import PaperLib.Computability.Complexity.BinaryNat

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# 0-1 Binary Knapsack: $\mathrm{NP}$-Membership and Unconditional $\mathrm{NP}$-Completeness

Formalizes the canonical 0-1 Binary Knapsack decision problem (`Computability.KnapsackInstance`,
`Computability.knapsackLanguage`, `Computability.posKnapsackLanguage`) under the prefix-free
binary natural-number list encoding (`Computability.encodeKnapsack`), builds polynomial-time field
extractors and unconditional $\mathrm{NP}$-membership proofs (`Computability.knapsackLanguage_inNP`,
`Computability.posKnapsackLanguage_inNP`) via `PaperLib.Computability.Complexity.BinaryNat`,
constructs Karp's polynomial-time reduction `Computability.partitionToKnapsack` from strictly
positive binary `Partition` (`Computability.posPartitionLanguage`), and proves unconditional
$\mathrm{NP}$-completeness (`Computability.knapsackLanguage_isNPComplete`,
`Computability.posKnapsackLanguage_isNPComplete`) and the $\mathrm{P} = \mathrm{NP}$ collapse
criterion (`Computability.inP_knapsackLanguage_iff_eq`) under standard Lean axioms.

## Main declarations

- **Carrier, encoding, languages, & witnesses**: `Computability.KnapsackInstance`,
  `Computability.knapsackFlatList`, `Computability.knapsackFlatList_def`,
  `Computability.encodeKnapsack`, `Computability.encodeKnapsack_def`,
  `Computability.encodeKnapsack_injective`, `Computability.knapsackLanguage`,
  `Computability.knapsackLanguage_def`, `Computability.mem_knapsackLanguage_iff`,
  `Computability.mem_knapsackLanguage_iff_finset`, `Computability.posKnapsackLanguage`,
  `Computability.posKnapsackLanguage_def`, `Computability.mem_posKnapsackLanguage_iff`,
  `Computability.yesWitnessKnapsack`, `Computability.noWitnessKnapsack`,
  `Computability.yesWitnessKnapsack_mem_posKnapsack`, `Computability.yesWitnessKnapsack_mem`,
  `Computability.noWitnessKnapsack_posCond`, `Computability.noWitnessKnapsack_not_mem`,
  `Computability.exists_mem_and_not_mem_knapsackLanguage`,
  `Computability.exists_mem_and_not_mem_posKnapsackLanguage`.
- **Polynomial-time extractors & $\mathrm{NP}$ membership**:
  `Computability.computableInPolyTime_knapsackFlatList`,
  `Computability.computableInPolyTime_targetUtility_knapsack`,
  `Computability.computableInPolyTime_capacity_knapsack`,
  `Computability.computableInPolyTime_numItems_knapsack`,
  `Computability.computableInPolyTime_utilities_knapsack`,
  `Computability.computableInPolyTime_weights_knapsack`,
  `Computability.knapsackLanguage_inNP`, `Computability.posKnapsackLanguage_inNP`.
- **Karp reduction & unconditional $\mathrm{NP}$-completeness**:
  `Computability.partitionToKnapsack`, `Computability.partitionToKnapsack_def`,
  `Computability.partitionToKnapsack_mem_knapsack_iff`,
  `Computability.partitionToKnapsack_mem_posKnapsack_iff`,
  `Computability.computableInPolyTime_partitionToKnapsack`,
  `Computability.polyTimeManyOneReducible_posPartition_knapsack`,
  `Computability.polyTimeManyOneReducible_posPartition_posKnapsack`,
  `Computability.knapsackLanguage_isNPHard`, `Computability.knapsackLanguage_isNPComplete`,
  `Computability.posKnapsackLanguage_isNPHard`, `Computability.posKnapsackLanguage_isNPComplete`,
  `Computability.inP_knapsackLanguage_iff_eq`, `Computability.inP_posKnapsackLanguage_iff_eq`,
  `Computability.partitionToKnapsack_witness_5522_mem`,
  `Computability.partitionToKnapsack_witness_433_not_mem`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Carrier, Binary Encoding, Languages, and Non-Vacuity Witnesses -/

/-- Canonical instance of the 0-1 Binary Knapsack decision problem: a list of `(utility, weight)`
item pairs, a target utility threshold `targetUtility`, and a weight `capacity`. -/
@[ext]
structure KnapsackInstance where
  /-- List of `(utility, weight)` pairs for the available items. -/
  items : List (ℕ × ℕ)
  /-- Minimum total utility required for a feasible selection. -/
  targetUtility : ℕ
  /-- Maximum total weight allowed for a feasible selection. -/
  capacity : ℕ
  deriving DecidableEq

/-- Canonical flattened natural-number list encoding `[targetUtility, capacity]` followed by the
interleaved `(utility, weight)` pairs of `I : KnapsackInstance`. -/
def knapsackFlatList (I : KnapsackInstance) : List ℕ :=
  [I.targetUtility, I.capacity] ++ I.items.flatMap (fun p ↦ [p.1, p.2])

/-- Definitional unfolding of `Computability.knapsackFlatList`. -/
lemma knapsackFlatList_def (I : KnapsackInstance) :
    knapsackFlatList I = [I.targetUtility, I.capacity] ++ I.items.flatMap (fun p ↦ [p.1, p.2]) :=
  rfl

private lemma length_flatMap_pair_item (items : List (ℕ × ℕ)) :
    (items.flatMap (fun p ↦ [p.1, p.2])).length = 2 * items.length := by
  induction items with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- Length of `knapsackFlatList I` is `2 + 2 * I.items.length`. -/
@[simp, grind =]
lemma length_knapsackFlatList (I : KnapsackInstance) :
    (knapsackFlatList I).length = 2 + 2 * I.items.length := by
  rw [knapsackFlatList_def, List.length_append, length_flatMap_pair_item]
  rfl

/-- Reading index `0` of `knapsackFlatList I` returns `I.targetUtility`. -/
@[simp, grind =]
lemma knapsackFlatList_getD_zero (I : KnapsackInstance) :
    (knapsackFlatList I).getD 0 0 = I.targetUtility := rfl

/-- Reading index `1` of `knapsackFlatList I` returns `I.capacity`. -/
@[simp, grind =]
lemma knapsackFlatList_getD_one (I : KnapsackInstance) :
    (knapsackFlatList I).getD 1 0 = I.capacity := rfl

private lemma flatMap_pair_getD_even (items : List (ℕ × ℕ)) (j : ℕ) :
    (items.flatMap (fun p ↦ [p.1, p.2])).getD (2 * j) 0 = (items.map Prod.fst).getD j 0 := by
  induction items generalizing j with
  | nil => simp
  | cons p ps ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
        show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
        List.map_cons, List.getD_cons_succ, ih j']

private lemma flatMap_pair_getD_odd (items : List (ℕ × ℕ)) (j : ℕ) :
    (items.flatMap (fun p ↦ [p.1, p.2])).getD (2 * j + 1) 0 = (items.map Prod.snd).getD j 0 := by
  induction items generalizing j with
  | nil => simp
  | cons p ps ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
        show 2 * (j' + 1) + 1 = (2 * j' + 2) + 1 by omega, List.getD_cons_succ,
        List.getD_cons_succ, List.map_cons, List.getD_cons_succ, ih j']

/-- Reading index `2 + 2 * j` of `knapsackFlatList I` recovers the `j`-th item utility. -/
@[grind =]
lemma knapsackFlatList_getD_fst (I : KnapsackInstance) (j : ℕ) :
    (knapsackFlatList I).getD (2 + 2 * j) 0 = (I.items.map Prod.fst).getD j 0 := by
  rw [knapsackFlatList_def, List.cons_append, List.cons_append, List.nil_append,
    show 2 + 2 * j = (2 * j + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
    flatMap_pair_getD_even]

/-- Reading index `2 + 2 * j + 1` of `knapsackFlatList I` recovers the `j`-th item weight. -/
@[grind =]
lemma knapsackFlatList_getD_snd (I : KnapsackInstance) (j : ℕ) :
    (knapsackFlatList I).getD (2 + 2 * j + 1) 0 = (I.items.map Prod.snd).getD j 0 := by
  rw [knapsackFlatList_def, List.cons_append, List.cons_append, List.nil_append,
    show 2 + 2 * j + 1 = (2 * j + 2) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
    flatMap_pair_getD_odd]

/-- `knapsackFlatList` is injective on `KnapsackInstance`. -/
theorem knapsackFlatList_injective : Function.Injective knapsackFlatList := by
  intro I₁ I₂ heq
  have ht : I₁.targetUtility = I₂.targetUtility := by
    simpa only [knapsackFlatList_getD_zero] using congrArg (fun l ↦ l.getD 0 0) heq
  have hc : I₁.capacity = I₂.capacity := by
    simpa only [knapsackFlatList_getD_one] using congrArg (fun l ↦ l.getD 1 0) heq
  have hlen : I₁.items.length = I₂.items.length := by
    have hl := congrArg List.length heq
    simp only [length_knapsackFlatList] at hl
    omega
  refine KnapsackInstance.ext ?_ ht hc
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
  have h1 : (I₁.items[j]'hj₁).1 = (I₂.items[j]'hj₂).1 := by
    have hg := congrArg (fun l : List ℕ ↦ l.getD (2 + 2 * j) 0) heq
    rw [knapsackFlatList_getD_fst, knapsackFlatList_getD_fst] at hg
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] using hg
  have h2 : (I₁.items[j]'hj₁).2 = (I₂.items[j]'hj₂).2 := by
    have hg := congrArg (fun l : List ℕ ↦ l.getD (2 + 2 * j + 1) 0) heq
    rw [knapsackFlatList_getD_snd, knapsackFlatList_getD_snd] at hg
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] using hg
  exact Prod.ext h1 h2

/-- Canonical prefix-free LSB-first binary encoding of `I : KnapsackInstance`. -/
def encodeKnapsack (I : KnapsackInstance) : List Bool :=
  encodeBinaryNatList (knapsackFlatList I)

/-- Definitional unfolding of `Computability.encodeKnapsack`. -/
lemma encodeKnapsack_def (I : KnapsackInstance) :
    encodeKnapsack I = encodeBinaryNatList (knapsackFlatList I) := rfl

/-- `encodeKnapsack` is injective on `KnapsackInstance`. -/
theorem encodeKnapsack_injective : Function.Injective encodeKnapsack := by
  intro I₁ I₂ h
  exact knapsackFlatList_injective (encodeBinaryNatList_injective h)

private lemma items_length_le_encodeKnapsack (I : KnapsackInstance) :
    I.items.length ≤ (encodeKnapsack I).length := by
  have h1 : (knapsackFlatList I).length ≤ (encodeBinaryNatList (knapsackFlatList I)).length :=
    length_le_length_encodeBinaryNatList (knapsackFlatList I)
  rw [length_knapsackFlatList, ← encodeKnapsack_def] at h1
  omega

/-- The canonical 0-1 Binary Knapsack decision language: instances admitting a binary item mask
achieving total utility at least `targetUtility` and total weight at most `capacity`. -/
def knapsackLanguage : Set KnapsackInstance :=
  {I | ∃ mask : List Bool, mask.length = I.items.length ∧
    I.targetUtility ≤ maskedSum (I.items.map Prod.fst) mask true ∧
    maskedSum (I.items.map Prod.snd) mask true ≤ I.capacity}

/-- Definitional unfolding of `Computability.knapsackLanguage`. -/
lemma knapsackLanguage_def :
    knapsackLanguage = {I : KnapsackInstance | ∃ mask : List Bool, mask.length = I.items.length ∧
      I.targetUtility ≤ maskedSum (I.items.map Prod.fst) mask true ∧
      maskedSum (I.items.map Prod.snd) mask true ≤ I.capacity} := rfl

/-- Membership characterization for `Computability.knapsackLanguage`. -/
@[simp, grind =]
lemma mem_knapsackLanguage_iff (I : KnapsackInstance) :
    I ∈ knapsackLanguage ↔ ∃ mask : List Bool, mask.length = I.items.length ∧
      I.targetUtility ≤ maskedSum (I.items.map Prod.fst) mask true ∧
      maskedSum (I.items.map Prod.snd) mask true ≤ I.capacity := Iff.rfl

private lemma maskedSum_map_eq_sum_fin {α : Type*} (xs : List α) (f : α → ℕ)
    (mask : List Bool) (h : mask.length = xs.length) :
    maskedSum (xs.map f) mask true =
      ∑ j : Fin xs.length, if mask.getD j.1 false = true then f xs[j] else 0 := by
  induction xs generalizing mask with
  | nil => simp
  | cons x xs ih =>
    cases mask with
    | nil => simp at h
    | cons b bs =>
      have hs : (∑ j : Fin (x :: xs).length,
          if (b :: bs).getD j.1 false = true then f (x :: xs)[j] else 0) =
          (if b = true then f x else 0) +
            ∑ j : Fin xs.length, if bs.getD j.1 false = true then f xs[j] else 0 :=
        Fin.sum_univ_succ (n := xs.length) (fun j : Fin (xs.length + 1) ↦
          if (b :: bs).getD j.1 false = true then f (x :: xs)[j] else 0)
      rw [List.map_cons, maskedSum_cons, hs, ih bs (by simpa using h)]

/-- `Finset`-subset characterization of `Computability.knapsackLanguage`: `I ∈ knapsackLanguage`
if and only if there exists a subset `S : Finset (Fin I.items.length)` with total utility
`≥ I.targetUtility` and total weight `≤ I.capacity`. -/
theorem mem_knapsackLanguage_iff_finset (I : KnapsackInstance) :
    I ∈ knapsackLanguage ↔ ∃ S : Finset (Fin I.items.length),
      I.targetUtility ≤ (∑ j ∈ S, (I.items[j]).1) ∧
      (∑ j ∈ S, (I.items[j]).2) ≤ I.capacity := by
  rw [mem_knapsackLanguage_iff]
  constructor
  · rintro ⟨mask, hlen, hU, hW⟩
    let S : Finset (Fin I.items.length) := Finset.univ.filter fun j ↦ mask.getD j.1 false = true
    have hU' : maskedSum (I.items.map Prod.fst) mask true = ∑ j ∈ S, (I.items[j]).1 := by
      rw [maskedSum_map_eq_sum_fin I.items Prod.fst mask hlen, ← Finset.sum_filter]
    have hW' : maskedSum (I.items.map Prod.snd) mask true = ∑ j ∈ S, (I.items[j]).2 := by
      rw [maskedSum_map_eq_sum_fin I.items Prod.snd mask hlen, ← Finset.sum_filter]
    exact ⟨S, hU' ▸ hU, hW' ▸ hW⟩
  · rintro ⟨S, hU, hW⟩
    let mask : List Bool := (List.finRange I.items.length).map fun j ↦ decide (j ∈ S)
    have hlen : mask.length = I.items.length := by simp [mask]
    have hget : ∀ j : Fin I.items.length, mask.getD j.1 false = decide (j ∈ S) := fun j ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]; simp [mask]
    have hflt : Finset.univ.filter (fun j : Fin I.items.length ↦ mask.getD j.1 false = true) =
        S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget j, decide_eq_true_eq]
    refine ⟨mask, hlen, ?_, ?_⟩
    · rw [maskedSum_map_eq_sum_fin I.items Prod.fst mask hlen, ← Finset.sum_filter, hflt]
      exact hU
    · rw [maskedSum_map_eq_sum_fin I.items Prod.snd mask hlen, ← Finset.sum_filter, hflt]
      exact hW

/-- Positive-utility, capacity-bounded 0-1 Binary Knapsack decision language: instances whose items
all satisfy `1 ≤ v_j` and `w_j ≤ capacity`, and which belong to `knapsackLanguage`. -/
def posKnapsackLanguage : Set KnapsackInstance :=
  {I | (∀ p ∈ I.items, 1 ≤ p.1 ∧ p.2 ≤ I.capacity) ∧ I ∈ knapsackLanguage}

/-- Definitional unfolding of `Computability.posKnapsackLanguage`. -/
lemma posKnapsackLanguage_def :
    posKnapsackLanguage =
      {I : KnapsackInstance | (∀ p ∈ I.items, 1 ≤ p.1 ∧ p.2 ≤ I.capacity) ∧
        I ∈ knapsackLanguage} := rfl

/-- Membership characterization for `Computability.posKnapsackLanguage`. -/
@[simp, grind =]
lemma mem_posKnapsackLanguage_iff (I : KnapsackInstance) :
    I ∈ posKnapsackLanguage ↔
      (∀ p ∈ I.items, 1 ≤ p.1 ∧ p.2 ≤ I.capacity) ∧ I ∈ knapsackLanguage := Iff.rfl

/-- Concrete yes-instance witness for 0-1 Binary Knapsack with strictly positive utilities and
individual weights bounded by `capacity`. -/
def yesWitnessKnapsack : KnapsackInstance :=
  { items := [(4, 3), (5, 4), (3, 2)], targetUtility := 7, capacity := 5 }

/-- Concrete no-instance witness for 0-1 Binary Knapsack whose items satisfy strictly positive
utilities and `w_j ≤ capacity`, and whose total utility exceeds `targetUtility`, yet no feasible
packing reaches `targetUtility`. -/
def noWitnessKnapsack : KnapsackInstance :=
  { items := [(4, 3), (3, 3), (3, 3)], targetUtility := 7, capacity := 5 }

/-- `yesWitnessKnapsack` belongs to `posKnapsackLanguage`. -/
theorem yesWitnessKnapsack_mem_posKnapsack : yesWitnessKnapsack ∈ posKnapsackLanguage := by
  refine ⟨fun p hp ↦ ?_, ⟨[true, false, true], rfl, ?_, ?_⟩⟩
  · simp only [yesWitnessKnapsack, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · simp [yesWitnessKnapsack]
  · simp [yesWitnessKnapsack]

/-- `yesWitnessKnapsack` belongs to `knapsackLanguage`. -/
theorem yesWitnessKnapsack_mem : yesWitnessKnapsack ∈ knapsackLanguage :=
  yesWitnessKnapsack_mem_posKnapsack.2

/-- Every item of `noWitnessKnapsack` has strictly positive utility and weight at most
`capacity`. -/
theorem noWitnessKnapsack_posCond :
    ∀ p ∈ noWitnessKnapsack.items, 1 ≤ p.1 ∧ p.2 ≤ noWitnessKnapsack.capacity := by
  intro p hp
  simp only [noWitnessKnapsack, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

/-- `noWitnessKnapsack` does not belong to `knapsackLanguage`. -/
theorem noWitnessKnapsack_not_mem : noWitnessKnapsack ∉ knapsackLanguage := by
  rintro ⟨mask, hlen, hU, hW⟩
  rcases mask with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
  · simp [noWitnessKnapsack] at hlen
  · simp [noWitnessKnapsack] at hlen
  · simp [noWitnessKnapsack] at hlen
  · cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [noWitnessKnapsack] at hU hW
  · simp [noWitnessKnapsack] at hlen

/-- `noWitnessKnapsack` does not belong to `posKnapsackLanguage`. -/
theorem noWitnessKnapsack_not_mem_posKnapsack : noWitnessKnapsack ∉ posKnapsackLanguage :=
  fun h ↦ noWitnessKnapsack_not_mem h.2

/-- Non-vacuity: `knapsackLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_knapsackLanguage :
    ∃ I₁ I₂ : KnapsackInstance, I₁ ∈ knapsackLanguage ∧ I₂ ∉ knapsackLanguage :=
  ⟨yesWitnessKnapsack, noWitnessKnapsack, yesWitnessKnapsack_mem, noWitnessKnapsack_not_mem⟩

/-- Non-vacuity: `posKnapsackLanguage` contains both yes- and no-instances satisfying the
positive-utility and bounded-weight side conditions. -/
theorem exists_mem_and_not_mem_posKnapsackLanguage :
    ∃ I₁ I₂ : KnapsackInstance,
      I₁ ∈ posKnapsackLanguage ∧
      (∀ p ∈ I₂.items, 1 ≤ p.1 ∧ p.2 ≤ I₂.capacity) ∧
      I₂ ∉ posKnapsackLanguage :=
  ⟨yesWitnessKnapsack, noWitnessKnapsack, yesWitnessKnapsack_mem_posKnapsack,
    noWitnessKnapsack_posCond, noWitnessKnapsack_not_mem_posKnapsack⟩

/-! ### Section 2: Polynomial-Time Field Extractors and Unconditional `InNP` Membership -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pble {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binary

end LocalCombinators

/-- Reinterpreting an encoded `KnapsackInstance` as its underlying `knapsackFlatList` under
`encodeBinaryNatList` is computable in polynomial time. -/
theorem computableInPolyTime_knapsackFlatList :
    ComputableInPolyTime encodeKnapsack encodeBinaryNatList knapsackFlatList := by
  rcases computableInPolyTime_iff.mp (computableInPolyTime_id encodeBinaryNatList) with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ M.outputsFun (knapsackFlatList I) }⟩

/-- Extracting `I.targetUtility` in binary (`encodeBinaryNat`) from `encodeKnapsack I` is
computable in polynomial time. -/
theorem computableInPolyTime_targetUtility_knapsack :
    ComputableInPolyTime encodeKnapsack encodeBinaryNat KnapsackInstance.targetUtility :=
  ((computableInPolyTime_knapsackFlatList.prodMk (pconst 0)).comp
    computableInPolyTime_getD_binaryNatList).of_eq fun I ↦ knapsackFlatList_getD_zero I

/-- Extracting `I.capacity` in binary (`encodeBinaryNat`) from `encodeKnapsack I` is computable in
polynomial time. -/
theorem computableInPolyTime_capacity_knapsack :
    ComputableInPolyTime encodeKnapsack encodeBinaryNat KnapsackInstance.capacity :=
  ((computableInPolyTime_knapsackFlatList.prodMk (pconst 1)).comp
    computableInPolyTime_getD_binaryNatList).of_eq fun I ↦ knapsackFlatList_getD_one I

/-- Extracting the item count `I.items.length` in unary (`unaryUnit`) from `encodeKnapsack I` is
computable in polynomial time. -/
theorem computableInPolyTime_numItems_knapsack :
    ComputableInPolyTime encodeKnapsack unaryUnit (fun I ↦ I.items.length) :=
  (pdiv (psub (computableInPolyTime_knapsackFlatList.comp computableInPolyTime_length_binaryNatList)
    (pconst 2)) (pconst 2)).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [length_knapsackFlatList]
      omega

private lemma range_map_getD_eq {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun j ↦ l.getD j d) = l := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- Extracting the utility list `I.items.map Prod.fst` under `encodeBinaryNatList` from
`encodeKnapsack I` is computable in polynomial time. -/
theorem computableInPolyTime_utilities_knapsack :
    ComputableInPolyTime encodeKnapsack encodeBinaryNatList (fun I ↦ I.items.map Prod.fst) := by
  have helem : ComputableInPolyTime (encodeProdList encodeKnapsack unaryUnit) encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦ (knapsackFlatList q.1).getD (2 + 2 * q.2) 0) :=
    ((pfst.comp computableInPolyTime_knapsackFlatList).prodMk
      (padd (pconst 2) (pmul (pconst 2) psnd))).comp computableInPolyTime_getD_binaryNatList
  refine (computableInPolyTime_numItems_knapsack.build_binaryNatList helem).of_eq fun I ↦ ?_
  simp only [knapsackFlatList_getD_fst]
  have hlen : I.items.length = (I.items.map Prod.fst).length := by simp
  conv_lhs => rw [hlen]
  exact range_map_getD_eq (I.items.map Prod.fst) 0

/-- Extracting the weight list `I.items.map Prod.snd` under `encodeBinaryNatList` from
`encodeKnapsack I` is computable in polynomial time. -/
theorem computableInPolyTime_weights_knapsack :
    ComputableInPolyTime encodeKnapsack encodeBinaryNatList (fun I ↦ I.items.map Prod.snd) := by
  have helem : ComputableInPolyTime (encodeProdList encodeKnapsack unaryUnit) encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦ (knapsackFlatList q.1).getD (2 + 2 * q.2 + 1) 0) :=
    ((pfst.comp computableInPolyTime_knapsackFlatList).prodMk
      (padd (padd (pconst 2) (pmul (pconst 2) psnd)) (pconst 1))).comp
      computableInPolyTime_getD_binaryNatList
  refine (computableInPolyTime_numItems_knapsack.build_binaryNatList helem).of_eq fun I ↦ ?_
  simp only [knapsackFlatList_getD_snd]
  have hlen : I.items.length = (I.items.map Prod.snd).length := by simp
  conv_lhs => rw [hlen]
  exact range_map_getD_eq (I.items.map Prod.snd) 0

/-- `knapsackLanguage` belongs to `InNP encodeKnapsack` (unconditionally). -/
theorem knapsackLanguage_inNP : InNP encodeKnapsack knapsackLanguage := by
  let enc := encodeProdList encodeKnapsack (id : List Bool → List Bool)
  have hLenChk : ComputableInPolyTime enc encodeBool
      (fun p : KnapsackInstance × List Bool ↦ decide (p.2.length = p.1.items.length)) :=
    peq (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (pfst.comp computableInPolyTime_numItems_knapsack)
  have hUtilSum : ComputableInPolyTime enc encodeBinaryNat
      (fun p : KnapsackInstance × List Bool ↦ maskedSum (p.1.items.map Prod.fst) p.2 true) :=
    ((pfst.comp computableInPolyTime_utilities_knapsack).prodMk psnd).comp
      computableInPolyTime_maskedSum_binary
  have hWtSum : ComputableInPolyTime enc encodeBinaryNat
      (fun p : KnapsackInstance × List Bool ↦ maskedSum (p.1.items.map Prod.snd) p.2 true) :=
    ((pfst.comp computableInPolyTime_weights_knapsack).prodMk psnd).comp
      computableInPolyTime_maskedSum_binary
  have hUtilChk := pble (pfst.comp computableInPolyTime_targetUtility_knapsack) hUtilSum
  have hWtChk := pble hWtSum (pfst.comp computableInPolyTime_capacity_knapsack)
  refine inNP_iff.mpr ⟨Polynomial.X, _, (hLenChk.and hUtilChk).and hWtChk, fun I ↦ ?_⟩
  simp only [mem_knapsackLanguage_iff, Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨mask, hlen, hU, hW⟩
    exact ⟨mask, hlen ▸ items_length_le_encodeKnapsack I, ⟨hlen, hU⟩, hW⟩
  · rintro ⟨w, _, ⟨hlen, hU⟩, hW⟩
    exact ⟨w, hlen, hU, hW⟩

/-- `posKnapsackLanguage` belongs to `InNP encodeKnapsack` (unconditionally). -/
theorem posKnapsackLanguage_inNP : InNP encodeKnapsack posKnapsackLanguage := by
  let enc := encodeProdList encodeKnapsack unaryUnit
  have hUtilJ : ComputableInPolyTime enc encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦ (q.1.items.map Prod.fst).getD q.2 0) :=
    ((pfst.comp computableInPolyTime_utilities_knapsack).prodMk psnd).comp
      computableInPolyTime_getD_binaryNatList
  have hWtJ : ComputableInPolyTime enc encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦ (q.1.items.map Prod.snd).getD q.2 0) :=
    ((pfst.comp computableInPolyTime_weights_knapsack).prodMk psnd).comp
      computableInPolyTime_getD_binaryNatList
  have hPosJ := pble (pconst 1) hUtilJ
  have hCapJ := pble hWtJ (pfst.comp computableInPolyTime_capacity_knapsack)
  let d : KnapsackInstance → Bool := fun I ↦
    (List.range I.items.length).all fun j ↦
      decide (1 ≤ (I.items.map Prod.fst).getD j 0) &&
      decide ((I.items.map Prod.snd).getD j 0 ≤ I.capacity)
  have hdP : ComputableInPolyTime encodeKnapsack encodeBool d :=
    computableInPolyTime_numItems_knapsack.forall_lt (hPosJ.and hCapJ)
  have hd_iff : ∀ I, d I = true ↔ ∀ p ∈ I.items, 1 ≤ p.1 ∧ p.2 ≤ I.capacity := by
    intro I
    simp only [d, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have hj' := h j hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj] at hj'
      exact hj'
    · intro h j hj
      have hmem := h (I.items[j]'hj) (List.getElem_mem hj)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
      exact hmem
  have hSet : posKnapsackLanguage =
      knapsackLanguage ∩ {I : KnapsackInstance | d I = true} := by
    ext I
    simp only [mem_posKnapsackLanguage_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, hd_iff]
    tauto
  rw [hSet]
  exact knapsackLanguage_inNP.inter_inP (InP.of_bool_computableInPolyTime d hdP)

/-! ### Section 3: Karp Reduction from `posPartitionLanguage` and $\mathrm{NP}$-Completeness -/

/-- Karp's polynomial-time reduction mapping `ds : List ℕ` (`posPartitionLanguage`) to a
0-1 Binary Knapsack instance (`KnapsackInstance`), setting `items := ds.map (d ↦ (d, d))`,
`targetUtility := ds.sum / 2`, and `capacity := ds.sum / 2` on valid even-sum inputs with
`2 ≤ ds.length`, `∀ d ∈ ds, 1 ≤ d`, and `∀ d ∈ ds, d ≤ ds.sum / 2`, and mapping invalid inputs
to a canonical infeasible positive-utility capacity-bounded instance. -/
def partitionToKnapsack (ds : List ℕ) : KnapsackInstance :=
  if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 ∧ (∀ d ∈ ds, d ≤ ds.sum / 2) then
    { items := ds.map (fun d ↦ (d, d)), targetUtility := ds.sum / 2, capacity := ds.sum / 2 }
  else
    { items := [(1, 0)], targetUtility := 2, capacity := 0 }

/-- Definitional unfolding of `Computability.partitionToKnapsack`. -/
lemma partitionToKnapsack_def (ds : List ℕ) :
    partitionToKnapsack ds =
      if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 ∧ (∀ d ∈ ds, d ≤ ds.sum / 2) then
        { items := ds.map (fun d ↦ (d, d)), targetUtility := ds.sum / 2, capacity := ds.sum / 2 }
      else
        { items := [(1, 0)], targetUtility := 2, capacity := 0 } := rfl

/-- Every instance produced by `partitionToKnapsack` satisfies positive utilities (`1 ≤ p.1`) and
individual weights bounded by capacity (`p.2 ≤ capacity`). -/
theorem partitionToKnapsack_posCond (ds : List ℕ) :
    ∀ p ∈ (partitionToKnapsack ds).items, 1 ≤ p.1 ∧ p.2 ≤ (partitionToKnapsack ds).capacity := by
  rw [partitionToKnapsack_def]
  split_ifs with h
  · intro p hp
    rcases List.mem_map.mp hp with ⟨d, hd, rfl⟩
    exact ⟨h.2.1 d hd, h.2.2.2 d hd⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    decide

private lemma getElem_le_maskedSum (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) (j : ℕ) (hj : j < ds.length) :
    ds[j] ≤ maskedSum ds mask (mask[j]'(hlen ▸ hj)) := by
  induction ds generalizing mask j with
  | nil => simp at hj
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      cases j with
      | zero => simp [maskedSum_cons]
      | succ j' =>
        have h1 := ih bs (by simpa using hlen) j' (by simpa using hj)
        simp only [List.getElem_cons_succ, maskedSum_cons]
        omega

private lemma elseKnapsack_not_mem :
    ({ items := [(1, 0)], targetUtility := 2, capacity := 0 } : KnapsackInstance) ∉
      knapsackLanguage := by
  rintro ⟨mask, hlen, hU, _⟩
  rcases mask with _ | ⟨b, _ | _⟩
  · simp at hlen
  · cases b <;> simp [maskedSum_cons] at hU
  · simp at hlen

/-- Soundness and completeness of `partitionToKnapsack` with respect to `knapsackLanguage`:
`partitionToKnapsack ds ∈ knapsackLanguage` if and only if `ds ∈ posPartitionLanguage`. -/
theorem partitionToKnapsack_mem_knapsack_iff (ds : List ℕ) :
    partitionToKnapsack ds ∈ knapsackLanguage ↔ ds ∈ posPartitionLanguage := by
  rw [partitionToKnapsack_def, mem_posPartitionLanguage_iff, mem_partitionLanguage_iff]
  split_ifs with hcond
  · rw [mem_knapsackLanguage_iff]
    obtain ⟨h2, hpos, _, _⟩ := hcond
    have hmap1 : ((ds.map fun d ↦ (d, d)).map Prod.fst) = ds := by
      simp [List.map_map, Function.comp_def]
    have hmap2 : ((ds.map fun d ↦ (d, d)).map Prod.snd) = ds := by
      simp [List.map_map, Function.comp_def]
    simp only [List.length_map, hmap1, hmap2]
    constructor
    · rintro ⟨mask, hlen, hU, hW⟩
      refine ⟨h2, hpos, mask, hlen, ?_⟩
      have htot := maskedSum_true_add_false ds mask hlen
      omega
    · rintro ⟨_, _, mask, hlen, heq⟩
      have htot := maskedSum_true_add_false ds mask hlen
      exact ⟨mask, hlen, by omega, by omega⟩
  · refine ⟨fun h ↦ (elseKnapsack_not_mem h).elim, fun ⟨h2, hpos, mask, hlen, heq⟩ ↦ ?_⟩
    have htot := maskedSum_true_add_false ds mask hlen
    have heven : ds.sum % 2 = 0 := by omega
    have hle : ∀ d ∈ ds, d ≤ ds.sum / 2 := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
      have hmem := getElem_le_maskedSum ds mask hlen j hj
      cases hb : mask[j]'(hlen ▸ hj) <;> rw [hb] at hmem <;> omega
    exact (hcond ⟨h2, hpos, heven, hle⟩).elim

/-- Soundness and completeness of `partitionToKnapsack` with respect to `posKnapsackLanguage`:
`partitionToKnapsack ds ∈ posKnapsackLanguage` if and only if `ds ∈ posPartitionLanguage`. -/
theorem partitionToKnapsack_mem_posKnapsack_iff (ds : List ℕ) :
    partitionToKnapsack ds ∈ posKnapsackLanguage ↔ ds ∈ posPartitionLanguage := by
  rw [mem_posKnapsackLanguage_iff, partitionToKnapsack_mem_knapsack_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨partitionToKnapsack_posCond ds, h⟩⟩

private lemma flatMap_dup_getD (ds : List ℕ) (k : ℕ) :
    (ds.flatMap (fun d ↦ [d, d])).getD k 0 = ds.getD (k / 2) 0 := by
  induction ds generalizing k with
  | nil => simp
  | cons d ds ih =>
    rcases k with _ | _ | k'
    · rfl
    · rfl
    · rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_succ,
        show (k' + 2) / 2 = k' / 2 + 1 by omega, List.getD_cons_succ, ih k']

private lemma length_flatMap_dup (ds : List ℕ) :
    (ds.flatMap (fun d ↦ [d, d])).length = 2 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- `partitionToKnapsack` is computable in polynomial time from `encodeBinaryNatList` to
`encodeKnapsack`. -/
theorem computableInPolyTime_partitionToKnapsack :
    ComputableInPolyTime encodeBinaryNatList encodeKnapsack partitionToKnapsack := by
  have hLen2 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ decide (2 ≤ ds.length)) :=
    ((pconst 2).prodMk computableInPolyTime_length_binaryNatList).comp
      computableInPolyTime_le_unary
  have hPos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ (List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) :=
    computableInPolyTime_length_binaryNatList.forall_lt
      (((pconst 1).prodMk computableInPolyTime_getD_binaryNatList).comp
        computableInPolyTime_le_binary)
  have hEven : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ !(decide (ds.sum % 2 = 1))) :=
    (computableInPolyTime_sum_binaryNatList.comp computableInPolyTime_modTwo_binary).not
  have hHalf : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun ds ↦ ds.sum / 2) :=
    computableInPolyTime_sum_binaryNatList.comp computableInPolyTime_divTwo_binary
  have hBound : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ (List.range ds.length).all fun j ↦ decide (ds.getD j 0 ≤ ds.sum / 2)) :=
    computableInPolyTime_length_binaryNatList.forall_lt
      ((computableInPolyTime_getD_binaryNatList.prodMk (pfst.comp hHalf)).comp
        computableInPolyTime_le_binary)
  let cond : List ℕ → Bool := fun ds ↦
    decide (2 ≤ ds.length) &&
    ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
    !(decide (ds.sum % 2 = 1)) &&
    ((List.range ds.length).all fun j ↦ decide (ds.getD j 0 ≤ ds.sum / 2))
  have hCond : ComputableInPolyTime encodeBinaryNatList encodeBool cond :=
    ((hLen2.and hPos).and hEven).and hBound
  have hCondIff : ∀ ds, cond ds = true ↔
      2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 ∧ (∀ d ∈ ds, d ≤ ds.sum / 2) := by
    intro ds
    simp only [cond, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', decide_eq_false_iff_not]
    have hposIff : (∀ j < ds.length, 1 ≤ ds.getD j 0) ↔ ∀ d ∈ ds, 1 ≤ d := by
      constructor
      · intro h d hd
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
        have hj' := h j hj
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hj'
      · intro h j hj
        have hmem := h (ds[j]'hj) (List.getElem_mem hj)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hmem
    have hbdIff : (∀ j < ds.length, ds.getD j 0 ≤ ds.sum / 2) ↔ ∀ d ∈ ds, d ≤ ds.sum / 2 := by
      constructor
      · intro h d hd
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
        have hj' := h j hj
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hj'
      · intro h j hj
        have hmem := h (ds[j]'hj) (List.getElem_mem hj)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hmem
    have hevenIff : ¬ds.sum % 2 = 1 ↔ ds.sum % 2 = 0 := by omega
    rw [hposIff, hbdIff, hevenIff, and_assoc, and_assoc]
  have hThenLen : ComputableInPolyTime encodeBinaryNatList unaryUnit
      (fun ds ↦ 2 + 2 * ds.length) :=
    padd (pconst 2) (pmul (pconst 2) computableInPolyTime_length_binaryNatList)
  let elem : List ℕ × ℕ → ℕ := fun q ↦ if q.2 < 2 then q.1.sum / 2 else q.1.getD ((q.2 - 2) / 2) 0
  have hElem : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      elem := by
    refine (ComputableInPolyTime.ite ((psnd.prodMk (pconst 2)).comp computableInPolyTime_lt_unary)
      (pfst.comp hHalf)
      ((pfst.prodMk (pdiv (psub psnd (pconst 2)) (pconst 2))).comp
        computableInPolyTime_getD_binaryNatList)).of_eq fun q ↦ ?_
    dsimp only [elem, Function.comp_apply]
    simp only [decide_eq_true_eq]
  have hThenBuild := hThenLen.build_binaryNatList hElem
  have hThenEq : ∀ ds, (List.range (2 + 2 * ds.length)).map (fun i ↦ elem (ds, i)) =
      knapsackFlatList { items := ds.map (fun d ↦ (d, d)), targetUtility := ds.sum / 2,
                         capacity := ds.sum / 2 } := by
    intro ds
    refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
    · simp only [List.length_map, List.length_range, length_knapsackFlatList, List.length_map]
    · simp only [List.length_map, List.length_range] at hi₁
      simp only [List.getElem_map, List.getElem_range, elem]
      have hflat : (ds.map (fun d ↦ (d, d))).flatMap (fun p ↦ [p.1, p.2]) =
          ds.flatMap (fun d ↦ [d, d]) := by
        rw [List.flatMap_map]
      have hget :
          (knapsackFlatList { items := ds.map (fun d ↦ (d, d)), targetUtility := ds.sum / 2,
                              capacity := ds.sum / 2 })[i]'hi₂ =
          (knapsackFlatList { items := ds.map (fun d ↦ (d, d)), targetUtility := ds.sum / 2,
                              capacity := ds.sum / 2 }).getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
      rw [hget, knapsackFlatList_def]
      dsimp only
      rw [hflat]
      split_ifs with hi
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
      · rw [List.cons_append, List.cons_append, List.nil_append,
          show i = (i - 1) + 1 by omega, List.getD_cons_succ,
          show i - 1 = (i - 2) + 1 by omega, List.getD_cons_succ, flatMap_dup_getD,
          show (i - 2 + 1 + 1 - 2) / 2 = (i - 2) / 2 by omega]
  have hElse : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun _ ↦ knapsackFlatList { items := [(1, 0)], targetUtility := 2, capacity := 0 }) :=
    pconst _
  have hFlat : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ds ↦ knapsackFlatList (partitionToKnapsack ds)) := by
    refine (ComputableInPolyTime.ite hCond (hThenBuild.of_eq hThenEq) hElse).of_eq fun ds ↦ ?_
    rw [partitionToKnapsack_def]
    split_ifs with hct hc hc
    · rfl
    · exact absurd ((hCondIff ds).mp hct) hc
    · exact absurd ((hCondIff ds).mpr hc) hct
    · rfl
  rcases computableInPolyTime_iff.mp hFlat with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun ds ↦ M.outputsFun ds }⟩

/-- Polynomial-time many-one reduction from `posPartitionLanguage` to `knapsackLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_knapsack :
    PolyTimeManyOneReducible encodeBinaryNatList encodeKnapsack
      posPartitionLanguage knapsackLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToKnapsack, computableInPolyTime_partitionToKnapsack,
     fun ds ↦ (partitionToKnapsack_mem_knapsack_iff ds).symm⟩

/-- Polynomial-time many-one reduction from `posPartitionLanguage` to `posKnapsackLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_posKnapsack :
    PolyTimeManyOneReducible encodeBinaryNatList encodeKnapsack
      posPartitionLanguage posKnapsackLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToKnapsack, computableInPolyTime_partitionToKnapsack,
     fun ds ↦ (partitionToKnapsack_mem_posKnapsack_iff ds).symm⟩

/-- **Karp's Theorem**: `knapsackLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeKnapsack`. -/
theorem knapsackLanguage_isNPHard : IsNPHard encodeKnapsack knapsackLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_knapsack)

/-- **Karp's Theorem**: `knapsackLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeKnapsack`. -/
theorem knapsackLanguage_isNPComplete : IsNPComplete encodeKnapsack knapsackLanguage :=
  IsNPComplete.of_threeSAT_reducible knapsackLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_knapsack)

/-- `posKnapsackLanguage` (positive-utility, capacity-bounded 0-1 Binary Knapsack) is
unconditionally $\mathrm{NP}$-hard under `encodeKnapsack`. -/
theorem posKnapsackLanguage_isNPHard : IsNPHard encodeKnapsack posKnapsackLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_posKnapsack)

/-- `posKnapsackLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeKnapsack`. -/
theorem posKnapsackLanguage_isNPComplete : IsNPComplete encodeKnapsack posKnapsackLanguage :=
  IsNPComplete.of_threeSAT_reducible posKnapsackLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_posKnapsack)

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for 0-1 Binary Knapsack**:
`knapsackLanguage` belongs to `InP encodeKnapsack` if and only if `InP encodeKnapsack` and
`InNP encodeKnapsack` coincide on all decision languages over `KnapsackInstance`. -/
theorem inP_knapsackLanguage_iff_eq :
    InP encodeKnapsack knapsackLanguage ↔
      {S : Set KnapsackInstance | InP encodeKnapsack S} =
        {S : Set KnapsackInstance | InNP encodeKnapsack S} :=
  knapsackLanguage_isNPComplete.inP_iff_eq

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Positive 0-1 Binary Knapsack**:
`posKnapsackLanguage` belongs to `InP encodeKnapsack` if and only if `InP encodeKnapsack` and
`InNP encodeKnapsack` coincide on all decision languages over `KnapsackInstance`. -/
theorem inP_posKnapsackLanguage_iff_eq :
    InP encodeKnapsack posKnapsackLanguage ↔
      {S : Set KnapsackInstance | InP encodeKnapsack S} =
        {S : Set KnapsackInstance | InNP encodeKnapsack S} :=
  posKnapsackLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance reduction witness: `partitionToKnapsack [5, 5, 2, 2]` belongs to
`posKnapsackLanguage` (and hence `knapsackLanguage`). -/
theorem partitionToKnapsack_witness_5522_mem :
    partitionToKnapsack [5, 5, 2, 2] ∈ posKnapsackLanguage :=
  (partitionToKnapsack_mem_posKnapsack_iff [5, 5, 2, 2]).mpr partition_witness_5522.2.2.1

/-- Concrete no-instance reduction witness: `partitionToKnapsack [4, 3, 3]` does not belong to
`knapsackLanguage` (and hence does not belong to `posKnapsackLanguage`). -/
theorem partitionToKnapsack_witness_433_not_mem :
    partitionToKnapsack [4, 3, 3] ∉ knapsackLanguage := by
  rw [partitionToKnapsack_mem_knapsack_iff, mem_posPartitionLanguage_iff]
  exact fun h ↦ partition_witness_433.2.2.1 h.2.2

end Computability
