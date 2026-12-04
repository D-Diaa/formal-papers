module

public import PaperLib.Analysis.Convex.StarCone.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Binary Steepest-Descent Trust-Region Optimization

Layer 3 formalization of deterministic steepest-descent trust-region optimization over the
binary hypercube `{0, 1}^ι`:

1. **Binary hypercube & $\ell^1$ linearization**: coordinate flip sets (`Optimization.flipSet`),
   subset flipping (`Optimization.flipVec`), reduced costs (`Optimization.reducedCost`), and exact
   identities equating $\ell^1$ Hamming distance (`StarCone.l1Dist`) with flip-set cardinality and
   linear model change with the flip-set sum of reduced costs.
2. **Deterministic greedy knapsack solver**: negative reduced-cost coordinates
   (`Optimization.negReducedCoords`), lexicographic tie-broken greedy key and selection
   (`Optimization.greedyKey`, `Optimization.greedySelectSet`), greedy trust-region step
   (`Optimization.greedyBinaryStep`), global optimality over
   `{α | IsBinaryVec α ∧ StarCone.l1Dist α β ≤ Δ}` via an exchange argument
   (`Optimization.isMinOn_greedyBinaryStep`), and Hamming-1 stationarity equivalence.
3. **Safeguarded binary trust-region algorithm**: state record (`Optimization.BinaryTRState`),
   guarded transition (`Optimization.binaryTRStep`) checking stationarity prior to division,
   iterate sequence (`Optimization.binaryTRIter`), invariance of binarity and bounded radius,
   antitonicity of objective values for `0 ≤ rhoHat`, explicit finite termination bound
   (`Optimization.binaryTRIter_halted_at_bound`), and early-exit stationarity characterization.
4. **Concrete `Fin 2` witnesses**: positive 1-step greedy convergence with deterministic sorting
   and tie-breaking, and a negative bilinear saddle early-exit witness.

## Main declarations

* `Optimization.reducedCost`, `Optimization.reducedCost_def`, `Optimization.reducedCost_apply`,
  `Optimization.reducedCost_eq_of_zero`, `Optimization.reducedCost_eq_of_one`,
  `Optimization.reducedCost_zero`, `Optimization.reducedCost_one`.
* `Optimization.flipVec`, `Optimization.flipVec_def`, `Optimization.flipVec_apply`,
  `Optimization.flipVec_isBinaryVec`, `Optimization.flipSet`, `Optimization.flipSet_def`,
  `Optimization.mem_flipSet`, `Optimization.flipSet_flipVec`, `Optimization.flipVec_flipSet`,
  `Optimization.l1Dist_flipVec`, `Optimization.l1Dist_eq_card_flipSet`,
  `Optimization.sum_mul_sub_flipVec`, `Optimization.sum_mul_sub_eq_sum_flipSet`.
* `Optimization.negReducedCoords`, `Optimization.negReducedCoords_def`,
  `Optimization.mem_negReducedCoords`, `Optimization.greedyKey`, `Optimization.greedyKey_apply`,
  `Optimization.greedySelectSet`, `Optimization.greedySelectSet_def`,
  `Optimization.greedyBinaryStep`, `Optimization.greedyBinaryStep_def`,
  `Optimization.isBinaryVec_greedyBinaryStep`, `Optimization.l1Dist_greedyBinaryStep_le`,
  `Optimization.greedySelectSet_eq_empty_of_lt_one`,
  `Optimization.greedyBinaryStep_eq_self_of_lt_one`, `Optimization.greedySelectSet_lex_lt`,
  `Optimization.greedySelectSet_le_of_mem_sdiff`, `Optimization.isMinOn_greedyBinaryStep`,
  `Optimization.greedyBinaryStep_eq_self_iff_nonneg`,
  `Optimization.greedyBinaryStep_eq_self_iff_hammingOne_stationary`,
  `Optimization.sum_mul_sub_greedyBinaryStep_lt_zero`.
* `Optimization.BinaryTRState`, `Optimization.binaryTRStep`, `Optimization.binaryTRStep_def`,
  `Optimization.binaryTRStep_of_delta_lt_one`, `Optimization.binaryTRStep_of_early_exit`,
  `Optimization.binaryTRStep_of_sufficient_decrease`, `Optimization.binaryTRStep_of_accept`,
  `Optimization.binaryTRStep_of_reject`, `Optimization.binaryTRStep_cases`,
  `Optimization.binaryTRIter`, `Optimization.binaryTRIter_zero`, `Optimization.binaryTRIter_succ`,
  `Optimization.binaryTRIter_eq_of_halted`, `Optimization.isBinaryVec_binaryTRIter`,
  `Optimization.delta_nonneg_binaryTRIter`, `Optimization.delta_le_max_binaryTRIter`,
  `Optimization.binaryTRIter_antitone`, `Optimization.binaryTRIter_halted_at_bound`,
  `Optimization.binaryTRStep_early_exit_stationary`.
* `Optimization.binaryTR_fin2_greedy_converges_witness`,
  `Optimization.greedySelectSet_fin2_sort_tieBreak_witness`,
  `Optimization.binaryTR_fin2_saddle_early_exit_witness`.
-/

@[expose] public section

namespace Optimization

open PaperLib

/-! ### 1. Binary Hypercube and $\ell^1$ Distance Linearization -/

section ReducedCostAndFlip

variable {ι : Type*}

/-- The reduced cost `(1 - 2 * β i) * g i` measuring the linear objective change when flipping
a binary coordinate `β i` to `1 - β i`. -/
def reducedCost (g β : ι → ℝ) (i : ι) : ℝ := (1 - 2 * β i) * g i

/-- Definitional unfolding of `reducedCost`. -/
theorem reducedCost_def (g β : ι → ℝ) (i : ι) :
    reducedCost g β i = (1 - 2 * β i) * g i := rfl

@[simp, grind =]
lemma reducedCost_apply (g β : ι → ℝ) (i : ι) :
    reducedCost g β i = (1 - 2 * β i) * g i := rfl

/-- At a coordinate `β i = 0`, `reducedCost g β i` equals `g i`. -/
theorem reducedCost_eq_of_zero {g β : ι → ℝ} {i : ι} (h : β i = 0) :
    reducedCost g β i = g i := by
  simp [h]

/-- At a coordinate `β i = 1`, `reducedCost g β i` equals `-g i`. -/
theorem reducedCost_eq_of_one {g β : ι → ℝ} {i : ι} (h : β i = 1) :
    reducedCost g β i = -g i := by
  simp [h]
  ring

/-- Reduced cost at the zero vector equals the gradient coordinate `g i`. -/
theorem reducedCost_zero (g : ι → ℝ) (i : ι) : reducedCost g 0 i = g i := by
  simp

/-- Reduced cost at the all-ones vector equals `-g i`. -/
theorem reducedCost_one (g : ι → ℝ) (i : ι) : reducedCost g 1 i = -g i := by
  simp
  ring

/-- Vector obtained from `β` by flipping coordinates in `S` via `x ↦ 1 - x`. -/
noncomputable def flipVec (β : ι → ℝ) (S : Finset ι) (i : ι) : ℝ :=
  @ite ℝ (i ∈ S) (Classical.propDecidable _) (1 - β i) (β i)

/-- Definitional unfolding of `flipVec`. -/
theorem flipVec_def (β : ι → ℝ) (S : Finset ι) (i : ι) :
    flipVec β S i = @ite ℝ (i ∈ S) (Classical.propDecidable _) (1 - β i) (β i) := rfl

@[simp, grind =]
lemma flipVec_apply (β : ι → ℝ) (S : Finset ι) (i : ι) :
    flipVec β S i = @ite ℝ (i ∈ S) (Classical.propDecidable _) (1 - β i) (β i) := rfl

/-- Value of `flipVec β S` at a flipped coordinate `i ∈ S`. -/
theorem flipVec_of_mem {β : ι → ℝ} {S : Finset ι} {i : ι} (hi : i ∈ S) :
    flipVec β S i = 1 - β i := by
  simp [hi]

/-- Value of `flipVec β S` at an unflipped coordinate `i ∉ S`. -/
theorem flipVec_of_notMem {β : ι → ℝ} {S : Finset ι} {i : ι} (hi : i ∉ S) :
    flipVec β S i = β i := by
  simp [hi]

@[simp, grind =]
lemma flipVec_empty (β : ι → ℝ) : flipVec β ∅ = β := by
  ext i
  simp

/-- Flipping any subset of coordinates preserves binarity. -/
theorem flipVec_isBinaryVec {β : ι → ℝ} (hβ : IsBinaryVec β) (S : Finset ι) :
    IsBinaryVec (flipVec β S) := by
  intro i
  by_cases hi : i ∈ S
  · rw [flipVec_of_mem hi]
    exact (hβ i).one_sub
  · rw [flipVec_of_notMem hi]
    exact hβ i

end ReducedCostAndFlip

section FiniteHypercube

variable {ι : Type*} [Fintype ι]

/-- Classical finite set of coordinates where `α` and `β` differ. -/
noncomputable def flipSet (α β : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ α i ≠ β i) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `flipSet`. -/
theorem flipSet_def (α β : ι → ℝ) :
    flipSet α β =
      @Finset.filter ι (fun i ↦ α i ≠ β i) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_flipSet {α β : ι → ℝ} {i : ι} : i ∈ flipSet α β ↔ α i ≠ β i := by
  simp [flipSet_def]

@[simp, grind =]
lemma flipSet_self (β : ι → ℝ) : flipSet β β = ∅ := by
  ext i
  simp

/-- `flipSet` is symmetric in its two vector arguments. -/
theorem flipSet_comm (α β : ι → ℝ) : flipSet α β = flipSet β α := by
  ext i
  simp [ne_comm]

/-- `flipSet α β = ∅` if and only if `α = β`. -/
theorem flipSet_eq_empty_iff {α β : ι → ℝ} : flipSet α β = ∅ ↔ α = β := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp [funext_iff]

/-- For a binary vector `β`, `flipSet (flipVec β S) β` recovers `S` exactly. -/
theorem flipSet_flipVec {β : ι → ℝ} (hβ : IsBinaryVec β) (S : Finset ι) :
    flipSet (flipVec β S) β = S := by
  ext i
  rw [mem_flipSet]
  by_cases hi : i ∈ S
  · simp only [hi, iff_true, flipVec_of_mem hi]
    rcases (isBinary_iff _).mp (hβ i) with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  · simp only [hi, flipVec_of_notMem hi, ne_eq, not_true_eq_false]

/-- Any two binary vectors satisfy `flipVec β (flipSet α β) = α`. -/
theorem flipVec_flipSet {α β : ι → ℝ} (hα : IsBinaryVec α) (hβ : IsBinaryVec β) :
    flipVec β (flipSet α β) = α := by
  ext i
  by_cases hi : α i = β i
  · rw [flipVec_of_notMem (by simp [hi]), hi]
  · rw [flipVec_of_mem (by simp [hi])]
    rcases (isBinary_iff _).mp (hα i) with ha | ha <;>
      rcases (isBinary_iff _).mp (hβ i) with hb | hb
    · exact absurd (ha.trans hb.symm) hi
    · rw [ha, hb]; norm_num
    · rw [ha, hb]; norm_num
    · exact absurd (ha.trans hb.symm) hi

/-- Exact $\ell^1$ Hamming distance formula for `flipVec β S` around binary `β`:
`StarCone.l1Dist (flipVec β S) β = S.card`. -/
theorem l1Dist_flipVec {β : ι → ℝ} (hβ : IsBinaryVec β) (S : Finset ι) :
    StarCone.l1Dist (flipVec β S) β = (S.card : ℝ) := by
  classical
  rw [StarCone.l1Dist_eq_sum]
  have hterm : ∀ i : ι, |flipVec β S i - β i| = if i ∈ S then (1 : ℝ) else 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, flipVec_of_mem hi]
      rcases (isBinary_iff _).mp (hβ i) with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    · rw [ite_eq_right hi, flipVec_of_notMem hi, sub_self, abs_zero]
  simp_rw [hterm]
  simp

/-- Exact Hamming characterization on `{0, 1}^ι`: for binary `α` and `β`,
`StarCone.l1Dist α β = (flipSet α β).card`. -/
theorem l1Dist_eq_card_flipSet {α β : ι → ℝ} (hα : IsBinaryVec α) (hβ : IsBinaryVec β) :
    StarCone.l1Dist α β = ((flipSet α β).card : ℝ) := by
  conv_lhs => rw [← flipVec_flipSet hα hβ]
  exact l1Dist_flipVec hβ (flipSet α β)

/-- Linearization of `∑ i, g i * (flipVec β S i - β i)` as `∑ i ∈ S, reducedCost g β i`. -/
theorem sum_mul_sub_flipVec (g β : ι → ℝ) (S : Finset ι) :
    ∑ i : ι, g i * (flipVec β S i - β i) = ∑ i ∈ S, reducedCost g β i := by
  classical
  have hterm : ∀ i : ι,
      g i * (flipVec β S i - β i) = if i ∈ S then reducedCost g β i else 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, flipVec_of_mem hi, reducedCost_apply]
      ring
    · rw [ite_eq_right hi, flipVec_of_notMem hi, sub_self, mul_zero]
  simp_rw [hterm]
  simp

/-- Linearization of the linear model change `∑ i, g i * (α i - β i)` between binary vectors
`α` and `β` as `∑ i ∈ flipSet α β, reducedCost g β i`. -/
theorem sum_mul_sub_eq_sum_flipSet (g : ι → ℝ) {α β : ι → ℝ}
    (hα : IsBinaryVec α) (hβ : IsBinaryVec β) :
    ∑ i : ι, g i * (α i - β i) = ∑ i ∈ flipSet α β, reducedCost g β i := by
  conv_lhs => rw [← flipVec_flipSet hα hβ]
  exact sum_mul_sub_flipVec g β (flipSet α β)

end FiniteHypercube

/-! ### 2. Deterministic Greedy Knapsack Solver and Optimality -/

section NegReducedCoords

variable {ι : Type*} [Fintype ι]

/-- Classical finite set of coordinates with strictly negative reduced cost
`reducedCost g β i < 0`. -/
noncomputable def negReducedCoords (g β : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ reducedCost g β i < 0) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `negReducedCoords`. -/
theorem negReducedCoords_def (g β : ι → ℝ) :
    negReducedCoords g β =
      @Finset.filter ι (fun i ↦ reducedCost g β i < 0) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_negReducedCoords {g β : ι → ℝ} {i : ι} :
    i ∈ negReducedCoords g β ↔ reducedCost g β i < 0 := by
  rw [negReducedCoords_def, Finset.mem_filter]
  simp

end NegReducedCoords

section GreedyKey

variable {ι : Type*}

/-- Lexicographic sorting key `(reducedCost g β i, i)` in `ℝ ×ₗ ι` used for deterministic
greedy selection with least-index tie-breaking. -/
def greedyKey (g β : ι → ℝ) : ι ↪ ℝ ×ₗ ι :=
  ⟨fun i ↦ toLex (reducedCost g β i, i),
    fun _ _ h ↦ congrArg (fun p : ℝ ×ₗ ι ↦ (ofLex p).2) h⟩

@[simp, grind =]
lemma greedyKey_apply (g β : ι → ℝ) (i : ι) :
    greedyKey g β i = toLex (reducedCost g β i, i) := rfl

end GreedyKey

section GreedyKnapsack

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Deterministic greedy selection of at most `Nat.floor Δ` coordinates from `negReducedCoords g β`,
sorted ascending lexicographically by `(reducedCost g β i, i)`. -/
noncomputable def greedySelectSet (g β : ι → ℝ) (Δ : ℝ) : Finset ι :=
  ((((negReducedCoords g β).map (greedyKey g β)).sort.take (Nat.floor Δ)).map
    (fun p ↦ (ofLex p).2)).toFinset

/-- Definitional unfolding of `greedySelectSet`. -/
theorem greedySelectSet_def (g β : ι → ℝ) (Δ : ℝ) :
    greedySelectSet g β Δ =
      ((((negReducedCoords g β).map (greedyKey g β)).sort.take (Nat.floor Δ)).map
        (fun p ↦ (ofLex p).2)).toFinset := rfl

/-- Deterministic greedy steepest-descent binary trust-region step around `β` with budget `Δ`. -/
noncomputable def greedyBinaryStep (g β : ι → ℝ) (Δ : ℝ) : ι → ℝ :=
  flipVec β (greedySelectSet g β Δ)

/-- Definitional unfolding of `greedyBinaryStep`. -/
theorem greedyBinaryStep_def (g β : ι → ℝ) (Δ : ℝ) :
    greedyBinaryStep g β Δ = flipVec β (greedySelectSet g β Δ) := rfl

private lemma greedySorted_nodup_idx (g β : ι → ℝ) (n : ℕ) :
    (((((negReducedCoords g β).map (greedyKey g β)).sort).take n).map
      (fun p ↦ (ofLex p).2)).Nodup := by
  set L := ((negReducedCoords g β).map (greedyKey g β)).sort
  have hL_nodup : (L.take n).Nodup := (Finset.sort_nodup _ _).take
  refine hL_nodup.map_on fun p hp q hq hpq ↦ ?_
  have hpL : p ∈ L := List.mem_of_mem_take hp
  have hqL : q ∈ L := List.mem_of_mem_take hq
  rw [Finset.mem_sort, Finset.mem_map] at hpL hqL
  rcases hpL with ⟨ip, _, rfl⟩
  rcases hqL with ⟨iq, _, rfl⟩
  dsimp only [greedyKey_apply, ofLex_toLex] at hpq
  subst hpq
  rfl

/-- Every coordinate in `greedySelectSet g β Δ` belongs to `negReducedCoords g β`. -/
theorem greedySelectSet_subset_negReducedCoords (g β : ι → ℝ) (Δ : ℝ) :
    greedySelectSet g β Δ ⊆ negReducedCoords g β := by
  intro i hi
  rw [greedySelectSet_def, List.mem_toFinset, List.mem_map] at hi
  rcases hi with ⟨p, hp, rfl⟩
  have hpL : p ∈ ((negReducedCoords g β).map (greedyKey g β)).sort := List.mem_of_mem_take hp
  rw [Finset.mem_sort, Finset.mem_map] at hpL
  rcases hpL with ⟨j, hj, rfl⟩
  simpa [greedyKey_apply] using hj

/-- Every coordinate selected by `greedySelectSet g β Δ` has strictly negative reduced cost. -/
theorem reducedCost_neg_of_mem_greedySelectSet {g β : ι → ℝ} {Δ : ℝ} {i : ι}
    (hi : i ∈ greedySelectSet g β Δ) : reducedCost g β i < 0 :=
  mem_negReducedCoords.mp (greedySelectSet_subset_negReducedCoords g β Δ hi)

/-- Exact cardinality of `greedySelectSet g β Δ`. -/
theorem greedySelectSet_card_eq (g β : ι → ℝ) (Δ : ℝ) :
    (greedySelectSet g β Δ).card = min (Nat.floor Δ) (negReducedCoords g β).card := by
  rw [greedySelectSet_def, List.toFinset_card_of_nodup (greedySorted_nodup_idx g β _),
    List.length_map, List.length_take, Finset.length_sort, Finset.card_map]

/-- Cardinality upper bound `(greedySelectSet g β Δ).card ≤ Nat.floor Δ`. -/
theorem greedySelectSet_card_le (g β : ι → ℝ) (Δ : ℝ) :
    (greedySelectSet g β Δ).card ≤ Nat.floor Δ := by
  rw [greedySelectSet_card_eq]
  exact min_le_left _ _

/-- When `Δ < 1`, `greedySelectSet g β Δ` is empty. -/
theorem greedySelectSet_eq_empty_of_lt_one (g β : ι → ℝ) {Δ : ℝ} (hΔ : Δ < 1) :
    greedySelectSet g β Δ = ∅ := by
  have hfl : Nat.floor Δ = 0 := Nat.floor_eq_zero.mpr hΔ
  rw [← Finset.card_eq_zero]
  exact Nat.eq_zero_of_le_zero ((greedySelectSet_card_le g β Δ).trans (le_of_eq hfl))

/-- When `Δ < 1`, `greedyBinaryStep g β Δ` leaves `β` unchanged. -/
theorem greedyBinaryStep_eq_self_of_lt_one (g β : ι → ℝ) {Δ : ℝ} (hΔ : Δ < 1) :
    greedyBinaryStep g β Δ = β := by
  rw [greedyBinaryStep_def, greedySelectSet_eq_empty_of_lt_one g β hΔ, flipVec_empty]

/-- For binary `β`, `greedyBinaryStep g β Δ` is binary. -/
theorem isBinaryVec_greedyBinaryStep {g β : ι → ℝ} (hβ : IsBinaryVec β) (Δ : ℝ) :
    IsBinaryVec (greedyBinaryStep g β Δ) :=
  flipVec_isBinaryVec hβ (greedySelectSet g β Δ)

/-- For binary `β` and `0 ≤ Δ`, `greedyBinaryStep g β Δ` lies within $\ell^1$ radius `Δ` of `β`. -/
theorem l1Dist_greedyBinaryStep_le {g β : ι → ℝ} (hβ : IsBinaryVec β) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    StarCone.l1Dist (greedyBinaryStep g β Δ) β ≤ Δ := by
  rw [greedyBinaryStep_def, l1Dist_flipVec hβ]
  exact (Nat.cast_le.mpr (greedySelectSet_card_le g β Δ)).trans (Nat.floor_le hΔ)

/-- Lexicographic exchange inequality for `greedySelectSet`: every selected coordinate `i`
satisfies `greedyKey g β i < greedyKey g β j` for any unselected negative reduced-cost
coordinate `j ∈ negReducedCoords g β \ greedySelectSet g β Δ`. -/
theorem greedySelectSet_lex_lt {g β : ι → ℝ} {Δ : ℝ} {i j : ι}
    (hi : i ∈ greedySelectSet g β Δ) (hj : j ∈ negReducedCoords g β \ greedySelectSet g β Δ) :
    greedyKey g β i < greedyKey g β j := by
  set L := ((negReducedCoords g β).map (greedyKey g β)).sort
  set k := Nat.floor Δ
  have hi_take : greedyKey g β i ∈ L.take k := by
    rw [greedySelectSet_def, List.mem_toFinset, List.mem_map] at hi
    rcases hi with ⟨p, hp, rfl⟩
    have hpL : p ∈ L := List.mem_of_mem_take hp
    rw [Finset.mem_sort, Finset.mem_map] at hpL
    rcases hpL with ⟨i₀, _, rfl⟩
    simpa [greedyKey_apply] using hp
  have hj_mem : j ∈ negReducedCoords g β := (Finset.mem_sdiff.mp hj).1
  have hj_not : j ∉ greedySelectSet g β Δ := (Finset.mem_sdiff.mp hj).2
  have hjL : greedyKey g β j ∈ L := by
    rw [Finset.mem_sort, Finset.mem_map]
    exact ⟨j, hj_mem, rfl⟩
  have hj_not_take : greedyKey g β j ∉ L.take k := by
    intro hmem
    apply hj_not
    rw [greedySelectSet_def, List.mem_toFinset, List.mem_map]
    exact ⟨greedyKey g β j, hmem, rfl⟩
  have hj_drop : greedyKey g β j ∈ L.drop k := by
    have hsplit : greedyKey g β j ∈ L.take k ++ L.drop k := by
      rwa [List.take_append_drop k L]
    exact (List.mem_append.mp hsplit).resolve_left hj_not_take
  have hpair : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnodup : L.Nodup := Finset.sort_nodup _ _
  rw [← List.take_append_drop k L] at hpair hnodup
  have hle : greedyKey g β i ≤ greedyKey g β j :=
    (List.pairwise_append.mp hpair).2.2 _ hi_take _ hj_drop
  have hne : greedyKey g β i ≠ greedyKey g β j :=
    (List.nodup_append.mp hnodup).2.2 _ hi_take _ hj_drop
  exact lt_of_le_of_ne hle hne

/-- Exchange inequality for `greedySelectSet`: any selected coordinate has reduced cost at most
that of any unselected negative reduced-cost coordinate. -/
theorem greedySelectSet_le_of_mem_sdiff {g β : ι → ℝ} {Δ : ℝ} {i j : ι}
    (hi : i ∈ greedySelectSet g β Δ) (hj : j ∈ negReducedCoords g β \ greedySelectSet g β Δ) :
    reducedCost g β i ≤ reducedCost g β j :=
  Prod.Lex.monotone_fst _ _ (greedySelectSet_lex_lt hi hj).le

omit [Fintype ι] in
private lemma sum_inter_add_sdiff_eq {A B : Finset ι} (f : ι → ℝ) :
    ∑ i ∈ A ∩ B, f i + ∑ i ∈ A \ B, f i = ∑ i ∈ A, f i := by
  classical
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
  have hunion : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [← Finset.sum_union hdisj, hunion]

/-- Deterministic combinatorial optimality of `greedySelectSet g β Δ`: among all subsets `S`
with `S.card ≤ Nat.floor Δ`, `greedySelectSet g β Δ` minimizes the sum of `reducedCost g β`. -/
theorem sum_reducedCost_greedySelectSet_le (g β : ι → ℝ) (Δ : ℝ)
    {S : Finset ι} (hS : S.card ≤ Nat.floor Δ) :
    ∑ i ∈ greedySelectSet g β Δ, reducedCost g β i ≤ ∑ i ∈ S, reducedCost g β i := by
  classical
  set G := greedySelectSet g β Δ
  set N := negReducedCoords g β
  set S' := S ∩ N
  have hS'_le_S : ∑ i ∈ S', reducedCost g β i ≤ ∑ i ∈ S, reducedCost g β i := by
    rw [← sum_inter_add_sdiff_eq (A := S) (B := N) (reducedCost g β)]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ ?_)
    have hiN : i ∉ N := (Finset.mem_sdiff.mp hi).2
    by_contra hlt
    push Not at hlt
    exact hiN (mem_negReducedCoords.mpr hlt)
  refine le_trans ?_ hS'_le_S
  rw [← sum_inter_add_sdiff_eq (A := G) (B := S') (reducedCost g β),
    ← sum_inter_add_sdiff_eq (A := S') (B := G) (reducedCost g β),
    Finset.inter_comm S' G, add_le_add_iff_left]
  by_cases hne : (S' \ G).Nonempty
  · obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := (S' \ G).exists_mem_eq_inf' hne (reducedCost g β)
    have hj₀_sdiff : j₀ ∈ N \ G := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hj₀_mem).1).2, (Finset.mem_sdiff.mp hj₀_mem).2⟩
    have hj₀_neg : reducedCost g β j₀ ≤ 0 :=
      (mem_negReducedCoords.mp (Finset.mem_sdiff.mp hj₀_sdiff).1).le
    have hcard_lt : G.card < N.card := by
      by_contra hge
      push Not at hge
      have hG_eq : G = N := Finset.eq_of_subset_of_card_le
        (greedySelectSet_subset_negReducedCoords g β Δ) hge
      have hj₀_in : j₀ ∈ G := hG_eq ▸ (Finset.mem_sdiff.mp hj₀_sdiff).1
      exact (Finset.mem_sdiff.mp hj₀_sdiff).2 hj₀_in
    have hG_card : G.card = Nat.floor Δ := by
      rw [greedySelectSet_card_eq] at hcard_lt ⊢
      change min (Nat.floor Δ) N.card < N.card at hcard_lt
      change min (Nat.floor Δ) N.card = Nat.floor Δ
      omega
    have hS'_card : S'.card ≤ G.card :=
      (Finset.card_le_card Finset.inter_subset_left).trans (hS.trans (le_of_eq hG_card.symm))
    have hcard_sdiff : (S' \ G).card ≤ (G \ S').card := by
      have h1 := Finset.card_sdiff_add_card_inter G S'
      have h2 := Finset.card_sdiff_add_card_inter S' G
      rw [Finset.inter_comm S' G] at h2
      omega
    have hsum1 : ∑ i ∈ G \ S', reducedCost g β i ≤
        ((G \ S').card : ℝ) * reducedCost g β j₀ := by
      have hle : ∑ i ∈ G \ S', reducedCost g β i ≤ ∑ _i ∈ G \ S', reducedCost g β j₀ :=
        Finset.sum_le_sum fun i hi ↦
          greedySelectSet_le_of_mem_sdiff (Finset.mem_sdiff.mp hi).1 hj₀_sdiff
      simpa using hle
    have hsum2 : ((G \ S').card : ℝ) * reducedCost g β j₀ ≤
        ((S' \ G).card : ℝ) * reducedCost g β j₀ :=
      mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hcard_sdiff) hj₀_neg
    have hsum3 : ((S' \ G).card : ℝ) * reducedCost g β j₀ ≤
        ∑ j ∈ S' \ G, reducedCost g β j := by
      have hle : ∑ _j ∈ S' \ G, reducedCost g β j₀ ≤ ∑ j ∈ S' \ G, reducedCost g β j :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [← hj₀_min]
          exact Finset.inf'_le (reducedCost g β) hj
      simpa using hle
    exact hsum1.trans (hsum2.trans hsum3)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]
    exact Finset.sum_nonpos fun i hi ↦
      (reducedCost_neg_of_mem_greedySelectSet (Finset.mem_sdiff.mp hi).1).le

/-- **Global Optimality of the Greedy Binary Step**: for any binary vector `β` and `Δ : ℝ`,
`greedyBinaryStep g β Δ` minimizes the linearized trust-region model `α ↦ ∑ i, g i * (α i - β i)`
over `{α | IsBinaryVec α ∧ StarCone.l1Dist α β ≤ Δ}`. -/
theorem isMinOn_greedyBinaryStep {g β : ι → ℝ} (hβ : IsBinaryVec β) (Δ : ℝ) :
    IsMinOn (fun α ↦ ∑ i, g i * (α i - β i))
      {α | IsBinaryVec α ∧ StarCone.l1Dist α β ≤ Δ} (greedyBinaryStep g β Δ) := by
  intro α ⟨hα, hdist⟩
  change ∑ i, g i * (greedyBinaryStep g β Δ i - β i) ≤ ∑ i, g i * (α i - β i)
  rw [greedyBinaryStep_def, sum_mul_sub_flipVec, sum_mul_sub_eq_sum_flipSet g hα hβ]
  refine sum_reducedCost_greedySelectSet_le g β Δ (Nat.le_floor ?_)
  rwa [← l1Dist_eq_card_flipSet hα hβ]

/-- Stationarity equivalence (coordinatewise reduced-cost form): when `β` is binary and `1 ≤ Δ`,
`greedyBinaryStep g β Δ = β` if and only if every coordinate has nonnegative reduced cost. -/
theorem greedyBinaryStep_eq_self_iff_nonneg {g β : ι → ℝ} (hβ : IsBinaryVec β)
    {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    greedyBinaryStep g β Δ = β ↔ ∀ i, 0 ≤ reducedCost g β i := by
  constructor
  · intro heq i
    have hflip : flipSet (greedyBinaryStep g β Δ) β = ∅ := by rw [heq, flipSet_self]
    rw [greedyBinaryStep_def, flipSet_flipVec hβ] at hflip
    have hcard : (greedySelectSet g β Δ).card = 0 := by rw [hflip, Finset.card_empty]
    rw [greedySelectSet_card_eq] at hcard
    have hfloor : 1 ≤ Nat.floor Δ := Nat.le_floor (by simpa using hΔ)
    have hN0 : (negReducedCoords g β).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hN0
    have hiN := hN0 i
    rw [mem_negReducedCoords, not_lt] at hiN
    exact hiN
  · intro hnonneg
    have hN : negReducedCoords g β = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i
      rw [mem_negReducedCoords, not_lt]
      exact hnonneg i
    have hG : greedySelectSet g β Δ = ∅ :=
      Finset.subset_empty.mp (hN ▸ greedySelectSet_subset_negReducedCoords g β Δ)
    rw [greedyBinaryStep_def, hG, flipVec_empty]

/-- Stationarity equivalence (Hamming-1 neighborhood form): when `β` is binary and `1 ≤ Δ`,
`greedyBinaryStep g β Δ = β` if and only if every binary Hamming-1 neighbor has nonnegative
linearized model change. -/
theorem greedyBinaryStep_eq_self_iff_hammingOne_stationary {g β : ι → ℝ} (hβ : IsBinaryVec β)
    {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    greedyBinaryStep g β Δ = β ↔
      ∀ α, IsBinaryVec α → StarCone.l1Dist α β ≤ 1 → 0 ≤ ∑ i, g i * (α i - β i) := by
  rw [greedyBinaryStep_eq_self_iff_nonneg hβ hΔ]
  constructor
  · intro hnonneg α hα _
    rw [sum_mul_sub_eq_sum_flipSet g hα hβ]
    exact Finset.sum_nonneg fun i _ ↦ hnonneg i
  · intro hstat i
    have hbin : IsBinaryVec (flipVec β {i}) := flipVec_isBinaryVec hβ {i}
    have hdist : StarCone.l1Dist (flipVec β {i}) β ≤ 1 := by
      rw [l1Dist_flipVec hβ {i}, Finset.card_singleton]
      norm_num
    have hsum := hstat (flipVec β {i}) hbin hdist
    rwa [sum_mul_sub_flipVec, Finset.sum_singleton] at hsum

/-- Strict predicted decrease: whenever `greedyBinaryStep g β Δ ≠ β`, the linear model change
`∑ i, g i * (greedyBinaryStep g β Δ i - β i)` is strictly negative. -/
theorem sum_mul_sub_greedyBinaryStep_lt_zero {g β : ι → ℝ} {Δ : ℝ}
    (h : greedyBinaryStep g β Δ ≠ β) :
    ∑ i, g i * (greedyBinaryStep g β Δ i - β i) < 0 := by
  rw [greedyBinaryStep_def, sum_mul_sub_flipVec]
  have hne : (greedySelectSet g β Δ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply h
    rw [greedyBinaryStep_def, hemp, flipVec_empty]
  have hpos : 0 < ∑ i ∈ greedySelectSet g β Δ, (-reducedCost g β i) :=
    Finset.sum_pos (fun i hi ↦ neg_pos.mpr (reducedCost_neg_of_mem_greedySelectSet hi)) hne
  rw [Finset.sum_neg_distrib] at hpos
  linarith

end GreedyKnapsack

/-! ### 3. Safeguarded Binary Trust-Region Algorithm and Finite Termination -/

/-- State record `(alpha, delta)` of the safeguarded binary steepest-descent trust-region method. -/
@[ext]
structure BinaryTRState (ι : Type*) where
  /-- Current binary iterate vector `α : ι → ℝ`. -/
  alpha : ι → ℝ
  /-- Current trust-region radius `Δ : ℝ` (`Δ < 1` denotes halted). -/
  delta : ℝ

namespace BinaryTRState

/-- Projection lemma for `BinaryTRState.mk`. -/
theorem mk_alpha {ι : Type*} (alpha : ι → ℝ) (delta : ℝ) :
    (BinaryTRState.mk alpha delta).alpha = alpha := rfl

/-- Projection lemma for `BinaryTRState.mk`. -/
theorem mk_delta {ι : Type*} (alpha : ι → ℝ) (delta : ℝ) :
    (BinaryTRState.mk alpha delta).delta = delta := rfl

end BinaryTRState

section BinaryTRAlgorithm

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- One safeguarded transition of the binary steepest-descent trust-region algorithm.
States with `st.delta < 1` remain fixed. Otherwise `αHat := greedyBinaryStep (g st.alpha) st.alpha
st.delta`; if `g st.alpha = 0` or `αHat = st.alpha`, it exits to `⟨st.alpha, 0⟩` prior to
division; otherwise it evaluates `ρ = (f st.alpha - f αHat) / pred` and expands/accepts/shrinks
the trust-region radius accordingly. -/
noncomputable def binaryTRStep (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    (st : BinaryTRState ι) : BinaryTRState ι :=
  if st.delta < 1 then st
  else
    let αHat := greedyBinaryStep (g st.alpha) st.alpha st.delta
    let pred := -(∑ i, g st.alpha i * (αHat i - st.alpha i))
    if (∀ i, g st.alpha i = 0) ∨ αHat = st.alpha then ⟨st.alpha, 0⟩
    else
      let ρ := (f st.alpha - f αHat) / pred
      if rhoHat < ρ then
        ⟨αHat, if StarCone.l1Dist αHat st.alpha = st.delta then 2 * st.delta else st.delta⟩
      else if 0 < ρ then ⟨αHat, st.delta⟩
      else ⟨st.alpha, (Nat.floor (st.delta / 2) : ℝ)⟩

/-- Definitional unfolding of `binaryTRStep`. -/
theorem binaryTRStep_def (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    (st : BinaryTRState ι) :
    binaryTRStep f g rhoHat st =
      if st.delta < 1 then st
      else
        let αHat := greedyBinaryStep (g st.alpha) st.alpha st.delta
        let pred := -(∑ i, g st.alpha i * (αHat i - st.alpha i))
        if (∀ i, g st.alpha i = 0) ∨ αHat = st.alpha then ⟨st.alpha, 0⟩
        else
          let ρ := (f st.alpha - f αHat) / pred
          if rhoHat < ρ then
            ⟨αHat, if StarCone.l1Dist αHat st.alpha = st.delta then 2 * st.delta else st.delta⟩
          else if 0 < ρ then ⟨αHat, st.delta⟩
          else ⟨st.alpha, (Nat.floor (st.delta / 2) : ℝ)⟩ := rfl

@[simp, grind =]
lemma binaryTRStep_of_delta_lt_one (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st : BinaryTRState ι} (hδ : st.delta < 1) :
    binaryTRStep f g rhoHat st = st := by
  rw [binaryTRStep_def, ite_eq_left hδ]

/-- Explicit transition formula for an early-exit step when `1 ≤ st.delta`. -/
theorem binaryTRStep_of_early_exit (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st : BinaryTRState ι} (hδ : 1 ≤ st.delta)
    (hexit : (∀ i, g st.alpha i = 0) ∨ greedyBinaryStep (g st.alpha) st.alpha st.delta = st.alpha) :
    binaryTRStep f g rhoHat st = ⟨st.alpha, 0⟩ := by
  rw [binaryTRStep_def, ite_eq_right (not_lt_of_ge hδ)]
  dsimp only
  rw [ite_eq_left hexit]

/-- Explicit transition formula when `1 ≤ st.delta`, early exit does not trigger, and
`rhoHat < ρ` (sufficient decrease). -/
theorem binaryTRStep_of_sufficient_decrease (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (rhoHat : ℝ) {st : BinaryTRState ι} (hδ : 1 ≤ st.delta)
    (hno : ¬ ((∀ i, g st.alpha i = 0) ∨
      greedyBinaryStep (g st.alpha) st.alpha st.delta = st.alpha))
    (hrho : rhoHat < (f st.alpha - f (greedyBinaryStep (g st.alpha) st.alpha st.delta)) /
      (-(∑ i, g st.alpha i *
        (greedyBinaryStep (g st.alpha) st.alpha st.delta i - st.alpha i)))) :
    binaryTRStep f g rhoHat st =
      let αHat := greedyBinaryStep (g st.alpha) st.alpha st.delta
      ⟨αHat, if StarCone.l1Dist αHat st.alpha = st.delta then 2 * st.delta else st.delta⟩ := by
  rw [binaryTRStep_def, ite_eq_right (not_lt_of_ge hδ)]
  dsimp only
  rw [ite_eq_right hno, ite_eq_left hrho]

/-- Explicit transition formula when `1 ≤ st.delta`, early exit does not trigger, and
`0 < ρ ≤ rhoHat` (accepted step without radius expansion). -/
theorem binaryTRStep_of_accept (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st : BinaryTRState ι} (hδ : 1 ≤ st.delta)
    (hno : ¬ ((∀ i, g st.alpha i = 0) ∨
      greedyBinaryStep (g st.alpha) st.alpha st.delta = st.alpha))
    (hrho : (f st.alpha - f (greedyBinaryStep (g st.alpha) st.alpha st.delta)) /
      (-(∑ i, g st.alpha i *
        (greedyBinaryStep (g st.alpha) st.alpha st.delta i - st.alpha i))) ≤ rhoHat)
    (hpos : 0 < (f st.alpha - f (greedyBinaryStep (g st.alpha) st.alpha st.delta)) /
      (-(∑ i, g st.alpha i *
        (greedyBinaryStep (g st.alpha) st.alpha st.delta i - st.alpha i)))) :
    binaryTRStep f g rhoHat st =
      ⟨greedyBinaryStep (g st.alpha) st.alpha st.delta, st.delta⟩ := by
  rw [binaryTRStep_def, ite_eq_right (not_lt_of_ge hδ)]
  dsimp only
  rw [ite_eq_right hno, ite_eq_right (not_lt_of_ge hrho), ite_eq_left hpos]

/-- Explicit transition formula when `1 ≤ st.delta`, early exit does not trigger, and
`ρ ≤ 0` (rejected step with radius halving `Nat.floor (st.delta / 2)`). -/
theorem binaryTRStep_of_reject (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st : BinaryTRState ι} (hδ : 1 ≤ st.delta)
    (hno : ¬ ((∀ i, g st.alpha i = 0) ∨
      greedyBinaryStep (g st.alpha) st.alpha st.delta = st.alpha))
    (hrho : (f st.alpha - f (greedyBinaryStep (g st.alpha) st.alpha st.delta)) /
      (-(∑ i, g st.alpha i *
        (greedyBinaryStep (g st.alpha) st.alpha st.delta i - st.alpha i))) ≤ rhoHat)
    (hnonpos : (f st.alpha - f (greedyBinaryStep (g st.alpha) st.alpha st.delta)) /
      (-(∑ i, g st.alpha i *
        (greedyBinaryStep (g st.alpha) st.alpha st.delta i - st.alpha i))) ≤ 0) :
    binaryTRStep f g rhoHat st = ⟨st.alpha, (Nat.floor (st.delta / 2) : ℝ)⟩ := by
  rw [binaryTRStep_def, ite_eq_right (not_lt_of_ge hδ)]
  dsimp only
  rw [ite_eq_right hno, ite_eq_right (not_lt_of_ge hrho), ite_eq_right (not_lt_of_ge hnonpos)]

/-- Exhaustive 5-way branch decomposition for `binaryTRStep`. -/
theorem binaryTRStep_cases (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    (st : BinaryTRState ι) :
    st.delta < 1 ∨
      (1 ≤ st.delta ∧ ((∀ i, g st.alpha i = 0) ∨
        greedyBinaryStep (g st.alpha) st.alpha st.delta = st.alpha)) ∨
      let αHat := greedyBinaryStep (g st.alpha) st.alpha st.delta
      let ρ := (f st.alpha - f αHat) / (-(∑ i, g st.alpha i * (αHat i - st.alpha i)))
      1 ≤ st.delta ∧ ¬ ((∀ i, g st.alpha i = 0) ∨ αHat = st.alpha) ∧
        (rhoHat < ρ ∨ (ρ ≤ rhoHat ∧ 0 < ρ) ∨ (ρ ≤ rhoHat ∧ ρ ≤ 0)) := by
  by_cases hδ : st.delta < 1
  · exact Or.inl hδ
  · have hδ1 : 1 ≤ st.delta := le_of_not_gt hδ
    by_cases hexit : (∀ i, g st.alpha i = 0) ∨
        greedyBinaryStep (g st.alpha) st.alpha st.delta = st.alpha
    · exact Or.inr (Or.inl ⟨hδ1, hexit⟩)
    · refine Or.inr (Or.inr ⟨hδ1, hexit, ?_⟩)
      set ρ := (f st.alpha - f (greedyBinaryStep (g st.alpha) st.alpha st.delta)) /
        (-(∑ i, g st.alpha i * (greedyBinaryStep (g st.alpha) st.alpha st.delta i - st.alpha i)))
      by_cases hrho : rhoHat < ρ
      · exact Or.inl hrho
      · by_cases hpos : 0 < ρ
        · exact Or.inr (Or.inl ⟨le_of_not_gt hrho, hpos⟩)
        · exact Or.inr (Or.inr ⟨le_of_not_gt hrho, le_of_not_gt hpos⟩)

/-- Iterated binary trust-region state sequence starting from `st₀`. -/
noncomputable def binaryTRIter (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    (st₀ : BinaryTRState ι) (k : ℕ) : BinaryTRState ι :=
  (binaryTRStep f g rhoHat)^[k] st₀

/-- Definitional unfolding of `binaryTRIter`. -/
theorem binaryTRIter_def (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    (st₀ : BinaryTRState ι) (k : ℕ) :
    binaryTRIter f g rhoHat st₀ k = (binaryTRStep f g rhoHat)^[k] st₀ := rfl

@[simp, grind =]
lemma binaryTRIter_zero (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    (st₀ : BinaryTRState ι) :
    binaryTRIter f g rhoHat st₀ 0 = st₀ := rfl

@[simp, grind =]
lemma binaryTRIter_succ (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    (st₀ : BinaryTRState ι) (k : ℕ) :
    binaryTRIter f g rhoHat st₀ (k + 1) =
      binaryTRStep f g rhoHat (binaryTRIter f g rhoHat st₀ k) :=
  Function.iterate_succ_apply' (binaryTRStep f g rhoHat) k st₀

/-- Once `binaryTRIter` reaches `delta < 1`, all subsequent iterates remain identical. -/
theorem binaryTRIter_eq_of_halted {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} {rhoHat : ℝ}
    {st₀ : BinaryTRState ι} {k m : ℕ}
    (hδ : (binaryTRIter f g rhoHat st₀ k).delta < 1) (hkm : k ≤ m) :
    binaryTRIter f g rhoHat st₀ m = binaryTRIter f g rhoHat st₀ k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [binaryTRIter_succ, ih, binaryTRStep_of_delta_lt_one _ _ _ hδ]

/-- One-step preservation of binarity under `binaryTRStep`. -/
theorem isBinaryVec_binaryTRStep (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st : BinaryTRState ι} (hα : IsBinaryVec st.alpha) :
    IsBinaryVec (binaryTRStep f g rhoHat st).alpha := by
  rcases binaryTRStep_cases f g rhoHat st with
    hδ | ⟨hδ, hexit⟩ | ⟨hδ, hno, hrho | ⟨hrho, hpos⟩ | ⟨hrho, hnonpos⟩⟩
  · rw [binaryTRStep_of_delta_lt_one _ _ _ hδ]; exact hα
  · rw [binaryTRStep_of_early_exit _ _ _ hδ hexit]; exact hα
  · rw [binaryTRStep_of_sufficient_decrease _ _ _ hδ hno hrho]
    exact isBinaryVec_greedyBinaryStep (g := g st.alpha) hα st.delta
  · rw [binaryTRStep_of_accept _ _ _ hδ hno hrho hpos]
    exact isBinaryVec_greedyBinaryStep (g := g st.alpha) hα st.delta
  · rw [binaryTRStep_of_reject _ _ _ hδ hno hrho hnonpos]; exact hα

/-- Binarity invariant along `binaryTRIter`. -/
theorem isBinaryVec_binaryTRIter (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st₀ : BinaryTRState ι} (hα : IsBinaryVec st₀.alpha) (k : ℕ) :
    IsBinaryVec (binaryTRIter f g rhoHat st₀ k).alpha := by
  induction k with
  | zero => exact hα
  | succ k ih => rw [binaryTRIter_succ]; exact isBinaryVec_binaryTRStep f g rhoHat ih

/-- One-step preservation of radius nonnegativity under `binaryTRStep`. -/
theorem delta_nonneg_binaryTRStep (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st : BinaryTRState ι} (hδ : 0 ≤ st.delta) :
    0 ≤ (binaryTRStep f g rhoHat st).delta := by
  rcases binaryTRStep_cases f g rhoHat st with
    hlt | ⟨h1, hexit⟩ | ⟨h1, hno, hrho | ⟨hrho, hpos⟩ | ⟨hrho, hnonpos⟩⟩
  · rw [binaryTRStep_of_delta_lt_one _ _ _ hlt]; exact hδ
  · rw [binaryTRStep_of_early_exit _ _ _ h1 hexit]
  · rw [binaryTRStep_of_sufficient_decrease _ _ _ h1 hno hrho]
    dsimp only; split_ifs <;> linarith
  · rw [binaryTRStep_of_accept _ _ _ h1 hno hrho hpos]; exact hδ
  · rw [binaryTRStep_of_reject _ _ _ h1 hno hrho hnonpos]; exact Nat.cast_nonneg _

/-- Radius nonnegativity invariant along `binaryTRIter`. -/
theorem delta_nonneg_binaryTRIter (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st₀ : BinaryTRState ι} (hδ : 0 ≤ st₀.delta) (k : ℕ) :
    0 ≤ (binaryTRIter f g rhoHat st₀ k).delta := by
  induction k with
  | zero => exact hδ
  | succ k ih => rw [binaryTRIter_succ]; exact delta_nonneg_binaryTRStep f g rhoHat ih

/-- One-step radius upper bound for `binaryTRStep` from a binary state with nonnegative radius. -/
theorem delta_le_max_binaryTRStep (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st : BinaryTRState ι} (hα : IsBinaryVec st.alpha) (hδ : 0 ≤ st.delta) :
    (binaryTRStep f g rhoHat st).delta ≤ max st.delta (2 * (Fintype.card ι : ℝ)) := by
  rcases binaryTRStep_cases f g rhoHat st with
    hlt | ⟨h1, hexit⟩ | ⟨h1, hno, hrho | ⟨hrho, hpos⟩ | ⟨hrho, hnonpos⟩⟩
  · rw [binaryTRStep_of_delta_lt_one _ _ _ hlt]; exact le_max_left _ _
  · rw [binaryTRStep_of_early_exit _ _ _ h1 hexit]
    exact le_trans (by positivity) (le_max_right _ _)
  · rw [binaryTRStep_of_sufficient_decrease _ _ _ h1 hno hrho]
    dsimp only
    by_cases hdist : StarCone.l1Dist (greedyBinaryStep (g st.alpha) st.alpha st.delta)
        st.alpha = st.delta
    · rw [ite_eq_left hdist]
      have hbinHat := isBinaryVec_greedyBinaryStep (g := g st.alpha) hα st.delta
      have hcard : StarCone.l1Dist (greedyBinaryStep (g st.alpha) st.alpha st.delta)
          st.alpha ≤ (Fintype.card ι : ℝ) := by
        rw [l1Dist_eq_card_flipSet hbinHat hα]
        exact Nat.cast_le.mpr (Finset.card_le_univ _)
      exact (show 2 * st.delta ≤ 2 * (Fintype.card ι : ℝ) by linarith [hdist, hcard]).trans
        (le_max_right _ _)
    · rw [ite_eq_right hdist]; exact le_max_left _ _
  · rw [binaryTRStep_of_accept _ _ _ h1 hno hrho hpos]; exact le_max_left _ _
  · rw [binaryTRStep_of_reject _ _ _ h1 hno hrho hnonpos]
    exact ((Nat.floor_le (div_nonneg hδ (by norm_num))).trans (by linarith)).trans (le_max_left _ _)

/-- Uniform radius upper bound along `binaryTRIter`:
`(binaryTRIter f g rhoHat st₀ k).delta ≤ max st₀.delta (2 * (Fintype.card ι : ℝ))`. -/
theorem delta_le_max_binaryTRIter (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st₀ : BinaryTRState ι} (hα : IsBinaryVec st₀.alpha) (hδ : 0 ≤ st₀.delta) (k : ℕ) :
    (binaryTRIter f g rhoHat st₀ k).delta ≤ max st₀.delta (2 * (Fintype.card ι : ℝ)) := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [binaryTRIter_succ]
    have hstep := delta_le_max_binaryTRStep f g rhoHat
      (isBinaryVec_binaryTRIter f g rhoHat hα k) (delta_nonneg_binaryTRIter f g rhoHat hδ k)
    exact hstep.trans (max_le ih (le_max_right _ _))

private lemma obj_lt_of_pos_ratio {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ}
    {st : BinaryTRState ι}
    (hne : greedyBinaryStep (g st.alpha) st.alpha st.delta ≠ st.alpha)
    (hρ : 0 < (f st.alpha - f (greedyBinaryStep (g st.alpha) st.alpha st.delta)) /
      (-(∑ i, g st.alpha i *
        (greedyBinaryStep (g st.alpha) st.alpha st.delta i - st.alpha i)))) :
    f (greedyBinaryStep (g st.alpha) st.alpha st.delta) < f st.alpha := by
  have hpred : 0 < -(∑ i, g st.alpha i *
      (greedyBinaryStep (g st.alpha) st.alpha st.delta i - st.alpha i)) :=
    neg_pos.mpr (sum_mul_sub_greedyBinaryStep_lt_zero hne)
  have hdiff : 0 < f st.alpha - f (greedyBinaryStep (g st.alpha) st.alpha st.delta) :=
    (div_pos_iff_of_pos_right hpred).mp hρ
  linarith

/-- Single-step objective decrease for `binaryTRStep` when `0 ≤ rhoHat`. -/
theorem binaryTRStep_obj_le (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) {rhoHat : ℝ}
    (hrho : 0 ≤ rhoHat) (st : BinaryTRState ι) :
    f (binaryTRStep f g rhoHat st).alpha ≤ f st.alpha := by
  rcases binaryTRStep_cases f g rhoHat st with
    hlt | ⟨h1, hexit⟩ | ⟨h1, hno, hrho_lt | ⟨hrho_le, hpos⟩ | ⟨hrho_le, hnonpos⟩⟩
  · rw [binaryTRStep_of_delta_lt_one _ _ _ hlt]
  · rw [binaryTRStep_of_early_exit _ _ _ h1 hexit]
  · rw [binaryTRStep_of_sufficient_decrease _ _ _ h1 hno hrho_lt]
    exact (obj_lt_of_pos_ratio (fun h ↦ hno (Or.inr h)) (lt_of_le_of_lt hrho hrho_lt)).le
  · rw [binaryTRStep_of_accept _ _ _ h1 hno hrho_le hpos]
    exact (obj_lt_of_pos_ratio (fun h ↦ hno (Or.inr h)) hpos).le
  · rw [binaryTRStep_of_reject _ _ _ h1 hno hrho_le hnonpos]

/-- Objective values along `binaryTRIter` are antitone whenever `0 ≤ rhoHat`. -/
theorem binaryTRIter_antitone (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) {rhoHat : ℝ}
    (hrho : 0 ≤ rhoHat) (st₀ : BinaryTRState ι) :
    Antitone fun k ↦ f (binaryTRIter f g rhoHat st₀ k).alpha :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [binaryTRIter_succ]
    exact binaryTRStep_obj_le f g hrho (binaryTRIter f g rhoHat st₀ k)

private lemma floor_half_le_floor_div_two {x : ℝ} (hx : 0 ≤ x) :
    Nat.floor (x / 2) ≤ Nat.floor x / 2 := by
  have hm : ((2 * Nat.floor (x / 2) : ℕ) : ℝ) ≤ x := by
    have h1 : (Nat.floor (x / 2) : ℝ) ≤ x / 2 := Nat.floor_le (div_nonneg hx (by norm_num))
    push_cast
    linarith
  exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by rw [mul_comm]; exact Nat.le_floor hm)

private lemma log2_lt_log2_of_one_le_div_two {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b / 2) :
    Nat.log2 a < Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have ha0 : a ≠ 0 := Nat.ne_of_gt ha
  have h2a : 2 * a ≤ b := le_trans (Nat.mul_le_mul_left 2 hab) (Nat.mul_div_le b 2)
  have hstep : Nat.log 2 a + 1 = Nat.log 2 (a * 2) :=
    (Nat.log_mul_base (by norm_num) ha0).symm
  rw [Nat.lt_iff_add_one_le, hstep, mul_comm a 2]
  exact Nat.log_mono_right h2a

private lemma binaryTRStep_drop_or_shrink (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    {rhoHat : ℝ} (hrho : 0 ≤ rhoHat) {st : BinaryTRState ι}
    (hnext : 1 ≤ (binaryTRStep f g rhoHat st).delta) :
    f (binaryTRStep f g rhoHat st).alpha < f st.alpha ∨
      ((binaryTRStep f g rhoHat st).alpha = st.alpha ∧
        Nat.log2 (Nat.floor (binaryTRStep f g rhoHat st).delta) <
          Nat.log2 (Nat.floor st.delta)) := by
  rcases binaryTRStep_cases f g rhoHat st with
    hlt | ⟨h1, hexit⟩ | ⟨h1, hno, hrho_lt | ⟨hrho_le, hpos⟩ | ⟨hrho_le, hnonpos⟩⟩
  · rw [binaryTRStep_of_delta_lt_one _ _ _ hlt] at hnext; linarith
  · rw [binaryTRStep_of_early_exit _ _ _ h1 hexit] at hnext; dsimp only at hnext; linarith
  · rw [binaryTRStep_of_sufficient_decrease _ _ _ h1 hno hrho_lt]
    exact Or.inl (obj_lt_of_pos_ratio (fun h ↦ hno (Or.inr h)) (lt_of_le_of_lt hrho hrho_lt))
  · rw [binaryTRStep_of_accept _ _ _ h1 hno hrho_le hpos]
    exact Or.inl (obj_lt_of_pos_ratio (fun h ↦ hno (Or.inr h)) hpos)
  · rw [binaryTRStep_of_reject _ _ _ h1 hno hrho_le hnonpos] at hnext ⊢
    refine Or.inr ⟨rfl, ?_⟩
    dsimp only at hnext ⊢
    rw [Nat.floor_natCast]
    exact log2_lt_log2_of_one_le_div_two (Nat.le_floor (by simpa using hnext))
      (floor_half_le_floor_div_two (by linarith))

/-- **Finite Termination Bound**: when `IsBinaryVec st₀.alpha`, `0 ≤ st₀.delta`, and `0 ≤ rhoHat`,
every iterate at index
`k ≥ 2 ^ Fintype.card ι * (Nat.log2 (Nat.floor (max st₀.delta (2 * (Fintype.card ι : ℝ)))) + 2)`
has halted (`delta < 1`). -/
theorem binaryTRIter_halted_at_bound (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    {rhoHat : ℝ} (hrho : 0 ≤ rhoHat) {st₀ : BinaryTRState ι}
    (hα₀ : IsBinaryVec st₀.alpha) (hδ₀ : 0 ≤ st₀.delta) {k : ℕ}
    (hk : 2 ^ Fintype.card ι *
      (Nat.log2 (Nat.floor (max st₀.delta (2 * (Fintype.card ι : ℝ)))) + 2) ≤ k) :
    (binaryTRIter f g rhoHat st₀ k).delta < 1 := by
  classical
  by_contra hnot
  push Not at hnot
  set M := max st₀.delta (2 * (Fintype.card ι : ℝ))
  set L := Nat.log2 (Nat.floor M)
  let boolToVec : (ι → Bool) → (ι → ℝ) := fun b i ↦ if b i then (1 : ℝ) else 0
  let betterCount : ℕ → ℕ := fun j ↦
    (Finset.univ.filter (fun b : ι → Bool ↦
      f (boolToVec b) < f (binaryTRIter f g rhoHat st₀ j).alpha)).card
  let pot : ℕ → ℕ := fun j ↦
    betterCount j * (L + 1) + Nat.log2 (Nat.floor (binaryTRIter f g rhoHat st₀ j).delta)
  have hvec_of_bin : ∀ {α : ι → ℝ}, IsBinaryVec α → ∃ b : ι → Bool, boolToVec b = α := by
    intro α hα
    refine ⟨fun i ↦ decide (α i = 1), funext fun i ↦ ?_⟩
    rcases (isBinary_iff _).mp (hα i) with h0 | h1
    · simp [boolToVec, h0]
    · simp [boolToVec, h1]
  have hlog_le : ∀ j, Nat.log2 (Nat.floor (binaryTRIter f g rhoHat st₀ j).delta) ≤ L := by
    intro j
    rw [Nat.log2_eq_log_two, show L = Nat.log 2 (Nat.floor M) from Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.floor_mono (delta_le_max_binaryTRIter f g rhoHat hα₀ hδ₀ j))
  have hbetter_le : betterCount 0 ≤ 2 ^ Fintype.card ι - 1 := by
    obtain ⟨b₀, hb₀⟩ := hvec_of_bin hα₀
    have hb₀_not : b₀ ∉ Finset.univ.filter (fun b : ι → Bool ↦
        f (boolToVec b) < f (binaryTRIter f g rhoHat st₀ 0).alpha) := by
      intro hb
      rw [Finset.mem_filter, binaryTRIter_zero, hb₀] at hb
      exact lt_irrefl _ hb.2
    have hsub : Finset.univ.filter (fun b : ι → Bool ↦
        f (boolToVec b) < f (binaryTRIter f g rhoHat st₀ 0).alpha) ⊆
        Finset.univ.erase b₀ := by
      intro b hb
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hb₀_not (heq ▸ hb), Finset.mem_univ b⟩
    have hcard : (Finset.univ.erase b₀ : Finset (ι → Bool)).card = 2 ^ Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool]
    exact (Finset.card_le_card hsub).trans_eq hcard
  have hpot_step : ∀ j, 1 ≤ (binaryTRIter f g rhoHat st₀ (j + 1)).delta →
      pot (j + 1) + 1 ≤ pot j := by
    intro j hj1
    rw [binaryTRIter_succ] at hj1
    rcases binaryTRStep_drop_or_shrink f g hrho hj1 with hdrop | ⟨heq_alpha, hshrink⟩
    · have hbetter_lt : betterCount (j + 1) < betterCount j := by
        obtain ⟨b₁, hb₁⟩ := hvec_of_bin (isBinaryVec_binaryTRIter f g rhoHat hα₀ (j + 1))
        have hanti := binaryTRIter_antitone f g hrho st₀ (Nat.le_succ j)
        refine Finset.card_lt_card ⟨fun b hb ↦ ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact hb.trans_le hanti
        · intro hsub
          have hb₁_in : b₁ ∈ Finset.univ.filter (fun b : ι → Bool ↦
              f (boolToVec b) < f (binaryTRIter f g rhoHat st₀ j).alpha) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb₁]
            simpa [binaryTRIter_succ] using hdrop
          have hb₁_out := hsub hb₁_in
          simp [hb₁] at hb₁_out
      have hlog_next := hlog_le (j + 1)
      have h1 : betterCount (j + 1) * (L + 1) +
          Nat.log2 (Nat.floor (binaryTRIter f g rhoHat st₀ (j + 1)).delta) + 1 ≤
          (betterCount (j + 1) + 1) * (L + 1) := by
        rw [add_mul, one_mul]
        omega
      have h2 : (betterCount (j + 1) + 1) * (L + 1) ≤ betterCount j * (L + 1) :=
        Nat.mul_le_mul_right (L + 1) hbetter_lt
      have h3 : betterCount j * (L + 1) ≤ pot j := Nat.le_add_right _ _
      exact h1.trans (h2.trans h3)
    · have hbetter_eq : betterCount (j + 1) = betterCount j := by
        simp [betterCount, binaryTRIter_succ, heq_alpha]
      dsimp only [pot]
      rw [hbetter_eq, binaryTRIter_succ]
      omega
  have hdelta_all : ∀ j ≤ k, 1 ≤ (binaryTRIter f g rhoHat st₀ j).delta := by
    intro j hj
    by_contra hlt
    push Not at hlt
    have heq := congrArg BinaryTRState.delta (binaryTRIter_eq_of_halted hlt hj)
    linarith
  have hpot_desc : ∀ j ≤ k, pot j + j ≤ pot 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj1 := hdelta_all (j + 1) hj
      have hih := ih (Nat.le_of_succ_le hj)
      have hst := hpot_step j hj1
      omega
  have hk_le : k ≤ pot 0 := (Nat.le_add_left k (pot k)).trans (hpot_desc k le_rfl)
  have hpot0_lt : pot 0 < 2 ^ Fintype.card ι * (L + 1) := by
    have hpow_pos : 1 ≤ 2 ^ Fintype.card ι := Nat.one_le_two_pow
    have hlog0 := hlog_le 0
    have hmul : betterCount 0 * (L + 1) + L < 2 ^ Fintype.card ι * (L + 1) := by
      calc
        betterCount 0 * (L + 1) + L
            ≤ (2 ^ Fintype.card ι - 1) * (L + 1) + L := by
              exact Nat.add_le_add_right (Nat.mul_le_mul_right (L + 1) hbetter_le) L
        _ < (2 ^ Fintype.card ι - 1) * (L + 1) + (L + 1) := by omega
        _ = (2 ^ Fintype.card ι - 1 + 1) * (L + 1) := by rw [add_mul, one_mul]
        _ = 2 ^ Fintype.card ι * (L + 1) := by rw [Nat.sub_add_cancel hpow_pos]
    exact lt_of_le_of_lt (Nat.add_le_add_left hlog0 _) hmul
  have hbound_le : 2 ^ Fintype.card ι * (L + 1) ≤ k :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hk
  omega

/-- **Exit Characterization**: at any early-exit step with `1 ≤ st.delta` and binary `st.alpha`,
the step resets `delta` to `0`, leaves `st.alpha` unchanged, and `st.alpha` is stationary on the
Hamming-1 neighborhood with respect to the linear model `g st.alpha`. -/
theorem binaryTRStep_early_exit_stationary (f : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (rhoHat : ℝ)
    {st : BinaryTRState ι} (hα : IsBinaryVec st.alpha) (hδ : 1 ≤ st.delta)
    (hexit : (∀ i, g st.alpha i = 0) ∨
      greedyBinaryStep (g st.alpha) st.alpha st.delta = st.alpha) :
    (binaryTRStep f g rhoHat st).delta = 0 ∧
      (binaryTRStep f g rhoHat st).alpha = st.alpha ∧
      ∀ α, IsBinaryVec α → StarCone.l1Dist α st.alpha ≤ 1 →
        0 ≤ ∑ i, g st.alpha i * (α i - st.alpha i) := by
  have hstep := binaryTRStep_of_early_exit f g rhoHat hδ hexit
  refine ⟨by rw [hstep], by rw [hstep], ?_⟩
  rcases hexit with hg0 | hgreedy
  · intro α _ _
    simp [hg0]
  · exact (greedyBinaryStep_eq_self_iff_hammingOne_stationary hα hδ).mp hgreedy

end BinaryTRAlgorithm

/-! ### 4. Concrete `[Nontrivial]` `Fin 2` Witnesses -/

section Witnesses

/-- Positive 1-step greedy convergence witness on `Fin 2`: starting from `α₀ = 0`, `Δ₀ = 1`,
`rhoHat = 3 / 4`, with linear objective `f α = -2 * α 0 + α 1`, the greedy step moves to `(1, 0)`
(the unique binary global minimizer of `f`), doubles the radius to `2`, strictly decreases `f`,
and halts via early exit at step `2` with `delta = 0 < 1`. -/
theorem binaryTR_fin2_greedy_converges_witness :
    let f : (Fin 2 → ℝ) → ℝ := fun α ↦ -2 * α 0 + α 1
    let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ i ↦ if i = 0 then -2 else 1
    let st₀ : BinaryTRState (Fin 2) := ⟨0, 1⟩
    let αStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    greedyBinaryStep (g 0) 0 1 = αStar ∧
      binaryTRIter f g (3 / 4) st₀ 1 = ⟨αStar, 2⟩ ∧
      f (binaryTRIter f g (3 / 4) st₀ 1).alpha < f st₀.alpha ∧
      IsMinOn f {α | IsBinaryVec α} (binaryTRIter f g (3 / 4) st₀ 1).alpha ∧
      binaryTRIter f g (3 / 4) st₀ 2 = ⟨αStar, 0⟩ ∧
      (binaryTRIter f g (3 / 4) st₀ 2).delta < 1 := by
  dsimp only
  set f : (Fin 2 → ℝ) → ℝ := fun α ↦ -2 * α 0 + α 1
  set g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ i ↦ if i = 0 then -2 else 1
  set st₀ : BinaryTRState (Fin 2) := ⟨0, 1⟩
  set αStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hneg0 : negReducedCoords (g 0) 0 = ({0} : Finset (Fin 2)) := by
    ext i
    fin_cases i <;> simp [g]
  have hsel0 : greedySelectSet (g 0) 0 1 = ({0} : Finset (Fin 2)) := by
    rw [greedySelectSet_def, hneg0, Finset.map_singleton, Finset.sort_singleton]
    simp [greedyKey_apply]
  have hgreedy0 : greedyBinaryStep (g 0) 0 1 = αStar := by
    ext i
    rw [greedyBinaryStep_def, hsel0]
    fin_cases i <;> simp [αStar]
  have hdist0 : StarCone.l1Dist αStar 0 = 1 := by
    rw [StarCone.l1Dist_eq_sum, Fin.sum_univ_two]
    simp [αStar]
  have hst1 : binaryTRIter f g (3 / 4) st₀ 1 = ⟨αStar, 2⟩ := by
    rw [binaryTRIter_succ, binaryTRIter_zero]
    change binaryTRStep f g (3 / 4) ⟨0, 1⟩ = ⟨αStar, 2⟩
    have hexit0 : ¬ ((∀ i, g 0 i = 0) ∨ greedyBinaryStep (g 0) 0 1 = 0) := by
      rintro (hg0 | heq)
      · have h0 := hg0 0; simp [g] at h0
      · have h0 := congrFun (hgreedy0.symm.trans heq) 0; simp [αStar] at h0
    have hpred0 : -(∑ i : Fin 2, g 0 i * (αStar i - (0 : Fin 2 → ℝ) i)) = 2 := by
      rw [Fin.sum_univ_two]; simp [g, αStar]
    have hact0 : f 0 - f αStar = 2 := by simp [f, αStar]
    have hρ : (3 / 4 : ℝ) < (f 0 - f (greedyBinaryStep (g 0) 0 1)) /
        (-(∑ i, g 0 i * (greedyBinaryStep (g 0) 0 1 i - (0 : Fin 2 → ℝ) i))) := by
      rw [hgreedy0, hpred0, hact0]; norm_num
    rw [binaryTRStep_of_sufficient_decrease f g (3 / 4) (st := ⟨0, 1⟩)
      (by norm_num) hexit0 hρ]
    dsimp only
    rw [hgreedy0, ite_eq_left hdist0]
    norm_num
  have hlt : f (binaryTRIter f g (3 / 4) st₀ 1).alpha < f st₀.alpha := by
    rw [hst1]
    simp [f, αStar, st₀]
  have hmin : IsMinOn f {α | IsBinaryVec α} (binaryTRIter f g (3 / 4) st₀ 1).alpha := by
    intro α hα
    rw [hst1]
    change f αStar ≤ f α
    have hα0 := (hα 0).le_one
    have hα1 := (hα 1).nonneg
    have hf_star : f αStar = -2 := by simp [f, αStar]
    rw [hf_star]
    dsimp only [f]
    linarith
  have hneg1 : negReducedCoords (g αStar) αStar = ∅ := by
    ext i
    fin_cases i <;> simp [g, αStar]
  have hsel1 : greedySelectSet (g αStar) αStar 2 = ∅ :=
    Finset.subset_empty.mp (hneg1 ▸ greedySelectSet_subset_negReducedCoords _ _ _)
  have hgreedy1 : greedyBinaryStep (g αStar) αStar 2 = αStar := by
    rw [greedyBinaryStep_def, hsel1, flipVec_empty]
  have hst2 : binaryTRIter f g (3 / 4) st₀ 2 = ⟨αStar, 0⟩ := by
    rw [binaryTRIter_succ, hst1]
    exact binaryTRStep_of_early_exit f g (3 / 4) (by norm_num) (Or.inr hgreedy1)
  refine ⟨hgreedy0, hst1, hlt, hmin, hst2, by rw [hst2]; norm_num⟩

/-- Deterministic greedy sorting and least-index tie-breaking witness on `Fin 2`:
when `g = (-1, -2)` and `Δ = 1`, `greedySelectSet g 0 1 = {1}`; when `g = (-1, -1)` and `Δ = 1`,
`greedySelectSet g 0 1 = {0}`. -/
theorem greedySelectSet_fin2_sort_tieBreak_witness :
    greedySelectSet (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else -2) 0 1 = {1} ∧
      greedySelectSet (fun _ : Fin 2 ↦ (-1 : ℝ)) 0 1 = {0} := by
  have hmem01 : ∀ (c : Fin 2 → ℝ), (∀ i, c i < 0) →
      negReducedCoords c 0 = ({0, 1} : Finset (Fin 2)) := by
    intro c hc
    ext i
    fin_cases i <;> simp [hc]
  have hsort_pair : ∀ {a b : ℝ ×ₗ Fin 2}, a < b →
      ({a, b} : Finset (ℝ ×ₗ Fin 2)).sort = [a, b] := by
    intro a b hab
    have hnot : a ∉ ({b} : Finset (ℝ ×ₗ Fin 2)) := by simp [hab.ne]
    have hle : ∀ x ∈ ({b} : Finset (ℝ ×ₗ Fin 2)), a ≤ x := by
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact hab.le
    rw [← Finset.cons_eq_insert a {b} hnot, Finset.sort_cons (· ≤ ·) hle hnot,
      Finset.sort_singleton]
  have h1 : greedySelectSet (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else -2) 0 1 = {1} := by
    have hneg := hmem01 (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else -2) (fun i ↦ by
      fin_cases i <;> norm_num)
    have hmap : ({0, 1} : Finset (Fin 2)).map
        (greedyKey (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else -2) 0) =
        {greedyKey (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else -2) 0 1,
         greedyKey (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else -2) 0 0} := by
      ext p; simp [or_comm]
    have hlt : greedyKey (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else -2) 0 1 <
        greedyKey (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else -2) 0 0 := by
      rw [greedyKey_apply, greedyKey_apply, Prod.Lex.toLex_lt_toLex]
      left; simp
    rw [greedySelectSet_def, hneg, hmap, hsort_pair hlt]
    simp [greedyKey_apply]
  have h2 : greedySelectSet (fun _ : Fin 2 ↦ (-1 : ℝ)) 0 1 = {0} := by
    have hneg := hmem01 (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ by norm_num)
    have hmap : ({0, 1} : Finset (Fin 2)).map (greedyKey (fun _ : Fin 2 ↦ (-1 : ℝ)) 0) =
        {greedyKey (fun _ : Fin 2 ↦ (-1 : ℝ)) 0 0,
         greedyKey (fun _ : Fin 2 ↦ (-1 : ℝ)) 0 1} := by
      ext p; simp
    have hlt : greedyKey (fun _ : Fin 2 ↦ (-1 : ℝ)) 0 0 <
        greedyKey (fun _ : Fin 2 ↦ (-1 : ℝ)) 0 1 := by
      rw [greedyKey_apply, greedyKey_apply, Prod.Lex.toLex_lt_toLex]
      right; simp
    rw [greedySelectSet_def, hneg, hmap, hsort_pair hlt]
    simp [greedyKey_apply]
  exact ⟨h1, h2⟩

/-- Negative saddle early-exit witness on `Fin 2`: for the bilinear saddle `f α = -(α 0 * α 1)`
with exact gradient `g α = (-α 1, -α 0)`, we have `g 0 = 0`, `f 0 = 0`, and `f 1 = -1`. For every
`Δ₀ ≥ 1` and `rhoHat`, the trust-region method halts immediately at `(0, 0)` with `delta = 0`,
even though the binary point `1 = (1, 1)` satisfies `f 1 < f 0` (and lies inside the trust region
whenever `Δ₀ ≥ 2`). -/
theorem binaryTR_fin2_saddle_early_exit_witness :
    let f : (Fin 2 → ℝ) → ℝ := fun α ↦ -(α 0 * α 1)
    let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun α i ↦ if i = 0 then -(α 1) else -(α 0)
    g 0 = 0 ∧ f 0 = 0 ∧ f 1 = -1 ∧ IsBinaryVec (1 : Fin 2 → ℝ) ∧
      (∀ Δ₀, 1 ≤ Δ₀ → ∀ rhoHat k, 1 ≤ k →
        binaryTRIter f g rhoHat ⟨0, Δ₀⟩ k = ⟨0, 0⟩) ∧
      f 1 < f 0 := by
  dsimp only
  set f : (Fin 2 → ℝ) → ℝ := fun α ↦ -(α 0 * α 1)
  set g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun α i ↦ if i = 0 then -(α 1) else -(α 0)
  have hg0 : g 0 = 0 := by ext i; fin_cases i <;> simp [g]
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = -1 := by simp [f]
  refine ⟨hg0, hf0, hf1, isBinaryVec_one, ?_, by change f 1 < f 0; rw [hf0, hf1]; norm_num⟩
  intro Δ₀ hΔ₀ rhoHat k hk
  have h1 : binaryTRIter f g rhoHat ⟨0, Δ₀⟩ 1 = ⟨0, 0⟩ := by
    rw [binaryTRIter_succ, binaryTRIter_zero]
    exact binaryTRStep_of_early_exit f g rhoHat hΔ₀ (Or.inl fun i ↦ by simp [hg0])
  rw [binaryTRIter_eq_of_halted (k := 1) (by rw [h1]; norm_num) hk, h1]

end Witnesses

end Optimization
