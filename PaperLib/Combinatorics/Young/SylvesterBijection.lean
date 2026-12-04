module

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.NearBalanced

/-!
# Alternating Row Sums and Sylvester's Constructive Partition Bijection

This module develops alternating row-length sums on Young diagrams (`YoungDiagram.altRowSum`,
`YoungDiagram.altRowTail`), alternating part sums on integer partitions (`Nat.Partition.altSum`),
and Sylvester's constructive bijection (`Nat.Partition.sylvesterEquiv`) between partitions of `n`
into odd parts (`Nat.Partition.odds n`) and partitions of `n` into distinct parts
(`Nat.Partition.distincts n`), together with exact largest-part and length transformation formulas:

1. **Alternating row and part sums (`YoungDiagram`, `Nat.Partition`)**:
   Defines `YoungDiagram.altRowSum` and tail sums `YoungDiagram.altRowTail` by adjacent row-pair
   differences $\sum_k (\mu_{j + 2k} - \mu_{j + 2k + 1})$, avoiding natural-number subtraction
   truncation via row-length antitonicity. Establishes
   `μ.rowLen j = μ.altRowTail j + μ.altRowTail (j + 1)`,
   `μ.altRowTail j - μ.altRowTail (j + 2) = μ.rowLen j - μ.rowLen (j + 1)`, the signed integer sum
   formula `(μ.altRowSum : ℤ) = ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * (μ.rowLen i : ℤ)` for
   `μ.colLen 0 ≤ M`, positivity characterizations on general and strict diagrams, and corresponding
   partition identities and evaluations for `Nat.Partition.altSum`.
2. **Sylvester's centered-hook bijection (`YoungDiagram`, `Nat.Partition`)**:
   Constructs `YoungDiagram.sylvesterDiagramEquiv` between pairs `(r, C)` with `C.colLen 0 ≤ r`
   (encoding `r` centered odd rows `2 * C.rowLen i + 1`) and strict Young diagrams `μ` via the
   Frobenius arm and leg coordinates of `C`, satisfying `μ.card = r + 2 * C.card`,
   `μ.altRowSum = r`, and `μ.altRowTail 1 = C.rowLen 0`. Transports this correspondence to integer
   partitions to obtain `Nat.Partition.sylvesterEquiv n`.
3. **Exact statistics, largest-part bounds, and concrete witnesses (`Nat.Partition`)**:
   Proves `((sylvesterEquiv n p) : n.Partition).altSum = p.1.parts.card`,
   `(((sylvesterEquiv n).symm q) : n.Partition).parts.card = q.1.altSum`,
   `((sylvesterEquiv n p) : n.Partition).largestPart = p.1.parts.card + p.1.largestPart / 2`, and
   for `0 < n`, `(((sylvesterEquiv n).symm q) : n.Partition).largestPart =
   2 * (q.1.largestPart - q.1.altSum) + 1`, deducing the universal largest-part bounds
   `≤ 2 * q.1.largestPart - 1` (`0 < n`) and `≤ 2 * L - 1` (`1 ≤ L`, `q.1.largestPart ≤ L`,
   including `n = 0`), together with concrete evaluations on `(7, 5, 3, 3) ↔ (7, 6, 4, 1)`,
   `(6, 5) ↔ (11)`, and `(6, 5, 1) ↔ (9, 3)`.

## Main declarations

- `YoungDiagram.altRowSum`, `YoungDiagram.altRowTail`, `YoungDiagram.rowLen_eq_altRowTail_add_succ`,
  `YoungDiagram.altRowTail_sub_altRowTail_add_two`, `YoungDiagram.cast_altRowSum_eq_sum_range`,
  `YoungDiagram.altRowSum_le_rowLen_zero`, `YoungDiagram.altRowSum_pos_iff`,
  `YoungDiagram.IsStrictPartition.altRowSum_pos_iff`: alternating row sums and tail recurrences on
  Young diagrams.
- `YoungDiagram.nodup_rowLens_iff_isStrictPartition`,
  `YoungDiagram.isStrictPartition_ofPartition_iff`,
  `YoungDiagram.toPartition_mem_distincts_iff`: bridge between `YoungDiagram.IsStrictPartition` and
  `Nat.Partition.distincts`.
- `Nat.Partition.altSum`, `Nat.Partition.cast_altSum_eq_sum_range`,
  `Nat.Partition.altSum_le_largestPart`, `Nat.Partition.altSum_pos_iff`,
  `Nat.Partition.altSum_pos_iff_of_mem_distincts`, `Nat.Partition.altSum_indiscrete`,
  `Nat.Partition.altSum_singletonSecondRow`, `Nat.Partition.altSum_ones`: alternating part sums on
  integer partitions.
- `YoungDiagram.sylvesterDiagramEquiv`, `Nat.Partition.sylvesterEquiv`: Sylvester's constructive
  bijections on Young diagrams and integer partitions.
- `Nat.Partition.altSum_sylvesterEquiv`, `Nat.Partition.card_parts_sylvesterEquiv_symm`,
  `Nat.Partition.largestPart_sylvesterEquiv`, `Nat.Partition.largestPart_sylvesterEquiv_symm`,
  `Nat.Partition.largestPart_sylvesterEquiv_symm_le`,
  `Nat.Partition.largestPart_sylvesterEquiv_symm_le_of_le`,
  `Nat.Partition.sylvester_witnesses`: exact Sylvester invariants, largest-part bounds, and
  concrete partition witnesses.
-/

public section

open scoped BigOperators

/-! ### Section 1: Alternating Row Sums on `YoungDiagram` and Strict-Diagram Characterizations -/

namespace YoungDiagram

/-- The alternating sum of row lengths `μ_0 - μ_1 + μ_2 - ⋯` of a Young diagram `μ`, defined by
pairing consecutive rows `∑_{k = 0}^{⌈μ'_0 / 2⌉ - 1} (μ_{2k} - μ_{2k + 1})`. -/
def altRowSum (μ : YoungDiagram) : ℕ :=
  ∑ k ∈ Finset.range ((μ.colLen 0 + 1) / 2), (μ.rowLen (2 * k) - μ.rowLen (2 * k + 1))

/-- Definitional unfolding of `YoungDiagram.altRowSum`. -/
theorem altRowSum_def (μ : YoungDiagram) :
    μ.altRowSum =
      ∑ k ∈ Finset.range ((μ.colLen 0 + 1) / 2), (μ.rowLen (2 * k) - μ.rowLen (2 * k + 1)) := by
  rfl

/-- The empty Young diagram has alternating row sum `0`. -/
@[simp, grind =]
theorem altRowSum_bot : (⊥ : YoungDiagram).altRowSum = 0 := by simp [altRowSum_def]

/-- The tail alternating row sum `μ_j - μ_{j + 1} + μ_{j + 2} - ⋯` starting at row index `j`,
defined by pairing consecutive rows
`∑_{k = 0}^{⌈(μ'_0 - j) / 2⌉ - 1} (μ_{j + 2k} - μ_{j + 2k + 1})`. -/
def altRowTail (μ : YoungDiagram) (j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range ((μ.colLen 0 - j + 1) / 2),
    (μ.rowLen (j + 2 * k) - μ.rowLen (j + 2 * k + 1))

/-- Definitional unfolding of `YoungDiagram.altRowTail`. -/
theorem altRowTail_def (μ : YoungDiagram) (j : ℕ) :
    μ.altRowTail j =
      ∑ k ∈ Finset.range ((μ.colLen 0 - j + 1) / 2),
        (μ.rowLen (j + 2 * k) - μ.rowLen (j + 2 * k + 1)) := by
  rfl

/-- At row index `0`, `altRowTail` coincides with `altRowSum`. -/
@[simp, grind =]
theorem altRowTail_zero (μ : YoungDiagram) : μ.altRowTail 0 = μ.altRowSum := by
  simp [altRowTail_def, altRowSum_def]

/-- Every tail alternating row sum of the empty Young diagram is `0`. -/
@[simp, grind =]
theorem altRowTail_bot (j : ℕ) : (⊥ : YoungDiagram).altRowTail j = 0 := by simp [altRowTail_def]

/-- Any tail alternating row sum starting at or past `μ.colLen 0` vanishes. -/
theorem altRowTail_eq_zero_of_le {μ : YoungDiagram} {j : ℕ} (hj : μ.colLen 0 ≤ j) :
    μ.altRowTail j = 0 := by
  rw [altRowTail_def, Nat.sub_eq_zero_of_le hj]; simp

private theorem altRowTail_eq_sum_range (μ : YoungDiagram) (j : ℕ) {K : ℕ}
    (hK : μ.colLen 0 ≤ j + 2 * K) :
    μ.altRowTail j =
      ∑ k ∈ Finset.range K, (μ.rowLen (j + 2 * k) - μ.rowLen (j + 2 * k + 1)) := by
  rw [altRowTail_def]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  rw [rowLen_eq_zero_of_colLen_le (by omega), rowLen_eq_zero_of_colLen_le (by omega)]; rfl

/-- Two-step recurrence `μ.altRowTail j = (μ.rowLen j - μ.rowLen (j + 1)) + μ.altRowTail (j + 2)`.
-/
theorem altRowTail_eq_sub_add (μ : YoungDiagram) (j : ℕ) :
    μ.altRowTail j = μ.rowLen j - μ.rowLen (j + 1) + μ.altRowTail (j + 2) := by
  let K := μ.colLen 0
  rw [altRowTail_eq_sum_range μ j (K := K + 1) (by omega),
    altRowTail_eq_sum_range μ (j + 2) (K := K) (by omega), Finset.sum_range_succ']
  have hshift :
      ∑ k ∈ Finset.range K, (μ.rowLen (j + 2 * (k + 1)) - μ.rowLen (j + 2 * (k + 1) + 1)) =
        ∑ k ∈ Finset.range K,
          (μ.rowLen (j + 2 + 2 * k) - μ.rowLen (j + 2 + 2 * k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : j + 2 * (k + 1) + 1 = j + 2 + 2 * k + 1 := by omega
    have h2 : j + 2 * (k + 1) = j + 2 + 2 * k := by omega
    rw [h1, h2]
  rw [hshift]; simp only [Nat.mul_zero, Nat.add_zero]; exact add_comm _ _

/-- Tail alternating sums decrease weakly along index steps of `2`. -/
theorem altRowTail_add_two_le (μ : YoungDiagram) (j : ℕ) :
    μ.altRowTail (j + 2) ≤ μ.altRowTail j := by
  rw [altRowTail_eq_sub_add μ j]; exact Nat.le_add_left _ _

/-- Two-step difference identity
`μ.altRowTail j - μ.altRowTail (j + 2) = μ.rowLen j - μ.rowLen (j + 1)`. -/
theorem altRowTail_sub_altRowTail_add_two (μ : YoungDiagram) (j : ℕ) :
    μ.altRowTail j - μ.altRowTail (j + 2) = μ.rowLen j - μ.rowLen (j + 1) := by
  rw [altRowTail_eq_sub_add μ j, Nat.add_sub_cancel]

/-- Adjacent tail alternating sums add up to the row length:
`μ.rowLen j = μ.altRowTail j + μ.altRowTail (j + 1)`. -/
theorem rowLen_eq_altRowTail_add_succ (μ : YoungDiagram) (j : ℕ) :
    μ.rowLen j = μ.altRowTail j + μ.altRowTail (j + 1) := by
  suffices ∀ d j : ℕ, μ.colLen 0 - j ≤ d → μ.rowLen j = μ.altRowTail j + μ.altRowTail (j + 1) from
    this (μ.colLen 0 - j) j le_rfl
  intro d; induction d with
  | zero =>
    intro j hj; have hle : μ.colLen 0 ≤ j := by omega
    rw [rowLen_eq_zero_of_colLen_le hle, altRowTail_eq_zero_of_le hle,
      altRowTail_eq_zero_of_le (hle.trans (Nat.le_succ j))]
  | succ d ih =>
    intro j hj
    by_cases hle : μ.colLen 0 ≤ j
    · rw [rowLen_eq_zero_of_colLen_le hle, altRowTail_eq_zero_of_le hle,
        altRowTail_eq_zero_of_le (hle.trans (Nat.le_succ j))]
    · have hih := ih (j + 1) (by omega)
      rw [show j + 1 + 1 = j + 2 from rfl] at hih
      have hanti := μ.rowLen_anti j (j + 1) (Nat.le_succ j)
      have hrec := μ.altRowTail_eq_sub_add j
      omega

private theorem sum_range_neg_one_pow_mul_rowLen_eq (μ : YoungDiagram) (M : ℕ) :
    ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * (μ.rowLen i : ℤ) =
      (μ.altRowSum : ℤ) - (-1 : ℤ) ^ M * (μ.altRowTail M : ℤ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, μ.rowLen_eq_altRowTail_add_succ M, pow_succ]
    push_cast; ring

/-- Signed-integer formula for `μ.altRowSum` over any row bound `μ.colLen 0 ≤ M`:
`(μ.altRowSum : ℤ) = ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * (μ.rowLen i : ℤ)`. -/
theorem cast_altRowSum_eq_sum_range (μ : YoungDiagram) {M : ℕ} (hM : μ.colLen 0 ≤ M) :
    (μ.altRowSum : ℤ) = ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * (μ.rowLen i : ℤ) := by
  rw [sum_range_neg_one_pow_mul_rowLen_eq, altRowTail_eq_zero_of_le hM]; simp

/-- The alternating row sum is bounded above by the first row length `μ.rowLen 0`. -/
theorem altRowSum_le_rowLen_zero (μ : YoungDiagram) : μ.altRowSum ≤ μ.rowLen 0 := by
  have h := μ.rowLen_eq_altRowTail_add_succ 0; rw [altRowTail_zero] at h; omega

/-- Subtracting `μ.altRowSum` from `μ.rowLen 0` yields the first tail sum `μ.altRowTail 1`. -/
theorem rowLen_zero_sub_altRowSum (μ : YoungDiagram) :
    μ.rowLen 0 - μ.altRowSum = μ.altRowTail 1 := by
  rw [μ.rowLen_eq_altRowTail_add_succ 0, altRowTail_zero, Nat.add_sub_cancel_left]

/-- For an arbitrary Young diagram `μ`, `μ.altRowSum = 0` holds if and only if every even-indexed
row has the same length as the following odd-indexed row (`μ_{2k} = μ_{2k + 1}`). -/
theorem altRowSum_eq_zero_iff {μ : YoungDiagram} :
    μ.altRowSum = 0 ↔ ∀ k : ℕ, μ.rowLen (2 * k) = μ.rowLen (2 * k + 1) := by
  rw [altRowSum_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ by rw [h k, Nat.sub_self]⟩
  have hanti := μ.rowLen_anti (2 * k) (2 * k + 1) (Nat.le_succ _)
  by_cases hk : k < (μ.colLen 0 + 1) / 2
  · have h0 := h k (Finset.mem_range.mpr hk); omega
  · rw [rowLen_eq_zero_of_colLen_le (by omega), rowLen_eq_zero_of_colLen_le (by omega)]

/-- For an arbitrary Young diagram `μ`, `0 < μ.altRowSum` holds if and only if there exists `k`
with `μ.rowLen (2 * k + 1) < μ.rowLen (2 * k)`. -/
theorem altRowSum_pos_iff {μ : YoungDiagram} :
    0 < μ.altRowSum ↔ ∃ k : ℕ, μ.rowLen (2 * k + 1) < μ.rowLen (2 * k) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, altRowSum_eq_zero_iff]; push Not
  refine exists_congr fun k ↦ ?_
  have := μ.rowLen_anti (2 * k) (2 * k + 1) (Nat.le_succ _); omega

/-- The row-length list `μ.rowLens` is duplicate-free if and only if `μ` is a strict partition. -/
theorem nodup_rowLens_iff_isStrictPartition {μ : YoungDiagram} :
    μ.rowLens.Nodup ↔ μ.IsStrictPartition := by
  rw [rowLens, List.nodup_map_iff_inj_on List.nodup_range, isStrictPartition_iff_strictAntiOn]
  refine ⟨fun hinj i hi j hj hij ↦ ?_, fun hstrict i hi j hj heq ↦
    hstrict.injOn (List.mem_range.mp hi) (List.mem_range.mp hj) heq⟩
  have hle := μ.rowLen_anti i j hij.le
  have hne : μ.rowLen i ≠ μ.rowLen j := fun heq ↦
    hij.ne (hinj i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) heq)
  omega

/-- The Young diagram of a partition `p` of `n` is strict if and only if `p ∈ distincts n`. -/
@[grind =]
theorem isStrictPartition_ofPartition_iff {n : ℕ} {p : n.Partition} :
    (ofPartition p).IsStrictPartition ↔ p ∈ Nat.Partition.distincts n := by
  rw [← nodup_rowLens_iff_isStrictPartition, rowLens_ofPartition_eq_sort_parts,
    ← Multiset.coe_nodup, Multiset.sort_eq, Nat.Partition.distincts, Finset.mem_filter]
  simp

/-- Converting a Young diagram `μ` of size `n` to `n.Partition` lands in `distincts n` if and only
if `μ` is a strict partition. -/
@[simp, grind =]
theorem toPartition_mem_distincts_iff {n : ℕ} {μ : YoungDiagram} (h : μ.card = n) :
    μ.toPartition h ∈ Nat.Partition.distincts n ↔ μ.IsStrictPartition := by
  rw [← isStrictPartition_ofPartition_iff, ofPartition_toPartition]

/-- For a strict Young diagram `μ`, the tail sum `μ.altRowTail j` is positive if and only if
`j < μ.colLen 0`. -/
theorem IsStrictPartition.altRowTail_pos_iff {μ : YoungDiagram} (hμ : μ.IsStrictPartition)
    {j : ℕ} :
    0 < μ.altRowTail j ↔ j < μ.colLen 0 := by
  refine ⟨fun hpos ↦ by by_contra hge; exact hpos.ne' (altRowTail_eq_zero_of_le (not_lt.mp hge)),
    fun hj ↦ ?_⟩
  have hrpos : 0 < μ.rowLen j := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hj)
  by_cases hj1 : j + 1 < μ.colLen 0
  · have := isStrictPartition_iff_rowLen_succ_lt.mp hμ j hrpos
    have := μ.altRowTail_eq_sub_add j; omega
  · have := altRowTail_eq_zero_of_le (μ := μ) (j := j + 1) (by omega)
    have := μ.rowLen_eq_altRowTail_add_succ j; omega

/-- For a strict Young diagram `μ`, `0 < μ.altRowSum` holds if and only if `μ ≠ ⊥`. -/
theorem IsStrictPartition.altRowSum_pos_iff {μ : YoungDiagram} (hμ : μ.IsStrictPartition) :
    0 < μ.altRowSum ↔ μ ≠ ⊥ := by
  rw [← altRowTail_zero, hμ.altRowTail_pos_iff]
  refine ⟨fun hpos hbot ↦ by rw [hbot, colLen_bot] at hpos; omega, fun hne ↦ ?_⟩
  by_contra h0; apply hne; ext ⟨i, j⟩
  simp only [mem_cells, notMem_bot, iff_false]
  exact fun hmem ↦ by have := lt_colLen_zero_of_mem hmem; omega

/-- For a strict Young diagram `μ`, `μ.altRowSum = 0` holds if and only if `μ = ⊥`. -/
theorem IsStrictPartition.altRowSum_eq_zero_iff {μ : YoungDiagram} (hμ : μ.IsStrictPartition) :
    μ.altRowSum = 0 ↔ μ = ⊥ :=
  ⟨fun h0 ↦ by by_contra hne; exact (hμ.altRowSum_pos_iff.mpr hne).ne' h0,
    fun h ↦ h ▸ altRowSum_bot⟩

/-- Sharpness witness for `IsStrictPartition.altRowSum_pos_iff`: the `2 × 2` square diagram is
non-empty (`μ ≠ ⊥`) yet has `μ.altRowSum = 0`. -/
theorem exists_ne_bot_and_altRowSum_eq_zero :
    ∃ μ : YoungDiagram, μ ≠ ⊥ ∧ μ.altRowSum = 0 := by
  let hf : Antitone ![2, 2] := Fin.antitone_iff_succ_le.mpr (by decide)
  let μ := ofRowLensFin ![2, 2] hf
  have h0 : μ.rowLen 0 = 2 := rowLen_ofRowLensFin ![2, 2] hf 0
  have h1 : μ.rowLen 1 = 2 := rowLen_ofRowLensFin ![2, 2] hf 1
  refine ⟨μ, fun hbot ↦ by rw [hbot, rowLen_bot] at h0; omega, altRowSum_eq_zero_iff.mpr fun k ↦ ?_⟩
  rcases k with _ | k
  · exact h0.trans h1.symm
  · rw [rowLen_ofRowLensFin_eq_zero_of_le ![2, 2] hf (by omega),
      rowLen_ofRowLensFin_eq_zero_of_le ![2, 2] hf (by omega)]

end YoungDiagram

/-! ### Section 2: Alternating Part Sums on `Nat.Partition` -/

namespace Nat.Partition

/-- The alternating sum of parts `γ(p) = λ_1 - λ_2 + λ_3 - ⋯` of an integer partition `p`, defined
as `(YoungDiagram.ofPartition p).altRowSum`. -/
def altSum {n : ℕ} (p : n.Partition) : ℕ :=
  (YoungDiagram.ofPartition p).altRowSum

/-- Definitional unfolding of `Nat.Partition.altSum`. -/
theorem altSum_def {n : ℕ} (p : n.Partition) :
    p.altSum = (YoungDiagram.ofPartition p).altRowSum := by
  rfl

/-- The empty partition of `0` has alternating part sum `0`. -/
@[simp, grind =]
theorem altSum_zero (p : Partition 0) : p.altSum = 0 := by
  have hbot : YoungDiagram.ofPartition p = ⊥ := by
    ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
    intro hmem; have hlt := YoungDiagram.lt_colLen_zero_of_mem hmem
    rw [YoungDiagram.colLen_zero_ofPartition, partition_zero_parts] at hlt
    exact Nat.not_lt_zero _ hlt
  rw [altSum_def, hbot, YoungDiagram.altRowSum_bot]

/-- Signed-integer formula for `p.altSum` in terms of the decreasingly sorted parts of `p` for any
bound `p.parts.card ≤ M`. -/
theorem cast_altSum_eq_sum_range {n : ℕ} (p : n.Partition) {M : ℕ} (hM : p.parts.card ≤ M) :
    (p.altSum : ℤ) =
      ∑ i ∈ Finset.range M, (-1 : ℤ) ^ i * ((p.parts.sort (· ≥ ·)).getD i 0 : ℤ) := by
  have hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ M := by
    rw [YoungDiagram.colLen_zero_ofPartition]; exact hM
  rw [altSum_def, (YoungDiagram.ofPartition p).cast_altRowSum_eq_sum_range hcol]
  simp [YoungDiagram.rowLen_ofPartition]

/-- The alternating sum of parts is at most `p.largestPart`. -/
theorem altSum_le_largestPart {n : ℕ} (p : n.Partition) : p.altSum ≤ p.largestPart := by
  rw [altSum_def, largestPart_eq_rowLen_zero]
  exact (YoungDiagram.ofPartition p).altRowSum_le_rowLen_zero

/-- The alternating sum of parts of a partition of `n` is at most `n`. -/
theorem altSum_le {n : ℕ} (p : n.Partition) : p.altSum ≤ n :=
  p.altSum_le_largestPart.trans p.largestPart_le

/-- Characterization of `p.altSum = 0` via equality of adjacent even/odd sorted part pairs. -/
theorem altSum_eq_zero_iff {n : ℕ} {p : n.Partition} :
    p.altSum = 0 ↔
      ∀ k : ℕ, (YoungDiagram.ofPartition p).rowLen (2 * k) =
        (YoungDiagram.ofPartition p).rowLen (2 * k + 1) :=
  YoungDiagram.altRowSum_eq_zero_iff

/-- Characterization of `0 < p.altSum` via existence of a strict drop at an even row index. -/
theorem altSum_pos_iff {n : ℕ} {p : n.Partition} :
    0 < p.altSum ↔
      ∃ k : ℕ, (YoungDiagram.ofPartition p).rowLen (2 * k + 1) <
        (YoungDiagram.ofPartition p).rowLen (2 * k) :=
  YoungDiagram.altRowSum_pos_iff

/-- For a partition `p ∈ distincts n` into distinct parts, `0 < p.altSum` holds if and only if
`0 < n`. -/
theorem altSum_pos_iff_of_mem_distincts {n : ℕ} {p : n.Partition} (hp : p ∈ distincts n) :
    0 < p.altSum ↔ 0 < n := by
  have hstrict := YoungDiagram.isStrictPartition_ofPartition_iff.mpr hp
  rw [altSum_def, hstrict.altRowSum_pos_iff]
  refine ⟨fun hne ↦ ?_, fun hn hbot ↦ ?_⟩
  · by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; apply hne; ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
    intro hmem; have hlt := YoungDiagram.lt_colLen_zero_of_mem hmem
    rw [YoungDiagram.colLen_zero_ofPartition, partition_zero_parts] at hlt
    exact Nat.not_lt_zero _ hlt
  · have hcard := YoungDiagram.card_ofPartition p
    rw [hbot] at hcard; simp only [YoungDiagram.card, YoungDiagram.cells_bot,
      Finset.card_empty] at hcard; omega

/-- For a partition `p ∈ distincts n` into distinct parts, `p.altSum = 0` holds if and only if
`n = 0`. -/
theorem altSum_eq_zero_iff_of_mem_distincts {n : ℕ} {p : n.Partition} (hp : p ∈ distincts n) :
    p.altSum = 0 ↔ n = 0 := by
  have := altSum_pos_iff_of_mem_distincts hp; omega

/-- Any partition `p` with at most one part satisfies `p.altSum = p.largestPart`. -/
theorem altSum_eq_largestPart_of_card_parts_le_one {n : ℕ} {p : n.Partition}
    (hp : p.parts.card ≤ 1) : p.altSum = p.largestPart := by
  have hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition]; exact hp
  have h1 := YoungDiagram.altRowTail_eq_zero_of_le hcol
  have hsum := (YoungDiagram.ofPartition p).rowLen_eq_altRowTail_add_succ 0
  rw [YoungDiagram.altRowTail_zero, h1, Nat.add_zero] at hsum
  rw [altSum_def, largestPart_eq_rowLen_zero, hsum]

/-- The indiscrete single-part partition `(n)` has `altSum` equal to `n`. -/
@[simp, grind =]
theorem altSum_indiscrete (n : ℕ) : (indiscrete n).altSum = n := by
  rw [altSum_eq_largestPart_of_card_parts_le_one, largestPart_indiscrete]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [indiscrete_parts hn.ne']; simp

/-- A two-part partition with parts `{a, b}` (`b ≤ a`) has `p.altSum = a - b`. -/
theorem altSum_eq_sub_of_parts_pair {n a b : ℕ} {p : n.Partition} (hab : b ≤ a)
    (hp : p.parts = {a, b}) : p.altSum = a - b := by
  have hsort : p.parts.sort (· ≥ ·) = [a, b] := by
    rw [hp, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simpa using hab),
      Multiset.sort_singleton]
  have hcol : (YoungDiagram.ofPartition p).colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, hp]; simp
  rw [altSum_def, YoungDiagram.altRowSum_def, hcol]
  simp [YoungDiagram.rowLen_ofPartition, hsort]

/-- Any partition with exactly two parts satisfies `p.altSum = p.largestPart - p.smallestPart`. -/
theorem altSum_eq_largestPart_sub_smallestPart_of_card_parts_eq_two {n : ℕ} {p : n.Partition}
    (hp : p.parts.card = 2) : p.altSum = p.largestPart - p.smallestPart := by
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp hp
  wlog hyx : y ≤ x generalizing x y
  · rw [Multiset.pair_comm] at hxy; exact this y x hxy (by omega)
  have hxpos : 0 < x := p.parts_pos (by simp [hxy])
  have hypos : 0 < y := p.parts_pos (by simp [hxy])
  have hmax : p.largestPart = x := by rw [largestPart_eq_iff hxpos, hxy]; simp [hyx]
  have hmin : p.smallestPart = y := by rw [smallestPart_eq_iff hypos, hxy]; simp [hyx]
  rw [hmax, hmin]; exact altSum_eq_sub_of_parts_pair hyx hxy

/-- The two-part partition `(m + 1, 1)` of `m + 2` has alternating part sum `m`. -/
@[simp, grind =]
theorem altSum_singletonSecondRow (m : ℕ) :
    (TauCeti.Nat.Partition.singletonSecondRow m).altSum = m := by
  rw [altSum_eq_sub_of_parts_pair (a := m + 1) (b := 1) (by omega)
    (TauCeti.Nat.Partition.singletonSecondRow_parts m)]; omega

/-- The all-ones partition `(1^n)` has alternating part sum `n % 2`. -/
@[simp, grind =]
theorem altSum_ones (n : ℕ) : (TauCeti.Nat.Partition.ones n).altSum = n % 2 := by
  have hsort : (TauCeti.Nat.Partition.ones n).parts.sort (· ≥ ·) = List.replicate n 1 := by
    rw [TauCeti.Nat.Partition.ones_parts, ← Multiset.coe_replicate, Multiset.coe_sort]
    exact List.mergeSort_eq_self _
      (List.pairwise_replicate.mpr (Or.inr (by decide)))
  have hcol : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).colLen 0 = n := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  have hrow : ∀ i : ℕ, (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).rowLen i =
      if i < n then 1 else 0 := fun i ↦ by
    rw [YoungDiagram.rowLen_ofPartition, hsort]
    by_cases hi : i < n
    · rw [ite_eq_left hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
    · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simpa using not_lt.mp hi)]
  rw [altSum_def, YoungDiagram.altRowSum_def, hcol]
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · rw [hmod, show (n + 1) / 2 = n / 2 by omega]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [hrow (2 * k), hrow (2 * k + 1), ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
  · rw [hmod, show (n + 1) / 2 = n / 2 + 1 by omega, Finset.sum_range_succ]
    have hinit : ∑ k ∈ Finset.range (n / 2),
        ((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).rowLen (2 * k) -
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).rowLen (2 * k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [hrow (2 * k), hrow (2 * k + 1), ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
    rw [hinit, zero_add, hrow (2 * (n / 2)), hrow (2 * (n / 2) + 1),
      ite_eq_left (by omega), ite_eq_right (by omega)]

end Nat.Partition

/-! ### Section 3: Sylvester's Centered-Hook Bijection on Young Diagrams and Partitions -/

namespace YoungDiagram

private def sylvesterTail (r : ℕ) (C : YoungDiagram) : ℕ → ℕ
  | 0 => r
  | j + 1 =>
    if hk : j / 2 < C.durfeeLen then
      if j % 2 = 0 then C.frobArm ⟨j / 2, hk⟩ + 1 else C.frobLeg ⟨j / 2, hk⟩
    else 0

private theorem sylvesterTail_zero (r : ℕ) (C : YoungDiagram) : sylvesterTail r C 0 = r := rfl

private theorem sylvesterTail_two_mul_add_one (r : ℕ) (C : YoungDiagram) (k : Fin C.durfeeLen) :
    sylvesterTail r C (2 * k.val + 1) = C.frobArm k + 1 := by
  change (if hk : (2 * k.val) / 2 < C.durfeeLen then
      if (2 * k.val) % 2 = 0 then C.frobArm ⟨(2 * k.val) / 2, hk⟩ + 1
      else C.frobLeg ⟨(2 * k.val) / 2, hk⟩ else 0) = C.frobArm k + 1
  have hdiv : (2 * k.val) / 2 = k.val := by omega
  have hmod : (2 * k.val) % 2 = 0 := by omega
  simp [hdiv, hmod]

private theorem sylvesterTail_two_mul_add_two (r : ℕ) (C : YoungDiagram) (k : Fin C.durfeeLen) :
    sylvesterTail r C (2 * k.val + 2) = C.frobLeg k := by
  change (if hk : (2 * k.val + 1) / 2 < C.durfeeLen then
      if (2 * k.val + 1) % 2 = 0 then C.frobArm ⟨(2 * k.val + 1) / 2, hk⟩ + 1
      else C.frobLeg ⟨(2 * k.val + 1) / 2, hk⟩ else 0) = C.frobLeg k
  have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
  have hmod : (2 * k.val + 1) % 2 = 1 := by omega
  simp [hdiv, hmod]

private theorem sylvesterTail_eq_zero_of_gt (r : ℕ) (C : YoungDiagram) {j : ℕ}
    (hj : 2 * C.durfeeLen < j) : sylvesterTail r C j = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hnot : ¬ m / 2 < C.durfeeLen := by omega
  change (if hk : m / 2 < C.durfeeLen then
      if m % 2 = 0 then C.frobArm ⟨m / 2, hk⟩ + 1 else C.frobLeg ⟨m / 2, hk⟩ else 0) = 0
  simp [hnot]

private theorem sylvesterTail_one (r : ℕ) (C : YoungDiagram) :
    sylvesterTail r C 1 = C.rowLen 0 := by
  by_cases hd : 0 < C.durfeeLen
  · have h := sylvesterTail_two_mul_add_one r C ⟨0, hd⟩
    have hfa := C.frobArm_add_succ ⟨0, hd⟩
    dsimp at h hfa; omega
  · have hbot : C = ⊥ := durfeeLen_eq_zero_iff.mp (by omega)
    rw [sylvesterTail_eq_zero_of_gt r C (by omega), hbot, rowLen_bot]

private def sylvesterLen (r : ℕ) (C : YoungDiagram) : ℕ :=
  if hd : 0 < C.durfeeLen then
    if C.frobLeg ⟨C.durfeeLen - 1, Nat.sub_lt hd Nat.one_pos⟩ = 0 then 2 * C.durfeeLen
    else 2 * C.durfeeLen + 1
  else if r = 0 then 0 else 1

private theorem sylvesterLen_div_two (r : ℕ) (C : YoungDiagram) :
    sylvesterLen r C / 2 = C.durfeeLen := by dsimp only [sylvesterLen]; split_ifs <;> omega

private theorem sylvesterLen_le (r : ℕ) (C : YoungDiagram) :
    sylvesterLen r C ≤ 2 * C.durfeeLen + 1 := by dsimp only [sylvesterLen]; split_ifs <;> omega

private theorem sylvesterTail_eq_zero_of_sylvesterLen_le (r : ℕ) (C : YoungDiagram) {j : ℕ}
    (hj : sylvesterLen r C ≤ j) : sylvesterTail r C j = 0 := by
  dsimp only [sylvesterLen] at hj; split_ifs at hj with hd hleg hr0
  · rcases eq_or_lt_of_le hj with rfl | hgt
    · rw [show 2 * C.durfeeLen = 2 * (C.durfeeLen - 1) + 2 by omega]
      exact (sylvesterTail_two_mul_add_two r C ⟨C.durfeeLen - 1, Nat.sub_lt hd Nat.one_pos⟩).trans
        hleg
    · exact sylvesterTail_eq_zero_of_gt r C hgt
  · exact sylvesterTail_eq_zero_of_gt r C (by omega)
  · rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact hr0
    · exact sylvesterTail_eq_zero_of_gt r C (by omega)
  · exact sylvesterTail_eq_zero_of_gt r C (by omega)

private theorem sylvesterTail_pred_pos (r : ℕ) (C : YoungDiagram) (hm : 0 < sylvesterLen r C) :
    0 < sylvesterTail r C (sylvesterLen r C - 1) := by
  dsimp only [sylvesterLen] at hm ⊢; split_ifs with hd hleg hr0
  · rw [show 2 * C.durfeeLen - 1 = 2 * (C.durfeeLen - 1) + 1 by omega,
      sylvesterTail_two_mul_add_one r C ⟨C.durfeeLen - 1, Nat.sub_lt hd Nat.one_pos⟩]; omega
  · rw [show 2 * C.durfeeLen + 1 - 1 = 2 * (C.durfeeLen - 1) + 2 by omega,
      sylvesterTail_two_mul_add_two r C ⟨C.durfeeLen - 1, Nat.sub_lt hd Nat.one_pos⟩]; omega
  · simp only [hd, ↓reduceDIte, hr0, ↓reduceIte] at hm; omega
  · simp only [Nat.sub_self, sylvesterTail_zero]; omega

private theorem sylvesterTail_add_two_lt {r : ℕ} {C : YoungDiagram} (hC : C.colLen 0 ≤ r)
    {j : ℕ} (hj : j + 1 < sylvesterLen r C) :
    sylvesterTail r C (j + 2) < sylvesterTail r C j := by
  have hle := sylvesterLen_le r C
  have hd : 0 < C.durfeeLen := by omega
  let q := j / 2
  have hq : q = j / 2 := rfl
  have hk : q < C.durfeeLen := by omega
  rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
  · rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · have hj0 : j = 0 := by omega
      rw [hj0, Nat.zero_add, sylvesterTail_zero]
      have ht2 := sylvesterTail_two_mul_add_two r C ⟨0, hd⟩
      have hfl := C.frobLeg_add_succ ⟨0, hd⟩
      dsimp at ht2 hfl; omega
    · have hk_prev : q - 1 < C.durfeeLen := by omega
      have hj1 : j = 2 * (q - 1) + 2 := by omega
      have hj2 : j + 2 = 2 * q + 2 := by omega
      rw [hj2, hj1, sylvesterTail_two_mul_add_two r C ⟨q - 1, hk_prev⟩,
        sylvesterTail_two_mul_add_two r C ⟨q, hk⟩]
      exact C.strictAnti_frobLeg (Fin.mk_lt_mk.mpr (by omega))
  · have hj1 : j = 2 * q + 1 := by omega
    by_cases hk1 : q + 1 < C.durfeeLen
    · have hj2 : j + 2 = 2 * (q + 1) + 1 := by omega
      rw [hj2, hj1, sylvesterTail_two_mul_add_one r C ⟨q, hk⟩,
        sylvesterTail_two_mul_add_one r C ⟨q + 1, hk1⟩]
      have hlt := @C.strictAnti_frobArm ⟨q, hk⟩ ⟨q + 1, hk1⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self q))
      omega
    · have hj2 : j + 2 = 2 * q + 3 := by omega
      rw [hj2, hj1, sylvesterTail_two_mul_add_one r C ⟨q, hk⟩,
        sylvesterTail_eq_zero_of_gt r C (by omega)]; omega

private theorem sylvesterTail_add_two_le {r : ℕ} {C : YoungDiagram} (hC : C.colLen 0 ≤ r)
    (j : ℕ) : sylvesterTail r C (j + 2) ≤ sylvesterTail r C j := by
  by_cases hj : j + 1 < sylvesterLen r C
  · exact (sylvesterTail_add_two_lt hC hj).le
  · rw [sylvesterTail_eq_zero_of_sylvesterLen_le r C (by omega)]; exact Nat.zero_le _

private theorem antitone_sylvesterRow {r : ℕ} {C : YoungDiagram} (hC : C.colLen 0 ≤ r) :
    Antitone (fun i : Fin (sylvesterLen r C) ↦
      sylvesterTail r C i.val + sylvesterTail r C (i.val + 1)) := by
  have hnat : Antitone (fun j : ℕ ↦ sylvesterTail r C j + sylvesterTail r C (j + 1)) :=
    antitone_nat_of_succ_le fun j ↦ by
      change sylvesterTail r C (j + 1) + sylvesterTail r C (j + 2) ≤
        sylvesterTail r C j + sylvesterTail r C (j + 1)
      have := sylvesterTail_add_two_le hC j; omega
  exact fun _ _ hab ↦ hnat hab

private def sylvesterForwardDiagram {r : ℕ} {C : YoungDiagram} (hC : C.colLen 0 ≤ r) :
    YoungDiagram :=
  ofRowLensFin
    (fun i : Fin (sylvesterLen r C) ↦ sylvesterTail r C i.val + sylvesterTail r C (i.val + 1))
    (antitone_sylvesterRow hC)

private theorem rowLen_sylvesterForwardDiagram {r : ℕ} {C : YoungDiagram} (hC : C.colLen 0 ≤ r)
    (j : ℕ) :
    (sylvesterForwardDiagram hC).rowLen j =
      sylvesterTail r C j + sylvesterTail r C (j + 1) := by
  by_cases hj : j < sylvesterLen r C
  · exact rowLen_ofRowLensFin _ _ ⟨j, hj⟩
  · rw [sylvesterForwardDiagram, rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hj),
      sylvesterTail_eq_zero_of_sylvesterLen_le r C (not_lt.mp hj),
      sylvesterTail_eq_zero_of_sylvesterLen_le r C (by omega)]

private theorem colLen_zero_sylvesterForwardDiagram {r : ℕ} {C : YoungDiagram}
    (hC : C.colLen 0 ≤ r) :
    (sylvesterForwardDiagram hC).colLen 0 = sylvesterLen r C := by
  have hle : (sylvesterForwardDiagram hC).colLen 0 ≤ sylvesterLen r C :=
    colLen_zero_ofRowLensFin_le _ _
  apply le_antisymm hle
  rcases Nat.eq_zero_or_pos (sylvesterLen r C) with hm0 | hmpos
  · omega
  · have hpos : 0 < (sylvesterForwardDiagram hC).rowLen (sylvesterLen r C - 1) := by
      rw [rowLen_sylvesterForwardDiagram]; have := sylvesterTail_pred_pos r C hmpos; omega
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hpos); omega

private theorem isStrictPartition_sylvesterForwardDiagram {r : ℕ} {C : YoungDiagram}
    (hC : C.colLen 0 ≤ r) :
    (sylvesterForwardDiagram hC).IsStrictPartition := by
  rw [isStrictPartition_iff_rowLen_succ_lt]; intro j hjpos
  have hj : j < sylvesterLen r C := by
    rw [← colLen_zero_sylvesterForwardDiagram hC]
    exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hjpos)
  by_cases hj1 : j + 1 < sylvesterLen r C
  · rw [rowLen_sylvesterForwardDiagram, rowLen_sylvesterForwardDiagram,
      show j + 1 + 1 = j + 2 from rfl]
    have := sylvesterTail_add_two_lt hC hj1; omega
  · rw [rowLen_sylvesterForwardDiagram hC (j + 1),
      sylvesterTail_eq_zero_of_sylvesterLen_le r C (by omega),
      sylvesterTail_eq_zero_of_sylvesterLen_le r C (by omega)]; exact hjpos

private theorem altRowTail_sylvesterForwardDiagram {r : ℕ} {C : YoungDiagram}
    (hC : C.colLen 0 ≤ r) (j : ℕ) :
    (sylvesterForwardDiagram hC).altRowTail j = sylvesterTail r C j := by
  let N := 2 * C.durfeeLen + 1
  have hcol : (sylvesterForwardDiagram hC).colLen 0 ≤ N := by
    rw [colLen_zero_sylvesterForwardDiagram]; exact sylvesterLen_le r C
  suffices ∀ k j : ℕ, N - j ≤ k →
      (sylvesterForwardDiagram hC).altRowTail j = sylvesterTail r C j from
    this (N - j) j le_rfl
  intro k; induction k with
  | zero =>
    intro j hj; have hge : N ≤ j := by omega
    rw [altRowTail_eq_zero_of_le (hcol.trans hge),
      sylvesterTail_eq_zero_of_gt r C (by dsimp [N] at hge; omega)]
  | succ k ih =>
    intro j hj; by_cases hge : N ≤ j
    · rw [altRowTail_eq_zero_of_le (hcol.trans hge),
        sylvesterTail_eq_zero_of_gt r C (by dsimp [N] at hge; omega)]
    · have hih := ih (j + 1) (by omega)
      have h1 := (sylvesterForwardDiagram hC).rowLen_eq_altRowTail_add_succ j
      have h2 := rowLen_sylvesterForwardDiagram hC j; omega

private theorem sum_range_two_mul_sylvesterTail (r : ℕ) (C : YoungDiagram) :
    ∑ j ∈ Finset.range (2 * C.durfeeLen), sylvesterTail r C (j + 1) = C.card := by
  have hpair : ∀ d : ℕ, d ≤ C.durfeeLen →
      ∑ j ∈ Finset.range (2 * d), sylvesterTail r C (j + 1) =
        ∑ k ∈ Finset.range d,
          (sylvesterTail r C (2 * k + 1) + sylvesterTail r C (2 * k + 2)) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd; rw [show 2 * (d + 1) = 2 * d + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ, add_assoc]
  rw [hpair C.durfeeLen le_rfl, ← Fin.sum_univ_eq_sum_range,
    C.card_eq_durfeeLen_add_sum_frobArm_add_frobLeg]
  have hsum :
      ∑ k : Fin C.durfeeLen,
          (sylvesterTail r C (2 * k.val + 1) + sylvesterTail r C (2 * k.val + 2)) =
        (∑ _k : Fin C.durfeeLen, 1) + ∑ k : Fin C.durfeeLen, (C.frobArm k + C.frobLeg k) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sylvesterTail_two_mul_add_one, sylvesterTail_two_mul_add_two]; omega
  rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]

private theorem card_sylvesterForwardDiagram {r : ℕ} {C : YoungDiagram} (hC : C.colLen 0 ≤ r) :
    (sylvesterForwardDiagram hC).card = r + 2 * C.card := by
  let M := 2 * C.durfeeLen
  have hcol : (sylvesterForwardDiagram hC).colLen 0 ≤ M + 1 := by
    rw [colLen_zero_sylvesterForwardDiagram]; exact sylvesterLen_le r C
  rw [card_eq_sum_range_rowLen _ hcol,
    Finset.sum_congr rfl fun j _ ↦ rowLen_sylvesterForwardDiagram hC j,
    Finset.sum_add_distrib, Finset.sum_range_succ' _ M, Finset.sum_range_succ _ M,
    sylvesterTail_zero, sylvesterTail_eq_zero_of_gt r C (by dsimp [M]; omega),
    sum_range_two_mul_sylvesterTail]
  omega

private theorem strictAnti_fin_of_succ_lt {d : ℕ} {f : Fin d → ℕ}
    (h : ∀ k : ℕ, (hk : k + 1 < d) → f ⟨k + 1, hk⟩ < f ⟨k, Nat.lt_of_succ_lt hk⟩) :
    StrictAnti f := by
  have hstep : ∀ (u m : ℕ) (hm : u + (m + 1) < d),
      f ⟨u + (m + 1), hm⟩ < f ⟨u, by omega⟩ := by
    intro u m; induction m with
    | zero => intro hm; simpa using h u hm
    | succ m ih => intro hm; exact (h (u + m + 1) (by omega)).trans (ih (by omega))
  intro a b hab
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (show a.val < b.val from hab)
  rw [show b = ⟨a.val + (m + 1), by omega⟩ from Fin.ext (by dsimp; omega)]
  exact hstep a.val m (by omega)

private theorem strictAnti_sylvesterInvArm {μ : YoungDiagram} (hμ : μ.IsStrictPartition) :
    StrictAnti (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 1) - 1) := by
  refine strictAnti_fin_of_succ_lt fun k hk ↦ ?_; dsimp only
  have hrpos : 0 < μ.rowLen (2 * k + 1) := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
  have hrow := isStrictPartition_iff_rowLen_succ_lt.mp hμ (2 * k + 1) hrpos
  have hrec := μ.altRowTail_eq_sub_add (2 * k + 1)
  rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega] at hrec
  have htpos := (hμ.altRowTail_pos_iff (j := 2 * (k + 1) + 1)).mpr (by omega); omega

private theorem strictAnti_sylvesterInvLeg {μ : YoungDiagram} (hμ : μ.IsStrictPartition) :
    StrictAnti (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 2)) := by
  refine strictAnti_fin_of_succ_lt fun k hk ↦ ?_; dsimp only
  have hrpos : 0 < μ.rowLen (2 * k + 2) := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
  have hrow := isStrictPartition_iff_rowLen_succ_lt.mp hμ (2 * k + 2) hrpos
  have hrec := μ.altRowTail_eq_sub_add (2 * k + 2)
  rw [show 2 * k + 2 + 2 = 2 * (k + 1) + 2 by omega] at hrec; omega

private def sylvesterBackwardDiagram {μ : YoungDiagram} (hμ : μ.IsStrictPartition) :
    YoungDiagram :=
  ofFrobenius
    (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 1) - 1)
    (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 2))
    (strictAnti_sylvesterInvArm hμ)
    (strictAnti_sylvesterInvLeg hμ)

private theorem colLen_zero_sylvesterBackwardDiagram_le {μ : YoungDiagram}
    (hμ : μ.IsStrictPartition) :
    (sylvesterBackwardDiagram hμ).colLen 0 ≤ μ.altRowSum := by
  by_cases hd : 0 < μ.colLen 0 / 2
  · have hcol := colLen_ofFrobenius_of_lt
      (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 1) - 1)
      (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 2))
      (strictAnti_sylvesterInvArm hμ) (strictAnti_sylvesterInvLeg hμ) ⟨0, hd⟩
    have hrpos : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
    have hrow := isStrictPartition_iff_rowLen_succ_lt.mp hμ 0 hrpos
    rw [Nat.zero_add] at hrow
    have hrec := μ.altRowTail_eq_sub_add 0
    simp only [altRowTail_zero, Nat.zero_add] at hrec
    change (sylvesterBackwardDiagram hμ).colLen 0 = μ.altRowTail 2 + 0 + 1 at hcol; omega
  · have hbot : sylvesterBackwardDiagram hμ = ⊥ := by
      rw [← durfeeLen_eq_zero_iff, sylvesterBackwardDiagram, durfeeLen_ofFrobenius]; omega
    rw [hbot, colLen_bot]; exact Nat.zero_le _

private theorem ofFrobenius_congr_cast {l₁ l₂ : ℕ} {a₁ b₁ : Fin l₁ → ℕ} {a₂ b₂ : Fin l₂ → ℕ}
    {ha₁ : StrictAnti a₁} {hb₁ : StrictAnti b₁} {ha₂ : StrictAnti a₂} {hb₂ : StrictAnti b₂}
    (hl : l₁ = l₂) (ha : ∀ k : Fin l₁, a₁ k = a₂ (k.cast hl))
    (hb : ∀ k : Fin l₁, b₁ k = b₂ (k.cast hl)) :
    ofFrobenius a₁ b₁ ha₁ hb₁ = ofFrobenius a₂ b₂ ha₂ hb₂ := by
  subst hl; have ha' : a₁ = a₂ := funext ha; have hb' : b₁ = b₂ := funext hb; subst ha' hb'; rfl

/-- **Sylvester's diagram bijection**: pairs `(r, C)` with `C.colLen 0 ≤ r` correspond bijectively
to strict Young diagrams `μ` via Sylvester's centered-hook reading and Frobenius reconstruction. -/
def sylvesterDiagramEquiv :
    {x : ℕ × YoungDiagram // x.2.colLen 0 ≤ x.1} ≃
      {μ : YoungDiagram // μ.IsStrictPartition} where
  toFun x := ⟨sylvesterForwardDiagram x.2, isStrictPartition_sylvesterForwardDiagram x.2⟩
  invFun μ := ⟨(μ.1.altRowSum, sylvesterBackwardDiagram μ.2),
    colLen_zero_sylvesterBackwardDiagram_le μ.2⟩
  left_inv := fun ⟨⟨r, C⟩, hC⟩ ↦ by
    apply Subtype.ext; apply Prod.ext
    · dsimp only
      rw [← altRowTail_zero, altRowTail_sylvesterForwardDiagram hC 0, sylvesterTail_zero]
    · dsimp only [sylvesterBackwardDiagram]
      have hd : (sylvesterForwardDiagram hC).colLen 0 / 2 = C.durfeeLen := by
        rw [colLen_zero_sylvesterForwardDiagram, sylvesterLen_div_two]
      refine (ofFrobenius_congr_cast hd (fun k ↦ ?_) (fun k ↦ ?_)).trans
        (ofFrobenius_frobArm_frobLeg C)
      · rw [altRowTail_sylvesterForwardDiagram hC (2 * k.val + 1)]
        have ht := sylvesterTail_two_mul_add_one r C (k.cast hd)
        rw [Fin.val_cast] at ht; rw [ht, Nat.add_sub_cancel]
      · rw [altRowTail_sylvesterForwardDiagram hC (2 * k.val + 2)]
        simpa using sylvesterTail_two_mul_add_two r C (k.cast hd)
  right_inv := fun ⟨μ, hμ⟩ ↦ by
    apply Subtype.ext; refine rowLen_injective (funext fun j ↦ ?_); dsimp only
    rw [rowLen_sylvesterForwardDiagram, μ.rowLen_eq_altRowTail_add_succ j]
    suffices ∀ i : ℕ, sylvesterTail μ.altRowSum (sylvesterBackwardDiagram hμ) i = μ.altRowTail i by
      rw [this j, this (j + 1)]
    intro i; rcases i with _ | m
    · rw [sylvesterTail_zero, altRowTail_zero]
    · have hd : (sylvesterBackwardDiagram hμ).durfeeLen = μ.colLen 0 / 2 :=
        durfeeLen_ofFrobenius _ _ _ _
      by_cases hm : m / 2 < μ.colLen 0 / 2
      · rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
        · rw [show m + 1 = 2 * (m / 2) + 1 by omega,
            sylvesterTail_two_mul_add_one _ _ ⟨m / 2, hd.symm ▸ hm⟩]
          have hfa := frobArm_ofFrobenius
            (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 1) - 1)
            (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 2))
            (strictAnti_sylvesterInvArm hμ) (strictAnti_sylvesterInvLeg hμ) ⟨m / 2, hd.symm ▸ hm⟩
          change (sylvesterBackwardDiagram hμ).frobArm ⟨m / 2, hd.symm ▸ hm⟩ =
            μ.altRowTail (2 * (m / 2) + 1) - 1 at hfa
          have := (hμ.altRowTail_pos_iff (j := 2 * (m / 2) + 1)).mpr (by omega); omega
        · rw [show m + 1 = 2 * (m / 2) + 2 by omega,
            sylvesterTail_two_mul_add_two _ _ ⟨m / 2, hd.symm ▸ hm⟩]
          exact frobLeg_ofFrobenius
            (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 1) - 1)
            (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 2))
            (strictAnti_sylvesterInvArm hμ) (strictAnti_sylvesterInvLeg hμ) ⟨m / 2, hd.symm ▸ hm⟩
      · rw [sylvesterTail_eq_zero_of_gt _ _ (by rw [hd]; omega),
          altRowTail_eq_zero_of_le (by omega)]

/-- Cell-weight identity `|(sylvesterDiagramEquiv x).1| = r + 2 * |C|`. -/
@[simp, grind =]
theorem card_sylvesterDiagramEquiv (x : {x : ℕ × YoungDiagram // x.2.colLen 0 ≤ x.1}) :
    (sylvesterDiagramEquiv x).1.card = x.1.1 + 2 * x.1.2.card :=
  card_sylvesterForwardDiagram x.2

/-- Sylvester's forward diagram map sends spine height `r` to `altRowSum`. -/
@[simp, grind =]
theorem altRowSum_sylvesterDiagramEquiv (x : {x : ℕ × YoungDiagram // x.2.colLen 0 ≤ x.1}) :
    (sylvesterDiagramEquiv x).1.altRowSum = x.1.1 := by
  change (sylvesterForwardDiagram x.2).altRowSum = x.1.1
  rw [← altRowTail_zero, altRowTail_sylvesterForwardDiagram x.2 0, sylvesterTail_zero]

/-- Sylvester's forward diagram map sends `C.rowLen 0` to `altRowTail 1`. -/
@[simp, grind =]
theorem altRowTail_one_sylvesterDiagramEquiv (x : {x : ℕ × YoungDiagram // x.2.colLen 0 ≤ x.1}) :
    (sylvesterDiagramEquiv x).1.altRowTail 1 = x.1.2.rowLen 0 := by
  change (sylvesterForwardDiagram x.2).altRowTail 1 = x.1.2.rowLen 0
  rw [altRowTail_sylvesterForwardDiagram x.2 1, sylvesterTail_one]

/-- Top-row length of `sylvesterDiagramEquiv x` equals `r + C.rowLen 0`. -/
@[simp, grind =]
theorem rowLen_zero_sylvesterDiagramEquiv (x : {x : ℕ × YoungDiagram // x.2.colLen 0 ≤ x.1}) :
    (sylvesterDiagramEquiv x).1.rowLen 0 = x.1.1 + x.1.2.rowLen 0 := by
  rw [(sylvesterDiagramEquiv x).1.rowLen_eq_altRowTail_add_succ 0, altRowTail_zero,
    altRowSum_sylvesterDiagramEquiv, altRowTail_one_sylvesterDiagramEquiv]

/-- Half the row count of `sylvesterDiagramEquiv x` recovers the Durfee side length `C.durfeeLen`.
-/
@[simp, grind =]
theorem div_two_colLen_zero_sylvesterDiagramEquiv
    (x : {x : ℕ × YoungDiagram // x.2.colLen 0 ≤ x.1}) :
    (sylvesterDiagramEquiv x).1.colLen 0 / 2 = x.1.2.durfeeLen := by
  change (sylvesterForwardDiagram x.2).colLen 0 / 2 = x.1.2.durfeeLen
  rw [colLen_zero_sylvesterForwardDiagram, sylvesterLen_div_two]

/-- First component of `sylvesterDiagramEquiv.symm μ` is `μ.1.altRowSum`. -/
@[simp, grind =]
theorem fst_sylvesterDiagramEquiv_symm (μ : {μ : YoungDiagram // μ.IsStrictPartition}) :
    (sylvesterDiagramEquiv.symm μ).1.1 = μ.1.altRowSum := by
  rfl

/-- Top-row length of the second component of `sylvesterDiagramEquiv.symm μ` is `μ.1.altRowTail 1`.
-/
@[simp, grind =]
theorem rowLen_zero_snd_sylvesterDiagramEquiv_symm
    (μ : {μ : YoungDiagram // μ.IsStrictPartition}) :
    (sylvesterDiagramEquiv.symm μ).1.2.rowLen 0 = μ.1.altRowTail 1 := by
  conv_rhs => rw [← sylvesterDiagramEquiv.apply_symm_apply μ, altRowTail_one_sylvesterDiagramEquiv]

end YoungDiagram

namespace Nat.Partition

private theorem odd_rowLen_ofPartition_of_mem_odds {n : ℕ} {p : n.Partition} (hp : p ∈ odds n)
    {i : ℕ} (hi : i < (YoungDiagram.ofPartition p).colLen 0) :
    Odd ((YoungDiagram.ofPartition p).rowLen i) := by
  have hmem : (YoungDiagram.ofPartition p).rowLen i ∈ (YoungDiagram.ofPartition p).rowLens := by
    rw [YoungDiagram.rowLens, List.mem_map]; exact ⟨i, List.mem_range.mpr hi, rfl⟩
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort] at hmem
  simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact Nat.not_even_iff_odd.mp (hp _ hmem)

private theorem toPartition_mem_odds_of_forall_odd {n : ℕ} {ν : YoungDiagram} (hcard : ν.card = n)
    (hodd : ∀ i < ν.colLen 0, Odd (ν.rowLen i)) :
    ν.toPartition hcard ∈ odds n := by
  simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    YoungDiagram.toPartition_parts, Multiset.mem_coe, YoungDiagram.rowLens, List.mem_map,
    List.mem_range]
  rintro _ ⟨i, hi, rfl⟩; exact Nat.not_even_iff_odd.mpr (hodd i hi)

private theorem antitone_halfRow {n : ℕ} (p : n.Partition) :
    Antitone (fun i : Fin p.parts.card ↦ (YoungDiagram.ofPartition p).rowLen i.val / 2) :=
  fun a b hab ↦ Nat.div_le_div_right ((YoungDiagram.ofPartition p).rowLen_anti a.val b.val hab)

private theorem antitone_oddRow (r : ℕ) (C : YoungDiagram) :
    Antitone (fun i : Fin r ↦ 2 * C.rowLen i.val + 1) :=
  fun a b hab ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 2 (C.rowLen_anti a.val b.val hab)) 1

private def halfDiagramOfPartition {n : ℕ} (p : n.Partition) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin p.parts.card ↦ (YoungDiagram.ofPartition p).rowLen i.val / 2)
    (antitone_halfRow p)

private theorem rowLen_halfDiagramOfPartition_lt {n : ℕ} (p : n.Partition) {i : ℕ}
    (hi : i < p.parts.card) :
    (halfDiagramOfPartition p).rowLen i = (YoungDiagram.ofPartition p).rowLen i / 2 :=
  YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩

private theorem rowLen_halfDiagramOfPartition_ge {n : ℕ} (p : n.Partition) {i : ℕ}
    (hi : p.parts.card ≤ i) :
    (halfDiagramOfPartition p).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

private def oddDiagramOfHalf (r : ℕ) (C : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin r ↦ 2 * C.rowLen i.val + 1) (antitone_oddRow r C)

private theorem rowLen_oddDiagramOfHalf_lt (r : ℕ) (C : YoungDiagram) {i : ℕ} (hi : i < r) :
    (oddDiagramOfHalf r C).rowLen i = 2 * C.rowLen i + 1 :=
  YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩

private theorem rowLen_oddDiagramOfHalf_ge (r : ℕ) (C : YoungDiagram) {i : ℕ} (hi : r ≤ i) :
    (oddDiagramOfHalf r C).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

private theorem colLen_zero_oddDiagramOfHalf (r : ℕ) (C : YoungDiagram) :
    (oddDiagramOfHalf r C).colLen 0 = r := by
  have hle : (oddDiagramOfHalf r C).colLen 0 ≤ r := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  apply le_antisymm hle
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact Nat.zero_le _
  · have hpos : 0 < (oddDiagramOfHalf r C).rowLen (r - 1) := by
      rw [rowLen_oddDiagramOfHalf_lt r C (Nat.sub_lt hrpos Nat.one_pos)]; omega
    have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos); omega

private theorem card_oddDiagramOfHalf {r : ℕ} {C : YoungDiagram} (hC : C.colLen 0 ≤ r) :
    (oddDiagramOfHalf r C).card = r + 2 * C.card := by
  rw [oddDiagramOfHalf, YoungDiagram.card_ofRowLensFin]
  have hsum : ∑ i : Fin r, (2 * C.rowLen i.val + 1) = r + 2 * ∑ i : Fin r, C.rowLen i.val := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one, add_comm]
  rw [hsum, Fin.sum_univ_eq_sum_range, ← YoungDiagram.card_eq_sum_range_rowLen C hC]

private def oddsEquivHalfDiagram (n : ℕ) :
    {p : n.Partition // p ∈ odds n} ≃
      {x : {y : ℕ × YoungDiagram // y.2.colLen 0 ≤ y.1} // x.1.1 + 2 * x.1.2.card = n} where
  toFun p :=
    ⟨⟨(p.1.parts.card, halfDiagramOfPartition p.1),
      YoungDiagram.colLen_zero_ofRowLensFin_le _ _⟩, by
      dsimp only; rw [halfDiagramOfPartition, YoungDiagram.card_ofRowLensFin]
      have hr : (YoungDiagram.ofPartition p.1).colLen 0 = p.1.parts.card :=
        YoungDiagram.colLen_zero_ofPartition p.1
      have hsum : p.1.parts.card +
          2 * ∑ i : Fin p.1.parts.card, (YoungDiagram.ofPartition p.1).rowLen i.val / 2 =
          ∑ i : Fin p.1.parts.card, (YoungDiagram.ofPartition p.1).rowLen i.val := by
        have h1 : p.1.parts.card = ∑ _i : Fin p.1.parts.card, 1 := by simp
        nth_rw 1 [h1]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi' : i.val < (YoungDiagram.ofPartition p.1).colLen 0 := by rw [hr]; exact i.isLt
        obtain ⟨k, hk⟩ := odd_rowLen_ofPartition_of_mem_odds p.2 hi'; omega
      rw [hsum, Fin.sum_univ_eq_sum_range,
        ← YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition p.1) hr.le]
      exact YoungDiagram.card_ofPartition p.1⟩
  invFun x :=
    let hcard : (oddDiagramOfHalf x.1.1.1 x.1.1.2).card = n :=
      (card_oddDiagramOfHalf x.1.2).trans x.2
    ⟨(oddDiagramOfHalf x.1.1.1 x.1.1.2).toPartition hcard,
      toPartition_mem_odds_of_forall_odd hcard fun i hi ↦ by
        rw [colLen_zero_oddDiagramOfHalf] at hi; rw [rowLen_oddDiagramOfHalf_lt _ _ hi]
        exact ⟨_, rfl⟩⟩
  left_inv p := by
    apply Subtype.ext; apply YoungDiagram.ofPartition_injective
    dsimp only; rw [YoungDiagram.ofPartition_toPartition]
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    by_cases hi : i < p.1.parts.card
    · rw [rowLen_oddDiagramOfHalf_lt _ _ hi, rowLen_halfDiagramOfPartition_lt _ hi]
      have hi' : i < (YoungDiagram.ofPartition p.1).colLen 0 := by
        rw [YoungDiagram.colLen_zero_ofPartition]; exact hi
      obtain ⟨k, hk⟩ := odd_rowLen_ofPartition_of_mem_odds p.2 hi'; omega
    · rw [rowLen_oddDiagramOfHalf_ge _ _ (not_lt.mp hi),
        YoungDiagram.rowLen_eq_zero_of_colLen_le]
      rw [YoungDiagram.colLen_zero_ofPartition]; exact not_lt.mp hi
  right_inv x := by
    rcases x with ⟨⟨⟨r, C⟩, hC⟩, hn⟩
    apply Subtype.ext; apply Subtype.ext
    have hC' : C.colLen 0 ≤ r := hC
    have hn' : r + 2 * C.card = n := hn
    have hr_eq : ((oddDiagramOfHalf r C).toPartition
        ((card_oddDiagramOfHalf hC').trans hn')).parts.card = r := by
      rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition,
        colLen_zero_oddDiagramOfHalf]
    refine Prod.ext hr_eq (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
    change (halfDiagramOfPartition ((oddDiagramOfHalf r C).toPartition
      ((card_oddDiagramOfHalf hC').trans hn'))).rowLen i = C.rowLen i
    by_cases hi : i < r
    · rw [rowLen_halfDiagramOfPartition_lt _ (by omega), YoungDiagram.ofPartition_toPartition,
        rowLen_oddDiagramOfHalf_lt r C hi]; omega
    · rw [rowLen_halfDiagramOfPartition_ge _ (by omega),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hC'.trans (not_lt.mp hi))]

private def strictDiagramEquivDistincts (n : ℕ) :
    {μ : {ν : YoungDiagram // ν.IsStrictPartition} // μ.1.card = n} ≃
      {p : n.Partition // p ∈ distincts n} where
  toFun μ := ⟨μ.1.1.toPartition μ.2, (YoungDiagram.toPartition_mem_distincts_iff μ.2).mpr μ.1.2⟩
  invFun q := ⟨⟨YoungDiagram.ofPartition q.1,
    YoungDiagram.isStrictPartition_ofPartition_iff.mpr q.2⟩, YoungDiagram.card_ofPartition q.1⟩
  left_inv μ := Subtype.ext (Subtype.ext (YoungDiagram.ofPartition_toPartition μ.2))
  right_inv _ := Subtype.ext YoungDiagram.toPartition_ofPartition

/-- **Sylvester's constructive partition bijection** between partitions of `n` into odd parts
(`Nat.Partition.odds n`) and partitions of `n` into distinct parts (`Nat.Partition.distincts n`). -/
def sylvesterEquiv (n : ℕ) :
    {p : n.Partition // p ∈ odds n} ≃ {p : n.Partition // p ∈ distincts n} :=
  (oddsEquivHalfDiagram n).trans <|
    (Equiv.subtypeEquiv YoungDiagram.sylvesterDiagramEquiv fun x ↦ by
      rw [YoungDiagram.card_sylvesterDiagramEquiv]).trans
      (strictDiagramEquivDistincts n)

private theorem ofPartition_sylvesterEquiv {n : ℕ} (p : {p : n.Partition // p ∈ odds n}) :
    YoungDiagram.ofPartition ((sylvesterEquiv n p) : n.Partition) =
      (YoungDiagram.sylvesterDiagramEquiv (oddsEquivHalfDiagram n p).1).1 := by
  dsimp only [sylvesterEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    strictDiagramEquivDistincts, Equiv.coe_fn_mk]
  exact YoungDiagram.ofPartition_toPartition _

private theorem ofPartition_sylvesterEquiv_symm {n : ℕ}
    (q : {p : n.Partition // p ∈ distincts n}) :
    YoungDiagram.ofPartition (((sylvesterEquiv n).symm q) : n.Partition) =
      oddDiagramOfHalf q.1.altSum
        (YoungDiagram.sylvesterDiagramEquiv.symm
          ⟨YoungDiagram.ofPartition q.1,
            YoungDiagram.isStrictPartition_ofPartition_iff.mpr q.2⟩).1.2 := by
  dsimp only [sylvesterEquiv, Equiv.symm_trans_apply, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply, strictDiagramEquivDistincts, oddsEquivHalfDiagram,
    Equiv.coe_fn_symm_mk]
  exact YoungDiagram.ofPartition_toPartition _

/-! ### Section 4: Exact Sylvester Statistics, Largest-Part Bounds, and Concrete Witnesses -/

/-- Under Sylvester's forward bijection `ψ`, the alternating part sum `γ(ψ(p))` equals the number
of parts of `p`. -/
@[simp, grind =]
theorem altSum_sylvesterEquiv {n : ℕ} (p : {p : n.Partition // p ∈ odds n}) :
    ((sylvesterEquiv n p) : n.Partition).altSum = p.1.parts.card := by
  rw [altSum_def, ofPartition_sylvesterEquiv, YoungDiagram.altRowSum_sylvesterDiagramEquiv]; rfl

/-- Under Sylvester's inverse bijection `σ = ψ⁻¹`, the number of parts of `σ(q)` equals the
alternating part sum `γ(q)`. -/
@[simp, grind =]
theorem card_parts_sylvesterEquiv_symm {n : ℕ} (q : {p : n.Partition // p ∈ distincts n}) :
    (((sylvesterEquiv n).symm q) : n.Partition).parts.card = q.1.altSum := by
  rw [← altSum_sylvesterEquiv ((sylvesterEquiv n).symm q), (sylvesterEquiv n).apply_symm_apply]

/-- Under Sylvester's forward bijection `ψ`, the largest part of `ψ(p)` equals
`p.1.parts.card + p.1.largestPart / 2` for every `n : ℕ`. -/
@[simp, grind =]
theorem largestPart_sylvesterEquiv {n : ℕ} (p : {p : n.Partition // p ∈ odds n}) :
    ((sylvesterEquiv n p) : n.Partition).largestPart =
      p.1.parts.card + p.1.largestPart / 2 := by
  rw [largestPart_eq_rowLen_zero, ofPartition_sylvesterEquiv,
    YoungDiagram.rowLen_zero_sylvesterDiagramEquiv, largestPart_eq_rowLen_zero]
  change p.1.parts.card + (halfDiagramOfPartition p.1).rowLen 0 =
    p.1.parts.card + (YoungDiagram.ofPartition p.1).rowLen 0 / 2
  rcases Nat.eq_zero_or_pos p.1.parts.card with hr0 | hrpos
  · have hcol : (YoungDiagram.ofPartition p.1).colLen 0 = 0 := by
      rw [YoungDiagram.colLen_zero_ofPartition]; exact hr0
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hcol.le,
      rowLen_halfDiagramOfPartition_ge _ hr0.le]
  · rw [rowLen_halfDiagramOfPartition_lt _ hrpos]

/-- Exact largest-part formula for Sylvester's inverse bijection `σ = ψ⁻¹` on nonempty distinct
partitions (`0 < n`): `l(σ(q)) = 2 * (l(q) - γ(q)) + 1`. -/
theorem largestPart_sylvesterEquiv_symm {n : ℕ} (hn : 0 < n)
    (q : {p : n.Partition // p ∈ distincts n}) :
    (((sylvesterEquiv n).symm q) : n.Partition).largestPart =
      2 * (q.1.largestPart - q.1.altSum) + 1 := by
  set p := (sylvesterEquiv n).symm q
  have hl : q.1.largestPart = q.1.altSum + p.1.largestPart / 2 := by
    have h1 := largestPart_sylvesterEquiv p
    have h2 : ((sylvesterEquiv n p) : n.Partition) = q.1 :=
      congrArg Subtype.val ((sylvesterEquiv n).apply_symm_apply q)
    rw [h2, card_parts_sylvesterEquiv_symm] at h1; exact h1
  have hmem : p.1.largestPart ∈ p.1.parts := largestPart_mem_parts hn p.1
  have hp_odd : Odd p.1.largestPart := by
    have hp2 := p.2
    simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    exact Nat.not_even_iff_odd.mp (hp2 _ hmem)
  obtain ⟨k, hk⟩ := hp_odd; omega

/-- For `0 < n` and any distinct partition `q ∈ distincts n`, Sylvester's inverse satisfies
`l(σ(q)) ≤ 2 * l(q) - 1`. -/
theorem largestPart_sylvesterEquiv_symm_le {n : ℕ} (hn : 0 < n)
    (q : {p : n.Partition // p ∈ distincts n}) :
    (((sylvesterEquiv n).symm q) : n.Partition).largestPart ≤ 2 * q.1.largestPart - 1 := by
  rw [largestPart_sylvesterEquiv_symm hn q]
  have := (altSum_pos_iff_of_mem_distincts q.2).mpr hn
  have := q.1.altSum_le_largestPart; omega

/-- Universal bounded largest-part inequality for Sylvester's inverse `σ = ψ⁻¹` across all `n : ℕ`
(including `n = 0`): if `1 ≤ L` and `q.1.largestPart ≤ L`, then `l(σ(q)) ≤ 2 * L - 1`. -/
theorem largestPart_sylvesterEquiv_symm_le_of_le {n L : ℕ}
    {q : {p : n.Partition // p ∈ distincts n}} (hL : 1 ≤ L) (hq : q.1.largestPart ≤ L) :
    (((sylvesterEquiv n).symm q) : n.Partition).largestPart ≤ 2 * L - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [largestPart_zero]; omega
  · exact (largestPart_sylvesterEquiv_symm_le hn q).trans (by omega)

/-- Explicit top-rows formula for Sylvester's inverse `σ(q)` above the half-diagram Durfee square:
for `k < q.1.parts.card / 2`, row `k` has length
`2 * ((ofPartition q.1).altRowTail (2 * k + 1) + k) + 1`. -/
theorem rowLen_ofPartition_sylvesterEquiv_symm_of_lt {n : ℕ}
    (q : {p : n.Partition // p ∈ distincts n}) {k : ℕ} (hk : k < q.1.parts.card / 2) :
    (YoungDiagram.ofPartition (((sylvesterEquiv n).symm q) : n.Partition)).rowLen k =
      2 * ((YoungDiagram.ofPartition q.1).altRowTail (2 * k + 1) + k) + 1 := by
  let μ := YoungDiagram.ofPartition q.1
  have hstrict : μ.IsStrictPartition := YoungDiagram.isStrictPartition_ofPartition_iff.mpr q.2
  have hk' : k < μ.colLen 0 / 2 := by rw [YoungDiagram.colLen_zero_ofPartition]; exact hk
  let C := YoungDiagram.sylvesterBackwardDiagram hstrict
  have hC := YoungDiagram.colLen_zero_sylvesterBackwardDiagram_le hstrict
  have hdurf : C.durfeeLen = μ.colLen 0 / 2 := YoungDiagram.durfeeLen_ofFrobenius _ _ _ _
  have hkr : k < q.1.altSum := (hdurf ▸ hk').trans_le (C.durfeeLen_le_colLen_zero.trans hC)
  rw [ofPartition_sylvesterEquiv_symm, rowLen_oddDiagramOfHalf_lt _ _ hkr]
  have hrow := YoungDiagram.rowLen_ofFrobenius_of_lt
    (fun i : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * i.val + 1) - 1)
    (fun i : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * i.val + 2))
    (YoungDiagram.strictAnti_sylvesterInvArm hstrict)
    (YoungDiagram.strictAnti_sylvesterInvLeg hstrict) ⟨k, hk'⟩
  change C.rowLen k = μ.altRowTail (2 * k + 1) - 1 + k + 1 at hrow
  have := (hstrict.altRowTail_pos_iff (j := 2 * k + 1)).mpr (by omega)
  change 2 * C.rowLen k + 1 = 2 * (μ.altRowTail (2 * k + 1) + k) + 1; omega

/-- Column-height threshold characterization for Sylvester's inverse `σ(q)`: for
`j < q.1.parts.card / 2` and any row index `i`, row `i` of `σ(q)` has length at least `2 * j + 3`
if and only if `i < (ofPartition q.1).altRowTail (2 * j + 2) + j + 1`. -/
theorem two_mul_add_three_le_rowLen_ofPartition_sylvesterEquiv_symm_iff {n : ℕ}
    (q : {p : n.Partition // p ∈ distincts n}) {j : ℕ} (hj : j < q.1.parts.card / 2) (i : ℕ) :
    2 * j + 3 ≤
        (YoungDiagram.ofPartition (((sylvesterEquiv n).symm q) : n.Partition)).rowLen i ↔
      i < (YoungDiagram.ofPartition q.1).altRowTail (2 * j + 2) + j + 1 := by
  let μ := YoungDiagram.ofPartition q.1
  have hstrict : μ.IsStrictPartition := YoungDiagram.isStrictPartition_ofPartition_iff.mpr q.2
  have hj' : j < μ.colLen 0 / 2 := by rw [YoungDiagram.colLen_zero_ofPartition]; exact hj
  let C := YoungDiagram.sylvesterBackwardDiagram hstrict
  have hC := YoungDiagram.colLen_zero_sylvesterBackwardDiagram_le hstrict
  have hcol := YoungDiagram.colLen_ofFrobenius_of_lt
    (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 1) - 1)
    (fun k : Fin (μ.colLen 0 / 2) ↦ μ.altRowTail (2 * k.val + 2))
    (YoungDiagram.strictAnti_sylvesterInvArm hstrict)
    (YoungDiagram.strictAnti_sylvesterInvLeg hstrict) ⟨j, hj'⟩
  change C.colLen j = μ.altRowTail (2 * j + 2) + j + 1 at hcol
  rw [ofPartition_sylvesterEquiv_symm, ← hcol]
  by_cases hi : i < q.1.altSum
  · rw [rowLen_oddDiagramOfHalf_lt _ _ hi]
    change 2 * j + 3 ≤ 2 * C.rowLen i + 1 ↔ i < C.colLen j
    rw [show (2 * j + 3 ≤ 2 * C.rowLen i + 1) ↔ j < C.rowLen i by omega,
      ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
  · rw [rowLen_oddDiagramOfHalf_ge _ _ (not_lt.mp hi)]
    have hle : C.colLen j ≤ i := (C.colLen_anti 0 j j.zero_le).trans (hC.trans (not_lt.mp hi))
    omega

private theorem altRowTail_of_sorted_parts {n : ℕ} {p : n.Partition} {l : List ℕ}
    (hp : p.parts = l) (hl : l.Pairwise (· ≥ ·)) (j : ℕ) :
    (YoungDiagram.ofPartition p).altRowTail j =
      ∑ k ∈ Finset.range ((l.length - j + 1) / 2),
        (l.getD (j + 2 * k) 0 - l.getD (j + 2 * k + 1) 0) := by
  have hsort : p.parts.sort (· ≥ ·) = l := by
    rw [hp, Multiset.coe_sort]; exact List.mergeSort_eq_self _ hl
  have hcol : (YoungDiagram.ofPartition p).colLen 0 = l.length := by
    rw [YoungDiagram.colLen_zero_ofPartition, hp, Multiset.coe_card]
  rw [YoungDiagram.altRowTail_def, hcol]
  simp only [YoungDiagram.rowLen_ofPartition, hsort]

private theorem partition_eq_of_colLen_and_rowLen {n r : ℕ} {p q : n.Partition}
    (hp : (YoungDiagram.ofPartition p).colLen 0 = r)
    (hq : (YoungDiagram.ofPartition q).colLen 0 = r)
    (hrow : ∀ i < r, (YoungDiagram.ofPartition p).rowLen i =
      (YoungDiagram.ofPartition q).rowLen i) :
    p = q := by
  apply YoungDiagram.ofPartition_injective
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < r
  · exact hrow i hi
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hp.le.trans (not_lt.mp hi)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hq.le.trans (not_lt.mp hi))]

/-- Concrete witnesses for Sylvester's bijection and alternating part sums:
1. `π_o = (7, 5, 3, 3) ↔ π_d = (7, 6, 4, 1)` in `Partition 18` with `γ(π_d) = 4`;
2. `σ((6, 5)) = (11)` in `Partition 11`;
3. `σ((6, 5, 1)) = (9, 3)` in `Partition 12`. -/
theorem sylvester_witnesses :
    let πo : (18 : ℕ).Partition := ofSums 18 [7, 5, 3, 3] (by decide)
    let πd : (18 : ℕ).Partition := ofSums 18 [7, 6, 4, 1] (by decide)
    let q₁ : (11 : ℕ).Partition := ofSums 11 [6, 5] (by decide)
    let q₂ : (12 : ℕ).Partition := ofSums 12 [6, 5, 1] (by decide)
    let p₂ : (12 : ℕ).Partition := ofSums 12 [9, 3] (by decide)
    ∃ (hπo : πo ∈ odds 18) (hπd : πd ∈ distincts 18)
      (hq₁ : q₁ ∈ distincts 11) (hq₂ : q₂ ∈ distincts 12),
      πd.altSum = 4 ∧
      ((sylvesterEquiv 18 ⟨πo, hπo⟩) : (18 : ℕ).Partition) = πd ∧
      (((sylvesterEquiv 18).symm ⟨πd, hπd⟩) : (18 : ℕ).Partition) = πo ∧
      (((sylvesterEquiv 11).symm ⟨q₁, hq₁⟩) : (11 : ℕ).Partition) = indiscrete 11 ∧
      (((sylvesterEquiv 12).symm ⟨q₂, hq₂⟩) : (12 : ℕ).Partition) = p₂ := by
  let πo : (18 : ℕ).Partition := ofSums 18 [7, 5, 3, 3] (by decide)
  let πd : (18 : ℕ).Partition := ofSums 18 [7, 6, 4, 1] (by decide)
  let q₁ : (11 : ℕ).Partition := ofSums 11 [6, 5] (by decide)
  let q₂ : (12 : ℕ).Partition := ofSums 12 [6, 5, 1] (by decide)
  let p₂ : (12 : ℕ).Partition := ofSums 12 [9, 3] (by decide)
  have hπo_p : πo.parts = ([7, 5, 3, 3] : List ℕ) := by decide
  have hπd_p : πd.parts = ([7, 6, 4, 1] : List ℕ) := by decide
  have hq₁_p : q₁.parts = ([6, 5] : List ℕ) := by decide
  have hq₂_p : q₂.parts = ([6, 5, 1] : List ℕ) := by decide
  have hp₂_p : p₂.parts = ([9, 3] : List ℕ) := by decide
  have hπo : πo ∈ odds 18 := by
    simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and, hπo_p]; decide
  have hπd : πd ∈ distincts 18 := by
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and, hπd_p,
      Multiset.coe_nodup]; decide
  have hq₁ : q₁ ∈ distincts 11 := by
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and, hq₁_p,
      Multiset.coe_nodup]; decide
  have hq₂ : q₂ ∈ distincts 12 := by
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and, hq₂_p,
      Multiset.coe_nodup]; decide
  have hπo_sort : πo.parts.sort (· ≥ ·) = [7, 5, 3, 3] := by
    rw [hπo_p, Multiset.coe_sort]; exact List.mergeSort_eq_self _ (by decide)
  have hp₂_sort : p₂.parts.sort (· ≥ ·) = [9, 3] := by
    rw [hp₂_p, Multiset.coe_sort]; exact List.mergeSort_eq_self _ (by decide)
  have hπd_alt : πd.altSum = 4 := by
    rw [altSum_def, ← YoungDiagram.altRowTail_zero, altRowTail_of_sorted_parts hπd_p (by decide)]
    decide
  have hsymm_18 : (((sylvesterEquiv 18).symm ⟨πd, hπd⟩) : (18 : ℕ).Partition) = πo := by
    set s := (((sylvesterEquiv 18).symm ⟨πd, hπd⟩) : (18 : ℕ).Partition)
    have hs_col : (YoungDiagram.ofPartition s).colLen 0 = 4 := by
      rw [YoungDiagram.colLen_zero_ofPartition, card_parts_sylvesterEquiv_symm, hπd_alt]
    have hπo_col : (YoungDiagram.ofPartition πo).colLen 0 = 4 := by
      rw [YoungDiagram.colLen_zero_ofPartition, hπo_p]; decide
    have hcard_πd : πd.parts.card = 4 := by rw [hπd_p]; decide
    have hr0 := rowLen_ofPartition_sylvesterEquiv_symm_of_lt ⟨πd, hπd⟩
      (k := 0) (by rw [hcard_πd]; decide)
    have hr1 := rowLen_ofPartition_sylvesterEquiv_symm_of_lt ⟨πd, hπd⟩
      (k := 1) (by rw [hcard_πd]; decide)
    have ht1 : (YoungDiagram.ofPartition πd).altRowTail 1 = 3 := by
      rw [altRowTail_of_sorted_parts hπd_p (by decide)]; decide
    have ht2 : (YoungDiagram.ofPartition πd).altRowTail 2 = 3 := by
      rw [altRowTail_of_sorted_parts hπd_p (by decide)]; decide
    have ht3 : (YoungDiagram.ofPartition πd).altRowTail 3 = 1 := by
      rw [altRowTail_of_sorted_parts hπd_p (by decide)]; decide
    change (YoungDiagram.ofPartition s).rowLen 0 = _ at hr0
    change (YoungDiagram.ofPartition s).rowLen 1 = _ at hr1
    rw [ht1] at hr0; rw [ht3] at hr1
    have hge3 : 3 ≤ (YoungDiagram.ofPartition s).rowLen 3 := by
      have hiff := two_mul_add_three_le_rowLen_ofPartition_sylvesterEquiv_symm_iff
        ⟨πd, hπd⟩ (j := 0) (by rw [hcard_πd]; decide) 3
      change 2 * 0 + 3 ≤ (YoungDiagram.ofPartition s).rowLen 3 ↔
        3 < (YoungDiagram.ofPartition πd).altRowTail 2 + 0 + 1 at hiff
      rw [ht2] at hiff; exact hiff.mpr (by omega)
    have hle23 := (YoungDiagram.ofPartition s).rowLen_anti 2 3 (by omega)
    have hsum_s : ∑ i ∈ Finset.range 4, (YoungDiagram.ofPartition s).rowLen i = 18 := by
      rw [← YoungDiagram.card_eq_sum_range_rowLen _ hs_col.le, YoungDiagram.card_ofPartition]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum_s
    have hr2 : (YoungDiagram.ofPartition s).rowLen 2 = 3 := by omega
    have hr3 : (YoungDiagram.ofPartition s).rowLen 3 = 3 := by omega
    refine partition_eq_of_colLen_and_rowLen hs_col hπo_col fun i hi ↦ ?_
    rw [YoungDiagram.rowLen_ofPartition πo, hπo_sort]
    rcases i with _ | _ | _ | _ | i
    · exact hr0
    · exact hr1
    · exact hr2
    · exact hr3
    · omega
  have hfwd_18 : ((sylvesterEquiv 18 ⟨πo, hπo⟩) : (18 : ℕ).Partition) = πd := by
    have hsub : (sylvesterEquiv 18).symm ⟨πd, hπd⟩ = ⟨πo, hπo⟩ := Subtype.ext hsymm_18
    exact congrArg Subtype.val ((sylvesterEquiv 18).symm_apply_eq.mp hsub).symm
  have hsymm_11 : (((sylvesterEquiv 11).symm ⟨q₁, hq₁⟩) : (11 : ℕ).Partition) = indiscrete 11 := by
    set s₁ := (((sylvesterEquiv 11).symm ⟨q₁, hq₁⟩) : (11 : ℕ).Partition)
    have hq₁_alt : q₁.altSum = 1 := by
      rw [altSum_def, ← YoungDiagram.altRowTail_zero,
        altRowTail_of_sorted_parts hq₁_p (by decide)]; decide
    have hs₁_col : (YoungDiagram.ofPartition s₁).colLen 0 = 1 := by
      rw [YoungDiagram.colLen_zero_ofPartition, card_parts_sylvesterEquiv_symm, hq₁_alt]
    have hind_col : (YoungDiagram.ofPartition (indiscrete 11)).colLen 0 = 1 := by
      rw [YoungDiagram.colLen_zero_ofPartition, indiscrete_parts (by omega)]; simp
    have hs₁_sum : ∑ i ∈ Finset.range 1, (YoungDiagram.ofPartition s₁).rowLen i = 11 := by
      rw [← YoungDiagram.card_eq_sum_range_rowLen _ hs₁_col.le, YoungDiagram.card_ofPartition]
    simp only [Finset.sum_range_one] at hs₁_sum
    refine partition_eq_of_colLen_and_rowLen hs₁_col hind_col fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [hs₁_sum, ← largestPart_eq_rowLen_zero, largestPart_indiscrete]
  have hsymm_12 : (((sylvesterEquiv 12).symm ⟨q₂, hq₂⟩) : (12 : ℕ).Partition) = p₂ := by
    set s₂ := (((sylvesterEquiv 12).symm ⟨q₂, hq₂⟩) : (12 : ℕ).Partition)
    have hq₂_alt : q₂.altSum = 2 := by
      rw [altSum_def, ← YoungDiagram.altRowTail_zero,
        altRowTail_of_sorted_parts hq₂_p (by decide)]; decide
    have hq₂_max : q₂.largestPart = 6 := by
      rw [largestPart_eq_iff (by omega), hq₂_p]; decide
    have hs₂_col : (YoungDiagram.ofPartition s₂).colLen 0 = 2 := by
      rw [YoungDiagram.colLen_zero_ofPartition, card_parts_sylvesterEquiv_symm, hq₂_alt]
    have hp₂_col : (YoungDiagram.ofPartition p₂).colLen 0 = 2 := by
      rw [YoungDiagram.colLen_zero_ofPartition, hp₂_p]; decide
    have hs₂_r0 : (YoungDiagram.ofPartition s₂).rowLen 0 = 9 := by
      rw [← largestPart_eq_rowLen_zero, largestPart_sylvesterEquiv_symm (by omega) ⟨q₂, hq₂⟩,
        hq₂_max, hq₂_alt]
    have hs₂_sum : ∑ i ∈ Finset.range 2, (YoungDiagram.ofPartition s₂).rowLen i = 12 := by
      rw [← YoungDiagram.card_eq_sum_range_rowLen _ hs₂_col.le, YoungDiagram.card_ofPartition]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs₂_sum
    have hs₂_r1 : (YoungDiagram.ofPartition s₂).rowLen 1 = 3 := by omega
    refine partition_eq_of_colLen_and_rowLen hs₂_col hp₂_col fun i hi ↦ ?_
    rw [YoungDiagram.rowLen_ofPartition p₂, hp₂_sort]
    rcases i with _ | _ | i
    · exact hs₂_r0
    · exact hs₂_r1
    · omega
  exact ⟨hπo, hπd, hq₁, hq₂, hπd_alt, hfwd_18, hsymm_18, hsymm_11, hsymm_12⟩

end Nat.Partition

end
