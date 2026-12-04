module

public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.ShiftedPlanePartition

/-!
# Bar-Core Partitions, Core Shifted Young Diagrams, and Doubled Distinct Cores

This module develops shifted hook lengths, bar lengths of strict partitions, bar-core partitions,
$s$-core shifted Young diagrams ($s$-CSYDs), and doubled distinct $s$-core partitions:

1. **Shifted hook lengths and $s$-CSYDs**: `ShiftedYoungDiagram.shiftedHookLength`,
   `ShiftedYoungDiagram.rowShiftedHooks`, `ShiftedYoungDiagram.shiftedHookSet`, and the CSYD
   predicates `ShiftedYoungDiagram.IsCSYD`, `ShiftedYoungDiagram.IsPairCSYD`, and
   `ShiftedYoungDiagram.IsMultiCSYD`.
2. **Doubled distinct partitions**: `ShiftedYoungDiagram.doubled` constructs the doubled distinct
   Young diagram $\lambda\lambda$ of a shifted diagram via `YoungDiagram.ofFrobenius`, alongside
   `YoungDiagram.IsDoubledDistinct`, `YoungDiagram.equivDoubledDistinct`, cell-size identity
   $|\lambda\lambda| = 2|\lambda|$, and an exact hook-set decomposition.
3. **Bar lengths, bar-core characterization, and CSYD / doubled-distinct bridges**:
   `YoungDiagram.barLengthsAt` and `YoungDiagram.IsBarCore` formalize bar lengths and
   $\overline{s}$-cores, proving the row bar-hook identity (`ShiftedYoungDiagram.barLengthsAt_eq`),
   the Wang--Yang characterization (`YoungDiagram.isBarCore_iff_wangYang`), and characterizations of
   doubled distinct $s$-cores (`ShiftedYoungDiagram.isCore_doubled_iff`) and $s$-CSYDs
   (`ShiftedYoungDiagram.isCSYD_iff_isBarCore`), together with concrete benchmark witnesses.

## Main declarations

- `ShiftedYoungDiagram.shiftedHookLength`, `ShiftedYoungDiagram.shiftedHookSet`,
  `ShiftedYoungDiagram.IsCSYD`, `ShiftedYoungDiagram.IsPairCSYD`,
  `ShiftedYoungDiagram.IsMultiCSYD`.
- `ShiftedYoungDiagram.doubled`, `YoungDiagram.IsDoubledDistinct`,
  `YoungDiagram.equivDoubledDistinct`, `ShiftedYoungDiagram.card_doubled`,
  `ShiftedYoungDiagram.shiftedHookSet_union_diag_eq_doubled`.
- `YoungDiagram.barLengthsAt`, `YoungDiagram.IsBarCore`, `YoungDiagram.IsPairBarCore`,
  `YoungDiagram.IsMultiBarCore`, `Nat.Partition.IsBarCore`, `Nat.Partition.IsCSYD`,
  `Nat.Partition.IsDoubledDistinct`.
- `ShiftedYoungDiagram.barLengthsAt_eq`, `YoungDiagram.isBarCore_iff_wangYang`,
  `ShiftedYoungDiagram.isCore_doubled_iff`, `ShiftedYoungDiagram.isCSYD_iff_isBarCore`.
-/

public section

open scoped Finset

namespace ShiftedYoungDiagram

/-! ### Shifted hook lengths and core shifted Young diagrams -/

/-- The **shifted hook length** $h^*_{i,j}(S)$ of a box `(i, j)` in a shifted Young diagram `S`,
equal to the number of boxes to its right in row `i` (including itself), below it in column `j`,
plus all boxes in row `j + 1`; totalized to `0` outside `S`. -/
def shiftedHookLength (S : ShiftedYoungDiagram) (c : ℕ × ℕ) : ℕ :=
  if c ∈ S then (c.1 + S.rowLen c.1 - c.2) + (S.colLen c.2 - (c.1 + 1)) + S.rowLen (c.2 + 1)
  else 0

/-- Definitional formula for `ShiftedYoungDiagram.shiftedHookLength`. -/
theorem shiftedHookLength_def (S : ShiftedYoungDiagram) (c : ℕ × ℕ) :
    S.shiftedHookLength c =
      if c ∈ S then (c.1 + S.rowLen c.1 - c.2) + (S.colLen c.2 - (c.1 + 1)) + S.rowLen (c.2 + 1)
      else 0 := (rfl)

/-- Outside `S`, `ShiftedYoungDiagram.shiftedHookLength` equals `0`. -/
@[simp, grind =]
theorem shiftedHookLength_eq_zero_of_notMem {S : ShiftedYoungDiagram} {c : ℕ × ℕ} (hc : c ∉ S) :
    S.shiftedHookLength c = 0 := by
  rw [shiftedHookLength_def, ite_eq_right hc]

/-- For every cell `c ∈ S`, `S.shiftedHookLength c` is strictly positive. -/
theorem shiftedHookLength_pos {S : ShiftedYoungDiagram} {c : ℕ × ℕ} (hc : c ∈ S) :
    0 < S.shiftedHookLength c := by
  rw [shiftedHookLength_def, ite_eq_left hc]
  have hmem := mem_iff_lt_add_rowLen.mp hc
  omega

/-- For `j < S.numRows`, column `j` of `S` has length `j + 1`. -/
theorem colLen_of_lt_numRows {S : ShiftedYoungDiagram} {j : ℕ} (hj : j < S.numRows) :
    S.colLen j = j + 1 := by
  have hdiag : (j, j) ∈ S := diag_mem_iff_lt_numRows.mpr hj
  have hle : j + 1 ≤ S.colLen j := mem_iff_lt_colLen.mp hdiag
  exact le_antisymm (S.colLen_le_succ j) hle

/-- Whenever `(i, j) ∈ S` and `j + 1 < S.numRows`, `S.shiftedHookLength (i, j)` simplifies to
`S.rowLen i + S.rowLen (j + 1)`. -/
theorem shiftedHookLength_eq_add_of_lt_numRows {S : ShiftedYoungDiagram} {i j : ℕ}
    (hc : (i, j) ∈ S) (hj : j + 1 < S.numRows) :
    S.shiftedHookLength (i, j) = S.rowLen i + S.rowLen (j + 1) := by
  have hij := mem_iff_lt_add_rowLen.mp hc
  have hcol : S.colLen j = j + 1 := colLen_of_lt_numRows (Nat.lt_of_succ_lt hj)
  rw [shiftedHookLength_def, ite_eq_left hc]
  dsimp only
  rw [hcol]
  omega

/-- On the diagonal `(i, i) ∈ S`, `S.shiftedHookLength (i, i)` equals
`S.rowLen i + S.rowLen (i + 1)`. -/
theorem shiftedHookLength_diag {S : ShiftedYoungDiagram} {i : ℕ} (hi : (i, i) ∈ S) :
    S.shiftedHookLength (i, i) = S.rowLen i + S.rowLen (i + 1) := by
  have hcol : S.colLen i = i + 1 := colLen_of_lt_numRows (diag_mem_iff_lt_numRows.mp hi)
  have hmem := mem_iff_lt_add_rowLen.mp hi
  rw [shiftedHookLength_def, ite_eq_left hi]
  dsimp only
  rw [hcol]
  omega

/-- Finite set of shifted hook lengths occurring in row `i` of `S`. -/
def rowShiftedHooks (S : ShiftedYoungDiagram) (i : ℕ) : Finset ℕ :=
  (S.cells.filter fun c ↦ c.1 = i).image S.shiftedHookLength

/-- Definitional formula for `ShiftedYoungDiagram.rowShiftedHooks`. -/
theorem rowShiftedHooks_def (S : ShiftedYoungDiagram) (i : ℕ) :
    S.rowShiftedHooks i = (S.cells.filter fun c ↦ c.1 = i).image S.shiftedHookLength := (rfl)

/-- Membership characterization for `ShiftedYoungDiagram.rowShiftedHooks`. -/
@[simp, grind =]
theorem mem_rowShiftedHooks_iff {S : ShiftedYoungDiagram} {i h : ℕ} :
    h ∈ S.rowShiftedHooks i ↔ ∃ j : ℕ, (i, j) ∈ S ∧ S.shiftedHookLength (i, j) = h := by
  rw [rowShiftedHooks_def, Finset.mem_image]
  refine ⟨fun ⟨⟨r, j⟩, hmem, hh⟩ ↦ ?_, fun ⟨j, hj, hh⟩ ↦ ?_⟩
  · simp only [Finset.mem_filter, mem_cells] at hmem
    rcases hmem with ⟨hc, rfl⟩
    exact ⟨j, hc, hh⟩
  · exact ⟨(i, j), Finset.mem_filter.mpr ⟨mem_cells.mpr hj, rfl⟩, hh⟩

/-- Finite set of all shifted hook lengths of boxes in `S`. -/
def shiftedHookSet (S : ShiftedYoungDiagram) : Finset ℕ :=
  S.cells.image S.shiftedHookLength

/-- Definitional formula for `ShiftedYoungDiagram.shiftedHookSet`. -/
theorem shiftedHookSet_def (S : ShiftedYoungDiagram) :
    S.shiftedHookSet = S.cells.image S.shiftedHookLength := (rfl)

/-- Membership characterization for `ShiftedYoungDiagram.shiftedHookSet`. -/
@[simp, grind =]
theorem mem_shiftedHookSet_iff {S : ShiftedYoungDiagram} {h : ℕ} :
    h ∈ S.shiftedHookSet ↔ ∃ c ∈ S, S.shiftedHookLength c = h := by
  rw [shiftedHookSet_def, Finset.mem_image]
  simp [mem_cells]

/-- Every shifted hook length in `S.shiftedHookSet` is strictly positive. -/
theorem pos_of_mem_shiftedHookSet {S : ShiftedYoungDiagram} {h : ℕ} (hh : h ∈ S.shiftedHookSet) :
    0 < h := by
  obtain ⟨c, hc, rfl⟩ := mem_shiftedHookSet_iff.mp hh
  exact shiftedHookLength_pos hc

/-- A shifted Young diagram `S` is an **$s$-core shifted Young diagram** ($s$-CSYD) if no shifted
hook length of `S` is divisible by `s`. -/
def IsCSYD (s : ℕ) (S : ShiftedYoungDiagram) : Prop :=
  ∀ c ∈ S, ¬ (s ∣ S.shiftedHookLength c)

/-- Definitional characterization of `ShiftedYoungDiagram.IsCSYD`. -/
@[simp, grind =]
theorem isCSYD_iff {s : ℕ} {S : ShiftedYoungDiagram} :
    S.IsCSYD s ↔ ∀ c ∈ S, ¬ (s ∣ S.shiftedHookLength c) := Iff.rfl

/-- Constructive decidability of `ShiftedYoungDiagram.IsCSYD`. -/
instance instDecidableIsCSYD (s : ℕ) (S : ShiftedYoungDiagram) : Decidable (S.IsCSYD s) :=
  decidable_of_iff (∀ c ∈ S.cells, ¬ (s ∣ S.shiftedHookLength c)) (by simp [IsCSYD])

/-- A shifted Young diagram `S` is an **$(s, t)$-CSYD** if it is simultaneously an $s$-CSYD and a
$t$-CSYD. -/
def IsPairCSYD (s t : ℕ) (S : ShiftedYoungDiagram) : Prop :=
  S.IsCSYD s ∧ S.IsCSYD t

/-- Defining characterization of `ShiftedYoungDiagram.IsPairCSYD`. -/
@[simp, grind =]
theorem isPairCSYD_iff {s t : ℕ} {S : ShiftedYoungDiagram} :
    S.IsPairCSYD s t ↔ S.IsCSYD s ∧ S.IsCSYD t := Iff.rfl

/-- Constructive decidability of `ShiftedYoungDiagram.IsPairCSYD`. -/
instance instDecidableIsPairCSYD (s t : ℕ) (S : ShiftedYoungDiagram) :
    Decidable (S.IsPairCSYD s t) :=
  decidable_of_iff (S.IsCSYD s ∧ S.IsCSYD t) isPairCSYD_iff.symm

/-- A shifted Young diagram `S` is a **simultaneous $A$-CSYD** if it is an $s$-CSYD for every
$s \in A$. -/
def IsMultiCSYD (A : Set ℕ) (S : ShiftedYoungDiagram) : Prop :=
  ∀ s ∈ A, S.IsCSYD s

/-- Defining characterization of `ShiftedYoungDiagram.IsMultiCSYD`. -/
@[simp, grind =]
theorem isMultiCSYD_iff {A : Set ℕ} {S : ShiftedYoungDiagram} :
    S.IsMultiCSYD A ↔ ∀ s ∈ A, S.IsCSYD s := Iff.rfl

/-- Every shifted Young diagram is a `0`-CSYD. -/
theorem isCSYD_zero (S : ShiftedYoungDiagram) : S.IsCSYD 0 :=
  fun _ hc hd ↦ (shiftedHookLength_pos hc).ne' (zero_dvd_iff.mp hd)

/-- The empty shifted Young diagram `⊥` is an $s$-CSYD for every `s : ℕ`. -/
theorem isCSYD_bot (s : ℕ) : (⊥ : ShiftedYoungDiagram).IsCSYD s :=
  fun _ hc ↦ False.elim (notMem_bot _ hc)

/-- `S` is a `1`-CSYD if and only if `S = ⊥`. -/
@[grind =]
theorem isCSYD_one_iff {S : ShiftedYoungDiagram} : S.IsCSYD 1 ↔ S = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isCSYD_bot 1⟩
  exact SetLike.ext fun c ↦ ⟨fun hc ↦ False.elim (h c hc (one_dvd _)),
    fun hc ↦ False.elim (notMem_bot c hc)⟩

/-- Divisor monotonicity for $s$-CSYDs: if `t ∣ s` and `S` is a `t`-CSYD, then `S` is an
`s`-CSYD. -/
theorem IsCSYD.of_dvd {t s : ℕ} {S : ShiftedYoungDiagram} (h : S.IsCSYD t) (hdvd : t ∣ s) :
    S.IsCSYD s :=
  fun c hc hs ↦ h c hc (dvd_trans hdvd hs)

/-- `S` is an $s$-CSYD if and only if no element of `S.shiftedHookSet` is divisible by `s`. -/
theorem isCSYD_iff_forall_not_dvd_mem_shiftedHookSet {s : ℕ} {S : ShiftedYoungDiagram} :
    S.IsCSYD s ↔ ∀ h ∈ S.shiftedHookSet, ¬ (s ∣ h) := by
  simp only [isCSYD_iff, mem_shiftedHookSet_iff]
  exact ⟨fun H h ⟨c, hc, heq⟩ ↦ heq ▸ H c hc, fun H c hc ↦ H _ ⟨c, hc, rfl⟩⟩

/-! ### Doubled distinct partitions -/

/-- Row lengths of a shifted Young diagram are strictly antitone on `Fin S.numRows`. -/
theorem frobArms_doubled_strictAnti (S : ShiftedYoungDiagram) :
    StrictAnti (fun i : Fin S.numRows ↦ S.rowLen i.1) := fun i _ hij ↦
  S.rowLen_strictAnti hij (rowLen_pos_iff_lt_numRows.mpr i.2)

/-- Shifted row lengths minus one remain strictly antitone on `Fin S.numRows`. -/
theorem frobLegs_doubled_strictAnti (S : ShiftedYoungDiagram) :
    StrictAnti (fun i : Fin S.numRows ↦ S.rowLen i.1 - 1) := fun i j hij ↦ by
  have hi : 0 < S.rowLen i.1 := rowLen_pos_iff_lt_numRows.mpr i.2
  have hj : 0 < S.rowLen j.1 := rowLen_pos_iff_lt_numRows.mpr j.2
  have hlt := S.rowLen_strictAnti hij hi
  dsimp only
  omega

/-- The **doubled distinct partition** $\lambda\lambda$ associated to a shifted Young diagram
`S`, given in Frobenius coordinates by arms $\lambda_i$ and legs $\lambda_i - 1$ for
$0 \le i < S.\mathrm{numRows}$. -/
def doubled (S : ShiftedYoungDiagram) : YoungDiagram :=
  YoungDiagram.ofFrobenius (fun i : Fin S.numRows ↦ S.rowLen i.1)
    (fun i : Fin S.numRows ↦ S.rowLen i.1 - 1)
    (frobArms_doubled_strictAnti S) (frobLegs_doubled_strictAnti S)

/-- Definitional formula for `ShiftedYoungDiagram.doubled`. -/
theorem doubled_def (S : ShiftedYoungDiagram) :
    S.doubled = YoungDiagram.ofFrobenius (fun i : Fin S.numRows ↦ S.rowLen i.1)
      (fun i : Fin S.numRows ↦ S.rowLen i.1 - 1)
      (frobArms_doubled_strictAnti S) (frobLegs_doubled_strictAnti S) := (rfl)

/-- The doubled distinct partition of `⊥` is `⊥`. -/
@[simp]
theorem doubled_bot : (⊥ : ShiftedYoungDiagram).doubled = ⊥ := by
  refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
  rw [doubled_def, YoungDiagram.mem_ofFrobenius_iff]
  simp

/-- The Durfee side length of `S.doubled` equals `S.numRows`. -/
@[simp, grind =]
theorem durfeeLen_doubled (S : ShiftedYoungDiagram) : S.doubled.durfeeLen = S.numRows :=
  YoungDiagram.durfeeLen_ofFrobenius _ _ _ _

/-- For `i < S.numRows`, row `i` of `S.doubled` has length `S.rowLen i + i + 1`. -/
theorem rowLen_doubled_of_lt (S : ShiftedYoungDiagram) {i : ℕ} (hi : i < S.numRows) :
    S.doubled.rowLen i = S.rowLen i + i + 1 :=
  YoungDiagram.rowLen_ofFrobenius_of_lt _ _ _ _ ⟨i, hi⟩

/-- For `j < S.numRows`, column `j` of `S.doubled` has length `S.rowLen j + j`. -/
theorem colLen_doubled_of_lt (S : ShiftedYoungDiagram) {j : ℕ} (hj : j < S.numRows) :
    S.doubled.colLen j = S.rowLen j + j := by
  have h := YoungDiagram.colLen_ofFrobenius_of_lt
    (fun i : Fin S.numRows ↦ S.rowLen i.1)
    (fun i : Fin S.numRows ↦ S.rowLen i.1 - 1)
    (frobArms_doubled_strictAnti S) (frobLegs_doubled_strictAnti S) ⟨j, hj⟩
  have hj_pos : 0 < S.rowLen j := rowLen_pos_iff_lt_numRows.mpr hj
  change S.doubled.colLen j = S.rowLen j - 1 + j + 1 at h
  omega

/-- Frobenius arms of `S.doubled` recover the parts `S.rowLen i`. -/
@[grind =]
theorem frobArm_doubled (S : ShiftedYoungDiagram) (i : Fin S.doubled.durfeeLen) :
    S.doubled.frobArm i = S.rowLen i.1 := by
  have hi : i.1 < S.numRows := S.durfeeLen_doubled ▸ i.2
  rw [YoungDiagram.frobArm_apply, rowLen_doubled_of_lt S hi]
  omega

/-- Frobenius legs of `S.doubled` equal `S.rowLen i - 1`. -/
@[grind =]
theorem frobLeg_doubled (S : ShiftedYoungDiagram) (i : Fin S.doubled.durfeeLen) :
    S.doubled.frobLeg i = S.rowLen i.1 - 1 := by
  have hi : i.1 < S.numRows := S.durfeeLen_doubled ▸ i.2
  rw [YoungDiagram.frobLeg_apply, colLen_doubled_of_lt S hi]
  omega

/-- Above the diagonal (`i < j`), `(i, j) ∈ S.doubled` iff `(i, j - 1) ∈ S`. -/
theorem mem_doubled_iff_of_lt {S : ShiftedYoungDiagram} {i j : ℕ} (hij : i < j) :
    (i, j) ∈ S.doubled ↔ (i, j - 1) ∈ S := by
  rw [doubled_def, YoungDiagram.mem_ofFrobenius_iff, ite_eq_left hij.le, mem_iff_lt_add_rowLen]
  dsimp only
  refine ⟨fun ⟨hi, hj⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, hj⟩ ↦ ?_⟩
  have hpos : 0 < S.rowLen i := by omega
  exact ⟨rowLen_pos_iff_lt_numRows.mp hpos, by omega⟩

/-- On the diagonal, `(i, i) ∈ S.doubled` iff `i < S.numRows`. -/
theorem diag_mem_doubled_iff {S : ShiftedYoungDiagram} {i : ℕ} :
    (i, i) ∈ S.doubled ↔ i < S.numRows := by
  rw [YoungDiagram.diag_mem_iff_lt_durfeeLen, durfeeLen_doubled]

/-- Below the diagonal (`j < i`), `(i, j) ∈ S.doubled` iff `j < S.numRows ∧ i < j + S.rowLen j`. -/
theorem mem_doubled_iff_of_gt {S : ShiftedYoungDiagram} {i j : ℕ} (hij : j < i) :
    (i, j) ∈ S.doubled ↔ j < S.numRows ∧ i < j + S.rowLen j := by
  rw [doubled_def, YoungDiagram.mem_ofFrobenius_iff, ite_eq_right (not_le_of_gt hij)]
  dsimp only
  refine ⟨fun ⟨hj, hi⟩ ↦ ⟨hj, ?_⟩, fun ⟨hj, hi⟩ ↦ ⟨hj, ?_⟩⟩
  · have hpos : 0 < S.rowLen j := rowLen_pos_iff_lt_numRows.mpr hj
    omega
  · have hpos : 0 < S.rowLen j := rowLen_pos_iff_lt_numRows.mpr hj
    omega

/-- Column `S.numRows` of `S.doubled` has length `S.numRows`. -/
theorem colLen_doubled_numRows (S : ShiftedYoungDiagram) :
    S.doubled.colLen S.numRows = S.numRows := by
  apply le_antisymm
  · by_contra! hlt
    have hmem : (S.numRows, S.numRows) ∈ S.doubled := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    rw [diag_mem_doubled_iff] at hmem
    exact Nat.lt_irrefl _ hmem
  · rcases Nat.eq_zero_or_pos S.numRows with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hmem : (S.numRows - 1, S.numRows) ∈ S.doubled := by
        rw [mem_doubled_iff_of_lt (by omega), mem_iff_lt_add_rowLen]
        have hr : 0 < S.rowLen (S.numRows - 1) :=
          rowLen_pos_iff_lt_numRows.mpr (Nat.sub_lt hpos Nat.one_pos)
        omega
      have := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega

/-- The cell count of `S.doubled` equals `2 * S.card`. -/
theorem card_doubled (S : ShiftedYoungDiagram) : S.doubled.card = 2 * S.card := by
  have h1 : S.doubled.card = S.numRows +
      ∑ i : Fin S.numRows, (S.rowLen i.1 + (S.rowLen i.1 - 1)) := by
    have hc := YoungDiagram.card_eq_durfeeLen_add_sum_frobArm_add_frobLeg S.doubled
    rw [hc]
    congr 1
    · exact durfeeLen_doubled S
    · refine Fintype.sum_equiv (finCongr (durfeeLen_doubled S)) _ _ fun i ↦ ?_
      rw [frobArm_doubled, frobLeg_doubled]
      rfl
  have hcard : S.card = ∑ i : Fin S.numRows, S.rowLen i.1 := by
    rw [card_eq_shape_card, S.shape.card_eq_sum_range_rowLen (by rw [← numRows_def]),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ S.shape.rowLen i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowLen_def]
  have h2 : ∑ i : Fin S.numRows, (S.rowLen i.1 + (S.rowLen i.1 - 1)) =
      ∑ i : Fin S.numRows, (2 * S.rowLen i.1 - 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : 0 < S.rowLen i.1 := rowLen_pos_iff_lt_numRows.mpr i.2
    omega
  have h3 : S.numRows + ∑ i : Fin S.numRows, (2 * S.rowLen i.1 - 1) =
      ∑ i : Fin S.numRows, 2 * S.rowLen i.1 := by
    have hs : ∑ i : Fin S.numRows, (2 * S.rowLen i.1 - 1) + S.numRows =
        ∑ i : Fin S.numRows, (2 * S.rowLen i.1 - 1 + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    have hs2 : ∑ i : Fin S.numRows, (2 * S.rowLen i.1 - 1 + 1) =
        ∑ i : Fin S.numRows, 2 * S.rowLen i.1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : 0 < S.rowLen i.1 := rowLen_pos_iff_lt_numRows.mpr i.2
      omega
    omega
  rw [h1, h2, h3, hcard, Finset.mul_sum]

/-- `ShiftedYoungDiagram.doubled` is injective. -/
theorem doubled_injective : Function.Injective ShiftedYoungDiagram.doubled := by
  intro S₁ S₂ h
  have hlen : S₁.numRows = S₂.numRows := by
    simpa [durfeeLen_doubled] using congrArg YoungDiagram.durfeeLen h
  refine ShiftedYoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < S₁.numRows
  · have hrow := congrArg (fun ν : YoungDiagram ↦ ν.rowLen i) h
    rw [rowLen_doubled_of_lt S₁ hi, rowLen_doubled_of_lt S₂ (hlen ▸ hi)] at hrow
    omega
  · rw [rowLen_eq_zero_of_numRows_le (not_lt.mp hi),
      rowLen_eq_zero_of_numRows_le (hlen ▸ not_lt.mp hi)]

/-- For `i < S.numRows`, the main-diagonal hook length `(i, i)` in `S.doubled` equals
`2 * S.rowLen i`. -/
theorem hookLength_doubled_diag {S : ShiftedYoungDiagram} {i : ℕ} (hi : i < S.numRows) :
    S.doubled.hookLength (i, i) = 2 * S.rowLen i := by
  have hpos : 0 < S.rowLen i := rowLen_pos_iff_lt_numRows.mpr hi
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_doubled_of_lt S hi, colLen_doubled_of_lt S hi]
  dsimp only
  omega

/-- Above the diagonal (`i < j`), the hook length of `(i, j) ∈ S.doubled` equals the shifted
hook length of `(i, j - 1)` in `S`. -/
theorem hookLength_doubled_of_lt {S : ShiftedYoungDiagram} {i j : ℕ} (hij : i < j)
    (hmem : (i, j) ∈ S.doubled) :
    S.doubled.hookLength (i, j) = S.shiftedHookLength (i, j - 1) := by
  have hmemS : (i, j - 1) ∈ S := (mem_doubled_iff_of_lt hij).mp hmem
  have hi_num : i < S.numRows := rowLen_pos_iff_lt_numRows.mp (by
    have := mem_iff_lt_add_rowLen.mp hmemS; omega)
  have hrow : S.doubled.rowLen i = S.rowLen i + i + 1 := rowLen_doubled_of_lt S hi_num
  have hcol : S.doubled.colLen j = S.colLen (j - 1) + S.rowLen j := by
    by_cases hj : j < S.numRows
    · rw [colLen_doubled_of_lt S hj, colLen_of_lt_numRows (by omega : j - 1 < S.numRows)]
      omega
    · have hj_le : S.numRows ≤ j := not_lt.mp hj
      rw [rowLen_eq_zero_of_numRows_le hj_le, add_zero]
      apply le_antisymm
      · by_contra! hlt
        have hm : (S.colLen (j - 1), j) ∈ S.doubled := YoungDiagram.mem_iff_lt_colLen.mpr hlt
        have hcol_le : S.colLen (j - 1) ≤ S.numRows := by
          by_contra! hgt
          have hlast := mem_iff_lt_colLen.mpr hgt
          have hpos : 0 < S.rowLen S.numRows := by
            have := mem_iff_lt_add_rowLen.mp hlast; omega
          exact (lt_irrefl S.numRows) (rowLen_pos_iff_lt_numRows.mp hpos)
        rcases lt_trichotomy (S.colLen (j - 1)) j with hlt2 | heq2 | hgt2
        · have hmS := (mem_doubled_iff_of_lt hlt2).mp hm
          exact (lt_irrefl (S.colLen (j - 1))) (mem_iff_lt_colLen.mp hmS)
        · rw [heq2, diag_mem_doubled_iff] at hm; exact hj hm
        · rw [mem_doubled_iff_of_gt hgt2] at hm; exact hj hm.1
      · by_cases hpos_col : 0 < S.colLen (j - 1)
        · have hmS : (S.colLen (j - 1) - 1, j - 1) ∈ S :=
            mem_iff_lt_colLen.mpr (Nat.sub_lt hpos_col Nat.one_pos)
          have hlt_r : S.colLen (j - 1) - 1 < j := by
            have hcol_le : S.colLen (j - 1) ≤ S.numRows := by
              by_contra! hgt
              have hlast := mem_iff_lt_colLen.mpr hgt
              have hpos : 0 < S.rowLen S.numRows := by
                have := mem_iff_lt_add_rowLen.mp hlast; omega
              exact (lt_irrefl S.numRows) (rowLen_pos_iff_lt_numRows.mp hpos)
            omega
          have hmD : (S.colLen (j - 1) - 1, j) ∈ S.doubled :=
            (mem_doubled_iff_of_lt hlt_r).mpr (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)]
              using hmS)
          have := YoungDiagram.mem_iff_lt_colLen.mp hmD
          omega
        · omega
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    shiftedHookLength_def, ite_eq_left hmemS, hrow, hcol]
  dsimp only
  have h1 : S.colLen (j - 1) ≥ i + 1 := mem_iff_lt_colLen.mp hmemS
  have h2 : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
  rw [h2]
  have h3 := mem_iff_lt_add_rowLen.mp hmemS
  omega

/-- For `j < i < S.numRows`, the hook length of `(i, j) ∈ S.doubled` equals the shifted hook
length of `(j, i - 1)` in `S`. -/
theorem hookLength_doubled_of_gt_lt {S : ShiftedYoungDiagram} {i j : ℕ} (hij : j < i)
    (hi : i < S.numRows) (hmem : (i, j) ∈ S.doubled) :
    S.doubled.hookLength (i, j) = S.shiftedHookLength (j, i - 1) := by
  have hj : j < S.numRows := hij.trans hi
  have hmemD := (mem_doubled_iff_of_gt hij).mp hmem
  have hmemS : (j, i - 1) ∈ S := mem_iff_lt_add_rowLen.mpr ⟨by omega, by omega⟩
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_doubled_of_lt S hi, colLen_doubled_of_lt S hj,
    shiftedHookLength_eq_add_of_lt_numRows hmemS (by omega)]
  dsimp only
  have h1 : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
  rw [h1]
  omega

/-- For `j < S.numRows ≤ i`, the hook length of `(i, j) ∈ S.doubled` equals the shifted hook
length of `(j, i)` in `S`. -/
theorem hookLength_doubled_of_gt_le {S : ShiftedYoungDiagram} {i j : ℕ} (hj : j < S.numRows)
    (hi : S.numRows ≤ i) (hmem : (i, j) ∈ S.doubled) :
    S.doubled.hookLength (i, j) = S.shiftedHookLength (j, i) := by
  have hji : j < i := hj.trans_le hi
  have hmemD := (mem_doubled_iff_of_gt hji).mp hmem
  have hmemS : (j, i) ∈ S := mem_iff_lt_add_rowLen.mpr ⟨hji.le, hmemD.2⟩
  have hrow : S.doubled.rowLen i = S.colLen i := by
    apply le_antisymm
    · by_contra! hlt
      have hm : (i, S.colLen i) ∈ S.doubled := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      have hcol_le_num : S.colLen i ≤ S.numRows := by
        by_contra! hgt
        have hlast := mem_iff_lt_colLen.mpr hgt
        exact absurd (rowLen_pos_iff_lt_numRows.mp
          (by have := mem_iff_lt_add_rowLen.mp hlast; omega)) (lt_irrefl S.numRows)
      have hmS : (S.colLen i, i) ∈ S := by
        rcases lt_or_eq_of_le (hcol_le_num.trans hi) with hlt2 | heq2
        · have := (mem_doubled_iff_of_gt hlt2).mp hm
          exact mem_iff_lt_add_rowLen.mpr ⟨hlt2.le, this.2⟩
        · rw [heq2, diag_mem_doubled_iff] at hm; exact absurd hm (not_lt.mpr hi)
      exact absurd (mem_iff_lt_colLen.mp hmS) (lt_irrefl _)
    · by_cases hpos : 0 < S.colLen i
      · have hmS : (S.colLen i - 1, i) ∈ S :=
          mem_iff_lt_colLen.mpr (Nat.sub_lt hpos Nat.one_pos)
        have hcol_le : S.colLen i - 1 < S.numRows := by
          have := mem_iff_lt_add_rowLen.mp hmS
          exact rowLen_pos_iff_lt_numRows.mp (by omega)
        have hmD : (i, S.colLen i - 1) ∈ S.doubled :=
          (mem_doubled_iff_of_gt (hcol_le.trans_le hi)).mpr
            ⟨hcol_le, (mem_iff_lt_add_rowLen.mp hmS).2⟩
        have := YoungDiagram.mem_iff_lt_rowLen.mp hmD
        omega
      · omega
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    hrow, colLen_doubled_of_lt S hj, shiftedHookLength_def, ite_eq_left hmemS,
    rowLen_eq_zero_of_numRows_le (by omega : S.numRows ≤ i + 1), add_zero]
  dsimp only
  have h1 : j + 1 ≤ S.colLen i := mem_iff_lt_colLen.mp hmemS
  omega

/-- The hook set of `S.doubled` is the union of `S.shiftedHookSet` and the doubled parts
`{2 * S.rowLen i | i < S.numRows}`. -/
theorem shiftedHookSet_union_diag_eq_doubled (S : ShiftedYoungDiagram) :
    S.doubled.cells.image S.doubled.hookLength =
      S.shiftedHookSet ∪ (Finset.range S.numRows).image (fun i ↦ 2 * S.rowLen i) := by
  ext h
  simp only [Finset.mem_image, YoungDiagram.mem_cells, Finset.mem_union,
    mem_shiftedHookSet_iff, Finset.mem_range]
  refine ⟨fun ⟨⟨i, j⟩, hmem, hh⟩ ↦ ?_, fun hcase ↦ ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hij
    · left
      exact ⟨(i, j - 1), (mem_doubled_iff_of_lt hij).mp hmem,
        (hookLength_doubled_of_lt hij hmem).symm.trans hh⟩
    · right
      have hi : i < S.numRows := diag_mem_doubled_iff.mp hmem
      exact ⟨i, hi, (hookLength_doubled_diag hi).symm.trans hh⟩
    · left
      by_cases hi : i < S.numRows
      · have hj : j < S.numRows := hij.trans hi
        have hmemD := (mem_doubled_iff_of_gt hij).mp hmem
        exact ⟨(j, i - 1), mem_iff_lt_add_rowLen.mpr ⟨by omega, by omega⟩,
          (hookLength_doubled_of_gt_lt hij hi hmem).symm.trans hh⟩
      · have hj : j < S.numRows := ((mem_doubled_iff_of_gt hij).mp hmem).1
        have hmemD := (mem_doubled_iff_of_gt hij).mp hmem
        exact ⟨(j, i), mem_iff_lt_add_rowLen.mpr ⟨hij.le, hmemD.2⟩,
          (hookLength_doubled_of_gt_le hj (not_lt.mp hi) hmem).symm.trans hh⟩
  · rcases hcase with ⟨⟨i, j⟩, hmem, rfl⟩ | ⟨i, hi, rfl⟩
    · have hij := mem_iff_lt_add_rowLen.mp hmem
      have hmemD : (i, j + 1) ∈ S.doubled :=
        (mem_doubled_iff_of_lt (by omega : i < j + 1)).mpr (by simpa using hmem)
      exact ⟨(i, j + 1), hmemD, by simpa using hookLength_doubled_of_lt (by omega) hmemD⟩
    · exact ⟨(i, i), diag_mem_doubled_iff.mpr hi, hookLength_doubled_diag hi⟩

/-- `S.doubled` is a `t`-core if and only if `S.shiftedHookSet` avoids multiples of `t` and every
main-diagonal hook `2 * S.rowLen i` avoids multiples of `t`. -/
theorem isCore_doubled_iff_shiftedHookSet (S : ShiftedYoungDiagram) (t : ℕ) :
    S.doubled.IsCore t ↔
      (∀ h ∈ S.shiftedHookSet, ¬ (t ∣ h)) ∧
        (∀ i < S.numRows, ¬ (t ∣ 2 * S.rowLen i)) := by
  have h1 : S.doubled.IsCore t ↔ ∀ h ∈ S.doubled.cells.image S.doubled.hookLength, ¬ (t ∣ h) := by
    simp only [YoungDiagram.isCore_iff, Finset.mem_image, YoungDiagram.mem_cells]
    exact ⟨fun H _ ⟨c, hc, hh⟩ ↦ hh ▸ H c hc,
      fun H c hc ↦ H (S.doubled.hookLength c) ⟨c, hc, rfl⟩⟩
  rw [h1, shiftedHookSet_union_diag_eq_doubled]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  refine ⟨fun H ↦ ⟨fun h hh ↦ H h (Or.inl hh), fun i hi ↦ H _ (Or.inr ⟨i, hi, rfl⟩)⟩,
    fun ⟨H1, H2⟩ h hh ↦ ?_⟩
  rcases hh with hh | ⟨i, hi, rfl⟩
  · exact H1 h hh
  · exact H2 i hi

end ShiftedYoungDiagram

namespace YoungDiagram

/-- A Young diagram `ν` is **doubled distinct** if every Frobenius arm length exceeds its
corresponding leg length by `1`: `ν.frobArm i = ν.frobLeg i + 1`. -/
def IsDoubledDistinct (ν : YoungDiagram) : Prop :=
  ∀ i : Fin ν.durfeeLen, ν.frobArm i = ν.frobLeg i + 1

/-- Definitional characterization of `YoungDiagram.IsDoubledDistinct`. -/
@[simp, grind =]
theorem isDoubledDistinct_iff {ν : YoungDiagram} :
    ν.IsDoubledDistinct ↔ ∀ i : Fin ν.durfeeLen, ν.frobArm i = ν.frobLeg i + 1 := Iff.rfl

/-- Constructive decidability of `YoungDiagram.IsDoubledDistinct`. -/
instance instDecidableIsDoubledDistinct (ν : YoungDiagram) : Decidable ν.IsDoubledDistinct :=
  decidable_of_iff (∀ i : Fin ν.durfeeLen, ν.frobArm i = ν.frobLeg i + 1) isDoubledDistinct_iff.symm

/-- The empty Young diagram `⊥` is doubled distinct. -/
theorem isDoubledDistinct_bot : (⊥ : YoungDiagram).IsDoubledDistinct := fun i ↦ by
  rw [durfeeLen_bot] at i; exact i.elim0

/-- Every `S.doubled` satisfies `YoungDiagram.IsDoubledDistinct`. -/
theorem isDoubledDistinct_doubled (S : ShiftedYoungDiagram) :
    S.doubled.IsDoubledDistinct := fun i ↦ by
  have hi : i.1 < S.numRows := by simpa [S.durfeeLen_doubled] using i.2
  have hpos : 0 < S.rowLen i.1 := ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr hi
  rw [S.frobArm_doubled, S.frobLeg_doubled]
  omega

/-- Every doubled distinct Young diagram `ν` is near-balanced. -/
theorem IsDoubledDistinct.isNearBalanced {ν : YoungDiagram} (hν : ν.IsDoubledDistinct) :
    ν.IsNearBalanced :=
  isNearBalanced_iff.mpr fun i ↦ Or.inr (hν i)

private def shiftedOfDoubled (ν : YoungDiagram) : ShiftedYoungDiagram :=
  ShiftedYoungDiagram.ofRowLensFin ν.frobArm ν.strictAnti_frobArm.antitone
    (fun _ _ hij _ ↦ ν.strictAnti_frobArm hij)

private theorem doubled_shiftedOfDoubled {ν : YoungDiagram} (hν : ν.IsDoubledDistinct) :
    (shiftedOfDoubled ν).doubled = ν := by
  let S := shiftedOfDoubled ν
  have hlen : S.numRows = ν.durfeeLen := by
    apply le_antisymm
    · by_contra! hlt
      have hpos : 0 < S.rowLen ν.durfeeLen :=
        ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr hlt
      have hzero : S.rowLen ν.durfeeLen = 0 :=
        ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ le_rfl
      omega
    · rcases Nat.eq_zero_or_pos ν.durfeeLen with h0 | hpos
      · omega
      · have hlt : ∀ i < ν.durfeeLen, i < S.numRows := fun i hi ↦ by
          rw [← ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows]
          have hr : S.rowLen i = ν.frobArm ⟨i, hi⟩ :=
            ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩
          have ha := hν ⟨i, hi⟩
          omega
        have := hlt (ν.durfeeLen - 1) (Nat.sub_lt hpos Nat.one_pos)
        omega
  have hmem : S.doubled = ofFrobenius ν.frobArm ν.frobLeg ν.strictAnti_frobArm
      ν.strictAnti_frobLeg := by
    refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
    rw [ShiftedYoungDiagram.doubled_def, mem_ofFrobenius_iff, mem_ofFrobenius_iff]
    dsimp only
    split_ifs with hij
    · refine ⟨fun ⟨hi, hj⟩ ↦ ⟨hlen ▸ hi, ?_⟩, fun ⟨hi, hj⟩ ↦ ⟨hlen.symm ▸ hi, ?_⟩⟩
      · have hrow : S.rowLen i = ν.frobArm ⟨i, hlen ▸ hi⟩ :=
          ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hlen ▸ hi⟩
        exact lt_of_lt_of_eq hj (by rw [hrow])
      · have hrow : S.rowLen i = ν.frobArm ⟨i, hi⟩ :=
          ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩
        exact lt_of_lt_of_eq hj (by rw [hrow])
    · refine ⟨fun ⟨hj, hi⟩ ↦ ⟨hlen ▸ hj, ?_⟩, fun ⟨hj, hi⟩ ↦ ⟨hlen.symm ▸ hj, ?_⟩⟩
      · have hrow : S.rowLen j = ν.frobArm ⟨j, hlen ▸ hj⟩ :=
          ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨j, hlen ▸ hj⟩
        have hleg := hν ⟨j, hlen ▸ hj⟩
        omega
      · have hrow : S.rowLen j = ν.frobArm ⟨j, hj⟩ :=
          ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨j, hj⟩
        have hleg := hν ⟨j, hj⟩
        omega
  exact hmem.trans ν.ofFrobenius_frobArm_frobLeg

/-- Canonical equivalence between shifted Young diagrams and doubled distinct Young diagrams. -/
def equivDoubledDistinct : ShiftedYoungDiagram ≃ {ν : YoungDiagram // ν.IsDoubledDistinct} where
  toFun S := ⟨S.doubled, isDoubledDistinct_doubled S⟩
  invFun ν := shiftedOfDoubled ν.1
  left_inv S := by
    apply ShiftedYoungDiagram.doubled_injective
    exact doubled_shiftedOfDoubled (isDoubledDistinct_doubled S)
  right_inv ν := Subtype.ext (doubled_shiftedOfDoubled ν.2)

@[simp, grind =]
theorem coe_equivDoubledDistinct_apply (S : ShiftedYoungDiagram) :
    (equivDoubledDistinct S).1 = S.doubled := (rfl)

@[simp, grind =]
theorem equivDoubledDistinct_symm_doubled (ν : {ν : YoungDiagram // ν.IsDoubledDistinct}) :
    ((equivDoubledDistinct.symm ν).doubled) = ν.1 :=
  doubled_shiftedOfDoubled ν.2

/-- A Young diagram `ν` is a **doubled distinct `s`-core** if `ν` is doubled distinct and an
`s`-core. -/
def IsDoubledDistinctCore (s : ℕ) (ν : YoungDiagram) : Prop :=
  ν.IsDoubledDistinct ∧ ν.IsCore s

@[simp, grind =]
theorem isDoubledDistinctCore_iff {s : ℕ} {ν : YoungDiagram} :
    ν.IsDoubledDistinctCore s ↔ ν.IsDoubledDistinct ∧ ν.IsCore s := Iff.rfl

instance instDecidableIsDoubledDistinctCore (s : ℕ) (ν : YoungDiagram) :
    Decidable (ν.IsDoubledDistinctCore s) :=
  decidable_of_iff (ν.IsDoubledDistinct ∧ ν.IsCore s) isDoubledDistinctCore_iff.symm

/-! ### Bar lengths, bar-core partitions, and characterizations -/

/-- The finite set of **bar lengths in row `i`** of a Young diagram `μ` (intended for strict
partitions): $\{\mu_i + \mu_j \mid j > i\} \cup (\{1, \dots, \mu_i\} \setminus \{\mu_i - \mu_j
\mid j > i\})$. -/
def barLengthsAt (μ : YoungDiagram) (i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (μ.rowLen i) \
      ((Finset.Ioo i (μ.colLen 0)).image fun j ↦ μ.rowLen i - μ.rowLen j)) ∪
    ((Finset.Ioo i (μ.colLen 0)).image fun j ↦ μ.rowLen i + μ.rowLen j)

/-- Definitional formula for `YoungDiagram.barLengthsAt`. -/
theorem barLengthsAt_def (μ : YoungDiagram) (i : ℕ) :
    μ.barLengthsAt i =
      (Finset.Icc 1 (μ.rowLen i) \
          ((Finset.Ioo i (μ.colLen 0)).image fun j ↦ μ.rowLen i - μ.rowLen j)) ∪
        ((Finset.Ioo i (μ.colLen 0)).image fun j ↦ μ.rowLen i + μ.rowLen j) := (rfl)

/-- A Young diagram `μ` is an **$\overline{s}$-core** (`s`-bar-core) if `μ` is a strict
partition and `s` does not appear as a bar length in any row of `μ`. -/
def IsBarCore (s : ℕ) (μ : YoungDiagram) : Prop :=
  μ.IsStrictPartition ∧ ∀ i : ℕ, s ∉ μ.barLengthsAt i

/-- Definitional characterization of `YoungDiagram.IsBarCore`. -/
@[simp, grind =]
theorem isBarCore_iff {s : ℕ} {μ : YoungDiagram} :
    μ.IsBarCore s ↔ μ.IsStrictPartition ∧ ∀ i : ℕ, s ∉ μ.barLengthsAt i := Iff.rfl

/-- Constructive decidability of `YoungDiagram.IsBarCore`. -/
instance instDecidableIsBarCore (s : ℕ) (μ : YoungDiagram) : Decidable (μ.IsBarCore s) :=
  decidable_of_iff (μ.IsStrictPartition ∧ ∀ i ∈ Finset.range (μ.colLen 0), s ∉ μ.barLengthsAt i)
    ⟨fun ⟨hs, hi⟩ ↦ isBarCore_iff.mpr ⟨hs, fun i ↦
      if hlt : i < μ.colLen 0 then hi i (Finset.mem_range.mpr hlt)
      else by
        rw [barLengthsAt_def, rowLen_eq_zero_of_colLen_le (not_lt.mp hlt)]
        simp [Finset.Ioo_eq_empty_of_le (not_lt.mp hlt)]⟩,
      fun h ↦ let ⟨hs, hi⟩ := isBarCore_iff.mp h; ⟨hs, fun i _ ↦ hi i⟩⟩

/-- A Young diagram `μ` is a **simultaneous $(\overline{s}, \overline{t})$-core** if it is both
an $\overline{s}$-core and a $\overline{t}$-core. -/
def IsPairBarCore (s t : ℕ) (μ : YoungDiagram) : Prop :=
  μ.IsBarCore s ∧ μ.IsBarCore t

@[simp, grind =]
theorem isPairBarCore_iff {s t : ℕ} {μ : YoungDiagram} :
    μ.IsPairBarCore s t ↔ μ.IsBarCore s ∧ μ.IsBarCore t := Iff.rfl

instance instDecidableIsPairBarCore (s t : ℕ) (μ : YoungDiagram) :
    Decidable (μ.IsPairBarCore s t) :=
  decidable_of_iff (μ.IsBarCore s ∧ μ.IsBarCore t) isPairBarCore_iff.symm

/-- A Young diagram `μ` is a **simultaneous $\overline{A}$-core** if it is an
$\overline{s}$-core for every `s ∈ A`. -/
def IsMultiBarCore (A : Set ℕ) (μ : YoungDiagram) : Prop :=
  ∀ s ∈ A, μ.IsBarCore s

@[simp, grind =]
theorem isMultiBarCore_iff {A : Set ℕ} {μ : YoungDiagram} :
    μ.IsMultiBarCore A ↔ ∀ s ∈ A, μ.IsBarCore s := Iff.rfl

/-- Every strict partition is a $\overline{0}$-core. -/
theorem IsStrictPartition.isBarCore_zero {μ : YoungDiagram} (hμ : μ.IsStrictPartition) :
    μ.IsBarCore 0 := by
  refine isBarCore_iff.mpr ⟨hμ, fun i hmem ↦ ?_⟩
  simp only [barLengthsAt_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_Ioo] at hmem
  rcases hmem with ⟨⟨h1, _⟩, _⟩ | ⟨j, ⟨_, hj⟩, heq⟩
  · omega
  · have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hj)
    omega

/-- The empty Young diagram `⊥` is an $\overline{s}$-core for every `s : ℕ`. -/
theorem isBarCore_bot (s : ℕ) : (⊥ : YoungDiagram).IsBarCore s := by
  refine isBarCore_iff.mpr ⟨isStrictPartition_bot, fun i hmem ↦ ?_⟩
  simp [barLengthsAt_def] at hmem

/-- A Young diagram `μ` is a $\overline{1}$-core if and only if `μ = ⊥`. -/
theorem isBarCore_one_iff {μ : YoungDiagram} : μ.IsBarCore 1 ↔ μ = ⊥ := by
  refine ⟨fun hbar ↦ ?_, fun h ↦ h ▸ isBarCore_bot 1⟩
  rcases isBarCore_iff.mp hbar with ⟨hμ, hnot⟩
  by_contra hne
  have hcol : 0 < μ.colLen 0 := by
    by_contra h0
    apply hne
    ext ⟨i, j⟩
    exact ⟨fun hm ↦ absurd (mem_iff_lt_colLen.mp (up_left_mem _ (Nat.zero_le i)
      (Nat.zero_le j) hm)) (by omega), fun hm ↦ absurd hm (notMem_bot _)⟩
  let r := μ.colLen 0 - 1
  have hr_pos : 0 < μ.rowLen r := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr
    (Nat.sub_lt hcol Nat.one_pos))
  apply hnot r
  simp only [barLengthsAt_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_Ioo]
  left
  refine ⟨⟨le_rfl, hr_pos⟩, fun ⟨j, ⟨hrj, hjcol⟩, _⟩ ↦ by dsimp [r] at hrj; omega⟩

end YoungDiagram

namespace ShiftedYoungDiagram

private theorem tailDiagram_antitone (S : ShiftedYoungDiagram) :
    Antitone (fun k : Fin S.numRows ↦ S.rowLen k.1 - (S.numRows - 1 - k.1)) := by
  intro k₁ k₂ hk
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact le_rfl
  · have hk₂ : 0 < S.shape.rowLen k₂.1 := by
      rw [← rowLen_def]; exact rowLen_pos_iff_lt_numRows.mpr k₂.2
    have hadd := S.isStrictPartition.add_rowLen_le_of_le hlt.le hk₂
    rw [← rowLen_def, ← rowLen_def] at hadd
    dsimp only
    omega

private noncomputable def tailDiagram (S : ShiftedYoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun k : Fin S.numRows ↦ S.rowLen k.1 - (S.numRows - 1 - k.1))
    (tailDiagram_antitone S)

private theorem rowLen_tailDiagram_lt (S : ShiftedYoungDiagram) {k : ℕ} (hk : k < S.numRows) :
    (tailDiagram S).rowLen k = S.rowLen k - (S.numRows - 1 - k) :=
  YoungDiagram.rowLen_ofRowLensFin _ _ ⟨k, hk⟩

private theorem rowLen_tailDiagram_ge (S : ShiftedYoungDiagram) {k : ℕ} (hk : S.numRows ≤ k) :
    (tailDiagram S).rowLen k = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hk

private theorem add_sub_numRows_le_rowLen (S : ShiftedYoungDiagram) {k : ℕ} (hk : k < S.numRows) :
    S.numRows - k ≤ S.rowLen k := by
  have hk_last : 0 < S.shape.rowLen (S.numRows - 1) := by
    rw [← rowLen_def]
    exact rowLen_pos_iff_lt_numRows.mpr (Nat.sub_lt (by omega) Nat.one_pos)
  have hadd := S.isStrictPartition.add_rowLen_le_of_le (by omega : k ≤ S.numRows - 1) hk_last
  simp only [← rowLen_def] at hadd hk_last
  omega

private theorem colLen_tailDiagram (S : ShiftedYoungDiagram) (k : ℕ) :
    (tailDiagram S).colLen k = S.colLen (k + S.numRows - 1) := by
  rcases Nat.eq_zero_or_pos S.numRows with h0 | hnum
  · have hS : S = ⊥ := SetLike.ext fun ⟨i, j⟩ ↦ ⟨fun hm ↦ by
      have hi_pos : 0 < S.rowLen i := by have := mem_iff_lt_add_rowLen.mp hm; omega
      have := rowLen_pos_iff_lt_numRows.mp hi_pos
      omega, fun hm ↦ absurd hm (notMem_bot _)⟩
    have hT0 : (tailDiagram S).colLen k = 0 := by
      have h1 := (tailDiagram S).colLen_anti 0 k (Nat.zero_le k)
      have h2 : (tailDiagram S).colLen 0 ≤ S.numRows :=
        YoungDiagram.colLen_zero_ofRowLensFin_le _ _
      omega
    rw [hT0, hS, colLen_bot]
  · apply le_antisymm
    · by_contra! hlt
      have hm : (S.colLen (k + S.numRows - 1), k + S.numRows - 1) ∈ S := by
        rw [mem_iff_lt_add_rowLen]
        have hmT : (S.colLen (k + S.numRows - 1), k) ∈ tailDiagram S :=
          YoungDiagram.mem_iff_lt_colLen.mpr hlt
        have hr_lt : S.colLen (k + S.numRows - 1) < S.numRows := by
          by_contra! hge
          have hmR := YoungDiagram.mem_iff_lt_rowLen.mp hmT
          rw [rowLen_tailDiagram_ge S hge] at hmR
          omega
        have hmR := YoungDiagram.mem_iff_lt_rowLen.mp hmT
        rw [rowLen_tailDiagram_lt S hr_lt] at hmR
        have hle := add_sub_numRows_le_rowLen S hr_lt
        omega
      exact absurd (mem_iff_lt_colLen.mp hm) (lt_irrefl _)
    · by_cases hpos : 0 < S.colLen (k + S.numRows - 1)
      · have hmS : (S.colLen (k + S.numRows - 1) - 1, k + S.numRows - 1) ∈ S :=
          mem_iff_lt_colLen.mpr (Nat.sub_lt hpos Nat.one_pos)
        have hmR := mem_iff_lt_add_rowLen.mp hmS
        have hr_lt : S.colLen (k + S.numRows - 1) - 1 < S.numRows :=
          rowLen_pos_iff_lt_numRows.mp (by omega)
        have hmT : (S.colLen (k + S.numRows - 1) - 1, k) ∈ tailDiagram S := by
          rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_tailDiagram_lt S hr_lt]
          have hle := add_sub_numRows_le_rowLen S hr_lt
          omega
        have := YoungDiagram.mem_iff_lt_colLen.mp hmT
        omega
      · omega

/-- **Row bar-hook equality**: for every shifted Young diagram `S` and every row `i : ℕ`, the set
of bar lengths in row `i` of `S.shape` equals the set of shifted hook lengths in row `i` of `S`. -/
theorem barLengthsAt_eq (S : ShiftedYoungDiagram) (i : ℕ) :
    S.shape.barLengthsAt i = S.rowShiftedHooks i := by
  by_cases hi : i < S.numRows
  · have hcol0 : S.shape.colLen 0 = S.numRows := by rw [numRows_def]
    have hnum_pos : 0 < S.numRows := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    have hle_i := add_sub_numRows_le_rowLen S hi
    let μ := tailDiagram S
    have hcolT0 : μ.colLen 0 = S.numRows := by
      have hc := colLen_tailDiagram S 0
      rw [Nat.zero_add] at hc
      exact (hc.trans (colLen_of_lt_numRows (Nat.sub_lt hnum_pos Nat.one_pos))).trans (by omega)
    have hhook0 : μ.hookLength (i, 0) = S.rowLen i := by
      have hm0 : (i, 0) ∈ μ := by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_tailDiagram_lt S hi]; omega
      rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
        rowLen_tailDiagram_lt S hi, hcolT0]
      dsimp only
      omega
    have htail_hook : ∀ j : ℕ, S.numRows - 1 ≤ j → j < i + S.rowLen i →
        S.shiftedHookLength (i, j) = μ.hookLength (i, j - (S.numRows - 1)) := by
      intro j hj1 hj2
      have hij : i ≤ j := by omega
      have hmemS : (i, j) ∈ S := mem_iff_lt_add_rowLen.mpr ⟨hij, hj2⟩
      have hrow_zero : S.rowLen (j + 1) = 0 := rowLen_eq_zero_of_numRows_le (by omega)
      rw [shiftedHookLength_def, ite_eq_left hmemS, hrow_zero, add_zero,
        YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
        rowLen_tailDiagram_lt S hi, colLen_tailDiagram S (j - (S.numRows - 1))]
      have hj_eq : j - (S.numRows - 1) + S.numRows - 1 = j := by omega
      rw [hj_eq]
      have hc1 : i + 1 ≤ S.colLen j := mem_iff_lt_colLen.mp hmemS
      dsimp only
      omega
    ext h
    simp only [YoungDiagram.barLengthsAt_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_Ioo, hcol0, mem_rowShiftedHooks_iff, ← rowLen_def]
    refine ⟨fun H ↦ ?_, fun ⟨j, hj, hh⟩ ↦ ?_⟩
    · rcases H with ⟨⟨h1, hle⟩, hnot⟩ | ⟨r, ⟨hir, hrn⟩, hr_eq⟩
      · have hex : ∃ k : ℕ, (i, k) ∈ μ ∧ μ.hookLength (i, k) = h := by
          rw [μ.exists_mem_and_hookLength_eq_iff i h1]
          intro ⟨r, hr⟩
          simp only [YoungDiagram.intBetaNumber_apply] at hr
          dsimp only [μ] at hr
          by_cases hrn : r < S.numRows
          · rw [rowLen_tailDiagram_lt S hi, rowLen_tailDiagram_lt S hrn] at hr
            have hler := add_sub_numRows_le_rowLen S hrn
            have hr_lt_i : S.rowLen r < S.rowLen i := by omega
            have hir : i < r := by
              by_contra! hle2
              have := S.rowLen_anti hle2
              omega
            exact hnot ⟨r, ⟨hir, hrn⟩, by omega⟩
          · rw [rowLen_tailDiagram_lt S hi, rowLen_tailDiagram_ge S (not_lt.mp hrn)] at hr
            omega
        obtain ⟨k, hk_mem, hk_eq⟩ := hex
        have hk_row := YoungDiagram.mem_iff_lt_rowLen.mp hk_mem
        rw [rowLen_tailDiagram_lt S hi] at hk_row
        refine ⟨k + (S.numRows - 1), mem_iff_lt_add_rowLen.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [htail_hook _ (by omega) (by omega), Nat.add_sub_cancel, hk_eq]
      · have hj_mem : (i, r - 1) ∈ S := by
          rw [mem_iff_lt_add_rowLen]
          have hpos_r : 0 < S.shape.rowLen r := by
            rw [← rowLen_def]; exact rowLen_pos_iff_lt_numRows.mpr hrn
          have hadd := S.isStrictPartition.add_rowLen_le_of_le (by omega : i ≤ r) hpos_r
          rw [← rowLen_def, ← rowLen_def] at hadd
          omega
        refine ⟨r - 1, hj_mem, ?_⟩
        rw [shiftedHookLength_eq_add_of_lt_numRows hj_mem (by omega),
          Nat.sub_add_cancel (by omega), hr_eq]
    · subst hh
      have hij := mem_iff_lt_add_rowLen.mp hj
      by_cases hj_num : j + 1 < S.numRows
      · right
        refine ⟨j + 1, ⟨by omega, hj_num⟩, ?_⟩
        exact (shiftedHookLength_eq_add_of_lt_numRows hj hj_num).symm
      · left
        have hj_ge : S.numRows - 1 ≤ j := by omega
        rw [htail_hook j hj_ge hij.2]
        set k := j - (S.numRows - 1)
        have hk_mem : (i, k) ∈ μ := by
          rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_tailDiagram_lt S hi]
          omega
        have hk_pos : 1 ≤ μ.hookLength (i, k) := μ.hookLength_pos (i, k)
        have hk_le : μ.hookLength (i, k) ≤ S.rowLen i := by
          rw [← hhook0]
          have hrow_eq : μ.armLength (i, k) ≤ μ.armLength (i, 0) := by
            simp only [YoungDiagram.armLength_def]; omega
          have hleg_eq : μ.legLength (i, k) ≤ μ.legLength (i, 0) := by
            simp only [YoungDiagram.legLength_def]
            have := μ.colLen_anti 0 k (Nat.zero_le k)
            omega
          simp only [YoungDiagram.hookLength_def]
          omega
        refine ⟨⟨hk_pos, hk_le⟩, fun ⟨r, ⟨hir, hrn⟩, heq⟩ ↦ ?_⟩
        have hnot := (μ.exists_mem_and_hookLength_eq_iff i hk_pos).mp ⟨k, hk_mem, rfl⟩
        apply hnot
        refine ⟨r, ?_⟩
        rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.intBetaNumber_apply,
          rowLen_tailDiagram_lt S hi, rowLen_tailDiagram_lt S hrn]
        have hler := add_sub_numRows_le_rowLen S hrn
        have hle_r_i : S.rowLen r < S.rowLen i := S.rowLen_strictAnti hir
          (rowLen_pos_iff_lt_numRows.mpr hi)
        omega
  · have hi_ge : S.numRows ≤ i := not_lt.mp hi
    have hrow0 : S.rowLen i = 0 := rowLen_eq_zero_of_numRows_le hi_ge
    ext h
    rw [YoungDiagram.barLengthsAt_def, ← rowLen_def, hrow0, Finset.Icc_eq_empty (by omega),
      ← numRows_def, Finset.Ioo_eq_empty_of_le hi_ge]
    simp [mem_rowShiftedHooks_iff, ← rowLen_def, hrow0]

/-- A shifted Young diagram `S` has `S.shape.IsBarCore s` if and only if `s` is not equal to any
shifted hook length of `S`. -/
theorem isBarCore_iff_shiftedHookLength {S : ShiftedYoungDiagram} {s : ℕ} :
    S.shape.IsBarCore s ↔ ∀ c ∈ S, S.shiftedHookLength c ≠ s := by
  rw [YoungDiagram.isBarCore_iff, and_iff_right S.isStrictPartition]
  simp only [barLengthsAt_eq, mem_rowShiftedHooks_iff, not_exists, not_and]
  exact ⟨fun H ⟨i, j⟩ hc ↦ H i j hc, fun H i j hc ↦ H (i, j) hc⟩

end ShiftedYoungDiagram

namespace YoungDiagram

private theorem isBarCore_c_induction {μ : YoungDiagram} (hμ : μ.IsStrictPartition) {s : ℕ}
    (hs : 0 < s) (ha : ∀ i, μ.rowLen i ≠ s) (hb : ∀ i, s < μ.rowLen i → ∃ j, μ.rowLen j =
      μ.rowLen i - s)
    (hbar : ∀ i, s ∉ μ.barLengthsAt i) :
    ∀ n : ℕ, ∀ i j : ℕ, μ.rowLen i + μ.rowLen j = n → 0 < μ.rowLen i → 0 < μ.rowLen j →
      s ∣ μ.rowLen i + μ.rowLen j → Even s ∧ μ.rowLen i % s = s / 2 ∧ μ.rowLen j % s = s / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hsum hi hj hdvd
    rcases eq_or_ne i j with rfl | hne
    · by_cases hgt : s < μ.rowLen i
      · obtain ⟨k, hk⟩ := hb i hgt
        have hk_pos : 0 < μ.rowLen k := by omega
        have hk_ne : μ.rowLen k ≠ s := ha k
        have hsum_k : μ.rowLen k + μ.rowLen k < n := by omega
        have hdvd_k : s ∣ μ.rowLen k + μ.rowLen k := by
          obtain ⟨m, hm⟩ := hdvd
          have h2s : 2 * s ≤ s * m := by omega
          have hm2 : 2 ≤ m := by nlinarith
          refine ⟨m - 2, ?_⟩
          calc μ.rowLen k + μ.rowLen k = s * m - 2 * s := by omega
            _ = s * m - s * 2 := by rw [mul_comm 2 s]
            _ = s * (m - 2) := (Nat.mul_sub_left_distrib s m 2).symm
        obtain ⟨heven, hmod, _⟩ := ih _ hsum_k k k rfl hk_pos hk_pos hdvd_k
        refine ⟨heven, ?_, ?_⟩
        all_goals
          have heq_row : μ.rowLen i = μ.rowLen k + s := by omega
          rw [heq_row, Nat.add_mod_right]
          exact hmod
      · have hlt : μ.rowLen i < s := lt_of_le_of_ne (not_lt.mp hgt) (ha i)
        obtain ⟨m, hm⟩ := hdvd
        have hm1 : m = 1 := by nlinarith
        rw [hm1, mul_one] at hm
        have heven : Even s := ⟨μ.rowLen i, by omega⟩
        have hdiv : μ.rowLen i = s / 2 := by omega
        rw [hdiv, Nat.mod_eq_of_lt (by omega)]
        exact ⟨heven, rfl, rfl⟩
    · wlog hij : i < j generalizing i j
      · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) hne.symm
        have := this j i (by omega) hj hi (by rw [add_comm]; exact hdvd) hne.symm hji
        exact ⟨this.1, this.2.2, this.2.1⟩
      have hji_lt : μ.rowLen j < μ.rowLen i :=
        (YoungDiagram.isStrictPartition_iff.mp hμ) i j hij hi
      by_cases hgt : s < μ.rowLen i
      · obtain ⟨k, hk⟩ := hb i hgt
        have hk_pos : 0 < μ.rowLen k := by omega
        have hdvd_k : s ∣ μ.rowLen k + μ.rowLen j := by
          obtain ⟨m, hm⟩ := hdvd
          have hm1 : 1 ≤ m := by nlinarith
          refine ⟨m - 1, ?_⟩
          have hs1 : s * 1 ≤ s * m := by omega
          calc μ.rowLen k + μ.rowLen j = s * m - s * 1 := by rw [mul_one]; omega
            _ = s * (m - 1) := (Nat.mul_sub_left_distrib s m 1).symm
        obtain ⟨heven, hmk, hmj⟩ := ih (μ.rowLen k + μ.rowLen j) (by omega) k j rfl hk_pos hj hdvd_k
        refine ⟨heven, ?_, hmj⟩
        have heq_row : μ.rowLen i = μ.rowLen k + s := by omega
        rw [heq_row, Nat.add_mod_right]
        exact hmk
      · have hlt : μ.rowLen i < s := lt_of_le_of_ne (not_lt.mp hgt) (ha i)
        obtain ⟨m, hm⟩ := hdvd
        have hm1 : m = 1 := by nlinarith
        rw [hm1, mul_one] at hm
        exfalso
        apply hbar i
        rw [barLengthsAt_def, Finset.mem_union]
        right
        exact Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hij, mem_iff_lt_colLen.mp
          (mem_iff_lt_rowLen.mpr hj)⟩, hm⟩

/-- **Wang--Yang characterization of $\overline{s}$-core partitions**: for $0 < s$ and a strict
partition `μ`, `μ` is an $\overline{s}$-core if and only if:
(a) no row length equals `s`,
(b) every row length strictly larger than `s` has `μ.rowLen i - s` also occurring as a row length,
and
(c) whenever `s ∣ μ.rowLen i + μ.rowLen j` for positive parts, `s` is even and both parts are
congruent to `s / 2` modulo `s`. -/
theorem isBarCore_iff_wangYang {μ : YoungDiagram} (hμ : μ.IsStrictPartition) {s : ℕ}
    (hs : 0 < s) :
    μ.IsBarCore s ↔
      (∀ i, μ.rowLen i ≠ s) ∧
        (∀ i, s < μ.rowLen i → ∃ j, μ.rowLen j = μ.rowLen i - s) ∧
        (∀ i j, 0 < μ.rowLen i → 0 < μ.rowLen j → s ∣ μ.rowLen i + μ.rowLen j →
          Even s ∧ μ.rowLen i % s = s / 2 ∧ μ.rowLen j % s = s / 2) := by
  refine ⟨fun hbar ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ ?_⟩
  · have hnot := (isBarCore_iff.mp hbar).2
    have ha : ∀ i, μ.rowLen i ≠ s := fun i heq ↦ by
      apply hnot i
      rw [barLengthsAt_def, Finset.mem_union, Finset.mem_sdiff]
      left
      refine ⟨Finset.mem_Icc.mpr ⟨hs, heq.symm.le⟩, fun himg ↦ ?_⟩
      obtain ⟨j, hj, hdiff⟩ := Finset.mem_image.mp himg
      have hj_pos : 0 < μ.rowLen j :=
        mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Finset.mem_Ioo.mp hj).2)
      omega
    have hb : ∀ i, s < μ.rowLen i → ∃ j, μ.rowLen j = μ.rowLen i - s := fun i hgt ↦ by
      by_contra! hno
      apply hnot i
      rw [barLengthsAt_def, Finset.mem_union, Finset.mem_sdiff]
      left
      refine ⟨Finset.mem_Icc.mpr ⟨hs, hgt.le⟩, fun himg ↦ ?_⟩
      obtain ⟨j, hj, hdiff⟩ := Finset.mem_image.mp himg
      have hj_pos : 0 < μ.rowLen j :=
        mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Finset.mem_Ioo.mp hj).2)
      have hj_lt : μ.rowLen j < μ.rowLen i :=
        (YoungDiagram.isStrictPartition_iff.mp hμ) i j (Finset.mem_Ioo.mp hj).1 (by omega)
      exact hno j (by omega)
    exact ⟨ha, hb, fun i j hi hj hdvd ↦
      isBarCore_c_induction hμ hs ha hb hnot (μ.rowLen i + μ.rowLen j) i j rfl hi hj hdvd⟩
  · refine isBarCore_iff.mpr ⟨hμ, fun i hmem ↦ ?_⟩
    rw [barLengthsAt_def, Finset.mem_union] at hmem
    rcases hmem with hsdiff | himg
    · obtain ⟨hicc, hnot⟩ := Finset.mem_sdiff.mp hsdiff
      have hle := (Finset.mem_Icc.mp hicc).2
      have hgt : s < μ.rowLen i := lt_of_le_of_ne hle (ha i).symm
      obtain ⟨j, hj⟩ := hb i hgt
      have hj_pos : 0 < μ.rowLen j := by omega
      have hij : i < j := by
        by_contra! hle2
        have := μ.rowLen_anti j i hle2
        omega
      apply hnot
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hij, mem_iff_lt_colLen.mp
        (mem_iff_lt_rowLen.mpr hj_pos)⟩, by omega⟩
    · obtain ⟨j, hj, hadd⟩ := Finset.mem_image.mp himg
      obtain ⟨hij, hjcol⟩ := Finset.mem_Ioo.mp hj
      have hj_pos : 0 < μ.rowLen j := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hjcol)
      have hi_pos : 0 < μ.rowLen i := lt_trans hj_pos
        ((YoungDiagram.isStrictPartition_iff.mp hμ) i j hij
          (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (hij.trans hjcol))))
      obtain ⟨⟨k, hk⟩, hmi, hmj⟩ := hc i j hi_pos hj_pos ⟨1, by omega⟩
      have hi_eq : μ.rowLen i = k := by
        have := hadd
        have hi_lt : μ.rowLen i < s := by omega
        have hk_eq : s / 2 = k := by omega
        rw [Nat.mod_eq_of_lt hi_lt, hk_eq] at hmi
        exact hmi
      have hj_eq : μ.rowLen j = k := by
        have hj_lt : μ.rowLen j < s := by omega
        have hk_eq : s / 2 = k := by omega
        rw [Nat.mod_eq_of_lt hj_lt, hk_eq] at hmj
        exact hmj
      have hlt := (YoungDiagram.isStrictPartition_iff.mp hμ) i j hij hi_pos
      omega

end YoungDiagram

namespace ShiftedYoungDiagram

private theorem isBarCore_exists_sub_mul {μ : YoungDiagram} (hμ : μ.IsStrictPartition) {s : ℕ}
    (hs : 0 < s) (hbar : μ.IsBarCore s) :
    ∀ m : ℕ, 1 ≤ m → ∀ i : ℕ, s * m ≤ μ.rowLen i →
      s * m < μ.rowLen i ∧ ∃ j : ℕ, μ.rowLen j = μ.rowLen i - s * m := by
  have hwy := (YoungDiagram.isBarCore_iff_wangYang hμ hs).mp hbar
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro i hle
    rw [mul_one] at hle ⊢
    have hlt : s < μ.rowLen i := lt_of_le_of_ne hle (hwy.1 i).symm
    exact ⟨hlt, hwy.2.1 i hlt⟩
  | succ m hm ih =>
    intro i hle
    have hsm_le : s * m ≤ μ.rowLen i := by nlinarith
    obtain ⟨_, j, hj⟩ := ih i hsm_le
    have hj_ge : s ≤ μ.rowLen j := by
      have : s * (m + 1) = s * m + s := by ring
      omega
    have hj_gt : s < μ.rowLen j := lt_of_le_of_ne hj_ge (hwy.1 j).symm
    obtain ⟨k, hk⟩ := hwy.2.1 j hj_gt
    have hk_pos : 0 < μ.rowLen k := by omega
    have hlt_succ : s * (m + 1) < μ.rowLen i := by
      have : s * (m + 1) = s * m + s := by ring
      omega
    refine ⟨hlt_succ, k, ?_⟩
    have : s * (m + 1) = s * m + s := by ring
    omega

private theorem isBarCore_exists_half_of_mod {μ : YoungDiagram} (hμ : μ.IsStrictPartition) {s : ℕ}
    (hs : 0 < s) (hbar : μ.IsBarCore s) (r : ℕ) (hpos : 0 < μ.rowLen r)
    (hmod : μ.rowLen r % s = s / 2) :
    ∃ r₀ : ℕ, μ.rowLen r₀ = s / 2 := by
  have hwy := (YoungDiagram.isBarCore_iff_wangYang hμ hs).mp hbar
  induction hv : μ.rowLen r using Nat.strong_induction_on generalizing r with
  | ind v ih =>
    by_cases hgt : s < v
    · obtain ⟨r', hr'⟩ := hwy.2.1 r (hv ▸ hgt)
      have hr'_pos : 0 < μ.rowLen r' := by omega
      have hmod' : μ.rowLen r' % s = s / 2 := by
        have heq : μ.rowLen r = μ.rowLen r' + s := by omega
        rw [heq, Nat.add_mod_right] at hmod
        exact hmod
      exact ih (μ.rowLen r') (by omega) r' hr'_pos hmod' rfl
    · refine ⟨r, ?_⟩
      have hne : v ≠ s := fun h ↦ hwy.1 r (hv.trans h)
      have hlt : v < s := lt_of_le_of_ne (not_lt.mp hgt) hne
      have hlt' : μ.rowLen r < s := hv ▸ hlt
      rw [Nat.mod_eq_of_lt hlt'] at hmod
      exact hmod

private theorem isBarCore_exists_three_half_of_gt {μ : YoungDiagram} (hμ : μ.IsStrictPartition)
    {k : ℕ} (hk : 0 < k) (hbar : μ.IsBarCore (2 * k)) (r : ℕ) (hgt : 2 * k < μ.rowLen r)
    (hmod : μ.rowLen r % (2 * k) = k) :
    ∃ r₀ : ℕ, μ.rowLen r₀ = 3 * k := by
  have hwy := (YoungDiagram.isBarCore_iff_wangYang hμ (by omega : 0 < 2 * k)).mp hbar
  induction hv : μ.rowLen r using Nat.strong_induction_on generalizing r with
  | ind v ih =>
    by_cases h3 : v = 3 * k
    · exact ⟨r, hv.trans h3⟩
    · have hv_ge : 5 * k ≤ v := by
        have hv_mod : v % (2 * k) = k := hv ▸ hmod
        have hdiv : v = 2 * k * (v / (2 * k)) + k := by
          have := Nat.div_add_mod v (2 * k)
          omega
        rcases hq : v / (2 * k) with _ | _ | q
        · rw [hq] at hdiv; omega
        · rw [hq] at hdiv; omega
        · rw [hq] at hdiv; nlinarith
      obtain ⟨r', hr'⟩ := hwy.2.1 r (hv ▸ hgt)
      have hgt' : 2 * k < μ.rowLen r' := by omega
      have hmod' : μ.rowLen r' % (2 * k) = k := by
        have heq : μ.rowLen r = μ.rowLen r' + 2 * k := by omega
        rw [heq, Nat.add_mod_right] at hmod
        exact hmod
      exact ih (μ.rowLen r') (by omega) r' hgt' hmod' rfl

/-- **Characterization of doubled distinct $s$-cores**: for `0 < s`, `S.doubled` is an $s$-core
if and only if `S.shape` is an $\overline{s}$-core and, when `s` is even, `s / 2` is not a part
of `S`. -/
theorem isCore_doubled_iff {S : ShiftedYoungDiagram} {s : ℕ} (hs : 0 < s) :
    S.doubled.IsCore s ↔ S.shape.IsBarCore s ∧ (Even s → ∀ i : ℕ, S.rowLen i ≠ s / 2) := by
  rw [isCore_doubled_iff_shiftedHookSet]
  refine ⟨fun ⟨hS, hdiag⟩ ↦ ⟨?_, fun ⟨k, hk⟩ i heq ↦ ?_⟩,
    fun ⟨hbar, heven⟩ ↦ ⟨fun h hh hdvd ↦ ?_, fun i hi hdvd ↦ ?_⟩⟩
  · rw [isBarCore_iff_shiftedHookLength]
    intro c hc heq
    exact hS _ (mem_shiftedHookSet_iff.mpr ⟨c, hc, heq⟩) (heq ▸ dvd_rfl)
  · have hi : i < S.numRows := rowLen_pos_iff_lt_numRows.mp (by omega)
    exact hdiag i hi ⟨1, by omega⟩
  · obtain ⟨c, hc, rfl⟩ := mem_shiftedHookSet_iff.mp hh
    have hlt_row : c.1 < S.numRows := rowLen_pos_iff_lt_numRows.mp (by
      have := mem_iff_lt_add_rowLen.mp hc; omega)
    have hin : S.shiftedHookLength c ∈ S.rowShiftedHooks c.1 :=
      mem_rowShiftedHooks_iff.mpr ⟨c.2, hc, rfl⟩
    rw [← barLengthsAt_eq] at hin
    rcases hdvd with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      have := shiftedHookLength_pos hc
      nlinarith
    have hsm_pos : 0 < s * m := Nat.mul_pos hs hm_pos
    rw [YoungDiagram.barLengthsAt_def, Finset.mem_union, Finset.mem_sdiff] at hin
    rcases hin with ⟨hicc, hnot⟩ | himg
    · have hle : s * m ≤ S.shape.rowLen c.1 := hm ▸ (Finset.mem_Icc.mp hicc).2
      obtain ⟨_, j, hj⟩ := isBarCore_exists_sub_mul S.isStrictPartition hs hbar m hm_pos c.1 hle
      have hj_pos : 0 < S.shape.rowLen j := by omega
      have hij : c.1 < j := by
        by_contra! hle2
        have := S.shape.rowLen_anti j c.1 hle2
        omega
      apply hnot
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hij,
        YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj_pos)⟩, by omega⟩
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp himg
      have hj_pos : 0 < S.shape.rowLen j :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
          (Finset.mem_Ioo.mp hj).2)
      have hi_pos : 0 < S.shape.rowLen c.1 := by
        rw [← rowLen_def]; exact rowLen_pos_iff_lt_numRows.mpr hlt_row
      have hwy := ((YoungDiagram.isBarCore_iff_wangYang S.isStrictPartition hs).mp hbar).2.2
        c.1 j hi_pos hj_pos ⟨m, by rw [heq, hm]⟩
      obtain ⟨heven_s, hmi, _⟩ := hwy
      obtain ⟨r₀, hr₀⟩ := isBarCore_exists_half_of_mod S.isStrictPartition hs hbar c.1 hi_pos hmi
      exact heven heven_s r₀ (by rw [rowLen_def, hr₀])
  · have hi_pos : 0 < S.shape.rowLen i := by
      rw [← rowLen_def]; exact rowLen_pos_iff_lt_numRows.mpr hi
    have hwy := (YoungDiagram.isBarCore_iff_wangYang S.isStrictPartition hs).mp hbar
    have hdvd2 : s ∣ S.shape.rowLen i + S.shape.rowLen i := by
      have : S.shape.rowLen i + S.shape.rowLen i = 2 * S.rowLen i := by rw [rowLen_def]; ring
      rwa [this]
    obtain ⟨heven_s, hmod, _⟩ := hwy.2.2 i i hi_pos hi_pos hdvd2
    obtain ⟨r₀, hr₀⟩ := isBarCore_exists_half_of_mod S.isStrictPartition hs hbar i hi_pos hmod
    exact heven heven_s r₀ (by rw [rowLen_def, hr₀])

/-- **Characterization of $s$-CSYDs**: for `0 < s`, `S` is an $s$-CSYD if and only if
`S.shape` is an $\overline{s}$-core and, when `s` is even, `3 * s / 2` is not a part of `S`. -/
theorem isCSYD_iff_isBarCore {S : ShiftedYoungDiagram} {s : ℕ} (hs : 0 < s) :
    S.IsCSYD s ↔ S.shape.IsBarCore s ∧ (Even s → ∀ i : ℕ, S.rowLen i ≠ 3 * s / 2) := by
  refine ⟨fun hcs ↦ ⟨isBarCore_iff_shiftedHookLength.mpr fun c hc heq ↦ hcs c hc (heq ▸ dvd_rfl),
    fun ⟨k, hk⟩ i hi_eq ↦ ?_⟩, fun ⟨hbar, heven⟩ c hc hdvd ↦ ?_⟩
  · have hbar : S.shape.IsBarCore s :=
      isBarCore_iff_shiftedHookLength.mpr fun c hc heq ↦ hcs c hc (heq ▸ dvd_rfl)
    have hs_eq : s = 2 * k := by omega
    have hgt : s < S.shape.rowLen i := by rw [← rowLen_def, hi_eq]; omega
    obtain ⟨j, hj⟩ := ((YoungDiagram.isBarCore_iff_wangYang S.isStrictPartition hs).mp hbar).2.1
      i hgt
    have hj_pos : 0 < S.shape.rowLen j := by rw [hj, ← rowLen_def, hi_eq]; omega
    have hrow_j : S.rowLen j = k := by rw [rowLen_def, hj, ← rowLen_def, hi_eq]; omega
    have hj_num : j < S.numRows := rowLen_pos_iff_lt_numRows.mp (by rw [hrow_j]; omega)
    have hij : i < j := by
      by_contra! hle
      have := S.rowLen_anti hle
      rw [hi_eq, hrow_j] at this
      omega
    have hadd := S.isStrictPartition.add_rowLen_le_of_le hij.le hj_pos
    rw [← rowLen_def, ← rowLen_def] at hadd
    have hmem : (i, j - 1) ∈ S := mem_iff_lt_add_rowLen.mpr ⟨by omega, by omega⟩
    have hhook := shiftedHookLength_eq_add_of_lt_numRows hmem (by omega : j - 1 + 1 < S.numRows)
    rw [Nat.sub_add_cancel (by omega)] at hhook
    apply hcs (i, j - 1) hmem
    rw [hhook, hi_eq, hrow_j, hs_eq]
    refine ⟨2, ?_⟩
    omega
  · have hlt_row : c.1 < S.numRows := rowLen_pos_iff_lt_numRows.mp (by
      have := mem_iff_lt_add_rowLen.mp hc; omega)
    have hin : S.shiftedHookLength c ∈ S.rowShiftedHooks c.1 :=
      mem_rowShiftedHooks_iff.mpr ⟨c.2, hc, rfl⟩
    rw [← barLengthsAt_eq] at hin
    rcases hdvd with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      have := shiftedHookLength_pos hc
      nlinarith
    have hsm_pos : 0 < s * m := Nat.mul_pos hs hm_pos
    rw [YoungDiagram.barLengthsAt_def, Finset.mem_union, Finset.mem_sdiff] at hin
    rcases hin with ⟨hicc, hnot⟩ | himg
    · have hle : s * m ≤ S.shape.rowLen c.1 := hm ▸ (Finset.mem_Icc.mp hicc).2
      obtain ⟨_, j, hj⟩ := isBarCore_exists_sub_mul S.isStrictPartition hs hbar m hm_pos c.1 hle
      have hj_pos : 0 < S.shape.rowLen j := by omega
      have hij : c.1 < j := by
        by_contra! hle2
        have := S.shape.rowLen_anti j c.1 hle2
        omega
      apply hnot
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hij,
        YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj_pos)⟩, by omega⟩
    · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp himg
      have hj_pos : 0 < S.shape.rowLen j :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
          (Finset.mem_Ioo.mp hj).2)
      have hi_pos : 0 < S.shape.rowLen c.1 := by
        rw [← rowLen_def]; exact rowLen_pos_iff_lt_numRows.mpr hlt_row
      have hwy := ((YoungDiagram.isBarCore_iff_wangYang S.isStrictPartition hs).mp hbar).2.2
        c.1 j hi_pos hj_pos ⟨m, by rw [heq, hm]⟩
      obtain ⟨⟨k, hk⟩, hmi, hmj⟩ := hwy
      have hs_eq : s = 2 * k := by omega
      have hk_pos : 0 < k := by omega
      have hij : c.1 < j := (Finset.mem_Ioo.mp hj).1
      have hlt_ji : S.shape.rowLen j < S.shape.rowLen c.1 :=
        (YoungDiagram.isStrictPartition_iff.mp S.isStrictPartition) c.1 j hij hi_pos
      have hm_ge2 : 2 ≤ m := by
        rcases eq_or_lt_of_le hm_pos with rfl | hm2
        · exfalso
          have hi_lt : S.shape.rowLen c.1 < 2 * k := by omega
          have hj_lt : S.shape.rowLen j < 2 * k := by omega
          rw [hs_eq, Nat.mod_eq_of_lt hi_lt] at hmi
          rw [hs_eq, Nat.mod_eq_of_lt hj_lt] at hmj
          omega
        · exact hm2
      have hi_gt : 2 * k < S.shape.rowLen c.1 := by
        have : S.shape.rowLen c.1 + S.shape.rowLen j ≥ 4 * k := by
          have : s * 2 ≤ s * m := Nat.mul_le_mul_left s hm_ge2
          omega
        omega
      subst hs_eq
      have hmi' : S.shape.rowLen c.1 % (2 * k) = k := by omega
      obtain ⟨r₀, hr₀⟩ := isBarCore_exists_three_half_of_gt S.isStrictPartition hk_pos hbar
        c.1 hi_gt hmi'
      exact heven ⟨k, two_mul k⟩ r₀ (by rw [rowLen_def, hr₀]; omega)

/-- For odd `s`, `S` is an $s$-CSYD if and only if `S.shape` is an $\overline{s}$-core. -/
theorem isCSYD_iff_isBarCore_of_odd {S : ShiftedYoungDiagram} {s : ℕ} (hs : 0 < s) (hodd : Odd s) :
    S.IsCSYD s ↔ S.shape.IsBarCore s := by
  rw [isCSYD_iff_isBarCore hs,
    and_iff_left (fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr hodd))]

/-- For odd `s`, `S.doubled` is a doubled distinct $s$-core if and only if `S.shape` is an
$\overline{s}$-core. -/
theorem isCore_doubled_iff_isBarCore_of_odd {S : ShiftedYoungDiagram} {s : ℕ} (hs : 0 < s)
    (hodd : Odd s) :
    S.doubled.IsCore s ↔ S.shape.IsBarCore s := by
  rw [isCore_doubled_iff hs,
    and_iff_left (fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr hodd))]

/-- Every doubled distinct $s$-core defines an $s$-CSYD, since `s / 2 ∉ S` implies `3 * s / 2 ∉ S`
by the Wang--Yang step condition. -/
theorem isCSYD_of_isCore_doubled {S : ShiftedYoungDiagram} {s : ℕ} (hs : 0 < s)
    (h : S.doubled.IsCore s) : S.IsCSYD s := by
  rw [isCore_doubled_iff hs] at h
  rw [isCSYD_iff_isBarCore hs]
  refine ⟨h.1, fun heven i hi ↦ ?_⟩
  have hgt : s < S.shape.rowLen i := by
    obtain ⟨k, rfl⟩ := heven
    rw [← rowLen_def, hi]; omega
  obtain ⟨j, hj⟩ := ((YoungDiagram.isBarCore_iff_wangYang S.isStrictPartition hs).mp h.1).2.1
    i hgt
  apply h.2 heven j
  obtain ⟨k, rfl⟩ := heven
  rw [rowLen_def, hj, ← rowLen_def, hi]
  omega

/-- Concrete non-vacuity and separation witness on $\lambda = (7, 6, 3, 2)$: its shifted diagram
is a $4$-bar-core and an $11$-CSYD / doubled distinct $11$-core, yet neither a $4$-CSYD nor a
doubled distinct $4$-core. -/
theorem witness_sevenSixThreeTwo :
    let hf : Antitone ![7, 6, 3, 2] := Fin.antitone_iff_succ_le.mpr (by decide)
    let hstrict : ∀ i j : Fin 4, i < j → 0 < (![7, 6, 3, 2] : Fin 4 → ℕ) i →
        (![7, 6, 3, 2] : Fin 4 → ℕ) j < (![7, 6, 3, 2] : Fin 4 → ℕ) i := by decide
    let S := ofRowLensFin ![7, 6, 3, 2] hf hstrict
    S.shape.IsBarCore 4 ∧ ¬ S.IsCSYD 4 ∧ ¬ S.doubled.IsCore 4 ∧
      S.IsCSYD 11 ∧ S.doubled.IsCore 11 := by
  intro hf hstrict S
  have hrow : ∀ k : ℕ, S.shape.rowLen k =
      match k with | 0 => 7 | 1 => 6 | 2 => 3 | 3 => 2 | _ => 0 := by
    intro k
    rw [← rowLen_def]
    rcases k with _ | _ | _ | _ | k
    · exact rowLen_ofRowLensFin _ _ _ 0
    · exact rowLen_ofRowLensFin _ _ _ 1
    · exact rowLen_ofRowLensFin _ _ _ 2
    · exact rowLen_ofRowLensFin _ _ _ 3
    · exact rowLen_ofRowLensFin_eq_zero_of_le _ _ _ (by omega)
  have hbar4 : S.shape.IsBarCore 4 := by
    rw [YoungDiagram.isBarCore_iff_wangYang S.isStrictPartition (by decide)]
    refine ⟨fun i ↦ ?_, fun i hgt ↦ ?_, fun i j hi hj hdvd ↦ ?_⟩
    · rcases i with _ | _ | _ | _ | i <;> simp [hrow]
    · rcases i with _ | _ | _ | _ | i
      · exact ⟨2, by simp [hrow]⟩
      · exact ⟨3, by simp [hrow]⟩
      all_goals simp [hrow] at hgt
    · rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
        simp only [hrow, Nat.reduceDiv] at hi hj hdvd ⊢ <;>
        first
        | omega
        | exact ⟨⟨2, rfl⟩, by decide, by decide⟩
  have hbar11 : S.shape.IsBarCore 11 := by
    rw [YoungDiagram.isBarCore_iff_wangYang S.isStrictPartition (by decide)]
    refine ⟨fun i ↦ ?_, fun i hgt ↦ ?_, fun i j hi hj hdvd ↦ ?_⟩
    · rcases i with _ | _ | _ | _ | i <;> simp [hrow]
    · rcases i with _ | _ | _ | _ | i <;> simp [hrow] at hgt
    · rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
        simp [hrow] at hi hj hdvd
  refine ⟨hbar4, fun hcs ↦ ?_, fun hdd ↦ ?_, ?_, ?_⟩
  · rw [isCSYD_iff_isBarCore (by decide)] at hcs
    exact hcs.2 ⟨2, rfl⟩ 1 (by rw [rowLen_def, hrow]; decide)
  · rw [isCore_doubled_iff (by decide)] at hdd
    exact hdd.2 ⟨2, rfl⟩ 3 (by rw [rowLen_def, hrow]; decide)
  · exact (isCSYD_iff_isBarCore_of_odd (by decide) (by decide)).mpr hbar11
  · exact (isCore_doubled_iff_isBarCore_of_odd (by decide) (by decide)).mpr hbar11

end ShiftedYoungDiagram

namespace Nat.Partition

/-- A partition `p : n.Partition` is an **$\overline{s}$-core** (`s`-bar-core) if its Young
diagram `YoungDiagram.ofPartition p` is an $\overline{s}$-core. -/
def IsBarCore {n : ℕ} (s : ℕ) (p : n.Partition) : Prop :=
  (YoungDiagram.ofPartition p).IsBarCore s

@[simp, grind =]
theorem isBarCore_iff {n : ℕ} {s : ℕ} {p : n.Partition} :
    p.IsBarCore s ↔ (YoungDiagram.ofPartition p).IsBarCore s := Iff.rfl

instance instDecidableIsBarCore {n : ℕ} (s : ℕ) (p : n.Partition) : Decidable (p.IsBarCore s) :=
  decidable_of_iff _ isBarCore_iff.symm

/-- A partition `p : n.Partition` is a **doubled distinct partition** if its Young diagram
`YoungDiagram.ofPartition p` is doubled distinct. -/
def IsDoubledDistinct {n : ℕ} (p : n.Partition) : Prop :=
  (YoungDiagram.ofPartition p).IsDoubledDistinct

@[simp, grind =]
theorem isDoubledDistinct_iff {n : ℕ} {p : n.Partition} :
    p.IsDoubledDistinct ↔ (YoungDiagram.ofPartition p).IsDoubledDistinct := Iff.rfl

instance instDecidableIsDoubledDistinct {n : ℕ} (p : n.Partition) :
    Decidable p.IsDoubledDistinct :=
  decidable_of_iff _ isDoubledDistinct_iff.symm

/-- A partition `p : n.Partition` is an **$s$-CSYD** if its Young diagram is strict and the
associated shifted Young diagram is an $s$-CSYD. -/
def IsCSYD {n : ℕ} (s : ℕ) (p : n.Partition) : Prop :=
  ∃ h : (YoungDiagram.ofPartition p).IsStrictPartition,
    (ShiftedYoungDiagram.equivStrictPartition.symm ⟨YoungDiagram.ofPartition p, h⟩).IsCSYD s

@[simp, grind =]
theorem isCSYD_iff {n : ℕ} {s : ℕ} {p : n.Partition} :
    p.IsCSYD s ↔ ∃ h : (YoungDiagram.ofPartition p).IsStrictPartition,
      (ShiftedYoungDiagram.equivStrictPartition.symm ⟨YoungDiagram.ofPartition p, h⟩).IsCSYD s :=
  Iff.rfl

end Nat.Partition


