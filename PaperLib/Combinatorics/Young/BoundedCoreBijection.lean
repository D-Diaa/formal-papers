module

public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.Combinatorics.Young.HookSum
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.VerticalStrip

/-!
# Bounded Partitions, $(k+1)$-Core Bijection, and $k$-Conjugation

This module formalizes the Lapointe–Morse bijection between $(k+1)$-core Young diagrams and
$k$-bounded Young diagrams (diagrams whose largest row length is at most $k$), together with the
induced size-preserving $k$-conjugation involution $\mu^{\omega(k)}$ and its compatibility with
top-row insertion and two-column shapes:

1. **Hook-length shifts under top-row insertion and small-hook row counts**:
   prepending a top row of length $m \ge \mu_0$ preserves all hook lengths in rows $i + 1$,
   shifts existing top-row hook lengths by $(m - \mu_0) + 1$, and introduces the hook lengths
   $1, \dots, m - \mu_0$ in the overhanging columns. Counting cells of hook length at most $k$ in
   each row defines `PaperLib.YoungDiagram.smallHookRowLen`, whose row sum equals the number of
   cells of the diagram with hook length at most $k$.
2. **$(k+1)$-core to $k$-bounded bijection**:
   when $\kappa$ is a $(k+1)$-core, `PaperLib.YoungDiagram.smallHookRowLen k κ` is antitone and
   bounded above by $k$, defining `PaperLib.YoungDiagram.coreToBounded`. Conversely, iterating the
   unique valid $(k+1)$-core top-row extension from the bottom row up defines
   `PaperLib.YoungDiagram.boundedToCore` and yields the canonical equivalence
   `PaperLib.YoungDiagram.coreEquivBounded`.
3. **Lapointe–Morse $k$-conjugation and vertical-strip stability**:
   `PaperLib.YoungDiagram.kConjugate` transposes the associated $(k+1)$-core and reads off its
   small-hook row lengths, establishing boundedness, involutivity, size preservation, agreement
   with ordinary transposition when all hook lengths are at most $k$, vertical-strip preservation
   under top-row insertion, and the closed formula on two-column $(2^a, 1^b)$ shapes at level
   $k = 2$.

## Main declarations

- `PaperLib.YoungDiagram.smallHookRowLen`, `PaperLib.YoungDiagram.coreToBounded`,
  `PaperLib.YoungDiagram.boundedToCore`, `PaperLib.YoungDiagram.coreEquivBounded`: small-hook
  row counts and the canonical equivalence between $(k+1)$-core Young diagrams and $k$-bounded
  Young diagrams.
- `PaperLib.YoungDiagram.kConjugate`, `PaperLib.YoungDiagram.rowLen_kConjugate_zero_le`,
  `PaperLib.YoungDiagram.kConjugate_kConjugate`, `PaperLib.YoungDiagram.card_kConjugate`,
  `PaperLib.YoungDiagram.kConjugate_eq_transpose_of_forall_hookLength_le`: Lapointe–Morse
  $k$-conjugation involution, size invariance, and small-hook reduction to
  `YoungDiagram.transpose`.
- `PaperLib.YoungDiagram.interlacedBy_insertRow`,
  `PaperLib.YoungDiagram.isVerticalStrip_kConjugate_insertRow`: prepending a row
  $a \in [\mu_0, k]$ produces a horizontal strip on $\mu$ and a vertical strip on
  $\mu^{\omega(k)}$.
- `PaperLib.YoungDiagram.twoOneDiagram`, `PaperLib.YoungDiagram.kConjugate_two_twoOneDiagram`:
  two-column Young diagrams $(2^a, 1^b)$ and their exact $2$-conjugation formula.
-/

public section

open scoped BigOperators Finset

namespace PaperLib.YoungDiagram

open _root_.YoungDiagram

/-! ### 1. Hook-length behavior under `insertRow` and small-hook row counts -/

private theorem hookLength_insertRow_succ {μ : YoungDiagram} {m : ℕ} (hm : μ.rowLen 0 ≤ m)
    {i j : ℕ} (hc : (i, j) ∈ μ) :
    (μ.insertRow m).hookLength (i + 1, j) = μ.hookLength (i, j) := by
  have hj_row : j < μ.rowLen i := mem_iff_lt_rowLen.mp hc
  have hi_col : i < μ.colLen j := mem_iff_lt_colLen.mp hc
  have hj_m : j < m := lt_of_lt_of_le hj_row ((μ.rowLen_anti 0 i i.zero_le).trans hm)
  simp only [hookLength_def, armLength_def, legLength_def, rowLen_insertRow_succ hm,
    colLen_insertRow, ite_eq_left hj_m]
  omega

private theorem hookLength_insertRow_zero_lt {μ : YoungDiagram} (s : ℕ) {j : ℕ}
    (hj : j < μ.rowLen 0) :
    (μ.insertRow (μ.rowLen 0 + s)).hookLength (0, j) = μ.hookLength (0, j) + s + 1 := by
  have hc : (0, j) ∈ μ := mem_iff_lt_rowLen.mpr hj
  have hcol : 0 < μ.colLen j := mem_iff_lt_colLen.mp hc
  have hj_m : j < μ.rowLen 0 + s := by omega
  simp only [hookLength_def, armLength_def, legLength_def,
    rowLen_insertRow_zero_of_le (Nat.le_add_right _ s), colLen_insertRow, ite_eq_left hj_m]
  omega

private theorem hookLength_insertRow_zero_ge {μ : YoungDiagram} (s : ℕ) {j : ℕ}
    (hj1 : μ.rowLen 0 ≤ j) (hj2 : j < μ.rowLen 0 + s) :
    (μ.insertRow (μ.rowLen 0 + s)).hookLength (0, j) = μ.rowLen 0 + s - j := by
  have hnot : (0, j) ∉ μ := fun hc ↦ not_lt_of_ge hj1 (mem_iff_lt_rowLen.mp hc)
  have hcol0 : μ.colLen j = 0 := by
    by_contra hne
    exact hnot (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
  simp only [hookLength_def, armLength_def, legLength_def,
    rowLen_insertRow_zero_of_le (Nat.le_add_right _ s), colLen_insertRow, ite_eq_left hj2, hcol0]
  omega

private theorem strictAntiOn_row_hookLength (μ : YoungDiagram) (i : ℕ) :
    StrictAntiOn (fun j ↦ μ.hookLength (i, j)) {j : ℕ | j < μ.rowLen i} := by
  intro j₁ hj₁ j₂ hj₂ hlt
  rw [Set.mem_ofPred_eq] at hj₁ hj₂
  have hc₁ : i < μ.colLen j₁ := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hj₁)
  have hc₂ : i < μ.colLen j₂ := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hj₂)
  have hanti : μ.colLen j₂ ≤ μ.colLen j₁ := μ.colLen_anti j₁ j₂ hlt.le
  simp only [hookLength_def, armLength_def, legLength_def]
  omega

/-- The number of cells in row $i$ of `κ` whose hook length in `κ` is at most $k$. -/
@[expose] def smallHookRowLen (k : ℕ) (κ : YoungDiagram) (i : ℕ) : ℕ :=
  ((Finset.range (κ.rowLen i)).filter fun j ↦ κ.hookLength (i, j) ≤ k).card

/-- Definitional formula for `PaperLib.YoungDiagram.smallHookRowLen`. -/
theorem smallHookRowLen_def (k : ℕ) (κ : YoungDiagram) (i : ℕ) :
    smallHookRowLen k κ i =
      ((Finset.range (κ.rowLen i)).filter fun j ↦ κ.hookLength (i, j) ≤ k).card := rfl

@[simp, grind =]
theorem smallHookRowLen_bot (k i : ℕ) : smallHookRowLen k ⊥ i = 0 := by
  simp [smallHookRowLen_def]

/-- Rows at or beyond `κ.colLen 0` have `smallHookRowLen` equal to $0$. -/
theorem smallHookRowLen_eq_zero_of_colLen_le (k : ℕ) {κ : YoungDiagram} {i : ℕ}
    (hi : κ.colLen 0 ≤ i) : smallHookRowLen k κ i = 0 := by
  rw [smallHookRowLen_def, rowLen_eq_zero_of_colLen_le hi, Finset.range_zero, Finset.filter_empty,
    Finset.card_empty]

/-- In every row $i$, `smallHookRowLen k κ i ≤ κ.rowLen i`. -/
theorem smallHookRowLen_le_rowLen (k : ℕ) (κ : YoungDiagram) (i : ℕ) :
    smallHookRowLen k κ i ≤ κ.rowLen i := by
  rw [smallHookRowLen_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- In every row $i$, `smallHookRowLen k κ i ≤ k`. -/
theorem smallHookRowLen_le (k : ℕ) (κ : YoungDiagram) (i : ℕ) :
    smallHookRowLen k κ i ≤ k := by
  rw [smallHookRowLen_def]
  let S := (Finset.range (κ.rowLen i)).filter fun j ↦ κ.hookLength (i, j) ≤ k
  have hmaps : Set.MapsTo (fun j ↦ κ.hookLength (i, j)) (↑S) (↑(Finset.Icc 1 k)) := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨κ.hookLength_pos (i, j), hj.2⟩
  have hinj : Set.InjOn (fun j ↦ κ.hookLength (i, j)) (↑S) := by
    refine (strictAntiOn_row_hookLength κ i).injOn.mono fun j hj ↦ ?_
    exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by simp)

private theorem smallHookRowLen_eq_card_sdiff_betaSet (k : ℕ) {κ : YoungDiagram} {i : ℕ}
    (hi : i < κ.colLen 0) :
    smallHookRowLen k κ i =
      ((Finset.Ico (κ.firstColHook i - k) (κ.firstColHook i)) \ κ.betaSet).card := by
  rw [smallHookRowLen_def]
  refine Finset.card_bij (fun j _ ↦ κ.firstColHook i - κ.hookLength (i, j))
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨hj_lt, hle⟩ := Finset.mem_filter.mp hj
    have hc : (i, j) ∈ κ := mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj_lt)
    have hpos : 0 < κ.hookLength (i, j) := κ.hookLength_pos (i, j)
    have hle_fc : κ.hookLength (i, j) ≤ κ.firstColHook i := hookLength_le_firstColHook hc
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      firstColHook_sub_hookLength_notMem_betaSet hc⟩
  · have hc₁ : (i, j₁) ∈ κ :=
      mem_iff_lt_rowLen.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1)
    have hc₂ : (i, j₂) ∈ κ :=
      mem_iff_lt_rowLen.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1)
    have h1 := hookLength_le_firstColHook hc₁
    have h2 := hookLength_le_firstColHook hc₂
    have hh : κ.hookLength (i, j₁) = κ.hookLength (i, j₂) := by omega
    exact (strictAntiOn_row_hookLength κ i).injOn (mem_iff_lt_rowLen.mp hc₁)
      (mem_iff_lt_rowLen.mp hc₂) hh
  · obtain ⟨hx_ico, hx_not⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hx_lo, hx_hi⟩ := Finset.mem_Ico.mp hx_ico
    set t := κ.firstColHook i - x
    have ht_pos : 0 < t := by omega
    have ht_le : t ≤ κ.firstColHook i := by omega
    have hsub_eq : κ.firstColHook i - t = x := by omega
    obtain ⟨j, hj_lt, hj_eq⟩ := exists_lt_rowLen_hookLength_eq_of_sub_notMem_betaSet hi ht_pos ht_le
      (hsub_eq ▸ hx_not)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, by omega⟩, by omega⟩

private theorem add_notMem_of_isStepOrderIdeal {k : ℕ} {B : Finset ℕ}
    (hB : IsStepOrderIdeal ({k + 1} : Set ℕ) B) {u : ℕ} (hu : u ∉ B) :
    u + (k + 1) ∉ B := by
  intro hmem
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [zero_add] at hmem
    exact (mem_stepComplementSet_singleton_iff.mp (hB.1 hmem)).2 dvd_rfl
  · have hlt : k + 1 < u + (k + 1) := by omega
    have hsub := hB.2 (u + (k + 1)) hmem (k + 1) (Set.mem_singleton _) hlt
    rw [Nat.add_sub_cancel] at hsub
    exact hu hsub

private theorem card_icc_sdiff_mono_of_isStepOrderIdeal {k : ℕ} {B : Finset ℕ}
    (hB : IsStepOrderIdeal ({k + 1} : Set ℕ) B) :
    Monotone (fun m ↦ ((Finset.Icc (m - k) m) \ B).card) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  by_cases hm : m < k
  · have h1 : m - k = 0 := by omega
    have h2 : m + 1 - k = 0 := by omega
    rw [h1, h2]
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff
      (Finset.Icc_subset_Icc_right (by omega)) (Finset.Subset.refl B))
  · push Not at hm
    set u := m - k
    have hnext : m + 1 - k = u + 1 := by omega
    rw [hnext]
    by_cases hu : u ∈ B
    · refine Finset.card_le_card fun x hx ↦ ?_
      obtain ⟨hx_icc, hx_not⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hx_lo, hx_hi⟩ := Finset.mem_Icc.mp hx_icc
      have hne : x ≠ u := fun h ↦ hx_not (h ▸ hu)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx_not⟩
    · have hm1_not : m + 1 ∉ B := by
        rw [show m + 1 = u + (k + 1) by omega]
        exact add_notMem_of_isStepOrderIdeal hB hu
      have h_ins1 : (Finset.Icc u m) \ B = insert u ((Finset.Icc (u + 1) m) \ B) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hlo, hhi⟩, hnot⟩
          rcases eq_or_lt_of_le hlo with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨hgt, hhi⟩, hnot⟩
        · rintro (rfl | ⟨⟨hlo, hhi⟩, hnot⟩)
          · exact ⟨⟨le_rfl, by omega⟩, hu⟩
          · exact ⟨⟨by omega, hhi⟩, hnot⟩
      have h_ins2 : (Finset.Icc (u + 1) (m + 1)) \ B =
          insert (m + 1) ((Finset.Icc (u + 1) m) \ B) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hlo, hhi⟩, hnot⟩
          rcases lt_or_eq_of_le hhi with hlt | rfl
          · exact Or.inr ⟨⟨hlo, by omega⟩, hnot⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨⟨hlo, hhi⟩, hnot⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hm1_not⟩
          · exact ⟨⟨hlo, by omega⟩, hnot⟩
      rw [h_ins1, h_ins2, Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp)]

/-- When `κ` is a $(k+1)$-core, `smallHookRowLen k κ` is antitone in the row index. -/
theorem antitone_smallHookRowLen_of_isCore {k : ℕ} {κ : YoungDiagram}
    (hκ : κ.IsCore (k + 1)) : Antitone (smallHookRowLen k κ) := by
  have hB : IsStepOrderIdeal ({k + 1} : Set ℕ) κ.betaSet := isCore_iff_isStepOrderIdeal.mp hκ
  intro i₁ i₂ hle
  by_cases hi₂ : i₂ < κ.colLen 0
  · have hi₁ : i₁ < κ.colLen 0 := lt_of_le_of_lt hle hi₂
    rw [smallHookRowLen_eq_card_sdiff_betaSet k hi₁, smallHookRowLen_eq_card_sdiff_betaSet k hi₂]
    have h_eq (r : ℕ) (hr : r < κ.colLen 0) :
        (Finset.Ico (κ.firstColHook r - k) (κ.firstColHook r)) \ κ.betaSet =
          (Finset.Icc (κ.firstColHook r - k) (κ.firstColHook r)) \ κ.betaSet := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Icc]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2.le⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, ?_⟩, h3⟩⟩
      exact lt_of_le_of_ne h2 fun hx ↦ h3 (hx ▸ firstColHook_mem_betaSet hr)
    rw [h_eq i₁ hi₁, h_eq i₂ hi₂]
    have hfc : κ.firstColHook i₂ ≤ κ.firstColHook i₁ := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (firstColHook_lt_firstColHook hlt hi₂).le
    exact card_icc_sdiff_mono_of_isStepOrderIdeal hB hfc
  · rw [smallHookRowLen_eq_zero_of_colLen_le k (not_lt.mp hi₂)]
    exact Nat.zero_le _

/-- Maps a Young diagram `κ` to the diagram with row lengths `smallHookRowLen k κ` when antitone
(in particular for every $(k+1)$-core), and `⊥` otherwise. -/
@[expose] def coreToBounded (k : ℕ) (κ : YoungDiagram) : YoungDiagram :=
  if h : Antitone (fun i : Fin (κ.colLen 0) ↦ smallHookRowLen k κ i) then
    ofRowLensFin (fun i : Fin (κ.colLen 0) ↦ smallHookRowLen k κ i) h
  else ⊥

/-- Definitional formula for `PaperLib.YoungDiagram.coreToBounded`. -/
theorem coreToBounded_def (k : ℕ) (κ : YoungDiagram) :
    coreToBounded k κ =
      if h : Antitone (fun i : Fin (κ.colLen 0) ↦ smallHookRowLen k κ i) then
        ofRowLensFin (fun i : Fin (κ.colLen 0) ↦ smallHookRowLen k κ i) h
      else ⊥ := rfl

@[simp, grind =]
theorem coreToBounded_bot (k : ℕ) : coreToBounded k ⊥ = ⊥ := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [coreToBounded_def]
  split_ifs with hant
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ hant (by simp), rowLen_bot]
  · rfl

/-- For every $(k+1)$-core `κ` and row index $i$, row $i$ of `coreToBounded k κ` has length
`smallHookRowLen k κ i`. -/
@[grind =]
theorem rowLen_coreToBounded_of_isCore {k : ℕ} {κ : YoungDiagram} (hκ : κ.IsCore (k + 1))
    (i : ℕ) : (coreToBounded k κ).rowLen i = smallHookRowLen k κ i := by
  have hant : Antitone (fun r : Fin (κ.colLen 0) ↦ smallHookRowLen k κ r) :=
    fun r₁ r₂ hle ↦ antitone_smallHookRowLen_of_isCore hκ hle
  rw [coreToBounded_def, dite_eq_left hant]
  by_cases hi : i < κ.colLen 0
  · exact rowLen_ofRowLensFin _ hant ⟨i, hi⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ hant (not_lt.mp hi),
      smallHookRowLen_eq_zero_of_colLen_le k (not_lt.mp hi)]

/-- Every diagram in the image of `coreToBounded k` is $k$-bounded (`rowLen 0 ≤ k`). -/
theorem rowLen_coreToBounded_zero_le (k : ℕ) (κ : YoungDiagram) :
    (coreToBounded k κ).rowLen 0 ≤ k := by
  rw [coreToBounded_def]
  split_ifs with hant
  · by_cases h0 : 0 < κ.colLen 0
    · rw [rowLen_ofRowLensFin _ hant ⟨0, h0⟩]
      exact smallHookRowLen_le k κ 0
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ hant (not_lt.mp h0)]
      exact Nat.zero_le k
  · simp

/-- For every $(k+1)$-core `κ`, the size of `coreToBounded k κ` equals the number of cells of `κ`
with hook length at most $k$. -/
theorem card_coreToBounded_of_isCore {k : ℕ} {κ : YoungDiagram} (hκ : κ.IsCore (k + 1)) :
    (coreToBounded k κ).card = (κ.cells.filter fun c ↦ κ.hookLength c ≤ k).card := by
  have hant : Antitone (fun r : Fin (κ.colLen 0) ↦ smallHookRowLen k κ r) :=
    fun r₁ r₂ hle ↦ antitone_smallHookRowLen_of_isCore hκ hle
  rw [coreToBounded_def, dite_eq_left hant, card_ofRowLensFin,
    Fin.sum_univ_eq_sum_range (fun i ↦ smallHookRowLen k κ i) (κ.colLen 0),
    κ.card_filter_cells (fun c ↦ κ.hookLength c ≤ k) le_rfl]
  rfl

/-- For every $(k+1)$-core `κ` with $k \ge 1$, `PaperLib.YoungDiagram.coreToBounded k κ` has the
same number of non-empty rows (`colLen 0`) as `κ`. -/
theorem colLen_coreToBounded_zero_of_isCore {k : ℕ} (hk : 1 ≤ k) {κ : YoungDiagram}
    (hκ : κ.IsCore (k + 1)) : (coreToBounded k κ).colLen 0 = κ.colLen 0 := by
  apply le_antisymm
  · rw [← not_lt, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_coreToBounded_of_isCore hκ,
      smallHookRowLen_eq_zero_of_colLen_le k le_rfl]
    exact Nat.lt_irrefl 0
  · by_cases h0 : κ.colLen 0 = 0
    · omega
    · have hlast : κ.colLen 0 - 1 < κ.colLen 0 := by omega
      have hrow_pos : 0 < κ.rowLen (κ.colLen 0 - 1) :=
        mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlast)
      set j := κ.rowLen (κ.colLen 0 - 1) - 1
      have hj : j < κ.rowLen (κ.colLen 0 - 1) := by omega
      have hc : (κ.colLen 0 - 1, j) ∈ κ := mem_iff_lt_rowLen.mpr hj
      have hcol_le : κ.colLen j ≤ κ.colLen 0 := κ.colLen_anti 0 j j.zero_le
      have hcol_gt : κ.colLen 0 - 1 < κ.colLen j := mem_iff_lt_colLen.mp hc
      have hhook1 : κ.hookLength (κ.colLen 0 - 1, j) = 1 := by
        simp only [hookLength_def, armLength_def, legLength_def]
        omega
      have hsh_pos : 0 < (coreToBounded k κ).rowLen (κ.colLen 0 - 1) := by
        rw [rowLen_coreToBounded_of_isCore hκ, smallHookRowLen_def, Finset.card_pos]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by rw [hhook1]; exact hk⟩⟩
      have hmem' : (κ.colLen 0 - 1, 0) ∈ coreToBounded k κ := mem_iff_lt_rowLen.mpr hsh_pos
      have hlt' : κ.colLen 0 - 1 < (coreToBounded k κ).colLen 0 := mem_iff_lt_colLen.mp hmem'
      omega

/-! ### 2. Bottom-up reconstruction `boundedToCore` and the Lapointe–Morse equivalence -/

private def rowZeroHooks (κ : YoungDiagram) : Finset ℕ :=
  (Finset.range (κ.rowLen 0)).image fun j ↦ κ.hookLength (0, j)

private theorem zero_notMem_rowZeroHooks (κ : YoungDiagram) : 0 ∉ rowZeroHooks κ := by
  rw [rowZeroHooks, Finset.mem_image]
  rintro ⟨j, _, hj⟩
  exact (κ.hookLength_pos (0, j)).ne' hj

private theorem sub_mem_rowZeroHooks_of_isCore {d : ℕ} {κ : YoungDiagram} (hκ : κ.IsCore d)
    {t : ℕ} (ht : t ∈ rowZeroHooks κ) (hd : d < t) : t - d ∈ rowZeroHooks κ := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simpa using ht
  obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp ht
  subst hjt
  have hj_lt : j < κ.rowLen 0 := Finset.mem_range.mp hj
  have hc : (0, j) ∈ κ := mem_iff_lt_rowLen.mpr hj_lt
  have h0_lt : 0 < κ.colLen 0 := lt_colLen_zero_of_mem hc
  set H := κ.hookLength (0, j)
  set F := κ.firstColHook 0
  have hle_fc : H ≤ F := hookLength_le_firstColHook hc
  have hnot_beta : F - H ∉ κ.betaSet := firstColHook_sub_hookLength_notMem_betaSet hc
  obtain ⟨hndvd, hsub_beta⟩ := (isCore_iff_betaSet (Nat.pos_of_ne_zero hd0)).mp hκ
  have hnot_beta' : F - (H - d) ∉ κ.betaSet := by
    intro hmem
    have hne_d : F - (H - d) ≠ d := fun heq ↦ by rw [heq] at hmem; exact hndvd d hmem dvd_rfl
    have hgt : d < F - (H - d) := by omega
    have hsub := hsub_beta _ hmem hgt
    rw [show F - (H - d) - d = F - H by omega] at hsub
    exact hnot_beta hsub
  obtain ⟨j', hj'_lt, hj'_eq⟩ := exists_lt_rowLen_hookLength_eq_of_sub_notMem_betaSet h0_lt
    (by omega) (by omega) hnot_beta'
  exact Finset.mem_image.mpr ⟨j', Finset.mem_range.mpr hj'_lt, hj'_eq⟩

private theorem isCore_insertRow_iff {k s : ℕ} (hs : s ≤ k) {κ : YoungDiagram}
    (hκ : κ.IsCore (k + 1)) :
    (κ.insertRow (κ.rowLen 0 + s)).IsCore (k + 1) ↔ k - s ∉ rowZeroHooks κ := by
  constructor
  · intro hins hmem
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem
    have hj_lt : j < κ.rowLen 0 := Finset.mem_range.mp hj
    have hc : (0, j) ∈ κ.insertRow (κ.rowLen 0 + s) :=
      mem_iff_lt_rowLen.mpr (by rw [rowLen_insertRow_zero_of_le (Nat.le_add_right _ s)]; omega)
    have hh := hookLength_insertRow_zero_lt s hj_lt
    rw [hj_eq, show k - s + s + 1 = k + 1 by omega] at hh
    exact isCore_iff.mp hins (0, j) hc (hh ▸ dvd_rfl)
  · intro hnot
    rw [isCore_iff]
    rintro ⟨i, j⟩ hc hdvd
    cases i with
    | zero =>
      have hj_lt : j < κ.rowLen 0 + s := by
        have h1 := mem_iff_lt_rowLen.mp hc
        rwa [rowLen_insertRow_zero_of_le (Nat.le_add_right _ s)] at h1
      by_cases hj0 : j < κ.rowLen 0
      · rw [hookLength_insertRow_zero_lt s hj0] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        have ht_mem : κ.hookLength (0, j) ∈ rowZeroHooks κ :=
          Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj0, rfl⟩
        rcases q with _ | q'
        · simp at hq
        · have hrem : ∀ m : ℕ, ∀ t ∈ rowZeroHooks κ, t + s + 1 = (k + 1) * (m + 1) → False := by
            intro m
            induction m with
            | zero =>
              intro t ht heq
              simp only [zero_add, mul_one] at heq
              have hnd : ¬ (k + 1 ∣ t) := by
                obtain ⟨j', hj', hjt⟩ := Finset.mem_image.mp ht
                subst hjt
                exact isCore_iff.mp hκ (0, j') (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj'))
              have hne0 : t ≠ k + 1 := fun h ↦ hnd (h ▸ dvd_rfl)
              have hks : t = k - s := by omega
              exact hnot (hks ▸ ht)
            | succ m ih =>
              intro t ht heq
              have hnd : ¬ (k + 1 ∣ t) := by
                obtain ⟨j', hj', hjt⟩ := Finset.mem_image.mp ht
                subst hjt
                exact isCore_iff.mp hκ (0, j') (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj'))
              have hne_k1 : t ≠ k + 1 := fun h ↦ hnd (h ▸ dvd_rfl)
              set P := (k + 1) * (m + 1)
              have hP_ge : k + 1 ≤ P := Nat.le_mul_of_pos_right (k + 1) (Nat.succ_pos m)
              have heq' : t + s + 1 = P + (k + 1) := by
                dsimp only [P]
                calc t + s + 1 = (k + 1) * ((m + 1) + 1) := heq
                  _ = (k + 1) * (m + 1) + (k + 1) := Nat.mul_succ (k + 1) (m + 1)
              have hgt : k + 1 < t := by omega
              exact ih (t - (k + 1)) (sub_mem_rowZeroHooks_of_isCore hκ ht hgt) (by omega)
          exact hrem q' _ ht_mem hq
      · push Not at hj0
        rw [hookLength_insertRow_zero_ge s hj0 hj_lt] at hdvd
        have h1 : 0 < κ.rowLen 0 + s - j := by omega
        have h2 : κ.rowLen 0 + s - j ≤ k := by omega
        exact Nat.not_dvd_of_pos_of_lt h1 (by omega) hdvd
    | succ i =>
      have hc' : (i, j) ∈ κ := by
        rw [mem_iff_lt_rowLen, rowLen_insertRow_succ (Nat.le_add_right _ s)] at hc
        exact mem_iff_lt_rowLen.mpr hc
      rw [hookLength_insertRow_succ (Nat.le_add_right _ s) hc'] at hdvd
      exact isCore_iff.mp hκ (i, j) hc' hdvd

private def extCount (k : ℕ) (κ : YoungDiagram) (s : ℕ) : ℕ :=
  s + ((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + s + 1 ≤ k).card

private theorem smallHookRowLen_insertRow_zero (k s : ℕ) (hs : s ≤ k) (κ : YoungDiagram) :
    smallHookRowLen k (κ.insertRow (κ.rowLen 0 + s)) 0 = extCount k κ s := by
  rw [smallHookRowLen_def, rowLen_insertRow_zero_of_le (Nat.le_add_right _ s),
    Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (κ.rowLen 0))
      (Nat.le_add_right _ s), Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.Ico_disjoint_Ico_consecutive 0 (κ.rowLen 0) (κ.rowLen 0 + s))),
    ← Finset.range_eq_Ico]
  have hleft : ((Finset.range (κ.rowLen 0)).filter
      fun j ↦ (κ.insertRow (κ.rowLen 0 + s)).hookLength (0, j) ≤ k) =
      (Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + s + 1 ≤ k := by
    refine Finset.filter_congr fun j hj ↦ ?_
    rw [hookLength_insertRow_zero_lt s (Finset.mem_range.mp hj)]
  have hright : ((Finset.Ico (κ.rowLen 0) (κ.rowLen 0 + s)).filter
      fun j ↦ (κ.insertRow (κ.rowLen 0 + s)).hookLength (0, j) ≤ k) =
      Finset.Ico (κ.rowLen 0) (κ.rowLen 0 + s) := by
    refine Finset.filter_true_of_mem fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    rw [hookLength_insertRow_zero_ge s hj1 hj2]
    omega
  rw [hleft, hright, Nat.card_Ico, Nat.add_sub_cancel_left, add_comm, extCount]

private theorem smallHookRowLen_insertRow_succ (k : ℕ) {κ : YoungDiagram} {m : ℕ}
    (hm : κ.rowLen 0 ≤ m) (i : ℕ) :
    smallHookRowLen k (κ.insertRow m) (i + 1) = smallHookRowLen k κ i := by
  rw [smallHookRowLen_def, smallHookRowLen_def, rowLen_insertRow_succ hm]
  refine congrArg Finset.card (Finset.filter_congr fun j hj ↦ ?_)
  rw [hookLength_insertRow_succ hm (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))]

private theorem extCount_succ (k : ℕ) (κ : YoungDiagram) {s : ℕ} (hs : s < k) :
    extCount k κ (s + 1) = extCount k κ s + if k - (s + 1) ∈ rowZeroHooks κ then 0 else 1 := by
  have hsub : ((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + (s + 1) + 1 ≤ k) ⊆
      (Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + s + 1 ≤ k :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
      by have := (Finset.mem_filter.mp hj).2; omega⟩
  have hsdiff_card :
      (((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + s + 1 ≤ k) \
      ((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + (s + 1) + 1 ≤ k)).card =
      if k - (s + 1) ∈ rowZeroHooks κ then 1 else 0 := by
    have heq : (((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + s + 1 ≤ k) \
        ((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + (s + 1) + 1 ≤ k)) =
        (Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) = k - (s + 1) := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
      omega
    rw [heq]
    split_ifs with hmem
    · obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.mem_image.mp hmem
      rw [Finset.card_eq_one]
      refine ⟨j₀, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨hj₀, hj₀_eq⟩, fun j hj ↦ ?_⟩⟩
      obtain ⟨hj_r, hj_eq⟩ := Finset.mem_filter.mp hj
      exact (strictAntiOn_row_hookLength κ 0).injOn (Finset.mem_range.mp hj_r)
        (Finset.mem_range.mp hj₀) (hj_eq.trans hj₀_eq.symm)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hcontra
      exact hmem (Finset.mem_image.mpr ⟨j, hj, hcontra⟩)
  have hcard_le := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff_card] at hcard_le
  dsimp only [extCount]
  split_ifs at hcard_le ⊢ <;> omega

private theorem extCount_k (k : ℕ) (κ : YoungDiagram) : extCount k κ k = k := by
  rw [extCount, show ((Finset.range (κ.rowLen 0)).filter
    fun j ↦ κ.hookLength (0, j) + k + 1 ≤ k) = ∅ from
      Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by omega,
    Finset.card_empty, add_zero]

private theorem extCount_zero_add (k : ℕ) (κ : YoungDiagram) :
    extCount k κ 0 + (if k ∈ rowZeroHooks κ then 1 else 0) = smallHookRowLen k κ 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_right (zero_notMem_rowZeroHooks κ), add_zero, extCount, smallHookRowLen_def,
      zero_add]
    have h1 : ((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + 0 + 1 ≤ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ by omega
    have h2 : ((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) ≤ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ by have := κ.hookLength_pos (0, j); omega
    rw [h1, h2]
  · have hsub : ((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + 1 ≤ k) ⊆
        (Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) ≤ k :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
        by have := (Finset.mem_filter.mp hj).2; omega⟩
    have hsdiff : (((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) ≤ k) \
        ((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + 1 ≤ k)).card =
        if k ∈ rowZeroHooks κ then 1 else 0 := by
      have heq : (((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) ≤ k) \
          ((Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) + 1 ≤ k)) =
          (Finset.range (κ.rowLen 0)).filter fun j ↦ κ.hookLength (0, j) = k := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
        omega
      rw [heq]
      split_ifs with hmem
      · obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.mem_image.mp hmem
        rw [Finset.card_eq_one]
        refine ⟨j₀, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨hj₀, hj₀_eq⟩, fun j hj ↦ ?_⟩⟩
        obtain ⟨hj_r, hj_eq⟩ := Finset.mem_filter.mp hj
        exact (strictAntiOn_row_hookLength κ 0).injOn (Finset.mem_range.mp hj_r)
          (Finset.mem_range.mp hj₀) (hj_eq.trans hj₀_eq.symm)
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j hj hcontra
        exact hmem (Finset.mem_image.mpr ⟨j, hj, hcontra⟩)
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [hsdiff] at hcard
    dsimp only [extCount, smallHookRowLen]
    simp only [zero_add, add_zero]
    omega

private theorem extCount_mono (k : ℕ) (κ : YoungDiagram) :
    MonotoneOn (extCount k κ) (Set.Iic k) := by
  intro x _ y hy hxy
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ihd =>
    have hdk : d < k := lt_of_lt_of_le (Nat.lt_succ_self d) hy
    have hstep := extCount_succ k κ hdk
    exact (ihd hdk.le).trans (by omega)

private theorem exists_unique_valid_shift (k : ℕ) (κ : YoungDiagram) {a : ℕ}
    (ha_lo : smallHookRowLen k κ 0 ≤ a) (ha_hi : a ≤ k) :
    ∃! s : ℕ, s ≤ k ∧ k - s ∉ rowZeroHooks κ ∧ extCount k κ s = a := by
  have hex : ∃ s ≤ k, k - s ∉ rowZeroHooks κ ∧ extCount k κ s = a := by
    suffices ∀ rem : ℕ, ∀ m : ℕ, m + rem = k →
        (extCount k κ m + if k - m ∈ rowZeroHooks κ then 1 else 0) ≤ a →
        ∃ s, m ≤ s ∧ s ≤ k ∧ k - s ∉ rowZeroHooks κ ∧ extCount k κ s = a by
      obtain ⟨s, _, hs_k, hnot, heq⟩ := this k 0 (zero_add k) (by
        rw [Nat.sub_zero, extCount_zero_add]; exact ha_lo)
      exact ⟨s, hs_k, hnot, heq⟩
    intro rem
    induction rem with
    | zero =>
      intro m hm hbound
      obtain rfl : k = m := by omega
      rw [Nat.sub_self, ite_eq_right (zero_notMem_rowZeroHooks κ), add_zero, extCount_k] at hbound
      have ha_eq : a = k := le_antisymm ha_hi hbound
      exact ⟨k, le_rfl, le_rfl, (Nat.sub_self k).symm ▸ zero_notMem_rowZeroHooks κ,
        ha_eq ▸ extCount_k k κ⟩
    | succ rem ih =>
      intro m hm hbound
      have hmk : m < k := by omega
      by_cases hmem : k - m ∈ rowZeroHooks κ
      · rw [ite_eq_left hmem] at hbound
        have hstep := extCount_succ k κ hmk
        obtain ⟨s, hms, hsk, hnot, heq⟩ :=
          ih (m + 1) (by omega) (by rw [hstep]; split_ifs <;> omega)
        exact ⟨s, by omega, hsk, hnot, heq⟩
      · rw [ite_eq_right hmem, add_zero] at hbound
        rcases eq_or_lt_of_le hbound with rfl | hlt
        · exact ⟨m, le_rfl, hmk.le, hmem, rfl⟩
        · have hstep := extCount_succ k κ hmk
          obtain ⟨s, hms, hsk, hnot, heq⟩ :=
            ih (m + 1) (by omega) (by rw [hstep]; split_ifs <;> omega)
          exact ⟨s, by omega, hsk, hnot, heq⟩
  obtain ⟨s₀, hs₀_k, hs₀_not, hs₀_eq⟩ := hex
  refine ⟨s₀, ⟨hs₀_k, hs₀_not, hs₀_eq⟩, fun s₁ ⟨hs₁_k, hs₁_not, hs₁_eq⟩ ↦ ?_⟩
  have hlt_imp :
      ∀ u v, u < v → v ≤ k → k - v ∉ rowZeroHooks κ → extCount k κ u < extCount k κ v := by
    intro u v huv hvk hvnot
    have hmono := extCount_mono k κ (Set.mem_Iic.mpr (by omega : u ≤ k))
      (Set.mem_Iic.mpr (by omega : v - 1 ≤ k)) (by omega : u ≤ v - 1)
    have hstep := extCount_succ k κ (by omega : v - 1 < k)
    rw [show v - 1 + 1 = v by omega, ite_eq_right hvnot] at hstep
    omega
  rcases lt_trichotomy s₁ s₀ with hlt | rfl | hgt
  · exact False.elim ((hlt_imp s₁ s₀ hlt hs₀_k hs₀_not).ne (hs₁_eq.trans hs₀_eq.symm))
  · rfl
  · exact False.elim ((hlt_imp s₀ s₁ hgt hs₁_k hs₁_not).ne (hs₀_eq.trans hs₁_eq.symm))

private noncomputable def coreStepShift (k : ℕ) (κ : YoungDiagram) (a : ℕ) : ℕ :=
  if h : smallHookRowLen k κ 0 ≤ a ∧ a ≤ k then
    (exists_unique_valid_shift k κ h.1 h.2).choose
  else k

private theorem coreStepShift_spec {k : ℕ} {κ : YoungDiagram} {a : ℕ}
    (ha_lo : smallHookRowLen k κ 0 ≤ a) (ha_hi : a ≤ k) :
    coreStepShift k κ a ≤ k ∧
      k - coreStepShift k κ a ∉ rowZeroHooks κ ∧
      extCount k κ (coreStepShift k κ a) = a := by
  have h : smallHookRowLen k κ 0 ≤ a ∧ a ≤ k := ⟨ha_lo, ha_hi⟩
  rw [coreStepShift, dite_eq_left h]
  exact (exists_unique_valid_shift k κ ha_lo ha_hi).choose_spec.1

private theorem coreStepShift_unique {k : ℕ} {κ : YoungDiagram} {a s : ℕ}
    (ha_lo : smallHookRowLen k κ 0 ≤ a) (ha_hi : a ≤ k)
    (hs_k : s ≤ k) (hs_not : k - s ∉ rowZeroHooks κ) (hs_eq : extCount k κ s = a) :
    s = coreStepShift k κ a := by
  have h : smallHookRowLen k κ 0 ≤ a ∧ a ≤ k := ⟨ha_lo, ha_hi⟩
  rw [coreStepShift, dite_eq_left h]
  exact (exists_unique_valid_shift k κ ha_lo ha_hi).choose_spec.2 s ⟨hs_k, hs_not, hs_eq⟩

private noncomputable def boundedToCoreAux (k : ℕ) : ℕ → YoungDiagram → YoungDiagram
  | 0, _ => ⊥
  | n + 1, μ =>
    let κ := boundedToCoreAux k n μ.eraseFirstRow
    let a := max (smallHookRowLen k κ 0) (min (μ.rowLen 0) k)
    κ.insertRow (κ.rowLen 0 + coreStepShift k κ a)

private theorem boundedToCoreAux_bot (k : ℕ) : ∀ n : ℕ, boundedToCoreAux k n ⊥ = ⊥
  | 0 => rfl
  | n + 1 => by
    simp only [boundedToCoreAux, eraseFirstRow_bot, boundedToCoreAux_bot k n, rowLen_bot,
      smallHookRowLen_bot, Nat.zero_min, max_self, zero_add]
    have hs0 : coreStepShift k ⊥ 0 = 0 :=
      (coreStepShift_unique (by simp) (Nat.zero_le k) (Nat.zero_le k)
        (by rw [Nat.sub_zero, rowZeroHooks]; simp) (by simp [extCount])).symm
    rw [hs0, insertRow_zero]

private theorem boundedToCoreAux_eq_of_ge (k : ℕ) :
    ∀ {n₁ n₂ : ℕ} {μ : YoungDiagram}, μ.colLen 0 ≤ n₁ → μ.colLen 0 ≤ n₂ →
      boundedToCoreAux k n₁ μ = boundedToCoreAux k n₂ μ
  | 0, n₂, μ, h₁, _ => by
    obtain rfl : μ = ⊥ := colLen_zero_eq_zero_iff.mp (Nat.le_zero.mp h₁)
    exact (boundedToCoreAux_bot k n₂).symm
  | n₁ + 1, 0, μ, _, h₂ => by
    obtain rfl : μ = ⊥ := colLen_zero_eq_zero_iff.mp (Nat.le_zero.mp h₂)
    exact boundedToCoreAux_bot k (n₁ + 1)
  | n₁ + 1, n₂ + 1, μ, h₁, h₂ => by
    simp only [boundedToCoreAux]
    have he₁ : μ.eraseFirstRow.colLen 0 ≤ n₁ := by rw [colLen_eraseFirstRow]; omega
    have he₂ : μ.eraseFirstRow.colLen 0 ≤ n₂ := by rw [colLen_eraseFirstRow]; omega
    rw [boundedToCoreAux_eq_of_ge k he₁ he₂]

/-- Constructs the $(k+1)$-core Young diagram associated to a $k$-bounded Young diagram `μ` by
iterated bottom-up $(k+1)$-core top-row insertion. -/
noncomputable def boundedToCore (k : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  boundedToCoreAux k (μ.colLen 0) μ

private theorem boundedToCore_def_aux (k : ℕ) (μ : YoungDiagram) :
    boundedToCore k μ = boundedToCoreAux k (μ.colLen 0) μ := rfl

@[simp, grind =]
theorem boundedToCore_bot (k : ℕ) : boundedToCore k ⊥ = ⊥ := by
  rw [boundedToCore_def_aux, colLen_bot, boundedToCoreAux]

private theorem boundedToCore_insertRow_aux {k a : ℕ} {μ : YoungDiagram}
    (hμ : μ.rowLen 0 ≤ a) (ha : a ≤ k) :
    boundedToCore k (μ.insertRow a) =
      let κ := boundedToCore k μ
      let a' := max (smallHookRowLen k κ 0) a
      κ.insertRow (κ.rowLen 0 + coreStepShift k κ a') := by
  have hcol : (μ.insertRow a).colLen 0 ≤ μ.colLen 0 + 1 := by
    rw [colLen_insertRow]; split_ifs <;> omega
  rw [boundedToCore_def_aux, boundedToCoreAux_eq_of_ge k le_rfl hcol]
  change (let κ := boundedToCoreAux k (μ.colLen 0) (μ.insertRow a).eraseFirstRow
    let a' := max (smallHookRowLen k κ 0) (min ((μ.insertRow a).rowLen 0) k)
    κ.insertRow (κ.rowLen 0 + coreStepShift k κ a')) = _
  rw [eraseFirstRow_insertRow_of_rowLen_zero_le hμ, rowLen_insertRow_zero_of_le hμ,
    min_eq_left ha, ← boundedToCore_def_aux]

/-- For every Young diagram `μ` and every $k \in \mathbb{N}$, `boundedToCore k μ` is a
$(k+1)$-core. -/
theorem isCore_boundedToCore (k : ℕ) (μ : YoungDiagram) : (boundedToCore k μ).IsCore (k + 1) := by
  suffices ∀ n : ℕ, ∀ μ : YoungDiagram, μ.colLen 0 ≤ n → (boundedToCoreAux k n μ).IsCore (k + 1) by
    exact this (μ.colLen 0) μ le_rfl
  intro n
  induction n with
  | zero =>
    intro _ _; exact isCore_bot (k + 1)
  | succ n ih =>
    intro μ hn
    simp only [boundedToCoreAux]
    have he : μ.eraseFirstRow.colLen 0 ≤ n := by rw [colLen_eraseFirstRow]; omega
    have hκ : (boundedToCoreAux k n μ.eraseFirstRow).IsCore (k + 1) := ih μ.eraseFirstRow he
    set κ := boundedToCoreAux k n μ.eraseFirstRow
    set a := max (smallHookRowLen k κ 0) (min (μ.rowLen 0) k)
    obtain ⟨hs_k, hs_not, _⟩ := coreStepShift_spec (le_max_left _ _)
      (max_le (smallHookRowLen_le k κ 0) (min_le_right _ _))
    exact (isCore_insertRow_iff hs_k hκ).mpr hs_not

/-- Left inverse of the Lapointe–Morse correspondence: for every $k$-bounded Young diagram `μ`
(`μ.rowLen 0 ≤ k`), `coreToBounded k (boundedToCore k μ) = μ`. -/
@[simp, grind =]
theorem coreToBounded_boundedToCore {k : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ k) :
    coreToBounded k (boundedToCore k μ) = μ := by
  suffices ∀ n : ℕ, ∀ μ : YoungDiagram, μ.colLen 0 ≤ n → μ.rowLen 0 ≤ k →
      coreToBounded k (boundedToCoreAux k n μ) = μ by
    rw [boundedToCore_def_aux]
    exact this (μ.colLen 0) μ le_rfl hμ
  intro n
  induction n with
  | zero =>
    intro μ hn _
    obtain rfl : μ = ⊥ := colLen_zero_eq_zero_iff.mp (Nat.le_zero.mp hn)
    exact coreToBounded_bot k
  | succ n ih =>
    intro μ hn hμk
    have he_col : μ.eraseFirstRow.colLen 0 ≤ n := by rw [colLen_eraseFirstRow]; omega
    have he_row : μ.eraseFirstRow.rowLen 0 ≤ μ.rowLen 0 := by
      rw [rowLen_eraseFirstRow]; exact μ.rowLen_anti 0 1 (Nat.zero_le 1)
    have hκ_core : (boundedToCoreAux k n μ.eraseFirstRow).IsCore (k + 1) := by
      rw [boundedToCoreAux_eq_of_ge k he_col le_rfl, ← boundedToCore_def_aux]
      exact isCore_boundedToCore k μ.eraseFirstRow
    have ih_eq := ih μ.eraseFirstRow he_col (he_row.trans hμk)
    set κ := boundedToCoreAux k n μ.eraseFirstRow
    have hsh0 : smallHookRowLen k κ 0 = μ.eraseFirstRow.rowLen 0 := by
      rw [← rowLen_coreToBounded_of_isCore hκ_core 0, ih_eq]
    have ha_eq : max (smallHookRowLen k κ 0) (min (μ.rowLen 0) k) = μ.rowLen 0 := by
      rw [min_eq_left hμk, hsh0, max_eq_right he_row]
    have hstep := coreStepShift_spec (κ := κ) (a := μ.rowLen 0) (hsh0.trans_le he_row) hμk
    have hins_core : (κ.insertRow (κ.rowLen 0 + coreStepShift k κ (μ.rowLen 0))).IsCore (k + 1) :=
      (isCore_insertRow_iff hstep.1 hκ_core).mpr hstep.2.1
    change coreToBounded k (κ.insertRow (κ.rowLen 0 +
      coreStepShift k κ (max (smallHookRowLen k κ 0) (min (μ.rowLen 0) k)))) = μ
    rw [ha_eq]
    refine rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_coreToBounded_of_isCore hins_core]
    cases i with
    | zero => rw [smallHookRowLen_insertRow_zero _ _ hstep.1, hstep.2.2]
    | succ i =>
      rw [smallHookRowLen_insertRow_succ k (Nat.le_add_right _ _),
        ← rowLen_coreToBounded_of_isCore hκ_core i, ih_eq, rowLen_eraseFirstRow]

/-- Right inverse of the Lapointe–Morse correspondence: for every $(k+1)$-core Young diagram `κ`,
`boundedToCore k (coreToBounded k κ) = κ`. -/
@[grind =]
theorem boundedToCore_coreToBounded {k : ℕ} {κ : YoungDiagram} (hκ : κ.IsCore (k + 1)) :
    boundedToCore k (coreToBounded k κ) = κ := by
  suffices ∀ n : ℕ, ∀ κ : YoungDiagram, κ.colLen 0 ≤ n → κ.IsCore (k + 1) →
      boundedToCore k (coreToBounded k κ) = κ by
    exact this (κ.colLen 0) κ le_rfl hκ
  intro n
  induction n with
  | zero =>
    intro κ hn _
    obtain rfl : κ = ⊥ := colLen_zero_eq_zero_iff.mp (Nat.le_zero.mp hn)
    simp
  | succ n ih =>
    intro κ hn hκ
    rcases eq_or_ne (κ.colLen 0) 0 with h0 | h0
    · obtain rfl : κ = ⊥ := colLen_zero_eq_zero_iff.mp h0
      simp
    have he_col : κ.eraseFirstRow.colLen 0 ≤ n := by rw [colLen_eraseFirstRow]; omega
    have he_le : κ.eraseFirstRow.rowLen 0 ≤ κ.rowLen 0 := by
      rw [rowLen_eraseFirstRow]; exact κ.rowLen_anti 0 1 (Nat.zero_le 1)
    set s := κ.rowLen 0 - κ.eraseFirstRow.rowLen 0
    have hκ_ins : κ.eraseFirstRow.insertRow (κ.eraseFirstRow.rowLen 0 + s) = κ := by
      rw [Nat.add_sub_of_le he_le, insertRow_eraseFirstRow]
    have he_core : κ.eraseFirstRow.IsCore (k + 1) := by
      rw [isCore_iff]
      intro c hc hdvd
      have hc' : (c.1 + 1, c.2) ∈ κ.eraseFirstRow.insertRow (κ.eraseFirstRow.rowLen 0 + s) := by
        rw [mem_iff_lt_rowLen, rowLen_insertRow_succ (Nat.le_add_right _ s)]
        exact mem_iff_lt_rowLen.mp hc
      have hh := hookLength_insertRow_succ (Nat.le_add_right _ s) hc
      rw [hκ_ins] at hc' hh
      exact isCore_iff.mp hκ (c.1 + 1, c.2) hc' (hh.symm ▸ hdvd)
    have hs_le : s ≤ k := by
      by_contra hgt; push Not at hgt
      set j := κ.rowLen 0 - (k + 1)
      have hj1 : κ.eraseFirstRow.rowLen 0 ≤ j := by omega
      have hj2 : j < κ.eraseFirstRow.rowLen 0 + s := by omega
      have hc : (0, j) ∈ κ := by
        rw [← hκ_ins, mem_iff_lt_rowLen, rowLen_insertRow_zero_of_le (Nat.le_add_right _ s)]
        exact hj2
      have hh := hookLength_insertRow_zero_ge (μ := κ.eraseFirstRow) s hj1 hj2
      rw [hκ_ins, show κ.eraseFirstRow.rowLen 0 + s - j = k + 1 by omega] at hh
      exact isCore_iff.mp hκ (0, j) hc (hh ▸ dvd_rfl)
    have hs_not : k - s ∉ rowZeroHooks κ.eraseFirstRow :=
      (isCore_insertRow_iff hs_le he_core).mp (hκ_ins.symm ▸ hκ)
    have hle_sh : (coreToBounded k κ.eraseFirstRow).rowLen 0 ≤ smallHookRowLen k κ 0 := by
      rw [rowLen_coreToBounded_of_isCore he_core 0,
        ← smallHookRowLen_insertRow_succ k (Nat.le_add_right _ s) 0, hκ_ins]
      exact antitone_smallHookRowLen_of_isCore hκ (Nat.zero_le 1)
    have hcb_split : coreToBounded k κ =
        (coreToBounded k κ.eraseFirstRow).insertRow (smallHookRowLen k κ 0) := by
      refine rowLen_injective (funext fun i ↦ ?_)
      rw [rowLen_coreToBounded_of_isCore hκ]
      cases i with
      | zero => rw [rowLen_insertRow_zero_of_le hle_sh]
      | succ i =>
        rw [rowLen_insertRow_succ hle_sh, rowLen_coreToBounded_of_isCore he_core i]
        conv_lhs => rw [← hκ_ins, smallHookRowLen_insertRow_succ k (Nat.le_add_right _ s) i]
    rw [hcb_split, boundedToCore_insertRow_aux hle_sh (smallHookRowLen_le k κ 0),
      ih κ.eraseFirstRow he_col he_core]
    dsimp only
    have hmax : max (smallHookRowLen k κ.eraseFirstRow 0) (smallHookRowLen k κ 0) =
        smallHookRowLen k κ 0 :=
      max_eq_right (by rwa [rowLen_coreToBounded_of_isCore he_core 0] at hle_sh)
    rw [hmax]
    have hext_eq : extCount k κ.eraseFirstRow s = smallHookRowLen k κ 0 := by
      conv_rhs => rw [← hκ_ins, smallHookRowLen_insertRow_zero k s hs_le]
    have hs_eq : coreStepShift k κ.eraseFirstRow (smallHookRowLen k κ 0) = s :=
      (coreStepShift_unique (by rwa [rowLen_coreToBounded_of_isCore he_core 0] at hle_sh)
        (smallHookRowLen_le k κ 0) hs_le hs_not hext_eq).symm
    rw [hs_eq, hκ_ins]

/-- **Lapointe–Morse bijection**: canonical equivalence between $(k+1)$-core Young diagrams and
$k$-bounded Young diagrams (`μ.rowLen 0 ≤ k`). -/
@[expose]
noncomputable def coreEquivBounded (k : ℕ) :
    {κ : YoungDiagram // κ.IsCore (k + 1)} ≃ {μ : YoungDiagram // μ.rowLen 0 ≤ k} where
  toFun κ := ⟨coreToBounded k κ.1, rowLen_coreToBounded_zero_le k κ.1⟩
  invFun μ := ⟨boundedToCore k μ.1, isCore_boundedToCore k μ.1⟩
  left_inv κ := Subtype.ext (boundedToCore_coreToBounded κ.2)
  right_inv μ := Subtype.ext (coreToBounded_boundedToCore μ.2)

@[simp, grind =]
theorem coreEquivBounded_apply (k : ℕ) (κ : {κ : YoungDiagram // κ.IsCore (k + 1)}) :
    (coreEquivBounded k κ : YoungDiagram) = coreToBounded k κ.1 := rfl

@[simp, grind =]
theorem coreEquivBounded_symm_apply (k : ℕ) (μ : {μ : YoungDiagram // μ.rowLen 0 ≤ k}) :
    ((coreEquivBounded k).symm μ : YoungDiagram) = boundedToCore k μ.1 := rfl

/-! ### 3. Lapointe–Morse $k$-conjugation and strip stability -/

/-- **Lapointe–Morse $k$-conjugation** $\mu^{\omega(k)}$: passes from `μ` to its $(k+1)$-core,
transposes the core, and reads off the small-hook row counts. -/
@[expose]
noncomputable def kConjugate (k : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  coreToBounded k (boundedToCore k μ).transpose

/-- Definitional formula for `PaperLib.YoungDiagram.kConjugate`. -/
theorem kConjugate_def (k : ℕ) (μ : YoungDiagram) :
    kConjugate k μ = coreToBounded k (boundedToCore k μ).transpose := rfl

/-- `kConjugate k μ` is always $k$-bounded (`rowLen 0 ≤ k`). -/
theorem rowLen_kConjugate_zero_le (k : ℕ) (μ : YoungDiagram) :
    (kConjugate k μ).rowLen 0 ≤ k :=
  rowLen_coreToBounded_zero_le k _

@[simp, grind =]
theorem kConjugate_bot (k : ℕ) : kConjugate k ⊥ = ⊥ := by
  have htr : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp
  rw [kConjugate_def, boundedToCore_bot, htr, coreToBounded_bot]

/-- **Involutivity of $k$-conjugation** on $k$-bounded Young diagrams:
$(\mu^{\omega(k)})^{\omega(k)} = \mu$ whenever `μ.rowLen 0 ≤ k`. -/
@[simp, grind =]
theorem kConjugate_kConjugate {k : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ k) :
    kConjugate k (kConjugate k μ) = μ := by
  have ht_core : (boundedToCore k μ).transpose.IsCore (k + 1) :=
    isCore_transpose_iff.mpr (isCore_boundedToCore k μ)
  rw [kConjugate_def, kConjugate_def, boundedToCore_coreToBounded ht_core, transpose_transpose,
    coreToBounded_boundedToCore hμ]

/-- **Size preservation of $k$-conjugation** on $k$-bounded Young diagrams:
$|\mu^{\omega(k)}| = |\mu|$ whenever `μ.rowLen 0 ≤ k`. -/
@[simp, grind =]
theorem card_kConjugate {k : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ k) :
    (kConjugate k μ).card = μ.card := by
  have hcore : (boundedToCore k μ).IsCore (k + 1) := isCore_boundedToCore k μ
  have ht_core : (boundedToCore k μ).transpose.IsCore (k + 1) :=
    isCore_transpose_iff.mpr hcore
  rw [kConjugate_def, card_coreToBounded_of_isCore ht_core]
  conv_rhs => rw [← coreToBounded_boundedToCore hμ, card_coreToBounded_of_isCore hcore]
  refine Finset.card_bij (fun c _ ↦ c.swap)
    (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun c hc ↦ ⟨c.swap, ?_, Prod.swap_swap c⟩)
  · obtain ⟨hc_mem, hc_le⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨_root_.YoungDiagram.mem_transpose.mp hc_mem,
      by rwa [hookLength_transpose] at hc_le⟩
  · obtain ⟨hc_mem, hc_le⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨_root_.YoungDiagram.mem_transpose.mpr hc_mem,
      by simpa [hookLength_transpose] using hc_le⟩

/-- When every cell of `μ` has hook length at most $k$, `μ` is already its own $(k+1)$-core. -/
theorem boundedToCore_eq_self_of_forall_hookLength_le {k : ℕ} {μ : YoungDiagram}
    (hhook : ∀ c ∈ μ, μ.hookLength c ≤ k) : boundedToCore k μ = μ := by
  have hcore : μ.IsCore (k + 1) := by
    rw [isCore_iff]
    intro c hc hdvd
    exact Nat.not_dvd_of_pos_of_lt (μ.hookLength_pos c)
      (Nat.lt_succ_of_le (hhook c hc)) hdvd
  have hcb : coreToBounded k μ = μ := by
    refine rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_coreToBounded_of_isCore hcore, smallHookRowLen_def]
    have htrue : ((Finset.range (μ.rowLen i)).filter fun j ↦ μ.hookLength (i, j) ≤ k) =
        Finset.range (μ.rowLen i) :=
      Finset.filter_true_of_mem fun j hj ↦
        hhook (i, j) (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
    rw [htrue, Finset.card_range]
  conv_lhs => rw [← hcb]
  exact boundedToCore_coreToBounded hcore

/-- When every cell of `μ` has hook length at most $k$, $k$-conjugation agrees with ordinary
transposition: $\mu^{\omega(k)} = \mu^t$. -/
theorem kConjugate_eq_transpose_of_forall_hookLength_le {k : ℕ} {μ : YoungDiagram}
    (hhook : ∀ c ∈ μ, μ.hookLength c ≤ k) : kConjugate k μ = μ.transpose := by
  have hcore_t : μ.transpose.IsCore (k + 1) := by
    rw [isCore_transpose_iff, isCore_iff]
    intro c hc hdvd
    exact Nat.not_dvd_of_pos_of_lt (μ.hookLength_pos c)
      (Nat.lt_succ_of_le (hhook c hc)) hdvd
  rw [kConjugate_def, boundedToCore_eq_self_of_forall_hookLength_le hhook]
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_coreToBounded_of_isCore hcore_t, smallHookRowLen_def]
  have htrue : ((Finset.range (μ.transpose.rowLen i)).filter
      fun j ↦ μ.transpose.hookLength (i, j) ≤ k) = Finset.range (μ.transpose.rowLen i) := by
    refine Finset.filter_true_of_mem fun j hj ↦ ?_
    rw [hookLength_transpose]
    exact hhook (j, i)
      (_root_.YoungDiagram.mem_transpose.mp (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj)))
  rw [htrue, Finset.card_range]

/-- Prepending a row of length $a \ge \mu_0$ produces a horizontal strip (`InterlacedBy`). -/
theorem interlacedBy_insertRow {μ : YoungDiagram} {a : ℕ} (ha : μ.rowLen 0 ≤ a) :
    (μ.insertRow a).InterlacedBy μ := by
  rw [interlacedBy_iff]
  intro i
  rw [rowLen_insertRow_succ ha]
  refine ⟨le_rfl, ?_⟩
  cases i with
  | zero => rwa [rowLen_insertRow_zero_of_le ha]
  | succ i =>
    rw [rowLen_insertRow_succ ha]
    exact μ.rowLen_anti i (i + 1) (Nat.le_succ i)

/-- **Vertical-strip stability under top-row insertion**: for any $k$-bounded diagram `μ` and any
$a$ with $\mu_0 \le a \le k$, $(\mu.\mathrm{insertRow}\,a)^{\omega(k)} / \mu^{\omega(k)}$ is a
vertical strip (`IsVerticalStrip`). -/
theorem isVerticalStrip_kConjugate_insertRow {k a : ℕ} {μ : YoungDiagram}
    (hμ : μ.rowLen 0 ≤ a) (ha : a ≤ k) :
    (kConjugate k (μ.insertRow a)).IsVerticalStrip (kConjugate k μ) := by
  set κ := boundedToCore k μ
  have hκ_core : κ.IsCore (k + 1) := isCore_boundedToCore k μ
  have hμ_k : μ.rowLen 0 ≤ k := hμ.trans ha
  have hsh0 : smallHookRowLen k κ 0 = μ.rowLen 0 := by
    rw [← rowLen_coreToBounded_of_isCore hκ_core 0, coreToBounded_boundedToCore hμ_k]
  set s := coreStepShift k κ a
  have hstep := coreStepShift_spec (κ := κ) (a := a) (hsh0.trans_le hμ) ha
  have hbtc : boundedToCore k (μ.insertRow a) = κ.insertRow (κ.rowLen 0 + s) := by
    rw [boundedToCore_insertRow_aux hμ ha]
    dsimp only
    rw [max_eq_right (hsh0.trans_le hμ)]
  set κ' := κ.insertRow (κ.rowLen 0 + s)
  have hκ'_core : κ'.IsCore (k + 1) := (isCore_insertRow_iff hstep.1 hκ_core).mpr hstep.2.1
  rw [isVerticalStrip_iff]
  intro j
  rw [kConjugate_def, kConjugate_def, hbtc,
    rowLen_coreToBounded_of_isCore (isCore_transpose_iff.mpr hκ_core),
    rowLen_coreToBounded_of_isCore (isCore_transpose_iff.mpr hκ'_core),
    smallHookRowLen_def, smallHookRowLen_def, rowLen_transpose, rowLen_transpose]
  by_cases hj : j < κ.rowLen 0 + s
  · rw [colLen_insertRow, ite_eq_left hj]
    have hsplit : Finset.range (κ.colLen j + 1) =
        insert 0 ((Finset.range (κ.colLen j)).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      cases r <;> simp
    rw [hsplit, Finset.filter_insert]
    have hmap_eq : (((Finset.range (κ.colLen j)).map ⟨Nat.succ, Nat.succ_injective⟩).filter
        fun r ↦ κ'.transpose.hookLength (j, r) ≤ k).card =
        ((Finset.range (κ.colLen j)).filter fun r ↦ κ.transpose.hookLength (j, r) ≤ k).card := by
      rw [Finset.filter_map, Finset.card_map]
      refine congrArg Finset.card (Finset.filter_congr fun r hr ↦ ?_)
      have hc : (r, j) ∈ κ := mem_iff_lt_colLen.mpr (Finset.mem_range.mp hr)
      change κ'.transpose.hookLength (j, r + 1) ≤ k ↔ κ.transpose.hookLength (j, r) ≤ k
      rw [hookLength_transpose, hookLength_transpose]
      change κ'.hookLength (r + 1, j) ≤ k ↔ κ.hookLength (r, j) ≤ k
      rw [hookLength_insertRow_succ (Nat.le_add_right _ s) hc]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp), hmap_eq]
      exact ⟨Nat.le_succ _, le_rfl⟩
    · rw [hmap_eq]
      exact ⟨le_rfl, Nat.le_succ _⟩
  · have hcol0 : κ.colLen j = 0 := by
      by_contra hne
      have hc : (0, j) ∈ κ := mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
      have hj_lt : j < κ.rowLen 0 := mem_iff_lt_rowLen.mp hc
      omega
    rw [colLen_insertRow, ite_eq_right hj, hcol0]
    simp

/-! ### 4. Two-column diagrams $(2^a, 1^b)$ and closed $2$-conjugation formula -/

/-- Antitonicity of the row-length sequence of $(2^a, 1^b)$. -/
theorem twoOneRow_anti (a b : ℕ) :
    Antitone (fun i : Fin (a + b) ↦ if (i : ℕ) < a then 2 else 1) := by
  intro i₁ i₂ hle
  change (if (i₂ : ℕ) < a then 2 else 1) ≤ (if (i₁ : ℕ) < a then 2 else 1)
  split_ifs <;> omega

/-- The two-column Young diagram $(2^a, 1^b)$ having $a$ rows of length $2$ followed by $b$ rows
of length $1$. -/
@[expose]
def twoOneDiagram (a b : ℕ) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (a + b) ↦ if (i : ℕ) < a then 2 else 1) (twoOneRow_anti a b)

/-- Definitional formula for `PaperLib.YoungDiagram.twoOneDiagram`. -/
theorem twoOneDiagram_def (a b : ℕ) :
    twoOneDiagram a b =
      ofRowLensFin (fun i : Fin (a + b) ↦ if (i : ℕ) < a then 2 else 1) (twoOneRow_anti a b) :=
  rfl

/-- Row lengths of `twoOneDiagram a b`. -/
theorem rowLen_twoOneDiagram (a b i : ℕ) :
    (twoOneDiagram a b).rowLen i = if i < a then 2 else if i < a + b then 1 else 0 := by
  rw [twoOneDiagram_def]
  by_cases hi : i < a + b
  · rw [rowLen_ofRowLensFin _ (twoOneRow_anti a b) ⟨i, hi⟩]
    simp [hi]
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ (twoOneRow_anti a b) (not_lt.mp hi)]
    split_ifs <;> omega

@[simp, grind =]
theorem twoOneDiagram_zero_zero : twoOneDiagram 0 0 = ⊥ := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_twoOneDiagram, rowLen_bot]
  simp

/-- Column $0$ of `twoOneDiagram a b` has length $a + b$. -/
@[simp, grind =]
theorem colLen_twoOneDiagram_zero (a b : ℕ) : (twoOneDiagram a b).colLen 0 = a + b := by
  apply le_antisymm
  · rw [← not_lt, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_twoOneDiagram]
    simp
  · rcases eq_or_ne (a + b) 0 with h0 | h0
    · omega
    · have hmem : (a + b - 1, 0) ∈ twoOneDiagram a b := by
        rw [mem_iff_lt_rowLen, rowLen_twoOneDiagram]
        split_ifs <;> omega
      have hlt := mem_iff_lt_colLen.mp hmem
      omega

/-- Size of `twoOneDiagram a b`: $|(2^a, 1^b)| = 2a + b$. -/
@[simp, grind =]
theorem card_twoOneDiagram (a b : ℕ) : (twoOneDiagram a b).card = 2 * a + b := by
  rw [twoOneDiagram_def, card_ofRowLensFin,
    Fin.sum_univ_eq_sum_range (fun i ↦ if i < a then 2 else 1) (a + b),
    Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) (Nat.le_add_right a b),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 a (a + b)), ← Finset.range_eq_Ico]
  have h1 : ∑ x ∈ Finset.range a, (if x < a then 2 else 1) = 2 * a := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_range.mp hx),
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have h2 : ∑ x ∈ Finset.Ico a (a + b), (if x < a then 2 else 1) = b := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hx).1),
      Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul, mul_one]
  rw [h1, h2]

/-- Every `twoOneDiagram a b` is $2$-bounded. -/
theorem rowLen_twoOneDiagram_zero_le_two (a b : ℕ) : (twoOneDiagram a b).rowLen 0 ≤ 2 := by
  rw [rowLen_twoOneDiagram]; split_ifs <;> omega

/-- When $a = 0$, `twoOneDiagram 0 b` is `vertical b`. -/
theorem twoOneDiagram_zero_eq_vertical (b : ℕ) : twoOneDiagram 0 b = vertical b := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_twoOneDiagram, rowLen_vertical]
  simp

private theorem twoOneDiagram_succ_left (a b : ℕ) :
    twoOneDiagram (a + 1) b = (twoOneDiagram a b).insertRow 2 := by
  refine rowLen_injective (funext fun i ↦ ?_)
  have hle : (twoOneDiagram a b).rowLen 0 ≤ 2 := rowLen_twoOneDiagram_zero_le_two a b
  cases i with
  | zero =>
    rw [rowLen_insertRow_zero_of_le hle, rowLen_twoOneDiagram]
    simp
  | succ i =>
    rw [rowLen_insertRow_succ hle, rowLen_twoOneDiagram, rowLen_twoOneDiagram]
    split_ifs <;> omega

private theorem kConjugate_two_step {a b : ℕ}
    (ih : kConjugate 2 (twoOneDiagram a b) = twoOneDiagram (b / 2) (2 * a + b % 2)) :
    kConjugate 2 (twoOneDiagram (a + 1) b) = twoOneDiagram (b / 2) (2 * (a + 1) + b % 2) := by
  rw [twoOneDiagram_succ_left]
  set μ := twoOneDiagram a b
  have hμ_le : μ.rowLen 0 ≤ 2 := rowLen_twoOneDiagram_zero_le_two a b
  set κ := boundedToCore 2 μ
  have hκ_core : κ.IsCore 3 := isCore_boundedToCore 2 μ
  have hsh0 : smallHookRowLen 2 κ 0 ≤ 2 := smallHookRowLen_le 2 κ 0
  have hs2 : coreStepShift 2 κ 2 = 2 :=
    (coreStepShift_unique hsh0 le_rfl le_rfl (by simp [zero_notMem_rowZeroHooks])
      (extCount_k 2 κ)).symm
  have hbtc : boundedToCore 2 (μ.insertRow 2) = κ.insertRow (κ.rowLen 0 + 2) := by
    rw [boundedToCore_insertRow_aux hμ_le le_rfl]
    dsimp only
    rw [max_eq_right hsh0, hs2]
  set κ' := κ.insertRow (κ.rowLen 0 + 2)
  have hκ'_core : κ'.IsCore 3 :=
    (isCore_insertRow_iff (k := 2) (s := 2) le_rfl hκ_core).mpr (by simp [zero_notMem_rowZeroHooks])
  have hk_old_col : (kConjugate 2 μ).colLen 0 = κ.rowLen 0 := by
    rw [kConjugate_def, colLen_coreToBounded_zero_of_isCore (by decide)
      (isCore_transpose_iff.mpr hκ_core), colLen_transpose]
  have hκ_row0 : κ.rowLen 0 = b / 2 + (2 * a + b % 2) := by
    rw [← hk_old_col, ih, colLen_twoOneDiagram_zero]
  rw [kConjugate_def, hbtc]
  refine rowLen_injective (funext fun j ↦ ?_)
  rw [rowLen_coreToBounded_of_isCore (isCore_transpose_iff.mpr hκ'_core)]
  by_cases hj : j < κ.rowLen 0
  · have hh0 : ¬ (κ'.transpose.hookLength (j, 0) ≤ 2) := by
      rw [hookLength_transpose]
      change ¬ ((κ.insertRow (κ.rowLen 0 + 2)).hookLength (0, j) ≤ 2)
      rw [hookLength_insertRow_zero_lt 2 hj]
      have := κ.hookLength_pos (0, j); omega
    have hsame : smallHookRowLen 2 κ'.transpose j = smallHookRowLen 2 κ.transpose j := by
      rw [smallHookRowLen_def, smallHookRowLen_def, rowLen_transpose, rowLen_transpose]
      change ((Finset.range ((κ.insertRow (κ.rowLen 0 + 2)).colLen j)).filter
        fun r ↦ κ'.transpose.hookLength (j, r) ≤ 2).card = _
      rw [colLen_insertRow, ite_eq_left (by omega : j < κ.rowLen 0 + 2)]
      have hsplit : Finset.range (κ.colLen j + 1) =
          insert 0 ((Finset.range (κ.colLen j)).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext r
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        cases r <;> simp
      rw [hsplit, Finset.filter_insert, ite_eq_right hh0, Finset.filter_map, Finset.card_map]
      refine congrArg Finset.card (Finset.filter_congr fun r hr ↦ ?_)
      have hc : (r, j) ∈ κ := mem_iff_lt_colLen.mpr (Finset.mem_range.mp hr)
      change κ'.transpose.hookLength (j, r + 1) ≤ 2 ↔ κ.transpose.hookLength (j, r) ≤ 2
      rw [hookLength_transpose, hookLength_transpose]
      change (κ.insertRow (κ.rowLen 0 + 2)).hookLength (r + 1, j) ≤ 2 ↔ κ.hookLength (r, j) ≤ 2
      rw [hookLength_insertRow_succ (Nat.le_add_right _ 2) hc]
    rw [hsame, ← rowLen_coreToBounded_of_isCore (isCore_transpose_iff.mpr hκ_core),
      ← kConjugate_def, ih, rowLen_twoOneDiagram, rowLen_twoOneDiagram]
    rw [hκ_row0] at hj
    split_ifs <;> omega
  · by_cases hj2 : j < κ.rowLen 0 + 2
    · have hcol0 : κ.colLen j = 0 := by
        by_contra hne
        exact hj (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)))
      have hone : smallHookRowLen 2 κ'.transpose j = 1 := by
        rw [smallHookRowLen_def, rowLen_transpose]
        change ((Finset.range ((κ.insertRow (κ.rowLen 0 + 2)).colLen j)).filter
          fun r ↦ κ'.transpose.hookLength (j, r) ≤ 2).card = 1
        rw [colLen_insertRow, ite_eq_left hj2, hcol0, zero_add, Finset.range_one,
          Finset.filter_singleton]
        have hh_le : κ'.transpose.hookLength (j, 0) ≤ 2 := by
          rw [hookLength_transpose]
          change (κ.insertRow (κ.rowLen 0 + 2)).hookLength (0, j) ≤ 2
          rw [hookLength_insertRow_zero_ge 2 (not_lt.mp hj) hj2]
          omega
        rw [ite_eq_left hh_le, Finset.card_singleton]
      rw [hone, rowLen_twoOneDiagram]
      rw [hκ_row0] at hj hj2
      split_ifs <;> omega
    · have hcol0 : κ.colLen j = 0 := by
        by_contra hne
        have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
        omega
      have hzero : smallHookRowLen 2 κ'.transpose j = 0 := by
        rw [smallHookRowLen_def, rowLen_transpose]
        change ((Finset.range ((κ.insertRow (κ.rowLen 0 + 2)).colLen j)).filter _).card = 0
        rw [colLen_insertRow, ite_eq_right hj2, hcol0, Finset.range_zero, Finset.filter_empty,
          Finset.card_empty]
      rw [hzero, rowLen_twoOneDiagram]
      rw [hκ_row0] at hj2
      split_ifs <;> omega

/-- **Closed $2$-conjugation formula on $(2^a, 1^b)$**:
$(2^a, 1^b)^{\omega(2)} = (2^{\lfloor b/2 \rfloor}, 1^{2a + (b \bmod 2)})$. -/
@[simp, grind =]
theorem kConjugate_two_twoOneDiagram (a b : ℕ) :
    kConjugate 2 (twoOneDiagram a b) = twoOneDiagram (b / 2) (2 * a + b % 2) := by
  have h01 : kConjugate 2 (twoOneDiagram 0 1) = twoOneDiagram 0 1 := by
    rw [twoOneDiagram_zero_eq_vertical, kConjugate_eq_transpose_of_forall_hookLength_le,
      transpose_vertical]
    · refine rowLen_injective (funext fun i ↦ ?_)
      cases i <;> simp [rowLen_vertical]
    · intro c hc
      obtain ⟨hi, hj⟩ := mem_vertical.mp hc
      have hc0 : c = (0, 0) := Prod.ext (by omega) hj
      rw [hc0, ← transpose_horizontal, hookLength_transpose]
      change (horizontal 1).hookLength (0, 0) ≤ 2
      rw [hookLength_horizontal (by decide)]
      decide
  have hbase_even : ∀ q : ℕ, kConjugate 2 (twoOneDiagram q 0) = twoOneDiagram 0 (2 * q) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => exact kConjugate_two_step ih
  have hbase_odd : ∀ q : ℕ, kConjugate 2 (twoOneDiagram q 1) = twoOneDiagram 0 (2 * q + 1) := by
    intro q
    induction q with
    | zero => simpa using h01
    | succ q ih => exact kConjugate_two_step ih
  have h_zero_left : kConjugate 2 (twoOneDiagram 0 b) = twoOneDiagram (b / 2) (b % 2) := by
    rcases Nat.even_or_odd' b with ⟨q, rfl | rfl⟩
    · rw [← hbase_even q, kConjugate_kConjugate (rowLen_twoOneDiagram_zero_le_two q 0),
        Nat.mul_div_right q (by decide), Nat.mul_mod_right]
    · rw [← hbase_odd q, kConjugate_kConjugate (rowLen_twoOneDiagram_zero_le_two q 1),
        show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega]
  induction a with
  | zero => simpa using h_zero_left
  | succ a ih => exact kConjugate_two_step ih

end PaperLib.YoungDiagram
