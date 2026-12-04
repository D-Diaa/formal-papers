module

public import PaperLib.Combinatorics.Enumerative.QFibonomial.GridStrip

/-!
# Weighted Path-Domino Tilings and Bergeron–Ceballos–Küstner's Theorem

This module proves the Bergeron–Ceballos–Küstner (2020) path-domino tiling theorem
$\sum_{T \in \mathcal{T}_{m, n}} w(T) = \binom{m + n}{n}_q^F$ over an arbitrary semiring $A$ under
standard Lean axioms, together with the base cases $m = 0$ and $n = 0$, the one-row strip
specialization $n = 1$, the Sagan–Savage cardinality and polynomial-coefficient corollaries, and
the $2 \times 2$ enumeration matching $\binom{4}{2}_X^F = 1 + 2 X + 2 X^2 + X^3$.

## Main declarations

- `PaperLib.QFibonomial.zeroHeightPath`, `PaperLib.QFibonomial.tilingZeroLeftEquivUnit`,
  `PaperLib.QFibonomial.tilingZeroRightEquivUnit`,
  `PaperLib.QFibonomial.card_pathDominoTiling_zero_left`,
  `PaperLib.QFibonomial.card_pathDominoTiling_zero_right`,
  `PaperLib.QFibonomial.sum_tilingWeight_zero_left`,
  `PaperLib.QFibonomial.sum_tilingWeight_zero_right`: base cases for $0 \times n$ and $m \times 0$
  grids.
- `PaperLib.QFibonomial.colHeight_ne_one`, `PaperLib.QFibonomial.colHeight_eq_zero_of_one`,
  `PaperLib.QFibonomial.tilingOneEquivBoardTilings`,
  `PaperLib.QFibonomial.sum_tilingWeight_one_eq_qInt`,
  `PaperLib.QFibonomial.sum_tilingWeight_one_eq_qFibonomial`: one-row specialization $n = 1$.
- `PaperLib.QFibonomial.tilingNorthEquiv`, `PaperLib.QFibonomial.sum_tilingWeight_north`,
  `PaperLib.QFibonomial.isEmpty_pathDominoTiling_east_one`,
  `PaperLib.QFibonomial.tilingEastEquiv`, `PaperLib.QFibonomial.sum_tilingWeight_east`:
  North/East step decompositions on $(m + 1) \times (n + 1)$.
- `PaperLib.QFibonomial.sum_tilingWeight_eq_qFibonomial`,
  `PaperLib.QFibonomial.sum_tilingWeight_polyQFibonomial`,
  `PaperLib.QFibonomial.card_pathDominoTiling_eq_qFibonomial_one`,
  `PaperLib.QFibonomial.card_pathDominoTiling_mul_fibFactorial`,
  `PaperLib.QFibonomial.coeff_polyQFibonomial_eq_card_tilingExponent`:
  Bergeron–Ceballos–Küstner weighted tiling theorem and Sagan–Savage combinatorial corollaries.
- `PaperLib.QFibonomial.card_pathDominoTiling_two_two`,
  `PaperLib.QFibonomial.sum_tilingWeight_two_two`,
  `PaperLib.QFibonomial.exists_pathDominoTiling_two_two_exponent_three`: concrete $2 \times 2$
  enumeration and exponent-3 witness.

## References

- B. E. Sagan and C. D. Savage, *Combinatorial interpretations of binomial coefficient analogues
  related to Lucas sequences*, Integers 10 (2010), A52.
- N. Bergeron, C. Ceballos, and J. Küstner, *Elliptic and $q$-analogs of the Fibonomial numbers*,
  SIGMA 16 (2020), 076.
-/

public section

namespace PaperLib.QFibonomial

open _root_.QAnalogue

section InternalHelpers

private lemma pathDominoTiling_ext {m n : ℕ} {T₁ T₂ : PathDominoTiling m n}
    (hp : T₁.path = T₂.path)
    (ha : T₁.abovePart.parts = T₂.abovePart.parts)
    (hb : T₁.belowPart.parts = T₂.belowPart.parts) : T₁ = T₂ := by
  rcases T₁ with ⟨p₁, a₁, b₁, _, _, _⟩
  rcases T₂ with ⟨p₂, a₂, b₂, _, _, _⟩
  dsimp at hp ha hb
  subst hp
  congr 1 <;> exact Finpartition.ext (by assumption)

private def finpartitionUnion {s t u : Finset (ℕ × ℕ)} (A : Finpartition s)
    (B : Finpartition t) (hd : Disjoint s t) (hu : s ∪ t = u) : Finpartition u where
  parts := A.parts ∪ B.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro D₁ hD₁ D₂ hD₂ hne
    change Disjoint D₁ D₂
    simp only [Finset.mem_coe, Finset.mem_union] at hD₁ hD₂
    rcases hD₁ with h₁ | h₁ <;> rcases hD₂ with h₂ | h₂
    · exact A.disjoint h₁ h₂ hne
    · exact hd.mono (A.subset h₁) (B.subset h₂)
    · exact (hd.mono (A.subset h₂) (B.subset h₁)).symm
    · exact B.disjoint h₁ h₂ hne
  sup_parts := by
    rw [Finset.sup_union, A.sup_parts, B.sup_parts, ← hu]
  bot_notMem := by
    simp only [Finset.mem_union, not_or]
    exact ⟨A.bot_notMem, B.bot_notMem⟩

private lemma parts_finpartitionUnion {s t u : Finset (ℕ × ℕ)} (A : Finpartition s)
    (B : Finpartition t) (hd : Disjoint s t) (hu : s ∪ t = u) :
    (finpartitionUnion A B hd hu).parts = A.parts ∪ B.parts := by rfl

private lemma disjoint_parts_of_disjoint {s t : Finset (ℕ × ℕ)} (A : Finpartition s)
    (B : Finpartition t) (hd : Disjoint s t) : Disjoint A.parts B.parts := by
  rw [Finset.disjoint_left]
  intro D hDA hDB
  obtain ⟨x, hx⟩ := A.nonempty_of_mem_parts hDA
  exact Finset.disjoint_left.mp hd (A.subset hDA hx) (B.subset hDB hx)

private lemma vertDominoCells_ne_bot (i j : ℕ) :
    vertDominoCells i j ≠ (⊥ : Finset (ℕ × ℕ)) := by
  rw [Finset.bot_eq_empty]
  exact Finset.Nonempty.ne_empty ⟨(i, j), mem_vertDominoCells.mpr (Or.inr rfl)⟩

private lemma tileExponent_eq_of_isHorizTile {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : NortheastPath m₁ n₁) (P₂ : NortheastPath m₂ n₂)
    {D : Finset (ℕ × ℕ)} (hD : IsHorizTile D) :
    tileExponent P₁ D = tileExponent P₂ D := by
  rcases isHorizTile_iff.mp hD with ⟨i, j, _, _, rfl⟩ | ⟨i, j, hi, _, rfl⟩
  · simp [tileExponent_singleton]
  · simp [tileExponent_horizDominoCells _ hi]

private lemma tileExponent_eq_of_isVertTile {m₁ n₁ m₂ n₂ : ℕ}
    {P₁ : NortheastPath m₁ n₁} {P₂ : NortheastPath m₂ n₂}
    {D : Finset (ℕ × ℕ)} (hD : IsVertTile D)
    (hcol : ∀ i j, (i, j) ∈ D → P₁.colHeight i = P₂.colHeight i) :
    tileExponent P₁ D = tileExponent P₂ D := by
  rcases isVertTile_iff.mp hD with ⟨i, j, _, _, rfl⟩ | ⟨i, j, _, hj, rfl⟩
  · simp [tileExponent_singleton]
  · have hi : P₁.colHeight i = P₂.colHeight i :=
      hcol i j (mem_vertDominoCells.mpr (Or.inr rfl))
    rw [tileExponent_vertDominoCells P₁ hj, tileExponent_vertDominoCells P₂ hj, hi]

private lemma sum_stripWeight_subtype_eq_qInt (A : Type*) [Semiring A] (t : A) (L : ℕ)
    [Fintype {σ : Finpartition (Finset.Icc 1 L) // σ.IsBoardTiling ({1, 2} : Set ℕ)}] :
    ∑ σ : {σ : Finpartition (Finset.Icc 1 L) // σ.IsBoardTiling ({1, 2} : Set ℕ)},
      stripWeight t σ.1 = qInt t (Nat.fib (L + 1)) := by
  rw [← sum_stripWeight_eq_qInt A t L]
  refine Finset.sum_bij (fun σ _ ↦ σ.1)
    (fun σ _ ↦ Finpartition.mem_boardTilings.mpr σ.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun σ hσ ↦ ⟨⟨σ, Finpartition.mem_boardTilings.mp hσ⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end InternalHelpers

section BaseCases

/-- The canonical northeast lattice path from `(0, 0)` to `(m, n)` with all column heights equal
to `0` (`E^m N^n`). -/
def zeroHeightPath (m n : ℕ) : NortheastPath m n :=
  (northeastPathEquivHeightProfile m n).symm ⟨fun _ ↦ 0, monotone_const, fun _ ↦ Nat.zero_le n⟩

/-- Definitional unfolding of `PaperLib.QFibonomial.zeroHeightPath`. -/
lemma zeroHeightPath_def (m n : ℕ) :
    zeroHeightPath m n =
      (northeastPathEquivHeightProfile m n).symm
        ⟨fun _ ↦ 0, monotone_const, fun _ ↦ Nat.zero_le n⟩ := by rfl

/-- Every column height of `PaperLib.QFibonomial.zeroHeightPath m n` equals `0`. -/
@[simp, grind =] lemma colHeight_zeroHeightPath (m n i : ℕ) :
    (zeroHeightPath m n).colHeight i = 0 := by
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases him : i ≤ m
    · have him' : i - 1 < m := by omega
      have h := congrArg (fun x ↦ x.1 ⟨i - 1, him'⟩)
        ((northeastPathEquivHeightProfile m n).apply_symm_apply
          ⟨fun _ ↦ 0, monotone_const, fun _ ↦ Nat.zero_le n⟩)
      rw [← zeroHeightPath_def, coe_northeastPathEquivHeightProfile_apply,
        show i - 1 + 1 = i by omega] at h
      exact h
    · exact (zeroHeightPath m n).colHeight_of_gt (by omega)

/-- The below-path region of `PaperLib.QFibonomial.zeroHeightPath m n` is empty. -/
@[simp, grind =] lemma belowRegion_zeroHeightPath (m n : ℕ) :
    (zeroHeightPath m n).belowRegion = ∅ := by
  ext c
  simp only [NortheastPath.mem_belowRegion, colHeight_zeroHeightPath, Finset.notMem_empty,
    iff_false]
  omega

/-- The above-path region of `PaperLib.QFibonomial.zeroHeightPath m n` is all of
`gridCells m n`. -/
@[simp, grind =] lemma aboveRegion_zeroHeightPath (m n : ℕ) :
    (zeroHeightPath m n).aboveRegion = gridCells m n := by
  ext c
  simp only [NortheastPath.mem_aboveRegion, colHeight_zeroHeightPath, mem_gridCells]
  omega

private lemma path_zero_left_eq {n : ℕ} (P : NortheastPath 0 n) : P = zeroHeightPath 0 n :=
  NortheastPath.ext_colHeight fun i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    omega

private lemma path_zero_right_eq {m : ℕ} (P : NortheastPath m 0) : P = zeroHeightPath m 0 :=
  NortheastPath.ext_colHeight fun i _ ↦ by
    have hle : P.colHeight i ≤ 0 := P.colHeight_le i
    simp [Nat.le_zero.mp hle]

private lemma aboveRegion_zero_left {n : ℕ} (P : NortheastPath 0 n) : P.aboveRegion = ∅ := by
  rw [path_zero_left_eq P, aboveRegion_zeroHeightPath]
  ext c
  simp only [mem_gridCells, Finset.notMem_empty, iff_false]
  omega

private lemma belowRegion_zero_left {n : ℕ} (P : NortheastPath 0 n) : P.belowRegion = ∅ := by
  rw [path_zero_left_eq P, belowRegion_zeroHeightPath]

private lemma aboveRegion_zero_right {m : ℕ} (P : NortheastPath m 0) : P.aboveRegion = ∅ := by
  rw [path_zero_right_eq P, aboveRegion_zeroHeightPath]
  ext c
  simp only [mem_gridCells, Finset.notMem_empty, iff_false]
  omega

private lemma belowRegion_zero_right {m : ℕ} (P : NortheastPath m 0) : P.belowRegion = ∅ := by
  rw [path_zero_right_eq P, belowRegion_zeroHeightPath]

/-- Canonical equivalence witnessing that `PathDominoTiling 0 n` has a unique element. -/
def tilingZeroLeftEquivUnit (n : ℕ) : PathDominoTiling 0 n ≃ Unit where
  toFun _ := ()
  invFun _ :=
    { path := zeroHeightPath 0 n
      abovePart := (⊥ : Finpartition (∅ : Finset (ℕ × ℕ))).copy
        (aboveRegion_zero_left (zeroHeightPath 0 n)).symm
      belowPart := (⊥ : Finpartition (∅ : Finset (ℕ × ℕ))).copy
        (belowRegion_zero_left (zeroHeightPath 0 n)).symm
      above_valid := fun D hD ↦ by
        simp only [Finpartition.copy_parts, Finpartition.parts_bot, Finset.map_empty,
          Finset.notMem_empty] at hD
      below_valid := fun D hD ↦ by
        simp only [Finpartition.copy_parts, Finpartition.parts_bot, Finset.map_empty,
          Finset.notMem_empty] at hD
      forced_vert := fun i hi ↦ by simp at hi }
  left_inv T := by
    refine pathDominoTiling_ext (path_zero_left_eq T.path).symm ?_ ?_
    · rw [Finpartition.copy_parts, Finpartition.parts_bot, Finset.map_empty,
        T.abovePart.parts_eq_empty_iff.mpr (aboveRegion_zero_left T.path)]
    · rw [Finpartition.copy_parts, Finpartition.parts_bot, Finset.map_empty,
        T.belowPart.parts_eq_empty_iff.mpr (belowRegion_zero_left T.path)]
  right_inv _ := rfl

/-- Canonical equivalence witnessing that `PathDominoTiling m 0` has a unique element. -/
def tilingZeroRightEquivUnit (m : ℕ) : PathDominoTiling m 0 ≃ Unit where
  toFun _ := ()
  invFun _ :=
    { path := zeroHeightPath m 0
      abovePart := (⊥ : Finpartition (∅ : Finset (ℕ × ℕ))).copy
        (aboveRegion_zero_right (zeroHeightPath m 0)).symm
      belowPart := (⊥ : Finpartition (∅ : Finset (ℕ × ℕ))).copy
        (belowRegion_zero_right (zeroHeightPath m 0)).symm
      above_valid := fun D hD ↦ by
        simp only [Finpartition.copy_parts, Finpartition.parts_bot, Finset.map_empty,
          Finset.notMem_empty] at hD
      below_valid := fun D hD ↦ by
        simp only [Finpartition.copy_parts, Finpartition.parts_bot, Finset.map_empty,
          Finset.notMem_empty] at hD
      forced_vert := fun i _ h ↦ by simp [colHeight_zeroHeightPath] at h }
  left_inv T := by
    refine pathDominoTiling_ext (path_zero_right_eq T.path).symm ?_ ?_
    · rw [Finpartition.copy_parts, Finpartition.parts_bot, Finset.map_empty,
        T.abovePart.parts_eq_empty_iff.mpr (aboveRegion_zero_right T.path)]
    · rw [Finpartition.copy_parts, Finpartition.parts_bot, Finset.map_empty,
        T.belowPart.parts_eq_empty_iff.mpr (belowRegion_zero_right T.path)]
  right_inv _ := rfl

/-- Every `0 × n` grid has exactly `1` path-domino tiling. -/
@[simp, grind =] theorem card_pathDominoTiling_zero_left (n : ℕ) :
    Fintype.card (PathDominoTiling 0 n) = 1 := by
  rw [Fintype.card_congr (tilingZeroLeftEquivUnit n), Fintype.card_unit]

/-- Every `m × 0` grid has exactly `1` path-domino tiling. -/
@[simp, grind =] theorem card_pathDominoTiling_zero_right (m : ℕ) :
    Fintype.card (PathDominoTiling m 0) = 1 := by
  rw [Fintype.card_congr (tilingZeroRightEquivUnit m), Fintype.card_unit]

/-- Every path-domino tiling of `0 × n` has exponent `0`. -/
@[simp, grind =] theorem tilingExponent_zero_left {n : ℕ} (T : PathDominoTiling 0 n) :
    tilingExponent T = 0 := by
  rw [tilingExponent_def, T.abovePart.parts_eq_empty_iff.mpr (aboveRegion_zero_left T.path),
    T.belowPart.parts_eq_empty_iff.mpr (belowRegion_zero_left T.path)]
  simp

/-- Every path-domino tiling of `m × 0` has exponent `0`. -/
@[simp, grind =] theorem tilingExponent_zero_right {m : ℕ} (T : PathDominoTiling m 0) :
    tilingExponent T = 0 := by
  rw [tilingExponent_def, T.abovePart.parts_eq_empty_iff.mpr (aboveRegion_zero_right T.path),
    T.belowPart.parts_eq_empty_iff.mpr (belowRegion_zero_right T.path)]
  simp

/-- Every path-domino tiling of `0 × n` has weight `1` in any semiring `A`. -/
@[simp, grind =] theorem tilingWeight_zero_left {A : Type*} [Semiring A] (q : A) {n : ℕ}
    (T : PathDominoTiling 0 n) :
    tilingWeight q T = 1 := by
  rw [tilingWeight_def, tilingExponent_zero_left, pow_zero]

/-- Every path-domino tiling of `m × 0` has weight `1` in any semiring `A`. -/
@[simp, grind =] theorem tilingWeight_zero_right {A : Type*} [Semiring A] (q : A) {m : ℕ}
    (T : PathDominoTiling m 0) :
    tilingWeight q T = 1 := by
  rw [tilingWeight_def, tilingExponent_zero_right, pow_zero]

/-- Weighted sum over `PathDominoTiling 0 n` equals `1` in any semiring `A`. -/
theorem sum_tilingWeight_zero_left (A : Type*) [Semiring A] (q : A) (n : ℕ) :
    ∑ T : PathDominoTiling 0 n, tilingWeight q T = 1 := by
  rw [Fintype.sum_equiv (tilingZeroLeftEquivUnit n) (fun T ↦ tilingWeight q T) (fun _ ↦ (1 : A))
    fun T ↦ tilingWeight_zero_left q T]
  simp

/-- Weighted sum over `PathDominoTiling m 0` equals `1` in any semiring `A`. -/
theorem sum_tilingWeight_zero_right (A : Type*) [Semiring A] (q : A) (m : ℕ) :
    ∑ T : PathDominoTiling m 0, tilingWeight q T = 1 := by
  rw [Fintype.sum_equiv (tilingZeroRightEquivUnit m) (fun T ↦ tilingWeight q T) (fun _ ↦ (1 : A))
    fun T ↦ tilingWeight_zero_right q T]
  simp

end BaseCases

section OneRowSpecialization

/-- No valid path-domino tiling can have a column height equal to `1`, because the forced vertical
domino `vertDominoCells i 1` would contain `(i, 0) ∉ belowRegion`. -/
theorem colHeight_ne_one {m n : ℕ} (T : PathDominoTiling m n) (i : ℕ) :
    T.path.colHeight i ≠ 1 := by
  intro h1
  have hi0 : i ≠ 0 := by
    intro h
    subst h
    simp at h1
  have him : i ≤ m := by
    by_contra hgt
    rw [T.path.colHeight_of_gt (by omega)] at h1
    omega
  have hmem := T.forced_vert i (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi0, him⟩) (by omega)
  rw [h1] at hmem
  have hsub := T.belowPart.subset hmem (mem_vertDominoCells.mpr (Or.inl rfl))
  rw [NortheastPath.mem_belowRegion] at hsub
  omega

/-- Every path-domino tiling of `m × 1` has column height `0` in every column. -/
@[simp, grind =] theorem colHeight_eq_zero_of_one {m : ℕ} (T : PathDominoTiling m 1) (i : ℕ) :
    T.path.colHeight i = 0 := by
  have hle : T.path.colHeight i ≤ 1 := T.path.colHeight_le i
  have hne : T.path.colHeight i ≠ 1 := colHeight_ne_one T i
  omega

private lemma path_one_eq_zeroHeightPath {m : ℕ} (T : PathDominoTiling m 1) :
    T.path = zeroHeightPath m 1 :=
  NortheastPath.ext_colHeight fun i _ ↦ by simp

private lemma aboveRegion_one_eq {m : ℕ} (T : PathDominoTiling m 1) :
    T.path.aboveRegion = Finset.Icc 1 m ×ˢ {1} := by
  rw [path_one_eq_zeroHeightPath T, aboveRegion_zeroHeightPath, gridCells_def]
  simp

private lemma aboveRegion_zeroHeightPath_one (m : ℕ) :
    (zeroHeightPath m 1).aboveRegion = Finset.Icc 1 m ×ˢ {1} := by
  rw [aboveRegion_zeroHeightPath, gridCells_def]
  simp

/-- Canonical bijection between `PathDominoTiling m 1` and `{1, 2}`-board tilings of `[1, m]`. -/
def tilingOneEquivBoardTilings (m : ℕ) :
    PathDominoTiling m 1 ≃
      {σ : Finpartition (Finset.Icc 1 m) // σ.IsBoardTiling ({1, 2} : Set ℕ)} where
  toFun T :=
    ⟨rowStripProjPartition T.abovePart.parts T.abovePart.disjoint
        (T.abovePart.sup_parts.trans (aboveRegion_one_eq T)) T.abovePart.bot_notMem,
      isBoardTiling_rowStripProjPartition T.above_valid T.abovePart.disjoint
        (T.abovePart.sup_parts.trans (aboveRegion_one_eq T)) T.abovePart.bot_notMem⟩
  invFun σ :=
    { path := zeroHeightPath m 1
      abovePart := (rowStripLiftPartition (L := m) (j := 1) σ.1).copy
        (aboveRegion_zeroHeightPath_one m).symm
      belowPart := (⊥ : Finpartition (∅ : Finset (ℕ × ℕ))).copy
        (belowRegion_zeroHeightPath m 1).symm
      above_valid := fun D hD ↦ by
        rw [Finpartition.copy_parts] at hD
        exact isHorizTile_rowStripLiftPartition (by omega) σ.2 D hD
      below_valid := fun D hD ↦ by
        simp only [Finpartition.copy_parts, Finpartition.parts_bot, Finset.map_empty,
          Finset.notMem_empty] at hD
      forced_vert := fun i _ h ↦ by simp [colHeight_zeroHeightPath] at h }
  left_inv T := by
    refine pathDominoTiling_ext (path_one_eq_zeroHeightPath T).symm ?_ ?_
    · rw [Finpartition.copy_parts, parts_rowStripLiftPartition]
      exact rowStripLift_proj_parts T.abovePart.disjoint
        (T.abovePart.sup_parts.trans (aboveRegion_one_eq T)) T.abovePart.bot_notMem
    · rw [Finpartition.copy_parts, Finpartition.parts_bot, Finset.map_empty,
        T.belowPart.parts_eq_empty_iff.mpr (by rw [path_one_eq_zeroHeightPath T]; simp)]
  right_inv σ := by
    ext1
    refine Finpartition.ext ?_
    rw [parts_rowStripProjPartition, Finpartition.copy_parts]
    exact rowStripProj_lift_parts σ.1

/-- Forward block-projection formula for `PaperLib.QFibonomial.tilingOneEquivBoardTilings`. -/
lemma parts_tilingOneEquivBoardTilings_apply (m : ℕ) (T : PathDominoTiling m 1) :
    (tilingOneEquivBoardTilings m T).1.parts = rowStripProj T.abovePart.parts := by
  exact parts_rowStripProjPartition _ _ _ _

/-- Exponent preservation under `(PaperLib.QFibonomial.tilingOneEquivBoardTilings m).symm`. -/
theorem tilingExponent_tilingOneEquivBoardTilings_symm (m : ℕ)
    (σ : {σ : Finpartition (Finset.Icc 1 m) // σ.IsBoardTiling ({1, 2} : Set ℕ)}) :
    tilingExponent ((tilingOneEquivBoardTilings m).symm σ) =
      zeckendorfSubsetSum (stripDominoEndpoints σ.1) := by
  have hbelow : ((tilingOneEquivBoardTilings m).symm σ).belowPart.parts = ∅ := by
    change ((⊥ : Finpartition (∅ : Finset (ℕ × ℕ))).copy
      (belowRegion_zeroHeightPath m 1).symm).parts = ∅
    simp
  have habove : ((tilingOneEquivBoardTilings m).symm σ).abovePart.parts =
      (rowStripLiftPartition (L := m) (j := 1) σ.1).parts := rfl
  rw [tilingExponent_def, hbelow, Finset.sum_empty, add_zero, habove,
    sum_tileExponent_rowStripLift σ.1 σ.2 _, Nat.fib_one, mul_one]

/-- Weight preservation under `(PaperLib.QFibonomial.tilingOneEquivBoardTilings m).symm`. -/
theorem tilingWeight_tilingOneEquivBoardTilings_symm (A : Type*) [Semiring A] (q : A) (m : ℕ)
    (σ : {σ : Finpartition (Finset.Icc 1 m) // σ.IsBoardTiling ({1, 2} : Set ℕ)}) :
    tilingWeight q ((tilingOneEquivBoardTilings m).symm σ) = stripWeight q σ.1 := by
  rw [tilingWeight_def, stripWeight_def, tilingExponent_tilingOneEquivBoardTilings_symm]

/-- One-row weighted sum identity: $\sum_{T \in \mathcal{T}_{m, 1}} w(T) = [F_{m + 1}]_q$ in any
semiring `A`. -/
theorem sum_tilingWeight_one_eq_qInt (A : Type*) [Semiring A] (q : A) (m : ℕ) :
    ∑ T : PathDominoTiling m 1, tilingWeight q T = qInt q (Nat.fib (m + 1)) := by
  classical
  have hsum : ∑ T : PathDominoTiling m 1, tilingWeight q T =
      ∑ σ : {σ : Finpartition (Finset.Icc 1 m) // σ.IsBoardTiling ({1, 2} : Set ℕ)},
        stripWeight q σ.1 :=
    (Fintype.sum_equiv (tilingOneEquivBoardTilings m).symm
      (fun σ ↦ stripWeight q σ.1) (fun T ↦ tilingWeight q T)
      fun σ ↦ (tilingWeight_tilingOneEquivBoardTilings_symm A q m σ).symm).symm
  rw [hsum, sum_stripWeight_subtype_eq_qInt]

/-- One-row weighted sum identity in $q$-Fibonomial form:
$\sum_{T \in \mathcal{T}_{m, 1}} w(T) = \binom{m + 1}{1}_q^F$ in any semiring `A`. -/
theorem sum_tilingWeight_one_eq_qFibonomial (A : Type*) [Semiring A] (q : A) (m : ℕ) :
    ∑ T : PathDominoTiling m 1, tilingWeight q T = qFibonomial q (m + 1) 1 := by
  rw [sum_tilingWeight_one_eq_qInt, qFibonomial_one_right]

end OneRowSpecialization

section InductiveDecompositions

private def pathNorthProj {m n : ℕ} (P : NortheastPath (m + 1) (n + 1))
    (hP : P.colHeight (m + 1) ≤ n) : NortheastPath (m + 1) n :=
  (northeastPathEquivHeightProfile (m + 1) n).symm
    ⟨fun i ↦ P.colHeight (i.1 + 1),
      fun _ _ hij ↦ P.colHeight_mono (by omega) (by omega) (by omega),
      fun i ↦ le_trans (P.colHeight_mono (by omega) (by omega) (by omega)) hP⟩

private lemma colHeight_pathNorthProj {m n : ℕ} (P : NortheastPath (m + 1) (n + 1))
    (hP : P.colHeight (m + 1) ≤ n) (i : ℕ) :
    (pathNorthProj P hP).colHeight i = P.colHeight i := by
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases him : i ≤ m + 1
    · have him' : i - 1 < m + 1 := by omega
      have h := congrArg (fun x ↦ x.1 ⟨i - 1, him'⟩)
        ((northeastPathEquivHeightProfile (m + 1) n).apply_symm_apply
          ⟨fun k : Fin (m + 1) ↦ P.colHeight (k.1 + 1),
            fun _ _ hij ↦ P.colHeight_mono (by omega) (by omega) (by omega),
            fun k ↦ le_trans (P.colHeight_mono (by omega) (by omega) (by omega)) hP⟩)
      change (northeastPathEquivHeightProfile (m + 1) n (pathNorthProj P hP)).1 ⟨i - 1, him'⟩ =
        P.colHeight ((i - 1) + 1) at h
      rw [coe_northeastPathEquivHeightProfile_apply, show i - 1 + 1 = i by omega] at h
      exact h
    · rw [P.colHeight_of_gt (by omega), (pathNorthProj P hP).colHeight_of_gt (by omega)]

private lemma belowRegion_eq_of_colHeight_eq {m n₁ n₂ : ℕ}
    {P₁ : NortheastPath m n₁} {P₂ : NortheastPath m n₂}
    (hcol : ∀ i, P₁.colHeight i = P₂.colHeight i) :
    P₁.belowRegion = P₂.belowRegion := by
  ext c
  simp only [NortheastPath.mem_belowRegion, hcol]

private lemma aboveRegion_north_split {m n : ℕ}
    {P : NortheastPath (m + 1) (n + 1)} {P' : NortheastPath (m + 1) n}
    (hcol : ∀ i, P'.colHeight i = P.colHeight i) :
    P'.aboveRegion ∪ (Finset.Icc 1 (m + 1) ×ˢ {n + 1}) = P.aboveRegion := by
  ext c
  simp only [Finset.mem_union, NortheastPath.mem_aboveRegion, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_singleton, ← hcol]
  have hle : P'.colHeight c.1 ≤ n := P'.colHeight_le c.1
  omega

private lemma disjoint_aboveRegion_topRow (m n : ℕ) (P' : NortheastPath (m + 1) n) :
    Disjoint P'.aboveRegion (Finset.Icc 1 (m + 1) ×ˢ {n + 1}) := by
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  rw [NortheastPath.mem_aboveRegion] at hc1
  rw [Finset.mem_product, Finset.mem_singleton] at hc2
  omega

private lemma north_parts_dichotomy {m n : ℕ}
    (T : PathDominoTiling (m + 1) (n + 1)) (hT : T.path.colHeight (m + 1) ≤ n)
    {D : Finset (ℕ × ℕ)} (hD : D ∈ T.abovePart.parts) :
    D ⊆ (pathNorthProj T.path hT).aboveRegion ∨
      D ⊆ Finset.Icc 1 (m + 1) ×ˢ {n + 1} := by
  have hab := aboveRegion_north_split (colHeight_pathNorthProj T.path hT)
  obtain ⟨p₀, hp₀⟩ := T.abovePart.nonempty_of_mem_parts hD
  have hp₀_reg : p₀ ∈ (pathNorthProj T.path hT).aboveRegion ∪
      (Finset.Icc 1 (m + 1) ×ˢ {n + 1}) :=
    hab.symm ▸ T.abovePart.subset hD hp₀
  have hsnd : ∀ p ∈ D, p.2 = p₀.2 :=
    fun p hp ↦ (T.above_valid D hD).snd_eq hp hp₀
  rcases Finset.mem_union.mp hp₀_reg with hp₀_below | hp₀_top
  · left
    intro p hp
    have hp_reg : p ∈ (pathNorthProj T.path hT).aboveRegion ∪
        (Finset.Icc 1 (m + 1) ×ˢ {n + 1}) :=
      hab.symm ▸ T.abovePart.subset hD hp
    rcases Finset.mem_union.mp hp_reg with hp_b | hp_t
    · exact hp_b
    · exfalso
      rw [NortheastPath.mem_aboveRegion] at hp₀_below
      rw [Finset.mem_product, Finset.mem_singleton] at hp_t
      have h2 := hsnd p hp
      omega
  · right
    intro p hp
    have hp_reg : p ∈ (pathNorthProj T.path hT).aboveRegion ∪
        (Finset.Icc 1 (m + 1) ×ˢ {n + 1}) :=
      hab.symm ▸ T.abovePart.subset hD hp
    rcases Finset.mem_union.mp hp_reg with hp_b | hp_t
    · exfalso
      rw [NortheastPath.mem_aboveRegion] at hp_b
      rw [Finset.mem_product, Finset.mem_singleton] at hp₀_top
      have h2 := hsnd p hp
      omega
    · exact hp_t

private lemma north_belowParts_sup {m n : ℕ}
    (T : PathDominoTiling (m + 1) (n + 1)) (hT : T.path.colHeight (m + 1) ≤ n) :
    (T.abovePart.parts.filter fun D ↦ D ⊆ (pathNorthProj T.path hT).aboveRegion).sup id =
      (pathNorthProj T.path hT).aboveRegion := by
  have hab := aboveRegion_north_split (colHeight_pathNorthProj T.path hT)
  have hdisj := disjoint_aboveRegion_topRow m n (pathNorthProj T.path hT)
  rw [Finset.sup_eq_biUnion]
  ext c
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨D, hD, hc⟩
    exact (Finset.mem_filter.mp hD).2 hc
  · intro hc
    have hc_reg : c ∈ T.path.aboveRegion := hab ▸ Finset.mem_union.mpr (Or.inl hc)
    obtain ⟨D, hD, hcD⟩ := T.abovePart.exists_mem hc_reg
    rcases north_parts_dichotomy T hT hD with hsub | htop
    · exact ⟨D, Finset.mem_filter.mpr ⟨hD, hsub⟩, hcD⟩
    · exact absurd (htop hcD) (Finset.disjoint_left.mp hdisj hc)

private lemma north_topParts_sup {m n : ℕ}
    (T : PathDominoTiling (m + 1) (n + 1)) (hT : T.path.colHeight (m + 1) ≤ n) :
    (T.abovePart.parts.filter fun D ↦ D ⊆ Finset.Icc 1 (m + 1) ×ˢ {n + 1}).sup id =
      Finset.Icc 1 (m + 1) ×ˢ {n + 1} := by
  have hab := aboveRegion_north_split (colHeight_pathNorthProj T.path hT)
  have hdisj := disjoint_aboveRegion_topRow m n (pathNorthProj T.path hT)
  rw [Finset.sup_eq_biUnion]
  ext c
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨D, hD, hc⟩
    exact (Finset.mem_filter.mp hD).2 hc
  · intro hc
    have hc_reg : c ∈ T.path.aboveRegion := hab ▸ Finset.mem_union.mpr (Or.inr hc)
    obtain ⟨D, hD, hcD⟩ := T.abovePart.exists_mem hc_reg
    rcases north_parts_dichotomy T hT hD with hsub | htop
    · exact absurd hc (Finset.disjoint_left.mp hdisj (hsub hcD))
    · exact ⟨D, Finset.mem_filter.mpr ⟨hD, htop⟩, hcD⟩

/-- Case N bijection: tilings in $\mathcal{T}_{m + 1, n + 1}$ whose separating path ends with a
North step (`colHeight (m + 1) ≤ n`) correspond bijectively to pairs `(σ, T')` of a top-row
`{1, 2}`-board tiling of `[1, m + 1]` and a tiling `T' : PathDominoTiling (m + 1) n`. -/
def tilingNorthEquiv (m n : ℕ) :
    {T : PathDominoTiling (m + 1) (n + 1) // T.path.colHeight (m + 1) ≤ n} ≃
      {σ : Finpartition (Finset.Icc 1 (m + 1)) // σ.IsBoardTiling ({1, 2} : Set ℕ)} ×
        PathDominoTiling (m + 1) n where
  toFun T :=
    let P' := pathNorthProj T.1.path T.2
    let topParts := T.1.abovePart.parts.filter fun D ↦ D ⊆ Finset.Icc 1 (m + 1) ×ˢ {n + 1}
    let σ : {σ : Finpartition (Finset.Icc 1 (m + 1)) // σ.IsBoardTiling ({1, 2} : Set ℕ)} :=
      ⟨rowStripProjPartition topParts (T.1.abovePart.disjoint.subset (Finset.filter_subset _ _))
          (north_topParts_sup T.1 T.2)
          (fun h ↦ T.1.abovePart.bot_notMem (Finset.filter_subset _ _ h)),
        isBoardTiling_rowStripProjPartition
          (fun D hD ↦ T.1.above_valid D (Finset.filter_subset _ _ hD))
          (T.1.abovePart.disjoint.subset (Finset.filter_subset _ _))
          (north_topParts_sup T.1 T.2)
          (fun h ↦ T.1.abovePart.bot_notMem (Finset.filter_subset _ _ h))⟩
    let T' : PathDominoTiling (m + 1) n :=
      { path := P'
        abovePart := T.1.abovePart.ofSubset (Finset.filter_subset _ _)
          (north_belowParts_sup T.1 T.2)
        belowPart := T.1.belowPart.copy
          (belowRegion_eq_of_colHeight_eq (colHeight_pathNorthProj T.1.path T.2)).symm
        above_valid := fun D hD ↦ by
          rw [Finpartition.ofSubset_parts] at hD
          exact T.1.above_valid D (Finset.filter_subset _ _ hD)
        below_valid := fun D hD ↦ by
          rw [Finpartition.copy_parts] at hD
          exact T.1.below_valid D hD
        forced_vert := fun i hi hge ↦ by
          rw [Finpartition.copy_parts]
          rw [colHeight_pathNorthProj] at hge ⊢
          exact T.1.forced_vert i hi hge }
    (σ, T')
  invFun p :=
    let σ := p.1
    let T' := p.2
    let P := T'.path.snocNorth
    have hcol : ∀ i, T'.path.colHeight i = P.colHeight i :=
      fun i ↦ (T'.path.colHeight_snocNorth i).symm
    let T : PathDominoTiling (m + 1) (n + 1) :=
      { path := P
        abovePart := finpartitionUnion T'.abovePart
          (rowStripLiftPartition (L := m + 1) (j := n + 1) σ.1)
          (disjoint_aboveRegion_topRow m n T'.path)
          (aboveRegion_north_split hcol)
        belowPart := T'.belowPart.copy (belowRegion_eq_of_colHeight_eq hcol)
        above_valid := fun D hD ↦ by
          rw [parts_finpartitionUnion, Finset.mem_union] at hD
          rcases hD with hD | hD
          · exact T'.above_valid D hD
          · exact isHorizTile_rowStripLiftPartition (Nat.succ_pos n) σ.2 D hD
        below_valid := fun D hD ↦ by
          rw [Finpartition.copy_parts] at hD
          exact T'.below_valid D hD
        forced_vert := fun i hi hge ↦ by
          rw [Finpartition.copy_parts]
          rw [← hcol] at hge ⊢
          exact T'.forced_vert i hi hge }
    ⟨T, by simp [T, P, T'.path.colHeight_le]⟩
  left_inv T := by
    apply Subtype.ext
    refine pathDominoTiling_ext
      (NortheastPath.ext_colHeight fun i _ ↦ by
        rw [NortheastPath.colHeight_snocNorth, colHeight_pathNorthProj])
      ?_ ?_
    · rw [parts_finpartitionUnion, Finpartition.ofSubset_parts, parts_rowStripLiftPartition,
        rowStripLift_proj_parts (T.1.abovePart.disjoint.subset (Finset.filter_subset _ _))
          (north_topParts_sup T.1 T.2)
          (fun h ↦ T.1.abovePart.bot_notMem (Finset.filter_subset _ _ h))]
      ext D
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1),
        fun hD ↦ (north_parts_dichotomy T.1 T.2 hD).imp (fun h1 ↦ ⟨hD, h1⟩) (fun h2 ↦ ⟨hD, h2⟩)⟩
    · simp
  right_inv p := by
    rcases p with ⟨σ, T'⟩
    ext1
    · apply Subtype.ext
      refine Finpartition.ext ?_
      dsimp only
      rw [parts_rowStripProjPartition, parts_finpartitionUnion]
      have hfilt :
          (T'.abovePart.parts ∪
              (rowStripLiftPartition (L := m + 1) (j := n + 1) σ.1).parts).filter
            (fun D ↦ D ⊆ Finset.Icc 1 (m + 1) ×ˢ {n + 1}) =
            (rowStripLiftPartition (L := m + 1) (j := n + 1) σ.1).parts := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hD | hD, hsub⟩
          · exfalso
            obtain ⟨x, hx⟩ := T'.abovePart.nonempty_of_mem_parts hD
            exact Finset.disjoint_left.mp (disjoint_aboveRegion_topRow m n T'.path)
              (T'.abovePart.subset hD hx) (hsub hx)
          · exact hD
        · intro hD
          exact ⟨Or.inr hD, (rowStripLiftPartition (L := m + 1) (j := n + 1) σ.1).subset hD⟩
      rw [hfilt]
      exact rowStripProj_lift_parts σ.1
    · refine pathDominoTiling_ext
        (NortheastPath.ext_colHeight fun i _ ↦ by
          rw [colHeight_pathNorthProj, NortheastPath.colHeight_snocNorth])
        ?_ ?_
      · dsimp only
        rw [Finpartition.ofSubset_parts, parts_finpartitionUnion]
        have hPeq :
            pathNorthProj T'.path.snocNorth (by simp [T'.path.colHeight_le]) = T'.path :=
          NortheastPath.ext_colHeight fun i _ ↦ by
            rw [colHeight_pathNorthProj, NortheastPath.colHeight_snocNorth]
        rw [hPeq]
        ext D
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hD | hD, hsub⟩
          · exact hD
          · exfalso
            obtain ⟨x, hx⟩ :=
              (rowStripLiftPartition (L := m + 1) (j := n + 1) σ.1).nonempty_of_mem_parts hD
            exact Finset.disjoint_left.mp (disjoint_aboveRegion_topRow m n T'.path) (hsub hx)
              ((rowStripLiftPartition (L := m + 1) (j := n + 1) σ.1).subset hD hx)
        · intro hD
          exact ⟨Or.inl hD, T'.abovePart.subset hD⟩
      · simp

/-- Exponent addition formula for Case N under
`(PaperLib.QFibonomial.tilingNorthEquiv m n).symm`. -/
theorem tilingExponent_tilingNorthEquiv_symm (m n : ℕ)
    (σ : {σ : Finpartition (Finset.Icc 1 (m + 1)) // σ.IsBoardTiling ({1, 2} : Set ℕ)})
    (T' : PathDominoTiling (m + 1) n) :
    tilingExponent ((tilingNorthEquiv m n).symm (σ, T')).1 =
      zeckendorfSubsetSum (stripDominoEndpoints σ.1) * Nat.fib (n + 1) + tilingExponent T' := by
  have habove : ((tilingNorthEquiv m n).symm (σ, T')).1.abovePart.parts =
      T'.abovePart.parts ∪ (rowStripLiftPartition (L := m + 1) (j := n + 1) σ.1).parts := rfl
  have hbelow : ((tilingNorthEquiv m n).symm (σ, T')).1.belowPart.parts =
      T'.belowPart.parts := rfl
  have hpath : ((tilingNorthEquiv m n).symm (σ, T')).1.path = T'.path.snocNorth := rfl
  have hdisj := disjoint_parts_of_disjoint T'.abovePart
    (rowStripLiftPartition (L := m + 1) (j := n + 1) σ.1)
    (disjoint_aboveRegion_topRow m n T'.path)
  have hsum_ab :
      ∑ D ∈ T'.abovePart.parts, tileExponent T'.path.snocNorth D =
        ∑ D ∈ T'.abovePart.parts, tileExponent T'.path D :=
    Finset.sum_congr rfl fun D hD ↦
      tileExponent_eq_of_isHorizTile _ _ (T'.above_valid D hD)
  have hsum_bel :
      ∑ D ∈ T'.belowPart.parts, tileExponent T'.path.snocNorth D =
        ∑ D ∈ T'.belowPart.parts, tileExponent T'.path D :=
    Finset.sum_congr rfl fun D hD ↦
      tileExponent_eq_of_isVertTile (T'.below_valid D hD)
        fun i _ _ ↦ T'.path.colHeight_snocNorth i
  rw [tilingExponent_def, habove, hbelow, hpath, Finset.sum_union hdisj, hsum_ab, hsum_bel,
    sum_tileExponent_rowStripLift σ.1 σ.2 T'.path.snocNorth, tilingExponent_def]
  ring

/-- Weight factorization for Case N under `(PaperLib.QFibonomial.tilingNorthEquiv m n).symm` in
any semiring `A`. -/
theorem tilingWeight_tilingNorthEquiv_symm (A : Type*) [Semiring A] (q : A) (m n : ℕ)
    (σ : {σ : Finpartition (Finset.Icc 1 (m + 1)) // σ.IsBoardTiling ({1, 2} : Set ℕ)})
    (T' : PathDominoTiling (m + 1) n) :
    tilingWeight q ((tilingNorthEquiv m n).symm (σ, T')).1 =
      stripWeight (q ^ Nat.fib (n + 1)) σ.1 * tilingWeight q T' := by
  rw [tilingWeight_def, tilingExponent_tilingNorthEquiv_symm, pow_add,
    mul_comm _ (Nat.fib (n + 1)), pow_mul, stripWeight_def, tilingWeight_def]

/-- Weighted sum over Case N tilings on `(m + 1) × (n + 1)`. -/
theorem sum_tilingWeight_north (A : Type*) [Semiring A] (q : A) (m n : ℕ) :
    ∑ T : {T : PathDominoTiling (m + 1) (n + 1) // T.path.colHeight (m + 1) ≤ n},
      tilingWeight q T.1 =
      qInt (q ^ Nat.fib (n + 1)) (Nat.fib (m + 2)) *
        ∑ T' : PathDominoTiling (m + 1) n, tilingWeight q T' := by
  classical
  have hsum :
      ∑ T : {T : PathDominoTiling (m + 1) (n + 1) // T.path.colHeight (m + 1) ≤ n},
          tilingWeight q T.1 =
        ∑ p : {σ : Finpartition (Finset.Icc 1 (m + 1)) // σ.IsBoardTiling ({1, 2} : Set ℕ)} ×
            PathDominoTiling (m + 1) n,
          stripWeight (q ^ Nat.fib (n + 1)) p.1.1 * tilingWeight q p.2 :=
    (Fintype.sum_equiv (tilingNorthEquiv m n).symm
      (fun p ↦ stripWeight (q ^ Nat.fib (n + 1)) p.1.1 * tilingWeight q p.2)
      (fun T ↦ tilingWeight q T.1)
      fun p ↦ (tilingWeight_tilingNorthEquiv_symm A q m n p.1 p.2).symm).symm
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_stripWeight_subtype_eq_qInt]

/-- On an `(m + 1) × 1` grid, no path-domino tiling ends with an East step at height `1`. -/
theorem isEmpty_pathDominoTiling_east_one (m : ℕ) :
    IsEmpty {T : PathDominoTiling (m + 1) 1 // T.path.colHeight (m + 1) = 1} :=
  ⟨fun T ↦ colHeight_ne_one T.1 (m + 1) T.2⟩

private def pathEastProj {m k : ℕ} (P : NortheastPath (m + 1) k) : NortheastPath m k :=
  (northeastPathEquivHeightProfile m k).symm
    ⟨fun i ↦ P.colHeight (i.1 + 1),
      fun _ _ hij ↦ P.colHeight_mono (by omega) (by omega) (by omega),
      fun i ↦ P.colHeight_le (i.1 + 1)⟩

private lemma colHeight_pathEastProj {m k : ℕ} (P : NortheastPath (m + 1) k)
    {i : ℕ} (hi : i ≤ m) :
    (pathEastProj P).colHeight i = P.colHeight i := by
  by_cases hi0 : i = 0
  · subst hi0; simp
  · have him : i - 1 < m := by omega
    have h := congrArg (fun x ↦ x.1 ⟨i - 1, him⟩)
      ((northeastPathEquivHeightProfile m k).apply_symm_apply
        ⟨fun j : Fin m ↦ P.colHeight (j.1 + 1),
          fun _ _ hij ↦ P.colHeight_mono (by omega) (by omega) (by omega),
          fun j ↦ P.colHeight_le (j.1 + 1)⟩)
    change (northeastPathEquivHeightProfile m k (pathEastProj P)).1 ⟨i - 1, him⟩ =
      P.colHeight ((i - 1) + 1) at h
    rw [coe_northeastPathEquivHeightProfile_apply, show i - 1 + 1 = i by omega] at h
    exact h

private lemma aboveRegion_east_eq {m k : ℕ}
    {P : NortheastPath (m + 1) k} {P'' : NortheastPath m k}
    (hP : P.colHeight (m + 1) = k)
    (hcol : ∀ i ≤ m, P.colHeight i = P''.colHeight i) :
    P.aboveRegion = P''.aboveRegion := by
  ext c
  simp only [NortheastPath.mem_aboveRegion]
  constructor
  · rintro ⟨hc1, hcm, hlt, hck⟩
    have hne : c.1 ≠ m + 1 := by
      intro heq
      rw [heq, hP] at hlt
      omega
    have hle : c.1 ≤ m := by omega
    rw [hcol c.1 hle] at hlt
    exact ⟨hc1, hle, hlt, hck⟩
  · rintro ⟨hc1, hcm, hlt, hck⟩
    rw [← hcol c.1 hcm] at hlt
    exact ⟨hc1, by omega, hlt, hck⟩

private lemma belowRegion_east_split {m n' : ℕ}
    {P : NortheastPath (m + 1) (n' + 2)} {P'' : NortheastPath m (n' + 2)}
    (hP : P.colHeight (m + 1) = n' + 2)
    (hcol : ∀ i ≤ m, P.colHeight i = P''.colHeight i) :
    P''.belowRegion ∪ (({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n' ∪
      vertDominoCells (m + 1) (n' + 2)) = P.belowRegion := by
  ext c
  simp only [Finset.mem_union, NortheastPath.mem_belowRegion, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_Icc, mem_vertDominoCells]
  constructor
  · rintro (⟨h1, hm, h2, hc⟩ | (⟨hcm, h1, hn⟩ | (rfl | rfl)))
    · exact ⟨h1, by omega, h2, by rw [hcol c.1 hm]; exact hc⟩
    · exact ⟨by omega, by omega, h1, by rw [hcm, hP]; omega⟩
    · exact ⟨by omega, le_rfl, by omega, by rw [hP]; omega⟩
    · exact ⟨by omega, le_rfl, by omega, by rw [hP]⟩
  · rintro ⟨h1, hm, h2, hc⟩
    by_cases hle : c.1 ≤ m
    · exact Or.inl ⟨h1, hle, h2, by rw [← hcol c.1 hle]; exact hc⟩
    · have hcm : c.1 = m + 1 := by omega
      rw [hcm, hP] at hc
      by_cases hn : c.2 ≤ n'
      · exact Or.inr (Or.inl ⟨hcm, h2, hn⟩)
      · exact Or.inr (Or.inr (by
          rcases (show c.2 = n' + 1 ∨ c.2 = n' + 2 by omega) with h | h
          · left; exact Prod.ext hcm h
          · right; exact Prod.ext hcm h))

private lemma disjoint_colStrip_forcedDom (m n' : ℕ) :
    Disjoint (({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n') (vertDominoCells (m + 1) (n' + 2)) := by
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  rw [Finset.mem_product, Finset.mem_Icc] at hc1
  rw [mem_vertDominoCells] at hc2
  rcases hc2 with rfl | rfl <;> simp at hc1

private lemma disjoint_belowRegion_rightCol {m n' : ℕ} (P'' : NortheastPath m (n' + 2)) :
    Disjoint P''.belowRegion
      (({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n' ∪ vertDominoCells (m + 1) (n' + 2)) := by
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  rw [NortheastPath.mem_belowRegion] at hc1
  rw [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, mem_vertDominoCells] at hc2
  rcases hc2 with ⟨h, _⟩ | (rfl | rfl)
  · omega
  · simp at hc1
  · simp at hc1

private lemma east_forcedDom_mem_parts {m n' : ℕ}
    (T : PathDominoTiling (m + 1) (n' + 2)) (hT : T.path.colHeight (m + 1) = n' + 2) :
    vertDominoCells (m + 1) (n' + 2) ∈ T.belowPart.parts := by
  have hm := T.forced_vert (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by omega)
  rwa [hT] at hm

private lemma east_parts_trichotomy {m n' : ℕ}
    (T : PathDominoTiling (m + 1) (n' + 2)) (hT : T.path.colHeight (m + 1) = n' + 2)
    {D : Finset (ℕ × ℕ)} (hD : D ∈ T.belowPart.parts) :
    D = vertDominoCells (m + 1) (n' + 2) ∨
      D ⊆ (pathEastProj T.path).belowRegion ∨
      D ⊆ ({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n' := by
  by_cases heq : D = vertDominoCells (m + 1) (n' + 2)
  · exact Or.inl heq
  · right
    have hV := east_forcedDom_mem_parts T hT
    have hdisjDV := T.belowPart.disjoint hD hV heq
    have hreg := belowRegion_east_split hT fun _ hi ↦ (colHeight_pathEastProj T.path hi).symm
    obtain ⟨p₀, hp₀⟩ := T.belowPart.nonempty_of_mem_parts hD
    have hp₀_reg : p₀ ∈ (pathEastProj T.path).belowRegion ∪
        (({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n' ∪ vertDominoCells (m + 1) (n' + 2)) :=
      hreg.symm ▸ T.belowPart.subset hD hp₀
    have hp₀_notV : p₀ ∉ vertDominoCells (m + 1) (n' + 2) :=
      fun h ↦ Finset.disjoint_left.mp hdisjDV hp₀ h
    have hfst : ∀ p ∈ D, p.1 = p₀.1 := fun p hp ↦ (T.below_valid D hD).fst_eq hp hp₀
    rcases Finset.mem_union.mp hp₀_reg with hp₀_L | hp₀_R
    · left
      intro p hp
      have hp_reg : p ∈ (pathEastProj T.path).belowRegion ∪
          (({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n' ∪ vertDominoCells (m + 1) (n' + 2)) :=
        hreg.symm ▸ T.belowPart.subset hD hp
      rcases Finset.mem_union.mp hp_reg with hpL | hpR
      · exact hpL
      · exfalso
        have hp_notV : p ∉ vertDominoCells (m + 1) (n' + 2) :=
          fun h ↦ Finset.disjoint_left.mp hdisjDV hp h
        rw [NortheastPath.mem_belowRegion] at hp₀_L
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hpR
        rcases hpR with ⟨hp1, _⟩ | hpV
        · have h1 := hfst p hp; omega
        · exact hp_notV hpV
    · right
      have hp₀_C : p₀ ∈ ({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n' :=
        (Finset.mem_union.mp hp₀_R).resolve_right hp₀_notV
      intro p hp
      have hp_reg : p ∈ (pathEastProj T.path).belowRegion ∪
          (({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n' ∪ vertDominoCells (m + 1) (n' + 2)) :=
        hreg.symm ▸ T.belowPart.subset hD hp
      have hp_notV : p ∉ vertDominoCells (m + 1) (n' + 2) :=
        fun h ↦ Finset.disjoint_left.mp hdisjDV hp h
      rcases Finset.mem_union.mp hp_reg with hpL | hpR
      · exfalso
        rw [NortheastPath.mem_belowRegion] at hpL
        rw [Finset.mem_product, Finset.mem_singleton] at hp₀_C
        have h1 := hfst p hp; omega
      · exact (Finset.mem_union.mp hpR).resolve_right hp_notV

private lemma east_leftParts_sup {m n' : ℕ}
    (T : PathDominoTiling (m + 1) (n' + 2)) (hT : T.path.colHeight (m + 1) = n' + 2) :
    (T.belowPart.parts.filter fun D ↦ D ⊆ (pathEastProj T.path).belowRegion).sup id =
      (pathEastProj T.path).belowRegion := by
  have hreg := belowRegion_east_split hT fun _ hi ↦ (colHeight_pathEastProj T.path hi).symm
  have hdisj := disjoint_belowRegion_rightCol (pathEastProj T.path) (n' := n')
  rw [Finset.sup_eq_biUnion]
  ext c
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨D, hD, hc⟩
    exact (Finset.mem_filter.mp hD).2 hc
  · intro hc
    have hc_reg : c ∈ T.path.belowRegion := hreg ▸ Finset.mem_union.mpr (Or.inl hc)
    obtain ⟨D, hD, hcD⟩ := T.belowPart.exists_mem hc_reg
    rcases east_parts_trichotomy T hT hD with rfl | hL | hC
    · exfalso
      exact Finset.disjoint_left.mp hdisj hc (Finset.mem_union.mpr (Or.inr hcD))
    · exact ⟨D, Finset.mem_filter.mpr ⟨hD, hL⟩, hcD⟩
    · exfalso
      exact Finset.disjoint_left.mp hdisj hc (Finset.mem_union.mpr (Or.inl (hC hcD)))

private lemma east_colParts_sup {m n' : ℕ}
    (T : PathDominoTiling (m + 1) (n' + 2)) (hT : T.path.colHeight (m + 1) = n' + 2) :
    (T.belowPart.parts.filter fun D ↦ D ⊆ ({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n').sup id =
      ({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n' := by
  have hreg := belowRegion_east_split hT fun _ hi ↦ (colHeight_pathEastProj T.path hi).symm
  have hdisjL := disjoint_belowRegion_rightCol (pathEastProj T.path) (n' := n')
  have hdisjV := disjoint_colStrip_forcedDom m n'
  rw [Finset.sup_eq_biUnion]
  ext c
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨D, hD, hc⟩
    exact (Finset.mem_filter.mp hD).2 hc
  · intro hc
    have hc_reg : c ∈ T.path.belowRegion :=
      hreg ▸ Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hc)))
    obtain ⟨D, hD, hcD⟩ := T.belowPart.exists_mem hc_reg
    rcases east_parts_trichotomy T hT hD with rfl | hL | hC
    · exact absurd hcD (Finset.disjoint_left.mp hdisjV hc)
    · exfalso
      exact Finset.disjoint_left.mp hdisjL (hL hcD) (Finset.mem_union.mpr (Or.inl hc))
    · exact ⟨D, Finset.mem_filter.mpr ⟨hD, hC⟩, hcD⟩

/-- Case E bijection for `n = n' + 1 ≥ 1`: tilings in $\mathcal{T}_{m + 1, n' + 2}$ whose
separating path ends with an East step (`colHeight (m + 1) = n' + 2`) correspond bijectively to
pairs `(τ, T'')` of a column-strip `{1, 2}`-board tiling of `[1, n']` and a tiling
`T'' : PathDominoTiling m (n' + 2)`. -/
def tilingEastEquiv (m n' : ℕ) :
    {T : PathDominoTiling (m + 1) (n' + 2) // T.path.colHeight (m + 1) = n' + 2} ≃
      {τ : Finpartition (Finset.Icc 1 n') // τ.IsBoardTiling ({1, 2} : Set ℕ)} ×
        PathDominoTiling m (n' + 2) where
  toFun T :=
    let P'' := pathEastProj T.1.path
    let colParts := T.1.belowPart.parts.filter fun D ↦ D ⊆ ({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n'
    let hcol : ∀ i ≤ m, T.1.path.colHeight i = P''.colHeight i :=
      fun _ hi ↦ (colHeight_pathEastProj T.1.path hi).symm
    let τ : {τ : Finpartition (Finset.Icc 1 n') // τ.IsBoardTiling ({1, 2} : Set ℕ)} :=
      ⟨colStripProjPartition colParts (T.1.belowPart.disjoint.subset (Finset.filter_subset _ _))
          (east_colParts_sup T.1 T.2)
          (fun h ↦ T.1.belowPart.bot_notMem (Finset.filter_subset _ _ h)),
        isBoardTiling_colStripProjPartition
          (fun D hD ↦ T.1.below_valid D (Finset.filter_subset _ _ hD))
          (T.1.belowPart.disjoint.subset (Finset.filter_subset _ _))
          (east_colParts_sup T.1 T.2)
          (fun h ↦ T.1.belowPart.bot_notMem (Finset.filter_subset _ _ h))⟩
    let T'' : PathDominoTiling m (n' + 2) :=
      { path := P''
        abovePart := T.1.abovePart.copy (aboveRegion_east_eq T.2 hcol)
        belowPart := T.1.belowPart.ofSubset (Finset.filter_subset _ _)
          (east_leftParts_sup T.1 T.2)
        above_valid := fun D hD ↦ by
          rw [Finpartition.copy_parts] at hD
          exact T.1.above_valid D hD
        below_valid := fun D hD ↦ by
          rw [Finpartition.ofSubset_parts] at hD
          exact T.1.below_valid D (Finset.filter_subset _ _ hD)
        forced_vert := fun i hi hge ↦ by
          have him : i ≤ m := (Finset.mem_Icc.mp hi).2
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          rw [Finpartition.ofSubset_parts, Finset.mem_filter]
          rw [colHeight_pathEastProj T.1.path him] at hge ⊢
          have hmem := T.1.forced_vert i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩) hge
          refine ⟨hmem, fun c hc ↦ ?_⟩
          have hc_bel := T.1.belowPart.subset hmem hc
          rw [NortheastPath.mem_belowRegion] at hc_bel ⊢
          have hcfst : c.1 = i := by
            rw [mem_vertDominoCells] at hc
            rcases hc with rfl | rfl <;> rfl
          refine ⟨hc_bel.1, by omega, hc_bel.2.2.1, ?_⟩
          rw [colHeight_pathEastProj T.1.path (by omega)]
          exact hc_bel.2.2.2 }
    (τ, T'')
  invFun p :=
    let τ := p.1
    let T'' := p.2
    let P := T''.path.snocEast
    have hP : P.colHeight (m + 1) = n' + 2 := by simp [P]
    have hcol : ∀ i ≤ m, P.colHeight i = T''.path.colHeight i := fun i hi ↦ by
      rw [NortheastPath.colHeight_snocEast, ite_eq_right (by omega)]
    let rightPart := finpartitionUnion
      (colStripLiftPartition (i := m + 1) (L := n') τ.1)
      (Finpartition.indiscrete (vertDominoCells_ne_bot (m + 1) (n' + 2)))
      (disjoint_colStrip_forcedDom m n') rfl
    let T : PathDominoTiling (m + 1) (n' + 2) :=
      { path := P
        abovePart := T''.abovePart.copy (aboveRegion_east_eq hP hcol).symm
        belowPart := finpartitionUnion T''.belowPart rightPart
          (disjoint_belowRegion_rightCol T''.path)
          (belowRegion_east_split hP hcol)
        above_valid := fun D hD ↦ by
          rw [Finpartition.copy_parts] at hD
          exact T''.above_valid D hD
        below_valid := fun D hD ↦ by
          rw [parts_finpartitionUnion, parts_finpartitionUnion, Finpartition.indiscrete_parts,
            Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at hD
          rcases hD with hD | (hD | rfl)
          · exact T''.below_valid D hD
          · exact isVertTile_colStripLiftPartition (Nat.succ_pos m) τ.2 D hD
          · exact isVertTile_iff.mpr (Or.inr ⟨m + 1, n' + 2, Nat.succ_pos m, by omega, rfl⟩)
        forced_vert := fun i hi hge ↦ by
          rw [parts_finpartitionUnion, parts_finpartitionUnion, Finpartition.indiscrete_parts,
            Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
          rw [Finset.mem_Icc] at hi
          by_cases him : i ≤ m
          · left
            rw [hcol i him] at hge ⊢
            exact T''.forced_vert i (Finset.mem_Icc.mpr ⟨hi.1, him⟩) hge
          · have him1 : i = m + 1 := by omega
            subst him1
            right; right
            rw [hP] }
    ⟨T, hP⟩
  left_inv T := by
    apply Subtype.ext
    refine pathDominoTiling_ext
      (NortheastPath.ext_colHeight fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        rw [NortheastPath.colHeight_snocEast]
        split_ifs with heq
        · exact heq ▸ T.2.symm
        · exact colHeight_pathEastProj T.1.path (by omega))
      ?_ ?_
    · simp
    · rw [parts_finpartitionUnion, parts_finpartitionUnion, Finpartition.ofSubset_parts,
        parts_colStripLiftPartition, Finpartition.indiscrete_parts,
        colStripLift_proj_parts (T.1.belowPart.disjoint.subset (Finset.filter_subset _ _))
          (east_colParts_sup T.1 T.2)
          (fun h ↦ T.1.belowPart.bot_notMem (Finset.filter_subset _ _ h))]
      ext D
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro (h | (h | rfl))
        · exact h.1
        · exact h.1
        · exact east_forcedDom_mem_parts T.1 T.2
      · intro hD
        rcases east_parts_trichotomy T.1 T.2 hD with rfl | hL | hC
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨hD, hL⟩
        · exact Or.inr (Or.inl ⟨hD, hC⟩)
  right_inv p := by
    rcases p with ⟨τ, T''⟩
    ext1
    · apply Subtype.ext
      refine Finpartition.ext ?_
      dsimp only
      rw [parts_colStripProjPartition, parts_finpartitionUnion, parts_finpartitionUnion,
        Finpartition.indiscrete_parts]
      have hfilt :
          (T''.belowPart.parts ∪
              ((colStripLiftPartition (i := m + 1) (L := n') τ.1).parts ∪
                {vertDominoCells (m + 1) (n' + 2)})).filter
            (fun D ↦ D ⊆ ({m + 1} : Finset ℕ) ×ˢ Finset.Icc 1 n') =
            (colStripLiftPartition (i := m + 1) (L := n') τ.1).parts := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hD | (hD | rfl), hsub⟩
          · exfalso
            obtain ⟨x, hx⟩ := T''.belowPart.nonempty_of_mem_parts hD
            exact Finset.disjoint_left.mp (disjoint_belowRegion_rightCol T''.path (n' := n'))
              (T''.belowPart.subset hD hx) (Finset.mem_union.mpr (Or.inl (hsub hx)))
          · exact hD
          · exfalso
            have hx : (m + 1, n' + 2) ∈ vertDominoCells (m + 1) (n' + 2) :=
              mem_vertDominoCells.mpr (Or.inr rfl)
            exact Finset.disjoint_left.mp (disjoint_colStrip_forcedDom m n') (hsub hx) hx
        · intro hD
          exact ⟨Or.inr (Or.inl hD),
            (colStripLiftPartition (i := m + 1) (L := n') τ.1).subset hD⟩
      rw [hfilt]
      exact colStripProj_lift_parts τ.1
    · refine pathDominoTiling_ext
        (NortheastPath.ext_colHeight fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          rw [colHeight_pathEastProj, NortheastPath.colHeight_snocEast,
            ite_eq_right (by omega)]
          exact hi.2)
        (by simp) ?_
      dsimp only
      have hPeq : pathEastProj T''.path.snocEast = T''.path :=
        NortheastPath.ext_colHeight fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          rw [colHeight_pathEastProj _ hi.2, NortheastPath.colHeight_snocEast,
            ite_eq_right (by omega)]
      rw [Finpartition.ofSubset_parts, hPeq]
      ext D
      simp only [Finset.mem_filter, parts_finpartitionUnion, Finpartition.indiscrete_parts,
        Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hD | (hD | rfl), hsub⟩
        · exact hD
        · exfalso
          obtain ⟨x, hx⟩ :=
            (colStripLiftPartition (i := m + 1) (L := n') τ.1).nonempty_of_mem_parts hD
          exact Finset.disjoint_left.mp (disjoint_belowRegion_rightCol T''.path (n' := n'))
            (hsub hx) (Finset.mem_union.mpr (Or.inl
              ((colStripLiftPartition (i := m + 1) (L := n') τ.1).subset hD hx)))
        · exfalso
          have hx : (m + 1, n' + 2) ∈ vertDominoCells (m + 1) (n' + 2) :=
            mem_vertDominoCells.mpr (Or.inr rfl)
          exact Finset.disjoint_left.mp (disjoint_belowRegion_rightCol T''.path (n' := n'))
            (hsub hx) (Finset.mem_union.mpr (Or.inr hx))
      · intro hD
        exact ⟨Or.inl hD, T''.belowPart.subset hD⟩

/-- Exponent addition formula for Case E under
`(PaperLib.QFibonomial.tilingEastEquiv m n').symm`. -/
theorem tilingExponent_tilingEastEquiv_symm (m n' : ℕ)
    (τ : {τ : Finpartition (Finset.Icc 1 n') // τ.IsBoardTiling ({1, 2} : Set ℕ)})
    (T'' : PathDominoTiling m (n' + 2)) :
    tilingExponent ((tilingEastEquiv m n').symm (τ, T'')).1 =
      Nat.fib (m + 2) * Nat.fib (n' + 2) +
        zeckendorfSubsetSum (stripDominoEndpoints τ.1) * Nat.fib (m + 1) +
        tilingExponent T'' := by
  have habove : ((tilingEastEquiv m n').symm (τ, T'')).1.abovePart.parts =
      T''.abovePart.parts := rfl
  have hbelow : ((tilingEastEquiv m n').symm (τ, T'')).1.belowPart.parts =
      T''.belowPart.parts ∪
        ((colStripLiftPartition (i := m + 1) (L := n') τ.1).parts ∪
          {vertDominoCells (m + 1) (n' + 2)}) := by
    change T''.belowPart.parts ∪
        ((colStripLiftPartition (i := m + 1) (L := n') τ.1).parts ∪
          (Finpartition.indiscrete (vertDominoCells_ne_bot (m + 1) (n' + 2))).parts) = _
    rw [Finpartition.indiscrete_parts]
  have hpath : ((tilingEastEquiv m n').symm (τ, T'')).1.path = T''.path.snocEast := rfl
  have hdisj_LR := disjoint_parts_of_disjoint T''.belowPart
    (finpartitionUnion (colStripLiftPartition (i := m + 1) (L := n') τ.1)
      (Finpartition.indiscrete (vertDominoCells_ne_bot (m + 1) (n' + 2)))
      (disjoint_colStrip_forcedDom m n') rfl)
    (disjoint_belowRegion_rightCol T''.path)
  have hdisj_CV := disjoint_parts_of_disjoint
    (colStripLiftPartition (i := m + 1) (L := n') τ.1)
    (Finpartition.indiscrete (vertDominoCells_ne_bot (m + 1) (n' + 2)))
    (disjoint_colStrip_forcedDom m n')
  rw [parts_finpartitionUnion, Finpartition.indiscrete_parts] at hdisj_LR
  rw [Finpartition.indiscrete_parts] at hdisj_CV
  have hsum_ab :
      ∑ D ∈ T''.abovePart.parts, tileExponent T''.path.snocEast D =
        ∑ D ∈ T''.abovePart.parts, tileExponent T''.path D :=
    Finset.sum_congr rfl fun D hD ↦
      tileExponent_eq_of_isHorizTile _ _ (T''.above_valid D hD)
  have hsum_bel :
      ∑ D ∈ T''.belowPart.parts, tileExponent T''.path.snocEast D =
        ∑ D ∈ T''.belowPart.parts, tileExponent T''.path D :=
    Finset.sum_congr rfl fun D hD ↦
      tileExponent_eq_of_isVertTile (T''.below_valid D hD) fun i j hij ↦ by
        have hsub := T''.belowPart.subset hD hij
        rw [NortheastPath.mem_belowRegion] at hsub
        rw [NortheastPath.colHeight_snocEast, ite_eq_right (by omega)]
  have hcol_sum :
      ∑ D ∈ (colStripLiftPartition (i := m + 1) (L := n') τ.1).parts,
          tileExponent T''.path.snocEast D =
        Nat.fib (m + 1) * zeckendorfSubsetSum (stripDominoEndpoints τ.1) :=
    sum_tileExponent_colStripLift τ.1 τ.2 T''.path.snocEast (by simp)
  have hV_val :
      tileExponent T''.path.snocEast (vertDominoCells (m + 1) (n' + 2)) =
        Nat.fib (m + 2) * Nat.fib (n' + 2) := by
    rw [tileExponent_vertDominoCells _ (by omega), ite_eq_left (by simp)]
  rw [tilingExponent_def, habove, hbelow, hpath, Finset.sum_union hdisj_LR,
    Finset.sum_union hdisj_CV, Finset.sum_singleton, hsum_ab, hsum_bel, hcol_sum, hV_val,
    tilingExponent_def]
  ring

/-- Weight factorization for Case E under `(PaperLib.QFibonomial.tilingEastEquiv m n').symm` in
any semiring `A`. -/
theorem tilingWeight_tilingEastEquiv_symm (A : Type*) [Semiring A] (q : A) (m n' : ℕ)
    (τ : {τ : Finpartition (Finset.Icc 1 n') // τ.IsBoardTiling ({1, 2} : Set ℕ)})
    (T'' : PathDominoTiling m (n' + 2)) :
    tilingWeight q ((tilingEastEquiv m n').symm (τ, T'')).1 =
      q ^ (Nat.fib (m + 2) * Nat.fib (n' + 2)) *
        stripWeight (q ^ Nat.fib (m + 1)) τ.1 * tilingWeight q T'' := by
  have hp : q ^ (zeckendorfSubsetSum (stripDominoEndpoints τ.1) * Nat.fib (m + 1)) =
      (q ^ Nat.fib (m + 1)) ^ zeckendorfSubsetSum (stripDominoEndpoints τ.1) := by
    rw [mul_comm, pow_mul]
  rw [tilingWeight_def, tilingExponent_tilingEastEquiv_symm, pow_add, pow_add, hp,
    stripWeight_def, tilingWeight_def]

/-- Weighted sum over Case E tilings on `(m + 1) × (n + 1)` for every `n : ℕ`. -/
theorem sum_tilingWeight_east (A : Type*) [Semiring A] (q : A) (m n : ℕ) :
    ∑ T : {T : PathDominoTiling (m + 1) (n + 1) // T.path.colHeight (m + 1) = n + 1},
      tilingWeight q T.1 =
      q ^ (Nat.fib (m + 2) * Nat.fib (n + 1)) * qInt (q ^ Nat.fib (m + 1)) (Nat.fib n) *
        ∑ T'' : PathDominoTiling m (n + 1), tilingWeight q T'' := by
  cases n with
  | zero =>
    have := isEmpty_pathDominoTiling_east_one m
    simp
  | succ n' =>
    classical
    have hsum :
        ∑ T : {T : PathDominoTiling (m + 1) (n' + 2) // T.path.colHeight (m + 1) = n' + 2},
            tilingWeight q T.1 =
          ∑ p : {τ : Finpartition (Finset.Icc 1 n') // τ.IsBoardTiling ({1, 2} : Set ℕ)} ×
              PathDominoTiling m (n' + 2),
            q ^ (Nat.fib (m + 2) * Nat.fib (n' + 2)) *
              (stripWeight (q ^ Nat.fib (m + 1)) p.1.1 * tilingWeight q p.2) :=
      (Fintype.sum_equiv (tilingEastEquiv m n').symm
        (fun p ↦ q ^ (Nat.fib (m + 2) * Nat.fib (n' + 2)) *
          (stripWeight (q ^ Nat.fib (m + 1)) p.1.1 * tilingWeight q p.2))
        (fun T ↦ tilingWeight q T.1)
        fun p ↦ by
          rw [tilingWeight_tilingEastEquiv_symm, mul_assoc]).symm
    rw [hsum, ← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_stripWeight_subtype_eq_qInt, mul_assoc]

end InductiveDecompositions

section MainTheoremAndCorollaries

/-- **Bergeron–Ceballos–Küstner Weighted Path-Domino Tiling Theorem**: for all `m, n : ℕ`, every
semiring `A`, and every `q : A`, the sum of $q$-weights over `PathDominoTiling m n` equals the
$q$-Fibonomial coefficient $\binom{m + n}{n}_q^F$. -/
theorem sum_tilingWeight_eq_qFibonomial (A : Type*) [Semiring A] (q : A) (m n : ℕ) :
    ∑ T : PathDominoTiling m n, tilingWeight q T = qFibonomial q (m + n) n := by
  induction hmn : m + n using Nat.strong_induction_on generalizing m n with
  | ind s ih =>
    cases m with
    | zero =>
      rw [sum_tilingWeight_zero_left, ← hmn, Nat.zero_add, qFibonomial_self]
    | succ m' =>
      cases n with
      | zero =>
        rw [sum_tilingWeight_zero_right, qFibonomial_zero_right]
      | succ n' =>
        have hsplit :
            ∑ T : PathDominoTiling (m' + 1) (n' + 1), tilingWeight q T =
              (∑ T : {T : PathDominoTiling (m' + 1) (n' + 1) //
                  T.path.colHeight (m' + 1) ≤ n'}, tilingWeight q T.1) +
                (∑ T : {T : PathDominoTiling (m' + 1) (n' + 1) //
                  T.path.colHeight (m' + 1) = n' + 1}, tilingWeight q T.1) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun T : PathDominoTiling (m' + 1) (n' + 1) ↦ T.path.colHeight (m' + 1) ≤ n')]
          congr 1
          · refine (Finset.sum_bij (fun T _ ↦ T.1)
              (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun T hT ↦ ⟨⟨T, (Finset.mem_filter.mp hT).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)).symm
          · refine (Finset.sum_bij (fun T _ ↦ T.1)
              (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun T hT ↦ by
                have hnot := (Finset.mem_filter.mp hT).2
                have hle := T.path.colHeight_le (m' + 1)
                exact ⟨⟨T, by omega⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)).symm
        have ihN := ih ((m' + 1) + n') (by omega) (m' + 1) n' rfl
        have ihE := ih (m' + (n' + 1)) (by omega) m' (n' + 1) rfl
        rw [hsplit, sum_tilingWeight_north, sum_tilingWeight_east, ihN, ihE, ← hmn,
          show m' + 1 + (n' + 1) = (m' + 1) + n' + 1 by omega,
          qFibonomial_add_succ_right q (m' + 1) n',
          show m' + 1 + n' = m' + (n' + 1) by omega]

section PolynomialAndEnumeration
open scoped _root_.Polynomial

/-- Universal polynomial realization: summing `X ^ tilingExponent T` in `R[X]` recovers
`polyQFibonomial R (m + n) n` over any semiring `R`. -/
theorem sum_tilingWeight_polyQFibonomial (R : Type*) [Semiring R] (m n : ℕ) :
    ∑ T : PathDominoTiling m n, tilingWeight (Polynomial.X : R[X]) T =
      polyQFibonomial R (m + n) n := by
  simpa [polyQFibonomial_def] using
    sum_tilingWeight_eq_qFibonomial R[X] (Polynomial.X : R[X]) m n

/-- Sagan–Savage cardinality identity at $q = 1$: `Fintype.card (PathDominoTiling m n)` equals
`qFibonomial (1 : ℕ) (m + n) n`. -/
theorem card_pathDominoTiling_eq_qFibonomial_one (m n : ℕ) :
    Fintype.card (PathDominoTiling m n) = qFibonomial (1 : ℕ) (m + n) n := by
  have h := sum_tilingWeight_eq_qFibonomial ℕ 1 m n
  simpa [tilingWeight_def] using h

/-- Sagan–Savage denominator-cleared factorial identity:
`Fintype.card (PathDominoTiling m n) * (fibFactorial m * fibFactorial n)` equals
`fibFactorial (m + n)`. -/
theorem card_pathDominoTiling_mul_fibFactorial (m n : ℕ) :
    Fintype.card (PathDominoTiling m n) * (fibFactorial m * fibFactorial n) =
      fibFactorial (m + n) := by
  rw [card_pathDominoTiling_eq_qFibonomial_one]
  have h := qFibonomial_mul_qFibFactorial (1 : ℕ) (Nat.le_add_left n m)
  simp only [Nat.add_sub_cancel, qFibFactorial_one_left, Nat.cast_id] at h
  rwa [mul_comm (fibFactorial n) (fibFactorial m)] at h

/-- Combinatorial coefficient formula: for every semiring `R`, the $X^k$-coefficient of
`polyQFibonomial R (m + n) n` counts the tilings `T : PathDominoTiling m n` with
`tilingExponent T = k` (cast into `R`). -/
theorem coeff_polyQFibonomial_eq_card_tilingExponent (R : Type*) [Semiring R] (m n k : ℕ) :
    (polyQFibonomial R (m + n) n).coeff k =
      ((Finset.univ.filter fun T : PathDominoTiling m n ↦ tilingExponent T = k).card : R) := by
  have hsum_coeff :
      (∑ T : PathDominoTiling m n, tilingWeight (Polynomial.X : R[X]) T).coeff k =
        ∑ T : PathDominoTiling m n, (tilingWeight (Polynomial.X : R[X]) T).coeff k := by
    induction (Finset.univ : Finset (PathDominoTiling m n)) using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ _ => simp
  rw [← sum_tilingWeight_polyQFibonomial R m n, hsum_coeff]
  have hcoeff : ∀ T : PathDominoTiling m n,
      (tilingWeight (Polynomial.X : R[X]) T).coeff k =
        if tilingExponent T = k then (1 : R) else 0 := by
    intro T
    rw [tilingWeight_def, Polynomial.coeff_X_pow]
    simp only [eq_comm]
  simp_rw [hcoeff, Finset.sum_boole]

/-- Concrete $2 \times 2$ cardinality: `Fintype.card (PathDominoTiling 2 2) = 6`. -/
theorem card_pathDominoTiling_two_two : Fintype.card (PathDominoTiling 2 2) = 6 := by
  have h := card_pathDominoTiling_mul_fibFactorial 2 2
  have hf2 : fibFactorial 2 = 1 := by
    rw [fibFactorial_succ, fibFactorial_one, Nat.fib_two]
  have hf4 : fibFactorial 4 = 6 := by
    rw [fibFactorial_succ, fibFactorial_succ, fibFactorial_succ, fibFactorial_one,
      Nat.fib_two, show Nat.fib 3 = 2 by decide, show Nat.fib 4 = 3 by decide]
  rw [hf2, mul_one, mul_one, hf4] at h
  exact h

/-- Concrete $2 \times 2$ weighted sum in any semiring `A`:
$\sum_{T \in \mathcal{T}_{2, 2}} w(T) = 1 + 2 q + 2 q^2 + q^3$, matching $\binom{4}{2}_X^F$. -/
theorem sum_tilingWeight_two_two (A : Type*) [Semiring A] (q : A) :
    ∑ T : PathDominoTiling 2 2, tilingWeight q T = 1 + 2 * q + 2 * q ^ 2 + q ^ 3 := by
  have hN : polyQFibonomial ℕ 4 2 =
      1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simp [map_polyQFibonomial, polyQFibonomial_four_two]
  have hq : qFibonomial q 4 2 = 1 + 2 * q + 2 * q ^ 2 + q ^ 3 := by
    have ha := congrArg (Polynomial.aeval q) hN
    simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X,
      aeval_polyQFibonomial] using ha
  rw [sum_tilingWeight_eq_qFibonomial, hq]

/-- Positive non-vacuity witness on $2 \times 2$: there exists `T : PathDominoTiling 2 2` with
total Fibonacci exponent `3` (corresponding to the staircase path $N N E E$). -/
theorem exists_pathDominoTiling_two_two_exponent_three :
    ∃ T : PathDominoTiling 2 2, tilingExponent T = 3 := by
  let T₀ : PathDominoTiling 0 2 := (tilingZeroLeftEquivUnit 2).symm ()
  let τ₀ : {σ : Finpartition (Finset.Icc 1 0) // σ.IsBoardTiling ({1, 2} : Set ℕ)} :=
    ⟨⊥, Finpartition.isBoardTiling_zero _ _⟩
  let T₁ : PathDominoTiling 1 2 := ((tilingEastEquiv 0 0).symm (τ₀, T₀)).1
  let T₂ : PathDominoTiling 2 2 := ((tilingEastEquiv 1 0).symm (τ₀, T₁)).1
  refine ⟨T₂, ?_⟩
  have h1 : tilingExponent T₁ = 1 := by
    change tilingExponent ((tilingEastEquiv 0 0).symm (τ₀, T₀)).1 = 1
    rw [tilingExponent_tilingEastEquiv_symm]
    simp [τ₀, T₀]
  change tilingExponent ((tilingEastEquiv 1 0).symm (τ₀, T₁)).1 = 3
  rw [tilingExponent_tilingEastEquiv_symm, h1]
  simp [τ₀, show Nat.fib 3 = 2 by decide]

end PolynomialAndEnumeration

end MainTheoremAndCorollaries

end PaperLib.QFibonomial
