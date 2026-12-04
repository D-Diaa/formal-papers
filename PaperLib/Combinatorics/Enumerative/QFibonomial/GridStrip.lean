module

public import PaperLib.Combinatorics.Enumerative.QFibonomial.PathDomino

/-!
# Row and Column Strip-Lift Partitions on Grid Dominoes

This module defines the canonical lift and projection operations between $\{1, 2\}$-board tilings
of `[1, L]` (`Finpartition (Finset.Icc 1 L)`) and single-row or single-column partitions of grid
cells `Finset.Icc 1 L ×ˢ {j}` and `{i} ×ˢ Finset.Icc 1 L`, together with horizontal/vertical tile
validity, inverse identities, and Fibonacci tile-exponent sums.

## Main declarations

- `PaperLib.QFibonomial.rowStripLiftParts`, `PaperLib.QFibonomial.rowStripProj`,
  `PaperLib.QFibonomial.rowStripLiftPartition`, `PaperLib.QFibonomial.rowStripProjPartition`,
  `PaperLib.QFibonomial.isHorizTile_rowStripLiftPartition`,
  `PaperLib.QFibonomial.sum_tileExponent_rowStripLift`,
  `PaperLib.QFibonomial.isBoardTiling_rowStripProjPartition`,
  `PaperLib.QFibonomial.rowStripLift_proj_parts`, `PaperLib.QFibonomial.rowStripProj_lift_parts`.
- `PaperLib.QFibonomial.colStripLiftParts`, `PaperLib.QFibonomial.colStripProj`,
  `PaperLib.QFibonomial.colStripLiftPartition`, `PaperLib.QFibonomial.colStripProjPartition`,
  `PaperLib.QFibonomial.isVertTile_colStripLiftPartition`,
  `PaperLib.QFibonomial.sum_tileExponent_colStripLift`,
  `PaperLib.QFibonomial.isBoardTiling_colStripProjPartition`,
  `PaperLib.QFibonomial.colStripLift_proj_parts`, `PaperLib.QFibonomial.colStripProj_lift_parts`.

## References

- B. E. Sagan and C. D. Savage, *Combinatorial interpretations of binomial coefficient analogues
  related to Lucas sequences*, Integers 10 (2010), A52.
- N. Bergeron, C. Ceballos, and J. Küstner, *Elliptic and $q$-analogs of the Fibonomial numbers*,
  SIGMA 16 (2020), 076.
-/

public section

namespace PaperLib.QFibonomial

section RowStripLifts

/-- Lift of a partition of `[1, L]` to row `j` of a 2D grid. -/
def rowStripLiftParts (j : ℕ) (σ : Finset (Finset ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  σ.image fun I ↦ I.image fun i ↦ (i, j)

/-- Definitional unfolding of `PaperLib.QFibonomial.rowStripLiftParts`. -/
lemma rowStripLiftParts_def (j : ℕ) (σ : Finset (Finset ℕ)) :
    rowStripLiftParts j σ = σ.image fun I ↦ I.image fun i ↦ (i, j) := by rfl

/-- Projection of a single-row partition to `ℕ`. -/
def rowStripProj (parts : Finset (Finset (ℕ × ℕ))) : Finset (Finset ℕ) :=
  parts.image fun D ↦ D.image Prod.fst

/-- Definitional unfolding of `PaperLib.QFibonomial.rowStripProj`. -/
lemma rowStripProj_def (parts : Finset (Finset (ℕ × ℕ))) :
    rowStripProj parts = parts.image fun D ↦ D.image Prod.fst := by rfl

private lemma tileExponent_image_row {m n : ℕ} (P : NortheastPath m n) {j : ℕ}
    {I : Finset ℕ} (hab : ∃ a b, a + 1 = b ∧ 2 ≤ b ∧ I = {a, b}) :
    tileExponent P (I.image fun i ↦ (i, j)) = Nat.fib (I.sup id) * Nat.fib j := by
  rcases hab with ⟨a, b, hab, hb2, rfl⟩
  have him : (({a, b} : Finset ℕ).image fun i ↦ (i, j)) = horizDominoCells b j := by
    ext p
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, mem_horizDominoCells]
    refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun hp ↦ ?_⟩
    · subst hEq
      rcases hx with rfl | rfl
      · exact Or.inl (by rw [show b - 1 = x by omega])
      · exact Or.inr rfl
    · rcases hp with rfl | rfl
      · exact ⟨a, Or.inl rfl, by rw [show b - 1 = a by omega]⟩
      · exact ⟨b, Or.inr rfl, rfl⟩
  have hsup : ({a, b} : Finset ℕ).sup id = b := by
    rw [Finset.sup_insert, Finset.sup_singleton]
    dsimp
    omega
  rw [him, tileExponent_horizDominoCells P hb2, hsup]

/-- Partition of `Finset.Icc 1 L ×ˢ {j}` induced by lifting `σ : Finpartition (Finset.Icc 1 L)`. -/
def rowStripLiftPartition {L j : ℕ} (σ : Finpartition (Finset.Icc 1 L)) :
    Finpartition (Finset.Icc 1 L ×ˢ {j}) where
  parts := rowStripLiftParts j σ.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    rw [rowStripLiftParts_def] at hA hB
    rcases Finset.mem_image.mp hA with ⟨I, hI, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨J, hJ, rfl⟩
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_image.mp hpA with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hpB with ⟨b, hb, hEq⟩
    have hab : b = a := congrArg Prod.fst hEq
    subst hab
    exact hne (by rw [σ.eq_of_mem_parts hI hJ ha hb])
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext p
    rw [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨D, hD, hpD⟩
      rw [rowStripLiftParts_def] at hD
      rcases Finset.mem_image.mp hD with ⟨I, hI, rfl⟩
      rcases Finset.mem_image.mp hpD with ⟨a, ha, rfl⟩
      exact ⟨Finset.mem_Icc.mp (σ.subset hI ha), rfl⟩
    · rintro ⟨hp1, hp2⟩
      rcases σ.exists_mem (Finset.mem_Icc.mpr hp1) with ⟨I, hI, ha⟩
      refine ⟨I.image fun i ↦ (i, j), ?_, ?_⟩
      · rw [rowStripLiftParts_def]
        exact Finset.mem_image_of_mem _ hI
      · exact Finset.mem_image.mpr ⟨p.1, ha, Prod.ext rfl hp2.symm⟩
  bot_notMem := fun hbot ↦ by
    rw [rowStripLiftParts_def] at hbot
    rcases Finset.mem_image.mp hbot with ⟨I, hI, hEq⟩
    exact ((σ.nonempty_of_mem_parts hI).image _).ne_empty (Finset.bot_eq_empty ▸ hEq)

/-- Parts of `PaperLib.QFibonomial.rowStripLiftPartition`. -/
@[simp, grind =] lemma parts_rowStripLiftPartition {L j : ℕ}
    (σ : Finpartition (Finset.Icc 1 L)) :
    (rowStripLiftPartition (L := L) (j := j) σ).parts = rowStripLiftParts j σ.parts := by rfl

/-- Every block of `rowStripLiftPartition` from a `{1, 2}`-board tiling is a horizontal tile. -/
lemma isHorizTile_rowStripLiftPartition {L j : ℕ} (hj : 1 ≤ j)
    {σ : Finpartition (Finset.Icc 1 L)} (hσ : σ.IsBoardTiling ({1, 2} : Set ℕ)) :
    ∀ D ∈ (rowStripLiftPartition (L := L) (j := j) σ).parts, IsHorizTile D := by
  intro D hD
  rw [parts_rowStripLiftPartition, rowStripLiftParts_def] at hD
  rcases Finset.mem_image.mp hD with ⟨I, hI, rfl⟩
  rcases (Finpartition.isBoardTiling_iff.mp hσ) I hI with ⟨hcont, hcard⟩
  rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, ha, _, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
  rw [Nat.card_Icc] at hcard
  rw [isHorizTile_iff]
  rcases hcard with h1 | h2
  · refine Or.inl ⟨a, j, ha, hj, ?_⟩
    ext p
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ Prod.ext (by omega) rfl,
      fun hp ↦ ⟨a, ⟨le_rfl, by omega⟩, hp.symm⟩⟩
  · refine Or.inr ⟨b, j, by omega, hj, ?_⟩
    ext p
    simp only [Finset.mem_image, Finset.mem_Icc, mem_horizDominoCells]
    refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun hp ↦ ?_⟩
    · subst hEq
      rcases (show x = b - 1 ∨ x = b by omega) with rfl | rfl <;> simp
    · rcases hp with rfl | rfl
      · exact ⟨b - 1, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨b, ⟨by omega, le_rfl⟩, rfl⟩

/-- Exponent sum of tiles in `rowStripLiftPartition` equals `zeckendorfSubsetSum` times `F_j`. -/
lemma sum_tileExponent_rowStripLift {L j : ℕ}
    (σ : Finpartition (Finset.Icc 1 L)) (hσ : σ.IsBoardTiling ({1, 2} : Set ℕ))
    {m n : ℕ} (P : NortheastPath m n) :
    ∑ D ∈ (rowStripLiftPartition (L := L) (j := j) σ).parts, tileExponent P D =
      zeckendorfSubsetSum (stripDominoEndpoints σ) * Nat.fib j := by
  have hsum_map :
      ∑ D ∈ (rowStripLiftPartition (L := L) (j := j) σ).parts, tileExponent P D =
        ∑ I ∈ σ.parts, tileExponent P (I.image fun i ↦ (i, j)) := by
    rw [parts_rowStripLiftPartition, rowStripLiftParts_def]
    refine Finset.sum_image fun I hI J hJ hEq ↦ ?_
    rcases σ.nonempty_of_mem_parts hI with ⟨a, ha⟩
    have hmem : (a, j) ∈ J.image fun i ↦ (i, j) := hEq ▸ Finset.mem_image_of_mem _ ha
    rcases Finset.mem_image.mp hmem with ⟨b, hb, hba⟩
    have hab : b = a := congrArg Prod.fst hba
    subst hab
    exact σ.eq_of_mem_parts hI hJ ha hb
  rw [hsum_map]
  have hfilt : ∑ I ∈ σ.parts, tileExponent P (I.image fun i ↦ (i, j)) =
      ∑ I ∈ σ.parts.filter (fun I ↦ 2 ≤ I.card), tileExponent P (I.image fun i ↦ (i, j)) := by
    symm
    refine Finset.sum_filter_of_ne fun I hI hne ↦ ?_
    rcases (Finpartition.isBoardTiling_iff.mp hσ) I hI with ⟨hcont, hcard⟩
    rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, _, _, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
    rw [Nat.card_Icc] at hcard ⊢
    rcases hcard with h1 | h2
    · exfalso; apply hne
      have him : ((Finset.Icc a b).image fun i ↦ (i, j)) = {(a, j)} := by
        ext p; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
        exact ⟨fun ⟨x, _, hEq⟩ ↦ hEq ▸ Prod.ext (by omega) rfl,
          fun hp ↦ ⟨a, ⟨le_rfl, by omega⟩, hp.symm⟩⟩
      rw [him, tileExponent_singleton]
    · omega
  rw [hfilt, zeckendorfSubsetSum_def, Finset.sum_mul]
  refine Finset.sum_bij'
    (fun I _ ↦ I.sup id) (fun i _ ↦ {i - 1, i})
    (fun I hI ↦ ?_) (fun i hi ↦ ?_) (fun I hI ↦ ?_) (fun i hi ↦ ?_) (fun I hI ↦ ?_)
  · rw [Finset.mem_filter] at hI
    rcases (Finpartition.isBoardTiling_iff.mp hσ) I hI.1 with ⟨hcont, hcard⟩
    rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, _, _, hIeq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
    rw [hIeq, Nat.card_Icc] at hcard
    have h2 := hI.2; rw [hIeq, Nat.card_Icc] at h2
    have hIpair : I = {a, b} := by
      rw [hIeq]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hsup : I.sup id = b := by
      rw [hIpair, Finset.sup_insert, Finset.sup_singleton]
      dsimp
      omega
    have hbL : b ≤ L := (Finset.mem_Icc.mp (σ.subset hI.1 (hIpair ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self b)))).2
    rw [hsup, mem_stripDominoEndpoints]
    refine ⟨by omega, hbL, ?_⟩
    rw [show b - 1 = a by omega, ← hIpair]
    exact hI.1
  · rw [mem_stripDominoEndpoints] at hi
    rw [Finset.mem_filter]
    exact ⟨hi.2.2, by rw [Finset.card_pair (by omega)]⟩
  · rw [Finset.mem_filter] at hI
    rcases (Finpartition.isBoardTiling_iff.mp hσ) I hI.1 with ⟨hcont, hcard⟩
    rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, _, _, hIeq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
    rw [hIeq, Nat.card_Icc] at hcard
    have h2 := hI.2; rw [hIeq, Nat.card_Icc] at h2
    have hIpair : I = {a, b} := by
      rw [hIeq]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hsup : I.sup id = b := by
      rw [hIpair, Finset.sup_insert, Finset.sup_singleton]
      dsimp
      omega
    rw [hsup, hIpair, show b - 1 = a by omega]
  · rw [mem_stripDominoEndpoints] at hi
    rw [Finset.sup_insert, Finset.sup_singleton]; dsimp; omega
  · rw [Finset.mem_filter] at hI
    rcases (Finpartition.isBoardTiling_iff.mp hσ) I hI.1 with ⟨hcont, hcard⟩
    rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, ha, _, hIeq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
    rw [hIeq, Nat.card_Icc] at hcard
    have h2 := hI.2; rw [hIeq, Nat.card_Icc] at h2
    have hba : b = a + 1 := by omega
    have hIpair : I = {a, b} := by
      rw [hIeq]; ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    exact tileExponent_image_row P ⟨a, b, hba.symm, by omega, hIpair⟩

/-- Partition of `[1, L]` projected from a partition of row `j`. -/
def rowStripProjPartition {L j : ℕ} (parts : Finset (Finset (ℕ × ℕ)))
    (hdisj : (parts : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id)
    (hsup : parts.sup id = Finset.Icc 1 L ×ˢ {j})
    (hbot : ∅ ∉ parts) : Finpartition (Finset.Icc 1 L) where
  parts := rowStripProj parts
  supIndep := by
    have hsub : ∀ D ∈ parts, D ⊆ Finset.Icc 1 L ×ˢ {j} := fun D hD p hp ↦ by
      rw [← hsup, Finset.sup_eq_biUnion]; exact Finset.mem_biUnion.mpr ⟨D, hD, hp⟩
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    rw [rowStripProj_def] at hA hB
    rcases Finset.mem_image.mp hA with ⟨D₁, hD₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨D₂, hD₂, rfl⟩
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rcases Finset.mem_image.mp ha₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨p₂, hp₂, hpEq⟩
    have hsnd : p₂.2 = p₁.2 := by
      have hs1 := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D₁ hD₁ hp₁)).2
      have hs2 := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D₂ hD₂ hp₂)).2
      rw [hs2, hs1]
    have hDeq : D₁ = D₂ := by
      by_contra hDne
      exact Finset.disjoint_left.mp (hdisj hD₁ hD₂ hDne) hp₁
        (Prod.ext hpEq.symm hsnd.symm ▸ hp₂)
    exact hne (by rw [hDeq])
  sup_parts := by
    have hsub : ∀ D ∈ parts, D ⊆ Finset.Icc 1 L ×ˢ {j} := fun D hD p hp ↦ by
      rw [← hsup, Finset.sup_eq_biUnion]; exact Finset.mem_biUnion.mpr ⟨D, hD, hp⟩
    rw [Finset.sup_eq_biUnion]
    ext a
    rw [Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨I, hI, haI⟩
      rw [rowStripProj_def] at hI
      rcases Finset.mem_image.mp hI with ⟨D, hD, rfl⟩
      rcases Finset.mem_image.mp haI with ⟨p, hp, rfl⟩
      exact Finset.mem_Icc.mp (Finset.mem_product.mp (hsub D hD hp)).1
    · intro ha
      have hmem : (a, j) ∈ Finset.Icc 1 L ×ˢ {j} :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha, Finset.mem_singleton_self j⟩
      rw [← hsup, Finset.sup_eq_biUnion] at hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨D, hD, hp⟩
      refine ⟨D.image Prod.fst, ?_, Finset.mem_image.mpr ⟨(a, j), hp, rfl⟩⟩
      rw [rowStripProj_def]
      exact Finset.mem_image_of_mem _ hD
  bot_notMem := fun hEmpty ↦ by
    rw [rowStripProj_def] at hEmpty
    rcases Finset.mem_image.mp hEmpty with ⟨D, hD, hEq⟩
    have hne : D ≠ ∅ := fun h ↦ hbot (h ▸ hD)
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨p, hp⟩
    have hmem : p.1 ∈ D.image Prod.fst := Finset.mem_image_of_mem _ hp
    rw [hEq] at hmem
    exact Finset.notMem_empty _ hmem

/-- Parts of `PaperLib.QFibonomial.rowStripProjPartition`. -/
@[simp, grind =] lemma parts_rowStripProjPartition {L j : ℕ}
    (parts : Finset (Finset (ℕ × ℕ)))
    (hdisj : (parts : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id)
    (hsup : parts.sup id = Finset.Icc 1 L ×ˢ {j}) (hbot : ∅ ∉ parts) :
    (rowStripProjPartition parts hdisj hsup hbot).parts = rowStripProj parts := by rfl

/-- `rowStripProjPartition` of horizontal tiles is a `{1, 2}`-board tiling of `[1, L]`. -/
lemma isBoardTiling_rowStripProjPartition {L j : ℕ}
    {parts : Finset (Finset (ℕ × ℕ))} (hvalid : ∀ D ∈ parts, IsHorizTile D)
    (hdisj : (parts : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id)
    (hsup : parts.sup id = Finset.Icc 1 L ×ˢ {j}) (hbot : ∅ ∉ parts) :
    (rowStripProjPartition parts hdisj hsup hbot).IsBoardTiling ({1, 2} : Set ℕ) := by
  rw [Finpartition.isBoardTiling_iff]
  intro I hI
  rw [parts_rowStripProjPartition, rowStripProj_def] at hI
  rcases Finset.mem_image.mp hI with ⟨D, hD, rfl⟩
  rcases isHorizTile_iff.mp (hvalid D hD) with ⟨a, j', ha, _, rfl⟩ | ⟨a, j', ha, _, rfl⟩
  · simp only [Finset.image_singleton]
    exact ⟨Finpartition.isContiguousInterval_singleton ha, by simp⟩
  · have him : (horizDominoCells a j').image Prod.fst = Finset.Icc (a - 1) a := by
      ext x
      simp only [Finset.mem_image, mem_horizDominoCells, Finset.mem_Icc]
      refine ⟨fun ⟨p, hp, hpx⟩ ↦ ?_, fun hx ↦ ?_⟩
      · subst hpx; rcases hp with rfl | rfl <;> omega
      · by_cases hxa : x = a
        · exact ⟨(a, j'), Or.inr rfl, hxa.symm⟩
        · exact ⟨(a - 1, j'), Or.inl rfl, by omega⟩
    rw [him]
    refine ⟨Finpartition.isContiguousInterval_Icc (by omega) (by omega), ?_⟩
    rw [Nat.card_Icc]; simp [show a + 1 - (a - 1) = 2 by omega]

/-- Lifting `rowStripProjPartition` recovers the original row partition blocks. -/
lemma rowStripLift_proj_parts {L j : ℕ}
    {parts : Finset (Finset (ℕ × ℕ))}
    (hdisj : (parts : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id)
    (hsup : parts.sup id = Finset.Icc 1 L ×ˢ {j}) (hbot : ∅ ∉ parts) :
    rowStripLiftParts j (rowStripProjPartition parts hdisj hsup hbot).parts = parts := by
  have hsub : ∀ D ∈ parts, D ⊆ Finset.Icc 1 L ×ˢ {j} := fun D hD p hp ↦ by
    rw [← hsup, Finset.sup_eq_biUnion]; exact Finset.mem_biUnion.mpr ⟨D, hD, hp⟩
  rw [parts_rowStripProjPartition, rowStripLiftParts_def, rowStripProj_def]
  ext D
  simp only [Finset.mem_image]
  refine ⟨fun ⟨I, ⟨D', hD', hDI⟩, hEq⟩ ↦ ?_, fun hD ↦ ⟨D.image Prod.fst, ⟨D, hD, rfl⟩, ?_⟩⟩
  · rw [← hDI] at hEq
    have hD'eq : (D'.image Prod.fst).image (fun i ↦ (i, j)) = D' := by
      ext p; simp only [Finset.mem_image]
      refine ⟨fun ⟨i, ⟨q, hq, hqi⟩, hi⟩ ↦ ?_, fun hp ↦ ⟨p.1, ⟨p, hp, rfl⟩, ?_⟩⟩
      · have hqj := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D' hD' hq)).2
        rwa [← hi, ← hqi, ← hqj]
      · have hpj := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D' hD' hp)).2
        exact Prod.ext rfl hpj.symm
    rwa [← hEq, hD'eq]
  · ext p; simp only [Finset.mem_image]
    refine ⟨fun ⟨i, ⟨q, hq, hqi⟩, hi⟩ ↦ ?_, fun hp ↦ ⟨p.1, ⟨p, hp, rfl⟩, ?_⟩⟩
    · have hqj := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D hD hq)).2
      rwa [← hi, ← hqi, ← hqj]
    · have hpj := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D hD hp)).2
      exact Prod.ext rfl hpj.symm

/-- Projecting `rowStripLiftPartition` recovers the original strip partition blocks. -/
lemma rowStripProj_lift_parts {L j : ℕ} (σ : Finpartition (Finset.Icc 1 L)) :
    rowStripProj (rowStripLiftPartition (L := L) (j := j) σ).parts = σ.parts := by
  ext I
  rw [parts_rowStripLiftPartition, rowStripProj_def, rowStripLiftParts_def]
  simp only [Finset.mem_image]
  refine ⟨fun ⟨D, ⟨J, hJ, hJD⟩, hDI⟩ ↦ ?_, fun hI ↦ ⟨I.image fun i ↦ (i, j), ⟨I, hI, rfl⟩, ?_⟩⟩
  · rw [← hJD] at hDI
    have hJeq : (J.image fun i ↦ (i, j)).image Prod.fst = J := by
      ext x; simp only [Finset.mem_image]
      refine ⟨fun ⟨p, ⟨y, hy, hyp⟩, hpx⟩ ↦ by subst hyp; simpa [← hpx] using hy,
        fun hx ↦ ⟨(x, j), ⟨x, hx, rfl⟩, rfl⟩⟩
    rwa [← hDI, hJeq]
  · ext x; simp only [Finset.mem_image]
    refine ⟨fun ⟨p, ⟨y, hy, hyp⟩, hpx⟩ ↦ by subst hyp; simpa [← hpx] using hy,
      fun hx ↦ ⟨(x, j), ⟨x, hx, rfl⟩, rfl⟩⟩

end RowStripLifts

section ColStripLifts

/-- Lift of a partition of `[1, L]` to column `i` of a 2D grid. -/
def colStripLiftParts (i : ℕ) (σ : Finset (Finset ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  σ.image fun J ↦ J.image fun j ↦ (i, j)

/-- Definitional unfolding of `PaperLib.QFibonomial.colStripLiftParts`. -/
lemma colStripLiftParts_def (i : ℕ) (σ : Finset (Finset ℕ)) :
    colStripLiftParts i σ = σ.image fun J ↦ J.image fun j ↦ (i, j) := by rfl

/-- Projection of a single-column partition to `ℕ`. -/
def colStripProj (parts : Finset (Finset (ℕ × ℕ))) : Finset (Finset ℕ) :=
  parts.image fun D ↦ D.image Prod.snd

/-- Definitional unfolding of `PaperLib.QFibonomial.colStripProj`. -/
lemma colStripProj_def (parts : Finset (Finset (ℕ × ℕ))) :
    colStripProj parts = parts.image fun D ↦ D.image Prod.snd := by rfl

private lemma tileExponent_image_col {m n : ℕ} (P : NortheastPath m n) {i L : ℕ}
    (hL : L < P.colHeight i) {J : Finset ℕ} (hJL : ∀ j ∈ J, j ≤ L)
    (hab : ∃ a b, a + 1 = b ∧ 2 ≤ b ∧ J = {a, b}) :
    tileExponent P (J.image fun j ↦ (i, j)) = Nat.fib i * Nat.fib (J.sup id) := by
  rcases hab with ⟨a, b, hab, hb2, rfl⟩
  have hbL : b ≤ L := hJL b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hb_ne : b ≠ P.colHeight i := by omega
  have him : (({a, b} : Finset ℕ).image fun j ↦ (i, j)) = vertDominoCells i b := by
    ext p
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, mem_vertDominoCells]
    refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun hp ↦ ?_⟩
    · subst hEq
      rcases hx with rfl | rfl
      · exact Or.inl (by rw [show b - 1 = x by omega])
      · exact Or.inr rfl
    · rcases hp with rfl | rfl
      · exact ⟨a, Or.inl rfl, by rw [show b - 1 = a by omega]⟩
      · exact ⟨b, Or.inr rfl, rfl⟩
  have hsup : ({a, b} : Finset ℕ).sup id = b := by
    rw [Finset.sup_insert, Finset.sup_singleton]
    dsimp
    omega
  rw [him, tileExponent_vertDominoCells P hb2, ite_eq_right hb_ne, hsup]

/-- Partition of `{i} ×ˢ Finset.Icc 1 L` induced by lifting
`σ : Finpartition (Finset.Icc 1 L)`. -/
def colStripLiftPartition {i L : ℕ} (σ : Finpartition (Finset.Icc 1 L)) :
    Finpartition ({i} ×ˢ Finset.Icc 1 L) where
  parts := colStripLiftParts i σ.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    rw [colStripLiftParts_def] at hA hB
    rcases Finset.mem_image.mp hA with ⟨I, hI, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨J, hJ, rfl⟩
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_image.mp hpA with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hpB with ⟨b, hb, hEq⟩
    have hab : b = a := congrArg Prod.snd hEq
    subst hab
    exact hne (by rw [σ.eq_of_mem_parts hI hJ ha hb])
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext p
    rw [Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨D, hD, hpD⟩
      rw [colStripLiftParts_def] at hD
      rcases Finset.mem_image.mp hD with ⟨I, hI, rfl⟩
      rcases Finset.mem_image.mp hpD with ⟨a, ha, rfl⟩
      exact ⟨rfl, Finset.mem_Icc.mp (σ.subset hI ha)⟩
    · rintro ⟨hp1, hp2⟩
      rcases σ.exists_mem (Finset.mem_Icc.mpr hp2) with ⟨I, hI, ha⟩
      refine ⟨I.image fun j ↦ (i, j), ?_, ?_⟩
      · rw [colStripLiftParts_def]
        exact Finset.mem_image_of_mem _ hI
      · exact Finset.mem_image.mpr ⟨p.2, ha, Prod.ext hp1.symm rfl⟩
  bot_notMem := fun hbot ↦ by
    rw [colStripLiftParts_def] at hbot
    rcases Finset.mem_image.mp hbot with ⟨I, hI, hEq⟩
    exact ((σ.nonempty_of_mem_parts hI).image _).ne_empty (Finset.bot_eq_empty ▸ hEq)

/-- Parts of `PaperLib.QFibonomial.colStripLiftPartition`. -/
@[simp, grind =] lemma parts_colStripLiftPartition {i L : ℕ}
    (σ : Finpartition (Finset.Icc 1 L)) :
    (colStripLiftPartition (i := i) (L := L) σ).parts = colStripLiftParts i σ.parts := by rfl

/-- Every block of `colStripLiftPartition` from a `{1, 2}`-board tiling is a vertical tile. -/
lemma isVertTile_colStripLiftPartition {i L : ℕ} (hi : 1 ≤ i)
    {σ : Finpartition (Finset.Icc 1 L)} (hσ : σ.IsBoardTiling ({1, 2} : Set ℕ)) :
    ∀ D ∈ (colStripLiftPartition (i := i) (L := L) σ).parts, IsVertTile D := by
  intro D hD
  rw [parts_colStripLiftPartition, colStripLiftParts_def] at hD
  rcases Finset.mem_image.mp hD with ⟨J, hJ, rfl⟩
  rcases (Finpartition.isBoardTiling_iff.mp hσ) J hJ with ⟨hcont, hcard⟩
  rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, ha, _, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
  rw [Nat.card_Icc] at hcard
  rw [isVertTile_iff]
  rcases hcard with h1 | h2
  · refine Or.inl ⟨i, a, hi, ha, ?_⟩
    ext p; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨x, _, hEq⟩ ↦ hEq ▸ Prod.ext rfl (by omega),
      fun hp ↦ ⟨a, ⟨le_rfl, by omega⟩, hp.symm⟩⟩
  · refine Or.inr ⟨i, b, hi, by omega, ?_⟩
    ext p; simp only [Finset.mem_image, Finset.mem_Icc, mem_vertDominoCells]
    refine ⟨fun ⟨x, _, hEq⟩ ↦ ?_, fun hp ↦ ?_⟩
    · subst hEq; rcases (show x = b - 1 ∨ x = b by omega) with rfl | rfl <;> simp
    · rcases hp with rfl | rfl
      · exact ⟨b - 1, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨b, ⟨by omega, le_rfl⟩, rfl⟩

/-- Exponent sum of tiles in `colStripLiftPartition` equals `F_i` times `zeckendorfSubsetSum`
when `L < P.colHeight i`. -/
lemma sum_tileExponent_colStripLift {i L : ℕ}
    (σ : Finpartition (Finset.Icc 1 L)) (hσ : σ.IsBoardTiling ({1, 2} : Set ℕ))
    {m n : ℕ} (P : NortheastPath m n) (hLP : L < P.colHeight i) :
    ∑ D ∈ (colStripLiftPartition (i := i) (L := L) σ).parts, tileExponent P D =
      Nat.fib i * zeckendorfSubsetSum (stripDominoEndpoints σ) := by
  have hsum_map :
      ∑ D ∈ (colStripLiftPartition (i := i) (L := L) σ).parts, tileExponent P D =
        ∑ J ∈ σ.parts, tileExponent P (J.image fun j ↦ (i, j)) := by
    rw [parts_colStripLiftPartition, colStripLiftParts_def]
    refine Finset.sum_image fun I hI J hJ hEq ↦ ?_
    rcases σ.nonempty_of_mem_parts hI with ⟨a, ha⟩
    have hmem : (i, a) ∈ J.image fun j ↦ (i, j) := hEq ▸ Finset.mem_image_of_mem _ ha
    rcases Finset.mem_image.mp hmem with ⟨b, hb, hba⟩
    have hab : b = a := congrArg Prod.snd hba
    subst hab
    exact σ.eq_of_mem_parts hI hJ ha hb
  rw [hsum_map]
  have hfilt : ∑ J ∈ σ.parts, tileExponent P (J.image fun j ↦ (i, j)) =
      ∑ J ∈ σ.parts.filter (fun J ↦ 2 ≤ J.card), tileExponent P (J.image fun j ↦ (i, j)) := by
    symm
    refine Finset.sum_filter_of_ne fun J hJ hne ↦ ?_
    rcases (Finpartition.isBoardTiling_iff.mp hσ) J hJ with ⟨hcont, hcard⟩
    rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, _, _, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
    rw [Nat.card_Icc] at hcard ⊢
    rcases hcard with h1 | h2
    · exfalso; apply hne
      have him : ((Finset.Icc a b).image fun j ↦ (i, j)) = {(i, a)} := by
        ext p; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
        exact ⟨fun ⟨x, _, hEq⟩ ↦ hEq ▸ Prod.ext rfl (by omega),
          fun hp ↦ ⟨a, ⟨le_rfl, by omega⟩, hp.symm⟩⟩
      rw [him, tileExponent_singleton]
    · omega
  rw [hfilt, zeckendorfSubsetSum_def, Finset.mul_sum]
  refine Finset.sum_bij'
    (fun J _ ↦ J.sup id) (fun k _ ↦ {k - 1, k})
    (fun J hJ ↦ ?_) (fun k hk ↦ ?_) (fun J hJ ↦ ?_) (fun k hk ↦ ?_) (fun J hJ ↦ ?_)
  · rw [Finset.mem_filter] at hJ
    rcases (Finpartition.isBoardTiling_iff.mp hσ) J hJ.1 with ⟨hcont, hcard⟩
    rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, _, _, hJeq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
    rw [hJeq, Nat.card_Icc] at hcard
    have h2 := hJ.2; rw [hJeq, Nat.card_Icc] at h2
    have hJpair : J = {a, b} := by
      rw [hJeq]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hsup : J.sup id = b := by
      rw [hJpair, Finset.sup_insert, Finset.sup_singleton]
      dsimp
      omega
    have hbL : b ≤ L := (Finset.mem_Icc.mp (σ.subset hJ.1 (hJpair ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self b)))).2
    rw [hsup, mem_stripDominoEndpoints]
    refine ⟨by omega, hbL, ?_⟩
    rw [show b - 1 = a by omega, ← hJpair]
    exact hJ.1
  · rw [mem_stripDominoEndpoints] at hk
    rw [Finset.mem_filter]
    exact ⟨hk.2.2, by rw [Finset.card_pair (by omega)]⟩
  · rw [Finset.mem_filter] at hJ
    rcases (Finpartition.isBoardTiling_iff.mp hσ) J hJ.1 with ⟨hcont, hcard⟩
    rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, _, _, hJeq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
    rw [hJeq, Nat.card_Icc] at hcard
    have h2 := hJ.2; rw [hJeq, Nat.card_Icc] at h2
    have hJpair : J = {a, b} := by
      rw [hJeq]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hsup : J.sup id = b := by
      rw [hJpair, Finset.sup_insert, Finset.sup_singleton]
      dsimp
      omega
    rw [hsup, hJpair, show b - 1 = a by omega]
  · rw [mem_stripDominoEndpoints] at hk
    rw [Finset.sup_insert, Finset.sup_singleton]; dsimp; omega
  · rw [Finset.mem_filter] at hJ
    rcases (Finpartition.isBoardTiling_iff.mp hσ) J hJ.1 with ⟨hcont, hcard⟩
    rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, ha, _, hJeq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
    rw [hJeq, Nat.card_Icc] at hcard
    have h2 := hJ.2; rw [hJeq, Nat.card_Icc] at h2
    have hba : b = a + 1 := by omega
    have hJpair : J = {a, b} := by
      rw [hJeq]; ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have hJL : ∀ x ∈ J, x ≤ L := fun x hx ↦ (Finset.mem_Icc.mp (σ.subset hJ.1 hx)).2
    exact tileExponent_image_col P hLP hJL ⟨a, b, hba.symm, by omega, hJpair⟩

/-- Partition of `[1, L]` projected from a partition of column `i`. -/
def colStripProjPartition {i L : ℕ} (parts : Finset (Finset (ℕ × ℕ)))
    (hdisj : (parts : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id)
    (hsup : parts.sup id = {i} ×ˢ Finset.Icc 1 L)
    (hbot : ∅ ∉ parts) : Finpartition (Finset.Icc 1 L) where
  parts := colStripProj parts
  supIndep := by
    have hsub : ∀ D ∈ parts, D ⊆ {i} ×ˢ Finset.Icc 1 L := fun D hD p hp ↦ by
      rw [← hsup, Finset.sup_eq_biUnion]; exact Finset.mem_biUnion.mpr ⟨D, hD, hp⟩
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    rw [colStripProj_def] at hA hB
    rcases Finset.mem_image.mp hA with ⟨D₁, hD₁, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨D₂, hD₂, rfl⟩
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rcases Finset.mem_image.mp hb₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨p₂, hp₂, hpEq⟩
    have hfst : p₂.1 = p₁.1 := by
      have hf1 := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D₁ hD₁ hp₁)).1
      have hf2 := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D₂ hD₂ hp₂)).1
      rw [hf2, hf1]
    have hDeq : D₁ = D₂ := by
      by_contra hDne
      exact Finset.disjoint_left.mp (hdisj hD₁ hD₂ hDne) hp₁
        (Prod.ext hfst.symm hpEq.symm ▸ hp₂)
    exact hne (by rw [hDeq])
  sup_parts := by
    have hsub : ∀ D ∈ parts, D ⊆ {i} ×ˢ Finset.Icc 1 L := fun D hD p hp ↦ by
      rw [← hsup, Finset.sup_eq_biUnion]; exact Finset.mem_biUnion.mpr ⟨D, hD, hp⟩
    rw [Finset.sup_eq_biUnion]
    ext b
    rw [Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨J, hJ, hbJ⟩
      rw [colStripProj_def] at hJ
      rcases Finset.mem_image.mp hJ with ⟨D, hD, rfl⟩
      rcases Finset.mem_image.mp hbJ with ⟨p, hp, rfl⟩
      exact Finset.mem_Icc.mp (Finset.mem_product.mp (hsub D hD hp)).2
    · intro hb
      have hmem : (i, b) ∈ {i} ×ˢ Finset.Icc 1 L :=
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, Finset.mem_Icc.mpr hb⟩
      rw [← hsup, Finset.sup_eq_biUnion] at hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨D, hD, hp⟩
      refine ⟨D.image Prod.snd, ?_, Finset.mem_image.mpr ⟨(i, b), hp, rfl⟩⟩
      rw [colStripProj_def]
      exact Finset.mem_image_of_mem _ hD
  bot_notMem := fun hEmpty ↦ by
    rw [colStripProj_def] at hEmpty
    rcases Finset.mem_image.mp hEmpty with ⟨D, hD, hEq⟩
    have hne : D ≠ ∅ := fun h ↦ hbot (h ▸ hD)
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨p, hp⟩
    have hmem : p.2 ∈ D.image Prod.snd := Finset.mem_image_of_mem _ hp
    rw [hEq] at hmem
    exact Finset.notMem_empty _ hmem

/-- Parts of `PaperLib.QFibonomial.colStripProjPartition`. -/
@[simp, grind =] lemma parts_colStripProjPartition {i L : ℕ}
    (parts : Finset (Finset (ℕ × ℕ)))
    (hdisj : (parts : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id)
    (hsup : parts.sup id = {i} ×ˢ Finset.Icc 1 L) (hbot : ∅ ∉ parts) :
    (colStripProjPartition parts hdisj hsup hbot).parts = colStripProj parts := by rfl

/-- `colStripProjPartition` of vertical tiles is a `{1, 2}`-board tiling of `[1, L]`. -/
lemma isBoardTiling_colStripProjPartition {i L : ℕ}
    {parts : Finset (Finset (ℕ × ℕ))} (hvalid : ∀ D ∈ parts, IsVertTile D)
    (hdisj : (parts : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id)
    (hsup : parts.sup id = {i} ×ˢ Finset.Icc 1 L) (hbot : ∅ ∉ parts) :
    (colStripProjPartition parts hdisj hsup hbot).IsBoardTiling ({1, 2} : Set ℕ) := by
  rw [Finpartition.isBoardTiling_iff]
  intro J hJ
  rw [parts_colStripProjPartition, colStripProj_def] at hJ
  rcases Finset.mem_image.mp hJ with ⟨D, hD, rfl⟩
  rcases isVertTile_iff.mp (hvalid D hD) with ⟨i', a, _, ha, rfl⟩ | ⟨i', a, _, ha, rfl⟩
  · simp only [Finset.image_singleton]
    exact ⟨Finpartition.isContiguousInterval_singleton ha, by simp⟩
  · have him : (vertDominoCells i' a).image Prod.snd = Finset.Icc (a - 1) a := by
      ext x
      simp only [Finset.mem_image, mem_vertDominoCells, Finset.mem_Icc]
      refine ⟨fun ⟨p, hp, hpx⟩ ↦ ?_, fun hx ↦ ?_⟩
      · subst hpx; rcases hp with rfl | rfl <;> omega
      · by_cases hxa : x = a
        · exact ⟨(i', a), Or.inr rfl, hxa.symm⟩
        · exact ⟨(i', a - 1), Or.inl rfl, by omega⟩
    rw [him]
    refine ⟨Finpartition.isContiguousInterval_Icc (by omega) (by omega), ?_⟩
    rw [Nat.card_Icc]; simp [show a + 1 - (a - 1) = 2 by omega]

/-- Lifting `colStripProjPartition` recovers the original column partition blocks. -/
lemma colStripLift_proj_parts {i L : ℕ}
    {parts : Finset (Finset (ℕ × ℕ))}
    (hdisj : (parts : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id)
    (hsup : parts.sup id = {i} ×ˢ Finset.Icc 1 L) (hbot : ∅ ∉ parts) :
    colStripLiftParts i (colStripProjPartition parts hdisj hsup hbot).parts = parts := by
  have hsub : ∀ D ∈ parts, D ⊆ {i} ×ˢ Finset.Icc 1 L := fun D hD p hp ↦ by
    rw [← hsup, Finset.sup_eq_biUnion]; exact Finset.mem_biUnion.mpr ⟨D, hD, hp⟩
  rw [parts_colStripProjPartition, colStripLiftParts_def, colStripProj_def]
  ext D
  simp only [Finset.mem_image]
  refine ⟨fun ⟨J, ⟨D', hD', hDJ⟩, hEq⟩ ↦ ?_, fun hD ↦ ⟨D.image Prod.snd, ⟨D, hD, rfl⟩, ?_⟩⟩
  · rw [← hDJ] at hEq
    have hD'eq : (D'.image Prod.snd).image (fun j ↦ (i, j)) = D' := by
      ext p; simp only [Finset.mem_image]
      refine ⟨fun ⟨j, ⟨q, hq, hqj⟩, hj⟩ ↦ ?_, fun hp ↦ ⟨p.2, ⟨p, hp, rfl⟩, ?_⟩⟩
      · have hqi := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D' hD' hq)).1
        rwa [← hj, ← hqj, ← hqi]
      · have hpi := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D' hD' hp)).1
        exact Prod.ext hpi.symm rfl
    rwa [← hEq, hD'eq]
  · ext p; simp only [Finset.mem_image]
    refine ⟨fun ⟨j, ⟨q, hq, hqj⟩, hj⟩ ↦ ?_, fun hp ↦ ⟨p.2, ⟨p, hp, rfl⟩, ?_⟩⟩
    · have hqi := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D hD hq)).1
      rwa [← hj, ← hqj, ← hqi]
    · have hpi := Finset.mem_singleton.mp (Finset.mem_product.mp (hsub D hD hp)).1
      exact Prod.ext hpi.symm rfl

/-- Projecting `colStripLiftPartition` recovers the original strip partition blocks. -/
lemma colStripProj_lift_parts {i L : ℕ} (σ : Finpartition (Finset.Icc 1 L)) :
    colStripProj (colStripLiftPartition (i := i) (L := L) σ).parts = σ.parts := by
  ext J
  rw [parts_colStripLiftPartition, colStripProj_def, colStripLiftParts_def]
  simp only [Finset.mem_image]
  refine ⟨fun ⟨D, ⟨K, hK, hKD⟩, hDJ⟩ ↦ ?_, fun hJ ↦ ⟨J.image fun j ↦ (i, j), ⟨J, hJ, rfl⟩, ?_⟩⟩
  · rw [← hKD] at hDJ
    have hKeq : (K.image fun j ↦ (i, j)).image Prod.snd = K := by
      ext x; simp only [Finset.mem_image]
      refine ⟨fun ⟨p, ⟨y, hy, hyp⟩, hpx⟩ ↦ by subst hyp; simpa [← hpx] using hy,
        fun hx ↦ ⟨(i, x), ⟨x, hx, rfl⟩, rfl⟩⟩
    rwa [← hDJ, hKeq]
  · ext x; simp only [Finset.mem_image]
    refine ⟨fun ⟨p, ⟨y, hy, hyp⟩, hpx⟩ ↦ by subst hyp; simpa [← hpx] using hy,
      fun hx ↦ ⟨(i, x), ⟨x, hx, rfl⟩, rfl⟩⟩

end ColStripLifts

end PaperLib.QFibonomial
