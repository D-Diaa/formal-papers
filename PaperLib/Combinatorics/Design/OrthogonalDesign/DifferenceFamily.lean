/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Design.OrthogonalDesign.Defs
public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Abelian Difference Families, Skew Subsets, Signed Incidence Matrices, and Legendre Pairs

This module develops abelian difference families, skew subsets, signed incidence matrices,
Legendre pairs and their cyclic equivalence invariants, and a Kronecker-substitution engine on
`ZMod n` (`PaperLib.Finset.IsAddDifferenceFamily`, `PaperLib.Finset.IsSkewDiffSubset`,
`PaperLib.Finset.signedIncMatrix`, `PaperLib.Matrix.linearComb_add_transpose_mul`,
`PaperLib.Finset.IsLegendrePair`, `PaperLib.Finset.AreEquivalentCyclicLegP`,
`PaperLib.Finset.kroneckerDigits`, and concrete `ZMod 7` witnesses via
`Finset.paleySevenDiffSet`).

## Main declarations

- `PaperLib.Finset.IsAddDifferenceFamily`, `PaperLib.Finset.IsAddDifferenceFamily.counting_eq`,
  `PaperLib.AddEquiv.isAddDifferenceFamily_map_iff`, `PaperLib.Finset.IsSkewDiffSubset`,
  `PaperLib.Finset.IsSkewDiffSubset.two_mul_card_le`,
  `PaperLib.Finset.IsSkewDiffSubset.mem_or_neg_mem_of_card`,
  `PaperLib.AddEquiv.isSkewDiffSubset_map_iff`.
- `PaperLib.Finset.signedIndicatorVec`, `PaperLib.Finset.signedIncMatrix`,
  `PaperLib.Matrix.isGroupInvariant_signedIncMatrix`,
  `PaperLib.Fin.signedIncMatrix_eq_rowCirculant`,
  `PaperLib.Finset.signedIncMatrix_mul_transpose_apply`,
  `PaperLib.Finset.IsAddDifferenceFamily.sum_signedIncMatrix_mul_transpose`,
  `PaperLib.Finset.IsNegClosed.isSymm_signedIncMatrix`,
  `PaperLib.Finset.IsSkewDiffSubset.isSkewType_signedIncMatrix`,
  `PaperLib.Finset.IsSkewDiffSubset.signedIncMatrix_add_transpose`,
  `PaperLib.Matrix.linearComb_add_transpose_mul`.
- `PaperLib.Finset.IsLegendrePair`, `PaperLib.Finset.isLegendrePair_iff_isAddDifferenceFamily`,
  `PaperLib.Finset.ExistsCyclicLegendrePair`, `PaperLib.Finset.AreEquivalentCyclicLegP`,
  `PaperLib.Finset.areEquivalentCyclicLegP_equivalence`,
  `PaperLib.Finset.AreEquivalentCyclicLegP.isLegendrePair_iff`,
  `PaperLib.Finset.AreEquivalentCyclicLegP.map_addDiffCount_eq`,
  `PaperLib.Finset.AreEquivalentCyclicLegP.sym2_addDiffCount_self_eq_of_three_nsmul_eq_zero`,
  `PaperLib.Finset.AreEquivalentCyclicLegP.coset_map_addDiffCount_eq`,
  `PaperLib.Finset.AreEquivalentCyclicLegP.sym2_residueCounts_eq`.
- `PaperLib.Finset.kroneckerPolyPos`, `PaperLib.Finset.kroneckerPolyRev`,
  `PaperLib.Finset.kroneckerDigits`, `PaperLib.Finset.addDiffCount_zmod_eq_kronecker`.
-/

public section

open scoped BigOperators Matrix

namespace PaperLib

open _root_.Finset

/-! ### 1. Abelian difference families and skew subsets -/

section

namespace Finset

section

variable {G ι : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [Fintype ι]

/-- A family `X : ι → Finset G` in a finite additive group `G` is a `(v; k; l)`-difference family
if `Fintype.card G = v`, `#(X i) = k i`, and every nonzero `d : G` occurs `l` times as `x - y`
across all `(x, y) ∈ X i ×ˢ X i`. -/
@[expose]
def IsAddDifferenceFamily (v : ℕ) (k : ι → ℕ) (l : ℕ) (X : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ (∀ i, #(X i) = k i) ∧
    ∀ d : G, d ≠ 0 → ∑ i, addDiffCount (X i) (X i) d = l

lemma isAddDifferenceFamily_def (v : ℕ) (k : ι → ℕ) (l : ℕ) (X : ι → Finset G) :
    IsAddDifferenceFamily v k l X = (Fintype.card G = v ∧ (∀ i, #(X i) = k i) ∧
      ∀ d : G, d ≠ 0 → ∑ i, addDiffCount (X i) (X i) d = l) := rfl

@[grind =]
lemma isAddDifferenceFamily_iff {v : ℕ} {k : ι → ℕ} {l : ℕ} {X : ι → Finset G} :
    IsAddDifferenceFamily v k l X ↔ Fintype.card G = v ∧ (∀ i, #(X i) = k i) ∧
      ∀ d : G, d ≠ 0 → ∑ i, addDiffCount (X i) (X i) d = l := Iff.rfl

lemma IsAddDifferenceFamily.card_group {v : ℕ} {k : ι → ℕ} {l : ℕ} {X : ι → Finset G}
    (hX : IsAddDifferenceFamily v k l X) : Fintype.card G = v := hX.1

lemma IsAddDifferenceFamily.card {v : ℕ} {k : ι → ℕ} {l : ℕ} {X : ι → Finset G}
    (hX : IsAddDifferenceFamily v k l X) (i : ι) : #(X i) = k i := hX.2.1 i

lemma IsAddDifferenceFamily.sum_addDiffCount_eq {v : ℕ} {k : ι → ℕ} {l : ℕ} {X : ι → Finset G}
    (hX : IsAddDifferenceFamily v k l X) {d : G} (hd : d ≠ 0) :
    ∑ i, addDiffCount (X i) (X i) d = l := hX.2.2 d hd

/-- Independent right translations preserve `PaperLib.Finset.IsAddDifferenceFamily`. -/
theorem IsAddDifferenceFamily.image_add_right {v : ℕ} {k : ι → ℕ} {l : ℕ} {X : ι → Finset G}
    (hX : IsAddDifferenceFamily v k l X) (g : ι → G) :
    IsAddDifferenceFamily v k l (fun i ↦ (X i).image (· + g i)) := by
  refine ⟨hX.card_group, fun i ↦ ?_, fun d hd ↦ ?_⟩
  · rw [card_image_of_injective (X i) (add_left_injective (g i)), hX.card i]
  · simp only [addDiffCount_image_add_right]; exact hX.sum_addDiffCount_eq hd

/-- Every `(v; k; l)`-difference family satisfies `∑ i, k i * (k i - 1) = l * (v - 1)`. -/
theorem IsAddDifferenceFamily.counting_eq {v : ℕ} {k : ι → ℕ} {l : ℕ} {X : ι → Finset G}
    (hX : IsAddDifferenceFamily v k l X) : ∑ i, k i * (k i - 1) = l * (v - 1) := by
  calc ∑ i : ι, k i * (k i - 1)
      = ∑ i : ι, ∑ d ∈ (univ : Finset G).erase 0, addDiffCount (X i) (X i) d :=
        sum_congr rfl fun i _ ↦ by rw [← hX.card i, sum_addDiffCount_erase_zero (X i)]
    _ = ∑ d ∈ (univ : Finset G).erase 0, ∑ i : ι, addDiffCount (X i) (X i) d := sum_comm
    _ = ∑ _d ∈ (univ : Finset G).erase 0, l :=
        sum_congr rfl fun d hd ↦ hX.sum_addDiffCount_eq (mem_erase.mp hd).1
    _ = l * (v - 1) := by
        rw [sum_const, card_erase_of_mem (mem_univ (0 : G)), card_univ, hX.card_group,
          smul_eq_mul, Nat.mul_comm]

end

end Finset

/-- Transporting across an additive isomorphism `e : G ≃+ H` preserves and reflects
`PaperLib.Finset.IsAddDifferenceFamily`. -/
theorem AddEquiv.isAddDifferenceFamily_map_iff {G H ι : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [AddGroup H] [Fintype H] [DecidableEq H] [Fintype ι] (e : G ≃+ H)
    {v : ℕ} {k : ι → ℕ} {l : ℕ} {X : ι → Finset G} :
    Finset.IsAddDifferenceFamily v k l (fun i ↦ (X i).map e.toEmbedding) ↔
      Finset.IsAddDifferenceFamily v k l X := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  simp only [Finset.isAddDifferenceFamily_iff, hcard, card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h d hd ↦ ?_, fun h d' hd' ↦ ?_⟩
  · simpa only [addDiffCount_map_addEquiv] using h (e d) (by simpa using hd)
  · rw [← e.apply_symm_apply d']
    simpa only [addDiffCount_map_addEquiv] using h (e.symm d') (by simpa using hd')

namespace Finset

/-- A single-block `(v; ![k]; l)`-difference family is equivalent to a `(v, k, l)`-difference
set. -/
theorem isDifferenceSet_iff_isAddDifferenceFamily {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {v k l : ℕ} {D : Finset G} :
    D.IsDifferenceSet v k l ↔ IsAddDifferenceFamily v ![k] l ![D] := by
  simp only [isDifferenceSet_iff_addDiffCount, isAddDifferenceFamily_iff, _root_.Fin.forall_fin_one,
    _root_.Fin.sum_univ_one, _root_.Matrix.cons_val_fin_one]

end Finset

end

section

namespace Finset

section

variable {G : Type*} [Zero G] [Neg G]

/-- A finite subset `X` of a type with `0` and `-` is **skew** if `0 ∉ X` and `x ∈ X → -x ∉ X`. -/
@[expose]
def IsSkewDiffSubset (X : Finset G) : Prop := (0 : G) ∉ X ∧ ∀ x ∈ X, -x ∉ X

lemma isSkewDiffSubset_def (X : Finset G) :
    IsSkewDiffSubset X = ((0 : G) ∉ X ∧ ∀ x ∈ X, -x ∉ X) := rfl

@[grind =]
lemma isSkewDiffSubset_iff {X : Finset G} :
    IsSkewDiffSubset X ↔ (0 : G) ∉ X ∧ ∀ x ∈ X, -x ∉ X := Iff.rfl

lemma IsSkewDiffSubset.zero_notMem {X : Finset G} (hX : IsSkewDiffSubset X) : (0 : G) ∉ X := hX.1

lemma IsSkewDiffSubset.neg_notMem_of_mem {X : Finset G} (hX : IsSkewDiffSubset X) {x : G}
    (hx : x ∈ X) :
    -x ∉ X := hX.2 x hx

end

/-- A skew subset `X` is disjoint from its image under negation `X.image (- ·)`. -/
theorem IsSkewDiffSubset.disjoint_image_neg {G : Type*} [Zero G] [InvolutiveNeg G] [DecidableEq G]
    {X : Finset G} (hX : IsSkewDiffSubset X) : Disjoint X (X.image (- ·)) := by
  rw [disjoint_left]; intro y hy hyneg; rcases mem_image.mp hyneg with ⟨x, hx, rfl⟩
  exact hX.neg_notMem_of_mem hx hy

/-- Characterization of `PaperLib.Finset.IsSkewDiffSubset` via `0 ∉ X` and disjointness from
`X.image (- ·)`. -/
theorem isSkewDiffSubset_iff_disjoint_image_neg {G : Type*} [Zero G] [InvolutiveNeg G]
    [DecidableEq G] {X : Finset G} :
    IsSkewDiffSubset X ↔ (0 : G) ∉ X ∧ Disjoint X (X.image (- ·)) :=
  ⟨fun hX ↦ ⟨hX.zero_notMem, hX.disjoint_image_neg⟩,
   fun ⟨h0, hdisj⟩ ↦ ⟨h0, fun _ hx hxneg ↦ (disjoint_left.mp hdisj) hxneg (mem_image_of_mem _ hx)⟩⟩

end Finset

/-- Transporting across an additive isomorphism `e : G ≃+ H` preserves and reflects
`PaperLib.Finset.IsSkewDiffSubset`. -/
theorem AddEquiv.isSkewDiffSubset_map_iff {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) {X : Finset G} :
    Finset.IsSkewDiffSubset (X.map e.toEmbedding) ↔ Finset.IsSkewDiffSubset X := by
  simp only [Finset.isSkewDiffSubset_iff]
  refine ⟨fun ⟨h0, hneg⟩ ↦ ⟨fun hx ↦ h0 (by simpa using mem_map_of_mem e.toEmbedding hx),
    fun x hx hnx ↦ hneg (e x) (mem_map_of_mem e.toEmbedding hx)
      (by simpa [← map_neg] using hnx)⟩, fun ⟨h0, hneg⟩ ↦ ⟨?_, ?_⟩⟩
  · intro hmem; rcases mem_map.mp hmem with ⟨x, hx, hxe⟩
    have hx0 : x = 0 := e.injective (by simpa using hxe); exact h0 (hx0 ▸ hx)
  · intro y hy hyneg; rcases mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases mem_map.mp hyneg with ⟨z, hz, hze⟩
    have hxz : z = -x := e.injective (by simpa [map_neg] using hze); exact hneg x hx (hxz ▸ hz)

namespace Finset

/-- For a skew subset `X` of a finite additive group `G`, `X ∪ X.image (- ·)` is contained in
`Finset.univ.erase 0`. -/
theorem IsSkewDiffSubset.union_image_neg_subset_erase_zero {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {X : Finset G} (hX : IsSkewDiffSubset X) :
    X ∪ X.image (- ·) ⊆ (univ : Finset G).erase 0 := by
  intro y hy; rw [mem_erase]; refine ⟨?_, mem_univ y⟩
  rcases mem_union.mp hy with hyX | hyneg
  · exact fun hy0 ↦ hX.zero_notMem (hy0 ▸ hyX)
  · rcases mem_image.mp hyneg with ⟨x, hx, rfl⟩
    exact fun hx0 ↦ hX.zero_notMem (neg_eq_zero.mp hx0 ▸ hx)

/-- Every skew subset `X` of a finite additive group `G` satisfies `2 * #X ≤ Fintype.card G - 1`. -/
theorem IsSkewDiffSubset.two_mul_card_le {G : Type*} [AddGroup G] [Fintype G]
    {X : Finset G} (hX : IsSkewDiffSubset X) : 2 * #X ≤ Fintype.card G - 1 := by
  classical
  have hle := card_le_card hX.union_image_neg_subset_erase_zero
  rwa [card_union_of_disjoint hX.disjoint_image_neg, card_image_of_injective X neg_injective,
    card_erase_of_mem (mem_univ (0 : G)), card_univ, ← two_mul] at hle

/-- In a finite additive group of odd order, a skew subset `X` of size `(|G| - 1) / 2` satisfies
`X ∪ X.image (- ·) = Finset.univ.erase 0`. -/
theorem IsSkewDiffSubset.union_image_neg_eq_erase_zero {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {X : Finset G} (hX : IsSkewDiffSubset X) (hodd : Odd (Fintype.card G))
    (hcard : #X = (Fintype.card G - 1) / 2) :
    X ∪ X.image (- ·) = (univ : Finset G).erase 0 := by
  refine eq_of_subset_of_card_le hX.union_image_neg_subset_erase_zero ?_
  rw [card_union_of_disjoint hX.disjoint_image_neg, card_image_of_injective X neg_injective,
    card_erase_of_mem (mem_univ (0 : G)), card_univ, hcard, ← two_mul]
  rcases hodd with ⟨m, hm⟩; omega

/-- In a finite additive group of odd order, every nonzero element belongs to a maximal skew
subset `X` or to `-X`. -/
theorem IsSkewDiffSubset.mem_or_neg_mem_of_card {G : Type*} [AddGroup G] [Fintype G]
    {X : Finset G} (hX : IsSkewDiffSubset X) (hodd : Odd (Fintype.card G))
    (hcard : #X = (Fintype.card G - 1) / 2) {x : G} (hx : x ≠ 0) : x ∈ X ∨ -x ∈ X := by
  classical
  have hmem : x ∈ X ∪ X.image (- ·) := by
    rw [hX.union_image_neg_eq_erase_zero hodd hcard]; exact mem_erase.mpr ⟨hx, mem_univ x⟩
  rcases mem_union.mp hmem with hxX | hxneg
  · exact Or.inl hxX
  · rcases mem_image.mp hxneg with ⟨y, hy, hyx⟩; exact Or.inr (by simpa [← hyx] using hy)

/-- In a finite additive group of odd order, a nonzero element `x` lies in a maximal skew subset
`X` iff `-x ∉ X`. -/
theorem IsSkewDiffSubset.mem_iff_neg_notMem_of_card {G : Type*} [AddGroup G] [Fintype G]
    {X : Finset G} (hX : IsSkewDiffSubset X) (hodd : Odd (Fintype.card G))
    (hcard : #X = (Fintype.card G - 1) / 2) {x : G} (hx : x ≠ 0) : x ∈ X ↔ -x ∉ X :=
  ⟨hX.neg_notMem_of_mem, fun hnot ↦ (hX.mem_or_neg_mem_of_card hodd hcard hx).resolve_right hnot⟩

end Finset

end

/-! ### 2. Signed incidence matrices and difference-family correlation -/

section

namespace Finset

/-- The `{±1}`-valued signed indicator vector of `X : Finset G`, taking `-1` on `X` and `1`
outside `X`. -/
@[expose]
def signedIndicatorVec {G : Type*} [DecidableEq G] (X : Finset G) (g : G) : ℤ :=
  if g ∈ X then -1 else 1

lemma signedIndicatorVec_def {G : Type*} [DecidableEq G] (X : Finset G) (g : G) :
    signedIndicatorVec X g = if g ∈ X then -1 else 1 := rfl

@[grind =]
lemma signedIndicatorVec_apply {G : Type*} [DecidableEq G] (X : Finset G) (g : G) :
    signedIndicatorVec X g = if g ∈ X then -1 else 1 := rfl

lemma signedIndicatorVec_of_mem {G : Type*} [DecidableEq G] {X : Finset G} {g : G} (hg : g ∈ X) :
    signedIndicatorVec X g = -1 := by simp [signedIndicatorVec_apply, hg]

lemma signedIndicatorVec_of_notMem {G : Type*} [DecidableEq G] {X : Finset G} {g : G}
    (hg : g ∉ X) : signedIndicatorVec X g = 1 := by simp [signedIndicatorVec_apply, hg]

lemma signedIndicatorVec_mem_pm_one {G : Type*} [DecidableEq G] (X : Finset G) (g : G) :
    signedIndicatorVec X g = 1 ∨ signedIndicatorVec X g = -1 := by
  by_cases hg : g ∈ X <;> simp [signedIndicatorVec_apply, hg]

lemma signedIndicatorVec_eq_one_sub_two_ite {G : Type*} [DecidableEq G] (X : Finset G) (g : G) :
    signedIndicatorVec X g = 1 - 2 * (if g ∈ X then (1 : ℤ) else 0) := by
  by_cases hg : g ∈ X <;> simp [signedIndicatorVec_apply, hg]

/-- The sum of `PaperLib.Finset.signedIndicatorVec X g` over a finite type `G` is
`|G| - 2 * #X`. -/
theorem sum_signedIndicatorVec {G : Type*} [Fintype G] [DecidableEq G] (X : Finset G) :
    ∑ g : G, signedIndicatorVec X g = (Fintype.card G : ℤ) - 2 * (#X : ℤ) := by
  rw [sum_congr rfl fun g _ ↦ signedIndicatorVec_eq_one_sub_two_ite X g, sum_sub_distrib, ← mul_sum]
  simp [sum_const, _root_.Finset.sum_ite_mem]

/-- The **signed incidence matrix** `A(X)` of `X : Finset G`, with `(x, y)` entry `-1` if
`y - x ∈ X` and `1` if `y - x ∉ X`. -/
@[expose]
def signedIncMatrix {G : Type*} [Sub G] [DecidableEq G] (X : Finset G) :
    _root_.Matrix G G ℤ :=
  _root_.Matrix.of fun x y ↦ signedIndicatorVec X (y - x)

lemma signedIncMatrix_def {G : Type*} [Sub G] [DecidableEq G] (X : Finset G) :
    signedIncMatrix X = _root_.Matrix.of fun x y ↦ signedIndicatorVec X (y - x) := rfl

@[simp, grind =]
lemma signedIncMatrix_apply {G : Type*} [Sub G] [DecidableEq G] (X : Finset G) (x y : G) :
    signedIncMatrix X x y = signedIndicatorVec X (y - x) := rfl

lemma signedIncMatrix_mem_pm_one {G : Type*} [Sub G] [DecidableEq G] (X : Finset G) (x y : G) :
    signedIncMatrix X x y = 1 ∨ signedIncMatrix X x y = -1 :=
  signedIndicatorVec_mem_pm_one X (y - x)

lemma signedIncMatrix_apply_self {G : Type*} [AddGroup G] [DecidableEq G] (X : Finset G) (x : G) :
    signedIncMatrix X x x = signedIndicatorVec X 0 := by rw [signedIncMatrix_apply, sub_self]

end Finset

/-- The signed incidence matrix `PaperLib.Finset.signedIncMatrix X` is `G`-invariant. -/
theorem Matrix.isGroupInvariant_signedIncMatrix {G : Type*} [AddGroup G] [DecidableEq G]
    (X : Finset G) : Matrix.IsGroupInvariant (Finset.signedIncMatrix X) :=
  (Matrix.isGroupInvariant_iff_exists_func _).mpr
    ⟨Finset.signedIndicatorVec X, Finset.signedIncMatrix_def X⟩

/-- Over `Fin n`, `PaperLib.Finset.signedIncMatrix X` coincides with
`_root_.Matrix.rowCirculant (PaperLib.Finset.signedIndicatorVec X)`. -/
theorem Fin.signedIncMatrix_eq_rowCirculant {n : ℕ} (X : Finset (Fin n)) :
    Finset.signedIncMatrix X = _root_.Matrix.rowCirculant (Finset.signedIndicatorVec X) := by
  ext x y; rw [Finset.signedIncMatrix_apply, _root_.Matrix.rowCirculant_apply]

/-- Over `ZMod (n + 1)`, `PaperLib.Finset.signedIncMatrix X` coincides with
`_root_.Matrix.rowCirculant (PaperLib.Finset.signedIndicatorVec X)`. -/
theorem ZMod.signedIncMatrix_succ_eq_rowCirculant {n : ℕ} (X : Finset (ZMod (n + 1))) :
    Finset.signedIncMatrix X = _root_.Matrix.rowCirculant (Finset.signedIndicatorVec X) :=
  PaperLib.Fin.signedIncMatrix_eq_rowCirculant X

/-- Reindexing `PaperLib.Finset.signedIncMatrix X` on `ZMod n` (`[NeZero n]`) along
`(ZMod.finEquiv n).symm` yields a `_root_.Matrix.rowCirculant` matrix on `Fin n`. -/
theorem ZMod.signedIncMatrix_reindex_finEquiv {n : ℕ} [NeZero n] (X : Finset (ZMod n)) :
    (Finset.signedIncMatrix X).reindex (ZMod.finEquiv n).symm.toEquiv
        (ZMod.finEquiv n).symm.toEquiv =
      _root_.Matrix.rowCirculant
        (fun k : Fin n ↦ Finset.signedIndicatorVec X (ZMod.finEquiv n k)) := by
  ext x y; simp [_root_.Matrix.rowCirculant_apply]

namespace Finset

/-- Correlation identity for the signed incidence matrix of a subset `X` of a finite additive
abelian group `G`:
`(A(X) * A(X)ᵀ) x y = |G| - 4 * #X + 4 * addDiffCount X X (y - x)`. -/
theorem signedIncMatrix_mul_transpose_apply {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) (x y : G) :
    (signedIncMatrix X * (signedIncMatrix X)ᵀ) x y =
      (Fintype.card G : ℤ) - 4 * (#X : ℤ) + 4 * (addDiffCount X X (y - x) : ℤ) := by
  have hsingle : ∀ w : G, ∑ z : G, (if z - w ∈ X then (1 : ℤ) else 0) = (#X : ℤ) := fun w ↦ by
    rw [Fintype.sum_equiv (Equiv.subRight w) (fun z ↦ if z - w ∈ X then (1 : ℤ) else 0)
      (fun u ↦ if u ∈ X then (1 : ℤ) else 0) fun _ ↦ rfl]
    simp [_root_.Finset.sum_ite_mem]
  have hcross : ∑ z : G, (if z - x ∈ X then (1 : ℤ) else 0) * (if z - y ∈ X then 1 else 0) =
      (addDiffCount X X (y - x) : ℤ) := by
    have hite : ∀ z : G, (if z - x ∈ X then (1 : ℤ) else 0) * (if z - y ∈ X then 1 else 0) =
        if z - x ∈ X ∧ z - y ∈ X then 1 else 0 := fun z ↦ by
      by_cases hx : z - x ∈ X <;> by_cases hy : z - y ∈ X <;> simp [hx, hy]
    rw [sum_congr rfl fun z _ ↦ hite z, _root_.Finset.sum_boole, addDiffCount_eq_card_filter_sub]
    congr 1
    refine _root_.Finset.card_bij (fun z _ ↦ (z - x, z - y))
      (fun z hz ↦ mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hz).2, by
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg]; abel⟩)
      (fun _ _ _ _ heq ↦ sub_left_inj.mp (congrArg Prod.fst heq)) ?_
    rintro ⟨a, b⟩ hp; rw [mem_filter, mem_product] at hp
    have hsub : a + x - y = b := by
      calc a + x - y = a - (y - x) := by abel
        _ = a - (a - b) := by rw [hp.2]
        _ = b := by abel
    exact ⟨a + x, mem_filter.mpr ⟨mem_univ _, by simpa [add_sub_cancel_right] using hp.1.1,
      by simpa [hsub] using hp.1.2⟩, Prod.ext (add_sub_cancel_right a x) hsub⟩
  have hexp : ∀ z : G, signedIncMatrix X x z * (signedIncMatrix X)ᵀ z y =
      (1 : ℤ) - 2 * (if z - x ∈ X then 1 else 0) - 2 * (if z - y ∈ X then 1 else 0) +
        4 * ((if z - x ∈ X then (1 : ℤ) else 0) * (if z - y ∈ X then 1 else 0)) := fun z ↦ by
    simp only [_root_.Matrix.transpose_apply, signedIncMatrix_apply,
      signedIndicatorVec_eq_one_sub_two_ite]
    ring
  rw [_root_.Matrix.mul_apply, sum_congr rfl fun z _ ↦ hexp z]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    mul_one, hsingle, hcross]; ring

/-- Diagonal entries of `A(X) * A(X)ᵀ` equal `Fintype.card G`. -/
theorem signedIncMatrix_mul_transpose_diag {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) (x : G) :
    (signedIncMatrix X * (signedIncMatrix X)ᵀ) x x = (Fintype.card G : ℤ) := by
  rw [signedIncMatrix_mul_transpose_apply, sub_self, addDiffCount_self_zero]; ring

/-- Off-diagonal entry sum for the Gram matrices of a difference family over a finite additive
abelian group. -/
theorem IsAddDifferenceFamily.sum_signedIncMatrix_mul_transpose_apply_ne {G ι : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype ι] {v : ℕ} {k : ι → ℕ} {l : ℕ}
    {X : ι → Finset G} (hX : IsAddDifferenceFamily v k l X) {x y : G} (hxy : x ≠ y) :
    (∑ i : ι, signedIncMatrix (X i) * (signedIncMatrix (X i))ᵀ) x y =
      (Fintype.card ι : ℤ) * v - 4 * ∑ i : ι, (k i : ℤ) + 4 * l := by
  have hd : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  simp only [_root_.Matrix.sum_apply, signedIncMatrix_mul_transpose_apply, hX.card_group, hX.card,
    sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    ← Nat.cast_sum, hX.sum_addDiffCount_eq hd]

/-- Four-block signed incidence orthogonality: for a four-block difference family
`IsAddDifferenceFamily v k l X` over a finite abelian group with `∑ i, k i = v + l`,
`∑ i, A(X i) * A(X i)ᵀ = (4 * v : ℤ) • 1`. -/
theorem IsAddDifferenceFamily.sum_signedIncMatrix_mul_transpose {G ι : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype ι] {v : ℕ} {k : ι → ℕ} {l : ℕ}
    {X : ι → Finset G} (hX : IsAddDifferenceFamily v k l X) (hι : Fintype.card ι = 4)
    (hsum : ∑ i, k i = v + l) :
    ∑ i, signedIncMatrix (X i) * (signedIncMatrix (X i))ᵀ =
      (4 * v : ℤ) • (1 : _root_.Matrix G G ℤ) := by
  ext x y; by_cases hxy : x = y
  · subst hxy
    simp [_root_.Matrix.sum_apply, signedIncMatrix_mul_transpose_diag, hX.card_group, hι]
  · rw [hX.sum_signedIncMatrix_mul_transpose_apply_ne hxy, hι]
    have hsumZ : ∑ i : ι, (k i : ℤ) = (v : ℤ) + (l : ℤ) := by
      rw [← Nat.cast_sum, hsum, Nat.cast_add]
    rw [hsumZ]; simp [_root_.Matrix.one_apply_ne hxy]; ring

/-- The signed incidence matrix of a negation-closed subset is symmetric. -/
theorem IsNegClosed.isSymm_signedIncMatrix {G : Type*} [AddGroup G] [DecidableEq G]
    {X : Finset G} (hX : X.IsNegClosed) : (signedIncMatrix X).IsSymm := by
  ext x y; rw [_root_.Matrix.transpose_apply, signedIncMatrix_apply, signedIncMatrix_apply]
  have hmem : x - y ∈ X ↔ y - x ∈ X :=
    ⟨fun h ↦ by simpa [neg_sub] using hX.neg_mem_of_mem h,
     fun h ↦ by simpa [neg_sub] using hX.neg_mem_of_mem h⟩
  simp [signedIndicatorVec_apply, hmem]

/-- For a maximal skew subset `X` (`#X = (|G| - 1) / 2`) in a finite additive group of odd order,
`PaperLib.Finset.signedIncMatrix X` is of skew type. -/
theorem IsSkewDiffSubset.isSkewType_signedIncMatrix {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {X : Finset G} (hX : IsSkewDiffSubset X) (hodd : Odd (Fintype.card G))
    (hcard : #X = (Fintype.card G - 1) / 2) :
    PaperLib.Matrix.IsSkewType (signedIncMatrix X) := by
  rw [PaperLib.Matrix.isSkewType_iff]; refine ⟨fun i j ↦ by simp, fun i j hij ↦ ?_⟩
  have hiff : j - i ∈ X ↔ i - j ∉ X := by
    simpa [neg_sub] using hX.mem_iff_neg_notMem_of_card hodd hcard (sub_ne_zero.mpr hij.symm)
  rw [signedIncMatrix_apply, signedIncMatrix_apply]
  by_cases hji : j - i ∈ X
  · simp [signedIndicatorVec_apply, hji, hiff.mp hji]
  · simp [signedIndicatorVec_apply, hji, not_not.mp (hiff.not.mp hji)]

/-- For a maximal skew subset `X` (`#X = (|G| - 1) / 2`) in a finite additive group of odd order,
`signedIncMatrix X + (signedIncMatrix X)ᵀ = (2 : ℤ) • 1`. -/
theorem IsSkewDiffSubset.signedIncMatrix_add_transpose {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {X : Finset G} (hX : IsSkewDiffSubset X) (hodd : Odd (Fintype.card G))
    (hcard : #X = (Fintype.card G - 1) / 2) :
    signedIncMatrix X + (signedIncMatrix X)ᵀ = (2 : ℤ) • (1 : _root_.Matrix G G ℤ) := by
  have hskew := hX.isSkewType_signedIncMatrix hodd hcard
  ext x y; by_cases hxy : x = y
  · subst hxy; simp [signedIndicatorVec_of_notMem hX.zero_notMem]
  · rw [_root_.Matrix.add_apply, _root_.Matrix.transpose_apply, hskew.offDiag_eq_neg hxy,
      neg_add_cancel, _root_.Matrix.smul_apply, _root_.Matrix.one_apply_ne hxy, smul_zero]

end Finset

end

namespace Matrix

section

/-- Polynomial/ring shift Gram identity: for `A₀ : Matrix G G ℤ` with `A₀ + A₀ᵀ = (2 : ℤ) • 1`
and scalars `a, b : R` in a commutative ring `R`, setting
`M := (a - b) • 1 + b • A₀.map (Int.castRingHom R)` yields
`M * Mᵀ = (a ^ 2 - b ^ 2) • 1 + (b ^ 2) • (A₀ * A₀ᵀ).map (Int.castRingHom R)`. -/
theorem smul_one_add_smul_mul_transpose {G R : Type*} [Fintype G] [DecidableEq G] [CommRing R]
    {A₀ : _root_.Matrix G G ℤ} (hA : A₀ + A₀ᵀ = (2 : ℤ) • (1 : _root_.Matrix G G ℤ)) (a b : R) :
    let A := A₀.map (Int.castRingHom R)
    let M := (a - b) • (1 : _root_.Matrix G G R) + b • A
    M * Mᵀ = (a ^ 2 - b ^ 2) • (1 : _root_.Matrix G G R) +
      (b ^ 2) • (A₀ * A₀ᵀ).map (Int.castRingHom R) := by
  dsimp only
  set f : ℤ →+* R := Int.castRingHom R
  set A : _root_.Matrix G G R := A₀.map f
  have hsum : A + Aᵀ = (2 : R) • (1 : _root_.Matrix G G R) := by
    refine _root_.Matrix.ext fun i j ↦ ?_
    have hij := congrArg (fun X : _root_.Matrix G G ℤ ↦ f (X i j)) hA
    rw [_root_.Matrix.add_apply, _root_.Matrix.transpose_apply, _root_.Matrix.smul_apply,
      _root_.Matrix.one_apply, smul_eq_mul, map_add, map_mul, map_ofNat] at hij
    rw [_root_.Matrix.add_apply, _root_.Matrix.transpose_apply, _root_.Matrix.smul_apply,
      _root_.Matrix.one_apply, smul_eq_mul]
    simp only [A, _root_.Matrix.map_apply]
    by_cases he : i = j
    · simp only [he, ↓reduceIte, map_one, mul_one] at hij ⊢; exact hij
    · simp only [he, ↓reduceIte, map_zero, mul_zero] at hij ⊢; exact hij
  have hprod : A * Aᵀ = (A₀ * A₀ᵀ).map f := (map_mul f.mapMatrix A₀ A₀ᵀ).symm
  have hMT : ((a - b) • (1 : _root_.Matrix G G R) + b • A)ᵀ =
      (a - b) • (1 : _root_.Matrix G G R) + b • Aᵀ := by
    simp [_root_.Matrix.transpose_add, _root_.Matrix.transpose_smul]
  have hcross : (b * (a - b)) • Aᵀ + ((a - b) * b) • A =
      (2 * (a - b) * b) • (1 : _root_.Matrix G G R) := by
    rw [mul_comm b (a - b), add_comm, ← smul_add, hsum, smul_smul]; congr 1; ring
  rw [hMT, add_mul, mul_add, mul_add]
  simp only [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, one_mul, mul_one, smul_smul, hprod]
  rw [add_assoc (((a - b) * (a - b)) • (1 : _root_.Matrix G G R)),
    ← add_assoc ((b * (a - b)) • Aᵀ), hcross, ← add_assoc, ← add_smul, pow_two]
  congr 2 <;> ring

/-- Two-variable polynomial shift identity over `MvPolynomial (Fin 2) ℤ`: for `A₀ : Matrix G G ℤ`
with `A₀ + A₀ᵀ = (2 : ℤ) • 1`, `x = MvPolynomial.X 0`, `y = MvPolynomial.X 1`, and
`M = (x - y) • 1 + y • A₀.map (Int.castRingHom _)`, we have
`M * Mᵀ = (x ^ 2 - y ^ 2) • 1 + (y ^ 2) • (A₀ * A₀ᵀ).map (Int.castRingHom _)`. -/
theorem linearComb_add_transpose_mul {G : Type*} [Fintype G] [DecidableEq G]
    {A₀ : _root_.Matrix G G ℤ} (hA : A₀ + A₀ᵀ = (2 : ℤ) • (1 : _root_.Matrix G G ℤ)) :
    let x : _root_.MvPolynomial (Fin 2) ℤ := _root_.MvPolynomial.X 0
    let y : _root_.MvPolynomial (Fin 2) ℤ := _root_.MvPolynomial.X 1
    let M := (x - y) • (1 : _root_.Matrix G G (_root_.MvPolynomial (Fin 2) ℤ)) +
      y • A₀.map (Int.castRingHom (_root_.MvPolynomial (Fin 2) ℤ))
    M * Mᵀ = (x ^ 2 - y ^ 2) • (1 : _root_.Matrix G G (_root_.MvPolynomial (Fin 2) ℤ)) +
      (y ^ 2) • (A₀ * A₀ᵀ).map (Int.castRingHom (_root_.MvPolynomial (Fin 2) ℤ)) :=
  smul_one_add_smul_mul_transpose hA (_root_.MvPolynomial.X 0) (_root_.MvPolynomial.X 1)

/-- If `A₀ : Matrix G G ℤ` is of skew type, then `(a - b) • 1 + b • A₀.map (Int.castRingHom R)`
is also of skew type. -/
theorem isSkewType_linearComb {G R : Type*} [DecidableEq G] [CommRing R] {A₀ : _root_.Matrix G G ℤ}
    (hA : IsSkewType A₀) (a b : R) :
    IsSkewType ((a - b) • (1 : _root_.Matrix G G R) + b • A₀.map (Int.castRingHom R)) := by
  have hmap : IsSkewType (A₀.map (Int.castRingHom R)) := by
    rw [isSkewType_iff]
    exact ⟨fun i j ↦ by simp [hA.diag_eq i j], fun i j hij ↦ by simp [hA.offDiag_eq_neg hij]⟩
  exact (isSkewType_one.smul (a - b)).add (hmap.smul b)

/-- If `A₀ + A₀ᵀ = (2 : ℤ) • 1`, every diagonal entry of
`(a - b) • 1 + b • A₀.map (Int.castRingHom R)` equals `a`. -/
theorem linearComb_diag_eq {G R : Type*} [DecidableEq G] [CommRing R] {A₀ : _root_.Matrix G G ℤ}
    (hA : A₀ + A₀ᵀ = (2 : ℤ) • (1 : _root_.Matrix G G ℤ)) (a b : R) (i : G) :
    ((a - b) • (1 : _root_.Matrix G G R) + b • A₀.map (Int.castRingHom R)) i i = a := by
  have hii : A₀ i i = 1 := by
    have h := congrArg (fun X : _root_.Matrix G G ℤ ↦ X i i) hA
    rw [_root_.Matrix.add_apply, _root_.Matrix.transpose_apply, _root_.Matrix.smul_apply,
      _root_.Matrix.one_apply_eq, smul_eq_mul, mul_one] at h; omega
  rw [_root_.Matrix.add_apply, _root_.Matrix.smul_apply, _root_.Matrix.one_apply_eq,
    _root_.Matrix.smul_apply, _root_.Matrix.map_apply, hii]
  simp only [smul_eq_mul, mul_one, Int.coe_castRingHom, Int.cast_one]; ring

/-- If `A₀ : Matrix G G ℤ` is `G`-invariant, then
`(a - b) • 1 + b • A₀.map (Int.castRingHom R)` is also `G`-invariant. -/
theorem isGroupInvariant_linearComb {G R : Type*} [AddGroup G] [DecidableEq G] [CommRing R]
    {A₀ : _root_.Matrix G G ℤ} (hA : IsGroupInvariant A₀) (a b : R) :
    IsGroupInvariant ((a - b) • (1 : _root_.Matrix G G R) + b • A₀.map (Int.castRingHom R)) := by
  have hmap : IsGroupInvariant (A₀.map (Int.castRingHom R)) := by
    rw [isGroupInvariant_iff]; intro x y z; simp [hA x y z]
  exact (isGroupInvariant_one.smul (a - b)).add (hmap.smul b)

/-- If `A₀ + A₀ᵀ = (2 : ℤ) • 1` and every entry of `A₀` lies in `{±1}`, then every entry of
`(x - y) • 1 + y • A₀.map (Int.castRingHom _)` belongs to `{0, ±x, ±y}`. -/
theorem linearComb_entry_mem_mvPolynomial {G : Type*} [DecidableEq G] {A₀ : _root_.Matrix G G ℤ}
    (hA : A₀ + A₀ᵀ = (2 : ℤ) • (1 : _root_.Matrix G G ℤ)) (hpm : ∀ i j, A₀ i j = 1 ∨ A₀ i j = -1)
    (i j : G) :
    let x : _root_.MvPolynomial (Fin 2) ℤ := _root_.MvPolynomial.X 0
    let y : _root_.MvPolynomial (Fin 2) ℤ := _root_.MvPolynomial.X 1
    let M := (x - y) • (1 : _root_.Matrix G G (_root_.MvPolynomial (Fin 2) ℤ)) +
      y • A₀.map (Int.castRingHom (_root_.MvPolynomial (Fin 2) ℤ))
    M i j = 0 ∨ ∃ r : Fin 2, M i j = _root_.MvPolynomial.X r ∨
      M i j = -_root_.MvPolynomial.X r := by
  by_cases hij : i = j
  · subst hij; exact Or.inr ⟨0, Or.inl (linearComb_diag_eq hA _ _ i)⟩
  · refine Or.inr ⟨1, ?_⟩
    rcases hpm i j with h1 | h1
    · left; simp [hij, h1]
    · right; simp [hij, h1]

end

end Matrix

/-! ### 3. Legendre pairs and cyclic equivalence invariants -/

section

namespace Finset

section

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

/-- A **Legendre pair** `(A, B)` of odd order `v` in a finite additive group `G` consists of
subsets of size `(v - 1) / 2` with `addDiffCount A A d + addDiffCount B B d = (v - 3) / 2`
for every nonzero `d : G`. -/
@[expose]
def IsLegendrePair (v : ℕ) (A B : Finset G) : Prop :=
  Fintype.card G = v ∧ Odd v ∧ #A = (v - 1) / 2 ∧ #B = (v - 1) / 2 ∧
    ∀ d : G, d ≠ 0 → addDiffCount A A d + addDiffCount B B d = (v - 3) / 2

lemma isLegendrePair_def (v : ℕ) (A B : Finset G) :
    IsLegendrePair v A B = (Fintype.card G = v ∧ Odd v ∧ #A = (v - 1) / 2 ∧ #B = (v - 1) / 2 ∧
      ∀ d : G, d ≠ 0 → addDiffCount A A d + addDiffCount B B d = (v - 3) / 2) := rfl

@[grind =]
lemma isLegendrePair_iff {v : ℕ} {A B : Finset G} :
    IsLegendrePair v A B ↔ Fintype.card G = v ∧ Odd v ∧ #A = (v - 1) / 2 ∧ #B = (v - 1) / 2 ∧
      ∀ d : G, d ≠ 0 → addDiffCount A A d + addDiffCount B B d = (v - 3) / 2 := Iff.rfl

lemma IsLegendrePair.card_group {v : ℕ} {A B : Finset G} (h : IsLegendrePair v A B) :
    Fintype.card G = v := h.1

lemma IsLegendrePair.odd {v : ℕ} {A B : Finset G} (h : IsLegendrePair v A B) : Odd v := h.2.1

lemma IsLegendrePair.card_fst {v : ℕ} {A B : Finset G} (h : IsLegendrePair v A B) :
    #A = (v - 1) / 2 := h.2.2.1

lemma IsLegendrePair.card_snd {v : ℕ} {A B : Finset G} (h : IsLegendrePair v A B) :
    #B = (v - 1) / 2 := h.2.2.2.1

lemma IsLegendrePair.sum_addDiffCount_eq {v : ℕ} {A B : Finset G} (h : IsLegendrePair v A B)
    {d : G} (hd : d ≠ 0) :
    addDiffCount A A d + addDiffCount B B d = (v - 3) / 2 := h.2.2.2.2 d hd

/-- Every Legendre pair `(A, B)` of order `v` is a `(v; #A, #B; (v - 3) / 2)`-difference
family. -/
theorem IsLegendrePair.isAddDifferenceFamily {v : ℕ} {A B : Finset G} (h : IsLegendrePair v A B) :
    IsAddDifferenceFamily v ![#A, #B] ((v - 3) / 2) ![A, B] := by
  refine ⟨h.card_group, fun i ↦ by fin_cases i <;> rfl, fun d hd ↦ ?_⟩
  simpa [_root_.Fin.sum_univ_two] using h.sum_addDiffCount_eq hd

/-- Equivalence between `PaperLib.Finset.IsLegendrePair v A B` and the two-block difference-family
characterization `IsAddDifferenceFamily v ![#A, #B] ((v - 3) / 2) ![A, B]`. -/
theorem isLegendrePair_iff_isAddDifferenceFamily {v : ℕ} {A B : Finset G} :
    IsLegendrePair v A B ↔ Odd v ∧ #A = (v - 1) / 2 ∧ #B = (v - 1) / 2 ∧
      IsAddDifferenceFamily v ![#A, #B] ((v - 3) / 2) ![A, B] := by
  simp only [isLegendrePair_iff, isAddDifferenceFamily_iff, _root_.Fin.forall_fin_two,
    _root_.Fin.sum_univ_two, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, and_self,
    true_and]; tauto

/-- Swapping the blocks of a Legendre pair yields a Legendre pair. -/
theorem IsLegendrePair.swap {v : ℕ} {A B : Finset G} (h : IsLegendrePair v A B) :
    IsLegendrePair v B A :=
  ⟨h.card_group, h.odd, h.card_snd, h.card_fst, fun d hd ↦ by
    rw [add_comm]; exact h.sum_addDiffCount_eq hd⟩

/-- Independent right translations preserve `PaperLib.Finset.IsLegendrePair`. -/
theorem IsLegendrePair.image_add_right {v : ℕ} {A B : Finset G} (h : IsLegendrePair v A B)
    (s₁ s₂ : G) : IsLegendrePair v (A.image (· + s₁)) (B.image (· + s₂)) := by
  refine ⟨h.card_group, h.odd, ?_, ?_, fun d hd ↦ ?_⟩
  · rw [card_image_of_injective A (add_left_injective s₁), h.card_fst]
  · rw [card_image_of_injective B (add_left_injective s₂), h.card_snd]
  · simp only [addDiffCount_image_add_right]; exact h.sum_addDiffCount_eq hd

end

end Finset

/-- Transporting across an additive isomorphism `e : G ≃+ H` preserves and reflects
`PaperLib.Finset.IsLegendrePair`. -/
theorem AddEquiv.isLegendrePair_map_iff {G H : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [AddGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) {v : ℕ}
    {A B : Finset G} :
    Finset.IsLegendrePair v (A.map e.toEmbedding) (B.map e.toEmbedding) ↔
      Finset.IsLegendrePair v A B := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  simp only [Finset.isLegendrePair_iff, hcard, card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h d hd ↦ ?_, fun h d' hd' ↦ ?_⟩
  · simpa only [addDiffCount_map_addEquiv] using h (e d) (by simpa using hd)
  · rw [← e.apply_symm_apply d']
    simpa only [addDiffCount_map_addEquiv] using h (e.symm d') (by simpa using hd')

namespace Finset

/-- Negation preserves `PaperLib.Finset.IsLegendrePair` over an additive abelian group. -/
theorem IsLegendrePair.image_neg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {v : ℕ}
    {A B : Finset G} (h : IsLegendrePair v A B) :
    IsLegendrePair v (A.image (- ·)) (B.image (- ·)) := by
  have heqA : A.image (- ·) = A.map (AddEquiv.neg G).toEmbedding := by
    ext; simp [neg_eq_iff_eq_neg]
  have heqB : B.image (- ·) = B.map (AddEquiv.neg G).toEmbedding := by
    ext; simp [neg_eq_iff_eq_neg]
  rw [heqA, heqB]; exact (PaperLib.AddEquiv.isLegendrePair_map_iff (AddEquiv.neg G)).mpr h

/-- Simultaneous multiplication by a unit `u : (ZMod v)ˣ` preserves
`PaperLib.Finset.IsLegendrePair` on `ZMod v`. -/
theorem IsLegendrePair.image_unitMul {v : ℕ} [NeZero v] {A B : Finset (ZMod v)}
    (h : IsLegendrePair v A B) (u : (ZMod v)ˣ) :
    IsLegendrePair v (A.image fun x ↦ u.val * x) (B.image fun x ↦ u.val * x) := by
  let e : ZMod v ≃+ ZMod v := DistribMulAction.toAddEquiv (ZMod v) u
  have himg : ∀ X : Finset (ZMod v), (X.image fun x ↦ u.val * x) = X.map e.toEmbedding := by
    intro X; ext y; simp only [mem_image, mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simpa [e, Units.smul_def] using hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simpa [e, Units.smul_def] using hxy⟩⟩
  rw [himg A, himg B]; exact (PaperLib.AddEquiv.isLegendrePair_map_iff e).mpr h

/-- Signed incidence Gram equation for a Legendre pair `(A, B)` of odd order `v` in a finite
additive abelian group `G`: `A(A) * A(A)ᵀ + A(B) * A(B)ᵀ = (2 * (v + 1)) • 1 - 2 • J`. -/
theorem IsLegendrePair.signedIncMatrix_mul_transpose_add {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v : ℕ} {A B : Finset G} (h : IsLegendrePair v A B) :
    signedIncMatrix A * (signedIncMatrix A)ᵀ + signedIncMatrix B * (signedIncMatrix B)ᵀ =
      (2 * ((v : ℤ) + 1)) • (1 : _root_.Matrix G G ℤ) - (2 : ℤ) • _root_.Matrix.of fun _ _ ↦ 1 := by
  rcases h.odd with ⟨m, rfl⟩; ext x y; by_cases hxy : x = y
  · subst hxy
    simp only [_root_.Matrix.add_apply, _root_.Matrix.sub_apply, _root_.Matrix.smul_apply,
      _root_.Matrix.one_apply_eq, _root_.Matrix.of_apply, signedIncMatrix_mul_transpose_diag,
      h.card_group, smul_eq_mul, mul_one]; ring
  · rcases m with _ | m'
    · have hcard1 : Fintype.card G = 1 := h.card_group
      have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact absurd (Subsingleton.elim x y) hxy
    · have hdiff := h.sum_addDiffCount_eq (sub_ne_zero.mpr (Ne.symm hxy))
      have hA : #A = m' + 1 := by rw [h.card_fst]; omega
      have hB : #B = m' + 1 := by rw [h.card_snd]; omega
      have hcast_diff : (addDiffCount A A (y - x) : ℤ) + (addDiffCount B B (y - x) : ℤ) =
          ((2 * (m' + 1) + 1 - 3) / 2 : ℕ) := by exact_mod_cast hdiff
      have hlin : (2 * ((2 * (m' + 1) + 1 - 3) / 2 : ℕ) : ℤ) = 2 * (m' : ℤ) := by
        exact_mod_cast (by omega : 2 * ((2 * (m' + 1) + 1 - 3) / 2) = 2 * m')
      simp only [_root_.Matrix.add_apply, signedIncMatrix_mul_transpose_apply, h.card_group, hA,
        hB, _root_.Matrix.sub_apply, _root_.Matrix.smul_apply, _root_.Matrix.one_apply_ne hxy,
        _root_.Matrix.of_apply, smul_eq_mul, mul_zero, mul_one, zero_sub]
      push_cast; linarith [hcast_diff, hlin]

/-- Existence of a cyclic Legendre pair of length `v`. -/
@[expose]
def ExistsCyclicLegendrePair (v : ℕ) : Prop :=
  ∃ (_ : NeZero v) (A B : Finset (ZMod v)), IsLegendrePair v A B

lemma existsCyclicLegendrePair_def (v : ℕ) :
    ExistsCyclicLegendrePair v = ∃ (_ : NeZero v) (A B : Finset (ZMod v)), IsLegendrePair v A B :=
  rfl

@[grind =]
lemma existsCyclicLegendrePair_iff {v : ℕ} [NeZero v] :
    ExistsCyclicLegendrePair v ↔ ∃ A B : Finset (ZMod v), IsLegendrePair v A B :=
  ⟨fun ⟨_, A, B, h⟩ ↦ ⟨A, B, h⟩, fun ⟨A, B, h⟩ ↦ ⟨inferInstance, A, B, h⟩⟩

lemma IsLegendrePair.existsCyclicLegendrePair {v : ℕ} [NeZero v] {A B : Finset (ZMod v)}
    (h : IsLegendrePair v A B) : ExistsCyclicLegendrePair v := ⟨inferInstance, A, B, h⟩

end Finset

end

section

namespace Finset

section

variable {v : ℕ} {A B A' B' : Finset (ZMod v)}

/-- Cyclic equivalence on pairs of subsets of `ZMod v`, generated by simultaneous unit
multiplication `(u * A, u * B)`, independent shifts `(A + s₁, B + s₂)`, and block swap
`(B, A)`. -/
@[expose]
def AreEquivalentCyclicLegP (A B A' B' : Finset (ZMod v)) : Prop :=
  ∃ (u : (ZMod v)ˣ) (s₁ s₂ : ZMod v),
    (A' = (A.image fun x ↦ u.val * x + s₁) ∧ B' = (B.image fun x ↦ u.val * x + s₂)) ∨
    (A' = (B.image fun x ↦ u.val * x + s₁) ∧ B' = (A.image fun x ↦ u.val * x + s₂))

lemma areEquivalentCyclicLegP_def (A B A' B' : Finset (ZMod v)) :
    AreEquivalentCyclicLegP A B A' B' =
      ∃ (u : (ZMod v)ˣ) (s₁ s₂ : ZMod v),
        (A' = (A.image fun x ↦ u.val * x + s₁) ∧ B' = (B.image fun x ↦ u.val * x + s₂)) ∨
        (A' = (B.image fun x ↦ u.val * x + s₁) ∧ B' = (A.image fun x ↦ u.val * x + s₂)) := rfl

@[grind =]
lemma areEquivalentCyclicLegP_iff :
    AreEquivalentCyclicLegP A B A' B' ↔
      ∃ (u : (ZMod v)ˣ) (s₁ s₂ : ZMod v),
        (A' = (A.image fun x ↦ u.val * x + s₁) ∧ B' = (B.image fun x ↦ u.val * x + s₂)) ∨
        (A' = (B.image fun x ↦ u.val * x + s₁) ∧ B' = (A.image fun x ↦ u.val * x + s₂)) := Iff.rfl

private lemma image_unitMul_add_cancel (X : Finset (ZMod v)) (u : (ZMod v)ˣ) (s : ZMod v) :
    (X.image fun x ↦ u.val * x + s).image (fun y ↦ u⁻¹.val * y + -(u⁻¹.val * s)) = X := by
  rw [image_image]; ext x; simp only [mem_image, Function.comp_apply]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, ?_⟩⟩
  · rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul, add_neg_cancel_right] at hyx
    exact hyx ▸ hy
  · rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul, add_neg_cancel_right]

private lemma image_unitMul_add_comp (X : Finset (ZMod v)) (u w : (ZMod v)ˣ) (s t : ZMod v) :
    (X.image fun x ↦ u.val * x + s).image (fun y ↦ w.val * y + t) =
      X.image fun x ↦ (w * u).val * x + (w.val * s + t) := by
  rw [image_image]; refine image_congr fun x _ ↦ ?_
  simp only [Function.comp_apply, Units.val_mul]; ring

theorem areEquivalentCyclicLegP_refl (A B : Finset (ZMod v)) :
    AreEquivalentCyclicLegP A B A B := ⟨1, 0, 0, Or.inl ⟨by simp, by simp⟩⟩

theorem AreEquivalentCyclicLegP.symm (h : AreEquivalentCyclicLegP A B A' B') :
    AreEquivalentCyclicLegP A' B' A B := by
  rcases h with ⟨u, s₁, s₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨u⁻¹, -(u⁻¹.val * s₁), -(u⁻¹.val * s₂),
      Or.inl ⟨(image_unitMul_add_cancel A u s₁).symm, (image_unitMul_add_cancel B u s₂).symm⟩⟩
  · exact ⟨u⁻¹, -(u⁻¹.val * s₂), -(u⁻¹.val * s₁),
      Or.inr ⟨(image_unitMul_add_cancel A u s₂).symm, (image_unitMul_add_cancel B u s₁).symm⟩⟩

theorem AreEquivalentCyclicLegP.trans {A'' B'' : Finset (ZMod v)}
    (h₁ : AreEquivalentCyclicLegP A B A' B') (h₂ : AreEquivalentCyclicLegP A' B' A'' B'') :
    AreEquivalentCyclicLegP A B A'' B'' := by
  rcases h₁ with ⟨u, s₁, s₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases h₂ with ⟨w, t₁, t₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨w * u, w.val * s₁ + t₁, w.val * s₂ + t₂,
      Or.inl ⟨image_unitMul_add_comp A u w s₁ t₁, image_unitMul_add_comp B u w s₂ t₂⟩⟩
  · exact ⟨w * u, w.val * s₂ + t₁, w.val * s₁ + t₂,
      Or.inr ⟨image_unitMul_add_comp B u w s₂ t₁, image_unitMul_add_comp A u w s₁ t₂⟩⟩
  · exact ⟨w * u, w.val * s₁ + t₁, w.val * s₂ + t₂,
      Or.inr ⟨image_unitMul_add_comp B u w s₁ t₁, image_unitMul_add_comp A u w s₂ t₂⟩⟩
  · exact ⟨w * u, w.val * s₂ + t₁, w.val * s₁ + t₂,
      Or.inl ⟨image_unitMul_add_comp A u w s₂ t₁, image_unitMul_add_comp B u w s₁ t₂⟩⟩

/-- Cyclically equivalent pairs satisfy `PaperLib.Finset.IsLegendrePair` simultaneously. -/
theorem AreEquivalentCyclicLegP.isLegendrePair_iff [NeZero v]
    (h : AreEquivalentCyclicLegP A B A' B') : IsLegendrePair v A B ↔ IsLegendrePair v A' B' := by
  have hfwd : ∀ {X Y X' Y' : Finset (ZMod v)}, AreEquivalentCyclicLegP X Y X' Y' →
      IsLegendrePair v X Y → IsLegendrePair v X' Y' := by
    rintro X Y X' Y' ⟨u, s₁, s₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ hXY
    · simpa [image_image, Function.comp_def] using (hXY.image_unitMul u).image_add_right s₁ s₂
    · simpa [image_image, Function.comp_def] using (hXY.swap.image_unitMul u).image_add_right s₁ s₂
  exact ⟨hfwd h, hfwd h.symm⟩

end

/-- `PaperLib.Finset.AreEquivalentCyclicLegP` defines an equivalence relation on
`Finset (ZMod v) × Finset (ZMod v)`. -/
theorem areEquivalentCyclicLegP_equivalence (v : ℕ) :
    Equivalence fun p q : Finset (ZMod v) × Finset (ZMod v) ↦
      AreEquivalentCyclicLegP p.1 p.2 q.1 q.2 where
  refl p := areEquivalentCyclicLegP_refl p.1 p.2
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

private lemma unitMul_add_injective {v : ℕ} (u : (ZMod v)ˣ) (s : ZMod v) :
    Function.Injective fun x : ZMod v ↦ u.val * x + s := fun _ _ hxy ↦ by
  simpa [← mul_assoc] using congrArg (u⁻¹.val * ·) (add_right_cancel hxy)

/-- Transformation of `Finset.addDiffCount` under affine unit-multiplication and shifts on
`ZMod v`. -/
theorem addDiffCount_image_unitMul_add {v : ℕ} (X Y : Finset (ZMod v)) (u : (ZMod v)ˣ)
    (s₁ s₂ d : ZMod v) :
    addDiffCount (X.image fun x ↦ u.val * x + s₁) (Y.image fun y ↦ u.val * y + s₂) d =
      addDiffCount X Y (u⁻¹.val * (d - (s₁ - s₂))) := by
  have hinv : ∀ z s : ZMod v, u.val * (u⁻¹.val * (z - s)) + s = z := fun z s ↦ by
    rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  have hfwd : ∀ x s : ZMod v, u⁻¹.val * (u.val * x + s - s) = x := fun x s ↦ by
    rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
  simp only [addDiffCount_eq_card_filter_sub]
  refine _root_.Finset.card_bij (fun p _ ↦ (u⁻¹.val * (p.1 - s₁), u⁻¹.val * (p.2 - s₂))) ?_ ?_ ?_
  · rintro ⟨x', y'⟩ hp; rw [mem_filter, mem_product] at hp ⊢
    rcases mem_image.mp hp.1.1 with ⟨x, hx, rfl⟩; rcases mem_image.mp hp.1.2 with ⟨y, hy, rfl⟩
    rw [hfwd x s₁, hfwd y s₂]; refine ⟨⟨hx, hy⟩, ?_⟩
    have hdiff : u.val * (x - y) = d - (s₁ - s₂) := by rw [← hp.2]; ring
    rw [← hdiff, ← mul_assoc, Units.inv_mul, one_mul]
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    exact Prod.ext (by simpa [hinv] using congrArg (fun z ↦ u.val * z + s₁) (congrArg Prod.fst heq))
      (by simpa [hinv] using congrArg (fun z ↦ u.val * z + s₂) (congrArg Prod.snd heq))
  · rintro ⟨x, y⟩ hp; rw [mem_filter, mem_product] at hp
    refine ⟨(u.val * x + s₁, u.val * y + s₂), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩, ?_⟩,
      Prod.ext (hfwd x s₁) (hfwd y s₂)⟩
    have hmul : u.val * (x - y) = d - (s₁ - s₂) := by rw [hp.2, ← mul_assoc, Units.mul_inv, one_mul]
    calc u.val * x + s₁ - (u.val * y + s₂) = u.val * (x - y) + (s₁ - s₂) := by ring
      _ = d := by rw [hmul, sub_add_cancel]

private def unitAffineEquiv {v : ℕ} (u : (ZMod v)ˣ) (s : ZMod v) : ZMod v ≃ ZMod v where
  toFun d := u⁻¹.val * (d - s)
  invFun e := u.val * e + s
  left_inv d := by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  right_inv e := by dsimp; rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]

section

variable {v : ℕ} {A B A' B' : Finset (ZMod v)}

/-- For cyclically equivalent pairs `(A, B)` and `(A', B')`, `addDiffCount A' B'` agrees with
`addDiffCount A B ∘ e` for a bijection `e : ZMod v ≃ ZMod v`. -/
theorem AreEquivalentCyclicLegP.exists_equiv_addDiffCount_eq
    (h : AreEquivalentCyclicLegP A B A' B') :
    ∃ e : ZMod v ≃ ZMod v, ∀ d : ZMod v, addDiffCount A' B' d = addDiffCount A B (e d) := by
  rcases h with ⟨u, s₁, s₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨unitAffineEquiv u (s₁ - s₂), fun d ↦ addDiffCount_image_unitMul_add A B u s₁ s₂ d⟩
  · refine ⟨(unitAffineEquiv u (s₁ - s₂)).trans (Equiv.neg (ZMod v)), fun d ↦ ?_⟩
    rw [addDiffCount_image_unitMul_add, ← addDiffCount_neg_comm]; rfl

private lemma multiset_map_equiv {α β : Type*} [Fintype α] (e : α ≃ α) (f : α → β) :
    (univ : Finset α).val.map (fun x ↦ f (e x)) = (univ : Finset α).val.map f := by
  have hval := congrArg _root_.Finset.val
    (show (univ : Finset α).map e.toEmbedding = univ by ext x; simp)
  simp only [map_val, Equiv.toEmbedding_apply] at hval
  calc (univ : Finset α).val.map (fun x ↦ f (e x))
      = ((univ : Finset α).val.map e).map f := (Multiset.map_map f e (univ : Finset α).val).symm
    _ = (univ : Finset α).val.map f := by rw [hval]

/-- Cross-correlation multiset invariance under cyclic Legendre-pair equivalence. -/
theorem AreEquivalentCyclicLegP.map_addDiffCount_eq [NeZero v]
    (h : AreEquivalentCyclicLegP A B A' B') :
    (univ : Finset (ZMod v)).val.map (addDiffCount A' B') =
      (univ : Finset (ZMod v)).val.map (addDiffCount A B) := by
  obtain ⟨e, he⟩ := h.exists_equiv_addDiffCount_eq
  rw [show addDiffCount A' B' = fun d ↦ addDiffCount A B (e d) from funext he]
  exact multiset_map_equiv e (addDiffCount A B)

/-- Every power sum `∑ d : ZMod v, (addDiffCount A B d) ^ p` is invariant under cyclic
equivalence. -/
theorem AreEquivalentCyclicLegP.sum_addDiffCount_pow_eq [NeZero v]
    (h : AreEquivalentCyclicLegP A B A' B') (p : ℕ) :
    ∑ d : ZMod v, (addDiffCount A' B' d) ^ p = ∑ d : ZMod v, (addDiffCount A B d) ^ p := by
  have hm := congrArg (fun m : Multiset ℕ ↦ (m.map (· ^ p)).sum) h.map_addDiffCount_eq
  rw [_root_.Finset.sum_eq_multiset_sum, _root_.Finset.sum_eq_multiset_sum]
  simpa [Multiset.map_map] using hm

/-- Lower-bound (minimum) invariance for cross-correlation under cyclic equivalence. -/
theorem AreEquivalentCyclicLegP.forall_le_addDiffCount_iff (h : AreEquivalentCyclicLegP A B A' B')
    (m : ℕ) :
    (∀ d : ZMod v, m ≤ addDiffCount A B d) ↔ (∀ d : ZMod v, m ≤ addDiffCount A' B' d) := by
  obtain ⟨e, he⟩ := h.exists_equiv_addDiffCount_eq
  exact ⟨fun hA d ↦ by rw [he d]; exact hA (e d), fun hA' d ↦ by
    have hd := hA' (e.symm d); rwa [he (e.symm d), e.apply_symm_apply] at hd⟩

/-- Upper-bound (maximum) invariance for cross-correlation under cyclic equivalence. -/
theorem AreEquivalentCyclicLegP.forall_addDiffCount_le_iff (h : AreEquivalentCyclicLegP A B A' B')
    (M : ℕ) :
    (∀ d : ZMod v, addDiffCount A B d ≤ M) ↔ (∀ d : ZMod v, addDiffCount A' B' d ≤ M) := by
  obtain ⟨e, he⟩ := h.exists_equiv_addDiffCount_eq
  exact ⟨fun hA d ↦ by rw [he d]; exact hA (e d), fun hA' d ↦ by
    have hd := hA' (e.symm d); rwa [he (e.symm d), e.apply_symm_apply] at hd⟩

/-- Unordered pair of auto-difference multisets restricted to any unit-invariant subset
`S : Finset (ZMod v)` is invariant under cyclic equivalence. -/
theorem AreEquivalentCyclicLegP.sym2_map_addDiffCount_self_eq
    (h : AreEquivalentCyclicLegP A B A' B')
    (S : Finset (ZMod v)) (hS : ∀ u : (ZMod v)ˣ, S.image (fun d ↦ u.val * d) = S) :
    s(S.val.map (addDiffCount A' A'), S.val.map (addDiffCount B' B')) =
      s(S.val.map (addDiffCount A A), S.val.map (addDiffCount B B)) := by
  have hsingle : ∀ (X : Finset (ZMod v)) (u : (ZMod v)ˣ) (s : ZMod v),
      S.val.map (addDiffCount (X.image fun x ↦ u.val * x + s) (X.image fun x ↦ u.val * x + s)) =
        S.val.map (addDiffCount X X) := fun X u s ↦ by
    have hnodup : (S.image fun d ↦ u⁻¹.val * d).val = S.val.map (fun d ↦ u⁻¹.val * d) :=
      _root_.Finset.image_val_of_injOn (H := fun _ _ _ _ hab ↦ by
        simpa [← mul_assoc] using congrArg (u.val * ·) hab)
    calc S.val.map (addDiffCount (X.image fun x ↦ u.val * x + s) (X.image fun x ↦ u.val * x + s))
        = (S.val.map (fun d ↦ u⁻¹.val * d)).map (addDiffCount X X) := by
          rw [Multiset.map_map]; congr 1; ext d
          rw [Function.comp_apply, addDiffCount_image_unitMul_add, sub_self, sub_zero]
      _ = S.val.map (addDiffCount X X) := by rw [← hnodup, congrArg _root_.Finset.val (hS u⁻¹)]
  rcases h with ⟨u, s₁, s₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [hsingle A u s₁, hsingle B u s₂]
  · rw [hsingle B u s₁, hsingle A u s₂, Sym2.eq_swap]

end

/-- Every additive subgroup `H : AddSubgroup (ZMod v)` is closed under multiplication by units of
`ZMod v`. -/
theorem unitMul_image_addSubgroup_eq {v : ℕ} [NeZero v] (H : AddSubgroup (ZMod v))
    [DecidablePred (· ∈ H)] (u : (ZMod v)ˣ) :
    (univ.filter (· ∈ H)).image (fun d ↦ u.val * d) = univ.filter (· ∈ H) := by
  have hmem_mul : ∀ (z : ZMod v) {d : ZMod v}, d ∈ H → z * d ∈ H := fun z d hd ↦ by
    rw [← _root_.ZMod.natCast_zmod_val z, ← nsmul_eq_mul]; exact H.nsmul_mem hd z.val
  ext y; rw [mem_image]
  refine ⟨fun ⟨d, hd, hdy⟩ ↦ hdy ▸ mem_filter.mpr ⟨mem_univ _, hmem_mul u.val (mem_filter.mp hd).2⟩,
    fun hy ↦ ⟨u⁻¹.val * y, mem_filter.mpr ⟨mem_univ _, hmem_mul u⁻¹.val (mem_filter.mp hy).2⟩,
      by rw [← mul_assoc, Units.mul_inv, one_mul]⟩⟩

/-- Unordered pair of `H`-restricted auto-difference multisets is invariant under cyclic
equivalence for any subgroup `H : AddSubgroup (ZMod v)`. -/
theorem AreEquivalentCyclicLegP.sym2_map_addDiffCount_addSubgroup_eq {v : ℕ} [NeZero v]
    {A B A' B' : Finset (ZMod v)} (h : AreEquivalentCyclicLegP A B A' B')
    (H : AddSubgroup (ZMod v)) [DecidablePred (· ∈ H)] :
    s((univ.filter (· ∈ H)).val.map (addDiffCount A' A'),
        (univ.filter (· ∈ H)).val.map (addDiffCount B' B')) =
      s((univ.filter (· ∈ H)).val.map (addDiffCount A A),
        (univ.filter (· ∈ H)).val.map (addDiffCount B B)) :=
  h.sym2_map_addDiffCount_self_eq (univ.filter (· ∈ H)) (unitMul_image_addSubgroup_eq H)

private lemma unitMul_three_torsion {v : ℕ} {d₀ : ZMod v} (h3 : 3 * d₀ = 0) (hd0 : d₀ ≠ 0)
    (u : (ZMod v)ˣ) : u.val * d₀ = d₀ ∨ u.val * d₀ = -d₀ := by
  cases v with
  | zero => exact absurd ((fun (d : ℤ) (hd : 3 * d = 0) ↦ show d = 0 by omega) d₀ h3) hd0
  | succ m =>
    have hne : u.val * d₀ ≠ 0 := fun hzero ↦ hd0 (by
      have h1 : d₀ = u⁻¹.val * (u.val * d₀) := by simp [← mul_assoc]
      rwa [hzero, mul_zero] at h1)
    let k : ℕ := u.val.val
    have hmul : u.val * d₀ = ((k % 3 : ℕ) : ZMod (m + 1)) * d₀ := by
      calc u.val * d₀ = (k : ZMod (m + 1)) * d₀ := by rw [_root_.ZMod.natCast_zmod_val]
        _ = ((3 * (k / 3) + k % 3 : ℕ) : ZMod (m + 1)) * d₀ := by rw [Nat.div_add_mod k 3]
        _ = ((k / 3 : ℕ) : ZMod (m + 1)) * (3 * d₀) + ((k % 3 : ℕ) : ZMod (m + 1)) * d₀ := by
            push_cast; ring
        _ = ((k % 3 : ℕ) : ZMod (m + 1)) * d₀ := by rw [h3, mul_zero, zero_add]
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact absurd (by simpa [h0] using hmul) hne
    · exact Or.inl (by simpa [h1] using hmul)
    · right; rw [hmul, h2]
      calc ((2 : ℕ) : ZMod (m + 1)) * d₀ = 3 * d₀ - d₀ := by push_cast; ring
        _ = -d₀ := by rw [h3, zero_sub]

/-- Order-3 invariant: if `d₀ : ZMod v` satisfies `3 * d₀ = 0` and `d₀ ≠ 0`, then the unordered
pair `{addDiffCount A A d₀, addDiffCount B B d₀}` is invariant under cyclic equivalence. -/
theorem AreEquivalentCyclicLegP.sym2_addDiffCount_self_eq_of_three_nsmul_eq_zero {v : ℕ}
    {A B A' B' : Finset (ZMod v)} (h : AreEquivalentCyclicLegP A B A' B') {d₀ : ZMod v}
    (h3 : 3 * d₀ = 0) (hd0 : d₀ ≠ 0) :
    s(addDiffCount A' A' d₀, addDiffCount B' B' d₀) =
      s(addDiffCount A A d₀, addDiffCount B B d₀) := by
  have hsingle : ∀ (X : Finset (ZMod v)) (u : (ZMod v)ˣ) (s : ZMod v),
      addDiffCount (X.image fun x ↦ u.val * x + s) (X.image fun x ↦ u.val * x + s) d₀ =
        addDiffCount X X d₀ := fun X u s ↦ by
    rw [addDiffCount_image_unitMul_add, sub_self, sub_zero]
    rcases unitMul_three_torsion h3 hd0 u⁻¹ with hpos | hneg
    · rw [hpos]
    · rw [hneg, addDiffCount_neg]
  rcases h with ⟨u, s₁, s₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [hsingle A u s₁, hsingle B u s₂]
  · rw [hsingle B u s₁, hsingle A u s₂, Sym2.eq_swap]

/-- When `3 ∣ v` (`[NeZero v]`), the unordered pair of auto-differences at `((v / 3 : ℕ) : ZMod v)`
is invariant under cyclic equivalence. -/
theorem AreEquivalentCyclicLegP.sym2_addDiffCount_self_div_three {v : ℕ} [NeZero v]
    {A B A' B' : Finset (ZMod v)} (h : AreEquivalentCyclicLegP A B A' B') (h3 : 3 ∣ v) :
    s(addDiffCount A' A' ((v / 3 : ℕ) : ZMod v), addDiffCount B' B' ((v / 3 : ℕ) : ZMod v)) =
      s(addDiffCount A A ((v / 3 : ℕ) : ZMod v), addDiffCount B B ((v / 3 : ℕ) : ZMod v)) := by
  have hmul : 3 * ((v / 3 : ℕ) : ZMod v) = 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' h3, _root_.ZMod.natCast_self]
  have hne : ((v / 3 : ℕ) : ZMod v) ≠ 0 := fun hzero ↦ by
    have hdvd : v ∣ v / 3 := (_root_.ZMod.natCast_eq_zero_iff (v / 3) v).mp hzero
    have : 3 * (v / 3) = v := Nat.mul_div_cancel' h3
    have hpos : 0 < v := NeZero.pos v
    have hle : v ≤ v / 3 := Nat.le_of_dvd (by omega) hdvd; omega
  exact h.sym2_addDiffCount_self_eq_of_three_nsmul_eq_zero hmul hne

private noncomputable def affineQuotEquiv {v : ℕ} (H : AddSubgroup (ZMod v)) (c : (ZMod v)ˣ)
    (t : ZMod v) : (ZMod v) ⧸ H ≃ (ZMod v) ⧸ H :=
  let e : ZMod v ≃ ZMod v := (unitAffineEquiv c t).symm
  have hmem_mul : ∀ (z : ZMod v) {d : ZMod v}, d ∈ H → z * d ∈ H := fun z d hd ↦ by
    cases v with
    | zero => exact H.zsmul_mem hd z
    | succ m => rw [← _root_.ZMod.natCast_zmod_val z, ← nsmul_eq_mul]; exact H.nsmul_mem hd z.val
  have hrel : ∀ x y : ZMod v,
      (QuotientAddGroup.leftRel H).r x y ↔ (QuotientAddGroup.leftRel H).r (e x) (e y) := by
    intro x y; rw [QuotientAddGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
    rw [show -x + y = y - x by abel, show -(e x) + e y = c.val * (y - x) by
      change -(c.val * x + t) + (c.val * y + t) = _; ring]
    exact ⟨fun hxy ↦ hmem_mul c.val hxy,
      fun hxy ↦ by simpa [← mul_assoc] using hmem_mul c⁻¹.val hxy⟩
  { toFun := Quotient.map' e fun _ _ h ↦ (hrel _ _).mp h
    invFun := Quotient.map' e.symm fun a b h ↦
      (hrel (e.symm a) (e.symm b)).mpr (by rwa [e.apply_symm_apply, e.apply_symm_apply])
    left_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by simp [Quotient.map'_mk'']
    right_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by simp [Quotient.map'_mk''] }

/-- Coset-restricted cross-difference multiset invariance: for any subgroup
`H : AddSubgroup (ZMod v)`, the multiset over cosets `C : (ZMod v) ⧸ H` of
`{addDiffCount A B d | d ∈ C}` is invariant under cyclic equivalence. -/
theorem AreEquivalentCyclicLegP.coset_map_addDiffCount_eq {v : ℕ} [NeZero v]
    (H : AddSubgroup (ZMod v)) [DecidablePred (· ∈ H)] {A B A' B' : Finset (ZMod v)}
    (h : AreEquivalentCyclicLegP A B A' B') :
    (univ : Finset ((ZMod v) ⧸ H)).val.map
        (fun C ↦ (univ.filter fun d : ZMod v ↦ (d : (ZMod v) ⧸ H) = C).val.map
          (addDiffCount A' B')) =
      (univ : Finset ((ZMod v) ⧸ H)).val.map
        (fun C ↦ (univ.filter fun d : ZMod v ↦ (d : (ZMod v) ⧸ H) = C).val.map
          (addDiffCount A B)) := by
  classical
  have hcomm_quot : ∀ (X Y : Finset (ZMod v)) (c : (ZMod v)ˣ) (t : ZMod v),
      (univ : Finset ((ZMod v) ⧸ H)).val.map (fun C ↦ (univ.filter fun d : ZMod v ↦
          (d : (ZMod v) ⧸ H) = C).val.map (fun d ↦ addDiffCount X Y (c.val * d + t))) =
        (univ : Finset ((ZMod v) ⧸ H)).val.map (fun C ↦ (univ.filter fun d : ZMod v ↦
          (d : (ZMod v) ⧸ H) = C).val.map (addDiffCount X Y)) := fun X Y c t ↦ by
    let e : ZMod v ≃ ZMod v := (unitAffineEquiv c t).symm
    let qEquiv := affineQuotEquiv H c t
    have hgen : ∀ C : (ZMod v) ⧸ H, (univ.filter fun d : ZMod v ↦
        (d : (ZMod v) ⧸ H) = C).val.map (fun d ↦ addDiffCount X Y (c.val * d + t)) =
        (univ.filter fun d : ZMod v ↦ (d : (ZMod v) ⧸ H) = qEquiv C).val.map
          (addDiffCount X Y) := fun C ↦ by
      have hfilt : (univ.filter fun d : ZMod v ↦ (d : (ZMod v) ⧸ H) = C).map e.toEmbedding =
          univ.filter fun d' : ZMod v ↦ (d' : (ZMod v) ⧸ H) = qEquiv C := by
        ext d'; simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
        refine ⟨fun ⟨d, hd, hdd⟩ ↦ ?_, fun hd' ↦ ⟨e.symm d', ?_, e.apply_symm_apply d'⟩⟩
        · have hq : ((e d : ZMod v) : (ZMod v) ⧸ H) = qEquiv (d : (ZMod v) ⧸ H) := rfl
          rw [← hdd, hq, hd]
        · apply qEquiv.injective
          have hq : qEquiv ((e.symm d' : ZMod v) : (ZMod v) ⧸ H) =
              ((e (e.symm d') : ZMod v) : (ZMod v) ⧸ H) := rfl
          rw [hq, e.apply_symm_apply, hd']
      have hval := congrArg _root_.Finset.val hfilt
      simp only [map_val, Equiv.toEmbedding_apply] at hval; rw [← hval, Multiset.map_map]; rfl
    rw [show (fun C ↦ (univ.filter fun d : ZMod v ↦ (d : (ZMod v) ⧸ H) = C).val.map
          (fun d ↦ addDiffCount X Y (c.val * d + t))) =
        fun C ↦ (univ.filter fun d : ZMod v ↦ (d : (ZMod v) ⧸ H) = qEquiv C).val.map
          (addDiffCount X Y) from funext hgen]
    exact multiset_map_equiv qEquiv
      (fun C ↦ (univ.filter fun d : ZMod v ↦ (d : (ZMod v) ⧸ H) = C).val.map (addDiffCount X Y))
  rcases h with ⟨u, s₁, s₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [show addDiffCount (A.image fun x ↦ u.val * x + s₁) (B.image fun y ↦ u.val * y + s₂) =
        fun d ↦ addDiffCount A B (u⁻¹.val * d + -(u⁻¹.val * (s₁ - s₂))) from
      funext fun d ↦ by rw [addDiffCount_image_unitMul_add]; congr 1; ring]
    exact hcomm_quot A B u⁻¹ (-(u⁻¹.val * (s₁ - s₂)))
  · rw [show addDiffCount (B.image fun x ↦ u.val * x + s₁) (A.image fun y ↦ u.val * y + s₂) =
        fun d ↦ addDiffCount A B ((-u⁻¹).val * d + u⁻¹.val * (s₁ - s₂)) from funext fun d ↦ by
      rw [addDiffCount_image_unitMul_add, ← addDiffCount_neg_comm]; congr 1; simp; ring]
    exact hcomm_quot A B (-u⁻¹) (u⁻¹.val * (s₁ - s₂))

/-- Coset-sum cross-difference invariance: for any subgroup `H : AddSubgroup (ZMod v)`, the
multiset of coset sums `∑ d : ZMod v with (d : (ZMod v) ⧸ H) = C, addDiffCount A B d` is invariant
under cyclic equivalence. -/
theorem AreEquivalentCyclicLegP.coset_sum_addDiffCount_eq {v : ℕ} [NeZero v]
    (H : AddSubgroup (ZMod v)) [DecidablePred (· ∈ H)] {A B A' B' : Finset (ZMod v)}
    (h : AreEquivalentCyclicLegP A B A' B') :
    (univ : Finset ((ZMod v) ⧸ H)).val.map
        (fun C ↦ ∑ d ∈ univ.filter fun d : ZMod v ↦ (d : (ZMod v) ⧸ H) = C,
          addDiffCount A' B' d) =
      (univ : Finset ((ZMod v) ⧸ H)).val.map
        (fun C ↦ ∑ d ∈ univ.filter fun d : ZMod v ↦ (d : (ZMod v) ⧸ H) = C,
          addDiffCount A B d) := by
  have hm := congrArg (Multiset.map Multiset.sum) (h.coset_map_addDiffCount_eq H)
  simpa [Multiset.map_map, _root_.Finset.sum_eq_multiset_sum] using hm

/-- Residue-count multiset of `X : Finset (ZMod v)` modulo a divisor `m ∣ v`. -/
@[expose]
def residueCounts (m : ℕ) [NeZero m] {v : ℕ} (hm : m ∣ v) (X : Finset (ZMod v)) : Multiset ℕ :=
  (univ : Finset (ZMod m)).val.map fun r ↦
    #(X.filter fun x ↦ _root_.ZMod.castHom hm (ZMod m) x = r)

lemma residueCounts_def (m : ℕ) [NeZero m] {v : ℕ} (hm : m ∣ v) (X : Finset (ZMod v)) :
    residueCounts m hm X =
      (univ : Finset (ZMod m)).val.map fun r ↦
        #(X.filter fun x ↦ _root_.ZMod.castHom hm (ZMod m) x = r) := rfl

/-- Unordered pair of residue-count multisets modulo any divisor `m ∣ v` (`[NeZero m]`) is
invariant under cyclic equivalence. -/
theorem AreEquivalentCyclicLegP.sym2_residueCounts_eq {v m : ℕ} [NeZero m] (hm : m ∣ v)
    {A B A' B' : Finset (ZMod v)} (h : AreEquivalentCyclicLegP A B A' B') :
    s(residueCounts m hm A', residueCounts m hm B') =
      s(residueCounts m hm A, residueCounts m hm B) := by
  let π : ZMod v →+* ZMod m := _root_.ZMod.castHom hm (ZMod m)
  have hsingle : ∀ (X : Finset (ZMod v)) (u : (ZMod v)ˣ) (s : ZMod v),
      residueCounts m hm (X.image fun x ↦ u.val * x + s) = residueCounts m hm X := by
    intro X u s; let um : (ZMod m)ˣ := Units.map π.toMonoidHom u
    let em : ZMod m ≃ ZMod m := unitAffineEquiv um (π s)
    have hcnt : ∀ r : ZMod m, #((X.image fun x ↦ u.val * x + s).filter fun y ↦ π y = r) =
        #(X.filter fun x ↦ π x = em r) := fun r ↦ by
      rw [filter_image, card_image_of_injOn (fun x₁ _ x₂ _ hx ↦ unitMul_add_injective u s hx)]
      refine congrArg _root_.Finset.card (ext fun x ↦ ?_)
      simp only [mem_filter, map_add, map_mul]
      refine and_congr_right fun _ ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hmul : um⁻¹.val * (um.val * π x + π s - π s) = π x := by
          rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
        rw [← hmul]; change um⁻¹.val * (π u.val * π x + π s - π s) = _; rw [hx]; rfl
      · change um.val * π x + π s = r; rw [hx]; dsimp [em, unitAffineEquiv]
        rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
    simp only [residueCounts_def]
    rw [show (fun r ↦ #((X.image fun x ↦ u.val * x + s).filter fun y ↦ π y = r)) =
        fun r ↦ #(X.filter fun x ↦ π x = em r) from funext hcnt]
    exact multiset_map_equiv em (fun r ↦ #(X.filter fun x ↦ π x = r))
  rcases h with ⟨u, s₁, s₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [hsingle A u s₁, hsingle B u s₂]
  · rw [hsingle B u s₁, hsingle A u s₂, Sym2.eq_swap]

end Finset

end

/-! ### 4. Kronecker-substitution difference-count engine on `ZMod n` -/

section

namespace Finset

section

variable {n B : ℕ}

/-- Forward Kronecker integer encoding `∑ a ∈ S, B ^ a.val` of a subset `S ⊆ ZMod n`. -/
@[expose]
def kroneckerPolyPos (n B : ℕ) (S : Finset (ZMod n)) : ℕ := ∑ a ∈ S, B ^ a.val

lemma kroneckerPolyPos_def (n B : ℕ) (S : Finset (ZMod n)) :
    kroneckerPolyPos n B S = ∑ a ∈ S, B ^ a.val := rfl

@[simp] lemma kroneckerPolyPos_empty (n B : ℕ) : kroneckerPolyPos n B ∅ = 0 := by
  simp [kroneckerPolyPos_def]

/-- Reversed Kronecker integer encoding `∑ b ∈ S, B ^ (n - 1 - b.val)` of a subset
`S ⊆ ZMod n`. -/
@[expose]
def kroneckerPolyRev (n B : ℕ) (S : Finset (ZMod n)) : ℕ := ∑ b ∈ S, B ^ (n - 1 - b.val)

lemma kroneckerPolyRev_def (n B : ℕ) (S : Finset (ZMod n)) :
    kroneckerPolyRev n B S = ∑ b ∈ S, B ^ (n - 1 - b.val) := rfl

@[simp] lemma kroneckerPolyRev_empty (n B : ℕ) : kroneckerPolyRev n B ∅ = 0 := by
  simp [kroneckerPolyRev_def]

/-- Extracts `m` base-`B` digits (least-significant first) of `x : ℕ`. -/
@[expose]
def kroneckerDigits (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, x => (x % B) :: kroneckerDigits B m (x / B)

@[simp] lemma kroneckerDigits_zero (B x : ℕ) : kroneckerDigits B 0 x = [] := rfl

lemma kroneckerDigits_succ (B m x : ℕ) :
    kroneckerDigits B (m + 1) x = (x % B) :: kroneckerDigits B m (x / B) := rfl

@[simp] lemma kroneckerDigits_length (B m x : ℕ) : (kroneckerDigits B m x).length = m := by
  induction m generalizing x with | zero => rfl | succ m ih => simp [kroneckerDigits_succ, ih]

/-- Base-`B` digit extraction recovers every coefficient `c k < B` from
`∑ i ∈ Finset.range m, c i * B ^ i`. -/
theorem kroneckerDigits_getD_sum {m : ℕ} (c : ℕ → ℕ) (hc : ∀ k < m, c k < B)
    {k : ℕ} (hk : k < m) :
    (kroneckerDigits B m (∑ i ∈ range m, c i * B ^ i)).getD k 0 = c k := by
  induction m generalizing c k with
  | zero => omega
  | succ m ih =>
    have hsplit : ∑ i ∈ range (m + 1), c i * B ^ i =
        c 0 + B * ∑ i ∈ range m, c (i + 1) * B ^ i := by
      rw [sum_range_succ', pow_zero, mul_one, add_comm]; congr 1; rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']; ring
    have hc0 := hc 0 (Nat.zero_lt_succ m); have hB := lt_of_le_of_lt (Nat.zero_le _) hc0
    have hmod : (c 0 + B * ∑ i ∈ range m, c (i + 1) * B ^ i) % B = c 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
    have hdiv : (c 0 + B * ∑ i ∈ range m, c (i + 1) * B ^ i) / B =
        ∑ i ∈ range m, c (i + 1) * B ^ i := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc0, zero_add]
    rw [kroneckerDigits_succ, hsplit, hmod, hdiv]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.getD_cons_succ]
      exact ih (fun i ↦ c (i + 1)) (fun i hi ↦ hc (i + 1) (Nat.succ_lt_succ hi))
        (Nat.lt_of_succ_lt_succ hk)

variable [NeZero n] {A B_set : Finset (ZMod n)}

/-- Expands `kroneckerPolyPos n B A * kroneckerPolyRev n B B_set` as a base-`B` polynomial of
length `2 * n` whose coefficients count pairs with `p.1.val + (n - 1 - p.2.val) = k`. -/
theorem kroneckerPolyPos_mul_kroneckerPolyRev_eq_sum (A B_set : Finset (ZMod n)) :
    kroneckerPolyPos n B A * kroneckerPolyRev n B B_set =
      ∑ k ∈ range (2 * n),
        #((A ×ˢ B_set).filter fun p ↦ p.1.val + (n - 1 - p.2.val) = k) * B ^ k := by
  have hprod : kroneckerPolyPos n B A * kroneckerPolyRev n B B_set =
      ∑ p ∈ A ×ˢ B_set, B ^ (p.1.val + (n - 1 - p.2.val)) := by
    rw [kroneckerPolyPos_def, kroneckerPolyRev_def, sum_mul, sum_product]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]; exact sum_congr rfl fun b _ ↦ (pow_add B a.val (n - 1 - b.val)).symm
  have hmaps : ∀ p ∈ (A ×ˢ B_set : Finset (ZMod n × ZMod n)),
      p.1.val + (n - 1 - p.2.val) ∈ range (2 * n) := fun p _ ↦ by
    rw [mem_range]; have h1 := _root_.ZMod.val_lt p.1; have hn := NeZero.pos n; omega
  rw [hprod, ← _root_.Finset.sum_fiberwise_of_maps_to hmaps
    (fun p : ZMod n × ZMod n ↦ B ^ (p.1.val + (n - 1 - p.2.val)))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_congr rfl (fun p hp ↦ by rw [(mem_filter.mp hp).2]), sum_const, smul_eq_mul]

/-- The shifted-difference multiplicity `#((A ×ˢ B_set).filter ...)` is bounded above by `#A`. -/
theorem card_filter_val_add_sub_le_left (A B_set : Finset (ZMod n)) (k : ℕ) :
    #((A ×ˢ B_set).filter fun p ↦ p.1.val + (n - 1 - p.2.val) = k) ≤ #A := by
  refine card_le_card_of_injOn Prod.fst (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1) ?_
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂); simp only [mem_coe, mem_filter] at h₁ h₂
  have : a₁.val + (n - 1 - b₁.val) = k := h₁.2; have : a₁.val + (n - 1 - b₂.val) = k := h₂.2
  have hb₁ := _root_.ZMod.val_lt b₁; have hb₂ := _root_.ZMod.val_lt b₂
  have hb : b₁.val = b₂.val := by omega
  exact Prod.ext rfl (_root_.ZMod.val_injective n hb)

/-- The shifted-difference multiplicity `#((A ×ˢ B_set).filter ...)` is bounded above by
`#B_set`. -/
theorem card_filter_val_add_sub_le_right (A B_set : Finset (ZMod n)) (k : ℕ) :
    #((A ×ˢ B_set).filter fun p ↦ p.1.val + (n - 1 - p.2.val) = k) ≤ #B_set := by
  refine card_le_card_of_injOn Prod.snd (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).2) ?_
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : b₁ = b₂); simp only [mem_coe, mem_filter] at h₁ h₂
  have : a₁.val + (n - 1 - b₁.val) = k := h₁.2; have : a₂.val + (n - 1 - b₁.val) = k := h₂.2
  have ha : a₁.val = a₂.val := by omega
  exact Prod.ext (_root_.ZMod.val_injective n ha) rfl

private lemma zmod_sub_eq_iff_val (a b d : ZMod n) :
    a - b = d ↔ (d = 0 ∧ a.val + (n - 1 - b.val) = n - 1) ∨
      (d ≠ 0 ∧ (a.val + (n - 1 - b.val) = d.val - 1 ∨
        a.val + (n - 1 - b.val) = n - 1 + d.val)) := by
  have ha := _root_.ZMod.val_lt a; have hb := _root_.ZMod.val_lt b
  have hd := _root_.ZMod.val_lt d
  have hn := NeZero.pos n
  by_cases hd0 : d = 0
  · subst hd0; simp only [sub_eq_zero, _root_.ZMod.val_zero, ne_eq, not_true_eq_false, false_and,
      or_false, true_and]
    exact ⟨fun h ↦ by subst h; omega, fun h ↦ _root_.ZMod.val_injective n (by omega)⟩
  · have hdval : 0 < d.val := Nat.pos_of_ne_zero fun h ↦
      hd0 (_root_.ZMod.val_injective n (by simpa using h))
    simp only [hd0, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rw [show a - b = d ↔ (a.val : ZMod n) - (b.val : ZMod n) = (d.val : ZMod n) by
      rw [_root_.ZMod.natCast_zmod_val, _root_.ZMod.natCast_zmod_val,
        _root_.ZMod.natCast_zmod_val]]; constructor
    · intro hsub; by_cases hba : b.val ≤ a.val
      · right; have hval := congrArg _root_.ZMod.val (show ((a.val - b.val : ℕ) : ZMod n) =
          (d.val : ZMod n) by push_cast [hba]; exact hsub)
        rw [_root_.ZMod.val_natCast_of_lt (by omega), _root_.ZMod.val_natCast_of_lt hd] at hval
        omega
      · left; have hle : b.val ≤ n + a.val := by omega
        have heq : ((n + a.val - b.val : ℕ) : ZMod n) = (d.val : ZMod n) := by
          rw [show ((n + a.val - b.val : ℕ) : ZMod n) = (a.val : ZMod n) - (b.val : ZMod n) by
            push_cast [hle]; simp, hsub]
        have hval := congrArg _root_.ZMod.val heq
        rw [_root_.ZMod.val_natCast_of_lt (by omega), _root_.ZMod.val_natCast_of_lt hd] at hval
        omega
    · rintro (h | h)
      · have hle : b.val ≤ n + a.val := by omega
        rw [show (a.val : ZMod n) - (b.val : ZMod n) = ((n + a.val - b.val : ℕ) : ZMod n) by
          push_cast [hle]; simp, show n + a.val - b.val = d.val by omega]
      · have hba : b.val ≤ a.val := by omega
        rw [show (a.val : ZMod n) - (b.val : ZMod n) = ((a.val - b.val : ℕ) : ZMod n) by
          push_cast [hba]; rfl, show a.val - b.val = d.val by omega]

/-- Kronecker-substitution evaluation of `Finset.addDiffCount A B_set d` on `ZMod n` whenever
`∀ k < 2 * n, #((A ×ˢ B_set).filter fun p ↦ p.1.val + (n - 1 - p.2.val) = k) < B`. -/
theorem addDiffCount_zmod_eq_kronecker_of_forall_lt
    (hc : ∀ k < 2 * n, #((A ×ˢ B_set).filter fun p ↦ p.1.val + (n - 1 - p.2.val) = k) < B)
    (d : ZMod n) :
    addDiffCount A B_set d =
      let digits := kroneckerDigits B (2 * n) (kroneckerPolyPos n B A * kroneckerPolyRev n B B_set)
      if d = 0 then digits.getD (n - 1) 0
      else digits.getD (d.val - 1) 0 + digits.getD (n - 1 + d.val) 0 := by
  dsimp only
  set digits := kroneckerDigits B (2 * n) (kroneckerPolyPos n B A * kroneckerPolyRev n B B_set)
  let c : ℕ → ℕ := fun k ↦ #((A ×ˢ B_set).filter fun p ↦ p.1.val + (n - 1 - p.2.val) = k)
  have hdigit : ∀ k < 2 * n, digits.getD k 0 = c k := fun k hk ↦ by
    rw [show digits = kroneckerDigits B (2 * n) (∑ i ∈ range (2 * n), c i * B ^ i) from by
      rw [← kroneckerPolyPos_mul_kroneckerPolyRev_eq_sum]]
    exact kroneckerDigits_getD_sum c hc hk
  have hn := NeZero.pos n; have hd := _root_.ZMod.val_lt d
  rw [addDiffCount_eq_card_filter_sub]; by_cases hd0 : d = 0
  · rw [ite_eq_left hd0, hdigit (n - 1) (by omega)]; congr 1; ext ⟨a, b⟩
    simp only [mem_filter, mem_product, and_congr_right_iff]
    intro _; rw [zmod_sub_eq_iff_val]; simp [hd0]
  · rw [ite_eq_right hd0, hdigit (d.val - 1) (by omega), hdigit (n - 1 + d.val) (by omega)]
    have hdval : 0 < d.val := Nat.pos_of_ne_zero fun h ↦
      hd0 (_root_.ZMod.val_injective n (by simpa using h))
    have hdisj : Disjoint
        ((A ×ˢ B_set).filter fun p ↦ p.1.val + (n - 1 - p.2.val) = d.val - 1)
        ((A ×ˢ B_set).filter fun p ↦ p.1.val + (n - 1 - p.2.val) = n - 1 + d.val) := by
      rw [disjoint_left]; intro p hp1 hp2; rw [mem_filter] at hp1 hp2; omega
    rw [← card_union_of_disjoint hdisj]; congr 1; ext ⟨a, b⟩
    simp only [mem_union, mem_filter, mem_product]
    rw [zmod_sub_eq_iff_val]; simp only [hd0, false_and, false_or, ne_eq, not_false_eq_true,
      true_and]; tauto

/-- **Kronecker-substitution difference-count theorem** on `ZMod n`: when `#A < B`,
`Finset.addDiffCount A B_set d` is read off from the base-`B` digits of
`kroneckerPolyPos n B A * kroneckerPolyRev n B B_set`. -/
theorem addDiffCount_zmod_eq_kronecker (hB : #A < B) (d : ZMod n) :
    addDiffCount A B_set d =
      let digits := kroneckerDigits B (2 * n) (kroneckerPolyPos n B A * kroneckerPolyRev n B B_set)
      if d = 0 then digits.getD (n - 1) 0
      else digits.getD (d.val - 1) 0 + digits.getD (n - 1 + d.val) 0 :=
  addDiffCount_zmod_eq_kronecker_of_forall_lt
    (fun k _ ↦ lt_of_le_of_lt (card_filter_val_add_sub_le_left A B_set k) hB) d

/-- Kronecker-substitution evaluation of `Finset.addDiffCount A B_set 0` when `#A < B`. -/
theorem addDiffCount_zmod_zero_eq_kronecker (hB : #A < B) :
    addDiffCount A B_set 0 =
      (kroneckerDigits B (2 * n) (kroneckerPolyPos n B A * kroneckerPolyRev n B B_set)).getD
        (n - 1) 0 := by simpa using addDiffCount_zmod_eq_kronecker hB 0

/-- Kronecker-substitution evaluation of `Finset.addDiffCount A B_set d` for `d ≠ 0` when
`#A < B`. -/
theorem addDiffCount_zmod_ne_zero_eq_kronecker (hB : #A < B) {d : ZMod n} (hd : d ≠ 0) :
    addDiffCount A B_set d =
      (kroneckerDigits B (2 * n) (kroneckerPolyPos n B A * kroneckerPolyRev n B B_set)).getD
        (d.val - 1) 0 +
      (kroneckerDigits B (2 * n) (kroneckerPolyPos n B A * kroneckerPolyRev n B B_set)).getD
        (n - 1 + d.val) 0 := by simpa [hd] using addDiffCount_zmod_eq_kronecker hB d

/-- Kronecker-substitution evaluation of `Finset.addDiffCount A B_set d` when `#B_set < B`. -/
theorem addDiffCount_zmod_eq_kronecker_of_right_lt (hB : #B_set < B) (d : ZMod n) :
    addDiffCount A B_set d =
      let digits := kroneckerDigits B (2 * n) (kroneckerPolyPos n B A * kroneckerPolyRev n B B_set)
      if d = 0 then digits.getD (n - 1) 0
      else digits.getD (d.val - 1) 0 + digits.getD (n - 1 + d.val) 0 :=
  addDiffCount_zmod_eq_kronecker_of_forall_lt
    (fun k _ ↦ lt_of_le_of_lt (card_filter_val_add_sub_le_right A B_set k) hB) d

end

end Finset

end

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section

namespace Finset

/-- Positive witness: `paleySevenDiffSet = {1, 2, 4} ⊆ ZMod 7` is a skew subset of size `3`. -/
theorem isSkewDiffSubset_paleySevenDiffSet : IsSkewDiffSubset paleySevenDiffSet := by
  rw [isSkewDiffSubset_iff, paleySevenDiffSet_def]; decide

/-- Positive witness: `![paleySevenDiffSet, paleySevenDiffSet]` is a `(7; 3, 3; 2)`-difference
family in `ZMod 7`. -/
theorem isAddDifferenceFamily_paleySevenDiffSet :
    IsAddDifferenceFamily 7 ![3, 3] 2 ![paleySevenDiffSet, paleySevenDiffSet] := by
  rw [isAddDifferenceFamily_iff, _root_.ZMod.card 7, paleySevenDiffSet_def]
  refine ⟨rfl, fun i ↦ by fin_cases i <;> decide, fun d hd ↦ ?_⟩
  fin_cases d; · exact False.elim (hd rfl)
  all_goals simp only [_root_.Fin.sum_univ_two, _root_.Matrix.cons_val_zero,
    _root_.Matrix.cons_val_one]; decide

/-- Positive witness: `(paleySevenDiffSet, paleySevenDiffSet)` is a Legendre pair of length
`7`. -/
theorem isLegendrePair_paleySevenDiffSet :
    IsLegendrePair 7 paleySevenDiffSet paleySevenDiffSet := by
  rw [isLegendrePair_iff, _root_.ZMod.card 7, paleySevenDiffSet_def]
  refine ⟨rfl, by decide, by decide, by decide, fun d hd ↦ ?_⟩
  fin_cases d; · exact False.elim (hd rfl)
  all_goals decide

/-- Positive witness: there exists a cyclic Legendre pair of length `7`. -/
theorem existsCyclicLegendrePair_seven : ExistsCyclicLegendrePair 7 :=
  isLegendrePair_paleySevenDiffSet.existsCyclicLegendrePair

/-- Positive witness: the signed incidence matrix of `paleySevenDiffSet` is of skew type and
satisfies `A + Aᵀ = 2 • 1`. -/
theorem isSkewType_signedIncMatrix_paleySevenDiffSet :
    PaperLib.Matrix.IsSkewType (signedIncMatrix paleySevenDiffSet) ∧
      signedIncMatrix paleySevenDiffSet + (signedIncMatrix paleySevenDiffSet)ᵀ =
        (2 : ℤ) • (1 : _root_.Matrix (ZMod 7) (ZMod 7) ℤ) := by
  have hodd : Odd (Fintype.card (ZMod 7)) := by rw [_root_.ZMod.card 7]; decide
  have hcard : #paleySevenDiffSet = (Fintype.card (ZMod 7) - 1) / 2 := by
    rw [_root_.ZMod.card 7, card_paleySevenDiffSet]
  exact ⟨isSkewDiffSubset_paleySevenDiffSet.isSkewType_signedIncMatrix hodd hcard,
    isSkewDiffSubset_paleySevenDiffSet.signedIncMatrix_add_transpose hodd hcard⟩

/-- Joint `[Nontrivial]` witness realizing a skew subset, a Legendre pair, and a skew-type signed
incidence matrix over `ZMod 7`. -/
theorem exists_nontrivial_skewDiffSubset_legendrePair :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (_ : Nontrivial G)
      (A B : Finset G), IsSkewDiffSubset A ∧ IsLegendrePair (Fintype.card G) A B ∧
        PaperLib.Matrix.IsSkewType (signedIncMatrix A) :=
  ⟨ZMod 7, inferInstance, inferInstance, inferInstance, ⟨0, 1, by decide⟩,
    paleySevenDiffSet, paleySevenDiffSet, isSkewDiffSubset_paleySevenDiffSet,
    by simpa [_root_.ZMod.card 7] using isLegendrePair_paleySevenDiffSet,
    isSkewType_signedIncMatrix_paleySevenDiffSet.1⟩

/-- Negative witness: `{0, 1, 2} ⊆ ZMod 7` is not a skew subset. -/
theorem not_isSkewDiffSubset_zero_one_two_zmod_seven :
    ¬ IsSkewDiffSubset ({0, 1, 2} : Finset (ZMod 7)) := by rw [isSkewDiffSubset_iff]; decide

/-- Negative witness: `({0, 1, 2}, paleySevenDiffSet)` is not a Legendre pair of length `7`. -/
theorem not_isLegendrePair_zero_one_two_paleySevenDiffSet :
    ¬ IsLegendrePair 7 ({0, 1, 2} : Finset (ZMod 7)) paleySevenDiffSet := by
  rw [isLegendrePair_iff, _root_.ZMod.card 7, paleySevenDiffSet_def]; decide

/-- Negative witness: `![{0, 1, 2}, paleySevenDiffSet]` is not a `(7; 3, 3; 2)`-difference
family in `ZMod 7`. -/
theorem not_isAddDifferenceFamily_zero_one_two_paleySevenDiffSet :
    ¬ IsAddDifferenceFamily 7 ![3, 3] 2 ![({0, 1, 2} : Finset (ZMod 7)), paleySevenDiffSet] := by
  intro h; have h1 := h.sum_addDiffCount_eq (d := (1 : ZMod 7)) (by decide)
  rw [_root_.Fin.sum_univ_two, paleySevenDiffSet_def] at h1
  simp only [_root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one] at h1
  have hval : addDiffCount ({0, 1, 2} : Finset (ZMod 7)) {0, 1, 2} 1 +
      addDiffCount ({1, 2, 4} : Finset (ZMod 7)) {1, 2, 4} 1 = 3 := by decide
  rw [hval] at h1; omega

/-- Negative equivalence witness: `(paleySevenDiffSet, paleySevenDiffSet)` and
`(paleySevenDiffSet, paleySevenDiffSet.image (- ·))` are both Legendre pairs of length `7`, yet
not cyclically equivalent because their cross-correlation maxima differ (`3` vs `2`). -/
theorem not_areEquivalentCyclicLegP_paleySevenDiffSet_neg :
    IsLegendrePair 7 paleySevenDiffSet (paleySevenDiffSet.image (- ·)) ∧
      ¬ AreEquivalentCyclicLegP paleySevenDiffSet paleySevenDiffSet
        paleySevenDiffSet (paleySevenDiffSet.image (- ·)) := by
  have heq : paleySevenDiffSet.image (- ·) = ({3, 5, 6} : Finset (ZMod 7)) := by
    rw [paleySevenDiffSet_def]; decide
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [heq, isLegendrePair_iff, _root_.ZMod.card 7, paleySevenDiffSet_def]
    refine ⟨rfl, by decide, by decide, by decide, fun d hd ↦ ?_⟩
    fin_cases d; · exact False.elim (hd rfl)
    all_goals decide
  · have hmax := (h.forall_addDiffCount_le_iff 2).mpr (fun d ↦ by
      rw [heq, paleySevenDiffSet_def]; fin_cases d <;> decide)
    have h0 := hmax 0; rw [addDiffCount_self_zero, card_paleySevenDiffSet] at h0; omega

private theorem kronecker_paleySevenDiffSet_witness :
    addDiffCount paleySevenDiffSet paleySevenDiffSet 0 = 3 ∧
      addDiffCount paleySevenDiffSet paleySevenDiffSet 1 = 1 := by
  have hlt : #paleySevenDiffSet < 4 := by rw [card_paleySevenDiffSet]; decide
  have h0 := addDiffCount_zmod_zero_eq_kronecker (n := 7) (B := 4)
    (B_set := paleySevenDiffSet) hlt
  have h1 := addDiffCount_zmod_ne_zero_eq_kronecker (n := 7) (B := 4)
    (B_set := paleySevenDiffSet) hlt (d := (1 : ZMod 7)) (by decide)
  rw [paleySevenDiffSet_def] at h0 h1
  have h0' : (kroneckerDigits 4 (2 * 7)
      (kroneckerPolyPos 7 4 {1, 2, 4} * kroneckerPolyRev 7 4 {1, 2, 4})).getD (7 - 1) 0 = 3 := by
    decide
  have h1' : (kroneckerDigits 4 (2 * 7) (kroneckerPolyPos 7 4 {1, 2, 4} *
        kroneckerPolyRev 7 4 {1, 2, 4})).getD ((1 : ZMod 7).val - 1) 0 +
      (kroneckerDigits 4 (2 * 7) (kroneckerPolyPos 7 4 {1, 2, 4} *
        kroneckerPolyRev 7 4 {1, 2, 4})).getD (7 - 1 + (1 : ZMod 7).val) 0 = 1 := by decide
  exact ⟨h0.trans h0', h1.trans h1'⟩

end Finset

end

end PaperLib
