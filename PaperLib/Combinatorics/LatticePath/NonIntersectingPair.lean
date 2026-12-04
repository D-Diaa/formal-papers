module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Rat.Defs

import PaperLib.Combinatorics.LatticePath.BalancedPath
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Intersecting Pairs of East–North Lattice Paths

Binomial enumeration, integer-indexed binomial coefficients, `180°` path reversal, the
two-path Lindström–Gessel–Viennot determinant on
`PaperLib.CylindricPartition.LatticePath`, and the
Gessel–Goddard–Shur–Wilf–Yen (1996, Theorem 2) exact formulas for pairs of East–North lattice
paths meeting only at a shared start, only at a shared end, or only at both endpoints.

## Main declarations

- `Combinatorics.chooseZ`, `Combinatorics.chooseZ_def`, `Combinatorics.chooseZ_of_nonneg`,
  `Combinatorics.chooseZ_of_neg`, `Combinatorics.chooseZ_natCast`,
  `Combinatorics.chooseZ_eq_zero_of_gt`: integer-indexed binomial helper vanishing for negative
  or out-of-range indices.
- `Combinatorics.card_latticePath`, `Combinatorics.card_latticePath_of_le`,
  `Combinatorics.card_latticePath_eq_chooseZ`: exact binomial count of East–North lattice paths
  between arbitrary grid points `A, E : ℤ × ℤ`.
- `Combinatorics.rotatePath180Equiv`, `Combinatorics.rotatePath180Equiv_steps`,
  `Combinatorics.rotatePath180Equiv_symm_steps`, `Combinatorics.rotatePath180Equiv_vertex`,
  `Combinatorics.mem_rotatePath180Equiv_vertices`: `180°` path-reversal equivalence
  `LatticePath A E ≃ LatticePath (-E) (-A)`.
- `Combinatorics.disjointLatticePathPairs`, `Combinatorics.card_disjointLatticePathPairs_add`,
  `Combinatorics.card_latticePath_cross_le`, `Combinatorics.card_disjointLatticePathPairs_eq_sub`:
  the two-path Lindström–Gessel–Viennot determinant proved by a canonical first-intersection
  tail-swapping involution.
- `Combinatorics.outMeetingPairs`, `Combinatorics.outMeetingPairCount`,
  `Combinatorics.inMeetingPairs`, `Combinatorics.inMeetingPairCount`,
  `Combinatorics.endpointOnlyPairs`, `Combinatorics.endpointOnlyPairCount`,
  `Combinatorics.mul_outMeetingPairCount_eq`, `Combinatorics.dvd_mul_choose_outMeeting`,
  `Combinatorics.outMeetingPairCount_eq_rat`, `Combinatorics.mul_inMeetingPairCount_eq`,
  `Combinatorics.inMeetingPairCount_eq_rat`, `Combinatorics.mul_endpointOnlyPairCount_eq`,
  `Combinatorics.endpointOnlyPairCount_eq_rat`,
  `Combinatorics.endpointOnlyPairCount_eq_zero_of_edge`: exact enumeration of lattice-path pairs
  meeting only at a shared start, shared end, or both endpoints.
- `Combinatorics.outMeetingPairCount_origin_example`, `Combinatorics.inMeetingPairCount_example`,
  `Combinatorics.endpointOnlyPairCount_example`: concrete small-grid witnesses.
-/

public section

namespace Combinatorics

/-! ### Integer-Indexed Binomial Coefficient and General Lattice-Path Count -/

/-- Integer-indexed binomial coefficient returning `n.choose k.toNat` for `0 ≤ k` and `0` for
`k < 0`. -/
def chooseZ (n : ℕ) (k : ℤ) : ℕ := if 0 ≤ k then n.choose k.toNat else 0

/-- Definitional unfolding of `chooseZ`. -/
theorem chooseZ_def (n : ℕ) (k : ℤ) :
    chooseZ n k = if 0 ≤ k then n.choose k.toNat else 0 := by rfl

/-- For `0 ≤ k`, `chooseZ n k` equals `n.choose k.toNat`. -/
@[simp, grind =] theorem chooseZ_of_nonneg (n : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    chooseZ n k = n.choose k.toNat := by
  rw [chooseZ_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hk)]

/-- For `k < 0`, `chooseZ n k` vanishes. -/
@[simp, grind =] theorem chooseZ_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) :
    chooseZ n k = 0 := by
  rw [chooseZ_def, ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]

/-- On nonnegative integer casts, `chooseZ n (k : ℤ)` recovers `n.choose k`. -/
theorem chooseZ_natCast (n k : ℕ) : chooseZ n (k : ℤ) = n.choose k := by
  rw [chooseZ_of_nonneg n (Int.natCast_nonneg k), Int.toNat_natCast]

/-- When `(n : ℤ) < k`, `chooseZ n k` vanishes. -/
theorem chooseZ_eq_zero_of_gt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : chooseZ n k = 0 := by
  rw [chooseZ_of_nonneg n (by omega)]
  exact Nat.choose_eq_zero_of_lt (by omega)

private def translateToOriginEquiv {A E : ℤ × ℤ} (hx : A.1 ≤ E.1) (hy : A.2 ≤ E.2) :
    PaperLib.CylindricPartition.LatticePath A E ≃
      PaperLib.CylindricPartition.LatticePath (0, 0) ((E.1 - A.1).toNat, (E.2 - A.2).toNat) where
  toFun P := P.translateCast (-A)
    (by ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> omega)
    (by ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> omega)
  invFun Q := Q.translateCast A (by ext <;> dsimp only <;> omega)
    (by ext <;> dsimp only <;> omega)
  left_inv _ := PaperLib.CylindricPartition.LatticePath.ext rfl
  right_inv _ := PaperLib.CylindricPartition.LatticePath.ext rfl

/-- When `A.1 ≤ E.1` and `A.2 ≤ E.2`, the number of East--North lattice paths from `A` to `E`
equals `((E.1 - A.1) + (E.2 - A.2)).toNat.choose (E.1 - A.1).toNat`. -/
theorem card_latticePath_of_le {A E : ℤ × ℤ} (hx : A.1 ≤ E.1) (hy : A.2 ≤ E.2) :
    Fintype.card (PaperLib.CylindricPartition.LatticePath A E) =
      (E.1 - A.1 + (E.2 - A.2)).toNat.choose (E.1 - A.1).toNat := by
  rw [Fintype.card_congr (translateToOriginEquiv hx hy), card_latticePath_eq_choose]
  congr 1; omega

/-- General binomial count of East–North lattice paths between arbitrary grid points `A` and
`E`. -/
theorem card_latticePath (A E : ℤ × ℤ) :
    Fintype.card (PaperLib.CylindricPartition.LatticePath A E) =
      if A.1 ≤ E.1 ∧ A.2 ≤ E.2 then
        (E.1 - A.1 + (E.2 - A.2)).toNat.choose (E.1 - A.1).toNat
      else 0 := by
  split_ifs with h
  · exact card_latticePath_of_le h.1 h.2
  · have : IsEmpty (PaperLib.CylindricPartition.LatticePath A E) :=
      PaperLib.CylindricPartition.LatticePath.isEmpty_of_not_le h
    exact Fintype.card_eq_zero

/-- Whenever the total displacement `(E.1 - A.1) + (E.2 - A.2)` equals a natural number `n`, the
number of East--North lattice paths from `A` to `E` equals `chooseZ n (E.1 - A.1)`. -/
theorem card_latticePath_eq_chooseZ {A E : ℤ × ℤ} {n : ℕ}
    (hn : E.1 - A.1 + (E.2 - A.2) = n) :
    Fintype.card (PaperLib.CylindricPartition.LatticePath A E) = chooseZ n (E.1 - A.1) := by
  rw [card_latticePath, chooseZ_def]
  split_ifs with h1 h2
  · rw [show (E.1 - A.1 + (E.2 - A.2)).toNat = n by omega]
  · omega
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  · rfl

/-! ### Path Reversal (`180°` Rotation) -/

private theorem reverse_endPoint {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E) :
    PaperLib.CylindricPartition.endPoint (-E) P.steps.reverse = -A := by
  have := P.count_false; have := P.count_true
  ext <;> simp only [PaperLib.CylindricPartition.endPoint_def, List.count_reverse,
    Prod.fst_neg, Prod.snd_neg] <;> omega

/-- Reversal (`180°` rotation) equivalence sending an East–North path from `A` to `E` to the
reversed East–North path from `-E` to `-A`. -/
def rotatePath180Equiv (A E : ℤ × ℤ) :
    PaperLib.CylindricPartition.LatticePath A E ≃
      PaperLib.CylindricPartition.LatticePath (-E) (-A) where
  toFun P := ⟨P.steps.reverse, reverse_endPoint P⟩
  invFun Q := ⟨Q.steps.reverse, by simpa using reverse_endPoint Q⟩
  left_inv P := PaperLib.CylindricPartition.LatticePath.ext (List.reverse_reverse P.steps)
  right_inv Q := PaperLib.CylindricPartition.LatticePath.ext (List.reverse_reverse Q.steps)

/-- Step-list formula for `rotatePath180Equiv`. -/
@[simp, grind =] theorem rotatePath180Equiv_steps (A E : ℤ × ℤ)
    (P : PaperLib.CylindricPartition.LatticePath A E) :
    (rotatePath180Equiv A E P).steps = P.steps.reverse := by rfl

/-- Step-list formula for `(rotatePath180Equiv A E).symm`. -/
@[simp, grind =] theorem rotatePath180Equiv_symm_steps (A E : ℤ × ℤ)
    (Q : PaperLib.CylindricPartition.LatticePath (-E) (-A)) :
    ((rotatePath180Equiv A E).symm Q).steps = Q.steps.reverse := by rfl

private theorem take_reverse_eq_reverse_drop {α : Type*} (l : List α) {k : ℕ}
    (hk : k ≤ l.length) :
    l.reverse.take k = (l.drop (l.length - k)).reverse := by
  have hsplit : l = l.take (l.length - k) ++ l.drop (l.length - k) :=
    (List.take_append_drop _ _).symm
  have hlen : (l.drop (l.length - k)).reverse.length = k := by simp; omega
  conv_lhs => rw [hsplit, List.reverse_append]
  rw [List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]

/-- The `k`-th vertex of `rotatePath180Equiv A E P` is the negation of the
`(P.steps.length - k)`-th vertex of `P`. -/
theorem rotatePath180Equiv_vertex {A E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath A E)
    {k : ℕ} (hk : k ≤ P.steps.length) :
    (rotatePath180Equiv A E P).vertex k = -(P.vertex (P.steps.length - k)) := by
  rw [PaperLib.CylindricPartition.LatticePath.vertex_def, rotatePath180Equiv_steps,
    take_reverse_eq_reverse_drop P.steps hk]
  have hsplit := (List.take_append_drop (P.steps.length - k) P.steps).symm
  have hcf : P.steps.count false = (P.steps.take (P.steps.length - k)).count false +
      (P.steps.drop (P.steps.length - k)).count false := by
    conv_lhs => rw [hsplit]; exact List.count_append
  have hct : P.steps.count true = (P.steps.take (P.steps.length - k)).count true +
      (P.steps.drop (P.steps.length - k)).count true := by
    conv_lhs => rw [hsplit]; exact List.count_append
  have := P.count_false; have := P.count_true
  ext <;> simp only [PaperLib.CylindricPartition.LatticePath.vertex_def,
    PaperLib.CylindricPartition.endPoint_def,
    List.count_reverse, Prod.fst_neg, Prod.snd_neg] <;> omega

/-- A grid point `p` lies on `rotatePath180Equiv A E P` if and only if `-p` lies on `P`. -/
theorem mem_rotatePath180Equiv_vertices {A E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath A E)
    (p : ℤ × ℤ) :
    p ∈ (rotatePath180Equiv A E P).vertices ↔ -p ∈ P.vertices := by
  simp only [PaperLib.CylindricPartition.LatticePath.mem_vertices, rotatePath180Equiv_steps,
    List.length_reverse]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨P.steps.length - k, Nat.sub_le _ _, by rw [rotatePath180Equiv_vertex P hk, neg_neg]⟩
  · rintro ⟨m, hm, hm_eq⟩
    exact ⟨P.steps.length - m, Nat.sub_le _ _, by
      rw [rotatePath180Equiv_vertex P (Nat.sub_le _ _), Nat.sub_sub_self hm, hm_eq, neg_neg]⟩

/-! ### Two-Path Lindström–Gessel–Viennot Determinant -/

/-- Finset of vertex-disjoint pairs `(P₁, P₂)` of East–North lattice paths from `A₁` to `E₁` and
from `A₂` to `E₂`. -/
noncomputable def disjointLatticePathPairs (A₁ E₁ A₂ E₂ : ℤ × ℤ) :
    Finset
      (PaperLib.CylindricPartition.LatticePath A₁ E₁ ×
        PaperLib.CylindricPartition.LatticePath A₂ E₂) :=
  Finset.univ.filter fun pq ↦ Disjoint pq.1.vertices pq.2.vertices

/-- Definitional unfolding of `disjointLatticePathPairs`. -/
theorem disjointLatticePathPairs_def (A₁ E₁ A₂ E₂ : ℤ × ℤ) :
    disjointLatticePathPairs A₁ E₁ A₂ E₂ =
      Finset.univ.filter fun pq ↦ Disjoint pq.1.vertices pq.2.vertices := by rfl

/-- Membership characterization for `disjointLatticePathPairs`. -/
@[simp, grind =] theorem mem_disjointLatticePathPairs {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    {pq :
      PaperLib.CylindricPartition.LatticePath A₁ E₁ ×
        PaperLib.CylindricPartition.LatticePath A₂ E₂} :
    pq ∈ disjointLatticePathPairs A₁ E₁ A₂ E₂ ↔ Disjoint pq.1.vertices pq.2.vertices := by
  simp [disjointLatticePathPairs_def]

private abbrev IntersectingPair (A₁ E₁ A₂ E₂ : ℤ × ℤ) : Type :=
  {pq :
    PaperLib.CylindricPartition.LatticePath A₁ E₁ ×
      PaperLib.CylindricPartition.LatticePath A₂ E₂ //
    ¬ Disjoint pq.1.vertices pq.2.vertices}

private theorem exists_hit_index {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    {P₁ : PaperLib.CylindricPartition.LatticePath A₁ E₁}
    {P₂ : PaperLib.CylindricPartition.LatticePath A₂ E₂}
    (h : ¬ Disjoint P₁.vertices P₂.vertices) :
    ∃ k ≤ P₁.steps.length, P₁.vertex k ∈ P₂.vertices := by
  obtain ⟨p, hp1, hp2⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨k, hk, rfl⟩ := P₁.mem_vertices.mp hp1
  exact ⟨k, hk, hp2⟩

private noncomputable def firstHitIdx {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) : ℕ := by
  classical exact Nat.find (exists_hit_index x.2)

private theorem firstHitIdx_spec {A₁ E₁ A₂ E₂ : ℤ × ℤ} (x : IntersectingPair A₁ E₁ A₂ E₂) :
    firstHitIdx x ≤ x.1.1.steps.length ∧ x.1.1.vertex (firstHitIdx x) ∈ x.1.2.vertices := by
  classical exact Nat.find_spec (exists_hit_index x.2)

private theorem firstHitIdx_min {A₁ E₁ A₂ E₂ : ℤ × ℤ} (x : IntersectingPair A₁ E₁ A₂ E₂)
    {k' : ℕ} (hk' : k' < firstHitIdx x) : x.1.1.vertex k' ∉ x.1.2.vertices := by
  classical
  exact fun hmem ↦ Nat.find_min (exists_hit_index x.2) hk'
    ⟨le_trans (le_of_lt hk') (firstHitIdx_spec x).1, hmem⟩

private noncomputable def secondHitIdx {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) : ℕ := by
  classical exact Nat.find (x.1.2.mem_vertices.mp (firstHitIdx_spec x).2)

private theorem secondHitIdx_spec {A₁ E₁ A₂ E₂ : ℤ × ℤ} (x : IntersectingPair A₁ E₁ A₂ E₂) :
    secondHitIdx x ≤ x.1.2.steps.length ∧
      x.1.2.vertex (secondHitIdx x) = x.1.1.vertex (firstHitIdx x) := by
  classical exact Nat.find_spec (x.1.2.mem_vertices.mp (firstHitIdx_spec x).2)

private noncomputable def swapFirstPath {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) : PaperLib.CylindricPartition.LatticePath A₁ E₂ :=
  ⟨x.1.1.steps.take (firstHitIdx x) ++ x.1.2.steps.drop (secondHitIdx x), by
    rw [PaperLib.CylindricPartition.endPoint_append, ← x.1.1.vertex_def, ← (secondHitIdx_spec x).2,
      x.1.2.vertex_def, ← PaperLib.CylindricPartition.endPoint_append, List.take_append_drop,
      x.1.2.endPoint_eq]⟩

private noncomputable def swapSecondPath {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) : PaperLib.CylindricPartition.LatticePath A₂ E₁ :=
  ⟨x.1.2.steps.take (secondHitIdx x) ++ x.1.1.steps.drop (firstHitIdx x), by
    rw [PaperLib.CylindricPartition.endPoint_append, ← x.1.2.vertex_def, (secondHitIdx_spec x).2,
      x.1.1.vertex_def, ← PaperLib.CylindricPartition.endPoint_append, List.take_append_drop,
      x.1.1.endPoint_eq]⟩

private theorem swapFirstPath_vertex_of_le {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) {j : ℕ} (hj : j ≤ firstHitIdx x) :
    (swapFirstPath x).vertex j = x.1.1.vertex j := by
  rw [PaperLib.CylindricPartition.LatticePath.vertex_def, swapFirstPath,
    List.take_append_of_le_length
      (by rw [List.length_take_of_le (firstHitIdx_spec x).1]; exact hj),
    List.take_take, Nat.min_eq_left hj, ← x.1.1.vertex_def]

private theorem swapSecondPath_vertex_of_le {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) {j : ℕ} (hj : j ≤ secondHitIdx x) :
    (swapSecondPath x).vertex j = x.1.2.vertex j := by
  rw [PaperLib.CylindricPartition.LatticePath.vertex_def, swapSecondPath,
    List.take_append_of_le_length
      (by rw [List.length_take_of_le (secondHitIdx_spec x).1]; exact hj),
    List.take_take, Nat.min_eq_left hj, ← x.1.2.vertex_def]

private theorem swapSecondPath_vertex_add {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) (r : ℕ) :
    (swapSecondPath x).vertex (secondHitIdx x + r) = x.1.1.vertex (firstHitIdx x + r) := by
  have hm := secondHitIdx_spec x
  have hlen : (x.1.2.steps.take (secondHitIdx x)).length = secondHitIdx x :=
    List.length_take_of_le hm.1
  rw [PaperLib.CylindricPartition.LatticePath.vertex_def, swapSecondPath, List.take_append,
    List.take_of_length_le (by omega), hlen, Nat.add_sub_cancel_left,
    PaperLib.CylindricPartition.endPoint_append, ← x.1.2.vertex_def, hm.2, x.1.1.vertex_def,
    ← PaperLib.CylindricPartition.endPoint_append, ← List.take_add, ← x.1.1.vertex_def]

private theorem swap_not_disjoint {A₁ E₁ A₂ E₂ : ℤ × ℤ} (x : IntersectingPair A₁ E₁ A₂ E₂) :
    ¬ Disjoint (swapFirstPath x).vertices (swapSecondPath x).vertices := by
  refine Finset.not_disjoint_iff.mpr ⟨x.1.1.vertex (firstHitIdx x), ?_, ?_⟩
  · refine (swapFirstPath x).mem_vertices.mpr
      ⟨firstHitIdx x, by simp [swapFirstPath, List.length_take_of_le (firstHitIdx_spec x).1],
        swapFirstPath_vertex_of_le x le_rfl⟩
  · refine (swapSecondPath x).mem_vertices.mpr
      ⟨secondHitIdx x, by simp [swapSecondPath, List.length_take_of_le (secondHitIdx_spec x).1],
        by rw [swapSecondPath_vertex_of_le x le_rfl, (secondHitIdx_spec x).2]⟩

private noncomputable def swapIntersecting {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) : IntersectingPair A₁ E₂ A₂ E₁ :=
  ⟨(swapFirstPath x, swapSecondPath x), swap_not_disjoint x⟩

private theorem firstHitIdx_swapIntersecting {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) :
    firstHitIdx (swapIntersecting x) = firstHitIdx x := by
  have hk_spec := firstHitIdx_spec x
  have hm_spec := secondHitIdx_spec x
  have hk_mem : firstHitIdx x ≤ (swapFirstPath x).steps.length ∧
      (swapFirstPath x).vertex (firstHitIdx x) ∈ (swapSecondPath x).vertices := by
    refine ⟨by simp [swapFirstPath, List.length_take_of_le hk_spec.1], ?_⟩
    rw [swapFirstPath_vertex_of_le x le_rfl]
    exact (swapSecondPath x).mem_vertices.mpr
      ⟨secondHitIdx x, by simp [swapSecondPath, List.length_take_of_le hm_spec.1],
        by rw [swapSecondPath_vertex_of_le x le_rfl, hm_spec.2]⟩
  have hle : firstHitIdx (swapIntersecting x) ≤ firstHitIdx x := by
    classical exact Nat.find_min' (exists_hit_index (swapIntersecting x).2) hk_mem
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hmem := (firstHitIdx_spec (swapIntersecting x)).2
  change (swapFirstPath x).vertex (firstHitIdx (swapIntersecting x)) ∈
    (swapSecondPath x).vertices at hmem
  rw [swapFirstPath_vertex_of_le x (le_of_lt hlt)] at hmem
  obtain ⟨j, hj_len, hj_eq⟩ := (swapSecondPath x).mem_vertices.mp hmem
  by_cases hjm : j ≤ secondHitIdx x
  · rw [swapSecondPath_vertex_of_le x hjm] at hj_eq
    exact firstHitIdx_min x hlt (x.1.2.mem_vertices.mpr ⟨j, le_trans hjm hm_spec.1, hj_eq⟩)
  · set r : ℕ := j - secondHitIdx x
    rw [show j = secondHitIdx x + r by omega, swapSecondPath_vertex_add x r] at hj_eq
    have hkr_le : firstHitIdx x + r ≤ x.1.1.steps.length := by
      simp only [swapSecondPath, List.length_append, List.length_take_of_le hm_spec.1,
        List.length_drop] at hj_len
      omega
    have := x.1.1.vertex_injective_on_le hkr_le (le_trans (le_of_lt hlt) hk_spec.1) hj_eq
    omega

private theorem secondHitIdx_swapIntersecting {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) :
    secondHitIdx (swapIntersecting x) = secondHitIdx x := by
  have h2 := secondHitIdx_spec (swapIntersecting x)
  change secondHitIdx (swapIntersecting x) ≤ (swapSecondPath x).steps.length ∧
    (swapSecondPath x).vertex (secondHitIdx (swapIntersecting x)) =
      (swapFirstPath x).vertex (firstHitIdx (swapIntersecting x)) at h2
  rw [firstHitIdx_swapIntersecting x, swapFirstPath_vertex_of_le x le_rfl] at h2
  have hm_le : secondHitIdx x ≤ (swapSecondPath x).steps.length := by
    simp [swapSecondPath, List.length_take_of_le (secondHitIdx_spec x).1]
  refine (swapSecondPath x).vertex_injective_on_le h2.1 hm_le ?_
  rw [h2.2, swapSecondPath_vertex_of_le x le_rfl, (secondHitIdx_spec x).2]

private theorem swapIntersecting_involutive {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (x : IntersectingPair A₁ E₁ A₂ E₂) :
    swapIntersecting (swapIntersecting x) = x := by
  apply Subtype.ext
  have hk_eq := firstHitIdx_swapIntersecting x
  have hm_eq := secondHitIdx_swapIntersecting x
  have hlen1 : (x.1.1.steps.take (firstHitIdx x)).length = firstHitIdx x :=
    List.length_take_of_le (firstHitIdx_spec x).1
  have hlen2 : (x.1.2.steps.take (secondHitIdx x)).length = secondHitIdx x :=
    List.length_take_of_le (secondHitIdx_spec x).1
  apply Prod.ext <;> apply PaperLib.CylindricPartition.LatticePath.ext
  · change (swapFirstPath x).steps.take (firstHitIdx (swapIntersecting x)) ++
      (swapSecondPath x).steps.drop (secondHitIdx (swapIntersecting x)) = x.1.1.steps
    rw [hk_eq, hm_eq, swapFirstPath, swapSecondPath,
      List.take_append_of_le_length (le_of_eq hlen1.symm),
      List.take_of_length_le (le_of_eq hlen1), List.drop_append, hlen2, Nat.sub_self,
      List.drop_of_length_le (le_of_eq hlen2), List.nil_append, List.drop_zero,
      List.take_append_drop]
  · change (swapSecondPath x).steps.take (secondHitIdx (swapIntersecting x)) ++
      (swapFirstPath x).steps.drop (firstHitIdx (swapIntersecting x)) = x.1.2.steps
    rw [hk_eq, hm_eq, swapFirstPath, swapSecondPath,
      List.take_append_of_le_length (le_of_eq hlen2.symm),
      List.take_of_length_le (le_of_eq hlen2), List.drop_append, hlen1, Nat.sub_self,
      List.drop_of_length_le (le_of_eq hlen1), List.nil_append, List.drop_zero,
      List.take_append_drop]

private noncomputable def intersectingEquiv (A₁ E₁ A₂ E₂ : ℤ × ℤ) :
    IntersectingPair A₁ E₁ A₂ E₂ ≃ IntersectingPair A₁ E₂ A₂ E₁ where
  toFun := swapIntersecting
  invFun := swapIntersecting
  left_inv := swapIntersecting_involutive
  right_inv := swapIntersecting_involutive

/-- Additive two-path Lindström–Gessel–Viennot determinant: when `(A₁, A₂)` and `(E₁, E₂)` are
strictly ordered NW-to-SE (`A₁.1 < A₂.1`, `A₂.2 < A₁.2`, `E₁.1 < E₂.1`, `E₂.2 < E₁.2`), the number
of vertex-disjoint path pairs `(A₁ → E₁, A₂ → E₂)` plus the number of crossed pairs
`(A₁ → E₂, A₂ → E₁)` equals the total number of path pairs `(A₁ → E₁, A₂ → E₂)`. -/
theorem card_disjointLatticePathPairs_add {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (hA1 : A₁.1 < A₂.1) (hA2 : A₂.2 < A₁.2) (hE1 : E₁.1 < E₂.1) (hE2 : E₂.2 < E₁.2) :
    (disjointLatticePathPairs A₁ E₁ A₂ E₂).card +
      Fintype.card (PaperLib.CylindricPartition.LatticePath A₁ E₂) *
        Fintype.card (PaperLib.CylindricPartition.LatticePath A₂ E₁) =
      Fintype.card (PaperLib.CylindricPartition.LatticePath A₁ E₁) *
        Fintype.card (PaperLib.CylindricPartition.LatticePath A₂ E₂) := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ :
      Finset
        (PaperLib.CylindricPartition.LatticePath A₁ E₁ ×
          PaperLib.CylindricPartition.LatticePath A₂ E₂)))
    (p := fun pq ↦ Disjoint pq.1.vertices pq.2.vertices)
  rw [Finset.card_univ, Fintype.card_prod] at hpart
  have hall :
      ∀ pq :
        PaperLib.CylindricPartition.LatticePath A₁ E₂ ×
          PaperLib.CylindricPartition.LatticePath A₂ E₁,
      ¬ Disjoint pq.1.vertices pq.2.vertices := fun pq ↦
    Finset.not_disjoint_iff.mpr
      (PaperLib.CylindricPartition.LatticePath.exists_shared_vertex_of_cross
        pq.1 pq.2 hA1 hA2 hE1 hE2)
  have hcrossEquiv : IntersectingPair A₁ E₂ A₂ E₁ ≃
      PaperLib.CylindricPartition.LatticePath A₁ E₂ ×
        PaperLib.CylindricPartition.LatticePath A₂ E₁ :=
    { toFun := Subtype.val, invFun := fun pq ↦ ⟨pq, hall pq⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hnot :
      (Finset.univ.filter fun pq :
        PaperLib.CylindricPartition.LatticePath A₁ E₁ ×
          PaperLib.CylindricPartition.LatticePath A₂ E₂ ↦
          ¬ Disjoint pq.1.vertices pq.2.vertices).card =
        Fintype.card (PaperLib.CylindricPartition.LatticePath A₁ E₂) *
          Fintype.card (PaperLib.CylindricPartition.LatticePath A₂ E₁) := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((intersectingEquiv A₁ E₁ A₂ E₂).trans hcrossEquiv), Fintype.card_prod]
  rw [disjointLatticePathPairs_def, ← hnot]
  exact hpart

/-- Nonnegativity of the two-path Lindström–Gessel–Viennot determinant under NW-to-SE endpoint
ordering. -/
theorem card_latticePath_cross_le {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (hA1 : A₁.1 < A₂.1) (hA2 : A₂.2 < A₁.2) (hE1 : E₁.1 < E₂.1) (hE2 : E₂.2 < E₁.2) :
    Fintype.card (PaperLib.CylindricPartition.LatticePath A₁ E₂) *
        Fintype.card (PaperLib.CylindricPartition.LatticePath A₂ E₁) ≤
      Fintype.card (PaperLib.CylindricPartition.LatticePath A₁ E₁) *
        Fintype.card (PaperLib.CylindricPartition.LatticePath A₂ E₂) := by
  have := card_disjointLatticePathPairs_add hA1 hA2 hE1 hE2; omega

/-- Subtraction form of the two-path Lindström–Gessel–Viennot determinant. -/
theorem card_disjointLatticePathPairs_eq_sub {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (hA1 : A₁.1 < A₂.1) (hA2 : A₂.2 < A₁.2) (hE1 : E₁.1 < E₂.1) (hE2 : E₂.2 < E₁.2) :
    (disjointLatticePathPairs A₁ E₁ A₂ E₂).card =
      Fintype.card (PaperLib.CylindricPartition.LatticePath A₁ E₁) *
        Fintype.card (PaperLib.CylindricPartition.LatticePath A₂ E₂) -
      Fintype.card (PaperLib.CylindricPartition.LatticePath A₁ E₂) *
        Fintype.card (PaperLib.CylindricPartition.LatticePath A₂ E₁) := by
  have := card_disjointLatticePathPairs_add hA1 hA2 hE1 hE2; omega

/-! ### Gessel--Goddard--Shur--Wilf--Yen (1996) Pair-Counting Definitions and Symmetries -/

/-- Finset of pairs `(P₁, P₂)` of East--North lattice paths from `O` to `A` and from `O` to `B`
whose vertex sets intersect exclusively at `O`. -/
noncomputable def outMeetingPairs (O A B : ℤ × ℤ) :
    Finset
      (PaperLib.CylindricPartition.LatticePath O A ×
        PaperLib.CylindricPartition.LatticePath O B) :=
  Finset.univ.filter fun pq ↦ pq.1.vertices ∩ pq.2.vertices = {O}

/-- Definitional unfolding of `outMeetingPairs`. -/
theorem outMeetingPairs_def (O A B : ℤ × ℤ) :
    outMeetingPairs O A B =
      Finset.univ.filter fun pq ↦ pq.1.vertices ∩ pq.2.vertices = {O} := by rfl

/-- Membership characterization for `outMeetingPairs`. -/
@[simp, grind =] theorem mem_outMeetingPairs {O A B : ℤ × ℤ}
    {pq :
      PaperLib.CylindricPartition.LatticePath O A ×
        PaperLib.CylindricPartition.LatticePath O B} :
    pq ∈ outMeetingPairs O A B ↔ pq.1.vertices ∩ pq.2.vertices = {O} := by
  simp [outMeetingPairs_def]

/-- Number of pairs of East--North paths from `O` to `A` and `O` to `B` meeting only at `O`. -/
noncomputable def outMeetingPairCount (O A B : ℤ × ℤ) : ℕ := (outMeetingPairs O A B).card

/-- Definitional unfolding of `outMeetingPairCount`. -/
theorem outMeetingPairCount_def (O A B : ℤ × ℤ) :
    outMeetingPairCount O A B = (outMeetingPairs O A B).card := by rfl

/-- Finset of pairs `(P₁, P₂)` of East--North lattice paths from `A` to `C` and from `B` to `C`
whose vertex sets intersect exclusively at `C`. -/
noncomputable def inMeetingPairs (A B C : ℤ × ℤ) :
    Finset
      (PaperLib.CylindricPartition.LatticePath A C ×
        PaperLib.CylindricPartition.LatticePath B C) :=
  Finset.univ.filter fun pq ↦ pq.1.vertices ∩ pq.2.vertices = {C}

/-- Definitional unfolding of `inMeetingPairs`. -/
theorem inMeetingPairs_def (A B C : ℤ × ℤ) :
    inMeetingPairs A B C =
      Finset.univ.filter fun pq ↦ pq.1.vertices ∩ pq.2.vertices = {C} := by rfl

/-- Membership characterization for `inMeetingPairs`. -/
@[simp, grind =] theorem mem_inMeetingPairs {A B C : ℤ × ℤ}
    {pq :
      PaperLib.CylindricPartition.LatticePath A C ×
        PaperLib.CylindricPartition.LatticePath B C} :
    pq ∈ inMeetingPairs A B C ↔ pq.1.vertices ∩ pq.2.vertices = {C} := by
  simp [inMeetingPairs_def]

/-- Number of pairs of East--North paths from `A` to `C` and `B` to `C` meeting only at `C`. -/
noncomputable def inMeetingPairCount (A B C : ℤ × ℤ) : ℕ := (inMeetingPairs A B C).card

/-- Definitional unfolding of `inMeetingPairCount`. -/
theorem inMeetingPairCount_def (A B C : ℤ × ℤ) :
    inMeetingPairCount A B C = (inMeetingPairs A B C).card := by rfl

/-- Finset of ordered pairs `(P₁, P₂)` of East--North lattice paths from `A` to `E` whose vertex
sets intersect exclusively at `{A, E}`. -/
noncomputable def endpointOnlyPairs (A E : ℤ × ℤ) :
    Finset
      (PaperLib.CylindricPartition.LatticePath A E ×
        PaperLib.CylindricPartition.LatticePath A E) :=
  Finset.univ.filter fun pq ↦ pq.1.vertices ∩ pq.2.vertices = {A, E}

/-- Definitional unfolding of `endpointOnlyPairs`. -/
theorem endpointOnlyPairs_def (A E : ℤ × ℤ) :
    endpointOnlyPairs A E =
      Finset.univ.filter fun pq ↦ pq.1.vertices ∩ pq.2.vertices = {A, E} := by rfl

/-- Membership characterization for `endpointOnlyPairs`. -/
@[simp, grind =] theorem mem_endpointOnlyPairs {A E : ℤ × ℤ}
    {pq :
      PaperLib.CylindricPartition.LatticePath A E ×
        PaperLib.CylindricPartition.LatticePath A E} :
    pq ∈ endpointOnlyPairs A E ↔ pq.1.vertices ∩ pq.2.vertices = {A, E} := by
  simp [endpointOnlyPairs_def]

/-- Number of ordered pairs of East--North paths from `A` to `E` meeting only at `{A, E}`. -/
noncomputable def endpointOnlyPairCount (A E : ℤ × ℤ) : ℕ := (endpointOnlyPairs A E).card

/-- Definitional unfolding of `endpointOnlyPairCount`. -/
theorem endpointOnlyPairCount_def (A E : ℤ × ℤ) :
    endpointOnlyPairCount A E = (endpointOnlyPairs A E).card := by rfl

private def translateEquiv (A E v : ℤ × ℤ) :
    PaperLib.CylindricPartition.LatticePath A E ≃
      PaperLib.CylindricPartition.LatticePath (A + v) (E + v) where
  toFun P := P.translate v
  invFun Q := Q.translateCast (-v)
    (by ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega)
    (by ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega)
  left_inv _ := PaperLib.CylindricPartition.LatticePath.ext rfl
  right_inv _ := PaperLib.CylindricPartition.LatticePath.ext rfl

private theorem mem_vertices_translateEquiv {A E : ℤ × ℤ} (v : ℤ × ℤ)
    (P : PaperLib.CylindricPartition.LatticePath A E) (p : ℤ × ℤ) :
    p ∈ (translateEquiv A E v P).vertices ↔ p - v ∈ P.vertices := by
  simpa [translateEquiv, Prod.sub_def] using P.mem_vertices_translate v p

private theorem card_filter_inter_translate (A₁ E₁ A₂ E₂ v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    (Finset.univ.filter fun pq :
        PaperLib.CylindricPartition.LatticePath (A₁ + v) (E₁ + v) ×
        PaperLib.CylindricPartition.LatticePath (A₂ + v) (E₂ + v) ↦
        pq.1.vertices ∩ pq.2.vertices = S.image (· + v)).card =
      (Finset.univ.filter fun pq :
        PaperLib.CylindricPartition.LatticePath A₁ E₁ ×
          PaperLib.CylindricPartition.LatticePath A₂ E₂ ↦
        pq.1.vertices ∩ pq.2.vertices = S).card := by
  refine Finset.card_bij (fun pq _ ↦
    ((translateEquiv A₁ E₁ v).symm pq.1, (translateEquiv A₂ E₂ v).symm pq.2)) ?_ ?_ ?_
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
    ext p
    have hq := Finset.ext_iff.mp hpq (p + v)
    have h1 := mem_vertices_translateEquiv v ((translateEquiv A₁ E₁ v).symm pq.1) (p + v)
    have h2 := mem_vertices_translateEquiv v ((translateEquiv A₂ E₂ v).symm pq.2) (p + v)
    simp only [Equiv.apply_symm_apply, add_sub_cancel_right] at h1 h2
    simp only [Finset.mem_inter, Finset.mem_image, add_left_inj, exists_eq_right] at hq ⊢
    rw [← h1, ← h2, hq]
  · intro _ _ _ _ h
    exact Prod.ext ((translateEquiv A₁ E₁ v).symm.injective (congrArg Prod.fst h))
      ((translateEquiv A₂ E₂ v).symm.injective (congrArg Prod.snd h))
  · intro pq hpq
    refine ⟨(translateEquiv A₁ E₁ v pq.1, translateEquiv A₂ E₂ v pq.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
    ext p
    have hq := Finset.ext_iff.mp hpq (p - v)
    simp only [Finset.mem_inter, Finset.mem_image, mem_vertices_translateEquiv] at hq ⊢
    rw [hq]
    exact ⟨fun h ↦ ⟨p - v, h, sub_add_cancel p v⟩,
      fun ⟨q, hqS, hqv⟩ ↦ by rwa [← hqv, add_sub_cancel_right]⟩

/-- Translation invariance of `outMeetingPairCount`. -/
theorem outMeetingPairCount_translate (O A B v : ℤ × ℤ) :
    outMeetingPairCount (O + v) (A + v) (B + v) = outMeetingPairCount O A B := by
  simpa [outMeetingPairCount_def, outMeetingPairs_def] using
    card_filter_inter_translate O A O B v {O}

/-- Translation invariance of `inMeetingPairCount`. -/
theorem inMeetingPairCount_translate (A B C v : ℤ × ℤ) :
    inMeetingPairCount (A + v) (B + v) (C + v) = inMeetingPairCount A B C := by
  simpa [inMeetingPairCount_def, inMeetingPairs_def] using
    card_filter_inter_translate A C B C v {C}

/-- Translation invariance of `endpointOnlyPairCount`. -/
theorem endpointOnlyPairCount_translate (A E v : ℤ × ℤ) :
    endpointOnlyPairCount (A + v) (E + v) = endpointOnlyPairCount A E := by
  simpa [endpointOnlyPairCount_def, endpointOnlyPairs_def, Finset.image_insert] using
    card_filter_inter_translate A E A E v {A, E}

/-- Duality between `inMeetingPairCount` and `outMeetingPairCount` via `180°` path reversal. -/
theorem inMeetingPairCount_eq_outMeetingPairCount (A B C : ℤ × ℤ) :
    inMeetingPairCount A B C = outMeetingPairCount (-C) (-A) (-B) := by
  rw [inMeetingPairCount_def, outMeetingPairCount_def]
  refine Finset.card_bij
    (fun pq _ ↦ (rotatePath180Equiv A C pq.1, rotatePath180Equiv B C pq.2)) ?_ ?_ ?_
  · intro pq hpq
    rw [mem_inMeetingPairs] at hpq; rw [mem_outMeetingPairs]
    ext p
    have hq := Finset.ext_iff.mp hpq (-p)
    simp only [Finset.mem_inter, Finset.mem_singleton, mem_rotatePath180Equiv_vertices] at hq ⊢
    rw [hq]
    exact ⟨fun h ↦ by rw [← neg_neg p, h], fun h ↦ by rw [h, neg_neg]⟩
  · intro _ _ _ _ h
    exact Prod.ext ((rotatePath180Equiv A C).injective (congrArg Prod.fst h))
      ((rotatePath180Equiv B C).injective (congrArg Prod.snd h))
  · intro pq hpq
    refine ⟨((rotatePath180Equiv A C).symm pq.1, (rotatePath180Equiv B C).symm pq.2), ?_, by simp⟩
    rw [mem_outMeetingPairs] at hpq; rw [mem_inMeetingPairs]
    ext p
    have hq := Finset.ext_iff.mp hpq (-p)
    have h1 := mem_rotatePath180Equiv_vertices ((rotatePath180Equiv A C).symm pq.1) (-p)
    have h2 := mem_rotatePath180Equiv_vertices ((rotatePath180Equiv B C).symm pq.2) (-p)
    simp only [Equiv.apply_symm_apply, neg_neg] at h1 h2
    simp only [Finset.mem_inter, Finset.mem_singleton] at hq ⊢
    rw [← h1, ← h2, hq]
    exact ⟨fun h ↦ by rw [← neg_neg p, h, neg_neg], fun h ↦ by rw [h]⟩

/-- When `A` cannot reach `C` by East--North steps, `inMeetingPairCount A B C = 0`. -/
theorem inMeetingPairCount_eq_zero_of_not_le_left {A B C : ℤ × ℤ}
    (h : ¬ (A.1 ≤ C.1 ∧ A.2 ≤ C.2)) : inMeetingPairCount A B C = 0 := by
  have : IsEmpty (PaperLib.CylindricPartition.LatticePath A C) :=
    PaperLib.CylindricPartition.LatticePath.isEmpty_of_not_le h
  rw [inMeetingPairCount_def, Finset.eq_empty_of_isEmpty (inMeetingPairs A B C),
    Finset.card_empty]

/-- When `B` cannot reach `C` by East--North steps, `inMeetingPairCount A B C = 0`. -/
theorem inMeetingPairCount_eq_zero_of_not_le_right {A B C : ℤ × ℤ}
    (h : ¬ (B.1 ≤ C.1 ∧ B.2 ≤ C.2)) : inMeetingPairCount A B C = 0 := by
  have : IsEmpty (PaperLib.CylindricPartition.LatticePath B C) :=
    PaperLib.CylindricPartition.LatticePath.isEmpty_of_not_le h
  rw [inMeetingPairCount_def, Finset.eq_empty_of_isEmpty (inMeetingPairs A B C),
    Finset.card_empty]

/-! ### Exact Formulas of Gessel--Goddard--Shur--Wilf--Yen (1996, Theorem 2) -/

private theorem succ_mul_chooseZ_sub_one (m k : ℕ) :
    (m + 1) * chooseZ m ((k : ℤ) - 1) = k * (m + 1).choose k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, chooseZ_natCast,
      Nat.add_one_mul_choose_eq, mul_comm]

private theorem succ_mul_choose_eq (m k : ℕ) (hk : k ≤ m + 1) :
    (m + 1) * m.choose k = (m + 1 - k) * (m + 1).choose k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · have hle : k ≤ m := Nat.lt_succ_iff.mp hlt
    rw [← Nat.choose_symm hle, show m + 1 - k = m - k + 1 by omega, Nat.add_one_mul_choose_eq,
      mul_comm, ← Nat.choose_symm (by omega : m - k + 1 ≤ m + 1),
      show m + 1 - (m - k + 1) = k by omega]

private theorem inter_insert_eq_singleton_iff {α : Type*} [DecidableEq α] {a : α}
    {s t : Finset α} (ha : a ∉ s) :
    insert a s ∩ insert a t = {a} ↔ Disjoint s t := by
  constructor
  · intro h
    refine Finset.disjoint_left.mpr fun p hps hpt ↦ ?_
    have hp : p ∈ insert a s ∩ insert a t :=
      Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hps, Finset.mem_insert_of_mem hpt⟩
    rw [h, Finset.mem_singleton] at hp
    exact ha (hp ▸ hps)
  · intro h
    ext p
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp1 | hp1, hp2 | hp2⟩
      · exact hp1
      · exact hp1
      · exact hp2
      · exact False.elim (Finset.disjoint_left.mp h hp1 hp2)
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩

private theorem inter_insert₂_eq_pair_iff {α : Type*} [DecidableEq α] {a b : α}
    {s t : Finset α} (ha : a ∉ s) (hb : b ∉ s) :
    insert a (insert b s) ∩ insert a (insert b t) = {a, b} ↔ Disjoint s t := by
  constructor
  · intro h
    refine Finset.disjoint_left.mpr fun p hps hpt ↦ ?_
    have hp : p ∈ insert a (insert b s) ∩ insert a (insert b t) := Finset.mem_inter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hps),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpt)⟩
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ha hps
    · exact hb hps
  · intro h
    ext p
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp1 | hp1 | hp1, hp2 | hp2 | hp2⟩
      · exact Or.inl hp1
      · exact Or.inl hp1
      · exact Or.inl hp1
      · exact Or.inr hp1
      · exact Or.inr hp1
      · exact Or.inr hp1
      · exact Or.inl hp2
      · exact Or.inr hp2
      · exact False.elim (Finset.disjoint_left.mp h hp1 hp2)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩

private theorem vertices_cons {A A₁ E : ℤ × ℤ} {b : Bool} {t : List Bool}
    (P : PaperLib.CylindricPartition.LatticePath A E) (hP : P.steps = b :: t)
    (Q : PaperLib.CylindricPartition.LatticePath A₁ E)
    (hA₁ : A₁ = (A.1 + (PaperLib.CylindricPartition.stepDelta b).1,
      A.2 + (PaperLib.CylindricPartition.stepDelta b).2))
    (hQ : Q.steps = t) :
    P.vertices = insert A Q.vertices := by
  subst hA₁
  ext p
  simp only [PaperLib.CylindricPartition.LatticePath.mem_vertices, Finset.mem_insert, hP, hQ,
    List.length_cons]
  constructor
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => exact Or.inl P.vertex_zero
    | succ j =>
      refine Or.inr ⟨j, Nat.lt_succ_iff.mp hk, ?_⟩
      simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, hP, hQ, List.take_succ_cons,
        PaperLib.CylindricPartition.endPoint_cons]
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨0, Nat.zero_le _, P.vertex_zero⟩
    · refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
      simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, hP, hQ, List.take_succ_cons,
        PaperLib.CylindricPartition.endPoint_cons]

private theorem vertices_snoc {A B E : ℤ × ℤ} {b : Bool} {t : List Bool}
    (P : PaperLib.CylindricPartition.LatticePath A E) (hP : P.steps = t ++ [b])
    (Q : PaperLib.CylindricPartition.LatticePath A B) (hQ : Q.steps = t) :
    P.vertices = insert E Q.vertices := by
  ext p
  simp only [PaperLib.CylindricPartition.LatticePath.mem_vertices, Finset.mem_insert, hP, hQ,
    List.length_append, List.length_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact Or.inl (by rw [show t.length + 1 = P.steps.length by simp [hP], P.vertex_length])
    · refine Or.inr ⟨k, Nat.lt_succ_iff.mp hlt, ?_⟩
      simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, hP, hQ,
        List.take_append_of_le_length (Nat.lt_succ_iff.mp hlt)]
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨t.length + 1, le_rfl,
        by rw [show t.length + 1 = P.steps.length by simp [hP], P.vertex_length]⟩
    · refine ⟨k, le_trans hk (Nat.le_succ _), ?_⟩
      simp only [PaperLib.CylindricPartition.LatticePath.vertex_def, hP, hQ,
        List.take_append_of_le_length hk]

private theorem origin_not_mem_north_vertices {E : ℤ × ℤ}
    (Q : PaperLib.CylindricPartition.LatticePath (0, 1) E) : (0, 0) ∉ Q.vertices := by
  intro h
  obtain ⟨k, _, hk⟩ := Q.mem_vertices.mp h
  have := Q.vertex_le_snd k
  rw [hk] at this; omega

private theorem outMeetingPairCount_origin_eq_card_disjoint {s l₁ l₂ : ℕ}
    (hl : l₂ < l₁) (hs : l₁ ≤ s) :
    outMeetingPairCount (0, 0) ((l₁ : ℤ), ((s - l₁ : ℕ) : ℤ)) ((l₂ : ℤ), ((s - l₂ : ℕ) : ℤ)) =
      (disjointLatticePathPairs (0, 1) ((l₂ : ℤ), ((s - l₂ : ℕ) : ℤ))
        (1, 0) ((l₁ : ℤ), ((s - l₁ : ℕ) : ℤ))).card := by
  set A : ℤ × ℤ := ((l₁ : ℤ), ((s - l₁ : ℕ) : ℤ))
  set B : ℤ × ℤ := ((l₂ : ℤ), ((s - l₂ : ℕ) : ℤ))
  have hhead : ∀ pq ∈ outMeetingPairs (0, 0) A B,
      ∃ (t₁ t₂ : List Bool), pq.1.steps = false :: t₁ ∧ pq.2.steps = true :: t₂ := by
    intro pq hpq
    rw [mem_outMeetingPairs] at hpq
    have hlen1 : pq.1.steps.length = s := by have := pq.1.length_eq; simp only [A] at this; omega
    have hlen2 : pq.2.steps.length = s := by have := pq.2.length_eq; simp only [B] at this; omega
    cases h1 : pq.1.steps with
    | nil => rw [h1] at hlen1; simp at hlen1; omega
    | cons b₁ t₁ =>
      cases h2 : pq.2.steps with
      | nil => rw [h2] at hlen2; simp at hlen2; omega
      | cons b₂ t₂ =>
        by_cases hbeq : b₁ = b₂
        · exfalso
          have hv1 : pq.1.vertex 1 = PaperLib.CylindricPartition.stepDelta b₁ := by
            simp [PaperLib.CylindricPartition.LatticePath.vertex_def, h1,
              PaperLib.CylindricPartition.endPoint_cons]
          have hv2 : pq.2.vertex 1 = PaperLib.CylindricPartition.stepDelta b₁ := by
            simp [PaperLib.CylindricPartition.LatticePath.vertex_def, h2, ← hbeq,
              PaperLib.CylindricPartition.endPoint_cons]
          have hmem : PaperLib.CylindricPartition.stepDelta b₁ ∈ pq.1.vertices ∩ pq.2.vertices :=
            Finset.mem_inter.mpr ⟨pq.1.mem_vertices.mpr ⟨1, by omega, hv1⟩,
              pq.2.mem_vertices.mpr ⟨1, by omega, hv2⟩⟩
          rw [hpq, Finset.mem_singleton] at hmem
          cases b₁ <;> simp at hmem
        · cases b₁ with
          | false =>
            cases b₂ with
            | false => exact False.elim (hbeq rfl)
            | true => exact ⟨t₁, t₂, rfl, rfl⟩
          | true =>
            cases b₂ with
            | true => exact False.elim (hbeq rfl)
            | false =>
              exfalso
              let Q₁ : PaperLib.CylindricPartition.LatticePath (0, 1) A :=
                ⟨t₁, by have := pq.1.endPoint_eq; rw [h1] at this; simpa using this⟩
              let Q₂ : PaperLib.CylindricPartition.LatticePath (1, 0) B :=
                ⟨t₂, by have := pq.2.endPoint_eq; rw [h2] at this; simpa using this⟩
              obtain ⟨p, hp1, hp2⟩ :=
                PaperLib.CylindricPartition.LatticePath.exists_shared_vertex_of_cross Q₁ Q₂
                  (by decide) (by decide) (by simp only [A, B]; omega)
                  (by simp only [A, B]; omega)
              have hv1 := vertices_cons (b := true) (t := t₁) pq.1 h1 Q₁ rfl rfl
              have hv2 := vertices_cons (b := false) (t := t₂) pq.2 h2 Q₂ rfl rfl
              rw [hv1, hv2,
                inter_insert_eq_singleton_iff (origin_not_mem_north_vertices Q₁)] at hpq
              exact Finset.disjoint_left.mp hpq hp1 hp2
  rw [outMeetingPairCount_def]; symm
  refine Finset.card_bij
    (fun qr _ ↦ (⟨false :: qr.2.steps, by simpa using qr.2.endPoint_eq⟩,
      ⟨true :: qr.1.steps, by simpa using qr.1.endPoint_eq⟩)) ?_ ?_ ?_
  · intro qr hqr
    rw [mem_disjointLatticePathPairs] at hqr; rw [mem_outMeetingPairs]
    set P₁ : PaperLib.CylindricPartition.LatticePath (0, 0) A :=
      ⟨false :: qr.2.steps, by simpa using qr.2.endPoint_eq⟩
    set P₂ : PaperLib.CylindricPartition.LatticePath (0, 0) B :=
      ⟨true :: qr.1.steps, by simpa using qr.1.endPoint_eq⟩
    rw [vertices_cons (b := false) P₁ rfl qr.2 rfl rfl,
      vertices_cons (b := true) P₂ rfl qr.1 rfl rfl,
      Finset.inter_comm, inter_insert_eq_singleton_iff (origin_not_mem_north_vertices qr.1)]
    exact hqr
  · intro _ _ _ _ h
    have h1 := congrArg (fun x ↦ x.1.steps) h
    have h2 := congrArg (fun x ↦ x.2.steps) h
    dsimp only at h1 h2
    exact Prod.ext (PaperLib.CylindricPartition.LatticePath.ext (List.cons.inj h2).2)
      (PaperLib.CylindricPartition.LatticePath.ext (List.cons.inj h1).2)
  · intro pq hpq
    obtain ⟨t₁, t₂, ht1, ht2⟩ := hhead pq hpq
    let Q₁ : PaperLib.CylindricPartition.LatticePath (0, 1) B :=
      ⟨t₂, by have := pq.2.endPoint_eq; rw [ht2] at this; simpa using this⟩
    let Q₂ : PaperLib.CylindricPartition.LatticePath (1, 0) A :=
      ⟨t₁, by have := pq.1.endPoint_eq; rw [ht1] at this; simpa using this⟩
    refine ⟨(Q₁, Q₂), ?_, Prod.ext (PaperLib.CylindricPartition.LatticePath.ext ht1.symm)
      (PaperLib.CylindricPartition.LatticePath.ext ht2.symm)⟩
    rw [mem_disjointLatticePathPairs]; rw [mem_outMeetingPairs] at hpq
    rw [vertices_cons (b := false) pq.1 ht1 Q₂ rfl rfl,
      vertices_cons (b := true) pq.2 ht2 Q₁ rfl rfl,
      Finset.inter_comm, inter_insert_eq_singleton_iff (origin_not_mem_north_vertices Q₁)] at hpq
    exact hpq

/-- Multiplicative Gessel--Goddard--Shur--Wilf--Yen (1996, Theorem 2) formula for pairs of
East--North lattice paths of length `s` from a shared origin `O` meeting only at `O`. -/
theorem mul_outMeetingPairCount_eq {O : ℤ × ℤ} {s l₁ l₂ : ℕ} (hl : l₂ < l₁) (hs : l₁ ≤ s) :
    s * outMeetingPairCount O (O.1 + l₁, O.2 + (s - l₁ : ℕ)) (O.1 + l₂, O.2 + (s - l₂ : ℕ)) =
      (l₁ - l₂) * s.choose l₁ * s.choose l₂ := by
  have htr : outMeetingPairCount O (O.1 + l₁, O.2 + (s - l₁ : ℕ)) (O.1 + l₂, O.2 + (s - l₂ : ℕ)) =
      outMeetingPairCount (0, 0) ((l₁ : ℤ), ((s - l₁ : ℕ) : ℤ))
        ((l₂ : ℤ), ((s - l₂ : ℕ) : ℤ)) := by
    simpa [Prod.add_def, add_comm] using
      outMeetingPairCount_translate (0, 0) ((l₁ : ℤ), ((s - l₁ : ℕ) : ℤ))
        ((l₂ : ℤ), ((s - l₂ : ℕ) : ℤ)) O
  rw [htr, outMeetingPairCount_origin_eq_card_disjoint hl hs]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = m + 1 := ⟨s - 1, by omega⟩
  have hlgv := card_disjointLatticePathPairs_add
    (A₁ := (0, 1)) (E₁ := ((l₂ : ℤ), ((m + 1 - l₂ : ℕ) : ℤ)))
    (A₂ := (1, 0)) (E₂ := ((l₁ : ℤ), ((m + 1 - l₁ : ℕ) : ℤ)))
    (by decide) (by decide) (by omega) (by omega)
  have hc11 : Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 1)
      ((l₂ : ℤ), ((m + 1 - l₂ : ℕ) : ℤ))) = m.choose l₂ := by
    rw [card_latticePath_eq_chooseZ (n := m) (by omega), sub_zero, chooseZ_natCast]
  have hc22 : Fintype.card (PaperLib.CylindricPartition.LatticePath (1, 0)
      ((l₁ : ℤ), ((m + 1 - l₁ : ℕ) : ℤ))) = chooseZ m ((l₁ : ℤ) - 1) :=
    card_latticePath_eq_chooseZ (n := m) (by omega)
  have hc12 : Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 1)
      ((l₁ : ℤ), ((m + 1 - l₁ : ℕ) : ℤ))) = m.choose l₁ := by
    rw [card_latticePath_eq_chooseZ (n := m) (by omega), sub_zero, chooseZ_natCast]
  have hc21 : Fintype.card (PaperLib.CylindricPartition.LatticePath (1, 0)
      ((l₂ : ℤ), ((m + 1 - l₂ : ℕ) : ℤ))) = chooseZ m ((l₂ : ℤ) - 1) :=
    card_latticePath_eq_chooseZ (n := m) (by omega)
  rw [hc11, hc22, hc12, hc21] at hlgv
  set D : ℕ := (disjointLatticePathPairs (0, 1) ((l₂ : ℤ), ((m + 1 - l₂ : ℕ) : ℤ))
    (1, 0) ((l₁ : ℤ), ((m + 1 - l₁ : ℕ) : ℤ))).card
  have hmul : (m + 1) * ((m + 1) * D) +
      ((m + 1) * m.choose l₁) * ((m + 1) * chooseZ m ((l₂ : ℤ) - 1)) =
      ((m + 1) * m.choose l₂) * ((m + 1) * chooseZ m ((l₁ : ℤ) - 1)) := by
    have := congrArg ((m + 1) * (m + 1) * ·) hlgv; linarith
  rw [succ_mul_choose_eq m l₁ hs, succ_mul_chooseZ_sub_one m l₂,
    succ_mul_choose_eq m l₂ (le_trans (le_of_lt hl) hs), succ_mul_chooseZ_sub_one m l₁] at hmul
  have hmulZ : ((m + 1 : ℕ) : ℤ) * (((m + 1) * D : ℕ) : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (((l₁ - l₂) * (m + 1).choose l₁ * (m + 1).choose l₂ : ℕ) : ℤ) := by
    have hmulZ0 : (((m + 1) * ((m + 1) * D) +
        ((m + 1 - l₁) * (m + 1).choose l₁) * (l₂ * (m + 1).choose l₂) : ℕ) : ℤ) =
        (((m + 1 - l₂) * (m + 1).choose l₂) * (l₁ * (m + 1).choose l₁) : ℕ) :=
      congrArg Nat.cast hmul
    push_cast [Nat.cast_sub hs, Nat.cast_sub (le_trans (le_of_lt hl) hs),
      Nat.cast_sub (le_of_lt hl)] at hmulZ0 ⊢
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (by exact_mod_cast hmulZ)

/-- Divisibility consequence: `s ∣ (l₁ - l₂) * s.choose l₁ * s.choose l₂` whenever
`l₂ < l₁ ≤ s`. -/
theorem dvd_mul_choose_outMeeting {s l₁ l₂ : ℕ} (hl : l₂ < l₁) (hs : l₁ ≤ s) :
    s ∣ (l₁ - l₂) * s.choose l₁ * s.choose l₂ :=
  ⟨outMeetingPairCount (0, 0) ((l₁ : ℤ), ((s - l₁ : ℕ) : ℤ)) ((l₂ : ℤ), ((s - l₂ : ℕ) : ℤ)), by
    simpa using (mul_outMeetingPairCount_eq (O := (0, 0)) hl hs).symm⟩

/-- Rational Gessel--Goddard--Shur--Wilf--Yen (1996, Theorem 2) formula for
`outMeetingPairCount`. -/
theorem outMeetingPairCount_eq_rat {O : ℤ × ℤ} {s l₁ l₂ : ℕ} (hl : l₂ < l₁) (hs : l₁ ≤ s) :
    (outMeetingPairCount O (O.1 + l₁, O.2 + (s - l₁ : ℕ)) (O.1 + l₂, O.2 + (s - l₂ : ℕ)) : ℚ) =
      ((l₁ - l₂ : ℕ) : ℚ) / (s : ℚ) * (s.choose l₁ : ℚ) * (s.choose l₂ : ℚ) := by
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (s : ℚ) *
      (outMeetingPairCount O (O.1 + l₁, O.2 + (s - l₁ : ℕ))
        (O.1 + l₂, O.2 + (s - l₂ : ℕ)) : ℚ) =
      ((l₁ - l₂ : ℕ) : ℚ) * (s.choose l₁ : ℚ) * (s.choose l₂ : ℚ) := by
    exact_mod_cast mul_outMeetingPairCount_eq (O := O) hl hs
  rw [show ((l₁ - l₂ : ℕ) : ℚ) / (s : ℚ) * (s.choose l₁ : ℚ) * (s.choose l₂ : ℚ) =
      (((l₁ - l₂ : ℕ) : ℚ) * (s.choose l₁ : ℚ) * (s.choose l₂ : ℚ)) / (s : ℚ) by ring,
    eq_div_iff hs0, mul_comm]
  exact hmul

/-- Multiplicative Gessel--Goddard--Shur--Wilf--Yen (1996, Theorem 2) formula for pairs of
East--North lattice paths of length `t` from `A` and `B` (on the same antidiagonal) to a shared
endpoint `C` meeting only at `C`. -/
theorem mul_inMeetingPairCount_eq {A B C : ℤ × ℤ} {t : ℕ}
    (hABsum : A.1 + A.2 = B.1 + B.2) (hAB : A.1 < B.1)
    (hCsum : C.1 + C.2 = A.1 + A.2 + t)
    (hAC : A.1 ≤ C.1) (hBC : B.1 ≤ C.1) (hAy : A.2 ≤ C.2) (hBy : B.2 ≤ C.2) :
    t * inMeetingPairCount A B C =
      (B.1 - A.1).toNat * t.choose (C.1 - A.1).toNat * t.choose (C.1 - B.1).toNat := by
  rw [inMeetingPairCount_eq_outMeetingPairCount]
  set l₁ : ℕ := (C.1 - A.1).toNat
  set l₂ : ℕ := (C.1 - B.1).toNat
  have hB2 : ((C.2 - B.2).toNat : ℤ) = C.2 - B.2 := Int.toNat_of_nonneg (sub_nonneg.mpr hBy)
  have hl : l₂ < l₁ := by omega
  have hs : l₁ ≤ t := by omega
  have hA : -A = ((-C).1 + l₁, (-C).2 + (t - l₁ : ℕ)) := by
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> omega
  have hB : -B = ((-C).1 + l₂, (-C).2 + (t - l₂ : ℕ)) := by
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> omega
  rw [hA, hB, mul_outMeetingPairCount_eq hl hs, show l₁ - l₂ = (B.1 - A.1).toNat by omega]

/-- Rational Gessel–Goddard–Shur–Wilf–Yen (1996, Theorem 2) formula for
`inMeetingPairCount`. -/
theorem inMeetingPairCount_eq_rat {A B C : ℤ × ℤ} {t : ℕ}
    (hABsum : A.1 + A.2 = B.1 + B.2) (hAB : A.1 < B.1)
    (hCsum : C.1 + C.2 = A.1 + A.2 + t)
    (hAC : A.1 ≤ C.1) (hBC : B.1 ≤ C.1) (hAy : A.2 ≤ C.2) (hBy : B.2 ≤ C.2) :
    (inMeetingPairCount A B C : ℚ) =
      ((B.1 - A.1).toNat : ℚ) / (t : ℚ) *
        (t.choose (C.1 - A.1).toNat : ℚ) * (t.choose (C.1 - B.1).toNat : ℚ) := by
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (t : ℚ) * (inMeetingPairCount A B C : ℚ) =
      ((B.1 - A.1).toNat : ℚ) * (t.choose (C.1 - A.1).toNat : ℚ) *
        (t.choose (C.1 - B.1).toNat : ℚ) := by
    exact_mod_cast mul_inMeetingPairCount_eq hABsum hAB hCsum hAC hBC hAy hBy
  rw [show ((B.1 - A.1).toNat : ℚ) / (t : ℚ) * (t.choose (C.1 - A.1).toNat : ℚ) *
      (t.choose (C.1 - B.1).toNat : ℚ) = (((B.1 - A.1).toNat : ℚ) *
      (t.choose (C.1 - A.1).toNat : ℚ) * (t.choose (C.1 - B.1).toNat : ℚ)) / (t : ℚ) by ring,
    eq_div_iff ht0, mul_comm]
  exact hmul

private theorem list_decomp_two {α : Type*} {l : List α} (hl : 2 ≤ l.length) :
    ∃ (b c : α) (m : List α), l = b :: (m ++ [c]) := by
  cases l with
  | nil => simp at hl
  | cons b t =>
    have ht : t ≠ [] := by intro h; rw [h] at hl; simp at hl
    exact ⟨b, t.getLast ht, t.dropLast, by rw [List.dropLast_append_getLast ht]⟩

private theorem endPoint_of_cons_snoc {A A₁ E₁ E : ℤ × ℤ} {b c : Bool} {m : List Bool}
    (h : PaperLib.CylindricPartition.endPoint A (b :: (m ++ [c])) = E)
    (hA : (A.1 + (PaperLib.CylindricPartition.stepDelta b).1,
      A.2 + (PaperLib.CylindricPartition.stepDelta b).2) = A₁)
    (hE : (E₁.1 + (PaperLib.CylindricPartition.stepDelta c).1,
      E₁.2 + (PaperLib.CylindricPartition.stepDelta c).2) = E) :
    PaperLib.CylindricPartition.endPoint A₁ m = E₁ := by
  rw [PaperLib.CylindricPartition.endPoint_cons, hA,
    PaperLib.CylindricPartition.endPoint_append] at h
  cases c <;>
    (ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;>
      [have := congrArg Prod.fst hE; have := congrArg Prod.snd hE] <;>
      simp only [PaperLib.CylindricPartition.endPoint_def,
        PaperLib.CylindricPartition.stepDelta_false,
        PaperLib.CylindricPartition.stepDelta_true, List.count_cons_self, List.count_nil,
        List.count_cons_of_ne (by decide : false ≠ true),
        List.count_cons_of_ne (by decide : true ≠ false)] at * <;> omega)

private theorem vertices_cons_snoc {A A₁ E₁ E : ℤ × ℤ} {b c : Bool} {m : List Bool}
    (P : PaperLib.CylindricPartition.LatticePath A E) (hP : P.steps = b :: (m ++ [c]))
    (M : PaperLib.CylindricPartition.LatticePath A₁ E₁)
    (hA₁ : A₁ = (A.1 + (PaperLib.CylindricPartition.stepDelta b).1,
      A.2 + (PaperLib.CylindricPartition.stepDelta b).2))
    (hM : M.steps = m) :
    P.vertices = insert A (insert E M.vertices) := by
  let Q : PaperLib.CylindricPartition.LatticePath A₁ E :=
    ⟨m ++ [c], by
      have := P.endPoint_eq
      rw [hP, PaperLib.CylindricPartition.endPoint_cons, ← hA₁] at this
      exact this⟩
  rw [vertices_cons P hP Q hA₁ rfl, vertices_snoc Q rfl M hM]

private theorem interior_not_mem_endpoints {n : ℕ} {A₁ E₁ E : ℤ × ℤ}
    (hA₁ : A₁.1 + A₁.2 = 1) (hE₁ : E₁.1 + E₁.2 = (n : ℤ) - 1) (hE : E.1 + E.2 = n)
    (M : PaperLib.CylindricPartition.LatticePath A₁ E₁) :
    (0, 0) ∉ M.vertices ∧ E ∉ M.vertices := by
  have hbound : ∀ p ∈ M.vertices, 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (n : ℤ) - 1 := by
    intro p hp
    obtain ⟨k, _, rfl⟩ := M.mem_vertices.mp hp
    have := M.vertex_le_fst k; have := M.vertex_le_snd k
    have := M.vertex_fst_le_end k; have := M.vertex_snd_le_end k
    omega
  exact ⟨fun h ↦ by have := hbound _ h; omega, fun h ↦ by have := hbound _ h; omega⟩

private theorem vertex_pred_of_cons_snoc {A E : ℤ × ℤ} {b c : Bool} {m : List Bool} {n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath A E) (hP : P.steps = b :: (m ++ [c]))
    (hlen : P.steps.length = n) (hn : 2 ≤ n) :
    P.vertex (n - 1) =
      (E.1 - (PaperLib.CylindricPartition.stepDelta c).1, E.2 -
        (PaperLib.CylindricPartition.stepDelta c).2) := by
  have hmlen : m.length + 1 = n - 1 := by have := congrArg List.length hP; simp at this; omega
  have hstep := P.vertex_succ (k := n - 1) (by omega)
  rw [show n - 1 + 1 = P.steps.length by omega, P.vertex_length] at hstep
  have hget : P.steps[n - 1]'(by omega) = c := by
    have : (b :: (m ++ [c]))[m.length + 1]'(by simp) = c := by simp
    simpa [hP, hmlen] using this
  rw [hget] at hstep
  ext <;> [have := congrArg Prod.fst hstep; have := congrArg Prod.snd hstep] <;>
    dsimp only at this ⊢ <;> omega

private theorem endpointOnlyPairCount_origin_eq_two_mul_disjoint {n r : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    endpointOnlyPairCount (0, 0) ((r : ℤ), ((n - r : ℕ) : ℤ)) =
      2 * (disjointLatticePathPairs
        (0, 1) (((r - 1 : ℕ) : ℤ), ((n - r : ℕ) : ℤ))
        (1, 0) ((r : ℤ), ((n - r - 1 : ℕ) : ℤ))).card := by
  set E : ℤ × ℤ := ((r : ℤ), ((n - r : ℕ) : ℤ))
  set E₁ : ℤ × ℤ := (((r - 1 : ℕ) : ℤ), ((n - r : ℕ) : ℤ))
  set E₂ : ℤ × ℤ := ((r : ℤ), ((n - r - 1 : ℕ) : ℤ))
  have hEsum : E.1 + E.2 = n := by simp only [E]; omega
  have hE1_end : ∀ (M : PaperLib.CylindricPartition.LatticePath (0, 1) E₁),
      PaperLib.CylindricPartition.endPoint (0, 0) (true :: (M.steps ++ [false])) = E := by
    intro M
    rw [PaperLib.CylindricPartition.endPoint_cons_true]
    change PaperLib.CylindricPartition.endPoint (0, 1) (M.steps ++ [false]) = E
    rw [PaperLib.CylindricPartition.endPoint_append, M.endPoint_eq]
    ext <;> simp [PaperLib.CylindricPartition.endPoint_def, E, E₁]; omega
  have hE2_end : ∀ (M : PaperLib.CylindricPartition.LatticePath (1, 0) E₂),
      PaperLib.CylindricPartition.endPoint (0, 0) (false :: (M.steps ++ [true])) = E := by
    intro M
    rw [PaperLib.CylindricPartition.endPoint_cons_false]
    change PaperLib.CylindricPartition.endPoint (1, 0) (M.steps ++ [true]) = E
    rw [PaperLib.CylindricPartition.endPoint_append, M.endPoint_eq]
    ext <;> simp [PaperLib.CylindricPartition.endPoint_def, E, E₂]; omega
  have hdecomp : ∀ pq ∈ endpointOnlyPairs (0, 0) E,
      (∃ (m₁ m₂ : List Bool), pq.1.steps = false :: (m₁ ++ [true]) ∧
          pq.2.steps = true :: (m₂ ++ [false])) ∨
      (∃ (m₁ m₂ : List Bool), pq.1.steps = true :: (m₁ ++ [false]) ∧
          pq.2.steps = false :: (m₂ ++ [true])) := by
    intro pq hpq
    rw [mem_endpointOnlyPairs] at hpq
    have hlen1 : pq.1.steps.length = n := by have := pq.1.length_eq; simp only [E] at this; omega
    have hlen2 : pq.2.steps.length = n := by have := pq.2.length_eq; simp only [E] at this; omega
    obtain ⟨b₁, c₁, m₁, h1⟩ := list_decomp_two (by omega : 2 ≤ pq.1.steps.length)
    obtain ⟨b₂, c₂, m₂, h2⟩ := list_decomp_two (by omega : 2 ≤ pq.2.steps.length)
    have hb_ne : b₁ ≠ b₂ := by
      intro hbeq
      have hv1 : pq.1.vertex 1 = PaperLib.CylindricPartition.stepDelta b₁ := by
        simp [PaperLib.CylindricPartition.LatticePath.vertex_def, h1,
          PaperLib.CylindricPartition.endPoint_cons]
      have hv2 : pq.2.vertex 1 = PaperLib.CylindricPartition.stepDelta b₁ := by
        simp [PaperLib.CylindricPartition.LatticePath.vertex_def, h2, hbeq,
          PaperLib.CylindricPartition.endPoint_cons]
      have hmem : PaperLib.CylindricPartition.stepDelta b₁ ∈ pq.1.vertices ∩ pq.2.vertices :=
        Finset.mem_inter.mpr ⟨pq.1.mem_vertices.mpr ⟨1, by omega, hv1⟩,
          pq.2.mem_vertices.mpr ⟨1, by omega, hv2⟩⟩
      rw [hpq, Finset.mem_insert, Finset.mem_singleton] at hmem
      cases b₁ <;> simp [E] at hmem <;> omega
    have hc_ne : c₁ ≠ c₂ := by
      intro hceq
      have hpen1 := vertex_pred_of_cons_snoc pq.1 h1 hlen1 hn
      have hpen2 := vertex_pred_of_cons_snoc pq.2 (hceq ▸ h2) hlen2 hn
      have hmem : (E.1 - (PaperLib.CylindricPartition.stepDelta c₁).1,
          E.2 - (PaperLib.CylindricPartition.stepDelta c₁).2) ∈ pq.1.vertices ∩ pq.2.vertices :=
        Finset.mem_inter.mpr ⟨pq.1.mem_vertices.mpr ⟨n - 1, by omega, hpen1⟩,
          pq.2.mem_vertices.mpr ⟨n - 1, by omega, hpen2⟩⟩
      rw [hpq, Finset.mem_insert, Finset.mem_singleton] at hmem
      cases c₁ <;> simp [E] at hmem <;> omega
    have hno_cross : ∀ (P₁ P₂ : PaperLib.CylindricPartition.LatticePath (0,
      0) E) (u₁ u₂ : List Bool),
        P₁.vertices ∩ P₂.vertices = {(0, 0), E} →
        P₁.steps = false :: (u₁ ++ [false]) → P₂.steps = true :: (u₂ ++ [true]) → False := by
      intro P₁ P₂ u₁ u₂ hinter hu1 hu2
      let M₁ : PaperLib.CylindricPartition.LatticePath (1, 0) E₁ :=
        ⟨u₁, endPoint_of_cons_snoc (hu1 ▸ P₁.endPoint_eq) rfl
          (by ext <;> simp [E, E₁]; omega)⟩
      let M₂ : PaperLib.CylindricPartition.LatticePath (0, 1) E₂ :=
        ⟨u₂, endPoint_of_cons_snoc (hu2 ▸ P₂.endPoint_eq) rfl
          (by ext <;> simp [E, E₂]; omega)⟩
      obtain ⟨p, hp2, hp1⟩ :=
        PaperLib.CylindricPartition.LatticePath.exists_shared_vertex_of_cross M₂ M₁
          (by decide) (by decide) (by simp only [E₁, E₂]; omega) (by simp only [E₁, E₂]; omega)
      have hnot := interior_not_mem_endpoints (by decide) (by simp only [E₁]; omega) hEsum M₁
      rw [vertices_cons_snoc P₁ hu1 M₁ rfl rfl, vertices_cons_snoc P₂ hu2 M₂ rfl rfl,
        inter_insert₂_eq_pair_iff hnot.1 hnot.2] at hinter
      exact Finset.disjoint_left.mp hinter hp1 hp2
    cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;>
      first | exact False.elim (hb_ne rfl) | exact False.elim (hc_ne rfl)
            | exact Or.inl ⟨m₁, m₂, h1, h2⟩ | exact Or.inr ⟨m₁, m₂, h1, h2⟩
            | exact False.elim (hno_cross pq.1 pq.2 m₁ m₂ hpq h1 h2)
            | exact False.elim
                (hno_cross pq.2 pq.1 m₂ m₁ (Finset.inter_comm pq.1.vertices pq.2.vertices ▸ hpq)
                  h2 h1)
  rw [endpointOnlyPairCount_def, show 2 * (disjointLatticePathPairs (0, 1) E₁ (1, 0) E₂).card =
      ((Finset.univ : Finset Bool) ×ˢ disjointLatticePathPairs (0, 1) E₁ (1, 0) E₂).card by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]]
  symm
  refine Finset.card_bij
    (fun bqr _ ↦
      if bqr.1 then
        (⟨true :: (bqr.2.1.steps ++ [false]), hE1_end bqr.2.1⟩,
          ⟨false :: (bqr.2.2.steps ++ [true]), hE2_end bqr.2.2⟩)
      else
        (⟨false :: (bqr.2.2.steps ++ [true]), hE2_end bqr.2.2⟩,
          ⟨true :: (bqr.2.1.steps ++ [false]), hE1_end bqr.2.1⟩)) ?_ ?_ ?_
  · intro bqr hbqr
    have hdisj : Disjoint bqr.2.1.vertices bqr.2.2.vertices := by
      simpa using (Finset.mem_product.mp hbqr).2
    set P_N : PaperLib.CylindricPartition.LatticePath (0, 0) E :=
      ⟨true :: (bqr.2.1.steps ++ [false]), hE1_end bqr.2.1⟩
    set P_E : PaperLib.CylindricPartition.LatticePath (0, 0) E :=
      ⟨false :: (bqr.2.2.steps ++ [true]), hE2_end bqr.2.2⟩
    have hnot := interior_not_mem_endpoints (by decide) (by simp only [E₁]; omega) hEsum bqr.2.1
    have hinter : P_N.vertices ∩ P_E.vertices = {(0, 0), E} := by
      rw [vertices_cons_snoc P_N rfl bqr.2.1 rfl rfl, vertices_cons_snoc P_E rfl bqr.2.2 rfl rfl,
        inter_insert₂_eq_pair_iff hnot.1 hnot.2]
      exact hdisj
    cases hb : bqr.1
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_endpointOnlyPairs]
      rw [Finset.inter_comm]; exact hinter
    · simp only [↓reduceIte, mem_endpointOnlyPairs]; exact hinter
  · intro x _ y _ h
    cases hx : x.1 <;> cases hy : y.1 <;>
      simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at h
    · have h1 := congrArg (fun p ↦ p.1.steps) h; have h2 := congrArg (fun p ↦ p.2.steps) h
      dsimp only at h1 h2
      have hm1 := List.append_inj_left' (List.cons.inj h2).2 rfl
      have hm2 := List.append_inj_left' (List.cons.inj h1).2 rfl
      exact Prod.ext (by rw [hx, hy]) (Prod.ext (PaperLib.CylindricPartition.LatticePath.ext hm1)
        (PaperLib.CylindricPartition.LatticePath.ext hm2))
    · have h1 := congrArg (fun p ↦ p.1.steps) h; simp at h1
    · have h1 := congrArg (fun p ↦ p.1.steps) h; simp at h1
    · have h1 := congrArg (fun p ↦ p.1.steps) h; have h2 := congrArg (fun p ↦ p.2.steps) h
      dsimp only at h1 h2
      have hm1 := List.append_inj_left' (List.cons.inj h1).2 rfl
      have hm2 := List.append_inj_left' (List.cons.inj h2).2 rfl
      exact Prod.ext (by rw [hx, hy]) (Prod.ext (PaperLib.CylindricPartition.LatticePath.ext hm1)
        (PaperLib.CylindricPartition.LatticePath.ext hm2))
  · intro pq hpq
    rcases hdecomp pq hpq with ⟨m₁, m₂, h1, h2⟩ | ⟨m₁, m₂, h1, h2⟩
    · let M₂ : PaperLib.CylindricPartition.LatticePath (1, 0) E₂ :=
        ⟨m₁, endPoint_of_cons_snoc (h1 ▸ pq.1.endPoint_eq) rfl
          (by ext <;> simp [E, E₂]; omega)⟩
      let M₁ : PaperLib.CylindricPartition.LatticePath (0, 1) E₁ :=
        ⟨m₂, endPoint_of_cons_snoc (h2 ▸ pq.2.endPoint_eq) rfl
          (by ext <;> simp [E, E₁]; omega)⟩
      refine ⟨(false, (M₁, M₂)), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simp only [Bool.false_eq_true, ↓reduceIte]
           exact Prod.ext (PaperLib.CylindricPartition.LatticePath.ext h1.symm)
             (PaperLib.CylindricPartition.LatticePath.ext h2.symm)⟩
      rw [mem_disjointLatticePathPairs]; rw [mem_endpointOnlyPairs] at hpq
      have hnot := interior_not_mem_endpoints (by decide) (by simp only [E₁]; omega) hEsum M₁
      rw [vertices_cons_snoc pq.1 h1 M₂ rfl rfl, vertices_cons_snoc pq.2 h2 M₁ rfl rfl,
        Finset.inter_comm, inter_insert₂_eq_pair_iff hnot.1 hnot.2] at hpq
      exact hpq
    · let M₁ : PaperLib.CylindricPartition.LatticePath (0, 1) E₁ :=
        ⟨m₁, endPoint_of_cons_snoc (h1 ▸ pq.1.endPoint_eq) rfl
          (by ext <;> simp [E, E₁]; omega)⟩
      let M₂ : PaperLib.CylindricPartition.LatticePath (1, 0) E₂ :=
        ⟨m₂, endPoint_of_cons_snoc (h2 ▸ pq.2.endPoint_eq) rfl
          (by ext <;> simp [E, E₂]; omega)⟩
      refine ⟨(true, (M₁, M₂)), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simp only [↓reduceIte]
           exact Prod.ext (PaperLib.CylindricPartition.LatticePath.ext h1.symm)
             (PaperLib.CylindricPartition.LatticePath.ext h2.symm)⟩
      rw [mem_disjointLatticePathPairs]; rw [mem_endpointOnlyPairs] at hpq
      have hnot := interior_not_mem_endpoints (by decide) (by simp only [E₁]; omega) hEsum M₁
      rw [vertices_cons_snoc pq.1 h1 M₁ rfl rfl, vertices_cons_snoc pq.2 h2 M₂ rfl rfl,
        inter_insert₂_eq_pair_iff hnot.1 hnot.2] at hpq
      exact hpq

/-- Multiplicative Gessel--Goddard--Shur--Wilf--Yen (1996, Theorem 2) formula for ordered pairs
of East--North lattice paths from `A` to `A + (r, n - r)` meeting only at `{A, A + (r, n - r)}`.
-/
theorem mul_endpointOnlyPairCount_eq {A : ℤ × ℤ} {n r : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    (n - 1) * endpointOnlyPairCount A (A.1 + r, A.2 + (n - r : ℕ)) =
      2 * (n - 1).choose r * (n - 1).choose (r - 1) := by
  have htr : endpointOnlyPairCount A (A.1 + r, A.2 + (n - r : ℕ)) =
      endpointOnlyPairCount (0, 0) ((r : ℤ), ((n - r : ℕ) : ℤ)) := by
    simpa [Prod.add_def, add_comm] using
      endpointOnlyPairCount_translate (0, 0) ((r : ℤ), ((n - r : ℕ) : ℤ)) A
  rw [htr, endpointOnlyPairCount_origin_eq_two_mul_disjoint hn hr1 hr2]
  set m : ℕ := n - 2
  have hnm : n - 1 = m + 1 := by omega
  set E₁ : ℤ × ℤ := (((r - 1 : ℕ) : ℤ), ((n - r : ℕ) : ℤ))
  set E₂ : ℤ × ℤ := ((r : ℤ), ((n - r - 1 : ℕ) : ℤ))
  have hlgv := card_disjointLatticePathPairs_add
    (A₁ := (0, 1)) (E₁ := E₁) (A₂ := (1, 0)) (E₂ := E₂)
    (by decide) (by decide) (by simp only [E₁, E₂]; omega) (by simp only [E₁, E₂]; omega)
  have hc11 : Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 1) E₁) =
    m.choose (r - 1) := by
    rw [card_latticePath_eq_chooseZ (n := m) (by simp only [E₁]; omega), sub_zero,
      chooseZ_natCast]
  have hc22 : Fintype.card (PaperLib.CylindricPartition.LatticePath (1, 0) E₂) =
    m.choose (r - 1) := by
    rw [card_latticePath_eq_chooseZ (n := m) (by simp only [E₂]; omega),
      show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega, chooseZ_natCast]
  have hc12 : Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 1) E₂) = m.choose r := by
    rw [card_latticePath_eq_chooseZ (n := m) (by simp only [E₂]; omega), sub_zero,
      chooseZ_natCast]
  have hc21 : Fintype.card (PaperLib.CylindricPartition.LatticePath (1, 0) E₁) =
      chooseZ m (((r - 1 : ℕ) : ℤ) - 1) :=
    card_latticePath_eq_chooseZ (n := m) (by simp only [E₁]; omega)
  rw [hc11, hc22, hc12, hc21] at hlgv
  set D : ℕ := (disjointLatticePathPairs (0, 1) E₁ (1, 0) E₂).card
  have hmul : (m + 1) * ((m + 1) * D) +
      ((m + 1) * m.choose r) * ((m + 1) * chooseZ m (((r - 1 : ℕ) : ℤ) - 1)) =
      ((m + 1) * m.choose (r - 1)) * ((m + 1) * m.choose (r - 1)) := by
    have := congrArg ((m + 1) * (m + 1) * ·) hlgv; linarith
  have hright2 : (m + 1) * m.choose (r - 1) = r * (m + 1).choose r := by
    have := succ_mul_chooseZ_sub_one m r
    rwa [show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega, chooseZ_natCast] at this
  rw [succ_mul_choose_eq m r (by omega), succ_mul_chooseZ_sub_one m (r - 1)] at hmul
  conv_rhs at hmul => arg 1; rw [succ_mul_choose_eq m (r - 1) (by omega)]
  rw [hright2] at hmul
  have hmulZ : ((m + 1 : ℕ) : ℤ) * (((m + 1) * D : ℕ) : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (((m + 1).choose r * (m + 1).choose (r - 1) : ℕ) : ℤ) := by
    have hmulZ0 : (((m + 1) * ((m + 1) * D) +
        ((m + 1 - r) * (m + 1).choose r) * ((r - 1) * (m + 1).choose (r - 1)) : ℕ) : ℤ) =
        (((m + 1 - (r - 1)) * (m + 1).choose (r - 1)) * (r * (m + 1).choose r) : ℕ) :=
      congrArg Nat.cast hmul
    push_cast [Nat.cast_sub (by omega : r ≤ m + 1), Nat.cast_sub hr1,
      Nat.cast_sub (by omega : r - 1 ≤ m + 1)] at hmulZ0 ⊢
    linarith
  have hD : (m + 1) * D = (m + 1).choose r * (m + 1).choose (r - 1) :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (by exact_mod_cast hmulZ)
  rw [hnm]; linarith

/-- Rational Gessel--Goddard--Shur--Wilf--Yen (1996, Theorem 2) formula for
`endpointOnlyPairCount`. -/
theorem endpointOnlyPairCount_eq_rat {A : ℤ × ℤ} {n r : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    (endpointOnlyPairCount A (A.1 + r, A.2 + (n - r : ℕ)) : ℚ) =
      (2 : ℚ) / ((n - 1 : ℕ) : ℚ) *
        ((n - 1).choose r : ℚ) * ((n - 1).choose (r - 1) : ℚ) := by
  have hn0 : ((n - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ((n - 1 : ℕ) : ℚ) *
      (endpointOnlyPairCount A (A.1 + r, A.2 + (n - r : ℕ)) : ℚ) =
      (2 : ℚ) * ((n - 1).choose r : ℚ) * ((n - 1).choose (r - 1) : ℚ) := by
    exact_mod_cast mul_endpointOnlyPairCount_eq (A := A) hn hr1 hr2
  rw [show (2 : ℚ) / ((n - 1 : ℕ) : ℚ) * ((n - 1).choose r : ℚ) * ((n - 1).choose (r - 1) : ℚ) =
      ((2 : ℚ) * ((n - 1).choose r : ℚ) * ((n - 1).choose (r - 1) : ℚ)) /
        ((n - 1 : ℕ) : ℚ) by ring, eq_div_iff hn0, mul_comm]
  exact hmul

/-- On degenerate rectangle edges (`r = 0` or `r = n` with `2 ≤ n`), there is a unique path with
interior vertices, so `endpointOnlyPairCount` vanishes. -/
theorem endpointOnlyPairCount_eq_zero_of_edge {A : ℤ × ℤ} {n r : ℕ}
    (hn : 2 ≤ n) (hr : r = 0 ∨ r = n) :
    endpointOnlyPairCount A (A.1 + r, A.2 + (n - r : ℕ)) = 0 := by
  rw [endpointOnlyPairCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro pq hpq
  rw [mem_endpointOnlyPairs] at hpq
  have hlen1 : pq.1.steps.length = n := by have := pq.1.length_eq; omega
  have hlen2 : pq.2.steps.length = n := by have := pq.2.length_eq; omega
  rcases hr with hr0 | hrn
  · subst hr0
    have hv (P : PaperLib.CylindricPartition.LatticePath A (A.1 + (0 : ℕ), A.2 + (n - 0 : ℕ))) :
        P.vertex 1 = (A.1, A.2 + 1) := by
      have := P.vertex_le_fst 1; have := P.vertex_fst_le_end 1; have := P.length_eq
      have := P.vertex_fst_add_snd (by omega : 1 ≤ P.steps.length)
      ext <;> dsimp only at * <;> omega
    have hmem : (A.1, A.2 + 1) ∈ pq.1.vertices ∩ pq.2.vertices :=
      Finset.mem_inter.mpr ⟨pq.1.mem_vertices.mpr ⟨1, by omega, hv pq.1⟩,
        pq.2.mem_vertices.mpr ⟨1, by omega, hv pq.2⟩⟩
    rw [hpq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> (have := congrArg Prod.snd h; dsimp only at this; omega)
  · subst r
    have hv (P : PaperLib.CylindricPartition.LatticePath A (A.1 + (n : ℕ), A.2 + (n - n : ℕ))) :
        P.vertex 1 = (A.1 + 1, A.2) := by
      have := P.vertex_le_snd 1; have := P.vertex_snd_le_end 1; have := P.length_eq
      have := P.vertex_fst_add_snd (by omega : 1 ≤ P.steps.length)
      ext <;> dsimp only at * <;> omega
    have hmem : (A.1 + 1, A.2) ∈ pq.1.vertices ∩ pq.2.vertices :=
      Finset.mem_inter.mpr ⟨pq.1.mem_vertices.mpr ⟨1, by omega, hv pq.1⟩,
        pq.2.mem_vertices.mpr ⟨1, by omega, hv pq.2⟩⟩
    rw [hpq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> (have := congrArg Prod.fst h; dsimp only at this; omega)

/-! ### Concrete Small-Grid Witnesses -/

/-- Witness: there are exactly `3` pairs of East--North lattice paths from `(0, 0)` to `(2, 1)`
and `(0, 0)` to `(1, 2)` meeting only at `(0, 0)`. -/
theorem outMeetingPairCount_origin_example : outMeetingPairCount (0, 0) (2, 1) (1, 2) = 3 := by
  have h := mul_outMeetingPairCount_eq (O := (0, 0)) (s := 3) (l₁ := 2) (l₂ := 1)
    (by decide) (by decide)
  norm_num at h; omega

/-- Witness: there are exactly `3` pairs of East--North lattice paths from `(0, 2)` to `(2, 3)`
and `(1, 1)` to `(2, 3)` meeting only at `(2, 3)`. -/
theorem inMeetingPairCount_example : inMeetingPairCount (0, 2) (1, 1) (2, 3) = 3 := by
  have h := mul_inMeetingPairCount_eq (A := (0, 2)) (B := (1, 1)) (C := (2, 3)) (t := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h; omega

/-- Witness: there are exactly `6` ordered pairs of East--North lattice paths from `(0, 0)` to
`(2, 2)` meeting only at `{(0, 0), (2, 2)}`. -/
theorem endpointOnlyPairCount_example : endpointOnlyPairCount (0, 0) (2, 2) = 6 := by
  have h := mul_endpointOnlyPairCount_eq (A := (0, 0)) (n := 4) (r := 2)
    (by decide) (by decide) (by decide)
  norm_num at h; omega

end Combinatorics
