module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import PaperLib.Combinatorics.Grid.GapTiling.Basic

import PaperLib.NumberTheory.Diophantine.FrobeniusThreshold

/-!
# Rectangular Lattice-Path Tilings and Two-Gap Interval Tilings

Constructive two-dimensional monotone lattice-path tilings of rectangular grids for unit-step
multisets `{(1, 0)^k, (0, 1)^ℓ}` at Nakamigawa's closed-form height `(m - k) * (k + ℓ + 1)` when
`k + 1 ≤ m ≤ k + ℓ + 1`, together with Nakamigawa's nonnegative linear-combination theorem and
explicit quadratic and linear threshold corollaries for one-dimensional two-gap interval tilings.

## Main definitions

- `PaperLib.Combinatorics.GapTiling.unitRectStepType`,
  `PaperLib.Combinatorics.GapTiling.nakamigawaHeight`: unit-step multiset `{(1, 0)^k, (0, 1)^ℓ}`
  and closed-form height `(m - k) * (k + ℓ + 1)`.

## Main results

- `PaperLib.Combinatorics.GapTiling.tilesRect_unitRectStepType_nakamigawaHeight`,
  `PaperLib.Combinatorics.GapTiling.exists_tilesRect_unitRectStepType`: constructive rectangular
  lattice-path tilings for widths `k + 1 ≤ m ≤ k + ℓ + 1`.
- `PaperLib.Combinatorics.GapTiling.tilesSomeInterval_twoGap_of_natLinearComb`,
  `PaperLib.Combinatorics.GapTiling.tilesSomeInterval_twoGap_of_quadratic_le`,
  `PaperLib.Combinatorics.GapTiling.tilesSomeInterval_twoGap_of_le_mul`: two-gap interval tiling
  criteria.
- `PaperLib.Combinatorics.GapTiling.tilesRect_unitRectStepType_two_two_four`: concrete `4 × 10`
  witness.

## References

- O. Bodini and E. Rivals, *Tiling an interval of the discrete line*, Combinatorial Pattern
  Matching, Springer, 2006, `doi:10.1007/11780441_12`.
- D. J. Newman, *Tesselation of integers*, J. Number Theory **9** (1977), 107–111,
  `doi:10.1016/0022-314x(77)90054-3`.
- E. M. Coven and A. Meyerowitz, *Tiling the integers with translates of one finite set*,
  J. Algebra **212** (1999), 161–174, `doi:10.1006/jabr.1998.7628`.
-/

public section

namespace PaperLib.Combinatorics.GapTiling

/-! ### Unit-step rectangular path types and Nakamigawa height -/

/-- The 2D step multiset consisting of `k` horizontal unit steps `(1, 0)` and `ℓ` vertical unit
steps `(0, 1)`. -/
def unitRectStepType (k ℓ : ℕ) : Multiset (ℤ × ℤ) :=
  Multiset.replicate k (1, 0) + Multiset.replicate ℓ (0, 1)

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.unitRectStepType`. -/
theorem unitRectStepType_def (k ℓ : ℕ) :
    unitRectStepType k ℓ = Multiset.replicate k (1, 0) + Multiset.replicate ℓ (0, 1) := by rfl

/-- The cardinality of `unitRectStepType k ℓ` is `k + ℓ`. -/
@[simp, grind =]
theorem card_unitRectStepType (k ℓ : ℕ) : (unitRectStepType k ℓ).card = k + ℓ := by
  rw [unitRectStepType_def, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]

/-- Nakamigawa's closed-form rectangular height `(m - k) * (k + ℓ + 1)` for tiling a rectangle of
width `m` by monotone lattice paths of step multiset `unitRectStepType k ℓ`. -/
def nakamigawaHeight (k ℓ m : ℕ) : ℕ := (m - k) * (k + ℓ + 1)

/-- Definitional unfolding of `PaperLib.Combinatorics.GapTiling.nakamigawaHeight`. -/
theorem nakamigawaHeight_def (k ℓ m : ℕ) :
    nakamigawaHeight k ℓ m = (m - k) * (k + ℓ + 1) := by rfl

/-- When `k < m`, the Nakamigawa height `(m - k) * (k + ℓ + 1)` is strictly positive. -/
theorem nakamigawaHeight_pos {k ℓ m : ℕ} (hkm : k < m) : 0 < nakamigawaHeight k ℓ m := by
  rw [nakamigawaHeight_def]
  exact Nat.mul_pos (Nat.sub_pos_of_lt hkm) (Nat.succ_pos _)

/-! ### Private staircase path and column-profile machinery -/

private lemma isMonotonePath_singleton (a : ℤ × ℤ) : IsMonotonePath [a] :=
  isMonotonePath_iff.mpr ⟨List.cons_ne_nil _ _, fun _ hi ↦ absurd hi (by simp)⟩

private lemma isMonotonePath_cons_cons {a b : ℤ × ℤ} {L : List (ℤ × ℤ)} :
    IsMonotonePath (a :: b :: L) ↔ (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∧ IsMonotonePath (b :: L) := by
  rw [isMonotonePath_iff, isMonotonePath_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨h 0 (by simp), List.cons_ne_nil _ _, fun i hi ↦ ?_⟩,
    fun ⟨hab, _, h⟩ ↦ ⟨List.cons_ne_nil _ _, fun i hi ↦ ?_⟩⟩
  · have hi' : (i + 1) + 1 < (a :: b :: L).length := by
      simp only [List.length_cons] at hi ⊢; omega
    have hstep := h (i + 1) hi'
    rwa [List.getElem_cons_succ, List.getElem_cons_succ] at hstep
  · cases i with
    | zero => exact hab
    | succ j =>
      have hj' : j + 1 < (b :: L).length := by simp only [List.length_cons] at hi ⊢; omega
      simpa only [List.getElem_cons_succ] using h j hj'

private def vertPrepend (x a : ℕ) : ℕ → List (ℤ × ℤ) → List (ℤ × ℤ)
  | 0, L => ((x : ℤ), (a : ℤ)) :: L
  | n + 1, L => ((x : ℤ), (a : ℤ)) :: vertPrepend x (a + 1) n L

private lemma vertPrepend_ne_nil (x a n : ℕ) (L : List (ℤ × ℤ)) :
    vertPrepend x a n L ≠ [] := by cases n <;> simp [vertPrepend]

private lemma head_vertPrepend (x a n : ℕ) (L : List (ℤ × ℤ)) :
    (vertPrepend x a n L).head (vertPrepend_ne_nil x a n L) = ((x : ℤ), (a : ℤ)) := by
  cases n <;> rfl

private lemma mem_vertPrepend {x a n : ℕ} {L : List (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ vertPrepend x a n L ↔
      (p.1 = (x : ℤ) ∧ (a : ℤ) ≤ p.2 ∧ p.2 ≤ ((a + n : ℕ) : ℤ)) ∨ p ∈ L := by
  induction n generalizing a with
  | zero =>
    simp only [vertPrepend, List.mem_cons, add_zero]
    refine or_congr_left ⟨fun h ↦ by subst h; exact ⟨rfl, le_rfl, le_rfl⟩,
      fun ⟨h1, h2, h3⟩ ↦ Prod.ext h1 (le_antisymm h3 h2)⟩
  | succ n ih =>
    simp only [vertPrepend, List.mem_cons, ih, ← or_assoc]
    refine or_congr_left ⟨?_, ?_⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨rfl, le_rfl, by push_cast; omega⟩
      · exact ⟨h1, by push_cast at h2; omega, by push_cast at h3 ⊢; omega⟩
    · rintro ⟨h1, h2, h3⟩
      exact if heq : p.2 = (a : ℤ) then Or.inl (Prod.ext h1 heq)
        else Or.inr ⟨h1, by push_cast; omega, by push_cast at h3 ⊢; omega⟩

private lemma nodup_vertPrepend {x a n : ℕ} {L : List (ℤ × ℤ)} (hL : L.Nodup)
    (hx : ∀ q ∈ L, (x : ℤ) < q.1) : (vertPrepend x a n L).Nodup := by
  induction n generalizing a with
  | zero =>
    exact List.nodup_cons.mpr ⟨fun hm ↦ lt_irrefl (x : ℤ) (hx _ hm), hL⟩
  | succ n ih =>
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, ih⟩
    rcases mem_vertPrepend.mp hm with ⟨-, hle, -⟩ | hmL
    · push_cast at hle; omega
    · exact lt_irrefl (x : ℤ) (hx _ hmL)

private lemma isMonotonePath_vertPrepend_nil (x a n : ℕ) :
    IsMonotonePath (vertPrepend x a n []) := by
  induction n generalizing a with
  | zero => exact isMonotonePath_singleton _
  | succ n ih =>
    have hhead := head_vertPrepend x (a + 1) n []
    cases hEq : vertPrepend x (a + 1) n [] with
    | nil => exact absurd hEq (vertPrepend_ne_nil _ _ _ _)
    | cons b ys =>
      have hb : b = ((x : ℤ), ((a + 1 : ℕ) : ℤ)) := by simpa [hEq] using hhead
      rw [vertPrepend, hEq]
      exact isMonotonePath_cons_cons.mpr
        ⟨by subst hb; exact ⟨le_rfl, by push_cast; omega⟩, by simpa [hEq] using ih (a + 1)⟩

private lemma isMonotonePath_vertPrepend {x a n : ℕ} {L : List (ℤ × ℤ)} (hL : L ≠ [])
    (hm : IsMonotonePath L)
    (hlink : (x : ℤ) ≤ (L.head hL).1 ∧ ((a + n : ℕ) : ℤ) ≤ (L.head hL).2) :
    IsMonotonePath (vertPrepend x a n L) := by
  induction n generalizing a with
  | zero =>
    cases L with
    | nil => exact absurd rfl hL
    | cons b ys => exact isMonotonePath_cons_cons.mpr ⟨by simpa using hlink, hm⟩
  | succ n ih =>
    have hih := ih (a := a + 1) ⟨hlink.1, by have := hlink.2; push_cast at this ⊢; omega⟩
    have hhead := head_vertPrepend x (a + 1) n L
    cases hEq : vertPrepend x (a + 1) n L with
    | nil => exact absurd hEq (vertPrepend_ne_nil _ _ _ _)
    | cons b ys =>
      have hb : b = ((x : ℤ), ((a + 1 : ℕ) : ℤ)) := by simpa [hEq] using hhead
      rw [vertPrepend, hEq]
      exact isMonotonePath_cons_cons.mpr
        ⟨by subst hb; exact ⟨le_rfl, by push_cast; omega⟩, by simpa [hEq] using hih⟩

private lemma consecutiveSteps_vertPrepend_nil (x a n : ℕ) :
    consecutiveSteps (vertPrepend x a n []) = Multiset.replicate n (0, 1) := by
  induction n generalizing a with
  | zero => simp [vertPrepend, consecutiveSteps_singleton]
  | succ n ih =>
    have hhead := head_vertPrepend x (a + 1) n []
    have hih := ih (a + 1)
    cases hEq : vertPrepend x (a + 1) n [] with
    | nil => exact absurd hEq (vertPrepend_ne_nil _ _ _ _)
    | cons b ys =>
      have hb : b = ((x : ℤ), ((a + 1 : ℕ) : ℤ)) := by simpa [hEq] using hhead
      rw [vertPrepend, hEq, consecutiveSteps_cons_cons, ← hEq, hih, hb, Multiset.replicate_succ]
      rw [show (((x : ℤ), ((a + 1 : ℕ) : ℤ)) - ((x : ℤ), (a : ℤ))) = (0, 1) from
        Prod.ext (by simp) (by simp)]

private lemma consecutiveSteps_vertPrepend {x a n : ℕ} {L : List (ℤ × ℤ)} (hL : L ≠ []) :
    consecutiveSteps (vertPrepend x a n L) =
      (L.head hL - ((x : ℤ), ((a + n : ℕ) : ℤ))) ::ₘ
        (Multiset.replicate n (0, 1) + consecutiveSteps L) := by
  induction n generalizing a with
  | zero =>
    cases L with
    | nil => exact absurd rfl hL
    | cons b ys => simp [vertPrepend, consecutiveSteps_cons_cons]
  | succ n ih =>
    have hhead := head_vertPrepend x (a + 1) n L
    have hih := ih (a := a + 1)
    cases hEq : vertPrepend x (a + 1) n L with
    | nil => exact absurd hEq (vertPrepend_ne_nil _ _ _ _)
    | cons b ys =>
      have hb : b = ((x : ℤ), ((a + 1 : ℕ) : ℤ)) := by simpa [hEq] using hhead
      rw [vertPrepend, hEq, consecutiveSteps_cons_cons, ← hEq, hih, hb,
        show a + 1 + n = a + (n + 1) by omega,
        show (((x : ℤ), ((a + 1 : ℕ) : ℤ)) - ((x : ℤ), (a : ℤ))) = (0, 1) from
          Prod.ext (by simp) (by simp),
        Multiset.cons_swap, ← Multiset.cons_add, ← Multiset.replicate_succ]

private def stairList (c : ℕ) (y : ℕ → ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => vertPrepend c (y 0) (y 1 - y 0) []
  | k + 1 => vertPrepend c (y 0) (y 1 - y 0) (stairList (c + 1) (fun i ↦ y (i + 1)) k)

private lemma stairList_ne_nil (c : ℕ) (y : ℕ → ℕ) (k : ℕ) : stairList c y k ≠ [] := by
  cases k <;> exact vertPrepend_ne_nil _ _ _ _

private lemma head_stairList (c : ℕ) (y : ℕ → ℕ) (k : ℕ) :
    (stairList c y k).head (stairList_ne_nil c y k) = ((c : ℤ), (y 0 : ℤ)) := by
  cases k <;> exact head_vertPrepend _ _ _ _

private lemma mem_stairList {c : ℕ} {y : ℕ → ℕ} {k : ℕ} (hy : ∀ i ≤ k, y i ≤ y (i + 1))
    {p : ℤ × ℤ} :
    p ∈ stairList c y k ↔
      ∃ i ≤ k, p.1 = ((c + i : ℕ) : ℤ) ∧ (y i : ℤ) ≤ p.2 ∧ p.2 ≤ (y (i + 1) : ℤ) := by
  induction k generalizing c y with
  | zero =>
    simp only [stairList, mem_vertPrepend, List.not_mem_nil, or_false,
      Nat.add_sub_of_le (hy 0 le_rfl), nonpos_iff_eq_zero, exists_eq_left, add_zero]
  | succ k ih =>
    have hy' : ∀ i ≤ k, y (i + 1) ≤ y (i + 2) := fun i hi ↦ hy (i + 1) (Nat.succ_le_succ hi)
    simp only [stairList, mem_vertPrepend, ih hy', Nat.add_sub_of_le (hy 0 (Nat.zero_le _))]
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩)
      · exact ⟨0, Nat.zero_le _, by simpa using h1, h2, h3⟩
      · exact ⟨i + 1, Nat.succ_le_succ hi, by push_cast at h1 ⊢; omega, h2, h3⟩
    · rintro ⟨i, hi, h1, h2, h3⟩
      cases i with
      | zero => exact Or.inl ⟨by simpa using h1, h2, h3⟩
      | succ j => exact Or.inr ⟨j, Nat.le_of_succ_le_succ hi, by push_cast at h1 ⊢; omega, h2, h3⟩

private lemma nodup_stairList (c : ℕ) (y : ℕ → ℕ) {k : ℕ} (hy : ∀ i ≤ k, y i ≤ y (i + 1)) :
    (stairList c y k).Nodup := by
  induction k generalizing c y with
  | zero => exact nodup_vertPrepend List.nodup_nil (fun _ h ↦ absurd h (List.not_mem_nil))
  | succ k ih =>
    have hy' : ∀ i ≤ k, y (i + 1) ≤ y (i + 2) := fun i hi ↦ hy (i + 1) (Nat.succ_le_succ hi)
    refine nodup_vertPrepend (ih (c + 1) _ hy') fun q hq ↦ ?_
    obtain ⟨i, -, hx, -, -⟩ := (mem_stairList hy').mp hq
    rw [hx]; push_cast; omega

private lemma isMonotonePath_stairList (c : ℕ) (y : ℕ → ℕ) {k : ℕ}
    (hy : ∀ i ≤ k, y i ≤ y (i + 1)) : IsMonotonePath (stairList c y k) := by
  induction k generalizing c y with
  | zero => exact isMonotonePath_vertPrepend_nil _ _ _
  | succ k ih =>
    have hy' : ∀ i ≤ k, y (i + 1) ≤ y (i + 2) := fun i hi ↦ hy (i + 1) (Nat.succ_le_succ hi)
    refine isMonotonePath_vertPrepend (stairList_ne_nil _ _ _) (ih (c + 1) _ hy') ?_
    rw [head_stairList, Nat.add_sub_of_le (hy 0 (Nat.zero_le _))]
    exact ⟨by push_cast; omega, le_rfl⟩

private lemma y_le_of_mono {y : ℕ → ℕ} {k : ℕ} (hy : ∀ i ≤ k, y i ≤ y (i + 1)) :
    ∀ j ≤ k + 1, y 0 ≤ y j := fun j hj ↦ by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (hy j (Nat.lt_succ_iff.mp hj))

private lemma consecutiveSteps_stairList (c : ℕ) (y : ℕ → ℕ) {k : ℕ}
    (hy : ∀ i ≤ k, y i ≤ y (i + 1)) :
    consecutiveSteps (stairList c y k) =
      Multiset.replicate k (1, 0) + Multiset.replicate (y (k + 1) - y 0) (0, 1) := by
  induction k generalizing c y with
  | zero => simp [stairList, consecutiveSteps_vertPrepend_nil]
  | succ k ih =>
    have hy' : ∀ i ≤ k, y (i + 1) ≤ y (i + 2) := fun i hi ↦ hy (i + 1) (Nat.succ_le_succ hi)
    have hy0 : y 0 ≤ y 1 := hy 0 (Nat.zero_le _)
    have hy1 : y 1 ≤ y (k + 2) := y_le_of_mono hy' (k + 1) le_rfl
    rw [stairList, consecutiveSteps_vertPrepend (stairList_ne_nil _ _ _), head_stairList,
      Nat.add_sub_of_le hy0, ih (c + 1) _ hy']
    have hstep : (((c + 1 : ℕ) : ℤ), (y 1 : ℤ)) - ((c : ℤ), (y 1 : ℤ)) = (1, 0) :=
      Prod.ext (by simp) (by simp)
    rw [hstep, add_left_comm (Multiset.replicate (y 1 - y 0) (0, 1)), ← Multiset.replicate_add,
      show (y 1 - y 0) + (y (k + 2) - y 1) = y (k + 2) - y 0 by omega, ← Multiset.cons_add,
      ← Multiset.replicate_succ]

/-! ### Column-height regions and single-step path attachment -/

private def profileRegion (m : ℕ) (h : ℕ → ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range m).biUnion fun j ↦ {(j : ℤ)} ×ˢ Finset.Ico 0 (h j : ℤ)

private lemma mem_profileRegion {m : ℕ} {h : ℕ → ℕ} {p : ℤ × ℤ} :
    p ∈ profileRegion m h ↔ ∃ j < m, p.1 = (j : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (h j : ℤ) := by
  simp only [profileRegion, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_Ico]

private lemma profileRegion_congr {m : ℕ} {h₁ h₂ : ℕ → ℕ} (heq : ∀ j < m, h₁ j = h₂ j) :
    profileRegion m h₁ = profileRegion m h₂ := by
  ext p; simp only [mem_profileRegion]
  exact ⟨fun ⟨j, hj, h1, h2, h3⟩ ↦ ⟨j, hj, h1, h2, heq j hj ▸ h3⟩,
    fun ⟨j, hj, h1, h2, h3⟩ ↦ ⟨j, hj, h1, h2, heq j hj ▸ h3⟩⟩

private lemma profileRegion_zero (m : ℕ) : profileRegion m (fun _ ↦ 0) = ∅ := by
  ext p; simp only [mem_profileRegion, Nat.cast_zero, Finset.notMem_empty, iff_false, not_exists]
  rintro j ⟨-, -, h0, hlt⟩; omega

private lemma profileRegion_const (m H : ℕ) : profileRegion m (fun _ ↦ H) = rectRegion m H := by
  ext p; rw [mem_profileRegion, mem_rectRegion]
  refine ⟨fun ⟨_, _, _, h2, h3⟩ ↦ ⟨by omega, by omega, h2, h3⟩, fun ⟨_, _, hy0, hyH⟩ ↦ ?_⟩
  refine ⟨p.1.toNat, ?_, ?_, hy0, hyH⟩ <;> omega

private lemma tilesLatticeRegion_empty (T : Multiset (ℤ × ℤ)) : TilesLatticeRegion T ∅ :=
  tilesLatticeRegion_iff.mpr ⟨Finpartition.empty _, fun _ hp ↦ absurd hp (by simp)⟩

private lemma TilesLatticeRegion.union_path {T : Multiset (ℤ × ℤ)} {B S : Finset (ℤ × ℤ)}
    (hB : TilesLatticeRegion T B) (hS : IsPathOfType T S) (hdisj : Disjoint B S) :
    TilesLatticeRegion T (B ∪ S) := by
  classical
  rw [tilesLatticeRegion_iff] at hB ⊢
  rcases hB with ⟨P, hP⟩
  have hpw : Set.PairwiseDisjoint ((insert S P.parts : Finset (Finset (ℤ × ℤ))) :
      Set (Finset (ℤ × ℤ))) id := fun A hA C hC hAC ↦ by
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hA hC
    rcases hA with rfl | hA <;> rcases hC with rfl | hC
    · exact absurd rfl hAC
    · exact (hdisj.mono_left (P.le hC)).symm
    · exact hdisj.mono_left (P.le hA)
    · exact P.disjoint hA hC hAC
  refine ⟨{ parts := insert S P.parts
            supIndep := (Finset.supIndep_iff_pairwiseDisjoint).mpr hpw
            sup_parts := by rw [Finset.sup_insert, P.sup_parts]; exact Finset.union_comm S B
            bot_notMem := by simp [hS.nonempty.ne_empty.symm] },
    fun part hp ↦ (Finset.mem_insert.mp hp).elim (· ▸ hS) (hP part)⟩

private def stepY (k ℓ c : ℕ) (h : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ k then h (c + i) else h c + ℓ

private def stepPath (k ℓ c : ℕ) (h : ℕ → ℕ) : Finset (ℤ × ℤ) :=
  (stairList c (stepY k ℓ c h) k).toFinset

private def stepProfile (k ℓ c : ℕ) (h : ℕ → ℕ) (j : ℕ) : ℕ :=
  if c ≤ j ∧ j < c + k then h (j + 1) + 1
  else if j = c + k then h c + ℓ + 1
  else h j

private lemma stepY_mono {k ℓ c : ℕ} {h : ℕ → ℕ}
    (hmono : ∀ i < k, h (c + i) ≤ h (c + i + 1)) (hspan : h (c + k) ≤ h c + ℓ) :
    ∀ i ≤ k, stepY k ℓ c h i ≤ stepY k ℓ c h (i + 1) := fun i hi ↦ by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · simp [stepY, hspan]
  · simp only [stepY, show i ≤ k from hi, show i + 1 ≤ k by omega, ↓reduceIte]
    exact hmono i hlt

private lemma isPathOfType_stepPath {k ℓ c : ℕ} {h : ℕ → ℕ}
    (hmono : ∀ i < k, h (c + i) ≤ h (c + i + 1)) (hspan : h (c + k) ≤ h c + ℓ) :
    IsPathOfType (unitRectStepType k ℓ) (stepPath k ℓ c h) := by
  have hy := stepY_mono hmono hspan
  refine isPathOfType_iff.mpr ⟨stairList c (stepY k ℓ c h) k, isMonotonePath_stairList c _ hy,
    nodup_stairList c _ hy, fun _ ↦ (List.mem_toFinset).symm, ?_⟩
  rw [consecutiveSteps_stairList c _ hy, unitRectStepType_def,
    show stepY k ℓ c h (k + 1) - stepY k ℓ c h 0 = ℓ by simp [stepY]]

private lemma disjoint_profileRegion_stepPath {m k ℓ c : ℕ} {h : ℕ → ℕ}
    (hmono : ∀ i < k, h (c + i) ≤ h (c + i + 1)) (hspan : h (c + k) ≤ h c + ℓ) :
    Disjoint (profileRegion m h) (stepPath k ℓ c h) := by
  have hy := stepY_mono hmono hspan
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases mem_profileRegion.mp hp₁ with ⟨j, -, hj1, -, hj3⟩
  rcases (mem_stairList hy).mp (List.mem_toFinset.mp hp₂) with ⟨i, hi, hi1, hi2, -⟩
  have hji : j = c + i := Int.ofNat.inj (hj1.symm.trans hi1)
  subst hji; simp only [stepY, hi, ↓reduceIte] at hi2; omega

private lemma profileRegion_union_stepPath {m k ℓ c : ℕ} {h : ℕ → ℕ} (hck : c + k < m)
    (hmono : ∀ i < k, h (c + i) ≤ h (c + i + 1)) (hspan : h (c + k) ≤ h c + ℓ) :
    profileRegion m h ∪ stepPath k ℓ c h = profileRegion m (stepProfile k ℓ c h) := by
  have hy := stepY_mono hmono hspan
  ext p
  simp only [Finset.mem_union, mem_profileRegion, stepPath, List.mem_toFinset, mem_stairList hy]
  refine ⟨?_, ?_⟩
  · rintro (⟨j, hj, h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩)
    · refine ⟨j, hj, h1, h2, lt_of_lt_of_le h3 ?_⟩
      simp only [stepProfile]
      split_ifs with hc₁ hc₂
      · have := hmono (j - c) (by omega)
        rw [show c + (j - c) = j by omega] at this
        exact Nat.cast_le.mpr (by omega)
      · subst hc₂; exact Nat.cast_le.mpr (by omega)
      · exact le_rfl
    · refine ⟨c + i, by omega, h1, by simp only [stepY, hi, ↓reduceIte] at h2; omega, ?_⟩
      rcases eq_or_lt_of_le hi with hik | hlt
      · rw [hik] at h3 ⊢
        simp only [stepY, show ¬(k + 1 ≤ k) by omega] at h3
        simp only [stepProfile]; split_ifs <;> (push_cast at h3 ⊢; omega)
      · simp only [stepY, show i + 1 ≤ k by omega, ↓reduceIte] at h3
        rw [← Nat.add_assoc] at h3
        simp only [stepProfile]; split_ifs <;> (push_cast at h3 ⊢; omega)
  · rintro ⟨j, hj, h1, h2, h3⟩
    by_cases hlt : p.2 < (h j : ℤ)
    · exact Or.inl ⟨j, hj, h1, h2, hlt⟩
    · push Not at hlt
      by_cases hc₁ : c ≤ j ∧ j < c + k
      · simp only [stepProfile, hc₁, and_self, ↓reduceIte] at h3
        refine Or.inr ⟨j - c, by omega, by omega, ?_, ?_⟩
        · simpa only [stepY, show j - c ≤ k by omega, ↓reduceIte,
            show c + (j - c) = j by omega] using hlt
        · simp only [stepY, show j - c + 1 ≤ k by omega, ↓reduceIte,
            show c + (j - c + 1) = j + 1 by omega]
          push_cast at h3 ⊢; omega
      · by_cases hc₂ : j = c + k
        · subst hc₂
          simp only [stepProfile, hc₁, ↓reduceIte] at h3
          refine Or.inr ⟨k, le_rfl, h1, by simpa only [stepY, le_rfl, ↓reduceIte] using hlt, ?_⟩
          simp only [stepY, show ¬(k + 1 ≤ k) by omega, ↓reduceIte]
          push_cast at h3 ⊢; omega
        · simp only [stepProfile, hc₁, hc₂, ↓reduceIte] at h3; omega

private lemma tilesLatticeRegion_stepProfile {m k ℓ c : ℕ} {h : ℕ → ℕ} (hck : c + k < m)
    (hmono : ∀ i < k, h (c + i) ≤ h (c + i + 1)) (hspan : h (c + k) ≤ h c + ℓ)
    (htile : TilesLatticeRegion (unitRectStepType k ℓ) (profileRegion m h)) :
    TilesLatticeRegion (unitRectStepType k ℓ) (profileRegion m (stepProfile k ℓ c h)) := by
  rw [← profileRegion_union_stepPath hck hmono hspan]
  exact htile.union_path (isPathOfType_stepPath hmono hspan)
    (disjoint_profileRegion_stepPath hmono hspan)

/-! ### Full round operator, round invariant, and cyclic period evaluation -/

private def RoundInv (k ℓ m : ℕ) (h : ℕ → ℕ) : Prop :=
  (∀ i j, i ≤ j → j < m → h i ≤ h j) ∧ h (m - 1) ≤ h 0 + (ℓ - (m - 1 - k))

private def partialProfile (k ℓ m : ℕ) (h : ℕ → ℕ) (r j : ℕ) : ℕ :=
  if j < m - k - r then h j else if j < m - r then h (j + r) + r else h (j - k) + (ℓ + 1)

private def roundProfile (k ℓ m : ℕ) (h : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < k then h (j + (m - k)) + (m - k) else h (j - k) + (ℓ + 1)

private lemma partialProfile_zero_eq {k ℓ m : ℕ} (h : ℕ → ℕ) {j : ℕ} (hj : j < m) :
    partialProfile k ℓ m h 0 j = h j := by
  simp only [partialProfile, Nat.sub_zero, add_zero, hj, ↓reduceIte, ite_self]

private lemma partialProfile_full_eq (k ℓ m : ℕ) (hm_lo : k ≤ m) (h : ℕ → ℕ) (j : ℕ) :
    partialProfile k ℓ m h (m - k) j = roundProfile k ℓ m h j := by
  simp only [partialProfile, roundProfile, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte,
    Nat.sub_sub_self hm_lo]

private lemma stepProfile_partialProfile_eq {k ℓ m : ℕ} {h : ℕ → ℕ} {r : ℕ}
    (hm_lo : k + 1 ≤ m) (hr : r + 1 ≤ m - k) {j : ℕ} (hj : j < m) :
    stepProfile k ℓ (m - k - 1 - r) (partialProfile k ℓ m h r) j =
      partialProfile k ℓ m h (r + 1) j := by
  set c := m - k - 1 - r
  simp only [stepProfile, partialProfile, show m - k - r = c + 1 by omega,
    show m - k - (r + 1) = c by omega, show m - r = c + k + 1 by omega,
    show m - (r + 1) = c + k by omega]
  have hjr : j + 1 + r = j + (r + 1) := by omega
  have hsubk : (c + k) - k = c := by omega
  split_ifs <;> first | omega | (rw [hjr]; omega) | (subst_vars; rw [hsubk]; omega)

private lemma tilesLatticeRegion_partialProfile {k ℓ m : ℕ} (hk : 0 < k)
    (hm_lo : k + 1 ≤ m) (hm_hi : m ≤ k + ℓ + 1) {h : ℕ → ℕ} (hinv : RoundInv k ℓ m h)
    (htile : TilesLatticeRegion (unitRectStepType k ℓ) (profileRegion m h)) :
    ∀ r ≤ m - k,
      TilesLatticeRegion (unitRectStepType k ℓ) (profileRegion m (partialProfile k ℓ m h r)) := by
  intro r hr
  induction r with
  | zero => rwa [profileRegion_congr (fun j hj ↦ partialProfile_zero_eq h hj)]
  | succ r ih =>
    set c := m - k - 1 - r
    have hc1 : m - k - r = c + 1 := by omega
    have hmr : m - r = c + k + 1 := by omega
    have hmono : ∀ i < k,
        partialProfile k ℓ m h r (c + i) ≤ partialProfile k ℓ m h r (c + i + 1) := fun i hi ↦ by
      simp only [partialProfile, hc1, hmr]
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
      · simp only [add_zero, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false,
          show c + 1 < c + k + 1 by omega]
        exact (hinv.1 c (c + 1 + r) (by omega) (by omega)).trans (Nat.le_add_right _ _)
      · simp only [show ¬(c + i < c + 1) by omega, show c + i < c + k + 1 by omega,
          show ¬(c + i + 1 < c + 1) by omega, show c + i + 1 < c + k + 1 by omega, ↓reduceIte]
        have := hinv.1 (c + i + r) (c + i + 1 + r) (by omega) (by omega); omega
    have hspan : partialProfile k ℓ m h r (c + k) ≤ partialProfile k ℓ m h r c + ℓ := by
      simp only [partialProfile, hc1, hmr, show ¬(c + k < c + 1) by omega,
        show c + k < c + k + 1 by omega, show c < c + 1 by omega, ↓reduceIte,
        show c + k + r = m - 1 by omega]
      have := hinv.1 0 c (Nat.zero_le _) (by omega)
      have := hinv.2; omega
    have hstep :=
      tilesLatticeRegion_stepProfile (by omega : c + k < m) hmono hspan (ih (by omega))
    rwa [profileRegion_congr (fun j hj ↦ stepProfile_partialProfile_eq hm_lo hr hj)] at hstep

private lemma tilesLatticeRegion_roundProfile {k ℓ m : ℕ} (hk : 0 < k)
    (hm_lo : k + 1 ≤ m) (hm_hi : m ≤ k + ℓ + 1) {h : ℕ → ℕ} (hinv : RoundInv k ℓ m h)
    (htile : TilesLatticeRegion (unitRectStepType k ℓ) (profileRegion m h)) :
    TilesLatticeRegion (unitRectStepType k ℓ) (profileRegion m (roundProfile k ℓ m h)) := by
  have hfull := tilesLatticeRegion_partialProfile hk hm_lo hm_hi hinv htile (m - k) le_rfl
  rwa [profileRegion_congr (fun j _ ↦ partialProfile_full_eq k ℓ m (by omega) h j)] at hfull

private lemma roundInv_zero (k ℓ m : ℕ) : RoundInv k ℓ m (fun _ ↦ 0) :=
  ⟨fun _ _ _ _ ↦ le_rfl, Nat.zero_le _⟩

private lemma roundInv_roundProfile {k ℓ m : ℕ} (hk : 0 < k)
    (hm_lo : k + 1 ≤ m) (hm_hi : m ≤ k + ℓ + 1) {h : ℕ → ℕ} (hinv : RoundInv k ℓ m h) :
    RoundInv k ℓ m (roundProfile k ℓ m h) := by
  refine ⟨fun i j hij hjm ↦ ?_, ?_⟩
  · simp only [roundProfile]
    by_cases hjk : j < k
    · simp only [show i < k by omega, hjk, ↓reduceIte]
      have := hinv.1 (i + (m - k)) (j + (m - k)) (by omega) (by omega); omega
    · by_cases hik : i < k
      · simp only [hik, hjk, ↓reduceIte]
        have := hinv.1 (i + (m - k)) (m - 1) (by omega) (by omega)
        have := hinv.1 0 (j - k) (Nat.zero_le _) (by omega)
        have := hinv.2; omega
      · simp only [hik, hjk, ↓reduceIte]
        have := hinv.1 (i - k) (j - k) (by omega) (by omega); omega
  · simp only [roundProfile, show ¬(m - 1 < k) by omega, hk, ↓reduceIte, zero_add]
    have := hinv.1 (m - 1 - k) (m - k) (by omega) (by omega); omega

private def stepCost (k ℓ m j : ℕ) : ℕ := if j < k then m - k else ℓ + 1

private lemma roundProfile_eq_mod_add {k ℓ m : ℕ} (hm_lo : k ≤ m) (f : ℕ → ℕ) {j : ℕ}
    (hj : j < m) :
    roundProfile k ℓ m f j = f ((j + (m - k)) % m) + stepCost k ℓ m j := by
  simp only [roundProfile, stepCost]
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte, Nat.mod_eq_of_lt (by omega : j + (m - k) < m)]
  · simp only [hjk, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ j + (m - k)), show j + (m - k) - m = j - k by omega,
      Nat.mod_eq_of_lt (by omega)]

private lemma iterate_roundProfile_zero {k ℓ m : ℕ} (hm_lo : k + 1 ≤ m) :
    ∀ (t : ℕ) {j : ℕ}, j < m →
      ((roundProfile k ℓ m)^[t] (fun _ ↦ 0)) j =
        ∑ s ∈ Finset.range t, stepCost k ℓ m ((j + s * (m - k)) % m) := by
  have hm_pos : 0 < m := by omega
  intro t; induction t with
  | zero => intro _ _; simp
  | succ t ih =>
    intro j hj
    rw [Function.iterate_succ_apply', roundProfile_eq_mod_add (by omega) _ hj,
      ih (Nat.mod_lt _ hm_pos), Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ congrArg (stepCost k ℓ m) ?_
      rw [Nat.mod_add_mod, Nat.add_assoc]; congr 2; ring
    · simp [Nat.mod_eq_of_lt hj]

private lemma sum_range_coprime_shift {n u : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n u)
    (q : ℕ) (F : ℕ → ℕ) :
    ∑ s ∈ Finset.range n, F ((q + s * u) % n) = ∑ y ∈ Finset.range n, F y := by
  let φ : ℕ → ℕ := fun s ↦ (q + s * u) % n
  have hinj : Set.InjOn φ (Finset.range n : Set ℕ) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
    have hs := Nat.ModEq.cancel_right_of_coprime hcop (Nat.ModEq.add_left_cancel' q heq)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] using hs
  have hsub : (Finset.range n).image φ ⊆ Finset.range n := fun _ hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨_, -, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have himg := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  rw [← Finset.sum_image hinj, himg]

private lemma sum_range_mul_mod (g n : ℕ) (G : ℕ → ℕ) :
    ∑ s ∈ Finset.range (g * n), G (s % n) = g * ∑ t ∈ Finset.range n, G t := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1; refine Finset.sum_congr rfl fun t ht ↦ congrArg G ?_
    rw [show g * n + t = t + n * g by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]

private lemma sum_range_ite_lt {m' k' : ℕ} (hk' : k' ≤ m') (A B : ℕ) :
    ∑ y ∈ Finset.range m', (if y < k' then A else B) = k' * A + (m' - k') * B := by
  conv_lhs => rw [← Nat.add_sub_of_le hk', Finset.sum_range_add]
  congr 1
  · rw [Finset.sum_congr rfl fun y hy ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hy) h]
    simp
  · rw [Finset.sum_congr rfl fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; simp

private lemma add_mul_mod_mul_left {g m' r₀ : ℕ} (hr₀ : r₀ < g) (hm' : 0 < m') (X : ℕ) :
    (r₀ + g * X) % (g * m') = r₀ + g * (X % m') := by
  have hlt : r₀ + g * (X % m') < g * m' := by
    have := Nat.succ_le_of_lt (Nat.mod_lt X hm'); nlinarith
  have heq : r₀ + g * X = (r₀ + g * (X % m')) + (g * m') * (X / m') := by
    conv_lhs => rw [← Nat.div_add_mod X m']
    ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma iterate_roundProfile_full {k ℓ m : ℕ} (hm_lo : k + 1 ≤ m) {j : ℕ} (hj : j < m) :
    ((roundProfile k ℓ m)^[m] (fun _ ↦ 0)) j = nakamigawaHeight k ℓ m := by
  rw [iterate_roundProfile_zero hm_lo m hj]
  let g := Nat.gcd m (m - k)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgm : g ∣ m := Nat.gcd_dvd_left m (m - k)
  have hgmk : g ∣ m - k := Nat.gcd_dvd_right m (m - k)
  have hgk : g ∣ k := show m - (m - k) = k by omega ▸ Nat.dvd_sub hgm hgmk
  let m' := m / g; let u := (m - k) / g; let k' := k / g
  have hm_eq : g * m' = m := Nat.mul_div_cancel' hgm
  have hmk_eq : g * u = m - k := Nat.mul_div_cancel' hgmk
  have hk_eq : g * k' = k := Nat.mul_div_cancel' hgk
  have hm'_pos : 0 < m' := by nlinarith
  have hk'_le : k' ≤ m' := by nlinarith
  have hcop : Nat.Coprime m' u := Nat.coprime_div_gcd_div_gcd hg_pos
  let q₀ := j / g; let r₀ := j % g
  have hr₀ : r₀ < g := Nat.mod_lt j hg_pos
  have hj_eq : r₀ + g * q₀ = j := by have := Nat.div_add_mod j g; dsimp [q₀, r₀]; omega
  have hterm : ∀ s : ℕ, stepCost k ℓ m ((j + s * (m - k)) % m) =
      if (q₀ + (s % m') * u) % m' < k' then m - k else ℓ + 1 := fun s ↦ by
    have hmod_eq : (j + s * (m - k)) % m = r₀ + g * ((q₀ + s * u) % m') := by
      rw [show j + s * (m - k) = r₀ + g * (q₀ + s * u) by rw [← hj_eq, ← hmk_eq]; ring,
        ← hm_eq, add_mul_mod_mul_left hr₀ hm'_pos]
    have hmod_per : (q₀ + s * u) % m' = (q₀ + (s % m') * u) % m' := by
      conv_lhs => rw [← Nat.div_add_mod s m']
      rw [show q₀ + (m' * (s / m') + s % m') * u =
        (q₀ + (s % m') * u) + m' * ((s / m') * u) by ring, Nat.add_mul_mod_self_left]
    have hlt_iff : r₀ + g * ((q₀ + s * u) % m') < k ↔ (q₀ + (s % m') * u) % m' < k' := by
      rw [← hk_eq, hmod_per]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    simp only [stepCost, hmod_eq, hlt_iff]
  trans ∑ s ∈ Finset.range (g * m'), (if (q₀ + (s % m') * u) % m' < k' then m - k else ℓ + 1)
  · rw [hm_eq]; exact Finset.sum_congr rfl fun s _ ↦ hterm s
  · rw [sum_range_mul_mod g m' (fun t ↦ if (q₀ + t * u) % m' < k' then m - k else ℓ + 1),
      sum_range_coprime_shift hm'_pos hcop q₀ (fun y ↦ if y < k' then m - k else ℓ + 1),
      sum_range_ite_lt hk'_le (m - k) (ℓ + 1), nakamigawaHeight_def]
    have hsub_mul : g * (m' - k') = m - k := by rw [Nat.mul_sub_left_distrib, hm_eq, hk_eq]
    calc g * (k' * (m - k) + (m' - k') * (ℓ + 1))
        = (g * k') * (m - k) + (g * (m' - k')) * (ℓ + 1) := by ring
      _ = k * (m - k) + (m - k) * (ℓ + 1) := by rw [hk_eq, hsub_mul]
      _ = (m - k) * (k + ℓ + 1) := by ring

/-! ### Constructive rectangular path tilings -/

/-- For positive step counts `k, ℓ ≥ 1` and any width `m` in `[k + 1, k + ℓ + 1]`, the rectangle
`rectRegion m (nakamigawaHeight k ℓ m)` is tiled by monotone lattice paths of step multiset
`unitRectStepType k ℓ`. -/
theorem tilesRect_unitRectStepType_nakamigawaHeight {k ℓ m : ℕ}
    (hk : 0 < k) (hℓ : 0 < ℓ) (hm_lo : k + 1 ≤ m) (hm_hi : m ≤ k + ℓ + 1) :
    TilesRect (unitRectStepType k ℓ) m (nakamigawaHeight k ℓ m) := by
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.succ_pos k) hm_lo
  have hH_pos : 0 < nakamigawaHeight k ℓ m := by
    rw [nakamigawaHeight_def]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hm_lo) (Nat.add_pos_left (Nat.add_pos_right k hℓ) 1)
  have hiter : ∀ t : ℕ,
      RoundInv k ℓ m ((roundProfile k ℓ m)^[t] (fun _ ↦ 0)) ∧
        TilesLatticeRegion (unitRectStepType k ℓ)
          (profileRegion m ((roundProfile k ℓ m)^[t] (fun _ ↦ 0))) := fun t ↦ by
    induction t with
    | zero =>
      rw [Function.iterate_zero_apply, profileRegion_zero]
      exact ⟨roundInv_zero k ℓ m, tilesLatticeRegion_empty _⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨roundInv_roundProfile hk hm_lo hm_hi ih.1,
        tilesLatticeRegion_roundProfile hk hm_lo hm_hi ih.1 ih.2⟩
  have htile := (hiter m).2
  rw [profileRegion_congr (fun _ hj ↦ iterate_roundProfile_full hm_lo hj),
    profileRegion_const] at htile
  exact tilesRect_iff.mpr ⟨hm_pos, hH_pos, htile⟩

/-- For positive step counts `k, ℓ ≥ 1` and any width `m` in `[k + 1, k + ℓ + 1]`, there exists a
positive height `H` such that `rectRegion m H` is tiled by monotone lattice paths of step multiset
`unitRectStepType k ℓ`. -/
theorem exists_tilesRect_unitRectStepType {k ℓ m : ℕ}
    (hk : 0 < k) (hℓ : 0 < ℓ) (hm_lo : k + 1 ≤ m) (hm_hi : m ≤ k + ℓ + 1) :
    ∃ H : ℕ, 0 < H ∧ TilesRect (unitRectStepType k ℓ) m H :=
  ⟨nakamigawaHeight k ℓ m, nakamigawaHeight_pos hm_lo,
    tilesRect_unitRectStepType_nakamigawaHeight hk hℓ hm_lo hm_hi⟩

/-! ### Nakamigawa's linear-combination criterion and threshold corollaries -/

private lemma finset_prod_pos {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ i ∈ S, 0 < f i) :
    0 < ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    exact Nat.mul_pos (hf x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tilesRect_sum_mul {T : Multiset (ℤ × ℤ)} {H : ℕ} {S : Finset ℕ} {c w : ℕ → ℕ}
    (hw : ∀ i ∈ S, TilesRect T (w i) H) (hpos : 0 < ∑ i ∈ S, c i * w i) :
    TilesRect T (∑ i ∈ S, c i * w i) H := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hpos
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs] at hpos ⊢
    have hwx : TilesRect T (w x) H := hw x (Finset.mem_insert_self x s)
    have hws : ∀ i ∈ s, TilesRect T (w i) H := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    rcases eq_or_lt_of_le (Nat.zero_le (c x)) with hcx0 | hcx
    · rw [← hcx0, zero_mul, zero_add] at hpos ⊢; exact ih hws hpos
    · rcases eq_or_lt_of_le (Nat.zero_le (∑ i ∈ s, c i * w i)) with hs0 | hs
      · rw [← hs0, add_zero]; exact hwx.mul_width hcx
      · exact (hwx.mul_width hcx).add_width (ih hws hs)

/-- If consecutive integers `a` and `a + 1` both lie in the `ℕ`-span of `{k + 1, ..., k + ℓ + 1}`
and `a * p ≤ q ≤ (a + 1) * p` for positive integers `p, q, k, ℓ`, then the two-gap multiset
`Multiset.replicate k p + Multiset.replicate ℓ q` tiles some finite integer interval. -/
theorem tilesSomeInterval_twoGap_of_natLinearComb {p q k ℓ a : ℕ} {c₁ c₂ : ℕ → ℕ}
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hℓ : 0 < ℓ)
    (ha : a = ∑ i ∈ Finset.Icc 1 (ℓ + 1), c₁ i * (k + i))
    (ha1 : a + 1 = ∑ i ∈ Finset.Icc 1 (ℓ + 1), c₂ i * (k + i))
    (hlo : a * p ≤ q) (hhi : q ≤ (a + 1) * p) :
    TilesSomeInterval (Multiset.replicate k p + Multiset.replicate ℓ q) := by
  classical
  let I := Finset.Icc 1 (ℓ + 1)
  have ha1_pos : 0 < a + 1 := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hq hhi)
  have ha_pos : 0 < a := by
    obtain ⟨i₀, hi₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i ∈ I, c₂ i * (k + i) ≠ 0 by rw [← ha1]; omega)
    have hi₀_lo : 1 ≤ i₀ := (Finset.mem_Icc.mp hi₀).1
    have hci₀ : 1 ≤ c₂ i₀ := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])
    have hle_sum :=
      Finset.single_le_sum (f := fun i ↦ c₂ i * (k + i)) (fun _ _ ↦ Nat.zero_le _) hi₀
    have hk_le : k + 1 ≤ c₂ i₀ * (k + i₀) := by nlinarith
    rw [← ha1] at hle_sum; omega
  let H := ∏ i ∈ I, nakamigawaHeight k ℓ (k + i)
  have hrect_base : ∀ i ∈ I, TilesRect (unitRectStepType k ℓ) (k + i) H := fun i hi ↦ by
    obtain ⟨hi_lo, hi_hi⟩ := Finset.mem_Icc.mp hi
    have hbase := tilesRect_unitRectStepType_nakamigawaHeight hk hℓ
      (by omega : k + 1 ≤ k + i) (by omega : k + i ≤ k + ℓ + 1)
    have hK_pos : 0 < ∏ j ∈ I.erase i, nakamigawaHeight k ℓ (k + j) := finset_prod_pos fun j hj ↦
      nakamigawaHeight_pos (by have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1; omega)
    have hmul := hbase.mul_height hK_pos
    rwa [mul_comm, Finset.mul_prod_erase I (fun j ↦ nakamigawaHeight k ℓ (k + j)) hi] at hmul
  have hRect_a : TilesRect (unitRectStepType k ℓ) a H :=
    ha ▸ tilesRect_sum_mul hrect_base (ha ▸ ha_pos)
  have hRect_a1 : TilesRect (unitRectStepType k ℓ) (a + 1) H :=
    ha1 ▸ tilesRect_sum_mul hrect_base (ha1 ▸ ha1_pos)
  let Sx : Multiset ℕ := Multiset.replicate k 1
  have hSx_pos : ∀ d ∈ Sx, 0 < d := fun _ hd ↦ Multiset.eq_of_mem_replicate hd ▸ zero_lt_one
  have hSx_step : Sx.map (fun d : ℕ ↦ ((d : ℤ), (0 : ℤ))) +
      Multiset.replicate ℓ ((0 : ℤ), (1 : ℤ)) = unitRectStepType k ℓ := by
    simp [Sx, unitRectStepType_def]
  rw [← hSx_step] at hRect_a hRect_a1
  rw [tilesSomeInterval_iff_exists_tilesRange]
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · refine ⟨p * ((a + 1) * H), ?_⟩
    have hrange := (hRect_a1.to_tilesRange hSx_pos).scale hp
    rwa [show (Sx + Multiset.replicate ℓ (a + 1)).map (p * ·) =
      Multiset.replicate k p + Multiset.replicate ℓ ((a + 1) * p) by
      simp [Sx, Multiset.map_replicate, Nat.mul_comm p (a + 1)]] at hrange
  · have hpa : p * a ≤ q := by linarith
    have hr : q - p * a < p := by
      have : (a + 1) * p = p * a + p := by ring
      omega
    have hrange := tilesRect_mod_split_to_tilesRange hp hr (Nat.add_sub_of_le hpa).symm
      hSx_pos hRect_a1 hRect_a
    refine ⟨q * H, ?_⟩
    rwa [show Sx.map (p * ·) + Multiset.replicate ℓ q =
      Multiset.replicate k p + Multiset.replicate ℓ q by simp [Sx]] at hrange

private lemma tilesSomeInterval_twoGap_of_forall_ge_span {p q k ℓ B : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hℓ : 0 < ℓ) (hle : B * p ≤ q)
    (hspan : ∀ n : ℕ, B ≤ n → ∃ c : ℕ → ℕ, n = ∑ i ∈ Finset.Icc 1 (ℓ + 1), c i * (k + i)) :
    TilesSomeInterval (Multiset.replicate k p + Multiset.replicate ℓ q) := by
  let a := q / p
  have hhi : q ≤ (a + 1) * p := by
    have := Nat.div_add_mod q p; have := Nat.mod_lt q hp
    change q ≤ (q / p + 1) * p; nlinarith
  have ha_ge : B ≤ a := (Nat.le_div_iff_mul_le hp).mpr hle
  obtain ⟨c₁, ha⟩ := hspan a ha_ge
  obtain ⟨c₂, ha1⟩ := hspan (a + 1) (Nat.le_succ_of_le ha_ge)
  exact tilesSomeInterval_twoGap_of_natLinearComb hp hq hk hℓ ha ha1 (Nat.div_mul_le_self q p) hhi

/-- If `p, q, k, ℓ ≥ 1` and `k * (k + 1) * p ≤ q`, then the two-gap multiset
`Multiset.replicate k p + Multiset.replicate ℓ q` tiles some finite integer interval. -/
theorem tilesSomeInterval_twoGap_of_quadratic_le {p q k ℓ : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hℓ : 0 < ℓ) (hle : k * (k + 1) * p ≤ q) :
    TilesSomeInterval (Multiset.replicate k p + Multiset.replicate ℓ q) := by
  refine tilesSomeInterval_twoGap_of_forall_ge_span hp hq hk hℓ hle fun n hn ↦ ?_
  have hcop : Nat.Coprime (k + 1) (k + 2) := by
    simpa [Nat.add_assoc] using Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (k + 1))
  let S : Finset ℕ := {k + 1, k + 2}
  have hgcd : S.gcd id = 1 := Nat.dvd_one.mp (by
    simpa using Nat.dvd_sub (Finset.gcd_dvd (f := id) (by simp [S] : k + 2 ∈ S))
      (Finset.gcd_dvd (f := id) (by simp [S] : k + 1 ∈ S)))
  have hcond : Nat.frobeniusConductor S = k * (k + 1) := by
    simpa [S] using Nat.frobeniusConductor_pair (Nat.succ_pos k) (Nat.succ_pos (k + 1)) hcop
  obtain ⟨c₀, hc₀⟩ :=
    Nat.exists_sum_mul_of_ge_frobeniusConductor_of_gcd_eq_one hgcd (hcond.symm ▸ hn)
  rw [Finset.sum_pair (by omega : k + 1 ≠ k + 2)] at hc₀
  let c : ℕ → ℕ := fun i ↦ if i = 1 then c₀ (k + 1) else if i = 2 then c₀ (k + 2) else 0
  refine ⟨c, ?_⟩
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (ℓ + 1) := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hi ⊢; omega
  have hsum : ∑ i ∈ Finset.Icc 1 (ℓ + 1), c i * (k + i) =
      ∑ i ∈ ({1, 2} : Finset ℕ), c i * (k + i) := by
    refine (Finset.sum_subset hsub fun i _ hi_not ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
    simp [c, hi_not.1, hi_not.2]
  rw [hsum, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [c, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
  exact hc₀.symm

/-- If `p, q, k ≥ 1`, `k ≤ ℓ`, and `(k + 1) * p ≤ q`, then the two-gap multiset
`Multiset.replicate k p + Multiset.replicate ℓ q` tiles some finite integer interval. -/
theorem tilesSomeInterval_twoGap_of_le_mul {p q k ℓ : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hkℓ : k ≤ ℓ) (hle : (k + 1) * p ≤ q) :
    TilesSomeInterval (Multiset.replicate k p + Multiset.replicate ℓ q) := by
  refine tilesSomeInterval_twoGap_of_forall_ge_span hp hq hk (lt_of_lt_of_le hk hkℓ) hle
    fun n hn ↦ ?_
  let qn := n / (k + 1) - 1
  let rn := n % (k + 1)
  have hqn : qn + 1 = n / (k + 1) := Nat.sub_add_cancel (Nat.div_pos hn (Nat.succ_pos k))
  have hrn_lt : rn < k + 1 := Nat.mod_lt n (Nat.succ_pos k)
  have hn_eq : qn * (k + 1) + 1 * (k + (rn + 1)) = n := calc
    qn * (k + 1) + 1 * (k + (rn + 1)) = (k + 1) * (qn + 1) + rn := by ring
    _ = (k + 1) * (n / (k + 1)) + n % (k + 1) := by rw [hqn]
    _ = n := Nat.div_add_mod n (k + 1)
  let c : ℕ → ℕ := fun i ↦ (if i = 1 then qn else 0) + (if i = rn + 1 then 1 else 0)
  refine ⟨c, ?_⟩
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (ℓ + 1) := by simp
  have hr_mem : rn + 1 ∈ Finset.Icc 1 (ℓ + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : ∑ i ∈ Finset.Icc 1 (ℓ + 1), c i * (k + i) =
      (∑ i ∈ Finset.Icc 1 (ℓ + 1), if i = 1 then qn * (k + i) else 0) +
        (∑ i ∈ Finset.Icc 1 (ℓ + 1), if i = rn + 1 then 1 * (k + i) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [c]; split_ifs <;> ring
  rw [hsum, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [h1_mem, hr_mem, ↓reduceIte, hn_eq]

/-- Concrete rectangular tiling witness: `rectRegion 4 10` is tiled by monotone lattice paths of
step multiset `unitRectStepType 2 2`. -/
theorem tilesRect_unitRectStepType_two_two_four :
    TilesRect (unitRectStepType 2 2) 4 10 := by
  have h := tilesRect_unitRectStepType_nakamigawaHeight (k := 2) (ℓ := 2) (m := 4)
    (by decide) (by decide) (by decide) (by decide)
  rwa [nakamigawaHeight_def] at h

end PaperLib.Combinatorics.GapTiling
