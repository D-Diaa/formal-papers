/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.EdgeConcave

/-!
# Longest-Edge Hyperbox Partition Trees and Branch-and-Bound Complexity

Quantitative coordinate widths, support-restricted volume conservation, longest-edge bisection
partition chains, and worst-case split complexity bounds for axis-aligned hyperboxes
`Optimization.Hyperbox n`:

1. **Coordinate widths and support volume**: `Hyperbox.width`, `Hyperbox.maxWidth`,
   `Hyperbox.supportVol`, bisection width formulas (`Hyperbox.bisectLeft_width`,
   `Hyperbox.bisectRight_width`, `Hyperbox.bisectLeft_width_longestEdge`,
   `Hyperbox.bisectRight_width_longestEdge`), and additive volume conservation under bisection
   (`Hyperbox.supportVol_bisect_add`).
2. **Longest-edge bisection partition chains**: `Hyperbox.BisectChain` tracking `t` sequential
   splits of leaves with `ω < B.maxWidth`, leaf count `t + 1` (`BisectChain.length_eq`),
   covering invariant (`BisectChain.union_eq`), coordinate width bounds (`BisectChain.width_le`,
   `BisectChain.width_ge`), and active-coordinate support volume conservation
   (`BisectChain.sum_supportVol_eq`).
3. **Worst-case partition complexity**: `Hyperbox.bisectComplexityBound`, the chain step bound
   `BisectChain.steps_lt_bisectComplexityBound`, `one_le_bisectComplexityBound`, and the
   general active-sublist branch-and-bound iteration bound
   (`exists_bisectChain_of_active`, `steps_lt_bisectComplexityBound_of_active`).
4. **Non-vacuity and sharpness witnesses**: concrete 2D `[0, 3] × [0, 1]` (`ω = 2`) and 1D
   `[0, 3 / 2]` (`ω = 1`) witnesses (`bisectComplexityBound_witness_fin_two`,
   `bisectComplexityBound_witness_fin_one`).

## Main declarations

- `Optimization.Hyperbox.width`, `Optimization.Hyperbox.width_def`,
  `Optimization.Hyperbox.width_nonneg`, `Optimization.Hyperbox.bisectLeft_width`,
  `Optimization.Hyperbox.bisectRight_width`.
- `Optimization.Hyperbox.maxWidth`, `Optimization.Hyperbox.maxWidth_def`,
  `Optimization.Hyperbox.width_le_maxWidth`, `Optimization.Hyperbox.maxWidth_nonneg`,
  `Optimization.Hyperbox.bisectLeft_width_longestEdge`,
  `Optimization.Hyperbox.bisectRight_width_longestEdge`.
- `Optimization.Hyperbox.supportVol`, `Optimization.Hyperbox.supportVol_def`,
  `Optimization.Hyperbox.supportVol_nonneg`, `Optimization.Hyperbox.supportVol_bisect_add`.
- `Optimization.Hyperbox.BisectChain`, `Optimization.Hyperbox.BisectChain.length_eq`,
  `Optimization.Hyperbox.BisectChain.union_eq`, `Optimization.Hyperbox.BisectChain.width_le`,
  `Optimization.Hyperbox.BisectChain.width_ge`,
  `Optimization.Hyperbox.BisectChain.sum_supportVol_eq`.
- `Optimization.Hyperbox.bisectComplexityBound`,
  `Optimization.Hyperbox.bisectComplexityBound_def`,
  `Optimization.Hyperbox.BisectChain.steps_lt_bisectComplexityBound`,
  `Optimization.Hyperbox.one_le_bisectComplexityBound`,
  `Optimization.Hyperbox.exists_bisectChain_of_active`,
  `Optimization.Hyperbox.steps_lt_bisectComplexityBound_of_active`.
- `Optimization.Hyperbox.bisectComplexityBound_witness_fin_two`,
  `Optimization.Hyperbox.bisectComplexityBound_witness_fin_one`.
-/

@[expose] public section
namespace Optimization.Hyperbox

/-! ### Coordinate Widths and Support Volume -/

section WidthAndVol
variable {n : ℕ}

/-- Side length `B.upper i - B.lower i` of hyperbox `B` along coordinate `i`. -/
def width (B : Hyperbox n) (i : Fin n) : ℝ := B.upper i - B.lower i

/-- Definitional unfolding of `Hyperbox.width`. -/
theorem width_def (B : Hyperbox n) (i : Fin n) : B.width i = B.upper i - B.lower i := rfl

/-- Every coordinate width of a hyperbox is nonnegative. -/
theorem width_nonneg (B : Hyperbox n) (i : Fin n) : 0 ≤ B.width i :=
  sub_nonneg.mpr (B.lower_le i)

@[simp, grind =]
theorem bisectLeft_width [NeZero n] (B : Hyperbox n) (i : Fin n) :
    B.bisectLeft.width i = if i = B.longestEdge then B.width i / 2 else B.width i := by
  rw [width_def, bisectLeft_upper_apply, bisectLeft_lower_apply, width_def]
  split_ifs with hi
  · rw [hi]; ring
  · rfl

@[simp, grind =]
theorem bisectRight_width [NeZero n] (B : Hyperbox n) (i : Fin n) :
    B.bisectRight.width i = if i = B.longestEdge then B.width i / 2 else B.width i := by
  rw [width_def, bisectRight_upper_apply, bisectRight_lower_apply, width_def]
  split_ifs with hi
  · rw [hi]; ring
  · rfl

/-- Maximum side length `B.width B.longestEdge` of a hyperbox in positive dimension. -/
noncomputable def maxWidth [NeZero n] (B : Hyperbox n) : ℝ := B.width B.longestEdge

/-- Definitional unfolding of `Hyperbox.maxWidth`. -/
theorem maxWidth_def [NeZero n] (B : Hyperbox n) : B.maxWidth = B.width B.longestEdge := rfl

/-- Every coordinate width of `B` is bounded above by `B.maxWidth`. -/
theorem width_le_maxWidth [NeZero n] (B : Hyperbox n) (i : Fin n) : B.width i ≤ B.maxWidth := by
  rw [maxWidth_def, width_def, width_def]
  exact B.le_longestEdge_width i

/-- The maximum side length of a hyperbox is nonnegative. -/
theorem maxWidth_nonneg [NeZero n] (B : Hyperbox n) : 0 ≤ B.maxWidth :=
  B.width_nonneg B.longestEdge

/-- Left longest-edge bisection halves the longest-edge width to `B.maxWidth / 2`. -/
theorem bisectLeft_width_longestEdge [NeZero n] (B : Hyperbox n) :
    B.bisectLeft.width B.longestEdge = B.maxWidth / 2 := by
  simp [bisectLeft_width, maxWidth_def]

/-- Right longest-edge bisection halves the longest-edge width to `B.maxWidth / 2`. -/
theorem bisectRight_width_longestEdge [NeZero n] (B : Hyperbox n) :
    B.bisectRight.width B.longestEdge = B.maxWidth / 2 := by
  simp [bisectRight_width, maxWidth_def]

/-- Product of coordinate widths `∏ i ∈ S, B.width i` restricted to a coordinate subset `S`. -/
def supportVol (S : Finset (Fin n)) (B : Hyperbox n) : ℝ := ∏ i ∈ S, B.width i

/-- Definitional unfolding of `Hyperbox.supportVol`. -/
theorem supportVol_def (S : Finset (Fin n)) (B : Hyperbox n) :
    B.supportVol S = ∏ i ∈ S, B.width i := rfl

/-- The support-restricted volume of a hyperbox is nonnegative. -/
theorem supportVol_nonneg (S : Finset (Fin n)) (B : Hyperbox n) : 0 ≤ B.supportVol S :=
  Finset.prod_nonneg fun i _ ↦ B.width_nonneg i

/-- Whenever `B.longestEdge ∈ S`, longest-edge bisection conserves `supportVol S`. -/
theorem supportVol_bisect_add [NeZero n] (B : Hyperbox n) {S : Finset (Fin n)}
    (hS : B.longestEdge ∈ S) :
    B.bisectLeft.supportVol S + B.bisectRight.supportVol S = B.supportVol S := by
  classical
  let k := B.longestEdge
  have hkS : k ∈ S := hS
  have hprod_other : ∀ (B' : Hyperbox n),
      (∀ i ∈ S.erase k, B'.width i = B.width i) →
      B'.supportVol S = B'.width k * ∏ i ∈ S.erase k, B.width i := by
    intro B' hB'
    rw [supportVol_def, ← Finset.mul_prod_erase S (fun i ↦ B'.width i) hkS]
    congr 1
    exact Finset.prod_congr rfl hB'
  have hL := hprod_other B.bisectLeft fun i hi ↦ by
    simp [bisectLeft_width, (Finset.mem_erase.mp hi).1, k]
  have hR := hprod_other B.bisectRight fun i hi ↦ by
    simp [bisectRight_width, (Finset.mem_erase.mp hi).1, k]
  have hB : B.supportVol S = B.width k * ∏ i ∈ S.erase k, B.width i :=
    hprod_other B fun _ _ ↦ rfl
  rw [hL, hR, hB, bisectLeft_width_longestEdge, bisectRight_width_longestEdge, maxWidth_def]
  ring

end WidthAndVol

/-! ### Longest-Edge Bisection Partition Chains -/

section BisectChainSection
variable {n : ℕ} [NeZero n]

/-- Finite longest-edge bisection partition chain starting at `B₀` with threshold `ω`:
`BisectChain ω B₀ t leaves` holds when `leaves` is obtained from `[B₀]` by `t` sequential
longest-edge bisections of leaves `B` satisfying `ω < B.maxWidth`. -/
inductive BisectChain (ω : ℝ) (B₀ : Hyperbox n) : ℕ → List (Hyperbox n) → Prop
  /-- Initial `0`-step partition `[B₀]`. -/
  | base : BisectChain ω B₀ 0 [B₀]
  /-- Bisect a leaf `B` with `ω < B.maxWidth` into `B.bisectLeft` and `B.bisectRight`. -/
  | step {t : ℕ} {pre post : List (Hyperbox n)} {B : Hyperbox n} :
      BisectChain ω B₀ t (pre ++ B :: post) → ω < B.maxWidth →
      BisectChain ω B₀ (t + 1) (pre ++ B.bisectLeft :: B.bisectRight :: post)

/-- A `t`-step bisection chain has exactly `t + 1` leaves. -/
theorem BisectChain.length_eq {ω : ℝ} {B₀ : Hyperbox n} {t : ℕ} {leaves : List (Hyperbox n)}
    (hchain : BisectChain ω B₀ t leaves) : leaves.length = t + 1 := by
  induction hchain with
  | base => simp
  | step _ _ ih =>
    simp only [List.length_append, List.length_cons] at ih ⊢
    omega

private lemma biUnion_list_append {α β : Type*} (l₁ l₂ : List α) (f : α → Set β) :
    (⋃ x ∈ l₁ ++ l₂, f x) = (⋃ x ∈ l₁, f x) ∪ (⋃ x ∈ l₂, f x) := by
  ext y
  simp [or_and_right, exists_or]

private lemma biUnion_list_cons {α β : Type*} (x : α) (xs : List α) (f : α → Set β) :
    (⋃ y ∈ x :: xs, f y) = f x ∪ ⋃ y ∈ xs, f y := by
  ext y
  simp

/-- The union of the leaves of a bisection chain equals the initial hyperbox `B₀`. -/
theorem BisectChain.union_eq {ω : ℝ} {B₀ : Hyperbox n} {t : ℕ} {leaves : List (Hyperbox n)}
    (hchain : BisectChain ω B₀ t leaves) :
    (⋃ B ∈ leaves, (B : Set (EuclideanSpace ℝ (Fin n)))) =
      (B₀ : Set (EuclideanSpace ℝ (Fin n))) := by
  induction hchain with
  | base =>
    ext y
    simp
  | @step t pre post B h hstep ih =>
    calc (⋃ C ∈ pre ++ B.bisectLeft :: B.bisectRight :: post,
            (C : Set (EuclideanSpace ℝ (Fin n))))
        = (⋃ C ∈ pre, (C : Set (EuclideanSpace ℝ (Fin n)))) ∪
            (((B.bisectLeft : Set (EuclideanSpace ℝ (Fin n))) ∪ B.bisectRight) ∪
              ⋃ C ∈ post, (C : Set (EuclideanSpace ℝ (Fin n)))) := by
          simp only [biUnion_list_append, biUnion_list_cons, Set.union_assoc]
      _ = (⋃ C ∈ pre, (C : Set (EuclideanSpace ℝ (Fin n)))) ∪
            ((B : Set (EuclideanSpace ℝ (Fin n))) ∪
              ⋃ C ∈ post, (C : Set (EuclideanSpace ℝ (Fin n)))) := by
          rw [B.bisect_union_eq]
      _ = ⋃ C ∈ pre ++ B :: post, (C : Set (EuclideanSpace ℝ (Fin n))) := by
          simp only [biUnion_list_append, biUnion_list_cons]
      _ = (B₀ : Set (EuclideanSpace ℝ (Fin n))) := ih

private lemma bisectLeft_width_le (B : Hyperbox n) (i : Fin n) :
    B.bisectLeft.width i ≤ B.width i := by
  rw [bisectLeft_width]
  split_ifs <;> linarith [B.width_nonneg i]

private lemma bisectRight_width_le (B : Hyperbox n) (i : Fin n) :
    B.bisectRight.width i ≤ B.width i := by
  rw [bisectRight_width]
  split_ifs <;> linarith [B.width_nonneg i]

/-- Every coordinate width of every leaf in a bisection chain is at most that of `B₀`. -/
theorem BisectChain.width_le {ω : ℝ} {B₀ : Hyperbox n} {t : ℕ} {leaves : List (Hyperbox n)}
    (hchain : BisectChain ω B₀ t leaves) :
    ∀ B ∈ leaves, ∀ i : Fin n, B.width i ≤ B₀.width i := by
  induction hchain with
  | base =>
    intro B hB i
    simp only [List.mem_singleton] at hB
    rw [hB]
  | @step t pre post B _ _ ih =>
    intro C hC i
    have hB_le : B.width i ≤ B₀.width i :=
      ih B (List.mem_append.mpr (Or.inr (List.mem_cons_self ..))) i
    simp only [List.mem_append, List.mem_cons] at hC
    rcases hC with hpre | rfl | rfl | hpost
    · exact ih C (List.mem_append.mpr (Or.inl hpre)) i
    · exact (bisectLeft_width_le B i).trans hB_le
    · exact (bisectRight_width_le B i).trans hB_le
    · exact ih C (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpost))) i

private lemma BisectChain.width_ge_aux {ω : ℝ} {B₀ : Hyperbox n} {t : ℕ}
    {leaves : List (Hyperbox n)} (hchain : BisectChain ω B₀ t leaves) :
    ∀ B ∈ leaves, ∀ i : Fin n, min (B₀.width i) (ω / 2) ≤ B.width i := by
  induction hchain with
  | base =>
    intro B hB i
    simp only [List.mem_singleton] at hB
    rw [hB]
    exact min_le_left _ _
  | @step t pre post B _ hωB ih =>
    intro C hC i
    have hB_ge : min (B₀.width i) (ω / 2) ≤ B.width i :=
      ih B (List.mem_append.mpr (Or.inr (List.mem_cons_self ..))) i
    simp only [List.mem_append, List.mem_cons] at hC
    rcases hC with hpre | rfl | rfl | hpost
    · exact ih C (List.mem_append.mpr (Or.inl hpre)) i
    · rw [bisectLeft_width]
      split_ifs with hi
      · rw [hi, ← maxWidth_def]
        exact (min_le_right _ _).trans (by linarith)
      · exact hB_ge
    · rw [bisectRight_width]
      split_ifs with hi
      · rw [hi, ← maxWidth_def]
        exact (min_le_right _ _).trans (by linarith)
      · exact hB_ge
    · exact ih C (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpost))) i

/-- For `0 ≤ ω`, every coordinate width of every leaf is at least `min (B₀.width i) (ω / 2)`. -/
theorem BisectChain.width_ge {ω : ℝ} {B₀ : Hyperbox n} {t : ℕ} {leaves : List (Hyperbox n)}
    (hω : 0 ≤ ω) (hchain : BisectChain ω B₀ t leaves) :
    ∀ B ∈ leaves, ∀ i : Fin n, min (B₀.width i) (ω / 2) ≤ B.width i := by
  rcases eq_or_lt_of_le hω with rfl | _
  · intro B _ i
    exact (min_le_right (B₀.width i) (0 / 2)).trans (by simpa using B.width_nonneg i)
  · exact hchain.width_ge_aux

/-- Active-coordinate support volume is conserved across every bisection chain for `0 < ω`. -/
theorem BisectChain.sum_supportVol_eq {ω : ℝ} {B₀ : Hyperbox n} {t : ℕ}
    {leaves : List (Hyperbox n)} (hω : 0 < ω) (hchain : BisectChain ω B₀ t leaves) :
    (leaves.map (supportVol (Finset.univ.filter fun i ↦ 0 < B₀.width i))).sum =
      B₀.supportVol (Finset.univ.filter fun i ↦ 0 < B₀.width i) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < B₀.width i
  change (leaves.map (supportVol S)).sum = B₀.supportVol S
  induction hchain with
  | base => simp
  | @step t pre post B h hstep ih =>
    have hB_mem : B ∈ pre ++ B :: post := List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
    have hB_le : B.maxWidth ≤ B₀.width B.longestEdge := by
      rw [maxWidth_def]
      exact h.width_le B hB_mem B.longestEdge
    have hkS : B.longestEdge ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω.trans (hstep.trans_le hB_le)⟩
    have hadd : B.bisectLeft.supportVol S + B.bisectRight.supportVol S = B.supportVol S :=
      B.supportVol_bisect_add hkS
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ih ⊢
    linarith

end BisectChainSection

/-! ### Worst-Case Bisection Complexity and Active-Sublist Bound -/

section ComplexityBound

/-- Worst-case leaf-count / split-depth bound `⌈∏ i, max 1 (2 * B₀.width i / ω)⌉₊` for
longest-edge bisection of `B₀` down to tolerance `ω`. -/
noncomputable def bisectComplexityBound {n : ℕ} (B₀ : Hyperbox n) (ω : ℝ) : ℕ :=
  Nat.ceil (∏ i : Fin n, max 1 (2 * B₀.width i / ω))

/-- Definitional unfolding of `Hyperbox.bisectComplexityBound`. -/
theorem bisectComplexityBound_def {n : ℕ} (B₀ : Hyperbox n) (ω : ℝ) :
    bisectComplexityBound B₀ ω = Nat.ceil (∏ i : Fin n, max 1 (2 * B₀.width i / ω)) := rfl

private lemma list_length_mul_le_sum_map {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ)
    (hc : ∀ x ∈ l, c ≤ f x) : (l.length : ℝ) * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    have hx := hc x (List.mem_cons_self ..)
    have hxs := ih fun y hy ↦ hc y (List.mem_cons_of_mem _ hy)
    linarith

/-- Any `t`-step longest-edge bisection chain with threshold `ω > 0` satisfies
`t < bisectComplexityBound B₀ ω` (equivalently `t + 1 ≤ bisectComplexityBound B₀ ω`). -/
theorem BisectChain.steps_lt_bisectComplexityBound {n : ℕ} [NeZero n] {ω : ℝ} {B₀ : Hyperbox n}
    {t : ℕ} {leaves : List (Hyperbox n)} (hω : 0 < ω)
    (hchain : BisectChain ω B₀ t leaves) :
    t < bisectComplexityBound B₀ ω := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < B₀.width i
  let m : Fin n → ℝ := fun i ↦ min (B₀.width i) (ω / 2)
  have hm_pos : ∀ i ∈ S, 0 < m i := fun i hi ↦
    lt_min (Finset.mem_filter.mp hi).2 (by positivity)
  have hm_prod_pos : 0 < ∏ i ∈ S, m i := Finset.prod_pos hm_pos
  have hleaf_ge : ∀ B ∈ leaves, (∏ i ∈ S, m i) ≤ B.supportVol S := fun B hB ↦ by
    rw [supportVol_def]
    exact Finset.prod_le_prod₀ (fun i hi ↦ (hm_pos i hi).le)
      fun i _ ↦ hchain.width_ge hω.le B hB i
  have hsum_ge : (leaves.length : ℝ) * (∏ i ∈ S, m i) ≤ B₀.supportVol S :=
    (list_length_mul_le_sum_map leaves (supportVol S) (∏ i ∈ S, m i) hleaf_ge).trans_eq
      (hchain.sum_supportVol_eq hω)
  have hlen_le_div : (leaves.length : ℝ) ≤ B₀.supportVol S / ∏ i ∈ S, m i :=
    (le_div_iff₀ hm_prod_pos).mpr hsum_ge
  have hdiv_eq : B₀.supportVol S / ∏ i ∈ S, m i = ∏ i ∈ S, max 1 (2 * B₀.width i / ω) := by
    rw [supportVol_def, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_pos : 0 < B₀.width i := (Finset.mem_filter.mp hi).2
    rcases le_total (B₀.width i) (ω / 2) with hle | hge
    · have hmin : m i = B₀.width i := min_eq_left hle
      have hdiv : 2 * B₀.width i / ω ≤ 1 := by
        rw [div_le_one hω]
        linarith
      rw [hmin, div_self hi_pos.ne', max_eq_left hdiv]
    · have hmin : m i = ω / 2 := min_eq_right hge
      have hdiv : 1 ≤ 2 * B₀.width i / ω := by
        rw [le_div_iff₀ hω]
        linarith
      rw [hmin, max_eq_right hdiv]
      field_simp [hω.ne']
  have hS_eq : ∏ i ∈ S, max 1 (2 * B₀.width i / ω) =
      ∏ i : Fin n, max 1 (2 * B₀.width i / ω) := by
    refine Finset.prod_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    have hi0 : B₀.width i = 0 := by
      have hle : B₀.width i ≤ 0 := by
        by_contra hlt
        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hlt⟩)
      exact le_antisymm hle (B₀.width_nonneg i)
    simp [hi0]
  have hcast : ((t + 1 : ℕ) : ℝ) ≤ ∏ i : Fin n, max 1 (2 * B₀.width i / ω) := by
    rw [← hchain.length_eq]
    exact hlen_le_div.trans_eq (hdiv_eq.trans hS_eq)
  have hceil : t + 1 ≤ bisectComplexityBound B₀ ω := by
    rw [bisectComplexityBound_def]
    exact Nat.cast_le.mp (hcast.trans (Nat.le_ceil _))
  exact Nat.lt_of_succ_le hceil

/-- For `0 < ω`, the bisection complexity bound is at least `1`. -/
theorem one_le_bisectComplexityBound {n : ℕ} (B₀ : Hyperbox n) {ω : ℝ} (hω : 0 < ω) :
    1 ≤ bisectComplexityBound B₀ ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [bisectComplexityBound_def]
    simp
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact BisectChain.steps_lt_bisectComplexityBound hω (BisectChain.base (ω := ω) (B₀ := B₀))

/-- Any sequence of active leaf lists starting at `[B₀]` and advancing by removing a leaf `B`
with `ω < B.maxWidth` and optionally inserting its bisection children is covered at step `t` by a
`t`-step `BisectChain`. -/
theorem exists_bisectChain_of_active {n : ℕ} [NeZero n] {ω : ℝ} {B₀ : Hyperbox n}
    {A : ℕ → List (Hyperbox n)} {t : ℕ} (hA0 : A 0 = [B₀])
    (hstep : ∀ s < t, ∃ B ∈ A s, ω < B.maxWidth ∧
      ∀ C ∈ A (s + 1), (C ∈ A s ∧ C ≠ B) ∨ C = B.bisectLeft ∨ C = B.bisectRight) :
    ∃ leaves : List (Hyperbox n), BisectChain ω B₀ t leaves ∧ ∀ C ∈ A t, C ∈ leaves := by
  induction t with
  | zero =>
    refine ⟨[B₀], BisectChain.base, fun C hC ↦ ?_⟩
    rwa [hA0] at hC
  | succ t ih =>
    obtain ⟨leaves, hchain, hsub⟩ := ih fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs)
    obtain ⟨B, hBA, hωB, hnext⟩ := hstep t (Nat.lt_succ_self t)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hsub B hBA)
    refine ⟨pre ++ B.bisectLeft :: B.bisectRight :: post, BisectChain.step hchain hωB, ?_⟩
    intro C hC
    rcases hnext C hC with ⟨hCA, hne⟩ | rfl | rfl
    · have hCleaf := hsub C hCA
      simp only [List.mem_append, List.mem_cons] at hCleaf ⊢
      rcases hCleaf with hpre | hEq | hpost
      · exact Or.inl hpre
      · exact absurd hEq hne
      · exact Or.inr (Or.inr (Or.inr hpost))
    · simp
    · simp

/-- General active-sublist branch-and-bound iteration bound: any `t`-step branching process with
threshold `0 < ω` satisfies `t < bisectComplexityBound B₀ ω`. -/
theorem steps_lt_bisectComplexityBound_of_active {n : ℕ} [NeZero n] {ω : ℝ} {B₀ : Hyperbox n}
    {A : ℕ → List (Hyperbox n)} {t : ℕ} (hω : 0 < ω) (hA0 : A 0 = [B₀])
    (hstep : ∀ s < t, ∃ B ∈ A s, ω < B.maxWidth ∧
      ∀ C ∈ A (s + 1), (C ∈ A s ∧ C ≠ B) ∨ C = B.bisectLeft ∨ C = B.bisectRight) :
    t < bisectComplexityBound B₀ ω := by
  obtain ⟨_, hchain, _⟩ := exists_bisectChain_of_active hA0 hstep
  exact hchain.steps_lt_bisectComplexityBound hω

end ComplexityBound

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete 2D witness on `[0, 3] × [0, 1]` with `ω = 2`: `bisectComplexityBound = 3` and a
single longest-edge bisection reaches all widths `≤ 2`. -/
theorem bisectComplexityBound_witness_fin_two :
    let B₀ : Hyperbox 2 :=
      { lower := ![0, 0]
        upper := ![3, 1]
        lower_le := fun i ↦ by fin_cases i <;> norm_num }
    bisectComplexityBound B₀ 2 = 3 ∧
      BisectChain 2 B₀ 1 [B₀.bisectLeft, B₀.bisectRight] ∧
      (∀ B ∈ [B₀.bisectLeft, B₀.bisectRight], ∀ i : Fin 2, B.width i ≤ 2) ∧
      1 < bisectComplexityBound B₀ 2 := by
  intro B₀
  have hw0 : B₀.width 0 = 3 := by simp [B₀, width_def]
  have hw1 : B₀.width 1 = 1 := by simp [B₀, width_def]
  have hbound : bisectComplexityBound B₀ 2 = 3 := by
    rw [bisectComplexityBound_def, Fin.prod_univ_two, hw0, hw1]
    norm_num
  have hle0 : 3 ≤ B₀.maxWidth := by
    rw [← hw0]
    exact B₀.width_le_maxWidth 0
  have hchain : BisectChain 2 B₀ 1 [B₀.bisectLeft, B₀.bisectRight] :=
    BisectChain.step (pre := []) (post := []) (B := B₀) BisectChain.base (by linarith)
  have hwidths : ∀ B ∈ [B₀.bisectLeft, B₀.bisectRight], ∀ i : Fin 2, B.width i ≤ 2 := by
    intro B hB i
    fin_cases i
    · dsimp
      have hlongest : B₀.longestEdge = 0 := by
        by_contra hne
        have h1 : B₀.longestEdge = 1 := by omega
        have h3 : (3 : ℝ) ≤ 1 := by
          calc (3 : ℝ) ≤ B₀.maxWidth := hle0
            _ = B₀.width 1 := by rw [maxWidth_def, h1]
            _ = 1 := hw1
        norm_num at h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · rw [← hlongest, bisectLeft_width_longestEdge, maxWidth_def, hlongest, hw0]; norm_num
      · rw [← hlongest, bisectRight_width_longestEdge, maxWidth_def, hlongest, hw0]; norm_num
    · dsimp
      exact (hchain.width_le B hB 1).trans (by rw [hw1]; norm_num)
  exact ⟨hbound, hchain, hwidths, by omega⟩

/-- Concrete 1D witness on `[0, 3 / 2]` with `ω = 1`: `bisectComplexityBound = 3` and a single
bisection (`t = 1 < 3`) reduces all widths below `1`. -/
theorem bisectComplexityBound_witness_fin_one :
    let B₀ : Hyperbox 1 :=
      { lower := fun _ ↦ 0
        upper := fun _ ↦ 3 / 2
        lower_le := fun _ ↦ by norm_num }
    bisectComplexityBound B₀ 1 = 3 ∧
      BisectChain 1 B₀ 1 [B₀.bisectLeft, B₀.bisectRight] ∧
      (∀ B ∈ [B₀.bisectLeft, B₀.bisectRight], ∀ i : Fin 1, B.width i ≤ 1) ∧
      1 < bisectComplexityBound B₀ 1 := by
  intro B₀
  have hw0 : B₀.width 0 = 3 / 2 := by simp [B₀, width_def]
  have hbound : bisectComplexityBound B₀ 1 = 3 := by
    rw [bisectComplexityBound_def, Fin.prod_univ_one, hw0]
    norm_num
  have hlongest : B₀.longestEdge = 0 := Subsingleton.elim _ _
  have hmax : B₀.maxWidth = 3 / 2 := by rw [maxWidth_def, hlongest, hw0]
  have hchain : BisectChain 1 B₀ 1 [B₀.bisectLeft, B₀.bisectRight] :=
    BisectChain.step (pre := []) (post := []) (B := B₀) BisectChain.base (by linarith)
  have hwidths : ∀ B ∈ [B₀.bisectLeft, B₀.bisectRight], ∀ i : Fin 1, B.width i ≤ 1 := by
    intro B hB i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · rw [← hlongest, bisectLeft_width_longestEdge, maxWidth_def, hlongest, hw0]; norm_num
    · rw [← hlongest, bisectRight_width_longestEdge, maxWidth_def, hlongest, hw0]; norm_num
  exact ⟨hbound, hchain, hwidths, by omega⟩

end Witnesses

end Optimization.Hyperbox
