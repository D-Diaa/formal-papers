/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Triadic Peano Gray-Code Subdivision of Oriented Euclidean Boxes

Foundational geometric and measure-theoretic API for oriented axis-aligned boxes in `Fin m → ℝ`
and their recursive $3^m$-fold triadic Gray-code Peano subdivision:

1. **Oriented boxes (`orientedBoxSet`, `orientedBoxOpen`)**:
   Compactness, closedness, openness, corner membership, swap invariance, exact Lebesgue volume
   `volume_orientedBoxSet`, null boundary `volume_orientedBoxSet_diff_open_eq_zero`, $\ell^\infty$
   diameter bounds (`diam_orientedBoxSet_le`, `diam_orientedBoxSet_eq`), and coordinate-hyperplane
   containment of intersections of boxes with disjoint open interiors
   (`orientedBoxSet_inter_subset_hyperplane`).
2. **Triadic Peano Gray-code subdivision (`liftPeanoSlice`, `peanoSubdivide`)**:
   Length $3^m$, opposite-corner preservation (`head_fst_peanoSubdivide`,
   `getLast_snd_peanoSubdivide`), corner chaining (`peanoSubdivide_corner_chain`), exact $1/3$
   side-length scaling (`abs_sub_mem_peanoSubdivide`), volume and diameter scaling, exact covering
   (`biUnion_orientedBoxSet_peanoSubdivide`), pairwise disjoint open interiors
   (`disjoint_orientedBoxOpen_peanoSubdivide`), pairwise null closed intersections
   (`volume_inter_peanoSubdivide_eq_zero`), and coordinate-hyperplane containment
   (`peanoSubdivide_inter_subset_hyperplane`).
3. **Concrete 1D and 2D benchmarks**:
   Explicit sanity checks on `Fin 1 → ℝ` (`peanoSubdivide_unitInterval_sanity`) and `Fin 2 → ℝ`
   (`peanoSubdivide_unitSquare_sanity`).

## Main declarations

* `PaperLib.MeasureTheory.orientedBoxSet`, `PaperLib.MeasureTheory.orientedBoxOpen`,
  `PaperLib.MeasureTheory.orientedBoxOpen_subset_orientedBoxSet`,
  `PaperLib.MeasureTheory.isCompact_orientedBoxSet`,
  `PaperLib.MeasureTheory.isClosed_orientedBoxSet`,
  `PaperLib.MeasureTheory.isOpen_orientedBoxOpen`,
  `PaperLib.MeasureTheory.fst_mem_orientedBoxSet`, `PaperLib.MeasureTheory.snd_mem_orientedBoxSet`,
  `PaperLib.MeasureTheory.orientedBoxSet_swap`, `PaperLib.MeasureTheory.orientedBoxOpen_swap`,
  `PaperLib.MeasureTheory.volume_orientedBoxSet`, `PaperLib.MeasureTheory.volume_orientedBoxOpen`,
  `PaperLib.MeasureTheory.volume_orientedBoxSet_diff_open_eq_zero`,
  `PaperLib.MeasureTheory.diam_orientedBoxSet_le`, `PaperLib.MeasureTheory.diam_orientedBoxSet_eq`,
  `PaperLib.MeasureTheory.orientedBoxSet_inter_subset_hyperplane`.
* `PaperLib.MeasureTheory.liftPeanoSlice`, `PaperLib.MeasureTheory.peanoSubdivide`,
  `PaperLib.MeasureTheory.length_peanoSubdivide`, `PaperLib.MeasureTheory.peanoSubdivide_ne_nil`,
  `PaperLib.MeasureTheory.getElem_zero_fst_peanoSubdivide`,
  `PaperLib.MeasureTheory.getElem_last_snd_peanoSubdivide`,
  `PaperLib.MeasureTheory.head_fst_peanoSubdivide`,
  `PaperLib.MeasureTheory.getLast_snd_peanoSubdivide`,
  `PaperLib.MeasureTheory.peanoSubdivide_corner_chain`,
  `PaperLib.MeasureTheory.abs_sub_mem_peanoSubdivide`,
  `PaperLib.MeasureTheory.volume_orientedBoxSet_of_mem_peanoSubdivide`,
  `PaperLib.MeasureTheory.diam_orientedBoxSet_of_mem_peanoSubdivide`,
  `PaperLib.MeasureTheory.biUnion_orientedBoxSet_peanoSubdivide`,
  `PaperLib.MeasureTheory.iUnion_orientedBoxSet_peanoSubdivide`,
  `PaperLib.MeasureTheory.disjoint_orientedBoxOpen_peanoSubdivide`,
  `PaperLib.MeasureTheory.volume_inter_peanoSubdivide_eq_zero`,
  `PaperLib.MeasureTheory.peanoSubdivide_inter_subset_hyperplane`.
* `PaperLib.MeasureTheory.peanoSubdivide_unitInterval_sanity`,
  `PaperLib.MeasureTheory.peanoSubdivide_unitSquare_sanity`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

section OrientedBox

/-- Closed axis-aligned box in `Fin m → ℝ` spanned by opposite corners `p`. -/
def orientedBoxSet {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  {x | ∀ j, x j ∈ Set.uIcc (p.1 j) (p.2 j)}

/-- Definitional equality for `orientedBoxSet`. -/
theorem orientedBoxSet_def {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    orientedBoxSet p = {x | ∀ j, x j ∈ Set.uIcc (p.1 j) (p.2 j)} := by rfl

@[grind =]
theorem mem_orientedBoxSet_iff {m : ℕ} {p : (Fin m → ℝ) × (Fin m → ℝ)} {x : Fin m → ℝ} :
    x ∈ orientedBoxSet p ↔ ∀ j, x j ∈ Set.uIcc (p.1 j) (p.2 j) := by rfl

/-- Open axis-aligned box interior in `Fin m → ℝ` spanned by opposite corners `p`. -/
def orientedBoxOpen {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  {x | ∀ j, x j ∈ Set.uIoo (p.1 j) (p.2 j)}

/-- Definitional equality for `orientedBoxOpen`. -/
theorem orientedBoxOpen_def {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    orientedBoxOpen p = {x | ∀ j, x j ∈ Set.uIoo (p.1 j) (p.2 j)} := by rfl

@[grind =]
theorem mem_orientedBoxOpen_iff {m : ℕ} {p : (Fin m → ℝ) × (Fin m → ℝ)} {x : Fin m → ℝ} :
    x ∈ orientedBoxOpen p ↔ ∀ j, x j ∈ Set.uIoo (p.1 j) (p.2 j) := by rfl

private lemma orientedBoxSet_eq_univ_pi {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    orientedBoxSet p = Set.univ.pi fun j ↦ Set.uIcc (p.1 j) (p.2 j) := by
  ext x
  simp only [orientedBoxSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]

private lemma orientedBoxOpen_eq_univ_pi {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    orientedBoxOpen p = Set.univ.pi fun j ↦ Set.uIoo (p.1 j) (p.2 j) := by
  ext x
  simp only [orientedBoxOpen, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- Every point of `orientedBoxOpen p` lies in `orientedBoxSet p`. -/
theorem orientedBoxOpen_subset_orientedBoxSet {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    orientedBoxOpen p ⊆ orientedBoxSet p := fun _ hx j ↦ Set.Ioo_subset_Icc_self (hx j)

/-- `orientedBoxSet p` is compact in `Fin m → ℝ`. -/
theorem isCompact_orientedBoxSet {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    IsCompact (orientedBoxSet p) := by
  rw [orientedBoxSet_eq_univ_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_uIcc

/-- `orientedBoxSet p` is closed in `Fin m → ℝ`. -/
theorem isClosed_orientedBoxSet {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    IsClosed (orientedBoxSet p) := (isCompact_orientedBoxSet p).isClosed

/-- `orientedBoxOpen p` is open in `Fin m → ℝ`. -/
theorem isOpen_orientedBoxOpen {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    IsOpen (orientedBoxOpen p) := by
  rw [orientedBoxOpen_eq_univ_pi]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- The initial corner `p.1` belongs to `orientedBoxSet p`. -/
theorem fst_mem_orientedBoxSet {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    p.1 ∈ orientedBoxSet p := fun _ ↦ Set.left_mem_uIcc

/-- The terminal corner `p.2` belongs to `orientedBoxSet p`. -/
theorem snd_mem_orientedBoxSet {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    p.2 ∈ orientedBoxSet p := fun _ ↦ Set.right_mem_uIcc

@[simp, grind =]
theorem orientedBoxSet_swap {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    orientedBoxSet p.swap = orientedBoxSet p := by
  ext x; simp [mem_orientedBoxSet_iff, Set.uIcc_comm]

@[simp, grind =]
theorem orientedBoxOpen_swap {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    orientedBoxOpen p.swap = orientedBoxOpen p := by
  ext x; simp [mem_orientedBoxOpen_iff, Set.uIoo_comm]

/-- Lebesgue volume of `orientedBoxSet p` equals the product of coordinate side lengths. -/
theorem volume_orientedBoxSet {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    volume (orientedBoxSet p) = ∏ j : Fin m, ENNReal.ofReal |p.2 j - p.1 j| := by
  rw [orientedBoxSet_eq_univ_pi, volume_pi_pi]; simp [Real.volume_interval]

/-- Lebesgue volume of `orientedBoxOpen p` equals the product of coordinate side lengths. -/
theorem volume_orientedBoxOpen {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    volume (orientedBoxOpen p) = ∏ j : Fin m, ENNReal.ofReal |p.2 j - p.1 j| := by
  rw [orientedBoxOpen_eq_univ_pi, volume_pi_pi]; simp [Real.volume_uIoo]

/-- The boundary `orientedBoxSet p \ orientedBoxOpen p` has Lebesgue measure zero. -/
theorem volume_orientedBoxSet_diff_open_eq_zero {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    volume (orientedBoxSet p \ orientedBoxOpen p) = 0 := by
  have hfin : volume (orientedBoxOpen p) ≠ ∞ := by
    rw [volume_orientedBoxOpen]; exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  rw [measure_sdiff (orientedBoxOpen_subset_orientedBoxSet p)
    (isOpen_orientedBoxOpen p).nullMeasurableSet hfin,
    volume_orientedBoxSet, volume_orientedBoxOpen, tsub_self]

/-- Sup-norm diameter bound for `orientedBoxSet p` in `Fin m → ℝ`. -/
theorem diam_orientedBoxSet_le {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, |p.2 j - p.1 j| ≤ r) : Metric.diam (orientedBoxSet p) ≤ r := by
  refine Metric.diam_le_of_forall_dist_le hr fun x hx y hy ↦ ?_
  rw [dist_pi_le_iff hr]; intro j
  have hxj : min (p.1 j) (p.2 j) ≤ x j ∧ x j ≤ max (p.1 j) (p.2 j) := hx j
  have hyj : min (p.1 j) (p.2 j) ≤ y j ∧ y j ≤ max (p.1 j) (p.2 j) := hy j
  have hlen : max (p.1 j) (p.2 j) - min (p.1 j) (p.2 j) = |p.2 j - p.1 j| := by
    rw [max_sub_min_eq_abs, abs_sub_comm]
  have hj := h j; rw [Real.dist_eq, abs_le]; constructor <;> linarith

/-- Exact sup-norm diameter of `orientedBoxSet p` in `Fin m → ℝ`. -/
theorem diam_orientedBoxSet_eq {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    Metric.diam (orientedBoxSet p) = dist p.1 p.2 :=
  le_antisymm
    (diam_orientedBoxSet_le p dist_nonneg fun j ↦ by
      rw [abs_sub_comm, ← Real.dist_eq]; exact dist_le_pi_dist p.1 p.2 j)
    (Metric.dist_le_diam_of_mem (isCompact_orientedBoxSet p).isBounded
      (fst_mem_orientedBoxSet p) (snd_mem_orientedBoxSet p))

private lemma exists_uIcc_inter_subset_singleton {a₁ b₁ a₂ b₂ : ℝ}
    (hdisj : Disjoint (Set.uIoo a₁ b₁) (Set.uIoo a₂ b₂)) :
    ∃ c : ℝ, Set.uIcc a₁ b₁ ∩ Set.uIcc a₂ b₂ ⊆ {c} := by
  set l₁ := min a₁ b₁; set u₁ := max a₁ b₁; set l₂ := min a₂ b₂; set u₂ := max a₂ b₂
  rcases eq_or_lt_of_le (min_le_max : l₁ ≤ u₁) with heq1 | hlt1
  · exact ⟨l₁, fun x hx ↦ Set.mem_singleton_iff.mpr (by
      have h : l₁ ≤ x ∧ x ≤ u₁ := hx.1; linarith)⟩
  rcases eq_or_lt_of_le (min_le_max : l₂ ≤ u₂) with heq2 | hlt2
  · exact ⟨l₂, fun x hx ↦ Set.mem_singleton_iff.mpr (by
      have h : l₂ ≤ x ∧ x ≤ u₂ := hx.2; linarith)⟩
  have hsep : min u₁ u₂ ≤ max l₁ l₂ := by
    by_contra! hlt
    have hdisj' : Disjoint (Set.Ioo l₁ u₁) (Set.Ioo l₂ u₂) := hdisj
    have hL1 : l₁ ≤ max l₁ l₂ := le_max_left l₁ l₂
    have hL2 : l₂ ≤ max l₁ l₂ := le_max_right l₁ l₂
    have hU1 : min u₁ u₂ ≤ u₁ := min_le_left u₁ u₂
    have hU2 : min u₁ u₂ ≤ u₂ := min_le_right u₁ u₂
    exact Set.disjoint_left.mp hdisj'
      (⟨by linarith, by linarith⟩ : (max l₁ l₂ + min u₁ u₂) / 2 ∈ Set.Ioo l₁ u₁)
      (⟨by linarith, by linarith⟩ : (max l₁ l₂ + min u₁ u₂) / 2 ∈ Set.Ioo l₂ u₂)
  rcases le_total u₁ u₂ with hu | hu
  · have hu1 : u₁ ≤ l₂ := by
      have hm : min u₁ u₂ = u₁ := min_eq_left hu
      rcases max_choice l₁ l₂ with hl | hl <;> linarith
    exact ⟨u₁, fun x hx ↦ Set.mem_singleton_iff.mpr (by
      have h1x : l₁ ≤ x ∧ x ≤ u₁ := hx.1; have h2x : l₂ ≤ x ∧ x ≤ u₂ := hx.2; linarith)⟩
  · have hu2 : u₂ ≤ l₁ := by
      have hm : min u₁ u₂ = u₂ := min_eq_right hu
      rcases max_choice l₁ l₂ with hl | hl <;> linarith
    exact ⟨u₂, fun x hx ↦ Set.mem_singleton_iff.mpr (by
      have h1x : l₁ ≤ x ∧ x ≤ u₁ := hx.1; have h2x : l₂ ≤ x ∧ x ≤ u₂ := hx.2; linarith)⟩

/-- Whenever two oriented boxes have disjoint open interiors, their closed intersection lies in an
affine coordinate hyperplane `{x | x j = c}`. -/
theorem orientedBoxSet_inter_subset_hyperplane {m : ℕ} {q₁ q₂ : (Fin m → ℝ) × (Fin m → ℝ)}
    (hdisj : Disjoint (orientedBoxOpen q₁) (orientedBoxOpen q₂)) :
    ∃ (j : Fin m) (c : ℝ), orientedBoxSet q₁ ∩ orientedBoxSet q₂ ⊆ {x | x j = c} := by
  have hj : ∃ j : Fin m, Disjoint (Set.uIoo (q₁.1 j) (q₁.2 j)) (Set.uIoo (q₂.1 j) (q₂.2 j)) := by
    by_contra! hnd
    have hne := fun j ↦ Set.not_disjoint_iff_nonempty_inter.mp (hnd j)
    exact Set.disjoint_left.mp hdisj (fun j ↦ ((hne j).some_mem).1) (fun j ↦ ((hne j).some_mem).2)
  rcases hj with ⟨j, hjd⟩; rcases exists_uIcc_inter_subset_singleton hjd with ⟨c, hc⟩
  exact ⟨j, c, fun x hx ↦ Set.mem_singleton_iff.mp (hc ⟨hx.1 j, hx.2 j⟩)⟩

/-- Lift a list `M` of oriented boxes in `Fin m → ℝ` across `[c₀, c₁]` with alternating last-coord
orientation so consecutive entries share corners. -/
def liftPeanoSlice {m : ℕ} (M : List ((Fin m → ℝ) × (Fin m → ℝ))) (c₀ c₁ : ℝ) :
    List ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  M.mapIdx fun r q ↦
    if r % 2 = 0 then (Fin.snoc q.1 c₀, Fin.snoc q.2 c₁)
    else (Fin.snoc q.1 c₁, Fin.snoc q.2 c₀)

/-- Definitional equality for `liftPeanoSlice`. -/
theorem liftPeanoSlice_def {m : ℕ} (M : List ((Fin m → ℝ) × (Fin m → ℝ))) (c₀ c₁ : ℝ) :
    liftPeanoSlice M c₀ c₁ = M.mapIdx fun r q ↦
      if r % 2 = 0 then (Fin.snoc q.1 c₀, Fin.snoc q.2 c₁)
      else (Fin.snoc q.1 c₁, Fin.snoc q.2 c₀) := by rfl

@[simp, grind =]
theorem length_liftPeanoSlice {m : ℕ} (M : List ((Fin m → ℝ) × (Fin m → ℝ))) (c₀ c₁ : ℝ) :
    (liftPeanoSlice M c₀ c₁).length = M.length := by simp [liftPeanoSlice]

theorem getElem_liftPeanoSlice {m : ℕ} (M : List ((Fin m → ℝ) × (Fin m → ℝ))) (c₀ c₁ : ℝ)
    {r : ℕ} (hr : r < (liftPeanoSlice M c₀ c₁).length) :
    (liftPeanoSlice M c₀ c₁)[r] =
      let q := M[r]'(by simpa using hr)
      if r % 2 = 0 then (Fin.snoc q.1 c₀, Fin.snoc q.2 c₁)
      else (Fin.snoc q.1 c₁, Fin.snoc q.2 c₀) := by simp [liftPeanoSlice]

/-- Recursive $3^m$-fold triadic Gray-code Peano subdivision of an oriented box `p`. -/
noncomputable def peanoSubdivide :
    (m : ℕ) → ((Fin m → ℝ) × (Fin m → ℝ)) → List ((Fin m → ℝ) × (Fin m → ℝ))
  | 0, p => [p]
  | m + 1, p =>
      let a := p.1 (Fin.last m); let b := p.2 (Fin.last m)
      let q₁ := (2 * a + b) / 3; let q₂ := (a + 2 * b) / 3
      let L := peanoSubdivide m (Fin.init p.1, Fin.init p.2)
      liftPeanoSlice L a q₁ ++ liftPeanoSlice (L.reverse.map Prod.swap) q₁ q₂ ++
        liftPeanoSlice L q₂ b

@[simp, grind =]
theorem peanoSubdivide_zero (p : (Fin 0 → ℝ) × (Fin 0 → ℝ)) : peanoSubdivide 0 p = [p] := by rfl

theorem peanoSubdivide_succ (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    peanoSubdivide (m + 1) p =
      let a := p.1 (Fin.last m); let b := p.2 (Fin.last m)
      let L := peanoSubdivide m (Fin.init p.1, Fin.init p.2)
      liftPeanoSlice L a ((2 * a + b) / 3) ++
        liftPeanoSlice (L.reverse.map Prod.swap) ((2 * a + b) / 3) ((a + 2 * b) / 3) ++
        liftPeanoSlice L ((a + 2 * b) / 3) b := by rfl

@[simp, grind =]
theorem length_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    (peanoSubdivide m p).length = 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [peanoSubdivide_succ, List.length_append, length_liftPeanoSlice, List.length_map,
      List.length_reverse, ih, pow_succ]; ring

/-- `peanoSubdivide m p` is always nonempty. -/
theorem peanoSubdivide_ne_nil (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    peanoSubdivide m p ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, length_peanoSubdivide]; positivity

private lemma three_pow_sub_one_mod_two (m : ℕ) : (3 ^ m - 1) % 2 = 0 := by
  have hodd : 3 ^ m % 2 = 1 := by induction m with | zero => rfl | succ m ih => omega
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by positivity); omega

/-- Initial corner of entry `0` of `peanoSubdivide m p` equals `p.1`. -/
theorem getElem_zero_fst_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    ((peanoSubdivide m p)[0]'(by rw [length_peanoSubdivide]; positivity)).1 = p.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 : 0 < 3 ^ m := by positivity
    simp only [peanoSubdivide_succ]
    rw [List.getElem_append_left (by simp [h0]), List.getElem_append_left (by simp [h0]),
      getElem_liftPeanoSlice]; simp [ih, Fin.snoc_init_self]

/-- Terminal corner of the last entry `3 ^ m - 1` of `peanoSubdivide m p` equals `p.2`. -/
theorem getElem_last_snd_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    ((peanoSubdivide m p)[3 ^ m - 1]'(by
      rw [length_peanoSubdivide]; have := Nat.one_le_pow m 3 (by positivity); omega)).2 = p.2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by positivity)
    have hidx : 3 ^ (m + 1) - 1 = (3 ^ m + 3 ^ m) + (3 ^ m - 1) := by rw [pow_succ]; omega
    simp only [peanoSubdivide_succ]; rw [List.getElem_append_right (by simp; omega)]
    have hsub : 3 ^ (m + 1) - 1 - (liftPeanoSlice (peanoSubdivide m (Fin.init p.1, Fin.init p.2))
        (p.1 (Fin.last m)) ((2 * p.1 (Fin.last m) + p.2 (Fin.last m)) / 3) ++
        liftPeanoSlice ((peanoSubdivide m (Fin.init p.1, Fin.init p.2)).reverse.map Prod.swap)
        ((2 * p.1 (Fin.last m) + p.2 (Fin.last m)) / 3)
        ((p.1 (Fin.last m) + 2 * p.2 (Fin.last m)) / 3)).length = 3 ^ m - 1 := by simp; omega
    simp only [hsub, getElem_liftPeanoSlice, three_pow_sub_one_mod_two, ↓reduceIte, ih,
      Fin.snoc_init_self]

@[simp]
theorem head_fst_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    ((peanoSubdivide m p).head (peanoSubdivide_ne_nil m p)).1 = p.1 := by
  rw [List.head_eq_getElem_zero]; exact getElem_zero_fst_peanoSubdivide m p

@[simp]
theorem getLast_snd_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    ((peanoSubdivide m p).getLast (peanoSubdivide_ne_nil m p)).2 = p.2 := by
  rw [List.getLast_eq_getElem]; simp only [length_peanoSubdivide]
  exact getElem_last_snd_peanoSubdivide m p

private lemma liftPeanoSlice_corner_chain {m : ℕ} {M : List ((Fin m → ℝ) × (Fin m → ℝ))} (c₀ c₁ : ℝ)
    (hchain : ∀ r (hr : r + 1 < M.length), (M[r]'(Nat.lt_of_succ_lt hr)).2 = (M[r + 1]'hr).1)
    {r : ℕ} (hr : r + 1 < (liftPeanoSlice M c₀ c₁).length) :
    ((liftPeanoSlice M c₀ c₁)[r]'(Nat.lt_of_succ_lt hr)).2 =
      ((liftPeanoSlice M c₀ c₁)[r + 1]'hr).1 := by
  have hrM : r + 1 < M.length := by simpa using hr
  rw [getElem_liftPeanoSlice _ _ _ (Nat.lt_of_succ_lt hr), getElem_liftPeanoSlice _ _ _ hr]
  by_cases hp : r % 2 = 0
  · simp [hp, show (r + 1) % 2 ≠ 0 by omega, hchain r hrM]
  · simp [hp, show (r + 1) % 2 = 0 by omega, hchain r hrM]

private lemma reverse_map_swap_corner_chain {m : ℕ} {L : List ((Fin m → ℝ) × (Fin m → ℝ))}
    (hchain : ∀ r (hr : r + 1 < L.length), (L[r]'(Nat.lt_of_succ_lt hr)).2 = (L[r + 1]'hr).1)
    {r : ℕ} (hr : r + 1 < (L.reverse.map Prod.swap).length) :
    ((L.reverse.map Prod.swap)[r]'(Nat.lt_of_succ_lt hr)).2 =
      ((L.reverse.map Prod.swap)[r + 1]'hr).1 := by
  have hrL : r + 1 < L.length := by simpa using hr
  simp only [List.getElem_map, List.getElem_reverse, Prod.snd_swap, Prod.fst_swap]
  simpa [show L.length - 1 - (r + 1) + 1 = L.length - 1 - r by omega] using
    (hchain (L.length - 1 - (r + 1)) (by omega)).symm

/-- **Corner chain**: consecutive boxes in `peanoSubdivide m p` share their adjacent corners. -/
theorem peanoSubdivide_corner_chain (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ))
    {r : ℕ} (hr : r + 1 < (peanoSubdivide m p).length) :
    ((peanoSubdivide m p)[r]'(Nat.lt_of_succ_lt hr)).2 = ((peanoSubdivide m p)[r + 1]'hr).1 := by
  induction m generalizing r with
  | zero => rw [length_peanoSubdivide] at hr; omega
  | succ m ih =>
    let a := p.1 (Fin.last m); let b := p.2 (Fin.last m)
    let q₁ := (2 * a + b) / 3; let q₂ := (a + 2 * b) / 3
    let L := peanoSubdivide m (Fin.init p.1, Fin.init p.2); let L' := L.reverse.map Prod.swap
    let S₀ := liftPeanoSlice L a q₁; let S₁ := liftPeanoSlice L' q₁ q₂
    let S₂ := liftPeanoSlice L q₂ b
    have hLlen : L.length = 3 ^ m := length_peanoSubdivide m _
    have hS0 : S₀.length = 3 ^ m := by simp [S₀, hLlen]
    have hS1 : S₁.length = 3 ^ m := by simp [S₁, L', hLlen]
    have hS2 : S₂.length = 3 ^ m := by simp [S₂, hLlen]
    have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by positivity)
    have hr3 : r + 1 < 3 ^ m + 3 ^ m + 3 ^ m := by rw [length_peanoSubdivide, pow_succ] at hr; omega
    have hr' : r + 1 < (S₀ ++ S₁ ++ S₂).length := by simp [hS0, hS1, hS2]; omega
    change ((S₀ ++ S₁ ++ S₂)[r]'(Nat.lt_of_succ_lt hr')).2 = ((S₀ ++ S₁ ++ S₂)[r + 1]'hr').1
    have ihL := fun i hi ↦ ih (Fin.init p.1, Fin.init p.2) (r := i) hi
    have ihL' : ∀ i (hi : i + 1 < L'.length),
        (L'[i]'(Nat.lt_of_succ_lt hi)).2 = (L'[i + 1]'hi).1 :=
      fun _ hi ↦ reverse_map_swap_corner_chain ihL hi
    by_cases h1 : r + 1 < 3 ^ m
    · rw [List.getElem_append_left (by simp [hS0, hS1]; omega),
        List.getElem_append_left (by simp [hS0]; omega),
        List.getElem_append_left (by simp [hS0, hS1]; omega),
        List.getElem_append_left (by simp [hS0]; omega)]
      exact liftPeanoSlice_corner_chain a q₁ ihL (by simpa [hS0] using h1)
    · by_cases h1eq : r + 1 = 3 ^ m
      · obtain rfl : r = 3 ^ m - 1 := by omega
        have hlt0 : 3 ^ m - 1 < (S₀ ++ S₁).length := by simp [hS0, hS1]; omega
        have hlt1 : 3 ^ m - 1 + 1 < (S₀ ++ S₁).length := by simp [hS0, hS1]; omega
        rw [List.getElem_append_left hlt0,
          List.getElem_append_left (by omega : 3 ^ m - 1 < S₀.length),
          List.getElem_append_left hlt1,
          List.getElem_append_right (by omega : S₀.length ≤ 3 ^ m - 1 + 1)]
        have hsub : 3 ^ m - 1 + 1 - S₀.length = 0 := by omega
        simp only [hsub, S₀, S₁, L', getElem_liftPeanoSlice, three_pow_sub_one_mod_two,
          Nat.zero_mod, ↓reduceIte, List.getElem_map, List.getElem_reverse, hLlen,
          Nat.sub_zero, Prod.fst_swap]
      · by_cases h2 : r + 1 < 3 ^ m + 3 ^ m
        · rw [List.getElem_append_left (by simp [hS0, hS1]; omega),
            List.getElem_append_right (by simp [hS0]; omega),
            List.getElem_append_left (by simp [hS0, hS1]; omega),
            List.getElem_append_right (by simp [hS0]; omega)]
          simp only [show r + 1 - S₀.length = (r - S₀.length) + 1 by omega]
          exact liftPeanoSlice_corner_chain q₁ q₂ ihL' (by rw [hS1]; omega)
        · by_cases h2eq : r + 1 = 3 ^ m + 3 ^ m
          · rw [List.getElem_append_left (by simp [hS0, hS1]; omega),
              List.getElem_append_right (by simp [hS0]; omega),
              List.getElem_append_right (by simp [hS0, hS1]; omega)]
            have hsub1 : r - S₀.length = 3 ^ m - 1 := by omega
            have hsub2 : r + 1 - (S₀ ++ S₁).length = 0 := by simp [hS0, hS1]; omega
            have hrev : 3 ^ m - 1 - (3 ^ m - 1) = 0 := by omega
            simp only [hsub1, hsub2, S₁, S₂, L', getElem_liftPeanoSlice,
              three_pow_sub_one_mod_two, Nat.zero_mod, ↓reduceIte, List.getElem_map,
              List.getElem_reverse, hLlen, hrev, Prod.snd_swap]
          · rw [List.getElem_append_right (by simp [hS0, hS1]; omega),
              List.getElem_append_right (by simp [hS0, hS1]; omega)]
            have hsub : r + 1 - (S₀ ++ S₁).length = (r - (S₀ ++ S₁).length) + 1 := by
              simp [hS0, hS1]; omega
            simp only [hsub]
            exact liftPeanoSlice_corner_chain q₂ b ihL (by rw [hS2]; simp [hS0, hS1]; omega)

private lemma orientedBoxSet_liftPeanoSlice_getElem {m : ℕ}
    (M : List ((Fin m → ℝ) × (Fin m → ℝ))) (c₀ c₁ : ℝ) {r : ℕ}
    (hr : r < (liftPeanoSlice M c₀ c₁).length) :
    orientedBoxSet ((liftPeanoSlice M c₀ c₁)[r]'hr) =
      {x : Fin (m + 1) → ℝ |
        Fin.init x ∈ orientedBoxSet (M[r]'(by simpa using hr)) ∧
        x (Fin.last m) ∈ Set.uIcc c₀ c₁} := by
  rw [getElem_liftPeanoSlice]; ext x; split_ifs
  · simp [orientedBoxSet, Fin.forall_fin_succ', Fin.init]
  · simp [orientedBoxSet, Fin.forall_fin_succ', Fin.init, Set.uIcc_comm c₁ c₀]

private lemma orientedBoxOpen_liftPeanoSlice_getElem {m : ℕ}
    (M : List ((Fin m → ℝ) × (Fin m → ℝ))) (c₀ c₁ : ℝ) {r : ℕ}
    (hr : r < (liftPeanoSlice M c₀ c₁).length) :
    orientedBoxOpen ((liftPeanoSlice M c₀ c₁)[r]'hr) =
      {x : Fin (m + 1) → ℝ |
        Fin.init x ∈ orientedBoxOpen (M[r]'(by simpa using hr)) ∧
        x (Fin.last m) ∈ Set.uIoo c₀ c₁} := by
  rw [getElem_liftPeanoSlice]; ext x; split_ifs
  · simp [orientedBoxOpen, Fin.forall_fin_succ', Fin.init]
  · simp [orientedBoxOpen, Fin.forall_fin_succ', Fin.init, Set.uIoo_comm c₁ c₀]

/-- **Side-length scaling**: every subbox in `peanoSubdivide m p` scales side lengths by $1/3$. -/
theorem abs_sub_mem_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ))
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ peanoSubdivide m p) (j : Fin m) :
    |q.2 j - q.1 j| = |p.2 j - p.1 j| / 3 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [peanoSubdivide_succ, List.mem_append] at hq
    have hslice : ∀ {M : List ((Fin m → ℝ) × (Fin m → ℝ))} {c₀ c₁ : ℝ},
        (∀ r ∈ M, ∀ i : Fin m, |r.2 i - r.1 i| = |p.2 i.castSucc - p.1 i.castSucc| / 3) →
        |c₁ - c₀| = |p.2 (Fin.last m) - p.1 (Fin.last m)| / 3 → q ∈ liftPeanoSlice M c₀ c₁ →
        |q.2 j - q.1 j| = |p.2 j - p.1 j| / 3 := by
      intro M c₀ c₁ hM hc hqm
      rcases List.mem_iff_getElem.mp hqm with ⟨r, hr, rfl⟩
      rw [getElem_liftPeanoSlice]; have hMr := List.getElem_mem (by simpa using hr : r < M.length)
      refine Fin.lastCases ?_ ?_ j
      · split_ifs
        · simpa using hc
        · simpa [abs_sub_comm] using hc
      · intro i; split_ifs <;> simpa [Fin.snoc_castSucc] using hM _ hMr i
    have hL : ∀ r ∈ peanoSubdivide m (Fin.init p.1, Fin.init p.2), ∀ i : Fin m,
        |r.2 i - r.1 i| = |p.2 i.castSucc - p.1 i.castSucc| / 3 :=
      fun _ hr i ↦ ih (Fin.init p.1, Fin.init p.2) hr i
    have hL' : ∀ r ∈ (peanoSubdivide m (Fin.init p.1, Fin.init p.2)).reverse.map Prod.swap,
        ∀ i : Fin m, |r.2 i - r.1 i| = |p.2 i.castSucc - p.1 i.castSucc| / 3 := by
      intro r hr i; rcases List.mem_map.mp hr with ⟨s, hs, rfl⟩
      rw [Prod.fst_swap, Prod.snd_swap, abs_sub_comm]
      exact ih (Fin.init p.1, Fin.init p.2) (List.mem_reverse.mp hs) i
    have habs3 : ∀ x : ℝ, |x / 3| = |x| / 3 := fun x ↦ by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3)]
    rcases hq with (hq0 | hq1) | hq2
    · refine hslice hL ?_ hq0
      rw [show (2 * p.1 (Fin.last m) + p.2 (Fin.last m)) / 3 - p.1 (Fin.last m) =
        (p.2 (Fin.last m) - p.1 (Fin.last m)) / 3 by ring, habs3]
    · refine hslice hL' ?_ hq1
      rw [show (p.1 (Fin.last m) + 2 * p.2 (Fin.last m)) / 3 -
          (2 * p.1 (Fin.last m) + p.2 (Fin.last m)) / 3 =
        (p.2 (Fin.last m) - p.1 (Fin.last m)) / 3 by ring, habs3]
    · refine hslice hL ?_ hq2
      rw [show p.2 (Fin.last m) - (p.1 (Fin.last m) + 2 * p.2 (Fin.last m)) / 3 =
        (p.2 (Fin.last m) - p.1 (Fin.last m)) / 3 by ring, habs3]

/-- Exact Lebesgue volume scaling for each subbox in `peanoSubdivide m p`. -/
theorem volume_orientedBoxSet_of_mem_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ))
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ peanoSubdivide m p) :
    volume (orientedBoxSet q) = volume (orientedBoxSet p) / (3 ^ m : ℝ≥0∞) := by
  rw [volume_orientedBoxSet, volume_orientedBoxSet]
  refine (ENNReal.eq_div_iff (by positivity) (by simp)).mpr ?_
  rw [show (3 ^ m : ℝ≥0∞) = ∏ _j : Fin m, (3 : ℝ≥0∞) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [abs_sub_mem_peanoSubdivide m p hq j,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Exact sup-norm diameter scaling for each subbox in `peanoSubdivide m p`. -/
theorem diam_orientedBoxSet_of_mem_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ))
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ peanoSubdivide m p) :
    Metric.diam (orientedBoxSet q) = Metric.diam (orientedBoxSet p) / 3 := by
  rw [diam_orientedBoxSet_eq p]
  apply le_antisymm
  · refine diam_orientedBoxSet_le q (by positivity) fun j ↦ ?_
    rw [abs_sub_mem_peanoSubdivide m p hq j]; gcongr
    rw [abs_sub_comm, ← Real.dist_eq]; exact dist_le_pi_dist p.1 p.2 j
  · rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ Metric.diam (orientedBoxSet q) := Metric.diam_nonneg
    rw [dist_pi_le_iff (by positivity)]; intro j
    have hj : |q.2 j - q.1 j| ≤ Metric.diam (orientedBoxSet q) := by
      rw [diam_orientedBoxSet_eq q, abs_sub_comm, ← Real.dist_eq]; exact dist_le_pi_dist q.1 q.2 j
    have hscale := abs_sub_mem_peanoSubdivide m p hq j
    rw [Real.dist_eq, abs_sub_comm]; linarith

private lemma uIcc_triadic_union (a b : ℝ) :
    Set.uIcc a ((2 * a + b) / 3) ∪ Set.uIcc ((2 * a + b) / 3) ((a + 2 * b) / 3) ∪
      Set.uIcc ((a + 2 * b) / 3) b = Set.uIcc a b := by
  rcases le_total a b with hab | hba
  · have h1 : a ≤ (2 * a + b) / 3 := by linarith
    have h2 : (2 * a + b) / 3 ≤ (a + 2 * b) / 3 := by linarith
    have h3 : (a + 2 * b) / 3 ≤ b := by linarith
    rw [Set.uIcc_of_le h1, Set.uIcc_of_le h2, Set.uIcc_of_le h3, Set.uIcc_of_le hab,
      Set.Icc_union_Icc_eq_Icc h1 h2, Set.Icc_union_Icc_eq_Icc (h1.trans h2) h3]
  · have h1 : b ≤ (a + 2 * b) / 3 := by linarith
    have h2 : (a + 2 * b) / 3 ≤ (2 * a + b) / 3 := by linarith
    have h3 : (2 * a + b) / 3 ≤ a := by linarith
    rw [Set.uIcc_of_ge h3, Set.uIcc_of_ge h2, Set.uIcc_of_ge h1, Set.uIcc_of_ge hba,
      Set.union_comm (Set.Icc _ a), Set.Icc_union_Icc_eq_Icc h2 h3,
      Set.union_comm, Set.Icc_union_Icc_eq_Icc h1 (h2.trans h3)]

/-- **Cover**: the subboxes of `peanoSubdivide m p` cover `orientedBoxSet p`. -/
theorem biUnion_orientedBoxSet_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    (⋃ q ∈ peanoSubdivide m p, orientedBoxSet q) = orientedBoxSet p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hslice : ∀ (M : List ((Fin m → ℝ) × (Fin m → ℝ))) (c₀ c₁ : ℝ) (x : Fin (m + 1) → ℝ),
        x ∈ (⋃ q ∈ liftPeanoSlice M c₀ c₁, orientedBoxSet q) ↔
          Fin.init x ∈ (⋃ r ∈ M, orientedBoxSet r) ∧ x (Fin.last m) ∈ Set.uIcc c₀ c₁ := by
      intro M c₀ c₁ x; simp only [Set.mem_iUnion, exists_prop, List.mem_iff_getElem]
      constructor
      · rintro ⟨q, ⟨i, hi, rfl⟩, hxq⟩; rw [orientedBoxSet_liftPeanoSlice_getElem] at hxq
        exact ⟨⟨M[i]'(by simpa using hi), ⟨i, by simpa using hi, rfl⟩, hxq.1⟩, hxq.2⟩
      · rintro ⟨⟨r, ⟨i, hi, rfl⟩, hx1⟩, hx2⟩
        have hi' : i < (liftPeanoSlice M c₀ c₁).length := by simpa using hi
        exact ⟨(liftPeanoSlice M c₀ c₁)[i]'hi', ⟨i, hi', rfl⟩,
          (orientedBoxSet_liftPeanoSlice_getElem M c₀ c₁ hi').symm ▸ ⟨hx1, hx2⟩⟩
    let L := peanoSubdivide m (Fin.init p.1, Fin.init p.2)
    have hL' : (⋃ r ∈ L.reverse.map Prod.swap, orientedBoxSet r) = ⋃ r ∈ L, orientedBoxSet r := by
      ext y; simp only [Set.mem_iUnion, exists_prop, List.mem_map, List.mem_reverse]
      exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hy⟩ ↦ ⟨s, hs, by simpa using hy⟩,
        fun ⟨s, hs, hy⟩ ↦ ⟨s.swap, ⟨s, hs, rfl⟩, by simpa using hy⟩⟩
    let A₀ := liftPeanoSlice L (p.1 (Fin.last m)) ((2 * p.1 (Fin.last m) + p.2 (Fin.last m)) / 3)
    let A₁ := liftPeanoSlice (L.reverse.map Prod.swap)
      ((2 * p.1 (Fin.last m) + p.2 (Fin.last m)) / 3)
      ((p.1 (Fin.last m) + 2 * p.2 (Fin.last m)) / 3)
    let A₂ := liftPeanoSlice L ((p.1 (Fin.last m) + 2 * p.2 (Fin.last m)) / 3) (p.2 (Fin.last m))
    have hsplit : (⋃ q ∈ A₀ ++ A₁ ++ A₂, orientedBoxSet q) =
        (⋃ q ∈ A₀, orientedBoxSet q) ∪ (⋃ q ∈ A₁, orientedBoxSet q) ∪
          (⋃ q ∈ A₂, orientedBoxSet q) := by
      ext y; simp only [List.mem_append, Set.mem_union, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨q, hq, hy⟩ ↦ hq.elim (fun h ↦ h.elim (fun h0 ↦ Or.inl (Or.inl ⟨q, h0, hy⟩))
        (fun h1 ↦ Or.inl (Or.inr ⟨q, h1, hy⟩))) (fun h2 ↦ Or.inr ⟨q, h2, hy⟩),
        fun h ↦ h.elim (fun h01 ↦ h01.elim (fun ⟨q, h0, hy⟩ ↦ ⟨q, Or.inl (Or.inl h0), hy⟩)
          (fun ⟨q, h1, hy⟩ ↦ ⟨q, Or.inl (Or.inr h1), hy⟩)) (fun ⟨q, h2, hy⟩ ↦ ⟨q, Or.inr h2, hy⟩)⟩
    change (⋃ q ∈ A₀ ++ A₁ ++ A₂, orientedBoxSet q) = orientedBoxSet p
    rw [hsplit]; ext x; simp only [Set.mem_union, A₀, A₁, A₂, hslice, hL', L, ih]
    rw [← and_or_left, ← and_or_left]
    have htri := Set.ext_iff.mp (uIcc_triadic_union (p.1 (Fin.last m)) (p.2 (Fin.last m)))
      (x (Fin.last m))
    simp only [Set.mem_union] at htri; rw [htri]
    simp [orientedBoxSet, Fin.forall_fin_succ', Fin.init]

/-- Indexed `Fin (3 ^ m)` form of `biUnion_orientedBoxSet_peanoSubdivide`. -/
theorem iUnion_orientedBoxSet_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    (⋃ r : Fin (3 ^ m),
      orientedBoxSet ((peanoSubdivide m p)[r.1]'(by rw [length_peanoSubdivide]; exact r.2))) =
      orientedBoxSet p := by
  rw [← biUnion_orientedBoxSet_peanoSubdivide m p]; ext x
  simp only [Set.mem_iUnion, exists_prop, List.mem_iff_getElem, length_peanoSubdivide]
  exact ⟨fun ⟨r, hx⟩ ↦ ⟨_, ⟨r.1, r.2, rfl⟩, hx⟩, fun ⟨_, ⟨i, hi, rfl⟩, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩

private lemma uIoo_triadic_disjoint (a b : ℝ) :
    Disjoint (Set.uIoo a ((2 * a + b) / 3)) (Set.uIoo ((2 * a + b) / 3) ((a + 2 * b) / 3)) ∧
      Disjoint (Set.uIoo a ((2 * a + b) / 3)) (Set.uIoo ((a + 2 * b) / 3) b) ∧
      Disjoint (Set.uIoo ((2 * a + b) / 3) ((a + 2 * b) / 3)) (Set.uIoo ((a + 2 * b) / 3) b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIoo_of_lt (by linarith), Set.uIoo_of_lt (by linarith), Set.uIoo_of_lt (by linarith)]
    refine ⟨Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.1],
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.1],
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.1]⟩
  · simp [show (2 * a + a) / 3 = a by ring, show (a + 2 * a) / 3 = a by ring]
  · rw [Set.uIoo_of_gt (by linarith), Set.uIoo_of_gt (by linarith), Set.uIoo_of_gt (by linarith)]
    refine ⟨Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.1, h₂.2],
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.1, h₂.2],
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.1, h₂.2]⟩

/-- **Disjoint interiors**: distinct entries of `peanoSubdivide m p` have disjoint interiors. -/
theorem disjoint_orientedBoxOpen_peanoSubdivide (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ))
    {r₁ r₂ : ℕ} (hr₁ : r₁ < (peanoSubdivide m p).length)
    (hr₂ : r₂ < (peanoSubdivide m p).length) (hne : r₁ ≠ r₂) :
    Disjoint (orientedBoxOpen ((peanoSubdivide m p)[r₁]'hr₁))
      (orientedBoxOpen ((peanoSubdivide m p)[r₂]'hr₂)) := by
  induction m generalizing r₁ r₂ with
  | zero => rw [length_peanoSubdivide] at hr₁ hr₂; omega
  | succ m ih =>
    let a := p.1 (Fin.last m); let b := p.2 (Fin.last m)
    let q₁ := (2 * a + b) / 3; let q₂ := (a + 2 * b) / 3
    let L := peanoSubdivide m (Fin.init p.1, Fin.init p.2); let L' := L.reverse.map Prod.swap
    let S₀ := liftPeanoSlice L a q₁; let S₁ := liftPeanoSlice L' q₁ q₂
    let S₂ := liftPeanoSlice L q₂ b
    have hLlen : L.length = 3 ^ m := length_peanoSubdivide m _
    have hS0 : S₀.length = 3 ^ m := by simp [S₀, hLlen]
    have hS1 : S₁.length = 3 ^ m := by simp [S₁, L', hLlen]
    have hS2 : S₂.length = 3 ^ m := by simp [S₂, hLlen]
    have htri := uIoo_triadic_disjoint a b
    have hclass : ∀ (r : ℕ) (hr : r < (peanoSubdivide (m + 1) p).length),
        (∃ hrL : r < L.length, r < 3 ^ m ∧
          ∀ x ∈ orientedBoxOpen ((peanoSubdivide (m + 1) p)[r]'hr),
            Fin.init x ∈ orientedBoxOpen (L[r]'hrL) ∧ x (Fin.last m) ∈ Set.uIoo a q₁) ∨
        (∃ hrL : 3 ^ m - 1 - (r - 3 ^ m) < L.length, 3 ^ m ≤ r ∧ r < 3 ^ m + 3 ^ m ∧
          ∀ x ∈ orientedBoxOpen ((peanoSubdivide (m + 1) p)[r]'hr),
            Fin.init x ∈ orientedBoxOpen (L[3 ^ m - 1 - (r - 3 ^ m)]'hrL) ∧
            x (Fin.last m) ∈ Set.uIoo q₁ q₂) ∨
        (∃ hrL : r - (3 ^ m + 3 ^ m) < L.length,
          3 ^ m + 3 ^ m ≤ r ∧ r < 3 ^ m + 3 ^ m + 3 ^ m ∧
          ∀ x ∈ orientedBoxOpen ((peanoSubdivide (m + 1) p)[r]'hr),
            Fin.init x ∈ orientedBoxOpen (L[r - (3 ^ m + 3 ^ m)]'hrL) ∧
            x (Fin.last m) ∈ Set.uIoo q₂ b) := by
      intro r hr
      have hr3 : r < 3 ^ m + 3 ^ m + 3 ^ m := by rw [length_peanoSubdivide, pow_succ] at hr; omega
      have hr' : r < (S₀ ++ S₁ ++ S₂).length := by simp [hS0, hS1, hS2]; omega
      have hbox_eq : (peanoSubdivide (m + 1) p)[r]'hr = (S₀ ++ S₁ ++ S₂)[r]'hr' := rfl
      by_cases h0 : r < 3 ^ m
      · refine Or.inl ⟨by omega, h0, fun x hx ↦ ?_⟩
        rw [hbox_eq, List.getElem_append_left (by simp [hS0, hS1]; omega),
          List.getElem_append_left (by simp [hS0]; omega),
          orientedBoxOpen_liftPeanoSlice_getElem] at hx; exact hx
      · by_cases h1 : r < 3 ^ m + 3 ^ m
        · refine Or.inr (Or.inl ⟨by omega, by omega, h1, fun x hx ↦ ?_⟩)
          rw [hbox_eq, List.getElem_append_left (by simp [hS0, hS1]; omega),
            List.getElem_append_right (by simp [hS0]; omega),
            orientedBoxOpen_liftPeanoSlice_getElem] at hx
          rcases hx with ⟨hx1, hx2⟩
          simp only [hS0, L', List.getElem_map, List.getElem_reverse, hLlen,
            orientedBoxOpen_swap] at hx1; exact ⟨hx1, hx2⟩
        · refine Or.inr (Or.inr ⟨by omega, by omega, hr3, fun x hx ↦ ?_⟩)
          rw [hbox_eq, List.getElem_append_right (by simp [hS0, hS1]; omega),
            orientedBoxOpen_liftPeanoSlice_getElem] at hx
          simpa [List.length_append, hS0, hS1] using hx
    rw [Set.disjoint_left]; intro x hx1 hx2
    rcases hclass r₁ hr₁ with ⟨h1L, _, h1x⟩ | ⟨h1L, h1a, h1b, h1x⟩ | ⟨h1L, h1a, _, h1x⟩ <;>
      rcases hclass r₂ hr₂ with ⟨h2L, _, h2x⟩ | ⟨h2L, h2a, h2b, h2x⟩ | ⟨h2L, h2a, _, h2x⟩
    · exact Set.disjoint_left.mp (ih _ h1L h2L hne) (h1x x hx1).1 (h2x x hx2).1
    · exact Set.disjoint_left.mp htri.1 (h1x x hx1).2 (h2x x hx2).2
    · exact Set.disjoint_left.mp htri.2.1 (h1x x hx1).2 (h2x x hx2).2
    · exact Set.disjoint_left.mp htri.1 (h2x x hx2).2 (h1x x hx1).2
    · exact Set.disjoint_left.mp (ih _ h1L h2L (by omega)) (h1x x hx1).1 (h2x x hx2).1
    · exact Set.disjoint_left.mp htri.2.2 (h1x x hx1).2 (h2x x hx2).2
    · exact Set.disjoint_left.mp htri.2.1 (h2x x hx2).2 (h1x x hx1).2
    · exact Set.disjoint_left.mp htri.2.2 (h2x x hx2).2 (h1x x hx1).2
    · exact Set.disjoint_left.mp (ih _ h1L h2L (by omega)) (h1x x hx1).1 (h2x x hx2).1

/-- Distinct subboxes of `peanoSubdivide m p` overlap in a set of Lebesgue measure zero. -/
theorem volume_inter_peanoSubdivide_eq_zero (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ))
    {r₁ r₂ : ℕ} (hr₁ : r₁ < (peanoSubdivide m p).length)
    (hr₂ : r₂ < (peanoSubdivide m p).length) (hne : r₁ ≠ r₂) :
    volume (orientedBoxSet ((peanoSubdivide m p)[r₁]'hr₁) ∩
      orientedBoxSet ((peanoSubdivide m p)[r₂]'hr₂)) = 0 := by
  let q₁ := (peanoSubdivide m p)[r₁]'hr₁; let q₂ := (peanoSubdivide m p)[r₂]'hr₂
  have hdisj := disjoint_orientedBoxOpen_peanoSubdivide m p hr₁ hr₂ hne
  have hsub : orientedBoxSet q₁ ∩ orientedBoxSet q₂ ⊆
      (orientedBoxSet q₁ \ orientedBoxOpen q₁) ∪ (orientedBoxSet q₂ \ orientedBoxOpen q₂) :=
    fun x ⟨hx1, hx2⟩ ↦ by
      by_cases ho1 : x ∈ orientedBoxOpen q₁
      · exact Or.inr ⟨hx2, fun ho2 ↦ Set.disjoint_left.mp hdisj ho1 ho2⟩
      · exact Or.inl ⟨hx1, ho1⟩
  exact measure_mono_null hsub (measure_union_null
    (volume_orientedBoxSet_diff_open_eq_zero q₁) (volume_orientedBoxSet_diff_open_eq_zero q₂))

/-- Distinct subboxes of `peanoSubdivide m p` meet inside a single coordinate hyperplane. -/
theorem peanoSubdivide_inter_subset_hyperplane (m : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ))
    {r₁ r₂ : ℕ} (hr₁ : r₁ < (peanoSubdivide m p).length)
    (hr₂ : r₂ < (peanoSubdivide m p).length) (hne : r₁ ≠ r₂) :
    ∃ (j : Fin m) (c : ℝ),
      orientedBoxSet ((peanoSubdivide m p)[r₁]'hr₁) ∩
        orientedBoxSet ((peanoSubdivide m p)[r₂]'hr₂) ⊆ {x | x j = c} :=
  orientedBoxSet_inter_subset_hyperplane
    (disjoint_orientedBoxOpen_peanoSubdivide m p hr₁ hr₂ hne)

/-- Sanity check 1: on `[0, 1]` (`Fin 1 → ℝ`), `peanoSubdivide 1` produces `3` corner-chained
subintervals of length `1 / 3` covering `[0, 1]` with endpoints `0` and `1`. -/
theorem peanoSubdivide_unitInterval_sanity :
    let p : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 0, fun _ ↦ 1)
    let L := peanoSubdivide 1 p
    L.length = 3 ∧
      (L.head (peanoSubdivide_ne_nil 1 p)).1 = p.1 ∧
      (L.getLast (peanoSubdivide_ne_nil 1 p)).2 = p.2 ∧
      (∀ q ∈ L, ∀ j : Fin 1, |q.2 j - q.1 j| = 1 / 3) ∧
      (∀ q ∈ L, volume (orientedBoxSet q) = 1 / 3) ∧
      (⋃ q ∈ L, orientedBoxSet q) = orientedBoxSet p ∧
      (∀ (r : ℕ) (hr : r + 1 < L.length),
        (L[r]'(Nat.lt_of_succ_lt hr)).2 = (L[r + 1]'hr).1) := by
  dsimp only
  let p : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 0, fun _ ↦ 1)
  refine ⟨by rw [length_peanoSubdivide]; norm_num,
    head_fst_peanoSubdivide 1 p, getLast_snd_peanoSubdivide 1 p,
    fun q hq j ↦ by simpa [p] using abs_sub_mem_peanoSubdivide 1 p hq j,
    fun q hq ↦ by
      rw [volume_orientedBoxSet_of_mem_peanoSubdivide 1 p hq, volume_orientedBoxSet]; norm_num [p],
    biUnion_orientedBoxSet_peanoSubdivide 1 p,
    fun _ hr ↦ peanoSubdivide_corner_chain 1 p hr⟩

/-- Sanity check 2: on `[0, 1]^2` (`Fin 2 → ℝ`), `peanoSubdivide 2` produces `9` corner-chained
subsquares of side length `1 / 3`, Lebesgue area `1 / 9`, and coordinate-hyperplane overlaps
covering `[0, 1]^2` with endpoints `(0, 0)` and `(1, 1)`. -/
theorem peanoSubdivide_unitSquare_sanity :
    let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 0, fun _ ↦ 1)
    let L := peanoSubdivide 2 p
    L.length = 9 ∧
      (L.head (peanoSubdivide_ne_nil 2 p)).1 = p.1 ∧
      (L.getLast (peanoSubdivide_ne_nil 2 p)).2 = p.2 ∧
      (∀ q ∈ L, ∀ j : Fin 2, |q.2 j - q.1 j| = 1 / 3) ∧
      (∀ q ∈ L, volume (orientedBoxSet q) = 1 / 9) ∧
      (⋃ q ∈ L, orientedBoxSet q) = orientedBoxSet p ∧
      (∀ (r₁ r₂ : ℕ) (h₁ : r₁ < L.length) (h₂ : r₂ < L.length), r₁ ≠ r₂ →
        volume (orientedBoxSet (L[r₁]'h₁) ∩ orientedBoxSet (L[r₂]'h₂)) = 0) := by
  dsimp only
  let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 0, fun _ ↦ 1)
  refine ⟨by rw [length_peanoSubdivide]; norm_num,
    head_fst_peanoSubdivide 2 p, getLast_snd_peanoSubdivide 2 p,
    fun q hq j ↦ by simpa [p] using abs_sub_mem_peanoSubdivide 2 p hq j,
    fun q hq ↦ by
      rw [volume_orientedBoxSet_of_mem_peanoSubdivide 2 p hq, volume_orientedBoxSet]; norm_num [p],
    biUnion_orientedBoxSet_peanoSubdivide 2 p,
    fun _ _ h₁ h₂ hne ↦ volume_inter_peanoSubdivide_eq_zero 2 p h₁ h₂ hne⟩

end OrientedBox

end PaperLib.MeasureTheory
