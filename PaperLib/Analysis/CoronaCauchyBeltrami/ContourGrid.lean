/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CollarCutoff
public import PaperLib.Analysis.CoronaCauchyBeltrami.DiscreteHarmonic
public import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Convex.Segment

/-!
# Combinatorial Hole-Filling, Maximum Modulus on Grid Regions, and Component Splitting

This module builds the grid-combinatorial foundation for Treil's Carleson contour:

1. **4-connected hole-filling (`fillHoles4`)**: `gridBox`, `extComp4`, `fillHoles4`, escape paths
   outside `fillHoles4`, `filledHull (gridThickening M (fillHoles4 s R)) = gridThickening ...`,
   boundary cells belonging to `s`, disk containment (`fillHoles4_norm_le`), and the
   Maximum Modulus Principle on `fillHoles4` (`fillHoles4_max_modulus`).
2. **Dyadic mesh refinement & `VReachBdry`**: `gridRefineSet`, preservation of hole-freeness under
   dyadic refinement (`gridRefineSet_escape`), `vReachBdry_of_escape`, and exactness of
   `fillHoles4` on pairwise-open-disjoint dyadic families (`fillHoles4_gridRefine_eq`).
3. **Touching-component decomposition**: `exists_touching_components` and hole-freeness of each
   individual touching component (`touching_component_escape`).
-/

noncomputable section

open Complex Metric Set Filter Topology

namespace Complex

/-! ### Section 1: 4-Connected Paths, `extComp4`, `fillHoles4`, and Maximum Modulus -/

/-- Centered discrete Chebyshev box `[-R, R] × [-R, R]`. -/
@[expose] public def gridBox (R : ℤ) : Finset (ℤ × ℤ) :=
  discBox (0, 0) R

public lemma mem_gridBox_iff {R : ℤ} {p : ℤ × ℤ} :
    p ∈ gridBox R ↔ max |p.1| |p.2| ≤ R := by
  simp only [gridBox, discBox_def, Finset.mem_product, Finset.mem_Icc, zero_sub, zero_add,
    max_le_iff, abs_le]

private lemma max_abs_le_iff {x y R : ℤ} :
    max |x| |y| ≤ R ↔ -R ≤ x ∧ x ≤ R ∧ -R ≤ y ∧ y ≤ R := by
  rw [max_le_iff, abs_le, abs_le, and_assoc]

public lemma gridPath4_mono {P Q : ℤ × ℤ → Prop} (hPQ : ∀ a, P a → Q a)
    {p q : ℤ × ℤ} (h : GridPath4 P p q) : GridPath4 Q p q := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hPQ _ hstep.1, hPQ _ hstep.2.1, hstep.2.2⟩

public lemma gridPath4_symm {P : ℤ × ℤ → Prop} {p q : ℤ × ℤ}
    (h : GridPath4 P p q) : GridPath4 P q p := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, gridAdj4_symm.mp hstep.2.2⟩ ih

public lemma gridPath4_step {P : ℤ × ℤ → Prop} {p q : ℤ × ℤ}
    (hp : P p) (hq : P q) (h : gridAdj4 p q) : GridPath4 P p q :=
  Relation.ReflTransGen.single ⟨hp, hq, h⟩

public lemma gridPath4_east {P : ℤ × ℤ → Prop} (x y : ℤ) :
    ∀ n : ℕ, (∀ k : ℕ, k ≤ n → P (x + k, y)) → GridPath4 P (x, y) (x + n, y)
  | 0, _ => by simp only [Nat.cast_zero, add_zero]; exact .refl
  | n + 1, hP => by
    have ih := gridPath4_east x y n (fun k hk ↦ hP k (by omega))
    have hstep : P (x + n, y) ∧ P (x + (n + 1 : ℕ), y) ∧
        gridAdj4 (x + n, y) (x + (n + 1 : ℕ), y) := by
      refine ⟨hP n (by omega), hP (n + 1) le_rfl, Or.inl ⟨?_, rfl⟩⟩
      have : (x + (n : ℤ)) - (x + ((n + 1 : ℕ) : ℤ)) = -1 := by push_cast; omega
      rw [this]; norm_num
    exact ih.tail hstep

public lemma gridPath4_west {P : ℤ × ℤ → Prop} (x y : ℤ) :
    ∀ n : ℕ, (∀ k : ℕ, k ≤ n → P (x - k, y)) → GridPath4 P (x, y) (x - n, y)
  | 0, _ => by simp only [Nat.cast_zero, sub_zero]; exact .refl
  | n + 1, hP => by
    have ih := gridPath4_west x y n (fun k hk ↦ hP k (by omega))
    have hstep : P (x - n, y) ∧ P (x - (n + 1 : ℕ), y) ∧
        gridAdj4 (x - n, y) (x - (n + 1 : ℕ), y) := by
      refine ⟨hP n (by omega), hP (n + 1) le_rfl, Or.inl ⟨?_, rfl⟩⟩
      have : (x - (n : ℤ)) - (x - ((n + 1 : ℕ) : ℤ)) = 1 := by push_cast; omega
      rw [this]; norm_num
    exact ih.tail hstep

public lemma gridPath4_north {P : ℤ × ℤ → Prop} (x y : ℤ) :
    ∀ n : ℕ, (∀ k : ℕ, k ≤ n → P (x, y + k)) → GridPath4 P (x, y) (x, y + n)
  | 0, _ => by simp only [Nat.cast_zero, add_zero]; exact .refl
  | n + 1, hP => by
    have ih := gridPath4_north x y n (fun k hk ↦ hP k (by omega))
    have hstep : P (x, y + n) ∧ P (x, y + (n + 1 : ℕ)) ∧
        gridAdj4 (x, y + n) (x, y + (n + 1 : ℕ)) := by
      refine ⟨hP n (by omega), hP (n + 1) le_rfl, Or.inr ⟨rfl, ?_⟩⟩
      have : (y + (n : ℤ)) - (y + ((n + 1 : ℕ) : ℤ)) = -1 := by push_cast; omega
      rw [this]; norm_num
    exact ih.tail hstep

public lemma gridPath4_south {P : ℤ × ℤ → Prop} (x y : ℤ) :
    ∀ n : ℕ, (∀ k : ℕ, k ≤ n → P (x, y - k)) → GridPath4 P (x, y) (x, y - n)
  | 0, _ => by simp only [Nat.cast_zero, sub_zero]; exact .refl
  | n + 1, hP => by
    have ih := gridPath4_south x y n (fun k hk ↦ hP k (by omega))
    have hstep : P (x, y - n) ∧ P (x, y - (n + 1 : ℕ)) ∧
        gridAdj4 (x, y - n) (x, y - (n + 1 : ℕ)) := by
      refine ⟨hP n (by omega), hP (n + 1) le_rfl, Or.inr ⟨rfl, ?_⟩⟩
      have : (y - (n : ℤ)) - (y - ((n + 1 : ℕ) : ℤ)) = 1 := by push_cast; omega
      rw [this]; norm_num
    exact ih.tail hstep

/-- Along any `GridPath4 P p q` starting inside `V` and ending outside `V`, there is a first step
exiting `V`. -/
public lemma gridPath4_first_exit {P : ℤ × ℤ → Prop} {V : Finset (ℤ × ℤ)}
    {p q : ℤ × ℤ} (hpath : GridPath4 P p q) (hpV : p ∈ V) (hqV : q ∉ V) :
    ∃ p' ∈ V, ∃ q' ∉ V, P q' ∧ gridAdj4 p' q' ∧
      GridPath4 (fun a ↦ P a ∧ a ∈ V) p p' := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hqV hpV)
  | head hstep hrest ih =>
    rename_i a b
    by_cases hbV : b ∈ V
    · obtain ⟨p', hp'V, q', hq'V, hPq', hadj, hsub⟩ := ih hbV
      exact ⟨p', hp'V, q', hq'V, hPq', hadj,
        Relation.ReflTransGen.head ⟨⟨hstep.1, hpV⟩, ⟨hstep.2.1, hbV⟩, hstep.2.2⟩ hsub⟩
    · exact ⟨a, hpV, b, hbV, hstep.2.1, hstep.2.2, .refl⟩

/-- Exterior 4-component of `s` inside `gridBox (R + 4)`: cells outside `s` that 4-connect in
`ℤ² \ s` to the outer shell `R + 3 ≤ max |q.1| |q.2|` of `gridBox (R + 4)`. -/
@[expose] public def extComp4 (s : Finset (ℤ × ℤ)) (R : ℤ) : Finset (ℤ × ℤ) :=
  @Finset.filter _ (fun p ↦ p ∉ s ∧ ∃ q ∈ gridBox (R + 4),
    R + 3 ≤ max |q.1| |q.2| ∧ GridPath4 (fun a ↦ a ∉ s) p q) (Classical.decPred _)
    (gridBox (R + 4))

public lemma mem_extComp4_iff {s : Finset (ℤ × ℤ)} {R : ℤ} {p : ℤ × ℤ} :
    p ∈ extComp4 s R ↔ p ∈ gridBox (R + 4) ∧ p ∉ s ∧ ∃ q ∈ gridBox (R + 4),
      R + 3 ≤ max |q.1| |q.2| ∧ GridPath4 (fun a ↦ a ∉ s) p q := by
  simp only [extComp4, Finset.mem_filter]

/-- 4-connected hole-filling of `s` inside `gridBox (R + 4)`. -/
@[expose] public def fillHoles4 (s : Finset (ℤ × ℤ)) (R : ℤ) : Finset (ℤ × ℤ) :=
  gridBox (R + 4) \ extComp4 s R

public lemma subset_fillHoles4 {s : Finset (ℤ × ℤ)} {R : ℤ}
    (hsR : ∀ p ∈ s, max |p.1| |p.2| ≤ R) : s ⊆ fillHoles4 s R := by
  intro p hp
  refine Finset.mem_sdiff.mpr ⟨mem_gridBox_iff.mpr (by have := hsR p hp; omega), ?_⟩
  intro hext
  exact (mem_extComp4_iff.mp hext).2.1 hp

public lemma fillHoles4_bounds {s : Finset (ℤ × ℤ)} {R : ℤ} (hR : 0 ≤ R)
    (hsR : ∀ p ∈ s, max |p.1| |p.2| ≤ R) {p : ℤ × ℤ} (hp : p ∈ fillHoles4 s R) :
    max |p.1| |p.2| ≤ R := by
  by_contra hgt
  push Not at hgt
  have hpbox : max |p.1| |p.2| ≤ R + 4 := mem_gridBox_iff.mp (Finset.mem_sdiff.mp hp).1
  rcases max_abs_le_iff.mp hpbox with ⟨hpx1, hpx2, hpy1, hpy2⟩
  have hp_not_ext : p ∉ extComp4 s R := (Finset.mem_sdiff.mp hp).2
  have hp_not_s : p ∉ s := fun h ↦ not_lt.mpr (hsR p h) hgt
  have hmem_ext : p ∈ extComp4 s R := by
    refine mem_extComp4_iff.mpr ⟨mem_gridBox_iff.mpr hpbox, hp_not_s, ?_⟩
    by_cases h3 : R + 3 ≤ max |p.1| |p.2|
    · exact ⟨p, mem_gridBox_iff.mpr hpbox, h3, .refl⟩
    · have hp2 : max |p.1| |p.2| ≤ R + 2 := by omega
      rcases max_abs_le_iff.mp hp2 with ⟨hpx1', hpx2', hpy1', hpy2'⟩
      have hcase : R + 1 ≤ p.1 ∨ p.1 ≤ -(R + 1) ∨ R + 1 ≤ p.2 ∨ p.2 ≤ -(R + 1) := by
        rcases lt_max_iff.mp hgt with h | h
        · rcases lt_abs.mp h with h1 | h1
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
        · rcases lt_abs.mp h with h1 | h1
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
      rcases hcase with hx1 | hx2 | hy1 | hy2
      · let n : ℕ := (R + 3 - p.1).toNat
        have hn : p.1 + (n : ℤ) = R + 3 := by dsimp [n]; omega
        refine ⟨(R + 3, p.2), mem_gridBox_iff.mpr (max_abs_le_iff.mpr
          ⟨by omega, by omega, hpy1, hpy2⟩), le_max_of_le_left
          (by dsimp; rw [abs_of_nonneg (by omega)]), ?_⟩
        rw [← hn]
        exact gridPath4_east p.1 p.2 n fun k _ hmem ↦ by
          rcases max_abs_le_iff.mp (hsR _ hmem) with ⟨_, h2, _, _⟩; omega
      · let n : ℕ := (p.1 + (R + 3)).toNat
        have hn : p.1 - (n : ℤ) = -(R + 3) := by dsimp [n]; omega
        refine ⟨(-(R + 3), p.2), mem_gridBox_iff.mpr (max_abs_le_iff.mpr
          ⟨by omega, by omega, hpy1, hpy2⟩), le_max_of_le_left
          (by dsimp; rw [abs_neg, abs_of_nonneg (by omega)]), ?_⟩
        rw [← hn]
        exact gridPath4_west p.1 p.2 n fun k _ hmem ↦ by
          rcases max_abs_le_iff.mp (hsR _ hmem) with ⟨h1, _, _, _⟩; omega
      · let n : ℕ := (R + 3 - p.2).toNat
        have hn : p.2 + (n : ℤ) = R + 3 := by dsimp [n]; omega
        refine ⟨(p.1, R + 3), mem_gridBox_iff.mpr (max_abs_le_iff.mpr
          ⟨hpx1, hpx2, by omega, by omega⟩), le_max_of_le_right
          (by dsimp; rw [abs_of_nonneg (by omega)]), ?_⟩
        rw [← hn]
        exact gridPath4_north p.1 p.2 n fun k _ hmem ↦ by
          rcases max_abs_le_iff.mp (hsR _ hmem) with ⟨_, _, _, h4⟩; omega
      · let n : ℕ := (p.2 + (R + 3)).toNat
        have hn : p.2 - (n : ℤ) = -(R + 3) := by dsimp [n]; omega
        refine ⟨(p.1, -(R + 3)), mem_gridBox_iff.mpr (max_abs_le_iff.mpr
          ⟨hpx1, hpx2, by omega, by omega⟩), le_max_of_le_right
          (by dsimp; rw [abs_neg, abs_of_nonneg (by omega)]), ?_⟩
        rw [← hn]
        exact gridPath4_south p.1 p.2 n fun k _ hmem ↦ by
          rcases max_abs_le_iff.mp (hsR _ hmem) with ⟨_, _, h3, _⟩; omega
  exact hp_not_ext hmem_ext

private lemma gridPath4_to_not_fillHoles4 {s : Finset (ℤ × ℤ)} {R : ℤ} {p q : ℤ × ℤ}
    (hqbox : q ∈ gridBox (R + 4)) (hq3 : R + 3 ≤ max |q.1| |q.2|)
    (hpath : GridPath4 (fun a ↦ a ∉ s) p q) :
    GridPath4 (fun a ↦ a ∉ fillHoles4 s R) p q := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hstep hrest ih =>
    rename_i a b
    have ha_nf : a ∉ fillHoles4 s R := fun haf ↦ by
      have habox : a ∈ gridBox (R + 4) := (Finset.mem_sdiff.mp haf).1
      exact (Finset.mem_sdiff.mp haf).2 (mem_extComp4_iff.mpr
        ⟨habox, hstep.1, q, hqbox, hq3, Relation.ReflTransGen.head hstep hrest⟩)
    have hb_nf : b ∉ fillHoles4 s R := fun hbf ↦ by
      have hbbox : b ∈ gridBox (R + 4) := (Finset.mem_sdiff.mp hbf).1
      exact (Finset.mem_sdiff.mp hbf).2 (mem_extComp4_iff.mpr
        ⟨hbbox, hstep.2.1, q, hqbox, hq3, hrest⟩)
    exact Relation.ReflTransGen.head ⟨ha_nf, hb_nf, hstep.2.2⟩ ih

public lemma fillHoles4_escape {s : Finset (ℤ × ℤ)} {R : ℤ} {p : ℤ × ℤ}
    (hp : p ∉ fillHoles4 s R) :
    ∃ q, R + 3 ≤ max |q.1| |q.2| ∧ GridPath4 (fun a ↦ a ∉ fillHoles4 s R) p q := by
  by_cases hpbox : p ∈ gridBox (R + 4)
  · have hpext : p ∈ extComp4 s R := by
      by_contra hne; exact hp (Finset.mem_sdiff.mpr ⟨hpbox, hne⟩)
    rcases (mem_extComp4_iff.mp hpext).2 with ⟨_, q, hqbox, hq3, hpath⟩
    exact ⟨q, hq3, gridPath4_to_not_fillHoles4 hqbox hq3 hpath⟩
  · have hgt : R + 4 < max |p.1| |p.2| := not_le.mp (fun h ↦ hpbox (mem_gridBox_iff.mpr h))
    exact ⟨p, by omega, .refl⟩

public lemma filledHull_gridThickening_fillHoles4 (M : ℕ) (s : Finset (ℤ × ℤ)) (R : ℤ)
    (hR : 0 ≤ R) (hsR : ∀ p ∈ s, max |p.1| |p.2| ≤ R) :
    TauCeti.filledHull (gridThickening M (fillHoles4 s R)) =
      gridThickening M (fillHoles4 s R) :=
  filledHull_gridThickening_eq_self M (fillHoles4 s R) R hR
    (fun _ hp ↦ fillHoles4_bounds hR hsR hp) (fun _ hp ↦ fillHoles4_escape hp)

/-- Any cell in `fillHoles4 s R` that is 4-adjacent to a cell outside `fillHoles4 s R` must belong
to the original set `s`. -/
public lemma mem_s_of_mem_fillHoles4_adj4 {s : Finset (ℤ × ℤ)} {R : ℤ} (hR : 0 ≤ R)
    (hsR : ∀ r ∈ s, max |r.1| |r.2| ≤ R) {p q : ℤ × ℤ}
    (hp : p ∈ fillHoles4 s R) (hq : q ∉ fillHoles4 s R) (hadj : gridAdj4 p q) : p ∈ s := by
  by_contra hps
  rcases max_abs_le_iff.mp (fillHoles4_bounds hR hsR hp) with ⟨hpx1, hpx2, hpy1, hpy2⟩
  have hqbox : q ∈ gridBox (R + 4) := by
    refine mem_gridBox_iff.mpr (max_abs_le_iff.mpr ?_)
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := abs_le.mp h1.le; exact ⟨by omega, by omega, by omega, by omega⟩
    · have := abs_le.mp h2.le; exact ⟨by omega, by omega, by omega, by omega⟩
  have hqext : q ∈ extComp4 s R := by
    by_contra hne; exact hq (Finset.mem_sdiff.mpr ⟨hqbox, hne⟩)
  rcases (mem_extComp4_iff.mp hqext).2 with ⟨hqs, t, htbox, ht3, hpath⟩
  have hpext : p ∈ extComp4 s R := mem_extComp4_iff.mpr
    ⟨(Finset.mem_sdiff.mp hp).1, hps, t, htbox, ht3,
      Relation.ReflTransGen.head ⟨hps, hqs, hadj⟩ hpath⟩
  exact (Finset.mem_sdiff.mp hp).2 hpext

/-- Disk containment for `fillHoles4`: if every cell of `s` lies in `closedBall 0 r`, then so does
every cell of `fillHoles4 s R`. -/
public lemma fillHoles4_norm_le {M : ℕ} {s : Finset (ℤ × ℤ)} {R : ℤ} (hR : 0 ≤ R)
    (hsR : ∀ q ∈ s, max |q.1| |q.2| ≤ R) {r : ℝ}
    (hs_rad : ∀ q ∈ s, ∀ w ∈ dyadicSquare M q, ‖w‖ ≤ r)
    {p : ℤ × ℤ} (hp : p ∈ fillHoles4 s R) {w : ℂ} (hw : w ∈ dyadicSquare M p) :
    ‖w‖ ≤ r := by
  by_contra hgt
  push Not at hgt
  set d := dyadicSide M
  have hd : 0 < d := dyadicSide_pos M
  rcases max_abs_le_iff.mp (fillHoles4_bounds hR hsR hp) with ⟨hpx1, hpx2, hpy1, hpy2⟩
  have hp_not_ext : p ∉ extComp4 s R := (Finset.mem_sdiff.mp hp).2
  have hp_not_s : p ∉ s := fun h ↦ not_lt.mpr (hs_rad p h w hw) hgt
  have hmem_ext : p ∈ extComp4 s R := by
    refine mem_extComp4_iff.mpr ⟨(Finset.mem_sdiff.mp hp).1, hp_not_s, ?_⟩
    by_cases hx0 : 0 ≤ p.1
    · let n : ℕ := (R + 3 - p.1).toNat
      have hn : p.1 + (n : ℤ) = R + 3 := by dsimp [n]; omega
      refine ⟨(R + 3, p.2), mem_gridBox_iff.mpr (max_abs_le_iff.mpr
        ⟨by omega, by omega, by omega, by omega⟩), le_max_of_le_left
        (by dsimp; rw [abs_of_nonneg (by omega)]), ?_⟩
      rw [← hn]
      refine gridPath4_east p.1 p.2 n fun k _ hmem ↦ ?_
      let wk : ℂ := ⟨w.re + (k : ℝ) * d, w.im⟩
      have hwk : wk ∈ dyadicSquare M (p.1 + k, p.2) := by
        refine ⟨?_, ?_, hw.2.2.1, hw.2.2.2⟩ <;>
          (dsimp [wk]; push_cast; nlinarith [hw.1, hw.2.1])
      have hwre : 0 ≤ w.re := by
        have hp1 : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hx0
        nlinarith [hw.1]
      have hnorm : ‖w‖ ≤ ‖wk‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        dsimp [wk]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) * d := by positivity
        nlinarith
      linarith [hs_rad _ hmem wk hwk]
    · let n : ℕ := (p.1 + (R + 3)).toNat
      have hn : p.1 - (n : ℤ) = -(R + 3) := by dsimp [n]; omega
      refine ⟨(-(R + 3), p.2), mem_gridBox_iff.mpr (max_abs_le_iff.mpr
        ⟨by omega, by omega, by omega, by omega⟩), le_max_of_le_left
        (by dsimp; rw [abs_neg, abs_of_nonneg (by omega)]), ?_⟩
      rw [← hn]
      refine gridPath4_west p.1 p.2 n fun k _ hmem ↦ ?_
      let wk : ℂ := ⟨w.re - (k : ℝ) * d, w.im⟩
      have hwk : wk ∈ dyadicSquare M (p.1 - k, p.2) := by
        refine ⟨?_, ?_, hw.2.2.1, hw.2.2.2⟩ <;>
          (dsimp [wk]; push_cast; nlinarith [hw.1, hw.2.1])
      have hwre : w.re ≤ 0 := by
        have hp1 : (p.1 : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : p.1 + 1 ≤ 0)
        nlinarith [hw.2.1]
      have hnorm : ‖w‖ ≤ ‖wk‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        dsimp [wk]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) * d := by positivity
        nlinarith
      linarith [hs_rad _ hmem wk hwk]
  exact hp_not_ext hmem_ext

private lemma dyadicSquare_subset_closure_open (M : ℕ) (p : ℤ × ℤ) :
    dyadicSquare M p ⊆ closure (dyadicOpenSquare M p) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  set c := dyadicCenter M p
  have hc : c ∈ dyadicOpenSquare M p := dyadicCenter_mem_openSquare M p
  let t : ℝ := min (1 / 2) (ε / (2 * (‖c - z‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let w : ℂ := ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * c
  refine ⟨w, ?_, ?_⟩
  · have hwre : w.re = (1 - t) * z.re + t * c.re := by simp [w]
    have hwim : w.im = (1 - t) * z.im + t * c.im := by simp [w]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hwre]; nlinarith [hz.1, hc.1]
    · rw [hwre]; nlinarith [hz.2.1, hc.2.1]
    · rw [hwim]; nlinarith [hz.2.2.1, hc.2.2.1]
    · rw [hwim]; nlinarith [hz.2.2.2, hc.2.2.2]
  · have hdiff : z - w = -(t : ℂ) * (c - z) := by dsimp [w]; push_cast; ring
    rw [dist_eq_norm, hdiff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0]
    have ht_le : t ≤ ε / (2 * (‖c - z‖ + 1)) := min_le_right _ _
    have hpos : 0 < ‖c - z‖ + 1 := by positivity
    calc t * ‖c - z‖ ≤ (ε / (2 * (‖c - z‖ + 1))) * ‖c - z‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      _ = (ε / 2) * (‖c - z‖ / (‖c - z‖ + 1)) := by field_simp
      _ ≤ (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) (by linarith)
      _ < ε := by linarith

/-- **Maximum Modulus Principle on `fillHoles4`**: if `f` is holomorphic on `ball 0 1`, every cell
of `s` lies in `closedBall 0 r` (`r < 1`), and `‖f‖ ≤ C` on `⋃ q ∈ s, dyadicSquare M q`,
then `‖f‖ ≤ C` on `⋃ p ∈ fillHoles4 s R, dyadicSquare M p`. -/
public theorem fillHoles4_max_modulus {M : ℕ} {s : Finset (ℤ × ℤ)} {R : ℤ} (hR : 0 ≤ R)
    (hsR : ∀ q ∈ s, max |q.1| |q.2| ≤ R) {r : ℝ} (hr : r < 1)
    (hs_rad : ∀ q ∈ s, ∀ w ∈ dyadicSquare M q, ‖w‖ ≤ r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {C : ℝ} (hfC : ∀ q ∈ s, ∀ w ∈ dyadicSquare M q, ‖f w‖ ≤ C)
    {p : ℤ × ℤ} (hp : p ∈ fillHoles4 s R) {z : ℂ} (hz : z ∈ dyadicSquare M p) :
    ‖f z‖ ≤ C := by
  classical
  by_cases hps : p ∈ s
  · exact hfC p hps z hz
  let H : Finset (ℤ × ℤ) := fillHoles4 s R \ s
  let KH : Set ℂ := ⋃ q ∈ H, dyadicSquare M q
  let O : Set ℂ := interior KH
  let Ks : Set ℂ := ⋃ q ∈ s, dyadicSquare M q
  have hKH_closed : IsClosed KH :=
    Set.Finite.isClosed_biUnion H.finite_toSet fun q _ ↦ isClosed_dyadicSquare M q
  have hKH_sub_ball : KH ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨q, hq, hwq⟩
    have hle := fillHoles4_norm_le hR hsR hs_rad (Finset.mem_sdiff.mp hq).1 hwq
    exact mem_ball_zero_iff.mpr (lt_of_le_of_lt hle hr)
  have hclO_sub_KH : closure O ⊆ KH :=
    closure_minimal interior_subset hKH_closed
  have hKH_sub_clO : KH ⊆ closure O := by
    intro w hw
    rcases Set.mem_iUnion₂.mp hw with ⟨q, hq, hwq⟩
    have hopen_sub : dyadicOpenSquare M q ⊆ O :=
      interior_maximal ((dyadicOpenSquare_subset_square M q).trans (Set.subset_biUnion_of_mem hq))
        (isOpen_dyadicOpenSquare M q)
    exact closure_mono hopen_sub (dyadicSquare_subset_closure_open M q hwq)
  have hclO_eq : closure O = KH := Subset.antisymm hclO_sub_KH hKH_sub_clO
  have hO_bdd : Bornology.IsBounded O :=
    isBounded_ball.subset (interior_subset.trans hKH_sub_ball)
  have hdO : DiffContOnCl ℂ f O :=
    ⟨hf.mono (interior_subset.trans hKH_sub_ball),
      hf.continuousOn.mono (hclO_sub_KH.trans hKH_sub_ball)⟩
  have hfront : ∀ w ∈ frontier O, w ∈ Ks := by
    intro w hw
    by_contra hwKs
    have hwKH : w ∈ KH := hclO_sub_KH hw.1
    have hw_not_O : w ∉ O := by simpa [O, interior_interior] using hw.2
    rcases Set.mem_iUnion₂.mp hwKH with ⟨p₀, hp₀H, hwp₀⟩
    have hp₀_fill : p₀ ∈ fillHoles4 s R := (Finset.mem_sdiff.mp hp₀H).1
    have hp₀_not_s : p₀ ∉ s := (Finset.mem_sdiff.mp hp₀H).2
    have hp₀R : max |p₀.1| |p₀.2| ≤ R := fillHoles4_bounds hR hsR hp₀_fill
    set d := dyadicSide M
    have hd : 0 < d := dyadicSide_pos M
    let Sfar : Finset (ℤ × ℤ) := (discBox p₀ 2).filter fun q ↦ w ∉ dyadicSquare M q
    have hfar_closed : IsClosed (⋃ q ∈ Sfar, dyadicSquare M q) :=
      Set.Finite.isClosed_biUnion Sfar.finite_toSet fun q _ ↦ isClosed_dyadicSquare M q
    have hw_not_far : w ∉ ⋃ q ∈ Sfar, dyadicSquare M q := by
      intro hm
      rcases Set.mem_iUnion₂.mp hm with ⟨q, hq, hwq⟩
      exact (Finset.mem_filter.mp hq).2 hwq
    have hnot_sub : ¬ ((⋃ q ∈ Sfar, dyadicSquare M q)ᶜ ∩ ball w (d / 2) ⊆ KH) :=
      fun hsub ↦ hw_not_O (mem_interior.mpr ⟨_, hsub,
        hfar_closed.isOpen_compl.inter isOpen_ball,
        ⟨hw_not_far, Metric.mem_ball_self (by positivity)⟩⟩)
    obtain ⟨u, ⟨hu_not_far, hu_ball⟩, hu_not_KH⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨q₀, huq₀⟩ := exists_dyadicSquare_mem M u
    have hq₀_box : q₀ ∈ discBox p₀ 2 := by
      have hdist : ‖u - w‖ < d / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu_ball
      have hre : |u.re - w.re| < d / 2 :=
        lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (u - w)) hdist
      have him : |u.im - w.im| < d / 2 :=
        lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (u - w)) hdist
      rw [abs_lt] at hre him
      have hq1_lo : (p₀.1 : ℝ) - 2 < (q₀.1 : ℝ) + 1 := by nlinarith [hwp₀.1, huq₀.2.1]
      have hq1_hi : (q₀.1 : ℝ) < (p₀.1 : ℝ) + 2 + 1 := by nlinarith [hwp₀.2.1, huq₀.1]
      have hq2_lo : (p₀.2 : ℝ) - 2 < (q₀.2 : ℝ) + 1 := by
        nlinarith [hwp₀.2.2.1, huq₀.2.2.2]
      have hq2_hi : (q₀.2 : ℝ) < (p₀.2 : ℝ) + 2 + 1 := by
        nlinarith [hwp₀.2.2.2, huq₀.2.2.1]
      have h1 : p₀.1 - 2 ≤ q₀.1 := by
        have : p₀.1 - 2 < q₀.1 + 1 := by exact_mod_cast hq1_lo
        omega
      have h2 : q₀.1 ≤ p₀.1 + 2 := by
        have : q₀.1 < p₀.1 + 2 + 1 := by exact_mod_cast hq1_hi
        omega
      have h3 : p₀.2 - 2 ≤ q₀.2 := by
        have : p₀.2 - 2 < q₀.2 + 1 := by exact_mod_cast hq2_lo
        omega
      have h4 : q₀.2 ≤ p₀.2 + 2 := by
        have : q₀.2 < p₀.2 + 2 + 1 := by exact_mod_cast hq2_hi
        omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩
    have hwq₀ : w ∈ dyadicSquare M q₀ := by
      by_contra hnq
      exact hu_not_far (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hq₀_box, hnq⟩) huq₀)
    have hq₀_not_H : q₀ ∉ H := fun h ↦ hu_not_KH (Set.mem_biUnion h huq₀)
    have hq₀_not_s : q₀ ∉ s := fun h ↦ hwKs (Set.mem_biUnion h hwq₀)
    have hq₀_not_fill : q₀ ∉ fillHoles4 s R := fun h ↦
      hq₀_not_H (Finset.mem_sdiff.mpr ⟨h, hq₀_not_s⟩)
    have hq₀_grid : q₀ ∈ gridBox (R + 4) := by
      rcases Finset.mem_product.mp hq₀_box with ⟨h1, h2⟩
      rw [Finset.mem_Icc] at h1 h2
      rcases max_abs_le_iff.mp hp₀R with ⟨hr1, hr2, hr3, hr4⟩
      exact mem_gridBox_iff.mpr (max_abs_le_iff.mpr ⟨by omega, by omega, by omega, by omega⟩)
    have hq₀_ext : q₀ ∈ extComp4 s R := by
      by_contra hne; exact hq₀_not_fill (Finset.mem_sdiff.mpr ⟨hq₀_grid, hne⟩)
    rcases (mem_extComp4_iff.mp hq₀_ext).2 with ⟨_, t, htbox, ht3, hq₀_path⟩
    let mid : ℤ × ℤ := (q₀.1, p₀.2)
    have hwmid : w ∈ dyadicSquare M mid := ⟨hwq₀.1, hwq₀.2.1, hwp₀.2.2.1, hwp₀.2.2.2⟩
    have hmid_not_s : mid ∉ s := fun h ↦ hwKs (Set.mem_biUnion h hwmid)
    have hdx1 : p₀.1 ≤ q₀.1 + 1 := by
      have h : (p₀.1 : ℝ) ≤ (q₀.1 : ℝ) + 1 := by nlinarith [hwp₀.1, hwq₀.2.1]
      exact_mod_cast h
    have hdx2 : q₀.1 ≤ p₀.1 + 1 := by
      have h : (q₀.1 : ℝ) ≤ (p₀.1 : ℝ) + 1 := by nlinarith [hwp₀.2.1, hwq₀.1]
      exact_mod_cast h
    have hdy1 : p₀.2 ≤ q₀.2 + 1 := by
      have h : (p₀.2 : ℝ) ≤ (q₀.2 : ℝ) + 1 := by nlinarith [hwp₀.2.2.1, hwq₀.2.2.2]
      exact_mod_cast h
    have hdy2 : q₀.2 ≤ p₀.2 + 1 := by
      have h : (q₀.2 : ℝ) ≤ (p₀.2 : ℝ) + 1 := by nlinarith [hwp₀.2.2.2, hwq₀.2.2.1]
      exact_mod_cast h
    have hpath1 : GridPath4 (fun a ↦ a ∉ s) p₀ mid := by
      by_cases h : p₀.1 = q₀.1
      · have : p₀ = mid := Prod.ext h rfl
        rw [this]; exact .refl
      · have habs : |p₀.1 - mid.1| = 1 := by
          dsimp [mid]
          rcases lt_or_gt_of_ne h with hlt | hgt
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        exact gridPath4_step hp₀_not_s hmid_not_s (Or.inl ⟨habs, rfl⟩)
    have hpath2 : GridPath4 (fun a ↦ a ∉ s) mid q₀ := by
      by_cases h : p₀.2 = q₀.2
      · have : mid = q₀ := Prod.ext rfl h
        rw [this]; exact .refl
      · have habs : |mid.2 - q₀.2| = 1 := by
          dsimp [mid]
          rcases lt_or_gt_of_ne h with hlt | hgt
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        exact gridPath4_step hmid_not_s hq₀_not_s (Or.inr ⟨rfl, habs⟩)
    have hp₀_ext : p₀ ∈ extComp4 s R := mem_extComp4_iff.mpr
      ⟨(Finset.mem_sdiff.mp hp₀_fill).1, hp₀_not_s, t, htbox, ht3,
        (hpath1.trans hpath2).trans hq₀_path⟩
    exact (Finset.mem_sdiff.mp hp₀_fill).2 hp₀_ext
  have hz_clO : z ∈ closure O := by
    rw [hclO_eq]
    exact Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hp, hps⟩) hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hO_bdd hdO
    (fun w hw ↦ by
      rcases Set.mem_iUnion₂.mp (hfront w hw) with ⟨q, hq, hwq⟩
      exact hfC q hq w hwq) hz_clO

/-! ### Section 2: Dyadic Mesh Refinement, `VReachBdry`, and Exactness of `fillHoles4` -/

/-- Level-`k` uniform refinement of a finite set `s` of level-`M` grid cells (`M ≤ k`). -/
@[expose] public def gridRefineSet (k M : ℕ) (s : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  s.biUnion fun p ↦ gridRefineSquare k M p

public lemma gridRefineSet_def (k M : ℕ) (s : Finset (ℤ × ℤ)) :
    gridRefineSet k M s = s.biUnion fun p ↦ gridRefineSquare k M p := rfl

@[simp] public lemma gridRefineSet_empty (k M : ℕ) : gridRefineSet k M ∅ = ∅ := by
  simp [gridRefineSet]

public lemma mem_gridRefineSquare_iff {M n : ℕ} {p q : ℤ × ℤ} :
    q ∈ gridRefineSquare M n p ↔
      p.1 * (2 : ℤ) ^ (M - n) ≤ q.1 ∧ q.1 < (p.1 + 1) * (2 : ℤ) ^ (M - n) ∧
      p.2 * (2 : ℤ) ^ (M - n) ≤ q.2 ∧ q.2 < (p.2 + 1) * (2 : ℤ) ^ (M - n) := by
  simp only [gridRefineSquare_def, Finset.mem_product, Finset.mem_Ico, and_assoc]

public lemma mem_gridRefineSquare_iff_parent {M n : ℕ} {p q : ℤ × ℤ} :
    q ∈ gridRefineSquare M n p ↔ dyadicParent^[M - n] q = p := by
  rw [mem_gridRefineSquare_iff, dyadicParent_iter_eq_iff (M - n) q p]

public lemma biUnion_gridRefineSet_eq {k M : ℕ} (hMk : M ≤ k) (s : Finset (ℤ × ℤ)) :
    (⋃ q ∈ gridRefineSet k M s, dyadicSquare k q) = ⋃ p ∈ s, dyadicSquare M p := by
  ext z
  simp only [gridRefineSet, Finset.mem_biUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨q, ⟨p, hps, hqp⟩, hzq⟩
    refine ⟨p, hps, ?_⟩
    rw [← biUnion_gridRefineSquare_eq hMk p]
    exact Set.mem_biUnion hqp hzq
  · rintro ⟨p, hps, hzp⟩
    rw [← biUnion_gridRefineSquare_eq hMk p] at hzp
    rcases Set.mem_iUnion₂.mp hzp with ⟨q, hqp, hzq⟩
    exact ⟨q, ⟨p, hps, hqp⟩, hzq⟩

/-- Any two cells inside `gridRefineSquare M n p` are 4-connected inside it. -/
public lemma gridRefineSquare_path4 {M n : ℕ} {p a b : ℤ × ℤ}
    (ha : a ∈ gridRefineSquare M n p) (hb : b ∈ gridRefineSquare M n p) :
    GridPath4 (fun x ↦ x ∈ gridRefineSquare M n p) a b := by
  rcases mem_gridRefineSquare_iff.mp ha with ⟨ha1, ha2, ha3, ha4⟩
  rcases mem_gridRefineSquare_iff.mp hb with ⟨hb1, hb2, hb3, hb4⟩
  have h1 : GridPath4 (fun x ↦ x ∈ gridRefineSquare M n p) a (b.1, a.2) := by
    by_cases h : a.1 ≤ b.1
    · let d : ℕ := (b.1 - a.1).toNat
      have hd : a.1 + (d : ℤ) = b.1 := by dsimp [d]; omega
      rw [← hd]
      exact gridPath4_east a.1 a.2 d fun k hk ↦
        mem_gridRefineSquare_iff.mpr ⟨by omega, by omega, ha3, ha4⟩
    · let d : ℕ := (a.1 - b.1).toNat
      have hd : a.1 - (d : ℤ) = b.1 := by dsimp [d]; omega
      rw [← hd]
      exact gridPath4_west a.1 a.2 d fun k hk ↦
        mem_gridRefineSquare_iff.mpr ⟨by omega, by omega, ha3, ha4⟩
  have h2 : GridPath4 (fun x ↦ x ∈ gridRefineSquare M n p) (b.1, a.2) b := by
    by_cases h : a.2 ≤ b.2
    · let d : ℕ := (b.2 - a.2).toNat
      have hd : a.2 + (d : ℤ) = b.2 := by dsimp [d]; omega
      have hgoal : (b.1, a.2 + (d : ℤ)) = b := Prod.ext rfl hd
      rw [← hgoal]
      exact gridPath4_north b.1 a.2 d fun k hk ↦
        mem_gridRefineSquare_iff.mpr ⟨hb1, hb2, by omega, by omega⟩
    · let d : ℕ := (a.2 - b.2).toNat
      have hd : a.2 - (d : ℤ) = b.2 := by dsimp [d]; omega
      have hgoal : (b.1, a.2 - (d : ℤ)) = b := Prod.ext rfl hd
      rw [← hgoal]
      exact gridPath4_south b.1 a.2 d fun k hk ↦
        mem_gridRefineSquare_iff.mpr ⟨hb1, hb2, by omega, by omega⟩
  exact h1.trans h2

/-- Dyadic refinement preserves 4-adjacency of blocks: two 4-adjacent level-`M` cells have
4-adjacent level-`k` subcells. -/
private lemma gridRefineSquare_adj4_bridge {k M : ℕ} {p₁ p₂ : ℤ × ℤ}
    (hadj : gridAdj4 p₁ p₂) :
    ∃ a ∈ gridRefineSquare k M p₁, ∃ b ∈ gridRefineSquare k M p₂, gridAdj4 a b := by
  set L : ℤ := (2 : ℤ) ^ (k - M)
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with h | h
    · refine ⟨(p₁.1 * L, p₁.2 * L),
        mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        (p₁.1 * L - 1, p₁.2 * L),
        mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inl ⟨by simp, rfl⟩⟩
    · refine ⟨((p₁.1 + 1) * L - 1, p₁.2 * L), mem_gridRefineSquare_iff.mpr ⟨by nlinarith,
        by nlinarith, by nlinarith, by nlinarith⟩, ((p₁.1 + 1) * L, p₁.2 * L),
        mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inl ⟨by simp, rfl⟩⟩
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h
    · refine ⟨(p₁.1 * L, p₁.2 * L),
        mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        (p₁.1 * L, p₁.2 * L - 1),
        mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inr ⟨rfl, by simp⟩⟩
    · refine ⟨(p₁.1 * L, (p₁.2 + 1) * L - 1), mem_gridRefineSquare_iff.mpr ⟨by nlinarith,
        by nlinarith, by nlinarith, by nlinarith⟩, (p₁.1 * L, (p₁.2 + 1) * L),
        mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inr ⟨rfl, by simp⟩⟩

public lemma mem_gridRefineSet_iff {k M : ℕ} {s : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ gridRefineSet k M s ↔ dyadicParent^[k - M] q ∈ s := by
  simp only [gridRefineSet, Finset.mem_biUnion, mem_gridRefineSquare_iff_parent]
  exact ⟨fun ⟨p, hp, heq⟩ ↦ heq ▸ hp, fun h ↦ ⟨_, h, rfl⟩⟩

/-- Lifting a coarse 4-path outside `s` to a fine 4-path outside `gridRefineSet k M s`. -/
public lemma gridRefineSet_path4_lift {k M : ℕ} {s : Finset (ℤ × ℤ)}
    {p₁ p₂ : ℤ × ℤ} (hp₁ : p₁ ∉ s) (hpath : GridPath4 (fun a ↦ a ∉ s) p₁ p₂)
    {q₁ q₂ : ℤ × ℤ} (hq₁ : q₁ ∈ gridRefineSquare k M p₁)
    (hq₂ : q₂ ∈ gridRefineSquare k M p₂) :
    GridPath4 (fun x ↦ x ∉ gridRefineSet k M s) q₁ q₂ := by
  have lift_in : ∀ {p : ℤ × ℤ} {a b : ℤ × ℤ}, p ∉ s →
      a ∈ gridRefineSquare k M p → b ∈ gridRefineSquare k M p →
      GridPath4 (fun x ↦ x ∉ gridRefineSet k M s) a b := fun hp ha hb ↦
    gridPath4_mono (fun x hx hmem ↦ by
      have hpx : dyadicParent^[k - M] x = _ := mem_gridRefineSquare_iff_parent.mp hx
      have hxs : dyadicParent^[k - M] x ∈ s := mem_gridRefineSet_iff.mp hmem
      exact hp (hpx ▸ hxs)) (gridRefineSquare_path4 ha hb)
  induction hpath generalizing q₂ with
  | refl => exact lift_in hp₁ hq₁ hq₂
  | tail hprev hstep ih =>
    obtain ⟨a, ha, b, hb, hab⟩ := gridRefineSquare_adj4_bridge (k := k) (M := M) hstep.2.2
    have ha_ns : a ∉ gridRefineSet k M s := fun h ↦ by
      have hpa := mem_gridRefineSquare_iff_parent.mp ha
      exact hstep.1 (hpa ▸ mem_gridRefineSet_iff.mp h)
    have hb_ns : b ∉ gridRefineSet k M s := fun h ↦ by
      have hpb := mem_gridRefineSquare_iff_parent.mp hb
      exact hstep.2.1 (hpb ▸ mem_gridRefineSet_iff.mp h)
    exact ((ih ha).trans (gridPath4_step ha_ns hb_ns hab)).trans (lift_in hstep.2.1 hb hq₂)

/-- Dyadic refinement preserves box bounds and escape paths (hole-freeness). -/
public theorem gridRefineSet_escape {k M : ℕ} {s : Finset (ℤ × ℤ)} {R : ℤ}
    (hR : 0 ≤ R) (hsR : ∀ p ∈ s, max |p.1| |p.2| ≤ R)
    (hesc : ∀ p, p ∉ s →
      ∃ q, R + 3 ≤ max |q.1| |q.2| ∧ GridPath4 (fun a ↦ a ∉ s) p q) :
    let R' : ℤ := (R + 1) * (2 : ℤ) ^ (k - M) - 1
    0 ≤ R' ∧
    (∀ q ∈ gridRefineSet k M s, max |q.1| |q.2| ≤ R') ∧
    (∀ q, q ∉ gridRefineSet k M s →
      ∃ t, R' + 3 ≤ max |t.1| |t.2| ∧
        GridPath4 (fun x ↦ x ∉ gridRefineSet k M s) q t) := by
  set L : ℤ := (2 : ℤ) ^ (k - M)
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  set R' : ℤ := (R + 1) * L - 1
  refine ⟨by nlinarith, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨p, hps, hqp⟩
    rcases mem_gridRefineSquare_iff.mp hqp with ⟨h1, h2, h3, h4⟩
    have hpR := hsR p hps
    have hp1 : -R ≤ p.1 ∧ p.1 ≤ R := abs_le.mp (le_trans (le_max_left _ _) hpR)
    have hp2 : -R ≤ p.2 ∧ p.2 ≤ R := abs_le.mp (le_trans (le_max_right _ _) hpR)
    exact max_le (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
      (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  · intro q hq
    let p := dyadicParent^[k - M] q
    have hp_ns : p ∉ s := fun h ↦ hq (mem_gridRefineSet_iff.mpr h)
    have hqp : q ∈ gridRefineSquare k M p := mem_gridRefineSquare_iff_parent.mpr rfl
    obtain ⟨p', hp'3, hpath⟩ := hesc p hp_ns
    let t : ℤ × ℤ := (p'.1 * L, p'.2 * L)
    have htp' : t ∈ gridRefineSquare k M p' :=
      mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have ht3 : R' + 3 ≤ max |t.1| |t.2| := by
      have habs1 : |t.1| = |p'.1| * L := by
        dsimp [t]; rw [abs_mul, abs_of_pos (by omega : 0 < L)]
      have habs2 : |t.2| = |p'.2| * L := by
        dsimp [t]; rw [abs_mul, abs_of_pos (by omega : 0 < L)]
      rw [habs1, habs2]
      rcases le_max_iff.mp hp'3 with h | h
      · exact le_max_of_le_left (by nlinarith)
      · exact le_max_of_le_right (by nlinarith)
    exact ⟨t, ht3, gridRefineSet_path4_lift hp_ns hpath hqp htp'⟩

/-- Any hole-free obstacle `Ω` inside a finite domain `Q` satisfies `VReachBdry Ω (Q \ Ω)`. -/
public theorem vReachBdry_of_escape {Ω Q : Finset (ℤ × ℤ)} {R : ℤ}
    (hQ : ∀ p ∈ Q, max |p.1| |p.2| ≤ R)
    (hesc : ∀ p, p ∉ Ω →
      ∃ q, R + 1 ≤ max |q.1| |q.2| ∧ GridPath4 (fun a ↦ a ∉ Ω) p q) :
    VReachBdry Ω (Q \ Ω) := by
  intro p hp
  have hpΩ : p ∉ Ω := (Finset.mem_sdiff.mp hp).2
  obtain ⟨q, hqR, hpath⟩ := hesc p hpΩ
  have hq_not_V : q ∉ Q \ Ω := fun hqV ↦ by
    have := hQ q (Finset.mem_sdiff.mp hqV).1; omega
  obtain ⟨p', hp'V, q', hq'V, hq'Ω, hadj, hsub⟩ := gridPath4_first_exit hpath hp hq_not_V
  refine ⟨p', hp'V, gridPath4_mono (fun _ h ↦ h.2) hsub, q', ?_, hq'V⟩
  refine Finset.mem_filter.mpr ⟨?_, hq'Ω⟩
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with h | h
    · have : q' = (p'.1 - 1, p'.2) := Prod.ext (by omega) h2.symm
      rw [this]; simp [nbrs4_def]
    · have : q' = (p'.1 + 1, p'.2) := Prod.ext (by omega) h2.symm
      rw [this]; simp [nbrs4_def]
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h
    · have : q' = (p'.1, p'.2 - 1) := Prod.ext h1.symm (by omega)
      rw [this]; simp [nbrs4_def]
    · have : q' = (p'.1, p'.2 + 1) := Prod.ext h1.symm (by omega)
      rw [this]; simp [nbrs4_def]

/-- Any cell in `gridBox (R + 4)` that 4-connects in `ℤ² \ s` to some `t` with
`R + 3 ≤ max |t.1| |t.2|` belongs to `extComp4 s R`. -/
public lemma mem_extComp4_of_escape {s : Finset (ℤ × ℤ)} {R : ℤ} {p t : ℤ × ℤ}
    (hpbox : p ∈ gridBox (R + 4)) (hps : p ∉ s) (ht3 : R + 3 ≤ max |t.1| |t.2|)
    (hpath : GridPath4 (fun a ↦ a ∉ s) p t) : p ∈ extComp4 s R := by
  by_cases hp3 : R + 3 ≤ max |p.1| |p.2|
  · exact mem_extComp4_iff.mpr ⟨hpbox, hps, p, hpbox, hp3, .refl⟩
  · have hp2 : p ∈ gridBox (R + 2) := mem_gridBox_iff.mpr (by omega)
    have ht2 : t ∉ gridBox (R + 2) := fun h ↦ by have := mem_gridBox_iff.mp h; omega
    obtain ⟨p', hp'2, q', hq'2, hq's, hadj, hsub⟩ := gridPath4_first_exit hpath hp2 ht2
    have hp's : p' ∉ s := by
      rcases hsub.cases_tail with rfl | ⟨_, _, hstep⟩
      · exact hps
      · exact hstep.2.1.1
    have hq'3 : R + 3 ≤ max |q'.1| |q'.2| := by
      have : ¬ max |q'.1| |q'.2| ≤ R + 2 := fun h ↦ hq'2 (mem_gridBox_iff.mpr h)
      omega
    have hq'box : q' ∈ gridBox (R + 4) := by
      rcases max_abs_le_iff.mp (mem_gridBox_iff.mp hp'2) with ⟨hr1, hr2, hr3, hr4⟩
      refine mem_gridBox_iff.mpr (max_abs_le_iff.mpr ?_)
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with h | h <;>
          exact ⟨by omega, by omega, by omega, by omega⟩
      · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h <;>
          exact ⟨by omega, by omega, by omega, by omega⟩
    exact mem_extComp4_iff.mpr ⟨hpbox, hps, q', hq'box, hq'3,
      (gridPath4_mono (fun _ h ↦ h.1) hsub).tail ⟨hp's, hq's, hadj⟩⟩

/-- **Exactness of `fillHoles4` on a pairwise-open-disjoint dyadic family**: `fillHoles4` of
`gridRefine M S` is the exact refinement of a subcollection `S_fill ⊆ S_all`. -/
public theorem fillHoles4_gridRefine_eq {M : ℕ} {S_all S : Finset (ℕ × ℤ × ℤ)} {R : ℤ}
    (hlev : ∀ q ∈ S_all, q.1 ≤ M)
    (hdisj : ∀ q₁ ∈ S_all, ∀ q₂ ∈ S_all, q₁ ≠ q₂ →
      Disjoint (dyadicOpenSquare q₁.1 q₁.2) (dyadicOpenSquare q₂.1 q₂.2))
    (hsub : S ⊆ S_all) (hsR : ∀ p ∈ gridRefine M S, max |p.1| |p.2| ≤ R)
    (hcov : ∀ p ∈ fillHoles4 (gridRefine M S) R,
      ∃ q ∈ S_all, p ∈ gridRefineSquare M q.1 q.2) :
    ∃ S_fill : Finset (ℕ × ℤ × ℤ),
      S_fill ⊆ S_all ∧ S ⊆ S_fill ∧
      fillHoles4 (gridRefine M S) R = gridRefine M S_fill ∧
      ∀ q ∈ S_fill,
        (gridRefineSquare M q.1 q.2 ∩ fillHoles4 (gridRefine M S) R).Nonempty := by
  classical
  set s := gridRefine M S
  set S_fill := S_all.filter fun q ↦ (gridRefineSquare M q.1 q.2 ∩ fillHoles4 s R).Nonempty
  have hS_sub : S ⊆ S_fill := by
    intro q hq
    refine Finset.mem_filter.mpr ⟨hsub hq, ?_⟩
    let L : ℤ := (2 : ℤ) ^ (M - q.1)
    have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
    let p : ℤ × ℤ := (q.2.1 * L, q.2.2 * L)
    have hpq : p ∈ gridRefineSquare M q.1 q.2 :=
      mem_gridRefineSquare_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hps : p ∈ s := Finset.mem_biUnion.mpr ⟨q, hq, hpq⟩
    exact ⟨p, Finset.mem_inter.mpr ⟨hpq, subset_fillHoles4 hsR hps⟩⟩
  have heq : fillHoles4 s R = gridRefine M S_fill := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro p hp
      obtain ⟨q, hq_all, hpq⟩ := hcov p hp
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr
        ⟨hq_all, ⟨p, Finset.mem_inter.mpr ⟨hpq, hp⟩⟩⟩, hpq⟩
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨q, hq_fill, hpq⟩
      rcases Finset.mem_filter.mp hq_fill with ⟨hq_all, ⟨p₀, hp₀⟩⟩
      rcases Finset.mem_inter.mp hp₀ with ⟨hp₀q, hp₀_fill⟩
      by_cases hqS : q ∈ S
      · exact subset_fillHoles4 hsR (Finset.mem_biUnion.mpr ⟨q, hqS, hpq⟩)
      · have hq_disj_s : ∀ x ∈ gridRefineSquare M q.1 q.2, x ∉ s := by
          intro x hxq hxs
          rcases Finset.mem_biUnion.mp hxs with ⟨q', hq'S, hxq'⟩
          have hne : q ≠ q' := fun h ↦ hqS (h ▸ hq'S)
          have hc : dyadicCenter M x ∈ dyadicOpenSquare M x := dyadicCenter_mem_openSquare M x
          have hanc1 : dyadicParent^[M - q.1] x = q.2 := mem_gridRefineSquare_iff_parent.mp hxq
          have hanc2 : dyadicParent^[M - q'.1] x = q'.2 := mem_gridRefineSquare_iff_parent.mp hxq'
          have h1 : dyadicCenter M x ∈ dyadicOpenSquare q.1 q.2 := by
            have heq1 : q.1 + (M - q.1) = M := by have := hlev q hq_all; omega
            exact hanc1 ▸ dyadicOpenSquare_subset_anc q.1 (M - q.1) x (heq1.symm ▸ hc)
          have h2 : dyadicCenter M x ∈ dyadicOpenSquare q'.1 q'.2 := by
            have heq2 : q'.1 + (M - q'.1) = M := by have := hlev q' (hsub hq'S); omega
            exact hanc2 ▸ dyadicOpenSquare_subset_anc q'.1 (M - q'.1) x (heq2.symm ▸ hc)
          exact Set.disjoint_left.mp (hdisj q hq_all q' (hsub hq'S) hne) h1 h2
        by_contra hp_nf
        obtain ⟨t, ht3, hpt⟩ := fillHoles4_escape hp_nf
        have hpt_ns : GridPath4 (fun a ↦ a ∉ s) p t :=
          gridPath4_mono (fun a ha hmem ↦ ha (subset_fillHoles4 hsR hmem)) hpt
        have hp₀p : GridPath4 (fun a ↦ a ∉ s) p₀ p :=
          gridPath4_mono hq_disj_s (gridRefineSquare_path4 hp₀q hpq)
        have hp₀_ext : p₀ ∈ extComp4 s R :=
          mem_extComp4_of_escape (Finset.mem_sdiff.mp hp₀_fill).1 (hq_disj_s p₀ hp₀q) ht3
            (hp₀p.trans hpt_ns)
        exact (Finset.mem_sdiff.mp hp₀_fill).2 hp₀_ext
  exact ⟨S_fill, Finset.filter_subset _ _, hS_sub, heq,
    fun q hq ↦ (Finset.mem_filter.mp hq).2⟩

/-! ### Section 3: Touching-Component Decomposition and Component Hole-Freeness -/

/-- Two dyadic squares touch if their closed squares intersect. -/
@[expose] public def sqTouch (q₁ q₂ : ℕ × ℤ × ℤ) : Prop :=
  (dyadicSquare q₁.1 q₁.2 ∩ dyadicSquare q₂.1 q₂.2).Nonempty

public lemma sqTouch_def (q₁ q₂ : ℕ × ℤ × ℤ) :
    sqTouch q₁ q₂ = (dyadicSquare q₁.1 q₁.2 ∩ dyadicSquare q₂.1 q₂.2).Nonempty := rfl

public lemma sqTouch_symm {q₁ q₂ : ℕ × ℤ × ℤ} (h : sqTouch q₁ q₂) :
    sqTouch q₂ q₁ := by
  rwa [sqTouch, Set.inter_comm]

/-- Decomposition of any finite family `S` of dyadic squares into touching-connected components
whose closed unions are pairwise disjoint. -/
public theorem exists_touching_components (S : Finset (ℕ × ℤ × ℤ)) :
    ∃ (N : ℕ) (T : Fin N → Finset (ℕ × ℤ × ℤ)),
      (∀ j, (T j).Nonempty) ∧
      (∀ j, T j ⊆ S) ∧
      S = Finset.univ.biUnion T ∧
      (∀ j k, j ≠ k → ∀ q₁ ∈ T j, ∀ q₂ ∈ T k,
        Disjoint (dyadicSquare q₁.1 q₁.2) (dyadicSquare q₂.1 q₂.2)) ∧
      (∀ j, ∀ q₁ ∈ T j, ∀ q₂ ∈ T j,
        Relation.ReflTransGen (fun a b ↦ a ∈ T j ∧ b ∈ T j ∧ sqTouch a b) q₁ q₂) := by
  classical
  let rel : (ℕ × ℤ × ℤ) → (ℕ × ℤ × ℤ) → Prop :=
    Relation.ReflTransGen fun a b ↦ a ∈ S ∧ b ∈ S ∧ sqTouch a b
  have hrel_symm : ∀ a b, rel a b → rel b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, sqTouch_symm hstep.2.2⟩ ih
  let comp : (ℕ × ℤ × ℤ) → Finset (ℕ × ℤ × ℤ) :=
    fun a ↦ S.filter fun b ↦ rel a b
  have hcomp_eq : ∀ a b, rel a b → comp a = comp b := by
    intro a b hab
    ext c; simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hc, hac⟩ ↦ ⟨hc, (hrel_symm a b hab).trans hac⟩,
      fun ⟨hc, hbc⟩ ↦ ⟨hc, hab.trans hbc⟩⟩
  let Cs : Finset (Finset (ℕ × ℤ × ℤ)) := S.image comp
  let e : Fin Cs.card ≃ {c // c ∈ Cs} := Cs.equivFin.symm
  let T : Fin Cs.card → Finset (ℕ × ℤ × ℤ) := fun j ↦ (e j).1
  refine ⟨Cs.card, T, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases Finset.mem_image.mp (e j).2 with ⟨a, haS, haeq⟩
    refine ⟨a, ?_⟩
    dsimp [T]; rw [← haeq]; exact Finset.mem_filter.mpr ⟨haS, .refl⟩
  · intro j
    rcases Finset.mem_image.mp (e j).2 with ⟨a, _, haeq⟩
    dsimp [T]; rw [← haeq]; exact Finset.filter_subset _ S
  · ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hqS
      have hmem : comp q ∈ Cs := Finset.mem_image.mpr ⟨q, hqS, rfl⟩
      refine ⟨e.symm ⟨comp q, hmem⟩, ?_⟩
      change q ∈ (e (e.symm ⟨comp q, hmem⟩)).1
      rw [Equiv.apply_symm_apply]
      exact Finset.mem_filter.mpr ⟨hqS, .refl⟩
    · rintro ⟨j, hqj⟩
      rcases Finset.mem_image.mp (e j).2 with ⟨a, _, haeq⟩
      have hq' : q ∈ comp a := by dsimp [T] at hqj; rwa [← haeq] at hqj
      exact Finset.filter_subset _ S hq'
  · intro j k hjk q₁ hq₁ q₂ hq₂
    rcases Finset.mem_image.mp (e j).2 with ⟨a₁, _, ha₁⟩
    rcases Finset.mem_image.mp (e k).2 with ⟨a₂, _, ha₂⟩
    have hq₁' : q₁ ∈ comp a₁ := by dsimp [T] at hq₁; rwa [← ha₁] at hq₁
    have hq₂' : q₂ ∈ comp a₂ := by dsimp [T] at hq₂; rwa [← ha₂] at hq₂
    have h1 := Finset.mem_filter.mp hq₁'
    have h2 := Finset.mem_filter.mp hq₂'
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have htouch : sqTouch q₁ q₂ := Set.nonempty_iff_ne_empty.mpr hne
    have hrel12 : rel a₁ a₂ :=
      (h1.2.trans (Relation.ReflTransGen.single ⟨h1.1, h2.1, htouch⟩)).trans
        (hrel_symm _ _ h2.2)
    have heqT : T j = T k := by dsimp [T]; rw [← ha₁, ← ha₂, hcomp_eq a₁ a₂ hrel12]
    exact hjk (e.injective (Subtype.ext heqT))
  · intro j q₁ hq₁ q₂ hq₂
    rcases Finset.mem_image.mp (e j).2 with ⟨a, _, ha⟩
    have hq₁' : q₁ ∈ comp a := by dsimp [T] at hq₁; rwa [← ha] at hq₁
    have hq₂' : q₂ ∈ comp a := by dsimp [T] at hq₂; rwa [← ha] at hq₂
    have h1 := Finset.mem_filter.mp hq₁'
    have h2 := Finset.mem_filter.mp hq₂'
    have hrel : rel q₁ q₂ := (hrel_symm _ _ h1.2).trans h2.2
    have hlift : ∀ x y, rel a x → rel x y →
        Relation.ReflTransGen (fun u v ↦ u ∈ T j ∧ v ∈ T j ∧ sqTouch u v) x y := by
      intro x y hax hxy
      induction hxy with
      | refl => exact .refl
      | tail hprev hstep ih =>
        rename_i u v
        have hau : rel a u := hax.trans hprev
        have hav : rel a v := hau.trans (Relation.ReflTransGen.single hstep)
        have huT : u ∈ T j := by
          change u ∈ (e j).1; rw [← ha]; exact Finset.mem_filter.mpr ⟨hstep.1, hau⟩
        have hvT : v ∈ T j := by
          change v ∈ (e j).1; rw [← ha]; exact Finset.mem_filter.mpr ⟨hstep.2.1, hav⟩
        exact ih.tail ⟨huT, hvT, hstep.2.2⟩
    exact hlift q₁ q₂ h1.2 hrel

/-- Two 4-adjacent level-`M` cells have touching closed squares. -/
public lemma dyadicSquare_inter_nonempty_of_gridAdj4 (M : ℕ) {p q : ℤ × ℤ}
    (hadj : gridAdj4 p q) : (dyadicSquare M p ∩ dyadicSquare M q).Nonempty := by
  set d := dyadicSide M
  have hd : 0 < d := dyadicSide_pos M
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with h | h
    · have hq : q = (p.1 - 1, p.2) := Prod.ext (by omega) h2.symm
      rw [hq]
      refine ⟨⟨(p.1 : ℝ) * d, (p.2 : ℝ) * d⟩,
        ⟨le_rfl, by nlinarith, le_rfl, by nlinarith⟩,
        ⟨by push_cast; nlinarith, by push_cast; nlinarith, le_rfl, by nlinarith⟩⟩
    · have hq : q = (p.1 + 1, p.2) := Prod.ext (by omega) h2.symm
      rw [hq]
      refine ⟨⟨((p.1 : ℝ) + 1) * d, (p.2 : ℝ) * d⟩,
        ⟨by nlinarith, le_rfl, le_rfl, by nlinarith⟩,
        ⟨by push_cast; nlinarith, by push_cast; nlinarith, le_rfl, by nlinarith⟩⟩
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with h | h
    · have hq : q = (p.1, p.2 - 1) := Prod.ext h1.symm (by omega)
      rw [hq]
      refine ⟨⟨(p.1 : ℝ) * d, (p.2 : ℝ) * d⟩,
        ⟨le_rfl, by nlinarith, le_rfl, by nlinarith⟩,
        ⟨le_rfl, by nlinarith, by push_cast; nlinarith, by push_cast; nlinarith⟩⟩
    · have hq : q = (p.1, p.2 + 1) := Prod.ext h1.symm (by omega)
      rw [hq]
      refine ⟨⟨(p.1 : ℝ) * d, ((p.2 : ℝ) + 1) * d⟩,
        ⟨le_rfl, by nlinarith, by nlinarith, le_rfl⟩,
        ⟨le_rfl, by nlinarith, by push_cast; nlinarith, by push_cast; nlinarith⟩⟩

/-- **Hole-freeness of each touching-component**: if `S` is hole-free at level `M` and `T ⊆ S` is
a touching-isolated subcollection (disjoint from `S \ T`), then `gridRefine M T` is also
hole-free at level `M`. -/
public theorem touching_component_escape {M : ℕ} {S T : Finset (ℕ × ℤ × ℤ)} {R : ℤ}
    (hlev : ∀ q ∈ S, q.1 ≤ M) (hTS : T ⊆ S)
    (hdisj : ∀ q₁ ∈ T, ∀ q₂ ∈ S \ T,
      Disjoint (dyadicSquare q₁.1 q₁.2) (dyadicSquare q₂.1 q₂.2))
    (hsR : ∀ p ∈ gridRefine M S, max |p.1| |p.2| ≤ R)
    (hesc : ∀ p, p ∉ gridRefine M S →
      ∃ q, R + 3 ≤ max |q.1| |q.2| ∧ GridPath4 (fun a ↦ a ∉ gridRefine M S) p q)
    {p : ℤ × ℤ} (hp : p ∉ gridRefine M T) :
    ∃ q, R + 3 ≤ max |q.1| |q.2| ∧ GridPath4 (fun a ↦ a ∉ gridRefine M T) p q := by
  have hsub : gridRefine M T ⊆ gridRefine M S :=
    Finset.biUnion_subset_biUnion_of_subset_left _ hTS
  by_cases hpS : p ∉ gridRefine M S
  · obtain ⟨q, hq3, hpath⟩ := hesc p hpS
    exact ⟨q, hq3, gridPath4_mono (fun a ha hm ↦ ha (hsub hm)) hpath⟩
  · push Not at hpS
    have hnot_T_of_Sdiff : ∀ x, x ∈ gridRefine M (S \ T) → x ∉ gridRefine M T := by
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨q₂, hq₂, hxq₂⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨q₁, hq₁, hxq₁⟩
      have hc : dyadicCenter M x ∈ dyadicSquare M x := dyadicCenter_mem_square M x
      have h1 : dyadicCenter M x ∈ dyadicSquare q₁.1 q₁.2 := by
        rw [← biUnion_gridRefineSquare_eq (hlev q₁ (hTS hq₁))]
        exact Set.mem_biUnion hxq₁ hc
      have h2 : dyadicCenter M x ∈ dyadicSquare q₂.1 q₂.2 := by
        rw [← biUnion_gridRefineSquare_eq (hlev q₂ (Finset.mem_sdiff.mp hq₂).1)]
        exact Set.mem_biUnion hxq₂ hc
      exact Set.disjoint_left.mp (hdisj q₁ hq₁ q₂ hq₂) h1 h2
    have hS_eq : gridRefine M S = gridRefine M T ∪ gridRefine M (S \ T) := by
      ext x; simp only [gridRefine_def, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro ⟨q, hqS, hxq⟩
        by_cases hqT : q ∈ T
        · exact Or.inl ⟨q, hqT, hxq⟩
        · exact Or.inr ⟨q, ⟨hqS, hqT⟩, hxq⟩
      · rintro (⟨q, hqT, hxq⟩ | ⟨q, ⟨hqS, _⟩, hxq⟩)
        · exact ⟨q, hTS hqT, hxq⟩
        · exact ⟨q, hqS, hxq⟩
    have hp_diff : p ∈ gridRefine M (S \ T) := by
      rcases Finset.mem_union.mp (hS_eq ▸ hpS) with h | h
      · exact False.elim (hp h)
      · exact h
    have hpR : max |p.1| |p.2| ≤ R := hsR p hpS
    let n : ℕ := (R + 1 - p.1).toNat
    have hn : p.1 + (n : ℤ) = R + 1 := by
      have : p.1 ≤ R := (abs_le.mp (le_trans (le_max_left _ _) hpR)).2
      dsimp [n]; omega
    have htriv : GridPath4 (fun _ ↦ True) p (p.1 + n, p.2) :=
      gridPath4_east p.1 p.2 n (fun _ _ ↦ trivial)
    have hend_not : (p.1 + (n : ℤ), p.2) ∉ gridRefine M (S \ T) := fun hm ↦ by
      have h1 : (p.1 + (n : ℤ), p.2) ∈ gridRefine M S := by
        rw [hS_eq]; exact Finset.mem_union_right _ hm
      have h2 := (abs_le.mp (le_trans (le_max_left _ _) (hsR _ h1))).2
      omega
    obtain ⟨p', hp'V, q', hq'V, _, hadj, hsub_path⟩ :=
      gridPath4_first_exit htriv hp_diff hend_not
    have hq'_not_T : q' ∉ gridRefine M T := by
      intro hq'T
      rcases Finset.mem_biUnion.mp hp'V with ⟨q₂, hq₂, hp'q₂⟩
      rcases Finset.mem_biUnion.mp hq'T with ⟨q₁, hq₁, hq'q₁⟩
      obtain ⟨z, hzp', hzq'⟩ := dyadicSquare_inter_nonempty_of_gridAdj4 M hadj
      have h1 : z ∈ dyadicSquare q₁.1 q₁.2 := by
        rw [← biUnion_gridRefineSquare_eq (hlev q₁ (hTS hq₁))]
        exact Set.mem_biUnion hq'q₁ hzq'
      have h2 : z ∈ dyadicSquare q₂.1 q₂.2 := by
        rw [← biUnion_gridRefineSquare_eq (hlev q₂ (Finset.mem_sdiff.mp hq₂).1)]
        exact Set.mem_biUnion hp'q₂ hzp'
      exact Set.disjoint_left.mp (hdisj q₁ hq₁ q₂ hq₂) h1 h2
    have hq'_not_S : q' ∉ gridRefine M S := by
      rw [hS_eq, Finset.mem_union]; push Not; exact ⟨hq'_not_T, hq'V⟩
    obtain ⟨t, ht3, ht_path⟩ := hesc q' hq'_not_S
    have h1 : GridPath4 (fun a ↦ a ∉ gridRefine M T) p p' :=
      gridPath4_mono (fun a ha ↦ hnot_T_of_Sdiff a ha.2) hsub_path
    have h2 : GridPath4 (fun a ↦ a ∉ gridRefine M T) p' q' :=
      gridPath4_step (hnot_T_of_Sdiff p' hp'V) hq'_not_T hadj
    have h3 : GridPath4 (fun a ↦ a ∉ gridRefine M T) q' t :=
      gridPath4_mono (fun a ha hm ↦ ha (hsub hm)) ht_path
    exact ⟨t, ht3, (h1.trans h2).trans h3⟩

end Complex

