/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval

/-!
# Dyadic Whitney Decomposition of the Unit Disk

This module constructs a dyadic Whitney decomposition of the open unit disk `ball (0 : ℂ) 1`
together with its `m`-fold dyadic refinements:

* Dyadic grid primitives: `dyadicSide`, `dyadicSquare`, `dyadicOpenSquare`, `dyadicCenter`,
  `dyadicDilateQuarter`, and `dyadicParent`.
* The maximal Whitney family `IsWhitneyMax` on `ball (0 : ℂ) 1` and its `m`-fold dyadic
  refinements `IsWhitneySub m`, satisfying the boundary-distance comparability
  `7 * 2^m * s(q) ≤ 1 - ‖z‖ ≤ 17 * 2^m * s(q)`, level-ratio bound `|n₁ - n₂| ≤ 1` for
  touching squares, separation `(1 / 2) * max s₁ s₂ ≤ ‖z₁ - z₂‖` for disjoint squares,
  finiteness on every compact subdisk `closedBall (0 : ℂ) r` (`r < 1`), and bounded local
  overlap (`≤ 75`) for `1/4`-dilates.
-/

noncomputable section

open Complex Metric Set

namespace Complex

/-- Side length `2⁻ⁿ` of a level-`n` dyadic square. -/
@[expose] public def dyadicSide (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

/-- Closed level-`n` dyadic square indexed by `p : ℤ × ℤ`. -/
@[expose] public def dyadicSquare (n : ℕ) (p : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (p.1 : ℝ) * dyadicSide n ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * dyadicSide n ∧
    (p.2 : ℝ) * dyadicSide n ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * dyadicSide n}

/-- Open level-`n` dyadic square indexed by `p : ℤ × ℤ`. -/
@[expose] public def dyadicOpenSquare (n : ℕ) (p : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (p.1 : ℝ) * dyadicSide n < z.re ∧ z.re < ((p.1 : ℝ) + 1) * dyadicSide n ∧
    (p.2 : ℝ) * dyadicSide n < z.im ∧ z.im < ((p.2 : ℝ) + 1) * dyadicSide n}

/-- Center of a level-`n` dyadic square. -/
@[expose] public def dyadicCenter (n : ℕ) (p : ℤ × ℤ) : ℂ :=
  ⟨((p.1 : ℝ) + 1 / 2) * dyadicSide n, ((p.2 : ℝ) + 1 / 2) * dyadicSide n⟩

public lemma dyadicSide_def (n : ℕ) : dyadicSide n = (2 : ℝ)⁻¹ ^ n := rfl

public lemma dyadicSquare_def (n : ℕ) (p : ℤ × ℤ) :
    dyadicSquare n p =
      {z : ℂ | (p.1 : ℝ) * dyadicSide n ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * dyadicSide n ∧
        (p.2 : ℝ) * dyadicSide n ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * dyadicSide n} := rfl

private lemma dyadicCenter_def (n : ℕ) (p : ℤ × ℤ) :
    dyadicCenter n p =
      ⟨((p.1 : ℝ) + 1 / 2) * dyadicSide n, ((p.2 : ℝ) + 1 / 2) * dyadicSide n⟩ := rfl

public lemma wCenter_def (n : ℕ) (p : ℤ × ℤ) :
    dyadicCenter n p =
      ⟨((p.1 : ℝ) + 1 / 2) * dyadicSide n, ((p.2 : ℝ) + 1 / 2) * dyadicSide n⟩ := rfl

@[simp] public lemma dyadicSide_zero : dyadicSide 0 = 1 := by simp [dyadicSide]

/-- Open `1/4`-dilate of a level-`n` dyadic square. -/
@[expose] public def dyadicDilateQuarter (n : ℕ) (p : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | ((p.1 : ℝ) - 1 / 4) * dyadicSide n < z.re ∧
    z.re < ((p.1 : ℝ) + 5 / 4) * dyadicSide n ∧
    ((p.2 : ℝ) - 1 / 4) * dyadicSide n < z.im ∧
    z.im < ((p.2 : ℝ) + 5 / 4) * dyadicSide n}

/-- Dyadic parent index via floor division by `2`. -/
@[expose] public def dyadicParent (p : ℤ × ℤ) : ℤ × ℤ := (p.1 / 2, p.2 / 2)

/-- Admissible Whitney condition: level `n ≥ 4` and distance `≥ 7 * 2⁻ⁿ` to `∂𝔻`. -/
@[expose] public def IsWhitneyOk (n : ℕ) (p : ℤ × ℤ) : Prop :=
  4 ≤ n ∧ ∀ z ∈ dyadicSquare n p, 7 * dyadicSide n ≤ 1 - ‖z‖

/-- Maximal Whitney square in `ball (0 : ℂ) 1`. -/
@[expose] public def IsWhitneyMax (n : ℕ) (p : ℤ × ℤ) : Prop :=
  IsWhitneyOk n p ∧ (n = 4 ∨ ¬ IsWhitneyOk (n - 1) (dyadicParent p))

/-- `m`-fold dyadic refinement of the maximal Whitney grid. -/
@[expose] public def IsWhitneySub (m n : ℕ) (p : ℤ × ℤ) : Prop :=
  m ≤ n ∧ IsWhitneyMax (n - m) (dyadicParent^[m] p)

public lemma dyadicSide_pos (n : ℕ) : 0 < dyadicSide n := by
  unfold dyadicSide; positivity

public lemma dyadicSide_succ (n : ℕ) : dyadicSide (n + 1) = dyadicSide n / 2 := by
  unfold dyadicSide; rw [pow_succ]; ring

public lemma dyadicSide_eq_pow_mul {m n : ℕ} (h : m ≤ n) :
    dyadicSide m = (2 : ℝ) ^ (n - m) * dyadicSide n := by
  unfold dyadicSide
  have h1 : (2 : ℝ) ^ (n - m) * (2 : ℝ)⁻¹ ^ (n - m) = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : (n - m) + m = n := by omega
  calc (2 : ℝ)⁻¹ ^ m = 1 * (2 : ℝ)⁻¹ ^ m := (one_mul _).symm
    _ = ((2 : ℝ) ^ (n - m) * (2 : ℝ)⁻¹ ^ (n - m)) * (2 : ℝ)⁻¹ ^ m := by rw [h1]
    _ = (2 : ℝ) ^ (n - m) * ((2 : ℝ)⁻¹ ^ (n - m) * (2 : ℝ)⁻¹ ^ m) := by ring
    _ = (2 : ℝ) ^ (n - m) * (2 : ℝ)⁻¹ ^ n := by rw [← pow_add, h2]

public lemma dyadicSide_anti {m n : ℕ} (h : m ≤ n) : dyadicSide n ≤ dyadicSide m := by
  rw [dyadicSide_eq_pow_mul h]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - m) := one_le_pow₀ (by norm_num)
  nlinarith [dyadicSide_pos n]

public lemma dyadicCenter_mem_openSquare (n : ℕ) (p : ℤ × ℤ) :
    dyadicCenter n p ∈ dyadicOpenSquare n p := by
  have hs := dyadicSide_pos n
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [dyadicCenter] <;> nlinarith

public lemma dyadicOpenSquare_subset_square (n : ℕ) (p : ℤ × ℤ) :
    dyadicOpenSquare n p ⊆ dyadicSquare n p := fun _ h ↦
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

public lemma dyadicCenter_mem_square (n : ℕ) (p : ℤ × ℤ) :
    dyadicCenter n p ∈ dyadicSquare n p :=
  dyadicOpenSquare_subset_square n p (dyadicCenter_mem_openSquare n p)

public lemma dyadicSquare_subset_dilateQuarter (n : ℕ) (p : ℤ × ℤ) :
    dyadicSquare n p ⊆ dyadicDilateQuarter n p := by
  intro z ⟨h1, h2, h3, h4⟩
  have hs := dyadicSide_pos n
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

public lemma isClosed_dyadicSquare (n : ℕ) (p : ℤ × ℤ) : IsClosed (dyadicSquare n p) := by
  have heq : dyadicSquare n p =
      ({z : ℂ | (p.1 : ℝ) * dyadicSide n ≤ z.re} ∩
        {z : ℂ | z.re ≤ ((p.1 : ℝ) + 1) * dyadicSide n}) ∩
      ({z : ℂ | (p.2 : ℝ) * dyadicSide n ≤ z.im} ∩
        {z : ℂ | z.im ≤ ((p.2 : ℝ) + 1) * dyadicSide n}) := by
    ext z; simp [dyadicSquare, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le Complex.continuous_re continuous_const)).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le Complex.continuous_im continuous_const))

public lemma isOpen_dyadicOpenSquare (n : ℕ) (p : ℤ × ℤ) : IsOpen (dyadicOpenSquare n p) := by
  have heq : dyadicOpenSquare n p =
      ({z : ℂ | (p.1 : ℝ) * dyadicSide n < z.re} ∩
        {z : ℂ | z.re < ((p.1 : ℝ) + 1) * dyadicSide n}) ∩
      ({z : ℂ | (p.2 : ℝ) * dyadicSide n < z.im} ∩
        {z : ℂ | z.im < ((p.2 : ℝ) + 1) * dyadicSide n}) := by
    ext z; simp [dyadicOpenSquare, and_assoc]
  rw [heq]
  exact ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const))

public lemma isOpen_dyadicDilateQuarter (n : ℕ) (p : ℤ × ℤ) :
    IsOpen (dyadicDilateQuarter n p) := by
  have heq : dyadicDilateQuarter n p =
      ({z : ℂ | ((p.1 : ℝ) - 1 / 4) * dyadicSide n < z.re} ∩
        {z : ℂ | z.re < ((p.1 : ℝ) + 5 / 4) * dyadicSide n}) ∩
      ({z : ℂ | ((p.2 : ℝ) - 1 / 4) * dyadicSide n < z.im} ∩
        {z : ℂ | z.im < ((p.2 : ℝ) + 5 / 4) * dyadicSide n}) := by
    ext z; simp [dyadicDilateQuarter, and_assoc]
  rw [heq]
  exact ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const))

public lemma dist_le_of_mem_dyadicSquare {n : ℕ} {p : ℤ × ℤ} {z w : ℂ}
    (hz : z ∈ dyadicSquare n p) (hw : w ∈ dyadicSquare n p) :
    ‖z - w‖ ≤ (3 / 2 : ℝ) * dyadicSide n := by
  rcases hz with ⟨hz1, hz2, hz3, hz4⟩
  rcases hw with ⟨hw1, hw2, hw3, hw4⟩
  have hs := dyadicSide_pos n
  have hre : |z.re - w.re| ≤ dyadicSide n :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have him : |z.im - w.im| ≤ dyadicSide n :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hsq : ‖z - w‖ ^ 2 ≤ ((3 / 2 : ℝ) * dyadicSide n) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    have h1 : (z.re - w.re) ^ 2 ≤ dyadicSide n ^ 2 :=
      sq_le_sq.mpr (hre.trans_eq (abs_of_pos hs).symm)
    have h2 : (z.im - w.im) ^ 2 ≤ dyadicSide n ^ 2 :=
      sq_le_sq.mpr (him.trans_eq (abs_of_pos hs).symm)
    nlinarith
  nlinarith [norm_nonneg (z - w)]

public lemma dist_center_le_of_mem_dyadicSquare {n : ℕ} {p : ℤ × ℤ} {z : ℂ}
    (hz : z ∈ dyadicSquare n p) : ‖z - dyadicCenter n p‖ ≤ dyadicSide n := by
  rcases hz with ⟨hz1, hz2, hz3, hz4⟩
  have hs := dyadicSide_pos n
  have hre : |z.re - (dyadicCenter n p).re| ≤ dyadicSide n / 2 := by
    dsimp [dyadicCenter]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have him : |z.im - (dyadicCenter n p).im| ≤ dyadicSide n / 2 := by
    dsimp [dyadicCenter]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hsq : ‖z - dyadicCenter n p‖ ^ 2 ≤ dyadicSide n ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    have h1 : (z.re - (dyadicCenter n p).re) ^ 2 ≤ (dyadicSide n / 2) ^ 2 :=
      sq_le_sq.mpr (hre.trans_eq (abs_of_pos (by linarith)).symm)
    have h2 : (z.im - (dyadicCenter n p).im) ^ 2 ≤ (dyadicSide n / 2) ^ 2 :=
      sq_le_sq.mpr (him.trans_eq (abs_of_pos (by linarith)).symm)
    nlinarith
  nlinarith [norm_nonneg (z - dyadicCenter n p)]

public lemma dyadicSquare_subset_parent (n : ℕ) (p : ℤ × ℤ) :
    dyadicSquare (n + 1) p ⊆ dyadicSquare n (dyadicParent p) := by
  intro z ⟨hz1, hz2, hz3, hz4⟩
  have hs := dyadicSide_pos n
  rw [dyadicSide_succ] at hz1 hz2 hz3 hz4
  have h1r : (2 : ℝ) * (p.1 / 2 : ℤ) ≤ p.1 := by exact_mod_cast (by omega : 2 * (p.1 / 2) ≤ p.1)
  have h2r : (p.1 : ℝ) + 1 ≤ 2 * ((p.1 / 2 : ℤ) + 1) := by
    exact_mod_cast (by omega : p.1 + 1 ≤ 2 * (p.1 / 2 + 1))
  have h3r : (2 : ℝ) * (p.2 / 2 : ℤ) ≤ p.2 := by exact_mod_cast (by omega : 2 * (p.2 / 2) ≤ p.2)
  have h4r : (p.2 : ℝ) + 1 ≤ 2 * ((p.2 / 2 : ℤ) + 1) := by
    exact_mod_cast (by omega : p.2 + 1 ≤ 2 * (p.2 / 2 + 1))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [dyadicParent] <;> nlinarith

public lemma dyadicSquare_subset_anc (n d : ℕ) (p : ℤ × ℤ) :
    dyadicSquare (n + d) p ⊆ dyadicSquare n (dyadicParent^[d] p) := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, show n + (d + 1) = (n + d) + 1 by omega]
    exact (dyadicSquare_subset_parent (n + d) p).trans (ih (dyadicParent p))

public lemma dyadicOpenSquare_subset_anc (n d : ℕ) (p : ℤ × ℤ) :
    dyadicOpenSquare (n + d) p ⊆ dyadicOpenSquare n (dyadicParent^[d] p) := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, show n + (d + 1) = (n + d) + 1 by omega]
    intro z ⟨hz1, hz2, hz3, hz4⟩
    apply ih (dyadicParent p)
    have hs := dyadicSide_pos (n + d)
    rw [dyadicSide_succ] at hz1 hz2 hz3 hz4
    have h1r : (2 : ℝ) * (p.1 / 2 : ℤ) ≤ p.1 := by exact_mod_cast (by omega : 2 * (p.1 / 2) ≤ p.1)
    have h2r : (p.1 : ℝ) + 1 ≤ 2 * ((p.1 / 2 : ℤ) + 1) := by
      exact_mod_cast (by omega : p.1 + 1 ≤ 2 * (p.1 / 2 + 1))
    have h3r : (2 : ℝ) * (p.2 / 2 : ℤ) ≤ p.2 := by exact_mod_cast (by omega : 2 * (p.2 / 2) ≤ p.2)
    have h4r : (p.2 : ℝ) + 1 ≤ 2 * ((p.2 / 2 : ℤ) + 1) := by
      exact_mod_cast (by omega : p.2 + 1 ≤ 2 * (p.2 / 2 + 1))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [dyadicParent] <;> nlinarith

public lemma exists_dyadicChild_mem {n : ℕ} {p : ℤ × ℤ} {z : ℂ} (hz : z ∈ dyadicSquare n p) :
    ∃ q : ℤ × ℤ, dyadicParent q = p ∧ z ∈ dyadicSquare (n + 1) q := by
  rcases hz with ⟨hz1, hz2, hz3, hz4⟩
  have hs := dyadicSide_pos n
  let a : ℤ := if z.re ≤ ((p.1 : ℝ) + 1 / 2) * dyadicSide n then 0 else 1
  let b : ℤ := if z.im ≤ ((p.2 : ℝ) + 1 / 2) * dyadicSide n then 0 else 1
  refine ⟨(2 * p.1 + a, 2 * p.2 + b), ?_, ?_⟩
  · have ha : (2 * p.1 + a) / 2 = p.1 := by dsimp [a]; split_ifs <;> omega
    have hb : (2 * p.2 + b) / 2 = p.2 := by dsimp [b]; split_ifs <;> omega
    exact Prod.ext ha hb
  · rw [dyadicSquare, dyadicSide_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [a]; split_ifs with h <;> push_cast <;> nlinarith
    · dsimp [a]; split_ifs with h <;> push_cast <;> nlinarith
    · dsimp [b]; split_ifs with h <;> push_cast <;> nlinarith
    · dsimp [b]; split_ifs with h <;> push_cast <;> nlinarith

public lemma exists_dyadicDesc_mem {n : ℕ} (d : ℕ) {p : ℤ × ℤ} {z : ℂ}
    (hz : z ∈ dyadicSquare n p) :
    ∃ q : ℤ × ℤ, dyadicParent^[d] q = p ∧ z ∈ dyadicSquare (n + d) q := by
  induction d with
  | zero => exact ⟨p, rfl, hz⟩
  | succ d ih =>
    obtain ⟨q₁, hq₁, hz₁⟩ := ih
    obtain ⟨q₂, hq₂, hz₂⟩ := exists_dyadicChild_mem hz₁
    refine ⟨q₂, ?_, by rwa [show n + (d + 1) = (n + d) + 1 by omega]⟩
    rw [Function.iterate_succ_apply, hq₂, hq₁]

public lemma dyadicParent_iter_eq_iff (d : ℕ) (q p : ℤ × ℤ) :
    dyadicParent^[d] q = p ↔
      p.1 * (2 : ℤ) ^ d ≤ q.1 ∧ q.1 < (p.1 + 1) * (2 : ℤ) ^ d ∧
      p.2 * (2 : ℤ) ^ d ≤ q.2 ∧ q.2 < (p.2 + 1) * (2 : ℤ) ^ d := by
  induction d generalizing q with
  | zero => simp [Prod.ext_iff]; omega
  | succ d ih =>
    rw [Function.iterate_succ_apply, ih (dyadicParent q), pow_succ]
    dsimp [dyadicParent]
    have hpow : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
    have hx1 : 2 * (q.1 / 2) ≤ q.1 := by omega
    have hx2 : q.1 ≤ 2 * (q.1 / 2) + 1 := by omega
    have hy1 : 2 * (q.2 / 2) ≤ q.2 := by omega
    have hy2 : q.2 ≤ 2 * (q.2 / 2) + 1 := by omega
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Exact half-open dyadic cell index of `z` at level `n`. -/
private def dyadicIdx (n : ℕ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re * (2 : ℝ) ^ n⌋, ⌊z.im * (2 : ℝ) ^ n⌋)

private lemma mem_dyadicSquare_dyadicIdx (n : ℕ) (z : ℂ) :
    z ∈ dyadicSquare n (dyadicIdx n z) := by
  have hmul : (2 : ℝ) ^ n * dyadicSide n = 1 := by
    unfold dyadicSide; rw [← mul_pow]; norm_num
  have hre_id : (z.re * (2 : ℝ) ^ n) * dyadicSide n = z.re := by rw [mul_assoc, hmul, mul_one]
  have him_id : (z.im * (2 : ℝ) ^ n) * dyadicSide n = z.im := by rw [mul_assoc, hmul, mul_one]
  have hs := dyadicSide_pos n
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [dyadicIdx] <;>
    nlinarith [Int.floor_le (z.re * (2 : ℝ) ^ n), Int.lt_floor_add_one (z.re * (2 : ℝ) ^ n),
      Int.floor_le (z.im * (2 : ℝ) ^ n), Int.lt_floor_add_one (z.im * (2 : ℝ) ^ n)]

public lemma exists_dyadicSquare_mem (n : ℕ) (z : ℂ) :
    ∃ p : ℤ × ℤ, z ∈ dyadicSquare n p :=
  ⟨dyadicIdx n z, mem_dyadicSquare_dyadicIdx n z⟩

public lemma disjoint_dyadicOpenSquare_of_ne {n : ℕ} {p₁ p₂ : ℤ × ℤ} (hne : p₁ ≠ p₂) :
    Disjoint (dyadicOpenSquare n p₁) (dyadicOpenSquare n p₂) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have hs := dyadicSide_pos n
  have hre : p₁.1 = p₂.1 := by
    have ha : (p₁.1 : ℝ) < (p₂.1 : ℝ) + 1 :=
      lt_of_mul_lt_mul_right (h1.1.trans h2.2.1) hs.le
    have hb : (p₂.1 : ℝ) < (p₁.1 : ℝ) + 1 :=
      lt_of_mul_lt_mul_right (h2.1.trans h1.2.1) hs.le
    have ha' : p₁.1 < p₂.1 + 1 := by exact_mod_cast ha
    have hb' : p₂.1 < p₁.1 + 1 := by exact_mod_cast hb
    omega
  have him : p₁.2 = p₂.2 := by
    have ha : (p₁.2 : ℝ) < (p₂.2 : ℝ) + 1 :=
      lt_of_mul_lt_mul_right (h1.2.2.1.trans h2.2.2.2) hs.le
    have hb : (p₂.2 : ℝ) < (p₁.2 : ℝ) + 1 :=
      lt_of_mul_lt_mul_right (h2.2.2.1.trans h1.2.2.2) hs.le
    have ha' : p₁.2 < p₂.2 + 1 := by exact_mod_cast ha
    have hb' : p₂.2 < p₁.2 + 1 := by exact_mod_cast hb
    omega
  exact hne (Prod.ext hre him)

public lemma isWhitneyOk_mono_child {n : ℕ} {p : ℤ × ℤ} (h : IsWhitneyOk n (dyadicParent p)) :
    IsWhitneyOk (n + 1) p := by
  have h4 : 4 ≤ n := h.1
  refine ⟨by omega, fun z hz ↦ ?_⟩
  have h1 := h.2 z (dyadicSquare_subset_parent n p hz)
  have h2 : dyadicSide (n + 1) ≤ dyadicSide n := dyadicSide_anti (Nat.le_succ n)
  linarith

public lemma isWhitneyOk_mono_desc {n d : ℕ} {p : ℤ × ℤ}
    (h : IsWhitneyOk n (dyadicParent^[d] p)) : IsWhitneyOk (n + d) p := by
  induction d generalizing p with
  | zero => simpa using h
  | succ d ih =>
    rw [Function.iterate_succ_apply] at h
    rw [show n + (d + 1) = (n + d) + 1 by omega]
    exact isWhitneyOk_mono_child (ih h)

public lemma isWhitneyMax_bounds {n : ℕ} {p : ℤ × ℤ} (h : IsWhitneyMax n p) {z : ℂ}
    (hz : z ∈ dyadicSquare n p) :
    7 * dyadicSide n ≤ 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ 17 * dyadicSide n := by
  refine ⟨h.1.2 z hz, ?_⟩
  by_cases hn4' : n = 4
  · subst hn4'
    have : dyadicSide 4 = 1 / 16 := by unfold dyadicSide; norm_num
    linarith [norm_nonneg z]
  · have hnot : ¬ IsWhitneyOk (n - 1) (dyadicParent p) := h.2.resolve_left hn4'
    have hn4 : 4 ≤ n := h.1.1
    have h4 : 4 ≤ n - 1 := by omega
    have hex : ∃ w ∈ dyadicSquare (n - 1) (dyadicParent p),
        1 - ‖w‖ < 7 * dyadicSide (n - 1) := by
      by_contra hall; push Not at hall
      exact hnot ⟨h4, hall⟩
    obtain ⟨w, hw, hwlt⟩ := hex
    have heq : (n - 1) + 1 = n := by omega
    have hzpar : z ∈ dyadicSquare (n - 1) (dyadicParent p) :=
      dyadicSquare_subset_parent (n - 1) p (heq.symm ▸ hz)
    have hzw : ‖z - w‖ ≤ (3 / 2 : ℝ) * dyadicSide (n - 1) :=
      dist_le_of_mem_dyadicSquare hzpar hw
    have hs_par : dyadicSide (n - 1) = 2 * dyadicSide n := by
      have hsucc : dyadicSide n = dyadicSide (n - 1) / 2 := by
        conv_lhs => rw [← heq]
        exact dyadicSide_succ (n - 1)
      linarith
    have hnorm : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by
      have := norm_sub_norm_le w z; rw [norm_sub_rev] at this; exact this
    linarith

public lemma isWhitneySub_bounds {m n : ℕ} {p : ℤ × ℤ} (h : IsWhitneySub m n p) {z : ℂ}
    (hz : z ∈ dyadicSquare n p) :
    7 * (2 : ℝ) ^ m * dyadicSide n ≤ 1 - ‖z‖ ∧
    1 - ‖z‖ ≤ 17 * (2 : ℝ) ^ m * dyadicSide n := by
  have hmn : m ≤ n := h.1
  have hzanc : z ∈ dyadicSquare (n - m) (dyadicParent^[m] p) := by
    have heq : (n - m) + m = n := by omega
    exact dyadicSquare_subset_anc (n - m) m p (heq.symm ▸ hz)
  have hb := isWhitneyMax_bounds h.2 hzanc
  have hside : dyadicSide (n - m) = (2 : ℝ) ^ m * dyadicSide n := by
    have := dyadicSide_eq_pow_mul (Nat.sub_le n m)
    rwa [Nat.sub_sub_self hmn] at this
  rw [hside] at hb
  constructor <;> linarith

public lemma isWhitneySub_subset_ball {m n : ℕ} {p : ℤ × ℤ} (h : IsWhitneySub m n p) :
    dyadicSquare n p ⊆ ball (0 : ℂ) 1 := by
  intro z hz
  rw [mem_ball_zero_iff]
  have h1 := (isWhitneySub_bounds h hz).1
  have hpos : 0 < 7 * (2 : ℝ) ^ m * dyadicSide n := by positivity [dyadicSide_pos n]
  linarith

public lemma isWhitneyMax_disjoint_open {n₁ n₂ : ℕ} {p₁ p₂ : ℤ × ℤ}
    (h₁ : IsWhitneyMax n₁ p₁) (h₂ : IsWhitneyMax n₂ p₂) (hne : (n₁, p₁) ≠ (n₂, p₂)) :
    Disjoint (dyadicOpenSquare n₁ p₁) (dyadicOpenSquare n₂ p₂) := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · rw [Set.disjoint_left]; intro z hz1 hz2
    set d := n₂ - n₁
    have hd : n₁ + d = n₂ := by omega
    have hz2' : z ∈ dyadicOpenSquare n₁ (dyadicParent^[d] p₂) :=
      dyadicOpenSquare_subset_anc n₁ d p₂ (hd.symm ▸ hz2)
    have hpeq : dyadicParent^[d] p₂ = p₁ := by
      by_contra hpne
      exact Set.disjoint_left.mp (disjoint_dyadicOpenSquare_of_ne hpne) hz2' hz1
    have hpar_ok : IsWhitneyOk (n₂ - 1) (dyadicParent p₂) := by
      have heq : n₁ + (d - 1) = n₂ - 1 := by omega
      have hiter : dyadicParent^[d - 1] (dyadicParent p₂) = p₁ := by
        rw [← Function.iterate_succ_apply, show (d - 1).succ = d by omega, hpeq]
      exact heq ▸ isWhitneyOk_mono_desc (n := n₁) (d := d - 1) (p := dyadicParent p₂)
        (hiter.symm ▸ h₁.1)
    rcases h₂.2 with hn₂ | hnot
    · have : 4 ≤ n₁ := h₁.1.1; omega
    · exact hnot hpar_ok
  · exact disjoint_dyadicOpenSquare_of_ne (fun hp ↦ hne (Prod.ext rfl hp))
  · exact (Set.disjoint_left.mpr fun z hz2 hz1 ↦ by
      set d := n₁ - n₂
      have hd : n₂ + d = n₁ := by omega
      have hz1' : z ∈ dyadicOpenSquare n₂ (dyadicParent^[d] p₁) :=
        dyadicOpenSquare_subset_anc n₂ d p₁ (hd.symm ▸ hz1)
      have hpeq : dyadicParent^[d] p₁ = p₂ := by
        by_contra hpne
        exact Set.disjoint_left.mp (disjoint_dyadicOpenSquare_of_ne hpne) hz1' hz2
      have hpar_ok : IsWhitneyOk (n₁ - 1) (dyadicParent p₁) := by
        have heq : n₂ + (d - 1) = n₁ - 1 := by omega
        have hiter : dyadicParent^[d - 1] (dyadicParent p₁) = p₂ := by
          rw [← Function.iterate_succ_apply, show (d - 1).succ = d by omega, hpeq]
        exact heq ▸ isWhitneyOk_mono_desc (n := n₂) (d := d - 1) (p := dyadicParent p₁)
          (hiter.symm ▸ h₂.1)
      rcases h₁.2 with hn₁ | hnot
      · have : 4 ≤ n₂ := h₂.1.1; omega
      · exact hnot hpar_ok).symm

public lemma isWhitneySub_disjoint_open {m n₁ n₂ : ℕ} {p₁ p₂ : ℤ × ℤ}
    (h₁ : IsWhitneySub m n₁ p₁) (h₂ : IsWhitneySub m n₂ p₂) (hne : (n₁, p₁) ≠ (n₂, p₂)) :
    Disjoint (dyadicOpenSquare n₁ p₁) (dyadicOpenSquare n₂ p₂) := by
  have hm1 : m ≤ n₁ := h₁.1
  have hm2 : m ≤ n₂ := h₂.1
  by_cases hanc : (n₁ - m, dyadicParent^[m] p₁) = (n₂ - m, dyadicParent^[m] p₂)
  · have hn : n₁ = n₂ := by
      have := congr_arg Prod.fst hanc; omega
    subst hn
    exact disjoint_dyadicOpenSquare_of_ne (fun hp ↦ hne (Prod.ext rfl hp))
  · have hdisj := isWhitneyMax_disjoint_open h₁.2 h₂.2 hanc
    have hsub1 : dyadicOpenSquare n₁ p₁ ⊆ dyadicOpenSquare (n₁ - m) (dyadicParent^[m] p₁) := by
      have heq : (n₁ - m) + m = n₁ := by omega
      intro z hz; exact dyadicOpenSquare_subset_anc (n₁ - m) m p₁ (heq.symm ▸ hz)
    have hsub2 : dyadicOpenSquare n₂ p₂ ⊆ dyadicOpenSquare (n₂ - m) (dyadicParent^[m] p₂) := by
      have heq : (n₂ - m) + m = n₂ := by omega
      intro z hz; exact dyadicOpenSquare_subset_anc (n₂ - m) m p₂ (heq.symm ▸ hz)
    exact hdisj.mono hsub1 hsub2

private lemma dyadicParent_dyadicIdx (n : ℕ) (z : ℂ) :
    dyadicParent (dyadicIdx (n + 1) z) = dyadicIdx n z := by
  have hfloor : ∀ x : ℝ, ⌊x * (2 : ℝ) ^ (n + 1)⌋ / 2 = ⌊x * (2 : ℝ) ^ n⌋ := by
    intro x
    have hpow : x * (2 : ℝ) ^ (n + 1) = 2 * (x * (2 : ℝ) ^ n) := by rw [pow_succ]; ring
    rw [hpow]
    set a := ⌊2 * (x * (2 : ℝ) ^ n)⌋
    set b := ⌊x * (2 : ℝ) ^ n⌋
    have ha1 : (a : ℝ) ≤ 2 * (x * (2 : ℝ) ^ n) := Int.floor_le _
    have ha2 : 2 * (x * (2 : ℝ) ^ n) < a + 1 := Int.lt_floor_add_one _
    have hb1 : (b : ℝ) ≤ x * (2 : ℝ) ^ n := Int.floor_le _
    have hb2 : x * (2 : ℝ) ^ n < b + 1 := Int.lt_floor_add_one _
    have hle1 : (2 * b : ℤ) < a + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * b < a + 1)
    have hle2 : a < (2 * b + 2 : ℤ) := by exact_mod_cast (by linarith : (a : ℝ) < 2 * b + 2)
    omega
  exact Prod.ext (hfloor z.re) (hfloor z.im)

public theorem exists_isWhitneyMax_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ n : ℕ, ∃ p : ℤ × ℤ, IsWhitneyMax n p ∧ z ∈ dyadicSquare n p := by
  classical
  have hz1 : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hz1 (by norm_num : (0 : ℝ) < 9))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hex : ∃ n : ℕ, IsWhitneyOk n (dyadicIdx n z) := by
    refine ⟨max 4 k, le_max_left _ _, fun w hw ↦ ?_⟩
    have hzw : ‖w - z‖ ≤ (3 / 2 : ℝ) * dyadicSide (max 4 k) :=
      dist_le_of_mem_dyadicSquare hw (mem_dyadicSquare_dyadicIdx _ z)
    have hside_le : dyadicSide (max 4 k) < (1 - ‖z‖) / 9 :=
      (dyadicSide_anti (le_max_right 4 k)).trans_lt hk
    have hnorm : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
    linarith
  let n₀ := Nat.find hex
  have hn₀ : IsWhitneyOk n₀ (dyadicIdx n₀ z) := Nat.find_spec hex
  refine ⟨n₀, dyadicIdx n₀ z, ⟨hn₀, ?_⟩, mem_dyadicSquare_dyadicIdx n₀ z⟩
  by_cases h4 : n₀ = 4
  · exact Or.inl h4
  · right
    have hn4 : 4 ≤ n₀ := hn₀.1
    have hpar : dyadicParent (dyadicIdx n₀ z) = dyadicIdx (n₀ - 1) z := by
      have heq : (n₀ - 1) + 1 = n₀ := by omega
      conv_lhs => rw [← heq]
      exact dyadicParent_dyadicIdx (n₀ - 1) z
    rw [hpar]
    exact Nat.find_min hex (by omega)

public theorem exists_isWhitneySub_mem (m : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ n : ℕ, ∃ p : ℤ × ℤ, IsWhitneySub m n p ∧ z ∈ dyadicSquare n p := by
  obtain ⟨n₀, p₀, hmax, hz₀⟩ := exists_isWhitneyMax_mem hz
  obtain ⟨p, hp, hzp⟩ := exists_dyadicDesc_mem m hz₀
  refine ⟨n₀ + m, p, ⟨by omega, ?_⟩, hzp⟩
  rwa [Nat.add_sub_cancel, hp]

/-- Level adjacency: touching `m`-refined Whitney squares differ in level by at most `1`. -/
public lemma isWhitneySub_adj_level {m n₁ n₂ : ℕ} {p₁ p₂ : ℤ × ℤ}
    (h₁ : IsWhitneySub m n₁ p₁) (h₂ : IsWhitneySub m n₂ p₂)
    (htouch : (dyadicSquare n₁ p₁ ∩ dyadicSquare n₂ p₂).Nonempty) :
    n₁ ≤ n₂ + 1 ∧ n₂ ≤ n₁ + 1 := by
  obtain ⟨z, hz1, hz2⟩ := htouch
  have hb1 := isWhitneySub_bounds h₁ hz1
  have hb2 := isWhitneySub_bounds h₂ hz2
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  constructor
  · by_contra hgt; push Not at hgt
    have hside := dyadicSide_eq_pow_mul (by omega : n₂ ≤ n₁)
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (n₁ - n₂) :=
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (n₁ - n₂) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : 4 * dyadicSide n₁ ≤ dyadicSide n₂ := by rw [hside]; nlinarith [dyadicSide_pos n₁]
    have hmul2 : 7 * (2 : ℝ) ^ m * (4 * dyadicSide n₁) ≤ 7 * (2 : ℝ) ^ m * dyadicSide n₂ :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    nlinarith [dyadicSide_pos n₁]
  · by_contra hgt; push Not at hgt
    have hside := dyadicSide_eq_pow_mul (by omega : n₁ ≤ n₂)
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (n₂ - n₁) :=
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (n₂ - n₁) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : 4 * dyadicSide n₂ ≤ dyadicSide n₁ := by rw [hside]; nlinarith [dyadicSide_pos n₂]
    have hmul2 : 7 * (2 : ℝ) ^ m * (4 * dyadicSide n₂) ≤ 7 * (2 : ℝ) ^ m * dyadicSide n₁ :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    nlinarith [dyadicSide_pos n₂]

/-- Integer coordinate separation of disjoint dyadic squares. -/
private lemma dyadicSquare_disjoint_coord_sep {n₁ n₂ : ℕ} {p₁ p₂ : ℤ × ℤ}
    (hdisj : Disjoint (dyadicSquare n₁ p₁) (dyadicSquare n₂ p₂))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ dyadicSquare n₁ p₁) (hz₂ : z₂ ∈ dyadicSquare n₂ p₂) :
    min (dyadicSide n₁) (dyadicSide n₂) ≤ max |z₁.re - z₂.re| |z₁.im - z₂.im| := by
  set n := max n₁ n₂
  set k₁ : ℕ := n - n₁
  set k₂ : ℕ := n - n₂
  have hs := dyadicSide_pos n
  have hmin : min (dyadicSide n₁) (dyadicSide n₂) = dyadicSide n := by
    dsimp [n]
    rcases le_total n₁ n₂ with h | h
    · rw [max_eq_right h, min_eq_right (dyadicSide_anti h)]
    · rw [max_eq_left h, min_eq_left (dyadicSide_anti h)]
  rw [hmin]
  have hs1 : dyadicSide n₁ = (2 ^ k₁ : ℤ) * dyadicSide n := by
    have := dyadicSide_eq_pow_mul (le_max_left n₁ n₂); push_cast; exact this
  have hs2 : dyadicSide n₂ = (2 ^ k₂ : ℤ) * dyadicSide n := by
    have := dyadicSide_eq_pow_mul (le_max_right n₁ n₂); push_cast; exact this
  set a₁ : ℤ := p₁.1 * 2 ^ k₁
  set b₁ : ℤ := (p₁.1 + 1) * 2 ^ k₁
  set a₂ : ℤ := p₂.1 * 2 ^ k₂
  set b₂ : ℤ := (p₂.1 + 1) * 2 ^ k₂
  set c₁ : ℤ := p₁.2 * 2 ^ k₁
  set d₁ : ℤ := (p₁.2 + 1) * 2 ^ k₁
  set c₂ : ℤ := p₂.2 * 2 ^ k₂
  set d₂ : ℤ := (p₂.2 + 1) * 2 ^ k₂
  have hsep : (b₁ < a₂ ∨ b₂ < a₁) ∨ (d₁ < c₂ ∨ d₂ < c₁) := by
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    let w : ℂ :=
      ⟨((max a₁ a₂ : ℤ) : ℝ) * dyadicSide n, ((max c₁ c₂ : ℤ) : ℝ) * dyadicSide n⟩
    have hpk1 : (0 : ℤ) < 2 ^ k₁ := by positivity
    have hpk2 : (0 : ℤ) < 2 ^ k₂ := by positivity
    have hw1 : w ∈ dyadicSquare n₁ p₁ := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [w] <;> rw [hs1]
      · have hle : (a₁ : ℝ) ≤ (max a₁ a₂ : ℤ) := by exact_mod_cast le_max_left a₁ a₂
        have : (a₁ : ℝ) = (p₁.1 : ℝ) * ((2 ^ k₁ : ℤ) : ℝ) := by dsimp [a₁]; push_cast; rfl
        nlinarith
      · have hle : ((max a₁ a₂ : ℤ) : ℝ) ≤ (b₁ : ℝ) := by
          exact_mod_cast max_le (by dsimp [a₁, b₁]; nlinarith) h1
        have : (b₁ : ℝ) = ((p₁.1 : ℝ) + 1) * ((2 ^ k₁ : ℤ) : ℝ) := by dsimp [b₁]; push_cast; ring
        nlinarith
      · have hle : (c₁ : ℝ) ≤ (max c₁ c₂ : ℤ) := by exact_mod_cast le_max_left c₁ c₂
        have : (c₁ : ℝ) = (p₁.2 : ℝ) * ((2 ^ k₁ : ℤ) : ℝ) := by dsimp [c₁]; push_cast; rfl
        nlinarith
      · have hle : ((max c₁ c₂ : ℤ) : ℝ) ≤ (d₁ : ℝ) := by
          exact_mod_cast max_le (by dsimp [c₁, d₁]; nlinarith) h3
        have : (d₁ : ℝ) = ((p₁.2 : ℝ) + 1) * ((2 ^ k₁ : ℤ) : ℝ) := by dsimp [d₁]; push_cast; ring
        nlinarith
    have hw2 : w ∈ dyadicSquare n₂ p₂ := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [w] <;> rw [hs2]
      · have hle : (a₂ : ℝ) ≤ (max a₁ a₂ : ℤ) := by exact_mod_cast le_max_right a₁ a₂
        have : (a₂ : ℝ) = (p₂.1 : ℝ) * ((2 ^ k₂ : ℤ) : ℝ) := by dsimp [a₂]; push_cast; rfl
        nlinarith
      · have hle : ((max a₁ a₂ : ℤ) : ℝ) ≤ (b₂ : ℝ) := by
          exact_mod_cast max_le h2 (by dsimp [a₂, b₂]; nlinarith)
        have : (b₂ : ℝ) = ((p₂.1 : ℝ) + 1) * ((2 ^ k₂ : ℤ) : ℝ) := by dsimp [b₂]; push_cast; ring
        nlinarith
      · have hle : (c₂ : ℝ) ≤ (max c₁ c₂ : ℤ) := by exact_mod_cast le_max_right c₁ c₂
        have : (c₂ : ℝ) = (p₂.2 : ℝ) * ((2 ^ k₂ : ℤ) : ℝ) := by dsimp [c₂]; push_cast; rfl
        nlinarith
      · have hle : ((max c₁ c₂ : ℤ) : ℝ) ≤ (d₂ : ℝ) := by
          exact_mod_cast max_le h4 (by dsimp [c₂, d₂]; nlinarith)
        have : (d₂ : ℝ) = ((p₂.2 : ℝ) + 1) * ((2 ^ k₂ : ℤ) : ℝ) := by dsimp [d₂]; push_cast; ring
        nlinarith
    exact Set.disjoint_left.mp hdisj hw1 hw2
  have hz1x1 : (a₁ : ℝ) * dyadicSide n ≤ z₁.re := by
    have := hz₁.1; rw [hs1] at this
    have ha : (a₁ : ℝ) * dyadicSide n = (p₁.1 : ℝ) * (((2 ^ k₁ : ℤ) : ℝ) * dyadicSide n) := by
      dsimp [a₁]; push_cast; ring
    linarith
  have hz1x2 : z₁.re ≤ (b₁ : ℝ) * dyadicSide n := by
    have := hz₁.2.1; rw [hs1] at this
    have hb : (b₁ : ℝ) * dyadicSide n = ((p₁.1 : ℝ) + 1) * (((2 ^ k₁ : ℤ) : ℝ) * dyadicSide n) := by
      dsimp [b₁]; push_cast; ring
    linarith
  have hz2x1 : (a₂ : ℝ) * dyadicSide n ≤ z₂.re := by
    have := hz₂.1; rw [hs2] at this
    have ha : (a₂ : ℝ) * dyadicSide n = (p₂.1 : ℝ) * (((2 ^ k₂ : ℤ) : ℝ) * dyadicSide n) := by
      dsimp [a₂]; push_cast; ring
    linarith
  have hz2x2 : z₂.re ≤ (b₂ : ℝ) * dyadicSide n := by
    have := hz₂.2.1; rw [hs2] at this
    have hb : (b₂ : ℝ) * dyadicSide n = ((p₂.1 : ℝ) + 1) * (((2 ^ k₂ : ℤ) : ℝ) * dyadicSide n) := by
      dsimp [b₂]; push_cast; ring
    linarith
  have hz1y1 : (c₁ : ℝ) * dyadicSide n ≤ z₁.im := by
    have := hz₁.2.2.1; rw [hs1] at this
    have hc : (c₁ : ℝ) * dyadicSide n = (p₁.2 : ℝ) * (((2 ^ k₁ : ℤ) : ℝ) * dyadicSide n) := by
      dsimp [c₁]; push_cast; ring
    linarith
  have hz1y2 : z₁.im ≤ (d₁ : ℝ) * dyadicSide n := by
    have := hz₁.2.2.2; rw [hs1] at this
    have hd : (d₁ : ℝ) * dyadicSide n = ((p₁.2 : ℝ) + 1) * (((2 ^ k₁ : ℤ) : ℝ) * dyadicSide n) := by
      dsimp [d₁]; push_cast; ring
    linarith
  have hz2y1 : (c₂ : ℝ) * dyadicSide n ≤ z₂.im := by
    have := hz₂.2.2.1; rw [hs2] at this
    have hc : (c₂ : ℝ) * dyadicSide n = (p₂.2 : ℝ) * (((2 ^ k₂ : ℤ) : ℝ) * dyadicSide n) := by
      dsimp [c₂]; push_cast; ring
    linarith
  have hz2y2 : z₂.im ≤ (d₂ : ℝ) * dyadicSide n := by
    have := hz₂.2.2.2; rw [hs2] at this
    have hd : (d₂ : ℝ) * dyadicSide n = ((p₂.2 : ℝ) + 1) * (((2 ^ k₂ : ℤ) : ℝ) * dyadicSide n) := by
      dsimp [d₂]; push_cast; ring
    linarith
  rcases hsep with (h | h) | (h | h)
  · have h' : (b₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast (by omega : b₁ + 1 ≤ a₂)
    refine le_max_of_le_left ?_; rw [le_abs]; right; nlinarith
  · have h' : (b₂ : ℝ) + 1 ≤ a₁ := by exact_mod_cast (by omega : b₂ + 1 ≤ a₁)
    refine le_max_of_le_left ?_; rw [le_abs]; left; nlinarith
  · have h' : (d₁ : ℝ) + 1 ≤ c₂ := by exact_mod_cast (by omega : d₁ + 1 ≤ c₂)
    refine le_max_of_le_right ?_; rw [le_abs]; right; nlinarith
  · have h' : (d₂ : ℝ) + 1 ≤ c₁ := by exact_mod_cast (by omega : d₂ + 1 ≤ c₁)
    refine le_max_of_le_right ?_; rw [le_abs]; left; nlinarith

/-- Separation of disjoint `m`-refined Whitney squares: `(1/2) * max s₁ s₂ ≤ ‖z₁ - z₂‖`. -/
public lemma isWhitneySub_disjoint_dist {m n₁ n₂ : ℕ} {p₁ p₂ : ℤ × ℤ}
    (h₁ : IsWhitneySub m n₁ p₁) (h₂ : IsWhitneySub m n₂ p₂)
    (hdisj : Disjoint (dyadicSquare n₁ p₁) (dyadicSquare n₂ p₂))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ dyadicSquare n₁ p₁) (hz₂ : z₂ ∈ dyadicSquare n₂ p₂) :
    (1 / 2 : ℝ) * max (dyadicSide n₁) (dyadicSide n₂) ≤ ‖z₁ - z₂‖ := by
  by_cases hlev : n₁ ≤ n₂ + 1 ∧ n₂ ≤ n₁ + 1
  · have hcoord := dyadicSquare_disjoint_coord_sep hdisj hz₁ hz₂
    have hmax_le : max |z₁.re - z₂.re| |z₁.im - z₂.im| ≤ ‖z₁ - z₂‖ :=
      max_le (by simpa using Complex.abs_re_le_norm (z₁ - z₂))
        (by simpa using Complex.abs_im_le_norm (z₁ - z₂))
    have hhalf : (1 / 2 : ℝ) * max (dyadicSide n₁) (dyadicSide n₂) ≤
        min (dyadicSide n₁) (dyadicSide n₂) := by
      rcases le_total n₁ n₂ with h | h
      · rw [max_eq_left (dyadicSide_anti h), min_eq_right (dyadicSide_anti h)]
        rcases eq_or_lt_of_le h with rfl | hlt
        · linarith [dyadicSide_pos n₁]
        · have heq : n₂ = n₁ + 1 := by omega
          rw [heq, dyadicSide_succ]; linarith [dyadicSide_pos n₁]
      · rw [max_eq_right (dyadicSide_anti h), min_eq_left (dyadicSide_anti h)]
        rcases eq_or_lt_of_le h with rfl | hlt
        · linarith [dyadicSide_pos n₂]
        · have heq : n₁ = n₂ + 1 := by omega
          rw [heq, dyadicSide_succ]; linarith [dyadicSide_pos n₂]
    exact hhalf.trans (hcoord.trans hmax_le)
  · have hb1 := isWhitneySub_bounds h₁ hz₁
    have hb2 := isWhitneySub_bounds h₂ hz₂
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    by_cases h12 : n₁ + 2 ≤ n₂
    · have hside := dyadicSide_eq_pow_mul (by omega : n₁ ≤ n₂)
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (n₂ - n₁) :=
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (n₂ - n₁) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : 4 * dyadicSide n₂ ≤ dyadicSide n₁ := by rw [hside]; nlinarith [dyadicSide_pos n₂]
      have hmax : max (dyadicSide n₁) (dyadicSide n₂) = dyadicSide n₁ :=
        max_eq_left (dyadicSide_anti (by omega))
      have hnorm : ‖z₂‖ - ‖z₁‖ ≤ ‖z₁ - z₂‖ := by
        have := norm_sub_norm_le z₂ z₁; rw [norm_sub_rev] at this; exact this
      have h7 : 7 * (2 : ℝ) ^ m * dyadicSide n₁ - 17 * (2 : ℝ) ^ m * dyadicSide n₂ ≥
          (2 : ℝ) ^ m * dyadicSide n₁ := by nlinarith [dyadicSide_pos n₂]
      rw [hmax]; nlinarith [dyadicSide_pos n₁]
    · have h21 : n₂ + 2 ≤ n₁ := by omega
      have hside := dyadicSide_eq_pow_mul (by omega : n₂ ≤ n₁)
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (n₁ - n₂) :=
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (n₁ - n₂) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : 4 * dyadicSide n₁ ≤ dyadicSide n₂ := by rw [hside]; nlinarith [dyadicSide_pos n₁]
      have hmax : max (dyadicSide n₁) (dyadicSide n₂) = dyadicSide n₂ :=
        max_eq_right (dyadicSide_anti (by omega))
      have hnorm : ‖z₁‖ - ‖z₂‖ ≤ ‖z₁ - z₂‖ := norm_sub_norm_le z₁ z₂
      have h7 : 7 * (2 : ℝ) ^ m * dyadicSide n₂ - 17 * (2 : ℝ) ^ m * dyadicSide n₁ ≥
          (2 : ℝ) ^ m * dyadicSide n₂ := by nlinarith [dyadicSide_pos n₁]
      rw [hmax]; nlinarith [dyadicSide_pos n₂]

/-- Any `m`-refined Whitney square whose `1/4`-dilate contains `z ∈ dyadicSquare n_z p_z` must
touch `(n_z, p_z)`. -/
public lemma isWhitneySub_touch_of_mem_dilateQuarter {m n n_z : ℕ} {p p_z : ℤ × ℤ} {z : ℂ}
    (h : IsWhitneySub m n p) (hz_sub : IsWhitneySub m n_z p_z)
    (hdil : z ∈ dyadicDilateQuarter n p) (hz : z ∈ dyadicSquare n_z p_z) :
    (dyadicSquare n p ∩ dyadicSquare n_z p_z).Nonempty := by
  by_contra hne
  have hdisj : Disjoint (dyadicSquare n p) (dyadicSquare n_z p_z) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  let s := dyadicSide n
  have hs := dyadicSide_pos n
  let wx : ℝ := max ((p.1 : ℝ) * s) (min (((p.1 : ℝ) + 1) * s) z.re)
  let wy : ℝ := max ((p.2 : ℝ) * s) (min (((p.2 : ℝ) + 1) * s) z.im)
  let w : ℂ := ⟨wx, wy⟩
  have hw : w ∈ dyadicSquare n p :=
    ⟨le_max_left _ _, max_le (by nlinarith) (min_le_left _ _),
      le_max_left _ _, max_le (by nlinarith) (min_le_left _ _)⟩
  have hdx : |w.re - z.re| < (1 / 4 : ℝ) * s := by
    dsimp [w, wx]; rw [abs_lt]
    rcases le_total z.re ((p.1 : ℝ) * s) with h1 | h1
    · have hmin : min (((p.1 : ℝ) + 1) * s) z.re = z.re := min_eq_right (by nlinarith)
      rw [hmin, max_eq_left h1]; constructor <;> nlinarith [hdil.1]
    · rcases le_total z.re (((p.1 : ℝ) + 1) * s) with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]; constructor <;> nlinarith
      · rw [min_eq_left h2, max_eq_right (by nlinarith)]; constructor <;> nlinarith [hdil.2.1]
  have hdy : |w.im - z.im| < (1 / 4 : ℝ) * s := by
    dsimp [w, wy]; rw [abs_lt]
    rcases le_total z.im ((p.2 : ℝ) * s) with h1 | h1
    · have hmin : min (((p.2 : ℝ) + 1) * s) z.im = z.im := min_eq_right (by nlinarith)
      rw [hmin, max_eq_left h1]; constructor <;> nlinarith [hdil.2.2.1]
    · rcases le_total z.im (((p.2 : ℝ) + 1) * s) with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]; constructor <;> nlinarith
      · rw [min_eq_left h2, max_eq_right (by nlinarith)]; constructor <;> nlinarith [hdil.2.2.2]
  have hwz_lt : ‖w - z‖ < (1 / 2 : ℝ) * s := by
    have hsq : ‖w - z‖ ^ 2 < ((1 / 2 : ℝ) * s) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      have h1 : (w.re - z.re) ^ 2 < ((1 / 4 : ℝ) * s) ^ 2 :=
        sq_lt_sq.mpr (hdx.trans_eq (abs_of_pos (by linarith)).symm)
      have h2 : (w.im - z.im) ^ 2 < ((1 / 4 : ℝ) * s) ^ 2 :=
        sq_lt_sq.mpr (hdy.trans_eq (abs_of_pos (by linarith)).symm)
      nlinarith
    nlinarith [norm_nonneg (w - z)]
  have hwz_ge : (1 / 2 : ℝ) * s ≤ ‖w - z‖ :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans
      (isWhitneySub_disjoint_dist h hz_sub hdisj hw hz)
  linarith

/-- Finite superset of all `m`-refined Whitney squares intersecting `closedBall 0 r` (`r < 1`). -/
public theorem exists_finset_isWhitneySub_of_norm_le (m : ℕ) {r : ℝ} (hr : r < 1) :
    ∃ F : Finset (ℕ × ℤ × ℤ),
      (∀ q ∈ F, IsWhitneySub m q.1 q.2) ∧
      (∀ n p, IsWhitneySub m n p → (dyadicSquare n p ∩ closedBall (0 : ℂ) r).Nonempty →
        (n, p) ∈ F) := by
  classical
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos h1r (by positivity : (0 : ℝ) < 17 * 2 ^ m))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  let B : ℤ := (2 : ℤ) ^ N
  let box : Finset (ℕ × ℤ × ℤ) :=
    (Finset.range (N + 1)) ×ˢ ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B))
  refine ⟨box.filter fun q ↦ IsWhitneySub m q.1 q.2,
    fun q hq ↦ (Finset.mem_filter.mp hq).2, fun n p hsub ⟨z, hz, hzr⟩ ↦ ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, hsub⟩
  have hzr' : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hzr
  have hb := isWhitneySub_bounds hsub hz
  have hn_lt : n < N + 1 := by
    by_contra hge; push Not at hge
    have hside : dyadicSide n ≤ dyadicSide N := dyadicSide_anti (by omega)
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hN' : dyadicSide N * (17 * (2 : ℝ) ^ m) < 1 - r := by
      unfold dyadicSide; rwa [lt_div_iff₀ (by positivity)] at hN
    nlinarith
  have hnorm_c : ‖dyadicCenter n p‖ < 1 :=
    mem_ball_zero_iff.mp (isWhitneySub_subset_ball hsub (dyadicCenter_mem_square n p))
  have hmul : dyadicSide n * (2 : ℝ) ^ n = 1 := by
    unfold dyadicSide; rw [← mul_pow]; norm_num
  have hp1_abs : |(p.1 : ℝ) + 1 / 2| < (2 : ℝ) ^ n := by
    have hre : |(dyadicCenter n p).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hnorm_c
    dsimp [dyadicCenter] at hre
    rw [abs_mul, abs_of_pos (dyadicSide_pos n)] at hre
    have h1 := mul_lt_mul_of_pos_right hre (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    rwa [mul_assoc, hmul, mul_one, one_mul] at h1
  have hp2_abs : |(p.2 : ℝ) + 1 / 2| < (2 : ℝ) ^ n := by
    have him : |(dyadicCenter n p).im| < 1 := (Complex.abs_im_le_norm _).trans_lt hnorm_c
    dsimp [dyadicCenter] at him
    rw [abs_mul, abs_of_pos (dyadicSide_pos n)] at him
    have h1 := mul_lt_mul_of_pos_right him (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    rwa [mul_assoc, hmul, mul_one, one_mul] at h1
  have hpow_le : (2 : ℝ) ^ n ≤ (B : ℝ) := by
    dsimp [B]; exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℤ)) (by omega : n ≤ N)
  have hp1_mem : p.1 ∈ Finset.Icc (-B) B := by
    rw [Finset.mem_Icc]; rw [abs_lt] at hp1_abs
    have hlo' : -B - 1 < p.1 := by exact_mod_cast (by linarith : (-(B : ℝ)) - 1 < p.1)
    have hhi' : p.1 < B + 1 := by exact_mod_cast (by linarith : (p.1 : ℝ) < (B : ℝ) + 1)
    omega
  have hp2_mem : p.2 ∈ Finset.Icc (-B) B := by
    rw [Finset.mem_Icc]; rw [abs_lt] at hp2_abs
    have hlo' : -B - 1 < p.2 := by exact_mod_cast (by linarith : (-(B : ℝ)) - 1 < p.2)
    have hhi' : p.2 < B + 1 := by exact_mod_cast (by linarith : (p.2 : ℝ) < (B : ℝ) + 1)
    omega
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn_lt,
    Finset.mem_product.mpr ⟨hp1_mem, hp2_mem⟩⟩

/-- At most `75` squares in a finite `m`-refined Whitney family can have `z` in their
`1/4`-dilate. -/
public lemma card_filter_mem_dilateQuarter_le {m : ℕ} {S : Finset (ℕ × ℤ × ℤ)}
    (hS : ∀ q ∈ S, IsWhitneySub m q.1 q.2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {A : Finset (ℕ × ℤ × ℤ)}
    (hA : ∀ q ∈ A, q ∈ S ∧ z ∈ dyadicDilateQuarter q.1 q.2) :
    A.card ≤ 75 := by
  classical
  obtain ⟨n_z, p_z, hsub_z, hz_sq⟩ := exists_isWhitneySub_mem m hz
  let fiber : ℕ → Finset (ℕ × ℤ × ℤ) := fun k ↦
    ({k} : Finset ℕ) ×ˢ
      ((Finset.Icc (⌊z.re * (2 : ℝ) ^ k⌋ - 2) (⌊z.re * (2 : ℝ) ^ k⌋ + 2)) ×ˢ
       (Finset.Icc (⌊z.im * (2 : ℝ) ^ k⌋ - 2) (⌊z.im * (2 : ℝ) ^ k⌋ + 2)))
  have hsub : A ⊆ (Finset.Icc (n_z - 1) (n_z + 1)).biUnion fiber := by
    intro q hq
    obtain ⟨hqS, hqdil⟩ := hA q hq
    have hqsub := hS q hqS
    have htouch := isWhitneySub_touch_of_mem_dilateQuarter hqsub hsub_z hqdil hz_sq
    have hlev := isWhitneySub_adj_level hqsub hsub_z htouch
    refine Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_Icc.mpr (by omega), ?_⟩
    have hmul : dyadicSide q.1 * (2 : ℝ) ^ q.1 = 1 := by
      unfold dyadicSide; rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ q.1 := by positivity
    have hbd : ∀ (x : ℝ) (a : ℤ),
        ((a : ℝ) - 1 / 4) * dyadicSide q.1 < x → x < ((a : ℝ) + 5 / 4) * dyadicSide q.1 →
        ⌊x * (2 : ℝ) ^ q.1⌋ - 2 ≤ a ∧ a ≤ ⌊x * (2 : ℝ) ^ q.1⌋ + 2 := by
      intro x a h1 h2
      have h1' : (a : ℝ) - 1 / 4 < x * (2 : ℝ) ^ q.1 := by
        have := mul_lt_mul_of_pos_right h1 h2pos
        rwa [mul_assoc, hmul, mul_one] at this
      have h2' : x * (2 : ℝ) ^ q.1 < (a : ℝ) + 5 / 4 := by
        have := mul_lt_mul_of_pos_right h2 h2pos
        rwa [mul_assoc, hmul, mul_one] at this
      have hf1 := Int.floor_le (x * (2 : ℝ) ^ q.1)
      have hf2 := Int.lt_floor_add_one (x * (2 : ℝ) ^ q.1)
      have hlo : (⌊x * (2 : ℝ) ^ q.1⌋ - 2 : ℤ) < a := by
        have : (⌊x * (2 : ℝ) ^ q.1⌋ : ℝ) - 2 < (a : ℝ) := by linarith
        exact_mod_cast this
      have hhi : a < (⌊x * (2 : ℝ) ^ q.1⌋ + 2 : ℤ) := by
        have : (a : ℝ) < (⌊x * (2 : ℝ) ^ q.1⌋ : ℝ) + 2 := by linarith
        exact_mod_cast this
      omega
    have hx := hbd z.re q.2.1 hqdil.1 hqdil.2.1
    have hy := hbd z.im q.2.2 hqdil.2.2.1 hqdil.2.2.2
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hx, Finset.mem_Icc.mpr hy⟩⟩
  calc A.card ≤ ((Finset.Icc (n_z - 1) (n_z + 1)).biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.Icc (n_z - 1) (n_z + 1), (fiber k).card := Finset.card_biUnion_le
    _ = ∑ _k ∈ Finset.Icc (n_z - 1) (n_z + 1), 25 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [fiber]
        rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Int.card_Icc,
          Int.card_Icc]
        have hc : ∀ m : ℤ, ((m + 2) + 1 - (m - 2)).toNat = 5 := fun m ↦ by omega
        rw [hc, hc]
    _ = (Finset.Icc (n_z - 1) (n_z + 1)).card * 25 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * 25 := by
        have h3 : (Finset.Icc (n_z - 1) (n_z + 1)).card ≤ 3 := by rw [Nat.card_Icc]; omega
        omega
    _ = 75 := by norm_num

end Complex
