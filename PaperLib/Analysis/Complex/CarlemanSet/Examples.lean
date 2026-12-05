/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.CarlemanSet.Basic

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Classical Unbounded Carleman Sets: Singh's and Gaier's Examples

This module constructs and verifies two classical unbounded Carleman sets in `ℂ` via
`Complex.isCarlemanSet_of_compact_exhaustion` and
`Complex.exists_continuousOn_differentiableOn_radialGlue`, proved under standard Lean axioms:

1. **Singh's Carleman set** (`PaperLib.Complex.singhCarlemanSet`): an unbounded closed planar set
   with infinitely many bounded interior components connected along the imaginary axis by vertical
   segments, shown to be a Carleman set in `PaperLib.Complex.isCarlemanSet_singhCarlemanSet`.
2. **Gaier's Carleman set** (`PaperLib.Complex.gaierCarlemanSet`): an unbounded, connected,
   non-locally-connected Carleman set with empty interior obtained as the closure of a topologist's
   sine curve joined to a horizontal ray, together with the non-closedness of its unclosed subset
   `PaperLib.Complex.gaierRawSet`.

## Main definitions

* `PaperLib.Complex.singhG0`, `PaperLib.Complex.singhG`, `PaperLib.Complex.singhB`,
  `PaperLib.Complex.singhL`, `PaperLib.Complex.singhM`, `PaperLib.Complex.singhCarlemanSet`:
  geometric components and union defining Singh's Carleman set.
* `PaperLib.Complex.gaierRawSet`, `PaperLib.Complex.gaierCarlemanSet`:
  Gaier's unclosed topologist's sine ray and its closure.

## Main results

* `PaperLib.Complex.isClosed_singhCarlemanSet`: Singh's set is closed in `ℂ`.
* `PaperLib.Complex.isCarlemanSet_singhCarlemanSet`: Singh's set is a Carleman set for `ℂ`.
* `PaperLib.Complex.not_isClosed_gaierRawSet`, `PaperLib.Complex.not_isCarlemanSet_gaierRawSet`:
  the unclosed raw set is neither closed nor a Carleman set.
* `PaperLib.Complex.isClosed_gaierCarlemanSet`, `PaperLib.Complex.interior_gaierCarlemanSet`:
  Gaier's set is closed in `ℂ` with empty interior.
* `PaperLib.Complex.isCarlemanSet_gaierCarlemanSet`: Gaier's set is a Carleman set for `ℂ`.

## References

* D. Gaier, *Lectures on Complex Approximation*, Birkhäuser, 1987,
  doi:10.1007/978-1-4612-4814-9, ISBN 978-0-8176-3147-5.
* T. W. Gamelin, *Uniform Algebras and Jensen Measures*, Cambridge University Press, 1979,
  doi:10.1017/CBO9780511662409, ISBN 978-0-521-22280-8.
* J. B. Conway, *Functions of One Complex Variable I*, Springer, 1978,
  doi:10.1007/978-1-4612-6313-5.
-/

public section

open Bornology Complex Filter Metric Set Topology

namespace PaperLib.Complex

/-! ### Auxiliary Geometric Helpers -/

private lemma norm_le_iff_re_im {z : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    ‖z‖ ≤ R ↔ z.re ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg z) hR, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring_nf

private lemma norm_gt_iff_re_im {z : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    R < ‖z‖ ↔ R ^ 2 < z.re ^ 2 + z.im ^ 2 := by
  rw [← not_le, norm_le_iff_re_im hR, not_le]

private lemma norm_eq_im_of_re_eq_zero {z : ℂ} (hre : z.re = 0) (him : 0 ≤ z.im) :
    ‖z‖ = z.im := by
  have hz : z = ((z.im : ℝ) : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
  conv_lhs => rw [hz]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg him, Complex.norm_I, mul_one]

private lemma joinedIn_of_segment_subset {S : Set ℂ} {a b : ℂ} (h : segment ℝ a b ⊆ S) :
    JoinedIn S a b :=
  ((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩).joinedIn
    a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b) |>.mono h

private lemma mem_segment_complex_iff {a b z : ℂ} :
    z ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      z.re = (1 - t) * a.re + t * b.re ∧ z.im = (1 - t) * a.im + t * b.im := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t, ht0, ht1, ?_, ?_⟩ <;> simp [Complex.real_smul]
  · rintro ⟨t, ht0, ht1, hre, him⟩
    refine ⟨t, ⟨ht0, ht1⟩, Complex.ext ?_ ?_⟩ <;> simp [Complex.real_smul, hre, him]

private lemma mem_segment_horiz_right {z : ℂ} {B : ℝ} (hB : z.re ≤ B) {w : ℂ}
    (hw : w ∈ segment ℝ z ⟨B, z.im⟩) : z.re ≤ w.re ∧ w.re ≤ B ∧ w.im = z.im := by
  rcases mem_segment_complex_iff.mp hw with ⟨t, ht0, ht1, hre, him⟩
  dsimp only at hre him
  refine ⟨by nlinarith, by nlinarith, by linarith⟩

private lemma mem_segment_horiz_left {z : ℂ} {B : ℝ} (hB : B ≤ z.re) {w : ℂ}
    (hw : w ∈ segment ℝ z ⟨B, z.im⟩) : B ≤ w.re ∧ w.re ≤ z.re ∧ w.im = z.im := by
  rcases mem_segment_complex_iff.mp hw with ⟨t, ht0, ht1, hre, him⟩
  dsimp only at hre him
  refine ⟨by nlinarith, by nlinarith, by linarith⟩

private lemma mem_segment_vert_up {z : ℂ} {B : ℝ} (hB : z.im ≤ B) {w : ℂ}
    (hw : w ∈ segment ℝ z ⟨z.re, B⟩) : w.re = z.re ∧ z.im ≤ w.im ∧ w.im ≤ B := by
  rcases mem_segment_complex_iff.mp hw with ⟨t, ht0, ht1, hre, him⟩
  dsimp only at hre him
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

private lemma mem_segment_vert_down {z : ℂ} {B : ℝ} (hB : B ≤ z.im) {w : ℂ}
    (hw : w ∈ segment ℝ z ⟨z.re, B⟩) : w.re = z.re ∧ B ≤ w.im ∧ w.im ≤ z.im := by
  rcases mem_segment_complex_iff.mp hw with ⟨t, ht0, ht1, hre, him⟩
  dsimp only at hre him
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

private lemma isConnected_compl_closedBall_zero {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (closedBall (0 : ℂ) r)ᶜ :=
  isConnected_compl_of_joinedIn_outer hr Subset.rfl fun _ ⟨hcompl, hball⟩ ↦
    False.elim (hcompl hball)

/-! ### Singh's Carleman Set -/

/-- Central closed disk `closedBall 0 3` in Singh's Carleman set. -/
noncomputable def singhG0 : Set ℂ := closedBall (0 : ℂ) 3

/-- Definitional formula for `PaperLib.Complex.singhG0`. -/
theorem singhG0_def : singhG0 = closedBall (0 : ℂ) 3 := by rfl

/-- The origin belongs to `PaperLib.Complex.singhG0`. -/
@[simp] theorem zero_mem_singhG0 : (0 : ℂ) ∈ singhG0 := by
  simp [singhG0]

/-- Lower closed disk `closedBall ((4k + 1/2) * I) (1/2)` in the `k`-th annular shell of Singh's
Carleman set. -/
noncomputable def singhG (k : ℕ) : Set ℂ :=
  closedBall (((4 * (k : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I) (1 / 2)

/-- Definitional formula for `PaperLib.Complex.singhG`. -/
theorem singhG_def (k : ℕ) :
    singhG k = closedBall (((4 * (k : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I) (1 / 2) := by rfl

/-- Upper closed disk `closedBall ((4k + 3/2) * I) (1/2)` in the `k`-th annular shell of Singh's
Carleman set. -/
noncomputable def singhB (k : ℕ) : Set ℂ :=
  closedBall (((4 * (k : ℝ) + 3 / 2 : ℝ) : ℂ) * Complex.I) (1 / 2)

/-- Definitional formula for `PaperLib.Complex.singhB`. -/
theorem singhB_def (k : ℕ) :
    singhB k = closedBall (((4 * (k : ℝ) + 3 / 2 : ℝ) : ℂ) * Complex.I) (1 / 2) := by rfl

/-- Lower vertical neck `{iy : 4k - 1 ≤ y ≤ 4k}` in the `k`-th shell of Singh's Carleman set. -/
def singhL (k : ℕ) : Set ℂ :=
  {z : ℂ | z.re = 0 ∧ 4 * (k : ℝ) - 1 ≤ z.im ∧ z.im ≤ 4 * (k : ℝ)}

/-- Membership characterization for `PaperLib.Complex.singhL`. -/
theorem mem_singhL_iff (k : ℕ) (z : ℂ) :
    z ∈ singhL k ↔ z.re = 0 ∧ 4 * (k : ℝ) - 1 ≤ z.im ∧ z.im ≤ 4 * (k : ℝ) := by rfl

/-- Points of `PaperLib.Complex.singhL k` lie on the imaginary axis. -/
theorem re_eq_zero_of_mem_singhL {k : ℕ} {z : ℂ} (hz : z ∈ singhL k) : z.re = 0 := hz.1

/-- Upper vertical neck `{iy : 4k + 2 ≤ y ≤ 4k + 3}` in the `k`-th shell of Singh's Carleman
set. -/
def singhM (k : ℕ) : Set ℂ :=
  {z : ℂ | z.re = 0 ∧ 4 * (k : ℝ) + 2 ≤ z.im ∧ z.im ≤ 4 * (k : ℝ) + 3}

/-- Membership characterization for `PaperLib.Complex.singhM`. -/
theorem mem_singhM_iff (k : ℕ) (z : ℂ) :
    z ∈ singhM k ↔ z.re = 0 ∧ 4 * (k : ℝ) + 2 ≤ z.im ∧ z.im ≤ 4 * (k : ℝ) + 3 := by rfl

/-- Points of `PaperLib.Complex.singhM k` lie on the imaginary axis. -/
theorem re_eq_zero_of_mem_singhM {k : ℕ} {z : ℂ} (hz : z ∈ singhM k) : z.re = 0 := hz.1

/-- **Singh's Carleman set**: an unbounded closed planar set with infinitely many bounded interior
components connected along the imaginary axis by vertical line segments. -/
noncomputable def singhCarlemanSet : Set ℂ :=
  singhG0 ∪ ⋃ k ≥ 1, (singhG k ∪ singhB k ∪ singhL k ∪ singhM k)

/-- Definitional formula for `PaperLib.Complex.singhCarlemanSet`. -/
theorem singhCarlemanSet_def :
    singhCarlemanSet = singhG0 ∪ ⋃ k ≥ 1, (singhG k ∪ singhB k ∪ singhL k ∪ singhM k) := by rfl

/-- The origin belongs to `PaperLib.Complex.singhCarlemanSet`. -/
@[simp] theorem zero_mem_singhCarlemanSet : (0 : ℂ) ∈ singhCarlemanSet := Or.inl zero_mem_singhG0

private lemma closedBall_imag_norm_bounds {c r : ℝ} (hc : r ≤ c) {z : ℂ}
    (hz : z ∈ closedBall ((c : ℂ) * Complex.I) r) :
    c - r ≤ ‖z‖ ∧ ‖z‖ ≤ c + r := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hcenter : ‖(c : ℂ) * Complex.I‖ = c := by
    have hc0 : 0 ≤ c := by linarith [norm_nonneg (z - (c : ℂ) * Complex.I)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0, Complex.norm_I, mul_one]
  have h1 : ‖(c : ℂ) * Complex.I‖ - ‖z‖ ≤ ‖z - (c : ℂ) * Complex.I‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have h2 : ‖z‖ - ‖(c : ℂ) * Complex.I‖ ≤ ‖z - (c : ℂ) * Complex.I‖ := norm_sub_norm_le _ _
  constructor <;> linarith

private lemma singhG_norm_bounds {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ singhG k) :
    4 * (k : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 4 * (k : ℝ) + 1 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h := closedBall_imag_norm_bounds (c := 4 * (k : ℝ) + 1 / 2) (r := 1 / 2) (by linarith) hz
  constructor <;> linarith

private lemma singhB_norm_bounds {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ singhB k) :
    4 * (k : ℝ) + 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 4 * (k : ℝ) + 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h := closedBall_imag_norm_bounds (c := 4 * (k : ℝ) + 3 / 2) (r := 1 / 2) (by linarith) hz
  constructor <;> linarith

private lemma singhShell_norm_bounds {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ singhG k ∪ singhB k ∪ singhL k ∪ singhM k) :
    4 * (k : ℝ) - 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 4 * (k : ℝ) + 3 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rcases hz with ((hzG | hzB) | hzL) | hzM
  · have h := singhG_norm_bounds hk hzG; constructor <;> linarith
  · have h := singhB_norm_bounds hk hzB; constructor <;> linarith
  · rcases hzL with ⟨hre, hlo, hhi⟩
    have hnorm := norm_eq_im_of_re_eq_zero hre (by linarith)
    constructor <;> linarith
  · rcases hzM with ⟨hre, hlo, hhi⟩
    have hnorm := norm_eq_im_of_re_eq_zero hre (by linarith)
    constructor <;> linarith

private lemma imagSegment_isCompact (a b : ℝ) :
    IsCompact {z : ℂ | z.re = 0 ∧ a ≤ z.im ∧ z.im ≤ b} := by
  have heq : {z : ℂ | z.re = 0 ∧ a ≤ z.im ∧ z.im ≤ b} =
      (fun y : ℝ ↦ (y : ℂ) * Complex.I) '' Icc a b := by
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_Icc]
    refine ⟨fun ⟨hre, hlo, hhi⟩ ↦ ⟨z.im, ⟨hlo, hhi⟩, Complex.ext (by simp [hre]) (by simp)⟩, ?_⟩
    rintro ⟨y, ⟨hlo, hhi⟩, rfl⟩
    simp [hlo, hhi, Complex.mul_im]
  rw [heq]; exact isCompact_Icc.image (by fun_prop)

private lemma singhL_isCompact (k : ℕ) : IsCompact (singhL k) := imagSegment_isCompact _ _

private lemma singhM_isCompact (k : ℕ) : IsCompact (singhM k) := imagSegment_isCompact _ _

private lemma singhShell_isCompact (k : ℕ) :
    IsCompact (singhG k ∪ singhB k ∪ singhL k ∪ singhM k) :=
  (((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).union (singhL_isCompact k)).union
    (singhM_isCompact k)

private lemma singhCarlemanSet_inter_closedBall_three_eq (n : ℕ) :
    singhCarlemanSet ∩ closedBall (0 : ℂ) (4 * (n : ℝ) + 3) =
      singhG0 ∪ (⋃ k ∈ Finset.Icc 1 n, (singhG k ∪ singhB k ∪ singhL k ∪ singhM k)) ∪
        (singhL (n + 1) ∩ closedBall (0 : ℂ) (4 * (n : ℝ) + 3)) := by
  ext z
  simp only [singhCarlemanSet, mem_inter_iff, mem_union, mem_iUnion, exists_prop,
    Finset.mem_Icc, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨hz0 | ⟨k, hk1, hzk⟩, hzBall⟩
    · exact Or.inl (Or.inl hz0)
    · rcases le_or_gt k n with hkn | hgt
      · exact Or.inl (Or.inr ⟨k, ⟨hk1, hkn⟩, hzk⟩)
      · rcases Nat.eq_or_lt_of_le hgt with rfl | hgt2
        · rcases hzk with ((hzG | hzB) | hzL) | hzM
          · have h1 := (singhG_norm_bounds hk1 hzG).1; push_cast at h1; linarith
          · have h1 := (singhB_norm_bounds hk1 hzB).1; push_cast at h1; linarith
          · exact Or.inr ⟨hzL, hzBall⟩
          · rcases hzM with ⟨_, hlo, _⟩
            have habs : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
            push_cast at hlo
            have him_pos : 0 < z.im := by linarith [Nat.cast_nonneg (α := ℝ) n]
            rw [abs_of_pos him_pos] at habs
            linarith
        · have hlo := (singhShell_norm_bounds hk1 hzk).1
          have hkn2 : (n + 2 : ℝ) ≤ (k : ℝ) := by
            have : n + 2 ≤ k := by omega
            exact_mod_cast this
          linarith
  · rintro ((hz0 | ⟨k, ⟨hk1, hkn⟩, hzk⟩) | ⟨hzL, hzBall⟩)
    · refine ⟨Or.inl hz0, ?_⟩
      have h3 : ‖z‖ ≤ 3 := mem_closedBall_zero_iff.mp hz0
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · refine ⟨Or.inr ⟨k, hk1, hzk⟩, ?_⟩
      have hhi := (singhShell_norm_bounds hk1 hzk).2
      have hkn' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
      linarith
    · exact ⟨Or.inr ⟨n + 1, by omega, Or.inl (Or.inr hzL)⟩, hzBall⟩

/-- Singh's Carleman set `PaperLib.Complex.singhCarlemanSet` is closed in `ℂ`. -/
theorem isClosed_singhCarlemanSet : IsClosed singhCarlemanSet := by
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun z hz ↦ ?_) subset_closure
  let n : ℕ := ⌈‖z‖⌉₊
  have hz_ball : z ∈ ball (0 : ℂ) (4 * (n : ℝ) + 3) := by
    rw [mem_ball_zero_iff]
    have h1 : ‖z‖ ≤ (n : ℝ) := Nat.le_ceil _
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz_cl : z ∈ closure (singhCarlemanSet ∩ closedBall (0 : ℂ) (4 * (n : ℝ) + 3)) := by
    rw [_root_.mem_closure_iff] at hz ⊢
    intro U hU hzU
    obtain ⟨w, hw1, hw2⟩ := hz (U ∩ ball (0 : ℂ) (4 * (n : ℝ) + 3))
      (hU.inter isOpen_ball) ⟨hzU, hz_ball⟩
    exact ⟨w, hw1.1, hw2, ball_subset_closedBall hw1.2⟩
  have hcomp : IsCompact (singhCarlemanSet ∩ closedBall (0 : ℂ) (4 * (n : ℝ) + 3)) := by
    rw [singhCarlemanSet_inter_closedBall_three_eq]
    exact ((isCompact_closedBall 0 3).union
      (Finset.isCompact_biUnion _ fun k _ ↦ singhShell_isCompact k)).union
      ((singhL_isCompact (n + 1)).inter_right isClosed_closedBall)
  rw [hcomp.isClosed.closure_eq] at hz_cl
  exact hz_cl.1

private lemma singhCarlemanSet_horiz_mono {x x' y : ℝ} (hxx' : |x'| ≤ |x|)
    (hw : (⟨x, y⟩ : ℂ) ∈ singhCarlemanSet) : (⟨x', y⟩ : ℂ) ∈ singhCarlemanSet := by
  have hsq : x' ^ 2 ≤ x ^ 2 := by nlinarith [abs_nonneg x', abs_nonneg x, sq_abs x', sq_abs x]
  simp only [singhCarlemanSet, mem_union, mem_iUnion, exists_prop] at hw ⊢
  rcases hw with hw0 | ⟨k, hk1, ((hwG | hwB) | hwL) | hwM⟩
  · refine Or.inl (mem_closedBall_zero_iff.mpr ?_)
    rw [singhG0, mem_closedBall_zero_iff, norm_le_iff_re_im (by norm_num)] at hw0
    rw [norm_le_iff_re_im (by norm_num)]
    simp only at hw0 ⊢
    nlinarith
  · refine Or.inr ⟨k, hk1, Or.inl (Or.inl (Or.inl ?_))⟩
    rw [singhG, mem_closedBall, dist_eq_norm, norm_le_iff_re_im (by norm_num)] at hwG ⊢
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im] at hwG ⊢
    nlinarith
  · refine Or.inr ⟨k, hk1, Or.inl (Or.inl (Or.inr ?_))⟩
    rw [singhB, mem_closedBall, dist_eq_norm, norm_le_iff_re_im (by norm_num)] at hwB ⊢
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im] at hwB ⊢
    nlinarith
  · refine Or.inr ⟨k, hk1, Or.inl (Or.inr ?_)⟩
    rcases hwL with ⟨hre, hlo, hhi⟩
    dsimp only at hre hlo hhi ⊢
    exact ⟨abs_nonpos_iff.mp (by simpa [hre] using hxx'), hlo, hhi⟩
  · refine Or.inr ⟨k, hk1, Or.inr ?_⟩
    rcases hwM with ⟨hre, hlo, hhi⟩
    dsimp only at hre hlo hhi ⊢
    exact ⟨abs_nonpos_iff.mp (by simpa [hre] using hxx'), hlo, hhi⟩

private lemma singhShell_isConnected_compl {R R' : ℝ} (hR : 0 ≤ R) (hRR' : R ≤ R') :
    IsConnected (closedBall (0 : ℂ) R ∪ (singhCarlemanSet ∩ closedBall (0 : ℂ) R'))ᶜ := by
  let K := closedBall (0 : ℂ) R ∪ (singhCarlemanSet ∩ closedBall (0 : ℂ) R')
  have hK_sub : K ⊆ closedBall (0 : ℂ) R' := by
    intro w hw
    rcases hw with hw1 | hw2
    · exact closedBall_subset_closedBall hRR' hw1
    · exact hw2.2
  -- Step 1: Every horizontal cross-section of `K` is symmetric and monotonic toward `iℝ`.
  have hK_horiz_mono : ∀ {x x' y : ℝ}, |x'| ≤ |x| → (⟨x, y⟩ : ℂ) ∈ K → (⟨x', y⟩ : ℂ) ∈ K := by
    intro x x' y hxx' hw
    have hsq : x' ^ 2 ≤ x ^ 2 := by nlinarith [abs_nonneg x', abs_nonneg x, sq_abs x', sq_abs x]
    rcases hw with hwB | ⟨hwF, hwB'⟩
    · refine Or.inl (mem_closedBall_zero_iff.mpr ?_)
      rw [mem_closedBall_zero_iff, norm_le_iff_re_im hR] at hwB
      rw [norm_le_iff_re_im hR]
      simp only at hwB ⊢
      nlinarith
    · refine Or.inr ⟨singhCarlemanSet_horiz_mono hxx' hwF, mem_closedBall_zero_iff.mpr ?_⟩
      rw [mem_closedBall_zero_iff, norm_le_iff_re_im (hR.trans hRR')] at hwB'
      rw [norm_le_iff_re_im (hR.trans hRR')]
      simp only at hwB' ⊢
      nlinarith
  -- Step 2: Join each point of `Kᶜ ∩ closedBall 0 R'` horizontally away from the imaginary axis.
  refine isConnected_compl_of_joinedIn_outer (hR.trans hRR') hK_sub fun z ⟨hzK, hzR'⟩ ↦ ?_
  let B : ℝ := R' + 1
  by_cases hre0 : 0 ≤ z.re
  · refine ⟨⟨B, z.im⟩, ?_, joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
    · have habs : |B| ≤ ‖(⟨B, z.im⟩ : ℂ)‖ := Complex.abs_re_le_norm ⟨B, z.im⟩
      dsimp only [B] at habs ⊢
      rw [abs_of_pos (by linarith)] at habs
      linarith
    · have hz_le_B : z.re ≤ B := by
        dsimp only [B]
        linarith [Complex.re_le_norm z, mem_closedBall_zero_iff.mp hzR']
      obtain ⟨hwre, _, hwim⟩ := mem_segment_horiz_right hz_le_B hw
      have hweq : w = (⟨w.re, z.im⟩ : ℂ) := Complex.ext rfl hwim
      rw [hweq] at hK
      have hzeq : z = (⟨z.re, z.im⟩ : ℂ) := Complex.ext rfl rfl
      exact hzK (hzeq ▸ hK_horiz_mono
        (by rw [abs_of_nonneg hre0, abs_of_nonneg (by linarith)]; exact hwre) hK)
  · push Not at hre0
    refine ⟨⟨-B, z.im⟩, ?_, joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
    · have habs : |(-B)| ≤ ‖(⟨-B, z.im⟩ : ℂ)‖ := Complex.abs_re_le_norm ⟨-B, z.im⟩
      dsimp only [B] at habs ⊢
      rw [abs_neg, abs_of_pos (by linarith)] at habs
      linarith
    · have hz_ge_negB : -B ≤ z.re := by
        have habs := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp hzR')
        dsimp only [B]
        linarith [(abs_le.mp habs).1]
      obtain ⟨_, hwre, hwim⟩ := mem_segment_horiz_left hz_ge_negB hw
      have hweq : w = (⟨w.re, z.im⟩ : ℂ) := Complex.ext rfl hwim
      rw [hweq] at hK
      have hzeq : z = (⟨z.re, z.im⟩ : ℂ) := Complex.ext rfl rfl
      exact hzK (hzeq ▸ hK_horiz_mono
        (by rw [abs_of_neg hre0, abs_of_neg (by linarith)]; linarith) hK)

private lemma singh_collar_disjoint (n : ℕ) :
    Disjoint (interior singhCarlemanSet)
      {z : ℂ | 4 * (n : ℝ) + 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4 * (n : ℝ) + 7 / 2} := by
  rw [Set.disjoint_left]
  intro z hz_int ⟨hlo, hhi⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz_int
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hz_int
  -- Step 1: Every point of `singhCarlemanSet` in the open collar has zero real part.
  have hre0_open : ∀ w ∈ ball z ρ, 4 * (n : ℝ) + 3 < ‖w‖ → ‖w‖ < 4 * (n : ℝ) + 7 / 2 →
      w.re = 0 := by
    intro w hw hlo_w hhi_w
    have hw_mem := hρ_sub hw
    simp only [singhCarlemanSet, mem_union, mem_iUnion, exists_prop] at hw_mem
    rcases hw_mem with hwG0 | ⟨k, hk1, hwk⟩
    · have := mem_closedBall_zero_iff.mp hwG0
      exfalso; linarith [Nat.cast_nonneg (α := ℝ) n]
    · rcases le_or_gt k n with hkn | hgt
      · have hhi_k := (singhShell_norm_bounds hk1 hwk).2
        have hkn' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
        exfalso; linarith
      · rcases Nat.eq_or_lt_of_le hgt with rfl | hgt2
        · rcases hwk with ((hwG | hwB) | hwL) | hwM
          · have h1 := (singhG_norm_bounds hk1 hwG).1; push_cast at h1; exfalso; linarith
          · have h1 := (singhB_norm_bounds hk1 hwB).1; push_cast at h1; exfalso; linarith
          · exact hwL.1
          · exact hwM.1
        · have hlo_k := (singhShell_norm_bounds hk1 hwk).1
          have hkn2 : (n + 2 : ℝ) ≤ (k : ℝ) := by
            have : n + 2 ≤ k := by omega
            exact_mod_cast this
          exfalso; linarith
  -- Step 2: Perturb `z` radially into the open collar to obtain `w₁ ∈ ball z ρ` with `w₁.re = 0`.
  have hz_pos : 0 < ‖z‖ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let δ : ℝ := min (ρ / 4) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_ρ : δ < ρ / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hδ_lt_eighth : δ ≤ 1 / 8 := min_le_right _ _
  let u : ℂ := (‖z‖⁻¹ : ℝ) * z
  have hu1 : ‖u‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
      inv_mul_cancel₀ hz_pos.ne']
  let w₁ : ℂ := if ‖z‖ < 4 * (n : ℝ) + 13 / 4 then z + (δ : ℝ) * u else z - (δ : ℝ) * u
  have hw₁_dist : ‖w₁ - z‖ = δ := by
    dsimp only [w₁]
    split_ifs
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδ_pos, hu1, mul_one]
    · rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδ_pos, hu1, mul_one]
  have hw₁_norm : ‖w₁‖ = if ‖z‖ < 4 * (n : ℝ) + 13 / 4 then ‖z‖ + δ else ‖z‖ - δ := by
    dsimp only [w₁, u]
    split_ifs
    · have hrew : z + (δ : ℝ) * ((‖z‖⁻¹ : ℝ) * z) = ((1 + δ * ‖z‖⁻¹ : ℝ) : ℂ) * z := by
        push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp [hz_pos.ne']
    · have hrew : z - (δ : ℝ) * ((‖z‖⁻¹ : ℝ) * z) = ((1 - δ * ‖z‖⁻¹ : ℝ) : ℂ) * z := by
        push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real]
      have hpos : 0 < 1 - δ * ‖z‖⁻¹ := by
        rw [sub_pos, mul_inv_lt_iff₀ hz_pos, one_mul]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      field_simp [hz_pos.ne']
  have hw₁_lo : 4 * (n : ℝ) + 3 < ‖w₁‖ := by rw [hw₁_norm]; split_ifs with hlt <;> linarith
  have hw₁_hi : ‖w₁‖ < 4 * (n : ℝ) + 7 / 2 := by rw [hw₁_norm]; split_ifs with hlt <;> linarith
  have hw₁_ball : w₁ ∈ ball z ρ := by rw [mem_ball, dist_eq_norm]; linarith
  have hw₁_re : w₁.re = 0 := hre0_open w₁ hw₁_ball hw₁_lo hw₁_hi
  -- Step 3: Shift `w₁` horizontally by `η / 2 > 0` inside `ball z ρ` and the open collar.
  let η : ℝ := min (ρ - δ) (min (‖w₁‖ - (4 * (n : ℝ) + 3)) ((4 * (n : ℝ) + 7 / 2) - ‖w₁‖))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (sub_pos.mpr hw₁_lo) (sub_pos.mpr hw₁_hi))
  let w₂ : ℂ := w₁ + ((η / 2 : ℝ) : ℂ)
  have hw₂_dist : ‖w₂ - w₁‖ = η / 2 := by
    dsimp only [w₂]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη_pos)]
  have hw₂_ball : w₂ ∈ ball z ρ := by
    rw [mem_ball, dist_eq_norm]
    calc ‖w₂ - z‖ = ‖(w₂ - w₁) + (w₁ - z)‖ := by ring_nf
      _ ≤ ‖w₂ - w₁‖ + ‖w₁ - z‖ := norm_add_le _ _
      _ = η / 2 + δ := by rw [hw₂_dist, hw₁_dist]
      _ < η + δ := by linarith
      _ ≤ (ρ - δ) + δ := by
          have hle := min_le_left (ρ - δ)
            (min (‖w₁‖ - (4 * (n : ℝ) + 3)) ((4 * (n : ℝ) + 7 / 2) - ‖w₁‖))
          linarith
      _ = ρ := sub_add_cancel _ _
  have hw₂_lo : 4 * (n : ℝ) + 3 < ‖w₂‖ := by
    have h1 := norm_sub_norm_le w₁ w₂
    rw [norm_sub_rev w₁ w₂] at h1
    have hη_le : η ≤ ‖w₁‖ - (4 * (n : ℝ) + 3) := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hw₂_hi : ‖w₂‖ < 4 * (n : ℝ) + 7 / 2 := by
    have h1 : ‖w₂‖ ≤ ‖w₁‖ + ‖w₂ - w₁‖ := by
      calc ‖w₂‖ = ‖w₁ + (w₂ - w₁)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have hη_le : η ≤ (4 * (n : ℝ) + 7 / 2) - ‖w₁‖ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hw₂_re : w₂.re = 0 := hre0_open w₂ hw₂_ball hw₂_lo hw₂_hi
  simp only [w₂, add_re, hw₁_re, ofReal_re, zero_add] at hw₂_re
  linarith

/-- **Singh's Carleman set is a Carleman set**
(`Complex.IsCarlemanSet PaperLib.Complex.singhCarlemanSet`). -/
theorem isCarlemanSet_singhCarlemanSet : IsCarlemanSet singhCarlemanSet := by
  let B : ℕ → Set ℂ
    | 0 => singhCarlemanSet ∩ closedBall (0 : ℂ) 3
    | m + 1 => closedBall (0 : ℂ) (4 * (m : ℝ) + 3)
  let K : ℕ → Set ℂ
    | 0 => singhCarlemanSet ∩ closedBall (0 : ℂ) 3
    | m + 1 => B m ∪ (singhCarlemanSet ∩ closedBall (0 : ℂ) (4 * (m : ℝ) + 3))
  refine isCarlemanSet_of_compact_exhaustion isClosed_singhCarlemanSet K B
    ?_ ?_ inter_subset_left ?_ ?_ ?_ ?_
  -- Step 1: Compactness of each exhaustion stage `K n`.
  · rintro (_ | _ | m)
    · exact (isCompact_closedBall 0 3).inter_left isClosed_singhCarlemanSet
    · exact ((isCompact_closedBall 0 3).inter_left isClosed_singhCarlemanSet).union
        ((isCompact_closedBall 0 _).inter_left isClosed_singhCarlemanSet)
    · exact (isCompact_closedBall 0 _).union
        ((isCompact_closedBall 0 _).inter_left isClosed_singhCarlemanSet)
  -- Step 2: Connectedness of `(K n)ᶜ`.
  · rintro (_ | m)
    · have heq : K 0 = closedBall (0 : ℂ) 3 := by
        ext z
        simp only [K, singhCarlemanSet, singhG0, mem_inter_iff, mem_union, mem_iUnion,
          exists_prop, mem_closedBall_zero_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
      rw [heq]
      exact isConnected_compl_closedBall_zero (by norm_num)
    · cases m with
      | zero =>
        have heq : K 1 = closedBall (0 : ℂ) 3 := by
          ext z
          simp only [K, B, singhCarlemanSet, singhG0, mem_union, mem_inter_iff, mem_iUnion,
            exists_prop, mem_closedBall_zero_iff]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h1 ↦ by simpa using h1.2),
            fun h ↦ Or.inl ⟨Or.inl h, h⟩⟩
        rw [heq]
        exact isConnected_compl_closedBall_zero (by norm_num)
      | succ k =>
        exact singhShell_isConnected_compl (by positivity) (by push_cast; linarith)
  -- Step 3: Inclusion and growth of the exhaustion balls `B n`.
  · intro n; dsimp only [K]; exact subset_union_left
  · rintro (_ | m)
    · dsimp only [B]; exact inter_subset_right.trans (closedBall_subset_closedBall (by norm_num))
    · exact closedBall_subset_closedBall (by push_cast; linarith)
  · rintro (_ | m) z hz
    · simp only [Nat.cast_zero, closedBall_zero, mem_singleton_iff] at hz; subst hz
      exact ⟨Or.inl (by simp [singhG0, mem_closedBall]), by simp [mem_closedBall]⟩
    · exact closedBall_subset_closedBall (by push_cast; linarith) hz
  -- Step 4: Radial collar gluing from `B n` to `K (n + 1)`.
  · intro g hgc hgd ε hεc hε n P hP
    cases n with
    | zero =>
      have hP_ball : ∀ z ∈ singhCarlemanSet ∩ closedBall (0 : ℂ) 3, ‖g z - P.eval z‖ < ε z :=
        fun z hz ↦ hP z ⟨hz.1, hz⟩
      have hcol0 : Disjoint (interior singhCarlemanSet)
          {z : ℂ | 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 + 1 / 2} := by
        convert singh_collar_disjoint 0 using 2
        ext z
        simp only [Nat.cast_zero, mul_zero, zero_add]
        norm_num
      obtain ⟨f, hfc, hfd, hfeq, hfapprox⟩ :=
        exists_continuousOn_differentiableOn_radialGlue isClosed_singhCarlemanSet
          (R := 3) (R₁ := 3 + 1 / 2) (R' := 4 * (0 : ℝ) + 3) (by norm_num) (by linarith)
          hcol0 hgc hgd hεc hε P hP_ball
      have hsub : K 1 ⊆ closedBall (0 : ℂ) 3 ∪
          (singhCarlemanSet ∩ closedBall (0 : ℂ) (4 * (0 : ℝ) + 3)) := by
        intro z hz; dsimp only [K, B] at hz
        rcases hz with hz0 | hz1
        · exact Or.inl hz0.2
        · exact Or.inr ⟨hz1.1, by simpa using hz1.2⟩
      exact ⟨f, hfc.mono hsub, hfd.mono (interior_mono hsub),
        fun z hz ↦ hfeq hz.2, fun z hz ↦ hfapprox z ⟨hz.1, hsub hz.2⟩⟩
    | succ m =>
      have hP_ball : ∀ z ∈ singhCarlemanSet ∩ closedBall (0 : ℂ) (4 * (m : ℝ) + 3),
          ‖g z - P.eval z‖ < ε z :=
        fun z ⟨hzF, hzB⟩ ↦ hP z ⟨hzF, Or.inr ⟨hzF, hzB⟩⟩
      dsimp only [K, B]
      exact exists_continuousOn_differentiableOn_radialGlue isClosed_singhCarlemanSet
        (R := 4 * (m : ℝ) + 3) (R₁ := 4 * (m : ℝ) + 7 / 2)
        (R' := 4 * ((m + 1 : ℕ) : ℝ) + 3)
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
        (singh_collar_disjoint m) hgc hgd hεc hε P hP_ball

/-! ### Gaier's Carleman Set -/

/-- The unclosed topologist's sine curve joined to a horizontal open ray in the open right
half-plane. -/
def gaierRawSet : Set ℂ :=
  {z : ℂ | 0 < z.re ∧
    ((∃ x : ℝ, 1 < x ∧ z = ⟨1 / x, Real.sin x⟩) ∨
     (∃ r : ℝ, 1 < r ∧ z = ⟨r, Real.sin 1⟩))}

/-- Membership characterization for `PaperLib.Complex.gaierRawSet`. -/
theorem mem_gaierRawSet_iff (z : ℂ) :
    z ∈ gaierRawSet ↔ 0 < z.re ∧
      ((∃ x : ℝ, 1 < x ∧ z = ⟨1 / x, Real.sin x⟩) ∨
       (∃ r : ℝ, 1 < r ∧ z = ⟨r, Real.sin 1⟩)) := by rfl

/-- Every point of `PaperLib.Complex.gaierRawSet` has strictly positive real part. -/
theorem re_pos_of_mem_gaierRawSet {z : ℂ} (hz : z ∈ gaierRawSet) : 0 < z.re := hz.1

/-- The origin does not belong to `PaperLib.Complex.gaierRawSet`. -/
@[simp] theorem zero_not_mem_gaierRawSet : (0 : ℂ) ∉ gaierRawSet :=
  fun h ↦ lt_irrefl (0 : ℝ) h.1

/-- **Gaier's Carleman set**: the closure of `PaperLib.Complex.gaierRawSet`, obtained by adjoining
the limit segment `{0} × [-1, 1]` on the imaginary axis and the junction point `1 + i sin 1`.
It is an unbounded, connected, non-locally-connected Carleman set with empty interior. -/
def gaierCarlemanSet : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧
    ((z.re = 0 ∧ z.im ∈ Icc (-1 : ℝ) 1) ∨
     (∃ x : ℝ, 1 ≤ x ∧ z = ⟨1 / x, Real.sin x⟩) ∨
     (∃ r : ℝ, 1 ≤ r ∧ z = ⟨r, Real.sin 1⟩))}

/-- Membership characterization for `PaperLib.Complex.gaierCarlemanSet`. -/
theorem mem_gaierCarlemanSet_iff (z : ℂ) :
    z ∈ gaierCarlemanSet ↔ 0 ≤ z.re ∧
      ((z.re = 0 ∧ z.im ∈ Icc (-1 : ℝ) 1) ∨
       (∃ x : ℝ, 1 ≤ x ∧ z = ⟨1 / x, Real.sin x⟩) ∨
       (∃ r : ℝ, 1 ≤ r ∧ z = ⟨r, Real.sin 1⟩)) := by rfl

/-- Every point of `PaperLib.Complex.gaierCarlemanSet` has nonnegative real part. -/
theorem re_nonneg_of_mem_gaierCarlemanSet {z : ℂ} (hz : z ∈ gaierCarlemanSet) : 0 ≤ z.re := hz.1

/-- The origin belongs to `PaperLib.Complex.gaierCarlemanSet`. -/
@[simp] theorem zero_mem_gaierCarlemanSet : (0 : ℂ) ∈ gaierCarlemanSet :=
  ⟨le_rfl, Or.inl ⟨rfl, by simp⟩⟩

/-- Every point of `PaperLib.Complex.gaierCarlemanSet` has imaginary part in `[-1, 1]`. -/
theorem im_mem_Icc_of_mem_gaierCarlemanSet {z : ℂ} (hz : z ∈ gaierCarlemanSet) :
    z.im ∈ Icc (-1 : ℝ) 1 := by
  rcases hz with ⟨_, ⟨_, him⟩ | ⟨x, _, rfl⟩ | ⟨r, _, rfl⟩⟩
  · exact him
  · exact ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩
  · exact ⟨Real.neg_one_le_sin 1, Real.sin_le_one 1⟩

/-- `PaperLib.Complex.gaierRawSet` is not closed in `ℂ` (`0` lies in its closure along
`zₙ = 1 / ((n + 1) * π) + i * sin ((n + 1) * π) = 1 / ((n + 1) * π)`, whereas `Re(0) = 0`). -/
theorem not_isClosed_gaierRawSet : ¬ IsClosed gaierRawSet := by
  intro hclosed
  let u : ℕ → ℂ := fun n ↦ ((1 / (((n + 1 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ)
  have hu_mem : ∀ n : ℕ, u n ∈ gaierRawSet := by
    intro n
    let x : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    have hx1 : 1 < x := by dsimp only [x]; nlinarith
    have hx_pos : 0 < x := by linarith
    refine ⟨by dsimp only [u]; exact one_div_pos.mpr hx_pos, Or.inl ⟨x, hx1, ?_⟩⟩
    have hsin : Real.sin x = 0 := Real.sin_nat_mul_pi (n + 1)
    exact Complex.ext rfl (by simp [u, hsin])
  have hu_tendsto : Tendsto u atTop (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Real.pi) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const Real.pi_pos
    have h2 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) * Real.pi)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1
    have h3 : Tendsto u atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp h2
    rwa [Complex.ofReal_zero] at h3
  have h0_cl : (0 : ℂ) ∈ closure gaierRawSet :=
    mem_closure_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)
  rw [hclosed.closure_eq] at h0_cl
  exact lt_irrefl (0 : ℝ) h0_cl.1

/-- `PaperLib.Complex.gaierRawSet` is not a Carleman set, as it fails to be closed in `ℂ`. -/
theorem not_isCarlemanSet_gaierRawSet : ¬ IsCarlemanSet gaierRawSet :=
  fun h ↦ not_isClosed_gaierRawSet h.isClosed

private lemma gaierCarlemanSet_im_eq_of_re_pos {z : ℂ} (hz : z ∈ gaierCarlemanSet)
    (hre : 0 < z.re) :
    z.im = if z.re ≤ 1 then Real.sin (1 / z.re) else Real.sin 1 := by
  rcases hz with ⟨_, ⟨hre0, _⟩ | ⟨x, hx1, rfl⟩ | ⟨r, hr1, rfl⟩⟩
  · linarith
  · simp only at hre ⊢
    have hle1 : 1 / x ≤ 1 := div_le_one_of_le₀ hx1 (by linarith)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hle1).elim), one_div_one_div]
  · simp only at hre ⊢
    split_ifs with hr_le1
    · have hr_eq : r = 1 := le_antisymm hr_le1 hr1
      subst hr_eq; norm_num
    · rfl

private lemma gaierCarlemanSet_norm_le_two_of_re_le_one {z : ℂ} (hz : z ∈ gaierCarlemanSet)
    (hre : z.re ≤ 1) : z ∈ closedBall (0 : ℂ) 2 := by
  rw [mem_closedBall_zero_iff, norm_le_iff_re_im (by norm_num)]
  have hre0 : 0 ≤ z.re := hz.1
  have him := im_mem_Icc_of_mem_gaierCarlemanSet hz
  nlinarith [him.1, him.2]

/-- Gaier's Carleman set `PaperLib.Complex.gaierCarlemanSet` is closed in `ℂ`. -/
theorem isClosed_gaierCarlemanSet : IsClosed gaierCarlemanSet := by
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun z hz ↦ ?_) subset_closure
  rw [mem_closure_iff_seq_limit] at hz
  obtain ⟨u, hu_mem, hu_tendsto⟩ := hz
  have hre_tendsto : Tendsto (fun n ↦ (u n).re) atTop (𝓝 z.re) :=
    (Complex.continuous_re.tendsto z).comp hu_tendsto
  have him_tendsto : Tendsto (fun n ↦ (u n).im) atTop (𝓝 z.im) :=
    (Complex.continuous_im.tendsto z).comp hu_tendsto
  have hre_nonneg : 0 ≤ z.re := ge_of_tendsto' hre_tendsto fun n ↦ (hu_mem n).1
  have him_Icc : z.im ∈ Icc (-1 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto him_tendsto (Eventually.of_forall fun n ↦
      im_mem_Icc_of_mem_gaierCarlemanSet (hu_mem n))
  -- Step 1: Limit point on the imaginary axis `z.re = 0`.
  rcases eq_or_lt_of_le hre_nonneg with hre0 | hre_pos
  · exact ⟨hre_nonneg, Or.inl ⟨hre0.symm, him_Icc⟩⟩
  -- Step 2: Limit point in the strip `0 < z.re < 1`.
  · by_cases hlt1 : z.re < 1
    · have hev : ∀ᶠ n in atTop, 0 < (u n).re ∧ (u n).re ≤ 1 := by
        filter_upwards [hre_tendsto.eventually (Ioi_mem_nhds hre_pos),
          hre_tendsto.eventually (Iio_mem_nhds hlt1)] with n hn1 hn2 using ⟨hn1, hn2.le⟩
      have him_sin :
          Tendsto (fun n ↦ Real.sin (1 / (u n).re)) atTop (𝓝 (Real.sin (1 / z.re))) :=
        (Real.continuous_sin.tendsto _).comp (tendsto_const_nhds.div hre_tendsto hre_pos.ne')
      have him_eq_ev : (fun n ↦ (u n).im) =ᶠ[atTop] (fun n ↦ Real.sin (1 / (u n).re)) := by
        filter_upwards [hev] with n ⟨hn1, hn2⟩
        rw [gaierCarlemanSet_im_eq_of_re_pos (hu_mem n) hn1,
          ite_eq_left_iff.mpr (fun h ↦ (h hn2).elim)]
      have hzim : z.im = Real.sin (1 / z.re) :=
        tendsto_nhds_unique (him_tendsto.congr' him_eq_ev) him_sin
      exact ⟨hre_nonneg, Or.inr (Or.inl ⟨1 / z.re, one_le_one_div hre_pos hlt1.le,
        Complex.ext (by simp) hzim⟩)⟩
    -- Step 3: Limit point at the junction `z.re = 1` or on the open ray `z.re > 1`.
    · push Not at hlt1
      rcases eq_or_lt_of_le hlt1 with hre1 | hgt1
      · have hev_pos : ∀ᶠ n in atTop, 0 < (u n).re :=
          hre_tendsto.eventually (Ioi_mem_nhds (by linarith))
        have hdiff_tendsto : Tendsto (fun n ↦ |(u n).im - Real.sin 1|) atTop
            (𝓝 |z.im - Real.sin 1|) :=
          (him_tendsto.sub tendsto_const_nhds).norm
        have hbound_tendsto : Tendsto (fun n ↦ |Real.sin (1 / (u n).re) - Real.sin 1|) atTop
            (𝓝 |Real.sin (1 / z.re) - Real.sin 1|) :=
          (((Real.continuous_sin.tendsto _).comp
            (tendsto_const_nhds.div hre_tendsto (by linarith))).sub tendsto_const_nhds).norm
        have hle_ev : ∀ᶠ n in atTop,
            |(u n).im - Real.sin 1| ≤ |Real.sin (1 / (u n).re) - Real.sin 1| := by
          filter_upwards [hev_pos] with n hn_pos
          rw [gaierCarlemanSet_im_eq_of_re_pos (hu_mem n) hn_pos]
          split_ifs
          · exact le_rfl
          · simp [abs_nonneg]
        have hle_lim : |z.im - Real.sin 1| ≤ |Real.sin (1 / z.re) - Real.sin 1| :=
          le_of_tendsto_of_tendsto hdiff_tendsto hbound_tendsto hle_ev
        rw [← hre1, div_one, sub_self, abs_zero] at hle_lim
        have hzim : z.im = Real.sin 1 := sub_eq_zero.mp (abs_nonpos_iff.mp hle_lim)
        exact ⟨hre_nonneg, Or.inr (Or.inr ⟨1, le_rfl, Complex.ext (by simp [← hre1]) hzim⟩)⟩
      · have hev : ∀ᶠ n in atTop, 1 < (u n).re := hre_tendsto.eventually (Ioi_mem_nhds hgt1)
        have him_eq_ev : (fun n ↦ (u n).im) =ᶠ[atTop] (fun _ ↦ Real.sin 1) := by
          filter_upwards [hev] with n hn1
          rw [gaierCarlemanSet_im_eq_of_re_pos (hu_mem n) (by linarith),
            ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr h hn1).elim)]
        have hzim : z.im = Real.sin 1 :=
          tendsto_nhds_unique (him_tendsto.congr' him_eq_ev) tendsto_const_nhds
        exact ⟨hre_nonneg, Or.inr (Or.inr ⟨z.re, hgt1.le, Complex.ext rfl hzim⟩)⟩

/-- The complement of `gaierCarlemanSet ∩ closedBall (0 : ℂ) R` is connected for `0 ≤ R`. -/
@[simp] theorem interior_gaierCarlemanSet : interior gaierCarlemanSet = ∅ := by
  ext z
  simp only [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff, mem_empty_iff_false, iff_false,
    not_exists, not_and]
  intro r hr hsub
  by_cases hz : z ∈ gaierCarlemanSet
  · by_cases hre0 : z.re = 0
    · let w : ℂ := z - ((r / 2 : ℝ) : ℂ)
      have hw_ball : w ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      have hw_re : w.re = -(r / 2) := by simp [w, hre0]
      linarith [(hsub hw_ball).1]
    · have hre_pos : 0 < z.re := lt_of_le_of_ne hz.1 (Ne.symm hre0)
      let w : ℂ := z + ((r / 2 : ℝ) : ℂ) * Complex.I
      have hw_ball : w ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (half_pos hr), Complex.norm_I, mul_one]
        exact half_lt_self hr
      have hw_mem : w ∈ gaierCarlemanSet := hsub hw_ball
      have hw_re : w.re = z.re := by simp [w]
      have hw_im : w.im = z.im + r / 2 := by simp [w]
      have h1 := gaierCarlemanSet_im_eq_of_re_pos hz hre_pos
      have h2 := gaierCarlemanSet_im_eq_of_re_pos hw_mem (hw_re ▸ hre_pos)
      rw [hw_re, hw_im] at h2
      linarith
  · exact hz (hsub (mem_ball_self hr))

private lemma gaier_inter_closedBall_isConnected_compl {R : ℝ} (hR : 0 ≤ R) :
    IsConnected (gaierCarlemanSet ∩ closedBall (0 : ℂ) R)ᶜ := by
  refine isConnected_compl_of_joinedIn_outer hR inter_subset_right
    fun z ⟨hz, hzBall⟩ ↦ ?_
  have habs_gt : ∀ (w : ℂ), R + 1 ≤ |w.im| → R < ‖w‖ := fun w h ↦
    lt_of_lt_of_le (by linarith) (h.trans (Complex.abs_im_le_norm w))
  have him_bounds : -R ≤ z.im ∧ z.im ≤ R :=
    abs_le.mp ((Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.mp hzBall))
  have hp_up : R + 1 ≤ |(⟨z.re, R + 1⟩ : ℂ).im| := by
    dsimp only; rw [abs_of_pos (by linarith)]
  have hp_dn : R + 1 ≤ |(⟨z.re, -(R + 1)⟩ : ℂ).im| := by
    dsimp only; rw [abs_neg, abs_of_pos (by linarith)]
  -- Step 1: Left half-plane `z.re < 0` escapes vertically upward.
  by_cases hre_lt0 : z.re < 0
  · refine ⟨⟨z.re, R + 1⟩, habs_gt _ hp_up,
      joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
    obtain ⟨hwre, _, _⟩ := mem_segment_vert_up (by linarith [him_bounds.2]) hw
    linarith [hK.1.1]
  · push Not at hre_lt0
    rcases eq_or_lt_of_le hre_lt0 with hre0 | hre_pos
    -- Step 2: Imaginary axis `z.re = 0` outside `[-1, 1]` escapes vertically away from `[-1, 1]`.
    · have him_not : z.im ∉ Icc (-1 : ℝ) 1 := fun him ↦
        hz ⟨⟨hre_lt0, Or.inl ⟨hre0.symm, him⟩⟩, hzBall⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at him_not
      rcases him_not with him_lt | him_gt
      · refine ⟨⟨z.re, -(R + 1)⟩, habs_gt _ hp_dn,
          joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
        obtain ⟨_, _, hwim⟩ := mem_segment_vert_down (by linarith [him_bounds.1]) hw
        linarith [(im_mem_Icc_of_mem_gaierCarlemanSet hK.1).1]
      · refine ⟨⟨z.re, R + 1⟩, habs_gt _ hp_up,
          joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
        obtain ⟨_, hwim, _⟩ := mem_segment_vert_up (by linarith [him_bounds.2]) hw
        linarith [(im_mem_Icc_of_mem_gaierCarlemanSet hK.1).2]
    -- Step 3: Right half-plane `z.re > 0` escapes vertically away from the graph height `ystar`.
    · let ystar : ℝ := if z.re ≤ 1 then Real.sin (1 / z.re) else Real.sin 1
      have hystar_ne : z.im ≠ ystar := by
        intro heq; apply hz; refine ⟨?_, hzBall⟩
        dsimp only [ystar] at heq
        split_ifs at heq with hle1
        · exact ⟨hre_pos.le, Or.inr (Or.inl ⟨1 / z.re, one_le_one_div hre_pos hle1,
            Complex.ext (by simp) heq⟩)⟩
        · push Not at hle1
          exact ⟨hre_pos.le, Or.inr (Or.inr ⟨z.re, hle1.le, Complex.ext rfl heq⟩)⟩
      rcases lt_or_gt_of_ne hystar_ne with him_lt | him_gt
      · refine ⟨⟨z.re, -(R + 1)⟩, habs_gt _ hp_dn,
          joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
        obtain ⟨hwre, _, hwim⟩ := mem_segment_vert_down (by linarith [him_bounds.1]) hw
        have hKim := gaierCarlemanSet_im_eq_of_re_pos hK.1 (hwre ▸ hre_pos)
        rw [hwre] at hKim; dsimp only [ystar] at him_lt; linarith
      · refine ⟨⟨z.re, R + 1⟩, habs_gt _ hp_up,
          joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
        obtain ⟨hwre, hwim, _⟩ := mem_segment_vert_up (by linarith [him_bounds.2]) hw
        have hKim := gaierCarlemanSet_im_eq_of_re_pos hK.1 (hwre ▸ hre_pos)
        rw [hwre] at hKim; dsimp only [ystar] at him_gt; linarith

private lemma gaierExhaustion_succ_isConnected_compl (m : ℕ) :
    IsConnected (closedBall (0 : ℂ) ((m + 2 : ℕ) : ℝ) ∪
      (gaierCarlemanSet ∩ closedBall (0 : ℂ) ((m + 3 : ℕ) : ℝ)))ᶜ := by
  let R : ℝ := ((m + 2 : ℕ) : ℝ)
  let R' : ℝ := ((m + 3 : ℕ) : ℝ)
  let K := closedBall (0 : ℂ) R ∪ (gaierCarlemanSet ∩ closedBall (0 : ℂ) R')
  have hR_ge2 : (2 : ℝ) ≤ R := by dsimp only [R]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hR'_nonneg : 0 ≤ R' := by dsimp only [R']; positivity
  have hK_sub : K ⊆ closedBall (0 : ℂ) R' := by
    intro w hw
    rcases hw with hwB | hwF
    · exact closedBall_subset_closedBall (by dsimp only [R, R']; push_cast; linarith) hwB
    · exact hwF.2
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hsin1_le1 : Real.sin 1 ≤ 1 := Real.sin_le_one 1
  refine isConnected_compl_of_joinedIn_outer hR'_nonneg hK_sub fun z ⟨hzK, hzR'⟩ ↦ ?_
  have hnorm_le : ‖z‖ ≤ R' := mem_closedBall_zero_iff.mp hzR'
  have hz_not_ball : z ∉ closedBall (0 : ℂ) R := fun hB ↦ hzK (Or.inl hB)
  have hR_lt_z : R < ‖z‖ := not_le.mp (fun h ↦ hz_not_ball (mem_closedBall_zero_iff.mpr h))
  have him_bounds : -R' ≤ z.im ∧ z.im ≤ R' :=
    abs_le.mp ((Complex.abs_im_le_norm z).trans hnorm_le)
  have hre_bounds : -R' ≤ z.re ∧ z.re ≤ R' :=
    abs_le.mp ((Complex.abs_re_le_norm z).trans hnorm_le)
  have hnot_ball : ∀ {w : ℂ}, R < ‖w‖ → w ∉ closedBall (0 : ℂ) R := fun hlt hB ↦
    not_lt.mpr (mem_closedBall_zero_iff.mp hB) hlt
  have hnot_gaier : ∀ {w : ℂ}, R < ‖w‖ → w.im ≠ Real.sin 1 → w ∉ gaierCarlemanSet := by
    intro w hwnorm hwim hKF
    have hw_re_gt1 : 1 < w.re := by
      by_contra hle1; push Not at hle1
      exact hnot_ball hwnorm
        (closedBall_subset_closedBall hR_ge2 (gaierCarlemanSet_norm_le_two_of_re_le_one hKF hle1))
    have heq := gaierCarlemanSet_im_eq_of_re_pos hKF (by linarith)
    rw [ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr h hw_re_gt1).elim)] at heq
    exact hwim heq
  let B : ℝ := R' + 1
  -- Step 1: Escape vertically upward when `z.im > sin 1`.
  by_cases him_gt : Real.sin 1 < z.im
  · refine ⟨⟨z.re, B⟩, ?_, joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
    · have habs : |B| ≤ ‖(⟨z.re, B⟩ : ℂ)‖ := Complex.abs_im_le_norm ⟨z.re, B⟩
      dsimp only [B] at habs ⊢; rw [abs_of_pos (by linarith)] at habs; linarith
    · obtain ⟨hwre, hwim, _⟩ := mem_segment_vert_up (by dsimp only [B]; linarith [him_bounds.2]) hw
      have hwnorm : R < ‖w‖ := by rw [norm_gt_iff_re_im (by linarith)] at hR_lt_z ⊢; nlinarith
      rcases hK with hKB | ⟨hKF, _⟩
      · exact hnot_ball hwnorm hKB
      · exact hnot_gaier hwnorm (by linarith) hKF
  · push Not at him_gt
    -- Step 2: Escape vertically downward when `z.im ≤ 0`.
    by_cases him_le0 : z.im ≤ 0
    · refine ⟨⟨z.re, -B⟩, ?_, joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
      · have habs : |(-B)| ≤ ‖(⟨z.re, -B⟩ : ℂ)‖ := Complex.abs_im_le_norm ⟨z.re, -B⟩
        dsimp only [B] at habs ⊢; rw [abs_neg, abs_of_pos (by linarith)] at habs; linarith
      · obtain ⟨hwre, _, hwim⟩ :=
          mem_segment_vert_down (by dsimp only [B]; linarith [him_bounds.1]) hw
        have hwnorm : R < ‖w‖ := by rw [norm_gt_iff_re_im (by linarith)] at hR_lt_z ⊢; nlinarith
        rcases hK with hKB | ⟨hKF, _⟩
        · exact hnot_ball hwnorm hKB
        · exact hnot_gaier hwnorm (by linarith) hKF
    -- Step 3: In the band `0 < z.im ≤ sin 1`, `|z.re| > 1`, so escape horizontally outward.
    · push Not at him_le0
      have hre_sq_gt : 3 < z.re ^ 2 := by
        rw [norm_gt_iff_re_im (by linarith)] at hR_lt_z; nlinarith
      by_cases hre_pos : 0 < z.re
      · have hre_gt1 : 1 < z.re := by by_contra hle1; push Not at hle1; nlinarith
        have him_lt_sin1 : z.im < Real.sin 1 := by
          rcases eq_or_lt_of_le him_gt with heq | hlt
          · exact False.elim (hzK (Or.inr ⟨⟨hre_pos.le, Or.inr (Or.inr ⟨z.re, hre_gt1.le,
              Complex.ext rfl heq⟩)⟩, hzR'⟩))
          · exact hlt
        refine ⟨⟨B, z.im⟩, ?_, joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
        · have habs : |B| ≤ ‖(⟨B, z.im⟩ : ℂ)‖ := Complex.abs_re_le_norm ⟨B, z.im⟩
          dsimp only [B] at habs ⊢; rw [abs_of_pos (by linarith)] at habs; linarith
        · obtain ⟨hwre, _, hwim⟩ :=
            mem_segment_horiz_right (by dsimp only [B]; linarith [hre_bounds.2]) hw
          have hwnorm : R < ‖w‖ := by rw [norm_gt_iff_re_im (by linarith)] at hR_lt_z ⊢; nlinarith
          rcases hK with hKB | ⟨hKF, _⟩
          · exact hnot_ball hwnorm hKB
          · exact hnot_gaier hwnorm (by linarith) hKF
      · push Not at hre_pos
        refine ⟨⟨-B, z.im⟩, ?_, joinedIn_of_segment_subset fun w hw hK ↦ ?_⟩
        · have habs : |(-B)| ≤ ‖(⟨-B, z.im⟩ : ℂ)‖ := Complex.abs_re_le_norm ⟨-B, z.im⟩
          dsimp only [B] at habs ⊢; rw [abs_neg, abs_of_pos (by linarith)] at habs; linarith
        · obtain ⟨_, hwre, hwim⟩ :=
            mem_segment_horiz_left (by dsimp only [B]; linarith [hre_bounds.1]) hw
          have hwnorm : R < ‖w‖ := by rw [norm_gt_iff_re_im (by linarith)] at hR_lt_z ⊢; nlinarith
          rcases hK with hKB | ⟨hKF, _⟩
          · exact hnot_ball hwnorm hKB
          · have hre_lt_neg1 : z.re < -1 := by by_contra hge; push Not at hge; nlinarith
            linarith [hKF.1]

/-- **Gaier's Carleman set is a Carleman set**
(`Complex.IsCarlemanSet PaperLib.Complex.gaierCarlemanSet`). -/
theorem isCarlemanSet_gaierCarlemanSet : IsCarlemanSet gaierCarlemanSet := by
  let B : ℕ → Set ℂ
    | 0 => gaierCarlemanSet ∩ closedBall (0 : ℂ) 2
    | m + 1 => closedBall (0 : ℂ) ((m + 3 : ℕ) : ℝ)
  let K : ℕ → Set ℂ
    | 0 => gaierCarlemanSet ∩ closedBall (0 : ℂ) 2
    | m + 1 => B m ∪ (gaierCarlemanSet ∩ closedBall (0 : ℂ) ((m + 3 : ℕ) : ℝ))
  refine isCarlemanSet_of_compact_exhaustion isClosed_gaierCarlemanSet K B
    ?_ ?_ inter_subset_left ?_ ?_ ?_ ?_
  -- Step 1: Compactness of each exhaustion stage `K n`.
  · rintro (_ | _ | k)
    · exact (isCompact_closedBall 0 2).inter_left isClosed_gaierCarlemanSet
    · exact ((isCompact_closedBall 0 2).inter_left isClosed_gaierCarlemanSet).union
        ((isCompact_closedBall 0 _).inter_left isClosed_gaierCarlemanSet)
    · exact (isCompact_closedBall 0 _).union
        ((isCompact_closedBall 0 _).inter_left isClosed_gaierCarlemanSet)
  -- Step 2: Connectedness of `(K n)ᶜ`.
  · rintro (_ | _ | k)
    · exact gaier_inter_closedBall_isConnected_compl (by norm_num)
    · have hK1 : K 1 = gaierCarlemanSet ∩ closedBall (0 : ℂ) 3 := by
        ext z
        simp only [K, B, mem_union, mem_inter_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, closedBall_subset_closedBall
          (by norm_num) h1.2⟩) id, Or.inr⟩
      rw [hK1]
      exact gaier_inter_closedBall_isConnected_compl (by norm_num)
    · have heq : K (k + 1 + 1) = closedBall (0 : ℂ) ((k + 1 + 2 : ℕ) : ℝ) ∪
          (gaierCarlemanSet ∩ closedBall (0 : ℂ) ((k + 1 + 3 : ℕ) : ℝ)) := by
        dsimp only [K, B]
      rw [heq]
      exact gaierExhaustion_succ_isConnected_compl (k + 1)
  -- Step 3: Inclusion and growth of the exhaustion balls `B n`.
  · intro n; dsimp only [K]; exact subset_union_left
  · rintro (_ | m)
    · exact inter_subset_right.trans (closedBall_subset_closedBall (by norm_num))
    · exact closedBall_subset_closedBall (by push_cast; linarith)
  · rintro (_ | m) z hz
    · simp only [Nat.cast_zero, closedBall_zero, mem_singleton_iff] at hz; subst hz
      exact ⟨⟨le_rfl, Or.inl ⟨rfl, by simp⟩⟩, by simp [mem_closedBall]⟩
    · exact closedBall_subset_closedBall (by push_cast; linarith) hz
  -- Step 4: Radial collar gluing from `B n` to `K (n + 1)` using `interior gaierCarlemanSet = ∅`.
  · intro g hgc hgd ε hεc hε n P hP
    have hcollar : ∀ R : ℝ, Disjoint (interior gaierCarlemanSet)
        {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ R + 1 / 2} := fun R ↦ by
      rw [interior_gaierCarlemanSet]; exact empty_disjoint _
    cases n with
    | zero =>
      have hP_ball : ∀ z ∈ gaierCarlemanSet ∩ closedBall (0 : ℂ) 2, ‖g z - P.eval z‖ < ε z :=
        fun z hz ↦ hP z ⟨hz.1, hz⟩
      obtain ⟨f, hfc, hfd, hfeq_ball, hfapprox⟩ :=
        exists_continuousOn_differentiableOn_radialGlue isClosed_gaierCarlemanSet
          (R := 2) (R₁ := 2 + 1 / 2) (R' := ((0 + 3 : ℕ) : ℝ))
          (by norm_num) (by linarith) (hcollar 2) hgc hgd hεc hε P hP_ball
      have hsub : K 1 ⊆ closedBall (0 : ℂ) 2 ∪
          (gaierCarlemanSet ∩ closedBall (0 : ℂ) ((0 + 3 : ℕ) : ℝ)) := by
        intro z hz; dsimp only [K, B] at hz
        rcases hz with hz0 | hz1
        · exact Or.inl hz0.2
        · exact Or.inr hz1
      exact ⟨f, hfc.mono hsub, hfd.mono (interior_mono hsub),
        fun z hz ↦ hfeq_ball hz.2, fun z hz ↦ hfapprox z ⟨hz.1, hsub hz.2⟩⟩
    | succ m =>
      have hP_ball : ∀ z ∈ gaierCarlemanSet ∩ closedBall (0 : ℂ) ((m + 3 : ℕ) : ℝ),
          ‖g z - P.eval z‖ < ε z :=
        fun z ⟨hzF, hzB⟩ ↦ hP z ⟨hzF, Or.inr ⟨hzF, hzB⟩⟩
      dsimp only [K, B]
      exact exists_continuousOn_differentiableOn_radialGlue isClosed_gaierCarlemanSet
        (R := ((m + 3 : ℕ) : ℝ)) (R₁ := ((m + 3 : ℕ) : ℝ) + 1 / 2)
        (R' := ((m + 1 + 3 : ℕ) : ℝ))
        (by positivity) (by linarith)
        (hcollar _) hgc hgd hεc hε P hP_ball

end PaperLib.Complex
