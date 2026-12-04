/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.Pointwise
public import PaperLib.Analysis.Fourier.Wavelet.Basic

/-!
# Wavelet Leaders and Direct Pointwise Hölder Estimates

Real-line dyadic cubes $\lambda_{j, k} = [k 2^{-j}, (k + 1) 2^{-j})$, triple dyadic cubes
$3\lambda_{j, k} = [(k - 1) 2^{-j}, (k + 2) 2^{-j})$, wavelet leaders $d_{\lambda}$, pointwise
wavelet leaders $d_j(x_0)$, polynomial annihilation of wavelet coefficients, and the direct part of
Jaffard's wavelet leader theorem for bounded pointwise Hölder functions.

## Main declarations

* `PaperLib.MeasureTheory.Wavelet.dyadicCube`, `PaperLib.MeasureTheory.Wavelet.threeDyadicCube`,
  `PaperLib.MeasureTheory.Wavelet.dyadicIndex`: real-line half-open dyadic intervals, threefold
  concentric intervals, and the dyadic index selecting the scale-`j` cube containing `x₀`.
* `PaperLib.MeasureTheory.Wavelet.dyadicCube_subset_threeDyadicCube`,
  `PaperLib.MeasureTheory.Wavelet.le_add_one_of_dyadicCube_subset_threeDyadicCube`,
  `PaperLib.MeasureTheory.Wavelet.threeDyadicCube_subset_of_dyadicCube_subset`: containment, scale
  constraints, and nesting compatibility for dyadic and triple dyadic cubes.
* `PaperLib.MeasureTheory.waveletLeader`, `PaperLib.MeasureTheory.pointwiseWaveletLeader`: wavelet
  leaders over `dyadicCube j' k' ⊆ threeDyadicCube j k`, boundedness, monotonicity, and scale
  antitonicity (`PaperLib.MeasureTheory.pointwiseWaveletLeader_antitone`).
* `PaperLib.MeasureTheory.waveletCoeff_polynomial_eq_zero`: wavelet coefficients of polynomials of
  degree at most `r` vanish for any `r`-smooth orthonormal wavelet basis.
* `PaperLib.MeasureTheory.exists_pointwiseWaveletLeader_le_of_isPointwiseHolderAt`: direct part of
  Jaffard's wavelet leader theorem (`d_j(x₀) ≤ C 2^{-h j}` whenever `f` is bounded,
  `IsPointwiseHolderAt f h x₀`, and `⌊h⌋₊ ≤ r`).
* `PaperLib.MeasureTheory.pointwiseWaveletLeader_const_eq_zero`,
  `PaperLib.MeasureTheory.waveletCoeff_psi_self`,
  `PaperLib.MeasureTheory.one_le_pointwiseWaveletLeader_psi`: zero and nonzero sharpness witnesses.

* `\label{def:wavelet-leader}`: `PaperLib.MeasureTheory.Wavelet.dyadicCube`,
  `PaperLib.MeasureTheory.Wavelet.threeDyadicCube`, `PaperLib.MeasureTheory.Wavelet.dyadicIndex`,
  `PaperLib.MeasureTheory.waveletLeader`, `PaperLib.MeasureTheory.pointwiseWaveletLeader`.
* `\label{lem:wavelet-coeff-polynomial}`: `PaperLib.MeasureTheory.waveletCoeff_polynomial_eq_zero`.
* `\label{thm:wavelet-leader-direct}`:
  `PaperLib.MeasureTheory.exists_pointwiseWaveletLeader_le_of_isPointwiseHolderAt`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped BigOperators

namespace PaperLib.MeasureTheory

noncomputable section

namespace Wavelet

/-! ### 1. Dyadic Cubes and Triple Dyadic Cubes on `ℝ` -/

/-- The real-line half-open dyadic cube $\lambda_{j, k} = [k 2^{-j}, (k + 1) 2^{-j})$ for scale
`j : ℕ` and shift `k : ℤ`. -/
@[expose] def dyadicCube (j : ℕ) (k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) (((k : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ)))

/-- Definitional unfolding of `dyadicCube`. -/
theorem dyadicCube_def (j : ℕ) (k : ℤ) :
    dyadicCube j k =
      Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) (((k : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))) :=
  rfl

@[simp, grind =]
theorem mem_dyadicCube_iff {j : ℕ} {k : ℤ} {x : ℝ} :
    x ∈ dyadicCube j k ↔
      (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ x ∧ x < ((k : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ)) :=
  Iff.rfl

/-- Characterization of `x ∈ dyadicCube j k` in terms of `2 ^ j * x`. -/
theorem mem_dyadicCube_iff_mul {j : ℕ} {k : ℤ} {x : ℝ} :
    x ∈ dyadicCube j k ↔ (k : ℝ) ≤ (2 : ℝ) ^ j * x ∧ (2 : ℝ) ^ j * x < (k : ℝ) + 1 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
  have hz : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [mem_dyadicCube_iff, hz, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀' hpow,
    lt_div_iff₀' hpow]

/-- The left endpoint `k * 2^{-j}` belongs to `dyadicCube j k`. -/
theorem left_mem_dyadicCube (j : ℕ) (k : ℤ) :
    (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ∈ dyadicCube j k := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos zero_lt_two _
  exact ⟨le_rfl, mul_lt_mul_of_pos_right (lt_add_one (k : ℝ)) hpos⟩

/-- Every real-line dyadic cube is nonempty. -/
theorem dyadicCube_nonempty (j : ℕ) (k : ℤ) : (dyadicCube j k).Nonempty :=
  ⟨(k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)), left_mem_dyadicCube j k⟩

/-- Every real-line dyadic cube is Borel measurable. -/
@[measurability]
theorem measurableSet_dyadicCube (j : ℕ) (k : ℤ) : MeasurableSet (dyadicCube j k) :=
  measurableSet_Ico

/-- At scale `0`, `dyadicCube 0 k` is `[k, k + 1)`. -/
@[simp]
theorem dyadicCube_zero (k : ℤ) : dyadicCube 0 k = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
  simp [dyadicCube]

/-- Any two points in `dyadicCube j k` are at distance strictly less than `2 ^ (-j)`. -/
theorem dist_lt_of_mem_dyadicCube {j : ℕ} {k : ℤ} {x y : ℝ}
    (hx : x ∈ dyadicCube j k) (hy : y ∈ dyadicCube j k) :
    |x - y| < (2 : ℝ) ^ (-(j : ℤ)) := by
  rw [mem_dyadicCube_iff] at hx hy
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- Distinct dyadic cubes at the same scale `j` are disjoint iff their indices differ. -/
@[simp]
theorem disjoint_dyadicCube {j : ℕ} {k k' : ℤ} :
    Disjoint (dyadicCube j k) (dyadicCube j k') ↔ k ≠ k' := by
  refine ⟨fun h hk ↦ ?_, fun h ↦ Set.disjoint_left.2 fun x hx hx' ↦ h ?_⟩
  · subst hk
    exact (dyadicCube_nonempty j k).ne_empty (disjoint_self.1 h)
  · rw [mem_dyadicCube_iff_mul] at hx hx'
    have h1 : (k : ℝ) < (k' : ℝ) + 1 := hx.1.trans_lt hx'.2
    have h2 : (k' : ℝ) < (k : ℝ) + 1 := hx'.1.trans_lt hx.2
    have h1' : k < k' + 1 := by exact_mod_cast h1
    have h2' : k' < k + 1 := by exact_mod_cast h2
    omega

/-- The integer index `⌊2^j * x₀⌋` of the scale-`j` dyadic cube containing `x₀`. -/
@[expose] def dyadicIndex (j : ℕ) (x₀ : ℝ) : ℤ := ⌊(2 : ℝ) ^ j * x₀⌋

/-- Definitional unfolding of `dyadicIndex`. -/
theorem dyadicIndex_def (j : ℕ) (x₀ : ℝ) : dyadicIndex j x₀ = ⌊(2 : ℝ) ^ j * x₀⌋ := rfl

@[simp]
theorem dyadicIndex_zero (x₀ : ℝ) : dyadicIndex 0 x₀ = ⌊x₀⌋ := by
  simp [dyadicIndex]

/-- Every point `x₀ : ℝ` lies in the scale-`j` dyadic cube indexed by `dyadicIndex j x₀`. -/
theorem mem_dyadicCube_dyadicIndex (j : ℕ) (x₀ : ℝ) : x₀ ∈ dyadicCube j (dyadicIndex j x₀) := by
  rw [mem_dyadicCube_iff_mul, dyadicIndex_def]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-- `x₀` belongs to `dyadicCube j k` if and only if `k = dyadicIndex j x₀`. -/
theorem mem_dyadicCube_iff_eq_dyadicIndex {j : ℕ} {k : ℤ} {x₀ : ℝ} :
    x₀ ∈ dyadicCube j k ↔ k = dyadicIndex j x₀ := by
  rw [mem_dyadicCube_iff_mul, dyadicIndex_def, ← Int.floor_eq_iff]
  exact eq_comm


/-- The threefold concentric dyadic cube $3\lambda_{j, k} = [(k - 1) 2^{-j}, (k + 2) 2^{-j})$ with
the same center as `dyadicCube j k` and width `3 * 2 ^ (-j)`. -/
@[expose] def threeDyadicCube (j : ℕ) (k : ℤ) : Set ℝ :=
  Set.Ico (((k : ℝ) - 1) * (2 : ℝ) ^ (-(j : ℤ))) (((k : ℝ) + 2) * (2 : ℝ) ^ (-(j : ℤ)))

/-- Definitional unfolding of `threeDyadicCube`. -/
theorem threeDyadicCube_def (j : ℕ) (k : ℤ) :
    threeDyadicCube j k =
      Set.Ico (((k : ℝ) - 1) * (2 : ℝ) ^ (-(j : ℤ))) (((k : ℝ) + 2) * (2 : ℝ) ^ (-(j : ℤ))) :=
  rfl

@[simp, grind =]
theorem mem_threeDyadicCube_iff {j : ℕ} {k : ℤ} {x : ℝ} :
    x ∈ threeDyadicCube j k ↔
      ((k : ℝ) - 1) * (2 : ℝ) ^ (-(j : ℤ)) ≤ x ∧ x < ((k : ℝ) + 2) * (2 : ℝ) ^ (-(j : ℤ)) :=
  Iff.rfl

/-- Characterization of `x ∈ threeDyadicCube j k` in terms of `2 ^ j * x`. -/
theorem mem_threeDyadicCube_iff_mul {j : ℕ} {k : ℤ} {x : ℝ} :
    x ∈ threeDyadicCube j k ↔ (k : ℝ) - 1 ≤ (2 : ℝ) ^ j * x ∧ (2 : ℝ) ^ j * x < (k : ℝ) + 2 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
  have hz : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [mem_threeDyadicCube_iff, hz, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀' hpow,
    lt_div_iff₀' hpow]

/-- Every triple dyadic cube is Borel measurable. -/
@[measurability]
theorem measurableSet_threeDyadicCube (j : ℕ) (k : ℤ) : MeasurableSet (threeDyadicCube j k) :=
  measurableSet_Ico

/-- Every dyadic cube is contained in its threefold enlargement. -/
theorem dyadicCube_subset_threeDyadicCube (j : ℕ) (k : ℤ) :
    dyadicCube j k ⊆ threeDyadicCube j k := by
  intro x hx
  rw [mem_dyadicCube_iff_mul] at hx
  rw [mem_threeDyadicCube_iff_mul]
  exact ⟨by linarith, by linarith⟩

/-- A triple dyadic cube is the union of three adjacent dyadic cubes at the same scale. -/
theorem threeDyadicCube_eq_union (j : ℕ) (k : ℤ) :
    threeDyadicCube j k =
      dyadicCube j (k - 1) ∪ dyadicCube j k ∪ dyadicCube j (k + 1) := by
  ext x
  simp only [mem_union, mem_threeDyadicCube_iff_mul, mem_dyadicCube_iff_mul, Int.cast_sub,
    Int.cast_one, Int.cast_add]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge ((2 : ℝ) ^ j * x) (k : ℝ) with hlt | hge
    · exact Or.inl (Or.inl ⟨h1, by linarith⟩)
    · rcases lt_or_ge ((2 : ℝ) ^ j * x) ((k : ℝ) + 1) with hlt1 | hge1
      · exact Or.inl (Or.inr ⟨hge, hlt1⟩)
      · exact Or.inr ⟨hge1, by linarith⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> constructor <;> linarith

/-- Any two points in `threeDyadicCube j k` are at distance strictly less than `3 * 2 ^ (-j)`. -/
theorem abs_sub_lt_of_mem_threeDyadicCube {j : ℕ} {k : ℤ} {x y : ℝ}
    (hx : x ∈ threeDyadicCube j k) (hy : y ∈ threeDyadicCube j k) :
    |x - y| < 3 * (2 : ℝ) ^ (-(j : ℤ)) := by
  rw [mem_threeDyadicCube_iff] at hx hy
  rw [abs_sub_lt_iff]
  constructor <;> linarith

private lemma ico_subset_ico_iff_of_lt {a b c d : ℝ} (hab : a < b) :
    Set.Ico a b ⊆ Set.Ico c d ↔ c ≤ a ∧ b ≤ d := by
  constructor
  · intro hsub
    refine ⟨(hsub ⟨le_rfl, hab⟩).1, ?_⟩
    by_contra hlt
    push Not at hlt
    have had : a < d := (hsub ⟨le_rfl, hab⟩).2
    exact (lt_self_iff_false d).mp (hsub ⟨had.le, hlt⟩).2
  · rintro ⟨hca, hbd⟩ x hx
    exact ⟨hca.trans hx.1, hx.2.trans_le hbd⟩

/-- Exact endpoint characterization of `dyadicCube j' k' ⊆ dyadicCube j k`. -/
theorem dyadicCube_subset_dyadicCube_iff {j j' : ℕ} {k k' : ℤ} :
    dyadicCube j' k' ⊆ dyadicCube j k ↔
      (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ (k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) ∧
        ((k' : ℝ) + 1) * (2 : ℝ) ^ (-(j' : ℤ)) ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j' : ℤ)) := zpow_pos zero_lt_two _
  have hab : (k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) < ((k' : ℝ) + 1) * (2 : ℝ) ^ (-(j' : ℤ)) :=
    mul_lt_mul_of_pos_right (lt_add_one _) hpos
  exact ico_subset_ico_iff_of_lt hab

/-- Inclusion `dyadicCube j' k' ⊆ dyadicCube j k` forces `j ≤ j'`. -/
theorem le_of_dyadicCube_subset_dyadicCube {j j' : ℕ} {k k' : ℤ}
    (hsub : dyadicCube j' k' ⊆ dyadicCube j k) : j ≤ j' := by
  rw [dyadicCube_subset_dyadicCube_iff] at hsub
  have hlen : (2 : ℝ) ^ (-(j' : ℤ)) ≤ (2 : ℝ) ^ (-(j : ℤ)) := by linarith [hsub.1, hsub.2]
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    inv_le_inv₀ (pow_pos zero_lt_two j') (pow_pos zero_lt_two j)] at hlen
  have hnat : 2 ^ j ≤ 2 ^ j' := by exact_mod_cast hlen
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hnat

private lemma zpow_neg_mul_two_pow {j j' : ℕ} (hjj' : j ≤ j') :
    (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ j' = (2 : ℝ) ^ (j' - j) := by
  have h2jpos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
  rw [zpow_neg, zpow_natCast, show (2 : ℝ) ^ j' = (2 : ℝ) ^ (j' - j) * (2 : ℝ) ^ j by
    rw [← pow_add, Nat.sub_add_cancel hjj'], mul_left_comm, inv_mul_cancel₀ h2jpos.ne', mul_one]

private lemma mul_zpow_neg_le_iff {j j' : ℕ} (hjj' : j ≤ j') (a b : ℝ) :
    a * (2 : ℝ) ^ (-(j : ℤ)) ≤ b * (2 : ℝ) ^ (-(j' : ℤ)) ↔ a * (2 : ℝ) ^ (j' - j) ≤ b := by
  have h2j'pos : (0 : ℝ) < (2 : ℝ) ^ j' := pow_pos zero_lt_two j'
  rw [← mul_le_mul_iff_left₀ h2j'pos, mul_assoc a, zpow_neg_mul_two_pow hjj', mul_assoc b,
    zpow_neg, zpow_natCast, inv_mul_cancel₀ h2j'pos.ne', mul_one]

private lemma mul_zpow_neg_le_iff' {j j' : ℕ} (hjj' : j ≤ j') (a b : ℝ) :
    a * (2 : ℝ) ^ (-(j' : ℤ)) ≤ b * (2 : ℝ) ^ (-(j : ℤ)) ↔ a ≤ b * (2 : ℝ) ^ (j' - j) := by
  have h2j'pos : (0 : ℝ) < (2 : ℝ) ^ j' := pow_pos zero_lt_two j'
  rw [← mul_le_mul_iff_left₀ h2j'pos, mul_assoc a, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ h2j'pos.ne', mul_one, mul_assoc b, zpow_neg_mul_two_pow hjj']

/-- Exact integer index characterization of `dyadicCube j' k' ⊆ dyadicCube j k` for `j ≤ j'`. -/
theorem dyadicCube_subset_dyadicCube_iff_of_le {j j' : ℕ} (hjj' : j ≤ j') (k k' : ℤ) :
    dyadicCube j' k' ⊆ dyadicCube j k ↔
      k * (2 : ℤ) ^ (j' - j) ≤ k' ∧ k' + 1 ≤ (k + 1) * (2 : ℤ) ^ (j' - j) := by
  rw [dyadicCube_subset_dyadicCube_iff, mul_zpow_neg_le_iff hjj', mul_zpow_neg_le_iff' hjj']
  norm_cast

/-- The scale-`j` dyadic cubes containing `x₀` are nested downward as `j` increases. -/
theorem dyadicCube_dyadicIndex_antitone {j j' : ℕ} (hjj' : j ≤ j') (x₀ : ℝ) :
    dyadicCube j' (dyadicIndex j' x₀) ⊆ dyadicCube j (dyadicIndex j x₀) := by
  rw [dyadicCube_subset_dyadicCube_iff_of_le hjj']
  have hx₀ := mem_dyadicCube_iff_mul.mp (mem_dyadicCube_dyadicIndex j x₀)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j' - j) := pow_pos zero_lt_two _
  have hmul : (2 : ℝ) ^ j' * x₀ = (2 : ℝ) ^ (j' - j) * ((2 : ℝ) ^ j * x₀) := by
    rw [show (2 : ℝ) ^ j' = (2 : ℝ) ^ (j' - j) * (2 : ℝ) ^ j by
      rw [← pow_add, Nat.sub_add_cancel hjj'], mul_assoc]
  constructor
  · rw [dyadicIndex_def j' x₀, Int.le_floor]
    push_cast
    rw [hmul, mul_comm (dyadicIndex j x₀ : ℝ)]
    exact mul_le_mul_of_nonneg_left hx₀.1 h2pos.le
  · refine Int.add_one_le_of_lt ?_
    rw [dyadicIndex_def j' x₀, Int.floor_lt]
    push_cast
    rw [hmul, mul_comm ((dyadicIndex j x₀ : ℝ) + 1)]
    exact mul_lt_mul_of_pos_left hx₀.2 h2pos

/-- Exact endpoint characterization of `dyadicCube j' k' ⊆ threeDyadicCube j k`. -/
theorem dyadicCube_subset_threeDyadicCube_iff {j j' : ℕ} {k k' : ℤ} :
    dyadicCube j' k' ⊆ threeDyadicCube j k ↔
      ((k : ℝ) - 1) * (2 : ℝ) ^ (-(j : ℤ)) ≤ (k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) ∧
        ((k' : ℝ) + 1) * (2 : ℝ) ^ (-(j' : ℤ)) ≤ ((k : ℝ) + 2) * (2 : ℝ) ^ (-(j : ℤ)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j' : ℤ)) := zpow_pos zero_lt_two _
  have hab : (k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) < ((k' : ℝ) + 1) * (2 : ℝ) ^ (-(j' : ℤ)) :=
    mul_lt_mul_of_pos_right (lt_add_one _) hpos
  exact ico_subset_ico_iff_of_lt hab

/-- Inclusion `dyadicCube j' k' ⊆ threeDyadicCube j k` forces `j ≤ j' + 1`. -/
theorem le_add_one_of_dyadicCube_subset_threeDyadicCube {j j' : ℕ} {k k' : ℤ}
    (hsub : dyadicCube j' k' ⊆ threeDyadicCube j k) : j ≤ j' + 1 := by
  rw [dyadicCube_subset_threeDyadicCube_iff] at hsub
  have hlen : (2 : ℝ) ^ (-(j' : ℤ)) ≤ 3 * (2 : ℝ) ^ (-(j : ℤ)) := by linarith [hsub.1, hsub.2]
  have h2jpos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
  have h2j'pos : (0 : ℝ) < (2 : ℝ) ^ j' := pow_pos zero_lt_two j'
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hlen
  have h2j : (2 : ℝ) ^ j ≤ 3 * (2 : ℝ) ^ j' := by
    calc (2 : ℝ) ^ j = ((2 : ℝ) ^ j')⁻¹ * ((2 : ℝ) ^ j * (2 : ℝ) ^ j') := by
          rw [mul_left_comm, inv_mul_cancel₀ h2j'pos.ne', mul_one]
      _ ≤ (3 * ((2 : ℝ) ^ j)⁻¹) * ((2 : ℝ) ^ j * (2 : ℝ) ^ j') :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 3 * (2 : ℝ) ^ j' := by field_simp
  have hnat : 2 ^ j ≤ 3 * 2 ^ j' := by exact_mod_cast h2j
  by_contra hgt
  push Not at hgt
  have h4 : 4 * 2 ^ j' ≤ 2 ^ j := by
    calc 4 * 2 ^ j' = 2 ^ (j' + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hgt
  have hpos' : 0 < 2 ^ j' := pow_pos zero_lt_two j'
  omega

/-- Exact integer index characterization of `dyadicCube j' k' ⊆ threeDyadicCube j k` for
`j ≤ j'`. -/
theorem dyadicCube_subset_threeDyadicCube_iff_of_le {j j' : ℕ} (hjj' : j ≤ j') (k k' : ℤ) :
    dyadicCube j' k' ⊆ threeDyadicCube j k ↔
      (k - 1) * (2 : ℤ) ^ (j' - j) ≤ k' ∧ k' + 1 ≤ (k + 2) * (2 : ℤ) ^ (j' - j) := by
  rw [dyadicCube_subset_threeDyadicCube_iff, mul_zpow_neg_le_iff hjj', mul_zpow_neg_le_iff' hjj']
  norm_cast

/-- If `dyadicCube j' k' ⊆ dyadicCube j k`, then `threeDyadicCube j' k' ⊆ threeDyadicCube j k`. -/
theorem threeDyadicCube_subset_of_dyadicCube_subset {j j' : ℕ} {k k' : ℤ}
    (hsub : dyadicCube j' k' ⊆ dyadicCube j k) :
    threeDyadicCube j' k' ⊆ threeDyadicCube j k := by
  have hjj' : j ≤ j' := le_of_dyadicCube_subset_dyadicCube hsub
  obtain ⟨hk1, hk2⟩ := (dyadicCube_subset_dyadicCube_iff_of_le hjj' k k').mp hsub
  have h2ge : (1 : ℤ) ≤ (2 : ℤ) ^ (j' - j) := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  have hl : (k - 1) * (2 : ℤ) ^ (j' - j) ≤ k' - 1 := by
    calc (k - 1) * (2 : ℤ) ^ (j' - j)
        = k * (2 : ℤ) ^ (j' - j) - (2 : ℤ) ^ (j' - j) := by ring
      _ ≤ k' - 1 := sub_le_sub hk1 h2ge
  have hr : k' + 2 ≤ (k + 2) * (2 : ℤ) ^ (j' - j) := by
    calc k' + 2 = (k' + 1) + 1 := by ring
      _ ≤ (k + 1) * (2 : ℤ) ^ (j' - j) + (2 : ℤ) ^ (j' - j) := add_le_add hk2 h2ge
      _ = (k + 2) * (2 : ℤ) ^ (j' - j) := by ring
  have hl' : ((k : ℝ) - 1) * (2 : ℝ) ^ (j' - j) ≤ (k' : ℝ) - 1 := by exact_mod_cast hl
  have hr' : (k' : ℝ) + 2 ≤ ((k : ℝ) + 2) * (2 : ℝ) ^ (j' - j) := by exact_mod_cast hr
  intro x hx
  rw [mem_threeDyadicCube_iff] at hx ⊢
  exact ⟨((mul_zpow_neg_le_iff hjj' _ _).mpr hl').trans hx.1,
    hx.2.trans_le ((mul_zpow_neg_le_iff' hjj' _ _).mpr hr')⟩

/-- Witness that a scale `j - 1` dyadic cube can lie inside a scale `j` triple cube:
`[0, 1) ⊆ [0, 3/2)`. -/
theorem dyadicCube_zero_zero_subset_threeDyadicCube_one_one :
    dyadicCube 0 0 ⊆ threeDyadicCube 1 1 := by
  rw [dyadicCube_subset_threeDyadicCube_iff]
  norm_num

end Wavelet

open Wavelet

/-! ### 2. Wavelet Leaders and Pointwise Wavelet Leaders -/

/-- Uniform bound on wavelet coefficients of a bounded function against an integrable wavelet. -/
theorem abs_waveletCoeff_le_of_bounded {ψ f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ B) (hψ : Integrable ψ volume) (j : ℕ) (k : ℤ) :
    |waveletCoeff ψ f j k| ≤ B * ∫ u : ℝ, |ψ u| := by
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hf 0)
  rw [waveletCoeff_eq_integral_shift]
  by_cases hint : Integrable (fun u : ℝ ↦ f ((2 : ℝ) ^ (-(j : ℤ)) * (u + k)) * ψ u) volume
  · refine abs_integral_le_integral_abs.trans ?_
    calc ∫ u : ℝ, |f ((2 : ℝ) ^ (-(j : ℤ)) * (u + k)) * ψ u|
        ≤ ∫ u : ℝ, B * |ψ u| := by
          refine integral_mono hint.abs (hψ.abs.const_mul B) fun u ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
      _ = B * ∫ u : ℝ, |ψ u| := integral_const_mul B _
  · rw [integral_undef hint, abs_zero]
    exact mul_nonneg hB0 (integral_nonneg fun _ ↦ abs_nonneg _)

/-- The wavelet leader $d_{\lambda_{j, k}} = \sup_{\lambda' \subset 3\lambda_{j, k}} |c_{\lambda'}|$
over all dyadic cubes `dyadicCube j' k'` contained in `threeDyadicCube j k`. -/
@[expose] def waveletLeader (ψ f : ℝ → ℝ) (j : ℕ) (k : ℤ) : ℝ :=
  sSup {r : ℝ | ∃ (j' : ℕ) (k' : ℤ),
    dyadicCube j' k' ⊆ threeDyadicCube j k ∧ r = |waveletCoeff ψ f j' k'|}

/-- Definitional unfolding of `waveletLeader`. -/
theorem waveletLeader_def (ψ f : ℝ → ℝ) (j : ℕ) (k : ℤ) :
    waveletLeader ψ f j k =
      sSup {r : ℝ | ∃ (j' : ℕ) (k' : ℤ),
        dyadicCube j' k' ⊆ threeDyadicCube j k ∧ r = |waveletCoeff ψ f j' k'|} :=
  rfl

/-- The pointwise wavelet leader $d_j(x_0) = d_{\lambda_j(x_0)}$ at scale `j : ℕ` and point
`x₀ : ℝ`. -/
@[expose] def pointwiseWaveletLeader (ψ f : ℝ → ℝ) (j : ℕ) (x₀ : ℝ) : ℝ :=
  waveletLeader ψ f j (dyadicIndex j x₀)

/-- Definitional unfolding of `pointwiseWaveletLeader`. -/
theorem pointwiseWaveletLeader_def (ψ f : ℝ → ℝ) (j : ℕ) (x₀ : ℝ) :
    pointwiseWaveletLeader ψ f j x₀ = waveletLeader ψ f j (dyadicIndex j x₀) :=
  rfl

private lemma waveletLeader_eq_zero_of_coeff_eq_zero {ψ f : ℝ → ℝ} {j : ℕ} {k : ℤ}
    (h0 : ∀ (j' : ℕ) (k' : ℤ), waveletCoeff ψ f j' k' = 0) :
    waveletLeader ψ f j k = 0 := by
  rw [waveletLeader_def]
  have hset : {r : ℝ | ∃ (j' : ℕ) (k' : ℤ),
      dyadicCube j' k' ⊆ threeDyadicCube j k ∧ r = |waveletCoeff ψ f j' k'|} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, h0, abs_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, hr⟩ ↦ hr, fun hr ↦ ⟨j, k, dyadicCube_subset_threeDyadicCube j k, hr⟩⟩
  rw [hset, csSup_singleton]

@[simp]
theorem waveletLeader_zero_right (ψ : ℝ → ℝ) (j : ℕ) (k : ℤ) : waveletLeader ψ 0 j k = 0 :=
  waveletLeader_eq_zero_of_coeff_eq_zero fun j' k' ↦ waveletCoeff_zero_right ψ j' k'

@[simp]
theorem waveletLeader_zero_left (f : ℝ → ℝ) (j : ℕ) (k : ℤ) : waveletLeader 0 f j k = 0 :=
  waveletLeader_eq_zero_of_coeff_eq_zero fun j' k' ↦ waveletCoeff_zero_left f j' k'

@[simp]
theorem pointwiseWaveletLeader_zero_right (ψ : ℝ → ℝ) (j : ℕ) (x₀ : ℝ) :
    pointwiseWaveletLeader ψ 0 j x₀ = 0 := by
  simp [pointwiseWaveletLeader_def]

@[simp]
theorem pointwiseWaveletLeader_zero_left (f : ℝ → ℝ) (j : ℕ) (x₀ : ℝ) :
    pointwiseWaveletLeader 0 f j x₀ = 0 := by
  simp [pointwiseWaveletLeader_def]

private lemma nonempty_waveletLeaderSet (ψ f : ℝ → ℝ) (j : ℕ) (k : ℤ) :
    {r : ℝ | ∃ (j' : ℕ) (k' : ℤ),
      dyadicCube j' k' ⊆ threeDyadicCube j k ∧ r = |waveletCoeff ψ f j' k'|}.Nonempty :=
  ⟨|waveletCoeff ψ f j k|, j, k, dyadicCube_subset_threeDyadicCube j k, rfl⟩

/-- The defining set of `waveletLeader` is bounded above whenever the wavelet coefficients are
uniformly bounded. -/
theorem bddAbove_waveletLeader_of_bdd {ψ f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ (j' : ℕ) (k' : ℤ), |waveletCoeff ψ f j' k'| ≤ M) (j : ℕ) (k : ℤ) :
    BddAbove {r : ℝ | ∃ (j' : ℕ) (k' : ℤ),
      dyadicCube j' k' ⊆ threeDyadicCube j k ∧ r = |waveletCoeff ψ f j' k'|} :=
  ⟨M, by rintro r ⟨j', k', -, rfl⟩; exact hM j' k'⟩

/-- The defining set of `waveletLeader` is bounded above whenever `f` is bounded and `ψ` is
integrable. -/
theorem bddAbove_waveletLeader_of_bounded {ψ f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ B) (hψ : Integrable ψ volume) (j : ℕ) (k : ℤ) :
    BddAbove {r : ℝ | ∃ (j' : ℕ) (k' : ℤ),
      dyadicCube j' k' ⊆ threeDyadicCube j k ∧ r = |waveletCoeff ψ f j' k'|} :=
  bddAbove_waveletLeader_of_bdd (fun j' k' ↦ abs_waveletCoeff_le_of_bounded hf hψ j' k') j k

/-- Wavelet leaders are always nonnegative. -/
theorem waveletLeader_nonneg (ψ f : ℝ → ℝ) (j : ℕ) (k : ℤ) :
    0 ≤ waveletLeader ψ f j k := by
  rw [waveletLeader_def]
  by_cases hbdd : BddAbove {r : ℝ | ∃ (j' : ℕ) (k' : ℤ),
      dyadicCube j' k' ⊆ threeDyadicCube j k ∧ r = |waveletCoeff ψ f j' k'|}
  · exact le_trans (abs_nonneg _)
      (le_csSup hbdd ⟨j, k, dyadicCube_subset_threeDyadicCube j k, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Every wavelet coefficient inside `threeDyadicCube j k` is bounded by `waveletLeader ψ f j k`,
assuming `BddAbove` on the supremum set. -/
theorem abs_waveletCoeff_le_waveletLeader_of_bddAbove {ψ f : ℝ → ℝ} {j j' : ℕ} {k k' : ℤ}
    (hbdd : BddAbove {r : ℝ | ∃ (j'' : ℕ) (k'' : ℤ),
      dyadicCube j'' k'' ⊆ threeDyadicCube j k ∧ r = |waveletCoeff ψ f j'' k''|})
    (hsub : dyadicCube j' k' ⊆ threeDyadicCube j k) :
    |waveletCoeff ψ f j' k'| ≤ waveletLeader ψ f j k :=
  le_csSup hbdd ⟨j', k', hsub, rfl⟩

/-- Every wavelet coefficient inside `threeDyadicCube j k` is bounded by `waveletLeader ψ f j k`
when `f` is bounded and `ψ` is integrable. -/
theorem abs_waveletCoeff_le_waveletLeader {ψ f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ B) (hψ : Integrable ψ volume) {j j' : ℕ} {k k' : ℤ}
    (hsub : dyadicCube j' k' ⊆ threeDyadicCube j k) :
    |waveletCoeff ψ f j' k'| ≤ waveletLeader ψ f j k :=
  abs_waveletCoeff_le_waveletLeader_of_bddAbove
    (bddAbove_waveletLeader_of_bounded hf hψ j k) hsub

/-- In particular, `|waveletCoeff ψ f j k| ≤ waveletLeader ψ f j k`. -/
theorem abs_waveletCoeff_le_waveletLeader_self {ψ f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ B) (hψ : Integrable ψ volume) (j : ℕ) (k : ℤ) :
    |waveletCoeff ψ f j k| ≤ waveletLeader ψ f j k :=
  abs_waveletCoeff_le_waveletLeader hf hψ (dyadicCube_subset_threeDyadicCube j k)

/-- Upper-bound characterization of `waveletLeader` under `BddAbove`. -/
theorem waveletLeader_le_iff_of_bddAbove {ψ f : ℝ → ℝ} {j : ℕ} {k : ℤ} {M : ℝ}
    (hbdd : BddAbove {r : ℝ | ∃ (j' : ℕ) (k' : ℤ),
      dyadicCube j' k' ⊆ threeDyadicCube j k ∧ r = |waveletCoeff ψ f j' k'|}) :
    waveletLeader ψ f j k ≤ M ↔
      ∀ (j' : ℕ) (k' : ℤ), dyadicCube j' k' ⊆ threeDyadicCube j k →
        |waveletCoeff ψ f j' k'| ≤ M := by
  constructor
  · intro hle j' k' hsub
    exact (abs_waveletCoeff_le_waveletLeader_of_bddAbove hbdd hsub).trans hle
  · intro hbound
    rw [waveletLeader_def]
    exact csSup_le (nonempty_waveletLeaderSet ψ f j k) fun r ⟨j', k', hsub, hr⟩ ↦
      hr ▸ hbound j' k' hsub

/-- Upper-bound characterization of `waveletLeader` for bounded `f` and integrable `ψ`. -/
theorem waveletLeader_le_iff {ψ f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ B) (hψ : Integrable ψ volume) {j : ℕ} {k : ℤ} {M : ℝ} :
    waveletLeader ψ f j k ≤ M ↔
      ∀ (j' : ℕ) (k' : ℤ), dyadicCube j' k' ⊆ threeDyadicCube j k →
        |waveletCoeff ψ f j' k'| ≤ M :=
  waveletLeader_le_iff_of_bddAbove (bddAbove_waveletLeader_of_bounded hf hψ j k)

/-- Strict lower-bound characterization of `waveletLeader` under `BddAbove`. -/
theorem lt_waveletLeader_iff_of_bddAbove {ψ f : ℝ → ℝ} {j : ℕ} {k : ℤ} {r : ℝ}
    (hbdd : BddAbove {s : ℝ | ∃ (j' : ℕ) (k' : ℤ),
      dyadicCube j' k' ⊆ threeDyadicCube j k ∧ s = |waveletCoeff ψ f j' k'|}) :
    r < waveletLeader ψ f j k ↔
      ∃ (j' : ℕ) (k' : ℤ), dyadicCube j' k' ⊆ threeDyadicCube j k ∧
        r < |waveletCoeff ψ f j' k'| := by
  rw [waveletLeader_def, lt_csSup_iff hbdd (nonempty_waveletLeaderSet ψ f j k)]
  constructor
  · rintro ⟨s, ⟨j', k', hsub, rfl⟩, hrs⟩
    exact ⟨j', k', hsub, hrs⟩
  · rintro ⟨j', k', hsub, hr⟩
    exact ⟨|waveletCoeff ψ f j' k'|, ⟨j', k', hsub, rfl⟩, hr⟩

/-- Monotonicity of `waveletLeader` under inclusion of triple dyadic cubes. -/
theorem waveletLeader_le_of_threeDyadicCube_subset {ψ f : ℝ → ℝ} {j j' : ℕ} {k k' : ℤ}
    (hbdd : BddAbove {r : ℝ | ∃ (j'' : ℕ) (k'' : ℤ),
      dyadicCube j'' k'' ⊆ threeDyadicCube j k ∧ r = |waveletCoeff ψ f j'' k''|})
    (hsub : threeDyadicCube j' k' ⊆ threeDyadicCube j k) :
    waveletLeader ψ f j' k' ≤ waveletLeader ψ f j k := by
  refine csSup_le (nonempty_waveletLeaderSet ψ f j' k') ?_
  rintro r ⟨j'', k'', hsub'', rfl⟩
  exact abs_waveletCoeff_le_waveletLeader_of_bddAbove hbdd (hsub''.trans hsub)

/-- Monotonicity of `waveletLeader` under inclusion of dyadic cubes. -/
theorem waveletLeader_mono_of_dyadicCube_subset {ψ f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ B) (hψ : Integrable ψ volume) {j j' : ℕ} {k k' : ℤ}
    (hsub : dyadicCube j' k' ⊆ dyadicCube j k) :
    waveletLeader ψ f j' k' ≤ waveletLeader ψ f j k :=
  waveletLeader_le_of_threeDyadicCube_subset
    (bddAbove_waveletLeader_of_bounded hf hψ j k)
    (threeDyadicCube_subset_of_dyadicCube_subset hsub)

/-- Pointwise wavelet leaders are always nonnegative. -/
theorem pointwiseWaveletLeader_nonneg (ψ f : ℝ → ℝ) (j : ℕ) (x₀ : ℝ) :
    0 ≤ pointwiseWaveletLeader ψ f j x₀ :=
  waveletLeader_nonneg ψ f j (dyadicIndex j x₀)

/-- Every wavelet coefficient inside `threeDyadicCube j (dyadicIndex j x₀)` is bounded by
`pointwiseWaveletLeader ψ f j x₀`. -/
theorem abs_waveletCoeff_le_pointwiseWaveletLeader {ψ f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ B) (hψ : Integrable ψ volume) {j j' : ℕ} {k' : ℤ} {x₀ : ℝ}
    (hsub : dyadicCube j' k' ⊆ threeDyadicCube j (dyadicIndex j x₀)) :
    |waveletCoeff ψ f j' k'| ≤ pointwiseWaveletLeader ψ f j x₀ :=
  abs_waveletCoeff_le_waveletLeader hf hψ hsub

/-- Upper-bound characterization of `pointwiseWaveletLeader` for bounded `f` and integrable `ψ`. -/
theorem pointwiseWaveletLeader_le_iff {ψ f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ B) (hψ : Integrable ψ volume) {j : ℕ} {x₀ M : ℝ} :
    pointwiseWaveletLeader ψ f j x₀ ≤ M ↔
      ∀ (j' : ℕ) (k' : ℤ), dyadicCube j' k' ⊆ threeDyadicCube j (dyadicIndex j x₀) →
        |waveletCoeff ψ f j' k'| ≤ M :=
  waveletLeader_le_iff hf hψ

/-- For bounded `f` and integrable `ψ`, the pointwise wavelet leader `j ↦ d_j(x₀)` is antitone in
the scale `j`. -/
theorem pointwiseWaveletLeader_antitone {ψ f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ B) (hψ : Integrable ψ volume) (x₀ : ℝ) :
    Antitone (fun j : ℕ ↦ pointwiseWaveletLeader ψ f j x₀) := fun _ _ hjj' ↦
  waveletLeader_mono_of_dyadicCube_subset hf hψ (dyadicCube_dyadicIndex_antitone hjj' x₀)

/-! ### 3. Polynomial Annihilation of Wavelet Coefficients -/

private lemma integrable_polynomial_shift_mul_psi {φ ψ : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) (P : Polynomial ℝ) (a b : ℝ) :
    Integrable (fun u : ℝ ↦ P.eval (a * (u + b)) * ψ u) volume := by
  let Q : Polynomial ℝ := P.comp (Polynomial.C a * (Polynomial.X + Polynomial.C b))
  have hQ_eq : ∀ u : ℝ, P.eval (a * (u + b)) * ψ u =
      ∑ m ∈ Finset.range (Q.natDegree + 1), Q.coeff m * (u ^ m * ψ u) := fun u ↦ by
    have heval : P.eval (a * (u + b)) = Q.eval u := by
      simp [Q]
    rw [heval, Q.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hQ_eq]
  exact integrable_finsetSum _ fun m _ ↦ (hψ.isRapidDecay_psi.integrable_pow_mul m).const_mul _

/-- **Polynomial annihilation**: if `(\varphi, \psi)` is an `r`-smooth orthonormal wavelet basis and
`P` is a real polynomial with `P.natDegree ≤ r`, then `waveletCoeff ψ P.eval j k = 0` for all
`j : ℕ` and `k : ℤ`. -/
theorem waveletCoeff_polynomial_eq_zero {φ ψ : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) {P : Polynomial ℝ} (hdeg : P.natDegree ≤ r)
    (j : ℕ) (k : ℤ) :
    waveletCoeff ψ P.eval j k = 0 := by
  let a : ℝ := (2 : ℝ) ^ (-(j : ℤ))
  let Q : Polynomial ℝ := P.comp (Polynomial.C a * (Polynomial.X + Polynomial.C (k : ℝ)))
  have hlin_deg : (Polynomial.C a * (Polynomial.X + Polynomial.C (k : ℝ))).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hQ_deg : Q.natDegree ≤ r := by
    refine Polynomial.natDegree_comp_le.trans ?_
    calc P.natDegree * (Polynomial.C a * (Polynomial.X + Polynomial.C (k : ℝ))).natDegree
        ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ hlin_deg
      _ = P.natDegree := mul_one _
      _ ≤ r := hdeg
  have hQ_eq : ∀ u : ℝ, P.eval (a * (u + k)) * ψ u =
      ∑ m ∈ Finset.range (r + 1), Q.coeff m * (u ^ m * ψ u) := fun u ↦ by
    have heval : P.eval (a * (u + k)) = Q.eval u := by simp [Q]
    rw [heval, Q.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg), Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [waveletCoeff_eq_integral_shift]
  simp_rw [show (2 : ℝ) ^ (-(j : ℤ)) = a from rfl, hQ_eq]
  rw [integral_finsetSum _ fun m _ ↦ (hψ.isRapidDecay_psi.integrable_pow_mul m).const_mul _]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_le : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [integral_const_mul, integral_pow_mul_psi_eq_zero hψ hm_le, mul_zero]

/-! ### 4. Direct Part of Jaffard's Wavelet Leader Theorem -/

private lemma polynomial_eval_shift_bound {P : Polynomial ℝ} {r : ℕ} (hdeg : P.natDegree ≤ r)
    {x₀ δ : ℝ} (hδ : 0 < δ) {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hdist : |a * b - x₀| ≤ δ) (u : ℝ) :
    |P.eval (a * (u + b))| ≤
      (∑ i ∈ Finset.range (r + 1), |P.coeff i| * (|x₀| + δ + 1) ^ r) * (1 + |u|) ^ r := by
  let R₀ : ℝ := |x₀| + δ + 1
  have hR₀ : 1 ≤ R₀ := by linarith [abs_nonneg x₀, hδ]
  have hy_bound : |a * (u + b)| ≤ R₀ * (1 + |u|) := by
    have hsplit : a * (u + b) = x₀ + (a * b - x₀) + a * u := by ring
    have hau : |a * u| ≤ |u| := by
      rw [abs_mul, abs_of_pos ha0]
      exact mul_le_of_le_one_left (abs_nonneg u) ha1
    calc |a * (u + b)| ≤ |x₀ + (a * b - x₀)| + |a * u| := hsplit ▸ abs_add_le _ _
      _ ≤ |x₀| + |a * b - x₀| + |u| := add_le_add (abs_add_le _ _) hau
      _ ≤ |x₀| + δ + |u| := by linarith
      _ ≤ R₀ * (1 + |u|) := by nlinarith [abs_nonneg u, abs_nonneg x₀, hδ]
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [abs_mul, abs_pow]
  calc |P.coeff i| * |a * (u + b)| ^ i
      ≤ |P.coeff i| * (R₀ * (1 + |u|)) ^ i :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy_bound i) (abs_nonneg _)
    _ = |P.coeff i| * R₀ ^ i * (1 + |u|) ^ i := by rw [mul_pow]; ring
    _ ≤ |P.coeff i| * R₀ ^ r * (1 + |u|) ^ r := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₀ hi_le)
          (abs_nonneg _)) (pow_le_pow_right₀ (by linarith [abs_nonneg u]) hi_le)
          (by positivity) (by positivity)

private lemma abs_waveletCoeff_le_coarse {ψ f : ℝ → ℝ} {B δ h : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hf : ∀ x : ℝ, |f x| ≤ B) (hψ : Integrable ψ volume)
    {j j' : ℕ} (k' : ℤ) (hcoarse : δ / 2 ≤ 3 * (2 : ℝ) ^ (-(j : ℤ))) :
    |waveletCoeff ψ f j' k'| ≤
      (B * (∫ u : ℝ, |ψ u|) * (6 / δ) ^ h) * (2 : ℝ) ^ (-h * (j : ℝ)) := by
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hf 0)
  have hint_nonneg : 0 ≤ ∫ u : ℝ, |ψ u| := integral_nonneg fun _ ↦ abs_nonneg _
  have h2j_le : (2 : ℝ) ^ j ≤ 6 / δ := by
    have hz : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [hz] at hcoarse
    have h1 : δ * (2 : ℝ) ^ j ≤ 6 := by
      have hm := mul_le_mul_of_nonneg_right hcoarse (pow_pos zero_lt_two j).le
      rw [mul_assoc, inv_mul_cancel₀ (pow_pos zero_lt_two j).ne', mul_one] at hm
      linarith
    exact (le_div_iff₀' hδ).mpr h1
  have hrpow : ((2 : ℝ) ^ j) ^ h ≤ (6 / δ) ^ h :=
    Real.rpow_le_rpow (pow_nonneg zero_le_two j) h2j_le hh.le
  have hinv : 1 ≤ (6 / δ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ)) := by
    have hmul : ((2 : ℝ) ^ j) ^ h * (2 : ℝ) ^ (-h * (j : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two, show (j : ℝ) * h + -h * (j : ℝ) = 0 by ring,
        Real.rpow_zero]
    calc 1 = ((2 : ℝ) ^ j) ^ h * (2 : ℝ) ^ (-h * (j : ℝ)) := hmul.symm
      _ ≤ (6 / δ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ)) :=
        mul_le_mul_of_nonneg_right hrpow (by positivity)
  calc |waveletCoeff ψ f j' k'|
      ≤ B * ∫ u : ℝ, |ψ u| := abs_waveletCoeff_le_of_bounded hf hψ j' k'
    _ = (B * ∫ u : ℝ, |ψ u|) * 1 := (mul_one _).symm
    _ ≤ (B * ∫ u : ℝ, |ψ u|) * ((6 / δ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg hB0 hint_nonneg)
    _ = (B * (∫ u : ℝ, |ψ u|) * (6 / δ) ^ h) * (2 : ℝ) ^ (-h * (j : ℝ)) := by ring

private lemma zpow_neg_le_two_mul {j j' : ℕ} (hjj' : j ≤ j' + 1) :
    (2 : ℝ) ^ (-(j' : ℤ)) ≤ 2 * (2 : ℝ) ^ (-(j : ℤ)) := by
  have hpow : (2 : ℝ) ^ (-(j' : ℤ)) ≤ (2 : ℝ) ^ (1 - (j : ℤ)) :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  rwa [show (1 - (j : ℤ)) = 1 + (-(j : ℤ)) by ring, zpow_add₀ two_ne_zero, zpow_one] at hpow

private lemma abs_dyadic_shift_sub_le {j j' : ℕ} {k' : ℤ} {x₀ : ℝ} (hjj' : j ≤ j' + 1)
    (hdist : |(k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) - x₀| ≤ 3 * (2 : ℝ) ^ (-(j : ℤ))) (u : ℝ) :
    |(2 : ℝ) ^ (-(j' : ℤ)) * (u + k') - x₀| ≤ (2 : ℝ) ^ (-(j : ℤ)) * (3 * (1 + |u|)) := by
  have hsplit : (2 : ℝ) ^ (-(j' : ℤ)) * (u + k') - x₀ =
      (2 : ℝ) ^ (-(j' : ℤ)) * u + ((k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) - x₀) := by ring
  have hau : |(2 : ℝ) ^ (-(j' : ℤ)) * u| ≤ 2 * (2 : ℝ) ^ (-(j : ℤ)) * |u| := by
    rw [abs_mul, abs_of_nonneg (zpow_nonneg zero_le_two _)]
    exact mul_le_mul_of_nonneg_right (zpow_neg_le_two_mul hjj') (abs_nonneg u)
  calc |(2 : ℝ) ^ (-(j' : ℤ)) * (u + k') - x₀|
      ≤ |(2 : ℝ) ^ (-(j' : ℤ)) * u| + |(k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) - x₀| :=
        hsplit ▸ abs_add_le _ _
    _ ≤ 2 * (2 : ℝ) ^ (-(j : ℤ)) * |u| + 3 * (2 : ℝ) ^ (-(j : ℤ)) := add_le_add hau hdist
    _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * (3 * (1 + |u|)) := by
        nlinarith [zpow_pos (zero_lt_two : (0 : ℝ) < 2) (-(j : ℤ)), abs_nonneg u]

private lemma near_pointwise_bound {f : ℝ → ℝ} (ψ : ℝ → ℝ) {P : Polynomial ℝ} {C₀ h x₀ : ℝ}
    (hh : 0 < h) {j j' : ℕ} {k' : ℤ} (hjj' : j ≤ j' + 1)
    (hdist : |(k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) - x₀| ≤ 3 * (2 : ℝ) ^ (-(j : ℤ)))
    {u : ℝ} (hu : |f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) -
        P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k'))| ≤
      C₀ * |(2 : ℝ) ^ (-(j' : ℤ)) * (u + k') - x₀| ^ h) (hC₀ : 0 ≤ C₀) :
    |(f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) - P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k'))) * ψ u| ≤
      C₀ * (3 : ℝ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ)) * ((1 + |u|) ^ h * |ψ u|) := by
  have hdiff := abs_dyadic_shift_sub_le hjj' hdist u
  have hpow2 : ((2 : ℝ) ^ (-(j : ℤ))) ^ h = (2 : ℝ) ^ (-h * (j : ℝ)) := by
    rw [← Real.rpow_intCast (2 : ℝ) (-(j : ℤ)), ← Real.rpow_mul zero_le_two]
    congr 1; simp only [Int.cast_neg, Int.cast_natCast]; ring
  have hrpow : |(2 : ℝ) ^ (-(j' : ℤ)) * (u + k') - x₀| ^ h ≤
      (2 : ℝ) ^ (-h * (j : ℝ)) * ((3 : ℝ) ^ h * (1 + |u|) ^ h) :=
    (Real.rpow_le_rpow (abs_nonneg _) hdiff hh.le).trans_eq <| by
      rw [Real.mul_rpow (zpow_nonneg zero_le_two _) (by positivity), hpow2,
        Real.mul_rpow (by norm_num) (by positivity : (0 : ℝ) ≤ 1 + |u|)]
  rw [abs_mul]
  calc |f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) - P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k'))| * |ψ u|
      ≤ (C₀ * |(2 : ℝ) ^ (-(j' : ℤ)) * (u + k') - x₀| ^ h) * |ψ u| :=
        mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    _ ≤ (C₀ * ((2 : ℝ) ^ (-h * (j : ℝ)) * ((3 : ℝ) ^ h * (1 + |u|) ^ h))) * |ψ u| := by gcongr
    _ = C₀ * (3 : ℝ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ)) * ((1 + |u|) ^ h * |ψ u|) := by ring

private lemma far_pointwise_bound {f : ℝ → ℝ} (ψ : ℝ → ℝ) {P : Polynomial ℝ} {r : ℕ}
    {B δ : ℝ} (h : ℝ) {x₀ : ℝ} (hB0 : 0 ≤ B) (hδ : 0 < δ) (hdeg : P.natDegree ≤ r)
    (hf : ∀ x : ℝ, |f x| ≤ B) {j j' : ℕ} {k' : ℤ} (hjj' : j ≤ j' + 1)
    (hdist : |(k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) - x₀| < δ / 2)
    {u : ℝ} (hu : δ ≤ |(2 : ℝ) ^ (-(j' : ℤ)) * (u + k') - x₀|) :
    let C_P := ∑ i ∈ Finset.range (r + 1), |P.coeff i| * (|x₀| + δ + 1) ^ r
    |(f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) - P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k'))) * ψ u| ≤
      (B + C_P) * (4 / δ) ^ Nat.ceil h * (2 : ℝ) ^ (-h * (j : ℝ)) *
        ((1 + |u|) ^ ((Nat.ceil h + r : ℕ) : ℝ) * |ψ u|) := by
  intro C_P
  let N : ℕ := Nat.ceil h
  have hsplit : (2 : ℝ) ^ (-(j' : ℤ)) * (u + k') - x₀ =
      (2 : ℝ) ^ (-(j' : ℤ)) * u + ((k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) - x₀) := by ring
  have hau : |(2 : ℝ) ^ (-(j' : ℤ)) * u| ≤ 2 * (2 : ℝ) ^ (-(j : ℤ)) * |u| := by
    rw [abs_mul, abs_of_nonneg (zpow_nonneg zero_le_two _)]
    exact mul_le_mul_of_nonneg_right (zpow_neg_le_two_mul hjj') (abs_nonneg u)
  have h2u_ge : δ / 2 ≤ 2 * (2 : ℝ) ^ (-(j : ℤ)) * |u| := calc
    δ / 2 = δ - δ / 2 := by ring
    _ ≤ |(2 : ℝ) ^ (-(j' : ℤ)) * (u + k') - x₀| -
          |(k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) - x₀| := sub_le_sub hu hdist.le
    _ ≤ |(2 : ℝ) ^ (-(j' : ℤ)) * u| :=
        sub_le_iff_le_add.mpr (hsplit ▸ abs_add_le _ _)
    _ ≤ 2 * (2 : ℝ) ^ (-(j : ℤ)) * |u| := hau
  have hu_ge : (δ / 4) * (2 : ℝ) ^ j ≤ 1 + |u| := by
    rw [zpow_neg, zpow_natCast] at h2u_ge
    have h2jpos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
    have hm : (δ / 2) * (2 : ℝ) ^ j ≤ 2 * |u| :=
      (mul_le_mul_of_nonneg_right h2u_ge h2jpos.le).trans_eq (by field_simp)
    calc (δ / 4) * (2 : ℝ) ^ j = ((δ / 2) * (2 : ℝ) ^ j) / 2 := by ring
      _ ≤ (2 * |u|) / 2 := div_le_div_of_nonneg_right hm zero_le_two
      _ = |u| := by ring
      _ ≤ 1 + |u| := le_add_of_nonneg_left zero_le_one
  have hpow_ge : (δ / 4) ^ N * (2 : ℝ) ^ (h * (j : ℝ)) ≤ (1 + |u|) ^ N := by
    have hN : ((δ / 4) * (2 : ℝ) ^ j) ^ N ≤ (1 + |u|) ^ N :=
      pow_le_pow_left₀ (by positivity) hu_ge N
    have h2_ge : (2 : ℝ) ^ (h * (j : ℝ)) ≤ ((2 : ℝ) ^ j) ^ N := by
      rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (j * N), Nat.cast_mul, mul_comm (j : ℝ) (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_right (Nat.le_ceil h) (Nat.cast_nonneg j))
    exact (mul_le_mul_of_nonneg_left h2_ge (by positivity)).trans
      (mul_pow (δ / 4) ((2 : ℝ) ^ j) N ▸ hN)
  have h1_le : 1 ≤ (4 / δ) ^ N * (2 : ℝ) ^ (-h * (j : ℝ)) * (1 + |u|) ^ N := by
    refine ((one_le_div (by positivity : 0 < (δ / 4) ^ N * (2 : ℝ) ^ (h * (j : ℝ)))).mpr
      hpow_ge).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, ← inv_pow, inv_div, ← Real.rpow_neg zero_le_two,
      show -(h * (j : ℝ)) = -h * (j : ℝ) by ring]
    ring
  have ha1 : (2 : ℝ) ^ (-(j' : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hP_bd := polynomial_eval_shift_bound hdeg hδ (zpow_pos zero_lt_two _) ha1
    (by rw [mul_comm]; exact hdist.le.trans (half_le_self hδ.le)) u
  have h1u_ge1 : 1 ≤ (1 + |u|) ^ r := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg u))
  have hfP_bd : |f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) -
      P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k'))| ≤ (B + C_P) * (1 + |u|) ^ r := calc
    |f _ - P.eval _| ≤ |f _| + |P.eval _| := abs_sub _ _
    _ ≤ B + C_P * (1 + |u|) ^ r := add_le_add (hf _) hP_bd
    _ ≤ B * (1 + |u|) ^ r + C_P * (1 + |u|) ^ r :=
        add_le_add (le_mul_of_one_le_right hB0 h1u_ge1) le_rfl
    _ = (B + C_P) * (1 + |u|) ^ r := by ring
  rw [abs_mul]
  calc |f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) - P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k'))| * |ψ u|
      ≤ (B + C_P) * (1 + |u|) ^ r * |ψ u| := mul_le_mul_of_nonneg_right hfP_bd (abs_nonneg _)
    _ = ((B + C_P) * (1 + |u|) ^ r * |ψ u|) * 1 := (mul_one _).symm
    _ ≤ ((B + C_P) * (1 + |u|) ^ r * |ψ u|) *
          ((4 / δ) ^ N * (2 : ℝ) ^ (-h * (j : ℝ)) * (1 + |u|) ^ N) :=
        mul_le_mul_of_nonneg_left h1_le (by positivity)
    _ = (B + C_P) * (4 / δ) ^ N * (2 : ℝ) ^ (-h * (j : ℝ)) *
          ((1 + |u|) ^ ((N + r : ℕ) : ℝ) * |ψ u|) := by
        rw [Real.rpow_natCast, pow_add]; ring

/-- **Direct part of Jaffard's wavelet leader theorem**: if `(\varphi, \psi)` is an `r`-smooth
orthonormal wavelet basis, `f : ℝ → ℝ` is bounded, and `f` satisfies pointwise Hölder regularity
`IsPointwiseHolderAt f h x₀` with `⌊h⌋₊ ≤ r`, then there exists `C > 0` such that
`pointwiseWaveletLeader ψ f j x₀ ≤ C * (2 : ℝ) ^ (-h * (j : ℝ))` for all `j : ℕ`. -/
theorem exists_pointwiseWaveletLeader_le_of_isPointwiseHolderAt {φ ψ f : ℝ → ℝ} {r : ℕ}
    {h x₀ : ℝ} (hψ : IsSmoothWaveletBasis φ ψ r) (hr : Nat.floor h ≤ r)
    (hf_bdd : ∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B) (hf_holder : IsPointwiseHolderAt f h x₀) :
    ∃ C > 0, ∀ j : ℕ, pointwiseWaveletLeader ψ f j x₀ ≤ C * (2 : ℝ) ^ (-h * (j : ℝ)) := by
  obtain ⟨B, hfB⟩ := hf_bdd
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hfB 0)
  obtain ⟨hh, C₀, hC₀_pos, δ, hδ_pos, P, hdeg, hP⟩ := isPointwiseHolderAt_iff.mp hf_holder
  have hdeg_r : P.natDegree ≤ r := hdeg.trans hr
  let C_P : ℝ := ∑ i ∈ Finset.range (r + 1), |P.coeff i| * (|x₀| + δ + 1) ^ r
  let N : ℕ := Nat.ceil h
  let C_coarse : ℝ := B * (∫ u : ℝ, |ψ u|) * (6 / δ) ^ h
  let C_near : ℝ := C₀ * (3 : ℝ) ^ h * ∫ u : ℝ, (1 + |u|) ^ h * |ψ u|
  let C_far : ℝ := (B + C_P) * (4 / δ) ^ N * ∫ u : ℝ, (1 + |u|) ^ ((N + r : ℕ) : ℝ) * |ψ u|
  let C : ℝ := max C_coarse (C_near + C_far) + 1
  have hC_coarse0 : 0 ≤ C_coarse :=
    mul_nonneg (mul_nonneg hB0 (integral_nonneg fun _ ↦ abs_nonneg _)) (by positivity)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (le_max_of_le_left hC_coarse0))
  refine ⟨C, hC_pos, fun j ↦ ?_⟩
  rw [pointwiseWaveletLeader_le_iff hfB hψ.isRapidDecay_psi.integrable]
  intro j' k' hsub
  rcases le_or_gt (δ / 2) (3 * (2 : ℝ) ^ (-(j : ℤ))) with hcoarse | hfine
  · refine (abs_waveletCoeff_le_coarse hδ_pos hh hfB hψ.isRapidDecay_psi.integrable k'
      hcoarse).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
  · have hjj' : j ≤ j' + 1 := le_add_one_of_dyadicCube_subset_threeDyadicCube hsub
    have hdist_3 : |(k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) - x₀| < 3 * (2 : ℝ) ^ (-(j : ℤ)) :=
      abs_sub_lt_of_mem_threeDyadicCube (hsub (left_mem_dyadicCube j' k'))
        (dyadicCube_subset_threeDyadicCube j (dyadicIndex j x₀) (mem_dyadicCube_dyadicIndex j x₀))
    have hdist_δ : |(k' : ℝ) * (2 : ℝ) ^ (-(j' : ℤ)) - x₀| < δ / 2 := hdist_3.trans hfine
    rw [waveletCoeff_eq_integral_shift]
    by_cases hint_f : Integrable (fun u : ℝ ↦ f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) * ψ u) volume
    · have hint_P : Integrable
          (fun u : ℝ ↦ P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) * ψ u) volume :=
        integrable_polynomial_shift_mul_psi hψ P ((2 : ℝ) ^ (-(j' : ℤ))) (k' : ℝ)
      have hP_zero : ∫ u : ℝ, P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) * ψ u = 0 := by
        simpa [waveletCoeff_eq_integral_shift] using
          waveletCoeff_polynomial_eq_zero hψ hdeg_r j' k'
      have hint_diff : Integrable (fun u : ℝ ↦
          (f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) - P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k'))) *
            ψ u) volume :=
        (hint_f.sub hint_P).congr (.of_forall fun u ↦ (sub_mul _ _ _).symm)
      have heq_sub : ∫ u : ℝ, f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) * ψ u =
          ∫ u : ℝ, (f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) -
            P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k'))) * ψ u := by
        simp_rw [sub_mul]
        rw [integral_sub hint_f hint_P, hP_zero, sub_zero]
      let g₁ : ℝ → ℝ := fun u ↦ C₀ * (3 : ℝ) ^ h * ((1 + |u|) ^ h * |ψ u|)
      let g₂ : ℝ → ℝ := fun u ↦
        (B + C_P) * (4 / δ) ^ N * ((1 + |u|) ^ ((N + r : ℕ) : ℝ) * |ψ u|)
      have hg₁_int : Integrable g₁ volume :=
        (hψ.isRapidDecay_psi.integrable_one_add_abs_rpow_mul h).const_mul (C₀ * (3 : ℝ) ^ h)
      have hg₂_int : Integrable g₂ volume :=
        (hψ.isRapidDecay_psi.integrable_one_add_abs_rpow_mul ((N + r : ℕ) : ℝ)).const_mul
          ((B + C_P) * (4 / δ) ^ N)
      have hpt_bd : ∀ u : ℝ, |(f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) -
            P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k'))) * ψ u| ≤
          (2 : ℝ) ^ (-h * (j : ℝ)) * (g₁ u + g₂ u) := fun u ↦ by
        rcases lt_or_ge |(2 : ℝ) ^ (-(j' : ℤ)) * (u + k') - x₀| δ with hnear | hfar
        · have h1 := near_pointwise_bound ψ hh hjj' hdist_3.le (hP _ hnear) hC₀_pos.le
          have hg₂0 : 0 ≤ (2 : ℝ) ^ (-h * (j : ℝ)) * g₂ u := by positivity
          exact h1.trans (by
            rw [mul_add]
            exact le_trans (le_of_eq (by dsimp only [g₁]; ring)) (le_add_of_nonneg_right hg₂0))
        · have h2 := far_pointwise_bound ψ h hB0 hδ_pos hdeg_r hfB hjj' hdist_δ hfar
          have hg₁0 : 0 ≤ (2 : ℝ) ^ (-h * (j : ℝ)) * g₁ u := by positivity
          exact h2.trans (by
            rw [mul_add]
            exact le_trans (le_of_eq (by dsimp only [g₂, C_P, N]; ring))
              (le_add_of_nonneg_left hg₁0))
      rw [heq_sub]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ u : ℝ, |(f ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k')) -
              P.eval ((2 : ℝ) ^ (-(j' : ℤ)) * (u + k'))) * ψ u|
          ≤ ∫ u : ℝ, (2 : ℝ) ^ (-h * (j : ℝ)) * (g₁ u + g₂ u) :=
            integral_mono hint_diff.abs ((hg₁_int.add hg₂_int).const_mul _) hpt_bd
        _ = (2 : ℝ) ^ (-h * (j : ℝ)) * ((∫ u : ℝ, g₁ u) + ∫ u : ℝ, g₂ u) := by
            rw [integral_const_mul, integral_add hg₁_int hg₂_int]
        _ = (C_near + C_far) * (2 : ℝ) ^ (-h * (j : ℝ)) := by
            have hg₁_eq : ∫ u : ℝ, g₁ u = C_near := integral_const_mul _ _
            have hg₂_eq : ∫ u : ℝ, g₂ u = C_far := integral_const_mul _ _
            rw [hg₁_eq, hg₂_eq, mul_comm]
        _ ≤ C * (2 : ℝ) ^ (-h * (j : ℝ)) := mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    · rw [integral_undef hint_f, abs_zero]
      exact mul_nonneg hC_pos.le (by positivity)

/-! ### 5. Positive and Sharpness Witnesses -/

/-- Every wavelet coefficient of a constant function vanishes for an `r`-smooth orthonormal wavelet
basis. -/
theorem waveletCoeff_const_eq_zero {φ ψ : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) (c : ℝ) (j : ℕ) (k : ℤ) :
    waveletCoeff ψ (fun _ ↦ c) j k = 0 := by
  simpa using waveletCoeff_polynomial_eq_zero hψ (P := Polynomial.C c) (by simp) j k

/-- Positive witness: every wavelet leader of a constant function vanishes. -/
theorem waveletLeader_const_eq_zero {φ ψ : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) (c : ℝ) (j : ℕ) (k : ℤ) :
    waveletLeader ψ (fun _ ↦ c) j k = 0 :=
  waveletLeader_eq_zero_of_coeff_eq_zero fun j' k' ↦ waveletCoeff_const_eq_zero hψ c j' k'

/-- Positive witness: every pointwise wavelet leader of a constant function vanishes. -/
theorem pointwiseWaveletLeader_const_eq_zero {φ ψ : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) (c : ℝ) (j : ℕ) (x₀ : ℝ) :
    pointwiseWaveletLeader ψ (fun _ ↦ c) j x₀ = 0 :=
  waveletLeader_const_eq_zero hψ c j (dyadicIndex j x₀)

/-- At scale `0` and shift `0`, `waveletAtom ψ 0 0` equals `ψ`. -/
theorem waveletAtom_zero_zero (ψ : ℝ → ℝ) : waveletAtom ψ 0 0 = ψ := by
  ext x; simp [waveletAtom_apply]

/-- For any orthonormal wavelet basis `(\varphi, \psi)`, the coefficient `waveletCoeff ψ ψ 0 0`
equals `1`. -/
theorem waveletCoeff_psi_self {φ ψ : ℝ → ℝ} (hψ : IsOrthonormalWaveletBasis φ ψ) :
    waveletCoeff ψ ψ 0 0 = 1 := by
  have hmem : MemLp ψ 2 volume := hψ.memLp_psi_zero
  have hmem00 : MemLp (waveletPsi ψ 0 0) 2 volume := hψ.memLp_psi 0 0
  have heq : hmem.toLp ψ = hmem00.toLp (waveletPsi ψ 0 0) := by
    rw [Lp.ext_iff]
    filter_upwards [hmem.coeFn_toLp, hmem00.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, waveletPsi_apply]
    simp
  rw [waveletCoeff_eq_inner hmem hmem00, heq, hψ.inner_psi_psi 0 0 0 0]
  norm_num

/-- Sharpness witness: for any `r`-smooth orthonormal wavelet basis `(\varphi, \psi)`, `ψ` itself
has `1 ≤ waveletLeader ψ ψ 0 0`. -/
theorem one_le_waveletLeader_psi {φ ψ : ℝ → ℝ} {r : ℕ} (hψ : IsSmoothWaveletBasis φ ψ r) :
    1 ≤ waveletLeader ψ ψ 0 0 := by
  obtain ⟨B, _, hB⟩ := hψ.isRapidDecay_psi.bdd
  calc (1 : ℝ) = |waveletCoeff ψ ψ 0 0| := by
        rw [waveletCoeff_psi_self hψ.isOrthonormalWaveletBasis, abs_one]
    _ ≤ waveletLeader ψ ψ 0 0 :=
      abs_waveletCoeff_le_waveletLeader_self hB hψ.isRapidDecay_psi.integrable 0 0

/-- Sharpness witness: for any `r`-smooth orthonormal wavelet basis `(\varphi, \psi)`, `ψ` satisfies
`1 ≤ pointwiseWaveletLeader ψ ψ 0 0` (and for `1 ≤ r`, `ψ` satisfies `IsPointwiseHolderAt ψ r 0`
so the direct wavelet leader estimate applies non-vacuously). -/
theorem one_le_pointwiseWaveletLeader_psi {φ ψ : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) :
    1 ≤ pointwiseWaveletLeader ψ ψ 0 0 := by
  rw [pointwiseWaveletLeader_def, dyadicIndex_zero, Int.floor_zero]
  exact one_le_waveletLeader_psi hψ

/-- When `1 ≤ r`, the mother wavelet `ψ` of an `r`-smooth orthonormal wavelet basis satisfies
`IsPointwiseHolderAt ψ r x₀` at every `x₀ : ℝ`. -/
theorem isPointwiseHolderAt_psi_of_one_le {φ ψ : ℝ → ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hψ : IsSmoothWaveletBasis φ ψ r) (x₀ : ℝ) :
    IsPointwiseHolderAt ψ r x₀ :=
  (hψ.isRapidDecay_psi.contDiff.contDiffAt).isPointwiseHolderAt hr

end

end PaperLib.MeasureTheory
