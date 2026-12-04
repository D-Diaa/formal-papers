/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Analytic.DenjoyCarleman.BangDegree

import PaperLib.Analysis.Calculus.GevreyBump.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bang's Flat-Point Decay Estimate and Tail Counting

This module develops extended-real reciprocal tail sums (`PaperLib.DenjoyCarleman.weightTailSum`),
the inverse tail-counting function (`PaperLib.DenjoyCarleman.weightTailIndex`), extended dyadic
powers (`PaperLib.DenjoyCarleman.twoPowNeg`), Bang's one-dimensional flat-point decay lemma in both
open-interval (`iteratedDeriv`) and within-interval (`iteratedDerivWithin`) forms, smooth
zero-extension at a flat point, two-sided Denjoy–Carleman flat-point decay, and Bang
quasianalyticity.

## Main definitions

* **Tail sums, tail index, and extended dyadic powers**: `PaperLib.DenjoyCarleman.weightTailSum`,
  `PaperLib.DenjoyCarleman.weightTailIndex`, `PaperLib.DenjoyCarleman.twoPowNeg`.
* **Smooth zero-extension at a flat point**: `PaperLib.DenjoyCarleman.flatZeroExtend`.

## Main results

* **Tail sums, tail index, and extended dyadic powers**:
  `PaperLib.DenjoyCarleman.weightTailSum_nat`, `PaperLib.DenjoyCarleman.lt_weightTailSum_nat_iff`,
  `PaperLib.DenjoyCarleman.weightTailSum_one_eq_top_iff_isQuasianalyticWeight`,
  `PaperLib.DenjoyCarleman.le_weightTailIndex_iff`, `PaperLib.DenjoyCarleman.twoPowNeg_zero`,
  `PaperLib.DenjoyCarleman.twoPowNeg_coe`, `PaperLib.DenjoyCarleman.twoPowNeg_top`,
  `PaperLib.DenjoyCarleman.twoPowNeg_antitone`.
* **Bang's flat-point decay lemma**:
  `PaperLib.DenjoyCarleman.abs_le_mul_twoPowNeg_of_flat_one_sided`,
  `PaperLib.DenjoyCarleman.abs_le_mul_twoPowNeg_of_flat_one_sided_within`.
* **Smooth zero-extension at a flat point**:
  `PaperLib.DenjoyCarleman.contDiffOn_flatZeroExtend_Icc`,
  `PaperLib.DenjoyCarleman.contDiffOn_flatZeroExtend_Ioo`,
  `PaperLib.DenjoyCarleman.iteratedDeriv_flatZeroExtend_eq`,
  `PaperLib.DenjoyCarleman.abs_iteratedDeriv_flatZeroExtend_le`.
* **Two-sided flat-point decay & Bang quasianalyticity**:
  `PaperLib.DenjoyCarleman.exists_abs_le_mul_twoPowNeg_of_zeroOrderWithin_eq_top`,
  `PaperLib.DenjoyCarleman.eq_zero_of_isQuasianalyticWeight_of_zeroOrderWithin_eq_top`,
  `PaperLib.DenjoyCarleman.eq_zero_of_isDenjoyCarlemanOn_id_of_zeroOrderWithin_eq_top`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, 2003, doi:10.1007/978-3-642-61497-2.
* S. G. Krantz and H. R. Parks, *A Primer of Real Analytic Functions*, Birkhäuser, 2002,
  doi:10.1007/978-0-8176-8134-0.
* V. Thilliez, "On quasianalytic local rings", *Expositiones Mathematicae* 26 (2008), no. 1,
  1–23, doi:10.1016/j.exmath.2007.04.001.
* E. Bierstone and P. D. Milman, "Resolution of singularities in Denjoy–Carleman classes",
  *Selecta Mathematica* 10 (2004), 1–28, doi:10.1007/s00029-004-0327-0.
-/

public section

open Filter Finset Set MeasureTheory intervalIntegral
open scoped ContDiff ENNReal Pointwise Topology

namespace PaperLib.DenjoyCarleman

/-! ### 1. Extended-Real Reciprocal Tail Sum, Tail-Counting Index, and Extended Dyadic Powers -/

/-- Extended-real reciprocal tail sum
$T_\mu(x) := \sum_{j \ge 1,\, j \ge x} \max(0, \mu_j^{-1}) \in [0, \infty]$. -/
@[expose] noncomputable def weightTailSum (μ : ℕ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : {j : ℕ // 1 ≤ j ∧ x ≤ (j : ℝ)}, ENNReal.ofReal (μ j.1)⁻¹

/-- Definitional unfolding of `weightTailSum`. -/
lemma weightTailSum_def (μ : ℕ → ℝ) (x : ℝ) :
    weightTailSum μ x = ∑' j : {j : ℕ // 1 ≤ j ∧ x ≤ (j : ℝ)}, ENNReal.ofReal (μ j.1)⁻¹ :=
  rfl

private lemma weightTailSum_eq_tsum_ite (μ : ℕ → ℝ) (x : ℝ) :
    weightTailSum μ x =
      ∑' j : ℕ, if 1 ≤ j ∧ x ≤ (j : ℝ) then ENNReal.ofReal (μ j)⁻¹ else 0 := by
  classical
  change (∑' j : ({j : ℕ | 1 ≤ j ∧ x ≤ (j : ℝ)} : Set ℕ), ENNReal.ofReal (μ j.1)⁻¹) = _
  rw [_root_.tsum_subtype {j : ℕ | 1 ≤ j ∧ x ≤ (j : ℝ)} (fun j ↦ ENNReal.ofReal (μ j)⁻¹)]
  exact tsum_congr fun j ↦ by simp [Set.indicator]

/-- Evaluation of `weightTailSum` at a positive integer $\ell \ge 1$ as the tail series starting at
$\ell$. -/
@[simp, grind =]
lemma weightTailSum_nat (μ : ℕ → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    weightTailSum μ (ℓ : ℝ) = ∑' k : ℕ, ENNReal.ofReal (μ (ℓ + k))⁻¹ := by
  let e : ℕ ≃ {j : ℕ // 1 ≤ j ∧ (ℓ : ℝ) ≤ (j : ℝ)} :=
    { toFun := fun k ↦ ⟨ℓ + k, by omega, by exact_mod_cast Nat.le_add_right ℓ k⟩
      invFun := fun j ↦ j.1 - ℓ
      left_inv := fun k ↦ by dsimp only; omega
      right_inv := fun j ↦ Subtype.ext (by
        have hj : ℓ ≤ j.1 := Nat.cast_le.mp j.2.2
        dsimp only; omega) }
  rw [weightTailSum_def]
  exact (e.tsum_eq fun j ↦ ENNReal.ofReal (μ j.1)⁻¹).symm

/-- Antitonicity of `weightTailSum` in the threshold $x \in \mathbb{R}$. -/
lemma weightTailSum_antitone (μ : ℕ → ℝ) : Antitone (weightTailSum μ) := by
  intro x y hxy
  rw [weightTailSum_eq_tsum_ite, weightTailSum_eq_tsum_ite]
  refine tsum_le_tsum (fun j ↦ ?_)
  split_ifs with hy hx
  · exact le_rfl
  · exact absurd ⟨hy.1, le_trans hxy hy.2⟩ hx
  · exact zero_le
  · exact le_rfl

/-- Scaling behavior of `weightTailSum` under positive scaling $r \mu$ ($r > 0$). -/
lemma weightTailSum_scale (μ : ℕ → ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    weightTailSum (fun j ↦ r * μ j) x = ENNReal.ofReal r⁻¹ * weightTailSum μ x := by
  rw [weightTailSum_def, weightTailSum_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]

/-- Monotonicity of `weightTailSum` in the weight sequence when both weights are positive. -/
lemma weightTailSum_anti_weight {μ₁ μ₂ : ℕ → ℝ} (hμ₁ : ∀ j, 1 ≤ j → 0 < μ₁ j)
    (hle : ∀ j, 1 ≤ j → μ₁ j ≤ μ₂ j) (x : ℝ) :
    weightTailSum μ₂ x ≤ weightTailSum μ₁ x := by
  rw [weightTailSum_def, weightTailSum_def]
  refine tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal ?_
  exact inv_anti₀ (hμ₁ j.1 j.2.1) (hle j.1 j.2.1)

private lemma ofReal_sum_Icc_tail {μ : ℕ → ℝ} {ℓ m : ℕ} (hpos : ∀ j, ℓ ≤ j → 0 < μ j) :
    ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (μ (ℓ + k))⁻¹ =
      ENNReal.ofReal (∑ j ∈ Finset.Icc ℓ (ℓ + m), (μ j)⁻¹) := by
  rw [ENNReal.ofReal_sum_of_nonneg
    (fun j hj ↦ inv_nonneg.mpr (hpos j (Finset.mem_Icc.mp hj).1).le)]
  refine Finset.sum_bij (fun k _ ↦ ℓ + k)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right ℓ k, by
      have := Finset.mem_range.mp hk; omega⟩)
    (fun k₁ _ k₂ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - ℓ, Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp hj; omega), by
      have := Finset.mem_Icc.mp hj; omega⟩)
    (fun _ _ ↦ rfl)

/-- Strict lower-bound characterization for `weightTailSum` at $\ell \ge 1$ against a real
threshold $b$: `ENNReal.ofReal b < weightTailSum μ ℓ` iff some finite partial sum
$\sum_{j=\ell}^n \mu_j^{-1}$ strictly exceeds $b$ (when $\mu_j > 0$ for $j \ge \ell$). -/
theorem lt_weightTailSum_nat_iff {μ : ℕ → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hpos : ∀ j, ℓ ≤ j → 0 < μ j) (b : ℝ) :
    ENNReal.ofReal b < weightTailSum μ (ℓ : ℝ) ↔
      ∃ n : ℕ, ℓ ≤ n ∧ b < ∑ j ∈ Finset.Icc ℓ n, (μ j)⁻¹ := by
  rw [weightTailSum_nat μ hℓ, ENNReal.tsum_eq_iSup_nat]
  constructor
  · intro hlt
    obtain ⟨m, hm⟩ := lt_iSup_iff.mp hlt
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty] at hm
      exact absurd hm (not_lt.mpr bot_le)
    | succ m =>
      refine ⟨ℓ + m, Nat.le_add_right ℓ m, ?_⟩
      rw [ofReal_sum_Icc_tail hpos] at hm
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp hm).1
  · rintro ⟨n, hn, hbn⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ℓ + m := ⟨n - ℓ, by omega⟩
    refine lt_iSup_iff.mpr ⟨m + 1, ?_⟩
    rw [ofReal_sum_Icc_tail hpos]
    have hpos_sum : 0 < ∑ j ∈ Finset.Icc ℓ (ℓ + m), (μ j)⁻¹ := by
      have hmem : ℓ ∈ Finset.Icc ℓ (ℓ + m) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right ℓ m⟩
      exact lt_of_lt_of_le (inv_pos.mpr (hpos ℓ le_rfl))
        (Finset.single_le_sum (fun j hj ↦ inv_nonneg.mpr (hpos j (Finset.mem_Icc.mp hj).1).le)
          hmem)
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mpr hbn

/-- For an admissible weight $\mu$, $T_\mu(1) = \infty$ if and only if $\mu$ is quasianalytic. -/
theorem weightTailSum_one_eq_top_iff_isQuasianalyticWeight {μ : ℕ → ℝ}
    (hμ : IsAdmissibleWeight μ) :
    weightTailSum μ 1 = ⊤ ↔ IsQuasianalyticWeight μ := by
  have h1 : weightTailSum μ 1 = weightTailSum μ ((1 : ℕ) : ℝ) := by norm_num
  rw [h1, isQuasianalyticWeight_iff_unbounded hμ, eq_top_iff]
  constructor
  · intro htop B
    have hlt : ENNReal.ofReal B < weightTailSum μ ((1 : ℕ) : ℝ) :=
      lt_of_lt_of_le ENNReal.ofReal_lt_top htop
    obtain ⟨n, _, hn⟩ := (lt_weightTailSum_nat_iff le_rfl (fun j hj ↦ hμ.pos hj) B).mp hlt
    exact ⟨n, hn⟩
  · intro hunb
    refine le_of_forall_lt fun a ha ↦ ?_
    obtain ⟨k, hk⟩ := hunb (max a.toReal 0)
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      subst hk'
      simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty] at hk
      linarith [le_max_right a.toReal 0]
    have hlt := (lt_weightTailSum_nat_iff le_rfl (fun j hj ↦ hμ.pos hj) a.toReal).mpr
      ⟨k, hk1, lt_of_le_of_lt (le_max_left a.toReal 0) hk⟩
    rwa [ENNReal.ofReal_toReal ha.ne] at hlt

/-- If $\mu$ is quasianalytic, then $T_\mu(\ell) = \infty$ for every $\ell \ge 1$. -/
lemma weightTailSum_nat_eq_top_of_isQuasianalyticWeight {μ : ℕ → ℝ}
    (hμ : IsQuasianalyticWeight μ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    weightTailSum μ (ℓ : ℝ) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  have hunb := (isQuasianalyticWeight_iff_unbounded hμ.admissible).mp hμ
  let prefixSum : ℝ := ∑ j ∈ Finset.Icc 1 (ℓ - 1), (μ j)⁻¹
  obtain ⟨n, hn⟩ := hunb (prefixSum + max a.toReal 0)
  have hn_ge : ℓ ≤ n := by
    by_contra hlt; push Not at hlt
    have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (ℓ - 1) := Finset.Icc_subset_Icc_right (by omega)
    have hle : ∑ j ∈ Finset.Icc 1 n, (μ j)⁻¹ ≤ prefixSum :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
        inv_nonneg.mpr (hμ.admissible.nonneg (Finset.mem_Icc.mp hi).1)
    linarith [le_max_right a.toReal 0]
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (ℓ - 1) ∪ Finset.Icc ℓ n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (ℓ - 1)) (Finset.Icc ℓ n) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_eq : ∑ j ∈ Finset.Icc 1 n, (μ j)⁻¹ =
      prefixSum + ∑ j ∈ Finset.Icc ℓ n, (μ j)⁻¹ := by
    rw [hsplit, Finset.sum_union hdisj]
  have htail_gt : a.toReal < ∑ j ∈ Finset.Icc ℓ n, (μ j)⁻¹ := by
    linarith [le_max_left a.toReal 0]
  have hpos_tail : ∀ j, ℓ ≤ j → 0 < μ j := fun j hj ↦ hμ.admissible.pos (le_trans hℓ hj)
  have hlt := (lt_weightTailSum_nat_iff hℓ hpos_tail a.toReal).mpr ⟨n, hn_ge, htail_gt⟩
  rwa [ENNReal.ofReal_toReal ha.ne] at hlt

/-- Inverse tail-counting function
$N_\mu(r) := \sup \{ N \in \mathbb{N} : N \ge 1 \text{ and } T_\mu(N) \ge r \}$
in $\mathbb{N}_\infty$. -/
@[expose] noncomputable def weightTailIndex (μ : ℕ → ℝ) (r : ℝ) : ℕ∞ :=
  sSup {(N : ℕ∞) |
    ∃ n : ℕ, N = (n : ℕ∞) ∧ 1 ≤ n ∧ ENNReal.ofReal r ≤ weightTailSum μ (n : ℝ)}

/-- Definitional unfolding of `weightTailIndex`. -/
lemma weightTailIndex_def (μ : ℕ → ℝ) (r : ℝ) :
    weightTailIndex μ r =
      sSup {(N : ℕ∞) |
        ∃ n : ℕ, N = (n : ℕ∞) ∧ 1 ≤ n ∧ ENNReal.ofReal r ≤ weightTailSum μ (n : ℝ)} :=
  rfl

/-- Exact order characterization of `weightTailIndex`: for every $n \ge 1$,
`(n : ℕ∞) ≤ weightTailIndex μ r` holds if and only if `ENNReal.ofReal r ≤ weightTailSum μ n`. -/
@[simp, grind =]
theorem le_weightTailIndex_iff (μ : ℕ → ℝ) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ weightTailIndex μ r ↔ ENNReal.ofReal r ≤ weightTailSum μ (n : ℝ) := by
  constructor
  · intro hle
    by_contra hnot
    have hub : ∀ N ∈ {(N : ℕ∞) | ∃ m : ℕ, N = (m : ℕ∞) ∧ 1 ≤ m ∧
        ENNReal.ofReal r ≤ weightTailSum μ (m : ℝ)}, N ≤ ((n - 1 : ℕ) : ℕ∞) := by
      rintro N ⟨m, rfl, hm, hTm⟩
      rw [Nat.cast_le]
      by_contra hgt
      have hmn : n ≤ m := by omega
      have hanti : weightTailSum μ (m : ℝ) ≤ weightTailSum μ (n : ℝ) :=
        weightTailSum_antitone μ (by exact_mod_cast hmn)
      exact hnot (le_trans hTm hanti)
    have hle_pred : weightTailIndex μ r ≤ ((n - 1 : ℕ) : ℕ∞) := sSup_le hub
    have hns := Nat.cast_le.mp (le_trans hle hle_pred)
    omega
  · intro hle
    exact le_sSup ⟨n, rfl, hn, hle⟩

/-- Antitonicity of `weightTailIndex` in $r \in \mathbb{R}$. -/
lemma weightTailIndex_antitone (μ : ℕ → ℝ) : Antitone (weightTailIndex μ) := by
  intro r s hrs
  refine sSup_le ?_
  rintro N ⟨n, rfl, hn, hTn⟩
  exact le_sSup ⟨n, rfl, hn, le_trans (ENNReal.ofReal_le_ofReal hrs) hTn⟩

/-- For a quasianalytic weight $\mu$ and any $r \in \mathbb{R}$, `weightTailIndex μ r = ⊤`. -/
lemma weightTailIndex_eq_top_of_isQuasianalyticWeight {μ : ℕ → ℝ}
    (hμ : IsQuasianalyticWeight μ) (r : ℝ) :
    weightTailIndex μ r = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  induction a using ENat.recTopCoe with
  | top => exact absurd ha (lt_irrefl ⊤)
  | coe m =>
    have hm1 : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self m)
    refine lt_of_lt_of_le hm1 ((le_weightTailIndex_iff μ r (by omega : 1 ≤ m + 1)).mpr ?_)
    rw [weightTailSum_nat_eq_top_of_isQuasianalyticWeight hμ (by omega : 1 ≤ m + 1)]
    exact le_top

/-- Extended dyadic power $n \mapsto 2^{-n}$ on $\mathbb{N}_\infty$, with $2^{-\infty} = 0$. -/
@[expose] noncomputable def twoPowNeg : ℕ∞ → ℝ :=
  ENat.recTopCoe (C := fun _ ↦ ℝ) 0 (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹)

/-- Definitional unfolding of `twoPowNeg`. -/
lemma twoPowNeg_def (n : ℕ∞) :
    twoPowNeg n = ENat.recTopCoe (C := fun _ ↦ ℝ) 0 (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) n :=
  rfl

@[simp, grind =]
lemma twoPowNeg_zero : twoPowNeg 0 = 1 := by
  rw [twoPowNeg_def, ENat.recTopCoe_zero]; norm_num

@[simp, grind =]
lemma twoPowNeg_coe (n : ℕ) : twoPowNeg (n : ℕ∞) = ((2 : ℝ) ^ n)⁻¹ := rfl

@[simp, grind =]
lemma twoPowNeg_top : twoPowNeg ⊤ = 0 := rfl

@[simp]
lemma twoPowNeg_nonneg (n : ℕ∞) : 0 ≤ twoPowNeg n := by
  induction n using ENat.recTopCoe with
  | top => simp
  | coe k => rw [twoPowNeg_coe]; positivity

/-- Antitonicity of `twoPowNeg` on $\mathbb{N}_\infty$. -/
lemma twoPowNeg_antitone : Antitone twoPowNeg := by
  intro a b hab
  induction a using ENat.recTopCoe with
  | top =>
    have hb : b = ⊤ := top_le_iff.mp hab
    subst hb; exact le_rfl
  | coe m =>
    induction b using ENat.recTopCoe with
    | top => simp
    | coe n =>
      rw [twoPowNeg_coe, twoPowNeg_coe]
      have hmn : m ≤ n := Nat.cast_le.mp hab
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hmn)

lemma twoPowNeg_add (a b : ℕ∞) : twoPowNeg (a + b) = twoPowNeg a * twoPowNeg b := by
  induction a using ENat.recTopCoe with
  | top => simp
  | coe m =>
    induction b using ENat.recTopCoe with
    | top => simp
    | coe n =>
      rw [← Nat.cast_add, twoPowNeg_coe, twoPowNeg_coe, twoPowNeg_coe, pow_add, mul_inv]

/-! ### 2. Bang's One-Dimensional Flat-Point Decay Lemma -/

private lemma abs_iteratedDerivWithin_le_of_flat_grid {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-r) r))
    (hzero : ∀ y ∈ Set.Ioc (-r) 0, g y = 0)
    {A : ℕ → ℝ} (hA_pos : ∀ n, 0 < A n)
    (hbound : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-r) r, |iteratedDerivWithin n g (Set.Ioo (-r) r) y| ≤ A n)
    (hη_mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → A i / A (i - 1) ≤ A j / A (j - 1))
    {x : ℝ} (hx0 : 0 < x) (hxr : x < r) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hS : 4 * x ≤ ∑ j ∈ Finset.Icc ℓ n, (A j / A (j - 1))⁻¹) :
    |g x| ≤ A 0 * ((2 : ℝ) ^ ℓ)⁻¹ := by
  let η : ℕ → ℝ := fun j ↦ A j / A (j - 1)
  have hη_pos : ∀ j : ℕ, 0 < η j := fun j ↦ div_pos (hA_pos j) (hA_pos (j - 1))
  let S : ℝ := ∑ j ∈ Finset.Icc ℓ n, (η j)⁻¹
  have hS_pos : 0 < S := lt_of_lt_of_le (by linarith) hS
  let a : ℝ := x / S
  have ha_pos : 0 < a := div_pos hx0 hS_pos
  have ha_le : a ≤ 1 / 4 := by
    rw [div_le_iff₀ hS_pos]
    linarith
  let t : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.Icc j n, a / η i
  have ht_succ : ∀ j : ℕ, j ≤ n → t j = t (j + 1) + a / η j := fun j hjn ↦ by
    have hsplit : Finset.Icc j n = insert j (Finset.Icc (j + 1) n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [t]
    rw [hsplit, Finset.sum_insert (by simp)]
    ring
  have ht_n1 : t (n + 1) = 0 := by
    simp only [t, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self n), Finset.sum_empty]
  have ht_ell : t ℓ = x := by
    simp only [t]
    have hsum_t : ∑ i ∈ Finset.Icc ℓ n, a / η i = a * S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv]
    rw [hsum_t]
    dsimp only [a]
    field_simp
  have ht_nonneg : ∀ j : ℕ, 0 ≤ t j := fun j ↦
    Finset.sum_nonneg fun i _ ↦ div_nonneg ha_pos.le (hη_pos i).le
  have ht_anti : ∀ j k : ℕ, j ≤ k → t k ≤ t j := fun j k hjk ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hjk)
      fun i _ _ ↦ div_nonneg ha_pos.le (hη_pos i).le
  have ht_le_x : ∀ j : ℕ, ℓ ≤ j → t j ≤ x := fun j hℓj ↦ by
    rw [← ht_ell]; exact ht_anti ℓ j hℓj
  let I : ℕ → Set ℝ := fun q ↦ if q ≤ n then Set.Icc (t (q + 1)) (t q) else Set.Ioo (-r) 0 ∪ {0}
  have hI_sub : ∀ q : ℕ, ℓ ≤ q → q ≤ n + 1 → I q ⊆ Set.Ioo (-r) r := by
    intro q hℓq hqn y hy
    by_cases hq : q ≤ n
    · simp only [I, hq, ↓reduceIte, Set.mem_Icc] at hy
      have hy0 : 0 ≤ y := le_trans (ht_nonneg (q + 1)) hy.1
      have hyx : y ≤ x := le_trans hy.2 (ht_le_x q hℓq)
      exact ⟨by linarith, lt_of_le_of_lt hyx hxr⟩
    · simp only [I, hq, ↓reduceIte, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff] at hy
      rcases hy with ⟨hy1, hy2⟩ | rfl
      · exact ⟨hy1, by linarith⟩
      · exact ⟨by linarith, hr⟩
  have hderiv_nonpos : ∀ p : ℕ, ∀ y ∈ Set.Ioo (-r) 0 ∪ ({0} : Set ℝ),
      iteratedDerivWithin p g (Set.Ioo (-r) r) y = 0 := by
    intro p y hy
    have hg_cont : ContinuousOn (iteratedDerivWithin p g (Set.Ioo (-r) r)) (Set.Ioo (-r) r) :=
      hg.continuousOn_iteratedDerivWithin (by simp) isOpen_Ioo.uniqueDiffOn
    have hIoo_zero : Set.EqOn (iteratedDerivWithin p g (Set.Ioo (-r) r)) (fun _ ↦ 0)
        (Set.Ioo (-r) 0) := fun z hz ↦ by
      have hev : g =ᶠ[𝓝[Set.Ioo (-r) r] z] (fun _ ↦ (0 : ℝ)) := by
        have hmem : Set.Ioo (-r) 0 ∈ 𝓝[Set.Ioo (-r) r] z :=
          nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hz)
        filter_upwards [hmem] with w hw
        exact hzero w ⟨hw.1, hw.2.le⟩
      rw [hev.iteratedDerivWithin_eq (hzero z ⟨hz.1, hz.2.le⟩), iteratedDerivWithin_const]
      split_ifs <;> rfl
    rcases hy with hy_ioo | rfl
    · exact hIoo_zero hy_ioo
    · have h0_in : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr⟩
      have hcont0 : ContinuousAt (iteratedDerivWithin p g (Set.Ioo (-r) r)) 0 :=
        (hg_cont.continuousWithinAt h0_in).continuousAt (isOpen_Ioo.mem_nhds h0_in)
      have h0_cl : (0 : ℝ) ∈ closure (Set.Ioo (-r) 0) := by
        rw [closure_Ioo (by linarith : (-r : ℝ) ≠ 0)]
        exact ⟨by linarith, le_rfl⟩
      have hne : (𝓝[Set.Ioo (-r) 0] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp h0_cl
      have hlim1 : Tendsto (iteratedDerivWithin p g (Set.Ioo (-r) r)) (𝓝[Set.Ioo (-r) 0] 0)
          (𝓝 (iteratedDerivWithin p g (Set.Ioo (-r) r) 0)) :=
        hcont0.continuousWithinAt.tendsto
      have hlim2 : Tendsto (iteratedDerivWithin p g (Set.Ioo (-r) r)) (𝓝[Set.Ioo (-r) 0] 0)
          (𝓝 0) :=
        (tendsto_const_nhds (x := (0 : ℝ))).congr'
          (eventually_nhdsWithin_of_forall fun _ hy ↦ (hIoo_zero hy).symm)
      exact tendsto_nhds_unique hlim1 hlim2
  have hclaim : ∀ d : ℕ, ℓ ≤ n + 1 - d →
      ∀ p ≤ n + 1 - d, ∀ y ∈ I (n + 1 - d),
        |iteratedDerivWithin p g (Set.Ioo (-r) r) y| ≤ (2 * a) ^ (n + 1 - d - p) * A p := by
    intro d
    induction d with
    | zero =>
      intro _ p hp y hy
      simp only [Nat.sub_zero] at hy ⊢
      have hnot : ¬ n + 1 ≤ n := by omega
      simp only [I, hnot, ↓reduceIte] at hy
      rw [hderiv_nonpos p y hy, abs_zero]
      exact mul_nonneg (pow_nonneg (by linarith) _) (hA_pos p).le
    | succ d ih =>
      intro hℓq p hp
      set q := n + 1 - (d + 1)
      have hqn : q ≤ n := by omega
      have hq1_le : ℓ ≤ n + 1 - d := by omega
      have hIH_outer := ih hq1_le
      have hq_succ : q + 1 = n + 1 - d := by omega
      have hinner : ∀ k : ℕ, k ≤ q → ∀ y ∈ I q,
          |iteratedDerivWithin (q - k) g (Set.Ioo (-r) r) y| ≤ (2 * a) ^ k * A (q - k) := by
        intro k
        induction k with
        | zero =>
          intro _ y hy
          simp only [Nat.sub_zero, pow_zero, one_mul]
          exact hbound q y (hI_sub q hℓq (by omega) hy)
        | succ k ih_in =>
          intro hk y hy
          set p' := q - (k + 1)
          have hp'_succ : p' + 1 = q - k := by omega
          have hp'_lt : p' < q := by omega
          have hy_Icc : y ∈ Set.Icc (t (q + 1)) (t q) := by
            simpa [I, hqn] using hy
          have htq1_in_Iq1 : t (q + 1) ∈ I (q + 1) := by
            by_cases hq1n : q + 1 ≤ n
            · simp only [I, hq1n, ↓reduceIte, Set.mem_Icc]
              exact ⟨ht_anti (q + 1) (q + 2) (Nat.le_succ _), le_rfl⟩
            · have hqn_eq : q = n := by omega
              have hnot : ¬ q + 1 ≤ n := by omega
              simp only [I, hnot, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff]
              exact Or.inr (by rw [hqn_eq]; exact ht_n1)
          have htq1_bound : |iteratedDerivWithin p' g (Set.Ioo (-r) r) (t (q + 1))| ≤
              (2 * a) ^ (k + 2) * A p' := by
            have h1 := hIH_outer p' (by omega) (t (q + 1)) (hq_succ ▸ htq1_in_Iq1)
            have hexp : n + 1 - d - p' = k + 2 := by omega
            rwa [hexp] at h1
          have hsub_Ioo : Set.Icc (t (q + 1)) y ⊆ Set.Ioo (-r) r := fun z hz ↦
            hI_sub q hℓq (by omega) (by
              simp only [I, hqn, ↓reduceIte, Set.mem_Icc]
              exact ⟨hz.1, le_trans hz.2 hy_Icc.2⟩)
          have hcont_p' : ContinuousOn (iteratedDerivWithin p' g (Set.Ioo (-r) r))
              (Set.Icc (t (q + 1)) y) :=
            (hg.continuousOn_iteratedDerivWithin (by simp) isOpen_Ioo.uniqueDiffOn).mono hsub_Ioo
          have hcont_p1 : ContinuousOn (iteratedDerivWithin (p' + 1) g (Set.Ioo (-r) r))
              (Set.Icc (t (q + 1)) y) :=
            (hg.continuousOn_iteratedDerivWithin (by simp) isOpen_Ioo.uniqueDiffOn).mono hsub_Ioo
          have hderiv_Ioo : ∀ s ∈ Set.Ioo (t (q + 1)) y,
              HasDerivAt (iteratedDerivWithin p' g (Set.Ioo (-r) r))
                (iteratedDerivWithin (p' + 1) g (Set.Ioo (-r) r) s) s := fun s hs ↦ by
            have hs_Ioo : s ∈ Set.Ioo (-r) r := hsub_Ioo ⟨hs.1.le, hs.2.le⟩
            have hdw : HasDerivWithinAt (iteratedDerivWithin p' g (Set.Ioo (-r) r))
                (iteratedDerivWithin (p' + 1) g (Set.Ioo (-r) r) s) (Set.Ioo (-r) r) s := by
              rw [iteratedDerivWithin_succ]
              have hlt : ((p' : ℕ) : ℕ∞ω) < (⊤ : ℕ∞) :=
                WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top p')
              exact (hg.differentiableOn_iteratedDerivWithin hlt
                isOpen_Ioo.uniqueDiffOn s hs_Ioo).hasDerivWithinAt
            exact hdw.hasDerivAt (isOpen_Ioo.mem_nhds hs_Ioo)
          have hint_p1 : IntervalIntegrable (iteratedDerivWithin (p' + 1) g (Set.Ioo (-r) r))
              volume (t (q + 1)) y :=
            hcont_p1.intervalIntegrable_of_Icc hy_Icc.1
          have hftc := integral_eq_sub_of_hasDerivAt_of_le hy_Icc.1 hcont_p' hderiv_Ioo hint_p1
          have hstep_ftc : |iteratedDerivWithin p' g (Set.Ioo (-r) r) y| ≤
              |iteratedDerivWithin p' g (Set.Ioo (-r) r) (t (q + 1))| +
                ∫ s in t (q + 1)..y, |iteratedDerivWithin (p' + 1) g (Set.Ioo (-r) r) s| := by
            have heq : iteratedDerivWithin p' g (Set.Ioo (-r) r) y =
                iteratedDerivWithin p' g (Set.Ioo (-r) r) (t (q + 1)) +
                  ∫ s in t (q + 1)..y, iteratedDerivWithin (p' + 1) g (Set.Ioo (-r) r) s := by
              linarith
            rw [heq]
            have habs := abs_integral_le_integral_abs (μ := volume) (f := fun s ↦
              iteratedDerivWithin (p' + 1) g (Set.Ioo (-r) r) s) hy_Icc.1
            exact (abs_add_le _ _).trans (by linarith)
          have hIH_in_bound : ∀ s ∈ Set.Icc (t (q + 1)) y,
              |iteratedDerivWithin (p' + 1) g (Set.Ioo (-r) r) s| ≤ (2 * a) ^ k * A (p' + 1) :=
            fun s hs ↦ by
              have h1 := ih_in (by omega) s (by
                simp only [I, hqn, ↓reduceIte, Set.mem_Icc]
                exact ⟨hs.1, le_trans hs.2 hy_Icc.2⟩)
              rwa [← hp'_succ] at h1
          have hint_bound : ∫ s in t (q + 1)..y,
              |iteratedDerivWithin (p' + 1) g (Set.Ioo (-r) r) s| ≤
                (a / η q) * ((2 * a) ^ k * A (p' + 1)) := by
            have h1 : ∫ s in t (q + 1)..y,
                |iteratedDerivWithin (p' + 1) g (Set.Ioo (-r) r) s| ≤
                  ∫ _s in t (q + 1)..y, (2 * a) ^ k * A (p' + 1) :=
              integral_mono_on hy_Icc.1 hint_p1.abs
                (Continuous.intervalIntegrable continuous_const _ _) hIH_in_bound
            rw [intervalIntegral.integral_const, smul_eq_mul] at h1
            have hlen : y - t (q + 1) ≤ a / η q := by
              have := ht_succ q hqn
              linarith [hy_Icc.2]
            have hnn : 0 ≤ (2 * a) ^ k * A (p' + 1) :=
              mul_nonneg (pow_nonneg (by linarith) k) (hA_pos _).le
            exact h1.trans (mul_le_mul_of_nonneg_right hlen hnn)
          have hAp1 : A (p' + 1) ≤ A p' * η q := by
            have hη_le : η (p' + 1) ≤ η q := hη_mono (p' + 1) q (by omega) hp'_lt
            have hAp' : 0 < A p' := hA_pos p'
            have heq : η (p' + 1) = A (p' + 1) / A p' := rfl
            rw [heq, div_le_iff₀ hAp'] at hη_le
            linarith
          have hsecond : (a / η q) * ((2 * a) ^ k * A (p' + 1)) ≤
              (1 / 2) * ((2 * a) ^ (k + 1) * A p') := by
            have hdiv : (a / η q) * A (p' + 1) ≤ a * A p' := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (hη_pos q)]
              nlinarith
            calc
              (a / η q) * ((2 * a) ^ k * A (p' + 1))
                  = (2 * a) ^ k * ((a / η q) * A (p' + 1)) := by ring
              _ ≤ (2 * a) ^ k * (a * A p') :=
                  mul_le_mul_of_nonneg_left hdiv (pow_nonneg (by linarith) k)
              _ = (1 / 2) * ((2 * a) ^ (k + 1) * A p') := by rw [pow_succ]; ring
          have hfirst : (2 * a) ^ (k + 2) * A p' = (2 * a) * ((2 * a) ^ (k + 1) * A p') := by
            rw [pow_succ (2 * a) (k + 1)]; ring
          have hnn_term : 0 ≤ (2 * a) ^ (k + 1) * A p' :=
            mul_nonneg (pow_nonneg (by linarith) _) (hA_pos _).le
          calc
            |iteratedDerivWithin p' g (Set.Ioo (-r) r) y|
                ≤ (2 * a) ^ (k + 2) * A p' + (1 / 2) * ((2 * a) ^ (k + 1) * A p') := by
                  linarith [hstep_ftc, htq1_bound, hint_bound, hsecond]
            _ = (2 * a + 1 / 2) * ((2 * a) ^ (k + 1) * A p') := by rw [hfirst]; ring
            _ ≤ 1 * ((2 * a) ^ (k + 1) * A p') :=
                  mul_le_mul_of_nonneg_right (by linarith) hnn_term
            _ = (2 * a) ^ (k + 1) * A p' := one_mul _
      intro y hy
      have hk := hinner (q - p) (by omega) y hy
      rwa [Nat.sub_sub_self hp] at hk
  have hfinal := hclaim (n + 1 - ℓ) (by omega) 0 (by omega) x (by
    have hq_eq : n + 1 - (n + 1 - ℓ) = ℓ := by omega
    rw [hq_eq]
    simp only [I, hℓn, ↓reduceIte, Set.mem_Icc]
    exact ⟨(ht_anti ℓ (ℓ + 1) (Nat.le_succ ℓ)).trans ht_ell.le, ht_ell.symm.le⟩)
  have hq_eq : n + 1 - (n + 1 - ℓ) = ℓ := by omega
  rw [hq_eq, Nat.sub_zero, iteratedDerivWithin_zero] at hfinal
  have hpow : (2 * a) ^ ℓ ≤ ((2 : ℝ) ^ ℓ)⁻¹ := by
    have h2a : 2 * a ≤ (2 : ℝ)⁻¹ := by linarith
    have hpow1 : (2 * a) ^ ℓ ≤ ((2 : ℝ)⁻¹) ^ ℓ := pow_le_pow_left₀ (by linarith) h2a ℓ
    simpa [inv_pow] using hpow1
  calc
    |g x| ≤ (2 * a) ^ ℓ * A 0 := hfinal
    _ ≤ ((2 : ℝ) ^ ℓ)⁻¹ * A 0 := mul_le_mul_of_nonneg_right hpow (hA_pos 0).le
    _ = A 0 * ((2 : ℝ) ^ ℓ)⁻¹ := mul_comm _ _

/-- **Bang's One-Dimensional Flat-Point Decay Lemma** (within-interval derivative form):
if $r > 0$, $g \in C^\infty((-r, r))$ vanishes on $(-r, 0]$, $|g^{(n)}_{(-r, r)}(y)| \le A_n$
for positive $A_n$ with nondecreasing quotients $\eta_n = A_n / A_{n-1}$, $x \in (0, r)$,
$\ell \ge 1$, and $4x < \sum_{j=\ell}^\infty \eta_j^{-1}$ in $[0, \infty]$, then
$|g(x)| \le A_0 \, 2^{-\ell}$. -/
theorem abs_le_mul_twoPowNeg_of_flat_one_sided_within {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-r) r))
    (hzero : ∀ y ∈ Set.Ioc (-r) 0, g y = 0)
    {A : ℕ → ℝ} (hA_pos : ∀ n, 0 < A n)
    (hbound : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-r) r, |iteratedDerivWithin n g (Set.Ioo (-r) r) y| ≤ A n)
    (hη_mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → A i / A (i - 1) ≤ A j / A (j - 1))
    {x : ℝ} (hx0 : 0 < x) (hxr : x < r) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (htail : ENNReal.ofReal (4 * x) < weightTailSum (fun j ↦ A j / A (j - 1)) (ℓ : ℝ)) :
    |g x| ≤ A 0 * twoPowNeg (ℓ : ℕ∞) := by
  have hη_pos : ∀ j : ℕ, ℓ ≤ j → 0 < A j / A (j - 1) := fun j _ ↦
    div_pos (hA_pos j) (hA_pos (j - 1))
  obtain ⟨n, hℓn, hn⟩ := (lt_weightTailSum_nat_iff hℓ hη_pos (4 * x)).mp htail
  rw [twoPowNeg_coe]
  exact abs_iteratedDerivWithin_le_of_flat_grid hr hg hzero hA_pos hbound hη_mono
    hx0 hxr hℓ hℓn hn.le

/-- **Bang's One-Dimensional Flat-Point Decay Lemma** (open-interval `iteratedDeriv` form):
for $g \in C^\infty((-r, r))$ vanishing on $(-r, 0]$ with $\sup_{(-r, r)} |g^{(n)}| \le A_n$,
nondecreasing $\eta_n = A_n / A_{n-1}$, $x \in (0, r)$, and
$4 x < \sum_{j=\ell}^\infty \eta_j^{-1}$ ($\ell \ge 1$), one has $|g(x)| \le A_0 \, 2^{-\ell}$. -/
theorem abs_le_mul_twoPowNeg_of_flat_one_sided {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-r) r))
    (hzero : ∀ y ∈ Set.Ioc (-r) 0, g y = 0)
    {A : ℕ → ℝ} (hA_pos : ∀ n, 0 < A n)
    (hbound : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-r) r, |iteratedDeriv n g y| ≤ A n)
    (hη_mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → A i / A (i - 1) ≤ A j / A (j - 1))
    {x : ℝ} (hx0 : 0 < x) (hxr : x < r) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (htail : ENNReal.ofReal (4 * x) < weightTailSum (fun j ↦ A j / A (j - 1)) (ℓ : ℝ)) :
    |g x| ≤ A 0 * twoPowNeg (ℓ : ℕ∞) := by
  refine abs_le_mul_twoPowNeg_of_flat_one_sided_within hr hg hzero hA_pos ?_ hη_mono hx0 hxr hℓ
    htail
  intro n y hy
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hy]
  exact hbound n y hy

/-! ### 3. Smooth Zero-Extension at a Flat Point -/

/-- Zero-extension of a function $\phi : \mathbb{R} \to \mathbb{R}$ to $(-\infty, 0]$: equals $0$
for $x \le 0$ and $\phi(x)$ for $x > 0$. -/
@[expose] noncomputable def flatZeroExtend (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else φ x

/-- Definitional unfolding of `flatZeroExtend`. -/
lemma flatZeroExtend_def (φ : ℝ → ℝ) (x : ℝ) :
    flatZeroExtend φ x = if x ≤ 0 then 0 else φ x :=
  rfl

@[simp, grind =]
lemma flatZeroExtend_of_nonpos (φ : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    flatZeroExtend φ x = 0 := by
  simp [flatZeroExtend, hx]

@[simp, grind =]
lemma flatZeroExtend_of_pos (φ : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    flatZeroExtend φ x = φ x := by
  simp [flatZeroExtend, not_le.mpr hx]

private lemma continuousOn_flatZeroExtend_Icc {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-r) r)) (hf0 : f 0 = 0) :
    ContinuousOn (flatZeroExtend f) (Set.Icc (-r) r) := by
  have hunion : Set.Icc (-r) r = Set.Icc (-r) 0 ∪ Set.Icc 0 r :=
    (Set.Icc_union_Icc_eq_Icc (by linarith) hr.le).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    exact flatZeroExtend_of_nonpos f hx.2
  · refine (hf.mono (Set.Icc_subset_Icc_left (by linarith))).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [flatZeroExtend_of_nonpos f le_rfl, hf0]
    · exact flatZeroExtend_of_pos f hx_pos

private lemma hasDerivWithinAt_flatZeroExtend_Icc {r : ℝ} (hr : 0 < r) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc (-r) r, HasDerivWithinAt f (f' x) (Set.Icc (-r) r) x)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) {x : ℝ} (hx : x ∈ Set.Icc (-r) r) :
    HasDerivWithinAt (flatZeroExtend f) (flatZeroExtend f' x) (Set.Icc (-r) r) x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hmem : Set.Iio (0 : ℝ) ∈ 𝓝[Set.Icc (-r) r] x :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx_neg)
    have heq : flatZeroExtend f =ᶠ[𝓝[Set.Icc (-r) r] x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hmem] with y (hy : y < 0)
      exact flatZeroExtend_of_nonpos f hy.le
    rw [flatZeroExtend_of_nonpos f' hx_neg.le]
    exact (hasDerivWithinAt_const x (Set.Icc (-r) r) (0 : ℝ)).congr_of_eventuallyEq heq
      (flatZeroExtend_of_nonpos f hx_neg.le)
  · have hL : HasDerivWithinAt (flatZeroExtend f) 0 (Set.Icc (-r) 0) 0 := by
      refine (hasDerivWithinAt_const 0 (Set.Icc (-r) 0) 0).congr (fun y hy ↦ ?_) ?_
      · exact flatZeroExtend_of_nonpos f hy.2
      · exact flatZeroExtend_of_nonpos f le_rfl
    have hR : HasDerivWithinAt (flatZeroExtend f) 0 (Set.Icc 0 r) 0 := by
      have hsub := (hderiv 0 ⟨by linarith, hr.le⟩).mono (Set.Icc_subset_Icc_left (by linarith))
      rw [hf'0] at hsub
      refine hsub.congr (fun y hy ↦ ?_) ?_
      · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
        · rw [flatZeroExtend_of_nonpos f le_rfl, hf0]
        · exact flatZeroExtend_of_pos f hy_pos
      · rw [flatZeroExtend_of_nonpos f le_rfl, hf0]
    have hunion : Set.Icc (-r) r = Set.Icc (-r) 0 ∪ Set.Icc 0 r :=
      (Set.Icc_union_Icc_eq_Icc (by linarith) hr.le).symm
    rw [flatZeroExtend_of_nonpos f' le_rfl, hunion]
    exact hL.union hR
  · have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Icc (-r) r] x :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx_pos)
    have heq : flatZeroExtend f =ᶠ[𝓝[Set.Icc (-r) r] x] f := by
      filter_upwards [hmem] with y (hy : 0 < y)
      exact flatZeroExtend_of_pos f hy
    rw [flatZeroExtend_of_pos f' hx_pos]
    exact (hderiv x hx).congr_of_eventuallyEq heq (flatZeroExtend_of_pos f hx_pos)

private lemma iteratedDerivWithin_flatZeroExtend_Icc {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Icc (-r) r))
    (hflat : zeroOrderWithin φ (Set.Icc (-r) r) 0 = ⊤) (n : ℕ) :
    Set.EqOn (iteratedDerivWithin n (flatZeroExtend φ) (Set.Icc (-r) r))
      (flatZeroExtend (iteratedDerivWithin n φ (Set.Icc (-r) r))) (Set.Icc (-r) r) ∧
      ContinuousOn (iteratedDerivWithin n (flatZeroExtend φ) (Set.Icc (-r) r)) (Set.Icc (-r) r) ∧
      DifferentiableOn ℝ (iteratedDerivWithin n (flatZeroExtend φ) (Set.Icc (-r) r))
        (Set.Icc (-r) r) := by
  have hud : UniqueDiffOn ℝ (Set.Icc (-r) r) := uniqueDiffOn_Icc (by linarith)
  have hflat_all : ∀ k : ℕ, iteratedDerivWithin k φ (Set.Icc (-r) r) 0 = 0 :=
    (zeroOrderWithin_eq_top_iff φ (Set.Icc (-r) r) 0).mp hflat
  have hderiv_all : ∀ k : ℕ, ∀ x ∈ Set.Icc (-r) r,
      HasDerivWithinAt (flatZeroExtend (iteratedDerivWithin k φ (Set.Icc (-r) r)))
        (flatZeroExtend (iteratedDerivWithin (k + 1) φ (Set.Icc (-r) r)) x)
        (Set.Icc (-r) r) x := fun k x hx ↦ by
    refine hasDerivWithinAt_flatZeroExtend_Icc hr (fun y hy ↦ ?_)
      (hflat_all k) (hflat_all (k + 1)) hx
    rw [iteratedDerivWithin_succ]
    have hlt : ((k : ℕ) : ℕ∞ω) < (⊤ : ℕ∞) :=
      WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
    exact (hφ.differentiableOn_iteratedDerivWithin hlt hud y hy).hasDerivWithinAt
  have heq_all : ∀ k : ℕ,
      Set.EqOn (iteratedDerivWithin k (flatZeroExtend φ) (Set.Icc (-r) r))
        (flatZeroExtend (iteratedDerivWithin k φ (Set.Icc (-r) r))) (Set.Icc (-r) r) := by
    intro k
    induction k with
    | zero =>
      intro x _
      simp only [iteratedDerivWithin_zero]
    | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ]
      have hdw : HasDerivWithinAt (iteratedDerivWithin k (flatZeroExtend φ) (Set.Icc (-r) r))
          (flatZeroExtend (iteratedDerivWithin (k + 1) φ (Set.Icc (-r) r)) x)
          (Set.Icc (-r) r) x :=
        (hderiv_all k x hx).congr (fun y hy ↦ ih hy) (ih hx)
      exact hdw.derivWithin (hud x hx)
  refine ⟨heq_all n, ?_, ?_⟩
  · have hcont : ContinuousOn (flatZeroExtend (iteratedDerivWithin n φ (Set.Icc (-r) r)))
        (Set.Icc (-r) r) :=
      continuousOn_flatZeroExtend_Icc hr
        (hφ.continuousOn_iteratedDerivWithin (by simp) hud) (hflat_all n)
    exact hcont.congr (fun x hx ↦ heq_all n hx)
  · intro x hx
    have hdw : HasDerivWithinAt (iteratedDerivWithin n (flatZeroExtend φ) (Set.Icc (-r) r))
        (flatZeroExtend (iteratedDerivWithin (n + 1) φ (Set.Icc (-r) r)) x)
        (Set.Icc (-r) r) x :=
      (hderiv_all n x hx).congr (fun y hy ↦ heq_all n hy) (heq_all n hx)
    exact hdw.differentiableWithinAt

/-- Smooth zero-extension on `[-r, r]`: if $\phi \in C^\infty([-r, r])$ vanishes to infinite
order at $0$, then `flatZeroExtend φ` is $C^\infty$ on `[-r, r]`. -/
theorem contDiffOn_flatZeroExtend_Icc {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Icc (-r) r))
    (hflat : zeroOrderWithin φ (Set.Icc (-r) r) 0 = ⊤) :
    ContDiffOn ℝ ∞ (flatZeroExtend φ) (Set.Icc (-r) r) := by
  refine contDiffOn_of_continuousOn_differentiableOn_deriv (fun m _ ↦ ?_) (fun m _ ↦ ?_)
  · exact (iteratedDerivWithin_flatZeroExtend_Icc hr hφ hflat m).2.1
  · exact (iteratedDerivWithin_flatZeroExtend_Icc hr hφ hflat m).2.2

/-- Smooth zero-extension on `(-r, r)`: `flatZeroExtend φ` is $C^\infty$ on `(-r, r)`. -/
theorem contDiffOn_flatZeroExtend_Ioo {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Icc (-r) r))
    (hflat : zeroOrderWithin φ (Set.Icc (-r) r) 0 = ⊤) :
    ContDiffOn ℝ ∞ (flatZeroExtend φ) (Set.Ioo (-r) r) :=
  (contDiffOn_flatZeroExtend_Icc hr hφ hflat).mono Set.Ioo_subset_Icc_self

/-- Exact formula for iterated derivatives of `flatZeroExtend φ` on `(-r, r)`. -/
theorem iteratedDeriv_flatZeroExtend_eq {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Icc (-r) r))
    (hflat : zeroOrderWithin φ (Set.Icc (-r) r) 0 = ⊤) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-r) r) :
    iteratedDeriv n (flatZeroExtend φ) x =
      flatZeroExtend (iteratedDerivWithin n φ (Set.Icc (-r) r)) x := by
  have hud_ioo : UniqueDiffOn ℝ (Set.Ioo (-r) r) := isOpen_Ioo.uniqueDiffOn
  have hud_icc : UniqueDiffOn ℝ (Set.Icc (-r) r) := uniqueDiffOn_Icc (by linarith)
  have hsub : iteratedDerivWithin n (flatZeroExtend φ) (Set.Ioo (-r) r) x =
      iteratedDerivWithin n (flatZeroExtend φ) (Set.Icc (-r) r) x := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
    have hcd : ContDiffOn ℝ (n : ℕ∞ω) (flatZeroExtend φ) (Set.Icc (-r) r) :=
      (contDiffOn_flatZeroExtend_Icc hr hφ hflat).of_le (by simp)
    exact congrArg (fun L ↦ L (fun _ ↦ 1))
      (iteratedFDerivWithin_subset Set.Ioo_subset_Icc_self hud_ioo hud_icc hcd hx)
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hx, hsub]
  exact (iteratedDerivWithin_flatZeroExtend_Icc hr hφ hflat n).1
    (Set.Ioo_subset_Icc_self hx)

/-- Derivative bound for `flatZeroExtend φ` on `(-r, r)`: for every $n \ge 0$ and $x \in (-r, r)$,
$|(\mathrm{flatZeroExtend}\,\phi)^{(n)}(x)| \le M$ whenever
$|\phi^{(n)}_{[-r, r]}(y)| \le M$ on $[-r, r]$. -/
theorem abs_iteratedDeriv_flatZeroExtend_le {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Icc (-r) r))
    (hflat : zeroOrderWithin φ (Set.Icc (-r) r) 0 = ⊤) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y ∈ Set.Icc (-r) r, |iteratedDerivWithin n φ (Set.Icc (-r) r) y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo (-r) r) :
    |iteratedDeriv n (flatZeroExtend φ) x| ≤ M := by
  rw [iteratedDeriv_flatZeroExtend_eq hr hφ hflat n hx, flatZeroExtend]
  split_ifs
  · simpa using hM
  · exact hbound x (Set.Ioo_subset_Icc_self hx)

/-! ### 4. Two-Sided Denjoy–Carleman Flat-Point Decay and Bang Quasianalyticity -/

private lemma abs_le_mul_twoPowNeg_pos_of_flat {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ} {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (hφ : ContDiffOn ℝ ∞ φ (Set.Icc (-r) r))
    (hflat : zeroOrderWithin φ (Set.Icc (-r) r) 0 = ⊤)
    (hbd : ∀ n : ℕ, ∀ y ∈ Set.Icc (-r) r,
      |iteratedDerivWithin n φ (Set.Icc (-r) r) y| ≤ C * ρ ^ n * weightSeq μ 1 n)
    {x : ℝ} (hx0 : 0 < x) (hxr : x < r) :
    |φ x| ≤ C * twoPowNeg (weightTailIndex μ (8 * ρ * x)) := by
  let A : ℕ → ℝ := fun n ↦ C * ρ ^ n * weightSeq μ 1 n
  have hA_pos : ∀ n : ℕ, 0 < A n := fun n ↦
    mul_pos (mul_pos hC (pow_pos hρ n)) (weightSeq_pos hμ one_pos n)
  have hη_eq : ∀ j : ℕ, 1 ≤ j → A j / A (j - 1) = ρ * μ j := fun j hj ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.succ_sub_one, A, pow_succ, weightSeq_succ]
    have hC0 : C ≠ 0 := hC.ne'
    have hρ0 : ρ ^ k ≠ 0 := (pow_pos hρ k).ne'
    have hMk0 : weightSeq μ 1 k ≠ 0 := (weightSeq_pos hμ one_pos k).ne'
    field_simp
  have hη_mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → A i / A (i - 1) ≤ A j / A (j - 1) :=
    fun i j hi hij ↦ by
      rw [hη_eq i hi, hη_eq j (le_trans hi hij)]
      exact mul_le_mul_of_nonneg_left (hμ.mono hi hij) hρ.le
  let F := flatZeroExtend φ
  have hF_cd : ContDiffOn ℝ ∞ F (Set.Ioo (-r) r) := contDiffOn_flatZeroExtend_Ioo hr hφ hflat
  have hF_zero : ∀ y ∈ Set.Ioc (-r) 0, F y = 0 := fun y hy ↦
    flatZeroExtend_of_nonpos φ hy.2
  have hF_bd : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-r) r, |iteratedDeriv n F y| ≤ A n := fun n y hy ↦
    abs_iteratedDeriv_flatZeroExtend_le hr hφ hflat n (hA_pos n).le (hbd n) hy
  have hF_x : F x = φ x := flatZeroExtend_of_pos φ hx0
  have hA0 : A 0 = C := by simp [A]
  have hstep_ell : ∀ ℓ : ℕ, 1 ≤ ℓ →
      ENNReal.ofReal (8 * ρ * x) ≤ weightTailSum μ (ℓ : ℝ) →
      |φ x| ≤ C * twoPowNeg (ℓ : ℕ∞) := by
    intro ℓ hℓ hTℓ
    have htail_eta : ENNReal.ofReal (4 * x) <
        weightTailSum (fun j ↦ A j / A (j - 1)) (ℓ : ℝ) := by
      have hscale : weightTailSum (fun j ↦ A j / A (j - 1)) (ℓ : ℝ) =
          weightTailSum (fun j ↦ ρ * μ j) (ℓ : ℝ) := by
        rw [weightTailSum_nat _ hℓ, weightTailSum_nat _ hℓ]
        exact tsum_congr fun k ↦ by rw [hη_eq (ℓ + k) (by omega)]
      rw [hscale, weightTailSum_scale μ hρ (ℓ : ℝ)]
      have hlt_real : ENNReal.ofReal (4 * ρ * x) < ENNReal.ofReal (8 * ρ * x) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
      have hlt_mul := lt_of_lt_of_le hlt_real hTℓ
      have hne0 : ENNReal.ofReal ρ⁻¹ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hρ)
      have hmul := ENNReal.mul_lt_mul_left hne0 ENNReal.ofReal_ne_top hlt_mul
      rw [mul_comm (ENNReal.ofReal (4 * ρ * x)), mul_comm (weightTailSum μ (ℓ : ℝ))] at hmul
      have hprod : ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal (4 * ρ * x) = ENNReal.ofReal (4 * x) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρ.le)]
        congr 1; field_simp
      rwa [hprod] at hmul
    have hbang := abs_le_mul_twoPowNeg_of_flat_one_sided hr hF_cd hF_zero hA_pos hF_bd hη_mono
      hx0 hxr hℓ htail_eta
    rwa [hF_x, hA0] at hbang
  cases hN : weightTailIndex μ (8 * ρ * x) using ENat.recTopCoe with
  | top =>
    have hle_zero : ∀ ℓ : ℕ, 1 ≤ ℓ → |φ x| ≤ C * ((2 : ℝ) ^ ℓ)⁻¹ := fun ℓ hℓ ↦ by
      have hℓ_le : (ℓ : ℕ∞) ≤ weightTailIndex μ (8 * ρ * x) := by rw [hN]; exact le_top
      have hTℓ := (le_weightTailIndex_iff μ (8 * ρ * x) hℓ).mp hℓ_le
      simpa [twoPowNeg_coe] using hstep_ell ℓ hℓ hTℓ
    have htend : Tendsto (fun ℓ : ℕ ↦ C * ((2 : ℝ) ^ ℓ)⁻¹) atTop (𝓝 (C * 0)) := by
      have hpow : Tendsto (fun ℓ : ℕ ↦ ((2 : ℝ) ^ ℓ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      exact tendsto_const_nhds.mul hpow
    rw [mul_zero] at htend
    have hφ0 : |φ x| ≤ 0 := ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hle_zero⟩)
    have hzero : |φ x| = 0 := le_antisymm hφ0 (abs_nonneg _)
    rw [twoPowNeg_top, mul_zero, hzero]
  | coe N =>
    cases N with
    | zero =>
      rw [Nat.cast_zero, twoPowNeg_zero, mul_one, ← hA0]
      exact hbd 0 x ⟨by linarith, hxr.le⟩
    | succ N =>
      have hle_N : ((N + 1 : ℕ) : ℕ∞) ≤ weightTailIndex μ (8 * ρ * x) := by
        rw [hN]
      have hTN := (le_weightTailIndex_iff μ (8 * ρ * x) (by omega : 1 ≤ N + 1)).mp hle_N
      exact hstep_ell (N + 1) (by omega) hTN

/-- **Two-Sided Denjoy–Carleman Flat-Point Decay Theorem**: let $\mu$ be an admissible weight,
$r > 0$, and $\phi \in C_{(\mu, 1)}([-r, r])$ with $\mathrm{ord}_{[-r, r]}(\phi, 0) = \infty$.
Then there exist $C, c > 0$ such that
$|\phi(t)| \le C \cdot 2^{-N_\mu(c |t|)}$ for all $t \in (-r, r)$ (and indeed for all
$t \in [-r, r]$). -/
theorem exists_abs_le_mul_twoPowNeg_of_zeroOrderWithin_eq_top {μ : ℕ → ℝ}
    (hμ : IsAdmissibleWeight μ) {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : IsDenjoyCarlemanOn μ 1 (Set.Icc (-r) r) φ)
    (hflat : zeroOrderWithin φ (Set.Icc (-r) r) 0 = ⊤) :
    ∃ C > 0, ∃ c > 0, ∀ t ∈ Set.Ioo (-r) r,
      |φ t| ≤ C * twoPowNeg (weightTailIndex μ (c * |t|)) := by
  rw [isDenjoyCarlemanOn_iff] at hφ
  obtain ⟨hcd, C, hC, ρ, hρ, hbd⟩ := hφ
  refine ⟨C, hC, 8 * ρ, by positivity, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · let ψ : ℝ → ℝ := fun s ↦ φ (-s)
    have hmap : ∀ s ∈ Set.Icc (-r) r, -s ∈ Set.Icc (-r) r := fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hψ_cd : ContDiffOn ℝ ∞ ψ (Set.Icc (-r) r) :=
      hcd.comp contDiff_neg.contDiffOn hmap
    have hψ_flat : zeroOrderWithin ψ (Set.Icc (-r) r) 0 = ⊤ := by
      have href : ψ = fun s ↦ φ (-r + r - s) := by ext s; simp [ψ]
      rw [href, zeroOrderWithin_reflect_Icc]
      simpa using hflat
    have hψ_bd : ∀ n : ℕ, ∀ y ∈ Set.Icc (-r) r,
        |iteratedDerivWithin n ψ (Set.Icc (-r) r) y| ≤ C * ρ ^ n * weightSeq μ 1 n := by
      intro n y hy
      have href : ψ = fun s ↦ φ (-r + r - s) := by ext s; simp [ψ]
      have hset : ((-r + r) +ᵥ -(Set.Icc (-r) r)) = Set.Icc (-r) r := by
        ext z; simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc, vadd_eq_add]
        exact ⟨fun ⟨_, ⟨h1, h2⟩, hz⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨-(-r + r - z), ⟨by linarith, by linarith⟩, by ring⟩⟩
      have hcomp := congrFun (iteratedDerivWithin_comp_const_sub
        (f := φ) (n := n) (s := Set.Icc (-r) r) (-r + r)) y
      simp only [smul_eq_mul] at hcomp
      rw [hset] at hcomp
      rw [href, hcomp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      simpa using hbd n (-y) (hmap y hy)
    have hneg_t : 0 < -t := by linarith
    have hneg_r : -t < r := by linarith [ht.1]
    have hres := abs_le_mul_twoPowNeg_pos_of_flat hμ hr hC hρ hψ_cd hψ_flat hψ_bd hneg_t hneg_r
    have habs_t : |t| = -t := abs_of_neg ht_neg
    simpa [ψ, habs_t] using hres
  · have hφ0 : φ 0 = 0 := by
      simpa using (zeroOrderWithin_eq_top_iff φ (Set.Icc (-r) r) 0).mp hflat 0
    rw [hφ0, abs_zero]
    exact mul_nonneg hC.le (twoPowNeg_nonneg _)
  · rw [abs_of_pos ht_pos]
    exact abs_le_mul_twoPowNeg_pos_of_flat hμ hr hC hρ hcd hflat hbd ht_pos ht.2

/-- **Bang's Quasianalyticity Theorem**: if $\mu$ is a quasianalytic weight, $r > 0$, and
$\phi \in C_{(\mu, 1)}([-r, r])$ vanishes to infinite order at $0$, then $\phi(t) = 0$ for all
$t \in [-r, r]$. -/
theorem eq_zero_of_isQuasianalyticWeight_of_zeroOrderWithin_eq_top {μ : ℕ → ℝ}
    (hμ : IsQuasianalyticWeight μ) {r : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : IsDenjoyCarlemanOn μ 1 (Set.Icc (-r) r) φ)
    (hflat : zeroOrderWithin φ (Set.Icc (-r) r) 0 = ⊤) :
    ∀ t ∈ Set.Icc (-r) r, φ t = 0 := by
  have hcd : ContinuousOn φ (Set.Icc (-r) r) :=
    ((isDenjoyCarlemanOn_iff μ 1 (Set.Icc (-r) r) φ).mp hφ).1.continuousOn
  obtain ⟨C, _, c, _, hbound⟩ :=
    exists_abs_le_mul_twoPowNeg_of_zeroOrderWithin_eq_top hμ.admissible hr hφ hflat
  have hIoo : Set.EqOn φ (fun _ ↦ 0) (Set.Ioo (-r) r) := fun t ht ↦ by
    have hle := hbound t ht
    rw [weightTailIndex_eq_top_of_isQuasianalyticWeight hμ (c * |t|),
      twoPowNeg_top, mul_zero] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  intro t ht
  have hmem : t ∈ closure (Set.Ioo (-r) r) := by
    rw [closure_Ioo (by linarith)]
    exact ht
  have hne : (𝓝[Set.Ioo (-r) r] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hlim : ContinuousWithinAt φ (Set.Ioo (-r) r) t :=
    (hcd t ht).mono Set.Ioo_subset_Icc_self
  have hzero_lim : Tendsto φ (𝓝[Set.Ioo (-r) r] t) (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr'
      (eventually_nhdsWithin_of_forall fun _ hy ↦ (hIoo hy).symm)
  exact tendsto_nhds_unique (hlim.tendsto) hzero_lim

/-! ### 5. Non-Vacuity Witnesses (Gevrey-2 Flat Function and Analytic Rigidity) -/

/-- Positive non-vacuity witness for a non-quasianalytic weight: `expNegInvGlue` belongs to
the Gevrey-2 class $C_{(j^2, 1)}([-1, 1])$, vanishes to infinite order at $0$, is nonzero at $1$,
and obeys the Bang flat-point decay bound on $(-1, 1)$. -/
private theorem expNegInvGlue_isDenjoyCarlemanOn_sq_witness :
    IsDenjoyCarlemanOn (fun j : ℕ ↦ ((j : ℝ) ^ 2)) 1 (Set.Icc (-1) 1) expNegInvGlue ∧
      zeroOrderWithin expNegInvGlue (Set.Icc (-1) 1) 0 = ⊤ ∧
      expNegInvGlue 1 ≠ 0 ∧
      ∃ C > 0, ∃ c > 0, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        |expNegInvGlue t| ≤
          C * twoPowNeg (weightTailIndex (fun j : ℕ ↦ ((j : ℝ) ^ 2)) (c * |t|)) := by
  have hgev : IsGevreyClass 2 expNegInvGlue := isGevreyClass_two_expNegInvGlue
  obtain ⟨hcd_full, C₀, hC₀, hbd_full⟩ := (isGevreyClass_iff).mp hgev
  have hweight_sq : ∀ n : ℕ, weightSeq (fun j : ℕ ↦ ((j : ℝ) ^ 2)) 1 n =
      (n.factorial : ℝ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [weightSeq_succ, ih, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
  have hud : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hiter_eq : ∀ n : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      iteratedDerivWithin n expNegInvGlue (Set.Icc (-1) 1) x =
        iteratedDeriv n expNegInvGlue x := by
    intro n x hx
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv]
    have hdiff_at : ContDiffAt ℝ n expNegInvGlue x := hcd_full.contDiffAt.of_le (by simp)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hud hdiff_at hx]
  have hdc : IsDenjoyCarlemanOn (fun j : ℕ ↦ ((j : ℝ) ^ 2)) 1
      (Set.Icc (-1) 1) expNegInvGlue := by
    rw [isDenjoyCarlemanOn_iff]
    refine ⟨hcd_full.contDiffOn, C₀, hC₀, C₀, hC₀, fun n x hx ↦ ?_⟩
    rw [hiter_eq n x hx, hweight_sq n]
    have hbd := hbd_full n x
    have hrpow : ((n.factorial : ℝ) ^ (2 : ℝ)) = (n.factorial : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hrpow] at hbd
    have hpow_eq : C₀ * C₀ ^ n * (n.factorial : ℝ) ^ 2 =
        C₀ ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by
      rw [pow_succ]; ring
    rwa [hpow_eq]
  have hflat : zeroOrderWithin expNegInvGlue (Set.Icc (-1) 1) 0 = ⊤ := by
    rw [zeroOrderWithin_eq_top_iff]
    intro n
    rw [hiter_eq n 0 ⟨by norm_num, by norm_num⟩]
    have h0 : Set.EqOn expNegInvGlue (fun _ ↦ (0 : ℝ)) (Set.Iio 0) :=
      fun _ hy ↦ expNegInvGlue.zero_of_nonpos hy.le
    have hIio : Set.EqOn (iteratedDeriv n expNegInvGlue) (fun _ ↦ (0 : ℝ))
        (Set.Iio 0) := fun y hy ↦ by
      rw [h0.iteratedDeriv_of_isOpen isOpen_Iio n hy, iteratedDeriv_const]
      split_ifs <;> rfl
    have hcont : Continuous (iteratedDeriv n expNegInvGlue) :=
      hcd_full.continuous_iteratedDeriv n (by simp)
    have hcl := hIio.closure hcont continuous_const
    rw [closure_Iio] at hcl
    exact hcl le_rfl
  have hne1 : expNegInvGlue 1 ≠ 0 :=
    (expNegInvGlue.pos_of_pos one_pos).ne'
  exact ⟨hdc, hflat, hne1,
    exists_abs_le_mul_twoPowNeg_of_zeroOrderWithin_eq_top isAdmissibleWeight_sq one_pos hdc hflat⟩

/-- Rigidity witness for the quasianalytic analytic weight $\mu_j = j$: every
$C_{(j, 1)}([-r, r])$ function flat at $0$ vanishes identically on $[-r, r]$. -/
theorem eq_zero_of_isDenjoyCarlemanOn_id_of_zeroOrderWithin_eq_top {r : ℝ} (hr : 0 < r)
    {φ : ℝ → ℝ} (hφ : IsDenjoyCarlemanOn (fun j : ℕ ↦ (j : ℝ)) 1 (Set.Icc (-r) r) φ)
    (hflat : zeroOrderWithin φ (Set.Icc (-r) r) 0 = ⊤) :
    ∀ t ∈ Set.Icc (-r) r, φ t = 0 :=
  eq_zero_of_isQuasianalyticWeight_of_zeroOrderWithin_eq_top isQuasianalyticWeight_id hr hφ hflat

end PaperLib.DenjoyCarleman

