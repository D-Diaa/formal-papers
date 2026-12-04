/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Inhomogeneous.PGF
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Galois Determinant Limit and Row-Rescaling Symmetry over Finite Fields

This module develops the finite-field determinant probability limit and uniform nonzero-value
symmetry for both `Matrix.det` and `Matrix.permanent` under standard Lean axioms:

- `PaperLib.ProbabilityTheory.galoisInvertibleProb`: the finite Galois product
  $\prod_{i=1}^n (1 - q^{-i})$ giving the exact invertibility probability of a uniformly random
  $n \times n$ matrix over $\mathbb{F}_q$.
- `PaperLib.ProbabilityTheory.galoisSingularityProb`: the limiting Galois singularity probability
  $\alpha_q = 1 - \prod_{i=1}^\infty (1 - q^{-i})$, together with product convergence
  (`PaperLib.ProbabilityTheory.multipliable_one_sub_inv_pow`,
  `PaperLib.ProbabilityTheory.tendsto_galoisInvertibleProb`), positivity/upper bounds
  (`PaperLib.ProbabilityTheory.inv_lt_galoisSingularityProb`,
  `PaperLib.ProbabilityTheory.galoisSingularityProb_le_two_div`,
  `PaperLib.ProbabilityTheory.galoisSingularityProb_lt_of_three_le`,
  `PaperLib.ProbabilityTheory.five_eighths_le_galoisSingularityProb_two`), and strict nonvanishing
  of $1 - \alpha_q$ (`PaperLib.ProbabilityTheory.galoisSingularityProb_lt_one`).
- `PaperLib.ProbabilityTheory.updateRowScaleEquiv`: the bijection scaling row `0` by a unit
  `c : Rˣ`, which preserves uniform measure on `Matrix (Fin n) (Fin n) F` (`1 ≤ n`) while
  scaling both `Matrix.det` and `Matrix.permanent` by `c`, proving exact equidistribution on
  nonzero field elements (`PaperLib.ProbabilityTheory.measureReal_det_eq_of_ne_zero`,
  `PaperLib.ProbabilityTheory.measureReal_permanent_eq_of_ne_zero`).
- `PaperLib.ProbabilityTheory.measureReal_det_ne_zero_uniformOn` and
  `PaperLib.ProbabilityTheory.tendsto_measureReal_det_uniformOn`: exact finite-`n` invertibility
  probability and the asymptotic determinant limit over any finite field `F`.

## Main declarations

- `PaperLib.ProbabilityTheory.galoisInvertibleProb`,
  `PaperLib.ProbabilityTheory.galoisSingularityProb`.
- `PaperLib.ProbabilityTheory.tendsto_galoisInvertibleProb`,
  `PaperLib.ProbabilityTheory.galoisSingularityProb_lt_of_three_le`,
  `PaperLib.ProbabilityTheory.five_eighths_le_galoisSingularityProb_two`,
  `PaperLib.ProbabilityTheory.galoisSingularityProb_le_two_div`.
- `PaperLib.ProbabilityTheory.updateRowScaleEquiv`,
  `PaperLib.ProbabilityTheory.measureReal_det_ne_zero_uniformOn`,
  `PaperLib.ProbabilityTheory.measureReal_det_eq_of_ne_zero`,
  `PaperLib.ProbabilityTheory.measureReal_permanent_eq_of_ne_zero`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_det_uniformOn`.

## References

- Jason Fulman (2001), "Random matrix theory over finite fields", *Bulletin of the American
  Mathematical Society* **39** (1), 51–85, `doi:10.1090/s0273-0979-01-00920-x`.
- Rudolf Lidl and Harald Niederreiter (1996), *Finite Fields*, Cambridge University Press,
  `doi:10.1017/cbo9780511525926`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Galois Invertibility and Singularity Products -/

section GaloisProducts

/-- Finite Galois invertibility product $\prod_{i=1}^n (1 - q^{-i})$ for parameter $q$ and size
$n$. When $2 \le q$ is a prime power, this equals the probability that a uniformly random
$n \times n$ matrix over $\mathbb{F}_q$ is invertible. -/
noncomputable def galoisInvertibleProb (q n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - (q : ℝ)⁻¹ ^ (i + 1))

theorem galoisInvertibleProb_def (q n : ℕ) :
    galoisInvertibleProb q n = ∏ i ∈ Finset.range n, (1 - (q : ℝ)⁻¹ ^ (i + 1)) := by
  rfl

@[simp]
lemma galoisInvertibleProb_zero (q : ℕ) : galoisInvertibleProb q 0 = 1 := by
  simp [galoisInvertibleProb]

lemma galoisInvertibleProb_succ (q n : ℕ) :
    galoisInvertibleProb q (n + 1) = galoisInvertibleProb q n * (1 - (q : ℝ)⁻¹ ^ (n + 1)) := by
  simp [galoisInvertibleProb, Finset.prod_range_succ]

lemma galoisInvertibleProb_eq_prod_Icc (q n : ℕ) :
    galoisInvertibleProb q n = ∏ i ∈ Finset.Icc 1 n, (1 - (q : ℝ)⁻¹ ^ i) := by
  rw [galoisInvertibleProb]
  refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos i, hi⟩
  · intro i₁ _ i₂ _ h
    exact Nat.succ.inj h
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rfl

/-- Limiting Galois singularity probability $\alpha_q = 1 - \prod_{i=1}^\infty (1 - q^{-i})$. -/
noncomputable def galoisSingularityProb (q : ℕ) : ℝ :=
  1 - ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1))

theorem galoisSingularityProb_def (q : ℕ) :
    galoisSingularityProb q = 1 - ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1)) := by
  rfl

lemma one_sub_galoisSingularityProb (q : ℕ) :
    1 - galoisSingularityProb q = ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1)) := by
  rw [galoisSingularityProb_def]
  ring

private lemma inv_lt_one_of_two_le {q : ℕ} (hq : 2 ≤ q) : (q : ℝ)⁻¹ < 1 := by
  have h1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact inv_lt_one_of_one_lt₀ h1

private lemma norm_inv_lt_one_of_two_le {q : ℕ} (hq : 2 ≤ q) : ‖(q : ℝ)⁻¹‖ < 1 := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q))]
  exact inv_lt_one_of_two_le hq

/-- Convergence of the infinite Galois product `∏_{i ≥ 1} (1 - q⁻¹ ^ i)` for `2 ≤ q`. -/
theorem multipliable_one_sub_inv_pow {q : ℕ} (hq : 2 ≤ q) :
    Multipliable fun i : ℕ ↦ 1 - (q : ℝ)⁻¹ ^ (i + 1) := by
  simpa using TauCeti.multipliable_one_sub_pow_mul (norm_inv_lt_one_of_two_le hq) (1 : ℝ)

/-- As `n → ∞`, `galoisInvertibleProb q n` tends to `1 - galoisSingularityProb q`. -/
theorem tendsto_galoisInvertibleProb {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (galoisInvertibleProb q) atTop (𝓝 (1 - galoisSingularityProb q)) := by
  rw [one_sub_galoisSingularityProb]
  exact (multipliable_one_sub_inv_pow hq).tendsto_prod_tprod_nat

/-- As `n → ∞`, `1 - galoisInvertibleProb q n` tends to `galoisSingularityProb q`. -/
theorem tendsto_one_sub_galoisInvertibleProb {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun n ↦ 1 - galoisInvertibleProb q n) atTop (𝓝 (galoisSingularityProb q)) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_galoisInvertibleProb hq)
  simpa [sub_sub_cancel] using h

lemma galoisInvertibleProb_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 0 < galoisInvertibleProb q n := by
  refine Finset.prod_pos fun i _ ↦ sub_pos.mpr ?_
  exact pow_lt_one₀ (inv_nonneg.mpr (Nat.cast_nonneg q)) (inv_lt_one_of_two_le hq)
    (Nat.succ_ne_zero i)

lemma galoisInvertibleProb_le_one (q n : ℕ) : galoisInvertibleProb q n ≤ 1 := by
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · by_cases hq : q = 0
    · simp [hq]
    · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq
      exact sub_nonneg.mpr (pow_le_one₀ (inv_nonneg.mpr (Nat.cast_nonneg q))
        (inv_le_one_of_one_le₀ hq1))
  · exact sub_le_self 1 (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) _)

lemma tprod_one_sub_inv_pow_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1)) := by
  refine lt_of_le_of_ne ?_ (TauCeti.tprod_one_sub_pow_ne_zero (norm_inv_lt_one_of_two_le hq)).symm
  exact ge_of_tendsto (multipliable_one_sub_inv_pow hq).tendsto_prod_tprod_nat
    (Eventually.of_forall fun n ↦ (galoisInvertibleProb_pos hq n).le)

lemma galoisSingularityProb_lt_one {q : ℕ} (hq : 2 ≤ q) : galoisSingularityProb q < 1 := by
  rw [galoisSingularityProb_def]
  linarith [tprod_one_sub_inv_pow_pos hq]

/-- Geometric tail bound `∑ i ∈ Finset.Icc s n, (q : ℝ)⁻¹ ^ i ≤ 2 * (q : ℝ)⁻¹ ^ s` for
`2 ≤ q`. -/
lemma sum_inv_pow_Icc_le {q : ℕ} (hq : 2 ≤ q) (s n : ℕ) :
    ∑ i ∈ Finset.Icc s n, (q : ℝ)⁻¹ ^ i ≤ 2 * (q : ℝ)⁻¹ ^ s := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hq2 : (q : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hq)
  by_cases hsn : n < s
  · rw [Finset.Icc_eq_empty (not_le.mpr hsn), Finset.sum_empty]
    positivity
  · let k := n - s + 1
    have hsum_eq : ∑ i ∈ Finset.Icc s n, (q : ℝ)⁻¹ ^ i =
        (q : ℝ)⁻¹ ^ s * ∑ j ∈ Finset.range k, (q : ℝ)⁻¹ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ i - s) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        rcases Finset.mem_Icc.mp hi₁ with ⟨h1, _⟩
        rcases Finset.mem_Icc.mp hi₂ with ⟨h2, _⟩
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨s + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
        rw [← pow_add, Nat.add_sub_of_le hi1]
    have hgeom : ∑ j ∈ Finset.range k, (q : ℝ)⁻¹ ^ j ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hq0 hq2 j
    have hhalf : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
      have hgeom_id := geom_sum_mul (1 / 2 : ℝ) k
      have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      linarith
    rw [hsum_eq, mul_comm 2 _]
    exact mul_le_mul_of_nonneg_left (hgeom.trans hhalf) (pow_nonneg hq0 s)

/-- Finite product tail bound `1 - ∏ i ∈ Finset.Icc s n, (1 - q⁻¹ ^ i) ≤ 2 * q⁻¹ ^ s` for
`2 ≤ q`. -/
lemma one_sub_prod_Icc_le {q : ℕ} (hq : 2 ≤ q) (s n : ℕ) :
    1 - ∏ i ∈ Finset.Icc s n, (1 - (q : ℝ)⁻¹ ^ i) ≤ 2 * (q : ℝ)⁻¹ ^ s := by
  have h0 : ∀ i ∈ Finset.Icc s n, (0 : ℝ) ≤ (q : ℝ)⁻¹ ^ i := fun i _ ↦
    pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) i
  have h1 : ∀ i ∈ Finset.Icc s n, (q : ℝ)⁻¹ ^ i ≤ 1 := fun i _ ↦
    pow_le_one₀ (inv_nonneg.mpr (Nat.cast_nonneg q)) (inv_lt_one_of_two_le hq).le
  exact (one_sub_prod_le_sum (Finset.Icc s n) h0 h1).trans (sum_inv_pow_Icc_le hq s n)

/-- Upper bound `galoisSingularityProb q ≤ 2 / q` for all `2 ≤ q`. -/
theorem galoisSingularityProb_le_two_div {q : ℕ} (hq : 2 ≤ q) :
    galoisSingularityProb q ≤ 2 / (q : ℝ) := by
  refine le_of_tendsto (tendsto_one_sub_galoisInvertibleProb hq) ?_
  refine Eventually.of_forall fun n ↦ ?_
  rw [galoisInvertibleProb_eq_prod_Icc]
  have h := one_sub_prod_Icc_le hq 1 n
  simpa [div_eq_mul_inv] using h

/-- Strict lower bound `1 / q < galoisSingularityProb q` for all `2 ≤ q`. -/
theorem inv_lt_galoisSingularityProb {q : ℕ} (hq : 2 ≤ q) :
    (q : ℝ)⁻¹ < galoisSingularityProb q := by
  have hnorm : ‖(q : ℝ)⁻¹‖ < 1 := norm_inv_lt_one_of_two_le hq
  have h01 : ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1)) =
      (1 - (q : ℝ)⁻¹) * ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1) * (q : ℝ)⁻¹) := by
    simpa [mul_one] using TauCeti.tprod_one_sub_pow_mul_eq hnorm (1 : ℝ)
  have h02 : ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1) * (q : ℝ)⁻¹) =
      (1 - (q : ℝ)⁻¹ * (q : ℝ)⁻¹) *
        ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1) * ((q : ℝ)⁻¹ * (q : ℝ)⁻¹)) :=
    TauCeti.tprod_one_sub_pow_mul_eq hnorm (q : ℝ)⁻¹
  have hm3 : Multipliable fun i : ℕ ↦ 1 - (q : ℝ)⁻¹ ^ (i + 1) * ((q : ℝ)⁻¹ * (q : ℝ)⁻¹) :=
    TauCeti.multipliable_one_sub_pow_mul hnorm ((q : ℝ)⁻¹ * (q : ℝ)⁻¹)
  have hterm0 : ∀ i : ℕ, 0 ≤ (q : ℝ)⁻¹ ^ (i + 1) * ((q : ℝ)⁻¹ * (q : ℝ)⁻¹) := fun i ↦ by
    have : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    positivity
  have hterm1 : ∀ i : ℕ, (q : ℝ)⁻¹ ^ (i + 1) * ((q : ℝ)⁻¹ * (q : ℝ)⁻¹) ≤ 1 := fun i ↦ by
    have hle1 : (q : ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_two_le hq).le
    have h0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    calc
      (q : ℝ)⁻¹ ^ (i + 1) * ((q : ℝ)⁻¹ * (q : ℝ)⁻¹) ≤ 1 * (1 * 1) := by
        gcongr
        exact pow_le_one₀ h0 hle1
      _ = 1 := by ring
  have htail3_le : ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1) * ((q : ℝ)⁻¹ * (q : ℝ)⁻¹)) ≤ 1 := by
    refine le_of_tendsto hm3.tendsto_prod_tprod_nat (Eventually.of_forall fun n ↦ ?_)
    exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hterm1 i))
      (fun i _ ↦ sub_le_self 1 (hterm0 i))
  have h2_pos : 0 < (q : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
    have : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < q))
    positivity
  have h2_le1 : (q : ℝ)⁻¹ * (q : ℝ)⁻¹ ≤ 1 := by
    have : (q : ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_two_le hq).le
    have : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    nlinarith
  have htail_lt : ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1) * (q : ℝ)⁻¹) < 1 := by
    rw [h02]
    have hmul : (1 - (q : ℝ)⁻¹ * (q : ℝ)⁻¹) *
        ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1) * ((q : ℝ)⁻¹ * (q : ℝ)⁻¹)) ≤
        1 - (q : ℝ)⁻¹ * (q : ℝ)⁻¹ :=
      mul_le_of_le_one_right (sub_nonneg.mpr h2_le1) htail3_le
    linarith
  have h1q_pos : 0 < 1 - (q : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_two_le hq)
  rw [galoisSingularityProb_def, h01]
  have hlt : (1 - (q : ℝ)⁻¹) * ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1) * (q : ℝ)⁻¹) < 1 - (q : ℝ)⁻¹ :=
    mul_lt_of_lt_one_right h1q_pos htail_lt
  linarith

/-- Characteristic-two evaluation bound: `5 / 8 ≤ galoisSingularityProb 2`. -/
theorem five_eighths_le_galoisSingularityProb_two :
    (5 / 8 : ℝ) ≤ galoisSingularityProb 2 := by
  have hq : (2 : ℕ) ≤ 2 := le_rfl
  have hm := multipliable_one_sub_inv_pow hq
  have hle : ∏' i : ℕ, (1 - (2 : ℝ)⁻¹ ^ (i + 1)) ≤ 3 / 8 := by
    refine le_of_tendsto hm.tendsto_prod_tprod_nat ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hsplit : Finset.range n = Finset.range 2 ∪ Finset.Ico 2 n := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 n) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hhead : ∏ i ∈ Finset.range 2, (1 - ((2 : ℕ) : ℝ)⁻¹ ^ (i + 1)) = 3 / 8 := by
      norm_num [Finset.prod_range_succ]
    have htail_le : ∏ i ∈ Finset.Ico 2 n, (1 - ((2 : ℕ) : ℝ)⁻¹ ^ (i + 1)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
      · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      · exact sub_le_self 1 (pow_nonneg (by norm_num) _)
    rw [hhead]
    exact mul_le_of_le_one_right (by norm_num) htail_le
  rw [galoisSingularityProb_def]
  linarith

/-- Uniform upper bound `galoisSingularityProb q < 9 / 20` for all `3 ≤ q`. -/
theorem galoisSingularityProb_lt_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    galoisSingularityProb q < 9 / 20 := by
  have hq2 : 2 ≤ q := by omega
  have hm := multipliable_one_sub_inv_pow hq2
  have hge : (5358080 / 9565938 : ℝ) ≤ ∏' i : ℕ, (1 - (q : ℝ)⁻¹ ^ (i + 1)) := by
    refine ge_of_tendsto hm.tendsto_prod_tprod_nat ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hsplit : Finset.range n = Finset.range 4 ∪ Finset.Ico 4 n := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 n) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
    have hqinv : (q : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast hq)
    have hqnonneg : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    have hterm_ge : ∀ i : ℕ, 1 - (3 : ℝ)⁻¹ ^ (i + 1) ≤ 1 - (q : ℝ)⁻¹ ^ (i + 1) := fun i ↦
      sub_le_sub_left (pow_le_pow_left₀ hqnonneg hqinv _) 1
    have h3_nonneg : ∀ i : ℕ, (0 : ℝ) ≤ 1 - (3 : ℝ)⁻¹ ^ (i + 1) := fun i ↦
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have hhead_ge : (33280 / 59049 : ℝ) ≤ ∏ i ∈ Finset.range 4, (1 - (q : ℝ)⁻¹ ^ (i + 1)) := by
      have h3head : (33280 / 59049 : ℝ) = ∏ i ∈ Finset.range 4, (1 - (3 : ℝ)⁻¹ ^ (i + 1)) := by
        norm_num [Finset.prod_range_succ]
      rw [h3head]
      exact Finset.prod_le_prod₀ (fun i _ ↦ h3_nonneg i) (fun i _ ↦ hterm_ge i)
    have htail_ge : (161 / 162 : ℝ) ≤ ∏ i ∈ Finset.Ico 4 n, (1 - (q : ℝ)⁻¹ ^ (i + 1)) := by
      have h3tail : ∏ i ∈ Finset.Ico 4 n, (1 - (3 : ℝ)⁻¹ ^ (i + 1)) ≤
          ∏ i ∈ Finset.Ico 4 n, (1 - (q : ℝ)⁻¹ ^ (i + 1)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ h3_nonneg i) (fun i _ ↦ hterm_ge i)
      have hsum_tail : ∑ i ∈ Finset.Ico 4 n, (3 : ℝ)⁻¹ ^ (i + 1) ≤ 1 / 162 := by
        have hrew : ∑ i ∈ Finset.Ico 4 n, (3 : ℝ)⁻¹ ^ (i + 1) =
            (3 : ℝ)⁻¹ ^ 5 * ∑ j ∈ Finset.range (n - 4), (3 : ℝ)⁻¹ ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun i _ ↦ i - 4) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega)
          · intro i₁ hi₁ i₂ hi₂ h
            have h1 := Finset.mem_Ico.mp hi₁
            have h2 := Finset.mem_Ico.mp hi₂
            omega
          · intro j hj; refine ⟨4 + j, Finset.mem_Ico.mpr ⟨by omega, by
              have := Finset.mem_range.mp hj; omega⟩, by omega⟩
          · intro i hi
            have hi' := Finset.mem_Ico.mp hi
            rw [← pow_add, show 5 + (i - 4) = i + 1 by omega]
        have hgeom_le : ∑ j ∈ Finset.range (n - 4), (3 : ℝ)⁻¹ ^ j ≤ (3 / 2 : ℝ) := by
          have hgeom_id := geom_sum_mul (3 : ℝ)⁻¹ (n - 4)
          have hnonneg : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ (n - 4) := by positivity
          linarith
        rw [hrew]
        nlinarith [show (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ 5 by positivity,
          show (3 : ℝ)⁻¹ ^ 5 * (3 / 2 : ℝ) = 1 / 162 by norm_num]
      have h1m := one_sub_prod_le_sum (Finset.Ico 4 n) (r := fun i ↦ (3 : ℝ)⁻¹ ^ (i + 1))
        (fun i _ ↦ by positivity) (fun i _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
      linarith
    rw [hsplit, Finset.prod_union hdisj]
    have hcalc : (5358080 / 9565938 : ℝ) = (33280 / 59049) * (161 / 162) := by norm_num
    rw [hcalc]
    exact mul_le_mul hhead_ge htail_ge (by norm_num)
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ hqnonneg
        (inv_lt_one_of_two_le hq2).le))
  rw [galoisSingularityProb_def]
  linarith

end GaloisProducts

/-! ### 2. Exact Determinant Distribution and Row-Rescaling Symmetry -/

section MatrixDistribution

private lemma measurableSingletonClass_matrix (m n F : Type*)
    [MeasurableSpace F] [MeasurableSingletonClass F] [Finite m] [Finite n] :
    MeasurableSingletonClass (Matrix m n F) :=
  ⟨fun A ↦ by
    have hpre : (Matrix.ofMeasurableEquiv m n F).symm ⁻¹' {Matrix.of.symm A} = {A} := by
      ext B
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Matrix.ofMeasurableEquiv_symm_apply]
      exact ⟨fun h ↦ by ext i j; exact congrFun (congrFun h i) j, fun h ↦ by subst h; rfl⟩
    rw [← hpre]
    exact (Matrix.ofMeasurableEquiv m n F).symm.measurable (measurableSet_singleton _)⟩

private lemma uniformOn_univ_card_ratio {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (s : Set α) :
    (uniformOn (Set.univ : Set α)).real s =
      (Nat.card s : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have : DiscreteMeasurableSpace α := MeasurableSingletonClass.toDiscreteMeasurableSpace
  rw [Measure.real_def, uniformOn_univ, ENNReal.toReal_div,
    Measure.count_apply_finite' s.toFinite (MeasurableSet.of_discrete), ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Nat.card_eq_fintype_card, Set.Finite.card_toFinset]

/-- Equivalence between `GL (Fin n) F` and `{A : Matrix (Fin n) (Fin n) F // A.det ≠ 0}` over a
field `F`. -/
@[expose]
noncomputable def glEquivDetNeZero (n : ℕ) (F : Type*) [Field F] :
    GL (Fin n) F ≃ {A : Matrix (Fin n) (Fin n) F // A.det ≠ 0} where
  toFun g := ⟨g.1, (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit |>.ne_zero⟩
  invFun A := Matrix.GeneralLinearGroup.mk'' A.1 (isUnit_iff_ne_zero.mpr A.2)
  left_inv g := by ext i j; rfl
  right_inv A := by ext i j; rfl

@[simp]
lemma coe_glEquivDetNeZero (n : ℕ) (F : Type*) [Field F] (g : GL (Fin n) F) :
    ((glEquivDetNeZero n F g : {A : Matrix (Fin n) (Fin n) F // A.det ≠ 0}) :
      Matrix (Fin n) (Fin n) F) = g.1 := rfl

@[simp]
lemma coe_glEquivDetNeZero_symm (n : ℕ) (F : Type*) [Field F]
    (A : {A : Matrix (Fin n) (Fin n) F // A.det ≠ 0}) :
    ((glEquivDetNeZero n F).symm A).1 = A.1 := rfl

/-- Exact number of invertible `n × n` matrices over a finite field `F`. -/
theorem card_det_ne_zero_matrix (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Nat.card {A : Matrix (Fin n) (Fin n) F // A.det ≠ 0} =
      ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) := by
  rw [← Nat.card_congr (glEquivDetNeZero n F), Matrix.card_GL_field]

/-- Exact probability that a uniformly random `n × n` matrix over a finite field `F` is
invertible (`det ≠ 0`). -/
theorem measureReal_det_ne_zero_uniformOn (n : ℕ) (F : Type*) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] :
    (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.det ≠ 0} =
      galoisInvertibleProb (Fintype.card F) n := by
  classical
  have : MeasurableSingletonClass (Matrix (Fin n) (Fin n) F) :=
    measurableSingletonClass_matrix (Fin n) (Fin n) F
  have hqpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : Nat.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n * n) := by
    rw [Matrix.card_matrix, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard_fin : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n * n) := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hnat : Nat.card ↥{A : Matrix (Fin n) (Fin n) F | A.det ≠ 0} =
      Nat.card {A : Matrix (Fin n) (Fin n) F // A.det ≠ 0} := rfl
  rw [uniformOn_univ_card_ratio, hnat, card_det_ne_zero_matrix, hcard_fin]
  push_cast
  have hpow : ((Fintype.card F : ℝ) ^ (n * n)) = ∏ _i : Fin n, (Fintype.card F : ℝ) ^ n := by
    rw [Finset.prod_const, Finset.card_fin, ← pow_mul]
  rw [hpow, ← Finset.prod_div_distrib]
  have hcast : ∀ i : Fin n,
      (((Fintype.card F ^ n - Fintype.card F ^ (i : ℕ) : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ n) =
        1 - (Fintype.card F : ℝ)⁻¹ ^ (n - (i : ℕ)) := fun i ↦ by
    have hle : Fintype.card F ^ (i : ℕ) ≤ Fintype.card F ^ n :=
      Nat.pow_le_pow_right Fintype.card_pos i.isLt.le
    rw [Nat.cast_sub hle, sub_div]
    push_cast
    rw [div_self (pow_ne_zero n hqpos.ne')]
    congr 1
    rw [inv_pow, pow_sub₀ _ hqpos.ne' i.isLt.le, mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
  simp_rw [hcast]
  rw [galoisInvertibleProb]
  refine Finset.prod_bij (fun i _ ↦ n - 1 - (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ _ i₂ _ h
    ext
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨⟨n - 1 - j, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro i _
    have hi : (i : ℕ) < n := i.isLt
    congr 2
    omega

/-- Exact probability that a uniformly random `n × n` matrix over a finite field `F` is singular
(`det = 0`). -/
theorem measureReal_det_eq_zero_uniformOn (n : ℕ) (F : Type*) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] :
    (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.det = 0} =
      1 - galoisInvertibleProb (Fintype.card F) n := by
  classical
  have : MeasurableSingletonClass (Matrix (Fin n) (Fin n) F) :=
    measurableSingletonClass_matrix (Fin n) (Fin n) F
  have : DiscreteMeasurableSpace (Matrix (Fin n) (Fin n) F) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hcompl : ({A : Matrix (Fin n) (Fin n) F | A.det = 0} : Set _) =
      ({A : Matrix (Fin n) (Fin n) F | A.det ≠ 0})ᶜ := by ext A; simp
  rw [hcompl, probReal_compl_eq_one_sub (MeasurableSet.of_discrete),
    measureReal_det_ne_zero_uniformOn]

/-- Bijection on `Matrix (Fin n) (Fin n) R` (`1 ≤ n`) scaling row `0` by a unit `c : Rˣ`. -/
@[expose]
def updateRowScaleEquiv {n : ℕ} {R : Type*} (hn : 1 ≤ n) [Monoid R] (c : Rˣ) :
    Matrix (Fin n) (Fin n) R ≃ Matrix (Fin n) (Fin n) R where
  toFun A := A.updateRow ⟨0, hn⟩ (fun j ↦ (c : R) * A ⟨0, hn⟩ j)
  invFun A := A.updateRow ⟨0, hn⟩ (fun j ↦ ((c⁻¹ : Rˣ) : R) * A ⟨0, hn⟩ j)
  left_inv A := by
    ext i j
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp [← mul_assoc]
    · simp [hi]
  right_inv A := by
    ext i j
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp [← mul_assoc]
    · simp [hi]

@[simp]
lemma det_updateRowScaleEquiv {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n) (c : Rˣ)
    (A : Matrix (Fin n) (Fin n) R) :
    (updateRowScaleEquiv hn c A).det = (c : R) * A.det := by
  change (A.updateRow ⟨0, hn⟩ ((c : R) • A ⟨0, hn⟩)).det = (c : R) * A.det
  rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

@[simp]
lemma permanent_updateRowScaleEquiv {n : ℕ} {R : Type*} [CommSemiring R] (hn : 1 ≤ n) (c : Rˣ)
    (A : Matrix (Fin n) (Fin n) R) :
    (updateRowScaleEquiv hn c A).permanent = (c : R) * A.permanent := by
  change (A.updateRow ⟨0, hn⟩ ((c : R) • A ⟨0, hn⟩)).permanent = (c : R) * A.permanent
  rw [Matrix.permanent_updateRow_smul, Matrix.updateRow_eq_self]

private lemma uniformOn_univ_preimage_equiv {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (e : α ≃ α) (s : Set α) :
    (uniformOn (Set.univ : Set α)).real (e ⁻¹' s) = (uniformOn (Set.univ : Set α)).real s := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [uniformOn_univ_card_ratio, uniformOn_univ_card_ratio]
  congr 1
  exact congrArg Nat.cast (Nat.card_congr
    { toFun := fun a ↦ ⟨e a.1, a.2⟩
      invFun := fun b ↦ ⟨e.symm b.1, by simp [b.2]⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) })

/-- Equidistribution of `Matrix.det` on nonzero elements of `F` for `1 ≤ n`. -/
theorem measureReal_det_eq_of_ne_zero {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.det = x} =
      (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.det = y} := by
  classical
  have : MeasurableSingletonClass (Matrix (Fin n) (Fin n) F) :=
    measurableSingletonClass_matrix (Fin n) (Fin n) F
  let c : Fˣ := Units.mk0 (x * y⁻¹) (mul_ne_zero hx (inv_ne_zero hy))
  have hpre : updateRowScaleEquiv hn c ⁻¹' {A : Matrix (Fin n) (Fin n) F | A.det = x} =
      {A : Matrix (Fin n) (Fin n) F | A.det = y} := by
    ext A
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, det_updateRowScaleEquiv]
    change (x * y⁻¹) * A.det = x ↔ A.det = y
    constructor
    · intro h
      have h1 : x⁻¹ * ((x * y⁻¹) * A.det) = x⁻¹ * x := congrArg (x⁻¹ * ·) h
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hx, one_mul] at h1
      have h2 : y * (y⁻¹ * A.det) = y * 1 := congrArg (y * ·) h1
      rwa [← mul_assoc, mul_inv_cancel₀ hy, one_mul, mul_one] at h2
    · intro h
      rw [h, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  rw [← hpre, uniformOn_univ_preimage_equiv]

/-- Equidistribution of `Matrix.permanent` on nonzero elements of `F` for `1 ≤ n`. -/
theorem measureReal_permanent_eq_of_ne_zero {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.permanent = x} =
      (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.permanent = y} := by
  classical
  have : MeasurableSingletonClass (Matrix (Fin n) (Fin n) F) :=
    measurableSingletonClass_matrix (Fin n) (Fin n) F
  let c : Fˣ := Units.mk0 (x * y⁻¹) (mul_ne_zero hx (inv_ne_zero hy))
  have hpre : updateRowScaleEquiv hn c ⁻¹' {A : Matrix (Fin n) (Fin n) F | A.permanent = x} =
      {A : Matrix (Fin n) (Fin n) F | A.permanent = y} := by
    ext A
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, permanent_updateRowScaleEquiv]
    change (x * y⁻¹) * A.permanent = x ↔ A.permanent = y
    constructor
    · intro h
      have h1 : x⁻¹ * ((x * y⁻¹) * A.permanent) = x⁻¹ * x := congrArg (x⁻¹ * ·) h
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hx, one_mul] at h1
      have h2 : y * (y⁻¹ * A.permanent) = y * 1 := congrArg (y * ·) h1
      rwa [← mul_assoc, mul_inv_cancel₀ hy, one_mul, mul_one] at h2
    · intro h
      rw [h, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  rw [← hpre, uniformOn_univ_preimage_equiv]

/-- Exact formula for `Pr[det A = x]` for nonzero `x : F` (`1 ≤ n`). -/
theorem measureReal_det_eq_of_ne_zero_val {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {x : F} (hx : x ≠ 0) :
    (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.det = x} =
      galoisInvertibleProb (Fintype.card F) n / ((Fintype.card F : ℝ) - 1) := by
  classical
  have : MeasurableSingletonClass (Matrix (Fin n) (Fin n) F) :=
    measurableSingletonClass_matrix (Fin n) (Fin n) F
  have : DiscreteMeasurableSpace (Matrix (Fin n) (Fin n) F) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  let P : Measure (Matrix (Fin n) (Fin n) F) := uniformOn Set.univ
  have hsum : ∑ y ∈ Finset.univ.erase (0 : F), P.real {A | A.det = y} =
      P.real {A | A.det ≠ 0} := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.erase (0 : F)) : Set F)
        (fun y ↦ {A : Matrix (Fin n) (Fin n) F | A.det = y}) := fun y₁ _ y₂ _ hne ↦
      Set.disjoint_left.mpr fun A h1 h2 ↦ hne (h1.symm.trans h2)
    have hunion : (⋃ y ∈ Finset.univ.erase (0 : F),
        ({A : Matrix (Fin n) (Fin n) F | A.det = y} : Set _)) = {A | A.det ≠ 0} := by
      ext A
      simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Set.mem_ofPred_eq, ne_eq]
      exact ⟨fun ⟨y, hy0, hAy⟩ ↦ hAy.symm ▸ hy0, fun hA ↦ ⟨A.det, hA, rfl⟩⟩
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete), hunion]
  have hconst : ∑ y ∈ Finset.univ.erase (0 : F), P.real {A | A.det = y} =
      ((Fintype.card F : ℝ) - 1) * P.real {A | A.det = x} := by
    have heq : ∀ y ∈ Finset.univ.erase (0 : F),
        P.real {A | A.det = y} = P.real {A | A.det = x} := fun y hy ↦
      measureReal_det_eq_of_ne_zero hn F (Finset.mem_erase.mp hy).1 hx
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  have hne : ((Fintype.card F : ℝ) - 1) ≠ 0 := by
    have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    linarith
  rw [hconst, measureReal_det_ne_zero_uniformOn] at hsum
  exact eq_div_of_mul_eq hne (by simpa [mul_comm] using hsum)

/-- Exact formula for `Pr[permanent A = x]` in terms of `Pr[permanent A = 0]` for nonzero `x : F`
(`1 ≤ n`). -/
theorem measureReal_permanent_eq_of_ne_zero_val {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] {x : F} (hx : x ≠ 0) :
    (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.permanent = x} =
      (1 - (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.permanent = 0}) /
        ((Fintype.card F : ℝ) - 1) := by
  classical
  have : MeasurableSingletonClass (Matrix (Fin n) (Fin n) F) :=
    measurableSingletonClass_matrix (Fin n) (Fin n) F
  have : DiscreteMeasurableSpace (Matrix (Fin n) (Fin n) F) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  let P : Measure (Matrix (Fin n) (Fin n) F) := uniformOn Set.univ
  have hsum : ∑ y ∈ Finset.univ.erase (0 : F), P.real {A | A.permanent = y} =
      P.real {A | A.permanent ≠ 0} := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.erase (0 : F)) : Set F)
        (fun y ↦ {A : Matrix (Fin n) (Fin n) F | A.permanent = y}) := fun y₁ _ y₂ _ hne ↦
      Set.disjoint_left.mpr fun A h1 h2 ↦ hne (h1.symm.trans h2)
    have hunion : (⋃ y ∈ Finset.univ.erase (0 : F),
        ({A : Matrix (Fin n) (Fin n) F | A.permanent = y} : Set _)) = {A | A.permanent ≠ 0} := by
      ext A
      simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Set.mem_ofPred_eq, ne_eq]
      exact ⟨fun ⟨y, hy0, hAy⟩ ↦ hAy.symm ▸ hy0, fun hA ↦ ⟨A.permanent, hA, rfl⟩⟩
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete), hunion]
  have hcompl : P.real {A | A.permanent ≠ 0} = 1 - P.real {A | A.permanent = 0} := by
    have hset : ({A : Matrix (Fin n) (Fin n) F | A.permanent ≠ 0} : Set _) =
        ({A : Matrix (Fin n) (Fin n) F | A.permanent = 0})ᶜ := by ext A; simp
    rw [hset, probReal_compl_eq_one_sub (MeasurableSet.of_discrete)]
  have hconst : ∑ y ∈ Finset.univ.erase (0 : F), P.real {A | A.permanent = y} =
      ((Fintype.card F : ℝ) - 1) * P.real {A | A.permanent = x} := by
    have heq : ∀ y ∈ Finset.univ.erase (0 : F),
        P.real {A | A.permanent = y} = P.real {A | A.permanent = x} := fun y hy ↦
      measureReal_permanent_eq_of_ne_zero hn F (Finset.mem_erase.mp hy).1 hx
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  have hne : ((Fintype.card F : ℝ) - 1) ≠ 0 := by
    have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    linarith
  rw [hconst, hcompl] at hsum
  exact eq_div_of_mul_eq hne (by simpa [mul_comm] using hsum)

/-- Limiting distribution of `Matrix.det` for uniformly random `n × n` matrices over any finite
field `F`. -/
theorem tendsto_measureReal_det_uniformOn (F : Type*) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] [DecidableEq F] (x : F) :
    Tendsto
      (fun n : ℕ ↦ (uniformOn (Set.univ : Set (Matrix (Fin n) (Fin n) F))).real {A | A.det = x})
      atTop
      (nhds (if x = 0 then galoisSingularityProb (Fintype.card F)
        else (1 - galoisSingularityProb (Fintype.card F)) / ((Fintype.card F : ℝ) - 1))) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte]
    simp_rw [measureReal_det_eq_zero_uniformOn]
    exact tendsto_one_sub_galoisInvertibleProb hq
  · simp only [hx, ↓reduceIte]
    have hlim : Tendsto
        (fun n ↦ galoisInvertibleProb (Fintype.card F) n / ((Fintype.card F : ℝ) - 1))
        atTop (𝓝 ((1 - galoisSingularityProb (Fintype.card F)) / ((Fintype.card F : ℝ) - 1))) :=
      (tendsto_galoisInvertibleProb hq).div_const _
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (measureReal_det_eq_of_ne_zero_val hn F hx).symm

end MatrixDistribution

end PaperLib.ProbabilityTheory
