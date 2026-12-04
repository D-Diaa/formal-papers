/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Krawczyk

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Krawczyk Perturbation Bounds, Convergence, Rational Bridge, and Centered Form

This module establishes quantitative perturbation bounds, regular-zero convergence,
rational-to-real certification, and centered-form polynomial interval evaluation for the interval
Krawczyk operator developed in `IntervalArithmetic.Krawczyk`.

## Main definitions

* `IntervalArithmetic.ratKrawczykBox`: rational interval Krawczyk box in `NonemptyInterval ℚ`.
* `IntervalArithmetic.ratKrawczykTest`: rational Krawczyk contraction predicate
  `boxMaxNorm K < r₂ * ρ`.
* `IntervalArithmetic.centeredPolyIntervalEval`: mean-value centered polynomial interval evaluation
  around `c` over a box `B`.

## Main results

* `IntervalArithmetic.boxMaxNorm_krawczykBox_le`,
  `IntervalArithmetic.mvPolyIntervalEval_length_le_of_intervalNorm_le`,
  `IntervalArithmetic.krawczykOp_boxMaxNorm_le_of_bounds`,
  `IntervalArithmetic.krawczyk_poly_converges_of_isUnit`: deterministic perturbation bounds and
  convergence near every regular zero `zStar` of a multivariate polynomial system.
* `IntervalArithmetic.ratKrawczykBox_def`, `IntervalArithmetic.ratKrawczykTest_iff`,
  `IntervalArithmetic.castReal_centeredInterval`, `IntervalArithmetic.castReal_mvPolyIntervalEval`,
  `IntervalArithmetic.ratKrawczykTest_sound`: rational-to-real commutation and certification bridge.
* `IntervalArithmetic.centeredPolyIntervalEval_def`,
  `IntervalArithmetic.centeredPolyIntervalEval_C`,
  `IntervalArithmetic.castReal_centeredPolyIntervalEval`,
  `IntervalArithmetic.mvPoly_eval_mem_centeredPolyIntervalEval`,
  `IntervalArithmetic.intervalNorm_centeredPolyIntervalEval_le`: centered-form enclosure, rational
  lift, and norm bound.

## References

* R. Krawczyk, *Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken*,
  Computing **4** (1969), 187–201, `doi:10.1007/bf02234767`.
* R. E. Moore, *A Test for Existence of Solutions to Nonlinear Systems*, SIAM J. Numer. Anal.
  **14** (1977), 611–615, `doi:10.1137/0714040`.
* A. Neumaier, *Interval Methods for Systems of Equations*, Cambridge University Press, 1990,
  `doi:10.1017/cbo9780511526473`.
* R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*, SIAM, 2009,
  `doi:10.1137/1.9780898717716`.

## Tags

interval arithmetic, Krawczyk operator, polynomial system, centered form, verified computing
-/

public section

namespace IntervalArithmetic

open scoped BigOperators Matrix

/-! ### 1. Quantitative Bounds and Polynomial Krawczyk Convergence -/

section Convergence

variable {ι ι₁ ι₂ : Type*}

/-- **Deterministic Krawczyk Bound**: if `‖-A * gyBox‖ ≤ ε₀` and every row of `I - A * Jbox`
has interval norm sum `≤ ε₁`, then
`boxMaxNorm (krawczykBox y_hat gyBox Jbox A (centeredBox y_hat r₂ hr₂)) ≤ ε₀ + ε₁ * r₂`. -/
theorem boxMaxNorm_krawczykBox_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (y_hat : ι → ℝ) (gyBox : ι → NonemptyInterval ℝ)
    (Jbox : Matrix ι ι (NonemptyInterval ℝ)) (A : Matrix ι ι ℝ)
    {r₂ ε₀ ε₁ : ℝ} (hr₂ : 0 ≤ r₂)
    (h0 : boxMaxNorm (matMulIntervalVec (-A) gyBox) ≤ ε₀)
    (h1 : ∀ i : ι,
      ∑ j : ι, intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j) ≤ ε₁) :
    boxMaxNorm (krawczykBox y_hat gyBox Jbox A (centeredBox y_hat r₂ hr₂)) ≤ ε₀ + ε₁ * r₂ := by
  rw [boxMaxNorm_le_iff]
  intro i
  rw [krawczykBox_def, Pi.add_apply]
  refine le_trans (intervalNorm_add_le _ _) (add_le_add ?_ ?_)
  · exact le_trans (intervalNorm_le_boxMaxNorm _ i) h0
  · rw [centeredBox_sub_pureBox, intervalMatMulVec_centeredBox_zero _ hr₂ i, intervalNorm_def]
    have hnonneg : 0 ≤ (∑ j : ι,
        intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j)) * r₂ :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ intervalNorm_nonneg _) hr₂
    simp only [centeredInterval_fst, centeredInterval_snd, zero_sub, zero_add, abs_neg,
      abs_of_nonneg hnonneg, max_self]
    exact mul_le_mul_of_nonneg_right (h1 i) hr₂

private lemma intervalNorm_le_abs_add_length_of_mem {U : NonemptyInterval ℝ} {u : ℝ} (hu : u ∈ U) :
    intervalNorm U ≤ |u| + U.length := by
  rw [intervalNorm_le_iff, NonemptyInterval.length]
  rw [NonemptyInterval.mem_def] at hu
  exact ⟨by linarith [neg_abs_le u, hu.1, hu.2], by linarith [le_abs_self u, hu.1, hu.2]⟩

/-- Uniform Lipschitz-in-radius bound on `(mvPolyIntervalEval p B).length` whenever every
coordinate satisfies `intervalNorm (B i) ≤ M` (with `1 ≤ M`). -/
theorem mvPolyIntervalEval_length_le_of_intervalNorm_le [Fintype ι] [Nonempty ι]
    (p : MvPolynomial ι ℝ) {M : ℝ} (hM1 : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ι → NonemptyInterval ℝ,
      (∀ i, intervalNorm (B i) ≤ M) →
      (mvPolyIntervalEval p B).length ≤ C * boxMaxRadius B := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  let dmax : (ι →₀ ℕ) → ℕ := fun m ↦ m.support.sup m
  let termCoeff : (ι →₀ ℕ) → ℝ := fun m ↦
    |p.coeff m| * (2 * (m.support.card * (M ^ dmax m) ^ (m.support.card - 1) *
      (∑ i ∈ m.support, (m i : ℝ) * M ^ (m i - 1))))
  refine ⟨∑ m ∈ p.support, termCoeff m, Finset.sum_nonneg fun m _ ↦ by positivity, ?_⟩
  intro B hBnorm
  rw [mvPolyIntervalEval_def, NonemptyInterval.length_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [length_smul]
  set Mm := M ^ dmax m
  have hMm0 : 0 ≤ Mm := pow_nonneg hM0 _
  set δ := (∑ i ∈ m.support, (m i : ℝ) * M ^ (m i - 1)) * (2 * boxMaxRadius B)
  have hpow_norm : ∀ i ∈ m.support, intervalNorm (pow (B i) (m i)) ≤ Mm := fun i hi ↦
    le_trans (intervalNorm_pow_le (B i) (m i)) (le_trans (pow_le_pow_left₀
      (intervalNorm_nonneg _) (hBnorm i) (m i)) (pow_le_pow_right₀ hM1 (Finset.le_sup hi)))
  have hpow_len : ∀ i ∈ m.support, (pow (B i) (m i)).length ≤ δ := fun i hi ↦ by
    have hlenB : (B i).length ≤ 2 * boxMaxRadius B := by
      rw [← two_mul_radius]
      exact mul_le_mul_of_nonneg_left (radius_le_boxMaxRadius B i) (by norm_num)
    have h1 := length_pow_le (B i) (m i)
    have h2 : (m i : ℝ) * intervalNorm (B i) ^ (m i - 1) * (B i).length ≤
        ((m i : ℝ) * M ^ (m i - 1)) * (2 * boxMaxRadius B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (intervalNorm_nonneg _) (hBnorm i) _) (Nat.cast_nonneg _))
        hlenB (NonemptyInterval.length_nonneg _) (by positivity)
    have h3 : (m i : ℝ) * M ^ (m i - 1) ≤ ∑ j ∈ m.support, (m j : ℝ) * M ^ (m j - 1) :=
      Finset.single_le_sum (f := fun j ↦ (m j : ℝ) * M ^ (m j - 1)) (fun j _ ↦ by positivity) hi
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h3
      (mul_nonneg (by norm_num) (boxMaxRadius_nonneg B))))
  have hprod := length_finProd_le m.support hMm0 hpow_norm hpow_len
  refine le_trans (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) ?_
  dsimp only [termCoeff, δ]
  exact le_of_eq (by ring)

/-- **Quantitative Perturbation Bound for Parameterized Krawczyk**: around any point `zStar`
inside `I × J`, `boxMaxNorm (krawczykOp ...)` is controlled explicitly by the residual
`‖F (x_hat, y_hat)‖`, box evaluation width `w_F`, preconditioner defect `I - A * Jy zStar`, and
Jacobian width `w_J`. -/
theorem krawczykOp_boxMaxNorm_le_of_bounds [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {F : (ι₁ ⊕ ι₂ → ℝ) → (ι₂ → ℝ)}
    {Fbox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → ι₂ → NonemptyInterval ℝ}
    {Jy : (ι₁ ⊕ ι₂ → ℝ) → Matrix ι₂ ι₂ ℝ}
    {JyBox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → Matrix ι₂ ι₂ (NonemptyInterval ℝ)}
    {x_hat : ι₁ → ℝ} {y_hat : ι₂ → ℝ} {r₁ r₂ M_A δ_F w_F ε_A w_J : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (A : Matrix ι₂ ι₂ ℝ) {zStar : ι₁ ⊕ ι₂ → ℝ}
    (hFbox : IsVectorIntervalExt F Fbox) (hJbox : IsMatrixIntervalExt Jy JyBox)
    (hzStar : boxMem zStar (Sum.elim (centeredBox x_hat r₁ hr₁) (centeredBox y_hat r₂ hr₂)))
    (hA : ∀ i : ι₂, ∑ k : ι₂, |A i k| ≤ M_A)
    (hres : ‖F (Sum.elim x_hat y_hat)‖ ≤ δ_F)
    (hwF : ∀ k : ι₂,
      (Fbox (Sum.elim (centeredBox x_hat r₁ hr₁) (pureBox y_hat)) k).length ≤ w_F)
    (hinv : ∀ i : ι₂, ∑ j : ι₂, |(1 - A * Jy zStar) i j| ≤ ε_A)
    (hwJ : ∀ k j : ι₂,
      (JyBox (Sum.elim (centeredBox x_hat r₁ hr₁) (centeredBox y_hat r₂ hr₂)) k j).length ≤ w_J) :
    boxMaxNorm (krawczykOp Fbox JyBox x_hat y_hat r₁ r₂ hr₁ hr₂ A) ≤
      M_A * (δ_F + w_F) + (ε_A + M_A * (Fintype.card ι₂ : ℝ) * w_J) * r₂ := by
  let I := centeredBox x_hat r₁ hr₁
  let J := centeredBox y_hat r₂ hr₂
  let gyBox := Fbox (Sum.elim I (pureBox y_hat))
  let Jbox := JyBox (Sum.elim I J)
  refine boxMaxNorm_krawczykBox_le y_hat gyBox Jbox A hr₂ ?_ ?_
  · -- Step 1: Bound the residual term `‖-A * gyBox‖ ≤ M_A * (δ_F + w_F)`.
    rw [boxMaxNorm_le_iff]
    intro i
    rw [matMulIntervalVec_def]
    refine le_trans (intervalNorm_sum_le _ _) ?_
    have hterm : ∀ k : ι₂,
        intervalNorm (smul ((-A) i k) (gyBox k)) ≤ |A i k| * (δ_F + w_F) := by
      intro k
      rw [intervalNorm_smul, Matrix.neg_apply, abs_neg]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hxhy : boxMem (Sum.elim x_hat y_hat) (Sum.elim I (pureBox y_hat)) := by
        refine boxMem_sumElim_iff.mpr ⟨?_, boxMem_pureBox y_hat⟩
        exact (mem_centeredBox_iff hr₁).mpr fun j ↦ by simp [hr₁]
      have hmem : F (Sum.elim x_hat y_hat) k ∈ gyBox k := hFbox k _ _ hxhy
      exact le_trans (intervalNorm_le_abs_add_length_of_mem hmem)
        (add_le_add (le_trans (norm_le_pi_norm (F (Sum.elim x_hat y_hat)) k) hres) (hwF k))
    refine le_trans (Finset.sum_le_sum fun k _ ↦ hterm k) ?_
    rw [← Finset.sum_mul]
    have hsum0 : 0 ≤ δ_F + w_F := by
      have h0 : 0 ≤ δ_F := le_trans (norm_nonneg _) hres
      have h1 : 0 ≤ w_F :=
        le_trans (NonemptyInterval.length_nonneg _) (hwF (Classical.arbitrary ι₂))
      exact add_nonneg h0 h1
    exact mul_le_mul_of_nonneg_right (hA i) hsum0
  · -- Step 2: Bound each row sum of `1 - A * Jbox` by `ε_A + M_A * |ι₂| * w_J`.
    intro i
    have hJstar : intervalMatMem (Jy zStar) Jbox := hJbox _ _ hzStar
    have hIM : intervalMatMem (1 - A * Jy zStar)
        (pureMat (1 : Matrix ι₂ ι₂ ℝ) - matMulIntervalMat A Jbox) :=
      sub_intervalMatMem (pure_intervalMatMem _) (matMul_mem_matMulIntervalMat A hJstar)
    have hterm : ∀ j : ι₂,
        intervalNorm ((pureMat (1 : Matrix ι₂ ι₂ ℝ) - matMulIntervalMat A Jbox) i j) ≤
          |(1 - A * Jy zStar) i j| + M_A * w_J := by
      intro j
      refine le_trans (intervalNorm_le_abs_add_length_of_mem (hIM i j)) (add_le_add le_rfl ?_)
      have hlen : ((pureMat (1 : Matrix ι₂ ι₂ ℝ) - matMulIntervalMat A Jbox) i j).length =
          ∑ k : ι₂, |A i k| * (Jbox k j).length := by
        simp only [Matrix.sub_apply, pureMat_apply, matMulIntervalMat_def, Matrix.of_apply,
          NonemptyInterval.length_sub, NonemptyInterval.length_pure, zero_add,
          NonemptyInterval.length_sum, length_smul]
      rw [hlen]
      have hwJ0 : 0 ≤ w_J :=
        le_trans (NonemptyInterval.length_nonneg _) (hwJ (Classical.arbitrary ι₂) j)
      refine le_trans (Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hwJ k j) (abs_nonneg _)) ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hA i) hwJ0
    refine le_trans (Finset.sum_le_sum fun j _ ↦ hterm j) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [hinv i]

private lemma mvPolyVecIntervalEval_pureY_length_le [Finite ι₁] [Finite ι₂] [Nonempty ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℝ) (zStar : ι₁ ⊕ ι₂ → ℝ) {δ : ℝ} (hδ_pos : 0 < δ)
    (k : ι₂) :
    ∃ Ck ≥ 0, ∀ x_hat y_hat r₁ r₂ (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂),
      boxMem (zStar ∘ Sum.inl) (centeredBox x_hat r₁ hr₁) →
      boxMem (zStar ∘ Sum.inr) (centeredBox y_hat r₂ hr₂) →
      r₁ ≤ δ → r₂ ≤ δ →
      (mvPolyVecIntervalEval F (Sum.elim (centeredBox x_hat r₁ hr₁) (pureBox y_hat)) k).length ≤
        Ck * r₁ := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  let M_norm : ℝ := ‖zStar‖ + 2 * δ + 1
  have hMnorm1 : 1 ≤ M_norm := by
    have h1 : 0 ≤ ‖zStar‖ := norm_nonneg _
    linarith [hδ_pos]
  obtain ⟨Ck, hCk_nn, hCk⟩ :=
    mvPolyIntervalEval_length_le_of_intervalNorm_le (F k) hMnorm1
  refine ⟨Ck, hCk_nn, fun x_hat y_hat r₁ r₂ hr₁ hr₂ hxhy_l hxhy_r hr₁δ hr₂δ ↦ ?_⟩
  let I := centeredBox x_hat r₁ hr₁
  let B := Sum.elim I (pureBox y_hat)
  have hB_norm : ∀ s, intervalNorm (B s) ≤ M_norm := fun s ↦ by
    rcases s with i | j
    · have hx := (mem_centeredBox_iff hr₁).mp hxhy_l i
      have hzn := norm_le_pi_norm zStar (Sum.inl i)
      dsimp only [Function.comp_apply] at hx
      rw [Real.norm_eq_abs] at hzn
      rw [intervalNorm_le_iff]
      simp only [B, I, Sum.elim_inl, centeredBox_apply, centeredInterval_fst,
        centeredInterval_snd, M_norm]
      constructor <;> linarith [abs_le.mp hx, abs_le.mp hzn, hr₁δ]
    · have hy := (mem_centeredBox_iff hr₂).mp hxhy_r j
      have hzn := norm_le_pi_norm zStar (Sum.inr j)
      dsimp only [Function.comp_apply] at hy
      rw [Real.norm_eq_abs] at hzn
      rw [intervalNorm_le_iff]
      change -M_norm ≤ y_hat j ∧ y_hat j ≤ M_norm
      dsimp only [M_norm]
      constructor <;> linarith [abs_le.mp hy, abs_le.mp hzn, hr₂δ, hδ_pos]
  have hrad : boxMaxRadius B ≤ r₁ := by
    rw [boxMaxRadius_le_iff]
    rintro (i | j)
    · simp [B, I]
    · simp [B, hr₁]
  exact le_trans (hCk B hB_norm) (mul_le_mul_of_nonneg_left hrad hCk_nn)

private lemma matrix_rowAbsSum_le_of_entry_close [Fintype ι₂]
    (A A₀ : Matrix ι₂ ι₂ ℝ) {η_A rowA₀ : ℝ}
    (hrowA₀ : ∀ i : ι₂, ∑ k : ι₂, |A₀ i k| ≤ rowA₀)
    (hηA_le1 : (Fintype.card ι₂ : ℝ) * η_A ≤ 1)
    (hA_close : ∀ i j : ι₂, |A i j - A₀ i j| ≤ η_A) (i : ι₂) :
    ∑ k : ι₂, |A i k| ≤ rowA₀ + 1 := by
  calc ∑ k : ι₂, |A i k|
      = ∑ k : ι₂, |(A i k - A₀ i k) + A₀ i k| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring_nf
    _ ≤ ∑ k : ι₂, (|A i k - A₀ i k| + |A₀ i k|) :=
        Finset.sum_le_sum fun k _ ↦ abs_add_le _ _
    _ = (∑ k : ι₂, |A i k - A₀ i k|) + ∑ k : ι₂, |A₀ i k| := Finset.sum_add_distrib
    _ ≤ (Fintype.card ι₂ : ℝ) * η_A + rowA₀ := by
        refine add_le_add ?_ (hrowA₀ i)
        calc ∑ k : ι₂, |A i k - A₀ i k|
            ≤ ∑ _k : ι₂, η_A := Finset.sum_le_sum fun k _ ↦ hA_close i k
          _ = (Fintype.card ι₂ : ℝ) * η_A := by simp
    _ ≤ 1 + rowA₀ := add_le_add hηA_le1 le_rfl
    _ = rowA₀ + 1 := add_comm 1 rowA₀

private lemma one_sub_mul_rowAbsSum_le_of_entry_close [Fintype ι₂] [DecidableEq ι₂]
    (A A₀ J₀ : Matrix ι₂ ι₂ ℝ) {η_A rowJ0 ρ : ℝ}
    (hA₀_mul : A₀ * J₀ = 1)
    (hrowJ0 : ∀ k : ι₂, ∑ j : ι₂, |J₀ k j| ≤ rowJ0)
    (hηA_pos : 0 ≤ η_A)
    (hηA_le2 : (Fintype.card ι₂ : ℝ) * η_A * (rowJ0 + 1) ≤ ρ / 4)
    (hA_close : ∀ i j : ι₂, |A i j - A₀ i j| ≤ η_A) (i : ι₂) :
    ∑ j : ι₂, |(1 - A * J₀) i j| ≤ ρ / 4 := by
  have heq : 1 - A * J₀ = (A₀ - A) * J₀ := by
    rw [Matrix.sub_mul, hA₀_mul]
  rw [heq]
  calc ∑ j : ι₂, |((A₀ - A) * J₀) i j|
      = ∑ j : ι₂, |∑ k : ι₂, (A₀ i k - A i k) * J₀ k j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.mul_apply, Matrix.sub_apply]
    _ ≤ ∑ j : ι₂, ∑ k : ι₂, |A₀ i k - A i k| * |J₀ k j| := by
        refine Finset.sum_le_sum fun j _ ↦ le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        exact Finset.sum_le_sum fun k _ ↦ by rw [abs_mul]
    _ = ∑ k : ι₂, |A₀ i k - A i k| * ∑ j : ι₂, |J₀ k j| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
    _ ≤ ∑ k : ι₂, η_A * (rowJ0 + 1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        refine mul_le_mul ?_ (le_trans (hrowJ0 k) (by linarith))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hηA_pos
        rw [abs_sub_comm]
        exact hA_close i k
    _ = (Fintype.card ι₂ : ℝ) * η_A * (rowJ0 + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← _root_.mul_assoc]
    _ ≤ ρ / 4 := hηA_le2

/-- **Polynomial Krawczyk Convergence at a Regular Zero**: near any point `zStar` with
`IsUnit (Jy zStar)` and target contraction `0 < ρ`, there exist thresholds `(δ, η_r, η_F, η_A)`
such that every box `I × J` containing `zStar` with `r₂ ≤ δ`, `r₁ ≤ η_r * r₂`,
`‖F (x_hat, y_hat)‖ ≤ η_F * r₂`, and `∀ i j, |A i j - (Jy zStar)⁻¹ i j| ≤ η_A` strictly passes
the interval Krawczyk test `< r₂ * ρ`. -/
theorem krawczyk_poly_converges_of_isUnit [Finite ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℝ) (zStar : ι₁ ⊕ ι₂ → ℝ)
    (hunit : IsUnit (Matrix.of fun i j : ι₂ ↦ mvPolyJacobian F zStar i (Sum.inr j)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (δ η_r η_F η_A : ℝ), 0 < δ ∧ 0 < η_r ∧ 0 < η_F ∧ 0 < η_A ∧
      ∀ (x_hat : ι₁ → ℝ) (y_hat : ι₂ → ℝ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂)
        (A : Matrix ι₂ ι₂ ℝ),
        boxMem (zStar ∘ Sum.inl) (centeredBox x_hat r₁ hr₁) →
        boxMem (zStar ∘ Sum.inr) (centeredBox y_hat r₂ hr₂.le) →
        r₂ ≤ δ → r₁ ≤ η_r * r₂ → ‖mvPolyVecEval F (Sum.elim x_hat y_hat)‖ ≤ η_F * r₂ →
        (∀ i j, |A i j - (Matrix.of fun r c : ι₂ ↦ mvPolyJacobian F zStar r (Sum.inr c))⁻¹ i j|
          ≤ η_A) →
        boxMaxNorm (krawczykOp (mvPolyVecIntervalEval F)
          (fun B ↦ Matrix.of fun i j ↦ (mvPolyJacobianIntervalEval F B) i (Sum.inr j))
          x_hat y_hat r₁ r₂ hr₁ hr₂.le A) < r₂ * ρ := by
  classical
  cases nonempty_fintype ι₁
  -- Step 1: Set norm bounds and preconditioner tolerance `η_A` around `A₀ = (Jy zStar)⁻¹`.
  let Jy : (ι₁ ⊕ ι₂ → ℝ) → Matrix ι₂ ι₂ ℝ :=
    fun z ↦ Matrix.of fun i j ↦ mvPolyJacobian F z i (Sum.inr j)
  let JyBox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → Matrix ι₂ ι₂ (NonemptyInterval ℝ) :=
    fun B ↦ Matrix.of fun i j ↦ (mvPolyJacobianIntervalEval F B) i (Sum.inr j)
  let A₀ : Matrix ι₂ ι₂ ℝ := (Jy zStar)⁻¹
  let n₂ : ℕ := Fintype.card ι₂
  have hn₂ : (0 : ℝ) < n₂ := Nat.cast_pos.mpr Fintype.card_pos
  let rowA₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : ι₂ ↦ ∑ k : ι₂, |A₀ i k|
  let M_A : ℝ := rowA₀ + 1
  have hrowA₀ : ∀ i : ι₂, ∑ k : ι₂, |A₀ i k| ≤ rowA₀ := fun i ↦
    Finset.le_sup' (fun i' : ι₂ ↦ ∑ k : ι₂, |A₀ i' k|) (Finset.mem_univ i)
  have hrowA₀_nn : 0 ≤ rowA₀ :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hrowA₀ (Classical.arbitrary ι₂))
  have hMA_pos : 0 < M_A := by linarith
  let rowJ0 : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun k : ι₂ ↦ ∑ j : ι₂, |Jy zStar k j|
  have hrowJ0 : ∀ k : ι₂, ∑ j : ι₂, |Jy zStar k j| ≤ rowJ0 := fun k ↦
    Finset.le_sup' (fun k' : ι₂ ↦ ∑ j : ι₂, |Jy zStar k' j|) (Finset.mem_univ k)
  have hrowJ0_nn : 0 ≤ rowJ0 :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hrowJ0 (Classical.arbitrary ι₂))
  let η_A : ℝ := min (1 / n₂) (ρ / (4 * n₂ * (rowJ0 + 1)))
  have hηA_pos : 0 < η_A := by positivity
  have hηA_le1 : (n₂ : ℝ) * η_A ≤ 1 := by
    calc (n₂ : ℝ) * η_A ≤ n₂ * (1 / n₂) := mul_le_mul_of_nonneg_left (min_le_left _ _) hn₂.le
      _ = 1 := mul_div_cancel₀ 1 hn₂.ne'
  have hηA_le2 : (n₂ : ℝ) * η_A * (rowJ0 + 1) ≤ ρ / 4 := by
    have hmul : η_A ≤ ρ / (4 * n₂ * (rowJ0 + 1)) := min_le_right _ _
    calc (n₂ : ℝ) * η_A * (rowJ0 + 1)
        ≤ n₂ * (ρ / (4 * n₂ * (rowJ0 + 1))) * (rowJ0 + 1) := by gcongr
      _ = ρ / 4 := by field_simp [hn₂.ne', ne_of_gt (by linarith : 0 < rowJ0 + 1)]
  -- Step 2: Choose radius `δ > 0` for Jacobian width decay and Lipschitz residual bound `C_F`.
  have hJ_conv := isConvergentMatrixIntervalExt_mvPolyJacobianIntervalEval F
  have hδ_J : ∀ k j : ι₂, ∃ δ > 0, ∀ B : ι₁ ⊕ ι₂ → NonemptyInterval ℝ,
      boxMem zStar B → boxMaxRadius B ≤ δ →
      (mvPolyJacobianIntervalEval F B k (Sum.inr j)).length ≤ ρ / (8 * M_A * n₂) := fun k j ↦
    (hJ_conv.2 k (Sum.inr j)).2 zStar (by positivity)
  choose δkj hδkj_pos hδkj_spec using hδ_J
  let δJ_mat : Matrix ι₂ ι₂ ℝ := Matrix.of fun k j ↦ δkj k j
  let δ_J : ℝ :=
    (Finset.univ : Finset (ι₂ × ι₂)).inf' Finset.univ_nonempty fun p ↦ δJ_mat p.1 p.2
  have hδJ_pos : 0 < δ_J := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hδkj_pos p.1 p.2
  let δ : ℝ := min 1 δ_J
  have hδ_pos : 0 < δ := lt_min zero_lt_one hδJ_pos
  have hδ_le : ∀ k j : ι₂, δ ≤ δkj k j := fun k j ↦
    le_trans (min_le_right _ _)
      (Finset.inf'_le (fun p : ι₂ × ι₂ ↦ δJ_mat p.1 p.2) (Finset.mem_univ (k, j)))
  choose Cvec hCvec_nn hCvec_spec using fun k ↦
    mvPolyVecIntervalEval_pureY_length_le F zStar hδ_pos k
  let C_F : ℝ := Finset.univ.sup' Finset.univ_nonempty Cvec
  have hC_F_ge : ∀ k : ι₂, Cvec k ≤ C_F := fun k ↦ Finset.le_sup' Cvec (Finset.mem_univ k)
  have hCF_nn : 0 ≤ C_F :=
    le_trans (hCvec_nn (Classical.arbitrary ι₂)) (hC_F_ge (Classical.arbitrary ι₂))
  let η_r : ℝ := min 1 (ρ / (4 * M_A * (C_F + 1)))
  let η_F : ℝ := ρ / (4 * M_A)
  have hηr_pos : 0 < η_r := by positivity
  have hηF_pos : 0 < η_F := by positivity
  refine ⟨δ, η_r, η_F, η_A, hδ_pos, hηr_pos, hηF_pos, hηA_pos, ?_⟩
  -- Step 3: Verify matrix, residual, and Jacobian bounds for `krawczykOp_boxMaxNorm_le_of_bounds`.
  intro x_hat y_hat r₁ r₂ hr₁ hr₂ A hx_mem hy_mem hr₂δ hr₁_le hF_le hA_close
  have hr₁_le_r₂ : r₁ ≤ r₂ :=
    le_trans hr₁_le (mul_le_of_le_one_left hr₂.le (min_le_left _ _))
  have hr₁δ : r₁ ≤ δ := le_trans hr₁_le_r₂ hr₂δ
  have hA_row : ∀ i : ι₂, ∑ k : ι₂, |A i k| ≤ M_A :=
    matrix_rowAbsSum_le_of_entry_close A A₀ hrowA₀ hηA_le1 hA_close
  have hA₀_mul : A₀ * Jy zStar = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hinv_err : ∀ i : ι₂, ∑ j : ι₂, |(1 - A * Jy zStar) i j| ≤ ρ / 4 :=
    one_sub_mul_rowAbsSum_le_of_entry_close A A₀ (Jy zStar) hA₀_mul hrowJ0 hηA_pos.le
      hηA_le2 hA_close
  have hzStar : boxMem zStar
      (Sum.elim (centeredBox x_hat r₁ hr₁) (centeredBox y_hat r₂ hr₂.le)) := by
    have hsumz : Sum.elim (zStar ∘ Sum.inl) (zStar ∘ Sum.inr) = zStar := by
      ext (a | b) <;> rfl
    exact hsumz ▸ boxMem_sumElim_iff.mpr ⟨hx_mem, hy_mem⟩
  have hrad_IJ : boxMaxRadius
      (Sum.elim (centeredBox x_hat r₁ hr₁) (centeredBox y_hat r₂ hr₂.le)) ≤ δ := by
    rw [boxMaxRadius_le_iff]
    rintro (i | j)
    · simpa only [Sum.elim_inl, centeredBox_apply, radius_centeredInterval] using hr₁δ
    · simpa only [Sum.elim_inr, centeredBox_apply, radius_centeredInterval] using hr₂δ
  have hwJ : ∀ k j : ι₂,
      (JyBox (Sum.elim (centeredBox x_hat r₁ hr₁) (centeredBox y_hat r₂ hr₂.le)) k j).length ≤
        ρ / (8 * M_A * n₂) := fun k j ↦
    hδkj_spec k j _ hzStar (le_trans hrad_IJ (hδ_le k j))
  have hwF : ∀ k : ι₂,
      (mvPolyVecIntervalEval F (Sum.elim (centeredBox x_hat r₁ hr₁) (pureBox y_hat)) k).length ≤
        C_F * r₁ := fun k ↦
    le_trans (hCvec_spec k x_hat y_hat r₁ r₂ hr₁ hr₂.le hx_mem hy_mem hr₁δ hr₂δ)
      (mul_le_mul_of_nonneg_right (hC_F_ge k) hr₁)
  have hFbox : IsVectorIntervalExt (mvPolyVecEval F) (mvPolyVecIntervalEval F) := fun k _ _ hx ↦
    mvPoly_eval_mem_mvPolyIntervalEval (F k) hx
  have hJbox : IsMatrixIntervalExt Jy JyBox := fun B z hz i j ↦
    mvPolyJacobian_mem_intervalEval F hz i (Sum.inr j)
  have hbd := krawczykOp_boxMaxNorm_le_of_bounds (F := mvPolyVecEval F)
    (Fbox := mvPolyVecIntervalEval F) (Jy := Jy) (JyBox := JyBox)
    hr₁ hr₂.le A hFbox hJbox hzStar hA_row hF_le hwF hinv_err hwJ
  -- Step 4: Combine residual and Jacobian bounds to obtain strict contraction `< r₂ * ρ`.
  have h_res_part : M_A * (η_F * r₂ + C_F * r₁) ≤ (ρ / 2) * r₂ := by
    have h1 : M_A * (η_F * r₂) = (ρ / 4) * r₂ := by
      simp only [η_F]
      field_simp [hMA_pos.ne']
    have h2 : M_A * (C_F * r₁) ≤ (ρ / 4) * r₂ := by
      calc M_A * (C_F * r₁)
          ≤ M_A * ((C_F + 1) * (η_r * r₂)) := by
            gcongr
            linarith
        _ ≤ M_A * ((C_F + 1) * ((ρ / (4 * M_A * (C_F + 1))) * r₂)) := by
            gcongr
            exact min_le_right _ _
        _ = (ρ / 4) * r₂ := by
            have hCF1 : 0 < C_F + 1 := by linarith
            field_simp [hMA_pos.ne', hCF1.ne']
    linarith
  have h_jac_part : (ρ / 4 + M_A * n₂ * (ρ / (8 * M_A * n₂))) * r₂ = (3 / 8 * ρ) * r₂ := by
    have hMAn : M_A * n₂ * (ρ / (8 * M_A * n₂)) = ρ / 8 := by
      field_simp [hMA_pos.ne', hn₂.ne']
    rw [hMAn]
    ring
  have hfin : M_A * (η_F * r₂ + C_F * r₁) +
      (ρ / 4 + M_A * (Fintype.card ι₂ : ℝ) * (ρ / (8 * M_A * n₂))) * r₂ < r₂ * ρ := by
    have hn2_eq : (Fintype.card ι₂ : ℝ) = n₂ := rfl
    rw [hn2_eq, h_jac_part]
    nlinarith
  exact lt_of_le_of_lt hbd hfin

end Convergence

/-! ### 2. Rational Krawczyk Test and Soundness Bridge -/

section RationalBridge

variable {ι ι₁ ι₂ : Type*}

/-- Rational Krawczyk box in `NonemptyInterval ℚ`. -/
@[expose]
noncomputable def ratKrawczykBox [Fintype ι₂] [DecidableEq ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℚ)
    (z_hat : ι₁ ⊕ ι₂ → ℚ) (r₁ r₂ : ℚ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (A : Matrix ι₂ ι₂ ℚ) : ι₂ → NonemptyInterval ℚ :=
  let I : ι₁ → NonemptyInterval ℚ := centeredBox (z_hat ∘ Sum.inl) r₁ hr₁
  let J : ι₂ → NonemptyInterval ℚ := centeredBox (z_hat ∘ Sum.inr) r₂ hr₂
  let gyBox : ι₂ → NonemptyInterval ℚ :=
    mvPolyVecIntervalEval F (Sum.elim I (pureBox (z_hat ∘ Sum.inr)))
  let Jbox : Matrix ι₂ ι₂ (NonemptyInterval ℚ) :=
    Matrix.of fun i j ↦ (mvPolyJacobianIntervalEval F (Sum.elim I J)) i (Sum.inr j)
  let Mbox : Matrix ι₂ ι₂ (NonemptyInterval ℚ) :=
    pureMat (1 : Matrix ι₂ ι₂ ℚ) - matMulIntervalMat A Jbox
  matMulIntervalVec (-A) gyBox + intervalMatMulVec Mbox (J - pureBox (z_hat ∘ Sum.inr))

lemma ratKrawczykBox_def [Fintype ι₂] [DecidableEq ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℚ)
    (z_hat : ι₁ ⊕ ι₂ → ℚ) (r₁ r₂ : ℚ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (A : Matrix ι₂ ι₂ ℚ) :
    ratKrawczykBox F z_hat r₁ r₂ hr₁ hr₂ A =
      matMulIntervalVec (-A)
        (mvPolyVecIntervalEval F
          (Sum.elim (centeredBox (z_hat ∘ Sum.inl) r₁ hr₁) (pureBox (z_hat ∘ Sum.inr)))) +
      intervalMatMulVec
        (pureMat (1 : Matrix ι₂ ι₂ ℚ) - matMulIntervalMat A
          (Matrix.of fun i j ↦
            (mvPolyJacobianIntervalEval F
              (Sum.elim (centeredBox (z_hat ∘ Sum.inl) r₁ hr₁)
                (centeredBox (z_hat ∘ Sum.inr) r₂ hr₂))) i (Sum.inr j)))
        (centeredBox (z_hat ∘ Sum.inr) r₂ hr₂ - pureBox (z_hat ∘ Sum.inr)) := rfl

/-- Rational interval Krawczyk contraction predicate `boxMaxNorm K < r₂ * ρ`. -/
@[expose]
noncomputable def ratKrawczykTest [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℚ)
    (z_hat : ι₁ ⊕ ι₂ → ℚ) (r₁ r₂ ρ : ℚ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (A : Matrix ι₂ ι₂ ℚ) : Prop :=
  boxMaxNorm (ratKrawczykBox F z_hat r₁ r₂ hr₁ hr₂ A) < r₂ * ρ

lemma ratKrawczykTest_iff [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℚ)
    (z_hat : ι₁ ⊕ ι₂ → ℚ) (r₁ r₂ ρ : ℚ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (A : Matrix ι₂ ι₂ ℚ) :
    ratKrawczykTest F z_hat r₁ r₂ ρ hr₁ hr₂ A ↔
      boxMaxNorm (ratKrawczykBox F z_hat r₁ r₂ hr₁ hr₂ A) < r₂ * ρ := Iff.rfl

private lemma castReal_sum {κ₀ : Type*} (s : Finset κ₀) (g : κ₀ → NonemptyInterval ℚ) :
    castReal (∑ k ∈ s, g k) = ∑ k ∈ s, castReal (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, castReal_add, ih]

private lemma castReal_finProd {κ₀ : Type*}
    (t : Finset κ₀) (F : κ₀ → NonemptyInterval ℚ) :
    castReal (finProd t F) = finProd t fun i ↦ castReal (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [finProd_empty, finProd_empty, castReal_one]
  | insert a t ha iht => rw [finProd_insert ha, finProd_insert ha, castReal_mul, iht]

lemma castReal_centeredInterval (c r : ℚ) (hr : 0 ≤ r) :
    castReal (centeredInterval c r hr) =
      centeredInterval (c : ℝ) (r : ℝ) (Rat.cast_nonneg.mpr hr) := by
  ext <;> simp [Rat.cast_sub, Rat.cast_add]

lemma castReal_mvPolyIntervalEval (p : MvPolynomial ι ℚ) (B : ι → NonemptyInterval ℚ) :
    castReal (mvPolyIntervalEval p B) =
      mvPolyIntervalEval (MvPolynomial.map (Rat.castHom ℝ) p) (fun i ↦ castReal (B i)) := by
  classical
  have hsup : (MvPolynomial.map (Rat.castHom ℝ) p).support = p.support :=
    MvPolynomial.support_map_of_injective p Rat.cast_injective
  rw [mvPolyIntervalEval_def, mvPolyIntervalEval_def, hsup, castReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [castReal_smul, MvPolynomial.coeff_map, castReal_finProd, castReal_pow]

private lemma rat_cast_boxMaxNorm [Fintype ι₂] [Nonempty ι₂] (B : ι₂ → NonemptyInterval ℚ) :
    ((boxMaxNorm B : ℚ) : ℝ) = boxMaxNorm (fun j ↦ castReal (B j)) := by
  rw [boxMaxNorm_def, boxMaxNorm_def]
  have hsup : ∀ (s : Finset ι₂) (hs : s.Nonempty),
      ((s.sup' hs (fun j ↦ intervalNorm (B j)) : ℚ) : ℝ) =
      s.sup' hs fun j ↦ intervalNorm (castReal (B j)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simp [intervalNorm_def, Rat.cast_max, Rat.cast_abs]
    | cons a s ha hsn ih =>
      rw [Finset.sup'_cons (H := hsn), Finset.sup'_cons (H := hsn), Rat.cast_max, ih]
      simp [intervalNorm_def, Rat.cast_max, Rat.cast_abs]
  exact hsup Finset.univ Finset.univ_nonempty

private lemma castReal_ratKrawczykBox [Fintype ι₂] [DecidableEq ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℚ)
    (z_hat : ι₁ ⊕ ι₂ → ℚ) (r₁ r₂ : ℚ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (A : Matrix ι₂ ι₂ ℚ) (i : ι₂) :
    castReal (ratKrawczykBox F z_hat r₁ r₂ hr₁ hr₂ A i) =
      krawczykOp (mvPolyVecIntervalEval (fun i ↦ MvPolynomial.map (Rat.castHom ℝ) (F i)))
        (fun B ↦ Matrix.of fun i j ↦
          (mvPolyJacobianIntervalEval (fun i ↦ MvPolynomial.map (Rat.castHom ℝ) (F i)) B) i
            (Sum.inr j))
        (fun i ↦ (z_hat (Sum.inl i) : ℝ)) (fun j ↦ (z_hat (Sum.inr j) : ℝ))
        (r₁ : ℝ) (r₂ : ℝ) (Rat.cast_nonneg.mpr hr₁) (Rat.cast_nonneg.mpr hr₂)
        (A.map Rat.cast) i := by
  have hI : (fun k ↦ castReal (centeredBox (z_hat ∘ Sum.inl) r₁ hr₁ k)) =
      centeredBox (fun i ↦ (z_hat (Sum.inl i) : ℝ)) r₁ (Rat.cast_nonneg.mpr hr₁) := by
    ext k <;> simp [castReal_centeredInterval]
  have hJ : (fun k ↦ castReal (centeredBox (z_hat ∘ Sum.inr) r₂ hr₂ k)) =
      centeredBox (fun j ↦ (z_hat (Sum.inr j) : ℝ)) r₂ (Rat.cast_nonneg.mpr hr₂) := by
    ext k <;> simp [castReal_centeredInterval]
  have hpure : (fun k ↦ castReal (pureBox (z_hat ∘ Sum.inr) k)) =
      pureBox (fun j ↦ (z_hat (Sum.inr j) : ℝ)) := by
    ext k <;> simp
  have hsumElim : ∀ (a : ι₁ → NonemptyInterval ℚ) (b : ι₂ → NonemptyInterval ℚ),
      (fun k ↦ castReal (Sum.elim a b k)) =
        Sum.elim (fun i ↦ castReal (a i)) (fun j ↦ castReal (b j)) := fun a b ↦ by
    ext (x | y) <;> rfl
  have hgyBox_eq : ∀ j : ι₂,
      castReal (mvPolyVecIntervalEval F (Sum.elim (centeredBox (z_hat ∘ Sum.inl) r₁ hr₁)
          (pureBox (z_hat ∘ Sum.inr))) j) =
        mvPolyVecIntervalEval (fun i ↦ MvPolynomial.map (Rat.castHom ℝ) (F i))
          (Sum.elim (centeredBox (fun i ↦ (z_hat (Sum.inl i) : ℝ)) r₁ (Rat.cast_nonneg.mpr hr₁))
            (pureBox (fun j ↦ (z_hat (Sum.inr j) : ℝ)))) j := fun j ↦ by
    rw [mvPolyVecIntervalEval_apply, mvPolyVecIntervalEval_apply, castReal_mvPolyIntervalEval,
      hsumElim, hI, hpure]
  have hJbox_eq : ∀ k j : ι₂,
      castReal (mvPolyJacobianIntervalEval F (Sum.elim (centeredBox (z_hat ∘ Sum.inl) r₁ hr₁)
          (centeredBox (z_hat ∘ Sum.inr) r₂ hr₂)) k (Sum.inr j)) =
        mvPolyJacobianIntervalEval (fun i ↦ MvPolynomial.map (Rat.castHom ℝ) (F i))
          (Sum.elim (centeredBox (fun i ↦ (z_hat (Sum.inl i) : ℝ)) r₁ (Rat.cast_nonneg.mpr hr₁))
            (centeredBox (fun j ↦ (z_hat (Sum.inr j) : ℝ)) r₂ (Rat.cast_nonneg.mpr hr₂)))
          k (Sum.inr j) := fun k j ↦ by
    rw [mvPolyJacobianIntervalEval_apply, mvPolyJacobianIntervalEval_apply,
      castReal_mvPolyIntervalEval, MvPolynomial.pderiv_map, hsumElim, hI, hJ]
  have hone_eq : ∀ a b : ι₂,
      castReal (pureMat (1 : Matrix ι₂ ι₂ ℚ) a b) = pureMat (1 : Matrix ι₂ ι₂ ℝ) a b := by
    intro a b
    simp only [pureMat_apply, castReal_pure, Matrix.one_apply]
    split_ifs <;> simp
  rw [ratKrawczykBox_def, krawczykOp_def, krawczykBox_def, Pi.add_apply, Pi.add_apply,
    castReal_add, matMulIntervalVec_def, matMulIntervalVec_def, intervalMatMulVec_def,
    intervalMatMulVec_def, castReal_sum, castReal_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [castReal_smul, Matrix.neg_apply, Rat.cast_neg, hgyBox_eq j]
    rfl
  · rw [castReal_mul, Pi.sub_apply, castReal_sub, Matrix.sub_apply, matMulIntervalMat_def,
      Matrix.of_apply, castReal_sub, castReal_sum, hone_eq i j, Pi.sub_apply, pureBox_apply,
      castReal_pure, centeredBox_apply, castReal_centeredInterval]
    refine congrArg₂ mul (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)) rfl
    dsimp only [Matrix.of_apply, Matrix.map_apply]
    rw [castReal_smul, hJbox_eq k j]

/-- Soundness bridge: `ratKrawczykTest` implies the real `boxMaxNorm` bound on `krawczykOp` for
the lifted real polynomial system. -/
theorem ratKrawczykTest_sound [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℚ)
    (z_hat : ι₁ ⊕ ι₂ → ℚ) (r₁ r₂ ρ : ℚ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (A : Matrix ι₂ ι₂ ℚ) (htest : ratKrawczykTest F z_hat r₁ r₂ ρ hr₁ hr₂ A) :
    boxMaxNorm (krawczykOp
      (mvPolyVecIntervalEval (fun i ↦ MvPolynomial.map (Rat.castHom ℝ) (F i)))
      (fun B ↦ Matrix.of fun i j ↦
        (mvPolyJacobianIntervalEval (fun i ↦ MvPolynomial.map (Rat.castHom ℝ) (F i)) B) i
          (Sum.inr j))
      (fun i ↦ (z_hat (Sum.inl i) : ℝ)) (fun j ↦ (z_hat (Sum.inr j) : ℝ))
      (r₁ : ℝ) (r₂ : ℝ) (Rat.cast_nonneg.mpr hr₁) (Rat.cast_nonneg.mpr hr₂)
      (A.map Rat.cast)) < (r₂ : ℝ) * (ρ : ℝ) := by
  have hnorm_lt : ((boxMaxNorm (ratKrawczykBox F z_hat r₁ r₂ hr₁ hr₂ A) : ℚ) : ℝ) <
      ((r₂ * ρ : ℚ) : ℝ) := Rat.cast_lt.mpr htest
  rw [Rat.cast_mul, rat_cast_boxMaxNorm] at hnorm_lt
  simpa only [castReal_ratKrawczykBox] using hnorm_lt

end RationalBridge

/-! ### 3. Centered-Form Multivariate Polynomial Interval Evaluation -/

section CenteredForm

variable {ι : Type*}

/-- Mean-value centered interval evaluation of a multivariate polynomial `p` around `c` over box
`B`: `p(c) + ∑ j, □(∂p/∂z_j)(B) * (B_j - [c_j, c_j])`. -/
@[expose]
noncomputable def centeredPolyIntervalEval {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Fintype ι]
    (p : MvPolynomial ι α) (c : ι → α) (B : ι → NonemptyInterval α) : NonemptyInterval α :=
  NonemptyInterval.pure (MvPolynomial.eval c p) +
    ∑ j : ι, mul (mvPolyIntervalEval (MvPolynomial.pderiv j p) B)
      (B j - NonemptyInterval.pure (c j))

lemma centeredPolyIntervalEval_def {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Fintype ι]
    (p : MvPolynomial ι α) (c : ι → α) (B : ι → NonemptyInterval α) :
    centeredPolyIntervalEval p c B =
      NonemptyInterval.pure (MvPolynomial.eval c p) +
        ∑ j : ι, mul (mvPolyIntervalEval (MvPolynomial.pderiv j p) B)
          (B j - NonemptyInterval.pure (c j)) := rfl

@[simp, grind =]
lemma centeredPolyIntervalEval_C {α : Type*}
    [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] [Fintype ι]
    (a : α) (c : ι → α) (B : ι → NonemptyInterval α) :
    centeredPolyIntervalEval (MvPolynomial.C a) c B = NonemptyInterval.pure a := by
  have hzero : mvPolyIntervalEval (0 : MvPolynomial ι α) B = 0 := by
    rw [mvPolyIntervalEval_def, MvPolynomial.support_zero, Finset.sum_empty]
  simp [centeredPolyIntervalEval_def, hzero]

lemma castReal_centeredPolyIntervalEval [Fintype ι]
    (p : MvPolynomial ι ℚ) (c : ι → ℚ) (B : ι → NonemptyInterval ℚ) :
    castReal (centeredPolyIntervalEval p c B) =
      centeredPolyIntervalEval (MvPolynomial.map (Rat.castHom ℝ) p)
        (fun i ↦ (c i : ℝ)) (fun i ↦ castReal (B i)) := by
  rw [centeredPolyIntervalEval_def, centeredPolyIntervalEval_def, castReal_add, castReal_pure,
    castReal_sum]
  congr 1
  · congr 1
    rw [← Rat.coe_castHom, MvPolynomial.eval₂_comp (Rat.castHom ℝ) c p,
      ← MvPolynomial.eval_map]
    rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [castReal_mul, castReal_mvPolyIntervalEval, MvPolynomial.pderiv_map, castReal_sub,
      castReal_pure]

/-- Soundness of centered polynomial interval evaluation whenever the expansion point `c` lies
in `B`. -/
theorem mvPoly_eval_mem_centeredPolyIntervalEval [Fintype ι]
    (p : MvPolynomial ι ℝ) {c x : ι → ℝ} {B : ι → NonemptyInterval ℝ}
    (hc : boxMem c B) (hx : boxMem x B) :
    MvPolynomial.eval x p ∈ centeredPolyIntervalEval p c B := by
  -- Step 1: Apply the Mean Value Theorem along the segment `φ t = c + t • (x - c)` in `B`.
  let L : ℝ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (x - c)
  let φ : ℝ → (ι → ℝ) := fun t ↦ c + L t
  have hφ0 : φ 0 = c := by simp [φ]
  have hφ1 : φ 1 = x := by simp [φ, L]
  have hφ_fderiv : ∀ t : ℝ, HasFDerivAt φ L t := fun t ↦ by
    simpa [φ] using (hasFDerivAt_const c t).add L.hasFDerivAt
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ MvPolynomial.eval (φ s) p)
        (∑ j : ι, MvPolynomial.eval (φ t) (MvPolynomial.pderiv j p) * (x j - c j)) t :=
    fun t ↦ by
      have hcomp := ((hasFDerivAt_mvPolyEval p (φ t)).comp t (hφ_fderiv t)).hasDerivAt
      simpa [Function.comp_def, L, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.sub_apply] using hcomp
  have hg_cont : ContinuousOn (fun s ↦ MvPolynomial.eval (φ s) p) (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ MvPolynomial.eval (φ s) p)
    (fun t ↦ ∑ j : ι, MvPolynomial.eval (φ t) (MvPolynomial.pderiv j p) * (x j - c j))
    zero_lt_one hg_cont fun t _ ↦ hg_deriv t
  rw [hφ1, hφ0, sub_zero, div_one] at hslope
  have hx_eq : MvPolynomial.eval x p = MvPolynomial.eval c p +
      ∑ j : ι, MvPolynomial.eval (φ τ) (MvPolynomial.pderiv j p) * (x j - c j) := by
    linarith [hslope]
  -- Step 2: Enclose `φ τ ∈ B` by convexity and evaluate the centered sum termwise.
  have hφτ : boxMem (φ τ) B := fun i ↦ by
    have hci := hc i
    have hxi := hx i
    rw [NonemptyInterval.mem_def] at hci hxi ⊢
    have hτ0 : 0 ≤ τ := hτ.1.le
    have hτ1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2.le
    have hcoord : φ τ i = (1 - τ) * c i + τ * x i := by
      simp only [φ, L, Pi.add_apply, ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]
      ring
    rw [hcoord]
    exact ⟨by nlinarith, by nlinarith⟩
  rw [hx_eq, centeredPolyIntervalEval_def]
  have h1 : MvPolynomial.eval c p ∈ NonemptyInterval.pure (MvPolynomial.eval c p) :=
    NonemptyInterval.mem_pure_self _
  have h2 : ∑ j : ι, MvPolynomial.eval (φ τ) (MvPolynomial.pderiv j p) * (x j - c j) ∈
      ∑ j : ι, mul (mvPolyIntervalEval (MvPolynomial.pderiv j p) B)
        (B j - NonemptyInterval.pure (c j)) :=
    sum_mem_sum Finset.univ fun j _ ↦
      mul_mem_mul (mvPoly_eval_mem_mvPolyIntervalEval _ hφτ)
        (NonemptyInterval.sub_mem_sub _ _ (hx j) (NonemptyInterval.mem_pure_self _))
  exact ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

/-- Norm bound for centered polynomial interval evaluation around `c`. -/
theorem intervalNorm_centeredPolyIntervalEval_le [Fintype ι]
    (p : MvPolynomial ι ℝ) (c : ι → ℝ) (B : ι → NonemptyInterval ℝ) :
    intervalNorm (centeredPolyIntervalEval p c B) ≤ |MvPolynomial.eval c p| +
      ∑ j : ι, intervalNorm (mvPolyIntervalEval (MvPolynomial.pderiv j p) B) *
        intervalNorm (B j - NonemptyInterval.pure (c j)) := by
  rw [centeredPolyIntervalEval_def]
  refine le_trans (intervalNorm_add_le _ _) (add_le_add ?_ ?_)
  · simp [intervalNorm_pure]
  · refine le_trans (intervalNorm_sum_le Finset.univ _) ?_
    exact Finset.sum_le_sum fun j _ ↦ intervalNorm_mul_le _ _

end CenteredForm

end IntervalArithmetic
