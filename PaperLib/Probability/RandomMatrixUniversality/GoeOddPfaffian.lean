/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GOEFredholm
public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.HermiteVolterra
public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.OrderedDensity
public import PaperLib.Probability.RandomMatrixUniversality.HermiteKernelBulk

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-! # Odd-`N` GOE Bordered Pfaffian

This module extends the even-`N` Hermite--GOE Pfaffian theory of `GoeEigenvaluePfaffian` to odd
matrix sizes `N = 2 * m + 1` via the bordered skew-Gram matrix `borderedSkewGram` and its exact
two-sided tridiagonal inverse `hermiteBorderedInv`.

## Main declarations

* `ProbabilityTheory.borderedSkewGram`: `(2m + 2) × (2m + 2)` bordered skew-Gram matrix.
* `ProbabilityTheory.debruijn_odd_sq_integral_eq_bordered_det`: odd-`N` squared de Bruijn identity.
* `ProbabilityTheory.hermiteBorderedInv`: explicit two-sided tridiagonal inverse of
  `borderedSkewGram Set.univ ψ`.
* `ProbabilityTheory.integral_goe_rescaled_prod_odd_sq_eq_det`: squared odd-`N` GOE product
  expectation identity. -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### Bordered skew-Gram matrix and odd-`N` de Bruijn identity -/

/-- Bordered `(2m + 2) × (2m + 2)` skew-symmetric Gram matrix associated with a family
`f : Fin (2 * m + 1) → ℝ → ℝ` on a measurable set `s ⊆ ℝ`, bordering `skewGram s f`
with the total integrals `∫ x in s, f i x`. -/
def borderedSkewGram {m : ℕ} (s : Set ℝ) (f : Fin (2 * m + 1) → ℝ → ℝ) :
    Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 * m + 1 then
      if hj : j.val < 2 * m + 1 then
        skewGram s f ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else ∫ x in s, f ⟨i.val, hi⟩ x ∂volume
    else
      if hj : j.val < 2 * m + 1 then -(∫ x in s, f ⟨j.val, hj⟩ x ∂volume)
      else 0

/-- Definitional expansion of `ProbabilityTheory.borderedSkewGram`. -/
theorem borderedSkewGram_def {m : ℕ} (s : Set ℝ) (f : Fin (2 * m + 1) → ℝ → ℝ)
    (i j : Fin (2 * m + 2)) :
    borderedSkewGram s f i j =
      if hi : i.val < 2 * m + 1 then
        if hj : j.val < 2 * m + 1 then
          skewGram s f ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else ∫ x in s, f ⟨i.val, hi⟩ x ∂volume
      else
        if hj : j.val < 2 * m + 1 then -(∫ x in s, f ⟨j.val, hj⟩ x ∂volume)
        else 0 := rfl

private lemma borderedSkewGram_scale_border_det {m : ℕ} (s : Set ℝ)
    (f : Fin (2 * m + 1) → ℝ → ℝ) :
    (Matrix.of fun i j : Fin (2 * m + 2) ↦
      if hi : i.val < 2 * m + 1 then
        if hj : j.val < 2 * m + 1 then
          skewGram s f ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else (1 / 2 : ℝ) * ∫ x in s, f ⟨i.val, hi⟩ x ∂volume
      else
        if hj : j.val < 2 * m + 1 then -((1 / 2 : ℝ) * ∫ x in s, f ⟨j.val, hj⟩ x ∂volume)
        else 0).det =
      (1 / 4 : ℝ) * (borderedSkewGram s f).det := by
  let last : Fin (2 * m + 2) := ⟨2 * m + 1, by omega⟩
  let d : Fin (2 * m + 2) → ℝ := fun i ↦ if i = last then (1 / 2 : ℝ) else 1
  have hmat : (Matrix.of fun i j : Fin (2 * m + 2) ↦
      if hi : i.val < 2 * m + 1 then
        if hj : j.val < 2 * m + 1 then
          skewGram s f ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else (1 / 2 : ℝ) * ∫ x in s, f ⟨i.val, hi⟩ x ∂volume
      else
        if hj : j.val < 2 * m + 1 then -((1 / 2 : ℝ) * ∫ x in s, f ⟨j.val, hj⟩ x ∂volume)
        else 0) =
      Matrix.diagonal d * borderedSkewGram s f * Matrix.diagonal d := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, borderedSkewGram_def]
    by_cases hi : i.val < 2 * m + 1 <;> by_cases hj : j.val < 2 * m + 1
    · have hil : i ≠ last := fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega
      have hjl : j ≠ last := fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega
      rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi, dite_eq_left hj]
      simp [d, hil, hjl]
    · have hil : i ≠ last := fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega
      have hjl : j = last := Fin.ext (by dsimp [last]; omega)
      rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi, dite_eq_right hj]
      simp [d, hil, hjl]; ring
    · have hil : i = last := Fin.ext (by dsimp [last]; omega)
      have hjl : j ≠ last := fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega
      rw [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi, dite_eq_left hj]
      simp [d, hil, hjl]
    · have hil : i = last := Fin.ext (by dsimp [last]; omega)
      have hjl : j = last := Fin.ext (by dsimp [last]; omega)
      rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi, dite_eq_right hj]
      simp [hil, hjl]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : ∏ i : Fin (2 * m + 2), d i = (1 / 2 : ℝ) := by
    rw [Finset.prod_eq_single last (fun i _ hi ↦ by simp [d, hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [d]
  rw [hprod]
  ring

private lemma abs_prod_realSign_le_one {n : ℕ} (x : Fin n → ℝ) :
    |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)| ≤ 1 := by
  have hprod : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ),
      (∀ i ∈ s, |g i| ≤ 1) → |∏ i ∈ s, g i| ≤ 1 := by
    intro s g hg
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, abs_mul]
      exact (mul_le_mul (hg a (Finset.mem_cons_self _ _))
        (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)) (abs_nonneg _) zero_le_one).trans_eq
        (mul_one 1)
  refine hprod _ _ fun i _ ↦ hprod _ _ fun j _ ↦ abs_realSign_le_one _

private lemma prod_realSign_comp_perm {N : ℕ} (x : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x (τ j) - x (τ i))) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i) := by
  by_cases hinj : Function.Injective x
  · have hratio (y : Fin N → ℝ) :
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (y j - y i)) *
            (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i|) =
          (Matrix.vandermonde y).det := by
      rw [Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ realSign_mul_abs (y j - y i)
    have habs_pos (y : Fin N → ℝ) (hy : Function.Injective y) :
        0 < ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i| :=
      Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
        abs_pos.mpr (sub_ne_zero.mpr (hy.ne (ne_of_gt (Finset.mem_Ioi.mp hj))))
    have habs_sq (y : Fin N → ℝ) :
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i|) ^ 2 =
          ∏ p ∈ Finset.univ.offDiag, |y p.2 - y p.1| := by
      have hdisj : Disjoint (Finset.univ.offDiag.filter fun p : Fin N × Fin N ↦ p.1 < p.2)
          (Finset.univ.offDiag.filter fun p : Fin N × Fin N ↦ p.2 < p.1) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
      have hunion : Finset.univ.offDiag =
          (Finset.univ.offDiag.filter fun p : Fin N × Fin N ↦ p.1 < p.2) ∪
          (Finset.univ.offDiag.filter fun p : Fin N × Fin N ↦ p.2 < p.1) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun h ↦
            (lt_or_gt_of_ne h).imp (fun hlt ↦ ⟨h, hlt⟩) (fun hgt ↦ ⟨h, hgt⟩),
          fun h ↦ h.elim And.left And.left⟩
      have h1 : ∏ p ∈ Finset.univ.offDiag.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            |y p.2 - y p.1| = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i| := by
        rw [← Finset.prod_sigma (s := Finset.univ) (t := fun i : Fin N ↦ Finset.Ioi i)
          (f := fun p : Σ _ : Fin N, Fin N ↦ |y p.2 - y p.1|)]
        refine Finset.prod_nbij (fun p ↦ (⟨p.1, p.2⟩ : Σ _ : Fin N, Fin N))
          (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
            true_and] at hp; simp [hp.2])
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2)
          (fun ⟨i, j⟩ hij ↦ ⟨(i, j), by
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
              at hij
            simp [ne_of_lt hij, hij], rfl⟩)
          (fun _ _ ↦ rfl)
      have h2 : ∏ p ∈ Finset.univ.offDiag.filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
            |y p.2 - y p.1| = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |y j - y i| := by
        rw [← h1]
        refine Finset.prod_nbij Prod.swap
          (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
            true_and] at hp ⊢; exact ⟨hp.1.symm, hp.2⟩)
          (fun _ _ _ _ h ↦ Prod.swap_injective h)
          (fun q hq ↦ ⟨q.swap, by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
              true_and] at hq ⊢; exact ⟨hq.1.symm, hq.2⟩, Prod.swap_swap q⟩)
          (fun p _ ↦ abs_sub_comm (y p.2) (y p.1))
      rw [hunion, Finset.prod_union hdisj, h1, h2, sq]
    have habs_eq : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x (τ j) - x (τ i)|) =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| := by
      have hsq : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x (τ j) - x (τ i)|) ^ 2 =
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i|) ^ 2 := by
        have hL := habs_sq (x ∘ τ); dsimp only [Function.comp_apply] at hL
        rw [hL, habs_sq x]
        refine Finset.prod_nbij (fun p : Fin N × Fin N ↦ (τ p.1, τ p.2))
          (fun p hp ↦ by
            simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
            exact τ.injective.ne hp)
          (fun _ _ _ _ h ↦ Prod.ext (τ.injective (Prod.mk.inj h).1)
            (τ.injective (Prod.mk.inj h).2))
          (fun q hq ↦ ⟨(τ.symm q.1, τ.symm q.2), by
            simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_univ, true_and] at hq ⊢
            exact τ.symm.injective.ne hq, by simp⟩)
          (fun _ _ ↦ rfl)
      exact (sq_eq_sq₀
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq
    have hvand : (Matrix.vandermonde (x ∘ τ)).det =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * (Matrix.vandermonde x).det := by
      rw [show Matrix.vandermonde (x ∘ τ) = (Matrix.vandermonde x).submatrix τ id from by
        ext i j; simp [Matrix.vandermonde], Matrix.det_permute]
    have h1 := hratio (x ∘ τ); have h2 := hratio x
    dsimp only [Function.comp_apply] at h1; rw [habs_eq, hvand, ← h2] at h1
    exact mul_right_cancel₀ (habs_pos x hinj).ne' (by linarith)
  · rw [Function.Injective] at hinj; push Not at hinj; obtain ⟨a, b, hab, hne⟩ := hinj
    have hz (y : Fin N → ℝ) (c d : Fin N) (hcd : c ≠ d) (hy : y c = y d) :
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (y j - y i) = 0 := by
      rcases lt_or_gt_of_ne hcd with hlt | hgt
      · exact Finset.prod_eq_zero (Finset.mem_univ c) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
          (by rw [hy, sub_self, realSign_zero]))
      · exact Finset.prod_eq_zero (Finset.mem_univ d) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt)
          (by rw [hy, sub_self, realSign_zero]))
    have hL := hz (fun i ↦ x (τ i)) (τ.symm a) (τ.symm b)
      (τ.symm.injective.ne hne) (by simp [hab])
    rw [hL, hz x a b hne hab, mul_zero]

private lemma prod_realSign_swap_last {n : ℕ} (j₀ : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    (∏ a : Fin (n + 1), ∏ b ∈ Finset.Ioi a,
        realSign (x (Equiv.swap j₀ (Fin.last n) b) - x (Equiv.swap j₀ (Fin.last n) a))) =
      ((Equiv.Perm.sign (Equiv.swap j₀ (Fin.last n)) : ℤ) : ℝ) *
        ∏ a : Fin (n + 1), ∏ b ∈ Finset.Ioi a, realSign (x b - x a) :=
  prod_realSign_comp_perm x (Equiv.swap j₀ (Fin.last n))

private lemma integral_det_append_indicator {m : ℕ} {f : Fin (2 * m + 1) → ℝ → ℝ}
    (hf : ∀ i, Integrable (f i) volume) (M : ℕ) :
    let g : Fin (2 * m + 2) → ℝ → ℝ := fun i x ↦
      if hi : i.val < 2 * m + 1 then f ⟨i.val, hi⟩ x
      else (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x
    ∫ x : Fin (2 * m + 2) → ℝ,
        (Matrix.of fun i j ↦ g i (x j)).det *
          (∏ i : Fin (2 * m + 2), ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) ∂volume =
      (2 * m + 2 : ℝ) *
        ∫ y : Fin (2 * m + 1) → ℝ,
          ((Matrix.of fun i j : Fin (2 * m + 1) ↦ f i (y j)).det *
            (∏ i : Fin (2 * m + 1), ∏ j ∈ Finset.Ioi i, realSign (y j - y i))) *
            (∫ z in Set.Icc (M : ℝ) ((M : ℝ) + 1),
              ∏ i : Fin (2 * m + 1), realSign (z - y i) ∂volume) ∂volume := by
  intro g
  let n : ℕ := 2 * m + 1
  have hg_int (i : Fin (n + 1)) : Integrable (g i) volume := by
    by_cases hi : i.val < n
    · have heq : g i = f ⟨i.val, hi⟩ := funext fun x ↦ dite_eq_left hi
      rw [heq]; exact hf ⟨i.val, hi⟩
    · have heq : g i = (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) :=
        funext fun x ↦ dite_eq_right hi
      rw [heq]; exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  let last : Fin (n + 1) := Fin.last n
  have hlast_val : last.val = 2 * m + 1 := rfl
  let A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ g i (x j)
  have hdet_laplace (x : Fin (n + 1) → ℝ) :
      (A x).det = ∑ j₀ : Fin (n + 1),
        (-1 : ℝ) ^ (last.val + j₀.val) * g last (x j₀) *
          ((A x).submatrix last.succAbove j₀.succAbove).det := by
    rw [Matrix.det_succ_row (A x) last]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    simp only [A, Matrix.of_apply]
  let sgnProd : (Fin (n + 1) → ℝ) → ℝ :=
    fun x ↦ ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, realSign (x j - x i)
  have hterm_int (j₀ : Fin (n + 1)) :
      Integrable (fun x : Fin (n + 1) → ℝ ↦
        ((-1 : ℝ) ^ (last.val + j₀.val) * g last (x j₀) *
          ((A x).submatrix last.succAbove j₀.succAbove).det) * sgnProd x) volume := by
    have hsub_int : Integrable (fun x : Fin (n + 1) → ℝ ↦
        g last (x j₀) * ((A x).submatrix last.succAbove j₀.succAbove).det) volume := by
      have hexp : ∀ x : Fin (n + 1) → ℝ,
          g last (x j₀) * ((A x).submatrix last.succAbove j₀.succAbove).det =
            ∑ σ : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                (g last (x j₀) * ∏ r : Fin n,
                  g (last.succAbove (σ r)) (x (j₀.succAbove r))) := fun x ↦ by
        rw [Matrix.det_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [Units.smul_def, zsmul_eq_mul, A, Matrix.submatrix_apply, Matrix.of_apply]
        ring
      simp_rw [hexp]
      refine integrable_finsetSum Finset.univ fun σ _ ↦ Integrable.const_mul ?_ _
      let e0 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j₀).symm
      have hmp : MeasurePreserving e0 (volume.prod volume) volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j₀).symm
      rw [← hmp.integrable_comp_emb e0.measurableEmbedding]
      have hcomp : (fun p : ℝ × (Fin n → ℝ) ↦
          g last (e0 p j₀) * ∏ r : Fin n,
            g (last.succAbove (σ r)) (e0 p (j₀.succAbove r))) =
          fun p : ℝ × (Fin n → ℝ) ↦
            g last p.1 * ∏ r : Fin n, g (last.succAbove (σ r)) (p.2 r) := by
        ext p
        simp [e0]
      change Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          g last (e0 p j₀) * ∏ r : Fin n, g (last.succAbove (σ r)) (e0 p (j₀.succAbove r)))
          (volume.prod volume)
      rw [hcomp]
      exact (hg_int last).mul_prod
        (Integrable.fintype_prod fun r ↦ hg_int (last.succAbove (σ r)))
    have hs_meas : AEStronglyMeasurable sgnProd volume :=
      (Finset.measurable_prod Finset.univ fun i _ ↦
        Finset.measurable_prod (Finset.Ioi i) fun j _ ↦
          measurable_realSign.comp ((measurable_pi_apply j).sub (measurable_pi_apply i)))
        |>.aestronglyMeasurable
    have hmul_eq : (fun x : Fin (n + 1) → ℝ ↦
        (-1 : ℝ) ^ (last.val + j₀.val) * g last (x j₀) *
          ((A x).submatrix last.succAbove j₀.succAbove).det * sgnProd x) =
        fun x ↦ ((-1 : ℝ) ^ (last.val + j₀.val) * (g last (x j₀) *
          ((A x).submatrix last.succAbove j₀.succAbove).det)) * sgnProd x := by
      ext x; ring
    rw [hmul_eq]
    refine (hsub_int.const_mul ((-1 : ℝ) ^ (last.val + j₀.val))).mono
      ((hsub_int.const_mul _).aestronglyMeasurable.mul hs_meas) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_prod_realSign_le_one x)
  have hexpand :
      (fun x : Fin (n + 1) → ℝ ↦ (A x).det * sgnProd x) =
        fun x ↦ ∑ j₀ : Fin (n + 1),
          ((-1 : ℝ) ^ (last.val + j₀.val) * g last (x j₀) *
            ((A x).submatrix last.succAbove j₀.succAbove).det) * sgnProd x := by
    ext x; rw [hdet_laplace, Finset.sum_mul]
  change ∫ x : Fin (n + 1) → ℝ, (A x).det * sgnProd x ∂volume = _
  rw [hexpand, integral_finsetSum Finset.univ fun j₀ _ ↦ hterm_int j₀]
  let B : Fin (n + 1) → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun j₀ x ↦ (A x).updateRow last (Pi.single j₀ (g last (x j₀)))
  have hB_det (j₀ : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
      (B j₀ x).det = (-1 : ℝ) ^ (last.val + j₀.val) * g last (x j₀) *
        ((A x).submatrix last.succAbove j₀.succAbove).det := by
    rw [Matrix.det_succ_row (B j₀ x) last, Finset.sum_eq_single j₀]
    · have hrow : (B j₀ x) last j₀ = g last (x j₀) := by simp [B]
      have hsub : (B j₀ x).submatrix last.succAbove j₀.succAbove =
          (A x).submatrix last.succAbove j₀.succAbove := by ext r s; simp [B]
      rw [hrow, hsub]
    · intro j _ hj; simp [B, hj]
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  have heach (j₀ : Fin (n + 1)) :
      ∫ x : Fin (n + 1) → ℝ,
          ((-1 : ℝ) ^ (last.val + j₀.val) * g last (x j₀) *
            ((A x).submatrix last.succAbove j₀.succAbove).det) * sgnProd x ∂volume =
        ∫ x : Fin (n + 1) → ℝ,
          (g last (x last) * ((A x).submatrix last.succAbove last.succAbove).det) *
            sgnProd x ∂volume := by
    have h1 : (fun x : Fin (n + 1) → ℝ ↦
        ((-1 : ℝ) ^ (last.val + j₀.val) * g last (x j₀) *
          ((A x).submatrix last.succAbove j₀.succAbove).det) * sgnProd x) =
        fun x ↦ (B j₀ x).det * sgnProd x := funext fun x ↦ by rw [hB_det]
    have h2 : (fun x : Fin (n + 1) → ℝ ↦
        (g last (x last) * ((A x).submatrix last.succAbove last.succAbove).det) *
          sgnProd x) =
        fun x ↦ (B last x).det * sgnProd x := funext fun x ↦ by
      rw [hB_det last x, show last.val + last.val = 2 * last.val by omega,
        pow_mul, neg_one_sq, one_pow, one_mul]
    rw [h1, h2]
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j₀ last
    let eτ : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ
    have hmp : MeasurePreserving eτ volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) τ
    have heτ_apply (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : eτ x k = x (τ k) := by
      simp [eτ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, τ]
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsign_prod : sgnProd (eτ x) = ((Equiv.Perm.sign τ : ℤ) : ℝ) * sgnProd x := by
      have hcongr : sgnProd (eτ x) = sgnProd (fun k ↦ x (τ k)) := by
        dsimp only [sgnProd]; simp_rw [heτ_apply]
      rw [hcongr]; exact prod_realSign_swap_last j₀ x
    have hB_sub : B j₀ (eτ x) = (B last x).submatrix id τ := by
      ext i j
      by_cases hi : i = last
      · subst hi
        simp only [B, Matrix.updateRow_self, Matrix.submatrix_apply, id_eq, heτ_apply]
        by_cases hj : j = j₀
        · subst hj; simp [τ]
        · have hτj : τ j ≠ last := fun h ↦ hj (τ.injective (by simpa [τ] using h))
          simp [hj, hτj]
      · simp [B, Matrix.updateRow_ne hi, Matrix.submatrix_apply, A, heτ_apply]
    have hB_det_perm :
        (B j₀ (eτ x)).det = ((Equiv.Perm.sign τ : ℤ) : ℝ) * (B last x).det := by
      rw [hB_sub, ← Matrix.det_transpose ((B last x).submatrix id τ)]
      have hT : ((B last x).submatrix id τ)ᵀ = ((B last x)ᵀ).submatrix τ id := by ext i j; rfl
      rw [hT, Matrix.det_permute, Matrix.det_transpose]
    rw [hB_det_perm, hsign_prod]
    have hsq : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; norm_num
    linear_combination (B last x).det * sgnProd x * hsq
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast [n]
  rw [show (2 * (m : ℝ) + 1) + 1 = (2 * (m : ℝ) + 2) by ring]
  congr 1
  let e0 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) last).symm
  have hmp0 : MeasurePreserving e0 (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) last).symm
  rw [← hmp0.integral_comp']
  have hprod_split (z : ℝ) (y : Fin n → ℝ) :
      (g last (e0 (z, y) last) *
          ((A (e0 (z, y))).submatrix last.succAbove last.succAbove).det) *
        sgnProd (e0 (z, y)) =
      (((Matrix.of fun i j : Fin n ↦ f i (y j)).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, realSign (y j - y i))) *
        (g last z * ∏ i : Fin n, realSign (z - y i))) := by
    have hgl : g last (e0 (z, y) last) = g last z := by simp [e0]
    have hsub_mat : (A (e0 (z, y))).submatrix last.succAbove last.succAbove =
        Matrix.of fun i j : Fin n ↦ f i (y j) := by
      ext i j; simp only [A, Matrix.submatrix_apply, Matrix.of_apply]
      have hi : (last.succAbove i).val < n := by rw [Fin.succAbove_last]; exact i.isLt
      have heq : g (last.succAbove i) = f i := funext fun t ↦ by
        dsimp only [g]; rw [dite_eq_left hi]; congr 1; ext
        change (last.succAbove i).val = i.val; rw [Fin.succAbove_last]; rfl
      rw [heq]; simp [e0]
    have he0_cast (k : Fin n) : e0 (z, y) k.castSucc = y k := by
      rw [show k.castSucc = last.succAbove k from (congrFun Fin.succAbove_last k).symm]; simp [e0]
    have he0_last : e0 (z, y) last = z := by simp [e0]
    have hsgn : sgnProd (e0 (z, y)) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, realSign (y j - y i)) *
          ∏ i : Fin n, realSign (z - y i) := by
      dsimp only [sgnProd]; rw [Fin.prod_univ_castSucc]
      have hlast_empty : ∏ j ∈ Finset.Ioi (Fin.last n),
          realSign (e0 (z, y) j - e0 (z, y) (Fin.last n)) = 1 := by
        rw [show Finset.Ioi (Fin.last n) = ∅ from by ext j; simp [Fin.le_last],
          Finset.prod_empty]
      rw [hlast_empty, mul_one]
      have hsplit (i : Fin n) :
          (∏ j ∈ Finset.Ioi i.castSucc,
            realSign (e0 (z, y) j - e0 (z, y) i.castSucc)) =
          (∏ j ∈ Finset.Ioi i, realSign (y j - y i)) * realSign (z - y i) := by
        have hIoi : Finset.Ioi i.castSucc =
            insert last ((Finset.Ioi i).image Fin.castSucc) := by
          ext j; induction j using Fin.lastCases with
          | last => simp [last, Fin.castSucc_lt_last]
          | cast j' => simp [last, Fin.le_last]
        rw [hIoi, Finset.prod_insert (by simp [last]),
          Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_inj.mp h), mul_comm]
        congr 1
        · exact Finset.prod_congr rfl fun j' _ ↦ by rw [he0_cast j', he0_cast i]
        · rw [he0_last, he0_cast i]
      simp_rw [hsplit, Finset.prod_mul_distrib]
    rw [hgl, hsub_mat, hsgn]; ring
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      (g last (e0 p last) * ((A (e0 p)).submatrix last.succAbove last.succAbove).det) *
        sgnProd (e0 p)) (volume.prod volume) := by
    have h2 : Integrable (fun x : Fin (n + 1) → ℝ ↦
        (g last (x last) * ((A x).submatrix last.succAbove last.succAbove).det) *
          sgnProd x) volume := by
      have h3 : (fun x : Fin (n + 1) → ℝ ↦
          (g last (x last) * ((A x).submatrix last.succAbove last.succAbove).det) *
            sgnProd x) =
          (fun x : Fin (n + 1) → ℝ ↦
            ((-1 : ℝ) ^ (last.val + last.val) * g last (x last) *
              ((A x).submatrix last.succAbove last.succAbove).det) * sgnProd x) := by
        ext x
        rw [show last.val + last.val = 2 * last.val by omega, pow_mul, neg_one_sq, one_pow,
          one_mul]
      rw [h3]; exact hterm_int last
    exact (hmp0.integrable_comp_emb e0.measurableEmbedding).mpr h2
  have heq_fn : (fun p : ℝ × (Fin n → ℝ) ↦
      (g last (e0 p last) * ((A (e0 p)).submatrix last.succAbove last.succAbove).det) *
        sgnProd (e0 p)) =
      fun p : ℝ × (Fin n → ℝ) ↦
        ((Matrix.of fun i j : Fin n ↦ f i (p.2 j)).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, realSign (p.2 j - p.2 i))) *
        (g last p.1 * ∏ i : Fin n, realSign (p.1 - p.2 i)) := by
    ext ⟨z, y⟩; exact hprod_split z y
  rw [heq_fn] at hint_prod ⊢
  rw [integral_prod_symm _ hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [integral_const_mul]; congr 1
  have hg_ind : (fun z : ℝ ↦ g last z * ∏ i : Fin n, realSign (z - y i)) =
      (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator
        (fun z ↦ ∏ i : Fin n, realSign (z - y i)) := by
    ext z
    have hgl_def : g last z =
        (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) z := by
      dsimp only [g]; rw [dite_eq_right (by simp [last, n])]
    rw [hgl_def, Set.indicator_apply]; split_ifs <;> simp [*]
  rw [hg_ind, integral_indicator measurableSet_Icc]

/-- **Odd-`N` squared de Bruijn identity**: for `f : Fin (2 * m + 1) → ℝ → ℝ` integrable,
the squared signed Vandermonde determinant integral equals the determinant of the `(2m + 2)`-square
bordered skew-Gram matrix `borderedSkewGram Set.univ f`, proved by sending `M → ∞` in the
`(2m + 2)`-dimensional de Bruijn identity with appended `1_{[M, M + 1]}`. -/
theorem debruijn_odd_sq_integral_eq_bordered_det {m : ℕ} {f : Fin (2 * m + 1) → ℝ → ℝ}
    (hf : ∀ i, Integrable (f i) volume) :
    (((2 : ℝ) ^ m * ((2 * m + 1).factorial : ℝ))⁻¹ *
        ∫ y : Fin (2 * m + 1) → ℝ,
          (Matrix.of fun i j : Fin (2 * m + 1) ↦ f i (y j)).det *
            (∏ i : Fin (2 * m + 1), ∏ j ∈ Finset.Ioi i, realSign (y j - y i)) ∂volume) ^ 2 =
      (borderedSkewGram Set.univ f).det := by
  let n : ℕ := 2 * m + 1
  let g : ℕ → Fin (2 * m + 2) → ℝ → ℝ := fun M i x ↦
    if hi : i.val < 2 * m + 1 then f ⟨i.val, hi⟩ x
    else (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x
  have hg_int (M : ℕ) (i : Fin (2 * m + 2)) : Integrable (g M i) volume := by
    by_cases hi : i.val < 2 * m + 1
    · have heq : g M i = f ⟨i.val, hi⟩ := funext fun x ↦ dite_eq_left hi
      rw [heq]; exact hf ⟨i.val, hi⟩
    · have heq : g M i = (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) :=
        funext fun x ↦ dite_eq_right hi
      rw [heq]; exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  let F : (Fin n → ℝ) → ℝ := fun y ↦
    (Matrix.of fun i j : Fin n ↦ f i (y j)).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, realSign (y j - y i))
  let h : ℕ → (Fin n → ℝ) → ℝ := fun M y ↦
    ∫ z in Set.Icc (M : ℝ) ((M : ℝ) + 1), ∏ i : Fin n, realSign (z - y i) ∂volume
  have hF_det_int : Integrable (fun y : Fin n → ℝ ↦
      |(Matrix.of fun i j : Fin n ↦ f i (y j)).det|) volume := by
    have hdet_int : Integrable (fun y : Fin n → ℝ ↦
        (Matrix.of fun i j : Fin n ↦ f i (y j)).det) volume := by
      have hexp : (fun y : Fin n → ℝ ↦ (Matrix.of fun i j : Fin n ↦ f i (y j)).det) =
          fun y ↦ ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin n, f (σ j) (y j) := by
        ext y; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp [Units.smul_def, zsmul_eq_mul]
      rw [hexp]
      refine integrable_finsetSum Finset.univ fun σ _ ↦ Integrable.const_mul ?_ _
      exact Integrable.fintype_prod fun j ↦ hf (σ j)
    exact hdet_int.abs
  have hF_meas : AEStronglyMeasurable F volume := by
    have h1 : AEStronglyMeasurable
        (fun y : Fin n → ℝ ↦ (Matrix.of fun i j : Fin n ↦ f i (y j)).det) volume := by
      have hexp : (fun y : Fin n → ℝ ↦ (Matrix.of fun i j : Fin n ↦ f i (y j)).det) =
          fun y ↦ ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin n, f (σ j) (y j) := by
        ext y; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp [Units.smul_def, zsmul_eq_mul]
      rw [hexp]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ _ ↦ ?_
      refine (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦ ?_).const_mul _
      exact (hf (σ j)).aestronglyMeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.Measure.quasiMeasurePreserving_fst.comp
          (MeasureTheory.volume_preserving_piFinSuccAbove
            (fun _ : Fin (2 * m + 1) ↦ ℝ) j).quasiMeasurePreserving)
    have h2 : Measurable (fun y : Fin n → ℝ ↦
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, realSign (y j - y i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        Finset.measurable_prod (Finset.Ioi i) fun j _ ↦
          measurable_realSign.comp ((measurable_pi_apply j).sub (measurable_pi_apply i))
    exact h1.mul h2.aestronglyMeasurable
  have hh_meas (M : ℕ) : AEStronglyMeasurable (h M) volume := by
    let ψM : ℝ × (Fin n → ℝ) → ℝ := fun p ↦
      (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) p.1 *
        ∏ i : Fin n, realSign (p.1 - p.2 i)
    have hψ_meas : Measurable ψM :=
      ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_realSign.comp
            (measurable_fst.sub ((measurable_pi_apply i).comp measurable_snd)))
    have h_eq : h M = fun y : Fin n → ℝ ↦ ∫ z : ℝ, ψM (z, y) ∂volume := by
      ext y; dsimp only [h, ψM]
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext z; simp [Set.indicator_apply]
    rw [h_eq]
    exact (hψ_meas.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
  have hh_bd (M : ℕ) (y : Fin n → ℝ) : |h M y| ≤ 1 := by
    dsimp only [h]
    have hprod_bd (z : ℝ) : |∏ i : Fin n, realSign (z - y i)| ≤ 1 := by
      rw [Finset.abs_prod]
      refine (Finset.prod_induction (fun a ↦ |realSign (z - y a)|) (fun v ↦ 0 ≤ v ∧ v ≤ 1)
        (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
          (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)⟩)
        ⟨zero_le_one, le_rfl⟩ fun i _ ↦ ⟨abs_nonneg _, abs_realSign_le_one _⟩).2
    have hint_on : IntegrableOn (fun z : ℝ ↦ ∏ i : Fin n, realSign (z - y i))
        (Set.Icc (M : ℝ) ((M : ℝ) + 1)) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono' ?_ ?_
      · exact (Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_realSign.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      · filter_upwards with z
        rw [Real.norm_eq_abs]
        exact hprod_bd z
    calc |∫ z in Set.Icc (M : ℝ) ((M : ℝ) + 1), ∏ i : Fin n, realSign (z - y i) ∂volume|
        ≤ ∫ z in Set.Icc (M : ℝ) ((M : ℝ) + 1),
            |∏ i : Fin n, realSign (z - y i)| ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Set.Icc (M : ℝ) ((M : ℝ) + 1), (1 : ℝ) ∂volume := by
          refine setIntegral_mono_on hint_on.abs (integrableOn_const (by simp))
            measurableSet_Icc fun z _ ↦ hprod_bd z
      _ = 1 := by simp
  have hh_lim (y : Fin n → ℝ) : Tendsto (fun M : ℕ ↦ h M y) atTop (𝓝 1) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (∑ i : Fin n, |y i|)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
    dsimp only [h]
    have hcongr : Set.EqOn (fun z : ℝ ↦ ∏ i : Fin n, realSign (z - y i)) (fun _ ↦ (1 : ℝ))
        (Set.Icc (M : ℝ) ((M : ℝ) + 1)) := fun z hz ↦ by
      refine Finset.prod_eq_one fun i _ ↦ realSign_of_pos ?_
      have hy_le : y i ≤ ∑ j : Fin n, |y j| :=
        (le_abs_self (y i)).trans
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) (Finset.mem_univ i))
      have hMM : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith [hz.1]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]
    simp
  have hLHS_lim :
      Tendsto (fun M : ℕ ↦ (1 / 4 : ℝ) * (((2 : ℝ) ^ m * (n.factorial : ℝ))⁻¹ *
          ∫ y : Fin n → ℝ, F y * h M y ∂volume) ^ 2) atTop
        (𝓝 ((1 / 4 : ℝ) * (((2 : ℝ) ^ m * (n.factorial : ℝ))⁻¹ *
          ∫ y : Fin n → ℝ, F y ∂volume) ^ 2)) := by
    have hint_lim : Tendsto (fun M : ℕ ↦ ∫ y : Fin n → ℝ, F y * h M y ∂volume) atTop
        (𝓝 (∫ y : Fin n → ℝ, F y ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun y : Fin n → ℝ ↦ |(Matrix.of fun i j : Fin n ↦ f i (y j)).det|)
        (fun M ↦ hF_meas.mul (hh_meas M)) hF_det_int
        (fun M ↦ Eventually.of_forall fun y ↦ ?_)
        (Eventually.of_forall fun y ↦ by simpa using tendsto_const_nhds.mul (hh_lim y))
      rw [Real.norm_eq_abs, abs_mul]
      have hF_bd : |F y| ≤ |(Matrix.of fun i j : Fin n ↦ f i (y j)).det| := by
        dsimp only [F]; rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_prod_realSign_le_one y)
      exact (mul_le_mul hF_bd (hh_bd M y) (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul hint_lim).pow 2)
  let B : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
    Matrix.of fun i j : Fin (2 * m + 2) ↦
      if hi : i.val < 2 * m + 1 then
        if hj : j.val < 2 * m + 1 then
          skewGram Set.univ f ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else (1 / 2 : ℝ) * ∫ x : ℝ, f ⟨i.val, hi⟩ x ∂volume
      else
        if hj : j.val < 2 * m + 1 then -((1 / 2 : ℝ) * ∫ x : ℝ, f ⟨j.val, hj⟩ x ∂volume)
        else 0
  have hcol_lim (i : Fin (2 * m + 1)) :
      Tendsto (fun M : ℕ ↦
          skewGram Set.univ (g M) ⟨i.val, by omega⟩ ⟨2 * m + 1, by omega⟩) atTop
        (𝓝 ((1 / 2 : ℝ) * ∫ x : ℝ, f i x ∂volume)) := by
    have hskew_eq (M : ℕ) :
        skewGram Set.univ (g M) ⟨i.val, by omega⟩ ⟨2 * m + 1, by omega⟩ =
          (1 / 2 : ℝ) * ∫ x : ℝ, f i x *
            (∫ y in Set.Icc (M : ℝ) ((M : ℝ) + 1), realSign (y - x) ∂volume) ∂volume := by
      rw [skewGram_def]
      simp_rw [MeasureTheory.setIntegral_univ]
      congr 1
      have hgi : g M ⟨i.val, by omega⟩ = f i := by
        funext x; dsimp only [g]; rw [dite_eq_left (show i.val < 2 * m + 1 from i.isLt)]
      have hgl : g M ⟨2 * m + 1, by omega⟩ =
          (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) := by
        funext y; dsimp only [g]; rw [dite_eq_right (by omega)]
      simp_rw [hgi, hgl]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hfun : (fun y : ℝ ↦ realSign (y - x) * f i x *
            (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) y) =
          (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator (fun y ↦ f i x * realSign (y - x)) := by
        ext y; simp only [Set.indicator_apply]; split_ifs <;> ring
      rw [hfun, integral_indicator measurableSet_Icc, integral_const_mul]
    simp_rw [hskew_eq]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |f i x|)
      (fun M ↦ ?_) (hf i).abs (fun M ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · let κ : ℝ × ℝ → ℝ := fun p ↦
        (Set.Icc (M : ℝ) ((M : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) p.1 *
          realSign (p.1 - p.2)
      have hκ : Measurable κ :=
        ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
          (measurable_realSign.comp (measurable_fst.sub measurable_snd))
      have heq : (fun x : ℝ ↦ f i x *
            ∫ y in Set.Icc (M : ℝ) ((M : ℝ) + 1), realSign (y - x) ∂volume) =
          fun x ↦ f i x * ∫ y : ℝ, κ (y, x) ∂volume := by
        ext x; congr 1; rw [← integral_indicator measurableSet_Icc]
        congr 1; ext y; simp [κ, Set.indicator_apply]
      rw [heq]
      exact (hf i).aestronglyMeasurable.mul
        (hκ.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have hI : |∫ y in Set.Icc (M : ℝ) ((M : ℝ) + 1), realSign (y - x) ∂volume| ≤ 1 := by
        calc |∫ y in Set.Icc (M : ℝ) ((M : ℝ) + 1), realSign (y - x) ∂volume|
            ≤ ∫ y in Set.Icc (M : ℝ) ((M : ℝ) + 1), |realSign (y - x)| ∂volume :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in Set.Icc (M : ℝ) ((M : ℝ) + 1), (1 : ℝ) ∂volume := by
              refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc
                fun y _ ↦ abs_realSign_le_one _
              refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
                ((continuous_abs.measurable.comp (measurable_realSign.comp
                  (measurable_id.sub measurable_const))).aestronglyMeasurable)
                (Eventually.of_forall fun y ↦ by
                  simpa [Real.norm_eq_abs] using abs_realSign_le_one (y - x))
          _ = 1 := by simp
      exact mul_le_of_le_one_right (abs_nonneg _) hI
    · obtain ⟨M₀, hM₀⟩ := exists_nat_gt |x|
      have hlim1 : Tendsto (fun M : ℕ ↦ ∫ y in Set.Icc (M : ℝ) ((M : ℝ) + 1),
            realSign (y - x) ∂volume) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
        dsimp only
        have hcongr : Set.EqOn (fun y : ℝ ↦ realSign (y - x)) (fun _ ↦ (1 : ℝ))
            (Set.Icc (M : ℝ) ((M : ℝ) + 1)) := fun y hy ↦ by
          refine realSign_of_pos ?_
          have hMM : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          linarith [hy.1, le_abs_self x]
        rw [setIntegral_congr_fun measurableSet_Icc hcongr]
        simp
      simpa using tendsto_const_nhds.mul hlim1
  have hRHS_lim :
      Tendsto (fun M : ℕ ↦ (skewGram Set.univ (g M)).det) atTop (𝓝 B.det) := by
    refine ((Continuous.matrix_det continuous_id).tendsto B).comp
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
    dsimp only [B, Matrix.of_apply]
    by_cases hi : i.val < 2 * m + 1 <;> by_cases hj : j.val < 2 * m + 1
    · rw [dite_eq_left hi, dite_eq_left hj]
      refine tendsto_const_nhds.congr fun M ↦ ?_
      rw [skewGram_def, skewGram_def]
      congr 1; refine setIntegral_congr_fun MeasurableSet.univ fun x _ ↦ ?_
      refine setIntegral_congr_fun MeasurableSet.univ fun y _ ↦ ?_
      have hgi : g M i x = f ⟨i.val, hi⟩ x := dite_eq_left hi
      have hgj : g M j y = f ⟨j.val, hj⟩ y := dite_eq_left hj
      rw [hgi, hgj]
    · rw [dite_eq_left hi, dite_eq_right hj]
      have hj_lt : j.val < 2 * m + 2 := j.isLt
      have hjval : j = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjval]
      convert hcol_lim ⟨i.val, hi⟩ using 2
    · rw [dite_eq_right hi, dite_eq_left hj]
      have hi_lt : i.val < 2 * m + 2 := i.isLt
      have hival : i = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hskew (M : ℕ) :
          skewGram Set.univ (g M) i j = -(skewGram Set.univ (g M) j i) := by
        have hT := skewGram_transpose (s := Set.univ) (fun r ↦ (hg_int M r).integrableOn)
        have h := congrFun (congrFun hT j) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        linarith
      simp_rw [hskew, hival]
      exact (hcol_lim ⟨j.val, hj⟩).neg
    · rw [dite_eq_right hi, dite_eq_right hj]
      have hi_lt : i.val < 2 * m + 2 := i.isLt
      have hj_lt : j.val < 2 * m + 2 := j.isLt
      have hij : i = j := Fin.ext (by omega)
      subst hij
      have hzero (M : ℕ) : skewGram Set.univ (g M) i i = 0 := by
        have hT := skewGram_transpose (s := Set.univ) (fun r ↦ (hg_int M r).integrableOn)
        have h := congrFun (congrFun hT i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        linarith
      simp_rw [hzero]; exact tendsto_const_nhds
  have heq_M (M : ℕ) :
      (1 / 4 : ℝ) * (((2 : ℝ) ^ m * (n.factorial : ℝ))⁻¹ *
          ∫ y : Fin n → ℝ, F y * h M y ∂volume) ^ 2 =
        (skewGram Set.univ (g M)).det := by
    let e : Fin (2 * (m + 1)) ≃ Fin (2 * m + 2) := finCongr (by ring)
    have hdb := debruijn_sq_integral_eq_det (m := m + 1) (s := Set.univ) MeasurableSet.univ
      (f := fun k ↦ g M (e k)) (fun i ↦ (hg_int M (e i)).integrableOn)
    rw [show Set.univ.pi (fun _ : Fin (2 * (m + 1)) ↦ (Set.univ : Set ℝ)) = Set.univ by
        ext x; simp,
      MeasureTheory.setIntegral_univ] at hdb
    have hskew_e : (skewGram Set.univ fun k ↦ g M (e k)).det = (skewGram Set.univ (g M)).det := by
      have hsub : skewGram Set.univ (fun k ↦ g M (e k)) =
          (skewGram Set.univ (g M)).submatrix e e := by
        ext a b; rfl
      rw [hsub, Matrix.det_submatrix_equiv_self]
    have hint_e :
        ∫ x : Fin (2 * (m + 1)) → ℝ, (Matrix.of fun i j ↦ g M (e i) (x j)).det *
            (∏ i : Fin (2 * (m + 1)), ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) ∂volume =
          ∫ y : Fin (2 * m + 2) → ℝ, (Matrix.of fun i j ↦ g M i (y j)).det *
            (∏ i : Fin (2 * m + 2), ∏ j ∈ Finset.Ioi i, realSign (y j - y i)) ∂volume := by
      let ev := MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * m + 2) ↦ ℝ) e
      have hmp : MeasurePreserving ev volume volume :=
        volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * m + 2) ↦ ℝ) e
      rw [← hmp.integral_comp']
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hmat : (Matrix.of fun i j : Fin (2 * (m + 1)) ↦ g M (e i) (x j)).det =
          (Matrix.of fun i j : Fin (2 * m + 2) ↦ g M i (ev x j)).det := by
        have hsub : (Matrix.of fun i j : Fin (2 * (m + 1)) ↦ g M (e i) (x j)) =
            (Matrix.of fun i j : Fin (2 * m + 2) ↦ g M i (ev x j)).submatrix e e := by
          ext a b; dsimp only [Matrix.submatrix_apply, Matrix.of_apply, ev]
          rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
        rw [hsub, Matrix.det_submatrix_equiv_self]
      have hprod : (∏ i : Fin (2 * (m + 1)), ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) =
          (∏ i : Fin (2 * m + 2), ∏ j ∈ Finset.Ioi i, realSign (ev x j - ev x i)) := by
        refine Fintype.prod_equiv e _ _ fun i ↦ ?_
        refine Finset.prod_bij (fun j _ ↦ e j)
          (fun j hj ↦ Finset.mem_Ioi.mpr (Fin.lt_def.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hj))))
          (fun _ _ _ _ h ↦ e.injective h)
          (fun j' hj' ↦ ⟨e.symm j', Finset.mem_Ioi.mpr
            (Fin.lt_def.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hj'))), by simp⟩)
          fun j _ ↦ ?_
        dsimp only [ev]
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
          Equiv.piCongrLeft_apply_apply]
      rw [hmat, hprod]
    rw [hskew_e, hint_e] at hdb
    have hsplit := integral_det_append_indicator hf M
    change ∫ x : Fin (2 * m + 2) → ℝ, (Matrix.of fun i j ↦ g M i (x j)).det *
        (∏ i : Fin (2 * m + 2), ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) ∂volume =
      (2 * m + 2 : ℝ) * ∫ y : Fin n → ℝ, F y * h M y ∂volume at hsplit
    rw [hsplit, show (2 * (m + 1)).factorial = (2 * m + 2).factorial by ring_nf] at hdb
    have hfac : ((2 : ℝ) ^ (m + 1) * ((2 * m + 2).factorial : ℝ))⁻¹ * (2 * m + 2 : ℝ) =
        (1 / 2 : ℝ) * ((2 : ℝ) ^ m * (n.factorial : ℝ))⁻¹ := by
      have hfact : ((2 * m + 2).factorial : ℝ) = (2 * m + 2 : ℝ) * (n.factorial : ℝ) := by
        rw [show 2 * m + 2 = n + 1 by omega, Nat.factorial_succ, Nat.cast_mul]; push_cast [n]; ring
      rw [hfact, pow_succ]
      have h2m2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [h2m2, hfac0]
    rw [← hdb, ← mul_assoc, hfac, mul_pow]
    ring
  have hlim_eq :=
    tendsto_nhds_unique (hRHS_lim.congr' (Eventually.of_forall fun M ↦ (heq_M M).symm)) hLHS_lim
  have hB_det : B.det = (1 / 4 : ℝ) * (borderedSkewGram Set.univ f).det := by
    simpa [B, MeasureTheory.setIntegral_univ] using borderedSkewGram_scale_border_det Set.univ f
  rw [hB_det] at hlim_eq
  have hres : (1 / 4 : ℝ) * (((2 : ℝ) ^ m * (n.factorial : ℝ))⁻¹ *
        ∫ y : Fin n → ℝ, F y ∂volume) ^ 2 =
      (1 / 4 : ℝ) * (borderedSkewGram Set.univ f).det := hlim_eq.symm
  exact mul_left_cancel₀ (by norm_num) hres

/-! ### Bordered Hermite skew-Gram inverse -/

private lemma hermitePsiVolterra_even_neg (r : ℕ) (x : ℝ) :
    hermitePsiVolterra (2 * r) (-x) = -hermitePsiVolterra (2 * r) x := by
  rw [hermitePsiVolterra_def, hermitePsiVolterra_def]
  have heq : ∫ y : ℝ, realSign (y - (-x)) * TauCeti.hermiteFunction (2 * r) y ∂volume =
      -(∫ y : ℝ, realSign (y - x) * TauCeti.hermiteFunction (2 * r) y ∂volume) := by
    rw [← MeasureTheory.integral_neg, ← MeasureTheory.integral_neg_eq_self]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [TauCeti.hermiteFunction_neg, show (-1 : ℝ) ^ (2 * r) = 1 by rw [pow_mul]; norm_num,
      one_mul, show -y - -x = -(y - x) by ring, realSign_neg]; ring
  rw [heq]; ring

private lemma skewGram_hermiteFunction_univ_even_even_zero (m i r : ℕ)
    (hi : i < 2 * m + 1) (hr : r < 2 * m + 1) (hi_even : i % 2 = 0) (hr_even : r % 2 = 0) :
    skewGram Set.univ (fun k : Fin (2 * m + 1) ↦ TauCeti.hermiteFunction k.val)
      ⟨i, hi⟩ ⟨r, hr⟩ = 0 := by
  rw [skewGram_hermiteFunction_univ_apply]
  obtain ⟨a, ha⟩ : ∃ a, i = 2 * a := ⟨i / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, r = 2 * b := ⟨r / 2, by omega⟩
  dsimp only; rw [ha, hb]
  have hneg : ∫ x : ℝ,
        TauCeti.hermiteFunction (2 * a) (-x) * hermitePsiVolterra (2 * b) (-x) ∂volume =
      ∫ x : ℝ, TauCeti.hermiteFunction (2 * a) x * hermitePsiVolterra (2 * b) x ∂volume :=
    MeasureTheory.integral_neg_eq_self
      (fun x ↦ TauCeti.hermiteFunction (2 * a) x * hermitePsiVolterra (2 * b) x) volume
  have hodd : ∫ x : ℝ,
        TauCeti.hermiteFunction (2 * a) (-x) * hermitePsiVolterra (2 * b) (-x) ∂volume =
      -(∫ x : ℝ,
        TauCeti.hermiteFunction (2 * a) x * hermitePsiVolterra (2 * b) x ∂volume) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [TauCeti.hermiteFunction_neg, show (-1 : ℝ) ^ (2 * a) = 1 by rw [pow_mul]; norm_num,
      one_mul, hermitePsiVolterra_even_neg]; ring
  linarith

private lemma skewGram_hermiteFunction_univ_last_row_zero (m : ℕ) (j : Fin (2 * m + 1)) :
    skewGram Set.univ (fun k : Fin (2 * m + 1) ↦ TauCeti.hermiteFunction k.val)
      ⟨2 * m, by omega⟩ j = 0 := by
  rcases Nat.even_or_odd' j.val with ⟨r, hr | hr⟩
  · have hj_even : j.val % 2 = 0 := by omega
    convert skewGram_hermiteFunction_univ_even_even_zero m (2 * m) j.val
      (by omega) j.isLt (by omega) hj_even using 2
  · have hspan : ∀ s : ℕ, ∃ c : Fin (s + 1) → ℝ, ∀ x : ℝ,
        hermitePsiVolterra (2 * s + 1) x =
          ∑ t : Fin (s + 1), c t * TauCeti.hermiteFunction (2 * t.val) x := by
      intro s
      induction s with
      | zero =>
          refine ⟨fun _ ↦ (Real.sqrt (1 / 2 : ℝ))⁻¹, fun x ↦ ?_⟩
          have hrec := sqrt_succ_mul_hermitePsiVolterra_sub 0 x
          simp only [Nat.cast_zero, zero_add, zero_div, Real.sqrt_zero, zero_mul, sub_zero] at hrec
          have hs : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          rw [Fin.sum_univ_one]; simp only [Fin.val_zero, mul_zero]
          exact (eq_inv_mul_iff_mul_eq₀ hs).mpr hrec
      | succ s ih =>
          obtain ⟨c, hc⟩ := ih
          have hs_ne : Real.sqrt (((2 * (s + 1) + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          let α : ℝ := (Real.sqrt (((2 * (s + 1) + 1 : ℕ) : ℝ) / 2))⁻¹
          let β : ℝ := α * Real.sqrt ((2 * (s + 1) : ℝ) / 2)
          refine ⟨fun t ↦
            if ht : t.val < s + 1 then β * c ⟨t.val, ht⟩ else α, fun x ↦ ?_⟩
          have hrec := sqrt_succ_mul_hermitePsiVolterra_sub (2 * s + 2) x
          rw [show 2 * s + 2 + 1 = 2 * (s + 1) + 1 by omega,
            show 2 * s + 2 - 1 = 2 * s + 1 by omega] at hrec
          have hval : hermitePsiVolterra (2 * (s + 1) + 1) x =
              α * (TauCeti.hermiteFunction (2 * s + 2) x +
                Real.sqrt ((2 * (s + 1) : ℝ) / 2) * hermitePsiVolterra (2 * s + 1) x) := by
            have hrec' := hrec
            rw [show ((2 * s + 2 : ℕ) : ℝ) = (2 * (s + 1) : ℝ) by push_cast; ring,
              show (2 * ((s : ℝ) + 1) + 1) = ((2 * (s + 1) + 1 : ℕ) : ℝ) by
                push_cast; ring] at hrec'
            exact (eq_inv_mul_iff_mul_eq₀ hs_ne).mpr (by linarith)
          rw [hval, hc x]
          conv_rhs => rw [Fin.sum_univ_castSucc]
          dsimp only
          have hpre : (∑ t : Fin (s + 1),
              (if ht : (t.castSucc : Fin (s + 2)).val < s + 1 then
                β * c ⟨(t.castSucc : Fin (s + 2)).val, ht⟩ else α) *
                TauCeti.hermiteFunction (2 * (t.castSucc : Fin (s + 2)).val) x) =
              ∑ t : Fin (s + 1), β * c t * TauCeti.hermiteFunction (2 * t.val) x :=
            Finset.sum_congr rfl fun t _ ↦ by
              rw [dite_eq_left (show (t.castSucc : Fin (s + 2)).val < s + 1 from t.isLt)]
              exact congrArg (fun u ↦ β * c u * TauCeti.hermiteFunction (2 * u.val) x)
                (Fin.ext rfl)
          have hlast :
              (if ht : (Fin.last (s + 1)).val < s + 1 then
                β * c ⟨(Fin.last (s + 1)).val, ht⟩ else α) *
                TauCeti.hermiteFunction (2 * (Fin.last (s + 1)).val) x =
              α * TauCeti.hermiteFunction (2 * s + 2) x := by
            rw [dite_eq_right (by simp), Fin.val_last, show 2 * (s + 1) = 2 * s + 2 by omega]
          have hsum_eq : ∑ t : Fin (s + 1), β * c t * TauCeti.hermiteFunction (2 * t.val) x =
              α * (Real.sqrt ((2 * (s + 1) : ℝ) / 2) *
                ∑ t : Fin (s + 1), c t * TauCeti.hermiteFunction (2 * t.val) x) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [β]; ring
          rw [hpre, hlast, hsum_eq, mul_add, add_comm]
    have hrm : r < m := by omega
    obtain ⟨c, hc⟩ := hspan r
    rw [skewGram_hermiteFunction_univ_apply]
    dsimp only; rw [show j.val = 2 * r + 1 from hr]
    have hfn : (fun x : ℝ ↦
          TauCeti.hermiteFunction (2 * m) x * hermitePsiVolterra (2 * r + 1) x) =
        fun x ↦ ∑ t ∈ Finset.univ,
          c t * (TauCeti.hermiteFunction (2 * m) x * TauCeti.hermiteFunction (2 * t.val) x) := by
      ext x; rw [hc x, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hfn, integral_finsetSum Finset.univ
      (f := fun t x ↦ c t * (TauCeti.hermiteFunction (2 * m) x *
        TauCeti.hermiteFunction (2 * t.val) x))
      fun t _ ↦ ((TauCeti.memLp_two_hermiteFunction (2 * m)).integrable_mul
        (TauCeti.memLp_two_hermiteFunction (2 * t.val))).const_mul (c t)]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [integral_const_mul, TauCeti.integral_hermiteFunction_mul_hermiteFunction]
    simp [show 2 * m ≠ 2 * t.val by omega]

/-- Explicit two-sided inverse `J_{2m + 2}^♭` of the bordered Hermite skew-Gram matrix
`borderedSkewGram Set.univ (fun k : Fin (2 * m + 1) ↦ ψ_k)`. -/
def hermiteBorderedInv (m : ℕ) : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 * m + 1 then
      if hj : j.val < 2 * m + 1 then
        hermiteTridiagInv (2 * m + 1) ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else if i.val = 2 * m then -(hermitePsiTotal (2 * m))⁻¹ else 0
    else if j.val = 2 * m then (hermitePsiTotal (2 * m))⁻¹ else 0

/-- Definitional expansion of `ProbabilityTheory.hermiteBorderedInv`. -/
theorem hermiteBorderedInv_def (m : ℕ) :
    hermiteBorderedInv m = Matrix.of fun i j : Fin (2 * m + 2) ↦
      if hi : i.val < 2 * m + 1 then
        if hj : j.val < 2 * m + 1 then
          hermiteTridiagInv (2 * m + 1) ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else if i.val = 2 * m then -(hermitePsiTotal (2 * m))⁻¹ else 0
      else if j.val = 2 * m then (hermitePsiTotal (2 * m))⁻¹ else 0 := rfl

/-- `hermiteBorderedInv m` is skew-symmetric: `Jᵀ = -J`. -/
theorem hermiteBorderedInv_transpose (m : ℕ) :
    (hermiteBorderedInv m)ᵀ = -hermiteBorderedInv m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, hermiteBorderedInv_def, Matrix.of_apply]
  by_cases hi : i.val < 2 * m + 1 <;> by_cases hj : j.val < 2 * m + 1
  · rw [dite_eq_left hj, dite_eq_left hi, dite_eq_left hi, dite_eq_left hj]
    have h := congrFun (congrFun (hermiteTridiagInv_transpose (2 * m + 1))
      ⟨i.val, hi⟩) ⟨j.val, hj⟩
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  · rw [dite_eq_right hj, dite_eq_left hi, dite_eq_right hj]
    split_ifs <;> ring
  · rw [dite_eq_left hj, dite_eq_right hi, dite_eq_right hi]
    split_ifs <;> ring
  · rw [dite_eq_right hj, dite_eq_right hi]
    have hi_ne : i.val ≠ 2 * m := by omega
    have hj_ne : j.val ≠ 2 * m := by omega
    simp [hi_ne, hj_ne]

/-- **Exact bordered inverse theorem**: for all `m : ℕ`,
`borderedSkewGram Set.univ (fun k : Fin (2 * m + 1) ↦ ψ_k)` and `hermiteBorderedInv m` are
two-sided inverses. -/
theorem borderedSkewGram_hermiteFunction_univ_mul_inv (m : ℕ) :
    let B := borderedSkewGram Set.univ
      (fun k : Fin (2 * m + 1) ↦ TauCeti.hermiteFunction k.val)
    let J := hermiteBorderedInv m
    B * J = 1 ∧ J * B = 1 := by
  intro B J
  have hB_skew : Bᵀ = -B := by
    ext i j
    dsimp only [B]
    rw [Matrix.transpose_apply, Matrix.neg_apply, borderedSkewGram_def, borderedSkewGram_def]
    by_cases hi : i.val < 2 * m + 1 <;> by_cases hj : j.val < 2 * m + 1
    · rw [dite_eq_left hj, dite_eq_left hi, dite_eq_left hi, dite_eq_left hj]
      have hA := skewGram_transpose (s := Set.univ) (fun k : Fin (2 * m + 1) ↦
        (TauCeti.integrable_hermiteFunction k.val).integrableOn)
      have h := congrFun (congrFun hA ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
    · rw [dite_eq_right hj, dite_eq_left hi, dite_eq_left hi, dite_eq_right hj]
    · rw [dite_eq_left hj, dite_eq_right hi, dite_eq_right hi, dite_eq_left hj]; ring
    · rw [dite_eq_right hj, dite_eq_right hi, dite_eq_right hi, dite_eq_right hj]; ring
  have hJ_skew : Jᵀ = -J := hermiteBorderedInv_transpose m
  have hJB_eq_BJt : J * B = (B * J)ᵀ := by
    rw [Matrix.transpose_mul, hJ_skew, hB_skew, neg_mul_neg]
  let last : Fin (2 * m + 2) := ⟨2 * m + 1, by omega⟩
  let penult : Fin (2 * m + 2) := ⟨2 * m, by omega⟩
  have hI_pos : 0 < hermitePsiTotal (2 * m) := hermitePsiTotal_even_pos m
  have hI_ne : hermitePsiTotal (2 * m) ≠ 0 := hI_pos.ne'
  have hcol_lt :
      ∀ (i k : Fin (2 * m + 2)), k.val < 2 * m → (B * J) i k = (1 : Matrix _ _ ℝ) i k := by
    intro i k hk
    have hk_lt : k.val < 2 * m + 1 := by omega
    have hsum : (B * J) i k = ∑ r : Fin (2 * m + 1),
        B i r.castSucc * hermiteTridiagInv (2 * m + 1) r ⟨k.val, hk_lt⟩ := by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hJ_last : J (Fin.last (2 * m + 1)) k = 0 := by
        dsimp only [J]; rw [hermiteBorderedInv_def, Matrix.of_apply]
        simp [show k.val ≠ 2 * m by omega]
      rw [hJ_last, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [J]; rw [hermiteBorderedInv_def, Matrix.of_apply]
      have hr : (r.castSucc : Fin (2 * m + 2)).val < 2 * m + 1 := r.isLt
      rw [dite_eq_left hr, dite_eq_left hk_lt]
      rfl
    rw [hsum]
    by_cases hi : i.val < 2 * m + 1
    · have hB_eq (r : Fin (2 * m + 1)) :
          B i r.castSucc =
            skewGram Set.univ (fun s : Fin (2 * m + 1) ↦ TauCeti.hermiteFunction s.val)
              ⟨i.val, hi⟩ r := by
        dsimp only [B]; rw [borderedSkewGram_def]
        have hr : (r.castSucc : Fin (2 * m + 2)).val < 2 * m + 1 := r.isLt
        rw [dite_eq_left hi, dite_eq_left hr]; rfl
      simp_rw [hB_eq]
      let A := skewGram Set.univ (fun s : Fin (2 * m + 1) ↦ TauCeti.hermiteFunction s.val)
      let Jt := hermiteTridiagInv (2 * m + 1)
      have hmul : (∑ r : Fin (2 * m + 1), A ⟨i.val, hi⟩ r * Jt r ⟨k.val, hk_lt⟩) =
          -(Jt.mulVec (fun r ↦ A ⟨i.val, hi⟩ r) ⟨k.val, hk_lt⟩) := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h := congrFun (congrFun (hermiteTridiagInv_transpose (2 * m + 1))
          ⟨k.val, hk_lt⟩) r
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        rw [show Jt r ⟨k.val, hk_lt⟩ = -Jt ⟨k.val, hk_lt⟩ r from h]; ring
      have hA_col : (∑ r : Fin (2 * m + 1), A ⟨i.val, hi⟩ r * Jt r ⟨k.val, hk_lt⟩) =
          (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ)
            ⟨i.val, hi⟩ ⟨k.val, hk_lt⟩ := by
        rw [hmul, hermiteTridiagInv_mulVec_apply]
        simp only [show k.val + 1 < 2 * m + 1 by omega, ↓reduceDIte, neg_sub]
        have h1 : Real.sqrt (((k.val : ℝ) + 1) / 2) *
              A ⟨i.val, hi⟩ ⟨k.val + 1, by omega⟩ =
            ∫ x : ℝ, TauCeti.hermiteFunction i.val x * (Real.sqrt (((k.val : ℝ) + 1) / 2) *
              hermitePsiVolterra (k.val + 1) x) ∂volume := by
          dsimp only [A]; rw [skewGram_hermiteFunction_univ_apply, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
        have h2 : (if h : 0 < k.val then Real.sqrt ((k.val : ℝ) / 2) *
              A ⟨i.val, hi⟩ ⟨k.val - 1, by omega⟩ else 0) =
            ∫ x : ℝ, TauCeti.hermiteFunction i.val x *
              (Real.sqrt ((k.val : ℝ) / 2) * hermitePsiVolterra (k.val - 1) x) ∂volume := by
          by_cases hk0 : 0 < k.val
          · simp only [hk0, ↓reduceDIte]
            dsimp only [A]; rw [skewGram_hermiteFunction_univ_apply, ← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
          · have hkeq : k.val = 0 := by omega
            simp [hkeq]
        have hint1 : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction i.val x *
            (Real.sqrt (((k.val : ℝ) + 1) / 2) * hermitePsiVolterra (k.val + 1) x)) volume :=
          ((integrable_hermiteFunction_mul_volterra i.val (k.val + 1)).const_mul
            (Real.sqrt (((k.val : ℝ) + 1) / 2))).congr (Eventually.of_forall fun x ↦ by ring)
        have hint2 : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction i.val x *
            (Real.sqrt ((k.val : ℝ) / 2) * hermitePsiVolterra (k.val - 1) x)) volume :=
          ((integrable_hermiteFunction_mul_volterra i.val (k.val - 1)).const_mul
            (Real.sqrt ((k.val : ℝ) / 2))).congr (Eventually.of_forall fun x ↦ by ring)
        rw [h1, h2, ← integral_sub hint1 hint2]
        have heq_int : ∫ x : ℝ, (TauCeti.hermiteFunction i.val x *
              (Real.sqrt (((k.val : ℝ) + 1) / 2) * hermitePsiVolterra (k.val + 1) x) -
              TauCeti.hermiteFunction i.val x *
                (Real.sqrt ((k.val : ℝ) / 2) * hermitePsiVolterra (k.val - 1) x)) ∂volume =
            ∫ x : ℝ,
              TauCeti.hermiteFunction i.val x * TauCeti.hermiteFunction k.val x ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          have hvr := sqrt_succ_mul_hermitePsiVolterra_sub k.val x
          calc _ = TauCeti.hermiteFunction i.val x *
                (Real.sqrt (((k.val : ℝ) + 1) / 2) * hermitePsiVolterra (k.val + 1) x -
                  Real.sqrt ((k.val : ℝ) / 2) * hermitePsiVolterra (k.val - 1) x) := by ring
            _ = _ := by rw [hvr]
        rw [heq_int, TauCeti.integral_hermiteFunction_mul_hermiteFunction, Matrix.one_apply]
        by_cases hik : (⟨i.val, hi⟩ : Fin (2 * m + 1)) = ⟨k.val, hk_lt⟩
        · have hval : i.val = k.val := Fin.mk.inj hik
          simp [hval]
        · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
          simp [hik, hne]
      rw [hA_col, Matrix.one_apply, Matrix.one_apply]
      by_cases hik : i = k
      · simp [hik]
      · have hne : (⟨i.val, hi⟩ : Fin (2 * m + 1)) ≠ ⟨k.val, hk_lt⟩ := fun h ↦
          hik (Fin.ext (by simpa [Fin.ext_iff] using h))
        simp [hik, hne]
    · have hil : i = last := Fin.ext (by dsimp [last]; omega)
      subst hil
      have hB_eq (r : Fin (2 * m + 1)) : B last r.castSucc = -hermitePsiTotal r.val := by
        have hr : (r.castSucc : Fin (2 * m + 2)).val < 2 * m + 1 := r.isLt
        dsimp only [B]; rw [borderedSkewGram_def, dite_eq_right (by simp [last]),
          dite_eq_left hr, MeasureTheory.setIntegral_univ, hermitePsiTotal_def]
        rfl
      have hJ_skew' (r : Fin (2 * m + 1)) :
          hermiteTridiagInv (2 * m + 1) r ⟨k.val, hk_lt⟩ =
            -hermiteTridiagInv (2 * m + 1) ⟨k.val, hk_lt⟩ r := by
        have h := congrFun (congrFun (hermiteTridiagInv_transpose (2 * m + 1)) ⟨k.val, hk_lt⟩) r
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
      simp_rw [hB_eq, hJ_skew', neg_mul_neg]
      have hmv : (∑ r : Fin (2 * m + 1),
          hermitePsiTotal r.val * hermiteTridiagInv (2 * m + 1) ⟨k.val, hk_lt⟩ r) =
          (hermiteTridiagInv (2 * m + 1)).mulVec (fun r : Fin (2 * m + 1) ↦ hermitePsiTotal r.val)
            ⟨k.val, hk_lt⟩ := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [hmv, hermiteTridiagInv_mulVec_apply, Matrix.one_apply_ne (by
        intro h; have := congrArg Fin.val h; dsimp [last] at this; omega)]
      simp only [show k.val + 1 < 2 * m + 1 by omega, ↓reduceDIte]
      have hrec := sqrt_succ_mul_hermitePsiTotal k.val
      by_cases hk0 : 0 < k.val
      · simp only [hk0, ↓reduceDIte]; linarith
      · have hk_eq : k.val = 0 := by omega
        simp only [hk0, ↓reduceDIte, zero_sub, neg_eq_zero]
        rw [hk_eq, Nat.cast_zero, zero_add, hermitePsiTotal_one, mul_zero]
  have hcol_penult (i : Fin (2 * m + 2)) :
      (B * J) i penult = (1 : Matrix _ _ ℝ) i penult := by
    let col_penult : Fin (2 * m + 2) → ℝ := fun r ↦ J r penult
    rw [Matrix.one_apply]
    change (B.mulVec col_penult) i = if i = penult then (1 : ℝ) else 0
    have hsing : (Pi.single penult (1 : ℝ) : Fin (2 * m + 2) → ℝ) i =
        if i = penult then (1 : ℝ) else 0 := by
      simp [Pi.single_apply]
    rw [← hsing]
    have hBJ_col (k : Fin (2 * m + 2)) (hk : k.val < 2 * m) :
        B.mulVec (fun r ↦ J r k) = Pi.single k (1 : ℝ) := by
      ext a
      change (B * J) a k = _
      simp [hcol_lt a k hk, Matrix.one_apply, Pi.single_apply, eq_comm]
    let idx (s : Fin m) : Fin (2 * m + 2) := ⟨2 * s.val, by omega⟩
    let w : Fin (2 * m + 2) → ℝ := fun r ↦
      ∑ s : Fin m, hermitePsiTotal (2 * s.val) * J r (idx s)
    have hBw : B.mulVec w = fun a ↦
        ∑ s : Fin m, hermitePsiTotal (2 * s.val) *
          (Pi.single (idx s) (1 : ℝ) : Fin (2 * m + 2) → ℝ) a := by
      ext a
      simp only [w, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcol := congr_fun (hBJ_col (idx s) (by dsimp [idx]; omega)) a
      simp only [Matrix.mulVec, dotProduct] at hcol
      rw [← hcol, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hw_eval (r : Fin (2 * m + 2)) :
        w r = if hr : 0 < m ∧ r.val = 2 * m - 1 then
            hermitePsiTotal (2 * m) * Real.sqrt (((2 * m : ℕ) : ℝ) / 2)
          else 0 := by
      dsimp only [w]
      have hJ_only (s : Fin m) :
          J r (idx s) =
            (if r.val = 2 * s.val + 1 then
              Real.sqrt (((2 * s.val + 1 : ℕ) : ℝ) / 2) else 0) -
            (if 2 * s.val = r.val + 1 then
              Real.sqrt (((2 * s.val : ℕ) : ℝ) / 2) else 0) := by
        have hs_lt : (idx s).val < 2 * m + 1 := by dsimp [idx]; omega
        by_cases hr : r.val < 2 * m + 1
        · dsimp only [J]
          rw [hermiteBorderedInv_def, Matrix.of_apply, dite_eq_left hr,
            dite_eq_left hs_lt, hermiteTridiagInv_apply]
          dsimp only [idx]
          by_cases h1 : 2 * s.val = r.val + 1
          · have h2 : r.val ≠ 2 * s.val + 1 := by omega
            rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, zero_sub,
              show ((2 * s.val : ℕ) : ℝ) = (r.val : ℝ) + 1 from by exact_mod_cast h1]
          · by_cases h2 : r.val = 2 * s.val + 1
            · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2,
                ite_eq_right h1, sub_zero,
                show (r.val : ℝ) = ((2 * s.val + 1 : ℕ) : ℝ) from by exact_mod_cast h2]
            · rw [ite_eq_right h1, ite_eq_right h2,
                ite_eq_right h2, ite_eq_right h1, sub_zero]
        · have hrl : r.val = 2 * m + 1 := by omega
          dsimp only [J]
          rw [hermiteBorderedInv_def, Matrix.of_apply, dite_eq_right hr]
          have hs_le := s.isLt
          have hne : (idx s).val ≠ 2 * m := by dsimp [idx]; omega
          have h1 : r.val ≠ 2 * s.val + 1 := by omega
          have h2 : 2 * s.val ≠ r.val + 1 := by omega
          simp [hne, h1, h2]
      simp_rw [hJ_only, mul_sub, Finset.sum_sub_distrib]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        by_cases hodd : ∃ t : Fin m, r.val = 2 * t.val + 1
        · obtain ⟨t, hrt⟩ := hodd
          have h1 : (∑ s : Fin m, hermitePsiTotal (2 * s.val) *
              (if r.val = 2 * s.val + 1 then
                Real.sqrt (((2 * s.val + 1 : ℕ) : ℝ) / 2) else 0)) =
              hermitePsiTotal (2 * t.val) *
                Real.sqrt (((2 * t.val + 1 : ℕ) : ℝ) / 2) := by
            rw [Finset.sum_eq_single t (fun s _ hst ↦ by
                rw [ite_eq_right (fun h ↦ hst (Fin.ext (by omega))), mul_zero])
              (fun h ↦ absurd (Finset.mem_univ t) h)]
            simp [hrt]
          by_cases htm : t.val + 1 < m
          · let t' : Fin m := ⟨t.val + 1, htm⟩
            have h2 : (∑ s : Fin m, hermitePsiTotal (2 * s.val) *
                (if 2 * s.val = r.val + 1 then
                  Real.sqrt (((2 * s.val : ℕ) : ℝ) / 2) else 0)) =
                hermitePsiTotal (2 * t'.val) *
                  Real.sqrt (((2 * t'.val : ℕ) : ℝ) / 2) := by
              rw [Finset.sum_eq_single t'
                (fun s _ hst ↦ by
                  rw [ite_eq_right (fun h ↦ hst (Fin.ext (by dsimp [t']; omega))),
                    mul_zero])
                (fun h ↦ absurd (Finset.mem_univ t') h)]
              have heq : 2 * t'.val = r.val + 1 := by dsimp [t']; omega
              simp [heq]
            have hrec := sqrt_succ_mul_hermitePsiTotal (2 * t.val + 1)
            have hcast_r : ((2 * t.val + 1 : ℕ) : ℝ) + 1 = ((2 * t'.val : ℕ) : ℝ) := by
              exact_mod_cast (by dsimp [t']; omega : 2 * t.val + 1 + 1 = 2 * t'.val)
            rw [show 2 * t.val + 1 + 1 = 2 * t'.val by dsimp [t']; omega,
              show 2 * t.val + 1 - 1 = 2 * t.val by omega, hcast_r] at hrec
            have hr_ne : ¬ (0 < m ∧ r.val = 2 * m - 1) := by omega
            rw [h1, h2, dite_eq_right hr_ne]; linarith
          · have hteq : t.val = m - 1 := by omega
            have h2 : (∑ s : Fin m, hermitePsiTotal (2 * s.val) *
                (if 2 * s.val = r.val + 1 then
                  Real.sqrt (((2 * s.val : ℕ) : ℝ) / 2) else 0)) = 0 :=
              Finset.sum_eq_zero fun s _ ↦ by
                rw [ite_eq_right (by omega), mul_zero]
            have hrec := sqrt_succ_mul_hermitePsiTotal (2 * m - 1)
            have hcast2 : ((2 * m - 1 : ℕ) : ℝ) + 1 = ((2 * m : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 * m - 1 + 1 = 2 * m)
            rw [show 2 * m - 1 + 1 = 2 * m by omega,
              show 2 * m - 1 - 1 = 2 * (m - 1) by omega, hcast2] at hrec
            have hr_eq : 0 < m ∧ r.val = 2 * m - 1 := ⟨hmpos, by omega⟩
            rw [h1, h2, sub_zero, dite_eq_left hr_eq, hteq]
            have hcast1 : ((2 * (m - 1) + 1 : ℕ) : ℝ) = ((2 * m - 1 : ℕ) : ℝ) := by
              congr 1; omega
            rw [hcast1]; linarith
        · push Not at hodd
          have h1 : (∑ s : Fin m, hermitePsiTotal (2 * s.val) *
              (if r.val = 2 * s.val + 1 then
                Real.sqrt (((2 * s.val + 1 : ℕ) : ℝ) / 2) else 0)) = 0 :=
            Finset.sum_eq_zero fun s _ ↦ by simp [hodd s]
          have h2 : (∑ s : Fin m, hermitePsiTotal (2 * s.val) *
              (if 2 * s.val = r.val + 1 then
                Real.sqrt (((2 * s.val : ℕ) : ℝ) / 2) else 0)) = 0 :=
            Finset.sum_eq_zero fun s _ ↦ by
              by_cases hs0 : s.val = 0
              · simp [hs0]
              · have hne : 2 * s.val ≠ r.val + 1 := fun h ↦
                  hodd ⟨s.val - 1, by omega⟩ (by dsimp; omega)
                simp [hne]
          have hr_ne : ¬ (0 < m ∧ r.val = 2 * m - 1) := fun ⟨_, hr⟩ ↦
            hodd ⟨m - 1, by omega⟩ (by dsimp; omega)
          rw [h1, h2, sub_zero, dite_eq_right hr_ne]
    have hBe_last : B.mulVec (Pi.single last (1 : ℝ)) = fun a ↦
        if ha : a.val < 2 * m + 1 then hermitePsiTotal a.val else 0 := by
      ext a
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single last
        (fun r _ hr ↦ by simp [hr]) (fun h ↦ absurd (Finset.mem_univ last) h)]
      simp only [Pi.single_eq_same, mul_one, B, borderedSkewGram_def]
      by_cases ha : a.val < 2 * m + 1
      · rw [dite_eq_left ha, dite_eq_right (by simp [last]),
          MeasureTheory.setIntegral_univ, hermitePsiTotal_def, dite_eq_left ha]
      · rw [dite_eq_right ha, dite_eq_right (by simp [last]), dite_eq_right ha]
    have hcol_decomp (r : Fin (2 * m + 2)) :
        col_penult r = (hermitePsiTotal (2 * m))⁻¹ *
          ((Pi.single last (1 : ℝ) : Fin (2 * m + 2) → ℝ) r - w r) := by
      dsimp only [col_penult]; rw [hw_eval r]
      by_cases hrl : r = last
      · subst hrl
        have hnot : ¬ (0 < m ∧ (last : Fin (2 * m + 2)).val = 2 * m - 1) := by
          simp [last]; omega
        rw [dite_eq_right hnot, Pi.single_eq_same, sub_zero, mul_one]
        dsimp only [J]; rw [hermiteBorderedInv_def, Matrix.of_apply,
          dite_eq_right (by simp [last]), ite_eq_left (by rfl)]
      · rw [Pi.single_eq_of_ne hrl, zero_sub]
        have hrlt : r.val < 2 * m + 1 := by
          have : r.val ≠ 2 * m + 1 := fun h ↦ hrl (Fin.ext h)
          omega
        dsimp only [J]; rw [hermiteBorderedInv_def, Matrix.of_apply,
          dite_eq_left hrlt, dite_eq_left (by dsimp [penult]; omega),
          hermiteTridiagInv_apply]
        by_cases hr2m : 0 < m ∧ r.val = 2 * m - 1
        · rw [dite_eq_left hr2m, ite_eq_left (by dsimp [penult]; omega)]
          have hcast : ((r.val : ℝ) + 1) = ((2 * m : ℕ) : ℝ) := by
            exact_mod_cast (by omega : r.val + 1 = 2 * m)
          rw [hcast]; field_simp [hI_ne]
        · rw [dite_eq_right hr2m, neg_zero, mul_zero]
          have hne1 : penult.val ≠ r.val + 1 := fun h ↦
            hr2m ⟨by dsimp [penult] at h; omega, by dsimp [penult] at h; omega⟩
          have hne2 : r.val ≠ penult.val + 1 := by dsimp [penult]; omega
          simp [hne1, hne2]
    have hcol_vec :
        col_penult = (hermitePsiTotal (2 * m))⁻¹ • (Pi.single last (1 : ℝ) - w) := by
      ext r; simp [hcol_decomp r]
    rw [hcol_vec, Matrix.mulVec_smul, Matrix.mulVec_sub, hBe_last, hBw]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
    by_cases hip : i = penult
    · subst hip
      rw [dite_eq_left (by dsimp [penult]; omega), ite_eq_left rfl]
      have hsum0 : (∑ s : Fin m, hermitePsiTotal (2 * s.val) *
          if penult = idx s then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          rw [ite_eq_right (fun h ↦ by
            have := congrArg Fin.val h; dsimp [penult, idx] at this; omega),
            mul_zero]
      rw [hsum0, sub_zero, show penult.val = 2 * m from rfl, inv_mul_cancel₀ hI_ne]
    · rw [ite_eq_right hip]
      by_cases hil : i = last
      · subst hil
        rw [dite_eq_right (by simp [last])]
        have hsum0 : (∑ s : Fin m, hermitePsiTotal (2 * s.val) *
            if last = idx s then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by
            rw [ite_eq_right (fun h ↦ by
              have := congrArg Fin.val h; dsimp [last, idx] at this; omega),
              mul_zero]
        rw [hsum0, sub_zero, mul_zero]
      · have hilt : i.val < 2 * m + 1 := by
          have : i.val ≠ 2 * m + 1 := fun h ↦ hil (Fin.ext h)
          omega
        rw [dite_eq_left hilt]
        rcases Nat.even_or_odd' i.val with ⟨s, hs | hs⟩
        · have hsm : s < m := by
            have : i.val ≠ 2 * m := fun h ↦ hip (Fin.ext h)
            omega
          let s' : Fin m := ⟨s, hsm⟩
          have hsum_s : (∑ t : Fin m, hermitePsiTotal (2 * t.val) *
              if i = idx t then (1 : ℝ) else 0) = hermitePsiTotal (2 * s) := by
            rw [Finset.sum_eq_single s'
              (fun t _ hts ↦ by
                rw [ite_eq_right (fun h ↦ hts (Fin.ext (by
                  have hval := congrArg Fin.val h
                  dsimp only [idx] at hval; dsimp only [s']; omega))),
                  mul_zero])
              (fun h ↦ absurd (Finset.mem_univ s') h)]
            rw [ite_eq_left (Fin.ext (by dsimp only [idx, s']; exact hs)), mul_one]
          rw [hsum_s, hs, sub_self, mul_zero]
        · have hodd_I : hermitePsiTotal i.val = 0 := by
            rw [hs]; exact hermitePsiTotal_odd s
          have hsum0 : (∑ t : Fin m, hermitePsiTotal (2 * t.val) *
              if i = idx t then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun t _ ↦ by
              rw [ite_eq_right (fun h ↦ by
                have := congrArg Fin.val h; dsimp [idx] at this; omega),
                mul_zero]
          rw [hodd_I, hsum0, sub_zero, mul_zero]
  have hcol_last (i : Fin (2 * m + 2)) :
      (B * J) i last = (1 : Matrix _ _ ℝ) i last := by
    rw [Matrix.mul_apply]
    have hJ_col (r : Fin (2 * m + 2)) :
        J r last = if r = penult then -(hermitePsiTotal (2 * m))⁻¹ else 0 := by
      by_cases hr : r.val < 2 * m + 1
      · dsimp only [J]; rw [hermiteBorderedInv_def, Matrix.of_apply, dite_eq_left hr,
          dite_eq_right (by simp [last])]
        by_cases hp : r = penult
        · subst hp; simp [penult]
        · have hrp : r.val ≠ 2 * m := fun h ↦ hp (Fin.ext h)
          simp [hp, hrp]
      · have hrp : r ≠ penult := fun h ↦ hr (by rw [h]; dsimp [penult]; omega)
        dsimp only [J]; rw [hermiteBorderedInv_def, Matrix.of_apply, dite_eq_right hr,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hrp),
          ite_eq_right_iff.mpr (by intro h; simp [last] at h)]
    simp_rw [hJ_col, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.one_apply]
    by_cases hil : i = last
    · subst hil
      simp only [ite_true]
      have hB_lp : B last penult = -hermitePsiTotal (2 * m) := by
        dsimp only [B]; rw [borderedSkewGram_def, dite_eq_right (by simp [last]),
          dite_eq_left (by dsimp [penult]; omega), MeasureTheory.setIntegral_univ,
          hermitePsiTotal_def]
      rw [hB_lp, neg_mul_neg, mul_inv_cancel₀ hI_ne]
    · simp only [hil, ite_false]
      have hilt : i.val < 2 * m + 1 := by
        have : i.val ≠ 2 * m + 1 := fun h ↦ hil (Fin.ext h)
        omega
      have hB_zero : B i penult = 0 := by
        dsimp only [B]; rw [borderedSkewGram_def, dite_eq_left hilt,
          dite_eq_left (by dsimp [penult]; omega)]
        have hskew := skewGram_transpose (s := Set.univ) (fun k : Fin (2 * m + 1) ↦
          (TauCeti.integrable_hermiteFunction k.val).integrableOn)
        have h1 := congrFun (congrFun hskew ⟨2 * m, by omega⟩) ⟨i.val, hilt⟩
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
        have h2 := skewGram_hermiteFunction_univ_last_row_zero m ⟨i.val, hilt⟩
        change skewGram Set.univ (fun k : Fin (2 * m + 1) ↦ TauCeti.hermiteFunction k.val)
            ⟨i.val, hilt⟩ ⟨2 * m, by omega⟩ = 0
        linarith
      rw [hB_zero, zero_mul]
  have hBJ : B * J = 1 := by
    ext i k
    by_cases hk : k.val < 2 * m
    · exact hcol_lt i k hk
    · by_cases hkp : k = penult
      · subst hkp; exact hcol_penult i
      · have hk_lt : k.val < 2 * m + 2 := k.isLt
        have hkp_val : k.val ≠ 2 * m := fun h ↦ hkp (Fin.ext h)
        have hkl : k = last := Fin.ext (by dsimp only [last]; omega)
        subst hkl; exact hcol_last i
  exact ⟨hBJ, by rw [hJB_eq_BJt, hBJ, Matrix.transpose_one]⟩

/-- `hermiteBorderedInv m` has nonzero determinant for all `m : ℕ`. -/
theorem hermiteBorderedInv_det_ne_zero (m : ℕ) : (hermiteBorderedInv m).det ≠ 0 := by
  have hdet := congrArg Matrix.det (borderedSkewGram_hermiteFunction_univ_mul_inv m).2
  rw [Matrix.det_mul, Matrix.det_one] at hdet; exact left_ne_zero_of_mul_eq_one hdet

/-- `hermiteBorderedInv m` has strictly positive determinant for all `m : ℕ`. -/
theorem hermiteBorderedInv_det_pos (m : ℕ) : 0 < (hermiteBorderedInv m).det := by
  let e : Fin (2 * (m + 1)) ≃ Fin (2 * m + 2) := finCongr (by ring)
  let J' := (hermiteBorderedInv m).submatrix e e
  have hJ'_skew : J'ᵀ = -J' := by
    ext i j; simp only [J', Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.neg_apply]
    have h := congrFun (congrFun (hermiteBorderedInv_transpose m) (e i)) (e j)
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hnn : 0 ≤ (hermiteBorderedInv m).det :=
    Matrix.det_submatrix_equiv_self e (hermiteBorderedInv m) ▸
      (pfaffian_sq_eq_det hJ'_skew) ▸ sq_nonneg _
  exact lt_of_le_of_ne hnn (hermiteBorderedInv_det_ne_zero m).symm

/-- `borderedSkewGram Set.univ (fun k : Fin (2 * m + 1) ↦ ψ_k)` has strictly positive
determinant. -/
theorem borderedSkewGram_hermiteFunction_univ_det_pos (m : ℕ) :
    0 < (borderedSkewGram Set.univ
      (fun k : Fin (2 * m + 1) ↦ TauCeti.hermiteFunction k.val)).det := by
  obtain ⟨_, hJB⟩ := borderedSkewGram_hermiteFunction_univ_mul_inv m
  have hdet := congrArg Matrix.det hJB
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have hpos : 0 < (hermiteBorderedInv m).det *
      (borderedSkewGram Set.univ
        (fun k : Fin (2 * m + 1) ↦ TauCeti.hermiteFunction k.val)).det := by
    rw [hdet]; exact one_pos
  exact pos_of_mul_pos_right hpos (hermiteBorderedInv_det_pos m).le

private lemma integrable_mul_hermiteFunction_of_bdd' {w : ℝ → ℝ} (hw_meas : Measurable w)
    {C : ℝ} (hw_bd : ∀ x, |w x| ≤ C) (k : ℕ) :
    Integrable (fun x : ℝ ↦ w x * TauCeti.hermiteFunction k x) volume := by
  have hint := TauCeti.integrable_hermiteFunction k
  refine (hint.norm.const_mul C).mono'
    (hw_meas.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
  filter_upwards with x; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hw_bd x) (abs_nonneg _)

/-- **Squared GOE product expectation bordered skew-Gram identity (odd `N`)**: for odd
`N = 2 * m + 1` and any bounded measurable weight `w : ℝ → ℝ`, the squared GOE expectation of
`∏ i, w (x_i)` on the Hermite-rescaled eigenvalues `x_i = √(N / 2) μ_i` equals
`(hermiteBorderedInv m).det * det(borderedSkewGram Set.univ (w · ψ))`. -/
theorem integral_goe_rescaled_prod_odd_sq_eq_det (m : ℕ) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_bd : ∃ C, ∀ x, |w x| ≤ C) :
    let N := 2 * m + 1
    (∫ g, (∏ i : Fin N, w (Real.sqrt ((N : ℝ) / 2) *
        (TauCeti.Probability.isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i))) ∂(gaussianMatrixMeasure N)) ^ 2 =
      (hermiteBorderedInv m).det *
        (borderedSkewGram Set.univ
          (fun k : Fin N ↦ fun x ↦ w x * TauCeti.hermiteFunction k.val x)).det := by
  intro N; have hN1 : 1 ≤ N := by dsimp [N]; omega
  rw [integral_goe_rescaled_prod_eq N hN1 hw_meas hw_bd]
  obtain ⟨C, hC⟩ := hw_bd
  have hdb (u : ℝ → ℝ) (hu_meas : Measurable u) {Cu : ℝ} (hu_bd : ∀ x, |u x| ≤ Cu) :
      ((((2 : ℝ) ^ m * (N.factorial : ℝ))⁻¹ * hermitePolyDetConst N) *
          ∫ x : Fin N → ℝ, (∏ j : Fin N, u (x j)) * goeRescaledSymmWeight x ∂volume) ^ 2 =
        (borderedSkewGram Set.univ
          (fun k : Fin N ↦ fun x ↦ u x * TauCeti.hermiteFunction k.val x)).det := by
    have h1 := debruijn_odd_sq_integral_eq_bordered_det (m := m)
      (f := fun k x ↦ u x * TauCeti.hermiteFunction k.val x)
      (fun k ↦ integrable_mul_hermiteFunction_of_bdd' hu_meas hu_bd k.val)
    have h2 :
        ∫ x : Fin N → ℝ, (Matrix.of fun i j : Fin N ↦
            u (x j) * TauCeti.hermiteFunction i.val (x j)).det *
            (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) ∂volume =
          hermitePolyDetConst N *
            ∫ x : Fin N → ℝ, (∏ j : Fin N, u (x j)) *
              goeRescaledSymmWeight x ∂volume := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [det_mul_hermiteFunction_mul_realSign_eq, goeRescaledSymmWeight_def]; ring
    rw [h2, ← mul_assoc] at h1; exact h1
  have hdb_w := hdb w hw_meas hC
  have hdb_1 := hdb (fun _ ↦ 1) measurable_const (Cu := 1) (fun _ ↦ by simp)
  simp only [Finset.prod_const_one, one_mul] at hdb_1
  let B_inf := borderedSkewGram Set.univ (fun k : Fin N ↦ TauCeti.hermiteFunction k.val)
  let B_w := borderedSkewGram Set.univ
    (fun k : Fin N ↦ fun x ↦ w x * TauCeti.hermiteFunction k.val x)
  let J := hermiteBorderedInv m
  obtain ⟨_, hJB⟩ := borderedSkewGram_hermiteFunction_univ_mul_inv m
  have hJdet_Bdet : J.det * B_inf.det = 1 := by
    rw [← Matrix.det_mul]; simpa [B_inf, J, N] using congrArg Matrix.det hJB
  let Knorm : ℝ := (((2 : ℝ) ^ m * (N.factorial : ℝ))⁻¹ * hermitePolyDetConst N) ^ 2
  have hK_ne : Knorm ≠ 0 := pow_ne_zero 2 (mul_ne_zero (inv_ne_zero (mul_ne_zero (by positivity)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))) (hermitePolyDetConst_ne_zero N))
  let Z₀ : ℝ := ∫ x : Fin N → ℝ, goeRescaledSymmWeight x ∂volume
  let Zw : ℝ :=
    ∫ x : Fin N → ℝ, (∏ j : Fin N, w (x j)) * goeRescaledSymmWeight x ∂volume
  change (Zw / Z₀) ^ 2 = J.det * B_w.det
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (integral_goeRescaledSymmWeight_pos N hN1).ne')]
  have hmul_1 : Knorm * Z₀ ^ 2 = B_inf.det := by
    dsimp only [Knorm, Z₀]; rw [← mul_pow]; exact hdb_1
  have hmul_w : Knorm * Zw ^ 2 = B_w.det := by
    dsimp only [Knorm, Zw]; rw [← mul_pow]; exact hdb_w
  refine mul_left_cancel₀ hK_ne ?_
  calc Knorm * Zw ^ 2 = B_w.det * (J.det * B_inf.det) := by rw [hmul_w, hJdet_Bdet, mul_one]
    _ = Knorm * (J.det * B_w.det * Z₀ ^ 2) := by rw [← hmul_1]; ring

end ProbabilityTheory
