/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.CircularUnitary.RationalToeplitz
public import Mathlib.Order.Partition.Finpartition

import PaperLib.LinearAlgebra.Determinant.Cauchy
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Fredholm-Determinant and Cauchy-Determinant Expansions for CUE Ratios

This module develops the principal-minor expansion of $\det(1 + M)$, the squared Cauchy-determinant
identity for exponential-shift CUE kernels, and the combinatorial expansion of the Borodin--Okounkov
Szegő-times-Fredholm product in `ProbabilityTheory.SubsetAlgebra` under standard Lean axioms.

## Main declarations

* `PaperLib.Matrix.det_one_add_eq_sum_powerset`: principal-minor expansion of $\det(1 + M)$ over
  all subsets of the index type.
* `PaperLib.ProbabilityTheory.cauchyDet_cue_prod`: product identity for the two exponential-shift
  Cauchy determinants arising in the CUE ratios expansion.
* `PaperLib.ProbabilityTheory.cauchyDet_cue_prod_finset`: `Finset`-indexed form of the CUE Cauchy
  determinant product identity.
* `PaperLib.ProbabilityTheory.eval_szego_mul_det_one_sub_cueHankel`: full subset-algebra
  evaluation of the Szegő exponential times $\det(1 - P Q)$ as a sum over equal-cardinality shift
  subsets and set partitions of the complementary shifts into blocks of size at most $2$.

## Formalization notes

None.
-/

public section

open Finset
open scoped Matrix

namespace PaperLib.Matrix

/-- Principal-minor expansion of $\det(1 + M)$ over all subsets of a finite index type. -/
theorem det_one_add_eq_sum_powerset {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (M : Matrix n n R) :
    (1 + M).det =
      ∑ s : Finset n,
        (M.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det := by
  let p : Polynomial R := (1 + (Polynomial.X : Polynomial R) • M.map Polynomial.C).det
  have hp_eval : p.eval 1 = (1 + M).det := by
    have hmap :
        (1 + (Polynomial.X : Polynomial R) • M.map Polynomial.C).map (Polynomial.eval (1 : R)) =
          1 + M := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hdet := RingHom.map_det (Polynomial.evalRingHom (1 : R))
      (1 + (Polynomial.X : Polynomial R) • M.map Polynomial.C)
    change p.eval 1 = ((1 + (Polynomial.X : Polynomial R) • M.map Polynomial.C).map
      (Polynomial.eval (1 : R))).det at hdet
    rw [hdet, hmap]
  have hsupp : p.support ⊆ Finset.range (Fintype.card n + 1) := by
    intro k hk
    rw [Polynomial.mem_support_iff] at hk
    rw [Finset.mem_range]
    by_contra hlt
    push Not at hlt
    have hk_gt : (Finset.univ : Finset n).card < k := by rw [Finset.card_univ]; omega
    exact hk (by
      rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
        Finset.powersetCard_eq_empty.mpr hk_gt, Finset.sum_empty])
  have hsum_range : p.eval 1 = ∑ k ∈ Finset.range (Fintype.card n + 1), p.coeff k := by
    rw [Polynomial.eval_eq_sum]
    calc ∑ k ∈ p.support, p.coeff k * 1 ^ k
        = ∑ k ∈ p.support, p.coeff k := by simp
      _ = ∑ k ∈ Finset.range (Fintype.card n + 1), p.coeff k :=
          Finset.sum_subset hsupp fun k _ hk ↦ Polynomial.notMem_support_iff.mp hk
  rw [← hp_eval, hsum_range]
  simp_rw [p, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hcard_mem : ∀ s ∈ (Finset.univ : Finset (Finset n)),
      s.card ∈ Finset.range (Fintype.card n + 1) := fun s _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s))
  rw [← Finset.sum_fiberwise_of_maps_to hcard_mem]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp [Finset.mem_powersetCard]

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Part 1: Cauchy-determinant product identity for exponential-shift CUE kernels -/

section CauchyDeterminant

private theorem prod_offDiag_sub_eq_prod_Ioi {k : ℕ} (f : Fin k → ℂ) :
    ∏ x ∈ (Finset.univ : Finset (Fin k)).offDiag, (f x.1 - f x.2) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (f i - f j) * (f j - f i) := by
  let S_lt : Finset (Fin k × Fin k) :=
    (Finset.univ : Finset (Fin k)).offDiag.filter fun x ↦ x.1 < x.2
  let S_gt : Finset (Fin k × Fin k) :=
    (Finset.univ : Finset (Fin k)).offDiag.filter fun x ↦ x.2 < x.1
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun x h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : S_lt ∪ S_gt = (Finset.univ : Finset (Fin k)).offDiag := by
    ext x
    simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hne ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨hne, h⟩) (fun h ↦ Or.inr ⟨hne, h⟩)⟩
  have hgt_eq : ∏ x ∈ S_gt, (f x.1 - f x.2) = ∏ x ∈ S_lt, (f x.2 - f x.1) := by
    refine Finset.prod_nbij Prod.swap ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro x hx
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.symm, hx.2⟩
    · intro _ _ _ _ h; exact Prod.swap_injective h
    · intro x hx
      refine ⟨Prod.swap x, ?_, by simp⟩
      simp only [S_lt, S_gt, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.symm, hx.2⟩
  let emb (i : Fin k) : Fin k ↪ Fin k × Fin k :=
    ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hlt_sigma : S_lt = (Finset.univ : Finset (Fin k)).biUnion
      (fun i ↦ (Finset.Ioi i).map (emb i)) := by
    ext ⟨i, j⟩
    simp only [S_lt, emb, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_map, Finset.mem_Ioi]
    exact ⟨fun h ↦ ⟨i, j, h.2, rfl⟩,
      fun ⟨_, _, hlt, h⟩ ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨ne_of_lt hlt, hlt⟩⟩
  rw [← hunion, Finset.prod_union hdisj, hgt_eq, ← Finset.prod_mul_distrib, hlt_sigma]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_map]; rfl
  · intro i₁ _ i₂ _ hne
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm

private theorem prod_offDiag_snd {k : ℕ} (g : Fin k → ℂ) :
    ∏ x ∈ (Finset.univ : Finset (Fin k)).offDiag, g x.2 = (∏ j : Fin k, g j) ^ (k - 1) := by
  let emb (j : Fin k) : Fin k ↪ Fin k × Fin k :=
    ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hsplit : (Finset.univ : Finset (Fin k)).offDiag =
      (Finset.univ : Finset (Fin k)).biUnion (fun j ↦ (Finset.univ.erase j).map (emb j)) := by
    ext ⟨i, j⟩
    simp only [emb, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_erase]
    exact ⟨fun hne ↦ ⟨j, i, ⟨hne, trivial⟩, rfl⟩,
      fun ⟨_, _, ⟨hne, _⟩, h⟩ ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne⟩
  rw [hsplit, Finset.prod_biUnion]
  · rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_map]
    change ∏ _x ∈ Finset.univ.erase j, g j = g j ^ (k - 1)
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
  · intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).2.symm

private theorem prod_offDiag_fst {k : ℕ} (g : Fin k → ℂ) :
    ∏ x ∈ (Finset.univ : Finset (Fin k)).offDiag, g x.1 = (∏ i : Fin k, g i) ^ (k - 1) := by
  have hswap : ∏ x ∈ (Finset.univ : Finset (Fin k)).offDiag, g x.1 =
      ∏ x ∈ (Finset.univ : Finset (Fin k)).offDiag, g x.2 := by
    refine Finset.prod_nbij Prod.swap ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro x hx
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hx ⊢
      exact hx.symm
    · intro _ _ _ _ h; exact Prod.swap_injective h
    · intro x hx
      refine ⟨Prod.swap x, ?_, by simp⟩
      simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_univ, true_and] at hx ⊢
      exact hx.symm
  rw [hswap, prod_offDiag_snd]

private theorem prod_offDiag_neg_one (k : ℕ) :
    ∏ _x ∈ (Finset.univ : Finset (Fin k)).offDiag, (-1 : ℂ) = 1 := by
  rw [Finset.prod_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  have h : k * k - k = k * (k - 1) := by
    cases k with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
  rw [h]
  exact (Nat.even_mul_pred_self k).neg_one_pow

private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ (k * k) = (-1 : ℂ) ^ k := by
  have h : k * k = k + k * (k - 1) := by
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [h, pow_add, (Nat.even_mul_pred_self k).neg_one_pow, mul_one]

private theorem inv_one_sub_mul_inv_one_sub_inv {z : ℂ} (hz : z ≠ 0) :
    (1 - z)⁻¹ * (1 - z⁻¹)⁻¹ = -z / (1 - z) ^ 2 := by
  have h2 : 1 - z⁻¹ = -(z⁻¹) * (1 - z) := by field_simp [hz]; ring
  rw [h2, mul_inv, neg_inv, inv_inv, div_eq_mul_inv, sq, mul_inv]
  ring

/-- Product identity for the two exponential-shift Cauchy determinants arising in the
Borodin--Okounkov expansion of CUE characteristic-polynomial ratios. -/
theorem cauchyDet_cue_prod (N : ℕ) {k : ℕ} (α β : Fin k → ℂ)
    (hα : ∀ i, 0 < (α i).re) (hβ : ∀ j, 0 < (β j).re)
    (hα_exp : Function.Injective fun i ↦ Complex.exp (-α i))
    (hβ_exp : Function.Injective fun j ↦ Complex.exp (-β j)) :
    (-1 : ℂ) ^ k *
      (Matrix.of fun i j : Fin k ↦
        Complex.exp (-(α j + β i)) / (1 - Complex.exp (-(α j + β i)))).det *
      (Matrix.of fun j i : Fin k ↦
        Complex.exp (-(N : ℂ) * (α j + β i)) / (1 - Complex.exp (-(α j + β i)))).det =
      Complex.exp (-(N : ℂ) * ((∑ j : Fin k, α j) + (∑ i : Fin k, β i))) *
        (((∏ j : Fin k, ∏ i : Fin k, (1 - Complex.exp (-(α j + β i)))⁻¹) *
            (∏ j : Fin k, ∏ i : Fin k, (1 - Complex.exp (α j + β i))⁻¹)) /
          ((∏ x ∈ (Finset.univ : Finset (Fin k)).offDiag,
              (1 - Complex.exp (-(α x.1 - α x.2)))⁻¹) *
            (∏ x ∈ (Finset.univ : Finset (Fin k)).offDiag,
              (1 - Complex.exp (-(β x.1 - β x.2)))⁻¹))) := by
  cases k with
  | zero => simp
  | succ m =>
    let u : Fin (m + 1) → ℂ := fun j ↦ Complex.exp (-α j)
    let v : Fin (m + 1) → ℂ := fun i ↦ Complex.exp (-β i)
    let w : Fin (m + 1) → ℂ := fun i ↦ (v i)⁻¹
    let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun j i ↦ (1 - u j * v i)⁻¹
    have hu_ne : ∀ j, u j ≠ 0 := fun j ↦ Complex.exp_ne_zero _
    have hv_ne : ∀ i, v i ≠ 0 := fun i ↦ Complex.exp_ne_zero _
    have huv_ne : ∀ j i, 1 - u j * v i ≠ 0 := fun j i ↦
      one_sub_exp_neg_add_ne_zero (hα j) (hβ i)
    have huw_eq : ∀ j i, u j - w i = -w i * (1 - u j * v i) := fun j i ↦ by
      simp only [w]; field_simp [hv_ne i]; ring
    have huw_ne : ∀ j i, u j - w i ≠ 0 := fun j i ↦ by
      rw [huw_eq]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hv_ne i))) (huv_ne j i)
    have hexp_uv : ∀ j i, Complex.exp (-(α j + β i)) = u j * v i := fun j i ↦ by
      simp only [u, v, ← Complex.exp_add]; congr 1; ring
    have hM1 : (Matrix.of fun i j : Fin (m + 1) ↦
        Complex.exp (-(α j + β i)) / (1 - Complex.exp (-(α j + β i)))) =
        Matrix.diagonal v * Cᵀ * Matrix.diagonal u := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
        C, hexp_uv, div_eq_mul_inv]
      ring
    have hM2 : (Matrix.of fun j i : Fin (m + 1) ↦
        Complex.exp (-(N : ℂ) * (α j + β i)) / (1 - Complex.exp (-(α j + β i)))) =
        Matrix.diagonal (fun j ↦ Complex.exp (-(N : ℂ) * α j)) * C *
          Matrix.diagonal (fun i ↦ Complex.exp (-(N : ℂ) * β i)) := by
      ext j i
      have hexpN : Complex.exp (-(N : ℂ) * (α j + β i)) =
          Complex.exp (-(N : ℂ) * α j) * Complex.exp (-(N : ℂ) * β i) := by
        rw [← Complex.exp_add]; congr 1; ring
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, C, hexp_uv, hexpN,
        div_eq_mul_inv]
      ring
    have hC_cauchy : C = Matrix.cauchySubMatrix u w * Matrix.diagonal (fun i ↦ -w i) := by
      ext j i
      simp only [C, Matrix.of_apply, Matrix.mul_diagonal, Matrix.cauchySubMatrix_apply]
      rw [huw_eq, mul_inv, neg_inv]
      have hw_ne : w i ≠ 0 := inv_ne_zero (hv_ne i)
      field_simp [hw_ne, huv_ne j i]
      exact (div_self (hv_ne i)).symm
    have hdet1 : (Matrix.of fun i j : Fin (m + 1) ↦
        Complex.exp (-(α j + β i)) / (1 - Complex.exp (-(α j + β i)))).det =
        (∏ i, v i) * C.det * (∏ j, u j) := by
      rw [hM1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
        Matrix.det_diagonal]
    have hdet2 : (Matrix.of fun j i : Fin (m + 1) ↦
        Complex.exp (-(N : ℂ) * (α j + β i)) / (1 - Complex.exp (-(α j + β i)))).det =
        Complex.exp (-(N : ℂ) * ((∑ j, α j) + (∑ i, β i))) * C.det := by
      rw [hM2, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      have hprod_exp : (∏ j, Complex.exp (-(N : ℂ) * α j)) * (∏ i, Complex.exp (-(N : ℂ) * β i)) =
          Complex.exp (-(N : ℂ) * ((∑ j, α j) + (∑ i, β i))) := by
        rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, ← Finset.mul_sum,
          ← Finset.mul_sum, ← mul_add]
      rw [mul_right_comm, hprod_exp]
    have hC_det_sq : C.det ^ 2 = (∏ i, w i) ^ 2 * (Matrix.cauchySubMatrix u w).det ^ 2 := by
      rw [hC_cauchy, Matrix.det_mul, Matrix.det_diagonal, mul_pow, Finset.prod_neg, mul_pow]
      have hsq1 : ((-1 : ℂ) ^ (m + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [Finset.card_univ, Fintype.card_fin, hsq1, one_mul, mul_comm]
    have hnum_sq :
        (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (u j - u i) * (w i - w j)) ^ 2 =
          (∏ x ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag, (u x.1 - u x.2)) *
            (∏ x ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag, (w x.1 - w x.2)) := by
      rw [prod_offDiag_sub_eq_prod_Ioi u, prod_offDiag_sub_eq_prod_Ioi w,
        ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦ by ring
    have hu_off :
        ∏ x ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag, (u x.1 - u x.2) =
          (∏ j, u j) ^ m * ∏ x ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag,
            (1 - Complex.exp (-(α x.1 - α x.2))) := by
      have hpt : ∀ x : Fin (m + 1) × Fin (m + 1), u x.1 - u x.2 =
          (-1 : ℂ) * u x.2 * (1 - Complex.exp (-(α x.1 - α x.2))) := fun x ↦ by
        simp only [u]
        have h : Complex.exp (-α x.2) * Complex.exp (-(α x.1 - α x.2)) = Complex.exp (-α x.1) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [← h]; ring
      simp_rw [hpt, Finset.prod_mul_distrib, prod_offDiag_neg_one, one_mul, prod_offDiag_snd,
        Nat.add_sub_cancel]
    have hw_off :
        ∏ x ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag, (w x.1 - w x.2) =
          (∏ i, w i) ^ m * ∏ x ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag,
            (1 - Complex.exp (-(β x.1 - β x.2))) := by
      have hpt : ∀ x : Fin (m + 1) × Fin (m + 1), w x.1 - w x.2 =
          w x.1 * (1 - Complex.exp (-(β x.1 - β x.2))) := fun x ↦ by
        simp only [w, v, ← Complex.exp_neg, neg_neg]
        have h : Complex.exp (β x.1) * Complex.exp (-(β x.1 - β x.2)) = Complex.exp (β x.2) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [← h]; ring
      simp_rw [hpt, Finset.prod_mul_distrib, prod_offDiag_fst, Nat.add_sub_cancel]
    have hden_sq :
        (∏ j, ∏ i, (u j - w i)) ^ 2 =
          (∏ i, w i) ^ (2 * (m + 1)) * (∏ j, ∏ i, (1 - u j * v i)) ^ 2 := by
      simp_rw [huw_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [mul_pow, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, mul_pow, mul_pow,
        ← pow_mul, ← pow_mul, ← pow_mul]
      have heven : Even ((m + 1) * ((m + 1) * 2)) := ⟨(m + 1) * (m + 1), by ring⟩
      rw [heven.neg_one_pow, one_mul, mul_comm (m + 1) 2]
    have hV_inv : (∏ i, v i) * (∏ i, w i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hv_ne i)
    have hU_prod : ∏ j, ∏ i, (u j * v i) = (∏ j, u j) ^ (m + 1) * (∏ i, v i) ^ (m + 1) := by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_pow]
    have hP_uv_ne : ∏ j, ∏ i, (1 - u j * v i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ huv_ne j i
    have hW_ne : ∏ i, w i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hv_ne i)
    have hPα_ne : ∏ x ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag,
        (1 - Complex.exp (-(α x.1 - α x.2))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun x hx h0 ↦ ?_
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hx
      have h1 : Complex.exp (-(α x.1 - α x.2)) = 1 := (sub_eq_zero.mp h0).symm
      exact hx (hα_exp (by
        calc Complex.exp (-α x.1) = Complex.exp (-α x.2) * Complex.exp (-(α x.1 - α x.2)) := by
              rw [← Complex.exp_add]; congr 1; ring
          _ = Complex.exp (-α x.2) := by rw [h1, mul_one]))
    have hPβ_ne : ∏ x ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag,
        (1 - Complex.exp (-(β x.1 - β x.2))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun x hx h0 ↦ ?_
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hx
      have h1 : Complex.exp (-(β x.1 - β x.2)) = 1 := (sub_eq_zero.mp h0).symm
      exact hx (hβ_exp (by
        calc Complex.exp (-β x.1) = Complex.exp (-β x.2) * Complex.exp (-(β x.1 - β x.2)) := by
              rw [← Complex.exp_add]; congr 1; ring
          _ = Complex.exp (-β x.2) := by rw [h1, mul_one]))
    have hprod_pair :
        (∏ j, ∏ i, (1 - Complex.exp (-(α j + β i)))⁻¹) *
          (∏ j, ∏ i, (1 - Complex.exp (α j + β i))⁻¹) =
        (-1 : ℂ) ^ (m + 1) * ((∏ j, u j) ^ (m + 1) * (∏ i, v i) ^ (m + 1)) /
          (∏ j, ∏ i, (1 - u j * v i)) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      have hinner : ∀ j,
          (∏ i, (1 - Complex.exp (-(α j + β i)))⁻¹) * (∏ i, (1 - Complex.exp (α j + β i))⁻¹) =
          ∏ i, (-(u j * v i) / (1 - u j * v i) ^ 2) := fun j ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h2 : Complex.exp (α j + β i) = (u j * v i)⁻¹ := by
          rw [← hexp_uv j i, ← Complex.exp_neg, neg_neg]
        rw [hexp_uv j i, h2]
        exact inv_one_sub_mul_inv_one_sub_inv (mul_ne_zero (hu_ne j) (hv_ne i))
      simp_rw [hinner, Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_neg]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, neg_one_pow_mul_self, hU_prod]
    have hpow_vw :
        (∏ i, v i) * (∏ i, w i) ^ 2 * (∏ i, w i) ^ m / (∏ i, w i) ^ (2 * (m + 1)) =
          (∏ i, v i) ^ (m + 1) := by
      rw [div_eq_iff (pow_ne_zero _ hW_ne)]
      have h1 : (∏ i, v i) ^ (m + 1) * (∏ i, w i) ^ (2 * (m + 1)) = (∏ i, w i) ^ (m + 1) := by
        conv_lhs =>
          rhs
          rw [show 2 * (m + 1) = (m + 1) + (m + 1) by omega, pow_add]
        rw [← mul_assoc, ← mul_pow, hV_inv, one_pow, one_mul]
      rw [h1]
      calc (∏ i, v i) * (∏ i, w i) ^ 2 * (∏ i, w i) ^ m
          = ((∏ i, v i) * (∏ i, w i)) * ((∏ i, w i) * (∏ i, w i) ^ m) := by ring
        _ = (∏ i, w i) ^ (m + 1) := by rw [hV_inv, one_mul, pow_succ']
    have hcore :
        (-1 : ℂ) ^ (m + 1) * (∏ i, v i) * (∏ j, u j) * C.det ^ 2 =
          ((∏ j, ∏ i, (1 - Complex.exp (-(α j + β i)))⁻¹) *
              (∏ j, ∏ i, (1 - Complex.exp (α j + β i))⁻¹)) /
            ((∏ x ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag,
                (1 - Complex.exp (-(α x.1 - α x.2)))⁻¹) *
              (∏ x ∈ (Finset.univ : Finset (Fin (m + 1))).offDiag,
                (1 - Complex.exp (-(β x.1 - β x.2)))⁻¹)) := by
      rw [hC_det_sq, Matrix.det_cauchySubMatrix huw_ne, div_pow, hnum_sq, hu_off, hw_off,
        hden_sq, hprod_pair]
      simp_rw [Finset.prod_inv_distrib]
      have hpow_u : (∏ j, u j) * (∏ j, u j) ^ m = (∏ j, u j) ^ (m + 1) := (pow_succ' _ _).symm
      rw [← hpow_u, ← hpow_vw]
      field_simp [hW_ne, hP_uv_ne, hPα_ne, hPβ_ne]
    rw [hdet1, hdet2]
    calc (-1 : ℂ) ^ (m + 1) * ((∏ i, v i) * C.det * (∏ j, u j)) *
          (Complex.exp (-(N : ℂ) * ((∑ j, α j) + (∑ i, β i))) * C.det)
        = Complex.exp (-(N : ℂ) * ((∑ j, α j) + (∑ i, β i))) *
            ((-1 : ℂ) ^ (m + 1) * (∏ i, v i) * (∏ j, u j) * C.det ^ 2) := by ring
      _ = _ := by rw [hcore]

private theorem prod_offDiag_equiv {k : ℕ} {S : Finset ℂ} (e : Fin k ≃ S) (f : ℂ → ℂ → ℂ) :
    ∏ x ∈ (Finset.univ : Finset (Fin k)).offDiag, f (e x.1).1 (e x.2).1 =
      ∏ x ∈ S.offDiag, f x.1 x.2 := by
  refine Finset.prod_nbij (fun x ↦ ((e x.1).1, (e x.2).1)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro x hx
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨(e x.1).2, (e x.2).2, fun h ↦ hx (e.injective (Subtype.ext h))⟩
  · intro _ _ _ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (e.injective (Subtype.ext h1)) (e.injective (Subtype.ext h2))
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_offDiag] at hy
    refine ⟨(e.symm ⟨y.1, hy.1⟩, e.symm ⟨y.2, hy.2.1⟩), ?_, by simp⟩
    simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_univ, true_and]
    intro h
    exact hy.2.2 (by simpa using congrArg (fun i ↦ (e i).1) h)

/-- `Finset`-indexed form of `ProbabilityTheory.cauchyDet_cue_prod`, expressing the product of
exponential-shift Cauchy determinants over two equal-cardinality finite subsets
$S, T \subset \mathbb{C}$ independently of the chosen enumerations. -/
theorem cauchyDet_cue_prod_finset (N : ℕ) {k : ℕ} {S T : Finset ℂ}
    (eS : Fin k ≃ S) (eT : Fin k ≃ T)
    (hS : ∀ α ∈ S, 0 < α.re) (hT : ∀ β ∈ T, 0 < β.re)
    (hS_exp : ∀ α₁ ∈ S, ∀ α₂ ∈ S, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂))
    (hT_exp : ∀ β₁ ∈ T, ∀ β₂ ∈ T, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂)) :
    (-1 : ℂ) ^ k *
      (Matrix.of fun i j : Fin k ↦
        Complex.exp (-((eS j).1 + (eT i).1)) / (1 - Complex.exp (-((eS j).1 + (eT i).1)))).det *
      (Matrix.of fun j i : Fin k ↦
        Complex.exp (-(N : ℂ) * ((eS j).1 + (eT i).1)) /
          (1 - Complex.exp (-((eS j).1 + (eT i).1)))).det =
      Complex.exp (-(N : ℂ) * ((∑ α ∈ S, α) + (∑ β ∈ T, β))) *
        (((∏ α ∈ S, ∏ β ∈ T, (1 - Complex.exp (-(α + β)))⁻¹) *
            (∏ α ∈ S.image Neg.neg, ∏ β ∈ T.image Neg.neg,
              (1 - Complex.exp (-(α + β)))⁻¹)) /
          ((∏ x ∈ S.offDiag, (1 - Complex.exp (-(x.1 - x.2)))⁻¹) *
            (∏ x ∈ T.offDiag, (1 - Complex.exp (-(x.1 - x.2)))⁻¹))) := by
  have hS_inj : Function.Injective fun j : Fin k ↦ Complex.exp (-(eS j).1) := fun j₁ j₂ h ↦ by
    by_contra hne
    exact hS_exp _ (eS j₁).2 _ (eS j₂).2 (fun hv ↦ hne (eS.injective (Subtype.ext hv))) h
  have hT_inj : Function.Injective fun i : Fin k ↦ Complex.exp (-(eT i).1) := fun i₁ i₂ h ↦ by
    by_contra hne
    exact hT_exp _ (eT i₁).2 _ (eT i₂).2 (fun hv ↦ hne (eT.injective (Subtype.ext hv))) h
  rw [cauchyDet_cue_prod N (fun j ↦ (eS j).1) (fun i ↦ (eT i).1)
    (fun j ↦ hS _ (eS j).2) (fun i ↦ hT _ (eT i).2) hS_inj hT_inj]
  have hsumS : ∑ j : Fin k, (eS j).1 = ∑ α ∈ S, α := by
    rw [Equiv.sum_comp eS (fun x : S ↦ x.1)]; exact Finset.sum_coe_sort S id
  have hsumT : ∑ i : Fin k, (eT i).1 = ∑ β ∈ T, β := by
    rw [Equiv.sum_comp eT (fun x : T ↦ x.1)]; exact Finset.sum_coe_sort T id
  have hprod1 : ∏ j : Fin k, ∏ i : Fin k, (1 - Complex.exp (-((eS j).1 + (eT i).1)))⁻¹ =
      ∏ α ∈ S, ∏ β ∈ T, (1 - Complex.exp (-(α + β)))⁻¹ := by
    rw [Equiv.prod_comp eS (fun x : S ↦ ∏ i : Fin k, (1 - Complex.exp (-(x.1 + (eT i).1)))⁻¹),
      Finset.prod_coe_sort S (fun α ↦ ∏ i : Fin k, (1 - Complex.exp (-(α + (eT i).1)))⁻¹)]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [Equiv.prod_comp eT (fun y : T ↦ (1 - Complex.exp (-(α + y.1)))⁻¹)]
    exact Finset.prod_coe_sort T (fun β ↦ (1 - Complex.exp (-(α + β)))⁻¹)
  have hprod2 : ∏ j : Fin k, ∏ i : Fin k, (1 - Complex.exp ((eS j).1 + (eT i).1))⁻¹ =
      ∏ α ∈ S.image Neg.neg, ∏ β ∈ T.image Neg.neg, (1 - Complex.exp (-(α + β)))⁻¹ := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
    have hinner : ∀ α ∈ S,
        ∏ β ∈ T.image Neg.neg, (1 - Complex.exp (-(-α + β)))⁻¹ =
        ∏ β ∈ T, (1 - Complex.exp (α + β))⁻¹ := fun α _ ↦ by
      rw [Finset.prod_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
      exact Finset.prod_congr rfl fun β _ ↦ by congr 3; ring
    rw [Finset.prod_congr rfl hinner,
      Equiv.prod_comp eS (fun x : S ↦ ∏ i : Fin k, (1 - Complex.exp (x.1 + (eT i).1))⁻¹),
      Finset.prod_coe_sort S (fun α ↦ ∏ i : Fin k, (1 - Complex.exp (α + (eT i).1))⁻¹)]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [Equiv.prod_comp eT (fun y : T ↦ (1 - Complex.exp (α + y.1))⁻¹)]
    exact Finset.prod_coe_sort T (fun β ↦ (1 - Complex.exp (α + β))⁻¹)
  rw [hsumS, hsumT, hprod1, hprod2,
    prod_offDiag_equiv eS (fun a b ↦ (1 - Complex.exp (-(a - b)))⁻¹),
    prod_offDiag_equiv eT (fun a b ↦ (1 - Complex.exp (-(a - b)))⁻¹)]

end CauchyDeterminant

/-! ### Part 2: Subset-algebra simplification and CUE ratios expansion -/

section RatiosExpansion

private theorem eval_prod_single_mul {α : Type*} [DecidableEq α] {S : Finset α}
    {U : Finset α} (hU : U ⊆ S) (a : SubsetAlgebra S) {J : Finset α} (hUJ : U ⊆ J) :
    ((∏ x ∈ U, SubsetAlgebra.single S x) * a).eval J = a.eval (J \ U) := by
  induction U using Finset.induction_on generalizing J with
  | empty => simp
  | insert x U' hx ih =>
    have hxS : x ∈ S := hU (Finset.mem_insert_self x U')
    have hU'S : U' ⊆ S := Finset.Subset.trans (Finset.subset_insert x U') hU
    have hxJ : x ∈ J := hUJ (Finset.mem_insert_self x U')
    have hU'J : U' ⊆ J.erase x := fun y hy ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hx (h ▸ hy), hUJ (Finset.mem_insert_of_mem hy)⟩
    rw [Finset.prod_insert hx, mul_assoc, eval_single_mul hxS,
      ite_eq_left_iff.mpr (fun h ↦ (h hxJ).elim), ih hU'S hU'J]
    congr 1; ext y
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]; tauto

private theorem prod_single_mul_prod_one_add {α : Type*}
    (S U K : Finset α) (hKU : K ⊆ U) (c : α → ℂ) :
    (∏ x ∈ U, SubsetAlgebra.single S x) *
      (∏ x ∈ K, (1 + c x • SubsetAlgebra.single S x)) =
      ∏ x ∈ U, SubsetAlgebra.single S x := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert x K' hx ih =>
    have hxU : x ∈ U := hKU (Finset.mem_insert_self x K')
    rw [Finset.prod_insert hx, ← mul_assoc]
    have h1 : SubsetAlgebra.single S x * (1 + c x • SubsetAlgebra.single S x) =
        SubsetAlgebra.single S x := by
      rw [mul_add, mul_one, mul_smul_comm, SubsetAlgebra.single_mul_single, smul_zero, add_zero]
    have hstep : (∏ y ∈ U, SubsetAlgebra.single S y) * (1 + c x • SubsetAlgebra.single S x) =
        ∏ y ∈ U, SubsetAlgebra.single S y := by
      rw [← Finset.mul_prod_erase U _ hxU]
      calc SubsetAlgebra.single S x * (∏ y ∈ U.erase x, SubsetAlgebra.single S y) *
            (1 + c x • SubsetAlgebra.single S x)
          = (SubsetAlgebra.single S x * (1 + c x • SubsetAlgebra.single S x)) *
              (∏ y ∈ U.erase x, SubsetAlgebra.single S y) := by ring
        _ = _ := by rw [h1]
    rw [hstep, ih (Finset.Subset.trans (Finset.subset_insert x K') hKU)]

private theorem prod_one_add_smul_single_same {α ι : Type*} (S : Finset α) (x : α)
    (I : Finset ι) (c : ι → ℂ) :
    ∏ i ∈ I, (1 + c i • SubsetAlgebra.single S x) =
      1 + (∑ i ∈ I, c i) • SubsetAlgebra.single S x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I' hi ih =>
    rw [Finset.prod_insert hi, ih, Finset.sum_insert hi]
    have hsq : (c i • SubsetAlgebra.single S x) *
        ((∑ j ∈ I', c j) • SubsetAlgebra.single S x) = 0 := by
      rw [smul_mul_smul_comm, SubsetAlgebra.single_mul_single, smul_zero]
    calc (1 + c i • SubsetAlgebra.single S x) * (1 + (∑ j ∈ I', c j) • SubsetAlgebra.single S x)
        = 1 + (c i • SubsetAlgebra.single S x + (∑ j ∈ I', c j) • SubsetAlgebra.single S x) +
            (c i • SubsetAlgebra.single S x) * ((∑ j ∈ I', c j) • SubsetAlgebra.single S x) := by
              ring
      _ = 1 + (c i + ∑ j ∈ I', c j) • SubsetAlgebra.single S x := by
            rw [hsq, add_zero, ← add_smul]

private theorem one_add_smul_single_eq_subExp {α : Type*} (S : Finset α) (x : α) (c : ℂ) :
    1 + c • SubsetAlgebra.single S x = SubsetAlgebra.subExp S (c • SubsetAlgebra.single S x) := by
  rw [SubsetAlgebra.subExp_def]
  have hsq : (c • SubsetAlgebra.single S x) ^ 2 = 0 := by
    rw [sq, smul_mul_smul_comm, SubsetAlgebra.single_mul_single, smul_zero]
  have hpow_ge : ∀ m, 2 ≤ m → (c • SubsetAlgebra.single S x) ^ m = 0 := fun m hm ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, hsq, zero_mul]
  cases hcard : S.card with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have hsing : SubsetAlgebra.single (∅ : Finset α) x = 0 := SubsetAlgebra.ext_eval fun I hI ↦ by
      rw [Finset.subset_empty.mp hI]; simp
    simp [hsing]
  | succ n =>
    have hrange : Finset.range (n + 1 + 1) = insert 0 (insert 1 (Finset.Ico 2 (n + 2))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : ∑ m ∈ Finset.Ico 2 (n + 2),
        ((m.factorial : ℂ)⁻¹) • (c • SubsetAlgebra.single S x) ^ m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by rw [hpow_ge m (Finset.mem_Ico.mp hm).1, smul_zero]
    rw [hrest, add_zero]; simp

private theorem prod_subExp_eq_subExp_sum {α ι : Type*} (S : Finset α) (I : Finset ι)
    (f : ι → SubsetAlgebra S) (hf : ∀ i ∈ I, (f i).eval ∅ = 0) :
    ∏ i ∈ I, SubsetAlgebra.subExp S (f i) = SubsetAlgebra.subExp S (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [SubsetAlgebra.subExp_zero]
  | insert i I' hi ih =>
    have hfi : (f i).eval ∅ = 0 := hf i (Finset.mem_insert_self i I')
    have hfI' : ∀ j ∈ I', (f j).eval ∅ = 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum0 : (∑ j ∈ I', f j).eval ∅ = 0 := by
      rw [SubsetAlgebra.eval_sum]; exact Finset.sum_eq_zero hfI'
    rw [Finset.prod_insert hi, ih hfI', Finset.sum_insert hi, SubsetAlgebra.subExp_add hfi hsum0]

private theorem prod_single_mul_prod_split {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S U : Finset α) (J K L : Finset β) (inj : β → α) (hinj : Function.Injective inj)
    (hJ : J = K ∪ L) (hdisj : Disjoint K L) (hKU : K.image inj ⊆ U) (c : β → ℂ) :
    (∏ x ∈ U, SubsetAlgebra.single S x) * (∏ b ∈ J, (1 + c b • SubsetAlgebra.single S (inj b))) =
      (∏ x ∈ U, SubsetAlgebra.single S x) *
        (∏ b ∈ L, (1 + c b • SubsetAlgebra.single S (inj b))) := by
  classical
  rw [hJ, Finset.prod_union hdisj, ← mul_assoc]
  congr 1
  have himg : ∏ b ∈ K, (1 + c b • SubsetAlgebra.single S (inj b)) =
      ∏ x ∈ K.image inj,
        (1 + (if h : ∃ b, inj b = x then c h.choose else 0) • SubsetAlgebra.single S x) := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    split_ifs with hex
    · rw [hinj hex.choose_spec]
    · exact (hex ⟨b, rfl⟩).elim
  rw [himg]
  exact prod_single_mul_prod_one_add S U (K.image inj) hKU _

private theorem prod_mul_replace {α ι : Type*} {S : Finset α} (P : SubsetAlgebra S)
    (I : Finset ι) (f g : ι → SubsetAlgebra S) (hfg : ∀ i ∈ I, P * f i = P * g i) :
    P * ∏ i ∈ I, f i = P * ∏ i ∈ I, g i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I' hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← mul_assoc,
      hfg i (Finset.mem_insert_self i I')]
    calc P * g i * ∏ j ∈ I', f j = g i * (P * ∏ j ∈ I', f j) := by ring
      _ = g i * (P * ∏ j ∈ I', g j) := by rw [ih fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)]
      _ = P * (g i * ∏ j ∈ I', g j) := by ring

private theorem prod_linear_combine {α β γ : Type*} (S : Finset α) (L : Finset β)
    (I₁ : Finset β) (I₂ : Finset γ) (inj : β → α) (c₁ : β → β → ℂ) (c₂ : γ → β → ℂ) :
    (∏ a ∈ I₁, ∏ x ∈ L, (1 + c₁ a x • SubsetAlgebra.single S (inj x))) *
      (∏ b ∈ I₂, ∏ x ∈ L, (1 - c₂ b x • SubsetAlgebra.single S (inj x))) =
      SubsetAlgebra.subExp S (∑ x ∈ L,
        ((∑ a ∈ I₁, c₁ a x) - (∑ b ∈ I₂, c₂ b x)) • SubsetAlgebra.single S (inj x)) := by
  rw [Finset.prod_comm (s := I₁) (t := L), Finset.prod_comm (s := I₂) (t := L),
    ← Finset.prod_mul_distrib, ← prod_subExp_eq_subExp_sum S L]
  · refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [prod_one_add_smul_single_same]
    have h2 : ∏ b ∈ I₂, (1 - c₂ b x • SubsetAlgebra.single S (inj x)) =
        1 + (-(∑ b ∈ I₂, c₂ b x)) • SubsetAlgebra.single S (inj x) := by
      have h := prod_one_add_smul_single_same S (inj x) I₂ (fun b ↦ -c₂ b x)
      simpa [sub_eq_add_neg, neg_smul, Finset.sum_neg_distrib] using h
    rw [h2, ← one_add_smul_single_eq_subExp]
    have hsq : ((∑ a ∈ I₁, c₁ a x) • SubsetAlgebra.single S (inj x)) *
        ((-(∑ b ∈ I₂, c₂ b x)) • SubsetAlgebra.single S (inj x)) = 0 := by
      rw [smul_mul_smul_comm, SubsetAlgebra.single_mul_single, smul_zero]
    calc (1 + (∑ a ∈ I₁, c₁ a x) • SubsetAlgebra.single S (inj x)) *
          (1 + (-(∑ b ∈ I₂, c₂ b x)) • SubsetAlgebra.single S (inj x))
        = 1 + ((∑ a ∈ I₁, c₁ a x) • SubsetAlgebra.single S (inj x) +
            (-(∑ b ∈ I₂, c₂ b x)) • SubsetAlgebra.single S (inj x)) +
          ((∑ a ∈ I₁, c₁ a x) • SubsetAlgebra.single S (inj x)) *
            ((-(∑ b ∈ I₂, c₂ b x)) • SubsetAlgebra.single S (inj x)) := by ring
      _ = 1 + ((∑ a ∈ I₁, c₁ a x) - ∑ b ∈ I₂, c₂ b x) • SubsetAlgebra.single S (inj x) := by
            rw [hsq, add_zero, ← add_smul, ← sub_eq_add_neg]
  · intro x _; simp

private theorem prod_cueCoeff_simplify
    (A B S T : Finset ℂ) (hSA : S ⊆ A) (hTB : T ⊆ B) (hcard : S.card = T.card) :
    let S_all := A.image Sum.inl ∪ B.image Sum.inr
    let K : ℂ → ℂ := fun z ↦ -Complex.exp (-z) / (1 - Complex.exp (-z))
    (∏ α ∈ S, cueCoeffA A B α) * (∏ β ∈ T, cueCoeffB A B β) =
      (∏ x ∈ S.image Sum.inl ∪ T.image Sum.inr, SubsetAlgebra.single S_all x) *
        SubsetAlgebra.subExp S_all
          ((∑ α ∈ A \ S, ((∑ αhat ∈ S, K (α - αhat)) - ∑ βhat ∈ T, K (α + βhat)) •
              SubsetAlgebra.single S_all (Sum.inl α)) +
            (∑ β ∈ B \ T, ((∑ βhat ∈ T, K (β - βhat)) - ∑ αhat ∈ S, K (β + αhat)) •
              SubsetAlgebra.single S_all (Sum.inr β))) := by
  intro S_all K
  let U : Finset (ℂ ⊕ ℂ) := S.image Sum.inl ∪ T.image Sum.inr
  let P_U : SubsetAlgebra S_all := ∏ x ∈ U, SubsetAlgebra.single S_all x
  have hneg_cancel :
      (∏ α ∈ S, -SubsetAlgebra.single S_all (Sum.inl α)) *
        (∏ β ∈ T, -SubsetAlgebra.single S_all (Sum.inr β)) = P_U := by
    have hdisj_ST : Disjoint (S.image Sum.inl) (T.image Sum.inr) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h2⟩
        exact Sum.inl_ne_inr h2.symm
    have hP_U : P_U = (∏ α ∈ S, SubsetAlgebra.single S_all (Sum.inl α)) *
        (∏ β ∈ T, SubsetAlgebra.single S_all (Sum.inr β)) := by
      simp only [P_U, U]
      rw [Finset.prod_union hdisj_ST, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    rw [Finset.prod_neg, Finset.prod_neg, hcard, hP_U]
    calc (-1 : SubsetAlgebra S_all) ^ T.card * (∏ α ∈ S, SubsetAlgebra.single S_all (Sum.inl α)) *
          ((-1 : SubsetAlgebra S_all) ^ T.card * (∏ β ∈ T, SubsetAlgebra.single S_all (Sum.inr β)))
        = ((-1 : SubsetAlgebra S_all) ^ T.card * (-1 : SubsetAlgebra S_all) ^ T.card) *
            ((∏ α ∈ S, SubsetAlgebra.single S_all (Sum.inl α)) *
              (∏ β ∈ T, SubsetAlgebra.single S_all (Sum.inr β))) := by ring
      _ = _ := by rw [← mul_pow]; simp
  have herase_split : ∀ {X Y : Finset ℂ} {x₀ : ℂ}, Y ⊆ X → x₀ ∈ Y →
      X.erase x₀ = (Y.erase x₀) ∪ (X \ Y) := fun {_ Y _} hYX hx₀ ↦ by
    ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun ⟨hne, hxX⟩ ↦ if hxY : x ∈ Y then Or.inl ⟨hne, hxY⟩ else Or.inr ⟨hxX, hxY⟩,
      fun h ↦ h.elim (fun ⟨hne, hxY⟩ ↦ ⟨hne, hYX hxY⟩)
        (fun ⟨hxX, hxY⟩ ↦ ⟨fun h ↦ hxY (h ▸ hx₀), hxX⟩)⟩
  have hkill_B : ∀ αhat ∈ S,
      P_U * (∏ β ∈ B, (1 - K (αhat + β) • SubsetAlgebra.single S_all (Sum.inr β))) =
      P_U * (∏ β ∈ B \ T, (1 - K (αhat + β) • SubsetAlgebra.single S_all (Sum.inr β))) :=
    fun αhat _ ↦ by
      simpa [sub_eq_add_neg, neg_smul] using
        prod_single_mul_prod_split S_all U B T (B \ T) Sum.inr Sum.inr_injective
          (Finset.union_sdiff_of_subset hTB).symm Finset.disjoint_sdiff Finset.subset_union_right
          (fun β ↦ -K (αhat + β))
  have hkill_A : ∀ βhat ∈ T,
      P_U * (∏ α ∈ A, (1 - K (α + βhat) • SubsetAlgebra.single S_all (Sum.inl α))) =
      P_U * (∏ α ∈ A \ S, (1 - K (α + βhat) • SubsetAlgebra.single S_all (Sum.inl α))) :=
    fun βhat _ ↦ by
      simpa [sub_eq_add_neg, neg_smul] using
        prod_single_mul_prod_split S_all U A S (A \ S) Sum.inl Sum.inl_injective
          (Finset.union_sdiff_of_subset hSA).symm Finset.disjoint_sdiff Finset.subset_union_left
          (fun α ↦ -K (α + βhat))
  have hkill_Ae : ∀ αhat ∈ S,
      P_U * (∏ α' ∈ A.erase αhat, (1 + K (α' - αhat) • SubsetAlgebra.single S_all (Sum.inl α'))) =
      P_U * (∏ α' ∈ A \ S, (1 + K (α' - αhat) • SubsetAlgebra.single S_all (Sum.inl α'))) :=
    fun αhat hαhat ↦ prod_single_mul_prod_split S_all U (A.erase αhat) (S.erase αhat) (A \ S)
      Sum.inl Sum.inl_injective (herase_split hSA hαhat)
      (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h1))
      (Finset.Subset.trans (Finset.image_subset_image (Finset.erase_subset αhat S))
        Finset.subset_union_left) _
  have hkill_Be : ∀ βhat ∈ T,
      P_U * (∏ β' ∈ B.erase βhat, (1 + K (β' - βhat) • SubsetAlgebra.single S_all (Sum.inr β'))) =
      P_U * (∏ β' ∈ B \ T, (1 + K (β' - βhat) • SubsetAlgebra.single S_all (Sum.inr β'))) :=
    fun βhat hβhat ↦ prod_single_mul_prod_split S_all U (B.erase βhat) (T.erase βhat) (B \ T)
      Sum.inr Sum.inr_injective (herase_split hTB hβhat)
      (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h1))
      (Finset.Subset.trans (Finset.image_subset_image (Finset.erase_subset βhat T))
        Finset.subset_union_right) _
  let F1 := ∏ α ∈ S, ∏ β ∈ B, (1 - K (α + β) • SubsetAlgebra.single S_all (Sum.inr β))
  let F1' := ∏ α ∈ S, ∏ β ∈ B \ T, (1 - K (α + β) • SubsetAlgebra.single S_all (Sum.inr β))
  let F2 := ∏ α ∈ S, ∏ α' ∈ A.erase α, (1 + K (α' - α) • SubsetAlgebra.single S_all (Sum.inl α'))
  let F2' := ∏ α ∈ S, ∏ α' ∈ A \ S, (1 + K (α' - α) • SubsetAlgebra.single S_all (Sum.inl α'))
  let F3 := ∏ β ∈ T, ∏ α ∈ A, (1 - K (α + β) • SubsetAlgebra.single S_all (Sum.inl α))
  let F3' := ∏ β ∈ T, ∏ α ∈ A \ S, (1 - K (α + β) • SubsetAlgebra.single S_all (Sum.inl α))
  let F4 := ∏ β ∈ T, ∏ β' ∈ B.erase β, (1 + K (β' - β) • SubsetAlgebra.single S_all (Sum.inr β'))
  let F4' := ∏ β ∈ T, ∏ β' ∈ B \ T, (1 + K (β' - β) • SubsetAlgebra.single S_all (Sum.inr β'))
  have hlhs : (∏ α ∈ S, cueCoeffA A B α) * (∏ β ∈ T, cueCoeffB A B β) =
      P_U * (F2' * F3') * (F4' * F1') := by
    simp_rw [cueCoeffA_def, cueCoeffB_def, Finset.prod_mul_distrib]
    change (((∏ α ∈ S, -SubsetAlgebra.single S_all (Sum.inl α)) * F1 * F2) *
      ((∏ β ∈ T, -SubsetAlgebra.single S_all (Sum.inr β)) * F3 * F4)) = _
    calc ((∏ α ∈ S, -SubsetAlgebra.single S_all (Sum.inl α)) * F1 * F2) *
          ((∏ β ∈ T, -SubsetAlgebra.single S_all (Sum.inr β)) * F3 * F4)
        = (P_U * F1) * F2 * F3 * F4 := by rw [← hneg_cancel]; ring
      _ = F1' * (P_U * F2) * F3 * F4 := by rw [prod_mul_replace P_U S _ _ hkill_B]; ring
      _ = F1' * F2' * (P_U * F3) * F4 := by rw [prod_mul_replace P_U S _ _ hkill_Ae]; ring
      _ = F1' * F2' * F3' * (P_U * F4) := by rw [prod_mul_replace P_U T _ _ hkill_A]; ring
      _ = P_U * (F2' * F3') * (F4' * F1') := by rw [prod_mul_replace P_U T _ _ hkill_Be]; ring
  have hF23 : F2' * F3' = SubsetAlgebra.subExp S_all (∑ α ∈ A \ S,
      ((∑ αhat ∈ S, K (α - αhat)) - ∑ βhat ∈ T, K (α + βhat)) •
        SubsetAlgebra.single S_all (Sum.inl α)) :=
    prod_linear_combine S_all (A \ S) S T Sum.inl (fun αhat α ↦ K (α - αhat))
      (fun βhat α ↦ K (α + βhat))
  have hF41 : F4' * F1' = SubsetAlgebra.subExp S_all (∑ β ∈ B \ T,
      ((∑ βhat ∈ T, K (β - βhat)) - ∑ αhat ∈ S, K (β + αhat)) •
        SubsetAlgebra.single S_all (Sum.inr β)) := by
    have hF1'_comm : F1' = ∏ αhat ∈ S, ∏ β ∈ B \ T,
        (1 - K (β + αhat) • SubsetAlgebra.single S_all (Sum.inr β)) :=
      Finset.prod_congr rfl fun αhat _ ↦ Finset.prod_congr rfl fun β _ ↦ by rw [add_comm αhat β]
    rw [hF1'_comm]
    exact prod_linear_combine S_all (B \ T) T S Sum.inr (fun βhat β ↦ K (β - βhat))
      (fun αhat β ↦ K (β + αhat))
  have hsumA0 : (∑ α ∈ A \ S, ((∑ αhat ∈ S, K (α - αhat)) - ∑ βhat ∈ T, K (α + βhat)) •
      SubsetAlgebra.single S_all (Sum.inl α)).eval ∅ = 0 := by
    rw [SubsetAlgebra.eval_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
  have hsumB0 : (∑ β ∈ B \ T, ((∑ βhat ∈ T, K (β - βhat)) - ∑ αhat ∈ S, K (β + αhat)) •
      SubsetAlgebra.single S_all (Sum.inr β)).eval ∅ = 0 := by
    rw [SubsetAlgebra.eval_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
  rw [hlhs, hF23, hF41, SubsetAlgebra.subExp_add hsumA0 hsumB0, mul_assoc]

private theorem eval_single_mul_single_of_ne {α : Type*} [DecidableEq α] {S : Finset α}
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (W : Finset α) :
    (SubsetAlgebra.single S x * SubsetAlgebra.single S y).eval W =
      if W = {x, y} then 1 else 0 := by
  rw [eval_single_mul hx, SubsetAlgebra.eval_single_of_mem hy]
  by_cases hW : W = {x, y}
  · subst hW
    simp [Finset.erase_insert (Finset.notMem_singleton.mpr hne)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hW h).elim)]
    split_ifs with hxW hWy
    · exact (hW (by rw [← Finset.insert_erase hxW, hWy])).elim
    · rfl
    · rfl

private theorem eval_szego_add_lin_eq_H
    (A B S T : Finset ℂ) (H : Finset ℂ → Finset ℂ → Finset (ℂ ⊕ ℂ) → ℂ)
    (hH_pair : ∀ S T α β, H S T {Sum.inl α, Sum.inr β} =
      Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) ^ 2)
    (hH_other : ∀ S T W, (∀ α, W ≠ {Sum.inl α}) → (∀ β, W ≠ {Sum.inr β}) →
      (∀ α β, W ≠ {Sum.inl α, Sum.inr β}) → H S T W = 0)
    {W : Finset (ℂ ⊕ ℂ)} (hW : W ⊆ (A \ S).image Sum.inl ∪ (B \ T).image Sum.inr) :
    let S_all := A.image Sum.inl ∪ B.image Sum.inr
    ((∑ α ∈ A, ∑ β ∈ B, (Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) ^ 2) •
        (SubsetAlgebra.single S_all (Sum.inl α) * SubsetAlgebra.single S_all (Sum.inr β))) +
      ((∑ α ∈ A \ S, H S T {Sum.inl α} • SubsetAlgebra.single S_all (Sum.inl α)) +
        (∑ β ∈ B \ T, H S T {Sum.inr β} • SubsetAlgebra.single S_all (Sum.inr β)))).eval W =
      H S T W := by
  intro S_all
  have hsum_eq : ∀ {ι : Type} (I : Finset ι) (f : ι → Finset (ℂ ⊕ ℂ)) (c : ι → ℂ) {i₀ : ι},
      Function.Injective f → i₀ ∈ I → W = f i₀ →
      ∑ i ∈ I, c i * (if W = f i then (1 : ℂ) else 0) = c i₀ :=
    fun {_} I f c {_} hf hi₀ hW₀ ↦ by
      rw [Finset.sum_eq_single _ (fun i _ hne ↦ by
        simp [show W ≠ f i from fun heq ↦ hne (hf (hW₀.symm.trans heq)).symm])
        (fun h ↦ (h hi₀).elim)]
      simp [hW₀]
  have hsum_zero : ∀ {ι : Type} (I : Finset ι) (f : ι → Finset (ℂ ⊕ ℂ)) (c : ι → ℂ),
      (∀ i ∈ I, W ≠ f i) → ∑ i ∈ I, c i * (if W = f i then (1 : ℂ) else 0) = 0 :=
    fun {_} I f c hne ↦ Finset.sum_eq_zero fun i hi ↦ by simp [hne i hi]
  rw [SubsetAlgebra.eval_add, SubsetAlgebra.eval_add,
    SubsetAlgebra.eval_sum, SubsetAlgebra.eval_sum, SubsetAlgebra.eval_sum]
  have hLszego :
      ∑ α ∈ A, (∑ β ∈ B, (Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) ^ 2) •
        (SubsetAlgebra.single S_all (Sum.inl α) * SubsetAlgebra.single S_all (Sum.inr β))).eval W =
      ∑ p ∈ A ×ˢ B, (Complex.exp (-(p.1 + p.2)) / (1 - Complex.exp (-(p.1 + p.2))) ^ 2) *
        (if W = {Sum.inl p.1, Sum.inr p.2} then 1 else 0) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [SubsetAlgebra.eval_sum]
    exact Finset.sum_congr rfl fun β hβ ↦ by
      rw [SubsetAlgebra.eval_smul, eval_single_mul_single_of_ne
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hα))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hβ)) Sum.inl_ne_inr]
  have hLinA :
      ∑ α ∈ A \ S, (H S T {Sum.inl α} • SubsetAlgebra.single S_all (Sum.inl α)).eval W =
      ∑ α ∈ A \ S, H S T {Sum.inl α} * (if W = {Sum.inl α} then 1 else 0) :=
    Finset.sum_congr rfl fun α hα ↦ by
      rw [SubsetAlgebra.eval_smul, SubsetAlgebra.eval_single_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hα).1))]
  have hLinB :
      ∑ β ∈ B \ T, (H S T {Sum.inr β} • SubsetAlgebra.single S_all (Sum.inr β)).eval W =
      ∑ β ∈ B \ T, H S T {Sum.inr β} * (if W = {Sum.inr β} then 1 else 0) :=
    Finset.sum_congr rfl fun β hβ ↦ by
      rw [SubsetAlgebra.eval_smul, SubsetAlgebra.eval_single_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hβ).1))]
  have hinj_pair : Function.Injective fun p : ℂ × ℂ ↦
      ({Sum.inl p.1, Sum.inr p.2} : Finset (ℂ ⊕ ℂ)) := fun p q h ↦ by
    dsimp only at h
    have h1 : Sum.inl p.1 ∈ ({Sum.inl q.1, Sum.inr q.2} : Finset (ℂ ⊕ ℂ)) := h ▸ by simp
    have h2 : Sum.inr p.2 ∈ ({Sum.inl q.1, Sum.inr q.2} : Finset (ℂ ⊕ ℂ)) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, or_false, false_or] at h1 h2
    exact Prod.ext h1 h2
  have hinj_inl : Function.Injective fun α : ℂ ↦ ({Sum.inl α} : Finset (ℂ ⊕ ℂ)) :=
    fun _ _ h ↦ Sum.inl.inj (Finset.singleton_injective h)
  have hinj_inr : Function.Injective fun β : ℂ ↦ ({Sum.inr β} : Finset (ℂ ⊕ ℂ)) :=
    fun _ _ h ↦ Sum.inr.inj (Finset.singleton_injective h)
  rw [hLszego, hLinA, hLinB]
  by_cases h1 : ∃ α, W = {Sum.inl α}
  · rcases h1 with ⟨α₀, rfl⟩
    have hα₀ : α₀ ∈ A \ S := by
      have hmem := hW (Finset.mem_singleton_self (Sum.inl α₀))
      simp only [Finset.mem_union, Finset.mem_image, Sum.inl.injEq,
        reduceCtorEq, and_false, exists_false, or_false] at hmem
      rcases hmem with ⟨α', hα', rfl⟩; exact hα'
    rw [hsum_zero (A ×ˢ B) _ _ (fun p _ hp ↦ by
          have : Sum.inr p.2 ∈ ({Sum.inl α₀} : Finset (ℂ ⊕ ℂ)) := hp ▸ by simp
          simp at this),
        hsum_eq (A \ S) _ _ hinj_inl hα₀ rfl,
        hsum_zero (B \ T) _ _ (fun β _ hb ↦ by
          have : Sum.inr β ∈ ({Sum.inl α₀} : Finset (ℂ ⊕ ℂ)) := hb ▸ by simp
          simp at this),
        zero_add, add_zero]
  · by_cases h2 : ∃ β, W = {Sum.inr β}
    · rcases h2 with ⟨β₀, rfl⟩
      have hβ₀ : β₀ ∈ B \ T := by
        have hmem := hW (Finset.mem_singleton_self (Sum.inr β₀))
        simp only [Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
          exists_false, false_or, Sum.inr.injEq] at hmem
        rcases hmem with ⟨β', hβ', rfl⟩; exact hβ'
      rw [hsum_zero (A ×ˢ B) _ _ (fun p _ hp ↦ by
            have : Sum.inl p.1 ∈ ({Sum.inr β₀} : Finset (ℂ ⊕ ℂ)) := hp ▸ by simp
            simp at this),
          hsum_zero (A \ S) _ _ (fun α _ ha ↦ by
            have : Sum.inl α ∈ ({Sum.inr β₀} : Finset (ℂ ⊕ ℂ)) := ha ▸ by simp
            simp at this),
          hsum_eq (B \ T) _ _ hinj_inr hβ₀ rfl,
          zero_add, zero_add]
    · by_cases h3 : ∃ α β, W = {Sum.inl α, Sum.inr β}
      · rcases h3 with ⟨α₀, β₀, rfl⟩
        have hα₀ : α₀ ∈ A := by
          have hmem := hW (by simp : Sum.inl α₀ ∈ ({Sum.inl α₀, Sum.inr β₀} : Finset (ℂ ⊕ ℂ)))
          simp only [Finset.mem_union, Finset.mem_image, Sum.inl.injEq,
            reduceCtorEq, and_false, exists_false, or_false] at hmem
          rcases hmem with ⟨α', hα', rfl⟩; exact (Finset.mem_sdiff.mp hα').1
        have hβ₀ : β₀ ∈ B := by
          have hmem := hW (by simp : Sum.inr β₀ ∈ ({Sum.inl α₀, Sum.inr β₀} : Finset (ℂ ⊕ ℂ)))
          simp only [Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, false_or, Sum.inr.injEq] at hmem
          rcases hmem with ⟨β', hβ', rfl⟩; exact (Finset.mem_sdiff.mp hβ').1
        rw [hsum_eq (A ×ˢ B) _ _ (i₀ := (α₀, β₀)) hinj_pair (Finset.mem_product.mpr ⟨hα₀, hβ₀⟩) rfl,
          hsum_zero (A \ S) _ _ (fun α _ h ↦ h1 ⟨α, h⟩),
          hsum_zero (B \ T) _ _ (fun β _ h ↦ h2 ⟨β, h⟩),
          hH_pair, add_zero, add_zero]
      · push Not at h1 h2 h3
        rw [hsum_zero (A ×ˢ B) _ _ (fun p _ h ↦ h3 p.1 p.2 h),
          hsum_zero (A \ S) _ _ (fun α _ h ↦ h1 α h),
          hsum_zero (B \ T) _ _ (fun β _ h ↦ h2 β h),
          hH_other S T W h1 h2 h3, add_zero, add_zero]

private theorem det_one_sub_cueHankel_eq_sum
    (N : ℕ) (A B : Finset ℂ)
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    (hA_exp : ∀ α₁ ∈ A, ∀ α₂ ∈ A, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂))
    (hB_exp : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂)) :
    (1 - (Matrix.of fun (β : B) (α : A) ↦
        (Complex.exp (-(α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) • cueCoeffA A B α.1) *
      (Matrix.of fun (α : A) (β : B) ↦
        (Complex.exp (-(N : ℂ) * (α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) •
          cueCoeffB A B β.1)).det =
      ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
        if S.card = T.card then
          (Complex.exp (-(N : ℂ) * ((∑ α ∈ S, α) + (∑ β ∈ T, β))) *
            (((∏ α ∈ S, ∏ β ∈ T, (1 - Complex.exp (-(α + β)))⁻¹) *
                (∏ α ∈ S.image Neg.neg, ∏ β ∈ T.image Neg.neg,
                  (1 - Complex.exp (-(α + β)))⁻¹)) /
              ((∏ x ∈ S.offDiag, (1 - Complex.exp (-(x.1 - x.2)))⁻¹) *
                (∏ x ∈ T.offDiag, (1 - Complex.exp (-(x.1 - x.2)))⁻¹)))) •
          ((∏ α ∈ S, cueCoeffA A B α) * (∏ β ∈ T, cueCoeffB A B β))
        else 0 := by
  let S_all := A.image Sum.inl ∪ B.image Sum.inr
  let P : Matrix B A (SubsetAlgebra S_all) := Matrix.of fun β α ↦
    (Complex.exp (-(α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) • cueCoeffA A B α.1
  let Q : Matrix A B (SubsetAlgebra S_all) := Matrix.of fun α β ↦
    (Complex.exp (-(N : ℂ) * (α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) • cueCoeffB A B β.1
  let cScalar : Finset ℂ → Finset ℂ → ℂ := fun S T ↦
    Complex.exp (-(N : ℂ) * ((∑ α ∈ S, α) + (∑ β ∈ T, β))) *
      (((∏ α ∈ S, ∏ β ∈ T, (1 - Complex.exp (-(α + β)))⁻¹) *
          (∏ α ∈ S.image Neg.neg, ∏ β ∈ T.image Neg.neg,
            (1 - Complex.exp (-(α + β)))⁻¹)) /
        ((∏ x ∈ S.offDiag, (1 - Complex.exp (-(x.1 - x.2)))⁻¹) *
          (∏ x ∈ T.offDiag, (1 - Complex.exp (-(x.1 - x.2)))⁻¹)))
  change (1 - P * Q).det =
    ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
      if S.card = T.card then
        cScalar S T • ((∏ α ∈ S, cueCoeffA A B α) * (∏ β ∈ T, cueCoeffB A B β))
      else 0
  rw [sub_eq_add_neg, PaperLib.Matrix.det_one_add_eq_sum_powerset]
  have hneg_sub : ∀ T' : Finset B,
      ((-(P * Q)).submatrix (Subtype.val : T' → B) (Subtype.val : T' → B)).det =
      (-1 : SubsetAlgebra S_all) ^ T'.card *
        ((P * Q).submatrix (Subtype.val : T' → B) (Subtype.val : T' → B)).det := fun T' ↦ by
    have h : (-(P * Q)).submatrix (Subtype.val : T' → B) (Subtype.val : T' → B) =
        -((P * Q).submatrix (Subtype.val : T' → B) (Subtype.val : T' → B)) := rfl
    rw [h, Matrix.det_neg, Fintype.card_coe]
  simp_rw [hneg_sub]
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  have hterm_T' : ∀ T' : Finset B,
      (-1 : SubsetAlgebra S_all) ^ T'.card *
        ((P * Q).submatrix (Subtype.val : T' → B) (Subtype.val : T' → B)).det =
      ∑ S ∈ A.powersetCard T'.card,
        cScalar S (T'.map ⟨Subtype.val, Subtype.val_injective⟩) •
          ((∏ α ∈ S, cueCoeffA A B α) *
            (∏ β ∈ T'.map ⟨Subtype.val, Subtype.val_injective⟩, cueCoeffB A B β)) := fun T' ↦ by
    let T : Finset ℂ := T'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hT_sub : T ⊆ B := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨b, _, rfl⟩; exact b.2
    let k := T'.card
    let eT' : Fin k ≃ T' := (Fintype.equivFinOfCardEq (Fintype.card_coe T')).symm
    let eT : Fin k ≃ T := eT'.trans
      { toFun := fun b ↦ ⟨b.1.1, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, hT_sub x.2⟩, by
          rcases Finset.mem_map.mp x.2 with ⟨b, hb, hbx⟩
          exact (Subtype.ext hbx : b = ⟨x.1, hT_sub x.2⟩) ▸ hb⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
    have hPQ_reidx :
        ((P * Q).submatrix (Subtype.val : T' → B) (Subtype.val : T' → B)).det =
        ((P.submatrix (fun i : Fin k ↦ (eT' i).1) eA) *
          (Q.submatrix eA (fun i : Fin k ↦ (eT' i).1))).det := by
      have heq :
          (P.submatrix (fun i : Fin k ↦ (eT' i).1) eA) *
            (Q.submatrix eA (fun i : Fin k ↦ (eT' i).1)) =
          ((P * Q).submatrix (Subtype.val : T' → B) (Subtype.val : T' → B)).submatrix eT' eT' :=
        Matrix.ext fun i j ↦ by
          simp only [Matrix.mul_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp eA (fun α : A ↦ P (eT' i).1 α * Q α (eT' j).1)
      rw [heq, Matrix.det_submatrix_equiv_self]
    rw [hPQ_reidx, Matrix.det_mul_eq_sum_fin_orderEmb, Finset.mul_sum]
    refine Finset.sum_nbij
      (fun (e : Fin k ↪o Fin A.card) ↦ Finset.univ.image fun j : Fin k ↦ (eA (e j)).1)
      ?_ ?_ ?_ ?_
    · intro e _
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (eA (e j)).2
      · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ e.injective (eA.injective
          (Subtype.ext h))), Finset.card_univ, Fintype.card_fin]
    · intro e₁ _ e₂ _ heq
      dsimp only at heq
      have hset : Finset.univ.image (e₁ : Fin k → Fin A.card) =
          Finset.univ.image (e₂ : Fin k → Fin A.card) := by
        ext r
        have hmem : (eA r).1 ∈ Finset.univ.image (fun j : Fin k ↦ (eA (e₁ j)).1) ↔
            (eA r).1 ∈ Finset.univ.image (fun j : Fin k ↦ (eA (e₂ j)).1) := by rw [heq]
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem ⊢
        exact ⟨fun ⟨j, hj⟩ ↦ by
            rcases hmem.mp ⟨j, congrArg (fun x : A ↦ x.1) (congrArg eA hj)⟩ with ⟨j', hj'⟩
            exact ⟨j', eA.injective (Subtype.ext hj')⟩,
          fun ⟨j, hj⟩ ↦ by
            rcases hmem.mpr ⟨j, congrArg (fun x : A ↦ x.1) (congrArg eA hj)⟩ with ⟨j', hj'⟩
            exact ⟨j', eA.injective (Subtype.ext hj')⟩⟩
      have hcard_im : (Finset.univ.image (e₁ : Fin k → Fin A.card)).card = k := by
        rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_univ, Fintype.card_fin]
      have h1 : (e₁ : Fin k → Fin A.card) =
          (Finset.univ.image (e₁ : Fin k → Fin A.card)).orderEmbOfFin hcard_im :=
        Finset.orderEmbOfFin_unique hcard_im (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
          e₁.strictMono
      have h2 : (e₂ : Fin k → Fin A.card) =
          (Finset.univ.image (e₁ : Fin k → Fin A.card)).orderEmbOfFin hcard_im :=
        Finset.orderEmbOfFin_unique hcard_im (fun j ↦ by
          rw [hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)) e₂.strictMono
      exact DFunLike.coe_injective (h1.trans h2.symm)
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      let I : Finset (Fin A.card) := Finset.univ.filter fun r ↦ (eA r).1 ∈ S
      have hIcard : I.card = k := by
        have hbij : I.card = S.card := by
          refine Finset.card_nbij (fun r ↦ (eA r).1) ?_ ?_ ?_
          · intro r hr; exact (Finset.mem_filter.mp hr).2
          · intro _ _ _ _ h; exact eA.injective (Subtype.ext h)
          · intro x hx
            refine ⟨eA.symm ⟨x, hS.1 (Finset.mem_coe.mp hx)⟩, ?_, by simp⟩
            simp [I, Finset.mem_coe.mp hx]
        rw [hbij, hS.2]
      refine ⟨I.orderEmbOfFin hIcard, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I hIcard j)).2
      · intro hxS
        have hmem_range : eA.symm ⟨x, hS.1 hxS⟩ ∈ Set.range (I.orderEmbOfFin hIcard) := by
          rw [Finset.range_orderEmbOfFin I hIcard]; simp [I, hxS]
        rcases hmem_range with ⟨j, hj⟩
        exact ⟨j, by rw [hj]; simp⟩
    · intro e _
      let S : Finset ℂ := Finset.univ.image fun j : Fin k ↦ (eA (e j)).1
      have hS_sub : S ⊆ A := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (eA (e j)).2
      let eS : Fin k ≃ S :=
        Equiv.ofBijective (fun j : Fin k ↦
          ⟨(eA (e j)).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
          ⟨fun _ _ h ↦ e.injective (eA.injective (Subtype.ext (Subtype.mk.inj h))),
           fun ⟨_, hx⟩ ↦ by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩⟩
      have heS : ∀ j : Fin k, (eS j).1 = (eA (e j)).1 := fun _ ↦ rfl
      have heT : ∀ i : Fin k, (eT i).1 = (eT' i).1.1 := fun _ ↦ rfl
      let M₁ : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦
        Complex.exp (-((eS j).1 + (eT i).1)) / (1 - Complex.exp (-((eS j).1 + (eT i).1)))
      let M₂ : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j i ↦
        Complex.exp (-(N : ℂ) * ((eS j).1 + (eT i).1)) /
          (1 - Complex.exp (-((eS j).1 + (eT i).1)))
      have hA_fac : ((P.submatrix (fun i : Fin k ↦ (eT' i).1) eA).submatrix id e) =
          M₁.map (algebraMap ℂ (SubsetAlgebra S_all)) *
            Matrix.diagonal (fun j : Fin k ↦ cueCoeffA A B (eS j).1) :=
        Matrix.ext fun i j ↦ by
          simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal, Matrix.map_apply,
            Matrix.of_apply, P, M₁, heS, heT, Algebra.smul_def, S_all]
      have hB_fac : ((Q.submatrix eA (fun i : Fin k ↦ (eT' i).1)).submatrix e id) =
          M₂.map (algebraMap ℂ (SubsetAlgebra S_all)) *
            Matrix.diagonal (fun i : Fin k ↦ cueCoeffB A B (eT i).1) :=
        Matrix.ext fun j i ↦ by
          simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal, Matrix.map_apply,
            Matrix.of_apply, Q, M₂, heS, heT, Algebra.smul_def, S_all]
      have hdetM1 : (M₁.map (algebraMap ℂ (SubsetAlgebra S_all))).det =
          algebraMap ℂ (SubsetAlgebra S_all) M₁.det :=
        (RingHom.map_det (algebraMap ℂ (SubsetAlgebra S_all)) M₁).symm
      have hdetM2 : (M₂.map (algebraMap ℂ (SubsetAlgebra S_all))).det =
          algebraMap ℂ (SubsetAlgebra S_all) M₂.det :=
        (RingHom.map_det (algebraMap ℂ (SubsetAlgebra S_all)) M₂).symm
      rw [hA_fac, hB_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
        hdetM1, hdetM2]
      have hprodS : ∏ j : Fin k, cueCoeffA A B (eS j).1 = ∏ α ∈ S, cueCoeffA A B α := by
        rw [Equiv.prod_comp eS (fun x : S ↦ cueCoeffA A B x.1)]
        exact Finset.prod_coe_sort S (fun α ↦ cueCoeffA A B α)
      have hprodT : ∏ i : Fin k, cueCoeffB A B (eT i).1 = ∏ β ∈ T, cueCoeffB A B β := by
        rw [Equiv.prod_comp eT (fun y : T ↦ cueCoeffB A B y.1)]
        exact Finset.prod_coe_sort T (fun β ↦ cueCoeffB A B β)
      have hneg1 : (-1 : SubsetAlgebra S_all) ^ k =
          algebraMap ℂ (SubsetAlgebra S_all) ((-1 : ℂ) ^ k) := by simp
      have hcauchy := cauchyDet_cue_prod_finset N eS eT
        (fun α hα ↦ hA α (hS_sub hα)) (fun β hβ ↦ hB β (hT_sub hβ))
        (fun α₁ h₁ α₂ h₂ ↦ hA_exp α₁ (hS_sub h₁) α₂ (hS_sub h₂))
        (fun β₁ h₁ β₂ h₂ ↦ hB_exp β₁ (hT_sub h₁) β₂ (hT_sub h₂))
      rw [hprodS, hprodT, hneg1, Algebra.smul_def]
      calc algebraMap ℂ (SubsetAlgebra S_all) ((-1 : ℂ) ^ k) *
            ((algebraMap ℂ (SubsetAlgebra S_all) M₁.det * ∏ α ∈ S, cueCoeffA A B α) *
              (algebraMap ℂ (SubsetAlgebra S_all) M₂.det * ∏ β ∈ T, cueCoeffB A B β))
          = algebraMap ℂ (SubsetAlgebra S_all) ((-1 : ℂ) ^ k * M₁.det * M₂.det) *
              ((∏ α ∈ S, cueCoeffA A B α) * (∏ β ∈ T, cueCoeffB A B β)) := by
                simp only [map_mul]; ring
        _ = algebraMap ℂ (SubsetAlgebra S_all) (cScalar S T) *
              ((∏ α ∈ S, cueCoeffA A B α) * (∏ β ∈ T, cueCoeffB A B β)) := by rw [hcauchy]
  simp_rw [hterm_T']
  rw [Finset.sum_comm]
  have hT_bij :
      ∑ T' : Finset B, ∑ S ∈ A.powersetCard T'.card,
        cScalar S (T'.map ⟨Subtype.val, Subtype.val_injective⟩) •
          ((∏ α ∈ S, cueCoeffA A B α) *
            (∏ β ∈ T'.map ⟨Subtype.val, Subtype.val_injective⟩, cueCoeffB A B β)) =
      ∑ T ∈ B.powerset, ∑ S ∈ A.powersetCard T.card,
        cScalar S T • ((∏ α ∈ S, cueCoeffA A B α) * (∏ β ∈ T, cueCoeffB A B β)) := by
    refine Finset.sum_nbij (fun T' : Finset B ↦ T'.map ⟨Subtype.val, Subtype.val_injective⟩)
      ?_ ?_ ?_ fun T' _ ↦ by simp
    · intro T' _
      rw [Finset.mem_powerset]
      intro x hx; rcases Finset.mem_map.mp hx with ⟨b, _, rfl⟩; exact b.2
    · intro T₁ _ T₂ _ h
      dsimp only at h
      ext b
      have hmem : b.1 ∈ T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
          b.1 ∈ T₂.map ⟨Subtype.val, Subtype.val_injective⟩ := by rw [h]
      simpa using hmem
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_powerset] at hT
      refine ⟨Finset.univ.filter (fun b : B ↦ b.1 ∈ T), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨b, hb, hbx⟩ ↦ hbx ▸ hb, fun hx ↦ ⟨⟨x, hT hx⟩, hx, rfl⟩⟩
  rw [hT_bij]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp [Finset.mem_powersetCard, Finset.mem_powerset]

/-- Combinatorial evaluation of the Borodin--Okounkov Szegő-times-Fredholm product in
`ProbabilityTheory.SubsetAlgebra` for CUE characteristic-polynomial ratios. -/
theorem eval_szego_mul_det_one_sub_cueHankel
    (N : ℕ) (A B : Finset ℂ)
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    (hA_exp : ∀ α₁ ∈ A, ∀ α₂ ∈ A, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂))
    (hB_exp : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂))
    (H : Finset ℂ → Finset ℂ → Finset (ℂ ⊕ ℂ) → ℂ)
    (hH_inl : ∀ S T α, H S T {Sum.inl α} =
      (∑ αhat ∈ S, (-Complex.exp (-(α - αhat)) / (1 - Complex.exp (-(α - αhat))))) -
        ∑ βhat ∈ T, (-Complex.exp (-(α + βhat)) / (1 - Complex.exp (-(α + βhat)))))
    (hH_inr : ∀ S T β, H S T {Sum.inr β} =
      (∑ βhat ∈ T, (-Complex.exp (-(β - βhat)) / (1 - Complex.exp (-(β - βhat))))) -
        ∑ αhat ∈ S, (-Complex.exp (-(β + αhat)) / (1 - Complex.exp (-(β + αhat)))))
    (hH_pair : ∀ S T α β, H S T {Sum.inl α, Sum.inr β} =
      Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) ^ 2)
    (hH_other : ∀ S T W, (∀ α, W ≠ {Sum.inl α}) → (∀ β, W ≠ {Sum.inr β}) →
      (∀ α β, W ≠ {Sum.inl α, Sum.inr β}) → H S T W = 0) :
    (SubsetAlgebra.subExp (A.image Sum.inl ∪ B.image Sum.inr)
        (∑ α ∈ A, ∑ β ∈ B, (Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) ^ 2) •
          (SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inl α) *
            SubsetAlgebra.single (A.image Sum.inl ∪ B.image Sum.inr) (Sum.inr β))) *
      (1 - (Matrix.of fun (β : B) (α : A) ↦
          (Complex.exp (-(α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) • cueCoeffA A B α.1) *
        (Matrix.of fun (α : A) (β : B) ↦
          (Complex.exp (-(N : ℂ) * (α.1 + β.1)) / (1 - Complex.exp (-(α.1 + β.1)))) •
            cueCoeffB A B β.1)).det).eval (A.image Sum.inl ∪ B.image Sum.inr) =
      ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
        if S.card = T.card then
          Complex.exp (-(N : ℂ) * ((∑ α ∈ S, α) + (∑ β ∈ T, β))) *
            (((∏ α ∈ S, ∏ β ∈ T, (1 - Complex.exp (-(α + β)))⁻¹) *
                (∏ α ∈ S.image Neg.neg, ∏ β ∈ T.image Neg.neg,
                  (1 - Complex.exp (-(α + β)))⁻¹)) /
              ((∏ x ∈ S.offDiag, (1 - Complex.exp (-(x.1 - x.2)))⁻¹) *
                (∏ x ∈ T.offDiag, (1 - Complex.exp (-(x.1 - x.2)))⁻¹))) *
            ∑ P : Finpartition ((A \ S).image Sum.inl ∪ (B \ T).image Sum.inr),
              if ∀ W ∈ P.parts, W.card ≤ 2 then
                ∏ W ∈ P.parts, H S T W
              else 0
        else 0 := by
  let S_all := A.image Sum.inl ∪ B.image Sum.inr
  let L_szego : SubsetAlgebra S_all :=
    ∑ α ∈ A, ∑ β ∈ B, (Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) ^ 2) •
      (SubsetAlgebra.single S_all (Sum.inl α) * SubsetAlgebra.single S_all (Sum.inr β))
  have hLsz0 : L_szego.eval ∅ = 0 := by
    simp only [L_szego, SubsetAlgebra.eval_sum, SubsetAlgebra.eval_smul]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    rw [← SubsetAlgebra.evalEmptyHom_apply, map_mul, SubsetAlgebra.evalEmptyHom_apply,
      SubsetAlgebra.eval_single_empty, zero_mul, mul_zero]
  rw [det_one_sub_cueHankel_eq_sum N A B hA hB hA_exp hB_exp, Finset.mul_sum,
    SubsetAlgebra.eval_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mul_sum, SubsetAlgebra.eval_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  split_ifs with hcard
  · have hSA : S ⊆ A := Finset.mem_powerset.mp hS
    have hTB : T ⊆ B := Finset.mem_powerset.mp hT
    rw [mul_smul_comm, SubsetAlgebra.eval_smul]
    congr 1
    rw [prod_cueCoeff_simplify A B S T hSA hTB hcard]
    let L_lin : SubsetAlgebra S_all :=
      (∑ α ∈ A \ S, H S T {Sum.inl α} • SubsetAlgebra.single S_all (Sum.inl α)) +
        (∑ β ∈ B \ T, H S T {Sum.inr β} • SubsetAlgebra.single S_all (Sum.inr β))
    have hLlin0 : L_lin.eval ∅ = 0 := by
      simp only [L_lin, SubsetAlgebra.eval_add, SubsetAlgebra.eval_sum, SubsetAlgebra.eval_smul,
        SubsetAlgebra.eval_single_empty, mul_zero, Finset.sum_const_zero, add_zero]
    have hLlin_eq :
        ((∑ α ∈ A \ S,
            ((∑ αhat ∈ S, (-Complex.exp (-(α - αhat)) / (1 - Complex.exp (-(α - αhat))))) -
              ∑ βhat ∈ T, (-Complex.exp (-(α + βhat)) / (1 - Complex.exp (-(α + βhat))))) •
              SubsetAlgebra.single S_all (Sum.inl α)) +
          (∑ β ∈ B \ T,
            ((∑ βhat ∈ T, (-Complex.exp (-(β - βhat)) / (1 - Complex.exp (-(β - βhat))))) -
              ∑ αhat ∈ S, (-Complex.exp (-(β + αhat)) / (1 - Complex.exp (-(β + αhat))))) •
              SubsetAlgebra.single S_all (Sum.inr β))) = L_lin := by
      simp only [L_lin, hH_inl, hH_inr]
    rw [hLlin_eq]
    have hcomb :
        SubsetAlgebra.subExp S_all L_szego *
          ((∏ x ∈ S.image Sum.inl ∪ T.image Sum.inr, SubsetAlgebra.single S_all x) *
            SubsetAlgebra.subExp S_all L_lin) =
        (∏ x ∈ S.image Sum.inl ∪ T.image Sum.inr, SubsetAlgebra.single S_all x) *
          SubsetAlgebra.subExp S_all (L_szego + L_lin) := by
      rw [SubsetAlgebra.subExp_add hLsz0 hLlin0]; ring
    rw [hcomb]
    have hU_sub : S.image Sum.inl ∪ T.image Sum.inr ⊆ S_all :=
      Finset.union_subset_union (Finset.image_subset_image hSA) (Finset.image_subset_image hTB)
    rw [eval_prod_single_mul hU_sub _ hU_sub]
    have hsdiff : S_all \ (S.image Sum.inl ∪ T.image Sum.inr) =
        (A \ S).image Sum.inl ∪ (B \ T).image Sum.inr := by
      ext x
      simp only [S_all, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
      cases x <;> simp
    rw [hsdiff]
    have hV_sub : (A \ S).image Sum.inl ∪ (B \ T).image Sum.inr ⊆ S_all :=
      Finset.union_subset_union (Finset.image_subset_image Finset.sdiff_subset)
        (Finset.image_subset_image Finset.sdiff_subset)
    have hLtot0 : (L_szego + L_lin).eval ∅ = 0 := by
      rw [SubsetAlgebra.eval_add, hLsz0, hLlin0, add_zero]
    rw [SubsetAlgebra.eval_subExp_eq_sum_finpartition hLtot0 hV_sub]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hparts_eq : ∏ W ∈ P.parts, (L_szego + L_lin).eval W = ∏ W ∈ P.parts, H S T W :=
      Finset.prod_congr rfl fun W hW ↦
        eval_szego_add_lin_eq_H A B S T H hH_pair hH_other (P.le hW)
    rw [hparts_eq]
    split_ifs with hle
    · rfl
    · push Not at hle
      rcases hle with ⟨W, hWP, hWgt⟩
      have hH0 : H S T W = 0 := by
        refine hH_other S T W (fun α h ↦ by subst h; simp at hWgt)
          (fun β h ↦ by subst h; simp at hWgt) (fun α β h ↦ by
            subst h
            have : ({Sum.inl α, Sum.inr β} : Finset (ℂ ⊕ ℂ)).card ≤ 2 := Finset.card_le_two
            omega)
      exact Finset.prod_eq_zero hWP hH0
  · simp

end RatiosExpansion

end PaperLib.ProbabilityTheory
