/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.KrawtchoukTruncEigenvalue
public import PaperLib.InformationTheory.Coding.McElieceBound

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Barg–Nogin Spectral Linear Programming Bound for Binary Codes

This module develops the Barg–Nogin spectral linear programming upper bound on binary Hamming
codes over the shared carriers `Real.krawtchoukTruncMatrix`, `Real.krawtchoukOrtho`,
`Real.krawtchoukKreinCoeff`, `InformationTheory.krawtchoukTruncMaxEig`, and
`InformationTheory.IsDualHammingLPFeasible`. All results in this module are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Resolvent construction (`InformationTheory.exists_bargNogin_dual_poly`)**: for `1 ≤ k < n`,
   uses the spectral decomposition of `Real.krawtchoukTruncMatrix 2 n (k - 1)` together with
   positivity of the resolvent solution `c(z) = (z I - S_{k-1})⁻¹ b_{k-1} e_{k-1}` on
   `(λ_{k-1}, λ_k)` and the intermediate value theorem to solve `b_{k-1} c_{k-1}(z₀) - z₀ = n - k`,
   obtaining a dual-LP feasible Krawtchouk combination
   `dualHammingLPPoly 2 n α x = (n - 2x - z₀) P(x)^2` with
   `dualHammingLPPoly 2 n α 0 / α 0 = (4 (n - k) / (n - z₀)) * n.choose k`.
2. **Barg–Nogin upper bounds**: deduces
   `A_2(n, d) ≤ LP_2(n, d) ≤ (4 (n - k) / (n - λ_k)) * n.choose k` whenever `1 ≤ k < n` and
   `n - 2d ≤ λ_{k-1}` (`InformationTheory.hammingLPBound_two_le_bargNogin`,
   `InformationTheory.maxHammingCodeCard_two_le_bargNogin`,
   `InformationTheory.card_two_le_bargNogin`).
3. **Boundary-equality witness**: evaluates `λ_1 = 3` and `λ_2 = 5` at `(n, d, k) = (9, 3, 2)`
   where `n - 2d = λ_1` holds with equality (`InformationTheory.bargNogin_witness_nine_three_two`).

## Main results

* `InformationTheory.exists_bargNogin_dual_poly`: resolvent dual-LP feasible Krawtchouk
  polynomial for `1 ≤ k < n`.
* `InformationTheory.hammingLPBound_two_le_bargNogin`: spectral LP upper bound on
  `TauCeti.hammingLPBound 2 n d`.
* `InformationTheory.maxHammingCodeCard_two_le_bargNogin`: spectral LP upper bound on
  `TauCeti.maxHammingCodeCard 2 n d`.
* `InformationTheory.card_two_le_bargNogin`: Barg–Nogin cardinality upper bound for any finite
  binary code of length `n` and minimum distance at least `d`.
* `InformationTheory.bargNogin_witness_nine_three_two`: boundary-equality witness at
  `(n, d, k) = (9, 3, 2)`.

## References

* A. M. Barg and D. Yu. Nogin, *Spectral approach to linear programming bounds on codes* (2006),
  Problems of Information Transmission 42(2), 77–89, doi:10.1134/s0032946006020025,
  arXiv:cs/0512025.
* P. Delsarte, *An algebraic approach to the association schemes of coding theory* (1973), Philips
  Research Reports Supplements, Zbl 1075.05606.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes* (1977),
  North-Holland, ISBN 0-444-85193-3, Zbl 0369.94008.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups* (1999), Springer,
  doi:10.1007/978-1-4757-6568-7.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2012), Cambridge University Press,
  doi:10.1017/cbo9781139020411.

## Tags

coding theory, linear programming bound, Barg–Nogin bound, Krawtchouk polynomials, Jacobi matrix
-/

public section

namespace InformationTheory

open Finset TauCeti
open scoped Matrix

/-! ### 1. Resolvent Dual Polynomial Construction -/

section BargNoginResolvent

private lemma sum_truncMatrix_mul_krawtchoukOrtho {n t x : ℕ} (htn : t < n) (hx : x ≤ n)
    (y : Fin (t + 1) → ℝ) :
    ((n : ℝ) - 2 * (x : ℝ)) * (∑ j : Fin (t + 1), y j * Real.krawtchoukOrtho 2 n j.1 x) =
      (∑ i : Fin (t + 1),
        (∑ j : Fin (t + 1), Real.krawtchoukTruncMatrix 2 n t i j * y j) *
          Real.krawtchoukOrtho 2 n i.1 x) +
      y ⟨t, Nat.lt_succ_self t⟩ * Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ)) *
        Real.krawtchoukOrtho 2 n (t + 1) x := by
  let ψ : ℕ → ℝ := fun m ↦ Real.krawtchoukOrtho 2 n m x
  let b : ℕ → ℝ := fun m ↦ Real.sqrt (((m : ℝ) + 1) * ((n - m : ℕ) : ℝ))
  let yp : ℕ → ℝ := fun j ↦ if hj : j < t + 1 then y ⟨j, hj⟩ else 0
  have hyp : ∀ j : Fin (t + 1), yp j.1 = y j := fun j ↦ dite_eq_left j.2
  have hterm : ∀ j : Fin (t + 1), ((n : ℝ) - 2 * (x : ℝ)) * (y j * ψ j.1) =
      yp j.1 * b j.1 * ψ (j.1 + 1) +
        (if 0 < j.1 then yp j.1 * b (j.1 - 1) * ψ (j.1 - 1) else 0) := fun j ↦ by
    have h3 := Real.krawtchoukOrtho_three_term (by norm_num : (1 : ℝ) < 2)
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp j.2) htn) hx
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, show (2 : ℝ) - 2 = 0 by norm_num] at h3
    rw [hyp j]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · rw [hj0, ite_eq_left rfl, add_zero] at h3
      rw [ite_eq_right (by omega), add_zero]
      calc ((n : ℝ) - 2 * (x : ℝ)) * (y j * ψ j.1)
          = y j * (((n : ℝ) - 2 * (x : ℝ)) * ψ 0) := by rw [hj0]; ring
        _ = _ := by rw [h3, hj0]; dsimp [b]; ring
    · rw [ite_eq_right (by omega : j.1 ≠ 0)] at h3
      rw [ite_eq_left hjpos]
      calc ((n : ℝ) - 2 * (x : ℝ)) * (y j * ψ j.1)
          = y j * (((n : ℝ) - 2 * (x : ℝ)) * ψ j.1) := by ring
        _ = _ := by rw [h3]; dsimp [b]; ring
  have hmat : ∀ i : Fin (t + 1),
      (∑ j : Fin (t + 1), Real.krawtchoukTruncMatrix 2 n t i j * y j) * ψ i.1 =
        (if i.1 < t then yp (i.1 + 1) * b i.1 * ψ i.1 else 0) +
        (if 0 < i.1 then yp (i.1 - 1) * b (i.1 - 1) * ψ i.1 else 0) := fun i ↦ by
    rw [sum_krawtchoukTruncMatrix_two_mul]
    have h1 : (if hit : i.1 < t then
          Real.sqrt (((i.1 : ℝ) + 1) * ((n - i.1 : ℕ) : ℝ)) * y ⟨i.1 + 1, by omega⟩ else 0) =
        if i.1 < t then yp (i.1 + 1) * b i.1 else 0 := by
      split_ifs with hit
      · rw [hyp ⟨i.1 + 1, by omega⟩]; dsimp [b]; ring
      · rfl
    have h2 : (if hi0 : 0 < i.1 then
          Real.sqrt ((i.1 : ℝ) * ((n + 1 - i.1 : ℕ) : ℝ)) * y ⟨i.1 - 1, by omega⟩ else 0) =
        if 0 < i.1 then yp (i.1 - 1) * b (i.1 - 1) else 0 := by
      split_ifs with hi0
      · rw [hyp ⟨i.1 - 1, by omega⟩]
        have hcast : (((i.1 - 1 : ℕ) : ℝ) + 1) = (i.1 : ℝ) := by
          rw [Nat.cast_sub hi0, Nat.cast_one]; ring
        have hsub : n - (i.1 - 1) = n + 1 - i.1 := by omega
        dsimp [b]; rw [hcast, hsub]; ring
      · rfl
    rw [h1, h2, add_mul]
    congr 1 <;> split_ifs <;> ring
  have hL : ∑ j : Fin (t + 1), ((n : ℝ) - 2 * (x : ℝ)) * (y j * Real.krawtchoukOrtho 2 n j.1 x) =
      ∑ j : Fin (t + 1), (yp j.1 * b j.1 * ψ (j.1 + 1) +
        if 0 < j.1 then yp j.1 * b (j.1 - 1) * ψ (j.1 - 1) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  have hR : ∑ i : Fin (t + 1),
        (∑ j : Fin (t + 1), Real.krawtchoukTruncMatrix 2 n t i j * y j) *
          Real.krawtchoukOrtho 2 n i.1 x =
      ∑ i : Fin (t + 1), ((if i.1 < t then yp (i.1 + 1) * b i.1 * ψ i.1 else 0) +
        if 0 < i.1 then yp (i.1 - 1) * b (i.1 - 1) * ψ i.1 else 0) :=
    Finset.sum_congr rfl fun i _ ↦ hmat i
  rw [Finset.mul_sum, hL, hR]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun j ↦ yp j * b j * ψ (j + 1)),
    Fin.sum_univ_eq_sum_range (fun j ↦ if 0 < j then yp j * b (j - 1) * ψ (j - 1) else 0),
    Fin.sum_univ_eq_sum_range (fun i ↦ if i < t then yp (i + 1) * b i * ψ i else 0),
    Fin.sum_univ_eq_sum_range (fun i ↦ if 0 < i then yp (i - 1) * b (i - 1) * ψ i else 0)]
  have hs_up : ∑ j ∈ Finset.range (t + 1), yp j * b j * ψ (j + 1) =
      (∑ i ∈ Finset.range (t + 1), if 0 < i then yp (i - 1) * b (i - 1) * ψ i else 0) +
        y ⟨t, Nat.lt_succ_self t⟩ * b t * ψ (t + 1) := by
    rw [Finset.sum_range_succ]; congr 1
    · rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_left (Nat.succ_pos j), Nat.add_sub_cancel]
    · rw [hyp ⟨t, Nat.lt_succ_self t⟩]
  have hs_low : ∑ j ∈ Finset.range (t + 1),
        (if 0 < j then yp j * b (j - 1) * ψ (j - 1) else 0) =
      ∑ i ∈ Finset.range (t + 1), if i < t then yp (i + 1) * b i * ψ i else 0 := by
    rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero, Finset.sum_range_succ,
      ite_eq_right (lt_irrefl t), add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_left (Nat.succ_pos i), ite_eq_left (Finset.mem_range.mp hi), Nat.add_sub_cancel]
  rw [hs_up, hs_low]; ring

private lemma dotProduct_mulVec_eq_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    u ⬝ᵥ (A *ᵥ u) = ∑ i, ∑ j, A i j * u i * u j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma eq_zero_of_sum_sq_eq_zero {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (h : ∑ j, f j ^ 2 = 0) (j : ι) : f j = 0 :=
  sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h j
    (Finset.mem_univ j))

private lemma truncMatrix_resolvent_nonneg {n t : ℕ} {z lamPred c : ℝ} {y : Fin (t + 1) → ℝ}
    (hz : lamPred < z) (hc : 0 ≤ c)
    (hquad : ∀ u : Fin (t + 1) → ℝ,
      ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j ≤ lamPred * ∑ i, u i ^ 2)
    (hsolve : (z • (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) -
      Real.krawtchoukTruncMatrix 2 n t) *ᵥ y = c • Pi.single ⟨t, Nat.lt_succ_self t⟩ 1)
    (j : Fin (t + 1)) : 0 ≤ y j := by
  let M := Real.krawtchoukTruncMatrix 2 n t
  let tIdx : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  let yPos : Fin (t + 1) → ℝ := fun i ↦ max (y i) 0
  let yNeg : Fin (t + 1) → ℝ := fun i ↦ max (-y i) 0
  have hy_eq : y = yPos - yNeg := by
    ext i; dsimp [yPos, yNeg]; linarith [max_neg_zero (y i)]
  have hyPos_nn : ∀ i, 0 ≤ yPos i := fun i ↦ le_max_right _ _
  have hyNeg_nn : ∀ i, 0 ≤ yNeg i := fun i ↦ le_max_right _ _
  have hdot_ortho : yNeg ⬝ᵥ yPos = 0 := Finset.sum_eq_zero fun i _ ↦ by
    dsimp [yPos, yNeg]
    rcases le_or_gt (y i) 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_right (by linarith : -y i ≤ 0)]
  have hM_nn : 0 ≤ yNeg ⬝ᵥ (M *ᵥ yPos) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hyNeg_nn i)
      (mul_nonneg (Real.krawtchoukTruncMatrix_nonneg (by norm_num : (2 : ℝ) ≤ 2) n t i k)
        (hyPos_nn k))
  have hquad_neg : yNeg ⬝ᵥ (M *ᵥ yNeg) ≤ lamPred * ∑ i, yNeg i ^ 2 :=
    (dotProduct_mulVec_eq_sum M yNeg).le.trans (hquad yNeg)
  have hlhs_ge : 0 ≤ yNeg ⬝ᵥ ((z • (1 : Matrix _ _ ℝ) - M) *ᵥ y) := by
    rw [hsolve, dotProduct, Finset.sum_eq_single ⟨t, Nat.lt_succ_self t⟩]
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      exact mul_nonneg (hyNeg_nn tIdx) hc
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcalc : yNeg ⬝ᵥ ((z • (1 : Matrix _ _ ℝ) - M) *ᵥ y) =
      -(yNeg ⬝ᵥ (M *ᵥ yPos)) - (z * ∑ i, yNeg i ^ 2 - yNeg ⬝ᵥ (M *ᵥ yNeg)) := by
    calc yNeg ⬝ᵥ ((z • (1 : Matrix _ _ ℝ) - M) *ᵥ y)
        = yNeg ⬝ᵥ (z • y - M *ᵥ y) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = z * (yNeg ⬝ᵥ y) - yNeg ⬝ᵥ (M *ᵥ y) := by
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      _ = z * (yNeg ⬝ᵥ yPos - yNeg ⬝ᵥ yNeg) -
            (yNeg ⬝ᵥ (M *ᵥ yPos) - yNeg ⬝ᵥ (M *ᵥ yNeg)) := by
          rw [hy_eq, dotProduct_sub, Matrix.mulVec_sub, dotProduct_sub]
      _ = -(yNeg ⬝ᵥ (M *ᵥ yPos)) - (z * ∑ i, yNeg i ^ 2 - yNeg ⬝ᵥ (M *ᵥ yNeg)) := by
          rw [hdot_ortho, show yNeg ⬝ᵥ yNeg = ∑ i, yNeg i ^ 2 by simp [dotProduct, sq]]; ring
  have hsum_neg_sq : (z - lamPred) * ∑ i, yNeg i ^ 2 ≤ 0 := by
    have := hcalc ▸ hlhs_ge
    linarith
  have hsq0 : ∑ i, yNeg i ^ 2 = 0 := by
    have hge0 : 0 ≤ ∑ i, yNeg i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have hj0 : yNeg j = 0 := eq_zero_of_sum_sq_eq_zero hsq0 j
  have hyj := congrFun hy_eq j
  simp only [Pi.sub_apply, hj0, sub_zero] at hyj
  change 0 ≤ y j
  rw [hyj]
  exact hyPos_nn j

private lemma truncMatrix_eigenvector_tail_solve {n t k : ℕ} (ht_succ : t + 1 = k)
    {w : Fin (k + 1) → ℝ} {lam : ℝ} (hw_pos : ∀ j, 0 < w j)
    (heig_k : ∀ i : Fin (k + 1),
      ∑ j, Real.krawtchoukTruncMatrix 2 n k i j * w j = lam * w i) :
    (lam • (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) - Real.krawtchoukTruncMatrix 2 n t) *ᵥ
        (fun j ↦ w ⟨j.1, by omega⟩ / w ⟨k, Nat.lt_succ_self k⟩) =
      Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ)) •
        Pi.single ⟨t, Nat.lt_succ_self t⟩ 1 := by
  let M := Real.krawtchoukTruncMatrix 2 n t
  let tIdx : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  let bt : ℝ := Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ))
  let w' : Fin (t + 1) → ℝ := fun j ↦ w ⟨j.1, by omega⟩ / w ⟨k, Nat.lt_succ_self k⟩
  have hwk_pos : 0 < w ⟨k, Nat.lt_succ_self k⟩ := hw_pos _
  ext i
  have hik := heig_k ⟨i.1, by omega⟩
  have hsplit_k : ∑ j : Fin (k + 1), Real.krawtchoukTruncMatrix 2 n k ⟨i.1, by omega⟩ j * w j =
      (∑ j : Fin (t + 1), M i j * w ⟨j.1, by omega⟩) +
        (if i = tIdx then bt * w ⟨k, Nat.lt_succ_self k⟩ else 0) := by
    let f : ℕ → ℝ := fun j ↦
      if hj : j < k + 1 then
        Real.krawtchoukTruncMatrix 2 n k ⟨i.1, by omega⟩ ⟨j, hj⟩ * w ⟨j, hj⟩
      else 0
    calc ∑ j : Fin (k + 1), Real.krawtchoukTruncMatrix 2 n k ⟨i.1, by omega⟩ j * w j
        = ∑ j : Fin (k + 1), f j.1 := Finset.sum_congr rfl fun j _ ↦ by
          dsimp [f]; rw [ite_eq_left j.2]
      _ = ∑ j ∈ Finset.range (k + 1), f j := Fin.sum_univ_eq_sum_range f (k + 1)
      _ = (∑ j ∈ Finset.range (t + 1), f j) + f k := by
          rw [← ht_succ, Finset.sum_range_succ, ht_succ]
      _ = (∑ j : Fin (t + 1), M i j * w ⟨j.1, by omega⟩) +
            (if i = tIdx then bt * w ⟨k, Nat.lt_succ_self k⟩ else 0) := by
          congr 1
          · rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj : j.1 < k + 1 := by omega
            dsimp [f, M]; rw [dite_eq_left hj]
            congr 1
          · have hk1' : k < k + 1 := Nat.lt_succ_self k
            dsimp [f]; rw [dite_eq_left hk1']
            by_cases hit : i = tIdx
            · subst hit
              have hij : (⟨k, hk1'⟩ : Fin (k + 1)).1 =
                  (⟨t, by omega⟩ : Fin (k + 1)).1 + 1 := by simp [ht_succ]
              rw [ite_eq_left rfl, Real.krawtchoukTruncMatrix_super 2 n k hij,
                show (2 : ℝ) - 1 = 1 by norm_num, mul_one]
            · have hit' : i.1 ≠ t := fun h ↦ hit (Fin.ext h)
              have hne1 : (⟨i.1, by omega⟩ : Fin (k + 1)).1 ≠
                  (⟨k, hk1'⟩ : Fin (k + 1)).1 := by simp; omega
              have hne2 : (⟨k, hk1'⟩ : Fin (k + 1)).1 ≠
                  (⟨i.1, by omega⟩ : Fin (k + 1)).1 + 1 := by simp; omega
              have hne3 : (⟨i.1, by omega⟩ : Fin (k + 1)).1 ≠
                  (⟨k, hk1'⟩ : Fin (k + 1)).1 + 1 := by simp; omega
              have h0 : Real.krawtchoukTruncMatrix 2 n k ⟨i.1, by omega⟩ ⟨k, hk1'⟩ = 0 := by
                rw [Real.krawtchoukTruncMatrix_def, ite_eq_right hne1, ite_eq_right hne2,
                  ite_eq_right hne3]
              rw [ite_eq_right hit, h0, zero_mul]
  rw [hsplit_k] at hik
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  change lam * w' i - ∑ j : Fin (t + 1), M i j * w' j = (bt • Pi.single tIdx 1) i
  have hdiv_row := congrArg (· / w ⟨k, Nat.lt_succ_self k⟩) hik
  have hM_div : (∑ j : Fin (t + 1), M i j * w ⟨j.1, by omega⟩) / w ⟨k, Nat.lt_succ_self k⟩ =
      ∑ j : Fin (t + 1), M i j * w' j := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w']; ring
  rw [add_div, hM_div] at hdiv_row
  by_cases hit : i = tIdx
  · subst hit
    rw [ite_eq_left rfl, mul_div_cancel_right₀ _ hwk_pos.ne', mul_div_assoc] at hdiv_row
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    dsimp [w'] at hdiv_row ⊢; linarith
  · rw [ite_eq_right hit, zero_div, add_zero, mul_div_assoc] at hdiv_row
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hit, mul_zero]
    dsimp [w'] at hdiv_row ⊢; linarith

private lemma resolvent_linear_identity {n t k : ℕ} (ht_succ : t + 1 = k) (htn : t < n)
    (hkn : k < n) {z₀ : ℝ} {cTrunc : Fin (t + 1) → ℝ}
    (hsolve : (z₀ • (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) -
        Real.krawtchoukTruncMatrix 2 n t) *ᵥ cTrunc =
      Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ)) • Pi.single ⟨t, Nat.lt_succ_self t⟩ 1)
    (hphi : Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ)) * cTrunc ⟨t, Nat.lt_succ_self t⟩ - z₀ =
      (n : ℝ) - (k : ℝ))
    {x : ℕ} (hx : x ≤ n) :
    ((n : ℝ) - 2 * (x : ℝ) - z₀) *
        ((∑ j : Fin (t + 1), cTrunc j * Real.krawtchoukOrtho 2 n j.1 x) +
          Real.krawtchoukOrtho 2 n k x) =
      ((n : ℝ) - (k : ℝ)) * Real.krawtchoukOrtho 2 n k x +
        Real.sqrt (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ)) * Real.krawtchoukOrtho 2 n (k + 1) x := by
  let M := Real.krawtchoukTruncMatrix 2 n t
  let tIdx : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  let bt : ℝ := Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ))
  let bk : ℝ := Real.sqrt (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ))
  have hrec_trunc := sum_truncMatrix_mul_krawtchoukOrtho htn hx cTrunc
  have hM_eq : ∑ i : Fin (t + 1), (∑ j : Fin (t + 1), M i j * cTrunc j) *
        Real.krawtchoukOrtho 2 n i.1 x =
      z₀ * (∑ i : Fin (t + 1), cTrunc i * Real.krawtchoukOrtho 2 n i.1 x) -
        bt * Real.krawtchoukOrtho 2 n t x := by
    have hrow : ∀ i : Fin (t + 1), ∑ j : Fin (t + 1), M i j * cTrunc j =
        z₀ * cTrunc i - (if i = tIdx then bt else 0) := fun i ↦ by
      have hs := congrFun hsolve i
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hs
      change z₀ * cTrunc i - ∑ j : Fin (t + 1), M i j * cTrunc j =
        (bt • Pi.single tIdx 1) i at hs
      by_cases hit : i = tIdx
      · subst hit
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hs
        rw [ite_eq_left rfl]; linarith
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hit, mul_zero] at hs
        rw [ite_eq_right hit]; linarith
    simp_rw [hrow, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.sum_eq_single tIdx]
      · simp [tIdx]
      · intro i _ hi; simp [hi]
      · intro hm; exact absurd (Finset.mem_univ tIdx) hm
  have hrec_k := Real.krawtchoukOrtho_three_term (by norm_num : (1 : ℝ) < 2) hkn hx
  have hk_ne : k ≠ 0 := by omega
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, show (2 : ℝ) - 2 = 0 by norm_num,
    ite_eq_right hk_ne] at hrec_k
  have hcast_t : (((k - 1 : ℕ) : ℝ) + 1) * ((n - (k - 1) : ℕ) : ℝ) =
      ((t : ℝ) + 1) * ((n - t : ℕ) : ℝ) := by
    have ht_eq : k - 1 = t := by omega
    rw [ht_eq]
  rw [hcast_t] at hrec_k
  have hrec_trunc' : ((n : ℝ) - 2 * (x : ℝ)) *
        (∑ j : Fin (t + 1), cTrunc j * Real.krawtchoukOrtho 2 n j.1 x) =
      z₀ * (∑ j : Fin (t + 1), cTrunc j * Real.krawtchoukOrtho 2 n j.1 x) -
        bt * Real.krawtchoukOrtho 2 n t x +
        cTrunc tIdx * bt * Real.krawtchoukOrtho 2 n k x := by
    change ((n : ℝ) - 2 * (x : ℝ)) *
        (∑ j : Fin (t + 1), cTrunc j * Real.krawtchoukOrtho 2 n j.1 x) =
      (∑ i : Fin (t + 1), (∑ j : Fin (t + 1), M i j * cTrunc j) *
        Real.krawtchoukOrtho 2 n i.1 x) +
      cTrunc ⟨t, Nat.lt_succ_self t⟩ * Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ)) *
        Real.krawtchoukOrtho 2 n (t + 1) x at hrec_trunc
    rw [hM_eq] at hrec_trunc
    simpa [bt, tIdx, ht_succ] using hrec_trunc
  have hrec_k' : ((n : ℝ) - 2 * (x : ℝ)) * Real.krawtchoukOrtho 2 n k x =
      bk * Real.krawtchoukOrtho 2 n (k + 1) x + bt * Real.krawtchoukOrtho 2 n t x := by
    have ht_eq : k - 1 = t := by omega
    simpa [bk, bt, ht_eq] using hrec_k
  calc ((n : ℝ) - 2 * (x : ℝ) - z₀) *
        ((∑ j : Fin (t + 1), cTrunc j * Real.krawtchoukOrtho 2 n j.1 x) +
          Real.krawtchoukOrtho 2 n k x)
      = (((n : ℝ) - 2 * (x : ℝ)) *
          (∑ j : Fin (t + 1), cTrunc j * Real.krawtchoukOrtho 2 n j.1 x) -
          z₀ * (∑ j : Fin (t + 1), cTrunc j * Real.krawtchoukOrtho 2 n j.1 x)) +
        (((n : ℝ) - 2 * (x : ℝ)) * Real.krawtchoukOrtho 2 n k x -
          z₀ * Real.krawtchoukOrtho 2 n k x) := by ring
    _ = (bt * cTrunc tIdx - z₀) * Real.krawtchoukOrtho 2 n k x +
          bk * Real.krawtchoukOrtho 2 n (k + 1) x := by
        rw [hrec_trunc', hrec_k']; ring
    _ = ((n : ℝ) - (k : ℝ)) * Real.krawtchoukOrtho 2 n k x +
          bk * Real.krawtchoukOrtho 2 n (k + 1) x := by rw [hphi]

private lemma krawtchoukOrtho_mul_sum_eq_krein {n k m : ℕ} (a : Fin (k + 1) → ℝ)
    {x : ℕ} (hx : x ≤ n) (γ : ℝ) :
    γ * Real.krawtchoukOrtho 2 n m x *
        (∑ j : Fin (k + 1), a j * Real.krawtchoukEval 2 n j.1 x) =
      ∑ r : Fin (n + 1),
        ((γ / Real.krawtchoukNormWeight 2 n m) *
            ∑ j : Fin (k + 1), a j * Real.krawtchoukKreinCoeff 2 n m j.1 r.1) *
          Real.krawtchoukEval 2 n r.1 x := by
  rw [Real.krawtchoukOrtho_def]
  calc γ * (Real.krawtchoukEval 2 n m x / Real.krawtchoukNormWeight 2 n m) *
          ∑ j : Fin (k + 1), a j * Real.krawtchoukEval 2 n j.1 x
      = ∑ j : Fin (k + 1), (γ / Real.krawtchoukNormWeight 2 n m) * a j *
          (Real.krawtchoukEval 2 n m x * Real.krawtchoukEval 2 n j.1 x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
        simp_rw [Real.krawtchoukEval_mul_krawtchoukEval 2 m _ hx, ← Fin.sum_univ_eq_sum_range,
          Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Barg–Nogin dual-LP feasible polynomial** for `1 ≤ k < n`: produces `z₀ ∈ (λ_{k-1}, λ_k)` and
dual coefficients `α : Fin (n + 1) → ℝ` with `α 0 = n - k > 0`, `0 ≤ α r`, exact Krawtchouk
evaluation `dualHammingLPPoly 2 n α x ≤ 0` for all `x` with `(n : ℝ) - 2 * x ≤ z₀`, and
`dualHammingLPPoly 2 n α 0 / α 0 = (4 * (n - k) / (n - z₀)) * n.choose k`. -/
theorem exists_bargNogin_dual_poly {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ (z₀ : ℝ) (α : Fin (n + 1) → ℝ),
      krawtchoukTruncMaxEig n (k - 1) < z₀ ∧ z₀ < krawtchoukTruncMaxEig n k ∧
      α 0 = (n : ℝ) - (k : ℝ) ∧ (∀ r, 0 ≤ α r) ∧
      (∀ x : Fin (n + 1), (n : ℝ) - 2 * (x.1 : ℝ) ≤ z₀ →
        dualHammingLPPoly 2 n α x.1 ≤ 0) ∧
      dualHammingLPPoly 2 n α 0 / α 0 =
        (4 * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - z₀)) * (n.choose k : ℝ) := by
  let t : ℕ := k - 1
  have ht_succ : t + 1 = k := Nat.sub_add_cancel hk1
  have htn : t < n := by omega
  let M := Real.krawtchoukTruncMatrix 2 n t
  -- Step 1: Extract top eigenvectors and spectral decomposition of `M = S_{n, k - 1}`.
  obtain ⟨v, lamPred, hv_pos, _, _, heig_pred, _⟩ :=
    Real.exists_pos_eigenvector_krawtchoukTruncMatrix (by norm_num : (2 : ℝ) ≤ 2) htn
  have hlamPred : krawtchoukTruncMaxEig n t = lamPred :=
    krawtchoukTruncMaxEig_eq_of_pos_eigenvector hv_pos heig_pred
  obtain ⟨w, lam, hw_pos, _, _, heig_k, _⟩ :=
    Real.exists_pos_eigenvector_krawtchoukTruncMatrix (by norm_num : (2 : ℝ) ≤ 2) hkn
  have hlam : krawtchoukTruncMaxEig n k = lam :=
    krawtchoukTruncMaxEig_eq_of_pos_eigenvector hw_pos heig_k
  have hlamPred_lt_lam : lamPred < lam := by
    rw [← hlamPred, ← hlam, ← ht_succ]
    exact krawtchoukTruncMaxEig_strictMono htn
  have hlam_lt_n : lam < (n : ℝ) := hlam ▸ krawtchoukTruncMaxEig_lt_self hkn
  have hH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; exact Real.krawtchoukTruncMatrix_symm 2 n t j i
  let U : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ := (hH.eigenvectorUnitary : Matrix _ _ ℝ)
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let μ : Fin (t + 1) → ℝ := hH.eigenvalues
  have hcol : ∀ r : Fin (t + 1), M *ᵥ (fun i ↦ U i r) = μ r • (fun i ↦ U i r) := fun r ↦ by
    simpa [U, μ] using hH.mulVec_eigenvectorBasis r
  have hMU : M * U = U * Matrix.diagonal μ := by
    ext i r
    have h1 := congrFun (hcol r) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [Matrix.mul_apply, Matrix.mul_diagonal, h1, mul_comm]
  have hUUt_inv : ∀ y : Fin (t + 1) → ℝ, U *ᵥ (Uᵀ *ᵥ y) = y := fun y ↦ by
    rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  have hUtU_inv : ∀ y : Fin (t + 1) → ℝ, Uᵀ *ᵥ (U *ᵥ y) = y := fun y ↦ by
    rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
  have hM_mulVec : ∀ y : Fin (t + 1) → ℝ, M *ᵥ y = U *ᵥ (Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ y)) :=
    fun y ↦ by
      calc M *ᵥ y = M *ᵥ (U *ᵥ (Uᵀ *ᵥ y)) := by rw [hUUt_inv]
        _ = (M * U) *ᵥ (Uᵀ *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = U *ᵥ (Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ y)) := by rw [hMU, ← Matrix.mulVec_mulVec]
  have hquad_le : ∀ u : Fin (t + 1) → ℝ,
      ∑ i, ∑ j, M i j * u i * u j ≤ lamPred * ∑ i, u i ^ 2 := fun u ↦
    (quadForm_krawtchoukTruncMatrix_two_le n t u).trans_eq (by rw [hlamPred])
  have hμ_le : ∀ r : Fin (t + 1), μ r ≤ lamPred := fun r ↦ by
    let u : Fin (t + 1) → ℝ := fun i ↦ U i r
    have hu_norm : ∑ i, u i ^ 2 = 1 := by
      simpa [Matrix.mul_apply, u, sq] using congrArg (fun A : Matrix _ _ ℝ ↦ A r r) hUtU
    have hquad := hquad_le u
    rw [hu_norm, mul_one] at hquad
    have hcol_quad : ∑ i, ∑ j, M i j * u i * u j = μ r := by
      rw [← dotProduct_mulVec_eq_sum]
      calc u ⬝ᵥ (M *ᵥ u)
          = u ⬝ᵥ (μ r • u) := by rw [show M *ᵥ u = μ r • u from hcol r]
        _ = μ r * ∑ i, u i ^ 2 := by
            rw [dotProduct_smul, smul_eq_mul, show u ⬝ᵥ u = ∑ i, u i ^ 2 by
              simp [dotProduct, sq]]
        _ = μ r := by rw [hu_norm, mul_one]
    linarith
  let tIdx : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  let bt : ℝ := Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ))
  have hbt_pos : 0 < bt := by
    dsimp [bt]
    have hnt : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt htn
    positivity
  have hr₀_ex : ∃ r₀ : Fin (t + 1), μ r₀ = lamPred ∧ U tIdx r₀ ≠ 0 := by
    let cᵥ := Uᵀ *ᵥ v
    have hM_v : M *ᵥ v = lamPred • v := funext heig_pred
    have hdiag_v : Matrix.diagonal μ *ᵥ cᵥ = lamPred • cᵥ := by
      calc Matrix.diagonal μ *ᵥ cᵥ = Uᵀ *ᵥ (U *ᵥ (Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ v))) := by
            rw [hUtU_inv]
        _ = Uᵀ *ᵥ (M *ᵥ v) := by rw [← hM_mulVec v]
        _ = lamPred • cᵥ := by rw [hM_v, Matrix.mulVec_smul]
    have hc_zero : ∀ r, μ r < lamPred → cᵥ r = 0 := fun r hr ↦ by
      have h1 := congrFun hdiag_v r
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
      have h2 : (lamPred - μ r) * cᵥ r = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hr.ne')
    have hv_sum : v tIdx = ∑ r, U tIdx r * cᵥ r := by
      have h1 := congrFun (hUUt_inv v) tIdx
      simpa [cᵥ, Matrix.mulVec, dotProduct] using h1.symm
    by_contra! hall
    have hzero : v tIdx = 0 := by
      rw [hv_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rcases eq_or_lt_of_le (hμ_le r) with heq | hlt
      · rw [hall r heq, zero_mul]
      · rw [hc_zero r hlt, mul_zero]
    linarith [hv_pos tIdx]
  obtain ⟨r₀, hr₀_mu, hr₀_U⟩ := hr₀_ex
  -- Step 2: Define the resolvent vector `cTrunc z = (z I - M)⁻¹ (bt e_t)` and prove `cTrunc z ≥ 0`.
  let cTrunc : ℝ → Fin (t + 1) → ℝ := fun z ↦ U *ᵥ fun r ↦ bt * U tIdx r / (z - μ r)
  have hcTrunc_solve : ∀ z, lamPred < z →
      ((z • (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) - M) *ᵥ cTrunc z) =
        bt • Pi.single tIdx 1 := fun z hz ↦ by
    have hsub : ∀ r, z - μ r ≠ 0 := fun r ↦ (sub_pos.mpr (lt_of_le_of_lt (hμ_le r) hz)).ne'
    have hdiag : (z • (1 : Matrix _ _ ℝ) - M) *ᵥ cTrunc z =
        U *ᵥ (fun r ↦ (z - μ r) * (bt * U tIdx r / (z - μ r))) := by
      calc (z • (1 : Matrix _ _ ℝ) - M) *ᵥ cTrunc z
          = z • (U *ᵥ (Uᵀ *ᵥ cTrunc z)) - U *ᵥ (Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ cTrunc z)) := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hUUt_inv, hM_mulVec]
        _ = U *ᵥ (z • (Uᵀ *ᵥ cTrunc z) - Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ cTrunc z)) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
        _ = U *ᵥ (fun r ↦ (z - μ r) * (bt * U tIdx r / (z - μ r))) := by
            congr 1; dsimp [cTrunc]; rw [hUtU_inv]; ext r
            simp [Matrix.mulVec_diagonal]; ring
    rw [hdiag]
    have hrhs : (fun r ↦ (z - μ r) * (bt * U tIdx r / (z - μ r))) =
        Uᵀ *ᵥ (bt • Pi.single tIdx 1) := by
      ext r
      rw [mul_div_cancel₀ _ (hsub r), Matrix.mulVec, dotProduct, Finset.sum_eq_single tIdx]
      · simp [Matrix.transpose_apply]; ring
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hm; exact absurd (Finset.mem_univ tIdx) hm
    rw [hrhs, hUUt_inv]
  have hcTrunc_nonneg : ∀ z, lamPred < z → ∀ j, 0 ≤ cTrunc z j := fun z hz j ↦
    truncMatrix_resolvent_nonneg hz hbt_pos.le hquad_le (hcTrunc_solve z hz) j
  -- Step 3: Solve `φ(z₀) = bt * cTrunc z₀ tIdx - z₀ = n - k` on `(lamPred, lam)` via IVT.
  let phi : ℝ → ℝ := fun z ↦ (∑ r, bt ^ 2 * U tIdx r ^ 2 / (z - μ r)) - z
  have hphi_eq : ∀ z, phi z = bt * cTrunc z tIdx - z := fun z ↦ by
    dsimp [phi, cTrunc, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
  let δ : ℝ := min ((lam - lamPred) / 2) (bt ^ 2 * U tIdx r₀ ^ 2 / ((n : ℝ) + lam + 1))
  have hδ_pos : 0 < δ := by
    have hU2 : 0 < U tIdx r₀ ^ 2 := sq_pos_of_ne_zero hr₀_U
    have hden : 0 < (n : ℝ) + lam + 1 := by linarith
    exact lt_min (by linarith) (div_pos (mul_pos (sq_pos_of_pos hbt_pos) hU2) hden)
  let z_lo : ℝ := lamPred + δ
  have hz_lo_gt : lamPred < z_lo := by dsimp [z_lo]; linarith
  have hz_lo_lt : z_lo < lam := by
    have h1 : δ ≤ (lam - lamPred) / 2 := min_le_left _ _
    dsimp [z_lo]; linarith
  have hphi_lo : (n : ℝ) - (k : ℝ) ≤ phi z_lo := by
    have hδ_le : δ ≤ bt ^ 2 * U tIdx r₀ ^ 2 / ((n : ℝ) + lam + 1) := min_le_right _ _
    have hr0_ge : (n : ℝ) + lam + 1 ≤ bt ^ 2 * U tIdx r₀ ^ 2 / (z_lo - μ r₀) := by
      rw [hr₀_mu, show z_lo - lamPred = δ by dsimp [z_lo]; ring, le_div_iff₀ hδ_pos]
      rw [le_div_iff₀ (by linarith : 0 < (n : ℝ) + lam + 1)] at hδ_le
      linarith
    have hterm_nn : ∀ r, 0 ≤ bt ^ 2 * U tIdx r ^ 2 / (z_lo - μ r) := fun r ↦
      div_nonneg (by positivity) (sub_pos.mpr (lt_of_le_of_lt (hμ_le r) hz_lo_gt)).le
    have hsum_ge : bt ^ 2 * U tIdx r₀ ^ 2 / (z_lo - μ r₀) ≤
        ∑ r, bt ^ 2 * U tIdx r ^ 2 / (z_lo - μ r) :=
      Finset.single_le_sum (fun r _ ↦ hterm_nn r) (Finset.mem_univ r₀)
    dsimp [phi]; linarith
  have hphi_lam : phi lam = 0 := by
    let w' : Fin (t + 1) → ℝ := fun j ↦ w ⟨j.1, by omega⟩ / w ⟨k, Nat.lt_succ_self k⟩
    have hwk_pos : 0 < w ⟨k, Nat.lt_succ_self k⟩ := hw_pos _
    have hw'_solve := truncMatrix_eigenvector_tail_solve ht_succ hw_pos heig_k
    have hw'_eq : cTrunc lam = w' := by
      let diff := cTrunc lam - w'
      have hzero : (lam • (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) - M) *ᵥ diff = 0 := by
        rw [Matrix.mulVec_sub, hcTrunc_solve lam hlamPred_lt_lam, hw'_solve, sub_self]
      have hquad_d : diff ⬝ᵥ ((lam • (1 : Matrix _ _ ℝ) - M) *ᵥ diff) = 0 := by
        rw [hzero, dotProduct_zero]
      have hM_le : diff ⬝ᵥ (M *ᵥ diff) ≤ lamPred * ∑ j, diff j ^ 2 :=
        (dotProduct_mulVec_eq_sum M diff).le.trans (hquad_le diff)
      have hlam_ge : (lam - lamPred) * ∑ j, diff j ^ 2 ≤ 0 := by
        have hexp : diff ⬝ᵥ ((lam • (1 : Matrix _ _ ℝ) - M) *ᵥ diff) =
            lam * ∑ j, diff j ^ 2 - diff ⬝ᵥ (M *ᵥ diff) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
            dotProduct_smul, smul_eq_mul, show diff ⬝ᵥ diff = ∑ j, diff j ^ 2 by
              simp [dotProduct, sq]]
        linarith
      have hdiff_sq0 : ∑ j, diff j ^ 2 = 0 := by
        have hge0 : 0 ≤ ∑ j, diff j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith
      exact funext fun j ↦ sub_eq_zero.mp (eq_zero_of_sum_sq_eq_zero hdiff_sq0 j)
    have hlast_row := heig_k ⟨k, Nat.lt_succ_self k⟩
    rw [sum_krawtchoukTruncMatrix_two_mul] at hlast_row
    dsimp only at hlast_row
    rw [dite_eq_right (lt_irrefl k), zero_add, dite_eq_left (by omega : 0 < k)] at hlast_row
    have hcast_bt : ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) = ((t : ℝ) + 1) * ((n - t : ℕ) : ℝ) := by
      have h1 : (t : ℝ) + 1 = (k : ℝ) := by exact_mod_cast ht_succ
      have h2 : n + 1 - k = n - t := by omega
      rw [h1, h2]
    rw [hcast_bt] at hlast_row
    rw [hphi_eq lam, hw'_eq]
    dsimp [w', tIdx, bt]
    have hdiv := congrArg (· / w ⟨k, Nat.lt_succ_self k⟩) hlast_row
    rw [mul_div_assoc, mul_div_cancel_right₀ _ hwk_pos.ne'] at hdiv
    change Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ)) *
        (w ⟨t, by omega⟩ / w ⟨k, Nat.lt_succ_self k⟩) - lam = 0
    have hwk_eq : (⟨k - 1, by omega⟩ : Fin (k + 1)) = ⟨t, by omega⟩ := rfl
    rw [hwk_eq] at hdiv
    linarith
  have hphi_cont : ContinuousOn phi (Set.Icc z_lo lam) := by
    refine ContinuousOn.sub (continuousOn_finsetSum Finset.univ fun r _ ↦
      ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
        fun z hz ↦ (sub_pos.mpr (lt_of_le_of_lt (hμ_le r) (lt_of_lt_of_le hz_lo_gt hz.1))).ne')
      continuousOn_id
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkn)
  obtain ⟨z₀, hz₀_mem, hz₀_phi⟩ := intermediate_value_Icc' hz_lo_lt.le hphi_cont
    ⟨by linarith, hphi_lo⟩
  have hz₀_gt : lamPred < z₀ := lt_of_lt_of_le hz_lo_gt hz₀_mem.1
  have hz₀_lt : z₀ < lam := lt_of_le_of_ne hz₀_mem.2 fun h ↦ by
    rw [h, hphi_lam] at hz₀_phi; linarith
  -- Step 4: Build nonnegative dual coefficients `α` via Krein linearization.
  let c : Fin (k + 1) → ℝ := fun j ↦ if hj : j.1 < k then cTrunc z₀ ⟨j.1, by omega⟩ else 1
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ by
    dsimp [c]; split_ifs with hj
    · exact hcTrunc_nonneg z₀ hz₀_gt ⟨j.1, by omega⟩
    · exact zero_le_one
  have hc_last : c ⟨k, Nat.lt_succ_self k⟩ = 1 := dite_eq_right (lt_irrefl k)
  let bk : ℝ := Real.sqrt (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ))
  have hbk_pos : 0 < bk := by
    dsimp [bk]
    have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
    positivity
  let a : Fin (k + 1) → ℝ := fun j ↦ c j / Real.krawtchoukNormWeight 2 n j.1
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ div_nonneg (hc_nn j) (Real.sqrt_nonneg _)
  have hwtk_pos : 0 < Real.krawtchoukNormWeight 2 n k :=
    Real.krawtchoukNormWeight_pos (by norm_num) hkn.le
  have hwtk1_pos : 0 < Real.krawtchoukNormWeight 2 n (k + 1) :=
    Real.krawtchoukNormWeight_pos (by norm_num) hkn
  let β₁ : ℝ := ((n : ℝ) - (k : ℝ)) / Real.krawtchoukNormWeight 2 n k
  let β₂ : ℝ := bk / Real.krawtchoukNormWeight 2 n (k + 1)
  have hβ₁_nn : 0 ≤ β₁ := div_nonneg hnk_pos.le hwtk_pos.le
  have hβ₂_nn : 0 ≤ β₂ := div_nonneg hbk_pos.le hwtk1_pos.le
  let α : Fin (n + 1) → ℝ := fun r ↦
    β₁ * (∑ j : Fin (k + 1), a j * Real.krawtchoukKreinCoeff 2 n k j.1 r.1) +
    β₂ * (∑ j : Fin (k + 1), a j * Real.krawtchoukKreinCoeff 2 n (k + 1) j.1 r.1)
  have hα0 : α 0 = (n : ℝ) - (k : ℝ) := by
    dsimp only [α]
    have h1 : ∑ j : Fin (k + 1), a j * Real.krawtchoukKreinCoeff 2 n k j.1 0 =
        Real.krawtchoukNormWeight 2 n k := by
      rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
      · rw [Real.krawtchoukKreinCoeff_zero_right, ite_eq_left rfl,
          ← Real.krawtchoukNormWeight_sq (by norm_num) n k]
        dsimp [a]; rw [hc_last]; field_simp [hwtk_pos.ne']
      · intro j _ hj
        rw [Real.krawtchoukKreinCoeff_zero_right,
          ite_eq_right (fun h ↦ hj (Fin.ext h.symm)), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : ∑ j : Fin (k + 1), a j * Real.krawtchoukKreinCoeff 2 n (k + 1) j.1 0 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Real.krawtchoukKreinCoeff_zero_right, ite_eq_right (by omega), mul_zero]
    rw [Fin.val_zero, h1, h2, mul_zero, add_zero]
    dsimp [β₁]; exact div_mul_cancel₀ _ hwtk_pos.ne'
  have hα_nn : ∀ r, 0 ≤ α r := fun r ↦
    add_nonneg (mul_nonneg hβ₁_nn (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_nn j)
      (Real.krawtchoukKreinCoeff_nonneg (by norm_num) n k j.1 r.1)))
      (mul_nonneg hβ₂_nn (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_nn j)
      (Real.krawtchoukKreinCoeff_nonneg (by norm_num) n (k + 1) j.1 r.1)))
  -- Step 5: Identify `dualHammingLPPoly 2 n α x = (n - 2x - z₀) P(x)^2` and evaluate at `0`.
  let P : ℕ → ℝ := fun x ↦ ∑ j : Fin (k + 1), c j * Real.krawtchoukOrtho 2 n j.1 x
  have hP_eval : ∀ x, P x = ∑ j : Fin (k + 1), a j * Real.krawtchoukEval 2 n j.1 x := fun x ↦ by
    dsimp [P, a]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.krawtchoukOrtho_def]; ring
  have hlin : ∀ x ≤ n, ((n : ℝ) - 2 * (x : ℝ) - z₀) * P x =
      ((n : ℝ) - (k : ℝ)) * Real.krawtchoukOrtho 2 n k x +
        bk * Real.krawtchoukOrtho 2 n (k + 1) x := fun x hx ↦ by
    let cp : ℕ → ℝ := fun j ↦ if hj : j < k + 1 then c ⟨j, hj⟩ else 0
    have hP_split : P x = (∑ j : Fin (t + 1), cTrunc z₀ j * Real.krawtchoukOrtho 2 n j.1 x) +
        Real.krawtchoukOrtho 2 n k x := by
      calc P x = ∑ j : Fin (k + 1), cp j.1 * Real.krawtchoukOrtho 2 n j.1 x := by
            dsimp [P]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [cp]; rw [ite_eq_left j.2]
        _ = ∑ j ∈ Finset.range (k + 1), cp j * Real.krawtchoukOrtho 2 n j x :=
            Fin.sum_univ_eq_sum_range (fun j ↦ cp j * Real.krawtchoukOrtho 2 n j x) (k + 1)
        _ = (∑ j ∈ Finset.range (t + 1), cp j * Real.krawtchoukOrtho 2 n j x) +
              cp k * Real.krawtchoukOrtho 2 n k x := by
            rw [← ht_succ, Finset.sum_range_succ, ht_succ]
        _ = (∑ j : Fin (t + 1), cTrunc z₀ j * Real.krawtchoukOrtho 2 n j.1 x) +
              Real.krawtchoukOrtho 2 n k x := by
            congr 1
            · rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj : j.1 < k := by omega
              have hj1 : j.1 < k + 1 := by omega
              dsimp [cp, c]; rw [dite_eq_left hj1, ite_eq_left hj]
            · have hk1' : k < k + 1 := Nat.lt_succ_self k
              dsimp [cp]; rw [dite_eq_left hk1', hc_last, one_mul]
    rw [hP_split]
    exact resolvent_linear_identity ht_succ htn hkn (hcTrunc_solve z₀ hz₀_gt)
      (by rw [← hphi_eq z₀]; exact hz₀_phi) hx
  have hpoly : ∀ x ≤ n, dualHammingLPPoly 2 n α x =
      ((n : ℝ) - 2 * (x : ℝ) - z₀) * P x ^ 2 := fun x hx ↦ by
    have hF_split : ((n : ℝ) - 2 * (x : ℝ) - z₀) * P x ^ 2 =
        ((n : ℝ) - (k : ℝ)) * Real.krawtchoukOrtho 2 n k x * P x +
          bk * Real.krawtchoukOrtho 2 n (k + 1) x * P x := by
      calc ((n : ℝ) - 2 * (x : ℝ) - z₀) * P x ^ 2
          = (((n : ℝ) - 2 * (x : ℝ) - z₀) * P x) * P x := by ring
        _ = (((n : ℝ) - (k : ℝ)) * Real.krawtchoukOrtho 2 n k x +
              bk * Real.krawtchoukOrtho 2 n (k + 1) x) * P x := by rw [hlin x hx]
        _ = _ := by ring
    have hpart1 : ((n : ℝ) - (k : ℝ)) * Real.krawtchoukOrtho 2 n k x * P x =
        ∑ r : Fin (n + 1),
          (β₁ * ∑ j : Fin (k + 1), a j * Real.krawtchoukKreinCoeff 2 n k j.1 r.1) *
            Real.krawtchoukEval 2 n r.1 x := by
      rw [hP_eval]
      exact krawtchoukOrtho_mul_sum_eq_krein a hx ((n : ℝ) - (k : ℝ))
    have hpart2 : bk * Real.krawtchoukOrtho 2 n (k + 1) x * P x =
        ∑ r : Fin (n + 1),
          (β₂ * ∑ j : Fin (k + 1), a j * Real.krawtchoukKreinCoeff 2 n (k + 1) j.1 r.1) *
            Real.krawtchoukEval 2 n r.1 x := by
      rw [hP_eval]
      exact krawtchoukOrtho_mul_sum_eq_krein a hx bk
    rw [hF_split, hpart1, hpart2, ← Finset.sum_add_distrib, dualHammingLPPoly_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hK := Real.krawtchoukEval_natCast 2 n r.1 x
    push_cast at hK
    dsimp only [α]
    rw [← hK]; ring
  have hP0_eq : ((n : ℝ) - z₀) * P 0 = 2 * ((n : ℝ) - (k : ℝ)) * Real.sqrt (n.choose k) := by
    have hlin0 := hlin 0 (Nat.zero_le n)
    rw [Nat.cast_zero, mul_zero, sub_zero] at hlin0
    have hwk0 : Real.krawtchoukOrtho 2 n k 0 = Real.sqrt (n.choose k) := by
      rw [Real.krawtchoukOrtho_zero_wt (by norm_num : (1 : ℝ) ≤ 2), Real.krawtchoukNormWeight_def]
      norm_num
    have hbk_wk1 : bk * Real.krawtchoukOrtho 2 n (k + 1) 0 =
        ((n : ℝ) - (k : ℝ)) * Real.sqrt (n.choose k) := by
      rw [Real.krawtchoukOrtho_zero_wt (by norm_num : (1 : ℝ) ≤ 2), Real.krawtchoukNormWeight_def,
        show (2 : ℝ) - 1 = 1 by norm_num, one_pow, mul_one]
      have hch : ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) = ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
        exact_mod_cast (by linarith [Nat.choose_succ_right_eq n k] :
          (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
      have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub hkn.le
      dsimp [bk]
      rw [← Real.sqrt_mul (by positivity),
        show ((k : ℝ) + 1) * ((n - k : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
          ((n - k : ℕ) : ℝ) * (((k : ℝ) + 1) * (n.choose (k + 1) : ℝ)) by ring,
        hch, hsub, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnk_pos.le]
    rw [hlin0, hwk0, hbk_wk1]; ring
  have hnz0 : (n : ℝ) - z₀ ≠ 0 := (sub_pos.mpr (lt_trans hz₀_lt hlam_lt_n)).ne'
  have hP0_val : P 0 = 2 * ((n : ℝ) - (k : ℝ)) * Real.sqrt (n.choose k) / ((n : ℝ) - z₀) :=
    eq_div_of_mul_eq hnz0 (by linarith)
  have hratio : dualHammingLPPoly 2 n α 0 / α 0 =
      (4 * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - z₀)) * (n.choose k : ℝ) := by
    rw [hpoly 0 (Nat.zero_le n), Nat.cast_zero, mul_zero, sub_zero, hα0, hP0_val, div_pow,
      mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp [hnz0, hnk_pos.ne']; ring
  refine ⟨z₀, α, hlamPred ▸ hz₀_gt, hlam ▸ hz₀_lt, hα0, hα_nn, fun x hx ↦ ?_, hratio⟩
  rw [hpoly x.1 (Nat.lt_succ_iff.mp x.2)]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _)

end BargNoginResolvent

/-! ### 2. Barg–Nogin Spectral Linear Programming Upper Bounds -/

section BargNoginUpperBounds

/-- **Barg–Nogin Spectral LP Upper Bound on `TauCeti.hammingLPBound 2 n d`** (`1 ≤ k < n`):
whenever `n - 2d ≤ krawtchoukTruncMaxEig n (k - 1)`,
`LP_2(n, d) ≤ (4 * (n - k) / (n - krawtchoukTruncMaxEig n k)) * n.choose k`. -/
theorem hammingLPBound_two_le_bargNogin {n d k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hlam : (n : ℝ) - 2 * (d : ℝ) ≤ krawtchoukTruncMaxEig n (k - 1)) :
    hammingLPBound 2 n d ≤
      (4 * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - krawtchoukTruncMaxEig n k)) * (n.choose k : ℝ) := by
  obtain ⟨z₀, α, hgt, hlt, hα0, hα_nn, hneg, hratio⟩ := exists_bargNogin_dual_poly hk1 hkn
  have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkn)
  have hlam_lt : krawtchoukTruncMaxEig n k < (n : ℝ) := krawtchoukTruncMaxEig_lt_self hkn
  have hfeas : IsDualHammingLPFeasible 2 n d α := isDualHammingLPFeasible_iff.mpr
    ⟨hα0 ▸ hnk, hα_nn, fun i _ hdi ↦ hneg i (by
      have hdx : (d : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hdi
      linarith)⟩
  have hlp := (hammingLPBound_le_of_isDualHammingLPFeasible (by decide : 1 ≤ 2) hfeas).trans_eq
    hratio
  refine hlp.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr hlam_lt) (by linarith)) (Nat.cast_nonneg _))

/-- **Barg–Nogin Spectral LP Upper Bound on `TauCeti.maxHammingCodeCard 2 n d`** (`1 ≤ k < n`). -/
theorem maxHammingCodeCard_two_le_bargNogin {n d k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hlam : (n : ℝ) - 2 * (d : ℝ) ≤ krawtchoukTruncMaxEig n (k - 1)) :
    (maxHammingCodeCard 2 n d : ℝ) ≤
      (4 * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - krawtchoukTruncMaxEig n k)) * (n.choose k : ℝ) :=
  (maxHammingCodeCard_le_hammingLPBound (by decide : 1 ≤ 2) n d).trans
    (hammingLPBound_two_le_bargNogin hk1 hkn hlam)

/-- **Barg–Nogin Spectral LP Upper Bound** for any finite binary code `C : Finset (ι → α)` of
length `n` and pairwise Hamming distance at least `d` (`1 ≤ k < n`). -/
theorem card_two_le_bargNogin {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {n d k : ℕ} {C : Finset (ι → α)} (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hn : Fintype.card ι = n) (hα : Fintype.card α = 2) (hk1 : 1 ≤ k) (hkn : k < n)
    (hlam : (n : ℝ) - 2 * (d : ℝ) ≤ krawtchoukTruncMaxEig n (k - 1)) :
    (C.card : ℝ) ≤
      (4 * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - krawtchoukTruncMaxEig n k)) * (n.choose k : ℝ) :=
  (by exact_mod_cast card_le_maxHammingCodeCard hC hn hα :
      (C.card : ℝ) ≤ (maxHammingCodeCard 2 n d : ℝ)).trans
    (maxHammingCodeCard_two_le_bargNogin hk1 hkn hlam)

end BargNoginUpperBounds

/-! ### 3. Boundary-Equality Witness -/

section Witness

/-- **Barg–Nogin boundary-equality witness (`n = 9, d = 3, k = 2`)**: `λ_1 = 3 = 9 - 2 * 3` holds
with equality, `λ_2 = 5 < 9` via positive eigenvector `(3, 5, 4)`, and Barg–Nogin evaluates to
`4 * (9 - 2) / (9 - 5) * 9.choose 2 = 252`. -/
theorem bargNogin_witness_nine_three_two :
    krawtchoukTruncMaxEig 9 1 = 3 ∧
      krawtchoukTruncMaxEig 9 2 = 5 ∧
      (maxHammingCodeCard 2 9 3 : ℝ) ≤ 252 := by
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlam1 : krawtchoukTruncMaxEig 9 1 = 3 := by
    refine krawtchoukTruncMaxEig_eq_of_pos_eigenvector (v := fun _ ↦ 1) (fun _ ↦ one_pos) fun i ↦ ?_
    rw [sum_krawtchoukTruncMatrix_two_mul]
    fin_cases i <;> (norm_num; exact h9)
  have hlam2 : krawtchoukTruncMaxEig 9 2 = 5 := by
    let v : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 else if i = 1 then 5 else 4
    have hv_pos : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
    refine krawtchoukTruncMaxEig_eq_of_pos_eigenvector hv_pos fun i ↦ ?_
    rw [sum_krawtchoukTruncMatrix_two_mul]
    fin_cases i <;> (dsimp [v]; norm_num; (try rw [h9]); (try rw [h16]); norm_num)
  have hbn := maxHammingCodeCard_two_le_bargNogin (n := 9) (d := 3) (k := 2) (by decide) (by decide)
    (by rw [show 2 - 1 = 1 by rfl, hlam1]; norm_num)
  rw [hlam2] at hbn
  exact ⟨hlam1, hlam2, hbn.trans_eq (by norm_num [show Nat.choose 9 2 = 36 by decide])⟩

end Witness

end InformationTheory
