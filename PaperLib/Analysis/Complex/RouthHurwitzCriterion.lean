module

public import PaperLib.Analysis.Complex.HurwitzStability

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Routh--Hurwitz Stability Criterion and Right-Half-Plane Root Theorem

This module proves the full Routh--Hurwitz stability theorem (Hurwitz, 1895) via Routh reduction
and a homotopy argument using Rouché's theorem (`TauCeti.rouche_add_exists_eq_zero_iff`), derives
positivity of all leading principal Hurwitz minors and right-half-plane root existence whenever a
minor is strictly negative, and provides cubic and quartic counterexample/sharpness witnesses.

## Main declarations

* `Polynomial.isHurwitzStable_iff_forall_routhHurwitzMinor_pos`: the Routh--Hurwitz theorem
  (Hurwitz, 1895): a real polynomial `f` with `0 < f.leadingCoeff` is Hurwitz-stable if and only
  if `0 < f.routhHurwitzMinor k` for all `1 ≤ k ≤ f.natDegree`.
* `Polynomial.IsHurwitzStable.routhHurwitzMinor_pos`,
  `Polynomial.IsHurwitzStable.routhHurwitzMinor_one_pos`,
  `Polynomial.IsHurwitzStable.routhHurwitzMinor_two_pos`,
  `Polynomial.not_isHurwitzStable_of_routhHurwitzMinor_nonpos`,
  `Polynomial.not_isHurwitzStable_of_routhHurwitzMinor_two_nonpos`,
  `Polynomial.exists_re_pos_of_routhHurwitzMinor_neg`,
  `Polynomial.exists_re_pos_of_routhHurwitzMinor_two_neg`: positivity of minors and existence of an
  open right-half-plane root whenever some minor `Δ_k(f) < 0`.
* `Polynomial.not_isHurwitzStable_cubic_counterexample`,
  `Polynomial.not_isHurwitzStable_quartic_minors_two_pos`: negative and sharpness witnesses.
-/

public section

open Complex Matrix Filter Topology
open scoped BigOperators

namespace Polynomial

private theorem algebraMap_real_eq (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := rfl

private lemma coeff_X_mul_eq (g : Polynomial ℝ) (k : ℕ) :
    (X * g).coeff k = if 1 ≤ k then g.coeff (k - 1) else 0 := by
  cases k with
  | zero => simp
  | succ k => simp

private def signedCoeff (f : Polynomial ℝ) (m : ℤ) : ℝ :=
  if 0 ≤ m then f.coeff m.toNat else 0

private lemma signedCoeff_ofNat (f : Polynomial ℝ) (n : ℕ) : signedCoeff f (n : ℤ) = f.coeff n := by
  simp [signedCoeff]

private lemma signedCoeff_neg (f : Polynomial ℝ) {m : ℤ} (hm : m < 0) : signedCoeff f m = 0 := by
  simp [signedCoeff, not_le.mpr hm]

private lemma routhHurwitzMatrix_eq_signedCoeff (f : Polynomial ℝ) (k : ℕ) (i j : Fin k) :
    f.routhHurwitzMatrix k i j =
      signedCoeff f ((f.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1) := by
  rw [routhHurwitzMatrix_apply]
  rfl

/-! ### Routh Reduction, Homotopy, and the Full Routh--Hurwitz Theorem -/

section RouthReduction

private noncomputable def routhTopPart (f : Polynomial ℝ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range ((f.natDegree + 1) / 2),
    Polynomial.monomial (f.natDegree - 1 - 2 * s) (f.coeff (f.natDegree - 1 - 2 * s))

private noncomputable def routhReduce (f : Polynomial ℝ) : Polynomial ℝ :=
  f - C (f.leadingCoeff / f.coeff (f.natDegree - 1)) * X * routhTopPart f

private lemma routhTopPart_coeff {f : Polynomial ℝ} (hd : 1 ≤ f.natDegree) (m : ℕ) :
    (routhTopPart f).coeff m =
      if m ≤ f.natDegree - 1 ∧ (f.natDegree - 1 - m) % 2 = 0 then f.coeff m else 0 := by
  dsimp only [routhTopPart]
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases hm : m ≤ f.natDegree - 1 ∧ (f.natDegree - 1 - m) % 2 = 0
  · rw [ite_eq_left hm]
    have hs_lt : (f.natDegree - 1 - m) / 2 < (f.natDegree + 1) / 2 := by omega
    rw [Finset.sum_eq_single ((f.natDegree - 1 - m) / 2)]
    · have hid : f.natDegree - 1 - 2 * ((f.natDegree - 1 - m) / 2) = m := by omega
      rw [ite_eq_left hid, hid]
    · intro s hs hsne
      rw [Finset.mem_range] at hs
      have h2s : 2 * s ≤ f.natDegree - 1 := by
        have := Nat.mul_div_le (f.natDegree + 1) 2
        omega
      rw [ite_eq_right]
      omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr hs_lt) hnot
  · rw [ite_eq_right hm, Finset.sum_eq_zero]
    intro s hs
    rw [Finset.mem_range] at hs
    rw [ite_eq_right]
    omega

private lemma routhReduce_coeff {f : Polynomial ℝ} (hd : 1 ≤ f.natDegree) (m : ℕ) :
    (routhReduce f).coeff m =
      if 1 ≤ m ∧ m ≤ f.natDegree ∧ (f.natDegree - m) % 2 = 0 then
        f.coeff m - (f.leadingCoeff / f.coeff (f.natDegree - 1)) * f.coeff (m - 1)
      else f.coeff m := by
  dsimp only [routhReduce]
  rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_eq, routhTopPart_coeff hd]
  cases m with
  | zero => simp
  | succ m' =>
    have hm1 : 1 ≤ m' + 1 := by omega
    rw [ite_eq_left hm1, Nat.add_sub_cancel]
    by_cases hcond : m' ≤ f.natDegree - 1 ∧ (f.natDegree - 1 - m') % 2 = 0
    · have hall : 1 ≤ m' + 1 ∧ m' + 1 ≤ f.natDegree ∧ (f.natDegree - (m' + 1)) % 2 = 0 := by
        refine ⟨hm1, by omega, ?_⟩
        have hsub : f.natDegree - (m' + 1) = f.natDegree - 1 - m' := by omega
        rw [hsub]
        exact hcond.2
      rw [ite_eq_left hcond, ite_eq_left hall]
    · have hnot : ¬ (1 ≤ m' + 1 ∧ m' + 1 ≤ f.natDegree ∧ (f.natDegree - (m' + 1)) % 2 = 0) := by
        intro ⟨_, hle, hev⟩
        apply hcond
        have hsub : f.natDegree - (m' + 1) = f.natDegree - 1 - m' := by omega
        exact ⟨by omega, hsub ▸ hev⟩
      rw [ite_eq_right hcond, mul_zero, sub_zero, ite_eq_right hnot]

private lemma routhReduce_coeff_natDegree {f : Polynomial ℝ} (hd : 1 ≤ f.natDegree)
    (ha1 : f.coeff (f.natDegree - 1) ≠ 0) :
    (routhReduce f).coeff f.natDegree = 0 := by
  dsimp only [routhReduce]
  rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_eq, ite_eq_left hd,
    routhTopPart_coeff hd]
  have hsub : f.natDegree - 1 ≤ f.natDegree - 1 ∧
      (f.natDegree - 1 - (f.natDegree - 1)) % 2 = 0 := by simp
  rw [ite_eq_left hsub, ← leadingCoeff, div_mul_cancel₀ _ ha1, sub_self]

private lemma routhReduce_natDegree_eq {f : Polynomial ℝ} (hd : 1 ≤ f.natDegree)
    (ha1 : f.coeff (f.natDegree - 1) ≠ 0) :
    (routhReduce f).natDegree = f.natDegree - 1 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rcases eq_or_lt_of_le (Nat.lt_iff_add_one_le.mp hm) with heq | hlt
    · have heq' : m = f.natDegree := by omega
      subst heq'
      exact routhReduce_coeff_natDegree hd ha1
    · have hmgt : f.natDegree < m := by omega
      rw [routhReduce_coeff hd]
      have hnot : ¬ (1 ≤ m ∧ m ≤ f.natDegree ∧ (f.natDegree - m) % 2 = 0) := by omega
      rw [ite_eq_right hnot, coeff_eq_zero_of_natDegree_lt hmgt]
  · apply le_natDegree_of_ne_zero
    rw [routhReduce_coeff hd]
    have hsub1 : f.natDegree - (f.natDegree - 1) = 1 := by omega
    have hnot : ¬ (1 ≤ f.natDegree - 1 ∧ f.natDegree - 1 ≤ f.natDegree ∧
        (f.natDegree - (f.natDegree - 1)) % 2 = 0) := by
      simp [hsub1]
    rw [ite_eq_right hnot]
    exact ha1

private lemma routhReduce_leadingCoeff {f : Polynomial ℝ} (hd : 1 ≤ f.natDegree)
    (ha1 : f.coeff (f.natDegree - 1) ≠ 0) :
    (routhReduce f).leadingCoeff = f.coeff (f.natDegree - 1) := by
  rw [leadingCoeff, routhReduce_natDegree_eq hd ha1, routhReduce_coeff hd]
  have hsub1 : f.natDegree - (f.natDegree - 1) = 1 := by omega
  have hnot : ¬ (1 ≤ f.natDegree - 1 ∧ f.natDegree - 1 ≤ f.natDegree ∧
      (f.natDegree - (f.natDegree - 1)) % 2 = 0) := by
    simp [hsub1]
  rw [ite_eq_right hnot]

private lemma signedCoeff_routhReduce {f : Polynomial ℝ} (hd : 1 ≤ f.natDegree)
    (ha1 : f.coeff (f.natDegree - 1) ≠ 0) (m : ℤ) :
    signedCoeff (routhReduce f) m =
      if ((f.natDegree : ℤ) - 1 - m) % 2 = 0 then signedCoeff f m
      else signedCoeff f m -
        (f.leadingCoeff / f.coeff (f.natDegree - 1)) * signedCoeff f (m - 1) := by
  by_cases hm : 0 ≤ m
  · have hm_nat : m = (m.toNat : ℤ) := by omega
    rw [hm_nat, signedCoeff_ofNat, signedCoeff_ofNat]
    by_cases heven : ((f.natDegree : ℤ) - 1 - (m.toNat : ℤ)) % 2 = 0
    · rw [ite_eq_left heven]
      rcases le_or_gt m.toNat f.natDegree with hle | hgt
      · rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at heven
          omega
        · rw [routhReduce_coeff hd]
          have hnot : ¬ (1 ≤ m.toNat ∧ m.toNat ≤ f.natDegree ∧
              (f.natDegree - m.toNat) % 2 = 0) := by omega
          rw [ite_eq_right hnot]
      · rw [coeff_eq_zero_of_natDegree_lt hgt,
          coeff_eq_zero_of_natDegree_lt (by rw [routhReduce_natDegree_eq hd ha1]; omega)]
    · rw [ite_eq_right heven]
      have hmod : ((f.natDegree : ℤ) - 1 - (m.toNat : ℤ)) % 2 = 1 := by omega
      rcases eq_or_ne m.toNat 0 with h0 | hm_pos
      · rw [h0, Nat.cast_zero, signedCoeff_neg f (by norm_num), mul_zero, sub_zero,
          routhReduce_coeff hd]
        simp
      · have hm1 : 1 ≤ m.toNat := Nat.one_le_iff_ne_zero.mpr hm_pos
        have hm1_eq : (m.toNat : ℤ) - 1 = ((m.toNat - 1 : ℕ) : ℤ) := by omega
        rw [hm1_eq, signedCoeff_ofNat]
        rcases le_or_gt m.toNat f.natDegree with hle | hgt
        · rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq, routhReduce_coeff_natDegree hd ha1, ← leadingCoeff, div_mul_cancel₀ _ ha1,
              sub_self]
          · rw [routhReduce_coeff hd]
            have hcond : 1 ≤ m.toNat ∧ m.toNat ≤ f.natDegree ∧
                (f.natDegree - m.toNat) % 2 = 0 := ⟨hm1, hle, by omega⟩
            rw [ite_eq_left hcond]
        · have hm1_gt : f.natDegree < m.toNat - 1 := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_eq_zero_of_natDegree_lt hm1_gt,
            coeff_eq_zero_of_natDegree_lt (by rw [routhReduce_natDegree_eq hd ha1]; omega),
            mul_zero, sub_zero]
  · have hm_neg : m < 0 := by omega
    rw [signedCoeff_neg (routhReduce f) hm_neg, signedCoeff_neg f hm_neg,
      signedCoeff_neg f (by omega), mul_zero, sub_zero, ite_self]

private lemma routhHurwitzMinor_succ_eq {f : Polynomial ℝ} (hd : 1 ≤ f.natDegree)
    (ha1 : f.coeff (f.natDegree - 1) ≠ 0) (k : ℕ) :
    f.routhHurwitzMinor (k + 1) =
      f.coeff (f.natDegree - 1) * (routhReduce f).routhHurwitzMinor k := by
  let c : ℝ := f.leadingCoeff / f.coeff (f.natDegree - 1)
  let H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := f.routhHurwitzMatrix (k + 1)
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i r : Fin (k + 1) ↦
      if r = i then 1 else if (i : ℕ) % 2 = 1 ∧ (r : ℕ) + 1 = (i : ℕ) then -c else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    simp only [L, Matrix.of_apply]
    have hne : j ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hij'
    have hnot : ¬ ((i : ℕ) % 2 = 1 ∧ (j : ℕ) + 1 = (i : ℕ)) := by omega
    rw [ite_eq_right hne, ite_eq_right hnot]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [L]
  let H' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := L * H
  have hH'_entry : ∀ i j : Fin (k + 1),
      H' i j = if (i : ℕ) % 2 = 0 then H i j
        else H i j - c * H ⟨(i : ℕ) - 1, by omega⟩ j := by
    intro i j
    simp only [H', Matrix.mul_apply, L, Matrix.of_apply]
    by_cases heven : (i : ℕ) % 2 = 0
    · rw [ite_eq_left heven, Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        have hnot : ¬ ((i : ℕ) % 2 = 1 ∧ (r : ℕ) + 1 = (i : ℕ)) := by omega
        rw [ite_eq_right hri, ite_eq_right hnot, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    · rw [ite_eq_right heven]
      have hi1 : 1 ≤ (i : ℕ) := by omega
      let i_prev : Fin (k + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hne_prev : i_prev ≠ i := Fin.ne_of_val_ne (by dsimp [i_prev]; omega)
      have hsum : ∑ r : Fin (k + 1),
          (if r = i then (1 : ℝ) else if (i : ℕ) % 2 = 1 ∧ (r : ℕ) + 1 = (i : ℕ) then -c else 0) *
            H r j =
          H i j + (-c) * H i_prev j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ i_prev⟩)]
        have hzero : ∑ r ∈ (Finset.univ.erase i).erase i_prev,
            (if r = i then (1 : ℝ)
              else if (i : ℕ) % 2 = 1 ∧ (r : ℕ) + 1 = (i : ℕ) then -c else 0) * H r j = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hr
          have hri : r ≠ i := hr.2.1
          have hrp : (r : ℕ) + 1 ≠ (i : ℕ) := by
            intro h
            apply hr.1
            exact Fin.ext (by dsimp [i_prev]; omega)
          rw [ite_eq_right hri, ite_eq_right (by tauto), zero_mul]
        rw [hzero, add_zero, ite_eq_left rfl, one_mul, ite_eq_right hne_prev]
        have hcond : (i : ℕ) % 2 = 1 ∧ (i_prev : ℕ) + 1 = (i : ℕ) := by
          dsimp [i_prev]; omega
        rw [ite_eq_left hcond]
      rw [hsum]
      ring
  have hcol0 : ∀ i : Fin (k + 1), H' i 0 = if i = 0 then f.coeff (f.natDegree - 1) else 0 := by
    intro i
    rw [hH'_entry]
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hine
    · have hieq : i = 0 := Fin.ext hi0
      subst hieq
      simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte]
      dsimp only [H]
      rw [routhHurwitzMatrix_eq_signedCoeff]
      have hsub : ((f.natDegree : ℤ) + ((0 : Fin (k + 1)) : ℤ) - 2 * ((0 : Fin (k + 1)) : ℤ) - 1) =
          ((f.natDegree - 1 : ℕ) : ℤ) := by simp; omega
      rw [hsub, signedCoeff_ofNat]
    · have hi_ne : i ≠ 0 := fun h ↦ hine (congrArg Fin.val h)
      rw [ite_eq_right hi_ne]
      by_cases heven : (i : ℕ) % 2 = 0
      · rw [ite_eq_left heven]
        dsimp only [H]
        rw [routhHurwitzMatrix_eq_signedCoeff]
        have hgt : f.natDegree < ((f.natDegree : ℤ) + (i : ℤ) - 1).toNat := by omega
        have htoNat : (f.natDegree : ℤ) + (i : ℤ) - 2 * ((0 : Fin (k + 1)) : ℤ) - 1 =
            ((((f.natDegree : ℤ) + (i : ℤ) - 1).toNat : ℕ) : ℤ) := by simp; omega
        rw [htoNat, signedCoeff_ofNat, coeff_eq_zero_of_natDegree_lt hgt]
      · rw [ite_eq_right heven]
        by_cases hi1 : (i : ℕ) = 1
        · dsimp only [H]
          rw [routhHurwitzMatrix_eq_signedCoeff, routhHurwitzMatrix_eq_signedCoeff]
          have h1 : (f.natDegree : ℤ) + (i : ℤ) - 2 * ((0 : Fin (k + 1)) : ℤ) - 1 =
              (f.natDegree : ℤ) := by simp [hi1]
          have h2 : (f.natDegree : ℤ) + ((⟨(i : ℕ) - 1, by omega⟩ : Fin (k + 1)) : ℤ) -
              2 * ((0 : Fin (k + 1)) : ℤ) - 1 = ((f.natDegree - 1 : ℕ) : ℤ) := by
            simp [hi1]; omega
          rw [h1, h2, signedCoeff_ofNat, signedCoeff_ofNat]
          dsimp only [c]
          rw [← leadingCoeff, div_mul_cancel₀ _ ha1, sub_self]
        · dsimp only [H]
          rw [routhHurwitzMatrix_eq_signedCoeff, routhHurwitzMatrix_eq_signedCoeff]
          have hgt1 : f.natDegree < ((f.natDegree : ℤ) + (i : ℤ) - 1).toNat := by omega
          have hgt2 : f.natDegree <
              ((f.natDegree : ℤ) + (((i : ℕ) - 1 : ℕ) : ℤ) - 1).toNat := by omega
          have heq1 : (f.natDegree : ℤ) + (i : ℤ) - 2 * ((0 : Fin (k + 1)) : ℤ) - 1 =
              ((((f.natDegree : ℤ) + (i : ℤ) - 1).toNat : ℕ) : ℤ) := by simp; omega
          have heq2 : (f.natDegree : ℤ) + ((⟨(i : ℕ) - 1, by omega⟩ : Fin (k + 1)) : ℤ) -
              2 * ((0 : Fin (k + 1)) : ℤ) - 1 =
              ((((f.natDegree : ℤ) + (((i : ℕ) - 1 : ℕ) : ℤ) - 1).toNat : ℕ) : ℤ) := by
            simp; omega
          rw [heq1, heq2, signedCoeff_ofNat, signedCoeff_ofNat,
            coeff_eq_zero_of_natDegree_lt hgt1, coeff_eq_zero_of_natDegree_lt hgt2,
            mul_zero, sub_zero]
  have hsub : H'.submatrix Fin.succ Fin.succ = (routhReduce f).routhHurwitzMatrix k := by
    ext i j
    rw [Matrix.submatrix_apply, hH'_entry, routhHurwitzMatrix_eq_signedCoeff,
      routhReduce_natDegree_eq hd ha1]
    have hm_eq : (((f.natDegree - 1 : ℕ) : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1) =
        (f.natDegree : ℤ) + ((i : ℤ) + 1) - 2 * ((j : ℤ) + 1) - 1 := by omega
    rw [hm_eq, signedCoeff_routhReduce hd ha1]
    by_cases hieven : ((i : ℕ) + 1) % 2 = 0
    · simp only [Fin.val_succ, hieven, ↓reduceIte]
      have hpar : ((f.natDegree : ℤ) - 1 -
          ((f.natDegree : ℤ) + ((i : ℤ) + 1) - 2 * ((j : ℤ) + 1) - 1)) % 2 = 0 := by omega
      rw [ite_eq_left hpar]
      dsimp only [H]
      rw [routhHurwitzMatrix_eq_signedCoeff]
      simp
    · simp only [Fin.val_succ, hieven, ↓reduceIte]
      have hpar : ((f.natDegree : ℤ) - 1 -
          ((f.natDegree : ℤ) + ((i : ℤ) + 1) - 2 * ((j : ℤ) + 1) - 1)) % 2 ≠ 0 := by omega
      rw [ite_eq_right hpar]
      dsimp only [H, c]
      rw [routhHurwitzMatrix_eq_signedCoeff, routhHurwitzMatrix_eq_signedCoeff]
      simp only [Fin.val_succ]
      congr 3
      omega
  calc f.routhHurwitzMinor (k + 1)
      = H.det := by rw [routhHurwitzMinor_def]
    _ = H'.det := by simp [H', Matrix.det_mul, hL_det]
    _ = ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * H' i 0 *
          (H'.submatrix i.succAbove Fin.succ).det := Matrix.det_succ_column_zero H'
    _ = (-1 : ℝ) ^ (0 : ℕ) * H' 0 0 *
          (H'.submatrix (0 : Fin (k + 1)).succAbove Fin.succ).det := by
        refine Finset.sum_eq_single 0 (fun i _ hi ↦ ?_)
          (fun hnot ↦ absurd (Finset.mem_univ 0) hnot)
        rw [hcol0 i, ite_eq_right hi, mul_zero, zero_mul]
    _ = f.coeff (f.natDegree - 1) * (routhReduce f).routhHurwitzMinor k := by
        rw [pow_zero, one_mul, hcol0 0, ite_eq_left rfl, Fin.succAbove_zero, hsub,
          routhHurwitzMinor_def]

private noncomputable def routhHomotopy (f : Polynomial ℝ) (t : ℝ) : Polynomial ℝ :=
  f - C (t * (f.leadingCoeff / f.coeff (f.natDegree - 1))) * X * routhTopPart f

private lemma routhHomotopy_zero (f : Polynomial ℝ) : routhHomotopy f 0 = f := by
  simp [routhHomotopy]

private lemma routhHomotopy_one (f : Polynomial ℝ) : routhHomotopy f 1 = routhReduce f := by
  simp [routhHomotopy, routhReduce]

private lemma routhHomotopy_ne_zero {f : Polynomial ℝ} (hd : 2 ≤ f.natDegree)
    (hlc : 0 < f.leadingCoeff) (ha1 : 0 < f.coeff (f.natDegree - 1)) (t : ℝ) :
    routhHomotopy f t ≠ 0 := by
  by_cases ht : t = 1
  · subst ht
    rw [routhHomotopy_one]
    intro h0
    have hl := congrArg leadingCoeff h0
    rw [routhReduce_leadingCoeff (by omega) ha1.ne', leadingCoeff_zero] at hl
    linarith
  · intro h0
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff f.natDegree) h0
    dsimp only [routhHomotopy] at hc
    rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_eq, ite_eq_left (by omega),
      routhTopPart_coeff (by omega)] at hc
    have hsub : f.natDegree - 1 ≤ f.natDegree - 1 ∧
        (f.natDegree - 1 - (f.natDegree - 1)) % 2 = 0 := by simp
    rw [ite_eq_left hsub, coeff_zero, ← leadingCoeff] at hc
    have hfac : (1 - t) * f.leadingCoeff = 0 := by
      have hdiv : f.leadingCoeff / f.coeff (f.natDegree - 1) * f.coeff (f.natDegree - 1) =
          f.leadingCoeff := div_mul_cancel₀ _ ha1.ne'
      linarith [show t * (f.leadingCoeff / f.coeff (f.natDegree - 1)) * f.coeff (f.natDegree - 1) =
          t * f.leadingCoeff by rw [mul_assoc, hdiv]]
    rcases mul_eq_zero.mp hfac with h1t | hl0
    · exact ht (by linarith)
    · linarith

private lemma routhHomotopy_imag_zero_iff {f : Polynomial ℝ} (hd : 1 ≤ f.natDegree)
    (t y : ℝ) :
    aeval ((y : ℂ) * Complex.I) (routhHomotopy f t) = 0 ↔
      aeval ((y : ℂ) * Complex.I) f = 0 := by
  let botPart : Polynomial ℝ :=
    ∑ s ∈ Finset.range (f.natDegree / 2 + 1),
      Polynomial.monomial (f.natDegree - 2 * s) (f.coeff (f.natDegree - 2 * s))
  have hf_split : f = botPart + routhTopPart f := by
    ext m
    rw [coeff_add, routhTopPart_coeff hd]
    dsimp only [botPart]
    rw [finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply]
    by_cases hm : m ≤ f.natDegree
    · by_cases hpar : (f.natDegree - m) % 2 = 0
      · have hs : (f.natDegree - m) / 2 < f.natDegree / 2 + 1 := by
          have := Nat.div_le_div_right (c := 2) (Nat.sub_le f.natDegree m)
          omega
        have hbot : (∑ s ∈ Finset.range (f.natDegree / 2 + 1),
            if f.natDegree - 2 * s = m then f.coeff (f.natDegree - 2 * s) else 0) =
            f.coeff m := by
          rw [Finset.sum_eq_single ((f.natDegree - m) / 2)]
          · have hid : f.natDegree - 2 * ((f.natDegree - m) / 2) = m := by omega
            rw [ite_eq_left hid, hid]
          · intro s hs' hsne
            rw [Finset.mem_range] at hs'
            have h2s : 2 * s ≤ f.natDegree := by
              have := Nat.mul_div_le f.natDegree 2
              omega
            rw [ite_eq_right]
            omega
          · intro hnot
            exact absurd (Finset.mem_range.mpr hs) hnot
        have htop_not : ¬ (m ≤ f.natDegree - 1 ∧ (f.natDegree - 1 - m) % 2 = 0) := by omega
        rw [hbot, ite_eq_right htop_not, add_zero]
      · have hbot0 : (∑ s ∈ Finset.range (f.natDegree / 2 + 1),
            if f.natDegree - 2 * s = m then f.coeff (f.natDegree - 2 * s) else 0) = 0 := by
          refine Finset.sum_eq_zero fun s hs' ↦ ?_
          rw [Finset.mem_range] at hs'
          have h2s : 2 * s ≤ f.natDegree := by
            have := Nat.mul_div_le f.natDegree 2
            omega
          rw [ite_eq_right]
          omega
        have htop : m ≤ f.natDegree - 1 ∧ (f.natDegree - 1 - m) % 2 = 0 := by omega
        rw [hbot0, ite_eq_left htop, zero_add]
    · have hmgt : f.natDegree < m := by omega
      have hbot0 : (∑ s ∈ Finset.range (f.natDegree / 2 + 1),
          if f.natDegree - 2 * s = m then f.coeff (f.natDegree - 2 * s) else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [ite_eq_right]
        omega
      have htop_not : ¬ (m ≤ f.natDegree - 1 ∧ (f.natDegree - 1 - m) % 2 = 0) := by omega
      rw [coeff_eq_zero_of_natDegree_lt hmgt, hbot0, ite_eq_right htop_not, add_zero]
  let B : ℝ := ∑ s ∈ Finset.range (f.natDegree / 2 + 1),
    (-1 : ℝ) ^ s * f.coeff (f.natDegree - 2 * s) * y ^ (f.natDegree - 2 * s)
  let T : ℝ := ∑ s ∈ Finset.range ((f.natDegree + 1) / 2),
    (-1 : ℝ) ^ s * f.coeff (f.natDegree - 1 - 2 * s) * y ^ (f.natDegree - 1 - 2 * s)
  have hI_pow : ∀ k : ℕ, 2 * k ≤ f.natDegree → ((y : ℂ) * Complex.I) ^ (f.natDegree - 2 * k) =
      Complex.I ^ f.natDegree * (((-1 : ℝ) ^ k * y ^ (f.natDegree - 2 * k) : ℝ) : ℂ) := by
    intro k hk
    rw [mul_pow, ← Complex.ofReal_pow]
    have hI : Complex.I ^ (f.natDegree - 2 * k) =
        Complex.I ^ f.natDegree * ((-1 : ℂ) ^ k) := by
      have hsplit : f.natDegree = (f.natDegree - 2 * k) + 2 * k := by omega
      calc Complex.I ^ (f.natDegree - 2 * k)
          = Complex.I ^ (f.natDegree - 2 * k) * (Complex.I ^ (2 * k) * (-1 : ℂ) ^ k) := by
              rw [pow_mul, Complex.I_sq, ← mul_pow]; simp
        _ = (Complex.I ^ (f.natDegree - 2 * k) * Complex.I ^ (2 * k)) * (-1 : ℂ) ^ k := by ring
        _ = Complex.I ^ ((f.natDegree - 2 * k) + 2 * k) * (-1 : ℂ) ^ k := by rw [pow_add]
        _ = Complex.I ^ f.natDegree * (-1 : ℂ) ^ k := by rw [← hsplit]
    rw [hI]
    push_cast
    ring
  have hbot_eval : aeval ((y : ℂ) * Complex.I) botPart = Complex.I ^ f.natDegree * (B : ℂ) := by
    dsimp only [botPart, B]
    rw [map_sum, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have h2s : 2 * s ≤ f.natDegree := by
      have := Nat.mul_div_le f.natDegree 2
      omega
    rw [aeval_monomial, algebraMap_real_eq, hI_pow s h2s]
    push_cast
    ring
  have htop_eval : aeval ((y : ℂ) * Complex.I) (routhTopPart f) =
      Complex.I ^ f.natDegree * (-Complex.I * (T : ℂ)) := by
    dsimp only [routhTopPart, T]
    rw [map_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have h2s : 2 * s + 1 ≤ f.natDegree := by
      have := Nat.mul_div_le (f.natDegree + 1) 2
      omega
    rw [aeval_monomial, algebraMap_real_eq, mul_pow, ← Complex.ofReal_pow]
    have hI : Complex.I ^ (f.natDegree - 1 - 2 * s) =
        Complex.I ^ f.natDegree * (-Complex.I * (-1 : ℂ) ^ s) := by
      have hsplit : f.natDegree = (f.natDegree - 1 - 2 * s) + (2 * s + 1) := by omega
      calc Complex.I ^ (f.natDegree - 1 - 2 * s)
          = Complex.I ^ (f.natDegree - 1 - 2 * s) *
              (Complex.I ^ (2 * s + 1) * (-Complex.I * (-1 : ℂ) ^ s)) := by
              rw [pow_succ, pow_mul, Complex.I_sq]
              calc Complex.I ^ (f.natDegree - 1 - 2 * s)
                  = Complex.I ^ (f.natDegree - 1 - 2 * s) * 1 := (mul_one _).symm
                _ = Complex.I ^ (f.natDegree - 1 - 2 * s) *
                      (((-1 : ℂ) ^ s * Complex.I) * (-Complex.I * (-1 : ℂ) ^ s)) := by
                      congr 1
                      calc (1 : ℂ) = (-Complex.I * Complex.I) * ((-1 : ℂ) ^ s * (-1 : ℂ) ^ s) := by
                              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one,
                                neg_mul, Complex.I_mul_I, neg_neg]
                        _ = ((-1 : ℂ) ^ s * Complex.I) * (-Complex.I * (-1 : ℂ) ^ s) := by ring
        _ = (Complex.I ^ (f.natDegree - 1 - 2 * s) * Complex.I ^ (2 * s + 1)) *
              (-Complex.I * (-1 : ℂ) ^ s) := by ring
        _ = Complex.I ^ f.natDegree * (-Complex.I * (-1 : ℂ) ^ s) := by
              rw [← pow_add, ← hsplit]
    rw [hI]
    push_cast
    ring
  have hI_pow_ne : (Complex.I ^ f.natDegree : ℂ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hf_eval : aeval ((y : ℂ) * Complex.I) f =
      Complex.I ^ f.natDegree * ((B : ℂ) - Complex.I * (T : ℂ)) := by
    conv_lhs => rw [hf_split, map_add, hbot_eval, htop_eval]
    ring
  have hft_eval : aeval ((y : ℂ) * Complex.I) (routhHomotopy f t) =
      Complex.I ^ f.natDegree *
        (((B - t * (f.leadingCoeff / f.coeff (f.natDegree - 1)) * y * T : ℝ) : ℂ) -
          Complex.I * (T : ℂ)) := by
    dsimp only [routhHomotopy]
    rw [map_sub, map_mul, map_mul, aeval_C, aeval_X, algebraMap_real_eq, hf_eval, htop_eval]
    push_cast
    calc Complex.I ^ f.natDegree * ((B : ℂ) - Complex.I * (T : ℂ)) -
          (t : ℂ) * ((f.leadingCoeff : ℂ) / (f.coeff (f.natDegree - 1) : ℂ)) *
            ((y : ℂ) * Complex.I) * (Complex.I ^ f.natDegree * (-Complex.I * (T : ℂ)))
        = Complex.I ^ f.natDegree * ((B : ℂ) - Complex.I * (T : ℂ) -
            (t : ℂ) * ((f.leadingCoeff : ℂ) / (f.coeff (f.natDegree - 1) : ℂ)) *
              (y : ℂ) * (-(Complex.I * Complex.I)) * (T : ℂ)) := by ring
      _ = Complex.I ^ f.natDegree * (((B : ℂ) -
            (t : ℂ) * ((f.leadingCoeff : ℂ) / (f.coeff (f.natDegree - 1) : ℂ)) *
              (y : ℂ) * (T : ℂ)) - Complex.I * (T : ℂ)) := by
          rw [Complex.I_mul_I, neg_neg, mul_one]
          ring
  rw [hft_eval, hf_eval, mul_eq_zero, mul_eq_zero, or_iff_right hI_pow_ne,
    or_iff_right hI_pow_ne]
  constructor
  · intro h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp only [sub_im, ofReal_im, mul_im, Complex.I_re, Complex.I_im, ofReal_re, zero_mul,
      one_mul, zero_sub, neg_eq_zero, zero_im, sub_re, mul_re, sub_zero, zero_re] at him hre
    have hT : T = 0 := by linarith
    have hB : B = 0 := by rw [hT, mul_zero, sub_zero] at hre; exact hre
    rw [hB, hT]
    simp
  · intro h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp only [sub_im, ofReal_im, mul_im, Complex.I_re, Complex.I_im, ofReal_re, zero_mul,
      one_mul, zero_sub, neg_eq_zero, zero_im, sub_re, mul_re, sub_zero, zero_re] at him hre
    have hT : T = 0 := by linarith
    have hB : B = 0 := hre
    rw [hB, hT]
    simp

private lemma isHurwitzStable_iff_routhReduce {f : Polynomial ℝ} (hd : 2 ≤ f.natDegree)
    (hlc : 0 < f.leadingCoeff) (ha1 : 0 < f.coeff (f.natDegree - 1)) :
    PaperLib.Polynomial.IsHurwitzStable f ↔
      PaperLib.Polynomial.IsHurwitzStable (routhReduce f) := by
  let c : ℝ := f.leadingCoeff / f.coeff (f.natDegree - 1)
  have hc_pos : 0 < c := div_pos hlc ha1
  let d := f.natDegree
  have hft_coeff : ∀ t : ℝ, ∀ k : ℕ, k ≤ d - 2 →
      (routhHomotopy f t).coeff k =
        f.coeff k - t * c * (if 1 ≤ k then (routhTopPart f).coeff (k - 1) else 0) := by
    intro t k _
    dsimp only [routhHomotopy]
    rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_eq]
  let M : ℝ := ∑ k ∈ Finset.range (d - 1),
    (|f.coeff k| + c * |(if 1 ≤ k then (routhTopPart f).coeff (k - 1) else 0)|)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  let R₀ : ℝ := max 1 (M / f.coeff (d - 1) + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_gt : M / f.coeff (d - 1) < R₀ := by
    calc M / f.coeff (d - 1) < M / f.coeff (d - 1) + 1 := lt_add_one _
      _ ≤ R₀ := le_max_right _ _
  have hlarge : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, 0 ≤ z.re → R₀ ≤ ‖z‖ →
      aeval z (routhHomotopy f t) ≠ 0 := by
    intro t ht z hre hnorm h0
    have hz_ge1 : 1 ≤ ‖z‖ := hR₀_ge1.trans hnorm
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz_ge1
    have hcoeff_high : ∀ k : ℕ, d < k → (routhHomotopy f t).coeff k = 0 := by
      intro k hk
      dsimp only [routhHomotopy]
      rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_eq,
        coeff_eq_zero_of_natDegree_lt hk, zero_sub]
      by_cases hk1 : 1 ≤ k
      · rw [ite_eq_left hk1, routhTopPart_coeff (by omega)]
        have hnot : ¬ (k - 1 ≤ f.natDegree - 1 ∧ (f.natDegree - 1 - (k - 1)) % 2 = 0) := by
          omega
        rw [ite_eq_right hnot, mul_zero, neg_zero]
      · rw [ite_eq_right hk1, mul_zero, neg_zero]
    have hcoeff_d : (routhHomotopy f t).coeff d = (1 - t) * f.leadingCoeff := by
      dsimp only [routhHomotopy]
      rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_eq, ite_eq_left (by omega),
        routhTopPart_coeff (by omega)]
      have hsub : f.natDegree - 1 ≤ f.natDegree - 1 ∧
          (f.natDegree - 1 - (f.natDegree - 1)) % 2 = 0 := by simp
      rw [ite_eq_left hsub]
      change f.coeff f.natDegree - t * (f.leadingCoeff / f.coeff (f.natDegree - 1)) *
          f.coeff (f.natDegree - 1) = (1 - t) * f.leadingCoeff
      rw [← leadingCoeff, mul_assoc, div_mul_cancel₀ _ ha1.ne']
      ring
    have hcoeff_dm1 : (routhHomotopy f t).coeff (d - 1) = f.coeff (d - 1) := by
      dsimp only [routhHomotopy]
      rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_eq, ite_eq_left (by omega),
        routhTopPart_coeff (by omega)]
      have hnot : ¬ (f.natDegree - 1 - 1 ≤ f.natDegree - 1 ∧
          (f.natDegree - 1 - (f.natDegree - 1 - 1)) % 2 = 0) := by
        have h1 : f.natDegree - 1 - (f.natDegree - 1 - 1) = 1 := by omega
        intro ⟨_, hmod⟩
        rw [h1] at hmod
        norm_num at hmod
      rw [ite_eq_right hnot, mul_zero, sub_zero]
    have hdeg_le : (routhHomotopy f t).natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      exact hcoeff_high
    have hexpand : aeval z (routhHomotopy f t) =
        z ^ (d - 1) *
            ((((1 - t) * f.leadingCoeff : ℝ) : ℂ) * z + ((f.coeff (d - 1) : ℝ) : ℂ)) +
          ∑ k ∈ Finset.range (d - 1), (((routhHomotopy f t).coeff k : ℝ) : ℂ) * z ^ k := by
      rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), Nat.succ_eq_add_one]
      have hd1 : d + 1 = (d - 1) + 2 := by omega
      rw [hd1, Finset.sum_range_succ, Finset.sum_range_succ]
      have hd_sub : d - 1 + 1 = d := by omega
      rw [hd_sub, hcoeff_d, hcoeff_dm1]
      have hpow : z ^ d = z ^ (d - 1) * z := by
        conv_lhs => rw [← hd_sub, pow_succ]
      simp only [Algebra.smul_def, algebraMap_real_eq, hpow]
      ring
    have hlead_norm : f.coeff (d - 1) ≤
        ‖(((1 - t) * f.leadingCoeff : ℝ) : ℂ) * z + ((f.coeff (d - 1) : ℝ) : ℂ)‖ := by
      have hre_ge : f.coeff (d - 1) ≤
          ((((1 - t) * f.leadingCoeff : ℝ) : ℂ) * z + ((f.coeff (d - 1) : ℝ) : ℂ)).re := by
        simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        have ht1 : 0 ≤ (1 - t) * f.leadingCoeff := mul_nonneg (by linarith [ht.2]) hlc.le
        linarith [mul_nonneg ht1 hre]
      exact hre_ge.trans (Complex.re_le_norm _)
    have hmain : f.coeff (d - 1) * ‖z‖ ^ (d - 1) ≤
        ‖z ^ (d - 1) *
          ((((1 - t) * f.leadingCoeff : ℝ) : ℂ) * z + ((f.coeff (d - 1) : ℝ) : ℂ))‖ := by
      rw [norm_mul, norm_pow]
      calc f.coeff (d - 1) * ‖z‖ ^ (d - 1)
          = ‖z‖ ^ (d - 1) * f.coeff (d - 1) := mul_comm _ _
        _ ≤ ‖z‖ ^ (d - 1) *
              ‖(((1 - t) * f.leadingCoeff : ℝ) : ℂ) * z + ((f.coeff (d - 1) : ℝ) : ℂ)‖ :=
            mul_le_mul_of_nonneg_left hlead_norm (pow_nonneg (norm_nonneg z) _)
    have htail : ‖∑ k ∈ Finset.range (d - 1),
          (((routhHomotopy f t).coeff k : ℝ) : ℂ) * z ^ k‖ ≤ M * ‖z‖ ^ (d - 2) := by
      calc ‖∑ k ∈ Finset.range (d - 1),
              (((routhHomotopy f t).coeff k : ℝ) : ℂ) * z ^ k‖
          ≤ ∑ k ∈ Finset.range (d - 1),
              ‖(((routhHomotopy f t).coeff k : ℝ) : ℂ) * z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (d - 1),
              (|f.coeff k| + c * |(if 1 ≤ k then (routhTopPart f).coeff (k - 1) else 0)|) *
                ‖z‖ ^ (d - 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
              hft_coeff t k (by omega)]
            have habs : |f.coeff k - t * c *
                  (if 1 ≤ k then (routhTopPart f).coeff (k - 1) else 0)| ≤
                |f.coeff k| + c * |(if 1 ≤ k then (routhTopPart f).coeff (k - 1) else 0)| := by
              calc |f.coeff k - t * c *
                      (if 1 ≤ k then (routhTopPart f).coeff (k - 1) else 0)|
                  ≤ |f.coeff k| + |t * c *
                      (if 1 ≤ k then (routhTopPart f).coeff (k - 1) else 0)| := abs_sub _ _
                _ = |f.coeff k| + |t| * c *
                      |(if 1 ≤ k then (routhTopPart f).coeff (k - 1) else 0)| := by
                    rw [abs_mul, abs_mul, abs_of_pos hc_pos]
                _ ≤ |f.coeff k| + 1 * c *
                      |(if 1 ≤ k then (routhTopPart f).coeff (k - 1) else 0)| := by
                    gcongr
                    rw [abs_of_nonneg ht.1]
                    exact ht.2
                _ = |f.coeff k| + c *
                      |(if 1 ≤ k then (routhTopPart f).coeff (k - 1) else 0)| := by ring
            exact mul_le_mul habs (pow_le_pow_right₀ hz_ge1 (by omega)) (by positivity)
              (by positivity)
        _ = M * ‖z‖ ^ (d - 2) := (Finset.sum_mul _ _ _).symm
    have hstrict : M * ‖z‖ ^ (d - 2) < f.coeff (d - 1) * ‖z‖ ^ (d - 1) := by
      have h1 : M < f.coeff (d - 1) * ‖z‖ := by
        have := mul_lt_mul_of_pos_left (hR₀_gt.trans_le hnorm) ha1
        rwa [mul_div_cancel₀ _ ha1.ne'] at this
      have hpow_pos : 0 < ‖z‖ ^ (d - 2) := pow_pos hz_pos _
      calc M * ‖z‖ ^ (d - 2)
          < (f.coeff (d - 1) * ‖z‖) * ‖z‖ ^ (d - 2) := mul_lt_mul_of_pos_right h1 hpow_pos
        _ = f.coeff (d - 1) * ‖z‖ ^ (d - 1) := by
            have hd1' : d - 1 = (d - 2) + 1 := by omega
            rw [hd1', pow_succ']
            ring
    have hzero : aeval z (routhHomotopy f t) = 0 := h0
    rw [hexpand] at hzero
    have hnorm_eq : ‖z ^ (d - 1) *
        ((((1 - t) * f.leadingCoeff : ℝ) : ℂ) * z + ((f.coeff (d - 1) : ℝ) : ℂ))‖ =
        ‖∑ k ∈ Finset.range (d - 1), (((routhHomotopy f t).coeff k : ℝ) : ℂ) * z ^ k‖ := by
      have := eq_neg_of_add_eq_zero_left hzero
      rw [this, norm_neg]
    linarith
  have hequiv_no_root :
      (∀ z : ℂ, 0 ≤ z.re → aeval z f ≠ 0) ↔
        (∀ z : ℂ, 0 ≤ z.re → aeval z (routhReduce f) ≠ 0) := by
    suffices h : (∀ z : ℂ, z.re = 0 → aeval z f ≠ 0) →
        ((∀ z : ℂ, 0 ≤ z.re → aeval z f ≠ 0) ↔
          (∀ z : ℂ, 0 ≤ z.re → aeval z (routhReduce f) ≠ 0)) by
      constructor
      · intro hf'
        exact (h fun z hz ↦ hf' z hz.ge).mp hf'
      · intro hr'
        have himag : ∀ z : ℂ, z.re = 0 → aeval z f ≠ 0 := fun z hz h0 ↦ by
          have hz_eq : z = (z.im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [hz]
          rw [hz_eq, ← routhHomotopy_imag_zero_iff (by omega) 1 z.im,
            routhHomotopy_one, ← hz_eq] at h0
          exact hr' z hz.ge h0
        exact (h himag).mpr hr'
    intro himag
    let K : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R₀}
    have hK_compact : IsCompact K := by
      refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
      · exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le continuous_norm continuous_const)
      · exact isBounded_iff_forall_norm_le.mpr ⟨R₀, fun _ hz ↦ hz.2⟩
    let U : Set ℝ := {t : ℝ | ∀ z ∈ K, aeval z (routhHomotopy f t) ≠ 0}
    let V : Set ℝ := {t : ℝ | ∃ z : ℂ, 0 < z.re ∧ ‖z‖ < R₀ ∧ aeval z (routhHomotopy f t) = 0}
    let gpoly : Polynomial ℝ :=
      C (f.leadingCoeff / f.coeff (f.natDegree - 1)) * X * routhTopPart f
    have hg_cont : Continuous (fun z : ℂ ↦ aeval z gpoly) :=
      continuous_iff_continuousAt.mpr fun z ↦
        ((analyticOnNhd_id (𝕜 := ℂ)).aeval_polynomial gpoly z (Set.mem_univ z)).continuousAt
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]
      intro t₀ ht₀
      have hK_ne : K.Nonempty :=
        ⟨0, by simp only [Set.mem_ofPred_eq, zero_re, le_refl, norm_zero, true_and, K]; positivity⟩
      have hf_cont : Continuous (fun z : ℂ ↦ ‖aeval z (routhHomotopy f t₀)‖) :=
        continuous_norm.comp (continuous_iff_continuousAt.mpr fun z ↦
          ((analyticOnNhd_id (𝕜 := ℂ)).aeval_polynomial
            (routhHomotopy f t₀) z (Set.mem_univ z)).continuousAt)
      obtain ⟨z_min, hz_minK, hz_min⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
      have hm_pos : 0 < ‖aeval z_min (routhHomotopy f t₀)‖ :=
        norm_pos_iff.mpr (ht₀ z_min hz_minK)
      obtain ⟨z_max, _, hz_max⟩ :=
        hK_compact.exists_isMaxOn hK_ne (continuous_norm.comp hg_cont).continuousOn
      set M_g := ‖aeval z_max gpoly‖
      set δ := ‖aeval z_min (routhHomotopy f t₀)‖ / (M_g + 1)
      have hδ : 0 < δ := div_pos hm_pos (by positivity)
      refine ⟨δ, hδ, fun t ht z hzK h0 ↦ ?_⟩
      have hdiff : aeval z (routhHomotopy f t) - aeval z (routhHomotopy f t₀) =
          -((t - t₀ : ℝ) : ℂ) * aeval z gpoly := by
        dsimp only [routhHomotopy, gpoly]
        simp only [map_sub, map_mul, aeval_C, aeval_X, algebraMap_real_eq]
        push_cast
        ring
      have hbd1 : ‖aeval z (routhHomotopy f t₀)‖ = |(t - t₀)| * ‖aeval z gpoly‖ := by
        have h1 : aeval z (routhHomotopy f t₀) = ((t - t₀ : ℝ) : ℂ) * aeval z gpoly := by
          have := hdiff
          rw [h0, zero_sub] at this
          linear_combination -this
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hbd2 : ‖aeval z (routhHomotopy f t₀)‖ < ‖aeval z_min (routhHomotopy f t₀)‖ := by
        rw [hbd1]
        have hlt : |t - t₀| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at ht
        calc |t - t₀| * ‖aeval z gpoly‖
            ≤ |t - t₀| * M_g := mul_le_mul_of_nonneg_left (hz_max hzK) (abs_nonneg _)
          _ ≤ |t - t₀| * (M_g + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < δ * (M_g + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
          _ = ‖aeval z_min (routhHomotopy f t₀)‖ := div_mul_cancel₀ _ (by positivity)
      exact not_lt.mpr (hz_min hzK) hbd2
    have hV_open : IsOpen V := by
      rw [Metric.isOpen_iff]
      intro t₀ ⟨z₀, hz₀_re, hz₀_norm, hz₀_root⟩
      have hft₀_ne : routhHomotopy f t₀ ≠ 0 := routhHomotopy_ne_zero hd hlc ha1 t₀
      let otherRoots : Finset ℂ :=
        ((routhHomotopy f t₀).map (algebraMap ℝ ℂ)).roots.toFinset.erase z₀
      let r₁ : ℝ := min (z₀.re / 2) ((R₀ - ‖z₀‖) / 2)
      have hr₁_pos : 0 < r₁ := lt_min (by linarith) (by linarith)
      let r : ℝ := if h : otherRoots.Nonempty then
          min r₁ ((otherRoots.image (fun w ↦ ‖w - z₀‖)).min' (h.image _) / 2)
        else r₁
      have hr_pos : 0 < r := by
        dsimp only [r]
        split_ifs with h
        · refine lt_min hr₁_pos (half_pos ?_)
          rw [Finset.lt_min'_iff]
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨w, hw, rfl⟩ := hy
          have hwne : w ≠ z₀ := (Finset.mem_erase.mp hw).1
          exact norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
        · exact hr₁_pos
      have hr_le_r₁ : r ≤ r₁ := by
        dsimp only [r]
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      have hball_sub : Metric.closedBall z₀ r ⊆ {z : ℂ | 0 < z.re ∧ ‖z‖ < R₀} := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have hre_diff : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          have : z.re - z₀.re = (z - z₀).re := by simp
          rw [this]
          exact Complex.abs_re_le_norm _
        have hle1 : z₀.re - r ≤ z.re := by linarith [(abs_le.mp (hre_diff.trans hz)).1]
        have hle2 : ‖z‖ ≤ ‖z₀‖ + r := by
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ ‖z₀‖ + r := by linarith
        have hr_re : r ≤ z₀.re / 2 := hr_le_r₁.trans (min_le_left _ _)
        have hr_norm : r ≤ (R₀ - ‖z₀‖) / 2 := hr_le_r₁.trans (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      have hsphere_ne : ∀ z ∈ Metric.sphere z₀ r, aeval z (routhHomotopy f t₀) ≠ 0 := by
        intro z hz hroot
        rw [Metric.mem_sphere, dist_eq_norm] at hz
        have hmap_ne : (routhHomotopy f t₀).map (algebraMap ℝ ℂ) ≠ 0 :=
          (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hft₀_ne
        have hmem_roots : z ∈ ((routhHomotopy f t₀).map (algebraMap ℝ ℂ)).roots := by
          rw [mem_roots hmap_ne, IsRoot.def, eval_map, ← aeval_def]
          exact hroot
        have hzne : z ≠ z₀ := fun h ↦ by subst h; simp at hz; linarith
        have hz_other : z ∈ otherRoots :=
          Finset.mem_erase.mpr ⟨hzne, Multiset.mem_toFinset.mpr hmem_roots⟩
        have hmin_le :
            (otherRoots.image (fun w ↦ ‖w - z₀‖)).min' ⟨_, Finset.mem_image_of_mem _ hz_other⟩ ≤
              ‖z - z₀‖ := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz_other)
        have hr_lt : r < ‖z - z₀‖ := by
          dsimp only [r]
          split_ifs with h_other
          · calc min r₁ ((otherRoots.image (fun w ↦ ‖w - z₀‖)).min' _ / 2)
                ≤ (otherRoots.image (fun w ↦ ‖w - z₀‖)).min' _ / 2 := min_le_right _ _
              _ ≤ ‖z - z₀‖ / 2 := div_le_div_of_nonneg_right hmin_le (by norm_num)
              _ < ‖z - z₀‖ := half_lt_self (by linarith)
          · exact absurd ⟨z, hz_other⟩ h_other
        linarith
      have hsp_compact : IsCompact (Metric.sphere z₀ r) := isCompact_sphere z₀ r
      have hsp_ne : (Metric.sphere z₀ r).Nonempty :=
        ⟨z₀ + r, by simp [Complex.norm_real, abs_of_pos hr_pos]⟩
      have hf_cont : Continuous (fun z : ℂ ↦ ‖aeval z (routhHomotopy f t₀)‖) :=
        continuous_norm.comp (continuous_iff_continuousAt.mpr fun z ↦
          ((analyticOnNhd_id (𝕜 := ℂ)).aeval_polynomial
            (routhHomotopy f t₀) z (Set.mem_univ z)).continuousAt)
      obtain ⟨w_min, hw_min_sp, hw_min⟩ := hsp_compact.exists_isMinOn hsp_ne hf_cont.continuousOn
      have hm_pos : 0 < ‖aeval w_min (routhHomotopy f t₀)‖ :=
        norm_pos_iff.mpr (hsphere_ne w_min hw_min_sp)
      obtain ⟨w_max, _, hw_max⟩ :=
        hsp_compact.exists_isMaxOn hsp_ne (continuous_norm.comp hg_cont).continuousOn
      set M_g := ‖aeval w_max gpoly‖
      set δ := ‖aeval w_min (routhHomotopy f t₀)‖ / (M_g + 1)
      have hδ : 0 < δ := div_pos hm_pos (by positivity)
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      let f₀ : ℂ → ℂ := fun z ↦ aeval z (routhHomotopy f t₀)
      let g_pert : ℂ → ℂ := fun z ↦ -((t - t₀ : ℝ) : ℂ) * aeval z gpoly
      have hf₀_ana : AnalyticOnNhd ℂ f₀ (Metric.closedBall z₀ r) :=
        (analyticOnNhd_id (𝕜 := ℂ)).aeval_polynomial (routhHomotopy f t₀) |>.mono
          (Set.subset_univ _)
      have hg_ana : AnalyticOnNhd ℂ g_pert (Metric.closedBall z₀ r) :=
        (analyticOnNhd_const.mul
          ((analyticOnNhd_id (𝕜 := ℂ)).aeval_polynomial gpoly)).mono (Set.subset_univ _)
      have hdom : ∀ z ∈ Metric.sphere z₀ r, ‖g_pert z‖ < ‖f₀ z‖ := by
        intro z hz
        dsimp only [g_pert, f₀]
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have hlt : |t - t₀| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at ht
        calc |t - t₀| * ‖aeval z gpoly‖
            ≤ |t - t₀| * M_g := mul_le_mul_of_nonneg_left (hw_max hz) (abs_nonneg _)
          _ ≤ |t - t₀| * (M_g + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < δ * (M_g + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
          _ = ‖aeval w_min (routhHomotopy f t₀)‖ := div_mul_cancel₀ _ (by positivity)
          _ ≤ ‖aeval z (routhHomotopy f t₀)‖ := hw_min hz
      have hrouche := (TauCeti.rouche_add_exists_eq_zero_iff hf₀_ana hg_ana hdom).mp
        ⟨z₀, Metric.mem_ball_self hr_pos, hz₀_root⟩
      obtain ⟨z, hz_ball, hz_sum⟩ := hrouche
      have hz_sub := hball_sub (Metric.ball_subset_closedBall hz_ball)
      refine ⟨z, hz_sub.1, hz_sub.2, ?_⟩
      have hsum_eq : f₀ z + g_pert z = aeval z (routhHomotopy f t) := by
        dsimp only [f₀, g_pert, routhHomotopy, gpoly]
        simp only [map_sub, map_mul, aeval_C, aeval_X, algebraMap_real_eq]
        push_cast
        ring
      rwa [← hsum_eq]
    have hUV_disj : U ∩ V = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, U, V]
      intro hu ⟨z, hre, hnorm, h0⟩
      exact hu z ⟨hre.le, hnorm.le⟩ h0
    have hcover : Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
      intro t ht
      by_cases hu : t ∈ U
      · exact Or.inl hu
      · right
        simp only [U, Set.mem_ofPred_eq, not_forall, not_ne_iff] at hu
        obtain ⟨z, hzK, h0⟩ := hu
        have hre_ne : z.re ≠ 0 := by
          intro hre0
          have hz_eq : z = (z.im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [hre0]
          rw [hz_eq, routhHomotopy_imag_zero_iff (by omega) t z.im] at h0
          rw [← hz_eq] at h0
          exact himag z hre0 h0
        have hnorm_lt : ‖z‖ < R₀ := by
          rcases lt_or_ge ‖z‖ R₀ with hlt | hge
          · exact hlt
          · exact absurd h0 (hlarge t ht z hzK.1 hge)
        exact ⟨z, lt_of_le_of_ne hzK.1 hre_ne.symm, hnorm_lt, h0⟩
    have h0U_iff_1U : (0 : ℝ) ∈ U ↔ (1 : ℝ) ∈ U := by
      have hpre := isPreconnected_Icc (a := (0 : ℝ)) (b := 1)
      have h0Icc : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      have h1Icc : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
      constructor
      · intro h0U
        rcases hcover h1Icc with h1U | h1V
        · exact h1U
        · exfalso
          have hsep := hpre U V hU_open hV_open hcover ⟨0, h0Icc, h0U⟩ ⟨1, h1Icc, h1V⟩
          obtain ⟨t, _, ht⟩ := hsep
          rw [hUV_disj] at ht
          exact ht
      · intro h1U
        rcases hcover h0Icc with h0U | h0V
        · exact h0U
        · exfalso
          have hsep := hpre U V hU_open hV_open hcover ⟨1, h1Icc, h1U⟩ ⟨0, h0Icc, h0V⟩
          obtain ⟨t, _, ht⟩ := hsep
          rw [hUV_disj] at ht
          exact ht
    constructor
    · intro hf_nonneg z hz
      rcases lt_or_ge ‖z‖ R₀ with hlt | hge
      · have h1U : (1 : ℝ) ∈ U := h0U_iff_1U.mp fun w hwK ↦ by
          rw [routhHomotopy_zero]
          exact hf_nonneg w hwK.1
        rw [← routhHomotopy_one]
        exact h1U z ⟨hz, hlt.le⟩
      · rw [← routhHomotopy_one]
        exact hlarge 1 ⟨zero_le_one, le_rfl⟩ z hz hge
    · intro hr_nonneg z hz
      rcases lt_or_ge ‖z‖ R₀ with hlt | hge
      · have h0U : (0 : ℝ) ∈ U := h0U_iff_1U.mpr fun w hwK ↦ by
          rw [routhHomotopy_one]
          exact hr_nonneg w hwK.1
        rw [← routhHomotopy_zero (f := f)]
        exact h0U z ⟨hz, hlt.le⟩
      · rw [← routhHomotopy_zero (f := f)]
        exact hlarge 0 ⟨le_rfl, zero_le_one⟩ z hz hge
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hlc
  have hr_ne : routhReduce f ≠ 0 := by
    rw [← routhHomotopy_one]
    exact routhHomotopy_ne_zero hd hlc ha1 1
  rw [PaperLib.Polynomial.isHurwitzStable_iff, PaperLib.Polynomial.isHurwitzStable_iff]
  simp only [hf_ne, hr_ne, ne_eq, not_false_eq_true, true_and]
  have hf_iff : (∀ z : ℂ, aeval z f = 0 → z.re < 0) ↔
      (∀ z : ℂ, 0 ≤ z.re → aeval z f ≠ 0) :=
    ⟨fun h z hz h0 ↦ not_lt.mpr hz (h z h0), fun h z h0 ↦ not_le.mp fun hz ↦ h z hz h0⟩
  have hr_iff : (∀ z : ℂ, aeval z (routhReduce f) = 0 → z.re < 0) ↔
      (∀ z : ℂ, 0 ≤ z.re → aeval z (routhReduce f) ≠ 0) :=
    ⟨fun h z hz h0 ↦ not_lt.mpr hz (h z h0), fun h z h0 ↦ not_le.mp fun hz ↦ h z hz h0⟩
  exact hf_iff.trans (hequiv_no_root.trans hr_iff.symm)

/-- **Routh--Hurwitz Theorem** (Hurwitz, 1895): a real polynomial `f` with positive leading
coefficient is Hurwitz-stable if and only if all leading principal Hurwitz minors
`Δ_k(f)` (`1 ≤ k ≤ f.natDegree`) are strictly positive. -/
theorem isHurwitzStable_iff_forall_routhHurwitzMinor_pos {f : Polynomial ℝ}
    (hlc : 0 < f.leadingCoeff) :
    PaperLib.Polynomial.IsHurwitzStable f ↔
      ∀ k ∈ Finset.Icc 1 f.natDegree, 0 < f.routhHurwitzMinor k := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
    · have hd_eq : d = 0 := by omega
      subst hd_eq
      rw [natDegree_eq_zero] at hn
      obtain ⟨c, rfl⟩ := hn
      rw [leadingCoeff_C] at hlc
      exact ⟨fun _ k hk ↦ by simp at hk, fun _ ↦ isHurwitzStable_C hlc.ne'⟩
    · have hf_lin : f = C (f.coeff 1) * X + C (f.coeff 0) := by
        ext k
        cases k with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp
          | succ k =>
            have hgt : f.natDegree < k + 2 := by omega
            rw [coeff_eq_zero_of_natDegree_lt hgt]
            simp
      have hlc_eq : f.leadingCoeff = f.coeff 1 := by rw [leadingCoeff, hn]
      rw [hlc_eq] at hlc
      have hfact : f = C (f.coeff 1) * (X + C (f.coeff 0 / f.coeff 1)) := by
        conv_lhs => rw [hf_lin]
        rw [mul_add, ← C_mul, mul_div_cancel₀ _ hlc.ne']
      have h1 : f.routhHurwitzMinor 1 = f.coeff 0 := by
        rw [routhHurwitzMinor_one (by omega), hn]
      constructor
      · intro hf k hk
        rw [Finset.mem_Icc] at hk
        have hk_eq : k = 1 := by omega
        subst hk_eq
        rw [h1]
        rw [hfact, isHurwitzStable_mul_iff, isHurwitzStable_X_add_C_iff] at hf
        exact (div_pos_iff.mp hf.2).elim (fun ⟨h0, _⟩ ↦ h0) (fun ⟨_, h1'⟩ ↦ absurd h1' hlc.not_gt)
      · intro hmin
        have hmin1 : 0 < f.routhHurwitzMinor 1 := hmin 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        rw [h1] at hmin1
        rw [hfact, isHurwitzStable_mul_iff]
        exact ⟨isHurwitzStable_C hlc.ne', isHurwitzStable_X_add_C_iff.mpr (div_pos hmin1 hlc)⟩
    · constructor
      · intro hf
        have ha1 : 0 < f.coeff (f.natDegree - 1) :=
          IsHurwitzStable.coeff_pos_of_leadingCoeff_pos hlc hf (Nat.sub_le _ _)
        have hred_hurw : PaperLib.Polynomial.IsHurwitzStable (routhReduce f) :=
          (isHurwitzStable_iff_routhReduce (by omega) hlc ha1).mp hf
        have hred_deg : (routhReduce f).natDegree = d - 1 := by
          rw [routhReduce_natDegree_eq (by omega) ha1.ne', hn]
        have hred_lc : 0 < (routhReduce f).leadingCoeff := by
          rwa [routhReduce_leadingCoeff (by omega) ha1.ne']
        have hred_min := (ih (d - 1) (by omega) hred_lc hred_deg).mp hred_hurw
        intro k hk
        rw [Finset.mem_Icc] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [routhHurwitzMinor_succ_eq (by omega) ha1.ne']
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa using ha1
        · exact mul_pos ha1 (hred_min m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      · intro hmin
        have hmin1 : 0 < f.routhHurwitzMinor 1 := hmin 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        rw [routhHurwitzMinor_one (by omega)] at hmin1
        have hred_deg : (routhReduce f).natDegree = d - 1 := by
          rw [routhReduce_natDegree_eq (by omega) hmin1.ne', hn]
        have hred_lc : 0 < (routhReduce f).leadingCoeff := by
          rwa [routhReduce_leadingCoeff (by omega) hmin1.ne']
        have hred_min : ∀ m ∈ Finset.Icc 1 (d - 1),
            0 < (routhReduce f).routhHurwitzMinor m := by
          intro m hm
          rw [Finset.mem_Icc] at hm
          have hsucc := hmin (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [routhHurwitzMinor_succ_eq (by omega) hmin1.ne'] at hsucc
          exact (mul_pos_iff_of_pos_left hmin1).mp hsucc
        have hred_hurw : PaperLib.Polynomial.IsHurwitzStable (routhReduce f) :=
          (ih (d - 1) (by omega) hred_lc hred_deg).mpr hred_min
        exact (isHurwitzStable_iff_routhReduce (by omega) hlc hmin1).mpr hred_hurw

/-- Every leading principal Hurwitz minor `Δ_k(f)` (`1 ≤ k ≤ f.natDegree`) of a Hurwitz-stable
real polynomial with positive leading coefficient is strictly positive. -/
theorem IsHurwitzStable.routhHurwitzMinor_pos {f : Polynomial ℝ} (hlc : 0 < f.leadingCoeff)
    (hf : PaperLib.Polynomial.IsHurwitzStable f) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ f.natDegree) :
    0 < f.routhHurwitzMinor k :=
  (isHurwitzStable_iff_forall_routhHurwitzMinor_pos hlc).mp hf k (Finset.mem_Icc.mpr ⟨hk1, hkd⟩)

/-- For a Hurwitz-stable real polynomial `f` with `0 < f.leadingCoeff` and `1 ≤ f.natDegree`,
the first leading principal Hurwitz minor `Δ_1(f) = a_{d - 1}` is strictly positive. -/
theorem IsHurwitzStable.routhHurwitzMinor_one_pos {f : Polynomial ℝ} (hlc : 0 < f.leadingCoeff)
    (hf : PaperLib.Polynomial.IsHurwitzStable f) (hd : 1 ≤ f.natDegree) :
    0 < f.routhHurwitzMinor 1 :=
  IsHurwitzStable.routhHurwitzMinor_pos hlc hf le_rfl hd

/-- For a Hurwitz-stable real polynomial `f` with `0 < f.leadingCoeff` and `2 ≤ f.natDegree`,
the second leading principal Hurwitz minor `Δ_2(f)` is strictly positive. -/
theorem IsHurwitzStable.routhHurwitzMinor_two_pos {f : Polynomial ℝ} (hlc : 0 < f.leadingCoeff)
    (hf : PaperLib.Polynomial.IsHurwitzStable f) (hd : 2 ≤ f.natDegree) :
    0 < f.routhHurwitzMinor 2 :=
  IsHurwitzStable.routhHurwitzMinor_pos hlc hf (by omega) hd

/-- Contrapositive criterion: if `0 < f.leadingCoeff`, `1 ≤ k ≤ f.natDegree`, and
`f.routhHurwitzMinor k ≤ 0`, then `f` is not Hurwitz-stable. -/
theorem not_isHurwitzStable_of_routhHurwitzMinor_nonpos {f : Polynomial ℝ}
    (hlc : 0 < f.leadingCoeff) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ f.natDegree)
    (hmin : f.routhHurwitzMinor k ≤ 0) : ¬ PaperLib.Polynomial.IsHurwitzStable f :=
  fun hf ↦ not_lt.mpr hmin (IsHurwitzStable.routhHurwitzMinor_pos hlc hf hk1 hkd)

/-- Contrapositive criterion for `Δ_2`: if `0 < f.leadingCoeff`, `2 ≤ f.natDegree`, and
`f.routhHurwitzMinor 2 ≤ 0`, then `f` is not Hurwitz-stable. -/
theorem not_isHurwitzStable_of_routhHurwitzMinor_two_nonpos {f : Polynomial ℝ}
    (hlc : 0 < f.leadingCoeff) (hd : 2 ≤ f.natDegree) (hmin : f.routhHurwitzMinor 2 ≤ 0) :
    ¬ PaperLib.Polynomial.IsHurwitzStable f :=
  not_isHurwitzStable_of_routhHurwitzMinor_nonpos hlc (by omega) hd hmin

private lemma continuous_X_add_C_pow_coeff (n m : ℕ) :
    Continuous (fun ε : ℝ ↦ ((X + C ε) ^ n).coeff m) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero]
    exact continuous_const
  | succ n ih =>
    have hcoeff : ∀ ε : ℝ, ((X + C ε) ^ (n + 1)).coeff m =
        (if 1 ≤ m then ((X + C ε) ^ n).coeff (m - 1) else 0) +
          ε * ((X + C ε) ^ n).coeff m := fun ε ↦ by
      rw [pow_succ, mul_add, coeff_add, mul_comm _ X, coeff_X_mul_eq, mul_comm _ (C ε),
        coeff_C_mul]
    simp_rw [hcoeff]
    refine Continuous.add ?_ (continuous_id.mul (ih m))
    split_ifs
    · exact ih (m - 1)
    · exact continuous_const

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun ε : ℝ ↦ ∑ i ∈ s, g i ε) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hrew : (fun ε : ℝ ↦ ∑ i ∈ insert a s, g i ε) =
        fun ε : ℝ ↦ g a ε + ∑ i ∈ s, g i ε := by
      ext ε
      exact Finset.sum_insert ha
    rw [hrew]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_real {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun ε : ℝ ↦ ∏ i ∈ s, g i ε) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hrew : (fun ε : ℝ ↦ ∏ i ∈ insert a s, g i ε) =
        fun ε : ℝ ↦ g a ε * ∏ i ∈ s, g i ε := by
      ext ε
      exact Finset.prod_insert ha
    rw [hrew]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_comp_X_add_C_coeff (f : Polynomial ℝ) (m : ℕ) :
    Continuous (fun ε : ℝ ↦ (f.comp (X + C ε)).coeff m) := by
  have hrew : (fun ε : ℝ ↦ (f.comp (X + C ε)).coeff m) =
      fun ε : ℝ ↦ ∑ i ∈ Finset.range (f.natDegree + 1),
        f.coeff i * ((X + C ε) ^ i).coeff m := by
    ext ε
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    rw [sum_comp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
  rw [hrew]
  exact continuous_sum_real _ _ fun i _ ↦ continuous_const.mul (continuous_X_add_C_pow_coeff i m)

/-- If `0 < f.leadingCoeff`, `1 ≤ k ≤ f.natDegree`, and `f.routhHurwitzMinor k < 0`, then `f` has
at least one complex zero in the open right half-plane `0 < z.re`. -/
theorem exists_re_pos_of_routhHurwitzMinor_neg {f : Polynomial ℝ} (hlc : 0 < f.leadingCoeff)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ f.natDegree) (hmin : f.routhHurwitzMinor k < 0) :
    ∃ z : ℂ, aeval z f = 0 ∧ 0 < z.re := by
  by_contra hno
  push Not at hno
  have hshift_pos : ∀ ε : ℝ, 0 < ε → 0 < (f.comp (X + C ε)).routhHurwitzMinor k := by
    intro ε hε
    have hdeg_lin : (X + C ε).natDegree = 1 := natDegree_X_add_C ε
    have hdeg_comp : (f.comp (X + C ε)).natDegree = f.natDegree := by
      rw [natDegree_comp, hdeg_lin, mul_one]
    have hlc_comp : (f.comp (X + C ε)).leadingCoeff = f.leadingCoeff := by
      rw [leadingCoeff_comp (by rw [hdeg_lin]; omega), leadingCoeff_X_add_C, one_pow, mul_one]
    have hhurw_comp : PaperLib.Polynomial.IsHurwitzStable (f.comp (X + C ε)) := by
      rw [PaperLib.Polynomial.isHurwitzStable_iff]
      refine ⟨?_, fun z hz ↦ ?_⟩
      · intro h0
        have hl := congrArg leadingCoeff h0
        rw [hlc_comp, leadingCoeff_zero] at hl
        linarith
      · rw [aeval_comp, aeval_add, aeval_X, aeval_C, algebraMap_real_eq] at hz
        have hre := hno (z + (ε : ℂ)) hz
        simp only [add_re, ofReal_re] at hre
        linarith
    exact IsHurwitzStable.routhHurwitzMinor_pos (hlc_comp ▸ hlc) hhurw_comp hk1 (hdeg_comp ▸ hkd)
  have hcont_mat : ∀ i j : Fin k,
      Continuous (fun ε : ℝ ↦ (f.comp (X + C ε)).routhHurwitzMatrix k i j) := by
    intro i j
    have hdeg_comp : ∀ ε : ℝ, (f.comp (X + C ε)).natDegree = f.natDegree := fun ε ↦ by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]
    have hrew : ∀ ε : ℝ, (f.comp (X + C ε)).routhHurwitzMatrix k i j =
        if 0 ≤ (f.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1 then
          (f.comp (X + C ε)).coeff ((f.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1).toNat
        else 0 := fun ε ↦ by
      rw [routhHurwitzMatrix_apply, hdeg_comp]
    simp_rw [hrew]
    split_ifs
    · exact continuous_comp_X_add_C_coeff f _
    · exact continuous_const
  have hcont_minor : Continuous (fun ε : ℝ ↦ (f.comp (X + C ε)).routhHurwitzMinor k) := by
    simp only [routhHurwitzMinor_def, Matrix.det_apply]
    refine continuous_sum_real _ _ fun σ _ ↦ Continuous.smul continuous_const ?_
    exact continuous_prod_real _ _ fun i _ ↦ hcont_mat (σ i) i
  have hzero_eq : (f.comp (X + C 0)).routhHurwitzMinor k = f.routhHurwitzMinor k := by
    simp
  have htend : Tendsto (fun ε : ℝ ↦ (f.comp (X + C ε)).routhHurwitzMinor k) (𝓝[>] 0)
      (𝓝 (f.routhHurwitzMinor k)) := by
    rw [← hzero_eq]
    exact hcont_minor.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hge : 0 ≤ f.routhHurwitzMinor k :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ (hshift_pos ε hε).le)
  linarith

/-- Right-half-plane root criterion for `Δ_2`: if `0 < f.leadingCoeff`, `2 ≤ f.natDegree`, and
`f.routhHurwitzMinor 2 < 0`, then `f` has a complex root with `0 < z.re`. -/
theorem exists_re_pos_of_routhHurwitzMinor_two_neg {f : Polynomial ℝ} (hlc : 0 < f.leadingCoeff)
    (hd : 2 ≤ f.natDegree) (hmin : f.routhHurwitzMinor 2 < 0) :
    ∃ z : ℂ, aeval z f = 0 ∧ 0 < z.re :=
  exists_re_pos_of_routhHurwitzMinor_neg hlc (by omega) hd hmin

end RouthReduction

/-! ### Counterexample and Sharpness Witnesses -/

section Witnesses

/-- Negative witness: `X ^ 3 + X ^ 2 + X + 6` has strictly positive coefficients and `Δ_2 = -5 < 0`,
so it is not Hurwitz-stable. -/
theorem not_isHurwitzStable_cubic_counterexample :
    ¬ PaperLib.Polynomial.IsHurwitzStable (X ^ 3 + X ^ 2 + X + C 6 : Polynomial ℝ) := by
  set p : Polynomial ℝ := X ^ 3 + X ^ 2 + X + C 6
  have hdeg : p.natDegree = 3 := by dsimp [p]; compute_degree!
  have hlc : 0 < p.leadingCoeff := by
    rw [leadingCoeff, hdeg]
    dsimp [p]
    simp [coeff_X_pow, coeff_X]
  have hmin : p.routhHurwitzMinor 2 = -5 := by
    rw [routhHurwitzMinor_two (by omega), hdeg]
    dsimp [p]
    simp only [coeff_X_pow, coeff_X, coeff_C]
    norm_num
  exact not_isHurwitzStable_of_routhHurwitzMinor_two_nonpos hlc (by omega) (by linarith)

/-- Sharpness witness: `X ^ 4 + X ^ 3 + 2 X ^ 2 + X + 2` has strictly positive coefficients,
`Δ_1 = 1 > 0`, and `Δ_2 = 1 > 0`, yet `Δ_3 = -1 < 0`, so it is not Hurwitz-stable (demonstrating
that `Δ_1 > 0` and `Δ_2 > 0` are necessary but not sufficient). -/
theorem not_isHurwitzStable_quartic_minors_two_pos :
    let p : Polynomial ℝ := X ^ 4 + X ^ 3 + C 2 * X ^ 2 + X + C 2
    0 < p.routhHurwitzMinor 1 ∧ 0 < p.routhHurwitzMinor 2 ∧
      p.routhHurwitzMinor 3 < 0 ∧ ¬ PaperLib.Polynomial.IsHurwitzStable p := by
  intro p
  have hdeg : p.natDegree = 4 := by dsimp [p]; compute_degree!
  have hlc : 0 < p.leadingCoeff := by
    rw [leadingCoeff, hdeg]
    dsimp [p]
    simp [coeff_X_pow, coeff_X]
  have hc4 : p.coeff 4 = 1 := by dsimp [p]; simp [coeff_X_pow, coeff_X]
  have hc3 : p.coeff 3 = 1 := by dsimp [p]; simp [coeff_X_pow, coeff_X]
  have hc2 : p.coeff 2 = 2 := by dsimp [p]; simp [coeff_X_pow, coeff_X]
  have hc1 : p.coeff 1 = 1 := by dsimp [p]; simp [coeff_X_pow, coeff_X]
  have hc0 : p.coeff 0 = 2 := by dsimp [p]; simp [coeff_X_pow, coeff_X]
  have h1 : p.routhHurwitzMinor 1 = 1 := by
    rw [routhHurwitzMinor_one (by omega), hdeg]
    exact hc3
  have h2 : p.routhHurwitzMinor 2 = 1 := by
    rw [routhHurwitzMinor_two (by omega), hdeg, hc3, hc2, hc4, hc1]
    norm_num
  have h3 : p.routhHurwitzMinor 3 = -1 := by
    simp only [routhHurwitzMinor_def, Matrix.det_fin_three, routhHurwitzMatrix_apply, hdeg]
    have e00 : ((4 : ℕ) : ℤ) + (0 : ℕ) - 2 * (0 : ℕ) - 1 = (3 : ℕ) := by norm_num
    have e01 : ((4 : ℕ) : ℤ) + (0 : ℕ) - 2 * (1 : ℕ) - 1 = (1 : ℕ) := by norm_num
    have e02 : ((4 : ℕ) : ℤ) + (0 : ℕ) - 2 * (2 : ℕ) - 1 = -1 := by norm_num
    have e10 : ((4 : ℕ) : ℤ) + (1 : ℕ) - 2 * (0 : ℕ) - 1 = (4 : ℕ) := by norm_num
    have e11 : ((4 : ℕ) : ℤ) + (1 : ℕ) - 2 * (1 : ℕ) - 1 = (2 : ℕ) := by norm_num
    have e12 : ((4 : ℕ) : ℤ) + (1 : ℕ) - 2 * (2 : ℕ) - 1 = (0 : ℕ) := by norm_num
    have e20 : ((4 : ℕ) : ℤ) + (2 : ℕ) - 2 * (0 : ℕ) - 1 = (5 : ℕ) := by norm_num
    have e21 : ((4 : ℕ) : ℤ) + (2 : ℕ) - 2 * (1 : ℕ) - 1 = (3 : ℕ) := by norm_num
    have e22 : ((4 : ℕ) : ℤ) + (2 : ℕ) - 2 * (2 : ℕ) - 1 = (1 : ℕ) := by norm_num
    have hc5 : p.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, e00, e01, e02, e10, e11, e12, e20, e21,
      e22, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hc5, hc4, hc3, hc2, hc1, hc0]
    norm_num
  exact ⟨by linarith, by linarith, by linarith,
    not_isHurwitzStable_of_routhHurwitzMinor_nonpos hlc (k := 3) (by omega)
      (by rw [hdeg]; omega) (by linarith)⟩

end Witnesses

end Polynomial
