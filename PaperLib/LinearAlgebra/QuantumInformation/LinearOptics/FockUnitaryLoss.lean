/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.LinearOptics.FockSymmetric
public import PaperLib.LinearAlgebra.QuantumInformation.LinearOptics.LossyChannel

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Matrix.Block
import TauCeti.Data.Sym.Basic

/-!
# Truncated Direct-Sum Bosonic Fock Unitaries and Uniform-Loss Commutation

This module constructs the truncated direct-sum bosonic Fock unitary representation
`PaperLib.LinearOptics.fockLeUnitary` on `PaperLib.LinearOptics.FockConfigLe m N` across
photon-number sectors `0 ≤ k ≤ N`, proves the two-mode binomial polynomial entry formula,
establishes linear covariance of the bosonic annihilation operators
`PaperLib.LinearOptics.annihilationOp`, and proves that every multi-mode linear-optical Fock unitary
(and any embedded two-mode unitary `PaperLib.LinearOptics.twoModeEmbed`) commutes with uniform
pure-loss channels under standard Lean axioms.

## Main declarations

* `PaperLib.LinearOptics.fockConfigLeEquivSigma`, `PaperLib.LinearOptics.fockLeUnitary`,
  `PaperLib.LinearOptics.fockLeUnitary_one`, `PaperLib.LinearOptics.fockLeUnitary_mul`,
  `PaperLib.LinearOptics.fockLeUnitary_conjTranspose`,
  `PaperLib.LinearOptics.fockLeUnitary_mem_unitaryGroup`,
  `PaperLib.LinearOptics.fockLeUnitary_two_eq_twoModeBinom`: direct-sum decomposition of
  `FockConfigLe m N`, truncated Fock unitaries, and explicit two-mode binomial formula.
* `PaperLib.LinearOptics.annihilationOp`, `PaperLib.LinearOptics.annihilationOp_mul_fockLeUnitary`:
  bosonic annihilation operators on `FockConfigLe m N` and linear mode covariance.
* `PaperLib.LinearOptics.commute_uniformLoss_fockLeUnitary`, `PaperLib.LinearOptics.twoModeEmbed`,
  `PaperLib.LinearOptics.twoModeEmbedUnitary`,
  `PaperLib.LinearOptics.commute_uniformLoss_twoModeEmbed`: commutation of uniform pure-loss
  channels with multi-mode Fock unitaries and embedded two-mode beam splitters.
* `PaperLib.LinearOptics.witnessFockUnitaryLoss_threeMode_twoPhoton`: concrete $m = 3, N = 2$
  embedded beam-splitter Hong--Ou--Mandel and $50\%$ uniform-loss commutation witness.
-/

public section

open scoped ComplexOrder Matrix

namespace PaperLib.LinearOptics

/-! ### 1. Truncated Fock Unitary on `FockConfigLe m N` and Uniform-Loss Commutation -/

section FockLeAndLossCommutation

private lemma sym_heq_of_coe_eq {α : Type*} {N : ℕ} {k₁ k₂ : Fin (N + 1)} (hk : k₁ = k₂)
    {s₁ : Sym α k₁} {s₂ : Sym α k₂} (hcoe : (s₁ : Multiset α) = (s₂ : Multiset α)) :
    HEq s₁ s₂ := by subst hk; exact heq_of_eq (Sym.coe_injective hcoe)

private def fockMultiset {m N : ℕ} (s : FockConfigLe m N) : Multiset (Fin m) :=
  ∑ i : Fin m, Multiset.replicate (s i) i

private lemma card_fockMultiset {m N : ℕ} (s : FockConfigLe m N) :
    (fockMultiset s).card = ∑ i : Fin m, s i := by simp [fockMultiset, Multiset.card_sum]

private lemma count_fockMultiset {m N : ℕ} (s : FockConfigLe m N) (i : Fin m) :
    Multiset.count i (fockMultiset s) = s i := by
  simp [fockMultiset, Multiset.count_sum', Multiset.count_replicate, eq_comm]

/-- Canonical equivalence `FockConfigLe m N ≃ Σ k : Fin (N + 1), Sym (Fin m) k`. -/
def fockConfigLeEquivSigma (m N : ℕ) :
    FockConfigLe m N ≃ Σ k : Fin (N + 1), Sym (Fin m) k where
  toFun s := ⟨⟨∑ i, s i, Nat.lt_succ_of_le s.sum_le⟩, ⟨fockMultiset s, card_fockMultiset s⟩⟩
  invFun p := FockConfigLe.mk' p.2.multiplicity
    (by rw [Sym.sum_multiplicity]; exact Nat.le_of_lt_succ p.1.2)
  left_inv s := FockConfigLe.ext fun i ↦ count_fockMultiset s i
  right_inv p := by
    rcases p with ⟨k, t⟩
    have hk : (⟨∑ i : Fin m, t.multiplicity i, Nat.lt_succ_of_le
        (by rw [Sym.sum_multiplicity]; exact Nat.le_of_lt_succ k.2)⟩ : Fin (N + 1)) = k :=
      Fin.ext (Sym.sum_multiplicity t)
    refine Sigma.ext hk (sym_heq_of_coe_eq hk (Multiset.ext.mpr fun j ↦ ?_))
    change Multiset.count j (fockMultiset _) = Multiset.count j (t : Multiset (Fin m))
    rw [count_fockMultiset, FockConfigLe.mk'_apply, Sym.multiplicity_def]

/-- Total photon number coordinate of `PaperLib.LinearOptics.fockConfigLeEquivSigma`. -/
@[simp, grind =]
theorem fockConfigLeEquivSigma_fst (m N : ℕ) (s : FockConfigLe m N) :
    ((fockConfigLeEquivSigma m N s).1 : ℕ) = ∑ i : Fin m, s i := by rfl

/-- Multiplicity vector of the second component of `PaperLib.LinearOptics.fockConfigLeEquivSigma`.
-/
@[simp, grind =]
theorem fockConfigLeEquivSigma_snd_multiplicity (m N : ℕ) (s : FockConfigLe m N) (i : Fin m) :
    (fockConfigLeEquivSigma m N s).2.multiplicity i = s i := count_fockMultiset s i

/-- Mode occupation numbers of `(fockConfigLeEquivSigma m N).symm`. -/
@[simp, grind =]
theorem fockConfigLeEquivSigma_symm_apply (m N : ℕ)
    (p : Σ k : Fin (N + 1), Sym (Fin m) k) (i : Fin m) :
    ((fockConfigLeEquivSigma m N).symm p : Fin m → ℕ) i = p.2.multiplicity i := by rfl

/-- Truncated direct-sum bosonic Fock representation $U_F = \bigoplus_{k=0}^N U_F^{(k)}$
on `FockConfigLe m N`. -/
noncomputable def fockLeUnitary (m N : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ :=
  (Matrix.blockDiagonal' fun k : Fin (N + 1) ↦ fockUnitary m k U).submatrix
    (fockConfigLeEquivSigma m N) (fockConfigLeEquivSigma m N)

/-- Definitional expansion of `PaperLib.LinearOptics.fockLeUnitary`. -/
theorem fockLeUnitary_def (m N : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    fockLeUnitary m N U =
      (Matrix.blockDiagonal' fun k : Fin (N + 1) ↦ fockUnitary m k U).submatrix
        (fockConfigLeEquivSigma m N) (fockConfigLeEquivSigma m N) := by rfl

/-- `fockLeUnitary` vanishes between configurations of different total photon numbers. -/
theorem fockLeUnitary_apply_eq_zero_of_sum_ne (m N : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    {s' s : FockConfigLe m N} (h : ∑ i, s' i ≠ ∑ i, s i) :
    fockLeUnitary m N U s' s = 0 := by
  rw [fockLeUnitary_def, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  split_ifs with heq
  · exact absurd (by simpa using congrArg Fin.val heq) h
  · rfl

/-- Evaluation of `PaperLib.LinearOptics.fockLeUnitary` within photon sector `k : Fin (N + 1)`. -/
@[simp, grind =]
theorem fockLeUnitary_symm_apply (m N : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (k : Fin (N + 1)) (t' t : Sym (Fin m) k) :
    fockLeUnitary m N U ((fockConfigLeEquivSigma m N).symm ⟨k, t'⟩)
      ((fockConfigLeEquivSigma m N).symm ⟨k, t⟩) = fockUnitary m k U t' t := by
  simp [fockLeUnitary_def, Matrix.blockDiagonal'_apply]

private lemma fockLeUnitary_apply_of_sum_eq {m N k : ℕ} (hk : k ≤ N)
    (U : Matrix (Fin m) (Fin m) ℂ) {s' s : FockConfigLe m N}
    (hs' : ∑ j, s' j = k) (hs : ∑ j, s j = k) :
    fockLeUnitary m N U s' s =
      fockUnitary m k U ⟨fockMultiset s', (card_fockMultiset s').trans hs'⟩
        ⟨fockMultiset s, (card_fockMultiset s).trans hs⟩ := by
  let kf : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  let t' : Sym (Fin m) kf := ⟨fockMultiset s', (card_fockMultiset s').trans hs'⟩
  let t : Sym (Fin m) kf := ⟨fockMultiset s, (card_fockMultiset s).trans hs⟩
  have h1 : s' = (fockConfigLeEquivSigma m N).symm ⟨kf, t'⟩ :=
    FockConfigLe.ext fun j ↦ (count_fockMultiset s' j).symm
  have h2 : s = (fockConfigLeEquivSigma m N).symm ⟨kf, t⟩ :=
    FockConfigLe.ext fun j ↦ (count_fockMultiset s j).symm
  conv_lhs => rw [h1, h2]
  exact fockLeUnitary_symm_apply m N U kf t' t

/-- `fockLeUnitary` preserves the identity matrix. -/
@[simp]
theorem fockLeUnitary_one (m N : ℕ) : fockLeUnitary m N 1 = 1 := by
  rw [fockLeUnitary_def]
  have hblk : (Matrix.blockDiagonal' fun k : Fin (N + 1) ↦ fockUnitary m k 1) = 1 := by
    simp_rw [fockUnitary_one]; exact Matrix.blockDiagonal'_one
  rw [hblk, Matrix.submatrix_one _ (fockConfigLeEquivSigma m N).injective]

/-- Multiplicativity `fockLeUnitary m N (U * V) = fockLeUnitary m N U * fockLeUnitary m N V`. -/
theorem fockLeUnitary_mul (m N : ℕ) (U V : Matrix (Fin m) (Fin m) ℂ) :
    fockLeUnitary m N (U * V) = fockLeUnitary m N U * fockLeUnitary m N V := by
  rw [fockLeUnitary_def, fockLeUnitary_def, fockLeUnitary_def]; simp_rw [fockUnitary_mul]
  rw [Matrix.blockDiagonal'_mul, Matrix.submatrix_mul _ _ _ _ _
    (fockConfigLeEquivSigma m N).bijective]

/-- Conjugate transposition commutes with `PaperLib.LinearOptics.fockLeUnitary`. -/
@[simp]
theorem fockLeUnitary_conjTranspose (m N : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    fockLeUnitary m N Uᴴ = (fockLeUnitary m N U)ᴴ := by
  rw [fockLeUnitary_def, fockLeUnitary_def]; simp_rw [fockUnitary_conjTranspose]
  rw [← Matrix.blockDiagonal'_conjTranspose]; rfl

/-- If `U` is unitary on `Fin m`, then `fockLeUnitary m N U` is unitary on `FockConfigLe m N`. -/
theorem fockLeUnitary_mem_unitaryGroup (m N : ℕ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    fockLeUnitary m N U ∈ Matrix.unitaryGroup (FockConfigLe m N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← fockLeUnitary_conjTranspose,
    ← fockLeUnitary_mul, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU,
    fockLeUnitary_one]

private lemma poly_linear_pow (a b : ℂ) (n : ℕ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n =
      ∑ p : Fin (n + 1), Polynomial.C ((Nat.choose n p : ℂ) * a ^ (p : ℕ) *
        b ^ (n - (p : ℕ))) * Polynomial.X ^ (p : ℕ) := by
  rw [add_pow, ← Fin.sum_univ_eq_sum_range _ (n + 1)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
    Polynomial.C_mul, Polynomial.C_mul]; ring

/-- Explicit two-mode binomial entry formula for `fockLeUnitary 2 N U`. -/
theorem fockLeUnitary_two_eq_twoModeBinom (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (s' s : FockConfigLe 2 N) :
    fockLeUnitary 2 N U s' s =
      if s' 0 + s' 1 = s 0 + s 1 then
        ((Real.sqrt (((s' 0).factorial * (s' 1).factorial : ℕ) : ℝ) /
          Real.sqrt (((s 0).factorial * (s 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ p : Fin (s 0 + 1), ∑ q : Fin (s 1 + 1),
            if (p : ℕ) + (q : ℕ) = s' 0 then
              (Nat.choose (s 0) p : ℂ) * (Nat.choose (s 1) q : ℂ) *
                U 0 0 ^ (p : ℕ) * U 1 0 ^ (s 0 - (p : ℕ)) *
                U 0 1 ^ (q : ℕ) * U 1 1 ^ (s 1 - (q : ℕ))
            else 0
      else 0 := by
  by_cases hsum : s' 0 + s' 1 = s 0 + s 1
  · rw [ite_eq_left hsum]
    have hs'_sum : ∑ i : Fin 2, s' i = s 0 + s 1 := by simpa [Fin.sum_univ_two] using hsum
    have hs_sum : ∑ i : Fin 2, s i = s 0 + s 1 := Fin.sum_univ_two s
    have hle : s 0 + s 1 ≤ N := hs_sum ▸ s.sum_le
    let t' : Sym (Fin 2) (s 0 + s 1) := ⟨fockMultiset s', (card_fockMultiset s').trans hs'_sum⟩
    let t : Sym (Fin 2) (s 0 + s 1) := ⟨fockMultiset s, (card_fockMultiset s).trans hs_sum⟩
    have hs'_m0 : t'.multiplicity 0 = s' 0 := count_fockMultiset s' 0
    have hs'_m1 : t'.multiplicity 1 = s' 1 := count_fockMultiset s' 1
    have hs_m0 : t.multiplicity 0 = s 0 := count_fockMultiset s 0
    have hs_m1 : t.multiplicity 1 = s 1 := count_fockMultiset s 1
    let c : Fin (s 0 + s 1) → Fin 2 := fun j ↦ if (j : ℕ) < s 0 then 0 else 1
    have hc_sym : Sym.ofFn c = t := by
      apply Sym.ext_multiplicity; intro j
      rw [Sym.multiplicity_ofFn, Finset.card_filter, Fin.sum_univ_add]
      have hj0 : ∀ x : Fin (s 0), c (Fin.castAdd (s 1) x) = 0 := fun x ↦ by simp [c, x.2]
      have hj1 : ∀ y : Fin (s 1), c (Fin.natAdd (s 0) y) = 1 := fun y ↦ by
        simp [c, show ¬ (s 0 + (y : ℕ) < s 0) by omega]
      fin_cases j <;> dsimp <;> simp [hj0, hj1, hs_m0, hs_m1]
    let P : Polynomial ℂ := ∏ j : Fin (s 0 + s 1),
      (Polynomial.C (U 0 (c j)) * Polynomial.X + Polynomial.C (U 1 (c j)))
    have hP_lhs : P.coeff (s' 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin (s 0 + s 1) → Fin 2 ↦ Sym.ofFn a = t'),
          ∏ j : Fin (s 0 + s 1), U (a j) (c j) := by
      have hexp : P = ∑ a : Fin (s 0 + s 1) → Fin 2, Polynomial.C (∏ j, U (a j) (c j)) *
          Polynomial.X ^ (Finset.univ.filter fun j ↦ a j = 0).card := by
        have hlin : ∀ j, Polynomial.C (U 0 (c j)) * Polynomial.X + Polynomial.C (U 1 (c j)) =
            ∑ b : Fin 2, if b = 0 then Polynomial.C (U 0 (c j)) * Polynomial.X
              else Polynomial.C (U 1 (c j)) := fun j ↦ by simp [Fin.sum_univ_two]
        simp_rw [P, hlin, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hprod : (∏ j : Fin (s 0 + s 1),
            if a j = 0 then Polynomial.C (U 0 (c j)) * Polynomial.X else Polynomial.C (U 1 (c j))) =
            ∏ j : Fin (s 0 + s 1), Polynomial.C (U (a j) (c j)) *
              if a j = 0 then Polynomial.X else 1 := Finset.prod_congr rfl fun j _ ↦ by
          rcases eq_or_ne (a j) 0 with ha | ha
          · simp [ha]
          · have ha1 : a j = 1 := Fin.ext (by have := (a j).2; have := Fin.val_ne_of_ne ha; omega)
            simp [ha1]
        rw [hprod, Finset.prod_mul_distrib, map_prod, Finset.prod_ite, Finset.prod_const_one,
          mul_one, Finset.prod_const]
      rw [hexp, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hiff : s' 0 = (Finset.univ.filter fun j ↦ a j = 0).card ↔ Sym.ofFn a = t' := by
        rw [← Sym.multiplicity_ofFn a 0]
        refine ⟨fun h ↦ Sym.ext_multiplicity fun i ↦ ?_, fun h ↦ ?_⟩
        · fin_cases i <;> dsimp
          · rw [hs'_m0, h]
          · have hsum_a := Sym.sum_multiplicity (Sym.ofFn a)
            rw [Fin.sum_univ_two] at hsum_a; rw [hs'_m1]; omega
        · rw [← hs'_m0, ← h]
      by_cases hcond : Sym.ofFn a = t'
      · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
      · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]
    have hP_rhs : P.coeff (s' 0) = ∑ p : Fin (s 0 + 1), ∑ q : Fin (s 1 + 1),
        if (p : ℕ) + (q : ℕ) = s' 0 then
          (Nat.choose (s 0) p : ℂ) * (Nat.choose (s 1) q : ℂ) *
            U 0 0 ^ (p : ℕ) * U 1 0 ^ (s 0 - (p : ℕ)) *
            U 0 1 ^ (q : ℕ) * U 1 1 ^ (s 1 - (q : ℕ)) else 0 := by
      have hP_mul : P = (Polynomial.C (U 0 0) * Polynomial.X + Polynomial.C (U 1 0)) ^ s 0 *
          (Polynomial.C (U 0 1) * Polynomial.X + Polynomial.C (U 1 1)) ^ s 1 := by
        change (∏ j : Fin (s 0 + s 1),
          (Polynomial.C (U 0 (c j)) * Polynomial.X + Polynomial.C (U 1 (c j)))) = _
        rw [Fin.prod_univ_add]; congr 1
        · trans ∏ _x : Fin (s 0), (Polynomial.C (U 0 0) * Polynomial.X + Polynomial.C (U 1 0))
          · exact Finset.prod_congr rfl fun x _ ↦ by simp [c, x.2]
          · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        · trans ∏ _y : Fin (s 1), (Polynomial.C (U 0 1) * Polynomial.X + Polynomial.C (U 1 1))
          · exact Finset.prod_congr rfl fun y _ ↦ by
              simp [c, show ¬ (s 0 + (y : ℕ) < s 0) by omega]
          · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hP_mul, poly_linear_pow, poly_linear_pow, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hpq : (p : ℕ) + (q : ℕ) = s' 0
      · simp only [hpq, ↓reduceIte, mul_one]; ring
      · simp only [hpq, Ne.symm hpq, ↓reduceIte, mul_zero]
    have hfac_t' : t'.multiplicityFactorial = (s' 0).factorial * (s' 1).factorial := by
      rw [Sym.multiplicityFactorial_eq_prod_factorial, Fin.prod_univ_two, hs'_m0, hs'_m1]
    have hfac_t : t.multiplicityFactorial = (s 0).factorial * (s 1).factorial := by
      rw [Sym.multiplicityFactorial_eq_prod_factorial, Fin.prod_univ_two, hs_m0, hs_m1]
    have hperm : U.repeatedPermanent t' t =
        (((s' 0).factorial * (s' 1).factorial : ℕ) : ℂ) * P.coeff (s' 0) := by
      have hp := mul_sum_filter_ofFn_prod_eq_repeatedPermanent Uᵀ c t'
      have hp' : (∑ a ∈ Finset.univ.filter
          (fun f : Fin (s 0 + s 1) → Fin 2 ↦ Sym.ofFn f = t'), ∏ j, U (a j) (c j)) =
          ∑ a ∈ Finset.univ.filter (fun f : Fin (s 0 + s 1) → Fin 2 ↦ Sym.ofFn f = t'),
            ∏ j, Uᵀ (c j) (a j) := rfl
      rw [← hc_sym, ← Matrix.repeatedPermanent_transpose, ← hp, ← hp', hP_lhs, hfac_t']
    rw [fockLeUnitary_apply_of_sum_eq hle U hs'_sum hs_sum]
    change fockUnitary 2 (s 0 + s 1) U t' t = _
    rw [fockUnitary_apply, hperm, hP_rhs, hfac_t', hfac_t]
    let A : ℕ := (s' 0).factorial * (s' 1).factorial
    let B : ℕ := (s 0).factorial * (s 1).factorial
    have h1 : Real.sqrt (A : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (mul_pos (Nat.factorial_pos _)
        (Nat.factorial_pos _)))
    have h2 : Real.sqrt (B : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (mul_pos (Nat.factorial_pos _)
        (Nat.factorial_pos _)))
    have hreal : (A : ℝ) / Real.sqrt ((A * B : ℕ) : ℝ) = Real.sqrt (A : ℝ) / Real.sqrt (B : ℝ) := by
      rw [Nat.cast_mul A B, Real.sqrt_mul (Nat.cast_nonneg A)]
      field_simp [h1, h2]
      exact (Real.sq_sqrt (Nat.cast_nonneg A)).symm
    have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
    simp only [Complex.ofReal_div, Complex.ofReal_natCast] at hC
    change ((A : ℂ) * _) / ((Real.sqrt ((A * B : ℕ) : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (A : ℝ) / Real.sqrt (B : ℝ) : ℝ) : ℂ) * _
    rw [mul_div_right_comm, hC, ← Complex.ofReal_div]
  · rw [ite_eq_right hsum, fockLeUnitary_apply_eq_zero_of_sum_ne]
    simpa [Fin.sum_univ_two] using hsum

/-- Bosonic annihilation operator $a_i$ on `FockConfigLe m N`. -/
noncomputable def annihilationOp (m N : ℕ) (i : Fin m) :
    Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ :=
  Matrix.of fun s' s : FockConfigLe m N ↦
    if (∀ j, j ≠ i → s' j = s j) ∧ s' i + 1 = s i then
      ((Real.sqrt (s i : ℝ) : ℝ) : ℂ) else 0

/-- Definitional expansion of `PaperLib.LinearOptics.annihilationOp`. -/
theorem annihilationOp_def (m N : ℕ) (i : Fin m) :
    annihilationOp m N i = Matrix.of fun s' s : FockConfigLe m N ↦
      if (∀ j, j ≠ i → s' j = s j) ∧ s' i + 1 = s i then
        ((Real.sqrt (s i : ℝ) : ℝ) : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.LinearOptics.annihilationOp`. -/
@[simp, grind =]
theorem annihilationOp_apply (m N : ℕ) (i : Fin m) (s' s : FockConfigLe m N) :
    annihilationOp m N i s' s =
      if (∀ j, j ≠ i → s' j = s j) ∧ s' i + 1 = s i then
        ((Real.sqrt (s i : ℝ) : ℝ) : ℂ) else 0 := by rfl

private def symErase {m k : ℕ} (t : Sym (Fin m) (k + 1)) (j : Fin m)
    (hj : t.multiplicity j ≠ 0) : Sym (Fin m) k :=
  ⟨(t : Multiset (Fin m)).erase j, by
    have hmem : j ∈ (t : Multiset (Fin m)) :=
      Multiset.count_pos.mp (Nat.pos_of_ne_zero (by simpa [Sym.multiplicity_def] using hj))
    rw [Multiset.card_erase_of_mem hmem, Sym.card_coe]; rfl⟩

private lemma symErase_multiplicity {m k : ℕ} (t : Sym (Fin m) (k + 1)) (j : Fin m)
    (hj : t.multiplicity j ≠ 0) (q : Fin m) :
    (symErase t j hj).multiplicity q =
      if q = j then t.multiplicity q - 1 else t.multiplicity q := by
  change ((t : Multiset (Fin m)).erase j).count q =
    if q = j then (t : Multiset (Fin m)).count q - 1 else (t : Multiset (Fin m)).count q
  by_cases hq : q = j <;> simp [hq, Multiset.count_erase_self, Multiset.count_erase_of_ne]

private lemma cons_symErase {m k : ℕ} (t : Sym (Fin m) (k + 1)) (j : Fin m)
    (hj : t.multiplicity j ≠ 0) : j ::ₛ symErase t j hj = t := by
  apply Sym.ext_multiplicity; intro q; rw [Sym.multiplicity_cons, symErase_multiplicity]
  by_cases hq : q = j
  · subst hq; have := Nat.pos_of_ne_zero hj; simp; omega
  · simp [hq]

private lemma symErase_ofFn_swap_succ {m k : ℕ} (c : Fin (k + 1) → Fin m) (p : Fin (k + 1))
    (hj : (Sym.ofFn c).multiplicity (c p) ≠ 0) :
    Sym.ofFn (fun x : Fin k ↦ c ((Equiv.swap 0 p) x.succ)) = symErase (Sym.ofFn c) (c p) hj := by
  apply Sym.ext_multiplicity; intro q; rw [Sym.multiplicity_ofFn, symErase_multiplicity]
  let f : Fin k → Fin (k + 1) := fun x ↦ (Equiv.swap 0 p) x.succ
  have hf_ne : ∀ x : Fin k, f x ≠ p := fun x hx ↦ by
    have := (Equiv.swap 0 p).injective (hx.trans (Equiv.swap_apply_left 0 p).symm)
    exact Fin.succ_ne_zero x this
  have hbij : (Finset.univ.filter fun x : Fin k ↦ c (f x) = q).card =
      (Finset.univ.filter fun a : Fin (k + 1) ↦ a ≠ p ∧ c a = q).card :=
    Finset.card_bij (fun x _ ↦ f x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ne x, (Finset.mem_filter.mp hx).2⟩)
      (fun x₁ _ x₂ _ h ↦ Fin.succ_injective _ ((Equiv.swap 0 p).injective h))
      (fun a ha ↦ by
        obtain ⟨ha_ne, ha_eq⟩ := (Finset.mem_filter.mp ha).2
        have h0 : Equiv.swap 0 p a ≠ 0 := fun h0 ↦ ha_ne (by
          have := congrArg (Equiv.swap 0 p) h0
          rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this; exact this)
        refine ⟨(Equiv.swap 0 p a).pred h0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [f]; rw [Fin.succ_pred, Equiv.swap_apply_self]; exact ha_eq
        · dsimp only [f]; rw [Fin.succ_pred, Equiv.swap_apply_self])
  rw [hbij, Sym.multiplicity_ofFn]
  by_cases hq : q = c p
  · subst hq; rw [ite_eq_left rfl]
    have hp_mem : p ∈ Finset.univ.filter (fun a : Fin (k + 1) ↦ c a = c p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have her : Finset.univ.filter (fun a : Fin (k + 1) ↦ a ≠ p ∧ c a = c p) =
        (Finset.univ.filter (fun a : Fin (k + 1) ↦ c a = c p)).erase p := by
      ext a; simp [Finset.mem_erase, and_comm]
    rw [her, Finset.card_erase_of_mem hp_mem]
  · rw [ite_eq_right hq]; congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl rfl; exact hq rfl

private lemma repeatedPermanent_cons {m k : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (i : Fin m) (t' : Sym (Fin m) k) (t : Sym (Fin m) (k + 1)) :
    U.repeatedPermanent (i ::ₛ t') t =
      ∑ j : Fin m, if hj : t.multiplicity j = 0 then 0 else
        (t.multiplicity j : ℂ) * U i j * U.repeatedPermanent t' (symErase t j hj) := by
  obtain ⟨r, rfl⟩ := Sym.ofFn_surjective t'
  obtain ⟨c, rfl⟩ := Sym.ofFn_surjective t
  rw [← Sym.ofFn_cons, Matrix.repeatedPermanent_ofFn, ← Matrix.permanent_transpose]
  have hdec : (U.repeatedSubmatrix (Fin.cons i r) c)ᵀ.permanent =
      ∑ p : Fin (k + 1), U i (c p) *
        U.repeatedPermanent (Sym.ofFn r)
          (Sym.ofFn fun x : Fin k ↦ c ((Equiv.swap 0 p) x.succ)) := by
    rw [Matrix.permanent, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.repeatedPermanent_ofFn, ← Matrix.permanent_transpose, Matrix.permanent,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp [Matrix.transpose_apply, Matrix.repeatedSubmatrix_apply]
  rw [hdec, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := c) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · have hemp : Finset.univ.filter (fun p : Fin (k + 1) ↦ c p = j) = ∅ := by
      rw [← Finset.card_eq_zero, ← Sym.multiplicity_ofFn]; exact hj
    rw [hemp, Finset.sum_empty]
  · have hconst : (∑ p ∈ Finset.univ.filter (fun p : Fin (k + 1) ↦ c p = j),
        U i (c p) * U.repeatedPermanent (Sym.ofFn r)
          (Sym.ofFn fun x : Fin k ↦ c ((Equiv.swap 0 p) x.succ))) =
        ∑ _p ∈ Finset.univ.filter (fun p : Fin (k + 1) ↦ c p = j),
          U i j * U.repeatedPermanent (Sym.ofFn r) (symErase (Sym.ofFn c) j hj) :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hcp : c p = j := (Finset.mem_filter.mp hp).2
        have hj' : (Sym.ofFn c).multiplicity (c p) ≠ 0 := hcp ▸ hj
        have hs := symErase_ofFn_swap_succ c p hj'
        have hperm_eq : U.repeatedPermanent (Sym.ofFn r) (symErase (Sym.ofFn c) (c p) hj') =
            U.repeatedPermanent (Sym.ofFn r) (symErase (Sym.ofFn c) j hj) := by
          subst hcp; rfl
        rw [hs, hperm_eq, hcp]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, ← Sym.multiplicity_ofFn, mul_assoc]

private lemma prod_factorial_update_succ_nat {m : ℕ} (s : Fin m → ℕ) (i : Fin m) :
    ∏ k : Fin m, (if k = i then s k + 1 else s k).factorial =
      (s i + 1) * ∏ k : Fin m, (s k).factorial := by
  have h1 : ∏ k : Fin m, (if k = i then s k + 1 else s k).factorial =
      (s i + 1).factorial * ∏ k ∈ Finset.univ.erase i, (if k = i then s k + 1 else s k).factorial :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ (if k = i then s k + 1 else s k).factorial)
      (Finset.mem_univ i)).symm.trans (by simp)
  have h2 : ∏ k : Fin m, (s k).factorial =
      (s i).factorial * ∏ k ∈ Finset.univ.erase i, (s k).factorial :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ (s k).factorial) (Finset.mem_univ i)).symm
  have hrest : (∏ k ∈ Finset.univ.erase i, (if k = i then s k + 1 else s k).factorial) =
      ∏ k ∈ Finset.univ.erase i, (s k).factorial :=
    Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [h1, h2, hrest, Nat.factorial_succ]; ring

private lemma prod_factorial_update_succ {m : ℕ} (s : Fin m → ℕ) (i : Fin m) :
    (∏ k : Fin m, (if k = i then s k + 1 else s k).factorial : ℝ) =
      ((s i + 1 : ℕ) : ℝ) * (∏ k : Fin m, (s k).factorial : ℝ) := by
  exact_mod_cast prod_factorial_update_succ_nat s i

private lemma multiplicityFactorial_cons {m k : ℕ} (i : Fin m) (t : Sym (Fin m) k) :
    ((i ::ₛ t).multiplicityFactorial : ℝ) =
      ((t.multiplicity i + 1 : ℕ) : ℝ) * (t.multiplicityFactorial : ℝ) := by
  rw [Sym.multiplicityFactorial_eq_prod_factorial, Sym.multiplicityFactorial_eq_prod_factorial]
  exact_mod_cast (Finset.prod_congr rfl fun q _ ↦ by rw [Sym.multiplicity_cons]).trans
    (prod_factorial_update_succ_nat t.multiplicity i)

/-- **Bosonic annihilation covariance under `fockLeUnitary`**:
`a_i * U_F = ∑ j, U_{i, j} • (U_F * a_j)`. -/
theorem annihilationOp_mul_fockLeUnitary (m N : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    annihilationOp m N i * fockLeUnitary m N U =
      ∑ j : Fin m, U i j • (fockLeUnitary m N U * annihilationOp m N j) := by
  ext s' s; rw [Matrix.mul_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  by_cases hsum : ∑ k : Fin m, s' k + 1 = ∑ k : Fin m, s k
  · have hle : ∑ k : Fin m, s' k + 1 ≤ N := hsum ▸ s.sum_le
    let k0 := ∑ k : Fin m, s' k
    let x0 : FockConfigLe m N := FockConfigLe.mk' (fun j ↦ if j = i then s' j + 1 else s' j)
      (by
        have hs' : ∑ j : Fin m, (if j = i then s' j + 1 else s' j) = k0 + 1 := by
          have : ∀ j : Fin m, (if j = i then s' j + 1 else s' j) =
              s' j + if j = i then 1 else 0 := fun j ↦ by split_ifs <;> rfl
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rfl
        rw [hs']; exact hle)
    have hx0_sum : ∑ j : Fin m, x0 j = k0 + 1 := by
      have : ∀ j : Fin m, x0 j = s' j + if j = i then 1 else 0 := fun j ↦ by
        simp only [x0, FockConfigLe.mk'_apply]; split_ifs <;> rfl
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
    let t' : Sym (Fin m) k0 := ⟨fockMultiset s', card_fockMultiset s'⟩
    let t : Sym (Fin m) (k0 + 1) := ⟨fockMultiset s, (card_fockMultiset s).trans hsum.symm⟩
    have hx0_sym : (⟨fockMultiset x0, (card_fockMultiset x0).trans hx0_sum⟩ :
        Sym (Fin m) (k0 + 1)) = i ::ₛ t' := by
      apply Sym.ext_multiplicity; intro q
      change Sym.multiplicity (⟨fockMultiset x0, _⟩ : Sym (Fin m) (k0 + 1)) q =
        (i ::ₛ t').multiplicity q
      have hqt' : t'.multiplicity q = s' q := count_fockMultiset s' q
      have hqx0 : Sym.multiplicity (⟨fockMultiset x0, (card_fockMultiset x0).trans hx0_sum⟩ :
          Sym (Fin m) (k0 + 1)) q = x0 q := count_fockMultiset x0 q
      rw [hqx0, Sym.multiplicity_cons, hqt']; simp [x0]
    have hlhs : (∑ x : FockConfigLe m N, annihilationOp m N i s' x * fockLeUnitary m N U x s) =
        U.repeatedPermanent (i ::ₛ t') t /
          ((Real.sqrt ((t'.multiplicityFactorial * t.multiplicityFactorial : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single x0]
      · rw [annihilationOp_apply, ite_eq_left ⟨fun j hj ↦ by simp [x0, hj], by simp [x0]⟩,
          fockLeUnitary_apply_of_sum_eq hle U hx0_sum hsum.symm, hx0_sym]
        change _ * fockUnitary m (k0 + 1) U (i ::ₛ t') t = _
        rw [fockUnitary_apply]
        have hx0_i : (x0 i : ℝ) = (t'.multiplicity i + 1 : ℕ) := by
          have : t'.multiplicity i = s' i := count_fockMultiset s' i
          simp [x0, this]
        have hfac := multiplicityFactorial_cons i t'
        have hne1 : Real.sqrt ((t'.multiplicity i + 1 : ℕ) : ℝ) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
        have hne2 : Real.sqrt ((t'.multiplicityFactorial * t.multiplicityFactorial : ℕ) : ℝ) ≠
            0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr
            (mul_pos t'.multiplicityFactorial_pos t.multiplicityFactorial_pos))
        have hreal : Real.sqrt (x0 i : ℝ) / Real.sqrt (((i ::ₛ t').multiplicityFactorial *
              t.multiplicityFactorial : ℕ) : ℝ) =
            1 / Real.sqrt ((t'.multiplicityFactorial * t.multiplicityFactorial : ℕ) : ℝ) := by
          rw [hx0_i, Nat.cast_mul, hfac, mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _),
            ← Nat.cast_mul]
          field_simp [hne1, hne2]
        have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
        simp only [Complex.ofReal_div, Complex.ofReal_one] at hC
        calc ((Real.sqrt (x0 i : ℝ) : ℝ) : ℂ) * (U.repeatedPermanent (i ::ₛ t') t /
              ((Real.sqrt (((i ::ₛ t').multiplicityFactorial * t.multiplicityFactorial : ℕ) :
                ℝ) : ℝ) : ℂ))
            = (((Real.sqrt (x0 i : ℝ) : ℝ) : ℂ) /
                ((Real.sqrt (((i ::ₛ t').multiplicityFactorial * t.multiplicityFactorial : ℕ) :
                  ℝ) : ℝ) : ℂ)) * U.repeatedPermanent (i ::ₛ t') t := by ring
          _ = U.repeatedPermanent (i ::ₛ t') t /
                ((Real.sqrt ((t'.multiplicityFactorial * t.multiplicityFactorial : ℕ) : ℝ) : ℝ) :
                  ℂ) := by rw [hC, one_div, div_eq_inv_mul]
      · intro x _ hx
        rw [annihilationOp_apply, ite_eq_right fun h ↦ hx (FockConfigLe.ext fun j ↦ by
          by_cases hj : j = i <;> simp [x0, hj, h.1, h.2]), zero_mul]
      · simp
    have hrhs_j : ∀ j : Fin m, (U i j * ∑ y : FockConfigLe m N,
        fockLeUnitary m N U s' y * annihilationOp m N j y s) =
        if hj : t.multiplicity j = 0 then 0 else
          ((t.multiplicity j : ℂ) * U i j * U.repeatedPermanent t' (symErase t j hj)) /
            ((Real.sqrt ((t'.multiplicityFactorial * t.multiplicityFactorial : ℕ) : ℝ) : ℝ) :
              ℂ) := by
      intro j; split_ifs with hj
      · have hsj : s j = 0 := (count_fockMultiset s j).symm.trans hj
        rw [Finset.sum_eq_zero, mul_zero]; intro y _
        rw [annihilationOp_apply, ite_eq_right (fun hy ↦ by have := hy.2; omega), mul_zero]
      · have hsj_pos : 0 < s j :=
          Nat.pos_of_ne_zero (fun h0 ↦ hj ((count_fockMultiset s j).trans h0))
        let y0 : FockConfigLe m N := FockConfigLe.mk' (fun q ↦ if q = j then s q - 1 else s q)
          ((Finset.sum_le_sum fun q _ ↦ by split_ifs <;> omega).trans s.sum_le)
        have hy0_sum : ∑ q : Fin m, y0 q = k0 := by
          have : ∀ q : Fin m, y0 q + (if q = j then 1 else 0) = s q := fun q ↦ by
            simp only [y0, FockConfigLe.mk'_apply]; split_ifs with hq
            · subst hq; exact Nat.sub_add_cancel hsj_pos
            · simp
          have hadd : ∑ q : Fin m, y0 q + 1 = ∑ q : Fin m, s q := by
            have := Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) ↦ this q
            simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte] using this
          change ∑ q : Fin m, y0 q = ∑ q : Fin m, s' q
          omega
        have hy0_sym : (⟨fockMultiset y0, (card_fockMultiset y0).trans hy0_sum⟩ :
            Sym (Fin m) k0) = symErase t j hj := by
          apply Sym.ext_multiplicity; intro q; rw [symErase_multiplicity]
          have hq_y : Sym.multiplicity (⟨fockMultiset y0, (card_fockMultiset y0).trans hy0_sum⟩ :
              Sym (Fin m) k0) q = y0 q := count_fockMultiset y0 q
          have hq_t : t.multiplicity q = s q := count_fockMultiset s q
          rw [hq_y, hq_t]; simp [y0]
        rw [Finset.sum_eq_single y0]
        · rw [annihilationOp_apply, ite_eq_left ⟨fun q hq ↦ by simp [y0, hq],
              by simp [y0, Nat.sub_add_cancel hsj_pos]⟩,
            fockLeUnitary_apply_of_sum_eq (by change ∑ q, s' q ≤ N; omega) U rfl hy0_sum, hy0_sym]
          change U i j * (fockUnitary m k0 U t' (symErase t j hj) * _) = _
          rw [fockUnitary_apply]
          have hsj_t : (s j : ℝ) = (t.multiplicity j : ℕ) := by
            congr 1; exact (count_fockMultiset s j).symm
          have hfac_t : (t.multiplicityFactorial : ℝ) =
              (t.multiplicity j : ℝ) * ((symErase t j hj).multiplicityFactorial : ℝ) := by
            have hcons := multiplicityFactorial_cons j (symErase t j hj)
            rw [cons_symErase t j hj] at hcons
            have hmult : (symErase t j hj).multiplicity j + 1 = t.multiplicity j := by
              rw [symErase_multiplicity, ite_eq_left rfl]
              exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)
            rw [hmult] at hcons; exact hcons
          have hne1 : Real.sqrt (t.multiplicity j : ℝ) ≠ 0 :=
            Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
          have hne2 : Real.sqrt ((t'.multiplicityFactorial * t.multiplicityFactorial : ℕ) : ℝ) ≠
              0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr
              (mul_pos t'.multiplicityFactorial_pos t.multiplicityFactorial_pos))
          have hreal : Real.sqrt (s j : ℝ) / Real.sqrt ((t'.multiplicityFactorial *
                (symErase t j hj).multiplicityFactorial : ℕ) : ℝ) =
              (t.multiplicity j : ℝ) /
                Real.sqrt ((t'.multiplicityFactorial * t.multiplicityFactorial : ℕ) : ℝ) := by
            rw [hsj_t, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
            have hsq : Real.sqrt ((t'.multiplicityFactorial : ℝ) * (t.multiplicity j : ℝ) *
                ((symErase t j hj).multiplicityFactorial : ℝ)) =
                Real.sqrt (t.multiplicity j : ℝ) * (Real.sqrt (t'.multiplicityFactorial : ℝ) *
                  Real.sqrt ((symErase t j hj).multiplicityFactorial : ℝ)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]; ring
            rw [Nat.cast_mul, hfac_t, ← mul_assoc, hsq]; field_simp [hne1, hne2]
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
          simp only [Complex.ofReal_div, Complex.ofReal_natCast] at hC
          calc U i j * ((U.repeatedPermanent t' (symErase t j hj) / ((Real.sqrt
                ((t'.multiplicityFactorial * (symErase t j hj).multiplicityFactorial : ℕ) : ℝ) :
                  ℝ) : ℂ)) * ((Real.sqrt (s j : ℝ) : ℝ) : ℂ))
              = (((Real.sqrt (s j : ℝ) : ℝ) : ℂ) / ((Real.sqrt ((t'.multiplicityFactorial *
                  (symErase t j hj).multiplicityFactorial : ℕ) : ℝ) : ℝ) : ℂ)) *
                  (U i j * U.repeatedPermanent t' (symErase t j hj)) := by ring
            _ = _ := by rw [hC]; ring
        · intro y _ hy
          rw [annihilationOp_apply, ite_eq_right fun hy' ↦ hy (FockConfigLe.ext fun q ↦ by
            by_cases hq : q = j <;> simp [y0, hq, hy'.1, ← hy'.2]), mul_zero]
        · simp
    have hrhs_j' : ∀ j : Fin m, (U i j * ∑ y : FockConfigLe m N,
        fockLeUnitary m N U s' y * annihilationOp m N j y s) =
        (if hj : t.multiplicity j = 0 then 0 else
          (t.multiplicity j : ℂ) * U i j * U.repeatedPermanent t' (symErase t j hj)) /
            ((Real.sqrt ((t'.multiplicityFactorial * t.multiplicityFactorial : ℕ) : ℝ) : ℝ) :
              ℂ) := fun j ↦ by
      rw [hrhs_j j]; split_ifs <;> simp
    rw [hlhs]; simp_rw [hrhs_j']; rw [← Finset.sum_div, repeatedPermanent_cons]
  · have hlhs : (∑ x : FockConfigLe m N, annihilationOp m N i s' x * fockLeUnitary m N U x s) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [annihilationOp_apply]; split_ifs with hx
        · have hxsum : ∑ k : Fin m, x k ≠ ∑ k : Fin m, s k := by
            have : ∀ k, x k = s' k + if k = i then 1 else 0 := fun k ↦ by
              by_cases hk : k = i
              · subst hk; simp [hx.2]
              · simp [hx.1 k hk, hk]
            have hsum_x : ∑ k, x k = ∑ k, s' k + 1 := by
              simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            omega
          rw [fockLeUnitary_apply_eq_zero_of_sum_ne m N U hxsum, mul_zero]
        · exact zero_mul _
    have hrhs : (∑ j : Fin m, U i j * ∑ y : FockConfigLe m N,
        fockLeUnitary m N U s' y * annihilationOp m N j y s) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Finset.sum_eq_zero, mul_zero]; intro y _
        rw [annihilationOp_apply]; split_ifs with hy
        · have hysum : ∑ k : Fin m, s' k ≠ ∑ k : Fin m, y k := by
            have : ∀ k, y k + (if k = j then 1 else 0) = s k := fun k ↦ by
              by_cases hk : k = j
              · subst hk; simp [hy.2]
              · simp [hy.1 k hk, hk]
            have hadd : ∑ k : Fin m, y k + 1 = ∑ k : Fin m, s k := by
              have := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ this k
              simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte] using this
            omega
          rw [fockLeUnitary_apply_eq_zero_of_sum_ne m N U hysum, zero_mul]
        · exact mul_zero _
    rw [hlhs, hrhs]

private noncomputable def annihilationWord (m N : ℕ) :
    (L : ℕ) → (Fin L → Fin m) → Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ
  | 0, _ => 1
  | L + 1, w => annihilationOp m N (w 0) * annihilationWord m N L (Fin.tail w)

private lemma annihilationWord_apply (m N : ℕ) :
    ∀ (L : ℕ) (w : Fin L → Fin m) (s' s : FockConfigLe m N),
      annihilationWord m N L w s' s =
        if ∀ i : Fin m, s' i + (Sym.ofFn w).multiplicity i = s i then
          ((Real.sqrt ((∏ i, (s i).factorial : ℕ) : ℝ) /
            Real.sqrt ((∏ i, (s' i).factorial : ℕ) : ℝ) : ℝ) : ℂ) else 0
  | 0, w, s', s => by
    rw [annihilationWord, Matrix.one_apply]
    have hiff : (s' = s) ↔ (∀ i : Fin m, s' i + (Sym.ofFn w).multiplicity i = s i) := by
      simp [FockConfigLe.ext_iff]
    by_cases h : s' = s
    · subst h; rw [ite_eq_left rfl, ite_eq_left (hiff.mp rfl)]
      rw [div_self (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr
        (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _))), Complex.ofReal_one]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  | L + 1, w, s', s => by
    rw [annihilationWord, Matrix.mul_apply]
    have hmult : ∀ i : Fin m, (Sym.ofFn w).multiplicity i =
        (if i = w 0 then 1 else 0) + (Sym.ofFn (Fin.tail w)).multiplicity i := fun i ↦ by
      have hw : w = Fin.cons (w 0) (Fin.tail w) := by ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
      conv_lhs => rw [hw, Sym.ofFn_cons, Sym.multiplicity_cons]
      split_ifs <;> omega
    by_cases hcond : ∀ i : Fin m, s' i + (Sym.ofFn w).multiplicity i = s i
    · rw [ite_eq_left hcond]
      let x₀ : FockConfigLe m N := FockConfigLe.mk' (fun i ↦ if i = w 0 then s' i + 1 else s' i)
        ((Finset.sum_le_sum fun i _ ↦ by
          have := hcond i; rw [hmult i] at this; split_ifs at this ⊢ <;> omega).trans s.sum_le)
      rw [Finset.sum_eq_single x₀]
      · have hx_cond : ∀ i : Fin m, x₀ i + (Sym.ofFn (Fin.tail w)).multiplicity i = s i :=
          fun i ↦ by
            have h1 := hcond i; rw [hmult i] at h1; simp only [x₀, FockConfigLe.mk'_apply]
            by_cases hi : i = w 0 <;> simp [hi] at h1 ⊢ <;> omega
        rw [annihilationOp_apply, ite_eq_left ⟨fun j hj ↦ by simp [x₀, hj], by simp [x₀]⟩,
          annihilationWord_apply m N L (Fin.tail w) x₀ s, ite_eq_left hx_cond]
        have hx₀_fac : ((∏ i, (x₀ i).factorial : ℕ) : ℝ) =
            ((s' (w 0) + 1 : ℕ) : ℝ) * ((∏ i, (s' i).factorial : ℕ) : ℝ) := by
          push_cast; simpa [x₀] using prod_factorial_update_succ (s' : Fin m → ℕ) (w 0)
        have hx₀_w0 : x₀ (w 0) = s' (w 0) + 1 := by simp [x₀]
        rw [hx₀_w0, ← Complex.ofReal_mul]; congr 1
        rw [hx₀_fac, Real.sqrt_mul (Nat.cast_nonneg _)]
        field_simp [(Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.succ_pos _)))]
      · intro x _ hx
        rw [annihilationOp_apply, ite_eq_right fun h ↦ hx (FockConfigLe.ext fun i ↦ by
          by_cases hi : i = w 0 <;> simp [x₀, hi, h.2, h.1]), zero_mul]
      · simp
    · rw [ite_eq_right hcond]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [annihilationOp_apply, annihilationWord_apply m N L (Fin.tail w) x s]
      split_ifs with h1 h2
      · exfalso; apply hcond; intro j
        have hm := hmult j; by_cases hj : j = w 0
        · subst hj; have h20 := h2 (w 0); have h12 := h1.2; simp only [↓reduceIte] at hm; omega
        · have h1j := h1.1 j hj; have h2j := h2 j; simp only [hj, ite_false, zero_add] at hm; omega
      · simp
      · simp
      · simp

private noncomputable def annihSym (m N L : ℕ) (t : Sym (Fin m) L) :
    Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ :=
  Matrix.of fun s' s : FockConfigLe m N ↦
    if ∀ i : Fin m, s' i + t.multiplicity i = s i then
      ((Real.sqrt ((∏ i, (s i).factorial : ℕ) : ℝ) /
        Real.sqrt ((∏ i, (s' i).factorial : ℕ) : ℝ) : ℝ) : ℂ) else 0

private lemma annihilationWord_eq_annihSym (m N L : ℕ) (w : Fin L → Fin m) :
    annihilationWord m N L w = annihSym m N L (Sym.ofFn w) := by
  ext s' s; rw [annihilationWord_apply, annihSym, Matrix.of_apply]

private noncomputable def lossDampDiag (m N : ℕ) (η : ℝ) :
    Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ :=
  Matrix.diagonal fun s ↦ ((Real.sqrt η ^ (∑ i, s i) : ℝ) : ℂ)

private lemma commute_lossDampDiag_fockLeUnitary (m N : ℕ) (η : ℝ)
    (U : Matrix (Fin m) (Fin m) ℂ) :
    Commute (lossDampDiag m N η) (fockLeUnitary m N U) := by
  ext s' s; rw [lossDampDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hsum : ∑ i, s' i = ∑ i, s i
  · rw [hsum, mul_comm]
  · simp [fockLeUnitary_apply_eq_zero_of_sum_ne m N U hsum]

private noncomputable def annihStepChannel (m N : ℕ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ :=
  ∑ i : Fin m, annihilationOp m N i * ρ * (annihilationOp m N i)ᴴ

private lemma annihStepChannel_conj_fockLeUnitary (m N : ℕ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    annihStepChannel m N (fockLeUnitary m N U * ρ * (fockLeUnitary m N U)ᴴ) =
      fockLeUnitary m N U * annihStepChannel m N ρ * (fockLeUnitary m N U)ᴴ := by
  have hunit : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hU
  have hterm : ∀ i : Fin m,
      annihilationOp m N i * (fockLeUnitary m N U * ρ * (fockLeUnitary m N U)ᴴ) *
          (annihilationOp m N i)ᴴ =
        (∑ j : Fin m, U i j • (fockLeUnitary m N U * annihilationOp m N j)) * ρ *
          (∑ k : Fin m, star (U i k) • ((annihilationOp m N k)ᴴ * (fockLeUnitary m N U)ᴴ)) :=
    fun i ↦ by
      have hconj := congrArg Matrix.conjTranspose (annihilationOp_mul_fockLeUnitary m N U i)
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul] at hconj
      simp only [← Matrix.mul_assoc]; rw [annihilationOp_mul_fockLeUnitary]
      simp only [Matrix.mul_assoc, ← hconj]
  rw [annihStepChannel]
  simp_rw [hterm, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hreord : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (U i j * star (U i k)) • (fockLeUnitary m N U * annihilationOp m N j * ρ *
        ((annihilationOp m N k)ᴴ * (fockLeUnitary m N U)ᴴ))) =
      ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin m,
        (star (U i k) * U i j) • (fockLeUnitary m N U * annihilationOp m N j * ρ *
          ((annihilationOp m N k)ᴴ * (fockLeUnitary m N U)ᴴ)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  have hcollapse : (∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin m,
      (star (U i k) * U i j) • (fockLeUnitary m N U * annihilationOp m N j * ρ *
        ((annihilationOp m N k)ᴴ * (fockLeUnitary m N U)ᴴ))) =
      ∑ j : Fin m, fockLeUnitary m N U * annihilationOp m N j * ρ *
        ((annihilationOp m N j)ᴴ * (fockLeUnitary m N U)ᴴ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    trans ∑ k : Fin m, (Uᴴ * U) k j • (fockLeUnitary m N U * annihilationOp m N j * ρ *
        ((annihilationOp m N k)ᴴ * (fockLeUnitary m N U)ᴴ))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_smul, Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
    · simp [hunit, Matrix.one_apply, eq_comm]
  rw [hreord, hcollapse, annihStepChannel, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.mul_assoc]

private lemma sum_annihilationWord_eq_iterate (m N : ℕ) :
    ∀ (L : ℕ) (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ),
      (∑ w : Fin L → Fin m, annihilationWord m N L w * ρ * (annihilationWord m N L w)ᴴ) =
        (annihStepChannel m N)^[L] ρ
  | 0, ρ => by simp [annihilationWord]
  | L + 1, ρ => by
    rw [Function.iterate_succ_apply']
    have heqv : (∑ w : Fin (L + 1) → Fin m,
        annihilationWord m N (L + 1) w * ρ * (annihilationWord m N (L + 1) w)ᴴ) =
        ∑ p : Fin m × (Fin L → Fin m), annihilationOp m N p.1 *
          (annihilationWord m N L p.2 * ρ * (annihilationWord m N L p.2)ᴴ) *
          (annihilationOp m N p.1)ᴴ := by
      refine Fintype.sum_equiv ⟨fun w ↦ (w 0, Fin.tail w), fun p ↦ Fin.cons p.1 p.2,
          fun w ↦ by ext k; exact Fin.cases rfl (fun _ ↦ rfl) k,
          fun p ↦ by ext <;> rfl⟩ _ _ fun w ↦ ?_
      simp [annihilationWord, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heqv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_annihilationWord_eq_iterate m N L ρ]

private lemma iterate_annihStepChannel_conj (m N : ℕ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (L : ℕ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    (annihStepChannel m N)^[L] (fockLeUnitary m N U * ρ * (fockLeUnitary m N U)ᴴ) =
      fockLeUnitary m N U * ((annihStepChannel m N)^[L] ρ) * (fockLeUnitary m N U)ᴴ := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      annihStepChannel_conj_fockLeUnitary m N hU]

private def fockOfSym {m N L : ℕ} (hL : L ≤ N) (t : Sym (Fin m) L) : FockConfigLe m N :=
  FockConfigLe.mk' t.multiplicity (by rw [Sym.sum_multiplicity]; exact hL)

private lemma sqrt_prod_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Real.sqrt ((∏ i ∈ s, f i : ℕ) : ℝ) = ∏ i ∈ s, Real.sqrt (f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Finset.prod_insert ha, ih]

private lemma nonuniformLossKraus_fockOfSym (m N L : ℕ) (hL : L ≤ N) (η : ℝ)
    (t : Sym (Fin m) L) :
    nonuniformLossKraus m N (fun _ ↦ η) (fockOfSym hL t) =
      ((Real.sqrt (1 - η) ^ L / Real.sqrt (t.multiplicityFactorial : ℝ) : ℝ) : ℂ) •
        (lossDampDiag m N η * annihSym m N L t) := by
  ext s' s; rw [nonuniformLossKraus_apply, Matrix.smul_apply, smul_eq_mul, lossDampDiag,
    Matrix.diagonal_mul, annihSym, Matrix.of_apply]
  have hiff : (∀ i, s' i + fockOfSym hL t i = s i) ↔ (∀ i, s' i + t.multiplicity i = s i) :=
    Iff.rfl
  by_cases h : ∀ i : Fin m, s' i + t.multiplicity i = s i
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hsub : ∀ i : Fin m, s i - t.multiplicity i = s' i := fun i ↦ by have := h i; omega
    have hch : (∏ i : Fin m, Real.sqrt (Nat.choose (s i) (t.multiplicity i) : ℝ)) =
        Real.sqrt ((∏ i, (s i).factorial : ℕ) : ℝ) /
          (Real.sqrt ((∏ i, (s' i).factorial : ℕ) : ℝ) *
            Real.sqrt (t.multiplicityFactorial : ℝ)) := by
      have hprod_ch : (∏ i : Fin m, (Nat.choose (s i) (t.multiplicity i) : ℝ)) *
          ((∏ i, (s' i).factorial : ℕ) : ℝ) * (t.multiplicityFactorial : ℝ) =
          ((∏ i, (s i).factorial : ℕ) : ℝ) := by
        rw [Sym.multiplicityFactorial_eq_prod_factorial t]; push_cast
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [← hsub i, mul_right_comm]
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by have := h i; omega)
      have hprod_nat : (∏ i : Fin m, (s i).choose (t.multiplicity i)) *
          (∏ i, (s' i).factorial) * t.multiplicityFactorial =
          ∏ i, (s i).factorial := by exact_mod_cast hprod_ch
      rw [← sqrt_prod_nat, ← hprod_nat, Nat.cast_mul, Nat.cast_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      field_simp [(Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr
          (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _))),
        (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr t.multiplicityFactorial_pos))]
    calc ∏ i : Fin m, Real.sqrt (Nat.choose (s i) (fockOfSym hL t i) : ℝ) *
          Real.sqrt η ^ s' i * Real.sqrt (1 - η) ^ fockOfSym hL t i
        = (∏ i : Fin m, Real.sqrt (Nat.choose (s i) (t.multiplicity i) : ℝ)) *
            (∏ i : Fin m, Real.sqrt η ^ s' i) *
            (∏ i : Fin m, Real.sqrt (1 - η) ^ t.multiplicity i) := by
            simp_rw [Finset.prod_mul_distrib]; rfl
      _ = (Real.sqrt ((∏ i, (s i).factorial : ℕ) : ℝ) /
            (Real.sqrt ((∏ i, (s' i).factorial : ℕ) : ℝ) *
              Real.sqrt (t.multiplicityFactorial : ℝ))) *
            Real.sqrt η ^ (∑ i, s' i) * Real.sqrt (1 - η) ^ (∑ i, t.multiplicity i) := by
            rw [hch, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      _ = Real.sqrt (1 - η) ^ L / Real.sqrt (t.multiplicityFactorial : ℝ) *
            (Real.sqrt η ^ (∑ i, s' i) * (Real.sqrt ((∏ i, (s i).factorial : ℕ) : ℝ) /
              Real.sqrt ((∏ i, (s' i).factorial : ℕ) : ℝ))) := by
            rw [Sym.sum_multiplicity t]; ring
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero, mul_zero]

private lemma sum_nonuniformLossKraus_sector_eq (m N : ℕ) (η : ℝ) (h1 : η ≤ 1)
    (L : ℕ) (hL : L ≤ N) (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    (∑ r ∈ Finset.univ.filter (fun r : FockConfigLe m N ↦ ∑ i, r i = L),
        nonuniformLossKraus m N (fun _ ↦ η) r * ρ *
          (nonuniformLossKraus m N (fun _ ↦ η) r)ᴴ) =
      (((1 - η) ^ L / (L.factorial : ℝ) : ℝ) : ℂ) •
        (lossDampDiag m N η *
          (∑ w : Fin L → Fin m, annihilationWord m N L w * ρ * (annihilationWord m N L w)ᴴ) *
          (lossDampDiag m N η)ᴴ) := by
  have hbij : (∑ r ∈ Finset.univ.filter (fun r : FockConfigLe m N ↦ ∑ i, r i = L),
      nonuniformLossKraus m N (fun _ ↦ η) r * ρ *
        (nonuniformLossKraus m N (fun _ ↦ η) r)ᴴ) =
      ∑ t : Sym (Fin m) L,
        nonuniformLossKraus m N (fun _ ↦ η) (fockOfSym hL t) * ρ *
          (nonuniformLossKraus m N (fun _ ↦ η) (fockOfSym hL t))ᴴ := by
    refine (Finset.sum_bij (fun t _ ↦ fockOfSym hL t)
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [fockOfSym] using Sym.sum_multiplicity t⟩)
      (fun t₁ _ t₂ _ heq ↦ Sym.ext_multiplicity fun i ↦
        congrArg (fun r : FockConfigLe m N ↦ r i) heq)
      (fun r hr ↦ by
        have hr_sum : ∑ i, r i = L := (Finset.mem_filter.mp hr).2
        refine ⟨⟨fockMultiset r, (card_fockMultiset r).trans hr_sum⟩, Finset.mem_univ _,
          FockConfigLe.ext fun i ↦ count_fockMultiset r i⟩)
      (fun _ _ ↦ rfl)).symm
  have hwords : (∑ w : Fin L → Fin m,
      annihilationWord m N L w * ρ * (annihilationWord m N L w)ᴴ) =
      ∑ t : Sym (Fin m) L, ((L.factorial / t.multiplicityFactorial : ℕ) : ℂ) •
        (annihSym m N L t * ρ * (annihSym m N L t)ᴴ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun w : Fin L → Fin m ↦ Sym.ofFn w) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hconst : (∑ w ∈ Finset.univ.filter (fun w : Fin L → Fin m ↦ Sym.ofFn w = t),
        annihilationWord m N L w * ρ * (annihilationWord m N L w)ᴴ) =
        ∑ _w ∈ Finset.univ.filter (fun w : Fin L → Fin m ↦ Sym.ofFn w = t),
          annihSym m N L t * ρ * (annihSym m N L t)ᴴ :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [annihilationWord_eq_annihSym, (Finset.mem_filter.mp hw).2]
    rw [hconst, Finset.sum_const, Sym.card_filter_sym_ofFn_eq, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hbij, hwords, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [nonuniformLossKraus_fockOfSym m N L hL η t]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, smul_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc]; congr 1
  have hreal : (Real.sqrt (1 - η) ^ L / Real.sqrt (t.multiplicityFactorial : ℝ)) *
      (Real.sqrt (1 - η) ^ L / Real.sqrt (t.multiplicityFactorial : ℝ)) =
      ((1 - η) ^ L / (L.factorial : ℝ)) *
        ((L.factorial / t.multiplicityFactorial : ℕ) : ℝ) := by
    have hdiv : ((L.factorial / t.multiplicityFactorial : ℕ) : ℝ) =
        (L.factorial : ℝ) / (t.multiplicityFactorial : ℝ) := by
      exact_mod_cast Nat.cast_div t.multiplicityFactorial_dvd_factorial
        (Nat.cast_ne_zero.mpr t.multiplicityFactorial_ne_zero)
    have hsq1 : Real.sqrt (1 - η) ^ L * Real.sqrt (1 - η) ^ L = (1 - η) ^ L := by
      rw [← mul_pow, Real.mul_self_sqrt (sub_nonneg.mpr h1)]
    have hsq2 : Real.sqrt (t.multiplicityFactorial : ℝ) *
        Real.sqrt (t.multiplicityFactorial : ℝ) = (t.multiplicityFactorial : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [hdiv, div_mul_div_comm, hsq1, hsq2]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)),
      (Nat.cast_ne_zero.mpr t.multiplicityFactorial_ne_zero)]
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at hC; exact hC

/-- **Uniform-loss commutation with multi-mode linear-optical Fock unitaries**:
for uniform transmissivity `η ∈ [0, 1]` and `U ∈ U(Fin m)`, `nonuniformLossChannel m N (fun _ ↦ η)`
commutes with conjugation by `fockLeUnitary m N U`. -/
theorem commute_uniformLoss_fockLeUnitary (m N : ℕ) (η : ℝ) (_h0 : 0 ≤ η) (h1 : η ≤ 1)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    nonuniformLossChannel m N (fun _ ↦ η)
        (fockLeUnitary m N U * ρ * (fockLeUnitary m N U)ᴴ) =
      fockLeUnitary m N U * nonuniformLossChannel m N (fun _ ↦ η) ρ *
        (fockLeUnitary m N U)ᴴ := by
  have hsplit : ∀ X : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ,
      nonuniformLossChannel m N (fun _ ↦ η) X =
        ∑ L ∈ Finset.range (N + 1),
          ∑ r ∈ Finset.univ.filter (fun r : FockConfigLe m N ↦ ∑ i, r i = L),
            nonuniformLossKraus m N (fun _ ↦ η) r * X *
              (nonuniformLossKraus m N (fun _ ↦ η) r)ᴴ := fun X ↦ by
    rw [nonuniformLossChannel_def]
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (N + 1))
      (g := fun r : FockConfigLe m N ↦ ∑ i, r i)
      (fun r _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le r.sum_le)) _).symm
  rw [hsplit, hsplit, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hL_le : L ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hL)
  rw [sum_nonuniformLossKraus_sector_eq m N η h1 L hL_le,
    sum_nonuniformLossKraus_sector_eq m N η h1 L hL_le,
    sum_annihilationWord_eq_iterate, sum_annihilationWord_eq_iterate,
    iterate_annihStepChannel_conj m N hU, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hD_comm := (commute_lossDampDiag_fockLeUnitary m N η U).eq
  have hD_conj : (lossDampDiag m N η)ᴴ = lossDampDiag m N η := by
    ext s' s
    rw [Matrix.conjTranspose_apply, lossDampDiag, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h : s = s'
    · subst h; simp [RCLike.star_def]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm), star_zero]
  rw [hD_conj]
  calc lossDampDiag m N η * (fockLeUnitary m N U * ((annihStepChannel m N)^[L] ρ) *
        (fockLeUnitary m N U)ᴴ) * lossDampDiag m N η
      = (lossDampDiag m N η * fockLeUnitary m N U) * ((annihStepChannel m N)^[L] ρ) *
          ((fockLeUnitary m N U)ᴴ * lossDampDiag m N η) := by simp only [Matrix.mul_assoc]
    _ = (fockLeUnitary m N U * lossDampDiag m N η) * ((annihStepChannel m N)^[L] ρ) *
          (lossDampDiag m N η * (fockLeUnitary m N U)ᴴ) := by
          have hDh := congrArg Matrix.conjTranspose hD_comm
          simp only [Matrix.conjTranspose_mul, hD_conj] at hDh; rw [hD_comm, ← hDh]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Embed a $2 \times 2$ matrix `B` on modes `(i, j)` into an $m \times m$ matrix acting as `1`
on all other modes. -/
def twoModeEmbed (m : ℕ) (i j : Fin m) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b ↦
    if a = i ∧ b = i then B 0 0 else if a = i ∧ b = j then B 0 1
    else if a = j ∧ b = i then B 1 0 else if a = j ∧ b = j then B 1 1
    else if a = b then 1 else 0

/-- Definitional expansion of `PaperLib.LinearOptics.twoModeEmbed`. -/
theorem twoModeEmbed_def (m : ℕ) (i j : Fin m) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoModeEmbed m i j B = Matrix.of fun a b ↦
      if a = i ∧ b = i then B 0 0 else if a = i ∧ b = j then B 0 1
      else if a = j ∧ b = i then B 1 0 else if a = j ∧ b = j then B 1 1
      else if a = b then 1 else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.LinearOptics.twoModeEmbed`. -/
@[simp, grind =]
theorem twoModeEmbed_apply (m : ℕ) (i j : Fin m) (B : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin m) :
    twoModeEmbed m i j B a b =
      if a = i ∧ b = i then B 0 0 else if a = i ∧ b = j then B 0 1
      else if a = j ∧ b = i then B 1 0 else if a = j ∧ b = j then B 1 1
      else if a = b then 1 else 0 := by rfl

/-- `twoModeEmbed` preserves the identity matrix. -/
@[simp]
theorem twoModeEmbed_one (m : ℕ) (i j : Fin m) : twoModeEmbed m i j 1 = 1 := by
  ext a b; simp only [twoModeEmbed_apply, Matrix.one_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all

/-- Multiplicativity of `PaperLib.LinearOptics.twoModeEmbed` when `i ≠ j`. -/
theorem twoModeEmbed_mul (m : ℕ) {i j : Fin m} (hij : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoModeEmbed m i j (A * B) = twoModeEmbed m i j A * twoModeEmbed m i j B := by
  ext a b
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hterm : ∀ x ∈ (Finset.univ.erase i).erase j,
      twoModeEmbed m i j A a x * twoModeEmbed m i j B x b = if a = x ∧ x = b then 1 else 0 := by
    intro x hx
    have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
    rw [twoModeEmbed_apply, twoModeEmbed_apply]
    simp only [hxi, hxj, and_false, ↓reduceIte]; split_ifs <;> simp_all
  have hrest : (∑ x ∈ (Finset.univ.erase i).erase j,
      twoModeEmbed m i j A a x * twoModeEmbed m i j B x b) =
      if a ≠ i ∧ a ≠ j ∧ a = b then 1 else 0 := by
    rw [Finset.sum_congr rfl hterm]
    by_cases ha : a ≠ i ∧ a ≠ j ∧ a = b
    · rw [ite_eq_left ha, Finset.sum_eq_single a]
      · simp [ha.2.2]
      · intro x _ hx; simp [Ne.symm hx]
      · intro hn; exact absurd (Finset.mem_erase.mpr ⟨ha.2.1,
          Finset.mem_erase.mpr ⟨ha.1, Finset.mem_univ _⟩⟩) hn
    · rw [ite_eq_right ha]; refine Finset.sum_eq_zero fun x hx ↦ ?_
      split_ifs with hax
      · exact absurd ⟨hax.1 ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,
          hax.1 ▸ (Finset.mem_erase.mp hx).1, hax.1.trans hax.2⟩ ha
      · rfl
  have hji : j ≠ i := hij.symm
  rw [hrest]
  simp only [twoModeEmbed_apply, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j
  all_goals try exact absurd (hai.symm.trans haj) hij
  all_goals try exact absurd (hbi.symm.trans hbj) hij
  all_goals
    simp only [ne_eq, hai, haj, hbi, hbj, hij, hji,
      show (i = b) = (b = i) from propext eq_comm, show (j = b) = (b = j) from propext eq_comm,
      and_self, and_false, and_true, true_and, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    ring

/-- Conjugate transposition commutes with `PaperLib.LinearOptics.twoModeEmbed`. -/
@[simp]
theorem twoModeEmbed_conjTranspose (m : ℕ) (i j : Fin m) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoModeEmbed m i j Bᴴ = (twoModeEmbed m i j B)ᴴ := by
  ext a b; rw [Matrix.conjTranspose_apply, twoModeEmbed_apply, twoModeEmbed_apply]
  by_cases hai : a = i <;> by_cases hbi : b = i <;> by_cases haj : a = j <;>
    by_cases hbj : b = j <;> simp_all [eq_comm]

/-- If `B ∈ U(2)` and `i ≠ j`, then `twoModeEmbed m i j B ∈ U(m)`. -/
theorem twoModeEmbed_mem_unitaryGroup (m : ℕ) {i j : Fin m} (hij : i ≠ j)
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    twoModeEmbed m i j B ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← twoModeEmbed_conjTranspose,
    ← twoModeEmbed_mul m hij, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hB,
    twoModeEmbed_one]

/-- Unitary embedding of a $2 \times 2$ unitary `B` on modes `(i, j)` into `U(Fin m)`. -/
def twoModeEmbedUnitary (m : ℕ) {i j : Fin m} (hij : i ≠ j)
    (B : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup (Fin m) ℂ :=
  ⟨twoModeEmbed m i j B, twoModeEmbed_mem_unitaryGroup m hij B.2⟩

/-- Underlying matrix of `PaperLib.LinearOptics.twoModeEmbedUnitary`. -/
@[simp, grind =]
theorem twoModeEmbedUnitary_coe (m : ℕ) {i j : Fin m} (hij : i ≠ j)
    (B : Matrix.unitaryGroup (Fin 2) ℂ) :
    (twoModeEmbedUnitary m hij B : Matrix (Fin m) (Fin m) ℂ) = twoModeEmbed m i j B := by rfl

/-- Uniform pure-loss channel commutes with any embedded two-mode unitary `twoModeEmbed`. -/
theorem commute_uniformLoss_twoModeEmbed (m N : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    {i j : Fin m} (hij : i ≠ j) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix (FockConfigLe m N) (FockConfigLe m N) ℂ) :
    nonuniformLossChannel m N (fun _ ↦ η)
        (fockLeUnitary m N (twoModeEmbed m i j B) * ρ *
          (fockLeUnitary m N (twoModeEmbed m i j B))ᴴ) =
      fockLeUnitary m N (twoModeEmbed m i j B) *
        nonuniformLossChannel m N (fun _ ↦ η) ρ *
        (fockLeUnitary m N (twoModeEmbed m i j B))ᴴ :=
  commute_uniformLoss_fockLeUnitary m N η h0 h1 (twoModeEmbed_mem_unitaryGroup m hij hB) ρ

end FockLeAndLossCommutation

/-! ### 2. Non-Degenerate Three-Mode, Two-Photon Witness -/

section ThreeModeWitness

private lemma permanent_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, huniv, Finset.sum_pair (by decide)]; simp [Fin.prod_univ_two]

/-- Concrete $m = 3, N = 2$ bosonic Fock witness: `Sym (Fin 3) 2` has cardinality `6`, the
balanced $50{:}50$ beam splitter embedded on modes `(0, 1)` lifts to a truncated Fock unitary
on `FockConfigLe 3 2` exhibiting Hong--Ou--Mandel interference (`0`, `1/2`, `1/2`, `0`), and
commutes with $50\%$ uniform pure loss on every density operator. -/
theorem witnessFockUnitaryLoss_threeMode_twoPhoton :
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 1 ∧ j = 1 then -(1 / Real.sqrt 2 : ℂ) else (1 / Real.sqrt 2 : ℂ)
    let U := twoModeEmbed 3 0 1 B
    let s110 : Sym (Fin 3) 2 := Sym.ofFn ![0, 1]
    let s200 : Sym (Fin 3) 2 := Sym.ofFn ![0, 0]
    let s020 : Sym (Fin 3) 2 := Sym.ofFn ![1, 1]
    let s002 : Sym (Fin 3) 2 := Sym.ofFn ![2, 2]
    Fintype.card (Sym (Fin 3) 2) = 6 ∧
      fockLeUnitary 3 2 U ∈ Matrix.unitaryGroup (FockConfigLe 3 2) ℂ ∧
      fockTransitionProb 3 2 U s110 s110 = 0 ∧
      fockTransitionProb 3 2 U s110 s200 = 1 / 2 ∧
      fockTransitionProb 3 2 U s110 s020 = 1 / 2 ∧
      fockTransitionProb 3 2 U s110 s002 = 0 ∧
      ∀ ρ : Matrix (FockConfigLe 3 2) (FockConfigLe 3 2) ℂ,
        nonuniformLossChannel 3 2 (fun _ ↦ (1 / 2 : ℝ))
            (fockLeUnitary 3 2 U * ρ * (fockLeUnitary 3 2 U)ᴴ) =
          fockLeUnitary 3 2 U * nonuniformLossChannel 3 2 (fun _ ↦ (1 / 2 : ℝ)) ρ *
            (fockLeUnitary 3 2 U)ᴴ := by
  intro B U s110 s200 s020 s002
  have hsq2 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hB00 : B 0 0 = (1 / Real.sqrt 2 : ℂ) := by simp [B]
  have hB01 : B 0 1 = (1 / Real.sqrt 2 : ℂ) := by simp [B]
  have hB10 : B 1 0 = (1 / Real.sqrt 2 : ℂ) := by simp [B]
  have hB11 : B 1 1 = -(1 / Real.sqrt 2 : ℂ) := by simp [B]
  have hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hB00, hB01, hB10, hB11, star_neg,
        star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, ↓reduceIte]
    · rw [show (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
          (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) =
          2 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) by ring, hsq2]; norm_num
    · rw [ite_eq_right (by decide)]; ring
    · rw [ite_eq_right (by decide)]; ring
    · rw [show (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
          -(1 / (Real.sqrt 2 : ℂ)) * -(1 / (Real.sqrt 2 : ℂ)) =
          2 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) by ring, hsq2]; norm_num
  have h01_ne : (0 : Fin 3) ≠ 1 := by decide
  have hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ := twoModeEmbed_mem_unitaryGroup 3 h01_ne hB
  have h110 : s110.multiplicityFactorial = 1 := by
    have hm0 : s110.multiplicity 0 = 1 := by rw [Sym.multiplicity_ofFn]; decide
    have hm1 : s110.multiplicity 1 = 1 := by rw [Sym.multiplicity_ofFn]; decide
    have hm2 : s110.multiplicity 2 = 0 := by rw [Sym.multiplicity_ofFn]; decide
    rw [s110.multiplicityFactorial_eq_prod_factorial, Fin.prod_univ_three, hm0, hm1, hm2]; rfl
  have h200 : s200.multiplicityFactorial = 2 := by
    have hm0 : s200.multiplicity 0 = 2 := by rw [Sym.multiplicity_ofFn]; decide
    have hm1 : s200.multiplicity 1 = 0 := by rw [Sym.multiplicity_ofFn]; decide
    have hm2 : s200.multiplicity 2 = 0 := by rw [Sym.multiplicity_ofFn]; decide
    rw [s200.multiplicityFactorial_eq_prod_factorial, Fin.prod_univ_three, hm0, hm1, hm2]; rfl
  have h020 : s020.multiplicityFactorial = 2 := by
    have hm0 : s020.multiplicity 0 = 0 := by rw [Sym.multiplicity_ofFn]; decide
    have hm1 : s020.multiplicity 1 = 2 := by rw [Sym.multiplicity_ofFn]; decide
    have hm2 : s020.multiplicity 2 = 0 := by rw [Sym.multiplicity_ofFn]; decide
    rw [s020.multiplicityFactorial_eq_prod_factorial, Fin.prod_univ_three, hm0, hm1, hm2]; rfl
  have h002 : s002.multiplicityFactorial = 2 := by
    have hm0 : s002.multiplicity 0 = 0 := by rw [Sym.multiplicity_ofFn]; decide
    have hm1 : s002.multiplicity 1 = 0 := by rw [Sym.multiplicity_ofFn]; decide
    have hm2 : s002.multiplicity 2 = 2 := by rw [Sym.multiplicity_ofFn]; decide
    rw [s002.multiplicityFactorial_eq_prod_factorial, Fin.prod_univ_three, hm0, hm1, hm2]; rfl
  have hperm : ∀ r c : Fin 2 → Fin 3, U.repeatedPermanent (Sym.ofFn r) (Sym.ofFn c) =
      U (r 0) (c 0) * U (r 1) (c 1) + U (r 1) (c 0) * U (r 0) (c 1) := fun r c ↦ by
    rw [Matrix.repeatedPermanent_ofFn, permanent_fin_two]; rfl
  have hU00 : U 0 0 = (1 / Real.sqrt 2 : ℂ) := by simp [U, B]
  have hU01 : U 0 1 = (1 / Real.sqrt 2 : ℂ) := by simp [U, B]
  have hU10 : U 1 0 = (1 / Real.sqrt 2 : ℂ) := by simp [U, B]
  have hU11 : U 1 1 = -(1 / Real.sqrt 2 : ℂ) := by simp [U, B]
  have hU20 : U 2 0 = 0 := by simp [U]
  have hU21 : U 2 1 = 0 := by simp [U]
  refine ⟨by decide, fockLeUnitary_mem_unitaryGroup 3 2 hU, ?_, ?_, ?_, ?_,
    commute_uniformLoss_twoModeEmbed 3 2 (1 / 2) (by norm_num) (by norm_num) h01_ne hB⟩
  · rw [fockTransitionProb_eq_normSq_repeatedPermanent, h110]
    simp only [s110, hperm, Matrix.cons_val_zero, Matrix.cons_val_one, hU00, hU01, hU10, hU11]
    norm_num
  · rw [fockTransitionProb_eq_normSq_repeatedPermanent, h110, h200]
    simp only [s110, s200, hperm, Matrix.cons_val_zero, Matrix.cons_val_one, hU00, hU01]
    rw [show (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
        (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) =
        2 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) by ring, hsq2, div_self (by norm_num),
      norm_one]; norm_num
  · rw [fockTransitionProb_eq_normSq_repeatedPermanent, h110, h020]
    simp only [s110, s020, hperm, Matrix.cons_val_zero, Matrix.cons_val_one, hU10, hU11]
    rw [show (1 / (Real.sqrt 2 : ℂ)) * -(1 / (Real.sqrt 2 : ℂ)) +
        (1 / (Real.sqrt 2 : ℂ)) * -(1 / (Real.sqrt 2 : ℂ)) =
        -(2 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) by ring, hsq2, div_self (by norm_num),
      norm_neg, norm_one]; norm_num
  · rw [fockTransitionProb_eq_normSq_repeatedPermanent, h110, h002]
    simp only [s110, s002, hperm, Matrix.cons_val_zero, Matrix.cons_val_one, hU20, hU21]; norm_num

end ThreeModeWitness

end PaperLib.LinearOptics
