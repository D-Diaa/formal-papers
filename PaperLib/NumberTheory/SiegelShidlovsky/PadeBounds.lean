module

public import PaperLib.NumberTheory.SiegelShidlovsky.DiffChain
public import PaperLib.NumberTheory.SiegelShidlovsky.PadeForms
public import PaperLib.NumberTheory.SiegelShidlovsky.SeriesBounds
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.NumberField.House

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Data.Nat.Choose.Bounds

/-!
# House and Analytic Bounds along Adjoint Differential Chains

This module provides the second half of the Diophantine approximation layer in Shidlovsky's proof
of the Siegel–Shidlovsky theorem:

1. `house_diffChain_eval_le`: integrality and house growth bounds for cleared evaluations
   $d_\alpha^{D_n} P_{k,j}(\alpha)$ along `diffChain`.
2. `norm_diffChain_eval_le`: analytic upper bounds for the iterated linear forms
   $R_k(\alpha) = \sum_j P_{k,j}(\alpha) M_j(\alpha)$ along `diffChain`.
-/

@[expose] public section

open Finset Matrix Polynomial PowerSeries
open scoped NumberField

namespace SiegelShidlovsky

/-! ### Polynomial House and Integrality Bounds along `diffChain` -/

/-- Sum of houses of the coefficients of a polynomial over `𝓞 K`. -/
private noncomputable def polyHouse {K : Type*} [Field K] [NumberField K]
    (P : Polynomial (𝓞 K)) : ℝ :=
  ∑ d ∈ Finset.range (P.natDegree + 1), NumberField.house (algebraMap (𝓞 K) K (P.coeff d))

private lemma polyHouse_nonneg {K : Type*} [Field K] [NumberField K]
    (P : Polynomial (𝓞 K)) : 0 ≤ polyHouse P :=
  Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _

private lemma polyHouse_zero {K : Type*} [Field K] [NumberField K] :
    polyHouse (0 : Polynomial (𝓞 K)) = 0 := by
  simp [polyHouse, NumberField.house]

private lemma polyHouse_eq_sum_of_natDegree_le {K : Type*} [Field K] [NumberField K]
    (P : Polynomial (𝓞 K)) {N : ℕ} (hN : P.natDegree ≤ N) :
    polyHouse P =
      ∑ d ∈ Finset.range (N + 1), NumberField.house (algebraMap (𝓞 K) K (P.coeff d)) := by
  unfold polyHouse
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hN 1)) fun d _ hd ↦ ?_
  have hgt : P.natDegree < d := by
    rw [Finset.mem_range] at hd
    omega
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, NumberField.house]

private lemma polyHouse_add_le {K : Type*} [Field K] [NumberField K]
    (P Q : Polynomial (𝓞 K)) : polyHouse (P + Q) ≤ polyHouse P + polyHouse Q := by
  rw [polyHouse_eq_sum_of_natDegree_le (P + Q) (Polynomial.natDegree_add_le P Q),
    polyHouse_eq_sum_of_natDegree_le P (le_max_left _ _),
    polyHouse_eq_sum_of_natDegree_le Q (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [Polynomial.coeff_add, map_add]
  exact NumberField.house_add_le _ _

private lemma polyHouse_sum_le {K : Type*} [Field K] [NumberField K]
    {ι : Type*} (s : Finset ι) (f : ι → Polynomial (𝓞 K)) :
    polyHouse (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyHouse (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyHouse_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyHouse_add_le _ _).trans (add_le_add le_rfl ih)

/-- Convolution sum inequality for nonnegative sequences on `Finset.range (N + 1)`. -/
private lemma sum_range_conv_mul_le (f₁ f₂ : ℕ → ℝ) (hf₁ : ∀ n, 0 ≤ f₁ n)
    (hf₂ : ∀ n, 0 ≤ f₂ n) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1), f₁ i * f₂ (k - i) ≤
      (∑ i ∈ Finset.range (N + 1), f₁ i) * (∑ j ∈ Finset.range (N + 1), f₂ j) := by
  rw [Finset.sum_mul_sum]
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N)
  have hfib :
      ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1), f₁ i * f₂ (k - i) =
        ∑ p ∈ S, f₁ p.1 * f₂ p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
      (t := Finset.range (N + 1))
      (fun p hp ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_nbij (fun i ↦ (i, k - i)) ?_ ?_ ?_ ?_
    · intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro i₁ _ i₂ _ h
      exact (Prod.mk.inj h).1
    · intro p hp
      have hp' : p ∈ S.filter (fun q ↦ q.1 + q.2 = k) := Finset.mem_coe.mp hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S] at hp'
      refine ⟨p.1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      ext
      · rfl
      · dsimp only; omega
    · intro _ _; rfl
  rw [hfib, ← Finset.sum_product']
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦
    mul_nonneg (hf₁ p.1) (hf₂ p.2)

private lemma polyHouse_mul_le {K : Type*} [Field K] [NumberField K]
    (P Q : Polynomial (𝓞 K)) : polyHouse (P * Q) ≤ polyHouse P * polyHouse Q := by
  let N := P.natDegree + Q.natDegree
  rw [polyHouse_eq_sum_of_natDegree_le (P * Q) Polynomial.natDegree_mul_le,
    polyHouse_eq_sum_of_natDegree_le P (Nat.le_add_right _ _),
    polyHouse_eq_sum_of_natDegree_le Q (Nat.le_add_left _ _)]
  calc ∑ k ∈ Finset.range (N + 1),
          NumberField.house (algebraMap (𝓞 K) K ((P * Q).coeff k))
    _ ≤ ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1),
          NumberField.house (algebraMap (𝓞 K) K (P.coeff i)) *
            NumberField.house (algebraMap (𝓞 K) K (Q.coeff (k - i))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ P.coeff a * Q.coeff b), map_sum]
        refine (NumberField.house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [map_mul]
        exact NumberField.house_mul_le _ _
    _ ≤ (∑ i ∈ Finset.range (N + 1), NumberField.house (algebraMap (𝓞 K) K (P.coeff i))) *
          (∑ j ∈ Finset.range (N + 1), NumberField.house (algebraMap (𝓞 K) K (Q.coeff j))) :=
        sum_range_conv_mul_le
          (fun i ↦ NumberField.house (algebraMap (𝓞 K) K (P.coeff i)))
          (fun j ↦ NumberField.house (algebraMap (𝓞 K) K (Q.coeff j)))
          (fun _ ↦ NumberField.house_nonneg _) (fun _ ↦ NumberField.house_nonneg _) N

private lemma polyHouse_derivative_le {K : Type*} [Field K] [NumberField K]
    (P : Polynomial (𝓞 K)) : polyHouse P.derivative ≤ (P.natDegree : ℝ) * polyHouse P := by
  rw [polyHouse_eq_sum_of_natDegree_le P.derivative
      ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _))]
  rw [Finset.sum_range_succ]
  have hlast : NumberField.house (algebraMap (𝓞 K) K (P.derivative.coeff P.natDegree)) = 0 := by
    rw [Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self P.natDegree), zero_mul, map_zero]
    simp [NumberField.house]
  rw [hlast, add_zero]
  calc ∑ d ∈ Finset.range P.natDegree,
          NumberField.house (algebraMap (𝓞 K) K (P.derivative.coeff d))
    _ ≤ ∑ d ∈ Finset.range P.natDegree,
          (P.natDegree : ℝ) * NumberField.house (algebraMap (𝓞 K) K (P.coeff (d + 1))) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [Polynomial.coeff_derivative, mul_comm, map_mul, ← Nat.cast_add_one, map_natCast,
          NumberField.house_nat_mul]
        refine mul_le_mul_of_nonneg_right ?_ (NumberField.house_nonneg _)
        rw [Finset.mem_range] at hd
        exact_mod_cast (by omega : d + 1 ≤ P.natDegree)
    _ = (P.natDegree : ℝ) *
          ∑ d ∈ Finset.range P.natDegree,
            NumberField.house (algebraMap (𝓞 K) K (P.coeff (d + 1))) := by
        rw [Finset.mul_sum]
    _ ≤ (P.natDegree : ℝ) * polyHouse P := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        unfold polyHouse
        rw [Finset.sum_range_succ']
        linarith [NumberField.house_nonneg (algebraMap (𝓞 K) K (P.coeff 0))]

/-- Integrality and house growth bounds for cleared evaluations $d_\alpha^{D_n} P_{k,j}(\alpha)$
along `diffChain`, for all $k \le \lfloor n / 2 \rfloor + c_{\text{extra}}$. -/
theorem house_diffChain_eval_le {m : ℕ}
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (T_O : Polynomial (𝓞 K)) (B_O : Matrix (Fin m) (Fin m) (Polynomial (𝓞 K)))
    {αK : K} {d_α : ℕ} (hdα_pos : 1 ≤ d_α) (hdα_int : IsIntegral ℤ ((d_α : K) * αK))
    (c_extra : ℕ) {δ : ℝ} (hδ : 0 < δ) {C_p : ℝ} (hCp : 1 ≤ C_p) :
    let d_sys : ℕ :=
      max T_O.natDegree (Finset.univ.sup fun p : Fin m × Fin m ↦ (B_O p.1 p.2).natDegree)
    ∃ C_H : ℝ, 1 ≤ C_H ∧ ∀ (n : ℕ) (P₀ : Fin m → Polynomial (𝓞 K)),
      2 ≤ n →
      (∀ j, (P₀ j).natDegree ≤ n) →
      (∀ j l, l ≤ n →
        NumberField.house (algebraMap (𝓞 K) K ((P₀ j).coeff l)) ≤
          C_p * ((n.factorial / l.factorial : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (δ * (n : ℝ)))) →
      let D_n : ℕ := n + (n / 2 + c_extra) * d_sys
      ∀ (k : ℕ) (j : Fin m), k ≤ n / 2 + c_extra →
        let val : K := (d_α : K) ^ D_n *
          ((diffChain T_O B_O P₀ k j).map (algebraMap (𝓞 K) K)).eval αK
        IsIntegral ℤ val ∧
          NumberField.house val ≤
            C_H ^ (n + 1) * ((n + 1 : ℝ) ^ ((3 / 2 + 2 * δ) * (n : ℝ))) := by
  dsimp only
  let d_sys : ℕ :=
    max T_O.natDegree (Finset.univ.sup fun p : Fin m × Fin m ↦ (B_O p.1 p.2).natDegree)
  have hT_deg : T_O.natDegree ≤ d_sys := le_max_left _ _
  have hB_deg : ∀ i j, (B_O i j).natDegree ≤ d_sys := fun i j ↦
    (Finset.le_sup (f := fun p : Fin m × Fin m ↦ (B_O p.1 p.2).natDegree)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  let M_sys : ℝ := max 1 (polyHouse T_O + ∑ p : Fin m × Fin m, polyHouse (B_O p.1 p.2))
  have hMsys_one : 1 ≤ M_sys := le_max_left _ _
  let C_deg : ℕ := 1 + (1 + c_extra) * d_sys
  have hCdeg_one : (1 : ℝ) ≤ (C_deg : ℝ) := by exact_mod_cast (by omega : 1 ≤ C_deg)
  let M_α : ℝ := max (d_α : ℝ) (NumberField.house ((d_α : K) * αK))
  have hMα_one : 1 ≤ M_α := le_trans (by exact_mod_cast hdα_pos) (le_max_left _ _)
  have hMα_nonneg : 0 ≤ M_α := le_trans zero_le_one hMα_one
  let C_H : ℝ :=
    M_α ^ C_deg * (M_sys * (C_deg : ℝ)) ^ (c_extra + 1) * C_p * (2 : ℝ) ^ (c_extra + 1)
  have hCH_one : 1 ≤ C_H := by
    have h1 : 1 ≤ M_α ^ C_deg := one_le_pow₀ hMα_one
    have h2 : 1 ≤ (M_sys * (C_deg : ℝ)) ^ (c_extra + 1) :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hMsys_one hCdeg_one)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_extra + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hCp) h3
  refine ⟨C_H, hCH_one, ?_⟩
  intro n P₀ hn2 hP₀_deg hP₀_house k j hk
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1_one : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
  let D_n : ℕ := n + (n / 2 + c_extra) * d_sys
  have hDn_le : D_n ≤ C_deg * (n + 1) := by
    dsimp only [D_n, C_deg]
    have hdiv : n / 2 ≤ n := Nat.div_le_self n 2
    have h1 : n / 2 + c_extra ≤ (1 + c_extra) * (n + 1) := by nlinarith
    nlinarith
  -- Step 1: Uniform bound on `polyHouse (P₀ i)`.
  let H₀ : ℝ := C_p * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ) + 1))
  have hH₀_nonneg : 0 ≤ H₀ := by positivity
  have hP₀_polyHouse : ∀ i : Fin m, polyHouse (P₀ i) ≤ H₀ := by
    intro i
    rw [polyHouse_eq_sum_of_natDegree_le (P₀ i) (hP₀_deg i)]
    calc ∑ l ∈ Finset.range (n + 1),
            NumberField.house (algebraMap (𝓞 K) K ((P₀ i).coeff l))
      _ ≤ ∑ l ∈ Finset.range (n + 1),
            C_p * ((n.factorial : ℝ)) * ((n + 1 : ℝ) ^ (δ * (n : ℝ))) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hln : l ≤ n := by rw [Finset.mem_range] at hl; omega
          refine (hP₀_house i l hln).trans ?_
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          exact_mod_cast Nat.div_le_self n.factorial l.factorial
      _ = (n + 1 : ℝ) * (C_p * (n.factorial : ℝ) * ((n + 1 : ℝ) ^ (δ * (n : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n + 1 : ℝ) * (C_p * ((n + 1 : ℝ) ^ n) * ((n + 1 : ℝ) ^ (δ * (n : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (factorial_le_succ_pow n) (by positivity))
              (by positivity))
            (by positivity)
      _ = H₀ := by
          have hpow : (n + 1 : ℝ) * ((n + 1 : ℝ) ^ n * (n + 1 : ℝ) ^ (δ * (n : ℝ))) =
              (n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ) + 1) := by
            rw [← Real.rpow_natCast (n + 1 : ℝ) n, ← Real.rpow_add (by positivity),
              mul_comm (n + 1 : ℝ), ← Real.rpow_add_one (by positivity)]
            congr 1
            ring
          calc (n + 1 : ℝ) * (C_p * (n + 1 : ℝ) ^ n * (n + 1 : ℝ) ^ (δ * (n : ℝ)))
            _ = C_p * ((n + 1 : ℝ) * ((n + 1 : ℝ) ^ n * (n + 1 : ℝ) ^ (δ * (n : ℝ)))) := by
                ring
            _ = H₀ := by rw [hpow]
  -- Step 2: Inductive bound on `polyHouse (diffChain T_O B_O P₀ r i)`.
  have hchain_house : ∀ r : ℕ, r ≤ n / 2 + c_extra → ∀ i : Fin m,
      polyHouse (diffChain T_O B_O P₀ r i) ≤
        (M_sys * (C_deg : ℝ) * (n + 1 : ℝ)) ^ r * H₀ := by
    intro r
    induction r with
    | zero =>
      intro _ i
      simpa using hP₀_polyHouse i
    | succ r ih =>
      intro hr i
      have hr_le : r ≤ n / 2 + c_extra := by omega
      have hdeg_r : (diffChain T_O B_O P₀ r i).natDegree ≤ D_n :=
        (diffChain_natDegree_le hT_deg hB_deg hP₀_deg r i).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right d_sys hr_le) n)
      have hB_sum_le :
          ∑ l : Fin m, polyHouse (B_O l i) ≤
            ∑ p : Fin m × Fin m, polyHouse (B_O p.1 p.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        exact Finset.single_le_sum (fun j' _ ↦ polyHouse_nonneg (B_O l j')) (Finset.mem_univ i)
      let H_r : ℝ := (M_sys * (C_deg : ℝ) * (n + 1 : ℝ)) ^ r * H₀
      have hHr_nonneg : 0 ≤ H_r := by positivity
      have h1 : polyHouse (T_O * (diffChain T_O B_O P₀ r i).derivative) ≤
          polyHouse T_O * ((C_deg : ℝ) * (n + 1 : ℝ)) * H_r := by
        calc polyHouse (T_O * (diffChain T_O B_O P₀ r i).derivative)
          _ ≤ polyHouse T_O * polyHouse (diffChain T_O B_O P₀ r i).derivative :=
              polyHouse_mul_le _ _
          _ ≤ polyHouse T_O *
                (((diffChain T_O B_O P₀ r i).natDegree : ℝ) *
                  polyHouse (diffChain T_O B_O P₀ r i)) :=
              mul_le_mul_of_nonneg_left (polyHouse_derivative_le _) (polyHouse_nonneg _)
          _ ≤ polyHouse T_O * (((C_deg : ℝ) * (n + 1 : ℝ)) * H_r) := by
              refine mul_le_mul_of_nonneg_left ?_ (polyHouse_nonneg _)
              refine mul_le_mul ?_ (ih hr_le i) (polyHouse_nonneg _) (by positivity)
              exact_mod_cast hdeg_r.trans hDn_le
          _ = polyHouse T_O * ((C_deg : ℝ) * (n + 1 : ℝ)) * H_r := by ring
      have h2 : polyHouse (∑ l : Fin m, diffChain T_O B_O P₀ r l * B_O l i) ≤
          (∑ p : Fin m × Fin m, polyHouse (B_O p.1 p.2)) *
            ((C_deg : ℝ) * (n + 1 : ℝ)) * H_r := by
        have hCdeg_n1 : (1 : ℝ) ≤ (C_deg : ℝ) * (n + 1 : ℝ) :=
          one_le_mul_of_one_le_of_one_le hCdeg_one hn1_one
        calc polyHouse (∑ l : Fin m, diffChain T_O B_O P₀ r l * B_O l i)
          _ ≤ ∑ l : Fin m, polyHouse (diffChain T_O B_O P₀ r l * B_O l i) :=
              polyHouse_sum_le _ _
          _ ≤ ∑ l : Fin m, H_r * polyHouse (B_O l i) := by
              refine Finset.sum_le_sum fun l _ ↦ (polyHouse_mul_le _ _).trans ?_
              exact mul_le_mul_of_nonneg_right (ih hr_le l) (polyHouse_nonneg _)
          _ = (∑ l : Fin m, polyHouse (B_O l i)) * H_r := by rw [← Finset.mul_sum, mul_comm]
          _ ≤ (∑ p : Fin m × Fin m, polyHouse (B_O p.1 p.2)) * H_r :=
              mul_le_mul_of_nonneg_right hB_sum_le hHr_nonneg
          _ ≤ (∑ p : Fin m × Fin m, polyHouse (B_O p.1 p.2)) *
                ((C_deg : ℝ) * (n + 1 : ℝ)) * H_r := by
              have hsum_nonneg : 0 ≤ ∑ p : Fin m × Fin m, polyHouse (B_O p.1 p.2) :=
                Finset.sum_nonneg fun _ _ ↦ polyHouse_nonneg _
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left hHr_nonneg hCdeg_n1) hsum_nonneg
      rw [diffChain_succ]
      calc polyHouse
              (T_O * (diffChain T_O B_O P₀ r i).derivative +
                ∑ l : Fin m, diffChain T_O B_O P₀ r l * B_O l i)
        _ ≤ polyHouse (T_O * (diffChain T_O B_O P₀ r i).derivative) +
              polyHouse (∑ l : Fin m, diffChain T_O B_O P₀ r l * B_O l i) :=
            polyHouse_add_le _ _
        _ ≤ (polyHouse T_O + ∑ p : Fin m × Fin m, polyHouse (B_O p.1 p.2)) *
              ((C_deg : ℝ) * (n + 1 : ℝ)) * H_r := by linarith
        _ ≤ M_sys * ((C_deg : ℝ) * (n + 1 : ℝ)) * H_r := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hHr_nonneg
        _ = (M_sys * (C_deg : ℝ) * (n + 1 : ℝ)) ^ (r + 1) * H₀ := by
            dsimp only [H_r]
            rw [pow_succ']
            ring
  -- Step 3: Cleared evaluation identity, integrality, and house bound.
  let P := diffChain T_O B_O P₀ k j
  have hP_deg : P.natDegree ≤ D_n :=
    (diffChain_natDegree_le hT_deg hB_deg hP₀_deg k j).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right d_sys hk) n)
  have hval_eq :
      (d_α : K) ^ D_n * (P.map (algebraMap (𝓞 K) K)).eval αK =
        ∑ l ∈ Finset.range (D_n + 1),
          algebraMap (𝓞 K) K (P.coeff l) *
            ((d_α : K) ^ (D_n - l) * ((d_α : K) * αK) ^ l) := by
    have hdeg_map : (P.map (algebraMap (𝓞 K) K)).natDegree ≤ D_n :=
      Polynomial.natDegree_map_le.trans hP_deg
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_map), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlD : l ≤ D_n := by rw [Finset.mem_range] at hl; omega
    rw [Polynomial.coeff_map, mul_pow]
    have hpow : (d_α : K) ^ D_n = (d_α : K) ^ (D_n - l) * (d_α : K) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hlD]
    rw [hpow]
    ring
  refine ⟨?_, ?_⟩
  · rw [hval_eq]
    refine IsIntegral.sum _ fun l _ ↦ ?_
    refine ((mem_integralClosure_iff ℤ K).mp (P.coeff l).2).mul ?_
    exact ((isIntegral_natCast _).pow _).mul (hdα_int.pow l)
  · have hhouse_val :
        NumberField.house ((d_α : K) ^ D_n * (P.map (algebraMap (𝓞 K) K)).eval αK) ≤
          M_α ^ D_n * polyHouse P := by
      rw [hval_eq, polyHouse_eq_sum_of_natDegree_le P hP_deg, Finset.mul_sum]
      refine (NumberField.house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
      have hlD : l ≤ D_n := by rw [Finset.mem_range] at hl; omega
      have hterm_house :
          NumberField.house ((d_α : K) ^ (D_n - l) * ((d_α : K) * αK) ^ l) ≤ M_α ^ D_n := by
        calc NumberField.house ((d_α : K) ^ (D_n - l) * ((d_α : K) * αK) ^ l)
          _ ≤ NumberField.house ((d_α : K) ^ (D_n - l)) *
                NumberField.house (((d_α : K) * αK) ^ l) := NumberField.house_mul_le _ _
          _ = (d_α : ℝ) ^ (D_n - l) * NumberField.house ((d_α : K) * αK) ^ l := by
              rw [NumberField.house_pow, NumberField.house_pow]
              have hd : NumberField.house (d_α : K) = (d_α : ℝ) := by
                have := NumberField.house_nat_mul (1 : K) d_α
                rw [mul_one] at this
                rw [this]
                simp [NumberField.house]
              rw [hd]
          _ ≤ M_α ^ (D_n - l) * M_α ^ l := by
              exact mul_le_mul
                (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_left _ _) _)
                (pow_le_pow_left₀ (NumberField.house_nonneg _) (le_max_right _ _) _)
                (pow_nonneg (NumberField.house_nonneg _) l) (pow_nonneg hMα_nonneg _)
          _ = M_α ^ D_n := by rw [← pow_add, Nat.sub_add_cancel hlD]
      refine (NumberField.house_mul_le _ _).trans ?_
      rw [mul_comm (M_α ^ D_n)]
      exact mul_le_mul_of_nonneg_left hterm_house (NumberField.house_nonneg _)
    -- Combine all bounds into `C_H ^ (n + 1) * (n + 1) ^ ((3/2 + 2 * δ) * n)`.
    have hMα_pow : M_α ^ D_n ≤ (M_α ^ C_deg) ^ (n + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hMα_one hDn_le
    have hk_le_prod : k ≤ (c_extra + 1) * (n + 1) := by
      have hdiv : n / 2 ≤ n := Nat.div_le_self n 2
      nlinarith
    have hMsys_pow :
        (M_sys * (C_deg : ℝ)) ^ k ≤ ((M_sys * (C_deg : ℝ)) ^ (c_extra + 1)) ^ (n + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hMsys_one hCdeg_one) hk_le_prod
    have hCp_pow : C_p ≤ C_p ^ (n + 1) := le_self_pow₀ hCp (by omega)
    have hn1_c :
        (n + 1 : ℝ) ^ ((c_extra : ℝ) + 1) ≤ ((2 : ℝ) ^ (c_extra + 1)) ^ (n + 1) := by
      have h2 : (n + 1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
      have hcast : (n + 1 : ℝ) ^ ((c_extra : ℝ) + 1) = (n + 1 : ℝ) ^ (c_extra + 1) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
      rw [hcast, ← pow_mul, mul_comm (c_extra + 1), pow_mul]
      exact pow_le_pow_left₀ (by positivity) h2 (c_extra + 1)
    have hk_real : (k : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) + (c_extra : ℝ) := by
      have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
        have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        linarith
      have hkr : (k : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + (c_extra : ℝ) := by exact_mod_cast hk
      linarith
    have hn1_k :
        (n + 1 : ℝ) ^ k * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ) + 1)) ≤
          ((2 : ℝ) ^ (c_extra + 1)) ^ (n + 1) *
            ((n + 1 : ℝ) ^ ((3 / 2 + 2 * δ) * (n : ℝ))) := by
      rw [← Real.rpow_natCast (n + 1 : ℝ) k, ← Real.rpow_add (by positivity)]
      have hexp : (k : ℝ) + ((1 + δ) * (n : ℝ) + 1) ≤
          ((c_extra : ℝ) + 1) + (3 / 2 + 2 * δ) * (n : ℝ) := by
        have hδn : 0 ≤ δ * (n : ℝ) := by positivity
        linarith
      calc (n + 1 : ℝ) ^ ((k : ℝ) + ((1 + δ) * (n : ℝ) + 1))
        _ ≤ (n + 1 : ℝ) ^ (((c_extra : ℝ) + 1) + (3 / 2 + 2 * δ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn1_one hexp
        _ = (n + 1 : ℝ) ^ ((c_extra : ℝ) + 1) *
              (n + 1 : ℝ) ^ ((3 / 2 + 2 * δ) * (n : ℝ)) :=
            Real.rpow_add (by positivity) _ _
        _ ≤ ((2 : ℝ) ^ (c_extra + 1)) ^ (n + 1) *
              (n + 1 : ℝ) ^ ((3 / 2 + 2 * δ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hn1_c (by positivity)
    calc NumberField.house ((d_α : K) ^ D_n * (P.map (algebraMap (𝓞 K) K)).eval αK)
      _ ≤ M_α ^ D_n * polyHouse P := hhouse_val
      _ ≤ M_α ^ D_n * ((M_sys * (C_deg : ℝ) * (n + 1 : ℝ)) ^ k * H₀) :=
          mul_le_mul_of_nonneg_left (hchain_house k hk j) (pow_nonneg hMα_nonneg _)
      _ = M_α ^ D_n * (M_sys * (C_deg : ℝ)) ^ k * C_p *
            ((n + 1 : ℝ) ^ k * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ) + 1))) := by
          dsimp only [H₀]
          rw [mul_pow]
          ring
      _ ≤ (M_α ^ C_deg) ^ (n + 1) * ((M_sys * (C_deg : ℝ)) ^ (c_extra + 1)) ^ (n + 1) *
            C_p ^ (n + 1) *
            (((2 : ℝ) ^ (c_extra + 1)) ^ (n + 1) *
              ((n + 1 : ℝ) ^ ((3 / 2 + 2 * δ) * (n : ℝ)))) := by
          refine mul_le_mul
            (mul_le_mul (mul_le_mul hMα_pow hMsys_pow (by positivity) (by positivity))
              hCp_pow (by positivity) (by positivity))
            hn1_k (by positivity) (by positivity)
      _ = C_H ^ (n + 1) * ((n + 1 : ℝ) ^ ((3 / 2 + 2 * δ) * (n : ℝ))) := by
          dsimp only [C_H]
          rw [mul_pow, mul_pow, mul_pow]
          ring

/-! ### Analytic Smallness Bounds along `diffChain` -/

/-- Weighted $R$-norm of a complex polynomial: $\sum_{d=0}^{\deg P} \|a_d\| R^d$. -/
private noncomputable def polyNormR (R : ℝ) (P : Polynomial ℂ) : ℝ :=
  ∑ d ∈ Finset.range (P.natDegree + 1), ‖P.coeff d‖ * R ^ d

private lemma polyNormR_nonneg {R : ℝ} (hR : 0 ≤ R) (P : Polynomial ℂ) :
    0 ≤ polyNormR R P :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma polyNormR_eq_sum_of_natDegree_le {R : ℝ} (P : Polynomial ℂ) {N : ℕ}
    (hN : P.natDegree ≤ N) :
    polyNormR R P = ∑ d ∈ Finset.range (N + 1), ‖P.coeff d‖ * R ^ d := by
  unfold polyNormR
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hN 1)) fun d _ hd ↦ ?_
  have hgt : P.natDegree < d := by rw [Finset.mem_range] at hd; omega
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma norm_eval_le_polyNormR {R : ℝ} (P : Polynomial ℂ) {z : ℂ}
    (hz : ‖z‖ ≤ R) : ‖P.eval z‖ ≤ polyNormR R P := by
  rw [Polynomial.eval_eq_sum_range, polyNormR]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz d) (norm_nonneg _)

private lemma polyNormR_mul_le {R : ℝ} (hR : 0 ≤ R) (P Q : Polynomial ℂ) :
    polyNormR R (P * Q) ≤ polyNormR R P * polyNormR R Q := by
  let N := P.natDegree + Q.natDegree
  rw [polyNormR_eq_sum_of_natDegree_le (P * Q) Polynomial.natDegree_mul_le,
    polyNormR_eq_sum_of_natDegree_le P (Nat.le_add_right _ _),
    polyNormR_eq_sum_of_natDegree_le Q (Nat.le_add_left _ _)]
  calc ∑ k ∈ Finset.range (N + 1), ‖(P * Q).coeff k‖ * R ^ k
    _ ≤ ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (k + 1),
          (‖P.coeff i‖ * R ^ i) * (‖Q.coeff (k - i)‖ * R ^ (k - i)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ P.coeff a * Q.coeff b)]
        calc ‖∑ i ∈ Finset.range (k + 1), P.coeff i * Q.coeff (k - i)‖ * R ^ k
          _ ≤ (∑ i ∈ Finset.range (k + 1), ‖P.coeff i * Q.coeff (k - i)‖) * R ^ k :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
          _ = ∑ i ∈ Finset.range (k + 1), ‖P.coeff i‖ * ‖Q.coeff (k - i)‖ * R ^ k := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul]
          _ = ∑ i ∈ Finset.range (k + 1),
                (‖P.coeff i‖ * R ^ i) * (‖Q.coeff (k - i)‖ * R ^ (k - i)) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hpow : R ^ k = R ^ i * R ^ (k - i) := by
                rw [← pow_add, Nat.add_sub_cancel' hik]
              rw [hpow]
              ring
    _ ≤ (∑ i ∈ Finset.range (N + 1), ‖P.coeff i‖ * R ^ i) *
          (∑ j ∈ Finset.range (N + 1), ‖Q.coeff j‖ * R ^ j) :=
        sum_range_conv_mul_le (fun i ↦ ‖P.coeff i‖ * R ^ i)
          (fun j ↦ ‖Q.coeff j‖ * R ^ j)
          (fun _ ↦ by positivity) (fun _ ↦ by positivity) N

private lemma polyNormR_derivative_le {R : ℝ} (hR : 1 ≤ R) (P : Polynomial ℂ) :
    polyNormR R P.derivative ≤ (P.natDegree : ℝ) * polyNormR R P := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  rw [polyNormR_eq_sum_of_natDegree_le P.derivative
      ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)),
    Finset.sum_range_succ]
  have hlast : ‖P.derivative.coeff P.natDegree‖ * R ^ P.natDegree = 0 := by
    rw [Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self P.natDegree), zero_mul, norm_zero,
      zero_mul]
  rw [hlast, add_zero]
  calc ∑ d ∈ Finset.range P.natDegree, ‖P.derivative.coeff d‖ * R ^ d
    _ ≤ ∑ d ∈ Finset.range P.natDegree,
          (P.natDegree : ℝ) * (‖P.coeff (d + 1)‖ * R ^ (d + 1)) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [Polynomial.coeff_derivative, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast]
        have hd_lt : d < P.natDegree := Finset.mem_range.mp hd
        have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hd_lt
        have hRd : R ^ d ≤ R ^ (d + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (pow_nonneg hR0 d) hR
        calc ‖P.coeff (d + 1)‖ * ((d + 1 : ℕ) : ℝ) * R ^ d
          _ = ((d + 1 : ℕ) : ℝ) * (‖P.coeff (d + 1)‖ * R ^ d) := by ring
          _ ≤ (P.natDegree : ℝ) * (‖P.coeff (d + 1)‖ * R ^ (d + 1)) :=
              mul_le_mul hd1_le (mul_le_mul_of_nonneg_left hRd (norm_nonneg _))
                (by positivity) (Nat.cast_nonneg _)
    _ = (P.natDegree : ℝ) *
          ∑ d ∈ Finset.range P.natDegree, ‖P.coeff (d + 1)‖ * R ^ (d + 1) := by
        rw [Finset.mul_sum]
    _ ≤ (P.natDegree : ℝ) * polyNormR R P := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        unfold polyNormR
        rw [Finset.sum_range_succ']
        have h0 : 0 ≤ ‖P.coeff 0‖ * R ^ 0 := by positivity
        linarith

/-- Iterated polynomial differential operator `(T · d/dz)^k (X^μ)`. -/
private noncomputable def Q_poly (T : Polynomial ℂ) : ℕ → ℕ → Polynomial ℂ
  | 0, μ => Polynomial.X ^ μ
  | k + 1, μ => T * (Q_poly T k μ).derivative

private lemma Q_poly_natDegree_le (T : Polynomial ℂ) (k μ : ℕ) :
    (Q_poly T k μ).natDegree ≤ μ + k * T.natDegree := by
  induction k with
  | zero => simp [Q_poly]
  | succ k ih =>
    simp only [Q_poly]
    calc (T * (Q_poly T k μ).derivative).natDegree
      _ ≤ T.natDegree + (Q_poly T k μ).derivative.natDegree := Polynomial.natDegree_mul_le
      _ ≤ T.natDegree + (Q_poly T k μ).natDegree :=
          Nat.add_le_add_left ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)) _
      _ ≤ T.natDegree + (μ + k * T.natDegree) := Nat.add_le_add_left ih _
      _ = μ + (k + 1) * T.natDegree := by ring

private lemma polyNormR_Q_poly_le {R : ℝ} (hR : 1 ≤ R) (T : Polynomial ℂ) (k μ : ℕ) :
    polyNormR R (Q_poly T k μ) ≤
      (polyNormR R T) ^ k * (((μ + k * T.natDegree : ℕ) : ℝ) ^ k) * R ^ μ := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hT0 : 0 ≤ polyNormR R T := polyNormR_nonneg hR0 T
  induction k with
  | zero =>
    simp only [Q_poly, pow_zero, one_mul]
    rw [polyNormR_eq_sum_of_natDegree_le (Polynomial.X ^ μ) (Polynomial.natDegree_X_pow_le μ)]
    rw [Finset.sum_eq_single μ]
    · simp
    · intro d _ hd; simp [Polynomial.coeff_X_pow, hd]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self μ)) h
  | succ k ih =>
    simp only [Q_poly]
    have hdeg :
        ((Q_poly T k μ).natDegree : ℝ) ≤ ((μ + (k + 1) * T.natDegree : ℕ) : ℝ) := by
      have h1 : (Q_poly T k μ).natDegree ≤ μ + k * T.natDegree := Q_poly_natDegree_le T k μ
      have h2 : μ + k * T.natDegree ≤ μ + (k + 1) * T.natDegree := by nlinarith
      exact_mod_cast h1.trans h2
    have hmono : (((μ + k * T.natDegree : ℕ) : ℝ) ^ k) ≤
        (((μ + (k + 1) * T.natDegree : ℕ) : ℝ) ^ k) := by
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k
      exact_mod_cast (by nlinarith : μ + k * T.natDegree ≤ μ + (k + 1) * T.natDegree)
    calc polyNormR R (T * (Q_poly T k μ).derivative)
      _ ≤ polyNormR R T * polyNormR R (Q_poly T k μ).derivative := polyNormR_mul_le hR0 _ _
      _ ≤ polyNormR R T * (((Q_poly T k μ).natDegree : ℝ) * polyNormR R (Q_poly T k μ)) :=
          mul_le_mul_of_nonneg_left (polyNormR_derivative_le hR _) hT0
      _ ≤ polyNormR R T *
            (((μ + (k + 1) * T.natDegree : ℕ) : ℝ) *
              ((polyNormR R T) ^ k *
                (((μ + (k + 1) * T.natDegree : ℕ) : ℝ) ^ k) * R ^ μ)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hdeg (ih.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmono (pow_nonneg hT0 k)) (pow_nonneg hR0 μ)))
              (polyNormR_nonneg hR0 _) (Nat.cast_nonneg _))
            hT0
      _ = (polyNormR R T) ^ (k + 1) *
            (((μ + (k + 1) * T.natDegree : ℕ) : ℝ) ^ (k + 1)) * R ^ μ := by
          rw [pow_succ', pow_succ']
          ring

/-- Coefficient growth bound for the initial Padé linear form power series
$S_0 = \sum_j P_{0,j} M_j$. -/
private lemma norm_pade_series_coeff_le {m : ℕ}
    (K : IntermediateField ℚ ℂ) [NumberField K]
    {aM : Fin m → ℕ → K} {δ C_p C_a : ℝ}
    (hδ : 0 < δ) (hCp : 1 ≤ C_p) (hCa_pos : 0 < C_a)
    (haM_C :
      ∀ (j : Fin m) (k : ℕ), ‖(aM j k : ℂ)‖ ≤ C_a * ((k + 1 : ℝ) ^ (δ * (k : ℝ))))
    {n : ℕ} {P₀ : Fin m → Polynomial (𝓞 K)}
    (hP₀_deg : ∀ j, (P₀ j).natDegree ≤ n)
    (hP₀_house : ∀ j l, l ≤ n →
      NumberField.house (algebraMap (𝓞 K) K ((P₀ j).coeff l)) ≤
        C_p * ((n.factorial / l.factorial : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (δ * (n : ℝ))))
    (μ : ℕ) :
    let toC : 𝓞 K →+* ℂ := algebraMap (𝓞 K) ℂ
    let M_ser : Fin m → PowerSeries ℂ :=
      fun j ↦ PowerSeries.mk fun r ↦ (aM j r : ℂ) / (r.factorial : ℂ)
    let S₀ : PowerSeries ℂ :=
      ∑ j : Fin m, (((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) * M_ser j
    ‖PowerSeries.coeff μ S₀‖ ≤
      ((m : ℝ) * C_p * C_a * Real.exp 1) * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) *
        (2 * Real.exp 1) ^ μ / ((μ + 1 : ℝ) ^ ((1 - δ) * (μ : ℝ))) := by
  dsimp only
  let toC : 𝓞 K →+* ℂ := algebraMap (𝓞 K) ℂ
  let M_ser : Fin m → PowerSeries ℂ :=
    fun j ↦ PowerSeries.mk fun r ↦ (aM j r : ℂ) / (r.factorial : ℂ)
  let S₀ : PowerSeries ℂ :=
    ∑ j : Fin m, (((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) * M_ser j
  let C_b : ℝ := (m : ℝ) * C_p * C_a * Real.exp 1
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hμ_nonneg : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
  have hb₀_sum :
      PowerSeries.coeff μ S₀ = ∑ j : Fin m, ∑ l ∈ Finset.range (min n μ + 1),
        toC ((P₀ j).coeff l) * ((aM j (μ - l) : ℂ) / ((μ - l).factorial : ℂ)) := by
    simp only [S₀, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.coeff b (M_ser j))]
    simp only [Polynomial.coeff_coe, Polynomial.coeff_map, M_ser, PowerSeries.coeff_mk]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (min_le_right n μ) 1)) ?_
    intro l hl hnot
    have hgt : n < l := by
      rw [Finset.mem_range] at hl hnot
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP₀_deg j) hgt),
      map_zero, zero_mul]
  have hterm_le : ∀ (j : Fin m) (l : ℕ), l ∈ Finset.range (min n μ + 1) →
      ‖toC ((P₀ j).coeff l) * ((aM j (μ - l) : ℂ) / ((μ - l).factorial : ℂ))‖ ≤
        C_p * C_a * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) *
          ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) / (μ.factorial : ℝ) * (μ.choose l : ℝ) := by
    intro j l hl
    have hln : l ≤ n := by rw [Finset.mem_range] at hl; omega
    have hlμ : l ≤ μ := by rw [Finset.mem_range] at hl; omega
    have hP_norm : ‖toC ((P₀ j).coeff l)‖ ≤
        C_p * ((n.factorial / l.factorial : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (δ * (n : ℝ))) := by
      have h1 : ‖toC ((P₀ j).coeff l)‖ ≤
          NumberField.house (algebraMap (𝓞 K) K ((P₀ j).coeff l)) :=
        NumberField.norm_embedding_le_house (algebraMap (𝓞 K) K ((P₀ j).coeff l))
          (algebraMap K ℂ)
      exact h1.trans (hP₀_house j l hln)
    have ha_norm : ‖(aM j (μ - l) : ℂ)‖ ≤ C_a * ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) := by
      refine (haM_C j (μ - l)).trans (mul_le_mul_of_nonneg_left ?_ hCa_pos.le)
      have hsub : ((μ - l : ℕ) : ℝ) ≤ (μ : ℝ) := Nat.cast_le.mpr (Nat.sub_le μ l)
      calc (((μ - l : ℕ) : ℝ) + 1) ^ (δ * ((μ - l : ℕ) : ℝ))
        _ ≤ ((μ : ℝ) + 1) ^ (δ * ((μ - l : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ ≤ ((μ : ℝ) + 1) ^ (δ * (μ : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              (mul_le_mul_of_nonneg_left hsub hδ.le)
    have hfac_eq := nat_factorial_div_mul_inv_eq (F := ℝ) hln hlμ
    have hnfac : (n.factorial : ℝ) ≤ (n + 1 : ℝ) ^ n := factorial_le_succ_pow n
    rw [norm_mul, norm_div, Complex.norm_natCast]
    calc ‖toC ((P₀ j).coeff l)‖ * (‖(aM j (μ - l) : ℂ)‖ / ((μ - l).factorial : ℝ))
      _ ≤ (C_p * ((n.factorial / l.factorial : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (δ * (n : ℝ)))) *
            (C_a * ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) / ((μ - l).factorial : ℝ)) := by
          refine mul_le_mul hP_norm
            (div_le_div_of_nonneg_right ha_norm (Nat.cast_nonneg _))
            (by positivity) (by positivity)
      _ = C_p * C_a * ((n + 1 : ℝ) ^ (δ * (n : ℝ))) * ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) *
            (((n.factorial / l.factorial : ℕ) : ℝ) / ((μ - l).factorial : ℝ)) := by ring
      _ = C_p * C_a * ((n + 1 : ℝ) ^ (δ * (n : ℝ))) * ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) *
            (((n.factorial : ℝ) / (μ.factorial : ℝ)) * (μ.choose l : ℝ)) := by rw [hfac_eq]
      _ ≤ C_p * C_a * ((n + 1 : ℝ) ^ (δ * (n : ℝ))) * ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) *
            ((((n + 1 : ℝ) ^ n) / (μ.factorial : ℝ)) * (μ.choose l : ℝ)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hnfac (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            (by positivity)
      _ = C_p * C_a * (((n + 1 : ℝ) ^ n) * ((n + 1 : ℝ) ^ (δ * (n : ℝ)))) *
            ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) / (μ.factorial : ℝ) * (μ.choose l : ℝ) := by
          ring
      _ = C_p * C_a * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) *
            ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) / (μ.factorial : ℝ) * (μ.choose l : ℝ) := by
          have hexp :
              ((n + 1 : ℝ) ^ n) * ((n + 1 : ℝ) ^ (δ * (n : ℝ))) =
                (n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ)) := by
            rw [← Real.rpow_natCast (n + 1 : ℝ) n, ← Real.rpow_add (by positivity)]
            congr 1; ring
          rw [hexp]
  have hchoose_sum :
      ∑ l ∈ Finset.range (min n μ + 1), (μ.choose l : ℝ) ≤ (2 : ℝ) ^ μ := by
    calc ∑ l ∈ Finset.range (min n μ + 1), (μ.choose l : ℝ)
      _ ≤ ∑ l ∈ Finset.range (μ + 1), (μ.choose l : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.add_le_add_right (min_le_right n μ) 1))
            (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ μ := by exact_mod_cast Nat.sum_range_choose μ
  have hinv_fac :
      (1 : ℝ) / (μ.factorial : ℝ) ≤
        Real.exp 1 * (Real.exp 1) ^ μ / ((μ + 1 : ℝ) ^ μ) := by
    have hst := pow_succ_le_exp_mul_factorial μ
    have hexp_eq : Real.exp ((μ : ℝ) + 1) = Real.exp 1 * (Real.exp 1) ^ μ := by
      rw [Real.exp_add, ← mul_one (μ : ℝ), Real.exp_nat_mul, mul_comm]
    rw [hexp_eq] at hst
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos μ)) (by positivity)]
    linarith
  rw [hb₀_sum]
  calc ‖∑ j : Fin m, ∑ l ∈ Finset.range (min n μ + 1),
          toC ((P₀ j).coeff l) * ((aM j (μ - l) : ℂ) / ((μ - l).factorial : ℂ))‖
    _ ≤ ∑ j : Fin m, ∑ l ∈ Finset.range (min n μ + 1),
          ‖toC ((P₀ j).coeff l) * ((aM j (μ - l) : ℂ) / ((μ - l).factorial : ℂ))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _j : Fin m, ∑ l ∈ Finset.range (min n μ + 1),
          C_p * C_a * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) *
            ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) / (μ.factorial : ℝ) * (μ.choose l : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l hl ↦ hterm_le j l hl
    _ = (m : ℝ) * (C_p * C_a * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) *
          ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) / (μ.factorial : ℝ)) *
          ∑ l ∈ Finset.range (min n μ + 1), (μ.choose l : ℝ) := by
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ ≤ (m : ℝ) * (C_p * C_a * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) *
          ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) * (1 / (μ.factorial : ℝ))) * (2 : ℝ) ^ μ := by
        rw [mul_one_div]
        exact mul_le_mul_of_nonneg_left hchoose_sum (by positivity)
    _ ≤ (m : ℝ) * (C_p * C_a * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) *
          ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) *
          (Real.exp 1 * (Real.exp 1) ^ μ / ((μ + 1 : ℝ) ^ μ))) * (2 : ℝ) ^ μ := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_fac (by positivity)) (Nat.cast_nonneg _))
          (by positivity)
    _ = C_b * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) *
          (2 * Real.exp 1) ^ μ / ((μ + 1 : ℝ) ^ ((1 - δ) * (μ : ℝ))) := by
        have hdiv_pow :
            ((μ + 1 : ℝ) ^ (δ * (μ : ℝ))) / ((μ + 1 : ℝ) ^ μ) =
              1 / ((μ + 1 : ℝ) ^ ((1 - δ) * (μ : ℝ))) := by
          rw [div_eq_div_iff (by positivity) (by positivity), one_mul,
            ← Real.rpow_natCast (μ + 1 : ℝ) μ, ← Real.rpow_add (by positivity)]
          congr 1; ring
        rw [mul_pow]
        calc (m : ℝ) * (C_p * C_a * (n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ)) *
                (μ + 1 : ℝ) ^ (δ * (μ : ℝ)) *
                (Real.exp 1 * Real.exp 1 ^ μ / (μ + 1 : ℝ) ^ μ)) * (2 : ℝ) ^ μ
          _ = C_b * (n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ)) *
                ((2 : ℝ) ^ μ * Real.exp 1 ^ μ) *
                ((μ + 1 : ℝ) ^ (δ * (μ : ℝ)) / (μ + 1 : ℝ) ^ μ) := by
              dsimp only [C_b]; ring
          _ = C_b * (n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ)) *
                ((2 : ℝ) ^ μ * Real.exp 1 ^ μ) /
                ((μ + 1 : ℝ) ^ ((1 - δ) * (μ : ℝ))) := by
              rw [hdiv_pow, mul_one_div]

/-- Termwise power-series differentiation identity for iterated Padé linear forms along
`diffChain`: $R_r(z) = \sum_{\mu=0}^\infty b_{0,\mu} Q_{r,\mu}(z)$ for all $r \in \mathbb{N}$
and $z \in \mathbb{C}$. -/
private lemma hasSum_diffChain_Q_poly {m : ℕ}
    (K : IntermediateField ℚ ℂ)
    (T_O : Polynomial (𝓞 K)) (B_O : Matrix (Fin m) (Fin m) (Polynomial (𝓞 K)))
    {M : Fin m → ℂ → ℂ} {aM : Fin m → ℕ → K}
    (hsum : ∀ j z, HasSum (fun k : ℕ ↦ (aM j k : ℂ) / (k.factorial : ℂ) * z ^ k) (M j z))
    (hM_diff : ∀ j, Differentiable ℂ (M j))
    (hM_ode : ∀ j z, (T_O.map (algebraMap (𝓞 K) ℂ)).eval z * deriv (M j) z =
      ∑ k : Fin m, ((B_O j k).map (algebraMap (𝓞 K) ℂ)).eval z * M k z)
    {P₀ : Fin m → Polynomial (𝓞 K)} {δ C_pre : ℝ}
    (h1mδ_pos : 0 < 1 - δ) (hCpre : 0 ≤ C_pre)
    (hb₀_bound : ∀ μ : ℕ,
      let toC : 𝓞 K →+* ℂ := algebraMap (𝓞 K) ℂ
      let M_ser : Fin m → PowerSeries ℂ :=
        fun j ↦ PowerSeries.mk fun r ↦ (aM j r : ℂ) / (r.factorial : ℂ)
      ‖PowerSeries.coeff μ
          (∑ j : Fin m, (((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) * M_ser j)‖ ≤
        C_pre * (2 * Real.exp 1) ^ μ / ((μ + 1 : ℝ) ^ ((1 - δ) * (μ : ℝ)))) :
    let toC : 𝓞 K →+* ℂ := algebraMap (𝓞 K) ℂ
    let T_C : Polynomial ℂ := T_O.map toC
    let M_ser : Fin m → PowerSeries ℂ :=
      fun j ↦ PowerSeries.mk fun r ↦ (aM j r : ℂ) / (r.factorial : ℂ)
    let b₀ : ℕ → ℂ := fun μ ↦ PowerSeries.coeff μ
      (∑ j : Fin m, (((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) * M_ser j)
    ∀ (r : ℕ) (z : ℂ),
      HasSum (fun μ : ℕ ↦ b₀ μ * (Q_poly T_C r μ).eval z)
        (∑ j : Fin m, ((diffChain T_O B_O P₀ r j).map toC).eval z * M j z) := by
  dsimp only
  let toC : 𝓞 K →+* ℂ := algebraMap (𝓞 K) ℂ
  let T_C : Polynomial ℂ := T_O.map toC
  let d_T : ℕ := T_C.natDegree
  let M_ser : Fin m → PowerSeries ℂ :=
    fun j ↦ PowerSeries.mk fun r ↦ (aM j r : ℂ) / (r.factorial : ℂ)
  let S₀ : PowerSeries ℂ :=
    ∑ j : Fin m, (((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) * M_ser j
  let b₀ : ℕ → ℂ := fun μ ↦ PowerSeries.coeff μ S₀
  let R_func : ℕ → ℂ → ℂ := fun r z ↦
    ∑ j : Fin m, ((diffChain T_O B_O P₀ r j).map toC).eval z * M j z
  have hR_rec : ∀ r z, R_func (r + 1) z = T_C.eval z * deriv (R_func r) z := by
    intro r z
    have hderiv : HasDerivAt (R_func r)
        (∑ j : Fin m,
          (((diffChain T_O B_O P₀ r j).map toC).derivative.eval z * M j z +
            ((diffChain T_O B_O P₀ r j).map toC).eval z * deriv (M j) z)) z := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      exact (Polynomial.hasDerivAt _ z).mul (hM_diff j z).hasDerivAt
    rw [hderiv.deriv, Finset.mul_sum]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hsecond :
        ∑ j : Fin m,
            T_C.eval z * (((diffChain T_O B_O P₀ r j).map toC).eval z * deriv (M j) z) =
          ∑ i : Fin m,
            (∑ j : Fin m, ((diffChain T_O B_O P₀ r j).map toC).eval z *
              ((B_O j i).map toC).eval z) * M i z := by
      calc ∑ j : Fin m, T_C.eval z *
              (((diffChain T_O B_O P₀ r j).map toC).eval z * deriv (M j) z)
        _ = ∑ j : Fin m, ((diffChain T_O B_O P₀ r j).map toC).eval z *
              (T_C.eval z * deriv (M j) z) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin m, ((diffChain T_O B_O P₀ r j).map toC).eval z *
              (∑ i : Fin m, ((B_O j i).map toC).eval z * M i z) := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hM_ode j z]
        _ = ∑ j : Fin m, ∑ i : Fin m,
              ((diffChain T_O B_O P₀ r j).map toC).eval z *
                ((B_O j i).map toC).eval z * M i z := by
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin m,
              (∑ j : Fin m, ((diffChain T_O B_O P₀ r j).map toC).eval z *
                ((B_O j i).map toC).eval z) * M i z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
    rw [hsecond, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diffChain_succ, Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map,
      Polynomial.map_sum]
    have hev_sum :
        ((∑ j : Fin m, (diffChain T_O B_O P₀ r j * B_O j i).map toC).eval z) =
          ∑ j : Fin m, ((diffChain T_O B_O P₀ r j).map toC).eval z *
            ((B_O j i).map toC).eval z := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        simp [Polynomial.map_mul]
    rw [Polynomial.eval_add, Polynomial.eval_mul, hev_sum, add_mul]
    congr 1
    ring
  intro r
  induction r with
  | zero =>
    intro z
    have hhs := hasSum_sum (s := Finset.univ) fun (j : Fin m) (_ : j ∈ Finset.univ) ↦
      hasSum_poly_mul_powerSeries ((P₀ j).map toC) (M_ser j) (by simpa [M_ser] using hsum j z)
    simpa only [R_func, diffChain_zero, Q_poly, Polynomial.eval_pow, Polynomial.eval_X,
      b₀, S₀, map_sum, Finset.sum_mul] using hhs
  | succ r ih =>
    intro z
    let R_z : ℝ := max 1 (‖z‖ + 1)
    have hRz_one : 1 ≤ R_z := le_max_left _ _
    have hRz_pos : 0 < R_z := lt_of_lt_of_le zero_lt_one hRz_one
    have hT_Rz_nonneg : 0 ≤ polyNormR R_z T_C := polyNormR_nonneg hRz_pos.le T_C
    have hz_mem : z ∈ Metric.ball (0 : ℂ) R_z := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le (lt_add_one ‖z‖) (le_max_right _ _)
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_z := by
      rw [Metric.mem_ball, dist_self]
      exact hRz_pos
    let K_const : ℝ :=
      C_pre * (polyNormR R_z T_C) ^ r * ((((r * d_T + 1 : ℕ) : ℝ) * 2) ^ (r + 1))
    let B_z : ℝ := 2 * Real.exp 1 * R_z * (2 : ℝ) ^ (r + 1)
    let u : ℕ → ℝ :=
      fun μ ↦ K_const * (B_z ^ μ / ((μ + 1 : ℝ) ^ ((1 - δ) * (μ : ℝ))))
    have hu_summable : Summable u :=
      (summable_pow_div_succ_rpow (by positivity) h1mδ_pos).mul_left K_const
    have hderiv_bound : ∀ (μ : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R_z →
        ‖b₀ μ * (Q_poly T_C r μ).derivative.eval w‖ ≤ u μ := by
      intro μ w hw
      have hw_le : ‖w‖ ≤ R_z := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact hw.le
      have hdeg_le : ((μ + r * d_T : ℕ) : ℝ) ≤
          ((r * d_T + 1 : ℕ) : ℝ) * 2 * (2 : ℝ) ^ μ := by
        have h1 : μ + r * d_T ≤ (r * d_T + 1) * (μ + 1) := by
          have hmul : (r * d_T + 1) * (μ + 1) = r * d_T * μ + r * d_T + μ + 1 := by ring
          omega
        have h2 : μ + 1 ≤ 2 ^ (μ + 1) := (Nat.lt_two_pow_self (n := μ + 1)).le
        have h3 : μ + r * d_T ≤ (r * d_T + 1) * (2 * 2 ^ μ) := by
          calc μ + r * d_T ≤ (r * d_T + 1) * (μ + 1) := h1
            _ ≤ (r * d_T + 1) * 2 ^ (μ + 1) := Nat.mul_le_mul_left _ h2
            _ = (r * d_T + 1) * (2 * 2 ^ μ) := by rw [pow_succ']
        have h3r : ((μ + r * d_T : ℕ) : ℝ) ≤
            ((r * d_T + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ μ) := by exact_mod_cast h3
        linarith
      have hQderiv : ‖(Q_poly T_C r μ).derivative.eval w‖ ≤
          (polyNormR R_z T_C) ^ r *
            ((((r * d_T + 1 : ℕ) : ℝ) * 2) ^ (r + 1)) *
            ((2 : ℝ) ^ (r + 1)) ^ μ * R_z ^ μ := by
        calc ‖(Q_poly T_C r μ).derivative.eval w‖
          _ ≤ polyNormR R_z (Q_poly T_C r μ).derivative :=
              norm_eval_le_polyNormR _ hw_le
          _ ≤ ((Q_poly T_C r μ).natDegree : ℝ) * polyNormR R_z (Q_poly T_C r μ) :=
              polyNormR_derivative_le hRz_one _
          _ ≤ ((μ + r * d_T : ℕ) : ℝ) *
                ((polyNormR R_z T_C) ^ r * (((μ + r * d_T : ℕ) : ℝ) ^ r) * R_z ^ μ) := by
              refine mul_le_mul (by exact_mod_cast Q_poly_natDegree_le T_C r μ)
                (polyNormR_Q_poly_le hRz_one T_C r μ)
                (polyNormR_nonneg hRz_pos.le _) (Nat.cast_nonneg _)
          _ = (polyNormR R_z T_C) ^ r * (((μ + r * d_T : ℕ) : ℝ) ^ (r + 1)) * R_z ^ μ := by
              rw [pow_succ']; ring
          _ ≤ (polyNormR R_z T_C) ^ r *
                ((((r * d_T + 1 : ℕ) : ℝ) * 2 * (2 : ℝ) ^ μ) ^ (r + 1)) * R_z ^ μ := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg_le (r + 1))
                  (pow_nonneg hT_Rz_nonneg r))
                (pow_nonneg hRz_pos.le μ)
          _ = (polyNormR R_z T_C) ^ r *
                ((((r * d_T + 1 : ℕ) : ℝ) * 2) ^ (r + 1)) *
                ((2 : ℝ) ^ (r + 1)) ^ μ * R_z ^ μ := by
              rw [mul_pow, ← pow_mul, mul_comm μ (r + 1), pow_mul]
              ring
      rw [norm_mul]
      calc ‖b₀ μ‖ * ‖(Q_poly T_C r μ).derivative.eval w‖
        _ ≤ (C_pre * (2 * Real.exp 1) ^ μ / ((μ + 1 : ℝ) ^ ((1 - δ) * (μ : ℝ)))) *
              ((polyNormR R_z T_C) ^ r *
                ((((r * d_T + 1 : ℕ) : ℝ) * 2) ^ (r + 1)) *
                ((2 : ℝ) ^ (r + 1)) ^ μ * R_z ^ μ) :=
            mul_le_mul (hb₀_bound μ) hQderiv (norm_nonneg _) (by positivity)
        _ = u μ := by
            have hBz_pow :
                B_z ^ μ = (2 * Real.exp 1) ^ μ * R_z ^ μ * ((2 : ℝ) ^ (r + 1)) ^ μ := by
              dsimp only [B_z]
              rw [mul_pow, mul_pow]
            dsimp only [u, K_const]
            rw [hBz_pow]
            ring
    have hderiv_tsum := hasDerivAt_tsum_of_isPreconnected hu_summable Metric.isOpen_ball
      (convex_ball (0 : ℂ) R_z).isPreconnected
      (fun μ w _ ↦ (Polynomial.hasDerivAt (Q_poly T_C r μ) w).const_mul (b₀ μ))
      hderiv_bound h0_mem (ih 0).summable hz_mem
    have hfun_eq : (fun w ↦ ∑' μ : ℕ, b₀ μ * (Q_poly T_C r μ).eval w) = R_func r :=
      funext fun w ↦ (ih w).tsum_eq
    rw [hfun_eq] at hderiv_tsum
    have hsumm_z : Summable fun μ : ℕ ↦ b₀ μ * (Q_poly T_C r μ).derivative.eval z :=
      Summable.of_norm_bounded hu_summable fun μ ↦ hderiv_bound μ z hz_mem
    have hhs_deriv : HasSum (fun μ : ℕ ↦ b₀ μ * (Q_poly T_C r μ).derivative.eval z)
        (deriv (R_func r) z) := by
      rw [hderiv_tsum.deriv]
      exact hsumm_z.hasSum
    have hhs_mul := hhs_deriv.mul_left (T_C.eval z)
    rw [← hR_rec r z] at hhs_mul
    refine hhs_mul.congr_fun fun μ ↦ ?_
    simp only [Q_poly, Polynomial.eval_mul]
    ring

/-- Analytic smallness bound for iterated Padé linear forms along `diffChain` at a point
$\alpha \in \mathbb{C}$: for $0 < \delta < 1/2$ and $k \le \lfloor n/2 \rfloor + c_{\text{extra}}$,
$\|\sum_j P_{k,j}(\alpha) M_j(\alpha)\| \le C_A^{n+1} (n+1)^{(2 - m + (m+2)\delta) n}$. -/
theorem norm_diffChain_eval_le {m : ℕ} (hm : 1 ≤ m)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (T_O : Polynomial (𝓞 K)) (B_O : Matrix (Fin m) (Fin m) (Polynomial (𝓞 K)))
    {M : Fin m → ℂ → ℂ} {aM : Fin m → ℕ → K}
    (hsum : ∀ j z, HasSum (fun k : ℕ ↦ (aM j k : ℂ) / (k.factorial : ℂ) * z ^ k) (M j z))
    (haM_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (j : Fin m) (k : ℕ) (σ : K →+* ℂ),
        ‖σ (aM j k)‖ ≤ C * ((k + 1 : ℝ) ^ (ε * (k : ℝ))))
    (hM_diff : ∀ j, Differentiable ℂ (M j))
    (hM_ode : ∀ j z, (T_O.map (algebraMap (𝓞 K) ℂ)).eval z * deriv (M j) z =
      ∑ k : Fin m, ((B_O j k).map (algebraMap (𝓞 K) ℂ)).eval z * M k z)
    (α : ℂ) (c_extra : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ < 1 / 2)
    {C_p : ℝ} (hCp : 1 ≤ C_p) :
    ∃ C_A : ℝ, 1 ≤ C_A ∧ ∀ (n : ℕ) (P₀ : Fin m → Polynomial (𝓞 K)),
      2 ≤ n →
      (∀ j, (P₀ j).natDegree ≤ n) →
      (∀ j l, l ≤ n →
        NumberField.house (algebraMap (𝓞 K) K ((P₀ j).coeff l)) ≤
          C_p * ((n.factorial / l.factorial : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (δ * (n : ℝ)))) →
      let L : ℕ := m * (n + 1) - n / 2
      let M_ser : Fin m → PowerSeries ℂ :=
        fun j ↦ PowerSeries.mk fun k ↦ (aM j k : ℂ) / (k.factorial : ℂ)
      ((L : ℕ∞) ≤ PowerSeries.order
        (∑ j : Fin m,
          (((P₀ j).map (algebraMap (𝓞 K) ℂ) : Polynomial ℂ) : PowerSeries ℂ) *
            M_ser j)) →
      ∀ k : ℕ, k ≤ n / 2 + c_extra →
        ‖∑ j : Fin m,
            ((diffChain T_O B_O P₀ k j).map (algebraMap (𝓞 K) ℂ)).eval α * M j α‖ ≤
          C_A ^ (n + 1) *
            ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ))) := by
  let toC : 𝓞 K →+* ℂ := algebraMap (𝓞 K) ℂ
  let T_C : Polynomial ℂ := T_O.map toC
  let d_T : ℕ := T_C.natDegree
  obtain ⟨C_a, hCa_pos, hCa⟩ := haM_grow δ hδ
  have haM_C : ∀ (j : Fin m) (k : ℕ),
      ‖(aM j k : ℂ)‖ ≤ C_a * ((k + 1 : ℝ) ^ (δ * (k : ℝ))) :=
    fun j k ↦ hCa j k (algebraMap K ℂ)
  let R : ℝ := max 1 ‖α‖
  have hR_one : 1 ≤ R := le_max_left _ _
  have hR_nonneg : 0 ≤ R := le_trans zero_le_one hR_one
  have hα_le_R : ‖α‖ ≤ R := le_max_right _ _
  let M_T : ℝ := max 1 (polyNormR R T_C)
  have hMT_one : 1 ≤ M_T := le_max_left _ _
  let C_b : ℝ := (m : ℝ) * C_p * C_a * Real.exp 1
  have hCb_pos : 0 < C_b := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  let B_tail : ℝ := 2 * Real.exp 1 * R * Real.exp ((c_extra : ℝ) + 1)
  have hBtail_nonneg : 0 ≤ B_tail := by positivity
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have htail_summable :
      Summable fun r : ℕ ↦ B_tail ^ r / ((r + 1 : ℝ) ^ ((1 - δ) * (r : ℝ))) :=
    summable_pow_div_succ_rpow hBtail_nonneg h1mδ_pos
  let S_tail : ℝ := ∑' r : ℕ, B_tail ^ r / ((r + 1 : ℝ) ^ ((1 - δ) * (r : ℝ)))
  have hStail_nonneg : 0 ≤ S_tail :=
    tsum_nonneg fun _ ↦ by positivity
  let C_L : ℕ := m + (1 + c_extra) * d_T
  have hCL_one : (1 : ℝ) ≤ (C_L : ℝ) := by exact_mod_cast (by omega : 1 ≤ C_L)
  let C_A : ℝ :=
    max 1 C_b * max 1 S_tail * M_T ^ (c_extra + 1) *
      (2 * Real.exp 1 * R) ^ m * (2 : ℝ) ^ m *
      ((C_L : ℝ) ^ (c_extra + 1)) * (2 : ℝ) ^ c_extra
  have hCA_one : 1 ≤ C_A := by
    have h1 : 1 ≤ max 1 C_b := le_max_left _ _
    have h2 : 1 ≤ max 1 S_tail := le_max_left _ _
    have h3 : 1 ≤ M_T ^ (c_extra + 1) := one_le_pow₀ hMT_one
    have h4 : 1 ≤ (2 * Real.exp 1 * R) ^ m := by
      refine one_le_pow₀ ?_
      have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      nlinarith
    have h5 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h6 : 1 ≤ (C_L : ℝ) ^ (c_extra + 1) := one_le_pow₀ hCL_one
    have h7 : (1 : ℝ) ≤ (2 : ℝ) ^ c_extra := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5) h6) h7
  refine ⟨C_A, hCA_one, ?_⟩
  dsimp only
  intro n P₀ hn2 hP₀_deg hP₀_house horder k hk
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1_one : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
  let L : ℕ := m * (n + 1) - n / 2
  let M_ser : Fin m → PowerSeries ℂ :=
    fun j ↦ PowerSeries.mk fun r ↦ (aM j r : ℂ) / (r.factorial : ℂ)
  let S₀ : PowerSeries ℂ :=
    ∑ j : Fin m, (((P₀ j).map toC : Polynomial ℂ) : PowerSeries ℂ) * M_ser j
  let b₀ : ℕ → ℂ := fun μ ↦ PowerSeries.coeff μ S₀
  let R_func : ℕ → ℂ → ℂ := fun r z ↦
    ∑ j : Fin m, ((diffChain T_O B_O P₀ r j).map toC).eval z * M j z
  -- Step 1: Coefficient bound on `b₀ μ` for all `μ : ℕ`.
  have hb₀_bound : ∀ μ : ℕ,
      ‖b₀ μ‖ ≤ C_b * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) *
        (2 * Real.exp 1) ^ μ / ((μ + 1 : ℝ) ^ ((1 - δ) * (μ : ℝ))) := fun μ ↦
    norm_pade_series_coeff_le K hδ hCp hCa_pos haM_C hP₀_deg hP₀_house μ
  -- Steps 2–3: Termwise expansion `R_func r z = ∑' μ, b₀ μ * (Q_poly T_C r μ).eval z`.
  have hR_hasSum : ∀ (r : ℕ) (z : ℂ),
      HasSum (fun μ : ℕ ↦ b₀ μ * (Q_poly T_C r μ).eval z) (R_func r z) :=
    hasSum_diffChain_Q_poly K T_O B_O hsum hM_diff hM_ode h1mδ_pos (by positivity) hb₀_bound
  -- Step 4: Shift summation to `μ = L + r` and estimate at `z = α`.
  have hb₀_zero : ∀ μ < L, b₀ μ = 0 := fun μ hμ ↦
    PowerSeries.coeff_of_lt_order μ (lt_of_lt_of_le (by exact_mod_cast hμ) horder)
  have hhasSum_shift :
      HasSum (fun r : ℕ ↦ b₀ (L + r) * (Q_poly T_C k (L + r)).eval α) (R_func k α) := by
    have h1 := (hasSum_nat_add_iff' L (f := fun μ ↦ b₀ μ * (Q_poly T_C k μ).eval α)).mpr
      (hR_hasSum k α)
    have hzero : ∑ i ∈ Finset.range L, b₀ i * (Q_poly T_C k i).eval α = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hb₀_zero i (Finset.mem_range.mp hi), zero_mul]
    simpa [hzero, add_comm] using h1
  have hL_ge_half : n / 2 + 1 ≤ L := by
    have h1 : n + 1 ≤ m * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hL_le : L ≤ m * (n + 1) := Nat.sub_le _ _
  have hk_le_prod : k ≤ (c_extra + 1) * (n + 1) := by
    have hdiv : n / 2 ≤ n := Nat.div_le_self n 2
    have hprod : (c_extra + 1) * (n + 1) = c_extra * n + c_extra + n + 1 := by ring
    omega
  have hLk_pos : (0 : ℝ) < ((L + k * d_T : ℕ) : ℝ) := by
    have : 1 ≤ L + k * d_T := by omega
    exact_mod_cast this
  let P_pref : ℝ :=
    C_b * M_T ^ k * (2 * Real.exp 1 * R) ^ L * (((L + k * d_T : ℕ) : ℝ) ^ k) *
      ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) / ((L + 1 : ℝ) ^ ((1 - δ) * (L : ℝ)))
  have hterm_shift : ∀ r : ℕ,
      ‖b₀ (L + r) * (Q_poly T_C k (L + r)).eval α‖ ≤
        P_pref * (B_tail ^ r / ((r + 1 : ℝ) ^ ((1 - δ) * (r : ℝ)))) := by
    intro r
    have hQ_α : ‖(Q_poly T_C k (L + r)).eval α‖ ≤
        M_T ^ k * (((L + r + k * d_T : ℕ) : ℝ) ^ k) * R ^ (L + r) := by
      refine (norm_eval_le_polyNormR _ hα_le_R).trans ?_
      refine (polyNormR_Q_poly_le hR_one T_C k (L + r)).trans ?_
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (polyNormR_nonneg hR_nonneg T_C) (le_max_right _ _) k)
          (by positivity))
        (by positivity)
    have hdeg_split :
        (((L + r + k * d_T : ℕ) : ℝ) ^ k) ≤
          (((L + k * d_T : ℕ) : ℝ) ^ k) * (Real.exp ((c_extra : ℝ) + 1)) ^ r := by
      have hfactor :
          ((L + r + k * d_T : ℕ) : ℝ) =
            ((L + k * d_T : ℕ) : ℝ) * (1 + (r : ℝ) / ((L + k * d_T : ℕ) : ℝ)) := by
        field_simp [hLk_pos.ne']
        push_cast
        ring
      have hexp1 : 1 + (r : ℝ) / ((L + k * d_T : ℕ) : ℝ) ≤
          Real.exp ((r : ℝ) / ((L + k * d_T : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp ((r : ℝ) / ((L + k * d_T : ℕ) : ℝ))]
      have hrat_le : (k : ℝ) * ((r : ℝ) / ((L + k * d_T : ℕ) : ℝ)) ≤
          ((c_extra : ℝ) + 1) * (r : ℝ) := by
        have hk_le_Lk : k ≤ (c_extra + 1) * (L + k * d_T) := by
          have h1 : k ≤ (c_extra + 1) * (n / 2 + 1) := by
            have hprod : (c_extra + 1) * (n / 2 + 1) = c_extra * (n / 2) + c_extra + n / 2 + 1 := by
              ring
            omega
          exact h1.trans (Nat.mul_le_mul_left _ (by omega))
        have hkr : (k : ℝ) ≤ ((c_extra : ℝ) + 1) * ((L + k * d_T : ℕ) : ℝ) := by
          exact_mod_cast hk_le_Lk
        rw [mul_div_assoc', div_le_iff₀ hLk_pos]
        nlinarith
      rw [hfactor, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 + (r : ℝ) / ((L + k * d_T : ℕ) : ℝ)) ^ k
        _ ≤ (Real.exp ((r : ℝ) / ((L + k * d_T : ℕ) : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) hexp1 k
        _ = Real.exp ((k : ℝ) * ((r : ℝ) / ((L + k * d_T : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (((c_extra : ℝ) + 1) * (r : ℝ)) := Real.exp_le_exp.mpr hrat_le
        _ = (Real.exp ((c_extra : ℝ) + 1)) ^ r := by
            rw [mul_comm, Real.exp_nat_mul]
    have hdenom_split :
        ((L + 1 : ℝ) ^ ((1 - δ) * (L : ℝ))) * ((r + 1 : ℝ) ^ ((1 - δ) * (r : ℝ))) ≤
          (((L + r : ℕ) + 1 : ℝ) ^ ((1 - δ) * ((L + r : ℕ) : ℝ))) := by
      have hcast : ((L + r : ℕ) : ℝ) = (L : ℝ) + (r : ℝ) := Nat.cast_add L r
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      rw [hcast, mul_add, Real.rpow_add (by positivity)]
      exact mul_le_mul
        (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
        (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
        (by positivity) (by positivity)
    rw [norm_mul]
    calc ‖b₀ (L + r)‖ * ‖(Q_poly T_C k (L + r)).eval α‖
      _ ≤ (C_b * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) * (2 * Real.exp 1) ^ (L + r) /
            (((L + r : ℕ) + 1 : ℝ) ^ ((1 - δ) * ((L + r : ℕ) : ℝ)))) *
          (M_T ^ k * (((L + r + k * d_T : ℕ) : ℝ) ^ k) * R ^ (L + r)) :=
          mul_le_mul (hb₀_bound (L + r)) hQ_α (norm_nonneg _) (by positivity)
      _ ≤ (C_b * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) * (2 * Real.exp 1) ^ (L + r) /
            (((L + 1 : ℝ) ^ ((1 - δ) * (L : ℝ))) * ((r + 1 : ℝ) ^ ((1 - δ) * (r : ℝ))))) *
          (M_T ^ k * ((((L + k * d_T : ℕ) : ℝ) ^ k) * (Real.exp ((c_extra : ℝ) + 1)) ^ r) *
            R ^ (L + r)) := by
          refine mul_le_mul
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_split)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdeg_split (by positivity)) (by positivity))
            (by positivity) (by positivity)
      _ = P_pref * (B_tail ^ r / ((r + 1 : ℝ) ^ ((1 - δ) * (r : ℝ)))) := by
          dsimp only [P_pref, B_tail]
          rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]
          ring
  have hnorm_le_pref : ‖R_func k α‖ ≤ P_pref * S_tail := by
    have hsumm_norm :
        Summable fun r : ℕ ↦ ‖b₀ (L + r) * (Q_poly T_C k (L + r)).eval α‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_shift
        (htail_summable.mul_left P_pref)
    rw [← hhasSum_shift.tsum_eq]
    calc ‖∑' r : ℕ, b₀ (L + r) * (Q_poly T_C k (L + r)).eval α‖
      _ ≤ ∑' r : ℕ, ‖b₀ (L + r) * (Q_poly T_C k (L + r)).eval α‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' r : ℕ, P_pref * (B_tail ^ r / ((r + 1 : ℝ) ^ ((1 - δ) * (r : ℝ)))) :=
          hsumm_norm.tsum_le_tsum hterm_shift (htail_summable.mul_left P_pref)
      _ = P_pref * S_tail := tsum_mul_left
  -- Step 5: Assemble `P_pref * S_tail ≤ C_A ^ (n + 1) * (n + 1) ^ ((2 - m + (m + 2) * δ) * n)`.
  have hL_lower : ((m : ℝ) - 1 / 2) * (n : ℝ) ≤ (L : ℝ) := by
    have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have h2r : ((n / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hL_eq : (L : ℝ) = (m : ℝ) * ((n : ℝ) + 1) - ((n / 2 : ℕ) : ℝ) := by
      have hsub : n / 2 ≤ m * (n + 1) := by
        have h1 : n + 1 ≤ m * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hcast : (L : ℝ) = ((m * (n + 1) : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ) := by
        dsimp only [L]
        exact Nat.cast_sub hsub
      rw [hcast]
      push_cast
      rfl
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    nlinarith
  have hinv_L1 :
      1 / ((L + 1 : ℝ) ^ ((1 - δ) * (L : ℝ))) ≤
        ((2 : ℝ) ^ m) ^ (n + 1) /
          ((n + 1 : ℝ) ^ ((1 - δ) * ((m : ℝ) - 1 / 2) * (n : ℝ))) := by
    have h2L : (n + 1 : ℝ) ≤ 2 * (L + 1 : ℝ) := by
      have : n + 1 ≤ 2 * (L + 1) := by omega
      exact_mod_cast this
    have h1 : (n + 1 : ℝ) ^ ((1 - δ) * (L : ℝ)) ≤
        (2 : ℝ) ^ ((1 - δ) * (L : ℝ)) * ((L + 1 : ℝ) ^ ((1 - δ) * (L : ℝ))) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h2L (by positivity)
    have h2 : (2 : ℝ) ^ ((1 - δ) * (L : ℝ)) ≤ ((2 : ℝ) ^ m) ^ (n + 1) := by
      have hexp : (1 - δ) * (L : ℝ) ≤ ((m * (n + 1) : ℕ) : ℝ) := by
        have hLr : (L : ℝ) ≤ ((m * (n + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hL_le
        nlinarith
      calc (2 : ℝ) ^ ((1 - δ) * (L : ℝ))
        _ ≤ (2 : ℝ) ^ ((m * (n + 1) : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (m * (n + 1)) := Real.rpow_natCast 2 (m * (n + 1))
        _ = ((2 : ℝ) ^ m) ^ (n + 1) := by rw [pow_mul]
    have h3 : (n + 1 : ℝ) ^ ((1 - δ) * ((m : ℝ) - 1 / 2) * (n : ℝ)) ≤
        (n + 1 : ℝ) ^ ((1 - δ) * (L : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1_one ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hL_lower h1mδ_pos.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (n + 1 : ℝ) ^ ((1 - δ) * ((m : ℝ) - 1 / 2) * (n : ℝ))
      _ ≤ (n + 1 : ℝ) ^ ((1 - δ) * (L : ℝ)) := h3
      _ ≤ (2 : ℝ) ^ ((1 - δ) * (L : ℝ)) * ((L + 1 : ℝ) ^ ((1 - δ) * (L : ℝ))) := h1
      _ ≤ ((2 : ℝ) ^ m) ^ (n + 1) * ((L + 1 : ℝ) ^ ((1 - δ) * (L : ℝ))) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have hLk_pow :
      (((L + k * d_T : ℕ) : ℝ) ^ k) ≤
        ((C_L : ℝ) ^ (c_extra + 1)) ^ (n + 1) *
          ((2 : ℝ) ^ c_extra) ^ (n + 1) * ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))) := by
    have hsum_le : L + k * d_T ≤ C_L * (n + 1) := by
      have hk1 : k * d_T ≤ (1 + c_extra) * (n + 1) * d_T :=
        Nat.mul_le_mul_right d_T (by simpa [add_comm] using hk_le_prod)
      have hCeq : C_L * (n + 1) = m * (n + 1) + (1 + c_extra) * (n + 1) * d_T := by
        dsimp only [C_L]; ring
      omega
    have hsum_r : ((L + k * d_T : ℕ) : ℝ) ≤ (C_L : ℝ) * (n + 1 : ℝ) := by
      exact_mod_cast hsum_le
    have hCL_pow : (C_L : ℝ) ^ k ≤ ((C_L : ℝ) ^ (c_extra + 1)) ^ (n + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hCL_one hk_le_prod
    have hk_r : (k : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) + (c_extra : ℝ) := by
      have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have h2r : ((n / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
        have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        linarith
      have hkr : (k : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + (c_extra : ℝ) := by exact_mod_cast hk
      linarith
    have hn1_c : (n + 1 : ℝ) ^ (c_extra : ℝ) ≤ ((2 : ℝ) ^ c_extra) ^ (n + 1) := by
      have h2 : (n + 1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
      rw [Real.rpow_natCast, ← pow_mul, mul_comm c_extra, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h2 c_extra
    calc (((L + k * d_T : ℕ) : ℝ) ^ k)
      _ ≤ ((C_L : ℝ) * (n + 1 : ℝ)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_r k
      _ = (C_L : ℝ) ^ k * ((n + 1 : ℝ) ^ k) := mul_pow _ _ _
      _ ≤ ((C_L : ℝ) ^ (c_extra + 1)) ^ (n + 1) *
            ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) + (c_extra : ℝ))) := by
          refine mul_le_mul hCL_pow ?_ (by positivity) (by positivity)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hn1_one hk_r
      _ = ((C_L : ℝ) ^ (c_extra + 1)) ^ (n + 1) *
            ((n + 1 : ℝ) ^ (c_extra : ℝ)) * ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))) := by
          rw [Real.rpow_add (by positivity)]; ring
      _ ≤ ((C_L : ℝ) ^ (c_extra + 1)) ^ (n + 1) *
            ((2 : ℝ) ^ c_extra) ^ (n + 1) * ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn1_c (by positivity)) (by positivity)
  have hCb_pow : C_b ≤ (max 1 C_b) ^ (n + 1) :=
    (le_max_right 1 C_b).trans (le_self_pow₀ (le_max_left 1 C_b) (by omega))
  have hStail_pow : S_tail ≤ (max 1 S_tail) ^ (n + 1) :=
    (le_max_right 1 S_tail).trans (le_self_pow₀ (le_max_left 1 S_tail) (by omega))
  have hMT_pow : M_T ^ k ≤ (M_T ^ (c_extra + 1)) ^ (n + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hMT_one hk_le_prod
  have h2eR_one : 1 ≤ 2 * Real.exp 1 * R := by
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  have h2eR_pow : (2 * Real.exp 1 * R) ^ L ≤ ((2 * Real.exp 1 * R) ^ m) ^ (n + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ h2eR_one hL_le
  have hexp_total :
      (n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) /
          ((n + 1 : ℝ) ^ ((1 - δ) * ((m : ℝ) - 1 / 2) * (n : ℝ))) ≤
        (n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_sub (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hn1_one ?_
    have hδn : 0 ≤ δ * (n : ℝ) := by positivity
    linarith
  refine hnorm_le_pref.trans ?_
  calc P_pref * S_tail
    _ = C_b * S_tail * M_T ^ k * (2 * Real.exp 1 * R) ^ L *
          (1 / ((L + 1 : ℝ) ^ ((1 - δ) * (L : ℝ)))) *
          (((L + k * d_T : ℕ) : ℝ) ^ k) * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) := by
        dsimp only [P_pref]; ring
    _ ≤ (max 1 C_b) ^ (n + 1) * (max 1 S_tail) ^ (n + 1) * (M_T ^ (c_extra + 1)) ^ (n + 1) *
          ((2 * Real.exp 1 * R) ^ m) ^ (n + 1) *
          (((2 : ℝ) ^ m) ^ (n + 1) /
            ((n + 1 : ℝ) ^ ((1 - δ) * ((m : ℝ) - 1 / 2) * (n : ℝ)))) *
          (((C_L : ℝ) ^ (c_extra + 1)) ^ (n + 1) * ((2 : ℝ) ^ c_extra) ^ (n + 1) *
            ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)))) *
          ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul
                (mul_le_mul
                  (mul_le_mul hCb_pow hStail_pow hStail_nonneg (by positivity))
                  hMT_pow (by positivity) (by positivity))
                h2eR_pow (by positivity) (by positivity))
              hinv_L1 (by positivity) (by positivity))
            hLk_pow (by positivity) (by positivity))
          (by positivity)
    _ = C_A ^ (n + 1) *
          ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) * ((n + 1 : ℝ) ^ ((1 + δ) * (n : ℝ))) /
            ((n + 1 : ℝ) ^ ((1 - δ) * ((m : ℝ) - 1 / 2) * (n : ℝ)))) := by
        dsimp only [C_A]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        ring
    _ ≤ C_A ^ (n + 1) * ((n + 1 : ℝ) ^ ((2 - (m : ℝ) + ((m : ℝ) + 2) * δ) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_total (by positivity)

end SiegelShidlovsky
