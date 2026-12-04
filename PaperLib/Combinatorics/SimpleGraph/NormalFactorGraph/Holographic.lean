module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases

/-!
# Holographic Gauge Pair and Krawtchouk Vertex-Weight Transform

This module defines the `2 × 2` complex holographic gauge pair `gaugeG1`, `gaugeG2` and swap
matrix `swapMat`, establishes the orthogonality and diagonalization identities
`gaugeG2ᵀ * gaugeG1 = 1` and `gaugeG1 * swapMat * gaugeG1ᵀ = 1`, and computes the explicit
Krawtchouk-type vertex-weight transform `eulerGaugeWeight` specializing to `eulerianSubgraphWeight`
for Eulerian orientation indicators.

## Main declarations

- `SimpleGraph.gaugeG1`, `SimpleGraph.gaugeG2`, `SimpleGraph.swapMat`,
  `SimpleGraph.gaugeG2_transpose_mul_gaugeG1`, `SimpleGraph.gaugeG1_transpose_mul_gaugeG2`,
  `SimpleGraph.gaugeG1_swap_mul_gaugeG1_transpose`
- `SimpleGraph.eulerGaugeCoeff`, `SimpleGraph.eulerGaugeWeight`,
  `SimpleGraph.sum_prod_gaugeG2_mul_eq_eulerGaugeWeight_of_fintype`,
  `SimpleGraph.sum_prod_gaugeG2_mul_eq_eulerGaugeWeight`,
  `SimpleGraph.eulerianSubgraphWeight`, `SimpleGraph.eulerGaugeWeight_eulerian_even`,
  `SimpleGraph.eulerianSubgraphWeight_two_mul`
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph

/-! ### 4. Holographic Gauge Pair and Vertex-Weight Transform -/

section HolographicTransform

/-- The first `2 × 2` complex holographic matrix `G₁ = (1 / √2) * [[1, 1], [i, -i]]`. -/
noncomputable def gaugeG1 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) • Matrix.of ![![1, 1], ![Complex.I, -Complex.I]]

/-- The second `2 × 2` complex holographic matrix `G₂ = (1 / √2) * [[1, 1], [-i, i]]`. -/
noncomputable def gaugeG2 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) • Matrix.of ![![1, 1], ![-Complex.I, Complex.I]]

/-- The `2 × 2` binary swap (XOR / not-equal) matrix `[[0, 1], [1, 0]]`. -/
def swapMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

@[simp, grind =]
theorem swapMat_apply (a b : Fin 2) :
    swapMat a b = if a ≠ b then (1 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [swapMat]

private lemma complex_inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [inv_pow, hsq]

/-- Gauge orthogonality relation `gaugeG2ᵀ * gaugeG1 = 1`. -/
theorem gaugeG2_transpose_mul_gaugeG1 : gaugeG2ᵀ * gaugeG1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeG1, gaugeG2, Matrix.mul_apply, Function.swap, Fin.sum_univ_two]
  · ring_nf; rw [complex_inv_sqrt_two_sq, Complex.I_sq]; norm_num
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [complex_inv_sqrt_two_sq, Complex.I_sq]; norm_num

/-- Dual gauge orthogonality relation `gaugeG1ᵀ * gaugeG2 = 1`. -/
theorem gaugeG1_transpose_mul_gaugeG2 : gaugeG1ᵀ * gaugeG2 = 1 := by
  have h := congrArg Matrix.transpose gaugeG2_transpose_mul_gaugeG1
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h

/-- Edge-factor diagonalization identity `gaugeG1 * swapMat * gaugeG1ᵀ = 1`. -/
theorem gaugeG1_swap_mul_gaugeG1_transpose : gaugeG1 * swapMat * gaugeG1ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gaugeG1, swapMat, Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Matrix.smul_of,
      Matrix.smul_cons, smul_eq_mul, mul_one, Matrix.smul_empty, mul_neg, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.transpose_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Fin.sum_univ_two]
  · ring_nf; rw [complex_inv_sqrt_two_sq]; norm_num
  · ring
  · ring
  · ring_nf; rw [complex_inv_sqrt_two_sq, Complex.I_sq]; norm_num

/-- Explicit `(m, k)` entry of the holographic Krawtchouk-type linear transform at degree `d`:
`∑ j ∈ range (k + 1), if j ≤ m then (-1)^(m - j) * choose m j * choose (d - m) (k - j) else 0`. -/
def eulerGaugeCoeff (d m k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    if j ≤ m then (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ) * ((d - m).choose (k - j) : ℂ) else 0

/-- Definitional expansion of `eulerGaugeCoeff`. -/
theorem eulerGaugeCoeff_def (d m k : ℕ) :
    eulerGaugeCoeff d m k =
      ∑ j ∈ Finset.range (k + 1),
        if j ≤ m then
          (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ) * ((d - m).choose (k - j) : ℂ)
        else 0 := rfl

/-- `eulerGaugeCoeff d m k` is the `X ^ k` coefficient of `(X - 1) ^ m * (X + 1) ^ (d - m)`. -/
theorem eulerGaugeCoeff_eq_poly_coeff (d m k : ℕ) :
    eulerGaugeCoeff d m k =
      ((Polynomial.X - 1 : Polynomial ℂ) ^ m *
        (Polynomial.X + 1 : Polynomial ℂ) ^ (d - m)).coeff k := by
  rw [eulerGaugeCoeff_def, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    ((Polynomial.X - 1 : Polynomial ℂ) ^ m).coeff i *
      ((Polynomial.X + 1 : Polynomial ℂ) ^ (d - m)).coeff j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc1 : ((Polynomial.X - 1 : Polynomial ℂ) ^ m).coeff j =
      (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ) := by
    have hsub : (Polynomial.X - 1 : Polynomial ℂ) = Polynomial.X + Polynomial.C (-1 : ℂ) := by
      simp [sub_eq_add_neg]
    rw [hsub, Polynomial.coeff_X_add_C_pow]
  have hc2 : ((Polynomial.X + 1 : Polynomial ℂ) ^ (d - m)).coeff (k - j) =
      ((d - m).choose (k - j) : ℂ) :=
    Polynomial.coeff_X_add_one_pow ℂ (d - m) (k - j)
  rw [hc1, hc2]
  split_ifs with hjm
  · rfl
  · have hlt : m < j := Nat.lt_of_not_le hjm
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- The gauge-transformed vertex weight at degree `d` and subgraph degree `m` for local outdegree
weight `y : ℕ → ℂ`. -/
noncomputable def eulerGaugeWeight (d m : ℕ) (y : ℕ → ℂ) : ℂ :=
  (Complex.I ^ m / (Real.sqrt 2 : ℂ) ^ d) *
    ∑ k ∈ Finset.range (d + 1), eulerGaugeCoeff d m k * y k

/-- Definitional expansion of `eulerGaugeWeight`. -/
theorem eulerGaugeWeight_def (d m : ℕ) (y : ℕ → ℂ) :
    eulerGaugeWeight d m y =
      (Complex.I ^ m / (Real.sqrt 2 : ℂ) ^ d) *
        ∑ k ∈ Finset.range (d + 1), eulerGaugeCoeff d m k * y k := rfl

private lemma gaugeG2_poly_row_zero :
    (∑ a : Fin 2, Polynomial.C (gaugeG2 0 a) * Polynomial.X ^ a.val) =
      Polynomial.C (1 / (Real.sqrt 2 : ℂ)) * (Polynomial.X + 1) := by
  rw [Fin.sum_univ_two]
  simp [gaugeG2]
  ring

private lemma gaugeG2_poly_row_one :
    (∑ a : Fin 2, Polynomial.C (gaugeG2 1 a) * Polynomial.X ^ a.val) =
      Polynomial.C (Complex.I / (Real.sqrt 2 : ℂ)) * (Polynomial.X - 1) := by
  rw [Fin.sum_univ_two]
  simp [gaugeG2, div_eq_mul_inv]
  ring

/-- Contracting a vertex weight `y` over an arbitrary finite neighbor set `ι` against `gaugeG2`
at configuration `τ : ι → Fin 2` depends only on `Fintype.card ι` and the Hamming weight
`#{i : ι | τ i = 1}`, and equals `eulerGaugeWeight (Fintype.card ι) #{i : ι | τ i = 1} y`. -/
theorem sum_prod_gaugeG2_mul_eq_eulerGaugeWeight_of_fintype
    {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → Fin 2) (y : ℕ → ℂ) :
    ∑ σ : ι → Fin 2, (∏ i : ι, gaugeG2 (τ i) (σ i)) * y (∑ i : ι, (σ i).val) =
      eulerGaugeWeight (Fintype.card ι) #{i : ι | τ i = 1} y := by
  let d : ℕ := Fintype.card ι
  let m : ℕ := #{i : ι | τ i = 1}
  have hm_le : m ≤ d := by
    simpa [d, m] using Finset.card_filter_le (Finset.univ : Finset ι) (fun i ↦ τ i = 1)
  let ssum : (ι → Fin 2) → ℕ := fun σ ↦ ∑ i : ι, (σ i).val
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (ι → Fin 2)), ssum σ ∈ Finset.range (d + 1) := by
    intro σ _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc ssum σ = ∑ i : ι, (σ i).val := rfl
      _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (σ i).isLt
      _ = d := by simp [d]
  have hgroup :
      (∑ σ : ι → Fin 2, (∏ i : ι, gaugeG2 (τ i) (σ i)) * y (ssum σ)) =
        ∑ k ∈ Finset.range (d + 1),
          (∑ σ : ι → Fin 2, if k = ssum σ then ∏ i : ι, gaugeG2 (τ i) (σ i) else 0) * y k := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun σ ↦ (∏ i : ι, gaugeG2 (τ i) (σ i)) * y (ssum σ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt :
        (∑ σ ∈ Finset.univ.filter (fun σ : ι → Fin 2 ↦ ssum σ = k),
            (∏ i : ι, gaugeG2 (τ i) (σ i)) * y (ssum σ)) =
          ∑ σ ∈ Finset.univ.filter (fun σ : ι → Fin 2 ↦ ssum σ = k),
            (∏ i : ι, gaugeG2 (τ i) (σ i)) * y k := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [(Finset.mem_filter.mp hσ).2]
    rw [hfilt, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [eq_comm]
  rw [hgroup, eulerGaugeWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let P : Polynomial ℂ :=
    ∏ i : ι, ∑ a : Fin 2, Polynomial.C (gaugeG2 (τ i) a) * Polynomial.X ^ a.val
  have hP1 : P.coeff k =
      ∑ σ : ι → Fin 2, if k = ssum σ then ∏ i : ι, gaugeG2 (τ i) (σ i) else 0 := by
    have hprod : P = ∑ σ : ι → Fin 2,
        Polynomial.C (∏ i : ι, gaugeG2 (τ i) (σ i)) * Polynomial.X ^ (ssum σ) := by
      dsimp only [P]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hprod, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
  have hP2 : P =
      Polynomial.C (Complex.I ^ m / (Real.sqrt 2 : ℂ) ^ d) *
        ((Polynomial.X - 1 : Polynomial ℂ) ^ m *
          (Polynomial.X + 1 : Polynomial ℂ) ^ (d - m)) := by
    dsimp only [P]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ τ i = 1)]
    have hS1 : (∏ i ∈ Finset.univ.filter (fun i : ι ↦ τ i = 1),
        ∑ a : Fin 2, Polynomial.C (gaugeG2 (τ i) a) * Polynomial.X ^ a.val) =
        Polynomial.C ((Complex.I / (Real.sqrt 2 : ℂ)) ^ m) *
          (Polynomial.X - 1 : Polynomial ℂ) ^ m := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ τ i = 1),
          (∑ a : Fin 2, Polynomial.C (gaugeG2 (τ i) a) * Polynomial.X ^ a.val) =
            Polynomial.C (Complex.I / (Real.sqrt 2 : ℂ)) * (Polynomial.X - 1) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [hi.2, gaugeG2_poly_row_one]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, mul_pow, ← map_pow]
    have hS0_card : #(Finset.univ.filter (fun i : ι ↦ ¬τ i = 1)) = d - m := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (fun i ↦ τ i = 1)
      have hadd' : m + #(Finset.univ.filter (fun i : ι ↦ ¬τ i = 1)) = d := by
        simpa [m, d, Finset.card_univ] using hadd
      omega
    have hS0 : (∏ i ∈ Finset.univ.filter (fun i : ι ↦ ¬τ i = 1),
        ∑ a : Fin 2, Polynomial.C (gaugeG2 (τ i) a) * Polynomial.X ^ a.val) =
        Polynomial.C ((1 / (Real.sqrt 2 : ℂ)) ^ (d - m)) *
          (Polynomial.X + 1 : Polynomial ℂ) ^ (d - m) := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ ¬τ i = 1),
          (∑ a : Fin 2, Polynomial.C (gaugeG2 (τ i) a) * Polynomial.X ^ a.val) =
            Polynomial.C (1 / (Real.sqrt 2 : ℂ)) * (Polynomial.X + 1) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have h0 : τ i = 0 := by
          have hlt := (τ i).isLt
          have hne : (τ i).val ≠ 1 := fun hval ↦ hi.2 (Fin.ext hval)
          exact Fin.ext (by omega)
        rw [h0, gaugeG2_poly_row_zero]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, hS0_card, mul_pow, ← map_pow]
    rw [hS1, hS0]
    have hcoeff : (Complex.I / (Real.sqrt 2 : ℂ)) ^ m * (1 / (Real.sqrt 2 : ℂ)) ^ (d - m) =
        Complex.I ^ m / (Real.sqrt 2 : ℂ) ^ d := by
      rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add,
        Nat.add_sub_of_le hm_le]
    calc
      (Polynomial.C ((Complex.I / (Real.sqrt 2 : ℂ)) ^ m) * (Polynomial.X - 1) ^ m) *
          (Polynomial.C ((1 / (Real.sqrt 2 : ℂ)) ^ (d - m)) * (Polynomial.X + 1) ^ (d - m))
        = Polynomial.C ((Complex.I / (Real.sqrt 2 : ℂ)) ^ m *
              (1 / (Real.sqrt 2 : ℂ)) ^ (d - m)) *
            ((Polynomial.X - 1) ^ m * (Polynomial.X + 1) ^ (d - m)) := by
          rw [map_mul]; ring
      _ = Polynomial.C (Complex.I ^ m / (Real.sqrt 2 : ℂ) ^ d) *
            ((Polynomial.X - 1) ^ m * (Polynomial.X + 1) ^ (d - m)) := by
          rw [hcoeff]
  have hcoeff_eq : P.coeff k =
      (Complex.I ^ m / (Real.sqrt 2 : ℂ) ^ d) * eulerGaugeCoeff d m k := by
    rw [hP2, Polynomial.coeff_C_mul, eulerGaugeCoeff_eq_poly_coeff]
  rw [← hP1, hcoeff_eq, mul_assoc]

/-- Specialization of `sum_prod_gaugeG2_mul_eq_eulerGaugeWeight_of_fintype` to `Fin d`. -/
theorem sum_prod_gaugeG2_mul_eq_eulerGaugeWeight
    (d : ℕ) (τ : Fin d → Fin 2) (y : ℕ → ℂ) :
    ∑ σ : Fin d → Fin 2, (∏ i : Fin d, gaugeG2 (τ i) (σ i)) * y (∑ i : Fin d, (σ i).val) =
      eulerGaugeWeight d #{i : Fin d | τ i = 1} y := by
  simpa [Fintype.card_fin] using sum_prod_gaugeG2_mul_eq_eulerGaugeWeight_of_fintype τ y

/-- For an odd degree `d`, the Eulerian indicator `fun k ↦ if 2 * k = d then 1 else 0`
vanishes everywhere, so `eulerGaugeWeight d m` vanishes for all `m`. -/
theorem eulerGaugeWeight_eulerian_of_odd_degree {d : ℕ} (hd : Odd d) (m : ℕ) :
    eulerGaugeWeight d m (fun k ↦ if 2 * k = d then 1 else 0) = 0 := by
  rw [eulerGaugeWeight_def]
  have hsum : ∑ k ∈ Finset.range (d + 1),
      eulerGaugeCoeff d m k * (if 2 * k = d then (1 : ℂ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : 2 * k ≠ d := by
      intro heq
      rw [← heq] at hd
      exact Nat.not_even_iff_odd.mpr hd (even_two_mul k)
    simp [hne]
  rw [hsum, mul_zero]

/-- For an even degree `2 * n` and an odd subgraph incidence count `m ≤ 2 * n`, the gauge
weight of the Eulerian indicator vanishes. -/
theorem eulerGaugeWeight_eulerian_of_odd_hamming {n m : ℕ} (hm : Odd m) (hle : m ≤ 2 * n) :
    eulerGaugeWeight (2 * n) m (fun k ↦ if 2 * k = 2 * n then 1 else 0) = 0 := by
  rw [eulerGaugeWeight_def]
  have hsum : ∑ k ∈ Finset.range (2 * n + 1),
      eulerGaugeCoeff (2 * n) m k * (if 2 * k = 2 * n then (1 : ℂ) else 0) =
      eulerGaugeCoeff (2 * n) m n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      have hne : 2 * k ≠ 2 * n := by omega
      simp [hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  rw [hsum]
  have hzero : eulerGaugeCoeff (2 * n) m n = 0 := by
    rw [eulerGaugeCoeff_def]
    let f : ℕ → ℂ := fun j ↦
      if j ≤ m then (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ) * ((2 * n - m).choose (n - j) : ℂ)
      else 0
    have hfilt : (∑ j ∈ Finset.range (n + 1), f j) =
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j ≤ m ∧ m - j ≤ n), f j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjf ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      rw [Finset.mem_filter, not_and_or] at hjf
      rcases hjf with hjf | hcond
      · exact (hjf (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
      · rw [not_and] at hcond
        dsimp only [f]
        split_ifs with hjm
        · have hgt : n < m - j := Nat.lt_of_not_le (hcond hjm)
          have hchoose : (2 * n - m).choose (n - j) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp [hchoose]
        · rfl
    have hneg :
        (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j ≤ m ∧ m - j ≤ n), f j) =
          -(∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j ≤ m ∧ m - j ≤ n), f j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hj ⊢
        exact ⟨hj.2.2, Nat.sub_le m j, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_filter] at hj₁ hj₂
        omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hj
        exact ⟨m - j, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2.2), Nat.sub_le m j, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hj
        rcases hj with ⟨_, hjm, _⟩
        have hsub : m - j ≤ m := Nat.sub_le m j
        have hnj : n - j ≤ 2 * n - m := by omega
        have h_eq1 : m.choose (m - j) = m.choose j := Nat.choose_symm hjm
        have h_eq2 : (2 * n - m).choose (n - (m - j)) = (2 * n - m).choose (n - j) := by
          have hs : 2 * n - m - (n - j) = n - (m - j) := by omega
          rw [← hs, Nat.choose_symm hnj]
        have hm1 : (-1 : ℂ) ^ (m - (m - j)) = -((-1 : ℂ) ^ (m - j)) := by
          have hpow1 : (-1 : ℂ) ^ m = -1 := hm.neg_one_pow
          have hcalc : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (m - j) = (-1 : ℂ) ^ m := by
            rw [← pow_add, Nat.add_sub_of_le hjm]
          have hj_eq : m - (m - j) = j := by omega
          rw [hj_eq]
          have h2 : (-1 : ℂ) ^ (m - j) * (-1 : ℂ) ^ (m - j) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc (-1 : ℂ) ^ j = (-1 : ℂ) ^ j * ((-1 : ℂ) ^ (m - j) * (-1 : ℂ) ^ (m - j)) := by
                rw [h2, mul_one]
            _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (m - j)) * (-1 : ℂ) ^ (m - j) := by ring
            _ = (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - j) := by rw [hcalc]
            _ = -((-1 : ℂ) ^ (m - j)) := by rw [hpow1, neg_one_mul]
        dsimp only [f]
        rw [ite_eq_left hsub, ite_eq_left hjm, h_eq1, h_eq2, hm1]
        ring
    have hs0 : (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j ≤ m ∧ m - j ≤ n), f j) = 0 := by
      have h2 : (2 : ℂ) * (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ j ≤ m ∧ m - j ≤ n), f j) =
          0 := by
        calc (2 : ℂ) * _ = _ + _ := by ring
          _ = 0 := by nth_rw 2 [hneg]; ring
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    change (∑ j ∈ Finset.range (n + 1), f j) = 0
    rw [hfilt, hs0]
  rw [hzero, mul_zero]

/-- Closed-form Eulerian subgraph weight at a vertex of even degree `2 * n` and even subgraph
degree `m = 2 * l` (`0` when `m` is odd or `m > 2 * n`). -/
noncomputable def eulerianSubgraphWeight (n m : ℕ) : ℂ :=
  if Even m ∧ m ≤ 2 * n then
    (((Nat.factorial m * Nat.factorial (2 * n - m) : ℕ) : ℂ) /
      ((2 ^ n * Nat.factorial (m / 2) * Nat.factorial (n - m / 2) * Nat.factorial n : ℕ) : ℂ))
  else 0

/-- Definitional expansion of `eulerianSubgraphWeight`. -/
theorem eulerianSubgraphWeight_def (n m : ℕ) :
    eulerianSubgraphWeight n m =
      if Even m ∧ m ≤ 2 * n then
        (((Nat.factorial m * Nat.factorial (2 * n - m) : ℕ) : ℂ) /
          ((2 ^ n * Nat.factorial (m / 2) * Nat.factorial (n - m / 2) *
            Nat.factorial n : ℕ) : ℂ))
      else 0 := rfl

@[simp]
theorem eulerianSubgraphWeight_of_odd {n m : ℕ} (hm : Odd m) :
    eulerianSubgraphWeight n m = 0 := by
  rw [eulerianSubgraphWeight_def, ite_eq_right (fun h ↦ (Nat.not_even_iff_odd.mpr hm) h.1)]

@[simp]
theorem eulerianSubgraphWeight_of_gt {n m : ℕ} (hm : 2 * n < m) :
    eulerianSubgraphWeight n m = 0 := by
  rw [eulerianSubgraphWeight_def, ite_eq_right (fun h ↦ by omega)]

private lemma eulerGaugeCoeff_two_mul_even :
    ∀ l n : ℕ, l ≤ n →
      eulerGaugeCoeff (2 * n) (2 * l) n =
        (-1 : ℂ) ^ l *
          (((Nat.factorial (2 * l) * Nat.factorial (2 * (n - l)) : ℕ) : ℂ) /
            ((Nat.factorial l * Nat.factorial (n - l) * Nat.factorial n : ℕ) : ℂ))
  | 0, n, _ => by
    rw [eulerGaugeCoeff_eq_poly_coeff]
    simp only [mul_zero, tsub_zero, pow_zero, one_mul, Polynomial.coeff_X_add_one_pow,
      Nat.factorial_zero]
    have hch : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
      simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hden : ((n.factorial * n.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n))
    rw [eq_div_iff hden]
    exact_mod_cast
      (by linarith : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial)
  | l + 1, n, hln => by
    have hn_pos : 1 ≤ n := by omega
    have hln' : l ≤ n := by omega
    have hln_sub : l ≤ n - 1 := by omega
    have ih1 := eulerGaugeCoeff_two_mul_even l n hln'
    have ih2 := eulerGaugeCoeff_two_mul_even l (n - 1) hln_sub
    have hpoly :
        (Polynomial.X - 1 : Polynomial ℂ) ^ (2 * (l + 1)) *
            (Polynomial.X + 1 : Polynomial ℂ) ^ (2 * n - 2 * (l + 1)) =
          (Polynomial.X - 1 : Polynomial ℂ) ^ (2 * l) *
              (Polynomial.X + 1 : Polynomial ℂ) ^ (2 * n - 2 * l) -
            4 * Polynomial.X *
              ((Polynomial.X - 1 : Polynomial ℂ) ^ (2 * l) *
                (Polynomial.X + 1 : Polynomial ℂ) ^ (2 * (n - 1) - 2 * l)) := by
      have hexp1 : 2 * (l + 1) = 2 * l + 2 := by omega
      have h1 : (Polynomial.X - 1 : Polynomial ℂ) ^ (2 * (l + 1)) =
          (Polynomial.X - 1 : Polynomial ℂ) ^ (2 * l) *
            ((Polynomial.X + 1 : Polynomial ℂ) ^ 2 - 4 * Polynomial.X) := by
        rw [hexp1, pow_add]; ring
      have h2 : (Polynomial.X + 1 : Polynomial ℂ) ^ (2 * n - 2 * l) =
          (Polynomial.X + 1 : Polynomial ℂ) ^ 2 *
            (Polynomial.X + 1 : Polynomial ℂ) ^ (2 * n - 2 * (l + 1)) := by
        rw [← pow_add]; congr 1; omega
      have h3 : 2 * (n - 1) - 2 * l = 2 * n - 2 * (l + 1) := by omega
      rw [h1, h2, h3]
      ring
    have hcoeff :
        eulerGaugeCoeff (2 * n) (2 * (l + 1)) n =
          eulerGaugeCoeff (2 * n) (2 * l) n -
            4 * eulerGaugeCoeff (2 * (n - 1)) (2 * l) (n - 1) := by
      rw [eulerGaugeCoeff_eq_poly_coeff, eulerGaugeCoeff_eq_poly_coeff,
        eulerGaugeCoeff_eq_poly_coeff, hpoly, Polynomial.coeff_sub]
      congr 1
      have hn_succ : n = (n - 1) + 1 := by omega
      let q : Polynomial ℂ := (Polynomial.X - 1 : Polynomial ℂ) ^ (2 * l) *
        (Polynomial.X + 1 : Polynomial ℂ) ^ (2 * (n - 1) - 2 * l)
      change (4 * Polynomial.X * q).coeff n = 4 * q.coeff (n - 1)
      have hq : (4 : Polynomial ℂ) * Polynomial.X * q =
          Polynomial.C (4 : ℂ) * (q * Polynomial.X) := by
        rw [show (4 : Polynomial ℂ) = Polynomial.C (4 : ℂ) from (map_ofNat Polynomial.C 4).symm]
        ring
      rw [hq, Polynomial.coeff_C_mul]
      nth_rw 1 [hn_succ]
      rw [Polynomial.coeff_mul_X]
    rw [hcoeff, ih1, ih2]
    have hfac1 : (Nat.factorial (2 * (l + 1)) : ℂ) =
        (2 * (l : ℂ) + 2) * (2 * (l : ℂ) + 1) * (Nat.factorial (2 * l) : ℂ) := by
      have hn : 2 * (l + 1) = (2 * l + 1) + 1 := by omega
      rw [hn, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : (Nat.factorial (2 * (n - l)) : ℂ) =
        (2 * ((n : ℂ) - (l : ℂ))) * (2 * ((n : ℂ) - (l : ℂ)) - 1) *
          (Nat.factorial (2 * (n - (l + 1))) : ℂ) := by
      have hn : 2 * (n - l) = (2 * (n - (l + 1)) + 1) + 1 := by omega
      rw [hn, Nat.factorial_succ, Nat.factorial_succ]
      have hsub : ((n - (l + 1) : ℕ) : ℂ) = (n : ℂ) - (l : ℂ) - 1 := by
        rw [Nat.cast_sub hln]; push_cast; ring
      have hcast1 : ((2 * (n - (l + 1)) + 1 + 1 : ℕ) : ℂ) = 2 * ((n : ℂ) - (l : ℂ)) := by
        push_cast; rw [hsub]; ring
      have hcast2 : ((2 * (n - (l + 1)) + 1 : ℕ) : ℂ) = 2 * ((n : ℂ) - (l : ℂ)) - 1 := by
        push_cast; rw [hsub]; ring
      push_cast at hcast1 hcast2 ⊢
      rw [hcast1, hcast2]; ring
    have hfac3 : (Nat.factorial (n - l) : ℂ) =
        ((n : ℂ) - (l : ℂ)) * (Nat.factorial (n - (l + 1)) : ℂ) := by
      have hn : n - l = (n - (l + 1)) + 1 := by omega
      nth_rw 1 [hn]
      rw [Nat.factorial_succ]
      have hcast : ((n - (l + 1) + 1 : ℕ) : ℂ) = (n : ℂ) - (l : ℂ) := by
        rw [← hn, Nat.cast_sub hln']
      push_cast at hcast ⊢
      rw [hcast]
    have hfac4 : (Nat.factorial n : ℂ) = (n : ℂ) * (Nat.factorial (n - 1) : ℂ) := by
      have hn : n = (n - 1) + 1 := by omega
      nth_rw 1 [hn]
      rw [Nat.factorial_succ]
      have hcast : ((n - 1 + 1 : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast hn.symm
      push_cast at hcast ⊢
      rw [hcast]
    have hfac5 : (Nat.factorial (l + 1) : ℂ) = ((l : ℂ) + 1) * (Nat.factorial l : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsub_eq : n - 1 - l = n - (l + 1) := by omega
    have hnz_n : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hnz_nl : (n : ℂ) - (l : ℂ) ≠ 0 := by
      have : (l : ℝ) < n := by exact_mod_cast hln
      intro h
      have hr : (n : ℝ) - l = 0 := by
        have hre := congrArg Complex.re h
        simpa using hre
      linarith
    have hnz_l1 : (l : ℂ) + 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    have hnz_f1 : (Nat.factorial l : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    have hnz_f2 : (Nat.factorial (n - (l + 1)) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n - (l + 1))
    have hnz_f3 : (Nat.factorial (n - 1) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n - 1)
    rw [hsub_eq]
    push_cast
    rw [hfac1, hfac2, hfac3, hfac4, hfac5, pow_succ]
    field_simp [hnz_n, hnz_nl, hnz_l1, hnz_f1, hnz_f2, hnz_f3]
    ring

/-- **Exact Eulerian subgraph weight identity**: at an even-degree vertex `d = 2 * n`, the gauge
transform of the Eulerian indicator `if 2 * k = 2 * n then 1 else 0` equals
`eulerianSubgraphWeight n m` for every `m ≤ 2 * n`. -/
theorem eulerGaugeWeight_eulerian_even {n m : ℕ} (hle : m ≤ 2 * n) :
    eulerGaugeWeight (2 * n) m (fun k ↦ if 2 * k = 2 * n then 1 else 0) =
      eulerianSubgraphWeight n m := by
  rcases Nat.even_or_odd m with ⟨l, rfl⟩ | hm
  · have h2l : Even (l + l) := ⟨l, rfl⟩
    have hl_le : l ≤ n := by omega
    have hdiv : (l + l) / 2 = l := by omega
    rw [eulerianSubgraphWeight, ite_eq_left ⟨h2l, hle⟩, hdiv, eulerGaugeWeight_def]
    have hsum : ∑ k ∈ Finset.range (2 * n + 1),
        eulerGaugeCoeff (2 * n) (l + l) k * (if 2 * k = 2 * n then (1 : ℂ) else 0) =
        eulerGaugeCoeff (2 * n) (2 * l) n := by
      rw [Finset.sum_eq_single n]
      · simp [two_mul]
      · intro k _ hkn
        have hne : 2 * k ≠ 2 * n := by omega
        simp [hne]
      · intro hn
        exact (hn (Finset.mem_range.mpr (by omega))).elim
    rw [hsum, eulerGaugeCoeff_two_mul_even l n hl_le]
    have hi_pow : Complex.I ^ (l + l) * (-1 : ℂ) ^ l = 1 := by
      rw [← two_mul, pow_mul, Complex.I_sq, ← pow_add, ← two_mul, pow_mul]
      norm_num
    have hsqrt_pow : (Real.sqrt 2 : ℂ) ^ (2 * n) = (2 : ℂ) ^ n := by
      rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsqrt_pow]
    push_cast
    calc
      Complex.I ^ (l + l) / 2 ^ n *
          ((-1 : ℂ) ^ l * (↑(2 * l).factorial * ↑(2 * (n - l)).factorial /
            (↑l.factorial * ↑(n - l).factorial * ↑n.factorial)))
        = (Complex.I ^ (l + l) * (-1 : ℂ) ^ l) *
            (↑(2 * l).factorial * ↑(2 * (n - l)).factorial /
              (2 ^ n * ↑l.factorial * ↑(n - l).factorial * ↑n.factorial)) := by ring
      _ = ↑(l + l).factorial * ↑(2 * n - (l + l)).factorial /
            (2 ^ n * ↑l.factorial * ↑(n - l).factorial * ↑n.factorial) := by
          rw [hi_pow, one_mul, show 2 * l = l + l by omega,
            show 2 * (n - l) = 2 * n - (l + l) by omega]
  · rw [eulerianSubgraphWeight, ite_eq_right (fun h ↦ (Nat.not_even_iff_odd.mpr hm) h.1)]
    exact eulerGaugeWeight_eulerian_of_odd_hamming hm hle

/-- Binomial form of `eulerianSubgraphWeight n (2 * l)` for `l ≤ n`. -/
theorem eulerianSubgraphWeight_two_mul {n l : ℕ} (hl : l ≤ n) :
    eulerianSubgraphWeight n (2 * l) =
      (((2 * l).choose l * (2 * (n - l)).choose (n - l) : ℕ) : ℂ) /
        ((2 ^ n * n.choose l : ℕ) : ℂ) := by
  have hev : Even (2 * l) := even_two_mul l
  have hle : 2 * l ≤ 2 * n := by omega
  have hdiv : (2 * l) / 2 = l := by omega
  rw [eulerianSubgraphWeight, ite_eq_left ⟨hev, hle⟩, hdiv]
  have hc1 : (2 * l).choose l * l.factorial * l.factorial = (2 * l).factorial := by
    simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l by omega)
  have hc2 : (2 * (n - l)).choose (n - l) * (n - l).factorial * (n - l).factorial =
      (2 * (n - l)).factorial := by
    simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial (show n - l ≤ 2 * (n - l) by omega)
  have hc3 : n.choose l * l.factorial * (n - l).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hl
  have hd1 : ((2 ^ n * l.factorial * (n - l).factorial * n.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num))
      (Nat.factorial_ne_zero l)) (Nat.factorial_ne_zero (n - l))) (Nat.factorial_ne_zero n)
  have hd2 : ((2 ^ n * n.choose l : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.pos_iff_ne_zero.mp
      (Nat.choose_pos hl))
  rw [div_eq_div_iff hd1 hd2, show 2 * n - 2 * l = 2 * (n - l) by omega]
  have hnat : (2 * l).factorial * (2 * (n - l)).factorial * (2 ^ n * n.choose l) =
      (2 * l).choose l * (2 * (n - l)).choose (n - l) *
        (2 ^ n * l.factorial * (n - l).factorial * n.factorial) := by
    calc
      (2 * l).factorial * (2 * (n - l)).factorial * (2 ^ n * n.choose l)
        = ((2 * l).choose l * l.factorial * l.factorial) *
            ((2 * (n - l)).choose (n - l) * (n - l).factorial * (n - l).factorial) *
            (2 ^ n * n.choose l) := by rw [hc1, hc2]
      _ = (2 * l).choose l * (2 * (n - l)).choose (n - l) *
            (2 ^ n * l.factorial * (n - l).factorial *
              (n.choose l * l.factorial * (n - l).factorial)) := by ring
      _ = (2 * l).choose l * (2 * (n - l)).choose (n - l) *
            (2 ^ n * l.factorial * (n - l).factorial * n.factorial) := by rw [hc3]
  exact_mod_cast hnat

end HolographicTransform

end SimpleGraph
