/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.BandlimitedPoisson
public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.WhitneyMoment

import Mathlib.Basic.Denumerable

/-!
# Discrete Calderón–Zygmund Atomic Decomposition from Grand Maximal Control

Given `n ≥ 1`, `0 < p ≤ 1`, and `N : ℕ`, proves `PaperLib.exists_whitney_atomic_decomp`:
every lattice function `f : (Fin n → ℤ) → ℂ` whose discrete grand maximal function
`discreteGrandMaximalENorm N f` lies in `ℓ^p(ℤ^n)` decomposes into a pointwise-convergent
series `∑' r, lam r * a r j = f j` of discrete `(p, ∞, d_p)`-atoms with
`∑' r, ‖lam r‖ₑ ^ p ≤ C * ∑' j, discreteGrandMaximalENorm N f j ^ p`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Metric Set Finset

namespace PaperLib

section CZPieces

variable {n : ℕ}

/-! ### 1. Top-Level Calderón–Zygmund Building Blocks -/

private noncomputable def czWeight (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ)) (k : ℤ)
    (Q : (Fin n → ℤ) × ℕ) (j : Fin n → ℤ) : ℝ :=
  whitneyWeight d (Ω k) Q (MeasureTheory.latticeToEuclid j)

private noncomputable def czExtWeight (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ)) (k : ℤ)
    (j : Fin n → ℤ) : ℝ :=
  1 - ∑ Q ∈ whitneyCubes d (Ω k), czWeight d Ω k Q j

private noncomputable def czPolyProj (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (k : ℤ) (Q : (Fin n → ℤ) × ℕ) (h : (Fin n → ℤ) → ℂ) : (Fin n → ℤ) → ℂ :=
  if hQ : Q ∈ whitneyCubes d (Ω k) then whitneyPolyProj hn d (Ω k) hQ h else 0

private noncomputable def czMainPoly (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) (Q : (Fin n → ℤ) × ℕ) : (Fin n → ℤ) → ℂ :=
  czPolyProj hn d Ω k Q (fun j ↦ f j * (czWeight d Ω k Q j : ℂ))

private noncomputable def czBadPiece (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) (Q : (Fin n → ℤ) × ℕ) (j : Fin n → ℤ) : ℂ :=
  (f j - czMainPoly hn d Ω f k Q j) * (czWeight d Ω k Q j : ℂ)

private noncomputable def czGoodFn (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) (j : Fin n → ℤ) : ℂ :=
  f j - ∑ Q ∈ whitneyCubes d (Ω k), czBadPiece hn d Ω f k Q j

private noncomputable def czCrossPoly (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) (Q Q' : (Fin n → ℤ) × ℕ) : (Fin n → ℤ) → ℂ :=
  czPolyProj hn d Ω (k + 1) Q'
    (fun j ↦ czBadPiece hn d Ω f (k + 1) Q' j * (czWeight d Ω k Q j : ℂ))

private noncomputable def czExtPoly (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) (Q' : (Fin n → ℤ) × ℕ) : (Fin n → ℤ) → ℂ :=
  czPolyProj hn d Ω (k + 1) Q'
    (fun j ↦ czBadPiece hn d Ω f (k + 1) Q' j * (czExtWeight d Ω k j : ℂ))

private noncomputable def czAPiece (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) (Q : (Fin n → ℤ) × ℕ) (j : Fin n → ℤ) : ℂ :=
  czBadPiece hn d Ω f k Q j -
    ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
      (czBadPiece hn d Ω f (k + 1) Q' j * (czWeight d Ω k Q j : ℂ) -
        czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ))

private noncomputable def czBPiece (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) (Q' : (Fin n → ℤ) × ℕ) (j : Fin n → ℤ) : ℂ :=
  -(czBadPiece hn d Ω f (k + 1) Q' j * (czExtWeight d Ω k j : ℂ) -
      czExtPoly hn d Ω f k Q' j * (czWeight d Ω (k + 1) Q' j : ℂ))

/-! ### 2. Structural Properties of the Pieces -/

private lemma czWeight_nonneg (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (k : ℤ) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d (Ω k)) (j : Fin n → ℤ) :
    0 ≤ czWeight d Ω k Q j :=
  whitneyWeight_nonneg hn d (Ω k) hQ (MeasureTheory.latticeToEuclid j)

private lemma czWeight_le_one (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (k : ℤ) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d (Ω k)) (j : Fin n → ℤ) :
    czWeight d Ω k Q j ≤ 1 :=
  whitneyWeight_le_one hn d (Ω k) hQ (MeasureTheory.latticeToEuclid j)

private lemma czExtWeight_bounds (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (k : ℤ) (j : Fin n → ℤ) :
    0 ≤ czExtWeight d Ω k j ∧ czExtWeight d Ω k j ≤ 1 := by
  dsimp only [czExtWeight, czWeight]
  have hle := sum_whitneyWeight_le_one hn d (Ω k) (MeasureTheory.latticeToEuclid j)
  have hnn : 0 ≤ ∑ Q ∈ whitneyCubes d (Ω k),
      whitneyWeight d (Ω k) Q (MeasureTheory.latticeToEuclid j) :=
    Finset.sum_nonneg fun Q hQ ↦ whitneyWeight_nonneg hn d (Ω k) hQ _
  exact ⟨by linarith, by linarith⟩

private lemma czExtWeight_zero_on (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (k : ℤ) {j : Fin n → ℤ} (hj : j ∈ Ω k) : czExtWeight d Ω k j = 0 := by
  dsimp only [czExtWeight, czWeight]
  rw [sum_whitneyWeight_eq_one_of_mem hn d (Ω k) hj, sub_self]

private lemma cz_f_ext_bound (hn : 1 ≤ n) (d N : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ)
    (hmem_Ω : ∀ (k : ℤ) (j : Fin n → ℤ),
      j ∈ Ω k ↔ ENNReal.ofReal ((2 : ℝ) ^ k) < discreteGrandMaximalENorm N f j)
    (k : ℤ) (j : Fin n → ℤ) :
    ‖f j * (czExtWeight d Ω k j : ℂ)‖ ≤ (2 : ℝ) ^ k := by
  by_cases hj : j ∈ Ω k
  · rw [czExtWeight_zero_on hn d Ω k hj, Complex.ofReal_zero, mul_zero, norm_zero]; positivity
  · have hMf : ‖f j‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ k) := by
      have hnot : ¬ ENNReal.ofReal ((2 : ℝ) ^ k) < discreteGrandMaximalENorm N f j :=
        fun hlt ↦ hj ((hmem_Ω k j).mpr hlt)
      exact (enorm_le_discreteGrandMaximalENorm N f j).trans (not_lt.mp hnot)
    have hfj : ‖f j‖ ≤ (2 : ℝ) ^ k := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]; exact hMf
    have hψ := czExtWeight_bounds hn d Ω k j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hψ.1]
    nlinarith [norm_nonneg (f j)]

private lemma czBadPiece_moments (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d (Ω k))
    (β : Fin n → ℕ) (hβ : ∑ l : Fin n, β l ≤ d) :
    ∑ j ∈ supportCube d Q,
      MeasureTheory.latticeMultiPow j β * czBadPiece hn d Ω f k Q j = 0 := by
  have hrew : ∀ j : Fin n → ℤ, czBadPiece hn d Ω f k Q j =
      f j * (czWeight d Ω k Q j : ℂ) -
        whitneyPolyProj hn d (Ω k) hQ (fun i ↦ f i * (czWeight d Ω k Q i : ℂ)) j *
          (czWeight d Ω k Q j : ℂ) :=
    fun j ↦ by simp only [czBadPiece, czMainPoly, czPolyProj, hQ, ↓reduceDIte]; ring
  simp_rw [hrew]
  exact sum_sub_whitneyPolyProj_mul_weight_eq_zero hn d (Ω k) hQ _ hβ

private lemma czBadPiece_supp (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) (Q : (Fin n → ℤ) × ℕ) {j : Fin n → ℤ}
    (hj : j ∉ supportCube d Q) : czBadPiece hn d Ω f k Q j = 0 := by
  have hw0 : czWeight d Ω k Q j = 0 := by
    by_contra hne
    exact hj (mem_supportCube_of_whitneyWeight_ne_zero d (Ω k) Q hne)
  simp [czBadPiece, hw0]

private lemma czGoodFn_bound (hn : 1 ≤ n) (d N : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ)
    (hmem_Ω : ∀ (k : ℤ) (j : Fin n → ℤ),
      j ∈ Ω k ↔ ENNReal.ofReal ((2 : ℝ) ^ k) < discreteGrandMaximalENorm N f j)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hP_main_bd : ∀ (k : ℤ) (Q : (Fin n → ℤ) × ℕ), Q ∈ whitneyCubes d (Ω k) →
      ∀ j ∈ supportCube d Q, ‖czMainPoly hn d Ω f k Q j‖ ≤ C₁ * (2 : ℝ) ^ k)
    (k : ℤ) (j : Fin n → ℤ) :
    ‖czGoodFn hn d Ω f k j‖ ≤ (1 + 3 * (11 : ℝ) ^ n * C₁) * (2 : ℝ) ^ k := by
  have hg_rew : czGoodFn hn d Ω f k j =
      f j * (czExtWeight d Ω k j : ℂ) +
        ∑ Q ∈ whitneyCubes d (Ω k), czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ) := by
    dsimp only [czGoodFn, czBadPiece, czExtWeight]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast; ring
  rw [hg_rew]
  let S := (whitneyCubes d (Ω k)).filter fun Q ↦ czWeight d Ω k Q j ≠ 0
  have hS_card : (S.card : ℝ) ≤ 3 * (11 : ℝ) ^ n := by
    exact_mod_cast card_whitneyWeight_support_le hn d (Ω k) (MeasureTheory.latticeToEuclid j)
  have hsum_eq :
      ∑ Q ∈ whitneyCubes d (Ω k), czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ) =
      ∑ Q ∈ S, czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun Q hQ hnot ↦ ?_
    have h0 : czWeight d Ω k Q j = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hQ, hne⟩)
    simp [h0]
  have hsum_bd :
      ‖∑ Q ∈ whitneyCubes d (Ω k), czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ)‖ ≤
        (3 * (11 : ℝ) ^ n * C₁) * (2 : ℝ) ^ k := by
    rw [hsum_eq]
    calc
      ‖∑ Q ∈ S, czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ)‖
        ≤ ∑ Q ∈ S, ‖czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _Q ∈ S, (C₁ * (2 : ℝ) ^ k) := Finset.sum_le_sum fun Q hQ ↦ by
          have hQW : Q ∈ whitneyCubes d (Ω k) := (Finset.mem_filter.mp hQ).1
          have hne : czWeight d Ω k Q j ≠ 0 := (Finset.mem_filter.mp hQ).2
          have hj_in : j ∈ supportCube d Q :=
            mem_supportCube_of_whitneyWeight_ne_zero d (Ω k) Q hne
          have h1 := hP_main_bd k Q hQW j hj_in
          have h2 := czWeight_nonneg hn d Ω k hQW j
          have h3 := czWeight_le_one hn d Ω k hQW j
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
          nlinarith [norm_nonneg (czMainPoly hn d Ω f k Q j)]
      _ = (S.card : ℝ) * (C₁ * (2 : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (11 : ℝ) ^ n) * (C₁ * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = (3 * (11 : ℝ) ^ n * C₁) * (2 : ℝ) ^ k := by ring
  calc
    ‖f j * (czExtWeight d Ω k j : ℂ) +
        ∑ Q ∈ whitneyCubes d (Ω k), czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ)‖
      ≤ ‖f j * (czExtWeight d Ω k j : ℂ)‖ +
        ‖∑ Q ∈ whitneyCubes d (Ω k), czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ)‖ :=
          norm_add_le _ _
    _ ≤ (2 : ℝ) ^ k + (3 * (11 : ℝ) ^ n * C₁) * (2 : ℝ) ^ k :=
        add_le_add (cz_f_ext_bound hn d N Ω f hmem_Ω k j) hsum_bd
    _ = (1 + 3 * (11 : ℝ) ^ n * C₁) * (2 : ℝ) ^ k := by ring

private lemma czCrossPoly_sum_zero (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) {Q' : (Fin n → ℤ) × ℕ} (hQ' : Q' ∈ whitneyCubes d (Ω (k + 1)))
    (j : Fin n → ℤ) :
    (∑ Q ∈ whitneyCubes d (Ω k), czCrossPoly hn d Ω f k Q Q' j) +
      czExtPoly hn d Ω f k Q' j = 0 := by
  have h1 : ∑ Q ∈ whitneyCubes d (Ω k), czCrossPoly hn d Ω f k Q Q' j =
      whitneyPolyProj hn d (Ω (k + 1)) hQ'
        (fun i ↦ ∑ Q ∈ whitneyCubes d (Ω k),
          czBadPiece hn d Ω f (k + 1) Q' i * (czWeight d Ω k Q i : ℂ)) j := by
    have hsum := whitneyPolyProj_sum hn d (Ω (k + 1)) hQ' (whitneyCubes d (Ω k))
      (fun Q i ↦ czBadPiece hn d Ω f (k + 1) Q' i * (czWeight d Ω k Q i : ℂ)) j
    rw [hsum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    simp [czCrossPoly, czPolyProj, hQ']
  have h2 : czExtPoly hn d Ω f k Q' j =
      whitneyPolyProj hn d (Ω (k + 1)) hQ'
        (fun i ↦ czBadPiece hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ)) j := by
    simp [czExtPoly, czPolyProj, hQ']
  rw [h1, h2]
  let g2 : Fin 2 → (Fin n → ℤ) → ℂ := fun idx i ↦
    if idx = 0 then ∑ Q ∈ whitneyCubes d (Ω k),
      czBadPiece hn d Ω f (k + 1) Q' i * (czWeight d Ω k Q i : ℂ)
    else czBadPiece hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ)
  have hpair := whitneyPolyProj_sum hn d (Ω (k + 1)) hQ' (Finset.univ : Finset (Fin 2)) g2 j
  rw [Fin.sum_univ_two] at hpair
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [g2] at hpair
  simp only [↓reduceIte, h10] at hpair
  have htot : (fun i ↦ ∑ x : Fin 2,
      (if x = 0 then ∑ Q ∈ whitneyCubes d (Ω k),
          czBadPiece hn d Ω f (k + 1) Q' i * (czWeight d Ω k Q i : ℂ)
        else czBadPiece hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ))) =
      czBadPiece hn d Ω f (k + 1) Q' := by
    funext i
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, h10, ← Finset.mul_sum, czExtWeight]
    push_cast; ring
  rw [htot] at hpair
  rw [← hpair]
  have hzero := whitneyPolyProj_eq_zero_of_moments_zero hn d (Ω (k + 1)) hQ'
    (czBadPiece_moments hn d Ω f (k + 1) hQ')
  exact congrFun hzero j

private lemma cz_telescoping (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) (j : Fin n → ℤ) :
    (∑ Q ∈ whitneyCubes d (Ω k), czAPiece hn d Ω f k Q j) +
      (∑ Q' ∈ whitneyCubes d (Ω (k + 1)), czBPiece hn d Ω f k Q' j) =
      czGoodFn hn d Ω f (k + 1) j - czGoodFn hn d Ω f k j := by
  dsimp only [czAPiece, czBPiece, czGoodFn]
  simp_rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  have hswap :
      ∑ Q ∈ whitneyCubes d (Ω k), ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czBadPiece hn d Ω f (k + 1) Q' j * (czWeight d Ω k Q j : ℂ) =
      ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czBadPiece hn d Ω f (k + 1) Q' j *
          (∑ Q ∈ whitneyCubes d (Ω k), (czWeight d Ω k Q j : ℂ)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Q' _ ↦ (Finset.mul_sum _ _ _).symm
  have hswap2 :
      ∑ Q ∈ whitneyCubes d (Ω k), ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) =
      ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        (∑ Q ∈ whitneyCubes d (Ω k), czCrossPoly hn d Ω f k Q Q' j) *
          (czWeight d Ω (k + 1) Q' j : ℂ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Q' _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hswap, hswap2]
  have hpart :
      (∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czBadPiece hn d Ω f (k + 1) Q' j *
          ∑ Q ∈ whitneyCubes d (Ω k), (czWeight d Ω k Q j : ℂ)) +
      ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czBadPiece hn d Ω f (k + 1) Q' j * (czExtWeight d Ω k j : ℂ) =
      ∑ Q' ∈ whitneyCubes d (Ω (k + 1)), czBadPiece hn d Ω f (k + 1) Q' j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    dsimp only [czExtWeight]; push_cast; ring
  have hcancel :
      (∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        (∑ Q ∈ whitneyCubes d (Ω k), czCrossPoly hn d Ω f k Q Q' j) *
          (czWeight d Ω (k + 1) Q' j : ℂ)) +
      ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czExtPoly hn d Ω f k Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun Q' hQ' ↦ ?_
    rw [← add_mul, czCrossPoly_sum_zero hn d Ω f k hQ' j, zero_mul]
  linear_combination -hpart + hcancel

private lemma cz_nested_geom (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (hΩ_mono : ∀ k : ℤ, Ω (k + 1) ⊆ Ω k)
    (k : ℤ) {Q Q' : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d (Ω k))
    (hQ' : Q' ∈ whitneyCubes d (Ω (k + 1)))
    (hov : ∃ i : Fin n → ℤ, czWeight d Ω (k + 1) Q' i ≠ 0 ∧ czWeight d Ω k Q i ≠ 0) :
    Q'.2 ≤ Q.2 + 1 ∧
      supportCube d Q' ⊆
        MeasureTheory.discreteSymmCube (supportCenter d Q) (5 * dyadicSide d Q.2) := by
  obtain ⟨i, hi', hi⟩ := hov
  have hx' : ∀ l : Fin n,
      |(MeasureTheory.latticeToEuclid i).ofLp l - (dyadicCenter d Q'.1 Q'.2).ofLp l| ≤
        (3 / 4 : ℝ) * (dyadicSide d Q'.2 : ℝ) := fun l ↦
    (coord_lt_of_whitneyWeight_ne_zero d (Ω (k + 1)) Q' hi' l).le.trans
      (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Q'.2 : ℝ) by positivity])
  have hx : ∀ l : Fin n,
      |(MeasureTheory.latticeToEuclid i).ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| ≤
        (3 / 4 : ℝ) * (dyadicSide d Q.2 : ℝ) := fun l ↦
    (coord_lt_of_whitneyWeight_ne_zero d (Ω k) Q hi l).le.trans
      (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Q.2 : ℝ) by positivity])
  have hlev : Q'.2 ≤ Q.2 + 1 := whitney_nested_level_le hn d (hΩ_mono k) hQ' hQ hx' hx
  refine ⟨hlev, fun j hj ↦ ?_⟩
  rw [MeasureTheory.mem_discreteSymmCube_iff_abs]
  intro l
  have hL'_le : (dyadicSide d Q'.2 : ℝ) ≤ 2 * (dyadicSide d Q.2 : ℝ) := by
    have hnat : dyadicSide d Q'.2 ≤ 2 * dyadicSide d Q.2 := by
      rw [dyadicSide_def, dyadicSide_def]
      have : 2 ^ Q'.2 ≤ 2 * 2 ^ Q.2 := by
        calc
          2 ^ Q'.2 ≤ 2 ^ (Q.2 + 1) := Nat.pow_le_pow_right (by norm_num) hlev
          _ = 2 * 2 ^ Q.2 := by ring
      nlinarith
    exact_mod_cast hnat
  have hj' := MeasureTheory.mem_discreteSymmCube_iff_abs.mp (supportCube_def d Q' ▸ hj) l
  have hj'_r : |(j l : ℝ) - (dyadicCenter d Q'.1 Q'.2).ofLp l| ≤ (dyadicSide d Q'.2 : ℝ) := by
    have hhalf' : ((dyadicSide d Q'.2 / 2 : ℕ) : ℝ) = (dyadicSide d Q'.2 : ℝ) / 2 := by
      have : (2 : ℝ) * ((dyadicSide d Q'.2 / 2 : ℕ) : ℝ) = (dyadicSide d Q'.2 : ℝ) := by
        exact_mod_cast dyadicSide_even d Q'.2
      linarith
    have habs_r : |(j l : ℝ) - (supportCenter d Q' l : ℝ)| ≤ (dyadicSide d Q'.2 : ℝ) := by
      exact_mod_cast hj'
    rw [dyadicCenter_apply]
    simp only [supportCenter_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, hhalf'] at habs_r
    exact habs_r
  have hhalf : ((dyadicSide d Q.2 / 2 : ℕ) : ℝ) = (dyadicSide d Q.2 : ℝ) / 2 := by
    have : (2 : ℝ) * ((dyadicSide d Q.2 / 2 : ℕ) : ℝ) = (dyadicSide d Q.2 : ℝ) := by
      exact_mod_cast dyadicSide_even d Q.2
    linarith
  have h1 := abs_le.mp hj'_r
  have h2 := abs_le.mp (hx' l)
  have h3 := abs_le.mp (hx l)
  rw [MeasureTheory.latticeToEuclid_apply] at h2 h3
  have hL_nn : (0 : ℝ) ≤ (dyadicSide d Q.2 : ℝ) := by positivity
  have htot_r : |(j l : ℝ) - (supportCenter d Q l : ℝ)| ≤ (5 * dyadicSide d Q.2 : ℕ) := by
    simp only [supportCenter_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, hhalf,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [dyadicCenter_apply] at h3
    rw [abs_le]; constructor <;> linarith
  exact_mod_cast htot_r

private lemma czCrossPoly_eq_zero_of_disjoint (hn : 1 ≤ n) (d : ℕ)
    (Ω : ℤ → Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → ℂ) (k : ℤ)
    {Q Q' : (Fin n → ℤ) × ℕ} (hQ' : Q' ∈ whitneyCubes d (Ω (k + 1)))
    (hov : ∀ i : Fin n → ℤ, czWeight d Ω (k + 1) Q' i ≠ 0 → czWeight d Ω k Q i = 0) :
    (fun i : Fin n → ℤ ↦ czBadPiece hn d Ω f (k + 1) Q' i * (czWeight d Ω k Q i : ℂ)) = 0 ∧
      czCrossPoly hn d Ω f k Q Q' = 0 := by
  have hzero_fn : (fun i : Fin n → ℤ ↦
      czBadPiece hn d Ω f (k + 1) Q' i * (czWeight d Ω k Q i : ℂ)) = 0 := by
    funext i
    by_cases h1 : czWeight d Ω (k + 1) Q' i = 0
    · simp [czBadPiece, h1]
    · simp [hov i h1]
  refine ⟨hzero_fn, ?_⟩
  dsimp only [czCrossPoly, czPolyProj]
  simp only [hQ', ↓reduceDIte, hzero_fn]
  exact whitneyPolyProj_eq_zero_of_moments_zero hn d (Ω (k + 1)) hQ' (fun _ _ ↦ by simp)

private lemma czAPiece_supp (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (hΩ_mono : ∀ k : ℤ, Ω (k + 1) ⊆ Ω k)
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d (Ω k))
    (j : Fin n → ℤ)
    (hj : j ∉ MeasureTheory.discreteSymmCube (supportCenter d Q) (5 * dyadicSide d Q.2)) :
    czAPiece hn d Ω f k Q j = 0 := by
  have hj_not_Q : j ∉ supportCube d Q := fun hmem ↦ by
    apply hj
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs]
    intro l
    have h1 := MeasureTheory.mem_discreteSymmCube_iff_abs.mp (supportCube_def d Q ▸ hmem) l
    omega
  have hb0 : czBadPiece hn d Ω f k Q j = 0 := czBadPiece_supp hn d Ω f k Q hj_not_Q
  have hη0 : czWeight d Ω k Q j = 0 := by
    by_contra hne; exact hj_not_Q (mem_supportCube_of_whitneyWeight_ne_zero d (Ω k) Q hne)
  dsimp only [czAPiece]
  rw [hb0, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun Q' hQ' ↦ ?_
  rw [hη0, Complex.ofReal_zero, mul_zero, zero_sub, neg_eq_zero]
  by_cases hη'0 : czWeight d Ω (k + 1) Q' j = 0
  · simp [hη'0]
  · by_cases hov : ∃ i : Fin n → ℤ, czWeight d Ω (k + 1) Q' i ≠ 0 ∧ czWeight d Ω k Q i ≠ 0
    · have hj' : j ∈ supportCube d Q' :=
        mem_supportCube_of_whitneyWeight_ne_zero d (Ω (k + 1)) Q' hη'0
      exact False.elim (hj ((cz_nested_geom hn d Ω hΩ_mono k hQ hQ' hov).2 hj'))
    · push Not at hov
      simp [(czCrossPoly_eq_zero_of_disjoint hn d Ω f k hQ' hov).2]

private lemma czAPiece_moments (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (hΩ_mono : ∀ k : ℤ, Ω (k + 1) ⊆ Ω k)
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d (Ω k))
    (β : Fin n → ℕ) (hβ : ∑ l : Fin n, β l ≤ d) :
    ∑ j ∈ MeasureTheory.discreteSymmCube (supportCenter d Q) (5 * dyadicSide d Q.2),
      MeasureTheory.latticeMultiPow j β * czAPiece hn d Ω f k Q j = 0 := by
  let Qbig := MeasureTheory.discreteSymmCube (supportCenter d Q) (5 * dyadicSide d Q.2)
  have hQsub : supportCube d Q ⊆ Qbig := fun j hj ↦ by
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs]
    intro l
    have h1 := MeasureTheory.mem_discreteSymmCube_iff_abs.mp (supportCube_def d Q ▸ hj) l
    omega
  have hterm1 : ∑ j ∈ Qbig, MeasureTheory.latticeMultiPow j β * czBadPiece hn d Ω f k Q j = 0 := by
    rw [← Finset.sum_subset hQsub fun j _ hnot ↦ by
      rw [czBadPiece_supp hn d Ω f k Q hnot, mul_zero]]
    exact czBadPiece_moments hn d Ω f k hQ β hβ
  have hterm2 : ∀ Q' ∈ whitneyCubes d (Ω (k + 1)),
      ∑ j ∈ Qbig, MeasureTheory.latticeMultiPow j β *
        (czBadPiece hn d Ω f (k + 1) Q' j * (czWeight d Ω k Q j : ℂ) -
          czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ)) = 0 := fun Q' hQ' ↦ by
    by_cases hov : ∃ i : Fin n → ℤ, czWeight d Ω (k + 1) Q' i ≠ 0 ∧ czWeight d Ω k Q i ≠ 0
    · have hQ'sub : supportCube d Q' ⊆ Qbig := (cz_nested_geom hn d Ω hΩ_mono k hQ hQ' hov).2
      rw [← Finset.sum_subset hQ'sub fun j _ hnot ↦ by
        have hw0 : czWeight d Ω (k + 1) Q' j = 0 := by
          by_contra hne
          exact hnot (mem_supportCube_of_whitneyWeight_ne_zero d (Ω (k + 1)) Q' hne)
        simp [czBadPiece, hw0]]
      have hrew : ∀ j : Fin n → ℤ,
          czBadPiece hn d Ω f (k + 1) Q' j * (czWeight d Ω k Q j : ℂ) -
            czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) =
          czBadPiece hn d Ω f (k + 1) Q' j * (czWeight d Ω k Q j : ℂ) -
            whitneyPolyProj hn d (Ω (k + 1)) hQ'
              (fun i ↦ czBadPiece hn d Ω f (k + 1) Q' i * (czWeight d Ω k Q i : ℂ)) j *
                (czWeight d Ω (k + 1) Q' j : ℂ) :=
        fun j ↦ by simp [czCrossPoly, czPolyProj, hQ']
      simp_rw [hrew]
      exact sum_sub_whitneyPolyProj_mul_weight_eq_zero hn d (Ω (k + 1)) hQ' _ hβ
    · push Not at hov
      obtain ⟨hzero_fn, hP0⟩ := czCrossPoly_eq_zero_of_disjoint hn d Ω f k hQ' hov
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : czBadPiece hn d Ω f (k + 1) Q' j * (czWeight d Ω k Q j : ℂ) = 0 :=
        congrFun hzero_fn j
      simp [h0, hP0]
  dsimp only [czAPiece]
  simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, hterm1, zero_sub, neg_eq_zero]
  exact Finset.sum_eq_zero hterm2

private lemma czCrossPoly_bound (hn : 1 ≤ n) (d N : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (hΩ_mono : ∀ k : ℤ, Ω (k + 1) ⊆ Ω k) (f : (Fin n → ℤ) → ℂ)
    (hmem_Ω : ∀ (k : ℤ) (j : Fin n → ℤ),
      j ∈ Ω k ↔ ENNReal.ofReal ((2 : ℝ) ^ k) < discreteGrandMaximalENorm N f j)
    {Cw Cmom Cproj C₁ : ℝ} (hCw_pos : 0 < Cw) (hCmom_pos : 0 < Cmom)
    (hCproj_pos : 0 < Cproj) (hC₁_pos : 0 < C₁)
    (hCw : ∀ (d' : ℕ) (S : Finset (Fin n → ℤ)), ∀ Q ∈ whitneyCubes d' S, ∀ m ≤ N,
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ m (whitneyWeight d' S Q) x‖ ≤ Cw * (dyadicSide d' Q.2 : ℝ) ^ (-(m : ℝ)))
    (hCmom : ∀ (S : Finset (Fin n → ℤ)) (Q : (Fin n → ℤ) × ℕ), Q ∈ whitneyCubes d S →
      ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (Bg : ℝ), 0 ≤ Bg → ContDiff ℝ (⊤ : ℕ∞) g →
        (∀ m ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ m g x‖ ≤ Bg * (dyadicSide d Q.2 : ℝ) ^ (-(m : ℝ))) →
        ∀ (h : (Fin n → ℤ) → ℂ) (M₀ : ℝ), 0 ≤ M₀ →
          (∀ u ∉ S, discreteGrandMaximalENorm N h u ≤ ENNReal.ofReal M₀) →
          ∀ β ∈ polyIndexSet n d,
            ‖(((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ : ℂ) *
              ∑ j ∈ supportCube d Q,
                (h j * (whitneyWeight d S Q (MeasureTheory.latticeToEuclid j) : ℂ) *
                  (g (MeasureTheory.latticeToEuclid j) : ℂ)) *
                  (rescaledMonomial d Q β j : ℂ)‖ ≤ Cmom * Bg * M₀)
    (hCproj : ∀ (S : Finset (Fin n → ℤ)) (Q : (Fin n → ℤ) × ℕ) (hQ : Q ∈ whitneyCubes d S)
      (h : (Fin n → ℤ) → ℂ) (M : ℝ), 0 ≤ M →
      (∀ β ∈ polyIndexSet n d,
        ‖(((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ : ℂ) *
          ∑ i ∈ supportCube d Q, h i * (rescaledMonomial d Q β i : ℂ)‖ ≤ M) →
      ∀ j ∈ supportCube d Q, ‖whitneyPolyProj hn d S hQ h j‖ ≤ Cproj * M)
    (hP_main_bd : ∀ (k : ℤ) (Q : (Fin n → ℤ) × ℕ), Q ∈ whitneyCubes d (Ω k) →
      ∀ j ∈ supportCube d Q, ‖czMainPoly hn d Ω f k Q j‖ ≤ C₁ * (2 : ℝ) ^ k)
    (k : ℤ) {Q Q' : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d (Ω k))
    (hQ' : Q' ∈ whitneyCubes d (Ω (k + 1))) {j : Fin n → ℤ} (hj : j ∈ supportCube d Q') :
    ‖czCrossPoly hn d Ω f k Q Q' j‖ ≤
      Cproj * (Cmom * (Cw * (2 : ℝ) ^ N) * 2 + (3 : ℝ) ^ n * (2 : ℝ) ^ d * C₁ * 2) *
        (2 : ℝ) ^ k := by
  by_cases hov : ∃ i : Fin n → ℤ, czWeight d Ω (k + 1) Q' i ≠ 0 ∧ czWeight d Ω k Q i ≠ 0
  · have hlev : Q'.2 ≤ Q.2 + 1 := (cz_nested_geom hn d Ω hΩ_mono k hQ hQ' hov).1
    have hL_ratio : (dyadicSide d Q'.2 : ℝ) ≤ 2 * (dyadicSide d Q.2 : ℝ) := by
      have hnat : dyadicSide d Q'.2 ≤ 2 * dyadicSide d Q.2 := by
        rw [dyadicSide_def, dyadicSide_def]
        have : 2 ^ Q'.2 ≤ 2 * 2 ^ Q.2 := by
          calc
            2 ^ Q'.2 ≤ 2 ^ (Q.2 + 1) := Nat.pow_le_pow_right (by norm_num) hlev
            _ = 2 * 2 ^ Q.2 := by ring
        nlinarith
      exact_mod_cast hnat
    have hL'_pos : (0 : ℝ) < (dyadicSide d Q'.2 : ℝ) := by
      exact_mod_cast (by linarith [dyadicSide_pos d Q'.2] : 0 < dyadicSide d Q'.2)
    have hL_pos : (0 : ℝ) < (dyadicSide d Q.2 : ℝ) := by
      exact_mod_cast (by linarith [dyadicSide_pos d Q.2] : 0 < dyadicSide d Q.2)
    have hmom : ∀ β ∈ polyIndexSet n d,
        ‖(((dyadicCube d Q'.1 Q'.2).card : ℝ)⁻¹ : ℂ) *
          ∑ i ∈ supportCube d Q',
            (czBadPiece hn d Ω f (k + 1) Q' i * (czWeight d Ω k Q i : ℂ)) *
              (rescaledMonomial d Q' β i : ℂ)‖ ≤
          (Cmom * (Cw * (2 : ℝ) ^ N) * 2 + (3 : ℝ) ^ n * (2 : ℝ) ^ d * C₁ * 2) *
            (2 : ℝ) ^ k := fun β hβ ↦ by
      have hsplit : (((dyadicCube d Q'.1 Q'.2).card : ℝ)⁻¹ : ℂ) *
          ∑ i ∈ supportCube d Q',
            (czBadPiece hn d Ω f (k + 1) Q' i * (czWeight d Ω k Q i : ℂ)) *
              (rescaledMonomial d Q' β i : ℂ) =
          (((dyadicCube d Q'.1 Q'.2).card : ℝ)⁻¹ : ℂ) *
            ∑ i ∈ supportCube d Q',
              (f i * (czWeight d Ω (k + 1) Q' i : ℂ) * (czWeight d Ω k Q i : ℂ)) *
                (rescaledMonomial d Q' β i : ℂ) -
          (((dyadicCube d Q'.1 Q'.2).card : ℝ)⁻¹ : ℂ) *
            ∑ i ∈ supportCube d Q',
              (czMainPoly hn d Ω f (k + 1) Q' i * (czWeight d Ω (k + 1) Q' i : ℂ) *
                (czWeight d Ω k Q i : ℂ)) * (rescaledMonomial d Q' β i : ℂ) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [czBadPiece]; ring
      rw [hsplit]
      have hpart1 : ‖(((dyadicCube d Q'.1 Q'.2).card : ℝ)⁻¹ : ℂ) *
          ∑ i ∈ supportCube d Q',
            (f i * (czWeight d Ω (k + 1) Q' i : ℂ) * (czWeight d Ω k Q i : ℂ)) *
              (rescaledMonomial d Q' β i : ℂ)‖ ≤
          Cmom * (Cw * (2 : ℝ) ^ N) * (2 : ℝ) ^ (k + 1) := by
        refine hCmom (Ω (k + 1)) Q' hQ' (whitneyWeight d (Ω k) Q) (Cw * (2 : ℝ) ^ N)
          (by positivity) (contDiff_whitneyWeight d (Ω k) Q)
          (fun m hm x ↦ ?_) f ((2 : ℝ) ^ (k + 1)) (by positivity)
          (fun u hu ↦ not_lt.mp fun hlt ↦ hu ((hmem_Ω (k + 1) u).mpr hlt)) β hβ
        have hw_m := hCw d (Ω k) Q hQ m hm x
        have hpow : (dyadicSide d Q.2 : ℝ) ^ (-(m : ℝ)) ≤
            (2 : ℝ) ^ N * (dyadicSide d Q'.2 : ℝ) ^ (-(m : ℝ)) := by
          have h1 : (dyadicSide d Q.2 : ℝ) ^ (-(m : ℝ)) ≤
              ((dyadicSide d Q'.2 : ℝ) / 2) ^ (-(m : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
              (neg_nonpos.mpr (Nat.cast_nonneg m))
          have h2 : ((dyadicSide d Q'.2 : ℝ) / 2) ^ (-(m : ℝ)) =
              (2 : ℝ) ^ m * (dyadicSide d Q'.2 : ℝ) ^ (-(m : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hL'_pos.le (by norm_num),
              ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num),
              show (-1 : ℝ) * -(m : ℝ) = (m : ℝ) by ring, Real.rpow_natCast, mul_comm]
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hm) (by positivity))
        calc
          ‖iteratedFDeriv ℝ m (whitneyWeight d (Ω k) Q) x‖
            ≤ Cw * (dyadicSide d Q.2 : ℝ) ^ (-(m : ℝ)) := hw_m
          _ ≤ Cw * ((2 : ℝ) ^ N * (dyadicSide d Q'.2 : ℝ) ^ (-(m : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow hCw_pos.le
          _ = Cw * (2 : ℝ) ^ N * (dyadicSide d Q'.2 : ℝ) ^ (-(m : ℝ)) := by ring
      have hpart2 : ‖(((dyadicCube d Q'.1 Q'.2).card : ℝ)⁻¹ : ℂ) *
          ∑ i ∈ supportCube d Q',
            (czMainPoly hn d Ω f (k + 1) Q' i * (czWeight d Ω (k + 1) Q' i : ℂ) *
              (czWeight d Ω k Q i : ℂ)) * (rescaledMonomial d Q' β i : ℂ)‖ ≤
          (3 : ℝ) ^ n * (2 : ℝ) ^ d * (C₁ * (2 : ℝ) ^ (k + 1)) := by
        refine norm_moment_le_of_pointwise_bound d Q' (by positivity) (fun i hi ↦ ?_) hβ
        have h1 := hP_main_bd (k + 1) Q' hQ' i hi
        have h2 := czWeight_nonneg hn d Ω (k + 1) hQ' i
        have h3 := czWeight_le_one hn d Ω (k + 1) hQ' i
        have h4 := czWeight_nonneg hn d Ω k hQ i
        have h5 := czWeight_le_one hn d Ω k hQ i
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg h4]
        have h12 : ‖czMainPoly hn d Ω f (k + 1) Q' i‖ * czWeight d Ω (k + 1) Q' i ≤
            C₁ * (2 : ℝ) ^ (k + 1) := by
          nlinarith [norm_nonneg (czMainPoly hn d Ω f (k + 1) Q' i)]
        nlinarith [mul_nonneg (norm_nonneg (czMainPoly hn d Ω f (k + 1) Q' i)) h2]
      have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      calc
        ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ Cmom * (Cw * (2 : ℝ) ^ N) * (2 : ℝ) ^ (k + 1) +
              (3 : ℝ) ^ n * (2 : ℝ) ^ d * (C₁ * (2 : ℝ) ^ (k + 1)) :=
            add_le_add hpart1 hpart2
        _ = (Cmom * (Cw * (2 : ℝ) ^ N) * 2 + (3 : ℝ) ^ n * (2 : ℝ) ^ d * C₁ * 2) *
              (2 : ℝ) ^ k := by rw [h2k]; ring
    dsimp only [czCrossPoly, czPolyProj]
    simp only [hQ', ↓reduceDIte]
    exact (hCproj (Ω (k + 1)) Q' hQ' _ _ (by positivity) hmom j hj).trans_eq (by ring)
  · push Not at hov
    rw [(czCrossPoly_eq_zero_of_disjoint hn d Ω f k hQ' hov).2, Pi.zero_apply, norm_zero]
    positivity

private lemma czAPiece_norm (hn : 1 ≤ n) (d N : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ)
    (hmem_Ω : ∀ (k : ℤ) (j : Fin n → ℤ),
      j ∈ Ω k ↔ ENNReal.ofReal ((2 : ℝ) ^ k) < discreteGrandMaximalENorm N f j)
    {C₁ C_cross : ℝ} (hC₁ : 0 ≤ C₁) (hC_cross : 0 ≤ C_cross)
    (hP_main_bd : ∀ (k : ℤ) (Q : (Fin n → ℤ) × ℕ), Q ∈ whitneyCubes d (Ω k) →
      ∀ j ∈ supportCube d Q, ‖czMainPoly hn d Ω f k Q j‖ ≤ C₁ * (2 : ℝ) ^ k)
    (hP_cross_bd : ∀ (k : ℤ) {Q Q' : (Fin n → ℤ) × ℕ}, Q ∈ whitneyCubes d (Ω k) →
      Q' ∈ whitneyCubes d (Ω (k + 1)) →
      ∀ j ∈ supportCube d Q', ‖czCrossPoly hn d Ω f k Q Q' j‖ ≤ C_cross * (2 : ℝ) ^ k)
    (k : ℤ) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d (Ω k)) (j : Fin n → ℤ) :
    ‖czAPiece hn d Ω f k Q j‖ ≤
      (2 + C₁ + (3 * (11 : ℝ) ^ n) * (2 * C₁) + (3 * (11 : ℝ) ^ n) * C_cross) * (2 : ℝ) ^ k := by
  have hA_exp : czAPiece hn d Ω f k Q j =
      f j * (czExtWeight d Ω (k + 1) j : ℂ) * (czWeight d Ω k Q j : ℂ) -
      czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ) +
      (∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czMainPoly hn d Ω f (k + 1) Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) *
          (czWeight d Ω k Q j : ℂ)) +
      (∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ)) := by
    dsimp only [czAPiece, czBadPiece, czExtWeight]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 :
        ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
          f j * (czWeight d Ω (k + 1) Q' j : ℂ) * (czWeight d Ω k Q j : ℂ) =
        f j * (∑ Q' ∈ whitneyCubes d (Ω (k + 1)), (czWeight d Ω (k + 1) Q' j : ℂ)) *
          (czWeight d Ω k Q j : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1]; push_cast; ring
  rw [hA_exp]
  have hηQ_nn := czWeight_nonneg hn d Ω k hQ j
  have hηQ_le1 := czWeight_le_one hn d Ω k hQ j
  have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have ht1 : ‖f j * (czExtWeight d Ω (k + 1) j : ℂ) * (czWeight d Ω k Q j : ℂ)‖ ≤
      2 * (2 : ℝ) ^ k := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hηQ_nn]
    have hf1 := cz_f_ext_bound hn d N Ω f hmem_Ω (k + 1) j
    rw [h2k] at hf1
    nlinarith [norm_nonneg (f j * (czExtWeight d Ω (k + 1) j : ℂ))]
  have ht2 : ‖czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ)‖ ≤ C₁ * (2 : ℝ) ^ k := by
    by_cases h0 : czWeight d Ω k Q j = 0
    · rw [h0, Complex.ofReal_zero, mul_zero, norm_zero]; positivity
    · have hj_in : j ∈ supportCube d Q :=
        mem_supportCube_of_whitneyWeight_ne_zero d (Ω k) Q h0
      have h1 := hP_main_bd k Q hQ j hj_in
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hηQ_nn]
      nlinarith [norm_nonneg (czMainPoly hn d Ω f k Q j)]
  let S' := (whitneyCubes d (Ω (k + 1))).filter fun Q' ↦ czWeight d Ω (k + 1) Q' j ≠ 0
  have hS'_card : (S'.card : ℝ) ≤ 3 * (11 : ℝ) ^ n := by
    exact_mod_cast card_whitneyWeight_support_le hn d (Ω (k + 1))
      (MeasureTheory.latticeToEuclid j)
  have ht3 :
      ‖∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czMainPoly hn d Ω f (k + 1) Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) *
          (czWeight d Ω k Q j : ℂ)‖ ≤
      (3 * (11 : ℝ) ^ n) * (2 * C₁) * (2 : ℝ) ^ k := by
    have heq :
        ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
          czMainPoly hn d Ω f (k + 1) Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) *
            (czWeight d Ω k Q j : ℂ) =
        ∑ Q' ∈ S',
          czMainPoly hn d Ω f (k + 1) Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) *
            (czWeight d Ω k Q j : ℂ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun Q' hQ' hnot ↦ ?_
      have h0 : czWeight d Ω (k + 1) Q' j = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hQ', hne⟩)
      simp [h0]
    rw [heq]
    calc
      ‖∑ Q' ∈ S', czMainPoly hn d Ω f (k + 1) Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) *
            (czWeight d Ω k Q j : ℂ)‖
        ≤ ∑ Q' ∈ S', ‖czMainPoly hn d Ω f (k + 1) Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) *
            (czWeight d Ω k Q j : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _Q' ∈ S', (2 * C₁ * (2 : ℝ) ^ k) := Finset.sum_le_sum fun Q' hQ' ↦ by
          have hQ'W : Q' ∈ whitneyCubes d (Ω (k + 1)) := (Finset.mem_filter.mp hQ').1
          have hne : czWeight d Ω (k + 1) Q' j ≠ 0 := (Finset.mem_filter.mp hQ').2
          have hj' : j ∈ supportCube d Q' :=
            mem_supportCube_of_whitneyWeight_ne_zero d (Ω (k + 1)) Q' hne
          have h1 := hP_main_bd (k + 1) Q' hQ'W j hj'
          rw [h2k] at h1
          have h2 := czWeight_nonneg hn d Ω (k + 1) hQ'W j
          have h3 := czWeight_le_one hn d Ω (k + 1) hQ'W j
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg hηQ_nn]
          have h12 : ‖czMainPoly hn d Ω f (k + 1) Q' j‖ * czWeight d Ω (k + 1) Q' j ≤
              2 * C₁ * (2 : ℝ) ^ k := by
            nlinarith [norm_nonneg (czMainPoly hn d Ω f (k + 1) Q' j)]
          nlinarith [mul_nonneg (norm_nonneg (czMainPoly hn d Ω f (k + 1) Q' j)) h2]
      _ = (S'.card : ℝ) * (2 * C₁ * (2 : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (11 : ℝ) ^ n) * (2 * C₁ * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hS'_card (by positivity)
      _ = (3 * (11 : ℝ) ^ n) * (2 * C₁) * (2 : ℝ) ^ k := by ring
  have ht4 :
      ‖∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ)‖ ≤
      (3 * (11 : ℝ) ^ n) * C_cross * (2 : ℝ) ^ k := by
    have heq :
        ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
          czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) =
        ∑ Q' ∈ S', czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun Q' hQ' hnot ↦ ?_
      have h0 : czWeight d Ω (k + 1) Q' j = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hQ', hne⟩)
      simp [h0]
    rw [heq]
    calc
      ‖∑ Q' ∈ S', czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ)‖
        ≤ ∑ Q' ∈ S', ‖czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _Q' ∈ S', (C_cross * (2 : ℝ) ^ k) := Finset.sum_le_sum fun Q' hQ' ↦ by
          have hQ'W : Q' ∈ whitneyCubes d (Ω (k + 1)) := (Finset.mem_filter.mp hQ').1
          have hne : czWeight d Ω (k + 1) Q' j ≠ 0 := (Finset.mem_filter.mp hQ').2
          have hj' : j ∈ supportCube d Q' :=
            mem_supportCube_of_whitneyWeight_ne_zero d (Ω (k + 1)) Q' hne
          have h1 := hP_cross_bd k hQ hQ'W j hj'
          have h2 := czWeight_nonneg hn d Ω (k + 1) hQ'W j
          have h3 := czWeight_le_one hn d Ω (k + 1) hQ'W j
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
          nlinarith [norm_nonneg (czCrossPoly hn d Ω f k Q Q' j)]
      _ = (S'.card : ℝ) * (C_cross * (2 : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (11 : ℝ) ^ n) * (C_cross * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hS'_card (by positivity)
      _ = (3 * (11 : ℝ) ^ n) * C_cross * (2 : ℝ) ^ k := by ring
  have htri1 := norm_add_le
    (f j * (czExtWeight d Ω (k + 1) j : ℂ) * (czWeight d Ω k Q j : ℂ) -
      czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ) +
      ∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
        czMainPoly hn d Ω f (k + 1) Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) *
          (czWeight d Ω k Q j : ℂ))
    (∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
      czCrossPoly hn d Ω f k Q Q' j * (czWeight d Ω (k + 1) Q' j : ℂ))
  have htri2 := norm_add_le
    (f j * (czExtWeight d Ω (k + 1) j : ℂ) * (czWeight d Ω k Q j : ℂ) -
      czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ))
    (∑ Q' ∈ whitneyCubes d (Ω (k + 1)),
      czMainPoly hn d Ω f (k + 1) Q' j * (czWeight d Ω (k + 1) Q' j : ℂ) *
        (czWeight d Ω k Q j : ℂ))
  have htri3 := norm_sub_le
    (f j * (czExtWeight d Ω (k + 1) j : ℂ) * (czWeight d Ω k Q j : ℂ))
    (czMainPoly hn d Ω f k Q j * (czWeight d Ω k Q j : ℂ))
  linarith

private lemma czBPiece_supp (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) (Q' : (Fin n → ℤ) × ℕ) {j : Fin n → ℤ}
    (hj : j ∉ supportCube d Q') : czBPiece hn d Ω f k Q' j = 0 := by
  have hw0 : czWeight d Ω (k + 1) Q' j = 0 := by
    by_contra hne
    exact hj (mem_supportCube_of_whitneyWeight_ne_zero d (Ω (k + 1)) Q' hne)
  simp [czBPiece, czBadPiece, hw0]

private lemma czBPiece_moments (hn : 1 ≤ n) (d : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ) (k : ℤ) {Q' : (Fin n → ℤ) × ℕ} (hQ' : Q' ∈ whitneyCubes d (Ω (k + 1)))
    (β : Fin n → ℕ) (hβ : ∑ l : Fin n, β l ≤ d) :
    ∑ j ∈ supportCube d Q',
      MeasureTheory.latticeMultiPow j β * czBPiece hn d Ω f k Q' j = 0 := by
  have hrew : ∀ j : Fin n → ℤ, MeasureTheory.latticeMultiPow j β * czBPiece hn d Ω f k Q' j =
      -(MeasureTheory.latticeMultiPow j β *
        (czBadPiece hn d Ω f (k + 1) Q' j * (czExtWeight d Ω k j : ℂ) -
          whitneyPolyProj hn d (Ω (k + 1)) hQ'
            (fun i ↦ czBadPiece hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ)) j *
              (czWeight d Ω (k + 1) Q' j : ℂ))) :=
    fun j ↦ by simp only [czBPiece, czExtPoly, czPolyProj, hQ', ↓reduceDIte, mul_neg]
  simp_rw [hrew, Finset.sum_neg_distrib, neg_eq_zero]
  exact sum_sub_whitneyPolyProj_mul_weight_eq_zero hn d (Ω (k + 1)) hQ' _ hβ

private lemma czBPiece_norm (hn : 1 ≤ n) (d N : ℕ) (Ω : ℤ → Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → ℂ)
    (hmem_Ω : ∀ (k : ℤ) (j : Fin n → ℤ),
      j ∈ Ω k ↔ ENNReal.ofReal ((2 : ℝ) ^ k) < discreteGrandMaximalENorm N f j)
    {Cproj C₁ : ℝ} (hCproj_pos : 0 < Cproj) (hC₁_pos : 0 < C₁)
    (hCproj : ∀ (S : Finset (Fin n → ℤ)) (Q : (Fin n → ℤ) × ℕ) (hQ : Q ∈ whitneyCubes d S)
      (h : (Fin n → ℤ) → ℂ) (M : ℝ), 0 ≤ M →
      (∀ β ∈ polyIndexSet n d,
        ‖(((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ : ℂ) *
          ∑ i ∈ supportCube d Q, h i * (rescaledMonomial d Q β i : ℂ)‖ ≤ M) →
      ∀ j ∈ supportCube d Q, ‖whitneyPolyProj hn d S hQ h j‖ ≤ Cproj * M)
    (hP_main_bd : ∀ (k : ℤ) (Q : (Fin n → ℤ) × ℕ), Q ∈ whitneyCubes d (Ω k) →
      ∀ j ∈ supportCube d Q, ‖czMainPoly hn d Ω f k Q j‖ ≤ C₁ * (2 : ℝ) ^ k)
    (k : ℤ) {Q' : (Fin n → ℤ) × ℕ} (hQ' : Q' ∈ whitneyCubes d (Ω (k + 1))) (j : Fin n → ℤ) :
    ‖czBPiece hn d Ω f k Q' j‖ ≤
      (1 + 2 * C₁ + Cproj * ((3 : ℝ) ^ n * (2 : ℝ) ^ d * (1 + 2 * C₁))) * (2 : ℝ) ^ k := by
  have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hbψ_bd : ∀ i ∈ supportCube d Q',
      ‖czBadPiece hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ)‖ ≤
        (1 + 2 * C₁) * (2 : ℝ) ^ k := fun i hi ↦ by
    have hrew : czBadPiece hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ) =
        (f i * (czExtWeight d Ω k i : ℂ) -
          czMainPoly hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ)) *
            (czWeight d Ω (k + 1) Q' i : ℂ) := by
      dsimp only [czBadPiece]; ring
    rw [hrew]
    have h1 := cz_f_ext_bound hn d N Ω f hmem_Ω k i
    have h2 := hP_main_bd (k + 1) Q' hQ' i hi
    rw [h2k] at h2
    have hψ := czExtWeight_bounds hn d Ω k i
    have hη_nn := czWeight_nonneg hn d Ω (k + 1) hQ' i
    have hη_le1 := czWeight_le_one hn d Ω (k + 1) hQ' i
    have hPψ : ‖czMainPoly hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ)‖ ≤
        2 * C₁ * (2 : ℝ) ^ k := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hψ.1]
      nlinarith [norm_nonneg (czMainPoly hn d Ω f (k + 1) Q' i)]
    have hsub : ‖f i * (czExtWeight d Ω k i : ℂ) -
        czMainPoly hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ)‖ ≤
        (1 + 2 * C₁) * (2 : ℝ) ^ k := by
      have := norm_sub_le (f i * (czExtWeight d Ω k i : ℂ))
        (czMainPoly hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ))
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη_nn]
    nlinarith [norm_nonneg (f i * (czExtWeight d Ω k i : ℂ) -
      czMainPoly hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ))]
  by_cases hj_in : j ∈ supportCube d Q'
  · have hmom : ∀ β ∈ polyIndexSet n d,
        ‖(((dyadicCube d Q'.1 Q'.2).card : ℝ)⁻¹ : ℂ) *
          ∑ i ∈ supportCube d Q',
            (czBadPiece hn d Ω f (k + 1) Q' i * (czExtWeight d Ω k i : ℂ)) *
              (rescaledMonomial d Q' β i : ℂ)‖ ≤
          (3 : ℝ) ^ n * (2 : ℝ) ^ d * ((1 + 2 * C₁) * (2 : ℝ) ^ k) := fun β hβ ↦
      norm_moment_le_of_pointwise_bound d Q' (by positivity) hbψ_bd hβ
    have hPext_bd : ‖czExtPoly hn d Ω f k Q' j‖ ≤
        Cproj * ((3 : ℝ) ^ n * (2 : ℝ) ^ d * (1 + 2 * C₁)) * (2 : ℝ) ^ k := by
      dsimp only [czExtPoly, czPolyProj]
      simp only [hQ', ↓reduceDIte]
      exact (hCproj (Ω (k + 1)) Q' hQ' _ _ (by positivity) hmom j hj_in).trans_eq (by ring)
    have hη_nn := czWeight_nonneg hn d Ω (k + 1) hQ' j
    have hη_le1 := czWeight_le_one hn d Ω (k + 1) hQ' j
    dsimp only [czBPiece]
    rw [norm_neg]
    have htri := norm_sub_le (czBadPiece hn d Ω f (k + 1) Q' j * (czExtWeight d Ω k j : ℂ))
      (czExtPoly hn d Ω f k Q' j * (czWeight d Ω (k + 1) Q' j : ℂ))
    have h2 : ‖czExtPoly hn d Ω f k Q' j * (czWeight d Ω (k + 1) Q' j : ℂ)‖ ≤
        Cproj * ((3 : ℝ) ^ n * (2 : ℝ) ^ d * (1 + 2 * C₁)) * (2 : ℝ) ^ k := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη_nn]
      nlinarith [norm_nonneg (czExtPoly hn d Ω f k Q' j)]
    have h1 := hbψ_bd j hj_in
    linarith
  · rw [czBPiece_supp hn d Ω f k Q' hj_in, norm_zero]; positivity

end CZPieces

/-! ### 3. Main Calderón–Zygmund Atomic Decomposition Theorem -/

section MainTheorem

private lemma rpow_card_scale_le {C K p : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hp : 0 < p)
    (k : ℤ) {c m : ℕ} (hc : 0 < c) (hcm : (c : ℝ) ≤ K * (m : ℝ)) :
    ‖((C * (2 : ℝ) ^ k * (c : ℝ) ^ (1 / p) : ℝ) : ℂ)‖ₑ ^ p ≤
      ENNReal.ofReal (C ^ p * K) * (ENNReal.ofReal ((2 : ℝ) ^ k) ^ p * (m : ℝ≥0∞)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC.le h2k_pos.le,
    ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg h2k_pos.le hp.le,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul := mul_le_mul_of_nonneg_left hcm
    (show 0 ≤ C ^ p * ((2 : ℝ) ^ k) ^ p by positivity)
  linarith

private lemma cz_tsum_pieceIdx_eq {n : ℕ} (hn : 1 ≤ n) (d N : ℕ)
    (Ω : ℤ → Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → ℂ)
    (hmem_Ω : ∀ (k : ℤ) (j : Fin n → ℤ),
      j ∈ Ω k ↔ ENNReal.ofReal ((2 : ℝ) ^ k) < discreteGrandMaximalENorm N f j)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hP_main_bd : ∀ (k : ℤ) (Q : (Fin n → ℤ) × ℕ), Q ∈ whitneyCubes d (Ω k) →
      ∀ j ∈ supportCube d Q, ‖czMainPoly hn d Ω f k Q j‖ ≤ C₁ * (2 : ℝ) ^ k)
    (K_max : ℤ) (hg_top : ∀ j : Fin n → ℤ, czGoodFn hn d Ω f K_max j = f j)
    (j : Fin n → ℤ)
    (pieceIdx : ℕ × (((Fin n → ℤ) × ℕ) ⊕ ((Fin n → ℤ) × ℕ)) → (Fin n → ℤ) → ℂ)
    (hpiece_inl : ∀ m Q, pieceIdx (m, Sum.inl Q) =
      if Q ∈ whitneyCubes d (Ω (K_max - 1 - (m : ℤ))) then
        czAPiece hn d Ω f (K_max - 1 - (m : ℤ)) Q else 0)
    (hpiece_inr : ∀ m Q', pieceIdx (m, Sum.inr Q') =
      if Q' ∈ whitneyCubes d (Ω (K_max - 1 - (m : ℤ) + 1)) then
        czBPiece hn d Ω f (K_max - 1 - (m : ℤ)) Q' else 0)
    (hsumm_idx : Summable (fun x ↦ pieceIdx x j)) :
    (∑' x, pieceIdx x j) = f j := by
  let kOf : ℕ → ℤ := fun m ↦ K_max - 1 - (m : ℤ)
  have hinner : ∀ m : ℕ,
      (∑' s : ((Fin n → ℤ) × ℕ) ⊕ ((Fin n → ℤ) × ℕ), pieceIdx (m, s) j) =
        czGoodFn hn d Ω f (kOf m + 1) j - czGoodFn hn d Ω f (kOf m) j := fun m ↦ by
    have hsm_l : Summable (fun Q : (Fin n → ℤ) × ℕ ↦ pieceIdx (m, Sum.inl Q) j) :=
      summable_of_ne_finset_zero (s := whitneyCubes d (Ω (kOf m))) fun Q hQ ↦ by
        rw [hpiece_inl m Q]; simp [kOf, hQ]
    have hsm_r : Summable (fun Q' : (Fin n → ℤ) × ℕ ↦ pieceIdx (m, Sum.inr Q') j) :=
      summable_of_ne_finset_zero (s := whitneyCubes d (Ω (kOf m + 1))) fun Q' hQ' ↦ by
        rw [hpiece_inr m Q']; simp [kOf, hQ']
    rw [Summable.tsum_sum (f := fun s ↦ pieceIdx (m, s) j) hsm_l hsm_r,
      tsum_eq_sum (s := whitneyCubes d (Ω (kOf m))) fun Q hQ ↦ by
        rw [hpiece_inl m Q]; simp [kOf, hQ],
      tsum_eq_sum (s := whitneyCubes d (Ω (kOf m + 1))) fun Q' hQ' ↦ by
        rw [hpiece_inr m Q']; simp [kOf, hQ']]
    have hl_eq : ∑ Q ∈ whitneyCubes d (Ω (kOf m)), pieceIdx (m, Sum.inl Q) j =
        ∑ Q ∈ whitneyCubes d (Ω (kOf m)), czAPiece hn d Ω f (kOf m) Q j :=
      Finset.sum_congr rfl fun Q hQ ↦ by rw [hpiece_inl m Q]; simp [kOf, hQ]
    have hr_eq : ∑ Q' ∈ whitneyCubes d (Ω (kOf m + 1)), pieceIdx (m, Sum.inr Q') j =
        ∑ Q' ∈ whitneyCubes d (Ω (kOf m + 1)), czBPiece hn d Ω f (kOf m) Q' j :=
      Finset.sum_congr rfl fun Q' hQ' ↦ by rw [hpiece_inr m Q']; simp [kOf, hQ']
    rw [hl_eq, hr_eq, cz_telescoping hn d Ω f (kOf m) j]
  have hsigma : HasSum
      (fun p : Σ _ : ℕ, ((Fin n → ℤ) × ℕ) ⊕ ((Fin n → ℤ) × ℕ) ↦ pieceIdx (p.1, p.2) j)
      (∑' x, pieceIdx x j) :=
    (Equiv.sigmaEquivProd _ _).hasSum_iff.mpr hsumm_idx.hasSum
  have hhas_m : HasSum
      (fun m : ℕ ↦ czGoodFn hn d Ω f (kOf m + 1) j - czGoodFn hn d Ω f (kOf m) j)
      (∑' x, pieceIdx x j) :=
    hsigma.sigma fun m ↦ hinner m ▸ (hsumm_idx.prod_factor m).hasSum
  have htend1 : Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.range M,
        (czGoodFn hn d Ω f (kOf m + 1) j - czGoodFn hn d Ω f (kOf m) j))
      Filter.atTop (𝓝 (∑' x, pieceIdx x j)) :=
    hhas_m.tendsto_sum_nat
  have hpartial : ∀ M : ℕ,
      ∑ m ∈ Finset.range M,
        (czGoodFn hn d Ω f (kOf m + 1) j - czGoodFn hn d Ω f (kOf m) j) =
        f j - czGoodFn hn d Ω f (K_max - (M : ℤ)) j := fun M ↦ by
    induction M with
    | zero => simp [hg_top j]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hk1 : kOf M + 1 = K_max - (M : ℤ) := by dsimp only [kOf]; omega
      have hk2 : kOf M = K_max - ((M + 1 : ℕ) : ℤ) := by dsimp only [kOf]; push_cast; omega
      rw [hk1, hk2]; ring
  have htend2 : Filter.Tendsto (fun M : ℕ ↦ f j - czGoodFn hn d Ω f (K_max - (M : ℤ)) j)
      Filter.atTop (𝓝 (f j)) := by
    have hg0 : Filter.Tendsto (fun M : ℕ ↦ czGoodFn hn d Ω f (K_max - (M : ℤ)) j)
        Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun M ↦ czGoodFn_bound hn d N Ω f hmem_Ω hC₁_nn hP_main_bd (K_max - (M : ℤ)) j) ?_
      have hrew :
          (fun M : ℕ ↦ (1 + 3 * (11 : ℝ) ^ n * C₁) * (2 : ℝ) ^ (K_max - (M : ℤ))) =
          fun M : ℕ ↦ ((1 + 3 * (11 : ℝ) ^ n * C₁) * (2 : ℝ) ^ K_max) * ((1 / 2 : ℝ) ^ M) := by
        funext M
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv,
          one_div, inv_pow, ← mul_assoc]
      rw [hrew]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
          ((1 + 3 * (11 : ℝ) ^ n * C₁) * (2 : ℝ) ^ K_max)
    simpa using tendsto_const_nhds.sub hg0
  simp_rw [hpartial] at htend1
  exact tendsto_nhds_unique htend1 htend2

/-- Discrete Calderón–Zygmund atomic decomposition from grand maximal `ℓ^p` control:
for `n ≥ 1`, `0 < p ≤ 1`, and `N : ℕ`, there exists `C > 0` depending only on `n, p, N` such that
every `f : (Fin n → ℤ) → ℂ` with `∑' j, discreteGrandMaximalENorm N f j ^ p < ⊤` decomposes into
discrete `(p, ∞, d_p)`-atoms `a r` and scalars `lam r` with
`∑' r, ‖lam r‖ₑ ^ p ≤ ENNReal.ofReal C * ∑' j, discreteGrandMaximalENorm N f j ^ p` and
`HasSum (fun r ↦ lam r * a r j) (f j)` for every `j : Fin n → ℤ`. -/
public theorem exists_whitney_atomic_decomp {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ f : (Fin n → ℤ) → ℂ,
      (∑' j : Fin n → ℤ, discreteGrandMaximalENorm N f j ^ p) < ⊤ →
      ∃ (k₀ : ℕ → Fin n → ℤ) (m : ℕ → ℕ) (a : ℕ → (Fin n → ℤ) → ℂ) (lam : ℕ → ℂ),
        (∀ r : ℕ, MeasureTheory.IsDiscreteAtom p (k₀ r) (m r) (a r)) ∧
        (∑' r : ℕ, ‖lam r‖ₑ ^ p) ≤
          ENNReal.ofReal C * ∑' j : Fin n → ℤ, discreteGrandMaximalENorm N f j ^ p ∧
        (∀ j : Fin n → ℤ, HasSum (fun r : ℕ ↦ lam r * a r j) (f j)) := by
  let d : ℕ := MeasureTheory.discreteAtomOrder n p
  obtain ⟨Cw, hCw_pos, hCw⟩ := exists_norm_iteratedFDeriv_whitneyWeight_le n N hn
  obtain ⟨Cmom, hCmom_pos, hCmom⟩ := exists_whitney_weighted_moment_bound n d N hn
  obtain ⟨Cproj, hCproj_pos, hCproj⟩ := exists_norm_whitneyPolyProj_le n d hn
  let C₁ : ℝ := Cproj * (Cmom * 1)
  have hC₁_pos : 0 < C₁ := by positivity
  let C_cross : ℝ :=
    Cproj * (Cmom * (Cw * (2 : ℝ) ^ N) * 2 + (3 : ℝ) ^ n * (2 : ℝ) ^ d * C₁ * 2)
  have hC_cross_pos : 0 < C_cross := by positivity
  let C_A : ℝ := 2 + C₁ + (3 * (11 : ℝ) ^ n) * (2 * C₁) + (3 * (11 : ℝ) ^ n) * C_cross
  have hC_A_pos : 0 < C_A := by positivity
  let C_B : ℝ := 1 + 2 * C₁ + Cproj * ((3 : ℝ) ^ n * (2 : ℝ) ^ d * (1 + 2 * C₁))
  have hC_B_pos : 0 < C_B := by positivity
  let C_atom : ℝ := max C_A C_B
  have hC_atom_pos : 0 < C_atom := lt_max_of_lt_left hC_A_pos
  have h2p_lt1 : (2 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by norm_num) hp₀)
  let C_geo : ℝ := (1 - (2 : ℝ) ^ (-p))⁻¹
  have hC_geo_pos : 0 < C_geo := inv_pos.mpr (by linarith)
  let C_total : ℝ :=
    C_atom ^ p * ((11 : ℝ) ^ n + (3 : ℝ) ^ n) * ((3 * baseScale d : ℝ) ^ n) * C_geo + 1
  have hC_total_pos : 0 < C_total := by positivity
  let Idx := ℕ × (((Fin n → ℤ) × ℕ) ⊕ ((Fin n → ℤ) × ℕ))
  obtain ⟨hden⟩ := nonempty_denumerable Idx
  let e : ℕ ≃ Idx := (@Denumerable.eqv Idx hden).symm
  refine ⟨C_total, hC_total_pos, fun f hM_lt ↦ ?_⟩
  let M : (Fin n → ℤ) → ℝ≥0∞ := discreteGrandMaximalENorm N f
  -- 1. Finite level sets Ω k = {j | 2^k < M j} and upper cutoff K_max
  have hΩ_fin : ∀ k : ℤ,
      Set.Finite {j : Fin n → ℤ | ENNReal.ofReal ((2 : ℝ) ^ k) < M j} := fun k ↦ by
    by_contra hinf
    have hinf_set : Set.Infinite {j : Fin n → ℤ | ENNReal.ofReal ((2 : ℝ) ^ k) < M j} := hinf
    let c0 : ℝ := ((2 : ℝ) ^ k) ^ p
    have hc0_pos : 0 < c0 := by positivity
    let K : ℕ := Nat.ceil ((∑' j, M j ^ p).toReal / c0) + 1
    obtain ⟨s, hs_sub, hs_card⟩ := hinf_set.exists_subset_card_eq K
    have hsum_ge : (K : ℝ≥0∞) * ENNReal.ofReal c0 ≤ ∑' j, M j ^ p := by
      calc
        (K : ℝ≥0∞) * ENNReal.ofReal c0
          = ∑ _j ∈ s, ENNReal.ofReal c0 := by rw [Finset.sum_const, hs_card, nsmul_eq_mul]
        _ ≤ ∑ j ∈ s, M j ^ p := Finset.sum_le_sum fun j hj ↦ by
            have hlt : ENNReal.ofReal ((2 : ℝ) ^ k) < M j := hs_sub hj
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le]
            exact ENNReal.rpow_le_rpow hlt.le hp₀.le
        _ ≤ ∑' j, M j ^ p := sum_le_tsum s
    have hle_real : (K : ℝ) * c0 ≤ (∑' j, M j ^ p).toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hM_lt.ne, ENNReal.ofReal_mul (Nat.cast_nonneg K),
        ENNReal.ofReal_natCast]
      exact hsum_ge
    have hgt_real : (∑' j, M j ^ p).toReal < (K : ℝ) * c0 := by
      have hceil : (∑' j, M j ^ p).toReal / c0 ≤
          (Nat.ceil ((∑' j, M j ^ p).toReal / c0) : ℝ) := Nat.le_ceil _
      have hK_gt : (∑' j, M j ^ p).toReal / c0 < (K : ℝ) := by
        dsimp only [K]; push_cast; linarith
      exact (div_lt_iff₀ hc0_pos).mp hK_gt
    linarith
  let Ω : ℤ → Finset (Fin n → ℤ) := fun k ↦ (hΩ_fin k).toFinset
  have hmem_Ω : ∀ (k : ℤ) (j : Fin n → ℤ),
      j ∈ Ω k ↔ ENNReal.ofReal ((2 : ℝ) ^ k) < discreteGrandMaximalENorm N f j := fun k j ↦ by
    simp [Ω, M]
  have hΩ_mono : ∀ k : ℤ, Ω (k + 1) ⊆ Ω k := fun k j hj ↦ by
    rw [hmem_Ω] at hj ⊢
    exact (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (by omega))).trans_lt hj
  let K_max : ℤ := Int.ofNat (Nat.ceil (((∑' j, M j ^ p).toReal + 1) ^ p⁻¹) + 1)
  have hΩ_top_empty : Ω K_max = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [hmem_Ω] at hj
    have hMj_le : M j ^ p ≤ ∑' i, M i ^ p := le_tsum (fun i ↦ M i ^ p) j
    have h2K_gt : ((∑' i, M i ^ p).toReal + 1) < ((2 : ℝ) ^ K_max) ^ p := by
      let m0 : ℕ := Nat.ceil (((∑' i, M i ^ p).toReal + 1) ^ p⁻¹) + 1
      have h1 : (((∑' i, M i ^ p).toReal + 1) ^ p⁻¹) < (m0 : ℝ) := by
        have := Nat.le_ceil (((∑' i, M i ^ p).toReal + 1) ^ p⁻¹)
        dsimp only [m0]; push_cast; linarith
      have h2 : (m0 : ℝ) < (2 : ℝ) ^ m0 := by exact_mod_cast Nat.lt_two_pow_self
      have h3 : (((∑' i, M i ^ p).toReal + 1) ^ p⁻¹) < (2 : ℝ) ^ K_max := by
        have hKeq : (2 : ℝ) ^ K_max = (2 : ℝ) ^ m0 := by
          dsimp only [K_max, m0]; exact zpow_natCast (2 : ℝ) m0
        rw [hKeq]; linarith
      have h4 := Real.rpow_lt_rpow (by positivity) h3 hp₀
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp₀.ne', Real.rpow_one] at h4
    have hlt_pow : ENNReal.ofReal ((2 : ℝ) ^ K_max) ^ p ≤ M j ^ p :=
      ENNReal.rpow_le_rpow hj.le hp₀.le
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le] at hlt_pow
    have hle_sum := hlt_pow.trans hMj_le
    rw [← ENNReal.ofReal_toReal hM_lt.ne,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle_sum
    linarith
  have hW_top_empty : whitneyCubes d (Ω K_max) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro Q hQ
    have hsub := whitneyCube_subset_bufferedSet d (Ω K_max) hQ
    have hbuf0 : (bufferedSet d (Ω K_max)).card = 0 := by
      rw [hΩ_top_empty]
      have hle := card_bufferedSet_le d (∅ : Finset (Fin n → ℤ))
      simp only [Finset.card_empty, mul_zero] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hcard_le : (dyadicCube d Q.1 Q.2).card ≤ 0 := by
      rw [← hbuf0]; exact Finset.card_le_card hsub
    rw [card_dyadicCube] at hcard_le
    have hpos : 0 < dyadicSide d Q.2 ^ n := pow_pos (by linarith [dyadicSide_pos d Q.2]) n
    omega
  have hg_top : ∀ j : Fin n → ℤ, czGoodFn hn d Ω f K_max j = f j := fun j ↦ by
    simp [czGoodFn, hW_top_empty]
  -- 2. Main polynomial, cross polynomial, A-piece, and B-piece bounds
  have hP_main_bd : ∀ (k : ℤ) (Q : (Fin n → ℤ) × ℕ), Q ∈ whitneyCubes d (Ω k) →
      ∀ j ∈ supportCube d Q, ‖czMainPoly hn d Ω f k Q j‖ ≤ C₁ * (2 : ℝ) ^ k :=
    fun k Q hQ j hj ↦ by
      dsimp only [czMainPoly, czPolyProj]
      simp only [hQ, ↓reduceDIte]
      have hmom : ∀ β ∈ polyIndexSet n d,
          ‖(((dyadicCube d Q.1 Q.2).card : ℝ)⁻¹ : ℂ) *
            ∑ i ∈ supportCube d Q,
              (f i * (czWeight d Ω k Q i : ℂ)) * (rescaledMonomial d Q β i : ℂ)‖ ≤
            Cmom * 1 * (2 : ℝ) ^ k := fun β hβ ↦ by
        have h1 := hCmom (Ω k) Q hQ (fun _ ↦ (1 : ℝ)) 1 zero_le_one contDiff_const
          (fun m _ x ↦ by
            rcases m with _ | m
            · simp [norm_iteratedFDeriv_zero]
            · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
              positivity)
          f ((2 : ℝ) ^ k) (by positivity)
          (fun u hu ↦ not_lt.mp fun hlt ↦ hu ((hmem_Ω k u).mpr hlt)) β hβ
        simpa [czWeight] using h1
      have hbd := hCproj (Ω k) Q hQ (fun i ↦ f i * (czWeight d Ω k Q i : ℂ))
        (Cmom * 1 * (2 : ℝ) ^ k) (by positivity) hmom j hj
      exact hbd.trans_eq (by dsimp only [C₁]; ring)
  have hP_cross_bd : ∀ (k : ℤ) {Q Q' : (Fin n → ℤ) × ℕ}, Q ∈ whitneyCubes d (Ω k) →
      Q' ∈ whitneyCubes d (Ω (k + 1)) →
      ∀ j ∈ supportCube d Q', ‖czCrossPoly hn d Ω f k Q Q' j‖ ≤ C_cross * (2 : ℝ) ^ k :=
    fun k _ _ hQ hQ' _ hj ↦
      czCrossPoly_bound hn d N Ω hΩ_mono f hmem_Ω hCw_pos hCmom_pos hCproj_pos hC₁_pos
        hCw hCmom hCproj hP_main_bd k hQ hQ' hj
  have hA_norm : ∀ (k : ℤ) {Q : (Fin n → ℤ) × ℕ}, Q ∈ whitneyCubes d (Ω k) →
      ∀ j : Fin n → ℤ, ‖czAPiece hn d Ω f k Q j‖ ≤ C_A * (2 : ℝ) ^ k :=
    fun k _ hQ j ↦ czAPiece_norm hn d N Ω f hmem_Ω hC₁_pos.le hC_cross_pos.le
      hP_main_bd hP_cross_bd k hQ j
  have hB_norm : ∀ (k : ℤ) {Q' : (Fin n → ℤ) × ℕ}, Q' ∈ whitneyCubes d (Ω (k + 1)) →
      ∀ j : Fin n → ℤ, ‖czBPiece hn d Ω f k Q' j‖ ≤ C_B * (2 : ℝ) ^ k :=
    fun k _ hQ' j ↦ czBPiece_norm hn d N Ω f hmem_Ω hCproj_pos hC₁_pos hCproj hP_main_bd k hQ' j
  -- 3. Countable family of normalized atoms over Idx
  let kOf : ℕ → ℤ := fun m ↦ K_max - 1 - (m : ℤ)
  let centerIdx : Idx → Fin n → ℤ := fun x ↦
    match x.2 with
    | Sum.inl Q => supportCenter d Q
    | Sum.inr Q' => supportCenter d Q'
  let radIdx : Idx → ℕ := fun x ↦
    match x.2 with
    | Sum.inl Q => 5 * dyadicSide d Q.2
    | Sum.inr Q' => dyadicSide d Q'.2
  let pieceIdx : Idx → (Fin n → ℤ) → ℂ := fun x ↦
    match x.2 with
    | Sum.inl Q => if Q ∈ whitneyCubes d (Ω (kOf x.1)) then czAPiece hn d Ω f (kOf x.1) Q else 0
    | Sum.inr Q' =>
        if Q' ∈ whitneyCubes d (Ω (kOf x.1 + 1)) then czBPiece hn d Ω f (kOf x.1) Q' else 0
  let lamIdx : Idx → ℂ := fun x ↦
    match x.2 with
    | Sum.inl Q =>
        if Q ∈ whitneyCubes d (Ω (kOf x.1)) then
          ((C_atom * (2 : ℝ) ^ (kOf x.1) *
            ((MeasureTheory.discreteSymmCube (supportCenter d Q) (5 * dyadicSide d Q.2)).card :
              ℝ) ^ (1 / p) : ℝ) : ℂ)
        else 0
    | Sum.inr Q' =>
        if Q' ∈ whitneyCubes d (Ω (kOf x.1 + 1)) then
          ((C_atom * (2 : ℝ) ^ (kOf x.1) * ((supportCube d Q').card : ℝ) ^ (1 / p) : ℝ) : ℂ)
        else 0
  let atomIdx : Idx → (Fin n → ℤ) → ℂ := fun x j ↦
    if lamIdx x = 0 then 0 else (lamIdx x)⁻¹ * pieceIdx x j
  have hpiece_eq : ∀ (x : Idx) (j : Fin n → ℤ), lamIdx x * atomIdx x j = pieceIdx x j := by
    intro ⟨m, s⟩ j
    rcases s with Q | Q'
    · by_cases hQ : Q ∈ whitneyCubes d (Ω (kOf m))
      · have hne : lamIdx (m, Sum.inl Q) ≠ 0 := by
          dsimp only [lamIdx]
          simp only [hQ, ↓reduceIte, Complex.ofReal_ne_zero]
          have hcard_pos : (0 : ℝ) <
              ((MeasureTheory.discreteSymmCube (supportCenter d Q) (5 * dyadicSide d Q.2)).card :
                ℝ) := by
            exact_mod_cast (MeasureTheory.discreteSymmCube_nonempty _ _).card_pos
          positivity
        simp only [atomIdx, hne, ↓reduceIte]
        exact mul_inv_cancel_left₀ hne _
      · simp [lamIdx, pieceIdx, atomIdx, hQ]
    · by_cases hQ' : Q' ∈ whitneyCubes d (Ω (kOf m + 1))
      · have hne : lamIdx (m, Sum.inr Q') ≠ 0 := by
          dsimp only [lamIdx]
          simp only [hQ', ↓reduceIte, Complex.ofReal_ne_zero]
          have hcard_pos : (0 : ℝ) < ((supportCube d Q').card : ℝ) := by
            rw [supportCube_def]
            exact_mod_cast (MeasureTheory.discreteSymmCube_nonempty _ _).card_pos
          positivity
        simp only [atomIdx, hne, ↓reduceIte]
        exact mul_inv_cancel_left₀ hne _
      · simp [lamIdx, pieceIdx, atomIdx, hQ']
  have hatomIdx :
      ∀ x : Idx, MeasureTheory.IsDiscreteAtom p (centerIdx x) (radIdx x) (atomIdx x) := by
    intro ⟨m, s⟩
    rcases s with Q | Q'
    · by_cases hQ : Q ∈ whitneyCubes d (Ω (kOf m))
      · let Qbig := MeasureTheory.discreteSymmCube (supportCenter d Q) (5 * dyadicSide d Q.2)
        have hcard_pos : (0 : ℝ) < (Qbig.card : ℝ) := by
          exact_mod_cast (MeasureTheory.discreteSymmCube_nonempty _ _).card_pos
        let Lr : ℝ := C_atom * (2 : ℝ) ^ (kOf m) * (Qbig.card : ℝ) ^ (1 / p)
        have hLr_pos : 0 < Lr := by positivity
        have hlam_eq : lamIdx (m, Sum.inl Q) = (Lr : ℂ) := by simp [lamIdx, hQ, Lr, Qbig]
        have hne : lamIdx (m, Sum.inl Q) ≠ 0 := by
          rw [hlam_eq, Complex.ofReal_ne_zero]; exact hLr_pos.ne'
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          simp only [atomIdx, hne, ↓reduceIte, pieceIdx, hQ,
            czAPiece_supp hn d Ω hΩ_mono f (kOf m) hQ j hj, mul_zero]
        · intro j
          simp only [atomIdx, hne, ↓reduceIte, pieceIdx, hQ]
          rw [hlam_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLr_pos]
          have hAn := (hA_norm (kOf m) hQ j).trans
            (mul_le_mul_of_nonneg_right (le_max_left C_A C_B) (by positivity))
          calc
            Lr⁻¹ * ‖czAPiece hn d Ω f (kOf m) Q j‖
              ≤ Lr⁻¹ * (C_atom * (2 : ℝ) ^ (kOf m)) :=
                mul_le_mul_of_nonneg_left hAn (inv_nonneg.mpr hLr_pos.le)
            _ = (Qbig.card : ℝ) ^ (-(1 / p)) := by
                dsimp only [Lr]
                rw [Real.rpow_neg hcard_pos.le]
                have hc2 : C_atom * (2 : ℝ) ^ (kOf m) ≠ 0 := by positivity
                field_simp [hc2, (Real.rpow_pos_of_pos hcard_pos (1 / p)).ne']
        · intro β hβ
          simp only [atomIdx, hne, ↓reduceIte, pieceIdx, hQ]
          have hrew : ∀ j : Fin n → ℤ,
              MeasureTheory.latticeMultiPow j β *
                ((lamIdx (m, Sum.inl Q))⁻¹ * czAPiece hn d Ω f (kOf m) Q j) =
              (lamIdx (m, Sum.inl Q))⁻¹ *
                (MeasureTheory.latticeMultiPow j β * czAPiece hn d Ω f (kOf m) Q j) :=
            fun j ↦ by ring
          simp_rw [hrew, ← Finset.mul_sum]
          rw [czAPiece_moments hn d Ω hΩ_mono f (kOf m) hQ β hβ, mul_zero]
      · have h0 : atomIdx (m, Sum.inl Q) = 0 := by funext j; simp [atomIdx, lamIdx, hQ]
        rw [h0]
        exact ⟨fun _ _ ↦ rfl, fun _ ↦ by rw [Pi.zero_apply, norm_zero]; positivity,
          fun _ _ ↦ by simp⟩
    · by_cases hQ' : Q' ∈ whitneyCubes d (Ω (kOf m + 1))
      · have hcard_pos : (0 : ℝ) < ((supportCube d Q').card : ℝ) := by
          rw [supportCube_def]
          exact_mod_cast (MeasureTheory.discreteSymmCube_nonempty _ _).card_pos
        let Lr : ℝ := C_atom * (2 : ℝ) ^ (kOf m) * ((supportCube d Q').card : ℝ) ^ (1 / p)
        have hLr_pos : 0 < Lr := by positivity
        have hlam_eq : lamIdx (m, Sum.inr Q') = (Lr : ℂ) := by simp [lamIdx, hQ', Lr]
        have hne : lamIdx (m, Sum.inr Q') ≠ 0 := by
          rw [hlam_eq, Complex.ofReal_ne_zero]; exact hLr_pos.ne'
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          have hj' : j ∉ supportCube d Q' := by rwa [supportCube_def]
          simp only [atomIdx, hne, ↓reduceIte, pieceIdx, hQ',
            czBPiece_supp hn d Ω f (kOf m) Q' hj', mul_zero]
        · intro j
          simp only [atomIdx, hne, ↓reduceIte, pieceIdx, hQ']
          rw [hlam_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLr_pos]
          have hBn := (hB_norm (kOf m) hQ' j).trans
            (mul_le_mul_of_nonneg_right (le_max_right C_A C_B) (by positivity))
          calc
            Lr⁻¹ * ‖czBPiece hn d Ω f (kOf m) Q' j‖
              ≤ Lr⁻¹ * (C_atom * (2 : ℝ) ^ (kOf m)) :=
                mul_le_mul_of_nonneg_left hBn (inv_nonneg.mpr hLr_pos.le)
            _ = ((supportCube d Q').card : ℝ) ^ (-(1 / p)) := by
                dsimp only [Lr]
                rw [Real.rpow_neg hcard_pos.le]
                have hc2 : C_atom * (2 : ℝ) ^ (kOf m) ≠ 0 := by positivity
                field_simp [hc2, (Real.rpow_pos_of_pos hcard_pos (1 / p)).ne']
            _ = ((MeasureTheory.discreteSymmCube (supportCenter d Q') (dyadicSide d Q'.2)).card :
                  ℝ) ^ (-(1 / p)) := by rw [supportCube_def]
        · intro β hβ
          simp only [atomIdx, hne, ↓reduceIte, pieceIdx, hQ']
          have hrew : ∀ j : Fin n → ℤ,
              MeasureTheory.latticeMultiPow j β *
                ((lamIdx (m, Sum.inr Q'))⁻¹ * czBPiece hn d Ω f (kOf m) Q' j) =
              (lamIdx (m, Sum.inr Q'))⁻¹ *
                (MeasureTheory.latticeMultiPow j β * czBPiece hn d Ω f (kOf m) Q' j) :=
            fun j ↦ by ring
          simp_rw [hrew, ← Finset.mul_sum]
          dsimp only [centerIdx, radIdx]
          rw [← supportCube_def, czBPiece_moments hn d Ω f (kOf m) hQ' β hβ, mul_zero]
      · have h0 : atomIdx (m, Sum.inr Q') = 0 := by funext j; simp [atomIdx, lamIdx, hQ']
        rw [h0]
        exact ⟨fun _ _ ↦ rfl, fun _ ↦ by rw [Pi.zero_apply, norm_zero]; positivity,
          fun _ _ ↦ by simp⟩
  -- 4. ℓ^p bound on scalars via Tonelli and dyadic level sum
  have hlam_lp : (∑' x : Idx, ‖lamIdx x‖ₑ ^ p) ≤ ENNReal.ofReal C_total * ∑' j, M j ^ p := by
    rw [tsum_prod']
    have hlevel_bd : ∀ m : ℕ,
        (∑' s : ((Fin n → ℤ) × ℕ) ⊕ ((Fin n → ℤ) × ℕ), ‖lamIdx (m, s)‖ₑ ^ p) ≤
          ENNReal.ofReal (C_atom ^ p * ((11 : ℝ) ^ n + (3 : ℝ) ^ n) *
            ((3 * baseScale d : ℝ) ^ n)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞)) := fun m ↦ by
      rw [Summable.tsum_sum (f := fun s ↦ ‖lamIdx (m, s)‖ₑ ^ p)
        CompleteLattice.summable CompleteLattice.summable]
      have hleft : (∑' Q : (Fin n → ℤ) × ℕ, ‖lamIdx (m, Sum.inl Q)‖ₑ ^ p) ≤
          ENNReal.ofReal (C_atom ^ p * (11 : ℝ) ^ n * ((3 * baseScale d : ℝ) ^ n)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞)) := by
        rw [tsum_eq_sum (s := whitneyCubes d (Ω (kOf m))) fun Q hQ ↦ by
          simp only [lamIdx, hQ, ↓reduceIte, eNorm_zero, ENNReal.zero_rpow_of_pos hp₀]]
        have hterm : ∀ Q ∈ whitneyCubes d (Ω (kOf m)), ‖lamIdx (m, Sum.inl Q)‖ₑ ^ p ≤
            ENNReal.ofReal (C_atom ^ p * (11 : ℝ) ^ n) *
              (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((dyadicCube d Q.1 Q.2).card : ℝ≥0∞)) :=
          fun Q hQ ↦ by
            simp only [lamIdx, hQ, ↓reduceIte]
            refine rpow_card_scale_le hC_atom_pos (by positivity) hp₀ (kOf m)
              (MeasureTheory.discreteSymmCube_nonempty _ _).card_pos ?_
            rw [MeasureTheory.card_discreteSymmCube, card_dyadicCube]
            push_cast; rw [← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ n
            have h4 : (4 : ℝ) ≤ (dyadicSide d Q.2 : ℝ) := by exact_mod_cast dyadicSide_pos d Q.2
            linarith
        calc
          ∑ Q ∈ whitneyCubes d (Ω (kOf m)), ‖lamIdx (m, Sum.inl Q)‖ₑ ^ p
            ≤ ∑ Q ∈ whitneyCubes d (Ω (kOf m)), ENNReal.ofReal (C_atom ^ p * (11 : ℝ) ^ n) *
                (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((dyadicCube d Q.1 Q.2).card : ℝ≥0∞)) :=
              Finset.sum_le_sum hterm
          _ = ENNReal.ofReal (C_atom ^ p * (11 : ℝ) ^ n) *
                (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p *
                  ((∑ Q ∈ whitneyCubes d (Ω (kOf m)),
                    (dyadicCube d Q.1 Q.2).card : ℕ) : ℝ≥0∞)) := by
              simp_rw [← Finset.mul_sum, Nat.cast_sum]
          _ ≤ ENNReal.ofReal (C_atom ^ p * (11 : ℝ) ^ n) *
                (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p *
                  (((3 * baseScale d) ^ n * (Ω (kOf m)).card : ℕ) : ℝ≥0∞)) := by
              gcongr; exact_mod_cast sum_card_whitneyCubes_le hn d (Ω (kOf m))
          _ = ENNReal.ofReal (C_atom ^ p * (11 : ℝ) ^ n * ((3 * baseScale d : ℝ) ^ n)) *
                (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞)) := by
              have h3b : (((3 * baseScale d) ^ n : ℕ) : ℝ≥0∞) =
                  ENNReal.ofReal ((3 * baseScale d : ℝ) ^ n) := by
                rw [← ENNReal.ofReal_natCast]; push_cast; rfl
              rw [Nat.cast_mul, h3b,
                ENNReal.ofReal_mul (show 0 ≤ C_atom ^ p * (11 : ℝ) ^ n by positivity)]
              ring
      have hright : (∑' Q' : (Fin n → ℤ) × ℕ, ‖lamIdx (m, Sum.inr Q')‖ₑ ^ p) ≤
          ENNReal.ofReal (C_atom ^ p * (3 : ℝ) ^ n * ((3 * baseScale d : ℝ) ^ n)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞)) := by
        rw [tsum_eq_sum (s := whitneyCubes d (Ω (kOf m + 1))) fun Q' hQ' ↦ by
          simp only [lamIdx, hQ', ↓reduceIte, eNorm_zero, ENNReal.zero_rpow_of_pos hp₀]]
        have hterm : ∀ Q' ∈ whitneyCubes d (Ω (kOf m + 1)), ‖lamIdx (m, Sum.inr Q')‖ₑ ^ p ≤
            ENNReal.ofReal (C_atom ^ p * (3 : ℝ) ^ n) *
              (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p *
                ((dyadicCube d Q'.1 Q'.2).card : ℝ≥0∞)) := fun Q' hQ' ↦ by
          simp only [lamIdx, hQ', ↓reduceIte]
          refine rpow_card_scale_le hC_atom_pos (by positivity) hp₀ (kOf m) ?_ ?_
          · rw [supportCube_def]
            exact (MeasureTheory.discreteSymmCube_nonempty _ _).card_pos
          · rw [supportCube_def, MeasureTheory.card_discreteSymmCube, card_dyadicCube]
            push_cast; rw [← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ n
            have h4 : (4 : ℝ) ≤ (dyadicSide d Q'.2 : ℝ) := by exact_mod_cast dyadicSide_pos d Q'.2
            linarith
        have hcard_mono : (Ω (kOf m + 1)).card ≤ (Ω (kOf m)).card :=
          Finset.card_le_card (hΩ_mono (kOf m))
        calc
          ∑ Q' ∈ whitneyCubes d (Ω (kOf m + 1)), ‖lamIdx (m, Sum.inr Q')‖ₑ ^ p
            ≤ ∑ Q' ∈ whitneyCubes d (Ω (kOf m + 1)), ENNReal.ofReal (C_atom ^ p * (3 : ℝ) ^ n) *
                (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p *
                  ((dyadicCube d Q'.1 Q'.2).card : ℝ≥0∞)) := Finset.sum_le_sum hterm
          _ = ENNReal.ofReal (C_atom ^ p * (3 : ℝ) ^ n) *
                (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p *
                  ((∑ Q' ∈ whitneyCubes d (Ω (kOf m + 1)),
                    (dyadicCube d Q'.1 Q'.2).card : ℕ) : ℝ≥0∞)) := by
              simp_rw [← Finset.mul_sum, Nat.cast_sum]
          _ ≤ ENNReal.ofReal (C_atom ^ p * (3 : ℝ) ^ n) *
                (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p *
                  (((3 * baseScale d) ^ n * (Ω (kOf m)).card : ℕ) : ℝ≥0∞)) := by
              gcongr
              exact_mod_cast (sum_card_whitneyCubes_le hn d (Ω (kOf m + 1))).trans
                (Nat.mul_le_mul_left _ hcard_mono)
          _ = ENNReal.ofReal (C_atom ^ p * (3 : ℝ) ^ n * ((3 * baseScale d : ℝ) ^ n)) *
                (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞)) := by
              have h3b : (((3 * baseScale d) ^ n : ℕ) : ℝ≥0∞) =
                  ENNReal.ofReal ((3 * baseScale d : ℝ) ^ n) := by
                rw [← ENNReal.ofReal_natCast]; push_cast; rfl
              rw [Nat.cast_mul, h3b,
                ENNReal.ofReal_mul (show 0 ≤ C_atom ^ p * (3 : ℝ) ^ n by positivity)]
              ring
      calc
        (∑' Q, ‖lamIdx (m, Sum.inl Q)‖ₑ ^ p) + ∑' Q', ‖lamIdx (m, Sum.inr Q')‖ₑ ^ p
          ≤ ENNReal.ofReal (C_atom ^ p * (11 : ℝ) ^ n * ((3 * baseScale d : ℝ) ^ n)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞)) +
            ENNReal.ofReal (C_atom ^ p * (3 : ℝ) ^ n * ((3 * baseScale d : ℝ) ^ n)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞)) :=
            add_le_add hleft hright
        _ = ENNReal.ofReal (C_atom ^ p * ((11 : ℝ) ^ n + (3 : ℝ) ^ n) *
              ((3 * baseScale d : ℝ) ^ n)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞)) := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2; ring
    have htonelli : (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p *
        ((Ω (kOf m)).card : ℝ≥0∞)) ≤ ENNReal.ofReal C_geo * ∑' j : Fin n → ℤ, M j ^ p := by
      have hcard_tsum : ∀ m : ℕ,
          ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞) =
          ∑' j : Fin n → ℤ,
            if ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) < M j then
              ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p else 0 := fun m ↦ by
        rw [tsum_eq_sum (s := Ω (kOf m)) fun j hj ↦ by
          have hnot : ¬ ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) < M j :=
            fun hlt ↦ hj ((hmem_Ω (kOf m) j).mpr hlt)
          simp [hnot]]
        trans ∑ _j ∈ Ω (kOf m), ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p
        · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt : ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) < M j := (hmem_Ω (kOf m) j).mp hj
          simp only [hlt, ↓reduceIte]
      simp_rw [hcard_tsum]
      rw [tsum_comm]
      calc
        ∑' j : Fin n → ℤ, ∑' m : ℕ,
            (if ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) < M j then
              ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p else 0)
          ≤ ∑' j : Fin n → ℤ, ENNReal.ofReal C_geo * M j ^ p :=
            tsum_le_tsum fun j ↦ tsum_dyadic_level_le hp₀ K_max (M j)
        _ = ENNReal.ofReal C_geo * ∑' j : Fin n → ℤ, M j ^ p := ENNReal.tsum_mul_left
    calc
      ∑' m : ℕ, ∑' s, ‖lamIdx (m, s)‖ₑ ^ p
        ≤ ∑' m : ℕ, ENNReal.ofReal (C_atom ^ p * ((11 : ℝ) ^ n + (3 : ℝ) ^ n) *
            ((3 * baseScale d : ℝ) ^ n)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞)) :=
          tsum_le_tsum hlevel_bd
      _ = ENNReal.ofReal (C_atom ^ p * ((11 : ℝ) ^ n + (3 : ℝ) ^ n) *
            ((3 * baseScale d : ℝ) ^ n)) *
            ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (kOf m)) ^ p * ((Ω (kOf m)).card : ℝ≥0∞) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (C_atom ^ p * ((11 : ℝ) ^ n + (3 : ℝ) ^ n) *
            ((3 * baseScale d : ℝ) ^ n)) * (ENNReal.ofReal C_geo * ∑' j, M j ^ p) :=
          mul_le_mul_of_nonneg_left htonelli bot_le
      _ = ENNReal.ofReal (C_atom ^ p * ((11 : ℝ) ^ n + (3 : ℝ) ^ n) *
            ((3 * baseScale d : ℝ) ^ n) * C_geo) * ∑' j, M j ^ p := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal C_total * ∑' j, M j ^ p := by
          gcongr; dsimp only [C_total]; linarith
  -- 5. Re-index along e : ℕ ≃ Idx and prove pointwise HasSum to f j
  let k₀ : ℕ → Fin n → ℤ := fun r ↦ centerIdx (e r)
  let m_rad : ℕ → ℕ := fun r ↦ radIdx (e r)
  let a : ℕ → (Fin n → ℤ) → ℂ := fun r ↦ atomIdx (e r)
  let lam : ℕ → ℂ := fun r ↦ lamIdx (e r)
  have hlam_sum_le : (∑' r : ℕ, ‖lam r‖ₑ ^ p) ≤ ENNReal.ofReal C_total * ∑' j, M j ^ p := by
    have heq : (∑' r : ℕ, ‖lam r‖ₑ ^ p) = ∑' x : Idx, ‖lamIdx x‖ₑ ^ p :=
      e.tsum_eq (fun x : Idx ↦ ‖lamIdx x‖ₑ ^ p)
    rw [heq]; exact hlam_lp
  refine ⟨k₀, m_rad, a, lam, fun r ↦ hatomIdx (e r), hlam_sum_le, fun j ↦ ?_⟩
  have hlam_lt_top : (∑' r : ℕ, ‖lam r‖ₑ ^ p) < ⊤ :=
    lt_of_le_of_lt hlam_sum_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_lt)
  have hlam_l1 : Summable (fun r : ℕ ↦ ‖lam r‖) := by
    have h1 : (∑' r : ℕ, ‖lam r‖ₑ) ^ p ≤ ∑' r : ℕ, ‖lam r‖ₑ ^ p :=
      ennreal_tsum_rpow_le (fun r ↦ ‖lam r‖ₑ) hp₀ hp₁
    have hlt1 : (∑' r : ℕ, ‖lam r‖ₑ) < ⊤ := by
      by_contra htop
      rw [not_lt_top_iff.mp htop, ENNReal.top_rpow_of_pos hp₀] at h1
      exact hlam_lt_top.ne (top_le_iff.mp h1)
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := (∑' r : ℕ, ‖lam r‖ₑ).toReal) fun s ↦ ?_
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hlt1.ne, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    calc
      ∑ r ∈ s, ENNReal.ofReal ‖lam r‖ = ∑ r ∈ s, ‖lam r‖ₑ :=
        Finset.sum_congr rfl fun _ _ ↦ ofReal_norm _
      _ ≤ ∑' r : ℕ, ‖lam r‖ₑ := sum_le_tsum s
  have ha_le1 : ∀ r : ℕ, ‖a r j‖ ≤ 1 := fun r ↦ by
    have h1 := (hatomIdx (e r)).norm_le_card j
    have hcard1 : (1 : ℝ) ≤ ((MeasureTheory.discreteSymmCube (k₀ r) (m_rad r)).card : ℝ) := by
      exact_mod_cast (MeasureTheory.discreteSymmCube_nonempty (k₀ r) (m_rad r)).card_pos
    have hrpow : ((MeasureTheory.discreteSymmCube (k₀ r) (m_rad r)).card : ℝ) ^ (-(1 / p)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hcard1 (by positivity))
    exact h1.trans hrpow
  have hsumm_r : Summable (fun r : ℕ ↦ lam r * a r j) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hlam_l1
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ha_le1 r)
  have hsumm_idx : Summable (fun x : Idx ↦ pieceIdx x j) := by
    have hcomp : (fun x : Idx ↦ pieceIdx x j) ∘ e = fun r : ℕ ↦ lam r * a r j := by
      funext r; exact (hpiece_eq (e r) j).symm
    exact e.summable_iff.mp (hcomp ▸ hsumm_r)
  have htsum_eq_f : (∑' x : Idx, pieceIdx x j) = f j :=
    cz_tsum_pieceIdx_eq hn d N Ω f hmem_Ω hC₁_pos.le hP_main_bd K_max hg_top j pieceIdx
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsumm_idx
  have hcomp : (fun r : ℕ ↦ lam r * a r j) = (fun x : Idx ↦ pieceIdx x j) ∘ e := by
    funext r; exact hpiece_eq (e r) j
  rw [hcomp, ← htsum_eq_f]
  exact e.hasSum_iff.mpr hsumm_idx.hasSum

end MainTheorem

end PaperLib
