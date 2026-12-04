module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Discrepancy.Basic

import PaperLib.NumberTheory.Analytic.ErdosTuran
import PaperLib.NumberTheory.Analytic.VaalerApproximation

/-!
# Multidimensional Erdős–Turán–Koksma–Szüsz Discrepancy Inequality

This module establishes the multidimensional Erdős–Turán–Koksma–Szüsz discrepancy inequality with
Cochrane's $(3/2)^d$ exponential constant via tensor-product Vaaler trigonometric approximation
(`PaperLib.NumberTheory.Analytic.VaalerApproximation`), together with its normalized
counterpart, the axis-aligned box-hitting criterion, and planar grid and diagonal benchmark
witnesses.

## Main declarations

* `NumberTheory.Discrepancy.prodWeight`: multiplicative frequency weight
  $r(\mathbf{k}) = \prod_{i=1}^d \max\{1, |k_i|\}$, with `prodWeight_zero`, `one_le_prodWeight`,
  `prodWeight_pos`, `prodWeight_neg`, `prodWeight_finOne`, and
  `prodWeight_eq_prod_filter_ne_zero`.
* `NumberTheory.Discrepancy.freqBox`: punctured cubic frequency box
  $\mathcal{B}_d(K) = \{\mathbf{k} \in \mathbb{Z}^d \setminus \{\mathbf{0}\} :
  \|\mathbf{k}\|_\infty \le K\}$, with `mem_freqBox` and `card_freqBox`.
* `NumberTheory.Discrepancy.abs_localDiscrepancy_fract_axisBox_le_etks`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_fract_le_etks`,
  `NumberTheory.Discrepancy.linfStarDiscrepancy_fract_le_etks`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_fract_div_le_etks`,
  `NumberTheory.Discrepancy.linfStarDiscrepancy_fract_div_le_etks`: unnormalized and normalized
  multidimensional Erdős–Turán–Koksma–Szüsz discrepancy bounds.
* `NumberTheory.Discrepancy.exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt`,
  `NumberTheory.Discrepancy.exists_fract_mem_axisBox_of_etks_lt`: axis-aligned box-hitting
  criteria when normalized extreme discrepancy (or the Erdős–Turán–Koksma–Szüsz bound) is strictly
  smaller than box volume.
* `NumberTheory.Discrepancy.linfExtremeDiscrepancy_planar_grid_div_le`,
  `NumberTheory.Discrepancy.exists_planar_grid_mem_axisBox`,
  `NumberTheory.Discrepancy.not_exists_planar_diag_fract_mem_offDiag_axisBox`,
  `NumberTheory.Discrepancy.quarter_le_linfExtremeDiscrepancy_planar_diag_div`,
  `NumberTheory.Discrepancy.norm_sum_stdExp_planar_diag_antiDiag`: positive and negative
  two-dimensional benchmark witnesses.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace NumberTheory.Discrepancy

/-! ### 1. Multiplicative Frequency Weight and Punctured Cubic Frequency Box -/

/-- Multiplicative Erdős–Turán–Koksma frequency weight
$r(\mathbf{k}) = \prod_{i=1}^d \max\{1, |k_i|\}$. -/
noncomputable def prodWeight {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  ∏ i : Fin d, max 1 |(k i : ℝ)|

theorem prodWeight_def {d : ℕ} (k : Fin d → ℤ) :
    prodWeight k = ∏ i : Fin d, max 1 |(k i : ℝ)| := rfl

@[simp, grind =] theorem prodWeight_zero (d : ℕ) : prodWeight (0 : Fin d → ℤ) = 1 := by
  simp [prodWeight]

/-- Every integer frequency vector satisfies $1 \le r(\mathbf{k})$. -/
theorem one_le_prodWeight {d : ℕ} (k : Fin d → ℤ) : 1 ≤ prodWeight k :=
  Finset.one_le_prod₀ fun _ _ ↦ le_max_left 1 _

/-- Every integer frequency vector has strictly positive weight $0 < r(\mathbf{k})$. -/
theorem prodWeight_pos {d : ℕ} (k : Fin d → ℤ) : 0 < prodWeight k :=
  zero_lt_one.trans_le (one_le_prodWeight k)

@[simp, grind =] theorem prodWeight_neg {d : ℕ} (k : Fin d → ℤ) :
    prodWeight (-k) = prodWeight k := by
  simp [prodWeight]

/-- In dimension $d = 1$, $r(k) = \max\{1, |k_0|\}$. -/
theorem prodWeight_finOne (k : Fin 1 → ℤ) : prodWeight k = max 1 |(k 0 : ℝ)| := by
  simp [prodWeight]

/-- On the support $\{i : k_i \neq 0\}$, $r(\mathbf{k}) = \prod_{k_i \neq 0} |k_i|$. -/
theorem prodWeight_eq_prod_filter_ne_zero {d : ℕ} (k : Fin d → ℤ) :
    prodWeight k = ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ k i ≠ 0), |(k i : ℝ)| := by
  rw [prodWeight_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ k i ≠ 0)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ k i ≠ 0), max 1 |(k i : ℝ)| =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ k i ≠ 0), |(k i : ℝ)| :=
    Finset.prod_congr rfl fun i hi ↦ max_eq_right (by
      have hne : k i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact_mod_cast Int.one_le_abs hne)
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ k i ≠ 0), max 1 |(k i : ℝ)| = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hz : k i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [hz]
  rw [h1, h2, mul_one]

/-- The punctured cubic frequency box
$\mathcal{B}_d(K) = \{\mathbf{k} \in \mathbb{Z}^d \setminus \{\mathbf{0}\} :
\|\mathbf{k}\|_\infty \le K\}$. -/
def freqBox (d K : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) K).erase 0

theorem freqBox_def (d K : ℕ) :
    freqBox d K = (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) K).erase 0 := rfl

@[simp, grind =] theorem mem_freqBox {d K : ℕ} {k : Fin d → ℤ} :
    k ∈ freqBox d K ↔ k ≠ 0 ∧ ∀ i : Fin d, |k i| ≤ (K : ℤ) := by
  simp [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- At cutoff $K = 0$, the punctured frequency box $\mathcal{B}_d(0)$ is empty. -/
theorem freqBox_zero_right (d : ℕ) : freqBox d 0 = ∅ := by
  ext k
  simp only [mem_freqBox, Nat.cast_zero, abs_nonpos_iff, Finset.notMem_empty, iff_false, not_and]
  intro hne hall
  exact hne (funext hall)

/-- In dimension $d = 0$, the punctured frequency box $\mathcal{B}_0(K)$ is empty. -/
theorem freqBox_zero_left (K : ℕ) : freqBox 0 K = ∅ := by
  ext k
  simp [Subsingleton.elim k 0]

/-- Cardinality $|\mathcal{B}_d(K)| = (2K + 1)^d - 1$ for all $d, K \in \mathbb{N}$. -/
theorem card_freqBox (d K : ℕ) : (freqBox d K).card = (2 * K + 1) ^ d - 1 := by
  have h0 : (0 : Fin d → ℤ) ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) K := by
    simp [Fintype.mem_piFinset]
  rw [freqBox_def, Finset.card_erase_of_mem h0, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 2
  omega

/-! ### 2. Cochrane–Vaaler Tensor-Product Helpers -/

private lemma eval_distInt_eq_of_even_intCast {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hper : ∀ x (m : ℤ), f (x + m) = f x) (y : ℝ) : f (Real.distInt y) = f y := by
  rw [Real.distInt_def]
  rcases le_or_gt 0 (y - round y) with h | h
  · rw [abs_of_nonneg h, show y - (round y : ℝ) = y + ((-round y : ℤ) : ℝ) by push_cast; ring, hper]
  · rw [abs_of_neg h, heven,
      show y - (round y : ℝ) = y + ((-round y : ℤ) : ℝ) by push_cast; ring, hper]

private lemma abs_fract_indicator_Ico_sub_vaaler_le (K : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (y : ℝ) :
    |(Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract y) -
        (2 * ((b - a) / 2) - CircleMethod.vaalerSawtoothDiff K ((b - a) / 2) (y - (a + b) / 2))| ≤
      CircleMethod.vaalerErrorSum K ((b - a) / 2) (y - (a + b) / 2) := by
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 2
  let u : ℝ := y - c
  let w : ℝ := (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract y)
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  have hw₀ : 0 ≤ w := by by_cases hm : Int.fract y ∈ Set.Ico a b <;> simp [w, hm]
  have hw₁ : w ≤ 1 := by by_cases hm : Int.fract y ∈ Set.Ico a b <;> simp [w, hm]
  change |w - (2 * δ - CircleMethod.vaalerSawtoothDiff K δ u)| ≤ CircleMethod.vaalerErrorSum K δ u
  rcases lt_trichotomy (Real.distInt u) δ with hu_lt | hu_eq | hu_gt
  · have hmem : Int.fract y ∈ Set.Ico a b :=
      Set.Ioo_subset_Ico_self ((Real.fract_mem_Ioo_iff_distInt_lt ha hb y).mpr hu_lt)
    have hw_eq : w = 1 := by simp [w, hmem]
    rw [hw_eq]
    simpa [hu_lt.le] using CircleMethod.abs_indicator_distInt_sub_vaaler_le K hδ₀ hδ₁ u
  · rw [← eval_distInt_eq_of_even_intCast (CircleMethod.vaalerSawtoothDiff_neg_right K δ)
        (CircleMethod.vaalerSawtoothDiff_add_intCast_right K δ) u,
      ← eval_distInt_eq_of_even_intCast (CircleMethod.vaalerErrorSum_neg_right K δ)
        (CircleMethod.vaalerErrorSum_add_intCast_right K δ) u, hu_eq]
    rcases eq_or_lt_of_le hδ₀ with hδ0 | hδ_pos
    · rw [← hδ0, CircleMethod.vaalerSawtoothDiff_zero_mid, CircleMethod.vaalerErrorSum_def]
      simp only [mul_zero, sub_zero, neg_zero, CircleMethod.vaalerError_zero_right]
      rw [abs_of_nonneg hw₀]; linarith
    rcases eq_or_lt_of_le hδ₁ with hδ_half | hδ_lt
    · rw [hδ_half, CircleMethod.vaalerSawtoothDiff_def, CircleMethod.vaalerErrorSum_def]
      simp only [sub_self, CircleMethod.vaalerSawtooth_zero_right,
        CircleMethod.vaalerError_zero_right]
      rw [show (-(1 / 2 : ℝ) - 1 / 2) = ((-1 : ℤ) : ℝ) by norm_num,
        CircleMethod.vaalerSawtooth_intCast, CircleMethod.vaalerError_intCast,
        show w - (2 * (1 / 2 : ℝ) - (0 - 0)) = -(1 - w) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
      linarith
    have hvaal := CircleMethod.abs_vaalerSawtooth_sub_periodicBernoulli_le K (2 * δ)
    rw [Asymptotics.periodicBernoulli_one_eq,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hvaal
    have hdiff : CircleMethod.vaalerSawtoothDiff K δ δ = CircleMethod.vaalerSawtooth K (2 * δ) := by
      rw [CircleMethod.vaalerSawtoothDiff_def, sub_self, CircleMethod.vaalerSawtooth_zero_right,
        show -δ - δ = -(2 * δ) by ring, CircleMethod.vaalerSawtooth_neg]; ring
    have herr : CircleMethod.vaalerErrorSum K δ δ = 1 / 2 + CircleMethod.vaalerError K (2 * δ) := by
      rw [CircleMethod.vaalerErrorSum_def, sub_self, CircleMethod.vaalerError_zero_right,
        show -δ - δ = -(2 * δ) by ring, CircleMethod.vaalerError_neg]
    rw [hdiff, herr, show w - (2 * δ - CircleMethod.vaalerSawtooth K (2 * δ)) =
      (w - 1 / 2) + (CircleMethod.vaalerSawtooth K (2 * δ) - (2 * δ - 1 / 2)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) hvaal)
  · have hnmem : Int.fract y ∉ Set.Ico a b := fun ⟨hlo, hhi⟩ ↦ by
      have hshift : Real.distInt u = Real.distInt (Int.fract y - c) := by
        rw [show u = (Int.fract y - c) + (⌊y⌋ : ℤ) by
          dsimp [u]; linarith [Int.fract_add_floor y], Real.distInt_add_intCast]
      have hle : Real.distInt u ≤ δ := by
        rw [hshift]
        refine (Real.distInt_le_abs_sub_int _ 0).trans ?_
        rw [Int.cast_zero, sub_zero, abs_le]
        exact ⟨by dsimp [c, δ]; linarith, by dsimp [c, δ]; linarith⟩
      linarith
    have hw_eq : w = 0 := by simp [w, hnmem]
    rw [hw_eq]
    simpa [not_le.mpr hu_gt] using CircleMethod.abs_indicator_distInt_sub_vaaler_le K hδ₀ hδ₁ u

private lemma norm_vaalerErrorSumCoeff_le_inv_four_mul_abs (K : ℕ) (δ : ℝ) {h : ℤ} (hh : h ≠ 0) :
    ‖CircleMethod.vaalerErrorSumCoeff K δ h‖ ≤ 1 / (4 * |(h : ℝ)|) := by
  by_cases hlt : (K : ℤ) < |h|
  · rw [CircleMethod.vaalerErrorSumCoeff_def, CircleMethod.vaalerErrorCoeff_of_lt_abs hlt,
      zero_mul, norm_zero]
    positivity
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have habs_pos : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
  have hle : |(h : ℝ)| ≤ (K : ℝ) := by exact_mod_cast not_lt.mp hlt
  let u : ℝ := |(h : ℝ)| / ((K : ℝ) + 1)
  have hu_le : u ≤ 1 := (div_le_one hK1).mpr (by linarith)
  have herr : ‖CircleMethod.vaalerErrorCoeff K h‖ = (1 / (2 * ((K : ℝ) + 1))) * (1 - u) := by
    rw [CircleMethod.vaalerErrorCoeff_def]
    simp only [hlt, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu_le))
  have h2 : ‖CircleMethod.stdExp ((h : ℝ) * δ) + CircleMethod.stdExp (-((h : ℝ) * δ))‖ ≤ 2 :=
    (norm_add_le _ _).trans_eq (by simp [CircleMethod.norm_stdExp]; norm_num)
  have hprod : ‖CircleMethod.vaalerErrorSumCoeff K δ h‖ ≤ (1 / |(h : ℝ)|) * (u * (1 - u)) := by
    rw [CircleMethod.vaalerErrorSumCoeff_def, norm_mul, herr]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    dsimp [u]
    field_simp [hK1.ne', habs_pos.ne']
  have hquad : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  exact hprod.trans ((mul_le_mul_of_nonneg_left hquad (by positivity)).trans_eq (by ring))

private lemma abs_prod_sub_prod_le_prod_one_add_sub_one {ι : Type*} (s : Finset ι)
    (w f h : ι → ℝ) (hw : ∀ i ∈ s, |w i| ≤ 1) (hh : ∀ i ∈ s, 0 ≤ h i)
    (hwf : ∀ i ∈ s, |w i - f i| ≤ h i) :
    |(∏ i ∈ s, w i) - ∏ i ∈ s, f i| ≤ (∏ i ∈ s, (1 + h i)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hw_t : ∀ i ∈ t, |w i| ≤ 1 := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hh_t : ∀ i ∈ t, 0 ≤ h i := fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    have hwf_t : ∀ i ∈ t, |w i - f i| ≤ h i := fun i hi ↦ hwf i (Finset.mem_insert_of_mem hi)
    have ih' := ih hw_t hh_t hwf_t
    let Pw : ℝ := ∏ i ∈ t, w i
    let Pf : ℝ := ∏ i ∈ t, f i
    let Q : ℝ := ∏ i ∈ t, (1 + h i)
    have hPf : |Pf| ≤ Q := by
      dsimp [Pf, Q]
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ ?_
      calc |f i| = |(f i - w i) + w i| := by ring_nf
        _ ≤ |f i - w i| + |w i| := abs_add_le _ _
        _ = |w i - f i| + |w i| := by rw [abs_sub_comm]
        _ ≤ h i + 1 := add_le_add (hwf_t i hi) (hw_t i hi)
        _ = 1 + h i := add_comm _ _
    have hwa : |w a| ≤ 1 := hw a (Finset.mem_insert_self a t)
    have hha : 0 ≤ h a := hh a (Finset.mem_insert_self a t)
    have hwfa : |w a - f a| ≤ h a := hwf a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.prod_insert hat]
    change |w a * Pw - f a * Pf| ≤ (1 + h a) * Q - 1
    rw [show w a * Pw - f a * Pf = w a * (Pw - Pf) + (w a - f a) * Pf by ring]
    calc |w a * (Pw - Pf) + (w a - f a) * Pf|
        ≤ |w a * (Pw - Pf)| + |(w a - f a) * Pf| := abs_add_le _ _
      _ = |w a| * |Pw - Pf| + |w a - f a| * |Pf| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (Q - 1) + h a * Q :=
          add_le_add (mul_le_mul hwa ih' (abs_nonneg _) zero_le_one)
            (mul_le_mul hwfa hPf (abs_nonneg _) hha)
      _ = (1 + h a) * Q - 1 := by ring

private lemma prod_stdExp_eq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ s, CircleMethod.stdExp (g i) = CircleMethod.stdExp (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, CircleMethod.stdExp_add, ih]

private lemma prod_sum_piFinset_stdExp {d : ℕ} (K : ℕ) (γ : Fin d → ℤ → ℂ) (x : Fin d → ℝ) :
    (∏ i : Fin d, ∑ h ∈ Finset.Icc (-(K : ℤ)) K, γ i h * CircleMethod.stdExp ((h : ℝ) * x i)) =
      (∏ i : Fin d, γ i 0) +
        ∑ k ∈ freqBox d K,
          (∏ i : Fin d, γ i (k i)) * CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * x i) := by
  have h0 : (0 : Fin d → ℤ) ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) K := by
    simp [Fintype.mem_piFinset]
  rw [Finset.prod_univ_sum]
  have hcongr : ∀ k : Fin d → ℤ,
      (∏ i : Fin d, γ i (k i) * CircleMethod.stdExp ((k i : ℝ) * x i)) =
        (∏ i : Fin d, γ i (k i)) * CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * x i) := fun k ↦ by
    rw [Finset.prod_mul_distrib, prod_stdExp_eq]
  simp_rw [hcongr]
  rw [← Finset.add_sum_erase _ _ h0, ← freqBox_def]
  simp

private lemma norm_sum_sub_zero_freq_le {d N : ℕ} (K : ℕ) (γ : Fin d → ℤ → ℂ)
    (X : Fin N → Fin d → ℝ) :
    ‖(∑ n : Fin N, ∏ i : Fin d,
        ∑ h ∈ Finset.Icc (-(K : ℤ)) K, γ i h * CircleMethod.stdExp ((h : ℝ) * X n i)) -
      (N : ℂ) * ∏ i : Fin d, γ i 0‖ ≤
      ∑ k ∈ freqBox d K,
        (∏ i : Fin d, ‖γ i (k i)‖) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ := by
  simp_rw [prod_sum_piFinset_stdExp]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_sub_cancel_left, Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← Finset.mul_sum, norm_mul, norm_prod]

private lemma prod_le_pow_div_prodWeight {d : ℕ} (k : Fin d → ℤ) (u : Fin d → ℝ) {c₀ c₁ : ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hc₁ : 0 ≤ c₁)
    (hu₀ : ∀ i, k i = 0 → u i ≤ c₀) (hu₁ : ∀ i, k i ≠ 0 → u i ≤ c₁ / |(k i : ℝ)|) :
    ∏ i : Fin d, u i ≤
      c₀ ^ (d - (Finset.univ.filter fun i : Fin d ↦ k i ≠ 0).card) *
        c₁ ^ (Finset.univ.filter fun i : Fin d ↦ k i ≠ 0).card / prodWeight k := by
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ k i ≠ 0
  let Sc : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ ¬ k i ≠ 0
  have hcard_compl : Sc.card = d - S.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun i : Fin d ↦ k i ≠ 0)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    dsimp [S, Sc] at hsum ⊢
    omega
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ k i ≠ 0)]
  change (∏ i ∈ S, u i) * (∏ i ∈ Sc, u i) ≤ c₀ ^ (d - S.card) * c₁ ^ S.card / prodWeight k
  have hS : ∏ i ∈ S, u i ≤ c₁ ^ S.card / prodWeight k := by
    refine (Finset.prod_le_prod₀ (fun i _ ↦ hu_nn i) fun i hi ↦
      hu₁ i (Finset.mem_filter.mp hi).2).trans_eq ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, prodWeight_eq_prod_filter_ne_zero]
  have hSc : ∏ i ∈ Sc, u i ≤ c₀ ^ (d - S.card) := by
    refine (Finset.prod_le_prod₀ (fun i _ ↦ hu_nn i) fun i hi ↦
      hu₀ i (not_not.mp (Finset.mem_filter.mp hi).2)).trans_eq ?_
    rw [Finset.prod_const, hcard_compl]
  calc (∏ i ∈ S, u i) * (∏ i ∈ Sc, u i)
      ≤ (c₁ ^ S.card / prodWeight k) * c₀ ^ (d - S.card) :=
        mul_le_mul hS hSc (Finset.prod_nonneg fun i _ ↦ hu_nn i)
          (div_nonneg (pow_nonneg hc₁ _) (prodWeight_pos k).le)
    _ = c₀ ^ (d - S.card) * c₁ ^ S.card / prodWeight k := by ring

private lemma one_add_pow_sub_one_le (d : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    (1 + t) ^ d - 1 ≤ (3 / 2 : ℝ) ^ d * (2 * t) := by
  suffices hstrong : (1 + t) ^ d - 1 ≤ 2 * t * ((3 / 2 : ℝ) ^ d - 1) by linarith
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hpow_ge : 0 ≤ (1 + t) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hstep1 : (1 + t) * ((1 + t) ^ d - 1) ≤ (3 / 2 : ℝ) * ((1 + t) ^ d - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hpow_ge
    have hstep2 : (3 / 2 : ℝ) * ((1 + t) ^ d - 1) ≤
        (3 / 2 : ℝ) * (2 * t * ((3 / 2 : ℝ) ^ d - 1)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    calc (1 + t) ^ (d + 1) - 1
        = (1 + t) * ((1 + t) ^ d - 1) + t := by ring
      _ ≤ (3 / 2 : ℝ) * (2 * t * ((3 / 2 : ℝ) ^ d - 1)) + t := by linarith
      _ = 2 * t * ((3 / 2 : ℝ) ^ (d + 1) - 1) := by ring

private lemma inv_pi_pow_add_three_halves_pow_le {d m : ℕ} (hm₁ : 1 ≤ m) (hmd : m ≤ d) :
    (1 / Real.pi) ^ m + (3 / 2 : ℝ) ^ (d - m) * (1 / 4 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ d := by
  have hpi_inv : 1 / Real.pi ≤ 1 / 2 := one_div_le_one_div_of_le two_pos Real.two_le_pi
  have h1 : (1 / Real.pi) ^ m ≤ 1 / 2 :=
    (pow_le_pow_left₀ (by positivity) hpi_inv m).trans
      ((pow_le_pow_of_le_one (by positivity) (by norm_num) hm₁).trans_eq (pow_one _))
  have h2 : (1 / 4 : ℝ) ^ m ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hm₁).trans_eq (pow_one _)
  have h3 : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ m :=
    (pow_one (3 / 2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hm₁)
  have h4 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (d - m) := one_le_pow₀ (by norm_num)
  calc (1 / Real.pi) ^ m + (3 / 2 : ℝ) ^ (d - m) * (1 / 4 : ℝ) ^ m
      ≤ (3 / 2 : ℝ) ^ (d - m) * (1 / Real.pi) ^ m + (3 / 2 : ℝ) ^ (d - m) * (1 / 4 : ℝ) ^ m :=
        add_le_add (le_mul_of_one_le_left (by positivity) h4) le_rfl
    _ = (3 / 2 : ℝ) ^ (d - m) * ((1 / Real.pi) ^ m + (1 / 4 : ℝ) ^ m) := by ring
    _ ≤ (3 / 2 : ℝ) ^ (d - m) * (3 / 2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (3 / 2 : ℝ) ^ d := by rw [← pow_add, Nat.sub_add_cancel hmd]

/-! ### 3. Multidimensional Erdős–Turán–Koksma–Szüsz Inequality -/

/-- **Local Multidimensional Erdős–Turán–Koksma–Szüsz Inequality** (Cochrane; Drmota–Tichy): for
every $d, N, K \in \mathbb{N}$, every $N$-point configuration $X$ in $\mathbb{R}^d$, and every
axis-aligned box $[a, b) \subseteq [0, 1)^d$ ($a, b \in [0, 1]^d$, $a \le b$), the unnormalized
local discrepancy of the fractional-part configuration $\{X\}$ satisfies
$|\Delta(\{X\}, [a, b))| \le (3/2)^d \bigl(2 N / (K + 1) +
\sum_{k \in \mathcal{B}_d(K)} r(k)^{-1} |\sum_{n=0}^{N-1} \mathrm{e}(k \cdot X_n)|\bigr)$. -/
theorem abs_localDiscrepancy_fract_axisBox_le_etks {d N : ℕ} (X : Fin N → Fin d → ℝ)
    {a b : Fin d → ℝ} (ha : a ∈ Set.Icc (0 : Fin d → ℝ) 1) (hb : b ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hab : ∀ i, a i ≤ b i) (K : ℕ) :
    |localDiscrepancy (fun n i ↦ Int.fract (X n i)) (axisBox a b)| ≤
      (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  let P : Fin N → Fin d → ℝ := fun n i ↦ Int.fract (X n i)
  rcases eq_or_ne K 0 with rfl | hK_ne
  · rw [freqBox_zero_right, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add, div_one]
    have hvol : volume.real (axisBox a b) ≤ 1 := by
      rw [volume_real_axisBox hab]
      exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hab i)) fun i _ ↦ by
        have ha0 : 0 ≤ a i := ha.1 i
        have hb1 : b i ≤ 1 := hb.2 i
        linarith
    have hloc : |localDiscrepancy P (axisBox a b)| ≤ (N : ℝ) := abs_localDiscrepancy_le P hvol
    have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK_ne
  let c : Fin d → ℝ := fun i ↦ (a i + b i) / 2
  let δ : Fin d → ℝ := fun i ↦ (b i - a i) / 2
  have hδ₀ (i : Fin d) : 0 ≤ δ i := by dsimp [δ]; linarith [hab i]
  have h2δ_le (i : Fin d) : 2 * δ i ≤ 1 := by
    have ha0 : 0 ≤ a i := ha.1 i
    have hb1 : b i ≤ 1 := hb.2 i
    dsimp [δ]; linarith
  let w : Fin d → ℝ → ℝ := fun i y ↦ (Set.Ico (a i) (b i)).indicator (1 : ℝ → ℝ) (Int.fract y)
  let f : Fin d → ℝ → ℝ := fun i y ↦
    2 * δ i - CircleMethod.vaalerSawtoothDiff K (δ i) (y - c i)
  let h : Fin d → ℝ → ℝ := fun i y ↦ CircleMethod.vaalerErrorSum K (δ i) (y - c i)
  have htel (n : Fin N) :
      |(∏ i : Fin d, w i (X n i)) - ∏ i : Fin d, f i (X n i)| ≤
        (∏ i : Fin d, (1 + h i (X n i))) - 1 :=
    abs_prod_sub_prod_le_prod_one_add_sub_one Finset.univ (fun i ↦ w i (X n i))
      (fun i ↦ f i (X n i)) (fun i ↦ h i (X n i))
      (fun i _ ↦ by dsimp [w]; by_cases hm : Int.fract (X n i) ∈ Set.Ico (a i) (b i) <;> simp [hm])
      (fun i _ ↦ CircleMethod.vaalerErrorSum_nonneg K (δ i) (X n i - c i))
      (fun i _ ↦ abs_fract_indicator_Ico_sub_vaaler_le K (ha.1 i) (hab i) (hb.2 i) (X n i))
  have hcnt : (pointCount P (axisBox a b) : ℝ) = ∑ n : Fin N, ∏ i : Fin d, w i (X n i) := by
    rw [cast_pointCount_eq_sum_indicator, axisBox_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hm : P n ∈ Set.pi Set.univ (fun i ↦ Set.Ico (a i) (b i))
    · rw [Set.indicator_of_mem hm, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ ↦ by
        dsimp [w]; rw [Set.indicator_of_mem (hm i (Set.mem_univ i)), Pi.one_apply]).symm
    · rw [Set.indicator_of_notMem hm]
      obtain ⟨i, hi⟩ : ∃ i, P n i ∉ Set.Ico (a i) (b i) := by simpa [Set.mem_pi] using hm
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm
  have hvol : volume.real (axisBox a b) = ∏ i : Fin d, (2 * δ i) := by
    rw [volume_real_axisBox hab]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp [δ]; ring
  have hdecomp : |localDiscrepancy P (axisBox a b)| ≤
      |(∑ n : Fin N, ∏ i : Fin d, f i (X n i)) - (N : ℝ) * ∏ i : Fin d, (2 * δ i)| +
        ∑ n : Fin N, ((∏ i : Fin d, (1 + h i (X n i))) - 1) := by
    rw [localDiscrepancy_def, hcnt, hvol,
      show (∑ n : Fin N, ∏ i : Fin d, w i (X n i)) - (N : ℝ) * ∏ i : Fin d, (2 * δ i) =
        ((∑ n : Fin N, ∏ i : Fin d, f i (X n i)) - (N : ℝ) * ∏ i : Fin d, (2 * δ i)) +
          ∑ n : Fin N, ((∏ i : Fin d, w i (X n i)) - ∏ i : Fin d, f i (X n i)) by
        rw [Finset.sum_sub_distrib]; ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ htel n)))
  let α : Fin d → ℤ → ℂ := fun i m ↦
    if m = 0 then ((2 * δ i : ℝ) : ℂ)
    else -CircleMethod.vaalerDiffCoeff K (δ i) m * CircleMethod.stdExp (-((m : ℝ) * c i))
  let β : Fin d → ℤ → ℂ := fun i m ↦
    if m = 0 then ((1 + 1 / ((K : ℝ) + 1) : ℝ) : ℂ)
    else CircleMethod.vaalerErrorSumCoeff K (δ i) m * CircleMethod.stdExp (-((m : ℝ) * c i))
  have hα_exp (i : Fin d) (y : ℝ) : (f i y : ℂ) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K, α i m * CircleMethod.stdExp ((m : ℝ) * y) := by
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    dsimp only [f]
    rw [Complex.ofReal_sub, CircleMethod.vaalerSawtoothDiff_eq_sum_stdExp, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · simp [α]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
      simp only [α, hne, ↓reduceIte]
      rw [show (m : ℝ) * (y - c i) = -((m : ℝ) * c i) + (m : ℝ) * y by ring,
        CircleMethod.stdExp_add]
      ring
  have hβ_exp (i : Fin d) (y : ℝ) : ((1 + h i y : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K, β i m * CircleMethod.stdExp ((m : ℝ) * y) := by
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    dsimp only [h]
    rw [Complex.ofReal_add, Complex.ofReal_one, CircleMethod.vaalerErrorSum_eq_sum_stdExp,
      ← Finset.add_sum_erase (Finset.Icc (-(K : ℤ)) K) _ h0_mem, ← add_assoc]
    congr 1
    · simp [β]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
      simp only [β, hne, ↓reduceIte]
      rw [show (m : ℝ) * (y - c i) = -((m : ℝ) * c i) + (m : ℝ) * y by ring,
        CircleMethod.stdExp_add]
      ring
  have hF_bound :
      |(∑ n : Fin N, ∏ i : Fin d, f i (X n i)) - (N : ℝ) * ∏ i : Fin d, (2 * δ i)| ≤
        ∑ k ∈ freqBox d K, (∏ i : Fin d, ‖α i (k i)‖) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ := by
    have hnorm : |(∑ n : Fin N, ∏ i : Fin d, f i (X n i)) - (N : ℝ) * ∏ i : Fin d, (2 * δ i)| =
        ‖(∑ n : Fin N, ∏ i : Fin d,
            ∑ m ∈ Finset.Icc (-(K : ℤ)) K, α i m * CircleMethod.stdExp ((m : ℝ) * X n i)) -
          (N : ℂ) * ∏ i : Fin d, α i 0‖ := by
      simp_rw [← hα_exp, ← Complex.ofReal_prod, ← Complex.ofReal_sum]
      have h0 : ∏ i : Fin d, α i 0 = ((∏ i : Fin d, (2 * δ i) : ℝ) : ℂ) := by simp [α]
      rw [h0, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact norm_sum_sub_zero_freq_le K α X
  have hH_bound :
      ∑ n : Fin N, ((∏ i : Fin d, (1 + h i (X n i))) - 1) ≤
        (N : ℝ) * ((1 + 1 / ((K : ℝ) + 1)) ^ d - 1) +
          ∑ k ∈ freqBox d K, (∏ i : Fin d, ‖β i (k i)‖) *
            ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ := by
    have hsplit : ∑ n : Fin N, ((∏ i : Fin d, (1 + h i (X n i))) - 1) =
        (N : ℝ) * ((1 + 1 / ((K : ℝ) + 1)) ^ d - 1) +
          ((∑ n : Fin N, ∏ i : Fin d, (1 + h i (X n i))) -
            (N : ℝ) * (1 + 1 / ((K : ℝ) + 1)) ^ d) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [hsplit]
    refine add_le_add le_rfl ((le_abs_self _).trans ?_)
    have hnorm : |(∑ n : Fin N, ∏ i : Fin d, (1 + h i (X n i))) -
          (N : ℝ) * (1 + 1 / ((K : ℝ) + 1)) ^ d| =
        ‖(∑ n : Fin N, ∏ i : Fin d,
            ∑ m ∈ Finset.Icc (-(K : ℤ)) K, β i m * CircleMethod.stdExp ((m : ℝ) * X n i)) -
          (N : ℂ) * ∏ i : Fin d, β i 0‖ := by
      simp_rw [← hβ_exp, ← Complex.ofReal_prod, ← Complex.ofReal_sum]
      have h0 : ∏ i : Fin d, β i 0 = (((1 + 1 / ((K : ℝ) + 1)) ^ d : ℝ) : ℂ) := by
        simp [β, Complex.ofReal_pow]
      rw [h0, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact norm_sum_sub_zero_freq_le K β X
  have ht_half : 1 / ((K : ℝ) + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1])
  have hzero_term :
      (N : ℝ) * ((1 + 1 / ((K : ℝ) + 1)) ^ d - 1) ≤
        (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1)) := by
    have hpow := one_add_pow_sub_one_le d (by positivity) ht_half
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg N)).trans_eq (by ring)
  have hfreq_term (k : Fin d → ℤ) (hk : k ∈ freqBox d K) :
      ∏ i : Fin d, ‖α i (k i)‖ + ∏ i : Fin d, ‖β i (k i)‖ ≤
        (3 / 2 : ℝ) ^ d * (1 / prodWeight k) := by
    let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ k i ≠ 0
    have hm_pos : 1 ≤ S.card := by
      obtain ⟨hne, _⟩ := mem_freqBox.mp hk
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hm_le : S.card ≤ d := by
      simpa using Finset.card_le_univ S
    have hα_prod : ∏ i : Fin d, ‖α i (k i)‖ ≤ (1 / Real.pi) ^ S.card / prodWeight k := by
      have hp := prod_le_pow_div_prodWeight k (fun i ↦ ‖α i (k i)‖) (c₀ := 1) (c₁ := 1 / Real.pi)
        (fun _ ↦ norm_nonneg _) (by positivity)
        (fun i hz ↦ by
          simp only [α, hz, ↓reduceIte]
          rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg zero_le_two (hδ₀ i))]
          exact h2δ_le i)
        (fun i hne ↦ by
          simp only [α, hne, ↓reduceIte, norm_mul, norm_neg, CircleMethod.norm_stdExp, mul_one]
          exact (CircleMethod.norm_vaalerDiffCoeff_le K (hδ₀ i) hne).trans
            ((min_le_right _ _).trans_eq (by ring)))
      simpa [S] using hp
    have hβ_prod : ∏ i : Fin d, ‖β i (k i)‖ ≤
        (3 / 2 : ℝ) ^ (d - S.card) * (1 / 4 : ℝ) ^ S.card / prodWeight k :=
      prod_le_pow_div_prodWeight k (fun i ↦ ‖β i (k i)‖) (c₀ := 3 / 2) (c₁ := 1 / 4)
        (fun _ ↦ norm_nonneg _) (by positivity)
        (fun i hz ↦ by
          simp only [β, hz, ↓reduceIte]
          rw [Complex.norm_real,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 1 / ((K : ℝ) + 1))]
          linarith)
        (fun i hne ↦ by
          simp only [β, hne, ↓reduceIte, norm_mul, CircleMethod.norm_stdExp, mul_one]
          exact (norm_vaalerErrorSumCoeff_le_inv_four_mul_abs K (δ i) hne).trans_eq (by ring))
    calc ∏ i : Fin d, ‖α i (k i)‖ + ∏ i : Fin d, ‖β i (k i)‖
        ≤ ((1 / Real.pi) ^ S.card + (3 / 2 : ℝ) ^ (d - S.card) * (1 / 4 : ℝ) ^ S.card) /
            prodWeight k := by
          rw [add_div]
          exact add_le_add hα_prod hβ_prod
      _ ≤ (3 / 2 : ℝ) ^ d / prodWeight k :=
          div_le_div_of_nonneg_right (inv_pi_pow_add_three_halves_pow_le hm_pos hm_le)
            (prodWeight_pos k).le
      _ = (3 / 2 : ℝ) ^ d * (1 / prodWeight k) := by ring
  calc |localDiscrepancy P (axisBox a b)|
      ≤ (N : ℝ) * ((1 + 1 / ((K : ℝ) + 1)) ^ d - 1) +
          ∑ k ∈ freqBox d K, (∏ i : Fin d, ‖α i (k i)‖ + ∏ i : Fin d, ‖β i (k i)‖) *
            ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ := by
        refine hdecomp.trans ((add_le_add hF_bound hH_bound).trans_eq ?_)
        rw [add_left_comm, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1)) +
          ∑ k ∈ freqBox d K, ((3 / 2 : ℝ) ^ d * (1 / prodWeight k)) *
            ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ :=
        add_le_add hzero_term (Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_right (hfreq_term k hk) (norm_nonneg _))
    _ = (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
          ∑ k ∈ freqBox d K, (1 / prodWeight k) *
            ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Multidimensional Erdős–Turán–Koksma–Szüsz Inequality** (unnormalized extreme $L_\infty$
discrepancy; Cochrane, Drmota–Tichy): for every $d, N, K \in \mathbb{N}$ and every $N$-point
configuration $X$ in $\mathbb{R}^d$,
$D_N(\{X\}) \le (3/2)^d \bigl(2 N / (K + 1) +
\sum_{k \in \mathcal{B}_d(K)} r(k)^{-1} |\sum_{n=0}^{N-1} \mathrm{e}(k \cdot X_n)|\bigr)$. -/
theorem linfExtremeDiscrepancy_fract_le_etks {d N : ℕ} (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfExtremeDiscrepancy (fun n i ↦ Int.fract (X n i)) ≤
      (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  rw [linfExtremeDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy (fun n i ↦ Int.fract (X n i)) (axisBox 0 0)|,
    0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨a, ha, b, hb, hab, rfl⟩
  exact abs_localDiscrepancy_fract_axisBox_le_etks X ha hb hab K

/-- Unnormalized $L_\infty$ star discrepancy specialization of the multidimensional
Erdős–Turán–Koksma–Szüsz inequality. -/
theorem linfStarDiscrepancy_fract_le_etks {d N : ℕ} (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfStarDiscrepancy (fun n i ↦ Int.fract (X n i)) ≤
      (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) :=
  (linfStarDiscrepancy_le_extreme _).trans (linfExtremeDiscrepancy_fract_le_etks X K)

/-- **Normalized Multidimensional Erdős–Turán–Koksma–Szüsz Inequality** (Cochrane, Drmota–Tichy):
for $N \ge 1$, dividing by $N$ bounds $D_N(\{X\}) / N$ by
$(3/2)^d \bigl(2 / (K + 1) + \sum_{k \in \mathcal{B}_d(K)} r(k)^{-1}
|N^{-1} \sum_{n=0}^{N-1} \mathrm{e}(k \cdot X_n)|\bigr)$. -/
theorem linfExtremeDiscrepancy_fract_div_le_etks {d N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfExtremeDiscrepancy (fun n i ↦ Int.fract (X n i)) / (N : ℝ) ≤
      (3 / 2 : ℝ) ^ d * (2 / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖(1 / (N : ℂ)) *
            ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (div_le_iff₀ hN_pos).mpr
    ((linfExtremeDiscrepancy_fract_le_etks X K).trans_eq ?_)
  rw [show (3 / 2 : ℝ) ^ d *
        (2 / ((K : ℝ) + 1) +
          ∑ k ∈ freqBox d K, (1 / prodWeight k) *
            ‖(1 / (N : ℂ)) *
              ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) * (N : ℝ) =
      (3 / 2 : ℝ) ^ d * ((N : ℝ) * (2 / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖(1 / (N : ℂ)) *
            ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖)) by ring]
  congr 1
  rw [mul_add, Finset.mul_sum]
  congr 1
  · field_simp [hN_pos.ne']
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    field_simp [hN_pos.ne']

/-- Normalized $L_\infty$ star discrepancy specialization of the multidimensional
Erdős–Turán–Koksma–Szüsz inequality for $N \ge 1$. -/
theorem linfStarDiscrepancy_fract_div_le_etks {d N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfStarDiscrepancy (fun n i ↦ Int.fract (X n i)) / (N : ℝ) ≤
      (3 / 2 : ℝ) ^ d * (2 / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖(1 / (N : ℂ)) *
            ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) :=
  (div_le_div_of_nonneg_right (linfStarDiscrepancy_le_extreme _) (Nat.cast_nonneg N)).trans
    (linfExtremeDiscrepancy_fract_div_le_etks hN X K)

/-! ### 4. Box-Hitting Criterion and Planar Benchmark Witnesses -/

/-- **Axis-Aligned Box-Hitting Criterion**: if $N \ge 1$, $a, b \in [0, 1]^d$ satisfy $a \le b$,
and $D_N(\{X\}) / N < \prod_{i=1}^d (b_i - a_i)$, then some point $\{X_n\}$ lies in $[a, b)$. -/
theorem exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt {d N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Fin d → ℝ} {a b : Fin d → ℝ} (ha : a ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hb : b ∈ Set.Icc (0 : Fin d → ℝ) 1) (hab : ∀ i, a i ≤ b i)
    (hlt : linfExtremeDiscrepancy (fun n i ↦ Int.fract (X n i)) / (N : ℝ) <
      ∏ i : Fin d, (b i - a i)) :
    ∃ n : Fin N, (fun i ↦ Int.fract (X n i)) ∈ axisBox a b := by
  classical
  by_contra hmiss
  push Not at hmiss
  let P : Fin N → Fin d → ℝ := fun n i ↦ Int.fract (X n i)
  have hcnt : pointCount P (axisBox a b) = 0 := by
    rw [pointCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun n _ ↦ hmiss n
  have hloc : |localDiscrepancy P (axisBox a b)| = (N : ℝ) * ∏ i : Fin d, (b i - a i) := by
    rw [localDiscrepancy_def, hcnt, Nat.cast_zero, zero_sub, abs_neg, volume_real_axisBox hab,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N)
        (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)))]
  have hle : (N : ℝ) * (∏ i : Fin d, (b i - a i)) ≤ linfExtremeDiscrepancy P := by
    rw [← hloc]
    exact abs_localDiscrepancy_le_linfExtremeDiscrepancy P ha hb hab
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlt' : linfExtremeDiscrepancy P < (∏ i : Fin d, (b i - a i)) * (N : ℝ) :=
    (div_lt_iff₀ hN_pos).mp hlt
  linarith

/-- **Exponential-Sum Box-Hitting Criterion**: if $N \ge 1$, $a, b \in [0, 1]^d$ satisfy $a \le b$,
and the normalized Erdős–Turán–Koksma–Szüsz bound at cutoff $K$ is strictly smaller than
$\prod_{i=1}^d (b_i - a_i)$, then $\{X_n\} \in [a, b)$ for some $n \in \mathrm{Fin}\,N$. -/
theorem exists_fract_mem_axisBox_of_etks_lt {d N : ℕ} (hN : 1 ≤ N)
    {X : Fin N → Fin d → ℝ} {a b : Fin d → ℝ} (ha : a ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hb : b ∈ Set.Icc (0 : Fin d → ℝ) 1) (hab : ∀ i, a i ≤ b i) (K : ℕ)
    (hlt : (3 / 2 : ℝ) ^ d * (2 / ((K : ℝ) + 1) +
        ∑ k ∈ freqBox d K, (1 / prodWeight k) *
          ‖(1 / (N : ℂ)) *
            ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) <
      ∏ i : Fin d, (b i - a i)) :
    ∃ n : Fin N, (fun i ↦ Int.fract (X n i)) ∈ axisBox a b :=
  exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt hN ha hb hab
    ((linfExtremeDiscrepancy_fract_div_le_etks hN X K).trans_lt hlt)

private lemma fract_planar_grid_eq {M : ℕ} (hM : 1 ≤ M) :
    (fun (n : Fin (M * M)) (i : Fin 2) ↦
        Int.fract
          ((![((finProdFinEquiv.symm n).1 : ℝ) / M,
              ((finProdFinEquiv.symm n).2 : ℝ) / M] : Fin 2 → ℝ) i)) =
      fun n ↦
        ![((finProdFinEquiv.symm n).1 : ℝ) / M, ((finProdFinEquiv.symm n).2 : ℝ) / M] := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  ext n i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
      (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr (Fin.is_lt _))⟩
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
      (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr (Fin.is_lt _))⟩

/-- Positive witness (planar regular grid): for every $M \ge 1$, the $M^2$-point regular grid in
$[0, 1)^2$ has vanishing exponential sums on $\mathcal{B}_2(M - 1)$ and satisfies
$D_{M^2}(\mathcal{G}_M) / M^2 \le 9 / (2 M)$ by the Erdős–Turán–Koksma–Szüsz inequality at
$K = M - 1$. -/
theorem linfExtremeDiscrepancy_planar_grid_div_le {M : ℕ} (hM : 1 ≤ M) :
    linfExtremeDiscrepancy
        (fun n : Fin (M * M) ↦
          ![((finProdFinEquiv.symm n).1 : ℝ) / M, ((finProdFinEquiv.symm n).2 : ℝ) / M]) /
      ((M * M : ℕ) : ℝ) ≤ 9 / (2 * (M : ℝ)) := by
  let G : Fin (M * M) → Fin 2 → ℝ := fun n ↦
    ![((finProdFinEquiv.symm n).1 : ℝ) / M, ((finProdFinEquiv.symm n).2 : ℝ) / M]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hfract : (fun n i ↦ Int.fract (G n i)) = G := fract_planar_grid_eq hM
  have hN1 : 1 ≤ M * M := Nat.mul_pos hM hM
  have hetks := linfExtremeDiscrepancy_fract_div_le_etks hN1 G (M - 1)
  rw [hfract] at hetks
  have hsum_zero : ∀ k ∈ freqBox 2 (M - 1),
      ∑ n : Fin (M * M), CircleMethod.stdExp (∑ i : Fin 2, (k i : ℝ) * G n i) = 0 := by
    intro k hk
    obtain ⟨hne, hbdd⟩ := mem_freqBox.mp hk
    have hexp : ∑ n : Fin (M * M), CircleMethod.stdExp (∑ i : Fin 2, (k i : ℝ) * G n i) =
        (∑ u ∈ Finset.range M, CircleMethod.stdExp (((u : ℝ) * (k 0 : ℝ)) / M)) *
          (∑ v ∈ Finset.range M, CircleMethod.stdExp (((v : ℝ) * (k 1 : ℝ)) / M)) := by
      have h1d (m : ℤ) :
          ∑ u : Fin M, CircleMethod.stdExp ((m : ℝ) * ((u : ℝ) / M)) =
            ∑ u ∈ Finset.range M, CircleMethod.stdExp (((u : ℝ) * (m : ℝ)) / M) := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun u : ℕ ↦ CircleMethod.stdExp (((u : ℝ) * (m : ℝ)) / M)) M]
        exact Finset.sum_congr rfl fun u _ ↦ by congr 1; ring
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [G, Equiv.symm_apply_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, CircleMethod.stdExp_add]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, h1d (k 0), h1d (k 1)]
    rw [hexp, CircleMethod.sum_range_stdExp_int_mul_div, CircleMethod.sum_range_stdExp_int_mul_div]
    have hndvd_of_ne (i : Fin 2) (hi : k i ≠ 0) : ¬ ((M : ℤ) ∣ k i) := fun hdvd ↦ by
      have h1 : (M : ℤ) ≤ |k i| := Int.le_of_dvd (abs_pos.mpr hi) ((dvd_abs (M : ℤ) (k i)).mpr hdvd)
      have h2 := hbdd i
      omega
    by_cases hk0 : k 0 = 0
    · have hk1 : k 1 ≠ 0 := fun hk1 ↦ hne (funext fun i ↦ by fin_cases i <;> assumption)
      simp [hndvd_of_ne 1 hk1]
    · simp [hndvd_of_ne 0 hk0]
  refine hetks.trans_eq ?_
  rw [Finset.sum_eq_zero (fun k hk ↦ by rw [hsum_zero k hk, mul_zero, norm_zero, mul_zero]),
    add_zero, Nat.cast_sub hM]
  field_simp [hM_pos.ne']
  ring

/-- Concrete positive box-hitting witness: via the Erdős–Turán–Koksma–Szüsz bound on the $10 \times
10$ planar grid ($9 / 20 < 16 / 25$), some grid point lies in $[1/10, 9/10)^2$. -/
theorem exists_planar_grid_mem_axisBox :
    ∃ n : Fin (10 * 10),
      (![((finProdFinEquiv.symm n).1 : ℝ) / 10, ((finProdFinEquiv.symm n).2 : ℝ) / 10] :
        Fin 2 → ℝ) ∈ axisBox ![1 / 10, 1 / 10] ![9 / 10, 9 / 10] := by
  let G : Fin (10 * 10) → Fin 2 → ℝ := fun n ↦
    ![((finProdFinEquiv.symm n).1 : ℝ) / 10, ((finProdFinEquiv.symm n).2 : ℝ) / 10]
  have hfract : (fun n i ↦ Int.fract (G n i)) = G := fract_planar_grid_eq (by norm_num)
  have ha : (![1 / 10, 1 / 10] : Fin 2 → ℝ) ∈ Set.Icc 0 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hb : (![9 / 10, 9 / 10] : Fin 2 → ℝ) ∈ Set.Icc 0 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hab : ∀ i : Fin 2, (![1 / 10, 1 / 10] : Fin 2 → ℝ) i ≤ (![9 / 10, 9 / 10] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hlt : linfExtremeDiscrepancy (fun n i ↦ Int.fract (G n i)) / ((10 * 10 : ℕ) : ℝ) <
      ∏ i : Fin 2, ((![9 / 10, 9 / 10] : Fin 2 → ℝ) i - (![1 / 10, 1 / 10] : Fin 2 → ℝ) i) := by
    rw [hfract]
    refine (linfExtremeDiscrepancy_planar_grid_div_le (by norm_num : 1 ≤ 10)).trans_lt ?_
    rw [Fin.prod_univ_two]
    norm_num
  obtain ⟨n, hn⟩ := exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt
    (by norm_num : 1 ≤ 10 * 10) ha hb hab hlt
  rw [congr_fun hfract n] at hn
  exact ⟨n, hn⟩

/-- Negative witness (planar diagonal obstruction): for every $N \in \mathbb{N}$, no fractional-part
point of the planar diagonal configuration $n \mapsto (n / 2, n / 2)$ belongs to the off-diagonal
quadrant $[0, 1/2) \times [1/2, 1)$. -/
theorem not_exists_planar_diag_fract_mem_offDiag_axisBox (N : ℕ) :
    ¬ ∃ n : Fin N,
      (fun _ : Fin 2 ↦ Int.fract ((n : ℝ) / 2)) ∈ axisBox ![0, 1 / 2] ![1 / 2, 1] := by
  rintro ⟨n, hmem⟩
  have h0 := mem_axisBox.mp hmem 0
  have h1 := mem_axisBox.mp hmem 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Set.mem_Ico] at h0 h1
  linarith

/-- Negative witness lower bound: for every $N \ge 1$, the planar diagonal configuration
$n \mapsto (n / 2, n / 2)$ has normalized extreme discrepancy at least $1 / 4$. -/
theorem quarter_le_linfExtremeDiscrepancy_planar_diag_div {N : ℕ} (hN : 1 ≤ N) :
    (1 / 4 : ℝ) ≤
      linfExtremeDiscrepancy (fun (n : Fin N) (_ : Fin 2) ↦ Int.fract ((n : ℝ) / 2)) / (N : ℝ) := by
  by_contra hlt
  push Not at hlt
  have ha : (![0, 1 / 2] : Fin 2 → ℝ) ∈ Set.Icc 0 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hb : (![1 / 2, 1] : Fin 2 → ℝ) ∈ Set.Icc 0 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hab : ∀ i : Fin 2, (![0, 1 / 2] : Fin 2 → ℝ) i ≤ (![1 / 2, 1] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hprod :
      ∏ i : Fin 2, ((![1 / 2, 1] : Fin 2 → ℝ) i - (![0, 1 / 2] : Fin 2 → ℝ) i) = 1 / 4 := by
    rw [Fin.prod_univ_two]; norm_num
  exact not_exists_planar_diag_fract_mem_offDiag_axisBox N
    (exists_fract_mem_axisBox_of_linfExtremeDiscrepancy_div_lt hN ha hb hab (hprod ▸ hlt))

/-- Negative witness exponential-sum non-cancellation: at the anti-diagonal frequency
$\mathbf{k} = (1, -1) \in \mathcal{B}_2(1)$, the planar diagonal configuration $n \mapsto
(n / 2, n / 2)$ has full exponential-sum modulus $N$. -/
theorem norm_sum_stdExp_planar_diag_antiDiag (N : ℕ) :
    ![1, -1] ∈ freqBox 2 1 ∧
      ‖∑ n : Fin N, CircleMethod.stdExp
          (∑ i : Fin 2, ((![1, -1] : Fin 2 → ℤ) i : ℝ) * ((n : ℝ) / 2))‖ = N := by
  refine ⟨?_, ?_⟩
  · rw [mem_freqBox]
    refine ⟨fun h0 ↦ by simpa using congr_fun h0 0, fun i ↦ by fin_cases i <;> norm_num⟩
  · have hzero (n : Fin N) :
        ∑ i : Fin 2, ((![1, -1] : Fin 2 → ℤ) i : ℝ) * ((n : ℝ) / 2) = 0 := by
      rw [Fin.sum_univ_two]; norm_num
    simp [hzero]

end NumberTheory.Discrepancy
