module

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.NearestNeighbor

import Mathlib.Tactic.FinCases

/-!
# Stepline `(r + 2)`-Term Recurrences for Multiple Orthogonal Polynomials

Stepline recurrence relations for Type I and Type II multiple orthogonal polynomials
(`Polynomial.typeIIMOP`, `Polynomial.typeIMOP`) along `Polynomial.steplineIndex r`:

1. **General `(r + 2)`-term stepline recurrences (`Polynomial.steplineRecCoeff`,
   `Polynomial.stepline_recurrence_typeII`, `Polynomial.stepline_recurrence_typeI`,
   `Polynomial.typeIFunction_stepline_recurrence`, `Polynomial.steplineRecCoeff_r_ne_zero`)**:
   expansion of `X * P_n` and `X * A_n` along `steplineIndex r`, together with nonvanishing of the
   lowest band coefficient `c_{n, r}` for `r ≤ n`.
2. **Filipuk–Haneczok–Van Assche `r = 2` formulas (`Polynomial.steplineRecCoeff_zero_even`,
   `Polynomial.steplineRecCoeff_zero_odd`, `Polynomial.steplineRecCoeff_one_even`,
   `Polynomial.steplineRecCoeff_one_odd`, `Polynomial.steplineRecCoeff_two_even`,
   `Polynomial.steplineRecCoeff_two_odd`)**: explicit formulas expressing the four-term stepline
   coefficients `(b_n, c_n, d_n)` in terms of nearest-neighbor coefficients `nnCoeffA` and
   `nnCoeffB`.

## Main declarations

* `Polynomial.steplineIndex_add_r`, `Polynomial.steplineRecCoeff`,
  `Polynomial.steplineRecCoeff_def`, `Polynomial.stepline_recurrence_typeII`,
  `Polynomial.stepline_recurrence_typeI`, `Polynomial.typeIFunction_stepline_recurrence`,
  `Polynomial.steplineRecCoeff_r_ne_zero`.
* `Polynomial.steplineRecCoeff_zero_even`, `Polynomial.steplineRecCoeff_zero_odd`,
  `Polynomial.steplineRecCoeff_one_even`, `Polynomial.steplineRecCoeff_one_odd`,
  `Polynomial.steplineRecCoeff_two_even`, `Polynomial.steplineRecCoeff_two_odd`.
-/

public section
noncomputable section

open Finset MeasureTheory

namespace Polynomial

private lemma integrable_eval_mul_pow_of_moments {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (P : ℝ[X]) (k : ℕ) : Integrable (fun x : ℝ ↦ P.eval x * x ^ k) μ := by
  simpa only [eval_X_pow] using integrable_mul_eval_of_hasFiniteMoments hμ P (X ^ k)

private lemma C_mul_mem_degreeLT {m : ℕ} (c : ℝ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ m) : C c * p ∈ Polynomial.degreeLT ℝ m := by
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ c hp

section Stepline

/-- Shifting a stepline index by `r` (`1 ≤ r`) adds `1` to every coordinate:
`steplineIndex r (m + r) = steplineIndex r m + fun _ ↦ 1`. -/
theorem steplineIndex_add_r {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    steplineIndex r (m + r) = steplineIndex r m + fun _ ↦ 1 := by
  ext j
  simp only [steplineIndex_def, Pi.add_apply, Nat.add_div_right _ hr, Nat.add_mod_right]
  omega

/-- The `j`-th stepline `(r + 2)`-term recurrence coefficient `c_{n, j}`, defined as
`⟨A_{n - j + 1}, x P_n⟩_μ` for `j ≤ n` and `0` for `j > n`. -/
def steplineRecCoeff {r : ℕ} (μ : Fin r → Measure ℝ) (n j : ℕ) : ℝ :=
  if j ≤ n then
    typeIPairing μ (typeIMOP μ (steplineIndex r (n - j + 1)))
      (X * typeIIMOP μ (steplineIndex r n)).eval
  else 0

/-- Definitional unfolding of `Polynomial.steplineRecCoeff`. -/
lemma steplineRecCoeff_def {r : ℕ} (μ : Fin r → Measure ℝ) (n j : ℕ) :
    steplineRecCoeff μ n j =
      if j ≤ n then
        typeIPairing μ (typeIMOP μ (steplineIndex r (n - j + 1)))
          (X * typeIIMOP μ (steplineIndex r n)).eval
      else 0 := by
  rfl

@[simp, grind =]
lemma steplineRecCoeff_of_lt {r : ℕ} (μ : Fin r → Measure ℝ) {n j : ℕ} (h : n < j) :
    steplineRecCoeff μ n j = 0 := by
  simp [steplineRecCoeff_def, not_le.mpr h]

/-- **Type II stepline `(r + 2)`-term recurrence**: for `1 ≤ r`, whenever all stepline indices
`m ≤ n + 1` are normal,
`X * P_n = P_{n + 1} + ∑ j ∈ range (r + 1), c_{n, j} * P_{n - j}`. -/
theorem stepline_recurrence_typeII {r : ℕ} (hr : 1 ≤ r) {μ : Fin r → Measure ℝ} (n : ℕ)
    (hn : ∀ m ≤ n + 1, IsNormalMultiIndex μ (steplineIndex r m)) :
    X * typeIIMOP μ (steplineIndex r n) =
      typeIIMOP μ (steplineIndex r (n + 1)) +
        ∑ j ∈ Finset.range (r + 1),
          C (steplineRecCoeff μ n j) * typeIIMOP μ (steplineIndex r (n - j)) := by
  let P : ℕ → ℝ[X] := fun m ↦ typeIIMOP μ (steplineIndex r m)
  have hμ : ∀ j, HasFiniteMoments (μ j) := (isNormalMultiIndex_iff.mp (hn 0 (Nat.zero_le _))).1
  let D : ℝ[X] := X * P n - P (n + 1)
  have hD_lt : D ∈ Polynomial.degreeLT ℝ (n + 1) := by
    have hXP_m : (X * P n).Monic := Polynomial.monic_X.mul (monic_typeIIMOP μ _)
    have hP1_m : (P (n + 1)).Monic := monic_typeIIMOP μ _
    have hXP_d : (X * P n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hXP_m.ne_zero,
        Polynomial.natDegree_X_mul (ne_zero_typeIIMOP μ _), natDegree_typeIIMOP,
        multiIndexNorm_steplineIndex hr]
    have hP1_d : (P (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hP1_m.ne_zero, natDegree_typeIIMOP,
        multiIndexNorm_steplineIndex hr]
    rw [Polynomial.mem_degreeLT]
    by_cases hD0 : D = 0
    · rw [hD0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [← hXP_d]
      exact Polynomial.degree_sub_lt_left (hXP_d.trans hP1_d.symm) hXP_m.ne_zero
        (by rw [hXP_m.leadingCoeff, hP1_m.leadingCoeff])
  obtain ⟨α, hα⟩ := exists_sum_typeIIMOP_eq_of_mem_degreeLT μ (steplineIndex r)
    (multiIndexNorm_steplineIndex hr) hD_lt
  have hα_val : ∀ ℓ ≤ n, α ℓ = steplineRecCoeff μ n (n - ℓ) := by
    intro ℓ hℓ
    let Aℓ := typeIMOP μ (steplineIndex r (ℓ + 1))
    have hℓ_pair := congrArg (fun q : ℝ[X] ↦ typeIPairing μ Aℓ q.eval) hα
    have hD_pair : typeIPairing μ Aℓ D.eval =
        typeIPairing μ Aℓ (X * P n).eval - typeIPairing μ Aℓ (P (n + 1)).eval :=
      typeIPairing_right_sub_eval hμ Aℓ (X * P n) (P (n + 1))
    have hP1_pair : typeIPairing μ Aℓ (P (n + 1)).eval = 0 := by
      have hp := typeIPairing_stepline hr (by omega : 1 ≤ ℓ + 1) (hn (n + 1) le_rfl)
        (hn (ℓ + 1) (by omega))
      rwa [ite_eq_right (by omega)] at hp
    have hsum_pair : typeIPairing μ Aℓ (∑ k ∈ Finset.range (n + 1), C (α k) * P k).eval =
        ∑ k ∈ Finset.range (n + 1), α k * typeIPairing μ Aℓ (P k).eval := by
      rw [typeIPairing_right_sum_eval hμ]
      exact Finset.sum_congr rfl fun k _ ↦ typeIPairing_right_C_mul_eval (α k) Aℓ (P k)
    have hsum_single : ∑ k ∈ Finset.range (n + 1), α k * typeIPairing μ Aℓ (P k).eval = α ℓ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : ℓ < n + 1))]
      have hself : typeIPairing μ Aℓ (P ℓ).eval = 1 := by
        simpa [Aℓ, P] using
          typeIPairing_stepline hr (by omega : 1 ≤ ℓ + 1) (hn ℓ (by omega)) (hn (ℓ + 1) (by omega))
      have hzero : ∑ k ∈ (Finset.range (n + 1)).erase ℓ,
          α k * typeIPairing μ Aℓ (P k).eval = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkne : k ≠ ℓ := (Finset.mem_erase.mp hk).1
        have hklt : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
        have hkp := typeIPairing_stepline hr (by omega : 1 ≤ ℓ + 1)
          (hn k (by omega)) (hn (ℓ + 1) (by omega))
        rw [ite_eq_right (by omega)] at hkp
        rw [show typeIPairing μ Aℓ (P k).eval = 0 from hkp, mul_zero]
      rw [hself, mul_one, hzero, add_zero]
    rw [hD_pair, hP1_pair, sub_zero, hsum_pair, hsum_single] at hℓ_pair
    rw [steplineRecCoeff_def, ite_eq_left (Nat.sub_le n ℓ),
      show n - (n - ℓ) + 1 = ℓ + 1 by omega]
    exact hℓ_pair.symm
  have hα_van : ∀ ℓ : ℕ, ℓ + r < n → α ℓ = 0 := by
    intro ℓ hℓr
    rw [hα_val ℓ (by omega), steplineRecCoeff_def,
      ite_eq_left (Nat.sub_le n ℓ),
      show n - (n - ℓ) + 1 = ℓ + 1 by omega, typeIPairing_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hdeg_X : X * typeIMOP μ (steplineIndex r (ℓ + 1)) j ∈
        Polynomial.degreeLT ℝ (steplineIndex r n j) := by
      have hstep : steplineIndex r (ℓ + 1) j + 1 ≤ steplineIndex r n j := by
        have hadd := congrFun (steplineIndex_add_r hr (ℓ + 1)) j
        simp only [Pi.add_apply] at hadd
        rw [← hadd]
        exact steplineIndex_mono hr (by omega) j
      have hdeg_lt :=
        Polynomial.mem_degreeLT.mp (typeIMOP_mem_degreeLT μ (steplineIndex r (ℓ + 1)) j)
      rw [Polynomial.mem_degreeLT]
      by_cases hA0 : typeIMOP μ (steplineIndex r (ℓ + 1)) j = 0
      · simp [hA0]
      · have hnat : (typeIMOP μ (steplineIndex r (ℓ + 1)) j).natDegree <
            steplineIndex r (ℓ + 1) j := by
          rwa [Polynomial.degree_eq_natDegree hA0, Nat.cast_lt] at hdeg_lt
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hA0]
        exact_mod_cast (by omega : 1 + (typeIMOP μ (steplineIndex r (ℓ + 1)) j).natDegree <
          steplineIndex r n j)
    have hfun : (fun x : ℝ ↦ (X * P n).eval x * (typeIMOP μ (steplineIndex r (ℓ + 1)) j).eval x) =
        fun x : ℝ ↦ (P n).eval x * (X * typeIMOP μ (steplineIndex r (ℓ + 1)) j).eval x := by
      ext x; simp; ring
    rw [hfun]
    exact ((isTypeIIMOP_typeIIMOP (hn n (by omega))).integral_eval_mul_eq_zero_of_mem_degreeLT
      hdeg_X).2
  have hsum_split : ∑ k ∈ Finset.range (n + 1), C (α k) * P k =
      ∑ j ∈ Finset.range (r + 1), C (steplineRecCoeff μ n j) * P (n - j) := by
    have h1 : ∑ k ∈ Finset.range (n + 1), C (α k) * P k =
        ∑ k ∈ Finset.Ico (n - min r n) (n + 1), C (α k) * P k := by
      have hsub : Finset.Ico (n - min r n) (n + 1) ⊆ Finset.range (n + 1) := fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      rw [← Finset.sum_subset hsub]
      intro k hk hnot
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Ico, not_and] at hnot
      have hk_lt : k < n - min r n := not_le.mp fun hle ↦ hnot hle hk
      rw [hα_van k (by omega), map_zero, zero_mul]
    have h2 : ∑ j ∈ Finset.range (r + 1), C (steplineRecCoeff μ n j) * P (n - j) =
        ∑ j ∈ Finset.range (min r n + 1), C (steplineRecCoeff μ n j) * P (n - j) := by
      have hsub : Finset.range (min r n + 1) ⊆ Finset.range (r + 1) :=
        Finset.range_mono (Nat.add_le_add_right (min_le_left r n) 1)
      rw [← Finset.sum_subset hsub]
      intro j hj hnot
      rw [Finset.mem_range] at hj hnot
      rw [steplineRecCoeff_of_lt μ (by omega), map_zero, zero_mul]
    rw [h1, h2]
    refine Finset.sum_bij (fun k _ ↦ n - k)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
      (fun j hj ↦ ⟨n - j, Finset.mem_Ico.mpr
        ⟨by have := Finset.mem_range.mp hj; omega, by have := Finset.mem_range.mp hj; omega⟩,
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun k hk ↦ by
        have hkm := Finset.mem_Ico.mp hk
        rw [hα_val k (by omega), show n - (n - k) = k by omega])
  have hXP : X * P n = P (n + 1) + D := by simp [D]
  rw [hXP, hα, hsum_split]

/-- **Type I stepline `(r + 2)`-term recurrence**: for `1 ≤ r` and `1 ≤ n`, whenever all stepline
indices `m ≤ n + r` are normal,
`X * A_n = A_{n - 1} + ∑ j ∈ range (r + 1), c_{n + j - 1, j} * A_{n + j}` componentwise. -/
theorem stepline_recurrence_typeI {r : ℕ} (hr : 1 ≤ r) {μ : Fin r → Measure ℝ} {n : ℕ}
    (hn1 : 1 ≤ n) (hn : ∀ m ≤ n + r, IsNormalMultiIndex μ (steplineIndex r m)) :
    (fun i : Fin r ↦ X * typeIMOP μ (steplineIndex r n) i) =
      fun i : Fin r ↦ typeIMOP μ (steplineIndex r (n - 1)) i +
        ∑ j ∈ Finset.range (r + 1),
          C (steplineRecCoeff μ (n + j - 1) j) * typeIMOP μ (steplineIndex r (n + j)) i := by
  let P : ℕ → ℝ[X] := fun m ↦ typeIIMOP μ (steplineIndex r m)
  let A : ℕ → Fin r → ℝ[X] := fun m ↦ typeIMOP μ (steplineIndex r m)
  have hμ : ∀ j, HasFiniteMoments (μ j) := (isNormalMultiIndex_iff.mp (hn 0 (Nat.zero_le _))).1
  let E : Fin r → ℝ[X] := fun i ↦
    X * A n i - A (n - 1) i -
      ∑ j ∈ Finset.range (r + 1), C (steplineRecCoeff μ (n + j - 1) j) * A (n + j) i
  have hE_deg : ∀ i : Fin r, E i ∈ Polynomial.degreeLT ℝ (steplineIndex r (n + r) i) := by
    intro i
    have hadd := congrFun (steplineIndex_add_r hr n) i
    simp only [Pi.add_apply] at hadd
    have hXA : X * A n i ∈ Polynomial.degreeLT ℝ (steplineIndex r (n + r) i) := by
      have hlt := Polynomial.mem_degreeLT.mp (typeIMOP_mem_degreeLT μ (steplineIndex r n) i)
      rw [Polynomial.mem_degreeLT, hadd]
      by_cases hA0 : A n i = 0
      · simp [hA0]
      · have hnat : (A n i).natDegree < steplineIndex r n i := by
          rwa [Polynomial.degree_eq_natDegree hA0, Nat.cast_lt] at hlt
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hA0]
        exact_mod_cast (by omega : 1 + (A n i).natDegree < steplineIndex r n i + 1)
    have hAm : A (n - 1) i ∈ Polynomial.degreeLT ℝ (steplineIndex r (n + r) i) :=
      Polynomial.degreeLT_mono (steplineIndex_mono hr (by omega) i)
        (typeIMOP_mem_degreeLT μ (steplineIndex r (n - 1)) i)
    have hsum : ∑ j ∈ Finset.range (r + 1),
        C (steplineRecCoeff μ (n + j - 1) j) * A (n + j) i ∈
          Polynomial.degreeLT ℝ (steplineIndex r (n + r) i) := by
      refine Submodule.sum_mem _ fun j hj ↦ C_mul_mem_degreeLT _ ?_
      have hjle : n + j ≤ n + r :=
        Nat.add_le_add_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) n
      exact Polynomial.degreeLT_mono (steplineIndex_mono hr hjle i)
        (typeIMOP_mem_degreeLT μ (steplineIndex r (n + j)) i)
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hXA hAm) hsum
  have hE_P : ∀ k < n + r, typeIPairing μ E (P k).eval = 0 := by
    intro k hk
    have hE_pair : typeIPairing μ E (P k).eval =
        typeIPairing μ (A n) (X * P k).eval - typeIPairing μ (A (n - 1)) (P k).eval -
          ∑ j ∈ Finset.range (r + 1),
            steplineRecCoeff μ (n + j - 1) j * typeIPairing μ (A (n + j)) (P k).eval := by
      simp only [E]
      rw [typeIPairing_sub_eval hμ _ _ (P k), typeIPairing_sub_eval hμ _ _ (P k),
        typeIPairing_X_mul_eval, typeIPairing_sum_eval hμ]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦
        typeIPairing_C_mul_eval (steplineRecCoeff μ (n + j - 1) j) (A (n + j)) (P k)
    have hXk := stepline_recurrence_typeII hr k (fun m hm ↦ hn m (by omega))
    have hAn_Xk : typeIPairing μ (A n) (X * P k).eval =
        typeIPairing μ (A n) (P (k + 1)).eval +
          ∑ j ∈ Finset.range (r + 1),
            steplineRecCoeff μ k j * typeIPairing μ (A n) (P (k - j)).eval := by
      rw [hXk, typeIPairing_right_add_eval hμ, typeIPairing_right_sum_eval hμ]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ typeIPairing_right_C_mul_eval _ _ _
    have hhead : typeIPairing μ (A n) (P (k + 1)).eval -
        typeIPairing μ (A (n - 1)) (P k).eval = 0 := by
      have h1 : typeIPairing μ (A n) (P (k + 1)).eval = if n = k + 2 then 1 else 0 := by
        simpa [A, P] using typeIPairing_stepline hr hn1 (hn (k + 1) (by omega)) (hn n (by omega))
      have h2 : typeIPairing μ (A (n - 1)) (P k).eval = if n = k + 2 then 1 else 0 := by
        rcases Nat.eq_or_lt_of_le hn1 with rfl | hn2
        · simp [A]
        · have h := typeIPairing_stepline hr (by omega : 1 ≤ n - 1) (hn k (by omega))
            (hn (n - 1) (by omega))
          have hiff : n - 1 = k + 1 ↔ n = k + 2 := by omega
          simpa [A, P, hiff] using h
      rw [h1, h2, sub_self]
    have htail : ∑ j ∈ Finset.range (r + 1),
          steplineRecCoeff μ k j * typeIPairing μ (A n) (P (k - j)).eval =
        ∑ j ∈ Finset.range (r + 1),
          steplineRecCoeff μ (n + j - 1) j * typeIPairing μ (A (n + j)) (P k).eval := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrhs : typeIPairing μ (A (n + j)) (P k).eval = if n + j = k + 1 then 1 else 0 := by
        simpa [A, P] using
          typeIPairing_stepline hr (by omega : 1 ≤ n + j) (hn k (by omega)) (hn (n + j) (by omega))
      by_cases hjk : j ≤ k
      · have hlhs : typeIPairing μ (A n) (P (k - j)).eval = if n + j = k + 1 then 1 else 0 := by
          have h := typeIPairing_stepline hr hn1 (hn (k - j) (by omega)) (hn n (by omega))
          have hiff : n = k - j + 1 ↔ n + j = k + 1 := by omega
          simpa [A, P, hiff] using h
        rw [hlhs, hrhs]
        by_cases heq : n + j = k + 1
        · rw [ite_eq_left heq, show k = n + j - 1 by omega]
        · rw [ite_eq_right heq, mul_zero, mul_zero]
      · have hkj : k < j := Nat.lt_of_not_ge hjk
        have hne : n + j ≠ k + 1 := by omega
        rw [steplineRecCoeff_of_lt μ hkj, zero_mul, hrhs, ite_eq_right hne,
          mul_zero]
    rw [hE_pair, hAn_Xk]
    linear_combination hhead + htail
  have hE_q : ∀ {q : ℝ[X]}, q ∈ Polynomial.degreeLT ℝ (n + r) → typeIPairing μ E q.eval = 0 := by
    intro q hq
    obtain ⟨α, hα⟩ := exists_sum_typeIIMOP_eq_of_mem_degreeLT μ (steplineIndex r)
      (multiIndexNorm_steplineIndex hr) hq
    rw [hα, typeIPairing_right_sum_eval hμ]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [typeIPairing_right_C_mul_eval, hE_P k (Finset.mem_range.mp hk), mul_zero]
  have hsnr : multiIndexNorm (steplineIndex r (n + r)) = n + r := multiIndexNorm_steplineIndex hr _
  have hpos : 1 ≤ multiIndexNorm (steplineIndex r (n + r)) := by rw [hsnr]; omega
  have hE_typeI : IsTypeIMOP μ (steplineIndex r (n + r)) E := by
    rw [isTypeIMOP_iff_of_hasFiniteMoments hμ]
    refine ⟨hE_deg, fun k hk ↦ ?_⟩
    rw [hsnr] at hk
    have hrew : ∑ j : Fin r, ∫ x : ℝ, (E j).eval x * x ^ k ∂(μ j) =
        typeIPairing μ E (X ^ k : ℝ[X]).eval := by
      rw [typeIPairing_def]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ext x; simp; ring
    rw [hrew]
    exact hE_q (by
      rw [Polynomial.mem_degreeLT]
      exact (Polynomial.degree_X_pow_le k).trans_lt (Nat.cast_lt.mpr (by omega)))
  have hE_top : typeIPairing μ E
      (fun x : ℝ ↦ x ^ (multiIndexNorm (steplineIndex r (n + r)) - 1)) = 0 := by
    have hrew : typeIPairing μ E (fun x : ℝ ↦ x ^ (multiIndexNorm (steplineIndex r (n + r)) - 1)) =
        typeIPairing μ E (X ^ (n + r - 1) : ℝ[X]).eval := by
      rw [hsnr]; simp only [eval_X_pow]
    rw [hrew]
    exact hE_q (by
      rw [Polynomial.mem_degreeLT]
      exact (Polynomial.degree_X_pow_le _).trans_lt (Nat.cast_lt.mpr (by omega)))
  have h13 := (isNormalMultiIndex_tfae_of_one_le hμ hpos).out 1 3
  have hE0 := h13.mp (isNormalMultiIndex_iff.mp (hn (n + r) le_rfl)).2 E hE_typeI hE_top
  funext i
  have hi : E i = 0 := congrFun hE0 i
  dsimp only [E] at hi
  linear_combination hi

/-- **Type I function stepline recurrence**: for `1 ≤ r` and `1 ≤ n`, under stepline normality up
to `n + r`, `x * Q_n(x) = Q_{n - 1}(x) + ∑ j ∈ range (r + 1), c_{n + j - 1, j} * Q_{n + j}(x)`. -/
theorem typeIFunction_stepline_recurrence {r : ℕ} (hr : 1 ≤ r) {μ : Fin r → Measure ℝ}
    (w : Fin r → ℝ → ℝ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : ∀ m ≤ n + r, IsNormalMultiIndex μ (steplineIndex r m)) (x : ℝ) :
    x * typeIFunction w (typeIMOP μ (steplineIndex r n)) x =
      typeIFunction w (typeIMOP μ (steplineIndex r (n - 1))) x +
        ∑ j ∈ Finset.range (r + 1),
          steplineRecCoeff μ (n + j - 1) j *
            typeIFunction w (typeIMOP μ (steplineIndex r (n + j))) x := by
  have hvec := congrFun (stepline_recurrence_typeI hr hn1 hn)
  simp only [typeIFunction_def, Finset.mul_sum]
  calc
    ∑ i : Fin r, x * ((typeIMOP μ (steplineIndex r n) i).eval x * w i x)
        = ∑ i : Fin r, (X * typeIMOP μ (steplineIndex r n) i).eval x * w i x :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [eval_mul, eval_X]; ring
    _ = ∑ i : Fin r, (typeIMOP μ (steplineIndex r (n - 1)) i +
          ∑ j ∈ Finset.range (r + 1),
            C (steplineRecCoeff μ (n + j - 1) j) *
              typeIMOP μ (steplineIndex r (n + j)) i).eval x * w i x :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hvec i]
    _ = _ := by
          simp only [eval_add, eval_mul, eval_C, eval_finsetSum, add_mul, Finset.sum_add_distrib,
            Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonvanishing of the lowest stepline band coefficient `c_{n, r} ≠ 0` for `r ≤ n` under
stepline normality up to `n + 1`. -/
theorem steplineRecCoeff_r_ne_zero {r : ℕ} (hr : 1 ≤ r) {μ : Fin r → Measure ℝ} {n : ℕ}
    (hrn : r ≤ n) (hn : ∀ m ≤ n + 1, IsNormalMultiIndex μ (steplineIndex r m)) :
    steplineRecCoeff μ n r ≠ 0 := by
  let j₀ : Fin r := ⟨n % r, Nat.mod_lt n hr⟩
  let ℓ := n - r
  let s := steplineIndex r ℓ j₀
  have hℓ_add : ℓ + r = n := Nat.sub_add_cancel hrn
  have hs_n : steplineIndex r n j₀ = s + 1 := by
    rw [← hℓ_add]
    exact congrFun (steplineIndex_add_r hr ℓ) j₀
  have hsn_succ : steplineIndex r (n + 1) = steplineIndex r n + Pi.single j₀ 1 :=
    steplineIndex_succ hr n
  have hℓ_mod : ℓ % r = n % r := by
    have : (ℓ + r) % r = ℓ % r := Nat.add_mod_right ℓ r
    rw [hℓ_add] at this
    exact this.symm
  have hsℓ_succ : steplineIndex r (ℓ + 1) = steplineIndex r ℓ + Pi.single j₀ 1 := by
    rw [steplineIndex_succ hr ℓ]
    congr 2
    exact Fin.ext hℓ_mod
  have hrec := stepline_recurrence_typeII hr n hn
  have hμ : ∀ j, HasFiniteMoments (μ j) := (isNormalMultiIndex_iff.mp (hn 0 (Nat.zero_le _))).1
  have hrec_int := congrArg (fun q : ℝ[X] ↦ ∫ x : ℝ, q.eval x * x ^ s ∂(μ j₀)) hrec
  have hLHS_ne : ∫ x : ℝ, (X * typeIIMOP μ (steplineIndex r n)).eval x * x ^ s ∂(μ j₀) ≠ 0 := by
    have hfun : (fun x : ℝ ↦ (X * typeIIMOP μ (steplineIndex r n)).eval x * x ^ s) =
        fun x : ℝ ↦ (typeIIMOP μ (steplineIndex r n)).eval x * x ^ steplineIndex r n j₀ := by
      ext x; rw [hs_n, pow_succ', eval_mul, eval_X]; ring
    rw [hfun]
    exact integral_typeIIMOP_mul_pow_ne_zero (hn n (by omega))
      (by rw [← hsn_succ]; exact hn (n + 1) le_rfl)
  have hint_top : ∫ x : ℝ, (typeIIMOP μ (steplineIndex r (n + 1))).eval x * x ^ s ∂(μ j₀) = 0 :=
    (isTypeIIMOP_typeIIMOP (hn (n + 1) le_rfl)).integral_mul_pow (by
      have := steplineIndex_mono hr (by omega : n ≤ n + 1) j₀; omega)
  have hint_sum :
      ∫ x : ℝ, (∑ j ∈ Finset.range (r + 1),
          C (steplineRecCoeff μ n j) * typeIIMOP μ (steplineIndex r (n - j))).eval x * x ^ s
          ∂(μ j₀) =
        steplineRecCoeff μ n r *
          ∫ x : ℝ, (typeIIMOP μ (steplineIndex r ℓ)).eval x * x ^ s ∂(μ j₀) := by
    have hfun1 :
        (fun x : ℝ ↦ (∑ j ∈ Finset.range (r + 1),
          C (steplineRecCoeff μ n j) * typeIIMOP μ (steplineIndex r (n - j))).eval x * x ^ s) =
        fun x : ℝ ↦ ∑ j ∈ Finset.range (r + 1),
          steplineRecCoeff μ n j * ((typeIIMOP μ (steplineIndex r (n - j))).eval x * x ^ s) := by
      ext x; simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_j (j : ℕ) : Integrable (fun x : ℝ ↦ steplineRecCoeff μ n j *
        ((typeIIMOP μ (steplineIndex r (n - j))).eval x * x ^ s)) (μ j₀) :=
      (integrable_eval_mul_pow_of_moments (hμ j₀) _ _).const_mul _
    rw [hfun1, integral_finsetSum _ fun j _ ↦ hint_j j]
    simp_rw [integral_const_mul]
    rw [Finset.sum_range_succ]
    have hzero : ∑ j ∈ Finset.range r, steplineRecCoeff μ n j *
        ∫ x : ℝ, (typeIIMOP μ (steplineIndex r (n - j))).eval x * x ^ s ∂(μ j₀) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjr : j < r := Finset.mem_range.mp hj
      have hs_lt : s < steplineIndex r (n - j) j₀ := by
        have hm1 : steplineIndex r (ℓ + 1) j₀ ≤ steplineIndex r (n - j) j₀ :=
          steplineIndex_mono hr (by omega) j₀
        have hs1 : steplineIndex r (ℓ + 1) j₀ = s + 1 := by rw [hsℓ_succ]; simp [s]
        omega
      rw [(isTypeIIMOP_typeIIMOP (hn (n - j) (by omega))).integral_mul_pow hs_lt, mul_zero]
    rw [hzero, zero_add]
  have hRHS_eq : ∫ x : ℝ, (typeIIMOP μ (steplineIndex r (n + 1)) + ∑ j ∈ Finset.range (r + 1),
      C (steplineRecCoeff μ n j) * typeIIMOP μ (steplineIndex r (n - j))).eval x * x ^ s ∂(μ j₀) =
      steplineRecCoeff μ n r *
        ∫ x : ℝ, (typeIIMOP μ (steplineIndex r ℓ)).eval x * x ^ s ∂(μ j₀) := by
    have hfun : (fun x : ℝ ↦ (typeIIMOP μ (steplineIndex r (n + 1)) +
        ∑ j ∈ Finset.range (r + 1),
          C (steplineRecCoeff μ n j) * typeIIMOP μ (steplineIndex r (n - j))).eval x * x ^ s) =
        fun x : ℝ ↦ (typeIIMOP μ (steplineIndex r (n + 1))).eval x * x ^ s +
          (∑ j ∈ Finset.range (r + 1),
            C (steplineRecCoeff μ n j) * typeIIMOP μ (steplineIndex r (n - j))).eval x * x ^ s := by
      ext x; simp [add_mul]
    rw [hfun, integral_add (integrable_eval_mul_pow_of_moments (hμ j₀) _ _)
      (integrable_eval_mul_pow_of_moments (hμ j₀) _ _), hint_top, zero_add, hint_sum]
  rw [hRHS_eq] at hrec_int
  intro hcr0
  rw [hcr0, zero_mul] at hrec_int
  exact hLHS_ne hrec_int

/-! ### Filipuk–Haneczok–Van Assche `r = 2` stepline formulas -/

private lemma extract_stepline_coeff_two {μ : Fin 2 → Measure ℝ} {n : ℕ}
    (hn : ∀ m ≤ n + 1, IsNormalMultiIndex μ (steplineIndex 2 m))
    (j : ℕ) (hjn : j ≤ n) (hj2 : j ≤ 2) (c₀ c₁ c₂ : ℝ)
    (hc1 : n = 0 → c₁ = 0) (hc2 : n ≤ 1 → c₂ = 0)
    (heq : X * typeIIMOP μ (steplineIndex 2 n) =
      typeIIMOP μ (steplineIndex 2 (n + 1)) +
        C c₀ * typeIIMOP μ (steplineIndex 2 n) +
        C c₁ * typeIIMOP μ (steplineIndex 2 (n - 1)) +
        C c₂ * typeIIMOP μ (steplineIndex 2 (n - 2))) :
    steplineRecCoeff μ n j = if j = 0 then c₀ else if j = 1 then c₁ else c₂ := by
  have hrec := stepline_recurrence_typeII (r := 2) (by omega) n hn
  rw [heq] at hrec
  have hsum3 : ∑ m ∈ Finset.range 3,
      C (steplineRecCoeff μ n m) * typeIIMOP μ (steplineIndex 2 (n - m)) =
      C (steplineRecCoeff μ n 0) * typeIIMOP μ (steplineIndex 2 n) +
      C (steplineRecCoeff μ n 1) * typeIIMOP μ (steplineIndex 2 (n - 1)) +
      C (steplineRecCoeff μ n 2) * typeIIMOP μ (steplineIndex 2 (n - 2)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
  rw [hsum3] at hrec
  have hsub : C (steplineRecCoeff μ n 0) * typeIIMOP μ (steplineIndex 2 n) +
      C (steplineRecCoeff μ n 1) * typeIIMOP μ (steplineIndex 2 (n - 1)) +
      C (steplineRecCoeff μ n 2) * typeIIMOP μ (steplineIndex 2 (n - 2)) =
      C c₀ * typeIIMOP μ (steplineIndex 2 n) +
      C c₁ * typeIIMOP μ (steplineIndex 2 (n - 1)) +
      C c₂ * typeIIMOP μ (steplineIndex 2 (n - 2)) := by
    linear_combination -hrec
  let A_t := typeIMOP μ (steplineIndex 2 (n - j + 1))
  have hpair := congrArg (fun q : ℝ[X] ↦ typeIPairing μ A_t q.eval) hsub
  have hμ := (isNormalMultiIndex_iff.mp (hn 0 (Nat.zero_le _))).1
  simp only [typeIPairing_right_add_eval hμ, typeIPairing_right_C_mul_eval] at hpair
  have hp0 : typeIPairing μ A_t (typeIIMOP μ (steplineIndex 2 n)).eval =
      if j = 0 then 1 else 0 := by
    have h := typeIPairing_stepline (by omega : 1 ≤ 2) (by omega) (hn n (by omega))
      (hn (n - j + 1) (by omega))
    change typeIPairing μ A_t (typeIIMOP μ (steplineIndex 2 n)).eval =
      if n - j + 1 = n + 1 then 1 else 0 at h
    rw [h]; congr 1; exact propext (by omega)
  have hp1 : typeIPairing μ A_t (typeIIMOP μ (steplineIndex 2 (n - 1))).eval =
      if n = 0 ∨ j = 1 then 1 else 0 := by
    have h := typeIPairing_stepline (by omega : 1 ≤ 2) (by omega) (hn (n - 1) (by omega))
      (hn (n - j + 1) (by omega))
    change typeIPairing μ A_t (typeIIMOP μ (steplineIndex 2 (n - 1))).eval =
      if n - j + 1 = n - 1 + 1 then 1 else 0 at h
    rw [h]; congr 1; exact propext (by omega)
  have hp2 : typeIPairing μ A_t (typeIIMOP μ (steplineIndex 2 (n - 2))).eval =
      if (n ≤ 1 ∧ j = n) ∨ j = 2 then 1 else 0 := by
    have h := typeIPairing_stepline (by omega : 1 ≤ 2) (by omega) (hn (n - 2) (by omega))
      (hn (n - j + 1) (by omega))
    change typeIPairing μ A_t (typeIIMOP μ (steplineIndex 2 (n - 2))).eval =
      if n - j + 1 = n - 2 + 1 then 1 else 0 at h
    rw [h]; congr 1; exact propext (by omega)
  rw [hp0, hp1, hp2] at hpair
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
  · have hj0 : j = 0 := by omega
    subst hj0
    have hs10 : steplineRecCoeff μ 0 1 = 0 := steplineRecCoeff_of_lt μ (by omega)
    have hs20 : steplineRecCoeff μ 0 2 = 0 := steplineRecCoeff_of_lt μ (by omega)
    simpa [hs10, hs20, hc1 rfl, hc2 (by omega)] using hpair
  · have hs20 : steplineRecCoeff μ 1 2 = 0 := steplineRecCoeff_of_lt μ (by omega)
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simpa [hs20, hc2 (by omega)] using hpair
    · simpa [hs20, hc2 (by omega)] using hpair
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · have h1' : ¬(n = 0 ∨ 0 = 1) := by omega
      have h2' : ¬((n ≤ 1 ∧ 0 = n) ∨ 0 = 2) := by omega
      rw [ite_eq_left rfl, ite_eq_right h1', ite_eq_right h2'] at hpair
      rw [ite_eq_left rfl]
      linarith
    · have h0' : (1 : ℕ) ≠ 0 := by omega
      have h1' : n = 0 ∨ (1 : ℕ) = 1 := Or.inr rfl
      have h2' : ¬((n ≤ 1 ∧ 1 = n) ∨ (1 : ℕ) = 2) := by omega
      rw [ite_eq_right h0', ite_eq_left h1', ite_eq_right h2'] at hpair
      rw [ite_eq_right h0', ite_eq_left rfl]
      linarith
    · have h0' : (2 : ℕ) ≠ 0 := by omega
      have h01' : (2 : ℕ) ≠ 1 := by omega
      have h1' : ¬(n = 0 ∨ (2 : ℕ) = 1) := by omega
      have h2' : (n ≤ 1 ∧ 2 = n) ∨ (2 : ℕ) = 2 := Or.inr rfl
      rw [ite_eq_right h0', ite_eq_right h1', ite_eq_left h2'] at hpair
      rw [ite_eq_right h0', ite_eq_right h01']
      linarith

private lemma stepline_recurrence_two_even {μ : Fin 2 → Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hn : ∀ m ≤ 2 * k + 1, IsNormalMultiIndex μ (steplineIndex 2 m))
    (hsub : IsNormalMultiIndex μ ![k - 1, k]) :
    X * typeIIMOP μ (steplineIndex 2 (2 * k)) =
      typeIIMOP μ (steplineIndex 2 (2 * k + 1)) +
        C (nnCoeffB μ ![k, k] 0) * typeIIMOP μ (steplineIndex 2 (2 * k)) +
        C (nnCoeffA μ ![k, k] 0 + nnCoeffA μ ![k, k] 1) *
          typeIIMOP μ (steplineIndex 2 (2 * k - 1)) +
        C (nnCoeffA μ ![k, k] 0 * (nnCoeffB μ ![k - 1, k - 1] 0 - nnCoeffB μ ![k - 1, k - 1] 1)) *
          typeIIMOP μ (steplineIndex 2 (2 * k - 2)) := by
  have hs0 : ![k, k] + Pi.single 0 1 = ![k + 1, k] := by ext j; fin_cases j <;> simp
  have h2m1 : steplineIndex 2 (2 * k - 1) = ![k, k - 1] := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, steplineIndex_two_odd, Nat.sub_add_cancel hk]
  have h2m2 : steplineIndex 2 (2 * k - 2) = ![k - 1, k - 1] := by
    rw [show 2 * k - 2 = 2 * (k - 1) by omega, steplineIndex_two_even]
  have hn_kk : IsNormalMultiIndex μ ![k, k] := by
    rw [← steplineIndex_two_even k]; exact hn (2 * k) (by omega)
  have hn_k1k : IsNormalMultiIndex μ ![k + 1, k] := by
    rw [← steplineIndex_two_odd k]; exact hn (2 * k + 1) (by omega)
  have hn_kk1 : IsNormalMultiIndex μ ![k, k - 1] := by
    rw [← h2m1]; exact hn (2 * k - 1) (by omega)
  have hn_km1 : IsNormalMultiIndex μ ![k - 1, k - 1] := by
    rw [← h2m2]; exact hn (2 * k - 2) (by omega)
  have hmi : ∀ j : Fin 2, 1 ≤ ![k, k] j → IsNormalMultiIndex μ (![k, k] - Pi.single j 1) := by
    intro j _; fin_cases j
    · exact (congrArg (IsNormalMultiIndex μ) (by ext i; fin_cases i <;> simp)).mpr hsub
    · exact (congrArg (IsNormalMultiIndex μ) (by ext i; fin_cases i <;> simp)).mpr hn_kk1
  have hnn := nearest_neighbor_recurrence_typeII (0 : Fin 2) hn_kk (by rw [hs0]; exact hn_k1k) hmi
  rw [hs0, Fin.sum_univ_two] at hnn
  have hsub_eq := typeIIMOP_sub_step_two (k - 1) (k - 1) hn_km1
    (by rw [Nat.sub_add_cancel hk]; exact hn_kk1) (by rw [Nat.sub_add_cancel hk]; exact hsub)
  have hPsub : typeIIMOP μ (![k, k] - Pi.single 0 1) =
      typeIIMOP μ ![k, k - 1] +
        C (nnCoeffB μ ![k - 1, k - 1] 0 - nnCoeffB μ ![k - 1, k - 1] 1) *
          typeIIMOP μ ![k - 1, k - 1] := by
    rw [show ![k, k] - Pi.single 0 1 = ![k - 1, k] by ext i; fin_cases i <;> simp]
    have hsub_eq' : typeIIMOP μ ![k, k - 1] - typeIIMOP μ ![k - 1, k] =
        C (nnCoeffB μ ![k - 1, k - 1] 1 - nnCoeffB μ ![k - 1, k - 1] 0) *
          typeIIMOP μ ![k - 1, k - 1] := by
      simpa [Nat.sub_add_cancel hk] using hsub_eq
    simp only [map_sub] at hsub_eq' ⊢
    linear_combination -hsub_eq'
  have hs1_sub : ![k, k] - Pi.single 1 1 = ![k, k - 1] := by ext i; fin_cases i <;> simp
  rw [steplineIndex_two_even, steplineIndex_two_odd, h2m1, h2m2]
  rw [hPsub, hs1_sub] at hnn
  simp only [map_add, map_mul, map_sub] at hnn ⊢
  linear_combination hnn

private lemma stepline_recurrence_two_odd {μ : Fin 2 → Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hn : ∀ m ≤ 2 * k + 2, IsNormalMultiIndex μ (steplineIndex 2 m))
    (hsub : IsNormalMultiIndex μ ![k + 1, k - 1]) :
    X * typeIIMOP μ (steplineIndex 2 (2 * k + 1)) =
      typeIIMOP μ (steplineIndex 2 (2 * k + 2)) +
        C (nnCoeffB μ ![k + 1, k] 1) * typeIIMOP μ (steplineIndex 2 (2 * k + 1)) +
        C (nnCoeffA μ ![k + 1, k] 0 + nnCoeffA μ ![k + 1, k] 1) *
          typeIIMOP μ (steplineIndex 2 (2 * k)) +
        C (nnCoeffA μ ![k + 1, k] 1 * (nnCoeffB μ ![k, k - 1] 1 - nnCoeffB μ ![k, k - 1] 0)) *
          typeIIMOP μ (steplineIndex 2 (2 * k - 1)) := by
  have hs1 : ![k + 1, k] + Pi.single 1 1 = ![k + 1, k + 1] := by ext j; fin_cases j <;> simp
  have h2m1 : steplineIndex 2 (2 * k - 1) = ![k, k - 1] := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, steplineIndex_two_odd, Nat.sub_add_cancel hk]
  have hn_kk : IsNormalMultiIndex μ ![k, k] := by
    rw [← steplineIndex_two_even k]; exact hn (2 * k) (by omega)
  have hn_k1k : IsNormalMultiIndex μ ![k + 1, k] := by
    rw [← steplineIndex_two_odd k]; exact hn (2 * k + 1) (by omega)
  have hn_k1k1 : IsNormalMultiIndex μ ![k + 1, k + 1] := by
    rw [← steplineIndex_two_even (k + 1), show 2 * (k + 1) = 2 * k + 2 by omega]
    exact hn (2 * k + 2) le_rfl
  have hn_kk1 : IsNormalMultiIndex μ ![k, k - 1] := by
    rw [← h2m1]; exact hn (2 * k - 1) (by omega)
  have hmi : ∀ j : Fin 2, 1 ≤ ![k + 1, k] j →
      IsNormalMultiIndex μ (![k + 1, k] - Pi.single j 1) := by
    intro j _; fin_cases j
    · exact (congrArg (IsNormalMultiIndex μ) (by ext i; fin_cases i <;> simp)).mpr hn_kk
    · exact (congrArg (IsNormalMultiIndex μ) (by ext i; fin_cases i <;> simp)).mpr hsub
  have hnn := nearest_neighbor_recurrence_typeII (1 : Fin 2) hn_k1k
    (by rw [hs1]; exact hn_k1k1) hmi
  rw [hs1, Fin.sum_univ_two] at hnn
  have hsub_eq := typeIIMOP_sub_step_two k (k - 1) hn_kk1 hsub
    (by rw [Nat.sub_add_cancel hk]; exact hn_kk)
  have hPsub : typeIIMOP μ (![k + 1, k] - Pi.single 1 1) =
      typeIIMOP μ ![k, k] +
        C (nnCoeffB μ ![k, k - 1] 1 - nnCoeffB μ ![k, k - 1] 0) * typeIIMOP μ ![k, k - 1] := by
    rw [show ![k + 1, k] - Pi.single 1 1 = ![k + 1, k - 1] by ext i; fin_cases i <;> simp]
    have hsub_eq' : typeIIMOP μ ![k + 1, k - 1] - typeIIMOP μ ![k, k] =
        C (nnCoeffB μ ![k, k - 1] 1 - nnCoeffB μ ![k, k - 1] 0) * typeIIMOP μ ![k, k - 1] := by
      simpa [Nat.sub_add_cancel hk] using hsub_eq
    simp only [map_sub] at hsub_eq' ⊢
    linear_combination hsub_eq'
  have hs0_sub : ![k + 1, k] - Pi.single 0 1 = ![k, k] := by ext i; fin_cases i <;> simp
  have h2m1 : steplineIndex 2 (2 * k - 1) = ![k, k - 1] := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, steplineIndex_two_odd, Nat.sub_add_cancel hk]
  have h2k : steplineIndex 2 (2 * k) = ![k, k] := steplineIndex_two_even k
  rw [show 2 * k + 2 = 2 * (k + 1) by omega, steplineIndex_two_odd, steplineIndex_two_even,
    h2k, h2m1]
  rw [hPsub, hs0_sub] at hnn
  simp only [map_add, map_mul, map_sub] at hnn ⊢
  linear_combination hnn

private lemma stepline_recurrence_two_one {μ : Fin 2 → Measure ℝ}
    (hn : ∀ m ≤ 2, IsNormalMultiIndex μ (steplineIndex 2 m)) :
    X * typeIIMOP μ (steplineIndex 2 1) =
      typeIIMOP μ (steplineIndex 2 2) +
        C (nnCoeffB μ ![1, 0] 1) * typeIIMOP μ (steplineIndex 2 1) +
        C (nnCoeffA μ ![1, 0] 0 + nnCoeffA μ ![1, 0] 1) * typeIIMOP μ (steplineIndex 2 0) +
        C 0 * typeIIMOP μ (steplineIndex 2 (1 - 2)) := by
  have hs1 : ![1, 0] + Pi.single 1 1 = ![1, 1] := by ext j; fin_cases j <;> simp
  have hs0_sub : ![1, 0] - Pi.single 0 1 = ![0, 0] := by ext i; fin_cases i <;> simp
  have h00_eq : steplineIndex 2 0 = ![0, 0] := by
    ext i; fin_cases i <;> simp [steplineIndex_zero]
  have h10_eq : steplineIndex 2 1 = ![1, 0] := steplineIndex_two_odd 0
  have h11_eq : steplineIndex 2 2 = ![1, 1] := steplineIndex_two_even 1
  have hn0 : IsNormalMultiIndex μ ![0, 0] := by rw [← h00_eq]; exact hn 0 (by omega)
  have hn1 : IsNormalMultiIndex μ ![1, 0] := by rw [← h10_eq]; exact hn 1 (by omega)
  have hn2 : IsNormalMultiIndex μ ![1, 1] := by rw [← h11_eq]; exact hn 2 le_rfl
  have hmi : ∀ j : Fin 2, 1 ≤ ![1, 0] j → IsNormalMultiIndex μ (![1, 0] - Pi.single j 1) := by
    intro j hj; fin_cases j
    · exact (congrArg (IsNormalMultiIndex μ) (by ext i; fin_cases i <;> simp)).mpr hn0
    · simp at hj
  have hnn := nearest_neighbor_recurrence_typeII (1 : Fin 2) hn1 (by rw [hs1]; exact hn2) hmi
  have ha1 : nnCoeffA μ ![1, 0] 1 = 0 := nnCoeffA_of_eq_zero μ (j := 1) rfl
  rw [hs1, Fin.sum_univ_two, hs0_sub, ha1, map_zero, zero_mul, add_zero] at hnn
  rw [h10_eq, h11_eq, show (1 - 2 : ℕ) = 0 from rfl, h00_eq, ha1, add_zero, map_zero, zero_mul,
    add_zero]
  exact hnn

/-- Filipuk–Haneczok–Van Assche `r = 2` diagonal coefficient at even stepline index `2 * k`. -/
theorem steplineRecCoeff_zero_even {μ : Fin 2 → Measure ℝ} (k : ℕ)
    (hn : ∀ m ≤ 2 * k + 1, IsNormalMultiIndex μ (steplineIndex 2 m))
    (hsub : 1 ≤ k → IsNormalMultiIndex μ ![k - 1, k]) :
    steplineRecCoeff μ (2 * k) 0 = nnCoeffB μ ![k, k] 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [mul_zero] at hn ⊢
    have hs0 : ![0, 0] + Pi.single 0 1 = ![1, 0] := by ext j; fin_cases j <;> simp
    have h00_eq : steplineIndex 2 0 = ![0, 0] := by
      ext i; fin_cases i <;> simp [steplineIndex_zero]
    have h10_eq : steplineIndex 2 1 = ![1, 0] := steplineIndex_two_odd 0
    have hn0 : IsNormalMultiIndex μ ![0, 0] := by rw [← h00_eq]; exact hn 0 (by omega)
    have hn1 : IsNormalMultiIndex μ ![1, 0] := by rw [← h10_eq]; exact hn 1 le_rfl
    have hnn := nearest_neighbor_recurrence_typeII (0 : Fin 2) hn0 (by rw [hs0]; exact hn1)
      (fun j hj ↦ by fin_cases j <;> simp at hj)
    rw [hs0, Fin.sum_univ_two] at hnn
    have ha0 : nnCoeffA μ ![0, 0] 0 = 0 := nnCoeffA_of_eq_zero μ (j := 0) rfl
    have ha1 : nnCoeffA μ ![0, 0] 1 = 0 := nnCoeffA_of_eq_zero μ (j := 1) rfl
    simp only [ha0, ha1, map_zero, zero_mul, add_zero] at hnn
    have heq : X * typeIIMOP μ (steplineIndex 2 0) =
        typeIIMOP μ (steplineIndex 2 1) +
          C (nnCoeffB μ ![0, 0] 0) * typeIIMOP μ (steplineIndex 2 0) +
          C 0 * typeIIMOP μ (steplineIndex 2 (0 - 1)) +
          C 0 * typeIIMOP μ (steplineIndex 2 (0 - 2)) := by
      simpa [h00_eq, h10_eq] using hnn
    simpa using extract_stepline_coeff_two hn 0 le_rfl (by omega)
      (nnCoeffB μ ![0, 0] 0) 0 0 (fun _ ↦ rfl) (fun _ ↦ rfl) heq
  · have hres := extract_stepline_coeff_two hn 0 (by omega) (by omega) _ _ _
      (fun h ↦ by omega) (fun h ↦ by omega) (stepline_recurrence_two_even hk hn (hsub hk))
    simpa using hres

/-- Filipuk–Haneczok–Van Assche `r = 2` diagonal coefficient at odd stepline index `2 * k + 1`. -/
theorem steplineRecCoeff_zero_odd {μ : Fin 2 → Measure ℝ} (k : ℕ)
    (hn : ∀ m ≤ 2 * k + 2, IsNormalMultiIndex μ (steplineIndex 2 m))
    (hsub : 1 ≤ k → IsNormalMultiIndex μ ![k + 1, k - 1]) :
    steplineRecCoeff μ (2 * k + 1) 0 = nnCoeffB μ ![k + 1, k] 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using extract_stepline_coeff_two hn 0 (by omega) (by omega) _ _ _
      (fun h ↦ by omega) (fun _ ↦ rfl) (stepline_recurrence_two_one hn)
  · simpa using extract_stepline_coeff_two hn 0 (by omega) (by omega) _ _ _
      (fun h ↦ by omega) (fun h ↦ by omega) (stepline_recurrence_two_odd hk hn (hsub hk))

/-- Filipuk–Haneczok–Van Assche `r = 2` subdiagonal coefficient `c_{2k}` (`1 ≤ k`). -/
theorem steplineRecCoeff_one_even {μ : Fin 2 → Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hn : ∀ m ≤ 2 * k + 1, IsNormalMultiIndex μ (steplineIndex 2 m))
    (hsub : IsNormalMultiIndex μ ![k - 1, k]) :
    steplineRecCoeff μ (2 * k) 1 = nnCoeffA μ ![k, k] 0 + nnCoeffA μ ![k, k] 1 := by
  simpa using extract_stepline_coeff_two hn 1 (by omega) (by omega) _ _ _
    (fun h ↦ by omega) (fun h ↦ by omega) (stepline_recurrence_two_even hk hn hsub)

/-- Filipuk–Haneczok–Van Assche `r = 2` subdiagonal coefficient `c_{2k + 1}`. -/
theorem steplineRecCoeff_one_odd {μ : Fin 2 → Measure ℝ} (k : ℕ)
    (hn : ∀ m ≤ 2 * k + 2, IsNormalMultiIndex μ (steplineIndex 2 m))
    (hsub : 1 ≤ k → IsNormalMultiIndex μ ![k + 1, k - 1]) :
    steplineRecCoeff μ (2 * k + 1) 1 = nnCoeffA μ ![k + 1, k] 0 + nnCoeffA μ ![k + 1, k] 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using extract_stepline_coeff_two hn 1 (by omega) (by omega) _ _ _
      (fun h ↦ by omega) (fun _ ↦ rfl) (stepline_recurrence_two_one hn)
  · simpa using extract_stepline_coeff_two hn 1 (by omega) (by omega) _ _ _
      (fun h ↦ by omega) (fun h ↦ by omega) (stepline_recurrence_two_odd hk hn (hsub hk))

/-- Filipuk–Haneczok–Van Assche `r = 2` lowest band coefficient `d_{2k}` (`1 ≤ k`). -/
theorem steplineRecCoeff_two_even {μ : Fin 2 → Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hn : ∀ m ≤ 2 * k + 1, IsNormalMultiIndex μ (steplineIndex 2 m))
    (hsub : IsNormalMultiIndex μ ![k - 1, k]) :
    steplineRecCoeff μ (2 * k) 2 =
      nnCoeffA μ ![k, k] 0 * (nnCoeffB μ ![k - 1, k - 1] 0 - nnCoeffB μ ![k - 1, k - 1] 1) := by
  simpa using extract_stepline_coeff_two hn 2 (by omega) (by omega) _ _ _
    (fun h ↦ by omega) (fun h ↦ by omega) (stepline_recurrence_two_even hk hn hsub)

/-- Filipuk–Haneczok–Van Assche `r = 2` lowest band coefficient `d_{2k + 1}` (`1 ≤ k`). -/
theorem steplineRecCoeff_two_odd {μ : Fin 2 → Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hn : ∀ m ≤ 2 * k + 2, IsNormalMultiIndex μ (steplineIndex 2 m))
    (hsub : IsNormalMultiIndex μ ![k + 1, k - 1]) :
    steplineRecCoeff μ (2 * k + 1) 2 =
      nnCoeffA μ ![k + 1, k] 1 * (nnCoeffB μ ![k, k - 1] 1 - nnCoeffB μ ![k, k - 1] 0) := by
  simpa using extract_stepline_coeff_two hn 2 (by omega) (by omega) _ _ _
    (fun h ↦ by omega) (fun h ↦ by omega) (stepline_recurrence_two_odd hk hn hsub)

end Stepline

end Polynomial
