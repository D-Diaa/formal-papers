module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.Moments.Basic
public import PaperLib.Probability.Concentration.LevelSetRounding

import CslibFrontier.Probability.BennettStep
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative Cylinder Dependence and Panconesi–Srinivasan Chernoff Bounds

This module proves aligned multiplicative product domination, upper and lower negative cylinder
dependence, Panconesi–Srinivasan moment-generating function domination across all real tilts
`t : ℝ`, and multiplicative upper- and lower-tail Chernoff inequalities for Srinivasan's level-set
dependent pair-rounding distribution `PaperLib.ProbabilityTheory.levelSetRoundPMF`, using Mathlib's
Bennett–Poisson rate function `InformationTheory.klFun`.

## Main results

* `PaperLib.ProbabilityTheory.integral_prod_ite_levelSetRoundPMF_le_prod`: aligned multiplicative
  product domination for `levelSetRoundPMF`.
* `PaperLib.ProbabilityTheory.measureReal_forall_true_levelSetRoundPMF_le_prod`,
  `PaperLib.ProbabilityTheory.measureReal_forall_false_levelSetRoundPMF_le_prod`: upper and lower
  negative cylinder dependence.
* `PaperLib.ProbabilityTheory.integral_exp_mul_sum_levelSetRoundPMF_le_prod`,
  `PaperLib.ProbabilityTheory.mgf_sum_mul_ite_levelSetRoundPMF_le_prod`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_sum_levelSetRoundPMF_le_exp`: Panconesi–Srinivasan
  MGF domination across `ℝ`.
* `PaperLib.ProbabilityTheory.measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_exp_klFun`,
  `PaperLib.ProbabilityTheory.measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_div_rpow`,
  `PaperLib.ProbabilityTheory.measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_exp`,
  `PaperLib.ProbabilityTheory.measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_exp_div_three`,
  `PaperLib.ProbabilityTheory.measureReal_sum_ge_five_mul_levelSetRoundPMF_le_exp`: multiplicative
  Chernoff upper-tail bounds.
* `PaperLib.ProbabilityTheory.measureReal_sum_le_one_sub_mul_levelSetRoundPMF_le_exp_klFun`,
  `PaperLib.ProbabilityTheory.measureReal_sum_le_zero_levelSetRoundPMF_le_exp_neg`,
  `PaperLib.ProbabilityTheory.measureReal_sum_le_one_sub_mul_levelSetRoundPMF_le_exp`,
  `PaperLib.ProbabilityTheory.measureReal_sum_le_half_levelSetRoundPMF_le_exp`: multiplicative
  Chernoff lower-tail bounds.

## References

* A. Panconesi and A. Srinivasan, *Randomized distributed edge coloring via an extension of the
  Chernoff–Hoeffding bounds*, SIAM Journal on Computing 26(2):350–368, 1997,
  doi:10.1137/S0097539793250767.
* A. Srinivasan, *Distributions on level-sets with applications to approximation algorithms*,
  Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science (FOCS), 2001,
  pp. 588–597, doi:10.1109/SFCS.2001.959935.

## Tags

dependent rounding, negative cylinder dependence, Chernoff bound, moment-generating function
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### Aligned multiplicative product domination and cylinder bounds -/

section CylinderBounds

private lemma one_step_low_le {a b A₀ A₁ B₀ B₁ : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hle : a + b ≤ 1)
    (hprod : 0 ≤ (A₀ - B₀) * (A₁ - B₁)) :
    let α := seeSawWeight a b
    let q := seeSawProb a b
    (1 - q) * (B₀ * B₁) + q * (α * (A₀ * B₁) + (1 - α) * (B₀ * A₁)) ≤
      ((1 - a) * B₀ + a * A₀) * ((1 - b) * B₁ + b * A₁) := by
  dsimp only
  have hqa : seeSawWeight a b * seeSawProb a b = a :=
    seeSawWeight_mul_seeSawProb_of_add_le_one ha hb hle
  have hqb : (1 - seeSawWeight a b) * seeSawProb a b = b :=
    one_sub_seeSawWeight_mul_seeSawProb_of_add_le_one ha hb hle
  have hid :
      ((1 - a) * B₀ + a * A₀) * ((1 - b) * B₁ + b * A₁) -
        ((1 - seeSawProb a b) * (B₀ * B₁) +
          seeSawProb a b * (seeSawWeight a b * (A₀ * B₁) + (1 - seeSawWeight a b) * (B₀ * A₁))) =
      a * b * ((A₀ - B₀) * (A₁ - B₁)) +
        (a - seeSawWeight a b * seeSawProb a b) * (A₀ - B₀) * B₁ +
        (b - (1 - seeSawWeight a b) * seeSawProb a b) * B₀ * (A₁ - B₁) +
        (seeSawProb a b - (seeSawWeight a b * seeSawProb a b +
          (1 - seeSawWeight a b) * seeSawProb a b)) * (B₀ * B₁) := by
    ring
  have hnn : 0 ≤ a * b * ((A₀ - B₀) * (A₁ - B₁)) :=
    mul_nonneg (mul_nonneg ha.1 hb.1) hprod
  rw [hqa, hqb, seeSawProb_of_add_le_one hle] at hid
  rw [seeSawProb_of_add_le_one hle]
  linarith

private lemma one_step_high_le {a b A₀ A₁ B₀ B₁ : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hlt : 1 < a + b)
    (hprod : 0 ≤ (A₀ - B₀) * (A₁ - B₁)) :
    let α := seeSawWeight a b
    let q := seeSawProb a b
    (1 - q) * (α * (A₀ * B₁) + (1 - α) * (B₀ * A₁)) + q * (A₀ * A₁) ≤
      ((1 - a) * B₀ + a * A₀) * ((1 - b) * B₁ + b * A₁) := by
  dsimp only
  have hqa : seeSawWeight a b + (1 - seeSawWeight a b) * seeSawProb a b = a :=
    seeSawWeight_add_mul_seeSawProb_of_one_lt_add ha hb hlt
  have hqb : seeSawWeight a b * seeSawProb a b + (1 - seeSawWeight a b) = b :=
    seeSawWeight_mul_seeSawProb_add_of_one_lt_add ha hb hlt
  have h1a : (1 - seeSawWeight a b) * (1 - seeSawProb a b) = 1 - a := by linarith
  have h1b : seeSawWeight a b * (1 - seeSawProb a b) = 1 - b := by linarith
  have hid :
      ((1 - a) * B₀ + a * A₀) * ((1 - b) * B₁ + b * A₁) -
        ((1 - seeSawProb a b) *
          (seeSawWeight a b * (A₀ * B₁) + (1 - seeSawWeight a b) * (B₀ * A₁)) +
          seeSawProb a b * (A₀ * A₁)) =
      (1 - a) * (1 - b) * ((A₀ - B₀) * (A₁ - B₁)) +
        (seeSawWeight a b * (1 - seeSawProb a b) - (1 - b)) * A₀ * (A₁ - B₁) +
        ((1 - seeSawWeight a b) * (1 - seeSawProb a b) - (1 - a)) * (A₀ - B₀) * A₁ := by
    ring
  have hnn : 0 ≤ (1 - a) * (1 - b) * ((A₀ - B₀) * (A₁ - B₁)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)) hprod
  rw [h1a, h1b] at hid
  linarith

/-- **Aligned multiplicative product domination for `levelSetRoundPMF`**: if `A, B : Fin m → ℝ` are
nonnegative and `A i - B i` has a uniform sign across all coordinates `i : Fin m`, then the
expectation of `∏ i, if b i then A i else B i` under `levelSetRoundPMF p hp` is at most the
independent Bernoulli product `∏ i, ((1 - p i) * B i + p i * A i)`. -/
theorem integral_prod_ite_levelSetRoundPMF_le_prod :
    ∀ {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) (A B : Fin m → ℝ)
      (_hA : ∀ i, 0 ≤ A i) (_hB : ∀ i, 0 ≤ B i)
      (_hsign : (∀ i, B i ≤ A i) ∨ (∀ i, A i ≤ B i)),
      (∫ b, (∏ i, if b i then A i else B i) ∂(levelSetRoundPMF p hp).toMeasure) ≤
        ∏ i, ((1 - p i) * B i + p i * A i)
  | 0, p, hp, A, B, _, _, _ => by
      simp
  | 1, p, hp, A, B, _, _, _ => by
      rw [integral_levelSetRoundPMF_one, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
      simp [le_of_eq (by ring :
        p 0 * A 0 + (1 - p 0) * B 0 = (1 - p 0) * B 0 + p 0 * A 0)]
  | m + 2, p, hp, A, B, hA, hB, hsign => by
      rw [integral_levelSetRoundPMF_succ_succ]
      set α := seeSawWeight (p 0) (p 1)
      have hα : α ∈ Set.Icc 0 1 := seeSawWeight_mem_Icc (hp 0) (hp 1)
      have hprod_sign : 0 ≤ (A 0 - B 0) * (A 1 - B 1) := by
        rcases hsign with hBA | hAB
        · exact mul_nonneg (sub_nonneg.mpr (hBA 0)) (sub_nonneg.mpr (hBA 1))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hAB 0)) (sub_nonpos.mpr (hAB 1))
      have htail_nn : 0 ≤ ∏ k : Fin m,
          ((1 - p k.succ.succ) * B k.succ.succ + p k.succ.succ * A k.succ.succ) :=
        Finset.prod_nonneg fun k _ ↦ add_nonneg
          (mul_nonneg (sub_nonneg.mpr (hp k.succ.succ).2) (hB k.succ.succ))
          (mul_nonneg (hp k.succ.succ).1 (hA k.succ.succ))
      by_cases h1 : 1 < p 0 + p 1
      · let A' : Fin (m + 1) → ℝ := Fin.cons (A 0 * A 1) (fun k ↦ A k.succ.succ)
        let B' : Fin (m + 1) → ℝ :=
          Fin.cons (α * (A 0 * B 1) + (1 - α) * (B 0 * A 1)) (fun k ↦ B k.succ.succ)
        have hA' : ∀ j, 0 ≤ A' j :=
          Fin.cases (mul_nonneg (hA 0) (hA 1)) (fun k ↦ hA k.succ.succ)
        have hB' : ∀ j, 0 ≤ B' j := Fin.cases
          (add_nonneg (mul_nonneg hα.1 (mul_nonneg (hA 0) (hB 1)))
            (mul_nonneg (sub_nonneg.mpr hα.2) (mul_nonneg (hB 0) (hA 1))))
          (fun k ↦ hB k.succ.succ)
        have hdiff0 : A' 0 - B' 0 =
            α * A 0 * (A 1 - B 1) + (1 - α) * (A 0 - B 0) * A 1 := by
          simp only [A', B', Fin.cons_zero]; ring
        have hsign' : (∀ j, B' j ≤ A' j) ∨ (∀ j, A' j ≤ B' j) := by
          rcases hsign with hBA | hAB
          · refine Or.inl (Fin.cases ?_ fun k ↦ hBA k.succ.succ)
            have : 0 ≤ A' 0 - B' 0 := by
              rw [hdiff0]
              exact add_nonneg
                (mul_nonneg (mul_nonneg hα.1 (hA 0)) (sub_nonneg.mpr (hBA 1)))
                (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr (hBA 0))) (hA 1))
            linarith
          · refine Or.inr (Fin.cases ?_ fun k ↦ hAB k.succ.succ)
            have : A' 0 - B' 0 ≤ 0 := by
              rw [hdiff0]
              exact add_nonpos
                (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.1 (hA 0))
                  (sub_nonpos.mpr (hAB 1)))
                (mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα.2) (sub_nonpos.mpr (hAB 0)))
                  (hA 1))
            linarith
        have hcomb : α * (∫ z, (∏ i, if seeSawLiftPos (decide (1 < p 0 + p 1)) z i then A i
              else B i) ∂(levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).toMeasure) +
            (1 - α) * (∫ z, (∏ i, if seeSawLiftNeg (decide (1 < p 0 + p 1)) z i then A i
              else B i) ∂(levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).toMeasure) =
            ∫ z, (∏ j, if z j then A' j else B' j)
              ∂(levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).toMeasure := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add Integrable.of_finite Integrable.of_finite]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
            Fin.prod_univ_succ]
          simp only [Fin.succ_zero_eq_one, seeSawLiftPos_zero, seeSawLiftPos_one,
            seeSawLiftPos_succ_succ, seeSawLiftNeg_zero, seeSawLiftNeg_one,
            seeSawLiftNeg_succ_succ, h1, decide_true, ↓reduceIte, A', B', Fin.cons_zero,
            Fin.cons_succ]
          cases z 0 <;> (simp only [↓reduceIte, Bool.false_eq_true]; ring)
        rw [hcomb]
        refine (integral_prod_ite_levelSetRoundPMF_le_prod (seeSawVec p) (seeSawVec_mem_Icc hp)
          A' B' hA' hB' hsign').trans ?_
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.succ_zero_eq_one, seeSawVec_zero, seeSawVec_succ, A', B', Fin.cons_zero,
          Fin.cons_succ]
        have hstep := mul_le_mul_of_nonneg_right
          (one_step_high_le (hp 0) (hp 1) h1 hprod_sign) htail_nn
        dsimp only [α] at *
        linarith
      · have hle : p 0 + p 1 ≤ 1 := le_of_not_gt h1
        let A' : Fin (m + 1) → ℝ :=
          Fin.cons (α * (A 0 * B 1) + (1 - α) * (B 0 * A 1)) (fun k ↦ A k.succ.succ)
        let B' : Fin (m + 1) → ℝ := Fin.cons (B 0 * B 1) (fun k ↦ B k.succ.succ)
        have hA' : ∀ j, 0 ≤ A' j := Fin.cases
          (add_nonneg (mul_nonneg hα.1 (mul_nonneg (hA 0) (hB 1)))
            (mul_nonneg (sub_nonneg.mpr hα.2) (mul_nonneg (hB 0) (hA 1))))
          (fun k ↦ hA k.succ.succ)
        have hB' : ∀ j, 0 ≤ B' j :=
          Fin.cases (mul_nonneg (hB 0) (hB 1)) (fun k ↦ hB k.succ.succ)
        have hdiff0 : A' 0 - B' 0 =
            α * (A 0 - B 0) * B 1 + (1 - α) * B 0 * (A 1 - B 1) := by
          simp only [A', B', Fin.cons_zero]; ring
        have hsign' : (∀ j, B' j ≤ A' j) ∨ (∀ j, A' j ≤ B' j) := by
          rcases hsign with hBA | hAB
          · refine Or.inl (Fin.cases ?_ fun k ↦ hBA k.succ.succ)
            have : 0 ≤ A' 0 - B' 0 := by
              rw [hdiff0]
              exact add_nonneg
                (mul_nonneg (mul_nonneg hα.1 (sub_nonneg.mpr (hBA 0))) (hB 1))
                (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (hB 0)) (sub_nonneg.mpr (hBA 1)))
            linarith
          · refine Or.inr (Fin.cases ?_ fun k ↦ hAB k.succ.succ)
            have : A' 0 - B' 0 ≤ 0 := by
              rw [hdiff0]
              exact add_nonpos
                (mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonneg_of_nonpos hα.1 (sub_nonpos.mpr (hAB 0))) (hB 1))
                (mul_nonpos_of_nonneg_of_nonpos
                  (mul_nonneg (sub_nonneg.mpr hα.2) (hB 0)) (sub_nonpos.mpr (hAB 1)))
            linarith
        have hcomb : α * (∫ z, (∏ i, if seeSawLiftPos (decide (1 < p 0 + p 1)) z i then A i
              else B i) ∂(levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).toMeasure) +
            (1 - α) * (∫ z, (∏ i, if seeSawLiftNeg (decide (1 < p 0 + p 1)) z i then A i
              else B i) ∂(levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).toMeasure) =
            ∫ z, (∏ j, if z j then A' j else B' j)
              ∂(levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).toMeasure := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add Integrable.of_finite Integrable.of_finite]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
            Fin.prod_univ_succ]
          simp only [Fin.succ_zero_eq_one, seeSawLiftPos_zero, seeSawLiftPos_one,
            seeSawLiftPos_succ_succ, seeSawLiftNeg_zero, seeSawLiftNeg_one,
            seeSawLiftNeg_succ_succ, h1, decide_false, Bool.false_eq_true, ↓reduceIte,
            A', B', Fin.cons_zero, Fin.cons_succ]
          cases z 0 <;> (simp only [↓reduceIte, Bool.false_eq_true]; ring)
        rw [hcomb]
        refine (integral_prod_ite_levelSetRoundPMF_le_prod (seeSawVec p) (seeSawVec_mem_Icc hp)
          A' B' hA' hB' hsign').trans ?_
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.succ_zero_eq_one, seeSawVec_zero, seeSawVec_succ, A', B', Fin.cons_zero,
          Fin.cons_succ]
        have hstep := mul_le_mul_of_nonneg_right
          (one_step_low_le (hp 0) (hp 1) hle hprod_sign) htail_nn
        dsimp only [α] at *
        linarith

/-- **Upper cylinder product bound (negative cylinder dependence)**: for every `s : Finset (Fin m)`,
`(levelSetRoundPMF p hp).toMeasure.real {b | ∀ i ∈ s, b i = true} ≤ ∏ i ∈ s, p i`. -/
theorem measureReal_forall_true_levelSetRoundPMF_le_prod {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (s : Finset (Fin m)) :
    (levelSetRoundPMF p hp).toMeasure.real {b | ∀ i ∈ s, b i = true} ≤ ∏ i ∈ s, p i := by
  rw [measureReal_levelSetRoundPMF_eq_integral]
  let A : Fin m → ℝ := fun _ ↦ 1
  let B : Fin m → ℝ := fun i ↦ if i ∈ s then 0 else 1
  have h_ind (b : Fin m → Bool) :
      (if ∀ i ∈ s, b i = true then (1 : ℝ) else 0) = ∏ i, if b i then A i else B i := by
    split_ifs with hall
    · exact (Finset.prod_eq_one fun i _ ↦ by
        by_cases hi : i ∈ s <;> [simp [A, hall i hi]; (cases b i <;> simp [A, B, hi])]).symm
    · push Not at hall; rcases hall with ⟨i₀, hi₀, hb₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
        cases hbi : b i₀ <;> [simp [B, hi₀]; exact absurd hbi hb₀]).symm
  simp_rw [h_ind]
  refine (integral_prod_ite_levelSetRoundPMF_le_prod p hp A B (fun _ ↦ zero_le_one)
    (fun i ↦ by dsimp [B]; split_ifs <;> norm_num)
    (Or.inl fun i ↦ by dsimp [A, B]; split_ifs <;> norm_num)).trans (le_of_eq ?_)
  rw [← Finset.prod_subset s.subset_univ (fun i _ hi ↦ by simp [A, B, hi])]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [A, B, hi]

/-- **Lower cylinder product bound (negative cylinder dependence)**: for every `s : Finset (Fin m)`,
`(levelSetRoundPMF p hp).toMeasure.real {b | ∀ i ∈ s, b i = false} ≤ ∏ i ∈ s, (1 - p i)`. -/
theorem measureReal_forall_false_levelSetRoundPMF_le_prod {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (s : Finset (Fin m)) :
    (levelSetRoundPMF p hp).toMeasure.real {b | ∀ i ∈ s, b i = false} ≤ ∏ i ∈ s, (1 - p i) := by
  rw [measureReal_levelSetRoundPMF_eq_integral]
  let A : Fin m → ℝ := fun i ↦ if i ∈ s then 0 else 1
  let B : Fin m → ℝ := fun _ ↦ 1
  have h_ind (b : Fin m → Bool) :
      (if ∀ i ∈ s, b i = false then (1 : ℝ) else 0) = ∏ i, if b i then A i else B i := by
    split_ifs with hall
    · exact (Finset.prod_eq_one fun i _ ↦ by
        by_cases hi : i ∈ s <;> [simp [B, hall i hi]; (cases b i <;> simp [A, B, hi])]).symm
    · push Not at hall; rcases hall with ⟨i₀, hi₀, hb₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
        cases hbi : b i₀ <;> [exact absurd hbi hb₀; simp [A, hi₀]]).symm
  simp_rw [h_ind]
  refine (integral_prod_ite_levelSetRoundPMF_le_prod p hp A B
    (fun i ↦ by dsimp [A]; split_ifs <;> norm_num) (fun _ ↦ zero_le_one)
    (Or.inr fun i ↦ by dsimp [A, B]; split_ifs <;> norm_num)).trans (le_of_eq ?_)
  rw [← Finset.prod_subset s.subset_univ (fun i _ hi ↦ by simp [A, B, hi])]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [A, B, hi]

end CylinderBounds

/-! ### Panconesi–Srinivasan MGF domination across `ℝ` -/

section MGFDomination

private lemma exp_mul_le_one_add_mul_exp_sub_one {w : ℝ} (hw : w ∈ Set.Icc 0 1) (t : ℝ) :
    Real.exp (t * w) ≤ 1 + w * (Real.exp t - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel 1 w)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at hconv
  rw [mul_comm w t] at hconv
  linarith

/-- **Panconesi–Srinivasan MGF domination**: for *every* real tilt `t : ℝ` (both `t ≥ 0` and
`t ≤ 0`) and nonnegative weights `w : Fin m → ℝ`, the exponential moment of
`∑ i, w i * if b i then 1 else 0` under `levelSetRoundPMF p hp` is bounded above by the independent
Bernoulli product `∏ i, (1 - p i + p i * exp (t * w i))`. -/
theorem integral_exp_mul_sum_levelSetRoundPMF_le_prod {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    (∫ b, Real.exp (t * ∑ i, w i * if b i then (1 : ℝ) else 0)
        ∂(levelSetRoundPMF p hp).toMeasure) ≤
      ∏ i, (1 - p i + p i * Real.exp (t * w i)) := by
  let A : Fin m → ℝ := fun i ↦ Real.exp (t * w i)
  let B : Fin m → ℝ := fun _ ↦ 1
  have hsign : (∀ i, B i ≤ A i) ∨ (∀ i, A i ≤ B i) := by
    rcases le_total 0 t with ht | ht
    · exact Or.inl fun i ↦ Real.one_le_exp (mul_nonneg ht (hw i))
    · exact Or.inr fun i ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht (hw i))
  have h_eq : ∀ b : Fin m → Bool,
      Real.exp (t * ∑ i, w i * if b i then (1 : ℝ) else 0) =
        ∏ i, if b i then A i else B i := by
    intro b
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases b i <;> simp [A, B]
  simp_rw [h_eq]
  simpa [A, B] using integral_prod_ite_levelSetRoundPMF_le_prod p hp A B
    (fun i ↦ (Real.exp_pos _).le) (fun _ ↦ zero_le_one) hsign

/-- Moment-generating function form of `integral_exp_mul_sum_levelSetRoundPMF_le_prod`. -/
theorem mgf_sum_mul_ite_levelSetRoundPMF_le_prod {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    mgf (fun b : Fin m → Bool ↦ ∑ i, w i * if b i then (1 : ℝ) else 0)
        (levelSetRoundPMF p hp).toMeasure t ≤
      ∏ i, (1 - p i + p i * Real.exp (t * w i)) :=
  integral_exp_mul_sum_levelSetRoundPMF_le_prod p hp hw t

/-- **Poissonian MGF majorant on `[0, 1]` weights**: when `∀ i, w i ∈ [0, 1]`, for every `t : ℝ`,
`∫ b, exp (t * ∑ i, w i * if b i then 1 else 0) ∂(levelSetRoundPMF p hp).toMeasure ≤
exp ((∑ i, w i * p i) * (exp t - 1))`. -/
theorem integral_exp_mul_sum_levelSetRoundPMF_le_exp {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ} (hw : ∀ i, w i ∈ Set.Icc 0 1) (t : ℝ) :
    (∫ b, Real.exp (t * ∑ i, w i * if b i then (1 : ℝ) else 0)
        ∂(levelSetRoundPMF p hp).toMeasure) ≤
      Real.exp ((∑ i, w i * p i) * (Real.exp t - 1)) := by
  refine (integral_exp_mul_sum_levelSetRoundPMF_le_prod p hp (fun i ↦ (hw i).1) t).trans ?_
  rw [Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · exact add_nonneg (sub_nonneg.mpr (hp i).2) (mul_nonneg (hp i).1 (Real.exp_pos _).le)
  · have hchord := exp_mul_le_one_add_mul_exp_sub_one (hw i) t
    have hmul := mul_le_mul_of_nonneg_left hchord (hp i).1
    have hlin : 1 - p i + p i * Real.exp (t * w i) ≤ 1 + (w i * p i) * (Real.exp t - 1) := by
      linarith
    exact hlin.trans (by linarith [Real.add_one_le_exp ((w i * p i) * (Real.exp t - 1))])

end MGFDomination

/-! ### Multiplicative upper- and lower-tail Chernoff inequalities -/

section MultiplicativeChernoff

private lemma sum_mul_nonneg {m : ℕ} {p w : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hw : ∀ i, w i ∈ Set.Icc 0 1) :
    0 ≤ ∑ i, w i * p i :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).1 (hp i).1

private lemma sq_div_two_le_klFun_one_sub {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ 2 / 2 ≤ klFun (1 - δ) := by
  let g : ℝ → ℝ := fun u ↦ klFun (1 - u) - u ^ 2 / 2
  have hd : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (-Real.log (1 - u) - u) u := fun u hu ↦ by
    have h1u : (1 - u) ≠ 0 := by linarith [hu.2]
    have hkl : HasDerivAt (fun t : ℝ ↦ klFun (1 - t)) (-Real.log (1 - u)) u := by
      have hcomp : HasDerivAt (fun t : ℝ ↦ klFun (1 - t)) (Real.log (1 - u) * (-1)) u :=
        (hasDerivAt_klFun h1u).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))
      simpa [mul_neg, mul_one] using hcomp
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
      simpa using (hasDerivAt_pow 2 u).div_const 2
    exact hkl.sub hsq
  have hmono : MonotoneOn g (Set.Ico (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hu' : u ∈ Set.Ico (0 : ℝ) 1 := interior_subset hu
        rw [(hd u hu').deriv]
        have hpos : 0 < 1 - u := sub_pos.mpr hu'.2
        linarith [Real.log_le_sub_one_of_pos hpos]
  have h0 : g 0 ≤ g δ := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hδ0, hδ1⟩ hδ0
  dsimp [g] at h0
  simp only [sub_zero, klFun_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h0
  linarith

/-- Algebraic identity equating the Bennett-rate exponential `exp (-μ * klFun (1 + δ))` with the
classical multiplicative Chernoff ratio `exp (δ * μ) / (1 + δ) ^ ((1 + δ) * μ)` for `0 ≤ δ`. -/
theorem exp_neg_mul_klFun_eq_exp_div_rpow (μ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.exp (-μ * klFun (1 + δ)) = Real.exp (δ * μ) / (1 + δ) ^ ((1 + δ) * μ) := by
  have h1d : 0 < 1 + δ := by linarith
  rw [Real.rpow_def_of_pos h1d, ← Real.exp_sub, klFun_apply]
  congr 1
  ring

/-- **Upper-tail Bennett-rate multiplicative Chernoff bound for `levelSetRoundPMF`**: for
`w i ∈ [0, 1]` and `0 ≤ δ`,
`Pr[∑ i, w i * X_i ≥ (1 + δ) * μ] ≤ exp (-μ * klFun (1 + δ))` where `μ = ∑ i, w i * p i`. -/
theorem measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_exp_klFun {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (levelSetRoundPMF p hp).toMeasure.real
        {b | (1 + δ) * (∑ i, w i * p i) ≤ ∑ i, w i * if b i then (1 : ℝ) else 0} ≤
      Real.exp (-(∑ i, w i * p i) * klFun (1 + δ)) := by
  set μ := ∑ i, w i * p i
  have h1d : 0 < 1 + δ := by linarith
  set t := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  calc
    (levelSetRoundPMF p hp).toMeasure.real
        {b | (1 + δ) * μ ≤ ∑ i, w i * if b i then (1 : ℝ) else 0}
      ≤ Real.exp (-t * ((1 + δ) * μ)) *
          mgf (fun b : Fin m → Bool ↦ ∑ i, w i * if b i then (1 : ℝ) else 0)
            (levelSetRoundPMF p hp).toMeasure t :=
        measure_ge_le_exp_mul_mgf ((1 + δ) * μ) ht Integrable.of_finite
    _ ≤ Real.exp (-t * ((1 + δ) * μ)) * Real.exp (μ * (Real.exp t - 1)) := by
        gcongr
        exact integral_exp_mul_sum_levelSetRoundPMF_le_exp p hp hw t
    _ = Real.exp (-μ * klFun (1 + δ)) := by
        rw [← Real.exp_add]; congr 1
        dsimp only [t]; rw [Real.exp_log h1d, klFun_apply]; ring

/-- **Upper-tail ratio multiplicative Chernoff bound for `levelSetRoundPMF`**: for `w i ∈ [0, 1]`
and `0 ≤ δ`,
`Pr[∑ i, w i * X_i ≥ (1 + δ) * μ] ≤ exp (δ * μ) / (1 + δ) ^ ((1 + δ) * μ)`. -/
theorem measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_div_rpow {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (levelSetRoundPMF p hp).toMeasure.real
        {b | (1 + δ) * (∑ i, w i * p i) ≤ ∑ i, w i * if b i then (1 : ℝ) else 0} ≤
      Real.exp (δ * (∑ i, w i * p i)) / (1 + δ) ^ ((1 + δ) * (∑ i, w i * p i)) := by
  rw [← exp_neg_mul_klFun_eq_exp_div_rpow (∑ i, w i * p i) hδ]
  exact measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_exp_klFun p hp hw hδ

/-- **Upper-tail rational Bernstein-rate multiplicative Chernoff bound for `levelSetRoundPMF`**
(`0 ≤ δ`). -/
theorem measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_exp {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (levelSetRoundPMF p hp).toMeasure.real
        {b | (1 + δ) * (∑ i, w i * p i) ≤ ∑ i, w i * if b i then (1 : ℝ) else 0} ≤
      Real.exp (-(∑ i, w i * p i) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  refine (measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_exp_klFun p hp hw hδ).trans ?_
  set μ := ∑ i, w i * p i
  have hμ : 0 ≤ μ := sum_mul_nonneg hp hw
  have hrate := mul_le_mul_of_nonneg_left (sq_div_two_mul_le_klFun_one_add hδ) hμ
  have halg : μ * (δ ^ 2 / (2 * (1 + δ / 3))) = μ * δ ^ 2 / (2 + 2 * δ / 3) := by
    have hd1 : (2 * (1 + δ / 3) : ℝ) ≠ 0 := by positivity
    have hd2 : (2 + 2 * δ / 3 : ℝ) ≠ 0 := by positivity
    field_simp [hd1, hd2]
  rw [halg] at hrate
  refine Real.exp_le_exp.mpr ?_
  have hneg : -(μ * δ ^ 2 / (2 + 2 * δ / 3)) = -μ * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  linarith

/-- **Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for `levelSetRoundPMF`** (`δ ∈ [0, 1]`).
-/
theorem measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_exp_div_three {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc 0 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (levelSetRoundPMF p hp).toMeasure.real
        {b | (1 + δ) * (∑ i, w i * p i) ≤ ∑ i, w i * if b i then (1 : ℝ) else 0} ≤
      Real.exp (-(∑ i, w i * p i) * δ ^ 2 / 3) := by
  refine (measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_exp p hp hw hδ0).trans ?_
  set μ := ∑ i, w i * p i
  have hμ : 0 ≤ μ := sum_mul_nonneg hp hw
  have hdiv : μ * δ ^ 2 / 3 ≤ μ * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(μ * δ ^ 2 / (2 + 2 * δ / 3)) = -μ * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  have h2 : -(μ * δ ^ 2 / 3) = -μ * δ ^ 2 / 3 := by ring
  linarith

private lemma four_le_klFun_five : (4 : ℝ) ≤ klFun 5 := by
  have h1 : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100) := by
    linarith [Real.add_one_le_exp (-1 / 100 : ℝ)]
  have h2 : (1 / 5 : ℝ) ≤ (99 / 100 : ℝ) ^ 160 := by norm_num
  have h3 : (99 / 100 : ℝ) ^ 160 ≤ Real.exp (-1 / 100) ^ 160 :=
    pow_le_pow_left₀ (by norm_num) h1 160
  rw [← Real.exp_nat_mul] at h3
  have hexp : (1 / 5 : ℝ) ≤ Real.exp (-8 / 5) :=
    h2.trans (by simpa [show (160 : ℝ) * (-1 / 100) = -8 / 5 by norm_num] using h3)
  have hlog := Real.log_le_log (by norm_num) hexp
  rw [one_div, Real.log_inv, Real.log_exp] at hlog
  rw [klFun_apply]
  linarith

/-- **Five-times-mean upper-tail Chernoff bound**: for `w i ∈ [0, 1]` and `μ = ∑ i, w i * p i`,
`Pr[∑ i, w i * X_i ≥ 5 * μ] ≤ exp (-4 * μ)`. -/
theorem measureReal_sum_ge_five_mul_levelSetRoundPMF_le_exp {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc 0 1) :
    (levelSetRoundPMF p hp).toMeasure.real
        {b | 5 * (∑ i, w i * p i) ≤ ∑ i, w i * if b i then (1 : ℝ) else 0} ≤
      Real.exp (-4 * (∑ i, w i * p i)) := by
  have h := measureReal_sum_ge_one_add_mul_levelSetRoundPMF_le_exp_klFun p hp hw
    (δ := 4) (by norm_num)
  rw [show (1 + 4 : ℝ) = 5 by norm_num] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hμ : 0 ≤ ∑ i, w i * p i := sum_mul_nonneg hp hw
  have hmul := mul_le_mul_of_nonneg_left four_le_klFun_five hμ
  linarith

/-- **Lower-tail Bennett-rate multiplicative Chernoff bound for `levelSetRoundPMF`** (`δ ∈ [0, 1)`).
-/
theorem measureReal_sum_le_one_sub_mul_levelSetRoundPMF_le_exp_klFun {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc 0 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (levelSetRoundPMF p hp).toMeasure.real
        {b | (∑ i, w i * if b i then (1 : ℝ) else 0) ≤ (1 - δ) * (∑ i, w i * p i)} ≤
      Real.exp (-(∑ i, w i * p i) * klFun (1 - δ)) := by
  set μ := ∑ i, w i * p i
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  set t := Real.log (1 - δ)
  have ht : t ≤ 0 := Real.log_nonpos h1d.le (by linarith)
  calc
    (levelSetRoundPMF p hp).toMeasure.real
        {b | (∑ i, w i * if b i then (1 : ℝ) else 0) ≤ (1 - δ) * μ}
      ≤ Real.exp (-t * ((1 - δ) * μ)) *
          mgf (fun b : Fin m → Bool ↦ ∑ i, w i * if b i then (1 : ℝ) else 0)
            (levelSetRoundPMF p hp).toMeasure t :=
        measure_le_le_exp_mul_mgf ((1 - δ) * μ) ht Integrable.of_finite
    _ ≤ Real.exp (-t * ((1 - δ) * μ)) * Real.exp (μ * (Real.exp t - 1)) := by
        gcongr
        exact integral_exp_mul_sum_levelSetRoundPMF_le_exp p hp hw t
    _ = Real.exp (-μ * klFun (1 - δ)) := by
        rw [← Real.exp_add]; congr 1
        dsimp only [t]
        rw [Real.exp_log h1d, klFun_apply]
        ring

/-- **Zero-hit lower-tail bound for `levelSetRoundPMF`**:
`Pr[∑ i, w i * X_i ≤ 0] ≤ exp (-(∑ i, w i * p i))` for `w i ∈ [0, 1]`. -/
theorem measureReal_sum_le_zero_levelSetRoundPMF_le_exp_neg {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc 0 1) :
    (levelSetRoundPMF p hp).toMeasure.real
        {b | (∑ i, w i * if b i then (1 : ℝ) else 0) ≤ 0} ≤
      Real.exp (-(∑ i, w i * p i)) := by
  set μ := ∑ i, w i * p i
  have hstep : ∀ k : ℕ,
      (levelSetRoundPMF p hp).toMeasure.real
        {b | (∑ i, w i * if b i then (1 : ℝ) else 0) ≤ 0} ≤
        Real.exp (μ * (Real.exp (-(k : ℝ)) - 1)) := fun k ↦ by
    have hk : -(k : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k)
    calc
      (levelSetRoundPMF p hp).toMeasure.real
          {b | (∑ i, w i * if b i then (1 : ℝ) else 0) ≤ 0}
        ≤ Real.exp (-(-(k : ℝ)) * 0) *
            mgf (fun b : Fin m → Bool ↦ ∑ i, w i * if b i then (1 : ℝ) else 0)
              (levelSetRoundPMF p hp).toMeasure (-(k : ℝ)) :=
          measure_le_le_exp_mul_mgf 0 hk Integrable.of_finite
      _ ≤ 1 * Real.exp (μ * (Real.exp (-(k : ℝ)) - 1)) := by
          rw [mul_zero, Real.exp_zero]; gcongr
          exact integral_exp_mul_sum_levelSetRoundPMF_le_exp p hp hw (-(k : ℝ))
      _ = Real.exp (μ * (Real.exp (-(k : ℝ)) - 1)) := one_mul _
  have hexp0 : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlin : Filter.Tendsto (fun k : ℕ ↦ μ * (Real.exp (-(k : ℝ)) - 1))
      Filter.atTop (nhds (-μ)) := by
    have h := (hexp0.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul μ
    rwa [show μ * ((0 : ℝ) - 1) = -μ by ring] at h
  exact ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hlin)
    (Filter.Eventually.of_forall hstep)

/-- **Universal quadratic lower-tail multiplicative Chernoff bound for `levelSetRoundPMF`**: for
`w i ∈ [0, 1]` and every `0 ≤ δ` (in particular for all `δ ∈ [0, 1]`),
`Pr[∑ i, w i * X_i ≤ (1 - δ) * μ] ≤ exp (-μ * δ ^ 2 / 2)`. -/
theorem measureReal_sum_le_one_sub_mul_levelSetRoundPMF_le_exp {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (levelSetRoundPMF p hp).toMeasure.real
        {b | (∑ i, w i * if b i then (1 : ℝ) else 0) ≤ (1 - δ) * (∑ i, w i * p i)} ≤
      Real.exp (-(∑ i, w i * p i) * δ ^ 2 / 2) := by
  set μ := ∑ i, w i * p i
  have hμ : 0 ≤ μ := sum_mul_nonneg hp hw
  rcases lt_trichotomy δ 1 with hδ_lt | rfl | hδ_gt
  · refine (measureReal_sum_le_one_sub_mul_levelSetRoundPMF_le_exp_klFun
      p hp hw hδ hδ_lt).trans ?_
    have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_klFun_one_sub hδ hδ_lt) hμ
    refine Real.exp_le_exp.mpr ?_
    have halg : -(μ * (δ ^ 2 / 2)) = -μ * δ ^ 2 / 2 := by ring
    linarith
  · simp only [sub_self, zero_mul, one_pow, mul_one]
    exact (measureReal_sum_le_zero_levelSetRoundPMF_le_exp_neg p hp hw).trans
      (Real.exp_le_exp.mpr (by linarith))
  · rcases hμ.eq_or_lt with hμ0 | hμ_pos
    · rw [← hμ0]
      simp only [mul_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
      exact measureReal_le_one
    · have hneg : (1 - δ) * μ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hδ_gt) hμ_pos
      have hemp : {b : Fin m → Bool |
          (∑ i, w i * if b i then (1 : ℝ) else 0) ≤ (1 - δ) * μ} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hneg.trans_le (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hw i).1 (by cases b i <;> norm_num))
      rw [hemp, measureReal_empty]
      exact (Real.exp_pos _).le

/-- **Half-mean lower-tail Chernoff bound**: for `w i ∈ [0, 1]` and `μ = ∑ i, w i * p i`,
`Pr[∑ i, w i * X_i ≤ μ / 2] ≤ exp (-μ / 8)`. -/
theorem measureReal_sum_le_half_levelSetRoundPMF_le_exp {m : ℕ}
    (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {w : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Set.Icc 0 1) :
    (levelSetRoundPMF p hp).toMeasure.real
        {b | (∑ i, w i * if b i then (1 : ℝ) else 0) ≤ (∑ i, w i * p i) / 2} ≤
      Real.exp (-(∑ i, w i * p i) / 8) := by
  have h := measureReal_sum_le_one_sub_mul_levelSetRoundPMF_le_exp p hp hw
    (δ := 1 / 2) (by norm_num)
  have hset : {b : Fin m → Bool | (∑ i, w i * if b i then (1 : ℝ) else 0) ≤ (∑ i, w i * p i) / 2} =
      {b | (∑ i, w i * if b i then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * ∑ i, w i * p i} := by
    ext b; simp only [Set.mem_ofPred_eq]; constructor <;> intro hb <;> linarith
  have hexp : Real.exp (-(∑ i, w i * p i) * (1 / 2) ^ 2 / 2) =
      Real.exp (-(∑ i, w i * p i) / 8) := congrArg Real.exp (by ring)
  rw [hset, ← hexp]
  exact h

end MultiplicativeChernoff

end PaperLib.ProbabilityTheory
