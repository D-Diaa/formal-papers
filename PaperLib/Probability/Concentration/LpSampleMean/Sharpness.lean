module

public import PaperLib.Probability.Concentration.LpSampleMean.Bounds

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Independence.Integration

/-!
# Lower Bounds and Exponent Sharpness for Finite `Lᵖ` Sample Means

This module establishes diagonal and coordinate-basis Rademacher lower bounds and exponent
sharpness results for `PaperLib.ProbabilityTheory.iIndepFun.integral_norm_average_le_piLp` across
`1 ≤ p ≤ ∞`:

- Diagonal Rademacher ensembles on `PiLp p (fun _ : Fin 2 ↦ ℝ)` for every `1 < p ≤ ∞` and every
  sample size `m ≥ 1`, attaining the lower bound `(1 / Real.sqrt 3) * m ^ (-(1 / 2))` (plus exact
  evaluations `1` at `m = 1` and `1 / 2` at `m = 2`).
- Coordinate-basis Rademacher ensembles on `PiLp p (fun _ : Fin m ↦ ℝ)` for every `m ≥ 1` and
  `1 ≤ p < ∞`, attaining exact expected norm `(m : ℝ) ^ (-(1 - 1 / p.toReal))` (showing failure
  of decay at `p = 1`, exact sharpness of `q_p = p / (p - 1)` on `1 < p ≤ 2`, and `C_2 = 1` at
  `p = 2`).

## Main results

- `PaperLib.ProbabilityTheory.exists_diagonal_rademacher_lpSampleMean`: general-`m` (`m ≥ 1`)
  diagonal Rademacher lower bound across all `1 < p ≤ ∞` with `(1 / Real.sqrt 3) * m ^ (-(1 / 2))`
  and exact `m = 1` and `m = 2` values.
- `PaperLib.ProbabilityTheory.exists_basis_rademacher_lpSampleMean_eq`: coordinate-basis
  Rademacher ensemble for all `m ≥ 1` and `1 ≤ p < ∞` with exact expected norm
  `(m : ℝ) ^ (-(1 - 1 / p.toReal))`.
- `PaperLib.ProbabilityTheory.exists_rademacher_lpSampleMean_one_eq_one`: `p = 1` specialization
  attaining `1` for all `m ≥ 1`.
- `PaperLib.ProbabilityTheory.exists_rademacher_lpSampleMean_le_two_eq`: `1 < p ≤ 2`
  specialization attaining `(m : ℝ) ^ (-(1 / lpSampleExp p))` for all `m ≥ 1`.

## References

- Bengt von Bahr and Carl-Gustav Esseen, *Inequalities for the rth Absolute Moment of a Sum of
  Random Variables, 1 ≤ r ≤ 2*, The Annals of Mathematical Statistics **36** (1965), no. 1,
  299–303, DOI `10.1214/aoms/1177700291`.
- Michel Ledoux and Michel Talagrand, *Probability in Banach Spaces*, Springer, 1991,
  DOI `10.1007/978-3-642-20212-4`.
- Iosif Pinelis, *Optimum Bounds for the Distributions of Martingales in Banach Spaces*,
  The Annals of Probability **22** (1994), no. 4, 1679–1706, DOI `10.1214/aop/1176988477`.
- Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018, DOI `10.1017/9781108231596`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section RademacherHelpers

private noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma fairCoinMeasure_singleton (b : Bool) : fairCoinMeasure {b} = 2⁻¹ := by
  cases b <;> simp [fairCoinMeasure, Measure.dirac_apply']

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [fairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def rademacherVal (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma abs_rademacherVal (b : Bool) : |rademacherVal b| = 1 := by
  cases b <;> norm_num [rademacherVal]

private lemma sq_rademacherVal (b : Bool) : rademacherVal b ^ 2 = 1 := by
  cases b <;> norm_num [rademacherVal]

private lemma integral_rademacherVal : ∫ b, rademacherVal b ∂fairCoinMeasure = 0 := by
  rw [integral_fairCoinMeasure]; norm_num [rademacherVal]

private lemma pi_fairCoinMeasure_singleton {n : ℕ} (ω : Fin n → Bool) :
    (Measure.pi (fun _ : Fin n ↦ fairCoinMeasure)).real {ω} = (1 / 2 : ℝ) ^ n := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  rw [Measure.real_def, Measure.pi_singleton]
  simp_rw [fairCoinMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

private lemma integral_rademacherVal_pi (m : ℕ) (i : Fin m) :
    ∫ ω : Fin m → Bool, rademacherVal (ω i)
      ∂Measure.pi (fun _ : Fin m ↦ fairCoinMeasure) = 0 := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  have hmap : Measure.map (fun ω : Fin m → Bool ↦ ω i)
      (Measure.pi fun _ : Fin m ↦ fairCoinMeasure) = fairCoinMeasure :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ fairCoinMeasure) i).map_eq
  have hm_r : Measurable rademacherVal := Measurable.of_discrete
  have h_eq : ∫ ω : Fin m → Bool, rademacherVal (ω i)
      ∂Measure.pi (fun _ : Fin m ↦ fairCoinMeasure) =
      ∫ b, rademacherVal b ∂fairCoinMeasure := by
    conv_rhs => rw [← hmap]
    rw [integral_map (measurable_pi_apply i).aemeasurable hm_r.aestronglyMeasurable]
  rw [h_eq, integral_rademacherVal]

private lemma rademacher_sum_moments (m : ℕ) :
    let μ := Measure.pi (fun _ : Fin m ↦ fairCoinMeasure)
    (∫ ω : Fin m → Bool, (∑ i : Fin m, rademacherVal (ω i)) ^ 2 ∂μ = (m : ℝ)) ∧
    (∫ ω : Fin m → Bool, (∑ i : Fin m, rademacherVal (ω i)) ^ 4 ∂μ ≤ 3 * (m : ℝ) ^ 2) := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  induction m with
  | zero => simp
  | succ n ih =>
    let μn := Measure.pi (fun _ : Fin n ↦ fairCoinMeasure)
    let μn1 := Measure.pi (fun _ : Fin (n + 1) ↦ fairCoinMeasure)
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (α := fun _ : Fin (n + 1) ↦ Bool) (fun _ : Fin (n + 1) ↦ fairCoinMeasure) 0
    have htail_mp : MeasurePreserving
        (fun ω : Fin (n + 1) → Bool ↦ fun j : Fin n ↦ ω j.succ) μn1 μn :=
      MeasureTheory.measurePreserving_snd.comp hmp
    have hind_all : iIndepFun
        (fun (i : Fin (n + 1)) (ω : Fin (n + 1) → Bool) ↦ rademacherVal (ω i)) μn1 :=
      iIndepFun_pi (X := fun _ b ↦ rademacherVal b)
        fun _ ↦ (Measurable.of_discrete : Measurable _).aemeasurable
    let A : (Fin (n + 1) → Bool) → ℝ := fun ω ↦ rademacherVal (ω 0)
    let B : (Fin (n + 1) → Bool) → ℝ := fun ω ↦ ∑ j : Fin n, rademacherVal (ω j.succ)
    have hAB_ind : IndepFun A B μn1 := by
      let S_set : Finset (Fin (n + 1)) := Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩
      have hdisj : Disjoint ({0} : Finset (Fin (n + 1))) S_set := by
        simp [S_set, Finset.disjoint_singleton_left]
      have hf := hind_all.indepFun_finset {0} S_set hdisj fun _ ↦ Measurable.of_discrete
      let φA : (({0} : Finset (Fin (n + 1))) → ℝ) → ℝ :=
        fun u ↦ u ⟨0, Finset.mem_singleton_self 0⟩
      let φB : (S_set → ℝ) → ℝ :=
        fun v ↦ ∑ j : Fin n, v ⟨j.succ, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
      have hmφA : Measurable φA := measurable_pi_apply _
      have hmφB : Measurable φB := Finset.measurable_sum (Finset.univ : Finset (Fin n))
        fun _ _ ↦ measurable_pi_apply _
      exact (hf.comp hmφA hmφB).congr (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ by simp [φB, B])
    have hB_sq : ∫ ω, B ω ^ 2 ∂μn1 = (n : ℝ) := by
      have hm1 : Measurable (fun w : Fin n → Bool ↦ (∑ j : Fin n, rademacherVal (w j)) ^ 2) :=
        Measurable.of_discrete
      have heq : ∫ ω, B ω ^ 2 ∂μn1 = ∫ w, (∑ j : Fin n, rademacherVal (w j)) ^ 2 ∂μn := by
        conv_rhs => rw [← htail_mp.map_eq]
        exact (integral_map htail_mp.measurable.aemeasurable hm1.aestronglyMeasurable).symm
      rw [heq]; exact ih.1
    have hB_four : ∫ ω, B ω ^ 4 ∂μn1 ≤ 3 * (n : ℝ) ^ 2 := by
      have hm1 : Measurable (fun w : Fin n → Bool ↦ (∑ j : Fin n, rademacherVal (w j)) ^ 4) :=
        Measurable.of_discrete
      have heq : ∫ ω, B ω ^ 4 ∂μn1 = ∫ w, (∑ j : Fin n, rademacherVal (w j)) ^ 4 ∂μn := by
        conv_rhs => rw [← htail_mp.map_eq]
        exact (integral_map htail_mp.measurable.aemeasurable hm1.aestronglyMeasurable).symm
      rw [heq]; exact ih.2
    have hA1 : ∫ ω, A ω ∂μn1 = 0 := integral_rademacherVal_pi (n + 1) 0
    have hA3 : ∫ ω, A ω ^ 3 ∂μn1 = 0 := by
      have h3 : ∀ ω, A ω ^ 3 = A ω := fun ω ↦ by
        dsimp only [A]; cases ω 0 <;> norm_num [rademacherVal]
      simp_rw [h3]; exact hA1
    have hAB1 : ∫ ω, A ω * B ω ∂μn1 = 0 := by
      rw [IndepFun.integral_fun_mul_eq_mul_integral hAB_ind
        Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aestronglyMeasurable, hA1, zero_mul]
    have hAB3 : ∫ ω, A ω * B ω ^ 3 ∂μn1 = 0 := by
      have hind3 : IndepFun A (fun ω ↦ B ω ^ 3) μn1 :=
        hAB_ind.comp measurable_id (continuous_pow 3).measurable
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind3
        Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aestronglyMeasurable, hA1, zero_mul]
    have hA3B : ∫ ω, A ω ^ 3 * B ω ∂μn1 = 0 := by
      have hind3 : IndepFun (fun ω ↦ A ω ^ 3) B μn1 :=
        hAB_ind.comp (continuous_pow 3).measurable measurable_id
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind3
        Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aestronglyMeasurable, hA3, zero_mul]
    have hsq_pt : ∀ ω, (∑ i : Fin (n + 1), rademacherVal (ω i)) ^ 2 =
        1 + 2 * (A ω * B ω) + B ω ^ 2 := fun ω ↦ by
      rw [Fin.sum_univ_succ]
      change (A ω + B ω) ^ 2 = _
      have hA2 : A ω ^ 2 = 1 := sq_rademacherVal (ω 0)
      linear_combination hA2
    have hfour_pt : ∀ ω, (∑ i : Fin (n + 1), rademacherVal (ω i)) ^ 4 =
        1 + 4 * (A ω ^ 3 * B ω) + 6 * B ω ^ 2 + 4 * (A ω * B ω ^ 3) + B ω ^ 4 := fun ω ↦ by
      rw [Fin.sum_univ_succ]
      change (A ω + B ω) ^ 4 = _
      have hA2 : A ω ^ 2 = 1 := sq_rademacherVal (ω 0)
      have hA4 : A ω ^ 4 = 1 := by linear_combination (A ω ^ 2 + 1) * hA2
      linear_combination hA4 + 6 * B ω ^ 2 * hA2
    refine ⟨?_, ?_⟩
    · change ∫ ω, (∑ i : Fin (n + 1), rademacherVal (ω i)) ^ 2 ∂μn1 = ((n + 1 : ℕ) : ℝ)
      simp_rw [hsq_pt]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const, probReal_univ, smul_eq_mul, mul_one,
        integral_const_mul, hAB1, mul_zero, add_zero, hB_sq, Nat.cast_succ]
      ring
    · change ∫ ω, (∑ i : Fin (n + 1), rademacherVal (ω i)) ^ 4 ∂μn1 ≤ 3 * ((n + 1 : ℕ) : ℝ) ^ 2
      simp_rw [hfour_pt]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const, probReal_univ, smul_eq_mul, mul_one,
        integral_const_mul, hA3B, mul_zero, add_zero,
        integral_const_mul, hB_sq,
        integral_const_mul, hAB3, mul_zero, add_zero, Nat.cast_succ]
      nlinarith [hB_four]

private lemma rademacher_sum_abs_ge (m : ℕ) (hm : 1 ≤ m) :
    let μ := Measure.pi (fun _ : Fin m ↦ fairCoinMeasure)
    (1 / Real.sqrt 3) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ∫ ω : Fin m → Bool, |(m : ℝ)⁻¹ * ∑ i : Fin m, rademacherVal (ω i)| ∂μ := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let μ : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ fairCoinMeasure
  let Z : (Fin m → Bool) → ℝ := fun ω ↦ ∑ i : Fin m, rademacherVal (ω i)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hZ2 : ∫ ω, Z ω ^ 2 ∂μ = (m : ℝ) := (rademacher_sum_moments m).1
  have hZ4 : ∫ ω, Z ω ^ 4 ∂μ ≤ 3 * (m : ℝ) ^ 2 := (rademacher_sum_moments m).2
  have h_conj : (3 / 2 : ℝ).HolderConjugate 3 := ⟨by norm_num, by norm_num, by norm_num⟩
  have h_holder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (Fin m → Bool)))
    (f := fun ω ↦ (μ.real {ω}) ^ (2 / 3 : ℝ) * |Z ω| ^ (2 / 3 : ℝ))
    (g := fun ω ↦ (μ.real {ω}) ^ (1 / 3 : ℝ) * |Z ω| ^ (4 / 3 : ℝ))
    h_conj (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
  have h_sum_lhs : ∑ ω : Fin m → Bool,
      ((μ.real {ω}) ^ (2 / 3 : ℝ) * |Z ω| ^ (2 / 3 : ℝ)) *
        ((μ.real {ω}) ^ (1 / 3 : ℝ) * |Z ω| ^ (4 / 3 : ℝ)) = (m : ℝ) := by
    have h_term : ∀ ω : Fin m → Bool,
        ((μ.real {ω}) ^ (2 / 3 : ℝ) * |Z ω| ^ (2 / 3 : ℝ)) *
          ((μ.real {ω}) ^ (1 / 3 : ℝ) * |Z ω| ^ (4 / 3 : ℝ)) = μ.real {ω} • Z ω ^ 2 := fun ω ↦ by
      have hmu : (μ.real {ω}) ^ (2 / 3 : ℝ) * (μ.real {ω}) ^ (1 / 3 : ℝ) = μ.real {ω} := by
        rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ μ.real {ω}) with h0 | hpos
        · simp [← h0]
        · rw [← Real.rpow_add hpos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
      have hz : |Z ω| ^ (2 / 3 : ℝ) * |Z ω| ^ (4 / 3 : ℝ) = Z ω ^ 2 := by
        rcases eq_or_ne (Z ω) 0 with h0 | hne
        · simp [h0]
        · rw [← Real.rpow_add (abs_pos.mpr hne),
            show (2 / 3 : ℝ) + 4 / 3 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      calc ((μ.real {ω}) ^ (2 / 3 : ℝ) * |Z ω| ^ (2 / 3 : ℝ)) *
            ((μ.real {ω}) ^ (1 / 3 : ℝ) * |Z ω| ^ (4 / 3 : ℝ))
        _ = ((μ.real {ω}) ^ (2 / 3 : ℝ) * (μ.real {ω}) ^ (1 / 3 : ℝ)) *
              (|Z ω| ^ (2 / 3 : ℝ) * |Z ω| ^ (4 / 3 : ℝ)) := by ring
        _ = μ.real {ω} • Z ω ^ 2 := by rw [hmu, hz, smul_eq_mul]
    rw [Finset.sum_congr rfl fun ω _ ↦ h_term ω, ← integral_fintype Integrable.of_finite]
    exact hZ2
  have h_sum_f : (∑ ω : Fin m → Bool,
      ((μ.real {ω}) ^ (2 / 3 : ℝ) * |Z ω| ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) =
      (∫ ω, |Z ω| ∂μ) ^ (2 / 3 : ℝ) := by
    have h_term : ∀ ω : Fin m → Bool,
        ((μ.real {ω}) ^ (2 / 3 : ℝ) * |Z ω| ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
          μ.real {ω} • |Z ω| := fun ω ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul measureReal_nonneg, ← Real.rpow_mul (abs_nonneg _)]
      norm_num [smul_eq_mul]
    rw [Finset.sum_congr rfl fun ω _ ↦ h_term ω, ← integral_fintype Integrable.of_finite]
    norm_num
  have h_sum_g : (∑ ω : Fin m → Bool,
      ((μ.real {ω}) ^ (1 / 3 : ℝ) * |Z ω| ^ (4 / 3 : ℝ)) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) =
      (∫ ω, Z ω ^ 4 ∂μ) ^ (1 / 3 : ℝ) := by
    have h_term : ∀ ω : Fin m → Bool,
        ((μ.real {ω}) ^ (1 / 3 : ℝ) * |Z ω| ^ (4 / 3 : ℝ)) ^ (3 : ℝ) =
          μ.real {ω} • Z ω ^ 4 := fun ω ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul measureReal_nonneg, ← Real.rpow_mul (abs_nonneg _), smul_eq_mul]
      norm_num
      left
      have h4 : Z ω ^ 4 = (Z ω ^ 2) ^ 2 := by ring
      rw [h4, ← sq_abs (Z ω), ← pow_mul]
    rw [Finset.sum_congr rfl fun ω _ ↦ h_term ω, ← integral_fintype Integrable.of_finite]
  rw [h_sum_lhs, h_sum_f, h_sum_g] at h_holder
  have hZ1_nn : 0 ≤ ∫ ω, |Z ω| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hZ4_nn : 0 ≤ ∫ ω, Z ω ^ 4 ∂μ := integral_nonneg fun ω ↦ by positivity
  have h_rpow_le : (m : ℝ) ≤ (∫ ω, |Z ω| ∂μ) ^ (2 / 3 : ℝ) * (3 * (m : ℝ) ^ 2) ^ (1 / 3 : ℝ) :=
    h_holder.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hZ4_nn hZ4 (by norm_num))
      (Real.rpow_nonneg hZ1_nn _))
  have h_cubed := Real.rpow_le_rpow hm_pos.le h_rpow_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hZ_pow : ((∫ ω, |Z ω| ∂μ) ^ (2 / 3 : ℝ) * (3 * (m : ℝ) ^ 2) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      (∫ ω, |Z ω| ∂μ) * (Real.sqrt 3 * (m : ℝ)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hZ1_nn _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul hZ1_nn, ← Real.rpow_mul (by positivity),
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one,
      show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num,
      Real.mul_rpow zero_le_three (sq_nonneg _), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hm_pos.le]
  rw [hZ_pow] at h_cubed
  have h_int_avg : ∫ ω : Fin m → Bool, |(m : ℝ)⁻¹ * Z ω| ∂μ = (m : ℝ)⁻¹ * ∫ ω, |Z ω| ∂μ := by
    simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos), integral_const_mul]
  have h_m_eq : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast (m : ℝ) 2,
      ← Real.rpow_add hm_pos]
    norm_num
  have h_prod_pos : 0 < Real.sqrt 3 * (m : ℝ) := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hm_pos
  have hZ1_ge : (m : ℝ) * ((m : ℝ) ^ (-(1 / 2 : ℝ)) / Real.sqrt 3) ≤ ∫ ω, |Z ω| ∂μ := by
    refine le_of_mul_le_mul_right ?_ h_prod_pos
    calc ((m : ℝ) * ((m : ℝ) ^ (-(1 / 2 : ℝ)) / Real.sqrt 3)) * (Real.sqrt 3 * (m : ℝ))
      _ = (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ 2 := by
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      _ = (m : ℝ) ^ (3 / 2 : ℝ) := h_m_eq.symm
      _ ≤ (∫ ω, |Z ω| ∂μ) * (Real.sqrt 3 * (m : ℝ)) := h_cubed
  change (1 / Real.sqrt 3) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ∫ ω, |(m : ℝ)⁻¹ * Z ω| ∂μ
  rw [h_int_avg]
  calc (1 / Real.sqrt 3) * (m : ℝ) ^ (-(1 / 2 : ℝ))
    _ = (m : ℝ)⁻¹ * ((m : ℝ) * ((m : ℝ) ^ (-(1 / 2 : ℝ)) / Real.sqrt 3)) := by
        field_simp [hm_pos.ne']
    _ ≤ (m : ℝ)⁻¹ * ∫ ω, |Z ω| ∂μ := mul_le_mul_of_nonneg_left hZ1_ge (inv_nonneg.mpr hm_pos.le)

end RademacherHelpers

section PartOneAndTwo

/-- Diagonal Rademacher lower bound for `iIndepFun.integral_norm_average_le_piLp` across all
exponents `1 < p ≤ ∞` and all sample sizes `m ≥ 1`: on `Fin m → Bool`, independent symmetric
diagonal Rademacher vectors in `PiLp p (fun _ : Fin 2 ↦ ℝ)` have unit second moment, satisfy the
upper bound with `lpSampleConst 2 p`, and have expected sample-mean norm at least
`(1 / Real.sqrt 3) * m ^ (-(1 / 2)) > 0` (with exact values `1` at `m = 1` and `1 / 2` at
`m = 2`). -/
theorem exists_diagonal_rademacher_lpSampleMean (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (μ : Measure (Fin m → Bool))
      (X : Fin m → (Fin m → Bool) → PiLp p (fun _ : Fin 2 ↦ ℝ)),
      Nontrivial (Fin m → Bool) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, MemLp (X i) 2 μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 1) ∧
      (1 / Real.sqrt 3) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ∧
      0 < ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ∧
      ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ≤
        lpSampleConst 2 p * 1 / (m : ℝ) ^ (1 / lpSampleExp p) ∧
      (m = 1 → ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ = 1) ∧
      (m = 2 → ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ = 1 / 2) := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let μ : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ fairCoinMeasure
  have hnt : Nontrivial (Fin m → Bool) := ⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by
    have h0 := congr_fun h ⟨0, hm⟩; simp at h0⟩⟩
  let c : ℝ := if p = ⊤ then 1 else (2 : ℝ) ^ (-(1 / p.toReal))
  let v₀ : PiLp p (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp p (Function.const (Fin 2) c)
  let X : Fin m → (Fin m → Bool) → PiLp p (fun _ : Fin 2 ↦ ℝ) :=
    fun i ω ↦ rademacherVal (ω i) • v₀
  have hc_pos : 0 < c := by
    dsimp only [c]
    split_ifs
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos two_pos _
  have hv₀_norm : ‖v₀‖ = 1 := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp only [v₀, c, ↓reduceIte]
      rw [PiLp.norm_toLp_const' (1 : ℝ)]
      norm_num
    · rw [show v₀ = WithLp.toLp p (Function.const (Fin 2) c) from rfl,
        PiLp.norm_toLp_const hp_top c]
      simp only [Fintype.card_fin, one_div, ENNReal.toReal_inv, c, ite_eq_right hp_top]
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
      push_cast
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have hind : iIndepFun X μ :=
    iIndepFun.comp (iIndepFun_pi fun _ ↦ aemeasurable_id)
      (fun _ b ↦ rademacherVal b • v₀) fun _ ↦ Measurable.of_discrete
  have hmem : ∀ i, MemLp (X i) 2 μ := fun _ ↦ MemLp.of_discrete
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦ by
    dsimp only [X]
    rw [integral_smul_const, integral_rademacherVal_pi m i, zero_smul]
  have hnorm_pt : ∀ (i : Fin m) (ω : Fin m → Bool), ‖X i ω‖ = 1 := fun i ω ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_rademacherVal, hv₀_norm, mul_one]
  have hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 1 := fun i ↦ by
    simp_rw [hnorm_pt i, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hpt_avg : ∀ ω : Fin m → Bool,
      ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ = |(m : ℝ)⁻¹ * ∑ i : Fin m, rademacherVal (ω i)| :=
    fun ω ↦ by
      rw [show ∑ i : Fin m, X i ω = (∑ i : Fin m, rademacherVal (ω i)) • v₀ by
          simp only [X, Finset.sum_smul],
        smul_smul, norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one]
  have hlower : (1 / Real.sqrt 3) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ := by
    simp_rw [hpt_avg]
    exact rademacher_sum_abs_ge m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos_lb : 0 < (1 / Real.sqrt 3) * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) (Real.rpow_pos_of_pos hm_pos _)
  have hbound : ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ ≤
      lpSampleConst 2 p * 1 / (m : ℝ) ^ (1 / lpSampleExp p) := by
    have h := iIndepFun.integral_norm_average_le_piLp (d := 2) hm hp1 zero_le_one hind hmem hmean
      fun i ↦ by rw [hvar i]; norm_num
    simpa only [Nat.cast_ofNat] using h
  have hm1 : m = 1 → ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ = 1 := by
    rintro rfl
    simp_rw [hpt_avg]
    have hpt1 : ∀ ω : Fin 1 → Bool, |(1 : ℝ)⁻¹ * ∑ i : Fin 1, rademacherVal (ω i)| = 1 :=
      fun ω ↦ by simp [abs_rademacherVal]
    simp_rw [Nat.cast_one, hpt1, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hm2 : m = 2 → ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ = 1 / 2 := by
    rintro rfl
    simp_rw [hpt_avg]
    rw [integral_fintype Integrable.of_finite]
    have hpt_meas : ∀ ω : Fin 2 → Bool, μ.real {ω} = 1 / 4 := fun ω ↦ by
      rw [pi_fairCoinMeasure_singleton ω]; norm_num
    simp_rw [hpt_meas, smul_eq_mul, Nat.cast_ofNat]
    let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun q ↦ ![q.1, q.2]
        invFun := fun ω ↦ (ω 0, ω 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ω ↦ by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e
      (fun q : Bool × Bool ↦
        (1 / 4 : ℝ) * |(2 : ℝ)⁻¹ * (rademacherVal q.1 + rademacherVal q.2)|)
      (fun ω : Fin 2 → Bool ↦
        (1 / 4 : ℝ) * |(2 : ℝ)⁻¹ * ∑ i : Fin 2, rademacherVal (ω i)|)
      (fun q ↦ by simp [e, Fin.sum_univ_two])]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, rademacherVal]
    norm_num
  exact ⟨μ, X, hnt, inferInstance, hind, hmem, hmean, hvar, hlower, hpos_lb.trans_le hlower,
    hbound, hm1, hm2⟩

private noncomputable def basisRadX (p : ℝ≥0∞) (m : ℕ) (i : Fin m) (ω : Fin m → Bool) :
    PiLp p (fun _ : Fin m ↦ ℝ) :=
  rademacherVal (ω i) • PiLp.single p i (1 : ℝ)

private lemma basisRadX_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} (i : Fin m) (ω : Fin m → Bool) :
    ‖basisRadX p m i ω‖ = 1 := by
  rw [basisRadX, norm_smul, Real.norm_eq_abs, abs_rademacherVal, PiLp.norm_single, norm_one,
    mul_one]

private lemma basisRadX_avg_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {m : ℕ} (hm : 1 ≤ m) (ω : Fin m → Bool) :
    ‖(m : ℝ)⁻¹ • ∑ i : Fin m, basisRadX p m i ω‖ = (m : ℝ) ^ (-(1 - 1 / p.toReal)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  have hsum_norm : ‖∑ i : Fin m, basisRadX p m i ω‖ = (m : ℝ) ^ (1 / p.toReal) := by
    rw [PiLp.norm_eq_sum hp_pos]
    have hcoord : ∀ j : Fin m, ‖(∑ i : Fin m, basisRadX p m i ω) j‖ ^ p.toReal = 1 := fun j ↦ by
      have h_term : ∀ i : Fin m,
          basisRadX p m i ω j = if i = j then rademacherVal (ω j) else 0 := fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp [basisRadX]
        · simp [basisRadX, hi]
      have h_eval : (∑ i : Fin m, basisRadX p m i ω) j = rademacherVal (ω j) := by
        have h_map := map_sum (PiLp.proj p (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) j)
          (fun i ↦ basisRadX p m i ω) Finset.univ
        simp only [PiLp.proj_apply] at h_map
        rw [h_map, Finset.sum_congr rfl fun i _ ↦ h_term i, Finset.sum_ite_eq']
        simp
      rw [h_eval, Real.norm_eq_abs, abs_rademacherVal, Real.one_rpow]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos), hsum_norm,
    ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hm_pos]
  congr 1
  ring

/-- Coordinate-basis Rademacher sharpness ensemble for all `m ≥ 1` and `1 ≤ p < ∞`: independent
centered vectors in `PiLp p (fun _ : Fin m ↦ ℝ)` with unit second moment whose sample mean has
exact expected norm `(m : ℝ) ^ (-(1 - 1 / p.toReal))`. -/
theorem exists_basis_rademacher_lpSampleMean_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (μ : Measure (Fin m → Bool))
      (X : Fin m → (Fin m → Bool) → PiLp p (fun _ : Fin m ↦ ℝ)),
      Nontrivial (Fin m → Bool) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, MemLp (X i) 2 μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 1) ∧
      ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ = (m : ℝ) ^ (-(1 - 1 / p.toReal)) := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let μ : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ fairCoinMeasure
  have hnt : Nontrivial (Fin m → Bool) := ⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by
    have h0 := congr_fun h ⟨0, hm⟩; simp at h0⟩⟩
  have hind : iIndepFun (basisRadX p m) μ := by
    let f : Fin m → Bool → PiLp p (fun _ : Fin m ↦ ℝ) :=
      fun i b ↦ rademacherVal b • PiLp.single p i (1 : ℝ)
    exact iIndepFun_pi (μ := fun _ : Fin m ↦ fairCoinMeasure)
      fun i ↦ (Measurable.of_discrete : Measurable (f i)).aemeasurable
  have hmem : ∀ i, MemLp (basisRadX p m i) 2 μ := fun i ↦ by
    let f : Bool → PiLp p (fun _ : Fin m ↦ ℝ) :=
      fun b ↦ rademacherVal b • PiLp.single p i (1 : ℝ)
    have hmeas : AEStronglyMeasurable (basisRadX p m i) μ :=
      ((Measurable.of_discrete : Measurable f).comp (measurable_pi_apply i)).aestronglyMeasurable
    exact MemLp.of_bound hmeas 1 (.of_forall fun ω ↦ (basisRadX_norm i ω).le)
  have hmean : ∀ i, ∫ ω, basisRadX p m i ω ∂μ = 0 := fun i ↦ by
    dsimp only [basisRadX]
    rw [integral_smul_const, integral_rademacherVal_pi m i, zero_smul]
  have hvar : ∀ i, ∫ ω, ‖basisRadX p m i ω‖ ^ 2 ∂μ = 1 := fun i ↦ by
    simp_rw [basisRadX_norm i, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have havg : ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, basisRadX p m i ω‖ ∂μ =
      (m : ℝ) ^ (-(1 - 1 / p.toReal)) := by
    have hpt : ∀ ω : Fin m → Bool,
        ‖(m : ℝ)⁻¹ • ∑ i : Fin m, basisRadX p m i ω‖ = (m : ℝ) ^ (-(1 - 1 / p.toReal)) :=
      fun ω ↦ basisRadX_avg_norm hp_top hm ω
    simp_rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact ⟨μ, basisRadX p m, hnt, inferInstance, hind, hmem, hmean, hvar, havg⟩

/-- Failure of sample-mean decay at `p = 1`: for every sample size `m ≥ 1`, Rademacher-signed
standard basis vectors on `Fin m → Bool` in `PiLp 1 (fun _ : Fin m ↦ ℝ)` are independent,
centered, and have unit second moment, yet their sample mean has expected `L¹` norm identically
equal to `1`. -/
theorem exists_rademacher_lpSampleMean_one_eq_one (m : ℕ) (hm : 1 ≤ m) :
    ∃ (μ : Measure (Fin m → Bool))
      (X : Fin m → (Fin m → Bool) → PiLp 1 (fun _ : Fin m ↦ ℝ)),
      Nontrivial (Fin m → Bool) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, MemLp (X i) 2 μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 1) ∧
      ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ = 1 := by
  obtain ⟨μ, X, hnt, hprob, hind, hmem, hmean, hvar, havg⟩ :=
    exists_basis_rademacher_lpSampleMean_eq 1 (by simp) m hm
  simp only [ENNReal.toReal_one, div_one, sub_self, neg_zero, Real.rpow_zero] at havg
  exact ⟨μ, X, hnt, hprob, hind, hmem, hmean, hvar, havg⟩

/-- Exponent sharpness for `1 < p ≤ 2`: for every sample size `m ≥ 1`, coordinate-basis Rademacher
vectors on `Fin m → Bool` in `PiLp p (fun _ : Fin m ↦ ℝ)` attain exact expected sample-mean norm
`(m : ℝ) ^ (-(1 / lpSampleExp p))`, showing sharpness of `lpSampleExp p = p / (p - 1)`. -/
theorem exists_rademacher_lpSampleMean_le_two_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (μ : Measure (Fin m → Bool))
      (X : Fin m → (Fin m → Bool) → PiLp p (fun _ : Fin m ↦ ℝ)),
      Nontrivial (Fin m → Bool) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, MemLp (X i) 2 μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 1) ∧
      ∫ ω, ‖(m : ℝ)⁻¹ • ∑ i : Fin m, X i ω‖ ∂μ = (m : ℝ) ^ (-(1 / lpSampleExp p)) := by
  have hp_top : p ≠ ⊤ := (hp2.trans_lt (by simp)).ne
  obtain ⟨μ, X, hnt, hprob, hind, hmem, hmean, hvar, havg⟩ :=
    exists_basis_rademacher_lpSampleMean_eq p hp_top m hm
  have hp1_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hexp : 1 - 1 / p.toReal = 1 / lpSampleExp p := by
    rw [lpSampleExp_of_le_two hp1 hp2]
    field_simp [(zero_lt_one.trans hp1_real).ne', (sub_pos.mpr hp1_real).ne']
  rw [hexp] at havg
  exact ⟨μ, X, hnt, hprob, hind, hmem, hmean, hvar, havg⟩

end PartOneAndTwo

end PaperLib.ProbabilityTheory

end
