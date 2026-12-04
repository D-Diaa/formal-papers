module

public import PaperLib.Probability.EmpiricalProcess.DudleyUniformCLT
public import PaperLib.Probability.EmpiricalProcess.EmpProcessDonsker
public import PaperLib.Probability.EmpiricalProcess.PolyLinfEntropy
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.EmpiricalProcess.DudleyContinuity
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Concrete $P$-Donsker Witnesses and Product Permanence

This module establishes sharp lower-bound and separation witnesses for $P$-Donsker classes
and proves permanence of polynomial uniform $L^\infty$ entropy and the $P$-Donsker property
under pointwise products:

1. **Concrete Separation and Rate-Sharpness Witnesses**:
   - The 1-Lipschitz `[-1, 1]`-bounded class `ProbabilityTheory.unitIntervalLipschitzClass` on
     `unitInterval` satisfies `HasPolyUniformLinfEntropy` with exponent `c = 1`
     (`ProbabilityTheory.hasPolyUniformLinfEntropy_unitIntervalLipschitzClass`) and is $P$-Donsker
     under the uniform i.i.d. sequence
     (`ProbabilityTheory.isPDonsker_unitIntervalLipschitzClass`).
   - Exact $n^{-1/2}$ discrepancy lower-tail and rate-sharpness witness on Rademacher product
     spaces (`ProbabilityTheory.exists_rademacher_empiricalSupDiscrepancy_exact_rate`).
   - Positive and negative separation on `unitInterval`
     (`ProbabilityTheory.exists_unitInterval_lipschitz_donsker_and_measurable_not_totallyBounded`):
     all `[-1, 1]`-valued continuous functions fail total boundedness, $P$-Donsker, and
     polynomial uniform $L^\infty$ entropy.
2. **Product Permanence (`ℱ₁ * ℱ₂`)**:
   - Closure of polynomial uniform $L^\infty$ entropy under pointwise multiplication
     (`ProbabilityTheory.hasPolyUniformLinfEntropy_mul`), preserving the exponent bound
     `max c₁ c₂ < 2`.
   - Product permanence for the $P$-Donsker property
     (`ProbabilityTheory.isPDonsker_mul_of_hasPolyUniformLinfEntropy`).

## Main declarations

- `ProbabilityTheory.unitIntervalLipschitzClass`,
  `ProbabilityTheory.unitIntervalLipschitzClass_def`,
  `ProbabilityTheory.mem_unitIntervalLipschitzClass`,
  `ProbabilityTheory.hasPolyUniformLinfEntropy_unitIntervalLipschitzClass`,
  `ProbabilityTheory.isPDonsker_unitIntervalLipschitzClass`,
  `ProbabilityTheory.exists_rademacher_empiricalSupDiscrepancy_exact_rate`,
  `ProbabilityTheory.exists_unitInterval_lipschitz_donsker_and_measurable_not_totallyBounded`.
- `ProbabilityTheory.hasPolyUniformLinfEntropy_mul`,
  `ProbabilityTheory.isPDonsker_mul_of_hasPolyUniformLinfEntropy`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Rademacher Product Moment Helpers -/

section RademacherSumHelpers

private lemma iIndepFun_eval_infinitePi {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (ν : (i : ι) → Measure (β i))
    [∀ i, IsProbabilityMeasure (ν i)] :
    iIndepFun (fun i (x : ∀ j, β j) ↦ x i) (Measure.infinitePi ν) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  classical
  have hinter : (⋂ i ∈ s, (fun x : ∀ j, β j ↦ x i) ⁻¹' sets i) =
      Set.pi s (fun i ↦ if hi : i ∈ s then sets i else Set.univ) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
    exact ⟨fun h i hi ↦ by rw [dite_eq_left hi]; exact h i hi,
      fun h i hi ↦ by simpa [hi] using h i hi⟩
  rw [hinter, Measure.infinitePi_pi _ fun i hi ↦ by rw [dite_eq_left hi]; exact hsets i hi]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [dite_eq_left hi, ← Measure.map_apply (measurable_pi_apply i) (hsets i hi),
    Measure.infinitePi_map_eval]

private lemma ae_rademacherMeasure {p : ℝ → Prop} (h1 : p (-1)) (h2 : p 1) :
    ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, p x := by
  rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]
  simp [h1, h2]

private lemma integral_rademacher_sum_sq_eq (n : ℕ) :
    let μ : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    ∫ ω, (∑ i ∈ Finset.range n, ω i) ^ 2 ∂μ = n := by
  intro μ
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hY_meas (i : ℕ) : Measurable (Y i) := measurable_pi_apply i
  have hY_ind : iIndepFun Y μ :=
    iIndepFun_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  have hY_map (i : ℕ) : μ.map (Y i) = TauCeti.Probability.rademacherMeasure :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
  have hY_mean (i : ℕ) : ∫ ω, Y i ω ∂μ = 0 := by
    rw [← integral_map (hY_meas i).aemeasurable aestronglyMeasurable_id (f := fun x : ℝ ↦ x),
      hY_map i]
    simp
  have hY_memLp (i : ℕ) : MemLp (Y i) 2 μ := by
    refine MemLp.of_bound (hY_meas i).aestronglyMeasurable 1 ?_
    have hae_r : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, |x| = 1 :=
      ae_rademacherMeasure (by norm_num) (by norm_num)
    filter_upwards [(ae_map_iff (hY_meas i).aemeasurable
      (measurableSet_eq_fun continuous_abs.measurable measurable_const)).mp (hY_map i ▸ hae_r)]
      with ω hω
    simpa [Real.norm_eq_abs] using hω.le
  have hsum_mean : ∫ ω, (∑ i ∈ Finset.range n, Y i) ω ∂μ = 0 := by
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hY_memLp i).integrable one_le_two]
    simp [hY_mean]
  have hvar : Var[fun ω ↦ ∑ i ∈ Finset.range n, Y i ω; μ] =
      ∫ ω, (∑ i ∈ Finset.range n, ω i) ^ 2 ∂μ := by
    rw [variance_eq_integral (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hY_meas i).aemeasurable)]
    have hmean' : ∫ ω, ∑ i ∈ Finset.range n, Y i ω ∂μ = 0 := by
      simpa only [Finset.sum_apply] using hsum_mean
    simp [hmean', Y]
  have hfn : (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) = ∑ i ∈ Finset.range n, Y i :=
    funext fun ω ↦ (Finset.sum_apply ω (Finset.range n) Y).symm
  rw [← hvar, hfn, IndepFun.variance_sum (fun i _ ↦ hY_memLp i)
    (fun i _ j _ hij ↦ hY_ind.indepFun hij)]
  have hvar_i (i : ℕ) : Var[Y i; μ] = 1 := by
    rw [show Y i = id ∘ Y i from rfl,
      ← variance_map aestronglyMeasurable_id.aemeasurable (hY_meas i).aemeasurable, hY_map i]
    simp
  simp [hvar_i]

private lemma integrable_rademacher_sum_pow (n m : ℕ) :
    let μ : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    Integrable (fun ω ↦ (∑ i ∈ Finset.range n, ω i) ^ m) μ := by
  intro μ
  have hmeas : Measurable (fun ω : ℕ → ℝ ↦ (∑ i ∈ Finset.range n, ω i) ^ m) :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).pow_const m
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((n : ℝ) ^ m) ?_
  have hae_coord : ∀ i ∈ Finset.range n, ∀ᵐ ω ∂μ, |ω i| = 1 := fun i _ ↦ by
    have hae_r : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, |x| = 1 :=
      ae_rademacherMeasure (by norm_num) (by norm_num)
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable
      (measurableSet_eq_fun continuous_abs.measurable measurable_const)).mp
      ((measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) i).map_eq ▸ hae_r)
  filter_upwards [(ae_ball_iff (Finset.range n).countable_toSet).mpr hae_coord] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq <| by
    rw [Finset.sum_congr rfl fun i hi ↦ hω i hi, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]

private lemma integral_rademacher_sum_pow_four_le (n : ℕ) :
    let μ : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    ∫ ω, (∑ i ∈ Finset.range n, ω i) ^ 4 ∂μ ≤ 3 * (n : ℝ) ^ 2 := by
  intro μ
  induction n with
  | zero => simp
  | succ k ih =>
    let S : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ i ∈ Finset.range k, ω i
    let Z : (ℕ → ℝ) → ℝ := fun ω ↦ ω k
    have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hZ_meas : Measurable Z := measurable_pi_apply k
    have h_ind : IndepFun S Z μ := by
      have hind_pi : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) μ :=
        iIndepFun_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      have hdisj : Disjoint (Finset.range k) {k} :=
        Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
      have hsub := hind_pi.indepFun_finset (Finset.range k) {k} hdisj
        (fun i ↦ measurable_pi_apply i)
      let φ₁ : (↥(Finset.range k) → ℝ) → ℝ := fun f ↦ ∑ i : Finset.range k, f i
      let φ₂ : (↥({k} : Finset ℕ) → ℝ) → ℝ := fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩
      have hcomp1 : S = φ₁ ∘ (fun ω (i : Finset.range k) ↦ ω i.1) := by
        ext ω
        simp [S, φ₁, Finset.sum_attach]
      have hcomp2 : Z = φ₂ ∘ (fun ω (j : ({k} : Finset ℕ)) ↦ ω j.1) := rfl
      rw [hcomp1, hcomp2]
      exact hsub.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        (measurable_pi_apply _)
    have hZ_map : μ.map Z = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k).map_eq
    have hZ_ae_sq : (fun ω ↦ Z ω ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      have hae_rad : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ^ 2 = 1 :=
        ae_rademacherMeasure (by norm_num) (by norm_num)
      exact (ae_map_iff hZ_meas.aemeasurable (measurableSet_eq_fun (measurable_id.pow_const 2)
        measurable_const)).mp (hZ_map ▸ hae_rad)
    have hZ_mean : ∫ ω, Z ω ∂μ = 0 := by
      rw [← integral_map hZ_meas.aemeasurable aestronglyMeasurable_id (f := fun x : ℝ ↦ x),
        hZ_map]
      simp
    have hZ_pow3_mean : ∫ ω, Z ω ^ 3 ∂μ = 0 := by
      rw [← integral_map hZ_meas.aemeasurable
          (measurable_id.pow_const 3).aestronglyMeasurable (f := fun x : ℝ ↦ x ^ 3),
        hZ_map, TauCeti.Probability.integral_rademacherMeasure]
      norm_num
    have hS_bdd (m : ℕ) : Integrable (fun ω ↦ S ω ^ m) μ := integrable_rademacher_sum_pow k m
    have hZ_bdd (m : ℕ) : Integrable (fun ω ↦ Z ω ^ m) μ := by
      refine Integrable.of_bound (hZ_meas.pow_const m).aestronglyMeasurable 1 ?_
      filter_upwards [hZ_ae_sq] with ω hω
      rw [Real.norm_eq_abs, abs_pow, ← Real.sqrt_sq (abs_nonneg (Z ω)), sq_abs, hω, Real.sqrt_one,
        one_pow]
    have hexp : (fun ω ↦ (∑ i ∈ Finset.range (k + 1), ω i) ^ 4) =
        fun ω ↦ (((S ω ^ 4 + 4 * S ω ^ 3 * Z ω) + 6 * S ω ^ 2 * Z ω ^ 2) +
          4 * S ω * Z ω ^ 3) + Z ω ^ 4 := by
      ext ω
      rw [Finset.sum_range_succ]
      dsimp only [S, Z]
      ring
    have hi1 : Integrable (fun ω ↦ S ω ^ 4) μ := hS_bdd 4
    have hi2 : Integrable (fun ω ↦ 4 * S ω ^ 3 * Z ω) μ := by
      simpa [mul_assoc] using
        ((h_ind.comp (measurable_id.pow_const 3) (measurable_id.pow_const 1)).integrable_mul
          (hS_bdd 3) (hZ_bdd 1)).const_mul 4
    have hi3 : Integrable (fun ω ↦ 6 * S ω ^ 2 * Z ω ^ 2) μ := by
      simpa [mul_assoc] using
        ((h_ind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
          (hS_bdd 2) (hZ_bdd 2)).const_mul 6
    have hi4 : Integrable (fun ω ↦ 4 * S ω * Z ω ^ 3) μ := by
      simpa [mul_assoc] using
        ((h_ind.comp (measurable_id.pow_const 1) (measurable_id.pow_const 3)).integrable_mul
          (hS_bdd 1) (hZ_bdd 3)).const_mul 4
    have hi5 : Integrable (fun ω ↦ Z ω ^ 4) μ := hZ_bdd 4
    have hi12 : Integrable (fun ω ↦ S ω ^ 4 + 4 * S ω ^ 3 * Z ω) μ := hi1.add hi2
    have hi123 : Integrable (fun ω ↦ S ω ^ 4 + 4 * S ω ^ 3 * Z ω + 6 * S ω ^ 2 * Z ω ^ 2) μ :=
      hi12.add hi3
    have hi1234 : Integrable
        (fun ω ↦ S ω ^ 4 + 4 * S ω ^ 3 * Z ω + 6 * S ω ^ 2 * Z ω ^ 2 + 4 * S ω * Z ω ^ 3) μ :=
      hi123.add hi4
    rw [hexp, integral_add hi1234 hi5, integral_add hi123 hi4, integral_add hi12 hi3,
      integral_add hi1 hi2]
    have e2 : ∫ ω, 4 * S ω ^ 3 * Z ω ∂μ = 0 := by
      have hmul : ∫ ω, S ω ^ 3 * Z ω ∂μ = (∫ ω, S ω ^ 3 ∂μ) * (∫ ω, Z ω ∂μ) := by
        simpa [Function.comp_def] using
          (h_ind.comp (measurable_id.pow_const 3)
            (measurable_id.pow_const 1)).integral_mul_eq_mul_integral
            (hS_bdd 3).aestronglyMeasurable (hZ_bdd 1).aestronglyMeasurable
      rw [show (fun ω ↦ 4 * S ω ^ 3 * Z ω) = fun ω ↦ 4 * (S ω ^ 3 * Z ω) by ext; ring,
        integral_const_mul, hmul, hZ_mean, mul_zero, mul_zero]
    have e4 : ∫ ω, 4 * S ω * Z ω ^ 3 ∂μ = 0 := by
      have hmul : ∫ ω, S ω * Z ω ^ 3 ∂μ = (∫ ω, S ω ∂μ) * (∫ ω, Z ω ^ 3 ∂μ) := by
        simpa [Function.comp_def] using
          (h_ind.comp (measurable_id.pow_const 1)
            (measurable_id.pow_const 3)).integral_mul_eq_mul_integral
            (hS_bdd 1).aestronglyMeasurable (hZ_bdd 3).aestronglyMeasurable
      rw [show (fun ω ↦ 4 * S ω * Z ω ^ 3) = fun ω ↦ 4 * (S ω * Z ω ^ 3) by ext; ring,
        integral_const_mul, hmul, hZ_pow3_mean, mul_zero, mul_zero]
    have e3 : ∫ ω, 6 * S ω ^ 2 * Z ω ^ 2 ∂μ = 6 * (k : ℝ) := by
      have hae3 : (fun ω ↦ 6 * S ω ^ 2 * Z ω ^ 2) =ᵐ[μ] fun ω ↦ 6 * S ω ^ 2 := by
        filter_upwards [hZ_ae_sq] with ω hω
        rw [hω, mul_one]
      rw [integral_congr_ae hae3, integral_const_mul, integral_rademacher_sum_sq_eq k]
    have e5 : ∫ ω, Z ω ^ 4 ∂μ = 1 := by
      have hae5 : (fun ω ↦ Z ω ^ 4) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hZ_ae_sq] with ω hω
        rw [show Z ω ^ 4 = (Z ω ^ 2) ^ 2 by ring, hω, one_pow]
      rw [integral_congr_ae hae5, integral_const, probReal_univ, one_smul]
    rw [e2, e3, e4, e5]
    push_cast
    nlinarith [ih]

end RademacherSumHelpers

/-! ### 2. Unit-Interval Lipschitz and Rademacher Witnesses -/

section UnitIntervalAndRademacherWitnesses

private def unitIntervalHat (m j : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |(m : ℝ) * t - (j : ℝ)|)

private lemma unitIntervalHat_nonneg (m j : ℕ) (t : ℝ) : 0 ≤ unitIntervalHat m j t :=
  le_max_left _ _

private lemma continuous_unitIntervalHat (m j : ℕ) : Continuous (unitIntervalHat m j) :=
  continuous_const.max (continuous_const.sub ((continuous_const.mul continuous_id).sub
    continuous_const).abs)

private lemma unitIntervalHat_eq_zero_of_abs_ge {m j : ℕ} {t : ℝ}
    (h : 1 ≤ |(m : ℝ) * t - (j : ℝ)|) : unitIntervalHat m j t = 0 :=
  max_eq_left (sub_nonpos.mpr h)

private lemma sum_unitIntervalHat_eq_one {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ j ∈ Finset.range (m + 1), unitIntervalHat m j t = 1 := by
  rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
  · rw [Finset.sum_eq_single m (fun j hj hjm ↦ unitIntervalHat_eq_zero_of_abs_ge (by
        have hjm' : j + 1 ≤ m :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
        have hleR : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm'
        rw [mul_one, abs_of_nonneg (sub_nonneg.mpr (by linarith))]
        linarith)) (by simp)]
    simp [unitIntervalHat]
  · let k : ℕ := Nat.floor ((m : ℝ) * t)
    have hk_le : (k : ℝ) ≤ (m : ℝ) * t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) ht0)
    have hlt_k1 : (m : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt_m : k < m := by
      rw [← @Nat.cast_lt ℝ]
      exact hk_le.trans_lt (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hm) ht1_lt)
    have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hk1_mem : k + 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hsum_split : ∑ j ∈ Finset.range (m + 1), unitIntervalHat m j t =
        unitIntervalHat m k t + unitIntervalHat m (k + 1) t := by
      rw [← Finset.add_sum_erase _ _ hk_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hk1_mem⟩)]
      have hzero : ∑ j ∈ (Finset.range (m + 1) |>.erase k |>.erase (k + 1)),
          unitIntervalHat m j t = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ unitIntervalHat_eq_zero_of_abs_ge ?_
        have hj1 : j ≠ k + 1 := (Finset.mem_erase.mp hj).1
        have hj2 : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rcases lt_or_gt_of_ne hj2 with hjk | hkj
        · have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hkj' : (k : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : k + 2 ≤ j)
          rw [abs_of_nonpos (by linarith)]
          linarith
      rw [hzero, add_zero]
    rw [hsum_split]
    dsimp only [unitIntervalHat]
    have ha1 : |(m : ℝ) * t - (k : ℝ)| = (m : ℝ) * t - (k : ℝ) := abs_of_nonneg (by linarith)
    have ha2 : |(m : ℝ) * t - ((k + 1 : ℕ) : ℝ)| = ((k : ℝ) + 1) - (m : ℝ) * t := by
      push_cast
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [ha1, ha2, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

private lemma two_mul_add_one_le_three_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m + 1 ≤ 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    omega

private lemma real_log_three_le_two : Real.log 3 ≤ 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  linarith

private def hatPiecewiseBcf {α : Type*} [TopologicalSpace α] (m : ℕ) (φ : α → unitInterval)
    (hφ : Continuous φ) (c : ℕ → ℝ) : α →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ ∑ j ∈ Finset.range (m + 1), c j * unitIntervalHat m j (φ x), by
      have _ (j : ℕ) : Continuous fun x ↦ c j * unitIntervalHat m j (φ x) :=
        continuous_const.mul
          ((continuous_unitIntervalHat m j).comp (continuous_subtype_val.comp hφ))
      fun_prop⟩
    (2 * ∑ j ∈ Finset.range (m + 1), |c j|)
    fun x y ↦ by
      have hpt (z : α) : |∑ j ∈ Finset.range (m + 1), c j * unitIntervalHat m j (φ z)| ≤
          ∑ j ∈ Finset.range (m + 1), |c j| := by
        calc |∑ j ∈ Finset.range (m + 1), c j * unitIntervalHat m j (φ z)|
          _ ≤ ∑ j ∈ Finset.range (m + 1), |c j * unitIntervalHat m j (φ z)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.range (m + 1), |c j| * unitIntervalHat m j (φ z) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (unitIntervalHat_nonneg m j (φ z))]
          _ ≤ ∑ j ∈ Finset.range (m + 1), |c j| * 1 := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (max_le zero_le_one (sub_le_self 1 (abs_nonneg _))) (abs_nonneg _)
          _ = ∑ j ∈ Finset.range (m + 1), |c j| := by simp
      change dist (∑ j ∈ Finset.range (m + 1), c j * unitIntervalHat m j (φ x))
        (∑ j ∈ Finset.range (m + 1), c j * unitIntervalHat m j (φ y)) ≤
        2 * ∑ j ∈ Finset.range (m + 1), |c j|
      rw [Real.dist_eq]
      calc |∑ j ∈ Finset.range (m + 1), c j * unitIntervalHat m j (φ x) -
              ∑ j ∈ Finset.range (m + 1), c j * unitIntervalHat m j (φ y)|
        _ ≤ |∑ j ∈ Finset.range (m + 1), c j * unitIntervalHat m j (φ x)| +
              |∑ j ∈ Finset.range (m + 1), c j * unitIntervalHat m j (φ y)| := abs_sub _ _
        _ ≤ (∑ j ∈ Finset.range (m + 1), |c j|) + (∑ j ∈ Finset.range (m + 1), |c j|) :=
            add_le_add (hpt x) (hpt y)
        _ = 2 * ∑ j ∈ Finset.range (m + 1), |c j| := (two_mul _).symm

private lemma hatPiecewiseBcf_apply {α : Type*} [TopologicalSpace α] (m : ℕ) (φ : α → unitInterval)
    (hφ : Continuous φ) (c : ℕ → ℝ) (x : α) :
    hatPiecewiseBcf m φ hφ c x = ∑ j ∈ Finset.range (m + 1), c j * unitIntervalHat m j (φ x) :=
  rfl

private def stepGridCode (m : ℕ) (d : Fin m → Fin 3) (j : ℕ) (prev : ℤ) : ℤ :=
  if hj : j < m then prev + ((d ⟨j, hj⟩ : ℕ) : ℤ) - 1 else prev

private def seqGridCode (m : ℕ) (k₀ : ℤ) (d : Fin m → Fin 3) : ℕ → ℤ :=
  Nat.rec k₀ (stepGridCode m d)

private lemma polyUniformLinfEntropy_lipschitzMap {α : Type*} [TopologicalSpace α]
    (φ : α → unitInterval) (hφ_cont : Continuous φ) (hφ_surj : Function.Surjective φ) :
    HasPolyUniformLinfEntropy
      {g : α →ᵇ ℝ | (∀ x, |g x| ≤ 1) ∧ ∀ x y, |g x - g y| ≤ |(φ x : ℝ) - (φ y : ℝ)|}
      1 24 1 := by
  classical
  let ℱ : Set (α →ᵇ ℝ) :=
    {g : α →ᵇ ℝ | (∀ x, |g x| ≤ 1) ∧ ∀ x y, |g x - g y| ≤ |(φ x : ℝ) - (φ y : ℝ)|}
  refine ⟨fun g hg ↦ (norm_le zero_le_one).mpr hg.1, fun ε hε ↦ ?_⟩
  rcases le_or_gt 2 ε with hε2 | hε2
  · have hed : ediam ℱ ≤ Real.toNNReal ε := by
      refine ediam_le_of_forall_dist_le fun f hf g hg ↦ ?_
      calc dist f g
        _ ≤ ‖f‖ + ‖g‖ := dist_le_norm_add_norm f g
        _ ≤ (1 : ℝ) + 1 :=
            add_le_add ((norm_le zero_le_one).mpr hf.1) ((norm_le zero_le_one).mpr hg.1)
        _ = 2 := by norm_num
        _ ≤ ε := hε2
    have hcov1 : Metric.coveringNumber (Real.toNNReal ε) ℱ ≤ 1 :=
      Metric.coveringNumber_le_one_of_ediam_le hed
    have hne : Metric.coveringNumber (Real.toNNReal ε) ℱ ≠ ⊤ :=
      ne_top_of_le_ne_top (by decide : (1 : ℕ∞) ≠ ⊤) hcov1
    refine ⟨hne, ?_⟩
    have hnat : (Metric.coveringNumber (Real.toNNReal ε) ℱ).toNat ≤ 1 :=
      ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat hne] using hcov1)
    have hlog0 : Real.log ((Metric.coveringNumber (Real.toNNReal ε) ℱ).toNat : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnat with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hlog0]
    positivity
  · let m : ℕ := Nat.floor (4 / ε) + 1
    have hm_ge3 : 3 ≤ m := by
      have h2 : (2 : ℝ) < 4 / ε := by
        rw [lt_div_iff₀ hε]
        linarith
      exact Nat.succ_le_succ (Nat.le_floor h2.le)
    have hm_pos : 0 < m := by omega
    have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hm_gt : 4 / ε < (m : ℝ) := by
      push_cast [m]
      exact Nat.lt_floor_add_one (4 / ε)
    have hm_inv_lt : (m : ℝ)⁻¹ < ε / 4 := by
      rw [inv_lt_comm₀ hm_pos' (by positivity), inv_div]
      exact hm_gt
    let codeSet : Finset (ℤ × (Fin m → Fin 3)) := Finset.Icc (-m : ℤ) m ×ˢ Finset.univ
    let T_code : Finset (α →ᵇ ℝ) :=
      codeSet.image fun p ↦
        hatPiecewiseBcf m φ hφ_cont fun j ↦ (seqGridCode m p.1 p.2 j : ℝ) / (m : ℝ)
    have hT_cov : Metric.IsCover (Real.toNNReal (ε / 2)) ℱ (T_code : Set (α →ᵇ ℝ)) := by
      intro g hg
      have hgrid_exists : ∀ j : Fin (m + 1),
          ∃ x : α, (φ x : ℝ) = (j.1 : ℝ) / (m : ℝ) := by
        intro j
        have hj_le : (j.1 : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp j.2
        let t : unitInterval :=
          ⟨(j.1 : ℝ) / (m : ℝ), by positivity, div_le_one_of_le₀ hj_le hm_pos'.le⟩
        obtain ⟨x, hx⟩ := hφ_surj t
        exact ⟨x, congrArg Subtype.val hx⟩
      choose x_grid hx_grid using hgrid_exists
      let k_g : ℕ → ℤ := fun j ↦
        if hj : j < m + 1 then Int.floor ((m : ℝ) * g (x_grid ⟨j, hj⟩)) else 0
      have hk0_mem : k_g 0 ∈ Finset.Icc (-m : ℤ) m := by
        simp only [k_g, Nat.zero_lt_succ, ↓reduceDIte, Finset.mem_Icc]
        have hg0 : |g (x_grid ⟨0, Nat.zero_lt_succ m⟩)| ≤ 1 := hg.1 _
        have hlo : ((-m : ℤ) : ℝ) ≤ (m : ℝ) * g (x_grid ⟨0, Nat.zero_lt_succ m⟩) := by
          push_cast
          nlinarith [abs_le.mp hg0]
        have hhi : (m : ℝ) * g (x_grid ⟨0, Nat.zero_lt_succ m⟩) ≤ ((m : ℤ) : ℝ) := by
          push_cast
          nlinarith [abs_le.mp hg0]
        exact ⟨Int.le_floor.mpr hlo, Int.cast_le.mp ((Int.floor_le _).trans hhi)⟩
      have hk_step (j : Fin m) :
          k_g j.1 - 1 ≤ k_g (j.1 + 1) ∧ k_g (j.1 + 1) ≤ k_g j.1 + 1 := by
        have hj0 : j.1 < m + 1 := by omega
        have hj1 : j.1 + 1 < m + 1 := by omega
        simp only [k_g, hj0, hj1, ↓reduceDIte]
        set a : ℝ := (m : ℝ) * g (x_grid ⟨j.1, hj0⟩)
        set b : ℝ := (m : ℝ) * g (x_grid ⟨j.1 + 1, hj1⟩)
        have hab : |b - a| ≤ 1 := by
          have hlip := hg.2 (x_grid ⟨j.1 + 1, hj1⟩) (x_grid ⟨j.1, hj0⟩)
          rw [hx_grid ⟨j.1 + 1, hj1⟩, hx_grid ⟨j.1, hj0⟩] at hlip
          have hdiff_phi : |(((j.1 + 1 : ℕ) : ℝ) / (m : ℝ)) - ((j.1 : ℝ) / (m : ℝ))| =
              (m : ℝ)⁻¹ := by
            push_cast
            rw [show ((j.1 : ℝ) + 1) / (m : ℝ) - (j.1 : ℝ) / (m : ℝ) = (m : ℝ)⁻¹ by ring,
              abs_of_pos (inv_pos.mpr hm_pos')]
          rw [hdiff_phi] at hlip
          calc |b - a|
            _ = (m : ℝ) * |g (x_grid ⟨j.1 + 1, hj1⟩) - g (x_grid ⟨j.1, hj0⟩)| := by
                rw [show b - a = (m : ℝ) * (g (x_grid ⟨j.1 + 1, hj1⟩) - g (x_grid ⟨j.1, hj0⟩))
                  by dsimp [a, b]; ring, abs_mul, abs_of_pos hm_pos']
            _ ≤ (m : ℝ) * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hlip hm_pos'.le
            _ = 1 := mul_inv_cancel₀ hm_pos'.ne'
        have hfl_a : (Int.floor a : ℝ) ≤ a := Int.floor_le a
        have hlt_a : a < (Int.floor a : ℝ) + 1 := Int.lt_floor_add_one a
        have h1 : ((Int.floor a - 1 : ℤ) : ℝ) ≤ b := by
          push_cast
          linarith [abs_le.mp hab]
        have h2 : b < ((Int.floor a + 2 : ℤ) : ℝ) := by
          push_cast
          linarith [abs_le.mp hab]
        exact ⟨Int.le_floor.mpr h1, by linarith [Int.floor_lt.mpr h2]⟩
      let d : Fin m → Fin 3 := fun j ↦
        ⟨(k_g (j.1 + 1) - k_g j.1 + 1).toNat, by
          have hs := hk_step j
          omega⟩
      have hd_eq (j : Fin m) :
          k_g j.1 + ((d j : ℕ) : ℤ) - 1 = k_g (j.1 + 1) := by
        have hs := hk_step j
        dsimp [d]
        omega
      have hseq_eq : ∀ j : ℕ, j ≤ m → seqGridCode m (k_g 0) d j = k_g j := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          have him : i < m := by omega
          change stepGridCode m d i (seqGridCode m (k_g 0) d i) = k_g (i + 1)
          rw [ih (by omega), stepGridCode, dite_eq_left him]
          exact hd_eq ⟨i, him⟩
      let h_approx : α →ᵇ ℝ :=
        hatPiecewiseBcf m φ hφ_cont fun j ↦ (seqGridCode m (k_g 0) d j : ℝ) / (m : ℝ)
      have hh_mem : h_approx ∈ (T_code : Set (α →ᵇ ℝ)) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(k_g 0, d),
          Finset.mem_product.mpr ⟨hk0_mem, Finset.mem_univ d⟩, rfl⟩)
      refine ⟨h_approx, hh_mem, ?_⟩
      change edist g h_approx ≤ Real.toNNReal (ε / 2)
      have hcoe : ((Real.toNNReal (ε / 2) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (half_pos hε).le]
      rw [edist_comm, edist_dist, hcoe]
      refine ENNReal.ofReal_le_ofReal ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
        fun x ↦ ?_)
      have hsum_hat : ∑ j ∈ Finset.range (m + 1), unitIntervalHat m j (φ x) = 1 :=
        sum_unitIntervalHat_eq_one hm_pos (φ x).2.1 (φ x).2.2
      have hdiff_sum : h_approx x - g x =
          ∑ j ∈ Finset.range (m + 1),
            ((k_g j : ℝ) / (m : ℝ) - g x) * unitIntervalHat m j (φ x) := by
        rw [hatPiecewiseBcf_apply]
        have hcongr : ∑ j ∈ Finset.range (m + 1),
              ((seqGridCode m (k_g 0) d j : ℝ) / (m : ℝ)) * unitIntervalHat m j (φ x) =
            ∑ j ∈ Finset.range (m + 1),
              ((k_g j : ℝ) / (m : ℝ)) * unitIntervalHat m j (φ x) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [hseq_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        rw [hcongr]
        conv_lhs => rhs; rw [← one_mul (g x), ← hsum_hat, Finset.sum_mul]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [Real.dist_eq, hdiff_sum]
      calc |∑ j ∈ Finset.range (m + 1),
              ((k_g j : ℝ) / (m : ℝ) - g x) * unitIntervalHat m j (φ x)|
        _ ≤ ∑ j ∈ Finset.range (m + 1),
              |((k_g j : ℝ) / (m : ℝ) - g x) * unitIntervalHat m j (φ x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (m + 1),
              |(k_g j : ℝ) / (m : ℝ) - g x| * unitIntervalHat m j (φ x) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (unitIntervalHat_nonneg m j (φ x))]
        _ ≤ ∑ j ∈ Finset.range (m + 1), (2 * (m : ℝ)⁻¹) * unitIntervalHat m j (φ x) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rcases le_or_gt 1 |(m : ℝ) * (φ x : ℝ) - (j : ℝ)| with hhat | hhat
            · rw [unitIntervalHat_eq_zero_of_abs_ge hhat, mul_zero, mul_zero]
            · have hj_lt : j < m + 1 := Finset.mem_range.mp hj
              have hphi_dist : |(φ (x_grid ⟨j, hj_lt⟩) : ℝ) - (φ x : ℝ)| ≤ (m : ℝ)⁻¹ := by
                rw [hx_grid ⟨j, hj_lt⟩, abs_sub_comm]
                have hdiv : |(φ x : ℝ) - (j : ℝ) / (m : ℝ)| =
                    |(m : ℝ) * (φ x : ℝ) - (j : ℝ)| / (m : ℝ) := by
                  rw [show (φ x : ℝ) - (j : ℝ) / (m : ℝ) =
                      ((m : ℝ) * (φ x : ℝ) - (j : ℝ)) / (m : ℝ) by field_simp [hm_pos'.ne'],
                    abs_div, abs_of_pos hm_pos']
                rw [hdiv, div_eq_mul_inv]
                exact mul_le_of_le_one_left (inv_nonneg.mpr hm_pos'.le) hhat.le
              have hk_dist : |(k_g j : ℝ) / (m : ℝ) - g (x_grid ⟨j, hj_lt⟩)| ≤ (m : ℝ)⁻¹ := by
                simp only [k_g, hj_lt, ↓reduceDIte]
                set y : ℝ := (m : ℝ) * g (x_grid ⟨j, hj_lt⟩)
                have hy1 : (Int.floor y : ℝ) ≤ y := Int.floor_le y
                have hy2 : y < (Int.floor y : ℝ) + 1 := Int.lt_floor_add_one y
                have habs_y : |(Int.floor y : ℝ) - y| ≤ 1 :=
                  abs_le.mpr ⟨by linarith, by linarith⟩
                have hdiv : |(Int.floor y : ℝ) / (m : ℝ) - g (x_grid ⟨j, hj_lt⟩)| =
                    |(Int.floor y : ℝ) - y| / (m : ℝ) := by
                  rw [show (Int.floor y : ℝ) / (m : ℝ) - g (x_grid ⟨j, hj_lt⟩) =
                      ((Int.floor y : ℝ) - y) / (m : ℝ) by dsimp [y]; field_simp [hm_pos'.ne'],
                    abs_div, abs_of_pos hm_pos']
                rw [hdiv, div_eq_mul_inv]
                exact mul_le_of_le_one_left (inv_nonneg.mpr hm_pos'.le) habs_y
              have hterm : |(k_g j : ℝ) / (m : ℝ) - g x| ≤ 2 * (m : ℝ)⁻¹ := by
                calc |(k_g j : ℝ) / (m : ℝ) - g x|
                  _ = |((k_g j : ℝ) / (m : ℝ) - g (x_grid ⟨j, hj_lt⟩)) +
                        (g (x_grid ⟨j, hj_lt⟩) - g x)| := by ring_nf
                  _ ≤ |(k_g j : ℝ) / (m : ℝ) - g (x_grid ⟨j, hj_lt⟩)| +
                        |g (x_grid ⟨j, hj_lt⟩) - g x| := abs_add_le _ _
                  _ ≤ (m : ℝ)⁻¹ + (m : ℝ)⁻¹ :=
                      add_le_add hk_dist ((hg.2 _ _).trans hphi_dist)
                  _ = 2 * (m : ℝ)⁻¹ := (two_mul _).symm
              exact mul_le_mul_of_nonneg_right hterm (unitIntervalHat_nonneg m j (φ x))
        _ = 2 * (m : ℝ)⁻¹ := by
            rw [← Finset.mul_sum, hsum_hat, mul_one]
        _ ≤ ε / 2 := by linarith
    have h2mul : Real.toNNReal ε = 2 * Real.toNNReal (ε / 2) := by
      ext
      simp [Real.coe_toNNReal _ hε.le, Real.coe_toNNReal _ (half_pos hε).le]
      ring
    have hcard_code : codeSet.card = (2 * m + 1) * 3 ^ m := by
      simp only [codeSet, Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      have htoNat : ((m : ℤ) + 1 - (-m : ℤ)).toNat = 2 * m + 1 := by omega
      rw [htoNat]
    have hcov_le : Metric.coveringNumber (Real.toNNReal ε) ℱ ≤ (3 ^ (2 * m) : ℕ) := by
      rw [h2mul]
      calc Metric.coveringNumber (2 * Real.toNNReal (ε / 2)) ℱ
        _ ≤ Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) ℱ :=
            Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
        _ ≤ (T_code : Set (α →ᵇ ℝ)).encard := hT_cov.externalCoveringNumber_le_encard
        _ = T_code.card := Set.encard_coe_eq_coe_finsetCard T_code
        _ ≤ codeSet.card := Nat.cast_le.mpr Finset.card_image_le
        _ ≤ ((3 ^ m * 3 ^ m : ℕ) : ℕ∞) := by
            rw [hcard_code]
            exact_mod_cast Nat.mul_le_mul_right (3 ^ m) (two_mul_add_one_le_three_pow hm_ge3)
        _ = (3 ^ (2 * m) : ℕ) := by
            rw [← pow_add, two_mul]
    have hne : Metric.coveringNumber (Real.toNNReal ε) ℱ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov_le
    refine ⟨hne, ?_⟩
    set N := (Metric.coveringNumber (Real.toNNReal ε) ℱ).toNat
    have hN_le : N ≤ 3 ^ (2 * m) :=
      ENat.toNat_le_of_le_natCast (by simpa [N, ENat.natCast_toNat hne] using hcov_le)
    have hlog_le : Real.log (N : ℝ) ≤ (2 * m : ℝ) * Real.log 3 := by
      rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
      · rw [hN0, Nat.cast_zero, Real.log_zero]
        exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
      · calc Real.log (N : ℝ)
          _ ≤ Real.log ((3 ^ (2 * m) : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast hN_pos) (by exact_mod_cast hN_le)
          _ = (2 * m : ℝ) * Real.log 3 := by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hm_le : (m : ℝ) ≤ 4 / ε + 1 := by
      dsimp [m]
      push_cast
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 4 / ε)]
    have h1_le : 1 ≤ 2 / ε := (one_le_div hε).mpr hε2.le
    calc Real.log (N : ℝ)
      _ ≤ (2 * m : ℝ) * Real.log 3 := hlog_le
      _ ≤ (2 * (4 / ε + 1)) * 2 :=
          mul_le_mul (by linarith) real_log_three_le_two (Real.log_nonneg (by norm_num))
            (by positivity)
      _ = 16 / ε + 4 := by ring
      _ ≤ 16 / ε + 4 * (2 / ε) := by linarith
      _ = 24 * ε ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]
          ring

/-- Canonical 1D $1$-Lipschitz $[-1, 1]$-bounded function class on `unitInterval`. -/
def unitIntervalLipschitzClass : Set (unitInterval →ᵇ ℝ) :=
  {g : unitInterval →ᵇ ℝ | (∀ x, |g x| ≤ 1) ∧ ∀ x y, |g x - g y| ≤ |(x : ℝ) - (y : ℝ)|}

lemma unitIntervalLipschitzClass_def :
    unitIntervalLipschitzClass =
      {g : unitInterval →ᵇ ℝ | (∀ x, |g x| ≤ 1) ∧ ∀ x y, |g x - g y| ≤ |(x : ℝ) - (y : ℝ)|} :=
  rfl

@[simp, grind =]
lemma mem_unitIntervalLipschitzClass {g : unitInterval →ᵇ ℝ} :
    g ∈ unitIntervalLipschitzClass ↔
      (∀ x, |g x| ≤ 1) ∧ ∀ x y, |g x - g y| ≤ |(x : ℝ) - (y : ℝ)| := Iff.rfl

/-- `unitIntervalLipschitzClass` satisfies polynomial uniform $L^\infty$ entropy with exponent
`c = 1`. -/
theorem hasPolyUniformLinfEntropy_unitIntervalLipschitzClass :
    HasPolyUniformLinfEntropy unitIntervalLipschitzClass 1 24 1 :=
  polyUniformLinfEntropy_lipschitzMap id continuous_id Function.surjective_id

/-- `unitIntervalLipschitzClass` is $P$-Donsker under the canonical i.i.d. uniform sequence on
`unitInterval`. -/
theorem isPDonsker_unitIntervalLipschitzClass :
    IsPDonsker (volume : Measure unitInterval) (fun i (ω : ℕ → unitInterval) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
      unitIntervalLipschitzClass :=
  isPDonsker_of_hasPolyUniformLinfEntropy
    (fun i ↦ measurable_pi_apply i)
    (iIndepFun_eval_infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
    (fun i ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (volume : Measure unitInterval)) i).map_eq)
    (fun g _ ↦ g.continuous.measurable)
    hasPolyUniformLinfEntropy_unitIntervalLipschitzClass
    zero_le_one one_lt_two

/-- Concrete Rademacher witness demonstrating both $P$-Donsker upper $O_{\mathbb{P}}(n^{-1/2})$
convergence and exact $n^{-1/2}$ lower tightness (uniform non-vanishing lower tail bound `3 / 16`
and impossibility of any $o(n^{-1/2})$ rate). -/
theorem exists_rademacher_empiricalSupDiscrepancy_exact_rate :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → ℝ) → ℝ)
      (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ) (ℱ : Set (ℝ →ᵇ ℝ)),
      IsPDonsker P X μ ℱ ∧
      (∀ n : ℕ, 3 / 16 ≤ μ.real {ω |
        (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          sSup ((fun g : ℝ →ᵇ ℝ ↦
            |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g (X i ω) - ∫ x, g x ∂P|) ''
            ℱ)}) ∧
      (∀ r : ℕ → ℝ, Tendsto (fun n ↦ √((n + 1 : ℕ) : ℝ) * |r n|) atTop (𝓝 0) →
        ¬ IsBigOInProbability (fun _ : ℕ ↦ μ)
          (fun n ω ↦ sSup ((fun g : ℝ →ᵇ ℝ ↦
            |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g (X i ω) - ∫ x, g x ∂P|) '' ℱ))
          r) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ P)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let g₀ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max (-1) (min 1 x), continuous_const.max (continuous_const.min continuous_id)⟩
    2 fun x y ↦ by
      have hb (z : ℝ) : |max (-1 : ℝ) (min 1 z)| ≤ 1 :=
        abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      change dist (max (-1 : ℝ) (min 1 x)) (max (-1 : ℝ) (min 1 y)) ≤ 2
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hb x, hb y])
  let ℱ : Set (ℝ →ᵇ ℝ) := {g₀}
  have hg₀_ae : (g₀ : ℝ → ℝ) =ᵐ[P] id :=
    ae_rademacherMeasure (by simp [g₀]) (by simp [g₀])
  have hg₀_int : ∫ x, g₀ x ∂P = 0 := by
    rw [integral_congr_ae hg₀_ae]
    simp [P]
  have hX_meas (i : ℕ) : Measurable (X i) := measurable_pi_apply i
  have hX_ind : iIndepFun X μ := iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P)
  have hX_map (i : ℕ) : μ.map (X i) = P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i).map_eq
  have hX_ae (n : ℕ) : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range (n + 1), g₀ (X i ω) = ω i := by
    refine (ae_ball_iff (Finset.range (n + 1)).countable_toSet).mpr fun i _ ↦ ?_
    exact (ae_map_iff (hX_meas i).aemeasurable (measurableSet_eq_fun g₀.continuous.measurable
      measurable_id)).mp (hX_map i ▸ hg₀_ae)
  have hℱ_ent : HasPolyUniformLinfEntropy ℱ 1 0 1 := by
    refine ⟨?_, fun ε hε ↦ ?_⟩
    · rintro g rfl
      exact (norm_le zero_le_one).mpr fun x ↦
        abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · have hcov : Metric.coveringNumber (Real.toNNReal ε) ℱ ≤ 1 :=
        Metric.coveringNumber_le_one_of_ediam_le (by simp [ℱ])
      have hne : Metric.coveringNumber (Real.toNNReal ε) ℱ ≠ ⊤ :=
        ne_top_of_le_ne_top (by decide : (1 : ℕ∞) ≠ ⊤) hcov
      refine ⟨hne, ?_⟩
      have hnat : (Metric.coveringNumber (Real.toNNReal ε) ℱ).toNat ≤ 1 :=
        ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat hne] using hcov)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnat with h0 | h1
      · simp [h0]
      · simp [h1]
  have hDonsker : IsPDonsker P X μ ℱ :=
    isPDonsker_of_hasPolyUniformLinfEntropy hX_meas hX_ind hX_map
      (fun g _ ↦ g.continuous.measurable) hℱ_ent zero_le_one one_lt_two
  have hlower (n : ℕ) : 3 / 16 ≤ μ.real {ω |
      (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        sSup ((fun g : ℝ →ᵇ ℝ ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g (X i ω) - ∫ x, g x ∂P|) '' ℱ)} := by
    let S : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ i ∈ Finset.range (n + 1), ω i
    have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    set N : ℝ := ((n + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := by positivity
    have hrate : (1 / 2 : ℝ) * N ^ (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) * (√N)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le]
    let E : Set (ℕ → ℝ) := {ω | N / 4 ≤ S ω ^ 2}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hS_meas.pow_const 2)
    have h_ae_set : {ω | (1 / 2 : ℝ) * N ^ (-(1 / 2 : ℝ)) ≤
          sSup ((fun g : ℝ →ᵇ ℝ ↦
            |N⁻¹ * ∑ i ∈ Finset.range (n + 1), g (X i ω) - ∫ x, g x ∂P|) '' ℱ)} =ᵐ[μ] E := by
      filter_upwards [hX_ae n] with ω hω
      have hsum : ∑ i ∈ Finset.range (n + 1), g₀ (X i ω) = S ω :=
        Finset.sum_congr rfl fun i hi ↦ hω i hi
      simp only [ℱ, Set.image_singleton, csSup_singleton, hg₀_int, sub_zero, hsum,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le), hrate]
      have hiff : (1 / 2 : ℝ) * (√N)⁻¹ ≤ N⁻¹ * |S ω| ↔ √N / 2 ≤ |S ω| := by
        have hsqrt_pos : 0 < √N := Real.sqrt_pos.mpr hN_pos
        have hNinv : N⁻¹ * |S ω| = (|S ω| * (√N)⁻¹) * (√N)⁻¹ := by
          rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hN_pos.le, mul_comm]
        rw [hNinv, mul_le_mul_iff_left₀ (inv_pos.mpr hsqrt_pos), ← div_eq_mul_inv,
          le_div_iff₀ hsqrt_pos, div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv]
      rw [hiff, ← sq_le_sq₀ (by positivity) (abs_nonneg _), div_pow, Real.sq_sqrt hN_pos.le,
        sq_abs]
      norm_num [E, Set.mem_ofPred_eq]
    rw [measureReal_congr h_ae_set]
    have hS2_int : Integrable (fun ω ↦ S ω ^ 2) μ := integrable_rademacher_sum_pow (n + 1) 2
    have hS4_int : Integrable (fun ω ↦ S ω ^ 4) μ := integrable_rademacher_sum_pow (n + 1) 4
    have hpt : ∀ ω : ℕ → ℝ,
        S ω ^ 2 ≤ N / 4 + 2 * N * E.indicator 1 ω + S ω ^ 4 / (8 * N) := by
      intro ω
      by_cases hω : ω ∈ E
      · have hE1 : N / 4 ≤ S ω ^ 2 := hω
        rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        have hsq : 0 ≤ (4 * N - S ω ^ 2) ^ 2 := sq_nonneg _
        have h1 : S ω ^ 2 ≤ 2 * N + S ω ^ 4 / (8 * N) := by
          have hpos8 : (0 : ℝ) < 8 * N := by positivity
          rw [← mul_le_mul_iff_right₀ hpos8, mul_add, mul_div_cancel₀ _ hpos8.ne']
          nlinarith
        linarith
      · have hE0 : S ω ^ 2 < N / 4 := lt_of_not_ge hω
        rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
        have hpos4 : 0 ≤ S ω ^ 4 / (8 * N) := by positivity
        linarith
    have hE_ind_int : Integrable (E.indicator (1 : (ℕ → ℝ) → ℝ)) μ :=
      IntegrableOn.integrable_indicator (integrable_const (1 : ℝ)).integrableOn hE_meas
    have hint_rhs : Integrable (fun ω ↦ N / 4 + 2 * N * E.indicator 1 ω + S ω ^ 4 / (8 * N)) μ :=
      ((integrable_const _).add (hE_ind_int.const_mul (2 * N))).add (hS4_int.div_const _)
    have hint_le := integral_mono hS2_int hint_rhs hpt
    have hlhs : ∫ ω, S ω ^ 2 ∂μ = N := integral_rademacher_sum_sq_eq (n + 1)
    have hrhs_eq :
        ∫ ω, (N / 4 + 2 * N * E.indicator 1 ω + S ω ^ 4 / (8 * N)) ∂μ =
          N / 4 + 2 * N * μ.real E + (∫ ω, S ω ^ 4 ∂μ) / (8 * N) := by
      have hi_a : Integrable (fun ω ↦ N / 4 + 2 * N * E.indicator 1 ω) μ :=
        (integrable_const _).add (hE_ind_int.const_mul (2 * N))
      have hi_b : Integrable (fun ω ↦ S ω ^ 4 / (8 * N)) μ := hS4_int.div_const _
      rw [integral_add hi_a hi_b,
        integral_add (integrable_const (N / 4)) (hE_ind_int.const_mul (2 * N)),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_indicator_one hE_meas, integral_div]
    have h4_le : (∫ ω, S ω ^ 4 ∂μ) / (8 * N) ≤ 3 / 8 * N := by
      have h4 := integral_rademacher_sum_pow_four_le (n + 1)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hcomb : N ≤ (5 / 8) * N + 2 * N * μ.real E := by linarith
    have hmul : 2 * N * (3 / 16 : ℝ) ≤ 2 * N * μ.real E := by linarith
    exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * N)).mp hmul
  refine ⟨P, inferInstance, X, μ, inferInstance, ℱ, hDonsker, hlower, fun r hr hbig ↦ ?_⟩
  rw [isBigOInProbability_def] at hbig
  obtain ⟨M, hM_pos, hM⟩ := hbig (1 / 8) (by norm_num)
  have htend_mul : Tendsto (fun n ↦ M * (√((n + 1 : ℕ) : ℝ) * |r n|)) atTop (𝓝 0) := by
    simpa using hr.const_mul M
  obtain ⟨n, hn⟩ := (htend_mul.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hrate_lt : M * |r n| < (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsqrt_pos : (0 : ℝ) < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN_pos
    have h1 : M * |r n| < (1 / 2 : ℝ) * (√((n + 1 : ℕ) : ℝ))⁻¹ := by
      rw [lt_mul_inv_iff₀ hsqrt_pos]
      linarith
    have hrpow : (√((n + 1 : ℕ) : ℝ))⁻¹ = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le]
    rwa [← hrpow]
  have hsub : {ω : ℕ → ℝ | (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        sSup ((fun g : ℝ →ᵇ ℝ ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g (X i ω) - ∫ x, g x ∂P|) '' ℱ)} ⊆
      {ω : ℕ → ℝ | M * |r n| <
        |sSup ((fun g : ℝ →ᵇ ℝ ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g (X i ω) - ∫ x, g x ∂P|) '' ℱ)|} := by
    intro ω hω
    exact (hrate_lt.trans_le hω).trans_le (le_abs_self _)
  have hle_18 := (measureReal_mono hsub).trans (hM n)
  linarith [hlower n]

/-- Positive and negative separation witnesses on `unitInterval`:
- `unitIntervalLipschitzClass` satisfies `HasPolyUniformLinfEntropy` (`c = 1 < 2`) and
  `IsPDonsker`, whereas
- the class `{g : unitInterval →ᵇ ℝ | ∀ x, |g x| ≤ 1}` of all `[-1, 1]`-valued functions fails
  `TotallyBounded`, `IsPDonsker`, and `HasPolyUniformLinfEntropy`. -/
theorem exists_unitInterval_lipschitz_donsker_and_measurable_not_totallyBounded :
    (HasPolyUniformLinfEntropy unitIntervalLipschitzClass 1 24 1 ∧
      IsPDonsker (volume : Measure unitInterval) (fun i (ω : ℕ → unitInterval) ↦ ω i)
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
        unitIntervalLipschitzClass) ∧
    (let ℱ_bdd : Set (unitInterval →ᵇ ℝ) := {g : unitInterval →ᵇ ℝ | ∀ x, |g x| ≤ 1};
      ¬ TotallyBounded ℱ_bdd ∧
      ¬ IsPDonsker (volume : Measure unitInterval) (fun i (ω : ℕ → unitInterval) ↦ ω i)
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ℱ_bdd ∧
      ∀ M C c : ℝ, ¬ HasPolyUniformLinfEntropy ℱ_bdd M C c) := by
  refine ⟨⟨hasPolyUniformLinfEntropy_unitIntervalLipschitzClass,
    isPDonsker_unitIntervalLipschitzClass⟩, ?_⟩
  dsimp only
  let ℱ_bdd : Set (unitInterval →ᵇ ℝ) := {g : unitInterval →ᵇ ℝ | ∀ x, |g x| ≤ 1}
  have hnot_tb : ¬ TotallyBounded ℱ_bdd := by
    intro htb
    obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by norm_num)
    let c : ℕ → ℝ := fun k ↦ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹
    let r : ℕ → ℝ := fun k ↦ ((2 ^ (k + 2) : ℕ) : ℝ)⁻¹
    have hc_pos (k : ℕ) : 0 < c k := by positivity
    have hr_pos (k : ℕ) : 0 < r k := by positivity
    have hc_le1 (k : ℕ) : c k ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow (k + 1) 2 (by norm_num))
    let x_pt : ℕ → unitInterval := fun k ↦ ⟨c k, (hc_pos k).le, hc_le1 k⟩
    have hg_bdd (k : ℕ) (z : unitInterval) : |max 0 (1 - |(z : ℝ) - c k| / r k)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (1 - |(z : ℝ) - c k| / r k)],
        max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) (hr_pos k).le))⟩
    let g_seq : ℕ → unitInterval →ᵇ ℝ := fun k ↦
      BoundedContinuousFunction.mkOfBound
        ⟨fun x : unitInterval ↦ max 0 (1 - |(x : ℝ) - c k| / r k),
          continuous_const.max (continuous_const.sub
            (((continuous_subtype_val.sub continuous_const).abs).div_const (r k)))⟩
        2 fun x y ↦ by
          change dist (max 0 (1 - |(x : ℝ) - c k| / r k))
            (max 0 (1 - |(y : ℝ) - c k| / r k)) ≤ 2
          rw [Real.dist_eq]
          exact (abs_sub _ _).trans (by linarith [hg_bdd k x, hg_bdd k y])
    have hg_mem (k : ℕ) : g_seq k ∈ ℱ_bdd := fun x ↦ hg_bdd k x
    have hg_self (k : ℕ) : g_seq k (x_pt k) = 1 := by
      simp [g_seq, x_pt]
    have hg_zero_of_lt {j k : ℕ} (hjk : j < k) : g_seq j (x_pt k) = 0 := by
      simp only [g_seq, x_pt, BoundedContinuousFunction.mkOfBound_coe,
        ContinuousMap.coe_mk, max_eq_left_iff, sub_nonpos]
      have hck_lt : c k < c j := by
        dsimp only [c]
        exact inv_strictAnti₀ (by positivity)
          (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega : j + 1 < k + 1))
      rw [one_le_div (hr_pos j), abs_of_neg (sub_neg.mpr hck_lt)]
      have hpow1 : (2 ^ (k + 1) : ℝ) ≥ 2 ^ (j + 2) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : c k ≤ ((2 ^ (j + 2) : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : c j = 2 * r j := by
        dsimp [c, r]
        rw [pow_succ']
        push_cast
        ring
      have h3 : ((2 ^ (j + 2) : ℕ) : ℝ)⁻¹ = r j := rfl
      linarith
    have hsep {j k : ℕ} (hjk : j ≠ k) : 1 ≤ dist (g_seq j) (g_seq k) := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle :=
          BoundedContinuousFunction.dist_coe_le_dist (x_pt k) (f := g_seq j) (g := g_seq k)
        rw [Real.dist_eq, hg_zero_of_lt hlt, hg_self k, zero_sub, abs_neg, abs_one] at hle
        exact hle
      · have hle :=
          BoundedContinuousFunction.dist_coe_le_dist (x_pt j) (f := g_seq j) (g := g_seq k)
        rw [Real.dist_eq, hg_self j, hg_zero_of_lt hgt, sub_zero, abs_one] at hle
        exact hle
    have hcenter : ∀ k : ℕ, ∃ u ∈ hT_fin.toFinset, g_seq k ∈ Metric.ball u (1 / 2) := by
      intro k
      obtain ⟨u, huT, hgu⟩ := Set.mem_iUnion₂.mp (hT_cov (hg_mem k))
      exact ⟨u, hT_fin.mem_toFinset.mpr huT, hgu⟩
    choose u hu_mem hu_ball using hcenter
    obtain ⟨j, k, hjk, hu_eq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨u k, hu_mem k⟩ : hT_fin.toFinset))
    have hu_eq' : u j = u k := congrArg Subtype.val hu_eq
    have hdist_lt : dist (g_seq j) (g_seq k) < 1 := by
      calc dist (g_seq j) (g_seq k)
        _ ≤ dist (g_seq j) (u j) + dist (u k) (g_seq k) := by
            rw [hu_eq']
            exact dist_triangle (g_seq j) (u k) (g_seq k)
        _ < 1 / 2 + 1 / 2 :=
            add_lt_add (Metric.mem_ball.mp (hu_ball j)) (Metric.mem_ball'.mp (hu_ball k))
        _ = 1 := by norm_num
    exact (hsep hjk).not_gt hdist_lt
  exact ⟨hnot_tb, fun hd ↦ hnot_tb hd.totallyBounded, fun M C c he ↦ hnot_tb he.totallyBounded⟩

end UnitIntervalAndRademacherWitnesses

/-! ### 3. Product Permanence (`ℱ₁ * ℱ₂`) -/

section ProductPermanence

variable {α : Type*} [TopologicalSpace α]

/-- **Product Permanence for Polynomial Uniform $L^\infty$ Entropy**: if `ℱ₁, ℱ₂ : Set (α →ᵇ ℝ)`
satisfy `HasPolyUniformLinfEntropy ℱ₁ M₁ C₁ c₁` and `HasPolyUniformLinfEntropy ℱ₂ M₂ C₂ c₂` with
`0 ≤ c₁` and `0 ≤ c₂`, then the pointwise product class `ℱ₁ * ℱ₂` satisfies
`HasPolyUniformLinfEntropy (ℱ₁ * ℱ₂) M' C' (max c₁ c₂)` for explicit constants `M'` and `C'`. -/
theorem hasPolyUniformLinfEntropy_mul {ℱ₁ ℱ₂ : Set (α →ᵇ ℝ)}
    {M₁ C₁ c₁ M₂ C₂ c₂ : ℝ} (h₁ : HasPolyUniformLinfEntropy ℱ₁ M₁ C₁ c₁) (_hc₁ : 0 ≤ c₁)
    (h₂ : HasPolyUniformLinfEntropy ℱ₂ M₂ C₂ c₂) (_hc₂ : 0 ≤ c₂) :
    ∃ M' C' : ℝ, HasPolyUniformLinfEntropy (ℱ₁ * ℱ₂) M' C' (max c₁ c₂) := by
  classical
  let M₀ : ℝ := max M₁ 1
  let N₀ : ℝ := max M₂ 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right M₁ 1
  have hN₀_ge1 : 1 ≤ N₀ := le_max_right M₂ 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hN₀_pos : 0 < N₀ := by positivity
  let B_diam : ℝ := 2 * M₀ * N₀
  have hB_ge2 : 2 ≤ B_diam := by
    dsimp [B_diam]
    nlinarith
  let c' : ℝ := max c₁ c₂
  let C' : ℝ :=
    C₁ * (8 * N₀) ^ c₁ * B_diam ^ (c' - c₁) + C₂ * (4 * M₀) ^ c₂ * B_diam ^ (c' - c₂)
  refine ⟨M₀ * N₀, C', fun h hh ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨f, hf, g, hg, rfl⟩ := Set.mem_mul.mp hh
    have hf_le : ‖f‖ ≤ M₀ := (h₁.norm_le hf).trans (le_max_left M₁ 1)
    have hg_le : ‖g‖ ≤ N₀ := (h₂.norm_le hg).trans (le_max_left M₂ 1)
    exact (norm_mul_le f g).trans
      (mul_le_mul hf_le hg_le (norm_nonneg g) hM₀_pos.le)
  · rcases le_or_gt B_diam ε with hεB | hεB
    · have hed : ediam (ℱ₁ * ℱ₂) ≤ Real.toNNReal ε := by
        refine ediam_le_of_forall_dist_le fun u hu v hv ↦ ?_
        obtain ⟨f₁, hf₁, g₁, hg₁, rfl⟩ := Set.mem_mul.mp hu
        obtain ⟨f₂, hf₂, g₂, hg₂, rfl⟩ := Set.mem_mul.mp hv
        have hu_le : ‖f₁ * g₁‖ ≤ M₀ * N₀ := (norm_mul_le f₁ g₁).trans
          (mul_le_mul ((h₁.norm_le hf₁).trans (le_max_left _ _))
            ((h₂.norm_le hg₁).trans (le_max_left _ _)) (norm_nonneg _) hM₀_pos.le)
        have hv_le : ‖f₂ * g₂‖ ≤ M₀ * N₀ := (norm_mul_le f₂ g₂).trans
          (mul_le_mul ((h₁.norm_le hf₂).trans (le_max_left _ _))
            ((h₂.norm_le hg₂).trans (le_max_left _ _)) (norm_nonneg _) hM₀_pos.le)
        calc dist (f₁ * g₁) (f₂ * g₂)
          _ ≤ ‖f₁ * g₁‖ + ‖f₂ * g₂‖ := dist_le_norm_add_norm _ _
          _ ≤ M₀ * N₀ + M₀ * N₀ := add_le_add hu_le hv_le
          _ = B_diam := by dsimp [B_diam]; ring
          _ ≤ ε := hεB
      have hcov1 : Metric.coveringNumber (Real.toNNReal ε) (ℱ₁ * ℱ₂) ≤ 1 :=
        Metric.coveringNumber_le_one_of_ediam_le hed
      have hne : Metric.coveringNumber (Real.toNNReal ε) (ℱ₁ * ℱ₂) ≠ ⊤ :=
        ne_top_of_le_ne_top (by decide : (1 : ℕ∞) ≠ ⊤) hcov1
      refine ⟨hne, ?_⟩
      have hnat : (Metric.coveringNumber (Real.toNNReal ε) (ℱ₁ * ℱ₂)).toNat ≤ 1 :=
        ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat hne] using hcov1)
      have hlog0 :
          Real.log ((Metric.coveringNumber (Real.toNNReal ε) (ℱ₁ * ℱ₂)).toNat : ℝ) = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnat with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hlog0]
      have hC₁ := h₁.nonneg_C
      have hC₂ := h₂.nonneg_C
      positivity
    · rcases (ℱ₁ * ℱ₂).eq_empty_or_nonempty with hemp | ⟨_, ⟨f₀, hf₀, g₀, hg₀, rfl⟩⟩
      · simp only [hemp, Metric.coveringNumber_empty, ENat.toNat_zero, CharP.cast_eq_zero,
          Real.log_zero]
        have hC₁ := h₁.nonneg_C
        have hC₂ := h₂.nonneg_C
        refine ⟨by decide, by positivity⟩
      · let δ₁ : ℝ := ε / (8 * N₀)
        let δ₂ : ℝ := ε / (4 * M₀)
        have hδ₁_pos : 0 < δ₁ := by positivity
        have hδ₂_pos : 0 < δ₂ := by positivity
        obtain ⟨T₁, hT₁_ne, _, hT₁_card, hT₁_cov⟩ :=
          exists_finset_isCover_of_coveringNumber_lt_top ⟨f₀, hf₀⟩
            (lt_top_iff_ne_top.mpr (h₁.coveringNumber_ne_top hδ₁_pos))
        obtain ⟨T₂, hT₂_ne, _, hT₂_card, hT₂_cov⟩ :=
          exists_finset_isCover_of_coveringNumber_lt_top ⟨g₀, hg₀⟩
            (lt_top_iff_ne_top.mpr (h₂.coveringNumber_ne_top hδ₂_pos))
        let T_mul : Finset (α →ᵇ ℝ) := (T₁ ×ˢ T₂).image fun p ↦ p.1 * p.2
        have hT_cov : Metric.IsCover (Real.toNNReal (ε / 2)) (ℱ₁ * ℱ₂) (T_mul : Set (α →ᵇ ℝ)) := by
          rintro _ ⟨f, hf, g, hg, rfl⟩
          obtain ⟨u₁, hu₁, hfu₁⟩ := Set.mem_iUnion₂.mp (hT₁_cov hf)
          obtain ⟨u₂, hu₂, hgu₂⟩ := Set.mem_iUnion₂.mp (hT₂_cov hg)
          refine ⟨u₁ * u₂, Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, rfl⟩), ?_⟩
          change edist (f * g) (u₁ * u₂) ≤ Real.toNNReal (ε / 2)
          have hcoe : ((Real.toNNReal (ε / 2) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (half_pos hε).le]
          rw [edist_dist, hcoe]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.coe_toNNReal _ hδ₁_pos.le] at hfu₁
          rw [Real.coe_toNNReal _ hδ₂_pos.le] at hgu₂
          have hd₁ : dist f u₁ ≤ δ₁ := Metric.mem_closedBall.mp hfu₁
          have hd₂ : dist g u₂ ≤ δ₂ := Metric.mem_closedBall.mp hgu₂
          have hdecomp : f * g - u₁ * u₂ = f * (g - u₂) + (f - u₁) * u₂ := by
            ext x
            simp only [sub_apply, mul_apply, add_apply]
            ring
          have hu₂_le : ‖u₂‖ ≤ N₀ + δ₂ := by
            calc ‖u₂‖
              _ = ‖g + (u₂ - g)‖ := by ring_nf
              _ ≤ ‖g‖ + ‖u₂ - g‖ := norm_add_le g (u₂ - g)
              _ ≤ N₀ + δ₂ := add_le_add ((h₂.norm_le hg).trans (le_max_left _ _))
                  (by simpa [dist_eq_norm, norm_sub_rev] using hd₂)
          have hδ₂_le : δ₂ ≤ N₀ := by
            dsimp [δ₂, B_diam] at *
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          calc dist (f * g) (u₁ * u₂)
            _ = ‖f * g - u₁ * u₂‖ := dist_eq_norm _ _
            _ = ‖f * (g - u₂) + (f - u₁) * u₂‖ := by rw [hdecomp]
            _ ≤ ‖f * (g - u₂)‖ + ‖(f - u₁) * u₂‖ := norm_add_le _ _
            _ ≤ ‖f‖ * ‖g - u₂‖ + ‖f - u₁‖ * ‖u₂‖ :=
                add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
            _ ≤ M₀ * δ₂ + δ₁ * (2 * N₀) := by
                refine add_le_add
                  (mul_le_mul ((h₁.norm_le hf).trans (le_max_left _ _))
                    (by simpa [dist_eq_norm] using hd₂) (norm_nonneg _) hM₀_pos.le)
                  (mul_le_mul (by simpa [dist_eq_norm] using hd₁)
                    (by linarith) (norm_nonneg _) hδ₁_pos.le)
            _ = ε / 2 := by
                dsimp [δ₁, δ₂]
                field_simp [hM₀_pos.ne', hN₀_pos.ne']
                ring
        have h2mul : Real.toNNReal ε = 2 * Real.toNNReal (ε / 2) := by
          ext
          simp [Real.coe_toNNReal _ hε.le, Real.coe_toNNReal _ (half_pos hε).le]
          ring
        have hcov_le : Metric.coveringNumber (Real.toNNReal ε) (ℱ₁ * ℱ₂) ≤
            ((T₁.card * T₂.card : ℕ) : ℕ∞) := by
          rw [h2mul]
          calc Metric.coveringNumber (2 * Real.toNNReal (ε / 2)) (ℱ₁ * ℱ₂)
            _ ≤ Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) (ℱ₁ * ℱ₂) :=
                Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
            _ ≤ (T_mul : Set (α →ᵇ ℝ)).encard := hT_cov.externalCoveringNumber_le_encard
            _ = T_mul.card := Set.encard_coe_eq_coe_finsetCard T_mul
            _ ≤ (T₁ ×ˢ T₂).card := Nat.cast_le.mpr Finset.card_image_le
            _ = ((T₁.card * T₂.card : ℕ) : ℕ∞) := by
                rw [Finset.card_product]
        have hne : Metric.coveringNumber (Real.toNNReal ε) (ℱ₁ * ℱ₂) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov_le
        refine ⟨hne, ?_⟩
        set N := (Metric.coveringNumber (Real.toNNReal ε) (ℱ₁ * ℱ₂)).toNat
        have hN_le : N ≤ T₁.card * T₂.card :=
          ENat.toNat_le_of_le_natCast (by simpa [N, ENat.natCast_toNat hne] using hcov_le)
        have hT₁_pos : (0 : ℝ) < T₁.card := Nat.cast_pos.mpr hT₁_ne.card_pos
        have hT₂_pos : (0 : ℝ) < T₂.card := Nat.cast_pos.mpr hT₂_ne.card_pos
        have hlog_N : Real.log (N : ℝ) ≤ Real.log (T₁.card : ℝ) + Real.log (T₂.card : ℝ) := by
          rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
          · rw [hN0, Nat.cast_zero, Real.log_zero]
            exact add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
          · calc Real.log (N : ℝ)
              _ ≤ Real.log ((T₁.card * T₂.card : ℕ) : ℝ) :=
                  Real.log_le_log (by exact_mod_cast hN_pos) (by exact_mod_cast hN_le)
              _ = Real.log (T₁.card : ℝ) + Real.log (T₂.card : ℝ) := by
                  push_cast
                  exact Real.log_mul hT₁_pos.ne' hT₂_pos.ne'
        have hlog1 : Real.log (T₁.card : ℝ) ≤ C₁ * (8 * N₀) ^ c₁ * ε ^ (-c₁) := by
          have h := h₁.log_coveringNumber_le hδ₁_pos
          rw [← hT₁_card] at h
          have hrpow1 : δ₁ ^ (-c₁) = (8 * N₀) ^ c₁ * ε ^ (-c₁) := by
            dsimp [δ₁]
            rw [div_eq_mul_inv, Real.mul_rpow hε.le (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
          rw [hrpow1, ← mul_assoc] at h
          exact h
        have hlog2 : Real.log (T₂.card : ℝ) ≤ C₂ * (4 * M₀) ^ c₂ * ε ^ (-c₂) := by
          have h := h₂.log_coveringNumber_le hδ₂_pos
          rw [← hT₂_card] at h
          have hrpow2 : δ₂ ^ (-c₂) = (4 * M₀) ^ c₂ * ε ^ (-c₂) := by
            dsimp [δ₂]
            rw [div_eq_mul_inv, Real.mul_rpow hε.le (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
          rw [hrpow2, ← mul_assoc] at h
          exact h
        have hpow_le (ci : ℝ) (hci : ci ≤ c') :
            ε ^ (-ci) ≤ B_diam ^ (c' - ci) * ε ^ (-c') := by
          have hexp : ε ^ (-ci) = ε ^ (c' - ci) * ε ^ (-c') := by
            rw [← Real.rpow_add hε]
            ring_nf
          rw [hexp]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hε.le hεB.le (sub_nonneg.mpr hci)) (by positivity)
        have hC₁ := h₁.nonneg_C
        have hC₂ := h₂.nonneg_C
        calc Real.log (N : ℝ)
          _ ≤ Real.log (T₁.card : ℝ) + Real.log (T₂.card : ℝ) := hlog_N
          _ ≤ C₁ * (8 * N₀) ^ c₁ * ε ^ (-c₁) + C₂ * (4 * M₀) ^ c₂ * ε ^ (-c₂) :=
              add_le_add hlog1 hlog2
          _ ≤ C₁ * (8 * N₀) ^ c₁ * (B_diam ^ (c' - c₁) * ε ^ (-c')) +
                C₂ * (4 * M₀) ^ c₂ * (B_diam ^ (c' - c₂) * ε ^ (-c')) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (hpow_le c₁ (le_max_left c₁ c₂)) (by positivity))
                (mul_le_mul_of_nonneg_left (hpow_le c₂ (le_max_right c₁ c₂)) (by positivity))
          _ = C' * ε ^ (-c') := by
              dsimp [C']
              ring

/-- **Product Permanence for the $P$-Donsker Property**: if `ℱ₁, ℱ₂ : Set (α →ᵇ ℝ)` are
measurable function classes satisfying `HasPolyUniformLinfEntropy ℱ₁ M₁ C₁ c₁` and
`HasPolyUniformLinfEntropy ℱ₂ M₂ C₂ c₂` with `0 ≤ c₁ < 2` and `0 ≤ c₂ < 2`, then the pointwise
product class `ℱ₁ * ℱ₂` is also $P$-Donsker along any i.i.d. sequence `X` with marginal law `P`. -/
theorem isPDonsker_mul_of_hasPolyUniformLinfEntropy
    {Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_map : ∀ i, μ.map (X i) = P)
    {ℱ₁ ℱ₂ : Set (α →ᵇ ℝ)}
    (hℱ₁_meas : ∀ g ∈ ℱ₁, Measurable (g : α → ℝ))
    (hℱ₂_meas : ∀ g ∈ ℱ₂, Measurable (g : α → ℝ))
    {M₁ C₁ c₁ M₂ C₂ c₂ : ℝ} (h₁ : HasPolyUniformLinfEntropy ℱ₁ M₁ C₁ c₁)
    (hc₁0 : 0 ≤ c₁) (hc₁2 : c₁ < 2)
    (h₂ : HasPolyUniformLinfEntropy ℱ₂ M₂ C₂ c₂)
    (hc₂0 : 0 ≤ c₂) (hc₂2 : c₂ < 2) :
    IsPDonsker P X μ (ℱ₁ * ℱ₂) := by
  obtain ⟨M', C', hmul_ent⟩ := hasPolyUniformLinfEntropy_mul h₁ hc₁0 h₂ hc₂0
  have hmul_meas : ∀ h ∈ ℱ₁ * ℱ₂, Measurable (h : α → ℝ) := by
    rintro h hh
    obtain ⟨f, hf, g, hg, rfl⟩ := Set.mem_mul.mp hh
    exact (hℱ₁_meas f hf).mul (hℱ₂_meas g hg)
  exact isPDonsker_of_hasPolyUniformLinfEntropy hX_meas hX_ind hX_map hmul_meas hmul_ent
    (le_max_of_le_left hc₁0) (max_lt hc₁2 hc₂2)

end ProductPermanence

end ProbabilityTheory
