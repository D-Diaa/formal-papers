module

public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.Schilder.Dyadic
public import PaperLib.Probability.LargeDeviations.Schilder.FiniteDim
public import PaperLib.Probability.LargeDeviations.Schilder.RKHS
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import TauCeti.Probability.LargeDeviations.Basic
public import TauCeti.Probability.LargeDeviations.Contraction

import PaperLib.Probability.LargeDeviations.InverseContraction
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Fernique
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Schilder's Large Deviation Principle on Compact Intervals

This module proves Schilder's large deviation principle `ProbabilityTheory.schilder_hasLDP`
on `C(Icc a b, ℝ)` (`a < b`) for centered continuous Gaussian processes with continuous symmetric
positive-semidefinite covariance kernels `κ : ℝ → ℝ → ℝ`, together with the continuous
contraction principle `ProbabilityTheory.schilder_hasLDP_map`, logarithmic tail asymptotics
(`ProbabilityTheory.liminf_mul_log_prob_isOpen_of_hasLDP`,
`ProbabilityTheory.limsup_mul_log_prob_isClosed_of_hasLDP`,
`ProbabilityTheory.tendsto_mul_log_prob_of_inf_closure_eq_interior`,
`ProbabilityTheory.tendsto_real_mul_log_prob_of_inf_closure_eq_interior`), and non-vacuity and
sharpness witnesses on `[0, 1]`.

## Main declarations

- `ProbabilityTheory.schilder_hasLDP`, `ProbabilityTheory.schilder_hasLDP_map`.
- `ProbabilityTheory.liminf_mul_log_prob_isOpen_of_hasLDP`,
  `ProbabilityTheory.limsup_mul_log_prob_isClosed_of_hasLDP`,
  `ProbabilityTheory.tendsto_mul_log_prob_of_inf_closure_eq_interior`,
  `ProbabilityTheory.tendsto_real_mul_log_prob_of_inf_closure_eq_interior`.
- `ProbabilityTheory.schilder_hasLDP_linearGaussian_unitInterval`,
  `ProbabilityTheory.schilderRate_eq_top_of_kernel_diag_zero_of_apply_ne_zero`,
  `ProbabilityTheory.schilderRate_brownianNonneg_unitInterval_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology WithLp TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory ProbabilityTheory.Schilder
open scoped InnerProductSpace MatrixOrder Matrix

namespace ProbabilityTheory

private def dyadicGridNodeFinset (a b : ℝ) (m : ℕ) : Finset ℝ :=
  insert a (Finset.univ.image (dyadicGridNode a b m))

private lemma dyadicGridNode_mem_dyadicGridNodeFinset (a b : ℝ) (m : ℕ) (k : Fin (2 ^ m + 1)) :
    dyadicGridNode a b m k ∈ dyadicGridNodeFinset a b m :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))

private noncomputable def dyadicEvalCLM (a b : ℝ) (m : ℕ) :
    (dyadicGridNodeFinset a b m → ℝ) →L[ℝ] C(Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        if hab : a < b then
          ∑ k : Fin (2 ^ m + 1),
            x ⟨dyadicGridNode a b m k, dyadicGridNode_mem_dyadicGridNodeFinset a b m k⟩ •
              dyadicHatFun a b m k
        else if _ : a ≤ b then
          ContinuousMap.const (Icc a b) (x ⟨a, Finset.mem_insert_self a _⟩)
        else
          0
      map_add' := fun x y ↦ by
        split_ifs
        · simp [add_smul, Finset.sum_add_distrib]
        · ext; simp
        · simp
      map_smul' := fun r x ↦ by
        split_ifs
        · simp [Finset.smul_sum, smul_smul]
        · ext; simp
        · simp }
    1
    (fun x ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hab hab_le
      · refine (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun t ↦ ?_
        simp only [ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply, smul_eq_mul,
          Real.norm_eq_abs]
        calc |∑ k : Fin (2 ^ m + 1),
                x ⟨dyadicGridNode a b m k, dyadicGridNode_mem_dyadicGridNodeFinset a b m k⟩ *
                  dyadicHatFun a b m k t|
            ≤ ∑ k : Fin (2 ^ m + 1), ‖x‖ * dyadicHatFun a b m k t := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (dyadicHatFun_nonneg a b m k t)]
              exact mul_le_mul_of_nonneg_right
                (norm_le_pi_norm x
                  ⟨dyadicGridNode a b m k, dyadicGridNode_mem_dyadicGridNodeFinset a b m k⟩)
                (dyadicHatFun_nonneg a b m k t)
          _ = ‖x‖ * ∑ k : Fin (2 ^ m + 1), dyadicHatFun a b m k t := (Finset.mul_sum _ _ _).symm
          _ = ‖x‖ := by rw [sum_dyadicHatFun_eq_one hab m t, mul_one]
      · refine (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun _ ↦ ?_
        simpa using norm_le_pi_norm x ⟨a, Finset.mem_insert_self a _⟩
      · simp [norm_nonneg x])

private lemma isGaussian_and_centered_map_restrictToIcc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX : IsGaussianProcess X P) (hm : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (a b : ℝ) :
    IsGaussian (P.map (fun ω ↦ restrictToIcc a b (X · ω) (hX_cont ω))) ∧
      (P.map (fun ω ↦ restrictToIcc a b (X · ω) (hX_cont ω)))[id] = 0 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Φ : Ω → C(Icc a b, ℝ) := fun ω ↦ restrictToIcc a b (X · ω) (hX_cont ω)
  have hΦ_meas : Measurable Φ := measurable_restrictToIcc_process hX_meas hX_cont a b
  have hν_prob : IsProbabilityMeasure (P.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).2 hP
  have hgauss : IsGaussian (P.map Φ) := by
    refine isGaussian_of_map_eq_gaussianReal fun ℓ ↦ ?_
    let L : ℕ → StrongDual ℝ C(Icc a b, ℝ) := fun m ↦ ℓ.comp (dyadicPiecewiseLinear a b m)
    have hcomp_eval (m : ℕ) : (fun ω ↦ L m (Φ ω)) = (ℓ.comp (dyadicEvalCLM a b m)) ∘
        (fun ω ↦ (dyadicGridNodeFinset a b m).restrict (X · ω)) := by
      ext ω
      simp only [L, Function.comp_apply, ContinuousLinearMap.comp_apply]
      congr 1
      by_cases hab : a < b
      · rw [dyadicPiecewiseLinear_eq_hatSum hab m]
        change _ = dyadicEvalCLM a b m ((dyadicGridNodeFinset a b m).restrict (X · ω))
        dsimp only [dyadicEvalCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dite_eq_left hab]; rfl
      · by_cases hab_le : a ≤ b
        · rw [dyadicPiecewiseLinear_eq_const hab hab_le m]
          change _ = dyadicEvalCLM a b m ((dyadicGridNodeFinset a b m).restrict (X · ω))
          dsimp only [dyadicEvalCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dite_eq_right hab, dite_eq_left hab_le]; rfl
        · rw [dyadicPiecewiseLinear_eq_zero hab_le m]
          change _ = dyadicEvalCLM a b m ((dyadicGridNodeFinset a b m).restrict (X · ω))
          dsimp only [dyadicEvalCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dite_eq_right hab, dite_eq_right hab_le]
    have hL_gauss (m : ℕ) : HasGaussianLaw (fun ω ↦ L m (Φ ω)) P := by
      rw [hcomp_eval m]
      exact (hX.hasGaussianLaw (dyadicGridNodeFinset a b m)).map _
    have hL_mean (m : ℕ) : P[fun ω ↦ L m (Φ ω)] = 0 := by
      rw [hcomp_eval m]
      have hint_vec : Integrable (fun ω ↦ (dyadicGridNodeFinset a b m).restrict (X · ω)) P :=
        integrable_pi_iff.2 fun t ↦ (hX.hasGaussianLaw_eval t.1).integrable
      change (∫ ω, (ℓ.comp (dyadicEvalCLM a b m))
        ((dyadicGridNodeFinset a b m).restrict (X · ω)) ∂P) = 0
      rw [ContinuousLinearMap.integral_comp_comm (ℓ.comp (dyadicEvalCLM a b m)) hint_vec]
      have hzero_vec : (∫ ω, (dyadicGridNodeFinset a b m).restrict (X · ω) ∂P) = 0 := by
        ext t
        rw [eval_integral (integrable_pi_iff.1 hint_vec), Pi.zero_apply]
        exact hm t.1
      rw [hzero_vec, map_zero]
    let v : ℕ → ℝ≥0 := fun m ↦ Var[fun ω ↦ L m (Φ ω); P].toNNReal
    have hmap_eq (m : ℕ) : (P.map Φ).map (L m) = gaussianReal 0 (v m) := by
      rw [Measure.map_map (by fun_prop) hΦ_meas]
      change P.map (fun ω ↦ L m (Φ ω)) = gaussianReal 0 (v m)
      rw [(hL_gauss m).map_eq_gaussianReal, hL_mean m]
    have hchar_lim : ∀ u : ℝ,
        Tendsto (fun m : ℕ ↦ Complex.exp (-(v m : ℂ) * (u : ℂ) ^ 2 / 2)) atTop
          (𝓝 (charFun ((P.map Φ).map ℓ) u)) := fun u ↦ by
      have h1 (m : ℕ) : Complex.exp (-(v m : ℂ) * (u : ℂ) ^ 2 / 2) =
          ∫ f : C(Icc a b, ℝ), Complex.exp ((u : ℂ) * (L m f : ℂ) * Complex.I) ∂(P.map Φ) := by
        have hcf := charFun_gaussianReal (μ := 0) (v := v m) u
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub] at hcf
        have hneg_eq :
            -((v m : ℂ) * (u : ℂ) ^ 2 / 2) = -(v m : ℂ) * (u : ℂ) ^ 2 / 2 := by ring
        rw [hneg_eq] at hcf
        rw [← hcf, ← hmap_eq m, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      simp_rw [h1]
      rw [charFun_apply_real, integral_map ℓ.continuous.aemeasurable (by fun_prop)]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (by fun_prop : Measurable fun f ↦
          Complex.exp ((u : ℂ) * (L m f : ℂ) * Complex.I)).aestronglyMeasurable)
        (integrable_const (1 : ℝ)) (fun m ↦ Eventually.of_forall fun f ↦ ?_)
        (Eventually.of_forall fun f ↦ ?_)
      · have hreal : (u : ℂ) * (L m f : ℂ) * Complex.I = ((u * L m f : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hreal, Complex.norm_exp_ofReal_mul_I]
      · exact (by fun_prop : Continuous fun r : ℝ ↦
          Complex.exp ((u : ℂ) * (r : ℂ) * Complex.I)).tendsto (ℓ f) |>.comp
          (ℓ.continuous.tendsto f |>.comp (tendsto_dyadicPiecewiseLinear a b f))
    have hchar0 : charFun ((P.map Φ).map ℓ) 0 = 1 := by simp [charFun_zero]
    obtain ⟨u₀, hu₀_pos, hu₀_gt⟩ :
        ∃ u₀ : ℝ, 0 < u₀ ∧ 1 / 2 < ‖charFun ((P.map Φ).map ℓ) u₀‖ := by
      have hnhds : {u : ℝ | 1 / 2 < ‖charFun ((P.map Φ).map ℓ) u‖} ∈ 𝓝 (0 : ℝ) :=
        (continuous_norm.comp continuous_charFun).isOpen_preimage (Set.Ioi (1 / 2))
          isOpen_Ioi |>.mem_nhds (by simp [hchar0]; norm_num)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
      exact ⟨δ / 2, half_pos hδ, hball (by
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)⟩
    have hnorm_lim : Tendsto (fun m : ℕ ↦ Real.exp (-(v m : ℝ) * u₀ ^ 2 / 2)) atTop
        (𝓝 ‖charFun ((P.map Φ).map ℓ) u₀‖) := by
      refine ((continuous_norm.tendsto _).comp (hchar_lim u₀)).congr'
        (Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_apply]
      have harg : -(v m : ℂ) * (u₀ : ℂ) ^ 2 / 2 = ((-(v m : ℝ) * u₀ ^ 2 / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal]
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hnorm_lim.eventually (Ioi_mem_nhds hu₀_gt))
    let B : ℝ := max (2 * (-Real.log (1 / 2)) / u₀ ^ 2)
      ((Finset.range (M₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos M₀)⟩
        (fun m ↦ (v m : ℝ)))
    have hv_mem : ∀ m : ℕ, (v m : ℝ) ∈ Set.Icc 0 B := fun m ↦ by
      refine ⟨(v m).2, ?_⟩
      by_cases hm_lt : m < M₀ + 1
      · exact le_max_of_le_right (Finset.le_sup' (fun k ↦ (v k : ℝ))
          (Finset.mem_range.2 hm_lt))
      · have hexp : Real.log (1 / 2) < -(v m : ℝ) * u₀ ^ 2 / 2 :=
          Real.log_lt_iff_lt_exp (by norm_num) |>.2 (hM₀ m (by omega))
        have hle : (v m : ℝ) ≤ 2 * (-Real.log (1 / 2)) / u₀ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hu₀_pos)]; linarith
        exact le_max_of_le_left hle
    obtain ⟨v₀, hv₀_mem, ns, hns_mono, hv₀_lim⟩ := isCompact_Icc.tendsto_subseq hv_mem
    refine ⟨0, Real.toNNReal v₀, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
    rw [charFun_gaussianReal]
    have heq_c := tendsto_nhds_unique ((hchar_lim u).comp hns_mono.tendsto_atTop)
      ((by fun_prop : Continuous fun r : ℝ ↦
        Complex.exp (-(r : ℂ) * (u : ℂ) ^ 2 / 2)).tendsto v₀ |>.comp hv₀_lim)
    have hmul_div : -((v₀ : ℂ) * (u : ℂ) ^ 2 / 2) = -((v₀ : ℂ) * (u : ℂ) ^ 2) / 2 := by ring
    simpa [Real.coe_toNNReal v₀ hv₀_mem.1, ← hmul_div] using heq_c
  refine ⟨hgauss, ?_⟩
  ext t
  let ev : StrongDual ℝ C(Icc a b, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun f ↦ by simpa using f.norm_coe_le_norm t)
  simp only [id_eq, ContinuousMap.coe_zero, Pi.zero_apply]
  change ev (∫ x : C(Icc a b, ℝ), x ∂P.map Φ) = 0
  rw [← ContinuousLinearMap.integral_comp_comm ev IsGaussian.integrable_fun_id,
    integral_map hΦ_meas.aemeasurable ev.continuous.aestronglyMeasurable]
  simpa [ev, Φ] using hm t.1

private lemma ennreal_inv_two_lt_three_fourths : (2 : ℝ≥0∞)⁻¹ < 3 / 4 := by
  rw [← one_div]
  calc (1 : ℝ≥0∞) / 2
      = (1 * 2) / (2 * 2) := (ENNReal.mul_div_mul_right 1 2 (by norm_num) (by norm_num)).symm
    _ = 2 / 4 := by norm_num
    _ < 3 / 4 := ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)

private lemma ennreal_three_fourths_lt_one : (3 : ℝ≥0∞) / 4 < 1 := by
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num

private def ferniqueConst : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (Fernique.logRatio ((3 : ℝ≥0∞) / 4))) +
    ∑' n : ℕ, ENNReal.ofReal
      (Real.exp (-2⁻¹ * Real.log (((3 : ℝ≥0∞) / 4) / (1 - (3 : ℝ≥0∞) / 4)).toReal * 2 ^ n))

private lemma fernique_clm_tail {a b : ℝ} {ν : Measure C(Icc a b, ℝ)} [IsGaussian ν]
    (hν0 : ν[id] = 0) (T : C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ)) {r : ℝ} (hr : 0 < r)
    (hball : (3 : ℝ≥0∞) / 4 ≤ ν {f | ‖T f‖ ≤ r}) :
    0 < Fernique.logRatio ((3 : ℝ≥0∞) / 4) ∧ ferniqueConst < ∞ ∧
      ∀ {δ ε : ℝ}, 0 < δ → 0 < ε →
        ν {f | δ < √ε * ‖T f‖} ≤ ferniqueConst *
          ENNReal.ofReal
            (Real.exp (-(Fernique.logRatio ((3 : ℝ≥0∞) / 4) * δ ^ 2 / r ^ 2) / ε)) := by
  let κ₀ : ℝ := Fernique.logRatio ((3 : ℝ≥0∞) / 4)
  have hκ₀ : 0 < κ₀ :=
    Fernique.logRatio_pos ennreal_inv_two_lt_three_fourths ennreal_three_fourths_lt_one
  have hC₀ : ferniqueConst < ∞ := by
    refine ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, Summable.tsum_ofReal_lt_top ?_⟩
    have hlog3 : (((3 : ℝ≥0∞) / 4) / (1 - (3 : ℝ≥0∞) / 4)).toReal = 3 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le ennreal_three_fourths_lt_one.le
        ENNReal.one_ne_top]
      norm_num
    rw [hlog3]
    exact Real.summable_exp_nat_mul_of_ge
      (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)])
      fun i ↦ by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  refine ⟨hκ₀, hC₀, fun {δ ε} hδ hε ↦ ?_⟩
  have hνT0 : (ν.map T)[id] = 0 := by
    rw [integral_map T.continuous.measurable.aemeasurable
      IsGaussian.integrable_id.aestronglyMeasurable]
    change (∫ f, T f ∂ν) = 0
    rw [ContinuousLinearMap.integral_comp_comm T IsGaussian.integrable_fun_id]
    simp only [id_eq] at hν0
    rw [hν0, map_zero]
  have hball' : (3 : ℝ≥0∞) / 4 ≤ (ν.map T) {x | ‖x‖ ≤ r} := by
    rw [Measure.map_apply T.continuous.measurable
      (measurableSet_le continuous_norm.measurable measurable_const)]
    exact hball
  have hfern := lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self
    (IsGaussian.map_rotation_eq_self hνT0 (-(π / 4))) hball' ennreal_inv_two_lt_three_fourths
  let u : ℝ := (κ₀ * δ ^ 2 / r ^ 2) / ε
  have hmarkov : ENNReal.ofReal (Real.exp u) * (ν.map T) {x | δ < √ε * ‖x‖} ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (κ₀ * r⁻¹ ^ 2 * ‖x‖ ^ 2)) ∂(ν.map T) := by
    have hle : ∀ x ∈ {x : C(Icc a b, ℝ) | δ < √ε * ‖x‖},
        ENNReal.ofReal (Real.exp u) ≤ ENNReal.ofReal (Real.exp (κ₀ * r⁻¹ ^ 2 * ‖x‖ ^ 2)) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hsq : δ ^ 2 < ε * ‖x‖ ^ 2 := by
        have h1 : δ ^ 2 < (√ε * ‖x‖) ^ 2 := (sq_lt_sq₀ hδ.le (by positivity)).2 hx
        rwa [mul_pow, Real.sq_sqrt hε.le] at h1
      calc u = (κ₀ * r⁻¹ ^ 2) * (δ ^ 2 / ε) := by dsimp only [u]; ring
        _ ≤ (κ₀ * r⁻¹ ^ 2) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ((div_lt_iff₀' hε).2 hsq).le (by positivity)
    have hmeas : MeasurableSet {x : C(Icc a b, ℝ) | δ < √ε * ‖x‖} :=
      measurableSet_lt measurable_const (measurable_const.mul continuous_norm.measurable)
    calc ENNReal.ofReal (Real.exp u) * (ν.map T) {x | δ < √ε * ‖x‖}
        = ∫⁻ _x in {x | δ < √ε * ‖x‖}, ENNReal.ofReal (Real.exp u) ∂(ν.map T) :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in {x | δ < √ε * ‖x‖},
            ENNReal.ofReal (Real.exp (κ₀ * r⁻¹ ^ 2 * ‖x‖ ^ 2)) ∂(ν.map T) :=
            setLIntegral_mono' hmeas hle
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (κ₀ * r⁻¹ ^ 2 * ‖x‖ ^ 2)) ∂(ν.map T) :=
            setLIntegral_le_lintegral _ _
  have hmul_inv : ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (Real.exp u) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hpre : ν {f | δ < √ε * ‖T f‖} = (ν.map T) {x | δ < √ε * ‖x‖} :=
    (Measure.map_apply T.continuous.measurable
      (measurableSet_lt measurable_const (measurable_const.mul continuous_norm.measurable))).symm
  have hu_eq : -u = -(Fernique.logRatio ((3 : ℝ≥0∞) / 4) * δ ^ 2 / r ^ 2) / ε := by
    dsimp only [u, κ₀]; ring
  rw [hpre, ← hu_eq]
  calc (ν.map T) {x | δ < √ε * ‖x‖}
      = ENNReal.ofReal (Real.exp (-u)) *
          (ENNReal.ofReal (Real.exp u) * (ν.map T) {x | δ < √ε * ‖x‖}) := by
          rw [← mul_assoc, hmul_inv, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-u)) * ferniqueConst :=
          mul_le_mul_of_nonneg_left (hmarkov.trans hfern) zero_le
    _ = ferniqueConst * ENNReal.ofReal (Real.exp (-u)) := mul_comm _ _

private lemma eventually_measure_sub_dyadic_le {a b : ℝ} (ν : Measure C(Icc a b, ℝ))
    [IsProbabilityMeasure ν] {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop,
      (3 : ℝ≥0∞) / 4 ≤ ν {f | ‖(ContinuousLinearMap.id ℝ C(Icc a b, ℝ) -
        dyadicPiecewiseLinear a b m) f‖ ≤ r} := by
  let R : ℕ → C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
    fun m ↦ ContinuousLinearMap.id ℝ C(Icc a b, ℝ) - dyadicPiecewiseLinear a b m
  have htail_lim : Tendsto (fun m : ℕ ↦ ν {f | r < ‖R m f‖}) atTop (𝓝 0) := by
    have hind : ∀ m : ℕ, ν {f | r < ‖R m f‖} =
        ∫⁻ f, Set.indicator {f | r < ‖R m f‖} (fun _ ↦ (1 : ℝ≥0∞)) f ∂ν := fun m ↦ by
      rw [lintegral_indicator (measurableSet_lt measurable_const (by fun_prop)),
        setLIntegral_const, one_mul]
    simp_rw [hind]
    rw [← (lintegral_zero : (∫⁻ _f : C(Icc a b, ℝ), (0 : ℝ≥0∞) ∂ν) = 0)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
      (fun m ↦ Measurable.indicator (by fun_prop) (measurableSet_lt measurable_const (by fun_prop)))
      (fun _ ↦ Eventually.of_forall fun f ↦ Set.indicator_le' (fun _ _ ↦ le_rfl)
        (fun _ _ ↦ zero_le_one) f)
      (by simp) (Eventually.of_forall fun f ↦ ?_)
    have hRm : Tendsto (fun m ↦ ‖R m f‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun m ↦ f - dyadicPiecewiseLinear a b m f) atTop (𝓝 (f - f)) :=
        tendsto_const_nhds.sub (tendsto_dyadicPiecewiseLinear a b f)
      rw [sub_self] at hsub
      simpa [R] using hsub.norm
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hRm r hr
    refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
    have hle : ‖R m f‖ ≤ r := by
      have h1 : dist ‖R m f‖ 0 < r := hM m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.le
    exact Set.indicator_of_notMem (not_lt.2 hle) _
  filter_upwards [htail_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 4))] with m hm
  have hcompl : {f | ‖R m f‖ ≤ r} = {f | r < ‖R m f‖}ᶜ := by ext f; simp
  rw [hcompl, measure_compl (measurableSet_lt measurable_const (by fun_prop)) (measure_ne_top ν _),
    measure_univ]
  have h31 : ((3 : ℝ≥0∞) + 1) / 4 = 1 := by
    rw [show (3 : ℝ≥0∞) + 1 = 4 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]
  have h34_eq : (3 : ℝ≥0∞) / 4 = 1 - 1 / 4 :=
    (ENNReal.sub_eq_of_eq_add (by norm_num) (by rw [← ENNReal.add_div, h31])).symm
  exact h34_eq.symm ▸ tsub_le_tsub_left hm.le 1

private lemma isExpGoodApprox_dyadicPiecewiseLinear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX : IsGaussianProcess X P)
    (hm : ∀ t, ∫ ω, X t ω ∂P = 0) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (a b : ℝ) :
    IsExpGoodApprox (𝓝[>] (0 : ℝ)) Real.toNNReal (fun _ ↦ P)
      (fun ε ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω))
      (fun m ε ω ↦ dyadicPiecewiseLinear a b m (√ε • restrictToIcc a b (X · ω) (hX_cont ω))) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [isExpGoodApprox_iff_forall_lt]
  intro δ hδ z
  let Φ : Ω → C(Icc a b, ℝ) := fun ω ↦ restrictToIcc a b (X · ω) (hX_cont ω)
  have hΦ_meas : Measurable Φ := measurable_restrictToIcc_process hX_meas hX_cont a b
  let ν : Measure C(Icc a b, ℝ) := P.map Φ
  obtain ⟨hν_gauss, hν_zero⟩ := isGaussian_and_centered_map_restrictToIcc hX_meas hX hm hX_cont a b
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).2 hP
  let κ₀ : ℝ := Fernique.logRatio ((3 : ℝ≥0∞) / 4)
  have hκ₀ : 0 < κ₀ :=
    Fernique.logRatio_pos ennreal_inv_two_lt_three_fourths ennreal_three_fourths_lt_one
  let r : ℝ := δ * √(κ₀ / (max (-z) 0 + 1))
  have hr : 0 < r := mul_pos hδ (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [eventually_measure_sub_dyadic_le ν hr] with m hm_ball
  let R : C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
    ContinuousLinearMap.id ℝ C(Icc a b, ℝ) - dyadicPiecewiseLinear a b m
  obtain ⟨_, hC₀_top, htail⟩ := fernique_clm_tail hν_zero R hr hm_ball
  have hC₀_pos : 0 < ferniqueConst.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) le_self_add).ne'
      hC₀_top.ne
  let c : ℝ := -(κ₀ * δ ^ 2 / r ^ 2)
  have hc_lt : c < z := by
    have hreq : r ^ 2 = δ ^ 2 * (κ₀ / (max (-z) 0 + 1)) := by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hceq : c = -(max (-z) 0 + 1) := by
      dsimp only [c]; rw [hreq]; have hδ_ne : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'
      have hκ_ne : κ₀ ≠ 0 := hκ₀.ne'; field_simp
    rw [hceq]; linarith [le_max_left (-z) 0]
  have hlim_box := tendsto_mul_log_gaussianBox 0 hC₀_pos c
  have hsup_le : limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
      ENNReal.log (P {ω | δ < dist (√ε • Φ ω) (dyadicPiecewiseLinear a b m (√ε • Φ ω))}))
      (𝓝[>] 0) ≤ (c : EReal) := by
    refine le_of_le_of_eq (limsup_le_limsup ?_) hlim_box.limsup_eq
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (EReal.coe_nonneg.2 (Real.toNNReal ε).2)
    have hdist_eq : {ω | δ < dist (√ε • Φ ω) (dyadicPiecewiseLinear a b m (√ε • Φ ω))} =
        Φ ⁻¹' {f : C(Icc a b, ℝ) | δ < √ε * ‖R f‖} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, dist_eq_norm, R, sub_apply,
        ContinuousLinearMap.id_apply]
      rw [(dyadicPiecewiseLinear a b m).map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg ε)]
    rw [hdist_eq]
    have hmap_f : P (Φ ⁻¹' {f : C(Icc a b, ℝ) | δ < √ε * ‖R f‖}) =
        ν {f : C(Icc a b, ℝ) | δ < √ε * ‖R f‖} := by
      symm
      exact Measure.map_apply hΦ_meas
        (measurableSet_lt measurable_const (measurable_const.mul R.continuous.measurable.norm))
    rw [hmap_f]
    refine (htail hδ hε).trans ?_
    rw [← ENNReal.ofReal_toReal hC₀_top.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    simp [c, κ₀]
  exact hsup_le.trans_lt (EReal.coe_lt_coe_iff.2 hc_lt)

private lemma isExponentiallyTight_smul_restrictToIcc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX : IsGaussianProcess X P) (hm : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (a b : ℝ) :
    IsExponentiallyTight (𝓝[>] (0 : ℝ)) Real.toNNReal
      (fun ε : ℝ ↦ P.map (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω))) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Φ : Ω → C(Icc a b, ℝ) := fun ω ↦ restrictToIcc a b (X · ω) (hX_cont ω)
  have hΦ_meas : Measurable Φ := measurable_restrictToIcc_process hX_meas hX_cont a b
  let ν : Measure C(Icc a b, ℝ) := P.map Φ
  obtain ⟨hν_gauss, hν_zero⟩ := isGaussian_and_centered_map_restrictToIcc hX_meas hX hm hX_cont a b
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).2 hP
  let κ₀ : ℝ := Fernique.logRatio ((3 : ℝ≥0∞) / 4)
  have hκ₀ : 0 < κ₀ :=
    Fernique.logRatio_pos ennreal_inv_two_lt_three_fourths ennreal_three_fourths_lt_one
  have hball_ex : ∃ a₀ : ℝ, 0 < a₀ ∧ (3 : ℝ≥0∞) / 4 ≤ ν {f : C(Icc a b, ℝ) | ‖f‖ ≤ a₀} := by
    have hunion : (⋃ n : ℕ, {f : C(Icc a b, ℝ) | ‖f‖ ≤ (n : ℝ) + 1}) = Set.univ := by
      ext f; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt ‖f‖; exact ⟨n, by linarith⟩
    have hmono : Monotone (fun n : ℕ ↦ {f : C(Icc a b, ℝ) | ‖f‖ ≤ (n : ℝ) + 1}) :=
      fun m n hmn f (hf : ‖f‖ ≤ (m : ℝ) + 1) ↦ hf.trans (by gcongr)
    have hlim1 : Tendsto (fun n : ℕ ↦ ν {f : C(Icc a b, ℝ) | ‖f‖ ≤ (n : ℝ) + 1}) atTop (𝓝 1) := by
      have h1 := tendsto_measure_iUnion_atTop (μ := ν) hmono
      rwa [hunion, measure_univ] at h1
    obtain ⟨n₀, hn₀⟩ := (hlim1.eventually (Ici_mem_nhds ennreal_three_fourths_lt_one)).exists
    exact ⟨(n₀ : ℝ) + 1, by positivity, hn₀⟩
  obtain ⟨a₀, ha₀, ha₀_ball⟩ := hball_ex
  rw [isExponentiallyTight_def]
  intro M
  let B : ℝ := a₀ * √(((M : ℝ) + 2) / κ₀)
  have hB : 0 < B := mul_pos ha₀ (Real.sqrt_pos.mpr (by positivity))
  let R : ℕ → C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
    fun m ↦ ContinuousLinearMap.id ℝ C(Icc a b, ℝ) - dyadicPiecewiseLinear a b m
  have hchoose : ∀ k : ℕ, ∃ m : ℕ, (3 : ℝ≥0∞) / 4 ≤ ν {f | ‖R m f‖ ≤
      (1 / ((k : ℝ) + 1)) * √(κ₀ / (((M : ℝ) + 2) * ((k : ℝ) + 1)))} := fun k ↦
    (eventually_measure_sub_dyadic_le ν (by positivity)).exists
  choose m hm_ball using hchoose
  let K : Set C(Icc a b, ℝ) :=
    {g : C(Icc a b, ℝ) | ‖g‖ ≤ B ∧ ∀ k : ℕ, ‖R (m k) g‖ ≤ 1 / ((k : ℝ) + 1)}
  have hK_closed : IsClosed K := by
    dsimp only [K]
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_Iic.preimage continuous_norm)
      (isClosed_iInter fun k ↦ isClosed_Iic.preimage (continuous_norm.comp (R (m k)).continuous))
  have hK_compact : IsCompact K := by
    let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc a b) ℝ
    rw [← e.toHomeomorph.isCompact_image]
    refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-B) B) isCompact_Icc (e '' K)
      (e.toHomeomorph.isClosed_image.2 hK_closed) ?_ ?_
    · rintro _ t ⟨g, hg, rfl⟩
      have hgt : |g t| ≤ B := by simpa [Real.norm_eq_abs] using (g.norm_coe_le_norm t).trans hg.1
      exact Set.mem_Icc.2 (abs_le.1 hgt)
    · intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
      have hk' : 1 / ((k : ℝ) + 1) < ε / 3 := by simpa [Nat.cast_add, Nat.cast_one] using hk
      by_cases hab : a < b
      · let N : ℕ := 2 ^ m k + 1
        have hunif : ∀ j : Fin (2 ^ m k + 1), ∃ δ > 0, ∀ s t : Icc a b,
            dist s t < δ → |dyadicHatFun a b (m k) j s - dyadicHatFun a b (m k) j t| <
              ε / (3 * (B + 1) * (N : ℝ)) := fun j ↦ by
          have hu :=
            CompactSpace.uniformContinuous_of_continuous (dyadicHatFun a b (m k) j).continuous
          simpa [Real.dist_eq] using Metric.uniformContinuous_iff.1 hu
            (ε / (3 * (B + 1) * (N : ℝ))) (by positivity)
        choose δ hδ_pos hδ_bd using hunif
        let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
        have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hδ_pos j
        refine ⟨δ₀, hδ₀, fun s hst f ↦ ?_⟩
        obtain ⟨g, hg, hgf⟩ := f.2
        have hPm_diff : |dyadicPiecewiseLinear a b (m k) g s -
            dyadicPiecewiseLinear a b (m k) g x₀| ≤ ε / 3 := by
          rw [dyadicPiecewiseLinear_eq_hatSum hab (m k) g]
          simp only [ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply, smul_eq_mul,
            ← Finset.sum_sub_distrib, ← mul_sub]
          calc |∑ j : Fin (2 ^ m k + 1),
                  g (dyadicGridNodeIcc hab.le (m k) j) *
                    (dyadicHatFun a b (m k) j s - dyadicHatFun a b (m k) j x₀)|
              ≤ ∑ _j : Fin (2 ^ m k + 1), B * (ε / (3 * (B + 1) * (N : ℝ))) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                  rw [abs_mul]
                  have hgj : |g (dyadicGridNodeIcc hab.le (m k) j)| ≤ B := by
                    simpa [Real.norm_eq_abs] using
                      (g.norm_coe_le_norm (dyadicGridNodeIcc hab.le (m k) j)).trans hg.1
                  exact mul_le_mul hgj
                    (hδ_bd j s x₀ (hst.trans_le (Finset.inf'_le _ (Finset.mem_univ j)))).le
                    (abs_nonneg _) hB.le
            _ = (N : ℝ) * (B * (ε / (3 * (B + 1) * (N : ℝ)))) := by simp [N]
            _ ≤ ε / 3 := by
                  have hN_ne : (N : ℝ) ≠ 0 := by positivity
                  calc (N : ℝ) * (B * (ε / (3 * (B + 1) * (N : ℝ))))
                      = (B / (B + 1)) * (ε / 3) := by field_simp
                    _ ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right
                        (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity)
                    _ = ε / 3 := one_mul _
        have hs_err : |g s - dyadicPiecewiseLinear a b (m k) g s| ≤ 1 / ((k : ℝ) + 1) := by
          simpa [R, Real.norm_eq_abs] using ((R (m k) g).norm_coe_le_norm s).trans (hg.2 k)
        have hx₀_err : |dyadicPiecewiseLinear a b (m k) g x₀ - g x₀| ≤ 1 / ((k : ℝ) + 1) := by
          rw [abs_sub_comm]
          simpa [R, Real.norm_eq_abs] using ((R (m k) g).norm_coe_le_norm x₀).trans (hg.2 k)
        have hcoe_dist : dist (f.1 x₀) (f.1 s) = |g x₀ - g s| := by
          rw [← hgf]; rfl
        rw [hcoe_dist, abs_sub_comm]
        linarith [abs_sub_le (g s) (dyadicPiecewiseLinear a b (m k) g s) (g x₀),
          abs_sub_le (dyadicPiecewiseLinear a b (m k) g s)
            (dyadicPiecewiseLinear a b (m k) g x₀) (g x₀)]
      · refine ⟨1, zero_lt_one, fun s _ f ↦ ?_⟩
        by_cases hab_le : a ≤ b
        · have ha_eq_b : a = b := le_antisymm hab_le (not_lt.1 hab)
          subst ha_eq_b
          have hsx : s = x₀ := Subtype.ext (le_antisymm (s.2.2.trans x₀.2.1) (x₀.2.2.trans s.2.1))
          subst hsx; simpa using hε
        · exact absurd s.2.1 (fun hs1 ↦ hab_le (hs1.trans s.2.2))
  refine ⟨K, hK_compact, ?_⟩
  obtain ⟨_, hC₀_top, htail_id⟩ :=
    fernique_clm_tail hν_zero (ContinuousLinearMap.id ℝ C(Icc a b, ℝ)) ha₀ ha₀_ball
  have hC₀_pos : 0 < ferniqueConst.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) le_self_add).ne'
      hC₀_top.ne
  let S₀ : ℝ≥0∞ := 1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (-2 * (n : ℝ)))
  have hS₀_top : S₀ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    Summable.tsum_ofReal_lt_top (Real.summable_exp_nat_mul_of_ge (by norm_num) fun _ ↦ le_rfl)⟩
  have hCS_pos : 0 < (ferniqueConst * S₀).toReal := by
    rw [ENNReal.toReal_mul]
    exact mul_pos hC₀_pos (ENNReal.toReal_pos
      (lt_of_lt_of_le zero_lt_one le_self_add).ne' hS₀_top.ne)
  have hlim_box := tendsto_mul_log_gaussianBox 0 hCS_pos (-((M : ℝ) + 2))
  have hsup_le : limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
      ENNReal.log ((P.map (fun ω ↦ √ε • Φ ω)) Kᶜ)) (𝓝[>] 0) ≤ (-((M : ℝ) + 2) : EReal) := by
    refine le_of_le_of_eq (limsup_le_limsup ?_) hlim_box.limsup_eq
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε ⟨hε, hε1⟩
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (EReal.coe_nonneg.2 (Real.toNNReal ε).2)
    have hsmul_meas : Measurable (fun f : C(Icc a b, ℝ) ↦ √ε • f) :=
      (continuous_const_smul (√ε)).measurable
    have hmap_eq : (P.map (fun ω ↦ √ε • Φ ω)) Kᶜ = ν {f : C(Icc a b, ℝ) | √ε • f ∉ K} := by
      dsimp only [ν]
      have hcomp_s : (fun ω ↦ √ε • Φ ω) = (fun f : C(Icc a b, ℝ) ↦ √ε • f) ∘ Φ := rfl
      rw [hcomp_s, ← Measure.map_map hsmul_meas hΦ_meas,
        Measure.map_apply hsmul_meas hK_closed.isOpen_compl.measurableSet]
      rfl
    rw [hmap_eq]
    have hsub : {f : C(Icc a b, ℝ) | √ε • f ∉ K} ⊆
        {f : C(Icc a b, ℝ) | B < √ε * ‖f‖} ∪
          ⋃ k : ℕ, {f : C(Icc a b, ℝ) | 1 / ((k : ℝ) + 1) < √ε * ‖R (m k) f‖} := by
      intro f hf
      simp only [K, mem_ofPred_eq, not_and, not_forall, not_le] at hf
      by_cases hnorm : B < √ε * ‖f‖
      · exact Or.inl hnorm
      · obtain ⟨k, hk⟩ := hf (by
          simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ε)] using hnorm)
        exact Or.inr (mem_iUnion.2 ⟨k, by
          simpa [(R (m k)).map_smul, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg ε)] using hk⟩)
    have hterm0 : ν {f : C(Icc a b, ℝ) | B < √ε * ‖f‖} ≤
        ferniqueConst * ENNReal.ofReal (Real.exp (-((M : ℝ) + 2) / ε)) := by
      refine (htail_id hB hε).trans_eq ?_
      congr 2
      have hBsq : B ^ 2 = a₀ ^ 2 * (((M : ℝ) + 2) / κ₀) := by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hBsq]
      have ha₀_ne : a₀ ^ 2 ≠ 0 := (sq_pos_of_pos ha₀).ne'
      have hκ_ne : Fernique.logRatio ((3 : ℝ≥0∞) / 4) ≠ 0 := hκ₀.ne'
      dsimp only [κ₀]; field_simp
    have htermk (k : ℕ) : ν {f : C(Icc a b, ℝ) | 1 / ((k : ℝ) + 1) < √ε * ‖R (m k) f‖} ≤
        ferniqueConst * ENNReal.ofReal (Real.exp (-((M : ℝ) + 2) / ε)) *
          ENNReal.ofReal (Real.exp (-2 * (k : ℝ))) := by
      let r_k : ℝ := (1 / ((k : ℝ) + 1)) * √(κ₀ / (((M : ℝ) + 2) * ((k : ℝ) + 1)))
      obtain ⟨_, _, htail_k⟩ := fernique_clm_tail hν_zero (R (m k)) (by positivity) (hm_ball k)
      refine (htail_k (by positivity) hε).trans ?_
      have hexp_eq : Fernique.logRatio ((3 : ℝ≥0∞) / 4) * (1 / ((k : ℝ) + 1)) ^ 2 / r_k ^ 2 =
          ((M : ℝ) + 2) * ((k : ℝ) + 1) := by
        dsimp only [r_k, κ₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        have hM_ne : (M : ℝ) + 2 ≠ 0 := by positivity
        have hκ_ne : Fernique.logRatio ((3 : ℝ≥0∞) / 4) ≠ 0 := hκ₀.ne'
        field_simp
      rw [hexp_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hdiv_ge : (k : ℝ) ≤ (k : ℝ) / ε := le_div_self (Nat.cast_nonneg k) hε hε1.le
      have hM0 : (0 : ℝ) ≤ M := M.2
      have hM2 : (2 : ℝ) ≤ (M : ℝ) + 2 := by linarith
      have hprod_ge : 2 * (k : ℝ) ≤ ((M : ℝ) + 2) * ((k : ℝ) / ε) :=
        mul_le_mul hM2 hdiv_ge (Nat.cast_nonneg k) (by positivity)
      calc -(((M : ℝ) + 2) * ((k : ℝ) + 1)) / ε
          = -((M : ℝ) + 2) / ε - ((M : ℝ) + 2) * ((k : ℝ) / ε) := by ring
        _ ≤ -((M : ℝ) + 2) / ε + -2 * (k : ℝ) := by linarith
    have hunion_le : ν {f : C(Icc a b, ℝ) | B < √ε * ‖f‖} +
        ν (⋃ k : ℕ, {f : C(Icc a b, ℝ) | 1 / ((k : ℝ) + 1) < √ε * ‖R (m k) f‖}) ≤
        ν {f : C(Icc a b, ℝ) | B < √ε * ‖f‖} +
          ∑' k : ℕ, ν {f : C(Icc a b, ℝ) | 1 / ((k : ℝ) + 1) < √ε * ‖R (m k) f‖} :=
      add_le_add le_rfl (measure_iUnion_le _)
    let T₀ : ℝ≥0∞ := ferniqueConst * ENNReal.ofReal (Real.exp (-((M : ℝ) + 2) / ε))
    calc ν {f : C(Icc a b, ℝ) | √ε • f ∉ K}
        ≤ ν {f : C(Icc a b, ℝ) | B < √ε * ‖f‖} +
            ∑' k : ℕ, ν {f : C(Icc a b, ℝ) | 1 / ((k : ℝ) + 1) < √ε * ‖R (m k) f‖} :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans hunion_le)
      _ ≤ T₀ + ∑' k : ℕ, T₀ * ENNReal.ofReal (Real.exp (-2 * (k : ℝ))) :=
            add_le_add hterm0 (tsum_le_tsum htermk)
      _ = T₀ * 1 + T₀ * ∑' k : ℕ, ENNReal.ofReal (Real.exp (-2 * (k : ℝ))) := by
            rw [mul_one, ENNReal.tsum_mul_left]
      _ = (ferniqueConst * S₀) * ENNReal.ofReal (Real.exp (-((M : ℝ) + 2) / ε)) := by
            rw [← mul_add]; dsimp only [T₀, S₀]; ring
      _ = ENNReal.ofReal ((ferniqueConst * S₀).toReal * ((√(2 * π * ε))⁻¹) ^ 0 *
            Real.exp (-((M : ℝ) + 2) / ε)) := by
            rw [pow_zero, mul_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC₀_top.ne hS₀_top.ne)]
  have hM0 : (0 : ℝ) ≤ M := M.2
  have hlt_ereal : (((-((M : ℝ) + 2) : ℝ) : EReal)) < (((-(M : ℝ) : ℝ) : EReal)) :=
    EReal.coe_lt_coe_iff.2 (by linarith)
  rw [EReal.coe_neg ((M : ℝ) + 2), EReal.coe_neg (M : ℝ)] at hlt_ereal
  exact hsup_le.trans_lt hlt_ereal

private noncomputable def dyadicCovMatrix (κ : ℝ → ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    Matrix (Fin (2 ^ m + 1)) (Fin (2 ^ m + 1)) ℝ :=
  Matrix.of fun j k ↦ κ (dyadicGridNode a b m j) (dyadicGridNode a b m k)

private lemma posSemidef_dyadicCovMatrix {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (a b : ℝ) (m : ℕ) : (dyadicCovMatrix κ a b m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext j k
    simp [dyadicCovMatrix, hκ.symm]
  · have hpsd := ((isCovarianceKernel_iff.1 (hκ.comp (dyadicGridNode a b m)))
      Finset.univ).dotProduct_mulVec_nonneg
      (fun i : ↥(Finset.univ : Finset (Fin (2 ^ m + 1))) ↦ x i.1)
    simpa [dotProduct, Matrix.mulVec, dyadicCovMatrix, Finset.sum_coe_sort] using hpsd

private noncomputable def dyadicHatComb {a b : ℝ} (hab : a < b) (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 ^ m + 1)) →L[ℝ] C(Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∑ k : Fin (2 ^ m + 1), v k • dyadicHatFun a b m k
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp [Finset.smul_sum, smul_smul] }
    (2 ^ m + 1 : ℝ)
    (fun v ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_sum, ContinuousMap.smul_apply,
        Finset.sum_apply, smul_eq_mul, Real.norm_eq_abs]
      calc |∑ k : Fin (2 ^ m + 1), v k * dyadicHatFun a b m k t|
          ≤ ∑ _k : Fin (2 ^ m + 1), ‖v‖ * 1 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg (dyadicHatFun_nonneg a b m k t)]
              exact mul_le_mul (PiLp.norm_apply_le v k) (dyadicHatFun_le_one hab m k t)
                (dyadicHatFun_nonneg a b m k t) (norm_nonneg v)
        _ = (2 ^ m + 1 : ℝ) * ‖v‖ := by simp)

private noncomputable def dyadicApproxCLM {κ : ℝ → ℝ → ℝ} (_hκ : IsCovarianceKernel κ)
    {a b : ℝ} (hab : a < b) (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 ^ m + 1)) →L[ℝ] C(Icc a b, ℝ) :=
  (dyadicHatComb hab m).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (dyadicCovMatrix κ a b m)))

private lemma hasLDP_dyadicPiecewiseLinear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ) {a b : ℝ} (hab : a < b) {X : ℝ → Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hX : IsGaussianProcess X P)
    (hm : ∀ t, ∫ ω, X t ω ∂P = 0) (hcov : ∀ s t, cov[X s, X t; P] = κ s t)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (m : ℕ) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal
      (fun ε : ℝ ↦ P.map (fun ω ↦
        dyadicPiecewiseLinear a b m (√ε • restrictToIcc a b (X · ω) (hX_cont ω))))
      (contractedRate (dyadicApproxCLM hκ hab m) (stdGaussianRate (2 ^ m + 1))) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let d : ℕ := 2 ^ m + 1
  let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  let ξ : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ eLp (fun k : Fin d ↦ X (dyadicGridNode a b m k) ω)
  have hξ_meas : Measurable ξ :=
    eLp.continuous.measurable.comp (measurable_pi_iff.2 fun k ↦ hX_meas (dyadicGridNode a b m k))
  have hξ_law : P.map ξ = multivariateGaussian 0 (dyadicCovMatrix κ a b m) := by
    let restrictVec : (dyadicGridNodeFinset a b m → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun x k ↦
          x ⟨dyadicGridNode a b m k, dyadicGridNode_mem_dyadicGridNodeFinset a b m k⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcomp_I : ξ = (eLp.toContinuousLinearMap.comp
        (restrictVec.mkContinuous 1 (fun x ↦ by
          rw [one_mul]
          refine pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.2 fun k ↦ ?_
          exact norm_le_pi_norm x
            ⟨dyadicGridNode a b m k, dyadicGridNode_mem_dyadicGridNodeFinset a b m k⟩))) ∘
        (fun ω ↦ (dyadicGridNodeFinset a b m).restrict (X · ω)) := rfl
    have hξ_gauss : IsGaussian (P.map ξ) := by
      rw [hcomp_I]
      exact ((hX.hasGaussianLaw (dyadicGridNodeFinset a b m)).map _).isGaussian_map
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [integral_map hξ_meas.aemeasurable (by fun_prop), integral_id_multivariateGaussian]
      dsimp only [ξ]
      rw [ContinuousLinearEquiv.integral_comp_comm]
      have hint_d : Integrable (fun ω (k : Fin d) ↦ X (dyadicGridNode a b m k) ω) P :=
        integrable_pi_iff.2 fun j ↦ (hX.hasGaussianLaw_eval (dyadicGridNode a b m j)).integrable
      have hzero_vec : (∫ ω, (fun k : Fin d ↦ X (dyadicGridNode a b m k) ω) ∂P) = 0 := by
        ext k
        rw [eval_integral (integrable_pi_iff.1 hint_d), Pi.zero_apply]
        exact hm (dyadicGridNode a b m k)
      rw [hzero_vec, map_zero]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        fun i j ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian (posSemidef_dyadicCovMatrix hκ a b m),
        covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop)) hξ_meas.aemeasurable]
      have hproj (k : Fin d) :
          (fun u : EuclideanSpace ℝ (Fin d) ↦
            ⟪(EuclideanSpace.basisFun (Fin d) ℝ).toBasis k, u⟫_ℝ) ∘
            ξ = X (dyadicGridNode a b m k) := by
        ext ω; simp [ξ, eLp, PiLp.inner_apply]
      rw [hproj i, hproj j, hcov (dyadicGridNode a b m i) (dyadicGridNode a b m j)]
      simp [dyadicCovMatrix]
  have hmap_eq : ∀ ε : ℝ,
      P.map (fun ω ↦ dyadicPiecewiseLinear a b m (√ε • restrictToIcc a b (X · ω) (hX_cont ω))) =
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x)).map
          (dyadicApproxCLM hκ hab m) := fun ε ↦ by
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (dyadicCovMatrix κ a b m))
    have hZ_eq :
        (fun ω ↦ dyadicPiecewiseLinear a b m (√ε • restrictToIcc a b (X · ω) (hX_cont ω))) =
        (fun v : EuclideanSpace ℝ (Fin d) ↦ √ε • dyadicHatComb hab m v) ∘ ξ := by
      ext ω t
      simp only [Function.comp_apply, dyadicPiecewiseLinear_eq_hatSum hab m, dyadicHatComb,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_smul,
        ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hek : (eLp fun j ↦ X (dyadicGridNode a b m j) ω) k = X (dyadicGridNode a b m k) ω := rfl
      have hnode : (restrictToIcc a b (X · ω) (hX_cont ω)) (dyadicGridNodeIcc hab.le m k) =
          X (dyadicGridNode a b m k) ω := rfl
      rw [hek, hnode]
      ring
    have hmv : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (dyadicCovMatrix κ a b m) =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map A := by
      rw [multivariateGaussian]
      simp only [zero_add]
      rfl
    have hcomp1 : (fun v : EuclideanSpace ℝ (Fin d) ↦ √ε • dyadicHatComb hab m v) ∘ A =
        (dyadicApproxCLM hκ hab m) ∘ (fun x : EuclideanSpace ℝ (Fin d) ↦ √ε • x) := by
      ext u
      simp only [Function.comp_apply, dyadicApproxCLM, ContinuousLinearMap.comp_apply, map_smul]
      rfl
    rw [hZ_eq, ← Measure.map_map (by fun_prop) hξ_meas, hξ_law, hmv,
      Measure.map_map (by fun_prop) A.continuous.measurable, hcomp1,
      ← Measure.map_map (dyadicApproxCLM hκ hab m).continuous.measurable (by fun_prop)]
  simp_rw [hmap_eq]
  exact (hasLDP_smul_stdGaussian d).map (isGoodRateFunction_stdGaussianRate d)
    (dyadicApproxCLM hκ hab m).continuous

private noncomputable def dyadicRKHSMap {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    {a b : ℝ} (hab : a < b) (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 ^ m + 1)) →L[ℝ] KernelRKHSOn κ hκ a b :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑ k : Fin (2 ^ m + 1),
        c k • RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) (dyadicGridNodeIcc hab.le m k) 1
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        dsimp only
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [PiLp.smul_apply, smul_eq_mul, smul_smul, RingHom.id_apply] }
    (∑ k : Fin (2 ^ m + 1),
      ‖RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) (dyadicGridNodeIcc hab.le m k) 1‖)
    (fun c ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∑ k : Fin (2 ^ m + 1),
              c k • RKHS.kerFun (𝕜 := ℝ) (V := ℝ)
                (KernelRKHSOn κ hκ a b) (dyadicGridNodeIcc hab.le m k) 1‖
          ≤ ∑ k : Fin (2 ^ m + 1),
              ‖c‖ * ‖RKHS.kerFun (𝕜 := ℝ) (V := ℝ)
                (KernelRKHSOn κ hκ a b) (dyadicGridNodeIcc hab.le m k) 1‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le c k) (norm_nonneg _)
        _ = ‖c‖ * ∑ k : Fin (2 ^ m + 1),
              ‖RKHS.kerFun (𝕜 := ℝ) (V := ℝ)
                (KernelRKHSOn κ hκ a b) (dyadicGridNodeIcc hab.le m k) 1‖ :=
              (Finset.mul_sum _ _ _).symm
        _ = (∑ k : Fin (2 ^ m + 1),
              ‖RKHS.kerFun (𝕜 := ℝ) (V := ℝ)
                (KernelRKHSOn κ hκ a b) (dyadicGridNodeIcc hab.le m k) 1‖) * ‖c‖ :=
              mul_comm _ _)

private lemma norm_dyadicRKHSMap_eq {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    {a b : ℝ} (hab : a < b) (m : ℕ) (c : EuclideanSpace ℝ (Fin (2 ^ m + 1))) :
    ‖dyadicRKHSMap hκ hab m c‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (dyadicCovMatrix κ a b m)) c‖ := by
  let S := CFC.sqrt (dyadicCovMatrix κ a b m)
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hA_sa : IsSelfAdjoint A := (CFC.sqrt_nonneg (dyadicCovMatrix κ a b m)).isSelfAdjoint.map _
  have hA_sq : A.comp A = Matrix.toEuclideanCLM (𝕜 := ℝ) (dyadicCovMatrix κ a b m) := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_dyadicCovMatrix hκ a b m).nonneg]
  have hnormA : ‖A c‖ ^ 2 = c ⬝ᵥ ((dyadicCovMatrix κ a b m) *ᵥ c) := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right A c (A c),
      hA_sa.adjoint_eq, ← ContinuousLinearMap.comp_apply, hA_sq, Matrix.inner_toEuclideanCLM]
  have hnormU : ‖dyadicRKHSMap hκ hab m c‖ ^ 2 = c ⬝ᵥ ((dyadicCovMatrix κ a b m) *ᵥ c) := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [dyadicRKHSMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_kerFun_kernelRKHSOn]
    simp only [dotProduct, Matrix.mulVec, dyadicCovMatrix, Matrix.of_apply, coe_dyadicGridNodeIcc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hnormU.trans hnormA.symm)

private lemma emb_dyadicRKHSMap_apply {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) {a b : ℝ} (hab : a < b) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 ^ m + 1))) (j : Fin (2 ^ m + 1)) :
    kernelRKHSOnEmb κ hκ hκ_cont a b (dyadicRKHSMap hκ hab m c) (dyadicGridNodeIcc hab.le m j) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (dyadicCovMatrix κ a b m) c) j := by
  have happ (f : KernelRKHSOn κ hκ a b) (x : Icc a b) :
      f x = ⟪RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) x 1, f⟫_ℝ := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [kernelRKHSOnEmb_apply, happ]
  dsimp only [dyadicRKHSMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [inner_sum, inner_smul_right, inner_kerFun_kernelRKHSOn]
  have hof : (Matrix.toEuclideanCLM (𝕜 := ℝ) (dyadicCovMatrix κ a b m) c).ofLp j =
      ((dyadicCovMatrix κ a b m) *ᵥ c.ofLp) j :=
    congrFun (Matrix.ofLp_toEuclideanCLM (dyadicCovMatrix κ a b m) c) j
  change ∑ k : Fin (2 ^ m + 1),
      c k * κ (dyadicGridNodeIcc hab.le m j).1 (dyadicGridNodeIcc hab.le m k).1 =
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (dyadicCovMatrix κ a b m) c).ofLp j
  rw [hof]
  simp [Matrix.mulVec, dotProduct, dyadicCovMatrix, coe_dyadicGridNodeIcc, mul_comm]

private lemma exists_euclid_of_rkhs {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) {a b : ℝ} (hab : a < b) (m : ℕ)
    (h : KernelRKHSOn κ hκ a b) :
    ∃ u : EuclideanSpace ℝ (Fin (2 ^ m + 1)),
      dyadicApproxCLM hκ hab m u =
        dyadicPiecewiseLinear a b m (kernelRKHSOnEmb κ hκ hκ_cont a b h) ∧ ‖u‖ ≤ ‖h‖ := by
  let U := dyadicRKHSMap hκ hab m
  let Hm : Submodule ℝ (KernelRKHSOn κ hκ a b) := LinearMap.range U.toLinearMap
  have hfin : FiniteDimensional ℝ Hm := LinearMap.finiteDimensional_range U.toLinearMap
  have hcomp : CompleteSpace Hm := FiniteDimensional.completeSpace ℝ Hm
  obtain ⟨c, hc⟩ := (Hm.orthogonalProjectionOnto h).2
  change U c = Hm.starProjection h at hc
  let S := CFC.sqrt (dyadicCovMatrix κ a b m)
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  refine ⟨A c, ?_, ?_⟩
  · have hAA : A * A = Matrix.toEuclideanCLM (𝕜 := ℝ) (dyadicCovMatrix κ a b m) := by
      rw [← map_mul, CFC.sqrt_mul_sqrt_self _ (posSemidef_dyadicCovMatrix hκ a b m).nonneg]
    have hA_sq : A (A c) = Matrix.toEuclideanCLM (𝕜 := ℝ) (dyadicCovMatrix κ a b m) c :=
      DFunLike.congr_fun hAA c
    rw [dyadicApproxCLM, ContinuousLinearMap.comp_apply, hA_sq,
      dyadicPiecewiseLinear_eq_hatSum hab m]
    change (∑ j : Fin (2 ^ m + 1),
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (dyadicCovMatrix κ a b m) c) j • dyadicHatFun a b m j) =
      ∑ j : Fin (2 ^ m + 1),
        kernelRKHSOnEmb κ hκ hκ_cont a b h (dyadicGridNodeIcc hab.le m j) • dyadicHatFun a b m j
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [← emb_dyadicRKHSMap_apply hκ hκ_cont hab m c j]
    change kernelRKHSOnEmb κ hκ hκ_cont a b (U c) (dyadicGridNodeIcc hab.le m j) =
      kernelRKHSOnEmb κ hκ hκ_cont a b h (dyadicGridNodeIcc hab.le m j)
    have happ (f : KernelRKHSOn κ hκ a b) (x : Icc a b) :
        f x = ⟪RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) x 1, f⟫_ℝ := by
      rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
    rw [hc, kernelRKHSOnEmb_apply, kernelRKHSOnEmb_apply, happ, happ]
    let ψj := RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) (dyadicGridNodeIcc hab.le m j) 1
    have hψj_mem : ψj ∈ Hm := ⟨EuclideanSpace.basisFun (Fin (2 ^ m + 1)) ℝ j, by
      ext t; simp [U, dyadicRKHSMap, ψj]⟩
    have horth : ⟪ψj, h - Hm.starProjection h⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Hm.starProjection_inner_eq_zero h ψj hψj_mem
    rw [inner_sub_right] at horth
    exact (sub_eq_zero.1 horth).symm
  · calc ‖A c‖ = ‖U c‖ := (norm_dyadicRKHSMap_eq hκ hab m c).symm
      _ = ‖Hm.starProjection h‖ := by rw [hc]
      _ ≤ ‖h‖ := Hm.norm_starProjection_apply_le h

private lemma exists_rkhs_of_euclid {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) {a b : ℝ} (hab : a < b) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin (2 ^ m + 1))) :
    ∃ h : KernelRKHSOn κ hκ a b,
      dyadicPiecewiseLinear a b m (kernelRKHSOnEmb κ hκ hκ_cont a b h) =
        dyadicApproxCLM hκ hab m u ∧ ‖h‖ ≤ ‖u‖ := by
  let S := CFC.sqrt (dyadicCovMatrix κ a b m)
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  let Vm : Submodule ℝ (EuclideanSpace ℝ (Fin (2 ^ m + 1))) := LinearMap.range A.toLinearMap
  obtain ⟨c, hc⟩ := (Vm.orthogonalProjectionOnto u).2
  change A c = Vm.starProjection u at hc
  have hA_sa : IsSelfAdjoint A := (CFC.sqrt_nonneg (dyadicCovMatrix κ a b m)).isSelfAdjoint.map _
  have hAu_eq : A u = Matrix.toEuclideanCLM (𝕜 := ℝ) (dyadicCovMatrix κ a b m) c := by
    have hdiff0 : A (u - Vm.starProjection u) = 0 := ext_inner_left ℝ fun w ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, hA_sa.adjoint_eq, inner_zero_right,
        real_inner_comm]
      exact Vm.starProjection_inner_eq_zero u (A w) ⟨w, rfl⟩
    rw [map_sub, sub_eq_zero] at hdiff0
    rw [hdiff0, ← hc]
    have hAA : A * A = Matrix.toEuclideanCLM (𝕜 := ℝ) (dyadicCovMatrix κ a b m) := by
      rw [← map_mul, CFC.sqrt_mul_sqrt_self _ (posSemidef_dyadicCovMatrix hκ a b m).nonneg]
    exact DFunLike.congr_fun hAA c
  refine ⟨dyadicRKHSMap hκ hab m c, ?_, ?_⟩
  · rw [dyadicPiecewiseLinear_eq_hatSum hab m, dyadicApproxCLM, ContinuousLinearMap.comp_apply]
    change (∑ j : Fin (2 ^ m + 1),
        kernelRKHSOnEmb κ hκ hκ_cont a b (dyadicRKHSMap hκ hab m c) (dyadicGridNodeIcc hab.le m j) •
          dyadicHatFun a b m j) =
      ∑ j : Fin (2 ^ m + 1), (A u) j • dyadicHatFun a b m j
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [emb_dyadicRKHSMap_apply hκ hκ_cont hab m c j, hAu_eq]
  · calc ‖dyadicRKHSMap hκ hab m c‖
        = ‖A c‖ := norm_dyadicRKHSMap_eq hκ hab m c
      _ = ‖Vm.starProjection u‖ := by rw [hc]
      _ ≤ ‖u‖ := Vm.norm_starProjection_apply_le u

private lemma exists_modulus_dyadicPiecewiseLinear_emb {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) {a b : ℝ} (hab : a < b) :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop (𝓝 0) ∧ (∀ m : ℕ, 0 ≤ ω m) ∧
      ∀ (m : ℕ) (h : KernelRKHSOn κ hκ a b),
        ‖dyadicPiecewiseLinear a b m (kernelRKHSOnEmb κ hκ hκ_cont a b h) -
          kernelRKHSOnEmb κ hκ hκ_cont a b h‖ ≤ ω m * ‖h‖ := by
  let H := KernelRKHSOn κ hκ a b
  have hcont_ker : Continuous (fun t : Icc a b ↦ RKHS.kerFun H t 1) :=
    ((RKHS.continuous_kernel_iff_continuous_kerFun H).mp
      (continuous_kernel_kernelRKHSOn hκ hκ_cont a b)).clm_apply continuous_const
  let S : ℕ → Set ℝ := fun m ↦
    {r : ℝ | ∃ s t : Icc a b, dist s t ≤ (b - a) / (2 : ℝ) ^ m ∧
      r = ‖RKHS.kerFun H s 1 - RKHS.kerFun H t 1‖}
  have hS_ne : ∀ m : ℕ, (S m).Nonempty := fun m ↦
    ⟨0, dyadicGridNodeIcc hab.le m ⟨0, Nat.succ_pos _⟩,
      dyadicGridNodeIcc hab.le m ⟨0, Nat.succ_pos _⟩,
      by simp only [dist_self]; exact div_nonneg (sub_nonneg.2 hab.le) (by positivity),
      by simp only [sub_self, norm_zero]⟩
  have hS_bdd : ∀ m : ℕ, BddAbove (S m) := fun m ↦ by
    let fcont : C(Icc a b × Icc a b, ℝ) :=
      ⟨fun p ↦ ‖RKHS.kerFun H p.1 1 - RKHS.kerFun H p.2 1‖, by fun_prop⟩
    obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn
      ⟨(dyadicGridNodeIcc hab.le m ⟨0, Nat.succ_pos _⟩,
        dyadicGridNodeIcc hab.le m ⟨0, Nat.succ_pos _⟩), Set.mem_univ _⟩
      fcont.continuous.continuousOn
    exact ⟨fcont p₀, by rintro r ⟨s, t, _, rfl⟩; exact hp₀ (Set.mem_univ (s, t))⟩
  let ω : ℕ → ℝ := fun m ↦ sSup (S m)
  have hω_nonneg : ∀ m : ℕ, 0 ≤ ω m := fun m ↦ by
    obtain ⟨_, s, t, hst, rfl⟩ := hS_ne m
    exact (norm_nonneg _).trans (le_csSup (hS_bdd m) ⟨s, t, hst, rfl⟩)
  refine ⟨ω, ?_, hω_nonneg, fun m h ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hcont_ker) (ε / 2) (half_pos hε)
    have hstep_lim : Tendsto (fun m : ℕ ↦ (b - a) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hstep_lim δ hδ
    refine ⟨M, fun m hm ↦ ?_⟩
    have hstep_lt : (b - a) / (2 : ℝ) ^ m < δ := by
      have h1 : dist ((b - a) / (2 : ℝ) ^ m) 0 < δ := hM m hm
      rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos (sub_pos.2 hab) (by positivity))] at h1
    have hω_le : ω m ≤ ε / 2 :=
      csSup_le (hS_ne m) (by
        rintro r ⟨s, t, hst, rfl⟩
        simpa [dist_eq_norm] using (hδ_bd (hst.trans_lt hstep_lt)).le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hω_nonneg m)]
    exact hω_le.trans_lt (half_lt_self hε)
  · rw [dyadicPiecewiseLinear_eq_hatSum hab m]
    refine (ContinuousMap.norm_le _ (mul_nonneg (hω_nonneg m) (norm_nonneg h))).2 fun t ↦ ?_
    have hsub_eq : (∑ k : Fin (2 ^ m + 1),
          kernelRKHSOnEmb κ hκ hκ_cont a b h (dyadicGridNodeIcc hab.le m k) •
            dyadicHatFun a b m k) t -
        kernelRKHSOnEmb κ hκ hκ_cont a b h t =
        ∑ k : Fin (2 ^ m + 1),
          (kernelRKHSOnEmb κ hκ hκ_cont a b h (dyadicGridNodeIcc hab.le m k) -
            kernelRKHSOnEmb κ hκ hκ_cont a b h t) * dyadicHatFun a b m k t := by
      simp only [ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_dyadicHatFun_eq_one hab m t, mul_one]
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, hsub_eq]
    calc |∑ k : Fin (2 ^ m + 1),
            (kernelRKHSOnEmb κ hκ hκ_cont a b h (dyadicGridNodeIcc hab.le m k) -
              kernelRKHSOnEmb κ hκ hκ_cont a b h t) * dyadicHatFun a b m k t|
        ≤ ∑ k : Fin (2 ^ m + 1), (ω m * ‖h‖) * dyadicHatFun a b m k t := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            by_cases hhat : dyadicHatFun a b m k t = 0
            · simp [hhat]
            · have hdist : dist (dyadicGridNodeIcc hab.le m k) t ≤ (b - a) / (2 : ℝ) ^ m := by
                rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
                exact (eq_zero_of_dyadicHatFun_ne_zero hab m k t hhat).le
              have hker_le : ‖RKHS.kerFun H (dyadicGridNodeIcc hab.le m k) 1 - RKHS.kerFun H t 1‖ ≤
                  ω m := le_csSup (hS_bdd m) ⟨dyadicGridNodeIcc hab.le m k, t, hdist, rfl⟩
              have happ_eval (x : Icc a b) :
                  h x = ⟪RKHS.kerFun (𝕜 := ℝ) (V := ℝ) H x 1, h⟫_ℝ := by
                rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
              have happ : |kernelRKHSOnEmb κ hκ hκ_cont a b h (dyadicGridNodeIcc hab.le m k) -
                  kernelRKHSOnEmb κ hκ hκ_cont a b h t| ≤ ‖h‖ * ω m := by
                rw [kernelRKHSOnEmb_apply, kernelRKHSOnEmb_apply, happ_eval, happ_eval,
                  ← inner_sub_left, ← Real.norm_eq_abs, real_inner_comm]
                exact (norm_inner_le_norm h _).trans
                  (mul_le_mul_of_nonneg_left hker_le (norm_nonneg h))
              rw [abs_mul, abs_of_nonneg (dyadicHatFun_nonneg a b m k t)]
              calc |kernelRKHSOnEmb κ hκ hκ_cont a b h (dyadicGridNodeIcc hab.le m k) -
                      kernelRKHSOnEmb κ hκ hκ_cont a b h t| * dyadicHatFun a b m k t
                  ≤ (‖h‖ * ω m) * dyadicHatFun a b m k t :=
                      mul_le_mul_of_nonneg_right happ (dyadicHatFun_nonneg a b m k t)
                _ = ω m * ‖h‖ * dyadicHatFun a b m k t := by ring
      _ = (ω m * ‖h‖) * ∑ k : Fin (2 ^ m + 1), dyadicHatFun a b m k t :=
            (Finset.mul_sum _ _ _).symm
      _ = ω m * ‖h‖ := by rw [sum_dyadicHatFun_eq_one hab m t, mul_one]

private lemma expGoodApproxRate_dyadicApprox_eq_schilderRate {κ : ℝ → ℝ → ℝ}
    (hκ : IsCovarianceKernel κ) (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2))
    {a b : ℝ} (hab : a < b) :
    expGoodApproxRate
      (fun m : ℕ ↦ contractedRate (dyadicApproxCLM hκ hab m) (stdGaussianRate (2 ^ m + 1))) =
      schilderRate κ hκ hκ_cont a b := by
  let emb := kernelRKHSOnEmb κ hκ hκ_cont a b
  let I : ℕ → C(Icc a b, ℝ) → ℝ≥0∞ :=
    fun m ↦ contractedRate (dyadicApproxCLM hκ hab m) (stdGaussianRate (2 ^ m + 1))
  ext g
  refine le_antisymm ?_ ?_
  · rw [expGoodApproxRate_apply]
    refine iSup₂_le fun δ hδ ↦ ?_
    by_cases hmem : g ∈ Set.range emb
    · obtain ⟨h, rfl⟩ := hmem
      have hev : ∀ᶠ m : ℕ in atTop,
          ⨅ y ∈ Metric.ball (emb h) δ, I m y ≤ schilderRate κ hκ hκ_cont a b (emb h) := by
        filter_upwards [(tendsto_dyadicPiecewiseLinear a b (emb h)).eventually
          (Metric.ball_mem_nhds (emb h) hδ)] with m hm
        obtain ⟨u, hu_eq, hu_norm⟩ := exists_euclid_of_rkhs hκ hκ_cont hab m h
        refine (biInf_le (I m) hm).trans ?_
        dsimp only [I]
        rw [← hu_eq, contractedRate_apply]
        refine (iInf_le_of_le u (iInf_le_of_le rfl le_rfl)).trans ?_
        rw [stdGaussianRate_apply]
        dsimp only [emb]
        rw [schilderRate_apply_rkhs]
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg u]) hu_norm) zero_le_two)
      refine (liminf_le_liminf hev).trans ?_
      rw [liminf_const]
    · rw [schilderRate_eq_top_of_not_mem_range κ hκ hκ_cont a b hmem]
      exact le_top
  · by_contra! hlt
    obtain ⟨α, hα_gt, hα_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    obtain ⟨ω, hω_lim, hω_nonneg, hω_bd⟩ := exists_modulus_dyadicPiecewiseLinear_emb hκ hκ_cont hab
    let R : ℝ := √(2 * (α : ℝ))
    have hstep : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
        ∃ y ∈ Metric.ball g (1 / ((k : ℝ) + 1)), I m y < (α : ℝ≥0∞) := fun k ↦ by
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hle_sup : liminf (fun m : ℕ ↦ ⨅ y ∈ Metric.ball g (1 / ((k : ℝ) + 1)), I m y)
          atTop ≤ expGoodApproxRate I g := by
        rw [expGoodApproxRate_apply]
        exact le_iSup₂ (f := fun δ (_ : 0 < δ) ↦
          liminf (fun m : ℕ ↦ ⨅ y ∈ Metric.ball g δ, I m y) atTop) (1 / ((k : ℝ) + 1)) hk_pos
      have hliminf_lt : liminf (fun m : ℕ ↦ ⨅ y ∈ Metric.ball g (1 / ((k : ℝ) + 1)), I m y)
          atTop < (α : ℝ≥0∞) := hle_sup.trans_lt hα_gt
      obtain ⟨m, hm_lt, hm_ge⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault)
        hliminf_lt).and_eventually (eventually_ge_atTop k)).exists
      simp only [iInf_lt_iff, exists_prop] at hm_lt
      obtain ⟨y, hy_mem, hy_lt⟩ := hm_lt
      exact ⟨m, hm_ge, y, hy_mem, hy_lt⟩
    choose m hm_ge y hy_mem hy_lt using hstep
    have hex_rkhs : ∀ k : ℕ, ∃ h : KernelRKHSOn κ hκ a b,
        dyadicPiecewiseLinear a b (m k) (emb h) = y k ∧ ‖h‖ ≤ R := fun k ↦ by
      have hy_lt' := hy_lt k
      dsimp only [I] at hy_lt'
      rw [contractedRate_apply] at hy_lt'
      simp only [iInf_lt_iff, exists_prop] at hy_lt'
      obtain ⟨u, hu_eq, hu_lt⟩ := hy_lt'
      rw [stdGaussianRate_apply] at hu_lt
      have hu_lt' : ‖u‖ ^ 2 / 2 < (α : ℝ) := by
        rw [← ENNReal.ofReal_coe_nnreal] at hu_lt
        by_contra! hle
        exact absurd hu_lt (not_lt.2 (ENNReal.ofReal_le_ofReal hle))
      have hu_lt'' : ‖u‖ ^ 2 < 2 * (α : ℝ) := (div_lt_iff₀ zero_lt_two).1 hu_lt' |>.trans_eq
        (mul_comm (α : ℝ) 2)
      have hu_le : ‖u‖ ≤ R := (Real.sqrt_sq (norm_nonneg u)).symm ▸ Real.sqrt_le_sqrt hu_lt''.le
      obtain ⟨h, hh_eq, hh_norm⟩ := exists_rkhs_of_euclid hκ hκ_cont hab (m k) u
      exact ⟨h, hh_eq.trans hu_eq, hh_norm.trans hu_le⟩
    choose h hh_eq hh_norm using hex_rkhs
    obtain ⟨g₀, ⟨h₀, hh₀_norm, rfl⟩, ns, hns_mono, hg₀_lim⟩ :=
      (isCompact_image_closedBall_kernelRKHSOnEmb hκ hκ_cont a b R).isSeqCompact
        (fun k ↦ ⟨h k, by simpa [Metric.mem_closedBall, dist_zero_right] using hh_norm k, rfl⟩)
    have hg_eq : g = emb h₀ := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have h1 : Tendsto (fun j : ℕ ↦ dist g (y (ns j))) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop)
          (fun _ ↦ dist_nonneg) (fun j ↦ by
            have hmem := hy_mem (ns j)
            rw [Metric.mem_ball, dist_comm] at hmem
            exact hmem.le)
      have h2 : Tendsto (fun j : ℕ ↦ dist (y (ns j)) (emb (h (ns j)))) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (hω_lim.comp (((tendsto_atTop_mono hm_ge) tendsto_id).comp
            hns_mono.tendsto_atTop)).mul_const R)
          (fun _ ↦ dist_nonneg) (fun j ↦ ?_)
        rw [← hh_eq (ns j), dist_eq_norm]
        exact (hω_bd (m (ns j)) (h (ns j))).trans
          (mul_le_mul_of_nonneg_left (hh_norm (ns j)) (hω_nonneg (m (ns j))))
      have hsum := (h1.add h2).add (tendsto_iff_dist_tendsto_zero.1 hg₀_lim)
      rw [zero_add, zero_add] at hsum
      obtain ⟨j, hj⟩ := (hsum.eventually (Iio_mem_nhds hε)).exists
      exact (dist_triangle4 g (y (ns j)) (emb (h (ns j))) (emb h₀)).trans hj.le
    have hrate_le : schilderRate κ hκ hκ_cont a b g ≤ (α : ℝ≥0∞) := by
      rw [hg_eq]
      dsimp only [emb]
      rw [schilderRate_apply_rkhs]
      have hh₀_le : ‖h₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hh₀_norm
      rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
        div_le_iff₀ zero_lt_two, mul_comm (α : ℝ) 2, ← Real.sqrt_le_sqrt_iff (by positivity),
        Real.sqrt_sq (norm_nonneg h₀)]
      exact hh₀_le
    exact absurd hα_lt (not_lt.2 hrate_le)

/-- **Schilder's Large Deviation Principle**: for any `a < b`, any continuous symmetric
positive-semidefinite covariance kernel `κ : ℝ → ℝ → ℝ`, and any centered continuous Gaussian
process `X : ℝ → Ω → ℝ` under a probability measure `P` with covariance `κ` and continuous sample
paths, the scaled path laws `fun ε ↦ P.map (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω))`
satisfy a full large deviation principle on `C(Icc a b, ℝ)` as `ε → 0⁺` at speed `Real.toNNReal`
with good rate function `schilderRate κ hκ hκ_cont a b`. -/
theorem schilder_hasLDP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2))
    {a b : ℝ} (hab : a < b) {X : ℝ → Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hX : IsGaussianProcess X P)
    (hm : ∀ t, ∫ ω, X t ω ∂P = 0) (hcov : ∀ s t, cov[X s, X t; P] = κ s t)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal
      (fun ε : ℝ ↦ P.map (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)))
      (schilderRate κ hκ hκ_cont a b) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hε : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using continuous_real_toNNReal.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hε_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < Real.toNNReal ε :=
    eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ Real.toNNReal_pos.2 hε
  have hΦ_meas : Measurable (fun ω ↦ restrictToIcc a b (X · ω) (hX_cont ω)) :=
    measurable_restrictToIcc_process hX_meas hX_cont a b
  have hY : ∀ ε : ℝ, Measurable (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)) :=
    fun ε ↦ (continuous_const_smul (√ε)).measurable.comp hΦ_meas
  have hZ : ∀ (m : ℕ) (ε : ℝ), Measurable
      (fun ω ↦ dyadicPiecewiseLinear a b m (√ε • restrictToIcc a b (X · ω) (hX_cont ω))) :=
    fun m ε ↦ (dyadicPiecewiseLinear a b m).continuous.measurable.comp (hY ε)
  have hldp := hasLDP_of_isExpGoodApprox_of_isExponentiallyTight hε hε_pos hY hZ
    (isExpGoodApprox_dyadicPiecewiseLinear hX_meas hX hm hX_cont a b)
    (hasLDP_dyadicPiecewiseLinear hκ hab hX_meas hX hm hcov hX_cont)
    (isExponentiallyTight_smul_restrictToIcc hX_meas hX hm hX_cont a b)
  rwa [expGoodApproxRate_dyadicApprox_eq_schilderRate hκ hκ_cont hab] at hldp

/-- **Contraction Principle for Schilder's Theorem**: for any continuous map
`F : C(Icc a b, ℝ) → Y` into a Hausdorff Borel space `Y`, the pushforward laws
`fun ε ↦ P.map (fun ω ↦ F (√ε • restrictToIcc a b (X · ω) (hX_cont ω)))` satisfy a full large
deviation principle with contracted good rate function
`contractedRate F (schilderRate κ hκ hκ_cont a b)`. -/
theorem schilder_hasLDP_map {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2))
    {a b : ℝ} (hab : a < b) {X : ℝ → Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hX : IsGaussianProcess X P)
    (hm : ∀ t, ∫ ω, X t ω ∂P = 0) (hcov : ∀ s t, cov[X s, X t; P] = κ s t)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    {F : C(Icc a b, ℝ) → Y} (hF : Continuous F) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal
      (fun ε : ℝ ↦ P.map (fun ω ↦ F (√ε • restrictToIcc a b (X · ω) (hX_cont ω))))
      (contractedRate F (schilderRate κ hκ hκ_cont a b)) := by
  have hΦ_meas : Measurable (fun ω ↦ restrictToIcc a b (X · ω) (hX_cont ω)) :=
    measurable_restrictToIcc_process hX_meas hX_cont a b
  have hY : ∀ ε : ℝ, Measurable (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)) :=
    fun ε ↦ (continuous_const_smul (√ε)).measurable.comp hΦ_meas
  have hmap_eq : ∀ ε : ℝ,
      P.map (fun ω ↦ F (√ε • restrictToIcc a b (X · ω) (hX_cont ω))) =
        (P.map (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω))).map F := fun ε ↦ by
    have hcomp : (fun ω ↦ F (√ε • restrictToIcc a b (X · ω) (hX_cont ω))) =
        F ∘ (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)) := rfl
    rw [hcomp, ← Measure.map_map hF.measurable (hY ε)]
  simp_rw [hmap_eq]
  exact (schilder_hasLDP hκ hκ_cont hab hX_meas hX hm hcov hX_cont).map
    (isGoodRateFunction_schilderRate hκ hκ_cont a b) hF

/-- Open-set logarithmic lower tail bound for a family of random variables satisfying `HasLDP`. -/
theorem liminf_mul_log_prob_isOpen_of_hasLDP {ι Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} {Z : ι → Ω → Y} {I : Y → ℝ≥0∞}
    (hZ : ∀ i, Measurable (Z i)) (hLDP : HasLDP l ε (fun i ↦ P.map (Z i)) I)
    {G : Set Y} (hG : IsOpen G) :
    -((⨅ y ∈ G, I y : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (P (Z i ⁻¹' G))) l := by
  have hmeas : ∀ i, P (Z i ⁻¹' G) = ((P.map (Z i)) G) := fun i ↦
    (Measure.map_apply (hZ i) hG.measurableSet).symm
  simp_rw [hmeas]
  exact hLDP.lower_bound G hG

/-- Closed-set logarithmic upper tail bound for a family of random variables satisfying `HasLDP`. -/
theorem limsup_mul_log_prob_isClosed_of_hasLDP {ι Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} {Z : ι → Ω → Y} {I : Y → ℝ≥0∞}
    (hZ : ∀ i, Measurable (Z i)) (hLDP : HasLDP l ε (fun i ↦ P.map (Z i)) I)
    {F : Set Y} (hF : IsClosed F) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (P (Z i ⁻¹' F))) l ≤
      -((⨅ y ∈ F, I y : ℝ≥0∞) : EReal) := by
  have hmeas : ∀ i, P (Z i ⁻¹' F) = ((P.map (Z i)) F) := fun i ↦
    (Measure.map_apply (hZ i) hF.measurableSet).symm
  simp_rw [hmeas]
  exact hLDP.upper_bound F hF

/-- Exact `EReal` logarithmic asymptotics for `I`-continuity sets `A`. -/
theorem tendsto_mul_log_prob_of_inf_closure_eq_interior {ι Ω Y : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} {Z : ι → Ω → Y} {I : Y → ℝ≥0∞}
    (hZ : ∀ i, Measurable (Z i)) (hLDP : HasLDP l ε (fun i ↦ P.map (Z i)) I)
    {A : Set Y} (_hA : MeasurableSet A)
    (heq : (⨅ y ∈ closure A, I y) = (⨅ y ∈ interior A, I y)) :
    Tendsto (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (P (Z i ⁻¹' A))) l
      (𝓝 (-((⨅ y ∈ A, I y : ℝ≥0∞) : EReal))) := by
  have hinf_le1 : (⨅ y ∈ closure A, I y) ≤ (⨅ y ∈ A, I y) := biInf_mono subset_closure
  have hinf_le2 : (⨅ y ∈ A, I y) ≤ (⨅ y ∈ interior A, I y) := biInf_mono interior_subset
  have hinf_cl : (⨅ y ∈ closure A, I y) = (⨅ y ∈ A, I y) :=
    le_antisymm hinf_le1 (hinf_le2.trans_eq heq.symm)
  have hinf_int : (⨅ y ∈ interior A, I y) = (⨅ y ∈ A, I y) :=
    le_antisymm (heq.symm.trans_le hinf_le1) hinf_le2
  have hlow_ev : ∀ i : ι, ((ε i : ℝ) : EReal) * ENNReal.log (P (Z i ⁻¹' interior A)) ≤
      ((ε i : ℝ) : EReal) * ENNReal.log (P (Z i ⁻¹' A)) := fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (preimage_mono interior_subset)))
      (EReal.coe_nonneg.2 (ε i).2)
  have hup_ev : ∀ i : ι, ((ε i : ℝ) : EReal) * ENNReal.log (P (Z i ⁻¹' A)) ≤
      ((ε i : ℝ) : EReal) * ENNReal.log (P (Z i ⁻¹' closure A)) := fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (preimage_mono subset_closure)))
      (EReal.coe_nonneg.2 (ε i).2)
  have hlow : -((⨅ y ∈ A, I y : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (P (Z i ⁻¹' A))) l := by
    rw [← hinf_int]
    exact (liminf_mul_log_prob_isOpen_of_hasLDP hZ hLDP isOpen_interior).trans
      (liminf_le_liminf (Eventually.of_forall hlow_ev))
  have hup : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (P (Z i ⁻¹' A))) l ≤
      -((⨅ y ∈ A, I y : ℝ≥0∞) : EReal) := by
    rw [← hinf_cl]
    exact (limsup_le_limsup (Eventually.of_forall hup_ev)).trans
      (limsup_mul_log_prob_isClosed_of_hasLDP hZ hLDP isClosed_closure)
  exact tendsto_order.2 ⟨fun _ ha ↦ eventually_lt_of_lt_liminf (ha.trans_le hlow),
    fun _ hb ↦ eventually_lt_of_limsup_lt (hup.trans_lt hb)⟩

/-- Real-valued logarithmic asymptotics for finite-rate `I`-continuity sets `A` under a finite
measure `P` when `0 < ε i` eventually along `l`. -/
theorem tendsto_real_mul_log_prob_of_inf_closure_eq_interior {ι Ω Y : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {l : Filter ι} {ε : ι → ℝ≥0} {Z : ι → Ω → Y} {I : Y → ℝ≥0∞}
    (hZ : ∀ i, Measurable (Z i)) (hLDP : HasLDP l ε (fun i ↦ P.map (Z i)) I)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {A : Set Y} (hA : MeasurableSet A)
    (hfin : (⨅ y ∈ A, I y) ≠ ∞)
    (heq : (⨅ y ∈ closure A, I y) = (⨅ y ∈ interior A, I y)) :
    Tendsto (fun i ↦ (ε i : ℝ) * Real.log (P.real (Z i ⁻¹' A))) l
      (𝓝 (-((⨅ y ∈ A, I y).toReal))) := by
  have hlim := tendsto_mul_log_prob_of_inf_closure_eq_interior hZ hLDP hA heq
  lift ⨅ y ∈ A, I y to ℝ≥0 using hfin with r hr
  simp only [ENNReal.coe_toReal]
  have hlim' : Tendsto (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (P (Z i ⁻¹' A))) l
      (𝓝 ((-(r : ℝ) : ℝ) : EReal)) := by
    rw [EReal.coe_neg]
    exact hlim
  rw [← EReal.tendsto_coe]
  refine hlim'.congr' ?_
  filter_upwards [hε_pos, hlim'.eventually (Ioi_mem_nhds (EReal.bot_lt_coe (-(r : ℝ))))]
    with i hi_pos hi_gt
  have hP0 : P (Z i ⁻¹' A) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hi_pos))]
      at hi_gt
    exact absurd hi_gt (lt_irrefl ⊥)
  rw [ENNReal.log_pos_real hP0 (measure_ne_top P _), ← EReal.coe_mul]
  rfl

/-- **Non-Vacuity Witness for Schilder's Theorem**: the 1-dimensional linear Gaussian process
`X t ω = t * ω` under `P = gaussianReal 0 1` on `[0, 1]` with covariance `κ s t = s * t`
satisfies `schilder_hasLDP`. -/
theorem schilder_hasLDP_linearGaussian_unitInterval :
    let κ : ℝ → ℝ → ℝ := fun s t ↦ s * t
    have hκ : IsCovarianceKernel κ := by
      convert isCovarianceKernel_inner (fun x : ℝ ↦ x) using 2
      simp [κ, mul_comm]
    have hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2) := by fun_prop
    have hcont : ∀ ω : ℝ, Continuous (fun t : ℝ ↦ t * ω) := fun ω ↦ by fun_prop
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal
      (fun ε : ℝ ↦ (gaussianReal 0 1).map (fun ω : ℝ ↦ √ε • restrictToIcc 0 1 (· * ω) (hcont ω)))
      (schilderRate κ hκ hκ_cont 0 1) := by
  intro κ hκ hκ_cont hcont
  have hgauss : IsGaussianProcess (fun t (ω : ℝ) ↦ t * ω) (gaussianReal 0 1) := by
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun ω (t : I) ↦ t.1 * ω
          map_add' := fun _ _ ↦ by ext t; simp [mul_add]
          map_smul' := fun _ _ ↦ by ext t; simp [mul_left_comm] }
        (∑ t : I, |t.1|)
        (fun ω ↦ pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun t ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun s : I ↦ |s.1|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ t)) (abs_nonneg ω))
    exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map L
  have hm : ∀ t : ℝ, ∫ ω : ℝ, t * ω ∂gaussianReal 0 1 = 0 := fun t ↦ by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hcov : ∀ s t : ℝ, cov[fun ω : ℝ ↦ s * ω, fun ω : ℝ ↦ t * ω; gaussianReal 0 1] = s * t :=
    fun s t ↦ by
      change cov[s • (id : ℝ → ℝ), t • (id : ℝ → ℝ); gaussianReal 0 1] = s * t
      rw [covariance_smul_left, covariance_smul_right,
        covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
      simp
  exact schilder_hasLDP hκ hκ_cont zero_lt_one (fun _ ↦ by fun_prop) hgauss hm hcov hcont

/-- **Sharpness Witness for `schilderRate`**: whenever a covariance kernel vanishes on the diagonal
at `t₀ : Icc a b` (`κ t₀.1 t₀.1 = 0`), every path `g : C(Icc a b, ℝ)` with `g t₀ ≠ 0` lies
outside the Cameron–Martin space and satisfies `schilderRate κ hκ hκ_cont a b g = ⊤`. -/
theorem schilderRate_eq_top_of_kernel_diag_zero_of_apply_ne_zero {κ : ℝ → ℝ → ℝ}
    (hκ : IsCovarianceKernel κ) (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2))
    (a b : ℝ) {t₀ : Icc a b} (ht₀ : κ t₀.1 t₀.1 = 0) {g : C(Icc a b, ℝ)} (hg : g t₀ ≠ 0) :
    schilderRate κ hκ hκ_cont a b g = ⊤ := by
  refine schilderRate_eq_top_of_not_mem_range κ hκ hκ_cont a b ?_
  rintro ⟨f, rfl⟩
  have happ := RKHS.norm_apply_le f t₀
  have hker0 : ‖RKHS.kernel (KernelRKHSOn κ hκ a b) t₀ t₀‖ = 0 := by
    rw [norm_eq_zero]; ext; simp [kernel_kernelRKHSOn_apply, ht₀]
  rw [hker0, Real.sqrt_zero, mul_zero, norm_le_zero_iff] at happ
  exact hg (by simpa using happ)

/-- **Concrete Brownian Kernel Witness on `[0, 1]`**: for the continuous Brownian covariance kernel
`κ s t = min (max s 0) (max t 0)` on `[0, 1]`, `schilderRate` evaluates to `0` at the zero path,
to `1 / 2` at the linear path `t ↦ t`, and to `⊤` at the constant path `1`. -/
theorem schilderRate_brownianNonneg_unitInterval_witness :
    let κ : ℝ → ℝ → ℝ := fun s t ↦ min (max s 0) (max t 0)
    ∃ (hκ : IsCovarianceKernel κ) (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)),
      schilderRate κ hκ hκ_cont 0 1 0 = 0 ∧
      schilderRate κ hκ hκ_cont 0 1 ⟨Subtype.val, continuous_subtype_val⟩ = ENNReal.ofReal (1 / 2) ∧
      schilderRate κ hκ hκ_cont 0 1 (ContinuousMap.const (Icc (0 : ℝ) 1) 1) = ⊤ := by
  intro κ
  have hκ : IsCovarianceKernel κ := by simpa [κ] using isCovarianceKernel_min.comp Real.toNNReal
  have hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2) := by fun_prop
  refine ⟨hκ, hκ_cont, schilderRate_zero κ hκ hκ_cont 0 1, ?_, ?_⟩
  · let t₁ : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    let f₁ : KernelRKHSOn κ hκ 0 1 := RKHS.kerFun (KernelRKHSOn κ hκ 0 1) t₁ 1
    have hf₁_emb : kernelRKHSOnEmb κ hκ hκ_cont 0 1 f₁ = ⟨Subtype.val, continuous_subtype_val⟩ := by
      ext t; rw [kernelRKHSOnEmb_apply]
      dsimp only [f₁]; rw [RKHS.kerFun_apply, kernel_kernelRKHSOn_apply, mul_one]
      simp [κ, t₁, max_eq_left t.2.1, min_eq_left t.2.2]
    have hf₁_norm : ‖f₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [f₁]; rw [inner_kerFun_kernelRKHSOn]; simp [κ, t₁]
    rw [← hf₁_emb, schilderRate_apply_rkhs, hf₁_norm]
  · exact schilderRate_eq_top_of_kernel_diag_zero_of_apply_ne_zero hκ hκ_cont 0 1
      (t₀ := ⟨0, le_rfl, zero_le_one⟩) (by simp [κ]) (by simp)

end ProbabilityTheory
