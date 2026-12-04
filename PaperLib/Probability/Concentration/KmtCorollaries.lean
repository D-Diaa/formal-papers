module

public import PaperLib.Probability.Concentration.KomlosMajorTusnady
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Komlós–Major–Tusnády Corollaries: Moments, Quantitative CLT, and Distribution Specializations

This module expands `PaperLib.Probability.Concentration.KomlosMajorTusnady` with quantile
inversion, `L^p` and sub-critical exponential moments, general-normalization and LIL-scale
almost-sure rates, a quantitative Lipschitz / Wasserstein-1 CLT error bound, and canonical
distribution specializations of the Komlós–Major–Tusnády (KMT) strong coupling theorem.

Every transfer theorem from an abstract KMT exponential tail bound and every Cramér
exponential-moment bridge (bounded support, sub-Gaussian, two-sided sub-gamma) is proved under
standard Lean axioms
. Every consequence transitively invoking
`ProbabilityTheory.komlos_major_tusnady_strong_coupling` carries `@[megatheorem_corollary]`.

## Main declarations

* **standard Lean axioms KMT transfer theorems**:
  `ProbabilityTheory.kmt_tail_quantile_of_tail`,
  `ProbabilityTheory.kmt_quantile_of_tail`,
  `ProbabilityTheory.kmt_integral_rpow_maxDeviation_le_of_tail`,
  `ProbabilityTheory.kmt_integral_exp_mul_maxDeviation_le_of_tail`,
  `ProbabilityTheory.kmt_ae_tendsto_div_of_tail`,
  `ProbabilityTheory.kmt_ae_tendsto_div_sqrt_log_log_of_tail`,
  `ProbabilityTheory.kmt_abs_integral_lipschitz_sub_gaussian_le_of_tail`,
  `ProbabilityTheory.kmt_step_process_sup_le`.
* **standard Lean axioms Cramér exponential-moment bridges**:
  `ProbabilityTheory.integrable_exp_abs_of_ae_abs_le`,
  `ProbabilityTheory.integrable_exp_abs_of_hasSubgaussianMGF`,
  `ProbabilityTheory.integrable_exp_abs_of_hasTwoSidedSubGammaMGF`.
* **KMT moment, quantile, LIL, and CLT `@[megatheorem_corollary]` consequences**:
  `ProbabilityTheory.komlos_major_tusnady_quantile`,
  `ProbabilityTheory.komlos_major_tusnady_integral_rpow_maxDeviation_le`,
  `ProbabilityTheory.komlos_major_tusnady_integral_exp_mul_maxDeviation_le`,
  `ProbabilityTheory.komlos_major_tusnady_ae_tendsto_div_sqrt_log_log`,
  `ProbabilityTheory.komlos_major_tusnady_lipschitz_clt_rate`,
  `ProbabilityTheory.komlos_major_tusnady_of_variance_pos_ae_eventually_le_mul_log`,
  `ProbabilityTheory.komlos_major_tusnady_of_variance_pos_integral_le`.
* **KMT distribution `@[megatheorem_corollary]` specializations**:
  `ProbabilityTheory.komlos_major_tusnady_of_ae_abs_le`,
  `ProbabilityTheory.komlos_major_tusnady_of_hasSubgaussianMGF`,
  `ProbabilityTheory.komlos_major_tusnady_of_hasTwoSidedSubGammaMGF`,
  `ProbabilityTheory.komlos_major_tusnady_bernoulli`,
  `ProbabilityTheory.komlos_major_tusnady_poisson`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Under standard Lean axioms, transfer theorems from KMT exponential tail bounds -/

section StandardAxiomsTransfers

private lemma integrable_and_integral_le_of_lintegral_ofReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : Ω → ℝ} {B : ℝ}
    (hg_nn : ∀ ω, 0 ≤ g ω) (hg_meas : AEMeasurable g P) (hB : 0 ≤ B)
    (hlint : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ ENNReal.ofReal B) :
    Integrable g P ∧ ∫ ω, g ω ∂P ≤ B := by
  have hfin : HasFiniteIntegral g P := by
    rw [HasFiniteIntegral, show (fun ω ↦ ‖g ω‖ₑ) = fun ω ↦ ENNReal.ofReal (g ω) from
      funext fun ω ↦ Real.eNorm_eq_ofReal (hg_nn ω)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : Integrable g P := ⟨hg_meas.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hB)

private lemma add_rpow_le_two_rpow_mul {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 1 ≤ p) :
    (u + v) ^ p ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) := by
  have hconv := (convexOn_rpow hp).2 (show u ∈ Ici (0 : ℝ) from hu) (show v ∈ Ici (0 : ℝ) from hv)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hlhs : ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) ^ p = (u + v) ^ p / 2 ^ p := by
    rw [show (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 by ring,
      Real.div_rpow (by linarith) (by norm_num)]
  have hrhs : (1 / 2 : ℝ) * u ^ p + (1 / 2 : ℝ) * v ^ p = (u ^ p + v ^ p) / 2 := by ring
  rw [hlhs, hrhs] at hconv
  have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul := mul_le_mul_of_nonneg_left hconv h2p.le
  rw [mul_div_cancel₀ _ h2p.ne'] at hmul
  refine hmul.trans_eq ?_
  rw [Real.rpow_sub two_pos, Real.rpow_one]; ring

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(lam * t))) (Ioi 0) volume := by
  have hcomp : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(lam * t)) * (lam * t) ^ (p - 1)) (Ioi 0) volume := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (p - 1)) (0 : ℝ) hlam).mpr
      (by simpa using Real.GammaIntegral_convergent hp)
    simpa only [Function.comp_def] using h
  refine IntegrableOn.congr_fun (hcomp.const_mul (lam ^ (p - 1))⁻¹) (fun t ht ↦ ?_)
    measurableSet_Ioi
  have hlam_rpow : lam ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  rw [Real.mul_rpow hlam.le (le_of_lt ht)]
  field_simp [hlam_rpow]

private lemma integrable_and_integral_rpow_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_meas : AEMeasurable f P)
    {a K lam p : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hlam : 0 < lam) (hp : 1 ≤ p)
    (htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | a + x < f ω} ≤ K * Real.exp (-lam * x)) :
    Integrable (fun ω ↦ f ω ^ p) P ∧
      ∫ ω, f ω ^ p ∂P ≤ 2 ^ (p - 1) * (a ^ p + K * Real.Gamma (p + 1) / lam ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let Y : Ω → ℝ := fun ω ↦ max (f ω - a) 0
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ le_max_right _ _
  have hY_meas : AEMeasurable Y P := (hf_meas.sub aemeasurable_const).sup aemeasurable_const
  have hset_eq : ∀ t : ℝ, 0 < t → {ω | t < Y ω} = {ω | a + t < f ω} := fun t ht ↦ by
    ext ω
    simp only [Y, mem_ofPred_eq, lt_max_iff, not_lt.mpr ht.le, or_false, lt_sub_iff_add_lt']
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P ≤
      ENNReal.ofReal (K * Real.Gamma (p + 1) / lam ^ p) := by
    have hmono : ∫⁻ t in Ioi (0 : ℝ), P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (K * (t ^ (p - 1) * Real.exp (-(lam * t)))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      rw [hset_eq t ht, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      calc
        ENNReal.ofReal (P {ω | a + t < f ω}).toReal * ENNReal.ofReal (t ^ (p - 1))
            ≤ ENNReal.ofReal (K * Real.exp (-lam * t)) * ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr; exact htail t ht.le
        _ = ENNReal.ofReal (K * (t ^ (p - 1) * Real.exp (-(lam * t)))) := by
          rw [← ENNReal.ofReal_mul (by positivity), neg_mul]; congr 1; ring
    have hnn_int : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ K * (t ^ (p - 1) * Real.exp (-(lam * t))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htp : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg ht.le _
      positivity
    have hval : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (K * (t ^ (p - 1) * Real.exp (-(lam * t)))) =
        ENNReal.ofReal (K * ((1 / lam) ^ p * Real.Gamma p)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_rpow_mul_exp_neg_mul_Ioi hp_pos hlam).const_mul K) hnn_int,
        integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hp_pos hlam]
    calc
      ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P
          = ENNReal.ofReal p *
              ∫⁻ t in Ioi (0 : ℝ), P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1)) :=
        lintegral_rpow_eq_lintegral_meas_lt_mul P (Eventually.of_forall hY_nn) hY_meas hp_pos
      _ ≤ ENNReal.ofReal p * ENNReal.ofReal (K * ((1 / lam) ^ p * Real.Gamma p)) := by
        gcongr; exact hmono.trans_eq hval
      _ = ENNReal.ofReal (K * Real.Gamma (p + 1) / lam ^ p) := by
        rw [← ENNReal.ofReal_mul hp_pos.le, Real.Gamma_add_one hp_pos.ne', one_div,
          Real.inv_rpow hlam.le]
        congr 1; ring
  obtain ⟨hY_int, hY_le⟩ := integrable_and_integral_le_of_lintegral_ofReal_le
    (fun ω ↦ Real.rpow_nonneg (hY_nn ω) p) (hY_meas.pow_const p) (by positivity) hlint_le
  have hpt : ∀ ω, f ω ^ p ≤ 2 ^ (p - 1) * (a ^ p + Y ω ^ p) := fun ω ↦
    (Real.rpow_le_rpow (hf_nn ω) (by dsimp only [Y]; linarith [le_max_left (f ω - a) 0])
      hp_pos.le).trans (add_rpow_le_two_rpow_mul ha (hY_nn ω) hp)
  have hdom_int : Integrable (fun ω ↦ 2 ^ (p - 1) * (a ^ p + Y ω ^ p)) P :=
    ((integrable_const (a ^ p)).add hY_int).const_mul (2 ^ (p - 1))
  have hf_int : Integrable (fun ω ↦ f ω ^ p) P :=
    hdom_int.mono' (hf_meas.pow_const p).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf_nn ω) p)]; exact hpt ω)
  refine ⟨hf_int, ?_⟩
  calc
    ∫ ω, f ω ^ p ∂P ≤ ∫ ω, 2 ^ (p - 1) * (a ^ p + Y ω ^ p) ∂P :=
      integral_mono hf_int hdom_int hpt
    _ = 2 ^ (p - 1) * (a ^ p + ∫ ω, Y ω ^ p ∂P) := by
      rw [integral_const_mul, integral_add (integrable_const _) hY_int, integral_const,
        probReal_univ, one_smul]
    _ ≤ 2 ^ (p - 1) * (a ^ p + K * Real.Gamma (p + 1) / lam ^ p) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hY_le _) (by positivity)

private lemma integrable_and_integral_exp_mul_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_meas : AEMeasurable f P)
    {a K lam θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) (hθlam : θ < lam)
    (htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | a + x < f ω} ≤ K * Real.exp (-lam * x)) :
    Integrable (fun ω ↦ Real.exp (θ * f ω)) P ∧
      ∫ ω, Real.exp (θ * f ω) ∂P ≤ Real.exp (θ * a) * (1 + K * θ / (lam - θ)) := by
  let Y : Ω → ℝ := fun ω ↦ max (f ω - a) 0
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ le_max_right _ _
  have hY_meas : AEMeasurable Y P := (hf_meas.sub aemeasurable_const).sup aemeasurable_const
  let g : ℝ → ℝ := fun t ↦ θ * Real.exp (θ * t)
  have hftc : ∀ ω, ∫ t in (0 : ℝ)..Y ω, g t = Real.exp (θ * Y ω) - 1 := fun ω ↦ by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (Y ω),
        HasDerivAt (fun s : ℝ ↦ Real.exp (θ * s)) (g t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ θ * s) θ t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul θ
      simpa only [g, mul_comm] using h1.exp
    simpa only [mul_zero, Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      hderiv ((by fun_prop : Continuous g).intervalIntegrable 0 (Y ω))
  have hset_eq : ∀ t : ℝ, 0 < t → {ω | t < Y ω} = {ω | a + t < f ω} := fun t ht ↦ by
    ext ω
    simp only [Y, mem_ofPred_eq, lt_max_iff, not_lt.mpr ht.le, or_false, lt_sub_iff_add_lt']
  have hneg : θ - lam < 0 := sub_neg.mpr hθlam
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y ω) - 1) ∂P ≤
      ENNReal.ofReal (K * θ / (lam - θ)) := by
    have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul P (Eventually.of_forall hY_nn) hY_meas
      (fun t _ ↦ (by fun_prop : Continuous g).intervalIntegrable 0 t)
      (Eventually.of_forall fun t ↦ by dsimp only [g]; positivity)
    simp only [hftc] at hlayer
    have hmono : ∫⁻ t in Ioi (0 : ℝ), P {ω | t < Y ω} * ENNReal.ofReal (g t) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((K * θ) * Real.exp ((θ - lam) * t)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      rw [hset_eq t ht, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      calc
        ENNReal.ofReal (P {ω | a + t < f ω}).toReal * ENNReal.ofReal (g t)
            ≤ ENNReal.ofReal (K * Real.exp (-lam * t)) * ENNReal.ofReal (g t) := by
          gcongr; exact htail t ht.le
        _ = ENNReal.ofReal ((K * θ) * Real.exp ((θ - lam) * t)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [g]
          rw [show K * Real.exp (-lam * t) * (θ * Real.exp (θ * t)) =
              (K * θ) * (Real.exp (-lam * t) * Real.exp (θ * t)) by ring, ← Real.exp_add]
          congr 2; ring
    have hval : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((K * θ) * Real.exp ((θ - lam) * t)) =
        ENNReal.ofReal (K * θ / (lam - θ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_exp_mul_Ioi hneg 0).const_mul (K * θ))
        (Eventually.of_forall fun _ ↦ by positivity),
        integral_const_mul, integral_exp_mul_Ioi hneg 0]
      congr 1
      have hne : lam - θ ≠ 0 := (sub_pos.mpr hθlam).ne'
      simp only [mul_zero, Real.exp_zero]
      field_simp [hne, hneg.ne]; ring
    exact hlayer.le.trans (hmono.trans_eq hval)
  obtain ⟨hsub_int, hsub_le⟩ := integrable_and_integral_le_of_lintegral_ofReal_le
    (fun ω ↦ sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ.le (hY_nn ω))))
    ((Real.continuous_exp.measurable.comp_aemeasurable (hY_meas.const_mul θ)).sub
      aemeasurable_const)
    (div_nonneg (by positivity) (sub_pos.mpr hθlam).le) hlint_le
  have hYexp_int : Integrable (fun ω ↦ Real.exp (θ * Y ω)) P :=
    (hsub_int.add (integrable_const (1 : ℝ))).congr (ae_of_all _ fun ω ↦ by simp)
  have hYexp_le : ∫ ω, Real.exp (θ * Y ω) ∂P ≤ 1 + K * θ / (lam - θ) := by
    have hsum := integral_add hsub_int (integrable_const (1 : ℝ))
    simp only [sub_add_cancel, integral_const, probReal_univ, one_smul] at hsum
    linarith
  have hpt : ∀ ω, Real.exp (θ * f ω) ≤ Real.exp (θ * a) * Real.exp (θ * Y ω) := fun ω ↦ by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by dsimp only [Y]; linarith [le_max_left (f ω - a) 0]) hθ.le)
  have hdom_int := hYexp_int.const_mul (Real.exp (θ * a))
  have hf_exp_int : Integrable (fun ω ↦ Real.exp (θ * f ω)) P :=
    hdom_int.mono'
      (Real.continuous_exp.measurable.comp_aemeasurable (hf_meas.const_mul θ)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  refine ⟨hf_exp_int, ?_⟩
  calc
    ∫ ω, Real.exp (θ * f ω) ∂P ≤ ∫ ω, Real.exp (θ * a) * Real.exp (θ * Y ω) ∂P :=
      integral_mono hf_exp_int hdom_int hpt
    _ = Real.exp (θ * a) * ∫ ω, Real.exp (θ * Y ω) ∂P := integral_const_mul _ _
    _ ≤ Real.exp (θ * a) * (1 + K * θ / (lam - θ)) :=
      mul_le_mul_of_nonneg_left hYexp_le (Real.exp_pos _).le

/-- **standard Lean axioms KMT tail quantile bound**: for `lam > 0`, `n ≥ 1`, and `0 < δ ≤ K`,
any coupling
satisfying the KMT exponential tail bound exceeds `C * log n + lam⁻¹ * log (K / δ)` with
probability at most `δ`. -/
theorem kmt_tail_quantile_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {C K lam : ℝ} (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
        K * Real.exp (-lam * x))
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδK : δ ≤ K) :
    P.real {ω | C * Real.log (n : ℝ) + lam⁻¹ * Real.log (K / δ) < kmtMaxDeviation X W n ω} ≤
      δ := by
  have hK_pos : 0 < K := lt_of_lt_of_le hδ hδK
  have hx : 0 ≤ lam⁻¹ * Real.log (K / δ) :=
    mul_nonneg (inv_nonneg.mpr hlam.le) (Real.log_nonneg ((one_le_div hδ).mpr hδK))
  refine (htail n hn (lam⁻¹ * Real.log (K / δ)) hx).trans_eq ?_
  rw [show -lam * (lam⁻¹ * Real.log (K / δ)) = -Real.log (K / δ) by field_simp [hlam.ne'],
    Real.exp_neg, Real.exp_log (div_pos hK_pos hδ), inv_div, mul_div_cancel₀ _ hK_pos.ne']

/-- **standard Lean axioms KMT high-probability quantile bound**: for `lam > 0`, `n ≥ 1`, and
`0 < δ ≤ K`,
`1 - δ ≤ P.real {ω | kmtMaxDeviation X W n ω ≤ C * log n + lam⁻¹ * log (K / δ)}`. -/
theorem kmt_quantile_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {C K lam : ℝ} (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
        K * Real.exp (-lam * x))
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδK : δ ≤ K) :
    1 - δ ≤ P.real {ω | kmtMaxDeviation X W n ω ≤
      C * Real.log (n : ℝ) + lam⁻¹ * Real.log (K / δ)} := by
  let A : Set Ω :=
    {ω | kmtMaxDeviation X W n ω ≤ C * Real.log (n : ℝ) + lam⁻¹ * Real.log (K / δ)}
  have hAc : Aᶜ =
      {ω | C * Real.log (n : ℝ) + lam⁻¹ * Real.log (K / δ) < kmtMaxDeviation X W n ω} := by
    ext ω; simp [A, not_le]
  have htail_le : P.real (Aᶜ) ≤ δ := by
    rw [hAc]; exact kmt_tail_quantile_of_tail hlam htail hn hδ hδK
  have hunion : (1 : ℝ) ≤ P.real A + P.real (Aᶜ) := by
    rw [← probReal_univ (μ := P), ← union_compl_self A]
    exact measureReal_union_le A Aᶜ
  linarith

/-- **standard Lean axioms `L^p` moment transfer**: any a.e.-measurable coupling `(X, W)`
satisfying the KMT
exponential tail bound (`C ≥ 0`, `K ≥ 0`, `lam > 0`) satisfies for every `p ≥ 1` and `n ≥ 1` that
`kmtMaxDeviation X W n ^ p` is `P`-integrable with integral at most
`2 ^ (p - 1) * ((C * log n) ^ p + K * Gamma (p + 1) / lam ^ p)`. -/
theorem kmt_integral_rpow_maxDeviation_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P)
    (hW : ∀ k : ℕ, AEMeasurable (W (k : ℝ≥0)) P)
    {C K lam : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
        K * Real.exp (-lam * x))
    {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ kmtMaxDeviation X W n ω ^ p) P ∧
      ∫ ω, kmtMaxDeviation X W n ω ^ p ∂P ≤
        2 ^ (p - 1) * ((C * Real.log (n : ℝ)) ^ p + K * Real.Gamma (p + 1) / lam ^ p) :=
  integrable_and_integral_rpow_le_of_exp_tail (kmtMaxDeviation_nonneg X W n)
    (aemeasurable_kmtMaxDeviation hX hW n)
    (mul_nonneg hC (Real.log_nonneg (by exact_mod_cast hn))) hK hlam hp (htail n hn)

/-- **Under standard Lean axioms, sub-critical exponential-moment transfer**: any a.e.-measurable
coupling `(X, W)`
satisfying the KMT exponential tail bound (`K ≥ 0`) satisfies for every `0 < θ < lam` and `n ≥ 1`
that `exp (θ * kmtMaxDeviation X W n)` is `P`-integrable with integral at most
`n ^ (θ * C) * (1 + K * θ / (lam - θ))`. -/
theorem kmt_integral_exp_mul_maxDeviation_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P)
    (hW : ∀ k : ℕ, AEMeasurable (W (k : ℝ≥0)) P)
    {C K lam : ℝ} (hK : 0 ≤ K)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
        K * Real.exp (-lam * x))
    {θ : ℝ} (hθ : 0 < θ) (hθlam : θ < lam) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ Real.exp (θ * kmtMaxDeviation X W n ω)) P ∧
      ∫ ω, Real.exp (θ * kmtMaxDeviation X W n ω) ∂P ≤
        (n : ℝ) ^ (θ * C) * (1 + K * θ / (lam - θ)) := by
  have hrpow : Real.exp (θ * (C * Real.log (n : ℝ))) = (n : ℝ) ^ (θ * C) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]; congr 1; ring
  simpa only [hrpow] using
    integrable_and_integral_exp_mul_le_of_exp_tail
      (aemeasurable_kmtMaxDeviation hX hW n) hK hθ hθlam (htail n hn)

/-- **Under standard Lean axioms, general normalization transfer**: for any eventually positive
sequence `a : ℕ → ℝ`
with `Real.log n / a n → 0`, any coupling `(X, W)` satisfying the KMT exponential tail bound
satisfies `kmtMaxDeviation X W n ω / a n → 0` almost surely. -/
theorem kmt_ae_tendsto_div_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {C K lam : ℝ} (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
        K * Real.exp (-lam * x))
    {a : ℕ → ℝ} (hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / a n) atTop (𝓝 0))
    (ha : ∀ᶠ n : ℕ in atTop, 0 < a n) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kmtMaxDeviation X W n ω / a n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (C + 2 / lam) * (Real.log (n : ℝ) / a n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlog.const_mul (C + 2 / lam)
  filter_upwards [kmt_ae_eventually_le_mul_log_of_tail hK hlam htail] with ω ⟨N, hN⟩
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [ha] with n han
    exact div_nonneg (kmtMaxDeviation_nonneg X W n ω) han.le
  · filter_upwards [eventually_ge_atTop N, ha] with n hn han
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hN n hn) han.le

/-- **standard Lean axioms LIL-scale transfer**: any coupling `(X, W)` satisfying the KMT
exponential tail
bound satisfies `kmtMaxDeviation X W n ω / √(n * log (log n)) → 0` almost surely. -/
theorem kmt_ae_tendsto_div_sqrt_log_log_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {C K lam : ℝ} (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
        K * Real.exp (-lam * x)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ kmtMaxDeviation X W n ω / Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
      atTop (𝓝 0) := by
  have hll_ge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  have ha_pos : ∀ᶠ n : ℕ in atTop,
      0 < Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1, hll_ge] with n hn hlln
    exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith))
  have hlog_sqrt : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using h0.comp tendsto_natCast_atTop_atTop
  have hlog_lil : Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlog_sqrt
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_ge_atTop 1, hll_ge] with n hn hlln
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hn))
        (Real.sqrt_pos.mpr hnpos) (Real.sqrt_le_sqrt (by nlinarith))
  exact kmt_ae_tendsto_div_of_tail hK hlam htail hlog_lil ha_pos

private lemma integrable_of_lipschitzWith_gaussianReal {L : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith L g) :
    Integrable g (gaussianReal 0 1) := by
  have hid : Integrable (fun y : ℝ ↦ |y|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  refine ((integrable_const |g 0|).add (hid.const_mul (L : ℝ))).mono'
    hg.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hlip : |g y - g 0| ≤ (L : ℝ) * |y| := by
    simpa only [Real.dist_eq, sub_zero] using hg.dist_le_mul y 0
  rw [Real.norm_eq_abs]
  calc
    |g y| = |(g y - g 0) + g 0| := by ring_nf
    _ ≤ |g y - g 0| + |g 0| := abs_add_le _ _
    _ ≤ |g 0| + (L : ℝ) * |y| := by linarith

/-- **Under standard Lean axioms, quantitative Wasserstein-1 / Lipschitz-test CLT transfer**: for
any coupling
`(X, W)` of an a.e.-measurable sequence `X` with a standard Brownian motion `W` satisfying the KMT
exponential tail bound (`C ≥ 0`, `K ≥ 0`, `lam > 0`), and every `L`-Lipschitz `g : ℝ → ℝ` and
`n ≥ 1`,
`|∫ ω, g (S_n ω / √n) ∂P - ∫ y, g y ∂gaussianReal 0 1| ≤ L * (C * log n + K / lam) / √n`. -/
theorem kmt_abs_integral_lipschitz_sub_gaussian_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P)
    (hW : IsBrownianReal W P)
    {C K lam : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
        K * Real.exp (-lam * x))
    {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g) {n : ℕ} (hn : 1 ≤ n) :
    |∫ ω, g (kmtPartialSum X n ω / Real.sqrt (n : ℝ)) ∂P -
        ∫ y, g y ∂gaussianReal 0 1| ≤
      (L : ℝ) * (C * Real.log (n : ℝ) + K / lam) / Real.sqrt (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hZ_law : HasLaw (fun ω ↦ W (n : ℝ≥0) ω / Real.sqrt (n : ℝ)) (gaussianReal 0 1) P := by
    have hvar_eq : (n : ℝ≥0) / NNReal.mk (Real.sqrt (n : ℝ) ^ 2) (sq_nonneg _) = 1 := by
      apply NNReal.eq
      simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mk, Real.sq_sqrt hnpos.le,
        NNReal.coe_one, div_self hnpos.ne']
    simpa only [zero_div, hvar_eq] using
      gaussianReal_div_const (hW.hasLaw_eval (n : ℝ≥0)) (Real.sqrt (n : ℝ))
  have hgW_int : Integrable (fun ω ↦ g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ))) P :=
    hZ_law.integrable_comp (integrable_of_lipschitzWith_gaussianReal hg)
  have hZ_eq : ∫ ω, g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ)) ∂P = ∫ y, g y ∂gaussianReal 0 1 :=
    hZ_law.integral_comp hg.continuous.aestronglyMeasurable
  obtain ⟨hM_int, hM_le⟩ := kmt_integral_maxDeviation_le_of_tail hX
    (fun k ↦ hW.aemeasurable (k : ℝ≥0)) hC hK hlam htail n hn
  have hdiff_le : ∀ ω,
      |g (kmtPartialSum X n ω / Real.sqrt (n : ℝ)) - g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ))| ≤
        ((L : ℝ) / Real.sqrt (n : ℝ)) * kmtMaxDeviation X W n ω := fun ω ↦ by
    have hlip :
        |g (kmtPartialSum X n ω / Real.sqrt (n : ℝ)) - g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ))| ≤
          (L : ℝ) * (|kmtPartialSum X n ω - W (n : ℝ≥0) ω| / Real.sqrt (n : ℝ)) := by
      simpa only [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hsqrt_pos] using
        hg.dist_le_mul (kmtPartialSum X n ω / Real.sqrt (n : ℝ))
          (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ))
    calc
      |g (kmtPartialSum X n ω / Real.sqrt (n : ℝ)) - g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ))|
          ≤ ((L : ℝ) / Real.sqrt (n : ℝ)) * |kmtPartialSum X n ω - W (n : ℝ≥0) ω| := by
        linarith [show (L : ℝ) * (|kmtPartialSum X n ω - W (n : ℝ≥0) ω| / Real.sqrt (n : ℝ)) =
          ((L : ℝ) / Real.sqrt (n : ℝ)) * |kmtPartialSum X n ω - W (n : ℝ≥0) ω| by ring]
      _ ≤ ((L : ℝ) / Real.sqrt (n : ℝ)) * kmtMaxDeviation X W n ω :=
        mul_le_mul_of_nonneg_left (abs_sub_le_kmtMaxDeviation X W le_rfl ω) (by positivity)
  have hgS_int : Integrable (fun ω ↦ g (kmtPartialSum X n ω / Real.sqrt (n : ℝ))) P := by
    refine (hgW_int.norm.add (hM_int.const_mul ((L : ℝ) / Real.sqrt (n : ℝ)))).mono'
      (hg.continuous.measurable.comp_aemeasurable
        ((aemeasurable_kmtPartialSum hX n).div_const _)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
    have htri : |g (kmtPartialSum X n ω / Real.sqrt (n : ℝ))| ≤
        |g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ))| +
          |g (kmtPartialSum X n ω / Real.sqrt (n : ℝ)) -
            g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ))| := by
      simpa only [add_sub_cancel] using abs_add_le
        (g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ)))
        (g (kmtPartialSum X n ω / Real.sqrt (n : ℝ)) - g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ)))
    linarith [hdiff_le ω]
  calc
    |∫ ω, g (kmtPartialSum X n ω / Real.sqrt (n : ℝ)) ∂P - ∫ y, g y ∂gaussianReal 0 1|
        = |∫ ω, (g (kmtPartialSum X n ω / Real.sqrt (n : ℝ)) -
            g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ))) ∂P| := by
      rw [← hZ_eq, ← integral_sub hgS_int hgW_int]
    _ ≤ ∫ ω, |g (kmtPartialSum X n ω / Real.sqrt (n : ℝ)) -
          g (W (n : ℝ≥0) ω / Real.sqrt (n : ℝ))| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((L : ℝ) / Real.sqrt (n : ℝ)) * kmtMaxDeviation X W n ω ∂P :=
      integral_mono (hgS_int.sub hgW_int).norm
        (hM_int.const_mul ((L : ℝ) / Real.sqrt (n : ℝ))) hdiff_le
    _ = ((L : ℝ) / Real.sqrt (n : ℝ)) * ∫ ω, kmtMaxDeviation X W n ω ∂P := integral_const_mul _ _
    _ ≤ ((L : ℝ) / Real.sqrt (n : ℝ)) * (C * Real.log (n : ℝ) + K / lam) :=
      mul_le_mul_of_nonneg_left hM_le (by positivity)
    _ = (L : ℝ) * (C * Real.log (n : ℝ) + K / lam) / Real.sqrt (n : ℝ) := by ring

/-- **Under standard Lean axioms, step-process uniform deviation bound**: for every `n : ℕ` and `t
∈ [0, 1]`,
`|kmtPartialSum X ⌊(n : ℝ) * t⌋₊ ω - W ((⌊(n : ℝ) * t⌋₊ : ℕ) : ℝ≥0) ω| ≤
  kmtMaxDeviation X W n ω`. -/
theorem kmt_step_process_sup_le {Ω : Type*} (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    |kmtPartialSum X ⌊(n : ℝ) * t⌋₊ ω - W ((⌊(n : ℝ) * t⌋₊ : ℕ) : ℝ≥0) ω| ≤
      kmtMaxDeviation X W n ω :=
  abs_sub_le_kmtMaxDeviation X W (Nat.floor_le_of_le (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n))) ω

private lemma kmt_tail_standardized_of_scaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} {m σ C K lam : ℝ} (hσ : 0 < σ)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x <
          kmtMaxDeviation (fun j ω' ↦ X j ω' - m) (fun t ω' ↦ σ * W t ω') n ω} ≤
        K * Real.exp (-lam * x)) :
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | (C / σ) * Real.log (n : ℝ) + x <
          kmtMaxDeviation (fun j ω' ↦ (X j ω' - m) / σ) W n ω} ≤
        K * Real.exp (-(lam * σ) * x) := by
  intro n hn x hx
  have hdev : ∀ ω, kmtMaxDeviation (fun j ω' ↦ X j ω' - m) (fun t ω' ↦ σ * W t ω') n ω =
      σ * kmtMaxDeviation (fun j ω' ↦ (X j ω' - m) / σ) W n ω := fun ω ↦ by
    have heq : (fun j ω' ↦ X j ω' - m) = fun j ω' ↦ σ * ((X j ω' - m) / σ) := by
      ext j ω'; exact (mul_div_cancel₀ _ hσ.ne').symm
    rw [heq, kmtMaxDeviation_const_mul hσ.le]
  have hset : {ω | (C / σ) * Real.log (n : ℝ) + x <
        kmtMaxDeviation (fun j ω' ↦ (X j ω' - m) / σ) W n ω} =
      {ω | C * Real.log (n : ℝ) + σ * x <
        kmtMaxDeviation (fun j ω' ↦ X j ω' - m) (fun t ω' ↦ σ * W t ω') n ω} := by
    ext ω; simp only [mem_ofPred_eq, hdev ω]
    constructor <;> intro h
    · have h' := mul_lt_mul_of_pos_left h hσ
      rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hσ.ne'] at h'
    · refine lt_of_mul_lt_mul_left ?_ hσ.le
      rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hσ.ne']
  rw [hset, show -(lam * σ) * x = -lam * (σ * x) by ring]
  exact htail n hn (σ * x) (mul_nonneg hσ.le hx)

end StandardAxiomsTransfers

/-! ### standard Lean axioms Cramér exponential-moment bridges -/

section CramerBridges

private lemma integrable_exp_abs_of_integrable_exp_mul {ν : Measure ℝ} {t₀ : ℝ}
    (hpos : Integrable (fun x : ℝ ↦ Real.exp (t₀ * x)) ν)
    (hneg : Integrable (fun x : ℝ ↦ Real.exp (-t₀ * x)) ν) :
    Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν := by
  refine (hpos.add hneg).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-t₀ * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t₀ * x)]

/-- **standard Lean axioms Cramér bridge for bounded-support measures**: if `|x| ≤ B` holds
`ν`-a.e. under a
finite measure `ν` on `ℝ`, then `exp (t₀ * |x|)` is `ν`-integrable for every `t₀ > 0`. -/
theorem integrable_exp_abs_of_ae_abs_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    {B : ℝ} (hB : ∀ᵐ x ∂ν, |x| ≤ B) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν := by
  refine (integrable_const (Real.exp (t₀ * B))).mono' (by fun_prop) ?_
  filter_upwards [hB] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht₀.le)

/-- **standard Lean axioms Cramér bridge for sub-Gaussian laws**: if `HasSubgaussianMGF id c
ν`, then
`exp (t₀ * |x|)` is `ν`-integrable for every `t₀ : ℝ` (in particular every `t₀ > 0`). -/
theorem integrable_exp_abs_of_hasSubgaussianMGF {ν : Measure ℝ} {c : ℝ≥0}
    (hsg : HasSubgaussianMGF id c ν) (t₀ : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν :=
  integrable_exp_abs_of_integrable_exp_mul (hsg.integrable_exp_mul t₀)
    (hsg.integrable_exp_mul (-t₀))

/-- **standard Lean axioms Cramér bridge for two-sided sub-gamma laws**: if
`HasTwoSidedSubGammaMGF id v c ν`,
then there exists `t₀ > 0` such that `exp (t₀ * |x|)` is `ν`-integrable. -/
theorem integrable_exp_abs_of_hasTwoSidedSubGammaMGF {ν : Measure ℝ} {v c : ℝ≥0}
    (hsg : HasTwoSidedSubGammaMGF id v c ν) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν := by
  let t₀ : ℝ := 1 / (2 * ((c : ℝ) + 1))
  have ht₀ : 0 < t₀ := by dsimp only [t₀]; positivity
  have hct : (c : ℝ) * |t₀| < 1 := by
    rw [abs_of_pos ht₀]; dsimp only [t₀]
    rw [mul_one_div, div_lt_one (by positivity)]; linarith [c.coe_nonneg]
  exact ⟨t₀, ht₀, integrable_exp_abs_of_integrable_exp_mul
    (hsg.integrable_exp_mul hct) (hsg.integrable_exp_mul (by rwa [abs_neg]))⟩

end CramerBridges

/-! ### KMT moment, quantile, LIL, and quantitative CLT corollaries -/

section KmtCorollaries

/-- **High-probability KMT quantile coupling.**
Under the KMT hypotheses, there exist `C, K, lam > 0` and a coupling `(X, W)` such that for every
`n ≥ 1` and `0 < δ ≤ K`, the maximal deviation exceeds `C * log n + lam⁻¹ * log (K / δ)` with
probability at most `δ` and stays within it with probability at least `1 - δ`. -/
theorem komlos_major_tusnady_quantile
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧ (∀ k, HasLaw (X k) ν P) ∧ IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ K →
          P.real {ω | C * Real.log (n : ℝ) + lam⁻¹ * Real.log (K / δ) <
            kmtMaxDeviation X W n ω} ≤ δ ∧
          1 - δ ≤ P.real {ω | kmtMaxDeviation X W n ω ≤
            C * Real.log (n : ℝ) + lam⁻¹ * Real.log (K / δ)} := by
  obtain ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling hmean hvar ht₀ hexp
  exact ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW,
    fun _ hn _ hδ hδK ↦ ⟨kmt_tail_quantile_of_tail hlam hkmt hn hδ hδK,
      kmt_quantile_of_tail hlam hkmt hn hδ hδK⟩⟩

/-- **`L^p` moment bounds for the KMT maximal coupling deviation.**
Under the KMT hypotheses, there exist `C, K, lam > 0` and a coupling `(X, W)` such that
simultaneously for every `p ≥ 1` and `n ≥ 1`, `kmtMaxDeviation X W n ^ p` is integrable with
integral at most `2 ^ (p - 1) * ((C * log n) ^ p + K * Gamma (p + 1) / lam ^ p)`. -/
theorem komlos_major_tusnady_integral_rpow_maxDeviation_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧ (∀ k, HasLaw (X k) ν P) ∧ IsBrownianReal W P ∧
        ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ, 1 ≤ n →
          Integrable (fun ω ↦ kmtMaxDeviation X W n ω ^ p) P ∧
            ∫ ω, kmtMaxDeviation X W n ω ^ p ∂P ≤
              2 ^ (p - 1) *
                ((C * Real.log (n : ℝ)) ^ p + K * Real.Gamma (p + 1) / lam ^ p) := by
  obtain ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling hmean hvar ht₀ hexp
  exact ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW,
    fun _ hp _ hn ↦ kmt_integral_rpow_maxDeviation_le_of_tail
      (fun j ↦ (hX_law j).aemeasurable) (fun k ↦ hW.aemeasurable (k : ℝ≥0))
      hC.le hK.le hlam hkmt hp hn⟩

/-- **Sub-critical exponential moment bounds for the KMT maximal coupling deviation.**
Under the KMT hypotheses, there exist `C, K, lam > 0` and a coupling `(X, W)` such that
simultaneously for every `0 < θ < lam` and `n ≥ 1`, `exp (θ * kmtMaxDeviation X W n)` is integrable
with integral at most `n ^ (θ * C) * (1 + K * θ / (lam - θ))`. -/
theorem komlos_major_tusnady_integral_exp_mul_maxDeviation_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧ (∀ k, HasLaw (X k) ν P) ∧ IsBrownianReal W P ∧
        ∀ θ : ℝ, 0 < θ → θ < lam → ∀ n : ℕ, 1 ≤ n →
          Integrable (fun ω ↦ Real.exp (θ * kmtMaxDeviation X W n ω)) P ∧
            ∫ ω, Real.exp (θ * kmtMaxDeviation X W n ω) ∂P ≤
              (n : ℝ) ^ (θ * C) * (1 + K * θ / (lam - θ)) := by
  obtain ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling hmean hvar ht₀ hexp
  exact ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW,
    fun _ hθ hθlam _ hn ↦ kmt_integral_exp_mul_maxDeviation_le_of_tail
      (fun j ↦ (hX_law j).aemeasurable) (fun k ↦ hW.aemeasurable (k : ℝ≥0))
      hK.le hkmt hθ hθlam hn⟩

/-- **LIL-scale `o(√(n log log n))` almost-sure KMT strong coupling.**
Under the KMT hypotheses, there exists a coupling `(X, W)` such that almost surely
`kmtMaxDeviation X W n ω / √(n * log (log n)) → 0`. -/
theorem komlos_major_tusnady_ae_tendsto_div_sqrt_log_log
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
      iIndepFun X P ∧ (∀ k, HasLaw (X k) ν P) ∧ IsBrownianReal W P ∧
      ∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ ↦ kmtMaxDeviation X W n ω / Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
        atTop (𝓝 0) := by
  obtain ⟨_, K, lam, _, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling hmean hvar ht₀ hexp
  exact ⟨Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW,
    kmt_ae_tendsto_div_sqrt_log_log_of_tail hK.le hlam hkmt⟩

private lemma hasLaw_kmtPartialSum_div_sqrt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P) (hX_law : ∀ k, HasLaw (X k) ν P)
    (n : ℕ) :
    HasLaw (fun ω ↦ kmtPartialSum X n ω / Real.sqrt (n : ℝ))
      ((Measure.pi fun _ : Fin n ↦ ν).map
        (fun v : Fin n → ℝ ↦ (∑ i : Fin n, v i) / Real.sqrt (n : ℝ))) P := by
  have hfin_indep : iIndepFun (fun i : Fin n ↦ X i.1) P := hX_indep.precomp Fin.val_injective
  have hmap_pi : P.map (fun ω (i : Fin n) ↦ X i.1 ω) = Measure.pi fun _ : Fin n ↦ ν := by
    have hpi := hfin_indep.map_fun_eq_pi_map (fun i : Fin n ↦ (hX_law i.1).aemeasurable)
    rw [hpi]
    congr 1; funext i; exact (hX_law i.1).map_eq
  let φ : (Fin n → ℝ) → ℝ := fun v ↦ (∑ i : Fin n, v i) / Real.sqrt (n : ℝ)
  have hφ_meas : Measurable φ :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _
  have hpi_law : HasLaw (fun ω (i : Fin n) ↦ X i.1 ω) (Measure.pi fun _ : Fin n ↦ ν) P :=
    ⟨AEMeasurable.of_eval fun i ↦ (hX_law i.1).aemeasurable, hmap_pi⟩
  have hcomp := (⟨hφ_meas.aemeasurable, rfl⟩ : HasLaw φ _ _).comp hpi_law
  have heq : (φ ∘ fun ω (i : Fin n) ↦ X i.1 ω) =
      fun ω ↦ kmtPartialSum X n ω / Real.sqrt (n : ℝ) := by
    ext ω
    simp only [Function.comp_def, φ, kmtPartialSum_def]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) n]
  rwa [heq] at hcomp

/-- **Quantitative `O(log n / √n)` Lipschitz / Wasserstein-1 CLT rate via KMT.**
Under the KMT hypotheses on `ν`, there exist constants `C, K, lam > 0` depending only on `ν` such
that for *every* probability space `(Ω, P)` carrying an i.i.d. sequence `X` with law `ν`, every
`L`-Lipschitz test function `g : ℝ → ℝ`, and every `n ≥ 1`,
`|∫ ω, g (S_n ω / √n) ∂P - ∫ y, g y ∂gaussianReal 0 1| ≤ L * (C * log n + K / lam) / √n`. -/
theorem komlos_major_tusnady_lipschitz_clt_rate.{u}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ},
        iIndepFun X P → (∀ k, HasLaw (X k) ν P) →
        ∀ {L : ℝ≥0} {g : ℝ → ℝ}, LipschitzWith L g →
          ∀ n : ℕ, 1 ≤ n →
            |∫ ω, g (kmtPartialSum X n ω / Real.sqrt (n : ℝ)) ∂P -
                ∫ y, g y ∂gaussianReal 0 1| ≤
              (L : ℝ) * (C * Real.log (n : ℝ) + K / lam) / Real.sqrt (n : ℝ) := by
  obtain ⟨C, K, lam, hC, hK, hlam, Ω₀, mΩ₀, P₀, hP₀, X₀, W₀,
      hX₀_indep, hX₀_law, hW₀, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling hmean hvar ht₀ hexp
  refine ⟨C, K, lam, hC, hK, hlam, fun {Ω} _ {P} _ {X} hX_indep hX_law {L} {g} hg n hn ↦ ?_⟩
  have h1 := (hasLaw_kmtPartialSum_div_sqrt_eq hX_indep hX_law n).integral_comp
    hg.continuous.aestronglyMeasurable
  have h2 := (hasLaw_kmtPartialSum_div_sqrt_eq hX₀_indep hX₀_law n).integral_comp
    hg.continuous.aestronglyMeasurable
  simp only [Function.comp_def] at h1 h2
  rw [h1, ← h2]
  exact kmt_abs_integral_lipschitz_sub_gaussian_le_of_tail
    (fun j ↦ (hX₀_law j).aemeasurable) hW₀ hC.le hK.le hlam hkmt hg hn

/-- **Almost-sure `O(log n)` KMT strong coupling for general positive-variance laws.**
For any probability measure `ν` on `ℝ` with `0 < Var[id; ν]` and a finite exponential moment,
letting `m = ∫ x, x ∂ν` and `σ = √Var[id; ν]`, there exist `C, K, lam > 0` and a coupling `(X, W)`
satisfying both the KMT exponential tail bound and the almost-sure `(C + 2 / lam) * log n` bound
for `kmtMaxDeviation (fun j ω ↦ X j ω - m) (fun t ω ↦ σ * W t ω)`. -/
theorem komlos_major_tusnady_of_variance_pos_ae_eventually_le_mul_log
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hvar : 0 < Var[id; ν])
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    let m : ℝ := ∫ x, x ∂ν
    let σ : ℝ := Real.sqrt Var[id; ν]
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧ (∀ k, HasLaw (X k) ν P) ∧ IsBrownianReal W P ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x <
              kmtMaxDeviation (fun j ω' ↦ X j ω' - m) (fun t ω' ↦ σ * W t ω') n ω} ≤
            K * Real.exp (-lam * x)) ∧
        ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
          kmtMaxDeviation (fun j ω' ↦ X j ω' - m) (fun t ω' ↦ σ * W t ω') n ω ≤
            (C + 2 / lam) * Real.log (n : ℝ) := by
  intro m σ
  obtain ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling_of_variance_pos hvar ht₀ hexp
  exact ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt,
    kmt_ae_eventually_le_mul_log_of_tail hK.le hlam hkmt⟩

/-- **`L¹` expected maximal deviation bound for general positive-variance laws.**
For any probability measure `ν` on `ℝ` with `0 < Var[id; ν]` and a finite exponential moment,
letting `m = ∫ x, x ∂ν` and `σ = √Var[id; ν]`, there exist `C, K, lam > 0` and a coupling `(X, W)`
satisfying both the KMT exponential tail bound and the `L¹` bound
`∫ ω, kmtMaxDeviation (X - m) (σ * W) n ω ∂P ≤ C * log n + K / lam` for all `n ≥ 1`. -/
theorem komlos_major_tusnady_of_variance_pos_integral_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hvar : 0 < Var[id; ν])
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    let m : ℝ := ∫ x, x ∂ν
    let σ : ℝ := Real.sqrt Var[id; ν]
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧ (∀ k, HasLaw (X k) ν P) ∧ IsBrownianReal W P ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x <
              kmtMaxDeviation (fun j ω' ↦ X j ω' - m) (fun t ω' ↦ σ * W t ω') n ω} ≤
            K * Real.exp (-lam * x)) ∧
        ∀ n : ℕ, 1 ≤ n →
          Integrable
              (kmtMaxDeviation (fun j ω' ↦ X j ω' - m) (fun t ω' ↦ σ * W t ω') n) P ∧
            ∫ ω, kmtMaxDeviation (fun j ω' ↦ X j ω' - m) (fun t ω' ↦ σ * W t ω') n ω ∂P ≤
              C * Real.log (n : ℝ) + K / lam := by
  intro m σ
  obtain ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling_of_variance_pos hvar ht₀ hexp
  exact ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt,
    kmt_integral_maxDeviation_le_of_tail
      (fun j ↦ (hX_law j).aemeasurable.sub aemeasurable_const)
      (fun k ↦ (hW.aemeasurable (k : ℝ≥0)).const_mul σ) hC.le hK.le hlam hkmt⟩

end KmtCorollaries

/-! ### KMT specializations for canonical probability distributions -/

section KmtDistributionSpecializations

/-- **KMT strong coupling for bounded-support mean-0, variance-1 laws.** -/
theorem komlos_major_tusnady_of_ae_abs_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) {B : ℝ} (hB : ∀ᵐ x ∂ν, |x| ≤ B) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧ (∀ k, HasLaw (X k) ν P) ∧ IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
            K * Real.exp (-lam * x) :=
  komlos_major_tusnady_strong_coupling hmean hvar one_pos
    (integrable_exp_abs_of_ae_abs_le hB one_pos)

/-- **KMT strong coupling for unit-variance sub-Gaussian laws.**
Note that `HasSubgaussianMGF id c ν` automatically implies `∫ x, x ∂ν = 0` and finite exponential
moments of all orders. -/
theorem komlos_major_tusnady_of_hasSubgaussianMGF
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ≥0} (hsg : HasSubgaussianMGF id c ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧ (∀ k, HasLaw (X k) ν P) ∧ IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
            K * Real.exp (-lam * x) :=
  komlos_major_tusnady_strong_coupling hsg.hasTwoSidedSubGammaMGF.integral_eq_zero hvar one_pos
    (integrable_exp_abs_of_hasSubgaussianMGF hsg 1)

/-- **KMT strong coupling for unit-variance two-sided sub-gamma laws.**
Note that `HasTwoSidedSubGammaMGF id v c ν` automatically implies `∫ x, x ∂ν = 0` and a finite
exponential moment in a neighborhood of `0`. -/
theorem komlos_major_tusnady_of_hasTwoSidedSubGammaMGF
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {v c : ℝ≥0} (hsg : HasTwoSidedSubGammaMGF id v c ν) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧ (∀ k, HasLaw (X k) ν P) ∧ IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
            K * Real.exp (-lam * x) := by
  obtain ⟨t₀, ht₀, hexp⟩ := integrable_exp_abs_of_hasTwoSidedSubGammaMGF hsg
  exact komlos_major_tusnady_strong_coupling hsg.integral_eq_zero hvar ht₀ hexp

/-- **KMT strong coupling for standardized Bernoulli random walks.**
For every success probability `p ∈ (0, 1)`, there exist `C, K, lam > 0` and a coupling of i.i.d.
real-valued Bernoulli(`p`) variables `X` (`bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0.le, hp1.le⟩`) with a
standard Brownian motion `W` such that the standardized partial-sum deviation
`kmtMaxDeviation (fun j ω ↦ (X j ω - p) / √(p * (1 - p))) W n` satisfies the KMT exponential tail
bound for all `n ≥ 1` and `x ≥ 0`. -/
theorem komlos_major_tusnady_bernoulli {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0.le, hp1.le⟩) P) ∧
        IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x <
              kmtMaxDeviation (fun j ω' ↦ (X j ω' - p) / Real.sqrt (p * (1 - p))) W n ω} ≤
            K * Real.exp (-lam * x) := by
  let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have hmean : ∫ x, x ∂bernoulliMeasure (1 : ℝ) 0 pI = p :=
    TauCeti.Probability.integral_id_bernoulliMeasure pI
  have hvar_eq : Var[id; bernoulliMeasure (1 : ℝ) 0 pI] = p * (1 - p) :=
    TauCeti.Probability.variance_id_bernoulliMeasure pI
  have hvar_pos : 0 < Var[id; bernoulliMeasure (1 : ℝ) 0 pI] := by
    rw [hvar_eq]; exact mul_pos hp0 (sub_pos.mpr hp1)
  have hσ : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))
  obtain ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling_of_variance_pos hvar_pos one_pos
      (integrable_bernoulliMeasure (1 : ℝ) 0 pI _)
  simp only [hmean, hvar_eq] at hkmt
  exact ⟨C / Real.sqrt (p * (1 - p)), K, lam * Real.sqrt (p * (1 - p)),
    div_pos hC hσ, hK, mul_pos hlam hσ, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW,
    kmt_tail_standardized_of_scaled hσ hkmt⟩

/-- **KMT strong coupling for standardized Poisson random walks.**
For every rate `r : ℝ≥0` with `0 < r`, there exist `C, K, lam > 0` and a coupling of i.i.d.
real-valued Poisson(`r`) variables `X` (`(poissonMeasure r).map (Nat.cast : ℕ → ℝ)`) with a
standard Brownian motion `W` such that the standardized partial-sum deviation
`kmtMaxDeviation (fun j ω ↦ (X j ω - r) / √r) W n` satisfies the KMT exponential tail bound for
all `n ≥ 1` and `x ≥ 0`. -/
theorem komlos_major_tusnady_poisson {r : ℝ≥0} (hr : 0 < r) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P) ∧
        IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x <
              kmtMaxDeviation (fun j ω' ↦ (X j ω' - (r : ℝ)) / Real.sqrt (r : ℝ)) W n ω} ≤
            K * Real.exp (-lam * x) := by
  have hmean : ∫ x, x ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = (r : ℝ) :=
    TauCeti.Probability.integral_id_map_cast_poissonMeasure r
  have hvar_eq : Var[id; (poissonMeasure r).map (Nat.cast : ℕ → ℝ)] = (r : ℝ) :=
    TauCeti.Probability.variance_id_map_cast_poissonMeasure r
  have hvar_pos : 0 < Var[id; (poissonMeasure r).map (Nat.cast : ℕ → ℝ)] := by
    rw [hvar_eq]; exact NNReal.coe_pos.mpr hr
  have hσ : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hr)
  have hexp : Integrable (fun x : ℝ ↦ Real.exp (1 * |x|))
      ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
    integrable_exp_abs_of_integrable_exp_mul
      (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r 1)
      (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r (-1))
  obtain ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling_of_variance_pos hvar_pos one_pos hexp
  simp only [hmean, hvar_eq] at hkmt
  exact ⟨C / Real.sqrt (r : ℝ), K, lam * Real.sqrt (r : ℝ),
    div_pos hC hσ, hK, mul_pos hlam hσ, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW,
    kmt_tail_standardized_of_scaled hσ hkmt⟩

end KmtDistributionSpecializations

end ProbabilityTheory
