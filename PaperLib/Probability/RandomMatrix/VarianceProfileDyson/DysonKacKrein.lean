module

public import PaperLib.Probability.RandomMatrix.VarianceProfileDyson.BipartiteDyson
public import PaperLib.Probability.SpikedSampleCovariance.CompanionStieltjes
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Kac--Krein Representation, Derivatives, Trace Duality, and Marchenko--Pastur Reductions

Establishes the spectral-measure, complex-analytic, trace-duality, and Marchenko--Pastur
reduction properties of the canonical bipartite Dyson solution
`(dysonRightEntry γ z, dysonLeftEntry γ z)` on the cut complex plane `ℂ \ [0, ∞)`
(`TauCeti.extNonnegReals`):

* Kac--Krein Stieltjes classification `TauCeti.IsKacKreinStieltjes`, nonnegative-half-line
  representing probability measures `ProbabilityTheory.dysonRightNNMeasure` and
  `ProbabilityTheory.dysonLeftNNMeasure`, real-line Borel probability measures
  `ProbabilityTheory.dysonRightMeasure`, `ProbabilityTheory.dysonLeftMeasure`,
  `ProbabilityTheory.dysonRightAvgMeasure`, and `ProbabilityTheory.dysonLeftAvgMeasure`
  supported on `[0, ∞)`, resolvent-transform representations across `ℂ \ [0, ∞)`, and
  Stieltjes uniqueness `ProbabilityTheory.eq_dysonRightMeasure_of_resolventTransform_eq`.
* Cut-plane entrywise and Euclidean operator-norm bounds `‖T_p(z)‖ ≤ nonnegDist(z)⁻¹` and
  `‖T̃_n(z)‖ ≤ nonnegDist(z)⁻¹`, `k`-th complex derivative integral formulas
  `iteratedDeriv_dysonRightEntry_eq_integral`, matrix derivatives `hasDerivAt_dysonRightSol`
  and `deriv_dysonRightSol_eq_diagonal`, negative-real-axis derivative positivity, and
  high-regularization `λ → +∞` limits including `λ² T_p^{(j)′}(-λ) → 1`.
* Exact Dyson trace dualities `(-z)(Tr[T̃_n(z)] - Tr[T_p(z)]) = n - p` and
  `(-z)²(Tr[T̃_n'(z)] - Tr[T_p'(z)]) = n - p`.
* Quasi-doubly-stochastic variance-profile reduction to `marchenkoPasturMeasure` and
  `companionMPStieltjes`, together with explicit zero-profile and all-ones witnesses.

## Main declarations

* `ProbabilityTheory.isKacKreinStieltjes_dysonRightEntry`,
  `ProbabilityTheory.isKacKreinStieltjes_dysonLeftEntry`,
  `ProbabilityTheory.exists_representsKacKreinStieltjes_dysonRightEntry`,
  `ProbabilityTheory.exists_representsKacKreinStieltjes_dysonLeftEntry`,
  `ProbabilityTheory.dysonRightMeasure`, `ProbabilityTheory.dysonLeftMeasure`,
  `ProbabilityTheory.dysonRightAvgMeasure`, `ProbabilityTheory.dysonLeftAvgMeasure`,
  `ProbabilityTheory.dysonRightEntry_eq_resolventTransform`,
  `ProbabilityTheory.dysonLeftEntry_eq_resolventTransform`,
  `ProbabilityTheory.trace_dysonRightSol_eq_resolventTransform`,
  `ProbabilityTheory.trace_dysonLeftSol_eq_resolventTransform`,
  `ProbabilityTheory.eq_dysonRightMeasure_of_resolventTransform_eq`,
  `ProbabilityTheory.eq_dysonLeftMeasure_of_resolventTransform_eq`.
* `ProbabilityTheory.norm_dysonRightEntry_le`, `ProbabilityTheory.norm_dysonLeftEntry_le`,
  `ProbabilityTheory.l2_opNorm_dysonRightSol_le`, `ProbabilityTheory.l2_opNorm_dysonLeftSol_le`,
  `ProbabilityTheory.iteratedDeriv_dysonRightEntry_eq_integral`,
  `ProbabilityTheory.iteratedDeriv_dysonLeftEntry_eq_integral`,
  `ProbabilityTheory.hasDerivAt_dysonRightEntry`, `ProbabilityTheory.hasDerivAt_dysonLeftEntry`,
  `ProbabilityTheory.hasDerivAt_dysonRightSol`, `ProbabilityTheory.hasDerivAt_dysonLeftSol`,
  `ProbabilityTheory.deriv_dysonRightEntry_neg_ofReal_re_eq_integral`,
  `ProbabilityTheory.tendsto_sq_mul_deriv_dysonRightEntry_neg_atTop`.
* `ProbabilityTheory.neg_mul_trace_dysonLeftSol_sub_dysonRightSol`,
  `ProbabilityTheory.neg_sq_mul_trace_deriv_dysonLeftSol_sub`.
* `ProbabilityTheory.dysonLeftEntry_eq_companionMPStieltjes`,
  `ProbabilityTheory.dysonRightEntry_eq_resolventTransform_marchenkoPastur`,
  `ProbabilityTheory.dysonRightMeasure_eq_marchenkoPasturMeasure`,
  `ProbabilityTheory.dysonLeftMeasure_eq_generalizedCompanionMPMeasure`,
  `ProbabilityTheory.dysonRightMeasure_zero`,
  `ProbabilityTheory.dysonRightMeasure_ones_ne_dirac_zero`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### Internal helpers for Kac--Krein representation and parametric Stieltjes integrals -/

section KacKreinHelpers

private lemma measurable_coe_nnreal : Measurable ((↑) : ℝ≥0 → ℝ) := by fun_prop

private lemma neg_ofReal_mem_extNonnegReals {lam : ℝ} (hlam : 0 < lam) :
    (-(lam : ℂ)) ∈ TauCeti.extNonnegReals := by
  simpa only [Complex.ofReal_neg] using
    TauCeti.ofReal_mem_extNonnegReals_of_neg (neg_lt_zero.mpr hlam)

private lemma resolventTransform_real_eq_integral (μ : Measure ℝ) (z : ℂ) :
    resolventTransform μ z = ∫ w : ℝ, ((w : ℂ) - z)⁻¹ ∂μ := by
  rw [resolventTransform_apply]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [resolvent, Ring.inverse_eq_inv'])

private lemma isKacKreinStieltjes_of_dysonProps (V : ℂ → ℂ)
    (hAn : AnalyticOnNhd ℂ V TauCeti.extNonnegReals)
    (hconj : ∀ z : ℂ, V (conj z) = conj (V z))
    (him : ∀ z : ℂ, 0 < z.im → 0 < (V z).im ∧ 0 ≤ (z * V z).im) :
    TauCeti.IsKacKreinStieltjes V := by
  rw [TauCeti.isKacKreinStieltjes_iff, TauCeti.isHerglotzNevanlinna_iff]
  refine ⟨⟨hAn.mono fun _ hz ↦ TauCeti.mem_extNonnegReals_of_im_ne_zero hz,
    fun z _ ↦ hconj z, fun z hz ↦ (him z hz).1.le⟩, hAn, fun z hz ↦ ?_⟩
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hzc : 0 < (conj z).im := by simpa using neg_pos.mpr hneg
    have h0 := (him (conj z) hzc).2
    rw [hconj z, ← map_mul, Complex.conj_im] at h0
    exact div_nonneg_of_nonpos (by linarith) hneg.le
  · exact div_nonneg (him z hpos).2 hpos.le

private lemma represents_zero_prob_of_asymptotics (V : ℂ → ℂ)
    (hKK : TauCeti.IsKacKreinStieltjes V)
    (hre_le : ∀ lam : ℝ, 0 < lam → 0 < (V (-(lam : ℂ))).re ∧ (V (-(lam : ℂ))).re ≤ lam⁻¹)
    (hmul_tend : Tendsto (fun lam : ℝ ↦ lam * (V (-(lam : ℂ))).re) atTop (𝓝 1)) :
    ∃! ν : Measure ℝ≥0,
      TauCeti.RepresentsKacKreinStieltjes 0 ν V ∧ IsProbabilityMeasure ν := by
  obtain ⟨c, ν, hrep⟩ :=
    TauCeti.isKacKreinStieltjes_iff_exists_representsKacKreinStieltjes.mp hKK
  have htend_c : Tendsto (fun lam : ℝ ↦ (V (-(lam : ℂ))).re) atTop (𝓝 c) :=
    (hrep.tendsto_re_atBot.comp tendsto_neg_atTop_atBot).congr fun lam ↦ by simp
  have htend_0 : Tendsto (fun lam : ℝ ↦ (V (-(lam : ℂ))).re) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
      ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ (hre_le lam hlam).1.le)
      ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ (hre_le lam hlam).2)
  have hc0 : c = 0 := tendsto_nhds_unique htend_c htend_0
  subst hc0
  have hint_pos (k : ℕ) : Integrable (fun t : ℝ≥0 ↦ ((t : ℝ) + ((k + 1 : ℕ) : ℝ))⁻¹) ν :=
    (TauCeti.integrable_inv_add hrep.integrable_weight
      (by positivity : (0 : ℝ) < (k + 1 : ℕ))).congr (.of_forall fun _ ↦ by ring_nf)
  let g : ℕ → ℝ≥0 → ℝ≥0∞ := fun k t ↦
    ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ((t : ℝ) + ((k + 1 : ℕ) : ℝ))⁻¹)
  have hg_meas (k : ℕ) : AEMeasurable (g k) ν :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_coe_nnreal.add measurable_const).inv)).aemeasurable
  have hg_mono : ∀ᵐ t ∂ν, Monotone (fun k ↦ g k t) := by
    filter_upwards with t a b hab
    refine ENNReal.ofReal_le_ofReal ?_
    have ht_nn : 0 ≤ (t : ℝ) := t.coe_nonneg
    have habR : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hab
    have hd1 : 0 < (t : ℝ) + ((a + 1 : ℕ) : ℝ) := by positivity
    have hd2 : 0 < (t : ℝ) + ((b + 1 : ℕ) : ℝ) := by positivity
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hd1 hd2]; nlinarith
  have hid : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hg_tend : ∀ᵐ t ∂ν, Tendsto (fun k ↦ g k t) atTop (𝓝 (1 : ℝ≥0∞)) := by
    filter_upwards with t
    have ht_nn : 0 ≤ (t : ℝ) := t.coe_nonneg
    have h1 : Tendsto (fun s : ℝ ↦ (1 + (t : ℝ) / s)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀
        (by norm_num : (1 + (0 : ℝ)) ≠ 0))
    have hlim : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ((t : ℝ) + ((k + 1 : ℕ) : ℝ))⁻¹)
        atTop (𝓝 1) := (h1.comp hid).congr' <|
      (eventually_gt_atTop 0).mono fun k _ ↦ by
        have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have ht0 : (t : ℝ) + ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        dsimp only [Function.comp_apply]; field_simp [hk0, ht0]; ring
    rw [← ENNReal.ofReal_one]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hlint_tend :=
    MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hg_meas hg_mono hg_tend
  have hlint_eq (k : ℕ) : ∫⁻ t : ℝ≥0, g k t ∂ν =
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (V (-(((k + 1 : ℕ) : ℝ) : ℂ))).re) := by
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hre := hrep.re_ofReal_eq (neg_lt_zero.mpr hk_pos)
    rw [zero_add, Complex.ofReal_neg] at hre
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint_pos k).const_mul _)
      (Eventually.of_forall fun t ↦ by have := t.coe_nonneg; positivity)]
    congr 1; rw [integral_const_mul, hre]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (V (-(((k + 1 : ℕ) : ℝ) : ℂ))).re))
      atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hmul_tend.comp hid)
  have hlim_lhs : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (V (-(((k + 1 : ℕ) : ℝ) : ℂ))).re))
      atTop (𝓝 (ν Set.univ)) := by
    simpa using (hlint_tend.congr fun k ↦ hlint_eq k)
  exact ⟨ν, ⟨hrep, ⟨tendsto_nhds_unique hlim_lhs hlim_rhs⟩⟩, fun _ ⟨hrep', _⟩ ↦
    (hrep'.unique hrep).2⟩

private lemma integrable_finset_sum_measure {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {μ : ι → Measure α} {f : α → E}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧
      ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hfa.add_measure hfs.1, by rw [integral_add_measure hfa hfs.1, hfs.2]⟩

private lemma integrable_pow_sub_inv_of_prob {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ici (0 : ℝ))ᶜ = 0) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (m : ℕ) :
    Integrable (fun w : ℝ ↦ (((w : ℂ) - z) ^ m)⁻¹) μ := by
  have hdist : 0 < Complex.nonnegDist z := Complex.nonnegDist_pos hz
  have hm : Measurable (fun w : ℝ ↦ (((w : ℂ) - z) ^ m)⁻¹) :=
    ((Complex.continuous_ofReal.sub continuous_const).pow m).measurable.inv
  refine (integrable_const ((Complex.nonnegDist z ^ m)⁻¹)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr hsupp] with w hw
  change ‖(((w : ℂ) - z) ^ m)⁻¹‖ ≤ (Complex.nonnegDist z ^ m)⁻¹
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (pow_pos hdist m)
    (pow_le_pow_left₀ hdist.le (Complex.nonnegDist_le_norm_ofReal_sub hw z) m)

private lemma norm_integral_pow_sub_inv_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ici (0 : ℝ))ᶜ = 0) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (m : ℕ) :
    ‖∫ w : ℝ, (((w : ℂ) - z) ^ m)⁻¹ ∂μ‖ ≤ (Complex.nonnegDist z ^ m)⁻¹ := by
  have hdist : 0 < Complex.nonnegDist z := Complex.nonnegDist_pos hz
  have hbound : ∀ᵐ (w : ℝ) ∂μ, ‖(((w : ℂ) - z) ^ m)⁻¹‖ ≤ (Complex.nonnegDist z ^ m)⁻¹ := by
    filter_upwards [ae_iff.mpr hsupp] with w hw
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (pow_pos hdist m)
      (pow_le_pow_left₀ hdist.le (Complex.nonnegDist_le_norm_ofReal_sub hw z) m)
  have hle := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun w : ℝ ↦ (((w : ℂ) - z) ^ m)⁻¹) hbound
  simpa [probReal_univ] using hle

private def stieltjesDeriv (μ : Measure ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (k.factorial : ℂ) * ∫ w : ℝ, (((w : ℂ) - z) ^ (k + 1))⁻¹ ∂μ

private lemma hasDerivAt_stieltjesDeriv (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Ici (0 : ℝ))ᶜ = 0) (k : ℕ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    HasDerivAt (stieltjesDeriv μ k) (stieltjesDeriv μ (k + 1) z) z := by
  obtain ⟨c, hc_pos, hc_ball⟩ := Complex.exists_pos_forall_mem_ball_nonnegDist hz
  let F : ℂ → ℝ → ℂ := fun ξ w ↦ (((w : ℂ) - ξ) ^ (k + 1))⁻¹
  let F' : ℂ → ℝ → ℂ := fun ξ w ↦ ((k + 1 : ℕ) : ℂ) * (((w : ℂ) - ξ) ^ (k + 2))⁻¹
  have hs : Metric.ball z c ∈ 𝓝 z := Metric.ball_mem_nhds z hc_pos
  have hF_meas : ∀ᶠ ξ in 𝓝 z, AEStronglyMeasurable (F ξ) μ :=
    Eventually.of_forall fun _ ↦
      ((Complex.continuous_ofReal.sub continuous_const).pow
        (k + 1)).measurable.inv.aestronglyMeasurable
  have hF_int : Integrable (F z) μ := integrable_pow_sub_inv_of_prob hsupp hz (k + 1)
  have hF'_meas : AEStronglyMeasurable (F' z) μ :=
    (measurable_const.mul ((Complex.continuous_ofReal.sub continuous_const).pow
      (k + 2)).measurable.inv).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂μ, ∀ ξ ∈ Metric.ball z c, ‖F' ξ w‖ ≤ (k + 1 : ℝ) * (c ^ (k + 2))⁻¹ := by
    filter_upwards [ae_iff.mpr hsupp] with w hw ξ hξ
    have hlow : c ≤ ‖(w : ℂ) - ξ‖ :=
      (hc_ball ξ hξ).trans (Complex.nonnegDist_le_norm_ofReal_sub hw ξ)
    have hnorm : ‖F' ξ w‖ = (k + 1 : ℝ) * (‖(w : ℂ) - ξ‖ ^ (k + 2))⁻¹ := by
      dsimp only [F']; rw [norm_mul, norm_inv, norm_pow]; congr 1; norm_cast
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hc_pos (k + 2)) (pow_le_pow_left₀ hc_pos.le hlow (k + 2)))
      (by positivity)
  have h_diff : ∀ᵐ w ∂μ, ∀ ξ ∈ Metric.ball z c, HasDerivAt (F · w) (F' ξ w) ξ := by
    filter_upwards [ae_iff.mpr hsupp] with w hw ξ hξ
    have hne : (w : ℂ) - ξ ≠ 0 := norm_pos_iff.mp
      (hc_pos.trans_le ((hc_ball ξ hξ).trans (Complex.nonnegDist_le_norm_ofReal_sub hw ξ)))
    have hsub : HasDerivAt (fun t : ℂ ↦ (w : ℂ) - t) (-1) ξ := by
      simpa using (hasDerivAt_id ξ).const_sub (w : ℂ)
    have hpow := (hsub.pow (k + 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl :
        (fun t : ℂ ↦ ((w : ℂ) - t) ^ (k + 1)) =ᶠ[𝓝 ξ] ((fun t : ℂ ↦ (w : ℂ) - t) ^ (k + 1)))
    refine (hpow.inv (pow_ne_zero (k + 1) hne)).congr_deriv ?_
    dsimp only [F']; simp only [Nat.add_sub_cancel]; field_simp [hne]; ring
  have hint_deriv :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
      (integrable_const _) h_diff).2
  refine (hint_deriv.const_mul (k.factorial : ℂ)).congr_deriv ?_
  dsimp only [F', stieltjesDeriv]
  rw [integral_const_mul (((k + 1 : ℕ) : ℂ)), ← mul_assoc,
    show (k.factorial : ℂ) * ((k + 1 : ℕ) : ℂ) = ((k + 1).factorial : ℂ) by
      push_cast [Nat.factorial_succ]; ring]

private lemma iteratedDeriv_eq_stieltjesDeriv (V : ℂ → ℂ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hsupp : μ (Ici (0 : ℝ))ᶜ = 0)
    (hEq : EqOn V (stieltjesDeriv μ 0) TauCeti.extNonnegReals) (k : ℕ) :
    EqOn (iteratedDeriv k V) (stieltjesDeriv μ k) TauCeti.extNonnegReals := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hEq
  | succ k ih =>
    intro z hz; rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k V =ᶠ[𝓝 z] stieltjesDeriv μ k :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨TauCeti.extNonnegReals, TauCeti.isOpen_extNonnegReals.mem_nhds hz, ih⟩
    rw [hev.deriv_eq]; exact (hasDerivAt_stieltjesDeriv μ hsupp k hz).deriv

private lemma integral_inv_add_sq_props {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ici (0 : ℝ))ᶜ = 0) {lam : ℝ} (hlam : 0 < lam) :
    (∫ w : ℝ, (((w : ℂ) - -(lam : ℂ)) ^ 2)⁻¹ ∂μ =
        ((∫ w : ℝ, ((w + lam) ^ 2)⁻¹ ∂μ : ℝ) : ℂ)) ∧
      0 < ∫ w : ℝ, ((w + lam) ^ 2)⁻¹ ∂μ ∧
      ∫ w : ℝ, ((w + lam) ^ 2)⁻¹ ∂μ ≤ (lam ^ 2)⁻¹ := by
  have hint_real : Integrable (fun w : ℝ ↦ ((w + lam) ^ 2)⁻¹) μ := by
    refine (integrable_const ((lam ^ 2)⁻¹)).mono'
      (((continuous_id.add continuous_const).pow 2).measurable.inv.aestronglyMeasurable) ?_
    filter_upwards [ae_iff.mpr hsupp] with w hw
    have hw0 : 0 ≤ w := hw
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (pow_pos hlam 2) (pow_le_pow_left₀ hlam.le (by linarith) 2)
  have heq_c : ∫ w : ℝ, (((w : ℂ) - -(lam : ℂ)) ^ 2)⁻¹ ∂μ =
      ((∫ w : ℝ, ((w + lam) ^ 2)⁻¹ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ((ae_iff.mpr hsupp).mono fun w _ ↦ by push_cast; ring)
  have hpos : 0 < ∫ w : ℝ, ((w + lam) ^ 2)⁻¹ ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hint_real]
    have hsub : Ici (0 : ℝ) ⊆ Function.support (fun w : ℝ ↦ ((w + lam) ^ 2)⁻¹) := fun w hw ↦ by
      have hw0 : 0 ≤ w := hw
      exact inv_ne_zero (pow_ne_zero 2 (by linarith))
    have hIci_pos : 0 < μ (Ici (0 : ℝ)) := by
      by_contra hle
      have h0 : μ (Ici (0 : ℝ)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
      have h1 : (1 : ℝ≥0∞) ≤ 0 := by
        calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
          _ ≤ μ (Ici (0 : ℝ)) + μ (Ici (0 : ℝ))ᶜ := measure_univ_le_add_compl _
          _ = 0 := by rw [h0, hsupp, add_zero]
      simp at h1
    exact hIci_pos.trans_le (measure_mono hsub)
  have hle : ∫ w : ℝ, ((w + lam) ^ 2)⁻¹ ∂μ ≤ (lam ^ 2)⁻¹ := by
    have hmono : ∀ᵐ w ∂μ, ((w + lam) ^ 2)⁻¹ ≤ (lam ^ 2)⁻¹ := by
      filter_upwards [ae_iff.mpr hsupp] with w hw
      have hw0 : 0 ≤ w := hw
      exact inv_anti₀ (pow_pos hlam 2) (pow_le_pow_left₀ hlam.le (by linarith) 2)
    simpa [probReal_univ] using integral_mono_ae hint_real (integrable_const _) hmono
  exact ⟨heq_c, hpos, hle⟩

private lemma tendsto_sq_mul_integral_inv_add_sq_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ici (0 : ℝ))ᶜ = 0) :
    Tendsto (fun lam : ℝ ↦ lam ^ 2 * ∫ w : ℝ, ((w + lam) ^ 2)⁻¹ ∂μ) atTop (𝓝 1) := by
  let F : ℝ → ℝ → ℝ := fun lam w ↦ (lam / (w + lam)) ^ 2
  have hF_meas : ∀ᶠ lam : ℝ in atTop, AEStronglyMeasurable (F lam) μ :=
    Eventually.of_forall fun _ ↦
      ((measurable_const.div (measurable_id.add measurable_const)).pow_const
        2).aestronglyMeasurable
  have h_bound : ∀ᶠ lam : ℝ in atTop, ∀ᵐ w ∂μ, ‖F lam w‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    filter_upwards [ae_iff.mpr hsupp] with w hw
    have hw0 : 0 ≤ w := hw
    dsimp only [F]
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff₀ (by positivity)]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have h_lim : ∀ᵐ w ∂μ, Tendsto (fun lam : ℝ ↦ F lam w) atTop (𝓝 (1 : ℝ)) := by
    filter_upwards [ae_iff.mpr hsupp] with w hw
    have hw0 : 0 ≤ w := hw
    have h1 : Tendsto (fun lam : ℝ ↦ (1 + w / lam)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀
        (by norm_num : (1 + (0 : ℝ)) ≠ 0))
    have h2 : Tendsto (fun lam : ℝ ↦ lam / (w + lam)) atTop (𝓝 1) := h1.congr' <|
      (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
        have hden : w + lam ≠ 0 := by linarith
        field_simp [hlam.ne', hden]; ring
    simpa [F] using h2.pow 2
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hF_meas h_bound (integrable_const 1) h_lim
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hdct
  refine hdct.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam _ ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only [F]; rw [div_pow, div_eq_mul_inv])

end KacKreinHelpers

/-! ### Kac--Krein probability measures and resolvent-transform representations -/

section KacKreinMeasures

/-- `z ↦ dysonRightEntry γ z j` belongs to the Kac--Krein Stieltjes class. -/
theorem isKacKreinStieltjes_dysonRightEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : TauCeti.IsKacKreinStieltjes (fun z ↦ dysonRightEntry γ z j) :=
  isKacKreinStieltjes_of_dysonProps (fun z ↦ dysonRightEntry γ z j)
    (analyticOnNhd_dysonRightEntry γ j) (fun z ↦ dysonRightEntry_conj γ z j)
    fun _ hz ↦ (im_dysonRightEntry_pos_and_mul_nonneg γ hz).1 j

/-- `z ↦ dysonLeftEntry γ z i` belongs to the Kac--Krein Stieltjes class. -/
theorem isKacKreinStieltjes_dysonLeftEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) : TauCeti.IsKacKreinStieltjes (fun z ↦ dysonLeftEntry γ z i) :=
  isKacKreinStieltjes_of_dysonProps (fun z ↦ dysonLeftEntry γ z i)
    (analyticOnNhd_dysonLeftEntry γ i) (fun z ↦ dysonLeftEntry_conj γ z i)
    fun _ hz ↦ (im_dysonRightEntry_pos_and_mul_nonneg γ hz).2 i

private lemma exists_unique_dysonRightNNMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) :
    ∃! ν : Measure ℝ≥0,
      TauCeti.RepresentsKacKreinStieltjes 0 ν (fun z ↦ dysonRightEntry γ z j) ∧
        IsProbabilityMeasure ν :=
  represents_zero_prob_of_asymptotics (fun z ↦ dysonRightEntry γ z j)
    (isKacKreinStieltjes_dysonRightEntry γ j)
    (fun _ hlam ↦ ⟨dysonRightEntry_neg_ofReal_re_pos γ hlam j,
      dysonRightEntry_neg_ofReal_re_le_inv γ hlam j⟩)
    (tendsto_mul_dysonRightEntry_neg_atTop γ j)

private lemma exists_unique_dysonLeftNNMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) :
    ∃! ν : Measure ℝ≥0,
      TauCeti.RepresentsKacKreinStieltjes 0 ν (fun z ↦ dysonLeftEntry γ z i) ∧
        IsProbabilityMeasure ν :=
  represents_zero_prob_of_asymptotics (fun z ↦ dysonLeftEntry γ z i)
    (isKacKreinStieltjes_dysonLeftEntry γ i)
    (fun _ hlam ↦ ⟨dysonLeftEntry_neg_ofReal_re_pos γ hlam i,
      dysonLeftEntry_neg_ofReal_re_le_inv γ hlam i⟩)
    (tendsto_mul_dysonLeftEntry_neg_atTop γ i)

/-- Unique Borel probability measure on `ℝ≥0` giving the Kac--Krein Stieltjes representation of
`dysonRightEntry γ · j` with vanishing constant term. -/
def dysonRightNNMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : Measure ℝ≥0 :=
  (exists_unique_dysonRightNNMeasure γ j).choose

/-- Unique Borel probability measure on `ℝ≥0` giving the Kac--Krein Stieltjes representation of
`dysonLeftEntry γ · i` with vanishing constant term. -/
def dysonLeftNNMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : Measure ℝ≥0 :=
  (exists_unique_dysonLeftNNMeasure γ i).choose

/-- `dysonRightNNMeasure γ j` represents `dysonRightEntry γ · j` in the Kac--Krein class with
constant term `0`. -/
theorem representsKacKreinStieltjes_dysonRightNNMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) :
    TauCeti.RepresentsKacKreinStieltjes 0 (dysonRightNNMeasure γ j)
      (fun z ↦ dysonRightEntry γ z j) :=
  (exists_unique_dysonRightNNMeasure γ j).choose_spec.1.1

/-- `dysonLeftNNMeasure γ i` represents `dysonLeftEntry γ · i` in the Kac--Krein class with
constant term `0`. -/
theorem representsKacKreinStieltjes_dysonLeftNNMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) :
    TauCeti.RepresentsKacKreinStieltjes 0 (dysonLeftNNMeasure γ i)
      (fun z ↦ dysonLeftEntry γ z i) :=
  (exists_unique_dysonLeftNNMeasure γ i).choose_spec.1.1

/-- `dysonRightNNMeasure γ j` is a probability measure on `ℝ≥0`. -/
instance instIsProbabilityMeasureDysonRightNNMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : IsProbabilityMeasure (dysonRightNNMeasure γ j) :=
  (exists_unique_dysonRightNNMeasure γ j).choose_spec.1.2

/-- `dysonLeftNNMeasure γ i` is a probability measure on `ℝ≥0`. -/
instance instIsProbabilityMeasureDysonLeftNNMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) : IsProbabilityMeasure (dysonLeftNNMeasure γ i) :=
  (exists_unique_dysonLeftNNMeasure γ i).choose_spec.1.2

/-- Existence of a Borel probability measure on `ℝ≥0` representing `dysonRightEntry γ · j` across
`TauCeti.extNonnegReals` with zero constant term. -/
theorem exists_representsKacKreinStieltjes_dysonRightEntry {n p : ℕ}
    (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧
      TauCeti.RepresentsKacKreinStieltjes 0 ν (fun z ↦ dysonRightEntry γ z j) :=
  ⟨dysonRightNNMeasure γ j, inferInstance, representsKacKreinStieltjes_dysonRightNNMeasure γ j⟩

/-- Existence of a Borel probability measure on `ℝ≥0` representing `dysonLeftEntry γ · i` across
`TauCeti.extNonnegReals` with zero constant term. -/
theorem exists_representsKacKreinStieltjes_dysonLeftEntry {n p : ℕ}
    (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧
      TauCeti.RepresentsKacKreinStieltjes 0 ν (fun z ↦ dysonLeftEntry γ z i) :=
  ⟨dysonLeftNNMeasure γ i, inferInstance, representsKacKreinStieltjes_dysonLeftNNMeasure γ i⟩

/-- Canonical Kac--Krein Borel probability measure `μ_j` on `ℝ` (supported on `[0, ∞)`) whose
resolvent transform is `dysonRightEntry γ · j`. -/
def dysonRightMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : Measure ℝ :=
  (dysonRightNNMeasure γ j).map ((↑) : ℝ≥0 → ℝ)

/-- Canonical Kac--Krein Borel probability measure `μ̃_i` on `ℝ` (supported on `[0, ∞)`) whose
resolvent transform is `dysonLeftEntry γ · i`. -/
def dysonLeftMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : Measure ℝ :=
  (dysonLeftNNMeasure γ i).map ((↑) : ℝ≥0 → ℝ)

/-- Definitional expansion of `ProbabilityTheory.dysonRightMeasure`. -/
theorem dysonRightMeasure_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    dysonRightMeasure γ j = (dysonRightNNMeasure γ j).map ((↑) : ℝ≥0 → ℝ) := by rfl

/-- Definitional expansion of `ProbabilityTheory.dysonLeftMeasure`. -/
theorem dysonLeftMeasure_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    dysonLeftMeasure γ i = (dysonLeftNNMeasure γ i).map ((↑) : ℝ≥0 → ℝ) := by rfl

/-- `dysonRightMeasure γ j` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureDysonRightMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : IsProbabilityMeasure (dysonRightMeasure γ j) :=
  ⟨by rw [dysonRightMeasure_def, Measure.map_apply measurable_coe_nnreal MeasurableSet.univ]; simp⟩

/-- `dysonLeftMeasure γ i` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureDysonLeftMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) : IsProbabilityMeasure (dysonLeftMeasure γ i) :=
  ⟨by rw [dysonLeftMeasure_def, Measure.map_apply measurable_coe_nnreal MeasurableSet.univ]; simp⟩

/-- `dysonRightMeasure γ j` assigns zero mass to `(-∞, 0)`. -/
theorem dysonRightMeasure_compl_Ici_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    dysonRightMeasure γ j (Ici (0 : ℝ))ᶜ = 0 := by
  rw [dysonRightMeasure_def, Measure.map_apply measurable_coe_nnreal measurableSet_Ici.compl,
    show (((↑) : ℝ≥0 → ℝ) ⁻¹' (Ici (0 : ℝ))ᶜ) = ∅ by ext t; simp, measure_empty]

/-- `dysonLeftMeasure γ i` assigns zero mass to `(-∞, 0)`. -/
theorem dysonLeftMeasure_compl_Ici_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    dysonLeftMeasure γ i (Ici (0 : ℝ))ᶜ = 0 := by
  rw [dysonLeftMeasure_def, Measure.map_apply measurable_coe_nnreal measurableSet_Ici.compl,
    show (((↑) : ℝ≥0 → ℝ) ⁻¹' (Ici (0 : ℝ))ᶜ) = ∅ by ext t; simp, measure_empty]

/-- Averaged feature-space Dyson probability measure `p⁻¹ ∑_{j=1}^p μ_j` on `ℝ` (defaulting to
`Measure.dirac 0` when `p = 0`). -/
def dysonRightAvgMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : Measure ℝ :=
  if p = 0 then Measure.dirac 0 else (p : ℝ≥0∞)⁻¹ • ∑ j : Fin p, dysonRightMeasure γ j

/-- Averaged sample-space companion Dyson probability measure `n⁻¹ ∑_{i=1}^n μ̃_i` on `ℝ`
(defaulting to `Measure.dirac 0` when `n = 0`). -/
def dysonLeftAvgMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : Measure ℝ :=
  if n = 0 then Measure.dirac 0 else (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, dysonLeftMeasure γ i

/-- Definitional expansion of `ProbabilityTheory.dysonRightAvgMeasure`. -/
theorem dysonRightAvgMeasure_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonRightAvgMeasure γ =
      if p = 0 then Measure.dirac 0 else (p : ℝ≥0∞)⁻¹ • ∑ j : Fin p, dysonRightMeasure γ j := by
  rfl

/-- Definitional expansion of `ProbabilityTheory.dysonLeftAvgMeasure`. -/
theorem dysonLeftAvgMeasure_def {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonLeftAvgMeasure γ =
      if n = 0 then Measure.dirac 0 else (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, dysonLeftMeasure γ i := by
  rfl

/-- For `0 < p`, `dysonRightAvgMeasure γ` is the uniform average of `dysonRightMeasure γ j`. -/
theorem dysonRightAvgMeasure_of_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (hp : 0 < p) :
    dysonRightAvgMeasure γ = (p : ℝ≥0∞)⁻¹ • ∑ j : Fin p, dysonRightMeasure γ j := by
  simp [dysonRightAvgMeasure_def, hp.ne']

/-- For `0 < n`, `dysonLeftAvgMeasure γ` is the uniform average of `dysonLeftMeasure γ i`. -/
theorem dysonLeftAvgMeasure_of_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n) :
    dysonLeftAvgMeasure γ = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, dysonLeftMeasure γ i := by
  simp [dysonLeftAvgMeasure_def, hn.ne']

/-- `dysonRightAvgMeasure γ` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureDysonRightAvgMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    IsProbabilityMeasure (dysonRightAvgMeasure γ) := by
  refine ⟨?_⟩; rw [dysonRightAvgMeasure_def]; split_ifs with hp
  · simp
  · simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hp) (ENNReal.natCast_ne_top p)]

/-- `dysonLeftAvgMeasure γ` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureDysonLeftAvgMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    IsProbabilityMeasure (dysonLeftAvgMeasure γ) := by
  refine ⟨?_⟩; rw [dysonLeftAvgMeasure_def]; split_ifs with hn
  · simp
  · simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)]

/-- `dysonRightAvgMeasure γ` assigns zero mass to `(-∞, 0)`. -/
theorem dysonRightAvgMeasure_compl_Ici_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonRightAvgMeasure γ (Ici (0 : ℝ))ᶜ = 0 := by
  rw [dysonRightAvgMeasure_def]; split_ifs with hp
  · simp
  · have hz : ∀ j : Fin p, dysonRightMeasure γ j (Iio 0) = 0 :=
      fun j ↦ by simpa using dysonRightMeasure_compl_Ici_zero γ j
    simp [hz]

/-- `dysonLeftAvgMeasure γ` assigns zero mass to `(-∞, 0)`. -/
theorem dysonLeftAvgMeasure_compl_Ici_zero {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    dysonLeftAvgMeasure γ (Ici (0 : ℝ))ᶜ = 0 := by
  rw [dysonLeftAvgMeasure_def]; split_ifs with hn
  · simp
  · have hz : ∀ i : Fin n, dysonLeftMeasure γ i (Iio 0) = 0 :=
      fun i ↦ by simpa using dysonLeftMeasure_compl_Ici_zero γ i
    simp [hz]

/-- Integral Stieltjes representation of `dysonRightEntry γ z j` across
`TauCeti.extNonnegReals`. -/
theorem dysonRightEntry_eq_integral {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    dysonRightEntry γ z j = ∫ w : ℝ, ((w : ℂ) - z)⁻¹ ∂(dysonRightMeasure γ j) := by
  have hrep := (representsKacKreinStieltjes_dysonRightNNMeasure γ j).eq_add_integral hz
  rw [Complex.ofReal_zero, zero_add] at hrep
  have hfm : AEStronglyMeasurable (fun w : ℝ ↦ ((w : ℂ) - z)⁻¹) (dysonRightMeasure γ j) :=
    (Complex.continuous_ofReal.sub continuous_const).measurable.inv.aestronglyMeasurable
  symm
  rw [dysonRightMeasure_def, integral_map measurable_coe_nnreal.aemeasurable hfm, hrep]

/-- Integral Stieltjes representation of `dysonLeftEntry γ z i` across
`TauCeti.extNonnegReals`. -/
theorem dysonLeftEntry_eq_integral {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    dysonLeftEntry γ z i = ∫ w : ℝ, ((w : ℂ) - z)⁻¹ ∂(dysonLeftMeasure γ i) := by
  have hrep := (representsKacKreinStieltjes_dysonLeftNNMeasure γ i).eq_add_integral hz
  rw [Complex.ofReal_zero, zero_add] at hrep
  have hfm : AEStronglyMeasurable (fun w : ℝ ↦ ((w : ℂ) - z)⁻¹) (dysonLeftMeasure γ i) :=
    (Complex.continuous_ofReal.sub continuous_const).measurable.inv.aestronglyMeasurable
  symm
  rw [dysonLeftMeasure_def, integral_map measurable_coe_nnreal.aemeasurable hfm, hrep]

/-- Across `TauCeti.extNonnegReals`, `dysonRightEntry γ z j` equals the resolvent transform of
`dysonRightMeasure γ j`. -/
theorem dysonRightEntry_eq_resolventTransform {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    dysonRightEntry γ z j = resolventTransform (dysonRightMeasure γ j) z := by
  rw [dysonRightEntry_eq_integral γ hz j, resolventTransform_real_eq_integral]

/-- Across `TauCeti.extNonnegReals`, `dysonLeftEntry γ z i` equals the resolvent transform of
`dysonLeftMeasure γ i`. -/
theorem dysonLeftEntry_eq_resolventTransform {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    dysonLeftEntry γ z i = resolventTransform (dysonLeftMeasure γ i) z := by
  rw [dysonLeftEntry_eq_integral γ hz i, resolventTransform_real_eq_integral]

/-- For `0 < p` and `z ∈ TauCeti.extNonnegReals`, the normalized trace of `dysonRightSol γ z`
equals the resolvent transform of `dysonRightAvgMeasure γ`. -/
theorem trace_dysonRightSol_eq_resolventTransform {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hp : 0 < p) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    (p : ℂ)⁻¹ * (dysonRightSol γ z).trace =
      resolventTransform (dysonRightAvgMeasure γ) z := by
  rw [dysonRightAvgMeasure_of_pos γ hp, resolventTransform_real_eq_integral, integral_smul_measure]
  have hsum := integrable_finset_sum_measure (s := Finset.univ) (μ := dysonRightMeasure γ)
    (f := fun w : ℝ ↦ ((w : ℂ) - z)⁻¹) fun j _ ↦ by
      simpa using integrable_pow_sub_inv_of_prob (dysonRightMeasure_compl_Ici_zero γ j) hz 1
  rw [hsum.2, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, dysonRightSol_def, Matrix.trace_diagonal]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ dysonRightEntry_eq_integral γ hz j

/-- For `0 < n` and `z ∈ TauCeti.extNonnegReals`, the normalized trace of `dysonLeftSol γ z`
equals the resolvent transform of `dysonLeftAvgMeasure γ`. -/
theorem trace_dysonLeftSol_eq_resolventTransform {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    (n : ℂ)⁻¹ * (dysonLeftSol γ z).trace =
      resolventTransform (dysonLeftAvgMeasure γ) z := by
  rw [dysonLeftAvgMeasure_of_pos γ hn, resolventTransform_real_eq_integral, integral_smul_measure]
  have hsum := integrable_finset_sum_measure (s := Finset.univ) (μ := dysonLeftMeasure γ)
    (f := fun w : ℝ ↦ ((w : ℂ) - z)⁻¹) fun i _ ↦ by
      simpa using integrable_pow_sub_inv_of_prob (dysonLeftMeasure_compl_Ici_zero γ i) hz 1
  rw [hsum.2, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, dysonLeftSol_def, Matrix.trace_diagonal]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ dysonLeftEntry_eq_integral γ hz i

/-- Stieltjes uniqueness for `dysonRightMeasure`: any finite Borel measure on `ℝ` whose resolvent
transform on `ℂ₊` equals `dysonRightEntry γ · j` coincides with `dysonRightMeasure γ j`. -/
theorem eq_dysonRightMeasure_of_resolventTransform_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform μ z = dysonRightEntry γ z j) :
    μ = dysonRightMeasure γ j :=
  Measure.ext_of_resolventTransform fun z hz ↦ (h z hz).trans
    (dysonRightEntry_eq_resolventTransform γ
      (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne') j)

/-- Stieltjes uniqueness for `dysonLeftMeasure`: any finite Borel measure on `ℝ` whose resolvent
transform on `ℂ₊` equals `dysonLeftEntry γ · i` coincides with `dysonLeftMeasure γ i`. -/
theorem eq_dysonLeftMeasure_of_resolventTransform_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform μ z = dysonLeftEntry γ z i) :
    μ = dysonLeftMeasure γ i :=
  Measure.ext_of_resolventTransform fun z hz ↦ (h z hz).trans
    (dysonLeftEntry_eq_resolventTransform γ
      (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne') i)

end KacKreinMeasures

/-! ### Cut-plane norm bounds, complex derivatives, and negative-axis asymptotics -/

section BoundsAndDerivatives

/-- Cut-plane entrywise bound `‖dysonRightEntry γ z j‖ ≤ (Complex.nonnegDist z)⁻¹`. -/
theorem norm_dysonRightEntry_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    ‖dysonRightEntry γ z j‖ ≤ (Complex.nonnegDist z)⁻¹ := by
  rw [dysonRightEntry_eq_integral γ hz j]
  simpa using norm_integral_pow_sub_inv_le (dysonRightMeasure_compl_Ici_zero γ j) hz 1

/-- Cut-plane entrywise bound `‖dysonLeftEntry γ z i‖ ≤ (Complex.nonnegDist z)⁻¹`. -/
theorem norm_dysonLeftEntry_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    ‖dysonLeftEntry γ z i‖ ≤ (Complex.nonnegDist z)⁻¹ := by
  rw [dysonLeftEntry_eq_integral γ hz i]
  simpa using norm_integral_pow_sub_inv_le (dysonLeftMeasure_compl_Ici_zero γ i) hz 1

/-- Euclidean operator-norm bound `‖dysonRightSol γ z‖ ≤ (Complex.nonnegDist z)⁻¹` across
`TauCeti.extNonnegReals`. -/
theorem l2_opNorm_dysonRightSol_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    ‖dysonRightSol γ z‖ ≤ (Complex.nonnegDist z)⁻¹ := by
  rw [dysonRightSol_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Complex.nonnegDist_nonneg z))).mpr
    fun j ↦ norm_dysonRightEntry_le γ hz j

/-- Euclidean operator-norm bound `‖dysonLeftSol γ z‖ ≤ (Complex.nonnegDist z)⁻¹` across
`TauCeti.extNonnegReals`. -/
theorem l2_opNorm_dysonLeftSol_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    ‖dysonLeftSol γ z‖ ≤ (Complex.nonnegDist z)⁻¹ := by
  rw [dysonLeftSol_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Complex.nonnegDist_nonneg z))).mpr
    fun i ↦ norm_dysonLeftEntry_le γ hz i

/-- Integral formula for the `k`-th complex derivative of `dysonRightEntry γ · j` on
`TauCeti.extNonnegReals`. -/
theorem iteratedDeriv_dysonRightEntry_eq_integral {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (k : ℕ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    iteratedDeriv k (fun w ↦ dysonRightEntry γ w j) z =
      (k.factorial : ℂ) * ∫ w : ℝ, (((w : ℂ) - z) ^ (k + 1))⁻¹ ∂(dysonRightMeasure γ j) := by
  refine iteratedDeriv_eq_stieltjesDeriv (fun w ↦ dysonRightEntry γ w j)
    (dysonRightMeasure γ j) (dysonRightMeasure_compl_Ici_zero γ j) (fun w hw ↦ ?_) k hz
  simpa [stieltjesDeriv] using dysonRightEntry_eq_integral γ hw j

/-- Integral formula for the `k`-th complex derivative of `dysonLeftEntry γ · i` on
`TauCeti.extNonnegReals`. -/
theorem iteratedDeriv_dysonLeftEntry_eq_integral {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (k : ℕ) {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    iteratedDeriv k (fun w ↦ dysonLeftEntry γ w i) z =
      (k.factorial : ℂ) * ∫ w : ℝ, (((w : ℂ) - z) ^ (k + 1))⁻¹ ∂(dysonLeftMeasure γ i) := by
  refine iteratedDeriv_eq_stieltjesDeriv (fun w ↦ dysonLeftEntry γ w i)
    (dysonLeftMeasure γ i) (dysonLeftMeasure_compl_Ici_zero γ i) (fun w hw ↦ ?_) k hz
  simpa [stieltjesDeriv] using dysonLeftEntry_eq_integral γ hw i

/-- First complex derivative `HasDerivAt` for `dysonRightEntry γ · j` on
`TauCeti.extNonnegReals`. -/
theorem hasDerivAt_dysonRightEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    HasDerivAt (fun w ↦ dysonRightEntry γ w j)
      (∫ w : ℝ, (((w : ℂ) - z) ^ 2)⁻¹ ∂(dysonRightMeasure γ j)) z := by
  have hd := hasDerivAt_stieltjesDeriv (dysonRightMeasure γ j)
    (dysonRightMeasure_compl_Ici_zero γ j) 0 hz
  have hev : stieltjesDeriv (dysonRightMeasure γ j) 0 =ᶠ[𝓝 z] fun w ↦ dysonRightEntry γ w j :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨TauCeti.extNonnegReals,
      TauCeti.isOpen_extNonnegReals.mem_nhds hz, fun w hw ↦ by
        simpa [stieltjesDeriv] using (dysonRightEntry_eq_integral γ hw j).symm⟩
  simpa [stieltjesDeriv] using hd.congr_of_eventuallyEq hev.symm

/-- First complex derivative `HasDerivAt` for `dysonLeftEntry γ · i` on
`TauCeti.extNonnegReals`. -/
theorem hasDerivAt_dysonLeftEntry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    HasDerivAt (fun w ↦ dysonLeftEntry γ w i)
      (∫ w : ℝ, (((w : ℂ) - z) ^ 2)⁻¹ ∂(dysonLeftMeasure γ i)) z := by
  have hd := hasDerivAt_stieltjesDeriv (dysonLeftMeasure γ i)
    (dysonLeftMeasure_compl_Ici_zero γ i) 0 hz
  have hev : stieltjesDeriv (dysonLeftMeasure γ i) 0 =ᶠ[𝓝 z] fun w ↦ dysonLeftEntry γ w i :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨TauCeti.extNonnegReals,
      TauCeti.isOpen_extNonnegReals.mem_nhds hz, fun w hw ↦ by
        simpa [stieltjesDeriv] using (dysonLeftEntry_eq_integral γ hw i).symm⟩
  simpa [stieltjesDeriv] using hd.congr_of_eventuallyEq hev.symm

/-- Integral formula for `deriv (fun w ↦ dysonRightEntry γ w j) z` on `TauCeti.extNonnegReals`. -/
theorem deriv_dysonRightEntry_eq_integral {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    deriv (fun w ↦ dysonRightEntry γ w j) z =
      ∫ w : ℝ, (((w : ℂ) - z) ^ 2)⁻¹ ∂(dysonRightMeasure γ j) :=
  (hasDerivAt_dysonRightEntry γ hz j).deriv

/-- Integral formula for `deriv (fun w ↦ dysonLeftEntry γ w i) z` on `TauCeti.extNonnegReals`. -/
theorem deriv_dysonLeftEntry_eq_integral {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    deriv (fun w ↦ dysonLeftEntry γ w i) z =
      ∫ w : ℝ, (((w : ℂ) - z) ^ 2)⁻¹ ∂(dysonLeftMeasure γ i) :=
  (hasDerivAt_dysonLeftEntry γ hz i).deriv

/-- Cut-plane derivative bound `‖deriv (fun w ↦ dysonRightEntry γ w j) z‖ ≤ nonnegDist(z)⁻²`. -/
theorem norm_deriv_dysonRightEntry_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    ‖deriv (fun w ↦ dysonRightEntry γ w j) z‖ ≤ (Complex.nonnegDist z ^ 2)⁻¹ := by
  rw [deriv_dysonRightEntry_eq_integral γ hz j]
  exact norm_integral_pow_sub_inv_le (dysonRightMeasure_compl_Ici_zero γ j) hz 2

/-- Cut-plane derivative bound `‖deriv (fun w ↦ dysonLeftEntry γ w i) z‖ ≤ nonnegDist(z)⁻²`. -/
theorem norm_deriv_dysonLeftEntry_le {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    ‖deriv (fun w ↦ dysonLeftEntry γ w i) z‖ ≤ (Complex.nonnegDist z ^ 2)⁻¹ := by
  rw [deriv_dysonLeftEntry_eq_integral γ hz i]
  exact norm_integral_pow_sub_inv_le (dysonLeftMeasure_compl_Ici_zero γ i) hz 2

private lemma diagonal_eq_sum_single {m : ℕ} (d : Fin m → ℂ) :
    Matrix.diagonal d = ∑ k : Fin m, d k • Matrix.single k k (1 : ℂ) := by
  ext a b; rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab; simp [Matrix.single_apply]
  · simp only [Matrix.diagonal_apply_ne _ hab, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      mul_ite, mul_one, mul_zero]
    exact (Finset.sum_eq_zero fun c _ ↦
      ite_eq_right_iff.mpr fun ⟨hca, hcb⟩ ↦ (hab (hca.symm.trans hcb)).elim).symm

/-- Matrix complex derivative `HasDerivAt` for `dysonRightSol γ` on `TauCeti.extNonnegReals`. -/
theorem hasDerivAt_dysonRightSol {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    HasDerivAt (dysonRightSol γ)
      (Matrix.diagonal fun j ↦ deriv (fun w ↦ dysonRightEntry γ w j) z) z := by
  have hfun : dysonRightSol γ =
      fun w ↦ ∑ j : Fin p, dysonRightEntry γ w j • Matrix.single j j (1 : ℂ) :=
    funext fun w ↦ (dysonRightSol_def γ w).trans (diagonal_eq_sum_single (dysonRightEntry γ w))
  rw [hfun, diagonal_eq_sum_single]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  rw [deriv_dysonRightEntry_eq_integral γ hz j]
  exact (hasDerivAt_dysonRightEntry γ hz j).smul_const (Matrix.single j j (1 : ℂ))

/-- Matrix complex derivative `HasDerivAt` for `dysonLeftSol γ` on `TauCeti.extNonnegReals`. -/
theorem hasDerivAt_dysonLeftSol {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    HasDerivAt (dysonLeftSol γ)
      (Matrix.diagonal fun i ↦ deriv (fun w ↦ dysonLeftEntry γ w i) z) z := by
  have hfun : dysonLeftSol γ =
      fun w ↦ ∑ i : Fin n, dysonLeftEntry γ w i • Matrix.single i i (1 : ℂ) :=
    funext fun w ↦ (dysonLeftSol_def γ w).trans (diagonal_eq_sum_single (dysonLeftEntry γ w))
  rw [hfun, diagonal_eq_sum_single]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  rw [deriv_dysonLeftEntry_eq_integral γ hz i]
  exact (hasDerivAt_dysonLeftEntry γ hz i).smul_const (Matrix.single i i (1 : ℂ))

/-- Matrix derivative `deriv (dysonRightSol γ) z` is the diagonal matrix of entrywise
derivatives. -/
theorem deriv_dysonRightSol_eq_diagonal {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    deriv (dysonRightSol γ) z =
      Matrix.diagonal fun j ↦ deriv (fun w ↦ dysonRightEntry γ w j) z :=
  (hasDerivAt_dysonRightSol γ hz).deriv

/-- Matrix derivative `deriv (dysonLeftSol γ) z` is the diagonal matrix of entrywise
derivatives. -/
theorem deriv_dysonLeftSol_eq_diagonal {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) :
    deriv (dysonLeftSol γ) z =
      Matrix.diagonal fun i ↦ deriv (fun w ↦ dysonLeftEntry γ w i) z :=
  (hasDerivAt_dysonLeftSol γ hz).deriv

/-- On `(-∞, 0)`, `deriv (fun z ↦ dysonRightEntry γ z j) (-lam)` has zero imaginary part. -/
@[simp] theorem deriv_dysonRightEntry_neg_ofReal_im {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    (deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ))).im = 0 := by
  rw [deriv_dysonRightEntry_eq_integral γ (neg_ofReal_mem_extNonnegReals hlam) j,
    (integral_inv_add_sq_props (dysonRightMeasure_compl_Ici_zero γ j) hlam).1, Complex.ofReal_im]

/-- On `(-∞, 0)`, `deriv (fun z ↦ dysonLeftEntry γ z i) (-lam)` has zero imaginary part. -/
@[simp] theorem deriv_dysonLeftEntry_neg_ofReal_im {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    (deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ))).im = 0 := by
  rw [deriv_dysonLeftEntry_eq_integral γ (neg_ofReal_mem_extNonnegReals hlam) i,
    (integral_inv_add_sq_props (dysonLeftMeasure_compl_Ici_zero γ i) hlam).1, Complex.ofReal_im]

/-- Real integral representation for `Re(deriv (dysonRightEntry γ · j) (-lam))` for `0 < lam`. -/
theorem deriv_dysonRightEntry_neg_ofReal_re_eq_integral {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    (deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ))).re =
      ∫ w : ℝ, ((w + lam) ^ 2)⁻¹ ∂(dysonRightMeasure γ j) := by
  rw [deriv_dysonRightEntry_eq_integral γ (neg_ofReal_mem_extNonnegReals hlam) j,
    (integral_inv_add_sq_props (dysonRightMeasure_compl_Ici_zero γ j) hlam).1, Complex.ofReal_re]

/-- Real integral representation for `Re(deriv (dysonLeftEntry γ · i) (-lam))` for `0 < lam`. -/
theorem deriv_dysonLeftEntry_neg_ofReal_re_eq_integral {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    (deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ))).re =
      ∫ w : ℝ, ((w + lam) ^ 2)⁻¹ ∂(dysonLeftMeasure γ i) := by
  rw [deriv_dysonLeftEntry_eq_integral γ (neg_ofReal_mem_extNonnegReals hlam) i,
    (integral_inv_add_sq_props (dysonLeftMeasure_compl_Ici_zero γ i) hlam).1, Complex.ofReal_re]

/-- Strict positivity `0 < (deriv (dysonRightEntry γ · j) (-lam)).re` for `0 < lam`. -/
theorem deriv_dysonRightEntry_neg_ofReal_re_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    0 < (deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ))).re := by
  rw [deriv_dysonRightEntry_neg_ofReal_re_eq_integral γ hlam j]
  exact (integral_inv_add_sq_props (dysonRightMeasure_compl_Ici_zero γ j) hlam).2.1

/-- Strict positivity `0 < (deriv (dysonLeftEntry γ · i) (-lam)).re` for `0 < lam`. -/
theorem deriv_dysonLeftEntry_neg_ofReal_re_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    0 < (deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ))).re := by
  rw [deriv_dysonLeftEntry_neg_ofReal_re_eq_integral γ hlam i]
  exact (integral_inv_add_sq_props (dysonLeftMeasure_compl_Ici_zero γ i) hlam).2.1

/-- Upper bound `(deriv (dysonRightEntry γ · j) (-lam)).re ≤ (lam ^ 2)⁻¹` for `0 < lam`. -/
theorem deriv_dysonRightEntry_neg_ofReal_re_le_inv_sq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    (deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ))).re ≤ (lam ^ 2)⁻¹ := by
  rw [deriv_dysonRightEntry_neg_ofReal_re_eq_integral γ hlam j]
  exact (integral_inv_add_sq_props (dysonRightMeasure_compl_Ici_zero γ j) hlam).2.2

/-- Upper bound `(deriv (dysonLeftEntry γ · i) (-lam)).re ≤ (lam ^ 2)⁻¹` for `0 < lam`. -/
theorem deriv_dysonLeftEntry_neg_ofReal_re_le_inv_sq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    (deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ))).re ≤ (lam ^ 2)⁻¹ := by
  rw [deriv_dysonLeftEntry_neg_ofReal_re_eq_integral γ hlam i]
  exact (integral_inv_add_sq_props (dysonLeftMeasure_compl_Ici_zero γ i) hlam).2.2

private lemma tendsto_zero_of_norm_le_inv (f : ℝ → ℂ)
    (h : ∀ lam : ℝ, 0 < lam → ‖f lam‖ ≤ lam⁻¹) : Tendsto f atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono h) tendsto_inv_atTop_zero

/-- High-regularization limit `dysonRightEntry γ (-lam) j → 0` as `lam → +∞`. -/
theorem tendsto_dysonRightEntry_neg_atTop {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    Tendsto (fun lam : ℝ ↦ dysonRightEntry γ (-(lam : ℂ)) j) atTop (𝓝 0) :=
  tendsto_zero_of_norm_le_inv _ fun lam hlam ↦ by
    simpa [Complex.nonnegDist_neg_ofReal hlam.le] using
      norm_dysonRightEntry_le γ (neg_ofReal_mem_extNonnegReals hlam) j

/-- High-regularization limit `dysonLeftEntry γ (-lam) i → 0` as `lam → +∞`. -/
theorem tendsto_dysonLeftEntry_neg_atTop {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    Tendsto (fun lam : ℝ ↦ dysonLeftEntry γ (-(lam : ℂ)) i) atTop (𝓝 0) :=
  tendsto_zero_of_norm_le_inv _ fun lam hlam ↦ by
    simpa [Complex.nonnegDist_neg_ofReal hlam.le] using
      norm_dysonLeftEntry_le γ (neg_ofReal_mem_extNonnegReals hlam) i

/-- High-regularization limit `lam * deriv (dysonRightEntry γ · j) (-lam) → 0` as `lam → +∞`. -/
theorem tendsto_mul_deriv_dysonRightEntry_neg_atTop {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) :
    Tendsto (fun lam : ℝ ↦ (lam : ℂ) * deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ)))
      atTop (𝓝 0) :=
  tendsto_zero_of_norm_le_inv _ fun lam hlam ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    calc lam * ‖deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ))‖
        ≤ lam * (Complex.nonnegDist (-(lam : ℂ)) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (norm_deriv_dysonRightEntry_le γ (neg_ofReal_mem_extNonnegReals hlam) j) hlam.le
      _ = lam⁻¹ := by
          rw [Complex.nonnegDist_neg_ofReal hlam.le, sq, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ hlam.ne', one_mul]

/-- High-regularization limit `lam * deriv (dysonLeftEntry γ · i) (-lam) → 0` as `lam → +∞`. -/
theorem tendsto_mul_deriv_dysonLeftEntry_neg_atTop {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) :
    Tendsto (fun lam : ℝ ↦ (lam : ℂ) * deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ)))
      atTop (𝓝 0) :=
  tendsto_zero_of_norm_le_inv _ fun lam hlam ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    calc lam * ‖deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ))‖
        ≤ lam * (Complex.nonnegDist (-(lam : ℂ)) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (norm_deriv_dysonLeftEntry_le γ (neg_ofReal_mem_extNonnegReals hlam) i) hlam.le
      _ = lam⁻¹ := by
          rw [Complex.nonnegDist_neg_ofReal hlam.le, sq, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ hlam.ne', one_mul]

/-- High-regularization limit `lam ^ 2 * deriv (dysonRightEntry γ · j) (-lam) → 1` as `lam → +∞`. -/
theorem tendsto_sq_mul_deriv_dysonRightEntry_neg_atTop {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) :
    Tendsto (fun lam : ℝ ↦ ((lam : ℂ) ^ 2) * deriv (fun z ↦ dysonRightEntry γ z j) (-(lam : ℂ)))
      atTop (𝓝 1) := by
  have hreal := (Complex.continuous_ofReal.tendsto 1).comp
    (tendsto_sq_mul_integral_inv_add_sq_atTop (dysonRightMeasure_compl_Ici_zero γ j))
  rw [Complex.ofReal_one] at hreal
  refine hreal.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [deriv_dysonRightEntry_eq_integral γ (neg_ofReal_mem_extNonnegReals hlam) j,
    (integral_inv_add_sq_props (dysonRightMeasure_compl_Ici_zero γ j) hlam).1]
  push_cast; rfl

/-- High-regularization limit `lam ^ 2 * deriv (dysonLeftEntry γ · i) (-lam) → 1` as `lam → +∞`. -/
theorem tendsto_sq_mul_deriv_dysonLeftEntry_neg_atTop {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) :
    Tendsto (fun lam : ℝ ↦ ((lam : ℂ) ^ 2) * deriv (fun z ↦ dysonLeftEntry γ z i) (-(lam : ℂ)))
      atTop (𝓝 1) := by
  have hreal := (Complex.continuous_ofReal.tendsto 1).comp
    (tendsto_sq_mul_integral_inv_add_sq_atTop (dysonLeftMeasure_compl_Ici_zero γ i))
  rw [Complex.ofReal_one] at hreal
  refine hreal.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [deriv_dysonLeftEntry_eq_integral γ (neg_ofReal_mem_extNonnegReals hlam) i,
    (integral_inv_add_sq_props (dysonLeftMeasure_compl_Ici_zero γ i) hlam).1]
  push_cast; rfl

end BoundsAndDerivatives

/-! ### Exact Dyson trace duality -/

section TraceDuality

/-- Exact Dyson trace duality: across `TauCeti.extNonnegReals`,
`(-z) * ((dysonLeftSol γ z).trace - (dysonRightSol γ z).trace) = n - p`. -/
theorem neg_mul_trace_dysonLeftSol_sub_dysonRightSol {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    (-z) * ((dysonLeftSol γ z).trace - (dysonRightSol γ z).trace) = (n : ℂ) - (p : ℂ) := by
  have hsol := (isBipartiteDysonSol_iff _ _ _ _).mp (isBipartiteDysonSol_dysonEntry γ hz)
  have hR : ∀ j : Fin p, 1 + z * dysonRightEntry γ z j =
      -((((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
        (z * dysonRightEntry γ z j * dysonLeftEntry γ z i)) := fun j ↦ by
    have hmul : dysonRightEntry γ z j *
        (z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonLeftEntry γ z i)) = -1 := by
      rw [(hsol.1 j).2, neg_mul, inv_mul_cancel₀ (hsol.1 j).1]
    have hexp : dysonRightEntry γ z j *
        (z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonLeftEntry γ z i)) =
        z * dysonRightEntry γ z j + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
            (z * dysonRightEntry γ z j * dysonLeftEntry γ z i) := by
      simp only [mul_add, mul_one, Finset.mul_sum]; ring_nf
    linear_combination hmul - hexp
  have hL : ∀ i : Fin n, 1 + z * dysonLeftEntry γ z i =
      -((((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) *
        (z * dysonRightEntry γ z j * dysonLeftEntry γ z i)) := fun i ↦ by
    have hmul : dysonLeftEntry γ z i *
        (z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonRightEntry γ z j)) = -1 := by
      rw [(hsol.2 i).2, neg_mul, inv_mul_cancel₀ (hsol.2 i).1]
    have hexp : dysonLeftEntry γ z i *
        (z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonRightEntry γ z j)) =
        z * dysonLeftEntry γ z i + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) *
            (z * dysonRightEntry γ z j * dysonLeftEntry γ z i) := by
      simp only [mul_add, mul_one, Finset.mul_sum]; ring_nf
    linear_combination hmul - hexp
  have hsumR : ∑ j : Fin p, (1 + z * dysonRightEntry γ z j) =
      -((((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin p, ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
        (z * dysonRightEntry γ z j * dysonLeftEntry γ z i)) := by
    simp_rw [hR, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hsumL : ∑ i : Fin n, (1 + z * dysonLeftEntry γ z i) =
      -((((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin p, ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
        (z * dysonRightEntry γ z j * dysonLeftEntry γ z i)) := by
    simp_rw [hL, Finset.sum_neg_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have heq : ∑ i : Fin n, (1 + z * dysonLeftEntry γ z i) =
      ∑ j : Fin p, (1 + z * dysonRightEntry γ z j) := hsumL.trans hsumR.symm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at heq
  rw [dysonLeftSol_def, dysonRightSol_def, Matrix.trace_diagonal, Matrix.trace_diagonal]
  linear_combination -heq

/-- Differentiated Dyson trace duality: across `TauCeti.extNonnegReals`,
`(-z) ^ 2 * ((deriv (dysonLeftSol γ) z).trace - (deriv (dysonRightSol γ) z).trace) = n - p`. -/
theorem neg_sq_mul_trace_deriv_dysonLeftSol_sub {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    (-z) ^ 2 * ((deriv (dysonLeftSol γ) z).trace - (deriv (dysonRightSol γ) z).trace) =
      (n : ℂ) - (p : ℂ) := by
  let g : ℂ → ℂ := fun w ↦ (dysonLeftSol γ w).trace - (dysonRightSol γ w).trace
  have hg_deriv : HasDerivAt g
      ((deriv (dysonLeftSol γ) z).trace - (deriv (dysonRightSol γ) z).trace) z := by
    have hL : HasDerivAt (fun w ↦ (dysonLeftSol γ w).trace)
        (∑ i : Fin n, deriv (fun w ↦ dysonLeftEntry γ w i) z) z := by
      rw [show (fun w ↦ (dysonLeftSol γ w).trace) = fun w ↦ ∑ i : Fin n, dysonLeftEntry γ w i from
        funext fun w ↦ by rw [dysonLeftSol_def, Matrix.trace_diagonal]]
      exact HasDerivAt.fun_sum fun i _ ↦
        (deriv_dysonLeftEntry_eq_integral γ hz i).symm ▸ hasDerivAt_dysonLeftEntry γ hz i
    have hR : HasDerivAt (fun w ↦ (dysonRightSol γ w).trace)
        (∑ j : Fin p, deriv (fun w ↦ dysonRightEntry γ w j) z) z := by
      rw [show (fun w ↦ (dysonRightSol γ w).trace) =
        fun w ↦ ∑ j : Fin p, dysonRightEntry γ w j from
          funext fun w ↦ by rw [dysonRightSol_def, Matrix.trace_diagonal]]
      exact HasDerivAt.fun_sum fun j _ ↦
        (deriv_dysonRightEntry_eq_integral γ hz j).symm ▸ hasDerivAt_dysonRightEntry γ hz j
    rw [deriv_dysonLeftSol_eq_diagonal γ hz, deriv_dysonRightSol_eq_diagonal γ hz,
      Matrix.trace_diagonal, Matrix.trace_diagonal]
    exact hL.sub hR
  have hprod : HasDerivAt (fun w ↦ w * g w)
      (1 * g z + z * ((deriv (dysonLeftSol γ) z).trace - (deriv (dysonRightSol γ) z).trace)) z :=
    (hasDerivAt_id z).mul hg_deriv
  have hconst : HasDerivAt (fun w ↦ w * g w) 0 z :=
    (hasDerivAt_const z ((p : ℂ) - (n : ℂ))).congr_of_eventuallyEq <|
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨TauCeti.extNonnegReals,
        TauCeti.isOpen_extNonnegReals.mem_nhds hz, fun w hw ↦ by
          dsimp only [g]; linear_combination -neg_mul_trace_dysonLeftSol_sub_dysonRightSol γ hw⟩
  have hzero := hprod.unique hconst
  have hid := neg_mul_trace_dysonLeftSol_sub_dysonRightSol γ hz
  dsimp only [g] at hzero
  linear_combination z * hzero + hid

end TraceDuality

/-! ### Quasi-doubly-stochastic reduction to Marchenko--Pastur and benchmark witnesses -/

section MarchenkoPasturReduction

private lemma quasiDoublyStochastic_im_pos_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1)
    {z : ℂ} (hz : 0 < z.im) :
    (∀ j : Fin p, dysonRightEntry γ z j =
        resolventTransform (marchenkoPasturMeasure ((p : ℝ) / (n : ℝ))) z) ∧
      (∀ i : Fin n, dysonLeftEntry γ z i =
        companionMPStieltjes ((p : ℝ) / (n : ℝ)) z) := by
  set κ : ℝ := (p : ℝ) / (n : ℝ)
  have hκ : 0 < κ := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hn)
  let _ : IsProbabilityMeasure (marchenkoPasturMeasure κ) :=
    isProbabilityMeasure_marchenkoPasturMeasure hκ.le
  have hz_slit : z ∈ slitRight := mem_slitRight_of_im_ne_zero hz.ne'
  have hz0 : z ≠ 0 := ne_zero_of_mem_slitRight hz_slit
  set m : ℂ := resolventTransform (marchenkoPasturMeasure κ) z
  set v : ℂ := companionMPStieltjes κ z
  have hv_rel : v = (κ : ℂ) * m + ((κ : ℂ) - 1) / z := by
    dsimp only [m, v]; rw [marchenkoPasturMeasure_eq_marchenkoPastur hκ.le]
    exact companionMPStieltjes_eq_mul_marchenkoPastur_add hκ hz_slit
  have hzv : z * v + 1 - (κ : ℂ) = (κ : ℂ) * z * m := by rw [hv_rel]; field_simp [hz0]; ring
  have h1v_ne : 1 + v ≠ 0 := one_add_companionMPStieltjes_ne_zero hκ hz_slit
  have hz1v_ne : z * (1 + v) ≠ 0 := mul_one_add_companionMPStieltjes_ne_zero hκ hz_slit
  have hm_prod : m * (z * (1 + v)) = -1 := by
    have hκ_prod : (κ : ℂ) * (m * (z * (1 + v)) + 1) = 0 := by
      calc (κ : ℂ) * (m * (z * (1 + v)) + 1)
          = ((κ : ℂ) * z * m) * (1 + v) + (κ : ℂ) := by ring
        _ = (z * v + 1 - (κ : ℂ)) * (1 + v) + (κ : ℂ) := by rw [← hzv]
        _ = z * v ^ 2 + (1 - (κ : ℂ) + z) * v + 1 := by ring
        _ = 0 := companionMPStieltjes_quad_eq hκ hz_slit
    linear_combination
      (mul_eq_zero.mp hκ_prod).resolve_left (Complex.ofReal_ne_zero.mpr hκ.ne')
  have hm_inv : m = -(z * (1 + v))⁻¹ :=
    mul_right_cancel₀ hz1v_ne (by rw [hm_prod, neg_mul, inv_mul_cancel₀ hz1v_ne])
  have hzkm_eq : z * (1 + (κ : ℂ) * m) = z - (κ : ℂ) / (1 + v) := by
    rw [hm_inv]; field_simp [hz0, h1v_ne]; ring
  have hv_inv_raw : v = -(z - (κ : ℂ) / (1 + v))⁻¹ := companionMPStieltjes_eq_neg_inv hκ hz_slit
  have hv_im_pos : 0 < v.im := im_companionMPStieltjes_pos_of_im_pos hκ hz
  have hzkm_ne : z * (1 + (κ : ℂ) * m) ≠ 0 := by
    rw [hzkm_eq]; intro h0; rw [h0, inv_zero, neg_zero] at hv_inv_raw
    simp [hv_inv_raw] at hv_im_pos
  have hv_inv : v = -(z * (1 + (κ : ℂ) * m))⁻¹ := by rw [hzkm_eq, ← hv_inv_raw]
  have hsol : IsBipartiteDysonSol γ z (fun _ ↦ m) (fun _ ↦ v) := by
    rw [isBipartiteDysonSol_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hcj : ((((n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 : ℝ)) : ℂ) = 1 := by exact_mod_cast hcol j
      have hsum_j : (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * v = v := by
        rw [← Finset.sum_mul, ← mul_assoc]; simpa [Complex.ofReal_sum] using congrArg (· * v) hcj
      rw [hsum_j]; exact ⟨hz1v_ne, hm_inv⟩
    · have hri : ((((n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 : ℝ)) : ℂ) = (κ : ℂ) := by
        exact_mod_cast hrow i
      have hsum_i : (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * m = (κ : ℂ) * m := by
        rw [← Finset.sum_mul, ← mul_assoc]; simpa [Complex.ofReal_sum] using congrArg (· * m) hri
      rw [hsum_i]; exact ⟨hzkm_ne, hv_inv⟩
  have hm_im_pos : 0 < m.im :=
    MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hzm_im_nn : 0 ≤ (z * m).im := by
    have hzm : z * m = -(1 + v)⁻¹ := by
      rw [hm_inv, mul_neg, mul_inv_rev, mul_comm (1 + v)⁻¹ z⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hz0, one_mul]
    rw [hzm, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_nonneg (by simpa using hv_im_pos.le) (Complex.normSq_nonneg _)
  obtain ⟨hT, hTtilde⟩ := eq_dysonEntry_of_isBipartiteDysonSol_im_pos γ hz hsol
    (fun _ ↦ hm_im_pos) (fun _ ↦ hzm_im_nn)
  exact ⟨fun j ↦ (congrFun hT j).symm, fun i ↦ (congrFun hTtilde i).symm⟩

/-- Under quasi-doubly-stochastic variance-profile normalization, each feature-space Kac--Krein
measure `dysonRightMeasure γ j` equals `marchenkoPasturMeasure (p / n)`. -/
theorem dysonRightMeasure_eq_marchenkoPasturMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1) (j : Fin p) :
    dysonRightMeasure γ j = marchenkoPasturMeasure ((p : ℝ) / (n : ℝ)) := by
  let _ : IsProbabilityMeasure (marchenkoPasturMeasure ((p : ℝ) / (n : ℝ))) :=
    isProbabilityMeasure_marchenkoPasturMeasure (by positivity)
  exact (eq_dysonRightMeasure_of_resolventTransform_eq γ j fun _ hz ↦
    ((quasiDoublyStochastic_im_pos_eq γ hn hp hrow hcol hz).1 j).symm).symm

/-- Under quasi-doubly-stochastic variance-profile normalization, each sample-space companion
Kac--Krein measure `dysonLeftMeasure γ i` equals
`generalizedCompanionMPMeasure (p / n) (Measure.dirac 1)`. -/
theorem dysonLeftMeasure_eq_generalizedCompanionMPMeasure {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1) (i : Fin n) :
    dysonLeftMeasure γ i = generalizedCompanionMPMeasure ((p : ℝ) / (n : ℝ)) (Measure.dirac 1) := by
  let _ : IsProbabilityMeasure
      (generalizedCompanionMPMeasure ((p : ℝ) / (n : ℝ)) (Measure.dirac 1)) :=
    isProbabilityMeasure_generalizedCompanionMPMeasure (by positivity)
      isCompactNonnegProbMeasure_dirac_one
  refine (eq_dysonLeftMeasure_of_resolventTransform_eq γ i fun _ hz ↦ ?_).symm
  rw [← companionMPStieltjes_def]
  exact ((quasiDoublyStochastic_im_pos_eq γ hn hp hrow hcol hz).2 i).symm

/-- Under quasi-doubly-stochastic variance-profile normalization, `dysonRightEntry γ z j` equals
the resolvent transform of `marchenkoPasturMeasure (p / n)` across `TauCeti.extNonnegReals`. -/
theorem dysonRightEntry_eq_resolventTransform_marchenkoPastur {n p : ℕ}
    (γ : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    dysonRightEntry γ z j =
      resolventTransform (marchenkoPasturMeasure ((p : ℝ) / (n : ℝ))) z := by
  rw [dysonRightEntry_eq_resolventTransform γ hz j,
    dysonRightMeasure_eq_marchenkoPasturMeasure γ hn hp hrow hcol j]

/-- Under quasi-doubly-stochastic variance-profile normalization, `dysonLeftEntry γ z i` equals
`companionMPStieltjes (p / n) z` across `TauCeti.extNonnegReals`. -/
theorem dysonLeftEntry_eq_companionMPStieltjes {n p : ℕ}
    (γ : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n) (hp : 0 < p)
    (hrow : ∀ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 = (p : ℝ) / (n : ℝ))
    (hcol : ∀ j : Fin p, (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 = 1)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    dysonLeftEntry γ z i = companionMPStieltjes ((p : ℝ) / (n : ℝ)) z := by
  rw [dysonLeftEntry_eq_resolventTransform γ hz i,
    dysonLeftMeasure_eq_generalizedCompanionMPMeasure γ hn hp hrow hcol i, companionMPStieltjes_def]

/-- For the zero variance profile `γ = 0`, `dysonRightEntry 0 z j = -z⁻¹` across
`TauCeti.extNonnegReals`. -/
@[simp] theorem dysonRightEntry_zero {n p : ℕ} {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals)
    (j : Fin p) : dysonRightEntry (0 : Matrix (Fin n) (Fin p) ℝ) z j = -z⁻¹ := by
  rw [dysonRightEntry_eq 0 hz j]; simp

/-- For the zero variance profile `γ = 0`, `dysonLeftEntry 0 z i = -z⁻¹` across
`TauCeti.extNonnegReals`. -/
@[simp] theorem dysonLeftEntry_zero {n p : ℕ} {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals)
    (i : Fin n) : dysonLeftEntry (0 : Matrix (Fin n) (Fin p) ℝ) z i = -z⁻¹ := by
  rw [dysonLeftEntry_eq 0 hz i]; simp

/-- Benchmark witness: for the zero variance profile `γ = 0`, `dysonRightMeasure 0 j` is the
point mass `Measure.dirac 0`. -/
@[simp] theorem dysonRightMeasure_zero {n p : ℕ} (j : Fin p) :
    dysonRightMeasure (0 : Matrix (Fin n) (Fin p) ℝ) j = Measure.dirac 0 := by
  refine (eq_dysonRightMeasure_of_resolventTransform_eq 0 j fun z hz ↦ ?_).symm
  rw [resolventTransform_dirac, dysonRightEntry_zero
    (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne') j]
  simp [resolvent, Ring.inverse_eq_inv']

/-- Benchmark witness: for the zero variance profile `γ = 0`, `dysonLeftMeasure 0 i` is the
point mass `Measure.dirac 0`. -/
@[simp] theorem dysonLeftMeasure_zero {n p : ℕ} (i : Fin n) :
    dysonLeftMeasure (0 : Matrix (Fin n) (Fin p) ℝ) i = Measure.dirac 0 := by
  refine (eq_dysonLeftMeasure_of_resolventTransform_eq 0 i fun z hz ↦ ?_).symm
  rw [resolventTransform_dirac, dysonLeftEntry_zero
    (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne') i]
  simp [resolvent, Ring.inverse_eq_inv']

/-- For every `κ > 0`, `marchenkoPasturMeasure κ` is distinct from `Measure.dirac 0`. -/
theorem marchenkoPasturMeasure_ne_dirac_zero {κ : ℝ} (hκ : 0 < κ) :
    marchenkoPasturMeasure κ ≠ Measure.dirac 0 := by
  intro heq
  set y : ℝ≥0 := ⟨κ, hκ.le⟩
  have hmem : (I : ℂ) ∉ algebraMap ℝ ℂ '' (TauCeti.Probability.marchenkoPastur y).support := by
    rintro ⟨_, _, ht⟩
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using (congrArg Complex.im ht).symm)
  have hq := TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero hmem
  have hm : resolventTransform (TauCeti.Probability.marchenkoPastur y) I = I := by
    rw [← marchenkoPasturMeasure_coe_nnreal, show (y : ℝ) = κ from rfl, heq,
      resolventTransform_dirac]
    simp [resolvent, Ring.inverse_eq_inv']
  rw [hm, show (y : ℂ) = (κ : ℂ) from rfl] at hq
  have hI : (-I : ℂ) = 0 := by
    calc (-I : ℂ)
        = ((κ : ℂ) * I * (I * I) + (I + (κ : ℂ) - 1) * I + 1) -
            ((κ : ℂ) * I + 1) * (I ^ 2 + 1) := by ring
      _ = 0 := by rw [hq, Complex.I_sq]; ring
  exact Complex.I_ne_zero (neg_eq_zero.mp hI)

/-- Benchmark witness: for the all-ones profile `γ_{ij} = 1` with `0 < n` and `j : Fin p`,
`dysonRightMeasure` equals `marchenkoPasturMeasure (p / n)` and is strictly distinct from
`Measure.dirac 0`. -/
theorem dysonRightMeasure_ones_ne_dirac_zero {n p : ℕ} (hn : 0 < n) (j : Fin p) :
    dysonRightMeasure (Matrix.of fun (_ : Fin n) (_ : Fin p) ↦ (1 : ℝ)) j =
      marchenkoPasturMeasure ((p : ℝ) / (n : ℝ)) ∧
    dysonRightMeasure (Matrix.of fun (_ : Fin n) (_ : Fin p) ↦ (1 : ℝ)) j ≠
      Measure.dirac 0 := by
  have hp : 0 < p := j.pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrow : ∀ i : Fin n,
      (n : ℝ)⁻¹ * ∑ k : Fin p, (Matrix.of (fun (_ : Fin n) (_ : Fin p) ↦ (1 : ℝ)) i k) ^ 2 =
        (p : ℝ) / (n : ℝ) := fun _ ↦ by simp [div_eq_inv_mul]
  have hcol : ∀ k : Fin p,
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Matrix.of (fun (_ : Fin n) (_ : Fin p) ↦ (1 : ℝ)) i k) ^ 2 =
        1 := fun _ ↦ by simp [inv_mul_cancel₀ hn0]
  have heq := dysonRightMeasure_eq_marchenkoPasturMeasure _ hn hp hrow hcol j
  exact ⟨heq, heq ▸ marchenkoPasturMeasure_ne_dirac_zero
    (div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hn))⟩

end MarchenkoPasturReduction

end ProbabilityTheory
