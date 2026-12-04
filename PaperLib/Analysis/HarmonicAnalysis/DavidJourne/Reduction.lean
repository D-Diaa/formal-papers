module

public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.ParaproductKernel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

/-!
# Paraproduct $T(1)$ Tail and Calderón Reproducing Helpers

Provides Calderón–Zygmund integrability helpers and the truncated-scale reproducing identities
used to establish $\Pi_b(1) = b$ and $\Pi_b^t(1) = 0$ in `ZeroReduction.lean`:

* `MeasureTheory.czKernel_offDiagonal_integrable`, `MeasureTheory.czKernel_tail_integrable`:
  integrability of off-diagonal and tail pairings against standard Calderón–Zygmund kernels.
* `MeasureTheory.paraproduct_t1_tail_eq`: combines the cutoff term $\Pi_b(\eta, \psi)$ with the
  off-diagonal tail integral into the full-scale Calderón integral.
* `MeasureTheory.paraproduct_t1_Ioc_eq`: evaluates the truncated-scale Calderón integral on
  $( \varepsilon, M ]$ as the difference of $\Theta_\varepsilon * \psi$ and $\Theta_M * \psi$
  pairings against $b$.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

section ReductionHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

omit [Nontrivial V] in
theorem lintegral_enorm_calderonPhiT_sub_left {t : ℝ} (ht : 0 < t) (z : V) :
    ∫⁻ y : V, ‖calderonPhiT t (z - y)‖ₑ = 1 := by
  have heq : (fun y : V ↦ ‖calderonPhiT t (z - y)‖ₑ) = fun y : V ↦ ‖calderonPhiT t (y - z)‖ₑ := by
    ext y; rw [show z - y = -(y - z) by abel, calderonPhiT_neg]
  rw [heq, lintegral_enorm_calderonPhiT_sub ht z]

omit [Nontrivial V] in
theorem integral_calderonPhiT_sub_left {t : ℝ} (ht : 0 < t) (z : V) :
    ∫ y : V, calderonPhiT t (z - y) = 1 := by
  simpa using (integral_sub_left_eq_self (calderonPhiT t) volume z).trans (integral_calderonPhiT ht)

omit [Nontrivial V] in
theorem integral_calderonPsiT_sub_right {t : ℝ} (ht : 0 < t) (z : V) :
    ∫ y : V, calderonPsiT t (y - z) = 0 := by
  simpa using (integral_sub_right_eq_self (calderonPsiT t) z).trans (integral_calderonPsiT ht)

omit [Nontrivial V] in
theorem lintegral_enorm_calderonPsiT_sub {t : ℝ} (ht : 0 < t) (z : V) :
    ∫⁻ y : V, ‖calderonPsiT t (y - z)‖ₑ = ∫⁻ u : V, ‖calderonPsi u‖ₑ := by
  have hcont : Continuous (fun y : V ↦ ‖calderonPsiT t (y - z)‖) :=
    ((continuous_calderonPsiT t).comp (continuous_id.sub continuous_const)).norm
  have hcs : HasCompactSupport (fun y : V ↦ ‖calderonPsiT t (y - z)‖) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z t) fun y hy ↦ by
      by_contra hnot
      have h0 : calderonPsiT t (y - z) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot <| by
        have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht hm)
        rw [mem_closedBall, dist_eq_norm]; linarith
      exact hy (by dsimp only; rw [h0, norm_zero])
  have hint : Integrable (fun y : V ↦ ‖calderonPsiT t (y - z)‖) volume :=
    hcont.integrable_of_hasCompactSupport hcs
  have hint0 : Integrable (fun u : V ↦ ‖calderonPsi u‖) volume :=
    (contDiff_calderonPsi.continuous.integrable_of_hasCompactSupport
      hasCompactSupport_calderonPsi).norm
  have heq1 : ∫⁻ y : V, ‖calderonPsiT t (y - z)‖ₑ =
      ENNReal.ofReal (∫ y : V, ‖calderonPsiT t (y - z)‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun y ↦ (ofReal_norm _).symm
  have heq2 : ∫⁻ u : V, ‖calderonPsi u‖ₑ = ENNReal.ofReal (∫ u : V, ‖calderonPsi u‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint0 (.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun u ↦ (ofReal_norm _).symm
  rw [heq1, heq2]
  congr 1
  have hshift : ∫ y : V, ‖calderonPsiT t (y - z)‖ = ∫ u : V, ‖calderonPsiT t u‖ :=
    integral_sub_right_eq_self (fun u : V ↦ ‖calderonPsiT t u‖) z
  rw [hshift]
  have hfn : (fun u : V ↦ ‖calderonPsiT t u‖) = calderonDilate (fun u : V ↦ ‖calderonPsi u‖) t := by
    ext u
    rw [calderonPsiT_apply, calderonDilate_apply, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht _).le)]
  rw [hfn, integral_calderonDilate ht]

omit [Nontrivial V] in
/-- Integrability of the off-diagonal kernel pairing `K x y * φ y * ψ x` for disjointly supported
test functions `φ, ψ` and any standard Calderón–Zygmund kernel `K`. -/
theorem czKernel_offDiagonal_integrable {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) {φ ψ : 𝓓((⊤ : Opens V), ℝ)}
    (hdisj : Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ))) :
    Integrable (fun p : V × V ↦ K p.1 p.2 * (φ p.2 : ℂ) * (ψ p.1 : ℂ))
      ((volume : Measure V).prod (volume : Measure V)) := by
  obtain ⟨d, hd, hdist⟩ : ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ tsupport (ψ : V → ℝ), ∀ y ∈ tsupport (φ : V → ℝ), d ≤ dist x y := by
    by_cases hne : (tsupport (ψ : V → ℝ) ×ˢ tsupport (φ : V → ℝ)).Nonempty
    · obtain ⟨⟨x₀, y₀⟩, hmem, hmin⟩ :=
        (ψ.hasCompactSupport.isCompact.prod φ.hasCompactSupport.isCompact).exists_isMinOn
          hne continuous_dist.continuousOn
      exact ⟨dist x₀ y₀, dist_pos.mpr fun heq ↦ hdisj.le_bot ⟨hmem.2, heq ▸ hmem.1⟩,
        fun x hx y hy ↦ hmin (show (x, y) ∈ _ from ⟨hx, hy⟩)⟩
    · exact ⟨1, one_pos, fun x hx y hy ↦ False.elim (hne ⟨(x, y), hx, hy⟩)⟩
  set n := finrank ℝ V
  have hK_sm : StronglyMeasurable (Function.uncurry K) := hK.2.1
  have hmeas : AEStronglyMeasurable (fun p : V × V ↦ K p.1 p.2 * (φ p.2 : ℂ) * (ψ p.1 : ℂ))
      ((volume : Measure V).prod (volume : Measure V)) :=
    ((hK_sm.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (φ.continuous.comp continuous_snd)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp (ψ.continuous.comp continuous_fst)).aestronglyMeasurable)
  set M0 : ℝ := (C₀ : ℝ) * d ^ (-(n : ℝ))
  have hdom : Integrable (fun p : V × V ↦ M0 * (‖ψ p.1‖ * ‖φ p.2‖))
      ((volume : Measure V).prod (volume : Measure V)) :=
    (((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm).mul_prod
      ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm)).const_mul M0
  refine hdom.mono' hmeas (.of_forall fun ⟨x, y⟩ ↦ ?_)
  by_cases hx : x ∈ tsupport (ψ : V → ℝ)
  · by_cases hy : y ∈ tsupport (φ : V → ℝ)
    · have hdxy : d ≤ dist x y := hdist x hx y hy
      have hne : x ≠ y := dist_pos.mp (hd.trans_le hdxy)
      have hsz := hK.2.2.2.1 x y hne
      have hpow : dist x y ^ (-(n : ℝ)) ≤ d ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hd hdxy (neg_nonpos.mpr (Nat.cast_nonneg n))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      calc ‖K x y‖ * ‖φ y‖ * ‖ψ x‖
          ≤ ((C₀ : ℝ) * dist x y ^ (-(n : ℝ))) * ‖φ y‖ * ‖ψ x‖ := by gcongr
        _ ≤ M0 * ‖φ y‖ * ‖ψ x‖ := by
            have : (C₀ : ℝ) * dist x y ^ (-(n : ℝ)) ≤ M0 :=
              mul_le_mul_of_nonneg_left hpow C₀.coe_nonneg
            gcongr
        _ = M0 * (‖ψ x‖ * ‖φ y‖) := by ring
    · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [h0]
  · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]

/-- Tail integrability in the David–Journé `T(1)` cutoff pairing for any standard CZ kernel. -/
theorem czKernel_tail_integrable {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) {ψ η : 𝓓((⊤ : Opens V), ℝ)} {x₀ : V} {R : ℝ}
    (hR : 0 < R) (hsupp : tsupport (ψ : V → ℝ) ⊆ ball x₀ R)
    (hη : ∀ x ∈ ball x₀ (2 * R), η x = 1) :
    (∀ x : V, Integrable (fun y : V ↦ (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) volume) ∧
    Integrable (fun x : V ↦ ∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) volume := by
  set n := finrank ℝ V
  have hδ : 0 < δ := hK.2.2.1
  have hK_sm : StronglyMeasurable (Function.uncurry K) := hK.2.1
  obtain ⟨Mη, hMη⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
  set Bη : ℝ := 1 + max Mη 0
  have hBη : 0 ≤ Bη := by positivity
  have h1η : ∀ y : V, ‖(1 : ℂ) - (η y : ℂ)‖ ≤ Bη := fun y ↦
    (norm_sub_le _ _).trans (by
      rw [norm_one, Complex.norm_real]
      linarith [hMη y, le_max_left Mη 0])
  have htail : IntegrableOn (fun y : V ↦ dist y x₀ ^ (-((n : ℝ) + δ))) (ball x₀ (2 * R))ᶜ volume :=
    integrableOn_dist_rpow_neg_compl_ball x₀ (by positivity) hδ
  have htail_ind : Integrable
      ((ball x₀ (2 * R))ᶜ.indicator fun y : V ↦ dist y x₀ ^ (-((n : ℝ) + δ))) volume :=
    (integrable_indicator_iff measurableSet_ball.compl).mpr htail
  have hinner_int : ∀ x : V,
      Integrable (fun y : V ↦ (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) volume := fun x ↦ by
    by_cases hx : x ∈ tsupport (ψ : V → ℝ)
    · have hxB : dist x x₀ < R := mem_ball.mp (hsupp hx)
      have hmeas : AEStronglyMeasurable
          (fun y : V ↦ (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) volume := by
        have hKx : StronglyMeasurable (fun y : V ↦ K x y) :=
          hK_sm.comp_measurable (measurable_const.prodMk measurable_id)
        have hKx₀ : StronglyMeasurable (fun y : V ↦ K x₀ y) :=
          hK_sm.comp_measurable (measurable_const.prodMk measurable_id)
        exact (((hKx.sub hKx₀).aestronglyMeasurable.mul
          (continuous_const.sub
            (Complex.continuous_ofReal.comp η.continuous)).aestronglyMeasurable).mul
          aestronglyMeasurable_const)
      refine (htail_ind.const_mul ((C : ℝ) * R ^ δ * Bη * ‖ψ x‖)).mono' hmeas
        (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ ball x₀ (2 * R)
      · rw [indicator_of_notMem (by simpa using hy), mul_zero, hη y hy, Complex.ofReal_one,
          sub_self, mul_zero, zero_mul, norm_zero]
      · have hyc : y ∈ (ball x₀ (2 * R))ᶜ := hy
        rw [indicator_of_mem hyc]
        have h2 : 2 * dist x x₀ < dist x₀ y := by
          have hge : 2 * R ≤ dist y x₀ := not_lt.mp (by simpa [mem_ball] using hy)
          rw [dist_comm x₀ y]; linarith
        have hs := hK.2.2.2.2.2 x x₀ y h2
        rw [dist_comm x₀ y] at hs
        rw [norm_mul, norm_mul, Complex.norm_real]
        have hdx : dist x x₀ ^ δ ≤ R ^ δ := Real.rpow_le_rpow dist_nonneg hxB.le hδ.le
        calc ‖K x y - K x₀ y‖ * ‖(1 : ℂ) - (η y : ℂ)‖ * ‖ψ x‖
            ≤ ((C : ℝ) * (dist x x₀ ^ δ * dist y x₀ ^ (-((n : ℝ) + δ)))) * Bη * ‖ψ x‖ := by
              gcongr; exact h1η y
          _ ≤ ((C : ℝ) * (R ^ δ * dist y x₀ ^ (-((n : ℝ) + δ)))) * Bη * ‖ψ x‖ := by gcongr
          _ = (C : ℝ) * R ^ δ * Bη * ‖ψ x‖ * dist y x₀ ^ (-((n : ℝ) + δ)) := by ring
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  refine ⟨hinner_int, ?_⟩
  have houter_meas : AEStronglyMeasurable
      (fun x : V ↦ ∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) volume := by
    have hsm : StronglyMeasurable (fun p : V × V ↦
        (K p.1 p.2 - K x₀ p.2) * (1 - (η p.2 : ℂ)) * (ψ p.1 : ℂ)) :=
      ((hK_sm.sub (hK_sm.comp_measurable (measurable_const.prodMk measurable_snd))).mul
        (continuous_const.sub (Complex.continuous_ofReal.comp
          (η.continuous.comp continuous_snd))).measurable.stronglyMeasurable).mul
        (Complex.continuous_ofReal.comp
          (ψ.continuous.comp continuous_fst)).measurable.stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right' hsm).aestronglyMeasurable
  set I0 : ℝ := ∫ y in (ball x₀ (2 * R))ᶜ, dist y x₀ ^ (-((n : ℝ) + δ))
  have hψ_int : Integrable (fun x : V ↦ ‖ψ x‖) volume :=
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm
  refine (hψ_int.const_mul ((C : ℝ) * R ^ δ * Bη * I0)).mono' houter_meas (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport (ψ : V → ℝ)
  · have hxB : dist x x₀ < R := mem_ball.mp (hsupp hx)
    calc ‖∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)‖
        ≤ ∫ y : V, ‖(K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : V, ((C : ℝ) * R ^ δ * Bη * ‖ψ x‖) *
            ((ball x₀ (2 * R))ᶜ.indicator (fun y ↦ dist y x₀ ^ (-((n : ℝ) + δ))) y) := by
          refine integral_mono (hinner_int x).norm
            (htail_ind.const_mul ((C : ℝ) * R ^ δ * Bη * ‖ψ x‖)) fun y ↦ ?_
          by_cases hy : y ∈ ball x₀ (2 * R)
          · rw [indicator_of_notMem (by simpa using hy), mul_zero, hη y hy, Complex.ofReal_one,
              sub_self, mul_zero, zero_mul, norm_zero]
          · have hyc : y ∈ (ball x₀ (2 * R))ᶜ := hy
            rw [indicator_of_mem hyc]
            have h2 : 2 * dist x x₀ < dist x₀ y := by
              have hge : 2 * R ≤ dist y x₀ := not_lt.mp (by simpa [mem_ball] using hy)
              rw [dist_comm x₀ y]; linarith
            have hs := hK.2.2.2.2.2 x x₀ y h2
            rw [dist_comm x₀ y] at hs
            rw [norm_mul, norm_mul, Complex.norm_real]
            have hdx : dist x x₀ ^ δ ≤ R ^ δ := Real.rpow_le_rpow dist_nonneg hxB.le hδ.le
            calc ‖K x y - K x₀ y‖ * ‖(1 : ℂ) - (η y : ℂ)‖ * ‖ψ x‖
                ≤ ((C : ℝ) * (dist x x₀ ^ δ * dist y x₀ ^ (-((n : ℝ) + δ)))) * Bη * ‖ψ x‖ := by
                  gcongr; exact h1η y
              _ ≤ ((C : ℝ) * (R ^ δ * dist y x₀ ^ (-((n : ℝ) + δ)))) * Bη * ‖ψ x‖ := by gcongr
              _ = (C : ℝ) * R ^ δ * Bη * ‖ψ x‖ * dist y x₀ ^ (-((n : ℝ) + δ)) := by ring
      _ = (C : ℝ) * R ^ δ * Bη * ‖ψ x‖ * I0 := by
          rw [integral_const_mul, integral_indicator measurableSet_ball.compl]
      _ = (C : ℝ) * R ^ δ * Bη * I0 * ‖ψ x‖ := by ring
  · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]

theorem integrableOn_paraproductDistOp_slice {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    IntegrableOn
      (fun t : ℝ ↦
        (∫ z : V, calderonQFun t b z * calderonPFun t (fun x ↦ (φ x : ℂ)) z *
          calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ))
      (Ioi (0 : ℝ)) volume := by
  have hint := (paraproductOp_integrable hb (testFunctionToLpComplex φ)
    (testFunctionToLpComplex ψ)).integral_prod_right
  refine hint.congr (ae_restrict_of_ae (.of_forall fun t ↦ ?_))
  dsimp only
  rw [integral_div]
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hP : calderonPFun t (testFunctionToLpComplex φ) z =
      calderonPFun t (fun x ↦ (φ x : ℂ)) z := by
    rw [calderonPFun_apply, calderonPFun_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_testFunctionToLpComplex φ] with w hw
    rw [hw]
  have hQ : starRingEnd ℂ (calderonQFun t (testFunctionToLpComplex ψ) z) =
      calderonQFun t (fun x ↦ (ψ x : ℂ)) z := by
    have hQ0 : calderonQFun t (testFunctionToLpComplex ψ) z =
        calderonQFun t (fun x ↦ (ψ x : ℂ)) z := by
      rw [calderonQFun_apply, calderonQFun_apply]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFunctionToLpComplex ψ] with w hw
      rw [hw]
    rw [hQ0, calderonQFun_apply]
    have hreal : ∫ w : V, (calderonPsiT t (z - w) : ℂ) * (ψ w : ℂ) =
        ((∫ w : V, calderonPsiT t (z - w) * ψ w : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun w ↦ by simp)
    rw [hreal, Complex.conj_ofReal]
  rw [hP, hQ]

end ReductionHelpers

section ParaproductT1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

theorem paraproduct_t1_tail_eq {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    {ψ η : 𝓓((⊤ : Opens V), ℝ)} {x₀ : V} {R : ℝ} (hR : 0 < R) (hmean : ∫ x : V, ψ x = 0)
    (hsupp : tsupport (ψ : V → ℝ) ⊆ ball x₀ R) (hη : ∀ x ∈ ball x₀ (2 * R), η x = 1) :
    IntegrableOn
      (fun t : ℝ ↦
        (∫ z : V, calderonQFun t b z * calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ))
      (Ioi (0 : ℝ)) volume ∧
    paraproductDistOp hb η ψ +
        ∫ x : V, ∫ y : V, (paraproductKernel b x y - paraproductKernel b x₀ y) *
          (1 - (η y : ℂ)) * (ψ x : ℂ) =
      (calderonConst V : ℂ)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          (∫ z : V, calderonQFun t b z * calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ) := by
  set n := finrank ℝ V
  have hn : 1 ≤ n := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
  set μt : Measure ℝ := volume.restrict (Ioi R)
  set μtz : Measure (ℝ × V) := μt.prod (volume : Measure V)
  set μxy : Measure (V × V) := (volume : Measure V).prod (volume : Measure V)
  set F : (ℝ × V) → (V × V) → ℂ := fun tz xy ↦
    (((calderonPsiT tz.1 (xy.1 - tz.2) - calderonPsiT tz.1 (x₀ - tz.2) : ℝ) : ℂ) *
      calderonQFun tz.1 b tz.2 * (calderonPhiT tz.1 (tz.2 - xy.2) : ℂ) *
      (1 - (η xy.2 : ℂ)) * (ψ xy.1 : ℂ)) / (tz.1 : ℂ)
  set S : Set ((ℝ × V) × (V × V)) := (Ioi R ×ˢ (univ : Set V)) ×ˢ ((univ : Set V) ×ˢ univ)
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioi.prod MeasurableSet.univ).prod (MeasurableSet.univ.prod MeasurableSet.univ)
  have hμtz_eq : μtz = (volume : Measure (ℝ × V)).restrict (Ioi R ×ˢ (univ : Set V)) := by
    dsimp only [μtz, μt]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hμ_eq : μtz.prod μxy = (volume : Measure ((ℝ × V) × (V × V))).restrict S := by
    have h2 : μxy = (volume : Measure (V × V)).restrict ((univ : Set V) ×ˢ univ) := by
      dsimp only [μxy]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμtz_eq, h2, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hposS : ∀ p ∈ S, 0 < p.1.1 := fun p hp ↦ hR.trans hp.1.1
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μtz.prod μxy) := by
    rw [hμ_eq]
    have hcont : ContinuousOn (Function.uncurry F) S := by
      have hψ0 : ContinuousOn
          (fun p : (ℝ × V) × (V × V) ↦ (calderonPsiT p.1.1 (x₀ - p.1.2) : ℂ)) S := by
        have heq : (fun p : (ℝ × V) × (V × V) ↦ calderonPsiT p.1.1 (x₀ - p.1.2)) =
            fun p : (ℝ × V) × (V × V) ↦
              (p.1.1 ^ n)⁻¹ * calderonPsi (p.1.1⁻¹ • (x₀ - p.1.2)) := by
          ext p; rw [calderonPsiT_apply]
        refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
        rw [heq]
        have ht : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ p.1.1) S :=
          (continuous_fst.comp continuous_fst).continuousOn
        exact ((ht.pow n).inv₀ fun p hp ↦ (pow_pos (hposS p hp) n).ne').mul
          (contDiff_calderonPsi.continuous.continuousOn.comp
            ((ht.inv₀ fun p hp ↦ (hposS p hp).ne').smul
              (continuous_const.sub (continuous_snd.comp continuous_fst)).continuousOn)
            (mapsTo_univ _ _))
      have hψdiff : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦
          ((calderonPsiT p.1.1 (p.2.1 - p.1.2) - calderonPsiT p.1.1 (x₀ - p.1.2) : ℝ) : ℂ)) S := by
        have heq : (fun p : (ℝ × V) × (V × V) ↦
            ((calderonPsiT p.1.1 (p.2.1 - p.1.2) - calderonPsiT p.1.1 (x₀ - p.1.2) : ℝ) : ℂ)) =
            fun p ↦ (calderonPsiT p.1.1 (p.2.1 - p.1.2) : ℂ) -
              (calderonPsiT p.1.1 (x₀ - p.1.2) : ℂ) := by ext p; push_cast; rfl
        rw [heq]; exact (continuousOn_calderonPsiT_prod hposS).sub hψ0
      have hQ : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ calderonQFun p.1.1 b p.1.2) S :=
        (continuousOn_calderonQFun hb.locallyIntegrable).comp
          (((continuous_snd.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_fst)).continuousOn)
          (fun p hp ↦ ⟨mem_univ _, hposS p hp⟩)
      have hηc : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (1 : ℂ) - (η p.2.2 : ℂ)) S :=
        continuousOn_const.sub (Complex.continuous_ofReal.comp
          (η.continuous.comp (continuous_snd.comp continuous_snd))).continuousOn
      have hψc : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (ψ p.2.1 : ℂ)) S :=
        (Complex.continuous_ofReal.comp
          (ψ.continuous.comp (continuous_fst.comp continuous_snd))).continuousOn
      have htc : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (p.1.1 : ℂ)) S :=
        (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).continuousOn
      exact (((((hψdiff.mul hQ).mul (continuousOn_calderonPhiT_prod hposS)).mul hηc).mul hψc).div
        htc fun p hp ↦ Complex.ofReal_ne_zero.mpr (hposS p hp).ne')
    exact hcont.aestronglyMeasurable hS_meas
  have hF_int : Integrable (Function.uncurry F) (μtz.prod μxy) := by
    refine ⟨hF_meas, ?_⟩
    obtain ⟨M1, hM10, hM1⟩ :=
      exists_dilate_lipschitz (contDiff_calderonPsi (V := V)) hasCompactSupport_calderonPsi
    obtain ⟨CQ, hCQ⟩ := exists_norm_calderonQFun_le_bmo (V := V)
    obtain ⟨Mη, hMη⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
    set Bη : ℝ := 1 + max Mη 0
    have hBη : 0 ≤ Bη := by positivity
    have h1η : ∀ y : V, ‖(1 : ℂ) - (η y : ℂ)‖ ≤ Bη := fun y ↦
      (norm_sub_le _ _).trans (by
        rw [norm_one, Complex.norm_real]
        linarith [hMη y, le_max_left Mη 0])
    set C0 : ℝ := M1 * R * ((CQ : ℝ) * (TauCeti.bmoSeminorm b volume).toReal) * Bη
    have hC0 : 0 ≤ C0 := by positivity
    set Bset : Set (ℝ × V) := {tz : ℝ × V | dist tz.2 x₀ < 2 * tz.1}
    have hBset : MeasurableSet Bset :=
      (isOpen_lt (continuous_snd.dist continuous_const)
        (continuous_const.mul continuous_fst)).measurableSet
    have hbound : ∀ᵐ p : (ℝ × V) × (V × V) ∂(μtz.prod μxy),
        ‖Function.uncurry F p‖ₑ ≤
          ENNReal.ofReal C0 * ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 2))) *
            Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
            ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ₑ * ‖ψ p.2.1‖ₑ := by
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem hS_meas] with p hp
      have ht : 0 < p.1.1 := hposS p hp
      have hRt : R < p.1.1 := hp.1.1
      by_cases hx : p.2.1 ∈ tsupport (ψ : V → ℝ)
      · have hxB : dist p.2.1 x₀ < R := mem_ball.mp (hsupp hx)
        by_cases hz : p.1 ∈ Bset
        · rw [indicator_of_mem hz, mul_one, ← ofReal_norm]
          have hreal : ‖Function.uncurry F p‖ ≤
              C0 * p.1.1 ^ (-((n : ℝ) + 2)) * ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ * ‖ψ p.2.1‖ := by
            dsimp only [Function.uncurry, F]
            rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ht.le]
            have hlip : ‖calderonPsiT p.1.1 (p.2.1 - p.1.2) - calderonPsiT p.1.1 (x₀ - p.1.2)‖ ≤
                M1 * (p.1.1 ^ n)⁻¹ * p.1.1⁻¹ * R := by
              rw [calderonPsiT_eq_dilate, calderonPsiT_eq_dilate]
              have h1 := hM1 ht (p.2.1 - p.1.2) (x₀ - p.1.2)
              rw [show (p.2.1 - p.1.2) - (x₀ - p.1.2) = p.2.1 - x₀ by abel] at h1
              have hle : ‖p.2.1 - x₀‖ ≤ R := by rw [← dist_eq_norm]; exact hxB.le
              exact h1.trans (mul_le_mul_of_nonneg_left hle (by positivity))
            have hQb := hCQ hb p.1.2 ht
            have hηb := h1η p.2.2
            have hpow : (p.1.1 ^ n)⁻¹ * p.1.1⁻¹ / p.1.1 = p.1.1 ^ (-((n : ℝ) + 2)) := by
              rw [div_eq_mul_inv, Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_natCast,
                Real.rpow_two, mul_inv, pow_two, mul_inv, mul_assoc]
            have hnum : ‖calderonPsiT p.1.1 (p.2.1 - p.1.2) - calderonPsiT p.1.1 (x₀ - p.1.2)‖ *
                ‖calderonQFun p.1.1 b p.1.2‖ * ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ *
                ‖(1 : ℂ) - (η p.2.2 : ℂ)‖ * ‖ψ p.2.1‖ ≤
                (M1 * (p.1.1 ^ n)⁻¹ * p.1.1⁻¹ * R) *
                  ((CQ : ℝ) * (TauCeti.bmoSeminorm b volume).toReal) *
                  ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ * Bη * ‖ψ p.2.1‖ := by gcongr
            calc _ ≤ _ := div_le_div_of_nonneg_right hnum ht.le
              _ = C0 * ((p.1.1 ^ n)⁻¹ * p.1.1⁻¹ / p.1.1) *
                    ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ * ‖ψ p.2.1‖ := by dsimp only [C0]; ring
              _ = C0 * p.1.1 ^ (-((n : ℝ) + 2)) *
                    ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ * ‖ψ p.2.1‖ := by rw [hpow]
          refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul hC0, ofReal_norm, ofReal_norm]
        · have hzge : 2 * p.1.1 ≤ dist p.1.2 x₀ := not_lt.mp hz
          have hψ1 : calderonPsiT p.1.1 (p.2.1 - p.1.2) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ by
              have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht hm)
              rw [← dist_eq_norm, dist_comm] at h1
              have htri := dist_triangle p.1.2 p.2.1 x₀
              linarith
          have hψ2 : calderonPsiT p.1.1 (x₀ - p.1.2) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ by
              have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht hm)
              rw [← dist_eq_norm, dist_comm] at h1
              linarith
          dsimp only [Function.uncurry, F]
          rw [hψ1, hψ2, sub_self, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul, zero_mul,
            zero_div, eNorm_zero]
          exact bot_le
      · have hψ0 : ψ p.2.1 = 0 := image_eq_zero_of_notMem_tsupport hx
        dsimp only [Function.uncurry, F]
        rw [hψ0, Complex.ofReal_zero, mul_zero, zero_div, eNorm_zero]
        exact bot_le
    have hψ_int : Integrable (fun x : V ↦ ‖ψ x‖) volume :=
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm
    have hψ_lt : (∫⁻ x : V, ‖ψ x‖ₑ) < ⊤ := by
      simpa only [HasFiniteIntegral, eNorm_norm] using hψ_int.2
    have hpow2_int : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hR
    have hm_all : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦
        ENNReal.ofReal C0 * ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 2))) *
          Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
          ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ₑ * ‖ψ p.2.1‖ₑ) (μtz.prod μxy) := by
      rw [hμ_eq]
      have hφt : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦
          ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ₑ) (volume.restrict S) := by
        have h1 := (continuousOn_calderonPhiT_prod hposS).aestronglyMeasurable (μ := volume) hS_meas
        exact (h1.eNorm).congr (.of_forall fun p ↦ by
          dsimp only
          rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real])
      have hpow_m : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦
          ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 2)))) (volume.restrict S) :=
        (((measurable_fst.comp measurable_fst).pow_const _).ennreal_ofReal).aemeasurable
      have hBm : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦
          Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) (volume.restrict S) :=
        ((measurable_const.indicator hBset).comp measurable_fst).aemeasurable
      have hψm : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦ ‖ψ p.2.1‖ₑ) (volume.restrict S) :=
        (ψ.continuous.measurable.comp (measurable_fst.comp measurable_snd)).eNorm.aemeasurable
      exact ((((aemeasurable_const.mul hpow_m).mul hBm).mul hφt).mul hψm)
    rw [HasFiniteIntegral]
    calc ∫⁻ p, ‖Function.uncurry F p‖ₑ ∂(μtz.prod μxy)
        ≤ ∫⁻ p, ENNReal.ofReal C0 * ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 2))) *
            Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
            ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ₑ * ‖ψ p.2.1‖ₑ ∂(μtz.prod μxy) :=
          lintegral_mono_ae hbound
      _ = ∫⁻ tz, ∫⁻ xy, ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 2))) *
            Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) tz *
            ‖calderonPhiT tz.1 (tz.2 - xy.2)‖ₑ * ‖ψ xy.1‖ₑ ∂μxy ∂μtz :=
          lintegral_prod _ hm_all
      _ = ∫⁻ tz, ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 2))) *
            Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) tz * (∫⁻ x : V, ‖ψ x‖ₑ) ∂μtz := by
          refine lintegral_congr_ae ?_
          rw [hμtz_eq]
          filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with tz htz
          have ht : 0 < tz.1 := hR.trans htz.1
          have hsep : (fun xy : V × V ↦
              ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 2))) *
                Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) tz *
                ‖calderonPhiT tz.1 (tz.2 - xy.2)‖ₑ * ‖ψ xy.1‖ₑ) =
              fun xy : V × V ↦
                (ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 2))) *
                  Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) tz) *
                  (‖ψ xy.1‖ₑ * ‖calderonPhiT tz.1 (tz.2 - xy.2)‖ₑ) := by ext xy; ring
          have hφy_m : AEMeasurable (fun y : V ↦ ‖calderonPhiT tz.1 (tz.2 - y)‖ₑ) volume :=
            ((continuous_calderonPhiT tz.1).comp
              (continuous_const.sub continuous_id)).measurable.eNorm.aemeasurable
          have hprod_m : AEMeasurable
              (fun xy : V × V ↦ ‖ψ xy.1‖ₑ * ‖calderonPhiT tz.1 (tz.2 - xy.2)‖ₑ) μxy :=
            ((ψ.continuous.measurable.comp measurable_fst).eNorm.mul
              (((continuous_calderonPhiT tz.1).comp
                (continuous_const.sub continuous_snd)).measurable.eNorm)).aemeasurable
          rw [hsep, lintegral_const_mul'' _ hprod_m, lintegral_prod _ hprod_m]
          simp_rw [lintegral_const_mul'' _ hφy_m, lintegral_enorm_calderonPhiT_sub_left ht tz.2,
            mul_one]
      _ = ∫⁻ t in Ioi R, ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
            volume (ball x₀ (2 * t)) * (∫⁻ x : V, ‖ψ x‖ₑ) := by
          have hm_tz : AEMeasurable (fun tz : ℝ × V ↦
              ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 2))) *
                Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) tz * (∫⁻ x : V, ‖ψ x‖ₑ)) μtz :=
            (((aemeasurable_const.mul
              ((measurable_fst.pow_const _).ennreal_ofReal.aemeasurable)).mul
              (measurable_const.indicator hBset).aemeasurable).mul aemeasurable_const)
          rw [lintegral_prod _ hm_tz]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          have hrearr : (fun z : V ↦
              ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
                Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, z) * (∫⁻ x : V, ‖ψ x‖ₑ)) =
              fun z : V ↦
                (ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
                  (∫⁻ x : V, ‖ψ x‖ₑ)) *
                  (ball x₀ (2 * t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
            ext z
            have hbi : Bset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, z) =
                (ball x₀ (2 * t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
              by_cases hz : dist z x₀ < 2 * t
              · rw [indicator_of_mem (show (t, z) ∈ Bset from hz),
                  indicator_of_mem (show z ∈ ball x₀ (2 * t) from hz)]
              · rw [indicator_of_notMem (show (t, z) ∉ Bset from hz),
                  indicator_of_notMem (show z ∉ ball x₀ (2 * t) from hz)]
            rw [hbi]; ring
          rw [hrearr,
            lintegral_const_mul'' _ (measurable_const.indicator measurableSet_ball).aemeasurable,
            lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul]
          ring
      _ = (ENNReal.ofReal C0 * ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : V) 1) *
            (∫⁻ x : V, ‖ψ x‖ₑ)) * ∫⁻ t in Ioi R, ENNReal.ofReal (t ^ (-2 : ℝ)) := by
          have hstep : ∀ t ∈ Ioi R,
              ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
                volume (ball x₀ (2 * t)) * (∫⁻ x : V, ‖ψ x‖ₑ) =
              (ENNReal.ofReal C0 * ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball (0 : V) 1) *
                (∫⁻ x : V, ‖ψ x‖ₑ)) * ENNReal.ofReal (t ^ (-2 : ℝ)) := fun t ht ↦ by
            have ht0 : 0 < t := hR.trans ht
            rw [Measure.addHaar_ball volume x₀ (by positivity : 0 ≤ 2 * t)]
            have hpow : ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) * ENNReal.ofReal ((2 * t) ^ n) =
                ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (t ^ (-2 : ℝ)) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [mul_pow, ← Real.rpow_natCast t n]
              calc t ^ (-((n : ℝ) + 2)) * ((2 : ℝ) ^ n * t ^ (n : ℝ))
                  = (2 : ℝ) ^ n * (t ^ (-((n : ℝ) + 2)) * t ^ (n : ℝ)) := by ring
                _ = (2 : ℝ) ^ n * t ^ (-((n : ℝ) + 2) + (n : ℝ)) := by rw [← Real.rpow_add ht0]
                _ = (2 : ℝ) ^ n * t ^ (-2 : ℝ) := by congr 2; ring
            calc ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) *
                  (ENNReal.ofReal ((2 * t) ^ n) * volume (ball (0 : V) 1)) * (∫⁻ x : V, ‖ψ x‖ₑ)
                = ENNReal.ofReal C0 *
                    (ENNReal.ofReal (t ^ (-((n : ℝ) + 2))) * ENNReal.ofReal ((2 * t) ^ n)) *
                    volume (ball (0 : V) 1) * (∫⁻ x : V, ‖ψ x‖ₑ) := by ring
              _ = ENNReal.ofReal C0 *
                    (ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (t ^ (-2 : ℝ))) *
                    volume (ball (0 : V) 1) * (∫⁻ x : V, ‖ψ x‖ₑ) := by rw [hpow]
              _ = _ := by ring
          rw [setLIntegral_congr_fun measurableSet_Ioi hstep]
          have hpow2_m : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-2 : ℝ)))
              (volume.restrict (Ioi R)) :=
            ((measurable_id.pow_const _).ennreal_ofReal).aemeasurable
          rw [lintegral_const_mul'' _ hpow2_m]
      _ < ⊤ := by
          have hI2 : (∫⁻ t in Ioi R, ENNReal.ofReal (t ^ (-2 : ℝ))) < ⊤ := by
            have h1 := hpow2_int.2; rw [HasFiniteIntegral] at h1
            exact h1.trans_eq' (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
              Real.eNorm_eq_ofReal (Real.rpow_nonneg (hR.trans ht).le _))
          exact ENNReal.mul_lt_top
            (ENNReal.mul_lt_top
              (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
                measure_ball_lt_top) hψ_lt) hI2
  have hswap : ∫ tz, ∫ xy, F tz xy ∂μxy ∂μtz = ∫ xy, ∫ tz, F tz xy ∂μtz ∂μxy :=
    (integral_prod (Function.uncurry F) hF_int).symm.trans
      (integral_prod_symm (Function.uncurry F) hF_int)
  -- Evaluate the RHS `(xy outer, tz inner)` to the tail integral.
  have hRHS : (calderonConst V : ℂ)⁻¹ * ∫ xy, ∫ tz, F tz xy ∂μtz ∂μxy =
      ∫ x : V, ∫ y : V, (paraproductKernel b x y - paraproductKernel b x₀ y) *
        (1 - (η y : ℂ)) * (ψ x : ℂ) := by
    have hslice_ae : ∀ᵐ xy : V × V ∂μxy, Integrable (fun tz : ℝ × V ↦ F tz xy) μtz :=
      ((integrable_prod_iff hF_int.swap.aestronglyMeasurable).mp hF_int.swap).1
    have hinner_ae : ∀ᵐ xy : V × V ∂μxy,
        (calderonConst V : ℂ)⁻¹ * ∫ tz, F tz xy ∂μtz =
          (paraproductKernel b xy.1 xy.2 - paraproductKernel b x₀ xy.2) *
            (1 - (η xy.2 : ℂ)) * (ψ xy.1 : ℂ) := by
      filter_upwards [hslice_ae] with ⟨x, y⟩ htz_int
      by_cases hx : x ∈ tsupport (ψ : V → ℝ)
      · by_cases hy : y ∈ ball x₀ (2 * R)
        · have h1 : (1 : ℂ) - (η y : ℂ) = 0 := by rw [hη y hy, Complex.ofReal_one, sub_self]
          simp [F, h1]
        · have hxB : dist x x₀ < R := mem_ball.mp (hsupp hx)
          have hyge : 2 * R ≤ dist y x₀ := not_lt.mp (by simpa [mem_ball] using hy)
          have hdxy : R ≤ dist x y := by
            have htri := dist_triangle y x x₀
            rw [dist_comm y x] at htri; linarith
          have hdx₀y : R ≤ dist x₀ y := by rw [dist_comm]; linarith
          have hne_xy : x ≠ y := dist_pos.mp (hR.trans_le hdxy)
          have hne_x₀y : x₀ ≠ y := dist_pos.mp (hR.trans_le hdx₀y)
          rw [integral_prod _ htz_int]
          have hslice : ∀ t ∈ Ioi R, ∫ z : V, F (t, z) (x, y) =
              ((paraproductKernelSlice b t x y / (t : ℂ)) -
                (paraproductKernelSlice b t x₀ y / (t : ℂ))) *
                ((1 - (η y : ℂ)) * (ψ x : ℂ)) := fun t ht ↦ by
            have ht0 : 0 < t := hR.trans ht
            rw [paraproductKernelSlice_def, paraproductKernelSlice_def, ← integral_div,
              ← integral_div,
              ← integral_sub ((integrable_paraproductKernelSlice_integrand hb ht0 x y).div_const _)
                ((integrable_paraproductKernelSlice_integrand hb ht0 x₀ y).div_const _),
              ← integral_mul_const]
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp only [F]; push_cast; ring
          rw [setIntegral_congr_fun measurableSet_Ioi hslice, integral_mul_const,
            integral_sub
              ((integrableOn_paraproductKernelSlice_div hb hne_xy).mono_set (Ioi_subset_Ioi hR.le))
              ((integrableOn_paraproductKernelSlice_div hb hne_x₀y).mono_set
                (Ioi_subset_Ioi hR.le)),
            paraproductKernel_eq_setIntegral_Ioi b hR hdxy,
            paraproductKernel_eq_setIntegral_Ioi b hR hdx₀y]
          ring
      · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [F, hψ0]
    rw [← integral_const_mul, integral_congr_ae hinner_ae]
    have hint_xy : Integrable (fun xy : V × V ↦
        (paraproductKernel b xy.1 xy.2 - paraproductKernel b x₀ xy.2) *
          (1 - (η xy.2 : ℂ)) * (ψ xy.1 : ℂ)) μxy :=
      (hF_int.integral_prod_right.const_mul (calderonConst V : ℂ)⁻¹).congr hinner_ae
    exact integral_prod _ hint_xy
  -- Evaluate the LHS `(tz outer, xy inner)`.
  have hinner_tz : ∀ tz ∈ Ioi R ×ˢ (univ : Set V), ∫ xy, F tz xy ∂μxy =
      (calderonQFun tz.1 b tz.2 * (1 - calderonPFun tz.1 (fun y ↦ (η y : ℂ)) tz.2) *
        calderonQFun tz.1 (fun x ↦ (ψ x : ℂ)) tz.2) / (tz.1 : ℂ) := fun ⟨t, z⟩ htz ↦ by
    have ht : 0 < t := hR.trans htz.1
    have hψ_int : Integrable (fun x : V ↦
        ((calderonPsiT t (x - z) - calderonPsiT t (x₀ - z) : ℝ) : ℂ) * (ψ x : ℂ)) volume :=
      ((Complex.continuous_ofReal.comp
        (((continuous_calderonPsiT t).comp (continuous_id.sub continuous_const)).sub
          continuous_const)).mul
        (Complex.continuous_ofReal.comp ψ.continuous)).integrable_of_hasCompactSupport
        ((ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
    have hφ_int : Integrable (fun y : V ↦
        (calderonPhiT t (z - y) : ℂ) * (1 - (η y : ℂ))) volume := by
      have hcs : HasCompactSupport (fun y : V ↦ (calderonPhiT t (z - y) : ℂ) * (1 - (η y : ℂ))) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z t) fun y hy ↦ by
          by_contra hnot
          have h0 : calderonPhiT t (z - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot <|
            by
              have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht hm)
              rw [mem_closedBall, dist_comm, dist_eq_norm]; linarith
          exact hy (by dsimp only; rw [h0, Complex.ofReal_zero, zero_mul])
      exact ((Complex.continuous_ofReal.comp
        ((continuous_calderonPhiT t).comp (continuous_const.sub continuous_id))).mul
        (continuous_const.sub
          (Complex.continuous_ofReal.comp η.continuous))).integrable_of_hasCompactSupport
        hcs
    have hxy_int : Integrable (fun xy : V × V ↦ F (t, z) xy) μxy := by
      have hsep : (fun xy : V × V ↦ F (t, z) xy) = fun xy : V × V ↦
          (calderonQFun t b z / (t : ℂ)) *
            ((((calderonPsiT t (xy.1 - z) - calderonPsiT t (x₀ - z) : ℝ) : ℂ) * (ψ xy.1 : ℂ)) *
              ((calderonPhiT t (z - xy.2) : ℂ) * (1 - (η xy.2 : ℂ)))) := by
        ext ⟨x, y⟩; dsimp only [F]; ring
      rw [hsep]
      exact (hψ_int.mul_prod hφ_int).const_mul _
    rw [integral_prod _ hxy_int]
    have hP1 : ∫ y : V, (calderonPhiT t (z - y) : ℂ) * (1 - (η y : ℂ)) =
        1 - calderonPFun t (fun y ↦ (η y : ℂ)) z := by
      have hφ_i1 : Integrable (fun y : V ↦ (calderonPhiT t (z - y) : ℂ)) volume := by
        have hcs : HasCompactSupport (fun y : V ↦ (calderonPhiT t (z - y) : ℂ)) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z t) fun y hy ↦ by
            by_contra hnot
            have h0 : calderonPhiT t (z - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
              hnot <| by
                have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht hm)
                rw [mem_closedBall, dist_comm, dist_eq_norm]; linarith
            exact hy (by dsimp only; rw [h0, Complex.ofReal_zero])
        exact (Complex.continuous_ofReal.comp
          ((continuous_calderonPhiT t).comp
            (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hcs
      have hφ_i2 : Integrable (fun y : V ↦ (calderonPhiT t (z - y) : ℂ) * (η y : ℂ)) volume :=
        ((Complex.continuous_ofReal.comp
          ((continuous_calderonPhiT t).comp (continuous_const.sub continuous_id))).mul
          (Complex.continuous_ofReal.comp η.continuous)).integrable_of_hasCompactSupport
          ((η.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
      have hsub : (fun y : V ↦ (calderonPhiT t (z - y) : ℂ) * (1 - (η y : ℂ))) =
          fun y : V ↦ (calderonPhiT t (z - y) : ℂ) - (calderonPhiT t (z - y) : ℂ) * (η y : ℂ) := by
        ext y; ring
      rw [hsub, integral_sub hφ_i1 hφ_i2, calderonPFun_apply, integral_complex_ofReal,
        integral_calderonPhiT_sub_left ht z, Complex.ofReal_one]
    have heq_x : ∀ x : V, ∫ y : V, F (t, z) (x, y) =
        (calderonQFun t b z / (t : ℂ)) *
          (((calderonPsiT t (x - z) - calderonPsiT t (x₀ - z) : ℝ) : ℂ) * (ψ x : ℂ)) *
          (1 - calderonPFun t (fun y ↦ (η y : ℂ)) z) := fun x ↦ by
      rw [← hP1, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [F]; ring
    simp_rw [heq_x]
    rw [integral_mul_const, integral_const_mul]
    have hQψ : ∫ x : V, ((calderonPsiT t (x - z) - calderonPsiT t (x₀ - z) : ℝ) : ℂ) * (ψ x : ℂ) =
        calderonQFun t (fun x ↦ (ψ x : ℂ)) z := by
      have hi1 : Integrable (fun x : V ↦ (calderonPsiT t (x - z) : ℂ) * (ψ x : ℂ)) volume :=
        ((Complex.continuous_ofReal.comp
          ((continuous_calderonPsiT t).comp (continuous_id.sub continuous_const))).mul
          (Complex.continuous_ofReal.comp ψ.continuous)).integrable_of_hasCompactSupport
          ((ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
      have hi2 : Integrable (fun x : V ↦ (calderonPsiT t (x₀ - z) : ℂ) * (ψ x : ℂ)) volume :=
        (Complex.continuous_ofReal.comp ψ.continuous).integrable_of_hasCompactSupport
          (ψ.hasCompactSupport.comp_left Complex.ofReal_zero) |>.const_mul _
      have hsub : (fun x : V ↦
          ((calderonPsiT t (x - z) - calderonPsiT t (x₀ - z) : ℝ) : ℂ) * (ψ x : ℂ)) =
          fun x : V ↦ (calderonPsiT t (x - z) : ℂ) * (ψ x : ℂ) -
            (calderonPsiT t (x₀ - z) : ℂ) * (ψ x : ℂ) := by ext x; push_cast; ring
      rw [hsub, integral_sub hi1 hi2, integral_const_mul, integral_complex_ofReal, hmean,
        Complex.ofReal_zero, mul_zero, sub_zero, calderonQFun_apply]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [show x - z = -(z - x) by abel, calderonPsiT_neg]
    rw [hQψ]; ring
  set g_tail : ℝ → ℂ := fun t ↦
    (∫ z : V, calderonQFun t b z * (1 - calderonPFun t (fun y ↦ (η y : ℂ)) z) *
      calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ)
  have hg_tail_zero : ∀ t : ℝ, 0 < t → t < R → g_tail t = 0 := fun t ht0 hlt ↦ by
    dsimp only [g_tail]
    have hzero : ∀ z : V, calderonQFun t b z * (1 - calderonPFun t (fun y ↦ (η y : ℂ)) z) *
        calderonQFun t (fun x ↦ (ψ x : ℂ)) z = 0 := fun z ↦ by
      by_cases hQ : calderonQFun t (fun x ↦ (ψ x : ℂ)) z = 0
      · rw [hQ, mul_zero]
      · have hex_x : ∃ x ∈ tsupport (ψ : V → ℝ), ‖z - x‖ ≤ t / 2 := by
          by_contra hno; push Not at hno
          apply hQ; rw [calderonQFun_apply]
          have hvan : ∀ x : V, (calderonPsiT t (z - x) : ℂ) * (ψ x : ℂ) = 0 := fun x ↦ by
            by_cases hx : x ∈ tsupport (ψ : V → ℝ)
            · have hnot : z - x ∉ tsupport (calderonPsiT (V := V) t) := fun hm ↦ by
                have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht0 hm)
                linarith [hno x hx]
              rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
            · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero]
          simp_rw [hvan]; exact integral_zero _ _
        obtain ⟨x, hx, hzx⟩ := hex_x
        have hxB : dist x x₀ < R := mem_ball.mp (hsupp hx)
        have hP1 : calderonPFun t (fun y ↦ (η y : ℂ)) z = 1 := by
          rw [calderonPFun_apply]
          have heq : ∀ y : V, (calderonPhiT t (z - y) : ℂ) * (η y : ℂ) =
              (calderonPhiT t (z - y) : ℂ) := fun y ↦ by
            by_cases hy : z - y ∈ tsupport (calderonPhiT (V := V) t)
            · have hzy := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht0 hy)
              have hyB : y ∈ ball x₀ (2 * R) := by
                rw [mem_ball]
                have htri1 := dist_triangle y z x₀
                have htri2 := dist_triangle z x x₀
                rw [dist_comm y z, dist_eq_norm z y] at htri1
                rw [dist_eq_norm z x] at htri2
                linarith
              rw [hη y hyB, Complex.ofReal_one, mul_one]
            · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul]
          simp_rw [heq]
          rw [integral_complex_ofReal, integral_calderonPhiT_sub_left ht0 z, Complex.ofReal_one]
        rw [hP1, sub_self, mul_zero, zero_mul]
    simp_rw [hzero]
    rw [integral_zero, zero_div]
  have hg_tail_IoiR : IntegrableOn g_tail (Ioi R) volume := by
    have htz : Integrable (fun tz : ℝ × V ↦
        (calderonQFun tz.1 b tz.2 * (1 - calderonPFun tz.1 (fun y ↦ (η y : ℂ)) tz.2) *
          calderonQFun tz.1 (fun x ↦ (ψ x : ℂ)) tz.2) / (tz.1 : ℂ)) μtz := by
      refine hF_int.integral_prod_left.congr ?_
      rw [hμtz_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with tz htz
      exact hinner_tz tz htz
    refine htz.integral_prod_left.congr (ae_restrict_of_ae (.of_forall fun t ↦ ?_))
    dsimp only [g_tail]; rw [integral_div]
  have hg_tail_Ioi0 : IntegrableOn g_tail (Ioi (0 : ℝ)) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have h1 := (integrable_indicator_iff measurableSet_Ioi).mpr hg_tail_IoiR
    refine h1.congr ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ R := by rw [ae_iff]; simp
    filter_upwards [hne] with t htR
    by_cases ht0 : 0 < t
    · by_cases hgt : R < t
      · rw [indicator_of_mem hgt, indicator_of_mem ht0]
      · rw [indicator_of_notMem hgt, indicator_of_mem ht0,
          hg_tail_zero t ht0 (lt_of_le_of_ne (not_lt.mp hgt) htR)]
    · rw [indicator_of_notMem (fun h : R < t ↦ ht0 (hR.trans h)), indicator_of_notMem ht0]
  have hLHS : (calderonConst V : ℂ)⁻¹ * ∫ tz, ∫ xy, F tz xy ∂μxy ∂μtz =
      (calderonConst V : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), g_tail t := by
    congr 1
    have htz_ae : (fun tz : ℝ × V ↦ ∫ xy, F tz xy ∂μxy) =ᵐ[μtz]
        fun tz : ℝ × V ↦
          (calderonQFun tz.1 b tz.2 * (1 - calderonPFun tz.1 (fun y ↦ (η y : ℂ)) tz.2) *
            calderonQFun tz.1 (fun x ↦ (ψ x : ℂ)) tz.2) / (tz.1 : ℂ) := by
      rw [hμtz_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with tz htz
      exact hinner_tz tz htz
    rw [integral_congr_ae htz_ae, integral_prod _ (hF_int.integral_prod_left.congr htz_ae)]
    have hdiv : ∀ t : ℝ, ∫ z : V,
        (calderonQFun t b z * (1 - calderonPFun t (fun y ↦ (η y : ℂ)) z) *
          calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ) = g_tail t := fun t ↦ integral_div _ _
    simp_rw [hdiv]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ R := by rw [ae_iff]; simp
    filter_upwards [hne] with t htR
    by_cases ht0 : 0 < t
    · by_cases hgt : R < t
      · rw [indicator_of_mem hgt, indicator_of_mem ht0]
      · rw [indicator_of_notMem hgt, indicator_of_mem ht0,
          hg_tail_zero t ht0 (lt_of_le_of_ne (not_lt.mp hgt) htR)]
    · rw [indicator_of_notMem (fun h : R < t ↦ ht0 (hR.trans h)), indicator_of_notMem ht0]
  have hmain_int := integrableOn_paraproductDistOp_slice hb η ψ
  have hadd_fn : ∀ t ∈ Ioi (0 : ℝ),
      (∫ z : V, calderonQFun t b z * calderonPFun t (fun y ↦ (η y : ℂ)) z *
        calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ) + g_tail t =
      (∫ z : V, calderonQFun t b z * calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ) :=
    fun t ht ↦ by
      dsimp only [g_tail]
      have hQψ_cs : HasCompactSupport (fun z : V ↦ calderonQFun t (fun x ↦ (ψ x : ℂ)) z) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (R + t))
          fun z hz ↦ by
          by_contra hnot
          have h0 : calderonQFun t (fun x ↦ (ψ x : ℂ)) z = 0 := by
            rw [calderonQFun_apply]
            have hvan : ∀ x : V, (calderonPsiT t (z - x) : ℂ) * (ψ x : ℂ) = 0 := fun x ↦ by
              by_cases hx : x ∈ tsupport (ψ : V → ℝ)
              · have hnot' : z - x ∉ tsupport (calderonPsiT (V := V) t) := fun hm ↦ hnot <| by
                  have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht hm)
                  have hxB := mem_ball.mp (hsupp hx)
                  rw [mem_closedBall]
                  have ht0 : 0 < t := ht
                  have htri := dist_triangle z x x₀
                  rw [dist_eq_norm z x] at htri; linarith
                rw [image_eq_zero_of_notMem_tsupport hnot', Complex.ofReal_zero, zero_mul]
              · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero]
            simp_rw [hvan]; exact integral_zero _ _
          exact hz h0
      have hQb_cont : Continuous (fun z : V ↦ calderonQFun t b z) :=
        (continuousOn_calderonQFun hb.locallyIntegrable).comp_continuous
          (continuous_id.prodMk continuous_const) (fun z ↦ ⟨mem_univ z, ht⟩)
      have hQψ_cont : Continuous (fun z : V ↦ calderonQFun t (fun x ↦ (ψ x : ℂ)) z) :=
        (continuousOn_calderonQFun
          (Complex.continuous_ofReal.comp ψ.continuous).locallyIntegrable).comp_continuous
          (continuous_id.prodMk continuous_const) (fun z ↦ ⟨mem_univ z, ht⟩)
      have hPη_cont : Continuous (fun z : V ↦ calderonPFun t (fun y ↦ (η y : ℂ)) z) := by
        obtain ⟨Mφ, _, hMφ⟩ := exists_sup_calderonPhi' (V := V)
        set Bφ : ℝ := (t ^ n)⁻¹ * Mφ
        have hdom : Integrable (fun y : V ↦ Bφ * ‖η y‖) volume :=
          (η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport).norm.const_mul Bφ
        refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
        simp_rw [calderonPFun_apply]
        refine continuousAt_of_dominated (bound := fun y : V ↦ Bφ * ‖η y‖) ?_ ?_ hdom ?_
        · exact .of_forall fun z ↦
            ((Complex.continuous_ofReal.comp
              ((continuous_calderonPhiT t).comp (continuous_const.sub continuous_id))).mul
              (Complex.continuous_ofReal.comp η.continuous)).aestronglyMeasurable
        · exact .of_forall fun z ↦ .of_forall fun y ↦ by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, calderonPhiT_apply, norm_mul,
              Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht _).le)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hMφ _) (inv_nonneg.mpr (pow_pos ht _).le))
              (norm_nonneg _)
        · exact .of_forall fun y ↦
            ((Complex.continuous_ofReal.comp
              ((continuous_calderonPhiT t).comp (continuous_id.sub continuous_const))).mul
              continuous_const).continuousAt
      have hi1 : Integrable (fun z : V ↦ calderonQFun t b z *
          calderonPFun t (fun y ↦ (η y : ℂ)) z * calderonQFun t (fun x ↦ (ψ x : ℂ)) z) volume :=
        ((hQb_cont.mul hPη_cont).mul hQψ_cont).integrable_of_hasCompactSupport hQψ_cs.mul_left
      have hi2 : Integrable (fun z : V ↦ calderonQFun t b z *
          (1 - calderonPFun t (fun y ↦ (η y : ℂ)) z) *
          calderonQFun t (fun x ↦ (ψ x : ℂ)) z) volume :=
        ((hQb_cont.mul
          (continuous_const.sub hPη_cont)).mul hQψ_cont).integrable_of_hasCompactSupport
          hQψ_cs.mul_left
      rw [← add_div, ← integral_add hi1 hi2]
      congr 1
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      ring
  refine ⟨(hmain_int.add hg_tail_Ioi0).congr
    ((ae_restrict_mem measurableSet_Ioi).mono hadd_fn), ?_⟩
  rw [paraproductDistOp_eq_integral, ← hRHS, ← hswap, hLHS, ← mul_add,
    ← integral_add hmain_int hg_tail_Ioi0]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi hadd_fn

theorem paraproduct_t1_Ioc_eq {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    {ψ : 𝓓((⊤ : Opens V), ℝ)} {x₀ : V} {R : ℝ} (_hR : 0 < R)
    (hsupp : tsupport (ψ : V → ℝ) ⊆ ball x₀ R) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    (calderonConst V : ℂ)⁻¹ *
        ∫ t in Ioc ε M,
          (∫ z : V, calderonQFun t b z * calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ) =
      (∫ w : V, b w * (calderonThetaConvTest ε ψ w : ℂ)) -
        (∫ w : V, b w * (calderonThetaConvTest M ψ w : ℂ)) := by
  have hslice : ∀ t ∈ Ioc ε M,
      ∫ z : V, calderonQFun t b z * calderonQFun t (fun x ↦ (ψ x : ℂ)) z =
        ∫ w : V, b w * ∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ) :=
    fun t ht ↦ by
      have ht0 : 0 < t := hε.trans ht.1
      have hQψ_cont : Continuous (fun z : V ↦ calderonQFun t (fun x ↦ (ψ x : ℂ)) z) :=
        (continuousOn_calderonQFun
          (Complex.continuous_ofReal.comp ψ.continuous).locallyIntegrable).comp_continuous
          (continuous_id.prodMk continuous_const) (fun z ↦ ⟨mem_univ z, ht0⟩)
      have hQψ_supp : ∀ z : V, z ∉ closedBall x₀ (R + t) →
          calderonQFun t (fun x ↦ (ψ x : ℂ)) z = 0 := fun z hz ↦ by
        rw [calderonQFun_apply]
        have hvan : ∀ x : V, (calderonPsiT t (z - x) : ℂ) * (ψ x : ℂ) = 0 := fun x ↦ by
          by_cases hx : x ∈ tsupport (ψ : V → ℝ)
          · have hnot : z - x ∉ tsupport (calderonPsiT (V := V) t) := fun hm ↦ hz <| by
              have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht0 hm)
              have hxB := mem_ball.mp (hsupp hx)
              rw [mem_closedBall]
              have htri := dist_triangle z x x₀
              rw [dist_eq_norm z x] at htri; linarith
            rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
          · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero]
        simp_rw [hvan]; exact integral_zero _ _
      have hzw_int : Integrable (fun p : V × V ↦
          (calderonPsiT t (p.1 - p.2) : ℂ) * b p.2 * calderonQFun t (fun x ↦ (ψ x : ℂ)) p.1)
          ((volume : Measure V).prod (volume : Measure V)) := by
        have hmeas : AEStronglyMeasurable (fun p : V × V ↦
            (calderonPsiT t (p.1 - p.2) : ℂ) * b p.2 * calderonQFun t (fun x ↦ (ψ x : ℂ)) p.1)
            ((volume : Measure V).prod (volume : Measure V)) :=
          (((Complex.continuous_ofReal.comp ((continuous_calderonPsiT t).comp
            (continuous_fst.sub continuous_snd))).aestronglyMeasurable).mul
            (hb.locallyIntegrable.aestronglyMeasurable.comp_snd)).mul
            (hQψ_cont.comp continuous_fst).aestronglyMeasurable
        obtain ⟨Mψ, _, hMψ⟩ := exists_sup_calderonPsi' (V := V)
        have hQψ_cs : HasCompactSupport (fun z : V ↦ calderonQFun t (fun x ↦ (ψ x : ℂ)) z) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (R + t)) fun z hz ↦
            by_contra fun hnot ↦ hz (hQψ_supp z hnot)
        obtain ⟨MQ, hMQ⟩ := hQψ_cs.exists_bound_of_continuous hQψ_cont
        set C1 : ℝ := (t ^ finrank ℝ V)⁻¹ * Mψ * max MQ 0
        have hi_z : Integrable ((closedBall x₀ (R + t)).indicator (fun _ : V ↦ C1)) volume :=
          (integrable_indicator_iff measurableSet_closedBall).mpr
            (integrableOn_const measure_closedBall_lt_top.ne)
        have hi_w : Integrable ((closedBall x₀ (R + 2 * t)).indicator (fun w : V ↦ ‖b w‖)) volume :=
          (integrable_indicator_iff measurableSet_closedBall).mpr
            (hb.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall x₀ (R + 2 * t))).norm
        refine (hi_z.mul_prod hi_w).mono' hmeas (.of_forall fun ⟨z, w⟩ ↦ ?_)
        by_cases hz : z ∈ closedBall x₀ (R + t)
        · by_cases hw : w ∈ closedBall x₀ (R + 2 * t)
          · rw [indicator_of_mem hz, indicator_of_mem hw, norm_mul, norm_mul, Complex.norm_real,
              calderonPsiT_apply, norm_mul,
              Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht0 _).le)]
            have h1 : (t ^ finrank ℝ V)⁻¹ * ‖calderonPsi (t⁻¹ • (z - w))‖ ≤
                (t ^ finrank ℝ V)⁻¹ * Mψ :=
              mul_le_mul_of_nonneg_left (hMψ _) (by positivity)
            have h2 : ‖calderonQFun t (fun x ↦ (ψ x : ℂ)) z‖ ≤ max MQ 0 :=
              (hMQ z).trans (le_max_left _ _)
            calc (t ^ finrank ℝ V)⁻¹ * ‖calderonPsi (t⁻¹ • (z - w))‖ * ‖b w‖ *
                  ‖calderonQFun t (fun x ↦ (ψ x : ℂ)) z‖
                ≤ ((t ^ finrank ℝ V)⁻¹ * Mψ) * ‖b w‖ * max MQ 0 := by gcongr
              _ = C1 * ‖b w‖ := by dsimp only [C1]; ring
          · have hψ0 : calderonPsiT t (z - w) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hw <|
              by
                have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht0 hm)
                have hzB := mem_closedBall.mp hz
                rw [mem_closedBall]
                have htri := dist_triangle w z x₀
                rw [dist_comm w z, dist_eq_norm z w] at htri; linarith
            rw [hψ0, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
            exact mul_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)
              (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
        · rw [hQψ_supp z hz, mul_zero, norm_zero]
          exact mul_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)
            (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
      have h1 : ∫ z : V, calderonQFun t b z * calderonQFun t (fun x ↦ (ψ x : ℂ)) z =
          ∫ z : V, ∫ w : V,
            (calderonPsiT t (z - w) : ℂ) * b w * calderonQFun t (fun x ↦ (ψ x : ℂ)) z := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [calderonQFun_apply, ← integral_mul_const]
      rw [h1, integral_integral_swap hzw_int]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      have hpull : (fun z : V ↦
          (calderonPsiT t (z - w) : ℂ) * b w * calderonQFun t (fun x ↦ (ψ x : ℂ)) z) =
          fun z : V ↦ b w *
            ((calderonPsiT t (z - w) : ℂ) * calderonQFun t (fun x ↦ (ψ x : ℂ)) z) := by
        ext z; ring
      rw [hpull, integral_const_mul]
      congr 1
      have hzx_int : Integrable (fun p : V × V ↦
          (calderonPsiT t (p.1 - w) : ℂ) * (calderonPsiT t (p.1 - p.2) : ℂ) * (ψ p.2 : ℂ))
          ((volume : Measure V).prod (volume : Measure V)) := by
        have hcont : Continuous (fun p : V × V ↦
            (calderonPsiT t (p.1 - w) : ℂ) * (calderonPsiT t (p.1 - p.2) : ℂ) * (ψ p.2 : ℂ)) :=
          ((Complex.continuous_ofReal.comp
            ((continuous_calderonPsiT t).comp (continuous_fst.sub continuous_const))).mul
            (Complex.continuous_ofReal.comp
              ((continuous_calderonPsiT t).comp (continuous_fst.sub continuous_snd)))).mul
            (Complex.continuous_ofReal.comp (ψ.continuous.comp continuous_snd))
        have hcs : HasCompactSupport (fun p : V × V ↦
            (calderonPsiT t (p.1 - w) : ℂ) * (calderonPsiT t (p.1 - p.2) : ℂ) * (ψ p.2 : ℂ)) :=
          HasCompactSupport.of_support_subset_isCompact
            ((isCompact_closedBall w t).prod ψ.hasCompactSupport.isCompact) fun ⟨z, x⟩ hne ↦ by
              constructor
              · by_contra hnot
                have h0 : calderonPsiT t (z - w) = 0 :=
                  image_eq_zero_of_notMem_tsupport fun hm ↦ hnot <| by
                    have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht0 hm)
                    rw [mem_closedBall, dist_eq_norm]; linarith
                exact hne (by dsimp only; rw [h0, Complex.ofReal_zero, zero_mul, zero_mul])
              · by_contra hnot
                have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
                exact hne (by dsimp only; rw [h0, Complex.ofReal_zero, mul_zero])
        exact hcont.integrable_of_hasCompactSupport hcs
      have h2 : ∫ z : V, (calderonPsiT t (z - w) : ℂ) * calderonQFun t (fun x ↦ (ψ x : ℂ)) z =
          ∫ z : V, ∫ x : V,
            (calderonPsiT t (z - w) : ℂ) * (calderonPsiT t (z - x) : ℂ) * (ψ x : ℂ) := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [calderonQFun_apply, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by ring)
      rw [h2, integral_integral_swap hzx_int]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [integral_mul_const]
      congr 1
      have hreal : ∫ z : V, (calderonPsiT t (z - w) : ℂ) * (calderonPsiT t (z - x) : ℂ) =
          ((∫ z : V, calderonPsiT t (z - w) * calderonPsiT t (z - x) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (.of_forall fun z ↦ by simp)
      rw [hreal]
      congr 1
      have hsym : (fun z : V ↦ calderonPsiT t (z - w) * calderonPsiT t (z - x)) =
          fun z : V ↦ calderonPsiT t ((w - x) - (z - x)) * calderonPsiT t (z - x) := by
        ext z
        rw [show (w - x) - (z - x) = -(z - w) by abel, calderonPsiT_neg]
      rw [hsym,
        integral_sub_right_eq_self
          (fun u : V ↦ calderonPsiT t ((w - x) - u) * calderonPsiT t u) x,
        convolution_calderonPsiT ht0 (w - x)]
  rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hslice t ht, ← integral_div]]
  set μI : Measure ℝ := volume.restrict (Ioc ε M)
  have htw_int : Integrable (fun p : ℝ × V ↦
      b p.2 * (∫ x : V, (calderonDilate calderonG p.1 (p.2 - x) : ℂ) * (ψ x : ℂ)) / (p.1 : ℂ))
      (μI.prod (volume : Measure V)) := by
    have hμI_eq : μI.prod (volume : Measure V) =
        (volume : Measure (ℝ × V)).restrict (Ioc ε M ×ˢ (univ : Set V)) := by
      dsimp only [μI]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hconv_cont : ContinuousOn (fun p : ℝ × V ↦
        ∫ x : V, (calderonDilate calderonG p.1 (p.2 - x) : ℂ) * (ψ x : ℂ))
        (Ioc ε M ×ˢ (univ : Set V)) := by
      obtain ⟨MG, hMG⟩ :=
        (hasCompactSupport_calderonG (V := V)).exists_bound_of_continuous
          (contDiff_calderonG (V := V)).continuous
      set BG : ℝ := (ε ^ finrank ℝ V)⁻¹ * max MG 0
      refine continuousOn_iff_continuous_domRestrict.mpr
        (continuous_iff_continuousAt.mpr fun ⟨⟨t₀, w₀⟩, hp₀⟩ ↦ ?_)
      have ht₀ : 0 < t₀ := hε.trans hp₀.1.1
      have hbound_int : Integrable (fun x : V ↦ BG * ‖ψ x‖) volume :=
        (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.const_mul BG
      refine continuousAt_of_dominated (bound := fun x : V ↦ BG * ‖ψ x‖) ?_ ?_ hbound_int ?_
      · exact .of_forall fun ⟨⟨t, w⟩, _⟩ ↦
          ((Complex.continuous_ofReal.comp
            ((contDiff_calderonDilate contDiff_calderonG t).continuous.comp
              (continuous_const.sub continuous_id))).mul
            (Complex.continuous_ofReal.comp ψ.continuous)).aestronglyMeasurable
      · exact .of_forall fun ⟨⟨t, w⟩, htw⟩ ↦ .of_forall fun x ↦ by
          have ht : 0 < t := hε.trans htw.1.1
          rw [norm_mul, Complex.norm_real, Complex.norm_real, calderonDilate_apply, norm_mul,
            Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht _).le)]
          have hpow : (t ^ finrank ℝ V)⁻¹ ≤ (ε ^ finrank ℝ V)⁻¹ :=
            inv_anti₀ (pow_pos hε _) (pow_le_pow_left₀ hε.le htw.1.1.le _)
          have h1 : (t ^ finrank ℝ V)⁻¹ * ‖calderonG (t⁻¹ • (w - x))‖ ≤ BG :=
            mul_le_mul hpow ((hMG _).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      · refine .of_forall fun x ↦ ?_
        have hG_at : ContinuousOn (fun p : ℝ × V ↦ (calderonDilate calderonG p.1 (p.2 - x) : ℂ))
            (Ioc ε M ×ˢ (univ : Set V)) := by
          have heq : (fun p : ℝ × V ↦ calderonDilate calderonG p.1 (p.2 - x)) =
              fun p : ℝ × V ↦ (p.1 ^ finrank ℝ V)⁻¹ * calderonG (p.1⁻¹ • (p.2 - x)) := by
            ext p; rw [calderonDilate_apply]
          refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
          rw [heq]
          have hfst : ContinuousOn (fun p : ℝ × V ↦ p.1) (Ioc ε M ×ˢ (univ : Set V)) :=
            continuous_fst.continuousOn
          exact ((hfst.pow _).inv₀ fun p hp ↦ (pow_pos (hε.trans hp.1.1) _).ne').mul
            (contDiff_calderonG.continuous.continuousOn.comp
              ((hfst.inv₀ fun p hp ↦ (hε.trans hp.1.1).ne').smul
                (continuous_snd.sub continuous_const).continuousOn) (mapsTo_univ _ _))
        exact ((continuousOn_iff_continuous_domRestrict.mp hG_at).continuousAt).mul
          continuousAt_const
    have hmeas : AEStronglyMeasurable (fun p : ℝ × V ↦
        b p.2 * (∫ x : V, (calderonDilate calderonG p.1 (p.2 - x) : ℂ) * (ψ x : ℂ)) / (p.1 : ℂ))
        (μI.prod (volume : Measure V)) := by
      have hconv_m : AEStronglyMeasurable (fun p : ℝ × V ↦
          ∫ x : V, (calderonDilate calderonG p.1 (p.2 - x) : ℂ) * (ψ x : ℂ))
          (μI.prod (volume : Measure V)) := by
        rw [hμI_eq]
        exact hconv_cont.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
      have hinv_m : AEStronglyMeasurable (fun p : ℝ × V ↦ ((p.1 : ℂ)⁻¹))
          (μI.prod (volume : Measure V)) := by
        rw [hμI_eq]
        have hcont_inv : ContinuousOn (fun p : ℝ × V ↦ ((p.1 : ℂ)⁻¹))
            (Ioc ε M ×ˢ (univ : Set V)) :=
          (Complex.continuous_ofReal.comp continuous_fst).continuousOn.inv₀
            fun p hp ↦ Complex.ofReal_ne_zero.mpr (hε.trans hp.1.1).ne'
        exact hcont_inv.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
      have hrew : (fun p : ℝ × V ↦
          b p.2 * (∫ x : V, (calderonDilate calderonG p.1 (p.2 - x) : ℂ) * (ψ x : ℂ)) / (p.1 : ℂ)) =
          fun p : ℝ × V ↦
            (b p.2 * (∫ x : V, (calderonDilate calderonG p.1 (p.2 - x) : ℂ) * (ψ x : ℂ))) *
              ((p.1 : ℂ)⁻¹) := by ext p; rw [div_eq_mul_inv]
      rw [hrew]
      exact ((hb.locallyIntegrable.aestronglyMeasurable.comp_snd).mul hconv_m).mul hinv_m
    obtain ⟨MG, hMG⟩ :=
      (hasCompactSupport_calderonG (V := V)).exists_bound_of_continuous
        (contDiff_calderonG (V := V)).continuous
    set BG : ℝ := (ε ^ finrank ℝ V)⁻¹ * max MG 0 * (∫ x : V, ‖ψ x‖) / ε
    have hi_t : Integrable (fun _ : ℝ ↦ BG) μI := integrableOn_const measure_Ioc_lt_top.ne
    have hi_w : Integrable ((closedBall x₀ (R + M)).indicator (fun w : V ↦ ‖b w‖)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (hb.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall x₀ (R + M))).norm
    refine (hi_t.mul_prod hi_w).mono' hmeas ?_
    rw [hμI_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with ⟨t, w⟩ htw
    have ht : 0 < t := hε.trans htw.1.1
    by_cases hw : w ∈ closedBall x₀ (R + M)
    · rw [indicator_of_mem hw, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hconv_b : ‖∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ)‖ ≤
          (ε ^ finrank ℝ V)⁻¹ * max MG 0 * ∫ x : V, ‖ψ x‖ := by
        calc ‖∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ)‖
            ≤ ∫ x : V, ‖(calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x : V, ((ε ^ finrank ℝ V)⁻¹ * max MG 0) * ‖ψ x‖ := by
              refine integral_mono
                (((Complex.continuous_ofReal.comp
                  ((contDiff_calderonDilate contDiff_calderonG t).continuous.comp
                    (continuous_const.sub continuous_id))).mul
                  (Complex.continuous_ofReal.comp ψ.continuous)).integrable_of_hasCompactSupport
                  ((ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)).norm
                ((ψ.continuous.integrable_of_hasCompactSupport
                  ψ.hasCompactSupport).norm.const_mul _)
                fun x ↦ ?_
              rw [norm_mul, Complex.norm_real, Complex.norm_real, calderonDilate_apply, norm_mul,
                Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht _).le)]
              have hpow : (t ^ finrank ℝ V)⁻¹ ≤ (ε ^ finrank ℝ V)⁻¹ :=
                inv_anti₀ (pow_pos hε _) (pow_le_pow_left₀ hε.le htw.1.1.le _)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hpow ((hMG _).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
                (norm_nonneg _)
          _ = (ε ^ finrank ℝ V)⁻¹ * max MG 0 * ∫ x : V, ‖ψ x‖ := integral_const_mul _ _
      calc ‖b w‖ * ‖∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ)‖ / t
          ≤ ‖b w‖ * ((ε ^ finrank ℝ V)⁻¹ * max MG 0 * ∫ x : V, ‖ψ x‖) / ε := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hconv_b (norm_nonneg _)) hε htw.1.1.le
        _ = BG * ‖b w‖ := by dsimp only [BG]; ring
    · have h0 : ∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ) = 0 := by
        have hvan : ∀ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ) = 0 := fun x ↦ by
          by_cases hx : x ∈ tsupport (ψ : V → ℝ)
          · have hnot : w - x ∉ tsupport (calderonDilate calderonG t) := fun hm ↦ hw <| by
              have h1 : ‖w - x‖ ≤ t := by
                have hs := tsupport_calderonDilate_subset (tsupport_calderonG_subset (V := V)) ht hm
                simpa only [mul_one, mem_closedBall_zero_iff] using hs
              have hxB := mem_ball.mp (hsupp hx)
              rw [mem_closedBall]
              have htri := dist_triangle w x x₀
              rw [dist_eq_norm w x] at htri; linarith [htw.1.2]
            rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
          · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero]
        simp_rw [hvan]; exact integral_zero _ _
      rw [h0, mul_zero, zero_div, norm_zero]
      exact mul_nonneg (by dsimp only [BG]; exact div_nonneg (mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ norm_nonneg _)) hε.le)
        (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
  rw [integral_integral_swap htw_int, ← integral_const_mul]
  have hinner_w : ∀ w : V,
      (calderonConst V : ℂ)⁻¹ *
        ∫ t in Ioc ε M,
          b w * (∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ)) / (t : ℂ) =
      b w * (calderonThetaConvTest ε ψ w : ℂ) -
        b w * (calderonThetaConvTest M ψ w : ℂ) := fun w ↦ by
    have hpull : (fun t : ℝ ↦
        b w * (∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ)) / (t : ℂ)) =
        fun t : ℝ ↦ b w *
          ((∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ)) / (t : ℂ)) := by
      ext t; ring
    rw [hpull, integral_const_mul]
    have htx_int : Integrable (fun p : ℝ × V ↦
        (calderonDilate calderonG p.1 (w - p.2) : ℂ) * (ψ p.2 : ℂ) / (p.1 : ℂ))
        (μI.prod (volume : Measure V)) := by
      have hμI_eq : μI.prod (volume : Measure V) =
          (volume : Measure (ℝ × V)).restrict (Ioc ε M ×ˢ (univ : Set V)) := by
        dsimp only [μI]
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hmeas : AEStronglyMeasurable (fun p : ℝ × V ↦
          (calderonDilate calderonG p.1 (w - p.2) : ℂ) * (ψ p.2 : ℂ) / (p.1 : ℂ))
          (μI.prod (volume : Measure V)) := by
        rw [hμI_eq]
        have hG : ContinuousOn (fun p : ℝ × V ↦ (calderonDilate calderonG p.1 (w - p.2) : ℂ))
            (Ioc ε M ×ˢ (univ : Set V)) := by
          have heq : (fun p : ℝ × V ↦ calderonDilate calderonG p.1 (w - p.2)) =
              fun p : ℝ × V ↦ (p.1 ^ finrank ℝ V)⁻¹ * calderonG (p.1⁻¹ • (w - p.2)) := by
            ext p; rw [calderonDilate_apply]
          refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
          rw [heq]
          have hfst : ContinuousOn (fun p : ℝ × V ↦ p.1) (Ioc ε M ×ˢ (univ : Set V)) :=
            continuous_fst.continuousOn
          exact ((hfst.pow _).inv₀ fun p hp ↦ (pow_pos (hε.trans hp.1.1) _).ne').mul
            (contDiff_calderonG.continuous.continuousOn.comp
              ((hfst.inv₀ fun p hp ↦ (hε.trans hp.1.1).ne').smul
                (continuous_const.sub continuous_snd).continuousOn) (mapsTo_univ _ _))
        exact ((hG.mul (Complex.continuous_ofReal.comp
          (ψ.continuous.comp continuous_snd)).continuousOn).div
          (Complex.continuous_ofReal.comp continuous_fst).continuousOn
          fun p hp ↦ Complex.ofReal_ne_zero.mpr (hε.trans hp.1.1).ne').aestronglyMeasurable
          (measurableSet_Ioc.prod MeasurableSet.univ)
      obtain ⟨MG, hMG⟩ :=
        (hasCompactSupport_calderonG (V := V)).exists_bound_of_continuous
        (contDiff_calderonG (V := V)).continuous
      set BG : ℝ := (ε ^ finrank ℝ V)⁻¹ * max MG 0 / ε
      have hi_t : Integrable (fun _ : ℝ ↦ BG) μI := integrableOn_const measure_Ioc_lt_top.ne
      have hi_x : Integrable (fun x : V ↦ ‖ψ x‖) volume :=
        (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm
      refine (hi_t.mul_prod hi_x).mono' hmeas ?_
      rw [hμI_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with ⟨t, x⟩ htx
      have ht : 0 < t := hε.trans htx.1.1
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht.le, calderonDilate_apply, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht _).le)]
      have hpow : (t ^ finrank ℝ V)⁻¹ ≤ (ε ^ finrank ℝ V)⁻¹ :=
        inv_anti₀ (pow_pos hε _) (pow_le_pow_left₀ hε.le htx.1.1.le _)
      have h1 : (t ^ finrank ℝ V)⁻¹ * ‖calderonG (t⁻¹ • (w - x))‖ * ‖ψ x‖ ≤
          ((ε ^ finrank ℝ V)⁻¹ * max MG 0) * ‖ψ x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hpow ((hMG _).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      calc _ ≤ ((ε ^ finrank ℝ V)⁻¹ * max MG 0) * ‖ψ x‖ / ε :=
            div_le_div₀ (by positivity) h1 hε htx.1.1.le
        _ = BG * ‖ψ x‖ := by dsimp only [BG]; ring
    have hinner_t : (calderonConst V : ℂ)⁻¹ *
        ∫ t in Ioc ε M, (∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ)) / (t : ℂ) =
        (calderonThetaConvTest ε ψ w : ℂ) - (calderonThetaConvTest M ψ w : ℂ) := by
      simp_rw [← integral_div]
      rw [integral_integral_swap htx_int, ← integral_const_mul]
      have hsub_x : ∀ x : V,
          (calderonConst V : ℂ)⁻¹ *
            ∫ t in Ioc ε M, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ) / (t : ℂ) =
          (calderonDilate calderonTheta ε (w - x) : ℂ) * (ψ x : ℂ) -
            (calderonDilate calderonTheta M (w - x) : ℂ) * (ψ x : ℂ) := fun x ↦ by
        have hrearr : (fun t : ℝ ↦
            (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ) / (t : ℂ)) =
            fun t : ℝ ↦ ((calderonDilate calderonG t (w - x) / t : ℝ) : ℂ) * (ψ x : ℂ) := by
          ext t; push_cast; ring
        rw [hrearr, integral_mul_const, integral_complex_ofReal, ← mul_assoc,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          integral_calderonDilate_calderonG_Ioc hε hεM (w - x)]
        push_cast; ring
      simp_rw [hsub_x]
      have hconv_eq : ∀ s : ℝ, ∫ x : V, (calderonDilate calderonTheta s (w - x) : ℂ) * (ψ x : ℂ) =
          (calderonThetaConvTest s ψ w : ℂ) := fun s ↦ by
        rw [calderonThetaConvTest_apply]
        have hre : ∫ x : V, (calderonDilate calderonTheta s (w - x) : ℂ) * (ψ x : ℂ) =
            ∫ x : V, ((calderonDilate calderonTheta s (w - x) * ψ x : ℝ) : ℂ) :=
          integral_congr_ae (.of_forall fun x ↦ by simp)
        rw [hre, integral_complex_ofReal]
        congr 1
        simpa only [sub_sub_cancel] using
          integral_sub_left_eq_self (fun y : V ↦ calderonDilate calderonTheta s y * ψ (w - y))
            volume w
      have hi_s : ∀ s : ℝ,
          Integrable (fun x : V ↦
            (calderonDilate calderonTheta s (w - x) : ℂ) * (ψ x : ℂ)) volume :=
        fun s ↦ ((Complex.continuous_ofReal.comp
          ((contDiff_calderonDilate contDiff_calderonTheta s).continuous.comp
            (continuous_const.sub continuous_id))).mul
          (Complex.continuous_ofReal.comp ψ.continuous)).integrable_of_hasCompactSupport
          ((ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
      rw [integral_sub (hi_s ε) (hi_s M), hconv_eq ε, hconv_eq M]
    calc (calderonConst V : ℂ)⁻¹ *
          (b w * ∫ t in Ioc ε M,
            (∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ)) / (t : ℂ))
        = b w * ((calderonConst V : ℂ)⁻¹ *
            ∫ t in Ioc ε M,
              (∫ x : V, (calderonDilate calderonG t (w - x) : ℂ) * (ψ x : ℂ)) / (t : ℂ)) := by ring
      _ = b w * ((calderonThetaConvTest ε ψ w : ℂ) - (calderonThetaConvTest M ψ w : ℂ)) := by
            rw [hinner_t]
      _ = b w * (calderonThetaConvTest ε ψ w : ℂ) - b w * (calderonThetaConvTest M ψ w : ℂ) := by
            ring
  dsimp only [μI]
  simp_rw [hinner_w]
  have hi_w : ∀ s : ℝ, Integrable (fun w : V ↦ b w * (calderonThetaConvTest s ψ w : ℂ)) volume :=
    fun s ↦ by
      simpa only [Complex.real_smul, mul_comm] using
        LocallyIntegrable.integrable_smul_left_of_hasCompactSupport hb.locallyIntegrable
          (calderonThetaConvTest s ψ).continuous (calderonThetaConvTest s ψ).hasCompactSupport
  exact integral_sub (hi_w ε) (hi_w M)

end ParaproductT1

end MeasureTheory

end
