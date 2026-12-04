module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildBdg
import PaperLib.Probability.SPDE.MildMomentGronwall
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Damped Mild Stochastic Convolutions via $L^2(P)$ Itô Polarization

Unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
for any mild stochastic convolution `I₀` at damping `0` for `Φ`, the damped stochastic convolution
`dampedMildConv b ev hev lam I₀ t ω := I₀ t ω - lam • factorizationOp b ev hev 1 lam (I₀ · ω) t`
is a mild stochastic convolution at damping `lam ≥ 0` for `Φ`.

## Main definitions

- `PaperLib.ProbabilityTheory.dampedMildConv`: damped stochastic convolution operator.

## Main results

- `PaperLib.ProbabilityTheory.damped_mildStochasticConv_of_zero`: `dampedMildConv` is a `lam`-damped
  mild stochastic convolution of `Φ`.

##
- `\label{thm:damped-stoch-conv}`: `damped_mildStochasticConv_of_zero`.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Exponential Damping Kernel Identity -/

section ExponentialKernel

/-- Elementary exponential integral identity: for `u ≤ t`,
`lam * ∫ r in Ioo u t, exp(-(μ + lam) * (t - r)) * exp(-μ * (r - u))` equals
`exp(-μ * (t - u)) - exp(-(μ + lam) * (t - u))`. -/
private lemma exp_damping_kernel_integral {μ lam u t : ℝ} (hut : u ≤ t) :
    lam * ∫ r in Ioo u t, Real.exp (-(μ + lam) * (t - r)) * Real.exp (-μ * (r - u)) =
      Real.exp (-μ * (t - u)) - Real.exp (-(μ + lam) * (t - u)) := by
  by_cases hlam : lam = 0
  · simp [hlam]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hut]
    have hsimp : ∀ r : ℝ,
        Real.exp (-(μ + lam) * (t - r)) * Real.exp (-μ * (r - u)) =
          Real.exp (-(μ + lam) * t + μ * u) * Real.exp (lam * r) := fun r ↦ by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp_rw [hsimp, intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun r ↦ Real.exp (lam * r) / lam
    have hderiv : ∀ r ∈ uIcc u t, HasDerivAt F (Real.exp (lam * r)) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ lam * x) lam r := by
        simpa using (hasDerivAt_id r).const_mul lam
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x)) (Real.exp (lam * r) * lam) r :=
        h1.exp
      simpa [F, mul_div_cancel_right₀ _ hlam] using h2.div_const lam
    have hint : IntervalIntegrable (fun r ↦ Real.exp (lam * r)) volume u t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable u t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have hcancel : lam * (Real.exp (-(μ + lam) * t + μ * u) *
        (Real.exp (lam * t) / lam - Real.exp (lam * u) / lam)) =
        Real.exp (-(μ + lam) * t + μ * u) * Real.exp (lam * t) -
        Real.exp (-(μ + lam) * t + μ * u) * Real.exp (lam * u) := by
      field_simp [hlam]
    rw [hcancel, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring


end ExponentialKernel

/-! ### 2. Damped Mild Stochastic Convolution via $L^2(P)$ Itô Polarization -/

section DampedStochasticConv

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {e₀ : ℕ → H₀}

/-- Damped mild stochastic convolution constructed from an undamped convolution `I₀`:
`dampedMildConv b ev hev lam I₀ t ω := I₀ t ω - lam • factorizationOp b ev hev 1 lam (I₀ · ω) t`. -/
def dampedMildConv {Ω : Type v} (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (lam : ℝ) (I₀ : ℝ≥0 → Ω → H) (t : ℝ≥0) (ω : Ω) : H :=
  I₀ t ω - lam • factorizationOp b ev hev 1 lam (fun s ↦ I₀ s.toNNReal ω) (t : ℝ)

omit [CompleteSpace H] in
/-- Pointwise evaluation equation for `dampedMildConv`. -/
theorem dampedMildConv_apply {Ω : Type v} (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (hev : ∀ k, 0 ≤ ev k) (lam : ℝ) (I₀ : ℝ≥0 → Ω → H) (t : ℝ≥0) (ω : Ω) :
    dampedMildConv b ev hev lam I₀ t ω =
      I₀ t ω - lam • factorizationOp b ev hev 1 lam (fun s ↦ I₀ s.toNNReal ω) (t : ℝ) := by
  rw [dampedMildConv]

/-- Restrict a cylindrical HS Wiener integral from horizon `t` to a smaller horizon `r ≤ t`. -/
private lemma isCylindricalHSWienerIntegral_restrict_le {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {r t : ℝ≥0} (hrt : r ≤ t) {Ψ : ℝ≥0 → Ω → (H →L[ℝ] ℝ)} {J : ℝ≥0 → Ω → ℝ}
    (hJ : IsCylindricalHSWienerIntegral ℱ P β b t Ψ J) :
    IsCylindricalHSWienerIntegral ℱ P β b r Ψ J := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  rcases hJ with ⟨hprog, hhs, hae_int, hint, ⟨hc_ad, hc_ct, hc_lp⟩, h0, hmean, hiso, hstep⟩
  have hsub : Icc (0 : ℝ) (r : ℝ) ⊆ Icc (0 : ℝ) (t : ℝ) :=
    Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hrt)
  refine ⟨fun u hu ↦ hprog u (hu.trans hrt), fun s hs ω ↦ hhs s (hs.trans hrt) ω,
    hae_int.mono fun ω hω ↦ hω.mono_set hsub, ?_,
    ⟨fun s hs ↦ hc_ad s (hs.trans hrt), fun ω ↦ (hc_ct ω).mono (Iic_subset_Iic.mpr hrt), ?_⟩,
    h0, fun s hs ↦ hmean s (hs.trans hrt), fun s hs ↦ hiso s (hs.trans hrt),
    fun s hs ↦ hstep s (hs.trans hrt)⟩
  · have hsm : StronglyMeasurable[ℱ r] (fun ω ↦ ∫ s in Icc (0 : ℝ) (r : ℝ),
        (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) :=
      (isStronglyProgressiveOn_hilbertSchmidtNorm_sq b (fun u hu ↦ hprog u (hu.trans hrt))
        (fun s hs ω ↦ hhs s (hs.trans hrt) ω)).stronglyMeasurable_setIntegral_Icc le_rfl
    refine hint.mono' (hsm.mono (ℱ.le r)).aestronglyMeasurable (hae_int.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hsub hx)
  · have hmeas_r : AEStronglyMeasurable
        (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖J s ω‖) '' Iic r)) P := by
      have : Measurable (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖J s ω‖) '' Iic r)) := by
        by_cases hr0 : r = 0
        · subst hr0
          have heq : (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖J s ω‖) '' Iic (0 : ℝ≥0))) =
              fun ω ↦ ‖J 0 ω‖ := by
            ext ω
            have h0 : (fun s : ℝ≥0 ↦ ‖J s ω‖) '' Iic (0 : ℝ≥0) = {‖J 0 ω‖} := by
              ext y; simp only [mem_image, mem_Iic, le_zero_iff, mem_singleton_iff]
              exact ⟨fun ⟨s, hs, hy⟩ ↦ hy ▸ hs ▸ rfl, fun hy ↦ ⟨0, rfl, hy.symm⟩⟩
            rw [h0, csSup_singleton]
          rw [heq]; exact ((hc_ad 0 bot_le).mono (ℱ.le 0)).norm.measurable
        · have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
          let J_r : ℝ≥0 → Ω → ℝ := fun u ω ↦ J (min u r) ω
          have hJ_r_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ ‖J_r u ω‖) := fun u ↦
            ((hc_ad (min u r) ((min_le_right u r).trans hrt)).mono (ℱ.le _)).norm.measurable
          have hJ_r_cont : ∀ ω, Continuous (fun u : ℝ≥0 ↦ J_r u ω) := fun ω ↦
            (hc_ct ω).comp_continuous (continuous_id.min continuous_const)
              fun u ↦ (min_le_right u r).trans hrt
          have hprod := @measurable_runningSup_prod Ω ℝ mΩ _ (r : ℝ) hr_pos J_r hJ_r_meas hJ_r_cont
          have heq : (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖J s ω‖) '' Iic r)) =
              fun ω ↦ sSup ((fun u : ℝ≥0 ↦ ‖J_r u ω‖) ''
                Iic (min (r : ℝ).toNNReal (r : ℝ).toNNReal)) := by
            ext ω; simp only [min_self, Real.toNNReal_coe]; congr 1; ext y; constructor
            · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by dsimp [J_r]; rw [min_eq_left (mem_Iic.mp hs)]⟩
            · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by dsimp [J_r]; rw [min_eq_left (mem_Iic.mp hs)]⟩
          rw [heq]; exact hprod.comp (measurable_const.prodMk measurable_id)
      exact this.aestronglyMeasurable
    refine hc_lp.mono' hmeas_r (Eventually.of_forall fun ω ↦ ?_)
    have hbdd : BddAbove ((fun s : ℝ≥0 ↦ ‖J s ω‖) '' Iic t) :=
      ((isCompact_Iic_nnreal t).image_of_continuousOn (hc_ct ω).norm).bddAbove
    have hnn : 0 ≤ sSup ((fun s : ℝ≥0 ↦ ‖J s ω‖) '' Iic r) :=
      (norm_nonneg (J 0 ω)).trans (le_csSup
        (((isCompact_Iic_nnreal r).image_of_continuousOn
          ((hc_ct ω).norm.mono (Iic_subset_Iic.mpr hrt))).bddAbove)
        ⟨0, mem_Iic.mpr (zero_le : (0 : ℝ≥0) ≤ r), rfl⟩)
    rw [Real.norm_of_nonneg hnn]
    exact csSup_le_csSup hbdd ⟨‖J 0 ω‖, 0, mem_Iic.mpr (zero_le : (0 : ℝ≥0) ≤ r), rfl⟩
      (Set.image_mono (Iic_subset_Iic.mpr hrt))

/-- Coordinate-wise $L^2(P)$ Itô polarization step for `damped_mildStochasticConv_of_zero`. -/
private lemma dampedMildConv_coord_wienerIntegral {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {hev : ∀ k, 0 ≤ ev k} {lam : ℝ} (hlam : 0 ≤ lam)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {I₀ : ℝ≥0 → Ω → H}
    (hI₀ : IsMildStochasticConv ℱ P β b ev e₀ 0 Φ I₀) {t : ℝ≥0} (ht : 0 < (t : ℝ)) (k : ℕ) :
    ∃ J : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b t
        (fun s ω ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) •
          innerSL ℝ (Φ s ω (e₀ k))) J ∧
      ∀ᵐ ω ∂P, ⟪dampedMildConv b ev hev lam I₀ t ω, b k⟫_ℝ = J t ω := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  rcases isMildStochasticConv_iff.mp hI₀ with ⟨hI₀_ad, hI₀_ct, hI₀_0, hI₀_coord⟩
  obtain ⟨J₀_t, hJ₀_t, hae_t⟩ := hI₀_coord t k
  have hΨ₀_prog := hJ₀_t.1
  have hΨ₀_ae := hJ₀_t.2.2.1
  have hΨ₀_int := hJ₀_t.2.2.2.1
  have hex_J_of : ∀ (sc : ℝ≥0 → ℝ) (C : ℝ), 0 ≤ C → Measurable sc →
      (∀ s ≤ t, |sc s| ≤ C) →
      ∃ J : ℝ≥0 → Ω → ℝ,
        IsCylindricalHSWienerIntegral ℱ P β b t (fun s ω ↦ sc s • innerSL ℝ (Φ s ω (e₀ k))) J := by
    intro sc C hC hsc_m hsc_bd
    let mult : ℝ≥0 → ℝ := fun s ↦ sc s * Real.exp (ev k * ((t : ℝ) - (s : ℝ)))
    have hmult_m : Measurable mult :=
      hsc_m.mul (Real.measurable_exp.comp (measurable_const.mul
        (measurable_const.sub NNReal.continuous_coe.measurable)))
    have hprog : IsStronglyProgressiveOn ℱ t (fun s ω ↦ sc s • innerSL ℝ (Φ s ω (e₀ k))) := by
      intro u hu
      let mU : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
      have heq : (fun q : Iic u × Ω ↦ sc q.1.1 • innerSL ℝ (Φ q.1.1 q.2 (e₀ k))) =
          fun q : Iic u × Ω ↦ mult q.1.1 •
            (Real.exp (-(ev k + 0) * ((t : ℝ) - (q.1.1 : ℝ))) •
              innerSL ℝ (Φ q.1.1 q.2 (e₀ k))) := by
        ext q; dsimp [mult]; rw [smul_smul]; congr 1
        rw [add_zero, mul_assoc, ← Real.exp_add]; simp
      rw [heq]
      have hm_sm : StronglyMeasurable[mU] (fun q : Iic u × Ω ↦ mult q.1.1) :=
        (hmult_m.comp (continuous_subtype_val.measurable.comp
          (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u)))).stronglyMeasurable
      exact hm_sm.smul (hΨ₀_prog u hu)
    have hhs : ∀ s ≤ t, ∀ ω, (sc s • innerSL ℝ (Φ s ω (e₀ k))).IsHilbertSchmidt := fun s _ ω ↦
      (isHilbertSchmidt_innerSL _).smul (sc s)
    let K : ℝ := (C * Real.exp (ev k * (t : ℝ))) ^ 2
    have hpt_le : ∀ s ≤ t, ∀ ω,
        (sc s • innerSL ℝ (Φ s ω (e₀ k))).hilbertSchmidtNorm ^ 2 ≤
          K * (Real.exp (-(ev k + 0) * ((t : ℝ) - (s : ℝ))) •
            innerSL ℝ (Φ s ω (e₀ k))).hilbertSchmidtNorm ^ 2 := fun s hs ω ↦ by
      rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, ContinuousLinearMap.hilbertSchmidtNorm_smul,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hsc2 : sc s ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs (sc s)]; exact pow_le_pow_left₀ (abs_nonneg _) (hsc_bd s hs) 2
      have hexp1 : 1 ≤ Real.exp (ev k * (t : ℝ)) ^ 2 *
          Real.exp (-(ev k + 0) * ((t : ℝ) - (s : ℝ))) ^ 2 := by
        rw [← mul_pow, ← Real.exp_add]
        have hge : 1 ≤ Real.exp (ev k * (t : ℝ) + -(ev k + 0) * ((t : ℝ) - (s : ℝ))) :=
          Real.one_le_exp (by
            have : ev k * (t : ℝ) + -(ev k + 0) * ((t : ℝ) - (s : ℝ)) = ev k * (s : ℝ) := by ring
            rw [this]; exact mul_nonneg (hev k) s.coe_nonneg)
        nlinarith
      dsimp [K]
      calc sc s ^ 2 * (innerSL ℝ (Φ s ω (e₀ k))).hilbertSchmidtNorm ^ 2
          ≤ C ^ 2 * (innerSL ℝ (Φ s ω (e₀ k))).hilbertSchmidtNorm ^ 2 :=
            mul_le_mul_of_nonneg_right hsc2 (sq_nonneg _)
        _ ≤ C ^ 2 * (Real.exp (ev k * (t : ℝ)) ^ 2 *
              Real.exp (-(ev k + 0) * ((t : ℝ) - (s : ℝ))) ^ 2) *
              (innerSL ℝ (Φ s ω (e₀ k))).hilbertSchmidtNorm ^ 2 := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (sq_nonneg _) hexp1) (sq_nonneg C)
        _ = (C * Real.exp (ev k * (t : ℝ))) ^ 2 *
              (Real.exp (-(ev k + 0) * ((t : ℝ) - (s : ℝ))) ^ 2 *
                (innerSL ℝ (Φ s ω (e₀ k))).hilbertSchmidtNorm ^ 2) := by ring
    have hae_int : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        (sc s.toNNReal • innerSL ℝ (Φ s.toNNReal ω (e₀ k))).hilbertSchmidtNorm ^ 2)
        (Icc 0 (t : ℝ)) volume := by
      filter_upwards [hΨ₀_ae] with ω hω
      have hsm_p : IsStronglyProgressiveOn ℱ (t : ℝ).toNNReal
          (fun s ω ↦ (sc s • innerSL ℝ (Φ s ω (e₀ k))).hilbertSchmidtNorm ^ 2) := fun u hu ↦ by
        rw [Real.toNNReal_coe] at hu
        exact isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hprog hhs u hu
      have hsm_icc : AEStronglyMeasurable (fun s : ℝ ↦
          (sc s.toNNReal • innerSL ℝ (Φ s.toNNReal ω (e₀ k))).hilbertSchmidtNorm ^ 2)
          (volume.restrict (Icc 0 (t : ℝ))) := by
        have heq_m : volume.restrict (Ioo (0 : ℝ) (t : ℝ)) =
            volume.restrict (Icc (0 : ℝ) (t : ℝ)) :=
          Measure.restrict_congr_set (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc)
        rw [← heq_m]
        exact (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hsm_p).2 ω
      refine (hω.const_mul K).mono' hsm_icc ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
    have hint : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ),
        (sc s.toNNReal • innerSL ℝ (Φ s.toNNReal ω (e₀ k))).hilbertSchmidtNorm ^ 2) P := by
      have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ),
          (sc s.toNNReal • innerSL ℝ (Φ s.toNNReal ω (e₀ k))).hilbertSchmidtNorm ^ 2) :=
        (isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hprog hhs)
          |>.stronglyMeasurable_setIntegral_Icc le_rfl
      refine (hΨ₀_int.const_mul K).mono' (hsm.mono (ℱ.le t)).aestronglyMeasurable ?_
      filter_upwards [hΨ₀_ae, hae_int] with ω hω0 hω1
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
        ← integral_const_mul]
      exact setIntegral_mono_on hω1 (hω0.const_mul K) measurableSet_Icc
        fun s hs ↦ hpt_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
    obtain ⟨J, hJ, _⟩ := hβ.exists_isCylindricalHSWienerIntegral b t hprog hhs hae_int hint
    exact ⟨J, hJ⟩
  -- Build J_lam for exp(-(ev k + lam) * (t - s))
  obtain ⟨J_lam, hJ_lam⟩ := hex_J_of (fun s ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))) 1
    zero_le_one
    (Real.measurable_exp.comp (measurable_const.mul
      (measurable_const.sub NNReal.continuous_coe.measurable)))
    (fun s hs ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, NNReal.coe_le_coe.mpr hs]))
  refine ⟨J_lam, hJ_lam, ?_⟩
  -- Build J_r on [0, t] for each r ∈ (0, t) and show J_r t =ᵐ[P] ⟪I₀ r.toNNReal, b k⟫_ℝ
  have hex_Jr : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ), ∃ Jr : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b t
        (fun s ω ↦ (if s ≤ r.toNNReal then Real.exp (-ev k * (r - (s : ℝ))) else 0) •
          innerSL ℝ (Φ s ω (e₀ k))) Jr ∧
      ∀ᵐ ω ∂P, ⟪I₀ r.toNNReal ω, b k⟫_ℝ = Jr t ω := fun r hr ↦ by
    have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2.le
    have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1.le
    obtain ⟨Jr, hJr⟩ := hex_J_of
      (fun s ↦ if s ≤ r.toNNReal then Real.exp (-ev k * (r - (s : ℝ))) else 0) 1 zero_le_one
      (Measurable.ite (measurableSet_Iic (a := r.toNNReal))
        (Real.measurable_exp.comp (measurable_const.mul
          (measurable_const.sub NNReal.continuous_coe.measurable))) measurable_const)
      (fun s _ ↦ by
        split_ifs with hsr
        · rw [abs_of_pos (Real.exp_pos _)]
          have : (s : ℝ) ≤ r := hr_coe ▸ NNReal.coe_le_coe.mpr hsr
          exact Real.exp_le_one_iff.mpr (by nlinarith [hev k])
        · simp)
    have hstop := hJr.stopped hβ (τ := fun _ ↦ r.toNNReal) (fun _ ↦ hr_le) (fun s _ ↦ by
      by_cases h : r.toNNReal ≤ s
      · rw [show {ω : Ω | r.toNNReal ≤ s} = Set.univ from Set.eq_univ_of_forall fun _ ↦ h]
        exact @MeasurableSet.univ _ (ℱ s)
      · rw [show {ω : Ω | r.toNNReal ≤ s} = ∅ from Set.eq_empty_of_forall_notMem fun _ ↦ h]
        exact @MeasurableSet.empty _ (ℱ s))
    have hae_stop := hJr.ae_forall_eq_of_ae_eq hβ hstop (Eventually.of_forall fun ω ↦
      ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ by
        by_cases hsr : s.toNNReal ≤ r.toNNReal <;> simp [hsr])
    obtain ⟨J₀_r, hJ₀_r, hae_r⟩ := hI₀_coord r.toNNReal k
    have hJr_res := isCylindricalHSWienerIntegral_restrict_le hr_le hJr
    have hae_res := hJr_res.ae_forall_eq_of_ae_eq hβ hJ₀_r (Eventually.of_forall fun ω ↦
      ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
        have hsr : s.toNNReal ≤ r.toNNReal := Real.toNNReal_le_iff_le_coe.mpr hs.2
        simp [hsr, hr_coe])
    refine ⟨Jr, hJr, ?_⟩
    filter_upwards [hae_r, hae_stop, hae_res] with ω hωr hωs hωres
    have h1 := hωs t le_rfl; rw [min_eq_right hr_le] at h1
    have h2 := hωres r.toNNReal le_rfl
    rw [hωr, ← h2, ← h1]
  -- Define A = J₀_t t - J_lam t and B = lam * ∫_0^t w(r) ⟪I₀ r, b k⟫ dr
  let w : ℝ → ℝ := fun r ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - r))
  let f : ℝ → Ω → ℝ := fun r ω ↦ ⟪I₀ r.toNNReal ω, b k⟫_ℝ
  let A : Ω → ℝ := fun ω ↦ J₀_t t ω - J_lam t ω
  let B : Ω → ℝ := fun ω ↦ lam * ∫ r in Ioo 0 (t : ℝ), w r * f r ω
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hw_meas : Measurable w := hw_cont.measurable
  have hinner_damped : ∀ ω, ⟪dampedMildConv b ev hev lam I₀ t ω, b k⟫_ℝ =
      ⟪I₀ t ω, b k⟫_ℝ - B ω := fun ω ↦ by
    dsimp [dampedMildConv, B]
    rw [inner_sub_left, real_inner_smul_left]
    congr 1; congr 1
    rw [factorizationOp_apply, real_inner_comm, ← innerSL_apply_apply ℝ (b k)]
    have hI_cont_r : Continuous (fun r : ℝ ↦ I₀ r.toNNReal ω) :=
      (hI₀_ct ω).comp continuous_real_toNNReal
    have hφ_int : IntegrableOn (fun r : ℝ ↦ ((t : ℝ) - r) ^ ((1 : ℝ) - 1) •
        Real.exp (-lam * ((t : ℝ) - r)) • b.spectralSemigroupOp ev hev ((t : ℝ) - r)
          (I₀ r.toNNReal ω)) (Ioo 0 (t : ℝ)) volume := by
      have hcont : ContinuousOn (fun r : ℝ ↦ Real.exp (-lam * ((t : ℝ) - r)) •
          b.spectralSemigroupOp ev hev ((t : ℝ) - r) (I₀ r.toNNReal ω)) (Icc 0 (t : ℝ)) :=
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).smul
          ((continuous_spectralSemigroupOp_joint b ev hev).comp
            ((continuous_const.sub continuous_id).prodMk hI_cont_r))).continuousOn
      exact (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun r _ ↦ by simp) measurableSet_Ioo
    rw [← (innerSL ℝ (b k)).integral_comp_comm hφ_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    simp only [sub_self, Real.rpow_zero, one_smul, innerSL_apply_apply, inner_smul_right]
    have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (b.isSelfAdjoint_spectralSemigroupOp ev hev ((t : ℝ) - r))
    have hsym : ⟪b k, b.spectralSemigroupOp ev hev ((t : ℝ) - r) (I₀ r.toNNReal ω)⟫_ℝ =
        ⟪b.spectralSemigroupOp ev hev ((t : ℝ) - r) (b k), I₀ r.toNNReal ω⟫_ℝ :=
      (hsa (b k) (I₀ r.toNNReal ω)).symm
    rw [hsym, b.spectralSemigroupOp_apply_basis, max_eq_left (sub_nonneg.mpr hr.2.le),
      inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm _ (b k)]
    dsimp [w, f]
    rw [show Real.exp (-(ev k + lam) * ((t : ℝ) - r)) =
        Real.exp (-lam * ((t : ℝ) - r)) * Real.exp (-ev k * ((t : ℝ) - r)) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  -- Show ∫ ω, (B ω - A ω) ^ 2 ∂P = 0 via 3-term L^2 Itô polarization
  let μt := volume.restrict (Ioo (0 : ℝ) (t : ℝ))
  let a_sc : ℝ≥0 → ℝ := fun s ↦
    Real.exp (-(ev k + 0) * ((t : ℝ) - (s : ℝ))) - Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))
  have hJ_A : IsCylindricalHSWienerIntegral ℱ P β b t
      (fun s ω ↦ a_sc s • innerSL ℝ (Φ s ω (e₀ k))) (fun s ω ↦ J₀_t s ω - J_lam s ω) :=
    (hJ₀_t.wSub hβ hJ_lam).congr_integrand fun s _ ω ↦ by dsimp [a_sc]; rw [sub_smul]
  -- Integrability of ‖Φ s ω (e₀ k)‖^2 on (Ioo 0 t) × Ω
  have hΦ_sq_prod : Integrable (fun q : ℝ × Ω ↦ ‖Φ q.1.toNNReal q.2 (e₀ k)‖ ^ 2) (μt.prod P) := by
    let C_exp : ℝ := Real.exp (2 * ev k * (t : ℝ))
    have hΨ_prod : Integrable (fun q : ℝ × Ω ↦
        (Real.exp (-(ev k + 0) * ((t : ℝ) - (q.1.toNNReal : ℝ))) •
          innerSL ℝ (Φ q.1.toNNReal q.2 (e₀ k))).hilbertSchmidtNorm ^ 2) (μt.prod P) := by
      have hsm_p : IsStronglyProgressiveOn ℱ (t : ℝ).toNNReal
          (fun s ω ↦ (Real.exp (-(ev k + 0) * ((t : ℝ) - (s : ℝ))) •
            innerSL ℝ (Φ s ω (e₀ k))).hilbertSchmidtNorm ^ 2) := fun u hu ↦ by
        rw [Real.toNNReal_coe] at hu
        exact isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hΨ₀_prog hJ₀_t.2.1 u hu
      have hsm := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hsm_p).1
      rw [integrable_prod_iff' hsm]
      refine ⟨hΨ₀_ae.mono fun ω hω ↦ hω.mono_set Ioo_subset_Icc_self, ?_⟩
      have heq_int : ∀ ω, (∫ s in Ioo (0 : ℝ) (t : ℝ),
          ‖(Real.exp (-(ev k + 0) * ((t : ℝ) - (s.toNNReal : ℝ))) •
            innerSL ℝ (Φ s.toNNReal ω (e₀ k))).hilbertSchmidtNorm ^ 2‖) =
          ∫ s in Icc (0 : ℝ) (t : ℝ),
            (Real.exp (-(ev k + 0) * ((t : ℝ) - (s.toNNReal : ℝ))) •
              innerSL ℝ (Φ s.toNNReal ω (e₀ k))).hilbertSchmidtNorm ^ 2 := fun ω ↦ by
        rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ Real.norm_of_nonneg (sq_nonneg _)
      exact hΨ₀_int.congr (Eventually.of_forall fun ω ↦ (heq_int ω).symm)
    have hsm_Φ : AEStronglyMeasurable (fun q : ℝ × Ω ↦ ‖Φ q.1.toNNReal q.2 (e₀ k)‖ ^ 2)
        (μt.prod P) := by
      have heq : ∀ᵐ q : ℝ × Ω ∂(μt.prod P), ‖Φ q.1.toNNReal q.2 (e₀ k)‖ ^ 2 =
          Real.exp (2 * ev k * ((t : ℝ) - (q.1.toNNReal : ℝ))) *
            (Real.exp (-(ev k + 0) * ((t : ℝ) - (q.1.toNNReal : ℝ))) •
              innerSL ℝ (Φ q.1.toNNReal q.2 (e₀ k))).hilbertSchmidtNorm ^ 2 :=
        Eventually.of_forall fun q ↦ by
          rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow,
            hilbertSchmidtNorm_innerSL_sq, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
          rw [← mul_assoc, ← Real.exp_add]
          have : 2 * ev k * ((t : ℝ) - (q.1.toNNReal : ℝ)) +
              (2 : ℕ) * (-(ev k + 0) * ((t : ℝ) - (q.1.toNNReal : ℝ))) = 0 := by push_cast; ring
          rw [this, Real.exp_zero, one_mul]
      have hcont_exp : Continuous (fun s : ℝ ↦
          Real.exp (2 * ev k * ((t : ℝ) - (s.toNNReal : ℝ)))) :=
        Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub (NNReal.continuous_coe.comp continuous_real_toNNReal)))
      exact ((hcont_exp.measurable.comp measurable_fst).aestronglyMeasurable.mul
        hΨ_prod.aestronglyMeasurable).congr (heq.mono fun _ h ↦ h.symm)
    refine (hΨ_prod.const_mul C_exp).mono' hsm_Φ (ae_prod_fst_mem_Ioo.mono fun q hq ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow,
      hilbertSchmidtNorm_innerSL_sq, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
    rw [← mul_assoc, ← Real.exp_add]
    have hge1 : 1 ≤ Real.exp (2 * ev k * (t : ℝ) +
        (2 : ℕ) * (-(ev k + 0) * ((t : ℝ) - (q.1.toNNReal : ℝ)))) :=
      Real.one_le_exp (by
        have hcoe : (q.1.toNNReal : ℝ) = q.1 := Real.coe_toNNReal q.1 hq.1.le
        rw [hcoe]
        have : 2 * ev k * (t : ℝ) + (2 : ℕ) * (-(ev k + 0) * ((t : ℝ) - q.1)) =
            2 * ev k * q.1 := by push_cast; ring
        rw [this]; nlinarith [hev k, hq.1])
    exact le_mul_of_one_le_left (sq_nonneg _) hge1
  let g : ℝ → ℝ := fun u ↦ ∫ ω, ‖Φ u.toNNReal ω (e₀ k)‖ ^ 2 ∂P
  have hg_int : IntegrableOn g (Ioo 0 (t : ℝ)) volume := hΦ_sq_prod.integral_prod_left
  let E : ℝ := ∫ u in Ioo 0 (t : ℝ), a_sc u.toNNReal ^ 2 * g u
  have hA_sq_int : Integrable (fun ω ↦ A ω ^ 2) P := by
    have h := (IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le_bdg hβ le_rfl hJ_A
      (by norm_num : (0 : ℝ) < 2)
      (by simpa using hJ_A.integrable_integral_hilbertSchmidtNorm_sq)).2.2.1
    simpa [A, Real.norm_eq_abs, sq_abs] using h
  have hA_sq_eq : ∫ ω, A ω ^ 2 ∂P = E := by
    have h1 := IsCylindricalHSWienerIntegral.integral_mul_eq_innerSL hβ b t hJ_A hJ_A
    have hprod_a : Integrable (fun q : ℝ × Ω ↦ a_sc q.1.toNNReal ^ 2 *
        ‖Φ q.1.toNNReal q.2 (e₀ k)‖ ^ 2) (μt.prod P) := by
      refine (hΦ_sq_prod.const_mul 4).mono' ?_ (ae_prod_fst_mem_Ioo.mono fun q hq ↦ ?_)
      · have hm_coe : Measurable (fun u : ℝ ↦ (u.toNNReal : ℝ)) :=
          NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable
        exact (((Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub hm_coe))).sub
          (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub hm_coe)))).pow_const
              2 |>.comp measurable_fst).aestronglyMeasurable.mul hΦ_sq_prod.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have he1 : Real.exp (-(ev k + 0) * ((t : ℝ) - q.1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hev k, hq.2])
        have he2 : Real.exp (-(ev k + lam) * ((t : ℝ) - q.1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hq.2])
        have ha2 : a_sc q.1.toNNReal ^ 2 ≤ 4 := by
          dsimp [a_sc]; rw [max_eq_left hq.1.le]
          nlinarith [Real.exp_pos (-(ev k + 0) * ((t : ℝ) - q.1)),
            Real.exp_pos (-(ev k + lam) * ((t : ℝ) - q.1))]
        exact mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
    calc ∫ ω, A ω ^ 2 ∂P = ∫ ω, A ω * A ω ∂P := by simp_rw [sq]
      _ = ∫ ω, (∫ u in Icc (0 : ℝ) (t : ℝ),
            a_sc u.toNNReal * a_sc u.toNNReal * ‖Φ u.toNNReal ω (e₀ k)‖ ^ 2) ∂P := h1
      _ = ∫ ω, (∫ u in Ioo (0 : ℝ) (t : ℝ),
            a_sc u.toNNReal ^ 2 * ‖Φ u.toNNReal ω (e₀ k)‖ ^ 2) ∂P := by
          congr 1; ext ω; rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
          simp_rw [sq]
      _ = ∫ u in Ioo (0 : ℝ) (t : ℝ),
            (∫ ω, a_sc u.toNNReal ^ 2 * ‖Φ u.toNNReal ω (e₀ k)‖ ^ 2 ∂P) := by
          rw [← integral_prod_symm _ hprod_a, integral_prod _ hprod_a]
      _ = E := by
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          rw [integral_const_mul]
  -- Fubini on f r ω (jointly in L^2(μt × P))
  have hf_prod_sm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ f q.1 q.2) (μt.prod P) := by
    have hI_prog : IsStronglyProgressiveOn ℱ (t : ℝ).toNNReal I₀ :=
      isStronglyProgressiveOn_of_continuousOn (fun s _ ↦ hI₀_ad s)
        (fun ω ↦ (hI₀_ct ω).continuousOn)
    have h1 := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hI_prog).1
    exact ((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable h1).congr
      (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have hf_sq_bound : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ),
      Integrable (fun ω ↦ f r ω ^ 2) P ∧
      ∫ ω, f r ω ^ 2 ∂P ≤ ∫ u in Ioo 0 (t : ℝ), g u := fun r hr ↦ by
    obtain ⟨Jr, hJr, hae_r⟩ := hex_Jr r hr
    have hJr_sq : Integrable (fun ω ↦ Jr t ω ^ 2) P := by
      have h := (IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le_bdg hβ le_rfl hJr
        (by norm_num : (0 : ℝ) < 2)
        (by simpa using hJr.integrable_integral_hilbertSchmidtNorm_sq)).2.2.1
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hf_sq_i : Integrable (fun ω ↦ f r ω ^ 2) P :=
      hJr_sq.congr (hae_r.mono fun ω hω ↦ by dsimp [f]; rw [hω])
    refine ⟨hf_sq_i, ?_⟩
    have hiso := IsCylindricalHSWienerIntegral.integral_mul_eq_innerSL hβ b t hJr hJr
    have heq_f : ∫ ω, f r ω ^ 2 ∂P = ∫ ω, Jr t ω * Jr t ω ∂P :=
      integral_congr_ae (hae_r.mono fun ω hω ↦ by dsimp [f]; rw [hω, sq])
    rw [heq_f, hiso]
    have hle_ω : ∀ᵐ ω ∂P,
        (∫ s in Icc (0 : ℝ) (t : ℝ),
          (if s.toNNReal ≤ r.toNNReal then Real.exp (-ev k * (r - (s.toNNReal : ℝ))) else 0) *
          (if s.toNNReal ≤ r.toNNReal then Real.exp (-ev k * (r - (s.toNNReal : ℝ))) else 0) *
          ‖Φ s.toNNReal ω (e₀ k)‖ ^ 2) ≤
        ∫ s in Ioo 0 (t : ℝ), ‖Φ s.toNNReal ω (e₀ k)‖ ^ 2 := by
      filter_upwards [hJr.2.2.1,
        (integrable_prod_iff' hΦ_sq_prod.aestronglyMeasurable).mp hΦ_sq_prod |>.1] with ω hωJ hωΦ
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on ?_ hωΦ measurableSet_Ioo fun s hs ↦ ?_
      · refine hωΦ.mono' ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
        · have h1 := hωJ.mono_set Ioo_subset_Icc_self
          refine h1.aestronglyMeasurable.congr (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow,
            hilbertSchmidtNorm_innerSL_sq, Real.norm_eq_abs, sq_abs, sq]
        · rw [Real.norm_of_nonneg (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))]
          split_ifs with hsr
          · have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
            have hle_r : s ≤ r := by
              have := NNReal.coe_le_coe.mpr hsr
              rwa [hcoe, Real.coe_toNNReal r hr.1.le] at this
            have he1 : Real.exp (-ev k * (r - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hev k])
            rw [hcoe]
            have hmul1 : Real.exp (-ev k * (r - s)) * Real.exp (-ev k * (r - s)) ≤ 1 :=
              (mul_le_of_le_one_left (Real.exp_pos _).le he1).trans he1
            exact mul_le_of_le_one_left (sq_nonneg _) hmul1
          · simp
      · split_ifs with hsr
        · have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
          have hle_r : s ≤ r := by
            have := NNReal.coe_le_coe.mpr hsr
            rwa [hcoe, Real.coe_toNNReal r hr.1.le] at this
          have he1 : Real.exp (-ev k * (r - s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hev k])
          rw [hcoe]
          have hmul1 : Real.exp (-ev k * (r - s)) * Real.exp (-ev k * (r - s)) ≤ 1 :=
            (mul_le_of_le_one_left (Real.exp_pos _).le he1).trans he1
          exact mul_le_of_le_one_left (sq_nonneg _) hmul1
        · simp
    refine (integral_mono_ae ?_ hΦ_sq_prod.swap.integral_prod_left hle_ω).trans_eq ?_
    · refine hJr.2.2.2.1.congr (Eventually.of_forall fun ω ↦ ?_)
      refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow,
        hilbertSchmidtNorm_innerSL_sq, Real.norm_eq_abs, sq_abs, sq]
    · dsimp only [Function.comp_apply, Prod.swap_prod_mk]
      rw [← integral_prod_symm _ hΦ_sq_prod, integral_prod _ hΦ_sq_prod]
  have hf_sq_prod : Integrable (fun q : ℝ × Ω ↦ f q.1 q.2 ^ 2) (μt.prod P) := by
    have hf2_sm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ f q.1 q.2 ^ 2) (μt.prod P) :=
      hf_prod_sm.pow 2
    rw [integrable_prod_iff hf2_sm]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ (hf_sq_bound r hr).1, ?_⟩
    refine (integrableOn_const (C := ∫ u in Ioo 0 (t : ℝ), g u) (by simp)).mono'
      (hf2_sm.norm.integral_prod_right')
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
    have hnn : 0 ≤ ∫ ω, ‖f r ω ^ 2‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (hf_sq_bound r hr).2
  have hB_sq_int : Integrable (fun ω ↦ B ω ^ 2) P := by
    have hwf_sm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ w q.1 * f q.1 q.2) (μt.prod P) :=
      (hw_meas.comp measurable_fst).aestronglyMeasurable.mul hf_prod_sm
    have hB_sm : AEStronglyMeasurable B P :=
      ((hwf_sm.comp_measurePreserving Measure.measurePreserving_swap)
        |>.integral_prod_right').const_mul lam
    have hdom := (hf_sq_prod.swap.integral_prod_left).const_mul (lam ^ 2 * (t : ℝ))
    refine hdom.mono' (hB_sm.pow 2)
      (((integrable_prod_iff' hf_sq_prod.aestronglyMeasurable).mp hf_sq_prod).1.mono
        fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : (∫ r in Ioo 0 (t : ℝ), w r * f r ω) ^ 2 ≤
        (t : ℝ) * ∫ r in Ioo 0 (t : ℝ), f r ω ^ 2 := by
      have hw1 : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ), |w r * f r ω| ≤ |f r ω| := fun r hr ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hr.2]))
      have hf_sm_ω : AEStronglyMeasurable (fun r : ℝ ↦ f r ω) μt :=
        ((innerSL ℝ (b k)).continuous.comp ((hI₀_ct ω).comp
          continuous_real_toNNReal)).aestronglyMeasurable.congr
          (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
      have hwf_i : IntegrableOn (fun r ↦ w r * f r ω) (Ioo 0 (t : ℝ)) volume :=
        ((integrableOn_const (C := (1 : ℝ)) (by simp)).add hω).mono'
          (hw_cont.aestronglyMeasurable.mul hf_sm_ω)
          ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
            rw [Real.norm_eq_abs, Pi.add_apply]
            exact (hw1 r hr).trans (by nlinarith [sq_nonneg (|f r ω| - 1), sq_abs (f r ω)]))
      have habs_i : IntegrableOn (fun r ↦ |f r ω|) (Ioo 0 (t : ℝ)) volume :=
        ((integrableOn_const (C := (1 : ℝ)) (by simp)).add hω).mono'
          (continuous_abs.comp_aestronglyMeasurable hf_sm_ω)
          (Eventually.of_forall fun r ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
            nlinarith [sq_nonneg (|f r ω| - 1), sq_abs (f r ω)])
      have habs_le : |∫ r in Ioo 0 (t : ℝ), w r * f r ω| ≤ ∫ r in Ioo 0 (t : ℝ), |f r ω| :=
        (abs_integral_le_integral_abs).trans
          (setIntegral_mono_on hwf_i.abs habs_i measurableSet_Ioo hw1)
      have hsq_le : (∫ r in Ioo 0 (t : ℝ), |f r ω|) ^ 2 ≤
          (t : ℝ) * ∫ r in Ioo 0 (t : ℝ), f r ω ^ 2 := by
        let c0 : ℝ := (∫ r in Ioo 0 (t : ℝ), |f r ω|) / (t : ℝ)
        have hnn_int : 0 ≤ ∫ r in Ioo 0 (t : ℝ), (|f r ω| - c0) ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : (fun r : ℝ ↦ (|f r ω| - c0) ^ 2) =
            fun r ↦ f r ω ^ 2 - 2 * c0 * |f r ω| + c0 ^ 2 := by
          ext r; rw [sub_sq, sq_abs]; ring
        have h1_int : Integrable (fun r ↦ f r ω ^ 2 - 2 * c0 * |f r ω|) μt :=
          hω.sub (habs_i.const_mul _)
        rw [hexp, integral_add h1_int (integrableOn_const (by simp)),
          integral_sub hω (habs_i.const_mul _), integral_const_mul,
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.le, sub_zero] at hnn_int
        have hmul := mul_nonneg ht.le hnn_int
        have hsimp : (t : ℝ) * ((∫ r in Ioo 0 (t : ℝ), f r ω ^ 2) -
            2 * c0 * (∫ r in Ioo 0 (t : ℝ), |f r ω|) + (t : ℝ) * c0 ^ 2) =
            (t : ℝ) * (∫ r in Ioo 0 (t : ℝ), f r ω ^ 2) -
            (∫ r in Ioo 0 (t : ℝ), |f r ω|) ^ 2 := by
          dsimp [c0]; field_simp [ht.ne']; ring
        linarith
      calc (∫ r in Ioo 0 (t : ℝ), w r * f r ω) ^ 2
          = |∫ r in Ioo 0 (t : ℝ), w r * f r ω| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ r in Ioo 0 (t : ℝ), |f r ω|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        _ ≤ (t : ℝ) * ∫ r in Ioo 0 (t : ℝ), f r ω ^ 2 := hsq_le
    dsimp [B]; rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg lam)).trans_eq (by ring)
  -- Helper: compute ∫ ω, f r ω * A ω ∂P
  have hcov_fA : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ),
      ∫ ω, f r ω * A ω ∂P =
        ∫ u in Ioo 0 r, Real.exp (-ev k * (r - u)) * a_sc u.toNNReal * g u := fun r hr ↦ by
    obtain ⟨Jr, hJr, hae_r⟩ := hex_Jr r hr
    have heq_fA : ∫ ω, f r ω * A ω ∂P = ∫ ω, Jr t ω * (J₀_t t ω - J_lam t ω) ∂P :=
      integral_congr_ae (hae_r.mono fun ω hω ↦ by dsimp [f, A]; rw [hω])
    have h1 := IsCylindricalHSWienerIntegral.integral_mul_eq_innerSL hβ b t hJr hJ_A
    rw [heq_fA, h1]
    have hprod : Integrable (fun q : ℝ × Ω ↦
        (if q.1.toNNReal ≤ r.toNNReal then Real.exp (-ev k * (r - (q.1.toNNReal : ℝ))) else 0) *
        a_sc q.1.toNNReal * ‖Φ q.1.toNNReal q.2 (e₀ k)‖ ^ 2) (μt.prod P) := by
      refine (hΦ_sq_prod.const_mul 2).mono' ?_ (ae_prod_fst_mem_Ioo.mono fun q hq ↦ ?_)
      · have hm1 : Measurable (fun u : ℝ ↦
            (if u.toNNReal ≤ r.toNNReal then Real.exp (-ev k * (r - (u.toNNReal : ℝ))) else 0) *
            a_sc u.toNNReal) :=
          (Measurable.ite (continuous_real_toNNReal.measurable measurableSet_Iic)
            (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub
              (NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable))))
            measurable_const).mul
            ((Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub
              (NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable)))).sub
              (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub
                (NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable)))))
        exact (hm1.comp measurable_fst).aestronglyMeasurable.mul hΦ_sq_prod.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖Φ q.1.toNNReal q.2 (e₀ k)‖))]
        have hcoe : (q.1.toNNReal : ℝ) = q.1 := Real.coe_toNNReal q.1 hq.1.le
        have he1 : Real.exp (-(ev k + 0) * ((t : ℝ) - q.1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hev k, hq.2])
        have he2 : Real.exp (-(ev k + lam) * ((t : ℝ) - q.1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hq.2])
        have ha1 : |a_sc q.1.toNNReal| ≤ 2 := by
          dsimp [a_sc]; rw [max_eq_left hq.1.le]
          rw [abs_le]; constructor <;>
            linarith [Real.exp_pos (-(ev k + 0) * ((t : ℝ) - q.1)),
              Real.exp_pos (-(ev k + lam) * ((t : ℝ) - q.1))]
        have hif : |if q.1.toNNReal ≤ r.toNNReal then
            Real.exp (-ev k * (r - (q.1.toNNReal : ℝ))) else 0| ≤ 1 := by
          split_ifs with hsr
          · rw [abs_of_pos (Real.exp_pos _), hcoe]
            have hle_r : q.1 ≤ r := by
              have := NNReal.coe_le_coe.mpr hsr; rwa [hcoe, Real.coe_toNNReal r hr.1.le] at this
            exact Real.exp_le_one_iff.mpr (by nlinarith [hev k])
          · simp
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hif ha1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)) (sq_nonneg _)
    have heq_Ioo : (fun ω ↦ ∫ u in Icc (0 : ℝ) (t : ℝ),
        (if u.toNNReal ≤ r.toNNReal then Real.exp (-ev k * (r - (u.toNNReal : ℝ))) else 0) *
        a_sc u.toNNReal * ‖Φ u.toNNReal ω (e₀ k)‖ ^ 2) =
        fun ω ↦ ∫ u in Ioo (0 : ℝ) (t : ℝ),
          (if u.toNNReal ≤ r.toNNReal then Real.exp (-ev k * (r - (u.toNNReal : ℝ))) else 0) *
          a_sc u.toNNReal * ‖Φ u.toNNReal ω (e₀ k)‖ ^ 2 := by
      ext ω; rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    rw [heq_Ioo, ← integral_prod_symm _ hprod, integral_prod _ hprod]
    have hinner_u : ∀ u ∈ Ioo (0 : ℝ) (t : ℝ),
        ∫ ω, (if u.toNNReal ≤ r.toNNReal then Real.exp (-ev k * (r - (u.toNNReal : ℝ))) else 0) *
          a_sc u.toNNReal * ‖Φ u.toNNReal ω (e₀ k)‖ ^ 2 ∂P =
        (Iic r).indicator (fun u ↦ Real.exp (-ev k * (r - u)) * a_sc u.toNNReal * g u) u := by
      intro u hu
      rw [integral_const_mul]
      have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.1.le
      have hiff : u.toNNReal ≤ r.toNNReal ↔ u ≤ r := by
        rw [← NNReal.coe_le_coe, hcoe, Real.coe_toNNReal r hr.1.le]
      by_cases hur : u ≤ r
      · simp [hiff.mpr hur, hur, hcoe, g]
      · simp [hiff.not.mpr hur, hur]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner_u, setIntegral_indicator measurableSet_Iic]
    have hsub : Ioo 0 (t : ℝ) ∩ Iic r = Ioc 0 r := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hr.2⟩, h2⟩⟩
    rw [hsub, integral_Ioc_eq_integral_Ioo]
  -- Helper: compute ∫ ω, f r₁ ω * f r₂ ω ∂P
  have hcov_ff : ∀ r₁ ∈ Ioo (0 : ℝ) (t : ℝ), ∀ r₂ ∈ Ioo (0 : ℝ) (t : ℝ),
      ∫ ω, f r₁ ω * f r₂ ω ∂P =
        ∫ u in Ioo 0 (min r₁ r₂),
          Real.exp (-ev k * (r₁ - u)) * Real.exp (-ev k * (r₂ - u)) * g u := fun r₁ hr₁ r₂ hr₂ ↦ by
    obtain ⟨Jr₁, hJr₁, hae₁⟩ := hex_Jr r₁ hr₁
    obtain ⟨Jr₂, hJr₂, hae₂⟩ := hex_Jr r₂ hr₂
    have heq_ff : ∫ ω, f r₁ ω * f r₂ ω ∂P = ∫ ω, Jr₁ t ω * Jr₂ t ω ∂P :=
      integral_congr_ae ((hae₁.and hae₂).mono fun ω ⟨h1, h2⟩ ↦ by dsimp [f]; rw [h1, h2])
    rw [heq_ff, IsCylindricalHSWienerIntegral.integral_mul_eq_innerSL hβ b t hJr₁ hJr₂]
    have hprod : Integrable (fun q : ℝ × Ω ↦
        (if q.1.toNNReal ≤ r₁.toNNReal then Real.exp (-ev k * (r₁ - (q.1.toNNReal : ℝ))) else 0) *
        (if q.1.toNNReal ≤ r₂.toNNReal then Real.exp (-ev k * (r₂ - (q.1.toNNReal : ℝ))) else 0) *
        ‖Φ q.1.toNNReal q.2 (e₀ k)‖ ^ 2) (μt.prod P) := by
      refine hΦ_sq_prod.mono' ?_ (ae_prod_fst_mem_Ioo.mono fun q hq ↦ ?_)
      · have hm : ∀ r : ℝ, Measurable (fun u : ℝ ↦
            if u.toNNReal ≤ r.toNNReal then Real.exp (-ev k * (r - (u.toNNReal : ℝ))) else 0) :=
          fun r ↦ Measurable.ite (continuous_real_toNNReal.measurable measurableSet_Iic)
            (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub
              (NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable))))
            measurable_const
        exact (((hm r₁).mul (hm r₂)).comp measurable_fst).aestronglyMeasurable.mul
          hΦ_sq_prod.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by split_ifs <;> positivity)
          (by split_ifs <;> positivity)) (sq_nonneg _))]
        have hcoe : (q.1.toNNReal : ℝ) = q.1 := Real.coe_toNNReal q.1 hq.1.le
        have hif : ∀ r, 0 < r → (if q.1.toNNReal ≤ r.toNNReal then
            Real.exp (-ev k * (r - (q.1.toNNReal : ℝ))) else 0) ≤ 1 := fun r hr0 ↦ by
          split_ifs with hsr
          · rw [hcoe]; have hle_r : q.1 ≤ r := by
              have := NNReal.coe_le_coe.mpr hsr; rwa [hcoe, Real.coe_toNNReal r hr0.le] at this
            exact Real.exp_le_one_iff.mpr (by nlinarith [hev k])
          · norm_num
        have hmul1 : (if q.1.toNNReal ≤ r₁.toNNReal then
            Real.exp (-ev k * (r₁ - (q.1.toNNReal : ℝ))) else 0) *
            (if q.1.toNNReal ≤ r₂.toNNReal then
              Real.exp (-ev k * (r₂ - (q.1.toNNReal : ℝ))) else 0) ≤ 1 :=
          (mul_le_of_le_one_left (by split_ifs <;> positivity) (hif r₁ hr₁.1)).trans
            (hif r₂ hr₂.1)
        exact mul_le_of_le_one_left (sq_nonneg _) hmul1
    have heq_Ioo : (fun ω ↦ ∫ u in Icc (0 : ℝ) (t : ℝ),
        (if u.toNNReal ≤ r₁.toNNReal then Real.exp (-ev k * (r₁ - (u.toNNReal : ℝ))) else 0) *
        (if u.toNNReal ≤ r₂.toNNReal then Real.exp (-ev k * (r₂ - (u.toNNReal : ℝ))) else 0) *
        ‖Φ u.toNNReal ω (e₀ k)‖ ^ 2) =
        fun ω ↦ ∫ u in Ioo (0 : ℝ) (t : ℝ),
          (if u.toNNReal ≤ r₁.toNNReal then Real.exp (-ev k * (r₁ - (u.toNNReal : ℝ))) else 0) *
          (if u.toNNReal ≤ r₂.toNNReal then Real.exp (-ev k * (r₂ - (u.toNNReal : ℝ))) else 0) *
          ‖Φ u.toNNReal ω (e₀ k)‖ ^ 2 := by
      ext ω; rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    rw [heq_Ioo, ← integral_prod_symm _ hprod, integral_prod _ hprod]
    have hinner_u : ∀ u ∈ Ioo (0 : ℝ) (t : ℝ),
        ∫ ω, (if u.toNNReal ≤ r₁.toNNReal then Real.exp (-ev k * (r₁ - (u.toNNReal : ℝ))) else 0) *
          (if u.toNNReal ≤ r₂.toNNReal then Real.exp (-ev k * (r₂ - (u.toNNReal : ℝ))) else 0) *
          ‖Φ u.toNNReal ω (e₀ k)‖ ^ 2 ∂P =
        (Iic (min r₁ r₂)).indicator
          (fun u ↦ Real.exp (-ev k * (r₁ - u)) * Real.exp (-ev k * (r₂ - u)) * g u) u := by
      intro u hu
      rw [integral_const_mul]
      have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.1.le
      have hiff1 : u.toNNReal ≤ r₁.toNNReal ↔ u ≤ r₁ := by
        rw [← NNReal.coe_le_coe, hcoe, Real.coe_toNNReal r₁ hr₁.1.le]
      have hiff2 : u.toNNReal ≤ r₂.toNNReal ↔ u ≤ r₂ := by
        rw [← NNReal.coe_le_coe, hcoe, Real.coe_toNNReal r₂ hr₂.1.le]
      by_cases h1 : u ≤ r₁ <;> by_cases h2 : u ≤ r₂
      · simp [hiff1.mpr h1, hiff2.mpr h2, le_min h1 h2, hcoe, g]
      · simp [hiff1.mpr h1, hiff2.not.mpr h2,
          show ¬ u ≤ min r₁ r₂ from fun h ↦ h2 (h.trans (min_le_right _ _))]
      · simp [hiff1.not.mpr h1,
          show ¬ u ≤ min r₁ r₂ from fun h ↦ h1 (h.trans (min_le_left _ _))]
      · simp [hiff1.not.mpr h1,
          show ¬ u ≤ min r₁ r₂ from fun h ↦ h1 (h.trans (min_le_left _ _))]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner_u, setIntegral_indicator measurableSet_Iic]
    have hsub : Ioo 0 (t : ℝ) ∩ Iic (min r₁ r₂) = Ioc 0 (min r₁ r₂) := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt (min_lt_iff.mpr (Or.inl hr₁.2))⟩, h2⟩⟩
    rw [hsub, integral_Ioc_eq_integral_Ioo]
  -- Term 2: ∫ ω, B ω * A ω ∂P = E
  have hBA_eq : ∫ ω, B ω * A ω ∂P = E := by
    have hA_sm : AEStronglyMeasurable A P :=
      (((hJ₀_t.2.2.2.2.1.1 t le_rfl).sub (hJ_lam.2.2.2.2.1.1 t le_rfl)).mono (ℱ.le t))
        |>.aestronglyMeasurable
    have hprod_BA : Integrable (fun q : ℝ × Ω ↦ w q.1 * f q.1 q.2 * A q.2) (μt.prod P) := by
      have hdom : Integrable (fun q : ℝ × Ω ↦ (f q.1 q.2 ^ 2 + A q.2 ^ 2) / 2) (μt.prod P) :=
        (hf_sq_prod.add (hA_sq_int.comp_snd μt)).div_const 2
      refine hdom.mono' (((hw_meas.comp measurable_fst).aestronglyMeasurable.mul
          hf_prod_sm).mul (hA_sm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
        (ae_prod_fst_mem_Ioo.mono fun q hq ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hw1 : w q.1 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hq.2])
      have h1 : w q.1 * |f q.1 q.2| * |A q.2| ≤ |f q.1 q.2| * |A q.2| :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hw1) (abs_nonneg _)
      exact h1.trans (by
        nlinarith [sq_nonneg (|f q.1 q.2| - |A q.2|), sq_abs (f q.1 q.2), sq_abs (A q.2)])
    have hswap : ∫ ω, B ω * A ω ∂P = lam * ∫ r in Ioo 0 (t : ℝ), w r * ∫ ω, f r ω * A ω ∂P := by
      dsimp [B]; simp_rw [mul_assoc, integral_const_mul]; congr 1
      have hpull : ∀ ω, (∫ r in Ioo 0 (t : ℝ), w r * f r ω) * A ω =
          ∫ r in Ioo 0 (t : ℝ), w r * f r ω * A ω := fun ω ↦ (integral_mul_const _ _).symm
      simp_rw [hpull]
      rw [← integral_prod_symm _ hprod_BA, integral_prod _ hprod_BA]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      simp_rw [mul_assoc, integral_const_mul]
    rw [hswap]
    have hinner : ∫ r in Ioo 0 (t : ℝ), w r * ∫ ω, f r ω * A ω ∂P =
        ∫ r in Ioo 0 (t : ℝ),
          w r * ∫ u in Ioo 0 r, Real.exp (-ev k * (r - u)) * a_sc u.toNNReal * g u :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [hcov_fA r hr]
    rw [hinner]
    let F2 : ℝ × ℝ → ℝ := fun q ↦
      if q.2 < q.1 then w q.1 * Real.exp (-ev k * (q.1 - q.2)) * a_sc q.2.toNNReal * g q.2 else 0
    have hF2_int : Integrable F2 (μt.prod μt) := by
      have hdom : Integrable (fun q : ℝ × ℝ ↦ 2 * ‖g q.2‖) (μt.prod μt) :=
        (hg_int.norm.const_mul 2).comp_snd μt
      refine hdom.mono' ?_ (ae_prod_fst_mem_Ioo.and (QuasiMeasurePreserving.ae
        Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Ioo)) |>.mono
        fun q ⟨hq1, hq2⟩ ↦ ?_)
      · have hset : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
          measurableSet_lt measurable_snd measurable_fst
        have hm_a : Measurable (fun u : ℝ ↦ a_sc u.toNNReal) :=
          (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub
            (NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable)))).sub
            (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub
              (NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable))))
        have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
            w q.1 * Real.exp (-ev k * (q.1 - q.2)) * a_sc q.2.toNNReal) (μt.prod μt) :=
          (((hw_cont.comp continuous_fst).mul
            (Real.continuous_exp.comp (continuous_const.mul
              (continuous_fst.sub continuous_snd)))).aestronglyMeasurable).mul
            (hm_a.comp measurable_snd).aestronglyMeasurable
        have hind : F2 = ({q : ℝ × ℝ | q.2 < q.1}).indicator (fun q ↦
            w q.1 * Real.exp (-ev k * (q.1 - q.2)) * a_sc q.2.toNNReal * g q.2) := by
          ext q; dsimp [F2]; by_cases h : q.2 < q.1 <;> simp [h]
        rw [hind]
        exact (h1.mul (hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).indicator hset
      · dsimp [F2]; split_ifs with hlt
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          have hw1 : w q.1 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hq1.2])
          have he1 : Real.exp (-ev k * (q.1 - q.2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlt])
          have ha1 : |a_sc q.2.toNNReal| ≤ 2 := by
            dsimp [a_sc]; rw [max_eq_left hq2.1.le]
            have e1 : Real.exp (-(ev k + 0) * ((t : ℝ) - q.2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hev k, hq2.2])
            have e2 : Real.exp (-(ev k + lam) * ((t : ℝ) - q.2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hq2.2])
            rw [abs_le]; constructor <;>
              linarith [Real.exp_pos (-(ev k + 0) * ((t : ℝ) - q.2)),
                Real.exp_pos (-(ev k + lam) * ((t : ℝ) - q.2))]
          have hwe1 : w q.1 * Real.exp (-ev k * (q.1 - q.2)) ≤ 1 :=
            (mul_le_of_le_one_left (Real.exp_pos _).le hw1).trans he1
          have hprod_le : w q.1 * Real.exp (-ev k * (q.1 - q.2)) * |a_sc q.2.toNNReal| ≤ 2 :=
            (mul_le_of_le_one_left (abs_nonneg _) hwe1).trans ha1
          exact mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
        · rw [abs_zero]; exact mul_nonneg zero_le_two (abs_nonneg _)
    have hrewrite : ∫ r in Ioo 0 (t : ℝ), w r *
        (∫ u in Ioo 0 r, Real.exp (-ev k * (r - u)) * a_sc u.toNNReal * g u) =
        ∫ r in Ioo 0 (t : ℝ), (∫ u in Ioo 0 (t : ℝ), F2 (r, u)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [← integral_const_mul]
      have hind : (fun u ↦ F2 (r, u)) =
          (Iio r).indicator
            (fun u ↦ w r * (Real.exp (-ev k * (r - u)) * a_sc u.toNNReal * g u)) := by
        ext u; dsimp [F2]; by_cases h : u < r <;> simp [h, mul_assoc]
      have hsub : Ioo 0 (t : ℝ) ∩ Iio r = Ioo 0 r := by
        ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hr.2⟩, h2⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Iio, hsub]
    rw [hrewrite, ← integral_prod _ hF2_int, integral_prod_symm _ hF2_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hind : (fun r ↦ F2 (r, u)) =
        (Ioi u).indicator (fun r ↦ (w r * Real.exp (-ev k * (r - u))) *
          (a_sc u.toNNReal * g u)) := by
      ext r; dsimp [F2]; by_cases h : u < r <;> simp [h, mul_assoc]
    have hsub : Ioo 0 (t : ℝ) ∩ Ioi u = Ioo u (t : ℝ) := by
      ext r; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hu.1.trans h1, h2⟩, h1⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Ioi, hsub, integral_mul_const, ← mul_assoc,
      exp_damping_kernel_integral hu.2.le]
    have ha_eq : Real.exp (-ev k * ((t : ℝ) - u)) - Real.exp (-(ev k + lam) * ((t : ℝ) - u)) =
        a_sc u.toNNReal := by
      dsimp [a_sc]; rw [max_eq_left hu.1.le, add_zero]
    rw [ha_eq]; ring
  -- Term 3: ∫ ω, B ω ^ 2 ∂P = E
  have hBB_eq : ∫ ω, B ω ^ 2 ∂P = E := by
    let G : (ℝ × ℝ) × Ω → ℝ := fun q ↦ (w q.1.1 * f q.1.1 q.2) * (w q.1.2 * f q.1.2 q.2)
    have hmp_assoc : MeasurePreserving (fun q : (ℝ × ℝ) × Ω ↦ (q.1.1, (q.1.2, q.2)))
        ((μt.prod μt).prod P) (μt.prod (μt.prod P)) := measurePreserving_prodAssoc μt μt P
    have hqmp2 : QuasiMeasurePreserving (fun q : (ℝ × ℝ) × Ω ↦ (q.1.2, q.2))
        ((μt.prod μt).prod P) (μt.prod P) :=
      Measure.quasiMeasurePreserving_snd.comp hmp_assoc.quasiMeasurePreserving
    have hmp_swap1 : MeasurePreserving (fun q : (ℝ × ℝ) × Ω ↦ ((q.1.2, q.1.1), q.2))
        ((μt.prod μt).prod P) ((μt.prod μt).prod P) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id P)
    have hqmp1 : QuasiMeasurePreserving (fun q : (ℝ × ℝ) × Ω ↦ (q.1.1, q.2))
        ((μt.prod μt).prod P) (μt.prod P) := hqmp2.comp hmp_swap1.quasiMeasurePreserving
    have hG_sm : AEStronglyMeasurable G ((μt.prod μt).prod P) :=
      (((hw_meas.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable.mul
        (hf_prod_sm.comp_quasiMeasurePreserving hqmp1)).mul
        ((hw_meas.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable.mul
        (hf_prod_sm.comp_quasiMeasurePreserving hqmp2)))
    have hae_r12 : ∀ᵐ r : ℝ × ℝ ∂(μt.prod μt), r.1 ∈ Ioo 0 (t : ℝ) ∧ r.2 ∈ Ioo 0 (t : ℝ) :=
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)).and
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_restrict_mem measurableSet_Ioo))
    have hG_slice : ∀ r : ℝ × ℝ, r.1 ∈ Ioo 0 (t : ℝ) → r.2 ∈ Ioo 0 (t : ℝ) →
        Integrable (fun ω ↦ G (r, ω)) P ∧
        ∫ ω, ‖G (r, ω)‖ ∂P ≤ ∫ u in Ioo 0 (t : ℝ), g u := fun r hr1 hr2 ↦ by
      have hdom : Integrable (fun ω ↦ (f r.1 ω ^ 2 + f r.2 ω ^ 2) / 2) P :=
        ((hf_sq_bound r.1 hr1).1.add (hf_sq_bound r.2 hr2).1).div_const 2
      have hsm_r : AEStronglyMeasurable (fun ω ↦ G (r, ω)) P :=
        (((((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable
          ((hI₀_ad r.1.toNNReal).mono (ℱ.le _)).aestronglyMeasurable).congr
          (Eventually.of_forall fun _ ↦ real_inner_comm _ _)).const_mul (w r.1)).mul
        ((((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable
          ((hI₀_ad r.2.toNNReal).mono (ℱ.le _)).aestronglyMeasurable).congr
          (Eventually.of_forall fun _ ↦ real_inner_comm _ _)).const_mul (w r.2)))
      have hpt : ∀ ω, ‖G (r, ω)‖ ≤ (f r.1 ω ^ 2 + f r.2 ω ^ 2) / 2 := fun ω ↦ by
        dsimp [G]; rw [abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have hw1 : w r.1 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hr1.2])
        have hw2 : w r.2 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hr2.2])
        have h1 : w r.1 * |f r.1 ω| * (w r.2 * |f r.2 ω|) ≤ |f r.1 ω| * |f r.2 ω| :=
          mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hw1)
            (mul_le_of_le_one_left (abs_nonneg _) hw2)
            (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg _)
        exact h1.trans (by
          nlinarith [sq_nonneg (|f r.1 ω| - |f r.2 ω|), sq_abs (f r.1 ω), sq_abs (f r.2 ω)])
      have hint_r : Integrable (fun ω ↦ G (r, ω)) P :=
        hdom.mono' hsm_r (Eventually.of_forall hpt)
      refine ⟨hint_r, (integral_mono hint_r.norm hdom hpt).trans ?_⟩
      rw [integral_div, integral_add (hf_sq_bound r.1 hr1).1 (hf_sq_bound r.2 hr2).1]
      linarith [(hf_sq_bound r.1 hr1).2, (hf_sq_bound r.2 hr2).2]
    have hG_int : Integrable G ((μt.prod μt).prod P) := by
      rw [integrable_prod_iff hG_sm]
      refine ⟨hae_r12.mono fun r ⟨h1, h2⟩ ↦ (hG_slice r h1 h2).1, ?_⟩
      refine (integrable_const (∫ u in Ioo 0 (t : ℝ), g u)).mono'
        (hG_sm.norm.integral_prod_right') (hae_r12.mono fun r ⟨h1, h2⟩ ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (hG_slice r h1 h2).2
    have hB_sq_rewrite : ∫ ω, B ω ^ 2 ∂P =
        lam ^ 2 * ∫ ω, (∫ r : ℝ × ℝ, G (r, ω) ∂(μt.prod μt)) ∂P := by
      dsimp [B]; simp_rw [mul_pow, integral_const_mul]; congr 1
      refine integral_congr_ae
        (((integrable_prod_iff' hf_sq_prod.aestronglyMeasurable).mp hf_sq_prod).1.mono
          fun ω hω ↦ ?_)
      have hwf_i : Integrable (fun r ↦ w r * f r ω) μt :=
        ((integrableOn_const (C := (1 : ℝ)) (by simp)).add hω).mono'
          (hw_cont.aestronglyMeasurable.mul
            (((innerSL ℝ (b k)).continuous.comp ((hI₀_ct ω).comp
              continuous_real_toNNReal)).aestronglyMeasurable.congr
              (Eventually.of_forall fun _ ↦ real_inner_comm _ _)))
          ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Pi.add_apply]
            have hw1 : w r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hr.2])
            exact (mul_le_of_le_one_left (abs_nonneg _) hw1).trans
              (by nlinarith [sq_nonneg (|f r ω| - 1), sq_abs (f r ω)]))
      have hprod_ω : Integrable (fun r : ℝ × ℝ ↦ G (r, ω)) (μt.prod μt) :=
        hwf_i.mul_prod hwf_i
      dsimp only
      rw [integral_prod _ hprod_ω]
      simp_rw [G, integral_const_mul, integral_mul_const, sq]
      rfl
    rw [hB_sq_rewrite, ← integral_prod_symm _ hG_int, integral_prod _ hG_int]
    let H3 : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      if q.2 < q.1.1 ∧ q.2 < q.1.2 then
        (w q.1.1 * Real.exp (-ev k * (q.1.1 - q.2))) *
          (w q.1.2 * Real.exp (-ev k * (q.1.2 - q.2))) * g q.2
      else 0
    have hH3_int : Integrable H3 ((μt.prod μt).prod μt) := by
      have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ ‖g q.2‖) ((μt.prod μt).prod μt) :=
        hg_int.norm.comp_snd (μt.prod μt)
      have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 < q.1.1 ∧ q.2 < q.1.2} :=
        (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)).inter
          (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
      have h1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦
          (w q.1.1 * Real.exp (-ev k * (q.1.1 - q.2))) *
            (w q.1.2 * Real.exp (-ev k * (q.1.2 - q.2)))) ((μt.prod μt).prod μt) := by
        fun_prop
      have hind_H3 : H3 = ({q : (ℝ × ℝ) × ℝ | q.2 < q.1.1 ∧ q.2 < q.1.2}).indicator (fun q ↦
          (w q.1.1 * Real.exp (-ev k * (q.1.1 - q.2))) *
            (w q.1.2 * Real.exp (-ev k * (q.1.2 - q.2))) * g q.2) := by
        ext q; dsimp [H3]; by_cases h : q.2 < q.1.1 ∧ q.2 < q.1.2 <;> simp [h]
      have hH3_sm : AEStronglyMeasurable H3 ((μt.prod μt).prod μt) := by
        rw [hind_H3]
        exact (h1.mul (hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).indicator hset
      refine hdom.mono' hH3_sm ((QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        hae_r12).mono fun q ⟨hq1, hq2⟩ ↦ ?_)
      dsimp [H3]; split_ifs with hlt
      · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have hw1 : w q.1.1 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hq1.2])
        have hw2 : w q.1.2 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hq2.2])
        have he1 : Real.exp (-ev k * (q.1.1 - q.2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlt.1])
        have he2 : Real.exp (-ev k * (q.1.2 - q.2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlt.2])
        have h1_le : w q.1.1 * Real.exp (-ev k * (q.1.1 - q.2)) ≤ 1 :=
          (mul_le_of_le_one_left (Real.exp_pos _).le hw1).trans he1
        have h2_le : w q.1.2 * Real.exp (-ev k * (q.1.2 - q.2)) ≤ 1 :=
          (mul_le_of_le_one_left (Real.exp_pos _).le hw2).trans he2
        have hle1 : (w q.1.1 * Real.exp (-ev k * (q.1.1 - q.2))) *
            (w q.1.2 * Real.exp (-ev k * (q.1.2 - q.2))) ≤ 1 :=
          (mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) h1_le).trans
            h2_le
        exact mul_le_of_le_one_left (abs_nonneg _) hle1
      · rw [abs_zero]; exact abs_nonneg _
    have hinner_r : ∀ᵐ r : ℝ × ℝ ∂(μt.prod μt),
        ∫ ω, G (r, ω) ∂P = ∫ u in Ioo 0 (t : ℝ), H3 (r, u) :=
      hae_r12.mono fun r ⟨hr1, hr2⟩ ↦ by
        have hpull : (fun ω ↦ G (r, ω)) = fun ω ↦ (w r.1 * w r.2) * (f r.1 ω * f r.2 ω) := by
          ext ω; dsimp [G]; ring
        rw [hpull, integral_const_mul, hcov_ff r.1 hr1 r.2 hr2, ← integral_const_mul]
        have hind : (fun u ↦ H3 (r, u)) = (Iio (min r.1 r.2)).indicator (fun u ↦
            (w r.1 * w r.2) *
              (Real.exp (-ev k * (r.1 - u)) * Real.exp (-ev k * (r.2 - u)) * g u)) := by
          ext u; dsimp [H3]; by_cases h : u < min r.1 r.2
          · rw [lt_min_iff] at h; simp [h.1, h.2, lt_min_iff.mpr h]; ring
          · have h' : ¬ (u < r.1 ∧ u < r.2) := fun hc ↦ h (lt_min_iff.mpr hc)
            simp [h, h']
        have hsub : Ioo 0 (t : ℝ) ∩ Iio (min r.1 r.2) = Ioo 0 (min r.1 r.2) := by
          ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (min_lt_iff.mpr (Or.inl hr1.2))⟩, h2⟩⟩
        rw [hind, setIntegral_indicator measurableSet_Iio, hsub]
    rw [integral_congr_ae hinner_r, ← integral_prod _ hH3_int, integral_prod_symm _ hH3_int,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    let φu : ℝ → ℝ := (Ioi u).indicator (fun r ↦ w r * Real.exp (-ev k * (r - u)))
    have hφu_int : Integrable φu μt := by
      have hcont : ContinuousOn (fun r ↦ w r * Real.exp (-ev k * (r - u))) (Icc 0 (t : ℝ)) := by
        fun_prop
      exact (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator measurableSet_Ioi
    have hH3_u : (fun r : ℝ × ℝ ↦ H3 (r, u)) = fun r ↦ (φu r.1 * φu r.2) * g u := by
      ext ⟨r₁, r₂⟩; dsimp [H3, φu]
      by_cases h1 : u < r₁ <;> by_cases h2 : u < r₂ <;> simp [h1, h2]
    rw [hH3_u, integral_mul_const, integral_prod _ (hφu_int.mul_prod hφu_int)]
    simp_rw [integral_const_mul, integral_mul_const]
    have hsub : Ioo 0 (t : ℝ) ∩ Ioi u = Ioo u (t : ℝ) := by
      ext r; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hu.1.trans h1, h2⟩, h1⟩⟩
    have hφ_eval : ∫ r in Ioo 0 (t : ℝ), φu r =
        ∫ r in Ioo u (t : ℝ), w r * Real.exp (-ev k * (r - u)) := by
      dsimp [φu]; rw [setIntegral_indicator measurableSet_Ioi, hsub]
    rw [hφ_eval]
    have hfac : lam ^ 2 * ((∫ r in Ioo u (t : ℝ), w r * Real.exp (-ev k * (r - u))) *
          (∫ r in Ioo u (t : ℝ), w r * Real.exp (-ev k * (r - u))) * g u) =
        (lam * ∫ r in Ioo u (t : ℝ), w r * Real.exp (-ev k * (r - u))) ^ 2 * g u := by ring
    rw [hfac, exp_damping_kernel_integral hu.2.le]
    have ha_eq : Real.exp (-ev k * ((t : ℝ) - u)) - Real.exp (-(ev k + lam) * ((t : ℝ) - u)) =
        a_sc u.toNNReal := by
      dsimp [a_sc]; rw [max_eq_left hu.1.le, add_zero]
    rw [ha_eq]
  -- Conclude E[(B - A)^2] = 0
  have hBA_int : Integrable (fun ω ↦ B ω * A ω) P := by
    have hA_sm : AEStronglyMeasurable A P :=
      (((hJ₀_t.2.2.2.2.1.1 t le_rfl).sub (hJ_lam.2.2.2.2.1.1 t le_rfl)).mono (ℱ.le t))
        |>.aestronglyMeasurable
    have hB_sm : AEStronglyMeasurable B P :=
      ((((hw_meas.comp measurable_fst).aestronglyMeasurable.mul hf_prod_sm)
        |>.comp_measurePreserving Measure.measurePreserving_swap)
        |>.integral_prod_right').const_mul lam
    refine ((hB_sq_int.add hA_sq_int).div_const 2).mono' (hB_sm.mul hA_sm)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith [sq_nonneg (|B ω| - |A ω|), sq_abs (B ω), sq_abs (A ω)]
  have hdiff_sq : ∫ ω, (B ω - A ω) ^ 2 ∂P = 0 := by
    have hexpand : (fun ω ↦ (B ω - A ω) ^ 2) = fun ω ↦ B ω ^ 2 - 2 * (B ω * A ω) + A ω ^ 2 := by
      ext ω; ring
    have hsub_int : Integrable (fun ω ↦ B ω ^ 2 - 2 * (B ω * A ω)) P :=
      hB_sq_int.sub (hBA_int.const_mul 2)
    rw [hexpand, integral_add hsub_int hA_sq_int,
      integral_sub hB_sq_int (hBA_int.const_mul 2), integral_const_mul,
      hBB_eq, hBA_eq, hA_sq_eq]; ring
  have hBA_ae : (fun ω ↦ (B ω - A ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((hB_sq_int.sub (hBA_int.const_mul 2)).add hA_sq_int).congr
        (Eventually.of_forall fun ω ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring))).mp
      hdiff_sq
  filter_upwards [hae_t, hBA_ae] with ω hωt hω0
  have hBeqA : B ω = A ω := sub_eq_zero.mp (sq_eq_zero_iff.mp hω0)
  rw [hinner_damped ω, hωt, hBeqA]; dsimp [A]; ring

/-- **Damped mild stochastic convolution from undamped convolution**: if `I₀` is a mild stochastic
convolution at damping `0` for `Φ`, then `dampedMildConv b ev hev lam I₀` is a mild stochastic
convolution at damping `lam ≥ 0` for `Φ`. -/
theorem damped_mildStochasticConv_of_zero {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {hev : ∀ k, 0 ≤ ev k}
    {lam : ℝ} (hlam : 0 ≤ lam) {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {I₀ : ℝ≥0 → Ω → H}
    (hI₀ : IsMildStochasticConv ℱ P β b ev e₀ 0 Φ I₀) :
    IsMildStochasticConv ℱ P β b ev e₀ lam Φ (dampedMildConv b ev hev lam I₀) := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  rcases isMildStochasticConv_iff.mp hI₀ with ⟨hI₀_ad, hI₀_ct, hI₀_0, hI₀_coord⟩
  rw [isMildStochasticConv_iff]
  refine ⟨fun t ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, fun t k ↦ ?_⟩
  · -- Adaptedness at time t
    refine (hI₀_ad t).sub (StronglyMeasurable.const_smul ?_ lam)
    have hI_prog : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun q : Iic t × Ω ↦ I₀ q.1.1 q.2) :=
      isStronglyProgressiveOn_of_continuousOn (fun s _ ↦ hI₀_ad s)
        (fun ω ↦ (hI₀_ct ω).continuousOn) t le_rfl
    let mRΩ : MeasurableSpace (ℝ × Ω) := (inferInstance : MeasurableSpace ℝ).prod (ℱ t)
    have hmin_fst : @Measurable (ℝ × Ω) (Iic t) mRΩ Subtype.instMeasurableSpace
        (fun q ↦ ⟨min q.1.toNNReal t, min_le_right _ _⟩) :=
      ((continuous_real_toNNReal.min continuous_const).measurable.comp
        (@measurable_fst ℝ Ω inferInstance (ℱ t))).subtype_mk
    have hmin_meas : @Measurable (ℝ × Ω) (Iic t × Ω) mRΩ
        (Subtype.instMeasurableSpace.prod (ℱ t))
        (fun q ↦ (⟨min q.1.toNNReal t, min_le_right _ _⟩, q.2)) :=
      @Measurable.prodMk (ℝ × Ω) mRΩ (Iic t) Ω Subtype.instMeasurableSpace (ℱ t) _ _
        hmin_fst (@measurable_snd ℝ Ω inferInstance (ℱ t))
    have hI_sm : StronglyMeasurable[mRΩ] (fun q : ℝ × Ω ↦ I₀ (min q.1.toNNReal t) q.2) :=
      hI_prog.comp_measurable hmin_meas
    have hker_sm : StronglyMeasurable[mRΩ] (fun q : ℝ × Ω ↦
        Real.exp (-lam * ((t : ℝ) - q.1)) •
          b.spectralSemigroupOp ev hev ((t : ℝ) - q.1) (I₀ (min q.1.toNNReal t) q.2)) := by
      have ht_sub : StronglyMeasurable[mRΩ] (fun q : ℝ × Ω ↦ (t : ℝ) - q.1) :=
        ((continuous_const.sub continuous_id).measurable.comp
          (@measurable_fst ℝ Ω inferInstance (ℱ t))).stronglyMeasurable
      have hexp : StronglyMeasurable[mRΩ] (fun q : ℝ × Ω ↦ Real.exp (-lam * ((t : ℝ) - q.1))) :=
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).comp_stronglyMeasurable ht_sub
      exact hexp.smul ((continuous_spectralSemigroupOp_joint b ev hev).comp_stronglyMeasurable
        (ht_sub.prodMk hI_sm))
    have hint_sm : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Ioo (0 : ℝ) (t : ℝ),
        Real.exp (-lam * ((t : ℝ) - s)) •
          b.spectralSemigroupOp ev hev ((t : ℝ) - s) (I₀ (min s.toNNReal t) ω)) := by
      let _ : MeasurableSpace Ω := ℱ t
      exact hker_sm.integral_prod_left' (μ := volume.restrict (Ioo (0 : ℝ) (t : ℝ)))
    have heq_fac : (fun ω ↦ factorizationOp b ev hev 1 lam (fun s ↦ I₀ s.toNNReal ω) (t : ℝ)) =
        fun ω ↦ ∫ s in Ioo (0 : ℝ) (t : ℝ), Real.exp (-lam * ((t : ℝ) - s)) •
          b.spectralSemigroupOp ev hev ((t : ℝ) - s) (I₀ (min s.toNNReal t) ω) := by
      ext ω; rw [factorizationOp_apply]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
      simp [min_eq_left hst]
    rw [heq_fac]; exact hint_sm
  · -- Continuity of t ↦ dampedMildConv b ev hev lam I₀ t ω
    refine (hI₀_ct ω).sub (Continuous.const_smul ?_ lam)
    rw [continuous_iff_continuousAt]
    intro t₀
    let T : ℝ := (t₀ : ℝ) + 1
    have hT_pos : 0 < T := by dsimp [T]; positivity
    let f_ω : ℝ → H := fun s ↦ I₀ s.toNNReal ω
    have hf_cont : Continuous f_ω := (hI₀_ct ω).comp continuous_real_toNNReal
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hf_cont.continuousOn
    have hR_nn : 0 ≤ R := (norm_nonneg (f_ω 0)).trans (hR 0 ⟨le_rfl, hT_pos.le⟩)
    let K : ℝ → ℝ → H := fun r s ↦
      if s < r then Real.exp (-lam * (r - s)) • b.spectralSemigroupOp ev hev (r - s) (f_ω s)
      else 0
    have hfac_eq : ∀ r ∈ Icc (0 : ℝ) T,
        factorizationOp b ev hev 1 lam f_ω r = ∫ s in Ioo 0 T, K r s := fun r hr ↦ by
      rw [factorizationOp_apply]
      have hind : (fun s ↦ K r s) = (Iio r).indicator (fun s ↦
          (r - s) ^ ((1 : ℝ) - 1) • Real.exp (-lam * (r - s)) •
            b.spectralSemigroupOp ev hev (r - s) (f_ω s)) := by
        ext s; dsimp [K]; by_cases h : s < r <;> simp [h]
      have hsub : Ioo 0 T ∩ Iio r = Ioo 0 r := by
        ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_le hr.2⟩, h2⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Iio, hsub]
    have hcont_r : ContinuousAt (fun r : ℝ ↦ ∫ s in Ioo 0 T, K r s) (t₀ : ℝ) := by
      refine continuousAt_of_dominated (bound := fun _ ↦ R) ?_ ?_
        (integrableOn_const (C := R) (by simp)) ?_
      · exact Eventually.of_forall fun r ↦ by
          have hcont_k : Continuous (fun s : ℝ ↦
              Real.exp (-lam * (r - s)) • b.spectralSemigroupOp ev hev (r - s) (f_ω s)) :=
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).smul
              ((continuous_spectralSemigroupOp_joint b ev hev).comp
                ((continuous_const.sub continuous_id).prodMk hf_cont))
          have hind : K r = (Iio r).indicator (fun s ↦
              Real.exp (-lam * (r - s)) • b.spectralSemigroupOp ev hev (r - s) (f_ω s)) := by
            ext s; dsimp [K]; by_cases h : s < r <;> simp [h]
          rw [hind]
          exact hcont_k.aestronglyMeasurable.indicator measurableSet_Iio
      · exact Eventually.of_forall fun r ↦ (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          dsimp [K]; split_ifs with hsr
          · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have he1 : Real.exp (-lam * (r - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hlam, hsr])
            exact (mul_le_of_le_one_left (norm_nonneg _) he1).trans
              (((b.spectralSemigroupOp ev hev (r - s)).le_opNorm (f_ω s)).trans
                ((mul_le_of_le_one_left (norm_nonneg _)
                  (b.norm_spectralSemigroupOp_le_one ev hev _)).trans
                  (hR s ⟨hs.1.le, hs.2.le⟩)))
          · rw [norm_zero]; exact hR_nn
      · have hne : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), s ≠ (t₀ : ℝ) := by
          rw [ae_iff]; exact measure_mono_null (fun s hs ↦ by simpa using hs) (measure_singleton _)
        refine hne.mono fun s hs ↦ ?_
        rcases lt_or_gt_of_ne hs with hlt | hgt
        · have hev_eq : (fun r ↦ K r s) =ᶠ[𝓝 (t₀ : ℝ)]
              fun r ↦ Real.exp (-lam * (r - s)) • b.spectralSemigroupOp ev hev (r - s) (f_ω s) :=
            Filter.mem_of_superset (isOpen_Ioi.mem_nhds hlt) fun r (hr : s < r) ↦ by
              dsimp [K]; simp [hr]
          exact (((Real.continuous_exp.comp (continuous_const.mul
            (continuous_id.sub continuous_const))).smul
            ((continuous_spectralSemigroupOp_joint b ev hev).comp
              ((continuous_id.sub continuous_const).prodMk continuous_const))).continuousAt).congr
            hev_eq.symm
        · have hev_eq : (fun r ↦ K r s) =ᶠ[𝓝 (t₀ : ℝ)] fun _ ↦ (0 : H) :=
            Filter.mem_of_superset (isOpen_Iio.mem_nhds hgt) fun r (hr : r < s) ↦ by
              dsimp [K]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h.trans hr) (lt_irrefl _)
          exact continuousAt_const.congr hev_eq.symm
    have hev_nn : (fun t : ℝ≥0 ↦ factorizationOp b ev hev 1 lam f_ω (t : ℝ)) =ᶠ[𝓝 t₀]
        fun t : ℝ≥0 ↦ ∫ s in Ioo 0 T, K (t : ℝ) s := by
      have hopen : {t : ℝ≥0 | (t : ℝ) < T} ∈ 𝓝 t₀ :=
        (isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds (by dsimp [T]; linarith)
      exact Filter.mem_of_superset hopen fun t ht ↦ hfac_eq (t : ℝ) ⟨t.coe_nonneg, ht.le⟩
    exact (hcont_r.comp NNReal.continuous_coe.continuousAt).congr hev_nn.symm
  · -- Zero at t = 0
    dsimp [dampedMildConv]
    rw [hI₀_0 ω, factorizationOp_zero, smul_zero, sub_zero]
  · -- Coordinate Wiener integral characterization at (t, k)
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · obtain ⟨J₀, hJ₀, hae₀⟩ := hI₀_coord 0 k
      refine ⟨J₀, hJ₀.congr_integrand fun s hs ω ↦ ?_, ?_⟩
      · have hs0 : s = 0 := le_antisymm hs (zero_le : (0 : ℝ≥0) ≤ s)
        simp [hs0]
      · refine hae₀.mono fun ω hω ↦ ?_
        dsimp [dampedMildConv]
        rw [factorizationOp_zero, smul_zero, sub_zero, hω]
    · exact dampedMildConv_coord_wienerIntegral hβ hlam hI₀ (NNReal.coe_pos.mpr ht_pos) k

end DampedStochasticConv

end PaperLib.ProbabilityTheory
