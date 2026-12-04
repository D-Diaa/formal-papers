module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricBalakrishnan

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Forward Parabolic Balakrishnan Carleson Bound (`α ∈ (-1, 1)`)

This module proves the interior parabolic cylinder `L²` bound for `∇_x ∂_t u`, the parabolic
Tonelli box estimate, and the forward parabolic Balakrishnan Carleson bound
(`caloricBalakrishnanSeminorm_le_scaledCaloricCarlesonSeminorm`):
for every `α ∈ (-1, 1)` and every caloric function `u` on `E × (0, ∞)`,
`‖(-Δ)^{-α/2} u‖_{T^{α, 2}} ≤ C₁(E, α) ‖u‖_{𝒯^{α, 2}}`.

## Main declarations

* `MeasureTheory.caloricBalakrishnanSeminorm_le_scaledCaloricCarlesonSeminorm`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 0. Shared Measure-Theoretic and `ℝ≥0∞` Helpers -/

section Helpers

private lemma ennrpow_sq_half_cbf (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_half_eq_sqrt_cbf {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← Real.sqrt_eq_rpow]

private lemma add_three_sq_le_cbf (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  by_cases ha : a = ⊤
  · subst ha; simp
  by_cases hb : b = ⊤
  · subst hb; simp
  by_cases hc : c = ⊤
  · subst hc; simp
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb; lift c to ℝ≥0 using hc; norm_cast
  have h : ((a + b + c : ℝ≥0) : ℝ) ^ 2 ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2) : ℝ) := by
    push_cast
    nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((b : ℝ) - c), sq_nonneg ((c : ℝ) - a)]
  exact_mod_cast h

private lemma lintegral_mul_sq_le_cbf {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * (∫⁻ a, g a ^ 2 ∂μ) := by
  have h := pow_le_pow_left'
    (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg) 2
  rw [mul_pow] at h
  have hpow (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simpa only [Pi.mul_apply, ENNReal.rpow_two, hpow] using h

private lemma measurable_indicator_of_continuousOn_isOpen_cbf {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] [Zero β] {U : Set α} (hU : IsOpen U) {f : α → β} (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have h1 : IsOpen (U ∩ f ⁻¹' V) := hf.isOpen_inter_preimage hU hV
  have heq : (U.indicator f) ⁻¹' V = (U ∩ f ⁻¹' V) ∪ (Uᶜ ∩ {x : α | (0 : β) ∈ V}) := by
    ext x; by_cases hx : x ∈ U <;> simp [hx]
  rw [heq]
  refine h1.measurableSet.union (hU.measurableSet.compl.inter ?_)
  by_cases h0 : (0 : β) ∈ V <;> simp [h0]

private lemma lintegral_Ioo_rpow_cbf {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ p) = ENNReal.ofReal (r ^ (p + 1) / (p + 1)) := by
  have hintOn : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioo 0 r) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_Ici_rpow_cbf {p r : ℝ} (hp : p < -1) (hr : 0 < r) :
    ∫⁻ s in Ici r, ENNReal.ofReal (s ^ p) = ENNReal.ofReal (r ^ (p + 1) / (-(p + 1))) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hintOn : IntegrableOn (fun s : ℝ ↦ s ^ p) (Ioi r) volume :=
    integrableOn_Ioi_rpow_of_lt hp hr
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      Real.rpow_nonneg (lt_trans hr hs).le _)]
  congr 1; rw [integral_Ioi_rpow_of_lt hp hr, neg_div, div_neg]

end Helpers

/-! ### 1. Interior `L²` Cylinder Bound for `∇_x ∂_t u` and Parabolic Tonelli Box Estimate -/

section ForwardCarleson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_spatialGradNormSq_cbf {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) :
    ContinuousOn (fun p : E × ℝ ↦ ENNReal.ofReal (spatialGradNormSq u p.1 p.2))
      (univ ×ˢ Ioi (0 : ℝ)) := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hfd : ContinuousOn (fun p : E × ℝ ↦
      (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (p.1, p.2))).comp jx) (univ ×ˢ Ioi 0) :=
    ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx).continuous.comp_continuousOn
      ((hu.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
        fun p hp ↦ show 0 < p.2 from hp.2)
  have hnorm : ContinuousOn (fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2) (univ ×ˢ Ioi 0) := by
    refine (hfd.norm.pow 2).congr fun p hp ↦ ?_
    have hd := (hu.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (p.1, p.2) ∈ _ from hp.2))).differentiableAt (by norm_num)
    have hmap : HasFDerivAt (fun z : E ↦ WithLp.toLp 2 (z, p.2)) jx p.1 := by
      have h1 := (jx.hasFDerivAt (x := p.1)).fun_add
        (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), p.2)) p.1)
      have hf : (fun z : E ↦ jx z + WithLp.toLp 2 ((0 : E), p.2)) =
          fun z ↦ WithLp.toLp 2 (z, p.2) :=
        funext fun z ↦ (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext (by simp [jx]) (by simp [jx]))
      rw [hf] at h1; simpa using h1
    have hcomp : (fun y : E ↦ u y p.2) =
        toUpperHalfSpace u ∘ (fun z : E ↦ WithLp.toLp 2 (z, p.2)) := rfl
    rw [spatialGradNormSq_def, hcomp, (hd.hasFDerivAt.comp p.1 hmap).fderiv]; rfl
  exact ENNReal.continuous_ofReal.comp_continuousOn hnorm

private lemma measurable_indicator_spatialGradNormSq_cbf {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) :
    Measurable (fun p : E × ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun σ ↦ ENNReal.ofReal (spatialGradNormSq u p.1 σ)) p.2) := by
  have heq : (fun p : E × ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun σ ↦ ENNReal.ofReal (spatialGradNormSq u p.1 σ)) p.2) =
      (univ ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : E × ℝ ↦ ENNReal.ofReal (spatialGradNormSq u p.1 p.2)) := by
    ext p; by_cases hp : 0 < p.2 <;> simp [hp]
  rw [heq]
  exact measurable_indicator_of_continuousOn_isOpen_cbf (isOpen_univ.prod isOpen_Ioi)
    (continuousOn_spatialGradNormSq_cbf hu)

/-- Spatial difference-quotient `L²` control on a parabolic slice: for `C²` `f : E → ℝ`,
unit `v`, and `0 < h ≤ ρ`,
`∫_{z ∈ B(y, ρ)} |h⁻¹ (f (z + h v) - f z)|² ≤ ∫_{z ∈ B(y, 2ρ)} ‖∇ f(z)‖²`. -/
private lemma diffQuot_slice_l2_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) (y v : E) (hv : ‖v‖ = 1)
    {ρ h : ℝ} (hh0 : 0 < h) (hhρ : h ≤ ρ) :
    ∫ z in ball y ρ, |h⁻¹ * (f (z + h • v) - f z)| ^ 2 ≤
      ∫ z in ball y (2 * ρ), ‖fderiv ℝ f z‖ ^ 2 := by
  have hfg : Continuous (fun z : E ↦ ‖fderiv ℝ f z‖ ^ 2) :=
    (hf.continuous_fderiv (by norm_num)).norm.pow 2
  have hpt (z : E) : |h⁻¹ * (f (z + h • v) - f z)| ^ 2 ≤
      h⁻¹ * ∫ s in Ioc (0 : ℝ) h, ‖fderiv ℝ f (z + s • v)‖ ^ 2 := by
    have hftc : f (z + h • v) - f z = ∫ s in Ioc (0 : ℝ) h, fderiv ℝ f (z + s • v) v := by
      have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ f (z + r • v)) (fderiv ℝ f (z + s • v) v) s := by
        have hline : HasDerivAt (fun r : ℝ ↦ z + r • v) v s := by
          simpa using (hasDerivAt_const s z).fun_add ((hasDerivAt_id s).smul_const v)
        exact ((hf.differentiable (by norm_num) (z + s • v)).hasFDerivAt).comp_hasDerivAt s hline
      have hc : Continuous (fun s : ℝ ↦ fderiv ℝ f (z + s • v) v) :=
        (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          ((hf.continuous_fderiv (by norm_num)).comp
            (continuous_const.add (continuous_id.smul continuous_const)))
      rw [← intervalIntegral.integral_of_le hh0.le]
      simpa [zero_smul, add_zero] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
          (hc.intervalIntegrable 0 h)).symm
    rw [hftc, abs_mul, abs_inv, abs_of_pos hh0, mul_pow]
    have hc1 : Continuous (fun s : ℝ ↦ |fderiv ℝ f (z + s • v) v|) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((hf.continuous_fderiv (by norm_num)).comp
          (continuous_const.add (continuous_id.smul continuous_const)))).abs
    have hc2 : Continuous (fun s : ℝ ↦ ‖fderiv ℝ f (z + s • v)‖ ^ 2) :=
      hfg.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hint1 : IntegrableOn (fun s : ℝ ↦ |fderiv ℝ f (z + s • v) v|) (Ioc 0 h) volume :=
      (hc1.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun s : ℝ ↦ ‖fderiv ℝ f (z + s • v)‖ ^ 2) (Ioc 0 h) volume :=
      (hc2.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hcs_lin : (∫⁻ s in Ioc (0 : ℝ) h, ENNReal.ofReal |fderiv ℝ f (z + s • v) v|) ^ 2 ≤
        ENNReal.ofReal h *
          ∫⁻ s in Ioc (0 : ℝ) h, ENNReal.ofReal (‖fderiv ℝ f (z + s • v)‖ ^ 2) := by
      have h1 := lintegral_mul_sq_le_cbf (volume.restrict (Ioc 0 h))
        (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun s ↦ ENNReal.ofReal |fderiv ℝ f (z + s • v) v|)
        aemeasurable_const (hc1.measurable.ennreal_ofReal.aemeasurable)
      simp only [one_mul, one_pow, setLIntegral_const, Real.volume_Ioc, sub_zero] at h1
      refine h1.trans (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_) _)
      rw [← ENNReal.ofReal_pow (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
      simpa [Real.norm_eq_abs, hv, mul_one] using (fderiv ℝ f (z + s • v)).le_opNorm v
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 (.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_pow (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint2 (.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul hh0.le] at hcs_lin
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh0.le
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _))).mp hcs_lin
    have hcs : |∫ s in Ioc (0 : ℝ) h, fderiv ℝ f (z + s • v) v| ^ 2 ≤
        h * ∫ s in Ioc (0 : ℝ) h, ‖fderiv ℝ f (z + s • v)‖ ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2).trans hreal
    calc (h⁻¹) ^ 2 * |∫ s in Ioc (0 : ℝ) h, fderiv ℝ f (z + s • v) v| ^ 2
      _ ≤ (h⁻¹) ^ 2 * (h * ∫ s in Ioc (0 : ℝ) h, ‖fderiv ℝ f (z + s • v)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by field_simp [hh0.ne']
  have hint_lhs : IntegrableOn (fun z : E ↦ |h⁻¹ * (f (z + h • v) - f z)| ^ 2) (ball y ρ) volume :=
    ((((continuous_const.mul ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous)).abs).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall y ρ)).mono_set ball_subset_closedBall
  have hint_prod : Integrable (fun p : E × ℝ ↦ ‖fderiv ℝ f (p.1 + p.2 • v)‖ ^ 2)
      ((volume.restrict (ball y ρ)).prod (volume.restrict (Ioc 0 h))) := by
    have hc_p : Continuous (fun p : E × ℝ ↦ ‖fderiv ℝ f (p.1 + p.2 • v)‖ ^ 2) :=
      hfg.comp (continuous_fst.add (continuous_snd.smul continuous_const))
    rw [Measure.prod_restrict]
    exact (hc_p.continuousOn.integrableOn_compact
      ((isCompact_closedBall y ρ).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have hint_rhs : IntegrableOn
      (fun z : E ↦ h⁻¹ * ∫ s in Ioc (0 : ℝ) h, ‖fderiv ℝ f (z + s • v)‖ ^ 2)
      (ball y ρ) volume := hint_prod.integral_prod_left.const_mul h⁻¹
  refine (setIntegral_mono_on hint_lhs hint_rhs measurableSet_ball fun z _ ↦ hpt z).trans ?_
  rw [integral_const_mul, integral_integral_swap hint_prod]
  have hsh (s : ℝ) (hs : s ∈ Ioc 0 h) :
      ∫ z in ball y ρ, ‖fderiv ℝ f (z + s • v)‖ ^ 2 ≤
        ∫ z in ball y (2 * ρ), ‖fderiv ℝ f z‖ ^ 2 := by
    have hchg : ∫ z in ball y ρ, ‖fderiv ℝ f (z + s • v)‖ ^ 2 =
        ∫ z in ball (y + s • v) ρ, ‖fderiv ℝ f z‖ ^ 2 := by
      have h1 := integral_add_right_eq_self (μ := (volume : Measure E))
        (fun z ↦ (ball (y + s • v) ρ).indicator (fun a ↦ ‖fderiv ℝ f a‖ ^ 2) z) (s • v)
      rw [integral_indicator measurableSet_ball] at h1
      rw [← h1, ← integral_indicator measurableSet_ball]
      congr 1; ext z; by_cases hz : z ∈ ball y ρ
      · simp [hz, show z + s • v ∈ ball (y + s • v) ρ by simpa [mem_ball, dist_eq_norm] using hz]
      · simp [hz, show z + s • v ∉ ball (y + s • v) ρ from fun h ↦
          hz (by simpa [mem_ball, dist_eq_norm] using h)]
    rw [hchg]
    refine setIntegral_mono_set
      ((hfg.continuousOn.integrableOn_compact (isCompact_closedBall y (2 * ρ))).mono_set
        ball_subset_closedBall)
      (.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun z (hz : z ∈ ball (y + s • v) ρ) ↦ ?_)
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have htri : ‖z - y‖ ≤ ‖z - (y + s • v)‖ + ‖s • v‖ := by
      rw [show z - y = (z - (y + s • v)) + s • v by abel]; exact norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hs.1.le, hv, mul_one] at htri
    linarith [hs.2]
  have hle := setIntegral_mono_on hint_prod.integral_prod_right
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hsh
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hh0.le, sub_zero, smul_eq_mul] at hle
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh0.le)).trans_eq (by field_simp [hh0.ne'])

/-- Interior `L²` cylinder bound for `|∂_t u(y, σ)|²` in terms of `|∇_x u|²`. -/
private lemma timeDeriv_sq_le_cylinder_grad [Nontrivial E] :
    ∃ C > 0, ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      ∀ (y : E) {σ ρ : ℝ}, 0 < ρ → ρ ^ 2 < σ →
        |deriv (fun τ ↦ u y τ) σ| ^ 2 ≤
          C * ρ ^ (-((finrank ℝ E : ℝ) + 4)) *
            ∫ τ in Ioo (σ - ρ ^ 2) σ, ∫ z in ball y (2 * ρ), spatialGradNormSq u z τ := by
  set n : ℝ := (finrank ℝ E : ℝ)
  obtain ⟨C₀, hC₀, hgrad⟩ := caloric_interior_grad_l2_bound (E := E)
  have hn_pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨n ^ 2 * C₀, by positivity, fun {u} hu y {σ ρ} hρ hρσ ↦ ?_⟩
  have hσ0 : 0 < σ := by linarith [sq_pos_of_pos hρ]
  have hcd : ContDiff ℝ 2 (fun z : E ↦ u z σ) :=
    hu.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < σ from hσ0
  set M : ℝ := ∫ τ in Ioo (σ - ρ ^ 2) σ, ∫ z in ball y (2 * ρ), spatialGradNormSq u z τ
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ spatialGradNormSq_nonneg u _ _
  have hdq_cal (v : E) (h : ℝ) :
      IsCaloricOnUpperHalfSpace (fun z τ ↦ h⁻¹ * (u (z + h • v) τ - u z τ)) := by
    have htr : IsCaloricOnUpperHalfSpace (fun z τ ↦ u (z + h • v) τ) := by
      have heq : toUpperHalfSpace (fun z τ ↦ u (z + h • v) τ) =
          fun p ↦ toUpperHalfSpace u (p + WithLp.toLp 2 (h • v, (0 : ℝ))) := by
        ext p; simp [toUpperHalfSpace_apply]
      refine ⟨?_, fun z {τ} hτ ↦ ?_⟩
      · rw [heq]; exact hu.1.comp (contDiff_id.add contDiff_const).contDiffOn
          fun p hp ↦ show 0 < p.snd + 0 by linarith [show 0 < p.snd from hp]
      · rw [TauCeti.laplacian_comp_add_right (fun a ↦ u a τ) (h • v)]; exact hu.2 (z + h • v) hτ
    exact (htr.sub hu).const_mul h⁻¹
  have hdq_l2 (v : E) (hv : ‖v‖ = 1) {h : ℝ} (hh0 : 0 < h) (hhρ : h ≤ ρ) :
      ∫ τ in Ioo (σ - ρ ^ 2) σ, ∫ z in ball y ρ, |h⁻¹ * (u (z + h • v) τ - u z τ)| ^ 2 ≤ M := by
    have hcont_g : ContinuousOn (fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2)
        (closedBall y (2 * ρ) ×ˢ Icc (σ - ρ ^ 2) σ) := by
      have h2 := ENNReal.continuousOn_toReal.comp
        ((continuousOn_spatialGradNormSq_cbf hu).mono fun p (hp : p ∈ closedBall y (2 * ρ) ×ˢ
          Icc (σ - ρ ^ 2) σ) ↦ ⟨mem_univ _, show 0 < p.2 by linarith [hp.2.1]⟩)
        fun p _ ↦ ENNReal.ofReal_ne_top
      exact h2.congr fun p _ ↦ by
        simp [ENNReal.toReal_ofReal (spatialGradNormSq_nonneg u p.1 p.2)]
    have hc' : ContinuousOn (fun p : E × ℝ ↦ |h⁻¹ * (u (p.1 + h • v) p.2 - u p.1 p.2)| ^ 2)
        (closedBall y ρ ×ˢ Icc (σ - ρ ^ 2) σ) :=
      (((hdq_cal v h).1.continuousOn.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
        fun p hp ↦ show 0 < p.2 by linarith [hp.2.1]).abs).pow 2
    have hint_l : IntegrableOn (fun τ : ℝ ↦
        ∫ z in ball y ρ, |h⁻¹ * (u (z + h • v) τ - u z τ)| ^ 2) (Ioo (σ - ρ ^ 2) σ) volume := by
      have hp : IntegrableOn (fun p : E × ℝ ↦ |h⁻¹ * (u (p.1 + h • v) p.2 - u p.1 p.2)| ^ 2)
          (ball y ρ ×ˢ Ioo (σ - ρ ^ 2) σ) (volume.prod volume) :=
        (hc'.integrableOn_compact ((isCompact_closedBall y ρ).prod isCompact_Icc)).mono_set
          (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
      exact (by rw [Measure.prod_restrict]; exact hp.swap :
        Integrable ((fun p : E × ℝ ↦ |h⁻¹ * (u (p.1 + h • v) p.2 - u p.1 p.2)| ^ 2) ∘ Prod.swap)
          ((volume.restrict (Ioo (σ - ρ ^ 2) σ)).prod (volume.restrict (ball y ρ)))
        ).integral_prod_left
    have hint_r : IntegrableOn (fun τ : ℝ ↦ ∫ z in ball y (2 * ρ), spatialGradNormSq u z τ)
        (Ioo (σ - ρ ^ 2) σ) volume := by
      have hp : IntegrableOn (fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2)
          (ball y (2 * ρ) ×ˢ Ioo (σ - ρ ^ 2) σ) (volume.prod volume) :=
        (hcont_g.integrableOn_compact ((isCompact_closedBall y (2 * ρ)).prod isCompact_Icc)
          ).mono_set (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
      exact (by rw [Measure.prod_restrict]; exact hp.swap :
        Integrable ((fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2) ∘ Prod.swap)
          ((volume.restrict (Ioo (σ - ρ ^ 2) σ)).prod (volume.restrict (ball y (2 * ρ))))
        ).integral_prod_left
    refine setIntegral_mono_on hint_l hint_r measurableSet_Ioo fun τ hτ ↦ ?_
    have hcd_τ : ContDiff ℝ 2 (fun z : E ↦ u z τ) :=
      hu.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < τ by linarith [hτ.1]
    simpa only [spatialGradNormSq_def] using diffQuot_slice_l2_le hcd_τ y v hv hh0 hhρ
  have hhess (v : E) (hv : ‖v‖ = 1) :
      |fderiv ℝ (fderiv ℝ (fun z ↦ u z σ)) y v v| ≤ Real.sqrt (C₀ * ρ ^ (-(n + 4)) * M) := by
    have hfd_v : HasDerivAt (fun h : ℝ ↦ fderiv ℝ (fun z ↦ u z σ) (y + h • v) v)
        (fderiv ℝ (fderiv ℝ (fun z ↦ u z σ)) y v v) (0 : ℝ) := by
      have h1 : HasFDerivAt (fun a ↦ fderiv ℝ (fun z ↦ u z σ) a v)
          ((fderiv ℝ (fderiv ℝ (fun z ↦ u z σ)) y).flip v) (y + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero, Function.comp_def, ContinuousLinearMap.apply_apply] using
          ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
            (((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
              ).hasFDerivAt)).congr_fderiv (by ext w; simp)
      have hline : HasDerivAt (fun h : ℝ ↦ y + h • v) v (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) y).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      exact h1.comp_hasDerivAt 0 hline
    refine le_of_tendsto (by simpa [smul_eq_mul] using hfd_v.tendsto_slope_zero_right.abs) ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with h hh
    have hfd_dq : fderiv ℝ (fun z ↦ h⁻¹ * (u (z + h • v) σ - u z σ)) y v =
        h⁻¹ * (fderiv ℝ (fun z ↦ u z σ) (y + h • v) v - fderiv ℝ (fun z ↦ u z σ) y v) := by
      have hd1 : HasFDerivAt (fun z ↦ u (z + h • v) σ)
          (fderiv ℝ (fun z ↦ u z σ) (y + h • v)) y :=
        (((hcd.differentiable (by norm_num) _).hasFDerivAt).comp y
          ((hasFDerivAt_id y).add_const (h • v))).congr_fderiv (by ext w; simp)
      rw [((hd1.fun_sub (hcd.differentiable (by norm_num) y).hasFDerivAt).const_mul h⁻¹).fderiv]
      simp
    have hle1 : |fderiv ℝ (fun z ↦ h⁻¹ * (u (z + h • v) σ - u z σ)) y v| ^ 2 ≤
        spatialGradNormSq (fun z τ ↦ h⁻¹ * (u (z + h • v) τ - u z τ)) y σ := by
      rw [spatialGradNormSq_def]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        simpa [Real.norm_eq_abs, hv, mul_one] using
          (fderiv ℝ (fun z ↦ h⁻¹ * (u (z + h • v) σ - u z σ)) y).le_opNorm v) 2
    rw [← abs_inv, ← abs_mul, ← hfd_dq, ← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt ((hle1.trans (hgrad (hdq_cal v h) y hρ hρσ)).trans
      (mul_le_mul_of_nonneg_left (hdq_l2 v hv hh.1 hh.2.le) (by positivity)))
  have hdt_abs : |deriv (fun τ ↦ u y τ) σ| ≤ n * Real.sqrt (C₀ * ρ ^ (-(n + 4)) * M) := by
    rw [hu.2 y hσ0, TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
    calc |∑ i : Fin (finrank ℝ E), fderiv ℝ (fderiv ℝ (fun z ↦ u z σ)) y
            (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)|
      _ ≤ ∑ i : Fin (finrank ℝ E), |fderiv ℝ (fderiv ℝ (fun z ↦ u z σ)) y
            (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℝ E), Real.sqrt (C₀ * ρ ^ (-(n + 4)) * M) :=
          Finset.sum_le_sum fun i _ ↦ hhess _ ((stdOrthonormalBasis ℝ E).orthonormal.1 i)
      _ = n * Real.sqrt (C₀ * ρ ^ (-(n + 4)) * M) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (pow_le_pow_left₀ (abs_nonneg _) hdt_abs 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)

/-- Interior `L²` cylinder bound for `|∇_x (∂_t u)(x, τ)|²` in terms of `|∇_x u|²` on a doubled
parabolic cylinder. -/
private lemma spatialGradNormSq_timeDeriv_le_cylinder [Nontrivial E] :
    ∃ C > 0, ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      IsCaloricOnUpperHalfSpace (fun y σ ↦ deriv (fun τ ↦ u y τ) σ) →
      ∀ (x : E) {τ ρ : ℝ}, 0 < ρ → 2 * ρ ^ 2 < τ →
        ENNReal.ofReal (spatialGradNormSq (fun y σ ↦ deriv (fun s ↦ u y s) σ) x τ) ≤
          ENNReal.ofReal (C * ρ ^ (-((finrank ℝ E : ℝ) + 6))) *
            ∫⁻ y in ball x (3 * ρ), ∫⁻ σ in Ioo (τ - 2 * ρ ^ 2) τ,
              ENNReal.ofReal (spatialGradNormSq u y σ) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C₀, hC₀, hgrad0⟩ := caloric_interior_grad_l2_bound (E := E)
  obtain ⟨C₁, hC₁, hdt1⟩ := timeDeriv_sq_le_cylinder_grad (E := E)
  refine ⟨C₀ * C₁ * ω, by positivity, fun {u} hu hdt_cal x {τ ρ} hρ hρτ ↦ ?_⟩
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have h1 := hgrad0 hdt_cal x (t₀ := τ) (ρ := ρ) hρ (by linarith)
  set J : ℝ := ∫ σ in Ioo (τ - 2 * ρ ^ 2) τ, ∫ z in ball x (3 * ρ), spatialGradNormSq u z σ
  have hcont_g : ContinuousOn (fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2)
      (closedBall x (3 * ρ) ×ˢ Icc (τ - 2 * ρ ^ 2) τ) := by
    have h2 := ENNReal.continuousOn_toReal.comp
      ((continuousOn_spatialGradNormSq_cbf hu).mono fun p (hp : p ∈ closedBall x (3 * ρ) ×ˢ
        Icc (τ - 2 * ρ ^ 2) τ) ↦ ⟨mem_univ _, show 0 < p.2 by linarith [hp.2.1]⟩)
      fun p _ ↦ ENNReal.ofReal_ne_top
    exact h2.congr fun p _ ↦ by
      simp [ENNReal.toReal_ofReal (spatialGradNormSq_nonneg u p.1 p.2)]
  have hJ_int : Integrable (fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2)
      ((volume.restrict (ball x (3 * ρ))).prod (volume.restrict (Ioo (τ - 2 * ρ ^ 2) τ))) := by
    rw [Measure.prod_restrict]
    exact (hcont_g.integrableOn_compact ((isCompact_closedBall x (3 * ρ)).prod isCompact_Icc)
      ).mono_set (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  have hpt (y : E) (hy : y ∈ ball x ρ) (σ : ℝ) (hσ : σ ∈ Ioo (τ - ρ ^ 2) τ) :
      |deriv (fun s ↦ u y s) σ| ^ 2 ≤ C₁ * ρ ^ (-(n + 4)) * J := by
    refine (hdt1 hu y hρ (by linarith [hσ.1])).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hinner (s : ℝ) (hs : s ∈ Ioo (σ - ρ ^ 2) σ) :
        ∫ z in ball y (2 * ρ), spatialGradNormSq u z s ≤
          ∫ z in ball x (3 * ρ), spatialGradNormSq u z s := by
      have hsI : s ∈ Ioo (τ - 2 * ρ ^ 2) τ := ⟨by linarith [hσ.1, hs.1], lt_trans hs.2 hσ.2⟩
      refine setIntegral_mono_set
        ((hcont_g.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hz, Ioo_subset_Icc_self hsI⟩).integrableOn_compact
          (isCompact_closedBall x (3 * ρ)) |>.mono_set ball_subset_closedBall)
        (.of_forall fun _ ↦ spatialGradNormSq_nonneg u _ _)
        (Eventually.of_forall fun z hz ↦ ?_)
      rw [mem_ball] at hy hz ⊢; linarith [dist_triangle z y x]
    have hint_sub : IntegrableOn (fun s : ℝ ↦ ∫ z in ball y (2 * ρ), spatialGradNormSq u z s)
        (Ioo (σ - ρ ^ 2) σ) volume := by
      have hp : IntegrableOn (fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2)
          (ball y (2 * ρ) ×ˢ Ioo (σ - ρ ^ 2) σ) (volume.prod volume) :=
        (hcont_g.integrableOn_compact ((isCompact_closedBall x (3 * ρ)).prod isCompact_Icc)
          ).mono_set (prod_mono (fun z hz ↦ by
            rw [mem_ball] at hy hz; rw [mem_closedBall]; linarith [dist_triangle z y x])
          (fun s hs ↦ ⟨by linarith [hσ.1, hs.1], by linarith [hσ.2, hs.2]⟩))
      exact (by rw [Measure.prod_restrict]; exact hp.swap :
        Integrable ((fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2) ∘ Prod.swap)
          ((volume.restrict (Ioo (σ - ρ ^ 2) σ)).prod (volume.restrict (ball y (2 * ρ))))
        ).integral_prod_left
    have hint_big : IntegrableOn (fun s : ℝ ↦ ∫ z in ball x (3 * ρ), spatialGradNormSq u z s)
        (Ioo (τ - 2 * ρ ^ 2) τ) volume := hJ_int.integral_prod_right
    exact (setIntegral_mono_on hint_sub (hint_big.mono_set (Ioo_subset_Ioo (by linarith [hσ.1])
      hσ.2.le)) measurableSet_Ioo hinner).trans (setIntegral_mono_set hint_big
      (.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦
        spatialGradNormSq_nonneg u _ _)
      (Eventually.of_forall (Ioo_subset_Ioo (by linarith [hσ.1]) hσ.2.le)))
  have hdt_cont : ContinuousOn (fun p : E × ℝ ↦ |deriv (fun s ↦ u p.1 s) p.2| ^ 2)
      (closedBall x ρ ×ˢ Icc (τ - ρ ^ 2) τ) :=
    ((hdt_cal.1.continuousOn.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
      fun p hp ↦ show 0 < p.2 by linarith [hp.2.1, hρ2]).abs).pow 2
  have hcyl_bd : ∫ σ in Ioo (τ - ρ ^ 2) τ, ∫ y in ball x ρ, |deriv (fun s ↦ u y s) σ| ^ 2 ≤
      ρ ^ 2 * (ω * ρ ^ n) * (C₁ * ρ ^ (-(n + 4)) * J) := by
    have hslice (σ : ℝ) (hσ : σ ∈ Ioo (τ - ρ ^ 2) τ) :
        ∫ y in ball x ρ, |deriv (fun s ↦ u y s) σ| ^ 2 ≤ ω * ρ ^ n * (C₁ * ρ ^ (-(n + 4)) * J) := by
      have hint_y : IntegrableOn (fun y : E ↦ |deriv (fun s ↦ u y s) σ| ^ 2) (ball x ρ) volume :=
        ((hdt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y hy ↦ ⟨hy, Ioo_subset_Icc_self hσ⟩).integrableOn_compact
          (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
      refine (setIntegral_mono_on hint_y (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun y hy ↦ hpt y hy σ hσ).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, measureReal_def,
        Measure.addHaar_ball_of_pos volume x hρ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ← measureReal_def, Real.rpow_natCast]
      dsimp only [ω]; ring
    have hint_s : IntegrableOn (fun σ : ℝ ↦ ∫ y in ball x ρ, |deriv (fun s ↦ u y s) σ| ^ 2)
        (Ioo (τ - ρ ^ 2) τ) volume := by
      have hp : IntegrableOn (fun p : E × ℝ ↦ |deriv (fun s ↦ u p.1 s) p.2| ^ 2)
          (ball x ρ ×ˢ Ioo (τ - ρ ^ 2) τ) (volume.prod volume) :=
        (hdt_cont.integrableOn_compact ((isCompact_closedBall x ρ).prod isCompact_Icc)).mono_set
          (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
      exact (by rw [Measure.prod_restrict]; exact hp.swap :
        Integrable ((fun p : E × ℝ ↦ |deriv (fun s ↦ u p.1 s) p.2| ^ 2) ∘ Prod.swap)
          ((volume.restrict (Ioo (τ - ρ ^ 2) τ)).prod (volume.restrict (ball x ρ)))
        ).integral_prod_left
    refine (setIntegral_mono_on hint_s (integrableOn_const measure_Ioo_lt_top.ne)
      measurableSet_Ioo hslice).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), sub_sub_cancel, smul_eq_mul]
    ring
  have hreal : spatialGradNormSq (fun y σ ↦ deriv (fun s ↦ u y s) σ) x τ ≤
      (C₀ * C₁ * ω) * ρ ^ (-(n + 6)) * J := by
    refine h1.trans ((mul_le_mul_of_nonneg_left hcyl_bd (by positivity)).trans_eq ?_)
    have hpow : ρ ^ (-(n + 4)) * ρ ^ 2 * ρ ^ n * ρ ^ (-(n + 4)) = ρ ^ (-(n + 6)) := by
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
      congr 1; push_cast; ring
    linear_combination (C₀ * C₁ * ω * J) * hpow
  have hJ_eq : ENNReal.ofReal J = ∫⁻ y in ball x (3 * ρ), ∫⁻ σ in Ioo (τ - 2 * ρ ^ 2) τ,
      ENNReal.ofReal (spatialGradNormSq u y σ) := by
    dsimp only [J]
    rw [← integral_integral_swap hJ_int,
      ofReal_integral_eq_lintegral_ofReal hJ_int.integral_prod_left
        (.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
          spatialGradNormSq_nonneg u _ _)]
    refine setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    have hslice : IntegrableOn (fun σ : ℝ ↦ spatialGradNormSq u y σ)
        (Ioo (τ - 2 * ρ ^ 2) τ) volume :=
      ((hcont_g.comp (continuous_const.prodMk continuous_id).continuousOn
        fun σ hσ ↦ ⟨ball_subset_closedBall hy, hσ⟩).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    exact ofReal_integral_eq_lintegral_ofReal hslice (.of_forall fun _ ↦
      spatialGradNormSq_nonneg u _ _)
  rw [← hJ_eq, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma measurable_parabolic_box_integral {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) :
    Measurable (fun p : E × ℝ ↦
      ∫⁻ y in ball p.1 (3 * Real.sqrt p.2 / 2), ∫⁻ σ in Ioo (p.2 / 2) (2 * p.2),
        ENNReal.ofReal (spatialGradNormSq u y σ)) := by
  set G : E → ℝ → ℝ≥0∞ := fun y σ ↦
    (Ioi (0 : ℝ)).indicator (fun τ ↦ ENNReal.ofReal (spatialGradNormSq u y τ)) σ
  have hG_meas : Measurable (Function.uncurry G) := measurable_indicator_spatialGradNormSq_cbf hu
  have h2 : Measurable (fun q : (E × ℝ) × E ↦ ∫⁻ σ in Ioo (q.1.2 / 2) (2 * q.1.2), G q.2 σ) := by
    have hset : MeasurableSet {r : ((E × ℝ) × E) × ℝ |
        r.1.1.2 / 2 < r.2 ∧ r.2 < 2 * r.1.1.2} :=
      (measurableSet_lt ((measurable_snd.comp (measurable_fst.comp measurable_fst)).div_const 2)
        measurable_snd).inter
        (measurableSet_lt measurable_snd
          ((measurable_snd.comp (measurable_fst.comp measurable_fst)).const_mul 2))
    have hm : Measurable (fun r : ((E × ℝ) × E) × ℝ ↦
        (Ioo (r.1.1.2 / 2) (2 * r.1.1.2)).indicator (G r.1.2) r.2) := by
      have hrew : (fun r : ((E × ℝ) × E) × ℝ ↦
          (Ioo (r.1.1.2 / 2) (2 * r.1.1.2)).indicator (G r.1.2) r.2) =
          {r : ((E × ℝ) × E) × ℝ | r.1.1.2 / 2 < r.2 ∧ r.2 < 2 * r.1.1.2}.indicator
            (fun r ↦ Function.uncurry G (r.1.2, r.2)) := by
        ext r; by_cases hr' : r.1.1.2 / 2 < r.2 ∧ r.2 < 2 * r.1.1.2 <;> simp [hr']
      rw [hrew]
      exact (hG_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        ).indicator hset
    simpa only [lintegral_indicator measurableSet_Ioo] using hm.lintegral_prod_right'
  have h3 : Measurable (fun p : E × ℝ ↦
      ∫⁻ y in ball p.1 (3 * Real.sqrt p.2 / 2), ∫⁻ σ in Ioo (p.2 / 2) (2 * p.2), G y σ) := by
    have hset : MeasurableSet {q : (E × ℝ) × E | dist q.2 q.1.1 < 3 * Real.sqrt q.1.2 / 2} :=
      measurableSet_lt (continuous_dist.measurable.comp
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
        ((((Real.continuous_sqrt.measurable.comp (measurable_snd.comp measurable_fst)).const_mul
          3).div_const 2))
    have hm : Measurable (fun q : (E × ℝ) × E ↦
        (ball q.1.1 (3 * Real.sqrt q.1.2 / 2)).indicator
          (fun y ↦ ∫⁻ σ in Ioo (q.1.2 / 2) (2 * q.1.2), G y σ) q.2) := by
      have hrew : (fun q : (E × ℝ) × E ↦
          (ball q.1.1 (3 * Real.sqrt q.1.2 / 2)).indicator
            (fun y ↦ ∫⁻ σ in Ioo (q.1.2 / 2) (2 * q.1.2), G y σ) q.2) =
          {q : (E × ℝ) × E | dist q.2 q.1.1 < 3 * Real.sqrt q.1.2 / 2}.indicator
            (fun q ↦ ∫⁻ σ in Ioo (q.1.2 / 2) (2 * q.1.2), G q.2 σ) := by
        ext q; by_cases hq : dist q.2 q.1.1 < 3 * Real.sqrt q.1.2 / 2 <;> simp [mem_ball, hq]
      rw [hrew]; exact h2.indicator hset
    simpa only [lintegral_indicator measurableSet_ball] using hm.lintegral_prod_right'
  have heq : (fun p : E × ℝ ↦ ∫⁻ y in ball p.1 (3 * Real.sqrt p.2 / 2),
        ∫⁻ σ in Ioo (p.2 / 2) (2 * p.2), ENNReal.ofReal (spatialGradNormSq u y σ)) =
      fun p : E × ℝ ↦ if 0 < p.2 then ∫⁻ y in ball p.1 (3 * Real.sqrt p.2 / 2),
        ∫⁻ σ in Ioo (p.2 / 2) (2 * p.2), G y σ else 0 := by
    ext p; by_cases hp : 0 < p.2
    · simp only [hp, ↓reduceIte]
      refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦
        setLIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
      simp [G, show 0 < σ by linarith [hσ.1]]
    · simp only [hp, ↓reduceIte,
        ball_eq_empty.mpr (show 3 * Real.sqrt p.2 / 2 ≤ 0 by
          rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hp)]; norm_num),
        Measure.restrict_empty, lintegral_zero_measure]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) h3 measurable_const

/-- Unified parabolic Tonelli box estimate used for both `(0, t)` and `(t, r²)` pieces in the
`α < 0` forward caloric Balakrishnan Carleson bound. -/
private lemma tonelli_box_scaledCaloricCarleson {β : ℝ} (hβ0 : 0 < β)
    {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in ball x₀ r, ∫⁻ s in Ioo (0 : ℝ) (r ^ 2),
      ENNReal.ofReal (s ^ (-((finrank ℝ E : ℝ) / 2 + 1 + β))) *
        ∫⁻ y in ball x (3 * Real.sqrt s / 2), ∫⁻ σ in Ioo (s / 2) (2 * s),
          ENNReal.ofReal (spatialGradNormSq u y σ) ≤
      ENNReal.ofReal (volume.real (ball (0 : E) 1) * (3 / 2 : ℝ) ^ (finrank ℝ E : ℝ) *
        ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 + β)) * (3 : ℝ) ^ ((finrank ℝ E : ℝ) - 2 * β) *
        r ^ ((finrank ℝ E : ℝ) - 2 * β)) * scaledCaloricCarlesonSeminorm (-β) u ^ 2 := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  set G : E → ℝ → ℝ≥0∞ := fun y σ ↦
    (Ioi (0 : ℝ)).indicator (fun τ ↦ ENNReal.ofReal (spatialGradNormSq u y τ)) σ
  have hG_meas : Measurable (Function.uncurry G) := measurable_indicator_spatialGradNormSq_cbf hu
  have hbox_eq (x : E) {s : ℝ} (hs : 0 < s) :
      ∫⁻ y in ball x (3 * Real.sqrt s / 2), ∫⁻ σ in Ioo (s / 2) (2 * s),
          ENNReal.ofReal (spatialGradNormSq u y σ) =
        ∫⁻ y in ball x (3 * Real.sqrt s / 2), ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ := by
    refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦
      setLIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
    simp [G, show 0 < σ by linarith [hσ.1]]
  have hmeas_xs : Measurable (fun p : E × ℝ ↦
      ENNReal.ofReal (p.2 ^ (-(n / 2 + 1 + β))) *
        ∫⁻ y in ball p.1 (3 * Real.sqrt p.2 / 2), ∫⁻ σ in Ioo (p.2 / 2) (2 * p.2),
          ENNReal.ofReal (spatialGradNormSq u y σ)) :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul (measurable_parabolic_box_integral hu)
  have hstep1 : ∫⁻ x in ball x₀ r, ∫⁻ s in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (s ^ (-(n / 2 + 1 + β))) *
          ∫⁻ y in ball x (3 * Real.sqrt s / 2), ∫⁻ σ in Ioo (s / 2) (2 * s),
            ENNReal.ofReal (spatialGradNormSq u y σ) =
      ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (-(n / 2 + 1 + β))) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x (3 * Real.sqrt s / 2),
          ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ := by
    rw [lintegral_lintegral_swap hmeas_xs.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; exact setLIntegral_congr_fun measurableSet_ball fun x _ ↦ hbox_eq x hs.1
  have hstep2 (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (r ^ 2)) :
      ∫⁻ x in ball x₀ r, ∫⁻ y in ball x (3 * Real.sqrt s / 2),
          ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ ≤
        ENNReal.ofReal (ω * (3 * Real.sqrt s / 2) ^ n) *
          ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ := by
    set R : ℝ := 3 * Real.sqrt s / 2
    have hR : 0 < R := by
      have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs.1
      dsimp [R]; positivity
    have hR_le : R < 3 * r / 2 := by
      have hsq : Real.sqrt s < r := by
        rw [← Real.sqrt_sq hr.le]; exact Real.sqrt_lt_sqrt hs.1.le hs.2
      dsimp [R]; linarith
    set H : E → ℝ≥0∞ := fun y ↦ ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ
    have hH_meas : Measurable H := by
      have hm : Measurable (fun p : E × ℝ ↦ (Ioo (s / 2) (2 * s)).indicator (G p.1) p.2) := by
        have hrew : (fun p : E × ℝ ↦ (Ioo (s / 2) (2 * s)).indicator (G p.1) p.2) =
            (univ ×ˢ Ioo (s / 2) (2 * s)).indicator (Function.uncurry G) := by
          ext p; by_cases hp : p.2 ∈ Ioo (s / 2) (2 * s) <;> simp [hp, Function.uncurry]
        rw [hrew]; exact hG_meas.indicator (MeasurableSet.univ.prod measurableSet_Ioo)
      simpa only [H, lintegral_indicator measurableSet_Ioo] using hm.lintegral_prod_right'
    have hxy_meas : Measurable (fun p : E × E ↦ (ball p.1 R).indicator H p.2) := by
      have hset : MeasurableSet {p : E × E | dist p.2 p.1 < R} :=
        measurableSet_lt (continuous_dist.measurable.comp (measurable_snd.prodMk measurable_fst))
          measurable_const
      have hrew : (fun p : E × E ↦ (ball p.1 R).indicator H p.2) =
          {p : E × E | dist p.2 p.1 < R}.indicator (fun p ↦ H p.2) := by
        ext p; by_cases hp : dist p.2 p.1 < R <;> simp [mem_ball, hp]
      rw [hrew]; exact (hH_meas.comp measurable_snd).indicator hset
    calc ∫⁻ x in ball x₀ r, ∫⁻ y in ball x R, H y
      _ ≤ ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ (3 * r), (ball x R).indicator H y := by
          refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
          rw [← lintegral_indicator measurableSet_ball (s := ball x R),
            ← lintegral_indicator measurableSet_ball (s := ball x₀ (3 * r))]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ ball x R
          · have hy' : y ∈ ball x₀ (3 * r) := by
              rw [mem_ball] at hx hy ⊢; linarith [dist_triangle y x x₀]
            simp [hy, hy']
          · by_cases hy' : y ∈ ball x₀ (3 * r) <;> simp [hy, hy']
      _ = ∫⁻ y in ball x₀ (3 * r), ∫⁻ x in ball x₀ r, (ball x R).indicator H y :=
          lintegral_lintegral_swap hxy_meas.aemeasurable
      _ ≤ ∫⁻ y in ball x₀ (3 * r), ENNReal.ofReal (ω * R ^ n) * H y := by
          refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
          have hsub : ∫⁻ x in ball x₀ r, (ball x R).indicator H y ≤
              ∫⁻ _ in ball y R, H y := by
            rw [← lintegral_indicator measurableSet_ball (s := ball x₀ r),
              ← lintegral_indicator measurableSet_ball (s := ball y R)]
            refine lintegral_mono fun x ↦ ?_
            by_cases hxy : dist y x < R
            · have hx' : x ∈ ball y R := by rw [mem_ball, dist_comm]; exact hxy
              by_cases hx0 : x ∈ ball x₀ r <;> simp [mem_ball, hxy, hx', hx0]
            · by_cases hx0 : x ∈ ball x₀ r <;> simp [mem_ball, hxy, hx0]
          refine hsub.trans_eq ?_
          rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume y hR,
            ← Real.rpow_natCast R (finrank ℝ E),
            ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
            ← measureReal_def, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), mul_comm (H y)]
          congr 2; ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hstep3 : ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (-(n / 2 + 1 + β))) *
        (ENNReal.ofReal (ω * (3 * Real.sqrt s / 2) ^ n) *
          ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ) ≤
      ENNReal.ofReal (ω * (3 / 2 : ℝ) ^ n * ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 + β))) *
        ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (0 : ℝ) (9 * r ^ 2),
          ENNReal.ofReal (spatialGradNormSq u y σ * σ ^ (-β)) := by
    have hcoeff (s : ℝ) (hs : 0 < s) :
        ENNReal.ofReal (s ^ (-(n / 2 + 1 + β))) * ENNReal.ofReal (ω * (3 * Real.sqrt s / 2) ^ n) =
          ENNReal.ofReal (ω * (3 / 2 : ℝ) ^ n) * ENNReal.ofReal (s ^ (-(1 + β))) := by
      have hω_nn : 0 ≤ ω := measureReal_nonneg
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsp : (3 * Real.sqrt s / 2) ^ n = (3 / 2 : ℝ) ^ n * s ^ (n / 2) := by
        rw [show 3 * Real.sqrt s / 2 = (3 / 2 : ℝ) * Real.sqrt s by ring,
          Real.mul_rpow (by positivity) (Real.sqrt_nonneg s), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hs.le]; congr 2; ring
      have hpow : s ^ (-(n / 2 + 1 + β)) * s ^ (n / 2) = s ^ (-(1 + β)) := by
        rw [← Real.rpow_add hs]; congr 1; ring
      rw [hsp]; linear_combination (ω * (3 / 2 : ℝ) ^ n) * hpow
    have hmeas_sy : Measurable (fun p : ℝ × E ↦
        ENNReal.ofReal (p.1 ^ (-(1 + β))) * ∫⁻ σ in Ioo (p.1 / 2) (2 * p.1), G p.2 σ) := by
      have hinner_m : Measurable (fun p : ℝ × E ↦ ∫⁻ σ in Ioo (p.1 / 2) (2 * p.1), G p.2 σ) := by
        have hset : MeasurableSet {q : (ℝ × E) × ℝ | q.1.1 / 2 < q.2 ∧ q.2 < 2 * q.1.1} :=
          (measurableSet_lt ((measurable_fst.comp measurable_fst).div_const 2) measurable_snd).inter
            (measurableSet_lt measurable_snd ((measurable_fst.comp measurable_fst).const_mul 2))
        have hm : Measurable (fun q : (ℝ × E) × ℝ ↦
            (Ioo (q.1.1 / 2) (2 * q.1.1)).indicator (G q.1.2) q.2) := by
          have hrew : (fun q : (ℝ × E) × ℝ ↦
              (Ioo (q.1.1 / 2) (2 * q.1.1)).indicator (G q.1.2) q.2) =
              {q : (ℝ × E) × ℝ | q.1.1 / 2 < q.2 ∧ q.2 < 2 * q.1.1}.indicator
                (fun q ↦ Function.uncurry G (q.1.2, q.2)) := by
            ext q; by_cases hq : q.1.1 / 2 < q.2 ∧ q.2 < 2 * q.1.1 <;> simp [hq]
          rw [hrew]
          exact (hG_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
            ).indicator hset
        simpa only [lintegral_indicator measurableSet_Ioo] using hm.lintegral_prod_right'
      exact ((measurable_fst.pow_const _).ennreal_ofReal).mul hinner_m
    have hinner_y (y : E) : ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (-(1 + β))) *
          ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ ≤
        ENNReal.ofReal ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 + β)) *
          ∫⁻ σ in Ioo (0 : ℝ) (9 * r ^ 2), ENNReal.ofReal (spatialGradNormSq u y σ * σ ^ (-β)) := by
      have hsσ_meas : Measurable (fun p : ℝ × ℝ ↦
          (Ioo (p.1 / 2) (2 * p.1)).indicator (fun σ ↦ ENNReal.ofReal (p.1 ^ (-(1 + β))) * G y σ)
            p.2) := by
        have hset : MeasurableSet {p : ℝ × ℝ | p.1 / 2 < p.2 ∧ p.2 < 2 * p.1} :=
          (measurableSet_lt (measurable_fst.div_const 2) measurable_snd).inter
            (measurableSet_lt measurable_snd (measurable_fst.const_mul 2))
        have hrew : (fun p : ℝ × ℝ ↦ (Ioo (p.1 / 2) (2 * p.1)).indicator
              (fun σ ↦ ENNReal.ofReal (p.1 ^ (-(1 + β))) * G y σ) p.2) =
            {p : ℝ × ℝ | p.1 / 2 < p.2 ∧ p.2 < 2 * p.1}.indicator
              (fun p ↦ ENNReal.ofReal (p.1 ^ (-(1 + β))) * G y p.2) := by
          ext p; by_cases hp : p.1 / 2 < p.2 ∧ p.2 < 2 * p.1 <;> simp [hp]
        rw [hrew]
        exact (((measurable_fst.pow_const _).ennreal_ofReal).mul
          (hG_meas.comp (measurable_const.prodMk measurable_snd))).indicator hset
      have hrew_l : ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (-(1 + β))) *
            ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ =
          ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ σ in Ioo (0 : ℝ) (9 * r ^ 2),
            (Ioo (s / 2) (2 * s)).indicator
              (fun σ ↦ ENNReal.ofReal (s ^ (-(1 + β))) * G y σ) σ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioo (s := Ioo (s / 2) (2 * s)),
          ← lintegral_indicator measurableSet_Ioo (s := Ioo 0 (9 * r ^ 2))]
        refine lintegral_congr fun σ ↦ ?_
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
        by_cases hσ : σ ∈ Ioo (s / 2) (2 * s)
        · simp [hσ, show σ ∈ Ioo 0 (9 * r ^ 2) from ⟨by linarith [hs.1, hσ.1],
            by linarith [hs.2, hσ.2, hr2]⟩]
        · by_cases hσ' : σ ∈ Ioo 0 (9 * r ^ 2) <;> simp [hσ, hσ']
      rw [hrew_l, lintegral_lintegral_swap hsσ_meas.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun σ hσ ↦ ?_
      have hσ0 : 0 < σ := hσ.1
      have hs_int : ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), (Ioo (s / 2) (2 * s)).indicator
            (fun τ ↦ ENNReal.ofReal (s ^ (-(1 + β))) * G y τ) σ ≤
          ENNReal.ofReal ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 + β) * σ ^ (-β)) * G y σ := by
        calc _ ≤ ∫⁻ s in Ioo (σ / 2) (2 * σ), ENNReal.ofReal (s ^ (-(1 + β))) * G y σ := by
              rw [← lintegral_indicator measurableSet_Ioo,
                ← lintegral_indicator measurableSet_Ioo (s := Ioo (σ / 2) (2 * σ))]
              refine lintegral_mono fun s ↦ ?_
              by_cases h1 : s ∈ Ioo (0 : ℝ) (r ^ 2) ∧ σ ∈ Ioo (s / 2) (2 * s)
              · simp [h1.1, h1.2, show s ∈ Ioo (σ / 2) (2 * σ) from
                  ⟨by linarith [h1.2.2], by linarith [h1.2.1]⟩]
              · by_cases hs1 : s ∈ Ioo (0 : ℝ) (r ^ 2)
                · simp [hs1, show σ ∉ Ioo (s / 2) (2 * s) from fun h ↦ h1 ⟨hs1, h⟩]
                · simp [hs1]
          _ ≤ ∫⁻ _ in Ioo (σ / 2) (2 * σ), ENNReal.ofReal ((σ / 2) ^ (-(1 + β))) * G y σ :=
              setLIntegral_mono' measurableSet_Ioo fun s hs ↦
                mul_le_mul_left (ENNReal.ofReal_le_ofReal
                  (Real.rpow_le_rpow_of_nonpos (by linarith) hs.1.le (by linarith))) _
          _ = _ := by
              rw [setLIntegral_const, Real.volume_Ioo, show 2 * σ - σ / 2 = (3 / 2 : ℝ) * σ by ring,
                mul_comm (ENNReal.ofReal _ * G y σ), ← mul_assoc,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              have hdiv : (σ / 2) ^ (-(1 + β)) = (2 : ℝ) ^ (1 + β) * σ ^ (-(1 + β)) := by
                rw [Real.div_rpow hσ0.le zero_le_two, div_eq_mul_inv,
                  ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
              have hpow : σ * σ ^ (-(1 + β)) = σ ^ (-β) := by
                conv_lhs => arg 1; rw [← Real.rpow_one σ]
                rw [← Real.rpow_add hσ0]; congr 1; ring
              rw [hdiv]; linear_combination ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 + β)) * hpow
      refine hs_int.trans_eq ?_
      simp only [G, indicator_of_mem (mem_Ioi.mpr hσ0)]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (spatialGradNormSq_nonneg u y σ),
        mul_assoc, mul_comm (ENNReal.ofReal (σ ^ (-β)))]
    calc ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (-(n / 2 + 1 + β))) *
          (ENNReal.ofReal (ω * (3 * Real.sqrt s / 2) ^ n) *
            ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ)
      _ = ENNReal.ofReal (ω * (3 / 2 : ℝ) ^ n) *
            ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (-(1 + β))) *
              ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          rw [← mul_assoc, hcoeff s hs.1, mul_assoc]
      _ = ENNReal.ofReal (ω * (3 / 2 : ℝ) ^ n) *
            ∫⁻ y in ball x₀ (3 * r), ∫⁻ s in Ioo (0 : ℝ) (r ^ 2),
              ENNReal.ofReal (s ^ (-(1 + β))) * ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ := by
          congr 1
          rw [← lintegral_lintegral_swap hmeas_sy.aemeasurable]
          refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ENNReal.ofReal (ω * (3 / 2 : ℝ) ^ n) *
            (ENNReal.ofReal ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 + β)) *
              ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (0 : ℝ) (9 * r ^ 2),
                ENNReal.ofReal (spatialGradNormSq u y σ * σ ^ (-β))) := by
          refine mul_le_mul_right ?_ _
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_mono' measurableSet_ball fun y _ ↦ hinner_y y
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by
            have hω_nn : 0 ≤ ω := measureReal_nonneg; positivity)]
  have hcarl : ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (0 : ℝ) (9 * r ^ 2),
        ENNReal.ofReal (spatialGradNormSq u y σ * σ ^ (-β)) ≤
      ENNReal.ofReal ((3 * r) ^ (n - 2 * β)) * scaledCaloricCarlesonSeminorm (-β) u ^ 2 := by
    have h3r : 0 < 3 * r := by positivity
    have hle := mul_le_mul_right (le_scaledCaloricCarlesonSeminorm_sq (α := -β) (u := u) x₀ h3r)
      (ENNReal.ofReal ((3 * r) ^ (n - 2 * β)))
    rw [show (3 * r) ^ 2 = 9 * r ^ 2 by ring, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h3r.le _), ← Real.rpow_add h3r,
      show n - 2 * β + -(2 * -β + (finrank ℝ E : ℝ)) = 0 by dsimp [n]; ring,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hle
    exact hle
  calc _ = ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (-(n / 2 + 1 + β))) *
            ∫⁻ x in ball x₀ r, ∫⁻ y in ball x (3 * Real.sqrt s / 2),
              ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ := hstep1
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (-(n / 2 + 1 + β))) *
          (ENNReal.ofReal (ω * (3 * Real.sqrt s / 2) ^ n) *
            ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (s / 2) (2 * s), G y σ) :=
        setLIntegral_mono' measurableSet_Ioo fun s hs ↦ mul_le_mul_right (hstep2 s hs) _
    _ ≤ ENNReal.ofReal (ω * (3 / 2 : ℝ) ^ n * ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 + β))) *
          ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (0 : ℝ) (9 * r ^ 2),
            ENNReal.ofReal (spatialGradNormSq u y σ * σ ^ (-β)) := hstep3
    _ ≤ ENNReal.ofReal (ω * (3 / 2 : ℝ) ^ n * ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 + β))) *
          (ENNReal.ofReal ((3 * r) ^ (n - 2 * β)) * scaledCaloricCarlesonSeminorm (-β) u ^ 2) :=
        mul_le_mul_right hcarl _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by
            have hω_nn : 0 ≤ ω := measureReal_nonneg; positivity),
          Real.mul_rpow (by positivity) hr.le]
        congr 2; ring

/-! ### 2. Forward Parabolic Balakrishnan Carleson Bound (`α ∈ (-1, 1)`) -/

private lemma caloricBalakrishnanSeminorm_le_of_pos [Nontrivial E] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      caloricBalakrishnanSeminorm α u ≤
        ENNReal.ofReal C * scaledCaloricCarlesonSeminorm α u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C_CB, hCCB, hCB_le_all⟩ :=
    caloricBlochSeminorm_le_of_scaledCaloricCarlesonSeminorm (E := E) α
  set K_G : ℝ := Real.Gamma ((1 - α) / 2) / Real.Gamma (1 / 2)
  have hKG : 0 < K_G := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by norm_num))
  set C : ℝ := K_G * Real.sqrt (ω / α) * C_CB
  refine ⟨C, by positivity, fun {u} hu ↦ ?_⟩
  by_cases htop : scaledCaloricCarlesonSeminorm α u = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hCB_le := hCB_le_all hu
  have hCB_lt : caloricBlochSeminorm u < ⊤ :=
    hCB_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop))
  set A : ℝ := (caloricBlochSeminorm u).toReal
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ (((0 : ℝ) - 1) / 2) := fun y {τ} hτ ↦ by
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hCB_lt.ne).mp
      (le_caloricBlochSeminorm (u := u) y hτ)
    rw [spatialGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at h1
    have hpow : τ ^ (((0 : ℝ) - 1) / 2) = (Real.sqrt τ)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]; congr 1; ring
    rw [hpow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hτ)).mpr (by linarith)
  have hsq : caloricBalakrishnanSeminorm α u ^ 2 ≤
      ENNReal.ofReal (C ^ 2) * scaledCaloricCarlesonSeminorm α u ^ 2 := by
    rw [caloricBalakrishnanSeminorm_def, caloricBalakrishnanOp_pos hα0,
      caloricCarlesonSeminorm_sq_le_iff]
    intro x₀ r hr
    have hpt (x : E) {t : ℝ} (ht : 0 < t) :
        spatialGradNormSq (caloricBalakrishnanNeg α u) x t ≤ (K_G * A) ^ 2 * t ^ (α - 1) := by
      have hnb := norm_spatialGrad_caloricBalakrishnanNeg_le (γ := 0) hα0 (by linarith)
        ENNReal.toReal_nonneg hu hgrad x ht
      rw [show (1 - (0 : ℝ) - α) / 2 = (1 - α) / 2 by ring,
        show (1 - (0 : ℝ)) / 2 = 1 / 2 by ring,
        show ((0 : ℝ) + α - 1) / 2 = (α - 1) / 2 by ring] at hnb
      rw [spatialGradNormSq_def]
      refine (pow_le_pow_left₀ (norm_nonneg _) hnb 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (t ^ ((α - 1) / 2)) 2, ← Real.rpow_mul ht.le]
      congr 2; push_cast; ring
    have hinner (x : E) : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanNeg α u) x t) ≤
        ENNReal.ofReal ((K_G * A) ^ 2) * ENNReal.ofReal (r ^ (2 * α) / α) := by
      calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
                ENNReal.ofReal ((K_G * A) ^ 2) * ENNReal.ofReal (t ^ (α - 1)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hpt x ht.1)
        _ = ENNReal.ofReal ((K_G * A) ^ 2) *
              ENNReal.ofReal ((r ^ 2) ^ (α - 1 + 1) / (α - 1 + 1)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_Ioo_rpow_cbf (by linarith) (sq_pos_of_pos hr)]
        _ = _ := by
            congr 2
            rw [show α - 1 + 1 = α by ring, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
            push_cast; ring
    have hA_sq : ENNReal.ofReal (A ^ 2) ≤
        ENNReal.ofReal (C_CB ^ 2) * scaledCaloricCarlesonSeminorm α u ^ 2 := by
      have h := pow_le_pow_left' hCB_le 2
      rwa [mul_pow, ← ENNReal.ofReal_toReal hCB_lt.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_pow hCCB.le] at h
    calc ENNReal.ofReal (r ^ (-(2 * α + n))) * ∫⁻ x in ball x₀ r,
          ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
            ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanNeg α u) x t)
      _ ≤ ENNReal.ofReal (r ^ (-(2 * α + n))) *
            (ENNReal.ofReal ((K_G * A) ^ 2) * ENNReal.ofReal (r ^ (2 * α) / α) *
              volume (ball x₀ r)) := by
          refine mul_le_mul_right ((setLIntegral_mono' measurableSet_ball
            fun x _ ↦ hinner x).trans_eq (setLIntegral_const _ _)) _
      _ = ENNReal.ofReal (K_G ^ 2 * (ω / α)) * ENNReal.ofReal (A ^ 2) := by
          rw [Measure.addHaar_ball_of_pos volume x₀ hr, ← Real.rpow_natCast r (finrank ℝ E),
            ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
            ← measureReal_def, ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hrp : r ^ (-(2 * α + n)) * r ^ (2 * α) * r ^ n = 1 := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr,
              show -(2 * α + n) + 2 * α + n = 0 by ring, Real.rpow_zero]
          dsimp only [ω]
          calc r ^ (-(2 * α + n)) * ((K_G * A) ^ 2 * (r ^ (2 * α) / α) * (r ^ n *
                volume.real (ball (0 : E) 1)))
            _ = K_G ^ 2 * (volume.real (ball (0 : E) 1) / α) *
                  (r ^ (-(2 * α + n)) * r ^ (2 * α) * r ^ n) * A ^ 2 := by ring
            _ = _ := by rw [hrp, mul_one]
      _ ≤ ENNReal.ofReal (C ^ 2) * scaledCaloricCarlesonSeminorm α u ^ 2 := by
          refine (mul_le_mul_right hA_sq _).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp [C]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  rwa [ennrpow_sq_half_cbf, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_cbf,
    ofReal_rpow_half_eq_sqrt_cbf (sq_nonneg C), Real.sqrt_sq (by positivity)] at h

private lemma caloricBalakrishnanSeminorm_le_of_neg [Nontrivial E] {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      caloricBalakrishnanSeminorm (-β) u ≤
        ENNReal.ofReal C * scaledCaloricCarlesonSeminorm (-β) u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C_CB, hCCB, hCB_le_all⟩ :=
    caloricBlochSeminorm_le_of_scaledCaloricCarlesonSeminorm (E := E) (-β)
  obtain ⟨C_box, hCbox, hbox_all⟩ := spatialGradNormSq_timeDeriv_le_cylinder (E := E)
  obtain ⟨C_d, hCd, hdt_grad⟩ := norm_spatialGrad_timeDeriv_le_of_grad_bound (E := E) (γ := 0)
  have hG : 0 < Real.Gamma (1 - β / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h1mβ : 0 < 1 - β / 2 := by linarith
  set C_ton : ℝ := ω * (3 / 2 : ℝ) ^ n * ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 + β)) * (3 : ℝ) ^ (n - 2 * β)
  set K_p : ℝ := C_box * (2 : ℝ) ^ (n + 6)
  set C_sq : ℝ := (Real.Gamma (1 - β / 2))⁻¹ ^ 2 * 3 *
    ((((1 - β / 2)⁻¹ ^ 2 + 4) * K_p * C_ton) + (2 * C_d / (1 + β)) ^ 2 * ω * C_CB ^ 2)
  have hC_sq : 0 < C_sq := by positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq, fun {u} hu ↦ ?_⟩
  by_cases htop : scaledCaloricCarlesonSeminorm (-β) u = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hC_sq)).ne']; exact le_top
  have hCB_le := hCB_le_all hu
  have hCB_lt : caloricBlochSeminorm u < ⊤ :=
    hCB_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop))
  set A : ℝ := (caloricBlochSeminorm u).toReal
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ A * τ ^ (((0 : ℝ) - 1) / 2) := fun y {τ} hτ ↦ by
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hCB_lt.ne).mp
      (le_caloricBlochSeminorm (u := u) y hτ)
    rw [spatialGradNormSq_def, Real.sqrt_sq (norm_nonneg _)] at h1
    have hpow : τ ^ (((0 : ℝ) - 1) / 2) = (Real.sqrt τ)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]; congr 1; ring
    rw [hpow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hτ)).mpr (by linarith)
  set w : E → ℝ → ℝ := fun y τ ↦ deriv (fun σ ↦ u y σ) τ
  have hw_cal : IsCaloricOnUpperHalfSpace w :=
    isCaloricOnUpperHalfSpace_timeDeriv_of_grad_bound (γ := 0) ENNReal.toReal_nonneg hu hgrad
  set B : E → ℝ → ℝ≥0∞ := fun x s ↦
    ∫⁻ y in ball x (3 * Real.sqrt s / 2), ∫⁻ σ in Ioo (s / 2) (2 * s),
      ENNReal.ofReal (spatialGradNormSq u y σ)
  have hbox_pt (x : E) {t s ρ : ℝ} (hρ : 0 < ρ) (hρts : 2 * ρ ^ 2 < t + s)
      (hsub : Ioo (t + s - 2 * ρ ^ 2) (t + s) ⊆ Ioo (2 * ρ ^ 2) (8 * ρ ^ 2)) :
      ENNReal.ofReal (‖fderiv ℝ (fun z ↦ w z (t + s)) x‖ ^ 2) ≤
        ENNReal.ofReal (C_box * ρ ^ (-(n + 6))) * B x (4 * ρ ^ 2) := by
    have h1 := hbox_all hu hw_cal x hρ hρts
    rw [spatialGradNormSq_def] at h1
    refine h1.trans (mul_le_mul_right ?_ _)
    dsimp only [B]
    have hsq : 3 * Real.sqrt (4 * ρ ^ 2) / 2 = 3 * ρ := by
      rw [show 4 * ρ ^ 2 = (2 * ρ) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
    rw [hsq, show 4 * ρ ^ 2 / 2 = 2 * ρ ^ 2 by ring, show 2 * (4 * ρ ^ 2) = 8 * ρ ^ 2 by ring]
    exact setLIntegral_mono' measurableSet_ball fun y _ ↦ lintegral_mono_set hsub
  suffices hsq : caloricBalakrishnanSeminorm (-β) u ^ 2 ≤
      ENNReal.ofReal C_sq * scaledCaloricCarlesonSeminorm (-β) u ^ 2 by
    have h := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ennrpow_sq_half_cbf, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_cbf,
      ofReal_rpow_half_eq_sqrt_cbf hC_sq.le] at h
  rw [caloricBalakrishnanSeminorm_def, caloricBalakrishnanOp_neg (neg_lt_zero.mpr hβ0), neg_neg,
    caloricCarlesonSeminorm_sq_le_iff]
  intro x₀ r hr
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hneg_norm (x : E) {τ : ℝ} :
      ‖fderiv ℝ (fun z ↦ -(w z τ)) x‖ = ‖fderiv ℝ (fun z ↦ w z τ) x‖ := by
    have h1 : (fun z ↦ -(w z τ)) = -(fun z ↦ w z τ) := rfl
    rw [h1, fderiv_neg, norm_neg]
  have hpt_split (x : E) {t : ℝ} (ht0 : 0 < t) (htr : t < r ^ 2) :
      ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanPos β u) x t) ≤
        ENNReal.ofReal ((Real.Gamma (1 - β / 2))⁻¹ ^ 2 * 3) *
          (ENNReal.ofReal ((1 - β / 2)⁻¹ ^ 2 * K_p) *
              (ENNReal.ofReal (t ^ (-(n / 2 + 1 + β))) * B x t) +
            (∫⁻ s in Ioo t (r ^ 2), ENNReal.ofReal (s ^ (-(β / 2)) *
              ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖)) ^ 2 +
            ENNReal.ofReal ((2 * C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β))) := by
    have hfd := (hasFDerivAt_caloricBalakrishnanPos_spatial (β := β) (γ := 0) (by linarith)
      (by linarith) ENNReal.toReal_nonneg hu hgrad x ht0).2.fderiv
    have hnorm_le : ‖fderiv ℝ (fun y ↦ caloricBalakrishnanPos β u y t) x‖ ≤
        (Real.Gamma (1 - β / 2))⁻¹ * ∫ s in Ioi (0 : ℝ),
          s ^ (-(β / 2)) * ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖ := by
      rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG.le)]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
        (inv_nonneg.mpr hG.le)
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _), hneg_norm]
    have hlin_le : ENNReal.ofReal ‖fderiv ℝ (fun y ↦ caloricBalakrishnanPos β u y t) x‖ ≤
        ENNReal.ofReal (Real.Gamma (1 - β / 2))⁻¹ *
          ((∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-(β / 2)) *
              ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖)) +
            (∫⁻ s in Ioo t (r ^ 2), ENNReal.ofReal (s ^ (-(β / 2)) *
              ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖)) +
            (∫⁻ s in Ici (r ^ 2), ENNReal.ofReal (s ^ (-(β / 2)) *
              ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖))) := by
      refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
      refine mul_le_mul_right ?_ _
      have hint_to_lin : ENNReal.ofReal (∫ s in Ioi (0 : ℝ),
            s ^ (-(β / 2)) * ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖) ≤
          ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (s ^ (-(β / 2)) * ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖) := by
        calc _ ≤ ‖∫ s in Ioi (0 : ℝ),
                s ^ (-(β / 2)) * ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖‖ₑ := by
              rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
          _ ≤ ∫⁻ s in Ioi (0 : ℝ),
                ‖s ^ (-(β / 2)) * ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
          _ = _ := setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
              Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _)
                (norm_nonneg _))
      refine hint_to_lin.trans ?_
      have hcov : Ioi (0 : ℝ) ⊆ Ioo 0 t ∪ Ioo t (r ^ 2) ∪ Ici (r ^ 2) ∪ {t} := fun s hs ↦ by
        rcases lt_trichotomy s t with hlt | rfl | hgt
        · exact Or.inl (Or.inl (Or.inl ⟨hs, hlt⟩))
        · exact Or.inr rfl
        · rcases lt_or_ge s (r ^ 2) with hsr | hrs
          · exact Or.inl (Or.inl (Or.inr ⟨hgt, hsr⟩))
          · exact Or.inl (Or.inr hrs)
      calc _ ≤ ∫⁻ s in Ioo 0 t ∪ Ioo t (r ^ 2) ∪ Ici (r ^ 2) ∪ {t}, _ := lintegral_mono_set hcov
        _ ≤ _ := by
            refine (lintegral_union_le _ _ _).trans ?_
            rw [lintegral_singleton, Real.volume_singleton, mul_zero, add_zero]
            exact (lintegral_union_le _ _ _).trans
              (add_le_add_left (lintegral_union_le _ _ _) _)
    have hsq_le := pow_le_pow_left' hlin_le 2
    rw [← ENNReal.ofReal_pow (norm_nonneg _), mul_pow,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hG.le)] at hsq_le
    -- Piece 1: `s ∈ (0, t)`, take `ρ = √t / 2` so `4 ρ² = t`
    have hI1 : (∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-(β / 2)) *
          ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖)) ^ 2 ≤
        ENNReal.ofReal ((1 - β / 2)⁻¹ ^ 2 * K_p) *
          (ENNReal.ofReal (t ^ (-(n / 2 + 1 + β))) * B x t) := by
      set ρt : ℝ := Real.sqrt t / 2
      have hρt : 0 < ρt := by dsimp [ρt]; positivity
      have hρt2 : 4 * ρt ^ 2 = t := by
        dsimp [ρt]; rw [div_pow, Real.sq_sqrt ht0.le]; ring
      have hM : ∀ s ∈ Ioo (0 : ℝ) t,
          ENNReal.ofReal ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖ ≤
            (ENNReal.ofReal (C_box * ρt ^ (-(n + 6))) * B x t) ^ (1 / 2 : ℝ) := fun s hs ↦ by
        have h1 := hbox_pt x (t := t) (s := s) (ρ := ρt) hρt (by linarith [hρt2, hs.1])
          (fun σ hσ ↦ ⟨by linarith [hρt2, hs.1, hσ.1], by linarith [hρt2, hs.2, hσ.2]⟩)
        rw [hρt2] at h1
        have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / 2)
        rwa [ENNReal.ofReal_pow (norm_nonneg _), ennrpow_sq_half_cbf] at h2
      have hlin1 : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-(β / 2)) *
            ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖) ≤
          ENNReal.ofReal (t ^ (1 - β / 2) / (1 - β / 2)) *
            (ENNReal.ofReal (C_box * ρt ^ (-(n + 6))) * B x t) ^ (1 / 2 : ℝ) := by
        calc _ ≤ ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-(β / 2))) *
                  (ENNReal.ofReal (C_box * ρt ^ (-(n + 6))) * B x t) ^ (1 / 2 : ℝ) := by
              refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
              exact mul_le_mul_right (hM s hs) _
          _ = (∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-(β / 2)))) * _ :=
              lintegral_mul_const'' _ ((measurable_id.pow_const _).ennreal_ofReal.aemeasurable)
          _ = _ := by
              rw [lintegral_Ioo_rpow_cbf (by linarith) ht0, show -(β / 2) + 1 = 1 - β / 2 by ring]
      refine (pow_le_pow_left' hlin1 2).trans_eq ?_
      rw [mul_pow,
        show ((ENNReal.ofReal (C_box * ρt ^ (-(n + 6))) * B x t) ^ (1 / 2 : ℝ)) ^ 2 =
          ENNReal.ofReal (C_box * ρt ^ (-(n + 6))) * B x t by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num,
        ← ENNReal.ofReal_pow (div_nonneg (Real.rpow_nonneg ht0.le _) h1mβ.le), ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc (ENNReal.ofReal _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hρp : ρt ^ (-(n + 6)) = (2 : ℝ) ^ (n + 6) * t ^ (-((n + 6) / 2)) := by
        dsimp [ρt]
        rw [Real.div_rpow (Real.sqrt_nonneg t) zero_le_two, Real.sqrt_eq_rpow,
          ← Real.rpow_mul ht0.le, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
        congr 2; ring
      have htp : (t ^ (1 - β / 2)) ^ 2 * t ^ (-((n + 6) / 2)) = t ^ (-(n / 2 + 1 + β)) := by
        rw [← Real.rpow_natCast (t ^ (1 - β / 2)) 2, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
        congr 1; push_cast; ring
      rw [hρp]; dsimp [K_p]
      calc (t ^ (1 - β / 2) / (1 - β / 2)) ^ 2 *
            (C_box * ((2 : ℝ) ^ (n + 6) * t ^ (-((n + 6) / 2))))
        _ = (1 - β / 2)⁻¹ ^ 2 * (C_box * (2 : ℝ) ^ (n + 6)) *
              ((t ^ (1 - β / 2)) ^ 2 * t ^ (-((n + 6) / 2))) := by ring
        _ = _ := by rw [htp]
    -- Piece 3: `s ∈ [r², ∞)`, pointwise `‖∇_x w(x, t + s)‖ ≤ C_d * A * s^{-3/2}`
    have hI3 : (∫⁻ s in Ici (r ^ 2), ENNReal.ofReal (s ^ (-(β / 2)) *
          ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖)) ^ 2 ≤
        ENNReal.ofReal ((2 * C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β)) := by
      have hlin3 : ∫⁻ s in Ici (r ^ 2), ENNReal.ofReal (s ^ (-(β / 2)) *
            ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖) ≤
          ENNReal.ofReal (2 * C_d * A / (1 + β) * r ^ (-1 - β)) := by
        calc _ ≤ ∫⁻ s in Ici (r ^ 2), ENNReal.ofReal (C_d * A) *
                  ENNReal.ofReal (s ^ (-(β / 2) - 3 / 2)) := by
              refine setLIntegral_mono' measurableSet_Ici fun s hs ↦ ?_
              have hs0 : 0 < s := lt_of_lt_of_le hr2 hs
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hbd := hdt_grad ENNReal.toReal_nonneg hu hgrad x (show 0 < t + s by linarith)
              rw [show (((0 : ℝ) - 2) - 1) / 2 = -(3 / 2 : ℝ) by ring] at hbd
              have hts : (t + s) ^ (-(3 / 2 : ℝ)) ≤ s ^ (-(3 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by norm_num)
              have hsp : s ^ (-(β / 2)) * s ^ (-(3 / 2 : ℝ)) = s ^ (-(β / 2) - 3 / 2) := by
                rw [← Real.rpow_add hs0, sub_eq_add_neg]
              calc s ^ (-(β / 2)) * ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖
                _ ≤ s ^ (-(β / 2)) * (C_d * A * s ^ (-(3 / 2 : ℝ))) :=
                    mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hts
                      (by positivity))) (Real.rpow_nonneg hs0.le _)
                _ = C_d * A * (s ^ (-(β / 2)) * s ^ (-(3 / 2 : ℝ))) := by ring
                _ = _ := by rw [hsp]
          _ = ENNReal.ofReal (C_d * A) *
                ENNReal.ofReal ((r ^ 2) ^ (-(β / 2) - 3 / 2 + 1) / (-(-(β / 2) - 3 / 2 + 1))) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_Ici_rpow_cbf (by linarith) hr2]
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [show -(β / 2) - 3 / 2 + 1 = -(1 + β) / 2 by ring,
                show -(-(1 + β) / 2) = (1 + β) / 2 by ring,
                ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
                show ((2 : ℕ) : ℝ) * (-(1 + β) / 2) = -1 - β by push_cast; ring]
              have h1β : (1 + β : ℝ) ≠ 0 := by linarith
              field_simp [h1β]
      refine (pow_le_pow_left' hlin3 2).trans_eq ?_
      rw [← ENNReal.ofReal_pow (by positivity)]
      congr 1
      rw [mul_pow, ← Real.rpow_natCast (r ^ (-1 - β)) 2, ← Real.rpow_mul hr.le]
      congr 2; push_cast; ring
    rw [spatialGradNormSq_def]
    calc ENNReal.ofReal (‖fderiv ℝ (fun y ↦ caloricBalakrishnanPos β u y t) x‖ ^ 2)
      _ ≤ ENNReal.ofReal ((Real.Gamma (1 - β / 2))⁻¹ ^ 2) *
            (3 * ((∫⁻ s in Ioo (0 : ℝ) t, _) ^ 2 + (∫⁻ s in Ioo t (r ^ 2), _) ^ 2 +
              (∫⁻ s in Ici (r ^ 2), _) ^ 2)) :=
          hsq_le.trans (mul_le_mul_right (add_three_sq_le_cbf _ _ _) _)
      _ = ENNReal.ofReal ((Real.Gamma (1 - β / 2))⁻¹ ^ 2 * 3) * _ := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_ofNat, mul_assoc]
      _ ≤ _ := mul_le_mul_right (add_le_add (add_le_add hI1 le_rfl) hI3) _
  -- Piece 2: Cauchy–Schwarz on `s ∈ (t, r²)` with `s^{-3/4} * s^{3/4 - β/2}`
  have hB_prod_meas : Measurable (fun p : E × ℝ ↦ B p.1 p.2) := measurable_parabolic_box_integral hu
  have hcs (x : E) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (r ^ 2)) :
      (∫⁻ s in Ioo t (r ^ 2), ENNReal.ofReal (s ^ (-(β / 2)) *
            ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖)) ^ 2 ≤
        ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ)) *
          ∫⁻ s in Ioo t (r ^ 2), ENNReal.ofReal (K_p * s ^ (-(n / 2 + 3 / 2 + β))) * B x s := by
    set f_cs : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (-3 / 4 : ℝ))
    set g_cs : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (3 / 4 - β / 2)) *
      (ENNReal.ofReal (K_p * s ^ (-((n + 6) / 2))) * B x s) ^ (1 / 2 : ℝ)
    have hf_meas : Measurable f_cs := (measurable_id.pow_const _).ennreal_ofReal
    have hg_meas : Measurable g_cs :=
      ((measurable_id.pow_const _).ennreal_ofReal).mul
        ((((measurable_id.pow_const _).const_mul K_p).ennreal_ofReal.mul
          (hB_prod_meas.comp (measurable_const.prodMk measurable_id))).pow_const _)
    have hpt_cs : ∀ s ∈ Ioo t (r ^ 2),
        ENNReal.ofReal (s ^ (-(β / 2)) * ‖fderiv ℝ (fun z ↦ w z (t + s)) x‖) ≤ f_cs s * g_cs s := by
      intro s hs
      have hs0 : 0 < s := lt_trans ht.1 hs.1
      set ρs : ℝ := Real.sqrt s / 2
      have hρs : 0 < ρs := by dsimp [ρs]; positivity
      have hρs2 : 4 * ρs ^ 2 = s := by
        dsimp [ρs]; rw [div_pow, Real.sq_sqrt hs0.le]; ring
      have h1 := hbox_pt x (t := t) (s := s) (ρ := ρs) hρs (by linarith [hρs2, ht.1])
        (fun σ hσ ↦ ⟨by linarith [hρs2, ht.1, hσ.1], by linarith [hρs2, hs.1, hσ.2]⟩)
      have hρp : C_box * ρs ^ (-(n + 6)) = K_p * s ^ (-((n + 6) / 2)) := by
        dsimp [ρs, K_p]
        rw [Real.div_rpow (Real.sqrt_nonneg s) zero_le_two, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hs0.le, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_neg]
        have : (1 / 2 : ℝ) * -(n + 6) = -((n + 6) / 2) := by ring
        rw [this]; ring
      rw [hρs2, hρp] at h1
      have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [ENNReal.ofReal_pow (norm_nonneg _), ennrpow_sq_half_cbf] at h2
      dsimp only [f_cs, g_cs]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), ← Real.rpow_add hs0,
        show (-3 / 4 : ℝ) + (3 / 4 - β / 2) = -(β / 2) by ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
      exact mul_le_mul_right h2 _
    have hcs1 := lintegral_mul_sq_le_cbf (volume.restrict (Ioo t (r ^ 2)))
      hf_meas.aemeasurable hg_meas.aemeasurable
    have hf2 : ∫⁻ s in Ioo t (r ^ 2), f_cs s ^ 2 ≤ ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ)) := by
      calc _ ≤ ∫⁻ s in Ici t, f_cs s ^ 2 :=
            lintegral_mono_set (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)
        _ = ∫⁻ s in Ici t, ENNReal.ofReal (s ^ (-3 / 2 : ℝ)) := by
            refine setLIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
            have hs0 : 0 < s := lt_of_lt_of_le ht.1 hs
            dsimp [f_cs]; rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs0.le _),
              ← Real.rpow_natCast (s ^ (-3 / 4 : ℝ)) 2, ← Real.rpow_mul hs0.le]
            congr 2; push_cast; ring
        _ = _ := by
            rw [lintegral_Ici_rpow_cbf (by norm_num) ht.1]
            congr 1; norm_num; ring
    have hg2 : ∫⁻ s in Ioo t (r ^ 2), g_cs s ^ 2 =
        ∫⁻ s in Ioo t (r ^ 2), ENNReal.ofReal (K_p * s ^ (-(n / 2 + 3 / 2 + β))) * B x s := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs0 : 0 < s := lt_trans ht.1 hs.1
      dsimp only [g_cs]
      rw [mul_pow, show ((ENNReal.ofReal (K_p * s ^ (-((n + 6) / 2))) * B x s) ^ (1 / 2 : ℝ)) ^ 2 =
          ENNReal.ofReal (K_p * s ^ (-((n + 6) / 2))) * B x s by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num,
        ← mul_assoc, ← ENNReal.ofReal_pow (Real.rpow_nonneg hs0.le _),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 2
      have hsp : (s ^ (3 / 4 - β / 2)) ^ 2 * s ^ (-((n + 6) / 2)) = s ^ (-(n / 2 + 3 / 2 + β)) := by
        rw [← Real.rpow_natCast (s ^ (3 / 4 - β / 2)) 2, ← Real.rpow_mul hs0.le,
          ← Real.rpow_add hs0]
        congr 1; push_cast; ring
      linear_combination K_p * hsp
    exact ((pow_le_pow_left' (setLIntegral_mono' measurableSet_Ioo hpt_cs) 2).trans hcs1).trans
      (hg2 ▸ mul_le_mul_left hf2 _)
  have hI2_swap (x : E) : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ)) *
        (∫⁻ s in Ioo t (r ^ 2), ENNReal.ofReal (K_p * s ^ (-(n / 2 + 3 / 2 + β))) * B x s) =
      ENNReal.ofReal (4 * K_p) *
        ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (s ^ (-(n / 2 + 1 + β))) * B x s := by
    set M : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (K_p * s ^ (-(n / 2 + 3 / 2 + β))) * B x s
    have hM_meas : Measurable M :=
      (((measurable_id.pow_const _).const_mul K_p).ennreal_ofReal).mul
        (hB_prod_meas.comp (measurable_const.prodMk measurable_id))
    have hts_meas : Measurable (fun p : ℝ × ℝ ↦ (Ioo p.1 (r ^ 2)).indicator
        (fun s ↦ ENNReal.ofReal (2 * p.1 ^ (-1 / 2 : ℝ)) * M s) p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < r ^ 2} :=
        (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const)
      have hrew : (fun p : ℝ × ℝ ↦ (Ioo p.1 (r ^ 2)).indicator
            (fun s ↦ ENNReal.ofReal (2 * p.1 ^ (-1 / 2 : ℝ)) * M s) p.2) =
          {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < r ^ 2}.indicator
            (fun p ↦ ENNReal.ofReal (2 * p.1 ^ (-1 / 2 : ℝ)) * M p.2) := by
        ext p; by_cases hp : p.1 < p.2 ∧ p.2 < r ^ 2 <;> simp [hp]
      rw [hrew]
      exact ((((measurable_fst.pow_const _).const_mul 2).ennreal_ofReal).mul
        (hM_meas.comp measurable_snd)).indicator hset
    have h1 : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ)) *
          ∫⁻ s in Ioo t (r ^ 2), M s =
        ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ s in Ioo (0 : ℝ) (r ^ 2),
          (Ioo t (r ^ 2)).indicator (fun s ↦ ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ)) * M s) s := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Ioo (s := Ioo t (r ^ 2)),
        ← lintegral_indicator measurableSet_Ioo (s := Ioo 0 (r ^ 2))]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo t (r ^ 2)
      · simp [hs, show s ∈ Ioo 0 (r ^ 2) from ⟨lt_trans ht.1 hs.1, hs.2⟩]
      · by_cases hs' : s ∈ Ioo 0 (r ^ 2) <;> simp [hs, hs']
    rw [h1, lintegral_lintegral_swap hts_meas.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h2 : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          (Ioo t (r ^ 2)).indicator (fun τ ↦ ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ)) * M τ) s =
        ∫⁻ t in Ioo (0 : ℝ) s, ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ)) * M s := by
      rw [← lintegral_indicator measurableSet_Ioo (s := Ioo 0 (r ^ 2)),
        ← lintegral_indicator measurableSet_Ioo (s := Ioo 0 s)]
      refine lintegral_congr fun t ↦ ?_
      by_cases hts : t ∈ Ioo 0 s
      · simp [hts, show t ∈ Ioo 0 (r ^ 2) from ⟨hts.1, lt_trans hts.2 hs.2⟩,
          show s ∈ Ioo t (r ^ 2) from ⟨hts.2, hs.2⟩]
      · by_cases htr : t ∈ Ioo 0 (r ^ 2)
        · simp [hts, htr, show s ∉ Ioo t (r ^ 2) from fun h ↦ hts ⟨htr.1, h.1⟩]
        · simp [hts, htr]
    have hhm : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ)))
        (volume.restrict (Ioo 0 s)) :=
      (((measurable_id.pow_const _).const_mul 2).ennreal_ofReal).aemeasurable
    rw [h2, lintegral_mul_const'' (M s) hhm,
      show (fun t : ℝ ↦ ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ))) =
        fun t ↦ ENNReal.ofReal 2 * ENNReal.ofReal (t ^ (-1 / 2 : ℝ)) from
        funext fun t ↦ ENNReal.ofReal_mul zero_le_two,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow_cbf (by norm_num) hs.1]
    dsimp only [M]
    have hs0 : 0 < s := hs.1
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      ← mul_assoc (ENNReal.ofReal 2 * _), ← mul_assoc (ENNReal.ofReal (4 * K_p)),
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hsp : s ^ (1 / 2 : ℝ) * s ^ (-(n / 2 + 3 / 2 + β)) = s ^ (-(n / 2 + 1 + β)) := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    linear_combination (4 * K_p) * hsp
  have hton := tonelli_box_scaledCaloricCarleson hβ0 hu x₀ hr
  have hI3_box : ∫⁻ _ in ball x₀ r, ∫⁻ _ in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal ((2 * C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β)) ≤
      ENNReal.ofReal ((2 * C_d / (1 + β)) ^ 2 * ω * C_CB ^ 2 * r ^ (n - 2 * β)) *
        scaledCaloricCarlesonSeminorm (-β) u ^ 2 := by
    rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioo, sub_zero,
      Measure.addHaar_ball_of_pos volume x₀ hr, ← Real.rpow_natCast r (finrank ℝ E),
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
      ← measureReal_def]
    have hA_sq : ENNReal.ofReal (A ^ 2) ≤
        ENNReal.ofReal (C_CB ^ 2) * scaledCaloricCarlesonSeminorm (-β) u ^ 2 := by
      have h := pow_le_pow_left' hCB_le 2
      rwa [mul_pow, ← ENNReal.ofReal_toReal hCB_lt.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_pow hCCB.le] at h
    calc ENNReal.ofReal ((2 * C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β)) * ENNReal.ofReal (r ^ 2) *
          (ENNReal.ofReal (r ^ n) * ENNReal.ofReal ω)
      _ = ENNReal.ofReal ((2 * C_d / (1 + β)) ^ 2 * ω * r ^ (n - 2 * β)) *
            ENNReal.ofReal (A ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hrp : r ^ (-2 - 2 * β) * r ^ 2 * r ^ n = r ^ (n - 2 * β) := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr, ← Real.rpow_add hr]
            congr 1; push_cast; ring
          calc (2 * C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * r ^ 2 * (r ^ n * ω)
            _ = (2 * C_d / (1 + β)) ^ 2 * ω * (r ^ (-2 - 2 * β) * r ^ 2 * r ^ n) * A ^ 2 := by ring
            _ = _ := by rw [hrp]
      _ ≤ _ := (mul_le_mul_right hA_sq _).trans_eq (by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring)
  have hterm1_meas : Measurable (fun p : E × ℝ ↦
      ENNReal.ofReal (p.2 ^ (-(n / 2 + 1 + β))) * B p.1 p.2) :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul hB_prod_meas
  have hbox_sum : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanPos β u) x t) ≤
      ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * scaledCaloricCarlesonSeminorm (-β) u ^ 2 := by
    have hinner_x (x : E) : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanPos β u) x t) ≤
        ENNReal.ofReal ((Real.Gamma (1 - β / 2))⁻¹ ^ 2 * 3) *
          (ENNReal.ofReal (((1 - β / 2)⁻¹ ^ 2 + 4) * K_p) *
              (∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (t ^ (-(n / 2 + 1 + β))) * B x t) +
            ∫⁻ _ in Ioo (0 : ℝ) (r ^ 2),
              ENNReal.ofReal ((2 * C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β))) := by
      have hm1 : Measurable (fun t : ℝ ↦
          ENNReal.ofReal ((1 - β / 2)⁻¹ ^ 2 * K_p) *
            (ENNReal.ofReal (t ^ (-(n / 2 + 1 + β))) * B x t)) :=
        measurable_const.mul (hterm1_meas.comp (measurable_const.prodMk measurable_id))
      calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal ((Real.Gamma (1 - β / 2))⁻¹ ^ 2 * 3) *
            (ENNReal.ofReal ((1 - β / 2)⁻¹ ^ 2 * K_p) *
                (ENNReal.ofReal (t ^ (-(n / 2 + 1 + β))) * B x t) +
              (ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ)) *
                ∫⁻ s in Ioo t (r ^ 2), ENNReal.ofReal (K_p * s ^ (-(n / 2 + 3 / 2 + β))) * B x s) +
              ENNReal.ofReal ((2 * C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β))) :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦
              (hpt_split x ht.1 ht.2).trans (mul_le_mul_right
                (add_le_add_left (add_le_add_right (hcs x t ht) _) _) _)
        _ = ENNReal.ofReal ((Real.Gamma (1 - β / 2))⁻¹ ^ 2 * 3) *
              ((∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
                  ENNReal.ofReal ((1 - β / 2)⁻¹ ^ 2 * K_p) *
                    (ENNReal.ofReal (t ^ (-(n / 2 + 1 + β))) * B x t)) +
                (∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (2 * t ^ (-1 / 2 : ℝ)) *
                  ∫⁻ s in Ioo t (r ^ 2),
                    ENNReal.ofReal (K_p * s ^ (-(n / 2 + 3 / 2 + β))) * B x s) +
                ∫⁻ _ in Ioo (0 : ℝ) (r ^ 2),
                  ENNReal.ofReal ((2 * C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_right _ measurable_const, lintegral_add_left hm1]
        _ = _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI2_swap x, ← add_mul,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            have hcoeff_eq : (1 - β / 2)⁻¹ ^ 2 * K_p + 4 * K_p =
                ((1 - β / 2)⁻¹ ^ 2 + 4) * K_p := by ring
            rw [hcoeff_eq]
    calc _ ≤ ∫⁻ x in ball x₀ r, ENNReal.ofReal ((Real.Gamma (1 - β / 2))⁻¹ ^ 2 * 3) *
          (ENNReal.ofReal (((1 - β / 2)⁻¹ ^ 2 + 4) * K_p) *
              (∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (t ^ (-(n / 2 + 1 + β))) * B x t) +
            ∫⁻ _ in Ioo (0 : ℝ) (r ^ 2),
              ENNReal.ofReal ((2 * C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β))) :=
          setLIntegral_mono' measurableSet_ball fun x _ ↦ hinner_x x
      _ = ENNReal.ofReal ((Real.Gamma (1 - β / 2))⁻¹ ^ 2 * 3) *
            (ENNReal.ofReal (((1 - β / 2)⁻¹ ^ 2 + 4) * K_p) *
                (∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
                  ENNReal.ofReal (t ^ (-(n / 2 + 1 + β))) * B x t) +
              ∫⁻ _ in ball x₀ r, ∫⁻ _ in Ioo (0 : ℝ) (r ^ 2),
                ENNReal.ofReal ((2 * C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ((Real.Gamma (1 - β / 2))⁻¹ ^ 2 * 3) *
            (ENNReal.ofReal (((1 - β / 2)⁻¹ ^ 2 + 4) * K_p) *
                (ENNReal.ofReal (C_ton * r ^ (n - 2 * β)) *
                  scaledCaloricCarlesonSeminorm (-β) u ^ 2) +
              ENNReal.ofReal ((2 * C_d / (1 + β)) ^ 2 * ω * C_CB ^ 2 * r ^ (n - 2 * β)) *
                scaledCaloricCarlesonSeminorm (-β) u ^ 2) :=
          mul_le_mul_right (add_le_add (mul_le_mul_right hton _) hI3_box) _
      _ = _ := by
          rw [← mul_assoc (ENNReal.ofReal (((1 - β / 2)⁻¹ ^ 2 + 4) * K_p)), ← add_mul,
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp [C_sq]; ring
  calc ENNReal.ofReal (r ^ (-(2 * -β + n))) * ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq (caloricBalakrishnanPos β u) x t)
    _ ≤ ENNReal.ofReal (r ^ (-(2 * -β + n))) *
          (ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * scaledCaloricCarlesonSeminorm (-β) u ^ 2) :=
        mul_le_mul_right hbox_sum _
    _ = ENNReal.ofReal C_sq * scaledCaloricCarlesonSeminorm (-β) u ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        congr 2
        have hrp : r ^ (-(2 * -β + n)) * r ^ (n - 2 * β) = 1 := by
          rw [← Real.rpow_add hr, show -(2 * -β + n) + (n - 2 * β) = 0 by ring, Real.rpow_zero]
        linear_combination C_sq * hrp

/-- **Forward parabolic Balakrishnan Carleson bound** (`\label{thm:uhc-caloric-trace}`(ii)):
for `α ∈ (-1, 1)`, there exists `C > 0` depending only on `(E, α)` such that for every caloric
function `u` on `E × (0, ∞)`,
`caloricBalakrishnanSeminorm α u ≤ ENNReal.ofReal C * scaledCaloricCarlesonSeminorm α u`. -/
theorem caloricBalakrishnanSeminorm_le_scaledCaloricCarlesonSeminorm [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      caloricBalakrishnanSeminorm α u ≤
        ENNReal.ofReal C * scaledCaloricCarlesonSeminorm α u := by
  by_cases hpos : 0 < α
  · exact caloricBalakrishnanSeminorm_le_of_pos hpos hα_lt
  · by_cases hneg : α < 0
    · have h := caloricBalakrishnanSeminorm_le_of_neg (E := E) (β := -α) (by linarith) (by linarith)
      rwa [neg_neg] at h
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0
      exact ⟨1, one_pos, fun {u} _ ↦ by simp [scaledCaloricCarlesonSeminorm_zero_param]⟩

end ForwardCarleson

end MeasureTheory
