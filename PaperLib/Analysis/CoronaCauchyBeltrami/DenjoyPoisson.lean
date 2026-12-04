module

public import PaperLib.Analysis.Complex.PoissonKernelUHP
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Garnett–Jones Denjoy Poisson Carleson Embedding Theorems

This module proves the localized Garnett–Jones Denjoy Poisson Carleson embedding theorem
(`Complex.Denjoy.denjoy_poisson_embedding_localized`) and the dyadic-ball shifted Poisson
potential embedding theorem (`Complex.Denjoy.denjoy_shifted_poisson_embedding`) on compact
subsets $E \subset \mathbb{R}$, building on the upper half-plane Poisson/Cauchy kernel and
$L^2$ boundary-value infrastructure from `PaperLib.Analysis.Complex.PoissonKernelUHP`.

## Main declarations

- `Complex.Denjoy.shiftedPoissonPotential`, `Complex.Denjoy.adjointKernelOp` and their `*_def`
  equational lemmas.
- `Complex.Denjoy.denjoy_poisson_embedding_localized`: localized Carleson embedding of the
  Poisson integral against $\int_{E \cap S} (h + \|H(h \mathbf{1}_E)\|)$.
- `Complex.Denjoy.denjoy_shifted_poisson_embedding`: dyadic-ball shifted Poisson potential
  embedding against $\int_E h + \int_E |T^*_\zeta h|$.
-/

open MeasureTheory Filter Topology Set Metric InnerProductSpace
open PaperLib.Analysis.Complex
open scoped ENNReal NNReal

namespace Complex.Denjoy

public section

noncomputable section

/-- Shifted Poisson potential
$\widetilde{\Phi}_\zeta(x) = \int \frac{\mathrm{Im}\, \zeta}{\|w - \zeta\| + \mathrm{Im}\, \zeta}
P_w(x)\,d\mu(w)$. -/
@[expose] def shiftedPoissonPotential (μ : Measure ℂ) (ζ : ℂ) (x : ℝ) : ℝ :=
  ∫ w, (ζ.im / (‖w - ζ‖ + ζ.im)) * poissonKernelUHP w x ∂μ

/-- Equational lemma for `Complex.Denjoy.shiftedPoissonPotential`. -/
theorem shiftedPoissonPotential_def (μ : Measure ℂ) (ζ : ℂ) (x : ℝ) :
    shiftedPoissonPotential μ ζ x =
      ∫ w, (ζ.im / (‖w - ζ‖ + ζ.im)) * poissonKernelUHP w x ∂μ := rfl

/-- Adjoint kernel operator on $E$ with basepoint $\zeta \in \mathbb{C}_+$. -/
@[expose] def adjointKernelOp (E : Set ℝ) (ζ : ℂ) (h : ℝ → ℝ)
    (hmem : MemLp (E.indicator fun t : ℝ ↦ (h t : ℂ)) 2 (volume : Measure ℝ))
    (t : ℝ) : ℝ :=
  (Real.pi / 2) * (hilbertTransform1D (hmem.toLp _) t).re -
    ((∫ x in E, h x) / 2) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))

/-- Equational lemma for `Complex.Denjoy.adjointKernelOp`. -/
theorem adjointKernelOp_def (E : Set ℝ) (ζ : ℂ) (h : ℝ → ℝ)
    (hmem : MemLp (E.indicator fun t : ℝ ↦ (h t : ℂ)) 2 (volume : Measure ℝ))
    (t : ℝ) :
    adjointKernelOp E ζ h hmem t =
      (Real.pi / 2) * (hilbertTransform1D (hmem.toLp _) t).re -
        ((∫ x in E, h x) / 2) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) := rfl

end

end

/-! ### Section 1: Garnett–Jones argument barrier and localized Poisson embedding (Theorem A) -/

private lemma denjoy_arg_upper_bound {z : ℂ} {a : ℝ} (hz : 0 < z.im) (ha : 0 < a)
    (h2a : 2 * a ≤ z.im) :
    0 < ((z - (a : ℂ)) / (z + (a : ℂ))).im ∧
    ((z - (a : ℂ)) / (z + (a : ℂ))).arg / Real.pi ≤ 4 * a / (Real.pi * z.im) := by
  set q : ℂ := (z - (a : ℂ)) / (z + (a : ℂ))
  have hden_pos : 0 < (z.re + a) ^ 2 + z.im ^ 2 := by positivity
  have hne : z + (a : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  have hq_re : q.re = (z.re ^ 2 + z.im ^ 2 - a ^ 2) / ((z.re + a) ^ 2 + z.im ^ 2) := by
    dsimp [q]; rw [Complex.div_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero, Complex.add_im, add_zero]
    ring
  have hq_im : q.im = (2 * a * z.im) / ((z.re + a) ^ 2 + z.im ^ 2) := by
    dsimp [q]; rw [Complex.div_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero, Complex.add_im, add_zero]
    ring
  have him_pos : 0 < q.im := by rw [hq_im]; positivity
  have hre_pos : 0 < q.re := by
    rw [hq_re]
    exact div_pos (by nlinarith [sq_nonneg z.re]) hden_pos
  have harg_nn : 0 ≤ q.arg := Complex.arg_nonneg_iff.2 him_pos.le
  have harg_lt : q.arg < Real.pi / 2 :=
    (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre_pos))).2
  refine ⟨him_pos, ?_⟩
  have hle_tan : q.arg ≤ q.im / q.re := by
    rw [← Complex.tan_arg q]; exact Real.le_tan harg_nn harg_lt
  have hratio : q.im / q.re ≤ 4 * a / z.im := by
    rw [hq_im, hq_re, div_div_div_cancel_right₀ hden_pos.ne']
    rw [div_le_div_iff₀ (by nlinarith [sq_nonneg z.re]) hz]
    have hsq : 4 * a ^ 2 ≤ z.im ^ 2 := by nlinarith
    nlinarith [sq_nonneg z.re, mul_pos ha hz]
  calc q.arg / Real.pi ≤ (4 * a / z.im) / Real.pi := by gcongr; exact hle_tan.trans hratio
    _ = 4 * a / (Real.pi * z.im) := by rw [div_div, mul_comm z.im Real.pi]

private lemma denjoy_arg_lower_eventually {z : ℕ → ℂ} {z₀ : ℂ} {a : ℝ}
    (ha : 0 < a) (hz₀ : ‖z₀‖ ≤ a / 2) (hlim : Tendsto z atTop (𝓝 z₀))
    (him : ∀ k : ℕ, 0 < (z k).im) :
    ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ≤ ((z k - (a : ℂ)) / (z k + (a : ℂ))).arg / Real.pi := by
  have hne₀ : z₀ + (a : ℂ) ≠ 0 := fun h ↦ by
    have h1 : ‖z₀‖ = a := by
      have h2 : z₀ = -(a : ℂ) := eq_neg_of_add_eq_zero_left h
      rw [h2, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le]
    linarith
  have hq₀_re : ((z₀ - (a : ℂ)) / (z₀ + (a : ℂ))).re < 0 := by
    rw [Complex.div_re]
    have hnum :
        ((z₀ - (a : ℂ)).re * (z₀ + (a : ℂ)).re + (z₀ - (a : ℂ)).im * (z₀ + (a : ℂ)).im) < 0 := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero, Complex.add_im, add_zero]
      have hsq : z₀.re ^ 2 + z₀.im ^ 2 ≤ (a / 2) ^ 2 := by
        have h1 : z₀.re ^ 2 + z₀.im ^ 2 = ‖z₀‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [h1]; nlinarith [norm_nonneg z₀]
      nlinarith
    have hden : 0 < Complex.normSq (z₀ + (a : ℂ)) := Complex.normSq_pos.2 hne₀
    have hrew : (z₀ - (a : ℂ)).re * (z₀ + (a : ℂ)).re / Complex.normSq (z₀ + (a : ℂ)) +
        (z₀ - (a : ℂ)).im * (z₀ + (a : ℂ)).im / Complex.normSq (z₀ + (a : ℂ)) =
        ((z₀ - (a : ℂ)).re * (z₀ + (a : ℂ)).re + (z₀ - (a : ℂ)).im * (z₀ + (a : ℂ)).im) /
          Complex.normSq (z₀ + (a : ℂ)) := by ring
    rw [hrew]; exact div_neg_of_neg_of_pos hnum hden
  have hq_lim : Tendsto (fun k : ℕ ↦ ((z k - (a : ℂ)) / (z k + (a : ℂ))).re) atTop
      (𝓝 ((z₀ - (a : ℂ)) / (z₀ + (a : ℂ))).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((hlim.sub tendsto_const_nhds).div (hlim.add tendsto_const_nhds) hne₀)
  filter_upwards [hq_lim.eventually (gt_mem_nhds hq₀_re)] with k hk
  set q := (z k - (a : ℂ)) / (z k + (a : ℂ))
  have hq_im : 0 < q.im := by
    dsimp [q]; rw [Complex.div_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero, Complex.add_im, add_zero]
    have hrew : (z k).im * ((z k).re + a) /
          (((z k).re + a) * ((z k).re + a) + (z k).im * (z k).im) -
        ((z k).re - a) * (z k).im /
          (((z k).re + a) * ((z k).re + a) + (z k).im * (z k).im) =
        (2 * a * (z k).im) / (((z k).re + a) ^ 2 + (z k).im ^ 2) := by ring
    rw [hrew]; have := him k; positivity
  have harg_nn : 0 ≤ q.arg := Complex.arg_nonneg_iff.2 hq_im.le
  have hge : Real.pi / 2 ≤ q.arg := by
    by_contra hlt
    have hlt' : q.arg < Real.pi / 2 := not_le.1 hlt
    have habs : |q.arg| < Real.pi / 2 := by rwa [abs_of_nonneg harg_nn]
    rcases Complex.abs_arg_lt_pi_div_two_iff.1 habs with hre | h0
    · linarith
    · rw [h0] at hq_im; simp at hq_im
  rw [le_div_iff₀ Real.pi_pos]
  linarith

private lemma integrableOn_h_of_memLp {E : Set ℝ} (hE : IsCompact E) {h : ℝ → ℝ}
    (hmem : MemLp (E.indicator fun t ↦ (h t : ℂ)) 2 (volume : Measure ℝ)) :
    IntegrableOn h E (volume : Measure ℝ) := by
  have hfin : volume E < ⊤ := hE.measure_lt_top
  have hrest : MemLp (fun t ↦ (h t : ℂ)) 2 (volume.restrict E) :=
    (memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).1 hmem
  have : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hfin⟩
  exact (hrest.integrable one_le_two).re

private lemma denjoy_poisson_embedding_localized_lintegral
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E S : Set ℝ), IsCompact E → MeasurableSet S →
        ∀ (μ : Measure ℂ) (M : ℝ), IsFiniteMeasure μ → IsCarlesonMeasureUHP μ M →
          (∀ᵐ w ∂μ, 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w ∧
            Set.Icc (w.re - (4 / (Real.pi * ε₁)) * w.im)
              (w.re + (4 / (Real.pi * ε₁)) * w.im) ⊆ S) →
          ∀ (h : ℝ → ℝ) (hmem : MemLp (E.indicator fun t ↦ (h t : ℂ)) 2 (volume : Measure ℝ)),
            (∀ x ∈ E, 0 ≤ h x) →
            ∫⁻ w, ENNReal.ofReal (∫ t in E, poissonKernelUHP w t * h t) ∂μ ≤
              ENNReal.ofReal
                (C * M * ∫ x in E ∩ S, (h x + ‖hilbertTransform1D (hmem.toLp _) x‖)) := by
  set K : ℝ := 4 / (Real.pi * ε₁)
  have hK_gt_one : 1 < K := by
    dsimp [K]
    rw [one_lt_div (by positivity : 0 < Real.pi * ε₁)]
    nlinarith [Real.pi_lt_four]
  have hK : 0 < K := by linarith
  set c : ℝ := ε₁ / (32 * (K ^ 2 + 1))
  have hc : 0 < c := by positivity
  refine ⟨40 * K / (Real.pi * ε₁ * c), by positivity, ?_⟩
  intro E S hE hS μ M hμ_fin hCarl hμ_ae h hmem hh_nn
  have hM : 0 ≤ M := ((isCarlesonMeasureUHP_def μ M).1 hCarl).1
  have hh_int : IntegrableOn h E (volume : Measure ℝ) := integrableOn_h_of_memLp hE hmem
  have hR_int :
      IntegrableOn (fun x ↦ h x + ‖hilbertTransform1D (hmem.toLp _) x‖) (E ∩ S) volume := by
    have hfin : volume (E ∩ S) < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_left) hE.measure_lt_top
    have : IsFiniteMeasure (volume.restrict (E ∩ S)) := ⟨by simpa using hfin⟩
    exact (hh_int.mono_set inter_subset_left).add
      (((Lp.memLp (hilbertTransform1D (hmem.toLp _))).restrict (E ∩ S)).integrable one_le_two).norm
  have hR_nn : 0 ≤ ∫ x in E ∩ S, (h x + ‖hilbertTransform1D (hmem.toLp _) x‖) :=
    setIntegral_nonneg (hE.measurableSet.inter hS) fun x hx ↦
      add_nonneg (hh_nn x hx.1) (norm_nonneg _)
  -- Degenerate case `∫ t in E, h t = 0`.
  by_cases hI : ∫ t in E, h t = 0
  · have hh0 : h =ᵐ[volume.restrict E] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' hE.measurableSet).2 (.of_forall hh_nn)) hh_int).1 hI
    have hzero : ∫⁻ w, ENNReal.ofReal (∫ t in E, poissonKernelUHP w t * h t) ∂μ = 0 := by
      have heq :
          (fun w : ℂ ↦ ENNReal.ofReal (∫ t in E, poissonKernelUHP w t * h t)) = fun _ ↦ 0 := by
        funext w
        have h0 : ∫ t in E, poissonKernelUHP w t * h t = 0 :=
          integral_eq_zero_of_ae (hh0.mono fun t ht ↦ by simp [ht])
        simp [h0]
      rw [heq, lintegral_zero]
    rw [hzero]; exact bot_le
  have hI_pos : 0 < ∫ t in E, h t :=
    lt_of_le_of_ne (setIntegral_nonneg hE.measurableSet hh_nn) (Ne.symm hI)
  -- Define Cauchy integral `F` on `ℂ_+`.
  let F : ℂ → ℂ := fun z ↦ (1 / Real.pi : ℂ) * ∫ t in E, (h t : ℂ) / ((t : ℂ) - z)
  have hF_int : ∀ z : ℂ, 0 < z.im → IntegrableOn (fun t : ℝ ↦ (h t : ℂ) / ((t : ℂ) - z)) E volume :=
    fun z hz ↦ by
      refine (hh_int.norm.const_mul z.im⁻¹).mono' ?_ ?_
      · have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h ↦ by
          have him := congrArg Complex.im h; simp at him; linarith
        have h1 : AEStronglyMeasurable (fun t : ℝ ↦ (h t : ℂ)) (volume.restrict E) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable hh_int.aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) (volume.restrict E) :=
          ((Complex.continuous_ofReal.sub continuous_const).inv₀ hne).aestronglyMeasurable
        have heq : (fun t : ℝ ↦ (h t : ℂ) / ((t : ℂ) - z)) =
            (fun t : ℝ ↦ (h t : ℂ)) * (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) := by
          ext t; simp [div_eq_mul_inv]
        rw [heq]; exact h1.mul h2
      · refine (ae_restrict_iff' hE.measurableSet).2 (.of_forall fun t _ ↦ ?_)
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
        have hge : z.im ≤ ‖(t : ℂ) - z‖ := by
          have h1 := Complex.abs_im_le_norm ((t : ℂ) - z)
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at h1
          exact h1
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hz hge) (abs_nonneg _)
  have hF_im : ∀ z : ℂ, 0 < z.im → (F z).im = ∫ t in E, poissonKernelUHP z t * h t := fun z hz ↦ by
    dsimp [F]
    rw [show ((1 / (Real.pi : ℂ)) * ∫ t in E, (h t : ℂ) / ((t : ℂ) - z)).im =
        (1 / Real.pi) * (∫ t in E, (h t : ℂ) / ((t : ℂ) - z)).im by
      rw [show (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]]
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hF_int z hz),
      ← integral_const_mul]
    refine setIntegral_congr_fun hE.measurableSet fun t _ ↦ ?_
    rw [Complex.imCLM_apply, Complex.div_im, Complex.normSq_apply]
    simp only [poissonKernelUHP_def, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, zero_sub, zero_mul, zero_div]
    have hsq : (t - z.re) * (t - z.re) + (-z.im) * (-z.im) = (z.re - t) ^ 2 + z.im ^ 2 := by ring
    rw [hsq]; ring
  have hF_im_pos : ∀ z : ℂ, 0 < z.im → 0 < (F z).im := fun z hz ↦ by
    rw [hF_im z hz]
    obtain ⟨R, hRE⟩ := hE.isBounded.subset_closedBall (0 : ℝ)
    set R' := max R 0
    have hden_le :
        ∀ t ∈ E, (z.re - t) ^ 2 + z.im ^ 2 ≤ (|z.re| + R') ^ 2 + z.im ^ 2 := fun t ht ↦ by
      have htR : |t| ≤ R' := le_trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hRE ht)
        (le_max_left _ _)
      have habs : |z.re - t| ≤ |z.re| + R' := (abs_sub z.re t).trans (by linarith)
      have hsq : (z.re - t) ^ 2 ≤ (|z.re| + R') ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (z.re - t)]
      linarith
    set cz : ℝ := (1 / Real.pi) * (z.im / ((|z.re| + R') ^ 2 + z.im ^ 2))
    have hcz : 0 < cz := by dsimp [cz]; positivity
    have hint_Ph : IntegrableOn (fun t : ℝ ↦ poissonKernelUHP z t * h t) E volume := by
      refine (hh_int.norm.const_mul (1 / (Real.pi * z.im))).mono'
        (((integrable_poissonKernelUHP hz).aestronglyMeasurable.restrict).mul
          hh_int.aestronglyMeasurable)
        ((ae_restrict_iff' hE.measurableSet).2 (.of_forall fun t _ ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hz t)]
      exact mul_le_mul_of_nonneg_right (poissonKernelUHP_le hz t) (abs_nonneg _)
    have hge : cz * ∫ t in E, h t ≤ ∫ t in E, poissonKernelUHP z t * h t := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hh_int.const_mul cz) hint_Ph hE.measurableSet fun t ht ↦ ?_
      have hPge : cz ≤ poissonKernelUHP z t := by
        dsimp [cz]; rw [poissonKernelUHP_def]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hz.le (by positivity) (hden_le t ht)) (by positivity)
      exact mul_le_mul_of_nonneg_right hPge (hh_nn t ht)
    exact lt_of_lt_of_le (mul_pos hcz hI_pos) hge
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
    intro z₀ (hz₀ : 0 < z₀.im)
    set r : ℝ := z₀.im / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hne : ∀ z ∈ Metric.ball z₀ r, ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun z hz t h ↦ by
      have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
      have him := congrArg Complex.im h; simp at him
      have h2 : z₀.im - z.im ≤ |z.im - z₀.im| := by rw [abs_sub_comm]; exact le_abs_self _
      dsimp [r] at hdist; linarith
    have hderiv_int : HasDerivAt (fun z : ℂ ↦ ∫ t in E, (h t : ℂ) / ((t : ℂ) - z))
        (∫ t in E, (h t : ℂ) / ((t : ℂ) - z₀) ^ 2) z₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun z t ↦ (h t : ℂ) / ((t : ℂ) - z))
        (F' := fun z t ↦ (h t : ℂ) / ((t : ℂ) - z) ^ 2)
        (Metric.ball_mem_nhds z₀ hr) ?_ (hF_int z₀ hz₀) ?_ ?_
        (hh_int.norm.const_mul (r ^ 2)⁻¹) ?_).2
      · filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
        have h1 : AEStronglyMeasurable (fun t : ℝ ↦ (h t : ℂ)) (volume.restrict E) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable hh_int.aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) (volume.restrict E) :=
          ((Complex.continuous_ofReal.sub continuous_const).inv₀ (hne z hz)).aestronglyMeasurable
        have heq : (fun t : ℝ ↦ (h t : ℂ) / ((t : ℂ) - z)) =
            (fun t : ℝ ↦ (h t : ℂ)) * (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) := by
          ext t; simp [div_eq_mul_inv]
        rw [heq]; exact h1.mul h2
      · have h1 : AEStronglyMeasurable (fun t : ℝ ↦ (h t : ℂ)) (volume.restrict E) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable hh_int.aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun t : ℝ ↦ (((t : ℂ) - z₀) ^ 2)⁻¹) (volume.restrict E) :=
          (((Complex.continuous_ofReal.sub continuous_const).pow 2).inv₀
            fun t ↦ pow_ne_zero 2 (hne z₀ (Metric.mem_ball_self hr) t)).aestronglyMeasurable
        have heq : (fun t : ℝ ↦ (h t : ℂ) / ((t : ℂ) - z₀) ^ 2) =
            (fun t : ℝ ↦ (h t : ℂ)) * (fun t : ℝ ↦ (((t : ℂ) - z₀) ^ 2)⁻¹) := by
          ext t; simp [div_eq_mul_inv]
        rw [heq]; exact h1.mul h2
      · refine (ae_restrict_iff' hE.measurableSet).2 (.of_forall fun t _ z hz ↦ ?_)
        have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hz_im : r < z.im := by
          have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
            simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
          have h2 : z₀.im - z.im ≤ |z.im - z₀.im| := by rw [abs_sub_comm]; exact le_abs_self _
          dsimp [r] at hdist ⊢; linarith
        have hge : r ≤ ‖(t : ℂ) - z‖ := by
          have h1 := Complex.abs_im_le_norm ((t : ℂ) - z)
          have hpos_im : 0 < z.im := hr.trans hz_im
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg,
            abs_of_pos hpos_im] at h1
          exact hz_im.le.trans h1
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (sq_pos_of_pos hr) (by nlinarith)) (abs_nonneg _)
      · refine (ae_restrict_iff' hE.measurableSet).2 (.of_forall fun t _ z hz ↦ ?_)
        have h1 : HasDerivAt (fun u : ℂ ↦ (t : ℂ) - u) (-1) z := (hasDerivAt_id z).const_sub (t : ℂ)
        have h2 := h1.inv (hne z hz t)
        simpa [div_eq_mul_inv] using h2.const_mul (h t : ℂ)
    exact (hderiv_int.const_mul (1 / Real.pi : ℂ)).differentiableAt.differentiableWithinAt
  -- Boundary limit of `F(x + i y)` along a sequence `y k → 0⁺`.
  let H_E : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp _
  let F_plus_Lp : Lp ℂ 2 (volume : Measure ℝ) := -hilbertTransform1D H_E + Complex.I • H_E
  let F_plus : ℝ → ℂ := (Lp.aestronglyMeasurable F_plus_Lp).mk F_plus_Lp
  have hF_plus_meas : Measurable F_plus := (Lp.aestronglyMeasurable F_plus_Lp).measurable_mk
  have hF_plus_ae : F_plus =ᵐ[volume] F_plus_Lp := (Lp.aestronglyMeasurable F_plus_Lp).ae_eq_mk.symm
  have hF_plus_norm : ∀ᵐ x ∂(volume.restrict (E ∩ S)),
      ‖F_plus x‖ ≤ h x + ‖hilbertTransform1D H_E x‖ := by
    have hae : ∀ᵐ x ∂(volume : Measure ℝ),
        F_plus x = -hilbertTransform1D H_E x + Complex.I * H_E x ∧
        H_E x = E.indicator (fun t ↦ (h t : ℂ)) x := by
      filter_upwards [hF_plus_ae, Lp.coeFn_add (-hilbertTransform1D H_E) (Complex.I • H_E),
        Lp.coeFn_neg (hilbertTransform1D H_E), Lp.coeFn_smul Complex.I H_E, hmem.coeFn_toLp]
        with x h1 h2 h3 h4 h5
      exact ⟨by rw [h1, h2, Pi.add_apply, h3, Pi.neg_apply, h4, Pi.smul_apply, smul_eq_mul], h5⟩
    refine (ae_restrict_iff' (hE.measurableSet.inter hS)).2 (hae.mono fun x ⟨h1, h2⟩ hx ↦ ?_)
    rw [h1, h2, Set.indicator_of_mem hx.1]
    calc ‖-hilbertTransform1D H_E x + Complex.I * (h x : ℂ)‖
        ≤ ‖-hilbertTransform1D H_E x‖ + ‖Complex.I * (h x : ℂ)‖ := norm_add_le _ _
      _ = ‖hilbertTransform1D H_E x‖ + h x := by
          rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (hh_nn x hx.1)]
      _ = h x + ‖hilbertTransform1D H_E x‖ := add_comm _ _
  let yseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hyseq_pos : ∀ n : ℕ, 0 < yseq n := fun _ ↦ by positivity
  have hyseq_lim : Tendsto yseq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall hyseq_pos)
  have hL2_lim : Tendsto (fun n : ℕ ↦ (cauchyReal_upper_memLp H_E (hyseq_pos n)).toLp _)
      atTop (𝓝 F_plus_Lp) := by
    simpa only [Function.comp_def, dite_eq_left (hyseq_pos _)] using
      (tendsto_cauchyReal_L2_upper H_E).comp hyseq_lim
  obtain ⟨ns, hns, hF_ae_lim_Lp⟩ := (tendstoInMeasure_of_tendsto_Lp hL2_lim).exists_seq_tendsto_ae
  let y : ℕ → ℝ := fun k ↦ yseq (ns k)
  have hy_pos : ∀ k : ℕ, 0 < y k := fun k ↦ hyseq_pos (ns k)
  have hy_zero : Tendsto y atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hns.tendsto_atTop
  have hF_slice_eq : ∀ (x : ℝ) {δ : ℝ} (hδ : 0 < δ),
      (1 / Real.pi : ℂ) * ∫ t : ℝ, H_E t / ((t : ℂ) - ((x : ℂ) + (δ : ℂ) * Complex.I)) =
        F ((x : ℂ) + (δ : ℂ) * Complex.I) := fun x δ _ ↦ by
    dsimp [F]
    congr 1
    rw [← integral_indicator hE.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with t ht
    rw [ht]
    by_cases hte : t ∈ E <;> simp [hte]
  have hF_ae_lim : ∀ᵐ (x : ℝ) ∂(volume : Measure ℝ),
      Tendsto (fun k : ℕ ↦ F ((x : ℂ) + (y k : ℂ) * Complex.I)) atTop (𝓝 (F_plus x)) := by
    have hae_eval : ∀ᵐ (x : ℝ) ∂(volume : Measure ℝ), ∀ k : ℕ,
        ((cauchyReal_upper_memLp H_E (hy_pos k)).toLp _ : Lp ℂ 2 (volume : Measure ℝ)) x =
          F ((x : ℂ) + (y k : ℂ) * Complex.I) :=
      ae_all_iff.2 fun k ↦ by
        filter_upwards [(cauchyReal_upper_memLp H_E (hy_pos k)).coeFn_toLp] with x hx
        rw [hx, hF_slice_eq x (hy_pos k)]
    filter_upwards [hF_ae_lim_Lp, hae_eval, hF_plus_ae] with x hx hev hfp
    rw [hfp]
    exact hx.congr fun k ↦ hev k
  -- Weak-type level-set estimate for every `λ > 0`.
  have hlevel : ∀ lam : ℝ, 0 < lam →
      μ {w : ℂ | lam < ∫ t in E, poissonKernelUHP w t * h t} ≤
        ENNReal.ofReal (40 * K * M / (Real.pi * ε₁)) *
          (volume.restrict (E ∩ S)) {x : ℝ | c * lam < ‖F_plus x‖} := by
    intro lam hlam
    set a : ℝ := 2 * c * lam
    have ha : 0 < a := by positivity
    have h2a_lt : 2 * a < lam := by
      dsimp [a, c]
      have h1 : 4 * (ε₁ / (32 * (K ^ 2 + 1))) < 1 := by
        rw [mul_div_assoc', div_lt_one (by positivity)]
        nlinarith [sq_nonneg K]
      nlinarith
    let u : ℂ → ℝ := fun z ↦ ((F z - (a : ℂ)) / (F z + (a : ℂ))).arg / Real.pi
    have hq_im_pos : ∀ z : ℂ, 0 < z.im → 0 < ((F z - (a : ℂ)) / (F z + (a : ℂ))).im := fun z hz ↦ by
      rw [Complex.div_im, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero, Complex.add_im, add_zero]
      have hrew : (F z).im * ((F z).re + a) /
            (((F z).re + a) * ((F z).re + a) + (F z).im * (F z).im) -
          ((F z).re - a) * (F z).im /
            (((F z).re + a) * ((F z).re + a) + (F z).im * (F z).im) =
          (2 * a * (F z).im) / (((F z).re + a) ^ 2 + (F z).im ^ 2) := by ring
      rw [hrew]; have := hF_im_pos z hz; positivity
    have hu_bounds : ∀ z : ℂ, 0 < z.im → 0 ≤ u z ∧ u z ≤ 1 := fun z hz ↦ by
      have him := hq_im_pos z hz
      exact ⟨div_nonneg (Complex.arg_nonneg_iff.2 him.le) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (Complex.arg_le_pi _)⟩
    have hu_harm : HarmonicOnNhd u {z : ℂ | 0 < z.im} := by
      have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have hlog_diff : DifferentiableOn ℂ
          (fun z : ℂ ↦ (Real.pi⁻¹ : ℂ) * Complex.log ((F z - (a : ℂ)) / (F z + (a : ℂ))))
          {z : ℂ | 0 < z.im} := by
        refine (DifferentiableOn.clog ?_ ?_).const_mul (Real.pi⁻¹ : ℂ)
        · refine (hF_diff.sub (differentiableOn_const _)).div
            (hF_diff.add (differentiableOn_const _)) fun z hz h0 ↦ ?_
          have him := congrArg Complex.im h0; simp at him
          linarith [hF_im_pos z hz]
        · intro z hz
          exact Complex.mem_slitPlane_iff.2 (Or.inr (hq_im_pos z hz).ne')
      intro z hz
      have hana := (hlog_diff.analyticOnNhd hopen) z hz
      refine (harmonicAt_congr_nhds ?_).1 hana.harmonicAt_im
      filter_upwards [hopen.mem_nhds hz] with w _
      dsimp [u]
      rw [show (Real.pi⁻¹ : ℂ) = ((Real.pi⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]
      ring
    set W : Set ℂ := {w : ℂ | 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w ∧
      Set.Icc (w.re - K * w.im) (w.re + K * w.im) ⊆ S ∧
      lam < ∫ t in E, poissonKernelUHP w t * h t}
    have hmeas_eq : μ {w : ℂ | lam < ∫ t in E, poissonKernelUHP w t * h t} ≤ μ W :=
      measure_mono_ae (hμ_ae.mono fun w ⟨h1, h2, h3⟩ h4 ↦ ⟨h1, h2, h3, h4⟩)
    -- Step 1: Lower bound on `volume (E ∩ B_w ∩ {x | c * lam < ‖F_plus x‖})` for `w ∈ W`.
    have hpoint : ∀ w ∈ W, ENNReal.ofReal (Real.pi * ε₁ / 4 * w.im) ≤
        volume (E ∩ Set.Icc (w.re - K * w.im) (w.re + K * w.im) ∩
          {x : ℝ | c * lam < ‖F_plus x‖}) := by
      intro w ⟨hw_im, hw_hm, _, hw_lam⟩
      set Bw : Set ℝ := Set.Icc (w.re - K * w.im) (w.re + K * w.im)
      set Sw : Set ℝ := E ∩ Bw ∩ {x : ℝ | ‖F_plus x‖ ≤ c * lam}
      have hSw_meas : MeasurableSet Sw :=
        (hE.measurableSet.inter measurableSet_Icc).inter
          (measurableSet_le hF_plus_meas.norm measurable_const)
      -- Poisson representation for shifted harmonic function `z ↦ u (z + i * y k)`.
      have hshift : ∀ k : ℕ, u (w + (y k : ℂ) * Complex.I) =
          ∫ x : ℝ, poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I) := fun k ↦ by
        let v : ℂ → ℝ := fun z ↦ u (z + (y k : ℂ) * Complex.I)
        have hshift_pos : ∀ z : ℂ, 0 ≤ z.im → 0 < (z + (y k : ℂ) * Complex.I).im := fun z hz ↦ by
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
            Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
          linarith [hy_pos k]
        refine harmonic_eq_poissonIntegral_of_bounded (v := v) (B := 1) ?_ ?_ ?_ hw_im
        · intro z hz
          have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
          have hF_tr : DifferentiableOn ℂ (fun z : ℂ ↦ F (z + (y k : ℂ) * Complex.I))
              {z : ℂ | 0 < z.im} :=
            hF_diff.comp (differentiableOn_id.add (differentiableOn_const _))
              fun u hu ↦ hshift_pos u hu.le
          have hlog_tr : DifferentiableOn ℂ
              (fun z : ℂ ↦ (Real.pi⁻¹ : ℂ) * Complex.log
                ((F (z + (y k : ℂ) * Complex.I) - (a : ℂ)) /
                  (F (z + (y k : ℂ) * Complex.I) + (a : ℂ)))) {z : ℂ | 0 < z.im} := by
            refine (DifferentiableOn.clog ?_ ?_).const_mul (Real.pi⁻¹ : ℂ)
            · refine (hF_tr.sub (differentiableOn_const _)).div
                (hF_tr.add (differentiableOn_const _)) fun u hu h0 ↦ ?_
              have him := congrArg Complex.im h0; simp at him
              linarith [hF_im_pos _ (hshift_pos u hu.le)]
            · intro u hu
              exact Complex.mem_slitPlane_iff.2 (Or.inr (hq_im_pos _ (hshift_pos u hu.le)).ne')
          refine (harmonicAt_congr_nhds ?_).1 ((hlog_tr.analyticOnNhd hopen) z hz).harmonicAt_im
          exact .of_forall fun z ↦ by
            dsimp [v, u]
            rw [show (Real.pi⁻¹ : ℂ) = ((Real.pi⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]
            ring
        · intro z hz
          have hcont_at : ContinuousAt u (z + (y k : ℂ) * Complex.I) :=
            (hu_harm _ (hshift_pos z hz)).1.continuousAt
          have htr : ContinuousAt (fun z : ℂ ↦ z + (y k : ℂ) * Complex.I) z :=
            (continuous_id.add continuous_const).continuousAt
          exact (hcont_at.comp (f := fun z : ℂ ↦ z + (y k : ℂ) * Complex.I) htr).continuousWithinAt
        · intro z hz
          have hb := hu_bounds _ (hshift_pos z hz)
          rw [abs_of_nonneg hb.1]; exact hb.2
      -- Fatou bound on `Sw`.
      have hSw_le : volume Sw ≤ ENNReal.ofReal (ε₁ / 2 * w.im) := by
        have hfatou : ∫⁻ x in Sw, liminf (fun k : ℕ ↦
            ENNReal.ofReal (poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I))) atTop ≤
            ENNReal.ofReal (u w) := by
          have him_xy : ∀ (k : ℕ) (x : ℝ), 0 < ((x : ℂ) + (y k : ℂ) * Complex.I).im := fun k x ↦ by
            simp [hy_pos k]
          have hcont_u : ∀ k : ℕ, Continuous (fun x : ℝ ↦ u ((x : ℂ) + (y k : ℂ) * Complex.I)) :=
            fun k ↦ continuous_iff_continuousAt.2 fun x ↦ by
              have htr : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + (y k : ℂ) * Complex.I) x :=
                (Complex.continuous_ofReal.add continuous_const).continuousAt
              exact ((hu_harm _ (him_xy k x)).1.continuousAt).comp
                (f := fun x : ℝ ↦ (x : ℂ) + (y k : ℂ) * Complex.I) htr
          have hmeas_k : ∀ k : ℕ, AEMeasurable
              (fun x : ℝ ↦
                ENNReal.ofReal (poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I)))
              (volume.restrict Sw) := fun k ↦
            ENNReal.continuous_ofReal.measurable.comp_aemeasurable
              (((integrable_poissonKernelUHP hw_im).aestronglyMeasurable.restrict.mul
                (hcont_u k).aestronglyMeasurable.restrict).aemeasurable)
          have hle_k : ∀ k : ℕ, ∫⁻ x in Sw,
              ENNReal.ofReal (poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I)) ≤
              ENNReal.ofReal (u (w + (y k : ℂ) * Complex.I)) := fun k ↦ by
            have hint_k : Integrable (fun x : ℝ ↦
                poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I)) volume := by
              refine (integrable_poissonKernelUHP hw_im).mono'
                ((integrable_poissonKernelUHP hw_im).aestronglyMeasurable.mul
                  (hcont_u k).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
              have hb := hu_bounds _ (him_xy k x)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hw_im x),
                abs_of_nonneg hb.1]
              exact mul_le_of_le_one_right (poissonKernelUHP_nonneg hw_im x) hb.2
            calc ∫⁻ x in Sw,
                  ENNReal.ofReal (poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I))
                ≤ ∫⁻ x : ℝ,
                  ENNReal.ofReal (poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I)) :=
                  setLIntegral_le_lintegral Sw _
              _ = ENNReal.ofReal (∫ x : ℝ,
                  poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I)) :=
                  (ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun x ↦
                    mul_nonneg (poissonKernelUHP_nonneg hw_im x) (hu_bounds _ (him_xy k x)).1)).symm
              _ = ENNReal.ofReal (u (w + (y k : ℂ) * Complex.I)) := by rw [← hshift k]
          have hlim_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (u (w + (y k : ℂ) * Complex.I)))
              atTop (𝓝 (ENNReal.ofReal (u w))) := by
            have htr : Tendsto (fun k : ℕ ↦ w + (y k : ℂ) * Complex.I) atTop (𝓝 w) := by
              have h0 : Tendsto (fun k : ℕ ↦ (y k : ℂ) * Complex.I) atTop (𝓝 (0 : ℂ)) := by
                have hyC := Complex.continuous_ofReal.continuousAt.tendsto.comp hy_zero
                simpa using hyC.mul_const Complex.I
              simpa using tendsto_const_nhds.add h0
            exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              ((hu_harm w hw_im).1.continuousAt.tendsto.comp htr)
          calc ∫⁻ x in Sw, liminf (fun k : ℕ ↦
                ENNReal.ofReal (poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I))) atTop
              ≤ liminf (fun k : ℕ ↦ ∫⁻ x in Sw,
                ENNReal.ofReal (poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I)))
                atTop :=
                lintegral_liminf_le' hmeas_k
            _ ≤ liminf (fun k : ℕ ↦ ENNReal.ofReal (u (w + (y k : ℂ) * Complex.I))) atTop :=
                liminf_le_liminf (.of_forall hle_k)
            _ = ENNReal.ofReal (u w) := hlim_rhs.liminf_eq
        have hlow : ∀ᵐ x ∂(volume.restrict Sw),
            ENNReal.ofReal (1 / (2 * Real.pi * (K ^ 2 + 1) * w.im)) ≤
              liminf (fun k : ℕ ↦
                ENNReal.ofReal (poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I)))
                atTop := by
          refine (ae_restrict_iff' hSw_meas).2 ?_
          filter_upwards [hF_ae_lim] with x hxlim hxSw
          have hP_ge : 1 / (Real.pi * (K ^ 2 + 1) * w.im) ≤ poissonKernelUHP w x := by
            have hBw := hxSw.1.2
            have habs : |w.re - x| ≤ K * w.im := by
              rw [abs_le]; constructor <;> linarith [hBw.1, hBw.2]
            have hden : (w.re - x) ^ 2 + w.im ^ 2 ≤ (K ^ 2 + 1) * w.im ^ 2 := by
              have hsq : (w.re - x) ^ 2 ≤ (K * w.im) ^ 2 := by
                rw [← sq_abs]; nlinarith [abs_nonneg (w.re - x)]
              nlinarith
            rw [poissonKernelUHP_def]
            calc 1 / (Real.pi * (K ^ 2 + 1) * w.im)
                = (1 / Real.pi) * (w.im / ((K ^ 2 + 1) * w.im ^ 2)) := by field_simp
              _ ≤ (1 / Real.pi) * (w.im / ((w.re - x) ^ 2 + w.im ^ 2)) := by gcongr
          have hxnorm : ‖F_plus x‖ ≤ c * lam := hxSw.2
          have hev := denjoy_arg_lower_eventually ha
            (show ‖F_plus x‖ ≤ a / 2 by dsimp [a]; linarith) hxlim
            (fun k ↦ hF_im_pos _ (by simp [hy_pos k]))
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [hev] with k hk
          refine ENNReal.ofReal_le_ofReal ?_
          calc 1 / (2 * Real.pi * (K ^ 2 + 1) * w.im)
              = 1 / (Real.pi * (K ^ 2 + 1) * w.im) * (1 / 2) := by field_simp
            _ ≤ poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I) :=
                mul_le_mul hP_ge hk (by norm_num) (poissonKernelUHP_nonneg hw_im x)
        have hu_up : u w ≤ ε₁ / (4 * Real.pi * (K ^ 2 + 1)) := by
          have hFw_im : lam < (F w).im := by rw [hF_im w hw_im]; exact hw_lam
          have h2a_le : 2 * a ≤ (F w).im := le_trans h2a_lt.le hFw_im.le
          have hub := (denjoy_arg_upper_bound (hF_im_pos w hw_im) ha h2a_le).2
          calc u w ≤ 4 * a / (Real.pi * (F w).im) := hub
            _ ≤ 4 * a / (Real.pi * lam) := by gcongr
            _ = ε₁ / (4 * Real.pi * (K ^ 2 + 1)) := by dsimp [a, c]; field_simp; ring
        have hmul_le : ENNReal.ofReal (1 / (2 * Real.pi * (K ^ 2 + 1) * w.im)) * volume Sw ≤
            ENNReal.ofReal (ε₁ / (4 * Real.pi * (K ^ 2 + 1))) := calc
          ENNReal.ofReal (1 / (2 * Real.pi * (K ^ 2 + 1) * w.im)) * volume Sw
              = ∫⁻ _ in Sw, ENNReal.ofReal (1 / (2 * Real.pi * (K ^ 2 + 1) * w.im)) := by
                rw [setLIntegral_const]
            _ ≤ ∫⁻ x in Sw, liminf (fun k : ℕ ↦
                  ENNReal.ofReal (poissonKernelUHP w x * u ((x : ℂ) + (y k : ℂ) * Complex.I)))
                  atTop :=
                lintegral_mono_ae hlow
            _ ≤ ENNReal.ofReal (u w) := hfatou
            _ ≤ ENNReal.ofReal (ε₁ / (4 * Real.pi * (K ^ 2 + 1))) := ENNReal.ofReal_le_ofReal hu_up
        have hpos_c : 0 < 1 / (2 * Real.pi * (K ^ 2 + 1) * w.im) := by positivity
        have hne0 : ENNReal.ofReal (1 / (2 * Real.pi * (K ^ 2 + 1) * w.im)) ≠ 0 :=
          (ENNReal.ofReal_pos.2 hpos_c).ne'
        have hneT : ENNReal.ofReal (1 / (2 * Real.pi * (K ^ 2 + 1) * w.im)) ≠ ⊤ :=
          ENNReal.ofReal_ne_top
        calc volume Sw
            = (ENNReal.ofReal (1 / (2 * Real.pi * (K ^ 2 + 1) * w.im)))⁻¹ *
                (ENNReal.ofReal (1 / (2 * Real.pi * (K ^ 2 + 1) * w.im)) * volume Sw) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hneT, one_mul]
          _ ≤ (ENNReal.ofReal (1 / (2 * Real.pi * (K ^ 2 + 1) * w.im)))⁻¹ *
                ENNReal.ofReal (ε₁ / (4 * Real.pi * (K ^ 2 + 1))) := by gcongr
          _ = ENNReal.ofReal (ε₁ / 2 * w.im) := by
                rw [← ENNReal.ofReal_inv_of_pos hpos_c, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; field_simp; ring
      -- Lower bound on `volume (E ∩ Bw)` from `ε₁ ≤ harmonicMeasureUHP E w`.
      have hEBw_ge : ENNReal.ofReal (Real.pi * ε₁ / 2 * w.im) ≤ volume (E ∩ Bw) := by
        have htail : ∫ t in Bwᶜ, poissonKernelUHP w t ≤ ε₁ / 2 := by
          have h1 := poissonKernelUHP_tail_bound hw_im hK
          have h2 : 2 / (Real.pi * K) = ε₁ / 2 := by dsimp [K]; field_simp; ring
          linarith
        have hsplit : harmonicMeasureUHP E w =
            (∫ t in E ∩ Bw, poissonKernelUHP w t) + ∫ t in E \ Bw, poissonKernelUHP w t := by
          rw [harmonicMeasureUHP_def]
          have hun : E = (E ∩ Bw) ∪ (E \ Bw) := (inter_union_sdiff E Bw).symm
          have hdisj : Disjoint (E ∩ Bw) (E \ Bw) :=
            disjoint_iff_inter_eq_empty.2 (by ext t; simp)
          conv_lhs => rw [hun]
          exact setIntegral_union hdisj (hE.measurableSet.diff measurableSet_Icc)
            (integrable_poissonKernelUHP hw_im).integrableOn
            (integrable_poissonKernelUHP hw_im).integrableOn
        have hdiff_le : ∫ t in E \ Bw, poissonKernelUHP w t ≤ ε₁ / 2 :=
          (setIntegral_mono_set (integrable_poissonKernelUHP hw_im).integrableOn
            (.of_forall fun t ↦ poissonKernelUHP_nonneg hw_im t)
            (Filter.Eventually.of_forall fun t (ht : t ∈ E \ Bw) ↦ ht.2)).trans htail
        have hnear_ge : ε₁ / 2 ≤ ∫ t in E ∩ Bw, poissonKernelUHP w t := by linarith
        have hnear_le : ∫ t in E ∩ Bw, poissonKernelUHP w t ≤
            (1 / (Real.pi * w.im)) * (volume (E ∩ Bw)).toReal := by
          have hfin : volume (E ∩ Bw) < ⊤ :=
            lt_of_le_of_lt (measure_mono inter_subset_left) hE.measure_lt_top
          calc ∫ t in E ∩ Bw, poissonKernelUHP w t
              ≤ ∫ _ in E ∩ Bw, (1 / (Real.pi * w.im)) := by
                refine setIntegral_mono_on (integrable_poissonKernelUHP hw_im).integrableOn
                  (integrableOn_const hfin.ne) (hE.measurableSet.inter measurableSet_Icc)
                  fun t _ ↦ poissonKernelUHP_le hw_im t
            _ = (volume (E ∩ Bw)).toReal * (1 / (Real.pi * w.im)) := by
                rw [setIntegral_const, smul_eq_mul]; rfl
            _ = (1 / (Real.pi * w.im)) * (volume (E ∩ Bw)).toReal := mul_comm _ _
        have hfin : volume (E ∩ Bw) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono inter_subset_left) hE.measure_lt_top).ne
        have hreal : Real.pi * ε₁ / 2 * w.im ≤ (volume (E ∩ Bw)).toReal := by
          have h1 : ε₁ / 2 ≤ (1 / (Real.pi * w.im)) * (volume (E ∩ Bw)).toReal :=
            hnear_ge.trans hnear_le
          have h2 : ε₁ / 2 * (Real.pi * w.im) ≤ (volume (E ∩ Bw)).toReal := by
            have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.pi * w.im)
            have hsimp : 1 / (Real.pi * w.im) * (volume (E ∩ Bw)).toReal * (Real.pi * w.im) =
                (volume (E ∩ Bw)).toReal := by field_simp
            linarith
          linarith
        exact (ENNReal.ofReal_le_iff_le_toReal hfin).2 hreal
      -- Subtract `Sw` from `E ∩ Bw`.
      set Gw : Set ℝ := E ∩ Bw ∩ {x : ℝ | c * lam < ‖F_plus x‖}
      have hGw_meas : MeasurableSet Gw :=
        (hE.measurableSet.inter measurableSet_Icc).inter
          (measurableSet_lt measurable_const hF_plus_meas.norm)
      have hunion : E ∩ Bw = Sw ∪ Gw := by
        ext x; simp only [Sw, Gw, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hx; by_cases hle : ‖F_plus x‖ ≤ c * lam
          · exact Or.inl ⟨hx, hle⟩
          · exact Or.inr ⟨hx, lt_of_not_ge hle⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hdisj : Disjoint Sw Gw := disjoint_iff_inter_eq_empty.2 (by
        ext x; simp only [Sw, Gw, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; intro ⟨_, h1⟩ ⟨_, h2⟩; linarith)
      have hadd : volume (E ∩ Bw) = volume Sw + volume Gw := by
        rw [hunion, measure_union hdisj hGw_meas]
      have hfin_Sw : volume Sw ≠ ⊤ :=
        (lt_of_le_of_lt hSw_le ENNReal.ofReal_lt_top).ne
      have hfin_Gw : volume Gw ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (inter_subset_left.trans inter_subset_left))
          hE.measure_lt_top).ne
      have hreal : Real.pi * ε₁ / 4 * w.im ≤ (volume Gw).toReal := by
        have h1 : Real.pi * ε₁ / 2 * w.im ≤ (volume Sw).toReal + (volume Gw).toReal := by
          have := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hfin_Sw, hfin_Gw⟩)).1
            (hadd ▸ hEBw_ge)
          rwa [ENNReal.toReal_add hfin_Sw hfin_Gw] at this
        have h2 : (volume Sw).toReal ≤ ε₁ / 2 * w.im :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) hSw_le
        have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        have h3 : ε₁ / 2 * w.im ≤ Real.pi * ε₁ / 4 * w.im := by
          have hpos : 0 ≤ ε₁ / 4 * w.im := by positivity
          nlinarith
        linarith
      exact (ENNReal.ofReal_le_iff_le_toReal hfin_Gw).2 hreal
    -- Step 2: Vitali 5-covering of `W`.
    have him_bdd : ∀ w ∈ W, K * w.im ≤ K * ((volume E).toReal / (Real.pi * ε₁)) := fun w hw ↦ by
      have hw_im_pos : 0 < w.im := hw.1
      have h1 : ε₁ ≤ (1 / (Real.pi * w.im)) * (volume E).toReal := by
        have h2 : harmonicMeasureUHP E w ≤ (1 / (Real.pi * w.im)) * (volume E).toReal := by
          rw [harmonicMeasureUHP_def]
          calc ∫ t in E, poissonKernelUHP w t
              ≤ ∫ _ in E, (1 / (Real.pi * w.im)) :=
                setIntegral_mono_on (integrable_poissonKernelUHP hw_im_pos).integrableOn
                  (integrableOn_const hE.measure_lt_top.ne) hE.measurableSet
                  fun t _ ↦ poissonKernelUHP_le hw_im_pos t
            _ = (1 / (Real.pi * w.im)) * (volume E).toReal := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        exact hw.2.1.trans h2
      have hw_le : w.im ≤ (volume E).toReal / (Real.pi * ε₁) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.pi * w.im)
        have hsimp : 1 / (Real.pi * w.im) * (volume E).toReal * (Real.pi * w.im) =
            (volume E).toReal := by field_simp
        linarith
      exact mul_le_mul_of_nonneg_left hw_le hK.le
    obtain ⟨u_cov, hu_sub, hu_disj, hu_cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun w : ℂ ↦ Set.Icc (w.re - K * w.im) (w.re + K * w.im)) W (fun w : ℂ ↦ K * w.im) 2
      (by norm_num) (fun w hw ↦ by have := hw.1; positivity)
      (K * ((volume E).toReal / (Real.pi * ε₁))) him_bdd
      (fun w hw ↦ ⟨w.re, by have := hw.1; constructor <;> nlinarith⟩)
    have hu_count : u_cov.Countable := by
      have hopen_disj : u_cov.PairwiseDisjoint
          (fun w : ℂ ↦ Set.Ioo (w.re - K * w.im) (w.re + K * w.im)) :=
        hu_disj.mono fun w ↦ Set.Ioo_subset_Icc_self
      exact hopen_disj.countable_of_isOpen (fun _ _ ↦ isOpen_Ioo)
        (fun w hw ↦ ⟨w.re, by have := (hu_sub hw).1; constructor <;> nlinarith⟩)
    have hW_sub : W ⊆ ⋃ v ∈ u_cov, carlesonTent (v.re - 5 * K * v.im) (v.re + 5 * K * v.im) := by
      intro w hw
      obtain ⟨v, hv_u, ⟨x₀, hx₀w, hx₀v⟩, hle⟩ := hu_cov w hw
      have hv_im : 0 < v.im := (hu_sub hv_u).1
      have hKv : 0 < K * v.im := by positivity
      have hw_le_2v : w.im ≤ 2 * v.im := by nlinarith
      have hKw_le : K * w.im ≤ 2 * K * v.im := by nlinarith
      refine Set.mem_biUnion hv_u (mem_carlesonTent.2 ⟨?_, ?_, hw.1, ?_⟩)
      · linarith [hx₀w.2, hx₀v.1, hKw_le, hKv]
      · linarith [hx₀w.1, hx₀v.2, hKw_le, hKv]
      · nlinarith
    have hG_disj : u_cov.PairwiseDisjoint
        (fun v : ℂ ↦ E ∩ Set.Icc (v.re - K * v.im) (v.re + K * v.im) ∩
          {x : ℝ | c * lam < ‖F_plus x‖}) :=
      hu_disj.mono fun v ↦ inter_subset_left.trans inter_subset_right
    have hG_sub : (⋃ v ∈ u_cov,
        (E ∩ Set.Icc (v.re - K * v.im) (v.re + K * v.im) ∩ {x : ℝ | c * lam < ‖F_plus x‖})) ⊆
        E ∩ S ∩ {x : ℝ | c * lam < ‖F_plus x‖} := by
      refine Set.iUnion₂_subset fun v hv x ⟨⟨hxE, hxBv⟩, hxF⟩ ↦
        ⟨⟨hxE, (hu_sub hv).2.2.1 hxBv⟩, hxF⟩
    have hG_meas : ∀ v ∈ u_cov, MeasurableSet
        (E ∩ Set.Icc (v.re - K * v.im) (v.re + K * v.im) ∩ {x : ℝ | c * lam < ‖F_plus x‖}) :=
      fun _ _ ↦ (hE.measurableSet.inter measurableSet_Icc).inter
        (measurableSet_lt measurable_const hF_plus_meas.norm)
    have : Countable u_cov := hu_count.to_subtype
    calc μ {w : ℂ | lam < ∫ t in E, poissonKernelUHP w t * h t}
        ≤ μ W := hmeas_eq
      _ ≤ μ (⋃ v ∈ u_cov, carlesonTent (v.re - 5 * K * v.im) (v.re + 5 * K * v.im)) :=
          measure_mono hW_sub
      _ ≤ ∑' v : u_cov, μ (carlesonTent (v.1.re - 5 * K * v.1.im) (v.1.re + 5 * K * v.1.im)) := by
          rw [Set.biUnion_eq_iUnion]
          exact measure_iUnion_le _
      _ ≤ ∑' v : u_cov, ENNReal.ofReal (40 * K * M / (Real.pi * ε₁)) *
            volume (E ∩ Set.Icc (v.1.re - K * v.1.im) (v.1.re + K * v.1.im) ∩
              {x : ℝ | c * lam < ‖F_plus x‖}) := by
          refine tsum_le_tsum fun v ↦ ?_
          have hv_W := hu_sub v.2
          have hlt : v.1.re - 5 * K * v.1.im < v.1.re + 5 * K * v.1.im := by
            have := hv_W.1; nlinarith
          have hC := ((isCarlesonMeasureUHP_def μ M).1 hCarl).2.2 _ _ hlt
          have hwid :
              (v.1.re + 5 * K * v.1.im) - (v.1.re - 5 * K * v.1.im) = 10 * K * v.1.im := by ring
          rw [hwid] at hC
          calc μ (carlesonTent (v.1.re - 5 * K * v.1.im) (v.1.re + 5 * K * v.1.im))
              ≤ ENNReal.ofReal (M * (10 * K * v.1.im)) := hC
            _ = ENNReal.ofReal (40 * K * M / (Real.pi * ε₁)) *
                  ENNReal.ofReal (Real.pi * ε₁ / 4 * v.1.im) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1; field_simp; ring
            _ ≤ ENNReal.ofReal (40 * K * M / (Real.pi * ε₁)) *
                  volume (E ∩ Set.Icc (v.1.re - K * v.1.im) (v.1.re + K * v.1.im) ∩
                    {x : ℝ | c * lam < ‖F_plus x‖}) := by
                gcongr; exact hpoint v.1 hv_W
      _ = ENNReal.ofReal (40 * K * M / (Real.pi * ε₁)) *
            volume (⋃ v ∈ u_cov,
              (E ∩ Set.Icc (v.re - K * v.im) (v.re + K * v.im) ∩
                {x : ℝ | c * lam < ‖F_plus x‖})) := by
          rw [ENNReal.tsum_mul_left, measure_biUnion hu_count hG_disj hG_meas]
      _ ≤ ENNReal.ofReal (40 * K * M / (Real.pi * ε₁)) *
            (volume.restrict (E ∩ S)) {x : ℝ | c * lam < ‖F_plus x‖} := by
          refine mul_le_mul_right ?_ _
          rw [Measure.restrict_apply (measurableSet_lt measurable_const hF_plus_meas.norm),
            inter_comm {x : ℝ | c * lam < ‖F_plus x‖} (E ∩ S)]
          exact measure_mono hG_sub
  -- Layer-cake integration over `λ ∈ Ioi 0`.
  have hg_aem : AEMeasurable (fun w : ℂ ↦ ∫ t in E, poissonKernelUHP w t * h t) μ := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hcont : ContinuousOn (fun w : ℂ ↦ (F w).im) {z : ℂ | 0 < z.im} :=
      Complex.continuous_im.comp_continuousOn hF_diff.continuousOn
    have hrest : μ.restrict {z : ℂ | 0 < z.im} = μ :=
      Measure.restrict_eq_self_of_ae_mem (hμ_ae.mono fun w hw ↦ hw.1)
    have hFm : AEMeasurable (fun w : ℂ ↦ (F w).im) μ := by
      rw [← hrest]; exact hcont.aemeasurable hopen.measurableSet
    exact hFm.congr (hμ_ae.mono fun w hw ↦ hF_im w hw.1)
  have hg_nn : 0 ≤ᵐ[μ] (fun w : ℂ ↦ ∫ t in E, poissonKernelUHP w t * h t) :=
    hμ_ae.mono fun w hw ↦ setIntegral_nonneg hE.measurableSet fun t ht ↦
      mul_nonneg (poissonKernelUHP_nonneg hw.1 t) (hh_nn t ht)
  have hlayer_rhs :
      ∫⁻ lam in Ioi (0 : ℝ), (volume.restrict (E ∩ S)) {x : ℝ | c * lam < ‖F_plus x‖} =
      ENNReal.ofReal c⁻¹ * ∫⁻ x in E ∩ S, ENNReal.ofReal ‖F_plus x‖ := by
    have hset : ∀ lam : ℝ, {x : ℝ | c * lam < ‖F_plus x‖} = {x : ℝ | lam < c⁻¹ * ‖F_plus x‖} :=
      fun lam ↦ by ext x; simp only [Set.mem_ofPred_eq, ← lt_div_iff₀' hc, div_eq_inv_mul]
    simp_rw [hset]
    rw [← lintegral_eq_lintegral_meas_lt (volume.restrict (E ∩ S))
      (.of_forall fun x ↦ mul_nonneg (inv_nonneg.2 hc.le) (norm_nonneg _))
      (measurable_const.mul hF_plus_meas.norm).aemeasurable]
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
    exact lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp hF_plus_meas.norm)
  calc ∫⁻ w, ENNReal.ofReal (∫ t in E, poissonKernelUHP w t * h t) ∂μ
      = ∫⁻ lam in Ioi (0 : ℝ), μ {w : ℂ | lam < ∫ t in E, poissonKernelUHP w t * h t} :=
        lintegral_eq_lintegral_meas_lt μ hg_nn hg_aem
    _ ≤ ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (40 * K * M / (Real.pi * ε₁)) *
          (volume.restrict (E ∩ S)) {x : ℝ | c * lam < ‖F_plus x‖} :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
          (.of_forall fun lam hlam ↦ hlevel lam (mem_Ioi.1 hlam)))
    _ = ENNReal.ofReal (40 * K * M / (Real.pi * ε₁)) *
          ∫⁻ lam in Ioi (0 : ℝ), (volume.restrict (E ∩ S)) {x : ℝ | c * lam < ‖F_plus x‖} :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (40 * K / (Real.pi * ε₁ * c) * M) *
          ∫⁻ x in E ∩ S, ENNReal.ofReal ‖F_plus x‖ := by
        rw [hlayer_rhs, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ ENNReal.ofReal (40 * K / (Real.pi * ε₁ * c) * M) *
          ∫⁻ x in E ∩ S, ENNReal.ofReal (h x + ‖hilbertTransform1D H_E x‖) :=
        mul_le_mul_right
          (lintegral_mono_ae (hF_plus_norm.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)) _
    _ = ENNReal.ofReal (40 * K / (Real.pi * ε₁ * c) * M *
          ∫ x in E ∩ S, (h x + ‖hilbertTransform1D H_E x‖)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hR_int
          ((ae_restrict_iff' (hE.measurableSet.inter hS)).2
            (.of_forall fun x hx ↦ add_nonneg (hh_nn x hx.1) (norm_nonneg _))),
          ← ENNReal.ofReal_mul (by positivity)]

public section

/-- **Theorem A (Localized Carleson–Poisson embedding)**: for every $0 < \varepsilon_1 < 1$, there
is a constant $C(\varepsilon_1) > 0$ such that for any compact $E \subset \mathbb{R}$, measurable
$S \subseteq \mathbb{R}$, finite Carleson measure $\mu$ on $\mathbb{C}_+$ supported on points with
$\omega(E, w) \ge \varepsilon_1$ and $B(w) \subseteq S$, and nonnegative $h \in L^2(E)$,
$$\int_{\mathbb{C}_+} \Bigl(\int_E P_w(t) h(t)\,dt\Bigr)\,d\mu(w)
  \le C(\varepsilon_1)\, M \int_{E \cap S} \bigl(h(x) + \|H(h\mathbf{1}_E)(x)\|\bigr)\,dx.$$ -/
theorem denjoy_poisson_embedding_localized {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E S : Set ℝ), IsCompact E → MeasurableSet S →
        ∀ (μ : Measure ℂ) (M : ℝ), IsFiniteMeasure μ → IsCarlesonMeasureUHP μ M →
          (∀ᵐ w ∂μ, 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w ∧
            Set.Icc (w.re - (4 / (Real.pi * ε₁)) * w.im)
              (w.re + (4 / (Real.pi * ε₁)) * w.im) ⊆ S) →
          ∀ (h : ℝ → ℝ) (hmem : MemLp (E.indicator fun t ↦ (h t : ℂ)) 2 (volume : Measure ℝ)),
            (∀ x ∈ E, 0 ≤ h x) →
            ∫ w, (∫ t in E, poissonKernelUHP w t * h t) ∂μ ≤
              C * M * ∫ x in E ∩ S, (h x + ‖hilbertTransform1D (hmem.toLp _) x‖) := by
  obtain ⟨C, hC, hmain⟩ := denjoy_poisson_embedding_localized_lintegral hε₁ hε₁_lt
  refine ⟨C, hC, fun E S hE hS μ M hμ_fin hCarl hμ_ae h hmem hh_nn ↦ ?_⟩
  have hle := hmain E S hE hS μ M hμ_fin hCarl hμ_ae h hmem hh_nn
  have hR_nn : 0 ≤ C * M * ∫ x in E ∩ S, (h x + ‖hilbertTransform1D (hmem.toLp _) x‖) :=
    mul_nonneg (mul_nonneg hC.le ((isCarlesonMeasureUHP_def μ M).1 hCarl).1)
      (setIntegral_nonneg (hE.measurableSet.inter hS) fun x hx ↦
        add_nonneg (hh_nn x hx.1) (norm_nonneg _))
  by_cases hint : Integrable (fun w : ℂ ↦ ∫ t in E, poissonKernelUHP w t * h t) μ
  · have hnn : 0 ≤ᵐ[μ] (fun w : ℂ ↦ ∫ t in E, poissonKernelUHP w t * h t) :=
      hμ_ae.mono fun w hw ↦ setIntegral_nonneg hE.measurableSet fun t ht ↦
        mul_nonneg (poissonKernelUHP_nonneg hw.1 t) (hh_nn t ht)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hR_nn).1 hle
  · rw [integral_undef hint]; exact hR_nn

end

/-! ### Section 2: Dyadic-ball shifted Poisson potential embedding (Theorem B) -/

private lemma nat_add_one_le_two_mul_three_halves_pow (n : ℕ) :
    (n : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      push_cast at ih ⊢
      rw [pow_succ]
      nlinarith

private lemma setIntegral_abs_div_sq_add_sq (x₀ : ℝ) {y₀ R : ℝ} (hy₀ : 0 < y₀) (hR : 0 ≤ R) :
    ∫ t in Set.Icc (x₀ - R) (x₀ + R), |t - x₀| / ((t - x₀) ^ 2 + y₀ ^ 2) =
      Real.log (1 + (R / y₀) ^ 2) := by
  have hcont : Continuous (fun u : ℝ ↦ |u| / (u ^ 2 + y₀ ^ 2)) :=
    continuous_abs.div ((continuous_pow 2).add continuous_const) fun u ↦ by positivity
  have hcont_id : Continuous (fun u : ℝ ↦ u / (u ^ 2 + y₀ ^ 2)) :=
    continuous_id.div ((continuous_pow 2).add continuous_const) fun u ↦ by positivity
  have hrew : ∫ t in Set.Icc (x₀ - R) (x₀ + R), |t - x₀| / ((t - x₀) ^ 2 + y₀ ^ 2) =
      ∫ u in (-R)..R, |u| / (u ^ 2 + y₀ ^ 2) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : x₀ - R ≤ x₀ + R)]
    simpa [sub_sub_cancel_left, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ |u| / (u ^ 2 + y₀ ^ 2)) x₀
        (a := x₀ - R) (b := x₀ + R)
  have hsplit : ∫ u in (-R)..R, |u| / (u ^ 2 + y₀ ^ 2) =
      2 * ∫ u in (0 : ℝ)..R, u / (u ^ 2 + y₀ ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
    have hneg : ∫ u in (-R)..(0 : ℝ), |u| / (u ^ 2 + y₀ ^ 2) =
        ∫ u in (0 : ℝ)..R, |u| / (u ^ 2 + y₀ ^ 2) := by
      have hsub := intervalIntegral.integral_comp_neg (f := fun u : ℝ ↦ |u| / (u ^ 2 + y₀ ^ 2))
        (a := -R) (b := 0)
      simpa only [neg_zero, neg_neg, abs_neg, neg_sq] using hsub
    rw [hneg, ← two_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hR] at hu
    rw [abs_of_nonneg hu.1]
  have hftc : ∫ u in (0 : ℝ)..R, u / (u ^ 2 + y₀ ^ 2) =
      (1 / 2) * Real.log (R ^ 2 + y₀ ^ 2) - (1 / 2) * Real.log (0 ^ 2 + y₀ ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ (1 / 2) * Real.log (u ^ 2 + y₀ ^ 2))
      (f' := fun u : ℝ ↦ u / (u ^ 2 + y₀ ^ 2)) (fun u _ ↦ ?_) (hcont_id.intervalIntegrable 0 R)
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + y₀ ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (y₀ ^ 2)
    have h2 := (h1.log (by positivity)).const_mul (1 / 2 : ℝ)
    convert h2 using 1; ring
  rw [hrew, hsplit, hftc]
  have hsub : 2 * ((1 / 2) * Real.log (R ^ 2 + y₀ ^ 2) - (1 / 2) * Real.log (0 ^ 2 + y₀ ^ 2)) =
      Real.log ((R ^ 2 + y₀ ^ 2) / y₀ ^ 2) := by
    rw [Real.log_div (by positivity) (by positivity)]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add]
    ring
  rw [hsub]
  congr 1; field_simp; ring

public section

/-- **Theorem B (Shifted Poisson potential embedding)**: for every $0 < \varepsilon_1 < 1$, there
exists a constant $C(\varepsilon_1) > 0$ such that for every compact $E \subset \mathbb{R}$,
basepoint $\zeta \in \mathbb{C}_+$, finite Carleson measure $\mu$ on $\mathbb{C}_+$ supported
$\mu$-a.e. on $\{w : \omega(E, w) \ge \varepsilon_1\}$, and nonnegative $h \in L^2(E)$,
$$\int_E \widetilde{\Phi}_\zeta(x) h(x)\,dx
  \le C(\varepsilon_1)\, M \left(\int_E h(x)\,dx + \int_E |T^*_\zeta h(t)|\,dt\right).$$ -/
theorem denjoy_shifted_poisson_embedding {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Set ℝ), IsCompact E →
        ∀ (ζ : ℂ), 0 < ζ.im →
          ∀ (μ : Measure ℂ) (M : ℝ), IsFiniteMeasure μ → IsCarlesonMeasureUHP μ M →
            (∀ᵐ w ∂μ, 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w) →
            ∀ (h : ℝ → ℝ) (hmem : MemLp (E.indicator fun t ↦ (h t : ℂ)) 2 (volume : Measure ℝ)),
              (∀ x ∈ E, 0 ≤ h x) →
              ∫ x in E, shiftedPoissonPotential μ ζ x * h x ≤
                C * M * ((∫ x in E, h x) + ∫ t in E, |adjointKernelOp E ζ h hmem t|) := by
  obtain ⟨C_A, hCA, hloc⟩ := denjoy_poisson_embedding_localized_lintegral hε₁ hε₁_lt
  set K : ℝ := 4 / (Real.pi * ε₁)
  have hK : 0 < K := by positivity
  set A : ℝ := 3 * K + 2
  have hA : 0 < A := by positivity
  set C_B : ℝ := C_A * (2 + 4 * (2 * A + 6) / Real.pi)
  refine ⟨C_B, by positivity, ?_⟩
  intro E hE ζ hζ μ M hμ_fin hCarl hμ_ae h hmem hh_nn
  set H_E : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp _
  have hM : 0 ≤ M := ((isCarlesonMeasureUHP_def μ M).1 hCarl).1
  have hh_int : IntegrableOn h E volume := integrableOn_h_of_memLp hE hmem
  have hI_nn : 0 ≤ ∫ x in E, h x := setIntegral_nonneg hE.measurableSet hh_nn
  have hT_int : IntegrableOn (fun t : ℝ ↦ |adjointKernelOp E ζ h hmem t|) E volume := by
    have : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
    have hR : IntegrableOn (fun t : ℝ ↦ (Real.pi / 2) * (hilbertTransform1D H_E t).re) E volume :=
      (((Lp.memLp (hilbertTransform1D H_E)).restrict E).integrable one_le_two).re.const_mul _
    have hQ_cont : Continuous (fun t : ℝ ↦ ((∫ x in E, h x) / 2) *
        ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))) :=
      continuous_const.mul ((continuous_id.sub continuous_const).div
        (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun t ↦ by positivity)
    simp_rw [adjointKernelOp_def]
    exact (hR.sub (hQ_cont.continuousOn.integrableOn_compact hE)).norm
  have hT_nn : 0 ≤ ∫ t in E, |adjointKernelOp E ζ h hmem t| :=
    setIntegral_nonneg hE.measurableSet fun _ _ ↦ abs_nonneg _
  have hRHS_nn : 0 ≤ C_B * M * ((∫ x in E, h x) + ∫ t in E, |adjointKernelOp E ζ h hmem t|) :=
    mul_nonneg (mul_nonneg (by positivity) hM) (add_nonneg hI_nn hT_nn)
  -- Dyadic annuli around `ζ` in `ℂ_+`.
  let ann : ℕ → Set ℂ := fun n ↦
    if n = 0 then {w : ℂ | 0 < w.im ∧ ‖w - ζ‖ < 2 * ζ.im}
    else {w : ℂ | 0 < w.im ∧ (2 : ℝ) ^ n * ζ.im ≤ ‖w - ζ‖ ∧ ‖w - ζ‖ < (2 : ℝ) ^ (n + 1) * ζ.im}
  have hann_meas : ∀ n : ℕ, MeasurableSet (ann n) := fun n ↦ by
    dsimp [ann]; split_ifs
    · exact (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_lt (continuous_id.sub continuous_const).norm.measurable measurable_const)
    · exact (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
        ((measurableSet_le measurable_const
            (continuous_id.sub continuous_const).norm.measurable).inter
          (measurableSet_lt (continuous_id.sub continuous_const).norm.measurable measurable_const))
  have hann_cover : {w : ℂ | 0 < w.im} ⊆ ⋃ n : ℕ, ann n := by
    intro w (hw : 0 < w.im)
    by_cases h0 : ‖w - ζ‖ < 2 * ζ.im
    · exact Set.mem_iUnion.2 ⟨0, by simp [ann, hw, h0]⟩
    · have hge : 2 * ζ.im ≤ ‖w - ζ‖ := not_lt.1 h0
      have hpos_r : 0 < ‖w - ζ‖ / ζ.im := div_pos (by linarith) hζ
      have hge2 : (2 : ℝ) ≤ ‖w - ζ‖ / ζ.im := (le_div_iff₀ hζ).2 hge
      set k : ℕ := Nat.floor (Real.log (‖w - ζ‖ / ζ.im) / Real.log 2)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hk_pos : 1 ≤ k := Nat.le_floor (by
        push_cast; rw [one_le_div hlog2]; exact Real.log_le_log (by norm_num) hge2)
      refine Set.mem_iUnion.2 ⟨k, ?_⟩
      have hk0 : k ≠ 0 := by omega
      simp only [ann, hk0, ↓reduceIte, Set.mem_ofPred_eq]
      refine ⟨hw, ?_, ?_⟩
      · have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (‖w - ζ‖ / ζ.im) :=
          (le_div_iff₀ hlog2).1 (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le))
        have h2 : (2 : ℝ) ^ k ≤ ‖w - ζ‖ / ζ.im := by
          rw [← Real.exp_log hpos_r, show (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]]
          exact Real.exp_le_exp.2 h1
        exact (le_div_iff₀ hζ).1 h2
      · have h1 : Real.log (‖w - ζ‖ / ζ.im) < ((k : ℝ) + 1) * Real.log 2 :=
          (div_lt_iff₀ hlog2).1 (Nat.lt_floor_add_one _)
        have h2 : ‖w - ζ‖ / ζ.im < (2 : ℝ) ^ (k + 1) := by
          have hexp : (2 : ℝ) ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]; push_cast; rfl
          rw [← Real.exp_log hpos_r, hexp]
          exact Real.exp_lt_exp.2 h1
        exact (div_lt_iff₀ hζ).1 h2
  -- Real-valued Riesz bound via `adjointKernelOp`.
  have hImR : ∀ᵐ t ∂(volume : Measure ℝ), (hilbertTransform1D H_E t).im = 0 :=
    ae_im_hilbertTransform1D_eq_zero (by
      filter_upwards [hmem.coeFn_toLp] with t ht
      rw [ht]; by_cases hte : t ∈ E <;> simp [hte])
  -- Per-annulus localized embedding bound.
  have hann_bound : ∀ n : ℕ,
      ∫⁻ w in ann n, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) *
          ∫ t in E, poissonKernelUHP w t * h t) ∂μ ≤
        ENNReal.ofReal (C_A * M * ((2 : ℝ)⁻¹ ^ n * (2 / Real.pi) *
          (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
          ((2 : ℝ)⁻¹ ^ n + (2 * A + 6) / Real.pi * (3 / 4 : ℝ) ^ n) * (∫ x in E, h x))) := by
    intro n
    set R_n : ℝ := A * (2 : ℝ) ^ n * ζ.im
    have hRn : 0 ≤ R_n := by positivity
    set S_n : Set ℝ := Set.Icc (ζ.re - R_n) (ζ.re + R_n)
    have hwt : ∀ w ∈ ann n, ζ.im / (‖w - ζ‖ + ζ.im) ≤ (2 : ℝ)⁻¹ ^ n := fun w hw ↦ by
      dsimp [ann] at hw; split_ifs at hw with hn
      · subst hn; rw [pow_zero]; exact (div_le_one (by linarith [norm_nonneg (w - ζ)])).2
          (le_add_of_nonneg_left (norm_nonneg _))
      · rw [inv_pow, div_le_iff₀ (by linarith [norm_nonneg (w - ζ)]), mul_comm,
          ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
        nlinarith [hw.2.1]
    have hBw_sub : ∀ w ∈ ann n,
        Set.Icc (w.re - K * w.im) (w.re + K * w.im) ⊆ S_n := fun w hw t ht ↦ by
      have hnorm_lt : ‖w - ζ‖ < (2 : ℝ) ^ (n + 1) * ζ.im := by
        dsimp [ann] at hw; split_ifs at hw with hn
        · subst hn; simpa using hw.2
        · exact hw.2.2
      have hre : |w.re - ζ.re| ≤ ‖w - ζ‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - ζ)
      have him : |w.im - ζ.im| ≤ ‖w - ζ‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - ζ)
      have hw_im_le : w.im ≤ 3 * (2 : ℝ) ^ n * ζ.im := by
        have h1 : w.im - ζ.im ≤ |w.im - ζ.im| := le_abs_self _
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        rw [pow_succ] at hnorm_lt; nlinarith
      have hre_abs : |w.re - ζ.re| ≤ 2 * (2 : ℝ) ^ n * ζ.im := by
        rw [pow_succ] at hnorm_lt; linarith
      have ht_re : |t - w.re| ≤ K * w.im := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htri : |t - ζ.re| ≤ R_n := by
        have h1 := abs_add_le (t - w.re) (w.re - ζ.re)
        rw [sub_add_sub_cancel] at h1
        dsimp [R_n, A]; nlinarith
      exact ⟨by linarith [(abs_le.1 htri).1], by linarith [(abs_le.1 htri).2]⟩
    have hμn_fin : IsFiniteMeasure (μ.restrict (ann n)) := inferInstance
    have hμn_Carl : IsCarlesonMeasureUHP (μ.restrict (ann n)) M := by
      have hC := (isCarlesonMeasureUHP_def μ M).1 hCarl
      exact (isCarlesonMeasureUHP_def _ _).2
        ⟨hC.1, le_antisymm ((Measure.restrict_apply_le _ _).trans hC.2.1.le) bot_le,
          fun a b hab ↦ (Measure.restrict_apply_le _ _).trans (hC.2.2 a b hab)⟩
    have hμn_ae : ∀ᵐ w ∂(μ.restrict (ann n)), 0 < w.im ∧ ε₁ ≤ harmonicMeasureUHP E w ∧
        Set.Icc (w.re - K * w.im) (w.re + K * w.im) ⊆ S_n := by
      refine (ae_restrict_iff' (hann_meas n)).2 ?_
      filter_upwards [hμ_ae] with w ⟨h1, h2⟩ hw
      exact ⟨h1, h2, hBw_sub w hw⟩
    have hloc_n :=
      hloc E S_n hE measurableSet_Icc (μ.restrict (ann n)) M hμn_fin hμn_Carl hμn_ae h hmem hh_nn
    have hR_bound : ∫ t in E ∩ S_n, (h t + ‖hilbertTransform1D H_E t‖) ≤
        (2 / Real.pi) * (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
          (1 + (2 * A + 3 * (n : ℝ)) / Real.pi) * (∫ x in E, h x) := by
      have : IsFiniteMeasure (volume.restrict (E ∩ S_n)) :=
        ⟨by simpa using lt_of_le_of_lt (measure_mono inter_subset_left) hE.measure_lt_top⟩
      have hLHS_int :
          IntegrableOn (fun t : ℝ ↦ h t + ‖hilbertTransform1D H_E t‖) (E ∩ S_n) volume :=
        (hh_int.mono_set inter_subset_left).add
          (((Lp.memLp (hilbertTransform1D H_E)).restrict (E ∩ S_n)).integrable one_le_two).norm
      have hQ_cont : Continuous (fun t : ℝ ↦ |t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).div
          (((continuous_id.sub continuous_const).pow 2).add continuous_const) fun t ↦ by positivity
      have hQ_int :
          IntegrableOn (fun t : ℝ ↦ |t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) S_n volume :=
        hQ_cont.continuousOn.integrableOn_compact isCompact_Icc
      have h1_int : IntegrableOn h (E ∩ S_n) volume := hh_int.mono_set inter_subset_left
      have h2_int : IntegrableOn (fun t : ℝ ↦ (2 / Real.pi) * |adjointKernelOp E ζ h hmem t|)
          (E ∩ S_n) volume := (hT_int.mono_set inter_subset_left).const_mul _
      have h3_int : IntegrableOn (fun t : ℝ ↦ ((∫ x in E, h x) / Real.pi) *
          (|t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2))) (E ∩ S_n) volume :=
        (hQ_int.mono_set inter_subset_right).const_mul _
      have hRHS_int :
          IntegrableOn (fun t : ℝ ↦ h t + (2 / Real.pi) * |adjointKernelOp E ζ h hmem t| +
            ((∫ x in E, h x) / Real.pi) * (|t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2)))
            (E ∩ S_n) volume :=
        (h1_int.add h2_int).add h3_int
      have hae_le : ∀ᵐ t ∂(volume.restrict (E ∩ S_n)),
          h t + ‖hilbertTransform1D H_E t‖ ≤ h t + (2 / Real.pi) * |adjointKernelOp E ζ h hmem t| +
            ((∫ x in E, h x) / Real.pi) * (|t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) := by
        refine (ae_restrict_iff' (hE.measurableSet.inter measurableSet_Icc)).2 ?_
        filter_upwards [hImR] with t ht _
        have hnorm : ‖hilbertTransform1D H_E t‖ = |(hilbertTransform1D H_E t).re| := by
          have hre : hilbertTransform1D H_E t = ((hilbertTransform1D H_E t).re : ℂ) :=
            Complex.ext rfl (by simp [ht])
          calc ‖hilbertTransform1D H_E t‖
              = ‖((hilbertTransform1D H_E t).re : ℂ)‖ := congrArg norm hre
            _ = |(hilbertTransform1D H_E t).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
        have hrel : (hilbertTransform1D H_E t).re = (2 / Real.pi) * adjointKernelOp E ζ h hmem t +
            ((∫ x in E, h x) / Real.pi) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) := by
          rw [adjointKernelOp_def]; field_simp; ring
        have habs : |(hilbertTransform1D H_E t).re| ≤
            (2 / Real.pi) * |adjointKernelOp E ζ h hmem t| +
            ((∫ x in E, h x) / Real.pi) * (|t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) := by
          rw [hrel]
          calc |(2 / Real.pi) * adjointKernelOp E ζ h hmem t +
                ((∫ x in E, h x) / Real.pi) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))|
              ≤ |(2 / Real.pi) * adjointKernelOp E ζ h hmem t| +
                |((∫ x in E, h x) / Real.pi) * ((t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2))| :=
                abs_add_le _ _
            _ = (2 / Real.pi) * |adjointKernelOp E ζ h hmem t| +
                ((∫ x in E, h x) / Real.pi) * (|t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) := by
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi),
                  abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (∫ x in E, h x) / Real.pi),
                  abs_div, abs_of_pos (by positivity : (0 : ℝ) < (t - ζ.re) ^ 2 + ζ.im ^ 2)]
        linarith
      have hlog_le : Real.log (1 + (R_n / ζ.im) ^ 2) ≤ 2 * A + 3 * (n : ℝ) := by
        have hratio : R_n / ζ.im = A * (2 : ℝ) ^ n := by dsimp [R_n]; field_simp
        rw [hratio]
        have h1 : 1 + (A * (2 : ℝ) ^ n) ^ 2 ≤ (A + 1) ^ 2 * (4 : ℝ) ^ n := by
          have h4 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hge1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          rw [mul_pow, h4]; nlinarith
        calc Real.log (1 + (A * (2 : ℝ) ^ n) ^ 2)
            ≤ Real.log ((A + 1) ^ 2 * (4 : ℝ) ^ n) := Real.log_le_log (by positivity) h1
          _ = 2 * Real.log (A + 1) + (n : ℝ) * Real.log 4 := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
              push_cast; ring
          _ ≤ 2 * A + (n : ℝ) * 3 := by
              have hl1 : Real.log (A + 1) ≤ A := by
                linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < A + 1)]
              have hl4 : Real.log 4 ≤ 3 := by
                linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
              nlinarith
          _ = 2 * A + 3 * (n : ℝ) := by ring
      have hQ_le :
          ∫ t in E ∩ S_n, |t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2) ≤ 2 * A + 3 * (n : ℝ) := by
        calc ∫ t in E ∩ S_n, |t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2)
            ≤ ∫ t in S_n, |t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2) :=
              setIntegral_mono_set hQ_int (.of_forall fun t ↦ by positivity)
                (Filter.Eventually.of_forall fun _ ht ↦ ht.2)
          _ = Real.log (1 + (R_n / ζ.im) ^ 2) := setIntegral_abs_div_sq_add_sq ζ.re hζ hRn
          _ ≤ 2 * A + 3 * (n : ℝ) := hlog_le
      have hh_sub : ∫ t in E ∩ S_n, h t ≤ ∫ x in E, h x :=
        setIntegral_mono_set hh_int ((ae_restrict_iff' hE.measurableSet).2 (.of_forall hh_nn))
          (Filter.Eventually.of_forall fun _ ht ↦ ht.1)
      have hT_sub : ∫ t in E ∩ S_n, |adjointKernelOp E ζ h hmem t| ≤
          ∫ t in E, |adjointKernelOp E ζ h hmem t| :=
        setIntegral_mono_set hT_int (.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall fun _ ht ↦ ht.1)
      have hsplit_rhs : ∫ t in E ∩ S_n, (h t + (2 / Real.pi) * |adjointKernelOp E ζ h hmem t| +
            ((∫ x in E, h x) / Real.pi) * (|t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2))) =
          (∫ t in E ∩ S_n, h t) +
            (2 / Real.pi) * (∫ t in E ∩ S_n, |adjointKernelOp E ζ h hmem t|) +
            ((∫ x in E, h x) / Real.pi) *
              ∫ t in E ∩ S_n, |t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2) := by
        rw [integral_add (f := fun t ↦ h t + (2 / Real.pi) * |adjointKernelOp E ζ h hmem t|)
            (g := fun t ↦ ((∫ x in E, h x) / Real.pi) *
              (|t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2)))
            (h1_int.add h2_int) h3_int,
          integral_add (f := h) (g := fun t ↦ (2 / Real.pi) * |adjointKernelOp E ζ h hmem t|)
            h1_int h2_int,
          integral_const_mul, integral_const_mul]
      calc ∫ t in E ∩ S_n, (h t + ‖hilbertTransform1D H_E t‖)
          ≤ ∫ t in E ∩ S_n, (h t + (2 / Real.pi) * |adjointKernelOp E ζ h hmem t| +
              ((∫ x in E, h x) / Real.pi) * (|t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2))) :=
            integral_mono_ae hLHS_int hRHS_int hae_le
        _ = (∫ t in E ∩ S_n, h t) +
              (2 / Real.pi) * (∫ t in E ∩ S_n, |adjointKernelOp E ζ h hmem t|) +
              ((∫ x in E, h x) / Real.pi) *
                ∫ t in E ∩ S_n, |t - ζ.re| / ((t - ζ.re) ^ 2 + ζ.im ^ 2) :=
            hsplit_rhs
        _ ≤ (∫ x in E, h x) + (2 / Real.pi) * (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
              ((∫ x in E, h x) / Real.pi) * (2 * A + 3 * (n : ℝ)) := by gcongr
        _ = (2 / Real.pi) * (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
              (1 + (2 * A + 3 * (n : ℝ)) / Real.pi) * (∫ x in E, h x) := by ring
    have hgeo_step : (2 : ℝ)⁻¹ ^ n * (2 * A + 3 * (n : ℝ)) ≤ (2 * A + 6) * (3 / 4 : ℝ) ^ n := by
      have hn1 : (n : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ n := by
        linarith [nat_add_one_le_two_mul_three_halves_pow n]
      have h1le : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h34 : (2 : ℝ)⁻¹ ^ n * (3 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ)⁻¹ ^ n * (2 * A + 3 * (n : ℝ))
          ≤ (2 : ℝ)⁻¹ ^ n * (2 * A * (3 / 2 : ℝ) ^ n + 3 * (2 * (3 / 2 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = (2 * A + 6) * ((2 : ℝ)⁻¹ ^ n * (3 / 2 : ℝ) ^ n) := by ring
        _ = (2 * A + 6) * (3 / 4 : ℝ) ^ n := by rw [h34]
    calc ∫⁻ w in ann n, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) *
            ∫ t in E, poissonKernelUHP w t * h t) ∂μ
        ≤ ∫⁻ w in ann n, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) *
            ENNReal.ofReal (∫ t in E, poissonKernelUHP w t * h t) ∂μ := by
          refine lintegral_mono_ae ((ae_restrict_iff' (hann_meas n)).2 (.of_forall fun w hw ↦ ?_))
          rw [← ENNReal.ofReal_mul (by positivity)]
          have him : 0 < w.im := by dsimp [ann] at hw; split_ifs at hw <;> exact hw.1
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hwt w hw)
            (setIntegral_nonneg hE.measurableSet fun t ht ↦
              mul_nonneg (poissonKernelUHP_nonneg him t) (hh_nn t ht)))
      _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) *
            ∫⁻ w in ann n, ENNReal.ofReal (∫ t in E, poissonKernelUHP w t * h t) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) *
            ENNReal.ofReal (C_A * M * ∫ t in E ∩ S_n, (h t + ‖hilbertTransform1D H_E t‖)) :=
          mul_le_mul_right hloc_n _
      _ = ENNReal.ofReal
            (C_A * M * ((2 : ℝ)⁻¹ ^ n * ∫ t in E ∩ S_n, (h t + ‖hilbertTransform1D H_E t‖))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (C_A * M * ((2 : ℝ)⁻¹ ^ n * (2 / Real.pi) *
            (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
            ((2 : ℝ)⁻¹ ^ n + (2 * A + 6) / Real.pi * (3 / 4 : ℝ) ^ n) * (∫ x in E, h x))) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCA.le hM))
          calc (2 : ℝ)⁻¹ ^ n * ∫ t in E ∩ S_n, (h t + ‖hilbertTransform1D H_E t‖)
              ≤ (2 : ℝ)⁻¹ ^ n * ((2 / Real.pi) * (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
                  (1 + (2 * A + 3 * (n : ℝ)) / Real.pi) * (∫ x in E, h x)) := by gcongr
            _ = (2 : ℝ)⁻¹ ^ n * (2 / Real.pi) * (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
                  ((2 : ℝ)⁻¹ ^ n + ((2 : ℝ)⁻¹ ^ n * (2 * A + 3 * (n : ℝ))) / Real.pi) *
                    (∫ x in E, h x) := by ring
            _ ≤ (2 : ℝ)⁻¹ ^ n * (2 / Real.pi) * (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
                  ((2 : ℝ)⁻¹ ^ n + (2 * A + 6) / Real.pi * (3 / 4 : ℝ) ^ n) *
                    (∫ x in E, h x) := by
                gcongr
                rw [div_mul_eq_mul_div]
                exact div_le_div_of_nonneg_right hgeo_step Real.pi_pos.le
  -- Sum over `n : ℕ`.
  have hsum_w : ∫⁻ w, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) *
        ∫ t in E, poissonKernelUHP w t * h t) ∂μ ≤
      ENNReal.ofReal (C_B * M * ((∫ x in E, h x) + ∫ t in E, |adjointKernelOp E ζ h hmem t|)) := by
    have hrest : μ.restrict (⋃ n : ℕ, ann n) = μ :=
      Measure.restrict_eq_self_of_ae_mem (hμ_ae.mono fun w hw ↦ hann_cover hw.1)
    have hterm_nn : ∀ n : ℕ, 0 ≤ C_A * M * ((2 : ℝ)⁻¹ ^ n * (2 / Real.pi) *
        (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
        ((2 : ℝ)⁻¹ ^ n + (2 * A + 6) / Real.pi * (3 / 4 : ℝ) ^ n) * (∫ x in E, h x)) :=
      fun _ ↦ by positivity
    have hsumm : Summable (fun n : ℕ ↦ C_A * M * ((2 : ℝ)⁻¹ ^ n * (2 / Real.pi) *
        (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
        ((2 : ℝ)⁻¹ ^ n + (2 * A + 6) / Real.pi * (3 / 4 : ℝ) ^ n) * (∫ x in E, h x))) := by
      have hs1 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hs2 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)
      refine (((hs1.mul_right _).mul_right _).add
        ((hs1.add (hs2.mul_left _)).mul_right _)).mul_left _
    have htsum_le : ∑' n : ℕ, C_A * M * ((2 : ℝ)⁻¹ ^ n * (2 / Real.pi) *
          (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
          ((2 : ℝ)⁻¹ ^ n + (2 * A + 6) / Real.pi * (3 / 4 : ℝ) ^ n) * (∫ x in E, h x)) ≤
        C_B * M * ((∫ x in E, h x) + ∫ t in E, |adjointKernelOp E ζ h hmem t|) := by
      have hs1 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hs2 := summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)
      have ht1 : ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have ht2 : ∑' n : ℕ, (3 / 4 : ℝ) ^ n = 4 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      rw [tsum_mul_left, Summable.tsum_add ((hs1.mul_right _).mul_right _)
        ((hs1.add (hs2.mul_left _)).mul_right _), tsum_mul_right, tsum_mul_right,
        tsum_mul_right, Summable.tsum_add hs1 (hs2.mul_left _), tsum_mul_left, ht1, ht2]
      have hcoef : (2 : ℝ) * (2 / Real.pi) ≤ 2 + 4 * (2 * A + 6) / Real.pi := by
        have h1 : 4 / Real.pi ≤ 4 * (2 * A + 6) / Real.pi := by gcongr; linarith
        have h2 : (2 : ℝ) * (2 / Real.pi) = 4 / Real.pi := by ring
        linarith
      have hcoef_eq : 2 + (2 * A + 6) / Real.pi * 4 = 2 + 4 * (2 * A + 6) / Real.pi := by ring
      rw [hcoef_eq]
      dsimp [C_B]
      have hpos_CM : 0 ≤ C_A * M := mul_nonneg hCA.le hM
      calc C_A * M * ((2 * (2 / Real.pi) * ∫ t in E, |adjointKernelOp E ζ h hmem t|) +
              (2 + 4 * (2 * A + 6) / Real.pi) * ∫ x in E, h x)
          ≤ C_A * M *
              (((2 + 4 * (2 * A + 6) / Real.pi) * ∫ t in E, |adjointKernelOp E ζ h hmem t|) +
              (2 + 4 * (2 * A + 6) / Real.pi) * ∫ x in E, h x) := by gcongr
        _ = C_A * (2 + 4 * (2 * A + 6) / Real.pi) * M *
              ((∫ x in E, h x) + ∫ t in E, |adjointKernelOp E ζ h hmem t|) := by ring
    calc ∫⁻ w, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) *
            ∫ t in E, poissonKernelUHP w t * h t) ∂μ
        = ∫⁻ w in ⋃ n : ℕ, ann n, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) *
            ∫ t in E, poissonKernelUHP w t * h t) ∂μ := by rw [hrest]
      _ ≤ ∑' n : ℕ, ∫⁻ w in ann n, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) *
            ∫ t in E, poissonKernelUHP w t * h t) ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (C_A * M * ((2 : ℝ)⁻¹ ^ n * (2 / Real.pi) *
            (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
            ((2 : ℝ)⁻¹ ^ n + (2 * A + 6) / Real.pi * (3 / 4 : ℝ) ^ n) * (∫ x in E, h x))) :=
          tsum_le_tsum hann_bound
      _ = ENNReal.ofReal (∑' n : ℕ, C_A * M * ((2 : ℝ)⁻¹ ^ n * (2 / Real.pi) *
            (∫ t in E, |adjointKernelOp E ζ h hmem t|) +
            ((2 : ℝ)⁻¹ ^ n + (2 * A + 6) / Real.pi * (3 / 4 : ℝ) ^ n) * (∫ x in E, h x))) :=
          (ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm).symm
      _ ≤ ENNReal.ofReal (C_B * M * ((∫ x in E, h x) + ∫ t in E, |adjointKernelOp E ζ h hmem t|)) :=
          ENNReal.ofReal_le_ofReal htsum_le
  -- Tonelli swap from `∫_E Φ̃_ζ(x) h(x) dx` to `∫_w ... dμ(w)`.
  by_cases hPhi_int : IntegrableOn (fun x : ℝ ↦ shiftedPoissonPotential μ ζ x * h x) E volume
  · have hPhi_nn : ∀ x : ℝ, 0 ≤ shiftedPoissonPotential μ ζ x := fun x ↦ by
      rw [shiftedPoissonPotential_def]
      exact integral_nonneg_of_ae (hμ_ae.mono fun w hw ↦
        mul_nonneg (by positivity) (poissonKernelUHP_nonneg hw.1 x))
    have hprod_nn : 0 ≤ᵐ[volume.restrict E] (fun x : ℝ ↦ shiftedPoissonPotential μ ζ x * h x) :=
      (ae_restrict_iff' hE.measurableSet).2
        (.of_forall fun x hx ↦ mul_nonneg (hPhi_nn x) (hh_nn x hx))
    have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
    let h_mk : ℝ → ℝ := hh_int.aestronglyMeasurable.mk h
    have hh_mk_meas : Measurable h_mk := hh_int.aestronglyMeasurable.measurable_mk
    have hh_mk_ae : h =ᵐ[volume.restrict E] h_mk := hh_int.aestronglyMeasurable.ae_eq_mk
    have hK_meas : Measurable (fun p : ℝ × ℂ ↦
        ENNReal.ofReal ((ζ.im / (‖p.2 - ζ‖ + ζ.im)) * poissonKernelUHP p.2 p.1 * h_mk p.1)) := by
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      have h1 : Measurable (fun p : ℝ × ℂ ↦ ζ.im / (‖p.2 - ζ‖ + ζ.im)) :=
        measurable_const.div
          (((continuous_snd.sub continuous_const).norm.add continuous_const).measurable)
      have h2 : Measurable (fun p : ℝ × ℂ ↦ poissonKernelUHP p.2 p.1) := by
        simp_rw [poissonKernelUHP_def]
        exact measurable_const.mul ((Complex.continuous_im.comp continuous_snd).measurable.div
          ((((Complex.continuous_re.comp continuous_snd).sub continuous_fst).pow 2).add
            ((Complex.continuous_im.comp continuous_snd).pow 2)).measurable)
      exact (h1.mul h2).mul (hh_mk_meas.comp measurable_fst)
    have hlint_le : ∫⁻ x in E, ENNReal.ofReal (shiftedPoissonPotential μ ζ x * h x) ≤
        ENNReal.ofReal
          (C_B * M * ((∫ x in E, h x) + ∫ t in E, |adjointKernelOp E ζ h hmem t|)) := by
      calc ∫⁻ x in E, ENNReal.ofReal (shiftedPoissonPotential μ ζ x * h x)
          ≤ ∫⁻ x in E, ∫⁻ w, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) *
              poissonKernelUHP w x * h_mk x) ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards
              [hh_mk_ae, (ae_restrict_iff' hE.measurableSet).2 (.of_forall hh_nn)] with x hx hxnn
            rw [ENNReal.ofReal_mul (hPhi_nn x), ← hx]
            have hle_x : ENNReal.ofReal (shiftedPoissonPotential μ ζ x) ≤
                ∫⁻ w, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) * poissonKernelUHP w x) ∂μ := by
              by_cases hint :
                  Integrable (fun w : ℂ ↦ (ζ.im / (‖w - ζ‖ + ζ.im)) * poissonKernelUHP w x) μ
              · rw [shiftedPoissonPotential_def, ofReal_integral_eq_lintegral_ofReal hint
                  (hμ_ae.mono fun w hw ↦
                    mul_nonneg (by positivity) (poissonKernelUHP_nonneg hw.1 x))]
              · rw [shiftedPoissonPotential_def, integral_undef hint, ENNReal.ofReal_zero]
                exact bot_le
            calc ENNReal.ofReal (shiftedPoissonPotential μ ζ x) * ENNReal.ofReal (h x)
                ≤ (∫⁻ w, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) * poissonKernelUHP w x) ∂μ) *
                    ENNReal.ofReal (h x) := mul_le_mul_left hle_x _
              _ = ∫⁻ w, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) * poissonKernelUHP w x) *
                    ENNReal.ofReal (h x) ∂μ := (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
              _ = ∫⁻ w, ENNReal.ofReal
                    ((ζ.im / (‖w - ζ‖ + ζ.im)) * poissonKernelUHP w x * h x) ∂μ := by
                  refine lintegral_congr_ae (hμ_ae.mono fun w hw ↦ ?_)
                  dsimp only
                  have hnn_w : 0 ≤ (ζ.im / (‖w - ζ‖ + ζ.im)) * poissonKernelUHP w x :=
                    mul_nonneg (by positivity) (poissonKernelUHP_nonneg hw.1 x)
                  rw [← ENNReal.ofReal_mul hnn_w]
        _ = ∫⁻ w, (∫⁻ x in E, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) *
              poissonKernelUHP w x * h_mk x) ∂volume) ∂μ :=
            lintegral_lintegral_swap hK_meas.aemeasurable
        _ = ∫⁻ w, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) *
              ∫ x in E, poissonKernelUHP w x * h x) ∂μ := by
            refine lintegral_congr_ae (hμ_ae.mono fun w hw ↦ ?_)
            have hint_Ph : IntegrableOn (fun x : ℝ ↦ poissonKernelUHP w x * h x) E volume := by
              refine (hh_int.norm.const_mul (1 / (Real.pi * w.im))).mono'
                ((integrable_poissonKernelUHP hw.1).aestronglyMeasurable.restrict.mul
                  hh_int.aestronglyMeasurable)
                ((ae_restrict_iff' hE.measurableSet).2 (.of_forall fun x _ ↦ ?_))
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hw.1 x)]
              exact mul_le_mul_of_nonneg_right (poissonKernelUHP_le hw.1 x) (abs_nonneg _)
            have h1 : ∫⁻ x in E, ENNReal.ofReal ((ζ.im / (‖w - ζ‖ + ζ.im)) *
                  poissonKernelUHP w x * h_mk x) =
                ∫⁻ x in E, ENNReal.ofReal (ζ.im / (‖w - ζ‖ + ζ.im)) *
                  ENNReal.ofReal (poissonKernelUHP w x * h x) := by
              refine lintegral_congr_ae ?_
              filter_upwards [hh_mk_ae] with x hx
              rw [← hx, mul_assoc, ENNReal.ofReal_mul (by positivity)]
            dsimp only
            rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal hint_Ph
                ((ae_restrict_iff' hE.measurableSet).2 (.of_forall fun x hx ↦
                  mul_nonneg (poissonKernelUHP_nonneg hw.1 x) (hh_nn x hx))),
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C_B * M *
              ((∫ x in E, h x) + ∫ t in E, |adjointKernelOp E ζ h hmem t|)) :=
            hsum_w
    rw [← ofReal_integral_eq_lintegral_ofReal hPhi_int hprod_nn] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff hRHS_nn).1 hlint_le
  · rw [integral_undef hPhi_int]; exact hRHS_nn

end

end Complex.Denjoy
