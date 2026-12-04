module

public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit Coupled Parabolic–ODE Base-Case Witnesses and Sharpness Counterexamples

Explicit base-case trajectories and hypothesis-sharpness counterexamples for coupled nonlocal
divergence-form parabolic–ODE Cauchy problems on $\mathbb{R}^d \times U$.

## Main declarations

- **Base cases**: `PDE.heatGaussianProfile`, `PDE.heatMassDecayODE`,
  `PDE.isRegularParabolicODESolutionOn_heatMassDecay`,
  `PDE.hasPrecompactParabolicODETrajectoryOn_heatMassDecay`,
  `PDE.maximalExistenceHorizon_heatMassDecay_eq_top`,
  `PDE.integral_heatGaussianProfile`, `PDE.eLpNorm_two_heatGaussianProfile`,
  `PDE.eLpNorm_two_gradient_heatGaussianProfile`, `PDE.linearDecayODE`,
  `PDE.isRegularParabolicODESolutionOn_zero_linearDecay`,
  `PDE.hasPrecompactParabolicODETrajectoryOn_zero_linearDecay`,
  `PDE.maximalExistenceHorizon_zero_linearDecay_eq_top`.
- **Sharpness counterexamples**: `PDE.isTemperedMomentWeightOn_const_one`,
  `PDE.not_isTemperedMomentWeightOn_exp_sq_norm`,
  `PDE.not_isClassicalParabolicDivSolutionOn_linear_gaussian`,
  `PDE.not_isAdmissibleParabolicODESystem_empty`,
  `PDE.not_isUniformlyEllipticDiffusion_neg_identity`,
  `PDE.not_isAdmissibleParabolicODEInitialData_zero_heatMassDecay`,
  `PDE.not_isAdmissibleParabolicODEInitialData_const_one`,
  `PDE.not_isWeakParabolicDivSolutionOn_const_one`,
  `PDE.not_isRegularParabolicODESolutionOn_const_one`,
  `PDE.not_hasPrecompactParabolicODETrajectoryOn_boundaryCollapse`,
  `PDE.not_exists_regular_continuation_boundaryCollapse`,
  `PDE.not_isLocallyLipschitzODEField_peano`,
  `PDE.isRegularParabolicODESolutionOn_peano_zero`,
  `PDE.isRegularParabolicODESolutionOn_peano_sq`,
  `PDE.isWeakParabolicDivSolutionOn_backwardHeatGaussian`,
  `PDE.eLpNorm_two_backwardHeatGaussian_gt`.
-/

namespace PDE

open Filter MeasureTheory Set TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### Private Gaussian calculus, scaling, and dominated-convergence helpers -/

section PrivateHelpers

variable {d m : ℕ}

private lemma toEuclideanLin_smul_one_apply (σ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = σ • v := by ext i; simp

private lemma isWeakParabolicDivSolutionOn_zero (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsWeakParabolicDivSolutionOn T A (fun _ ↦ 0) := by
  refine ⟨fun _ _ ↦ memWholeSpaceSobolevH1_zero, fun ψ _ ↦ ?_⟩
  have h2 : (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
      ((A t v).toEuclideanLin (wholeSpaceWeakGradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) v))) =
      0 := funext fun _ ↦ integral_eq_zero_of_ae
    (wholeSpaceWeakGradient_zero_ae.mono fun v hv ↦ by simp [hv])
  rw [h2]; exact ⟨by simp, integrableOn_zero, by simp⟩

private lemma isRegularParabolicODESolutionOn_zero_profile
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {y₀ : EuclideanSpace ℝ (Fin m)} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hT : 0 < T) (hy0 : y 0 = y₀) (hyU : ∀ t ∈ Set.Ico 0 T, y t ∈ U)
    (hy_cd : ContDiffOn ℝ 1 y (Set.Ioo 0 T)) (hy_lim : Tendsto y (𝓝[>] 0) (𝓝 y₀))
    (hy_ode : ∀ t ∈ Set.Ioo 0 T, deriv y t = B 0 (y t)) :
    IsRegularParabolicODESolutionOn U A B (0 : EuclideanSpace ℝ (Fin d) → ℝ) y₀ T
      (fun _ ↦ 0) y := by
  classical
  have hX0 : parabolicInitialSpaceENorm (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
    rw [parabolicInitialSpaceENorm_def,
      ite_eq_left_iff.mpr fun h ↦ absurd memWholeSpaceSobolevH1_zero h,
      weightedSpaceLENorm_apply, eLpNorm_congr_ae wholeSpaceWeakGradient_zero_ae]; simp
  exact ⟨hT, hy0, rfl, hyU, hy_cd, hy_lim, hy_ode,
    fun _ _ ↦ ⟨memParabolicInitialSpace_zero, Eventually.of_forall fun _ ↦ le_rfl⟩,
    fun _ _ ↦ by simp [hX0], by simp [weightedSpaceLENorm_apply],
    isWeakParabolicDivSolutionOn_zero T _⟩

private lemma lintegral_enorm_rpow_eq_ofReal_integral {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ⊤) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : MemLp f p volume) :
    ∫⁻ v, ‖f v‖ₑ ^ p.toReal = ENNReal.ofReal (∫ v, ‖f v‖ ^ p.toReal) := by
  have hp := ENNReal.toReal_pos hp0 hpTop
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_rpow hp0 hpTop)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact lintegral_congr fun v ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private lemma eLpNorm_two_smul_comp_inv_sqrt {F : Type*} [NormedAddCommGroup F]
    {f g : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hpt : ∀ v, ‖f v‖ ^ 2 = c ^ 2 * ‖g ((Real.sqrt a)⁻¹ • v)‖ ^ 2) :
    (eLpNorm f 2 volume).toReal = c * a ^ ((d : ℝ) / 4) * (eLpNorm g 2 volume).toReal := by
  have h2 : ∀ {h : EuclideanSpace ℝ (Fin d) → F}, MemLp h 2 volume →
      (eLpNorm h 2 volume).toReal = Real.sqrt (∫ v, ‖h v‖ ^ 2) := fun hh ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hh.aestronglyMeasurable, lintegral_enorm_rpow_eq_ofReal_integral two_ne_zero
        ENNReal.ofNat_ne_top hh, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
    simpa [Real.sqrt_eq_rpow] using congrArg (· ^ (1 / 2 : ℝ))
      (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _))
  rw [h2 hf, h2 hg]; simp_rw [hpt, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun v ↦ ‖g v‖ ^ 2) (Real.sqrt a)⁻¹ (hR := (inv_pos.mpr (Real.sqrt_pos.mpr ha)).le),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, ← mul_assoc,
    show Real.sqrt a ^ d = a ^ ((d : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; ring_nf,
    Real.sqrt_mul (mul_nonneg (sq_nonneg c) (Real.rpow_nonneg ha.le _)),
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, Real.sqrt_eq_rpow (a ^ _),
    ← Real.rpow_mul ha.le, show (d : ℝ) / 2 * (1 / 2) = (d : ℝ) / 4 by ring]

private lemma pointwiseDiv_smul_gradient_wholeSpaceGaussian (σ c b : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv (fun w ↦ (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin
        (gradient (wholeSpaceGaussian c b) w)) v =
      σ * (-2 * (d : ℝ) * b + 4 * b ^ 2 * ‖v‖ ^ 2) * wholeSpaceGaussian c b v := by
  rw [show (fun w ↦ (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin
        (gradient (wholeSpaceGaussian c b) w)) =
      fun w ↦ (-2 * σ * b * wholeSpaceGaussian c b w) • w by
    ext w i; rw [toEuclideanLin_smul_one_apply, gradient_wholeSpaceGaussian, smul_smul]
    simp only [PiLp.smul_apply, smul_eq_mul]; ring]
  have hα : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -2 * σ * b * wholeSpaceGaussian c b w)
      ((4 * σ * b ^ 2 * wholeSpaceGaussian c b v) • innerSL ℝ v) v :=
    ((hasFDerivAt_wholeSpaceGaussian c b v).const_mul (-2 * σ * b)).congr_fderiv
      (by rw [smul_smul]; congr 1; ring)
  rw [pointwiseDiv_eq_sum (hα.differentiableAt.fun_smul differentiableAt_fun_id)]
  have hterm : ∀ i : Fin d, fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦
        ((-2 * σ * b * wholeSpaceGaussian c b w) • w) i) v (EuclideanSpace.single i 1) =
      (-2 * σ * b + 4 * σ * b ^ 2 * (v i) ^ 2) * wholeSpaceGaussian c b v := fun i ↦ by
    change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦
        -2 * σ * b * wholeSpaceGaussian c b w * (EuclideanSpace.proj i) w) v _ = _
    rw [(hα.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt).fderiv]
    simp [EuclideanSpace.inner_single_right]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, show ∑ i : Fin d, (v i) ^ 2 = ‖v‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]]
  ring

private lemma isClassicalParabolicDivSolutionOn_scaledGaussian {T σ : ℝ} {a : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Set.Ioo 0 T, 0 < a t) (ha_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt a (4 * σ) t)
    (ha_cont : ContinuousOn a (Set.Ioo 0 T)) :
    IsClassicalParabolicDivSolutionOn T (fun _ _ ↦ σ • (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun t v ↦ (a t) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / a t)) := by
  set u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t v ↦ (a t) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / a t)
  have hu_eq : ∀ t, u t = wholeSpaceGaussian ((a t) ^ (-(d : ℝ) / 2)) (a t)⁻¹ := fun t ↦ by
    ext v; simp [u, wholeSpaceGaussian_apply, div_eq_inv_mul]
  have hdu : ∀ t ∈ Set.Ioo 0 T, ∀ v : EuclideanSpace ℝ (Fin d), HasDerivAt (fun s ↦ u s v)
      (σ * (-2 * (d : ℝ) * (a t)⁻¹ + 4 * (a t)⁻¹ ^ 2 * ‖v‖ ^ 2) * u t v) t := fun t ht v ↦ by
    have hp := ha_pos t ht
    refine (((ha_deriv t ht).rpow_const (p := -(d : ℝ) / 2) (Or.inl hp.ne')).fun_mul
      ((hasDerivAt_const t (-‖v‖ ^ 2)).fun_div (ha_deriv t ht) hp.ne').exp).congr_deriv ?_
    rw [show (a t) ^ (-(d : ℝ) / 2 - 1) = (a t) ^ (-(d : ℝ) / 2) * (a t)⁻¹ by
      rw [Real.rpow_sub hp, Real.rpow_one, div_eq_mul_inv]]
    simp only [u]; field_simp [hp.ne']; ring
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioo 0 T ×ˢ Set.univ
  have ha_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ a p.1) S :=
    ha_cont.comp continuousOn_fst fun p hp ↦ hp.1
  have hinv_p := ha_p.inv₀ fun p hp ↦ (ha_pos p.1 hp.1).ne'
  have hnorm_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖ ^ 2) S :=
    (continuous_norm.pow 2).comp_continuousOn continuousOn_snd
  have hu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2) S :=
    (ha_p.rpow_const fun p hp ↦ Or.inl (ha_pos p.1 hp.1).ne').fun_mul
      (by simpa only [Function.comp_def, Pi.inv_apply, div_eq_mul_inv] using
        Real.continuous_exp.comp_continuousOn (hnorm_p.fun_neg.fun_mul hinv_p))
  refine ⟨fun t _ ↦ by rw [hu_eq t]; exact (contDiff_wholeSpaceGaussian _ _).of_le (by simp),
    fun t ht v ↦ (hdu t ht v).differentiableAt, hu_cont,
    ContinuousOn.congr ((continuousOn_const.fun_mul ((continuousOn_const.fun_mul hinv_p).fun_add
      ((continuousOn_const.fun_mul (hinv_p.pow 2)).fun_mul hnorm_p))).fun_mul hu_cont)
      (fun p hp ↦ (hdu p.1 hp.1 p.2).deriv),
    fun i ↦ ContinuousOn.congr
      (f := fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ -2 * (a p.1)⁻¹ * u p.1 p.2 * p.2 i)
      (((continuousOn_const.fun_mul hinv_p).fun_mul hu_cont).fun_mul
        ((EuclideanSpace.proj i).continuous.comp_continuousOn continuousOn_snd))
      fun p _ ↦ by rw [hu_eq p.1, gradient_wholeSpaceGaussian, ← hu_eq p.1]; simp [PiLp.smul_apply],
    fun t ht v ↦ by
      rw [(hdu t ht v).deriv, hu_eq t, pointwiseDiv_smul_gradient_wholeSpaceGaussian]⟩

private lemma eLpNorm_two_scaledGaussian_toReal {a : ℝ} (ha : 0 < a) :
    (eLpNorm (wholeSpaceGaussian (d := d) (a ^ (-(d : ℝ) / 2)) a⁻¹) 2 volume).toReal =
      a ^ (-(d : ℝ) / 4) * (eLpNorm (wholeSpaceGaussian (d := d) 1 1) 2 volume).toReal := by
  rw [eLpNorm_two_smul_comp_inv_sqrt (d := d) (c := a ^ (-(d : ℝ) / 2))
      (memLp_two_wholeSpaceGaussian _ (inv_pos.mpr ha)) (memLp_two_wholeSpaceGaussian 1 one_pos) ha
      (Real.rpow_nonneg ha.le _) fun v ↦ by
        simp only [wholeSpaceGaussian_apply, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr (Real.sqrt_pos.mpr ha)).le, mul_pow, inv_pow,
          Real.sq_sqrt ha.le, one_mul, neg_mul, Real.norm_eq_abs, sq_abs],
    ← Real.rpow_add ha]; congr 2; ring

private lemma eLpNorm_two_gradient_scaledGaussian_toReal {a : ℝ} (ha : 0 < a) :
    (eLpNorm (wholeSpaceWeakGradient (wholeSpaceGaussian (d := d) (a ^ (-(d : ℝ) / 2)) a⁻¹))
        2 volume).toReal = a ^ (-((d : ℝ) / 4 + 1 / 2)) *
        (eLpNorm (wholeSpaceWeakGradient (wholeSpaceGaussian (d := d) 1 1)) 2 volume).toReal := by
  have hae : ∀ c {b : ℝ}, wholeSpaceWeakGradient (wholeSpaceGaussian (d := d) c b) =ᵐ[volume]
      gradient (wholeSpaceGaussian c b) := fun c b ↦
    wholeSpaceWeakGradient_of_contDiff_ae ((contDiff_wholeSpaceGaussian c b).of_le (by simp))
  rw [eLpNorm_congr_ae (hae _), eLpNorm_congr_ae (hae _), eLpNorm_two_smul_comp_inv_sqrt
      ((memWholeSpaceSobolevH1_wholeSpaceGaussian (d := d) _
        (inv_pos.mpr ha)).memLp_wholeSpaceWeakGradient.ae_eq (hae _))
      ((memWholeSpaceSobolevH1_wholeSpaceGaussian (d := d) 1
        one_pos).memLp_wholeSpaceWeakGradient.ae_eq (hae _))
      ha (by positivity) (c := a ^ (-(d : ℝ) / 2) * a⁻¹ * Real.sqrt a) fun v ↦ by
        simp only [gradient_wholeSpaceGaussian, wholeSpaceGaussian_apply, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr (Real.sqrt_pos.mpr ha)).le,
          Real.norm_eq_abs, mul_pow, sq_abs, one_mul, neg_mul, inv_pow, Real.sq_sqrt ha.le]
        field_simp [ha.ne']]
  congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add ha, ← Real.rpow_add ha,
    ← Real.rpow_add ha]; congr 1; ring

private lemma tendsto_eLpNorm_sub_zero_of_dom {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ⊤) {f : ℝ → EuclideanSpace ℝ (Fin d) → E}
    {t₀ : ℝ} {U : Set ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hU : U ∈ 𝓝 t₀)
    (hf : ∀ t ∈ U, MemLp (f t) p volume) (hg : MemLp g p volume)
    (hdom : ∀ t ∈ U, ∀ v, ‖f t v‖ ≤ g v) (hcont : ∀ v, ContinuousAt (fun t ↦ f t v) t₀) :
    Tendsto (fun t ↦ eLpNorm (fun v ↦ f t v - f t₀ v) p volume) (𝓝 t₀) (𝓝 0) := by
  have ht₀ : t₀ ∈ U := mem_of_mem_nhds hU
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
  have hint : Tendsto (fun t ↦ ∫ v, ‖f t v - f t₀ v‖ ^ p.toReal) (𝓝 t₀) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (F := fun t v ↦ ‖f t v - f t₀ v‖ ^ p.toReal) (f := fun _ ↦ (0 : ℝ))
      (fun v ↦ ‖2 * g v‖ ^ p.toReal)
      (Filter.eventually_of_mem hU fun t ht ↦
        (((hf t ht).sub (hf t₀ ht₀)).integrable_norm_rpow hp0 hpTop).aestronglyMeasurable)
      (Filter.eventually_of_mem hU fun t ht ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          ((norm_sub_le (f t v) (f t₀ v)).trans ((add_le_add (hdom t ht v) (hdom t₀ ht₀ v)).trans
            (by rw [← two_mul]; exact le_abs_self _))) hp.le)
      ((hg.const_mul 2).integrable_norm_rpow hp0 hpTop) (Eventually.of_forall fun v ↦ by
        simpa [sub_self, Real.zero_rpow hp.ne'] using
          (((hcont v).fun_sub (continuousAt_const (y := f t₀ v))).norm.rpow_const
            (Or.inr hp.le)).tendsto)
  exact (by simpa [Function.comp_def, Real.zero_rpow (inv_pos.mpr hp).ne', ENNReal.ofReal_zero]
    using (ENNReal.continuous_ofReal.comp
      (Real.continuous_rpow_const (inv_pos.mpr hp).le)).tendsto 0 |>.comp hint :
      Tendsto (fun t ↦ ENNReal.ofReal ((∫ v, ‖f t v - f t₀ v‖ ^ p.toReal) ^ p.toReal⁻¹))
        (𝓝 t₀) (𝓝 0)).congr' (Filter.eventually_of_mem hU fun t ht ↦ by
      have hsub : MemLp (fun v ↦ f t v - f t₀ v) p volume := (hf t ht).sub (hf t₀ ht₀)
      symm; dsimp only
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop hsub.aestronglyMeasurable,
        lintegral_enorm_rpow_eq_ofReal_integral hp0 hpTop hsub, one_div,
        ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (inv_pos.mpr hp).le])

end PrivateHelpers

end PDE

@[expose] public section

namespace PDE

open Filter MeasureTheory Set TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### Base Case 1: Heat–mass-decay Gaussian trajectory and dissipation identities -/

section HeatMassDecayBaseCase

/-- Open half-space parameter domain $U_{\mathrm{hm}} = \{y \in \mathbb{R}^m : y_0 > 0\}$. -/
def heatMassDecayDomain (m : ℕ) [NeZero m] : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | 0 < y (0 : Fin m)}

/-- Membership criterion for the half-space domain $U_{\mathrm{hm}}$. -/
@[simp, grind =] lemma mem_heatMassDecayDomain_iff {m : ℕ} [NeZero m]
    {y : EuclideanSpace ℝ (Fin m)} : y ∈ heatMassDecayDomain m ↔ 0 < y (0 : Fin m) := Iff.rfl

/-- Constant identity diffusion matrix $A(y, v) = I_d$. -/
def identityDiffusion (d m : ℕ) :
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ 1

/-- Pointwise evaluation of the constant identity diffusion matrix $I_d$. -/
@[simp, grind =] lemma identityDiffusion_apply (d m : ℕ) (y : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin d)) : identityDiffusion d m y v = 1 := rfl

/-- Nonlocal mass-decay ODE vector field $B_{\mathrm{hm}}(u, y) = -(\int_{\mathbb{R}^d} u)\, y$. -/
noncomputable def heatMassDecayField (d m : ℕ) :
    (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
  fun u y ↦ -(∫ v, u v) • y

/-- Pointwise evaluation of the nonlocal mass-decay vector field $B_{\mathrm{hm}}$. -/
@[simp, grind =] lemma heatMassDecayField_apply (d m : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : heatMassDecayField d m u y = -(∫ v, u v) • y := rfl

/-- Shifted Gaussian heat profile $G(t, v) = (1 + 4 t)^{-d/2} \exp(-\|v\|^2 / (1 + 4 t))$. -/
noncomputable def heatGaussianProfile (d : ℕ) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + 4 * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (1 + 4 * t))

/-- Pointwise evaluation of the shifted Gaussian heat profile $G(t, v)$. -/
@[simp, grind =] lemma heatGaussianProfile_apply (d : ℕ) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    heatGaussianProfile d t v =
      (1 + 4 * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (1 + 4 * t)) := rfl

/-- Expresses $G(t, \cdot)$ as a scaled `wholeSpaceGaussian`. -/
lemma heatGaussianProfile_eq_wholeSpaceGaussian (d : ℕ) (t : ℝ) : heatGaussianProfile d t =
    wholeSpaceGaussian ((1 + 4 * t) ^ (-(d : ℝ) / 2)) (1 + 4 * t)⁻¹ := by
  ext v; simp [heatGaussianProfile_apply, wholeSpaceGaussian_apply, div_eq_inv_mul]

/-- At $t = 0$, the heat Gaussian profile reduces to the unit Gaussian $e^{-\|v\|^2}$. -/
@[simp] lemma heatGaussianProfile_zero (d : ℕ) :
    heatGaussianProfile d 0 = wholeSpaceGaussian (d := d) 1 1 := by
  rw [heatGaussianProfile_eq_wholeSpaceGaussian]; simp

/-- Exponentially decaying ODE trajectory $y_{\mathrm{hm}}(t) = e^{-\pi^{d/2} t} y_0$. -/
noncomputable def heatMassDecayODE (d m : ℕ) (y₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) := Real.exp (-(Real.pi ^ ((d : ℝ) / 2)) * t) • y₀

/-- Pointwise evaluation of the exponential mass-decay ODE trajectory $y_{\mathrm{hm}}(t)$. -/
@[simp, grind =] lemma heatMassDecayODE_apply (d m : ℕ) (y₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    heatMassDecayODE d m y₀ t = Real.exp (-(Real.pi ^ ((d : ℝ) / 2)) * t) • y₀ := rfl

/-- Initial value $y_{\mathrm{hm}}(0) = y_0$ of the heat–mass-decay ODE trajectory. -/
lemma heatMassDecayODE_zero (d m : ℕ) (y₀ : EuclideanSpace ℝ (Fin m)) :
    heatMassDecayODE d m y₀ 0 = y₀ := by simp [heatMassDecayODE_apply]

/-- Constant identity diffusion $I_d$ is uniformly elliptic with bounded derivatives on any $U$. -/
theorem isUniformlyEllipticDiffusion_identity {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) :
    IsUniformlyEllipticDiffusion U (identityDiffusion d m) :=
  ⟨fun _ _ _ ↦ Matrix.isSymm_one, fun _ _ ↦ contDiffOn_const,
    fun _ _ _ ↦ ⟨1, 1, zero_lt_one, le_rfl, fun _ _ _ ξ ↦ by
      rw [identityDiffusion_apply, show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ = ξ by simp,
        real_inner_self_eq_norm_sq, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩,
    fun _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ ↦ by
      simp [identityDiffusion_apply, iteratedFDeriv_const_of_ne]⟩⟩

/-- The coupled heat–mass-decay system $(U_{\mathrm{hm}}, I_d, B_{\mathrm{hm}})$ is admissible. -/
theorem isAdmissibleParabolicODESystem_heatMassDecay (d m : ℕ) [NeZero m] :
    IsAdmissibleParabolicODESystem (heatMassDecayDomain m) (identityDiffusion d m)
      (heatMassDecayField d m) := by
  refine ⟨isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin m)).continuous,
    ⟨EuclideanSpace.single (0 : Fin m) 1, by simp⟩,
    isUniformlyEllipticDiffusion_identity (heatMassDecayDomain m),
    ⟨fun _ _ _ _ heq ↦ by simp [heatMassDecayField_apply, integral_congr_ae heq],
      fun K _ hK M hM ↦ ?_⟩⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  refine ⟨max R 0 + M, add_nonneg (le_max_right R 0) hM, fun u₁ u₂ hu₁ hu₂ _ hM₂ y₁ hy₁ y₂ _ ↦ ?_⟩
  have hy₁_le : ‖y₁‖ ≤ max R 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy₁ : ‖y₁‖ ≤ R).trans
      (le_max_left R 0)
  have h1 : |(∫ v, u₁ v) - ∫ v, u₂ v| ≤ weightedSpaceLNorm 1 (u₁ - u₂) := by
    rw [← integral_sub (hu₁.1.integrable zero_le_one) (hu₂.1.integrable zero_le_one)]
    exact abs_integral_le_weightedSpaceLNorm_one (hu₁.sub hu₂)
  have hsplit : ‖heatMassDecayField d m u₁ y₁ - heatMassDecayField d m u₂ y₂‖ ≤
      |(∫ v, u₁ v) - ∫ v, u₂ v| * ‖y₁‖ + |∫ v, u₂ v| * ‖y₁ - y₂‖ := by
    rw [show heatMassDecayField d m u₁ y₁ - heatMassDecayField d m u₂ y₂ =
        ((∫ v, u₂ v) - ∫ v, u₁ v) • y₁ + (-(∫ v, u₂ v)) • (y₁ - y₂) by
      simp only [heatMassDecayField_apply, neg_smul, smul_sub, sub_smul]; abel]
    simpa [norm_smul, abs_sub_comm] using
      norm_add_le (((∫ v, u₂ v) - ∫ v, u₁ v) • y₁) ((-(∫ v, u₂ v)) • (y₁ - y₂))
  nlinarith [abs_integral_le_weightedSpaceLNorm_one hu₂, weightedSpaceLNorm_nonneg 1 (u₁ - u₂),
    norm_nonneg y₁, norm_nonneg (y₁ - y₂), le_max_right R 0, abs_nonneg ((∫ v, u₁ v) - ∫ v, u₂ v)]

/-- The heat–mass-decay system is $\mathrm{O}(d)$-equivariant. -/
theorem isRotationallySymmetricParabolicODE_heatMassDecay (d m : ℕ) [NeZero m] :
    IsRotationallySymmetricParabolicODE (heatMassDecayDomain m) (identityDiffusion d m)
      (heatMassDecayField d m) :=
  ⟨fun _ _ _ _ _ _ ↦ by simp [identityDiffusion_apply], fun R u _ _ _ ↦ by
    simp only [heatMassDecayField_apply]; congr 2
    exact R.measurePreserving.integral_comp' (f := R.toMeasurableEquiv) u⟩

/-- For $y_0 \in U_{\mathrm{hm}}$, $(e^{-\|v\|^2}, y_0)$ is admissible Cauchy initial data. -/
theorem isAdmissibleParabolicODEInitialData_heatMassDecay {d m : ℕ} [NeZero m]
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ heatMassDecayDomain m) :
    IsAdmissibleParabolicODEInitialData (heatMassDecayDomain m)
      (wholeSpaceGaussian (d := d) 1 1) y₀ :=
  ⟨memParabolicInitialSpace_wholeSpaceGaussian 1 one_pos,
    Eventually.of_forall fun v ↦ wholeSpaceGaussian_nonneg zero_le_one 1 v, hy₀⟩

/-- $G(t, v)$ is a classical $C^{1,2}$ solution of the heat equation $\partial_t G = \Delta G$. -/
theorem isClassicalParabolicDivSolutionOn_heatGaussianProfile (d : ℕ) (T : ℝ) :
    IsClassicalParabolicDivSolutionOn T (fun _ _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (heatGaussianProfile d) := by
  unfold heatGaussianProfile
  simpa using isClassicalParabolicDivSolutionOn_scaledGaussian (d := d) (T := T) (σ := 1)
    (a := fun t ↦ 1 + 4 * t) (fun _ ht ↦ by linarith [ht.1])
    (fun t _ ↦ by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul 4))
    (by fun_prop)

/-- $G(t, v)$ is a weak divergence-form parabolic solution on $(0, T) \times \mathbb{R}^d$. -/
theorem isWeakParabolicDivSolutionOn_heatGaussianProfile (d : ℕ) (T : ℝ) :
    IsWeakParabolicDivSolutionOn T (fun _ _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (heatGaussianProfile d) :=
  (isClassicalParabolicDivSolutionOn_heatGaussianProfile d T).isWeakParabolicDivSolutionOn
    (fun t ht ↦ by
      rw [heatGaussianProfile_eq_wholeSpaceGaussian]
      exact memWholeSpaceSobolevH1_wholeSpaceGaussian _ (inv_pos.mpr (by linarith [ht.1])))
    (fun _ _ ↦ continuousOn_const) (fun _ _ _ _ ↦ contDiff_const)

/-- Exact mass conservation: $\int_{\mathbb{R}^d} G(t, v)\,dv = \pi^{d/2}$ for all $t \ge 0$. -/
theorem integral_heatGaussianProfile (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v : EuclideanSpace ℝ (Fin d), heatGaussianProfile d t v) = Real.pi ^ ((d : ℝ) / 2) := by
  have ha : 0 < 1 + 4 * t := by linarith
  rw [heatGaussianProfile_eq_wholeSpaceGaussian, integral_wholeSpaceGaussian _ (inv_pos.mpr ha),
    div_inv_eq_mul, Real.mul_rpow Real.pi_pos.le ha.le, ← mul_assoc,
    mul_comm ((1 + 4 * t) ^ _), mul_assoc, ← Real.rpow_add ha,
    show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]

/-- Mass conservation relative to $t = 0$: $\int G(t) = \int G(0)$ for all $t \ge 0$. -/
theorem integral_heatGaussianProfile_eq_zero (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v : EuclideanSpace ℝ (Fin d), heatGaussianProfile d t v) =
      ∫ v : EuclideanSpace ℝ (Fin d), heatGaussianProfile d 0 v := by
  rw [integral_heatGaussianProfile d ht, integral_heatGaussianProfile d le_rfl]

/-- Exact $L^2(\mathbb{R}^d)$ dissipation: $\|G(t)\|_{L^2} = (1 + 4 t)^{-d/4} \|G(0)\|_{L^2}$. -/
theorem eLpNorm_two_heatGaussianProfile (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (eLpNorm (heatGaussianProfile d t) 2 volume).toReal =
      (1 + 4 * t) ^ (-(d : ℝ) / 4) * (eLpNorm (heatGaussianProfile d 0) 2 volume).toReal := by
  rw [heatGaussianProfile_eq_wholeSpaceGaussian, heatGaussianProfile_zero]
  exact eLpNorm_two_scaledGaussian_toReal (by linarith)

/-- Monotone $L^2(\mathbb{R}^d)$ dissipation $\|G(t)\|_{L^2} \le \|G(0)\|_{L^2}$ ($t \ge 0$). -/
theorem eLpNorm_two_heatGaussianProfile_le (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (eLpNorm (heatGaussianProfile d t) 2 volume).toReal ≤
      (eLpNorm (heatGaussianProfile d 0) 2 volume).toReal := by
  rw [eLpNorm_two_heatGaussianProfile d ht]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) d]))

/-- Exact $H^1$ gradient dissipation:
$\|\nabla_v G(t)\|_{L^2} = (1 + 4 t)^{-(d/4 + 1/2)} \|\nabla_v G(0)\|_{L^2}$ for all $t \ge 0$. -/
theorem eLpNorm_two_gradient_heatGaussianProfile (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (eLpNorm (wholeSpaceWeakGradient (heatGaussianProfile d t)) 2 volume).toReal =
      (1 + 4 * t) ^ (-((d : ℝ) / 4 + 1 / 2)) *
        (eLpNorm (wholeSpaceWeakGradient (heatGaussianProfile d 0)) 2 volume).toReal := by
  rw [heatGaussianProfile_eq_wholeSpaceGaussian, heatGaussianProfile_zero]
  exact eLpNorm_two_gradient_scaledGaussian_toReal (by linarith)

/-- Monotone $H^1$ gradient dissipation $\|\nabla_v G(t)\|_{L^2} \le \|\nabla_v G(0)\|_{L^2}$. -/
theorem eLpNorm_two_gradient_heatGaussianProfile_le (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (eLpNorm (wholeSpaceWeakGradient (heatGaussianProfile d t)) 2 volume).toReal ≤
      (eLpNorm (wholeSpaceWeakGradient (heatGaussianProfile d 0)) 2 volume).toReal := by
  rw [eLpNorm_two_gradient_heatGaussianProfile d ht]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) d]))

private lemma norm_heatGaussianProfile_le {d : ℕ} {t a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (hlo : a₀ ≤ 1 + 4 * t) (hhi : 1 + 4 * t ≤ a₁) (v : EuclideanSpace ℝ (Fin d)) :
    ‖heatGaussianProfile d t v‖ ≤ wholeSpaceGaussian (a₀ ^ (-(d : ℝ) / 2)) a₁⁻¹ v := by
  rw [heatGaussianProfile_apply, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _)), wholeSpaceGaussian_apply]
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos ha₀ hlo (by linarith [Nat.cast_nonneg (α := ℝ) d]))
    (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (Real.rpow_nonneg ha₀.le _)
  rw [div_eq_inv_mul, mul_neg, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hhi) (sq_nonneg _)

private lemma tendsto_heatGaussianProfile_enorm (d : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun t ↦ weightedSpaceLENorm 1 (heatGaussianProfile d t - heatGaussianProfile d t₀))
        (𝓝 t₀) (𝓝 0) ∧ Tendsto (fun t ↦ parabolicInitialSpaceENorm
          (heatGaussianProfile d t - heatGaussianProfile d t₀)) (𝓝 t₀) (𝓝 0) := by
  set U : Set ℝ := Set.Ioo (t₀ - 1 / 8) (t₀ + 1 / 8)
  have hU : U ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  set amax : ℝ := 2 * (1 + 4 * t₀); set C₀ : ℝ := (1 / 2 : ℝ) ^ (-(d : ℝ) / 2)
  have hamax : 0 < amax := by positivity
  have hdomG : ∀ t ∈ U, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖heatGaussianProfile d t v‖ ≤ wholeSpaceGaussian C₀ amax⁻¹ v := fun t ht v ↦
    norm_heatGaussianProfile_le (by positivity) (by linarith [ht.1]) (by linarith [ht.2]) v
  have hmemX : ∀ t ∈ U, MemParabolicInitialSpace (heatGaussianProfile d t) := fun t ht ↦ by
    rw [heatGaussianProfile_eq_wholeSpaceGaussian]
    exact memParabolicInitialSpace_wholeSpaceGaussian _ (inv_pos.mpr (by linarith [ht.1]))
  have ha_cont : ContinuousAt (fun t : ℝ ↦ 1 + 4 * t) t₀ := by fun_prop
  have hcont_t : ∀ v : EuclideanSpace ℝ (Fin d), ContinuousAt (fun t ↦ heatGaussianProfile d t v)
      t₀ := fun v ↦ (ha_cont.rpow_const (Or.inl (by linarith))).fun_mul (by
        simpa only [Function.comp_def, Pi.inv_apply, div_eq_mul_inv] using
          Real.continuous_exp.continuousAt.comp
            (continuousAt_const (y := -‖v‖ ^ 2).fun_mul (ha_cont.inv₀ (by linarith))))
  have hL : Tendsto (fun t ↦ weightedSpaceLENorm 1
      (heatGaussianProfile d t - heatGaussianProfile d t₀)) (𝓝 t₀) (𝓝 0) := by
    simpa only [weightedSpaceLENorm_apply, add_zero, Pi.sub_def] using
      ((tendsto_eLpNorm_sub_zero_of_dom one_ne_zero ENNReal.one_ne_top
        (f := fun t v ↦ japaneseBracket v ^ (1 : ℝ) * heatGaussianProfile d t v) hU
        (fun t ht ↦ memLp_one_iff_integrable.mpr (hmemX t ht).1.1)
        (memLp_one_iff_integrable.mpr (memWeightedL1_wholeSpaceGaussian 1 C₀ (inv_pos.mpr hamax)))
        (fun t ht v ↦ by
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) _)]
          exact mul_le_mul_of_nonneg_left (hdomG t ht v)
            (Real.rpow_nonneg (japaneseBracket_nonneg v) _))
        (fun v ↦ continuousAt_const.fun_mul (hcont_t v))).congr
          fun _ ↦ by congr 1; ext v; simp [mul_sub]).add
      (tendsto_eLpNorm_sub_zero_of_dom two_ne_zero ENNReal.ofNat_ne_top hU
        (fun t ht ↦ (hmemX t ht).1.2) (memLp_two_wholeSpaceGaussian C₀ (inv_pos.mpr hamax))
        hdomG hcont_t)
  have hg_ae : ∀ s, wholeSpaceWeakGradient (heatGaussianProfile d s) =ᵐ[volume]
      gradient (heatGaussianProfile d s) := fun s ↦ by
    rw [heatGaussianProfile_eq_wholeSpaceGaussian]
    exact wholeSpaceWeakGradient_of_contDiff_ae ((contDiff_wholeSpaceGaussian _ _).of_le (by simp))
  have hgrad_lim : Tendsto (fun t ↦ eLpNorm
      (wholeSpaceWeakGradient (heatGaussianProfile d t - heatGaussianProfile d t₀)) 2 volume)
      (𝓝 t₀) (𝓝 0) :=
    (tendsto_eLpNorm_sub_zero_of_dom two_ne_zero ENNReal.ofNat_ne_top
      (f := fun t v ↦ gradient (heatGaussianProfile d t) v)
      (g := fun v ↦ 4 * japaneseBracket v * wholeSpaceGaussian C₀ amax⁻¹ v) hU
      (fun t ht ↦ (hmemX t ht).2.memLp_wholeSpaceWeakGradient.ae_eq (hg_ae t))
      (by
        rw [memLp_two_iff_integrable_sq_norm ((continuous_const.fun_mul continuous_japaneseBracket)
          |>.fun_mul (contDiff_wholeSpaceGaussian _ _).continuous).aestronglyMeasurable]
        refine (memWeightedL1_wholeSpaceGaussian 2 (16 * C₀ ^ 2)
          (mul_pos two_pos (inv_pos.mpr hamax))).congr (Eventually.of_forall fun v ↦ ?_)
        simp only [wholeSpaceGaussian_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf)
      (fun t ht v ↦ by
        rw [heatGaussianProfile_eq_wholeSpaceGaussian, gradient_wholeSpaceGaussian,
          ← heatGaussianProfile_eq_wholeSpaceGaussian, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos (inv_pos.mpr (by linarith [ht.1]))]
        have hinv : (1 + 4 * t)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith [ht.1]) two_pos]; linarith [ht.1]
        have h1 : 2 * (1 + 4 * t)⁻¹ * |heatGaussianProfile d t v| ≤
            4 * wholeSpaceGaussian C₀ amax⁻¹ v :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hinv zero_le_two) (hdomG t ht v) (abs_nonneg _)
            (by positivity)).trans_eq (by ring)
        nlinarith [norm_le_japaneseBracket v, norm_nonneg v,
          wholeSpaceGaussian_nonneg (show 0 ≤ C₀ from Real.rpow_nonneg (by positivity) _) amax⁻¹ v])
      (fun v ↦ by
        rw [show (fun t ↦ gradient (heatGaussianProfile d t) v) =
            fun t ↦ (-2 * (1 + 4 * t)⁻¹ * heatGaussianProfile d t v) • v from funext fun t ↦ by
          rw [heatGaussianProfile_eq_wholeSpaceGaussian, gradient_wholeSpaceGaussian,
            ← heatGaussianProfile_eq_wholeSpaceGaussian]]
        exact ((continuousAt_const.fun_mul (ha_cont.inv₀ (by linarith))).fun_mul
          (hcont_t v)).fun_smul continuousAt_const)).congr'
      (Filter.eventually_of_mem hU fun t ht ↦ (eLpNorm_congr_ae
        ((wholeSpaceWeakGradient_sub_ae (hmemX t ht).2
          (hmemX t₀ ⟨by linarith, by linarith⟩).2).trans ((hg_ae t).sub (hg_ae t₀)))).symm)
  refine ⟨hL, (by simpa only [add_zero] using hL.add hgrad_lim : Tendsto (fun t ↦
    weightedSpaceLENorm 1 (heatGaussianProfile d t - heatGaussianProfile d t₀) +
      eLpNorm (wholeSpaceWeakGradient (heatGaussianProfile d t - heatGaussianProfile d t₀))
        2 volume) (𝓝 t₀) (𝓝 0)).congr' (Filter.eventually_of_mem hU fun t ht ↦ ?_)⟩
  classical
  dsimp only
  rw [parabolicInitialSpaceENorm_def, ite_eq_left_iff.mpr fun h ↦
    absurd ((hmemX t ht).2.sub (hmemX t₀ ⟨by linarith, by linarith⟩).2) h]

private lemma hasDerivAt_heatMassDecayODE (d m : ℕ) (y₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (heatMassDecayODE d m y₀)
      (-(Real.pi ^ ((d : ℝ) / 2)) • heatMassDecayODE d m y₀ t) t :=
  (((hasDerivAt_id t).const_mul (-(Real.pi ^ ((d : ℝ) / 2)))).exp.smul_const y₀).congr_deriv
    (by simp [heatMassDecayODE_apply, smul_smul, mul_comm])

/-- For $y_0 \in U_{\mathrm{hm}}$ and $T > 0$, $(G, y_{\mathrm{hm}})$ is a regular solution. -/
theorem isRegularParabolicODESolutionOn_heatMassDecay {d m : ℕ} [NeZero m]
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ heatMassDecayDomain m) {T : ℝ} (hT : 0 < T) :
    IsRegularParabolicODESolutionOn (heatMassDecayDomain m) (identityDiffusion d m)
      (heatMassDecayField d m) (wholeSpaceGaussian (d := d) 1 1) y₀ T
      (heatGaussianProfile d) (heatMassDecayODE d m y₀) := by
  have hy_cd : ContDiff ℝ ∞ (heatMassDecayODE d m y₀) := by unfold heatMassDecayODE; fun_prop
  refine ⟨hT, heatMassDecayODE_zero d m y₀, heatGaussianProfile_zero d,
    fun t _ ↦ by simp [heatMassDecayODE_apply, mul_pos (Real.exp_pos _) hy₀],
    (hy_cd.of_le (by simp)).contDiffOn,
    by simpa using (hy_cd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds,
    fun t ht ↦ by rw [(hasDerivAt_heatMassDecayODE d m y₀ t).deriv, heatMassDecayField_apply,
      integral_heatGaussianProfile d ht.1.le],
    fun t ht ↦ by
      rw [heatGaussianProfile_eq_wholeSpaceGaussian]
      exact ⟨memParabolicInitialSpace_wholeSpaceGaussian _ (inv_pos.mpr (by linarith [ht.1])),
        Eventually.of_forall fun v ↦
          wholeSpaceGaussian_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) _ v⟩,
    fun t₀ ht₀ ↦ (tendsto_heatGaussianProfile_enorm d ht₀.1.le).2,
    by rw [← heatGaussianProfile_zero d]
       exact (tendsto_heatGaussianProfile_enorm d le_rfl).1.mono_left nhdsWithin_le_nhds,
    isWeakParabolicDivSolutionOn_heatGaussianProfile d T⟩

/-- For $y_0 \in U_{\mathrm{hm}}$, $(G, y_{\mathrm{hm}})$ is precompact on $[0, T)$. -/
theorem hasPrecompactParabolicODETrajectoryOn_heatMassDecay {d m : ℕ} [NeZero m]
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ heatMassDecayDomain m) (T : ℝ) :
    HasPrecompactParabolicODETrajectoryOn (heatMassDecayDomain m) T
      (heatGaussianProfile d) (heatMassDecayODE d m y₀) := by
  set bT := (1 + 4 * max T 0)⁻¹; have hbT : 0 < bT := inv_pos.mpr (by linarith [le_max_right T 0])
  refine ⟨⟨heatMassDecayODE d m y₀ '' Set.Icc 0 T,
      by rintro _ ⟨t, _, rfl⟩; simp [heatMassDecayODE_apply, mul_pos (Real.exp_pos _) hy₀],
      isCompact_Icc.image (by unfold heatMassDecayODE; fun_prop),
      fun t ht ↦ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩⟩,
    ⟨Real.pi ^ ((d : ℝ) / 2) * ‖y₀‖, by positivity, fun t ht ↦ ?_⟩,
    ⟨lpNorm (fun v : EuclideanSpace ℝ (Fin d) ↦
        japaneseBracket v ^ (1 : ℝ) * wholeSpaceGaussian 1 bT v) 1 volume +
      lpNorm (heatGaussianProfile d 0) 2 volume +
      lpNorm (wholeSpaceWeakGradient (heatGaussianProfile d 0)) 2 volume,
      add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg,
      fun t ht ↦ ?_⟩⟩
  · refine ⟨(hasDerivAt_heatMassDecayODE d m y₀ t).differentiableAt, ?_⟩
    rw [(hasDerivAt_heatMassDecayODE d m y₀ t).deriv, heatMassDecayODE_apply, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg y₀)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.rpow_nonneg Real.pi_pos.le _)) ht.1.le)))
      (Real.rpow_nonneg Real.pi_pos.le _)
  · have hX : MemParabolicInitialSpace (heatGaussianProfile d t) := by
      rw [heatGaussianProfile_eq_wholeSpaceGaussian]
      exact memParabolicInitialSpace_wholeSpaceGaussian _ (inv_pos.mpr (by linarith [ht.1]))
    rw [← ENNReal.ofReal_toReal (memParabolicInitialSpace_iff_enorm_lt_top.mp hX).ne,
      ← hX.parabolicInitialSpaceNorm_eq_toReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_apply]
    refine add_le_add (add_le_add ?_ (eLpNorm_two_heatGaussianProfile_le d ht.1.le))
      (eLpNorm_two_gradient_heatGaussianProfile_le d ht.1.le)
    refine ENNReal.toReal_mono
      (memLp_one_iff_integrable.mpr (memWeightedL1_wholeSpaceGaussian 1 1 hbT)).eLpNorm_lt_top.ne
      (eLpNorm_mono (by
        rw [heatGaussianProfile_eq_wholeSpaceGaussian]
        exact (memWeightedL1_wholeSpaceGaussian 1 _
          (inv_pos.mpr (by linarith [ht.1]))).aestronglyMeasurable) fun v ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (wholeSpaceGaussian_nonneg zero_le_one _ v)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using norm_heatGaussianProfile_le zero_lt_one (by linarith [ht.1])
      (by linarith [ht.2, le_max_left T 0]) v

/-- The heat–mass-decay Gaussian Cauchy problem has maximal horizon $T_{\max} = \infty$. -/
theorem maximalExistenceHorizon_heatMassDecay_eq_top {d m : ℕ} [NeZero m]
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ heatMassDecayDomain m) :
    maximalExistenceHorizon (heatMassDecayDomain m) (identityDiffusion d m)
      (heatMassDecayField d m) (wholeSpaceGaussian (d := d) 1 1) y₀ = ⊤ :=
  maximalExistenceHorizon_eq_top_of_forall_regular _ _ _ _ _ fun _ hT ↦
    ⟨heatGaussianProfile d, heatMassDecayODE d m y₀,
      isRegularParabolicODESolutionOn_heatMassDecay hy₀ hT⟩
end HeatMassDecayBaseCase

/-! ### Base Case 2: Zero-profile linear-decay ODE -/

section ZeroLinearDecayBaseCase

/-- Linear-decay ODE vector field $B_{\mathrm{lin}}(u, y) = -y$. -/
def linearDecayField (d m : ℕ) :
    (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
  fun _ y ↦ -y

/-- Pointwise evaluation of the linear-decay ODE vector field $B_{\mathrm{lin}}$. -/
@[simp, grind =] lemma linearDecayField_apply (d m : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : linearDecayField d m u y = -y := rfl

/-- Linear-decay ODE trajectory $y_{\mathrm{lin}}(t) = e^{-t} y_0$. -/
noncomputable def linearDecayODE (m : ℕ) (y₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) := Real.exp (-t) • y₀

/-- Pointwise evaluation of the linear-decay ODE trajectory $y_{\mathrm{lin}}(t)$. -/
@[simp, grind =] lemma linearDecayODE_apply (m : ℕ) (y₀ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    linearDecayODE m y₀ t = Real.exp (-t) • y₀ := rfl

/-- Initial value $y_{\mathrm{lin}}(0) = y_0$ of the linear-decay ODE trajectory. -/
lemma linearDecayODE_zero (m : ℕ) (y₀ : EuclideanSpace ℝ (Fin m)) :
    linearDecayODE m y₀ 0 = y₀ := by simp [linearDecayODE_apply]

/-- The linear-decay system $(\mathbb{R}^m, I_d, B_{\mathrm{lin}})$ is admissible. -/
theorem isAdmissibleParabolicODESystem_linearDecay (d m : ℕ) :
    IsAdmissibleParabolicODESystem (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
      (identityDiffusion d m) (linearDecayField d m) :=
  ⟨isOpen_univ, Set.univ_nonempty, isUniformlyEllipticDiffusion_identity Set.univ,
    ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ ⟨1, zero_le_one, fun u₁ u₂ _ _ _ _ y₁ _ y₂ _ ↦ by
      rw [linearDecayField_apply, linearDecayField_apply, one_mul,
        show -y₁ - -y₂ = -(y₁ - y₂) by abel, norm_neg]
      exact le_add_of_nonneg_left (weightedSpaceLNorm_nonneg 1 _)⟩⟩⟩

/-- The linear-decay system $(\mathbb{R}^m, I_d, B_{\mathrm{lin}})$ is $\mathrm{O}(d)$-symmetric. -/
theorem isRotationallySymmetricParabolicODE_linearDecay (d m : ℕ) :
    IsRotationallySymmetricParabolicODE (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
      (identityDiffusion d m) (linearDecayField d m) :=
  ⟨fun _ _ _ _ _ _ ↦ by simp [identityDiffusion_apply], fun _ _ _ _ _ ↦ rfl⟩

/-- For every $y_0 \in \mathbb{R}^m$, $(0, y_0)$ is admissible Cauchy initial data. -/
theorem isAdmissibleParabolicODEInitialData_zero_linearDecay (d m : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    IsAdmissibleParabolicODEInitialData (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) y₀ :=
  ⟨memParabolicInitialSpace_zero, Eventually.of_forall fun _ ↦ le_rfl, trivial⟩

/-- For every $y_0 \in \mathbb{R}^m$ and $T > 0$, $(0, y_{\mathrm{lin}})$ is a regular solution. -/
theorem isRegularParabolicODESolutionOn_zero_linearDecay (d m : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) {T : ℝ} (hT : 0 < T) :
    IsRegularParabolicODESolutionOn (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
      (identityDiffusion d m) (linearDecayField d m) (0 : EuclideanSpace ℝ (Fin d) → ℝ) y₀ T
      (fun _ ↦ 0) (linearDecayODE m y₀) := by
  have hy_cd : ContDiff ℝ ∞ (linearDecayODE m y₀) := by unfold linearDecayODE; fun_prop
  refine isRegularParabolicODESolutionOn_zero_profile hT (linearDecayODE_zero m y₀)
    (fun _ _ ↦ trivial) (hy_cd.of_le (by simp)).contDiffOn
    (by simpa using (hy_cd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds) fun t _ ↦ ?_
  unfold linearDecayODE
  simpa [linearDecayField_apply] using ((hasDerivAt_id t).neg.exp.smul_const y₀).deriv

/-- For every $y_0 \in \mathbb{R}^m$, $(0, y_{\mathrm{lin}})$ is precompact on $[0, T)$. -/
theorem hasPrecompactParabolicODETrajectoryOn_zero_linearDecay (d m : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) (T : ℝ) :
    HasPrecompactParabolicODETrajectoryOn (Set.univ : Set (EuclideanSpace ℝ (Fin m))) T
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) (linearDecayODE m y₀) := by
  refine ⟨⟨linearDecayODE m y₀ '' Set.Icc 0 T, subset_univ _,
      isCompact_Icc.image (by unfold linearDecayODE; fun_prop),
      fun t ht ↦ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩⟩,
    ⟨‖y₀‖, norm_nonneg y₀, fun t ht ↦ ?_⟩, ⟨0, le_rfl, fun _ _ ↦ by
      simp only [parabolicInitialSpaceENorm_def, memWholeSpaceSobolevH1_zero, ↓reduceIte,
        weightedSpaceLENorm_apply]
      rw [eLpNorm_congr_ae wholeSpaceWeakGradient_zero_ae]; simp⟩⟩
  have hdy : HasDerivAt (linearDecayODE m y₀) (-(Real.exp (-t) • y₀)) t := by
    unfold linearDecayODE; simpa using (hasDerivAt_id t).neg.exp.smul_const y₀
  refine ⟨hdy.differentiableAt, ?_⟩
  rw [hdy.deriv, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg y₀) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))

/-- The zero-profile linear-decay Cauchy problem has maximal horizon $T_{\max} = \infty$. -/
theorem maximalExistenceHorizon_zero_linearDecay_eq_top (d m : ℕ)
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    maximalExistenceHorizon (Set.univ : Set (EuclideanSpace ℝ (Fin m))) (identityDiffusion d m)
      (linearDecayField d m) (0 : EuclideanSpace ℝ (Fin d) → ℝ) y₀ = ⊤ :=
  maximalExistenceHorizon_eq_top_of_forall_regular _ _ _ _ _ fun _ hT ↦
    ⟨fun _ ↦ 0, linearDecayODE m y₀, isRegularParabolicODESolutionOn_zero_linearDecay d m y₀ hT⟩
end ZeroLinearDecayBaseCase

/-! ### Tempered-weight and classical-solution sharpness -/
section TemperedWeightAndClassicalSharpness

/-- Positive witness: $\chi \equiv 1$ is a tempered moment weight of every order $\gamma \ge 0$. -/
theorem isTemperedMomentWeightOn_const_one {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (T : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsTemperedMomentWeightOn A y T γ (fun _ _ ↦ (1 : ℝ)) :=
  ⟨hγ, fun _ _ ↦ contDiff_const, fun _ ↦ continuousOn_const, fun _ _ _ ↦ differentiableAt_const 1,
    fun _ _ ↦ ⟨1, zero_le_one, fun _ _ v ↦ by
      simpa using Real.one_le_rpow (one_le_japaneseBracket v) hγ⟩,
    fun _ _ _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ ↦ by
      have hg : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = 0 := funext fun _ ↦ by simp
      simp [hg]⟩⟩

/-- For $d \ge 1$ and $T > 0$, $e^{\|v\|^2}$ is not a tempered moment weight of any order. -/
theorem not_isTemperedMomentWeightOn_exp_sq_norm {d m : ℕ} [NeZero d]
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) {T : ℝ} (hT : 0 < T) (γ : ℝ) :
    ¬IsTemperedMomentWeightOn A y T γ (fun _ v ↦ Real.exp (‖v‖ ^ 2)) := by
  intro hχ; obtain ⟨C₀, hC₀, hbound⟩ := hχ.2.2.2.2.1 0 ⟨le_rfl, hT⟩
  set k : ℕ := Nat.ceil (max (γ / 2) 0)
  set R : ℝ := max 1 (C₀ * (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _; have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  set v : EuclideanSpace ℝ (Fin d) := R • EuclideanSpace.single (0 : Fin d) 1
  have hv : ‖v‖ = R := by simp [v, norm_smul, Real.norm_of_nonneg hR.le]
  have hle := hbound 0 ⟨le_rfl, le_rfl⟩ v; rw [abs_of_pos (Real.exp_pos _), hv] at hle
  have hbr : japaneseBracket v ^ γ ≤ (2 : ℝ) ^ k * R ^ (2 * k) := by
    rw [japaneseBracket_apply, hv, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * γ = γ / 2 by ring]
    exact ((Real.rpow_le_rpow_of_exponent_le (by nlinarith)
      ((le_max_left _ _).trans (Nat.le_ceil _))).trans_eq (Real.rpow_natCast _ k)).trans
      ((pow_le_pow_left₀ (by positivity) (by nlinarith : 1 + R ^ 2 ≤ 2 * R ^ 2) k).trans_eq
        (by rw [mul_pow, ← pow_mul]))
  have hexp : R ^ (2 * (k + 1)) / ((k + 1).factorial : ℝ) ≤ Real.exp (R ^ 2) := by
    simpa [pow_mul] using Real.pow_div_factorial_le_exp (R ^ 2) (sq_nonneg R) (k + 1)
  have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))).mp
    (hexp.trans (hle.trans (mul_le_mul_of_nonneg_left hbr hC₀)))
  rw [show R ^ (2 * (k + 1)) = R ^ 2 * R ^ (2 * k) by rw [← pow_add]; congr 1; omega] at h1
  have hR_sq := le_of_mul_le_mul_right (by linarith :
    R ^ 2 * R ^ (2 * k) ≤ C₀ * (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) * R ^ (2 * k))
    (pow_pos hR (2 * k))
  nlinarith [le_max_right (1 : ℝ) (C₀ * (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) + 1)]

/-- For $d \ge 1$ and $T > 0$, $(1 + t) e^{-\|v\|^2}$ is not a classical heat solution. -/
theorem not_isClassicalParabolicDivSolutionOn_linear_gaussian {d : ℕ} [NeZero d] {T : ℝ}
    (hT : 0 < T) :
    ¬IsClassicalParabolicDivSolutionOn T (fun _ _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun t v ↦ (1 + t) * Real.exp (-‖v‖ ^ 2)) := by
  intro hcl; have hpde := hcl.2.2.2.2.2 (T / 2) ⟨by linarith, by linarith⟩ 0; dsimp only at hpde
  rw [(by simpa using (hasDerivAt_const (T / 2) (1 : ℝ)).fun_add (hasDerivAt_id (T / 2)) :
      HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.exp (-‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2))
        1 (T / 2)).deriv,
    show (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 + T / 2) * Real.exp (-‖w‖ ^ 2)) =
      wholeSpaceGaussian (1 + T / 2) 1 by ext w; simp [wholeSpaceGaussian_apply]] at hpde
  have hdiv := pointwiseDiv_smul_gradient_wholeSpaceGaussian (d := d) 1 (1 + T / 2) 1 0
  simp only [one_smul, wholeSpaceGaussian_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, Real.exp_zero, mul_one, add_zero] at hdiv
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  nlinarith
end TemperedWeightAndClassicalSharpness

/-! ### Domain, ellipticity, and initial-data sharpness -/
section DomainEllipticityInitialSharpness

/-- An empty parameter domain $U = \emptyset$ fails system admissibility. -/
theorem not_isAdmissibleParabolicODESystem_empty {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    ¬IsAdmissibleParabolicODESystem (∅ : Set (EuclideanSpace ℝ (Fin m))) A B :=
  fun h ↦ Set.not_nonempty_empty h.2.1

/-- For $d \ge 1$, $-I_d$ fails uniform ellipticity on every nonempty parameter domain $U$. -/
theorem not_isUniformlyEllipticDiffusion_neg_identity {d m : ℕ} [NeZero d]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : U.Nonempty) :
    ¬IsUniformlyEllipticDiffusion U (fun _ _ ↦ -(1 : Matrix (Fin d) (Fin d) ℝ)) := by
  intro hA; obtain ⟨y₀, hy₀⟩ := hU
  obtain ⟨lam, _, hlam, _, hbound⟩ :=
    hA.2.2.1 {y₀} (Set.singleton_subset_iff.mpr hy₀) isCompact_singleton
  have hlow := (hbound y₀ rfl 0 (EuclideanSpace.single (0 : Fin d) 1)).1
  rw [show (-(1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (EuclideanSpace.single (0 : Fin d) 1) =
      -(EuclideanSpace.single (0 : Fin d) 1) by simp,
    inner_neg_right, real_inner_self_eq_norm_sq, show ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ =
      1 by simp] at hlow
  linarith

/-- For $m \ge 1$, $(u_0, 0)$ fails initial-data admissibility for $U_{\mathrm{hm}}$. -/
theorem not_isAdmissibleParabolicODEInitialData_zero_heatMassDecay {d m : ℕ} [NeZero m]
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬IsAdmissibleParabolicODEInitialData (heatMassDecayDomain m) u₀ 0 :=
  fun h ↦ lt_irrefl (0 : ℝ) (by simpa using h.2.2)

/-- For $d \ge 1$, the constant profile $u_0 \equiv 1$ fails admissible Cauchy initial data. -/
theorem not_isAdmissibleParabolicODEInitialData_const_one {d m : ℕ} [NeZero d]
    (U : Set (EuclideanSpace ℝ (Fin m))) (y₀ : EuclideanSpace ℝ (Fin m)) :
    ¬IsAdmissibleParabolicODEInitialData U (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) y₀ :=
  fun h ↦ not_memParabolicInitialSpace_const_one h.1

/-- For $d \ge 1$ and $T > 0$, $u \equiv 1$ is never a weak divergence-form parabolic solution. -/
theorem not_isWeakParabolicDivSolutionOn_const_one {d : ℕ} [NeZero d] {T : ℝ} (hT : 0 < T)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    ¬IsWeakParabolicDivSolutionOn T A (fun _ _ ↦ (1 : ℝ)) :=
  fun h ↦ not_memWholeSpaceSobolevH1_const_one (h.1 (T / 2) ⟨by linarith, by linarith⟩)

/-- For $d \ge 1$, $u \equiv 1$ is never the parabolic component of a regular coupled solution. -/
theorem not_isRegularParabolicODESolutionOn_const_one {d m : ℕ} [NeZero d]
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (y₀ : EuclideanSpace ℝ (Fin m))
    (T : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin m)) :
    ¬IsRegularParabolicODESolutionOn U A B u₀ y₀ T (fun _ _ ↦ (1 : ℝ)) y :=
  fun h ↦ not_isWeakParabolicDivSolutionOn_const_one h.1 _ h.2.2.2.2.2.2.2.2.2.2
end DomainEllipticityInitialSharpness

/-! ### Continuation, uniqueness, and $L^2$-dissipation sharpness -/

section ContinuationUniquenessDissipationSharpness

/-- Constant inward-collapsing ODE vector field $B_{\mathrm{col}}(u, y) = -e_0$. -/
noncomputable def boundaryCollapseField (d m : ℕ) [NeZero m] :
    (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
  fun _ _ ↦ -(EuclideanSpace.single (0 : Fin m) 1)

/-- Pointwise evaluation of the boundary-collapse ODE vector field $B_{\mathrm{col}}$. -/
@[simp, grind =] lemma boundaryCollapseField_apply (d m : ℕ) [NeZero m]
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    boundaryCollapseField d m u y = -(EuclideanSpace.single (0 : Fin m) 1) := rfl

/-- Boundary-collapsing ODE curve $y_{\mathrm{col}}(t) = (1 - t) e_0$. -/
noncomputable def boundaryCollapseODE (m : ℕ) [NeZero m] (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  (1 - t) • EuclideanSpace.single (0 : Fin m) 1

/-- Pointwise evaluation of the boundary-collapse ODE trajectory $y_{\mathrm{col}}(t)$. -/
@[simp, grind =] lemma boundaryCollapseODE_apply (m : ℕ) [NeZero m] (t : ℝ) :
    boundaryCollapseODE m t = (1 - t) • EuclideanSpace.single (0 : Fin m) 1 := rfl

/-- The boundary-collapse system $(U_{\mathrm{hm}}, I_d, -e_0)$ is admissible for $m \ge 1$. -/
theorem isAdmissibleParabolicODESystem_boundaryCollapse (d m : ℕ) [NeZero m] :
    IsAdmissibleParabolicODESystem (heatMassDecayDomain m) (identityDiffusion d m)
      (boundaryCollapseField d m) :=
  ⟨isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin m)).continuous,
    ⟨EuclideanSpace.single (0 : Fin m) 1, by simp⟩,
    isUniformlyEllipticDiffusion_identity (heatMassDecayDomain m),
    ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ ↦ by simp⟩⟩⟩

/-- On $[0, 1)$, $(0, y_{\mathrm{col}})$ is a regular solution of $(U_{\mathrm{hm}}, I_d, -e_0)$. -/
theorem isRegularParabolicODESolutionOn_boundaryCollapse (d m : ℕ) [NeZero m] :
    IsRegularParabolicODESolutionOn (heatMassDecayDomain m) (identityDiffusion d m)
      (boundaryCollapseField d m) (0 : EuclideanSpace ℝ (Fin d) → ℝ)
      (EuclideanSpace.single (0 : Fin m) 1) 1 (fun _ ↦ 0) (boundaryCollapseODE m) := by
  have hy_cd : ContDiff ℝ ∞ (boundaryCollapseODE m) :=
    (contDiff_const.sub contDiff_id).smul contDiff_const
  refine isRegularParabolicODESolutionOn_zero_profile zero_lt_one (by simp)
    (fun t ht ↦ by simp [ht.2]) (hy_cd.of_le (by simp)).contDiffOn
    (by simpa using (hy_cd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds) fun t _ ↦ ?_
  unfold boundaryCollapseODE
  simpa [boundaryCollapseField_apply] using
    (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const
      (EuclideanSpace.single (0 : Fin m) (1 : ℝ))).deriv

/-- $(0, y_{\mathrm{col}})$ on $[0, 1)$ is not precompact relative to $U_{\mathrm{hm}}$. -/
theorem not_hasPrecompactParabolicODETrajectoryOn_boundaryCollapse (d m : ℕ) [NeZero m] :
    ¬HasPrecompactParabolicODETrajectoryOn (heatMassDecayDomain m) 1
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) (boundaryCollapseODE m) := by
  rintro ⟨⟨K, hKU, hK, hyK⟩, _, _⟩
  have hlim : Tendsto (boundaryCollapseODE m) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (boundaryCollapseODE m) :=
      (continuous_const.sub continuous_id).smul continuous_const
    simpa [boundaryCollapseODE_apply] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  exact lt_irrefl (0 : ℝ) (by
    simpa using hKU (hK.isClosed.mem_of_tendsto hlim
      (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ hyK t ⟨ht.1.le, ht.2⟩)))

/-- The boundary-collapse Cauchy problem admits no regular continuation past $T = 1$. -/
theorem not_exists_regular_continuation_boundaryCollapse (d m : ℕ) [NeZero m] {T' : ℝ}
    (hT' : 1 < T') :
    ¬∃ u y, IsRegularParabolicODESolutionOn (heatMassDecayDomain m) (identityDiffusion d m)
      (boundaryCollapseField d m) (0 : EuclideanSpace ℝ (Fin d) → ℝ)
      (EuclideanSpace.single (0 : Fin m) 1) T' u y := by
  rintro ⟨u, y, hsol⟩
  set φ : ℝ → ℝ := fun t ↦ y t (0 : Fin m) - (1 - t)
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    ((EuclideanSpace.proj (0 : Fin m)).continuous.comp_continuousOn
      (hsol.continuousOn_ode.mono fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦
        ⟨ht.1, lt_of_le_of_lt ht.2 hT'⟩)).sub (continuousOn_const.sub continuousOn_id)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ 0 t := fun t ht ↦ by
    have ht' : t ∈ Set.Ioo 0 T' := ⟨ht.1, lt_trans ht.2 hT'⟩
    have hc := (EuclideanSpace.proj (0 : Fin m)).hasFDerivAt.comp_hasDerivAt t
      ((hsol.2.2.2.2.1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioo.mem_nhds ht')).hasDerivAt
    rw [hsol.2.2.2.2.2.2.1 t ht', boundaryCollapseField_apply] at hc
    simpa [φ, Function.comp_def] using hc.fun_sub
      (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t) :
        HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ zero_lt_one hcont
    fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  rw [(hderiv c hc).deriv, sub_zero, div_one, show φ 0 = 0 by simp [φ, hsol.2.1],
    sub_zero] at hslope
  have hy1 := hsol.2.2.2.1 1 ⟨zero_le_one, hT'⟩
  rw [mem_heatMassDecayDomain_iff, show y 1 (0 : Fin m) = 0 by simpa [φ] using hslope.symm] at hy1
  exact lt_irrefl 0 hy1

/-- Peano non-Lipschitz ODE vector field $B_{\mathrm{Peano}}(u, y) = 2 \sqrt{|y_0|}\, e_0$. -/
noncomputable def peanoODEField (d m : ℕ) [NeZero m] :
    (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
  fun _ y ↦ (2 * Real.sqrt |y (0 : Fin m)|) • EuclideanSpace.single (0 : Fin m) 1

/-- Pointwise evaluation of the Peano non-Lipschitz ODE vector field $B_{\mathrm{Peano}}$. -/
@[simp, grind =] lemma peanoODEField_apply (d m : ℕ) [NeZero m] (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : peanoODEField d m u y =
      (2 * Real.sqrt |y (0 : Fin m)|) • EuclideanSpace.single (0 : Fin m) 1 := rfl

/-- Nontrivial quadratic Peano ODE solution $y_{\mathrm{sq}}(t) = t^2 e_0$. -/
noncomputable def peanoSqODE (m : ℕ) [NeZero m] (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  (t ^ 2) • EuclideanSpace.single (0 : Fin m) 1

/-- Pointwise evaluation of the quadratic Peano ODE trajectory $y_{\mathrm{sq}}(t)$. -/
@[simp, grind =] lemma peanoSqODE_apply (m : ℕ) [NeZero m] (t : ℝ) :
    peanoSqODE m t = (t ^ 2) • EuclideanSpace.single (0 : Fin m) 1 := rfl

/-- $B_{\mathrm{Peano}}$ fails local Lipschitzness on $\mathcal{L}_1 \times \mathbb{R}^m$. -/
theorem not_isLocallyLipschitzODEField_peano (d m : ℕ) [NeZero m] :
    ¬IsLocallyLipschitzODEField (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
      (peanoODEField d m) := by
  intro hLip
  obtain ⟨L, hL, hbound⟩ := hLip.2
    ((fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin m) 1) '' Set.Icc 0 1) (subset_univ _)
    (isCompact_Icc.image (continuous_id.smul continuous_const)) 0 le_rfl
  set r : ℝ := min 1 ((2 * L + 2) ^ 2)⁻¹
  have hr : 0 < r := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have h0 : weightedSpaceLNorm 1 (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
    simp [weightedSpaceLNorm_apply, lpNorm]
  have hineq : 2 * Real.sqrt r ≤ L * r := by
    have h := hbound 0 0 (memWeightedSpaceL_zero 1) (memWeightedSpaceL_zero 1)
      (by rw [h0]) (by rw [h0]) (r • EuclideanSpace.single (0 : Fin m) 1)
      ⟨r, ⟨hr.le, min_le_left _ _⟩, rfl⟩ 0 ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    rw [sub_self, h0, zero_add] at h
    simpa [peanoODEField_apply, norm_smul, abs_of_pos hr, Real.norm_of_nonneg hr.le,
      abs_of_nonneg (Real.sqrt_nonneg _)] using h
  have hsqrt : Real.sqrt r ≤ (2 * L + 2)⁻¹ := by
    have h := Real.sqrt_le_sqrt (min_le_right (1 : ℝ) ((2 * L + 2) ^ 2)⁻¹)
    rwa [Real.sqrt_inv, Real.sqrt_sq (by linarith)] at h
  have h1 : L * r ≤ ((2 * L + 2)⁻¹ * L) * Real.sqrt r := by
    nlinarith [Real.mul_self_sqrt hr.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg r)) hL]
  have h2 : (2 * L + 2)⁻¹ * L < 2 := (inv_mul_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith [h1.trans_lt (mul_lt_mul_of_pos_right h2 (Real.sqrt_pos.mpr hr))]

/-- $(0, 0)$ is a regular solution of the Peano system on $[0, T)$ ($T > 0$). -/
theorem isRegularParabolicODESolutionOn_peano_zero (d m : ℕ) [NeZero m] {T : ℝ} (hT : 0 < T) :
    IsRegularParabolicODESolutionOn (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
      (identityDiffusion d m) (peanoODEField d m) (0 : EuclideanSpace ℝ (Fin d) → ℝ) 0 T
      (fun _ ↦ 0) (fun _ ↦ 0) :=
  isRegularParabolicODESolutionOn_zero_profile hT rfl (fun _ _ ↦ trivial) contDiffOn_const
    tendsto_const_nhds fun _ _ ↦ by simp [peanoODEField_apply]

/-- $(0, t \mapsto t^2 e_0)$ is a second regular solution of the Peano system on $[0, T)$. -/
theorem isRegularParabolicODESolutionOn_peano_sq (d m : ℕ) [NeZero m] {T : ℝ} (hT : 0 < T) :
    IsRegularParabolicODESolutionOn (Set.univ : Set (EuclideanSpace ℝ (Fin m)))
      (identityDiffusion d m) (peanoODEField d m) (0 : EuclideanSpace ℝ (Fin d) → ℝ) 0 T
      (fun _ ↦ 0) (peanoSqODE m) := by
  have hy_cd : ContDiff ℝ ∞ (peanoSqODE m) := (contDiff_id.pow 2).smul contDiff_const
  refine isRegularParabolicODESolutionOn_zero_profile hT (by simp) (fun _ _ ↦ trivial)
    (hy_cd.of_le (by simp)).contDiffOn
    (by simpa [peanoSqODE_apply] using (hy_cd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    fun t ht ↦ ?_
  rw [show deriv (peanoSqODE m) t = (2 * t) • EuclideanSpace.single (0 : Fin m) 1 by
    unfold peanoSqODE
    simpa using ((hasDerivAt_pow 2 t).smul_const (EuclideanSpace.single (0 : Fin m) (1 : ℝ))).deriv]
  simp [peanoODEField_apply, peanoSqODE_apply, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1.le]

/-- For $t \ne 0$ (in particular $t = T / 2$), `peanoSqODE m t` differs from $0$. -/
theorem peanoSqODE_ne_zero {m : ℕ} [NeZero m] {t : ℝ} (ht : t ≠ 0) : peanoSqODE m t ≠ 0 :=
  fun h ↦ ht (sq_eq_zero_iff.mp (by
    simpa [peanoSqODE_apply] using congrArg (fun y : EuclideanSpace ℝ (Fin m) ↦ y (0 : Fin m)) h))

/-- Backward Gaussian $G_{\mathrm{back}}(t, v) = (1 - 4 t)^{-d/2} \exp(-\|v\|^2 / (1 - 4 t))$. -/
noncomputable def backwardHeatGaussian (d : ℕ) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - 4 * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (1 - 4 * t))

/-- Pointwise evaluation of the backward heat Gaussian $G_{\mathrm{back}}(t, v)$. -/
@[simp, grind =] lemma backwardHeatGaussian_apply (d : ℕ) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    backwardHeatGaussian d t v =
      (1 - 4 * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (1 - 4 * t)) := rfl

/-- Expresses $G_{\mathrm{back}}(t, \cdot)$ as a scaled `wholeSpaceGaussian`. -/
lemma backwardHeatGaussian_eq_wholeSpaceGaussian (d : ℕ) (t : ℝ) : backwardHeatGaussian d t =
    wholeSpaceGaussian ((1 - 4 * t) ^ (-(d : ℝ) / 2)) (1 - 4 * t)⁻¹ := by
  ext v; simp [backwardHeatGaussian_apply, wholeSpaceGaussian_apply, div_eq_inv_mul]

/-- At $t = 0$, the backward heat Gaussian reduces to the unit Gaussian $e^{-\|v\|^2}$. -/
@[simp] lemma backwardHeatGaussian_zero (d : ℕ) :
    backwardHeatGaussian d 0 = wholeSpaceGaussian (d := d) 1 1 := by
  rw [backwardHeatGaussian_eq_wholeSpaceGaussian]; simp

/-- $G_{\mathrm{back}}$ is a classical $C^{1,2}$ solution for $A = -I_d$ on $(0, 1/4)$. -/
theorem isClassicalParabolicDivSolutionOn_backwardHeatGaussian (d : ℕ) :
    IsClassicalParabolicDivSolutionOn (1 / 4 : ℝ)
      (fun _ _ ↦ -(1 : Matrix (Fin d) (Fin d) ℝ)) (backwardHeatGaussian d) := by
  unfold backwardHeatGaussian
  simpa using isClassicalParabolicDivSolutionOn_scaledGaussian (d := d) (T := 1 / 4) (σ := -1)
    (a := fun t ↦ 1 - 4 * t) (fun _ ht ↦ by linarith [ht.2])
    (fun t _ ↦ by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 4))
    (by fun_prop)

/-- $G_{\mathrm{back}}$ is a weak parabolic solution for $A = -I_d$ on $(0, 1/4)$. -/
theorem isWeakParabolicDivSolutionOn_backwardHeatGaussian (d : ℕ) :
    IsWeakParabolicDivSolutionOn (1 / 4 : ℝ)
      (fun _ _ ↦ -(1 : Matrix (Fin d) (Fin d) ℝ)) (backwardHeatGaussian d) :=
  (isClassicalParabolicDivSolutionOn_backwardHeatGaussian d).isWeakParabolicDivSolutionOn
    (fun t ht ↦ by
      rw [backwardHeatGaussian_eq_wholeSpaceGaussian]
      exact memWholeSpaceSobolevH1_wholeSpaceGaussian _ (inv_pos.mpr (by linarith [ht.2])))
    (fun _ _ ↦ continuousOn_const) (fun _ _ _ _ ↦ contDiff_const)

/-- Exact $L^2(\mathbb{R}^d)$ growth identity for $G_{\mathrm{back}}$ on $(-\infty, 1/4)$. -/
theorem eLpNorm_two_backwardHeatGaussian (d : ℕ) {t : ℝ} (ht : t < 1 / 4) :
    (eLpNorm (backwardHeatGaussian d t) 2 volume).toReal =
      (1 - 4 * t) ^ (-(d : ℝ) / 4) * (eLpNorm (backwardHeatGaussian d 0) 2 volume).toReal := by
  rw [backwardHeatGaussian_eq_wholeSpaceGaussian, backwardHeatGaussian_zero]
  exact eLpNorm_two_scaledGaussian_toReal (by linarith)

/-- Strict $L^2(\mathbb{R}^d)$ growth of $G_{\mathrm{back}}$ for $d \ge 1$ and $t \in (0, 1/4)$,
refuting $L^2$ energy dissipation without ellipticity. -/
theorem eLpNorm_two_backwardHeatGaussian_gt {d : ℕ} [NeZero d] {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    eLpNorm (backwardHeatGaussian d 0) 2 volume < eLpNorm (backwardHeatGaussian d t) 2 volume ∧
      (eLpNorm (backwardHeatGaussian d 0) 2 volume).toReal <
        (eLpNorm (backwardHeatGaussian d t) 2 volume).toReal := by
  have hfin0 : eLpNorm (backwardHeatGaussian d 0) 2 volume ≠ ⊤ := by
    rw [backwardHeatGaussian_zero]
    exact (memLp_two_wholeSpaceGaussian (d := d) 1 one_pos).eLpNorm_lt_top.ne
  have hfint : eLpNorm (backwardHeatGaussian d t) 2 volume ≠ ⊤ := by
    rw [backwardHeatGaussian_eq_wholeSpaceGaussian]
    exact (memLp_two_wholeSpaceGaussian (d := d) _
      (inv_pos.mpr (by linarith [ht.2]))).eLpNorm_lt_top.ne
  have hpos0 : 0 < (eLpNorm (backwardHeatGaussian d 0) 2 volume).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ not_ae_eq_zero_wholeSpaceGaussian one_ne_zero one_pos
      ((eLpNorm_eq_zero_iff two_ne_zero).mp (by rwa [backwardHeatGaussian_zero] at h0))) hfin0
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hreal : (eLpNorm (backwardHeatGaussian d 0) 2 volume).toReal <
      (eLpNorm (backwardHeatGaussian d t) 2 volume).toReal := by
    rw [eLpNorm_two_backwardHeatGaussian d ht.2,
      show (1 - 4 * t) ^ (-(d : ℝ) / 4) = ((1 - 4 * t)⁻¹) ^ ((d : ℝ) / 4) by
        rw [Real.inv_rpow (by linarith [ht.2]), ← Real.rpow_neg (by linarith [ht.2])]
        congr 1; ring]
    exact lt_mul_of_one_lt_left hpos0
      (Real.one_lt_rpow (one_lt_inv_iff₀.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (by positivity))
  exact ⟨(ENNReal.toReal_lt_toReal hfin0 hfint).mp hreal, hreal⟩
end ContinuationUniquenessDissipationSharpness

end PDE
