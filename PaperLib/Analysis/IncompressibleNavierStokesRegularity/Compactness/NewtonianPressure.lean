module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.EllipticRiesz

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Newtonian Pressure Potential and Quantitative $L^{9/8}$ Bounds

Constructs the Newtonian pressure potential $(p_1, P_1)$ associated to a localized forcing field
$b \in L^{3/2}_t L^{9/8}_x(B_{2a} \times (t_1, t_2))$ with joint space-time measurability, weak
gradient $P_1 = \nabla p_1$, distributional Poisson identity $\Delta p_1 = \mathrm{div}\, b$ on
$B_{7a/4}$, and quantitative slice-wise $L^{9/8}$ bounds with constant depending only on $a$.

## Main declarations
* `IncompressibleNavierStokes.exists_newtonianPressure_and_grad`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open ContinuousLinearMap EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Convolution Distributions Gradient Laplacian RealInnerProductSpace Topology

private lemma tsupport_gradient_subset (f : Vec3 → ℝ) : tsupport (∇ f) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (TauCeti.gradient_of_notMem_tsupport h))
    (isClosed_tsupport f)

private lemma gradient_apply_eq_fderiv (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

private lemma tendsto_integral_norm_zero_of_rpow_98 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → α → E}
    (hm : ∀ k, AEStronglyMeasurable (h k) μ)
    (hi : ∀ k, Integrable (fun x ↦ ‖h k x‖ ^ (9 / 8 : ℝ)) μ)
    (hlim : Tendsto (fun k ↦ ∫ x, ‖h k x‖ ^ (9 / 8 : ℝ) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, ‖h k x‖ ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  let M : ℝ := μ.real univ + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have hδ18_pos : 0 < δ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hδ_pos _
  obtain ⟨N, hN⟩ := hlim (ε * δ ^ (1 / 8 : ℝ) / 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hpt : ∀ x, ‖h k x‖ ≤
      δ + (δ ^ (1 / 8 : ℝ))⁻¹ * ‖h k x‖ ^ (9 / 8 : ℝ) := fun x ↦ by
    by_cases hle : ‖h k x‖ ≤ δ
    · linarith [mul_nonneg (inv_nonneg.mpr hδ18_pos.le)
        (Real.rpow_nonneg (norm_nonneg (h k x)) (9 / 8 : ℝ))]
    · push Not at hle
      have h1 : 1 ≤ ‖h k x‖ / δ := (one_le_div hδ_pos).mpr hle.le
      have hpow : ‖h k x‖ / δ ≤ (‖h k x‖ / δ) ^ (9 / 8 : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 : ℝ) ≤ 9 / 8)
      rw [Real.div_rpow (norm_nonneg _) hδ_pos.le] at hpow
      have hmul : ‖h k x‖ ≤ δ * (‖h k x‖ ^ (9 / 8 : ℝ) / δ ^ (9 / 8 : ℝ)) := by
        rwa [div_le_iff₀ hδ_pos, mul_comm] at hpow
      have hδ98 : δ ^ (9 / 8 : ℝ) = δ * δ ^ (1 / 8 : ℝ) := by
        rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hδ_pos, Real.rpow_one]
      rw [hδ98] at hmul
      have hsimp : δ * (‖h k x‖ ^ (9 / 8 : ℝ) / (δ * δ ^ (1 / 8 : ℝ))) =
          (δ ^ (1 / 8 : ℝ))⁻¹ * ‖h k x‖ ^ (9 / 8 : ℝ) := by
        field_simp [hδ_pos.ne', hδ18_pos.ne']
      linarith
  have hdom :
      Integrable (fun x ↦ δ + (δ ^ (1 / 8 : ℝ))⁻¹ * ‖h k x‖ ^ (9 / 8 : ℝ)) μ :=
    (integrable_const δ).add ((hi k).const_mul _)
  have hk_norm_int : Integrable (fun x ↦ ‖h k x‖) μ :=
    hdom.mono' (hm k).norm (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)
  have hle_int := integral_mono hk_norm_int hdom hpt
  rw [integral_add (integrable_const δ) ((hi k).const_mul _), integral_const, smul_eq_mul,
    integral_const_mul] at hle_int
  have hk_bd : ∫ x, ‖h k x‖ ^ (9 / 8 : ℝ) ∂μ < ε * δ ^ (1 / 8 : ℝ) / 2 := by
    have := hN k hk
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at this
  have hterm1 : μ.real univ * δ < ε / 2 := by
    have : μ.real univ < M := lt_add_one _
    calc μ.real univ * δ < M * δ := by gcongr
      _ = ε / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
  have hterm2 : (δ ^ (1 / 8 : ℝ))⁻¹ * ∫ x, ‖h k x‖ ^ (9 / 8 : ℝ) ∂μ < ε / 2 := by
    calc (δ ^ (1 / 8 : ℝ))⁻¹ * ∫ x, ‖h k x‖ ^ (9 / 8 : ℝ) ∂μ
        < (δ ^ (1 / 8 : ℝ))⁻¹ * (ε * δ ^ (1 / 8 : ℝ) / 2) := by gcongr
      _ = ε / 2 := by field_simp [hδ18_pos.ne']
  linarith

private lemma lintegral_enorm_rpow_98_eq_ofReal {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hf : Integrable (fun x ↦ ‖f x‖ ^ (9 / 8 : ℝ)) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (9 / 8 : ℝ) ∂μ =
      ENNReal.ofReal (∫ x, ‖f x‖ ^ (9 / 8 : ℝ) ∂μ) := by
  calc ∫⁻ x, ‖f x‖ₑ ^ (9 / 8 : ℝ) ∂μ
      = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ (9 / 8 : ℝ)) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    _ = ENNReal.ofReal (∫ x, ‖f x‖ ^ (9 / 8 : ℝ) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hf
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm

private lemma eLpNorm_98_toReal_eq_rpow_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hf : MemLp f (ENNReal.ofReal (9 / 8)) μ) :
    (eLpNorm f (ENNReal.ofReal (9 / 8)) μ).toReal =
      (∫ x, ‖f x‖ ^ (9 / 8 : ℝ) ∂μ) ^ (8 / 9 : ℝ) := by
  have hp0 : ENNReal.ofReal (9 / 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hp_top : ENNReal.ofReal (9 / 8) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun x ↦ ‖f x‖ ^ (9 / 8 : ℝ)) μ := by
    have h := (integrable_norm_rpow_iff hf.aestronglyMeasurable hp0 hp_top).mpr hf
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8)] using h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num), lintegral_enorm_rpow_98_eq_ofReal hint,
    show (1 : ℝ) / (9 / 8) = 8 / 9 by norm_num, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

private lemma aestronglyMeasurable_conv_slice {I : Set ℝ} {K : Vec3 → ℝ} (hK : Continuous K)
    {f : Spacetime3 → ℝ}
    (hf : AEStronglyMeasurable f ((volume : Measure Vec3).prod (volume.restrict I))) :
    AEStronglyMeasurable (fun z : Spacetime3 ↦ ∫ y : Vec3, K (z.1 - y) * f (y, z.2))
      ((volume : Measure Vec3).prod (volume.restrict I)) := by
  let νI := (volume : Measure ℝ).restrict I
  obtain ⟨f₀, hf₀m, hf₀ae⟩ := hf.prod_swap
  have hF_meas : StronglyMeasurable (fun p : Spacetime3 × Vec3 ↦
      K (p.1.1 - p.2) * f₀ (p.1.2, p.2)) :=
    (hK.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)).stronglyMeasurable.mul
      (hf₀m.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hint_meas : StronglyMeasurable (fun z : Spacetime3 ↦
      ∫ y : Vec3, K (z.1 - y) * f₀ (z.2, y)) :=
    hF_meas.integral_prod_right'
  have hae_slice : ∀ᵐ t ∂νI, (fun y ↦ f (y, t)) =ᵐ[volume] (fun y ↦ f₀ (t, y)) :=
    Measure.ae_ae_of_ae_prod hf₀ae
  have hae_eq :
      (fun z : Spacetime3 ↦ ∫ y : Vec3, K (z.1 - y) * f (y, z.2)) =ᵐ[volume.prod νI]
        fun z : Spacetime3 ↦ ∫ y : Vec3, K (z.1 - y) * f₀ (z.2, y) := by
    have hprod_ae : ∀ᵐ z : Spacetime3 ∂volume.prod νI,
        (fun y ↦ f (y, z.2)) =ᵐ[volume] (fun y ↦ f₀ (z.2, y)) :=
      Measure.quasiMeasurePreserving_snd.ae hae_slice
    exact hprod_ae.mono fun z hz ↦ integral_congr_ae (hz.mono fun y hy ↦ by
      dsimp only at hy ⊢; rw [hy])
  exact hint_meas.aestronglyMeasurable.congr hae_eq.symm

private lemma integral_rpow_le_of_eLpNorm_le {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ ν : Measure α} {f : α → E} {g : α → F}
    {C : ℝ} (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    (hg_int : Integrable (fun x ↦ ‖g x‖ ^ (9 / 8 : ℝ)) ν)
    (hbd : eLpNorm f (ENNReal.ofReal (9 / 8)) μ ≤
      ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (9 / 8)) ν) :
    Integrable (fun x ↦ ‖f x‖ ^ (9 / 8 : ℝ)) μ ∧
      (∫ x, ‖f x‖ ^ (9 / 8 : ℝ) ∂μ) ≤
        C ^ (9 / 8 : ℝ) * ∫ x, ‖g x‖ ^ (9 / 8 : ℝ) ∂ν := by
  have hp0 : ENNReal.ofReal (9 / 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hp_top : ENNReal.ofReal (9 / 8) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_tr : (ENNReal.ofReal (9 / 8)).toReal = 9 / 8 := ENNReal.toReal_ofReal (by norm_num)
  have hle_lint : ∫⁻ x, ‖f x‖ₑ ^ (9 / 8 : ℝ) ∂μ ≤
      ENNReal.ofReal (C ^ (9 / 8 : ℝ) * ∫ x, ‖g x‖ ^ (9 / 8 : ℝ) ∂ν) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg, hp_tr] at hbd
    have hpow := ENNReal.rpow_le_rpow hbd (by norm_num : (0 : ℝ) ≤ 9 / 8)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (9 / 8 : ℝ) ≠ 0),
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      one_div_mul_cancel (by norm_num : (9 / 8 : ℝ) ≠ 0), ENNReal.rpow_one,
      lintegral_enorm_rpow_98_eq_ofReal hg_int,
      ENNReal.ofReal_rpow_of_nonneg hC (by norm_num : (0 : ℝ) ≤ 9 / 8),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _)] at hpow
    exact hpow
  have hf_meas : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ (9 / 8 : ℝ)) μ :=
    (Real.continuous_rpow_const
      (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable hf.norm
  have hf_int : Integrable (fun x ↦ ‖f x‖ ^ (9 / 8 : ℝ)) μ := by
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr :
        ∫⁻ x, ‖‖f x‖ ^ (9 / 8 : ℝ)‖ₑ ∂μ =
          ∫⁻ x, ‖f x‖ₑ ^ (9 / 8 : ℝ) ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hcongr]
    exact hle_lint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  rw [lintegral_enorm_rpow_98_eq_ofReal hf_int] at hle_lint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hC _)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))).mp hle_lint

private lemma fderiv_convolution_left_eq {ρ f : Vec3 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hf : Integrable f volume) (v x : Vec3) :
    fderiv ℝ (ρ ⋆ f) x v = ((fun u ↦ fderiv ℝ ρ u v) ⋆ f) x := by
  have hcomm : ρ ⋆ f = f ⋆ ρ := funext fun y ↦ by
    change ∫ t, ρ t * f (y - t) = ∫ t, f t * ρ (y - t)
    rw [← integral_sub_left_eq_self (fun t ↦ ρ t * f (y - t)) volume y]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [sub_sub_cancel, mul_comm])
  rw [hcomm, hρc.fderiv_convolution_right_apply (lsmul ℝ ℝ) hf.locallyIntegrable
    (hρ.of_le (by simp)) x v]
  change ∫ t, f t * fderiv ℝ ρ (x - t) v = ∫ t, fderiv ℝ ρ t v * f (x - t)
  rw [← integral_sub_left_eq_self (fun t ↦ f t * fderiv ℝ ρ (x - t) v) volume x]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only; rw [sub_sub_cancel, mul_comm])

private lemma fderiv_fderiv_convolution_left_eq {ρ f : Vec3 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hf : Integrable f volume) (v w x : Vec3) :
    fderiv ℝ (fun y ↦ fderiv ℝ (ρ ⋆ f) y v) x w =
      ((fun u ↦ fderiv ℝ (fun z ↦ fderiv ℝ ρ z v) u w) ⋆ f) x := by
  have h1 : (fun y ↦ fderiv ℝ (ρ ⋆ f) y v) = (fun u ↦ fderiv ℝ ρ u v) ⋆ f :=
    funext fun y ↦ fderiv_convolution_left_eq hρ hρc hf v y
  rw [h1]
  exact fderiv_convolution_left_eq
    ((hρ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    ((hρc.fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ ↦ L v) rfl) hf w x

private lemma tsupport_convolution_subset_closedBall {ρ f : Vec3 → ℝ} {r₁ r₂ : ℝ}
    (hρ : tsupport ρ ⊆ closedBall 0 r₁) (hf : Function.support f ⊆ closedBall 0 r₂) :
    tsupport (ρ ⋆ f) ⊆ closedBall 0 (r₁ + r₂) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hx_not
  apply hx
  change ∫ t, ρ t * f (x - t) = 0
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : ρ t = 0
  · simp [ht]
  · have ht_mem : ‖t‖ ≤ r₁ := mem_closedBall_zero_iff.mp (hρ (subset_tsupport ρ ht))
    have hxt_not : x - t ∉ closedBall (0 : Vec3) r₂ := by
      intro hmem
      have hxt_le : ‖x - t‖ ≤ r₂ := mem_closedBall_zero_iff.mp hmem
      apply hx_not
      rw [mem_closedBall_zero_iff]
      calc ‖x‖ = ‖t + (x - t)‖ := by rw [add_sub_cancel]
        _ ≤ ‖t‖ + ‖x - t‖ := norm_add_le _ _
        _ ≤ r₁ + r₂ := add_le_add ht_mem hxt_le
    have hf0 : f (x - t) = 0 := by
      by_contra hne; exact hxt_not (hf hne)
    simp [hf0]

private lemma slice_meas_and_rpow_98_of_memLp {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SFinite ν] {f : α × β → E} (hf : MemLp f (ENNReal.ofReal (9 / 8)) (μ.prod ν)) :
    ∀ᵐ t ∂ν, AEStronglyMeasurable (fun x ↦ f (x, t)) μ ∧
      Integrable (fun x ↦ ‖f (x, t)‖ ^ (9 / 8 : ℝ)) μ := by
  have hp0 : ENNReal.ofReal (9 / 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hp_top : ENNReal.ofReal (9 / 8) ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨f₀, hf₀m, hf₀ae⟩ := hf.aestronglyMeasurable.prod_swap
  have hm : ∀ᵐ t ∂ν, AEStronglyMeasurable (fun x ↦ f (x, t)) μ :=
    (Measure.ae_ae_of_ae_prod hf₀ae).mono fun t ht ↦
      ⟨fun x ↦ f₀ (t, x), hf₀m.comp_measurable measurable_prodMk_left, ht⟩
  have hi_prod : Integrable (fun z ↦ ‖f z‖ ^ (9 / 8 : ℝ)) (μ.prod ν) := by
    have h := (integrable_norm_rpow_iff hf.aestronglyMeasurable hp0 hp_top).mpr hf
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8)] using h
  have hi : ∀ᵐ t ∂ν, Integrable (fun x ↦ ‖f (x, t)‖ ^ (9 / 8 : ℝ)) μ :=
    ((integrable_prod_iff' hi_prod.aestronglyMeasurable).mp hi_prod).1
  exact hm.and hi

private lemma integral_rpow_98_limit_le {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ ν : Measure α}
    {u : ℕ → α → E} {v : α → E} {g : α → F} {C : ℝ} (hC : 0 ≤ C)
    (hu_m : ∀ k, AEStronglyMeasurable (u k) μ)
    (hv_mem : MemLp v (ENNReal.ofReal (9 / 8)) μ)
    (hg_mem : MemLp g (ENNReal.ofReal (9 / 8)) ν)
    (hdiff_i : ∀ k, Integrable (fun x ↦ ‖u k x - v x‖ ^ (9 / 8 : ℝ)) μ)
    (hu_bd : ∀ k, eLpNorm (u k) (ENNReal.ofReal (9 / 8)) μ ≤
      ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (9 / 8)) ν)
    (hlim : Tendsto (fun k ↦ ∫ x, ‖u k x - v x‖ ^ (9 / 8 : ℝ) ∂μ) atTop (𝓝 0)) :
    (∫ x, ‖v x‖ ^ (9 / 8 : ℝ) ∂μ) ≤
      C ^ (9 / 8 : ℝ) * ∫ x, ‖g x‖ ^ (9 / 8 : ℝ) ∂ν := by
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal (9 / 8) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp0 : ENNReal.ofReal (9 / 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hp_top : ENNReal.ofReal (9 / 8) ≠ ⊤ := ENNReal.ofReal_ne_top
  have htri : ∀ k, (eLpNorm v (ENNReal.ofReal (9 / 8)) μ).toReal ≤
      (∫ x, ‖u k x - v x‖ ^ (9 / 8 : ℝ) ∂μ) ^ (8 / 9 : ℝ) +
        C * (eLpNorm g (ENNReal.ofReal (9 / 8)) ν).toReal := fun k ↦ by
    have hdiff_mem : MemLp (u k - v) (ENNReal.ofReal (9 / 8)) μ := by
      refine (integrable_norm_rpow_iff ((hu_m k).sub hv_mem.aestronglyMeasurable) hp0 hp_top).mp ?_
      simpa only [Pi.sub_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8)] using
        hdiff_i k
    have hle_e : eLpNorm v (ENNReal.ofReal (9 / 8)) μ ≤
        eLpNorm (u k - v) (ENNReal.ofReal (9 / 8)) μ +
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (9 / 8)) ν := by
      have hsub_eq : v = -(u k - v) + u k := funext fun x ↦ by
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; abel
      calc eLpNorm v (ENNReal.ofReal (9 / 8)) μ
          ≤ eLpNorm (-(u k - v)) (ENNReal.ofReal (9 / 8)) μ +
              eLpNorm (u k) (ENNReal.ofReal (9 / 8)) μ := by
            conv_lhs => rw [hsub_eq]
            exact eLpNorm_add_le hp1
        _ = eLpNorm (u k - v) (ENNReal.ofReal (9 / 8)) μ +
              eLpNorm (u k) (ENNReal.ofReal (9 / 8)) μ := by rw [eLpNorm_neg]
        _ ≤ eLpNorm (u k - v) (ENNReal.ofReal (9 / 8)) μ +
              ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (9 / 8)) ν := by
            gcongr; exact hu_bd k
    have hne_top : ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (9 / 8)) ν ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_mem.eLpNorm_lt_top.ne
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hdiff_mem.eLpNorm_lt_top.ne, hne_top⟩) hle_e
    rw [ENNReal.toReal_add hdiff_mem.eLpNorm_lt_top.ne hne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC, eLpNorm_98_toReal_eq_rpow_integral hdiff_mem] at htr
    exact htr
  have hlim_pow :
      Tendsto (fun k ↦ (∫ x, ‖u k x - v x‖ ^ (9 / 8 : ℝ) ∂μ) ^ (8 / 9 : ℝ))
        atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (8 / 9 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [← h0]
    exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 8 / 9)).tendsto 0).comp hlim
  have hlim_rhs :
      Tendsto (fun k ↦ (∫ x, ‖u k x - v x‖ ^ (9 / 8 : ℝ) ∂μ) ^ (8 / 9 : ℝ) +
          C * (eLpNorm g (ENNReal.ofReal (9 / 8)) ν).toReal)
        atTop (𝓝 (C * (eLpNorm g (ENNReal.ofReal (9 / 8)) ν).toReal)) := by
    simpa only [zero_add] using hlim_pow.add_const _
  have hle_tr := ge_of_tendsto hlim_rhs (Eventually.of_forall htri)
  rw [eLpNorm_98_toReal_eq_rpow_integral hv_mem,
    eLpNorm_98_toReal_eq_rpow_integral hg_mem] at hle_tr
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
    hle_tr (by norm_num : (0 : ℝ) ≤ 9 / 8)
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    Real.mul_rpow hC (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    show (8 / 9 : ℝ) * (9 / 8) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hpow
  exact hpow

private lemma cauchySeq_of_rpow_89_bound {α : Type*} [PseudoMetricSpace α]
    {x : ℕ → α} {d : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd_nn : ∀ m, 0 ≤ d m)
    (hd_lim : Tendsto d atTop (𝓝 0))
    (hbd : ∀ m n, dist (x m) (x n) ≤ C * (4 * (d m + d n)) ^ (8 / 9 : ℝ)) :
    CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let K : ℝ := C + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := (ε / (2 * K)) ^ (9 / 8 : ℝ) / 8
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd_lim δ hδ_pos
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm_lt : d m < δ := by
    have := hN m hm; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn m)] at this
  have hn_lt : d n < δ := by
    have := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn n)] at this
  have hsum_le : 4 * (d m + d n) ≤ (ε / (2 * K)) ^ (9 / 8 : ℝ) :=
    (by linarith : 4 * (d m + d n) ≤ 8 * δ).trans_eq (by dsimp only [δ]; ring)
  have hpow_le : (4 * (d m + d n)) ^ (8 / 9 : ℝ) ≤ ε / (2 * K) := by
    calc (4 * (d m + d n)) ^ (8 / 9 : ℝ)
        ≤ ((ε / (2 * K)) ^ (9 / 8 : ℝ)) ^ (8 / 9 : ℝ) :=
          Real.rpow_le_rpow (by linarith [hd_nn m, hd_nn n]) hsum_le (by norm_num)
      _ = ε / (2 * K) := by rw [← Real.rpow_mul (by positivity)]; norm_num
  calc dist (x m) (x n)
      ≤ C * (4 * (d m + d n)) ^ (8 / 9 : ℝ) := hbd m n
    _ ≤ C * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hpow_le hC
    _ < K * (ε / (2 * K)) := by gcongr; linarith
    _ = ε / 2 := by field_simp [hK_pos.ne']
    _ < ε := by linarith

private lemma slice_weak_grad_of_approx {a : ℝ} {pk : ℕ → Vec3 → ℝ}
    {Pk : ℕ → Vec3 → Vec3} {p₁ : Vec3 → ℝ} {P₁ : Vec3 → Vec3}
    (hp_cd : ∀ k, ContDiff ℝ 1 (pk k)) (hP_cont : ∀ k, Continuous (Pk k))
    (hgrad_eq : ∀ k x i, Pk k x i = ∇ (pk k) x i)
    (hp₁_m : AEStronglyMeasurable p₁ (volume.restrict (unitBall (2 * a))))
    (hP₁_m : AEStronglyMeasurable P₁ (volume.restrict (unitBall (2 * a))))
    (hp₁_L1 : IntegrableOn p₁ (unitBall (2 * a)) volume)
    (hP₁_L1 : IntegrableOn P₁ (unitBall (2 * a)) volume)
    (hp_L1 : Tendsto (fun k ↦ ∫ x in unitBall (2 * a), |pk k x - p₁ x|) atTop (𝓝 0))
    (hP_L1 : Tendsto (fun k ↦ ∫ x in unitBall (2 * a), ‖Pk k x - P₁ x‖) atTop (𝓝 0))
    {θ : Vec3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ)
    (hθ_sub : tsupport θ ⊆ unitBall (2 * a)) :
    ∫ x in unitBall (2 * a), p₁ x • ∇ θ x =
      -∫ x in unitBall (2 * a), θ x • P₁ x := by
  let B₂ := unitBall (2 * a)
  have hgrad_cd : ContDiff ℝ ∞ (∇ θ) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hθ.fderiv_right (m := ∞) (by simp))
  have hgrad_cs : HasCompactSupport (∇ θ) :=
    hθ_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset θ)
  obtain ⟨Mθ, hMθ⟩ := hθ_cs.exists_bound_of_continuous hθ.continuous
  obtain ⟨Mg, hMg⟩ := hgrad_cs.exists_bound_of_continuous hgrad_cd.continuous
  have happrox (k : ℕ) :
      ∫ x in B₂, pk k x • ∇ θ x = -∫ x in B₂, θ x • Pk k x := by
    have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
      (μ := (volume : Measure Vec3)) (Ω := ⟨B₂, isOpen_ball⟩) (hp_cd k).contDiffOn
    let φ_tf : 𝓓(⟨B₂, isOpen_ball⟩, ℝ) := ⟨θ, hθ, hθ_cs, hθ_sub⟩
    have hiL : IntegrableOn (fun x ↦ pk k x • ∇ θ x) B₂ volume :=
      (((hp_cd k).continuous.smul hgrad_cd.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * a))).mono_set ball_subset_closedBall
    have hiR : IntegrableOn (fun x ↦ θ x • Pk k x) B₂ volume :=
      ((hθ.continuous.smul (hP_cont k)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * a))).mono_set ball_subset_closedBall
    ext i
    rw [PiLp.neg_apply]
    change (proj i : Vec3 →L[ℝ] ℝ) (∫ x in B₂, pk k x • ∇ θ x) =
      -(proj i : Vec3 →L[ℝ] ℝ) (∫ x in B₂, θ x • Pk k x)
    rw [← (proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm hiL,
      ← (proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm hiR]
    have hibp := (hw.hasWeakLineDerivOn (single i 1)).integral_lineDeriv_smul_eq_neg_integral_smul
      φ_tf
    have hL_eq : ∫ x in B₂, (proj i : Vec3 →L[ℝ] ℝ) (pk k x • ∇ θ x) =
        ∫ x, lineDeriv ℝ (φ_tf : Vec3 → ℝ) x (single i 1) • pk k x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : ∇ θ x = 0 :=
          TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hθ_sub hm)
        simp [h0]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change pk k x * ∇ θ x i = lineDeriv ℝ θ x (single i 1) * pk k x
      rw [((hθ.differentiable (by simp)) x).lineDeriv_eq_fderiv, gradient_apply_eq_fderiv,
        mul_comm]
    have hR_eq : ∫ x in B₂, (proj i : Vec3 →L[ℝ] ℝ) (θ x • Pk k x) =
        ∫ x, (φ_tf : Vec3 → ℝ) x • innerSL ℝ (∇ (pk k) x) (single i 1) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : θ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hθ_sub hm)
        simp [h0]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change θ x * Pk k x i = θ x * ⟪∇ (pk k) x, single i 1⟫
      rw [hgrad_eq k x i, EuclideanSpace.inner_single_right]; simp
    rw [hL_eq, hR_eq]
    exact hibp
  have hL_tend : Tendsto (fun k ↦ ∫ x in B₂, pk k x • ∇ θ x) atTop
      (𝓝 (∫ x in B₂, p₁ x • ∇ θ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hp_L1.const_mul Mg)
    have hi1 : IntegrableOn (fun x ↦ pk k x • ∇ θ x) B₂ volume :=
      (((hp_cd k).continuous.smul hgrad_cd.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * a))).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun x ↦ p₁ x • ∇ θ x) B₂ volume :=
      (hp₁_L1.norm.mul_const Mg).mono' (hp₁_m.smul hgrad_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by rw [norm_smul]; gcongr; exact hMg x)
    have hpk_int : IntegrableOn (pk k) B₂ volume :=
      ((hp_cd k).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * a))).mono_set ball_subset_closedBall
    rw [← integral_sub hi1 hi2]
    calc ‖∫ x in B₂, (pk k x • ∇ θ x - p₁ x • ∇ θ x)‖
        ≤ ∫ x in B₂, ‖pk k x • ∇ θ x - p₁ x • ∇ θ x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in B₂, Mg * |pk k x - p₁ x| := by
          refine integral_mono (hi1.sub hi2).norm ((hpk_int.sub hp₁_L1).norm.const_mul Mg)
            fun x ↦ ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]; gcongr; exact hMg x
      _ = Mg * ∫ x in B₂, |pk k x - p₁ x| := integral_const_mul _ _
  have hR_tend : Tendsto (fun k ↦ -∫ x in B₂, θ x • Pk k x) atTop
      (𝓝 (-∫ x in B₂, θ x • P₁ x)) := by
    refine Tendsto.neg ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hP_L1.const_mul Mθ)
    have hi1 : IntegrableOn (fun x ↦ θ x • Pk k x) B₂ volume :=
      ((hθ.continuous.smul (hP_cont k)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * a))).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun x ↦ θ x • P₁ x) B₂ volume :=
      (hP₁_L1.norm.const_mul Mθ).mono' (hθ.continuous.aestronglyMeasurable.smul hP₁_m)
        (Eventually.of_forall fun x ↦ by rw [norm_smul]; gcongr; exact hMθ x)
    have hPk_int : IntegrableOn (Pk k) B₂ volume :=
      ((hP_cont k).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * a))).mono_set ball_subset_closedBall
    rw [← integral_sub hi1 hi2]
    calc ‖∫ x in B₂, (θ x • Pk k x - θ x • P₁ x)‖
        ≤ ∫ x in B₂, ‖θ x • Pk k x - θ x • P₁ x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in B₂, Mθ * ‖Pk k x - P₁ x‖ := by
          refine integral_mono (hi1.sub hi2).norm ((hPk_int.sub hP₁_L1).norm.const_mul Mθ)
            fun x ↦ ?_
          rw [← smul_sub, norm_smul]; gcongr; exact hMθ x
      _ = Mθ * ∫ x in B₂, ‖Pk k x - P₁ x‖ := integral_const_mul _ _
  exact tendsto_nhds_unique hL_tend (hR_tend.congr fun k ↦ (happrox k).symm)

private lemma slice_poisson_of_approx {a : ℝ} (ha : 0 < a) {fk : ℕ → Vec3 → Vec3}
    {pk : ℕ → Vec3 → ℝ} {p₁ : Vec3 → ℝ} {g b : Vec3 → Vec3}
    (hf_cd : ∀ k, ContDiff ℝ ∞ (fk k)) (hf_cs : ∀ k, HasCompactSupport (fk k))
    (hp_eq : ∀ k, pk k = divNewtonian (fk k))
    (hp_cd : ∀ k, ContDiff ℝ 1 (pk k))
    (hp₁_m : AEStronglyMeasurable p₁ (volume.restrict (unitBall (2 * a))))
    (hp₁_L1 : IntegrableOn p₁ (unitBall (2 * a)) volume)
    (hg_m : AEStronglyMeasurable g volume) (hg_L1 : Integrable g volume)
    (hgb : ∀ x ∈ unitBall (7 * a / 4), g x = b x)
    (hp_L1 : Tendsto (fun k ↦ ∫ x in unitBall (2 * a), |pk k x - p₁ x|) atTop (𝓝 0))
    (hf_L1 : Tendsto (fun k ↦ ∫ x in unitBall (2 * a), ‖fk k x - g x‖) atTop (𝓝 0))
    {θ : Vec3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ)
    (hθ_sub : tsupport θ ⊆ unitBall (7 * a / 4)) :
    ∫ x in unitBall (7 * a / 4), p₁ x * Δ θ x =
      ∫ x in unitBall (7 * a / 4), ⟪b x, ∇ θ x⟫ := by
  let B₂ := unitBall (2 * a)
  let B₇ := unitBall (7 * a / 4)
  have hB₇_sub : B₇ ⊆ B₂ := ball_subset_ball (by linarith)
  have hgrad_cd : ContDiff ℝ ∞ (∇ θ) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hθ.fderiv_right (m := ∞) (by simp))
  have hgrad_cs : HasCompactSupport (∇ θ) :=
    hθ_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset θ)
  have hΔ_cont : Continuous (Δ θ) := (hθ.laplacian (m := 0) (by simp)).continuous
  obtain ⟨MΔ, hMΔ⟩ := hθ_cs.laplacian.exists_bound_of_continuous hΔ_cont
  obtain ⟨Mg, hMg⟩ := hgrad_cs.exists_bound_of_continuous hgrad_cd.continuous
  have hMΔ_nn : 0 ≤ MΔ := (norm_nonneg (Δ θ 0)).trans (hMΔ 0)
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (∇ θ 0)).trans (hMg 0)
  have happrox (k : ℕ) :
      ∫ x in B₇, pk k x * Δ θ x = ∫ x in B₇, ⟪fk k x, ∇ θ x⟫ := by
    have hid := integral_divNewtonian_mul_laplacian_eq_integral_inner_gradient
      (hf_cd k) (hf_cs k) hθ hθ_cs
    have hL : ∫ x in B₇, pk k x * Δ θ x =
        ∫ x, divNewtonian (fk k) x * Δ θ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : Δ θ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (hθ_sub (TauCeti.tsupport_laplacian_subset θ hm))
        simp [h0]]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by rw [hp_eq k])
    have hR : ∫ x in B₇, ⟪fk k x, ∇ θ x⟫ = ∫ x, ⟪fk k x, ∇ θ x⟫ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hθ_sub hm), inner_zero_right]
    rw [hL, hR]; exact hid
  have hL_tend : Tendsto (fun k ↦ ∫ x in B₇, pk k x * Δ θ x) atTop
      (𝓝 (∫ x in B₇, p₁ x * Δ θ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hp_L1.const_mul MΔ)
    have hi1 : IntegrableOn (fun x ↦ pk k x * Δ θ x) B₇ volume :=
      (((hp_cd k).continuous.mul hΔ_cont).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (7 * a / 4))).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun x ↦ p₁ x * Δ θ x) B₇ volume :=
      ((hp₁_L1.mono_set hB₇_sub).norm.mul_const MΔ).mono'
        ((hp₁_m.mono_measure (Measure.restrict_mono hB₇_sub le_rfl)).mul
          hΔ_cont.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by rw [norm_mul]; gcongr; exact hMΔ x)
    rw [← integral_sub hi1 hi2]
    have hpk_int : IntegrableOn (pk k) B₂ volume :=
      ((hp_cd k).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * a))).mono_set ball_subset_closedBall
    have hdiff_L1 : IntegrableOn (fun x ↦ |pk k x - p₁ x|) B₂ volume :=
      (hpk_int.sub hp₁_L1).norm
    calc ‖∫ x in B₇, (pk k x * Δ θ x - p₁ x * Δ θ x)‖
        ≤ ∫ x in B₇, ‖pk k x * Δ θ x - p₁ x * Δ θ x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in B₇, MΔ * |pk k x - p₁ x| := by
          refine integral_mono (hi1.sub hi2).norm ((hdiff_L1.mono_set hB₇_sub).const_mul MΔ)
            fun x ↦ ?_
          rw [← sub_mul, norm_mul, Real.norm_eq_abs, mul_comm]; gcongr; exact hMΔ x
      _ = MΔ * ∫ x in B₇, |pk k x - p₁ x| := integral_const_mul _ _
      _ ≤ MΔ * ∫ x in B₂, |pk k x - p₁ x| :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hdiff_L1
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.EventuallySubset.of_subset hB₇_sub)) hMΔ_nn
  have hR_tend : Tendsto (fun k ↦ ∫ x in B₇, ⟪fk k x, ∇ θ x⟫) atTop
      (𝓝 (∫ x in B₇, ⟪b x, ∇ θ x⟫)) := by
    have hg_eq_b : ∫ x in B₇, ⟪g x, ∇ θ x⟫ = ∫ x in B₇, ⟪b x, ∇ θ x⟫ :=
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by rw [hgb x hx]
    rw [← hg_eq_b, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hf_L1.const_mul Mg)
    have hi1 : IntegrableOn (fun x ↦ ⟪fk k x, ∇ θ x⟫) B₇ volume :=
      (((hf_cd k).continuous.inner hgrad_cd.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (7 * a / 4))).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun x ↦ ⟪g x, ∇ θ x⟫) B₇ volume :=
      (hg_L1.integrableOn.norm.mul_const Mg).mono'
        ((hg_m.mono_measure Measure.restrict_le_self).inner
          hgrad_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hMg x) (norm_nonneg _)))
    rw [← integral_sub hi1 hi2]
    have hfk_int : IntegrableOn (fk k) B₂ volume :=
      ((hf_cd k).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * a))).mono_set ball_subset_closedBall
    have hdiff_L1 : IntegrableOn (fun x ↦ ‖fk k x - g x‖) B₂ volume :=
      (hfk_int.sub hg_L1.integrableOn).norm
    calc ‖∫ x in B₇, (⟪fk k x, ∇ θ x⟫ - ⟪g x, ∇ θ x⟫)‖
        ≤ ∫ x in B₇, ‖⟪fk k x, ∇ θ x⟫ - ⟪g x, ∇ θ x⟫‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in B₇, Mg * ‖fk k x - g x‖ := by
          refine integral_mono (hi1.sub hi2).norm ((hdiff_L1.mono_set hB₇_sub).const_mul Mg)
            fun x ↦ ?_
          rw [← inner_sub_left, mul_comm]
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hMg x) (norm_nonneg _))
      _ = Mg * ∫ x in B₇, ‖fk k x - g x‖ := integral_const_mul _ _
      _ ≤ Mg * ∫ x in B₂, ‖fk k x - g x‖ :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hdiff_L1
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.EventuallySubset.of_subset hB₇_sub)) hMg_nn
  exact tendsto_nhds_unique hL_tend (hR_tend.congr fun k ↦ (happrox k).symm)

/-! ### Newtonian pressure potential $(p_1, P_1)$ and $L^{9/8}$ bounds -/

/-- Construction of the Newtonian pressure potential $(p_1, P_1)$ associated to a space-time vector
field $b$ in $L^{3/2}_t L^{9/8}_x(B_{2a} \times (t_1, t_2))$, with constant depending on $a$. -/
theorem exists_newtonianPressure_and_grad {a : ℝ} (ha : 0 < a) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {t₁ t₂ : ℝ} {b : Spacetime3 → Vec3},
      AEStronglyMeasurable b (volume.restrict (unitBall (2 * a) ×ˢ Ioo t₁ t₂)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
        IntegrableOn (fun x ↦ ‖b (x, t)‖ ^ (9 / 8 : ℝ)) (unitBall (2 * a)) volume) →
      IntegrableOn
        (fun t ↦ (∫ x in unitBall (2 * a), ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ))
        (Ioo t₁ t₂) volume →
      ∃ (p₁ : Spacetime3 → ℝ) (P₁ : Spacetime3 → Vec3),
        AEStronglyMeasurable p₁ (volume.restrict (unitBall (2 * a) ×ˢ Ioo t₁ t₂)) ∧
        AEStronglyMeasurable P₁ (volume.restrict (unitBall (2 * a) ×ˢ Ioo t₁ t₂)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
          IntegrableOn (fun x ↦ |p₁ (x, t)| ^ (9 / 8 : ℝ)) (unitBall (2 * a)) volume ∧
          IntegrableOn (fun x ↦ ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) (unitBall (2 * a)) volume ∧
          (∫ x in unitBall (2 * a), |p₁ (x, t)| ^ (9 / 8 : ℝ)) ≤
            C₁ * (∫ x in unitBall (2 * a), ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ∧
          (∫ x in unitBall (2 * a), ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) ≤
            C₁ * (∫ x in unitBall (2 * a), ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ∧
          (∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
            tsupport θ ⊆ unitBall (2 * a) →
              ∫ x in unitBall (2 * a), p₁ (x, t) • ∇ θ x =
                -∫ x in unitBall (2 * a), θ x • P₁ (x, t)) ∧
          (∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
            tsupport θ ⊆ unitBall (7 * a / 4) →
              ∫ x in unitBall (7 * a / 4), p₁ (x, t) * Δ θ x =
                ∫ x in unitBall (7 * a / 4), ⟪b (x, t), ∇ θ x⟫) := by
  obtain ⟨C_Y, hCY_nn, hCY⟩ := exists_eLpNorm_fderiv_newtonianKernel_convolution_ball_le (2 * a)
  obtain ⟨C_CZ, hCCZ_pos, hCCZ⟩ := exists_eLpNorm_fderiv_fderiv_newtonianKernel_convolution_le
  let C_p : ℝ := 3 * C_Y
  let C_P : ℝ := 9 * C_CZ
  let C₁ : ℝ := max (C_p ^ (9 / 8 : ℝ)) (C_P ^ (9 / 8 : ℝ)) + 1
  have hCp_nn : 0 ≤ C_p := by positivity
  have hCP_nn : 0 ≤ C_P := by positivity
  refine ⟨C₁, by positivity, fun {t₁ t₂ b} hb_meas hb_slice hb_int ↦ ?_⟩
  let B₂ := unitBall (2 * a)
  let I := Ioo t₁ t₂
  let μB := (volume : Measure Vec3).restrict B₂
  let νI := (volume : Measure ℝ).restrict I
  have : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure νI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hprod : (volume : Measure Spacetime3).restrict (B₂ ×ˢ I) = μB.prod νI := by
    dsimp only [μB, νI]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal (9 / 8) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have : Fact (1 ≤ ENNReal.ofReal (9 / 8)) := ⟨hp1⟩
  have hp0 : ENNReal.ofReal (9 / 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hp_top : ENNReal.ofReal (9 / 8) ≠ ⊤ := ENNReal.ofReal_ne_top
  let φ_cut : ContDiffBump (0 : Vec3) := ⟨7 * a / 4, 15 * a / 8, by positivity, by linarith⟩
  let g : Spacetime3 → Vec3 := (B₂ ×ˢ univ).indicator (fun z ↦ φ_cut z.1 • b z)
  have hg_mem (x : Vec3) (t : ℝ) (hx : x ∈ B₂) : g (x, t) = φ_cut x • b (x, t) :=
    indicator_of_mem (mem_prod.mpr ⟨hx, mem_univ _⟩) _
  have hg_notMem (x : Vec3) (t : ℝ) (hx : x ∉ B₂) : g (x, t) = 0 :=
    indicator_of_notMem (fun h ↦ hx (mem_prod.mp h).1) _
  have hg_supp : ∀ t, Function.support (fun x ↦ g (x, t)) ⊆ closedBall 0 (15 * a / 8) :=
    fun t x hx ↦ by
      by_cases hmem : x ∈ B₂
      · rw [Function.mem_support, hg_mem x t hmem] at hx
        have hφ0 : φ_cut x ≠ 0 := fun h0 ↦ hx (by simp [h0])
        exact (φ_cut.tsupport_eq ▸ subset_tsupport φ_cut hφ0)
      · exact (hx (hg_notMem x t hmem)).elim
  have hg_meas : AEStronglyMeasurable g (volume.prod νI) := by
    have hbm_full : AEStronglyMeasurable (fun z : Spacetime3 ↦ φ_cut z.1 • b z)
        ((volume.prod νI).restrict (B₂ ×ˢ univ)) := by
      have hres : (volume.prod νI).restrict (B₂ ×ˢ univ) =
          (volume : Measure Spacetime3).restrict (B₂ ×ˢ I) := by
        rw [hprod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hres]
      exact (φ_cut.continuous.comp continuous_fst).aestronglyMeasurable.smul hb_meas
    exact (aestronglyMeasurable_indicator_iff (measurableSet_ball.prod MeasurableSet.univ)).mpr
      hbm_full
  have hg_le (x : Vec3) (t : ℝ) :
      ‖g (x, t)‖ ≤ B₂.indicator (fun x ↦ ‖b (x, t)‖) x := by
    by_cases hx : x ∈ B₂
    · rw [hg_mem x t hx, indicator_of_mem hx, norm_smul, Real.norm_of_nonneg φ_cut.nonneg]
      calc φ_cut x * ‖b (x, t)‖ ≤ 1 * ‖b (x, t)‖ := by gcongr; exact φ_cut.le_one
        _ = ‖b (x, t)‖ := one_mul _
    · rw [hg_notMem x t hx, indicator_of_notMem hx, norm_zero]
  have hg_slice_meas : ∀ᵐ t ∂νI, AEStronglyMeasurable (fun x ↦ g (x, t)) volume := by
    obtain ⟨g₀, hg₀m, hg₀ae⟩ := hg_meas.prod_swap
    exact (Measure.ae_ae_of_ae_prod hg₀ae).mono fun t ht ↦
      ⟨fun x ↦ g₀ (t, x), hg₀m.comp_measurable measurable_prodMk_left, ht⟩
  have hgood_t : ∀ᵐ t ∂νI,
      AEStronglyMeasurable (fun x ↦ g (x, t)) volume ∧
      IntegrableOn (fun x ↦ ‖b (x, t)‖ ^ (9 / 8 : ℝ)) B₂ volume ∧
      Integrable (fun x ↦ ‖g (x, t)‖ ^ (9 / 8 : ℝ)) volume ∧
      Integrable (fun x ↦ g (x, t)) volume ∧
      (∫ x, ‖g (x, t)‖ ^ (9 / 8 : ℝ)) ≤
        ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) := by
    refine (hg_slice_meas.and hb_slice).mono fun t ⟨hgm, hbi⟩ ↦ ?_
    have hdom_int : Integrable (B₂.indicator (fun x ↦ ‖b (x, t)‖ ^ (9 / 8 : ℝ))) volume :=
      hbi.integrable_indicator measurableSet_ball
    have hpt98 : ∀ x, ‖g (x, t)‖ ^ (9 / 8 : ℝ) ≤
        B₂.indicator (fun x ↦ ‖b (x, t)‖ ^ (9 / 8 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ B₂
      · rw [indicator_of_mem hx]
        have hle := hg_le x t; rw [indicator_of_mem hx] at hle
        exact Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
      · rw [hg_notMem x t hx, indicator_of_notMem hx]; simp
    have hg98_int : Integrable (fun x ↦ ‖g (x, t)‖ ^ (9 / 8 : ℝ)) volume :=
      hdom_int.mono'
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
          hgm.norm)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt98 x)
    have hg1_int : Integrable (fun x ↦ g (x, t)) volume := by
      refine ((integrable_indicator_iff (s := B₂) measurableSet_ball).mpr (integrableOn_const
        (hs := measure_ball_lt_top.ne) (C := (1 : ℝ))) |>.add hg98_int).mono' hgm
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      by_cases hx : x ∈ B₂
      · rw [indicator_of_mem hx]
        by_cases h1 : ‖g (x, t)‖ ≤ 1
        · linarith [Real.rpow_nonneg (norm_nonneg (g (x, t))) (9 / 8 : ℝ)]
        · push Not at h1
          have hle : ‖g (x, t)‖ ≤ ‖g (x, t)‖ ^ (9 / 8 : ℝ) := by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (1 : ℝ) ≤ 9 / 8)
          linarith
      · rw [hg_notMem x t hx, indicator_of_notMem hx]; simp
    have hle_int : ∫ x, ‖g (x, t)‖ ^ (9 / 8 : ℝ) ≤
        ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) := by
      dsimp only [B₂]; rw [unitBall_def, euclidBall_def]
      rw [← integral_indicator measurableSet_ball]
      exact integral_mono hg98_int hdom_int hpt98
    exact ⟨hgm, hbi, hg98_int, hg1_int, hle_int⟩
  have hb98_int_I : Integrable (fun t ↦ ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) νI := by
    refine ((integrable_const (1 : ℝ)).add hb_int).mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · have hb98_meas : AEStronglyMeasurable (fun z ↦ ‖b z‖ ^ (9 / 8 : ℝ)) (μB.prod νI) :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
          (hprod ▸ hb_meas.norm)
      exact hb98_meas.prod_swap.integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      dsimp only [Pi.add_apply]
      set y := ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)
      by_cases hy : y ≤ 1
      · linarith [Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) _ : 0 ≤ y) (4 / 3 : ℝ)]
      · push Not at hy
        have hle : y ≤ y ^ (4 / 3 : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num : (1 : ℝ) ≤ 4 / 3)
        linarith
  let φ_m : ℕ → ContDiffBump (0 : Vec3) := ContDiffBump.shrinking (by positivity : 0 < a / 32)
  let ρ : ℕ → Vec3 → ℝ := fun m ↦ (φ_m m).normed volume
  let f_m : ℕ → Spacetime3 → Vec3 := fun m z ↦
    WithLp.toLp 2 fun j ↦ (ρ m ⋆ (fun y ↦ g (y, z.2) j)) z.1
  let K1 : ℕ → Fin 3 → Vec3 → ℝ := fun m j ↦
    TauCeti.newtonianKernel 3 ⋆ (fun u ↦ fderiv ℝ (ρ m) u (single j 1))
  let K2 : ℕ → Fin 3 → Fin 3 → Vec3 → ℝ := fun m i j ↦
    TauCeti.newtonianKernel 3 ⋆
      (fun u ↦ fderiv ℝ (fun v ↦ fderiv ℝ (ρ m) v (single j 1)) u (single i 1))
  let p_m : ℕ → Spacetime3 → ℝ := fun m z ↦
    ∑ j : Fin 3, ∫ y : Vec3, K1 m j (z.1 - y) * g (y, z.2) j
  let P_m : ℕ → Spacetime3 → Vec3 := fun m z ↦
    WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, ∫ y : Vec3, K2 m i j (z.1 - y) * g (y, z.2) j
  have hρ_cd (m : ℕ) : ContDiff ℝ ∞ (ρ m) := (φ_m m).contDiff_normed
  have hρ_cs (m : ℕ) : HasCompactSupport (ρ m) := (φ_m m).hasCompactSupport_normed
  have hK1_cont (m : ℕ) (j : Fin 3) : Continuous (K1 m j) :=
    (TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 0)
      ((((hρ_cd m).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp))
      (((hρ_cs m).fderiv ℝ).comp_left
        (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) rfl)).continuous
  have hK2_cont (m : ℕ) (i j : Fin 3) : Continuous (K2 m i j) := by
    have h1 := ((hρ_cd m).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := single j 1))
    have hc1 := ((hρ_cs m).fderiv ℝ).comp_left
      (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) rfl
    exact (TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 0)
      (((h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp))
      ((hc1.fderiv ℝ).comp_left
        (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (single i 1)) rfl)).continuous
  have hpm_meas (m : ℕ) : AEStronglyMeasurable (p_m m) (μB.prod νI) :=
    (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      aestronglyMeasurable_conv_slice (hK1_cont m j)
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hg_meas)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hPm_meas (m : ℕ) : AEStronglyMeasurable (P_m m) (μB.prod νI) := by
    have hfull : AEStronglyMeasurable (P_m m) (volume.prod νI) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous
        |>.comp_aestronglyMeasurable ?_
      rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]
      intro i
      exact (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        aestronglyMeasurable_conv_slice (hK2_cont m i j)
          ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hg_meas)).aemeasurable
    exact hfull.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hf_props (m : ℕ) (t : ℝ) (hg1 : Integrable (fun x ↦ g (x, t)) volume) :
      ContDiff ℝ ∞ (fun x ↦ f_m m (x, t)) ∧ HasCompactSupport (fun x ↦ f_m m (x, t)) ∧
      tsupport (fun x ↦ f_m m (x, t)) ⊆ B₂ ∧
      (fun x ↦ p_m m (x, t)) = divNewtonian (fun y ↦ f_m m (y, t)) ∧
      (fun x ↦ P_m m (x, t)) = gradDivNewtonian (fun y ↦ f_m m (y, t)) ∧
      (∀ x i, P_m m (x, t) i = ∇ (fun y ↦ p_m m (y, t)) x i) := by
    have hgj_int (j : Fin 3) : Integrable (fun x ↦ g (x, t) j) volume :=
      (proj j : Vec3 →L[ℝ] ℝ).integrable_comp hg1
    have hgj_supp (j : Fin 3) :
        Function.support (fun x ↦ g (x, t) j) ⊆ closedBall 0 (15 * a / 8) :=
      fun x hx ↦ hg_supp t (fun h0 ↦ hx (by simp [h0]))
    have hfj_cd (j : Fin 3) : ContDiff ℝ ∞ (fun x ↦ f_m m (x, t) j) :=
      (hρ_cs m).contDiff_convolution_left (lsmul ℝ ℝ) (hρ_cd m) (hgj_int j).locallyIntegrable
    have hρ_rOut : (φ_m m).rOut ≤ a / 32 := by
      rw [ContDiffBump.rOut_shrinking]
      exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have hfj_sub (j : Fin 3) :
        tsupport (fun x ↦ f_m m (x, t) j) ⊆ closedBall 0 (61 * a / 32) := by
      have hρ_sub : tsupport (ρ m) ⊆ closedBall 0 (a / 32) := by
        rw [(φ_m m).tsupport_normed_eq (μ := volume)]
        exact closedBall_subset_closedBall hρ_rOut
      have h1 := tsupport_convolution_subset_closedBall hρ_sub (hgj_supp j)
      simpa only [show a / 32 + 15 * a / 8 = 61 * a / 32 by ring] using h1
    have hfj_cs (j : Fin 3) : HasCompactSupport (fun x ↦ f_m m (x, t) j) :=
      (isCompact_closedBall 0 (61 * a / 32)).of_isClosed_subset (isClosed_tsupport _) (hfj_sub j)
    have hf_cd : ContDiff ℝ ∞ (fun x ↦ f_m m (x, t)) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
        (contDiff_pi.mpr hfj_cd)
    have hf_sub_cb : tsupport (fun x ↦ f_m m (x, t)) ⊆ closedBall 0 (61 * a / 32) := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
      by_contra hnot; apply hx; ext j
      exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ f_m m (x, t) j)
        fun hm ↦ hnot (hfj_sub j hm)
    have hcb_B₂ : closedBall (0 : Vec3) (61 * a / 32) ⊆ B₂ := fun x hx ↦ by
      rw [mem_closedBall_zero_iff] at hx; rw [mem_unitBall_iff]; linarith
    have hf_cs : HasCompactSupport (fun x ↦ f_m m (x, t)) :=
      (isCompact_closedBall 0 (61 * a / 32)).of_isClosed_subset (isClosed_tsupport _) hf_sub_cb
    have hp_eq : (fun x ↦ p_m m (x, t)) = divNewtonian (fun y ↦ f_m m (y, t)) := by
      funext x
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hfj_cs j).fderiv_convolution_right_apply (lsmul ℝ ℝ)
        (TauCeti.locallyIntegrable_newtonianKernel 3) ((hfj_cd j).of_le (by simp)) x (single j 1)]
      have hfd_eq : (fun y ↦ fderiv ℝ (fun u ↦ f_m m (u, t) j) y (single j 1)) =
          (fun u ↦ fderiv ℝ (ρ m) u (single j 1)) ⋆ (fun y ↦ g (y, t) j) :=
        funext fun y ↦ fderiv_convolution_left_eq (hρ_cd m) (hρ_cs m) (hgj_int j) (single j 1) y
      rw [hfd_eq, newtonianKernel_convolution_assoc
        (((hρ_cd m).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
        (((hρ_cs m).fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) rfl)
        (hgj_int j) (hgj_supp j) x]
      change ∫ y, K1 m j (x - y) * g (y, t) j = ∫ u, K1 m j u * g (x - u, t) j
      rw [← integral_sub_left_eq_self (fun u ↦ K1 m j u * g (x - u, t) j) volume x]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel])
    have hP_eq : (fun x ↦ P_m m (x, t)) = gradDivNewtonian (fun y ↦ f_m m (y, t)) := by
      funext x; ext i
      dsimp only [P_m, WithLp.ofLp_toLp]; rw [gradDivNewtonian_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfd1_eq :
          (fun u ↦ fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun y ↦ f_m m (y, t) j) u
            (single j 1)) =
          TauCeti.newtonianKernel 3 ⋆
            fun y ↦ fderiv ℝ (fun u ↦ f_m m (u, t) j) y (single j 1) :=
        funext fun u ↦ (hfj_cs j).fderiv_convolution_right_apply (lsmul ℝ ℝ)
          (TauCeti.locallyIntegrable_newtonianKernel 3) ((hfj_cd j).of_le (by simp)) u (single j 1)
      have hgj1_cd :
          ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (fun u ↦ f_m m (u, t) j) y (single j 1)) :=
        ((hfj_cd j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hgj1_cs : HasCompactSupport
          (fun y ↦ fderiv ℝ (fun u ↦ f_m m (u, t) j) y (single j 1)) :=
        ((hfj_cs j).fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) rfl
      rw [hfd1_eq, hgj1_cs.fderiv_convolution_right_apply (lsmul ℝ ℝ)
        (TauCeti.locallyIntegrable_newtonianKernel 3) (hgj1_cd.of_le (by simp)) x (single i 1)]
      have hfd2_eq :
          (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun u ↦ f_m m (u, t) j) z (single j 1)) y
            (single i 1)) =
          (fun u ↦ fderiv ℝ (fun v ↦ fderiv ℝ (ρ m) v (single j 1)) u (single i 1)) ⋆
            (fun y ↦ g (y, t) j) :=
        funext fun y ↦ fderiv_fderiv_convolution_left_eq (hρ_cd m) (hρ_cs m) (hgj_int j)
          (single j 1) (single i 1) y
      have hρ1_cd := ((hρ_cd m).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := single j 1))
      have hρ1_cs := ((hρ_cs m).fderiv ℝ).comp_left
        (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1)) rfl
      rw [hfd2_eq, newtonianKernel_convolution_assoc
        ((hρ1_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
        ((hρ1_cs.fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (single i 1)) rfl)
        (hgj_int j) (hgj_supp j) x]
      change ∫ y, K2 m i j (x - y) * g (y, t) j = ∫ u, K2 m i j u * g (x - u, t) j
      rw [← integral_sub_left_eq_self (fun u ↦ K2 m i j u * g (x - u, t) j) volume x]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel])
    have hP_grad (x : Vec3) (i : Fin 3) : P_m m (x, t) i = ∇ (fun y ↦ p_m m (y, t)) x i := by
      have hterm_cd (j : Fin 3) : ContDiff ℝ 1 (fun y ↦
          fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun u ↦ f_m m (u, t) j) y (single j 1)) :=
        ((TauCeti.contDiff_newtonianKernel_convolution (n := 3) (k := 2)
          ((hfj_cd j).of_le (by simp)) (hfj_cs j)).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiff_const
      rw [gradient_apply_eq_fderiv, hp_eq, congrFun hP_eq x]
      have hd : HasFDerivAt (divNewtonian fun y ↦ f_m m (y, t))
          (∑ j : Fin 3, fderiv ℝ (fun y ↦
            fderiv ℝ (TauCeti.newtonianKernel 3 ⋆ fun u ↦ f_m m (u, t) j) y
              (single j 1)) x) x :=
        HasFDerivAt.fun_sum fun j _ ↦ ((hterm_cd j).differentiable one_ne_zero x).hasFDerivAt
      rw [hd.fderiv, sum_apply]; rfl
    exact ⟨hf_cd, hf_cs, hf_sub_cb.trans hcb_B₂, hp_eq, hP_eq, hP_grad⟩
  -- Slice-wise `L^{9/8}` bounds for `p_m`, `P_m`, and their differences.
  have heLp_single_p (m : ℕ) {t : ℝ} (hg1 : Integrable (fun x ↦ g (x, t)) volume) :
      eLpNorm (fun x ↦ p_m m (x, t)) (ENNReal.ofReal (9 / 8)) μB ≤
        ENNReal.ofReal C_p * eLpNorm (fun x ↦ f_m m (x, t)) (ENNReal.ofReal (9 / 8)) volume := by
    have hm := hf_props m t hg1
    rw [hm.2.2.2.1]
    exact eLpNorm_divNewtonian_le hCY hm.1 hm.2.1 hm.2.2.1
  have heLp_single_P (m : ℕ) {t : ℝ} (hg1 : Integrable (fun x ↦ g (x, t)) volume) :
      eLpNorm (fun x ↦ P_m m (x, t)) (ENNReal.ofReal (9 / 8)) μB ≤
        ENNReal.ofReal C_P * eLpNorm (fun x ↦ f_m m (x, t)) (ENNReal.ofReal (9 / 8)) volume := by
    have hm := hf_props m t hg1
    rw [hm.2.2.2.2.1]
    exact eLpNorm_gradDivNewtonian_le hCCZ hm.1 hm.2.1
  have heLp_diff_p (m n : ℕ) {t : ℝ} (hg1 : Integrable (fun x ↦ g (x, t)) volume) :
      eLpNorm (fun x ↦ p_m m (x, t) - p_m n (x, t)) (ENNReal.ofReal (9 / 8)) μB ≤
        ENNReal.ofReal C_p * eLpNorm (fun x ↦ f_m m (x, t) - f_m n (x, t))
          (ENNReal.ofReal (9 / 8)) volume := by
    have hm := hf_props m t hg1
    have hn := hf_props n t hg1
    have heq : (fun x ↦ p_m m (x, t) - p_m n (x, t)) =
        divNewtonian ((fun y ↦ f_m m (y, t)) - fun y ↦ f_m n (y, t)) := funext fun x ↦ by
      rw [divNewtonian_sub hm.1 hm.2.1 hn.1 hn.2.1 x, ← congrFun hm.2.2.2.1 x,
        ← congrFun hn.2.2.2.1 x]
    rw [heq]
    exact eLpNorm_divNewtonian_le hCY (hm.1.sub hn.1) (hm.2.1.sub hn.2.1)
      ((tsupport_sub _ _).trans (union_subset hm.2.2.1 hn.2.2.1))
  have heLp_diff_P (m n : ℕ) {t : ℝ} (hg1 : Integrable (fun x ↦ g (x, t)) volume) :
      eLpNorm (fun x ↦ P_m m (x, t) - P_m n (x, t)) (ENNReal.ofReal (9 / 8)) μB ≤
        ENNReal.ofReal C_P * eLpNorm (fun x ↦ f_m m (x, t) - f_m n (x, t))
          (ENNReal.ofReal (9 / 8)) volume := by
    have hm := hf_props m t hg1
    have hn := hf_props n t hg1
    have heq : (fun x ↦ P_m m (x, t) - P_m n (x, t)) =
        gradDivNewtonian ((fun y ↦ f_m m (y, t)) - fun y ↦ f_m n (y, t)) := funext fun x ↦ by
      rw [gradDivNewtonian_sub hm.1 hm.2.1 hn.1 hn.2.1 x, ← congrFun hm.2.2.2.2.1 x,
        ← congrFun hn.2.2.2.2.1 x]
    rw [heq]
    exact eLpNorm_gradDivNewtonian_le hCCZ (hm.1.sub hn.1) (hm.2.1.sub hn.2.1)
  -- Young's inequality for `f_m m (·, t) = ρ m ⋆ g (·, t)`.
  have hfm_eq_vec (m : ℕ) (t : ℝ) (hg1 : Integrable (fun x ↦ g (x, t)) volume) :
      (fun x ↦ f_m m (x, t)) = ρ m ⋆[lsmul ℝ ℝ, volume] (fun y ↦ g (y, t)) := by
    funext x; ext j
    change ∫ y, ρ m y * g (x - y, t) j = (∫ y, ρ m y • g (x - y, t)) j
    obtain ⟨Mρ, hMρ⟩ := (hρ_cs m).exists_bound_of_continuous (hρ_cd m).continuous
    have hint : Integrable (fun y ↦ ρ m y • g (x - y, t)) volume :=
      ((hg1.comp_sub_left x).norm.const_mul Mρ).mono'
        ((hρ_cd m).continuous.aestronglyMeasurable.smul
          (hg1.comp_sub_left x).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by rw [norm_smul]; gcongr; exact hMρ y)
    simpa [smul_eq_mul] using (proj j : Vec3 →L[ℝ] ℝ).integral_comp_comm hint
  have hfm_young (m : ℕ) {t : ℝ} (hgm : AEStronglyMeasurable (fun x ↦ g (x, t)) volume)
      (hg1 : Integrable (fun x ↦ g (x, t)) volume) :
      eLpNorm (fun x ↦ f_m m (x, t)) (ENNReal.ofReal (9 / 8)) volume ≤
        eLpNorm (fun x ↦ g (x, t)) (ENNReal.ofReal (9 / 8)) volume := by
    rw [hfm_eq_vec m t hg1]
    have h1 := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
      (μ := (volume : Measure Vec3)) (lsmul ℝ ℝ) (p := 1) (q := ENNReal.ofReal (9 / 8))
      (r := ENNReal.ofReal (9 / 8)) le_rfl hp1 (by simp)
      (φ_m m).integrable_normed.aestronglyMeasurable hgm
    have hρ1 : eLpNorm (ρ m) 1 volume = 1 := by
      rw [eLpNorm_one_eq_lintegral_eNorm (φ_m m).integrable_normed.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (φ_m m).integrable_normed]
      have heq : ∫ x, ‖ρ m x‖ = ∫ x, ρ m x :=
        integral_congr_ae (Eventually.of_forall fun x ↦
          Real.norm_of_nonneg ((φ_m m).nonneg_normed x))
      rw [heq, (φ_m m).integral_normed, ENNReal.ofReal_one]
    have hlsmul : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] Vec3 →L[ℝ] Vec3)‖ₑ ≤ 1 :=
      ContinuousLinearMap.opENorm_lsmul_le
    calc eLpNorm (ρ m ⋆[lsmul ℝ ℝ, volume] fun y ↦ g (y, t))
          (ENNReal.ofReal (9 / 8)) volume
        ≤ ‖(lsmul ℝ ℝ : ℝ →L[ℝ] Vec3 →L[ℝ] Vec3)‖ₑ * eLpNorm (ρ m) 1 volume *
            eLpNorm (fun y ↦ g (y, t)) (ENNReal.ofReal (9 / 8)) volume := h1
      _ ≤ 1 * 1 * eLpNorm (fun y ↦ g (y, t)) (ENNReal.ofReal (9 / 8)) volume := by
          rw [hρ1]; gcongr
      _ = eLpNorm (fun y ↦ g (y, t)) (ENNReal.ofReal (9 / 8)) volume := by simp
  -- Membership of `p_m m` and `P_m m` in `Lp (9/8)` on `μB.prod νI`.
  have hmem_of {E : Type} [NormedAddCommGroup E] (u : Spacetime3 → E) {C : ℝ} (hC : 0 ≤ C)
      (hum : AEStronglyMeasurable u (μB.prod νI))
      (huc : ∀ t, Integrable (fun x ↦ g (x, t)) volume → Continuous (fun x ↦ u (x, t)))
      (hubd : ∀ t, AEStronglyMeasurable (fun x ↦ g (x, t)) volume →
        Integrable (fun x ↦ g (x, t)) volume →
        eLpNorm (fun x ↦ u (x, t)) (ENNReal.ofReal (9 / 8)) μB ≤
          ENNReal.ofReal C * eLpNorm (fun x ↦ g (x, t)) (ENNReal.ofReal (9 / 8)) volume) :
      MemLp u (ENNReal.ofReal (9 / 8)) (μB.prod νI) := by
    refine (integrable_norm_rpow_iff hum hp0 hp_top).mp ?_
    rw [ENNReal.toReal_ofReal (by norm_num)]
    have hm98 : AEStronglyMeasurable (fun z ↦ ‖u z‖ ^ (9 / 8 : ℝ)) (μB.prod νI) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
        hum.norm
    rw [integrable_prod_iff' hm98]
    have hslice : ∀ᵐ t ∂νI, Integrable (fun x ↦ ‖u (x, t)‖ ^ (9 / 8 : ℝ)) μB ∧
        (∫ x, ‖u (x, t)‖ ^ (9 / 8 : ℝ) ∂μB) ≤
          C ^ (9 / 8 : ℝ) * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) := by
      refine hgood_t.mono fun t ⟨hgm, _, hg98, hg1, hgle⟩ ↦ ?_
      have hres := integral_rpow_le_of_eLpNorm_le hC (huc t hg1).aestronglyMeasurable hgm hg98
        (hubd t hgm hg1)
      exact ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_left hgle (Real.rpow_nonneg hC _))⟩
    refine ⟨hslice.mono fun _ h ↦ h.1, (hb98_int_I.const_mul (C ^ (9 / 8 : ℝ))).mono'
      hm98.prod_swap.norm.integral_prod_right' (hslice.mono fun t ht ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq :
        ∫ x, ‖‖u (x, t)‖ ^ (9 / 8 : ℝ)‖ ∂μB =
          ∫ x, ‖u (x, t)‖ ^ (9 / 8 : ℝ) ∂μB :=
      integral_congr_ae (Eventually.of_forall fun _ ↦
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
    exact heq.le.trans ht.2
  have hpm_mem (m : ℕ) : MemLp (p_m m) (ENNReal.ofReal (9 / 8)) (μB.prod νI) :=
    hmem_of (p_m m) hCp_nn (hpm_meas m)
      (fun t hg1 ↦ by
        have hm := hf_props m t hg1
        rw [hm.2.2.2.1]; exact (contDiff_divNewtonian hm.1 hm.2.1).continuous)
      (fun t hgm hg1 ↦ (heLp_single_p m hg1).trans
        (mul_le_mul_of_nonneg_left (hfm_young m hgm hg1) zero_le))
  have hPm_mem (m : ℕ) : MemLp (P_m m) (ENNReal.ofReal (9 / 8)) (μB.prod νI) :=
    hmem_of (P_m m) hCP_nn (hPm_meas m)
      (fun t hg1 ↦ by
        have hm := hf_props m t hg1
        rw [hm.2.2.2.2.1]; exact continuous_gradDivNewtonian hm.1 hm.2.1)
      (fun t hgm hg1 ↦ (heLp_single_P m hg1).trans
        (mul_le_mul_of_nonneg_left (hfm_young m hgm hg1) zero_le))
  -- Show `∫ t in I, ∫ x, ‖f_m m (x, t) - g (x, t)‖ ^ (9/8) → 0` by DCT.
  let d_m : ℕ → ℝ → ℝ := fun m t ↦ ∫ x, ‖f_m m (x, t) - g (x, t)‖ ^ (9 / 8 : ℝ)
  have hd_meas (m : ℕ) : AEStronglyMeasurable (d_m m) νI := by
    have hfm_meas : AEStronglyMeasurable (f_m m) (volume.prod νI) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous
        |>.comp_aestronglyMeasurable ?_
      rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]
      intro j
      have h := aestronglyMeasurable_conv_slice (hρ_cd m).continuous
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hg_meas)
      refine h.aemeasurable.congr (Eventually.of_forall fun z ↦ ?_)
      change ∫ y, ρ m (z.1 - y) * g (y, z.2) j = ∫ t, ρ m t * g (z.1 - t, z.2) j
      rw [← integral_sub_left_eq_self (fun t ↦ ρ m t * g (z.1 - t, z.2) j) volume z.1]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel])
    have hdiff_meas : AEStronglyMeasurable (fun z ↦ ‖f_m m z - g z‖ ^ (9 / 8 : ℝ))
        (volume.prod νI) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
        (hfm_meas.sub hg_meas).norm
    exact hdiff_meas.prod_swap.integral_prod_right'
  have hfm_sub_eLp (m : ℕ) {t : ℝ} (hgm : AEStronglyMeasurable (fun x ↦ g (x, t)) volume)
      (hg1 : Integrable (fun x ↦ g (x, t)) volume) :
      eLpNorm (fun x ↦ f_m m (x, t) - g (x, t)) (ENNReal.ofReal (9 / 8)) volume ≤
        ENNReal.ofReal 2 * eLpNorm (fun x ↦ g (x, t)) (ENNReal.ofReal (9 / 8)) volume :=
    (eLpNorm_sub_le hp1).trans
      (by rw [ENNReal.ofReal_ofNat, two_mul]; gcongr; exact hfm_young m hgm hg1)
  have hd_bound : ∀ m, ∀ᵐ t ∂νI, ‖d_m m t‖ ≤
      (2 : ℝ) ^ (9 / 8 : ℝ) * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) := fun m ↦ by
    refine hgood_t.mono fun t ⟨hgm, _, hg98, hg1, hgle⟩ ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hres := integral_rpow_le_of_eLpNorm_le (by norm_num : (0 : ℝ) ≤ 2)
      ((hf_props m t hg1).1.continuous.aestronglyMeasurable.sub hgm) hgm hg98
      (hfm_sub_eLp m hgm hg1)
    exact hres.2.trans (mul_le_mul_of_nonneg_left hgle (by positivity))
  have hd_int (m : ℕ) : Integrable (d_m m) νI :=
    (hb98_int_I.const_mul _).mono' (hd_meas m) (hd_bound m)
  have hd_ae_lim : ∀ᵐ t ∂νI, Tendsto (fun m ↦ d_m m t) atTop (𝓝 0) := by
    refine hgood_t.mono fun t ⟨hgm, _, hg98, hg1, _⟩ ↦ ?_
    have hg_memLp : MemLp (fun x ↦ g (x, t)) (ENNReal.ofReal (9 / 8)) volume := by
      refine (integrable_norm_rpow_iff hgm hp0 hp_top).mp ?_
      rwa [ENNReal.toReal_ofReal (by norm_num)]
    have hlim := TauCeti.tendsto_eLpNorm_normed_convolution_sub
      (p := ENNReal.ofReal (9 / 8)) (ENNReal.ofReal_ne_top)
      (ContDiffBump.tendsto_rOut_shrinking (by positivity : 0 < a / 32)) hg_memLp
    have hpow : Tendsto (fun m ↦ (eLpNorm (fun x ↦ f_m m (x, t) - g (x, t))
          (ENNReal.ofReal (9 / 8)) volume).toReal ^ (9 / 8 : ℝ)) atTop (𝓝 0) := by
      rw [← Real.zero_rpow (by norm_num : (9 / 8 : ℝ) ≠ 0)]
      refine ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).tendsto 0).comp ?_
      refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).congr fun m ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1
      refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply]
      change (ρ m ⋆[lsmul ℝ ℝ, volume] fun y ↦ g (y, t)) x - g (x, t) =
        f_m m (x, t) - g (x, t)
      rw [← hfm_eq_vec m t hg1]
    refine hpow.congr fun m ↦ ?_
    have hdiff_m := (hf_props m t hg1).1.continuous.aestronglyMeasurable.sub hgm
    have hdiff_mem :
        MemLp (fun x ↦ f_m m (x, t) - g (x, t)) (ENNReal.ofReal (9 / 8)) volume := by
      refine (integrable_norm_rpow_iff hdiff_m hp0 hp_top).mp ?_
      rw [ENNReal.toReal_ofReal (by norm_num)]
      exact (integral_rpow_le_of_eLpNorm_le (by norm_num : (0 : ℝ) ≤ 2) hdiff_m hgm hg98
        (hfm_sub_eLp m hgm hg1)).1
    rw [eLpNorm_98_toReal_eq_rpow_integral hdiff_mem,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      show (8 / 9 : ℝ) * (9 / 8) = 1 by norm_num, Real.rpow_one]
  have hd_tendsto : Tendsto (fun m ↦ ∫ t, d_m m t ∂νI) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun t ↦ (2 : ℝ) ^ (9 / 8 : ℝ) * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ))
      hd_meas (hb98_int_I.const_mul _) hd_bound hd_ae_lim
  -- Cauchy property in `Lp` on `μB.prod νI`.
  let p_Lp : ℕ → Lp ℝ (ENNReal.ofReal (9 / 8)) (μB.prod νI) :=
    fun m ↦ (hpm_mem m).toLp (p_m m)
  let P_Lp : ℕ → Lp Vec3 (ENNReal.ofReal (9 / 8)) (μB.prod νI) :=
    fun m ↦ (hPm_mem m).toLp (P_m m)
  have hdiff_int_t (m n : ℕ) : ∀ᵐ t ∂νI,
      Integrable (fun x ↦ ‖f_m m (x, t) - f_m n (x, t)‖ ^ (9 / 8 : ℝ)) volume ∧
      (∫ x, ‖f_m m (x, t) - f_m n (x, t)‖ ^ (9 / 8 : ℝ)) ≤ 4 * (d_m m t + d_m n t) := by
    refine hgood_t.mono fun t ⟨hgm, _, hg98, hg1, _⟩ ↦ ?_
    have hm := hf_props m t hg1
    have hn := hf_props n t hg1
    have hd_m_int := (integral_rpow_le_of_eLpNorm_le (by norm_num : (0 : ℝ) ≤ 2)
      (hm.1.continuous.aestronglyMeasurable.sub hgm) hgm hg98 (hfm_sub_eLp m hgm hg1)).1
    have hd_n_int := (integral_rpow_le_of_eLpNorm_le (by norm_num : (0 : ℝ) ≤ 2)
      (hn.1.continuous.aestronglyMeasurable.sub hgm) hgm hg98 (hfm_sub_eLp n hgm hg1)).1
    have hpt : ∀ x, ‖f_m m (x, t) - f_m n (x, t)‖ ^ (9 / 8 : ℝ) ≤
        4 * (‖f_m m (x, t) - g (x, t)‖ ^ (9 / 8 : ℝ) +
          ‖f_m n (x, t) - g (x, t)‖ ^ (9 / 8 : ℝ)) := fun x ↦ by
      have htri : ‖f_m m (x, t) - f_m n (x, t)‖ ≤
          ‖f_m m (x, t) - g (x, t)‖ + ‖f_m n (x, t) - g (x, t)‖ := by
        have hsub : f_m m (x, t) - f_m n (x, t) =
            (f_m m (x, t) - g (x, t)) - (f_m n (x, t) - g (x, t)) := by abel
        rw [hsub]; exact norm_sub_le _ _
      set u := ‖f_m m (x, t) - g (x, t)‖
      set v := ‖f_m n (x, t) - g (x, t)‖
      have hmax_nn : 0 ≤ max u v := le_trans (norm_nonneg _) (le_max_left u v)
      have h2le : (2 : ℝ) ^ (9 / 8 : ℝ) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by norm_num : (9 / 8 : ℝ) ≤ 2)).trans_eq (by norm_num)
      have hmax_le : (max u v) ^ (9 / 8 : ℝ) ≤ u ^ (9 / 8 : ℝ) + v ^ (9 / 8 : ℝ) := by
        rcases le_total u v with h | h
        · rw [max_eq_right h]
          linarith [Real.rpow_nonneg (norm_nonneg (f_m m (x, t) - g (x, t))) (9 / 8 : ℝ)]
        · rw [max_eq_left h]
          linarith [Real.rpow_nonneg (norm_nonneg (f_m n (x, t) - g (x, t))) (9 / 8 : ℝ)]
      calc ‖f_m m (x, t) - f_m n (x, t)‖ ^ (9 / 8 : ℝ)
          ≤ (2 * max u v) ^ (9 / 8 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) (by linarith [le_max_left u v, le_max_right u v])
              (by norm_num)
        _ = (2 : ℝ) ^ (9 / 8 : ℝ) * (max u v) ^ (9 / 8 : ℝ) :=
            Real.mul_rpow (by norm_num) hmax_nn
        _ ≤ 4 * (max u v) ^ (9 / 8 : ℝ) := by gcongr
        _ ≤ 4 * (u ^ (9 / 8 : ℝ) + v ^ (9 / 8 : ℝ)) := by gcongr
    have hdom := (hd_m_int.add hd_n_int).const_mul (4 : ℝ)
    have hdiff_i :
        Integrable (fun x ↦ ‖f_m m (x, t) - f_m n (x, t)‖ ^ (9 / 8 : ℝ)) volume :=
      hdom.mono' ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8))
        |>.comp_aestronglyMeasurable
          (hm.1.continuous.sub hn.1.continuous).norm.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt x)
    refine ⟨hdiff_i, ?_⟩
    refine (integral_mono hdiff_i hdom hpt).trans_eq ?_
    rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add hd_m_int hd_n_int]; rfl
  have hdist_of {E : Type} [NormedAddCommGroup E] (u : ℕ → Spacetime3 → E) {C : ℝ}
      (hC : 0 ≤ C) (hum : ∀ m, MemLp (u m) (ENNReal.ofReal (9 / 8)) (μB.prod νI))
      (huc : ∀ m t, Integrable (fun x ↦ g (x, t)) volume → Continuous (fun x ↦ u m (x, t)))
      (heLp_d : ∀ m n t, Integrable (fun x ↦ g (x, t)) volume →
        eLpNorm (fun x ↦ u m (x, t) - u n (x, t)) (ENNReal.ofReal (9 / 8)) μB ≤
          ENNReal.ofReal C * eLpNorm (fun x ↦ f_m m (x, t) - f_m n (x, t))
            (ENNReal.ofReal (9 / 8)) volume)
      (m n : ℕ) :
      dist ((hum m).toLp (u m)) ((hum n).toLp (u n)) ≤
        C * (4 * ((∫ t, d_m m t ∂νI) + ∫ t, d_m n t ∂νI)) ^ (8 / 9 : ℝ) := by
    have hd_mem : MemLp (fun z ↦ u m z - u n z) (ENNReal.ofReal (9 / 8)) (μB.prod νI) :=
      (hum m).sub (hum n)
    have hd_int' : Integrable (fun z ↦ ‖u m z - u n z‖ ^ (9 / 8 : ℝ)) (μB.prod νI) := by
      have h := (integrable_norm_rpow_iff hd_mem.aestronglyMeasurable hp0 hp_top).mpr hd_mem
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8)] using h
    have hdu_ae : ∀ᵐ t ∂νI,
        (∫ x, ‖u m (x, t) - u n (x, t)‖ ^ (9 / 8 : ℝ) ∂μB) ≤
          C ^ (9 / 8 : ℝ) * (4 * (d_m m t + d_m n t)) := by
      refine (hgood_t.and (hdiff_int_t m n)).mono fun t ⟨⟨_, _, _, hg1, _⟩, hdi, hle⟩ ↦ ?_
      have hfm_sub_m : AEStronglyMeasurable (fun x ↦ f_m m (x, t) - f_m n (x, t)) volume :=
        ((hf_props m t hg1).1.continuous.sub (hf_props n t hg1).1.continuous).aestronglyMeasurable
      have hres := integral_rpow_le_of_eLpNorm_le hC
        ((huc m t hg1).sub (huc n t hg1)).aestronglyMeasurable hfm_sub_m hdi (heLp_d m n t hg1)
      exact hres.2.trans (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hC _))
    have hsum_nn : 0 ≤ 4 * ((∫ t, d_m m t ∂νI) + ∫ t, d_m n t ∂νI) := by
      have h1 : 0 ≤ ∫ t, d_m m t ∂νI :=
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have h2 : 0 ≤ ∫ t, d_m n t ∂νI :=
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      linarith
    have hdist_eq : dist ((hum m).toLp (u m)) ((hum n).toLp (u n)) =
        (eLpNorm (fun z ↦ u m z - u n z) (ENNReal.ofReal (9 / 8)) (μB.prod νI)).toReal := by
      rw [dist_eq_norm, Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae
        ((Lp.coeFn_sub _ _).trans (((hum m).coeFn_toLp).sub (hum n).coeFn_toLp))
    rw [hdist_eq, eLpNorm_98_toReal_eq_rpow_integral hd_mem]
    have hint_le : ∫ z, ‖u m z - u n z‖ ^ (9 / 8 : ℝ) ∂(μB.prod νI) ≤
        C ^ (9 / 8 : ℝ) * (4 * ((∫ t, d_m m t ∂νI) + ∫ t, d_m n t ∂νI)) := by
      rw [integral_prod_symm _ hd_int']
      have hdom_t := (((hd_int m).add (hd_int n)).const_mul (4 : ℝ)).const_mul (C ^ (9 / 8 : ℝ))
      refine (integral_mono_ae hd_int'.integral_prod_right hdom_t hdu_ae).trans_eq ?_
      rw [integral_const_mul, integral_const_mul]
      simp only [Pi.add_apply]
      rw [integral_add (hd_int m) (hd_int n)]
    calc (∫ z, ‖u m z - u n z‖ ^ (9 / 8 : ℝ) ∂(μB.prod νI)) ^ (8 / 9 : ℝ)
        ≤ (C ^ (9 / 8 : ℝ) *
            (4 * ((∫ t, d_m m t ∂νI) + ∫ t, d_m n t ∂νI))) ^ (8 / 9 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hint_le (by norm_num)
      _ = C * (4 * ((∫ t, d_m m t ∂νI) + ∫ t, d_m n t ∂νI)) ^ (8 / 9 : ℝ) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hC _) hsum_nn, ← Real.rpow_mul hC]; norm_num
  have hd_nn (m : ℕ) : 0 ≤ ∫ t, d_m m t ∂νI :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hp_cauchy : CauchySeq p_Lp :=
    cauchySeq_of_rpow_89_bound hCp_nn hd_nn hd_tendsto fun m n ↦
      hdist_of p_m hCp_nn hpm_mem (fun k t hg1 ↦ by
        have hk := hf_props k t hg1; rw [hk.2.2.2.1]
        exact (contDiff_divNewtonian hk.1 hk.2.1).continuous)
        (fun m n _ hg1 ↦ heLp_diff_p m n hg1) m n
  have hP_cauchy : CauchySeq P_Lp :=
    cauchySeq_of_rpow_89_bound hCP_nn hd_nn hd_tendsto fun m n ↦
      hdist_of P_m hCP_nn hPm_mem (fun k t hg1 ↦ by
        have hk := hf_props k t hg1; rw [hk.2.2.2.2.1]
        exact continuous_gradDivNewtonian hk.1 hk.2.1)
        (fun m n _ hg1 ↦ heLp_diff_P m n hg1) m n
  obtain ⟨p₁_Lp, hp₁_tend⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  obtain ⟨P₁_Lp, hP₁_tend⟩ := cauchySeq_tendsto_of_complete hP_cauchy
  let p₁ : Spacetime3 → ℝ := (p₁_Lp : Spacetime3 → ℝ)
  let P₁ : Spacetime3 → Vec3 := (P₁_Lp : Spacetime3 → Vec3)
  -- Extract a common subsequence converging slice-wise in `L^{9/8}(B₂)` for a.e. `t ∈ I`.
  let F : ℕ → ℝ → ℝ := fun m t ↦
    (∫ x in B₂, |p_m m (x, t) - p₁ (x, t)| ^ (9 / 8 : ℝ)) +
      (∫ x in B₂, ‖P_m m (x, t) - P₁ (x, t)‖ ^ (9 / 8 : ℝ))
  have hF_int_lim :
      (∀ m, Integrable (F m) νI) ∧ Tendsto (fun m ↦ ∫ t, F m t ∂νI) atTop (𝓝 0) := by
    have hdiff_int_of {E : Type} [NormedAddCommGroup E] (u : ℕ → Spacetime3 → E)
        (v_Lp : Lp E (ENNReal.ofReal (9 / 8)) (μB.prod νI))
        (hum : ∀ m, MemLp (u m) (ENNReal.ofReal (9 / 8)) (μB.prod νI)) (m : ℕ) :
        Integrable (fun z ↦ ‖u m z - (v_Lp : Spacetime3 → E) z‖ ^ (9 / 8 : ℝ))
          (μB.prod νI) := by
      have hm := (hum m).sub (Lp.memLp v_Lp)
      have h := (integrable_norm_rpow_iff hm.aestronglyMeasurable hp0 hp_top).mpr hm
      simpa only [Pi.sub_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8)] using h
    have hlim_of {E : Type} [NormedAddCommGroup E] (u : ℕ → Spacetime3 → E)
        (v_Lp : Lp E (ENNReal.ofReal (9 / 8)) (μB.prod νI))
        (hum : ∀ m, MemLp (u m) (ENNReal.ofReal (9 / 8)) (μB.prod νI))
        (htend : Tendsto (fun m ↦ (hum m).toLp (u m)) atTop (𝓝 v_Lp)) :
        Tendsto (fun m ↦ ∫ t, (∫ x in B₂,
          ‖u m (x, t) - (v_Lp : Spacetime3 → E) (x, t)‖ ^ (9 / 8 : ℝ)) ∂νI)
            atTop (𝓝 0) := by
      rw [← Real.zero_rpow (by norm_num : (9 / 8 : ℝ) ≠ 0)]
      refine (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).tendsto 0).comp
        (tendsto_iff_dist_tendsto_zero.mp htend)).congr fun m ↦ ?_
      have hdist_eq : dist ((hum m).toLp (u m)) v_Lp =
          (eLpNorm (fun z ↦ u m z - (v_Lp : Spacetime3 → E) z) (ENNReal.ofReal (9 / 8))
            (μB.prod νI)).toReal := by
        rw [dist_eq_norm, Lp.norm_def]
        congr 1
        exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
          (((hum m).coeFn_toLp).sub EventuallyEq.rfl))
      have hsub_mem : MemLp (fun z ↦ u m z - (v_Lp : Spacetime3 → E) z)
          (ENNReal.ofReal (9 / 8)) (μB.prod νI) := (hum m).sub (Lp.memLp v_Lp)
      dsimp only [Function.comp_apply]
      rw [hdist_eq, eLpNorm_98_toReal_eq_rpow_integral hsub_mem,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        show (8 / 9 : ℝ) * (9 / 8) = 1 by norm_num, Real.rpow_one,
        integral_prod_symm _ (hdiff_int_of u v_Lp hum m)]
    refine ⟨fun m ↦ (hdiff_int_of p_m p₁_Lp hpm_mem m).integral_prod_right.add
      (hdiff_int_of P_m P₁_Lp hPm_mem m).integral_prod_right, ?_⟩
    have hsum :=
      (hlim_of p_m p₁_Lp hpm_mem hp₁_tend).add (hlim_of P_m P₁_Lp hPm_mem hP₁_tend)
    rw [add_zero] at hsum
    exact hsum.congr fun m ↦
      (integral_add (hdiff_int_of p_m p₁_Lp hpm_mem m).integral_prod_right
        (hdiff_int_of P_m P₁_Lp hPm_mem m).integral_prod_right).symm
  have hF_inMeas : TendstoInMeasure νI F atTop (0 : ℝ → ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto 0 |>.comp hF_int_lim.2).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hF_int_lim.1 m).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hF_int_lim.1 m)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    exact (Real.norm_of_nonneg (add_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))).symm
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hF_inMeas.exists_seq_tendsto_ae
  -- Gather all slice-wise a.e. properties of `p₁`, `P₁`, and the subsequence `φ`.
  have hp₁_slice := slice_meas_and_rpow_98_of_memLp (Lp.memLp p₁_Lp)
  have hP₁_slice := slice_meas_and_rpow_98_of_memLp (Lp.memLp P₁_Lp)
  have hdiff_p_slice : ∀ᵐ t ∂νI, ∀ k : ℕ,
      Integrable (fun x ↦ |p_m (φ k) (x, t) - p₁ (x, t)| ^ (9 / 8 : ℝ)) μB :=
    ae_all_iff.mpr fun k ↦
      (slice_meas_and_rpow_98_of_memLp
        ((hpm_mem (φ k)).sub (Lp.memLp p₁_Lp))).mono fun _ h ↦ h.2
  have hdiff_P_slice : ∀ᵐ t ∂νI, ∀ k : ℕ,
      Integrable (fun x ↦ ‖P_m (φ k) (x, t) - P₁ (x, t)‖ ^ (9 / 8 : ℝ)) μB :=
    ae_all_iff.mpr fun k ↦
      (slice_meas_and_rpow_98_of_memLp
        ((hPm_mem (φ k)).sub (Lp.memLp P₁_Lp))).mono fun _ h ↦ h.2
  refine ⟨p₁, P₁, hprod ▸ Lp.aestronglyMeasurable p₁_Lp,
    hprod ▸ Lp.aestronglyMeasurable P₁_Lp, ?_⟩
  refine (hgood_t.and (hd_ae_lim.and (hp₁_slice.and (hP₁_slice.and
    (hφ_ae.and (hdiff_p_slice.and hdiff_P_slice)))))).mono fun t
      ⟨⟨hgm, hbi, hg98, hg1, hgle⟩, hdt_lim, ⟨hp₁m, hp₁i⟩, ⟨hP₁m, hP₁i⟩,
        hFt_lim, hdp_i, hdP_i⟩ ↦ ?_
  have hF_p_lim :
      Tendsto (fun k ↦ ∫ x in B₂, |p_m (φ k) (x, t) - p₁ (x, t)| ^ (9 / 8 : ℝ))
        atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun k ↦ le_add_of_nonneg_right
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) hFt_lim
  have hF_P_lim :
      Tendsto (fun k ↦ ∫ x in B₂, ‖P_m (φ k) (x, t) - P₁ (x, t)‖ ^ (9 / 8 : ℝ))
        atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun k ↦ le_add_of_nonneg_left
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) hFt_lim
  have hpm_cd (k : ℕ) : ContDiff ℝ 1 (fun x ↦ p_m (φ k) (x, t)) := by
    have hk := hf_props (φ k) t hg1; rw [hk.2.2.2.1]; exact contDiff_divNewtonian hk.1 hk.2.1
  have hPm_cont (k : ℕ) : Continuous (fun x ↦ P_m (φ k) (x, t)) := by
    have hk := hf_props (φ k) t hg1
    rw [hk.2.2.2.2.1]; exact continuous_gradDivNewtonian hk.1 hk.2.1
  have hp₁_mem_t : MemLp (fun x ↦ p₁ (x, t)) (ENNReal.ofReal (9 / 8)) μB := by
    refine (integrable_norm_rpow_iff hp₁m hp0 hp_top).mp ?_
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8)] using hp₁i
  have hP₁_mem_t : MemLp (fun x ↦ P₁ (x, t)) (ENNReal.ofReal (9 / 8)) μB := by
    refine (integrable_norm_rpow_iff hP₁m hp0 hp_top).mp ?_
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8)] using hP₁i
  have hg_mem_t : MemLp (fun x ↦ g (x, t)) (ENNReal.ofReal (9 / 8)) volume := by
    refine (integrable_norm_rpow_iff hgm hp0 hp_top).mp ?_
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8)] using hg98
  have hp₁_bd : (∫ x in B₂, |p₁ (x, t)| ^ (9 / 8 : ℝ)) ≤
      C₁ * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) := by
    have h1 := integral_rpow_98_limit_le hCp_nn
      (fun k ↦ (hpm_cd k).continuous.aestronglyMeasurable) hp₁_mem_t hg_mem_t hdp_i
      (fun k ↦ (heLp_single_p (φ k) hg1).trans
        (mul_le_mul_of_nonneg_left (hfm_young (φ k) hgm hg1) zero_le)) hF_p_lim
    calc ∫ x in B₂, |p₁ (x, t)| ^ (9 / 8 : ℝ)
        ≤ C_p ^ (9 / 8 : ℝ) * ∫ x, ‖g (x, t)‖ ^ (9 / 8 : ℝ) := h1
      _ ≤ C_p ^ (9 / 8 : ℝ) * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hgle (Real.rpow_nonneg hCp_nn _)
      _ ≤ C₁ * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [C₁]
                linarith [le_max_left (C_p ^ (9 / 8 : ℝ)) (C_P ^ (9 / 8 : ℝ))])
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hP₁_bd : (∫ x in B₂, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) ≤
      C₁ * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) := by
    have h1 := integral_rpow_98_limit_le hCP_nn
      (fun k ↦ (hPm_cont k).aestronglyMeasurable) hP₁_mem_t hg_mem_t hdP_i
      (fun k ↦ (heLp_single_P (φ k) hg1).trans
        (mul_le_mul_of_nonneg_left (hfm_young (φ k) hgm hg1) zero_le)) hF_P_lim
    calc ∫ x in B₂, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)
        ≤ C_P ^ (9 / 8 : ℝ) * ∫ x, ‖g (x, t)‖ ^ (9 / 8 : ℝ) := h1
      _ ≤ C_P ^ (9 / 8 : ℝ) * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hgle (Real.rpow_nonneg hCP_nn _)
      _ ≤ C₁ * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [C₁]
                linarith [le_max_right (C_p ^ (9 / 8 : ℝ)) (C_P ^ (9 / 8 : ℝ))])
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hp_L1 :
      Tendsto (fun k ↦ ∫ x in B₂, |p_m (φ k) (x, t) - p₁ (x, t)|) atTop (𝓝 0) :=
    tendsto_integral_norm_zero_of_rpow_98
      (fun k ↦ (hpm_cd k).continuous.aestronglyMeasurable.sub hp₁m) hdp_i hF_p_lim
  have hP_L1 :
      Tendsto (fun k ↦ ∫ x in B₂, ‖P_m (φ k) (x, t) - P₁ (x, t)‖) atTop (𝓝 0) :=
    tendsto_integral_norm_zero_of_rpow_98
      (fun k ↦ (hPm_cont k).aestronglyMeasurable.sub hP₁m) hdP_i hF_P_lim
  have hf_L1 :
      Tendsto (fun k ↦ ∫ x in B₂, ‖f_m (φ k) (x, t) - g (x, t)‖) atTop (𝓝 0) := by
    have hfi (k : ℕ) :
        Integrable (fun x ↦ ‖f_m (φ k) (x, t) - g (x, t)‖ ^ (9 / 8 : ℝ)) volume :=
      (integral_rpow_le_of_eLpNorm_le (by norm_num : (0 : ℝ) ≤ 2)
        ((hf_props (φ k) t hg1).1.continuous.aestronglyMeasurable.sub hgm) hgm hg98
        (hfm_sub_eLp (φ k) hgm hg1)).1
    have hf98 :
        Tendsto (fun k ↦ ∫ x in B₂, ‖f_m (φ k) (x, t) - g (x, t)‖ ^ (9 / 8 : ℝ))
          atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (fun k ↦ setIntegral_le_integral (hfi k)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
        (hdt_lim.comp hφ_mono.tendsto_atTop)
    exact tendsto_integral_norm_zero_of_rpow_98
      (fun k ↦ ((hf_props (φ k) t hg1).1.continuous.aestronglyMeasurable.sub hgm).mono_measure
        Measure.restrict_le_self)
      (fun k ↦ (hfi k).integrableOn) hf98
  have hp₁_L1 : IntegrableOn (fun x ↦ p₁ (x, t)) B₂ volume :=
    (hp₁_mem_t.mono_exponent hp1).integrable le_rfl
  have hP₁_L1 : IntegrableOn (fun x ↦ P₁ (x, t)) B₂ volume :=
    (hP₁_mem_t.mono_exponent hp1).integrable le_rfl
  have hweak_grad : ∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ B₂ →
        ∫ x in B₂, p₁ (x, t) • ∇ θ x = -∫ x in B₂, θ x • P₁ (x, t) :=
    fun θ hθ hθ_cs hθ_sub ↦
      slice_weak_grad_of_approx hpm_cd hPm_cont
        (fun k x i ↦ (hf_props (φ k) t hg1).2.2.2.2.2 x i)
        hp₁m hP₁m hp₁_L1 hP₁_L1 hp_L1 hP_L1 hθ hθ_cs hθ_sub
  have hpoisson : ∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ unitBall (7 * a / 4) →
        ∫ x in unitBall (7 * a / 4), p₁ (x, t) * Δ θ x =
          ∫ x in unitBall (7 * a / 4), ⟪b (x, t), ∇ θ x⟫ :=
    fun θ hθ hθ_cs hθ_sub ↦
      slice_poisson_of_approx ha
        (fun k ↦ (hf_props (φ k) t hg1).1) (fun k ↦ (hf_props (φ k) t hg1).2.1)
        (fun k ↦ (hf_props (φ k) t hg1).2.2.2.1) hpm_cd hp₁m hp₁_L1 hgm hg1
        (fun x hx ↦ by
          have hφ1 : φ_cut x = 1 := φ_cut.one_of_mem_closedBall (ball_subset_closedBall hx)
          rw [hg_mem x t (ball_subset_ball (by linarith) hx), hφ1, one_smul])
        hp_L1 hf_L1 hθ hθ_cs hθ_sub
  exact ⟨hp₁i, hP₁i, hp₁_bd, hP₁_bd, hweak_grad, hpoisson⟩

end IncompressibleNavierStokes

end
