/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.BarrierGeometry
public import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.DoleansDade

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildMoments
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildUniqueness
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardSubexp
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Spatially Mollified Brownian Feynman–Kac Formula and Mild Equation

Develops the spatially mollified Brownian Feynman–Kac representation
$$u_\varepsilon(t, x) = \mathbb{E}_B\bigl[z_0(x + \sqrt{\alpha}\, B_t)\,
  \mathcal{E}_\lambda(\psi_{\alpha, \varepsilon, t, x, B})\bigr]$$
in $L^2(\mu)$, establishes its joint continuity, nonnegativity, and $L^2(\mu)$ norm bound, and
proves its spatially mollified mild Duhamel equation via the Hilbert-space Doléans–Dade
identity and the Brownian weak Markov property.

## Main declarations

* `ProbabilityTheory.SheCore.fkSpaceTimeKernel`,
  `ProbabilityTheory.SheCore.fkSpaceTimeKernel_def`,
  `ProbabilityTheory.SheCore.fkSpaceTimeKernel_of_mem`,
  `ProbabilityTheory.SheCore.fkSpaceTimeKernel_of_not_mem`,
  `ProbabilityTheory.SheCore.measurable_fkSpaceTimeKernel`,
  `ProbabilityTheory.SheCore.memLp_fkSpaceTimeKernel`,
  `ProbabilityTheory.SheCore.norm_sq_fkSpaceTimeKernelLp`,
  `ProbabilityTheory.SheCore.fkSpaceTimeKernel_slab_integral_le`,
  `ProbabilityTheory.SheCore.continuousOn_fkSpaceTimeKernelLp`,
  `ProbabilityTheory.SheCore.continuous_fkSpaceTimeKernelLp`.
* `ProbabilityTheory.SheCore.mollifiedFeynmanKacLp`,
  `ProbabilityTheory.SheCore.mollifiedFeynmanKacLp_def`,
  `ProbabilityTheory.SheCore.mollifiedFeynmanKacLp_of_pos`,
  `ProbabilityTheory.SheCore.continuousOn_mollifiedFeynmanKacLp`,
  `ProbabilityTheory.SheCore.mollifiedFeynmanKacLp_nonneg_ae`,
  `ProbabilityTheory.SheCore.norm_mollifiedFeynmanKacLp_le`.
* `ProbabilityTheory.SheCore.mollifiedFeynmanKacLp_sub_caloric_eq`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory.SheCore

section PrivateHelpers

private lemma norm_sq_Lp {α : Type*} [MeasurableSpace α] {ν : Measure α} (u : Lp ℝ 2 ν) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂ν := by
  simpa only [Lp.toLp_coeFn] using norm_sq_toLp_eq_integral_sq (Lp.memLp u)

private lemma norm_timeSliceLp_le (s : ℝ) (ψ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) :
    ‖timeSliceLp s ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖timeSliceLp s ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [norm_sq_Lp, norm_sq_Lp]
    refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq
      ((timeSliceLp_ae_eq s ψ).mono fun _ hz ↦ ?_)
    dsimp only; rw [hz]; dsimp only; split_ifs <;> simp [sq_nonneg]
  nlinarith [norm_nonneg (timeSliceLp s ψ), norm_nonneg ψ]

private lemma integral_norm_mul_norm_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {E : Type*} [NormedAddCommGroup E] (f : Lp ℝ 2 ν) (g : Lp E 2 ν) :
    ∫ z, ‖(f : α → ℝ) z‖ * ‖(g : α → E) z‖ ∂ν ≤ ‖f‖ * ‖g‖ := by
  let u := (Lp.memLp f).norm.toLp (fun z ↦ ‖(f : α → ℝ) z‖)
  let v := (Lp.memLp g).norm.toLp (fun z ↦ ‖(g : α → E) z‖)
  have huv : ∫ z, ‖(f : α → ℝ) z‖ * ‖(g : α → E) z‖ ∂ν = ⟪u, v⟫ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with z h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have hu : ‖u‖ = ‖f‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  have hv : ‖v‖ = ‖g‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.memLp g).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  exact huv ▸ hu ▸ hv ▸ real_inner_le_norm u v

private lemma nonneg_ae_of_forall_inner_indicatorConstLp_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (u : Lp ℝ 2 μ)
    (h : ∀ (B : Set Ω) (hB : MeasurableSet B),
      0 ≤ ⟪u, indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ)⟫) :
    0 ≤ᵐ[μ] (u : Ω → ℝ) := by
  let B : Set Ω := {ω | (u : Ω → ℝ) ω < 0}
  have hB : MeasurableSet B :=
    measurableSet_lt (Lp.stronglyMeasurable u).measurable measurable_const
  have hle0 : ∫ ω in B, -(u : Ω → ℝ) ω ∂μ ≤ 0 := by
    have hi := h B hB; rw [real_inner_comm, L2.inner_indicatorConstLp_one] at hi
    rw [integral_neg]; linarith
  have hnn : 0 ≤ᵐ[μ.restrict B] fun ω ↦ -(u : Ω → ℝ) ω :=
    (ae_restrict_mem hB).mono fun _ hω ↦ neg_nonneg.mpr (le_of_lt hω)
  have heq0 := (integral_eq_zero_iff_of_nonneg_ae hnn
    ((Lp.memLp u).integrable one_le_two).neg.integrableOn).mp
    (le_antisymm hle0 (integral_nonneg_of_ae hnn))
  have hfalse : ∀ᵐ ω ∂(μ.restrict B), False := by
    filter_upwards [ae_restrict_mem hB, heq0] with ω hlt heq
    linarith [show (u : Ω → ℝ) ω < 0 from hlt, neg_eq_zero.mp heq]
  rw [ae_iff] at hfalse; rw [Filter.EventuallyLE, ae_iff]
  convert (by simpa [Measure.restrict_apply_univ] using hfalse : μ B = 0) using 2
  ext ω; simp [B]

private lemma norm_integral_sq_le_mul_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : ℝ → ℝ} {v : ℝ → E} (hw_nn : ∀ y, 0 ≤ w y) (hw_int : Integrable w)
    (hv_asm : AEStronglyMeasurable v) (hwv_int : Integrable (fun y ↦ w y * ‖v y‖ ^ 2)) :
    ‖∫ y, w y • v y‖ ^ 2 ≤ (∫ y, w y) * ∫ y, w y * ‖v y‖ ^ 2 := by
  have hint_wn : Integrable (fun y ↦ w y * ‖v y‖) :=
    (hw_int.add hwv_int).mono' (hw_int.aestronglyMeasurable.mul hv_asm.norm) (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn y) (norm_nonneg _)), Pi.add_apply]
      nlinarith [hw_nn y, sq_nonneg (‖v y‖ - 1)])
  have hnorm_le : ‖∫ y, w y • v y‖ ≤ ∫ y, w y * ‖v y‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (hw_nn y)]))
  rcases eq_or_lt_of_le (integral_nonneg hw_nn : 0 ≤ ∫ y, w y) with hA0 | hApos
  · have h0 : ∫ y, w y • v y = 0 := (integral_congr_ae
      (((integral_eq_zero_iff_of_nonneg hw_nn hw_int).mp hA0.symm).mono fun y hy ↦ by
        rw [hy, Pi.zero_apply, zero_smul])).trans (integral_zero _ _)
    rw [h0, norm_zero, zero_pow two_ne_zero, ← hA0, zero_mul]
  · set A : ℝ := ∫ y, w y; set B : ℝ := ∫ y, w y * ‖v y‖; set C : ℝ := ∫ y, w y * ‖v y‖ ^ 2
    set c : ℝ := B / A
    have hq : 0 ≤ ∫ y, (w y * c ^ 2 - 2 * c * (w y * ‖v y‖) + w y * ‖v y‖ ^ 2) :=
      integral_nonneg fun y ↦ (mul_nonneg (hw_nn y) (sq_nonneg (c - ‖v y‖))).trans_eq (by ring)
    have h12 : Integrable (fun y ↦ w y * c ^ 2 - 2 * c * (w y * ‖v y‖)) :=
      (hw_int.mul_const (c ^ 2)).sub (hint_wn.const_mul (2 * c))
    rw [integral_add h12 hwv_int, integral_sub (hw_int.mul_const _) (hint_wn.const_mul _),
      MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul] at hq
    have hdiv : 0 ≤ (A * C - B ^ 2) / A := by
      have heq : (A * C - B ^ 2) / A = A * c ^ 2 - 2 * c * B + C := by
        dsimp only [c]; field_simp [hApos.ne']; ring
      exact heq ▸ hq
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
      (by nlinarith [(div_nonneg_iff.mp hdiv).resolve_right (fun h ↦ by linarith [h.2])])

private lemma continuous_gluedWienerProcess_prod :
    Continuous (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ gluedWienerProcess p.1 p.2) := by
  have hIcc : ∀ K : ℕ, ContinuousOn (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
      gluedWienerProcess p.1 p.2) (Icc (0 : ℝ≥0) (K : ℝ≥0) ×ˢ univ) := by
    intro K; induction K with
    | zero =>
      refine (continuous_const (y := (0 : ℝ))).continuousOn.congr fun p hp ↦ ?_
      have hp0 : p.1 = 0 := le_antisymm (by simpa using hp.1.2) zero_le
      rw [hp0, gluedWienerProcess_zero]
    | succ K ih =>
      rw [Nat.cast_add_one, ← Set.Icc_union_Icc_eq_Icc (zero_le : (0 : ℝ≥0) ≤ K) le_self_add,
        Set.union_prod]
      refine ih.union_of_isClosed ((by fun_prop : Continuous
          (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ (∑ k ∈ Finset.range K, (p.2 k 1 - p.2 k 0)) +
            (p.2 K (Set.projIcc 0 1 zero_le_one ((p.1 : ℝ) - (K : ℝ))) -
              p.2 K 0))).continuousOn.congr fun p hp ↦ ?_)
        (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
      rw [gluedWienerProcess_eq_on_Icc K hp.1 p.2]
      refine congrArg _ (congrArg (· - p.2 K 0) (congrArg (p.2 K) (Subtype.ext ?_)))
      have ht1 : 0 ≤ (p.1 : ℝ) - (K : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hp.1.1)
      have ht2 : (p.1 : ℝ) - (K : ℝ) ≤ 1 := sub_le_iff_le_add'.mpr (by exact_mod_cast hp.1.2)
      simp [Set.coe_projIcc, ht1, ht2]
  rw [continuous_iff_continuousAt]; intro p
  have hpK : p.1 < ((⌊(p.1 : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe]; simpa [Nat.cast_add_one] using Nat.lt_floor_add_one (p.1 : ℝ)
  exact (hIcc _).continuousAt (Filter.mem_of_superset
    ((isOpen_Iio.preimage continuous_fst).mem_nhds hpK) fun _ hq ↦ ⟨⟨zero_le, hq.le⟩, mem_univ _⟩)

private noncomputable def rescaledWienerPath {Ω : Type*} (R : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous (B · ω)) (ω : Ω) : C(unitInterval, ℝ) :=
  ⟨fun u : unitInterval ↦ B (R * (u : ℝ).toNNReal) ω,
    (hcont ω).comp (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val))⟩

private lemma continuous_rescaledWienerPath_gluedWienerProcess (R : ℝ≥0) :
    Continuous (rescaledWienerPath R gluedWienerProcess continuous_gluedWienerProcess) :=
  (ContinuousMap.curry ⟨fun q : (ℕ → C(unitInterval, ℝ)) × unitInterval ↦
    gluedWienerProcess (R * (q.2 : ℝ).toNNReal) q.1,
    continuous_gluedWienerProcess_prod.comp ((continuous_const.mul
      (continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      continuous_fst)⟩).continuous.congr fun _ ↦ rfl

private lemma rescaledWienerPath_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    {R : ℝ≥0} (hR : 0 < R) :
    P.map (rescaledWienerPath R B hcont) =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ Real.sqrt (R : ℝ) • γ) := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Real.sqrt (R : ℝ))⁻¹ * B (R * t) ω
  have hWc : ∀ ω, Continuous (W · ω) := fun ω ↦
    continuous_const.mul ((hcont ω).comp (continuous_const.mul continuous_id))
  have hWl := hasLaw_unitIntervalRestrict_stdWienerMeasure (hB.smul hR.ne') hWc
  have hcomp : (fun γ : C(unitInterval, ℝ) ↦ Real.sqrt (R : ℝ) • γ) ∘
      unitIntervalRestrict W hWc = rescaledWienerPath R B hcont := by
    ext ω u; simp only [Function.comp_apply, ContinuousMap.smul_apply, smul_eq_mul,
      unitIntervalRestrict_apply, W, rescaledWienerPath, ContinuousMap.coe_mk]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hR)).ne', one_mul,
      show (⟨u.1, u.2.1⟩ : ℝ≥0) = (u : ℝ).toNNReal from
        Subtype.ext (Real.coe_toNNReal _ u.2.1).symm]
  rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable
    (continuous_const_smul (Real.sqrt (R : ℝ))).measurable.aemeasurable hWl.aemeasurable,
    hWl.map_eq]

private lemma map_rescaledWienerPath_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
    (hB : IsPreBrownianReal B P) (hB' : IsPreBrownianReal B' P')
    (hcont : ∀ ω, Continuous (B · ω)) (hcont' : ∀ ω', Continuous (B' · ω'))
    {R : ℝ≥0} (hR : 0 < R) :
    P.map (rescaledWienerPath R B hcont) = P'.map (rescaledWienerPath R B' hcont') := by
  rw [rescaledWienerPath_map_eq hB hcont hR, rescaledWienerPath_map_eq hB' hcont' hR]

private lemma integral_gluedWienerProcess_eq_caloricFlow {α : ℝ} (hα : 0 < α) {t : ℝ}
    (ht : 0 ≤ t) (x : ℝ) {f : ℝ → ℝ} (hf_cont : Continuous f) :
    ∫ β, f (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) ∂stdWienerInfinitePi =
      caloricFlow α f t x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.toNNReal_zero, gluedWienerProcess_zero]
  · rw [caloricFlow_of_pos ht_pos, lineHeatPropagator_def]
    have hlaw := isPreBrownianReal_gluedWienerProcess.hasLaw_eval t.toNNReal
    have hmap : ∫ β, f (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β)
          ∂stdWienerInfinitePi = ∫ w, f (x + Real.sqrt α * w) ∂(gaussianReal 0 t.toNNReal) := by
      rw [← hlaw.map_eq]
      exact (integral_map hlaw.aemeasurable (hf_cont.comp (continuous_const.add
        (continuous_const.mul continuous_id))).aestronglyMeasurable).symm
    have hsq : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    rw [hmap, integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr ht_pos).ne']
    simp_rw [smul_eq_mul]
    have hcov1 : ∫ w : ℝ, gaussianPDFReal 0 t.toNNReal w * f (x + Real.sqrt α * w) =
        (Real.sqrt α)⁻¹ *
          ∫ u : ℝ, gaussianPDFReal 0 t.toNNReal (u / Real.sqrt α) * f (x + u) := by
      have h := Measure.integral_comp_mul_left (fun u : ℝ ↦
        gaussianPDFReal 0 t.toNNReal (u / Real.sqrt α) * f (x + u)) (Real.sqrt α)
      rw [abs_of_pos (inv_pos.mpr hsq), smul_eq_mul] at h
      exact (integral_congr_ae (.of_forall fun _ ↦ by
        simp [mul_div_cancel_left₀ _ hsq.ne'])).trans h
    have hcov2 : ∫ u : ℝ, gaussianPDFReal 0 t.toNNReal (u / Real.sqrt α) * f (x + u) =
        ∫ y : ℝ, gaussianPDFReal 0 t.toNNReal ((y - x) / Real.sqrt α) * f y := by
      rw [← integral_add_left_eq_self
        (fun y : ℝ ↦ gaussianPDFReal 0 t.toNNReal ((y - x) / Real.sqrt α) * f y) x]
      congr 1 with u; simp [add_comm x u]
    rw [hcov1, hcov2, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    rw [gaussianPDFReal_def, Real.coe_toNNReal t ht, lineHeatKernel_of_pos hα ht_pos]; dsimp only
    rw [sub_zero]
    have hpre : (Real.sqrt α)⁻¹ * (Real.sqrt (2 * Real.pi * t))⁻¹ =
        (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) := by
      rw [← mul_inv, ← Real.sqrt_mul hα.le, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
        one_div, show α * (2 * Real.pi * t) = 2 * Real.pi * α * t by ring]
    have hexp : -(((y - x) / Real.sqrt α) ^ 2) / (2 * t) = -((x - y) ^ 2) / (2 * α * t) := by
      rw [div_pow, Real.sq_sqrt hα.le, neg_div, div_div]; ring
    rw [hexp, ← mul_assoc, ← mul_assoc, hpre]

/-- Inhomogeneous Abel–Volterra Grönwall bound: if $f(t) \le M$ and
$f(t) \le E + C_0 \int_0^t (t - s)^{-1/2} f(s)\,ds$ on $(0, T]$, then $f(t)$ is bounded by
$E$ times the convergent Mittag-Leffler series
$\sum_k (C_0\sqrt{\pi}\sqrt{T})^k / \Gamma(1+k/2)$. -/
theorem volterra_inhomog_le {T C₀ E M : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hE : 0 ≤ E)
    {f : ℝ → ℝ} (hf_le : ∀ t ∈ Ioc 0 T, f t ≤ M)
    (hf_int : ∀ t ∈ Ioc 0 T, IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * f s) (Ioc 0 t))
    (hvol : ∀ t ∈ Ioc 0 T, f t ≤ E + C₀ * ∫ s in Ioc 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * f s) :
    ∀ t ∈ Ioc 0 T, f t ≤ E * ∑' k : ℕ,
      (C₀ * Real.sqrt Real.pi * Real.sqrt T) ^ k / Real.Gamma (1 + (k : ℝ) / 2) := by
  let term : ℕ → ℝ → ℝ := fun k t ↦
    (C₀ * Real.sqrt Real.pi) ^ k * t ^ ((k : ℝ) / 2) / Real.Gamma (1 + (k : ℝ) / 2)
  have hiter : ∀ (k : ℕ), ∀ t ∈ Ioc 0 T,
      f t ≤ E * (∑ j ∈ Finset.range k, term j t) + M * term k t := by
    intro k; induction k with
    | zero => intro t ht; simpa [term, Real.Gamma_one] using hf_le t ht
    | succ k ih =>
      intro t ht
      have hsp : ∀ j : ℕ, (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * term j s) = fun s ↦
          ((C₀ * Real.sqrt Real.pi) ^ j / Real.Gamma (1 + (j : ℝ) / 2)) *
            ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (((j : ℝ) / 2 + 1 / 2) - 1 / 2)) := fun j ↦ by
        ext s; simp only [term, add_sub_cancel_right]; ring
      have hint_j : ∀ j : ℕ,
          IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * term j s) (Ioc 0 t) := fun j ↦
        hsp j ▸ (integrableOn_beta_volterra ht.1
          (by linarith [show (0 : ℝ) ≤ (j : ℝ) / 2 by positivity])).const_mul _
      have hev_j : ∀ j : ℕ, C₀ * ∫ s in Ioc 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * term j s =
          term (j + 1) t := fun j ↦ by
        have hGne : Real.Gamma (1 + (j : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        rw [hsp j]; simp_rw [add_sub_cancel_right]
        rw [integral_const_mul, integral_Ioc_rpow_half_sub ht.1
          (by linarith [show (0 : ℝ) ≤ (j : ℝ) / 2 by positivity]), Real.Gamma_one_half_eq]
        simp only [term, pow_succ, show (j : ℝ) / 2 + 1 = 1 + (j : ℝ) / 2 by ring,
          show (j : ℝ) / 2 + 3 / 2 = 1 + ((j + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
          show (j : ℝ) / 2 + 1 / 2 = ((j + 1 : ℕ) : ℝ) / 2 by push_cast; ring]
        field_simp [hGne]
      let g : ℝ → ℝ := fun s ↦ E * (∑ j ∈ Finset.range k, term j s) + M * term k s
      have heq_g : (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * g s) = fun s ↦
          (∑ j ∈ Finset.range k, E * ((t - s) ^ (-(1 / 2 : ℝ)) * term j s)) +
            M * ((t - s) ^ (-(1 / 2 : ℝ)) * term k s) := by
        ext s; dsimp only [g]; rw [mul_add, ← mul_assoc, Finset.mul_sum]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
      have hmono := setIntegral_mono_on (hf_int t ht) (by rw [heq_g]; exact
        (integrable_finsetSum _ fun j _ ↦ (hint_j j).const_mul E).add ((hint_j k).const_mul M))
        measurableSet_Ioc fun s hs ↦ mul_le_mul_of_nonneg_left (ih s ⟨hs.1, hs.2.trans ht.2⟩)
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
      have hg_eval : C₀ * ∫ s in Ioc 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * g s =
          E * (∑ j ∈ Finset.range k, term (j + 1) t) + M * term (k + 1) t := by
        rw [heq_g, integral_add (integrable_finsetSum _ fun j _ ↦ (hint_j j).const_mul E)
            ((hint_j k).const_mul M), integral_finsetSum _ fun j _ ↦ (hint_j j).const_mul E,
          integral_const_mul, mul_add, Finset.mul_sum, ← mul_assoc, mul_comm C₀ M, mul_assoc M,
          hev_j k, Finset.mul_sum]
        exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by
          rw [integral_const_mul, ← mul_assoc, mul_comm C₀ E, mul_assoc E, hev_j j])
      have hshift : E + E * (∑ j ∈ Finset.range k, term (j + 1) t) =
          E * (∑ j ∈ Finset.range (k + 1), term j t) := by
        rw [Finset.sum_range_succ', show term 0 t = 1 by simp [term, Real.Gamma_one]]; ring
      linarith [hvol t ht, mul_le_mul_of_nonneg_left hmono hC₀, hg_eval, hshift]
  intro t ht
  have hterm_le : ∀ k : ℕ, term k t ≤
      (C₀ * Real.sqrt Real.pi * Real.sqrt T) ^ k / Real.Gamma (1 + (k : ℝ) / 2) := fun k ↦ by
    have ht_pow : t ^ ((k : ℝ) / 2) ≤ (Real.sqrt T) ^ k :=
      (Real.rpow_le_rpow ht.1.le ht.2 (by positivity)).trans_eq (by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT]; congr 1; ring)
    dsimp only [term]; rw [mul_pow (C₀ * Real.sqrt Real.pi) (Real.sqrt T) k]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_pow (by positivity))
      (Real.Gamma_pos_of_pos (by positivity)).le
  have hM_tend : Tendsto (fun k : ℕ ↦ M * term k t) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun k : ℕ ↦ |M| * ((C₀ * Real.sqrt Real.pi * Real.sqrt T) ^ k /
        Real.Gamma (1 + (k : ℝ) / 2)))
      (fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg
          (pow_nonneg (by positivity) k) (Real.rpow_nonneg ht.1.le _))
          (Real.Gamma_pos_of_pos (by positivity)).le)]
        exact mul_le_mul_of_nonneg_left (hterm_le k) (abs_nonneg M))
      (by simpa only [mul_zero] using (tendsto_pow_div_gamma_one_add_half_zero
        (C₀ * Real.sqrt Real.pi * Real.sqrt T) (by positivity)).const_mul |M|))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hM_tend) fun k ↦ by
      have hsum_le : E * (∑ j ∈ Finset.range k, term j t) ≤
          E * ∑' j : ℕ, (C₀ * Real.sqrt Real.pi * Real.sqrt T) ^ j /
            Real.Gamma (1 + (j : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ hterm_le j).trans
          ((summable_pow_div_gamma_one_add_half _ (by positivity)).sum_le_tsum
            (Finset.range k) fun _ _ ↦ by positivity)) hE
      linarith [hiter k t ht, hsum_le]

/-- Tensor-product Hilbert norm identity: if $W \in L^2(\nu \otimes \mu)$ has inner product
$\langle W, \varphi \otimes \xi \rangle = \int \varphi(z) \langle F(z), \xi \rangle \, d\nu(z)$
for all $\varphi \in L^2(\nu)$ and $\xi \in L^2(\mu)$, then
$\|W\|^2 = \int \|F(z)\|^2 \, d\nu(z)$. -/
theorem hilbert_tensor_norm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (F : ℝ × ℝ → Lp ℝ 2 μ) (hF : MemLp F 2 posHalfLineSpaceTimeMeasure)
    (hinner : ∀ (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ),
      ⟪W, spaceTimeTensorLp φ ξ⟫ =
        ∫ z, (φ : ℝ × ℝ → ℝ) z * ⟪F z, ξ⟫ ∂posHalfLineSpaceTimeMeasure) :
    ‖W‖ ^ 2 = ∫ z, ‖F z‖ ^ 2 ∂posHalfLineSpaceTimeMeasure := by
  classical
  let ν := posHalfLineSpaceTimeMeasure; let F_lp := hF.toLp F
  let tS := Lp.simpleFunc.toSimpleFunc (E := Lp ℝ 2 μ) (p := 2) (μ := ν)
  let mS := Lp.simpleFunc.memLp (E := Lp ℝ 2 μ) (p := 2) (μ := ν)
  have hF_norm : ‖F_lp‖ ^ 2 = ∫ z, ‖F z‖ ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq F_lp, L2.inner_def]
    exact integral_congr_ae (hF.coeFn_toLp.mono fun _ hz ↦ by
      dsimp only; rw [hz, real_inner_self_eq_norm_sq])
  let indPre : ∀ (sf : SimpleFunc (ℝ × ℝ) (Lp ℝ 2 μ)) (hsf : MemLp sf 2 ν)
      (ξ : sf.range.erase 0), Lp ℝ 2 ν := fun sf hsf ξ ↦
    indicatorConstLp 2 (sf.measurableSet_fiber ξ.1) (SimpleFunc.measure_preimage_lt_top_of_memLp
      (by norm_num) (by norm_num) sf hsf ξ.1 (Finset.mem_erase.mp ξ.2).1).ne (1 : ℝ)
  let tOfS : ∀ (sf : SimpleFunc (ℝ × ℝ) (Lp ℝ 2 μ)), MemLp sf 2 ν → Lp ℝ 2 (ν.prod μ) :=
    fun sf hsf ↦ ∑ ξ ∈ (sf.range.erase 0).attach, spaceTimeTensorLp (indPre sf hsf ξ) ξ.1
  have hdisj : ∀ (sf : SimpleFunc (ℝ × ℝ) (Lp ℝ 2 μ)) (ξ₁ ξ₂ : Lp ℝ 2 μ), ξ₁ ≠ ξ₂ →
      Disjoint (sf ⁻¹' {ξ₁}) (sf ⁻¹' {ξ₂}) := fun _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hcompl0 : ∀ (sf : SimpleFunc (ℝ × ℝ) (Lp ℝ 2 μ)) {z : ℝ × ℝ},
      z ∉ ⋃ ξ ∈ sf.range.erase 0, sf ⁻¹' {ξ} → sf z = 0 := fun sf z hz ↦ by
    by_contra hne
    exact hz (Set.mem_iUnion₂.mpr ⟨sf z, Finset.mem_erase.mpr ⟨hne, sf.mem_range_self z⟩, rfl⟩)
  have htos_inner : ∀ (sf : SimpleFunc (ℝ × ℝ) (Lp ℝ 2 μ)) (hsf : MemLp sf 2 ν)
      (φ : Lp ℝ 2 ν) (η : Lp ℝ 2 μ),
      ⟪tOfS sf hsf, spaceTimeTensorLp φ η⟫ = ∫ z, (φ : ℝ × ℝ → ℝ) z * ⟪sf z, η⟫ ∂ν := by
    intro sf hsf φ η; dsimp only [tOfS]; rw [sum_inner]
    have hterm : ∀ ξ ∈ (sf.range.erase 0).attach,
        ⟪spaceTimeTensorLp (indPre sf hsf ξ) ξ.1, spaceTimeTensorLp φ η⟫ =
        ∫ z in sf ⁻¹' {ξ.1}, (φ : ℝ × ℝ → ℝ) z * ⟪sf z, η⟫ ∂ν := fun ξ _ ↦ by
      rw [inner_spaceTimeTensorLp, L2.inner_indicatorConstLp_one, ← integral_mul_const]
      exact setIntegral_congr_fun (sf.measurableSet_fiber ξ.1) fun z hz ↦ by
        rw [show sf z = ξ.1 from hz]
    rw [Finset.sum_congr rfl hterm, Finset.sum_attach (sf.range.erase 0)
        (fun ξ ↦ ∫ z in sf ⁻¹' {ξ}, (φ : ℝ × ℝ → ℝ) z * ⟪sf z, η⟫ ∂ν),
      ← integral_biUnion_finset (f := fun z ↦ (φ : ℝ × ℝ → ℝ) z * ⟪sf z, η⟫)
        (sf.range.erase 0) (fun ξ _ ↦ sf.measurableSet_fiber ξ) (fun ξ₁ _ ξ₂ _ ↦ hdisj sf ξ₁ ξ₂)
        (fun _ _ ↦ ((Lp.memLp φ).integrable_mul (hsf.inner_const η)).integrableOn)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [hcompl0 sf hz]
  have htos_norm : ∀ (sf : SimpleFunc (ℝ × ℝ) (Lp ℝ 2 μ)) (hsf : MemLp sf 2 ν),
      ‖tOfS sf hsf‖ ^ 2 = ∫ z, ‖sf z‖ ^ 2 ∂ν := fun sf hsf ↦ by
    dsimp only [tOfS]; rw [← real_inner_self_eq_norm_sq _, sum_inner]
    have hsum : ∀ ξ ∈ (sf.range.erase 0).attach,
        ⟪spaceTimeTensorLp (indPre sf hsf ξ) ξ.1,
          ∑ ξ' ∈ (sf.range.erase 0).attach, spaceTimeTensorLp (indPre sf hsf ξ') ξ'.1⟫ =
        ∫ z in sf ⁻¹' {ξ.1}, ‖sf z‖ ^ 2 ∂ν := fun ξ hξ ↦ by
      have hfin := fun (ξ' : sf.range.erase 0) ↦ (SimpleFunc.measure_preimage_lt_top_of_memLp
        (by norm_num) (by norm_num) sf hsf ξ'.1 (Finset.mem_erase.mp ξ'.2).1).ne
      rw [inner_sum, Finset.sum_eq_single ξ]
      · rw [inner_spaceTimeTensorLp, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
          (sf.measurableSet_fiber ξ.1) (sf.measurableSet_fiber ξ.1) (hfin ξ) (hfin ξ),
          inter_self, real_inner_self_eq_norm_sq, ← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_congr_fun (sf.measurableSet_fiber ξ.1) fun z hz ↦ by
          rw [show sf z = ξ.1 from hz]
      · intro ξ' _ hne
        rw [inner_spaceTimeTensorLp, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
          (sf.measurableSet_fiber ξ.1) (sf.measurableSet_fiber ξ'.1) (hfin ξ) (hfin ξ')]
        simp [(hdisj sf ξ.1 ξ'.1 (Subtype.coe_ne_coe.mpr hne.symm)).inter_eq]
      · exact fun h ↦ absurd hξ h
    rw [Finset.sum_congr rfl hsum, Finset.sum_attach (sf.range.erase 0)
        (fun ξ ↦ ∫ z in sf ⁻¹' {ξ}, ‖sf z‖ ^ 2 ∂ν),
      ← integral_biUnion_finset (f := fun z ↦ ‖sf z‖ ^ 2) (sf.range.erase 0)
        (fun ξ _ ↦ sf.measurableSet_fiber ξ) (fun ξ₁ _ ξ₂ _ ↦ hdisj sf ξ₁ ξ₂)
        (fun _ _ ↦ hsf.norm.integrable_sq.integrableOn)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [hcompl0 sf hz]
  have htos_sub : ∀ s₁ s₂ : Lp.simpleFunc (Lp ℝ 2 μ) 2 ν,
      tOfS (tS s₁) (mS s₁) - tOfS (tS s₂) (mS s₂) = tOfS (tS (s₁ - s₂)) (mS (s₁ - s₂)) :=
    fun s₁ s₂ ↦ ext_of_inner_spaceTimeTensorLp fun φ η ↦ by
      have hi1 : Integrable (fun z ↦ (φ : ℝ × ℝ → ℝ) z * ⟪tS s₁ z, η⟫) ν :=
        (Lp.memLp φ).integrable_mul ((mS s₁).inner_const η)
      have hi2 : Integrable (fun z ↦ (φ : ℝ × ℝ → ℝ) z * ⟪tS s₂ z, η⟫) ν :=
        (Lp.memLp φ).integrable_mul ((mS s₂).inner_const η)
      rw [inner_sub_left, htos_inner _ (mS s₁), htos_inner _ (mS s₂), htos_inner _ (mS (s₁ - s₂)),
        ← integral_sub hi1 hi2]
      exact integral_congr_ae ((Lp.simpleFunc.sub_toSimpleFunc s₁ s₂).mono fun z hz ↦ by
        dsimp only; rw [hz, Pi.sub_apply, inner_sub_left, mul_sub])
  obtain ⟨_, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp
    ((Lp.simpleFunc.denseRange (E := Lp ℝ 2 μ) (μ := ν) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).closure_eq
      ▸ mem_univ F_lp)
  choose s hs_eq using hs_mem
  have hs_tend : Tendsto (fun n ↦ (s n : Lp (Lp ℝ 2 μ) 2 ν)) atTop (𝓝 F_lp) :=
    hs_lim.congr fun n ↦ (hs_eq n).symm
  let U : ℕ → Lp ℝ 2 (ν.prod μ) := fun n ↦ tOfS (tS (s n)) (mS (s n))
  have hU_dist : ∀ n m : ℕ, ‖U n - U m‖ = ‖(s n : Lp (Lp ℝ 2 μ) 2 ν) - (s m : Lp _ 2 ν)‖ :=
    fun n m ↦ by
      have hsq : ‖U n - U m‖ ^ 2 =
          ‖(s n : Lp (Lp ℝ 2 μ) 2 ν) - (s m : Lp (Lp ℝ 2 μ) 2 ν)‖ ^ 2 := by
        dsimp only [U]; rw [htos_sub, htos_norm _ (mS (s n - s m)),
          (AddSubgroupClass.coe_sub (s n) (s m)).symm, ← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae ((Lp.simpleFunc.toSimpleFunc_eq_toFun (s n - s m)).mono fun _ hz ↦
          by dsimp only; rw [hz, real_inner_self_eq_norm_sq])
      nlinarith [norm_nonneg (U n - U m),
        norm_nonneg ((s n : Lp (Lp ℝ 2 μ) 2 ν) - (s m : Lp _ 2 ν))]
  have hU_cauchy : CauchySeq U := Metric.cauchySeq_iff.mpr fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs_tend.cauchySeq δ hδ
    exact ⟨N, fun n hn m hm ↦ by simpa [dist_eq_norm, hU_dist n m] using hN n hn m hm⟩
  obtain ⟨U_lim, hU_lim⟩ := cauchySeq_tendsto_of_complete hU_cauchy
  have hU_eq_W : W = U_lim := ext_of_inner_spaceTimeTensorLp fun φ η ↦ by
    refine (tendsto_nhds_unique ((continuous_id.inner continuous_const).continuousAt.tendsto.comp
      hU_lim) ?_).symm
    rw [hinner φ η, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa only [mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hs_tend).const_mul ‖φ‖).const_mul ‖η‖)
    dsimp only [Function.comp_apply, id_eq]; rw [show U n = tOfS (tS (s n)) (mS (s n)) from rfl,
      htos_inner _ (mS (s n))]
    have hi1 : Integrable (fun z ↦ (φ : ℝ × ℝ → ℝ) z * ⟪tS (s n) z, η⟫) ν :=
      (Lp.memLp φ).integrable_mul ((mS (s n)).inner_const η)
    have hi2 : Integrable (fun z ↦ (φ : ℝ × ℝ → ℝ) z * ⟪F z, η⟫) ν :=
      (Lp.memLp φ).integrable_mul (hF.inner_const η)
    change ‖(∫ z, (φ : ℝ × ℝ → ℝ) z * ⟪tS (s n) z, η⟫ ∂ν) -
      (∫ z, (φ : ℝ × ℝ → ℝ) z * ⟪F z, η⟫ ∂ν)‖ ≤ _
    rw [← integral_sub hi1 hi2, Real.norm_eq_abs]
    have hae : (fun z ↦ (φ : ℝ × ℝ → ℝ) z * ⟪tS (s n) z, η⟫ - (φ : ℝ × ℝ → ℝ) z * ⟪F z, η⟫) =ᵐ[ν]
        fun z ↦ (φ : ℝ × ℝ → ℝ) z * ⟪((s n : Lp (Lp ℝ 2 μ) 2 ν) - F_lp) z, η⟫ := by
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (s n), hF.coeFn_toLp,
        Lp.coeFn_sub (s n : Lp (Lp ℝ 2 μ) 2 ν) F_lp] with z hz1 hz2 hz3
      rw [hz3, Pi.sub_apply, inner_sub_left, ← hz1, ← hz2, mul_sub]
    rw [integral_congr_ae hae]
    calc |∫ z, (φ : ℝ × ℝ → ℝ) z * ⟪((s n : Lp (Lp ℝ 2 μ) 2 ν) - F_lp) z, η⟫ ∂ν|
        ≤ ∫ z, ‖η‖ * (‖(φ : ℝ × ℝ → ℝ) z‖ * ‖((s n : Lp (Lp ℝ 2 μ) 2 ν) - F_lp) z‖) ∂ν :=
          abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ ↦
            abs_nonneg _) (((Lp.memLp φ).norm.integrable_mul (Lp.memLp _).norm).const_mul _)
            (.of_forall fun z ↦ by
              dsimp only; rw [abs_mul, ← Real.norm_eq_abs]
              nlinarith [abs_real_inner_le_norm (((s n : Lp (Lp ℝ 2 μ) 2 ν) - F_lp) z) η,
                norm_nonneg (φ z)]))
      _ ≤ ‖η‖ * (‖φ‖ * ‖(s n : Lp (Lp ℝ 2 μ) 2 ν) - F_lp‖) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le _ _) (norm_nonneg η)
  have hnorm_U : ∀ n : ℕ, ‖U n‖ ^ 2 = ‖(s n : Lp (Lp ℝ 2 μ) 2 ν)‖ ^ 2 := fun n ↦ by
    dsimp only [U]; rw [htos_norm _ (mS (s n)), ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((Lp.simpleFunc.toSimpleFunc_eq_toFun (s n)).mono fun _ hz ↦ by
      dsimp only; rw [hz, real_inner_self_eq_norm_sq])
  have h1 := ((continuous_norm.pow 2).continuousAt.tendsto.comp hU_lim).congr fun n ↦ hnorm_U n
  have h2 := (continuous_norm.pow 2).continuousAt.tendsto.comp hs_tend
  dsimp only [Pi.pow_apply, Function.comp_apply] at h1 h2
  rw [hU_eq_W, tendsto_nhds_unique h1 h2, hF_norm]

private lemma continuous_mollifierKernel (ε : ℝ) : Continuous (mollifierKernel ε) := by
  by_cases hε : ε = 0
  · subst hε; exact (continuous_const (y := (0 : ℝ))).congr fun y ↦ by simp [mollifierKernel_def]
  · refine ((continuous_const (y := (2 * Real.pi * 1 * ε ^ 2) ^ (-(1 / 2 : ℝ)))).mul
      (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const (2 * 1 * ε ^ 2)))).congr
      fun y ↦ ?_
    simp [mollifierKernel_def, lineHeatKernel_of_pos zero_lt_one (sq_pos_of_ne_zero hε)]

private noncomputable def mollifierSliceKernel (ε t : ℝ) (a : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 ∧ z.1 ≤ t then mollifierKernel ε (a z.1 - z.2) else 0

private lemma measurable_mollifierSliceKernel {ε t : ℝ} {a : ℝ → ℝ} (ha : Measurable a) :
    Measurable (mollifierSliceKernel ε t a) :=
  Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
    ((continuous_mollifierKernel ε).measurable.comp ((ha.comp measurable_fst).sub measurable_snd))
    measurable_const

private lemma mollifierSliceKernel_sq_slice_integrable {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (a : ℝ → ℝ) (s : ℝ) : Integrable (fun y : ℝ ↦ mollifierSliceKernel ε t a (s, y) ^ 2) := by
  by_cases hs : 0 < s ∧ s ≤ t
  · have hcongr : (fun y : ℝ ↦ mollifierSliceKernel ε t a (s, y) ^ 2) = fun y ↦
        (4 * Real.pi * 1 * ε ^ 2) ^ (-(1 / 2 : ℝ)) * lineHeatKernel 1 (ε ^ 2 / 2) (a s - y) := by
      ext y; simp [mollifierSliceKernel, hs, mollifierKernel_def,
        lineHeatKernel_sq_eq zero_lt_one (sq_pos_of_pos hε)]
    rw [hcongr]
    exact ((integrable_lineHeatKernel zero_lt_one (half_pos (sq_pos_of_pos hε))).comp_sub_left _
      ).const_mul _
  · simp [mollifierSliceKernel, hs]

private lemma integral_mollifierSliceKernel_sq_slice {ε : ℝ} (hε : 0 < ε) (t : ℝ) (a : ℝ → ℝ)
    (s : ℝ) :
    ∫ y : ℝ, mollifierSliceKernel ε t a (s, y) ^ 2 =
      (Ioc 0 t).indicator (fun _ ↦ lineHeatKernel 1 (2 * ε ^ 2) 0) s := by
  by_cases hs : s ∈ Ioc 0 t
  · have hfn : (fun y ↦ mollifierSliceKernel ε t a (s, y) ^ 2) = fun y ↦
        mollifierKernel ε (a s - y) ^ 2 := funext fun y ↦ by simp [mollifierSliceKernel, hs.1, hs.2]
    rw [hfn, integral_mollifierKernel_sq hε, Set.indicator_of_mem hs]
  · simp [mollifierSliceKernel, show ¬ (0 < s ∧ s ≤ t) from hs]

private lemma memLp_mollifierSliceKernel {ε : ℝ} (hε : 0 < ε) (t : ℝ) {a : ℝ → ℝ}
    (ha : Measurable a) : MemLp (mollifierSliceKernel ε t a) 2 posHalfLineSpaceTimeMeasure := by
  refine (memLp_two_iff_integrable_sq
    (measurable_mollifierSliceKernel ha).aestronglyMeasurable).mpr ?_
  rw [posHalfLineSpaceTimeMeasure_def, integrable_prod_iff
    ((measurable_mollifierSliceKernel ha).pow_const 2).aestronglyMeasurable]
  refine ⟨.of_forall (mollifierSliceKernel_sq_slice_integrable hε t a), ?_⟩
  rw [show (fun s : ℝ ↦ ∫ y : ℝ, ‖mollifierSliceKernel ε t a (s, y) ^ 2‖) =
      (Ioc 0 t).indicator (fun _ ↦ lineHeatKernel 1 (2 * ε ^ 2) 0) from funext fun s ↦ by
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), integral_mollifierSliceKernel_sq_slice hε]]
  exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc |>.mono_measure
    Measure.restrict_le_self

private lemma norm_sq_mollifierSliceKernelLp {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    {a : ℝ → ℝ} (ha : Measurable a) :
    ‖(memLp_mollifierSliceKernel hε t ha).toLp (mollifierSliceKernel ε t a)‖ ^ 2 =
      t * lineHeatKernel 1 (2 * ε ^ 2) 0 := by
  have hint := (memLp_mollifierSliceKernel hε t ha).integrable_sq
  rw [posHalfLineSpaceTimeMeasure_def] at hint
  rw [norm_sq_toLp_eq_integral_sq (memLp_mollifierSliceKernel hε t ha),
    posHalfLineSpaceTimeMeasure_def, integral_prod _ hint]
  simp_rw [integral_mollifierSliceKernel_sq_slice hε t a]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self, setIntegral_const, Measure.real_def,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht, smul_eq_mul]

private lemma mollifierSliceKernel_slab_integral_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) {a : ℝ → ℝ}
    (ha : Measurable a) {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hab : a₀ ≤ b₀) :
    ∫ z in Ioc a₀ b₀ ×ˢ (univ : Set ℝ), mollifierSliceKernel ε t a z ^ 2
        ∂posHalfLineSpaceTimeMeasure ≤ (b₀ - a₀) * lineHeatKernel 1 (2 * ε ^ 2) 0 := by
  rw [← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  have hint_ind : Integrable ((Ioc a₀ b₀ ×ˢ (univ : Set ℝ)).indicator
      (fun z ↦ mollifierSliceKernel ε t a z ^ 2)) posHalfLineSpaceTimeMeasure :=
    (memLp_mollifierSliceKernel hε t ha).integrable_sq.indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)
  rw [posHalfLineSpaceTimeMeasure_def] at hint_ind ⊢; rw [integral_prod _ hint_ind]
  have hpt : ∀ s : ℝ, ∫ y : ℝ, (Ioc a₀ b₀ ×ˢ (univ : Set ℝ)).indicator
        (fun z ↦ mollifierSliceKernel ε t a z ^ 2) (s, y) ≤
      (Ioc a₀ b₀).indicator (fun _ ↦ lineHeatKernel 1 (2 * ε ^ 2) 0) s := fun s ↦ by
    by_cases hs : s ∈ Ioc a₀ b₀
    · have hfn : (fun y ↦ (Ioc a₀ b₀ ×ˢ (univ : Set ℝ)).indicator (fun z ↦
          mollifierSliceKernel ε t a z ^ 2) (s, y)) = fun y ↦
          mollifierSliceKernel ε t a (s, y) ^ 2 := funext fun y ↦ by simp [hs]
      rw [hfn, integral_mollifierSliceKernel_sq_slice hε t a s, Set.indicator_of_mem hs]
      exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ lineHeatKernel_nonneg _ _ _) s
    · have hfn : (fun y ↦ (Ioc a₀ b₀ ×ˢ (univ : Set ℝ)).indicator (fun z ↦
          mollifierSliceKernel ε t a z ^ 2) (s, y)) = fun _ ↦ 0 := funext fun y ↦ by simp [hs]
      rw [hfn, integral_zero, Set.indicator_of_notMem hs]
  refine (integral_mono hint_ind.integral_prod_left ((integrableOn_const (by simp)
    ).integrable_indicator measurableSet_Ioc |>.mono_measure Measure.restrict_le_self) hpt).trans ?_
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha₀)), setIntegral_const,
    Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma tendsto_mollifierSliceKernelLp {ε : ℝ} (hε : 0 < ε) {t : ℕ → ℝ} {t₀ : ℝ}
    (ht : Tendsto t atTop (𝓝 t₀)) {a : ℕ → ℝ → ℝ} {a₀ : ℝ → ℝ} (ha : ∀ n, Measurable (a n))
    (ha₀ : Measurable a₀)
    (ha_tend : ∀ s, 0 < s → s < t₀ → Tendsto (fun n ↦ a n s) atTop (𝓝 (a₀ s))) :
    Tendsto (fun n ↦ (memLp_mollifierSliceKernel hε (t n) (ha n)).toLp
        (mollifierSliceKernel ε (t n) (a n))) atTop
      (𝓝 ((memLp_mollifierSliceKernel hε t₀ ha₀).toLp (mollifierSliceKernel ε t₀ a₀))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 (t₀ + 1) (lt_add_one _))
  let T₀ : ℝ := t₀ + 1; let ν₀ := (volume.restrict (Ioi (0 : ℝ))).restrict (Ioc 0 T₀)
  let ψn : ℕ → ℝ × ℝ → ℝ := fun n ↦ mollifierSliceKernel ε (t (n + N₀)) (a (n + N₀))
  let ψ₀ : ℝ × ℝ → ℝ := mollifierSliceKernel ε t₀ a₀
  let g : ℕ → ℝ → ℝ := fun n s ↦ ∫ y : ℝ, (ψn n (s, y) - ψ₀ (s, y)) ^ 2
  have hint_sq : ∀ n : ℕ, Integrable (fun z ↦ (ψn n z - ψ₀ z) ^ 2) posHalfLineSpaceTimeMeasure :=
    fun n ↦ ((memLp_mollifierSliceKernel hε (t (n + N₀)) (ha (n + N₀))).sub
      (memLp_mollifierSliceKernel hε t₀ ha₀)).integrable_sq
  have heq : ∀ n : ℕ, ‖(memLp_mollifierSliceKernel hε (t (n + N₀)) (ha (n + N₀))).toLp (ψn n) -
      (memLp_mollifierSliceKernel hε t₀ ha₀).toLp ψ₀‖ ^ 2 = ∫ s, g n s ∂ν₀ := fun n ↦ by
    have hsq_eq : ∫ z, (ψn n z - ψ₀ z) ^ 2 ∂posHalfLineSpaceTimeMeasure = ∫ s, g n s ∂ν₀ := by
      have hsq := hint_sq n; rw [posHalfLineSpaceTimeMeasure_def] at hsq
      rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hsq]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_).symm
      have h0 : ∀ y : ℝ, ψn n (s, y) - ψ₀ (s, y) = 0 := fun y ↦ by
        have hn1 : ¬ (0 < s ∧ s ≤ t (n + N₀)) :=
          fun h ↦ hs ⟨h.1, h.2.trans (hN₀ _ (Nat.le_add_left _ _)).le⟩
        have hn2 : ¬ (0 < s ∧ s ≤ t₀) := fun h ↦ hs ⟨h.1, h.2.trans (by linarith)⟩
        simp [ψn, ψ₀, mollifierSliceKernel, hn1, hn2]
      simp [h0]
    rw [norm_sq_Lp, ← hsq_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((memLp_mollifierSliceKernel hε _ (ha (n + N₀))).toLp (ψn n))
        ((memLp_mollifierSliceKernel hε t₀ ha₀).toLp ψ₀),
      (memLp_mollifierSliceKernel hε _ (ha (n + N₀))).coeFn_toLp,
      (memLp_mollifierSliceKernel hε t₀ ha₀).coeFn_toLp] with z hz h1 h2
    rw [hz, Pi.sub_apply, h1, h2]
  let B₀ : ℝ := 4 * lineHeatKernel 1 (2 * ε ^ 2) 0
  have hfin : IsFiniteMeasure ν₀ := ⟨by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hbound : ∀ n : ℕ, ∀ᵐ s ∂ν₀, ‖g n s‖ ≤ B₀ := fun n ↦ .of_forall fun s ↦ by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have h1 := mollifierSliceKernel_sq_slice_integrable hε (t (n + N₀)) (a (n + N₀)) s
    have h2 := mollifierSliceKernel_sq_slice_integrable hε t₀ a₀ s
    have hasm : AEStronglyMeasurable (fun y ↦ (ψn n (s, y) - ψ₀ (s, y)) ^ 2) :=
      ((((measurable_mollifierSliceKernel (ha _)).comp
        (measurable_const.prodMk measurable_id)).sub ((measurable_mollifierSliceKernel ha₀).comp
        (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable
    have htri : g n s ≤ ∫ y : ℝ, (2 * ψn n (s, y) ^ 2 + 2 * ψ₀ (s, y) ^ 2) :=
      integral_mono (((h1.const_mul 2).add (h2.const_mul 2)).mono' hasm (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
        nlinarith [sq_nonneg (ψn n (s, y) + ψ₀ (s, y))]))
        ((h1.const_mul 2).add (h2.const_mul 2)) fun y ↦ by
          nlinarith [sq_nonneg (ψn n (s, y) + ψ₀ (s, y))]
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_mollifierSliceKernel_sq_slice hε,
      integral_mollifierSliceKernel_sq_slice hε] at htri
    have hb := fun S : Set ℝ ↦ Set.indicator_le' (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ lineHeatKernel_nonneg 1 (2 * ε ^ 2) 0) s (f := fun _ ↦ _) (s := S)
    dsimp only [B₀]; linarith [hb (Ioc 0 (t (n + N₀))), hb (Ioc 0 t₀)]
  have hae_ne : ∀ᵐ s ∂ν₀, s ∈ Ioc 0 T₀ ∧ s ≠ t₀ := by
    have hnull : ν₀ {t₀} = 0 := le_antisymm ((Measure.restrict_apply_le _ _).trans
      ((Measure.restrict_apply_le _ _).trans (by simp))) bot_le
    filter_upwards [ae_restrict_mem measurableSet_Ioc, compl_mem_ae_iff.mpr hnull] with s hs hne
    exact ⟨hs, hne⟩
  have hsub_at : Tendsto (fun n ↦ ‖(memLp_mollifierSliceKernel hε (t (n + N₀))
      (ha (n + N₀))).toLp (ψn n) - (memLp_mollifierSliceKernel hε t₀ ha₀).toLp ψ₀‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [heq]
    have hg_asm : ∀ n : ℕ, AEStronglyMeasurable (g n) ν₀ := fun n ↦ by
      have hsq := hint_sq n; rw [posHalfLineSpaceTimeMeasure_def] at hsq
      exact hsq.integral_prod_left.aestronglyMeasurable.restrict
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (μ := ν₀)
      (fun _ ↦ B₀) hg_asm (integrable_const B₀) hbound (f := fun _ ↦ (0 : ℝ)) (by
      filter_upwards [hae_ne] with s ⟨hs_mem, hs_ne⟩
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.1 ht).1 s hlt)
        have hc : Continuous (lineHeatKernel 1 (2 * ε ^ 2)) := by
          rw [show lineHeatKernel 1 (2 * ε ^ 2) = mollifierKernel (Real.sqrt 2 * ε) from funext
            fun y ↦ by rw [mollifierKernel_def, mul_pow, Real.sq_sqrt zero_le_two]]
          exact continuous_mollifierKernel _
        have hlim0 : Tendsto (fun n ↦ 2 * (lineHeatKernel 1 (2 * ε ^ 2) 0 -
              lineHeatKernel 1 (2 * ε ^ 2) (a (n + N₀) s - a₀ s))) atTop (𝓝 0) := by
          have ht0 := ((hc.continuousAt.tendsto.comp (((ha_tend s hs_mem.1 hlt).comp
            (tendsto_add_atTop_nat N₀)).sub_const (a₀ s))).const_sub
              (lineHeatKernel 1 (2 * ε ^ 2) 0)).const_mul 2
          rwa [sub_self, sub_self, mul_zero] at ht0
        refine hlim0.congr' (eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩)
        have hlt_n : s < t (n + N₀) := hN₁ (n + N₀) (hn.trans (Nat.le_add_right n N₀))
        have hcongr : g n s = ∫ y : ℝ, (mollifierKernel ε (a (n + N₀) s - y) -
              mollifierKernel ε (a₀ s - y)) ^ 2 := integral_congr_ae (.of_forall fun y ↦ by
          dsimp only [ψn, ψ₀]; simp [mollifierSliceKernel, hs_mem.1, hlt_n.le, hlt.le])
        dsimp only; rw [hcongr, ← integral_mollifierKernel_sub_sq_eq hε]
      · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 s hgt)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩)
        have hn1 : ¬ (0 < s ∧ s ≤ t (n + N₀)) :=
          fun h ↦ not_lt.mpr h.2 (hN₁ (n + N₀) (hn.trans (Nat.le_add_right n N₀)))
        dsimp only [g, ψn, ψ₀]
        simp [mollifierSliceKernel, hn1, show ¬ (0 < s ∧ s ≤ t₀) from fun h ↦ not_lt.mpr h.2 hgt])
  have hrt : Tendsto (fun n ↦ ‖(memLp_mollifierSliceKernel hε (t (n + N₀))
      (ha (n + N₀))).toLp (ψn n) - (memLp_mollifierSliceKernel hε t₀ ha₀).toLp ψ₀‖)
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsub_at).congr
      fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact (tendsto_add_atTop_iff_nat N₀).mp hrt

end PrivateHelpers

/-! ### Feynman–Kac Space-Time Kernel and `mollifiedFeynmanKacLp` -/

section FeynmanKacKernelAndSolution

/-- Deterministic Brownian Feynman–Kac space-time kernel
$\psi_{\alpha,\varepsilon,t,x,\beta}(s, y) = \mathbf{1}_{(0, t]}(s)\,
\rho_\varepsilon(x + \sqrt{\alpha}\, B_{t - s}(\beta) - y)$. -/
noncomputable def fkSpaceTimeKernel (α ε t x : ℝ) (β : ℕ → C(unitInterval, ℝ))
    (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 ∧ z.1 ≤ t then
    mollifierKernel ε (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal (t - z.1)) β - z.2)
  else 0

/-- Definitional formula for `fkSpaceTimeKernel`. -/
lemma fkSpaceTimeKernel_def (α ε t x : ℝ) (β : ℕ → C(unitInterval, ℝ)) (z : ℝ × ℝ) :
    fkSpaceTimeKernel α ε t x β z = if 0 < z.1 ∧ z.1 ≤ t then
      mollifierKernel ε (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal (t - z.1)) β - z.2)
    else 0 := rfl

/-- Evaluation of `fkSpaceTimeKernel` on `(0, t] × ℝ`. -/
@[simp, grind =] lemma fkSpaceTimeKernel_of_mem (α ε t x : ℝ) (β : ℕ → C(unitInterval, ℝ))
    {z : ℝ × ℝ} (hz : 0 < z.1 ∧ z.1 ≤ t) :
    fkSpaceTimeKernel α ε t x β z = mollifierKernel ε (x + Real.sqrt α *
      gluedWienerProcess (Real.toNNReal (t - z.1)) β - z.2) := by
  simp [fkSpaceTimeKernel, hz]

/-- Vanishing of `fkSpaceTimeKernel` outside `(0, t] × ℝ`. -/
@[simp, grind =] lemma fkSpaceTimeKernel_of_not_mem (α ε t x : ℝ) (β : ℕ → C(unitInterval, ℝ))
    {z : ℝ × ℝ} (hz : ¬ (0 < z.1 ∧ z.1 ≤ t)) :
    fkSpaceTimeKernel α ε t x β z = 0 := by
  simp [fkSpaceTimeKernel, hz]

private lemma measurable_fkSpaceTime_arg (α t x : ℝ) (β : ℕ → C(unitInterval, ℝ)) :
    Measurable (fun s : ℝ ↦ x + Real.sqrt α * gluedWienerProcess (Real.toNNReal (t - s)) β) :=
  (continuous_const.add (continuous_const.mul ((continuous_gluedWienerProcess β).comp
    (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))))).measurable

private lemma fkSpaceTimeKernel_eq_slice (α ε t x : ℝ) (β : ℕ → C(unitInterval, ℝ)) :
    fkSpaceTimeKernel α ε t x β = mollifierSliceKernel ε t
      (fun s : ℝ ↦ x + Real.sqrt α * gluedWienerProcess (Real.toNNReal (t - s)) β) := rfl

/-- Joint measurability of `fkSpaceTimeKernel α ε t x β`. -/
theorem measurable_fkSpaceTimeKernel (α ε t x : ℝ) (β : ℕ → C(unitInterval, ℝ)) :
    Measurable (fkSpaceTimeKernel α ε t x β) := by
  rw [fkSpaceTimeKernel_eq_slice]
  exact measurable_mollifierSliceKernel (measurable_fkSpaceTime_arg α t x β)

/-- Square-integrability `MemLp (fkSpaceTimeKernel α ε t x β) 2 posHalfLineSpaceTimeMeasure`. -/
theorem memLp_fkSpaceTimeKernel {ε : ℝ} (hε : 0 < ε) (α t x : ℝ)
    (β : ℕ → C(unitInterval, ℝ)) :
    MemLp (fkSpaceTimeKernel α ε t x β) 2 posHalfLineSpaceTimeMeasure := by
  rw [fkSpaceTimeKernel_eq_slice]
  exact memLp_mollifierSliceKernel hε t (measurable_fkSpaceTime_arg α t x β)

/-- Exact $L^2$ squared norm `‖ψ‖^2 = t * G_1(2ε^2, 0)` for `t ≥ 0` and `ε > 0`. -/
theorem norm_sq_fkSpaceTimeKernelLp {ε : ℝ} (hε : 0 < ε) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (β : ℕ → C(unitInterval, ℝ)) :
    ‖(memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β)‖ ^ 2 =
      t * lineHeatKernel 1 (2 * ε ^ 2) 0 := by
  have heq : (memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β) =
      (memLp_mollifierSliceKernel hε t (measurable_fkSpaceTime_arg α t x β)).toLp
        (mollifierSliceKernel ε t (fun s : ℝ ↦ x + Real.sqrt α *
          gluedWienerProcess (Real.toNNReal (t - s)) β)) := Lp.ext <| by
    filter_upwards [(memLp_fkSpaceTimeKernel hε α t x β).coeFn_toLp,
      (memLp_mollifierSliceKernel hε t (measurable_fkSpaceTime_arg α t x β)).coeFn_toLp]
      with z h1 h2
    rw [h1, h2, fkSpaceTimeKernel_eq_slice]
  rw [heq, norm_sq_mollifierSliceKernelLp hε ht (measurable_fkSpaceTime_arg α t x β)]

/-- Uniform slab energy bound on `Ioc a b ×ˢ univ` for `exists_doleansDade_predictable`. -/
theorem fkSpaceTimeKernel_slab_integral_le {ε : ℝ} (hε : 0 < ε) (α t x : ℝ)
    (β : ℕ → C(unitInterval, ℝ)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ z in Ioc a b ×ˢ (univ : Set ℝ), fkSpaceTimeKernel α ε t x β z ^ 2
        ∂posHalfLineSpaceTimeMeasure ≤ (b - a) * lineHeatKernel 1 (2 * ε ^ 2) 0 := by
  rw [fkSpaceTimeKernel_eq_slice]
  exact mollifierSliceKernel_slab_integral_le hε t (measurable_fkSpaceTime_arg α t x β) ha hab

/-- Joint continuity of `(t, x, β) ↦ fkSpaceTimeKernel α ε t x β` in $L^2((0, \infty) \times
\mathbb{R})$ on $[0, \infty) \times \mathbb{R} \times (\mathbb{N} \to C([0, 1], \mathbb{R}))$. -/
theorem continuousOn_fkSpaceTimeKernelLp {ε : ℝ} (hε : 0 < ε) (α : ℝ) :
    ContinuousOn (fun p : (ℝ × ℝ) × (ℕ → C(unitInterval, ℝ)) ↦
        (memLp_fkSpaceTimeKernel hε α p.1.1 p.1.2 p.2).toLp
          (fkSpaceTimeKernel α ε p.1.1 p.1.2 p.2))
      ((Ici (0 : ℝ) ×ˢ univ) ×ˢ univ) := by
  have heq : (fun p : (ℝ × ℝ) × (ℕ → C(unitInterval, ℝ)) ↦
        (memLp_fkSpaceTimeKernel hε α p.1.1 p.1.2 p.2).toLp
          (fkSpaceTimeKernel α ε p.1.1 p.1.2 p.2)) = fun p ↦
        (memLp_mollifierSliceKernel hε p.1.1 (measurable_fkSpaceTime_arg α p.1.1 p.1.2 p.2)).toLp
          (mollifierSliceKernel ε p.1.1 (fun s : ℝ ↦ p.1.2 + Real.sqrt α *
            gluedWienerProcess (Real.toNNReal (p.1.1 - s)) p.2)) :=
    funext fun p ↦ Lp.ext <| by
      filter_upwards [(memLp_fkSpaceTimeKernel hε α p.1.1 p.1.2 p.2).coeFn_toLp,
        (memLp_mollifierSliceKernel hε p.1.1
          (measurable_fkSpaceTime_arg α p.1.1 p.1.2 p.2)).coeFn_toLp] with z h1 h2
      rw [h1, h2, fkSpaceTimeKernel_eq_slice]
  rw [heq, continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro u p hu
  have hu_tend := continuous_subtype_val.continuousAt.tendsto.comp hu
  refine tendsto_mollifierSliceKernelLp hε
    ((continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hu_tend)
    (fun n ↦ measurable_fkSpaceTime_arg α _ _ _) (measurable_fkSpaceTime_arg α _ _ _)
    fun s _ _ ↦ ((continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hu_tend).add
      (((continuous_gluedWienerProcess_prod.comp
        ((continuous_real_toNNReal.comp ((continuous_fst.comp continuous_fst).sub
          (continuous_const (y := s)))).prodMk continuous_snd)).continuousAt.tendsto.comp
        hu_tend).const_mul (Real.sqrt α))

/-- Continuity of `β ↦ fkSpaceTimeKernelLp α ε t x β` for `ε > 0` and `t ≥ 0`. -/
theorem continuous_fkSpaceTimeKernelLp {ε : ℝ} (hε : 0 < ε) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Continuous (fun β : ℕ → C(unitInterval, ℝ) ↦
      (memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β)) :=
  (continuousOn_fkSpaceTimeKernelLp hε α).comp_continuous
    ((continuous_const (y := (t, x))).prodMk continuous_id)
    fun _ ↦ Set.mem_prod.mpr ⟨Set.mem_prod.mpr ⟨ht, mem_univ _⟩, mem_univ _⟩

/-- Spatially mollified Brownian Feynman–Kac representation in $L^2(\mu)$:
$u_\varepsilon(t, x) = \mathbb{E}_B[z_0(x + \sqrt{\alpha}\, B_t)\,
\mathcal{E}_\lambda(\psi_{\alpha, \varepsilon, t, x, B})]$ for $\varepsilon > 0$, extended by
$0$ for $\varepsilon \le 0$. -/
noncomputable def mollifiedFeynmanKacLp {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (α lam ε : ℝ) (z₀ : C(ℝ, ℝ)) (t x : ℝ) : Lp ℝ 2 μ :=
  if hε : 0 < ε then
    ∫ β, z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) •
      whiteNoiseWickExpLp hW lam
        ((memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β))
      ∂stdWienerInfinitePi
  else 0

/-- Definitional formula for `mollifiedFeynmanKacLp`. -/
lemma mollifiedFeynmanKacLp_def {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (α lam ε : ℝ) (z₀ : C(ℝ, ℝ)) (t x : ℝ) :
    mollifiedFeynmanKacLp hW α lam ε z₀ t x =
      if hε : 0 < ε then
        ∫ β, z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) •
          whiteNoiseWickExpLp hW lam
            ((memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β))
          ∂stdWienerInfinitePi
      else 0 := rfl

/-- Evaluation of `mollifiedFeynmanKacLp` for $\varepsilon > 0$. -/
@[simp, grind =] lemma mollifiedFeynmanKacLp_of_pos {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (α lam : ℝ) {ε : ℝ} (hε : 0 < ε) (z₀ : C(ℝ, ℝ)) (t x : ℝ) :
    mollifiedFeynmanKacLp hW α lam ε z₀ t x =
      ∫ β, z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) •
        whiteNoiseWickExpLp hW lam
          ((memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β))
        ∂stdWienerInfinitePi := by
  simp [mollifiedFeynmanKacLp, hε]

private lemma integrable_mollifiedFeynmanKac_integrand {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (α lam : ℝ) {ε : ℝ} (hε : 0 < ε) {z₀ : C(ℝ, ℝ)} {M : ℝ} (hz₀ : ∀ y, |z₀ y| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Integrable (fun β : ℕ → C(unitInterval, ℝ) ↦
      z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) •
        whiteNoiseWickExpLp hW lam
          ((memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β)))
      stdWienerInfinitePi := by
  have hcont : Continuous (fun β : ℕ → C(unitInterval, ℝ) ↦
      z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) •
        whiteNoiseWickExpLp hW lam
          ((memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β))) :=
    (z₀.continuous.comp (continuous_const.add (continuous_const.mul
      (continuous_gluedWienerProcess_prod.comp (continuous_const.prodMk continuous_id))))).smul
      ((continuous_whiteNoiseWickExpLp hW lam).comp (continuous_fkSpaceTimeKernelLp hε α ht x))
  refine (integrable_const (M * Real.exp (lam ^ 2 / 2 * t * lineHeatKernel 1 (2 * ε ^ 2) 0))).mono'
    hcont.aestronglyMeasurable (.of_forall fun β ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_whiteNoiseWickExpLp,
    norm_sq_fkSpaceTimeKernelLp hε α ht x β]
  exact mul_le_mul (hz₀ _) (le_of_eq (by congr 1; ring)) (Real.exp_pos _).le
    ((abs_nonneg _).trans (hz₀ 0))

/-- Joint continuity of `(t, x) ↦ mollifiedFeynmanKacLp hW α lam ε z₀ t x` on
`[0, ∞) × ℝ` into $L^2(\mu)$ when `z₀` is bounded. -/
theorem continuousOn_mollifiedFeynmanKacLp {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (α lam : ℝ) {ε : ℝ} (hε : 0 < ε) {z₀ : C(ℝ, ℝ)} {M : ℝ} (hz₀ : ∀ y, |z₀ y| ≤ M) :
    ContinuousOn (fun q : ℝ × ℝ ↦ mollifiedFeynmanKacLp hW α lam ε z₀ q.1 q.2)
      (Ici (0 : ℝ) ×ˢ univ) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hz₀ 0)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro u q hu
  have hu_tend := continuous_subtype_val.continuousAt.tendsto.comp hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.1 (continuous_fst.continuousAt.tendsto.comp hu_tend)).2 (q.1.1 + 1)
      (lt_add_one _))
  let B₀ : ℝ := M * Real.exp (lam ^ 2 / 2 * (q.1.1 + 1) * lineHeatKernel 1 (2 * ε ^ 2) 0)
  refine (tendsto_add_atTop_iff_nat N₀).mp ?_; simp_rw [mollifiedFeynmanKacLp_of_pos hW α lam hε]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B₀)
    (fun n ↦ (integrable_mollifiedFeynmanKac_integrand hW α lam hε hz₀
      (u (n + N₀)).2.1 _).aestronglyMeasurable)
    (integrable_const B₀) (fun n ↦ .of_forall fun β ↦ ?_) (.of_forall fun β ↦ ?_)
  · rw [norm_smul, Real.norm_eq_abs, norm_whiteNoiseWickExpLp,
      norm_sq_fkSpaceTimeKernelLp hε α (u (n + N₀)).2.1]
    have hle : lam ^ 2 / 2 * ((u (n + N₀)).1.1 * lineHeatKernel 1 (2 * ε ^ 2) 0) ≤
        lam ^ 2 / 2 * (q.1.1 + 1) * lineHeatKernel 1 (2 * ε ^ 2) 0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hN₀ (n + N₀) (Nat.le_add_left _ _)).le (by positivity)) (lineHeatKernel_nonneg _ _ _)
    exact mul_le_mul (hz₀ _) (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le hM
  · have h1 := (z₀.continuous.comp (continuous_snd.add ((continuous_const (y := Real.sqrt α)).mul
      (continuous_gluedWienerProcess_prod.comp ((continuous_real_toNNReal.comp
        continuous_fst).prodMk (continuous_const (y := β))))))).continuousAt.tendsto.comp
      (hu_tend.comp (tendsto_add_atTop_nat N₀))
    have h2 := (((continuous_whiteNoiseWickExpLp hW lam).comp_continuousOn
      ((continuousOn_fkSpaceTimeKernelLp hε α).comp
        ((continuous_id (X := ℝ × ℝ)).prodMk (continuous_const (y := β))).continuousOn
        fun _ hq' ↦ ⟨hq', mem_univ _⟩)).continuousWithinAt ⟨q.2.1, mem_univ _⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_tend.comp (tendsto_add_atTop_nat N₀),
        Eventually.of_forall fun n ↦ ⟨(u (n + N₀)).2.1, mem_univ _⟩⟩)
    exact h1.smul h2

/-- Almost-sure nonnegativity of `mollifiedFeynmanKacLp hW α lam ε z₀ t x` whenever `0 ≤ z₀` and
`z₀` is bounded. -/
theorem mollifiedFeynmanKacLp_nonneg_ae {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (α lam ε : ℝ) {z₀ : C(ℝ, ℝ)} (hz₀_nn : ∀ y, 0 ≤ z₀ y) {M : ℝ} (hz₀_bd : ∀ y, |z₀ y| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ᵐ[μ] (mollifiedFeynmanKacLp hW α lam ε z₀ t x : Ω → ℝ) := by
  have hprob : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  by_cases hε : 0 < ε
  · rw [mollifiedFeynmanKacLp_of_pos hW α lam hε]
    refine nonneg_ae_of_forall_inner_indicatorConstLp_nonneg _ fun B hB ↦ ?_
    let ξ : Lp ℝ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ)
    rw [real_inner_comm]; change 0 ≤ (innerSL ℝ ξ) _
    rw [← (innerSL ℝ ξ).integral_comp_comm
      (integrable_mollifiedFeynmanKac_integrand hW α lam hε hz₀_bd ht x)]
    refine integral_nonneg fun β ↦ ?_
    change 0 ≤ ⟪ξ, z₀ _ • whiteNoiseWickExpLp hW lam _⟫
    rw [inner_smul_right, show ξ = indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ) from rfl,
      L2.inner_indicatorConstLp_one]
    exact mul_nonneg (hz₀_nn _) (setIntegral_nonneg_of_ae (whiteNoiseWickExpLp_nonneg_ae hW lam _))
  · simp only [mollifiedFeynmanKacLp, hε, ↓reduceDIte]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ hω ↦ by rw [hω]

/-- Exact $L^2(\mu)$ norm bound on `mollifiedFeynmanKacLp` for bounded initial data. -/
theorem norm_mollifiedFeynmanKacLp_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (α lam ε : ℝ) {z₀ : C(ℝ, ℝ)} {M : ℝ} (hz₀ : ∀ y, |z₀ y| ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖mollifiedFeynmanKacLp hW α lam ε z₀ t x‖ ≤
      M * Real.exp (lam ^ 2 / 2 * t * lineHeatKernel 1 (2 * ε ^ 2) 0) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hz₀ 0)
  by_cases hε : 0 < ε
  · rw [mollifiedFeynmanKacLp_of_pos hW α lam hε]
    let B : ℝ := M * Real.exp (lam ^ 2 / 2 * t * lineHeatKernel 1 (2 * ε ^ 2) 0)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (integrable_mollifiedFeynmanKac_integrand hW α lam hε hz₀ ht x).norm
      (integrable_const B) fun β ↦ ?_).trans (by simp [B, integral_const]))
    rw [norm_smul, Real.norm_eq_abs, norm_whiteNoiseWickExpLp,
      norm_sq_fkSpaceTimeKernelLp hε α ht x β]
    exact mul_le_mul (hz₀ _) (le_of_eq (by congr 1; ring)) (Real.exp_pos _).le hM
  · simp only [mollifiedFeynmanKacLp, hε, ↓reduceDIte, norm_zero]; positivity

end FeynmanKacKernelAndSolution

/-! ### Spatially Mollified Mild Equation and `L²` Convergence -/

section MollifiedMildAndConvergence

private noncomputable def fkPathArg (α s y : ℝ) (γ : C(unitInterval, ℝ)) (r : ℝ) : ℝ :=
  y + Real.sqrt α * γ (Set.projIcc 0 1 zero_le_one ((s - r) / s))

private lemma measurable_fkPathArg (α s y : ℝ) (γ : C(unitInterval, ℝ)) :
    Measurable (fkPathArg α s y γ) :=
  (continuous_const.add (continuous_const.mul (γ.continuous.comp
    ((continuous_projIcc (h := zero_le_one)).comp
      ((continuous_const.sub continuous_id).div_const s))))).measurable

private noncomputable def fkPathKernel (α ε s y : ℝ) (γ : C(unitInterval, ℝ)) (z : ℝ × ℝ) : ℝ :=
  mollifierSliceKernel ε s (fkPathArg α s y γ) z

private lemma memLp_fkPathKernel {ε : ℝ} (hε : 0 < ε) (α s y : ℝ) (γ : C(unitInterval, ℝ)) :
    MemLp (fkPathKernel α ε s y γ) 2 posHalfLineSpaceTimeMeasure :=
  memLp_mollifierSliceKernel hε s (measurable_fkPathArg α s y γ)

private lemma continuous_fkPathKernelLp {ε : ℝ} (hε : 0 < ε) (α s : ℝ) :
    Continuous (fun p : ℝ × C(unitInterval, ℝ) ↦
      (memLp_fkPathKernel hε α s p.1 p.2).toLp (fkPathKernel α ε s p.1 p.2)) := by
  rw [continuous_iff_seqContinuous]; intro u p hu
  refine tendsto_mollifierSliceKernelLp hε tendsto_const_nhds
    (fun n ↦ measurable_fkPathArg α s _ _) (measurable_fkPathArg α s _ _) fun r _ _ ↦ ?_
  let τ : unitInterval := Set.projIcc 0 1 zero_le_one ((s - r) / s)
  exact (continuous_fst.add (continuous_const.mul
    ((continuous_eval_const τ).comp continuous_snd))).continuousAt.tendsto.comp hu

private lemma fkPathKernelLp_rescaledWienerPath {ε : ℝ} (hε : 0 < ε) (α : ℝ) {s : ℝ} (hs : 0 < s)
    (y : ℝ) (β : ℕ → C(unitInterval, ℝ)) :
    (memLp_fkPathKernel hε α s y (rescaledWienerPath s.toNNReal gluedWienerProcess
        continuous_gluedWienerProcess β)).toLp
      (fkPathKernel α ε s y (rescaledWienerPath s.toNNReal gluedWienerProcess
        continuous_gluedWienerProcess β)) =
    (memLp_fkSpaceTimeKernel hε α s y β).toLp (fkSpaceTimeKernel α ε s y β) := Lp.ext <| by
  filter_upwards [(memLp_fkPathKernel hε α s y _).coeFn_toLp,
    (memLp_fkSpaceTimeKernel hε α s y β).coeFn_toLp] with z h1 h2
  rw [h1, h2]
  by_cases hz : 0 < z.1 ∧ z.1 ≤ s
  · have hq0 : 0 ≤ (s - z.1) / s := div_nonneg (sub_nonneg.mpr hz.2) hs.le
    have hq1 : (s - z.1) / s ≤ 1 := (div_le_one hs).mpr (by linarith [hz.1])
    have hnn : s.toNNReal * ((Set.projIcc 0 1 zero_le_one ((s - z.1) / s) : unitInterval) :
        ℝ).toNNReal = (s - z.1).toNNReal := by
      ext; rw [NNReal.coe_mul, Real.coe_toNNReal s hs.le, Real.coe_toNNReal _ (sub_nonneg.mpr hz.2),
        Set.coe_projIcc, min_eq_right hq1, max_eq_right hq0, Real.coe_toNNReal _ hq0]
      field_simp [hs.ne']
    simp only [fkPathKernel, mollifierSliceKernel, fkPathArg, hz.1, hz.2, and_self, ↓reduceIte,
      fkSpaceTimeKernel_of_mem α ε s y β hz, rescaledWienerPath, ContinuousMap.coe_mk, hnn]
  · simp [fkPathKernel, mollifierSliceKernel, hz]

private lemma timeSliceLp_fkSpaceTimeKernel_eq_fkPathKernel {ε : ℝ} (hε : 0 < ε) (α : ℝ)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (x : ℝ) (β : ℕ → C(unitInterval, ℝ)) :
    let u₀ : ℝ≥0 := (t - s).toNNReal
    let B_shift : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r β' ↦
      gluedWienerProcess (u₀ + r) β' - gluedWienerProcess u₀ β'
    have hcont : ∀ β', Continuous (B_shift · β') := fun β' ↦
      ((continuous_gluedWienerProcess β').comp (continuous_const.add continuous_id)).sub
        continuous_const
    timeSliceLp s ((memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β)) =
      (memLp_fkPathKernel hε α s (x + Real.sqrt α * gluedWienerProcess u₀ β)
        (rescaledWienerPath s.toNNReal B_shift hcont β)).toLp
        (fkPathKernel α ε s (x + Real.sqrt α * gluedWienerProcess u₀ β)
          (rescaledWienerPath s.toNNReal B_shift hcont β)) := by
  intro u₀ B_shift hcont
  have hpos : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, 0 < z.1 := by
    rw [posHalfLineSpaceTimeMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  refine Lp.ext ?_
  filter_upwards [timeSliceLp_ae_eq s _, (memLp_fkSpaceTimeKernel hε α t x β).coeFn_toLp,
    (memLp_fkPathKernel hε α s _ _).coeFn_toLp, hpos] with z h1 h2 h3 hz0
  rw [h1, h3]
  by_cases hzs : z.1 ≤ s
  · rw [h2, fkSpaceTimeKernel_of_mem α ε t x β ⟨hz0, hzs.trans hst.le⟩]
    have hq0 : 0 ≤ (s - z.1) / s := div_nonneg (sub_nonneg.mpr hzs) hs.le
    have hq1 : (s - z.1) / s ≤ 1 := (div_le_one hs).mpr (by linarith [hz0])
    have hnn : u₀ + s.toNNReal * ((Set.projIcc 0 1 zero_le_one ((s - z.1) / s) :
        unitInterval) : ℝ).toNNReal = (t - z.1).toNNReal := by
      ext; rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal (t - s) (sub_pos.mpr hst).le,
        Real.coe_toNNReal s hs.le, Real.coe_toNNReal _ (sub_nonneg.mpr (hzs.trans hst.le)),
        Set.coe_projIcc, min_eq_right hq1, max_eq_right hq0, Real.coe_toNNReal _ hq0]
      field_simp [hs.ne']; ring
    simp only [fkPathKernel, mollifierSliceKernel, fkPathArg, hz0, hzs, and_self, ↓reduceIte,
      rescaledWienerPath, ContinuousMap.coe_mk, B_shift, hnn]; ring_nf
  · simp [fkPathKernel, mollifierSliceKernel, hzs]

private lemma continuous_timeSliceLp_fkSpaceTimeKernel {ε : ℝ} (hε : 0 < ε) (α : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Continuous (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
      timeSliceLp p.2 ((memLp_fkSpaceTimeKernel hε α t x p.1).toLp
        (fkSpaceTimeKernel α ε t x p.1))) := by
  let ψLp : (ℕ → C(unitInterval, ℝ)) → Lp ℝ 2 posHalfLineSpaceTimeMeasure := fun β ↦
    (memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β)
  have hslab : ∀ (β : ℕ → C(unitInterval, ℝ)) (s₁ s₂ : ℝ),
      ‖timeSliceLp s₁ (ψLp β) - timeSliceLp s₂ (ψLp β)‖ ^ 2 ≤
        |s₁ - s₂| * lineHeatKernel 1 (2 * ε ^ 2) 0 := by
    intro β s₁ s₂
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [← norm_neg, neg_sub, abs_sub_comm]; exact this s₂ s₁ (le_of_not_ge hle)
    rw [← norm_neg, neg_sub, norm_sq_timeSliceLp_sub hle (ψLp β), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    have hpos : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, 0 < z.1 := by
      rw [posHalfLineSpaceTimeMeasure_def]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have heq : ∫ z in Ioc s₁ s₂ ×ˢ (univ : Set ℝ), (ψLp β : ℝ × ℝ → ℝ) z ^ 2
          ∂posHalfLineSpaceTimeMeasure =
        ∫ z in Ioc (max 0 s₁) (max 0 s₂) ×ˢ (univ : Set ℝ), fkSpaceTimeKernel α ε t x β z ^ 2
          ∂posHalfLineSpaceTimeMeasure := by
      rw [← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
        ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_fkSpaceTimeKernel hε α t x β).coeFn_toLp, hpos] with z hz hz0
      have hmem : z ∈ Ioc s₁ s₂ ×ˢ (univ : Set ℝ) ↔
          z ∈ Ioc (max 0 s₁) (max 0 s₂) ×ˢ (univ : Set ℝ) := by simp [hz0, le_max_iff]
      by_cases hm : z ∈ Ioc s₁ s₂ ×ˢ (univ : Set ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem.mp hm), hz]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hmem.mpr hm)]
    rw [heq]
    refine (fkSpaceTimeKernel_slab_integral_le hε α t x β (le_max_left 0 s₁)
      (max_le_max_left 0 hle)).trans (mul_le_mul_of_nonneg_right ?_ (lineHeatKernel_nonneg _ _ _))
    rcases le_total 0 s₁ with h1 | h1
    · rw [max_eq_right h1, max_eq_right (h1.trans hle)]
    · rw [max_eq_left h1]; rcases le_total 0 s₂ with h2 | h2 <;>
        [rw [max_eq_right h2]; rw [max_eq_left h2]] <;> linarith
  rw [continuous_iff_seqContinuous]; intro u p hu; rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_fkSpaceTimeKernelLp hε α ht x
    ).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hu))
  have hs' : Tendsto (fun n ↦ Real.sqrt (|(u n).2 - p.2| * lineHeatKernel 1 (2 * ε ^ 2) 0))
      atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n ↦ |(u n).2 - p.2| * lineHeatKernel 1 (2 * ε ^ 2) 0) atTop (𝓝 0) := by
      simpa only [Real.dist_eq, Function.comp_apply, zero_mul] using
        (tendsto_iff_dist_tendsto_zero.mp (continuous_snd.continuousAt.tendsto.comp hu)).mul_const
          (lineHeatKernel 1 (2 * ε ^ 2) 0)
    have hsq : Tendsto (fun n ↦ Real.sqrt (|(u n).2 - p.2| * lineHeatKernel 1 (2 * ε ^ 2) 0))
        atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp ht0
    rwa [Real.sqrt_zero] at hsq
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [add_zero] using h1.add hs')
  have hts_sub : ‖timeSliceLp (u n).2 (ψLp (u n).1) - timeSliceLp (u n).2 (ψLp p.1)‖ ^ 2 ≤
      ‖ψLp (u n).1 - ψLp p.1‖ ^ 2 := by
    rw [norm_sq_Lp, norm_sq_Lp]
    refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
    filter_upwards [Lp.coeFn_sub (timeSliceLp (u n).2 (ψLp (u n).1))
        (timeSliceLp (u n).2 (ψLp p.1)), timeSliceLp_ae_eq (u n).2 (ψLp (u n).1),
      timeSliceLp_ae_eq (u n).2 (ψLp p.1), Lp.coeFn_sub (ψLp (u n).1) (ψLp p.1)]
      with z hs h1 h2 hdiff
    rw [hs, Pi.sub_apply, h1, h2, hdiff, Pi.sub_apply]; split_ifs <;> simp [sq_nonneg]
  calc ‖timeSliceLp (u n).2 (ψLp (u n).1) - timeSliceLp p.2 (ψLp p.1)‖
      ≤ ‖timeSliceLp (u n).2 (ψLp (u n).1) - timeSliceLp (u n).2 (ψLp p.1)‖ +
          ‖timeSliceLp (u n).2 (ψLp p.1) - timeSliceLp p.2 (ψLp p.1)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖ψLp (u n).1 - ψLp p.1‖ + Real.sqrt (|(u n).2 - p.2| * lineHeatKernel 1 (2 * ε ^ 2) 0) :=
        add_le_add (by nlinarith [norm_nonneg (timeSliceLp (u n).2 (ψLp (u n).1) -
            timeSliceLp (u n).2 (ψLp p.1)), norm_nonneg (ψLp (u n).1 - ψLp p.1)])
          (by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hslab p.1 _ _))

private lemma integral_fk_weak_markov {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    {α : ℝ} (hα : 0 < α) (lam : ℝ) {ε : ℝ} (hε : 0 < ε)
    {z₀ : C(ℝ, ℝ)} {M : ℝ} (hz₀ : ∀ y, |z₀ y| ≤ M) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (x w : ℝ) (ξ : Lp ℝ 2 μ) :
    ∫ β, z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) *
        fkSpaceTimeKernel α ε t x β (s, w) *
        ⟪whiteNoiseWickExpLp hW lam (timeSliceLp s ((memLp_fkSpaceTimeKernel hε α t x β).toLp
          (fkSpaceTimeKernel α ε t x β))), ξ⟫ ∂stdWienerInfinitePi =
      ∫ y : ℝ, lineHeatKernel α (t - s) (x - y) * mollifierKernel ε (y - w) *
        ⟪mollifiedFeynmanKacLp hW α lam ε z₀ s y, ξ⟫ := by
  have hprob : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let u₀ : ℝ≥0 := (t - s).toNNReal
  let B_shift : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r β ↦
    gluedWienerProcess (u₀ + r) β - gluedWienerProcess u₀ β
  have hB_shift_cont : ∀ β, Continuous (B_shift · β) := fun β ↦
    ((continuous_gluedWienerProcess β).comp (continuous_const.add continuous_id)).sub
      continuous_const
  let Y : (ℕ → C(unitInterval, ℝ)) → ℝ := fun β ↦ x + Real.sqrt α * gluedWienerProcess u₀ β
  let Γ : (ℕ → C(unitInterval, ℝ)) → C(unitInterval, ℝ) :=
    rescaledWienerPath s.toNNReal B_shift hB_shift_cont
  have hY_meas : Measurable Y :=
    measurable_const.add (measurable_const.mul (measurable_gluedWienerProcess u₀))
  have hΓ_meas : Measurable Γ := ContinuousMap.measurable_iff_eval.mpr fun u ↦
    (measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess u₀)
  have hΓ_le : MeasurableSpace.comap Γ inferInstance ≤
      MeasurableSpace.comap (fun β r ↦ B_shift r β) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro u
    have hΓu : ((fun b : C(unitInterval, ℝ) ↦ b u) ∘ Γ) =
        (fun f : ℝ≥0 → ℝ ↦ f (s.toNNReal * (u : ℝ).toNNReal)) ∘ (fun β r ↦ B_shift r β) := rfl
    rw [MeasurableSpace.comap_comp, hΓu, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_pi_apply _))
  have hY_le : MeasurableSpace.comap Y inferInstance ≤
      MeasurableSpace.comap (fun β (r : Set.Iic u₀) ↦ gluedWienerProcess r β)
        MeasurableSpace.pi := by
    let g : ℝ → ℝ := fun w ↦ x + Real.sqrt α * w
    have hg : Measurable g := measurable_const.add (measurable_const.mul measurable_id)
    have hY_eq : Y = (g ∘ fun f : Set.Iic u₀ → ℝ ↦ f ⟨u₀, le_rfl⟩) ∘
        (fun β (r : Set.Iic u₀) ↦ gluedWienerProcess r β) := rfl
    rw [hY_eq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp
      (hg.comp (measurable_pi_apply (⟨u₀, le_rfl⟩ : Set.Iic u₀))))
  have hInd : IndepFun Y Γ stdWienerInfinitePi :=
    (indep_of_indep_of_le (isPreBrownianReal_gluedWienerProcess.indepFun_shift u₀)
      hΓ_le hY_le).symm
  let Γ₀ := rescaledWienerPath s.toNNReal gluedWienerProcess continuous_gluedWienerProcess
  have hmap_Γ : stdWienerInfinitePi.map Γ = stdWienerInfinitePi.map Γ₀ :=
    map_rescaledWienerPath_eq (isPreBrownianReal_gluedWienerProcess.shift u₀)
      isPreBrownianReal_gluedWienerProcess hB_shift_cont continuous_gluedWienerProcess
      (Real.toNNReal_pos.mpr hs)
  let K : ℝ × C(unitInterval, ℝ) → ℝ := fun p ↦ mollifierKernel ε (p.1 - w) *
    z₀ (p.1 + Real.sqrt α * p.2 1) *
    ⟪whiteNoiseWickExpLp hW lam
      ((memLp_fkPathKernel hε α s p.1 p.2).toLp (fkPathKernel α ε s p.1 p.2)), ξ⟫
  have hK_cont : Continuous K :=
    (((continuous_mollifierKernel ε).comp (continuous_fst.sub continuous_const)).mul
      (z₀.continuous.comp (continuous_fst.add (continuous_const.mul
        ((continuous_eval_const (1 : unitInterval)).comp continuous_snd))))).mul
      ((continuous_inner (𝕜 := ℝ) (E := Lp ℝ 2 μ)).comp
        (((continuous_whiteNoiseWickExpLp hW lam).comp
          (continuous_fkPathKernelLp hε α s)).prodMk continuous_const))
  have hK_int : Integrable K
      ((stdWienerInfinitePi.map Y).prod (stdWienerInfinitePi.map Γ)) := by
    have : IsProbabilityMeasure (stdWienerInfinitePi.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (stdWienerInfinitePi.map Γ) :=
      (Measure.isProbabilityMeasure_map_iff hΓ_meas.aemeasurable).mpr inferInstance
    let K_bd : ℝ := (lineHeatKernel 1 (ε ^ 2) 0 * M) *
      (Real.exp (lam ^ 2 / 2 * s * lineHeatKernel 1 (2 * ε ^ 2) 0) * ‖ξ‖)
    refine (integrable_const K_bd).mono' hK_cont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hmk : mollifierKernel ε (p.1 - w) ≤ lineHeatKernel 1 (ε ^ 2) 0 := by
      simp only [mollifierKernel_def, lineHeatKernel_of_pos zero_lt_one (sq_pos_of_pos hε),
        zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hinner_bd : |⟪whiteNoiseWickExpLp hW lam ((memLp_fkPathKernel hε α s p.1 p.2).toLp
        (fkPathKernel α ε s p.1 p.2)), ξ⟫| ≤
        Real.exp (lam ^ 2 / 2 * s * lineHeatKernel 1 (2 * ε ^ 2) 0) * ‖ξ‖ := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg ξ))
      rw [norm_whiteNoiseWickExpLp]
      have hsq : ‖(memLp_fkPathKernel hε α s p.1 p.2).toLp (fkPathKernel α ε s p.1 p.2)‖ ^ 2 =
          s * lineHeatKernel 1 (2 * ε ^ 2) 0 :=
        norm_sq_mollifierSliceKernelLp hε hs.le (measurable_fkPathArg α s p.1 p.2)
      rw [hsq]; exact le_of_eq (by congr 1; ring)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mollifierKernel_nonneg _ _)]
    exact mul_le_mul (mul_le_mul hmk (hz₀ _) (abs_nonneg _) (lineHeatKernel_nonneg _ _ _))
      hinner_bd (abs_nonneg _) (mul_nonneg (lineHeatKernel_nonneg _ _ _)
        ((abs_nonneg _).trans (hz₀ 0)))
  have hLHS_eq : (∫ β, z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) *
        fkSpaceTimeKernel α ε t x β (s, w) *
        ⟪whiteNoiseWickExpLp hW lam (timeSliceLp s ((memLp_fkSpaceTimeKernel hε α t x β).toLp
          (fkSpaceTimeKernel α ε t x β))), ξ⟫ ∂stdWienerInfinitePi) =
      ∫ β, K (Y β, Γ β) ∂stdWienerInfinitePi := by
    refine integral_congr_ae (.of_forall fun β ↦ ?_)
    have hts : u₀ + s.toNNReal = t.toNNReal := by
      ext; simp only [u₀, NNReal.coe_add, Real.coe_toNNReal (t - s) (sub_pos.mpr hst).le,
        Real.coe_toNNReal s hs.le, Real.coe_toNNReal t (hs.trans hst).le]; ring
    have hB1 : Y β + Real.sqrt α * Γ β 1 = x + Real.sqrt α * gluedWienerProcess t.toNNReal β := by
      dsimp only [Y, Γ, rescaledWienerPath, ContinuousMap.coe_mk, B_shift]
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, Real.toNNReal_one, mul_one, hts]; ring
    dsimp only [K]
    rw [fkSpaceTimeKernel_of_mem α ε t x β (z := (s, w)) ⟨hs, hst.le⟩, hB1,
      timeSliceLp_fkSpaceTimeKernel_eq_fkPathKernel hε α hs hst x β]; ring
  rw [hLHS_eq, ← integral_map (hY_meas.prodMk hΓ_meas).aemeasurable hK_cont.aestronglyMeasurable,
    hInd.map_prod_eq_prod_map_map hY_meas.aemeasurable hΓ_meas.aemeasurable,
    integral_prod _ hK_int, hmap_Γ]
  let f_inner : ℝ → ℝ := fun y ↦ mollifierKernel ε (y - w) *
    ⟪mollifiedFeynmanKacLp hW α lam ε z₀ s y, ξ⟫
  have hf_eq : ∀ y : ℝ, (∫ γ, K (y, γ) ∂(stdWienerInfinitePi.map Γ₀)) = f_inner y := fun y ↦ by
    rw [integral_map (f := fun γ ↦ K (y, γ))
      (continuous_rescaledWienerPath_gluedWienerProcess s.toNNReal).measurable.aemeasurable
      (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable]
    have hcongr : (fun β ↦ K (y, Γ₀ β)) = fun β ↦ mollifierKernel ε (y - w) *
        ⟪ξ, z₀ (y + Real.sqrt α * gluedWienerProcess s.toNNReal β) •
          whiteNoiseWickExpLp hW lam ((memLp_fkSpaceTimeKernel hε α s y β).toLp
            (fkSpaceTimeKernel α ε s y β))⟫ := funext fun β ↦ by
      dsimp only [K]
      rw [show Γ₀ β 1 = gluedWienerProcess s.toNNReal β by simp [Γ₀, rescaledWienerPath],
        fkPathKernelLp_rescaledWienerPath hε α hs y β, real_inner_comm, inner_smul_right, mul_assoc]
    dsimp only [f_inner]
    rw [hcongr, integral_const_mul, mollifiedFeynmanKacLp_of_pos hW α lam hε, real_inner_comm]
    change _ = mollifierKernel ε (y - w) * (innerSL ℝ ξ) _
    rw [← (innerSL ℝ ξ).integral_comp_comm
      (integrable_mollifiedFeynmanKac_integrand hW α lam hε hz₀ hs.le y)]
    simp_rw [innerSL_apply_apply]
  rw [show (fun y ↦ ∫ γ, K (y, γ) ∂(stdWienerInfinitePi.map Γ₀)) = f_inner from funext hf_eq]
  have hf_cont : Continuous f_inner :=
    ((continuous_mollifierKernel ε).comp (continuous_id.sub continuous_const)).mul
      ((continuous_inner (𝕜 := ℝ) (E := Lp ℝ 2 μ)).comp
        (((continuousOn_mollifiedFeynmanKacLp hW α lam hε hz₀).comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hs.le, mem_univ _⟩).prodMk
          continuous_const))
  have hY_fn : (fun β ↦ f_inner (Y β)) = fun β ↦
      f_inner (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal (t - s)) β) := rfl
  rw [integral_map hY_meas.aemeasurable hf_cont.aestronglyMeasurable, hY_fn,
    integral_gluedWienerProcess_eq_caloricFlow hα (sub_pos.mpr hst).le x hf_cont,
    caloricFlow_of_pos (sub_pos.mpr hst), lineHeatPropagator_def]
  simp_rw [f_inner, mul_assoc]

/-- **Spatially mollified mild Duhamel equation in $L^2(\mu)$**: for any causal Walsh integral `hJ`,
$\alpha > 0$, $\varepsilon > 0$, bounded $z_0 \in C(\mathbb{R})$, and $0 < t \le T$, there exists a
predictable Walsh integrand `V` whose stochastic integral gives $u_\varepsilon(t, x) -
(P_t^\alpha z_0)(x) = \lambda\,\mathcal{J}(V)$ and whose inner products against test tensors
$\varphi \otimes \xi$ are given by the weak Markov heat–mollifier kernel against
$u_\varepsilon(s, y)$. -/
theorem mollifiedFeynmanKacLp_sub_caloric_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {α : ℝ} (hα : 0 < α) (lam : ℝ) {ε : ℝ} (hε : 0 < ε)
    {z₀ : C(ℝ, ℝ)} {M : ℝ} (hz₀ : ∀ y, |z₀ y| ≤ M)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (x : ℝ) :
    ∃ V : lineWalshPredictableSubspace μ ℱ T,
      (mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ t x -
          (caloricFlow α z₀ t x) • whiteNoiseWickExpLp hJ.whiteNoise 0 0 =
        lam • (IsLineWalshIntegralFor.toLinearIsometry hJ) V) ∧
      (∀ (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ),
        ⟪(V : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)), spaceTimeTensorLp φ ξ⟫ =
          ∫ z in Ioc 0 t ×ˢ (univ : Set ℝ), (φ : ℝ × ℝ → ℝ) z *
            (∫ y : ℝ, lineHeatKernel α (t - z.1) (x - y) * mollifierKernel ε (y - z.2) *
              ⟪mollifiedFeynmanKacLp hJ.whiteNoise α lam ε z₀ z.1 y, ξ⟫)
            ∂posHalfLineSpaceTimeMeasure) := by
  let hW := hJ.whiteNoise; have hprob : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have : CompleteSpace (lineWalshPredictableSubspace μ ℱ T) := by
    rw [lineWalshPredictableSubspace_def]
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let v_ε : ℝ := lineHeatKernel 1 (2 * ε ^ 2) 0
  let ψLp : (ℕ → C(unitInterval, ℝ)) → Lp ℝ 2 posHalfLineSpaceTimeMeasure := fun β ↦
    (memLp_fkSpaceTimeKernel hε α t x β).toLp (fkSpaceTimeKernel α ε t x β)
  let const1 : Lp ℝ 2 μ := whiteNoiseWickExpLp hW 0 0
  have hconst1 : const1 = (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) :=
    whiteNoiseWickExpLp_zero hW 0
  have hU_ex : ∀ β : ℕ → C(unitInterval, ℝ),
      ∃ U : lineWalshPredictableSubspace μ ℱ T,
        (whiteNoiseWickExpLp hW lam (ψLp β) - const1 =
          lam • (IsLineWalshIntegralFor.toLinearIsometry hJ) U) ∧
        (∀ (φ : Lp ℝ 2 posHalfLineSpaceTimeMeasure) (ξ : Lp ℝ 2 μ),
          ⟪(U : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)), spaceTimeTensorLp φ ξ⟫ =
            ∫ z, (φ : ℝ × ℝ → ℝ) z * fkSpaceTimeKernel α ε t x β z *
              ⟪whiteNoiseWickExpLp hW lam (timeSliceLp z.1 (ψLp β)), ξ⟫
              ∂posHalfLineSpaceTimeMeasure) ∧
        ‖(U : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))‖ ^ 2 ≤
          t * v_ε * Real.exp (lam ^ 2 * t * v_ε) := fun β ↦ by
    simpa only [← hconst1] using (exists_doleansDade_predictable hJ ht0 htT lam
      (memLp_fkSpaceTimeKernel hε α t x β) (fun z hz ↦ fkSpaceTimeKernel_of_not_mem α ε t x β hz)
      (lineHeatKernel_nonneg _ _ _)
      (fun a b ha hab _ ↦ fkSpaceTimeKernel_slab_integral_le hε α t x β ha hab)).exists
  choose U hU_ident hU_inner hU_norm using hU_ex
  have hU_cont : Continuous U := by
    rw [continuous_iff_continuousAt]; intro β₀; rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    by_cases hlam : lam = 0
    · have hwick0 : ∀ ψ, whiteNoiseWickExpLp hW 0 ψ = const1 := fun ψ ↦ by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff (a := ‖_‖),
          norm_sub_sq_whiteNoiseWickExpLp]; norm_num
      have hU_eq : ∀ β : ℕ → C(unitInterval, ℝ),
          (U β : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) = spaceTimeTensorLp (ψLp β) const1 :=
        fun β ↦ ext_of_inner_spaceTimeTensorLp fun φ ξ ↦ by
          rw [hU_inner β φ ξ, inner_spaceTimeTensorLp, L2.inner_def, ← integral_mul_const]
          refine integral_congr_ae ((memLp_fkSpaceTimeKernel hε α t x β).coeFn_toLp.mono fun z hz ↦
            ?_)
          dsimp only; rw [RCLike.inner_apply, conj_trivial, hz, hlam, hwick0]
      have h1_norm : ⟪const1, const1⟫ = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, norm_sq_whiteNoiseWickExpLp]; simp
      have hdist : ∀ β : ℕ → C(unitInterval, ℝ), dist (U β) (U β₀) = ‖ψLp β - ψLp β₀‖ := fun β ↦ by
        rw [Subtype.dist_eq, dist_eq_norm]
        have hsq : ‖(U β : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) -
            (U β₀ : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))‖ ^ 2 = ‖ψLp β - ψLp β₀‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_sub_sq_real, hU_eq β, hU_eq β₀,
            ← real_inner_self_eq_norm_sq (spaceTimeTensorLp _ _),
            ← real_inner_self_eq_norm_sq (spaceTimeTensorLp _ _),
            inner_spaceTimeTensorLp, inner_spaceTimeTensorLp, inner_spaceTimeTensorLp, h1_norm,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
        change ‖(U β : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) -
          (U β₀ : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))‖ = ‖ψLp β - ψLp β₀‖
        nlinarith [norm_nonneg ((U β : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) -
          (U β₀ : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))), norm_nonneg (ψLp β - ψLp β₀)]
      simp_rw [hdist]
      exact tendsto_iff_norm_sub_tendsto_zero.mp
        (continuous_fkSpaceTimeKernelLp hε α ht0.le x).continuousAt.tendsto
    · have hdist : ∀ β : ℕ → C(unitInterval, ℝ), dist (U β) (U β₀) =
          |lam|⁻¹ * ‖whiteNoiseWickExpLp hW lam (ψLp β) - whiteNoiseWickExpLp hW lam (ψLp β₀)‖ :=
        fun β ↦ by
        rw [Subtype.dist_eq, dist_eq_norm]
        have heq : lam • (IsLineWalshIntegralFor.toLinearIsometry hJ) (U β - U β₀) =
            whiteNoiseWickExpLp hW lam (ψLp β) - whiteNoiseWickExpLp hW lam (ψLp β₀) := by
          rw [map_sub, smul_sub, ← hU_ident β, ← hU_ident β₀]; abel
        have hnorm : |lam| * ‖U β - U β₀‖ =
            ‖whiteNoiseWickExpLp hW lam (ψLp β) - whiteNoiseWickExpLp hW lam (ψLp β₀)‖ := by
          rw [← (IsLineWalshIntegralFor.toLinearIsometry hJ).norm_map (U β - U β₀),
            ← Real.norm_eq_abs, ← norm_smul, heq]
        change ‖U β - U β₀‖ = _; rw [← hnorm, inv_mul_cancel_left₀ (abs_ne_zero.mpr hlam)]
      simp_rw [hdist]
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp
        (((continuous_whiteNoiseWickExpLp hW lam).comp
          (continuous_fkSpaceTimeKernelLp hε α ht0.le x)).continuousAt.tendsto)).const_mul
        |lam|⁻¹)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hz₀ 0)
  have hz_cont : Continuous (fun β : ℕ → C(unitInterval, ℝ) ↦
      z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β)) :=
    z₀.continuous.comp (continuous_const.add (continuous_const.mul
      (continuous_gluedWienerProcess_prod.comp (continuous_const.prodMk continuous_id))))
  have hint_U : Integrable (fun β : ℕ → C(unitInterval, ℝ) ↦
      z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) • U β) stdWienerInfinitePi := by
    refine (integrable_const (M * Real.sqrt (t * v_ε * Real.exp (lam ^ 2 * t * v_ε)))).mono'
      (hz_cont.smul hU_cont).aestronglyMeasurable (.of_forall fun β ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, ← Real.sqrt_sq (norm_nonneg (U β))]
    exact mul_le_mul (hz₀ _) (Real.sqrt_le_sqrt (hU_norm β)) (Real.sqrt_nonneg _) hM0
  let V : lineWalshPredictableSubspace μ ℱ T := ∫ β,
    z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) • U β ∂stdWienerInfinitePi
  refine ⟨V, ?_, ?_⟩
  · have hJ_comm :=
      (IsLineWalshIntegralFor.toLinearIsometry hJ).toContinuousLinearMap.integral_comp_comm hint_U
    have hsm : lam • (IsLineWalshIntegralFor.toLinearIsometry hJ) V = ∫ β,
        z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) •
          (whiteNoiseWickExpLp hW lam (ψLp β) - const1) ∂stdWienerInfinitePi := by
      change lam • (IsLineWalshIntegralFor.toLinearIsometry hJ).toContinuousLinearMap V = _
      rw [← hJ_comm, ← integral_smul]
      refine integral_congr_ae (.of_forall fun β ↦ ?_)
      dsimp only; rw [map_smul, smul_comm]; exact congrArg (_ • ·) (hU_ident β).symm
    have h2 : Integrable (fun β : ℕ → C(unitInterval, ℝ) ↦
        z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) • const1)
        stdWienerInfinitePi :=
      (integrable_const (M * ‖const1‖)).mono' (hz_cont.smul continuous_const).aestronglyMeasurable
        (.of_forall fun β ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hz₀ _) (norm_nonneg _))
    have hsub : (∫ β, z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) •
          (whiteNoiseWickExpLp hW lam (ψLp β) - const1) ∂stdWienerInfinitePi) =
        mollifiedFeynmanKacLp hW α lam ε z₀ t x - (caloricFlow α z₀ t x) • const1 := by
      simp_rw [smul_sub]
      rw [integral_sub (integrable_mollifiedFeynmanKac_integrand hW α lam hε hz₀ ht0.le x) h2,
        ← mollifiedFeynmanKacLp_of_pos hW α lam hε, integral_smul_const,
        integral_gluedWienerProcess_eq_caloricFlow hα ht0.le x z₀.continuous]
    exact (hsm.trans hsub).symm
  · intro φ ξ
    let coeCLM := (lineWalshPredictableSubspace μ ℱ T).subtypeL
    have hcoe : (V : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) =
        ∫ β, coeCLM (z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) • U β)
          ∂stdWienerInfinitePi := (coeCLM.integral_comp_comm hint_U).symm
    rw [hcoe, real_inner_comm]
    change (innerSL ℝ (spaceTimeTensorLp φ ξ)) _ = _
    rw [← (innerSL ℝ (spaceTimeTensorLp φ ξ)).integral_comp_comm (coeCLM.integrable_comp hint_U)]
    let F : (ℕ → C(unitInterval, ℝ)) → (ℝ × ℝ) → ℝ := fun β z ↦
      z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) *
        (φ : ℝ × ℝ → ℝ) z * fkSpaceTimeKernel α ε t x β z *
        ⟪whiteNoiseWickExpLp hW lam (timeSliceLp z.1 (ψLp β)), ξ⟫
    have hLHS_rw : ∫ β, (innerSL ℝ (spaceTimeTensorLp φ ξ)) (coeCLM (z₀ (x + Real.sqrt α *
            gluedWienerProcess (Real.toNNReal t) β) • U β)) ∂stdWienerInfinitePi =
        ∫ β, ∫ z, F β z ∂posHalfLineSpaceTimeMeasure ∂stdWienerInfinitePi := by
      refine integral_congr_ae (.of_forall fun β ↦ ?_); dsimp only
      rw [map_smul]; change ⟪spaceTimeTensorLp φ ξ, z₀ _ • (U β : Lp ℝ 2 _)⟫ = _
      rw [real_inner_comm, inner_smul_left, conj_trivial, hU_inner β φ ξ, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [F]; ring)
    rw [hLHS_rw]
    have hF_str : StronglyMeasurable (Function.uncurry F) := by
      have h1 := (hz_cont.comp (continuous_fst (Y := ℝ × ℝ))).stronglyMeasurable
      have h2 : StronglyMeasurable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦
          (φ : ℝ × ℝ → ℝ) p.2) := (Lp.stronglyMeasurable φ).comp_snd
      have h3 : StronglyMeasurable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦
          fkSpaceTimeKernel α ε t x p.1 p.2) :=
        (Measurable.ite ((measurableSet_Ioc.preimage measurable_fst).preimage measurable_snd)
          ((continuous_mollifierKernel ε).comp ((continuous_const.add (continuous_const.mul
            (continuous_gluedWienerProcess_prod.comp ((continuous_real_toNNReal.comp
              (continuous_const.sub (continuous_fst.comp continuous_snd))).prodMk
              continuous_fst)))).sub (continuous_snd.comp continuous_snd))).measurable
          measurable_const).stronglyMeasurable
      have h4 : StronglyMeasurable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦
          ⟪whiteNoiseWickExpLp hW lam (timeSliceLp p.2.1 (ψLp p.1)), ξ⟫) :=
        ((continuous_inner (𝕜 := ℝ) (E := Lp ℝ 2 μ)).comp
          (((continuous_whiteNoiseWickExpLp hW lam).comp
            ((continuous_timeSliceLp_fkSpaceTimeKernel hε α ht0.le x).comp
              (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
            continuous_const)).stronglyMeasurable
      exact ((h1.mul h2).mul h3).mul h4
    let C_β : ℝ := M * Real.exp (lam ^ 2 / 2 * t * v_ε) * ‖ξ‖
    have hF_bd : ∀ β z, ‖F β z‖ ≤ C_β * |(φ : ℝ × ℝ → ℝ) z * fkSpaceTimeKernel α ε t x β z| :=
      fun β z ↦ by
      have hwick : |⟪whiteNoiseWickExpLp hW lam (timeSliceLp z.1 (ψLp β)), ξ⟫| ≤
          Real.exp (lam ^ 2 / 2 * t * v_ε) * ‖ξ‖ := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg ξ))
        rw [norm_whiteNoiseWickExpLp, mul_assoc (lam ^ 2 / 2) t v_ε]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) (norm_timeSliceLp_le z.1 (ψLp β)) 2).trans_eq
            (norm_sq_fkSpaceTimeKernelLp hε α ht0.le x β)) (by positivity))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      calc |z₀ _| * |(φ : ℝ × ℝ → ℝ) z| * |fkSpaceTimeKernel α ε t x β z| * |⟪_, ξ⟫|
          = (|z₀ _| * |⟪_, ξ⟫|) * |(φ : ℝ × ℝ → ℝ) z * fkSpaceTimeKernel α ε t x β z| := by
              rw [abs_mul]; ring
        _ ≤ C_β * |(φ : ℝ × ℝ → ℝ) z * fkSpaceTimeKernel α ε t x β z| := by
            dsimp only [C_β]; rw [mul_assoc M]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hz₀ _) hwick (abs_nonneg _) hM0) (abs_nonneg _)
    have hF_int : Integrable (Function.uncurry F)
        (stdWienerInfinitePi.prod posHalfLineSpaceTimeMeasure) := by
      rw [integrable_prod_iff hF_str.aestronglyMeasurable]
      refine ⟨.of_forall fun β ↦ (((Lp.memLp φ).integrable_mul
          (memLp_fkSpaceTimeKernel hε α t x β)).norm.const_mul C_β).mono'
          (hF_str.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (.of_forall (hF_bd β)), ?_⟩
      refine (integrable_const (C_β * (‖φ‖ * Real.sqrt (t * v_ε)))).mono'
        hF_str.norm.integral_prod_right.aestronglyMeasurable (.of_forall fun β ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (((Lp.memLp φ).integrable_mul (memLp_fkSpaceTimeKernel hε α t x β)).norm.const_mul C_β)
        (.of_forall (hF_bd β))).trans ?_
      rw [integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∫ z, |(φ : ℝ × ℝ → ℝ) z * fkSpaceTimeKernel α ε t x β z| ∂posHalfLineSpaceTimeMeasure
          = ∫ z, ‖(φ : ℝ × ℝ → ℝ) z‖ * ‖(ψLp β : ℝ × ℝ → ℝ) z‖ ∂posHalfLineSpaceTimeMeasure :=
            integral_congr_ae ((memLp_fkSpaceTimeKernel hε α t x β).coeFn_toLp.symm.mono
              fun z hz ↦ by dsimp only; rw [hz, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul])
        _ ≤ ‖φ‖ * ‖ψLp β‖ := integral_norm_mul_norm_le φ (ψLp β)
        _ = ‖φ‖ * Real.sqrt (t * v_ε) := by
            rw [← Real.sqrt_sq (norm_nonneg (ψLp β)), norm_sq_fkSpaceTimeKernelLp hε α ht0.le x β]
    have hset_eq : (∫ z in Ioc 0 t ×ˢ (univ : Set ℝ), (∫ β, F β z ∂stdWienerInfinitePi)
          ∂posHalfLineSpaceTimeMeasure) =
        ∫ z, ∫ β, F β z ∂stdWienerInfinitePi ∂posHalfLineSpaceTimeMeasure :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [F, fkSpaceTimeKernel_of_not_mem α ε t x _ fun h ↦ hz ⟨h, mem_univ _⟩]
    rw [integral_integral_swap hF_int, ← hset_eq]
    refine setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ) ?_
    have hne_t : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, z.1 ≠ t := by
      have h1 : (volume.restrict (Ioi (0 : ℝ))) {t} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
      rw [ae_iff, show {z : ℝ × ℝ | ¬ z.1 ≠ t} = {t} ×ˢ (univ : Set ℝ) by ext z; simp [mem_prod],
        posHalfLineSpaceTimeMeasure_def, Measure.prod_prod, h1, zero_mul]
    filter_upwards [hne_t] with z hz_ne hz_mem
    have hpull : (∫ β, F β z ∂stdWienerInfinitePi) = (φ : ℝ × ℝ → ℝ) z *
        ∫ β, z₀ (x + Real.sqrt α * gluedWienerProcess (Real.toNNReal t) β) *
          fkSpaceTimeKernel α ε t x β (z.1, z.2) *
          ⟪whiteNoiseWickExpLp hW lam (timeSliceLp z.1 (ψLp β)), ξ⟫ ∂stdWienerInfinitePi := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [F]; ring)
    rw [hpull, integral_fk_weak_markov hW hα lam hε hz₀ hz_mem.1.1
      (lt_of_le_of_ne hz_mem.1.2 hz_ne) x z.2 ξ]

end MollifiedMildAndConvergence

end ProbabilityTheory.SheCore
