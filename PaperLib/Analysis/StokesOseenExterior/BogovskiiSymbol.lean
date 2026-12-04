module

public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Oscillatory Bogovskii Kernel and Uniform $L^\infty$ Fourier Symbol Estimate

This module defines the oscillatory singular kernel
$$F_{j,v}(z) := \psi(\|z\|)\,\frac{z_j}{\|z\|^3}\,e^{2\pi i \langle z / \|z\|, v \rangle}$$
on $\mathbb{R}^3$ and establishes the uniform $L^\infty$ bound
$$\|m_{j,k,v}(\zeta)\| = \|2\pi i \zeta_k \widehat{F_{j,v}}(\zeta)\| \le C_2 (1 + \|v\|)$$
together with real-valuedness $\overline{m_{j,k,v}(\zeta)} = m_{j,k,v}(\zeta)$, without spherical
coordinates: in polar coordinates on $\mathbb{R}^3$, the even cosine part is bounded via unit-ball
lifting and $\arctan$, and the odd sine part is bounded via Householder reflection on $S^2$ and 1D
integration by parts.

## Main declarations

* `TauCeti.PDE.bogovskiiOscKernel`: the oscillatory singular kernel $F_{j,v}$ on $\mathbb{R}^3$.
* `TauCeti.PDE.exists_even_radial_cutoff`: smooth even radial cutoff
  $\psi \in C_c^\infty(\mathbb{R})$ equal to $1$ on $[-R, R]$.
* `TauCeti.PDE.integrable_bogovskiiOscKernel`: $L^1(\mathbb{R}^3)$ integrability of $F_{j,v}$.
* `TauCeti.PDE.bogovskiiSymbol`: the Fourier multiplier symbol
  $m_{j,k,v}(\zeta) = 2\pi i \zeta_k \widehat{F_{j,v}}(\zeta)$.
* `TauCeti.PDE.bogovskiiSymbol_real`: real-valuedness of `bogovskiiSymbol`.
* `TauCeti.PDE.exists_norm_bogovskiiSymbol_le`: uniform $L^\infty$ bound
  $\|m_{j,k,v}(\zeta)\| \le C_2 (1 + \|v\|)$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real FourierTransform InnerProductSpace

/-! ### Oscillatory Kernel Definition and Basic Integrability -/

/-- The oscillatory Bogovskii singular kernel
$F_{j,v}(z) = \psi(\|z\|)\,(z_j / \|z\|^3)\,e^{2\pi i \langle z, v \rangle / \|z\|}$ on
$\mathbb{R}^3$ (taking the value $0$ at $z = 0$). -/
def bogovskiiOscKernel (ψ : ℝ → ℝ) (j : Fin 3) (v : Euclid3) (z : Euclid3) : ℂ :=
  ((ψ ‖z‖ * (z j / ‖z‖ ^ 3) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((⟪z, v⟫_ℝ / ‖z‖ : ℝ) : ℂ))

/-- Pointwise evaluation of `bogovskiiOscKernel`. -/
@[simp, grind =]
lemma bogovskiiOscKernel_apply (ψ : ℝ → ℝ) (j : Fin 3) (v z : Euclid3) :
    bogovskiiOscKernel ψ j v z =
      ((ψ ‖z‖ * (z j / ‖z‖ ^ 3) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((⟪z, v⟫_ℝ / ‖z‖ : ℝ) : ℂ)) := rfl

/-- The oscillatory kernel vanishes at the origin. -/
lemma bogovskiiOscKernel_zero (ψ : ℝ → ℝ) (j : Fin 3) (v : Euclid3) :
    bogovskiiOscKernel ψ j v 0 = 0 := by
  simp [bogovskiiOscKernel]

/-- Existence of an even smooth compactly supported radial cutoff $\psi \in C_c^\infty(\mathbb{R})$
equal to $1$ on $[-R, R]$ and supported in $[-2R, 2R]$. -/
theorem exists_even_radial_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ r : ℝ, ψ (-r) = ψ r) ∧
      (∀ r : ℝ, |r| ≤ R → ψ r = 1) ∧ tsupport ψ ⊆ Icc (-(2 * R)) (2 * R) := by
  let b : ContDiffBump (0 : ℝ) := ⟨R, 2 * R, hR, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun r ↦ b.neg r, fun r hr ↦ ?_, ?_⟩
  · exact b.one_of_mem_closedBall (by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hr)
  · rw [b.tsupport_eq]
    intro r hr
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hr
    exact hr

/-- Norm identity `‖exp (2πi t)‖ = 1` for real `t`. -/
lemma norm_exp_two_pi_I_mul_real (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_bogovskiiOscKernel_le (ψ : ℝ → ℝ) (j : Fin 3) (v z : Euclid3) :
    ‖bogovskiiOscKernel ψ j v z‖ ≤ |ψ ‖z‖| * ‖z‖ ^ (-2 : ℝ) := by
  rw [bogovskiiOscKernel_apply, norm_mul, norm_exp_two_pi_I_mul_real, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hj : |z j| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    rw [abs_div, abs_pow, abs_of_pos hpos,
      show ‖z‖ ^ (-2 : ℝ) = (‖z‖ ^ 2)⁻¹ by rw [Real.rpow_neg hpos.le]; norm_cast]
    have hdiv : |z j| / ‖z‖ ^ 3 ≤ (‖z‖ ^ 2)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hpos 3)]
      calc |z j| ≤ ‖z‖ := hj
        _ = (‖z‖ ^ 2)⁻¹ * ‖z‖ ^ 3 := by field_simp
    exact mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)

/-- For any continuous compactly supported radial cutoff $\psi : \mathbb{R} \to \mathbb{R}$, the
oscillatory kernel $F_{j,v}$ is integrable on $\mathbb{R}^3$. -/
theorem integrable_bogovskiiOscKernel {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) (j : Fin 3) (v : Euclid3) :
    Integrable (bogovskiiOscKernel ψ j v) volume := by
  obtain ⟨R, hRpos, hRsub⟩ : ∃ R > 0, tsupport ψ ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hψs.isBounded.subset_ball (0 : ℝ)
    exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      hR.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨M, hM⟩ := hψc.norm.bddAbove_range_of_hasCompactSupport hψs.norm
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM ⟨0, rfl⟩)
  have hball : IntegrableOn (fun z : Euclid3 ↦ M * ‖z‖ ^ (-2 : ℝ)) (ball 0 R) volume := by
    have hsing : IntegrableOn (fun z : Euclid3 ↦ ‖z‖ ^ (-2 : ℝ)) (ball 0 R) volume := by
      have hfin : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
      rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure Euclid3))
        (f := fun r : ℝ ↦ r ^ (-2 : ℝ)), hfin]
      refine IntegrableOn.congr_fun (f := fun _ : ℝ ↦ (1 : ℝ))
        (integrableOn_const (by simp : volume (Ioo (0 : ℝ) R) ≠ ⊤)) (fun y hy ↦ ?_)
        measurableSet_Ioo
      have hy0 : 0 < y := hy.1
      simp only [smul_eq_mul, show (3 : ℕ) - 1 = 2 by rfl,
        Real.rpow_neg hy0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    exact hsing.const_mul M
  have hdom :
      Integrable ((ball (0 : Euclid3) R).indicator (fun z ↦ M * ‖z‖ ^ (-2 : ℝ))) volume :=
    hball.integrable_indicator measurableSet_ball
  have hmeas : Measurable (bogovskiiOscKernel ψ j v) := by
    unfold bogovskiiOscKernel
    have hm1 : Measurable (fun z : Euclid3 ↦ ψ ‖z‖) :=
      hψc.measurable.comp continuous_norm.measurable
    have hm2 : Measurable (fun z : Euclid3 ↦ z j / ‖z‖ ^ 3) :=
      ((PiLp.continuous_apply 2 _ j).measurable).div (continuous_norm.measurable.pow_const 3)
    have hm3 : Measurable (fun z : Euclid3 ↦ ⟪z, v⟫_ℝ / ‖z‖) :=
      ((continuous_id.inner continuous_const).measurable).div continuous_norm.measurable
    exact (Complex.continuous_ofReal.measurable.comp (hm1.mul hm2)).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm3)))
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ ball (0 : Euclid3) R
  · rw [indicator_of_mem hz]
    refine (norm_bogovskiiOscKernel_le ψ j v z).trans ?_
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM ⟨‖z‖, rfl⟩)
      (Real.rpow_nonneg (norm_nonneg z) _)
  · rw [indicator_of_notMem hz]
    have hnot : ‖z‖ ∉ tsupport ψ := fun hmem ↦ by
      have := hRsub hmem
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] at this
      exact hz (mem_ball_zero_iff.mpr this)
    have h0 : ψ ‖z‖ = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [bogovskiiOscKernel, h0]

/-! ### Householder Reflection and Unit-Sphere Integral Helpers -/

/-- Householder reflection across the hyperplane orthogonal to a unit vector $w$. -/
private def householderReflection (w : Euclid3) (hw : ‖w‖ = 1) :
    Euclid3 ≃ₗᵢ[ℝ] Euclid3 :=
  let f : Euclid3 →ₗ[ℝ] Euclid3 :=
    { toFun := fun x ↦ x - (2 * ⟪x, w⟫_ℝ) • w
      map_add' := fun x y ↦ by simp only [inner_add_left, mul_add, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_sub, smul_smul]
        ring_nf }
  have hinv : f.comp f = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, f, LinearMap.coe_mk, AddHom.coe_mk,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real, hww, mul_one]
    have hlin :
        x - (2 * ⟪x, w⟫_ℝ) • w - (2 * (⟪x, w⟫_ℝ - 2 * ⟪x, w⟫_ℝ)) • w = x := by
      rw [sub_sub, ← add_smul]
      have : 2 * ⟪x, w⟫_ℝ + 2 * (⟪x, w⟫_ℝ - 2 * ⟪x, w⟫_ℝ) = 0 := by ring
      rw [this, zero_smul, sub_zero]
    exact hlin
  { toLinearEquiv := LinearEquiv.ofLinearMap f f hinv hinv
    norm_map' := fun x ↦ by
      change ‖x - (2 * ⟪x, w⟫_ℝ) • w‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
        Real.norm_eq_abs, hw, mul_one, sq_abs, inner_smul_right]
      ring }

private lemma householderReflection_apply (w : Euclid3) (hw : ‖w‖ = 1) (x : Euclid3) :
    householderReflection w hw x = x - (2 * ⟪x, w⟫_ℝ) • w := rfl

private lemma exists_lie_map_e0_eq (dir : Euclid3) (hdir : ‖dir‖ = 1) :
    ∃ U : Euclid3 ≃ₗᵢ[ℝ] Euclid3, U (EuclideanSpace.single 0 1) = dir := by
  let e0 : Euclid3 := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  by_cases h : e0 = dir
  · exact ⟨LinearIsometryEquiv.refl ℝ Euclid3, by simpa [e0] using h⟩
  · have hne : e0 - dir ≠ 0 := sub_ne_zero.mpr h
    have hnorm_pos : 0 < ‖e0 - dir‖ := norm_pos_iff.mpr hne
    let w : Euclid3 := ‖e0 - dir‖⁻¹ • (e0 - dir)
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    refine ⟨householderReflection w hw, ?_⟩
    rw [householderReflection_apply]
    have hsq : ‖e0 - dir‖ ^ 2 = 2 * (1 - ⟪e0, dir⟫_ℝ) := by
      rw [norm_sub_sq_real, he0, hdir]; ring
    have hinner : ⟪e0, e0 - dir⟫_ℝ = 1 - ⟪e0, dir⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he0, one_pow]
    have hcoeff : 2 * ⟪e0, w⟫_ℝ * ‖e0 - dir‖⁻¹ = 1 := by
      simp only [w, inner_smul_right, hinner]
      have h2 : ‖e0 - dir‖ ≠ 0 := hnorm_pos.ne'
      have hsq' : 2 * (1 - ⟪e0, dir⟫_ℝ) = ‖e0 - dir‖ ^ 2 := hsq.symm
      calc 2 * (‖e0 - dir‖⁻¹ * (1 - ⟪e0, dir⟫_ℝ)) * ‖e0 - dir‖⁻¹
          = (2 * (1 - ⟪e0, dir⟫_ℝ)) / ‖e0 - dir‖ ^ 2 := by ring
        _ = ‖e0 - dir‖ ^ 2 / ‖e0 - dir‖ ^ 2 := by rw [hsq']
        _ = 1 := div_self (pow_ne_zero 2 h2)
    calc e0 - (2 * ⟪e0, w⟫_ℝ) • w
        = e0 - (2 * ⟪e0, w⟫_ℝ * ‖e0 - dir‖⁻¹) • (e0 - dir) := by rw [smul_smul]
      _ = e0 - (1 : ℝ) • (e0 - dir) := by rw [hcoeff]
      _ = dir := by simp

private lemma integral_toSphere_lorentzian_le (lam : ℝ) (hlam : 0 < lam) (dir : Euclid3)
    (hdir : ‖dir‖ = 1) :
    ∫ θ : sphere (0 : Euclid3) 1, lam / (1 + (lam * ⟪(θ : Euclid3), dir⟫_ℝ) ^ 2)
        ∂(volume : Measure Euclid3).toSphere ≤ 12 * Real.pi := by
  have hfin : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
  have hcont_f : Continuous (fun x : Euclid3 ↦ lam / (1 + (lam * ⟪x, dir⟫_ℝ) ^ 2)) := by
    fun_prop (disch := intro _; positivity)
  have hball_int : IntegrableOn (fun x : Euclid3 ↦ lam / (1 + (lam * ⟪x, dir⟫_ℝ) ^ 2))
      (ball (0 : Euclid3) 1) volume :=
    hcont_f.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
      |>.mono_set ball_subset_closedBall
  -- Compare sphere integral to ball integral via r ∈ (0, 1)
  have h1 : (1 / 3 : ℝ) * ∫ θ : sphere (0 : Euclid3) 1,
        lam / (1 + (lam * ⟪(θ : Euclid3), dir⟫_ℝ) ^ 2)
        ∂(volume : Measure Euclid3).toSphere ≤
      ∫ x in ball (0 : Euclid3) 1, lam / (1 + (lam * ⟪x, dir⟫_ℝ) ^ 2) := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hball_int, hfin]
    have hr2 : ∫ s in Ioo (0 : ℝ) 1, s ^ 2 = 1 / 3 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      norm_num
    have hconst_int : (1 / 3 : ℝ) * ∫ θ : sphere (0 : Euclid3) 1,
          lam / (1 + (lam * ⟪(θ : Euclid3), dir⟫_ℝ) ^ 2)
          ∂(volume : Measure Euclid3).toSphere =
        ∫ s in Ioo (0 : ℝ) 1, s ^ 2 * ∫ θ : sphere (0 : Euclid3) 1,
          lam / (1 + (lam * ⟪(θ : Euclid3), dir⟫_ℝ) ^ 2)
          ∂(volume : Measure Euclid3).toSphere := by
      rw [integral_mul_const, hr2]
    rw [hconst_int]
    have hintL : IntegrableOn (fun s : ℝ ↦ s ^ 2 * ∫ θ : sphere (0 : Euclid3) 1,
          lam / (1 + (lam * ⟪(θ : Euclid3), dir⟫_ℝ) ^ 2)
          ∂(volume : Measure Euclid3).toSphere)
        (Ioo 0 1) :=
      ((continuous_pow 2).mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hintR : IntegrableOn (fun s : ℝ ↦ s ^ (3 - 1) • ∫ θ : sphere (0 : Euclid3) 1,
          lam / (1 + (lam * ⟪s • (θ : Euclid3), dir⟫_ℝ) ^ 2)
          ∂(volume : Measure Euclid3).toSphere)
        (Ioo 0 1) := by
      have hc : ContinuousOn (fun s : ℝ ↦ ∫ θ : sphere (0 : Euclid3) 1,
            lam / (1 + (lam * ⟪s • (θ : Euclid3), dir⟫_ℝ) ^ 2)
            ∂(volume : Measure Euclid3).toSphere)
          (Icc 0 1) := hcont_f.continuousOn.integral_toSphere_smul
      exact (((continuous_pow 2).continuousOn).smul hc).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    refine setIntegral_mono_on hintL hintR measurableSet_Ioo fun s hs ↦ ?_
    simp only [show (3 : ℕ) - 1 = 2 by rfl, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
    have hc1 : Continuous (fun θ : sphere (0 : Euclid3) 1 ↦
        lam / (1 + (lam * ⟪(θ : Euclid3), dir⟫_ℝ) ^ 2)) := by
      fun_prop (disch := intro _; positivity)
    have hc2 : Continuous (fun θ : sphere (0 : Euclid3) 1 ↦
        lam / (1 + (lam * ⟪s • (θ : Euclid3), dir⟫_ℝ) ^ 2)) := by
      fun_prop (disch := intro _; positivity)
    refine integral_mono
      (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun θ ↦ ?_
    refine div_le_div_of_nonneg_left hlam.le (by positivity) ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    have hsq :
        (lam * (s * ⟪(θ : Euclid3), dir⟫_ℝ)) ^ 2 ≤
          (lam * ⟪(θ : Euclid3), dir⟫_ℝ) ^ 2 := by
      have : (lam * (s * ⟪(θ : Euclid3), dir⟫_ℝ)) ^ 2 =
          s ^ 2 * (lam * ⟪(θ : Euclid3), dir⟫_ℝ) ^ 2 := by ring
      rw [this]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hs.1, hs.2])
    linarith
  -- Rotate dir to e0 and bound the unit ball integral by [-1, 1]³
  obtain ⟨U, hU⟩ := exists_lie_map_e0_eq dir hdir
  have hrot : ∫ x in ball (0 : Euclid3) 1, lam / (1 + (lam * ⟪x, dir⟫_ℝ) ^ 2) =
      ∫ x in ball (0 : Euclid3) 1, lam / (1 + (lam * x 0) ^ 2) := by
    have hmp := U.measurePreserving
    have himg : U ⁻¹' ball (0 : Euclid3) 1 = ball (0 : Euclid3) 1 := by
      ext x; simp
    rw [← hmp.setIntegral_preimage_emb U.toHomeomorph.toMeasurableEquiv.measurableEmbedding, himg]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    have hinner : ⟪U x, dir⟫_ℝ = x 0 := by
      rw [← hU, U.inner_map_map, EuclideanSpace.inner_single_right]
      simp
    rw [hinner]
  -- Bound ball 0 1 by cube [-1, 1]³
  let cube : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 ↦ Icc (-1 : ℝ) 1)
  have hcube_int :
      IntegrableOn (fun y : Fin 3 → ℝ ↦ lam / (1 + (lam * y 0) ^ 2)) cube volume := by
    have hc : Continuous (fun y : Fin 3 → ℝ ↦ lam / (1 + (lam * y 0) ^ 2)) := by
      fun_prop (disch := intro _; positivity)
    exact hc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hball_le_cube : ∫ x in ball (0 : Euclid3) 1, lam / (1 + (lam * x 0) ^ 2) ≤
      ∫ y in cube, lam / (1 + (lam * y 0) ^ 2) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 3)
    let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    have hsub : e ⁻¹' ball (0 : Euclid3) 1 ⊆ cube := by
      intro y hy i _
      rw [mem_preimage, mem_ball_zero_iff] at hy
      have hi : |y i| ≤ 1 := by
        calc |y i| = ‖(e y) i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖e y‖ := PiLp.norm_apply_le (e y) i
          _ ≤ 1 := hy.le
      exact abs_le.mp hi
    have hpre : ∫ x in ball (0 : Euclid3) 1, lam / (1 + (lam * x 0) ^ 2) =
        ∫ y in e ⁻¹' ball (0 : Euclid3) 1, lam / (1 + (lam * y 0) ^ 2) := by
      rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding]
      rfl
    rw [hpre]
    exact setIntegral_mono_set hcube_int (ae_of_all _ fun _ ↦ by positivity)
      (Eventually.of_forall hsub)
  -- Evaluate the cube integral = 4 * ∫_{-1}^1 lam / (1 + (lam * t)^2) dt ≤ 4 * π
  have hcube_val : ∫ y in cube, lam / (1 + (lam * y 0) ^ 2) ≤ 4 * Real.pi := by
    have hprod : ∫ y in cube, lam / (1 + (lam * y 0) ^ 2) =
        (∫ t in Icc (-1 : ℝ) 1, lam / (1 + (lam * t) ^ 2)) *
        (∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ)) *
        (∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ)) := by
      let f : Fin 3 → ℝ → ℝ := fun i t ↦ if i = 0 then lam / (1 + (lam * t) ^ 2) else 1
      have hcube_meas : MeasurableSet cube :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      rw [← integral_indicator hcube_meas]
      have hind : ∀ y : Fin 3 → ℝ,
          cube.indicator (fun y ↦ lam / (1 + (lam * y 0) ^ 2)) y =
            ∏ i : Fin 3, (Icc (-1 : ℝ) 1).indicator (f i) (y i) := by
        intro y
        by_cases hy : y ∈ cube
        · rw [indicator_of_mem hy]
          have hyi : ∀ i : Fin 3, y i ∈ Icc (-1 : ℝ) 1 := fun i ↦ hy i (mem_univ i)
          simp [f, indicator_of_mem (hyi _)]
        · rw [indicator_of_notMem hy]
          simp only [cube, mem_univ_pi, not_forall] at hy
          obtain ⟨i, hi⟩ := hy
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
      simp_rw [hind]
      rw [integral_fintype_prod_volume_eq_prod]
      simp_rw [integral_indicator measurableSet_Icc]
      simp [Fin.prod_univ_three, f, mul_assoc]
    have hIcc1 : ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) = 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    have harctan : ∫ t in Icc (-1 : ℝ) 1, lam / (1 + (lam * t) ^ 2) ≤ Real.pi := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt (fun s ↦ Real.arctan (lam * s)) (lam / (1 + (lam * t) ^ 2)) t := by
        intro t _
        have h1 := Real.hasDerivAt_arctan (lam * t)
        have h2 : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
          simpa using (hasDerivAt_id t).const_mul lam
        have h3 :
            HasDerivAt (fun s ↦ Real.arctan (lam * s)) (1 / (1 + (lam * t) ^ 2) * lam) t :=
          h1.comp t h2
        convert h3 using 1
        ring
      have hint : IntervalIntegrable (fun t ↦ lam / (1 + (lam * t) ^ 2)) volume (-1) 1 := by
        have hc : Continuous (fun t : ℝ ↦ lam / (1 + (lam * t) ^ 2)) := by
          fun_prop (disch := intro _; positivity)
        exact hc.intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      linarith [Real.arctan_lt_pi_div_two (lam * 1), Real.neg_pi_div_two_lt_arctan (lam * -1)]
    rw [hprod, hIcc1]
    nlinarith
  linarith [h1, hrot, hball_le_cube, hcube_val]

private lemma norm_cexp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) -
      Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  have hbd : ∀ t : ℝ,
      ‖fderiv ℝ (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) t‖ ≤ 1 := by
    intro t
    rw [← norm_deriv_eq_norm_fderiv, (hd t).deriv, norm_mul, Complex.norm_I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun t _ ↦ (hd t).differentiableAt)
      (fun t _ ↦ hbd t) (mem_univ b) (mem_univ a)

/-! ### Multiplier Symbol Properties and Uniform $L^2$ Bound -/

/-- Fourier multiplier symbol $m_{j,k,v}(\zeta) = 2\pi i \zeta_k \widehat{F_{j,v}}(\zeta)$. -/
def bogovskiiSymbol (ψ : ℝ → ℝ) (j k : Fin 3) (v ζ : Euclid3) : ℂ :=
  (2 * Real.pi * Complex.I * (ζ k : ℂ)) * 𝓕 (bogovskiiOscKernel ψ j v) ζ

/-- Pointwise evaluation of `bogovskiiSymbol`. -/
lemma bogovskiiSymbol_apply (ψ : ℝ → ℝ) (j k : Fin 3) (v ζ : Euclid3) :
    bogovskiiSymbol ψ j k v ζ =
      (2 * Real.pi * Complex.I * (ζ k : ℂ)) * 𝓕 (bogovskiiOscKernel ψ j v) ζ := rfl

/-- The oscillatory Fourier multiplier symbol $m_{j,k,v}(\zeta)$ is real-valued, making the
associated $L^2$ Fourier multiplier self-adjoint. -/
lemma bogovskiiSymbol_real {ψ : ℝ → ℝ} (j k : Fin 3) (v ζ : Euclid3) :
    star (bogovskiiSymbol ψ j k v ζ) = bogovskiiSymbol ψ j k v ζ := by
  have hkern_neg : ∀ z : Euclid3,
      starRingEnd ℂ (bogovskiiOscKernel ψ j v (-z)) = -bogovskiiOscKernel ψ j v z := by
    intro z
    rw [bogovskiiOscKernel_apply, bogovskiiOscKernel_apply]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, norm_neg,
      PiLp.neg_apply, neg_div, mul_neg, inner_neg_left, ← Complex.exp_conj]
    have hexp :
        -(2 * (Real.pi : ℂ) * Complex.I) * ((-(⟪z, v⟫_ℝ / ‖z‖) : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((⟪z, v⟫_ℝ / ‖z‖ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp]
    push_cast
    ring
  have hf_conj :
      star (𝓕 (bogovskiiOscKernel ψ j v) ζ) = -𝓕 (bogovskiiOscKernel ψ j v) ζ := by
    rw [Real.fourier_eq', Complex.star_def, ← integral_conj]
    rw [← integral_neg_eq_self]
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_left, hkern_neg z,
      Complex.conj_ofReal, Complex.conj_I]
    have hexp :
        ((-2 * Real.pi * -⟪z, ζ⟫_ℝ : ℝ) : ℂ) * -Complex.I =
          ((-2 * Real.pi * ⟪z, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp]
    ring
  rw [bogovskiiSymbol, star_mul', hf_conj]
  have h1 : star (2 * (Real.pi : ℂ) * Complex.I * (ζ k : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (ζ k : ℂ)) := by
    simp only [Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h1]
  ring

private lemma bogovskii_cos_sphere_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : HasCompactSupport ψ) (hψe : ∀ r : ℝ, ψ (-r) = ψ r)
    {C_f : ℝ}
    (hC_f : ∀ ξ : ℝ, (1 + ‖ξ‖) ^ 2 * ‖𝓕 (fun r : ℝ ↦ (ψ r : ℂ)) ξ‖ ≤ C_f)
    {lam : ℝ} (hlam : 0 < lam) {dir₀ : Euclid3} (hdir₀ : ‖dir₀‖ = 1)
    {g : sphere (0 : Euclid3) 1 → ℂ} (hg_cont : Continuous g) (hg_le : ∀ θ, ‖g θ‖ ≤ 1)
    (hC_cont : Continuous fun t : ℝ ↦
      ∫ u in Ioi (0 : ℝ), ψ (u / lam) * Real.cos (2 * Real.pi * u * t)) :
    ‖∫ θ : sphere (0 : Euclid3) 1,
        g θ * ((∫ u in Ioi (0 : ℝ), ψ (u / lam) *
          Real.cos (2 * Real.pi * u * ⟪(θ : Euclid3), dir₀⟫_ℝ) : ℝ) : ℂ)
        ∂(volume : Measure Euclid3).toSphere‖ ≤ 6 * Real.pi * C_f := by
  have hC_f0 : 0 ≤ C_f :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (hC_f 0)
  let C_int : ℝ → ℝ := fun t ↦
    ∫ u in Ioi (0 : ℝ), ψ (u / lam) * Real.cos (2 * Real.pi * u * t)
  have hC_bound : ∀ t : ℝ, |C_int t| ≤ (C_f / 2) * (lam / (1 + (lam * t) ^ 2)) := by
    intro t
    have hscale :
        C_int t = lam * ∫ r in Ioi (0 : ℝ), ψ r * Real.cos (2 * Real.pi * r * (lam * t)) := by
      have hs := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ ψ (u / lam) * Real.cos (2 * Real.pi * u * t)) 0 hlam
      simp only [mul_zero, smul_eq_mul] at hs
      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hlam.ne'] at hs
      rw [show C_int t = ∫ u in Ioi (0 : ℝ), ψ (u / lam) * Real.cos (2 * Real.pi * u * t)
          from rfl, hs]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [mul_div_cancel_left₀ _ hlam.ne']
      ring_nf
    have heven : 2 * ∫ r in Ioi (0 : ℝ), ψ r * Real.cos (2 * Real.pi * r * (lam * t)) =
        ∫ r : ℝ, ψ r * Real.cos (2 * Real.pi * r * (lam * t)) := by
      have hint_all :
          Integrable (fun r : ℝ ↦ ψ r * Real.cos (2 * Real.pi * r * (lam * t))) volume := by
        have hc : Continuous (fun r : ℝ ↦ ψ r * Real.cos (2 * Real.pi * r * (lam * t))) := by
          have := hψ.continuous; fun_prop
        exact hc.integrable_of_hasCompactSupport hψs.mul_right
      have hneg : ∫ r in Iio (0 : ℝ), ψ r * Real.cos (2 * Real.pi * r * (lam * t)) =
          ∫ r in Ioi (0 : ℝ), ψ r * Real.cos (2 * Real.pi * r * (lam * t)) := by
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
          ext r; simp
        rw [← hpre]
        have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun r ↦ ψ (-r) * Real.cos (2 * Real.pi * (-r) * (lam * t))) (Ioi (0 : ℝ))
        have hlhs : ∫ r in (MeasurableEquiv.neg ℝ) ⁻¹' Ioi (0 : ℝ),
              ψ r * Real.cos (2 * Real.pi * r * (lam * t)) =
            ∫ r in (MeasurableEquiv.neg ℝ) ⁻¹' Ioi (0 : ℝ),
              ψ (-(-r)) * Real.cos (2 * Real.pi * (-(-r)) * (lam * t)) := by
          simp only [neg_neg]
        rw [hlhs]
        exact hcomp.trans (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
          rw [hψe r,
            show 2 * Real.pi * (-r) * (lam * t) = -(2 * Real.pi * r * (lam * t)) by ring,
            Real.cos_neg])
      have hsplit_R : ∫ r : ℝ, ψ r * Real.cos (2 * Real.pi * r * (lam * t)) =
          (∫ r in Iio (0 : ℝ), ψ r * Real.cos (2 * Real.pi * r * (lam * t))) +
            ∫ r in Ioi (0 : ℝ), ψ r * Real.cos (2 * Real.pi * r * (lam * t)) := by
        rw [← integral_Iic_eq_integral_Iio,
          intervalIntegral.integral_Iic_add_Ioi hint_all.integrableOn hint_all.integrableOn]
      linarith
    have hre : ∫ r : ℝ, ψ r * Real.cos (2 * Real.pi * r * (lam * t)) =
        (𝓕 (fun r : ℝ ↦ (ψ r : ℂ)) (lam * t)).re := by
      rw [Real.fourier_eq']
      have hint_c : Integrable (fun r : ℝ ↦
          Complex.exp (((-2 * Real.pi * ⟪r, lam * t⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            (ψ r : ℂ)) volume := by
        have hc : Continuous (fun r : ℝ ↦
            Complex.exp (((-2 * Real.pi * ⟪r, lam * t⟫_ℝ : ℝ) : ℂ) * Complex.I) •
              (ψ r : ℂ)) := by
          have := hψ.continuous; fun_prop
        have hsupp : HasCompactSupport (fun r : ℝ ↦
            Complex.exp (((-2 * Real.pi * ⟪r, lam * t⟫_ℝ : ℝ) : ℂ) * Complex.I) •
              (ψ r : ℂ)) :=
          HasCompactSupport.of_support_subset_isCompact hψs.isCompact fun r hr ↦
            subset_tsupport ψ (by
              rw [Function.mem_support] at hr ⊢
              contrapose hr
              simp [hr])
        exact hc.integrable_of_hasCompactSupport hsupp
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      simp only [Complex.reCLM_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [Complex.exp_mul_I]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, mul_one]
      have : -2 * Real.pi * (lam * t * r) = -(2 * Real.pi * r * (lam * t)) := by ring
      rw [this, Real.cos_neg]; ring
    have hdecay :
        ‖𝓕 (fun r : ℝ ↦ (ψ r : ℂ)) (lam * t)‖ ≤ C_f / (1 + (lam * t) ^ 2) := by
      have hd := hC_f (lam * t)
      have hsq : 1 + (lam * t) ^ 2 ≤ (1 + ‖lam * t‖) ^ 2 := by
        rw [Real.norm_eq_abs]; nlinarith [sq_abs (lam * t), abs_nonneg (lam * t)]
      rw [le_div_iff₀ (by positivity)]
      calc ‖𝓕 (fun r : ℝ ↦ (ψ r : ℂ)) (lam * t)‖ * (1 + (lam * t) ^ 2)
          = (1 + (lam * t) ^ 2) *
              ‖𝓕 (fun r : ℝ ↦ (ψ r : ℂ)) (lam * t)‖ := mul_comm _ _
        _ ≤ (1 + ‖lam * t‖) ^ 2 *
              ‖𝓕 (fun r : ℝ ↦ (ψ r : ℂ)) (lam * t)‖ := by gcongr
        _ ≤ C_f := hd
    rw [hscale, abs_mul, abs_of_pos hlam]
    have hhalf : |∫ r in Ioi (0 : ℝ), ψ r * Real.cos (2 * Real.pi * r * (lam * t))| ≤
        (1 / 2 : ℝ) * ‖𝓕 (fun r : ℝ ↦ (ψ r : ℂ)) (lam * t)‖ := by
      have : ∫ r in Ioi (0 : ℝ), ψ r * Real.cos (2 * Real.pi * r * (lam * t)) =
          (1 / 2 : ℝ) * (𝓕 (fun r : ℝ ↦ (ψ r : ℂ)) (lam * t)).re := by linarith
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    calc lam * |∫ r in Ioi (0 : ℝ), ψ r * Real.cos (2 * Real.pi * r * (lam * t))|
        ≤ lam * ((1 / 2 : ℝ) * (C_f / (1 + (lam * t) ^ 2))) := by
            gcongr; exact hhalf.trans (by gcongr)
      _ = (C_f / 2) * (lam / (1 + (lam * t) ^ 2)) := by ring
  have hcont_lhs : Continuous (fun θ : sphere (0 : Euclid3) 1 ↦
      ‖g θ * (C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)‖) := by fun_prop
  have hcont_rhs : Continuous (fun θ : sphere (0 : Euclid3) 1 ↦
      (C_f / 2) * (lam / (1 + (lam * ⟪(θ : Euclid3), dir₀⟫_ℝ) ^ 2))) := by
    fun_prop (disch := intro _; positivity)
  calc ‖∫ θ : sphere (0 : Euclid3) 1, g θ * (C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
          ∂(volume : Measure Euclid3).toSphere‖
      ≤ ∫ θ : sphere (0 : Euclid3) 1,
          ‖g θ * (C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)‖
          ∂(volume : Measure Euclid3).toSphere := norm_integral_le_integral_norm _
    _ ≤ ∫ θ : sphere (0 : Euclid3) 1,
          (C_f / 2) * (lam / (1 + (lam * ⟪(θ : Euclid3), dir₀⟫_ℝ) ^ 2))
          ∂(volume : Measure Euclid3).toSphere := by
        refine integral_mono
          (hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun θ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg_le θ)).trans (hC_bound _)
    _ = (C_f / 2) * ∫ θ : sphere (0 : Euclid3) 1,
          lam / (1 + (lam * ⟪(θ : Euclid3), dir₀⟫_ℝ) ^ 2)
          ∂(volume : Measure Euclid3).toSphere := integral_const_mul _ _
    _ ≤ (C_f / 2) * (12 * Real.pi) :=
        mul_le_mul_of_nonneg_left
          (integral_toSphere_lorentzian_le lam hlam dir₀ hdir₀) (by positivity)
    _ = 6 * Real.pi * C_f := by ring

private lemma bogovskii_sin_sphere_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {R_ψ M₁ : ℝ} (hR_ψpos : 0 < R_ψ) (hψ_zero_ge : ∀ r : ℝ, R_ψ ≤ |r| → ψ r = 0)
    (hM₁ : M₁ ∈ upperBounds (range fun x : ℝ ↦ ‖deriv ψ x‖))
    {lam : ℝ} (hlam : 0 < lam) {dir₀ : Euclid3} (hdir₀ : ‖dir₀‖ = 1)
    (j : Fin 3) (v : Euclid3)
    (hS_eq_Icc : ∀ t : ℝ,
      (∫ u in Ioi (0 : ℝ), ψ (u / lam) * Real.sin (2 * Real.pi * u * t)) =
      ∫ u in (0 : ℝ)..(lam * R_ψ), ψ (u / lam) * Real.sin (2 * Real.pi * u * t))
    (hS_cont : Continuous fun t : ℝ ↦
      ∫ u in Ioi (0 : ℝ), ψ (u / lam) * Real.sin (2 * Real.pi * u * t)) :
    let g : sphere (0 : Euclid3) 1 → ℂ := fun θ ↦
      ((θ : Euclid3) j : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪(θ : Euclid3), v⟫_ℝ : ℂ))
    ‖∫ θ : sphere (0 : Euclid3) 1,
        g θ * ((∫ u in Ioi (0 : ℝ), ψ (u / lam) *
          Real.sin (2 * Real.pi * u * ⟪(θ : Euclid3), dir₀⟫_ℝ) : ℝ) : ℂ)
        ∂(volume : Measure Euclid3).toSphere‖ ≤
      ((|ψ 0| + M₁ * R_ψ) / (2 * Real.pi)) * (1 + 2 * Real.pi * ‖v‖) *
        (volume : Measure Euclid3).toSphere.real univ := by
  intro g
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg (deriv ψ 0)).trans (hM₁ ⟨0, rfl⟩)
  let C_sin : ℝ := (|ψ 0| + M₁ * R_ψ) / (2 * Real.pi)
  have hC_sin0 : 0 ≤ C_sin := by positivity
  let σ_area : ℝ := (volume : Measure Euclid3).toSphere.real univ
  let S_int : ℝ → ℝ := fun t ↦
    ∫ u in Ioi (0 : ℝ), ψ (u / lam) * Real.sin (2 * Real.pi * u * t)
  have hg_cont : Continuous g := by fun_prop
  have hS_odd : ∀ t : ℝ, S_int (-t) = -S_int t := fun t ↦ by
    dsimp only [S_int]
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show 2 * Real.pi * u * -t = -(2 * Real.pi * u * t) by ring, Real.sin_neg]; ring
  have hS_bound : ∀ t : ℝ, t ≠ 0 → |S_int t| ≤ C_sin / |t| := by
    intro t ht
    rw [show S_int t =
        ∫ u in (0 : ℝ)..(lam * R_ψ), ψ (u / lam) * Real.sin (2 * Real.pi * u * t)
        from hS_eq_Icc t]
    let u_fn : ℝ → ℝ := fun x ↦ ψ (x / lam)
    let u' : ℝ → ℝ := fun x ↦ deriv ψ (x / lam) / lam
    let v_fn : ℝ → ℝ := fun x ↦ -Real.cos (2 * Real.pi * x * t) / (2 * Real.pi * t)
    let v' : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x * t)
    have h2πt : 2 * Real.pi * t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
    have hu : ∀ x ∈ uIcc (0 : ℝ) (lam * R_ψ), HasDerivAt u_fn (u' x) x := fun x _ ↦ by
      have h1 : HasDerivAt ψ (deriv ψ (x / lam)) (x / lam) :=
        (hψ.differentiable (by simp) _).hasDerivAt
      have h2 : HasDerivAt (fun y : ℝ ↦ y / lam) (1 / lam) x := (hasDerivAt_id x).div_const lam
      have h3 := h1.comp x h2
      have heq : deriv ψ (x / lam) * (1 / lam) = u' x := by dsimp only [u']; ring
      rwa [heq] at h3
    have hv : ∀ x ∈ uIcc (0 : ℝ) (lam * R_ψ), HasDerivAt v_fn (v' x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y * t) (2 * Real.pi * 1 * t) x :=
        ((hasDerivAt_id x).const_mul (2 * Real.pi)).mul_const t
      have h2 := (Real.hasDerivAt_cos (2 * Real.pi * x * t)).comp x h1
      have h3 := h2.neg.div_const (2 * Real.pi * t)
      have hval : -(-Real.sin (2 * Real.pi * x * t) * (2 * Real.pi * 1 * t)) /
          (2 * Real.pi * t) = v' x := by
        dsimp only [v']
        field_simp [h2πt]
      rwa [hval] at h3
    have hu'_int : IntervalIntegrable u' volume 0 (lam * R_ψ) := by
      have hc : Continuous u' := by
        have := hψ.continuous_deriv (by simp); fun_prop
      exact hc.intervalIntegrable _ _
    have hv'_int : IntervalIntegrable v' volume 0 (lam * R_ψ) := by
      have hc : Continuous v' := by fun_prop
      exact hc.intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have htop0 : u_fn (lam * R_ψ) = 0 := by
      simp only [u_fn, mul_div_cancel_left₀ _ hlam.ne']
      exact hψ_zero_ge R_ψ (by rw [abs_of_pos hR_ψpos])
    have hv0 : v_fn 0 = -(1 / (2 * Real.pi * t)) := by
      dsimp only [v_fn]
      simp only [mul_zero, zero_mul, Real.cos_zero]
      ring
    have hrew : ∫ x in (0 : ℝ)..(lam * R_ψ), ψ (x / lam) * Real.sin (2 * Real.pi * x * t) =
        ψ 0 / (2 * Real.pi * t) - ∫ x in (0 : ℝ)..(lam * R_ψ), u' x * v_fn x := by
      change ∫ x in (0 : ℝ)..(lam * R_ψ), u_fn x * v' x = _
      rw [hibp, htop0, zero_mul, zero_sub, hv0]
      simp only [u_fn, zero_div]
      ring
    rw [hrew]
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hint_le : |∫ x in (0 : ℝ)..(lam * R_ψ), u' x * v_fn x| ≤
        (M₁ * R_ψ) / (2 * Real.pi * |t|) := by
      have hle : ‖∫ x in (0 : ℝ)..(lam * R_ψ), u' x * v_fn x‖ ≤
          (M₁ / (lam * (2 * Real.pi * |t|))) * |(lam * R_ψ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hu'_le : |u' x| ≤ M₁ / lam := by
          simp only [u', abs_div, abs_of_pos hlam]
          exact div_le_div_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hM₁ ⟨x / lam, rfl⟩) hlam.le
        have hv_le : |v_fn x| ≤ 1 / (2 * Real.pi * |t|) := by
          simp only [v_fn, abs_div, abs_neg, abs_mul, abs_of_pos h2pos, abs_of_pos Real.pi_pos]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
        calc |u' x| * |v_fn x|
            ≤ (M₁ / lam) * (1 / (2 * Real.pi * |t|)) :=
              mul_le_mul hu'_le hv_le (abs_nonneg _) (by positivity)
          _ = M₁ / (lam * (2 * Real.pi * |t|)) := by ring
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (mul_pos hlam hR_ψpos)] at hle
      calc |∫ x in (0 : ℝ)..(lam * R_ψ), u' x * v_fn x|
          ≤ M₁ / (lam * (2 * Real.pi * |t|)) * (lam * R_ψ) := hle
        _ = (M₁ * R_ψ) / (2 * Real.pi * |t|) := by field_simp
    calc |ψ 0 / (2 * Real.pi * t) - ∫ x in (0 : ℝ)..(lam * R_ψ), u' x * v_fn x|
        ≤ |ψ 0 / (2 * Real.pi * t)| + |∫ x in (0 : ℝ)..(lam * R_ψ), u' x * v_fn x| :=
          abs_sub _ _
      _ ≤ |ψ 0| / (2 * Real.pi * |t|) + (M₁ * R_ψ) / (2 * Real.pi * |t|) := by
          gcongr
          rw [abs_div, abs_mul, abs_mul, abs_of_pos h2pos, abs_of_pos Real.pi_pos]
      _ = C_sin / |t| := by simp only [C_sin]; field_simp
  let R := householderReflection dir₀ hdir₀
  let R_sph : sphere (0 : Euclid3) 1 → sphere (0 : Euclid3) 1 :=
    Subtype.map R fun x hx ↦ by simpa using hx
  have hR_mp : MeasurePreserving R_sph (volume : Measure Euclid3).toSphere
      (volume : Measure Euclid3).toSphere := by
    refine ⟨R.continuous.measurable.subtype_map _, ?_⟩
    rw [LinearIsometryEquiv.map_toSphere R (volume : Measure Euclid3), R.measurePreserving.map_eq]
  have hR_inner : ∀ θ : sphere (0 : Euclid3) 1,
      ⟪(R_sph θ : Euclid3), dir₀⟫_ℝ = -⟪(θ : Euclid3), dir₀⟫_ℝ := fun θ ↦ by
    change ⟪R (θ : Euclid3), dir₀⟫_ℝ = _
    rw [householderReflection_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hdir₀, one_pow, mul_one]; ring
  have hR_dist : ∀ θ : sphere (0 : Euclid3) 1,
      ‖(θ : Euclid3) - (R_sph θ : Euclid3)‖ =
        2 * |⟪(θ : Euclid3), dir₀⟫_ℝ| := fun θ ↦ by
    change ‖(θ : Euclid3) - R (θ : Euclid3)‖ = _
    rw [householderReflection_apply, sub_sub_cancel, norm_smul, Real.norm_eq_abs, hdir₀,
      mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hI_neg :
      ∫ θ : sphere (0 : Euclid3) 1, g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
        ∂(volume : Measure Euclid3).toSphere =
      -∫ θ : sphere (0 : Euclid3) 1,
          g (R_sph θ) * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
        ∂(volume : Measure Euclid3).toSphere := by
    have h1 :
        ∫ θ : sphere (0 : Euclid3) 1, g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
          ∂(volume : Measure Euclid3).toSphere =
        ∫ θ : sphere (0 : Euclid3) 1,
          g (R_sph θ) * (S_int ⟪(R_sph θ : Euclid3), dir₀⟫_ℝ : ℂ)
          ∂(volume : Measure Euclid3).toSphere := by
      let h_fn : sphere (0 : Euclid3) 1 → ℂ := fun θ ↦
        g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
      have hemb : MeasurableEmbedding R_sph :=
        (Homeomorph.mk
          { toFun := R_sph
            invFun := Subtype.map R.symm fun x hx ↦ by simpa using hx
            left_inv := fun θ ↦ Subtype.ext (R.symm_apply_apply _)
            right_inv := fun θ ↦ Subtype.ext (R.apply_symm_apply _) }
          (R.continuous.subtype_map fun _ hx ↦ by simpa using hx)
          (R.symm.continuous.subtype_map fun _ hx ↦ by simpa using hx)).measurableEmbedding
      exact (hR_mp.integral_comp hemb h_fn).symm
    rw [h1, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [hR_inner θ, hS_odd, Complex.ofReal_neg, mul_neg]
  have havg :
      (2 : ℂ) * ∫ θ : sphere (0 : Euclid3) 1,
          g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
        ∂(volume : Measure Euclid3).toSphere =
      ∫ θ : sphere (0 : Euclid3) 1,
        (g θ - g (R_sph θ)) * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
        ∂(volume : Measure Euclid3).toSphere := by
    have hR_cont : Continuous R_sph := R.continuous.subtype_map _
    have hc1 : Continuous (fun θ : sphere (0 : Euclid3) 1 ↦
        g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)) := by fun_prop
    have hc2 : Continuous (fun θ : sphere (0 : Euclid3) 1 ↦
        g (R_sph θ) * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)) := by fun_prop
    have hsub_int := integral_sub (μ := (volume : Measure Euclid3).toSphere)
      (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp_rw [← sub_mul] at hsub_int
    rw [hsub_int]
    have :
        ∫ θ : sphere (0 : Euclid3) 1,
            g (R_sph θ) * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
          ∂(volume : Measure Euclid3).toSphere =
        -∫ θ : sphere (0 : Euclid3) 1, g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
          ∂(volume : Measure Euclid3).toSphere := by
      rw [hI_neg, neg_neg]
    rw [this]; ring
  have hpt : ∀ θ : sphere (0 : Euclid3) 1,
      ‖(g θ - g (R_sph θ)) * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)‖ ≤
        2 * C_sin * (1 + 2 * Real.pi * ‖v‖) := by
    intro θ
    set t : ℝ := ⟪(θ : Euclid3), dir₀⟫_ℝ
    by_cases ht : t = 0
    · have hS0 : S_int 0 = 0 := by simp [S_int]
      rw [ht, hS0, Complex.ofReal_zero, mul_zero, norm_zero]
      positivity
    · have hlip :
          ‖g θ - g (R_sph θ)‖ ≤
            (1 + 2 * Real.pi * ‖v‖) * ‖(θ : Euclid3) - (R_sph θ : Euclid3)‖ := by
        set θ' : sphere (0 : Euclid3) 1 := R_sph θ
        have hdecomp : g θ - g θ' =
            ((((θ : Euclid3) j - (θ' : Euclid3) j : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (⟪(θ : Euclid3), v⟫_ℝ : ℂ))) +
            (((θ' : Euclid3) j : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * (⟪(θ : Euclid3), v⟫_ℝ : ℂ)) -
                Complex.exp
                  (2 * Real.pi * Complex.I * (⟪(θ' : Euclid3), v⟫_ℝ : ℂ)))) := by
          simp only [g, Complex.ofReal_sub]; ring
        rw [hdecomp]
        have hterm1 : ‖(((θ : Euclid3) j - (θ' : Euclid3) j : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (⟪(θ : Euclid3), v⟫_ℝ : ℂ))‖ ≤
            ‖(θ : Euclid3) - (θ' : Euclid3)‖ := by
          rw [norm_mul, norm_exp_two_pi_I_mul_real, mul_one, Complex.norm_real, Real.norm_eq_abs]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((θ : Euclid3) - (θ' : Euclid3)) j
        have hterm2 : ‖((θ' : Euclid3) j : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (⟪(θ : Euclid3), v⟫_ℝ : ℂ)) -
              Complex.exp (2 * Real.pi * Complex.I * (⟪(θ' : Euclid3), v⟫_ℝ : ℂ)))‖ ≤
            2 * Real.pi * ‖v‖ * ‖(θ : Euclid3) - (θ' : Euclid3)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hθ'j : |(θ' : Euclid3) j| ≤ 1 := by
            calc |(θ' : Euclid3) j| ≤ ‖(θ' : Euclid3)‖ := by
                    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ' : Euclid3) j
              _ = 1 := norm_eq_of_mem_sphere θ'
          have hexp_diff :
              ‖Complex.exp (2 * Real.pi * Complex.I * (⟪(θ : Euclid3), v⟫_ℝ : ℂ)) -
                Complex.exp (2 * Real.pi * Complex.I * (⟪(θ' : Euclid3), v⟫_ℝ : ℂ))‖ ≤
              2 * Real.pi * ‖v‖ * ‖(θ : Euclid3) - (θ' : Euclid3)‖ := by
            have hrew (x : Euclid3) :
                2 * (Real.pi : ℂ) * Complex.I * (⟪x, v⟫_ℝ : ℂ) =
                  ((2 * Real.pi * ⟪x, v⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hrew, hrew]
            refine (norm_cexp_I_sub_le _ _).trans ?_
            have hdiff :
                2 * Real.pi * ⟪(θ : Euclid3), v⟫_ℝ -
                  2 * Real.pi * ⟪(θ' : Euclid3), v⟫_ℝ =
                  2 * Real.pi * ⟪(θ : Euclid3) - (θ' : Euclid3), v⟫_ℝ := by
              rw [inner_sub_left]; ring
            rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            calc 2 * Real.pi * |⟪(θ : Euclid3) - (θ' : Euclid3), v⟫_ℝ|
                ≤ 2 * Real.pi * (‖(θ : Euclid3) - (θ' : Euclid3)‖ * ‖v‖) := by
                  gcongr; exact abs_real_inner_le_norm _ _
              _ = 2 * Real.pi * ‖v‖ * ‖(θ : Euclid3) - (θ' : Euclid3)‖ := by ring
          exact (mul_le_of_le_one_left (norm_nonneg _) hθ'j).trans hexp_diff
        exact (norm_add_le _ _).trans (by linarith)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖g θ - g (R_sph θ)‖ * |S_int t|
          ≤ ((1 + 2 * Real.pi * ‖v‖) * (2 * |t|)) * (C_sin / |t|) := by
            gcongr
            · exact hlip.trans_eq (by rw [hR_dist θ])
            · exact hS_bound t ht
        _ = 2 * C_sin * (1 + 2 * Real.pi * ‖v‖) := by
            have ht0 : |t| ≠ 0 := abs_ne_zero.mpr ht
            field_simp
  have h2le :
      2 * ‖∫ θ : sphere (0 : Euclid3) 1,
            g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
          ∂(volume : Measure Euclid3).toSphere‖ ≤
        2 * (C_sin * (1 + 2 * Real.pi * ‖v‖) * σ_area) := by
    have hnorm2 :
        ‖(2 : ℂ) * ∫ θ : sphere (0 : Euclid3) 1,
            g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
          ∂(volume : Measure Euclid3).toSphere‖ =
        2 * ‖∫ θ : sphere (0 : Euclid3) 1,
            g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
          ∂(volume : Measure Euclid3).toSphere‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    rw [← hnorm2, havg]
    have hR_cont : Continuous R_sph := R.continuous.subtype_map _
    have hnorm_cont : Continuous (fun θ : sphere (0 : Euclid3) 1 ↦
        ‖(g θ - g (R_sph θ)) * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)‖) := by fun_prop
    calc ‖∫ θ : sphere (0 : Euclid3) 1,
            (g θ - g (R_sph θ)) * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
            ∂(volume : Measure Euclid3).toSphere‖
        ≤ ∫ θ : sphere (0 : Euclid3) 1,
            ‖(g θ - g (R_sph θ)) * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)‖
            ∂(volume : Measure Euclid3).toSphere := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : sphere (0 : Euclid3) 1, (2 * C_sin * (1 + 2 * Real.pi * ‖v‖))
            ∂(volume : Measure Euclid3).toSphere :=
          integral_mono
            (hnorm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) hpt
      _ = 2 * (C_sin * (1 + 2 * Real.pi * ‖v‖) * σ_area) := by
          rw [integral_const, smul_eq_mul]; simp only [σ_area]; ring
  linarith

/-- Uniform $L^\infty$ bound $\|m_{j,k,v}(\zeta)\| \le C_2 (1 + \|v\|)$ for the oscillatory symbol,
proved via polar coordinates, unit-ball $\arctan$ lifting for the cosine part, and Householder
reflection on $S^2$ for the sine part. -/
theorem exists_norm_bogovskiiSymbol_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : HasCompactSupport ψ) (hψe : ∀ r : ℝ, ψ (-r) = ψ r) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (j k : Fin 3) (v ζ : Euclid3),
      ‖bogovskiiSymbol ψ j k v ζ‖ ≤ C₂ * (1 + ‖v‖) := by
  obtain ⟨C_f, hC_f⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le
    (f := fun r : ℝ ↦ (ψ r : ℂ)) (Complex.ofRealCLM.contDiff.comp hψ)
    (hψs.comp_left Complex.ofReal_zero) 2
  have hC_f0 : 0 ≤ C_f := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hC_f 0)
  obtain ⟨R_ψ, hR_ψpos, hR_ψsub⟩ : ∃ R > 0, tsupport ψ ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hψs.isBounded.subset_ball (0 : ℝ)
    exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      hR.trans (ball_subset_ball (le_max_left _ _))⟩
  have hψ_zero_ge : ∀ r : ℝ, R_ψ ≤ |r| → ψ r = 0 := fun r hr ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have := hR_ψsub hmem
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at this
      linarith
  obtain ⟨M₁, hM₁⟩ :=
    (hψ.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport (hψs.deriv).norm
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg (deriv ψ 0)).trans (hM₁ ⟨0, rfl⟩)
  let C_sin : ℝ := (|ψ 0| + M₁ * R_ψ) / (2 * Real.pi)
  have hC_sin0 : 0 ≤ C_sin := by positivity
  let σ_area : ℝ := (volume : Measure Euclid3).toSphere.real univ
  have hσ0 : 0 ≤ σ_area := measureReal_nonneg
  let C₂ : ℝ := max 1 (2 * Real.pi * (6 * Real.pi * C_f + C_sin * (1 + 2 * Real.pi) * σ_area))
  refine ⟨C₂, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j k v ζ ↦ ?_⟩
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp only [bogovskiiSymbol, PiLp.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
    positivity
  set lam : ℝ := ‖ζ‖
  have hlam : 0 < lam := norm_pos_iff.mpr hζ
  set dir₀ : Euclid3 := lam⁻¹ • ζ
  have hdir₀ : ‖dir₀‖ = 1 := by
    simp only [dir₀, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam]
    exact inv_mul_cancel₀ hlam.ne'
  have hζk : |ζ k| ≤ lam := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ k
  have hsym_le : ‖bogovskiiSymbol ψ j k v ζ‖ ≤
      2 * Real.pi * (lam * ‖𝓕 (bogovskiiOscKernel ψ j v) ζ‖) := by
    rw [bogovskiiSymbol, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one]
    have : 2 * Real.pi * |ζ k| * ‖𝓕 (bogovskiiOscKernel ψ j v) ζ‖ ≤
        2 * Real.pi * lam * ‖𝓕 (bogovskiiOscKernel ψ j v) ζ‖ := by gcongr
    linarith
  have hintF : Integrable (fun z : Euclid3 ↦
      Complex.exp (((-2 * Real.pi * ⟪z, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        bogovskiiOscKernel ψ j v z) volume := by
    have hF := integrable_bogovskiiOscKernel hψ.continuous hψs j v
    refine hF.norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have hc : Continuous (fun z : Euclid3 ↦
          Complex.exp (((-2 * Real.pi * ⟪z, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by fun_prop
      exact hc.aestronglyMeasurable.mul hF.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let g : sphere (0 : Euclid3) 1 → ℂ := fun θ ↦
    ((θ : Euclid3) j : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (⟪(θ : Euclid3), v⟫_ℝ : ℂ))
  let C_int : ℝ → ℝ := fun t ↦
    ∫ u in Ioi (0 : ℝ), ψ (u / lam) * Real.cos (2 * Real.pi * u * t)
  let S_int : ℝ → ℝ := fun t ↦
    ∫ u in Ioi (0 : ℝ), ψ (u / lam) * Real.sin (2 * Real.pi * u * t)
  have hpolar : (lam : ℂ) * 𝓕 (bogovskiiOscKernel ψ j v) ζ =
      ∫ θ : sphere (0 : Euclid3) 1, g θ * ((C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ) -
        Complex.I * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ))
        ∂(volume : Measure Euclid3).toSphere := by
    rw [Real.fourier_eq']
    simp_rw [smul_eq_mul]
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hintF, ← integral_const_mul]
    have hfin : Module.finrank ℝ Euclid3 = 3 := finrank_euclideanSpace_fin
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    have hθ1 : ‖(θ : Euclid3)‖ = 1 := norm_eq_of_mem_sphere θ
    have hray : (lam : ℂ) * ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ Euclid3 - 1) •
        (Complex.exp
            (((-2 * Real.pi * ⟪r • (θ : Euclid3), ζ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          bogovskiiOscKernel ψ j v (r • (θ : Euclid3))) =
        g θ * ((lam : ℂ) * ∫ r in Ioi (0 : ℝ), ((ψ r : ℝ) : ℂ) *
          Complex.exp (((-2 * Real.pi * (r * lam * ⟪(θ : Euclid3), dir₀⟫_ℝ) : ℝ) : ℂ) *
            Complex.I)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hrn : ‖r • (θ : Euclid3)‖ = r := by
        rw [norm_smul, hθ1, mul_one, Real.norm_of_nonneg hr.le]
      have hinner_ζ :
          ⟪r • (θ : Euclid3), ζ⟫_ℝ = r * lam * ⟪(θ : Euclid3), dir₀⟫_ℝ := by
        have hζeq : ζ = lam • dir₀ := by simp [dir₀, smul_smul, mul_inv_cancel₀ hlam.ne']
        conv_lhs => rw [hζeq]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      have hinner_v : ⟪r • (θ : Euclid3), v⟫_ℝ / r = ⟪(θ : Euclid3), v⟫_ℝ := by
        rw [inner_smul_left, RCLike.conj_to_real, mul_div_cancel_left₀ _ hr.ne']
      simp only [hfin, show (3 : ℕ) - 1 = 2 by rfl, bogovskiiOscKernel_apply, hrn, hinner_ζ,
        hinner_v, PiLp.smul_apply, smul_eq_mul, Complex.real_smul, g]
      have hrpow : (r : ℂ) ^ 2 * ((r * (θ : Euclid3) j / r ^ 3 : ℝ) : ℂ) =
          ((θ : Euclid3) j : ℂ) := by
        push_cast
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        field_simp
      set E₁ : ℂ := Complex.exp
        (((-2 * Real.pi * (r * lam * ⟪(θ : Euclid3), dir₀⟫_ℝ) : ℝ) : ℂ) * Complex.I)
      set E₂ : ℂ :=
        Complex.exp (2 * Real.pi * Complex.I * (⟪(θ : Euclid3), v⟫_ℝ : ℂ))
      calc (lam : ℂ) * (((r ^ 2 : ℝ) : ℂ) *
            (E₁ * (((ψ r * (r * (θ : Euclid3) j / r ^ 3) : ℝ) : ℂ) * E₂)))
          = (lam : ℂ) * ((ψ r : ℝ) : ℂ) *
              ((r : ℂ) ^ 2 * ((r * (θ : Euclid3) j / r ^ 3 : ℝ) : ℂ)) * E₁ * E₂ := by
              push_cast; ring
        _ = (lam : ℂ) * ((ψ r : ℝ) : ℂ) * ((θ : Euclid3) j : ℂ) * E₁ * E₂ := by
              rw [hrpow]
        _ = ((θ : Euclid3) j : ℂ) * E₂ *
              ((lam : ℂ) * (((ψ r : ℝ) : ℂ) * E₁)) := by ring
    dsimp only
    rw [hray]
    congr 1
    set t : ℝ := ⟪(θ : Euclid3), dir₀⟫_ℝ
    have hsub : (lam : ℂ) * ∫ r in Ioi (0 : ℝ), ((ψ r : ℝ) : ℂ) *
        Complex.exp (((-2 * Real.pi * (r * lam * t) : ℝ) : ℂ) * Complex.I) =
        ∫ u in Ioi (0 : ℝ), ((ψ (u / lam) : ℝ) : ℂ) *
          Complex.exp (((-2 * Real.pi * (u * t) : ℝ) : ℂ) * Complex.I) := by
      have hscale := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ ((ψ (u / lam) : ℝ) : ℂ) *
          Complex.exp (((-2 * Real.pi * (u * t) : ℝ) : ℂ) * Complex.I)) 0 hlam
      simp only [mul_zero, Complex.real_smul] at hscale
      have hrew : ∫ r in Ioi (0 : ℝ), ((ψ r : ℝ) : ℂ) *
            Complex.exp (((-2 * Real.pi * (r * lam * t) : ℝ) : ℂ) * Complex.I) =
          ∫ x in Ioi (0 : ℝ), ((ψ (lam * x / lam) : ℝ) : ℂ) *
            Complex.exp (((-2 * Real.pi * (lam * x * t) : ℝ) : ℂ) * Complex.I) :=
        setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
          rw [mul_div_cancel_left₀ _ hlam.ne', mul_comm lam r]
      rw [hrew, hscale, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hlam.ne',
        Complex.ofReal_one, one_mul]
    rw [hsub]
    have htrig : ∀ u : ℝ,
        ((ψ (u / lam) : ℝ) : ℂ) *
            Complex.exp (((-2 * Real.pi * (u * t) : ℝ) : ℂ) * Complex.I) =
          ((ψ (u / lam) * Real.cos (2 * Real.pi * u * t) : ℝ) : ℂ) -
            Complex.I * ((ψ (u / lam) * Real.sin (2 * Real.pi * u * t) : ℝ) : ℂ) := by
      intro u
      have he : -2 * Real.pi * (u * t) = -(2 * Real.pi * u * t) := by ring
      rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hsupp_div : HasCompactSupport (fun u : ℝ ↦ ψ (u / lam)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (lam * R_ψ))
        fun u hu ↦ by
          rw [Function.mem_support] at hu
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
          by_contra hgt
          have hge : R_ψ ≤ |u / lam| := by
            rw [abs_div, abs_of_pos hlam, le_div_iff₀ hlam]
            linarith [not_le.mp hgt]
          exact hu (hψ_zero_ge _ hge)
    have hint_cos : IntegrableOn (fun u : ℝ ↦ ψ (u / lam) * Real.cos (2 * Real.pi * u * t))
        (Ioi 0) volume := by
      have hc : Continuous (fun u : ℝ ↦ ψ (u / lam) * Real.cos (2 * Real.pi * u * t)) := by
        have := hψ.continuous; fun_prop
      exact (hc.integrable_of_hasCompactSupport hsupp_div.mul_right).integrableOn
    have hint_sin : IntegrableOn (fun u : ℝ ↦ ψ (u / lam) * Real.sin (2 * Real.pi * u * t))
        (Ioi 0) volume := by
      have hc : Continuous (fun u : ℝ ↦ ψ (u / lam) * Real.sin (2 * Real.pi * u * t)) := by
        have := hψ.continuous; fun_prop
      exact (hc.integrable_of_hasCompactSupport hsupp_div.mul_right).integrableOn
    have hint_cosC : IntegrableOn
        (fun u : ℝ ↦ ((ψ (u / lam) * Real.cos (2 * Real.pi * u * t) : ℝ) : ℂ))
        (Ioi 0) volume :=
      Complex.ofRealCLM.integrable_comp hint_cos
    have hint_sinC : IntegrableOn
        (fun u : ℝ ↦ Complex.I * ((ψ (u / lam) * Real.sin (2 * Real.pi * u * t) : ℝ) : ℂ))
        (Ioi 0) volume :=
      (Complex.ofRealCLM.integrable_comp hint_sin).const_mul Complex.I
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ htrig u),
      integral_sub hint_cosC hint_sinC, integral_const_mul]
    have hre_cos :
        ∫ a in Ioi (0 : ℝ), ((ψ (a / lam) * Real.cos (2 * Real.pi * a * t) : ℝ) : ℂ) =
        (C_int t : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_cos
    have hre_sin :
        ∫ a in Ioi (0 : ℝ), ((ψ (a / lam) * Real.sin (2 * Real.pi * a * t) : ℝ) : ℂ) =
        (S_int t : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_sin
    rw [hre_cos, hre_sin]
  have hC_eq_Icc : ∀ t : ℝ, C_int t =
      ∫ u in (0 : ℝ)..(lam * R_ψ), ψ (u / lam) * Real.cos (2 * Real.pi * u * t) := by
    intro t
    dsimp only [C_int]
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioo_subset_Ioi_self (ae_of_all _ fun u hu ↦ ?_)
    have hge : R_ψ ≤ |u / lam| := by
      have hu_ge : lam * R_ψ ≤ u := not_lt.mp fun hlt ↦ hu.2 ⟨hu.1, hlt⟩
      rw [abs_of_nonneg (div_nonneg (le_of_lt hu.1) hlam.le)]
      exact (le_div_iff₀ hlam).mpr (by linarith)
    simp [hψ_zero_ge _ hge]
  have hS_eq_Icc : ∀ t : ℝ, S_int t =
      ∫ u in (0 : ℝ)..(lam * R_ψ), ψ (u / lam) * Real.sin (2 * Real.pi * u * t) := by
    intro t
    dsimp only [S_int]
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioo_subset_Ioi_self (ae_of_all _ fun u hu ↦ ?_)
    have hge : R_ψ ≤ |u / lam| := by
      have hu_ge : lam * R_ψ ≤ u := not_lt.mp fun hlt ↦ hu.2 ⟨hu.1, hlt⟩
      rw [abs_of_nonneg (div_nonneg (le_of_lt hu.1) hlam.le)]
      exact (le_div_iff₀ hlam).mpr (by linarith)
    simp [hψ_zero_ge _ hge]
  obtain ⟨M₀, hM₀⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hψs.norm
  have hC_cont : Continuous C_int := by
    rw [funext hC_eq_Icc]
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ M₀)
      (fun t ↦ by
        have hc : Continuous (fun u : ℝ ↦ ψ (u / lam) * Real.cos (2 * Real.pi * u * t)) := by
          have := hψ.continuous; fun_prop
        exact hc.aestronglyMeasurable)
      (fun t ↦ ae_of_all _ fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |ψ (u / lam)| * |Real.cos (2 * Real.pi * u * t)|
            ≤ M₀ * 1 := mul_le_mul (by simpa [Real.norm_eq_abs] using hM₀ ⟨u / lam, rfl⟩)
              (Real.abs_cos_le_one _) (abs_nonneg _)
              ((norm_nonneg (ψ 0)).trans (hM₀ ⟨0, rfl⟩))
          _ = M₀ := mul_one _)
      intervalIntegrable_const
      (ae_of_all _ fun u _ ↦ by fun_prop)
  have hS_cont : Continuous S_int := by
    rw [funext hS_eq_Icc]
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ M₀)
      (fun t ↦ by
        have hc : Continuous (fun u : ℝ ↦ ψ (u / lam) * Real.sin (2 * Real.pi * u * t)) := by
          have := hψ.continuous; fun_prop
        exact hc.aestronglyMeasurable)
      (fun t ↦ ae_of_all _ fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |ψ (u / lam)| * |Real.sin (2 * Real.pi * u * t)|
            ≤ M₀ * 1 := mul_le_mul (by simpa [Real.norm_eq_abs] using hM₀ ⟨u / lam, rfl⟩)
              (Real.abs_sin_le_one _) (abs_nonneg _)
              ((norm_nonneg (ψ 0)).trans (hM₀ ⟨0, rfl⟩))
          _ = M₀ := mul_one _)
      intervalIntegrable_const
      (ae_of_all _ fun u _ ↦ by fun_prop)
  have hg_cont : Continuous g := by fun_prop
  have hg_le : ∀ θ : sphere (0 : Euclid3) 1, ‖g θ‖ ≤ 1 := fun θ ↦ by
    rw [norm_mul, norm_exp_two_pi_I_mul_real, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc |(θ : Euclid3) j| ≤ ‖(θ : Euclid3)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ : Euclid3) j
      _ = 1 := norm_eq_of_mem_sphere θ
  have hsplit_S2 :
      ∫ θ : sphere (0 : Euclid3) 1, g θ * ((C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ) -
        Complex.I * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ))
        ∂(volume : Measure Euclid3).toSphere =
      (∫ θ : sphere (0 : Euclid3) 1, g θ * (C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
        ∂(volume : Measure Euclid3).toSphere) -
      Complex.I * (∫ θ : sphere (0 : Euclid3) 1,
          g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
        ∂(volume : Measure Euclid3).toSphere) := by
    have hc1 : Continuous (fun θ : sphere (0 : Euclid3) 1 ↦
        g θ * (C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)) := by fun_prop
    have hc2 : Continuous (fun θ : sphere (0 : Euclid3) 1 ↦
        g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)) := by fun_prop
    have hsub_fn : (fun θ : sphere (0 : Euclid3) 1 ↦
          g θ * ((C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ) -
            Complex.I * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ))) =
        fun θ ↦ g θ * (C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ) -
          Complex.I * (g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)) := by
      ext θ; ring
    rw [hsub_fn,
      integral_sub (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _),
      integral_const_mul]
  have hcos_S2 :
      ‖∫ θ : sphere (0 : Euclid3) 1, g θ * (C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
        ∂(volume : Measure Euclid3).toSphere‖ ≤ 6 * Real.pi * C_f :=
    bogovskii_cos_sphere_bound hψ hψs hψe hC_f hlam hdir₀ hg_cont hg_le hC_cont
  have hsin_S2 :
      ‖∫ θ : sphere (0 : Euclid3) 1, g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
        ∂(volume : Measure Euclid3).toSphere‖ ≤
        C_sin * (1 + 2 * Real.pi * ‖v‖) * σ_area :=
    bogovskii_sin_sphere_bound hψ hR_ψpos hψ_zero_ge hM₁ hlam hdir₀ j v hS_eq_Icc hS_cont
  have hlamF : lam * ‖𝓕 (bogovskiiOscKernel ψ j v) ζ‖ ≤
      6 * Real.pi * C_f + C_sin * (1 + 2 * Real.pi * ‖v‖) * σ_area := by
    have hnorm_lam : ‖(lam : ℂ) * 𝓕 (bogovskiiOscKernel ψ j v) ζ‖ =
        lam * ‖𝓕 (bogovskiiOscKernel ψ j v) ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
    rw [← hnorm_lam, hpolar, hsplit_S2]
    calc ‖(∫ θ : sphere (0 : Euclid3) 1, g θ * (C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
            ∂(volume : Measure Euclid3).toSphere) -
          Complex.I * (∫ θ : sphere (0 : Euclid3) 1,
            g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
            ∂(volume : Measure Euclid3).toSphere)‖
        ≤ ‖∫ θ : sphere (0 : Euclid3) 1,
            g θ * (C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
            ∂(volume : Measure Euclid3).toSphere‖ +
          ‖Complex.I * ∫ θ : sphere (0 : Euclid3) 1,
            g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
            ∂(volume : Measure Euclid3).toSphere‖ := norm_sub_le _ _
      _ = ‖∫ θ : sphere (0 : Euclid3) 1, g θ * (C_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
            ∂(volume : Measure Euclid3).toSphere‖ +
          ‖∫ θ : sphere (0 : Euclid3) 1, g θ * (S_int ⟪(θ : Euclid3), dir₀⟫_ℝ : ℂ)
            ∂(volume : Measure Euclid3).toSphere‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 6 * Real.pi * C_f + C_sin * (1 + 2 * Real.pi * ‖v‖) * σ_area :=
          add_le_add hcos_S2 hsin_S2
  have hv_le : 1 + 2 * Real.pi * ‖v‖ ≤ (1 + 2 * Real.pi) * (1 + ‖v‖) := by
    nlinarith [Real.pi_pos, norm_nonneg v]
  have hcomb : 6 * Real.pi * C_f + C_sin * (1 + 2 * Real.pi * ‖v‖) * σ_area ≤
      (6 * Real.pi * C_f + C_sin * (1 + 2 * Real.pi) * σ_area) * (1 + ‖v‖) := by
    have h1 : 6 * Real.pi * C_f ≤ (6 * Real.pi * C_f) * (1 + ‖v‖) :=
      le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg v])
    have h2 : C_sin * (1 + 2 * Real.pi * ‖v‖) * σ_area ≤
        (C_sin * (1 + 2 * Real.pi) * σ_area) * (1 + ‖v‖) := by
      have : (C_sin * (1 + 2 * Real.pi) * σ_area) * (1 + ‖v‖) =
          C_sin * ((1 + 2 * Real.pi) * (1 + ‖v‖)) * σ_area := by ring
      rw [this]
      gcongr
    linarith
  calc ‖bogovskiiSymbol ψ j k v ζ‖
      ≤ 2 * Real.pi * (lam * ‖𝓕 (bogovskiiOscKernel ψ j v) ζ‖) := hsym_le
    _ ≤ 2 * Real.pi *
          ((6 * Real.pi * C_f + C_sin * (1 + 2 * Real.pi) * σ_area) * (1 + ‖v‖)) :=
        mul_le_mul_of_nonneg_left (hlamF.trans hcomb) (by positivity)
    _ = (2 * Real.pi *
          (6 * Real.pi * C_f + C_sin * (1 + 2 * Real.pi) * σ_area)) * (1 + ‖v‖) := by
        ring
    _ ≤ C₂ * (1 + ‖v‖) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end TauCeti.PDE
