/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianDistribution
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Self-Contained Radial Mollifier and Smooth $k$-Subharmonic Approximation

This module constructs a self-contained $C^\infty_c$ radial mollifier $\rho_h$ supported strictly
inside $B_h(0)$ and proves all smooth approximation properties for
$w_h := (\mathbf{1}_S \cdot w_{\mathbb{R}}) \star \rho_h$ when $w \in \Phi^k(\Omega)$:

* Global $C^\infty$ regularity (`contDiff_mollifyOnSet`);
* Local upper bounds (`mollifyOnSet_le_const_of_ae_le`);
* Layer-cake lower bound $w \le w_h$ (`le_mollifyOnSet_of_closedBall_subset`);
* Convolution Hessian formula (`hessianMatrix_convolution`);
* Preservation of $D^2 w_h \in \overline{\Gamma}_k$ (`hessianMatrix_mollifyOnSet_isKAdmissible`);
* Everywhere pointwise convergence $w_h(x_0) \to w(x_0)$ on $S^\circ$
  (`tendsto_mollifyOnSet_of_mem_interior`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal NNReal Matrix RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 3. Self-Contained Radial Mollifier and Smooth $k$-Subharmonic Approximation -/

section RadialMollifier

variable {N : ℕ}

/-- Unnormalized smooth radial bump supported strictly inside $B_h(0)$:
$\tilde{\rho}_h(z) = \mathrm{smoothTransition}(2 - 4\|z\|^2 / h^2)$. -/
def radialMollifierRaw (h : ℝ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.smoothTransition (2 - 4 * ‖z‖ ^ 2 / h ^ 2)

/-- Normalized smooth radial mollifier $\rho_h \in C^\infty_c(B_h(0))$ with $\rho_h \ge 0$ and
$\int_{\mathbb{R}^N} \rho_h = 1$ for $h > 0$. -/
def radialMollifier (h : ℝ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∫ y : EuclideanSpace ℝ (Fin N), radialMollifierRaw h y)⁻¹ * radialMollifierRaw h z

/-- Smooth mollification of $w : \mathbb{R}^N \to \mathrm{EReal}$ cut off to a set $S$:
$w_h(x) := ((\mathbf{1}_S \cdot w_{\mathbb{R}}) \star \rho_h)(x)$. -/
def mollifyOnSet (S : Set (EuclideanSpace ℝ (Fin N)))
    (w : EuclideanSpace ℝ (Fin N) → EReal) (h : ℝ) : EuclideanSpace ℝ (Fin N) → ℝ :=
  (S.indicator fun y ↦ (w y).toReal) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] radialMollifier h

@[simp]
lemma radialMollifierRaw_neg (h : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    radialMollifierRaw h (-z) = radialMollifierRaw h z := by
  simp [radialMollifierRaw]

@[simp]
lemma mollifyOnSet_empty (w : EuclideanSpace ℝ (Fin N) → EReal) (h : ℝ) :
    mollifyOnSet (∅ : Set (EuclideanSpace ℝ (Fin N))) w h = 0 := by
  ext x
  simp [mollifyOnSet, MeasureTheory.convolution_def]

theorem mollifyOnSet_apply (S : Set (EuclideanSpace ℝ (Fin N)))
    (w : EuclideanSpace ℝ (Fin N) → EReal) (h : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    mollifyOnSet S w h x =
      ∫ y, S.indicator (fun z ↦ (w z).toReal) y * radialMollifier h (x - y) := by
  simp [mollifyOnSet, MeasureTheory.convolution_def]

private lemma contDiff_norm_sq :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) =
      fun z ↦ ∑ i : Fin N, (EuclideanSpace.proj i z) ^ 2 := by
    ext z
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hfun]
  refine ContDiff.sum fun i _ ↦ ?_
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) → ℝ) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff
  exact hpi.pow 2

lemma contDiff_radialMollifierRaw (h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialMollifierRaw (N := N) h) := by
  unfold radialMollifierRaw
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_norm_sq).div_const (h ^ 2)))

lemma radialMollifierRaw_nonneg (h : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ radialMollifierRaw h z :=
  Real.smoothTransition.nonneg _

lemma radialMollifierRaw_eq_zero_of_le_norm {h : ℝ} (hh : 0 < h)
    {z : EuclideanSpace ℝ (Fin N)} (hz : 3 * h / 4 ≤ ‖z‖) :
    radialMollifierRaw h z = 0 := by
  unfold radialMollifierRaw
  apply Real.smoothTransition.zero_of_nonpos
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hsq : (3 * h / 4) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
  have h4 : 4 * (3 * h / 4) ^ 2 / h ^ 2 = 9 / 4 := by field_simp [hh.ne']; ring
  have hle : 9 / 4 ≤ 4 * ‖z‖ ^ 2 / h ^ 2 := by
    rw [← h4]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hh2.le
  linarith

lemma tsupport_radialMollifierRaw_subset {h : ℝ} (hh : 0 < h) :
    tsupport (radialMollifierRaw (N := N) h) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (3 * h / 4) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hz (radialMollifierRaw_eq_zero_of_le_norm hh (lt_of_not_ge hlt).le)

lemma hasCompactSupport_radialMollifierRaw {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (radialMollifierRaw (N := N) h) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 * h / 4))
    (subset_closure.trans (tsupport_radialMollifierRaw_subset hh))

lemma integral_radialMollifierRaw_pos {h : ℝ} (hh : 0 < h) :
    0 < ∫ y : EuclideanSpace ℝ (Fin N), radialMollifierRaw h y := by
  have hint : Integrable (radialMollifierRaw (N := N) h) volume :=
    (contDiff_radialMollifierRaw h).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialMollifierRaw hh)
  have hone : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (h / 2),
      (1 : ℝ) ≤ radialMollifierRaw h y := by
    intro y hy
    have hnorm : ‖y‖ < h / 2 := mem_ball_zero_iff.mp hy
    have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
    have hsq : ‖y‖ ^ 2 ≤ (h / 2) ^ 2 := by nlinarith [norm_nonneg y]
    have h4 : 4 * ‖y‖ ^ 2 / h ^ 2 ≤ 1 := by
      rw [div_le_one hh2]; nlinarith
    have hge : 1 ≤ 2 - 4 * ‖y‖ ^ 2 / h ^ 2 := by linarith
    rw [radialMollifierRaw, Real.smoothTransition.one_of_one_le hge]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (h / 2)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (half_pos hh)).ne'
      measure_ball_lt_top.ne
  calc (0 : ℝ) < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (h / 2)) * 1 := by
          linarith
    _ = ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (h / 2), (1 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (h / 2), radialMollifierRaw h y :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn
            measurableSet_ball hone
    _ ≤ ∫ y, radialMollifierRaw h y :=
          setIntegral_le_integral hint (Eventually.of_forall (radialMollifierRaw_nonneg h))

lemma contDiff_radialMollifier (h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialMollifier (N := N) h) :=
  contDiff_const.mul (contDiff_radialMollifierRaw h)

lemma radialMollifier_nonneg {h : ℝ} (hh : 0 < h) (z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ radialMollifier h z :=
  mul_nonneg (inv_nonneg.mpr (integral_radialMollifierRaw_pos hh).le)
    (radialMollifierRaw_nonneg h z)

@[simp]
lemma radialMollifier_even (h : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    radialMollifier h (-z) = radialMollifier h z := by
  simp [radialMollifier, radialMollifierRaw]

lemma tsupport_radialMollifier_subset_ball {h : ℝ} (hh : 0 < h) :
    tsupport (radialMollifier (N := N) h) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h := by
  have hsub : Function.support (radialMollifier (N := N) h) ⊆
      Function.support (radialMollifierRaw (N := N) h) := by
    intro z hz h0
    exact hz (by simp [radialMollifier, h0])
  exact (closure_mono hsub).trans ((tsupport_radialMollifierRaw_subset hh).trans
    (Metric.closedBall_subset_ball (by linarith)))

lemma hasCompactSupport_radialMollifier {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (radialMollifier (N := N) h) :=
  (hasCompactSupport_radialMollifierRaw hh).mul_left

lemma integral_radialMollifier_eq_one {h : ℝ} (hh : 0 < h) :
    ∫ z : EuclideanSpace ℝ (Fin N), radialMollifier h z = 1 := by
  unfold radialMollifier
  rw [integral_const_mul, inv_mul_cancel₀ (integral_radialMollifierRaw_pos hh).ne']

lemma radialMollifier_eq_zero_of_notMem_ball {h : ℝ} (hh : 0 < h)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h) :
    radialMollifier h z = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (tsupport_radialMollifier_subset_ball hh hmem)

/-- `mollifyOnSet S w h` is globally $C^\infty$ whenever $\mathbf{1}_S \cdot w_{\mathbb{R}}$ is
integrable and $h > 0$. -/
theorem contDiff_mollifyOnSet {S : Set (EuclideanSpace ℝ (Fin N))}
    {w : EuclideanSpace ℝ (Fin N) → EReal} {h : ℝ} (hh : 0 < h)
    (hS_int : Integrable (S.indicator fun y ↦ (w y).toReal) volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyOnSet S w h) :=
  (hasCompactSupport_radialMollifier hh).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hS_int.locallyIntegrable (contDiff_radialMollifier h)

/-- Local upper bound for `mollifyOnSet` from an a.e. upper bound on $B_h(x)$. -/
theorem mollifyOnSet_le_const_of_ae_le {S : Set (EuclideanSpace ℝ (Fin N))}
    {w : EuclideanSpace ℝ (Fin N) → EReal} {h : ℝ} (hh : 0 < h)
    (hS_int : Integrable (S.indicator fun y ↦ (w y).toReal) volume)
    {x : EuclideanSpace ℝ (Fin N)} (hball : Metric.ball x h ⊆ S) {M : ℝ}
    (hle : ∀ᵐ y ∂(volume.restrict (Metric.ball x h)), (w y).toReal ≤ M) :
    mollifyOnSet S w h x ≤ M := by
  have hρ_int : Integrable (fun y ↦ radialMollifier h (x - y)) volume := by
    have hbase : Integrable (radialMollifier (N := N) h) volume :=
      (contDiff_radialMollifier h).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radialMollifier hh)
    exact hbase.comp_sub_left x
  have hprod_int : Integrable (fun y ↦ (S.indicator (fun y ↦ (w y).toReal) y) *
      radialMollifier h (x - y)) volume := by
    obtain ⟨C, hC⟩ := (contDiff_radialMollifier h).continuous.bounded_above_of_compact_support
      (hasCompactSupport_radialMollifier hh)
    refine (hS_int.norm.const_mul (max C 0)).mono'
      (hS_int.aestronglyMeasurable.mul
        ((contDiff_radialMollifier h).continuous.comp (continuous_const.sub continuous_id)
          |>.aestronglyMeasurable)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      abs_of_nonneg (radialMollifier_nonneg hh (x - y)), mul_comm (max C 0)]
    have hρC : radialMollifier h (x - y) ≤ max C 0 := by
      have h1 := (hC (x - y)).trans (le_max_left C 0)
      rwa [Real.norm_eq_abs, abs_of_nonneg (radialMollifier_nonneg hh (x - y))] at h1
    exact mul_le_mul_of_nonneg_left hρC (abs_nonneg _)
  have hae_le : ∀ᵐ y ∂volume,
      S.indicator (fun y ↦ (w y).toReal) y * radialMollifier h (x - y) ≤
        M * radialMollifier h (x - y) := by
    rw [ae_restrict_iff' measurableSet_ball] at hle
    filter_upwards [hle] with y hy
    by_cases hyb : y ∈ Metric.ball x h
    · rw [Set.indicator_of_mem (hball hyb)]
      exact mul_le_mul_of_nonneg_right (hy hyb) (radialMollifier_nonneg hh (x - y))
    · have hnot : x - y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h := by
        intro hmem
        apply hyb
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]
        exact mem_ball_zero_iff.mp hmem
      rw [radialMollifier_eq_zero_of_notMem_ball hh hnot, mul_zero, mul_zero]
  have hmono := integral_mono_ae hprod_int (hρ_int.const_mul M) hae_le
  have hnorm_eq : ∫ y, M * radialMollifier h (x - y) = M := by
    rw [integral_const_mul, integral_sub_left_eq_self (radialMollifier h) volume x,
      integral_radialMollifier_eq_one hh, mul_one]
  calc mollifyOnSet S w h x
      = ∫ y, S.indicator (fun y ↦ (w y).toReal) y * radialMollifier h (x - y) := rfl
    _ ≤ ∫ y, M * radialMollifier h (x - y) := hmono
    _ = M := hnorm_eq

/-- Layer-cake lower bound $w(x_0) \le w_h(x_0)$ for viscosity $\Delta$-subharmonic functions
(and in particular $w \in \Phi^k(\Omega)$) whenever $\overline{B_h(x_0)} \subseteq \Omega$ and
$B_h(x_0) \subseteq S$. -/
theorem le_mollifyOnSet_of_closedBall_subset (hN : 1 ≤ N)
    {Ω S : Set (EuclideanSpace ℝ (Fin N))} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {w : EuclideanSpace ℝ (Fin N) → EReal} (hw : IsViscSubharmonicOn Ω w)
    (hne : ∃ x₁ ∈ Ω, w x₁ ≠ ⊥)
    {h : ℝ} (hh : 0 < h)
    (hS_int : Integrable (S.indicator fun y ↦ (w y).toReal) volume)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hcl : Metric.closedBall x₀ h ⊆ Ω)
    (hball : Metric.ball x₀ h ⊆ S) :
    w x₀ ≤ (mollifyOnSet S w h x₀ : EReal) := by
  by_cases hbot : w x₀ = ⊥
  · rw [hbot]; exact bot_le
  obtain ⟨_, _, hmean⟩ := isViscSubharmonicOn_locallyIntegrableOn hN hΩo hΩc hw hne
  have hx₀Ω : x₀ ∈ Ω := hcl (Metric.mem_closedBall_self hh.le)
  have hlt_top : w x₀ < ⊤ := (isViscSubharmonicOn_iff.mp hw).1 x₀ hx₀Ω
  rw [← EReal.coe_toReal hlt_top.ne hbot, EReal.coe_le_coe_iff]
  set I_h : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), radialMollifierRaw h y
  have hIh_pos : 0 < I_h := integral_radialMollifierRaw_pos hh
  let g_h : ℝ → ℝ := fun s ↦ I_h⁻¹ * Real.smoothTransition (2 - 4 * s ^ 2 / h ^ 2)
  have hgh_cd : ContDiff ℝ (⊤ : ℕ∞) g_h :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).div_const (h ^ 2))))
  have hgh_anti : AntitoneOn g_h (Ici (0 : ℝ)) := by
    intro a ha b hb hab
    dsimp only [g_h]
    refine mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_) (inv_nonneg.mpr hIh_pos.le)
    have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
    have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
    have hdiv : 4 * a ^ 2 / h ^ 2 ≤ 4 * b ^ 2 / h ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hh2.le
    linarith
  have hgh_h : g_h h = 0 := by
    dsimp only [g_h]
    have hval : 2 - 4 * h ^ 2 / h ^ 2 = -2 := by field_simp [hh.ne']; ring
    rw [hval, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  let ψ : ℝ → ℝ := fun s ↦ -deriv g_h s
  have hψ_cont : Continuous ψ :=
    ((hgh_cd.continuous_deriv (by simp)).neg)
  have hψ_nn : ∀ s ∈ Ioc (0 : ℝ) h, 0 ≤ ψ s := by
    intro s hs
    have hderiv_le : deriv g_h s ≤ 0 := by
      have hhas := (hgh_cd.differentiable (by simp) s).hasDerivAt
      have hsub_tend : Tendsto (fun t ↦ t - s) (𝓝[>] s) (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc : Tendsto (fun t : ℝ ↦ t - s) (𝓝 s) (𝓝 0) := by
              simpa using (tendsto_id.sub (tendsto_const_nhds (x := s)) :
                Tendsto (fun t : ℝ ↦ t - s) (𝓝 s) (𝓝 (s - s)))
            exact hc.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (sub_pos.mpr ht).ne')
      have hslope : Tendsto (fun t ↦ (t - s)⁻¹ * (g_h t - g_h s)) (𝓝[>] s) (𝓝 (deriv g_h s)) := by
        simpa [Function.comp_def, smul_eq_mul, add_sub_cancel] using
          (hasDerivAt_iff_tendsto_slope_zero.mp hhas).comp hsub_tend
      exact le_of_tendsto hslope (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hts : s < t := Set.mem_Ioi.mp ht
        have hle := hgh_anti (Set.mem_Ici.mpr hs.1.le) (Set.mem_Ici.mpr (hs.1.le.trans hts.le))
          hts.le
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_nonneg.mpr hts.le))
          (sub_nonpos.mpr hle))
    dsimp only [ψ]; linarith
  have hlayer : ∀ z : EuclideanSpace ℝ (Fin N),
      radialMollifier h z =
        ∫ s in Ioc (0 : ℝ) h,
          ψ s * (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s).indicator (fun _ ↦ (1 : ℝ)) z := by
    intro z
    by_cases hz : ‖z‖ < h
    · have hEq : ∀ s ∈ Ioc (0 : ℝ) h,
          ψ s * (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s).indicator (fun _ ↦ (1 : ℝ)) z =
            (Ioc ‖z‖ h).indicator ψ s := by
        intro s hs
        by_cases hzs : ‖z‖ < s
        · have hmem1 : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s :=
            mem_ball_zero_iff.mpr hzs
          have hmem2 : s ∈ Ioc ‖z‖ h := ⟨hzs, hs.2⟩
          simp [hmem1, hmem2]
        · have hmem1 : z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s := by
            simpa [mem_ball_zero_iff] using hzs
          have hmem2 : s ∉ Ioc ‖z‖ h := fun h1 ↦ hzs h1.1
          simp [hmem1, hmem2]
      rw [setIntegral_congr_fun measurableSet_Ioc hEq,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Ioc_subset_Ioc_left (norm_nonneg z)),
        ← intervalIntegral.integral_of_le hz.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ -g_h s) (f' := ψ)
        (fun s _ ↦ (hgh_cd.differentiable (by simp) s).hasDerivAt.neg)
        (hψ_cont.intervalIntegrable ‖z‖ h)
      rw [hftc, hgh_h, neg_zero, zero_sub, neg_neg]
      rfl
    · have hz' : h ≤ ‖z‖ := le_of_not_gt hz
      have h0_lhs : radialMollifier h z = 0 :=
        radialMollifier_eq_zero_of_notMem_ball hh (by simpa [mem_ball_zero_iff] using hz')
      rw [h0_lhs]
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hnot : z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s := by
        rw [mem_ball_zero_iff]; linarith [hs.2]
      simp [hnot]
  obtain ⟨Mψ, hMψ⟩ : ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ s ∈ Icc (0 : ℝ) h, |ψ s| ≤ Mψ := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hh.le⟩
      hψ_cont.abs.continuousOn
    exact ⟨|ψ s₀|, abs_nonneg _, fun s hs ↦ hs₀ hs⟩
  -- Fubini identity for any integrable `f` on `ℝ^N`
  have hfubini : ∀ f : EuclideanSpace ℝ (Fin N) → ℝ, Integrable f volume →
      ∫ z, f z * radialMollifier h z =
        ∫ s in Ioc (0 : ℝ) h, ψ s * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s, f z := by
    intro f hf_int
    set μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) h)
    have hμI_fin : IsFiniteMeasure μI := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    let H : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun p ↦
      f p.1 * (ψ p.2 * (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) p.2).indicator
        (fun _ ↦ (1 : ℝ)) p.1)
    have hopen_set : IsOpen {p : EuclideanSpace ℝ (Fin N) × ℝ | ‖p.1‖ < p.2} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd
    have hind_eq : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) p.2).indicator (fun _ ↦ (1 : ℝ)) p.1) =
        {p : EuclideanSpace ℝ (Fin N) × ℝ | ‖p.1‖ < p.2}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨z, s⟩
      by_cases hzs : ‖z‖ < s
      · simp [hzs]
      · simp [hzs]
    have hH_aesm : AEStronglyMeasurable H (volume.prod μI) := by
      refine hf_int.aestronglyMeasurable.comp_fst.mul ?_
      refine (hψ_cont.comp continuous_snd).aestronglyMeasurable.mul ?_
      rw [hind_eq]
      exact aestronglyMeasurable_const.indicator hopen_set.measurableSet
    have hH_int : Integrable H (volume.prod μI) := by
      have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ ‖f p.1‖ * Mψ)
          (volume.prod μI) :=
        Integrable.mul_prod hf_int.norm (integrable_const Mψ)
      refine hdom.mono' hH_aesm ?_
      have hae_s : ∀ᵐ p : EuclideanSpace ℝ (Fin N) × ℝ ∂(volume.prod μI), p.2 ∈ Ioc (0 : ℝ) h :=
        (Measure.quasiMeasurePreserving_snd
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (ν := μI)).ae
          (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae_s] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have hind_le : |(Metric.ball (0 : EuclideanSpace ℝ (Fin N)) p.2).indicator
          (fun _ ↦ (1 : ℝ)) p.1| ≤ 1 := by
        by_cases hmem : p.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) p.2 <;> simp [hmem]
      calc |f p.1| * (|ψ p.2| * |(Metric.ball 0 p.2).indicator (fun _ ↦ (1 : ℝ)) p.1|)
          ≤ |f p.1| * (Mψ * 1) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul (hMψ.2 p.2 ⟨hp.1.le, hp.2⟩) hind_le (abs_nonneg _) hMψ.1) (abs_nonneg _)
        _ = |f p.1| * Mψ := by ring
    have hswap := integral_integral_swap (f := fun z s ↦ H (z, s)) hH_int
    have hlhs : ∫ z, f z * radialMollifier h z = ∫ z, ∫ s in Ioc (0 : ℝ) h, H (z, s) := by
      congr 1; ext z
      rw [hlayer z, ← integral_const_mul]
    rw [hlhs, hswap]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hrhs : (fun z ↦ H (z, s)) = fun z ↦
        ψ s * (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s).indicator f z := by
      ext z
      by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s <;> simp [H, hz]; ring
    rw [hrhs, integral_const_mul, integral_indicator measurableSet_ball]
  -- Apply `hfubini` to `z ↦ (S.indicator w_R) (x₀ - z)` and to `1_{B_h(0)}`
  let f₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    S.indicator (fun y ↦ (w y).toReal) (x₀ - z)
  have hf₁_int : Integrable f₁ volume := hS_int.comp_sub_left x₀
  have hmoll_eq : mollifyOnSet S w h x₀ = ∫ z, f₁ z * radialMollifier h z := by
    change ∫ y, S.indicator (fun y ↦ (w y).toReal) y * radialMollifier h (x₀ - y) = _
    have hsub := integral_sub_left_eq_self
      (fun y ↦ S.indicator (fun y ↦ (w y).toReal) y * radialMollifier h (x₀ - y)) volume x₀
    rw [← hsub]
    congr 1; ext z
    simp [f₁]
  have hnorm_one : ∫ s in Ioc (0 : ℝ) h,
      ψ s * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s) = 1 := by
    let f₀ : EuclideanSpace ℝ (Fin N) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h).indicator fun _ ↦ (1 : ℝ)
    have hf₀_int : Integrable f₀ volume :=
      (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
    have h1 := hfubini f₀ hf₀_int
    have hlhs0 : ∫ z, f₀ z * radialMollifier h z = 1 := by
      rw [← integral_radialMollifier_eq_one (N := N) hh]
      congr 1; ext z
      by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h
      · simp [f₀, hz]
      · simp [f₀, hz, radialMollifier_eq_zero_of_notMem_ball hh hz]
    rw [hlhs0] at h1
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    congr 1
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h := Metric.ball_subset_ball hs.2
    rw [setIntegral_congr_fun measurableSet_ball (fun z hz ↦ Set.indicator_of_mem (hsub hz) _),
      setIntegral_const, smul_eq_mul, mul_one]
  rw [hmoll_eq, hfubini f₁ hf₁_int]
  have hmono_int :
      ∫ s in Ioc (0 : ℝ) h,
        ψ s * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s) * (w x₀).toReal) ≤
      ∫ s in Ioc (0 : ℝ) h,
        ψ s * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s, f₁ z := by
    have hint_lhs : IntegrableOn (fun s ↦ ψ s *
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s) * (w x₀).toReal))
        (Ioc (0 : ℝ) h) volume := by
      have hvol_le : ∀ s ∈ Ioc (0 : ℝ) h,
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s) ≤
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h) := fun s hs ↦
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (Metric.ball_subset_ball hs.2))
      have hmeas_v : Measurable (fun s : ℝ ↦
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s)) :=
        Monotone.measurable fun a b hab ↦
          ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (Metric.ball_subset_ball hab))
      refine ((integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ Mψ * (volume.real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) h) * |(w x₀).toReal|))
          (Ioc 0 h) volume)).mono'
        (hψ_cont.aestronglyMeasurable.mul (hmeas_v.aestronglyMeasurable.mul
          aestronglyMeasurable_const)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul (hMψ.2 s ⟨hs.1.le, hs.2⟩)
        (mul_le_mul_of_nonneg_right (hvol_le s hs) (abs_nonneg _))
        (mul_nonneg measureReal_nonneg (abs_nonneg _)) hMψ.1
    have hint_rhs : IntegrableOn (fun s ↦ ψ s *
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s, f₁ z) (Ioc (0 : ℝ) h) volume := by
      have h1 : ∀ s ∈ Ioc (0 : ℝ) h,
          |ψ s * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s, f₁ z| ≤
            Mψ * ∫ z, |f₁ z| := fun s hs ↦ by
        rw [abs_mul]
        refine mul_le_mul (hMψ.2 s ⟨hs.1.le, hs.2⟩) ?_ (abs_nonneg _) hMψ.1
        exact abs_integral_le_integral_abs.trans
          (setIntegral_le_integral hf₁_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _))
      have hmeas_int : AEStronglyMeasurable (fun s ↦
          ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s, f₁ z)
          (volume.restrict (Ioc 0 h)) := by
        set μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) h)
        have hμI_fin : IsFiniteMeasure μI := ⟨by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have hopen_set : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin N) | ‖p.2‖ < p.1} :=
          isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst
        have hK_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
            {q : ℝ × EuclideanSpace ℝ (Fin N) | ‖q.2‖ < q.1}.indicator (fun q ↦ f₁ q.2) p)
            (μI.prod volume) := by
          refine (Integrable.mul_prod (integrable_const (1 : ℝ)) hf₁_int.norm).mono'
            (hf₁_int.aestronglyMeasurable.comp_snd.indicator hopen_set.measurableSet) ?_
          filter_upwards with p
          by_cases hp : ‖p.2‖ < p.1 <;> simp [hp]
        have hEq : (fun s ↦ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s, f₁ z) =
            fun s ↦ ∫ z, {q : ℝ × EuclideanSpace ℝ (Fin N) | ‖q.2‖ < q.1}.indicator
              (fun q ↦ f₁ q.2) (s, z) := by
          ext s
          rw [← integral_indicator measurableSet_ball]
          congr 1; ext z
          by_cases hz : ‖z‖ < s <;> simp [hz]
        rw [hEq]
        exact hK_int.integral_prod_left.aestronglyMeasurable
      refine (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ Mψ * ∫ z, |f₁ z|) (Ioc 0 h) volume).mono'
        (hψ_cont.aestronglyMeasurable.mul hmeas_int) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs]; exact h1 s hs
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hψ_nn s hs)
    have hcl_s : Metric.closedBall x₀ s ⊆ Ω :=
      (Metric.closedBall_subset_closedBall hs.2).trans hcl
    have hmean_s := hmean hs.1 hcl_s
    rw [← EReal.coe_toReal hlt_top.ne hbot, EReal.coe_le_coe_iff, setAverage_eq, smul_eq_mul]
      at hmean_s
    have hvol_eq : volume.real (Metric.ball x₀ s) =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s) := by
      have hpre : (fun z : EuclideanSpace ℝ (Fin N) ↦ x₀ + z) ⁻¹' Metric.ball x₀ s =
          Metric.ball 0 s := by
        ext z; simp [Metric.mem_ball, dist_eq_norm]
      rw [measureReal_def, measureReal_def,
        ← measure_preimage_add volume x₀ (Metric.ball x₀ s), hpre]
    have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hs.1).ne' measure_ball_lt_top.ne
    rw [hvol_eq] at hmean_s
    have hmul_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s) * (w x₀).toReal ≤
        ∫ y in Metric.ball x₀ s, (w y).toReal := by
      have h1 := mul_le_mul_of_nonneg_left hmean_s hvol_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul] at h1
    have hball_eq : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s, f₁ z =
        ∫ y in Metric.ball x₀ s, (w y).toReal := by
      have h1 : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s, f₁ z =
          ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s, (w (x₀ - z)).toReal :=
        setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
          refine Set.indicator_of_mem (hball ?_) _
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact (mem_ball_zero_iff.mp hz).trans_le hs.2
      rw [h1, ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      have hsub := integral_sub_left_eq_self
        (fun y ↦ (Metric.ball x₀ s).indicator (fun y ↦ (w y).toReal) y) volume x₀
      rw [← hsub]
      congr 1; ext z
      have hmem : x₀ - z ∈ Metric.ball x₀ s ↔
          z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s := by
        simp [Metric.mem_ball, dist_eq_norm]
      by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s
      · simp [hz, hmem.mpr hz]
      · simp [hz, mt hmem.mp hz]
    rwa [hball_eq]
  have hlhs_val :
      ∫ s in Ioc (0 : ℝ) h,
        ψ s * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s) * (w x₀).toReal) =
        (w x₀).toReal := by
    have hrew : (fun s ↦ ψ s * (volume.real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s) * (w x₀).toReal)) =
        fun s ↦ (ψ s * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) s)) *
          (w x₀).toReal := funext fun s ↦ by ring
    rw [hrew, integral_mul_const, hnorm_one, one_mul]
  rwa [hlhs_val] at hmono_int

/-- Hessian of a convolution $g \star \rho$ with $g \in L^1(\mathbb{R}^N)$ and
$\rho \in C^2_c(\mathbb{R}^N)$. -/
theorem hessianMatrix_convolution {g ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : Integrable g volume) (hρ_cd : ContDiff ℝ 2 ρ) (hρ_supp : HasCompactSupport ρ)
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    euclidHessian (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x i j =
      ∫ y, g y * euclidHessian ρ (x - y) i j := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let e_i : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  let e_j : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1
  have hF_cd : ContDiff ℝ 2 (g ⋆[L, volume] ρ) :=
    hρ_supp.contDiff_convolution_right L hg.locallyIntegrable hρ_cd
  let ρ_j : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ fderiv ℝ ρ z e_j
  have hρ_j_cd : ContDiff ℝ 1 ρ_j :=
    (hρ_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hρ_j_supp : HasCompactSupport ρ_j := by
    refine HasCompactSupport.of_support_subset_isCompact hρ_supp.isCompact fun z hz ↦ ?_
    by_contra hzK
    apply hz
    have hzero : ρ =ᶠ[𝓝 z] 0 :=
      Filter.mem_of_superset ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hzK)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    have hfd0 : fderiv ℝ ρ z = 0 := by rw [hzero.fderiv_eq]; exact fderiv_const_apply 0
    simp [ρ_j, hfd0]
  have hfirst : ∀ z : EuclideanSpace ℝ (Fin N),
      fderiv ℝ (g ⋆[L, volume] ρ) z e_j = (g ⋆[L, volume] ρ_j) z := by
    intro z
    have hfd := (hρ_supp.hasFDerivAt_convolution_right L hg.locallyIntegrable
      (hρ_cd.of_le (by norm_num)) z).fderiv
    rw [hfd]
    change (∫ y, (L.precompR (EuclideanSpace ℝ (Fin N))) (g y) (fderiv ℝ ρ (z - y))) e_j =
      ∫ y, g y * fderiv ℝ ρ (z - y) e_j
    have hint : Integrable (fun y ↦ (L.precompR (EuclideanSpace ℝ (Fin N))) (g y)
        (fderiv ℝ ρ (z - y))) volume := by
      have hsmul : (fun y ↦ (L.precompR (EuclideanSpace ℝ (Fin N))) (g y)
          (fderiv ℝ ρ (z - y))) = fun y ↦ g y • fderiv ℝ ρ (z - y) := by
        ext y v; rfl
      rw [hsmul]
      have hfd_supp : HasCompactSupport (fderiv ℝ ρ) := hρ_supp.fderiv ℝ
      have hfd_cont : Continuous (fderiv ℝ ρ) := hρ_cd.continuous_fderiv (by norm_num)
      obtain ⟨C, hC⟩ := (hfd_cont.norm).bounded_above_of_compact_support hfd_supp.norm
      refine (hg.norm.const_mul (max C 0)).mono'
        (hg.aestronglyMeasurable.smul
          (hfd_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      filter_upwards with y
      have h3 : ‖fderiv ℝ ρ (z - y)‖ ≤ max C 0 := by
        have hc := (hC (z - y)).trans (le_max_left C 0)
        rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hc
      rw [norm_smul, mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    rw [ContinuousLinearMap.integral_apply hint e_j]
    rfl
  have hsecond : fderiv ℝ (fderiv ℝ (g ⋆[L, volume] ρ)) x e_i e_j =
      fderiv ℝ (g ⋆[L, volume] ρ_j) x e_i := by
    have hclm : HasFDerivAt (fun z ↦ fderiv ℝ (g ⋆[L, volume] ρ) z e_j)
        ((ContinuousLinearMap.apply ℝ ℝ e_j).comp
          (fderiv ℝ (fderiv ℝ (g ⋆[L, volume] ρ)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ e_j).hasFDerivAt.comp x
        ((hF_cd.fderiv_right (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    have hfun_eq : (fun z ↦ fderiv ℝ (g ⋆[L, volume] ρ) z e_j) = g ⋆[L, volume] ρ_j :=
      funext hfirst
    rw [hfun_eq] at hclm
    rw [hclm.fderiv]; rfl
  rw [hessianMatrix_apply_eq_fderiv_fderiv hF_cd.contDiffAt i j, hsecond]
  have hfd_j := (hρ_j_supp.hasFDerivAt_convolution_right L hg.locallyIntegrable hρ_j_cd x).fderiv
  rw [hfd_j]
  change (∫ y, (L.precompR (EuclideanSpace ℝ (Fin N))) (g y) (fderiv ℝ ρ_j (x - y))) e_i =
    ∫ y, g y * euclidHessian ρ (x - y) i j
  have hint_j : Integrable (fun y ↦ (L.precompR (EuclideanSpace ℝ (Fin N))) (g y)
      (fderiv ℝ ρ_j (x - y))) volume := by
    have hsmul : (fun y ↦ (L.precompR (EuclideanSpace ℝ (Fin N))) (g y)
        (fderiv ℝ ρ_j (x - y))) = fun y ↦ g y • fderiv ℝ ρ_j (x - y) := by
      ext y v; rfl
    rw [hsmul]
    have hfd_supp : HasCompactSupport (fderiv ℝ ρ_j) := hρ_j_supp.fderiv ℝ
    have hfd_cont : Continuous (fderiv ℝ ρ_j) := hρ_j_cd.continuous_fderiv one_ne_zero
    obtain ⟨C, hC⟩ := (hfd_cont.norm).bounded_above_of_compact_support hfd_supp.norm
    refine (hg.norm.const_mul (max C 0)).mono'
      (hg.aestronglyMeasurable.smul
        (hfd_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with y
    have h3 : ‖fderiv ℝ ρ_j (x - y)‖ ≤ max C 0 := by
      have hc := (hC (x - y)).trans (le_max_left C 0)
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hc
    rw [norm_smul, mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  rw [ContinuousLinearMap.integral_apply hint_j e_i]
  congr 1; ext y
  change g y * fderiv ℝ ρ_j (x - y) e_i = g y * euclidHessian ρ (x - y) i j
  congr 1
  have hclm_ρ : HasFDerivAt ρ_j
      ((ContinuousLinearMap.apply ℝ ℝ e_j).comp (fderiv ℝ (fderiv ℝ ρ) (x - y))) (x - y) :=
    (ContinuousLinearMap.apply ℝ ℝ e_j).hasFDerivAt.comp (x - y)
      ((hρ_cd.fderiv_right (by norm_num)).differentiable one_ne_zero (x - y)).hasFDerivAt
  rw [hclm_ρ.fderiv, hessianMatrix_apply_eq_fderiv_fderiv hρ_cd.contDiffAt i j]
  rfl

/-- The Hessian of the radial mollification `mollifyOnSet S w h` lies in the closed Gårding cone
$\overline{\Gamma}_k$ at every point $x \in \Omega$ with $B_h(x) \subseteq S \cap \Omega$. -/
theorem hessianMatrix_mollifyOnSet_isKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω S : Set (EuclideanSpace ℝ (Fin N))} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {w : EuclideanSpace ℝ (Fin N) → EReal} (hw : IsKSubharmonicOn k Ω w)
    (hne : ∃ x₁ ∈ Ω, w x₁ ≠ ⊥)
    {h : ℝ} (hh : 0 < h)
    (hS_int : Integrable (S.indicator fun y ↦ (w y).toReal) volume)
    {x : EuclideanSpace ℝ (Fin N)} (hball_Ω : Metric.ball x h ⊆ Ω)
    (hball_S : Metric.ball x h ⊆ S) :
    IsKAdmissibleMatrix k (euclidHessian (mollifyOnSet S w h) x) := by
  have hmoll_cd : ContDiff ℝ 2 (mollifyOnSet S w h) :=
    (contDiff_mollifyOnSet hh hS_int).of_le (by simp)
  rw [isKAdmissibleMatrix_iff_forall_trace_newtonTensor_nonneg hk1 hkN
    (isHermitian_hessianMatrix_of_contDiffAt hmoll_cd.contDiffAt)]
  intro B hB
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ radialMollifier h (x - y)
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((contDiff_radialMollifier h).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have hφ_tsupp : tsupport φ ⊆ Metric.ball x h := by
    have hsub : Function.support φ ⊆ Metric.closedBall x (3 * h / 4) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      by_contra hlt
      exact hy (by simp [φ, radialMollifier,
        radialMollifierRaw_eq_zero_of_le_norm hh (lt_of_not_ge hlt).le])
    exact (closure_minimal hsub isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith))
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x h)
      (subset_closure.trans (hφ_tsupp.trans Metric.ball_subset_closedBall))
  have hφ_hess : ∀ y : EuclideanSpace ℝ (Fin N),
      euclidHessian φ y = euclidHessian (radialMollifier h) (x - y) := by
    intro y
    have hcd_ρ : ContDiff ℝ 2 (radialMollifier (N := N) h) :=
      (contDiff_radialMollifier h).of_le (by simp)
    have hsub_fd : ∀ z : EuclideanSpace ℝ (Fin N), HasFDerivAt (fun w ↦ x - w)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z := fun z ↦ by
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
      rw [zero_sub] at h0
      exact h0
    have hfd1 : fderiv ℝ φ = fun z ↦ -(fderiv ℝ (radialMollifier h) (x - z)) := by
      ext z v
      have h1 : HasFDerivAt φ
          ((fderiv ℝ (radialMollifier h) (x - z)).comp
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) z :=
        (hcd_ρ.differentiable (by norm_num) (x - z)).hasFDerivAt.comp z (hsub_fd z)
      rw [h1.fderiv]; simp
    have hfd2 : HasFDerivAt (fderiv ℝ φ)
        (fderiv ℝ (fderiv ℝ (radialMollifier h)) (x - y)) y := by
      rw [hfd1]
      have h1 : HasFDerivAt (fderiv ℝ (radialMollifier h))
          (fderiv ℝ (fderiv ℝ (radialMollifier h)) (x - y)) (x - y) :=
        ((hcd_ρ.fderiv_right (by norm_num)).differentiable one_ne_zero (x - y)).hasFDerivAt
      have h2 := (h1.comp y (hsub_fd y)).neg
      have heq :
          -((fderiv ℝ (fderiv ℝ (radialMollifier h)) (x - y)).comp
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) =
          fderiv ℝ (fderiv ℝ (radialMollifier h)) (x - y) := by
        ext v w; simp
      rw [heq] at h2
      exact h2
    ext i j
    rw [hessianMatrix_apply_eq_fderiv_fderiv hφ_cd.contDiffAt i j, hfd2.fderiv,
      hessianMatrix_apply_eq_fderiv_fderiv hcd_ρ.contDiffAt i j]
  have hhess_entry : ∀ i j : Fin N,
      euclidHessian (mollifyOnSet S w h) x i j =
        ∫ y in Ω, (w y).toReal * euclidHessian φ y i j := by
    intro i j
    rw [mollifyOnSet, hessianMatrix_convolution hS_int
      ((contDiff_radialMollifier h).of_le (by simp)) (hasCompactSupport_radialMollifier hh) x i j,
      ← integral_indicator hΩo.measurableSet]
    congr 1; ext y
    rw [← hφ_hess y]
    by_cases hy : y ∈ Metric.ball x h
    · simp [hball_S hy, hball_Ω hy]
    · have h0 : euclidHessian φ y i j = 0 := by
        have hnotK : y ∉ tsupport φ := fun hmem ↦ hy (hφ_tsupp hmem)
        rw [lpv_hessMat_zero_notMem_tsupp hφ_cd hnotK]; rfl
      by_cases hyΩ : y ∈ Ω
      · rw [Set.indicator_of_mem hyΩ, h0, mul_zero, mul_zero]
      · rw [Set.indicator_of_notMem hyΩ, h0, mul_zero]
  have hint_entry : ∀ i j : Fin N,
      IntegrableOn (fun y ↦ kwNewtonTensor (k - 1) B i j *
        ((w y).toReal * euclidHessian φ y j i)) Ω volume := by
    intro i j
    have hloc := (phiKSubharmonic_locallyIntegrableOn hk1 hkN hΩo hΩc hw hne).2.1
    have hint_K : IntegrableOn (fun y ↦ (w y).toReal) (tsupport φ) volume :=
      hloc.integrableOn_compact_subset (hφ_tsupp.trans hball_Ω) hφ_supp.isCompact
    have hhess_cont : Continuous (fun y ↦ euclidHessian φ y j i) :=
      (continuous_hessianMatrix_of_contDiff hφ_cd).matrix_elem j i
    have hhess_supp : HasCompactSupport (fun y ↦ |euclidHessian φ y j i|) :=
      HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun y hy ↦ by
        by_contra hyK; apply hy
        change |euclidHessian φ y j i| = 0
        rw [lpv_hessMat_zero_notMem_tsupp hφ_cd hyK]; simp
    obtain ⟨C, hC⟩ := hhess_cont.abs.bounded_above_of_compact_support hhess_supp
    have h1 : Integrable ((tsupport φ).indicator (fun y ↦ (w y).toReal * euclidHessian φ y j i))
        volume := by
      have hint_ind : Integrable ((tsupport φ).indicator fun y ↦ (w y).toReal) volume :=
        (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hint_K
      refine (hint_ind.norm.const_mul (max C 0)).mono'
        ((hint_ind.aestronglyMeasurable.mul hhess_cont.aestronglyMeasurable).congr
          (Eventually.of_forall fun y ↦ by
            by_cases hy : y ∈ tsupport φ <;> simp [hy])) ?_
      filter_upwards with y
      by_cases hy : y ∈ tsupport φ
      · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
        rw [mul_comm (max C 0)]
        have hCy : |euclidHessian φ y j i| ≤ max C 0 := by
          have hc := (hC y).trans (le_max_left C 0)
          rwa [Real.norm_eq_abs, abs_abs] at hc
        exact mul_le_mul_of_nonneg_left hCy (abs_nonneg _)
      · simp only [Set.indicator_of_notMem hy, norm_zero, mul_zero, le_refl]
    have hEq_Ω : IntegrableOn (fun y ↦ (w y).toReal * euclidHessian φ y j i) Ω volume := by
      refine (h1.integrableOn (s := Ω)).congr_fun (fun y _ ↦ ?_) hΩo.measurableSet
      by_cases hy : y ∈ tsupport φ
      · simp [hy]
      · rw [Set.indicator_of_notMem hy, lpv_hessMat_zero_notMem_tsupp hφ_cd hy]
        simp
    exact hEq_Ω.const_mul _
  have htr_eq' :
      (kwNewtonTensor (k - 1) B * euclidHessian (mollifyOnSet S w h) x).trace =
        ∫ y in Ω, (w y).toReal * (kwNewtonTensor (k - 1) B * euclidHessian φ y).trace := by
    have h1 : (kwNewtonTensor (k - 1) B * euclidHessian (mollifyOnSet S w h) x).trace =
        ∑ i : Fin N, ∫ y in Ω, ∑ j : Fin N,
          kwNewtonTensor (k - 1) B i j * ((w y).toReal * euclidHessian φ y j i) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_entry i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hhess_entry j i, integral_const_mul]
    rw [h1, ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_entry i j]
    refine setIntegral_congr_fun hΩo.measurableSet fun y _ ↦ ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htr_eq']
  exact integral_mul_trace_newtonTensor_hessian_nonneg hk1 hkN hΩo hΩc hw hne hB
    hφ_cd hφ_supp (hφ_tsupp.trans hball_Ω) (fun y ↦ radialMollifier_nonneg hh (x - y))

/-- Pointwise convergence $w_h(x_0) \to w(x_0)$ in $\mathrm{EReal}$ as $h \to 0^+$ at every point
$x_0 \in S^\circ$ for a viscosity $\Delta$-subharmonic function $w$ on a connected open set
$\Omega \supseteq S$. -/
theorem tendsto_mollifyOnSet_of_mem_interior (hN : 1 ≤ N)
    {Ω S : Set (EuclideanSpace ℝ (Fin N))} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hSΩ : S ⊆ Ω)
    {w : EuclideanSpace ℝ (Fin N) → EReal} (hw : IsViscSubharmonicOn Ω w)
    (hne : ∃ x₁ ∈ Ω, w x₁ ≠ ⊥)
    (hS_int : Integrable (S.indicator fun y ↦ (w y).toReal) volume)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ interior S) :
    Tendsto (fun h : ℝ ↦ (mollifyOnSet S w h x₀ : EReal)) (𝓝[>] 0) (𝓝 (w x₀)) := by
  obtain ⟨hae_Ω, _, _⟩ := isViscSubharmonicOn_locallyIntegrableOn hN hΩo hΩc hw hne
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hcl_sub : ∀ h : ℝ, 0 < h → h < r₀ → Metric.closedBall x₀ h ⊆ Ω := fun h _ hhr ↦
    ((Metric.closedBall_subset_ball hhr).trans hball₀).trans (interior_subset.trans hSΩ)
  have hball_sub : ∀ h : ℝ, 0 < h → h < r₀ → Metric.ball x₀ h ⊆ S := fun h _ hhr ↦
    ((Metric.ball_subset_ball hhr.le).trans hball₀).trans interior_subset
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hr₀] with h hh
    exact ha.trans_le (le_mollifyOnSet_of_closedBall_subset hN hΩo hΩc hw hne hh.1 hS_int
      (hcl_sub h hh.1 hh.2) (hball_sub h hh.1 hh.2))
  · obtain ⟨c, hwc, hcb⟩ := EReal.exists_between_coe_real hb
    have hx₀Ω : x₀ ∈ Ω := hSΩ (interior_subset hx₀)
    have husc := (isViscSubharmonicOn_iff.mp hw).2.1 x₀ hx₀Ω (c : EReal) hwc
    have hmem_nhds : {y | y ∈ Ω → w y < (c : EReal)} ∈ 𝓝 x₀ :=
      Filter.eventually_inf_principal.mp husc
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    set r₁ : ℝ := min r₀ δ
    have hr₁ : 0 < r₁ := lt_min hr₀ hδ
    filter_upwards [Ioo_mem_nhdsGT hr₁] with h hh
    have hhr₀ : h < r₀ := hh.2.trans_le (min_le_left _ _)
    have hhδ : h < δ := hh.2.trans_le (min_le_right _ _)
    have hball_Ω : Metric.ball x₀ h ⊆ Ω :=
      (Metric.ball_subset_closedBall).trans (hcl_sub h hh.1 hhr₀)
    have hae_le : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ h)), (w y).toReal ≤ c := by
      have hae_ball : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ h)), w y ≠ ⊥ :=
        ae_mono (Measure.restrict_mono hball_Ω le_rfl) hae_Ω
      filter_upwards [hae_ball, ae_restrict_mem measurableSet_ball] with y hy_ne hy_ball
      have hy_lt : w y < (c : EReal) :=
        hδ_ball (Metric.ball_subset_ball hhδ.le hy_ball) (hball_Ω hy_ball)
      have hy_top : w y ≠ ⊤ := ((isViscSubharmonicOn_iff.mp hw).1 y (hball_Ω hy_ball)).ne
      rw [← EReal.coe_toReal hy_top hy_ne, EReal.coe_lt_coe_iff] at hy_lt
      exact hy_lt.le
    have hle_c := mollifyOnSet_le_const_of_ae_le hh.1 hS_int (hball_sub h hh.1 hhr₀) hae_le
    exact (EReal.coe_le_coe_iff.mpr hle_c).trans_lt hcb

end RadialMollifier

end TauCeti.PDE
