/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.BedfordTaylor

import PaperLib.Analysis.ComplexHessian.BallAutomorphism
import PaperLib.Analysis.ComplexHessian.BallSmoothDirichlet
import PaperLib.Analysis.ComplexHessian.BedfordTaylorComparison
import PaperLib.Analysis.ComplexHessian.BedfordTaylorExistence
import PaperLib.Analysis.ComplexHessian.SmoothDirichletMA
import PaperLib.Analysis.Convolution.HolderMollifier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.TietzeExtension

/-!
# Bedford–Taylor Perron–Dirichlet Existence on Euclidean Balls

Standard Lean axioms proof of existence for the Bedford–Taylor pluripotential complex
Monge–Ampère Dirichlet problem $(dd^c u)^n = f\,dV$ on Euclidean balls $B_r(z_0) \subset
\mathbb{C}^n$ ($1 \le n$, $r > 0$) with arbitrary nonnegative continuous density
$f \in C(\overline{B_r(z_0)}, [0, \infty))$ and arbitrary continuous boundary datum
$g \in C(\partial B_r(z_0), \mathbb{R})$:

1. **Unit-ball continuous Perron–Dirichlet existence**: Tietze extension of $(f, g)$, radial
   mollification into smooth strictly positive approximants $(f_k, g_k)$, smooth Perron
   solutions $u_k$ on $B_1(0)$, uniform Cauchy stability via the Bedford–Taylor comparison
   principle (`Complex.bedfordTaylor_comparison_principle_of_riesz` and
   `Complex.bedfordTaylorMeasure_add_norm_sq_ge`), and weak continuity of $(dd^c u_k)^n$
   (`Complex.isBedfordTaylorMeasureOn_tendstoLocallyUniformlyOn`) yield
   `Complex.bedfordTaylor_exists_dirichlet_unitBall`.
2. **General Euclidean-ball affine scaling**: change of variables under $w \mapsto z_0 + r w$
   combines with the unit-ball theorem to prove
   `Complex.exists_isPluripotentialMASol_ball_dirichlet`.

## Main declarations

* `Complex.bedfordTaylor_exists_dirichlet_unitBall`: existence of a continuous plurisubharmonic
  pluripotential solution on `ball 0 1` for continuous `f ≥ 0` on `closedBall 0 1` and
  continuous `g` on `sphere 0 1`.
* `Complex.exists_isPluripotentialMASol_ball_dirichlet`: existence of a continuous
  plurisubharmonic pluripotential solution on `ball z₀ r` (`r > 0`) for continuous `f ≥ 0` on
  `closedBall z₀ r` and continuous `g` on `sphere z₀ r`.
-/

public section

noncomputable section

open ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators CompactlySupported ComplexOrder ContDiff ENNReal InnerProductSpace
  Real

namespace Complex

/-! ### Section 1: Continuous Extensions, Mollification, and Limit Helpers -/

section UnitBallHelpers

variable {n : ℕ}

private lemma normalizedRadialBump_eq_zero_le (w : EuclideanSpace ℂ (Fin n)) (hw : 1 ≤ ‖w‖) :
    normalizedRadialBump w = 0 :=
  normalizedRadialBump_eq_zero_of_one_le_norm hw

private lemma tendstoUniformlyOn_radialMollification {h : EuclideanSpace ℂ (Fin n) → ℝ}
    (hh : Continuous h) :
    TendstoUniformlyOn
      (fun (k : ℕ) z ↦ radialMollification normalizedRadialBump (1 / ((k : ℝ) + 1)) h z)
      h atTop (closedBall 0 1) := by
  let φ : EuclideanSpace ℂ (Fin n) → ℝ := normalizedRadialBump
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_le : ∀ k, δ k ≤ 1 := fun k ↦ by
    dsimp [δ]
    exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)
  have huc : UniformContinuousOn h (closedBall (0 : EuclideanSpace ℂ (Fin n)) 2) :=
    (isCompact_closedBall 0 2).uniformContinuousOn_of_continuous hh.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have htend : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually (Iio_mem_nhds hr_pos)] with k hk z hz
  have hz2 : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 2 :=
    closedBall_subset_closedBall (by norm_num) hz
  have hφ_cont : Continuous φ := (contDiff_normalizedRadialBump (n := 0)).continuous
  have hi₁ : Integrable (fun y ↦ h (z - y) * rescaledMollifier φ (δ k) y) volume :=
    integrable_mul_rescaledMollifier_of_locallyIntegrable (hδ_pos k) hφ_cont
      normalizedRadialBump_eq_zero_le hh.locallyIntegrable z
  have hi₂ : Integrable (fun y ↦ h z * rescaledMollifier φ (δ k) y) volume :=
    (integrable_rescaledMollifier (hδ_pos k) integrable_normalizedRadialBump).const_mul (h z)
  have hconst : h z = ∫ y, h z * rescaledMollifier φ (δ k) y := by
    rw [integral_const_mul, integral_rescaledMollifier (hδ_pos k),
      integral_normalizedRadialBump, mul_one]
  have hdiff : radialMollification φ (δ k) h z - h z =
      ∫ y, (h (z - y) - h z) * rescaledMollifier φ (δ k) y := by
    conv_lhs => rw [radialMollification_apply, hconst, ← integral_sub hi₁ hi₂]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    ring
  rw [Real.dist_eq, abs_sub_comm, ← Real.norm_eq_abs, hdiff]
  have hbound : ‖∫ y, (h (z - y) - h z) * rescaledMollifier φ (δ k) y‖ ≤ ε / 2 := by
    calc ‖∫ y, (h (z - y) - h z) * rescaledMollifier φ (δ k) y‖
        ≤ ∫ y, ‖(h (z - y) - h z) * rescaledMollifier φ (δ k) y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, (ε / 2) * rescaledMollifier φ (δ k) y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((integrable_rescaledMollifier (hδ_pos k)
              integrable_normalizedRadialBump).const_mul (ε / 2))
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          by_cases hy : ‖y‖ < δ k
          · have hzy2 : z - y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 2 := by
              rw [mem_closedBall_zero_iff] at hz ⊢
              calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
                _ ≤ 1 + δ k := add_le_add hz hy.le
                _ ≤ 1 + 1 := add_le_add le_rfl (hδ_le k)
                _ = 2 := by norm_num
            have hdist : dist (z - y) z < r := by
              have hny : ‖y‖ < r := hy.trans hk
              simpa [dist_eq_norm] using hny
            have hres_nn : 0 ≤ rescaledMollifier φ (δ k) y :=
              rescaledMollifier_nonneg (hδ_pos k).le normalizedRadialBump_nonneg y
            rw [norm_mul, Real.norm_of_nonneg hres_nn]
            refine mul_le_mul_of_nonneg_right ?_ hres_nn
            exact (hr_uc (z - y) hzy2 z hz2 hdist).le
          · push Not at hy
            dsimp only [φ]
            rw [rescaledMollifier_eq_zero_of_le_norm (hδ_pos k)
              normalizedRadialBump_eq_zero_le hy, mul_zero, mul_zero, norm_zero]
      _ = ε / 2 := by
          rw [integral_const_mul, integral_rescaledMollifier (hδ_pos k),
            integral_normalizedRadialBump, mul_one]
  linarith

private lemma integrableOn_mul_of_tsupport_subset
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    (χ : C_c(EuclideanSpace ℂ (Fin n), ℝ)) (hχU : tsupport χ ⊆ U)
    {h : EuclideanSpace ℂ (Fin n) → ℝ} (hh : ContinuousOn h U) :
    IntegrableOn (fun z ↦ χ z * h z) U volume := by
  have hind : Integrable (Set.indicator (tsupport χ) (fun z ↦ χ z * h z)) volume :=
    ((χ.continuous.continuousOn.mono hχU |>.mul (hh.mono hχU)).integrableOn_compact
      χ.hasCompactSupport).integrable_indicator (isClosed_tsupport χ).measurableSet
  refine hind.integrableOn.congr_fun (fun z _ ↦ ?_) hU.measurableSet
  by_cases hz : z ∈ tsupport χ
  · exact Set.indicator_of_mem hz _
  · rw [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, zero_mul]

private lemma isPlurisubharmonicOn_of_tendstoUniformlyOn_ball
    {u : ℕ → EuclideanSpace ℂ (Fin n) → ℝ} {u₀ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u₀ (closedBall 0 1))
    (hu_psh : ∀ k, IsPlurisubharmonicOn (fun z ↦ (u k z : EReal)) (ball 0 1))
    (huk_cont : ∀ k, ContinuousOn (u k) (ball 0 1))
    (hlim : TendstoUniformlyOn u u₀ atTop (closedBall 0 1)) :
    IsPlurisubharmonicOn (fun z ↦ (u₀ z : EReal)) (ball 0 1) := by
  rw [isPlurisubharmonicOn_coe_iff (hu_cont.mono ball_subset_closedBall)]
  intro z hz v hD
  have hcircle_lim : Tendsto (fun k ↦ Real.circleAverage (fun ζ ↦ u k (z + ζ • v)) 0 1) atTop
      (𝓝 (Real.circleAverage (fun ζ ↦ u₀ (z + ζ • v)) 0 1)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / (2 * π + 1)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim η hη_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hcont_k : Continuous (fun θ : ℝ ↦ u k (z + circleMap 0 1 θ • v)) :=
      (huk_cont k).comp_continuous (by fun_prop) fun θ ↦ hD ⟨circleMap 0 1 θ, by simp, rfl⟩
    have hcont_0 : Continuous (fun θ : ℝ ↦ u₀ (z + circleMap 0 1 θ • v)) :=
      (hu_cont.mono ball_subset_closedBall).comp_continuous (by fun_prop)
        fun θ ↦ hD ⟨circleMap 0 1 θ, by simp, rfl⟩
    have hint_k : IntervalIntegrable (fun θ ↦ u k (z + circleMap 0 1 θ • v)) volume 0 (2 * π) :=
      hcont_k.intervalIntegrable 0 (2 * π)
    have hint_0 : IntervalIntegrable (fun θ ↦ u₀ (z + circleMap 0 1 θ • v)) volume 0 (2 * π) :=
      hcont_0.intervalIntegrable 0 (2 * π)
    have hnorm : ‖Real.circleAverage (fun ζ ↦ u k (z + ζ • v)) 0 1 -
        Real.circleAverage (fun ζ ↦ u₀ (z + ζ • v)) 0 1‖ ≤
        (2 * π)⁻¹ * ((2 * π) * η) := by
      rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul, ← mul_sub,
        ← intervalIntegral.integral_sub hint_k hint_0, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
      calc ‖∫ θ in (0 : ℝ)..(2 * π),
              (u k (z + circleMap 0 1 θ • v) - u₀ (z + circleMap 0 1 θ • v))‖
          ≤ ∫ θ in (0 : ℝ)..(2 * π),
              ‖u k (z + circleMap 0 1 θ • v) - u₀ (z + circleMap 0 1 θ • v)‖ :=
            intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
        _ ≤ ∫ _θ in (0 : ℝ)..(2 * π), η := by
            refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
              (hint_k.sub hint_0).norm intervalIntegrable_const fun θ _ ↦ ?_
            have hmem : z + circleMap 0 1 θ • v ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 :=
              ball_subset_closedBall (hD ⟨circleMap 0 1 θ, by simp, rfl⟩)
            have hd := hN k hk _ hmem
            rw [Real.dist_eq, abs_sub_comm, ← Real.norm_eq_abs] at hd
            exact hd.le
        _ = (2 * π) * η := by simp [mul_comm]
    have hlt_eps : (2 * π)⁻¹ * ((2 * π) * η) < ε := by
      rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
      dsimp [η]
      exact div_lt_self hε (by linarith [Real.two_pi_pos])
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    exact hnorm.trans_lt hlt_eps
  have hz_lim : Tendsto (fun k ↦ u k z) atTop (𝓝 (u₀ z)) :=
    hlim.tendsto_at (ball_subset_closedBall hz)
  exact le_of_tendsto_of_tendsto hz_lim hcircle_lim
    (Eventually.of_forall fun k ↦ (hu_psh k).le_circleAverage (huk_cont k) hz hD)

private lemma tendstoUniformlyOn_of_uniformCauchySeqOn
    {u : ℕ → EuclideanSpace ℂ (Fin n) → ℝ} {S : Set (EuclideanSpace ℂ (Fin n))}
    (hcau : UniformCauchySeqOn u atTop S) :
    TendstoUniformlyOn u (fun z ↦ limUnder atTop (fun k ↦ u k z)) atTop S := by
  let u₀ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ limUnder atTop (fun k ↦ u k z)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hcau (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N, fun k hk z hz ↦ ?_⟩
  have hcz : CauchySeq (fun j ↦ u j z) :=
    Metric.cauchySeq_iff.mpr fun η hη ↦ by
      obtain ⟨M, hM⟩ := Metric.uniformCauchySeqOn_iff.mp hcau η hη
      exact ⟨M, fun i hi j hj ↦ hM i hi j hj z hz⟩
  have hlim_z : Tendsto (fun j ↦ u j z) atTop (𝓝 (u₀ z)) := hcz.tendsto_limUnder
  have hdist_le : dist (u₀ z) (u k z) ≤ ε / 2 := by
    refine le_of_tendsto (continuous_id.dist continuous_const |>.continuousAt.tendsto.comp hlim_z)
      (eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩)
    exact (hN j hj k hk z hz).le
  exact hdist_le.trans_lt (half_lt_self hε)

private lemma withDensity_add_const_smul_le
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : MeasurableSet Ω)
    {f₁ f₂ : EuclideanSpace ℂ (Fin n) → ℝ} {c : ℝ} (hf₂ : ∀ z ∈ Ω, 0 ≤ f₂ z) (hc : 0 ≤ c)
    (hle : ∀ z ∈ Ω, f₁ z ≤ f₂ z + c) :
    ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f₁ z))).restrict Ω ≤
      (volume.withDensity (fun z ↦ ENNReal.ofReal (f₂ z))).restrict Ω +
        (ENNReal.ofReal c • volume).restrict Ω := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [add_apply, Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.restrict_apply hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    withDensity_apply _ (hs.inter hΩ), withDensity_apply _ (hs.inter hΩ)]
  have hconst : ENNReal.ofReal c * volume (s ∩ Ω) =
      ∫⁻ _z in s ∩ Ω, ENNReal.ofReal c ∂volume := by
    rw [setLIntegral_const]
  rw [hconst, ← lintegral_add_right _ measurable_const]
  refine setLIntegral_mono' (hs.inter hΩ) fun z hz ↦ ?_
  rw [← ENNReal.ofReal_add (hf₂ z hz.2) hc]
  exact ENNReal.ofReal_le_ofReal (hle z hz.2)

end UnitBallHelpers

/-! ### Section 2: Unit-Ball Continuous Perron–Dirichlet Existence -/

section UnitBallDirichlet

/-- **Existence for the Bedford–Taylor complex Monge–Ampère Dirichlet problem on the unit ball
with continuous nonnegative data (`1 ≤ n`)**: for `f ∈ C(closedBall 0 1, [0, ∞))` and
`g ∈ C(sphere 0 1, ℝ)`, there exists `u ∈ C(closedBall 0 1, ℝ)` solving $(dd^c u)^n = f\,dV$ in
`ball 0 1` in the pluripotential sense and agreeing with `g` on `sphere 0 1`. -/
theorem bedfordTaylor_exists_dirichlet_unitBall {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1))
    (hf_nn : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 ≤ f z)
    {g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)) :
    ∃ u : EuclideanSpace ℂ (Fin n) → ℝ,
      ContinuousOn u (closedBall 0 1) ∧
      IsPluripotentialMASol (ball 0 1) (fun z _ ↦ f z) u ∧
      EqOn u g (sphere 0 1) := by
  let f_cm : C(closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, ℝ) :=
    ⟨fun x ↦ f x.1, hf_cont.domRestrict⟩
  obtain ⟨f₀, hf₀_nn, hf₀_res⟩ :=
    ContinuousMap.exists_restrict_eq_forall_mem_of_closed f_cm (t := Ici (0 : ℝ))
      (fun x ↦ hf_nn x.1 x.2) ⟨0, le_rfl⟩ isClosed_closedBall
  have hf₀_eq : EqOn f₀ f (closedBall 0 1) := fun z hz ↦ congrArg (fun m ↦ m ⟨z, hz⟩) hf₀_res
  let g_cm : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℝ) :=
    ⟨fun x ↦ g x.1, hg_cont.domRestrict⟩
  obtain ⟨g₀, hg₀_res⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere g_cm
  have hg₀_eq : EqOn g₀ g (sphere 0 1) := fun z hz ↦ congrArg (fun m ↦ m ⟨z, hz⟩) hg₀_res
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  let f_k : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k z ↦
    radialMollification normalizedRadialBump (δ k) f₀ z + δ k
  let g_k : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k z ↦
    radialMollification normalizedRadialBump (δ k) g₀ z
  have hf_k_c2 : ∀ k, ContDiff ℝ 2 (f_k k) := fun k ↦
    (contDiff_radialMollification (hδ_pos k) normalizedRadialBump_eq_zero_le
      contDiff_normalizedRadialBump f₀.continuous.locallyIntegrable).add contDiff_const
  have hf_k_pos : ∀ k z, 0 < f_k k z := fun k z ↦
    add_pos_of_nonneg_of_pos
      (radialMollification_nonneg (hδ_pos k).le normalizedRadialBump_nonneg hf₀_nn z)
      (hδ_pos k)
  have hg_k_c2 : ∀ k, ContDiff ℝ 2 (g_k k) := fun k ↦
    contDiff_radialMollification (hδ_pos k) normalizedRadialBump_eq_zero_le
      contDiff_normalizedRadialBump g₀.continuous.locallyIntegrable
  have hf_k_unif : TendstoUniformlyOn f_k f atTop (closedBall 0 1) := by
    have hm := tendstoUniformlyOn_radialMollification f₀.continuous
    have hδ_unif : TendstoUniformlyOn (fun (k : ℕ) (_ : EuclideanSpace ℂ (Fin n)) ↦ δ k)
        (fun _ ↦ (0 : ℝ)) atTop (closedBall 0 1) := by
      have ht : Tendsto δ atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
        filter_upwards [ht.eventually (Iio_mem_nhds hε)] with k hk z _
        simpa [Real.dist_eq, abs_of_pos (hδ_pos k)] using hk
    have hsum : TendstoUniformlyOn f_k (fun z ↦ f₀ z + 0) atTop (closedBall 0 1) :=
      hm.add hδ_unif
    exact hsum.congr_right fun z hz ↦ by simp [hf₀_eq hz]
  have hg_k_unif : TendstoUniformlyOn g_k g atTop (sphere 0 1) := by
    dsimp only [g_k, δ]
    exact ((tendstoUniformlyOn_radialMollification g₀.continuous).mono
      sphere_subset_closedBall).congr_right hg₀_eq
  let u : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k ↦ smoothBallPerronEnvelope n (f_k k) (g_k k)
  have hu_sol : ∀ k, ContinuousOn (u k) (closedBall 0 1) ∧
      IsPluripotentialMASol (ball 0 1) (fun z _ ↦ f_k k z) (u k) ∧
      EqOn (u k) (g_k k) (sphere 0 1) := fun k ↦
    bedfordTaylor_exists_dirichlet_unitBall_smooth hn (hf_k_c2 k)
      (fun z _ ↦ hf_k_pos k z) (hg_k_c2 k)
  have hu_cont : ∀ k, ContinuousOn (u k) (closedBall 0 1) := fun k ↦ (hu_sol k).1
  have hu_psh : ∀ k, IsPlurisubharmonicOn (fun z ↦ (u k z : EReal)) (ball 0 1) :=
    fun k ↦ (isPluripotentialMASol_iff _ _ _).mp (hu_sol k).2.1 |>.2.1
  have hu_meas : ∀ k, (bedfordTaylorMeasure (ball 0 1) (u k)).restrict (ball 0 1) =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f_k k z))).restrict (ball 0 1) :=
    fun k ↦ (isPluripotentialMASol_iff _ _ _).mp (hu_sol k).2.1 |>.2.2
  have hu_bdry : ∀ k, EqOn (u k) (g_k k) (sphere 0 1) := fun k ↦ (hu_sol k).2.2
  have hu_cau : UniformCauchySeqOn u atTop (closedBall 0 1) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let α : ℝ := ε / 3
    have hα : 0 < α := by dsimp [α]; positivity
    have hα_lt : 2 * α < ε := by dsimp [α]; linarith
    have hc_pos : 0 < (2 : ℝ) ^ n * α ^ n := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.uniformCauchySeqOn_iff.mp hg_k_unif.uniformCauchySeqOn α hα
    obtain ⟨N₂, hN₂⟩ :=
      Metric.uniformCauchySeqOn_iff.mp hf_k_unif.uniformCauchySeqOn ((2 : ℝ) ^ n * α ^ n) hc_pos
    have hbound : ∀ j k, max N₁ N₂ ≤ j → max N₁ N₂ ≤ k →
        ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, u k z - u j z ≤ 2 * α := by
      intro j k hj hk z hz
      have hj₁ : N₁ ≤ j := le_trans (le_max_left _ _) hj
      have hk₁ : N₁ ≤ k := le_trans (le_max_left _ _) hk
      have hj₂ : N₂ ≤ j := le_trans (le_max_right _ _) hj
      have hk₂ : N₂ ≤ k := le_trans (le_max_right _ _) hk
      let w₀ : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ u k y + α * (‖y‖ ^ 2 - 1)
      let w : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ w₀ y + (-α)
      have hq_cont : Continuous (fun y : EuclideanSpace ℂ (Fin n) ↦ α * (‖y‖ ^ 2 - 1)) :=
        continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)
      have hw₀_cont_cl : ContinuousOn w₀ (closedBall 0 1) :=
        (hu_cont k).add hq_cont.continuousOn
      have hw_cont_cl : ContinuousOn w (closedBall 0 1) :=
        hw₀_cont_cl.add continuousOn_const
      have hw₀_psh : IsPlurisubharmonicOn (fun y ↦ (w₀ y : EReal)) (ball 0 1) := by
        rw [show (fun y ↦ (w₀ y : EReal)) =
            (fun y ↦ (u k y : EReal)) + (fun y ↦ (α : EReal) * ((‖y‖ ^ 2 - 1 : ℝ) : EReal))
            from funext fun y ↦ by simp [w₀, EReal.coe_add, EReal.coe_mul]]
        exact (hu_psh k).add
          ((isPlurisubharmonicOn_norm_sq_sub_const 1 isOpen_ball).const_mul hα.le)
      have hw_psh : IsPlurisubharmonicOn (fun y ↦ (w y : EReal)) (ball 0 1) := by
        rw [show (fun y ↦ (w y : EReal)) =
            (fun y ↦ (w₀ y : EReal)) + (fun _ ↦ ((-α : ℝ) : EReal)) from
          funext fun y ↦ by simp [w, EReal.coe_add]]
        exact hw₀_psh.add (isPlurisubharmonicOn_coe_const (-α) (ball 0 1))
      have hmeas_le : (bedfordTaylorMeasure (ball 0 1) (u j)).restrict (ball 0 1) ≤
          (bedfordTaylorMeasure (ball 0 1) w).restrict (ball 0 1) := by
        rw [hu_meas j,
          bedfordTaylorMeasure_add_const isOpen_ball (hw₀_cont_cl.mono ball_subset_closedBall)
            hw₀_psh (-α)]
        have hpert := bedfordTaylorMeasure_add_norm_sq_ge hn isOpen_ball
          ((hu_cont k).mono ball_subset_closedBall) (hu_psh k) 1 hα.le
        rw [hu_meas k] at hpert
        refine le_trans ?_ hpert
        refine withDensity_add_const_smul_le isOpen_ball.measurableSet
          (fun y _ ↦ (hf_k_pos k y).le) hc_pos.le fun y hy ↦ ?_
        have hd := hN₂ j hj₂ k hk₂ y (ball_subset_closedBall hy)
        rw [Real.dist_eq, abs_sub_lt_iff] at hd
        linarith
      have hfr_sub : frontier (ball (0 : EuclideanSpace ℂ (Fin n)) 1) ⊆ sphere 0 1 := by
        intro y hy
        have hcl : ‖y‖ ≤ 1 := by simpa using closure_ball_subset_closedBall hy.1
        have hnot : ¬ ‖y‖ < 1 := by simpa [isOpen_ball.interior_eq] using hy.2
        exact mem_sphere_zero_iff_norm.mpr (le_antisymm hcl (not_lt.mp hnot))
      have hfr_le : ∀ y ∈ frontier (ball (0 : EuclideanSpace ℂ (Fin n)) 1), w y ≤ u j y := by
        intro y hy
        have hy_s : y ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := hfr_sub hy
        have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy_s
        have hwy : w y = g_k k y - α := by
          dsimp [w, w₀]
          rw [hy_norm, one_pow, sub_self, mul_zero, add_zero, hu_bdry k hy_s, sub_eq_add_neg]
        have hdy : |g_k k y - g_k j y| < α := by
          simpa [Real.dist_eq, abs_sub_comm] using hN₁ j hj₁ k hk₁ y hy_s
        rw [abs_sub_lt_iff] at hdy
        rw [hwy, hu_bdry j hy_s]
        linarith
      have hcomp := bedfordTaylor_comparison_principle_of_riesz hn isOpen_ball isBounded_ball
        (hw_cont_cl.mono closure_ball_subset_closedBall)
        ((hu_cont j).mono closure_ball_subset_closedBall) hw_psh (hu_psh j) hmeas_le hfr_le
      have hw_le_u : w z ≤ u j z := by
        rcases mem_closedBall_zero_iff.mp hz |> lt_or_eq_of_le with hlt | heq
        · exact hcomp z (mem_ball_zero_iff.mpr hlt)
        · have hz_s : z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
            mem_sphere_zero_iff_norm.mpr heq
          have hdz : |g_k k z - g_k j z| < α := by
            simpa [Real.dist_eq, abs_sub_comm] using hN₁ j hj₁ k hk₁ z hz_s
          rw [abs_sub_lt_iff] at hdz
          dsimp [w, w₀]
          rw [heq, one_pow, sub_self, mul_zero, add_zero, hu_bdry k hz_s, hu_bdry j hz_s]
          linarith
      have hq_lb : -α ≤ α * (‖z‖ ^ 2 - 1) := by nlinarith [norm_nonneg z]
      dsimp [w, w₀] at hw_le_u
      linarith
    refine ⟨max N₁ N₂, fun j hj k hk z hz ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨(hbound k j hk hj z hz).trans_lt hα_lt, (hbound j k hj hk z hz).trans_lt hα_lt⟩
  let u₀ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ limUnder atTop (fun k ↦ u k z)
  have hu₀_unif : TendstoUniformlyOn u u₀ atTop (closedBall 0 1) :=
    tendstoUniformlyOn_of_uniformCauchySeqOn hu_cau
  have hu₀_cont : ContinuousOn u₀ (closedBall 0 1) :=
    hu₀_unif.continuousOn (Eventually.of_forall hu_cont).frequently
  have hu₀_psh : IsPlurisubharmonicOn (fun z ↦ (u₀ z : EReal)) (ball 0 1) :=
    isPlurisubharmonicOn_of_tendstoUniformlyOn_ball hu₀_cont hu_psh
      (fun k ↦ (hu_cont k).mono ball_subset_closedBall) hu₀_unif
  have hu₀_bdry : EqOn u₀ g (sphere 0 1) := fun z hz ↦ by
    have h1 : Tendsto (fun k ↦ u k z) atTop (𝓝 (u₀ z)) :=
      hu₀_unif.tendsto_at (sphere_subset_closedBall hz)
    have h2 : Tendsto (fun k ↦ u k z) atTop (𝓝 (g z)) := by
      simpa only [hu_bdry _ hz] using hg_k_unif.tendsto_at hz
    exact tendsto_nhds_unique h1 h2
  refine ⟨u₀, hu₀_cont, (isPluripotentialMASol_iff _ _ _).mpr
    ⟨hu₀_cont.mono ball_subset_closedBall, hu₀_psh, ?_⟩, hu₀_bdry⟩
  have hbt₀ : IsBedfordTaylorMeasureOn (ball 0 1) u₀ (bedfordTaylorMeasure (ball 0 1) u₀) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure isOpen_ball
        (hu₀_cont.mono ball_subset_closedBall) hu₀_psh⟩
  have hν_fin : ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ ball 0 1 →
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f z))) K < ⊤ := fun K hK hK_sub ↦ by
    rw [withDensity_apply _ hK.measurableSet]
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
      (hf_cont.mono (hK_sub.trans ball_subset_closedBall))
    have hle : ∫⁻ z in K, ENNReal.ofReal (f z) ∂volume ≤
        ∫⁻ _z in K, ENNReal.ofReal (max M₀ 0) ∂volume :=
      setLIntegral_mono' hK.measurableSet fun z hz ↦
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hM₀ z hz).trans (le_max_left M₀ 0)))
    rw [setLIntegral_const] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)
  refine measure_restrict_eq_of_integral_cc_eq isOpen_ball hbt₀.2.1 hν_fin fun χ hχΩ ↦ ?_
  have ht_bt : Tendsto (fun k ↦ ∫ z in ball 0 1, χ z ∂(bedfordTaylorMeasure (ball 0 1) (u k)))
      atTop (𝓝 (∫ z in ball 0 1, χ z ∂(bedfordTaylorMeasure (ball 0 1) u₀))) :=
    isBedfordTaylorMeasureOn_tendstoLocallyUniformlyOn isOpen_ball
      (fun k ↦ (hu_cont k).mono ball_subset_closedBall) hu_psh
      (hu₀_cont.mono ball_subset_closedBall) hu₀_psh
      (hu₀_unif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn χ hχΩ
  have hint_k : ∀ k, ∫ z in ball 0 1, χ z ∂(bedfordTaylorMeasure (ball 0 1) (u k)) =
      ∫ z in ball 0 1, χ z * f_k k z ∂volume := fun k ↦ by
    rw [hu_meas k]
    change ∫ z in ball 0 1, χ z ∂((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
      (fun z ↦ ENNReal.ofReal (f_k k z))) = _
    have hm : AEMeasurable (fun z ↦ ENNReal.ofReal (f_k k z)) (volume.restrict (ball 0 1)) :=
      (ENNReal.continuous_ofReal.comp (hf_k_c2 k).continuous).aemeasurable
    have htop : ∀ᵐ z ∂(volume.restrict (ball 0 1)), ENNReal.ofReal (f_k k z) < ⊤ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm htop χ isOpen_ball.measurableSet]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hf_k_pos k z).le, smul_eq_mul, mul_comm]
  have hint_lim : Tendsto (fun k ↦ ∫ z in ball 0 1, χ z * f_k k z ∂volume) atTop
      (𝓝 (∫ z in ball 0 1, χ z * f z ∂volume)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := χ.hasCompactSupport.exists_bound_of_continuousOn χ.continuous.continuousOn
    let Mχ : ℝ := max M₀ 0
    let Vχ : ℝ := volume.real (tsupport χ)
    have hMχ_nn : 0 ≤ Mχ := le_max_right M₀ 0
    have hVχ_nn : 0 ≤ Vχ := ENNReal.toReal_nonneg
    let δ₀ : ℝ := ε / (Mχ * Vχ + 1)
    have hδ₀_pos : 0 < δ₀ := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hf_k_unif δ₀ hδ₀_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hi_k : IntegrableOn (fun z ↦ χ z * f_k k z) (ball 0 1) volume :=
      integrableOn_mul_of_tsupport_subset isOpen_ball χ hχΩ (hf_k_c2 k).continuous.continuousOn
    have hi_0 : IntegrableOn (fun z ↦ χ z * f z) (ball 0 1) volume :=
      integrableOn_mul_of_tsupport_subset isOpen_ball χ hχΩ (hf_cont.mono ball_subset_closedBall)
    have hi_diff : IntegrableOn (fun z ↦ χ z * (f_k k z - f z)) (ball 0 1) volume :=
      integrableOn_mul_of_tsupport_subset isOpen_ball χ hχΩ
        ((hf_k_c2 k).continuous.continuousOn.sub (hf_cont.mono ball_subset_closedBall))
    have hsub_eq : (∫ z in ball 0 1, χ z * f_k k z ∂volume) -
        (∫ z in ball 0 1, χ z * f z ∂volume) =
        ∫ z in ball 0 1, χ z * (f_k k z - f z) ∂volume := by
      rw [← integral_sub hi_k hi_0]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by ring
    have hind_int : IntegrableOn (Set.indicator (tsupport χ) (fun _ ↦ Mχ * δ₀))
        (ball 0 1) volume :=
      (integrableOn_const (hs := χ.hasCompactSupport.measure_lt_top.ne)).integrable_indicator
        (isClosed_tsupport χ).measurableSet |>.integrableOn
    have hnorm : ‖(∫ z in ball 0 1, χ z * f_k k z ∂volume) -
        (∫ z in ball 0 1, χ z * f z ∂volume)‖ ≤
        (Mχ * δ₀) * Vχ := by
      rw [hsub_eq]
      calc ‖∫ z in ball 0 1, χ z * (f_k k z - f z) ∂volume‖
          ≤ ∫ z in ball 0 1, ‖χ z * (f_k k z - f z)‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z in ball 0 1, Set.indicator (tsupport χ) (fun _ ↦ Mχ * δ₀) z ∂volume := by
            refine setIntegral_mono_on hi_diff.norm hind_int isOpen_ball.measurableSet
              fun z hz ↦ ?_
            by_cases hzs : z ∈ tsupport χ
            · rw [Set.indicator_of_mem hzs, norm_mul, Real.norm_eq_abs]
              have hχ_bd : ‖χ z‖ ≤ Mχ := (hM₀ z hzs).trans (le_max_left M₀ 0)
              have hf_bd : |f_k k z - f z| ≤ δ₀ := by
                simpa [Real.dist_eq, abs_sub_comm] using
                  (hN k hk z (ball_subset_closedBall hz)).le
              exact mul_le_mul hχ_bd hf_bd (abs_nonneg _) hMχ_nn
            · rw [Set.indicator_of_notMem hzs, image_eq_zero_of_notMem_tsupport hzs, zero_mul,
                norm_zero]
        _ = (Mχ * δ₀) * Vχ := by
            rw [setIntegral_indicator (isClosed_tsupport χ).measurableSet,
              inter_eq_right.mpr hχΩ, setIntegral_const, smul_eq_mul, mul_comm]
    have hlt : (Mχ * δ₀) * Vχ < ε := by
      have heq : (Mχ * δ₀) * Vχ = ε * (Mχ * Vχ / (Mχ * Vχ + 1)) := by
        dsimp [δ₀]; ring
      rw [heq]
      exact mul_lt_of_lt_one_right hε (div_lt_one (by positivity) |>.mpr (by linarith))
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    exact hnorm.trans_lt hlt
  have hint_rhs : ∫ z in ball 0 1, χ z * f z ∂volume =
      ∫ z in ball 0 1, χ z ∂((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f z))) := by
    have hm : AEMeasurable (fun z ↦ ENNReal.ofReal (f z)) (volume.restrict (ball 0 1)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (hf_cont.mono ball_subset_closedBall)).aemeasurable isOpen_ball.measurableSet
    have htop : ∀ᵐ z ∂(volume.restrict (ball 0 1)), ENNReal.ofReal (f z) < ⊤ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm htop χ isOpen_ball.measurableSet]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    rw [ENNReal.toReal_ofReal (hf_nn z (ball_subset_closedBall hz)), smul_eq_mul, mul_comm]
  simp_rw [hint_k] at ht_bt
  rw [← hint_rhs]
  exact tendsto_nhds_unique ht_bt hint_lim

end UnitBallDirichlet

/-! ### Section 3: Affine Transformation and General-Ball Existence -/

section GeneralBallDirichlet

variable {n : ℕ}

private lemma affineBallHomeo_mem_ball {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    (w : EuclideanSpace ℂ (Fin n)) :
    z₀ + r • w ∈ ball z₀ r ↔ w ∈ ball 0 1 := by
  rw [mem_ball_iff_norm, mem_ball_zero_iff, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr.le, mul_lt_iff_lt_one_right hr]

private lemma affineBallHomeo_mem_closedBall {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    (w : EuclideanSpace ℂ (Fin n)) :
    z₀ + r • w ∈ closedBall z₀ r ↔ w ∈ closedBall 0 1 := by
  rw [mem_closedBall_iff_norm, mem_closedBall_zero_iff, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr.le, mul_le_iff_le_one_right hr]

private lemma affineBallHomeo_mem_sphere {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    (w : EuclideanSpace ℂ (Fin n)) :
    z₀ + r • w ∈ sphere z₀ r ↔ w ∈ sphere 0 1 := by
  rw [mem_sphere_iff_norm, mem_sphere_zero_iff_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr.le, mul_eq_left₀ hr.ne']

private lemma isPlurisubharmonicOn_comp_affine_ball
    {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    {U : Set (EuclideanSpace ℂ (Fin n))} {V : Set (EuclideanSpace ℂ (Fin n))}
    (hUV : MapsTo (fun z ↦ r⁻¹ • (z - z₀)) U V)
    {v : EuclideanSpace ℂ (Fin n) → ℝ} (hv_cont : ContinuousOn v V)
    (hv_psh : IsPlurisubharmonicOn (fun w ↦ (v w : EReal)) V) :
    IsPlurisubharmonicOn (fun z ↦ (v (r⁻¹ • (z - z₀)) : EReal)) U := by
  let A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ r⁻¹ • (z - z₀)
  have hA_cont : Continuous A := by fun_prop
  change IsPlurisubharmonicOn (fun z ↦ ((v ∘ A) z : EReal)) U
  rw [isPlurisubharmonicOn_coe_iff (hv_cont.comp hA_cont.continuousOn hUV)]
  intro z hz ξ hD
  have hA_add : ∀ ζ : ℂ, A (z + ζ • ξ) = A z + ζ • (r⁻¹ • ξ) := fun ζ ↦ by
    dsimp [A]
    rw [show z + ζ • ξ - z₀ = (z - z₀) + ζ • ξ by abel, smul_add, smul_comm r⁻¹ ζ ξ]
  have hD' : (fun ζ : ℂ ↦ A z + ζ • (r⁻¹ • ξ)) '' closedBall (0 : ℂ) 1 ⊆ V := by
    rintro _ ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [← hA_add ζ]
    exact hUV (hD ⟨ζ, hζ, rfl⟩)
  have havg := hv_psh.le_circleAverage hv_cont (hUV hz) hD'
  dsimp only [Function.comp_apply]
  simpa only [hA_add, A] using havg

private lemma integral_image_affine_ball {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    {V : Set (EuclideanSpace ℂ (Fin n))} (hV : MeasurableSet V)
    (h : EuclideanSpace ℂ (Fin n) → ℝ) :
    ∫ z in (fun w ↦ z₀ + r • w) '' V, h z ∂volume =
      ∫ w in V, r ^ (2 * n) * h (z₀ + r • w) ∂volume := by
  let B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun w ↦ z₀ + r • w
  have hB_C : ∀ w, HasFDerivAt B ((r : ℂ) • ContinuousLinearMap.id ℂ
      (EuclideanSpace ℂ (Fin n))) w := fun w ↦ by
    have hB_eq : B = fun y ↦ z₀ + (r : ℂ) • y := funext fun y ↦ rfl
    rw [hB_eq]
    exact ((hasFDerivAt_id w).const_smul (r : ℂ)).const_add z₀
  have hB_R : ∀ w, HasFDerivAt B (fderiv ℝ B w) w := fun w ↦
    ((hB_C w).restrictScalars ℝ).differentiableAt.hasFDerivAt
  have hdet : ∀ w, |(fderiv ℝ B w).det| = r ^ (2 * n) := fun w ↦ by
    rw [abs_det_fderiv_real_eq_normSq (hB_C w).differentiableAt, (hB_C w).fderiv,
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
      finrank_euclideanSpace_fin, map_pow, Complex.normSq_ofReal, ← sq, ← pow_mul]
  have hInj : InjOn B V := fun x _ y _ hxy ↦ by
    dsimp [B] at hxy
    exact smul_right_injective _ hr.ne' (add_left_cancel hxy)
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hV
    (fun w _ ↦ (hB_R w).hasFDerivWithinAt) hInj h]
  refine setIntegral_congr_fun hV fun w _ ↦ ?_
  rw [hdet w, smul_eq_mul]

private lemma bedfordTaylorMeasure_comp_affine_ball
    {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℂ (Fin n) → ℝ} (hv_cont : ContinuousOn v (ball 0 1))
    (hv_psh : IsPlurisubharmonicOn (fun w ↦ (v w : EReal)) (ball 0 1))
    (χ : C_c(EuclideanSpace ℂ (Fin n), ℝ)) (hχ_sub : tsupport χ ⊆ ball z₀ r) :
    ∫ z in ball z₀ r, χ z ∂(bedfordTaylorMeasure (ball z₀ r) (fun z ↦ v (r⁻¹ • (z - z₀)))) =
      ∫ w in ball 0 1, χ (z₀ + r • w) ∂(bedfordTaylorMeasure (ball 0 1) v) := by
  let B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun w ↦ z₀ + r • w
  let A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ r⁻¹ • (z - z₀)
  let B_homeo : EuclideanSpace ℂ (Fin n) ≃ₜ EuclideanSpace ℂ (Fin n) :=
    { toFun := B
      invFun := A
      left_inv := fun w ↦ by dsimp [A, B]; simp [smul_smul, hr.ne']
      right_inv := fun z ↦ by dsimp [A, B]; simp [smul_smul, hr.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let χ₀ : C_c(EuclideanSpace ℂ (Fin n), ℝ) :=
    { toFun := fun w ↦ χ (B w)
      continuous_toFun := χ.continuous.comp B_homeo.continuous
      hasCompactSupport' := by
        change HasCompactSupport (χ ∘ B_homeo)
        exact χ.hasCompactSupport.comp_homeomorph B_homeo }
  have hts_eq : tsupport χ₀ = B_homeo ⁻¹' tsupport χ := by
    change closure (Function.support (χ ∘ B_homeo)) = B_homeo ⁻¹' closure (Function.support χ)
    rw [Function.support_comp_eq_preimage, B_homeo.preimage_closure]
  have hχ₀_sub : tsupport χ₀ ⊆ ball 0 1 := fun w hw ↦ by
    rw [hts_eq, mem_preimage] at hw
    exact (affineBallHomeo_mem_ball hr w).mp (hχ_sub hw)
  obtain ⟨V, ψ, hV_open, hKV, hV_sub, hψ_reg, hψ_lim⟩ :=
    exists_c3_psh_tendstoUniformlyOn isOpen_ball hv_cont hv_psh χ₀.hasCompactSupport hχ₀_sub
  let U : Set (EuclideanSpace ℂ (Fin n)) := B '' V
  have hU_eq : U = B_homeo.symm ⁻¹' V := by
    ext z
    simp only [U, mem_image, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change B_homeo.symm (B_homeo w) ∈ V
      rw [B_homeo.symm_apply_apply]
      exact hw
    · intro hz
      exact ⟨B_homeo.symm z, hz, B_homeo.apply_symm_apply z⟩
  have hU_open : IsOpen U := hU_eq ▸ hV_open.preimage B_homeo.symm.continuous
  have hUV : MapsTo A U V := fun z hz ↦ by
    rw [hU_eq, mem_preimage] at hz
    exact hz
  have hU_sub : U ⊆ ball z₀ r := fun z hz ↦ by
    obtain ⟨w, hw, rfl⟩ := hz
    exact (affineBallHomeo_mem_ball hr w).mpr (hV_sub hw)
  have hχU : tsupport χ ⊆ U := fun z hz ↦ by
    rw [hU_eq, mem_preimage]
    refine hKV ?_
    rw [hts_eq, mem_preimage]
    simpa [B_homeo.apply_symm_apply z] using hz
  let u : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ v (A z)
  have hu_maps : MapsTo A (ball z₀ r) (ball 0 1) := fun z hz ↦ by
    have heq : z = B (A z) := (B_homeo.apply_symm_apply z).symm
    rw [heq, affineBallHomeo_mem_ball hr] at hz
    exact hz
  have hu_cont : ContinuousOn u (ball z₀ r) :=
    hv_cont.comp B_homeo.symm.continuous.continuousOn hu_maps
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball z₀ r) :=
    isPlurisubharmonicOn_comp_affine_ball hu_maps hv_cont hv_psh
  have hbt_u : IsBedfordTaylorMeasureOn (ball z₀ r) u (bedfordTaylorMeasure (ball z₀ r) u) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure isOpen_ball hu_cont hu_psh⟩
  have hbt_v : IsBedfordTaylorMeasureOn (ball 0 1) v (bedfordTaylorMeasure (ball 0 1) v) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure isOpen_ball hv_cont hv_psh⟩
  let φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k z ↦ ψ k (A z)
  have hA_cd : ContDiff ℂ 2 A := by
    have hA_eq : A = fun z ↦ ((r⁻¹ : ℝ) : ℂ) • (z - z₀) := funext fun z ↦ rfl
    rw [hA_eq]
    exact (contDiff_id.sub contDiff_const).const_smul ((r⁻¹ : ℝ) : ℂ)
  have hφ_reg : ∀ k, ContDiffOn ℝ 2 (φ k) U ∧
      IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) U := fun k ↦ by
    have hψ2 : ContDiffOn ℝ 2 (ψ k) V := (hψ_reg k).1.of_le (by norm_num)
    refine ⟨hψ2.comp ((hA_cd.restrict_scalars ℝ).contDiffOn) hUV, ?_⟩
    exact isPlurisubharmonicOn_comp_affine_ball hUV hψ2.continuousOn (hψ_reg k).2
  have hφ_lim : TendstoLocallyUniformlyOn φ u atTop U :=
    hψ_lim.comp A hUV B_homeo.symm.continuous.continuousOn
  have ht_u := hbt_u.2.2 U hU_open hU_sub φ hφ_reg hφ_lim χ hχU
  have ht_v := hbt_v.2.2 V hV_open hV_sub ψ
    (fun k ↦ ⟨(hψ_reg k).1.of_le (by norm_num), (hψ_reg k).2⟩) hψ_lim χ₀ hKV
  have hint_eq_u : ∫ z in U, χ z ∂(bedfordTaylorMeasure (ball z₀ r) u) =
      ∫ z in ball z₀ r, χ z ∂(bedfordTaylorMeasure (ball z₀ r) u) :=
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.measurableSet.nullMeasurableSet
      hU_sub (Eventually.of_forall fun z ⟨_, hzU⟩ ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hzU (hχU h))).symm
  have hint_eq_v : ∫ w in V, χ₀ w ∂(bedfordTaylorMeasure (ball 0 1) v) =
      ∫ w in ball 0 1, χ₀ w ∂(bedfordTaylorMeasure (ball 0 1) v) :=
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.measurableSet.nullMeasurableSet
      hV_sub (Eventually.of_forall fun w ⟨_, hwV⟩ ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hwV (hKV h))).symm
  have hA_fderiv : ∀ z, HasFDerivAt A (((r⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ
      (EuclideanSpace ℂ (Fin n))) z := fun z ↦ by
    have hA_eq : A = fun y ↦ ((r⁻¹ : ℝ) : ℂ) • (y - z₀) := funext fun y ↦ rfl
    rw [hA_eq]
    exact ((hasFDerivAt_id (𝕜 := ℂ) z).sub_const z₀).const_smul ((r⁻¹ : ℝ) : ℂ)
  have hscale : ∀ k, ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume =
      ∫ w in V, χ₀ w * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) w) ∂volume := fun k ↦ by
    dsimp [U]
    rw [integral_image_affine_ball hr hV_open.measurableSet]
    refine setIntegral_congr_fun hV_open.measurableSet fun w hw ↦ ?_
    have hψ_at : ContDiffAt ℝ 2 (ψ k) (A (B w)) := by
      have hw' : A (B w) ∈ V := by simpa [A, B, smul_smul, hr.ne'] using hw
      exact ((hψ_reg k).1.of_le (by norm_num)).contDiffAt (hV_open.mem_nhds hw')
    have hhess : complexHessianOp n (φ k) (B w) =
        r⁻¹ ^ (2 * n) * complexHessianOp n (ψ k) w := by
      change complexHessianOp n (fun y ↦ ψ k (A y)) (B w) = _
      rw [complexHessianOp_comp_contDiffAt hψ_at hA_cd.contDiffAt, (hA_fderiv (B w)).fderiv,
        ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
        finrank_euclideanSpace_fin, map_pow, Complex.normSq_ofReal, ← sq, ← pow_mul]
      have hAB : A (B w) = w := B_homeo.left_inv w
      rw [hAB]
    rw [hhess]
    have hpow : r ^ (2 * n) * r⁻¹ ^ (2 * n) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
    calc r ^ (2 * n) * (χ (B w) * ((2 : ℝ) ^ n * (r⁻¹ ^ (2 * n) * complexHessianOp n (ψ k) w)))
        = (r ^ (2 * n) * r⁻¹ ^ (2 * n)) *
            (χ (B w) * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) w)) := by ring
      _ = χ₀ w * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) w) := by rw [hpow, one_mul]; rfl
  simp_rw [hscale] at ht_u
  rw [← hint_eq_u]
  change _ = ∫ w in ball 0 1, χ₀ w ∂(bedfordTaylorMeasure (ball 0 1) v)
  rw [← hint_eq_v]
  exact tendsto_nhds_unique ht_u ht_v

/-- **Existence for the Bedford–Taylor complex Monge–Ampère Dirichlet problem on general Euclidean
balls (`1 ≤ n`)**: for `z₀ ∈ ℂⁿ`, `r > 0`, `f ∈ C(closedBall z₀ r, [0, ∞))`, and
`g ∈ C(sphere z₀ r, ℝ)`, there exists `u ∈ C(closedBall z₀ r, ℝ)` solving $(dd^c u)^n = f\,dV$ in
`ball z₀ r` in the pluripotential sense and agreeing with `g` on `sphere z₀ r`. -/
theorem exists_isPluripotentialMASol_ball_dirichlet {n : ℕ} (hn : 1 ≤ n)
    {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closedBall z₀ r))
    (hf_nn : ∀ z ∈ closedBall z₀ r, 0 ≤ f z)
    {g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hg_cont : ContinuousOn g (sphere z₀ r)) :
    ∃ u : EuclideanSpace ℂ (Fin n) → ℝ,
      ContinuousOn u (closedBall z₀ r) ∧
      IsPluripotentialMASol (ball z₀ r) (fun z _ ↦ f z) u ∧
      EqOn u g (sphere z₀ r) := by
  let B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun w ↦ z₀ + r • w
  let A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ r⁻¹ • (z - z₀)
  let fTilde : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ r ^ (2 * n) * f (B w)
  let gTilde : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ g (B w)
  have hfTilde_cont : ContinuousOn fTilde (closedBall 0 1) :=
    continuousOn_const.mul (hf_cont.comp (by fun_prop) fun w hw ↦
      (affineBallHomeo_mem_closedBall hr w).mpr hw)
  have hfTilde_nn : ∀ w ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1, 0 ≤ fTilde w := fun w hw ↦
    mul_nonneg (by positivity) (hf_nn (B w) ((affineBallHomeo_mem_closedBall hr w).mpr hw))
  have hgTilde_cont : ContinuousOn gTilde (sphere 0 1) :=
    hg_cont.comp (by fun_prop) fun w hw ↦ (affineBallHomeo_mem_sphere hr w).mpr hw
  obtain ⟨v, hv_cont, hv_sol, hv_bdry⟩ :=
    bedfordTaylor_exists_dirichlet_unitBall hn hfTilde_cont hfTilde_nn hgTilde_cont
  obtain ⟨hv_cont_ball, hv_psh, hv_meas⟩ := (isPluripotentialMASol_iff _ _ _).mp hv_sol
  let u : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ v (A z)
  have hA_maps_cl : MapsTo A (closedBall z₀ r) (closedBall 0 1) := fun z hz ↦ by
    have heq : z = B (A z) := by dsimp [A, B]; simp [smul_smul, hr.ne']
    rw [heq, affineBallHomeo_mem_closedBall hr] at hz
    exact hz
  have hA_maps_ball : MapsTo A (ball z₀ r) (ball 0 1) := fun z hz ↦ by
    have heq : z = B (A z) := by dsimp [A, B]; simp [smul_smul, hr.ne']
    rw [heq, affineBallHomeo_mem_ball hr] at hz
    exact hz
  have hu_cont : ContinuousOn u (closedBall z₀ r) :=
    hv_cont.comp (by fun_prop) hA_maps_cl
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball z₀ r) :=
    isPlurisubharmonicOn_comp_affine_ball hA_maps_ball hv_cont_ball hv_psh
  have hu_bdry : EqOn u g (sphere z₀ r) := fun z hz ↦ by
    have hAz : A z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      have heq : z = B (A z) := by dsimp [A, B]; simp [smul_smul, hr.ne']
      rw [heq, affineBallHomeo_mem_sphere hr] at hz
      exact hz
    have heq : B (A z) = z := by dsimp [A, B]; simp [smul_smul, hr.ne']
    dsimp [u]
    rw [hv_bdry hAz]
    dsimp [gTilde]
    rw [heq]
  refine ⟨u, hu_cont, (isPluripotentialMASol_iff _ _ _).mpr
    ⟨hu_cont.mono ball_subset_closedBall, hu_psh, ?_⟩, hu_bdry⟩
  have hbt_u : IsBedfordTaylorMeasureOn (ball z₀ r) u (bedfordTaylorMeasure (ball z₀ r) u) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure isOpen_ball
        (hu_cont.mono ball_subset_closedBall) hu_psh⟩
  have hν_fin : ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ ball z₀ r →
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f z))) K < ⊤ := fun K hK hK_sub ↦ by
    rw [withDensity_apply _ hK.measurableSet]
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
      (hf_cont.mono (hK_sub.trans ball_subset_closedBall))
    have hle : ∫⁻ z in K, ENNReal.ofReal (f z) ∂volume ≤
        ∫⁻ _z in K, ENNReal.ofReal (max M₀ 0) ∂volume :=
      setLIntegral_mono' hK.measurableSet fun z hz ↦
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hM₀ z hz).trans (le_max_left M₀ 0)))
    rw [setLIntegral_const] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)
  refine measure_restrict_eq_of_integral_cc_eq isOpen_ball hbt_u.2.1 hν_fin fun χ hχ_sub ↦ ?_
  rw [bedfordTaylorMeasure_comp_affine_ball hr hv_cont_ball hv_psh χ hχ_sub]
  change ∫ w, χ (B w) ∂((bedfordTaylorMeasure (ball 0 1) v).restrict (ball 0 1)) = _
  rw [hv_meas]
  change ∫ w in ball 0 1, χ (B w) ∂((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
    (fun w ↦ ENNReal.ofReal (fTilde w))) = _
  have hm_v : AEMeasurable (fun w ↦ ENNReal.ofReal (fTilde w)) (volume.restrict (ball 0 1)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (hfTilde_cont.mono ball_subset_closedBall)).aemeasurable isOpen_ball.measurableSet
  have htop_v : ∀ᵐ w ∂(volume.restrict (ball 0 1)), ENNReal.ofReal (fTilde w) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm_v htop_v (fun w ↦ χ (B w))
    isOpen_ball.measurableSet]
  have hball_im : B '' ball (0 : EuclideanSpace ℂ (Fin n)) 1 = ball z₀ r := by
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (affineBallHomeo_mem_ball hr w).mpr hw
    · intro hz
      refine ⟨A z, ?_, ?_⟩
      · have heq : z = B (A z) := by dsimp [A, B]; simp [smul_smul, hr.ne']
        rw [heq, affineBallHomeo_mem_ball hr] at hz
        exact hz
      · dsimp [A, B]; simp [smul_smul, hr.ne']
  have hcov : ∫ z in ball z₀ r, χ z * f z ∂volume =
      ∫ w in ball 0 1, χ (B w) * fTilde w ∂volume := by
    rw [← hball_im, integral_image_affine_ball hr isOpen_ball.measurableSet]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ ?_
    dsimp [fTilde, B]
    ring
  have hlhs_eq : ∫ w in ball 0 1, (ENNReal.ofReal (fTilde w)).toReal • χ (B w) ∂volume =
      ∫ w in ball 0 1, χ (B w) * fTilde w ∂volume :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun w hw ↦ by
      rw [ENNReal.toReal_ofReal (hfTilde_nn w (ball_subset_closedBall hw)), smul_eq_mul, mul_comm]
  have hrhs_eq : ∫ z in ball z₀ r, χ z ∂((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
      (fun z ↦ ENNReal.ofReal (f z))) = ∫ z in ball z₀ r, χ z * f z ∂volume := by
    have hm_u : AEMeasurable (fun z ↦ ENNReal.ofReal (f z)) (volume.restrict (ball z₀ r)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (hf_cont.mono ball_subset_closedBall)).aemeasurable isOpen_ball.measurableSet
    have htop_u : ∀ᵐ z ∂(volume.restrict (ball z₀ r)), ENNReal.ofReal (f z) < ⊤ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm_u htop_u χ
      isOpen_ball.measurableSet]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    rw [ENNReal.toReal_ofReal (hf_nn z (ball_subset_closedBall hz)), smul_eq_mul, mul_comm]
  rw [hlhs_eq, ← hcov, hrhs_eq]

end GeneralBallDirichlet

end Complex
