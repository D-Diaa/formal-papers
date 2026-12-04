module

public import PaperLib.Analysis.ODE.BriotBouquet.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Briot–Bouquet Existence, Disk Uniqueness, and Examples

This module establishes local holomorphic existence, open-disk uniqueness, and convergent
power-series representations for positive-spectrum diagonal and diagonalizable matrix Briot–Bouquet
regular-singular differential systems on open disks in `ℂ`:

1. **Diagonal Briot–Bouquet existence (`PaperLib.ODE.exists_analyticOnNhd_diagonalBriotBouquet`
   and `PaperLib.ODE.exists_analyticOnNhd_diagonalBriotBouquet_of_differentiable`)**:
   Banach fixed-point construction (`ContractingWith.fixedPoint`) for the integrating-factor
   operator `w ↦ (fun z i ↦ b i / μ i + z * ∫ t in 0..1, t ^ (μ i) * F (t * z) (w (t * z)) i)`
   on bounded holomorphic functions on `Metric.closedBall 0 r`, followed by real Fundamental
   Theorem of Calculus differentiation on `(0, r)` and analytic continuation to `Metric.ball 0 r`
   via the identity theorem.
2. **Matrix Briot–Bouquet existence (`PaperLib.ODE.exists_analyticOnNhd_matrixBriotBouquet` and
   `PaperLib.ODE.exists_analyticOnNhd_matrixBriotBouquet_of_differentiable`)**:
   similarity gauge diagonalization `w = P *ᵥ v` reducing `z * w'(z) + M₀ *ᵥ w(z) = b + z * F(z, w)`
   with `Q * M₀ * P = diag(μ)` (`μ i > 0`) to a diagonal Briot–Bouquet system.
3. **Open-disk uniqueness (`PaperLib.ODE.eqOn_ball_of_isDiagonalBriotBouquetSolOn` and
   `PaperLib.ODE.eqOn_ball_of_isMatrixBriotBouquetSolOn`)**:
   equivalence between Briot–Bouquet solutions and integral-operator fixed points near `0`,
   contraction uniqueness on a small disk, and identity-theorem extension to `Metric.ball 0 r`.
4. **Illustrative examples**:
   explicit scalar Riccati and coupled non-diagonal `2 × 2` Briot–Bouquet solutions.

## Main results

- `PaperLib.ODE.exists_analyticOnNhd_diagonalBriotBouquet`
- `PaperLib.ODE.exists_analyticOnNhd_diagonalBriotBouquet_of_differentiable`
- `PaperLib.ODE.exists_analyticOnNhd_matrixBriotBouquet`
- `PaperLib.ODE.exists_analyticOnNhd_matrixBriotBouquet_of_differentiable`
- `PaperLib.ODE.eqOn_ball_of_isDiagonalBriotBouquetSolOn`
- `PaperLib.ODE.eqOn_ball_of_isMatrixBriotBouquetSolOn`

## References

- Y. Ilyashenko and S. Yakovenko, *Lectures on Analytic Differential Equations*, Graduate Studies
  in Mathematics, American Mathematical Society, 2007. DOI: `10.1090/gsm/086`.
- V. I. Arnol'd, *Geometrical Methods in the Theory of Ordinary Differential Equations*, Grundlehren
  der mathematischen Wissenschaften, Springer, New York, 1988.
  DOI: `10.1007/978-1-4612-1037-5`.
- R. Gérard and H. Tahara, *Holomorphic and Singular Solutions of Nonlinear Singular First Order
  Partial Differential Equations*, Publications of the Research Institute for Mathematical
  Sciences, 1990. DOI: `10.2977/prims/1195170572`.
- S. S. Miller and P. T. Mocanu, *Univalent solutions of Briot-Bouquet differential equations*,
  Journal of Differential Equations, 1985. DOI: `10.1016/0022-0396(85)90082-8`.
- A. E. Eremenko, L. Liao, and T. W. Ng, *Meromorphic solutions of higher order Briot–Bouquet
  differential equations*, Mathematical Proceedings of the Cambridge Philosophical Society, 2008.
  DOI: `10.1017/s030500410800176x`.
-/

public section

namespace PaperLib.ODE

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction Matrix NNReal ENNReal Interval

section PolydiskAndOperatorHelpers

private lemma norm_le_of_mem_closedBall {z : ℂ} {r : ℝ} (hz : z ∈ Metric.closedBall 0 r) :
    ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz

private lemma norm_lt_of_mem_ball {z : ℂ} {r : ℝ} (hz : z ∈ Metric.ball 0 r) :
    ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz

private lemma norm_ofReal_cpow_le_one {t μ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hμ : 0 < μ) :
    ‖(t : ℂ) ^ (μ : ℂ)‖ ≤ 1 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hμ.ne')]
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.ofReal_re]
    exact Real.rpow_le_one ht0 ht1 hμ.le

private lemma norm_ofReal_cpow_mul_le_one {t μ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hμ : 0 < μ) :
    ‖(t : ℂ) ^ (μ : ℂ) * (t : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  calc ‖(t : ℂ) ^ (μ : ℂ)‖ * t
      ≤ 1 * t := mul_le_mul_of_nonneg_right (norm_ofReal_cpow_le_one ht0 ht1 hμ) ht0
    _ ≤ 1 := by linarith

private noncomputable def scaleClosedBall {r : ℝ}
    (z : Metric.closedBall (0 : ℂ) r) (t : ℝ) : Metric.closedBall (0 : ℂ) r :=
  ⟨((Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ) * z.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real]
    have ht_icc := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
    have hnorm : ‖(Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg ht_icc.1]; exact ht_icc.2
    calc ‖(Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)‖ * ‖z.1‖
        ≤ 1 * ‖z.1‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg z.1)
      _ = ‖z.1‖ := one_mul _
      _ ≤ r := norm_le_of_mem_closedBall z.2⟩

private lemma scaleClosedBall_coe_of_mem_Icc {r : ℝ}
    (z : Metric.closedBall (0 : ℂ) r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (scaleClosedBall z t : ℂ) = (t : ℂ) * z.1 := by
  simp only [scaleClosedBall, Set.projIcc_of_mem zero_le_one ht]

private lemma continuous_scaleClosedBall_snd {r : ℝ} (z : Metric.closedBall (0 : ℂ) r) :
    Continuous (fun t : ℝ ↦ scaleClosedBall z t) :=
  Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_projIcc)).mul continuous_const)
    (fun t ↦ (scaleClosedBall z t).2)

private lemma exists_polydisk_bounds_of_analyticOnNhd
    {d : ℕ} (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) (w₀ : Fin d → ℂ)
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F) (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁)) :
    ∃ r₁ R₁' M L : ℝ, 0 < r₁ ∧ r₁ < R₀ ∧ 0 < R₁' ∧ R₁' < R₁ ∧ 0 ≤ M ∧ 0 ≤ L ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r₁, ∀ w ∈ Metric.closedBall w₀ R₁', ‖F z w‖ ≤ M) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r₁, ∀ w₁ ∈ Metric.closedBall w₀ R₁',
        ∀ w₂ ∈ Metric.closedBall w₀ R₁', ‖F z w₁ - F z w₂‖ ≤ L * ‖w₁ - w₂‖) := by
  have hp₀ : ((0 : ℂ), w₀) ∈ Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁ :=
    ⟨Metric.mem_ball_self hR₀, Metric.mem_ball_self hR₁⟩
  have hAn : AnalyticAt ℂ (Function.uncurry F) ((0 : ℂ), w₀) := hF ((0 : ℂ), w₀) hp₀
  have hCont : ContinuousAt (Function.uncurry F) ((0 : ℂ), w₀) := hAn.continuousAt
  have hContDeriv : ContinuousAt (fderiv ℂ (Function.uncurry F)) ((0 : ℂ), w₀) :=
    (hAn.contDiffAt (n := 2)).continuousAt_fderiv (by norm_num)
  set M₀ : ℝ := ‖F 0 w₀‖ + 1
  set L₀ : ℝ := ‖fderiv ℂ (Function.uncurry F) ((0 : ℂ), w₀)‖ + 1
  have hnhds₁ : ∀ᶠ p in 𝓝 ((0 : ℂ), w₀), ‖Function.uncurry F p‖ < M₀ :=
    hCont.norm.eventually (gt_mem_nhds (lt_add_one ‖F 0 w₀‖))
  have hnhds₂ : ∀ᶠ p in 𝓝 ((0 : ℂ), w₀), ‖fderiv ℂ (Function.uncurry F) p‖ < L₀ :=
    hContDeriv.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hnhdsU : Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁ ∈ 𝓝 ((0 : ℂ), w₀) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hp₀
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (hnhds₁.and (hnhds₂.and hnhdsU))
  set r₁ : ℝ := min (R₀ / 2) (δ / 2)
  set R₁'' : ℝ := min (R₁ / 2) (δ / 2)
  set R₁' : ℝ := R₁'' / 2
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hR₀) (half_pos hδ_pos)
  have hr₁_lt : r₁ < R₀ := (min_le_left _ _).trans_lt (half_lt_self hR₀)
  have hR₁''_pos : 0 < R₁'' := lt_min (half_pos hR₁) (half_pos hδ_pos)
  have hR₁''_lt : R₁'' < R₁ := (min_le_left _ _).trans_lt (half_lt_self hR₁)
  have hR₁'_pos : 0 < R₁' := half_pos hR₁''_pos
  have hR₁'_lt : R₁' < R₁ := (half_lt_self hR₁''_pos).trans hR₁''_lt
  have hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r₁, ∀ w ∈ Metric.ball w₀ R₁'',
      ((z, w) : ℂ × (Fin d → ℂ)) ∈ Metric.ball ((0 : ℂ), w₀) δ := by
    intro z hz w hw
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · calc dist z 0 ≤ r₁ := Metric.mem_closedBall.mp hz
        _ ≤ δ / 2 := min_le_right _ _
        _ < δ := half_lt_self hδ_pos
    · calc dist w w₀ < R₁'' := Metric.mem_ball.mp hw
        _ ≤ δ / 2 := min_le_right _ _
        _ < δ := half_lt_self hδ_pos
  refine ⟨r₁, R₁', M₀, L₀, hr₁_pos, hr₁_lt, hR₁'_pos, hR₁'_lt, by positivity, by positivity,
    fun z hz w hw ↦ ?_, fun z hz w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · exact (hδ_ball (hsub z hz w (Metric.closedBall_subset_ball (half_lt_self hR₁''_pos) hw))).1.le
  · have hdiff : ∀ w ∈ Metric.ball w₀ R₁'', DifferentiableAt ℂ (F z) w := by
      intro w hw
      have hp_mem : ((z, w) : ℂ × (Fin d → ℂ)) ∈ Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁ :=
        (hδ_ball (hsub z hz w hw)).2.2
      have hf_at : DifferentiableAt ℂ (Function.uncurry F) (z, w) :=
        (hF (z, w) hp_mem).differentiableAt
      exact hf_at.comp w ((differentiableAt_const z).prodMk differentiableAt_id)
    have hderiv_le : ∀ w ∈ Metric.ball w₀ R₁'', ‖fderiv ℂ (F z) w‖ ≤ L₀ := by
      intro w hw
      have hp_mem : ((z, w) : ℂ × (Fin d → ℂ)) ∈ Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁ :=
        (hδ_ball (hsub z hz w hw)).2.2
      have hf_at : DifferentiableAt ℂ (Function.uncurry F) (z, w) :=
        (hF (z, w) hp_mem).differentiableAt
      have hinr : HasFDerivAt (fun y : Fin d → ℂ ↦ (z, y))
          (ContinuousLinearMap.inr ℂ ℂ (Fin d → ℂ)) w :=
        (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
      have hcomp := hf_at.hasFDerivAt.comp w hinr
      have hfz_eq : Function.uncurry F ∘ Prod.mk z = F z := rfl
      rw [← hfz_eq, hcomp.fderiv]
      have hinr_norm : ‖ContinuousLinearMap.inr ℂ ℂ (Fin d → ℂ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      calc ‖(fderiv ℂ (Function.uncurry F) (z, w)).comp
              (ContinuousLinearMap.inr ℂ ℂ (Fin d → ℂ))‖
          ≤ ‖fderiv ℂ (Function.uncurry F) (z, w)‖ *
              ‖ContinuousLinearMap.inr ℂ ℂ (Fin d → ℂ)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ L₀ * 1 := mul_le_mul (hδ_ball (hsub z hz w hw)).2.1.le
            hinr_norm (norm_nonneg _) (by positivity)
        _ = L₀ := mul_one L₀
    have hmv := (convex_ball w₀ R₁'').norm_image_sub_le_of_norm_fderiv_le hdiff hderiv_le
      (Metric.closedBall_subset_ball (half_lt_self hR₁''_pos) hw₂)
      (Metric.closedBall_subset_ball (half_lt_self hR₁''_pos) hw₁)
    simpa only [norm_sub_rev] using hmv

private lemma differentiableOn_integralOp_coord
    {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i) (w₀ : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) {R₀ R₁ r : ℝ} (hrR₀ : r ≤ R₀)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F) (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁))
    {w : ℂ → (Fin d → ℂ)} (hw_diff : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) r))
    (hw_maps : MapsTo w (Metric.ball (0 : ℂ) r) (Metric.ball w₀ R₁)) (i : Fin d) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ w₀ i + z * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * z) (w ((t : ℂ) * z)) i)
      (Metric.ball (0 : ℂ) r) := by
  intro z₀ hz₀
  let ψ : ℂ → ℂ := fun u ↦ F u (w u) i
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r) := by
    intro u hu
    have hp : (u, w u) ∈ Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁ :=
      ⟨Metric.ball_subset_ball hrR₀ hu, hw_maps hu⟩
    have hFu : DifferentiableAt ℂ (Function.uncurry F) (u, w u) :=
      (hF (u, w u) hp).differentiableAt
    have hpair : DifferentiableWithinAt ℂ (fun v ↦ (v, w v)) (Metric.ball (0 : ℂ) r) u :=
      differentiableWithinAt_id.prodMk (hw_diff u hu)
    have hcomp : DifferentiableWithinAt ℂ (fun v ↦ F v (w v)) (Metric.ball (0 : ℂ) r) u :=
      (hFu.comp_differentiableWithinAt u hpair :
        DifferentiableWithinAt ℂ (Function.uncurry F ∘ fun v ↦ (v, w v))
          (Metric.ball (0 : ℂ) r) u)
    exact (differentiableWithinAt_pi.mp hcomp) i
  have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) r) :=
    hψ_diff.analyticOnNhd Metric.isOpen_ball
  let δ : ℝ := (r - ‖z₀‖) / 4
  have hz₀_norm : ‖z₀‖ < r := norm_lt_of_mem_ball hz₀
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hz₀_norm) (by norm_num)
  have hscaled_mem : ∀ z ∈ Metric.ball z₀ δ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t : ℂ) * z ∈ Metric.ball (0 : ℂ) (r - 2 * δ) := by
    intro z hz t ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hz_lt : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz_norm : ‖z‖ < ‖z₀‖ + δ := by
      have h := norm_add_le (z - z₀) z₀
      rw [sub_add_cancel] at h
      linarith
    have h1 : t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    dsimp only [δ] at h1 hz_norm ⊢
    linarith
  have hsub_rδ : Metric.ball (0 : ℂ) (r - 2 * δ) ⊆ Metric.ball (0 : ℂ) r :=
    Metric.ball_subset_ball (by linarith)
  have hsub_cl : Metric.closedBall (0 : ℂ) (r - δ) ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (r - δ)).exists_bound_of_continuousOn
    (hψ_diff.continuousOn.mono hsub_cl)
  have hderiv_bd : ∀ u ∈ Metric.ball (0 : ℂ) (r - 2 * δ), ‖deriv ψ u‖ ≤ 2 * M / δ := by
    intro u hu
    have hu_norm : ‖u‖ < r - 2 * δ := norm_lt_of_mem_ball hu
    have hball_sub : Metric.ball u δ ⊆ Metric.closedBall (0 : ℂ) (r - δ) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy_lt : ‖y - u‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have h := norm_add_le (y - u) u
      rw [sub_add_cancel] at h
      dsimp only [δ] at hu_norm hy_lt ⊢
      linarith
    rw [norm_deriv_eq_norm_fderiv]
    exact TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      (hψ_diff.mono (hball_sub.trans hsub_cl)) hδ_pos fun y hy ↦ hM y (hball_sub hy)
  let Φ : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (μ i : ℂ) * ψ ((t : ℂ) * z)
  let Φ' : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (μ i : ℂ) * (deriv ψ ((t : ℂ) * z) * (t : ℂ))
  have hΦ_cont : ∀ z ∈ Metric.ball z₀ δ, ContinuousOn (Φ z) (Set.Icc 0 1) := by
    intro z hz
    refine (continuous_ofReal_cpow_const (by simpa using hμ i)).continuousOn.mul ?_
    exact hψ_diff.continuousOn.comp
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      fun t ht ↦ hsub_rδ (hscaled_mem z hz t ht)
  have hΦ_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (Φ z) (volume.restrict (Ι 0 1)) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ_pos] with z hz
    rw [uIoc_of_le zero_le_one]
    exact ((hΦ_cont z hz).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hΦ_int : IntervalIntegrable (Φ z₀) volume 0 1 :=
    (hΦ_cont z₀ (Metric.mem_ball_self hδ_pos)).intervalIntegrable_of_Icc zero_le_one
  have hΦ'_cont : ContinuousOn (Φ' z₀) (Set.Icc 0 1) := by
    refine (continuous_ofReal_cpow_const (by simpa using hμ i)).continuousOn.mul ?_
    refine ContinuousOn.mul ?_ Complex.continuous_ofReal.continuousOn
    exact hψ_an.deriv.continuousOn.comp
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      fun t ht ↦ hsub_rδ (hscaled_mem z₀ (Metric.mem_ball_self hδ_pos) t ht)
  have hΦ'_meas : AEStronglyMeasurable (Φ' z₀) (volume.restrict (Ι 0 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact (hΦ'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ∀ z ∈ Metric.ball z₀ δ, ‖Φ' z t‖ ≤ 2 * M / δ := by
    refine Eventually.of_forall fun t ht z hz ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht_icc := Set.Ioc_subset_Icc_self ht
    have hu_mem := hscaled_mem z hz t ht_icc
    calc ‖Φ' z t‖
        = ‖(t : ℂ) ^ (μ i : ℂ) * (t : ℂ)‖ * ‖deriv ψ ((t : ℂ) * z)‖ := by
            simp only [Φ']; rw [← norm_mul]; congr 1; ring
      _ ≤ 1 * (2 * M / δ) := mul_le_mul
            (norm_ofReal_cpow_mul_le_one ht_icc.1 ht_icc.2 (hμ i))
            (hderiv_bd _ hu_mem) (norm_nonneg _) zero_le_one
      _ = 2 * M / δ := one_mul _
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (fun x ↦ Φ x t) (Φ' z t) z := by
    refine Eventually.of_forall fun t ht z hz ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hu_mem := hsub_rδ (hscaled_mem z hz t (Set.Ioc_subset_Icc_self ht))
    have hψ_at : HasDerivAt ψ (deriv ψ ((t : ℂ) * z)) ((t : ℂ) * z) :=
      (hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu_mem)).hasDerivAt
    have hlin : HasDerivAt (fun x : ℂ ↦ (t : ℂ) * x) (t : ℂ) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (t : ℂ)
    exact (hψ_at.comp z hlin).const_mul ((t : ℂ) ^ (μ i : ℂ))
  have hint_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hδ_pos) hΦ_meas hΦ_int hΦ'_meas h_bound
    intervalIntegrable_const h_diff).2
  exact ((hasDerivAt_const z₀ (w₀ i)).add
    ((hasDerivAt_id z₀).mul hint_deriv)).differentiableAt.differentiableWithinAt

private def bbFixedSet (d : ℕ) (w₀ : Fin d → ℂ) (r R₁' : ℝ) :
    Set (Metric.closedBall (0 : ℂ) r →ᵇ (Fin d → ℂ)) :=
  {g | dist g (BoundedContinuousFunction.const _ w₀) ≤ R₁' ∧
    DifferentiableOn ℂ (Function.extend Subtype.val g 0) (Metric.ball (0 : ℂ) r)}

private lemma isClosed_bbFixedSet (d : ℕ) (w₀ : Fin d → ℂ) (r R₁' : ℝ) :
    IsClosed (bbFixedSet d w₀ r R₁') := by
  have hset : bbFixedSet d w₀ r R₁' =
      Metric.closedBall (BoundedContinuousFunction.const (Metric.closedBall (0 : ℂ) r) w₀) R₁' ∩
        {g | DifferentiableOn ℂ (Function.extend Subtype.val g 0) (Metric.ball (0 : ℂ) r)} :=
    rfl
  rw [hset]
  refine IsClosed.inter isClosed_closedBall (isClosed_of_closure_subset fun g hg ↦ ?_)
  choose g_seq hg_mem hg_dist using fun n : ℕ ↦
    Metric.mem_closure_iff.mp hg (1 / ((n : ℝ) + 1)) (by positivity)
  have hunif : TendstoUniformlyOn (fun n ↦ Function.extend Subtype.val (g_seq n) 0)
      (Function.extend Subtype.val g 0) atTop (Metric.ball (0 : ℂ) r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hz
    rw [Subtype.val_injective.extend_apply g 0 ⟨z, hz_cl⟩,
      Subtype.val_injective.extend_apply (g_seq n) 0 ⟨z, hz_cl⟩]
    have h1 : dist ((g_seq n) ⟨z, hz_cl⟩) (g ⟨z, hz_cl⟩) ≤ dist (g_seq n) g :=
      BoundedContinuousFunction.dist_coe_le_dist (⟨z, hz_cl⟩ : Metric.closedBall (0 : ℂ) r)
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    rw [dist_comm]
    exact (h1.trans_lt (dist_comm (g_seq n) g ▸ hg_dist n)).trans_le (h2.trans hN.le)
  exact hunif.differentiableOn (Eventually.of_forall hg_mem) Metric.isOpen_ball

private noncomputable def bbIntegralOp {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i)
    (w₀ : Fin d → ℂ) (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ))
    {R₀ R₁ r r₁ R₁' M : ℝ} (hr : 0 < r) (hrr₁ : r ≤ r₁) (hr₁R₀ : r₁ < R₀) (hR₁' : R₁' < R₁)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F) (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) r₁, ∀ w ∈ Metric.closedBall w₀ R₁', ‖F z w‖ ≤ M)
    (hrM : r * M ≤ R₁')
    (g : bbFixedSet d w₀ r R₁') : bbFixedSet d w₀ r R₁' := by
  let raw : Metric.closedBall (0 : ℂ) r → (Fin d → ℂ) := fun z i ↦
    w₀ i + z.1 * ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (μ i : ℂ) * F (scaleClosedBall z t : ℂ) (g.1 (scaleClosedBall z t)) i
  have hg_bd : ∀ z : Metric.closedBall (0 : ℂ) r, ‖g.1 z - w₀‖ ≤ R₁' := fun z ↦ by
    simpa only [BoundedContinuousFunction.const_apply, dist_eq_norm] using
      (BoundedContinuousFunction.dist_coe_le_dist z).trans g.2.1
  have hcont_raw : Continuous raw := by
    rw [continuous_pi_iff]
    intro i
    refine continuous_const.add (continuous_subtype_val.mul ?_)
    let H : Metric.closedBall (0 : ℂ) r → ℝ → ℂ := fun z t ↦
      (t : ℂ) ^ (μ i : ℂ) * F (scaleClosedBall z t : ℂ) (g.1 (scaleClosedBall z t)) i
    have hF_cont : ContinuousOn (Function.uncurry F)
        (Metric.closedBall (0 : ℂ) r₁ ×ˢ Metric.closedBall w₀ R₁') :=
      hF.continuousOn.mono
        (Set.prod_mono (Metric.closedBall_subset_ball hr₁R₀) (Metric.closedBall_subset_ball hR₁'))
    have hpair_cont : Continuous (fun p : Metric.closedBall (0 : ℂ) r × ℝ ↦
        ((scaleClosedBall p.1 p.2 : ℂ), g.1 (scaleClosedBall p.1 p.2))) := by
      have hsc : Continuous (fun p : Metric.closedBall (0 : ℂ) r × ℝ ↦
          scaleClosedBall p.1 p.2) :=
        Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp
            (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))).mul
            (continuous_subtype_val.comp continuous_fst))
          (fun p ↦ (scaleClosedBall p.1 p.2).2)
      exact (continuous_subtype_val.comp hsc).prodMk (g.1.continuous.comp hsc)
    have hH_cont : Continuous (fun p : Metric.closedBall (0 : ℂ) r × ℝ ↦ H p.1 p.2) := by
      refine (continuous_ofReal_cpow_const (by simpa using hμ i)).comp continuous_snd |>.mul ?_
      have hcomp_F : Continuous (fun p : Metric.closedBall (0 : ℂ) r × ℝ ↦
          F (scaleClosedBall p.1 p.2 : ℂ) (g.1 (scaleClosedBall p.1 p.2))) :=
        hF_cont.comp_continuous hpair_cont fun p ↦ ⟨Metric.closedBall_subset_closedBall hrr₁
          (scaleClosedBall p.1 p.2).2,
          by simpa [Metric.mem_closedBall, dist_eq_norm] using hg_bd (scaleClosedBall p.1 p.2)⟩
      exact (continuous_apply i).comp hcomp_F
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ : ℝ ↦ M)
      (fun z ↦ (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun z ↦ Eventually.of_forall fun t ht ↦ ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun _ _ ↦ hH_cont.comp (continuous_id.prodMk continuous_const))
    rw [uIoc_of_le zero_le_one] at ht
    have ht_icc := Set.Ioc_subset_Icc_self ht
    have hz_cl := Metric.closedBall_subset_closedBall hrr₁ (scaleClosedBall z t).2
    have hw_cl : g.1 (scaleClosedBall z t) ∈ Metric.closedBall w₀ R₁' := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hg_bd (scaleClosedBall z t)
    have hF_bd : ‖F (scaleClosedBall z t : ℂ) (g.1 (scaleClosedBall z t)) i‖ ≤ M :=
      (norm_le_pi_norm _ i).trans (hM _ hz_cl _ hw_cl)
    calc ‖H z t‖
        = ‖(t : ℂ) ^ (μ i : ℂ)‖ *
            ‖F (scaleClosedBall z t : ℂ) (g.1 (scaleClosedBall z t)) i‖ := norm_mul _ _
      _ ≤ 1 * M := mul_le_mul (norm_ofReal_cpow_le_one ht_icc.1 ht_icc.2 (hμ i))
            hF_bd (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hM_nn : 0 ≤ M := by
    have hz0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r₁ :=
      Metric.mem_closedBall_self (hr.le.trans hrr₁)
    have hw0 : w₀ ∈ Metric.closedBall w₀ R₁' := Metric.mem_closedBall_self
      ((norm_nonneg _).trans (hg_bd ⟨0, Metric.mem_closedBall_self hr.le⟩))
    exact (norm_nonneg _).trans (hM 0 hz0 w₀ hw0)
  have hdiff_sub : ∀ z : Metric.closedBall (0 : ℂ) r, ‖raw z - w₀‖ ≤ r * M := by
    intro z
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hr.le hM_nn)]
    intro i
    simp only [raw, Pi.sub_apply, add_sub_cancel_left, norm_mul]
    have hz_norm : ‖z.1‖ ≤ r := norm_le_of_mem_closedBall z.2
    have hint_le : ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ i : ℂ) *
        F (scaleClosedBall z t : ℂ) (g.1 (scaleClosedBall z t)) i‖ ≤ M := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t ht ↦ ?_).trans
        (by simp [abs_of_nonneg zero_le_one])
      rw [uIoc_of_le zero_le_one] at ht
      have ht_icc := Set.Ioc_subset_Icc_self ht
      have hz_cl := Metric.closedBall_subset_closedBall hrr₁ (scaleClosedBall z t).2
      have hw_cl : g.1 (scaleClosedBall z t) ∈ Metric.closedBall w₀ R₁' := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hg_bd (scaleClosedBall z t)
      calc ‖(t : ℂ) ^ (μ i : ℂ) *
              F (scaleClosedBall z t : ℂ) (g.1 (scaleClosedBall z t)) i‖
          = ‖(t : ℂ) ^ (μ i : ℂ)‖ *
              ‖F (scaleClosedBall z t : ℂ) (g.1 (scaleClosedBall z t)) i‖ := norm_mul _ _
        _ ≤ 1 * M := mul_le_mul (norm_ofReal_cpow_le_one ht_icc.1 ht_icc.2 (hμ i))
              ((norm_le_pi_norm _ i).trans (hM _ hz_cl _ hw_cl)) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    exact mul_le_mul hz_norm hint_le (norm_nonneg _) hr.le
  have hbd_raw : ∀ z : Metric.closedBall (0 : ℂ) r, ‖raw z‖ ≤ ‖w₀‖ + r * M := fun z ↦ by
    have h := norm_add_le (raw z - w₀) w₀
    rw [sub_add_cancel] at h
    linarith [hdiff_sub z]
  let bcf : Metric.closedBall (0 : ℂ) r →ᵇ (Fin d → ℂ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup raw hcont_raw (‖w₀‖ + r * M) hbd_raw
  refine ⟨bcf, ?_, ?_⟩
  · rw [BoundedContinuousFunction.dist_le (hrM.trans' (mul_nonneg hr.le hM_nn))]
    intro z
    rw [dist_eq_norm, BoundedContinuousFunction.const_apply]
    exact (hdiff_sub z).trans hrM
  · have hmaps_w : MapsTo (Function.extend Subtype.val g.1 0)
        (Metric.ball (0 : ℂ) r) (Metric.ball w₀ R₁) := fun u hu ↦ by
      have hu_cl : u ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hu
      rw [Subtype.val_injective.extend_apply g.1 0 ⟨u, hu_cl⟩, Metric.mem_ball, dist_eq_norm]
      exact (hg_bd ⟨u, hu_cl⟩).trans_lt hR₁'
    have hdiff_ext : DifferentiableOn ℂ
        (fun z : ℂ ↦ fun i : Fin d ↦ w₀ i + z * ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (μ i : ℂ) *
            F ((t : ℂ) * z) (Function.extend Subtype.val g.1 0 ((t : ℂ) * z)) i)
        (Metric.ball (0 : ℂ) r) :=
      differentiableOn_pi.mpr fun i ↦ differentiableOn_integralOp_coord μ hμ w₀ F
        (hrr₁.trans hr₁R₀.le) hF g.2.2 hmaps_w i
    have hext_eq : Set.EqOn (Function.extend Subtype.val bcf 0)
        (fun z : ℂ ↦ fun i : Fin d ↦ w₀ i + z * ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (μ i : ℂ) *
            F ((t : ℂ) * z) (Function.extend Subtype.val g.1 0 ((t : ℂ) * z)) i)
        (Metric.ball (0 : ℂ) r) := by
      intro z hz
      have hz_cl : z ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hz
      rw [Subtype.val_injective.extend_apply bcf 0 ⟨z, hz_cl⟩]
      ext i
      simp only [bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup, raw]
      have hint_eq : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ i : ℂ) *
          F (scaleClosedBall ⟨z, hz_cl⟩ t : ℂ) (g.1 (scaleClosedBall ⟨z, hz_cl⟩ t)) i) =
          ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ i : ℂ) *
            F ((t : ℂ) * z) (Function.extend Subtype.val g.1 0 ((t : ℂ) * z)) i := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        have hsc_coe : (scaleClosedBall ⟨z, hz_cl⟩ t : ℂ) = (t : ℂ) * z :=
          scaleClosedBall_coe_of_mem_Icc ⟨z, hz_cl⟩ ht
        have htz_cl : (t : ℂ) * z ∈ Metric.closedBall (0 : ℂ) r := by
          rw [← hsc_coe]
          exact (scaleClosedBall ⟨z, hz_cl⟩ t).2
        have hsub_pt : scaleClosedBall ⟨z, hz_cl⟩ t = ⟨(t : ℂ) * z, htz_cl⟩ :=
          Subtype.ext hsc_coe
        rw [Subtype.val_injective.extend_apply g.1 0 ⟨(t : ℂ) * z, htz_cl⟩, hsc_coe, hsub_pt]
      rw [hint_eq]
    exact hdiff_ext.congr hext_eq

private lemma bbIntegralOp_apply {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i)
    (w₀ : Fin d → ℂ) (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ))
    {R₀ R₁ r r₁ R₁' M : ℝ} (hr : 0 < r) (hrr₁ : r ≤ r₁) (hr₁R₀ : r₁ < R₀) (hR₁' : R₁' < R₁)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F) (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) r₁, ∀ w ∈ Metric.closedBall w₀ R₁', ‖F z w‖ ≤ M)
    (hrM : r * M ≤ R₁') (g : bbFixedSet d w₀ r R₁')
    (z : Metric.closedBall (0 : ℂ) r) (i : Fin d) :
    (bbIntegralOp μ hμ w₀ F hr hrr₁ hr₁R₀ hR₁' hF hM hrM g).1 z i =
      w₀ i + z.1 * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (μ i : ℂ) * F (scaleClosedBall z t : ℂ) (g.1 (scaleClosedBall z t)) i :=
  rfl

private lemma contractingWith_bbIntegralOp
    {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i) (w₀ : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ))
    {R₀ R₁ r r₁ R₁' M L : ℝ} (hr : 0 < r) (hrr₁ : r ≤ r₁) (hr₁R₀ : r₁ < R₀) (hR₁' : R₁' < R₁)
    (hL_nn : 0 ≤ L)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F) (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) r₁, ∀ w ∈ Metric.closedBall w₀ R₁', ‖F z w‖ ≤ M)
    (hL : ∀ z ∈ Metric.closedBall (0 : ℂ) r₁,
      ∀ w₁ ∈ Metric.closedBall w₀ R₁', ∀ w₂ ∈ Metric.closedBall w₀ R₁',
        ‖F z w₁ - F z w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hrM : r * M ≤ R₁') (hrL : r * L < 1) :
    ContractingWith (⟨r * L, mul_nonneg hr.le hL_nn⟩ : ℝ≥0)
      (bbIntegralOp μ hμ w₀ F hr hrr₁ hr₁R₀ hR₁' hF hM hrM) := by
  refine ⟨hrL, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  simp only [Subtype.dist_eq]
  change dist (bbIntegralOp μ hμ w₀ F hr hrr₁ hr₁R₀ hR₁' hF hM hrM g₁).1
    (bbIntegralOp μ hμ w₀ F hr hrr₁ hr₁R₀ hR₁' hF hM hrM g₂).1 ≤ (r * L) * dist g₁.1 g₂.1
  rw [BoundedContinuousFunction.dist_le (mul_nonneg (mul_nonneg hr.le hL_nn) dist_nonneg)]
  intro z
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hr.le hL_nn) dist_nonneg)]
  intro i
  simp only [Pi.sub_apply, bbIntegralOp_apply]
  have hint_fn : ∀ g : bbFixedSet d w₀ r R₁',
      IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (μ i : ℂ) *
        F (scaleClosedBall z t : ℂ) (g.1 (scaleClosedBall z t)) i) volume 0 1 := by
    intro g
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    refine (continuous_ofReal_cpow_const (by simpa using hμ i)).continuousOn.mul ?_
    have hF_cont : ContinuousOn (Function.uncurry F)
        (Metric.closedBall (0 : ℂ) r₁ ×ˢ Metric.closedBall w₀ R₁') :=
      hF.continuousOn.mono
        (Set.prod_mono (Metric.closedBall_subset_ball hr₁R₀) (Metric.closedBall_subset_ball hR₁'))
    have hpair : Continuous (fun t : ℝ ↦
        ((scaleClosedBall z t : ℂ), g.1 (scaleClosedBall z t))) :=
      (continuous_subtype_val.comp (continuous_scaleClosedBall_snd z)).prodMk
        (g.1.continuous.comp (continuous_scaleClosedBall_snd z))
    have hcomp := hF_cont.comp_continuous hpair fun t ↦ ⟨Metric.closedBall_subset_closedBall hrr₁
      (scaleClosedBall z t).2, by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        (BoundedContinuousFunction.dist_coe_le_dist (scaleClosedBall z t)).trans g.2.1⟩
    exact ((continuous_apply i).comp hcomp).continuousOn
  have hsub_eq : (w₀ i + z.1 * ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (μ i : ℂ) * F (scaleClosedBall z t : ℂ) (g₁.1 (scaleClosedBall z t)) i) -
    (w₀ i + z.1 * ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (μ i : ℂ) * F (scaleClosedBall z t : ℂ) (g₂.1 (scaleClosedBall z t)) i) =
    z.1 * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ i : ℂ) *
      (F (scaleClosedBall z t : ℂ) (g₁.1 (scaleClosedBall z t)) i -
        F (scaleClosedBall z t : ℂ) (g₂.1 (scaleClosedBall z t)) i) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub,
      ← intervalIntegral.integral_sub (hint_fn g₁) (hint_fn g₂)]
    congr 1; refine intervalIntegral.integral_congr fun _ _ ↦ ?_; ring
  rw [hsub_eq, norm_mul]
  have hz_norm : ‖z.1‖ ≤ r := norm_le_of_mem_closedBall z.2
  have hint_le : ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ i : ℂ) *
      (F (scaleClosedBall z t : ℂ) (g₁.1 (scaleClosedBall z t)) i -
        F (scaleClosedBall z t : ℂ) (g₂.1 (scaleClosedBall z t)) i)‖ ≤
      L * dist g₁.1 g₂.1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * dist g₁.1 g₂.1)
      fun t ht ↦ ?_).trans (by simp [abs_of_nonneg zero_le_one])
    rw [uIoc_of_le zero_le_one] at ht
    have ht_icc := Set.Ioc_subset_Icc_self ht
    have hz_cl := Metric.closedBall_subset_closedBall hrr₁ (scaleClosedBall z t).2
    have hw₁_cl : g₁.1 (scaleClosedBall z t) ∈ Metric.closedBall w₀ R₁' := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        (BoundedContinuousFunction.dist_coe_le_dist (scaleClosedBall z t)).trans g₁.2.1
    have hw₂_cl : g₂.1 (scaleClosedBall z t) ∈ Metric.closedBall w₀ R₁' := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        (BoundedContinuousFunction.dist_coe_le_dist (scaleClosedBall z t)).trans g₂.2.1
    have hdiff_F : ‖F (scaleClosedBall z t : ℂ) (g₁.1 (scaleClosedBall z t)) i -
        F (scaleClosedBall z t : ℂ) (g₂.1 (scaleClosedBall z t)) i‖ ≤
        L * dist g₁.1 g₂.1 := by
      have hcomp := (norm_le_pi_norm (F (scaleClosedBall z t : ℂ)
        (g₁.1 (scaleClosedBall z t)) -
        F (scaleClosedBall z t : ℂ) (g₂.1 (scaleClosedBall z t))) i).trans
        (hL _ hz_cl _ hw₁_cl _ hw₂_cl)
      have hdist_pt : ‖g₁.1 (scaleClosedBall z t) - g₂.1 (scaleClosedBall z t)‖ ≤
          dist g₁.1 g₂.1 := by
        simpa only [dist_eq_norm] using
          BoundedContinuousFunction.dist_coe_le_dist (f := g₁.1) (g := g₂.1) (scaleClosedBall z t)
      exact hcomp.trans (mul_le_mul_of_nonneg_left hdist_pt hL_nn)
    calc ‖(t : ℂ) ^ (μ i : ℂ) *
            (F (scaleClosedBall z t : ℂ) (g₁.1 (scaleClosedBall z t)) i -
              F (scaleClosedBall z t : ℂ) (g₂.1 (scaleClosedBall z t)) i)‖
        = ‖(t : ℂ) ^ (μ i : ℂ)‖ *
            ‖F (scaleClosedBall z t : ℂ) (g₁.1 (scaleClosedBall z t)) i -
              F (scaleClosedBall z t : ℂ) (g₂.1 (scaleClosedBall z t)) i‖ := norm_mul _ _
      _ ≤ 1 * (L * dist g₁.1 g₂.1) := mul_le_mul
            (norm_ofReal_cpow_le_one ht_icc.1 ht_icc.2 (hμ i)) hdiff_F (norm_nonneg _) zero_le_one
      _ = L * dist g₁.1 g₂.1 := one_mul _
  calc ‖z.1‖ * ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ i : ℂ) *
          (F (scaleClosedBall z t : ℂ) (g₁.1 (scaleClosedBall z t)) i -
            F (scaleClosedBall z t : ℂ) (g₂.1 (scaleClosedBall z t)) i)‖
      ≤ r * (L * dist g₁.1 g₂.1) := mul_le_mul hz_norm hint_le (norm_nonneg _) hr.le
    _ = r * L * dist g₁.1 g₂.1 := by ring

end PolydiskAndOperatorHelpers

section RealFTCAndUniquenessBridge

private lemma continuousOn_ofReal_cpow_mul_F
    {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) {R₀ R₁ r : ℝ} (hrR₀ : r ≤ R₀) (w₀ : Fin d → ℂ)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F) (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁))
    {w : ℂ → (Fin d → ℂ)} (hw_diff : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) r))
    (hw_maps : MapsTo w (Metric.ball (0 : ℂ) r) (Metric.ball w₀ R₁)) (i : Fin d) :
    ContinuousOn (fun s : ℝ ↦ (s : ℂ) ^ (μ i : ℂ) * F (s : ℂ) (w (s : ℂ)) i)
      (Set.Ioo (-r) r) := by
  refine (continuous_ofReal_cpow_const (by simpa using hμ i)).continuousOn.mul ?_
  have hsub : MapsTo (fun s : ℝ ↦ ((s : ℂ), w (s : ℂ))) (Set.Ioo (-r) r)
      (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁) := fun s hs ↦ by
    have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
    exact ⟨Metric.ball_subset_ball hrR₀ hs_ball, hw_maps hs_ball⟩
  have hpair_cont : ContinuousOn (fun s : ℝ ↦ ((s : ℂ), w (s : ℂ))) (Set.Ioo (-r) r) :=
    Complex.continuous_ofReal.continuousOn.prodMk
      (hw_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun s hs ↦ by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact hs)
  exact (continuous_apply i).continuousOn.comp (hF.continuousOn.comp hpair_cont hsub)
    (mapsTo_univ _ _)

private lemma integralOp_eq_ofReal_cpow_mul_integral
    {d : ℕ} (μ : Fin d → ℝ) (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) (w : ℂ → (Fin d → ℂ))
    (i : Fin d) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * (x : ℂ)) (w ((t : ℂ) * (x : ℂ))) i =
      (x : ℂ) ^ (-(μ i : ℂ)) *
        ∫ s in (0 : ℝ)..x, (s : ℂ) ^ (μ i : ℂ) * F (s : ℂ) (w (s : ℂ)) i := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpow_cancel : (x : ℂ) ^ (-(μ i : ℂ)) * (x : ℂ) ^ (μ i : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hx_ne, neg_add_cancel, Complex.cpow_zero]
  have hint_congr : ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * (x : ℂ)) (w ((t : ℂ) * (x : ℂ))) i =
      (x : ℂ) ^ (-(μ i : ℂ)) * ∫ t in (0 : ℝ)..1,
        ((t * x : ℝ) : ℂ) ^ (μ i : ℂ) * F ((t * x : ℝ) : ℂ) (w ((t * x : ℝ) : ℂ)) i := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have hmul_pow : ((t * x : ℝ) : ℂ) ^ (μ i : ℂ) =
        (t : ℂ) ^ (μ i : ℂ) * (x : ℂ) ^ (μ i : ℂ) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht.1 hx.le]
    rw [hmul_pow, Complex.ofReal_mul]
    calc (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * (x : ℂ)) (w ((t : ℂ) * (x : ℂ))) i
        = ((x : ℂ) ^ (-(μ i : ℂ)) * (x : ℂ) ^ (μ i : ℂ)) *
            ((t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * (x : ℂ)) (w ((t : ℂ) * (x : ℂ))) i) := by
          rw [hpow_cancel, one_mul]
      _ = (x : ℂ) ^ (-(μ i : ℂ)) *
            (((t : ℂ) ^ (μ i : ℂ) * (x : ℂ) ^ (μ i : ℂ)) *
              F ((t : ℂ) * (x : ℂ)) (w ((t : ℂ) * (x : ℂ))) i) := by ring
  rw [hint_congr]
  have hsub := intervalIntegral.smul_integral_comp_mul_right
    (fun s : ℝ ↦ (s : ℂ) ^ (μ i : ℂ) * F (s : ℂ) (w (s : ℂ)) i) x (a := 0) (b := 1)
  simp only [zero_mul, one_mul] at hsub
  calc (x : ℂ) * ((x : ℂ) ^ (-(μ i : ℂ)) * ∫ t in (0 : ℝ)..1,
          ((t * x : ℝ) : ℂ) ^ (μ i : ℂ) * F ((t * x : ℝ) : ℂ) (w ((t * x : ℝ) : ℂ)) i)
      = (x : ℂ) ^ (-(μ i : ℂ)) * ((x : ℂ) * ∫ t in (0 : ℝ)..1,
          ((t * x : ℝ) : ℂ) ^ (μ i : ℂ) * F ((t * x : ℝ) : ℂ) (w ((t * x : ℝ) : ℂ)) i) := by ring
    _ = (x : ℂ) ^ (-(μ i : ℂ)) * (x • ∫ t in (0 : ℝ)..1,
          ((t * x : ℝ) : ℂ) ^ (μ i : ℂ) * F ((t * x : ℝ) : ℂ) (w ((t * x : ℝ) : ℂ)) i) := by
          rw [Complex.real_smul]
    _ = (x : ℂ) ^ (-(μ i : ℂ)) *
          ∫ s in (0 : ℝ)..x, (s : ℂ) ^ (μ i : ℂ) * F (s : ℂ) (w (s : ℂ)) i := by rw [hsub]

private lemma frequently_ofReal_Ioo_nhdsNE {r : ℝ} (hr : 0 < r) :
    ∃ᶠ z : ℂ in 𝓝[≠] ((r / 2 : ℝ) : ℂ), z ∈ Complex.ofReal '' Set.Ioo 0 r := by
  rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
  intro ε hε
  let y : ℝ := r / 2 + min (r / 4) (ε / 2)
  have hmin_pos : 0 < min (r / 4) (ε / 2) := lt_min (by linarith) (half_pos hε)
  have hy_ioo : y ∈ Set.Ioo 0 r :=
    ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith [min_le_left (r / 4) (ε / 2)]⟩
  refine ⟨(y : ℂ), ?_, ⟨y, hy_ioo, rfl⟩, Complex.ofReal_injective.ne (by dsimp only [y]; linarith)⟩
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (by dsimp only [y]; linarith)]
  calc y - r / 2 = min (r / 4) (ε / 2) := by dsimp only [y]; ring
    _ ≤ ε / 2 := min_le_right _ _
    _ < ε := half_lt_self hε

private lemma isDiagonalBriotBouquetSolOn_of_eq_integralOp
    {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) {R₀ R₁ r : ℝ} (hr : 0 < r) (hrR₀ : r ≤ R₀)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F)
      (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball (fun i ↦ b i / (μ i : ℂ)) R₁))
    {w : ℂ → (Fin d → ℂ)} (hw_diff : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) r))
    (hw_maps : MapsTo w (Metric.ball (0 : ℂ) r) (Metric.ball (fun i ↦ b i / (μ i : ℂ)) R₁))
    (hw_eq : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ i : Fin d,
      w z i = b i / (μ i : ℂ) + z * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * z) (w ((t : ℂ) * z)) i) :
    IsDiagonalBriotBouquetSolOn d μ b F w (Metric.ball (0 : ℂ) r) := by
  set w₀ : Fin d → ℂ := fun i ↦ b i / (μ i : ℂ)
  rw [isDiagonalBriotBouquetSolOn_of_isOpen_iff Metric.isOpen_ball]
  intro z hz i
  have hwi_diff : DifferentiableOn ℂ (fun u ↦ w u i) (Metric.ball (0 : ℂ) r) :=
    fun u hu ↦ (differentiableWithinAt_pi.mp (hw_diff u hu)) i
  have hwi_an : AnalyticOnNhd ℂ (fun u ↦ w u i) (Metric.ball (0 : ℂ) r) :=
    hwi_diff.analyticOnNhd Metric.isOpen_ball
  refine ⟨deriv (fun u ↦ w u i) z,
    (hwi_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt, ?_⟩
  let L : ℂ → ℂ := fun u ↦ u * deriv (fun v ↦ w v i) u + (μ i : ℂ) * w u i
  let R : ℂ → ℂ := fun u ↦ b i + u * F u (w u) i
  have hL_an : AnalyticOnNhd ℂ L (Metric.ball (0 : ℂ) r) :=
    (analyticOnNhd_id.mul hwi_an.deriv).add (analyticOnNhd_const.mul hwi_an)
  have hFw_diff : DifferentiableOn ℂ (fun u ↦ F u (w u) i) (Metric.ball (0 : ℂ) r) := by
    intro u hu
    have hp : (u, w u) ∈ Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁ :=
      ⟨Metric.ball_subset_ball hrR₀ hu, hw_maps hu⟩
    have hFu : DifferentiableAt ℂ (Function.uncurry F) (u, w u) :=
      (hF (u, w u) hp).differentiableAt
    have hpair : DifferentiableWithinAt ℂ (fun v ↦ (v, w v)) (Metric.ball (0 : ℂ) r) u :=
      differentiableWithinAt_id.prodMk (hw_diff u hu)
    have hcomp : DifferentiableWithinAt ℂ (fun v ↦ F v (w v)) (Metric.ball (0 : ℂ) r) u :=
      (hFu.comp_differentiableWithinAt u hpair :
        DifferentiableWithinAt ℂ (Function.uncurry F ∘ fun v ↦ (v, w v))
          (Metric.ball (0 : ℂ) r) u)
    exact (differentiableWithinAt_pi.mp hcomp) i
  have hR_an : AnalyticOnNhd ℂ R (Metric.ball (0 : ℂ) r) :=
    analyticOnNhd_const.add (analyticOnNhd_id.mul (hFw_diff.analyticOnNhd Metric.isOpen_ball))
  have hg_cont := continuousOn_ofReal_cpow_mul_F μ hμ F hrR₀ w₀ hF hw_diff hw_maps i
  have hLR_real : ∀ u ∈ Complex.ofReal '' Set.Ioo 0 r, L u = R u := by
    rintro u ⟨x, hx, rfl⟩
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      exact hx.2
    have hev : (fun y : ℝ ↦ w (y : ℂ) i) =ᶠ[𝓝 x]
        (fun y : ℝ ↦ w₀ i + (y : ℂ) ^ (-(μ i : ℂ)) *
          ∫ s in (0 : ℝ)..y, (s : ℂ) ^ (μ i : ℂ) * F (s : ℂ) (w (s : ℂ)) i) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hy_ball : (y : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hy.1.le]
        exact hy.2
      rw [hw_eq (y : ℂ) hy_ball i, integralOp_eq_ofReal_cpow_mul_integral μ F w i hy.1]
    have hx_ioo : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx.1], hx.2⟩
    have hIcc_sub : Set.Icc 0 x ⊆ Set.Ioo (-r) r := fun s hs ↦
      ⟨by linarith [hr, hs.1], hs.2.trans_lt hx.2⟩
    have hderiv_int : HasDerivAt (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y,
        (s : ℂ) ^ (μ i : ℂ) * F (s : ℂ) (w (s : ℂ)) i)
        ((x : ℂ) ^ (μ i : ℂ) * F (x : ℂ) (w (x : ℂ)) i) x :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono hIcc_sub).intervalIntegrable_of_Icc hx.1.le)
        (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo x hx_ioo)
        (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hx_ioo))
    have hderiv_pow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-(μ i : ℂ)))
        ((-(μ i : ℂ)) * (x : ℂ) ^ (-(μ i : ℂ) - 1)) x :=
      hasDerivAt_ofReal_cpow_const hx.1.ne'
        (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hμ i).ne'))
    have hderiv_real := ((hderiv_pow.mul hderiv_int).const_add (w₀ i)).congr_of_eventuallyEq hev
    have hderiv_cplx : HasDerivAt (fun y : ℝ ↦ w (y : ℂ) i)
        (deriv (fun v ↦ w v i) (x : ℂ)) x :=
      (hwi_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)).hasDerivAt.comp_ofReal
    have hdw_eq := hderiv_cplx.unique hderiv_real
    set J : ℂ := ∫ s in (0 : ℝ)..x, (s : ℂ) ^ (μ i : ℂ) * F (s : ℂ) (w (s : ℂ)) i
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hpow_sub : (x : ℂ) * (x : ℂ) ^ (-(μ i : ℂ) - 1) = (x : ℂ) ^ (-(μ i : ℂ)) := by
      have h1 : (x : ℂ) ^ (-(μ i : ℂ) - 1) * (x : ℂ) =
          (x : ℂ) ^ (-(μ i : ℂ) - 1) * (x : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
      rw [mul_comm, h1, ← Complex.cpow_add _ _ hx_ne, sub_add_cancel]
    have hpow_cancel : (x : ℂ) * ((x : ℂ) ^ (-(μ i : ℂ)) * (x : ℂ) ^ (μ i : ℂ)) = (x : ℂ) := by
      rw [← Complex.cpow_add _ _ hx_ne, neg_add_cancel, Complex.cpow_zero, mul_one]
    have hμ_ne : (μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ i).ne'
    have hμw₀ : (μ i : ℂ) * w₀ i = b i := mul_div_cancel₀ (b i) hμ_ne
    have hwx_eq : w (x : ℂ) i = w₀ i + (x : ℂ) ^ (-(μ i : ℂ)) * J := by
      rw [hw_eq (x : ℂ) hx_ball i, integralOp_eq_ofReal_cpow_mul_integral μ F w i hx.1]
    simp only [L, R]
    rw [hdw_eq, hwx_eq]
    calc (x : ℂ) * ((-(μ i : ℂ)) * (x : ℂ) ^ (-(μ i : ℂ) - 1) * J +
            (x : ℂ) ^ (-(μ i : ℂ)) * ((x : ℂ) ^ (μ i : ℂ) * F (x : ℂ) (w (x : ℂ)) i)) +
          (μ i : ℂ) * (w₀ i + (x : ℂ) ^ (-(μ i : ℂ)) * J)
        = (-(μ i : ℂ)) * ((x : ℂ) * (x : ℂ) ^ (-(μ i : ℂ) - 1)) * J +
            ((x : ℂ) * ((x : ℂ) ^ (-(μ i : ℂ)) * (x : ℂ) ^ (μ i : ℂ))) *
              F (x : ℂ) (w (x : ℂ)) i +
            (μ i : ℂ) * w₀ i + (μ i : ℂ) * (x : ℂ) ^ (-(μ i : ℂ)) * J := by ring
      _ = (-(μ i : ℂ)) * (x : ℂ) ^ (-(μ i : ℂ)) * J + (x : ℂ) * F (x : ℂ) (w (x : ℂ)) i +
            b i + (μ i : ℂ) * (x : ℂ) ^ (-(μ i : ℂ)) * J := by
          rw [hpow_sub, hpow_cancel, hμw₀]
      _ = b i + (x : ℂ) * F (x : ℂ) (w (x : ℂ)) i := by ring
  have hr2_mem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an (convex_ball (0 : ℂ) r).isPreconnected
    hr2_mem ((frequently_ofReal_Ioo_nhdsNE hr).mono hLR_real) hz

private lemma eq_integralOp_of_isDiagonalBriotBouquetSolOn
    {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) {R₀ R₁ r : ℝ} (hr : 0 < r) (hrR₀ : r ≤ R₀)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F)
      (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball (fun i ↦ b i / (μ i : ℂ)) R₁))
    {w : ℂ → (Fin d → ℂ)} (hw_diff : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) r))
    (hw_maps : MapsTo w (Metric.ball (0 : ℂ) r) (Metric.ball (fun i ↦ b i / (μ i : ℂ)) R₁))
    (hw_sol : IsDiagonalBriotBouquetSolOn d μ b F w (Metric.ball (0 : ℂ) r)) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ i : Fin d,
      w z i = b i / (μ i : ℂ) + z * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * z) (w ((t : ℂ) * z)) i := by
  set w₀ : Fin d → ℂ := fun i ↦ b i / (μ i : ℂ)
  rw [isDiagonalBriotBouquetSolOn_of_isOpen_iff Metric.isOpen_ball] at hw_sol
  intro z hz i
  have hwi_diff : DifferentiableOn ℂ (fun u ↦ w u i) (Metric.ball (0 : ℂ) r) :=
    fun u hu ↦ (differentiableWithinAt_pi.mp (hw_diff u hu)) i
  have hwi_an : AnalyticOnNhd ℂ (fun u ↦ w u i) (Metric.ball (0 : ℂ) r) :=
    hwi_diff.analyticOnNhd Metric.isOpen_ball
  have hop_an : AnalyticOnNhd ℂ
      (fun u : ℂ ↦ w₀ i + u * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * u) (w ((t : ℂ) * u)) i)
      (Metric.ball (0 : ℂ) r) :=
    (differentiableOn_integralOp_coord μ hμ w₀ F hrR₀ hF hw_diff hw_maps i).analyticOnNhd
      Metric.isOpen_ball
  have hg_cont := continuousOn_ofReal_cpow_mul_F μ hμ F hrR₀ w₀ hF hw_diff hw_maps i
  have hreal_eq : ∀ u ∈ Complex.ofReal '' Set.Ioo 0 r,
      w u i = w₀ i + u * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * u) (w ((t : ℂ) * u)) i := by
    rintro u ⟨x, hx, rfl⟩
    let gReal : ℝ → ℂ := fun s ↦ (s : ℂ) ^ (μ i : ℂ) * F (s : ℂ) (w (s : ℂ)) i
    let Φ : ℝ → ℂ := fun s ↦ (s : ℂ) ^ (μ i : ℂ) * (w (s : ℂ) i - w₀ i) -
      ∫ v in (0 : ℝ)..s, gReal v
    have hΦ_deriv : ∀ s ∈ Set.Ioo 0 r, HasDerivAt Φ 0 s := by
      intro s hs
      have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        exact hs.2
      obtain ⟨dw, hdw, heq⟩ := hw_sol (s : ℂ) hs_ball i
      have hdw_real : HasDerivAt (fun y : ℝ ↦ w (y : ℂ) i - w₀ i) dw s :=
        hdw.comp_ofReal.sub_const (w₀ i)
      have hpow_real : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (μ i : ℂ))
          ((μ i : ℂ) * (s : ℂ) ^ ((μ i : ℂ) - 1)) s :=
        hasDerivAt_ofReal_cpow_const hs.1.ne' (Complex.ofReal_ne_zero.mpr (hμ i).ne')
      have hs_ioo : s ∈ Set.Ioo (-r) r := ⟨by linarith [hs.1], hs.2⟩
      have hIcc_sub : Set.Icc 0 s ⊆ Set.Ioo (-r) r := fun v hv ↦
        ⟨by linarith [hr, hs.1, hv.1], hv.2.trans_lt hs.2⟩
      have hint_deriv : HasDerivAt (fun y : ℝ ↦ ∫ v in (0 : ℝ)..y, gReal v) (gReal s) s :=
        intervalIntegral.integral_hasDerivAt_right
          ((hg_cont.mono hIcc_sub).intervalIntegrable_of_Icc hs.1.le)
          (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo s hs_ioo)
          (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hs_ioo))
      have hsub_deriv := (hpow_real.mul hdw_real).sub hint_deriv
      convert hsub_deriv using 1
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
      have hpow_split : (s : ℂ) ^ ((μ i : ℂ) - 1) * (s : ℂ) = (s : ℂ) ^ (μ i : ℂ) := by
        have h1 : (s : ℂ) ^ ((μ i : ℂ) - 1) * (s : ℂ) =
            (s : ℂ) ^ ((μ i : ℂ) - 1) * (s : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
        rw [h1, ← Complex.cpow_add _ _ hs_ne, sub_add_cancel]
      have hμ_ne : (μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ i).ne'
      have hμw₀ : (μ i : ℂ) * w₀ i = b i := mul_div_cancel₀ (b i) hμ_ne
      calc (0 : ℂ)
          = (s : ℂ) ^ ((μ i : ℂ) - 1) *
              ((s : ℂ) * dw + (μ i : ℂ) * w (s : ℂ) i -
                (b i + (s : ℂ) * F (s : ℂ) (w (s : ℂ)) i)) := by
              rw [heq, sub_self, mul_zero]
        _ = ((μ i : ℂ) * (s : ℂ) ^ ((μ i : ℂ) - 1) * (w (s : ℂ) i - w₀ i) +
              ((s : ℂ) ^ ((μ i : ℂ) - 1) * (s : ℂ)) * dw) -
              ((s : ℂ) ^ ((μ i : ℂ) - 1) * (s : ℂ)) * F (s : ℂ) (w (s : ℂ)) i := by
              rw [← hμw₀]; ring
        _ = ((μ i : ℂ) * (s : ℂ) ^ ((μ i : ℂ) - 1) * (w (s : ℂ) i - w₀ i) +
              (s : ℂ) ^ (μ i : ℂ) * dw) - gReal s := by
              rw [hpow_split]
    have hΦ_const : ∀ s ∈ Set.Ioo 0 r, Φ s = Φ x := fun s hs ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy ↦ (hΦ_deriv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hΦ_deriv y hy).deriv) hs hx
    have hIcc_half : Set.Icc 0 (r / 2) ⊆ Set.Ioo (-r) r := fun v hv ↦
      ⟨by linarith [hr, hv.1], by linarith [hv.2]⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r / 2)).exists_bound_of_continuousOn
      (hg_cont.mono hIcc_half)
    have hC_nn : 0 ≤ C := (norm_nonneg (gReal 0)).trans
      (hC 0 ⟨le_rfl, (half_pos hr).le⟩)
    have htend_int : Tendsto (fun ε : ℝ ↦ ∫ v in (0 : ℝ)..ε, gReal v) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      refine ⟨min (r / 2) (δ / (C + 1)), lt_min (half_pos hr) (div_pos hδ (by positivity)),
        fun ε hε_pos hε_lt ↦ ?_⟩
      rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε_pos)] at hε_lt
      have hε_half : ε ≤ r / 2 := hε_lt.le.trans (min_le_left _ _)
      have hint_le : ‖∫ v in (0 : ℝ)..ε, gReal v‖ ≤ C * ε := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun v hv ↦ ?_).trans
          (by rw [sub_zero, abs_of_nonneg (le_of_lt hε_pos)])
        rw [uIoc_of_le (le_of_lt hε_pos)] at hv
        exact hC v ⟨hv.1.le, hv.2.trans hε_half⟩
      rw [dist_zero_right]
      calc ‖∫ v in (0 : ℝ)..ε, gReal v‖
          ≤ C * ε := hint_le
        _ ≤ C * (δ / (C + 1)) := mul_le_mul_of_nonneg_left
            (hε_lt.le.trans (min_le_right _ _)) hC_nn
        _ < δ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    have htend_pow : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ (μ i : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) ^ (μ i : ℂ)) 0 :=
        (continuous_ofReal_cpow_const (by simpa using hμ i)).continuousAt
      have h0 : ((0 : ℝ) : ℂ) ^ (μ i : ℂ) = 0 := by
        rw [Complex.ofReal_zero, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (hμ i).ne')]
      exact (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
    have htend_w : Tendsto (fun ε : ℝ ↦ w (ε : ℂ) i - w₀ i) (𝓝[>] 0) (𝓝 (w 0 i - w₀ i)) := by
      have hw0_cont : ContinuousAt (fun u : ℂ ↦ w u i - w₀ i) (0 : ℂ) :=
        (hwi_diff.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).sub_const (w₀ i)
      exact (hw0_cont.tendsto.comp
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto).mono_left
        nhdsWithin_le_nhds
    have htend_Φ_zero : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
      have hmul := htend_pow.mul htend_w
      rw [zero_mul] at hmul
      simpa only [Φ, sub_zero] using hmul.sub htend_int
    have htend_Φ_const : Tendsto Φ (𝓝[>] 0) (𝓝 (Φ x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
      exact (hΦ_const ε hε).symm
    have hΦx_zero : Φ x = 0 := tendsto_nhds_unique htend_Φ_const htend_Φ_zero
    have hpow_mul : (x : ℂ) ^ (μ i : ℂ) * (w (x : ℂ) i - w₀ i) =
        ∫ v in (0 : ℝ)..x, gReal v := sub_eq_zero.mp hΦx_zero
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hpow_inv : (x : ℂ) ^ (-(μ i : ℂ)) * (x : ℂ) ^ (μ i : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hx_ne, neg_add_cancel, Complex.cpow_zero]
    rw [integralOp_eq_ofReal_cpow_mul_integral μ F w i hx.1]
    calc w (x : ℂ) i
        = w₀ i + (w (x : ℂ) i - w₀ i) := by ring
      _ = w₀ i + ((x : ℂ) ^ (-(μ i : ℂ)) * (x : ℂ) ^ (μ i : ℂ)) * (w (x : ℂ) i - w₀ i) := by
          rw [hpow_inv, one_mul]
      _ = w₀ i + (x : ℂ) ^ (-(μ i : ℂ)) * ((x : ℂ) ^ (μ i : ℂ) * (w (x : ℂ) i - w₀ i)) := by
          ring
      _ = w₀ i + (x : ℂ) ^ (-(μ i : ℂ)) * ∫ v in (0 : ℝ)..x, gReal v := by
          rw [hpow_mul]
  have hr2_mem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  exact hwi_an.eqOn_of_preconnected_of_frequently_eq hop_an
    (convex_ball (0 : ℂ) r).isPreconnected hr2_mem
    ((frequently_ofReal_Ioo_nhdsNE hr).mono hreal_eq) hz

private lemma dense_subtype_ball_closedBall {r : ℝ} (hr : 0 < r) :
    Dense (Subtype.val ⁻¹' Metric.ball (0 : ℂ) r : Set (Metric.closedBall (0 : ℂ) r)) := by
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hu0 : u.1 = 0
  · refine ⟨⟨0, Metric.mem_closedBall_self hr.le⟩, Metric.mem_ball_self hr, ?_⟩
    simp [Subtype.dist_eq, hu0, hε]
  · have hu_pos : 0 < ‖u.1‖ := norm_pos_iff.mpr hu0
    let θ : ℝ := max 0 (1 - ε / (2 * ‖u.1‖))
    have hθ_lt : θ < 1 :=
      max_lt zero_lt_one (by linarith [div_pos hε (by positivity : 0 < 2 * ‖u.1‖)])
    have hθu_ball : (θ : ℂ) * u.1 ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_max_left _ _)]
      calc θ * ‖u.1‖ < 1 * ‖u.1‖ := mul_lt_mul_of_pos_right hθ_lt hu_pos
        _ = ‖u.1‖ := one_mul _
        _ ≤ r := norm_le_of_mem_closedBall u.2
    refine ⟨⟨(θ : ℂ) * u.1, Metric.ball_subset_closedBall hθu_ball⟩, hθu_ball, ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsub : u.1 - (θ : ℂ) * u.1 = ((1 - θ : ℝ) : ℂ) * u.1 := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [θ]; linarith)]
    have h1θ : 1 - θ ≤ ε / (2 * ‖u.1‖) := by
      dsimp only [θ]; linarith [le_max_right (0 : ℝ) (1 - ε / (2 * ‖u.1‖))]
    calc (1 - θ) * ‖u.1‖
        ≤ (ε / (2 * ‖u.1‖)) * ‖u.1‖ := mul_le_mul_of_nonneg_right h1θ hu_pos.le
      _ = ε / 2 := by field_simp [hu_pos.ne']
      _ < ε := half_lt_self hε

private noncomputable def mkBBFixed {d : ℕ} (w₀ : Fin d → ℂ) {r r' R₁' : ℝ}
    (hr' : r' < r) (hR₁' : 0 < R₁')
    {w : ℂ → (Fin d → ℂ)} (hd : DifferentiableOn ℂ w (Metric.ball 0 r))
    (hbd : ∀ z ∈ Metric.closedBall (0 : ℂ) r', ‖w z - w₀‖ ≤ R₁') :
    bbFixedSet d w₀ r' R₁' :=
  let bcf : Metric.closedBall (0 : ℂ) r' →ᵇ (Fin d → ℂ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ w z.1) (hd.continuousOn.comp_continuous continuous_subtype_val
        fun z ↦ Metric.closedBall_subset_ball hr' z.2)
      (‖w₀‖ + R₁') fun z ↦ by
        have h := norm_add_le (w z.1 - w₀) w₀
        rw [sub_add_cancel] at h
        linarith [hbd z.1 z.2]
  ⟨bcf, ⟨(BoundedContinuousFunction.dist_le hR₁'.le).mpr fun z ↦ by
      rw [dist_eq_norm, BoundedContinuousFunction.const_apply]; exact hbd z.1 z.2,
    (hd.mono (Metric.ball_subset_ball hr'.le)).congr fun z hz ↦ by
      rw [Subtype.val_injective.extend_apply bcf 0 ⟨z, Metric.ball_subset_closedBall hz⟩]; rfl⟩⟩

private lemma isFixedPt_bbIntegralOp_of_eqOn
    {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i) (w₀ : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ))
    {R₀ R₁ r r₁ R₁' M : ℝ} (hr : 0 < r) (hrr₁ : r ≤ r₁) (hr₁R₀ : r₁ < R₀) (hR₁' : R₁' < R₁)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F) (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball w₀ R₁))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) r₁, ∀ w ∈ Metric.closedBall w₀ R₁', ‖F z w‖ ≤ M)
    (hrM : r * M ≤ R₁')
    {w : ℂ → (Fin d → ℂ)}
    (heq_op : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ i : Fin d,
      w z i = w₀ i + z * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * z) (w ((t : ℂ) * z)) i)
    (g : bbFixedSet d w₀ r R₁')
    (hg_eq : ∀ z : Metric.closedBall (0 : ℂ) r, g.1 z = w z.1) :
    bbIntegralOp μ hμ w₀ F hr hrr₁ hr₁R₀ hR₁' hF hM hrM g = g := by
  ext z i
  have heq_ball : ∀ u (hu : u ∈ Metric.ball (0 : ℂ) r),
      (bbIntegralOp μ hμ w₀ F hr hrr₁ hr₁R₀ hR₁' hF hM hrM g).1
        ⟨u, Metric.ball_subset_closedBall hu⟩ i =
        g.1 ⟨u, Metric.ball_subset_closedBall hu⟩ i := by
    intro u hu
    let zPt : Metric.closedBall (0 : ℂ) r := ⟨u, Metric.ball_subset_closedBall hu⟩
    rw [hg_eq zPt, heq_op u hu i, bbIntegralOp_apply]
    have hint_eq : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ i : ℂ) *
        F (scaleClosedBall zPt t : ℂ) (g.1 (scaleClosedBall zPt t)) i) =
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * u) (w ((t : ℂ) * u)) i := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have hsc : (scaleClosedBall zPt t : ℂ) = (t : ℂ) * u :=
        scaleClosedBall_coe_of_mem_Icc zPt ht
      rw [hg_eq (scaleClosedBall zPt t), hsc]
    rw [hint_eq]
  exact congrFun
    (((continuous_apply (A := fun _ : Fin d ↦ ℂ) i).comp
      (bbIntegralOp μ hμ w₀ F hr hrr₁ hr₁R₀ hR₁' hF hM hrM g).1.continuous).ext_on
      (dense_subtype_ball_closedBall hr)
      ((continuous_apply (A := fun _ : Fin d ↦ ℂ) i).comp g.1.continuous)
      fun u hu ↦ heq_ball u.1 hu) z

private lemma analyticOnNhd_matrixTransform
    {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℝ) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) {R₀ R₁ : ℝ} (hR₁ : 0 < R₁)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F)
      (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball (P *ᵥ fun i ↦ (Q *ᵥ b) i / (μ i : ℂ)) R₁)) :
    0 < R₁ / (‖(Matrix.mulVecLin P).toContinuousLinearMap‖ + 1) ∧
    AnalyticOnNhd ℂ (Function.uncurry (fun z v ↦ Q *ᵥ F z (P *ᵥ v)))
      (Metric.ball (0 : ℂ) R₀ ×ˢ
        Metric.ball (fun i ↦ (Q *ᵥ b) i / (μ i : ℂ))
          (R₁ / (‖(Matrix.mulVecLin P).toContinuousLinearMap‖ + 1))) := by
  let P_clm : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := (Matrix.mulVecLin P).toContinuousLinearMap
  let Q_clm : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := (Matrix.mulVecLin Q).toContinuousLinearMap
  set C : ℝ := ‖P_clm‖
  set R₁' : ℝ := R₁ / (C + 1)
  have hR₁'_pos : 0 < R₁' := div_pos hR₁ (by positivity)
  set v₀ : Fin d → ℂ := fun i ↦ (Q *ᵥ b) i / (μ i : ℂ)
  refine ⟨hR₁'_pos, fun p hp ↦ ?_⟩
  rcases hp with ⟨hz, hv⟩
  have hPv : P *ᵥ p.2 ∈ Metric.ball (P *ᵥ v₀) R₁ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Matrix.mulVec_sub]
    have hle : ‖P *ᵥ (p.2 - v₀)‖ ≤ C * ‖p.2 - v₀‖ := P_clm.le_opNorm (p.2 - v₀)
    have hv_lt : ‖p.2 - v₀‖ < R₁' := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    calc ‖P *ᵥ (p.2 - v₀)‖
        ≤ C * ‖p.2 - v₀‖ := hle
      _ ≤ C * R₁' := mul_le_mul_of_nonneg_left hv_lt.le (norm_nonneg P_clm)
      _ = R₁ * (C / (C + 1)) := by simp only [R₁']; ring
      _ < R₁ * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one (by positivity)).mpr (lt_add_one C)) hR₁
      _ = R₁ := mul_one R₁
  have hF_at : AnalyticAt ℂ (Function.uncurry F) (p.1, P_clm p.2) :=
    hF (p.1, P_clm p.2) ⟨hz, hPv⟩
  have hlin : AnalyticAt ℂ (fun q : ℂ × (Fin d → ℂ) ↦ (q.1, P_clm q.2)) p :=
    analyticAt_fst.prod ((P_clm.analyticAt p.2).comp analyticAt_snd)
  exact AnalyticAt.comp_of_eq (Q_clm.analyticAt (F p.1 (P_clm p.2)))
    (AnalyticAt.comp_of_eq hF_at hlin rfl) rfl

private lemma mul_min_div_add_one_le {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) :
    a / (M + 1) * M ≤ a := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

private lemma one_div_two_mul_add_one_mul_lt {L : ℝ} (hL : 0 ≤ L) :
    1 / (2 * (L + 1)) * L < 1 := by
  rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith

end RealFTCAndUniquenessBridge

section MainExistenceAndUniqueness

/-- Local holomorphic existence, convergent power-series expansion, and regular-singular solution
property on an open disk around `0` for a diagonal Briot–Bouquet system
`z * w'(z) + diag(μ) * w(z) = b + z * F(z, w(z))` with strictly positive real indicial exponents
`μ i > 0` and analytic `F` on `Metric.ball 0 R₀ ×ˢ Metric.ball (fun i ↦ b i / μ i) R₁`. -/
theorem exists_analyticOnNhd_diagonalBriotBouquet
    (d : ℕ) (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F)
      (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball (fun i ↦ b i / (μ i : ℂ)) R₁)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R₀ ∧ ∃ w : ℂ → (Fin d → ℂ),
      AnalyticOnNhd ℂ w (Metric.ball 0 r) ∧
      (∀ i : Fin d, ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
        HasFPowerSeriesOnBall (fun z ↦ w z i) p 0 (ENNReal.ofReal r)) ∧
      w 0 = (fun i ↦ b i / (μ i : ℂ)) ∧
      IsDiagonalBriotBouquetSolOn d μ b F w (Metric.ball 0 r) := by
  set w₀ : Fin d → ℂ := fun i ↦ b i / (μ i : ℂ)
  obtain ⟨r₁, R₁', M, L, hr₁_pos, hr₁_lt, hR₁'_pos, hR₁'_lt, hM_nn, hL_nn, hM, hL⟩ :=
    exists_polydisk_bounds_of_analyticOnNhd F w₀ hR₀ hR₁ hF
  set rContr : ℝ := min r₁ (min (R₁' / (M + 1)) (1 / (2 * (L + 1))))
  have hrContr_pos : 0 < rContr :=
    lt_min hr₁_pos (lt_min (div_pos hR₁'_pos (by positivity)) (div_pos one_pos (by positivity)))
  have hrContr_r₁ : rContr ≤ r₁ := min_le_left _ _
  have hrContr_M : rContr * M ≤ R₁' :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hM_nn).trans
      (mul_min_div_add_one_le hR₁'_pos.le hM_nn)
  have hrContr_L : rContr * L < 1 :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hL_nn).trans_lt
      (one_div_two_mul_add_one_mul_lt hL_nn)
  have hS_closed : IsClosed (bbFixedSet d w₀ rContr R₁') :=
    isClosed_bbFixedSet d w₀ rContr R₁'
  have hS_comp : CompleteSpace (bbFixedSet d w₀ rContr R₁') := hS_closed.completeSpace_coe
  have hS_nonempty : Nonempty (bbFixedSet d w₀ rContr R₁') :=
    ⟨⟨BoundedContinuousFunction.const _ w₀, ⟨by simpa using hR₁'_pos.le,
      (differentiableOn_const w₀).congr fun z hz ↦ by
        rw [Subtype.val_injective.extend_apply _ (0 : ℂ → Fin d → ℂ)
          ⟨z, Metric.ball_subset_closedBall hz⟩, BoundedContinuousFunction.const_apply]⟩⟩⟩
  let T := bbIntegralOp μ hμ w₀ F hrContr_pos hrContr_r₁ hr₁_lt hR₁'_lt hF hM hrContr_M
  have hT_contr := contractingWith_bbIntegralOp μ hμ w₀ F hrContr_pos hrContr_r₁ hr₁_lt hR₁'_lt
    hL_nn hF hM hL hrContr_M hrContr_L
  let gFix : bbFixedSet d w₀ rContr R₁' := ContractingWith.fixedPoint T hT_contr
  have hgFix_pt : T gFix = gFix := ContractingWith.fixedPoint_isFixedPt hT_contr
  let w : ℂ → (Fin d → ℂ) := Function.extend Subtype.val gFix.1 (0 : ℂ → Fin d → ℂ)
  have hw_diff_contr : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) rContr) := gFix.2.2
  have hw_maps_contr : MapsTo w (Metric.ball (0 : ℂ) rContr) (Metric.ball w₀ R₁) := fun z hz ↦ by
    have hz_cl := Metric.ball_subset_closedBall hz
    dsimp only [w]
    rw [Subtype.val_injective.extend_apply gFix.1 (0 : ℂ → Fin d → ℂ) ⟨z, hz_cl⟩,
      Metric.mem_ball, dist_eq_norm]
    have hpt := (BoundedContinuousFunction.dist_coe_le_dist ⟨z, hz_cl⟩).trans gFix.2.1
    rw [BoundedContinuousFunction.const_apply, dist_eq_norm] at hpt
    exact hpt.trans_lt hR₁'_lt
  have hw_eq_contr : ∀ z ∈ Metric.ball (0 : ℂ) rContr, ∀ i : Fin d,
      w z i = w₀ i + z * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * z) (w ((t : ℂ) * z)) i := by
    intro z hz i
    have hz_cl := Metric.ball_subset_closedBall hz
    have hpt := DFunLike.congr_fun (Subtype.ext_iff.mp hgFix_pt) ⟨z, hz_cl⟩
    have hlhs : w z i = gFix.1 ⟨z, hz_cl⟩ i := by
      dsimp only [w]
      rw [Subtype.val_injective.extend_apply gFix.1 (0 : ℂ → Fin d → ℂ) ⟨z, hz_cl⟩]
    rw [hlhs, ← hpt, bbIntegralOp_apply]
    have hint_eq : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ i : ℂ) *
        F (scaleClosedBall ⟨z, hz_cl⟩ t : ℂ) (gFix.1 (scaleClosedBall ⟨z, hz_cl⟩ t)) i) =
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (μ i : ℂ) * F ((t : ℂ) * z) (w ((t : ℂ) * z)) i := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have hsc := scaleClosedBall_coe_of_mem_Icc ⟨z, hz_cl⟩ ht
      have htz_cl : (t : ℂ) * z ∈ Metric.closedBall (0 : ℂ) rContr := by
        rw [← hsc]; exact (scaleClosedBall ⟨z, hz_cl⟩ t).2
      have hw_tz : w ((t : ℂ) * z) = gFix.1 (scaleClosedBall ⟨z, hz_cl⟩ t) := by
        dsimp only [w]
        rw [Subtype.val_injective.extend_apply gFix.1 (0 : ℂ → Fin d → ℂ) ⟨(t : ℂ) * z, htz_cl⟩]
        exact congrArg gFix.1 (Subtype.ext hsc.symm)
      rw [hsc, hw_tz]
    rw [hint_eq]
  have hw_sol_contr : IsDiagonalBriotBouquetSolOn d μ b F w (Metric.ball (0 : ℂ) rContr) :=
    isDiagonalBriotBouquetSolOn_of_eq_integralOp μ hμ b F hrContr_pos (hrContr_r₁.trans hr₁_lt.le)
      hF hw_diff_contr hw_maps_contr hw_eq_contr
  let rNN : ℝ≥0 := ⟨rContr / 2, (half_pos hrContr_pos).le⟩
  have hrNN_pos : 0 < rNN := half_pos hrContr_pos
  have hr_lt_contr : (rNN : ℝ) < rContr := half_lt_self hrContr_pos
  have hball_sub : Metric.ball (0 : ℂ) rNN ⊆ Metric.ball (0 : ℂ) rContr :=
    Metric.ball_subset_ball hr_lt_contr.le
  have hcl_sub : Metric.closedBall (0 : ℂ) rNN ⊆ Metric.ball (0 : ℂ) rContr :=
    Metric.closedBall_subset_ball hr_lt_contr
  refine ⟨rNN, hrNN_pos, hr_lt_contr.le.trans (hrContr_r₁.trans hr₁_lt.le), w,
    (hw_diff_contr.mono hball_sub).analyticOnNhd Metric.isOpen_ball, fun i ↦ ?_,
    funext fun i ↦ hw_sol_contr.eval_zero (Metric.mem_ball_self hrContr_pos) (hμ i).ne',
    hw_sol_contr.mono hball_sub⟩
  have hwi_cl : DifferentiableOn ℂ (fun z ↦ w z i) (Metric.closedBall (0 : ℂ) rNN) :=
    fun z hz ↦ (differentiableWithinAt_pi.mp ((hw_diff_contr z (hcl_sub hz)).mono hcl_sub)) i
  refine ⟨cauchyPowerSeries (fun z ↦ w z i) 0 rNN, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact hwi_cl.hasFPowerSeriesOnBall hrNN_pos

/-- Global differentiable specialization of
`PaperLib.ODE.exists_analyticOnNhd_diagonalBriotBouquet` when `Function.uncurry F` is entire on
`ℂ × (Fin d → ℂ)`. -/
theorem exists_analyticOnNhd_diagonalBriotBouquet_of_differentiable
    (d : ℕ) (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) (hF : Differentiable ℂ (Function.uncurry F)) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : ℂ → (Fin d → ℂ),
      AnalyticOnNhd ℂ w (Metric.ball 0 r) ∧
      (∀ i : Fin d, ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
        HasFPowerSeriesOnBall (fun z ↦ w z i) p 0 (ENNReal.ofReal r)) ∧
      w 0 = (fun i ↦ b i / (μ i : ℂ)) ∧
      IsDiagonalBriotBouquetSolOn d μ b F w (Metric.ball 0 r) := by
  have hF_an : AnalyticOnNhd ℂ (Function.uncurry F)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (fun i ↦ b i / (μ i : ℂ)) 1) :=
    (hF.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ).mono (Set.subset_univ _)
  obtain ⟨r, hr_pos, _, w, hw_an, hw_ps, hw_zero, hw_sol⟩ :=
    exists_analyticOnNhd_diagonalBriotBouquet d μ hμ b F zero_lt_one zero_lt_one hF_an
  exact ⟨r, hr_pos, w, hw_an, hw_ps, hw_zero, hw_sol⟩

/-- Open-disk uniqueness for diagonal Briot–Bouquet systems with positive real indicial exponents
`μ i > 0`: any two complex-differentiable solutions on `Metric.ball 0 r` (`0 < r`) coincide on
all of `Metric.ball 0 r`. -/
theorem eqOn_ball_of_isDiagonalBriotBouquetSolOn
    (d : ℕ) (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i) (b : Fin d → ℂ)
    (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)) {R₀ R₁ r : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F)
      (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball (fun i ↦ b i / (μ i : ℂ)) R₁))
    {w₁ w₂ : ℂ → (Fin d → ℂ)}
    (hd₁ : DifferentiableOn ℂ w₁ (Metric.ball 0 r))
    (hd₂ : DifferentiableOn ℂ w₂ (Metric.ball 0 r))
    (hw₁ : IsDiagonalBriotBouquetSolOn d μ b F w₁ (Metric.ball 0 r))
    (hw₂ : IsDiagonalBriotBouquetSolOn d μ b F w₂ (Metric.ball 0 r)) :
    Set.EqOn w₁ w₂ (Metric.ball 0 r) := by
  set w₀ : Fin d → ℂ := fun i ↦ b i / (μ i : ℂ)
  obtain ⟨r₁, R₁', M, L, hr₁_pos, hr₁_lt, hR₁'_pos, hR₁'_lt, hM_nn, hL_nn, hM, hL⟩ :=
    exists_polydisk_bounds_of_analyticOnNhd F w₀ hR₀ hR₁ hF
  have hw₁_0 : w₁ 0 = w₀ := funext fun i ↦ hw₁.eval_zero (Metric.mem_ball_self hr) (hμ i).ne'
  have hw₂_0 : w₂ 0 = w₀ := funext fun i ↦ hw₂.eval_zero (Metric.mem_ball_self hr) (hμ i).ne'
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousAt_iff.mp
    (hd₁.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
    R₁' hR₁'_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.continuousAt_iff.mp
    (hd₂.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
    R₁' hR₁'_pos
  set r' : ℝ := min (min (r / 2) r₁)
    (min (min (δ₁ / 2) (δ₂ / 2)) (min (R₁' / (M + 1)) (1 / (2 * (L + 1)))))
  have hr'_pos : 0 < r' :=
    lt_min (lt_min (half_pos hr) hr₁_pos)
      (lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
        (lt_min (div_pos hR₁'_pos (by positivity)) (div_pos one_pos (by positivity))))
  have hr'_lt_r : r' < r :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hr'_r₁ : r' ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr'_δ₁ : r' < δ₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _) |>.trans_lt
      (half_lt_self hδ₁_pos)
  have hr'_δ₂ : r' < δ₂ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _) |>.trans_lt
      (half_lt_self hδ₂_pos)
  have hr'_M : r' * M ≤ R₁' :=
    (mul_le_mul_of_nonneg_right
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)) hM_nn).trans
      (mul_min_div_add_one_le hR₁'_pos.le hM_nn)
  have hr'_L : r' * L < 1 :=
    (mul_le_mul_of_nonneg_right
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)) hL_nn).trans_lt
      (one_div_two_mul_add_one_mul_lt hL_nn)
  have hS_closed : IsClosed (bbFixedSet d w₀ r' R₁') := isClosed_bbFixedSet d w₀ r' R₁'
  have hS_comp : CompleteSpace (bbFixedSet d w₀ r' R₁') := hS_closed.completeSpace_coe
  have hball_sub : Metric.ball (0 : ℂ) r' ⊆ Metric.ball (0 : ℂ) r :=
    Metric.ball_subset_ball hr'_lt_r.le
  have hbd₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) r', ‖w₁ z - w₀‖ ≤ R₁' := fun z hz ↦ by
    have hz_lt : dist z 0 < δ₁ := by
      rw [dist_zero_right]; exact (norm_le_of_mem_closedBall hz).trans_lt hr'_δ₁
    have hdw := (hδ₁_ball hz_lt).le
    rwa [hw₁_0, dist_eq_norm] at hdw
  have hbd₂ : ∀ z ∈ Metric.closedBall (0 : ℂ) r', ‖w₂ z - w₀‖ ≤ R₁' := fun z hz ↦ by
    have hz_lt : dist z 0 < δ₂ := by
      rw [dist_zero_right]; exact (norm_le_of_mem_closedBall hz).trans_lt hr'_δ₂
    have hdw := (hδ₂_ball hz_lt).le
    rwa [hw₂_0, dist_eq_norm] at hdw
  let g₁ := mkBBFixed w₀ hr'_lt_r hR₁'_pos hd₁ hbd₁
  let g₂ := mkBBFixed w₀ hr'_lt_r hR₁'_pos hd₂ hbd₂
  have hS_nonempty : Nonempty (bbFixedSet d w₀ r' R₁') := ⟨g₁⟩
  let T := bbIntegralOp μ hμ w₀ F hr'_pos hr'_r₁ hr₁_lt hR₁'_lt hF hM hr'_M
  have hT_contr := contractingWith_bbIntegralOp μ hμ w₀ F hr'_pos hr'_r₁ hr₁_lt hR₁'_lt
    hL_nn hF hM hL hr'_M hr'_L
  have hw₁_maps : MapsTo w₁ (Metric.ball (0 : ℂ) r') (Metric.ball w₀ R₁) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hbd₁ z (Metric.ball_subset_closedBall hz)).trans_lt hR₁'_lt
  have hw₂_maps : MapsTo w₂ (Metric.ball (0 : ℂ) r') (Metric.ball w₀ R₁) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hbd₂ z (Metric.ball_subset_closedBall hz)).trans_lt hR₁'_lt
  have heq_op₁ := eq_integralOp_of_isDiagonalBriotBouquetSolOn μ hμ b F hr'_pos
    (hr'_r₁.trans hr₁_lt.le) hF (hd₁.mono hball_sub) hw₁_maps (hw₁.mono hball_sub)
  have heq_op₂ := eq_integralOp_of_isDiagonalBriotBouquetSolOn μ hμ b F hr'_pos
    (hr'_r₁.trans hr₁_lt.le) hF (hd₂.mono hball_sub) hw₂_maps (hw₂.mono hball_sub)
  have hfix₁ : T g₁ = g₁ := isFixedPt_bbIntegralOp_of_eqOn μ hμ w₀ F hr'_pos hr'_r₁ hr₁_lt
    hR₁'_lt hF hM hr'_M heq_op₁ g₁ fun z ↦ rfl
  have hfix₂ : T g₂ = g₂ := isFixedPt_bbIntegralOp_of_eqOn μ hμ w₀ F hr'_pos hr'_r₁ hr₁_lt
    hR₁'_lt hF hM hr'_M heq_op₂ g₂ fun z ↦ rfl
  have hg_eq : g₁ = g₂ :=
    (ContractingWith.fixedPoint_unique hT_contr hfix₁).trans
      (ContractingWith.fixedPoint_unique hT_contr hfix₂).symm
  have hw_eq_r' : Set.EqOn w₁ w₂ (Metric.ball (0 : ℂ) r') := fun z hz ↦
    DFunLike.congr_fun (Subtype.ext_iff.mp hg_eq) ⟨z, Metric.ball_subset_closedBall hz⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), w₁ z = w₂ z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    set y : ℂ := ((min (r' / 2) (ε / 2) : ℝ) : ℂ)
    have hy_pos : 0 < min (r' / 2) (ε / 2) := lt_min (half_pos hr'_pos) (half_pos hε)
    have hy_ball : y ∈ Metric.ball (0 : ℂ) r' := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr'_pos)
    refine ⟨y, ?_, hw_eq_r' hy_ball, Complex.ofReal_ne_zero.mpr hy_pos.ne'⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  exact (hd₁.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hd₂.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) r).isPreconnected
    (Metric.mem_ball_self hr) hfreq

/-- Local holomorphic existence, convergent power-series expansion, and regular-singular solution
property on an open disk around `0` for a diagonalizable matrix Briot–Bouquet system
`z * w'(z) + M₀ *ᵥ w(z) = b + z * F(z, w(z))` with `Q * M₀ * P = diag(μ)` (`μ i > 0`). -/
theorem exists_analyticOnNhd_matrixBriotBouquet
    (d : ℕ) (M₀ P Q : Matrix (Fin d) (Fin d) ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i)
    (hdiag : Q * M₀ * P = Matrix.diagonal (fun i ↦ (μ i : ℂ)))
    (b : Fin d → ℂ) (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ))
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F)
      (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball (P *ᵥ fun i ↦ (Q *ᵥ b) i / (μ i : ℂ)) R₁)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R₀ ∧ ∃ w : ℂ → (Fin d → ℂ),
      AnalyticOnNhd ℂ w (Metric.ball 0 r) ∧
      (∀ i : Fin d, ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
        HasFPowerSeriesOnBall (fun z ↦ w z i) p 0 (ENNReal.ofReal r)) ∧
      M₀ *ᵥ w 0 = b ∧
      IsMatrixBriotBouquetSolOn d M₀ b F w (Metric.ball 0 r) := by
  let P_clm : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := (Matrix.mulVecLin P).toContinuousLinearMap
  obtain ⟨hR₁'_pos, hFTilde⟩ := analyticOnNhd_matrixTransform P Q μ b F hR₁ hF
  set bTilde : Fin d → ℂ := Q *ᵥ b
  let FTilde : ℂ → (Fin d → ℂ) → (Fin d → ℂ) := fun z v ↦ Q *ᵥ F z (P *ᵥ v)
  obtain ⟨r, hr_pos, hr_le, v, hv_an, _, _, hv_sol⟩ :=
    exists_analyticOnNhd_diagonalBriotBouquet d μ hμ bTilde FTilde hR₀ hR₁'_pos hFTilde
  let w : ℂ → (Fin d → ℂ) := fun z ↦ P *ᵥ v z
  have hw_an : AnalyticOnNhd ℂ w (Metric.ball 0 r) := fun z hz ↦
    (P_clm.analyticAt (v z)).comp (hv_an z hz)
  have hw_sol : IsMatrixBriotBouquetSolOn d M₀ b F w (Metric.ball 0 r) := by
    rw [isMatrixBriotBouquetSolOn_diagonalize hPQ hQP hdiag]
    have hQv : (fun z ↦ Q *ᵥ w z) = v := by
      ext z i; simp only [w, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
    simpa only [hQv] using hv_sol
  let rNN : ℝ≥0 := ⟨r / 2, (half_pos hr_pos).le⟩
  have hrNN_pos : 0 < rNN := half_pos hr_pos
  have hr_lt : (rNN : ℝ) < r := half_lt_self hr_pos
  have hball_sub : Metric.ball (0 : ℂ) rNN ⊆ Metric.ball (0 : ℂ) r :=
    Metric.ball_subset_ball hr_lt.le
  have hcl_sub : Metric.closedBall (0 : ℂ) rNN ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hr_lt
  refine ⟨rNN, hrNN_pos, hr_lt.le.trans hr_le, w, hw_an.mono hball_sub, fun i ↦ ?_,
    hw_sol.eval_zero (Metric.mem_ball_self hr_pos), hw_sol.mono hball_sub⟩
  have hwi_cl : DifferentiableOn ℂ (fun z ↦ w z i) (Metric.closedBall (0 : ℂ) rNN) :=
    fun z hz ↦
      (differentiableWithinAt_pi.mp ((hw_an.differentiableOn z (hcl_sub hz)).mono hcl_sub)) i
  refine ⟨cauchyPowerSeries (fun z ↦ w z i) 0 rNN, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact hwi_cl.hasFPowerSeriesOnBall hrNN_pos

/-- Global differentiable specialization of
`PaperLib.ODE.exists_analyticOnNhd_matrixBriotBouquet` when `Function.uncurry F` is entire on
`ℂ × (Fin d → ℂ)`. -/
theorem exists_analyticOnNhd_matrixBriotBouquet_of_differentiable
    (d : ℕ) (M₀ P Q : Matrix (Fin d) (Fin d) ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i)
    (hdiag : Q * M₀ * P = Matrix.diagonal (fun i ↦ (μ i : ℂ)))
    (b : Fin d → ℂ) (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ))
    (hF : Differentiable ℂ (Function.uncurry F)) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : ℂ → (Fin d → ℂ),
      AnalyticOnNhd ℂ w (Metric.ball 0 r) ∧
      (∀ i : Fin d, ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
        HasFPowerSeriesOnBall (fun z ↦ w z i) p 0 (ENNReal.ofReal r)) ∧
      M₀ *ᵥ w 0 = b ∧
      IsMatrixBriotBouquetSolOn d M₀ b F w (Metric.ball 0 r) := by
  have hF_an : AnalyticOnNhd ℂ (Function.uncurry F)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (P *ᵥ fun i ↦ (Q *ᵥ b) i / (μ i : ℂ)) 1) :=
    (hF.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ).mono (Set.subset_univ _)
  obtain ⟨r, hr_pos, _, w, hw_an, hw_ps, hw_zero, hw_sol⟩ :=
    exists_analyticOnNhd_matrixBriotBouquet d M₀ P Q hPQ hQP μ hμ hdiag b F
      zero_lt_one zero_lt_one hF_an
  exact ⟨r, hr_pos, w, hw_an, hw_ps, hw_zero, hw_sol⟩

/-- Open-disk uniqueness for diagonalizable matrix Briot–Bouquet systems with positive real
eigenvalues `μ i > 0`. -/
theorem eqOn_ball_of_isMatrixBriotBouquetSolOn
    (d : ℕ) (M₀ P Q : Matrix (Fin d) (Fin d) ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i)
    (hdiag : Q * M₀ * P = Matrix.diagonal (fun i ↦ (μ i : ℂ)))
    (b : Fin d → ℂ) (F : ℂ → (Fin d → ℂ) → (Fin d → ℂ))
    {R₀ R₁ r : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ (Function.uncurry F)
      (Metric.ball (0 : ℂ) R₀ ×ˢ Metric.ball (P *ᵥ fun i ↦ (Q *ᵥ b) i / (μ i : ℂ)) R₁))
    {w₁ w₂ : ℂ → (Fin d → ℂ)}
    (hd₁ : DifferentiableOn ℂ w₁ (Metric.ball 0 r))
    (hd₂ : DifferentiableOn ℂ w₂ (Metric.ball 0 r))
    (hw₁ : IsMatrixBriotBouquetSolOn d M₀ b F w₁ (Metric.ball 0 r))
    (hw₂ : IsMatrixBriotBouquetSolOn d M₀ b F w₂ (Metric.ball 0 r)) :
    Set.EqOn w₁ w₂ (Metric.ball 0 r) := by
  let Q_clm : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := (Matrix.mulVecLin Q).toContinuousLinearMap
  obtain ⟨hR₁'_pos, hFTilde⟩ := analyticOnNhd_matrixTransform P Q μ b F hR₁ hF
  set bTilde : Fin d → ℂ := Q *ᵥ b
  let FTilde : ℂ → (Fin d → ℂ) → (Fin d → ℂ) := fun z v ↦ Q *ᵥ F z (P *ᵥ v)
  have hv_eq : Set.EqOn (fun z ↦ Q *ᵥ w₁ z) (fun z ↦ Q *ᵥ w₂ z) (Metric.ball 0 r) :=
    eqOn_ball_of_isDiagonalBriotBouquetSolOn d μ hμ bTilde FTilde hR₀ hR₁'_pos hr hFTilde
      (fun z hz ↦ Q_clm.differentiableAt.comp_differentiableWithinAt z (hd₁ z hz))
      (fun z hz ↦ Q_clm.differentiableAt.comp_differentiableWithinAt z (hd₂ z hz))
      ((isMatrixBriotBouquetSolOn_diagonalize hPQ hQP hdiag).mp hw₁)
      ((isMatrixBriotBouquetSolOn_diagonalize hPQ hQP hdiag).mp hw₂)
  intro z hz
  have hv_pt : Q *ᵥ w₁ z = Q *ᵥ w₂ z := hv_eq hz
  calc w₁ z
      = (P * Q) *ᵥ w₁ z := by rw [hPQ, Matrix.one_mulVec]
    _ = P *ᵥ (Q *ᵥ w₁ z) := by rw [Matrix.mulVec_mulVec]
    _ = P *ᵥ (Q *ᵥ w₂ z) := by rw [hv_pt]
    _ = (P * Q) *ᵥ w₂ z := by rw [Matrix.mulVec_mulVec]
    _ = w₂ z := by rw [hPQ, Matrix.one_mulVec]

end MainExistenceAndUniqueness

section IllustrativeExamples

-- Scalar Riccati Briot–Bouquet example: there exist `r > 0` and a holomorphic function
-- `w : ℂ → ℂ` on `Metric.ball 0 r` with a convergent power series at `0`, `w 0 = 1 / 3`, and
-- `z * deriv w z + 3 * w z = 1 + z * w z ^ 2` for all `z ∈ Metric.ball 0 r`.
example :
    ∃ r : ℝ, 0 < r ∧ ∃ w : ℂ → ℂ,
      AnalyticOnNhd ℂ w (Metric.ball 0 r) ∧
      (∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
        HasFPowerSeriesOnBall w p 0 (ENNReal.ofReal r)) ∧
      w 0 = (1 / 3 : ℂ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r,
        z * deriv w z + 3 * w z = 1 + z * w z ^ 2 := by
  let μ : Fin 1 → ℝ := fun _ ↦ 3
  let b : Fin 1 → ℂ := fun _ ↦ 1
  let F : ℂ → (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun _ wv idx ↦ wv idx ^ 2
  have hF : Differentiable ℂ (Function.uncurry F) := by
    rw [differentiable_pi]
    intro idx
    have hproj := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) idx).differentiable
    exact (hproj.comp
      (differentiable_snd : Differentiable ℂ (fun q : ℂ × (Fin 1 → ℂ) ↦ q.2))).pow 2
  obtain ⟨r, hr_pos, wVec, hwVec_an, hwVec_ps, hwVec_0, hwVec_sol⟩ :=
    exists_analyticOnNhd_diagonalBriotBouquet_of_differentiable 1 μ (fun _ ↦ by norm_num) b F hF
  refine ⟨r, hr_pos, fun z ↦ wVec z 0, ?_, hwVec_ps 0, ?_, ?_⟩
  · let hproj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
    exact fun z hz ↦ ((hproj.analyticAt (wVec z)).comp (hwVec_an z hz)).congr
      (Eventually.of_forall fun u ↦ ContinuousLinearMap.proj_apply (R := ℂ)
        (φ := fun _ : Fin 1 ↦ ℂ) 0 (wVec u))
  · simpa [μ, b] using congrFun hwVec_0 0
  · rw [isDiagonalBriotBouquetSolOn_of_isOpen_iff Metric.isOpen_ball] at hwVec_sol
    intro z hz
    obtain ⟨dw, hdw, heq⟩ := hwVec_sol z hz 0
    rw [hdw.deriv]
    simpa [μ, b, F] using heq

-- Coupled `2 × 2` non-autonomous matrix Briot–Bouquet example: for the symmetric non-diagonal
-- matrix `M₀ = Matrix.of ![ (![(2 : ℂ), -1]), (![-1, 2]) ]` with eigenvalues `1` and `3`, forcing
-- `b = ![3, 0]`, and coupled quadratic nonlinearity
-- `F(z, w) = ![z + w 0 * w 1, w 0 ^ 2 - w 1 ^ 2]`, there exist `r > 0` and a holomorphic solution
-- `w` on `Metric.ball 0 r` with convergent coordinate power series, `w 0 = ![2, 1]`, and
-- `IsMatrixBriotBouquetSolOn 2 M₀ b F w (Metric.ball 0 r)`.
example :
    ∃ r : ℝ, 0 < r ∧ ∃ w : ℂ → (Fin 2 → ℂ),
      AnalyticOnNhd ℂ w (Metric.ball 0 r) ∧
      (∀ i : Fin 2, ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
        HasFPowerSeriesOnBall (fun z ↦ w z i) p 0 (ENNReal.ofReal r)) ∧
      w 0 = ![2, 1] ∧
      IsMatrixBriotBouquetSolOn 2
        (Matrix.of ![ (![(2 : ℂ), -1]), (![-1, 2]) ])
        ![(3 : ℂ), 0]
        (fun z wv ↦ ![z + wv 0 * wv 1, wv 0 ^ 2 - wv 1 ^ 2])
        w (Metric.ball 0 r) := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![ (![2, -1]), (![-1, 2]) ]
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![ (![1, 1]), (![1, -1]) ]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![ (![1 / 2, 1 / 2]), (![1 / 2, -1 / 2]) ]
  let μ : Fin 2 → ℝ := ![1, 3]
  let b : Fin 2 → ℂ := ![3, 0]
  let F : ℂ → (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
    fun z wv ↦ ![z + wv 0 * wv 1, wv 0 ^ 2 - wv 1 ^ 2]
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply] <;> norm_num
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply] <;> norm_num
  have hμ : ∀ i : Fin 2, 0 < μ i := fun i ↦ by fin_cases i <;> norm_num [μ]
  have hdiag : Q * M₀ * P = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, P, Q, μ, Matrix.mul_apply] <;> norm_num
  have hF : Differentiable ℂ (Function.uncurry F) := by
    rw [differentiable_pi]
    intro i
    have hfst : Differentiable ℂ (fun q : ℂ × (Fin 2 → ℂ) ↦ q.1) := differentiable_fst
    have hsnd : Differentiable ℂ (fun q : ℂ × (Fin 2 → ℂ) ↦ q.2) := differentiable_snd
    have hp₀ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).differentiable).comp hsnd
    have hp₁ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).differentiable).comp hsnd
    fin_cases i
    · change Differentiable ℂ (fun q : ℂ × (Fin 2 → ℂ) ↦ q.1 + q.2 0 * q.2 1)
      exact hfst.add (hp₀.mul hp₁)
    · change Differentiable ℂ (fun q : ℂ × (Fin 2 → ℂ) ↦ q.2 0 ^ 2 - q.2 1 ^ 2)
      exact (hp₀.pow 2).sub (hp₁.pow 2)
  obtain ⟨r, hr_pos, w, hw_an, hw_ps, hw_0, hw_sol⟩ :=
    exists_analyticOnNhd_matrixBriotBouquet_of_differentiable 2 M₀ P Q hPQ hQP μ hμ hdiag b F hF
  refine ⟨r, hr_pos, w, hw_an, hw_ps, ?_, hw_sol⟩
  ext i
  have h0 := congrFun hw_0 0; have h1 := congrFun hw_0 1
  simp only [M₀, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h0 h1
  fin_cases i
  · change w 0 0 = 2; linear_combination (2 * h0 + h1) / 3
  · change w 0 1 = 1; linear_combination (h0 + 2 * h1) / 3

end IllustrativeExamples

end PaperLib.ODE
