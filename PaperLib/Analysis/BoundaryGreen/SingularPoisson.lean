module

public import PaperLib.Analysis.BoundaryGreen.WeightedGreenBounds
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.BoundaryGreen.CollarBarrier
import PaperLib.Analysis.BoundaryGreen.DirichletGreenComparison
import PaperLib.Analysis.BoundaryGreen.DirichletGreenGradient
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Singular Dirichlet Poisson Solvability, Weight Sandwich, and Weighted $L^1 \to W_0^{1,p}$ Bounds

Establishes the two-sided Dirichlet Green potential weight-profile sandwich on bounded $C^2$
domains $\Omega \subset \mathbb{R}^N$ ($N \ge 1$) for all $\tau \in (0, 2)$:
$$
c_\tau^{-1} \varrho_\tau(x) \le \mathcal{G}_\Omega[\rho^{\tau - 2}](x) \le c_\tau \varrho_\tau(x),
\qquad x \in \Omega,
$$
covering the subcritical regime $0 < \tau < 1$, the critical logarithmic exponent $\tau = 1$,
and the supercritical regime $1 < \tau < 2$
(`TauCeti.PDE.IsC2Domain.exists_dirichletGreenOp_rpow_bounds`).

## Main declarations

* `TauCeti.PDE.IsC2Domain.exists_dirichletGreenOp_rpow_bounds`: two-sided boundary-distance weight
  sandwich for $\mathcal{G}_\Omega[\rho^{\tau - 2}]$ across all $\tau \in (0, 2)$.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti.PDE

open PaperLib.PDE

private lemma nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-! ### 1. Radial Cubic Bump and Sublinear Lower Bound (`0 < τ < 1`) -/

section RadialBump

private def cubicBump1D (t : ℝ) : ℝ :=
  if t < 1 then (1 - t) ^ 3 else 0

private lemma cubicBump1D_of_lt {t : ℝ} (ht : t < 1) : cubicBump1D t = (1 - t) ^ 3 := by
  simp [cubicBump1D, ht]

private lemma cubicBump1D_of_ge {t : ℝ} (ht : 1 ≤ t) : cubicBump1D t = 0 := by
  simp [cubicBump1D, not_lt.mpr ht]

private lemma hasDerivAt_cubicBump1D (t : ℝ) :
    HasDerivAt cubicBump1D (if t < 1 then -3 * (1 - t) ^ 2 else 0) t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (-3 * (1 - t) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact ((hasDerivAt_pow 3 (1 - t)).comp t h1).congr_deriv (by ring)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
    exact cubicBump1D_of_lt hs
  · simp only [lt_self_iff_false, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h_ev : (fun h : ℝ ↦ h⁻¹ • (cubicBump1D (1 + h) - cubicBump1D 1)) =ᶠ[𝓝[≠] 0]
        fun h : ℝ ↦ if h < 0 then -h ^ 2 else 0 := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := mem_compl_singleton_iff.mp hh
      rw [smul_eq_mul, cubicBump1D_of_ge le_rfl, sub_zero]
      split_ifs with hneg
      · rw [cubicBump1D_of_lt (by linarith)]
        have heq : 1 - (1 + h) = -h := by ring
        rw [heq]; field_simp [hh0]
      · rw [cubicBump1D_of_ge (by linarith), mul_zero]
    rw [tendsto_congr' h_ev]
    have hcont : Continuous (fun h : ℝ ↦ if h < 0 then -h ^ 2 else 0) := by
      refine Continuous.if (fun a ha ↦ ?_) (continuous_neg.comp (continuous_pow 2)) continuous_const
      rw [show {x : ℝ | x < 0} = Set.Iio 0 from rfl, frontier_Iio, mem_singleton_iff] at ha
      subst ha; norm_num
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
    exact cubicBump1D_of_ge (mem_Ioi.mp hs).le

private lemma contDiff_cubicBump1D : ContDiff ℝ 2 cubicBump1D := by
  have h12 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h12, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_cubicBump1D t).differentiableAt, ?_, ?_⟩
  · simp
  · have hder : deriv cubicBump1D = fun t : ℝ ↦ if t < 1 then -3 * (1 - t) ^ 2 else 0 :=
      funext fun t ↦ (hasDerivAt_cubicBump1D t).deriv
    rw [hder, Nat.cast_one, contDiff_one_iff_deriv]
    have hd2 : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ if s < 1 then -3 * (1 - s) ^ 2 else 0)
          (if t < 1 then 6 * (1 - t) else 0) t := by
      intro t
      rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · simp only [hlt, ↓reduceIte]
        have hd : HasDerivAt (fun s : ℝ ↦ -3 * (1 - s) ^ 2) (6 * (1 - t)) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
            ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
          exact (((hasDerivAt_pow 2 (1 - t)).comp t h1).const_mul (-3 : ℝ)).congr_deriv (by ring)
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        simp [mem_Iio.mp hs]
      · simp only [lt_self_iff_false, ↓reduceIte]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have h_ev : (fun h : ℝ ↦
            h⁻¹ • ((if 1 + h < 1 then -3 * (1 - (1 + h)) ^ 2 else 0) -
              (if (1 : ℝ) < 1 then -3 * (1 - (1 : ℝ)) ^ 2 else 0))) =ᶠ[𝓝[≠] 0]
            fun h : ℝ ↦ if h < 0 then -3 * h else 0 := by
          filter_upwards [self_mem_nhdsWithin] with h hh
          have hh0 : h ≠ 0 := mem_compl_singleton_iff.mp hh
          rw [smul_eq_mul]
          simp only [lt_self_iff_false, ↓reduceIte, sub_zero]
          by_cases hneg : h < 0
          · have hlt' : 1 + h < 1 := by linarith
            simp only [hlt', hneg, ↓reduceIte]
            have heq : 1 - (1 + h) = -h := by ring
            rw [heq]; field_simp [hh0]
          · have hge' : ¬ (1 + h < 1) := by linarith
            simp [hge', hneg]
        rw [tendsto_congr' h_ev]
        have hcont : Continuous (fun h : ℝ ↦ if h < 0 then -3 * h else 0) := by
          refine Continuous.if (fun a ha ↦ ?_) (continuous_const.mul continuous_id) continuous_const
          rw [show {x : ℝ | x < 0} = Set.Iio 0 from rfl, frontier_Iio, mem_singleton_iff] at ha
          subst ha; norm_num
        simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · simp only [not_lt.mpr hgt.le, ↓reduceIte]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        simp [not_lt.mpr (mem_Ioi.mp hs).le]
    refine ⟨fun t ↦ (hd2 t).differentiableAt, ?_⟩
    have hder2 : deriv (fun s : ℝ ↦ if s < 1 then -3 * (1 - s) ^ 2 else 0) =
        fun t : ℝ ↦ if t < 1 then 6 * (1 - t) else 0 :=
      funext fun t ↦ (hd2 t).deriv
    rw [hder2]
    refine Continuous.if (fun a ha ↦ ?_)
      (continuous_const.mul (continuous_const.sub continuous_id)) continuous_const
    rw [show {x : ℝ | x < 1} = Set.Iio 1 from rfl, frontier_Iio, mem_singleton_iff] at ha
    subst ha; norm_num

private def radialCubicBump {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  cubicBump1D (‖y - x‖ ^ 2 / r ^ 2)

private lemma contDiff_radialCubicBump {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ContDiff ℝ 2 (radialCubicBump x r) := by
  have hsq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y - x‖ ^ 2 / r ^ 2) := by
    have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y - x‖ ^ 2) :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).of_le le_top
    exact h1.div_const (r ^ 2)
  exact contDiff_cubicBump1D.comp hsq

private lemma radialCubicBump_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) {r : ℝ} (_hr : 0 < r) :
    radialCubicBump x r x = 1 := by
  simp [radialCubicBump, cubicBump1D_of_lt zero_lt_one]

private lemma radialCubicBump_eq_zero_of_le {N : ℕ} {x y : EuclideanSpace ℝ (Fin N)}
    {r : ℝ} (hr : 0 < r) (hy : r ≤ dist y x) :
    radialCubicBump x r y = 0 := by
  rw [radialCubicBump, cubicBump1D_of_ge]
  rw [one_le_div (sq_pos_of_pos hr), ← dist_eq_norm]
  exact sq_le_sq.mpr (by rw [abs_of_pos hr, abs_of_nonneg dist_nonneg]; exact hy)

private lemma laplacian_radialCubicBump_eq_zero_of_le {N : ℕ}
    {x y : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r) (hy : r ≤ dist y x) :
    Δ (radialCubicBump x r) y = 0 := by
  have h_gt : ∀ z ∈ {w : EuclideanSpace ℝ (Fin N) | r < dist w x},
      Δ (radialCubicBump x r) z = 0 := by
    intro z hz
    have hev : radialCubicBump x r =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {w : EuclideanSpace ℝ (Fin N) | r < dist w x} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact radialCubicBump_eq_zero_of_le hr (mem_Ioi.mp hw).le
    rw [(laplacian_congr_nhds hev).self_of_nhds]
    exact congrFun (laplacian_const (c := (0 : ℝ))) z
  rcases eq_or_lt_of_le hy with heq | hgt
  · have hy_cl : y ∈ closure {w : EuclideanSpace ℝ (Fin N) | r < dist w x} := by
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ y + ((1 / ((n : ℝ) + 1)) • (y - x)), fun n ↦ ?_, ?_⟩
      · change r < dist (y + ((1 / ((n : ℝ) + 1)) • (y - x))) x
        have hvec : y + ((1 / ((n : ℝ) + 1)) • (y - x)) - x =
            (1 + 1 / ((n : ℝ) + 1)) • (y - x) := by
          rw [add_sub_right_comm, add_smul, one_smul]
        have hpos1 : 0 < 1 + 1 / ((n : ℝ) + 1) := by positivity
        rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos1, ← dist_eq_norm,
          ← heq]
        have hgt1 : 1 < 1 + 1 / ((n : ℝ) + 1) := by
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        nlinarith
      · have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add (hlim.smul_const (y - x))
    exact closure_minimal (fun z hz ↦ h_gt z hz)
      (isClosed_eq (contDiff_radialCubicBump x r).continuous_laplacian continuous_const) hy_cl
  · exact h_gt y hgt

private lemma neg_laplacian_radialCubicBump_le {N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) (y : EuclideanSpace ℝ (Fin N)) :
    -Δ (radialCubicBump x r) y ≤ 6 * (N : ℝ) / r ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  have h_ball : ∀ z ∈ Metric.ball x r,
      -Δ (radialCubicBump x r) z ≤ 6 * (N : ℝ) / r ^ 2 := by
    intro z hz
    have hev : radialCubicBump x r =ᶠ[𝓝 z]
        fun w ↦ (1 - ‖w - x‖ ^ 2 / r ^ 2) ^ 3 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      have hwr : ‖w - x‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have hw1 : ‖w - x‖ ^ 2 / r ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos hr)]
        exact sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]; exact hwr)
      exact cubicBump1D_of_lt hw1
    rw [(laplacian_congr_nhds hev).self_of_nhds]
    let q : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ 1 - ‖w - x‖ ^ 2 / r ^ 2
    have hq_cd : ContDiffAt ℝ 2 q z := by
      have h1 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - x‖ ^ 2) :=
        ((contDiff_id.sub contDiff_const).norm_sq ℝ).of_le le_top
      exact (contDiff_const.sub (h1.div_const (r ^ 2))).contDiffAt
    have hcomp : (fun w ↦ (1 - ‖w - x‖ ^ 2 / r ^ 2) ^ 3) = (fun t : ℝ ↦ t ^ 3) ∘ q := rfl
    have hd1 : deriv (fun t : ℝ ↦ t ^ 3) (q z) = 3 * q z ^ 2 := by simp
    have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ 3)) (q z) = 6 * q z := by
      have hev' : deriv (fun t : ℝ ↦ t ^ 3) = fun t : ℝ ↦ 3 * t ^ 2 := by ext t; simp
      rw [hev']; simp; ring
    have hlap_comp : Δ ((fun t : ℝ ↦ t ^ 3) ∘ q) z =
        (6 * q z) * ‖∇ q z‖ ^ 2 + (3 * q z ^ 2) * Δ q z := by
      have h1' := ((contDiffAt_id (x := q z)).pow 3).laplacian_comp hq_cd
      change Δ ((fun t : ℝ ↦ t ^ 3) ∘ q) z =
        deriv (deriv (fun t : ℝ ↦ t ^ 3)) (q z) * ‖∇ q z‖ ^ 2 +
          deriv (fun t : ℝ ↦ t ^ 3) (q z) * Δ q z at h1'
      rw [h1', hd1, hd2]
    have hq_grad_lap : ∇ q z = (-(2 / r ^ 2)) • (z - x) ∧ Δ q z = -2 * (N : ℝ) / r ^ 2 := by
      have hcd_nsq : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - x‖ ^ 2) z :=
        (((contDiff_id.sub contDiff_const).norm_sq ℝ).of_le le_top).contDiffAt
      have hq_grad : ∇ q z = (-(2 / r ^ 2)) • (z - x) := by
        have hq_eq : q = (fun _ ↦ (1 : ℝ)) + ((-(1 / r ^ 2) : ℝ) • fun w ↦ ‖w - x‖ ^ 2) := by
          ext w; dsimp [q]; simp; ring
        have hdiff2 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - x‖ ^ 2) z :=
          hcd_nsq.differentiableAt (by norm_num)
        have hgrad1 : ∇ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) z = 0 := by
          rw [gradient, fderiv_const_apply, map_zero]
        rw [hq_eq, TauCeti.gradient_add (differentiableAt_const (1 : ℝ)) (hdiff2.const_smul _),
          hgrad1, zero_add, TauCeti.gradient_const_smul, conj_trivial,
          TauCeti.gradient_norm_sq_sub, smul_smul]
        congr 1; ring
      have hq_lap : Δ q z = -2 * (N : ℝ) / r ^ 2 := by
        have hdiv : Δ (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v - x‖ ^ 2) z = 2 * (N : ℝ) := by
          have hshift : (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v - x‖ ^ 2) =
              fun v ↦ ‖v + (-x)‖ ^ 2 := by ext v; simp [sub_eq_add_neg]
          have htr := congrFun (TauCeti.laplacian_comp_add_right
            (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) (-x)) z
          rw [hshift, htr, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
        let c : ℝ := -(1 / r ^ 2)
        have hcd2 : ContDiffAt ℝ 2 (c • fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - x‖ ^ 2) z :=
          hcd_nsq.const_smul c
        have hq_eq : q = (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) +
            (c • fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - x‖ ^ 2) := by
          ext w; dsimp [q, c]; simp; ring
        have hcd1 : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) z :=
          contDiffAt_const
        have hadd := hcd1.laplacian_add hcd2
        have hsm := laplacian_smul c hcd_nsq
        rw [hq_eq]
        change Δ ((fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) +
          (c • fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - x‖ ^ 2)) z = -2 * (N : ℝ) / r ^ 2
        rw [hadd, congrFun (laplacian_const (c := (1 : ℝ))) z, Pi.zero_apply, zero_add]
        change Δ (c • fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - x‖ ^ 2) z = -2 * (N : ℝ) / r ^ 2
        rw [hsm, smul_eq_mul, hdiv]
        dsimp [c]; ring
      exact ⟨hq_grad, hq_lap⟩
    rw [hcomp, hlap_comp, hq_grad_lap.1, hq_grad_lap.2, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : 0 < 2 / r ^ 2)]
    have hqz_nn : 0 ≤ q z := by
      have hdz : ‖z - x‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have hdiv_lt : ‖z - x‖ ^ 2 / r ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos hr)]
        exact sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]; exact hdz)
      dsimp [q]; linarith
    have hqz_le1 : q z ≤ 1 := by
      dsimp [q]; linarith [div_nonneg (sq_nonneg ‖z - x‖) (sq_nonneg r)]
    have h_grad_term_nn : 0 ≤ (6 * q z) * ((2 / r ^ 2) * ‖z - x‖) ^ 2 := by positivity
    have h_sq_le1 : q z ^ 2 ≤ 1 := by nlinarith
    have h_lap_term : -(3 * q z ^ 2 * (-2 * (N : ℝ) / r ^ 2)) ≤ 6 * (N : ℝ) / r ^ 2 := by
      have heq : -(3 * q z ^ 2 * (-2 * (N : ℝ) / r ^ 2)) = q z ^ 2 * (6 * (N : ℝ) / r ^ 2) := by
        ring
      rw [heq]; exact mul_le_of_le_one_left (by positivity) h_sq_le1
    linarith
  rcases lt_or_ge (dist y x) r with hlt | hge
  · exact h_ball y (Metric.mem_ball.mpr hlt)
  · rw [laplacian_radialCubicBump_eq_zero_of_le hr hge, neg_zero]
    positivity

private lemma exists_dirichletGreenOp_rpow_lower_bound_of_lt_one {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ C_lo > 0, ∀ x ∈ Ω,
      C_lo * Metric.boundaryDist Ω x ^ τ ≤
        dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)) x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let C_lo : ℝ := ((3 : ℝ) ^ (τ - 2) / (6 * (N : ℝ))) * ((1 / 2 : ℝ) ^ τ)
  refine ⟨C_lo, by positivity, fun x hx ↦ ?_⟩
  have hd_pos : 0 < Metric.boundaryDist Ω x :=
    Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hx
  let r : ℝ := Metric.boundaryDist Ω x / 2
  have hr_pos : 0 < r := half_pos hd_pos
  have hball_sub : Metric.closedBall x r ⊆ Ω := by
    intro y hy
    by_contra hyΩ
    have hle : Metric.boundaryDist Ω x ≤ dist x y := Metric.boundaryDist_le_dist_of_notMem hyΩ
    rw [dist_comm] at hle
    have hyr : dist y x ≤ r := Metric.mem_closedBall.mp hy
    dsimp [r] at hyr; linarith
  let c_scale : ℝ := ((3 : ℝ) ^ (τ - 2) / (6 * (N : ℝ))) * (r ^ τ)
  have hc_pos : 0 < c_scale := by positivity
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ c_scale * radialCubicBump x r y
  have hψ_cd : ContDiff ℝ 2 ψ := contDiff_const.mul (contDiff_radialCubicBump x r)
  have hψ_fr : ∀ z ∈ frontier Ω, ψ z ≤ 0 := by
    intro z hz
    have hge : r ≤ dist z x := by
      by_contra hlt
      have hz_not : z ∉ Ω := (hΩ.isOpen.frontier_eq ▸ hz).2
      exact hz_not (hball_sub (Metric.mem_closedBall.mpr (not_le.mp hlt).le))
    simp [ψ, radialCubicBump_eq_zero_of_le hr_pos hge]
  have hψ_sub : ∀ y ∈ Ω, -Δ ψ y ≤ Metric.boundaryDist Ω y ^ (τ - 2) := by
    intro y hy
    have hψ_eq : ψ = (fun _ ↦ (0 : ℝ)) + (fun w ↦ c_scale • radialCubicBump x r w) := by
      ext w; simp [ψ]
    have hlap_eq : -Δ ψ y = c_scale * (-Δ (radialCubicBump x r) y) := by
      have hcd0 : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) y := contDiffAt_const
      have hcd_s := (contDiff_radialCubicBump x r).contDiffAt (x := y)
      rw [hψ_eq, hcd0.laplacian_add (hcd_s.const_smul c_scale),
        congrFun (laplacian_const (c := (0 : ℝ))) y, Pi.zero_apply, zero_add]
      have hs1 := laplacian_smul c_scale hcd_s
      change Δ (fun w ↦ c_scale • radialCubicBump x r w) y = _ at hs1
      rw [hs1, smul_eq_mul]; ring
    rw [hlap_eq]
    rcases lt_or_ge (dist y x) r with hyr | hyr
    · have hdy_pos : 0 < Metric.boundaryDist Ω y :=
        Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hy
      have hdy_le : Metric.boundaryDist Ω y ≤ 3 * r := by
        have hlip : Metric.boundaryDist Ω y - Metric.boundaryDist Ω x ≤ dist y x :=
          (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω y x)).2
        dsimp [r] at *; linarith
      have hrpow_ge : (3 * r) ^ (τ - 2) ≤ Metric.boundaryDist Ω y ^ (τ - 2) :=
        Real.rpow_le_rpow_of_nonpos hdy_pos hdy_le (by linarith)
      calc c_scale * (-Δ (radialCubicBump x r) y)
          ≤ c_scale * (6 * (N : ℝ) / r ^ 2) :=
            mul_le_mul_of_nonneg_left (neg_laplacian_radialCubicBump_le hN x hr_pos y) hc_pos.le
        _ = (3 * r) ^ (τ - 2) := by
            rw [Real.mul_rpow (by norm_num) hr_pos.le]
            dsimp [c_scale]
            have hr_exp : r ^ τ * (1 / r ^ 2) = r ^ (τ - 2) := by
              rw [Real.rpow_sub hr_pos, Real.rpow_two]; ring
            calc ((3 : ℝ) ^ (τ - 2) / (6 * (N : ℝ))) * r ^ τ * (6 * (N : ℝ) / r ^ 2)
                = (3 : ℝ) ^ (τ - 2) * (r ^ τ * (1 / r ^ 2)) := by
                  field_simp [hN_pos.ne', hr_pos.ne']
              _ = (3 : ℝ) ^ (τ - 2) * r ^ (τ - 2) := by rw [hr_exp]
        _ ≤ Metric.boundaryDist Ω y ^ (τ - 2) := hrpow_ge
    · rw [laplacian_radialCubicBump_eq_zero_of_le hr_pos hyr, neg_zero, mul_zero]
      exact Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _
  have hcomp := le_dirichletGreenOp_of_sub_laplacian hΩ hψ_cd.continuous.continuousOn
    hψ_cd.contDiffOn hψ_fr (fun z hz ↦ integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow
      hΩ hτ0 (by linarith) hz) hψ_sub x (subset_closure hx)
  have hψ_at_x : ψ x = C_lo * Metric.boundaryDist Ω x ^ τ := by
    dsimp [ψ, c_scale, C_lo, r]
    rw [radialCubicBump_self x hr_pos, mul_one,
      Real.div_rpow hd_pos.le (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv (Metric.boundaryDist Ω x ^ τ) (2 ^ τ),
      div_eq_mul_inv (1 : ℝ) (2 : ℝ), one_mul, ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2) τ]
    ring
  linarith

end RadialBump

/-! ### 2. Critical Logarithmic Sandwich (`τ = 1`) and Full Weight Sandwich (`τ ∈ (0, 2)`) -/

section CriticalSandwich

private lemma mul_log_one_div_le_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 4) :
    a * Real.log (1 / a) ≤ b * Real.log (1 / b) := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t * Real.log (1 / t)) (Set.Ioc 0 (1 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 4)) ?_ ?_ ?_
    · refine continuousOn_id.mul ?_
      intro t ht
      exact ((Real.continuousAt_log (one_div_ne_zero ht.1.ne')).comp
        (continuousAt_const.div continuousAt_id ht.1.ne')).continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      exact (differentiableAt_id.fun_mul
        ((Real.differentiableAt_log (one_div_ne_zero ht.1.ne')).comp t
          ((differentiableAt_const (1 : ℝ)).fun_div differentiableAt_id
            ht.1.ne'))).differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_id' t) ht.1.ne').congr_deriv
          (by simp only [one_mul, zero_mul, zero_sub, neg_div])
      have hd2 := (hasDerivAt_id' t).fun_mul
        ((Real.hasDerivAt_log (one_div_ne_zero ht.1.ne')).comp t hd1)
      have hder : deriv (fun s : ℝ ↦ s * Real.log (1 / s)) t = Real.log (1 / t) - 1 :=
        hd2.deriv.trans (by simp only [Function.comp_def]; field_simp [ht.1.ne']; ring)
      rw [hder]
      have h4 : (4 : ℝ) ≤ 1 / t := (le_div_iff₀ ht.1).mpr (by linarith [ht.2])
      have hexp : Real.exp 1 ≤ 1 / t := by linarith [Real.exp_one_lt_d9]
      linarith [Real.log_le_log (Real.exp_pos 1) hexp, Real.log_exp 1]
  exact hmono ⟨ha, hab.trans hb⟩ ⟨ha.trans_le hab, hb⟩ hab

private lemma exists_dirichletGreenOp_inv_bounds {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ c₁ : ℝ, 1 < c₁ ∧
      ∀ x ∈ Ω,
        (1 / c₁) * powerWeightProfile N Ω 1 x ≤
          dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ ((1 : ℝ) - 2)) x ∧
        dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ ((1 : ℝ) - 2)) x ≤
          c₁ * powerWeightProfile N Ω 1 x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  let D : ℝ := Metric.diam Ω + 1
  have hD_pos : 0 < D := by linarith [Metric.diam_nonneg (s := Ω)]
  have hdist_le_D : ∀ x ∈ Ω, Metric.boundaryDist Ω x ≤ D := fun x hx ↦
    (Metric.boundaryDist_le_diam_of_isBounded hΩ.isBounded hx).trans (by dsimp [D]; linarith)
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Metric.boundaryDist Ω y ^ ((1 : ℝ) - 2)
  let f_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k y ↦ min (f y) ((k : ℝ) + 1)
  have hf_k_sol : ∀ k : ℕ, ∃ u_k : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 u_k Ω ∧ ContinuousOn u_k (closure Ω) ∧
      (∀ z ∈ frontier Ω, u_k z = 0) ∧ (∀ x ∈ Ω, -Δ u_k x = f_k k x) ∧
      ∀ x ∈ closure Ω, u_k x = dirichletGreenOp N Ω (f_k k) x := by
    intro k
    have hfb : Bornology.IsBounded ((f_k k) '' Ω) := by
      refine isBounded_Icc (0 : ℝ) ((k : ℝ) + 1) |>.subset ?_
      rintro _ ⟨y, _, rfl⟩
      refine ⟨le_min (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _) (by positivity),
        min_le_right _ _⟩
    have hfH : ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) (f_k k) T := by
      intro x hx
      obtain ⟨T, hT, K, hK⟩ :=
        locallyHolder_boundaryDist_rpow hΩ.isOpen hΩ.compl_nonempty ((1 : ℝ) - 2) x hx
      exact ⟨T, hT, K, holderOnWith_min_const hK ((k : ℝ) + 1)⟩
    exact exists_classical_poisson_of_bounded_holder hΩ (α := 1 / 2) (by norm_num) (by norm_num)
      hfb hfH
  choose u_k hu_k_cd hu_k_cont hu_k_fr hu_k_lap hu_k_rep using hf_k_sol
  have hu_k_tendsto : ∀ x ∈ Ω,
      Tendsto (fun k : ℕ ↦ u_k k x) atTop (𝓝 (dirichletGreenOp N Ω f x)) := by
    intro x hx
    have hint_lim :=
      integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ zero_lt_one one_lt_two hx
    have h_eq : (fun k : ℕ ↦ u_k k x) =
        fun k : ℕ ↦ ∫ y in Ω, boundaryGreenKernel N Ω x y * f_k k y :=
      funext fun k ↦ by rw [hu_k_rep k x (subset_closure hx), dirichletGreenOp_apply]
    rw [h_eq, dirichletGreenOp_apply]
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ ((1 : ℝ) - 2))
      ?_ hint_lim ?_ ?_
    · intro k
      exact ((integrableOn_boundaryGreenKernel_one hΩ hx).aestronglyMeasurable).mul
        ((((Metric.continuous_boundaryDist Ω).measurable.pow_const _).min
          measurable_const).aestronglyMeasurable)
    · intro k
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
      have hf_nn : 0 ≤ f_k k y :=
        le_min (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω y) _) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) hf_nn)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (boundaryGreenKernel_nonneg hΩ x y)
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
      have h_min_tendsto : Tendsto (fun k : ℕ ↦ f_k k y) atTop (𝓝 (f y)) := by
        rw [Metric.tendsto_atTop']
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge (f y)
        refine ⟨N₀, fun k hk ↦ ?_⟩
        have hle : f y ≤ (k : ℝ) + 1 := hN₀.trans (by
          exact_mod_cast (Nat.le_add_right N₀ 1).trans (Nat.add_le_add_right hk.le 1))
        dsimp [f_k]; rw [min_eq_left hle, dist_self]; exact hε
      exact tendsto_const_nhds.mul h_min_tendsto
  obtain ⟨c_lo1, _, hc_lo1_pos, _, h_one_bd⟩ :=
    IsC2Domain.exists_dirichletGreenOp_one_linear_bounds hΩ
  let c_f0 : ℝ := min (D ^ ((1 : ℝ) - 2)) 1
  have hc_f0_pos : 0 < c_f0 := lt_min (Real.rpow_pos_of_pos hD_pos _) zero_lt_one
  have huk_ge_rho : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin N)), x ∈ Ω →
      (c_f0 * c_lo1) * Metric.boundaryDist Ω x ≤ u_k k x := by
    intro k x hx
    have h_fk_ge : ∀ y ∈ Ω, c_f0 ≤ f_k k y := fun y hy ↦
      le_min ((Real.rpow_le_rpow_of_nonpos
        (Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hy)
        (hdist_le_D y hy) (by norm_num)).trans' (min_le_left _ _))
        ((min_le_right _ _).trans (by exact_mod_cast (Nat.le_add_left 1 k)))
    have hint_fk : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * f_k k y) Ω volume :=
      integrableOn_boundaryGreenKernel_mul_min_rpow hΩ zero_lt_one one_lt_two hx (by positivity)
    rw [hu_k_rep k x (subset_closure hx)]
    have h1 : c_f0 * dirichletGreenOp N Ω (fun _ ↦ 1) x ≤ dirichletGreenOp N Ω (f_k k) x := by
      rw [← dirichletGreenOp_const_mul]
      exact dirichletGreenOp_mono_of_nonneg hΩ
        (IntegrableOn.congr_fun ((integrableOn_boundaryGreenKernel_one hΩ hx).const_mul c_f0)
          (fun y _ ↦ by ring) hΩ.isOpen.measurableSet)
        hint_fk fun y hy ↦ by simpa [mul_comm] using h_fk_ge y hy
    calc (c_f0 * c_lo1) * Metric.boundaryDist Ω x
        = c_f0 * (c_lo1 * Metric.boundaryDist Ω x) := by ring
      _ ≤ c_f0 * dirichletGreenOp N Ω (fun _ ↦ 1) x :=
          mul_le_mul_of_nonneg_left (h_one_bd x hx).1 hc_f0_pos.le
      _ ≤ dirichletGreenOp N Ω (f_k k) x := h1
  obtain ⟨δ₀, W, ρ_tilde, c₁, c₂, _, c₄, M₀, δ₁, α₁, _, hδ₀, hW, _, hclW, hρ_cd, hρ_fr,
    hc₁, hc₁₂, _, _, _, hstrip, hδ₁_mem, hα₁_pos, _, hlog_bar⟩ :=
    IsC2Domain.exists_collar_log_barrier hΩ
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let M_c : ℝ := max (max c₂ (1 / c₁)) 1
  have hMc_ge1 : 1 ≤ M_c := le_max_right _ _
  have hMc_pos : 0 < M_c := zero_lt_one.trans_le hMc_ge1
  have hc2_le_Mc : c₂ ≤ M_c := (le_max_left c₂ (1 / c₁)).trans (le_max_left _ _)
  have hinv_c1_le_Mc : 1 / c₁ ≤ M_c := (le_max_right c₂ (1 / c₁)).trans (le_max_left _ _)
  let δ_bar : ℝ := min δ₁ (1 / (8 * M_c + 8))
  have hδbar_pos : 0 < δ_bar := lt_min hδ₁_mem.1 (by positivity)
  have hδbar_le_δ1 : δ_bar ≤ δ₁ := min_le_left _ _
  have hδbar_le_δ0 : δ_bar ≤ δ₀ := hδbar_le_δ1.trans hδ₁_mem.2
  have hhalf_le_δ1 : δ_bar / 2 ≤ δ₁ := (half_lt_self hδbar_pos).le.trans hδbar_le_δ1
  have hhalf_le_δ0 : δ_bar / 2 ≤ δ₀ := (half_lt_self hδbar_pos).le.trans hδbar_le_δ0
  have hS_sub_W : closure (Metric.boundaryStrip Ω (δ_bar / 2)) ⊆ W :=
    (closure_mono (Metric.boundaryStrip_mono_right Ω hhalf_le_δ0)).trans hclW
  have hMc_dbar_le : M_c * δ_bar ≤ 1 / 8 := by
    have h1 : δ_bar ≤ 1 / (8 * M_c + 8) := min_le_right _ _
    calc M_c * δ_bar ≤ M_c * (1 / (8 * M_c + 8)) := mul_le_mul_of_nonneg_left h1 hMc_pos.le
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]; linarith
  have hc2_dbar_le : c₂ * δ_bar ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right hc2_le_Mc hδbar_pos.le).trans hMc_dbar_le
  have hdbar_le_one : δ_bar ≤ 1 :=
    (min_le_right _ _).trans (by rw [div_le_one (by positivity)]; linarith)
  obtain ⟨M_int, hM_int_pos, hM_int_bd⟩ :=
    IsC2Domain.exists_dirichletGreenOp_rpow_upper_bound_away_from_frontier hΩ
      zero_lt_one one_lt_two (half_pos hδbar_pos)
  -- Upper bound for `τ = 1`
  obtain ⟨C_hi, hC_hi_pos, h_hi_all⟩ : ∃ C_hi > 0, ∀ x ∈ Ω,
      dirichletGreenOp N Ω f x ≤ C_hi * powerWeightProfile N Ω 1 x := by
    let b_log : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ρ_tilde y * Real.log (1 / ρ_tilde y)
    let m_b : ℝ := (c₁ * (δ_bar / 2)) * Real.log (1 / (c₂ * (δ_bar / 2)))
    have hm_b_pos : 0 < m_b :=
      mul_pos (by positivity) (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith)))
    let C_sup : ℝ := max (1 / α₁) (M_int / m_b)
    have hC_sup_pos : 0 < C_sup := lt_of_lt_of_le (one_div_pos.mpr hα₁_pos) (le_max_left _ _)
    have hb_cont : ContinuousOn b_log (closure (Metric.boundaryStrip Ω (δ_bar / 2))) := by
      intro y hy
      by_cases hyΩ : y ∈ Ω
      · have hdist_le : Metric.boundaryDist Ω y ≤ δ_bar / 2 :=
          closure_minimal (fun z hz ↦ (Metric.mem_boundaryStrip_iff.mp hz).2.le)
            (isClosed_le (Metric.continuous_boundaryDist Ω) continuous_const) hy
        have hy₁ : y ∈ Metric.boundaryStrip Ω δ₁ :=
          Metric.mem_boundaryStrip_iff.mpr ⟨hyΩ, hdist_le.trans_lt
            ((half_lt_self hδbar_pos).trans_le hδbar_le_δ1)⟩
        exact ((hlog_bar y hy₁).2.1.continuousAt).continuousWithinAt
      · have hy_fr' : y ∈ frontier Ω :=
          hΩ.isOpen.frontier_eq ▸ ⟨closure_mono (Metric.boundaryStrip_subset Ω _) hy, hyΩ⟩
        rw [ContinuousWithinAt, show b_log y = 0 by simp [b_log, hρ_fr y hy_fr']]
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hρ_cont_y : ContinuousAt ρ_tilde y :=
          hρ_cd.continuousOn.continuousAt (hW.mem_nhds (hS_sub_W hy))
        obtain ⟨η, hη, hη_bd⟩ := Metric.continuousAt_iff.mp hρ_cont_y ((ε / 2) ^ 2) (by positivity)
        refine ⟨η, hη, fun z hz_cl hzy ↦ ?_⟩
        rcases le_or_gt (ρ_tilde z) 0 with hz_le | hz_pos
        · have hz0 : ρ_tilde z = 0 := by
            by_cases hzΩ : z ∈ Ω
            · have hdist_le : Metric.boundaryDist Ω z ≤ δ_bar / 2 :=
                closure_minimal (fun w hw ↦ (Metric.mem_boundaryStrip_iff.mp hw).2.le)
                  (isClosed_le (Metric.continuous_boundaryDist Ω) continuous_const) hz_cl
              have hz₀ : z ∈ Metric.boundaryStrip Ω δ₀ :=
                Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hdist_le.trans_lt
                  ((half_lt_self hδbar_pos).trans_le hδbar_le_δ0)⟩
              have hpos' : 0 < ρ_tilde z :=
                (mul_pos hc₁ (Metric.boundaryDist_pos_of_isOpen hΩ.isOpen
                  hΩ.compl_nonempty hzΩ)).trans_le (hstrip z hz₀).1
              linarith
            · have hz_fr' : z ∈ frontier Ω :=
                hΩ.isOpen.frontier_eq ▸ ⟨closure_mono (Metric.boundaryStrip_subset Ω _) hz_cl, hzΩ⟩
              exact hρ_fr z hz_fr'
          simp [b_log, hz0, hε]
        · have hρz_lt : ρ_tilde z < (ε / 2) ^ 2 := by
            have h1 := hη_bd hzy
            rw [Real.dist_eq, hρ_fr y hy_fr', sub_zero, abs_of_pos hz_pos] at h1
            exact h1
          have hsqrt_lt : Real.sqrt (ρ_tilde z) < ε / 2 := by
            rw [Real.sqrt_lt' (by positivity)]; exact hρz_lt
          have hdist_le : Metric.boundaryDist Ω z ≤ δ_bar / 2 :=
            closure_minimal (fun w hw ↦ (Metric.mem_boundaryStrip_iff.mp hw).2.le)
              (isClosed_le (Metric.continuous_boundaryDist Ω) continuous_const) hz_cl
          have hzΩ : z ∈ Ω := by
            by_contra hnot
            have hz_fr' : z ∈ frontier Ω :=
              hΩ.isOpen.frontier_eq ▸ ⟨closure_mono (Metric.boundaryStrip_subset Ω _) hz_cl, hnot⟩
            rw [hρ_fr z hz_fr'] at hz_pos; exact lt_irrefl 0 hz_pos
          have hz₀ : z ∈ Metric.boundaryStrip Ω δ₀ :=
            Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hdist_le.trans_lt
              ((half_lt_self hδbar_pos).trans_le hδbar_le_δ0)⟩
          have hz_lt1 : ρ_tilde z < 1 := by
            have h1 : ρ_tilde z ≤ c₂ * (δ_bar / 2) := (hstrip z hz₀).2.1.trans
              (mul_le_mul_of_nonneg_left hdist_le hc₂.le)
            linarith
          have hlog_pos : 0 < Real.log (1 / ρ_tilde z) :=
            Real.log_pos ((one_lt_div hz_pos).mpr hz_lt1)
          rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hz_pos hlog_pos)]
          linarith [mul_log_one_div_le_two_mul_sqrt hz_pos]
    have h_uk_strip : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin N)),
        x ∈ Metric.boundaryStrip Ω (δ_bar / 2) → u_k k x ≤ C_sup * b_log x := by
      intro k x hx
      have hcomp := le_on_boundaryStrip_half_of_laplacian_le hΩ hδbar_pos
        ((hu_k_cont k |>.mono (closure_mono (Metric.boundaryStrip_subset Ω _))).sub
          (hb_cont.const_mul C_sup))
        (fun y hy ↦ (hu_k_cd k |>.contDiffAt (hΩ.isOpen.mem_nhds
          (Metric.boundaryStrip_subset Ω _ hy))).sub
          ((hlog_bar y (Metric.boundaryStrip_mono_right Ω hδbar_le_δ1 hy)).2.1.const_smul C_sup))
        (fun y hy ↦ by
          have hyΩ := Metric.boundaryStrip_subset Ω _ hy
          have hy₁ := Metric.boundaryStrip_mono_right Ω hδbar_le_δ1 hy
          have hcd1 : ContDiffAt ℝ 2 (u_k k) y := hu_k_cd k |>.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)
          have hcd2 : ContDiffAt ℝ 2 ((-C_sup) • b_log) y :=
            (hlog_bar y hy₁).2.1.const_smul (-C_sup)
          have h_eq' : (u_k k - fun x ↦ C_sup * b_log x) = u_k k + (-C_sup) • b_log := by
            ext z; simp [sub_eq_add_neg]
          have hlap_uk : Δ (u_k k) y = -f_k k y := by linarith [hu_k_lap k y hyΩ]
          rw [h_eq', hcd1.laplacian_add hcd2, laplacian_smul (-C_sup) (hlog_bar y hy₁).2.1,
            smul_eq_mul, hlap_uk]
          have h1 : f_k k y ≤ Metric.boundaryDist Ω y ^ ((1 : ℝ) - 2) := min_le_left _ _
          have h2 : Metric.boundaryDist Ω y ^ ((1 : ℝ) - 2) = (Metric.boundaryDist Ω y)⁻¹ := by
            rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
          have h3 : (Metric.boundaryDist Ω y)⁻¹ ≤
              C_sup * (α₁ * (Metric.boundaryDist Ω y)⁻¹) := by
            calc (Metric.boundaryDist Ω y)⁻¹
                = (1 / α₁) * (α₁ * (Metric.boundaryDist Ω y)⁻¹) := by field_simp [hα₁_pos.ne']
              _ ≤ C_sup * (α₁ * (Metric.boundaryDist Ω y)⁻¹) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _)
                    (mul_nonneg hα₁_pos.le (inv_nonneg.mpr (Metric.boundaryDist_nonneg Ω y)))
          have h4 := mul_le_mul_of_nonneg_left (hlog_bar y hy₁).2.2.1 hC_sup_pos.le
          rw [mul_neg, ← neg_mul] at h4
          rw [h2] at h1
          linarith)
        (fun z hz ↦ by simp [b_log, hu_k_fr k z hz, hρ_fr z hz])
        (fun z hzΩ hzd ↦ by
          have hz₀ : z ∈ Metric.boundaryStrip Ω δ₀ :=
            Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ,
              (by linarith : Metric.boundaryDist Ω z < δ_bar).trans_le hδbar_le_δ0⟩
          obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hstrip z hz₀
          have hρ_ge : c₁ * (δ_bar / 2) ≤ ρ_tilde z := hzd ▸ hρ_lo
          have hρ_le : ρ_tilde z ≤ c₂ * (δ_bar / 2) := hzd ▸ hρ_hi
          have hρ_pos : 0 < ρ_tilde z := (by positivity : 0 < c₁ * (δ_bar / 2)).trans_le hρ_ge
          have hlog_ge : Real.log (1 / (c₂ * (δ_bar / 2))) ≤ Real.log (1 / ρ_tilde z) :=
            Real.log_le_log (one_div_pos.mpr (by positivity))
              (one_div_le_one_div_of_le hρ_pos hρ_le)
          have hlog_pos : 0 < Real.log (1 / (c₂ * (δ_bar / 2))) :=
            Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
          have hbz_ge : m_b ≤ b_log z := by
            calc m_b ≤ ρ_tilde z * Real.log (1 / (c₂ * (δ_bar / 2))) :=
                  mul_le_mul_of_nonneg_right hρ_ge hlog_pos.le
              _ ≤ b_log z := mul_le_mul_of_nonneg_left hlog_ge hρ_pos.le
          have huk_le : u_k k z ≤ M_int := by
            rw [hu_k_rep k z (subset_closure hzΩ)]
            exact (dirichletGreenOp_mono_of_nonneg hΩ
              (integrableOn_boundaryGreenKernel_mul_min_rpow hΩ zero_lt_one one_lt_two hzΩ
                (by positivity))
              (integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ
                zero_lt_one one_lt_two hzΩ)
              fun y _ ↦ min_le_left _ _).trans (hM_int_bd z hzΩ (by linarith))
          have hbar_ge : M_int ≤ C_sup * b_log z := by
            calc M_int = (M_int / m_b) * m_b := (div_mul_cancel₀ _ hm_b_pos.ne').symm
              _ ≤ C_sup * m_b := mul_le_mul_of_nonneg_right (le_max_right _ _) hm_b_pos.le
              _ ≤ C_sup * b_log z := mul_le_mul_of_nonneg_left hbz_ge hC_sup_pos.le
          dsimp only [Pi.sub_apply]; linarith)
      have h1 := hcomp x hx; dsimp only [Pi.sub_apply] at h1; linarith
    have hb_le_prof : ∀ x ∈ Metric.boundaryStrip Ω (δ_bar / 2),
        b_log x ≤ M_c * powerWeightProfile N Ω 1 x := by
      intro x hx
      have hxΩ := Metric.boundaryStrip_subset Ω _ hx
      have hd_pos : 0 < Metric.boundaryDist Ω x :=
        Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
      have hx₀ := Metric.boundaryStrip_mono_right Ω hhalf_le_δ0 hx
      obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hstrip x hx₀
      have hρ_pos : 0 < ρ_tilde x := (mul_pos hc₁ hd_pos).trans_le hρ_lo
      rw [powerWeightProfile_one_of_pos N Ω hd_pos]
      set s := min (Metric.boundaryDist Ω x) (1 / 2)
      have hs_pos : 0 < s := lt_min hd_pos (by norm_num)
      have hs_eq : s = Metric.boundaryDist Ω x :=
        min_eq_left ((Metric.mem_boundaryStrip_iff.mp hx).2.le.trans (by linarith))
      have hρ_le_Ms : ρ_tilde x ≤ M_c * s := by
        rw [hs_eq]; exact hρ_hi.trans (mul_le_mul_of_nonneg_right hc2_le_Mc hd_pos.le)
      have hMs_le_quarter : M_c * s ≤ 1 / 4 := by
        rw [hs_eq]
        exact (mul_le_mul_of_nonneg_left (Metric.mem_boundaryStrip_iff.mp hx).2.le hMc_pos.le).trans
          (by linarith)
      calc b_log x ≤ (M_c * s) * Real.log (1 / (M_c * s)) :=
            mul_log_one_div_le_of_le hρ_pos hρ_le_Ms hMs_le_quarter
        _ ≤ M_c * (s * Real.log (1 / s)) := by
            have h1 : 1 / (M_c * s) ≤ 1 / s :=
              one_div_le_one_div_of_le hs_pos (le_mul_of_one_le_left hs_pos.le hMc_ge1)
            have hlog_le : Real.log (1 / (M_c * s)) ≤ Real.log (1 / s) :=
              Real.log_le_log (one_div_pos.mpr (mul_pos hMc_pos hs_pos)) h1
            calc (M_c * s) * Real.log (1 / (M_c * s))
                ≤ (M_c * s) * Real.log (1 / s) :=
                  mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hMc_pos.le hs_pos.le)
              _ = M_c * (s * Real.log (1 / s)) := by ring
    let p_min_int : ℝ := (δ_bar / 2) * Real.log (1 / (δ_bar / 2))
    have hp_min_pos : 0 < p_min_int :=
      mul_pos (half_pos hδbar_pos)
        (Real.log_pos ((one_lt_div (half_pos hδbar_pos)).mpr (by linarith)))
    refine ⟨max (C_sup * M_c) (M_int / p_min_int), by positivity, fun x hx ↦ ?_⟩
    refine le_of_tendsto' (hu_k_tendsto x hx) fun k ↦ ?_
    by_cases hx_s : x ∈ Metric.boundaryStrip Ω (δ_bar / 2)
    · calc u_k k x ≤ C_sup * b_log x := h_uk_strip k x hx_s
        _ ≤ C_sup * (M_c * powerWeightProfile N Ω 1 x) :=
            mul_le_mul_of_nonneg_left (hb_le_prof x hx_s) hC_sup_pos.le
        _ = (C_sup * M_c) * powerWeightProfile N Ω 1 x := by ring
        _ ≤ max (C_sup * M_c) (M_int / p_min_int) * powerWeightProfile N Ω 1 x :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (powerWeightProfile_nonneg N Ω zero_lt_one x)
    · have hd_ge : δ_bar / 2 ≤ Metric.boundaryDist Ω x := by
        by_contra hlt; exact hx_s (Metric.mem_boundaryStrip_iff.mpr ⟨hx, not_le.mp hlt⟩)
      have huk_le : u_k k x ≤ M_int := by
        rw [hu_k_rep k x (subset_closure hx)]
        exact (dirichletGreenOp_mono_of_nonneg hΩ
          (integrableOn_boundaryGreenKernel_mul_min_rpow hΩ zero_lt_one one_lt_two hx
            (by positivity))
          (integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ zero_lt_one one_lt_two hx)
          fun y _ ↦ min_le_left _ _).trans (hM_int_bd x hx hd_ge)
      have hp_ge : p_min_int ≤ powerWeightProfile N Ω 1 x := by
        have hd_pos : 0 < Metric.boundaryDist Ω x :=
          Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hx
        rw [powerWeightProfile_one_of_pos N Ω hd_pos]
        set s := min (Metric.boundaryDist Ω x) (1 / 2)
        by_cases hs14 : s ≤ 1 / 4
        · exact mul_log_one_div_le_of_le (half_pos hδbar_pos) (le_min hd_ge (by linarith)) hs14
        · push Not at hs14
          have hδ_le32 : δ_bar / 2 ≤ 1 / 32 := by
            have h1 : δ_bar ≤ 1 / (8 * M_c + 8) := min_le_right _ _
            have h2 : 1 / (8 * M_c + 8) ≤ 1 / 16 :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            linarith
          have hp_le_32 : p_min_int ≤ (1 / 32 : ℝ) * Real.log 32 := by
            have h1 := mul_log_one_div_le_of_le (half_pos hδbar_pos) hδ_le32 (by norm_num)
            simpa only [p_min_int, one_div_one_div] using h1
          have hlog32 : (1 / 32 : ℝ) * Real.log 32 = (5 / 32 : ℝ) * Real.log 2 := by
            rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]; ring
          have hs_le_half : s ≤ 1 / 2 := min_le_right _ _
          have h2_le_inv_s : (2 : ℝ) ≤ 1 / s := (le_div_iff₀ (by linarith)).mpr (by linarith)
          have hlog2_le : Real.log 2 ≤ Real.log (1 / s) := Real.log_le_log two_pos h2_le_inv_s
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          calc p_min_int ≤ (5 / 32 : ℝ) * Real.log 2 := hlog32 ▸ hp_le_32
            _ ≤ (1 / 4 : ℝ) * Real.log 2 := by linarith
            _ ≤ s * Real.log (1 / s) := mul_le_mul hs14.le hlog2_le hlog2_pos.le (by positivity)
      calc u_k k x ≤ M_int := huk_le
        _ = (M_int / p_min_int) * p_min_int := (div_mul_cancel₀ _ hp_min_pos.ne').symm
        _ ≤ (M_int / p_min_int) * powerWeightProfile N Ω 1 x :=
            mul_le_mul_of_nonneg_left hp_ge (div_nonneg hM_int_pos.le hp_min_pos.le)
        _ ≤ max (C_sup * M_c) (M_int / p_min_int) * powerWeightProfile N Ω 1 x :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (powerWeightProfile_nonneg N Ω zero_lt_one x)
  -- Lower bound for `τ = 1` via shifted logarithmic barrier `neg_laplacian_shifted_log_le`
  obtain ⟨C_lo, hC_lo_pos, h_lo_all⟩ : ∃ C_lo > 0, ∀ x ∈ Ω,
      C_lo * powerWeightProfile N Ω 1 x ≤ dirichletGreenOp N Ω f x := by
    let δ₂ : ℝ := min (δ_bar / 2) (1 / (32 * M_c + 1))
    have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hδbar_pos) (by positivity)
    have hδ₂_le : δ₂ ≤ δ_bar / 2 := min_le_left _ _
    let m_bd : ℝ := (c_f0 * c_lo1) * (δ_bar / 2)
    have hm_bd_pos : 0 < m_bd := by positivity
    let M_bd : ℝ := 2 * Real.sqrt (c₂ * δ_bar)
    have hM_bd_pos : 0 < M_bd := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hc₂ hδbar_pos))
    let α_sub : ℝ := min (c₁ / (c₄ ^ 2 + 2 * M₀ + 1)) (m_bd / M_bd)
    have hα_sub_pos : 0 < α_sub := lt_min (by positivity) (by positivity)
    let C_lo_strip : ℝ := α_sub / (2 * M_c)
    let C_lo_int : ℝ := ((c_f0 * c_lo1) * δ₂) / 2
    refine ⟨min C_lo_strip C_lo_int, lt_min (by positivity) (by positivity), fun x hx ↦ ?_⟩
    have hd_pos : 0 < Metric.boundaryDist Ω x :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hx
    by_cases hx_s : x ∈ Metric.boundaryStrip Ω δ₂
    · have hx_half : x ∈ Metric.boundaryStrip Ω (δ_bar / 2) :=
        Metric.boundaryStrip_mono_right Ω hδ₂_le hx_s
      have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ :=
        Metric.boundaryStrip_mono_right Ω hhalf_le_δ0 hx_half
      obtain ⟨hρ_lo_x, hρ_hi_x, _, _, _⟩ := hstrip x hx₀
      set a_ε := ρ_tilde x
      have ha_pos : 0 < a_ε := (mul_pos hc₁ hd_pos).trans_le hρ_lo_x
      have ha_le_quarter : a_ε ≤ 1 / 4 :=
        hρ_hi_x.trans ((mul_le_mul_of_nonneg_left (Metric.mem_boundaryStrip_iff.mp hx_half).2.le
          hc₂.le).trans (by linarith))
      let v_x : EuclideanSpace ℝ (Fin N) → ℝ :=
        fun y ↦ (ρ_tilde y + a_ε) * Real.log (1 / (ρ_tilde y + a_ε)) - a_ε * Real.log (1 / a_ε)
      have hv_cont : ContinuousOn v_x (closure (Metric.boundaryStrip Ω (δ_bar / 2))) := by
        refine ContinuousOn.sub ?_ continuousOn_const
        have hpos_on : ∀ y ∈ closure (Metric.boundaryStrip Ω (δ_bar / 2)), 0 < ρ_tilde y + a_ε := by
          intro y hy
          by_cases hyΩ : y ∈ Ω
          · have hdist_le : Metric.boundaryDist Ω y ≤ δ_bar / 2 :=
              closure_minimal (fun w hw ↦ (Metric.mem_boundaryStrip_iff.mp hw).2.le)
                (isClosed_le (Metric.continuous_boundaryDist Ω) continuous_const) hy
            have hy₀ : y ∈ Metric.boundaryStrip Ω δ₀ :=
              Metric.mem_boundaryStrip_iff.mpr ⟨hyΩ, hdist_le.trans_lt
                ((half_lt_self hδbar_pos).trans_le hδbar_le_δ0)⟩
            have hnn : 0 ≤ ρ_tilde y :=
              (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω y)).trans (hstrip y hy₀).1
            linarith
          · have hy_fr' : y ∈ frontier Ω :=
              hΩ.isOpen.frontier_eq ▸ ⟨closure_mono (Metric.boundaryStrip_subset Ω _) hy, hyΩ⟩
            rw [hρ_fr y hy_fr', zero_add]; exact ha_pos
        have hsum_cont : ContinuousOn (fun y ↦ ρ_tilde y + a_ε)
            (closure (Metric.boundaryStrip Ω (δ_bar / 2))) :=
          (hρ_cd.continuousOn.mono hS_sub_W).add continuousOn_const
        refine hsum_cont.mul (ContinuousOn.log
          (continuousOn_const.div hsum_cont fun z hz ↦ (hpos_on z hz).ne')
          fun z hz ↦ one_div_ne_zero (hpos_on z hz).ne')
      obtain ⟨M_c_nat, hMc_nat⟩ := exists_nat_ge M_c
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge ((M_c_nat + 1 : ℝ) * ((c₄ ^ 2 + 2 * M₀) / a_ε))
      have hcomp_k : ∀ k : ℕ, K₀ ≤ k → α_sub * v_x x ≤ u_k k x := by
        intro k hk
        have hcomp := le_on_boundaryStrip_half_of_laplacian_le hΩ hδbar_pos
          ((hv_cont.const_mul α_sub).sub
            (hu_k_cont k |>.mono (closure_mono (Metric.boundaryStrip_subset Ω _))))
          (fun y hy ↦ by
            have hy₀ := Metric.boundaryStrip_mono_right Ω hδbar_le_δ0 hy
            obtain ⟨hρ_lo, hρ_hi, _, hg_hi, hΔ_hi⟩ := hstrip y hy₀
            have hρ_nn : 0 ≤ ρ_tilde y :=
              (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω y)).trans hρ_lo
            have hρ_lt1 : ρ_tilde y + a_ε < 1 := by
              have h1 : ρ_tilde y ≤ c₂ * δ_bar :=
                hρ_hi.trans (mul_le_mul_of_nonneg_left
                  (Metric.mem_boundaryStrip_iff.mp hy).2.le hc₂.le)
              linarith
            have hcd_v := (neg_laplacian_shifted_log_le
              (hρ_cd.contDiffAt (hW.mem_nhds (hclW (subset_closure hy₀))))
              ha_pos hρ_nn hρ_lt1 hg_hi hΔ_hi).1
            exact (hcd_v.const_smul α_sub).sub
              (hu_k_cd k |>.contDiffAt (hΩ.isOpen.mem_nhds (Metric.boundaryStrip_subset Ω _ hy))))
          (fun y hy ↦ by
            have hyΩ := Metric.boundaryStrip_subset Ω _ hy
            have hy₀ := Metric.boundaryStrip_mono_right Ω hδbar_le_δ0 hy
            obtain ⟨hρ_lo, hρ_hi, _, hg_hi, hΔ_hi⟩ := hstrip y hy₀
            have hρ_nn : 0 ≤ ρ_tilde y :=
              (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω y)).trans hρ_lo
            have hρ_lt1 : ρ_tilde y + a_ε < 1 := by
              have h1 : ρ_tilde y ≤ c₂ * δ_bar :=
                hρ_hi.trans (mul_le_mul_of_nonneg_left
                  (Metric.mem_boundaryStrip_iff.mp hy).2.le hc₂.le)
              linarith
            obtain ⟨hcd_v, hlap_v⟩ := neg_laplacian_shifted_log_le
              (hρ_cd.contDiffAt (hW.mem_nhds (hclW (subset_closure hy₀))))
              ha_pos hρ_nn hρ_lt1 hg_hi hΔ_hi
            have hcd2 : ContDiffAt ℝ 2 (u_k k) y := hu_k_cd k |>.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)
            have hlap_sub := (hcd_v.const_smul α_sub).laplacian_sub hcd2
            change Δ ((fun x ↦ α_sub * v_x x) - u_k k) y =
              Δ (α_sub • v_x) y - Δ (u_k k) y at hlap_sub
            have hlap_smul := laplacian_smul α_sub hcd_v
            change Δ (α_sub • v_x) y = α_sub • Δ v_x y at hlap_smul
            rw [hlap_sub, hlap_smul, smul_eq_mul, sub_eq_add_neg, hu_k_lap k y hyΩ]
            have hdy_pos : 0 < Metric.boundaryDist Ω y :=
              Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hyΩ
            have h_inv_le : 1 / (ρ_tilde y + a_ε) ≤ (1 / c₁) * (Metric.boundaryDist Ω y)⁻¹ := by
              have hden_ge : c₁ * Metric.boundaryDist Ω y ≤ ρ_tilde y + a_ε := by linarith
              calc 1 / (ρ_tilde y + a_ε) ≤ 1 / (c₁ * Metric.boundaryDist Ω y) :=
                    one_div_le_one_div_of_le (mul_pos hc₁ hdy_pos) hden_ge
                _ = (1 / c₁) * (Metric.boundaryDist Ω y)⁻¹ := by ring
            have h1 : α_sub * (-Δ v_x y) ≤ (Metric.boundaryDist Ω y)⁻¹ := by
              calc α_sub * (-Δ v_x y)
                  ≤ α_sub * ((c₄ ^ 2 + 2 * M₀) / (ρ_tilde y + a_ε)) :=
                    mul_le_mul_of_nonneg_left hlap_v hα_sub_pos.le
                _ = α_sub * (c₄ ^ 2 + 2 * M₀) * (1 / (ρ_tilde y + a_ε)) := by ring
                _ ≤ (c₁ / (c₄ ^ 2 + 2 * M₀ + 1)) * (c₄ ^ 2 + 2 * M₀) *
                      ((1 / c₁) * (Metric.boundaryDist Ω y)⁻¹) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
                      h_inv_le (by positivity) (by positivity)
                _ ≤ (Metric.boundaryDist Ω y)⁻¹ := by
                    have hfac :
                        (c₁ / (c₄ ^ 2 + 2 * M₀ + 1)) * (c₄ ^ 2 + 2 * M₀) * (1 / c₁) ≤ 1 := by
                      field_simp [hc₁.ne']; linarith
                    rw [← mul_assoc]
                    exact mul_le_of_le_one_left (inv_nonneg.mpr hdy_pos.le) hfac
            have h2 : α_sub * (-Δ v_x y) ≤ (k : ℝ) + 1 := by
              have ha_le_sum : a_ε ≤ ρ_tilde y + a_ε := by linarith
              have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans hΔ_hi
              calc α_sub * (-Δ v_x y)
                  ≤ α_sub * ((c₄ ^ 2 + 2 * M₀) / (ρ_tilde y + a_ε)) :=
                    mul_le_mul_of_nonneg_left hlap_v hα_sub_pos.le
                _ ≤ (c₁ / (c₄ ^ 2 + 2 * M₀ + 1)) * ((c₄ ^ 2 + 2 * M₀) / a_ε) :=
                    mul_le_mul (min_le_left _ _)
                      (div_le_div_of_nonneg_left (by positivity) ha_pos ha_le_sum)
                      (by positivity) (by positivity)
                _ ≤ (c₂ / 1) * ((c₄ ^ 2 + 2 * M₀) / a_ε) :=
                    mul_le_mul_of_nonneg_right
                      (div_le_div₀ hc₂.le hc₁₂ zero_lt_one (by linarith [sq_nonneg c₄]))
                      (by positivity)
                _ ≤ (M_c_nat + 1 : ℝ) * ((c₄ ^ 2 + 2 * M₀) / a_ε) := by
                    have hc2_le' : c₂ / 1 ≤ (M_c_nat : ℝ) + 1 := by
                      have : c₂ ≤ M_c := hc2_le_Mc
                      linarith
                    exact mul_le_mul_of_nonneg_right hc2_le' (by positivity)
                _ ≤ (k : ℝ) + 1 :=
                    hK₀.trans (by linarith [show (K₀ : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk])
            have h_eq_f : f y = (Metric.boundaryDist Ω y)⁻¹ := by
              dsimp [f]; rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
            have hmin : α_sub * (-Δ v_x y) ≤ f_k k y := by
              dsimp [f_k]; rw [h_eq_f]; exact le_min h1 h2
            linarith)
          (fun z hz ↦ by simp [v_x, hρ_fr z hz, hu_k_fr k z hz])
          (fun z hzΩ hzd ↦ by
            have hz₀ : z ∈ Metric.boundaryStrip Ω δ₀ :=
              Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ,
                (by linarith : Metric.boundaryDist Ω z < δ_bar).trans_le hδbar_le_δ0⟩
            obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hstrip z hz₀
            have hρ_nn : 0 ≤ ρ_tilde z :=
              (mul_nonneg hc₁.le (Metric.boundaryDist_nonneg Ω z)).trans hρ_lo
            have hsum_pos : 0 < ρ_tilde z + a_ε := by linarith
            have hsum_le : ρ_tilde z + a_ε ≤ c₂ * δ_bar := by
              have h1 : ρ_tilde z ≤ c₂ * (δ_bar / 2) := hzd ▸ hρ_hi
              have h2 : a_ε ≤ c₂ * (δ_bar / 2) :=
                hρ_hi_x.trans (mul_le_mul_of_nonneg_left
                  (Metric.mem_boundaryStrip_iff.mp hx_half).2.le hc₂.le)
              linarith
            have hv_le_M : v_x z ≤ M_bd := by
              have hsub_nn : 0 ≤ a_ε * Real.log (1 / a_ε) :=
                mul_nonneg ha_pos.le (Real.log_nonneg ((one_le_div ha_pos).mpr (by linarith)))
              calc v_x z ≤ (ρ_tilde z + a_ε) * Real.log (1 / (ρ_tilde z + a_ε)) := by
                    dsimp [v_x]; linarith
                _ ≤ 2 * Real.sqrt (ρ_tilde z + a_ε) := mul_log_one_div_le_two_mul_sqrt hsum_pos
                _ ≤ M_bd := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) two_pos.le
            have huk_ge : m_bd ≤ u_k k z := by
              dsimp [m_bd]; rw [← hzd]; exact huk_ge_rho k z hzΩ
            have h_scaled : α_sub * v_x z ≤ m_bd := by
              calc α_sub * v_x z ≤ (m_bd / M_bd) * M_bd :=
                    mul_le_mul (min_le_right _ _) hv_le_M
                      (by
                        have hsub_nn : 0 ≤ a_ε * Real.log (1 / a_ε) :=
                          mul_nonneg ha_pos.le
                            (Real.log_nonneg ((one_le_div ha_pos).mpr (by linarith)))
                        have h1 := mul_log_one_div_le_of_le ha_pos
                          (by linarith : a_ε ≤ ρ_tilde z + a_ε) (hsum_le.trans (by linarith))
                        dsimp [v_x]; linarith) (by positivity)
                _ = m_bd := div_mul_cancel₀ _ hM_bd_pos.ne'
            dsimp only [Pi.sub_apply]; linarith)
        have h1 := hcomp x hx_half; dsimp only [Pi.sub_apply] at h1; linarith
      have hv_x_self : v_x x = a_ε * Real.log (1 / a_ε) - (2 * Real.log 2) * a_ε := by
        dsimp [v_x]
        have h2a : ρ_tilde x + a_ε = 2 * a_ε := by dsimp [a_ε]; ring
        rw [h2a]
        have hlog_div : Real.log (1 / (2 * a_ε)) = Real.log (1 / a_ε) - Real.log 2 := by
          have h1 : 1 / (2 * a_ε) = (1 / a_ε) / 2 := by ring
          rw [h1, Real.log_div (one_div_pos.mpr ha_pos).ne' two_ne_zero]
        rw [hlog_div]; ring
      have ha_small : 4 * Real.log 2 ≤ Real.log (1 / a_ε) := by
        have h1 : a_ε ≤ 1 / 32 := by
          have hdx_lt : Metric.boundaryDist Ω x < 1 / (32 * M_c + 1) :=
            (Metric.mem_boundaryStrip_iff.mp hx_s).2.trans_le (min_le_right _ _)
          calc a_ε ≤ c₂ * Metric.boundaryDist Ω x := hρ_hi_x
            _ ≤ M_c * (1 / (32 * M_c + 1)) :=
                mul_le_mul hc2_le_Mc hdx_lt.le hd_pos.le hMc_pos.le
            _ ≤ 1 / 32 := by
                rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)]
                linarith
        have h32 : (32 : ℝ) ≤ 1 / a_ε := (le_div_iff₀ ha_pos).mpr (by linarith)
        have h2pow : (2 : ℝ) ^ 4 ≤ 1 / a_ε := by norm_num at *; linarith
        calc 4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
          _ ≤ Real.log (1 / a_ε) := Real.log_le_log (by positivity) h2pow
      have hv_ge_half : (1 / 2) * (a_ε * Real.log (1 / a_ε)) ≤ v_x x := by
        rw [hv_x_self]; nlinarith
      rw [powerWeightProfile_one_of_pos N Ω hd_pos]
      set s := min (Metric.boundaryDist Ω x) (1 / 2)
      have hs_pos : 0 < s := lt_min hd_pos (by norm_num)
      have hdbar_le_one : δ_bar ≤ 1 := by
        have h1 : δ_bar ≤ 1 / (8 * M_c + 8) := min_le_right _ _
        have h2 : 1 / (8 * M_c + 8) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      have hs_eq : s = Metric.boundaryDist Ω x :=
        min_eq_left ((Metric.mem_boundaryStrip_iff.mp hx_half).2.le.trans (by linarith))
      have hs_div_le : s / M_c ≤ a_ε := by
        rw [hs_eq]
        calc Metric.boundaryDist Ω x / M_c
            = (1 / M_c) * Metric.boundaryDist Ω x := by ring
          _ ≤ c₁ * Metric.boundaryDist Ω x := by
              refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
              rw [div_le_iff₀ hMc_pos]
              have h1 := mul_le_mul_of_nonneg_left hinv_c1_le_Mc hc₁.le
              rwa [mul_one_div_cancel hc₁.ne'] at h1
          _ ≤ a_ε := hρ_lo_x
      have h_prof_le_a : (1 / M_c) * (s * Real.log (1 / s)) ≤ a_ε * Real.log (1 / a_ε) := by
        have h1 : (s / M_c) * Real.log (1 / (s / M_c)) ≤ a_ε * Real.log (1 / a_ε) :=
          mul_log_one_div_le_of_le (div_pos hs_pos hMc_pos) hs_div_le ha_le_quarter
        have hlog_ge : Real.log (1 / s) ≤ Real.log (1 / (s / M_c)) :=
          Real.log_le_log (one_div_pos.mpr hs_pos)
            (one_div_le_one_div_of_le (div_pos hs_pos hMc_pos) (div_le_self hs_pos.le hMc_ge1))
        calc (1 / M_c) * (s * Real.log (1 / s))
            = (s / M_c) * Real.log (1 / s) := by ring
          _ ≤ (s / M_c) * Real.log (1 / (s / M_c)) :=
              mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hs_pos.le hMc_pos.le)
          _ ≤ a_ε * Real.log (1 / a_ε) := h1
      have h_lim_ge : α_sub * v_x x ≤ dirichletGreenOp N Ω f x :=
        ge_of_tendsto (hu_k_tendsto x hx) (eventually_atTop.mpr ⟨K₀, hcomp_k⟩)
      calc min C_lo_strip C_lo_int * (s * Real.log (1 / s))
          ≤ C_lo_strip * (s * Real.log (1 / s)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _)
              (mul_nonneg hs_pos.le (Real.log_nonneg ((one_le_div hs_pos).mpr
                (by linarith [min_le_right (Metric.boundaryDist Ω x) (1 / 2)]))))
        _ = (α_sub / 2) * ((1 / M_c) * (s * Real.log (1 / s))) := by dsimp [C_lo_strip]; ring
        _ ≤ (α_sub / 2) * (a_ε * Real.log (1 / a_ε)) :=
            mul_le_mul_of_nonneg_left h_prof_le_a (by positivity)
        _ = α_sub * ((1 / 2) * (a_ε * Real.log (1 / a_ε))) := by ring
        _ ≤ α_sub * v_x x := mul_le_mul_of_nonneg_left hv_ge_half hα_sub_pos.le
        _ ≤ dirichletGreenOp N Ω f x := h_lim_ge
    · have hd_ge : δ₂ ≤ Metric.boundaryDist Ω x := by
        by_contra hlt; exact hx_s (Metric.mem_boundaryStrip_iff.mpr ⟨hx, not_le.mp hlt⟩)
      have h_lim_ge : (c_f0 * c_lo1) * δ₂ ≤ dirichletGreenOp N Ω f x :=
        ge_of_tendsto (hu_k_tendsto x hx) (Eventually.of_forall fun k ↦
          (mul_le_mul_of_nonneg_left hd_ge (mul_nonneg hc_f0_pos.le hc_lo1_pos.le)).trans
            (huk_ge_rho k x hx))
      have hprof_le2 : powerWeightProfile N Ω 1 x ≤ 2 := by
        rw [powerWeightProfile_one_of_pos N Ω hd_pos]
        set s := min (Metric.boundaryDist Ω x) (1 / 2)
        have hs_pos : 0 < s := lt_min hd_pos (by norm_num)
        have hs_le1 : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
        calc s * Real.log (1 / s) ≤ 2 * Real.sqrt s := mul_log_one_div_le_two_mul_sqrt hs_pos
          _ ≤ 2 * Real.sqrt 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs_le1) two_pos.le
          _ = 2 := by simp
      calc min C_lo_strip C_lo_int * powerWeightProfile N Ω 1 x
          ≤ C_lo_int * 2 :=
            mul_le_mul (min_le_right _ _) hprof_le2 (powerWeightProfile_nonneg N Ω zero_lt_one x)
              (by positivity)
        _ = (c_f0 * c_lo1) * δ₂ := by dsimp [C_lo_int]; ring
        _ ≤ dirichletGreenOp N Ω f x := h_lim_ge
  let c₁_tot : ℝ := max 2 (max C_hi (1 / C_lo))
  refine ⟨c₁_tot, by linarith [le_max_left (2 : ℝ) (max C_hi (1 / C_lo))], fun x hx ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · have h_lo_le : 1 / c₁_tot ≤ C_lo := by
      rw [div_le_iff₀ (by linarith [le_max_left (2 : ℝ) (max C_hi (1 / C_lo))])]
      have h2 := mul_le_mul_of_nonneg_left
        ((le_max_right C_hi (1 / C_lo)).trans (le_max_right (2 : ℝ) (max C_hi (1 / C_lo))))
        hC_lo_pos.le
      rwa [mul_div_cancel₀ _ hC_lo_pos.ne'] at h2
    exact (mul_le_mul_of_nonneg_right h_lo_le (powerWeightProfile_nonneg N Ω zero_lt_one x)).trans
      (h_lo_all x hx)
  · exact (h_hi_all x hx).trans (mul_le_mul_of_nonneg_right
      ((le_max_left C_hi (1 / C_lo)).trans (le_max_right (2 : ℝ) (max C_hi (1 / C_lo))))
      (powerWeightProfile_nonneg N Ω zero_lt_one x))

/-- **Two-sided boundary-distance weight sandwich for `dirichletGreenOp N Ω (ρ ^ (τ - 2))`**:
on any bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), for every `τ ∈ (0, 2)` (including `τ = 1`),
there exists `c_τ > 1` depending only on `Ω` and `τ` such that for all `x ∈ Ω`,
`(1 / c_τ) * powerWeightProfile N Ω τ x ≤
dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)) x ≤
c_τ * powerWeightProfile N Ω τ x`. -/
theorem IsC2Domain.exists_dirichletGreenOp_rpow_bounds {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) :
    ∃ c_τ : ℝ, 1 < c_τ ∧
      ∀ x ∈ Ω,
        IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * Metric.boundaryDist Ω y ^ (τ - 2))
          Ω volume ∧
        (1 / c_τ) * powerWeightProfile N Ω τ x ≤
          dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)) x ∧
        dirichletGreenOp N Ω (fun y ↦ Metric.boundaryDist Ω y ^ (τ - 2)) x ≤
          c_τ * powerWeightProfile N Ω τ x := by
  rcases lt_trichotomy τ 1 with hτ_lt1 | rfl | hτ_gt1
  · obtain ⟨c_hi, hc_hi_gt1, h_hi⟩ :=
      IsC2Domain.exists_dirichletGreenOp_rpow_upper_bound_of_ne_one hΩ hτ0 hτ2 hτ_lt1.ne
    obtain ⟨C_lo, hC_lo_pos, h_lo⟩ :=
      exists_dirichletGreenOp_rpow_lower_bound_of_lt_one hΩ hτ0 hτ_lt1
    let c_τ : ℝ := max c_hi (1 / C_lo)
    refine ⟨c_τ, lt_of_lt_of_le hc_hi_gt1 (le_max_left _ _), fun x hx ↦ ?_⟩
    have hc_τ_pos : 0 < c_τ := zero_lt_one.trans (lt_of_lt_of_le hc_hi_gt1 (le_max_left _ _))
    refine ⟨(h_hi x hx).1, ?_, ?_⟩
    · rw [powerWeightProfile_of_ne_one N Ω hτ_lt1.ne, min_eq_right hτ_lt1.le]
      have h_lo_le : 1 / c_τ ≤ C_lo := by
        rw [div_le_iff₀ hc_τ_pos]
        have h2 := mul_le_mul_of_nonneg_left (le_max_right c_hi (1 / C_lo)) hC_lo_pos.le
        rwa [mul_div_cancel₀ _ hC_lo_pos.ne'] at h2
      exact (mul_le_mul_of_nonneg_right h_lo_le
        (Real.rpow_nonneg (Metric.boundaryDist_nonneg Ω x) _)).trans (h_lo x hx)
    · exact (h_hi x hx).2.2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (powerWeightProfile_nonneg N Ω hτ0 x))
  · obtain ⟨c₁, hc₁_gt1, h_bd1⟩ := exists_dirichletGreenOp_inv_bounds hΩ
    exact ⟨c₁, hc₁_gt1, fun x hx ↦
      ⟨integrableOn_boundaryGreenKernel_mul_boundaryDist_rpow hΩ zero_lt_one one_lt_two hx,
        h_bd1 x hx⟩⟩
  · obtain ⟨c_τ, hc_gt1, h_bd⟩ :=
      IsC2Domain.exists_dirichletGreenOp_rpow_upper_bound_of_ne_one hΩ hτ0 hτ2 hτ_gt1.ne'
    refine ⟨c_τ, hc_gt1, fun x hx ↦ ?_⟩
    have hprof : powerWeightProfile N Ω τ x = Metric.boundaryDist Ω x := by
      rw [powerWeightProfile_of_ne_one N Ω hτ_gt1.ne', min_eq_left hτ_gt1.le, Real.rpow_one]
    refine ⟨(h_bd x hx).1, ?_, (h_bd x hx).2.2⟩
    rw [hprof]; exact (h_bd x hx).2.1

end CriticalSandwich

end TauCeti.PDE
