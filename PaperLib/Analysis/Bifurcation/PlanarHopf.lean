module

public import PaperLib.Analysis.Bifurcation.PolarHopf
public import PaperLib.Dynamics.PlanarPolynomial.EquilibriumClassification
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# The Planar Poincaré–Andronov–Hopf Bifurcation Theorem

Complete $C^k$ ($1 \le k$) formalization of the planar Poincaré–Andronov–Hopf periodic-orbit
bifurcation theorem under standard Lean axioms, building on the polar Hadamard blow-up and
periodic-orbit reconstruction API in `PaperLib.Analysis.Bifurcation.PolarHopf`, together with
Crandall–Rabinowitz functional-analytic shooting on $C([0, 2\pi], \mathbb{R})$ and explicit
Hurwitz quadratic Lyapunov exclusion.

## Main declarations

- `Bifurcation.trace_eq_zero_of_hasPlanarHopfBifurcationAt`: spectral necessity
  $\mathrm{tr}\,DF_x(\mu_0, x_{\mathrm{eq}}(\mu_0)) = 0$ when $\det DF_x > 0$.
- `Bifurcation.exists_planarHopf_branch_canonical`, `Bifurcation.exists_planarHopf_branch`,
  `Bifurcation.hasPlanarHopfBifurcationAt_iff_trace_eq_zero`: $C^k$ periodic-orbit branch
  existence in skew-symmetric normal coordinates and general planar coordinates, plus the
  necessary-and-sufficient trace-zero criterion under transversality.
- `Bifurcation.hasPlanarHopfBifurcationAt_linear_witness`,
  `Bifurcation.hasPlanarHopfBifurcationAt_cubicNormalForm_witness`,
  `Bifurcation.not_hasPlanarHopfBifurcationAt_sq_counterexample`: linear and cubic normal-form
  benchmarks and sharpness of eigenvalue-crossing transversality.

## References

- M. G. Crandall and P. H. Rabinowitz, *The Hopf Bifurcation Theorem in Infinite Dimensions*,
  Archive for Rational Mechanics and Analysis 67 (1977), 53–72.
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer, 2001.
- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations
  of Vector Fields*, Springer, 1983.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace Bifurcation

/-! ### 1. Spectral necessity via Hurwitz quadratic Lyapunov exclusion -/

private lemma prodToFinTwo_hasDerivAt {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun r ↦ ![((γ r).1), ((γ r).2)]) ![v.1, v.2] t := by
  rw [hasDerivAt_pi]; rintro i; fin_cases i <;> [exact hγ.fst; exact hγ.snd]

private lemma trace_neg_excludes_periodic {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {I : Set ℝ} {U : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ}
    (hI : IsOpen I) (hμ₀ : μ₀ ∈ I) (hU : IsOpen U) (hx₀ : xEq μ₀ ∈ U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (I ×ˢ U))
    (hxEq : ContinuousAt xEq μ₀) (hzero : ∀ᶠ μ in 𝓝 μ₀, F μ (xEq μ) = 0)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).det)
    (htr : (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).trace < 0) :
    ¬ HasPlanarHopfBifurcationAt F U xEq μ₀ := by
  intro hhopf
  let M₀ := PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)
  let Q := ODE.planarHurwitzLyapunov M₀
  let L₀ := PaperLib.Dynamics.matToPlanarCLM M₀
  let DFx : ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p ↦
    (fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2) p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  have hF_open : IsOpen (I ×ˢ U) := hI.prod hU
  have hmem₀ : (μ₀, xEq μ₀) ∈ I ×ˢ U := ⟨hμ₀, hx₀⟩
  have hDFx_cont : ContinuousAt DFx (μ₀, xEq μ₀) :=
    (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).continuous.comp_continuousOn
      (hF.fderiv_of_isOpen hF_open (m := 0) (by simp)).continuousOn (μ₀, xEq μ₀) hmem₀).continuousAt
      (hF_open.mem_nhds hmem₀)
  have hDFx_at₀ : DFx (μ₀, xEq μ₀) = L₀ := by
    have hF_at₀ := (hF.contDiffAt (hF_open.mem_nhds hmem₀)).differentiableAt (by simp)
    have hslice := hF_at₀.hasFDerivAt.comp (xEq μ₀) (hasFDerivAt_prodMk_right μ₀ (xEq μ₀))
    have hDF₀ : fderiv ℝ (F μ₀) (xEq μ₀) = L₀ :=
      PaperLib.Dynamics.fderiv_eq_matToPlanarCLM (F μ₀) (xEq μ₀)
    dsimp only [DFx]; rw [← hDF₀, ← hslice.fderiv]; rfl
  let c₀ : ℝ := -M₀.trace * M₀.det
  have hc₀_pos : 0 < c₀ := mul_pos (neg_pos.mpr htr) hdet
  let C_Q : ℝ := max (|Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1|) 1
  have hC_Q : 0 < C_Q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η_op : ℝ := c₀ / (4 * C_Q)
  have hη_op : 0 < η_op := div_pos hc₀_pos (by positivity)
  have h_op_ev : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (μ₀, xEq μ₀), ‖DFx p - L₀‖ < η_op := by
    filter_upwards [hDFx_cont.eventually (Metric.ball_mem_nhds _ hη_op)] with p hp
    simpa [dist_eq_norm, hDFx_at₀] using hp
  have h_diff_ev : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (μ₀, xEq μ₀),
      DifferentiableAt ℝ (fun x ↦ F p.1 x) p.2 ∧ fderiv ℝ (fun x ↦ F p.1 x) p.2 = DFx p := by
    filter_upwards [hF_open.mem_nhds hmem₀] with p hp
    have hFd := (hF.contDiffAt (hF_open.mem_nhds hp)).differentiableAt (by simp)
    have hslice := hFd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact ⟨hslice.differentiableAt, hslice.fderiv⟩
  obtain ⟨r_p, hr_p, hball_p⟩ := Metric.eventually_nhds_iff.mp (h_op_ev.and h_diff_ev)
  obtain ⟨r_z, hr_z, hzero_ball⟩ := Metric.eventually_nhds_iff.mp hzero
  obtain ⟨ε, μ, T, γ, hε, hμ, hμ0, _, _, _, hsol, hamp⟩ :=
    hasPlanarHopfBifurcationAt_iff.mp hhopf
  have hμ_tendsto : Tendsto μ (𝓝[>] 0) (𝓝 μ₀) :=
    hμ0 ▸ (hμ 0 ⟨le_rfl, hε⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hε)
  have hev4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 ε :=
    eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun s hb hp ↦
      ⟨hp, by rwa [Real.dist_eq, sub_zero, abs_of_pos hp] at hb⟩⟩)
  obtain ⟨s, hs_mem, hs_μ, hs_x, hs_γ⟩ := (hev4.and
    ((hμ_tendsto.eventually (Metric.ball_mem_nhds μ₀ (lt_min (half_pos hr_p) hr_z))).and
      (((hxEq.tendsto.comp hμ_tendsto).eventually
          (Metric.ball_mem_nhds (xEq μ₀) (half_pos hr_p))).and
        (hamp (r_p / 2) (half_pos hr_p))))).exists
  have hμ_dist : dist (μ s) μ₀ < r_p :=
    (hs_μ.trans_le (min_le_left _ _)).trans_le (half_le_self hr_p.le)
  have hμ_zero : F (μ s) (xEq (μ s)) = 0 := hzero_ball (hs_μ.trans_le (min_le_right _ _))
  have hsol_s := hsol s hs_mem
  have hseg_bound : ∀ x : ℝ × ℝ, dist x (xEq μ₀) < r_p →
      ‖F (μ s) x - L₀ (x - xEq (μ s))‖ ≤ η_op * ‖x - xEq (μ s)‖ := fun x hx ↦ by
    let φ : ℝ × ℝ → ℝ × ℝ := fun y ↦ F (μ s) y - L₀ y
    have h_diff_on : ∀ y ∈ Metric.ball (xEq μ₀) r_p,
        DifferentiableWithinAt ℝ φ (Metric.ball (xEq μ₀) r_p) y ∧
          ‖fderivWithin ℝ φ (Metric.ball (xEq μ₀) r_p) y‖ ≤ η_op := fun y hy ↦ by
      have h_at := hball_p (show dist (μ s, y) (μ₀, xEq μ₀) < r_p by
        rw [Prod.dist_eq]; exact max_lt hμ_dist hy)
      have hφ_at : HasFDerivAt φ (DFx (μ s, y) - L₀) y :=
        (h_at.2.2 ▸ h_at.2.1.hasFDerivAt).sub L₀.hasFDerivAt
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, hφ_at.fderiv]
      exact ⟨hφ_at.differentiableAt.differentiableWithinAt, h_at.1.le⟩
    have hmvt := (convex_ball (xEq μ₀) r_p).norm_image_sub_le_of_norm_fderivWithin_le
      (fun y hy ↦ (h_diff_on y hy).1) (fun y hy ↦ (h_diff_on y hy).2)
      (Metric.mem_ball.mpr (lt_trans hs_x (half_lt_self hr_p))) (Metric.mem_ball.mpr hx)
    have hφ_sub : φ x - φ (xEq (μ s)) = F (μ s) x - L₀ (x - xEq (μ s)) := by
      simp [φ, hμ_zero, map_sub]; abel
    change ‖φ x - φ (xEq (μ s))‖ ≤ η_op * ‖x - xEq (μ s)‖ at hmvt
    rwa [hφ_sub] at hmvt
  let z : ℝ → ℝ × ℝ := fun t ↦ γ s t - xEq (μ s)
  let zv : ℝ → Fin 2 → ℝ := fun t ↦ ![((z t).1), ((z t).2)]
  let V : ℝ → ℝ := fun t ↦ zv t ⬝ᵥ (Matrix.mulVec Q (zv t))
  have hzv_deriv : ∀ t, HasDerivAt zv ![((F (μ s) (γ s t)).1), ((F (μ s) (γ s t)).2)] t :=
    fun t ↦ prodToFinTwo_hasDerivAt (by
      have hd := (hsol_s.hasDerivAt t).sub_const (xEq (μ s))
      simpa [z] using hd)
  have hV_deriv : ∀ t, HasDerivAt V
      (2 * M₀.trace * M₀.det * (zv t 0 ^ 2 + zv t 1 ^ 2) +
        2 * (zv t ⬝ᵥ (Matrix.mulVec Q
          ![((F (μ s) (γ s t) - L₀ (z t)).1), ((F (μ s) (γ s t) - L₀ (z t)).2)]))) t :=
    fun t ↦ by
      have hV_eq : V = fun r ↦ zv r 0 * (Q 0 0 * zv r 0 + Q 0 1 * zv r 1) +
          zv r 1 * (Q 1 0 * zv r 0 + Q 1 1 * zv r 1) := by
        ext r; simp [V, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      have hdz0 := (hasDerivAt_pi.mp (hzv_deriv t)) 0
      have hdz1 := (hasDerivAt_pi.mp (hzv_deriv t)) 1
      rw [hV_eq]
      refine ((hdz0.mul ((hdz0.const_mul (Q 0 0)).add (hdz1.const_mul (Q 0 1)))).add
        (hdz1.mul ((hdz0.const_mul (Q 1 0)).add (hdz1.const_mul (Q 1 1))))).congr_deriv ?_
      have hQt : Q 1 0 = Q 0 1 := by
        simpa [Q] using congrFun (congrFun (ODE.planarHurwitzLyapunov_transpose M₀) 0) 1
      have hlyap := ODE.planarHurwitzLyapunov_mul_add_transpose_mul M₀
      have h00 := congrFun (congrFun hlyap 0) 0
      have h01 := congrFun (congrFun hlyap 0) 1
      have h11 := congrFun (congrFun hlyap 1) 1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, ite_true, ite_false, zero_ne_one,
        mul_one, mul_zero] at h00 h01 h11
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, L₀, PaperLib.Dynamics.matToPlanarCLM_apply]
      have hz0 : (z t).1 = zv t 0 := rfl
      have hz1 : (z t).2 = zv t 1 := rfl
      simp only [Prod.fst_sub, Prod.snd_sub, hz0, hz1, Pi.add_apply]
      dsimp only [Q] at hQt ⊢; rw [hQt] at h00 h11 ⊢
      linear_combination (zv t 0 ^ 2) * h00 + (2 * zv t 0 * zv t 1) * h01 + (zv t 1 ^ 2) * h11
  have hV_nonpos : ∀ t, deriv V t ≤ -c₀ * (zv t 0 ^ 2 + zv t 1 ^ 2) := fun t ↦ by
    rw [(hV_deriv t).deriv]
    let e := F (μ s) (γ s t) - L₀ (z t)
    have h_err := hseg_bound (γ s t)
      (by rw [dist_eq_norm]; exact lt_trans (hs_γ t) (half_lt_self hr_p))
    have he1 : |e.1| ≤ ‖e‖ := by simpa [Real.norm_eq_abs] using norm_fst_le e
    have he2 : |e.2| ≤ ‖e‖ := by simpa [Real.norm_eq_abs] using norm_snd_le e
    have hz1 : |zv t 0| ≤ ‖z t‖ := by simpa [zv, Real.norm_eq_abs] using norm_fst_le (z t)
    have hz2 : |zv t 1| ≤ ‖z t‖ := by simpa [zv, Real.norm_eq_abs] using norm_snd_le (z t)
    have hnorm_sq : ‖z t‖ ^ 2 ≤ 2 * (zv t 0 ^ 2 + zv t 1 ^ 2) := by
      rw [Prod.norm_def, show max ‖(z t).1‖ ‖(z t).2‖ ^ 2 = max (zv t 0 ^ 2) (zv t 1 ^ 2) by
        simp only [zv, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases le_total |(z t).1| |(z t).2| with hle | hle
        · rw [max_eq_right hle, max_eq_right (sq_le_sq.mpr (by simpa using hle)), sq_abs]
        · rw [max_eq_left hle, max_eq_left (sq_le_sq.mpr (by simpa using hle)), sq_abs]]
      exact (max_le (le_add_of_nonneg_right (sq_nonneg _))
        (le_add_of_nonneg_left (sq_nonneg _))).trans
        (by linarith [sq_nonneg (zv t 0), sq_nonneg (zv t 1)])
    have h_row : ∀ i : Fin 2, |Q i 0 * e.1 + Q i 1 * e.2| ≤ (|Q i 0| + |Q i 1|) * ‖e‖ :=
      fun i ↦ (abs_add_le _ _).trans (by
        simpa [abs_mul, add_mul] using add_le_add
          (mul_le_mul_of_nonneg_left he1 (abs_nonneg (Q i 0)))
          (mul_le_mul_of_nonneg_left he2 (abs_nonneg (Q i 1))))
    have hQ_bound : zv t ⬝ᵥ (Matrix.mulVec Q ![e.1, e.2]) ≤ C_Q * (‖z t‖ * ‖e‖) := by
      rw [show zv t ⬝ᵥ (Matrix.mulVec Q ![e.1, e.2]) =
        zv t 0 * (Q 0 0 * e.1 + Q 0 1 * e.2) + zv t 1 * (Q 1 0 * e.1 + Q 1 1 * e.2) by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]]
      calc _ ≤ |zv t 0 * (Q 0 0 * e.1 + Q 0 1 * e.2) + zv t 1 * (Q 1 0 * e.1 + Q 1 1 * e.2)| :=
            le_abs_self _
        _ ≤ |zv t 0 * (Q 0 0 * e.1 + Q 0 1 * e.2)| + |zv t 1 * (Q 1 0 * e.1 + Q 1 1 * e.2)| :=
            abs_add_le _ _
        _ = |zv t 0| * |Q 0 0 * e.1 + Q 0 1 * e.2| + |zv t 1| * |Q 1 0 * e.1 + Q 1 1 * e.2| := by
            rw [abs_mul, abs_mul]
        _ ≤ ‖z t‖ * ((|Q 0 0| + |Q 0 1|) * ‖e‖) + ‖z t‖ * ((|Q 1 0| + |Q 1 1|) * ‖e‖) :=
            add_le_add (mul_le_mul hz1 (h_row 0) (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hz2 (h_row 1) (abs_nonneg _) (norm_nonneg _))
        _ = (|Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1|) * (‖z t‖ * ‖e‖) := by ring
        _ ≤ C_Q * (‖z t‖ * ‖e‖) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hmul : C_Q * (‖z t‖ * ‖e‖) ≤ C_Q * (η_op * ‖z t‖ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left h_err (norm_nonneg (z t))
      rw [show ‖z t‖ * (η_op * ‖z t‖) = η_op * ‖z t‖ ^ 2 by ring] at h1
      exact mul_le_mul_of_nonneg_left h1 hC_Q.le
    have h_eq1 : 2 * (C_Q * (η_op * ‖z t‖ ^ 2)) = (c₀ / 2) * ‖z t‖ ^ 2 := by
      dsimp [η_op]; field_simp [hC_Q.ne']; norm_num
    have h_eq2 : 2 * M₀.trace * M₀.det * (zv t 0 ^ 2 + zv t 1 ^ 2) =
        -2 * c₀ * (zv t 0 ^ 2 + zv t 1 ^ 2) := by dsimp [c₀]; ring
    have h_sq := mul_le_mul_of_nonneg_left hnorm_sq (half_pos hc₀_pos).le
    change 2 * M₀.trace * M₀.det * (zv t 0 ^ 2 + zv t 1 ^ 2) +
        2 * (zv t ⬝ᵥ Matrix.mulVec Q ![e.1, e.2]) ≤ -c₀ * (zv t 0 ^ 2 + zv t 1 ^ 2)
    linarith
  obtain ⟨t₁, t₂, hne⟩ := hsol_s.exists_ne
  obtain ⟨t₀, hzv_t₀⟩ : ∃ t₀, zv t₀ 0 ^ 2 + zv t₀ 1 ^ 2 > 0 := by
    by_contra hzero_all; push Not at hzero_all
    have h_const : ∀ t, γ s t = xEq (μ s) := fun t ↦ by
      have hzv_le : zv t 0 ^ 2 + zv t 1 ^ 2 ≤ 0 := hzero_all t
      have hzv0 : zv t 0 = 0 := by nlinarith [sq_nonneg (zv t 0), sq_nonneg (zv t 1)]
      have hzv1 : zv t 1 = 0 := by nlinarith [sq_nonneg (zv t 0), sq_nonneg (zv t 1)]
      exact sub_eq_zero.mp (Prod.ext hzv0 hzv1)
    exact hne ((h_const t₁).trans (h_const t₂).symm)
  have hV_anti : Antitone V := antitone_of_deriv_nonpos (fun t ↦ (hV_deriv t).differentiableAt)
    fun t ↦ (hV_nonpos t).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀_pos.le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hV_per : Function.Periodic V (T s) := fun t ↦ by simp [V, zv, z, hsol_s.periodic t]
  have hV_const : ∀ t, V t = V t₀ := fun t ↦ by
    obtain ⟨n, hn⟩ := exists_lt_nsmul hsol_s.period_pos (max t t₀ - min t t₀)
    have h_eq_min : V (min t t₀) = V (max t t₀) := le_antisymm
      ((hV_per.nsmul n (min t t₀)) ▸ hV_anti (by rw [nsmul_eq_mul] at hn ⊢; linarith))
      (hV_anti min_le_max)
    exact (le_antisymm (hV_anti (min_le_left _ _)) (h_eq_min ▸ hV_anti (le_max_left _ _))).trans
      (le_antisymm (hV_anti (min_le_right _ _)) (h_eq_min ▸ hV_anti (le_max_right _ _))).symm
  have hderiv_zero : deriv V t₀ = 0 := by
    rw [show V = fun _ ↦ V t₀ from funext hV_const]; exact deriv_const t₀ (V t₀)
  linarith [hV_nonpos t₀, mul_pos hc₀_pos hzv_t₀]

/-- **Spectral necessity for planar Hopf bifurcation**: if $F(\mu, x)$ is $C^1$ near
$(\mu_0, x_{\mathrm{eq}}(\mu_0))$, $x_{\mathrm{eq}}(\mu)$ is a continuous branch of equilibria
near $\mu_0$ with $\det DF_x(\mu_0, x_{\mathrm{eq}}(\mu_0)) > 0$, and $F$ undergoes a planar
Hopf periodic-orbit bifurcation along $x_{\mathrm{eq}}$ at $\mu_0$, then
$\mathrm{tr}\,DF_x(\mu_0, x_{\mathrm{eq}}(\mu_0)) = 0$. -/
theorem trace_eq_zero_of_hasPlanarHopfBifurcationAt {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {I : Set ℝ} {U : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ}
    (hI : IsOpen I) (hμ₀ : μ₀ ∈ I) (hU : IsOpen U) (hx₀ : xEq μ₀ ∈ U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (I ×ˢ U))
    (hxEq : ContinuousAt xEq μ₀) (hzero : ∀ᶠ μ in 𝓝 μ₀, F μ (xEq μ) = 0)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).det)
    (hhopf : HasPlanarHopfBifurcationAt F U xEq μ₀) :
    (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).trace = 0 := by
  rcases lt_trichotomy (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).trace 0 with
    htr_neg | htr_zero | htr_pos
  · exact (trace_neg_excludes_periodic hI hμ₀ hU hx₀ hF hxEq hzero hdet htr_neg hhopf).elim
  · exact htr_zero
  · exfalso
    let Fneg : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun μ x ↦ -F μ x
    have hMat_neg : PaperLib.Dynamics.planarDerivMatrix (Fneg μ₀) (xEq μ₀) =
        -PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀) := by
      have hd : DifferentiableAt ℝ (F μ₀) (xEq μ₀) :=
        (((hF.contDiffAt ((hI.prod hU).mem_nhds ⟨hμ₀, hx₀⟩)).differentiableAt
          (by simp)).hasFDerivAt.comp (xEq μ₀)
          ((hasFDerivAt_const μ₀ (xEq μ₀)).prodMk (hasFDerivAt_id _))).differentiableAt
      ext i j; fin_cases i <;> fin_cases j <;> simp [PaperLib.Dynamics.planarDerivMatrix_def, Fneg]
    have hhopf_neg : HasPlanarHopfBifurcationAt Fneg U xEq μ₀ := by
      obtain ⟨ε, μ, T, γ, hε, hμ, hμ0, hT, hT0, hγc, hsol, hamp⟩ :=
        hasPlanarHopfBifurcationAt_iff.mp hhopf
      refine hasPlanarHopfBifurcationAt_iff.mpr ⟨ε, μ, T, fun s t ↦ γ s (-t), hε, hμ, hμ0, hT, hT0,
        hγc.comp (continuousOn_fst.prodMk continuousOn_snd.neg) fun _ hp ↦ ⟨hp.1, mem_univ _⟩,
        fun s hs ↦ (hsol s hs).neg_field, fun δ hδ ↦ by
          filter_upwards [hamp δ hδ] with s hs t; exact hs (-t)⟩
    exact trace_neg_excludes_periodic hI hμ₀ hU hx₀ hF.neg hxEq
      (by filter_upwards [hzero] with μ hμ; simp [Fneg, hμ])
      (by rw [hMat_neg, Matrix.det_neg, Fintype.card_fin]; simpa using hdet)
      (by rw [hMat_neg, Matrix.trace_neg]; linarith) hhopf_neg

/-! ### 2. Poincaré–Andronov–Hopf branch existence via polar blow-up and shooting -/

private lemma two_pi_mem_Icc : (2 * Real.pi : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨Real.two_pi_pos.le, le_rfl⟩

private lemma zero_mem_Icc_two_pi : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨le_rfl, Real.two_pi_pos.le⟩

private lemma polarField_periodic_zsmul {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi))
    (k : ℤ) (θ : ℝ) : g (θ - k * (2 * Real.pi)) = g θ := by
  simpa [zsmul_eq_mul] using (hg.zsmul k (θ - k * (2 * Real.pi))).symm

private lemma polarSlope_mu_deriv_integral {G : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {Ω : Set (ℝ × (ℝ × ℝ))} (hΩ : IsOpen Ω) {μ₀ ω₀ : ℝ} (hω₀ : ω₀ ≠ 0)
    (hmem : (μ₀, (0, 0)) ∈ Ω) (hG : ContDiffAt ℝ 2 G (μ₀, (0, 0)))
    (hLin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0) :
    HasDerivAt (fun μ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), polarSlope G μ 0 θ)
      ((Real.pi / ω₀) *
        deriv (fun μ ↦
          (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace) μ₀) μ₀ := by
  obtain ⟨sG, hsG, hG_on⟩ := hG.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem hsG (hΩ.mem_nhds hmem))
  let I₀ : Set ℝ := Metric.ball μ₀ r
  have hI₀ : IsOpen I₀ := Metric.isOpen_ball
  have hμ₀_I₀ : μ₀ ∈ I₀ := Metric.mem_ball_self hr
  have hG_I₀ : ContDiffOn ℝ 2 G (I₀ ×ˢ Metric.ball ((0 : ℝ), (0 : ℝ)) r) :=
    hG_on.mono fun p hp ↦ (hball (show dist p (μ₀, ((0 : ℝ), (0 : ℝ))) < r by
      rw [Prod.dist_eq]; exact max_lt hp.1 hp.2)).1
  let J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun μ ↦
    PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)
  have hDF_smooth := hG_I₀.fderiv_of_isOpen (hI₀.prod Metric.isOpen_ball) (m := 1) (by norm_num)
  let DG₀ : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun μ ↦
    (fderiv ℝ G (μ, (0, 0))).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  have hDG₀_smooth : ContDiffOn ℝ 1 DG₀ I₀ :=
    (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).contDiff.comp_contDiffOn
      (hDF_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
        fun μ hμ ↦ ⟨hμ, Metric.mem_ball_self hr⟩))
  have hDG₀_eq : ∀ μ ∈ I₀, fderiv ℝ (fun y ↦ G (μ, y)) (0, 0) = DG₀ μ := fun μ hμ ↦ by
    have hd : DifferentiableAt ℝ G (μ, (0, 0)) :=
      (hG_I₀.contDiffAt ((hI₀.prod Metric.isOpen_ball).mem_nhds
        ⟨hμ, Metric.mem_ball_self hr⟩)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp (0, 0) (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ (0, 0))).fderiv
  have hJ_ent : ∀ i j : Fin 2, ContDiffOn ℝ 1 (fun μ ↦ J μ i j) I₀ := fun i j ↦ by
    let v : ℝ × ℝ := if j = 0 then (1, 0) else (0, 1)
    let p : (ℝ × ℝ) →L[ℝ] ℝ :=
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
    have h1 := p.contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).contDiff.comp_contDiffOn hDG₀_smooth)
    refine h1.congr fun μ hμ ↦ ?_
    simp only [J, PaperLib.Dynamics.planarDerivMatrix_def, hDG₀_eq μ hμ]
    fin_cases i <;> fin_cases j <;> rfl
  have hJ_diff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun μ ↦ J μ i j) μ₀ := fun i j ↦
    ((hJ_ent i j).contDiffAt (hI₀.mem_nhds hμ₀_I₀)).differentiableAt (by simp)
  have htr_eq : deriv (fun μ ↦ (J μ).trace) μ₀ =
      deriv (fun μ ↦ J μ 0 0) μ₀ + deriv (fun μ ↦ J μ 1 1) μ₀ :=
    (by simpa [Matrix.trace_fin_two] using
      ((hJ_diff 0 0).hasDerivAt).fun_add ((hJ_diff 1 1).hasDerivAt) :
      HasDerivAt (fun μ ↦ (J μ).trace) _ μ₀).deriv
  let g_ang : ℝ → ℝ → ℝ := fun μ θ ↦
    -Real.sin θ * (J μ 0 0 * Real.cos θ + J μ 0 1 * Real.sin θ) +
      Real.cos θ * (J μ 1 0 * Real.cos θ + J μ 1 1 * Real.sin θ)
  let g_rad : ℝ → ℝ → ℝ := fun μ θ ↦
    Real.cos θ * (J μ 0 0 * Real.cos θ + J μ 0 1 * Real.sin θ) +
      Real.sin θ * (J μ 1 0 * Real.cos θ + J μ 1 1 * Real.sin θ)
  have h_eval : ∀ μ ∈ I₀, ∀ θ, polarSlope G μ 0 θ = g_rad μ θ / g_ang μ θ := fun μ hμ θ ↦ by
    have hd : DifferentiableAt ℝ G (μ, (0, 0)) :=
      (hG_I₀.contDiffAt ((hI₀.prod Metric.isOpen_ball).mem_nhds
        ⟨hμ, Metric.mem_ball_self hr⟩)).differentiableAt (by simp)
    rw [polarSlope_apply, polarRadialVel_apply, polarAngularVel_apply,
      polarDividedField_zero_right hd θ]
  have hJ_prod (i j : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ J p.1 i j) (I₀ ×ˢ univ) :=
    (hJ_ent i j).comp contDiffOn_fst fun _ hp ↦ hp.1
  have hang_smooth : ContDiffOn ℝ 1 (Function.uncurry g_ang) (I₀ ×ˢ univ) :=
    (contDiffOn_snd.sin.neg.mul ((hJ_prod 0 0).mul contDiffOn_snd.cos |>.add
      ((hJ_prod 0 1).mul contDiffOn_snd.sin))).add
      (contDiffOn_snd.cos.mul ((hJ_prod 1 0).mul contDiffOn_snd.cos |>.add
        ((hJ_prod 1 1).mul contDiffOn_snd.sin)))
  have hrad_smooth : ContDiffOn ℝ 1 (Function.uncurry g_rad) (I₀ ×ˢ univ) :=
    (contDiffOn_snd.cos.mul ((hJ_prod 0 0).mul contDiffOn_snd.cos |>.add
      ((hJ_prod 0 1).mul contDiffOn_snd.sin))).add
      (contDiffOn_snd.sin.mul ((hJ_prod 1 0).mul contDiffOn_snd.cos |>.add
        ((hJ_prod 1 1).mul contDiffOn_snd.sin)))
  have hang_at_mu0 : ∀ θ, g_ang μ₀ θ = ω₀ := fun θ ↦ by
    have h0 := polarSlope_zero_center (hG.differentiableAt (by simp)) hLin θ
    rw [polarAngularVel_apply, polarDividedField_zero_right (hG.differentiableAt (by simp)) θ] at h0
    exact h0.1
  have hrad_at_mu0 : ∀ θ, g_rad μ₀ θ = 0 := fun θ ↦ by
    have h0 := polarSlope_zero_center (hG.differentiableAt (by simp)) hLin θ
    rw [polarRadialVel_apply, polarDividedField_zero_right (hG.differentiableAt (by simp)) θ] at h0
    exact h0.2.1
  have hn_open : IsOpen ((I₀ ×ˢ univ) ∩ (Function.uncurry g_ang) ⁻¹' {x | x ≠ 0}) :=
    hang_smooth.continuousOn.isOpen_inter_preimage (hI₀.prod isOpen_univ) isOpen_ne
  obtain ⟨u, v, hu_open, -, hμ₀_u, hIcc_v, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hn_open
      (show ({μ₀} : Set ℝ) ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ _ by
        rintro ⟨μ, θ⟩ ⟨hμeq, _⟩; rw [mem_singleton_iff] at hμeq; subst hμeq
        exact ⟨⟨hμ₀_I₀, mem_univ θ⟩, by simp [hang_at_mu0 θ, hω₀]⟩)
  let f_sl : ℝ → ℝ → ℝ := fun μ θ ↦ g_rad μ θ / g_ang μ θ
  have hf_sl_smooth : ContDiffOn ℝ 1 (Function.uncurry f_sl) (u ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    let hs := fun _ hp ↦ (huv ⟨hp.1, hIcc_v hp.2⟩).1
    (hrad_smooth.mono hs).div (hang_smooth.mono hs) fun _ hp ↦ (huv ⟨hp.1, hIcc_v hp.2⟩).2
  have hF_int := hasFDerivAt_integral_of_contDiffOn (hu_open.mem_nhds (hμ₀_u rfl)) isCompact_Icc
    (by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.mul_ne_top (by simp) (by simp))
    Ioc_subset_Icc_self hf_sl_smooth
  let d00 := deriv (fun μ ↦ J μ 0 0) μ₀
  let d01 := deriv (fun μ ↦ J μ 0 1) μ₀
  let d10 := deriv (fun μ ↦ J μ 1 0) μ₀
  let d11 := deriv (fun μ ↦ J μ 1 1) μ₀
  let dg : ℝ → ℝ := fun θ ↦
    (Real.cos θ * (d00 * Real.cos θ + d01 * Real.sin θ) +
      Real.sin θ * (d10 * Real.cos θ + d11 * Real.sin θ)) / ω₀
  have h_pt_deriv : ∀ θ, HasDerivAt (fun μ ↦ f_sl μ θ) (dg θ) μ₀ := fun θ ↦ by
    have hgrad : HasDerivAt (fun μ ↦ g_rad μ θ)
        (Real.cos θ * (d00 * Real.cos θ + d01 * Real.sin θ) +
          Real.sin θ * (d10 * Real.cos θ + d11 * Real.sin θ)) μ₀ :=
      ((((hJ_diff 0 0).hasDerivAt.mul_const (Real.cos θ)).fun_add
        ((hJ_diff 0 1).hasDerivAt.mul_const (Real.sin θ))).const_mul (Real.cos θ)).fun_add
        ((((hJ_diff 1 0).hasDerivAt.mul_const (Real.cos θ)).fun_add
          ((hJ_diff 1 1).hasDerivAt.mul_const (Real.sin θ))).const_mul (Real.sin θ))
    have hgang : HasDerivAt (fun μ ↦ g_ang μ θ)
        (-Real.sin θ * (d00 * Real.cos θ + d01 * Real.sin θ) +
          Real.cos θ * (d10 * Real.cos θ + d11 * Real.sin θ)) μ₀ :=
      ((((hJ_diff 0 0).hasDerivAt.mul_const (Real.cos θ)).fun_add
        ((hJ_diff 0 1).hasDerivAt.mul_const (Real.sin θ))).const_mul (-Real.sin θ)).fun_add
        ((((hJ_diff 1 0).hasDerivAt.mul_const (Real.cos θ)).fun_add
          ((hJ_diff 1 1).hasDerivAt.mul_const (Real.sin θ))).const_mul (Real.cos θ))
    refine (hgrad.div hgang (by simpa [hang_at_mu0 θ] using hω₀)).congr_deriv ?_
    rw [hrad_at_mu0 θ, hang_at_mu0 θ, zero_mul, sub_zero, sq, mul_div_mul_right _ _ hω₀]
  have hf_fderiv_eq : (fun θ ↦ fderiv ℝ (fun μ ↦ f_sl μ θ) μ₀) =
      fun θ ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (dg θ) :=
    funext fun θ ↦ (h_pt_deriv θ).hasFDerivAt.fderiv
  have hf_fderiv_int : MeasureTheory.Integrable (fun θ ↦ fderiv ℝ (fun μ ↦ f_sl μ θ) μ₀)
      (MeasureTheory.volume.restrict (Ioc 0 (2 * Real.pi))) := by
    rw [hf_fderiv_eq]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
      (by dsimp [dg]; fun_prop : Continuous dg)).integrableOn_Ioc
  have h_deriv_int : HasDerivAt (fun μ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f_sl μ θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), dg θ) μ₀ := by
    have h1 := hF_int.hasDerivAt
    rw [ContinuousLinearMap.integral_apply hf_fderiv_int (1 : ℝ),
      show (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (fderiv ℝ (fun μ ↦ f_sl μ θ) μ₀) 1) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), dg θ from by
          rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
          change (fderiv ℝ (fun μ ↦ f_sl μ θ) μ₀) 1 = dg θ
          rw [congrFun hf_fderiv_eq θ]; simp] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hu_open.mem_nhds (hμ₀_u rfl)] with μ _
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hfinal := h_deriv_int.congr_of_eventuallyEq (by
    filter_upwards [(hu_open.inter hI₀).mem_nhds ⟨hμ₀_u rfl, hμ₀_I₀⟩] with μ ⟨_, hμ_I₀⟩
    exact intervalIntegral.integral_congr fun θ _ ↦ h_eval μ hμ_I₀ θ)
  refine hfinal.congr_deriv ?_
  have hc2 : IntervalIntegrable (fun θ ↦ (d00 / ω₀) * Real.cos θ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hsc : IntervalIntegrable (fun θ ↦ ((d01 + d10) / ω₀) * (Real.sin θ * Real.cos θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable 0
      (2 * Real.pi)
  have hs2 : IntervalIntegrable (fun θ ↦ (d11 / ω₀) * Real.sin θ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  rw [show dg = fun θ ↦ (d00 / ω₀) * Real.cos θ ^ 2 +
      ((d01 + d10) / ω₀) * (Real.sin θ * Real.cos θ) + (d11 / ω₀) * Real.sin θ ^ 2 from
      funext fun θ ↦ by dsimp [dg]; ring,
    intervalIntegral.integral_add (hc2.add hsc) hs2, intervalIntegral.integral_add hc2 hsc,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_mul_cos₁, integral_sin_sq,
    Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, htr_eq]
  change (d00 / ω₀) * ((1 * 0 - 1 * 0 + 2 * Real.pi - 0) / 2) +
      ((d01 + d10) / ω₀) * ((0 ^ 2 - 0 ^ 2) / 2) +
      (d11 / ω₀) * ((0 * 1 - 0 * 1 + 2 * Real.pi - 0) / 2) =
    Real.pi / ω₀ * (d00 + d11)
  ring

private lemma polar_tube_of_open {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {Ω : Set (ℝ × (ℝ × ℝ))}
    (hΩ : IsOpen Ω) {μ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀) (hmem : (μ₀, (0, 0)) ∈ Ω)
    (hG : ContDiffOn ℝ 2 G Ω)
    (hLin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0) :
    ∃ (η δ : ℝ), 0 < η ∧ 0 < δ ∧
      (Ioo (μ₀ - η) (μ₀ + η) ×ˢ Metric.ball (0 : ℝ × ℝ) δ ⊆ Ω) ∧
      (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ r ∈ Ioo (-δ) δ, ∀ θ : ℝ,
        (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ Ω ∧
          ω₀ / 2 < polarAngularVel G μ r θ) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ (μ₀, (0, 0)) hmem
  have hmaps0 : ∀ μ ∈ Metric.ball μ₀ r₀, ∀ r ∈ Ioo (-r₀) r₀, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈
        Metric.ball μ₀ r₀ ×ˢ Metric.ball ((0 : ℝ), (0 : ℝ)) r₀ := fun μ hμ r hr θ ↦ ⟨hμ, by
    rw [Metric.mem_ball, dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero,
      Prod.norm_def]
    refine max_lt ?_ ?_ <;> rw [Real.norm_eq_abs, abs_mul]
    · exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)).trans_lt
        (by rw [mul_one, abs_lt]; exact hr)
    · exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg r)).trans_lt
        (by rw [mul_one, abs_lt]; exact hr)⟩
  have hG_ball : ContDiffOn ℝ ((1 : ℕ∞) + 1 : ℕ∞) G
      (Metric.ball μ₀ r₀ ×ˢ Metric.ball ((0 : ℝ), (0 : ℝ)) r₀) := by
    rw [one_add_one_eq_two]
    exact hG.mono fun p hp ↦ hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1 hp.2)
  have hdiv_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ polarDividedField G q.1.1 q.2 q.1.2)
      ((Metric.ball μ₀ r₀ ×ˢ univ) ×ˢ Ioo (-r₀) r₀) :=
    (contDiffOn_polarDividedField (n := 1) Metric.isOpen_ball hmaps0 hG_ball).continuousOn
  have hang_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ polarAngularVel G p.1.1 p.1.2 p.2)
      ((Metric.ball μ₀ r₀ ×ˢ Ioo (-r₀) r₀) ×ˢ univ) := by
    have hperm : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ polarDividedField G p.1.1 p.1.2 p.2)
        ((Metric.ball μ₀ r₀ ×ˢ Ioo (-r₀) r₀) ×ˢ univ) :=
      hdiv_cont.comp
        ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd).continuousOn
        fun _ hp ↦ ⟨⟨hp.1.1, mem_univ _⟩, hp.1.2⟩
    have h1 := ((Real.continuous_sin.comp continuous_snd).neg.continuousOn.mul hperm.fst).add
      ((Real.continuous_cos.comp continuous_snd).continuousOn.mul hperm.snd)
    exact h1.congr fun p _ ↦ polarAngularVel_apply G p.1.1 p.1.2 p.2
  have hA_open : IsOpen (((Metric.ball μ₀ r₀ ×ˢ Ioo (-r₀) r₀) ×ˢ univ) ∩
      (fun p : (ℝ × ℝ) × ℝ ↦ polarAngularVel G p.1.1 p.1.2 p.2) ⁻¹' Ioi (ω₀ / 2)) :=
    hang_cont.isOpen_inter_preimage ((Metric.isOpen_ball.prod isOpen_Ioo).prod isOpen_univ)
      isOpen_Ioi
  have hsub : ({(μ₀, (0 : ℝ))} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆
      ((Metric.ball μ₀ r₀ ×ˢ Ioo (-r₀) r₀) ×ˢ univ) ∩
      (fun p : (ℝ × ℝ) × ℝ ↦ polarAngularVel G p.1.1 p.1.2 p.2) ⁻¹' Ioi (ω₀ / 2) := by
    rintro ⟨p, θ⟩ ⟨hp, _⟩
    rw [mem_singleton_iff] at hp; dsimp at hp; rw [hp]
    refine ⟨⟨⟨Metric.mem_ball_self hr₀, mem_Ioo.mpr ⟨neg_lt_zero.mpr hr₀, hr₀⟩⟩, mem_univ θ⟩, ?_⟩
    have h0 := polarSlope_zero_center
      ((hG.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)) hLin θ
    change ω₀ / 2 < polarAngularVel G μ₀ 0 θ
    rw [h0.1]; linarith
  obtain ⟨u, v, hu_open, -, hμ0_u, hIcc_v, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hA_open hsub
  obtain ⟨η, hη, hη_ball⟩ := Metric.isOpen_iff.mp hu_open (μ₀, 0) (hμ0_u rfl)
  let m := min η r₀
  refine ⟨m, m, lt_min hη hr₀, lt_min hη hr₀, ?_, fun μ hμ r hr θ ↦ ?_⟩
  · rintro ⟨μ, y⟩ ⟨hμ, hy⟩
    refine hball (Metric.mem_ball.mpr (Prod.dist_eq.trans_lt (max_lt ?_ ?_)))
    · change dist μ μ₀ < r₀
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hμ.1, min_le_right η r₀], by linarith [hμ.2, min_le_right η r₀]⟩
    · change dist y (0, 0) < r₀
      have hy' : dist y (0, 0) < min η r₀ := Metric.mem_ball.mp hy
      exact lt_of_lt_of_le hy' (min_le_right η r₀)
  · have hmr : m ≤ r₀ := min_le_right η r₀
    have hmη : m ≤ η := min_le_left η r₀
    have hμ_ball : μ ∈ Metric.ball μ₀ r₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
    have hr_Ioo : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨hball (by
      have hmp := hmaps0 μ hμ_ball r hr_Ioo θ
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hmp.1 hmp.2), ?_⟩
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    have hθ'_mem : θ - k * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨Int.sub_floor_div_mul_nonneg θ Real.two_pi_pos,
        (Int.sub_floor_div_mul_lt θ Real.two_pi_pos).le⟩
    have hur : (μ, r) ∈ u := hη_ball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      dsimp only
      exact max_lt (abs_lt.mpr ⟨by linarith [hμ.1], by linarith [hμ.2]⟩)
        (abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩))
    have hmem_uv : ((μ, r), θ - k * (2 * Real.pi)) ∈ u ×ˢ v :=
      Set.mk_mem_prod hur (hIcc_v hθ'_mem)
    have hang_θ' : ω₀ / 2 < polarAngularVel G μ r (θ - k * (2 * Real.pi)) := (huv hmem_uv).2
    rw [← polarField_periodic_zsmul (polarAngularVel_periodic (G := G) μ r) k θ]
    exact hang_θ'

private lemma polarShooting_contDiffOn {G : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {I₀ : Set ℝ} {δ : ℝ} {k : ℕ∞} (hI₀ : IsOpen I₀)
    (hslope : ContDiffOn ℝ (k + 1 : ℕ∞)
      (fun p : (ℝ × ℝ) × ℝ ↦ polarSlope G p.1.1 p.2 p.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ)) :
    let K := Icc (0 : ℝ) (2 * Real.pi)
    let Ψ : (ℝ × ℝ) × C(K, ℝ) → C(K, ℝ) := fun ((s, μ), ρ) ↦
      ρ - ContinuousMap.intervalIntegralOperator 0 (2 * Real.pi) Real.two_pi_pos.le
        (ContinuousMap.mkD
          (fun θ : K ↦ polarSlope G μ (s * Real.exp (ρ θ)) (θ : ℝ)) 0)
    (∀ η' > 0, η' * Real.exp 1 < δ →
      ContDiffOn ℝ (k : ℕ∞ω) Ψ
        ((Ioo (-η') η' ×ˢ I₀) ×ˢ Metric.ball (0 : C(K, ℝ)) 1)) ∧
      (∀ μ₀ ∈ I₀, HasFDerivAt (fun ρ : C(K, ℝ) ↦ Ψ ((0, μ₀), ρ))
        (ContinuousLinearMap.id ℝ C(K, ℝ)) 0) := by
  intro K Ψ
  refine ⟨fun η' hη' hη'_bd ↦ ?_, fun μ₀ _ ↦ ?_⟩
  · let E := (ℝ × ℝ) × C(K, ℝ)
    let f : ((ℝ × ℝ) × ℝ) → ℝ := fun q ↦ polarSlope G q.1.1 q.2 q.1.2
    let liftArg : E → C(K, (ℝ × ℝ) × ℝ) := fun p ↦
      ⟨fun θ : K ↦ ((p.1.2, (θ : ℝ)), p.1.1 * Real.exp (p.2 θ)),
        (continuous_const.prodMk continuous_subtype_val).prodMk
          (continuous_const.mul (Real.continuous_exp.comp p.2.continuous))⟩
    have hl_smooth : ContDiff ℝ (k : ℕ∞ω) liftArg := by
      rw [contDiff_iff_contDiffAt]; intro p
      have h_inner : ContDiffAt ℝ (k : ℕ∞ω)
          (fun q : E ↦ ContinuousMap.mkD (fun θ : K ↦ q.1.1 * Real.exp (q.2 θ)) 0) p := by
        have hexp := ContinuousMap.contDiffAt_mkD_comp (𝕜 := ℝ) (E := ℝ) (F := ℝ) k isOpen_univ
          Real.contDiff_exp.contDiffOn (fun _ ↦ trivial) (0 : C(K, ℝ)) (g := p.2)
        have hsm : ContDiffAt ℝ (k : ℕ∞ω) (fun q : ℝ × C(K, ℝ) ↦ q.1 • q.2)
            (p.1.1, ContinuousMap.mkD (fun θ : K ↦ Real.exp (p.2 θ)) 0) :=
          contDiffAt_fst.smul contDiffAt_snd
        refine (hsm.comp p
          (contDiffAt_fst.fst.prodMk (hexp.comp p contDiffAt_snd))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q ↦ ?_)
        ext θ
        have hc1 : Continuous (fun θ : K ↦ q.1.1 * Real.exp (q.2 θ)) :=
          continuous_const.mul (Real.continuous_exp.comp q.2.continuous)
        have hc2 : Continuous (fun θ : K ↦ Real.exp (q.2 θ)) :=
          Real.continuous_exp.comp q.2.continuous
        change (ContinuousMap.mkD (fun θ : K ↦ q.1.1 * Real.exp (q.2 θ)) 0) θ =
          q.1.1 * (ContinuousMap.mkD (fun θ : K ↦ Real.exp (q.2 θ)) 0) θ
        rw [ContinuousMap.mkD_apply_of_continuous hc1, ContinuousMap.mkD_apply_of_continuous hc2]
      let c₀ : C(K, (ℝ × ℝ) × ℝ) := ⟨fun θ : K ↦ ((0, (θ : ℝ)), 0),
        (continuous_const.prodMk continuous_subtype_val).prodMk continuous_const⟩
      let Lmu : ℝ →L[ℝ] C(K, (ℝ × ℝ) × ℝ) :=
        { toFun := fun μ ↦ ⟨fun _ ↦ ((μ, 0), 0), continuous_const⟩
          map_add' := fun a b ↦ by ext <;> simp
          map_smul' := fun c a ↦ by ext <;> simp
          cont := continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
            ⟨ε, hε, fun y hy ↦ (ContinuousMap.dist_lt_iff hε).mpr fun _ ↦ by
              simpa [Prod.dist_eq, Real.dist_eq] using hy⟩ }
      let Lr : C(K, ℝ) →L[ℝ] C(K, (ℝ × ℝ) × ℝ) :=
        { toFun := fun g ↦ ⟨fun θ ↦ ((0, 0), g θ), continuous_const.prodMk g.continuous⟩
          map_add' := fun a b ↦ by ext <;> simp
          map_smul' := fun c a ↦ by ext <;> simp
          cont := continuous_iff_continuousAt.mpr fun g ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
            ⟨ε, hε, fun h hh ↦ (ContinuousMap.dist_lt_iff hε).mpr fun θ ↦ by
              simpa [Prod.dist_eq, dist_self] using (ContinuousMap.dist_lt_iff hε).mp hh θ⟩ }
      have hdecomp : liftArg = fun q : E ↦
          c₀ + Lmu q.1.2 + Lr (ContinuousMap.mkD (fun θ : K ↦ q.1.1 * Real.exp (q.2 θ)) 0) := by
        ext q θ
        · simp [liftArg, c₀, Lmu, Lr]
        · simp [liftArg, c₀, Lmu, Lr]
        · simp only [liftArg, ContinuousMap.coe_mk, ContinuousMap.add_apply, Prod.snd_add, c₀,
            Lmu, Lr, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, zero_add]
          exact (ContinuousMap.mkD_apply_of_continuous
            (continuous_const.mul (Real.continuous_exp.comp q.2.continuous))).symm
      rw [hdecomp]
      exact (contDiffAt_const.add (Lmu.contDiff.comp_contDiffAt p contDiffAt_fst.snd)).add
        (Lr.contDiff.comp_contDiffAt p h_inner)
    have hcomp_smooth : ContDiffOn ℝ (k : ℕ∞ω)
        (fun p : E ↦ ContinuousMap.mkD (fun θ : K ↦ f (liftArg p θ)) 0)
        ((Ioo (-η') η' ×ˢ I₀) ×ˢ Metric.ball (0 : C(K, ℝ)) 1) := by
      intro p hp
      have hp_in : ∀ θ : K, liftArg p θ ∈ ((I₀ ×ˢ univ) ×ˢ Ioo (-δ) δ) := fun θ ↦ by
        refine ⟨⟨hp.1.2, mem_univ _⟩, ?_⟩
        have hρ_bd : |p.2 θ| < 1 := by
          have := Metric.mem_ball.mp hp.2; rw [dist_zero_right] at this
          exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm p.2 θ) this
        have hprod : |p.1.1 * Real.exp (p.2 θ)| < δ := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |p.1.1| * Real.exp (p.2 θ) ≤ η' * Real.exp 1 :=
                mul_le_mul (abs_lt.mpr hp.1.1).le (Real.exp_lt_exp.mpr (abs_lt.mp hρ_bd).2).le
                  (Real.exp_pos _).le hη'.le
            _ < δ := hη'_bd
        exact abs_lt.mp hprod
      have hpost : ContDiffAt ℝ (k : ℕ∞ω)
          (fun h : C(K, (ℝ × ℝ) × ℝ) ↦ ContinuousMap.mkD (fun θ : K ↦ f (h θ)) 0) (liftArg p) :=
        ContinuousMap.contDiffAt_mkD_comp (𝕜 := ℝ) (E := (ℝ × ℝ) × ℝ) (F := ℝ) k
          ((hI₀.prod isOpen_univ).prod isOpen_Ioo)
          (hslope.of_le (by exact_mod_cast le_self_add)) hp_in 0
      exact (hpost.comp p (hl_smooth.contDiffAt)).contDiffWithinAt
    let L_int := ContinuousMap.intervalIntegralOperator (E := ℝ) 0 (2 * Real.pi) Real.two_pi_pos.le
    have hΨ_eq : Ψ = fun p : E ↦
        p.2 - L_int (ContinuousMap.mkD (fun θ : K ↦ f (liftArg p θ)) 0) := rfl
    rw [hΨ_eq]
    exact contDiffOn_snd.sub (L_int.contDiff.comp_contDiffOn hcomp_smooth)
  · let L_int := ContinuousMap.intervalIntegralOperator (E := ℝ) 0 (2 * Real.pi) Real.two_pi_pos.le
    let c₀ : C(K, ℝ) :=
      L_int (ContinuousMap.mkD (fun θ : K ↦ polarSlope G μ₀ 0 (θ : ℝ)) 0)
    have hconst : (fun ρ : C(K, ℝ) ↦ Ψ ((0, μ₀), ρ)) = fun ρ ↦ ρ - c₀ :=
      funext fun ρ ↦ by simp [Ψ, L_int, c₀]
    rw [hconst]
    simpa using (hasFDerivAt_id (0 : C(K, ℝ))).sub_const c₀

/-- **Planar Poincaré–Andronov–Hopf bifurcation in skew-symmetric normal form**: under
$C^{k+2}$ regularity ($1 \le k$), equilibrium $G(\mu, 0) = 0$ near $\mu_0$, canonical linear part
$\begin{pmatrix} 0 & -\omega_0 \\ \omega_0 & 0 \end{pmatrix}$ ($\omega_0 > 0$), and
transversality $\frac{d}{d\mu}\mathrm{tr}\,D_y G(\mu, 0)|_{\mu_0} \neq 0$, there exist $C^k$
parameter, period, and polar-amplitude curves $(\mu, T, \rho)$ and a continuous family of
non-constant $T(s)$-periodic solutions $\gamma(s, \cdot)$ satisfying `HasPlanarHopfBifurcationAt`.
-/
theorem exists_planarHopf_branch_canonical {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {Ω : Set (ℝ × (ℝ × ℝ))}
    {μ₀ ω₀ : ℝ} {k : ℕ∞} (hk : 1 ≤ k) (hΩ : IsOpen Ω) (hmem : (μ₀, (0, 0)) ∈ Ω)
    (hG : ContDiffOn ℝ (k + 2 : ℕ∞) G Ω) (hzero : ∀ᶠ μ in 𝓝 μ₀, G (μ, (0, 0)) = (0, 0))
    (hω₀ : 0 < ω₀)
    (hLin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0)
    (htrans : deriv
      (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace) μ₀ ≠ 0) :
    ∃ (ε : ℝ) (μ T : ℝ → ℝ) (ρ : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ))
      (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε ∧
      ContDiffOn ℝ k μ (Ioo (-ε) ε) ∧ μ 0 = μ₀ ∧
      ContDiffOn ℝ k T (Ioo (-ε) ε) ∧ T 0 = 2 * Real.pi / ω₀ ∧
      ContDiffOn ℝ k ρ (Ioo (-ε) ε) ∧ ρ 0 = 0 ∧
      ContinuousOn (Function.uncurry γ) (Ioo 0 ε ×ˢ univ) ∧
      (∀ s ∈ Ioo (-ε) ε,
        ρ s ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ = 0 ∧
        ρ s ⟨2 * Real.pi, ⟨Real.two_pi_pos.le, le_rfl⟩⟩ = 0 ∧
        ∀ θ (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)),
          (μ s, (s * Real.exp (ρ s ⟨θ, hθ⟩) * Real.cos θ,
            s * Real.exp (ρ s ⟨θ, hθ⟩) * Real.sin θ)) ∈ Ω ∧
          ρ s ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ,
            polarSlope G (μ s)
              (s * Real.exp (ρ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ) ∧
      (∀ s ∈ Ioo 0 ε,
        γ s 0 = (s, 0) ∧
        (∀ t, (μ s, γ s t) ∈ Ω) ∧
        IsNonconstantPeriodicSol (fun y ↦ G (μ s, y)) {y | (μ s, y) ∈ Ω} (T s) (γ s)) ∧
      (∀ {I : Set ℝ} {U : Set (ℝ × ℝ)}, IsOpen I → μ₀ ∈ I → IsOpen U → (0, 0) ∈ U →
        I ×ˢ U ⊆ Ω → HasPlanarHopfBifurcationAt (fun μ y ↦ G (μ, y)) U (fun _ ↦ (0, 0)) μ₀) := by
  have hk_ne0 : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
  have hk2_ge : (2 : ℕ∞ω) ≤ ((k + 2 : ℕ∞) : ℕ∞ω) :=
    (show (2 : ℕ∞ω) ≤ ((2 : ℕ∞) : ℕ∞ω) from by decide).trans
      (WithTop.coe_le_coe.mpr le_add_self)
  have hG2 : ContDiffOn ℝ 2 G Ω := hG.of_le hk2_ge
  obtain ⟨η₁, δ₁, hη₁, hδ₁, hΩ_sub1, htube⟩ := polar_tube_of_open hΩ hω₀ hmem hG2 hLin
  obtain ⟨r_z, hr_z, hzero_ball⟩ := Metric.eventually_nhds_iff.mp hzero
  let η₂ : ℝ := min η₁ r_z
  have hη₂ : 0 < η₂ := lt_min hη₁ hr_z
  let I₀ : Set ℝ := Ioo (μ₀ - η₂) (μ₀ + η₂)
  have hI₀ : IsOpen I₀ := isOpen_Ioo
  have hμ₀_I₀ : μ₀ ∈ I₀ := ⟨by linarith, by linarith⟩
  have hI₀_sub : I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁ ⊆ Ω := fun p hp ↦
    hΩ_sub1 ⟨⟨by linarith [hp.1.1, min_le_left η₁ r_z],
      by linarith [hp.1.2, min_le_left η₁ r_z]⟩, hp.2⟩
  have hI₀_tube : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ₁) δ₁, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ Ω ∧ ω₀ / 2 < polarAngularVel G μ r θ :=
    fun μ hμ r hr θ ↦ htube μ ⟨by linarith [hμ.1, min_le_left η₁ r_z],
      by linarith [hμ.2, min_le_left η₁ r_z]⟩ r hr θ
  have hG_k1 : ContDiffOn ℝ ((k + 1 : ℕ∞) + 1 : ℕ∞) G Ω := by
    have heq : (k + 1 : ℕ∞) + 1 = k + 2 := by rw [add_assoc, one_add_one_eq_two]
    simpa [heq] using hG
  have hG_I₀ : ContDiffOn ℝ ((k + 1 : ℕ∞) + 1 : ℕ∞) G (I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁) :=
    hG_k1.mono hI₀_sub
  have hmaps0 : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ₁) δ₁, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁ :=
    fun μ hμ r hr θ ↦ ⟨hμ, Metric.mem_ball.mpr (by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_cos_le_one θ)).trans_lt (abs_lt.mpr hr))
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_sin_le_one θ)).trans_lt (abs_lt.mpr hr)))⟩
  have hslope_smooth : ContDiffOn ℝ (k + 1 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ polarSlope G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ₁) δ₁) :=
    contDiffOn_polarSlope hI₀ hmaps0
      (fun μ hμ r hr θ ↦ by linarith [(hI₀_tube μ hμ r hr θ).2]) hG_I₀
  let K : Set ℝ := Icc (0 : ℝ) (2 * Real.pi)
  let L_int := ContinuousMap.intervalIntegralOperator (E := ℝ) 0 (2 * Real.pi) Real.two_pi_pos.le
  let Ψ : (ℝ × ℝ) × C(K, ℝ) → C(K, ℝ) := fun ((s, μ), ρ) ↦
    ρ - L_int (ContinuousMap.mkD
      (fun θ : K ↦ polarSlope G μ (s * Real.exp (ρ θ)) (θ : ℝ)) 0)
  obtain ⟨hΨ_smooth, hΨ_deriv⟩ := polarShooting_contDiffOn hI₀ hslope_smooth
  let η' : ℝ := (δ₁ / 2) / Real.exp 1
  have hη' : 0 < η' := div_pos (half_pos hδ₁) (Real.exp_pos 1)
  have hη'_bd : η' * Real.exp 1 < δ₁ := by
    dsimp [η']; rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne']; exact half_lt_self hδ₁
  let DΨ := (Ioo (-η') η' ×ˢ I₀) ×ˢ Metric.ball (0 : C(K, ℝ)) 1
  have hDΨ_open : IsOpen DΨ := (isOpen_Ioo.prod hI₀).prod Metric.isOpen_ball
  have hΨ_on := hΨ_smooth η' hη' hη'_bd
  have h0_in_DΨ : ((0, μ₀), (0 : C(K, ℝ))) ∈ DΨ :=
    ⟨⟨⟨neg_lt_zero.mpr hη', hη'⟩, hμ₀_I₀⟩, Metric.mem_ball_self zero_lt_one⟩
  have hΨ_at : ContDiffAt ℝ (k : ℕ∞ω) Ψ ((0, μ₀), (0 : C(K, ℝ))) :=
    hΨ_on.contDiffAt (hDΨ_open.mem_nhds h0_in_DΨ)
  have hinv_DΨ : (fderiv ℝ Ψ ((0, μ₀), (0 : C(K, ℝ))) ∘SL
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(K, ℝ)).IsInvertible := by
    have hslice := (hΨ_at.differentiableAt hk_ne0).hasFDerivAt.comp (0 : C(K, ℝ))
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0, μ₀) (0 : C(K, ℝ)))
    have hid : fderiv ℝ Ψ ((0, μ₀), (0 : C(K, ℝ))) ∘SL
        ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(K, ℝ) = ContinuousLinearMap.id ℝ C(K, ℝ) := by
      rw [← hslice.fderiv]; exact (hΨ_deriv μ₀ hμ₀_I₀).fderiv
    rw [hid]
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (ContinuousLinearMap.id_comp _) (ContinuousLinearMap.id_comp _)
  obtain ⟨U₁, hU₁_open, h0μ₀_U₁, hρ₁_smooth⟩ :=
    hΨ_on.exists_isOpen_contDiffOn_implicitFunction hDΨ_open h0_in_DΨ hk_ne0 hinv_DΨ
  let ρImp : (ℝ × ℝ) → C(K, ℝ) := hΨ_at.implicitFunction hk_ne0 hinv_DΨ
  have hρImp_0 : ρImp (0, μ₀) = 0 := hΨ_at.implicitFunction_apply_self hk_ne0 hinv_DΨ
  have hΨ_zero_center : Ψ ((0, μ₀), (0 : C(K, ℝ))) = 0 := by
    ext θ
    have hcont : Continuous (fun ϑ : K ↦ polarSlope G μ₀ 0 (ϑ : ℝ)) := by
      have hc : Continuous (fun ϑ : K ↦ ((μ₀, (ϑ : ℝ)), (0 : ℝ))) :=
        (continuous_const.prodMk continuous_subtype_val).prodMk continuous_const
      exact hslope_smooth.continuousOn.comp_continuous hc fun ϑ ↦
        ⟨⟨hμ₀_I₀, mem_univ _⟩, ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩⟩
    have hslope_eq : ∀ ϑ : K, polarSlope G μ₀ 0 (ϑ : ℝ) = 0 := fun ϑ ↦
      (polarSlope_zero_center
        ((hG.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)) hLin (ϑ : ℝ)).2.2
    change ((0 : C(K, ℝ)) - L_int (ContinuousMap.mkD
      (fun ϑ : K ↦ polarSlope G μ₀ (0 * Real.exp ((0 : C(K, ℝ)) ϑ)) (ϑ : ℝ)) 0)) θ =
      (0 : C(K, ℝ)) θ
    rw [ContinuousMap.sub_apply, ContinuousMap.zero_apply, zero_sub, neg_eq_zero,
      ContinuousMap.intervalIntegralOperator_apply]
    simp only [zero_mul]
    rw [intervalIntegral.integral_congr fun ϑ _ ↦ by
      rw [ContinuousMap.mkD_apply_of_continuous hcont, hslope_eq]]
    simp
  have hρImp_ev_eq : ∀ᶠ p in 𝓝 ((0 : ℝ), μ₀), Ψ (p, ρImp p) = 0 := by
    filter_upwards [hΨ_at.eventually_apply_implicitFunction hk_ne0 hinv_DΨ] with p hp
    rw [hp, hΨ_zero_center]
  have hρImp_ev_ball : ∀ᶠ p in 𝓝 ((0 : ℝ), μ₀),
      p ∈ (Ioo (-η') η' ×ˢ I₀) ∩ U₁ ∧ ρImp p ∈ Metric.ball (0 : C(K, ℝ)) 1 := by
    have hρ_cont : ContinuousAt ρImp (0, μ₀) :=
      (hρ₁_smooth.contDiffAt (hU₁_open.mem_nhds h0μ₀_U₁)).continuousAt
    have hmem_D : ∀ᶠ p in 𝓝 ((0 : ℝ), μ₀), p ∈ (Ioo (-η') η' ×ˢ I₀) ∩ U₁ :=
      ((isOpen_Ioo.prod hI₀).inter hU₁_open).mem_nhds
        ⟨⟨⟨neg_lt_zero.mpr hη', hη'⟩, hμ₀_I₀⟩, h0μ₀_U₁⟩
    have hmem_B : ∀ᶠ p in 𝓝 ((0 : ℝ), μ₀), ρImp p ∈ Metric.ball (0 : C(K, ℝ)) 1 :=
      hρ_cont.eventually (by rw [hρImp_0]; exact Metric.ball_mem_nhds (0 : C(K, ℝ)) zero_lt_one)
    exact hmem_D.and hmem_B
  obtain ⟨r_p, hr_p, hball_p⟩ := Metric.eventually_nhds_iff.mp (hρImp_ev_eq.and hρImp_ev_ball)
  let evEnd : C(K, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨2 * Real.pi, two_pi_mem_Icc⟩
  let Φ : ℝ × ℝ → ℝ := fun p ↦ evEnd (ρImp p)
  have hΦ_smooth : ContDiffOn ℝ k Φ (Metric.ball (0, μ₀) r_p) :=
    evEnd.contDiff.comp_contDiffOn (hρ₁_smooth.mono fun p hp ↦ (hball_p hp).2.1.2)
  have hΦ_at0 : Φ (0, μ₀) = 0 := by simp [Φ, hρImp_0]
  have hΦ_s0_eq : ∀ᶠ μ in 𝓝 μ₀,
      Φ (0, μ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), polarSlope G μ 0 θ := by
    filter_upwards [Metric.ball_mem_nhds μ₀ hr_p] with μ hμ
    have hp_ball : dist ((0 : ℝ), μ) (0, μ₀) < r_p := by
      rw [Prod.dist_eq, dist_self]; exact max_lt hr_p hμ
    obtain ⟨hΨp, hp_in, _⟩ := hball_p hp_ball
    have hev := congrArg (fun f : C(K, ℝ) ↦ f ⟨2 * Real.pi, two_pi_mem_Icc⟩) hΨp
    have hcont : Continuous (fun ϑ : K ↦ polarSlope G μ 0 (ϑ : ℝ)) := by
      have hc : Continuous (fun ϑ : K ↦ ((μ, (ϑ : ℝ)), (0 : ℝ))) :=
        (continuous_const.prodMk continuous_subtype_val).prodMk continuous_const
      exact hslope_smooth.continuousOn.comp_continuous hc fun ϑ ↦
        ⟨⟨hp_in.1.2, mem_univ _⟩, ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩⟩
    change (ρImp (0, μ) - L_int (ContinuousMap.mkD
      (fun ϑ : K ↦ polarSlope G μ (0 * Real.exp (ρImp (0, μ) ϑ)) (ϑ : ℝ)) 0))
      ⟨2 * Real.pi, two_pi_mem_Icc⟩ = (0 : C(K, ℝ)) ⟨2 * Real.pi, two_pi_mem_Icc⟩ at hev
    rw [ContinuousMap.sub_apply, ContinuousMap.zero_apply, sub_eq_zero,
      ContinuousMap.intervalIntegralOperator_apply] at hev
    change evEnd (ρImp (0, μ)) = _
    rw [ContinuousMap.evalCLM_apply, hev]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hθ_icc : θ ∈ K := by rwa [Set.uIcc_of_le Real.two_pi_pos.le] at hθ
    simp only [zero_mul]
    rw [ContinuousMap.mkD_apply_of_continuous hcont, Set.projIcc_of_mem Real.two_pi_pos.le hθ_icc]
  have hΦ_deriv_μ : HasDerivAt (fun μ ↦ Φ (0, μ))
      ((Real.pi / ω₀) *
        deriv (fun μ ↦
          (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace) μ₀) μ₀ :=
    (polarSlope_mu_deriv_integral hΩ hω₀.ne' hmem (hG2.contDiffAt (hΩ.mem_nhds hmem))
      hLin).congr_of_eventuallyEq hΦ_s0_eq
  have hΦ_at : ContDiffAt ℝ (k : ℕ∞ω) Φ (0, μ₀) :=
    hΦ_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_p))
  have hΦ_inv : (fderiv ℝ Φ (0, μ₀) ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    let cΦ : ℝ := (Real.pi / ω₀) *
      deriv (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace) μ₀
    have hcΦ_ne : cΦ ≠ 0 := mul_ne_zero (div_ne_zero Real.pi_ne_zero hω₀.ne') htrans
    have hslice := (hΦ_at.differentiableAt hk_ne0).hasFDerivAt.comp μ₀
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) μ₀)
    have hlin : fderiv ℝ Φ (0, μ₀) ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ =
        cΦ • ContinuousLinearMap.id ℝ ℝ := by
      rw [← hslice.fderiv, show (Φ ∘ Prod.mk (0 : ℝ)) = fun μ ↦ Φ (0, μ) from rfl,
        hΦ_deriv_μ.hasFDerivAt.fderiv]
      ext; simp [cΦ, smul_eq_mul]
    rw [hlin]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := cΦ⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_ <;> ext <;> simp [hcΦ_ne]
  obtain ⟨U₂, hU₂_open, h0_U₂, hμ_smooth⟩ :=
    hΦ_smooth.exists_isOpen_contDiffOn_implicitFunction Metric.isOpen_ball
      (Metric.mem_ball_self hr_p) hk_ne0 hΦ_inv
  change 0 ∈ U₂ at h0_U₂
  let μ : ℝ → ℝ := hΦ_at.implicitFunction hk_ne0 hΦ_inv
  have hμ_0 : μ 0 = μ₀ := hΦ_at.implicitFunction_apply_self hk_ne0 hΦ_inv
  have hμ_ev_eq : ∀ᶠ s in 𝓝 (0 : ℝ), Φ (s, μ s) = 0 := by
    filter_upwards [hΦ_at.eventually_apply_implicitFunction hk_ne0 hΦ_inv] with s hs
    rw [hs, hΦ_at0]
  have hμ_cont : ContinuousAt μ 0 := (hμ_smooth.contDiffAt (hU₂_open.mem_nhds h0_U₂)).continuousAt
  have hμ_ev_ball : ∀ᶠ s in 𝓝 (0 : ℝ),
      s ∈ U₂ ∧ dist (s, μ s) (0, μ₀) < r_p := by
    have hev_p : ∀ᶠ s in 𝓝 (0 : ℝ), (s, μ s) ∈ Metric.ball (0, μ₀) r_p :=
      (continuousAt_id.prodMk hμ_cont).eventually
        (by rw [show ((fun x ↦ (id x, μ x)) 0) = ((0 : ℝ), μ₀) from Prod.ext rfl hμ_0]
            exact Metric.ball_mem_nhds ((0 : ℝ), μ₀) hr_p)
    exact Filter.Eventually.and (hU₂_open.mem_nhds h0_U₂) hev_p
  obtain ⟨ε₀, hε₀, hε₀_ball⟩ := Metric.eventually_nhds_iff.mp (hμ_ev_eq.and hμ_ev_ball)
  let ε : ℝ := ε₀
  let ρ : ℝ → C(K, ℝ) := fun s ↦ ρImp (s, μ s)
  have hρ_0 : ρ 0 = 0 := by simp [ρ, hμ_0, hρImp_0]
  have hs_spec : ∀ s ∈ Ioo (-ε) ε,
      (s, μ s) ∈ (Ioo (-η') η' ×ˢ I₀) ∩ U₁ ∧
      ρ s ∈ Metric.ball (0 : C(K, ℝ)) 1 ∧
      Ψ ((s, μ s), ρ s) = 0 ∧
      Φ (s, μ s) = 0 := fun s hs ↦ by
    have hds : dist s 0 < ε₀ := by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs
    obtain ⟨hΦs, _, hp_ball⟩ := hε₀_ball hds
    obtain ⟨hΨs, hp_in, hρ_ball⟩ := hball_p hp_ball
    exact ⟨hp_in, hρ_ball, hΨs, hΦs⟩
  have hμ_smooth_on : ContDiffOn ℝ k μ (Ioo (-ε) ε) :=
    hμ_smooth.mono fun s hs ↦ (hε₀_ball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)).2.1
  have hρ_smooth_on : ContDiffOn ℝ k ρ (Ioo (-ε) ε) :=
    hρ₁_smooth.comp (contDiffOn_id.prodMk hμ_smooth_on) fun s hs ↦ (hs_spec s hs).1.2
  have hrad_bd : ∀ s ∈ Ioo (-ε) ε, ∀ ϑ : K, |s * Real.exp (ρ s ϑ)| < δ₁ := fun s hs ϑ ↦ by
    obtain ⟨hp_in, hρ_ball, -, -⟩ := hs_spec s hs
    have hρ_bd : |ρ s ϑ| < 1 := by
      have h1 := Metric.mem_ball.mp hρ_ball; rw [dist_zero_right] at h1
      exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (ρ s) ϑ) h1
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |s| * Real.exp (ρ s ϑ) ≤ η' * Real.exp 1 :=
          mul_le_mul (abs_lt.mpr hp_in.1.1).le (Real.exp_lt_exp.mpr (abs_lt.mp hρ_bd).2).le
            (Real.exp_pos _).le hη'.le
      _ < δ₁ := hη'_bd
  have hρ_int_eq : ∀ s ∈ Ioo (-ε) ε, ∀ θ (hθ : θ ∈ K),
      (μ s, (s * Real.exp (ρ s ⟨θ, hθ⟩) * Real.cos θ,
        s * Real.exp (ρ s ⟨θ, hθ⟩) * Real.sin θ)) ∈ Ω ∧
      ρ s ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ,
        polarSlope G (μ s)
          (s * Real.exp (ρ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ := by
    intro s hs θ hθ
    obtain ⟨hp_in, -, hΨs, -⟩ := hs_spec s hs
    refine ⟨(hI₀_tube (μ s) hp_in.1.2 (s * Real.exp (ρ s ⟨θ, hθ⟩))
        (abs_lt.mp (hrad_bd s hs ⟨θ, hθ⟩)) θ).1, ?_⟩
    have hcont_sl : Continuous (fun ϑ : K ↦
        polarSlope G (μ s) (s * Real.exp (ρ s ϑ)) (ϑ : ℝ)) := by
      have hc : Continuous (fun ϑ : K ↦ ((μ s, (ϑ : ℝ)), s * Real.exp (ρ s ϑ))) :=
        (continuous_const.prodMk continuous_subtype_val).prodMk
          (continuous_const.mul (Real.continuous_exp.comp (ρ s).continuous))
      exact hslope_smooth.continuousOn.comp_continuous hc fun ϑ ↦
        ⟨⟨hp_in.1.2, mem_univ _⟩, abs_lt.mp (hrad_bd s hs ϑ)⟩
    have hev := congrArg (fun f : C(K, ℝ) ↦ f ⟨θ, hθ⟩) hΨs
    change (ρ s - L_int (ContinuousMap.mkD
      (fun ϑ : K ↦ polarSlope G (μ s) (s * Real.exp (ρ s ϑ)) (ϑ : ℝ)) 0)) ⟨θ, hθ⟩ =
      (0 : C(K, ℝ)) ⟨θ, hθ⟩ at hev
    rw [ContinuousMap.sub_apply, ContinuousMap.zero_apply, sub_eq_zero,
      ContinuousMap.intervalIntegralOperator_apply] at hev
    rw [hev]
    refine intervalIntegral.integral_congr fun ϑ hϑ ↦ ?_
    have hϑ_icc : ϑ ∈ K := by
      rw [Set.uIcc_of_le hθ.1] at hϑ
      exact ⟨hϑ.1, hϑ.2.trans hθ.2⟩
    rw [ContinuousMap.mkD_apply_of_continuous hcont_sl]
    exact congrArg (polarSlope G (μ s) _)
      (congrArg Subtype.val (Set.projIcc_of_mem Real.two_pi_pos.le hϑ_icc))
  have hρ_bdy : ∀ s ∈ Ioo (-ε) ε,
      ρ s ⟨0, zero_mem_Icc_two_pi⟩ = 0 ∧ ρ s ⟨2 * Real.pi, two_pi_mem_Icc⟩ = 0 := fun s hs ↦
    ⟨by rw [(hρ_int_eq s hs 0 zero_mem_Icc_two_pi).2, intervalIntegral.integral_same],
     (hs_spec s hs).2.2.2⟩
  have hzero_I₀ : ∀ μ ∈ I₀, G (μ, (0, 0)) = (0, 0) := fun μ hμ ↦ hzero_ball (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hμ.1, min_le_right η₁ r_z], by linarith [hμ.2, min_le_right η₁ r_z]⟩)
  have h0_ang : ∀ θ : ℝ, polarAngularVel G (μ 0) 0 θ = ω₀ := fun θ ↦ by
    rw [hμ_0]
    exact (polarSlope_zero_center
      ((hG.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)) hLin θ).1
  obtain ⟨T, γ, hT_smooth, hT_0, hγ_cont, hγ_bd', hγ_sol⟩ :=
    exists_periodicSol_of_polarSlope hk hI₀ hδ₁ hω₀ hε₀
      (fun μ hμ r hr θ ↦ (hI₀_tube μ hμ r hr θ).1) hI₀_sub
      (hG_k1.of_le (WithTop.coe_le_coe.mpr le_self_add)) hzero_I₀
      (fun μ hμ r hr θ ↦ (hI₀_tube μ hμ r hr θ).2) hμ_smooth_on (fun s hs ↦ (hs_spec s hs).1.1.2)
      h0_ang hρ_smooth_on hρ_bdy hrad_bd (fun s hs θ hθ ↦ (hρ_int_eq s hs θ hθ).2)
  have hγ_bd : ∀ s ∈ Ioo 0 ε, ∀ t, ‖γ s t‖ ≤ s * Real.exp 1 := fun s hs t ↦ by
    have hs' : s ∈ Ioo (-ε) ε := Ioo_subset_Ioo_left (neg_lt_zero.mpr hε₀).le hs
    have hρ1 : ‖ρ s‖ < 1 := by
      have h1 := Metric.mem_ball.mp (hs_spec s hs').2.1
      rwa [dist_zero_right] at h1
    exact (hγ_bd' s hs t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hρ1.le) hs.1.le)
  refine ⟨ε, μ, T, ρ, γ, hε₀, hμ_smooth_on, hμ_0, hT_smooth, hT_0, hρ_smooth_on, hρ_0,
    hγ_cont, fun s hs ↦ ⟨(hρ_bdy s hs).1, (hρ_bdy s hs).2, hρ_int_eq s hs⟩,
    hγ_sol, fun {I U} _ _ hU hx₀_U _ ↦ ?_⟩
  obtain ⟨r_U, hr_U, hball_U⟩ := Metric.isOpen_iff.mp hU (0, 0) hx₀_U
  let ε₁ : ℝ := min ε (r_U / Real.exp 1)
  have hε₁ : 0 < ε₁ := lt_min hε₀ (div_pos hr_U (Real.exp_pos 1))
  have hsub1 : Ico 0 ε₁ ⊆ Ico 0 ε := Ico_subset_Ico_right (min_le_left _ _)
  have hsub2 : Ioo 0 ε₁ ⊆ Ioo 0 ε := Ioo_subset_Ioo_right (min_le_left _ _)
  refine hasPlanarHopfBifurcationAt_iff.mpr ⟨ε₁, μ, T, γ, hε₁,
    hμ_smooth_on.continuousOn.mono ((Ico_subset_Ioo_left (neg_lt_zero.mpr hε₀)).trans' hsub1),
    hμ_0,
    hT_smooth.continuousOn.mono ((Ico_subset_Ioo_left (neg_lt_zero.mpr hε₀)).trans' hsub1),
    by rw [hT_0]; positivity, hγ_cont.mono (Set.prod_mono_left hsub2), fun s hs ↦ ?_, fun δ hδ ↦ ?_⟩
  · have hsol_s := (hγ_sol s (hsub2 hs)).2.2
    refine isNonconstantPeriodicSol_iff.mpr ⟨hsol_s.period_pos, hsol_s.periodic, fun t ↦ hball_U ?_,
      fun t ↦ hsol_s.hasDerivAt t, hsol_s.exists_ne⟩
    rw [Metric.mem_ball, dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero]
    calc ‖γ s t‖ ≤ s * Real.exp 1 := hγ_bd s (hsub2 hs) t
      _ < (r_U / Real.exp 1) * Real.exp 1 :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le hs.2 (min_le_right _ _)) (Real.exp_pos 1)
      _ = r_U := div_mul_cancel₀ _ (Real.exp_pos 1).ne'
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min ε (δ / Real.exp 1), lt_min hε₀ (div_pos hδ (Real.exp_pos 1)),
      fun s hs hs_pos t ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero]
    calc ‖γ s t‖ ≤ s * Real.exp 1 := hγ_bd s ⟨hs_pos, lt_of_lt_of_le hs (min_le_left _ _)⟩ t
      _ < (δ / Real.exp 1) * Real.exp 1 :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le hs (min_le_right _ _)) (Real.exp_pos 1)
      _ = δ := div_mul_cancel₀ _ (Real.exp_pos 1).ne'

private lemma planarDerivMatrix_conj_trace (M P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : P.det ≠ 0) :
    let e := PaperLib.Dynamics.linearEquivOfDetNeZero P hP
    let J := PaperLib.Dynamics.planarDerivMatrix
      (fun y ↦ e.symm (PaperLib.Dynamics.matToPlanarCLM M (e y))) (0, 0)
    J.trace = M.trace := by
  intro e J
  have hsymm : ∀ w : ℝ × ℝ,
      e.symm (PaperLib.Dynamics.matToPlanarCLM M (e w)) =
        PaperLib.Dynamics.matToPlanarCLM (P⁻¹ * M * P) w := fun w ↦ by
    have hMP : M * P = P * (P⁻¹ * M * P) := by
      have hinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP)
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rw [PaperLib.Dynamics.linearConj_symm_of_matrix_eq M (P⁻¹ * M * P) P hP hMP]
    congr 1; exact e.symm_apply_apply w
  have hf : fderiv ℝ (fun y ↦ e.symm (PaperLib.Dynamics.matToPlanarCLM M (e y))) (0, 0) =
      PaperLib.Dynamics.matToPlanarCLM (P⁻¹ * M * P) := by
    rw [show (fun y ↦ e.symm (PaperLib.Dynamics.matToPlanarCLM M (e y))) =
      (PaperLib.Dynamics.matToPlanarCLM (P⁻¹ * M * P) : (ℝ × ℝ) → (ℝ × ℝ)) from funext hsymm]
    exact (PaperLib.Dynamics.matToPlanarCLM (P⁻¹ * M * P)).hasFDerivAt.fderiv
  have hJ : J = P⁻¹ * M * P := by
    dsimp only [J]; rw [PaperLib.Dynamics.planarDerivMatrix_def, hf]
    ext i j; fin_cases i <;> fin_cases j <;> simp [PaperLib.Dynamics.matToPlanarCLM_apply]
  rw [hJ, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP),
    Matrix.one_mul]

/-- **General planar Poincaré–Andronov–Hopf bifurcation theorem**: if $F(\mu, x)$ is $C^{k+2}$
($1 \le k$) on an open product $I \times U$, $x_{\mathrm{eq}}$ is a continuous branch of equilibria
near $\mu_0$ with $\det DF_x(\mu_0, x_{\mathrm{eq}}(\mu_0)) > 0$,
$\mathrm{tr}\,DF_x(\mu_0, x_{\mathrm{eq}}(\mu_0)) = 0$, and non-zero eigenvalue-crossing speed
$\frac{d}{d\mu}\mathrm{tr}\,DF_x(\mu, x_{\mathrm{eq}}(\mu))|_{\mu_0} \neq 0$, then $F$ undergoes
a planar Hopf periodic-orbit bifurcation along $x_{\mathrm{eq}}$ at $\mu_0$ in $U$. -/
theorem exists_planarHopf_branch {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {I : Set ℝ} {U : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ} {k : ℕ∞}
    (hk : 1 ≤ k) (hI : IsOpen I) (hμ₀ : μ₀ ∈ I) (hU : IsOpen U) (hx₀ : xEq μ₀ ∈ U)
    (hF : ContDiffOn ℝ (k + 2 : ℕ∞) (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (I ×ˢ U))
    (hxEq : ContinuousAt xEq μ₀) (hzero : ∀ᶠ μ in 𝓝 μ₀, F μ (xEq μ) = 0)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).det)
    (htr : (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).trace = 0)
    (htrans : deriv (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (F μ) (xEq μ)).trace) μ₀ ≠ 0) :
    HasPlanarHopfBifurcationAt F U xEq μ₀ := by
  let H : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ F p.1 p.2
  have hF_open : IsOpen (I ×ˢ U) := hI.prod hU
  have hmem₀ : (μ₀, xEq μ₀) ∈ I ×ˢ U := ⟨hμ₀, hx₀⟩
  have hk_ne : ((k + 2 : ℕ∞) : ℕ∞ω) ≠ 0 := by
    have : (1 : ℕ∞) ≤ k + 2 := le_add_self.trans' (by decide)
    exact_mod_cast (zero_lt_one.trans_le this).ne'
  have hH_at : ContDiffAt ℝ (k + 2 : ℕ∞) H (μ₀, xEq μ₀) :=
    hF.contDiffAt (hF_open.mem_nhds hmem₀)
  let M₀ := PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)
  let e₀ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := PaperLib.Dynamics.linearEquivOfDetNeZero M₀ hdet.ne'
  have he₀_eq : (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = PaperLib.Dynamics.matToPlanarCLM M₀ := by
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext ?_ ?_ <;>
      simp [e₀, PaperLib.Dynamics.linearEquivOfDetNeZero_apply,
        PaperLib.Dynamics.matToPlanarCLM_apply]
  have hDFx₀ : fderiv ℝ H (μ₀, xEq μ₀) ∘SL ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    have hslice := (hH_at.differentiableAt hk_ne).hasFDerivAt.comp (xEq μ₀)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ₀ (xEq μ₀))
    rw [he₀_eq, ← PaperLib.Dynamics.fderiv_eq_matToPlanarCLM (F μ₀) (xEq μ₀), ← hslice.fderiv]
    rfl
  have hinv : (fderiv ℝ H (μ₀, xEq μ₀) ∘SL ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hDFx₀]
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (g := (e₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
      (ContinuousLinearMap.ext fun v ↦ e₀.apply_symm_apply v)
      (ContinuousLinearMap.ext fun v ↦ e₀.symm_apply_apply v)
  obtain ⟨U_imp, hU_imp_open, hμ₀_imp, hg_smooth⟩ :=
    hF.exists_isOpen_contDiffOn_implicitFunction hF_open hmem₀ hk_ne hinv
  change μ₀ ∈ U_imp at hμ₀_imp
  let g : ℝ → ℝ × ℝ := hH_at.implicitFunction hk_ne hinv
  have hg_0 : g μ₀ = xEq μ₀ := hH_at.implicitFunction_apply_self hk_ne hinv
  have hF0 : F μ₀ (xEq μ₀) = 0 := hzero.self_of_nhds
  have hg_zero : ∀ᶠ μ in 𝓝 μ₀, F μ (g μ) = 0 := by
    filter_upwards [hH_at.eventually_apply_implicitFunction hk_ne hinv] with μ hμ
    exact hμ.trans hF0
  have hg_cont : ContinuousAt g μ₀ :=
    (hg_smooth.contDiffAt (hU_imp_open.mem_nhds hμ₀_imp)).continuousAt
  have hxEq_eq_g : xEq =ᶠ[𝓝 μ₀] g := by
    let c₀ : ℝ := (max ‖(e₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ 1)⁻¹
    have hc₀ : 0 < c₀ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hc₀_le : ∀ v : ℝ × ℝ, c₀ * ‖v‖ ≤ ‖e₀ v‖ := fun v ↦ by
      have h1 : ‖v‖ = ‖(e₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e₀ v)‖ := by
        simp [ContinuousLinearEquiv.coe_coe]
      have h2 := ContinuousLinearMap.le_opNorm (e₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e₀ v)
      have h3 : ‖(e₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ c₀⁻¹ := by
        dsimp [c₀]; rw [inv_inv]; exact le_max_left _ _
      calc c₀ * ‖v‖ ≤ c₀ * (c₀⁻¹ * ‖e₀ v‖) := mul_le_mul_of_nonneg_left
              (h1.symm ▸ h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) hc₀.le
        _ = ‖e₀ v‖ := by rw [← mul_assoc, mul_inv_cancel₀ hc₀.ne', one_mul]
    let DFx : ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p ↦
      (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
    have hF1 : ContDiffOn ℝ 1 H (I ×ˢ U) :=
      hF.of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ k + 2 from le_add_self.trans' (by decide)))
    have hDFx_cont : ContinuousAt DFx (μ₀, xEq μ₀) :=
      (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).continuous.comp_continuousOn
        (hF1.fderiv_of_isOpen hF_open (m := 0) (by simp)).continuousOn
        (μ₀, xEq μ₀) hmem₀).continuousAt (hF_open.mem_nhds hmem₀)
    have hev_op : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (μ₀, xEq μ₀),
        p ∈ I ×ˢ U ∧ ‖DFx p - (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ < c₀ / 2 := by
      refine Filter.Eventually.and (hF_open.mem_nhds hmem₀) ?_
      filter_upwards [hDFx_cont.eventually
        (Metric.ball_mem_nhds (DFx (μ₀, xEq μ₀)) (half_pos hc₀))] with p hp
      rw [dist_eq_norm] at hp
      rwa [← hDFx₀]
    obtain ⟨r_u, hr_u, hball_u⟩ := Metric.eventually_nhds_iff.mp hev_op
    have huniq : ∀ μ ∈ Metric.ball μ₀ r_u, ∀ x₁ ∈ Metric.ball (xEq μ₀) r_u,
        ∀ x₂ ∈ Metric.ball (xEq μ₀) r_u, F μ x₁ = 0 → F μ x₂ = 0 → x₁ = x₂ := by
      intro μ hμ x₁ hx₁ x₂ hx₂ hf1 hf2
      let φ : ℝ × ℝ → ℝ × ℝ := fun y ↦ F μ y - (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y
      have h_on : ∀ y ∈ Metric.ball (xEq μ₀) r_u,
          DifferentiableWithinAt ℝ φ (Metric.ball (xEq μ₀) r_u) y ∧
            ‖fderivWithin ℝ φ (Metric.ball (xEq μ₀) r_u) y‖ ≤ c₀ / 2 := fun y hy ↦ by
        have h_p := hball_u (show dist (μ, y) (μ₀, xEq μ₀) < r_u by
          rw [Prod.dist_eq]; exact max_lt hμ hy)
        have hHd := (hF1.contDiffAt (hF_open.mem_nhds h_p.1)).differentiableAt (by simp)
        have hslice := hHd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ y)
        have hφ_at : HasFDerivAt φ (DFx (μ, y) - (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) y :=
          hslice.sub (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, hφ_at.fderiv]
        exact ⟨hφ_at.differentiableAt.differentiableWithinAt, h_p.2.le⟩
      have hmvt := (convex_ball (xEq μ₀) r_u).norm_image_sub_le_of_norm_fderivWithin_le
        (fun y hy ↦ (h_on y hy).1) (fun y hy ↦ (h_on y hy).2) hx₂ hx₁
      have hdiff_eq : φ x₁ - φ x₂ = -e₀ (x₁ - x₂) := by
        simp [φ, hf1, hf2, map_sub]; abel
      change ‖φ x₁ - φ x₂‖ ≤ (c₀ / 2) * ‖x₁ - x₂‖ at hmvt
      rw [hdiff_eq, norm_neg] at hmvt
      have hnorm0 : ‖x₁ - x₂‖ = 0 := by nlinarith [hc₀_le (x₁ - x₂), norm_nonneg (x₁ - x₂)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    filter_upwards [Metric.ball_mem_nhds μ₀ hr_u,
      hxEq.eventually (Metric.ball_mem_nhds (xEq μ₀) hr_u),
      hg_cont.eventually (by rw [hg_0]; exact Metric.ball_mem_nhds (xEq μ₀) hr_u),
      hzero, hg_zero] with μ hμ hx1 hx2 hf1 hf2
    exact huniq μ hμ (xEq μ) hx1 (g μ) hx2 hf1 hf2
  let ω₀ : ℝ := Real.sqrt M₀.det
  have hω₀ : 0 < ω₀ := Real.sqrt_pos.mpr hdet
  have hM01_ne : M₀ 0 1 ≠ 0 := by
    intro h01
    have htr_d : M₀ 1 1 = -M₀ 0 0 := by
      have : M₀.trace = 0 := htr
      rw [Matrix.trace_fin_two] at this; linarith
    have hdet_le : M₀.det ≤ 0 := by
      rw [Matrix.det_fin_two, h01, zero_mul, sub_zero, htr_d]
      nlinarith [sq_nonneg (M₀ 0 0)]
    linarith
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![M₀ 0 1, 0; -M₀ 0 0, -ω₀]
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [P, hM01_ne, hω₀.ne']
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := PaperLib.Dynamics.linearEquivOfDetNeZero P hP_det
  let I₁ := I ∩ U_imp
  have hI₁_open : IsOpen I₁ := hI.inter hU_imp_open
  have hμ₀_I₁ : μ₀ ∈ I₁ := ⟨hμ₀, hμ₀_imp⟩
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ e.symm (F p.1 (g p.1 + e p.2))
  let Ω : Set (ℝ × (ℝ × ℝ)) := (I₁ ×ˢ univ) ∩ (fun p : ℝ × (ℝ × ℝ) ↦ g p.1 + e p.2) ⁻¹' U
  have hg_contOn : ContinuousOn g I₁ := (hg_smooth.mono inter_subset_right).continuousOn
  have hmap_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ g p.1 + e p.2) (I₁ ×ˢ univ) :=
    (hg_contOn.comp continuousOn_fst fun (p : ℝ × (ℝ × ℝ)) (hp : p ∈ I₁ ×ˢ univ) ↦ hp.1).add
      (e.continuous.comp_continuousOn continuousOn_snd)
  have hΩ_open : IsOpen Ω := hmap_cont.isOpen_inter_preimage (hI₁_open.prod isOpen_univ) hU
  have hmem_G : (μ₀, (0, 0)) ∈ Ω := ⟨⟨hμ₀_I₁, mem_univ _⟩, by
    change g μ₀ + e (0, 0) ∈ U
    rw [hg_0, show e (0, 0) = 0 from map_zero e, add_zero]
    exact hx₀⟩
  have hG_smooth : ContDiffOn ℝ (k + 2 : ℕ∞) G Ω := by
    have harg_smooth : ContDiffOn ℝ (k + 2 : ℕ∞)
        (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, g p.1 + e p.2)) Ω :=
      contDiffOn_fst.prodMk
        ((hg_smooth.comp contDiffOn_fst
          fun (p : ℝ × (ℝ × ℝ)) (hp : p ∈ Ω) ↦ hp.1.1.2).add
          (e.toContinuousLinearMap.contDiff.contDiffOn.comp contDiffOn_snd
            fun _ _ ↦ mem_univ _))
    exact e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hF.comp harg_smooth fun _ hp ↦ ⟨hp.1.1.1, hp.2⟩)
  have hG_zero : ∀ᶠ μ in 𝓝 μ₀, G (μ, (0, 0)) = (0, 0) := by
    filter_upwards [hg_zero] with μ hμ
    change e.symm (F μ (g μ + e (0, 0))) = (0, 0)
    rw [show e (0, 0) = 0 from map_zero e, add_zero, hμ]
    exact map_zero e.symm
  have hMat_MP : M₀ * P = P * Matrix.of (fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0) := by
    have htr_d : M₀ 1 1 = -M₀ 0 0 := by
      have : M₀.trace = 0 := htr; rw [Matrix.trace_fin_two] at this; linarith
    have hdet_eq : ω₀ ^ 2 = M₀.det := Real.sq_sqrt hdet.le
    rw [Matrix.det_fin_two, htr_d] at hdet_eq
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, htr_d] <;> nlinarith
  have hF_diff₀ : HasFDerivAt (F μ₀) (PaperLib.Dynamics.matToPlanarCLM M₀) (xEq μ₀) := by
    rw [← PaperLib.Dynamics.fderiv_eq_matToPlanarCLM (F μ₀) (xEq μ₀)]
    exact ((hH_at.differentiableAt hk_ne).hasFDerivAt.comp (xEq μ₀)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ₀ (xEq μ₀))).differentiableAt.hasFDerivAt
  have hG_Lin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0 := by
    have hd : HasFDerivAt (fun y ↦ G (μ₀, y))
        ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∘L
          (PaperLib.Dynamics.matToPlanarCLM M₀ ∘L (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) (0, 0) := by
      have h1 : HasFDerivAt (fun y ↦ g μ₀ + e y) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
        simpa using (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.const_add (g μ₀)
      have h2 : HasFDerivAt (F μ₀) (PaperLib.Dynamics.matToPlanarCLM M₀) (g μ₀ + e (0, 0)) := by
        rw [hg_0, show e (0, 0) = 0 from map_zero e, add_zero]; exact hF_diff₀
      change HasFDerivAt (fun y ↦ e.symm (F μ₀ (g μ₀ + e y))) _ (0, 0)
      exact (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp (0, 0)
        (HasFDerivAt.comp (0, 0) h2 h1)
    have hconj : ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∘L
        (PaperLib.Dynamics.matToPlanarCLM M₀ ∘L (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) =
        PaperLib.Dynamics.matToPlanarCLM (Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change e.symm (PaperLib.Dynamics.matToPlanarCLM M₀ (e v)) =
        PaperLib.Dynamics.matToPlanarCLM _ v
      rw [PaperLib.Dynamics.linearConj_symm_of_matrix_eq M₀ _ P hP_det hMat_MP (e v),
        e.symm_apply_apply v]
    rw [hconj] at hd
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PaperLib.Dynamics.planarDerivMatrix_def, hd.fderiv,
        PaperLib.Dynamics.matToPlanarCLM_apply]
  have htr_ev :
      (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace) =ᶠ[𝓝 μ₀]
      fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (F μ) (xEq μ)).trace := by
    have hg_in_U : ∀ᶠ μ in 𝓝 μ₀, μ ∈ I₁ ∧ g μ ∈ U :=
      Filter.Eventually.and (hI₁_open.mem_nhds hμ₀_I₁)
        (hg_cont.eventually (hg_0 ▸ hU.mem_nhds hx₀))
    filter_upwards [hg_in_U, hxEq_eq_g] with μ ⟨hμI₁, hgU⟩ hx_eq
    have hF_at_μ := hF.contDiffAt (hF_open.mem_nhds (⟨hμI₁.1, hgU⟩ : (μ, g μ) ∈ I ×ˢ U))
    have hF_diff_μ : HasFDerivAt (F μ)
        (PaperLib.Dynamics.matToPlanarCLM (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)))
        (g μ) := by
      rw [← PaperLib.Dynamics.fderiv_eq_matToPlanarCLM (F μ) (g μ)]
      exact ((hF_at_μ.differentiableAt hk_ne).hasFDerivAt.comp (g μ)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ (g μ))).differentiableAt.hasFDerivAt
    have hG_at_μ : HasFDerivAt (fun y ↦ G (μ, y))
        ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∘L
          (PaperLib.Dynamics.matToPlanarCLM (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)) ∘L
            (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) (0, 0) := by
      have h1 : HasFDerivAt (fun y ↦ g μ + e y) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
        simpa using (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.const_add (g μ)
      have h2 : HasFDerivAt (F μ)
          (PaperLib.Dynamics.matToPlanarCLM (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)))
          (g μ + e (0, 0)) := by
        rw [show e (0, 0) = 0 from map_zero e, add_zero]; exact hF_diff_μ
      change HasFDerivAt (fun y ↦ e.symm (F μ (g μ + e y))) _ (0, 0)
      exact (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp (0, 0)
        (HasFDerivAt.comp (0, 0) h2 h1)
    have hG_eq : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0) =
        PaperLib.Dynamics.planarDerivMatrix
          (fun y ↦ e.symm
            (PaperLib.Dynamics.matToPlanarCLM
              (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)) (e y)))
          (0, 0) := by
      have hlin_at : HasFDerivAt
          (fun y ↦ e.symm
            (PaperLib.Dynamics.matToPlanarCLM
              (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)) (e y)))
          ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∘L
            (PaperLib.Dynamics.matToPlanarCLM
              (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)) ∘L
              (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) (0, 0) :=
        ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
          ((PaperLib.Dynamics.matToPlanarCLM
            (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ))).comp
            (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))).hasFDerivAt
      rw [PaperLib.Dynamics.planarDerivMatrix_def, PaperLib.Dynamics.planarDerivMatrix_def,
        hG_at_μ.fderiv, hlin_at.fderiv]
    rw [hG_eq, planarDerivMatrix_conj_trace _ P hP_det, hx_eq]
  have hG_trans : deriv
      (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace)
      μ₀ ≠ 0 := by
    rw [htr_ev.deriv_eq]; exact htrans
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhopf_can⟩ :=
    exists_planarHopf_branch_canonical hk hΩ_open hmem_G hG_smooth hG_zero hω₀ hG_Lin hG_trans
  obtain ⟨r_Ω, hr_Ω, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open (μ₀, (0, 0)) hmem_G
  have hHopf_G : HasPlanarHopfBifurcationAt (fun μ y ↦ G (μ, y))
      (Metric.ball ((0 : ℝ), (0 : ℝ)) r_Ω) (fun _ ↦ (0, 0)) μ₀ :=
    hhopf_can Metric.isOpen_ball (Metric.mem_ball_self hr_Ω) Metric.isOpen_ball
      (Metric.mem_ball_self hr_Ω) fun p hp ↦ hball_Ω (by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1 hp.2)
  have hsub_V : Metric.ball ((0 : ℝ), (0 : ℝ)) r_Ω ⊆ e ⁻¹' {y | xEq μ₀ + y ∈ U} := by
    intro y hy
    have hp : (μ₀, y) ∈ Ω := hball_Ω (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self]; exact max_lt hr_Ω hy)
    simpa [hg_0] using hp.2
  have hHopf_e : HasPlanarHopfBifurcationAt
      (fun μ y ↦ e.symm (F μ (g μ + e y))) (e ⁻¹' {y | g μ₀ + y ∈ U})
      (fun μ ↦ e.symm (0, 0)) μ₀ := by
    rw [show (fun _ : ℝ ↦ e.symm (0, 0)) = fun _ ↦ (0, 0) from funext fun _ ↦ map_zero e.symm,
      hg_0]
    exact hHopf_G.mono hsub_V
  have hHopf_tr := (hasPlanarHopfBifurcationAt_linearConj_iff
    (F := fun μ z ↦ F μ (g μ + z)) (U := {y | g μ₀ + y ∈ U}) (xEq := fun _ ↦ (0, 0))
    (μ₀ := μ₀) e).mp hHopf_e
  have hHopf_g := (hasPlanarHopfBifurcationAt_translate_iff (xEq := g) hU_imp_open hμ₀_imp hU
    (by show g μ₀ ∈ U; rw [hg_0]; exact hx₀) (hg_smooth.continuousOn)).mp hHopf_tr
  obtain ⟨ε, μ, T, γ, hε, hμ, hμ0, hT, hT0, hγc, hsol, hamp⟩ :=
    hasPlanarHopfBifurcationAt_iff.mp hHopf_g
  exact hasPlanarHopfBifurcationAt_iff.mpr
    ⟨ε, μ, T, γ, hε, hμ, hμ0, hT, hT0, hγc, hsol, fun δ hδ ↦ by simpa [hg_0] using hamp δ hδ⟩

/-- **Necessary and sufficient spectral criterion for planar Hopf bifurcation**: under
$C^{k+2}$ regularity ($1 \le k$), equilibrium $F(\mu, x_{\mathrm{eq}}(\mu)) = 0$ near $\mu_0$ with
$\det DF_x(\mu_0, x_{\mathrm{eq}}(\mu_0)) > 0$, and transversality
$\frac{d}{d\mu}\mathrm{tr}\,DF_x(\mu, x_{\mathrm{eq}}(\mu))|_{\mu_0} \neq 0$, a planar Hopf
periodic-orbit bifurcation occurs along $x_{\mathrm{eq}}$ at $\mu_0$ in $U$ if and only if
$\mathrm{tr}\,DF_x(\mu_0, x_{\mathrm{eq}}(\mu_0)) = 0$. -/
theorem hasPlanarHopfBifurcationAt_iff_trace_eq_zero {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {I : Set ℝ} {U : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ} {k : ℕ∞}
    (hk : 1 ≤ k) (hI : IsOpen I) (hμ₀ : μ₀ ∈ I) (hU : IsOpen U) (hx₀ : xEq μ₀ ∈ U)
    (hF : ContDiffOn ℝ (k + 2 : ℕ∞) (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (I ×ˢ U))
    (hxEq : ContinuousAt xEq μ₀) (hzero : ∀ᶠ μ in 𝓝 μ₀, F μ (xEq μ) = 0)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).det)
    (htrans :
      deriv (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (F μ) (xEq μ)).trace) μ₀ ≠ 0) :
    HasPlanarHopfBifurcationAt F U xEq μ₀ ↔
      (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).trace = 0 :=
  ⟨trace_eq_zero_of_hasPlanarHopfBifurcationAt hI hμ₀ hU hx₀
    (hF.of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ k + 2 from le_add_self.trans' (by decide))))
    hxEq hzero hdet,
   fun htr ↦ exists_planarHopf_branch hk hI hμ₀ hU hx₀ hF hxEq hzero hdet htr htrans⟩

/-! ### 3. Benchmark witnesses and transversality counterexample -/

private lemma hasFDerivAt_cubic_origin :
    HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 * (x.1 ^ 2 + x.2 ^ 2)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) ∧
    HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 * (x.1 ^ 2 + x.2 ^ 2)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
  have hr : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    simpa using (h1.pow 2).fun_add (h2.pow 2)
  exact ⟨by simpa using h1.fun_mul hr, by simpa using h2.fun_mul hr⟩

/-- Linear planar Hopf benchmark $(\mu x - y, x + \mu y)$ undergoes a Hopf periodic-orbit
bifurcation at $\mu_0 = 0$ along $(0, 0)$. -/
theorem hasPlanarHopfBifurcationAt_linear_witness :
    HasPlanarHopfBifurcationAt (fun μ (x : ℝ × ℝ) ↦ (μ * x.1 - x.2, x.1 + μ * x.2))
      univ (fun _ ↦ (0, 0)) 0 := by
  let F : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun μ x ↦ (μ * x.1 - x.2, x.1 + μ * x.2)
  have hF : ContDiff ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) :=
    ((contDiff_fst.mul contDiff_snd.fst).sub contDiff_snd.snd).prodMk
      (contDiff_snd.fst.add (contDiff_fst.mul contDiff_snd.snd))
  have hMat : ∀ μ : ℝ, PaperLib.Dynamics.planarDerivMatrix (F μ) (0, 0) = !![μ, -1; 1, μ] :=
    fun μ ↦ by
      have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      have hd :
          HasFDerivAt (F μ) (PaperLib.Dynamics.matToPlanarCLM !![μ, -1; 1, μ]) (0, 0) :=
        (((h1.const_mul μ).fun_sub h2).prodMk (h1.fun_add (h2.const_mul μ))).congr_fderiv (by
          refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext ?_ ?_ <;>
            simp [PaperLib.Dynamics.matToPlanarCLM_apply]; ring)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [PaperLib.Dynamics.planarDerivMatrix_def, hd.fderiv,
          PaperLib.Dynamics.matToPlanarCLM_apply]
  refine exists_planarHopf_branch (k := 1) le_rfl isOpen_univ (mem_univ 0) isOpen_univ (mem_univ _)
    (hF.of_le le_top).contDiffOn continuousAt_const
    (Filter.Eventually.of_forall fun _ ↦ by dsimp [F]; simp)
    (by rw [hMat 0]; norm_num [Matrix.det_fin_two])
    (by rw [hMat 0]; simp [Matrix.trace_fin_two]) ?_
  have htr : (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (F μ) (0, 0)).trace) = fun μ ↦ 2 * μ :=
    funext fun μ ↦ by rw [hMat μ, Matrix.trace_fin_two]; simp; ring
  rw [htr]; norm_num

/-- Supercritical cubic Hopf normal form
$(\mu x - y - x(x^2 + y^2), x + \mu y - y(x^2 + y^2))$ undergoes a planar Hopf bifurcation at
$\mu_0 = 0$. -/
theorem hasPlanarHopfBifurcationAt_cubicNormalForm_witness :
    HasPlanarHopfBifurcationAt
      (fun μ (x : ℝ × ℝ) ↦
        (μ * x.1 - x.2 - x.1 * (x.1 ^ 2 + x.2 ^ 2),
         x.1 + μ * x.2 - x.2 * (x.1 ^ 2 + x.2 ^ 2)))
      univ (fun _ ↦ (0, 0)) 0 := by
  let F : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun μ x ↦
    (μ * x.1 - x.2 - x.1 * (x.1 ^ 2 + x.2 ^ 2), x.1 + μ * x.2 - x.2 * (x.1 ^ 2 + x.2 ^ 2))
  have hF : ContDiff ℝ ⊤ (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) :=
    (((contDiff_fst.mul contDiff_snd.fst).sub contDiff_snd.snd).sub
      (contDiff_snd.fst.mul ((contDiff_snd.fst.pow 2).add (contDiff_snd.snd.pow 2)))).prodMk
      ((contDiff_snd.fst.add (contDiff_fst.mul contDiff_snd.snd)).sub
        (contDiff_snd.snd.mul ((contDiff_snd.fst.pow 2).add (contDiff_snd.snd.pow 2))))
  have hMat : ∀ μ : ℝ, PaperLib.Dynamics.planarDerivMatrix (F μ) (0, 0) = !![μ, -1; 1, μ] :=
    fun μ ↦ by
      have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      have hd1 : HasFDerivAt (fun x : ℝ × ℝ ↦ μ * x.1 - x.2 - x.1 * (x.1 ^ 2 + x.2 ^ 2))
          (μ • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
        simpa using ((h1.const_mul μ).fun_sub h2).fun_sub hasFDerivAt_cubic_origin.1
      have hd2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 + μ * x.2 - x.2 * (x.1 ^ 2 + x.2 ^ 2))
          (ContinuousLinearMap.fst ℝ ℝ ℝ + μ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
        simpa using (h1.fun_add (h2.const_mul μ)).fun_sub hasFDerivAt_cubic_origin.2
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [PaperLib.Dynamics.planarDerivMatrix_def, (hd1.prodMk hd2).fderiv, F]
  refine exists_planarHopf_branch (k := 1) le_rfl isOpen_univ (mem_univ 0) isOpen_univ (mem_univ _)
    (hF.of_le le_top).contDiffOn continuousAt_const
    (Filter.Eventually.of_forall fun _ ↦ by dsimp [F]; simp)
    (by rw [hMat 0]; norm_num [Matrix.det_fin_two])
    (by rw [hMat 0]; simp [Matrix.trace_fin_two]) ?_
  have htr : (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (F μ) (0, 0)).trace) = fun μ ↦ 2 * μ :=
    funext fun μ ↦ by rw [hMat μ, Matrix.trace_fin_two]; simp; ring
  rw [htr]; norm_num

/-- **Sharpness of transversality**: the family
$(\mu^2 x - y + x(x^2 + y^2), x + \mu^2 y + y(x^2 + y^2))$ has $\det = 1 > 0$ and
$\mathrm{tr} = 0$ at $\mu_0 = 0$ (with zero crossing speed $\frac{d}{d\mu}\mathrm{tr} = 0$),
and undergoes no planar Hopf periodic-orbit bifurcation at $\mu_0 = 0$. -/
theorem not_hasPlanarHopfBifurcationAt_sq_counterexample :
    let F : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun μ x ↦
      (μ ^ 2 * x.1 - x.2 + x.1 * (x.1 ^ 2 + x.2 ^ 2),
       x.1 + μ ^ 2 * x.2 + x.2 * (x.1 ^ 2 + x.2 ^ 2))
    0 < (PaperLib.Dynamics.planarDerivMatrix (F 0) (0, 0)).det ∧
      (PaperLib.Dynamics.planarDerivMatrix (F 0) (0, 0)).trace = 0 ∧
      deriv (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (F μ) (0, 0)).trace) 0 = 0 ∧
      ¬ HasPlanarHopfBifurcationAt F univ (fun _ ↦ (0, 0)) 0 := by
  intro F
  have hMat : ∀ μ : ℝ, PaperLib.Dynamics.planarDerivMatrix (F μ) (0, 0) = !![μ ^ 2, -1; 1, μ ^ 2] :=
    fun μ ↦ by
      have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      have hd1 : HasFDerivAt (fun x : ℝ × ℝ ↦ μ ^ 2 * x.1 - x.2 + x.1 * (x.1 ^ 2 + x.2 ^ 2))
          ((μ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
        simpa using ((h1.const_mul (μ ^ 2)).fun_sub h2).fun_add hasFDerivAt_cubic_origin.1
      have hd2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 + μ ^ 2 * x.2 + x.2 * (x.1 ^ 2 + x.2 ^ 2))
          (ContinuousLinearMap.fst ℝ ℝ ℝ + (μ ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
        simpa using (h1.fun_add (h2.const_mul (μ ^ 2))).fun_add hasFDerivAt_cubic_origin.2
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [PaperLib.Dynamics.planarDerivMatrix_def, (hd1.prodMk hd2).fderiv, F]
  have htr_fn :
      (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (F μ) (0, 0)).trace) = fun μ ↦ 2 * μ ^ 2 :=
    funext fun μ ↦ by rw [hMat μ, Matrix.trace_fin_two]; simp; ring
  refine ⟨by rw [hMat 0]; norm_num [Matrix.det_fin_two],
    by rw [hMat 0]; simp [Matrix.trace_fin_two], by rw [htr_fn]; simp, ?_⟩
  intro hhopf
  obtain ⟨ε, μ, T, γ, hε, _, _, _, _, _, hsol, _⟩ := hasPlanarHopfBifurcationAt_iff.mp hhopf
  let s := ε / 2
  have hs : s ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  have hsol_s := hsol s hs
  let r2 : ℝ → ℝ := fun t ↦ (γ s t).1 ^ 2 + (γ s t).2 ^ 2
  have hr2_deriv : ∀ t, HasDerivAt r2
      (2 * ((μ s) ^ 2 * r2 t + (r2 t) ^ 2)) t := fun t ↦ by
    have hf1 : HasDerivAt (fun u ↦ (γ s u).1) (F (μ s) (γ s t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol_s.hasDerivAt t)
    have hf2 : HasDerivAt (fun u ↦ (γ s u).2) (F (μ s) (γ s t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol_s.hasDerivAt t)
    have h1 := (hf1.pow 2).add (hf2.pow 2)
    refine h1.congr_deriv ?_
    dsimp [F, r2]; ring
  have hr2_mono : Monotone r2 := monotone_of_deriv_nonneg (fun t ↦ (hr2_deriv t).differentiableAt)
    fun t ↦ by rw [(hr2_deriv t).deriv]; positivity
  have hr2_per : Function.Periodic r2 (T s) := fun t ↦ by simp [r2, hsol_s.periodic t]
  have hr2_const : ∀ t, r2 t = r2 0 := fun t ↦ by
    obtain ⟨n, hn⟩ := exists_lt_nsmul hsol_s.period_pos (max t 0 - min t 0)
    have h_eq : r2 (min t 0) = r2 (max t 0) := le_antisymm (hr2_mono min_le_max)
      ((hr2_per.nsmul n (min t 0)) ▸ hr2_mono (by rw [nsmul_eq_mul] at hn ⊢; linarith))
    exact (le_antisymm (h_eq ▸ hr2_mono (le_max_left _ _)) (hr2_mono (min_le_left _ _))).trans
      (le_antisymm (h_eq ▸ hr2_mono (le_max_right _ _)) (hr2_mono (min_le_right _ _))).symm
  have hr2_zero : ∀ t, r2 t = 0 := fun t ↦ by
    have hd0 : deriv r2 t = 0 := by
      rw [show r2 = fun _ ↦ r2 0 from funext hr2_const]; exact deriv_const t (r2 0)
    rw [(hr2_deriv t).deriv] at hd0
    have hsum0 : (μ s) ^ 2 * r2 t + (r2 t) ^ 2 = 0 := by linarith
    have h1 : 0 ≤ (μ s) ^ 2 * r2 t := mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (r2 t)]
  obtain ⟨t₁, t₂, hne⟩ := hsol_s.exists_ne
  have hzero_pt : ∀ t, γ s t = (0, 0) := fun t ↦ by
    have ht := hr2_zero t
    have h1 : (γ s t).1 = 0 := by nlinarith [sq_nonneg (γ s t).1, sq_nonneg (γ s t).2]
    have h2 : (γ s t).2 = 0 := by nlinarith [sq_nonneg (γ s t).1, sq_nonneg (γ s t).2]
    exact Prod.ext h1 h2
  exact hne ((hzero_pt t₁).trans (hzero_pt t₂).symm)

end Bifurcation
