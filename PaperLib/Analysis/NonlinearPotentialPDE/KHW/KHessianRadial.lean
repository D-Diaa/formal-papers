/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Explicit Radial Cutoffs, Iterated IBP Mass Bound, and Supercritical Smooth Wolff Bound

Radial calculus, iterated integration-by-parts mass estimates, and the complete supercritical
($2k > N$) smooth Wolff potential upper bound for $k$-Hessian operators $S_k(D^2 u)$:

1. **Explicit radial cutoffs & Iterated IBP mass bound**: for $u \in C^3(B_r(x_0))$ with
   $D^2 u \in \overline{\Gamma}_k$ and $-M \le u \le 0$,
   $\int_{B_{r/2}(x_0)} S_j(D^2 u) \le C(N, j)\, r^{N - 2j}\, M^j$.
2. **Rank-one radial $S_j$ formula & Supercritical ($2k > N$) Smooth Wolff Bound**: exact formula
   for $S_j(a I + b u u^\top)$ and the radial barrier $\varphi_\delta(x) = (\|x - x_0\|^2 +
   \delta^2)^{\alpha/2} - (4 R^2 + \delta^2)^{\alpha/2}$ ($\alpha = 2 - N/k$) establishing the
   complete smooth Labutin–Phuc–Verbitsky Wolff potential upper bound when $2k > N$.

## Main declarations

* `TauCeti.PDE.lpvRadCut`, `TauCeti.PDE.hessianMatrix_comp_norm_sq`,
  `TauCeti.PDE.exists_radialCutoff_hessian_lower_bound`,
  `TauCeti.PDE.integral_kHessianOp_ball_le_of_lt`, `TauCeti.PDE.integral_kHessianOp_ball_le_pow`.
* `TauCeti.PDE.elemSymmMatrix_smul_one_add_vecMulVec`, `TauCeti.PDE.hessianMatrix_radial_pow`,
  `TauCeti.PDE.supercritical_smooth_bound`, `TauCeti.PDE.supercritical_smooth_wolff_bound`.

## Source correspondence

* D. A. Labutin (2002), Duke Math. J. 111, 1–49;
  N. C. Phuc & I. E. Verbitsky (2008), Ann. of Math. 168, 859–914.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Polynomial Set
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Explicit Radial Cutoffs and Iterated IBP Mass Bound -/

section IteratedIBP

variable {N : ℕ}

/-- Smooth radial cutoff $\eta_{x_0, r_1, r_2} \in C^\infty_c(B_{r_2}(x_0))$ equal to $1$ on
$\overline{B_{r_1}(x_0)}$ and supported in $\overline{B_{(r_1 + r_2)/2}(x_0)} \subseteq
B_{r_2}(x_0)$. -/
def lpvRadCut (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let b : ℝ := (r₁ + r₂) / 2
  Real.smoothTransition ((b ^ 2 - ‖x - x₀‖ ^ 2) / (b ^ 2 - r₁ ^ 2))

theorem lpv_cd_radCut (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (lpvRadCut x₀ r₁ r₂) := by
  unfold lpvRadCut
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _)

theorem lpvRadCut_nonneg (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ lpvRadCut x₀ r₁ r₂ x :=
  Real.smoothTransition.nonneg _

theorem lpvRadCut_le_one (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : lpvRadCut x₀ r₁ r₂ x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem radialCutoff_eq_one_of_mem_closedBall (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.closedBall x₀ r₁) :
    lpvRadCut x₀ r₁ r₂ x = 1 := by
  unfold lpvRadCut
  set b : ℝ := (r₁ + r₂) / 2
  have hb : r₁ < b := by dsimp only [b]; linarith
  have hden : 0 < b ^ 2 - r₁ ^ 2 := by nlinarith
  have hnorm : ‖x - x₀‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hge1 : 1 ≤ (b ^ 2 - ‖x - x₀‖ ^ 2) / (b ^ 2 - r₁ ^ 2) := by
    rw [one_le_div hden]
    nlinarith [norm_nonneg (x - x₀)]
  exact Real.smoothTransition.one_of_one_le hge1

theorem tsupport_radialCutoff_subset_ball (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    tsupport (lpvRadCut x₀ r₁ r₂) ⊆ Metric.ball x₀ r₂ := by
  set b : ℝ := (r₁ + r₂) / 2
  have hb_gt : r₁ < b := by dsimp only [b]; linarith
  have hb_lt : b < r₂ := by dsimp only [b]; linarith
  have hden : 0 < b ^ 2 - r₁ ^ 2 := by nlinarith
  have hsub : Function.support (lpvRadCut x₀ r₁ r₂) ⊆ Metric.closedBall x₀ b := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hgt
    push Not at hgt
    apply hx
    have hle0 : (b ^ 2 - ‖x - x₀‖ ^ 2) / (b ^ 2 - r₁ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le
    exact Real.smoothTransition.zero_of_nonpos hle0
  exact (closure_minimal hsub Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball hb_lt)

theorem lpv_hcs_radCut (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    HasCompactSupport (lpvRadCut x₀ r₁ r₂) :=
  (isCompact_closedBall x₀ r₂).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_radialCutoff_subset_ball x₀ hr₁ h12).trans Metric.ball_subset_closedBall)

/-- Explicit second-derivative formula for a smooth radial composition $x \mapsto g(\|x - x_0\|^2)$:
$D^2 (g \circ \|\cdot - x_0\|^2)(x) = 2 g'(\|x - x_0\|^2) I +
4 g''(\|x - x_0\|^2) (x - x_0)(x - x_0)^\top$. -/
theorem hessianMatrix_comp_norm_sq {g : ℝ → ℝ} (x₀ x : EuclideanSpace ℝ (Fin N))
    (hg : ContDiffAt ℝ 2 g (‖x - x₀‖ ^ 2)) :
    euclidHessian (fun y ↦ g (‖y - x₀‖ ^ 2)) x =
      (2 * deriv g (‖x - x₀‖ ^ 2)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (4 * deriv (deriv g) (‖x - x₀‖ ^ 2)) •
          Matrix.vecMulVec (x - x₀).ofLp (x - x₀).ofLp := by
  have hnsq : ∀ y : EuclideanSpace ℝ (Fin N),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z - x₀‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (y - x₀)) y := fun y ↦ by
    have h1 := (hasStrictFDerivAt_norm_sq (y - x₀)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const x₀)
    have hL : (2 • innerSL ℝ (y - x₀)).comp (ContinuousLinearMap.id ℝ _) =
        (2 : ℝ) • innerSL ℝ (y - x₀) := by
      ext v; simp [two_smul]
    exact hL ▸ h1
  have h1st : ∀ᶠ y in 𝓝 x,
      fderiv ℝ (fun z ↦ g (‖z - x₀‖ ^ 2)) y =
        (2 * deriv g (‖y - x₀‖ ^ 2)) • innerSL ℝ (y - x₀) := by
    have hev_g : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g (‖y - x₀‖ ^ 2) :=
      ((continuous_id.sub continuous_const).norm.pow 2).continuousAt.eventually
        (hg.eventually (by norm_num))
    filter_upwards [hev_g] with y hy
    have hd : HasDerivAt g (deriv g (‖y - x₀‖ ^ 2)) (‖y - x₀‖ ^ 2) :=
      (hy.differentiableAt (by norm_num)).hasDerivAt
    change fderiv ℝ (g ∘ fun z ↦ ‖z - x₀‖ ^ 2) y = _
    rw [(hd.comp_hasFDerivAt y (hnsq y)).fderiv]
    ext v; simp [smul_eq_mul]; ring
  have hinner_single : ∀ (j : Fin N) (y : EuclideanSpace ℝ (Fin N)),
      innerSL ℝ (y - x₀) (EuclideanSpace.single j 1) = (y - x₀).ofLp j := fun j y ↦ by
    rw [innerSL_apply_apply, real_inner_comm, EuclideanSpace.inner_single_left]
    simp
  have hdg_cd : ContDiffAt ℝ 1 (deriv g) (‖x - x₀‖ ^ 2) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hdg_deriv : HasDerivAt (deriv g) (deriv (deriv g) (‖x - x₀‖ ^ 2)) (‖x - x₀‖ ^ 2) :=
    (hdg_cd.differentiableAt one_ne_zero).hasDerivAt
  have hdg_fderiv : HasFDerivAt (fun y ↦ 2 * deriv g (‖y - x₀‖ ^ 2))
      ((4 * deriv (deriv g) (‖x - x₀‖ ^ 2)) • innerSL ℝ (x - x₀)) x := by
    have h1 := (hdg_deriv.comp_hasFDerivAt x (hnsq x)).const_mul 2
    have hL : (2 : ℝ) • (deriv (deriv g) (‖x - x₀‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (x - x₀))) =
        (4 * deriv (deriv g) (‖x - x₀‖ ^ 2)) • innerSL ℝ (x - x₀) := by
      ext v; simp [smul_eq_mul]; ring
    exact hL ▸ h1
  ext i j
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (y - x₀).ofLp j)
      (innerSL ℝ (EuclideanSpace.single j 1)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ (y - x₀).ofLp j) =
        fun y ↦ innerSL ℝ (EuclideanSpace.single j 1) y -
          innerSL ℝ (EuclideanSpace.single j 1) x₀ := by
      ext y; simp [EuclideanSpace.inner_single_left]
    rw [heq]
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.sub_const _
  have hcongr : (fun y ↦ fderiv ℝ (fun z ↦ g (‖z - x₀‖ ^ 2)) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ (2 * deriv g (‖y - x₀‖ ^ 2)) * (y - x₀).ofLp j :=
    h1st.mono fun y hy ↦ by dsimp only; rw [hy, smul_apply, smul_eq_mul, hinner_single j y]
  rw [euclidHessian_apply, hcongr.fderiv_eq, (hdg_fderiv.fun_mul hcoord).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hinner_single i x, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  have hdelta : innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i 1) =
      if i = j then 1 else 0 := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    by_cases hij : i = j <;> simp [hij, EuclideanSpace.single]
  rw [hdelta]
  ring

/-- Universal quadratic-form Hessian bound on `lpvRadCut`: there exists $C_0 > 0$ (independent
of $N, x_0, r_1, r_2$) such that
$-(C_0 / (r_2 - r_1)^2) \|\xi\|^2 \le \xi^\top D^2 \eta_{x_0, r_1, r_2}(x)\xi$ everywhere. -/
theorem exists_radialCutoff_hessian_lower_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ →
        ∀ (x : EuclideanSpace ℝ (Fin N)) (ξ : Fin N → ℝ),
          -(C₀ / (r₂ - r₁) ^ 2) * (ξ ⬝ᵥ ξ) ≤
            ξ ⬝ᵥ (euclidHessian (lpvRadCut x₀ r₁ r₂) x *ᵥ ξ) := by
  have hcd1 : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
    (contDiff_succ_iff_deriv.mp (Real.smoothTransition.contDiff (n := 2))).2.2
  have hcd2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    (contDiff_succ_iff_deriv (n := 0)).mp hcd1 |>.2.2.continuous
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcd1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcd2.continuousOn
  set B₁ : ℝ := max M₁ 0
  set B₂ : ℝ := max M₂ 0
  have hB₁_bd : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B₁ := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 2
    · exact (Real.norm_eq_abs _ ▸ hM₁ t ht).trans (le_max_left M₁ 0)
    · have h0 : deriv Real.smoothTransition t = 0 := by
        rcases lt_or_ge t (-1) with hlt | hge
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
            Filter.mem_of_superset (Iio_mem_nhds (by linarith : t < 0)) fun s hs ↦
              Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
          rw [hev.deriv_eq, deriv_const]
        · have hgt : 2 < t := lt_of_not_ge fun hle ↦ ht ⟨hge, hle⟩
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
            Filter.mem_of_superset (Ioi_mem_nhds (by linarith : 1 < t)) fun s hs ↦
              Real.smoothTransition.one_of_one_le (le_of_lt hs)
          rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact le_max_right M₁ 0
  have hB₂_bd : ∀ t : ℝ, |deriv (deriv Real.smoothTransition) t| ≤ B₂ := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 2
    · exact (Real.norm_eq_abs _ ▸ hM₂ t ht).trans (le_max_left M₂ 0)
    · have h0 : deriv (deriv Real.smoothTransition) t = 0 := by
        rcases lt_or_ge t (-1) with hlt | hge
        · have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
            Filter.mem_of_superset (Iio_mem_nhds (by linarith : t < 0)) fun s hs ↦ by
              change deriv Real.smoothTransition s = 0
              have h2 : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
                Filter.mem_of_superset (Iio_mem_nhds hs) fun z hz ↦
                  Real.smoothTransition.zero_of_nonpos hz.le
              rw [h2.deriv_eq, deriv_const]
          rw [hev.deriv_eq, deriv_const]
        · have hgt : 2 < t := lt_of_not_ge fun hle ↦ ht ⟨hge, hle⟩
          have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
            Filter.mem_of_superset (Ioi_mem_nhds (by linarith : 1 < t)) fun s hs ↦ by
              change deriv Real.smoothTransition s = 0
              have h2 : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
                Filter.mem_of_superset (Ioi_mem_nhds hs) fun z hz ↦
                  Real.smoothTransition.one_of_one_le hz.le
              rw [h2.deriv_eq, deriv_const]
          rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact le_max_right M₂ 0
  set C₀ : ℝ := 4 * (2 * B₁ + 4 * B₂ + 1)
  have hB₁_nn : 0 ≤ B₁ := le_max_right M₁ 0
  have hB₂_nn : 0 ≤ B₂ := le_max_right M₂ 0
  refine ⟨C₀, by positivity, fun N x₀ r₁ r₂ hr₁ h12 x ξ ↦ ?_⟩
  set b : ℝ := (r₁ + r₂) / 2
  have hb_gt : r₁ < b := by dsimp only [b]; linarith
  have hb_sub : b - r₁ = (r₂ - r₁) / 2 := by dsimp only [b]; ring
  have hden : 0 < b ^ 2 - r₁ ^ 2 := by nlinarith
  let g : ℝ → ℝ := fun t ↦ Real.smoothTransition ((b ^ 2 - t) / (b ^ 2 - r₁ ^ 2))
  have hg_cd : ContDiff ℝ 2 g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hhess : euclidHessian (lpvRadCut x₀ r₁ r₂) x =
      (2 * deriv g (‖x - x₀‖ ^ 2)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (4 * deriv (deriv g) (‖x - x₀‖ ^ 2)) •
          Matrix.vecMulVec (x - x₀).ofLp (x - x₀).ofLp :=
    hessianMatrix_comp_norm_sq x₀ x hg_cd.contDiffAt
  have hdg1 : ∀ t : ℝ, deriv g t =
      -(b ^ 2 - r₁ ^ 2)⁻¹ *
        deriv Real.smoothTransition ((b ^ 2 - t) / (b ^ 2 - r₁ ^ 2)) := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (b ^ 2 - s) / (b ^ 2 - r₁ ^ 2))
        (-(b ^ 2 - r₁ ^ 2)⁻¹) t := by
      have h1 := ((hasDerivAt_const t (b ^ 2)).sub (hasDerivAt_id t)).div_const (b ^ 2 - r₁ ^ 2)
      simpa [zero_sub, neg_div, one_div] using h1
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((b ^ 2 - t) / (b ^ 2 - r₁ ^ 2)))
        ((b ^ 2 - t) / (b ^ 2 - r₁ ^ 2)) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    exact (hst.comp t hlin).deriv.trans (mul_comm _ _)
  have hdg2 : ∀ t : ℝ, deriv (deriv g) t =
      ((b ^ 2 - r₁ ^ 2) ^ 2)⁻¹ *
        deriv (deriv Real.smoothTransition) ((b ^ 2 - t) / (b ^ 2 - r₁ ^ 2)) := fun t ↦ by
    have heq : deriv g = fun s ↦ -(b ^ 2 - r₁ ^ 2)⁻¹ *
        deriv Real.smoothTransition ((b ^ 2 - s) / (b ^ 2 - r₁ ^ 2)) := funext hdg1
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ ↦ (b ^ 2 - s) / (b ^ 2 - r₁ ^ 2))
        (-(b ^ 2 - r₁ ^ 2)⁻¹) t := by
      have h1 := ((hasDerivAt_const t (b ^ 2)).sub (hasDerivAt_id t)).div_const (b ^ 2 - r₁ ^ 2)
      simpa [zero_sub, neg_div, one_div] using h1
    have hst2 : HasDerivAt (deriv Real.smoothTransition)
        (deriv (deriv Real.smoothTransition) ((b ^ 2 - t) / (b ^ 2 - r₁ ^ 2)))
        ((b ^ 2 - t) / (b ^ 2 - r₁ ^ 2)) :=
      (hcd1.differentiable one_ne_zero _).hasDerivAt
    exact ((hst2.comp t hlin).const_mul (-(b ^ 2 - r₁ ^ 2)⁻¹)).deriv.trans
      (by rw [← inv_pow]; ring)
  have hξ_nn : 0 ≤ ξ ⬝ᵥ ξ :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)
  by_cases hbx : b < ‖x - x₀‖
  · have harg_neg : (b ^ 2 - ‖x - x₀‖ ^ 2) / (b ^ 2 - r₁ ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) hden
    have hd1_0 : deriv g (‖x - x₀‖ ^ 2) = 0 := by
      rw [hdg1]
      have hev : Real.smoothTransition =ᶠ[𝓝 ((b ^ 2 - ‖x - x₀‖ ^ 2) / (b ^ 2 - r₁ ^ 2))]
          fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (Iio_mem_nhds harg_neg) fun s hs ↦
          Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const, mul_zero]
    have hd2_0 : deriv (deriv g) (‖x - x₀‖ ^ 2) = 0 := by
      rw [hdg2]
      have hev : deriv Real.smoothTransition =ᶠ[𝓝 ((b ^ 2 - ‖x - x₀‖ ^ 2) / (b ^ 2 - r₁ ^ 2))]
          fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (Iio_mem_nhds harg_neg) fun s hs ↦ by
          change deriv Real.smoothTransition s = 0
          have h2 : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
            Filter.mem_of_superset (Iio_mem_nhds hs) fun z hz ↦
              Real.smoothTransition.zero_of_nonpos hz.le
          rw [h2.deriv_eq, deriv_const]
      rw [hev.deriv_eq, deriv_const, mul_zero]
    rw [hhess, hd1_0, hd2_0, mul_zero, mul_zero, zero_smul, zero_smul, add_zero, Matrix.zero_mulVec,
      dotProduct_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hξ_nn
  · push Not at hbx
    have hden_ge1 : (b - r₁) ^ 2 ≤ b ^ 2 - r₁ ^ 2 := by nlinarith
    have hden_ge2 : (b - r₁) * b ≤ b ^ 2 - r₁ ^ 2 := by nlinarith
    have hinv1 : (b ^ 2 - r₁ ^ 2)⁻¹ ≤ ((b - r₁) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos (sub_pos.mpr hb_gt) 2) hden_ge1
    have hinv2 : ((b ^ 2 - r₁ ^ 2) ^ 2)⁻¹ * b ^ 2 ≤ ((b - r₁) ^ 2)⁻¹ := by
      have hsq : ((b - r₁) * b) ^ 2 ≤ (b ^ 2 - r₁ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith) hden_ge2 2
      have hinv := inv_anti₀ (pow_pos (by nlinarith : 0 < (b - r₁) * b) 2) hsq
      have hmul := mul_le_mul_of_nonneg_right hinv (sq_nonneg b)
      have hb_ne : b ≠ 0 := by linarith
      have hsimp : (((b - r₁) * b) ^ 2)⁻¹ * b ^ 2 = ((b - r₁) ^ 2)⁻¹ := by
        rw [mul_pow, mul_inv]; field_simp [hb_ne]
      rwa [hsimp] at hmul
    have hd1_abs : |deriv g (‖x - x₀‖ ^ 2)| ≤ B₁ * ((b - r₁) ^ 2)⁻¹ := by
      rw [hdg1, abs_mul, abs_neg, abs_inv, abs_of_pos hden]
      calc (b ^ 2 - r₁ ^ 2)⁻¹ * |deriv Real.smoothTransition _|
          ≤ (b ^ 2 - r₁ ^ 2)⁻¹ * B₁ :=
            mul_le_mul_of_nonneg_left (hB₁_bd _) (inv_nonneg.mpr hden.le)
        _ ≤ ((b - r₁) ^ 2)⁻¹ * B₁ := mul_le_mul_of_nonneg_right hinv1 hB₁_nn
        _ = B₁ * ((b - r₁) ^ 2)⁻¹ := mul_comm _ _
    have hd2_abs : |deriv (deriv g) (‖x - x₀‖ ^ 2)| * ‖x - x₀‖ ^ 2 ≤
        B₂ * ((b - r₁) ^ 2)⁻¹ := by
      rw [hdg2, abs_mul, abs_inv, abs_of_pos (pow_pos hden 2)]
      set arg := (b ^ 2 - ‖x - x₀‖ ^ 2) / (b ^ 2 - r₁ ^ 2)
      calc ((b ^ 2 - r₁ ^ 2) ^ 2)⁻¹ * |deriv (deriv Real.smoothTransition) arg| * ‖x - x₀‖ ^ 2
          ≤ ((b ^ 2 - r₁ ^ 2) ^ 2)⁻¹ * B₂ * b ^ 2 := by
            have h1 : |deriv (deriv Real.smoothTransition) arg| ≤ B₂ := hB₂_bd arg
            have h2 : ‖x - x₀‖ ^ 2 ≤ b ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
            have h3 : ((b ^ 2 - r₁ ^ 2) ^ 2)⁻¹ * |deriv (deriv Real.smoothTransition) arg| ≤
                ((b ^ 2 - r₁ ^ 2) ^ 2)⁻¹ * B₂ :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            exact mul_le_mul h3 h2 (sq_nonneg _) (by positivity)
        _ = B₂ * (((b ^ 2 - r₁ ^ 2) ^ 2)⁻¹ * b ^ 2) := by ring
        _ ≤ B₂ * ((b - r₁) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv2 hB₂_nn
    have hcs : ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 ≤ ‖x - x₀‖ ^ 2 * (ξ ⬝ᵥ ξ) := by
      let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ξ
      have h1 : (x - x₀).ofLp ⬝ᵥ ξ = inner ℝ (x - x₀) v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [v, mul_comm]
      have h2 : ‖v‖ ^ 2 = ξ ⬝ᵥ ξ := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      rw [h1, ← h2]
      have h3 := abs_real_inner_le_norm (x - x₀) v
      have hsq : |inner ℝ (x - x₀) v| ^ 2 ≤ (‖x - x₀‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs, mul_pow] at hsq
      exact hsq
    have hquad_eq : ξ ⬝ᵥ (euclidHessian (lpvRadCut x₀ r₁ r₂) x *ᵥ ξ) =
        2 * deriv g (‖x - x₀‖ ^ 2) * (ξ ⬝ᵥ ξ) +
          4 * deriv (deriv g) (‖x - x₀‖ ^ 2) * ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 := by
      rw [hhess, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 1
      have hvv : ξ ⬝ᵥ (Matrix.vecMulVec (x - x₀).ofLp (x - x₀).ofLp *ᵥ ξ) =
          ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hvv]
    have hterm1 : -(2 * B₁ * ((b - r₁) ^ 2)⁻¹) * (ξ ⬝ᵥ ξ) ≤
        2 * deriv g (‖x - x₀‖ ^ 2) * (ξ ⬝ᵥ ξ) := by
      have h1 := (abs_le.mp hd1_abs).1
      nlinarith
    have hterm2 : -(4 * B₂ * ((b - r₁) ^ 2)⁻¹) * (ξ ⬝ᵥ ξ) ≤
        4 * deriv (deriv g) (‖x - x₀‖ ^ 2) * ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 := by
      have h1 : -(|deriv (deriv g) (‖x - x₀‖ ^ 2)| * ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2) ≤
          deriv (deriv g) (‖x - x₀‖ ^ 2) * ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 := by
        have hle := neg_abs_le (deriv (deriv g) (‖x - x₀‖ ^ 2))
        nlinarith [sq_nonneg ((x - x₀).ofLp ⬝ᵥ ξ)]
      have h2 : |deriv (deriv g) (‖x - x₀‖ ^ 2)| * ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2 ≤
          B₂ * ((b - r₁) ^ 2)⁻¹ * (ξ ⬝ᵥ ξ) := by
        calc |deriv (deriv g) (‖x - x₀‖ ^ 2)| * ((x - x₀).ofLp ⬝ᵥ ξ) ^ 2
            ≤ |deriv (deriv g) (‖x - x₀‖ ^ 2)| * (‖x - x₀‖ ^ 2 * (ξ ⬝ᵥ ξ)) :=
              mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
          _ = (|deriv (deriv g) (‖x - x₀‖ ^ 2)| * ‖x - x₀‖ ^ 2) * (ξ ⬝ᵥ ξ) := by ring
          _ ≤ B₂ * ((b - r₁) ^ 2)⁻¹ * (ξ ⬝ᵥ ξ) :=
              mul_le_mul_of_nonneg_right hd2_abs hξ_nn
      linarith
    have hscale_C : (2 * B₁ + 4 * B₂) * ((b - r₁) ^ 2)⁻¹ ≤ C₀ / (r₂ - r₁) ^ 2 := by
      rw [hb_sub, div_pow, inv_div]
      have hr : 0 < (r₂ - r₁) ^ 2 := pow_pos (sub_pos.mpr h12) 2
      have h1 : (2 * B₁ + 4 * B₂) * ((2 : ℝ) ^ 2 / (r₂ - r₁) ^ 2) =
          (4 * (2 * B₁ + 4 * B₂)) / (r₂ - r₁) ^ 2 := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by dsimp only [C₀]; linarith) hr.le
    rw [hquad_eq]
    nlinarith

/-- One-step IBP bound: for $1 \le j \le k \le N$, $0 < r_1 < r_2$, and $u \in C^3(B_{r_2}(x_0))$
with $D^2 u \in \overline{\Gamma}_k$ and $-M \le u \le 0$ on $B_{r_2}(x_0)$,
$\int_{B_{r_1}(x_0)} S_j(D^2 u) \le \frac{C_0 (N - j + 1) M}{j (r_2 - r_1)^2}
\int_{B_{r_2}(x_0)} S_{j-1}(D^2 u)$. -/
private lemma integral_kHessianOp_ball_step {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkN : k ≤ N)
    {C₀ : ℝ}
    (hC₀ : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ →
      ∀ (x : EuclideanSpace ℝ (Fin N)) (ξ : Fin N → ℝ),
        -(C₀ / (r₂ - r₁) ^ 2) * (ξ ⬝ᵥ ξ) ≤
          ξ ⬝ᵥ (euclidHessian (lpvRadCut x₀ r₁ r₂) x *ᵥ ξ))
    (hC₀_pos : 0 < C₀) (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ M : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 3 u (Metric.ball x₀ r₂))
    (hu_adm : ∀ x ∈ Metric.ball x₀ r₂, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_nonpos : ∀ x ∈ Metric.ball x₀ r₂, u x ≤ 0)
    (hu_lower : ∀ x ∈ Metric.ball x₀ r₂, -M ≤ u x)
    (hint_j : IntegrableOn (fun x ↦ kHessianOp j u x) (Metric.ball x₀ r₂))
    (hint_prev : IntegrableOn (fun x ↦ kHessianOp (j - 1) u x) (Metric.ball x₀ r₂)) :
    (∫ x in Metric.ball x₀ r₁, kHessianOp j u x) ≤
      (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / ((j : ℝ) * (r₂ - r₁) ^ 2)) *
        ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x := by
  let η : EuclideanSpace ℝ (Fin N) → ℝ := lpvRadCut x₀ r₁ r₂
  have hη_cd : ContDiff ℝ 2 η := lpv_cd_radCut x₀ r₁ r₂ 2
  have hη_cs : HasCompactSupport η := lpv_hcs_radCut x₀ hr₁ h12
  have hη_sub : tsupport η ⊆ Metric.ball x₀ r₂ := tsupport_radialCutoff_subset_ball x₀ hr₁ h12
  have hibp := mul_integral_mul_kHessianOp_eq_trace_hessian_cutoff Metric.isOpen_ball hu hη_cd
    hη_cs hη_sub hj1
  have hM_nn : 0 ≤ M := by
    have h0 := hu_nonpos x₀ (Metric.mem_ball_self (hr₁.trans h12))
    have h1 := hu_lower x₀ (Metric.mem_ball_self (hr₁.trans h12))
    linarith
  have hSj_nn : ∀ x ∈ Metric.ball x₀ r₂, 0 ≤ kHessianOp j u x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x hx)).2 j hj1 hjk
  have hSprev_nn : ∀ x ∈ Metric.ball x₀ r₂, 0 ≤ kHessianOp (j - 1) u x := fun x hx ↦ by
    by_cases hj1' : j = 1
    · subst hj1'; simp
    · rw [kHessianOp_def]
      exact ((isKAdmissibleMatrix_iff k _).mp (hu_adm x hx)).2 (j - 1) (by omega) (by omega)
  have hη_int : IntegrableOn (fun x ↦ η x * kHessianOp j u x) (Metric.ball x₀ r₂) :=
    hint_j.bdd_mul (c := 1) hη_cd.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (lpvRadCut_nonneg x₀ r₁ r₂ x)]
      exact lpvRadCut_le_one x₀ r₁ r₂ x)
  have hlhs_ge : (∫ x in Metric.ball x₀ r₁, kHessianOp j u x) ≤
      ∫ x in Metric.ball x₀ r₂, η x * kHessianOp j u x := by
    calc (∫ x in Metric.ball x₀ r₁, kHessianOp j u x)
        = ∫ x in Metric.ball x₀ r₁, η x * kHessianOp j u x := by
          refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
          dsimp only [η]
          rw [radialCutoff_eq_one_of_mem_closedBall x₀ hr₁ h12 (Metric.ball_subset_closedBall hx),
            one_mul]
      _ ≤ ∫ x in Metric.ball x₀ r₂, η x * kHessianOp j u x :=
          setIntegral_mono_set hη_int
            ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦
              mul_nonneg (lpvRadCut_nonneg x₀ r₁ r₂ x) (hSj_nn x hx)))
            (Eventually.of_forall (Metric.ball_subset_ball h12.le))
  have hrhs_pt : ∀ x ∈ Metric.ball x₀ r₂,
      u x * (kwNewtonTensor (j - 1) (euclidHessian u x) * euclidHessian η x).trace ≤
        (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) * kHessianOp (j - 1) u x := by
    intro x hx
    set c : ℝ := C₀ / (r₂ - r₁) ^ 2
    have hP_herm : (euclidHessian η x + c • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one, hessianMatrix_isHermitian_of_contDiffAt hη_cd.contDiffAt]
    have hP_psd : ∀ ξ : Fin N → ℝ,
        0 ≤ ξ ⬝ᵥ ((euclidHessian η x + c • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ ξ) := fun ξ ↦ by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      linarith [hC₀ x₀ hr₁ h12 x ξ]
    have hT_psd : ∀ ξ : Fin N → ℝ,
        0 ≤ ξ ⬝ᵥ (kwNewtonTensor (j - 1) (euclidHessian u x) *ᵥ ξ) :=
      newtonTensor_posSemidef_of_isKAdmissible hkN (hu_adm x hx) (by omega)
    have htr_nn := trace_mul_nonneg_of_posSemidef hT_psd hP_herm hP_psd
    rw [mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, kw_trace_newtonTensor] at htr_nn
    have hN_eq : (N - (j - 1) : ℕ) = N - j + 1 := by omega
    rw [hN_eq] at htr_nn
    have hux_le0 : u x ≤ 0 := hu_nonpos x hx
    have hneg_u_le : -u x ≤ M := by linarith [hu_lower x hx]
    have htr_ge : -(c * ((N - j + 1 : ℕ) : ℝ) * kHessianOp (j - 1) u x) ≤
        (kwNewtonTensor (j - 1) (euclidHessian u x) * euclidHessian η x).trace := by
      rw [kHessianOp_def]; linarith
    have hmul1 : u x * (kwNewtonTensor (j - 1) (euclidHessian u x) * euclidHessian η x).trace ≤
        (-u x) * (c * ((N - j + 1 : ℕ) : ℝ) * kHessianOp (j - 1) u x) := by nlinarith
    have hmul2 : (-u x) * (c * ((N - j + 1 : ℕ) : ℝ) * kHessianOp (j - 1) u x) ≤
        M * (c * ((N - j + 1 : ℕ) : ℝ) * kHessianOp (j - 1) u x) :=
      mul_le_mul_of_nonneg_right hneg_u_le
        (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (hSprev_nn x hx))
    have heq_const : M * (c * ((N - j + 1 : ℕ) : ℝ) * kHessianOp (j - 1) u x) =
        (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) * kHessianOp (j - 1) u x := by
      dsimp only [c]; ring
    linarith
  have hrhs_int : IntegrableOn (fun x ↦ u x * (kwNewtonTensor (j - 1) (euclidHessian u x) *
      euclidHessian η x).trace) (Metric.ball x₀ r₂) := by
    classical
    let B : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      if x ∈ Metric.ball x₀ r₂ then
        u x * (kwNewtonTensor (j - 1) (euclidHessian u x) * euclidHessian η x).trace
      else 0
    have hB_supp : tsupport B ⊆ tsupport η := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport η)
      by_contra hnot
      apply hx; simp only [B]; split_ifs
      · have hH0 : euclidHessian η x = 0 := by
          ext a b
          have hev : (fun y ↦ fderiv ℝ η y (EuclideanSpace.single b 1)) =ᶠ[𝓝 x]
              fun _ ↦ (0 : ℝ) :=
            Filter.mem_of_superset ((isClosed_tsupport η).isOpen_compl.mem_nhds hnot) fun y hy ↦ by
              change fderiv ℝ η y (EuclideanSpace.single b 1) = 0
              rw [fderiv_of_notMem_tsupport ℝ hy]; simp
          rw [euclidHessian_apply, hev.fderiv_eq, fderiv_const_apply, zero_apply]
          rfl
        rw [hH0, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
      · rfl
    have hB_cont_on : ContinuousOn B (Metric.ball x₀ r₂) := by
      refine ContinuousOn.congr (f := fun x ↦ u x * (kwNewtonTensor (j - 1) (euclidHessian u x) *
          euclidHessian η x).trace) ?_ (fun x hx ↦ by simp only [B, hx, ↓reduceIte])
      have hHu := (contDiffOn_hessianMatrix (n := 1) Metric.isOpen_ball hu).continuousOn
      have hHη := (contDiffOn_hessianMatrix (n := 0) isOpen_univ hη_cd.contDiffOn).continuousOn.mono
        (subset_univ (Metric.ball x₀ r₂))
      have hT := (contDiff_newtonTensor (N := N) (r := (0 : WithTop ℕ∞)) (j - 1)).continuous
        |>.comp_continuousOn hHu
      have htr : Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.trace := continuous_trace_matrix
      exact hu.continuousOn.mul (htr.comp_continuousOn (hT.mul hHη))
    have hB_cont : Continuous B :=
      (contDiff_indicator_of_tsupport_subset (n := 0) Metric.isOpen_ball
        (contDiffOn_zero.mpr hB_cont_on) (hB_supp.trans hη_sub)
        (fun x hx ↦ by simp only [B, hx, ↓reduceIte])).continuous
    exact (hB_cont.integrable_of_hasCompactSupport
      (hη_cs.of_isClosed_subset (isClosed_tsupport B) hB_supp)).integrableOn.congr_fun
      (fun x hx ↦ by simp only [B, hx, ↓reduceIte]) measurableSet_ball
  have hrhs_le : (∫ x in Metric.ball x₀ r₂, u x * (kwNewtonTensor (j - 1) (euclidHessian u x) *
        euclidHessian η x).trace) ≤
      (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) *
        ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hrhs_int (hint_prev.const_mul _) measurableSet_ball hrhs_pt
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul_le : (j : ℝ) * (∫ x in Metric.ball x₀ r₁, kHessianOp j u x) ≤
      (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) *
        ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x := by
    calc (j : ℝ) * (∫ x in Metric.ball x₀ r₁, kHessianOp j u x)
        ≤ (j : ℝ) * (∫ x in Metric.ball x₀ r₂, η x * kHessianOp j u x) :=
          mul_le_mul_of_nonneg_left hlhs_ge hj_pos.le
      _ = ∫ x in Metric.ball x₀ r₂, u x * (kwNewtonTensor (j - 1) (euclidHessian u x) *
            euclidHessian η x).trace := hibp
      _ ≤ (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) *
            ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x := hrhs_le
  have hdiv := mul_le_mul_of_nonneg_left hmul_le (inv_pos.mpr hj_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hj_pos.ne', one_mul] at hdiv
  have heq : (j : ℝ)⁻¹ * ((C₀ * ((N - j + 1 : ℕ) : ℝ) * M / (r₂ - r₁) ^ 2) *
      ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x) =
      (C₀ * ((N - j + 1 : ℕ) : ℝ) * M / ((j : ℝ) * (r₂ - r₁) ^ 2)) *
        ∫ x in Metric.ball x₀ r₂, kHessianOp (j - 1) u x := by
    field_simp [hj_pos.ne', (sub_pos.mpr h12).ne']
  linarith

/-- **General Iterated IBP Mass Bound** on concentric balls $B_{r_1}(x_0) \subset B_{r_2}(x_0)$:
for $j \le k \le N$, there exists $C(N, j) > 0$ such that for all $x_0$, $0 < r_1 < r_2$, $M \ge 0$,
and $u \in C^3(\overline{B_{r_2}(x_0)})$ (i.e. $C^3$ on an open ball $B_R(x_0)$ with $R > r_2$, or
$C^3$ on $B_{r_2}$ with integrable $S_m$) with $D^2 u \in \overline{\Gamma}_k$ and $-M \le u \le 0$
on $B_{r_2}(x_0)$,
$\int_{B_{r_1}(x_0)} S_j(D^2 u) \le C(N, j)\, r_2^N (r_2 - r_1)^{-2j} M^j$. -/
theorem integral_kHessianOp_ball_le_of_lt (N j : ℕ) (hjN : j ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ}, j ≤ k → k ≤ N →
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ M : ℝ}, 0 < r₁ → r₁ < r₂ →
      ∀ {D : Set (EuclideanSpace ℝ (Fin N))}, IsOpen D → Metric.closedBall x₀ r₂ ⊆ D →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u D →
        (∀ x ∈ Metric.ball x₀ r₂, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ r₂, u x ≤ 0) →
        (∀ x ∈ Metric.ball x₀ r₂, -M ≤ u x) →
        (∫ x in Metric.ball x₀ r₁, kHessianOp j u x) ≤
          C * r₂ ^ N * ((r₂ - r₁) ^ (2 * j))⁻¹ * M ^ j := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_radialCutoff_hessian_lower_bound
  induction j with
  | zero =>
    set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
    have hω_pos : 0 < ω :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    refine ⟨ω, hω_pos, fun {k} _ _ x₀ r₁ r₂ M hr₁ h12 D _ _ u _ _ _ _ ↦ ?_⟩
    simp only [kHessianOp_zero_deg, mul_zero, pow_zero, inv_one, mul_one]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    have hvol1 : volume.real (Metric.ball x₀ r₁) = ω * r₁ ^ N := by
      rw [Measure.real, Measure.addHaar_ball_of_pos volume x₀ hr₁, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr₁.le _), mul_comm]
      rfl
    rw [hvol1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le h12.le N) hω_pos.le
  | succ j ih =>
    obtain ⟨Cprev, hCprev_pos, hCprev⟩ := ih (by omega)
    set Cnew : ℝ := C₀ * ((N - (j + 1) + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j + 1)) *
      Cprev
    have hN_pos : (0 : ℝ) < ((N - (j + 1) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    refine ⟨Cnew, by positivity, fun {k} hjk hkN x₀ r₁ r₂ M hr₁ h12 D hDo hclD u hu hu_adm hu_np
        hu_lo ↦ ?_⟩
    set rmid : ℝ := (r₁ + r₂) / 2
    have h1m : r₁ < rmid := by dsimp only [rmid]; linarith
    have hm2 : rmid < r₂ := by dsimp only [rmid]; linarith
    have hrmid_pos : 0 < rmid := hr₁.trans h1m
    have hM_nn : 0 ≤ M := by
      have h0 := hu_np x₀ (Metric.mem_ball_self (hr₁.trans h12))
      have h1 := hu_lo x₀ (Metric.mem_ball_self (hr₁.trans h12))
      linarith
    have hint_m : ∀ m : ℕ, IntegrableOn (fun x ↦ kHessianOp m u x) (Metric.ball x₀ rmid) :=
      fun m ↦ by
      have hHu := (contDiffOn_hessianMatrix (n := 1) hDo hu).continuousOn
      have hcont : ContinuousOn (fun x ↦ kHessianOp m u x) (Metric.closedBall x₀ r₂) := by
        simp_rw [kHessianOp_def]
        exact ((contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) m).continuous
          |>.comp_continuousOn hHu).mono hclD
      exact (hcont.integrableOn_compact (isCompact_closedBall x₀ r₂)).mono_set
        ((Metric.ball_subset_ball hm2.le).trans Metric.ball_subset_closedBall)
    have hsub_mid : Metric.ball x₀ rmid ⊆ Metric.ball x₀ r₂ := Metric.ball_subset_ball hm2.le
    have hstep1 := integral_kHessianOp_ball_step (j := j + 1) (Nat.succ_pos j) hjk hkN
      (fun y₀ {a b} ha hab x ξ ↦ hC₀ N y₀ ha hab x ξ) hC₀_pos x₀ hr₁ h1m
      (hu.mono (hsub_mid.trans (Metric.ball_subset_closedBall.trans hclD)))
      (fun x hx ↦ hu_adm x (hsub_mid hx))
      (fun x hx ↦ hu_np x (hsub_mid hx))
      (fun x hx ↦ hu_lo x (hsub_mid hx))
      (hint_m (j + 1)) (hint_m j)
    have hprev := hCprev (by omega) hkN x₀ hrmid_pos hm2 hDo hclD hu hu_adm hu_np hu_lo
    have hcoef_nn : 0 ≤ C₀ * ((N - (j + 1) + 1 : ℕ) : ℝ) * M /
        (((j + 1 : ℕ) : ℝ) * (rmid - r₁) ^ 2) :=
      by positivity
    have hcomb := hstep1.trans (mul_le_mul_of_nonneg_left hprev hcoef_nn)
    have hdiff1 : rmid - r₁ = (r₂ - r₁) / 2 := by dsimp only [rmid]; ring
    have hdiff2 : r₂ - rmid = (r₂ - r₁) / 2 := by dsimp only [rmid]; ring
    have hr_ne : r₂ - r₁ ≠ 0 := (sub_pos.mpr h12).ne'
    have hident : (C₀ * ((N - (j + 1) + 1 : ℕ) : ℝ) * M / (((j + 1 : ℕ) : ℝ) * (rmid - r₁) ^ 2)) *
        (Cprev * r₂ ^ N * ((r₂ - rmid) ^ (2 * j))⁻¹ * M ^ j) =
        Cnew * r₂ ^ N * ((r₂ - r₁) ^ (2 * (j + 1)))⁻¹ * M ^ (j + 1) := by
      dsimp only [Cnew]
      rw [hdiff1, hdiff2, div_pow, div_pow, inv_div, pow_succ M j,
        show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, pow_add, mul_inv]
      field_simp [hj_pos.ne', hr_ne]
    linarith

/-- **Half-ball Iterated IBP Mass Bound**: for $j \le k \le N$, there exists $C(N, j) > 0$ such
that for every $x_0$, $r > 0$, $M \ge 0$, and $u \in C^3(D)$ on open
$D \supseteq \overline{B_r(x_0)}$
with $D^2 u \in \overline{\Gamma}_k$ and $-M \le u \le 0$ on $B_r(x_0)$,
$\int_{B_{r/2}(x_0)} S_j(D^2 u)\,dx \le C(N, j)\, r^{N - 2j}\, M^j$. -/
theorem integral_kHessianOp_ball_le_pow (N j : ℕ) (hjN : j ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ}, j ≤ k → k ≤ N →
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r M : ℝ}, 0 < r →
      ∀ {D : Set (EuclideanSpace ℝ (Fin N))}, IsOpen D → Metric.closedBall x₀ r ⊆ D →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 u D →
        (∀ x ∈ Metric.ball x₀ r, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ r, u x ≤ 0) →
        (∀ x ∈ Metric.ball x₀ r, -M ≤ u x) →
        (∫ x in Metric.ball x₀ (r / 2), kHessianOp j u x) ≤
          C * r ^ ((N : ℝ) - 2 * (j : ℝ)) * M ^ j := by
  obtain ⟨C, hC_pos, hC⟩ := integral_kHessianOp_ball_le_of_lt N j hjN
  refine ⟨C * (2 : ℝ) ^ (2 * j), by positivity,
    fun {k} hjk hkN x₀ r M hr D hDo hclD u hu hu_adm hu_np hu_lo ↦ ?_⟩
  have h1 := hC hjk hkN x₀ (half_pos hr) (half_lt_self hr) hDo hclD hu hu_adm hu_np hu_lo
  have hsub : r - r / 2 = r / 2 := by ring
  rw [hsub, div_pow, inv_div] at h1
  have hrpow : r ^ N * ((2 : ℝ) ^ (2 * j) / r ^ (2 * j)) =
      (2 : ℝ) ^ (2 * j) * r ^ ((N : ℝ) - 2 * (j : ℝ)) := by
    rw [Real.rpow_sub hr, Real.rpow_natCast r N,
      show (2 : ℝ) * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast r (2 * j)]
    field_simp [pow_ne_zero (2 * j) hr.ne']
  calc (∫ x in Metric.ball x₀ (r / 2), kHessianOp j u x)
      ≤ C * r ^ N * ((2 : ℝ) ^ (2 * j) / r ^ (2 * j)) * M ^ j := h1
    _ = C * (r ^ N * ((2 : ℝ) ^ (2 * j) / r ^ (2 * j))) * M ^ j := by ring
    _ = (C * (2 : ℝ) ^ (2 * j)) * r ^ ((N : ℝ) - 2 * (j : ℝ)) * M ^ j := by rw [hrpow]; ring

end IteratedIBP

/-! ### 2. Rank-One Radial $S_j$ Formula and Supercritical ($2k > N$) Smooth Wolff Bound -/

section RadialAndSupercritical

variable {N : ℕ}

/-- Exact elementary symmetric polynomial of a scalar-plus-rank-one matrix $a I + b u u^\top$:
for $1 \le j \le N$,
$S_j(a I + b u u^\top) = a^{j-1} \bigl(\binom{N}{j} a + \binom{N - 1}{j - 1} b \|u\|^2\bigr)$. -/
theorem elemSymmMatrix_smul_one_add_vecMulVec {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (a b : ℝ) (u : Fin N → ℝ) :
    elemSymmMatrix j (a • (1 : Matrix (Fin N) (Fin N) ℝ) + b • Matrix.vecMulVec u u) =
      a ^ (j - 1) * ((Nat.choose N j : ℝ) * a +
        (Nat.choose (N - 1) (j - 1) : ℝ) * b * (u ⬝ᵥ u)) := by
  let M : Matrix (Fin N) (Fin N) ℝ := a • 1 + b • Matrix.vecMulVec u u
  let p : ℝ[X] := ∑ m ∈ Finset.range (N + 1), Polynomial.C (elemSymmMatrix m M) * Polynomial.X ^ m
  let q : ℝ[X] := (1 + Polynomial.C a * Polynomial.X) ^ (N - 1) *
    (1 + Polynomial.C (a + b * (u ⬝ᵥ u)) * Polynomial.X)
  have hp_eval : ∀ s : ℝ, p.eval s = (1 + s • M).det := fun s ↦ by
    rw [det_one_add_smul_eq]
    change (Polynomial.evalRingHom s) p = _
    simp only [p, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X, elemSymmMatrixR_real]
  have hpq_eval : ∀ s : ℝ, 1 + s * a ≠ 0 → p.eval s = q.eval s := fun s hsa ↦ by
    rw [hp_eval s]
    have hsplit : 1 + s • M = (1 + s * a) •
        ((1 : Matrix (Fin N) (Fin N) ℝ) +
          Matrix.replicateCol Unit ((s * b / (1 + s * a)) • u) *
            Matrix.replicateRow Unit u) := by
      ext r c
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hrc : r = c
      · simp [hrc]; field_simp [hsa]; ring
      · simp [hrc]; field_simp [hsa]
    rw [hsplit, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
    have hq_ev : q.eval s = (1 + a * s) ^ (N - 1) * (1 + (a + b * (u ⬝ᵥ u)) * s) := by
      simp [q]
    rw [hq_ev]
    have hNpow : (1 + s * a) ^ N = (1 + s * a) ^ (N - 1) * (1 + s * a) := by
      conv_lhs => rw [← Nat.sub_add_cancel (hj1.trans hjN), pow_succ]
    rw [hNpow, mul_assoc]
    have hlin : (1 + s * a) * (1 + s * b / (1 + s * a) * (u ⬝ᵥ u)) =
        1 + (a + b * (u ⬝ᵥ u)) * s := by
      field_simp [hsa]; ring
    rw [hlin, mul_comm s a]
  have hpq : p = q := by
    by_contra hne
    have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
    have hinf : ({s : ℝ | 1 + s * a ≠ 0}).Infinite := by
      by_cases ha : a = 0
      · simp [ha, Set.infinite_univ]
      · have heq : {s : ℝ | 1 + s * a ≠ 0} = Set.univ \ {-a⁻¹} := by
          ext s; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
            true_and, ne_eq]
          constructor <;> intro h hbad
          · apply h; rw [hbad, neg_mul, inv_mul_cancel₀ ha, add_neg_cancel]
          · apply h; have : s * a = -1 := by linarith
            calc s = (s * a) * a⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
              _ = -a⁻¹ := by rw [this, neg_one_mul]
        rw [heq]
        exact Set.Infinite.sdiff Set.infinite_univ (Set.finite_singleton _)
    have hsub : {s : ℝ | 1 + s * a ≠ 0} ⊆ ((p - q).roots.toFinset : Set ℝ) := fun s hs ↦
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr (by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, hpq_eval s hs, sub_self])))
    exact hinf (((p - q).roots.toFinset.finite_toSet).subset hsub)
  have hp_coeff : p.coeff j = elemSymmMatrix j M := by
    rw [show p.coeff j = (Polynomial.lcoeff ℝ j) p from rfl, map_sum, Finset.sum_eq_single j]
    · simp [Polynomial.lcoeff]
    · intro m _ hmj
      simp [Polynomial.lcoeff, Ne.symm hmj]
    · intro hj_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjN)) hj_not
  have hpow_coeff : ∀ m : ℕ, ((1 + Polynomial.C a * Polynomial.X) ^ (N - 1)).coeff m =
      (Nat.choose (N - 1) m : ℝ) * a ^ m := fun m ↦ by
    rw [add_comm, add_pow]
    change (Polynomial.lcoeff ℝ m) _ = _
    rw [map_sum]
    by_cases hm : m ≤ N - 1
    · rw [Finset.sum_eq_single m]
      · simp only [one_pow, mul_one, mul_pow, ← map_pow, Polynomial.lcoeff_apply]
        rw [mul_comm _ ((Nat.choose (N - 1) m : ℝ[X])), ← Polynomial.C_eq_natCast, ← mul_assoc,
          ← map_mul, Polynomial.coeff_C_mul_X_pow]
        simp [mul_comm]
      · intro i _ him
        simp only [one_pow, mul_one, mul_pow, ← map_pow, Polynomial.lcoeff_apply]
        rw [mul_comm _ ((Nat.choose (N - 1) i : ℝ[X])), ← Polynomial.C_eq_natCast, ← mul_assoc,
          ← map_mul, Polynomial.coeff_C_mul_X_pow]
        simp [Ne.symm him]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
    · have hgt : N - 1 < m := Nat.lt_of_not_ge hm
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
      simp only [one_pow, mul_one, mul_pow, ← map_pow, Polynomial.lcoeff_apply]
      rw [mul_comm _ ((Nat.choose (N - 1) i : ℝ[X])), ← Polynomial.C_eq_natCast, ← mul_assoc,
        ← map_mul, Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm him]
  have hq_coeff : q.coeff j =
      ((1 + Polynomial.C a * Polynomial.X) ^ (N - 1)).coeff j +
        (a + b * (u ⬝ᵥ u)) *
          ((1 + Polynomial.C a * Polynomial.X) ^ (N - 1)).coeff (j - 1) := by
    dsimp only [q]
    rw [mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc]
    congr 1
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj_eq]
    rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    ring
  have hcomb : elemSymmMatrix j M =
      (Nat.choose (N - 1) j : ℝ) * a ^ j +
        (a + b * (u ⬝ᵥ u)) * ((Nat.choose (N - 1) (j - 1) : ℝ) * a ^ (j - 1)) := by
    rw [← hp_coeff, hpq, hq_coeff, hpow_coeff j, hpow_coeff (j - 1)]
  have hpascal : (Nat.choose N j : ℝ) =
      (Nat.choose (N - 1) (j - 1) : ℝ) + (Nat.choose (N - 1) j : ℝ) := by
    have hnat : Nat.choose N j = Nat.choose (N - 1) (j - 1) + Nat.choose (N - 1) j := by
      have h1 : (N - 1) + 1 = N := by omega
      have h2 : (j - 1) + 1 = j := by omega
      have h3 := Nat.choose_succ_succ (N - 1) (j - 1)
      rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, h1, h2] at h3
    exact_mod_cast hnat
  have hapow : a ^ j = a ^ (j - 1) * a := by
    conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
  rw [hcomb, hpascal, hapow]
  ring

/-- Explicit Hessian of the regularized radial power $x \mapsto (\|x - x_0\|^2 + \delta^2)^p$
for $\delta > 0$ and any $p \in \mathbb{R}$. -/
theorem hessianMatrix_radial_pow (x₀ x : EuclideanSpace ℝ (Fin N)) {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    euclidHessian (fun y ↦ (‖y - x₀‖ ^ 2 + δ ^ 2) ^ p) x =
      (2 * p * (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (p - 2)) •
        ((‖x - x₀‖ ^ 2 + δ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) +
          (2 * (p - 1)) • Matrix.vecMulVec (x - x₀).ofLp (x - x₀).ofLp) := by
  let g : ℝ → ℝ := fun t ↦ (t + δ ^ 2) ^ p
  have hs_pos : 0 < ‖x - x₀‖ ^ 2 + δ ^ 2 := by positivity
  have hg_cd : ContDiffAt ℝ 2 g (‖x - x₀‖ ^ 2) :=
    (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne hs_pos.ne'
  have hdg1 : ∀ t : ℝ, 0 < t + δ ^ 2 → deriv g t = p * (t + δ ^ 2) ^ (p - 1) := fun t ht ↦ by
    have h1 := ((hasDerivAt_id t).add_const (δ ^ 2)).rpow_const (p := p) (Or.inl ht.ne')
    simpa [g] using h1.deriv
  have hdg2 : deriv (deriv g) (‖x - x₀‖ ^ 2) =
      p * (p - 1) * (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (p - 2) := by
    have hev : deriv g =ᶠ[𝓝 (‖x - x₀‖ ^ 2)] fun t ↦ p * (t + δ ^ 2) ^ (p - 1) :=
      Filter.mem_of_superset (Ioi_mem_nhds (by linarith [sq_pos_of_pos hδ] : -(δ ^ 2) <
        ‖x - x₀‖ ^ 2)) fun t ht ↦ hdg1 t (by linarith [Set.mem_Ioi.mp ht])
    rw [hev.deriv_eq]
    have h1 := (((hasDerivAt_id (‖x - x₀‖ ^ 2)).add_const (δ ^ 2)).rpow_const (p := p - 1)
      (Or.inl hs_pos.ne')).const_mul p
    have h2 := h1.deriv
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp] at h2
    simpa [mul_assoc] using h2
  have hhess := hessianMatrix_comp_norm_sq x₀ x hg_cd
  rw [show (fun y ↦ (‖y - x₀‖ ^ 2 + δ ^ 2) ^ p) = fun y ↦ g (‖y - x₀‖ ^ 2) from rfl, hhess,
    hdg1 _ hs_pos, hdg2]
  have hrpow : (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (p - 1) =
      (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (p - 2) * (‖x - x₀‖ ^ 2 + δ ^ 2) := by
    conv_rhs => rhs; rw [← Real.rpow_one (‖x - x₀‖ ^ 2 + δ ^ 2)]
    rw [← Real.rpow_add hs_pos]
    congr 1; ring
  rw [smul_add, smul_smul, smul_smul, hrpow]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- **Supercritical ($2k > N$) Smooth Global Bound**: for $1 \le k \le N$ with $2k > N$, there
exists a dimensional constant $C(N, k) > 0$ such that for every bounded open set $U$ with
compact closure $\overline{U} \subseteq D$ ($D$ open), every $w \in C^3(D)$ with
$D^2 w \in \overline{\Gamma}_k$ on $D$ and $w \ge 0$ on $\partial U$, every $x_0 \in U$, and every
$R > 0$ with $U \subseteq B_R(x_0)$,
$-w(x_0) \le C(N, k) \bigl(R^{2k - N} \int_U S_k(D^2 w)\bigr)^{1/k}$. -/
theorem supercritical_smooth_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (h2k : N < 2 * k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U D : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U → IsOpen D →
        IsCompact (closure U) → closure U ⊆ D →
        ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 w D →
          (∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian w x)) →
          (∀ x ∈ frontier U, 0 ≤ w x) →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ}, x₀ ∈ U → 0 < R → U ⊆ Metric.ball x₀ R →
            -w x₀ ≤ C * (R ^ (2 * k - N) * ∫ x in U, kHessianOp k w x) ^ ((k : ℝ)⁻¹) := by
  have hN_pos : 0 < N := by omega
  have : NeZero N := ⟨hN_pos.ne'⟩
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  set α : ℝ := 2 - (N : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := by
    dsimp only [α]
    rw [sub_pos, div_lt_iff₀ hk_pos]
    have h2k' : (N : ℝ) < 2 * (k : ℝ) := by exact_mod_cast h2k
    linarith
  have hch_pos : (0 : ℝ) < (Nat.choose N k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  set c_vol : ℝ := α ^ k * (Nat.choose N k : ℝ) * (2 : ℝ) ^ (-(N : ℝ) / 2 - 1) * ω
  have hc_vol_pos : 0 < c_vol := by positivity
  set C : ℝ := 2 * (5 : ℝ) ^ (α / 2) * c_vol ^ (-(k : ℝ)⁻¹)
  refine ⟨C, by positivity,
    fun {U D} hUo hDo hU_comp hU_sub w hw hw_adm hw_fr {x₀ R} hx₀ hR hUR ↦ ?_⟩
  have hint_U : IntegrableOn (fun x ↦ kHessianOp k w x) U := by
    have hHw := (contDiffOn_hessianMatrix (n := 1) hDo hw).continuousOn
    have hcont : ContinuousOn (fun x ↦ kHessianOp k w x) (closure U) := by
      simp_rw [kHessianOp_def]
      exact ((contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) k).continuous
        |>.comp_continuousOn hHw).mono hU_sub
    exact (hcont.integrableOn_compact hU_comp).mono_set subset_closure
  have hint_nn : 0 ≤ ∫ x in U, kHessianOp k w x :=
    setIntegral_nonneg hUo.measurableSet fun x hx ↦ by
      rw [kHessianOp_def]
      exact ((isKAdmissibleMatrix_iff k _).mp (hw_adm x (hU_sub (subset_closure hx)))).2 k hk1
        le_rfl
  by_cases hw0 : 0 ≤ w x₀
  · exact (neg_nonpos.mpr hw0).trans (mul_nonneg (by positivity) (Real.rpow_nonneg
      (mul_nonneg (pow_nonneg hR.le _) hint_nn) _))
  · push Not at hw0
    set m₀ : ℝ := -w x₀
    have hm₀_pos : 0 < m₀ := neg_pos.mpr hw0
    have hcont_w : ContinuousAt w x₀ := hw.continuousOn.continuousAt (hDo.mem_nhds
      (hU_sub (subset_closure hx₀)))
    have hev : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ w x < -(m₀ / 2) :=
      Filter.Eventually.and (hUo.mem_nhds hx₀)
        (hcont_w.eventually (Iio_mem_nhds (by dsimp only [m₀]; linarith)))
    rcases Metric.mem_nhds_iff.mp hev with ⟨δ₀, hδ₀, hball_δ₀⟩
    set δ : ℝ := min δ₀ R
    have hδ_pos : 0 < δ := lt_min hδ₀ hR
    have hδ_leR : δ ≤ R := min_le_right _ _
    set p : ℝ := α / 2
    let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      (‖x - x₀‖ ^ 2 + δ ^ 2) ^ p - ((2 * R) ^ 2 + δ ^ 2) ^ p
    have hφ_cd : ContDiff ℝ 3 φ :=
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const)
        |>.rpow_const_of_ne (fun x ↦ (by positivity : (0 : ℝ) < ‖x - x₀‖ ^ 2 + δ ^ 2).ne')
        |>.sub contDiff_const
    set A : ℝ := m₀ / (2 * ((2 * R) ^ 2 + δ ^ 2) ^ p)
    have hA_pos : 0 < A := div_pos hm₀_pos (by positivity)
    let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ A * φ x
    have hv_cd : ContDiff ℝ 3 v := contDiff_const.mul hφ_cd
    have hφ_hess : ∀ x : EuclideanSpace ℝ (Fin N),
        euclidHessian φ x =
          (α * (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (p - 2)) •
            ((‖x - x₀‖ ^ 2 + δ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) +
              (α - 2) • Matrix.vecMulVec (x - x₀).ofLp (x - x₀).ofLp) := fun x ↦ by
      have hsub : φ = fun y ↦ (‖y - x₀‖ ^ 2 + δ ^ 2) ^ p + (-((2 * R) ^ 2 + δ ^ 2) ^ p) :=
        funext fun y ↦ sub_eq_add_neg ..
      rw [hsub, euclidHessian_add_const, hessianMatrix_radial_pow x₀ x hδ_pos p]
      have h2p : 2 * p = α := by dsimp only [p]; ring
      have h2p1 : 2 * (p - 1) = α - 2 := by dsimp only [p]; ring
      rw [h2p, h2p1]
    have hSφ_formula : ∀ (x : EuclideanSpace ℝ (Fin N)) {j : ℕ}, 1 ≤ j → j ≤ k →
        elemSymmMatrix j (euclidHessian φ x) =
          α ^ j * (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (j * (p - 2)) *
            (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (j - 1) * (Nat.choose N j : ℝ) *
              (δ ^ 2 + (1 - (j : ℝ) / (k : ℝ)) * ‖x - x₀‖ ^ 2) := by
      intro x j hj1 hjk
      have hs_pos : 0 < ‖x - x₀‖ ^ 2 + δ ^ 2 := by positivity
      rw [hφ_hess x, kw_elemSymm_smul,
        elemSymmMatrix_smul_one_add_vecMulVec hj1 (hjk.trans hkN)]
      have hdot : (x - x₀).ofLp ⬝ᵥ (x - x₀).ofLp = ‖x - x₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      have hch_rel : (Nat.choose (N - 1) (j - 1) : ℝ) * (N : ℝ) =
          (Nat.choose N j : ℝ) * (j : ℝ) := by
        have hnat : j * Nat.choose N j = N * Nat.choose (N - 1) (j - 1) := by
          have h1 : (N - 1) + 1 = N := by omega
          have h2 : (j - 1) + 1 = j := by omega
          have h3 := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
          rw [h1, h2] at h3
          linarith
        have hcast : ((j * Nat.choose N j : ℕ) : ℝ) =
            ((N * Nat.choose (N - 1) (j - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hch_eq : (Nat.choose (N - 1) (j - 1) : ℝ) =
          (Nat.choose N j : ℝ) * (j : ℝ) / (N : ℝ) := by
        field_simp [hN_ne]; linarith
      have hinner : (Nat.choose N j : ℝ) * (‖x - x₀‖ ^ 2 + δ ^ 2) +
          (Nat.choose (N - 1) (j - 1) : ℝ) * (α - 2) * ‖x - x₀‖ ^ 2 =
          (Nat.choose N j : ℝ) * (δ ^ 2 + (1 - (j : ℝ) / (k : ℝ)) * ‖x - x₀‖ ^ 2) := by
        rw [hch_eq, show α - 2 = -(N : ℝ) / (k : ℝ) by dsimp only [α]; ring]
        field_simp [hN_ne, hk_pos.ne']
        ring
      rw [hdot, hinner, mul_pow, ← Real.rpow_natCast ((‖x - x₀‖ ^ 2 + δ ^ 2) ^ (p - 2)) j,
        ← Real.rpow_mul hs_pos.le, mul_comm (p - 2) (j : ℝ)]
      ring
    have hv_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian v x) := fun x _ ↦ by
      rw [hessianMatrix_smul_of_contDiffAt A (hφ_cd.contDiffAt.of_le (by norm_num))]
      refine isKAdmissibleMatrix_smul hA_pos.le ?_
      rw [isKAdmissibleMatrix_iff]
      refine ⟨hessianMatrix_isHermitian_of_contDiffAt (hφ_cd.contDiffAt.of_le (by norm_num)),
        fun j hj1 hjk ↦ ?_⟩
      rw [hSφ_formula x hj1 hjk]
      have h1jk : (0 : ℝ) ≤ 1 - (j : ℝ) / (k : ℝ) := by
        rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast hjk
      have hs_pos : 0 < ‖x - x₀‖ ^ 2 + δ ^ 2 := by positivity
      positivity
    have hSv_lower : ∀ x ∈ Metric.ball x₀ δ,
        A ^ k * α ^ k * (Nat.choose N k : ℝ) * (2 : ℝ) ^ (-(N : ℝ) / 2 - 1) * δ ^ (-(N : ℝ)) ≤
          kHessianOp k v x := fun x hx ↦ by
      have hs_pos : 0 < ‖x - x₀‖ ^ 2 + δ ^ 2 := by positivity
      have hs_le : ‖x - x₀‖ ^ 2 + δ ^ 2 ≤ 2 * δ ^ 2 := by
        have h1 : ‖x - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        nlinarith [norm_nonneg (x - x₀)]
      have hv_k : kHessianOp k v x =
          A ^ k * α ^ k * (Nat.choose N k : ℝ) * δ ^ 2 *
            (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (-(N : ℝ) / 2 - 1) := by
        rw [kHessianOp_def, hessianMatrix_smul_of_contDiffAt A
            (hφ_cd.contDiffAt.of_le (by norm_num)), kw_elemSymm_smul,
          hSφ_formula x hk1 le_rfl, div_self hk_pos.ne', sub_self, zero_mul, add_zero]
        have hrpow_comb : (‖x - x₀‖ ^ 2 + δ ^ 2) ^ ((k : ℝ) * (p - 2)) *
            (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (k - 1) =
            (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (-(N : ℝ) / 2 - 1) := by
          rw [← Real.rpow_natCast (‖x - x₀‖ ^ 2 + δ ^ 2) (k - 1), ← Real.rpow_add hs_pos]
          congr 1
          rw [Nat.cast_sub hk1, Nat.cast_one]
          dsimp only [p, α]
          field_simp [hk_pos.ne']
          ring
        calc A ^ k * (α ^ k * (‖x - x₀‖ ^ 2 + δ ^ 2) ^ ((k : ℝ) * (p - 2)) *
              (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (k - 1) * (Nat.choose N k : ℝ) * δ ^ 2)
            = A ^ k * α ^ k * (Nat.choose N k : ℝ) * δ ^ 2 *
                ((‖x - x₀‖ ^ 2 + δ ^ 2) ^ ((k : ℝ) * (p - 2)) *
                  (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (k - 1)) := by ring
          _ = A ^ k * α ^ k * (Nat.choose N k : ℝ) * δ ^ 2 *
                (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (-(N : ℝ) / 2 - 1) := by rw [hrpow_comb]
      rw [hv_k]
      have hexp_neg : -(N : ℝ) / 2 - 1 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hrpow_ge : (2 * δ ^ 2) ^ (-(N : ℝ) / 2 - 1) ≤
          (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (-(N : ℝ) / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos hs_pos hs_le hexp_neg
      have h2d : δ ^ 2 * (2 * δ ^ 2) ^ (-(N : ℝ) / 2 - 1) =
          (2 : ℝ) ^ (-(N : ℝ) / 2 - 1) * δ ^ (-(N : ℝ)) := by
        rw [Real.mul_rpow two_pos.le (sq_nonneg δ), ← Real.rpow_natCast δ 2,
          ← Real.rpow_mul hδ_pos.le, Nat.cast_ofNat, ← mul_assoc, mul_comm (δ ^ (2 : ℝ)),
          mul_assoc, ← Real.rpow_add hδ_pos]
        congr 2; ring
      have hconst_nn : 0 ≤ A ^ k * α ^ k * (Nat.choose N k : ℝ) := by positivity
      calc A ^ k * α ^ k * (Nat.choose N k : ℝ) * (2 : ℝ) ^ (-(N : ℝ) / 2 - 1) * δ ^ (-(N : ℝ))
          = A ^ k * α ^ k * (Nat.choose N k : ℝ) * (δ ^ 2 * (2 * δ ^ 2) ^ (-(N : ℝ) / 2 - 1)) := by
            rw [h2d]; ring
        _ ≤ A ^ k * α ^ k * (Nat.choose N k : ℝ) *
              (δ ^ 2 * (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (-(N : ℝ) / 2 - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_ge (sq_nonneg δ)) hconst_nn
        _ = A ^ k * α ^ k * (Nat.choose N k : ℝ) * δ ^ 2 *
              (‖x - x₀‖ ^ 2 + δ ^ 2) ^ (-(N : ℝ) / 2 - 1) := by ring
    set G : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ U | w x < v x}
    have hG_sub_U : closure G ⊆ U := by
      intro x hx
      have hx_clU : x ∈ closure U := (closure_mono (fun _ (h : _ ∈ G) ↦ h.1)) hx
      by_contra hnotU
      have hx_fr : x ∈ frontier U := ⟨hx_clU, by rwa [hUo.interior_eq]⟩
      have hwx_nn : 0 ≤ w x := hw_fr x hx_fr
      have hx_norm : ‖x - x₀‖ ≤ R := by
        have hcl_sub : closure U ⊆ Metric.closedBall x₀ R :=
          closure_minimal (hUR.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
        simpa [Metric.mem_closedBall, dist_eq_norm] using hcl_sub hx_clU
      have hφ_neg : φ x < 0 := by
        dsimp only [φ]
        have hlt : ‖x - x₀‖ ^ 2 + δ ^ 2 < (2 * R) ^ 2 + δ ^ 2 := by
          nlinarith [norm_nonneg (x - x₀)]
        have hp_pos : 0 < p := half_pos hα_pos
        linarith [Real.rpow_lt_rpow (by positivity) hlt hp_pos]
      have hvx_neg : v x < 0 := mul_neg_of_pos_of_neg hA_pos hφ_neg
      have hcont_diff : ContinuousAt (fun y ↦ w y - v y) x :=
        (hw.continuousOn.continuousAt (hDo.mem_nhds (hU_sub hx_clU))).sub
          hv_cd.continuous.continuousAt
      have hev_pos : ∀ᶠ y in 𝓝 x, 0 < w y - v y :=
        hcont_diff.eventually (Ioi_mem_nhds (by linarith))
      rcases mem_closure_iff_nhds.mp hx _ hev_pos with ⟨y, hy_pos, hyG⟩
      linarith [hyG.2, show 0 < w y - v y from hy_pos]
    have hG_comp : IsCompact (closure G) :=
      hU_comp.of_isClosed_subset isClosed_closure (closure_mono fun _ h ↦ h.1)
    have hball_sub_G : Metric.ball x₀ δ ⊆ G := fun x hx ↦ by
      have hx0 : x ∈ Metric.ball x₀ δ₀ := Metric.ball_subset_ball (min_le_left _ _) hx
      have h1 := hball_δ₀ hx0
      refine ⟨h1.1, ?_⟩
      have hv_ge : -(m₀ / 2) < v x := by
        have hpos : 0 < (‖x - x₀‖ ^ 2 + δ ^ 2) ^ p := by positivity
        have hA_eq : A * ((2 * R) ^ 2 + δ ^ 2) ^ p = m₀ / 2 := by
          dsimp only [A]
          have hne : ((2 * R) ^ 2 + δ ^ 2) ^ p ≠ 0 := (by positivity : (0 : ℝ) < _).ne'
          field_simp [hne]
        dsimp only [v, φ]
        rw [mul_sub, hA_eq]
        linarith [mul_pos hA_pos hpos]
      linarith [h1.2]
    have hcomp_mass := integral_kHessianOp_le_of_lt_subset hk1 le_rfl hkN hUo
      (hw.mono (subset_closure.trans hU_sub)) hv_cd.contDiffOn
      (fun x hx ↦ hw_adm x (hU_sub (subset_closure hx))) hv_adm hG_comp hG_sub_U
    have hint_vG : IntegrableOn (fun x ↦ kHessianOp k v x) G := by
      have hHv := (contDiffOn_hessianMatrix (n := 1) isOpen_univ hv_cd.contDiffOn).continuousOn
      have hcont : ContinuousOn (fun x ↦ kHessianOp k v x) (closure G) := by
        simp_rw [kHessianOp_def]
        exact ((contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) k).continuous
          |>.comp_continuousOn hHv).mono (subset_univ _)
      exact (hcont.integrableOn_compact hG_comp).mono_set subset_closure
    have hmass_chain : A ^ k * c_vol ≤ ∫ x in U, kHessianOp k w x := by
      have hvol_δ : volume.real (Metric.ball x₀ δ) = ω * δ ^ N := by
        rw [Measure.real, Measure.addHaar_ball_of_pos volume x₀ hδ_pos, finrank_euclideanSpace_fin,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hδ_pos.le _), mul_comm]
        rfl
      have hball_int : A ^ k * c_vol ≤ ∫ x in Metric.ball x₀ δ, kHessianOp k v x := by
        have hconst_eq : ∫ _ in Metric.ball x₀ δ,
            (A ^ k * α ^ k * (Nat.choose N k : ℝ) * (2 : ℝ) ^ (-(N : ℝ) / 2 - 1) *
              δ ^ (-(N : ℝ))) = A ^ k * c_vol := by
          rw [setIntegral_const, smul_eq_mul, hvol_δ]
          have hδcancel : δ ^ N * δ ^ (-(N : ℝ)) = 1 := by
            rw [← Real.rpow_natCast δ N, ← Real.rpow_add hδ_pos, add_neg_cancel, Real.rpow_zero]
          calc ω * δ ^ N *
                (A ^ k * α ^ k * (Nat.choose N k : ℝ) * (2 : ℝ) ^ (-(N : ℝ) / 2 - 1) *
                  δ ^ (-(N : ℝ)))
              = A ^ k * (α ^ k * (Nat.choose N k : ℝ) * (2 : ℝ) ^ (-(N : ℝ) / 2 - 1) * ω) *
                  (δ ^ N * δ ^ (-(N : ℝ))) := by ring
            _ = A ^ k * c_vol := by rw [hδcancel, mul_one]
        rw [← hconst_eq]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          (hint_vG.mono_set hball_sub_G) measurableSet_ball hSv_lower
      have hG_ge_ball : (∫ x in Metric.ball x₀ δ, kHessianOp k v x) ≤
          ∫ x in G, kHessianOp k v x :=
        setIntegral_mono_set hint_vG
          ((ae_restrict_iff' hUo.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
            rw [kHessianOp_def]
            exact ((isKAdmissibleMatrix_iff k _).mp (hv_adm x hx)).2 k hk1 le_rfl) |>.filter_mono
            (Measure.absolutelyContinuous_of_le
              (Measure.restrict_mono (fun _ (h : _ ∈ G) ↦ h.1) le_rfl)).ae_le)
          (Eventually.of_forall hball_sub_G)
      have hU_ge_G : (∫ x in G, kHessianOp k w x) ≤ ∫ x in U, kHessianOp k w x :=
        setIntegral_mono_set hint_U
          ((ae_restrict_iff' hUo.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
            rw [kHessianOp_def]
            exact ((isKAdmissibleMatrix_iff k _).mp (hw_adm x (hU_sub (subset_closure hx)))).2 k hk1
              le_rfl))
          (Eventually.of_forall fun _ (h : _ ∈ G) ↦ h.1)
      exact hball_int.trans (hG_ge_ball.trans (hcomp_mass.trans hU_ge_G))
    have hA_ge : m₀ / (2 * (5 : ℝ) ^ p * R ^ α) ≤ A := by
      have h5 : (2 * R) ^ 2 + δ ^ 2 ≤ 5 * R ^ 2 := by nlinarith
      have hrpow5 : ((2 * R) ^ 2 + δ ^ 2) ^ p ≤ (5 : ℝ) ^ p * R ^ α := by
        calc ((2 * R) ^ 2 + δ ^ 2) ^ p
            ≤ (5 * R ^ 2) ^ p := Real.rpow_le_rpow (by positivity) h5 (half_pos hα_pos).le
          _ = (5 : ℝ) ^ p * (R ^ 2) ^ p := Real.mul_rpow (by norm_num) (sq_nonneg R)
          _ = (5 : ℝ) ^ p * R ^ α := by
              rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
                show ((2 : ℕ) : ℝ) * p = α by dsimp only [p]; norm_num; ring]
      exact div_le_div_of_nonneg_left hm₀_pos.le (by positivity) (by nlinarith)
    have hA_rpow : A ≤ c_vol ^ (-(k : ℝ)⁻¹) * (∫ x in U, kHessianOp k w x) ^ ((k : ℝ)⁻¹) := by
      have h1 : A ^ k ≤ c_vol⁻¹ * ∫ x in U, kHessianOp k w x := by
        have hmul := mul_le_mul_of_nonneg_left hmass_chain (inv_pos.mpr hc_vol_pos).le
        rwa [mul_comm (A ^ k) c_vol, ← mul_assoc, inv_mul_cancel₀ hc_vol_pos.ne', one_mul] at hmul
      have h2 := Real.rpow_le_rpow (pow_nonneg hA_pos.le k) h1 (inv_nonneg.mpr hk_pos.le)
      rw [← Real.rpow_natCast A k, ← Real.rpow_mul hA_pos.le, mul_inv_cancel₀ hk_pos.ne',
        Real.rpow_one, Real.mul_rpow (inv_nonneg.mpr hc_vol_pos.le) hint_nn,
        Real.inv_rpow hc_vol_pos.le, ← Real.rpow_neg hc_vol_pos.le] at h2
      exact h2
    have hfinal : m₀ ≤ C * R ^ α * (∫ x in U, kHessianOp k w x) ^ ((k : ℝ)⁻¹) := by
      have h1 := hA_ge.trans hA_rpow
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (5 : ℝ) ^ p * R ^ α)
      have hne : (2 * (5 : ℝ) ^ p * R ^ α) ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hne] at hmul
      calc m₀
          ≤ 2 * (5 : ℝ) ^ p * R ^ α *
              (c_vol ^ (-(k : ℝ)⁻¹) * (∫ x in U, kHessianOp k w x) ^ ((k : ℝ)⁻¹)) := hmul
        _ = C * R ^ α * (∫ x in U, kHessianOp k w x) ^ ((k : ℝ)⁻¹) := by
            dsimp only [C, p]; ring
    have hR_α : R ^ α = (R ^ (2 * k - N)) ^ ((k : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast R (2 * k - N), ← Real.rpow_mul hR.le,
        Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      congr 1; dsimp only [α]; field_simp [hk_pos.ne']
    rw [Real.mul_rpow (pow_nonneg hR.le _) hint_nn, ← hR_α, ← mul_assoc]
    exact hfinal

/-- **Supercritical ($2k > N$) Smooth Wolff Potential Upper Bound**: for $1 \le k \le N$ with
$2k > N$, there exists $K(N, k) > 0$ such that for every bounded open $U$ with
$\overline{U} \subseteq D$ compact ($D$ open), every $w \in C^3(D)$ with
$D^2 w \in \overline{\Gamma}_k$ on $D$ and $w \ge 0$ on $\partial U$, and every $x_0 \in U$,
$(-w(x_0))_+ \le K(N, k)\,
\mathcal{W}_{2k/(k+1),\, k+1,\, N}^{\mu_w|_U,\, 2\,\mathrm{diam}(U)}(x_0)$.
-/
theorem supercritical_smooth_wolff_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (h2k : N < 2 * k) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {U D : Set (EuclideanSpace ℝ (Fin N))}, IsOpen U → IsOpen D →
        Bornology.IsBounded U → IsCompact (closure U) → closure U ⊆ D →
        ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 w D →
          (∀ x ∈ D, IsKAdmissibleMatrix k (euclidHessian w x)) →
          (∀ x ∈ frontier U, 0 ≤ w x) →
          ∀ x₀ ∈ U,
            ENNReal.ofReal (-w x₀) ≤ ENNReal.ofReal K *
              TauCeti.truncatedWolffPotential
                ((volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k w x)).restrict U)
                (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
                (2 * Metric.diam U) x₀ := by
  have hN_pos : 0 < N := by omega
  obtain ⟨C, hC_pos, hC⟩ := supercritical_smooth_bound hk1 hkN h2k
  refine ⟨2 * C * (2 : ℝ) ^ ((2 * k - N : ℕ) / (k : ℝ)), by positivity,
    fun {U D} hUo hDo hU_bdd hU_comp hU_sub w hw hw_adm hw_fr x₀ hx₀ ↦ ?_⟩
  rcases Metric.isOpen_iff.mp hUo x₀ hx₀ with ⟨r₀, hr₀, hball_r₀⟩
  have hdiam_pos : 0 < Metric.diam U := by
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN_pos⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let y₁ : EuclideanSpace ℝ (Fin N) := x₀ + (r₀ / 2) • e₀
    have hy₁ : y₁ ∈ U := hball_r₀ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr₀), he₀, mul_one]
      linarith)
    have hdist : dist x₀ y₁ = r₀ / 2 := by
      rw [dist_eq_norm, show x₀ - y₁ = -((r₀ / 2) • e₀) by dsimp only [y₁]; abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr₀), he₀, mul_one]
    linarith [Metric.dist_le_diam_of_mem hU_bdd hx₀ hy₁]
  set d : ℝ := Metric.diam U
  have hU_sub_ball : U ⊆ Metric.ball x₀ (2 * d) := fun y hy ↦ by
    rw [Metric.mem_ball]
    exact (Metric.dist_le_diam_of_mem hU_bdd hy hx₀).trans_lt (by linarith)
  have hbd := hC hUo hDo hU_comp hU_sub hw hw_adm hw_fr hx₀ (by positivity : 0 < 2 * d) hU_sub_ball
  set μU : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k w x)).restrict U
  have hint_U : IntegrableOn (fun x ↦ kHessianOp k w x) U := by
    have hHw := (contDiffOn_hessianMatrix (n := 1) hDo hw).continuousOn
    have hcont : ContinuousOn (fun x ↦ kHessianOp k w x) (closure U) := by
      simp_rw [kHessianOp_def]
      exact ((contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) k).continuous
        |>.comp_continuousOn hHw).mono hU_sub
    exact (hcont.integrableOn_compact hU_comp).mono_set subset_closure
  have hSw_nn : ∀ x ∈ U, 0 ≤ kHessianOp k w x := fun x hx ↦ by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hw_adm x (hU_sub (subset_closure hx)))).2 k hk1 le_rfl
  set I : ℝ := ∫ x in U, kHessianOp k w x
  have hI_nn : 0 ≤ I := setIntegral_nonneg hUo.measurableSet hSw_nn
  have hμU_eq : ∀ r : ℝ, d < r → μU (Metric.ball x₀ r) = ENNReal.ofReal I := fun r hr ↦ by
    have hsub : U ⊆ Metric.ball x₀ r := fun y hy ↦ by
      rw [Metric.mem_ball]
      exact (Metric.dist_le_diam_of_mem hU_bdd hy hx₀).trans_lt hr
    rw [show μU (Metric.ball x₀ r) =
        ((volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k w x)).restrict U)
          (Metric.ball x₀ r) from rfl,
      Measure.restrict_apply measurableSet_ball, Set.inter_eq_right.mpr hsub,
      withDensity_apply _ hUo.measurableSet]
    exact (ofReal_integral_eq_lintegral_ofReal hint_U
      ((ae_restrict_iff' hUo.measurableSet).mpr (Eventually.of_forall hSw_nn))).symm
  have hwolff_ge : ENNReal.ofReal ((1 / 2 : ℝ) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹)) ≤
      TauCeti.truncatedWolffPotential μU (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
        (2 * d) x₀ := by
    rw [TauCeti.truncatedWolffPotential_def]
    refine le_trans ?_ (lintegral_mono_set (s := Set.Ioc d (2 * d))
      fun t ht ↦ ⟨hdiam_pos.trans ht.1, ht.2⟩)
    have hconst_int : ENNReal.ofReal ((1 / 2 : ℝ) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹)) =
        ∫⁻ _ in Set.Ioc d (2 * d),
          ENNReal.ofReal ((d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹) / (2 * d)) := by
      rw [setLIntegral_const, Real.volume_Ioc, show 2 * d - d = d by ring,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hdiam_pos.ne']
    rw [hconst_int]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := hdiam_pos.trans ht.1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp1 : 2 * (k : ℝ) / ((k : ℝ) + 1) * ((k : ℝ) + 1) - (N : ℝ) = ((2 * k - N : ℕ) : ℝ) := by
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hk1_ne, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    have hexp2 : 1 / (((k : ℝ) + 1) - 1) = (k : ℝ)⁻¹ := by simp
    rw [TauCeti.wolffIntegrand_def, hμU_eq t ht.1, hexp1, Real.rpow_natCast, hexp2,
      ← ENNReal.ofReal_mul hI_nn, ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (inv_nonneg.mpr hk_pos.le),
      ← ENNReal.ofReal_div_of_pos ht_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnum : (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹) ≤ (I * t ^ (2 * k - N)) ^ ((k : ℝ)⁻¹) := by
      rw [mul_comm I]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdiam_pos.le ht.1.le _) hI_nn)
        (inv_nonneg.mpr hk_pos.le)
    exact (div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * d)).trans
      (div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) ht_pos ht.2)
  have hscale_bd : -w x₀ ≤
      (2 * C * (2 : ℝ) ^ ((2 * k - N : ℕ) / (k : ℝ))) *
        ((1 / 2 : ℝ) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow2 : ((2 * d) ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹) =
        (2 : ℝ) ^ ((2 * k - N : ℕ) / (k : ℝ)) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹) := by
      rw [mul_pow, mul_assoc, Real.mul_rpow (pow_nonneg two_pos.le _) (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le, div_eq_mul_inv]
    rw [hpow2] at hbd
    linarith
  calc ENNReal.ofReal (-w x₀)
      ≤ ENNReal.ofReal ((2 * C * (2 : ℝ) ^ ((2 * k - N : ℕ) / (k : ℝ))) *
          ((1 / 2 : ℝ) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹))) :=
        ENNReal.ofReal_le_ofReal hscale_bd
    _ = ENNReal.ofReal (2 * C * (2 : ℝ) ^ ((2 * k - N : ℕ) / (k : ℝ))) *
          ENNReal.ofReal ((1 / 2 : ℝ) * (d ^ (2 * k - N) * I) ^ ((k : ℝ)⁻¹)) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (2 * C * (2 : ℝ) ^ ((2 * k - N : ℕ) / (k : ℝ))) *
          TauCeti.truncatedWolffPotential μU (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
            (2 * d) x₀ :=
        mul_le_mul_of_nonneg_left hwolff_ge zero_le

end RadialAndSupercritical

end TauCeti.PDE
