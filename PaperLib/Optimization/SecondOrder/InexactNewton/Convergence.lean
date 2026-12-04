/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.InexactNewton.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# One-Dimensional Inexact Newton Iteration: Drift Tracking, Global Convergence, and Sharpness

Building on `PaperLib.Optimization.SecondOrder.InexactNewton.Basic`, this module proves
time-varying bounded-drift tracking bounds (curvature-free, sharp two-sided convex/concave,
one-sided damped, exact-gain, lower-guarded, box-clamped, and step-bounded), stationary
convergence theorems, and sharpness counterexamples for $\alpha M < (1 - \alpha) m$ under
standard Lean axioms.

## Main results

* Time-varying tracking:
  `PaperLib.Optimization.InexactNewton.limsup_residual_timeVarying_curvatureFree`,
  `PaperLib.Optimization.InexactNewton.limsup_residual_timeVarying_convex_or_concave`,
  `PaperLib.Optimization.InexactNewton.exists_drift_limsup_lt_of_convex_or_concave`,
  `PaperLib.Optimization.InexactNewton.limsup_residual_timeVarying_oneSided`,
  `PaperLib.Optimization.InexactNewton.limsup_residual_timeVarying_exact`,
  `PaperLib.Optimization.InexactNewton.limsup_residual_lowerGuardedInexactNewtonIter`,
  `PaperLib.Optimization.InexactNewton.limsup_residual_boxClampedInexactNewtonIter`,
  `PaperLib.Optimization.InexactNewton.limsup_residual_boundedStepInexactNewtonIter`.
* Stationary convergence:
  `PaperLib.Optimization.InexactNewton.tendsto_fixedGainIter_stationary`,
  `PaperLib.Optimization.InexactNewton.tendsto_inexactNewtonIter_of_curvatureFree`,
  `PaperLib.Optimization.InexactNewton.tendsto_inexactNewtonIter_of_convex_or_concave`,
  `PaperLib.Optimization.InexactNewton.tendsto_inexactNewtonIter_of_oneSided`,
  `PaperLib.Optimization.InexactNewton.tendsto_newtonIter_of_convex_or_concave`,
  `PaperLib.Optimization.InexactNewton.tendsto_lowerGuardedInexactNewtonIter`,
  `PaperLib.Optimization.InexactNewton.tendsto_boxClampedInexactNewtonIter`,
  `PaperLib.Optimization.InexactNewton.tendsto_boundedStepInexactNewtonIter`.
* Sharpness:
  `PaperLib.Optimization.InexactNewton.tendsto_newtonIter_exp_atBot`,
  `PaperLib.Optimization.InexactNewton.inexactNewtonIter_id_const_sub`,
  `PaperLib.Optimization.InexactNewton.not_tendsto_inexactNewtonIter_id_neg_half`,
  `PaperLib.Optimization.InexactNewton.tendsto_abs_inexactNewtonIter_id_atTop`,
  `PaperLib.Optimization.InexactNewton.exists_smooth_strictConvex_inexactNewton_not_convergent`.

## References

* R. S. Dembo, S. C. Eisenstat, and T. Steihaug, *Inexact Newton Methods*,
  SIAM J. Numer. Anal. 19 (1982), no. 2, 400–408, `doi:10.1137/0719025`.
* S. C. Eisenstat and H. F. Walker, *Globally Convergent Inexact Newton Methods*,
  SIAM J. Optim. 4 (1994), no. 2, 393–422, `doi:10.1137/0804022`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
-/

public section

noncomputable section

open Filter Set Topology

namespace PaperLib.Optimization.InexactNewton

/-! ### 1. Time-varying bounded-drift tracking and safeguarded schemes -/

section TrackingAndGuards

private lemma asymNorm_bound_to_abs {w B q : ℝ} {x : ℕ → ℝ} {s : ℝ}
    (hw : 0 < w) (hs : |s| = 1) (hq1 : q < 1)
    (hbddV : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ asymNorm w (s * x n)))
    (hlimV : limsup (fun n ↦ asymNorm w (s * x n)) atTop ≤ B / (1 - q)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |x n|) ∧ IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |x n|) ∧
      limsup (fun n ↦ |x n|) atTop ≤ B / (min w 1 * (1 - q)) := by
  have hmin : 0 < min w 1 := lt_min hw zero_lt_one
  have hpt : ∀ n, |x n| ≤ asymNorm w (s * x n) / min w 1 := fun n ↦ by
    rw [le_div_iff₀ hmin, mul_comm, show |x n| = |s * x n| by rw [abs_mul, hs, one_mul]]
    exact min_mul_abs_le_asymNorm w _
  obtain ⟨MV, hMV⟩ := hbddV
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |x n|) :=
    ⟨MV / min w 1, eventually_map.mpr <| (eventually_map.mp hMV).mono fun n hn ↦
      (hpt n).trans (div_le_div_of_nonneg_right hn hmin.le)⟩
  have hcobdd := isCoboundedUnder_le_of_le atTop (f := fun n ↦ |x n|) fun _ ↦ abs_nonneg _
  refine ⟨hbdd, hcobdd, ?_⟩
  by_contra hgt; push Not at hgt
  obtain ⟨μ, hCμ, hμ⟩ := exists_between hgt
  have hlimV' : limsup (fun n ↦ asymNorm w (s * x n)) atTop < μ * min w 1 := by
    refine lt_of_le_of_lt hlimV ?_
    have := mul_lt_mul_of_pos_right hCμ hmin
    rwa [show B / (min w 1 * (1 - q)) * min w 1 = B / (1 - q) by
      field_simp [hmin.ne', (sub_pos.mpr hq1).ne']] at this
  have hev := eventually_lt_of_limsup_lt hlimV' ⟨MV, hMV⟩
  linarith [limsup_le_of_le hcobdd (hev.mono fun n hn ↦
    (hpt n).trans ((div_le_iff₀ hmin).mpr hn.le))]

private lemma asymNorm_oneStep_with_drift {s : Set ℝ} {g₁ g₀ : ℝ → ℝ}
    {m M r u u_next v w q sgn δ L : ℝ}
    (hs : Convex ℝ s) (hdiff₁ : ∀ z ∈ s, DifferentiableAt ℝ g₁ z)
    (hmag₁ : HasUniformDerivMagBounds g₁ s m M) (hm : 0 < m) (hmM : m ≤ M)
    (hw : 0 < w) (hsgn : |sgn| = 1) (hq0 : 0 ≤ q) (hq1 : q < 1) (hδ : 0 ≤ δ)
    (hv_mem : v ∈ s) (hu_next_mem : u_next ∈ s)
    (hstep_v : asymNorm w (sgn * (r - g₁ v)) ≤ q * asymNorm w (sgn * (r - g₁ u)))
    (hdrift : |g₁ u - g₀ u| ≤ δ) (hd_step : |u_next - v| ≤ L * δ) :
    asymNorm w (sgn * (r - g₁ u_next)) ≤
      q * asymNorm w (sgn * (r - g₀ u)) + (M * L + 1) * max w 1 * δ := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hlip : |g₁ u_next - g₁ v| ≤ M * L * δ :=
    (abs_sub_bounds_of_hasUniformDerivMagBounds hs hdiff₁ hmag₁ hv_mem hu_next_mem).2.trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hd_step hM.le)
  have hsub1 : asymNorm w (sgn * (r - g₁ u_next)) ≤
      asymNorm w (sgn * (r - g₁ v)) + max w 1 * (M * L * δ) := by
    rw [show sgn * (r - g₁ u_next) = sgn * (r - g₁ v) + sgn * (g₁ v - g₁ u_next) by ring]
    exact (asymNorm_add_le _ _ _).trans <| add_le_add_right ((asymNorm_le_max_mul_abs hw _).trans
      (mul_le_mul_of_nonneg_left (by rwa [abs_mul, hsgn, one_mul, abs_sub_comm]) (by positivity))) _
  have hsub2 : asymNorm w (sgn * (r - g₁ u)) ≤ asymNorm w (sgn * (r - g₀ u)) + max w 1 * δ := by
    rw [show sgn * (r - g₁ u) = sgn * (r - g₀ u) + sgn * (g₀ u - g₁ u) by ring]
    exact (asymNorm_add_le _ _ _).trans <| add_le_add_right ((asymNorm_le_max_mul_abs hw _).trans
      (mul_le_mul_of_nonneg_left (by rwa [abs_mul, hsgn, one_mul, abs_sub_comm]) (by positivity))) _
  nlinarith [mul_le_mul_of_nonneg_left hsub2 hq0,
    mul_le_mul_of_nonneg_right hq1.le (mul_nonneg (by positivity : 0 ≤ max w 1) hδ)]

private lemma limsup_projected_convex_or_concave {s : Set ℝ} {proj : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    {m M α δ r : ℝ} {ξ u : ℕ → ℝ} (hs : Convex ℝ s) (hs_nonempty : s.Nonempty)
    (hmem : ∀ n, u n ∈ s) (hproj_mem : ∀ x, proj x ∈ s)
    (hproj_lip : ∀ x y, |proj x - proj y| ≤ |x - y|)
    (hu_succ : ∀ n, u (n + 1) = proj (u n + inexactNewtonGain (g (n + 1)) (ξ n) (u n) *
      (r - g n (u n))))
    (hcurv : (∀ n, ConvexOn ℝ s (g (n + 1))) ∨ (∀ n, ConcaveOn ℝ s (g (n + 1))))
    (hdiff : ∀ n, ∀ x ∈ s, DifferentiableAt ℝ (g (n + 1)) x)
    (hmag : ∀ n, HasUniformDerivMagBounds (g (n + 1)) s m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) (hδ : 0 ≤ δ)
    (hξ : ∀ n, |ξ n| ≤ α * |deriv (g (n + 1)) (u n)|)
    (hdrift : ∀ n, |g (n + 1) (u n) - g n (u n)| ≤ δ)
    (hstep_prop : ∀ n, let v := proj (inexactNewtonStep (g (n + 1)) r (ξ n) (u n))
      v = inexactNewtonStep (g (n + 1)) r (ξ n) (u n) ∨
        (0 ≤ (v - u n) * (inexactNewtonStep (g (n + 1)) r (ξ n) (u n) - u n) ∧
          |v - u n| ≤ |inexactNewtonStep (g (n + 1)) r (ξ n) (u n) - u n| ∧
          (r - g (n + 1) v) * (r - g (n + 1) (u n)) ≤ 0)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      limsup (fun n ↦ |r - g n (u n)|) atTop ≤ convexInexactNewtonDriftBound m M α δ := by
  obtain ⟨x₀, hx₀⟩ := hs_nonempty
  have hmM : m ≤ M := le_trans (hmag 0 x₀ hx₀).1 (hmag 0 x₀ hx₀).2
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hw0 := convexLyapunovWeight_pos hm hmM hα0 hα1 hcond
  obtain ⟨hq0, hq1⟩ := convexInexactNewtonContractionFactor_mem_Ico hm hmM hα0 hα1 hcond
  set w := convexLyapunovWeight m M α; set q := convexInexactNewtonContractionFactor m M α
  have hB0 : 0 ≤ (M * ((1 - α) * m)⁻¹ + 1) * max w 1 * δ :=
    mul_nonneg (mul_nonneg (add_pos (mul_pos hM (inv_pos.mpr (mul_pos h1α hm))) zero_lt_one).le
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le) hδ
  have hmain : ∀ {sgn : ℝ}, |sgn| = 1 →
      (∀ n, sgn = 1 ∧ ConvexOn ℝ s (g (n + 1)) ∨ sgn = -1 ∧ ConcaveOn ℝ s (g (n + 1))) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
        IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
        limsup (fun n ↦ |r - g n (u n)|) atTop ≤ convexInexactNewtonDriftBound m M α δ := by
    intro sgn hsgn hsc
    have hrec : ∀ n, asymNorm w (sgn * (r - g (n + 1) (u (n + 1)))) ≤
        q * asymNorm w (sgn * (r - g n (u n))) + (M * ((1 - α) * m)⁻¹ + 1) * max w 1 * δ := by
      intro n
      have hproj : |u (n + 1) - proj (inexactNewtonStep (g (n + 1)) r (ξ n) (u n))| ≤
          |(u n + inexactNewtonGain (g (n + 1)) (ξ n) (u n) * (r - g n (u n))) -
            (u n + inexactNewtonGain (g (n + 1)) (ξ n) (u n) * (r - g (n + 1) (u n)))| := by
        rw [hu_succ n, inexactNewtonStep_def]; exact hproj_lip _ _
      have hd_step : |u (n + 1) - proj (inexactNewtonStep (g (n + 1)) r (ξ n) (u n))| ≤
          ((1 - α) * m)⁻¹ * δ := by
        rw [mul_comm, ← div_eq_mul_inv]
        refine (step_dist_to_exact_le (hmag n) hm hα1 (hmem n) (hξ n) hproj).trans
          (div_le_div_of_nonneg_right ?_ (mul_pos h1α hm).le)
        simpa [show (r - g n (u n)) - (r - g (n + 1) (u n)) =
          g (n + 1) (u n) - g n (u n) by ring] using hdrift n
      exact asymNorm_oneStep_with_drift hs (hdiff n) (hmag n) hm hmM hw0 hsgn hq0 hq1 hδ
        (hproj_mem _) (hmem (n + 1)) (oneStep_convex_signed hs (hsc n) (hdiff n) (hmag n)
          hm hmM hα0 hα1 hcond (hmem n) (hproj_mem _) (hξ n) (hstep_prop n)) (hdrift n) hd_step
    obtain ⟨hbddV, _, hlimV⟩ := limsup_le_of_linear_recurrence
      (x := fun n ↦ asymNorm w (sgn * (r - g n (u n)))) hq0 hq1 hB0
      (fun _ ↦ asymNorm_nonneg hw0 _) hrec
    obtain ⟨hbdd, hcobdd, hlim⟩ := asymNorm_bound_to_abs hw0 hsgn hq1 hbddV hlimV
    exact ⟨hbdd, hcobdd, hlim.trans_eq (by
      simp only [convexInexactNewtonDriftBound_def, w, q, div_eq_mul_inv]; ring)⟩
  rcases hcurv with hconv | hconc
  · exact hmain (by norm_num) fun n ↦ Or.inl ⟨rfl, hconv n⟩
  · exact hmain (by norm_num) fun n ↦ Or.inr ⟨rfl, hconc n⟩

/-- Curvature-free time-varying bounded-drift tracking under $M < 2 (1 - \alpha) m$. -/
theorem limsup_residual_timeVarying_curvatureFree {g : ℕ → ℝ → ℝ} {m M α δ r u₀ : ℝ} {ξ : ℕ → ℝ}
    (hdiff : ∀ n x, DifferentiableAt ℝ (g (n + 1)) x)
    (hmag : ∀ n, HasUniformDerivMagBounds (g (n + 1)) univ m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : M < 2 * (1 - α) * m) (hδ : 0 ≤ δ)
    (hξ : ∀ n, |ξ n| ≤ α * |deriv (g (n + 1)) (timeVaryingInexactNewtonIter g r ξ u₀ n)|)
    (hdrift : ∀ n, |g (n + 1) (timeVaryingInexactNewtonIter g r ξ u₀ n) -
      g n (timeVaryingInexactNewtonIter g r ξ u₀ n)| ≤ δ) :
    let u := timeVaryingInexactNewtonIter g r ξ u₀
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      limsup (fun n ↦ |r - g n (u n)|) atTop ≤ inexactNewtonDriftBound m M α δ := by
  intro u
  have hmM : m ≤ M := le_trans (hmag 0 0 trivial).1 (hmag 0 0 trivial).2
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨hq0, hq1⟩ := inexactNewtonContractionFactor_mem_Ico hm hmM hα0 hα1 hcond
  set q := inexactNewtonContractionFactor m M α
  have hrec : ∀ n, |r - g (n + 1) (u (n + 1))| ≤ q * |r - g n (u n)| +
      (M / ((1 - α) * m) + q) * δ := fun n ↦ by
    set v := inexactNewtonStep (g (n + 1)) r (ξ n) (u n)
    have h1 := oneStep_curvatureFree (ξ := ξ n) (u' := v) convex_univ (fun z _ ↦ hdiff n z)
      (hmag n) hm hmM hα0 hα1 trivial trivial (hξ n) (Or.inl rfl)
    have h2_dr : |(r - g n (u n)) - (r - g (n + 1) (u n))| ≤ δ := by
      simpa [show (r - g n (u n)) - (r - g (n + 1) (u n)) =
        g (n + 1) (u n) - g n (u n) by ring] using hdrift n
    have hd_step : |u (n + 1) - v| ≤ δ / ((1 - α) * m) :=
      (step_dist_to_exact_le (hmag n) hm hα1 (mem_univ (u n)) (hξ n)
        (by simp [u, v, inexactNewtonStep_def])).trans
        (div_le_div_of_nonneg_right h2_dr (mul_pos h1α hm).le)
    have h2 : |g (n + 1) (u (n + 1)) - g (n + 1) v| ≤ (M / ((1 - α) * m)) * δ :=
      (abs_sub_bounds_of_hasUniformDerivMagBounds convex_univ (fun z _ ↦ hdiff n z) (hmag n)
        (mem_univ v) (mem_univ (u (n + 1)))).2.trans
        (by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hd_step hM.le)
    have h3 : |r - g (n + 1) (u n)| ≤ |r - g n (u n)| + δ := by
      simpa [show (r - g n (u n)) - (g (n + 1) (u n) - g n (u n)) = r - g (n + 1) (u n) by ring]
        using (abs_sub (r - g n (u n)) (g (n + 1) (u n) - g n (u n))).trans
          (add_le_add_right (hdrift n) _)
    have h4 : |r - g (n + 1) (u (n + 1))| ≤ |r - g (n + 1) v| +
        |g (n + 1) (u (n + 1)) - g (n + 1) v| := by
      simpa [show (r - g (n + 1) v) - (g (n + 1) (u (n + 1)) - g (n + 1) v) =
        r - g (n + 1) (u (n + 1)) by ring] using
        abs_sub (r - g (n + 1) v) (g (n + 1) (u (n + 1)) - g (n + 1) v)
    nlinarith [mul_le_mul_of_nonneg_left h3 hq0]
  obtain ⟨hbdd, hcobdd, hlim⟩ := limsup_le_of_linear_recurrence (x := fun n ↦ |r - g n (u n)|)
    hq0 hq1 (mul_nonneg (add_nonneg (div_pos hM (mul_pos h1α hm)).le hq0) hδ)
    (fun _ ↦ abs_nonneg _) hrec
  exact ⟨hbdd, hcobdd, hlim.trans_eq (by
    simp only [inexactNewtonDriftBound_def, q, div_eq_mul_inv]; ring)⟩

/-- Sharp time-varying bounded-drift tracking on uniformly convex or uniformly concave plant
families under $\alpha M < (1 - \alpha) m$. -/
theorem limsup_residual_timeVarying_convex_or_concave {g : ℕ → ℝ → ℝ} {m M α δ r u₀ : ℝ} {ξ : ℕ → ℝ}
    (hcurv : (∀ n, ConvexOn ℝ univ (g (n + 1))) ∨ (∀ n, ConcaveOn ℝ univ (g (n + 1))))
    (hdiff : ∀ n x, DifferentiableAt ℝ (g (n + 1)) x)
    (hmag : ∀ n, HasUniformDerivMagBounds (g (n + 1)) univ m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) (hδ : 0 ≤ δ)
    (hξ : ∀ n, |ξ n| ≤ α * |deriv (g (n + 1)) (timeVaryingInexactNewtonIter g r ξ u₀ n)|)
    (hdrift : ∀ n, |g (n + 1) (timeVaryingInexactNewtonIter g r ξ u₀ n) -
      g n (timeVaryingInexactNewtonIter g r ξ u₀ n)| ≤ δ) :
    let u := timeVaryingInexactNewtonIter g r ξ u₀
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      limsup (fun n ↦ |r - g n (u n)|) atTop ≤ convexInexactNewtonDriftBound m M α δ :=
  limsup_projected_convex_or_concave (proj := id) convex_univ univ_nonempty (fun _ ↦ trivial)
    (fun _ ↦ trivial) (fun _ _ ↦ le_rfl)
    (fun n ↦ timeVaryingInexactNewtonIter_succ g r ξ u₀ n) hcurv (fun n x _ ↦ hdiff n x) hmag
    hm hα0 hα1 hcond hδ hξ hdrift (fun _ ↦ Or.inl rfl)

/-- Uniform $(\varepsilon, \delta)$ bounded-drift tracking on convex or concave plants under
$\alpha M < (1 - \alpha) m$. -/
theorem exists_drift_limsup_lt_of_convex_or_concave {m M α ε : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hcond : α * M < (1 - α) * m) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (g : ℕ → ℝ → ℝ) (r u₀ : ℝ) (ξ : ℕ → ℝ),
      ((∀ n, ConvexOn ℝ univ (g (n + 1))) ∨ (∀ n, ConcaveOn ℝ univ (g (n + 1)))) →
      (∀ n x, DifferentiableAt ℝ (g (n + 1)) x) →
      (∀ n, HasUniformDerivMagBounds (g (n + 1)) univ m M) →
      (∀ n, |ξ n| ≤ α * |deriv (g (n + 1)) (timeVaryingInexactNewtonIter g r ξ u₀ n)|) →
      (∀ n, |g (n + 1) (timeVaryingInexactNewtonIter g r ξ u₀ n) -
        g n (timeVaryingInexactNewtonIter g r ξ u₀ n)| ≤ δ) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (timeVaryingInexactNewtonIter g r ξ u₀ n)|) ∧
        IsCoboundedUnder (· ≤ ·) atTop
          (fun n ↦ |r - g n (timeVaryingInexactNewtonIter g r ξ u₀ n)|) ∧
        limsup (fun n ↦ |r - g n (timeVaryingInexactNewtonIter g r ξ u₀ n)|) atTop < ε := by
  have hC0 : 0 < convexInexactNewtonDriftBound m M α 1 := by
    simpa [convexInexactNewtonDriftBound_def] using
      strictMono_convexInexactNewtonDriftBound hm hmM hα0 hα1 hcond zero_lt_one
  set C := convexInexactNewtonDriftBound m M α 1
  refine ⟨ε / (2 * C), div_pos hε (mul_pos two_pos hC0),
    fun g r u₀ ξ hcurv hdiff hmag hξ hdrift ↦ ?_⟩
  obtain ⟨hbdd, hcobdd, hlim⟩ := limsup_residual_timeVarying_convex_or_concave hcurv hdiff hmag
    hm hα0 hα1 hcond (div_pos hε (mul_pos two_pos hC0)).le hξ hdrift
  refine ⟨hbdd, hcobdd, lt_of_le_of_lt hlim ?_⟩
  have hlin : convexInexactNewtonDriftBound m M α (ε / (2 * C)) = ε / 2 := by
    have : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC0.ne']
    simpa [C, convexInexactNewtonDriftBound_def, mul_one] using this
  linarith

/-- One-sided / damped time-varying bounded-drift tracking on convex or concave plants for any
$\alpha \ge 0$. -/
theorem limsup_residual_timeVarying_oneSided {g : ℕ → ℝ → ℝ} {m M α δ r u₀ : ℝ} {ξ : ℕ → ℝ}
    (hcurv : (∀ n, ConvexOn ℝ univ (g (n + 1))) ∨ (∀ n, ConcaveOn ℝ univ (g (n + 1))))
    (hdiff : ∀ n x, DifferentiableAt ℝ (g (n + 1)) x)
    (hmag : ∀ n, HasUniformDerivMagBounds (g (n + 1)) univ m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hδ : 0 ≤ δ)
    (hdamp : ∀ n, 0 ≤ ξ n * deriv (g (n + 1)) (timeVaryingInexactNewtonIter g r ξ u₀ n))
    (hξ : ∀ n, |ξ n| ≤ α * |deriv (g (n + 1)) (timeVaryingInexactNewtonIter g r ξ u₀ n)|)
    (hdrift : ∀ n, |g (n + 1) (timeVaryingInexactNewtonIter g r ξ u₀ n) -
      g n (timeVaryingInexactNewtonIter g r ξ u₀ n)| ≤ δ) :
    let u := timeVaryingInexactNewtonIter g r ξ u₀
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      limsup (fun n ↦ |r - g n (u n)|) atTop ≤ oneSidedConvexDriftBound m M α δ := by
  intro u
  have hmM : m ≤ M := le_trans (hmag 0 0 trivial).1 (hmag 0 0 trivial).2
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  obtain ⟨hq0, hq1⟩ := oneSidedConvexContractionFactor_mem_Ico hm hmM hα0
  set q := oneSidedConvexContractionFactor m M α
  have hw1 : 1 ≤ M / m := (one_le_div hm).mpr hmM
  have hB0 : 0 ≤ (M * m⁻¹ + 1) * max (M / m) 1 * δ :=
    mul_nonneg (mul_nonneg (add_pos (mul_pos hM (inv_pos.mpr hm)) zero_lt_one).le
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le) hδ
  have hmain : ∀ {sgn : ℝ}, |sgn| = 1 →
      (∀ n, sgn = 1 ∧ ConvexOn ℝ univ (g (n + 1)) ∨ sgn = -1 ∧ ConcaveOn ℝ univ (g (n + 1))) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
        IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
        limsup (fun n ↦ |r - g n (u n)|) atTop ≤ oneSidedConvexDriftBound m M α δ := by
    intro sgn hsgn hsc
    have hrec : ∀ n, asymNorm (M / m) (sgn * (r - g (n + 1) (u (n + 1)))) ≤
        q * asymNorm (M / m) (sgn * (r - g n (u n))) + (M * m⁻¹ + 1) * max (M / m) 1 * δ := by
      intro n
      have hd_lo : m ≤ |deriv (g (n + 1)) (u n) + ξ n| := by
        have hdu := (hmag n (u n) trivial).1; have hsd := hdamp n
        rcases le_total 0 (deriv (g (n + 1)) (u n)) with h0 | h0
        · rw [abs_of_nonneg h0] at hdu
          have hξ0 := nonneg_of_mul_nonneg_left hsd (lt_of_lt_of_le hm hdu)
          rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_nonpos h0] at hdu
          have hξ0 := nonpos_of_mul_nonneg_left hsd (by linarith : deriv (g (n + 1)) (u n) < 0)
          rw [abs_of_neg (by linarith)]; linarith
      have hd_step : |u (n + 1) - inexactNewtonStep (g (n + 1)) r (ξ n) (u n)| ≤ m⁻¹ * δ := by
        rw [show u (n + 1) - inexactNewtonStep (g (n + 1)) r (ξ n) (u n) =
          (g (n + 1) (u n) - g n (u n)) / (deriv (g (n + 1)) (u n) + ξ n) by
          simp [u, inexactNewtonStep_def, inexactNewtonGain_def, div_eq_inv_mul]; ring,
          abs_div, mul_comm, ← div_eq_mul_inv]
        exact div_le_div₀ hδ (hdrift n) hm hd_lo
      exact asymNorm_oneStep_with_drift convex_univ (fun z _ ↦ hdiff n z) (hmag n) hm hmM
        (div_pos hM hm) hsgn hq0 hq1 hδ trivial trivial
        (oneStep_convex_oneSided_signed (ξ := ξ n) convex_univ (hsc n) (fun z _ ↦ hdiff n z)
          (hmag n) hm hmM hα0 trivial trivial (hdamp n) (hξ n) (Or.inl rfl)) (hdrift n) hd_step
    obtain ⟨hbddV, _, hlimV⟩ := limsup_le_of_linear_recurrence
      (x := fun n ↦ asymNorm (M / m) (sgn * (r - g n (u n)))) hq0 hq1 hB0
      (fun _ ↦ asymNorm_nonneg (div_pos hM hm) _) hrec
    obtain ⟨hbdd, hcobdd, hlim⟩ := asymNorm_bound_to_abs (div_pos hM hm) hsgn hq1 hbddV hlimV
    refine ⟨hbdd, hcobdd, hlim.trans ?_⟩
    rw [min_eq_right hw1, max_eq_left hw1, one_mul,
      show 1 - q = m / ((1 + α) * M) by simp [q, oneSidedConvexContractionFactor_def],
      oneSidedConvexDriftBound_def]
    have hle : M * m⁻¹ + 1 ≤ 2 * (M / m) := by rw [← div_eq_mul_inv]; linarith
    calc (M * m⁻¹ + 1) * (M / m) * δ / (m / ((1 + α) * M))
        ≤ 2 * (M / m) * (M / m) * δ / (m / ((1 + α) * M)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (div_pos hM hm).le) hδ)
            (div_pos hm (mul_pos (by linarith) hM)).le
      _ = 2 * (1 + α) * (M / m) ^ 3 * δ := by
          field_simp [hm.ne', hM.ne', (by linarith : (1 + α) ≠ 0)]
  rcases hcurv with hconv | hconc
  · exact hmain (by norm_num) fun n ↦ Or.inl ⟨rfl, hconv n⟩
  · exact hmain (by norm_num) fun n ↦ Or.inr ⟨rfl, hconc n⟩

/-- Exact-gain ($\xi \equiv 0$) time-varying bounded-drift tracking on convex or concave plants. -/
theorem limsup_residual_timeVarying_exact {g : ℕ → ℝ → ℝ} {m M δ r u₀ : ℝ}
    (hcurv : (∀ n, ConvexOn ℝ univ (g (n + 1))) ∨ (∀ n, ConcaveOn ℝ univ (g (n + 1))))
    (hdiff : ∀ n x, DifferentiableAt ℝ (g (n + 1)) x)
    (hmag : ∀ n, HasUniformDerivMagBounds (g (n + 1)) univ m M) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hdrift : ∀ n, |g (n + 1) (timeVaryingInexactNewtonIter g r (fun _ ↦ 0) u₀ n) -
      g n (timeVaryingInexactNewtonIter g r (fun _ ↦ 0) u₀ n)| ≤ δ) :
    let u := timeVaryingInexactNewtonIter g r (fun _ ↦ 0) u₀
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      limsup (fun n ↦ |r - g n (u n)|) atTop ≤ 2 * (M / m) ^ 3 * δ := by
  simpa [oneSidedConvexDriftBound_def] using limsup_residual_timeVarying_oneSided
    (α := 0) hcurv hdiff hmag hm le_rfl hδ (fun _ ↦ by simp) (fun _ ↦ by simp) hdrift

/-- Time-varying bounded-drift tracking for `lowerGuardedInexactNewtonIter` on $[a, \infty)$. -/
theorem limsup_residual_lowerGuardedInexactNewtonIter {a m M α δ r u₀ : ℝ} {g : ℕ → ℝ → ℝ}
    {ξ : ℕ → ℝ} (hu₀ : u₀ ∈ Ici a) (hroot : ∀ n, ∃ ustar ∈ Ici a, g (n + 1) ustar = r)
    (hcurv : (∀ n, ConvexOn ℝ (Ici a) (g (n + 1))) ∨ (∀ n, ConcaveOn ℝ (Ici a) (g (n + 1))))
    (hdiff : ∀ n, ∀ x ∈ Ici a, DifferentiableAt ℝ (g (n + 1)) x)
    (hmag : ∀ n, HasUniformDerivMagBounds (g (n + 1)) (Ici a) m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) (hδ : 0 ≤ δ)
    (hξ : ∀ n, |ξ n| ≤ α * |deriv (g (n + 1)) (lowerGuardedInexactNewtonIter a g r ξ u₀ n)|)
    (hdrift : ∀ n, |g (n + 1) (lowerGuardedInexactNewtonIter a g r ξ u₀ n) -
      g n (lowerGuardedInexactNewtonIter a g r ξ u₀ n)| ≤ δ) :
    let u := lowerGuardedInexactNewtonIter a g r ξ u₀
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      limsup (fun n ↦ |r - g n (u n)|) atTop ≤ convexInexactNewtonDriftBound m M α δ := by
  have hmem : ∀ n, lowerGuardedInexactNewtonIter a g r ξ u₀ n ∈ Ici a := fun n ↦ by
    induction n with
    | zero => exact hu₀
    | succ n _ => rw [lowerGuardedInexactNewtonIter_succ]; exact le_lowerGuard_left a _
  refine limsup_projected_convex_or_concave (proj := lowerGuard a) (convex_Ici a) ⟨u₀, hu₀⟩
    hmem (fun _ ↦ le_lowerGuard_left a _) (fun x y ↦ ?_)
    (fun n ↦ lowerGuardedInexactNewtonIter_succ a g r ξ u₀ n) hcurv hdiff hmag
    hm hα0 hα1 hcond hδ hξ hdrift (fun n ↦ ?_)
  · simpa [lowerGuard_def, min_eq_right (le_max_left x y), min_eq_right (le_max_right x y)] using
      nonexpansive_clamp_sub a (max x y) x y
  · by_cases hle : a ≤ inexactNewtonStep (g (n + 1)) r (ξ n)
        (lowerGuardedInexactNewtonIter a g r ξ u₀ n)
    · exact Or.inl (lowerGuard_eq_self_iff.mpr hle)
    · push Not at hle; right; rw [lowerGuard_def, max_eq_left hle.le]
      obtain ⟨ustar, hustar, hrn⟩ := hroot n
      exact clamp_boundary_prop (convex_Ici a) (hdiff n) (hmag n) hm hα1 (hmem n) self_mem_Ici
        (hξ n) (Or.inl ⟨(hmem n).out, hle, ustar, hustar, hrn, hustar.out⟩)

/-- Time-varying bounded-drift tracking for `boxClampedInexactNewtonIter` on $[a, b]$. -/
theorem limsup_residual_boxClampedInexactNewtonIter {a b m M α δ r u₀ : ℝ} {g : ℕ → ℝ → ℝ}
    {ξ : ℕ → ℝ} (hu₀ : u₀ ∈ Icc a b) (hroot : ∀ n, ∃ ustar ∈ Icc a b, g (n + 1) ustar = r)
    (hcurv : (∀ n, ConvexOn ℝ (Icc a b) (g (n + 1))) ∨ (∀ n, ConcaveOn ℝ (Icc a b) (g (n + 1))))
    (hdiff : ∀ n, ∀ x ∈ Icc a b, DifferentiableAt ℝ (g (n + 1)) x)
    (hmag : ∀ n, HasUniformDerivMagBounds (g (n + 1)) (Icc a b) m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) (hδ : 0 ≤ δ)
    (hξ : ∀ n, |ξ n| ≤ α * |deriv (g (n + 1)) (boxClampedInexactNewtonIter a b g r ξ u₀ n)|)
    (hdrift : ∀ n, |g (n + 1) (boxClampedInexactNewtonIter a b g r ξ u₀ n) -
      g n (boxClampedInexactNewtonIter a b g r ξ u₀ n)| ≤ δ) :
    let u := boxClampedInexactNewtonIter a b g r ξ u₀
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      limsup (fun n ↦ |r - g n (u n)|) atTop ≤ convexInexactNewtonDriftBound m M α δ := by
  have hab : a ≤ b := hu₀.1.trans hu₀.2
  have hmem : ∀ n, boxClampedInexactNewtonIter a b g r ξ u₀ n ∈ Icc a b := fun n ↦ by
    induction n with
    | zero => exact hu₀
    | succ n _ =>
      rw [boxClampedInexactNewtonIter_succ]; exact ⟨le_max_left a _, max_le hab (min_le_left b _)⟩
  refine limsup_projected_convex_or_concave (proj := fun x ↦ max a (min b x)) (convex_Icc a b)
    ⟨u₀, hu₀⟩ hmem (fun _ ↦ ⟨le_max_left a _, max_le hab (min_le_left b _)⟩)
    (nonexpansive_clamp_sub a b) (fun n ↦ boxClampedInexactNewtonIter_succ a b g r ξ u₀ n)
    hcurv hdiff hmag hm hα0 hα1 hcond hδ hξ hdrift fun n ↦ ?_
  set raw := inexactNewtonStep (g (n + 1)) r (ξ n) (boxClampedInexactNewtonIter a b g r ξ u₀ n)
  obtain ⟨ustar, hustar, hrn⟩ := hroot n
  change max a (min b raw) = raw ∨ _
  by_cases hlo : raw < a
  · right; rw [min_eq_right (le_trans hlo.le hab), max_eq_left hlo.le]
    exact clamp_boundary_prop (convex_Icc a b) (hdiff n) (hmag n) hm hα1 (hmem n) ⟨le_rfl, hab⟩
      (hξ n) (Or.inl ⟨(hmem n).1, hlo, ustar, hustar, hrn, hustar.1⟩)
  · push Not at hlo
    by_cases hhi : b < raw
    · right; rw [min_eq_left hhi.le, max_eq_right hab]
      exact clamp_boundary_prop (convex_Icc a b) (hdiff n) (hmag n) hm hα1 (hmem n) ⟨hab, le_rfl⟩
        (hξ n) (Or.inr ⟨(hmem n).2, hhi, ustar, hustar, hrn, hustar.2⟩)
    · push Not at hhi; left; rw [min_eq_right hhi, max_eq_right hlo]

private lemma boundedStep_convex_signed {Δ m M α r ξ u sgn : ℝ} {g : ℝ → ℝ}
    (hΔ : 0 < Δ) (hcurv : sgn = 1 ∧ ConvexOn ℝ univ g ∨ sgn = -1 ∧ ConcaveOn ℝ univ g)
    (hdiff : ∀ z, DifferentiableAt ℝ g z)
    (hmag : HasUniformDerivMagBounds g univ m M) (hm : 0 < m) (hmM : m ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) (hξ : |ξ| ≤ α * |deriv g u|) :
    let w := convexLyapunovWeight m M α; let q := convexInexactNewtonContractionFactor m M α
    asymNorm w (sgn * (r - g (boundedStepInexactNewtonStep Δ g r ξ u))) ≤
      max (q * asymNorm w (sgn * (r - g u)))
        (asymNorm w (sgn * (r - g u)) - min w 1 * (m * Δ)) := by
  have hpos_case : ∀ {f : ℝ → ℝ} {rf ξf uf : ℝ}, ConvexOn ℝ univ f →
      (∀ z, DifferentiableAt ℝ f z) → HasUniformPosDerivBounds f univ m M →
      |ξf| ≤ α * deriv f uf →
      asymNorm (convexLyapunovWeight m M α) (rf - f (boundedStepInexactNewtonStep Δ f rf ξf uf)) ≤
        max (convexInexactNewtonContractionFactor m M α *
          asymNorm (convexLyapunovWeight m M α) (rf - f uf))
          (asymNorm (convexLyapunovWeight m M α) (rf - f uf) -
            min (convexLyapunovWeight m M α) 1 * (m * Δ)) := by
    intro f rf ξf uf hcf hdf hpf hξf
    set w := convexLyapunovWeight m M α; set q := convexInexactNewtonContractionFactor m M α
    set raw := inexactNewtonGain f ξf uf * (rf - f uf)
    set u' := boundedStepInexactNewtonStep Δ f rf ξf uf
    have hξf_abs : |ξf| ≤ α * |deriv f uf| := by
      rwa [abs_of_pos (lt_of_lt_of_le hm (hpf uf trivial).1)]
    have hone : _ → asymNorm w (rf - f u') ≤ q * asymNorm w (rf - f uf) := fun hst ↦ by
      simpa [w, q] using oneStep_convex_signed convex_univ (Or.inl ⟨rfl, hcf⟩) (fun z _ ↦ hdf z)
        (hpf.toMagBounds hm.le) hm hmM hα0 hα1 hcond trivial trivial hξf_abs hst
    by_cases hraw : |raw| ≤ Δ
    · refine le_trans (hone (Or.inl ?_)) (le_max_left _ _)
      rw [show u' = boundedStepInexactNewtonStep Δ f rf ξf uf from rfl,
        boundedStepInexactNewtonStep_def, inexactNewtonStep_def,
        min_eq_right (abs_le.mp hraw).2, max_eq_right (abs_le.mp hraw).1]
    · push Not at hraw
      have hw0 := convexLyapunovWeight_pos hm hmM hα0 hα1 hcond
      have hd_pos : 0 < deriv f uf + ξf := by nlinarith [(hpf uf trivial).1, (abs_le.mp hξf).1]
      have hraw_eq : raw = (rf - f uf) / (deriv f uf + ξf) := by
        simp [raw, inexactNewtonGain_def, div_eq_inv_mul]
      have hdir : 0 ≤ (u' - uf) * (inexactNewtonStep f rf ξf uf - uf) ∧
          |u' - uf| ≤ |inexactNewtonStep f rf ξf uf - uf| := by
        rw [show inexactNewtonStep f rf ξf uf - uf = raw by simp [inexactNewtonStep_def, raw],
          show u' - uf = max (-Δ) (min Δ raw) by simp [u', boundedStepInexactNewtonStep_def, raw]]
        rcases le_total 0 raw with hr0 | hr0
        · have hle : Δ < raw := by rwa [abs_of_nonneg hr0] at hraw
          rw [min_eq_left hle.le, max_eq_right (by linarith), abs_of_pos hΔ, abs_of_nonneg hr0]
          exact ⟨mul_nonneg hΔ.le hr0, hle.le⟩
        · have hlt : raw < -Δ := by rw [abs_of_nonpos hr0] at hraw; linarith
          rw [min_eq_right (by linarith), max_eq_left hlt.le, abs_of_neg (neg_neg_of_pos hΔ),
            abs_of_nonpos hr0]
          exact ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) hr0, by linarith⟩
      by_cases hopp : (rf - f u') * (rf - f uf) ≤ 0
      · exact le_trans (hone (Or.inr ⟨hdir.1, hdir.2, hopp⟩)) (le_max_left _ _)
      · push Not at hopp; refine le_trans ?_ (le_max_right _ _)
        obtain ⟨c, _, _, hmvt⟩ := mvt_on_convex convex_univ (fun z _ ↦ hdf z)
          (mem_univ uf) (mem_univ u')
        have hdc_lo : m ≤ deriv f c := (hpf c trivial).1
        rcases lt_or_gt_of_ne (show raw ≠ 0 from fun hz ↦ by rw [hz, abs_zero] at hraw; linarith)
          with hneg | hpos_raw
        · have hlt : raw < -Δ := by rw [abs_of_neg hneg] at hraw; linarith
          have hu'_eq : u' = uf - Δ := by
            simp [u', boundedStepInexactNewtonStep_def, raw, min_eq_right (by linarith : raw ≤ Δ),
              max_eq_left hlt.le]; ring
          have he_neg : rf - f uf < 0 := by
            have := mul_neg_of_neg_of_pos (by rwa [← hraw_eq] : (rf - f uf) / (deriv f uf + ξf) < 0)
              hd_pos
            rwa [div_mul_cancel₀ _ hd_pos.ne'] at this
          have he'_neg := neg_of_mul_pos_left hopp he_neg.le
          rw [asymNorm_def, asymNorm_def, max_eq_right (by nlinarith), max_eq_right (by nlinarith)]
          have hdrop : m * Δ ≤ f uf - f u' := by
            rw [show f uf - f u' = deriv f c * Δ by
              rw [show u' - uf = -Δ by linarith [hu'_eq]] at hmvt; linarith]
            exact mul_le_mul_of_nonneg_right hdc_lo hΔ.le
          linarith [mul_le_mul_of_nonneg_right (min_le_right w 1) (mul_pos hm hΔ).le]
        · have hgt : Δ < raw := by rw [abs_of_pos hpos_raw] at hraw; linarith
          have hu'_eq : u' = uf + Δ := by
            simp [u', boundedStepInexactNewtonStep_def, raw, min_eq_left hgt.le,
              max_eq_right (by linarith : -Δ ≤ Δ)]
          have he_pos : 0 < rf - f uf := by
            have := mul_pos (by rwa [← hraw_eq] : 0 < (rf - f uf) / (deriv f uf + ξf)) hd_pos
            rwa [div_mul_cancel₀ _ hd_pos.ne'] at this
          have he'_pos := pos_of_mul_pos_left hopp he_pos.le
          rw [asymNorm_def, asymNorm_def, max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
          have hdrop : m * Δ ≤ f u' - f uf := by
            rw [show f u' - f uf = deriv f c * Δ by
              rw [show u' - uf = Δ by linarith [hu'_eq]] at hmvt; linarith]
            exact mul_le_mul_of_nonneg_right hdc_lo hΔ.le
          linarith [mul_le_mul_of_nonneg_left hdrop hw0.le,
            mul_le_mul_of_nonneg_right (min_le_left w 1) (mul_pos hm hΔ).le]
  have hconv_case : ∀ {f : ℝ → ℝ} {rf ξf : ℝ}, ConvexOn ℝ univ f →
      (∀ z, DifferentiableAt ℝ f z) → HasUniformDerivMagBounds f univ m M →
      |ξf| ≤ α * |deriv f u| →
      asymNorm (convexLyapunovWeight m M α) (rf - f (boundedStepInexactNewtonStep Δ f rf ξf u)) ≤
        max (convexInexactNewtonContractionFactor m M α *
          asymNorm (convexLyapunovWeight m M α) (rf - f u))
          (asymNorm (convexLyapunovWeight m M α) (rf - f u) -
            min (convexLyapunovWeight m M α) 1 * (m * Δ)) := by
    intro f rf ξf hcf hdf hmf hξf
    rcases deriv_const_sign_on_convex convex_univ (fun z _ ↦ hdf z) hmf hm with hpos | hneg
    · rw [abs_of_pos (lt_of_lt_of_le hm (hpos u trivial).1)] at hξf
      exact hpos_case (rf := rf) hcf hdf hpos hξf
    · have hderiv' : ∀ y, deriv (fun z ↦ f (-z)) y = -deriv f (-y) := fun y ↦ by
        have hc : HasDerivAt (fun z ↦ f (-z)) (deriv f (-y) * (-1)) y :=
          (hdf (-y)).hasDerivAt.comp y (hasDerivAt_id y).neg
        simpa using hc.deriv
      have hpos' : HasUniformPosDerivBounds (fun y ↦ f (-y)) univ m M := fun y _ ↦ by
        simpa [hderiv', deriv.neg] using hneg (-y) trivial
      have hconv' : ConvexOn ℝ univ (fun y ↦ f (-y)) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simpa only [smul_eq_mul, neg_add_rev, mul_neg, add_comm] using
          hcf.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab⟩
      have hdu : deriv f u < 0 := by have := (hneg u trivial).1; rw [deriv.neg] at this; linarith
      have hξ' : |-ξf| ≤ α * deriv (fun y ↦ f (-y)) (-u) := by
        rw [abs_neg, hderiv', neg_neg]; rwa [abs_of_neg hdu] at hξf
      have hres := hpos_case (rf := rf) hconv'
        (fun z ↦ (hdf (-z)).comp z differentiableAt_id.neg) hpos' hξ'
      have hclamp_neg : ∀ z : ℝ, max (-Δ) (min Δ (-z)) = -max (-Δ) (min Δ z) := fun z ↦ by
        rcases le_total z (-Δ) with hz1 | hz1
        · rw [min_eq_left (by linarith), max_eq_right (by linarith),
            min_eq_right (by linarith), max_eq_left hz1]; ring
        · rcases le_total Δ z with hz2 | hz2
          · rw [min_eq_right (by linarith), max_eq_left (by linarith),
              min_eq_left hz2, max_eq_right (by linarith)]
          · rw [min_eq_right (by linarith), max_eq_right (by linarith),
              min_eq_right hz2, max_eq_right hz1]
      have hrefl : boundedStepInexactNewtonStep Δ (fun y ↦ f (-y)) rf (-ξf) (-u) =
          -boundedStepInexactNewtonStep Δ f rf ξf u := by
        simp only [boundedStepInexactNewtonStep_def, inexactNewtonGain_def, hderiv', neg_neg]
        rw [show (-deriv f u + -ξf)⁻¹ * (rf - f u) = -((deriv f u + ξf)⁻¹ * (rf - f u)) by
          rw [show -deriv f u + -ξf = -(deriv f u + ξf) by ring, inv_neg]; ring, hclamp_neg]; ring
      simpa [hrefl] using hres
  intro w q; rcases hcurv with ⟨rfl, hconv⟩ | ⟨rfl, hconc⟩
  · simpa using hconv_case (rf := r) hconv hdiff hmag hξ
  · simp only [neg_one_mul]
    have hstep_neg : boundedStepInexactNewtonStep Δ (-g) (-r) (-ξ) u =
        boundedStepInexactNewtonStep Δ g r ξ u := by
      simp only [boundedStepInexactNewtonStep_def, inexactNewtonGain_def, Pi.neg_apply, deriv.neg]
      rw [show -deriv g u + -ξ = -(deriv g u + ξ) by ring, inv_neg,
        show -r - -g u = -(r - g u) by ring, neg_mul_neg]
    have hres := hconv_case (rf := -r) (ξf := -ξ) hconc.neg (fun z ↦ (hdiff z).neg)
      (fun x hx ↦ by simpa [deriv.neg] using hmag x hx) (by simpa [deriv.neg] using hξ)
    rwa [hstep_neg, Pi.neg_apply, Pi.neg_apply, show -r - -g
      (boundedStepInexactNewtonStep Δ g r ξ u) = -(r - g (boundedStepInexactNewtonStep Δ g r ξ u))
      by ring, show -r - -g u = -(r - g u) by ring] at hres

/-- Time-varying bounded-drift tracking for `boundedStepInexactNewtonIter` with step bound
$\Delta > 0$ when the drift perturbation is strictly smaller than the clamped progress floor. -/
theorem limsup_residual_boundedStepInexactNewtonIter {Δ m M α δ r u₀ : ℝ} {g : ℕ → ℝ → ℝ}
    {ξ : ℕ → ℝ} (hΔ : 0 < Δ)
    (hcurv : (∀ n, ConvexOn ℝ univ (g (n + 1))) ∨ (∀ n, ConcaveOn ℝ univ (g (n + 1))))
    (hdiff : ∀ n x, DifferentiableAt ℝ (g (n + 1)) x)
    (hmag : ∀ n, HasUniformDerivMagBounds (g (n + 1)) univ m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) (hδ : 0 ≤ δ)
    (hδ_small : (M / ((1 - α) * m) + 1) * max (convexLyapunovWeight m M α) 1 * δ <
      min (convexLyapunovWeight m M α) 1 * (m * Δ))
    (hξ : ∀ n, |ξ n| ≤ α * |deriv (g (n + 1)) (boundedStepInexactNewtonIter Δ g r ξ u₀ n)|)
    (hdrift : ∀ n, |g (n + 1) (boundedStepInexactNewtonIter Δ g r ξ u₀ n) -
      g n (boundedStepInexactNewtonIter Δ g r ξ u₀ n)| ≤ δ) :
    let u := boundedStepInexactNewtonIter Δ g r ξ u₀
    (∀ n, |u (n + 1) - u n| ≤ Δ) ∧ IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
      limsup (fun n ↦ |r - g n (u n)|) atTop ≤ convexInexactNewtonDriftBound m M α δ := by
  intro u
  have hstep_le : ∀ n, |u (n + 1) - u n| ≤ Δ := fun n ↦ by
    rw [show u (n + 1) - u n = max (-Δ) (min Δ
      (inexactNewtonGain (g (n + 1)) (ξ n) (u n) * (r - g n (u n)))) by simp [u]]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hmM : m ≤ M := le_trans (hmag 0 0 trivial).1 (hmag 0 0 trivial).2
  have hM : 0 < M := lt_of_lt_of_le hm hmM; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hw0 := convexLyapunovWeight_pos hm hmM hα0 hα1 hcond
  obtain ⟨hq0, hq1⟩ := convexInexactNewtonContractionFactor_mem_Ico hm hmM hα0 hα1 hcond
  set w := convexLyapunovWeight m M α; set q := convexInexactNewtonContractionFactor m M α
  have hmain : ∀ {sgn : ℝ}, |sgn| = 1 →
      (∀ n, sgn = 1 ∧ ConvexOn ℝ univ (g (n + 1)) ∨ sgn = -1 ∧ ConcaveOn ℝ univ (g (n + 1))) →
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
        IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ |r - g n (u n)|) ∧
        limsup (fun n ↦ |r - g n (u n)|) atTop ≤ convexInexactNewtonDriftBound m M α δ := by
    intro sgn hsgn hsc
    set B := (M / ((1 - α) * m) + 1) * max w 1 * δ; set c := min w 1 * (m * Δ)
    have hc : 0 < c := mul_pos (lt_min hw0 zero_lt_one) (mul_pos hm hΔ)
    have hshift : ∀ x y d, |y - x| ≤ d →
        asymNorm w (sgn * (r - x)) ≤ asymNorm w (sgn * (r - y)) + max w 1 * d := fun x y d hd ↦ by
      rw [show sgn * (r - x) = sgn * (r - y) + sgn * (y - x) by ring]
      exact (asymNorm_add_le _ _ _).trans <| add_le_add_right ((asymNorm_le_max_mul_abs hw0 _).trans
        (mul_le_mul_of_nonneg_left (by rwa [abs_mul, hsgn, one_mul]) (by positivity))) _
    have hrec : ∀ n, asymNorm w (sgn * (r - g (n + 1) (u (n + 1)))) ≤
        max (q * asymNorm w (sgn * (r - g n (u n))))
          (asymNorm w (sgn * (r - g n (u n))) - c) + B := fun n ↦ by
      set v := boundedStepInexactNewtonStep Δ (g (n + 1)) r (ξ n) (u n)
      have hv := boundedStep_convex_signed (r := r) hΔ (hsc n) (hdiff n) (hmag n)
        hm hmM hα0 hα1 hcond (hξ n)
      have hproj : |u (n + 1) - v| ≤
          |(u n + inexactNewtonGain (g (n + 1)) (ξ n) (u n) * (r - g n (u n))) -
            (u n + inexactNewtonGain (g (n + 1)) (ξ n) (u n) * (r - g (n + 1) (u n)))| := by
        rw [show u (n + 1) = boundedStepInexactNewtonIter Δ g r ξ u₀ (n + 1) from rfl,
          boundedStepInexactNewtonIter_succ,
          show v = boundedStepInexactNewtonStep Δ (g (n + 1)) r (ξ n) (u n) from rfl,
          boundedStepInexactNewtonStep_def, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
        exact nonexpansive_clamp_sub (-Δ) Δ _ _
      have h2_dr : |(r - g n (u n)) - (r - g (n + 1) (u n))| ≤ δ := by
        simpa [show (r - g n (u n)) - (r - g (n + 1) (u n)) =
          g (n + 1) (u n) - g n (u n) by ring] using hdrift n
      have hd_step := (step_dist_to_exact_le (hmag n) hm hα1 trivial (hξ n) hproj).trans
        (div_le_div_of_nonneg_right h2_dr (mul_pos h1α hm).le)
      have hlip : |g (n + 1) v - g (n + 1) (u (n + 1))| ≤ (M / ((1 - α) * m)) * δ := by
        rw [abs_sub_comm]
        exact (abs_sub_bounds_of_hasUniformDerivMagBounds convex_univ (fun z _ ↦ hdiff n z)
          (hmag n) trivial trivial).2.trans (by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm,
            mul_comm] using mul_le_mul_of_nonneg_left hd_step hM.le)
      have hsub1 := hshift (g (n + 1) (u (n + 1))) (g (n + 1) v) _ hlip
      have hsub2 := hshift (g (n + 1) (u n)) (g n (u n)) δ (by rw [abs_sub_comm]; exact hdrift n)
      have hmax_le : max (q * asymNorm w (sgn * (r - g (n + 1) (u n))))
          (asymNorm w (sgn * (r - g (n + 1) (u n))) - c) ≤
          max (q * asymNorm w (sgn * (r - g n (u n))))
            (asymNorm w (sgn * (r - g n (u n))) - c) + max w 1 * δ := by
        have hq_le1 : q * (max w 1 * δ) ≤ 1 * (max w 1 * δ) :=
          mul_le_mul_of_nonneg_right hq1.le (mul_nonneg (by positivity) hδ)
        have hleft := le_max_left (q * asymNorm w (sgn * (r - g n (u n))))
          (asymNorm w (sgn * (r - g n (u n))) - c)
        have hright := le_max_right (q * asymNorm w (sgn * (r - g n (u n))))
          (asymNorm w (sgn * (r - g n (u n))) - c)
        exact max_le (by linarith [mul_le_mul_of_nonneg_left hsub2 hq0]) (by linarith)
      linarith [show max w 1 * ((M / ((1 - α) * m)) * δ) + max w 1 * δ = B by simp only [B]; ring]
    obtain ⟨hbddV, _, hlimV⟩ := limsup_le_of_clamped_recurrence
      (x := fun n ↦ asymNorm w (sgn * (r - g n (u n)))) hq0 hq1 hc (mul_nonneg (mul_nonneg
        (add_pos (div_pos hM (mul_pos h1α hm)) zero_lt_one).le (by positivity)) hδ)
      hδ_small (fun _ ↦ asymNorm_nonneg hw0 _) hrec
    obtain ⟨hbdd, hcobdd, hlim⟩ := asymNorm_bound_to_abs hw0 hsgn hq1 hbddV hlimV
    exact ⟨hbdd, hcobdd,
      hlim.trans_eq (by simp only [convexInexactNewtonDriftBound_def, w, q]; ring)⟩
  rcases hcurv with hconv | hconc
  · exact ⟨hstep_le, hmain (by norm_num) fun n ↦ Or.inl ⟨rfl, hconv n⟩⟩
  · exact ⟨hstep_le, hmain (by norm_num) fun n ↦ Or.inr ⟨rfl, hconc n⟩⟩

end TrackingAndGuards

/-! ### 2. Stationary convergence theorems -/

section StationaryConvergence

/-- Stationary fixed-gain iteration $u_{n+1} = u_n + A (r - g(u_n))$ contracts geometrically and
converges to $u^\star$ whenever $0 < m \le g'(x) \le M$ on $\mathbb{R}$, $A > 0$, and $A M < 2$. -/
theorem tendsto_fixedGainIter_stationary {g : ℝ → ℝ} {m M r A u₀ ustar : ℝ}
    (hdiff : ∀ x, DifferentiableAt ℝ g x) (hpos : HasUniformPosDerivBounds g univ m M)
    (hm : 0 < m) (hA : 0 < A) (hAM : A * M < 2) (hroot : g ustar = r) :
    let q := max (|1 - A * m|) (|1 - A * M|)
    q < 1 ∧ (∀ n, |fixedGainIter (fun _ ↦ g) r A u₀ n - ustar| ≤ q ^ n * |u₀ - ustar|) ∧
      Tendsto (fixedGainIter (fun _ ↦ g) r A u₀) atTop (𝓝 ustar) := by
  intro q
  have hq0 : 0 ≤ q := le_trans (abs_nonneg _) (le_max_left _ _)
  have hq1 : q < 1 := max_lt
    (abs_lt.mpr ⟨by nlinarith [(hpos ustar trivial).1, (hpos ustar trivial).2], by nlinarith⟩)
    (abs_lt.mpr ⟨by linarith, by nlinarith [(hpos ustar trivial).1, (hpos ustar trivial).2]⟩)
  have hind : ∀ n, |fixedGainIter (fun _ ↦ g) r A u₀ n - ustar| ≤ q ^ n * |u₀ - ustar| := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨c, _, _, hmvt⟩ := mvt_on_convex convex_univ (fun z _ ↦ hdiff z)
        (mem_univ ustar) (mem_univ (fixedGainIter (fun _ ↦ g) r A u₀ n))
      obtain ⟨hdc_lo, hdc_hi⟩ := hpos c trivial
      have hid : fixedGainIter (fun _ ↦ g) r A u₀ (n + 1) - ustar =
          (1 - A * deriv g c) * (fixedGainIter (fun _ ↦ g) r A u₀ n - ustar) := by
        rw [fixedGainIter_succ, ← hroot]
        rw [hroot, show r - g (fixedGainIter (fun _ ↦ g) r A u₀ n) =
          -deriv g c * (fixedGainIter (fun _ ↦ g) r A u₀ n - ustar) by linarith]; ring
      have h1 := abs_le.mp (le_max_left (|1 - A * m|) (|1 - A * M|))
      have h2 := abs_le.mp (le_max_right (|1 - A * m|) (|1 - A * M|))
      calc |fixedGainIter (fun _ ↦ g) r A u₀ (n + 1) - ustar|
          = |1 - A * deriv g c| * |fixedGainIter (fun _ ↦ g) r A u₀ n - ustar| := by
            rw [hid, abs_mul]
        _ ≤ q * |fixedGainIter (fun _ ↦ g) r A u₀ n - ustar| :=
            mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_nonneg _)
        _ ≤ q ^ (n + 1) * |u₀ - ustar| := by
            simpa [pow_succ, mul_assoc, mul_comm q] using mul_le_mul_of_nonneg_left ih hq0
  refine ⟨hq1, hind, tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [Real.norm_eq_abs] using hind n)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |u₀ - ustar|)⟩

/-- Curvature-free global convergence of 1D inexact Newton when $0 < m \le |g'| \le M$,
$0 \le \alpha < 1$, and $M < 2 (1 - \alpha) m$. -/
theorem tendsto_inexactNewtonIter_of_curvatureFree {g : ℝ → ℝ} {m M α r u₀ ustar : ℝ} {ξ : ℕ → ℝ}
    (hdiff : ∀ x, DifferentiableAt ℝ g x) (hmag : HasUniformDerivMagBounds g univ m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : M < 2 * (1 - α) * m) (hroot : g ustar = r)
    (hrel : HasBoundedRelDerivError g ξ (inexactNewtonIter g r ξ u₀) α) :
    (∀ n, |r - g (inexactNewtonIter g r ξ u₀ n)| ≤
      (inexactNewtonContractionFactor m M α) ^ n * |r - g u₀|) ∧
      Tendsto (inexactNewtonIter g r ξ u₀) atTop (𝓝 ustar) ∧
      Tendsto (fun n ↦ g (inexactNewtonIter g r ξ u₀ n)) atTop (𝓝 r) := by
  have hmM : m ≤ M := le_trans (hmag ustar trivial).1 (hmag ustar trivial).2
  obtain ⟨hq0, _⟩ := inexactNewtonContractionFactor_mem_Ico hm hmM hα0 hα1 hcond
  set u := inexactNewtonIter g r ξ u₀
  have hind : ∀ n, |r - g (u n)| ≤ (inexactNewtonContractionFactor m M α) ^ n * |r - g u₀| := by
    intro n; induction n with
    | zero => simp [u]
    | succ n ih =>
      refine (oneStep_curvatureFree (ξ := ξ n) convex_univ (fun z _ ↦ hdiff z) hmag hm hmM hα0 hα1
        trivial trivial (hrel n) (Or.inl rfl)).trans ?_
      simpa [pow_succ, mul_assoc, mul_comm (inexactNewtonContractionFactor m M α)] using
        mul_le_mul_of_nonneg_left ih hq0
  obtain ⟨hbdd, _, hlim⟩ := limsup_residual_timeVarying_curvatureFree (g := fun _ ↦ g)
    (fun _ ↦ hdiff) (fun _ ↦ hmag) hm hα0 hα1 hcond le_rfl
    (by simpa [hasBoundedRelDerivError_iff, timeVaryingInexactNewtonIter_const] using hrel)
    (fun _ ↦ by simp)
  rw [timeVaryingInexactNewtonIter_const] at hbdd hlim
  rw [inexactNewtonDriftBound_def, mul_zero] at hlim
  exact ⟨hind, tendsto_of_limsup_zero_residual convex_univ (fun z _ ↦ hdiff z) hmag hm
    trivial hroot (fun _ ↦ trivial) hbdd hlim⟩

/-- Sharp two-sided global convergence of 1D inexact Newton on convex or concave $g$ under
$\alpha M < (1 - \alpha) m$. -/
theorem tendsto_inexactNewtonIter_of_convex_or_concave {g : ℝ → ℝ} {m M α r u₀ ustar : ℝ}
    {ξ : ℕ → ℝ} (hcurv : ConvexOn ℝ univ g ∨ ConcaveOn ℝ univ g)
    (hdiff : ∀ x, DifferentiableAt ℝ g x) (hmag : HasUniformDerivMagBounds g univ m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) (hroot : g ustar = r)
    (hrel : HasBoundedRelDerivError g ξ (inexactNewtonIter g r ξ u₀) α) :
    Tendsto (inexactNewtonIter g r ξ u₀) atTop (𝓝 ustar) ∧
      Tendsto (fun n ↦ g (inexactNewtonIter g r ξ u₀ n)) atTop (𝓝 r) := by
  obtain ⟨hbdd, _, hlim⟩ := limsup_residual_timeVarying_convex_or_concave (g := fun _ ↦ g)
    (hcurv.imp (fun hc _ ↦ hc) (fun hc _ ↦ hc)) (fun _ ↦ hdiff) (fun _ ↦ hmag) hm hα0 hα1 hcond
    le_rfl (by simpa [hasBoundedRelDerivError_iff, timeVaryingInexactNewtonIter_const] using hrel)
    (fun _ ↦ by simp)
  rw [timeVaryingInexactNewtonIter_const] at hbdd hlim
  rw [convexInexactNewtonDriftBound_def, mul_zero] at hlim
  exact tendsto_of_limsup_zero_residual convex_univ (fun z _ ↦ hdiff z) hmag hm
    trivial hroot (fun _ ↦ trivial) hbdd hlim

/-- One-sided / damped global convergence of 1D inexact Newton on convex or concave $g$ when
$0 \le \xi_n g'(u_n)$ and $|\xi_n| \le \alpha |g'(u_n)|$ for any $\alpha \ge 0$. -/
theorem tendsto_inexactNewtonIter_of_oneSided {g : ℝ → ℝ} {m M α r u₀ ustar : ℝ} {ξ : ℕ → ℝ}
    (hcurv : ConvexOn ℝ univ g ∨ ConcaveOn ℝ univ g)
    (hdiff : ∀ x, DifferentiableAt ℝ g x) (hmag : HasUniformDerivMagBounds g univ m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hroot : g ustar = r)
    (hdamp : ∀ n, 0 ≤ ξ n * deriv g (inexactNewtonIter g r ξ u₀ n))
    (hrel : HasBoundedRelDerivError g ξ (inexactNewtonIter g r ξ u₀) α) :
    Tendsto (inexactNewtonIter g r ξ u₀) atTop (𝓝 ustar) ∧
      Tendsto (fun n ↦ g (inexactNewtonIter g r ξ u₀ n)) atTop (𝓝 r) := by
  obtain ⟨hbdd, _, hlim⟩ := limsup_residual_timeVarying_oneSided (g := fun _ ↦ g)
    (hcurv.imp (fun hc _ ↦ hc) (fun hc _ ↦ hc)) (fun _ ↦ hdiff) (fun _ ↦ hmag) hm hα0 le_rfl
    (by simpa [timeVaryingInexactNewtonIter_const] using hdamp)
    (by simpa [hasBoundedRelDerivError_iff, timeVaryingInexactNewtonIter_const] using hrel)
    (fun _ ↦ by simp)
  rw [timeVaryingInexactNewtonIter_const] at hbdd hlim
  rw [oneSidedConvexDriftBound_def, mul_zero] at hlim
  exact tendsto_of_limsup_zero_residual convex_univ (fun z _ ↦ hdiff z) hmag hm
    trivial hroot (fun _ ↦ trivial) hbdd hlim

/-- Exact 1D Newton global convergence on convex or concave $g$ with $0 < m \le |g'(x)| \le M$. -/
theorem tendsto_newtonIter_of_convex_or_concave {g : ℝ → ℝ} {m M r u₀ ustar : ℝ}
    (hcurv : ConvexOn ℝ univ g ∨ ConcaveOn ℝ univ g)
    (hdiff : ∀ x, DifferentiableAt ℝ g x) (hmag : HasUniformDerivMagBounds g univ m M)
    (hm : 0 < m) (hroot : g ustar = r) :
    Tendsto (newtonIter g r u₀) atTop (𝓝 ustar) ∧
      Tendsto (fun n ↦ g (newtonIter g r u₀ n)) atTop (𝓝 r) := by
  rw [← inexactNewtonIter_zero_pert]
  exact tendsto_inexactNewtonIter_of_oneSided hcurv hdiff hmag hm le_rfl hroot
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Stationary local convergence of `lowerGuardedInexactNewtonIter` on $[a, \infty)$ under
$\alpha M < (1 - \alpha) m$. -/
theorem tendsto_lowerGuardedInexactNewtonIter {a m M α r u₀ ustar : ℝ} {g : ℝ → ℝ} {ξ : ℕ → ℝ}
    (hu₀ : u₀ ∈ Ici a) (hustar : ustar ∈ Ici a)
    (hcurv : ConvexOn ℝ (Ici a) g ∨ ConcaveOn ℝ (Ici a) g)
    (hdiff : ∀ x ∈ Ici a, DifferentiableAt ℝ g x) (hmag : HasUniformDerivMagBounds g (Ici a) m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) (hroot : g ustar = r)
    (hrel : HasBoundedRelDerivError g ξ (lowerGuardedInexactNewtonIter a (fun _ ↦ g) r ξ u₀) α) :
    (∀ n, lowerGuardedInexactNewtonIter a (fun _ ↦ g) r ξ u₀ n ∈ Ici a) ∧
      Tendsto (lowerGuardedInexactNewtonIter a (fun _ ↦ g) r ξ u₀) atTop (𝓝 ustar) ∧
      Tendsto (fun n ↦ g (lowerGuardedInexactNewtonIter a (fun _ ↦ g) r ξ u₀ n)) atTop (𝓝 r) := by
  have hmem : ∀ n, lowerGuardedInexactNewtonIter a (fun _ ↦ g) r ξ u₀ n ∈ Ici a := fun n ↦ by
    induction n with
    | zero => exact hu₀
    | succ n _ => rw [lowerGuardedInexactNewtonIter_succ]; exact le_lowerGuard_left a _
  obtain ⟨hbdd, _, hlim⟩ := limsup_residual_lowerGuardedInexactNewtonIter (g := fun _ ↦ g)
    hu₀ (fun _ ↦ ⟨ustar, hustar, hroot⟩) (hcurv.imp (fun hc _ ↦ hc) (fun hc _ ↦ hc))
    (fun _ ↦ hdiff) (fun _ ↦ hmag) hm hα0 hα1 hcond le_rfl hrel (fun _ ↦ by simp)
  rw [convexInexactNewtonDriftBound_def, mul_zero] at hlim
  exact ⟨hmem, tendsto_of_limsup_zero_residual (convex_Ici a) hdiff hmag hm hustar hroot hmem
    hbdd hlim⟩

/-- Stationary local convergence of `boxClampedInexactNewtonIter` on $[a, b]$ under
$\alpha M < (1 - \alpha) m$. -/
theorem tendsto_boxClampedInexactNewtonIter {a b m M α r u₀ ustar : ℝ} {g : ℝ → ℝ} {ξ : ℕ → ℝ}
    (hu₀ : u₀ ∈ Icc a b) (hustar : ustar ∈ Icc a b)
    (hcurv : ConvexOn ℝ (Icc a b) g ∨ ConcaveOn ℝ (Icc a b) g)
    (hdiff : ∀ x ∈ Icc a b, DifferentiableAt ℝ g x)
    (hmag : HasUniformDerivMagBounds g (Icc a b) m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) (hroot : g ustar = r)
    (hrel : HasBoundedRelDerivError g ξ (boxClampedInexactNewtonIter a b (fun _ ↦ g) r ξ u₀) α) :
    (∀ n, boxClampedInexactNewtonIter a b (fun _ ↦ g) r ξ u₀ n ∈ Icc a b) ∧
      Tendsto (boxClampedInexactNewtonIter a b (fun _ ↦ g) r ξ u₀) atTop (𝓝 ustar) ∧
      Tendsto (fun n ↦ g (boxClampedInexactNewtonIter a b (fun _ ↦ g) r ξ u₀ n)) atTop (𝓝 r) := by
  have hab : a ≤ b := hu₀.1.trans hu₀.2
  have hmem : ∀ n, boxClampedInexactNewtonIter a b (fun _ ↦ g) r ξ u₀ n ∈ Icc a b := fun n ↦ by
    induction n with
    | zero => exact hu₀
    | succ n _ =>
      rw [boxClampedInexactNewtonIter_succ]; exact ⟨le_max_left a _, max_le hab (min_le_left b _)⟩
  obtain ⟨hbdd, _, hlim⟩ := limsup_residual_boxClampedInexactNewtonIter (g := fun _ ↦ g)
    hu₀ (fun _ ↦ ⟨ustar, hustar, hroot⟩) (hcurv.imp (fun hc _ ↦ hc) (fun hc _ ↦ hc))
    (fun _ ↦ hdiff) (fun _ ↦ hmag) hm hα0 hα1 hcond le_rfl hrel (fun _ ↦ by simp)
  rw [convexInexactNewtonDriftBound_def, mul_zero] at hlim
  exact ⟨hmem, tendsto_of_limsup_zero_residual (convex_Icc a b) hdiff hmag hm hustar hroot hmem
    hbdd hlim⟩

/-- Stationary global convergence of `boundedStepInexactNewtonIter` on convex or concave $g$ under
$\alpha M < (1 - \alpha) m$ for any step bound $\Delta > 0$. -/
theorem tendsto_boundedStepInexactNewtonIter {Δ m M α r u₀ ustar : ℝ} {g : ℝ → ℝ} {ξ : ℕ → ℝ}
    (hΔ : 0 < Δ) (hcurv : ConvexOn ℝ univ g ∨ ConcaveOn ℝ univ g)
    (hdiff : ∀ x, DifferentiableAt ℝ g x) (hmag : HasUniformDerivMagBounds g univ m M)
    (hm : 0 < m) (hα0 : 0 ≤ α) (hα1 : α < 1) (hcond : α * M < (1 - α) * m) (hroot : g ustar = r)
    (hrel : HasBoundedRelDerivError g ξ (boundedStepInexactNewtonIter Δ (fun _ ↦ g) r ξ u₀) α) :
    Tendsto (boundedStepInexactNewtonIter Δ (fun _ ↦ g) r ξ u₀) atTop (𝓝 ustar) ∧
      Tendsto (fun n ↦ g (boundedStepInexactNewtonIter Δ (fun _ ↦ g) r ξ u₀ n)) atTop (𝓝 r) := by
  have hmM : m ≤ M := le_trans (hmag ustar trivial).1 (hmag ustar trivial).2
  have hw0 := convexLyapunovWeight_pos hm hmM hα0 hα1 hcond
  have hδ_small : (M / ((1 - α) * m) + 1) * max (convexLyapunovWeight m M α) 1 * 0 <
      min (convexLyapunovWeight m M α) 1 * (m * Δ) := by
    rw [mul_zero]; exact mul_pos (lt_min hw0 zero_lt_one) (mul_pos hm hΔ)
  obtain ⟨_, hbdd, _, hlim⟩ := limsup_residual_boundedStepInexactNewtonIter (g := fun _ ↦ g) hΔ
    (hcurv.imp (fun hc _ ↦ hc) (fun hc _ ↦ hc)) (fun _ ↦ hdiff) (fun _ ↦ hmag)
    hm hα0 hα1 hcond le_rfl hδ_small hrel (fun _ ↦ by simp)
  rw [convexInexactNewtonDriftBound_def, mul_zero] at hlim
  exact tendsto_of_limsup_zero_residual convex_univ (fun z _ ↦ hdiff z) hmag hm
    trivial hroot (fun _ ↦ trivial) hbdd hlim

end StationaryConvergence

/-! ### 3. Sharpness counterexamples -/

section Sharpness

private lemma not_tendsto_of_two_cycle {u : ℕ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (heven : ∀ k, u (2 * k) = a) (hodd : ∀ k, u (2 * k + 1) = b) :
    ¬ ∃ L, Tendsto u atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (|a - b| / 2)
    (half_pos (abs_pos.mpr (sub_ne_zero.mpr hab)))
  have h1 := hN (2 * N) (by omega); have h2 := hN (2 * N + 1) (by omega)
  rw [Real.dist_eq, heven N] at h1; rw [Real.dist_eq, hodd N] at h2
  linarith [show |a - b| ≤ |a - L| + |b - L| by simpa [abs_sub_comm L b] using abs_sub_le a L b]

/-- Without a uniform positive derivative lower bound, exact 1D Newton on the strictly convex
positive-derivative function $\exp$ with $r < 0$ diverges to $-\infty$, and the tracking residual
converges to $r \ne 0$. -/
theorem tendsto_newtonIter_exp_atBot {r : ℝ} (hr : r < 0) (u₀ : ℝ) :
    Tendsto (newtonIter Real.exp r u₀) atTop atBot ∧
      Tendsto (fun n ↦ trackingResidual Real.exp r (newtonIter Real.exp r u₀ n)) atTop (𝓝 r) := by
  set u := newtonIter Real.exp r u₀
  have hstep : ∀ n, u (n + 1) ≤ u n - 1 := fun n ↦ by
    have h1 : u (n + 1) = u n + (r - Real.exp (u n)) / Real.exp (u n) := by
      simp [u, newtonStep_def, newtonGain_def, Real.deriv_exp, div_eq_inv_mul]
    linarith [(div_lt_iff₀ (Real.exp_pos (u n))).mpr (by linarith : r - Real.exp (u n) <
      -1 * Real.exp (u n))]
  have hind : ∀ n : ℕ, u n ≤ u₀ + -(n : ℝ) := fun n ↦ by
    induction n with | zero => simp [u] | succ n ih => push_cast; linarith [hstep n]
  have hbot : Tendsto u atTop atBot := tendsto_atBot_mono hind (tendsto_atBot_add_const_left
    atTop u₀ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  exact ⟨hbot, by simpa [trackingResidual_def] using
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hbot)⟩

/-- Closed-form trajectory for inexact 1D Newton on $\mathrm{id}$ with constant perturbation
$-\beta$ ($\beta \ne 1$). -/
theorem inexactNewtonIter_id_const_sub {r β u₀ : ℝ} (hβ : β ≠ 1) (n : ℕ) :
    inexactNewtonIter id r (fun _ ↦ -β) u₀ n - r = (-β / (1 - β)) ^ n * (u₀ - r) := by
  have hden : (1 : ℝ) + -β ≠ 0 := fun h ↦ hβ (by linarith)
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : inexactNewtonStep id r (-β) (inexactNewtonIter id r (fun _ ↦ -β) u₀ n) - r =
        (-β / (1 - β)) * (inexactNewtonIter id r (fun _ ↦ -β) u₀ n - r) := by
      simp only [inexactNewtonStep_def, inexactNewtonGain_def, deriv_id, id_eq]
      field_simp [hden, sub_ne_zero.mpr hβ.symm]; ring
    rw [inexactNewtonIter_succ, hstep, ih, pow_succ]; ring

/-- At $50\%$ negative perturbation ($\beta = 1/2$, $|\xi_n| / |g'(u_n)| = 1/2 < 1$), inexact
Newton on $\mathrm{id}$ enters a non-convergent period-$2$ oscillation whenever $u_0 \ne r$. -/
theorem not_tendsto_inexactNewtonIter_id_neg_half {r u₀ : ℝ} (hu₀ : u₀ ≠ r) :
    (∀ n, inexactNewtonIter id r (fun _ ↦ -(1 / 2 : ℝ)) u₀ n - r = (-1) ^ n * (u₀ - r)) ∧
      ¬ ∃ L, Tendsto (inexactNewtonIter id r (fun _ ↦ -(1 / 2 : ℝ)) u₀) atTop (𝓝 L) := by
  have hform : ∀ n, inexactNewtonIter id r (fun _ ↦ -(1 / 2 : ℝ)) u₀ n - r =
      (-1) ^ n * (u₀ - r) := fun n ↦ by
    rw [inexactNewtonIter_id_const_sub (by norm_num)]; congr 1; norm_num
  refine ⟨hform, not_tendsto_of_two_cycle (a := u₀) (b := 2 * r - u₀) (fun h ↦ hu₀ (by linarith))
    (fun k ↦ ?_) (fun k ↦ ?_)⟩
  · have h := hform (2 * k); rw [show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num] at h
    linarith
  · have h := hform (2 * k + 1)
    rw [show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_add, pow_mul]; norm_num] at h; linarith

/-- For $\beta \in (1/2, 1)$ ($50\% < |\xi_n| / |g'(u_n)| < 100\%$), inexact Newton on $\mathrm{id}$
blows up exponentially ($|u_n| \to \infty$) whenever $u_0 \ne r$. -/
theorem tendsto_abs_inexactNewtonIter_id_atTop {r β u₀ : ℝ} (hβ_lo : 1 / 2 < β) (hβ_hi : β < 1)
    (hu₀ : u₀ ≠ r) :
    Tendsto (fun n ↦ |inexactNewtonIter id r (fun _ ↦ -β) u₀ n|) atTop atTop := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ_hi
  have hpow : Tendsto (fun n : ℕ ↦ (β / (1 - β)) ^ n * |u₀ - r| + -|r|) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-|r|) <|
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div h1β).mpr (by linarith))).atTop_mul_const
        (abs_pos.mpr (sub_ne_zero.mpr hu₀))
  refine tendsto_atTop_mono (fun n ↦ ?_) hpow
  have hf := congrArg abs (inexactNewtonIter_id_const_sub (r := r) (u₀ := u₀) hβ_hi.ne n)
  rw [abs_mul, abs_pow, show |-β / (1 - β)| = β / (1 - β) by
    rw [neg_div, abs_neg, abs_of_pos (div_pos (by linarith) h1β)]] at hf
  linarith [abs_sub (inexactNewtonIter id r (fun _ ↦ -β) u₀ n) r]

private lemma hyperbola_model_props {m M c ε : ℝ} (hmM : m < M) (hε : 0 < ε) :
    let g : ℝ → ℝ := fun x ↦
      (M + m) / 2 * x + (M - m) / 2 * (√((x - c) ^ 2 + ε ^ 2) - √(c ^ 2 + ε ^ 2))
    let D : ℝ → ℝ := fun x ↦ (M + m) / 2 + (M - m) / 2 * ((x - c) / √((x - c) ^ 2 + ε ^ 2))
    ContDiff ℝ 2 g ∧ StrictConvexOn ℝ univ g ∧ HasUniformPosDerivBounds g univ m M ∧
      g 0 = 0 ∧ ∀ x, deriv g x = D x := by
  intro g D
  have hpos_rad : ∀ x : ℝ, 0 < (x - c) ^ 2 + ε ^ 2 := fun x ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hg_smooth : ContDiff ℝ 2 g :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul
      ((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
        (fun x ↦ (hpos_rad x).ne') |>.sub contDiff_const))
  have hg_deriv : ∀ x, HasDerivAt g (D x) x := fun x ↦ by
    have hlin : HasDerivAt (fun z ↦ z - c) 1 x := by simpa using (hasDerivAt_id x).sub_const c
    have h1 : HasDerivAt (fun z ↦ (z - c) ^ 2 + ε ^ 2) (2 * (x - c)) x := by
      simpa using (hlin.pow 2).add_const (ε ^ 2)
    refine (((hasDerivAt_id x).const_mul ((M + m) / 2)).add
      (((h1.sqrt (hpos_rad x).ne').sub_const √(c ^ 2 + ε ^ 2)).const_mul ((M - m) / 2))).congr_deriv
      ?_
    change _ = (M + m) / 2 + (M - m) / 2 * ((x - c) / √((x - c) ^ 2 + ε ^ 2))
    field_simp [(Real.sqrt_pos.mpr (hpos_rad x)).ne']
  have hderiv_eq : ∀ x, deriv g x = D x := fun x ↦ (hg_deriv x).deriv
  have hD_deriv_pos : ∀ x, 0 < deriv (deriv g) x := fun x ↦ by
    rw [show deriv g = D from funext hderiv_eq]
    have hsq_pos : 0 < √((x - c) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (hpos_rad x)
    have hlin : HasDerivAt (fun z ↦ z - c) 1 x := by simpa using (hasDerivAt_id x).sub_const c
    have h1 : HasDerivAt (fun z ↦ √((z - c) ^ 2 + ε ^ 2))
        ((x - c) / √((x - c) ^ 2 + ε ^ 2)) x := by
      have hsq1 : HasDerivAt (fun z ↦ (z - c) ^ 2 + ε ^ 2) (2 * (x - c)) x := by
        simpa using (hlin.pow 2).add_const (ε ^ 2)
      convert hsq1.sqrt (hpos_rad x).ne' using 1; field_simp [hsq_pos.ne']
    have hD : HasDerivAt D (0 + (M - m) / 2 *
        ((1 * √((x - c) ^ 2 + ε ^ 2) - (x - c) * ((x - c) / √((x - c) ^ 2 + ε ^ 2))) /
          √((x - c) ^ 2 + ε ^ 2) ^ 2)) x :=
      (hasDerivAt_const x ((M + m) / 2)).add ((hlin.div h1 hsq_pos.ne').const_mul ((M - m) / 2))
    rw [hD.deriv, zero_add, show 1 * √((x - c) ^ 2 + ε ^ 2) -
      (x - c) * ((x - c) / √((x - c) ^ 2 + ε ^ 2)) = ε ^ 2 / √((x - c) ^ 2 + ε ^ 2) by
      field_simp [hsq_pos.ne']; rw [Real.sq_sqrt (hpos_rad x).le]; ring]
    exact mul_pos (div_pos (sub_pos.mpr hmM) two_pos)
      (div_pos (div_pos (sq_pos_of_pos hε) hsq_pos) (sq_pos_of_pos hsq_pos))
  have hstrict_conv : StrictConvexOn ℝ univ g := by
    have hdiff_D : Differentiable ℝ (deriv g) := by
      rw [show deriv g = D from funext hderiv_eq]
      exact (differentiable_const _).add ((differentiable_const _).mul
        ((differentiable_id.sub_const c).div
          ((((differentiable_id.sub_const c).pow 2).add_const _).sqrt fun x ↦ (hpos_rad x).ne')
          fun x ↦ (Real.sqrt_pos.mpr (hpos_rad x)).ne'))
    have hsmono : StrictMonoOn (deriv g) (interior (univ : Set ℝ)) := by
      rw [interior_univ]
      exact strictMonoOn_of_deriv_pos convex_univ hdiff_D.continuous.continuousOn
        fun x _ ↦ by rw [interior_univ] at *; exact hD_deriv_pos x
    exact hsmono.strictConvexOn_of_deriv convex_univ hg_smooth.continuous.continuousOn
  have hbounds : HasUniformPosDerivBounds g univ m M := fun x _ ↦ by
    rw [hderiv_eq x]
    have hsq_pos : 0 < √((x - c) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (hpos_rad x)
    have habs_lt : |(x - c) / √((x - c) ^ 2 + ε ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hsq_pos, div_le_one hsq_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_pos_of_pos hε])
    obtain ⟨hrat1, hrat2⟩ := abs_le.mp habs_lt
    change m ≤ (M + m) / 2 + (M - m) / 2 * ((x - c) / √((x - c) ^ 2 + ε ^ 2)) ∧
      (M + m) / 2 + (M - m) / 2 * ((x - c) / √((x - c) ^ 2 + ε ^ 2)) ≤ M
    exact ⟨by nlinarith [sub_pos.mpr hmM], by nlinarith [sub_pos.mpr hmM]⟩
  exact ⟨hg_smooth, hstrict_conv, hbounds, by simp [g], hderiv_eq⟩

private lemma sqrt_sq_add_bounds {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    t < √(t ^ 2 + ε ^ 2) ∧ √(t ^ 2 + ε ^ 2) ≤ t + ε ∧
      1 - ε / t ≤ t / √(t ^ 2 + ε ^ 2) ∧ (-t) / √(t ^ 2 + ε ^ 2) ≤ -1 + ε / t := by
  have h1 : t < √(t ^ 2 + ε ^ 2) := by
    simpa [Real.sqrt_sq ht.le] using
      Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith [sq_pos_of_pos hε] : t ^ 2 < t ^ 2 + ε ^ 2)
  have h2 : √(t ^ 2 + ε ^ 2) ≤ t + ε := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h3 : 1 - ε / t ≤ t / √(t ^ 2 + ε ^ 2) := by
    rw [le_div_iff₀ (lt_trans ht h1)]
    rcases le_total (1 - ε / t) 0 with hle | hge
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hle (lt_trans ht h1).le) ht.le
    · have hp : (1 - ε / t) * (t + ε) = t - ε ^ 2 / t := by field_simp [ht.ne']; ring
      linarith [mul_le_mul_of_nonneg_left h2 hge, div_pos (sq_pos_of_pos hε) ht]
  exact ⟨h1, h2, h3, by rw [neg_div]; linarith⟩

private lemma inexactNewtonIter_two_cycle_props {g : ℝ → ℝ} {α A : ℝ}
    (hdA : 0 < deriv g (-A)) (hdB : 0 < deriv g (1 - A))
    (hgA_pos : 0 < -g (-A)) (hgB_pos : 0 < g (1 - A))
    (hA_lo : (1 - α) * deriv g (-A) < -g (-A)) (hA_hi : -g (-A) < (1 + α) * deriv g (-A))
    (hB_lo : (1 - α) * deriv g (1 - A) < g (1 - A))
    (hB_hi : g (1 - A) < (1 + α) * deriv g (1 - A)) :
    let ξ : ℕ → ℝ := fun n ↦
      if n % 2 = 0 then -g (-A) - deriv g (-A) else g (1 - A) - deriv g (1 - A)
    (∀ n, |ξ n| < α * |deriv g (inexactNewtonIter g 0 ξ (-A) n)|) ∧
      (∀ n, |ξ n| < α * |deriv g (inexactNewtonIter g 0 ξ (-A) (n + 2))|) ∧
      (¬ ∃ L, Tendsto (inexactNewtonIter g 0 ξ (-A)) atTop (𝓝 L)) ∧
      ¬ Tendsto (fun n ↦ trackingResidual g 0 (inexactNewtonIter g 0 ξ (-A) n)) atTop (𝓝 0) := by
  set B := 1 - A
  intro ξ
  have hstepA : inexactNewtonStep g 0 (-g (-A) - deriv g (-A)) (-A) = B := by
    simp only [inexactNewtonStep_def, inexactNewtonGain_def,
      show deriv g (-A) + (-g (-A) - deriv g (-A)) = -g (-A) by ring, zero_sub]
    rw [inv_mul_cancel₀ hgA_pos.ne']; simp only [B]; ring
  have hstepB : inexactNewtonStep g 0 (g B - deriv g B) B = -A := by
    simp only [inexactNewtonStep_def, inexactNewtonGain_def,
      show deriv g B + (g B - deriv g B) = g B by ring, zero_sub]
    rw [show (g B)⁻¹ * -g B = -1 by field_simp [hgB_pos.ne']]; simp only [B]; ring
  have hiter : ∀ n, inexactNewtonIter g 0 ξ (-A) n = if n % 2 = 0 then -A else B := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [inexactNewtonIter_succ, ih]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [ξ, B, h0, show (n + 1) % 2 = 1 by omega, hstepA]
      · simp [ξ, B, h1, show (n + 1) % 2 = 0 by omega, hstepB]
  have hrel0 : ∀ n, |ξ n| < α * |deriv g (inexactNewtonIter g 0 ξ (-A) n)| := fun n ↦ by
    rw [hiter n]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp only [ξ, h0, ↓reduceIte, abs_of_pos hdA]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · simp only [ξ, B, h1, one_ne_zero, ↓reduceIte, abs_of_pos hdB]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hrel2 : ∀ n, |ξ n| < α * |deriv g (inexactNewtonIter g 0 ξ (-A) (n + 2))| := fun n ↦ by
    have heq : inexactNewtonIter g 0 ξ (-A) (n + 2) = inexactNewtonIter g 0 ξ (-A) n := by
      rw [hiter (n + 2), hiter n, Nat.add_mod_right]
    rw [heq]; exact hrel0 n
  have hnot_conv : ¬ ∃ L, Tendsto (inexactNewtonIter g 0 ξ (-A)) atTop (𝓝 L) :=
    not_tendsto_of_two_cycle (a := -A) (b := B) (by simp only [B]; linarith)
      (fun k ↦ by rw [hiter]; simp) (fun k ↦ by rw [hiter]; simp)
  have hnot_res : ¬ Tendsto (fun n ↦ trackingResidual g 0 (inexactNewtonIter g 0 ξ (-A) n))
      atTop (𝓝 0) := fun hres ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hres (g B / 2) (half_pos hgB_pos)
    have h := hN (2 * N + 1) (by omega)
    rw [Real.dist_eq, hiter, show (2 * N + 1) % 2 = 1 by omega] at h
    simp only [one_ne_zero, ↓reduceIte, trackingResidual_def, zero_sub, sub_zero, abs_neg,
      abs_of_pos hgB_pos] at h
    linarith
  exact ⟨hrel0, hrel2, hnot_conv, hnot_res⟩

/-- Sharpness of the convex threshold $\alpha M < (1 - \alpha) m$: for every $0 < m < M$ and
$0 < \alpha < 1$ with $(1 - \alpha) m < \alpha M$, there exist a $C^2$ strictly convex function
$g : \mathbb{R} \to \mathbb{R}$ with $g(0) = 0$ and $m \le g'(x) \le M$ everywhere, an initial
point $u_0$, and a period-$2$ perturbation sequence $\xi$ satisfying
$|\xi_n| < \alpha |g'(u_n)|$ and $|\xi_n| < \alpha |g'(u_{n+2})|$ for all $n$ such that
`inexactNewtonIter g 0 ξ u₀` fails to converge and its residual fails to converge to $0$. -/
theorem exists_smooth_strictConvex_inexactNewton_not_convergent {m M α : ℝ}
    (hm : 0 < m) (hmM : m < M) (hα0 : 0 < α) (hα1 : α < 1) (hbad : (1 - α) * m < α * M) :
    ∃ (g : ℝ → ℝ) (ξ : ℕ → ℝ) (u₀ : ℝ),
      ContDiff ℝ 2 g ∧ StrictConvexOn ℝ univ g ∧ HasUniformPosDerivBounds g univ m M ∧ g 0 = 0 ∧
      (∀ n, |ξ n| < α * |deriv g (inexactNewtonIter g 0 ξ u₀ n)|) ∧
      (∀ n, |ξ n| < α * |deriv g (inexactNewtonIter g 0 ξ u₀ (n + 2))|) ∧
      (¬ ∃ L, Tendsto (inexactNewtonIter g 0 ξ u₀) atTop (𝓝 L)) ∧
      ¬ Tendsto (fun n ↦ trackingResidual g 0 (inexactNewtonIter g 0 ξ u₀ n)) atTop (𝓝 0) := by
  have hM : 0 < M := hm.trans hmM
  set lo := (1 - α) * m / M; set hi := min α ((1 + α) * m / M)
  have hlo_lt_hi : lo < hi := lt_min ((div_lt_iff₀ hM).mpr hbad)
    ((div_lt_div_iff_of_pos_right hM).mpr (mul_lt_mul_of_pos_right (by linarith) hm))
  set A := (lo + hi) / 2; set B := 1 - A
  have hloA : lo < A := by simp only [A]; linarith
  have hAhi : A < hi := by simp only [A]; linarith
  have hA0 : 0 < A := lt_of_le_of_lt (div_nonneg (mul_nonneg (by linarith) hm.le) hM.le) hloA
  have hAα : A < α := lt_of_lt_of_le hAhi (min_le_left _ _)
  have hMA_lo : (1 - α) * m < M * A := by have := (div_lt_iff₀ hM).mp hloA; linarith
  have hMA_hi : M * A < (1 + α) * m := by
    have := (lt_div_iff₀ hM).mp (lt_of_lt_of_le hAhi (min_le_right _ _)); linarith
  set η := min (A / 2) ((M * A - (1 - α) * m) / (2 * (M - m)))
  have hη0 : 0 < η := lt_min (half_pos hA0)
    (div_pos (sub_pos.mpr hMA_lo) (mul_pos two_pos (sub_pos.mpr hmM)))
  have hηA : η < A := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hA0)
  have hη_gap : (1 - α) * m < M * A - (M - m) * η := by
    have hm_le := mul_le_mul_of_nonneg_left (min_le_right (A / 2)
      ((M * A - (1 - α) * m) / (2 * (M - m)))) (sub_pos.mpr hmM).le
    have hsimp : (M - m) * ((M * A - (1 - α) * m) / (2 * (M - m))) =
        (M * A - (1 - α) * m) / 2 := by field_simp [(sub_pos.mpr hmM).ne']
    linarith
  set c := -A + η
  have hc_pos : 0 < -c := by simp only [c]; linarith
  have hBc_pos : 0 < B - c := by simp only [B, c]; linarith
  set gap := min (M * A - (M - m) * η - (1 - α) * m)
    (min ((1 + α) * m - (M * A - (M - m) * η))
      (min (M * B - (1 - α) * M) ((1 + α) * M - M * B)))
  have hgap : 0 < gap := lt_min (by linarith) (lt_min (by linarith [mul_pos (sub_pos.mpr hmM) hη0])
    (lt_min (by simp only [B]; linarith [mul_lt_mul_of_pos_left hAα hM])
      (by simp only [B]; linarith [mul_pos hα0 hM, mul_pos hM hA0])))
  set ε := min (η * gap / (4 * (M - m))) ((B - c) * gap / (4 * (M - m)))
  have hε0 : 0 < ε := lt_min
    (div_pos (mul_pos hη0 hgap) (mul_pos (by norm_num) (sub_pos.mpr hmM)))
    (div_pos (mul_pos hBc_pos hgap) (mul_pos (by norm_num) (sub_pos.mpr hmM)))
  have hε_η : (M - m) * ε ≤ gap / 4 * η := by
    have hm_le := mul_le_mul_of_nonneg_left (min_le_left (η * gap / (4 * (M - m)))
      ((B - c) * gap / (4 * (M - m)))) (sub_pos.mpr hmM).le
    have hs : (M - m) * (η * gap / (4 * (M - m))) = gap / 4 * η := by
      field_simp [(sub_pos.mpr hmM).ne']
    linarith
  have hε_Bc : (M - m) * ε ≤ gap / 4 * (B - c) := by
    have hm_le := mul_le_mul_of_nonneg_left (min_le_right (η * gap / (4 * (M - m)))
      ((B - c) * gap / (4 * (M - m)))) (sub_pos.mpr hmM).le
    have hs : (M - m) * ((B - c) * gap / (4 * (M - m))) = gap / 4 * (B - c) := by
      field_simp [(sub_pos.mpr hmM).ne']
    linarith
  obtain ⟨hg_smooth, hstrict_conv, hbounds, hg0, hderiv_eq⟩ :=
    hyperbola_model_props hmM hε0 (c := c)
  set g : ℝ → ℝ := fun x ↦
    (M + m) / 2 * x + (M - m) / 2 * (√((x - c) ^ 2 + ε ^ 2) - √(c ^ 2 + ε ^ 2))
  set D : ℝ → ℝ := fun x ↦ (M + m) / 2 + (M - m) / 2 * ((x - c) / √((x - c) ^ 2 + ε ^ 2))
  obtain ⟨hsqA1, hsqA2, _, hratA⟩ := sqrt_sq_add_bounds hη0 hε0
  obtain ⟨hsqC1, hsqC2, _, _⟩ := sqrt_sq_add_bounds hc_pos hε0
  obtain ⟨hsqB1, hsqB2, hratB, _⟩ := sqrt_sq_add_bounds hBc_pos hε0
  have hsqA_eq : √((-A - c) ^ 2 + ε ^ 2) = √(η ^ 2 + ε ^ 2) := by congr 1; simp only [c]; ring
  have hsqC_eq : √(c ^ 2 + ε ^ 2) = √((-c) ^ 2 + ε ^ 2) := by rw [neg_sq]
  have hGA_err : |(-g (-A)) - (M * A - (M - m) * η)| ≤ (M - m) / 2 * ε := by
    have hid : (-g (-A)) - (M * A - (M - m) * η) =
        (M - m) / 2 * ((√((-c) ^ 2 + ε ^ 2) - (-c)) - (√(η ^ 2 + ε ^ 2) - η)) := by
      change -((M + m) / 2 * (-A) + (M - m) / 2 * (√((-A - c) ^ 2 + ε ^ 2) - √(c ^ 2 + ε ^ 2))) -
        (M * A - (M - m) * η) = _
      rw [hsqA_eq, hsqC_eq]; simp only [c]; ring
    rw [hid, abs_mul, abs_of_pos (div_pos (sub_pos.mpr hmM) two_pos)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
  have hGB_err : |g B - M * B| ≤ (M - m) / 2 * ε := by
    have hid : g B - M * B = (M - m) / 2 *
        ((√((B - c) ^ 2 + ε ^ 2) - (B - c)) - (√((-c) ^ 2 + ε ^ 2) - (-c))) := by
      change ((M + m) / 2 * B + (M - m) / 2 * (√((B - c) ^ 2 + ε ^ 2) - √(c ^ 2 + ε ^ 2))) -
        M * B = _
      rw [hsqC_eq]; simp only [c]; ring
    rw [hid, abs_mul, abs_of_pos (div_pos (sub_pos.mpr hmM) two_pos)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
  have hDA_hi : D (-A) ≤ m + gap / 8 := by
    have hd_eq : D (-A) = (M + m) / 2 + (M - m) / 2 * ((-η) / √(η ^ 2 + ε ^ 2)) := by
      change (M + m) / 2 + (M - m) / 2 * ((-A - c) / √((-A - c) ^ 2 + ε ^ 2)) = _
      rw [hsqA_eq]; congr 3; simp only [c]; ring
    have h1 : (M - m) * ε / η ≤ gap / 4 := (div_le_iff₀ hη0).mpr hε_η
    have hstep1 := mul_le_mul_of_nonneg_left hratA (div_pos (sub_pos.mpr hmM) two_pos).le
    rw [hd_eq]; linarith [show (M - m) / 2 * (ε / η) = ((M - m) * ε / η) / 2 by ring]
  have hDB_lo : M - gap / 8 ≤ D B := by
    have hd_eq : D B = (M + m) / 2 + (M - m) / 2 * ((B - c) / √((B - c) ^ 2 + ε ^ 2)) := rfl
    have h1 : (M - m) * ε / (B - c) ≤ gap / 4 := (div_le_iff₀ hBc_pos).mpr hε_Bc
    have hstep1 := mul_le_mul_of_nonneg_left hratB (div_pos (sub_pos.mpr hmM) two_pos).le
    rw [hd_eq]; linarith [show (M - m) / 2 * (ε / (B - c)) = ((M - m) * ε / (B - c)) / 2 by ring]
  have hDA_lo : m ≤ D (-A) := by simpa [hderiv_eq] using (hbounds (-A) trivial).1
  have hDB_hi : D B ≤ M := by simpa [hderiv_eq] using (hbounds B trivial).2
  have hg1 : gap ≤ M * A - (M - m) * η - (1 - α) * m := min_le_left _ _
  have hg2 : gap ≤ (1 + α) * m - (M * A - (M - m) * η) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hg3 : gap ≤ M * B - (1 - α) * M :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hg4 : gap ≤ (1 + α) * M - M * B :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have h8 : 0 ≤ gap / 8 := div_nonneg hgap.le (by norm_num)
  have hgap8_1 : (1 - α) * (gap / 8) ≤ gap / 8 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 1 - α ≤ 1) h8]
  have hgap8_2 : (1 + α) * (gap / 8) ≤ gap / 4 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 1 + α ≤ 2) h8]
  have hA_lo : (1 - α) * D (-A) < -g (-A) := by
    linarith [mul_le_mul_of_nonneg_left hDA_hi (sub_pos.mpr hα1).le, (abs_le.mp hGA_err).1]
  have hA_hi : -g (-A) < (1 + α) * D (-A) := by
    linarith [mul_le_mul_of_nonneg_left hDA_lo (by linarith : 0 ≤ 1 + α), (abs_le.mp hGA_err).2]
  have hB_lo : (1 - α) * D B < g B := by
    linarith [mul_le_mul_of_nonneg_left hDB_hi (sub_pos.mpr hα1).le, (abs_le.mp hGB_err).1]
  have hB_hi : g B < (1 + α) * D B := by
    linarith [mul_le_mul_of_nonneg_left hDB_lo (by linarith : 0 ≤ 1 + α), (abs_le.mp hGB_err).2]
  have hdA : 0 < deriv g (-A) := by rw [hderiv_eq]; exact lt_of_lt_of_le hm hDA_lo
  have hdB : 0 < deriv g B := by rw [hderiv_eq]; exact lt_of_lt_of_le hm (by
    simpa [hderiv_eq] using (hbounds B trivial).1)
  have hgA_pos : 0 < -g (-A) :=
    lt_trans (mul_pos (sub_pos.mpr hα1) (lt_of_lt_of_le hm hDA_lo)) hA_lo
  have hgB_pos : 0 < g B := lt_trans (mul_pos (sub_pos.mpr hα1)
    (by rwa [hderiv_eq] at hdB)) hB_lo
  obtain ⟨hrel0, hrel2, hnot_conv, hnot_res⟩ := inexactNewtonIter_two_cycle_props
    hdA hdB hgA_pos hgB_pos (by rwa [hderiv_eq]) (by rwa [hderiv_eq])
    (by rwa [hderiv_eq]) (by rwa [hderiv_eq])
  exact ⟨g, _, -A, hg_smooth, hstrict_conv, hbounds, hg0, hrel0, hrel2, hnot_conv, hnot_res⟩

end Sharpness

end PaperLib.Optimization.InexactNewton
