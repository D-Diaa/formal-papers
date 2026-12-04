module

public import PaperLib.Probability.OptimalStopping.FreeBoundary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth-Fit Boundary Identities and Convex Stopping Payoffs

Building on `PaperLib.Probability.OptimalStopping.FreeBoundary`, this module establishes
value-matching, spatial and temporal smooth-fit derivative identities, continuation-side second
spatial derivative limits, and the generic second-derivative discontinuity along a parabolic free
boundary `x = b(t)`, together with convexity, Lipschitz continuity, one-sided kink derivatives, and
distributional integration by parts for the American put stopping payoff:

1. **Smooth-fit boundary identities and second-derivative jump**:
   value matching `ProbabilityTheory.value_eq_payoff_at_boundary`, spatial smooth fit
   `ProbabilityTheory.value_spaceDeriv_eq_payoff_spaceDeriv_at_boundary`, the Fréchet chain rule
   along `s ↦ (s, b s)` (`ProbabilityTheory.hasDerivAt_comp_boundary`), temporal smooth fit
   `ProbabilityTheory.value_timeDeriv_eq_payoff_timeDeriv_at_boundary`, continuation-side second
   spatial derivative limits and right-hand derivatives
   (`ProbabilityTheory.tendsto_spaceSecondDeriv_at_boundary`,
   `ProbabilityTheory.value_spaceSecondDeriv_at_boundary`,
   `ProbabilityTheory.derivWithin_spaceDeriv_at_boundary`,
   `ProbabilityTheory.upperSpaceDeriv_spaceDeriv_at_boundary`), and failure of `C^2` spatial fit at
   boundaries where `parabolicOperator mu a G t (b t) ≠ 0`
   (`ProbabilityTheory.not_differentiableAt_spaceDeriv_at_boundary`).
2. **Convex American put payoff and distributional integration by parts**:
   `ProbabilityTheory.americanPutPayoff` (`max (K - x) 0`) and its weak first derivative
   `ProbabilityTheory.americanPutWeakDeriv` (`-1_{(-∞, K)}`), with nonnegativity, antitonicity,
   global convexity (`ProbabilityTheory.convexOn_americanPutPayoff`), `1`-Lipschitz continuity
   (`ProbabilityTheory.lipschitzWith_americanPutPayoff`), classical derivatives away from `x = K`,
   strict kink non-differentiability at `x = K`
   (`ProbabilityTheory.not_differentiableAt_americanPutPayoff_self`), and distributional integration
   by parts across `a ≤ K ≤ B` (`ProbabilityTheory.integral_americanPutWeakDeriv_mul`,
   `ProbabilityTheory.integral_americanPutPayoff_mul_deriv`).

## Main declarations

* `ProbabilityTheory.value_eq_payoff_at_boundary`,
  `ProbabilityTheory.value_spaceDeriv_eq_payoff_spaceDeriv_at_boundary`,
  `ProbabilityTheory.value_timeDeriv_eq_payoff_timeDeriv_at_boundary`: value matching and spatial
  and temporal smooth-fit identities along a free boundary `x = b(t)`.
* `ProbabilityTheory.hasDerivAt_comp_boundary`,
  `ProbabilityTheory.tendsto_spaceSecondDeriv_at_boundary`,
  `ProbabilityTheory.value_spaceSecondDeriv_at_boundary`,
  `ProbabilityTheory.derivWithin_spaceDeriv_at_boundary`,
  `ProbabilityTheory.upperSpaceDeriv_spaceDeriv_at_boundary`,
  `ProbabilityTheory.hasDerivWithinAt_spaceDeriv_Iio_at_boundary`,
  `ProbabilityTheory.derivWithin_spaceDeriv_Iio_at_boundary`,
  `ProbabilityTheory.lowerSpaceDeriv_spaceDeriv_at_boundary`,
  `ProbabilityTheory.derivWithin_Ioi_sub_derivWithin_Iio_spaceDeriv_at_boundary`,
  `ProbabilityTheory.upperSpaceDeriv_sub_lowerSpaceDeriv_spaceDeriv_at_boundary`,
  `ProbabilityTheory.not_differentiableAt_spaceDeriv_at_boundary`: boundary curve chain rule,
  continuation-side second spatial derivative limit and right-hand derivative, and failure of `C^2`
  spatial fit when `parabolicOperator mu a G t (b t) ≠ 0`.
* `ProbabilityTheory.americanPutPayoff`, `ProbabilityTheory.americanPutWeakDeriv`,
  `ProbabilityTheory.convexOn_americanPutPayoff`,
  `ProbabilityTheory.lipschitzWith_americanPutPayoff`,
  `ProbabilityTheory.hasDerivAt_americanPutPayoff_of_ne`,
  `ProbabilityTheory.not_differentiableAt_americanPutPayoff_self`,
  `ProbabilityTheory.integral_americanPutWeakDeriv_mul`,
  `ProbabilityTheory.integral_americanPutPayoff_mul_deriv`: convex American put payoff, weak
  derivative, kink calculus, and distributional integration by parts across the strike kink.
-/

@[expose] public section

namespace ProbabilityTheory

section SmoothFitBoundaryCalculus

open Filter Set

/-- Value matching at the free boundary: if $u(t, x) = V(t, x) - G(t, x) = 0$ for all $x \le b(t)$,
then $V(t, b(t)) = G(t, b(t))$. -/
theorem value_eq_payoff_at_boundary {V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_stop : ∀ x ≤ b t, excessOverPayoff V G (t, x) = 0) : V (t, b t) = G (t, b t) := by
  have h0 := h_stop (b t) le_rfl
  rw [excessOverPayoff_apply] at h0
  exact sub_eq_zero.mp h0

/-- If $y \mapsto u(t, y)$ vanishes on $(-\infty, b(t)]$ and is differentiable at $b(t)$, then its
partial spatial derivative $\partial_x u(t, b(t))$ vanishes. -/
theorem spaceDeriv_eq_zero_of_eq_zero_on_Iic {u : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_stop : ∀ x ≤ b t, u (t, x) = 0)
    (h_diff : DifferentiableAt ℝ (fun y ↦ u (t, y)) (b t)) : spaceDeriv u t (b t) = 0 := by
  rw [← lowerSpaceDeriv_eq_spaceDeriv h_diff, lowerSpaceDeriv_apply]
  have h_eqOn : EqOn (fun y ↦ u (t, y)) (fun _ ↦ (0 : ℝ)) (Iio (b t)) :=
    fun y hy ↦ h_stop y (le_of_lt hy)
  rw [derivWithin_congr h_eqOn (h_stop (b t) le_rfl)]
  simp

/-- Spatial smooth fit at $b(t)$: if $V - G$ vanishes on $\{x \le b(t)\}$ and both
$y \mapsto V(t, y)$ and $y \mapsto G(t, y)$ are differentiable at $b(t)$, then
$\partial_x V(t, b(t)) = \partial_x G(t, b(t))$. -/
theorem value_spaceDeriv_eq_payoff_spaceDeriv_at_boundary {V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_stop : ∀ x ≤ b t, excessOverPayoff V G (t, x) = 0)
    (hV : DifferentiableAt ℝ (fun y ↦ V (t, y)) (b t))
    (hG : DifferentiableAt ℝ (fun y ↦ G (t, y)) (b t)) :
    spaceDeriv V t (b t) = spaceDeriv G t (b t) := by
  have hu : DifferentiableAt ℝ (fun y ↦ excessOverPayoff V G (t, y)) (b t) := by
    simpa only [excessOverPayoff_apply] using hV.fun_sub hG
  have h0 := spaceDeriv_eq_zero_of_eq_zero_on_Iic h_stop hu
  rw [spaceDeriv_excessOverPayoff hV hG] at h0
  exact sub_eq_zero.mp h0

/-- Chain rule along a space-time boundary curve: if $F : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ is Fréchet differentiable at $(t, b(t))$ and $b$ has derivative $b'$ at $t$, then
$s \mapsto F(s, b(s))$ has derivative $\partial_t F(t, b(t)) + \partial_x F(t, b(t))\,b'$ at $t$. -/
theorem hasDerivAt_comp_boundary {F : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t b' : ℝ}
    (hF : DifferentiableAt ℝ F (t, b t)) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ F (s, b s))
      (timeDeriv F t (b t) + spaceDeriv F t (b t) * b') t := by
  let L := fderiv ℝ F (t, b t)
  have hFL : HasFDerivAt F L (t, b t) := hF.hasFDerivAt
  have ht : HasDerivAt (fun s ↦ F (s, b t)) (L (1, 0)) t :=
    hFL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (b t)))
  have hx : HasDerivAt (fun y ↦ F (t, y)) (L (0, 1)) (b t) :=
    hFL.comp_hasDerivAt (b t) ((hasDerivAt_const (b t) t).prodMk (hasDerivAt_id (b t)))
  have hc : HasDerivAt (fun s ↦ F (s, b s)) (L (1, b')) t :=
    hFL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hb)
  have hdecomp : ((1 : ℝ), b') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + b' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hL : L (1, b') = timeDeriv F t (b t) + spaceDeriv F t (b t) * b' := by
    rw [timeDeriv_apply, ht.deriv, spaceDeriv_apply, hx.deriv, hdecomp, map_add, map_smul,
      map_smul]
    simp [mul_comm]
  exact hL ▸ hc

/-- Temporal smooth fit along $b$: if $V - G$ vanishes on $\{(s, x) \mid x \le b(s)\}$, $V$ and $G$
are Fréchet differentiable at $(t, b(t))$, and $b$ is differentiable at $t$, then
$\partial_t V(t, b(t)) = \partial_t G(t, b(t))$. -/
theorem value_timeDeriv_eq_payoff_timeDeriv_at_boundary {V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_stop : ∀ s x, x ≤ b s → excessOverPayoff V G (s, x) = 0)
    (hV : DifferentiableAt ℝ V (t, b t)) (hG : DifferentiableAt ℝ G (t, b t))
    (hb : DifferentiableAt ℝ b t) :
    timeDeriv V t (b t) = timeDeriv G t (b t) := by
  have hu : DifferentiableAt ℝ (excessOverPayoff V G) (t, b t) :=
    differentiableAt_excessOverPayoff hV hG
  have h_chain := hasDerivAt_comp_boundary hu hb.hasDerivAt
  have h_const : (fun s ↦ excessOverPayoff V G (s, b s)) = fun _ ↦ 0 :=
    funext fun s ↦ h_stop s (b s) le_rfl
  have h_eq := h_chain.unique (h_const ▸ hasDerivAt_const t (0 : ℝ))
  have hVx : DifferentiableAt ℝ (fun y ↦ V (t, y)) (b t) :=
    hV.comp (b t) ((differentiableAt_const t).prodMk differentiableAt_id)
  have hGx : DifferentiableAt ℝ (fun y ↦ G (t, y)) (b t) :=
    hG.comp (b t) ((differentiableAt_const t).prodMk differentiableAt_id)
  have hux : DifferentiableAt ℝ (fun y ↦ excessOverPayoff V G (t, y)) (b t) := by
    simpa only [excessOverPayoff_apply] using hVx.fun_sub hGx
  have hVt : DifferentiableAt ℝ (fun s ↦ V (s, b t)) t :=
    hV.comp t (differentiableAt_id.prodMk (differentiableAt_const (b t)))
  have hGt : DifferentiableAt ℝ (fun s ↦ G (s, b t)) t :=
    hG.comp t (differentiableAt_id.prodMk (differentiableAt_const (b t)))
  rw [spaceDeriv_eq_zero_of_eq_zero_on_Iic (h_stop t) hux, zero_mul, add_zero,
    timeDeriv_excessOverPayoff hVt hGt] at h_eq
  exact sub_eq_zero.mp h_eq

/-- Continuation-side second spatial derivative limit as $x \downarrow b(t)$ for a solution of the
value free-boundary PDE when $a(t, b(t)) \ne 0$, $V$ and $G$ are Fréchet differentiable at
$(t, b(t))$, $b$ is differentiable at $t$, and $\partial_t V(t, \cdot)$, $\partial_x V(t, \cdot)$,
$\mu(t, \cdot)$, and $a(t, \cdot)$ are right-continuous at $b(t)$. -/
theorem tendsto_spaceSecondDeriv_at_boundary {mu a V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_sol : SolvesValueFreeBoundaryPDE mu a V G b) (h_a : a (t, b t) ≠ 0)
    (hV : DifferentiableAt ℝ V (t, b t)) (hG : DifferentiableAt ℝ G (t, b t))
    (hb : DifferentiableAt ℝ b t)
    (hVt_cont : ContinuousWithinAt (fun x ↦ timeDeriv V t x) (Ioi (b t)) (b t))
    (hVx_cont : ContinuousWithinAt (fun x ↦ spaceDeriv V t x) (Ioi (b t)) (b t))
    (hmu_cont : ContinuousWithinAt (fun x ↦ mu (t, x)) (Ioi (b t)) (b t))
    (ha_cont : ContinuousWithinAt (fun x ↦ a (t, x)) (Ioi (b t)) (b t)) :
    Tendsto (fun x ↦ spaceSecondDeriv V t x) (nhdsWithin (b t) (Ioi (b t)))
      (nhds (-(timeDeriv G t (b t) + mu (t, b t) * spaceDeriv G t (b t)) / a (t, b t))) := by
  rcases (solvesValueFreeBoundaryPDE_iff mu a V G b).mp h_sol with ⟨-, -, -, hpde, hstop_val⟩
  have h_stop : ∀ s x, x ≤ b s → excessOverPayoff V G (s, x) = 0 := fun s x hx ↦ by
    rw [excessOverPayoff_apply]
    exact sub_eq_zero.mpr (hstop_val s x hx)
  have hVx : DifferentiableAt ℝ (fun y ↦ V (t, y)) (b t) :=
    hV.comp (b t) ((differentiableAt_const t).prodMk differentiableAt_id)
  have hGx : DifferentiableAt ℝ (fun y ↦ G (t, y)) (b t) :=
    hG.comp (b t) ((differentiableAt_const t).prodMk differentiableAt_id)
  have ht_eq := value_timeDeriv_eq_payoff_timeDeriv_at_boundary h_stop hV hG hb
  have hx_eq := value_spaceDeriv_eq_payoff_spaceDeriv_at_boundary (h_stop t) hVx hGx
  have ha_ev : ∀ᶠ x in nhdsWithin (b t) (Ioi (b t)), a (t, x) ≠ 0 :=
    ha_cont.tendsto.eventually_ne h_a
  have hpde_ev : (fun x ↦ spaceSecondDeriv V t x) =ᶠ[nhdsWithin (b t) (Ioi (b t))]
      fun x ↦ -(timeDeriv V t x + mu (t, x) * spaceDeriv V t x) / a (t, x) := by
    filter_upwards [self_mem_nhdsWithin, ha_ev] with x hx hax
    have h0 := hpde t x hx
    rw [parabolicOperator_apply, oneDimDiffusionGenerator_apply] at h0
    exact eq_div_of_mul_eq hax (by linarith)
  have h_tend : Tendsto
      (fun x ↦ -(timeDeriv V t x + mu (t, x) * spaceDeriv V t x) / a (t, x))
      (nhdsWithin (b t) (Ioi (b t)))
      (nhds (-(timeDeriv V t (b t) + mu (t, b t) * spaceDeriv V t (b t)) / a (t, b t))) :=
    ((hVt_cont.tendsto.add (hmu_cont.tendsto.mul hVx_cont.tendsto)).neg).div ha_cont.tendsto h_a
  rw [ht_eq, hx_eq] at h_tend
  exact h_tend.congr' hpde_ev.symm

/-- Right-hand differentiability of $y \mapsto \partial_x V(t, y)$ within $(b(t), \infty)$ at the
free boundary $x = b(t)$ for a solution of the value free-boundary PDE when $a(t, b(t)) \ne 0$. -/
theorem value_spaceSecondDeriv_at_boundary {mu a V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_sol : SolvesValueFreeBoundaryPDE mu a V G b) (h_a : a (t, b t) ≠ 0)
    (hV : DifferentiableAt ℝ V (t, b t)) (hG : DifferentiableAt ℝ G (t, b t))
    (hb : DifferentiableAt ℝ b t)
    (hVt_cont : ContinuousWithinAt (fun x ↦ timeDeriv V t x) (Ioi (b t)) (b t))
    (hVx_cont : ContinuousWithinAt (fun x ↦ spaceDeriv V t x) (Ioi (b t)) (b t))
    (hmu_cont : ContinuousWithinAt (fun x ↦ mu (t, x)) (Ioi (b t)) (b t))
    (ha_cont : ContinuousWithinAt (fun x ↦ a (t, x)) (Ioi (b t)) (b t)) :
    HasDerivWithinAt (spaceDeriv V t)
      (-(timeDeriv G t (b t) + mu (t, b t) * spaceDeriv G t (b t)) / a (t, b t))
      (Ioi (b t)) (b t) := by
  have h_lim := tendsto_spaceSecondDeriv_at_boundary h_sol h_a hV hG hb hVt_cont hVx_cont
    hmu_cont ha_cont
  rcases (solvesValueFreeBoundaryPDE_iff mu a V G b).mp h_sol with ⟨-, _, hVx2, -, -⟩
  have h_diff : DifferentiableOn ℝ (fun y ↦ spaceDeriv V t y) (Ioi (b t)) :=
    fun y hy ↦ (hVx2 t y hy).differentiableWithinAt
  have h_lim' : Tendsto (deriv (spaceDeriv V t)) (nhdsWithin (b t) (Ioi (b t)))
      (nhds (-(timeDeriv G t (b t) + mu (t, b t) * spaceDeriv G t (b t)) / a (t, b t))) := by
    simpa only [spaceSecondDeriv_apply] using h_lim
  exact (hasDerivWithinAt_Ici_of_tendsto_deriv h_diff hVx_cont self_mem_nhdsWithin h_lim').mono
    Ioi_subset_Ici_self

/-- Formula for the right-hand derivative of $y \mapsto \partial_x V(t, y)$ within $(b(t), \infty)$
at $x = b(t)$ for a solution of the value free-boundary PDE when $a(t, b(t)) \ne 0$. -/
theorem derivWithin_spaceDeriv_at_boundary {mu a V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_sol : SolvesValueFreeBoundaryPDE mu a V G b) (h_a : a (t, b t) ≠ 0)
    (hV : DifferentiableAt ℝ V (t, b t)) (hG : DifferentiableAt ℝ G (t, b t))
    (hb : DifferentiableAt ℝ b t)
    (hVt_cont : ContinuousWithinAt (fun x ↦ timeDeriv V t x) (Ioi (b t)) (b t))
    (hVx_cont : ContinuousWithinAt (fun x ↦ spaceDeriv V t x) (Ioi (b t)) (b t))
    (hmu_cont : ContinuousWithinAt (fun x ↦ mu (t, x)) (Ioi (b t)) (b t))
    (ha_cont : ContinuousWithinAt (fun x ↦ a (t, x)) (Ioi (b t)) (b t)) :
    derivWithin (spaceDeriv V t) (Ioi (b t)) (b t) =
      -(timeDeriv G t (b t) + mu (t, b t) * spaceDeriv G t (b t)) / a (t, b t) :=
  (value_spaceSecondDeriv_at_boundary h_sol h_a hV hG hb hVt_cont hVx_cont hmu_cont
    ha_cont).derivWithin (uniqueDiffWithinAt_Ioi (b t))

/-- `upperSpaceDeriv` formulation of the continuation-side second spatial derivative of $V$ at the
free boundary $x = b(t)$ when $a(t, b(t)) \ne 0$. -/
theorem upperSpaceDeriv_spaceDeriv_at_boundary {mu a V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_sol : SolvesValueFreeBoundaryPDE mu a V G b) (h_a : a (t, b t) ≠ 0)
    (hV : DifferentiableAt ℝ V (t, b t)) (hG : DifferentiableAt ℝ G (t, b t))
    (hb : DifferentiableAt ℝ b t)
    (hVt_cont : ContinuousWithinAt (fun x ↦ timeDeriv V t x) (Ioi (b t)) (b t))
    (hVx_cont : ContinuousWithinAt (fun x ↦ spaceDeriv V t x) (Ioi (b t)) (b t))
    (hmu_cont : ContinuousWithinAt (fun x ↦ mu (t, x)) (Ioi (b t)) (b t))
    (ha_cont : ContinuousWithinAt (fun x ↦ a (t, x)) (Ioi (b t)) (b t)) :
    upperSpaceDeriv (Function.uncurry (spaceDeriv V)) t (b t) =
      -(timeDeriv G t (b t) + mu (t, b t) * spaceDeriv G t (b t)) / a (t, b t) := by
  rw [upperSpaceDeriv_apply]
  exact derivWithin_spaceDeriv_at_boundary h_sol h_a hV hG hb hVt_cont hVx_cont hmu_cont ha_cont

/-- Stopping-side left-hand differentiability of $y \mapsto \partial_x V(t, y)$ within
$(-\infty, b(t))$ at the free boundary $x = b(t)$: if $V - G$ vanishes on $\{x \le b(t)\}$,
$y \mapsto V(t, y)$ and $y \mapsto G(t, y)$ are differentiable at $b(t)$, and
$y \mapsto \partial_x G(t, y)$ is differentiable at $b(t)$, then $y \mapsto \partial_x V(t, y)$
has derivative $\partial_{xx} G(t, b(t))$ within $(-\infty, b(t))$ at $b(t)$. -/
theorem hasDerivWithinAt_spaceDeriv_Iio_at_boundary {V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_stop : ∀ x ≤ b t, excessOverPayoff V G (t, x) = 0)
    (hVx : DifferentiableAt ℝ (fun y ↦ V (t, y)) (b t))
    (hGx : DifferentiableAt ℝ (fun y ↦ G (t, y)) (b t))
    (hGx2 : DifferentiableAt ℝ (spaceDeriv G t) (b t)) :
    HasDerivWithinAt (spaceDeriv V t) (spaceSecondDeriv G t (b t)) (Iio (b t)) (b t) := by
  have h_eq_bt : spaceDeriv V t (b t) = spaceDeriv G t (b t) :=
    value_spaceDeriv_eq_payoff_spaceDeriv_at_boundary h_stop hVx hGx
  have h_eqOn : EqOn (spaceDeriv V t) (spaceDeriv G t) (Iio (b t)) := by
    intro x hx
    have h_ev : (fun y ↦ V (t, y)) =ᶠ[nhds x] fun y ↦ G (t, y) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      exact sub_eq_zero.mp (by rw [← excessOverPayoff_apply]; exact h_stop y hy.le)
    rw [spaceDeriv_apply, spaceDeriv_apply, h_ev.deriv_eq]
  have hdG : HasDerivWithinAt (spaceDeriv G t) (spaceSecondDeriv G t (b t)) (Iio (b t)) (b t) := by
    rw [spaceSecondDeriv_apply]
    exact hGx2.hasDerivAt.hasDerivWithinAt
  exact hdG.congr h_eqOn h_eq_bt

/-- Formula for the stopping-side left-hand derivative of $y \mapsto \partial_x V(t, y)$ within
$(-\infty, b(t))$ at $x = b(t)$. -/
theorem derivWithin_spaceDeriv_Iio_at_boundary {V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_stop : ∀ x ≤ b t, excessOverPayoff V G (t, x) = 0)
    (hVx : DifferentiableAt ℝ (fun y ↦ V (t, y)) (b t))
    (hGx : DifferentiableAt ℝ (fun y ↦ G (t, y)) (b t))
    (hGx2 : DifferentiableAt ℝ (spaceDeriv G t) (b t)) :
    derivWithin (spaceDeriv V t) (Iio (b t)) (b t) = spaceSecondDeriv G t (b t) :=
  (hasDerivWithinAt_spaceDeriv_Iio_at_boundary h_stop hVx hGx hGx2).derivWithin
    (uniqueDiffWithinAt_Iio (b t))

/-- `lowerSpaceDeriv` formulation of the stopping-side left-hand second spatial derivative of $V$
at the free boundary $x = b(t)$: if $V - G$ vanishes on $\{x \le b(t)\}$, $y \mapsto V(t, y)$ and
$y \mapsto G(t, y)$ are differentiable at $b(t)$, and $y \mapsto \partial_x G(t, y)$ is
differentiable at $b(t)$, then $\partial_x^-(\partial_x V)(t, b(t)) = \partial_{xx} G(t, b(t))$. -/
theorem lowerSpaceDeriv_spaceDeriv_at_boundary {V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_stop : ∀ x ≤ b t, excessOverPayoff V G (t, x) = 0)
    (hVx : DifferentiableAt ℝ (fun y ↦ V (t, y)) (b t))
    (hGx : DifferentiableAt ℝ (fun y ↦ G (t, y)) (b t))
    (hGx2 : DifferentiableAt ℝ (spaceDeriv G t) (b t)) :
    lowerSpaceDeriv (Function.uncurry (spaceDeriv V)) t (b t) = spaceSecondDeriv G t (b t) := by
  rw [lowerSpaceDeriv_apply]
  exact derivWithin_spaceDeriv_Iio_at_boundary h_stop hVx hGx hGx2

/-- Exact second-derivative jump across the free boundary $x = b(t)$: the difference between the
continuation-side right-hand derivative and the stopping-side left-hand derivative of
$y \mapsto \partial_x V(t, y)$ at $b(t)$ equals
$-(\mathcal{P}_{\mu, a} G)(t, b(t)) / a(t, b(t))$. -/
theorem derivWithin_Ioi_sub_derivWithin_Iio_spaceDeriv_at_boundary
    {mu a V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_sol : SolvesValueFreeBoundaryPDE mu a V G b) (h_a : a (t, b t) ≠ 0)
    (hV : DifferentiableAt ℝ V (t, b t)) (hG : DifferentiableAt ℝ G (t, b t))
    (hb : DifferentiableAt ℝ b t)
    (hVt_cont : ContinuousWithinAt (fun x ↦ timeDeriv V t x) (Ioi (b t)) (b t))
    (hVx_cont : ContinuousWithinAt (fun x ↦ spaceDeriv V t x) (Ioi (b t)) (b t))
    (hmu_cont : ContinuousWithinAt (fun x ↦ mu (t, x)) (Ioi (b t)) (b t))
    (ha_cont : ContinuousWithinAt (fun x ↦ a (t, x)) (Ioi (b t)) (b t))
    (hGx2 : DifferentiableAt ℝ (spaceDeriv G t) (b t)) :
    derivWithin (spaceDeriv V t) (Ioi (b t)) (b t) -
        derivWithin (spaceDeriv V t) (Iio (b t)) (b t) =
      -parabolicOperator mu a G t (b t) / a (t, b t) := by
  rcases (solvesValueFreeBoundaryPDE_iff mu a V G b).mp h_sol with ⟨-, -, -, -, hstop_val⟩
  have h_stop : ∀ x ≤ b t, excessOverPayoff V G (t, x) = 0 := fun x hx ↦ by
    rw [excessOverPayoff_apply]
    exact sub_eq_zero.mpr (hstop_val t x hx)
  have hVx_bt : DifferentiableAt ℝ (fun y ↦ V (t, y)) (b t) :=
    hV.comp (b t) ((differentiableAt_const t).prodMk differentiableAt_id)
  have hGx_bt : DifferentiableAt ℝ (fun y ↦ G (t, y)) (b t) :=
    hG.comp (b t) ((differentiableAt_const t).prodMk differentiableAt_id)
  rw [derivWithin_spaceDeriv_at_boundary h_sol h_a hV hG hb hVt_cont hVx_cont hmu_cont ha_cont,
    derivWithin_spaceDeriv_Iio_at_boundary h_stop hVx_bt hGx_bt hGx2, parabolicOperator_apply,
    oneDimDiffusionGenerator_apply]
  field_simp [h_a]
  ring

/-- Directional spatial derivative formulation of the second-derivative jump across the free
boundary $x = b(t)$: if $V$ solves the value free-boundary PDE with $a(t, b(t)) \ne 0$, $V$ and $G$
are Fréchet differentiable at $(t, b(t))$, $b$ is differentiable at $t$, $\partial_t V(t, \cdot)$,
$\partial_x V(t, \cdot)$, $\mu(t, \cdot)$, and $a(t, \cdot)$ are right-continuous at $b(t)$, and
$y \mapsto \partial_x G(t, y)$ is differentiable at $b(t)$, then
$\partial_x^+(\partial_x V)(t, b(t)) - \partial_x^-(\partial_x V)(t, b(t)) =
-(\mathcal{P}_{\mu, a} G)(t, b(t)) / a(t, b(t))$. -/
theorem upperSpaceDeriv_sub_lowerSpaceDeriv_spaceDeriv_at_boundary
    {mu a V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_sol : SolvesValueFreeBoundaryPDE mu a V G b) (h_a : a (t, b t) ≠ 0)
    (hV : DifferentiableAt ℝ V (t, b t)) (hG : DifferentiableAt ℝ G (t, b t))
    (hb : DifferentiableAt ℝ b t)
    (hVt_cont : ContinuousWithinAt (fun x ↦ timeDeriv V t x) (Ioi (b t)) (b t))
    (hVx_cont : ContinuousWithinAt (fun x ↦ spaceDeriv V t x) (Ioi (b t)) (b t))
    (hmu_cont : ContinuousWithinAt (fun x ↦ mu (t, x)) (Ioi (b t)) (b t))
    (ha_cont : ContinuousWithinAt (fun x ↦ a (t, x)) (Ioi (b t)) (b t))
    (hGx2 : DifferentiableAt ℝ (spaceDeriv G t) (b t)) :
    upperSpaceDeriv (Function.uncurry (spaceDeriv V)) t (b t) -
        lowerSpaceDeriv (Function.uncurry (spaceDeriv V)) t (b t) =
      -parabolicOperator mu a G t (b t) / a (t, b t) := by
  rw [upperSpaceDeriv_apply, lowerSpaceDeriv_apply]
  exact derivWithin_Ioi_sub_derivWithin_Iio_spaceDeriv_at_boundary h_sol h_a hV hG hb hVt_cont
    hVx_cont hmu_cont ha_cont hGx2

/-- Failure of $C^2$ spatial fit at the free boundary: if $V$ solves the value free-boundary PDE
with $a(t, b(t)) \ne 0$, $V$ and $G$ satisfy the smooth-fit and continuation right-continuity
hypotheses at $(t, b(t))$, $y \mapsto \partial_x G(t, y)$ is differentiable at $b(t)$, and
$(\mathcal{P}_{\mu, a} G)(t, b(t)) \ne 0$, then $y \mapsto \partial_x V(t, y)$ is not
differentiable at $b(t)$. -/
theorem not_differentiableAt_spaceDeriv_at_boundary {mu a V G : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (h_sol : SolvesValueFreeBoundaryPDE mu a V G b) (h_a : a (t, b t) ≠ 0)
    (hV : DifferentiableAt ℝ V (t, b t)) (hG : DifferentiableAt ℝ G (t, b t))
    (hb : DifferentiableAt ℝ b t)
    (hVt_cont : ContinuousWithinAt (fun x ↦ timeDeriv V t x) (Ioi (b t)) (b t))
    (hVx_cont : ContinuousWithinAt (fun x ↦ spaceDeriv V t x) (Ioi (b t)) (b t))
    (hmu_cont : ContinuousWithinAt (fun x ↦ mu (t, x)) (Ioi (b t)) (b t))
    (ha_cont : ContinuousWithinAt (fun x ↦ a (t, x)) (Ioi (b t)) (b t))
    (hGx2 : DifferentiableAt ℝ (spaceDeriv G t) (b t))
    (hG_par : parabolicOperator mu a G t (b t) ≠ 0) :
    ¬ DifferentiableAt ℝ (spaceDeriv V t) (b t) := by
  intro hd
  have hjump := derivWithin_Ioi_sub_derivWithin_Iio_spaceDeriv_at_boundary
    h_sol h_a hV hG hb hVt_cont hVx_cont hmu_cont ha_cont hGx2
  rw [hd.derivWithin (uniqueDiffWithinAt_Ioi (b t)),
    hd.derivWithin (uniqueDiffWithinAt_Iio (b t)), sub_self] at hjump
  exact div_ne_zero (neg_ne_zero.mpr hG_par) h_a hjump.symm

end SmoothFitBoundaryCalculus

section AmericanPutPayoff

open Filter MeasureTheory Set
open scoped NNReal

/-- The convex American put stopping payoff $G_K(x) = \max(K - x, 0)$ at strike
$K \in \mathbb{R}$. -/
def americanPutPayoff (K x : ℝ) : ℝ := max (K - x) 0

/-- Function-level definition of `americanPutPayoff`. -/
lemma americanPutPayoff_def (K : ℝ) : americanPutPayoff K = fun x ↦ max (K - x) 0 := rfl

/-- Pointwise evaluation of `americanPutPayoff`. -/
@[simp, grind =]
theorem americanPutPayoff_apply (K x : ℝ) : americanPutPayoff K x = max (K - x) 0 := rfl

/-- The American put payoff $G_K(x) = \max(K - x, 0)$ is everywhere nonnegative. -/
theorem americanPutPayoff_nonneg (K x : ℝ) : 0 ≤ americanPutPayoff K x :=
  le_max_right (K - x) 0

/-- The American put payoff $x \mapsto \max(K - x, 0)$ is antitone in the underlying state $x$. -/
theorem antitone_americanPutPayoff (K : ℝ) : Antitone (americanPutPayoff K) :=
  fun _ _ hxy ↦ max_le_max_right 0 (sub_le_sub_left hxy K)

/-- The American put payoff $x \mapsto \max(K - x, 0)$ is convex on $\mathbb{R}$. -/
theorem convexOn_americanPutPayoff (K : ℝ) : ConvexOn ℝ univ (americanPutPayoff K) :=
  ((convexOn_const K convex_univ).sub (concaveOn_id convex_univ)).sup
    (convexOn_const 0 convex_univ)

/-- The American put payoff $x \mapsto \max(K - x, 0)$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_americanPutPayoff (K : ℝ) : LipschitzWith 1 (americanPutPayoff K) := by
  have hlin : LipschitzWith 1 (fun x : ℝ ↦ K - x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
  exact hlin.max_const 0

/-- The weak first derivative $g_K(x) = -\mathbf{1}_{(-\infty, K)}(x)$ of the American put payoff at
strike $K \in \mathbb{R}$. -/
noncomputable def americanPutWeakDeriv (K x : ℝ) : ℝ := if x < K then -1 else 0

/-- Function-level definition of `americanPutWeakDeriv`. -/
lemma americanPutWeakDeriv_def (K : ℝ) :
    americanPutWeakDeriv K = fun x ↦ if x < K then -1 else 0 := rfl

/-- Pointwise evaluation of `americanPutWeakDeriv`. -/
@[simp, grind =]
theorem americanPutWeakDeriv_apply (K x : ℝ) :
    americanPutWeakDeriv K x = if x < K then -1 else 0 := rfl

/-- For every $x \ne K$, the American put payoff $G_K(y) = \max(K - y, 0)$ has classical derivative
$g_K(x) = -\mathbf{1}_{(-\infty, K)}(x)$ at $x$. -/
theorem hasDerivAt_americanPutPayoff_of_ne (K : ℝ) {x : ℝ} (hx : x ≠ K) :
    HasDerivAt (americanPutPayoff K) (americanPutWeakDeriv K x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have h_ev : americanPutPayoff K =ᶠ[nhds x] fun y ↦ K - y := by
      filter_upwards [eventually_lt_nhds hlt] with y hy using max_eq_left (by linarith)
    have hd : HasDerivAt (fun y ↦ K - y) (-1) x :=
      ((hasDerivAt_const x K).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    simp only [americanPutWeakDeriv_apply, hlt, ↓reduceIte]
    exact hd.congr_of_eventuallyEq h_ev
  · have h_ev : americanPutPayoff K =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy using max_eq_right (by linarith)
    simp only [americanPutWeakDeriv_apply, not_lt.mpr hgt.le, ↓reduceIte]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev

/-- Away from the strike kink $x = K$, the classical derivative of $G_K$ equals $g_K(x)$. -/
theorem deriv_americanPutPayoff_eq_weakDeriv_of_ne (K : ℝ) {x : ℝ} (hx : x ≠ K) :
    deriv (americanPutPayoff K) x = americanPutWeakDeriv K x :=
  (hasDerivAt_americanPutPayoff_of_ne K hx).deriv

/-- Left-hand derivative of the American put payoff at the strike kink $x = K$:
$G_K$ has derivative $-1$ within $(-\infty, K)$ at $K$. -/
theorem hasDerivWithinAt_americanPutPayoff_Iio (K : ℝ) :
    HasDerivWithinAt (americanPutPayoff K) (-1) (Iio K) K := by
  have hd : HasDerivWithinAt (fun y : ℝ ↦ K - y) (-1) (Iio K) K :=
    (((hasDerivAt_const K K).fun_sub (hasDerivAt_id K)).congr_deriv (by ring)).hasDerivWithinAt
  exact hd.congr (fun y hy ↦ max_eq_left (sub_nonneg.mpr hy.le)) (by simp)

/-- Right-hand derivative of the American put payoff at the strike kink $x = K$:
$G_K$ has derivative $0$ within $(K, \infty)$ at $K$. -/
theorem hasDerivWithinAt_americanPutPayoff_Ioi (K : ℝ) :
    HasDerivWithinAt (americanPutPayoff K) 0 (Ioi K) K :=
  (hasDerivWithinAt_const K (Ioi K) (0 : ℝ)).congr
    (fun y hy ↦ max_eq_right (sub_nonpos.mpr hy.le)) (by simp)

/-- The American put payoff $G_K(x) = \max(K - x, 0)$ is not classically differentiable at its
strike kink $x = K$. -/
theorem not_differentiableAt_americanPutPayoff_self (K : ℝ) :
    ¬ DifferentiableAt ℝ (americanPutPayoff K) K := by
  intro hd
  have h_left : deriv (americanPutPayoff K) K = -1 := by
    rw [← hd.derivWithin (uniqueDiffWithinAt_Iio K),
      (hasDerivWithinAt_americanPutPayoff_Iio K).derivWithin (uniqueDiffWithinAt_Iio K)]
  have h_right : deriv (americanPutPayoff K) K = 0 := by
    rw [← hd.derivWithin (uniqueDiffWithinAt_Ioi K),
      (hasDerivWithinAt_americanPutPayoff_Ioi K).derivWithin (uniqueDiffWithinAt_Ioi K)]
  linarith

/-- For $a \le K \le B$ and $\varphi : \mathbb{R} \to \mathbb{R}$ Lebesgue integrable on $[a, K]$,
$\int_a^B g_K(z)\,\varphi(z)\,\mathrm{d}z = -\int_a^K \varphi(z)\,\mathrm{d}z$. -/
theorem integral_americanPutWeakDeriv_mul {K a B : ℝ} {φ : ℝ → ℝ}
    (haK : a ≤ K) (hKB : K ≤ B) (hint : IntervalIntegrable φ volume a K) :
    ∫ z in a..B, americanPutWeakDeriv K z * φ z = -∫ z in a..K, φ z := by
  have hne : ∀ᵐ z : ℝ ∂volume, z ≠ K := by simp [ae_iff]
  have h_ae_left : ∀ᵐ z ∂volume, z ∈ uIoc a K → americanPutWeakDeriv K z * φ z = -φ z := by
    filter_upwards [hne] with z hz_ne hz_mem
    rw [uIoc_of_le haK] at hz_mem
    simp [lt_of_le_of_ne hz_mem.2 hz_ne]
  have h_zero_right : ∀ z ∈ uIcc K B, americanPutWeakDeriv K z * φ z = 0 := fun z hz ↦ by
    rw [uIcc_of_le hKB] at hz
    simp [not_lt.mpr hz.1]
  have hint_left : IntervalIntegrable (fun z ↦ americanPutWeakDeriv K z * φ z) volume a K := by
    have hint_neg : IntervalIntegrable (fun z ↦ -φ z) volume a K := hint.neg
    rw [intervalIntegrable_iff] at hint_neg ⊢
    refine hint_neg.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [h_ae_left] with z hz hz_mem using (hz hz_mem).symm
  have hint_right : IntervalIntegrable (fun z ↦ americanPutWeakDeriv K z * φ z) volume K B :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr
      fun z hz ↦ (h_zero_right z (Ioc_subset_Icc_self hz)).symm
  rw [(intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm,
    intervalIntegral.integral_congr h_zero_right, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_congr_ae h_ae_left, intervalIntegral.integral_neg]

/-- Distributional integration by parts for $G_K(z) = \max(K - z, 0)$ across the strike kink
$a \le K \le B$: if $\eta$ is differentiable at every $z \in [a, K]$ with $\eta$ and $G_K \eta'$
integrable on $[a, K]$, then
$\int_a^B G_K(z)\,\eta'(z)\,\mathrm{d}z =
-(K - a)\,\eta(a) - \int_a^B g_K(z)\,\eta(z)\,\mathrm{d}z$. -/
theorem integral_americanPutPayoff_mul_deriv {K a B : ℝ} {η : ℝ → ℝ}
    (haK : a ≤ K) (hKB : K ≤ B) (hη : ∀ z ∈ uIcc a K, HasDerivAt η (deriv η z) z)
    (hint₀ : IntervalIntegrable η volume a K)
    (hint₁ : IntervalIntegrable (fun z ↦ americanPutPayoff K z * deriv η z) volume a K) :
    ∫ z in a..B, americanPutPayoff K z * deriv η z =
      -(K - a) * η a - ∫ z in a..B, americanPutWeakDeriv K z * η z := by
  have h_eq_right : ∀ z ∈ uIcc K B, americanPutPayoff K z * deriv η z = 0 := fun z hz ↦ by
    rw [uIcc_of_le hKB] at hz
    simp [max_eq_right (sub_nonpos.mpr hz.1)]
  have hint₂ : IntervalIntegrable (fun z ↦ americanPutPayoff K z * deriv η z) volume K B :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr
      fun z hz ↦ (h_eq_right z (Ioc_subset_Icc_self hz)).symm
  have h_right_zero : ∫ z in K..B, americanPutPayoff K z * deriv η z = 0 := by
    rw [intervalIntegral.integral_congr h_eq_right, intervalIntegral.integral_zero]
  have h_left_eq : ∀ z ∈ uIcc a K,
      americanPutPayoff K z * deriv η z = (K - z) * deriv η z := fun z hz ↦ by
    rw [uIcc_of_le haK] at hz
    simp [max_eq_left (sub_nonneg.mpr hz.2)]
  have hint_left : IntervalIntegrable (fun z ↦ (K - z) * deriv η z) volume a K :=
    hint₁.congr fun z hz ↦ h_left_eq z (Ioc_subset_Icc_self hz)
  have h_prod_deriv : ∀ z ∈ uIcc a K,
      HasDerivAt (fun y ↦ (K - y) * η y) ((K - z) * deriv η z - η z) z := fun z hz ↦ by
    have hd_lin : HasDerivAt (fun y ↦ K - y) (-1) z :=
      ((hasDerivAt_const z K).fun_sub (hasDerivAt_id z)).congr_deriv (by ring)
    exact (hd_lin.mul (hη z hz)).congr_deriv (by ring)
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_prod_deriv (hint_left.sub hint₀)
  rw [intervalIntegral.integral_sub hint_left hint₀] at h_ftc
  rw [(intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂).symm, h_right_zero, add_zero,
    intervalIntegral.integral_congr h_left_eq, integral_americanPutWeakDeriv_mul haK hKB hint₀]
  linarith

end AmericanPutPayoff

end ProbabilityTheory

end
