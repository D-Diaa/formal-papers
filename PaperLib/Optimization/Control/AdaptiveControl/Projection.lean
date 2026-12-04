module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Optimization.Control.Passivity.LocalLaSalle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# Smooth Parameter Projection and Continuous-Time Adaptive Tracking

Continuous-time smooth parameter projection and Lyapunov stability theory for adaptive tracking
on real inner product spaces in `PaperLib.Optimization.AdaptiveControl`, reusing
`PaperLib.Analysis.ODE.LyapunovComparison` and
`PaperLib.Optimization.Control.Passivity.LocalLaSalle`.

1. **Boundary-layer convex projection function**: quadratic normalized barrier
   `projConvexFun rBar eps r = (r ^ 2 - rBar ^ 2) / (2 * eps * rBar + eps ^ 2)` characterizing
   the inner parameter ball `|r| ≤ rBar` (`f ≤ 0`) and outer invariant ball `|r| ≤ rBar + eps`
   (`f ≤ 1`), together with its derivative and convexity tangent inequality.
2. **Smooth projection operator**: Pomet–Praly boundary-layer projection `smoothProj`, preserving
   update directions inside `|theta| ≤ rBar` or pointing inward (`theta * y ≤ 0`), bounding
   `|smoothProj rBar eps theta y| ≤ |y|` on `|theta| ≤ rBar + eps`, and satisfying the key
   Lyapunov cross-term inequality `(theta - thetaStar) * (smoothProj rBar eps theta y - y) ≤ 0`
   whenever `|thetaStar| ≤ rBar`.
3. **Forward invariance of the outer parameter ball**: `abs_le_add_of_hasDerivWithinAt_smoothProj`
   showing `|theta t| ≤ rBar + eps` on `[0, ∞)` along right-hand differentiable adaptation laws.
4. **Adaptive Lyapunov dissipation and tracking convergence**: quadratic composite Lyapunov
   function `adaptiveLyapunov`, right-derivative dissipation `adaptiveLyapunov_deriv_le`,
   asymptotic tracking `Tendsto x atTop (𝓝 0)` and uniform boundedness in arbitrary real inner
   product spaces via `PaperLib.Dynamics.tendsto_proj_of_dissipation` on `fun t ↦ ‖x t‖` in
   compact `Icc 0 R`, comparison-lemma exponential and uniform tracking bounds via
   `ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg`, and input-to-state stability under
   bounded additive plant disturbances.
5. **Active and sharpness witnesses**: explicit closed-form exponential tracking witness
   (`adaptiveTracking_exp_witness`, private) and boundary-freezing divergence counterexample
   (`exists_adaptiveTracking_divergence_without_paramBound`) when `thetaStar > rBar + eps`.

## Main declarations

* `PaperLib.Optimization.AdaptiveControl.projConvexFun`,
  `PaperLib.Optimization.AdaptiveControl.projConvexFun_def`,
  `PaperLib.Optimization.AdaptiveControl.projConvexFun_apply`,
  `PaperLib.Optimization.AdaptiveControl.projConvexFun_nonpos_iff`,
  `PaperLib.Optimization.AdaptiveControl.projConvexFun_le_one_iff`,
  `PaperLib.Optimization.AdaptiveControl.hasDerivAt_projConvexFun`,
  `PaperLib.Optimization.AdaptiveControl.projConvexFun_sub_ge_deriv_mul`.
* `PaperLib.Optimization.AdaptiveControl.smoothProj`,
  `PaperLib.Optimization.AdaptiveControl.smoothProj_def`,
  `PaperLib.Optimization.AdaptiveControl.smoothProj_apply`,
  `PaperLib.Optimization.AdaptiveControl.smoothProj_of_nonpos`,
  `PaperLib.Optimization.AdaptiveControl.smoothProj_of_mul_nonpos`,
  `PaperLib.Optimization.AdaptiveControl.abs_smoothProj_le`,
  `PaperLib.Optimization.AdaptiveControl.sub_mul_smoothProj_sub_nonpos`.
* `PaperLib.Optimization.AdaptiveControl.abs_le_add_of_hasDerivWithinAt_smoothProj`.
* `PaperLib.Optimization.AdaptiveControl.adaptiveLyapunov`,
  `PaperLib.Optimization.AdaptiveControl.adaptiveLyapunov_def`,
  `PaperLib.Optimization.AdaptiveControl.adaptiveLyapunov_apply`,
  `PaperLib.Optimization.AdaptiveControl.adaptiveLyapunov_nonneg`,
  `PaperLib.Optimization.AdaptiveControl.hasDerivWithinAt_adaptiveLyapunov`,
  `PaperLib.Optimization.AdaptiveControl.adaptiveLyapunov_deriv_le`.
* `PaperLib.Optimization.AdaptiveControl.tendsto_zero_adaptive_tracking`,
  `PaperLib.Optimization.AdaptiveControl.adaptive_tracking_exp_bound`,
  `PaperLib.Optimization.AdaptiveControl.adaptive_tracking_uniform_bound`,
  `PaperLib.Optimization.AdaptiveControl.adaptive_tracking_iss_bound`.
* `PaperLib.Optimization.AdaptiveControl.exists_adaptiveTracking_divergence_without_paramBound`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Optimization.AdaptiveControl

/-! ### 1. Boundary-Layer Convex Projection Function -/

section ConvexProjFun

/-- Smooth quadratic boundary-layer function
`f(r) = (r ^ 2 - rBar ^ 2) / (2 * eps * rBar + eps ^ 2)` vanishing on `|r| = rBar` and
equaling `1` on `|r| = rBar + eps`. -/
noncomputable def projConvexFun (rBar eps r : ℝ) : ℝ :=
  (r ^ 2 - rBar ^ 2) / (2 * eps * rBar + eps ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.AdaptiveControl.projConvexFun`. -/
lemma projConvexFun_def (rBar eps r : ℝ) :
    projConvexFun rBar eps r = (r ^ 2 - rBar ^ 2) / (2 * eps * rBar + eps ^ 2) := by rfl

/-- Characterization of `PaperLib.Optimization.AdaptiveControl.projConvexFun`. -/
@[simp, grind =]
theorem projConvexFun_apply (rBar eps r : ℝ) :
    projConvexFun rBar eps r = (r ^ 2 - rBar ^ 2) / (2 * eps * rBar + eps ^ 2) := by rfl

/-- `projConvexFun rBar eps r ≤ 0` if and only if `|r| ≤ rBar`. -/
theorem projConvexFun_nonpos_iff {rBar eps r : ℝ} (hrBar : 0 < rBar) (heps : 0 < eps) :
    projConvexFun rBar eps r ≤ 0 ↔ |r| ≤ rBar := by
  have hden : 0 < 2 * eps * rBar + eps ^ 2 := by positivity
  rw [projConvexFun_def, div_nonpos_iff]
  constructor
  · rintro (⟨_, hden_le⟩ | ⟨hnum, _⟩)
    · linarith
    · exact (sq_le_sq.mp (sub_nonpos.mp hnum)).trans_eq (abs_of_pos hrBar)
  · intro hr
    exact Or.inr ⟨sub_nonpos.mpr (sq_le_sq.mpr (hr.trans_eq (abs_of_pos hrBar).symm)), hden.le⟩

/-- `projConvexFun rBar eps r ≤ 1` if and only if `|r| ≤ rBar + eps`. -/
theorem projConvexFun_le_one_iff {rBar eps r : ℝ} (hrBar : 0 < rBar) (heps : 0 < eps) :
    projConvexFun rBar eps r ≤ 1 ↔ |r| ≤ rBar + eps := by
  have hden : 0 < 2 * eps * rBar + eps ^ 2 := by positivity
  have hR : 0 < rBar + eps := by positivity
  rw [projConvexFun_def, div_le_one hden]
  constructor
  · intro h
    have hsq : r ^ 2 ≤ (rBar + eps) ^ 2 := by linarith
    exact (sq_le_sq.mp hsq).trans_eq (abs_of_pos hR)
  · intro hr
    have hsq : r ^ 2 ≤ (rBar + eps) ^ 2 :=
      sq_le_sq.mpr (hr.trans_eq (abs_of_pos hR).symm)
    linarith

/-- Derivative of `r ↦ projConvexFun rBar eps r`. -/
theorem hasDerivAt_projConvexFun (rBar eps r : ℝ) :
    HasDerivAt (projConvexFun rBar eps) (2 * r / (2 * eps * rBar + eps ^ 2)) r := by
  change HasDerivAt (fun u : ℝ ↦ (u ^ 2 - rBar ^ 2) / (2 * eps * rBar + eps ^ 2)) _ r
  simpa using ((hasDerivAt_pow 2 r).sub_const (rBar ^ 2)).div_const (2 * eps * rBar + eps ^ 2)

/-- First-order convexity tangent inequality for `projConvexFun rBar eps`:
`f'(r) * (rStar - r) ≤ f(rStar) - f(r)`. -/
theorem projConvexFun_sub_ge_deriv_mul {rBar eps r rStar : ℝ}
    (hrBar : 0 < rBar) (heps : 0 < eps) :
    (2 * r / (2 * eps * rBar + eps ^ 2)) * (rStar - r) ≤
      projConvexFun rBar eps rStar - projConvexFun rBar eps r := by
  have hden : 0 < 2 * eps * rBar + eps ^ 2 := by positivity
  rw [projConvexFun_def, projConvexFun_def, ← sub_nonneg]
  have hid :
      (rStar ^ 2 - rBar ^ 2) / (2 * eps * rBar + eps ^ 2) -
          (r ^ 2 - rBar ^ 2) / (2 * eps * rBar + eps ^ 2) -
          2 * r / (2 * eps * rBar + eps ^ 2) * (rStar - r) =
        (r - rStar) ^ 2 / (2 * eps * rBar + eps ^ 2) := by
    field_simp [hden.ne']
    ring
  rw [hid]
  positivity

end ConvexProjFun

/-! ### 2. Smooth Parameter Projection Operator -/

section SmoothProj

/-- Pomet–Praly smooth parameter projection operator on `ℝ`. Inside `|theta| ≤ rBar` or when
`theta * y ≤ 0`, `smoothProj` acts as the identity `y`; inside the boundary layer
`rBar < |theta| ≤ rBar + eps` with outward direction `theta * y > 0`, it scales `y` by
`1 - projConvexFun rBar eps theta`. -/
noncomputable def smoothProj (rBar eps theta y : ℝ) : ℝ :=
  if 0 < projConvexFun rBar eps theta ∧ 0 < theta * y then
    (1 - projConvexFun rBar eps theta) * y
  else y

/-- Definitional unfolding of `PaperLib.Optimization.AdaptiveControl.smoothProj`. -/
lemma smoothProj_def (rBar eps theta y : ℝ) :
    smoothProj rBar eps theta y =
      if 0 < projConvexFun rBar eps theta ∧ 0 < theta * y then
        (1 - projConvexFun rBar eps theta) * y
      else y := by rfl

/-- Characterization of `PaperLib.Optimization.AdaptiveControl.smoothProj`. -/
@[simp, grind =]
theorem smoothProj_apply (rBar eps theta y : ℝ) :
    smoothProj rBar eps theta y =
      if 0 < projConvexFun rBar eps theta ∧ 0 < theta * y then
        (1 - projConvexFun rBar eps theta) * y
      else y := by rfl

/-- When `projConvexFun rBar eps theta ≤ 0`, `smoothProj rBar eps theta y = y`. -/
theorem smoothProj_of_nonpos {rBar eps theta y : ℝ} (h : projConvexFun rBar eps theta ≤ 0) :
    smoothProj rBar eps theta y = y := by
  rw [smoothProj_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (not_lt_of_ge h h'.1)

/-- When `theta * y ≤ 0`, `smoothProj rBar eps theta y = y`. -/
theorem smoothProj_of_mul_nonpos {rBar eps theta y : ℝ} (h : theta * y ≤ 0) :
    smoothProj rBar eps theta y = y := by
  rw [smoothProj_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (not_lt_of_ge h h'.2)

/-- On the outer invariant ball `|theta| ≤ rBar + eps`, `smoothProj` is non-expansive in `y`:
`|smoothProj rBar eps theta y| ≤ |y|`. -/
theorem abs_smoothProj_le {rBar eps theta y : ℝ}
    (hrBar : 0 < rBar) (heps : 0 < eps) (htheta : |theta| ≤ rBar + eps) :
    |smoothProj rBar eps theta y| ≤ |y| := by
  rw [smoothProj_def]
  split_ifs with h
  · have hle1 : projConvexFun rBar eps theta ≤ 1 :=
      (projConvexFun_le_one_iff hrBar heps).mpr htheta
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hle1)]
    exact mul_le_of_le_one_left (abs_nonneg y) (by linarith [h.1])
  · exact le_rfl

/-- Key adaptive Lyapunov cross-term inequality: whenever `|thetaStar| ≤ rBar`,
`(theta - thetaStar) * (smoothProj rBar eps theta y - y) ≤ 0`. -/
theorem sub_mul_smoothProj_sub_nonpos {rBar eps theta thetaStar y : ℝ}
    (hrBar : 0 < rBar) (heps : 0 < eps) (hthetaStar : |thetaStar| ≤ rBar) :
    (theta - thetaStar) * (smoothProj rBar eps theta y - y) ≤ 0 := by
  rw [smoothProj_def]
  split_ifs with h
  · have hf_star : projConvexFun rBar eps thetaStar ≤ 0 :=
      (projConvexFun_nonpos_iff hrBar heps).mpr hthetaStar
    have hconv := projConvexFun_sub_ge_deriv_mul (r := theta) (rStar := thetaStar) hrBar heps
    have hden : 0 < 2 * eps * rBar + eps ^ 2 := by positivity
    have hderiv_pos : 0 < (2 * theta / (2 * eps * rBar + eps ^ 2)) * (theta - thetaStar) := by
      linarith [h.1]
    have hmul_pos : 0 < theta * (theta - thetaStar) := by
      have hrewrite :
          (2 * theta / (2 * eps * rBar + eps ^ 2)) * (theta - thetaStar) =
            (2 / (2 * eps * rBar + eps ^ 2)) * (theta * (theta - thetaStar)) := by
        ring
      rw [hrewrite] at hderiv_pos
      exact pos_of_mul_pos_right hderiv_pos (by positivity)
    have hsq_pos : 0 < theta ^ 2 * ((theta - thetaStar) * y) := by
      have hrewrite :
          theta ^ 2 * ((theta - thetaStar) * y) = (theta * y) * (theta * (theta - thetaStar)) := by
        ring
      rw [hrewrite]
      exact mul_pos h.2 hmul_pos
    have hy_pos : 0 < (theta - thetaStar) * y := pos_of_mul_pos_right hsq_pos (sq_nonneg theta)
    have hid :
        (theta - thetaStar) * ((1 - projConvexFun rBar eps theta) * y - y) =
          -(projConvexFun rBar eps theta * ((theta - thetaStar) * y)) := by
      ring
    rw [hid]
    exact neg_nonpos.mpr (mul_nonneg h.1.le hy_pos.le)
  · simp

end SmoothProj

/-! ### 3. Forward Invariance of the Parameter Ball -/

section ForwardInvariance

private lemma exists_last_nonpos_of_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ 0) (hgb : 0 < g b) :
    ∃ tstar ∈ Ico a b, g tstar = 0 ∧ ∀ s ∈ Icc tstar b, 0 ≤ g s := by
  let S : Set ℝ := {s ∈ Icc a b | g s ≤ 0}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hpos : ∀ s ∈ Ioc tstar b, 0 ≤ g s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hnot).le⟩)
  have hge : 0 ≤ g tstar := by
    have hcont : ContinuousWithinAt g (Ioc tstar b) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Ioc tstar b] tstar).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hpos s hs)
  refine ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, fun s hs ↦ ?_⟩
  exact hs.1.eq_or_lt.elim (fun h ↦ h ▸ hge) fun hgt ↦ hpos s ⟨hgt, hs.2⟩

/-- **Forward invariance of the outer parameter ball**: if `theta` is continuous on `[0, ∞)`,
`|theta 0| ≤ rBar + eps`, and `HasDerivWithinAt theta (gamma * smoothProj rBar eps (theta t) (y t))
(Ici t) t` for all `t ≥ 0`, then `|theta t| ≤ rBar + eps` for all `t ≥ 0`. -/
theorem abs_le_add_of_hasDerivWithinAt_smoothProj {rBar eps gamma : ℝ} {theta y : ℝ → ℝ}
    (hrBar : 0 < rBar) (heps : 0 < eps) (hgamma : 0 < gamma)
    (htheta_cont : ContinuousOn theta (Ici 0))
    (htheta_deriv : ∀ t ≥ 0,
      HasDerivWithinAt theta (gamma * smoothProj rBar eps (theta t) (y t)) (Ici t) t)
    (htheta0 : |theta 0| ≤ rBar + eps) {t : ℝ} (ht : 0 ≤ t) :
    |theta t| ≤ rBar + eps := by
  let R : ℝ := rBar + eps
  have hR : 0 < R := by positivity
  by_contra hnot
  have hgt : R < |theta t| := not_le.mp hnot
  let V : ℝ → ℝ := fun s ↦ theta s ^ 2
  have hV_cont : ContinuousOn V (Icc 0 t) := (htheta_cont.mono Icc_subset_Ici_self).pow 2
  have hV0 : V 0 - R ^ 2 ≤ 0 := by
    have hsq : theta 0 ^ 2 ≤ R ^ 2 :=
      sq_le_sq.mpr (htheta0.trans_eq (abs_of_pos hR).symm)
    exact sub_nonpos.mpr hsq
  have hVt : 0 < V t - R ^ 2 := by
    have hsq : R ^ 2 < theta t ^ 2 :=
      sq_lt_sq.mpr ((abs_of_pos hR).symm ▸ hgt)
    exact sub_pos.mpr hsq
  obtain ⟨tstar, htstar, hVtstar, hge_on⟩ :=
    exists_last_nonpos_of_continuousOn ht (hV_cont.sub continuousOn_const) hV0 hVt
  dsimp only [Pi.sub_apply] at hVtstar hge_on
  let V' : ℝ → ℝ := fun s ↦ 2 * theta s * (gamma * smoothProj rBar eps (theta s) (y s))
  have hV_deriv : ∀ s ∈ Ico tstar t, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hs0 : 0 ≤ s := htstar.1.trans hs.1
    change HasDerivWithinAt (fun u ↦ theta u ^ 2) (V' s) (Ici s) s
    exact ((htheta_deriv s hs0).pow 2).congr_deriv (by dsimp only [V']; ring)
  have hV_nonpos : ∀ s ∈ Ico tstar t, V' s ≤ 0 := fun s hs ↦ by
    have hs_ge : R ^ 2 ≤ V s := sub_nonneg.mp (hge_on s (Ico_subset_Icc_self hs))
    have hf_ge1 : 1 ≤ projConvexFun rBar eps (theta s) := by
      have hden : 0 < 2 * eps * rBar + eps ^ 2 := by positivity
      rw [projConvexFun_def, one_le_div hden]
      have hsq : R ^ 2 ≤ theta s ^ 2 := hs_ge
      dsimp only [R] at hsq
      linarith
    have hf_pos : 0 < projConvexFun rBar eps (theta s) := lt_of_lt_of_le zero_lt_one hf_ge1
    dsimp only [V']
    rw [smoothProj_def]
    split_ifs with h
    · have hid :
          2 * theta s * (gamma * ((1 - projConvexFun rBar eps (theta s)) * y s)) =
            2 * gamma * (1 - projConvexFun rBar eps (theta s)) * (theta s * y s) := by
        ring
      rw [hid]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hf_ge1)) h.2.le
    · have hy_nonpos : theta s * y s ≤ 0 := not_lt.mp fun hy_pos ↦ h ⟨hf_pos, hy_pos⟩
      have hid : 2 * theta s * (gamma * y s) = 2 * gamma * (theta s * y s) := by ring
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hy_nonpos
  have hanti : AntitoneOn V (Icc tstar t) :=
    PaperLib.Dynamics.antitoneOn_Icc_of_hasDerivWithinAt_nonpos
      (hV_cont.mono (Icc_subset_Icc_left htstar.1)) hV_deriv hV_nonpos
  have hle : V t ≤ V tstar :=
    hanti (left_mem_Icc.mpr htstar.2.le) (right_mem_Icc.mpr htstar.2.le) htstar.2.le
  linarith

end ForwardInvariance

/-! ### 4. Adaptive Quadratic Lyapunov Function and Closed-Loop Dissipation -/

section AdaptiveLyapunov

/-- Composite quadratic adaptive Lyapunov function
`V(x, thetaTilde) = (l / 2) * ‖x‖ ^ 2 + (1 / (2 * gamma)) * thetaTilde ^ 2`. -/
noncomputable def adaptiveLyapunov (l gamma : ℝ) {E : Type*} [NormedAddCommGroup E]
    (x : E) (thetaTilde : ℝ) : ℝ :=
  (l / 2) * ‖x‖ ^ 2 + (1 / (2 * gamma)) * thetaTilde ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.AdaptiveControl.adaptiveLyapunov`. -/
lemma adaptiveLyapunov_def (l gamma : ℝ) {E : Type*} [NormedAddCommGroup E]
    (x : E) (thetaTilde : ℝ) :
    adaptiveLyapunov l gamma x thetaTilde =
      (l / 2) * ‖x‖ ^ 2 + (1 / (2 * gamma)) * thetaTilde ^ 2 := by rfl

/-- Characterization of `PaperLib.Optimization.AdaptiveControl.adaptiveLyapunov`. -/
@[simp, grind =]
theorem adaptiveLyapunov_apply (l gamma : ℝ) {E : Type*} [NormedAddCommGroup E]
    (x : E) (thetaTilde : ℝ) :
    adaptiveLyapunov l gamma x thetaTilde =
      (l / 2) * ‖x‖ ^ 2 + (1 / (2 * gamma)) * thetaTilde ^ 2 := by rfl

/-- Nonnegativity of `adaptiveLyapunov l gamma x thetaTilde` for `0 ≤ l` and `0 ≤ gamma`. -/
theorem adaptiveLyapunov_nonneg {l gamma : ℝ} (hl : 0 ≤ l) (hgamma : 0 ≤ gamma)
    {E : Type*} [NormedAddCommGroup E] (x : E) (thetaTilde : ℝ) :
    0 ≤ adaptiveLyapunov l gamma x thetaTilde := by
  rw [adaptiveLyapunov_def]
  positivity

/-- Right-hand / within-set derivative of `u ↦ adaptiveLyapunov l gamma (x u) (thetaTilde u)`. -/
theorem hasDerivWithinAt_adaptiveLyapunov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l gamma : ℝ} (hgamma : gamma ≠ 0)
    {x : ℝ → E} {x' : E} {thetaTilde : ℝ → ℝ} {thetaTilde' : ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) (htheta : HasDerivWithinAt thetaTilde thetaTilde' s t) :
    HasDerivWithinAt (fun u ↦ adaptiveLyapunov l gamma (x u) (thetaTilde u))
      (l * ⟪x t, x'⟫ + thetaTilde t * thetaTilde' / gamma) s t := by
  have hx_sq : HasDerivWithinAt (fun u ↦ ‖x u‖ ^ 2) (2 * ⟪x t, x'⟫) s t := by
    have h1 : HasDerivWithinAt (fun u ↦ ‖x u‖ ^ 2) (⟪x t, x'⟫ + ⟪x', x t⟫) s t := by
      simpa only [real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hx hx
    exact h1.congr_deriv (by rw [real_inner_comm x' (x t), two_mul])
  have ht_sq :
      HasDerivWithinAt (fun u ↦ thetaTilde u ^ 2) (2 * thetaTilde t * thetaTilde') s t := by
    change HasDerivWithinAt (thetaTilde ^ 2) (2 * thetaTilde t * thetaTilde') s t
    exact (htheta.pow 2).congr_deriv (by ring)
  have hsum := (hx_sq.const_mul (l / 2)).add (ht_sq.const_mul (1 / (2 * gamma)))
  refine hsum.congr_deriv ?_
  field_simp [hgamma]

/-- Closed-loop adaptive Lyapunov derivative dissipation inequality with additive plant
disturbance `d`:
`l * ⟪x, (-k / l) • x + ((thetaHat - thetaStar) / l) • phi + (1 / l) • d⟫ +`
`(thetaHat - thetaStar) * (gamma * smoothProj rBar eps thetaHat (-⟪x, phi⟫)) / gamma ≤`
`-k * ‖x‖ ^ 2 + ⟪x, d⟫`. -/
theorem adaptiveLyapunov_deriv_disturbed_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l k gamma rBar eps thetaStar thetaHat : ℝ}
    (hl : 0 < l) (hgamma : 0 < gamma) (hrBar : 0 < rBar) (heps : 0 < eps)
    (hthetaStar : |thetaStar| ≤ rBar) (x phi d : E) :
    l * ⟪x, (-k / l) • x + ((thetaHat - thetaStar) / l) • phi + (1 / l) • d⟫ +
      (thetaHat - thetaStar) *
        (gamma * smoothProj rBar eps thetaHat (-⟪x, phi⟫)) / gamma ≤
      -k * ‖x‖ ^ 2 + ⟪x, d⟫ := by
  have hproj :=
    sub_mul_smoothProj_sub_nonpos (theta := thetaHat) (y := -⟪x, phi⟫) hrBar heps hthetaStar
  have hinner :
      l * ⟪x, (-k / l) • x + ((thetaHat - thetaStar) / l) • phi + (1 / l) • d⟫ =
        -k * ‖x‖ ^ 2 + (thetaHat - thetaStar) * ⟪x, phi⟫ + ⟪x, d⟫ := by
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hl.ne']
  have hparam :
      (thetaHat - thetaStar) *
          (gamma * smoothProj rBar eps thetaHat (-⟪x, phi⟫)) / gamma =
        (thetaHat - thetaStar) * smoothProj rBar eps thetaHat (-⟪x, phi⟫) := by
    field_simp [hgamma.ne']
  rw [hinner, hparam]
  linarith

/-- Closed-loop adaptive Lyapunov derivative dissipation inequality:
`l * ⟪x, (-k / l) • x + ((thetaHat - thetaStar) / l) • phi⟫ +`
`(thetaHat - thetaStar) * (gamma * smoothProj rBar eps thetaHat (-⟪x, phi⟫)) / gamma ≤`
`-k * ‖x‖ ^ 2`. -/
theorem adaptiveLyapunov_deriv_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l k gamma rBar eps thetaStar thetaHat : ℝ}
    (hl : 0 < l) (hgamma : 0 < gamma) (hrBar : 0 < rBar) (heps : 0 < eps)
    (hthetaStar : |thetaStar| ≤ rBar) (x phi : E) :
    l * ⟪x, (-k / l) • x + ((thetaHat - thetaStar) / l) • phi⟫ +
      (thetaHat - thetaStar) *
        (gamma * smoothProj rBar eps thetaHat (-⟪x, phi⟫)) / gamma ≤
      -k * ‖x‖ ^ 2 := by
  simpa using adaptiveLyapunov_deriv_disturbed_le hl hgamma hrBar heps hthetaStar x phi 0

end AdaptiveLyapunov

/-! ### 5. Asymptotic Tracking, Comparison Bounds, and Input-to-State Stability -/

section TrackingConvergence

private lemma continuousOn_adaptiveLyapunov {E : Type*} [NormedAddCommGroup E]
    (l gamma thetaStar : ℝ) {x : ℝ → E} {thetaHat : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Ici 0)) (htheta_cont : ContinuousOn thetaHat (Ici 0)) :
    ContinuousOn (fun u ↦ adaptiveLyapunov l gamma (x u) (thetaHat u - thetaStar)) (Ici 0) :=
  (continuousOn_const.mul (hx_cont.norm.pow 2)).add
    (continuousOn_const.mul ((htheta_cont.sub continuousOn_const).pow 2))

private lemma hasDerivWithinAt_adaptiveLyapunov_disturbed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l k gamma rBar eps thetaStar : ℝ} (hgamma : gamma ≠ 0)
    {x : ℝ → E} {thetaHat : ℝ → ℝ} {phi d : ℝ → E}
    (hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x
        ((-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t + (1 / l) • d t) (Ici t) t)
    (htheta_deriv : ∀ t ≥ 0,
      HasDerivWithinAt thetaHat
        (gamma * smoothProj rBar eps (thetaHat t) (-⟪x t, phi t⟫)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ adaptiveLyapunov l gamma (x u) (thetaHat u - thetaStar))
      (l * ⟪x t, (-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t + (1 / l) • d t⟫ +
        (thetaHat t - thetaStar) *
          (gamma * smoothProj rBar eps (thetaHat t) (-⟪x t, phi t⟫)) / gamma)
      (Ici t) t :=
  hasDerivWithinAt_adaptiveLyapunov hgamma (hx_deriv t ht)
    ((htheta_deriv t ht).sub_const thetaStar)

private lemma hasDerivWithinAt_adaptiveLyapunov_undisturbed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l k gamma rBar eps thetaStar : ℝ} (hgamma : gamma ≠ 0)
    {x : ℝ → E} {thetaHat : ℝ → ℝ} {phi : ℝ → E}
    (hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x
        ((-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t) (Ici t) t)
    (htheta_deriv : ∀ t ≥ 0,
      HasDerivWithinAt thetaHat
        (gamma * smoothProj rBar eps (thetaHat t) (-⟪x t, phi t⟫)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ adaptiveLyapunov l gamma (x u) (thetaHat u - thetaStar))
      (l * ⟪x t, (-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t⟫ +
        (thetaHat t - thetaStar) *
          (gamma * smoothProj rBar eps (thetaHat t) (-⟪x t, phi t⟫)) / gamma)
      (Ici t) t :=
  hasDerivWithinAt_adaptiveLyapunov hgamma (hx_deriv t ht)
    ((htheta_deriv t ht).sub_const thetaStar)

private lemma norm_sq_le_two_div_mul_adaptiveLyapunov {E : Type*} [NormedAddCommGroup E]
    {l gamma : ℝ} (hl : 0 < l) (hgamma : 0 < gamma) (x : E) (thetaTilde : ℝ) :
    ‖x‖ ^ 2 ≤ (2 / l) * adaptiveLyapunov l gamma x thetaTilde := by
  have hterm : 0 ≤ (1 / (2 * gamma)) * thetaTilde ^ 2 := by positivity
  have hl_term : (l / 2) * ‖x‖ ^ 2 ≤ adaptiveLyapunov l gamma x thetaTilde := by
    rw [adaptiveLyapunov_def]
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hl]
  linarith

private lemma lyapunov_trajectory_le_initial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l k gamma rBar eps thetaStar : ℝ}
    {x : ℝ → E} {thetaHat : ℝ → ℝ} {phi : ℝ → E}
    (hl : 0 < l) (hk : 0 < k) (hgamma : 0 < gamma) (hrBar : 0 < rBar) (heps : 0 < eps)
    (hthetaStar : |thetaStar| ≤ rBar)
    (hx_cont : ContinuousOn x (Ici 0)) (htheta_cont : ContinuousOn thetaHat (Ici 0))
    (hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x ((-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t) (Ici t) t)
    (htheta_deriv : ∀ t ≥ 0,
      HasDerivWithinAt thetaHat
        (gamma * smoothProj rBar eps (thetaHat t) (-⟪x t, phi t⟫)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    adaptiveLyapunov l gamma (x t) (thetaHat t - thetaStar) ≤
      adaptiveLyapunov l gamma (x 0) (thetaHat 0 - thetaStar) := by
  refine PaperLib.Dynamics.antitoneOn_Ici_of_hasDerivWithinAt_nonpos
    (continuousOn_adaptiveLyapunov l gamma thetaStar hx_cont htheta_cont)
    (fun _ hs ↦ hasDerivWithinAt_adaptiveLyapunov_undisturbed hgamma.ne' hx_deriv htheta_deriv hs)
    (fun s _ ↦ (adaptiveLyapunov_deriv_le (k := k) (thetaHat := thetaHat s)
      hl hgamma hrBar heps hthetaStar (x s) (phi s)).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg _)))
    self_mem_Ici ht ht

/-- **Asymptotic adaptive tracking convergence**: in an arbitrary real inner product space `E`,
if `0 < l, k, gamma, rBar, eps`, `|thetaStar| ≤ rBar`, `|thetaHat 0| ≤ rBar + eps`, `phi` is
bounded on `[0, ∞)`, and `(x, thetaHat)` solves the closed-loop smooth-projection adaptive ODE on
`[0, ∞)`, then `x t → 0` as `t → +∞` and both `x` and `thetaHat` are uniformly bounded on
`[0, ∞)`. -/
theorem tendsto_zero_adaptive_tracking {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l k gamma rBar eps thetaStar : ℝ} {x : ℝ → E} {thetaHat : ℝ → ℝ} {phi : ℝ → E}
    (hl : 0 < l) (hk : 0 < k) (hgamma : 0 < gamma) (hrBar : 0 < rBar) (heps : 0 < eps)
    (hthetaStar : |thetaStar| ≤ rBar) (htheta0 : |thetaHat 0| ≤ rBar + eps)
    (hx_cont : ContinuousOn x (Ici 0)) (htheta_cont : ContinuousOn thetaHat (Ici 0))
    (hphi_bdd : Bornology.IsBounded (phi '' Ici 0))
    (hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x ((-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t) (Ici t) t)
    (htheta_deriv : ∀ t ≥ 0,
      HasDerivWithinAt thetaHat
        (gamma * smoothProj rBar eps (thetaHat t) (-⟪x t, phi t⟫)) (Ici t) t) :
    Tendsto x atTop (𝓝 0) ∧
      Bornology.IsBounded (x '' Ici 0) ∧ Bornology.IsBounded (thetaHat '' Ici 0) := by
  have htheta_bd : ∀ t ≥ 0, |thetaHat t| ≤ rBar + eps := fun _ ht ↦
    abs_le_add_of_hasDerivWithinAt_smoothProj hrBar heps hgamma htheta_cont htheta_deriv htheta0 ht
  let V : ℝ → ℝ := fun u ↦ adaptiveLyapunov l gamma (x u) (thetaHat u - thetaStar)
  have hV0_nonneg : 0 ≤ V 0 := adaptiveLyapunov_nonneg hl.le hgamma.le _ _
  let R : ℝ := Real.sqrt ((2 / l) * V 0)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hx_bd : ∀ t ≥ 0, ‖x t‖ ≤ R := fun t ht ↦ by
    have hVt : V t ≤ V 0 := lyapunov_trajectory_le_initial hl hk hgamma hrBar heps hthetaStar
      hx_cont htheta_cont hx_deriv htheta_deriv ht
    have hnorm_sq : ‖x t‖ ^ 2 ≤ (2 / l) * V 0 :=
      (norm_sq_le_two_div_mul_adaptiveLyapunov hl hgamma (x t) (thetaHat t - thetaStar)).trans
        (mul_le_mul_of_nonneg_left hVt (by positivity))
    exact le_of_sq_le_sq
      (hnorm_sq.trans_eq (Real.sq_sqrt (mul_nonneg (div_nonneg zero_le_two hl.le) hV0_nonneg)).symm)
      hR_nonneg
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hphi_bdd
  have hphi_bd : ∀ t ≥ 0, ‖phi t‖ ≤ B := fun t ht ↦ hB (phi t) ⟨t, ht, rfl⟩
  let C : ℝ := (k / l) * R + ((2 * rBar + eps) / l) * B
  have hx'_bd : ∀ t ≥ 0,
      ‖(-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t‖ ≤ C := fun t ht ↦ by
    have hparam : |thetaHat t - thetaStar| ≤ 2 * rBar + eps :=
      (abs_sub _ _).trans (by linarith [htheta_bd t ht, hthetaStar])
    calc ‖(-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t‖
        ≤ ‖(-k / l) • x t‖ + ‖((thetaHat t - thetaStar) / l) • phi t‖ := norm_add_le _ _
      _ = (k / l) * ‖x t‖ + (|thetaHat t - thetaStar| / l) * ‖phi t‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
            abs_of_pos hk, abs_of_pos hl, abs_div, abs_of_pos hl]
      _ ≤ (k / l) * R + ((2 * rBar + eps) / l) * B := by
          gcongr
          · exact hx_bd t ht
          · exact hphi_bd t ht
  have hlip_le : ∀ a ≥ 0, ∀ b ≥ a, ‖x b - x a‖ ≤ C * (b - a) := fun a ha b hab ↦ by
    have hsub : Icc a b ⊆ Ici 0 := fun _ hr ↦ ha.trans hr.1
    simpa [gronwallBound_K0] using norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := 0) (K := 0) (ε := C) (f := fun u ↦ x u - x a)
      (f' := fun u ↦ (-k / l) • x u + ((thetaHat u - thetaStar) / l) • phi u)
      ((hx_cont.mono hsub).sub continuousOn_const)
      (fun u hu ↦ (hx_deriv u (ha.trans hu.1)).sub_const (x a)) (by simp)
      (fun u hu ↦ by simpa using hx'_bd u (ha.trans hu.1)) b ⟨hab, le_rfl⟩
  have heLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖‖x t‖ - ‖x s‖‖ ≤ C * |t - s| := fun s hs t ht ↦ by
    refine (abs_norm_sub_norm_le (x t) (x s)).trans ?_
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hlip_le s hs t hst
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
      exact hlip_le t ht s hts
  have hV_bdd : BddBelow (V '' Ici 0) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; exact adaptiveLyapunov_nonneg hl.le hgamma.le _ _⟩
  have hnorm_tendsto : Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) :=
    PaperLib.Dynamics.tendsto_proj_of_dissipation (K := Icc 0 R) (H := fun r ↦ k * r ^ 2)
      isCompact_Icc (fun t ht ↦ ⟨norm_nonneg (x t), hx_bd t ht⟩) heLip
      (continuousOn_adaptiveLyapunov l gamma thetaStar hx_cont htheta_cont) hV_bdd
      (fun _ ht ↦ hasDerivWithinAt_adaptiveLyapunov_undisturbed hgamma.ne' hx_deriv htheta_deriv ht)
      (fun t _ ↦ (adaptiveLyapunov_deriv_le (k := k) (thetaHat := thetaHat t)
        hl hgamma hrBar heps hthetaStar (x t) (phi t)).trans_eq (neg_mul k (‖x t‖ ^ 2)))
      (continuous_const.mul (continuous_pow 2)).continuousOn
      (fun r _ ↦ mul_nonneg hk.le (sq_nonneg r))
      (fun r _ hr ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp hr).resolve_left hk.ne'))
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto,
    isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨t, ht, rfl⟩; exact hx_bd t ht⟩,
    isBounded_iff_forall_norm_le.mpr ⟨rBar + eps, by rintro _ ⟨t, ht, rfl⟩; exact htheta_bd t ht⟩⟩

/-- **Exponential comparison bound for smooth-projection adaptive tracking**: using
`ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg` with parameter-error bound
`M_theta = 2 * rBar + eps`,
`‖x t‖ ^ 2 ≤ (‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma)) * exp (-(2 * k / l) * t)`
`+ ((2 * rBar + eps) ^ 2 / (l * gamma)) * (1 - exp (-(2 * k / l) * t))` for all `t ≥ 0`. -/
theorem adaptive_tracking_exp_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l k gamma rBar eps thetaStar : ℝ} {x : ℝ → E} {thetaHat : ℝ → ℝ} {phi : ℝ → E}
    (hl : 0 < l) (hk : 0 < k) (hgamma : 0 < gamma) (hrBar : 0 < rBar) (heps : 0 < eps)
    (hthetaStar : |thetaStar| ≤ rBar) (htheta0 : |thetaHat 0| ≤ rBar + eps)
    (hx_cont : ContinuousOn x (Ici 0)) (htheta_cont : ContinuousOn thetaHat (Ici 0))
    (hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x ((-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t) (Ici t) t)
    (htheta_deriv : ∀ t ≥ 0,
      HasDerivWithinAt thetaHat
        (gamma * smoothProj rBar eps (thetaHat t) (-⟪x t, phi t⟫)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ^ 2 ≤
      (‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma)) * Real.exp (-(2 * k / l) * t) +
        ((2 * rBar + eps) ^ 2 / (l * gamma)) * (1 - Real.exp (-(2 * k / l) * t)) := by
  let M_theta : ℝ := 2 * rBar + eps
  have htheta_bd : ∀ s ≥ 0, |thetaHat s| ≤ rBar + eps := fun _ hs ↦
    abs_le_add_of_hasDerivWithinAt_smoothProj hrBar heps hgamma htheta_cont htheta_deriv htheta0 hs
  let V : ℝ → ℝ := fun u ↦ adaptiveLyapunov l gamma (x u) (thetaHat u - thetaStar)
  let V' : ℝ → ℝ := fun u ↦
    l * ⟪x u, (-k / l) • x u + ((thetaHat u - thetaStar) / l) • phi u⟫ +
      (thetaHat u - thetaStar) *
        (gamma * smoothProj rBar eps (thetaHat u) (-⟪x u, phi u⟫)) / gamma
  let μ : ℝ := 2 * k / l
  let c : ℝ := (k / (l * gamma)) * M_theta ^ 2
  have hμ : 0 < μ := by positivity
  have hV_le : ∀ s ∈ Ici 0, V' s ≤ -μ * V s + c := fun s hs ↦ by
    have hdiss := adaptiveLyapunov_deriv_le (k := k) (thetaHat := thetaHat s)
      hl hgamma hrBar heps hthetaStar (x s) (phi s)
    have hparam : |thetaHat s - thetaStar| ≤ M_theta :=
      (abs_sub _ _).trans (by dsimp only [M_theta]; linarith [htheta_bd s hs, hthetaStar])
    have hsq : (thetaHat s - thetaStar) ^ 2 ≤ M_theta ^ 2 :=
      sq_le_sq.mpr
        (hparam.trans_eq (abs_of_pos (by dsimp only [M_theta]; positivity)).symm)
    have hdecomp :
        -k * ‖x s‖ ^ 2 = -μ * V s + (k / (l * gamma)) * (thetaHat s - thetaStar) ^ 2 := by
      dsimp only [μ, V]
      rw [adaptiveLyapunov_def]
      field_simp [hl.ne', hgamma.ne']
      ring
    have hrem : (k / (l * gamma)) * (thetaHat s - thetaStar) ^ 2 ≤ c :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    dsimp only [V'] at hdiss ⊢
    linarith
  have hcomp := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ
    (continuousOn_adaptiveLyapunov l gamma thetaStar hx_cont htheta_cont)
    (fun _ hs ↦ hasDerivWithinAt_adaptiveLyapunov_undisturbed hgamma.ne' hx_deriv htheta_deriv hs)
    hV_le ht
  have hnorm_sq := norm_sq_le_two_div_mul_adaptiveLyapunov hl hgamma (x t) (thetaHat t - thetaStar)
  have hscale :
      (2 / l) * (V 0 * Real.exp (-μ * t) + (c / μ) * (1 - Real.exp (-μ * t))) =
        (‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma)) *
            Real.exp (-(2 * k / l) * t) +
          (M_theta ^ 2 / (l * gamma)) * (1 - Real.exp (-(2 * k / l) * t)) := by
    dsimp only [V, μ, c]
    rw [adaptiveLyapunov_def]
    field_simp [hl.ne', hk.ne', hgamma.ne']
  calc ‖x t‖ ^ 2 ≤ (2 / l) * V t := hnorm_sq
    _ ≤ (2 / l) * (V 0 * Real.exp (-μ * t) + (c / μ) * (1 - Real.exp (-μ * t))) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = (‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma)) *
          Real.exp (-(2 * k / l) * t) +
        (M_theta ^ 2 / (l * gamma)) * (1 - Real.exp (-(2 * k / l) * t)) := hscale

/-- **Uniform norm bound for smooth-projection adaptive tracking**: for all `t ≥ 0`,
`‖x t‖ ≤ ‖x 0‖ + max |thetaHat 0 - thetaStar| (2 * rBar + eps) / Real.sqrt (l * gamma)`. -/
theorem adaptive_tracking_uniform_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l k gamma rBar eps thetaStar : ℝ} {x : ℝ → E} {thetaHat : ℝ → ℝ} {phi : ℝ → E}
    (hl : 0 < l) (hk : 0 < k) (hgamma : 0 < gamma) (hrBar : 0 < rBar) (heps : 0 < eps)
    (hthetaStar : |thetaStar| ≤ rBar) (htheta0 : |thetaHat 0| ≤ rBar + eps)
    (hx_cont : ContinuousOn x (Ici 0)) (htheta_cont : ContinuousOn thetaHat (Ici 0))
    (hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x ((-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t) (Ici t) t)
    (htheta_deriv : ∀ t ≥ 0,
      HasDerivWithinAt thetaHat
        (gamma * smoothProj rBar eps (thetaHat t) (-⟪x t, phi t⟫)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤
      ‖x 0‖ + max |thetaHat 0 - thetaStar| (2 * rBar + eps) / Real.sqrt (l * gamma) := by
  let M_theta : ℝ := 2 * rBar + eps
  let P : ℝ := max |thetaHat 0 - thetaStar| M_theta
  have hP_nonneg : 0 ≤ P := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM_nonneg : 0 ≤ M_theta := by dsimp only [M_theta]; positivity
  have hsq1 : (thetaHat 0 - thetaStar) ^ 2 ≤ P ^ 2 :=
    sq_le_sq.mpr ((le_max_left _ _).trans_eq (abs_of_nonneg hP_nonneg).symm)
  have hsq2 : M_theta ^ 2 ≤ P ^ 2 :=
    sq_le_sq.mpr ((abs_of_nonneg hM_nonneg).le.trans
      ((le_max_right _ _).trans_eq (abs_of_nonneg hP_nonneg).symm))
  let α : ℝ := Real.exp (-(2 * k / l) * t)
  have hα_pos : 0 < α := Real.exp_pos _
  have hα_le1 : α ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos (by positivity) hl).le) ht)
  have hexp := adaptive_tracking_exp_bound hl hk hgamma hrBar heps hthetaStar htheta0
    hx_cont htheta_cont hx_deriv htheta_deriv ht
  have hden : 0 < l * gamma := by positivity
  have hbound_sq :
      ‖x t‖ ^ 2 ≤ (‖x 0‖ + P / Real.sqrt (l * gamma)) ^ 2 := by
    have hA : ‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma) ≤
        ‖x 0‖ ^ 2 + P ^ 2 / (l * gamma) := by gcongr
    have hB : M_theta ^ 2 / (l * gamma) ≤ P ^ 2 / (l * gamma) := by gcongr
    have hmul1 :
        (‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma)) * α ≤
          (‖x 0‖ ^ 2 + P ^ 2 / (l * gamma)) * α :=
      mul_le_mul_of_nonneg_right hA hα_pos.le
    have hmul2 :
        (M_theta ^ 2 / (l * gamma)) * (1 - α) ≤ (P ^ 2 / (l * gamma)) * (1 - α) :=
      mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hα_le1)
    have hconv :
        (‖x 0‖ ^ 2 + P ^ 2 / (l * gamma)) * α + (P ^ 2 / (l * gamma)) * (1 - α) =
          ‖x 0‖ ^ 2 * α + P ^ 2 / (l * gamma) := by ring
    have hα_term : ‖x 0‖ ^ 2 * α ≤ ‖x 0‖ ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hα_le1
    have hsqrt : (P / Real.sqrt (l * gamma)) ^ 2 = P ^ 2 / (l * gamma) := by
      rw [div_pow, Real.sq_sqrt hden.le]
    have hcross :
        ‖x 0‖ ^ 2 + P ^ 2 / (l * gamma) ≤ (‖x 0‖ + P / Real.sqrt (l * gamma)) ^ 2 := by
      rw [← hsqrt]
      nlinarith [norm_nonneg (x 0), div_nonneg hP_nonneg (Real.sqrt_nonneg (l * gamma))]
    calc ‖x t‖ ^ 2
        ≤ (‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma)) * α +
            (M_theta ^ 2 / (l * gamma)) * (1 - α) := hexp
      _ ≤ (‖x 0‖ ^ 2 + P ^ 2 / (l * gamma)) * α + (P ^ 2 / (l * gamma)) * (1 - α) :=
          add_le_add hmul1 hmul2
      _ = ‖x 0‖ ^ 2 * α + P ^ 2 / (l * gamma) := hconv
      _ ≤ ‖x 0‖ ^ 2 + P ^ 2 / (l * gamma) := by linarith
      _ ≤ (‖x 0‖ + P / Real.sqrt (l * gamma)) ^ 2 := hcross
  exact le_of_sq_le_sq hbound_sq
    (add_nonneg (norm_nonneg (x 0)) (div_nonneg hP_nonneg (Real.sqrt_nonneg (l * gamma))))

/-- **Input-to-state stability (ISS) bound under bounded plant disturbances**: when an additive
disturbance `d : ℝ → E` with `∀ t ≥ 0, ‖d t‖ ≤ D` enters the plant ODE, Young's inequality and
`ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg` yield
`‖x t‖ ^ 2 ≤ (‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma)) * exp (-(k / l) * t)`
`+ ((2 * rBar + eps) ^ 2 / (l * gamma) + D ^ 2 / k ^ 2) * (1 - exp (-(k / l) * t))`
for all `t ≥ 0`. -/
theorem adaptive_tracking_iss_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l k gamma rBar eps thetaStar D : ℝ} {x : ℝ → E} {thetaHat : ℝ → ℝ} {phi d : ℝ → E}
    (hl : 0 < l) (hk : 0 < k) (hgamma : 0 < gamma) (hrBar : 0 < rBar) (heps : 0 < eps)
    (hthetaStar : |thetaStar| ≤ rBar) (htheta0 : |thetaHat 0| ≤ rBar + eps)
    (hd : ∀ t ≥ 0, ‖d t‖ ≤ D)
    (hx_cont : ContinuousOn x (Ici 0)) (htheta_cont : ContinuousOn thetaHat (Ici 0))
    (hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x
        ((-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t + (1 / l) • d t) (Ici t) t)
    (htheta_deriv : ∀ t ≥ 0,
      HasDerivWithinAt thetaHat
        (gamma * smoothProj rBar eps (thetaHat t) (-⟪x t, phi t⟫)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ^ 2 ≤
      (‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma)) * Real.exp (-(k / l) * t) +
        ((2 * rBar + eps) ^ 2 / (l * gamma) + D ^ 2 / k ^ 2) * (1 - Real.exp (-(k / l) * t)) := by
  let M_theta : ℝ := 2 * rBar + eps
  have htheta_bd : ∀ s ≥ 0, |thetaHat s| ≤ rBar + eps := fun _ hs ↦
    abs_le_add_of_hasDerivWithinAt_smoothProj hrBar heps hgamma htheta_cont htheta_deriv htheta0 hs
  let V : ℝ → ℝ := fun u ↦ adaptiveLyapunov l gamma (x u) (thetaHat u - thetaStar)
  let V' : ℝ → ℝ := fun u ↦
    l * ⟪x u, (-k / l) • x u + ((thetaHat u - thetaStar) / l) • phi u + (1 / l) • d u⟫ +
      (thetaHat u - thetaStar) *
        (gamma * smoothProj rBar eps (thetaHat u) (-⟪x u, phi u⟫)) / gamma
  let μ : ℝ := k / l
  let c : ℝ := (k / (2 * l * gamma)) * M_theta ^ 2 + D ^ 2 / (2 * k)
  have hμ : 0 < μ := by positivity
  have hV_le : ∀ s ∈ Ici 0, V' s ≤ -μ * V s + c := fun s hs ↦ by
    have hdiss := adaptiveLyapunov_deriv_disturbed_le (k := k) (thetaHat := thetaHat s)
      hl hgamma hrBar heps hthetaStar (x s) (phi s) (d s)
    have hcs : ⟪x s, d s⟫ ≤ ‖x s‖ * D :=
      (real_inner_le_norm (x s) (d s)).trans
        (mul_le_mul_of_nonneg_left (hd s hs) (norm_nonneg (x s)))
    have hyoung : ‖x s‖ * D ≤ (k / 2) * ‖x s‖ ^ 2 + D ^ 2 / (2 * k) := by
      have hsq : 0 ≤ (k * ‖x s‖ - D) ^ 2 := sq_nonneg _
      rw [← sub_nonneg]
      have hid :
          (k / 2) * ‖x s‖ ^ 2 + D ^ 2 / (2 * k) - ‖x s‖ * D =
            (k * ‖x s‖ - D) ^ 2 / (2 * k) := by
        field_simp [hk.ne']
        ring
      rw [hid]
      exact div_nonneg hsq (by positivity)
    have hparam : |thetaHat s - thetaStar| ≤ M_theta :=
      (abs_sub _ _).trans (by dsimp only [M_theta]; linarith [htheta_bd s hs, hthetaStar])
    have hsq : (thetaHat s - thetaStar) ^ 2 ≤ M_theta ^ 2 :=
      sq_le_sq.mpr
        (hparam.trans_eq (abs_of_pos (by dsimp only [M_theta]; positivity)).symm)
    have hdecomp :
        -(k / 2) * ‖x s‖ ^ 2 =
          -μ * V s + (k / (2 * l * gamma)) * (thetaHat s - thetaStar) ^ 2 := by
      dsimp only [μ, V]
      rw [adaptiveLyapunov_def]
      field_simp [hl.ne', hgamma.ne']
      ring
    have hrem :
        (k / (2 * l * gamma)) * (thetaHat s - thetaStar) ^ 2 ≤
          (k / (2 * l * gamma)) * M_theta ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    dsimp only [V', c] at hdiss ⊢
    linarith
  have hcomp := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ
    (continuousOn_adaptiveLyapunov l gamma thetaStar hx_cont htheta_cont)
    (fun _ hs ↦ hasDerivWithinAt_adaptiveLyapunov_disturbed hgamma.ne' hx_deriv htheta_deriv hs)
    hV_le ht
  have hnorm_sq := norm_sq_le_two_div_mul_adaptiveLyapunov hl hgamma (x t) (thetaHat t - thetaStar)
  have hscale :
      (2 / l) * (V 0 * Real.exp (-μ * t) + (c / μ) * (1 - Real.exp (-μ * t))) =
        (‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma)) * Real.exp (-(k / l) * t) +
          (M_theta ^ 2 / (l * gamma) + D ^ 2 / k ^ 2) * (1 - Real.exp (-(k / l) * t)) := by
    dsimp only [V, μ, c]
    rw [adaptiveLyapunov_def]
    field_simp [hl.ne', hk.ne', hgamma.ne']
  calc ‖x t‖ ^ 2 ≤ (2 / l) * V t := hnorm_sq
    _ ≤ (2 / l) * (V 0 * Real.exp (-μ * t) + (c / μ) * (1 - Real.exp (-μ * t))) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = (‖x 0‖ ^ 2 + (thetaHat 0 - thetaStar) ^ 2 / (l * gamma)) * Real.exp (-(k / l) * t) +
          (M_theta ^ 2 / (l * gamma) + D ^ 2 / k ^ 2) * (1 - Real.exp (-(k / l) * t)) := hscale

end TrackingConvergence

/-! ### 6. Active Positive Witness and Sharpness Counterexample -/

section Witnesses

/-- **Active smooth-projection adaptive tracking witness**: on `E = ℝ` with `l = 1`, `k = 2`,
`gamma = 1`, `rBar = 1`, `eps = 1`, `thetaStar = 1`, and constant regressor `phi t = 1`, the
closed-form trajectory `x t = exp (-t)`, `thetaHat t = 1 + exp (-t)` starts right on the outer
projection boundary (`thetaHat 0 = 2`, `projConvexFun 1 1 2 = 1 > 0`), stays in `[-2, 2]`,
converges exponentially to `0`, and satisfies the comparison and uniform tracking bounds. -/
private theorem adaptiveTracking_exp_witness :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let thetaHat : ℝ → ℝ := fun t ↦ 1 + Real.exp (-t)
    x 0 ≠ 0 ∧ thetaHat 0 ≠ 1 ∧ 0 < projConvexFun 1 1 (thetaHat 0) ∧
      (∀ t ≥ 0, |thetaHat t| ≤ 1 + 1) ∧
      (Tendsto x atTop (𝓝 0) ∧
        Bornology.IsBounded (x '' Ici 0) ∧ Bornology.IsBounded (thetaHat '' Ici 0)) ∧
      (∀ t ≥ 0,
        ‖x t‖ ^ 2 ≤
          (‖x 0‖ ^ 2 + (thetaHat 0 - 1) ^ 2 / (1 * 1)) * Real.exp (-(2 * 2 / 1) * t) +
            ((2 * 1 + 1) ^ 2 / (1 * 1)) * (1 - Real.exp (-(2 * 2 / 1) * t))) ∧
      (∀ t ≥ 0,
        ‖x t‖ ≤ ‖x 0‖ + max |thetaHat 0 - 1| (2 * 1 + 1) / Real.sqrt (1 * 1)) := by
  intro x thetaHat
  let phi : ℝ → ℝ := fun _ ↦ 1
  have hx_cont : ContinuousOn x (Ici 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have htheta_cont : ContinuousOn thetaHat (Ici 0) :=
    (continuous_const.add (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hphi_bdd : Bornology.IsBounded (phi '' Ici 0) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [phi]⟩
  have hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x ((-(2 : ℝ) / 1) • x t + ((thetaHat t - 1) / 1) • phi t) (Ici t) t := by
    intro t _
    have h1 : HasDerivAt x (-Real.exp (-t)) t := by
      simpa [x] using (hasDerivAt_id t).neg.exp
    refine h1.hasDerivWithinAt.congr_deriv ?_
    simp only [x, thetaHat, phi, smul_eq_mul]
    ring
  have htheta_deriv : ∀ t ≥ 0,
      HasDerivWithinAt thetaHat
        (1 * smoothProj 1 1 (thetaHat t) (-⟪x t, phi t⟫)) (Ici t) t := by
    intro t _
    have h1 : HasDerivAt thetaHat (-Real.exp (-t)) t := by
      simpa [thetaHat] using ((hasDerivAt_id t).neg.exp).const_add 1
    have hmul : thetaHat t * (-⟪x t, phi t⟫) ≤ 0 := by
      have hpos1 : 0 < 1 + Real.exp (-t) := by positivity
      have hpos2 : 0 < Real.exp (-t) := Real.exp_pos _
      simp only [x, thetaHat, phi, RCLike.inner_apply, conj_trivial]
      nlinarith
    rw [smoothProj_of_mul_nonpos hmul, one_mul]
    refine h1.hasDerivWithinAt.congr_deriv ?_
    simp only [x, phi, RCLike.inner_apply, conj_trivial]
    ring
  have hthetaStar : |(1 : ℝ)| ≤ 1 := by norm_num
  have htheta0 : |thetaHat 0| ≤ 1 + 1 := by norm_num [thetaHat]
  refine ⟨by norm_num [x], by norm_num [thetaHat], by norm_num [thetaHat, projConvexFun_def],
    fun _ ht ↦ abs_le_add_of_hasDerivWithinAt_smoothProj zero_lt_one zero_lt_one zero_lt_one
      htheta_cont htheta_deriv htheta0 ht,
    tendsto_zero_adaptive_tracking zero_lt_one two_pos zero_lt_one zero_lt_one zero_lt_one
      hthetaStar htheta0 hx_cont htheta_cont hphi_bdd hx_deriv htheta_deriv,
    fun _ ht ↦ adaptive_tracking_exp_bound zero_lt_one two_pos zero_lt_one zero_lt_one
      zero_lt_one hthetaStar htheta0 hx_cont htheta_cont hx_deriv htheta_deriv ht,
    fun _ ht ↦ adaptive_tracking_uniform_bound zero_lt_one two_pos zero_lt_one zero_lt_one
      zero_lt_one hthetaStar htheta0 hx_cont htheta_cont hx_deriv htheta_deriv ht⟩

/-- **Sharpness counterexample without the parameter bound `|thetaStar| ≤ rBar`**: when
`thetaStar > rBar + eps` (`thetaStar = 4 > 1 + 1`), the smooth projection freezes
`thetaHat t ≡ 2 = rBar + eps` on the outer boundary (`projConvexFun 1 1 2 = 1`), locking the
tracking error at the nonzero equilibrium `x t ≡ 1 ⇸ 0`. -/
theorem exists_adaptiveTracking_divergence_without_paramBound :
    ∃ (l k gamma rBar eps thetaStar : ℝ) (x : ℝ → ℝ) (thetaHat phi : ℝ → ℝ),
      0 < l ∧ 0 < k ∧ 0 < gamma ∧ 0 < rBar ∧ 0 < eps ∧
      rBar + eps < thetaStar ∧ |thetaHat 0| ≤ rBar + eps ∧
      ContinuousOn x (Ici 0) ∧ ContinuousOn thetaHat (Ici 0) ∧
      Bornology.IsBounded (phi '' Ici 0) ∧
      (∀ t ≥ 0,
        HasDerivWithinAt x ((-k / l) • x t + ((thetaHat t - thetaStar) / l) • phi t) (Ici t) t) ∧
      (∀ t ≥ 0,
        HasDerivWithinAt thetaHat
          (gamma * smoothProj rBar eps (thetaHat t) (-⟪x t, phi t⟫)) (Ici t) t) ∧
      ¬ Tendsto x atTop (𝓝 0) := by
  refine ⟨1, 1, 1, 1, 1, 4, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ -1 / 2,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, continuousOn_const, continuousOn_const,
    isBounded_iff_forall_norm_le.mpr ⟨1 / 2, by rintro _ ⟨_, _, rfl⟩; norm_num⟩,
    fun t _ ↦ ?_, fun t _ ↦ ?_, fun htend ↦ ?_⟩
  · refine (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt.congr_deriv ?_
    simp [smul_eq_mul]
    norm_num
  · dsimp only
    have hf : projConvexFun 1 1 2 = 1 := by norm_num [projConvexFun_def]
    have hproj : smoothProj 1 1 2 (-⟪(1 : ℝ), (-1 / 2 : ℝ)⟫) = 0 := by
      have hy : -⟪(1 : ℝ), (-1 / 2 : ℝ)⟫ = 1 / 2 := by
        simp [RCLike.inner_apply, conj_trivial]
        norm_num
      rw [hy, smoothProj_def, hf]
      norm_num
    rw [hproj, mul_zero]
    exact (hasDerivAt_const t (2 : ℝ)).hasDerivWithinAt
  · exact one_ne_zero (tendsto_nhds_unique htend tendsto_const_nhds).symm

end Witnesses

end PaperLib.Optimization.AdaptiveControl
