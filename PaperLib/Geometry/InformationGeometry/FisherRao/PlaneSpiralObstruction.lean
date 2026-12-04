module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Geometry.InformationGeometry.FisherRao.Replicator

/-!
# The Palis–de Melo Smooth Spiral Obstruction on the Plane

Compactly supported $C^\infty$ potential obstruction showing that real-analyticity (or finiteness
of restricted equilibria) cannot be relaxed to $C^\infty$ smoothness with globally Lipschitz
gradient for point convergence of gradient flows:

- `PaperLib.InformationGeometry.exists_lipschitzWith_gradient_of_contDiff_hasCompactSupport`:
  every compactly supported $C^\infty$ real-valued function on a Hilbert space has globally
  Lipschitz gradient.
- `PaperLib.InformationGeometry.exists_conformal_reparam_of_hasDerivAt` and
  `PaperLib.InformationGeometry.exists_conformal_flow_of_compact_orbit`: general conformal
  time-reparametrization of global ODE trajectories under continuous strictly positive conformal
  factors, preserving orbit containment and asymptotic non-convergence.
- `PaperLib.InformationGeometry.exists_euclidean_spiralObstruction_plane`: canonical Palis–de Melo
  theorem for the standard Euclidean gradient ascent flow $\dot{z}(t) = \nabla V(z(t))$ inside an
  arbitrary ball $B(0, R) \subset \mathbb{R}^2$ ($R > 0$).
- `PaperLib.InformationGeometry.exists_conformal_spiralObstruction_plane`: conformal gradient-flow
  obstruction on $B(0, R)$ for any continuous strictly positive conformal factor on
  $\overline{B}(0, R)$.
- `PaperLib.InformationGeometry.exists_spiralObstruction_plane`: instantiation for the
  stereographic Fisher–Rao chart conformal factor $(1 + \|z\|_2^2 / 16)^2$ on $B(0, 1/2)$.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.InformationGeometry

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

section CutoffsAndGradientLipschitz

private noncomputable def bumpCutoffRaw : ContDiffBump (0 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private noncomputable def bumpCutoff (u : ℝ) : ℝ := bumpCutoffRaw u

private lemma contDiff_bumpCutoff : ContDiff ℝ ∞ bumpCutoff := bumpCutoffRaw.contDiff

private lemma bumpCutoff_eq_one {u : ℝ} (hu : |u| ≤ 1 / 16) : bumpCutoff u = 1 :=
  bumpCutoffRaw.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hu)

private lemma bumpCutoff_eq_zero {u : ℝ} (hu : 1 / 8 ≤ |u|) : bumpCutoff u = 0 :=
  bumpCutoffRaw.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hu)

attribute [irreducible] bumpCutoff

private lemma exists_lipschitzWith_gradient_of_contDiff_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K (gradient f) := by
  have hgrad_cd : ContDiff ℝ ∞ (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right le_rfl)
  have hgrad_diff : Differentiable ℝ (gradient f) := hgrad_cd.differentiable (by simp)
  have hfd_cont : Continuous (fderiv ℝ (gradient f)) := hgrad_cd.continuous_fderiv (by simp)
  have hzero_outside : ∀ x ∉ tsupport f, fderiv ℝ (gradient f) x = 0 := fun x hx ↦ by
    have hev : gradient f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      have hf0 : f =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      simp [gradient, (hf0.hasFDerivAt_iff.mpr (hasFDerivAt_const 0 y)).fderiv]
    exact (hev.hasFDerivAt_iff.mpr (hasFDerivAt_const 0 x)).fderiv
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuousOn hfd_cont.norm.continuousOn
  refine ⟨Real.toNNReal (max C 0), lipschitzWith_of_nnNorm_fderiv_le hgrad_diff fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
  by_cases hx : x ∈ tsupport f
  · exact (by simpa using hC x hx : ‖fderiv ℝ (gradient f) x‖ ≤ C).trans (le_max_left C 0)
  · rw [hzero_outside x hx, norm_zero]; exact le_max_right C 0

end CutoffsAndGradientLipschitz

section OscillatorySmoothness

private noncomputable def flatH (u : ℝ) : ℝ := expNegInvGlue (u ^ 2)

private lemma contDiff_flatH : ContDiff ℝ ∞ flatH :=
  expNegInvGlue.contDiff.comp (contDiff_id.pow 2)

private lemma flatH_nonneg (u : ℝ) : 0 ≤ flatH u := expNegInvGlue.nonneg (u ^ 2)

private lemma flatH_zero : flatH 0 = 0 := by simp [flatH, expNegInvGlue]

private lemma flatH_eq_exp {u : ℝ} (hu : u ≠ 0) : flatH u = Real.exp (-u⁻¹ ^ 2) := by
  simp only [flatH, expNegInvGlue, ite_eq_right (not_le.mpr (sq_pos_of_ne_zero hu)), inv_pow]

private lemma tendsto_abs_inv_pow_mul_flatH_zero (m : ℕ) :
    Tendsto (fun u : ℝ ↦ |u⁻¹| ^ m * flatH u) (𝓝 0) (𝓝 0) := by
  have hpoly :=
    expNegInvGlue.continuous_polynomial_eval_inv_mul ((Polynomial.X : Polynomial ℝ) ^ m)
  have hcomp : Continuous (fun u : ℝ ↦ (u ^ 2)⁻¹ ^ m * flatH u) :=
    (hpoly.comp (continuous_pow 2)).congr fun u ↦ by simp [flatH]
  have htend : Tendsto (fun u : ℝ ↦ (u ^ 2)⁻¹ ^ m * flatH u) (𝓝 0) (𝓝 0) := by
    simpa [flatH_zero] using hcomp.tendsto 0
  have htend_sum : Tendsto (fun u : ℝ ↦ flatH u + (u ^ 2)⁻¹ ^ m * flatH u) (𝓝 0) (𝓝 0) := by
    simpa [flatH_zero] using (contDiff_flatH.continuous.tendsto 0).add htend
  refine squeeze_zero (fun u ↦ mul_nonneg (by positivity) (flatH_nonneg u)) (fun u ↦ ?_) htend_sum
  have hpow : |u⁻¹| ^ m ≤ 1 + (u ^ 2)⁻¹ ^ m := by
    rcases le_or_gt |u⁻¹| 1 with hle | hgt
    · exact (pow_le_one₀ (abs_nonneg _) hle).trans (le_add_of_nonneg_right (by positivity))
    · have hm : |u⁻¹| ^ m ≤ |u⁻¹| ^ (2 * m) := pow_le_pow_right₀ hgt.le (by omega)
      rw [pow_mul, sq_abs, inv_pow] at hm; exact hm.trans (le_add_of_nonneg_left zero_le_one)
  calc |u⁻¹| ^ m * flatH u ≤ (1 + (u ^ 2)⁻¹ ^ m) * flatH u :=
        mul_le_mul_of_nonneg_right hpow (flatH_nonneg u)
    _ = flatH u + (u ^ 2)⁻¹ ^ m * flatH u := by ring

private noncomputable def oscTerm (a b : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  if u = 0 then 0 else (a * Real.cos (u⁻¹ ^ 3) + b * Real.sin (u⁻¹ ^ 3)) * u⁻¹ ^ m * flatH u

private lemma tendsto_oscTerm_zero (a b : ℝ) (m : ℕ) : Tendsto (oscTerm a b m) (𝓝 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun u : ℝ ↦ (|a| + |b|) * (|u⁻¹| ^ m * flatH u)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_abs_inv_pow_mul_flatH_zero m).const_mul (|a| + |b|)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) hlim
  by_cases hu : u = 0
  · simp [oscTerm, hu, flatH_zero]
  · simp only [oscTerm, ite_eq_right hu, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (flatH_nonneg u)]
    have htrig : |a * Real.cos (u⁻¹ ^ 3) + b * Real.sin (u⁻¹ ^ 3)| ≤ |a| + |b| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    have hnonneg : 0 ≤ flatH u := flatH_nonneg u
    calc _ ≤ (|a| + |b|) * |u⁻¹| ^ m * flatH u := by gcongr
      _ = (|a| + |b|) * (|u⁻¹| ^ m * flatH u) := by ring

private noncomputable def oscTermList (L : List (ℝ × ℝ × ℕ)) (u : ℝ) : ℝ :=
  (L.map fun t ↦ oscTerm t.1 t.2.1 t.2.2 u).sum

private def derivOscList (L : List (ℝ × ℝ × ℕ)) : List (ℝ × ℝ × ℕ) :=
  L.flatMap fun t ↦ [(-3 * t.2.1, 3 * t.1, t.2.2 + 4),
    (-(t.2.2 : ℝ) * t.1, -(t.2.2 : ℝ) * t.2.1, t.2.2 + 1), (2 * t.1, 2 * t.2.1, t.2.2 + 3)]

private lemma oscTermList_zero (L : List (ℝ × ℝ × ℕ)) : oscTermList L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    unfold oscTermList at ih ⊢; rw [List.map_cons, List.sum_cons, ih, add_zero]; simp [oscTerm]

private lemma tendsto_oscTermList_zero (L : List (ℝ × ℝ × ℕ)) :
    Tendsto (oscTermList L) (𝓝 0) (𝓝 0) := by
  induction L with
  | nil => exact tendsto_const_nhds
  | cons hd tl ih =>
    have hadd :
        Tendsto (fun x ↦ oscTerm hd.1 hd.2.1 hd.2.2 x + oscTermList tl x) (𝓝 0) (𝓝 0) := by
      simpa only [add_zero] using (tendsto_oscTerm_zero hd.1 hd.2.1 hd.2.2).add ih
    exact hadd.congr fun x ↦ by simp [oscTermList]

private lemma hasDerivAt_oscTerm_ne_zero (a b : ℝ) (m : ℕ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (oscTerm a b m)
      (oscTerm (-3 * b) (3 * a) (m + 4) u +
       oscTerm (-(m : ℝ) * a) (-(m : ℝ) * b) (m + 1) u +
       oscTerm (2 * a) (2 * b) (m + 3) u) u := by
  let raw : ℝ → ℝ := fun x ↦
    (a * Real.cos (x⁻¹ ^ 3) + b * Real.sin (x⁻¹ ^ 3)) * x⁻¹ ^ m * Real.exp (-x⁻¹ ^ 2)
  have hev : oscTerm a b m =ᶠ[𝓝 u] raw := by
    filter_upwards [isOpen_ne.mem_nhds hu] with x hx
    simp only [oscTerm, ite_eq_right hx, flatH_eq_exp hx, raw]
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-u⁻¹ ^ 2) u := by
    simpa [inv_pow] using hasDerivAt_inv hu
  have harg3 : HasDerivAt (fun x : ℝ ↦ x⁻¹ ^ 3) (-3 * u⁻¹ ^ 4) u := by
    convert (hinv.pow 3) using 1; ring
  have htrig : HasDerivAt (fun x : ℝ ↦ a * Real.cos (x⁻¹ ^ 3) + b * Real.sin (x⁻¹ ^ 3))
      ((-3 * b * Real.cos (u⁻¹ ^ 3) + 3 * a * Real.sin (u⁻¹ ^ 3)) * u⁻¹ ^ 4) u := by
    convert ((harg3.cos).const_mul a).add ((harg3.sin).const_mul b) using 1; ring
  have hpowm : HasDerivAt (fun x : ℝ ↦ x⁻¹ ^ m) (-(m : ℝ) * u⁻¹ ^ (m + 1)) u := by
    convert (hinv.pow m) using 1; cases m <;> simp [pow_succ]; ring
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x⁻¹ ^ 2))
      (2 * u⁻¹ ^ 3 * Real.exp (-u⁻¹ ^ 2)) u := by
    convert ((hinv.pow 2).neg).exp using 1; norm_num; ring
  refine (((htrig.mul hpowm).mul hexp).congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.mul_apply, oscTerm, ite_eq_right hu, flatH_eq_exp hu]
  rw [show u⁻¹ ^ (m + 4) = u⁻¹ ^ 4 * u⁻¹ ^ m by ring,
    show u⁻¹ ^ (m + 1) = u⁻¹ ^ m * u⁻¹ by ring,
    show u⁻¹ ^ (m + 3) = u⁻¹ ^ m * u⁻¹ ^ 3 by ring]
  ring

private lemma hasDerivAt_oscTermList_ne_zero (L : List (ℝ × ℝ × ℕ)) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (oscTermList L) (oscTermList (derivOscList L) u) u := by
  induction L with
  | nil => exact hasDerivAt_const u (0 : ℝ)
  | cons hd tl ih =>
    refine ((hasDerivAt_oscTerm_ne_zero hd.1 hd.2.1 hd.2.2 hu).add ih).congr_deriv ?_
    simp only [derivOscList, oscTermList, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

private lemma hasDerivAt_oscTermList (L : List (ℝ × ℝ × ℕ)) (u : ℝ) :
    HasDerivAt (oscTermList L) (oscTermList (derivOscList L) u) u := by
  by_cases hu : u = 0
  · subst hu
    have hcont : Continuous (oscTermList L) := continuous_iff_continuousAt.mpr fun x ↦ by
      by_cases hx : x = 0
      · subst hx; rw [ContinuousAt, oscTermList_zero]; exact tendsto_oscTermList_zero L
      · exact (hasDerivAt_oscTermList_ne_zero L hx).continuousAt
    rw [oscTermList_zero, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp (tendsto_oscTermList_zero (derivOscList L)) ε hε)
    refine ⟨δ, hδ_pos, fun t (ht0 : t ≠ 0) htd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at htd
    rw [Real.dist_eq, sub_zero, oscTermList_zero, zero_add, sub_zero, smul_eq_mul, inv_mul_eq_div]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (oscTermList L)
        (oscTermList (derivOscList L)) hlt hcont.continuousOn
        (fun x hx ↦ hasDerivAt_oscTermList_ne_zero L (ne_of_lt hx.2))
      rw [oscTermList_zero, zero_sub, zero_sub] at hslope
      rw [show oscTermList L t / t = oscTermList (derivOscList L) c by
        rw [← neg_div_neg_eq, ← hslope]]
      rw [abs_of_neg hlt] at htd
      simpa [Real.dist_eq] using hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_neg hc.2]; exact (neg_lt_neg hc.1).trans htd)
    · exact absurd rfl ht0
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (oscTermList L)
        (oscTermList (derivOscList L)) hgt hcont.continuousOn
        (fun x hx ↦ hasDerivAt_oscTermList_ne_zero L (ne_of_gt hx.1))
      rw [oscTermList_zero, sub_zero, sub_zero, ← hslope] at *
      rw [abs_of_pos hgt] at htd
      simpa [Real.dist_eq] using hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans htd)
  · exact hasDerivAt_oscTermList_ne_zero L hu

private lemma contDiff_oscTermList :
    ∀ (n : ℕ) (L : List (ℝ × ℝ × ℕ)), ContDiff ℝ (n : ℕ∞ω) (oscTermList L)
  | 0, L => by
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun u ↦ (hasDerivAt_oscTermList L u).continuousAt
  | n + 1, L => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_oscTermList L u).differentiableAt, by simp, ?_⟩
    rw [show deriv (oscTermList L) = oscTermList (derivOscList L) from
      funext fun u ↦ (hasDerivAt_oscTermList L u).deriv]
    exact contDiff_oscTermList n (derivOscList L)

private noncomputable def oscCos (u : ℝ) : ℝ := oscTerm 1 0 0 u
private noncomputable def oscSin (u : ℝ) : ℝ := oscTerm 0 1 0 u

private lemma contDiff_oscCos : ContDiff ℝ ∞ oscCos := by
  rw [show oscCos = oscTermList [(1, 0, 0)] from funext fun u ↦ by simp [oscTermList, oscCos],
    contDiff_infty]
  exact fun n ↦ contDiff_oscTermList n [(1, 0, 0)]

private lemma contDiff_oscSin : ContDiff ℝ ∞ oscSin := by
  rw [show oscSin = oscTermList [(0, 1, 0)] from funext fun u ↦ by simp [oscTermList, oscSin],
    contDiff_infty]
  exact fun n ↦ contDiff_oscTermList n [(0, 1, 0)]

private lemma oscCos_eq {u : ℝ} (hu : u ≠ 0) :
    oscCos u = Real.cos (u⁻¹ ^ 3) * Real.exp (-u⁻¹ ^ 2) := by
  simp [oscCos, oscTerm, ite_eq_right hu, flatH_eq_exp hu]

private lemma oscSin_eq {u : ℝ} (hu : u ≠ 0) :
    oscSin u = Real.sin (u⁻¹ ^ 3) * Real.exp (-u⁻¹ ^ 2) := by
  simp [oscSin, oscTerm, ite_eq_right hu, flatH_eq_exp hu]

private lemma abs_oscCos_le (u : ℝ) : |oscCos u| ≤ flatH u := by
  by_cases hu : u = 0
  · simp [oscCos, oscTerm, hu, flatH_zero]
  · rw [oscCos_eq hu, flatH_eq_exp hu, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma abs_oscSin_le (u : ℝ) : |oscSin u| ≤ flatH u := by
  by_cases hu : u = 0
  · simp [oscSin, oscTerm, hu, flatH_zero]
  · rw [oscSin_eq hu, flatH_eq_exp hu, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)

attribute [irreducible] flatH oscCos oscSin

end OscillatorySmoothness

section PlanePotential

private noncomputable def radCut0 (z : R2) : ℝ := bumpCutoff (‖z‖ - 1 / 4)
private noncomputable def radCut (z : R2) : ℝ := if z = 0 then 0 else radCut0 z / ‖z‖

private noncomputable def spiralPotential2D (z : R2) : ℝ :=
  -(2 * radCut0 z * flatH (‖z‖ - 1 / 4) +
    (z 1 * radCut z) * oscCos (‖z‖ - 1 / 4) - (z 0 * radCut z) * oscSin (‖z‖ - 1 / 4))

private lemma spiralPotential2D_eq_zero_of_eighth_le {z : R2}
    (hu : 1 / 8 ≤ |‖z‖ - 1 / 4|) : spiralPotential2D z = 0 := by
  have hr0 : radCut0 z = 0 := bumpCutoff_eq_zero hu
  have hr : radCut z = 0 := by
    by_cases h0 : z = 0
    · simp [radCut, h0]
    · simp only [radCut, ite_eq_right h0, hr0, zero_div]
  simp [spiralPotential2D, hr0, hr]

private lemma contDiff_spiralPotential2D : ContDiff ℝ ∞ spiralPotential2D := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < 1 / 8
  · have hmem : z ∈ Metric.ball (0 : R2) (1 / 8) := by
      rw [Metric.mem_ball, dist_zero_right]; exact hz
    have hev : spiralPotential2D =ᶠ[𝓝 z] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact spiralPotential2D_eq_zero_of_eighth_le
        ((by linarith : (1 / 8 : ℝ) ≤ -(‖w‖ - 1 / 4)).trans (neg_le_abs _))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · push Not at hz
    have hzne : z ≠ 0 := fun h0 ↦ by subst h0; norm_num at hz
    have hnorm : ContDiffAt ℝ ∞ (fun w : R2 ↦ ‖w‖) z := contDiffAt_id.norm ℝ hzne
    have hu := hnorm.sub (contDiffAt_const (c := (1 / 4 : ℝ)))
    have hrc0 : ContDiffAt ℝ ∞ radCut0 z := contDiff_bumpCutoff.contDiffAt.comp z hu
    have hrc : ContDiffAt ℝ ∞ radCut z := by
      refine (hrc0.mul ((contDiffAt_inv ℝ (norm_ne_zero_iff.mpr hzne)).comp z
        hnorm)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hzne] with w hw
      simp [radCut, ite_eq_right hw, div_eq_mul_inv]
    exact (((contDiffAt_const.mul hrc0).mul (contDiff_flatH.contDiffAt.comp z hu)).add
      (((coordProj 2 1).contDiff.contDiffAt.mul hrc).mul
        (contDiff_oscCos.contDiffAt.comp z hu)) |>.sub
      (((coordProj 2 0).contDiff.contDiffAt.mul hrc).mul
        (contDiff_oscSin.contDiffAt.comp z hu))).neg

private lemma tsupport_spiralPotential2D_subset_closedBall :
    tsupport spiralPotential2D ⊆ Metric.closedBall 0 (3 / 8) := by
  refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hz (spiralPotential2D_eq_zero_of_eighth_le
    ((by linarith : (1 / 8 : ℝ) ≤ ‖z‖ - 1 / 4).trans (le_abs_self _)))

private lemma hasCompactSupport_spiralPotential2D : HasCompactSupport spiralPotential2D :=
  (isCompact_closedBall (0 : R2) (3 / 8)).of_isClosed_subset
    (isClosed_tsupport spiralPotential2D) tsupport_spiralPotential2D_subset_closedBall

private lemma tsupport_spiralPotential2D_subset :
    tsupport spiralPotential2D ⊆ Metric.ball 0 (1 / 2) :=
  tsupport_spiralPotential2D_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))

private lemma gradient_spiralPotential2D_eq_zero_of_norm_eq {z : R2}
    (hz : ‖z‖ = 1 / 4) : gradient spiralPotential2D z = 0 := by
  have hu0 : ‖z‖ - 1 / 4 = 0 := sub_eq_zero.mpr hz
  have hz_val : spiralPotential2D z = 0 := by
    unfold spiralPotential2D; rw [hu0]; simp [flatH_zero, oscCos, oscSin, oscTerm]
  have hfderiv0 : HasFDerivAt spiralPotential2D (0 : R2 →L[ℝ] ℝ) z := by
    rw [hasFDerivAt_iff_tendsto]
    have h0 : Tendsto (fun w : R2 ↦ ‖w - z‖) (𝓝 z) (𝓝 0) := by
      simpa [sub_self] using (continuous_id.sub (continuous_const (y := z))).norm.tendsto z
    have hlim : Tendsto (fun w : R2 ↦
        (4 : ℝ) * (|‖w - z‖⁻¹| * flatH ‖w - z‖)) (𝓝 z) (𝓝 0) := by
      simpa only [Function.comp_apply, pow_one, mul_zero] using
        ((tendsto_abs_inv_pow_mul_flatH_zero 1).comp h0).const_mul 4
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 16)] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [hz_val, zero_apply, sub_zero, sub_zero, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    have habs_u : |‖w‖ - 1 / 4| ≤ ‖w - z‖ := by rw [← hz]; exact abs_norm_sub_norm_le w z
    have hwnorm_pos : 0 < ‖w‖ := by
      have h1 : 1 / 4 - ‖w‖ ≤ |‖w‖ - 1 / 4| :=
        (by ring : 1 / 4 - ‖w‖ = -(‖w‖ - 1 / 4)) ▸ neg_le_abs _
      linarith
    have hrc0 : radCut0 w = 1 := bumpCutoff_eq_one (habs_u.trans hw.le)
    have hrc : radCut w = ‖w‖⁻¹ := by
      simp [radCut, ite_eq_right (norm_ne_zero_iff.mp hwnorm_pos.ne'), hrc0, div_eq_mul_inv]
    have hw_le : ∀ i : Fin 2, |w i * ‖w‖⁻¹| ≤ 1 := fun i ↦ by
      rw [abs_mul, abs_inv, abs_of_pos hwnorm_pos, mul_inv_le_iff₀ hwnorm_pos, one_mul]
      exact PiLp.norm_apply_le w i
    have hpot_le : |spiralPotential2D w| ≤ 4 * flatH (‖w‖ - 1 / 4) := by
      simp only [spiralPotential2D, hrc0, hrc, abs_neg]
      calc _ ≤ |2 * 1 * flatH (‖w‖ - 1 / 4) + w 1 * ‖w‖⁻¹ * oscCos (‖w‖ - 1 / 4)| +
            |w 0 * ‖w‖⁻¹ * oscSin (‖w‖ - 1 / 4)| := abs_sub _ _
        _ ≤ |2 * 1 * flatH (‖w‖ - 1 / 4)| + |w 1 * ‖w‖⁻¹ * oscCos (‖w‖ - 1 / 4)| +
            |w 0 * ‖w‖⁻¹ * oscSin (‖w‖ - 1 / 4)| := by gcongr; exact abs_add_le _ _
        _ = 2 * flatH (‖w‖ - 1 / 4) + |w 1 * ‖w‖⁻¹| * |oscCos (‖w‖ - 1 / 4)| +
            |w 0 * ‖w‖⁻¹| * |oscSin (‖w‖ - 1 / 4)| := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_one,
            abs_of_nonneg (flatH_nonneg _)]
          ring
        _ ≤ 2 * flatH (‖w‖ - 1 / 4) + 1 * flatH (‖w‖ - 1 / 4) + 1 * flatH (‖w‖ - 1 / 4) := by
          gcongr
          · exact hw_le 1
          · exact abs_oscCos_le _
          · exact hw_le 0
          · exact abs_oscSin_le _
        _ = 4 * flatH (‖w‖ - 1 / 4) := by ring
    have hflat_le : flatH (‖w‖ - 1 / 4) ≤ flatH ‖w - z‖ := by
      simp only [flatH]
      exact expNegInvGlue.monotone
        (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using habs_u))
    calc |‖w - z‖⁻¹| * |spiralPotential2D w|
        ≤ |‖w - z‖⁻¹| * (4 * flatH ‖w - z‖) := by
          gcongr; exact hpot_le.trans (mul_le_mul_of_nonneg_left hflat_le (by norm_num))
      _ = 4 * (|‖w - z‖⁻¹| * flatH ‖w - z‖) := by ring
  have hdiff := (contDiff_spiralPotential2D.differentiable (by simp)).differentiableAt (x := z)
  simp [gradient, hdiff.hasFDerivAt.unique hfderiv0]

private noncomputable def unitRad2D (z : R2) : R2 := WithLp.toLp 2 ![z 0 / ‖z‖, z 1 / ‖z‖]

private noncomputable def unitTan2D (z : R2) : R2 :=
  WithLp.toLp 2 ![-(z 1 / ‖z‖), z 0 / ‖z‖]

private noncomputable def sinPhi2D (z : R2) : ℝ :=
  (z 1 / ‖z‖) * Real.cos ((‖z‖ - 1 / 4)⁻¹ ^ 3) - (z 0 / ‖z‖) * Real.sin ((‖z‖ - 1 / 4)⁻¹ ^ 3)

private noncomputable def cosPhi2D (z : R2) : ℝ :=
  (z 0 / ‖z‖) * Real.cos ((‖z‖ - 1 / 4)⁻¹ ^ 3) + (z 1 / ‖z‖) * Real.sin ((‖z‖ - 1 / 4)⁻¹ ^ 3)

private noncomputable def coeffRad2D (z : R2) : ℝ :=
  let u := ‖z‖ - 1 / 4;
  -(Real.exp (-u⁻¹ ^ 2) / u ^ 4) * (3 * cosPhi2D z + 2 * u * (2 + sinPhi2D z))

private noncomputable def coeffTan2D (z : R2) : ℝ :=
  let u := ‖z‖ - 1 / 4;
  -(Real.exp (-u⁻¹ ^ 2) / ‖z‖) * cosPhi2D z

private lemma norm_sq_euclid2 (z : R2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_euclid2 (x y : R2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]

private lemma inner_unitRad2D_self {z : R2} (hz : ‖z‖ ≠ 0) :
    inner ℝ (unitRad2D z) (unitRad2D z) = 1 := by
  rw [inner_euclid2]; simp only [unitRad2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnorm2 := (norm_sq_euclid2 z).symm; field_simp; nlinarith

private lemma inner_unitTan2D_self {z : R2} (hz : ‖z‖ ≠ 0) :
    inner ℝ (unitTan2D z) (unitTan2D z) = 1 := by
  rw [inner_euclid2]; simp only [unitTan2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnorm2 := (norm_sq_euclid2 z).symm; field_simp; nlinarith

private lemma inner_unitRad2D_unitTan2D (z : R2) :
    inner ℝ (unitRad2D z) (unitTan2D z) = 0 := by
  rw [inner_euclid2]; simp only [unitRad2D, unitTan2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma spiralPotential2D_collar_eq {w : R2}
    (hw₁ : 1 / 4 < ‖w‖) (hw₂ : ‖w‖ < 5 / 16) :
    spiralPotential2D w = -Real.exp (-(‖w‖ - 1 / 4)⁻¹ ^ 2) * (2 + sinPhi2D w) := by
  have hw_pos : 0 < ‖w‖ := by linarith
  have hwu_pos : 0 < ‖w‖ - 1 / 4 := by linarith
  have hb1 := bumpCutoff_eq_one (by rw [abs_of_pos hwu_pos]; linarith)
  simp only [spiralPotential2D, radCut0, radCut, hb1,
    ite_eq_right (norm_ne_zero_iff.mp hw_pos.ne'), flatH_eq_exp hwu_pos.ne',
    oscCos_eq hwu_pos.ne', oscSin_eq hwu_pos.ne', sinPhi2D]
  ring

private lemma hasFDerivAt_norm_euclid2 {z : R2} (hz : z ≠ 0) :
    HasFDerivAt (fun w : R2 ↦ ‖w‖) (innerSL ℝ (unitRad2D z)) z := by
  have hsq : HasFDerivAt (fun w : R2 ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z :=
    (((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (real_inner_self_eq_norm_sq w).symm)).congr_fderiv
      (by ext v; simp [real_inner_comm]; ring)
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine (((Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne').comp_hasFDerivAt z
    hsq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
      (Real.sqrt_sq (norm_nonneg w)).symm)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    inner_euclid2, unitRad2D, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [Real.sqrt_sq hpos.le]
  have hr : ‖z‖ ≠ 0 := hpos.ne'
  field_simp

private lemma gradient_spiralPotential2D_collar {z : R2}
    (hz₁ : 1 / 4 < ‖z‖) (hz₂ : ‖z‖ < 5 / 16) :
    gradient spiralPotential2D z = coeffRad2D z • unitRad2D z + coeffTan2D z • unitTan2D z := by
  have hr_pos : 0 < ‖z‖ := by linarith
  have hr_ne : ‖z‖ ≠ 0 := hr_pos.ne'
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp hr_ne
  let u : ℝ := ‖z‖ - 1 / 4
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hr_fderiv := hasFDerivAt_norm_euclid2 hzne
  have huinv : HasFDerivAt (fun w : R2 ↦ (‖w‖ - 1 / 4)⁻¹)
      ((-u⁻¹ ^ 2) • innerSL ℝ (unitRad2D z)) z := by
    refine ((hasDerivAt_inv hu_ne).comp_hasFDerivAt z
      (hr_fderiv.sub_const (1 / 4))).congr_fderiv ?_
    ext v
    dsimp [u]
    simp only [smul_apply, smul_eq_mul, inv_pow]
  have huinv3 : HasFDerivAt (fun w : R2 ↦ (‖w‖ - 1 / 4)⁻¹ ^ 3)
      ((-3 * u⁻¹ ^ 4) • innerSL ℝ (unitRad2D z)) z := by
    refine (huinv.pow 3).congr_fderiv ?_
    ext v
    dsimp [u]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hcos : HasFDerivAt (fun w : R2 ↦ Real.cos ((‖w‖ - 1 / 4)⁻¹ ^ 3))
      ((3 * u⁻¹ ^ 4 * Real.sin (u⁻¹ ^ 3)) • innerSL ℝ (unitRad2D z)) z := by
    refine ((Real.hasDerivAt_cos (u⁻¹ ^ 3)).comp_hasFDerivAt z huinv3).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hsin : HasFDerivAt (fun w : R2 ↦ Real.sin ((‖w‖ - 1 / 4)⁻¹ ^ 3))
      ((-3 * u⁻¹ ^ 4 * Real.cos (u⁻¹ ^ 3)) • innerSL ℝ (unitRad2D z)) z := by
    refine ((Real.hasDerivAt_sin (u⁻¹ ^ 3)).comp_hasFDerivAt z huinv3).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hru : HasFDerivAt (fun w : R2 ↦ ‖w‖⁻¹)
      ((-‖z‖⁻¹ ^ 2) • innerSL ℝ (unitRad2D z)) z := by
    refine ((hasDerivAt_inv hr_ne).comp_hasFDerivAt z hr_fderiv).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, inv_pow]
  have hz_div : ∀ i : Fin 2, HasFDerivAt (fun w : R2 ↦ w i / ‖w‖)
      (‖z‖⁻¹ • coordProj 2 i + (z i * (-‖z‖⁻¹ ^ 2)) • innerSL ℝ (unitRad2D z)) z := fun i ↦
    (((coordProj 2 i).hasFDerivAt.mul hru).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv
      (by ext v; simp only [add_apply, smul_apply, coordProj_apply, smul_eq_mul]; ring)
  have hsinPhi : HasFDerivAt sinPhi2D
      ((3 * u⁻¹ ^ 4 * cosPhi2D z) • innerSL ℝ (unitRad2D z) +
       (cosPhi2D z / ‖z‖) • innerSL ℝ (unitTan2D z)) z := by
    refine (((hz_div 1).mul hcos).sub ((hz_div 0).mul hsin)).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      coordProj_apply, innerSL_apply_apply, inner_euclid2, unitRad2D, unitTan2D, cosPhi2D,
      Matrix.cons_val_zero, Matrix.cons_val_one, u]
    have hnorm2 : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := norm_sq_euclid2 z
    generalize Real.cos ((‖z‖ - 1 / 4)⁻¹ ^ 3) = C
    generalize Real.sin ((‖z‖ - 1 / 4)⁻¹ ^ 3) = S
    generalize (‖z‖ - 1 / 4)⁻¹ ^ 4 = W
    field_simp
    linear_combination (v 1 * C - v 0 * S) * hnorm2
  have hexp : HasFDerivAt (fun w : R2 ↦ Real.exp (-(‖w‖ - 1 / 4)⁻¹ ^ 2))
      ((2 * u⁻¹ ^ 3 * Real.exp (-u⁻¹ ^ 2)) • innerSL ℝ (unitRad2D z)) z := by
    have hpow2 : HasFDerivAt (fun w : R2 ↦ -((‖w‖ - 1 / 4)⁻¹ ^ 2))
        ((2 * u⁻¹ ^ 3) • innerSL ℝ (unitRad2D z)) z := by
      refine (huinv.pow 2).neg.congr_fderiv ?_
      ext v
      dsimp [u]
      simp only [neg_apply, smul_apply, smul_eq_mul]
      ring
    refine ((Real.hasDerivAt_exp (-u⁻¹ ^ 2)).comp_hasFDerivAt z hpow2).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hopen : IsOpen {w : R2 | 1 / 4 < ‖w‖ ∧ ‖w‖ < 5 / 16} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hev : spiralPotential2D =ᶠ[𝓝 z]
      fun w ↦ -Real.exp (-(‖w‖ - 1 / 4)⁻¹ ^ 2) * (2 + sinPhi2D w) := by
    filter_upwards [hopen.mem_nhds ⟨hz₁, hz₂⟩] with w ⟨hw₁, hw₂⟩
    exact spiralPotential2D_collar_eq hw₁ hw₂
  have htot : HasFDerivAt spiralPotential2D
      (innerSL ℝ (coeffRad2D z • unitRad2D z + coeffTan2D z • unitTan2D z)) z := by
    refine ((hexp.neg.mul (hsinPhi.const_add 2)).congr_of_eventuallyEq hev).congr_fderiv ?_
    ext v
    simp only [add_apply, neg_apply, Pi.neg_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      coeffRad2D, coeffTan2D, sinPhi2D, cosPhi2D, u]
    generalize Real.exp (-(‖z‖ - 1 / 4)⁻¹ ^ 2) = E
    generalize Real.cos ((‖z‖ - 1 / 4)⁻¹ ^ 3) = C
    generalize Real.sin ((‖z‖ - 1 / 4)⁻¹ ^ 3) = S
    dsimp [u] at hu_ne
    generalize ‖z‖ = R at hr_ne hu_ne ⊢
    generalize hU_def : R - 1 / 4 = U at hu_ne ⊢
    simp only [inv_pow]
    field_simp
    ring
  exact htot.hasGradientAt.gradient.trans ((InnerProductSpace.toDual ℝ R2).symm_apply_apply _)

end PlanePotential

section PlaneSpiralFlow

private noncomputable def spiralInit2D : R2 :=
  WithLp.toLp 2 ![(11 / 40 : ℝ) * Real.cos ((40 : ℝ) ^ 3 - Real.pi / 2),
                  (11 / 40 : ℝ) * Real.sin ((40 : ℝ) ^ 3 - Real.pi / 2)]

private lemma norm_spiralInit2D : ‖spiralInit2D‖ = 11 / 40 := by
  have hsq : ‖spiralInit2D‖ ^ 2 = (11 / 40 : ℝ) ^ 2 := by
    rw [norm_sq_euclid2]
    simp only [spiralInit2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc _ = (11 / 40 : ℝ) ^ 2 * (Real.cos ((40 : ℝ) ^ 3 - Real.pi / 2) ^ 2 +
            Real.sin ((40 : ℝ) ^ 3 - Real.pi / 2) ^ 2) := by ring
      _ = (11 / 40 : ℝ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg spiralInit2D]

private noncomputable def spiralField2D (z : R2) : R2 :=
  (1 + ‖z‖ ^ 2 / 16) ^ 2 • gradient spiralPotential2D z

private lemma contDiff_spiralField2D : ContDiff ℝ ∞ spiralField2D := by
  have hgrad : ContDiff ℝ ∞ (gradient spiralPotential2D) :=
    (InnerProductSpace.toDual ℝ R2).symm.contDiff.comp
      (contDiff_spiralPotential2D.fderiv_right (by simp))
  have hnormsq : ContDiff ℝ ∞ (fun z : R2 ↦ ‖z‖ ^ 2) :=
    contDiff_iff_contDiffAt.mpr fun z ↦
      (ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id).contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ (real_inner_self_eq_norm_sq w).symm)
  have hdiv : ContDiff ℝ ∞ (fun z : R2 ↦ ‖z‖ ^ 2 / 16) :=
    contDiff_iff_contDiffAt.mpr fun z ↦
      (hnormsq.mul (contDiff_const (c := (1 / 16 : ℝ)))).contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by ring)
  exact ((contDiff_const.add hdiv).pow 2).smul hgrad

private lemma exists_lipschitzWith_spiralField2D : ∃ K : ℝ≥0, LipschitzWith K spiralField2D := by
  have hdiff := contDiff_spiralField2D.differentiable (by simp)
  have hfd_cont := contDiff_spiralField2D.continuous_fderiv (by simp)
  have hzero : ∀ z ∉ Metric.closedBall (0 : R2) (3 / 8),
      fderiv ℝ spiralField2D z = 0 := fun z hz ↦ by
    have hev : spiralField2D =ᶠ[𝓝 z] 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      have hnot : w ∉ tsupport spiralPotential2D :=
        fun hm ↦ hw (tsupport_spiralPotential2D_subset_closedBall hm)
      have hf0 : spiralPotential2D =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isClosed_tsupport spiralPotential2D).isOpen_compl.mem_nhds hnot] with y
          hy
        exact image_eq_zero_of_notMem_tsupport hy
      simp [spiralField2D, gradient, (hf0.hasFDerivAt_iff.mpr (hasFDerivAt_const 0 w)).fderiv]
    exact (hev.hasFDerivAt_iff.mpr (hasFDerivAt_const 0 z)).fderiv
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : R2) (3 / 8)).exists_bound_of_continuousOn
      hfd_cont.norm.continuousOn
  refine ⟨Real.toNNReal (max C 0), lipschitzWith_of_nnNorm_fderiv_le hdiff fun z ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
  by_cases hz : z ∈ Metric.closedBall (0 : R2) (3 / 8)
  · exact (by simpa using hC z hz : ‖fderiv ℝ spiralField2D z‖ ≤ C).trans (le_max_left C 0)
  · rw [hzero z hz, norm_zero]; exact le_max_right C 0

private lemma eq_const_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ∀ t ≥ 0, HasDerivAt g 0 t)
    {c : ℝ} (hg0 : g 0 = c) : ∀ t ≥ 0, g t = c := by
  have hc : ContinuousOn g (Ici 0) := fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hc
    (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hg t (interior_subset ht)).deriv])
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0) hc
    (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hg t (interior_subset ht)).deriv])
  intro t ht
  rw [le_antisymm (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)
    (hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht), hg0]

private lemma no_right_crossing_of_deriv_neg {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf0 : f 0 ≤ 0) (hderiv : ∀ s ≥ 0, f s = 0 → ∃ d < 0, HasDerivAt f d s) :
    ∀ t ≥ 0, f t ≤ 0 := by
  intro t ht
  by_contra hpos
  push Not at hpos
  let E : Set ℝ := {s ∈ Icc 0 t | f s ≤ 0}
  have hE_ne : E.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hf0⟩
  have hE_bdd : BddAbove E := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hE_closed : IsClosed E := by
    rw [show E = Icc 0 t ∩ (Icc 0 t ∩ f ⁻¹' Iic 0) by ext s; simp [E]]
    exact isClosed_Icc.inter
      ((hf_cont.mono fun s (hs : s ∈ Icc 0 t) ↦ hs.1).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic)
  set s₀ : ℝ := sSup E
  have hs₀_mem : s₀ ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
  have hs₀_lt : s₀ < t := by
    rcases eq_or_lt_of_le hs₀_mem.1.2 with heq | hlt
    · rw [heq] at hs₀_mem; linarith [hs₀_mem.2]
    · exact hlt
  have hgt_right : ∀ s ∈ Ioo s₀ t, 0 < f s := fun s hs ↦ by
    by_contra hle
    push Not at hle
    exact not_lt.mpr (le_csSup hE_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hle⟩) hs.1
  have hge0 : 0 ≤ f s₀ := by
    have hnhds : ∀ᶠ s in 𝓝[>] s₀, 0 ≤ f s := by
      filter_upwards [Ioo_mem_nhdsGT hs₀_lt] with s hs; exact (hgt_right s hs).le
    exact ge_of_tendsto ((hf_cont s₀ hs₀_mem.1.1).tendsto.mono_left
      (nhdsWithin_mono s₀ fun s (hs : s ∈ Ioi s₀) ↦ hs₀_mem.1.1.trans hs.le)) hnhds
  obtain ⟨d, hd_neg, hfd⟩ := hderiv s₀ hs₀_mem.1.1 (le_antisymm hs₀_mem.2 hge0)
  obtain ⟨h, hh_slope, hh_pos, hh_lt⟩ :=
    (((tendsto_order.mp hfd.tendsto_slope_zero_right).2 0 hd_neg).and
      (Ioo_mem_nhdsGT (sub_pos.mpr hs₀_lt))).exists
  rw [le_antisymm hs₀_mem.2 hge0, sub_zero, smul_eq_mul] at hh_slope
  have hinv_pos : 0 < h⁻¹ := inv_pos.mpr hh_pos
  have hlt0 : f (s₀ + h) < 0 := by nlinarith
  linarith [hgt_right (s₀ + h) ⟨by linarith, by linarith⟩]

private lemma spiralFlow2D_norm_bounds {z : ℝ → R2}
    (hz0 : z 0 = spiralInit2D) (hz_sol : ∀ t : ℝ, HasDerivAt z (spiralField2D (z t)) t) :
    (∀ t : ℝ, 1 / 4 < ‖z t‖) ∧ (∀ t ≥ 0, ‖z t‖ < 3 / 10) := by
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_sol t).continuousAt
  obtain ⟨K, hK⟩ := exists_lipschitzWith_spiralField2D
  have hlower : ∀ t : ℝ, 1 / 4 < ‖z t‖ := fun t ↦ by
    by_contra hle
    push Not at hle
    have h0_gt : 1 / 4 < ‖z 0‖ := by rw [hz0, norm_spiralInit2D]; norm_num
    obtain ⟨t₁, _, ht₁⟩ : ∃ t₁, t₁ ∈ (if 0 ≤ t then Icc 0 t else Icc t 0) ∧ ‖z t₁‖ = 1 / 4 := by
      split_ifs with ht
      · exact intermediate_value_Icc' ht hz_cont.norm.continuousOn ⟨hle, h0_gt.le⟩
      · exact intermediate_value_Icc (not_le.mp ht).le hz_cont.norm.continuousOn ⟨hle, h0_gt.le⟩
    have hfield0 : spiralField2D (z t₁) = 0 := by
      simp [spiralField2D, gradient_spiralPotential2D_eq_zero_of_norm_eq ht₁]
    obtain ⟨w, _, hw_uniq⟩ := exists_unique_integralCurve_of_lipschitz hK (z t₁)
    have hc1 : (fun _ : ℝ ↦ z t₁) = w :=
      hw_uniq _ ⟨rfl, fun s ↦ by simpa [hfield0] using hasDerivAt_const s (z t₁)⟩
    have hc2 : (fun s : ℝ ↦ z (s + t₁)) = w := hw_uniq _ ⟨by simp, fun s ↦ by
      have hadd : HasDerivAt (fun x : ℝ ↦ x + t₁) 1 s := by
        simpa using (hasDerivAt_id s).add_const t₁
      simpa [Function.comp_def] using (hz_sol (s + t₁)).scomp s hadd⟩
    have h0_eq : z t₁ = z 0 := by simpa using congrFun (hc1.trans hc2.symm) (-t₁)
    rw [← h0_eq, ht₁] at h0_gt; norm_num at h0_gt
  have hdiff_pot := contDiff_spiralPotential2D.differentiable (by simp)
  have hpot_mono : MonotoneOn (fun t : ℝ ↦ spiralPotential2D (z t)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (hdiff_pot.continuous.comp hz_cont).continuousOn
      (fun t _ ↦ ((hdiff_pot.differentiableAt (x := z t)).hasFDerivAt.comp_hasDerivAt t
        (hz_sol t)).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    have hd := (hdiff_pot.differentiableAt (x := z t)).hasFDerivAt.comp_hasDerivAt t (hz_sol t)
    change 0 ≤ deriv (spiralPotential2D ∘ z) t; rw [hd.deriv]
    have hfg : fderiv ℝ spiralPotential2D (z t) (gradient spiralPotential2D (z t)) =
        inner ℝ (gradient spiralPotential2D (z t)) (gradient spiralPotential2D (z t)) :=
      InnerProductSpace.toDual_symm_apply.symm
    dsimp only [Function.comp_apply, spiralField2D]
    rw [map_smul, smul_eq_mul, hfg, real_inner_self_eq_norm_sq]; positivity
  have hV0 : spiralPotential2D (z 0) = -Real.exp (-1600) := by
    rw [hz0, spiralPotential2D_collar_eq (by rw [norm_spiralInit2D]; norm_num)
      (by rw [norm_spiralInit2D]; norm_num)]
    simp only [sinPhi2D, norm_spiralInit2D]
    dsimp [spiralInit2D]
    rw [show (11 / 40 : ℝ) - 1 / 4 = 1 / 40 by norm_num,
      show ((1 / 40 : ℝ)⁻¹ ^ 3) = (40 : ℝ) ^ 3 by norm_num,
      show -((1 / 40 : ℝ)⁻¹ ^ 2) = (-1600 : ℝ) by norm_num]
    have hdiv : ∀ x : ℝ, (11 / 40 : ℝ) * x / (11 / 40) = x := fun x ↦ by ring
    rw [hdiv, hdiv, ← Real.sin_sub,
      show (40 : ℝ) ^ 3 - Real.pi / 2 - (40 : ℝ) ^ 3 = -(Real.pi / 2) by ring,
      Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hupper : ∀ t ≥ 0, ‖z t‖ < 3 / 10 := fun t ht ↦ by
    by_contra hge
    push Not at hge
    obtain ⟨t₂, ht₂_mem, ht₂⟩ := intermediate_value_Icc ht hz_cont.norm.continuousOn
      ⟨(by rw [hz0, norm_spiralInit2D]; norm_num : ‖z 0‖ ≤ 3 / 10), hge⟩
    have hmono := hpot_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht₂_mem.1) ht₂_mem.1
    set w := z t₂
    have hw_norm : ‖w‖ = 3 / 10 := ht₂
    have hVw : spiralPotential2D w ≤ -Real.exp (-400) := by
      rw [spiralPotential2D_collar_eq (by rw [hw_norm]; norm_num) (by rw [hw_norm]; norm_num),
        show -((‖w‖ - 1 / 4)⁻¹ ^ 2) = (-400 : ℝ) by rw [hw_norm]; norm_num]
      have hsin_bound : |sinPhi2D w| ≤ 1 := by
        let v_trig : R2 := WithLp.toLp 2
          ![-(Real.sin ((‖w‖ - 1 / 4)⁻¹ ^ 3)), Real.cos ((‖w‖ - 1 / 4)⁻¹ ^ 3)]
        have hv_norm : ‖v_trig‖ = 1 := by
          have hsq : ‖v_trig‖ ^ 2 = 1 := by
            rw [norm_sq_euclid2]
            simp only [v_trig, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
            rw [add_comm, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg v_trig]
        have hcs : |w 1 * Real.cos ((‖w‖ - 1 / 4)⁻¹ ^ 3) -
            w 0 * Real.sin ((‖w‖ - 1 / 4)⁻¹ ^ 3)| ≤ ‖w‖ := by
          have hinner : inner ℝ w v_trig = w 1 * Real.cos ((‖w‖ - 1 / 4)⁻¹ ^ 3) -
              w 0 * Real.sin ((‖w‖ - 1 / 4)⁻¹ ^ 3) := by
            rw [inner_euclid2]; simp only [v_trig, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
          rw [← hinner]; simpa [hv_norm] using abs_real_inner_le_norm w v_trig
        rw [show sinPhi2D w = (w 1 * Real.cos ((‖w‖ - 1 / 4)⁻¹ ^ 3) -
            w 0 * Real.sin ((‖w‖ - 1 / 4)⁻¹ ^ 3)) / ‖w‖ by simp only [sinPhi2D]; ring,
          abs_div, abs_of_pos (by linarith : 0 < ‖w‖)]
        exact (div_le_one (by linarith)).mpr hcs
      have h2_ge : 1 ≤ 2 + sinPhi2D w := by linarith [(abs_le.mp hsin_bound).1]
      nlinarith [Real.exp_pos (-400)]
    have hexp_lt : Real.exp (-1600) < Real.exp (-400) := Real.exp_lt_exp.mpr (by norm_num)
    linarith [hV0, hVw, hmono]
  exact ⟨hlower, hupper⟩

private noncomputable def spiralAngle2D (z : ℝ → R2) (t : ℝ) : ℝ :=
  ((40 : ℝ) ^ 3 - Real.pi / 2) +
    ∫ s in (0 : ℝ)..t, (1 + ‖z s‖ ^ 2 / 16) ^ 2 * (coeffTan2D (z s) / ‖z s‖)

private noncomputable def spiralPhase2D (z : ℝ → R2) (t : ℝ) : ℝ :=
  spiralAngle2D z t - (‖z t‖ - 1 / 4)⁻¹ ^ 3

private lemma hasDerivAt_spiralNorm_and_angle {z : ℝ → R2}
    (hz0 : z 0 = spiralInit2D) (hz_sol : ∀ t : ℝ, HasDerivAt z (spiralField2D (z t)) t) :
    (∀ t ≥ 0, HasDerivAt (fun s ↦ ‖z s‖) ((1 + ‖z t‖ ^ 2 / 16) ^ 2 * coeffRad2D (z t)) t) ∧
    (∀ t : ℝ, HasDerivAt (spiralAngle2D z)
      ((1 + ‖z t‖ ^ 2 / 16) ^ 2 * (coeffTan2D (z t) / ‖z t‖)) t) := by
  obtain ⟨hlower, hupper⟩ := spiralFlow2D_norm_bounds hz0 hz_sol
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_sol t).continuousAt
  refine ⟨fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have hzne : z t ≠ 0 := norm_ne_zero_iff.mp (by linarith [hlower t])
    refine ((hasFDerivAt_norm_euclid2 hzne).comp_hasDerivAt t (hz_sol t)).congr_deriv ?_
    have hgrad := gradient_spiralPotential2D_collar (hlower t) (by linarith [hupper t ht])
    simp only [innerSL_apply_apply, spiralField2D, hgrad, inner_smul_right, inner_add_right,
      inner_unitRad2D_self (by linarith [hlower t] : ‖z t‖ ≠ 0), inner_unitRad2D_unitTan2D]
    ring
  · have hr_cont : Continuous (fun s ↦ ‖z s‖) := hz_cont.norm
    have hu_cont : Continuous (fun s ↦ ‖z s‖ - 1 / 4) := hr_cont.sub continuous_const
    have hr_ne : ∀ s : ℝ, ‖z s‖ ≠ 0 := fun s ↦ by linarith [hlower s]
    have hu_ne : ∀ s : ℝ, ‖z s‖ - 1 / 4 ≠ 0 := fun s ↦ by linarith [hlower s]
    have hcos_cont : Continuous (fun s ↦ cosPhi2D (z s)) := by
      unfold cosPhi2D
      have hinv3 := (hu_cont.inv₀ hu_ne).pow 3
      exact (((coordProj 2 0).continuous.comp hz_cont).div hr_cont hr_ne |>.mul
        (Real.continuous_cos.comp hinv3)).add
        (((coordProj 2 1).continuous.comp hz_cont).div hr_cont hr_ne |>.mul
          (Real.continuous_sin.comp hinv3))
    have haθ_cont : Continuous (fun s ↦ (1 + ‖z s‖ ^ 2 / 16) ^ 2 * (coeffTan2D (z s) / ‖z s‖)) := by
      unfold coeffTan2D
      have hexp_cont : Continuous fun s ↦ Real.exp (-(‖z s‖ - 1 / 4)⁻¹ ^ 2) :=
        Real.continuous_exp.comp (((hu_cont.inv₀ hu_ne).pow 2).neg)
      exact ((continuous_const.add ((hr_cont.pow 2).div_const 16)).pow 2).mul
        (((hexp_cont.div hr_cont hr_ne).neg.mul hcos_cont).div hr_cont hr_ne)
    exact (intervalIntegral.integral_hasDerivAt_right (haθ_cont.intervalIntegrable 0 t)
      haθ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter haθ_cont.continuousAt).const_add _

private lemma spiralFlow2D_polar_and_wedge {z : ℝ → R2}
    (hz0 : z 0 = spiralInit2D) (hz_sol : ∀ t : ℝ, HasDerivAt z (spiralField2D (z t)) t) :
    Continuous (spiralAngle2D z) ∧ ∀ t ≥ 0,
      z t 0 = ‖z t‖ * Real.cos (spiralAngle2D z t) ∧
      z t 1 = ‖z t‖ * Real.sin (spiralAngle2D z t) ∧
      -Real.pi / 2 - (‖z t‖ - 1 / 4) ≤ spiralPhase2D z t ∧ spiralPhase2D z t ≤ -Real.pi / 2 := by
  obtain ⟨hlower, hupper⟩ := spiralFlow2D_norm_bounds hz0 hz_sol
  obtain ⟨hr_deriv, hθ_deriv⟩ := hasDerivAt_spiralNorm_and_angle hz0 hz_sol
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_sol t).continuousAt
  let r : ℝ → ℝ := fun t ↦ ‖z t‖
  let u : ℝ → ℝ := fun t ↦ r t - 1 / 4
  let c : ℝ → ℝ := fun t ↦ (1 + r t ^ 2 / 16) ^ 2
  let ar : ℝ → ℝ := fun t ↦ coeffRad2D (z t)
  let aθ : ℝ → ℝ := fun t ↦ coeffTan2D (z t)
  let θ := spiralAngle2D z
  let φ := spiralPhase2D z
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t ↦ by dsimp [r]; linarith [hlower t]
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ by dsimp [u, r]; linarith [hlower t]
  have hu_deriv : ∀ t ≥ 0, HasDerivAt u (c t * ar t) t :=
    fun t ht ↦ (hr_deriv t ht).sub_const (1 / 4)
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv t).continuousAt
  have hpolar : ∀ t ≥ 0, z t 0 = r t * Real.cos (θ t) ∧ z t 1 = r t * Real.sin (θ t) := by
    let xθ : ℝ → ℝ := fun t ↦ (-z t 0 * Real.sin (θ t) + z t 1 * Real.cos (θ t)) / r t
    let xr : ℝ → ℝ := fun t ↦ (z t 0 * Real.cos (θ t) + z t 1 * Real.sin (θ t)) / r t
    have hz0_d : ∀ t ≥ 0, HasDerivAt (fun s ↦ z s 0)
        (c t * (ar t * (z t 0 / r t) + aθ t * -(z t 1 / r t))) t := fun t ht ↦ by
      have hgrad := gradient_spiralPotential2D_collar (hlower t) (by linarith [hupper t ht])
      refine ((coordProj 2 0).hasFDerivAt.comp_hasDerivAt t (hz_sol t)).congr_deriv ?_
      simp only [coordProj_apply, spiralField2D, hgrad, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, unitRad2D, unitTan2D, Matrix.cons_val_zero, c, ar, aθ, r]
    have hz1_d : ∀ t ≥ 0, HasDerivAt (fun s ↦ z s 1)
        (c t * (ar t * (z t 1 / r t) + aθ t * (z t 0 / r t))) t := fun t ht ↦ by
      have hgrad := gradient_spiralPotential2D_collar (hlower t) (by linarith [hupper t ht])
      refine ((coordProj 2 1).hasFDerivAt.comp_hasDerivAt t (hz_sol t)).congr_deriv ?_
      simp only [coordProj_apply, spiralField2D, hgrad, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, unitRad2D, unitTan2D, Matrix.cons_val_zero, Matrix.cons_val_one, c, ar, aθ, r]
    have hxθ_d : ∀ t ≥ 0, HasDerivAt xθ 0 t := fun t ht ↦ by
      refine ((((hz0_d t ht).neg.mul ((hθ_deriv t).sin)).add
        ((hz1_d t ht).mul ((hθ_deriv t).cos))).div (hr_deriv t ht) (hr_pos t).ne').congr_deriv ?_
      have hrne := (hr_pos t).ne'
      dsimp [c, ar, aθ, r, θ] at hrne ⊢
      field_simp [hrne]
      ring
    have hxr_d : ∀ t ≥ 0, HasDerivAt xr 0 t := fun t ht ↦ by
      refine ((((hz0_d t ht).mul ((hθ_deriv t).cos)).add
        ((hz1_d t ht).mul ((hθ_deriv t).sin))).div (hr_deriv t ht) (hr_pos t).ne').congr_deriv ?_
      have hrne := (hr_pos t).ne'
      dsimp [c, ar, aθ, r, θ] at hrne ⊢
      field_simp [hrne]
      ring
    have hxθ_const := eq_const_of_hasDerivAt_zero hxθ_d (c := 0) (by
      simp only [xθ, θ, spiralAngle2D, intervalIntegral.integral_same, add_zero, hz0,
        spiralInit2D, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring)
    have hxr_const := eq_const_of_hasDerivAt_zero hxr_d (c := 1) (by
      simp only [xr, θ, spiralAngle2D, intervalIntegral.integral_same, add_zero, hz0, r,
        norm_spiralInit2D]
      simp only [spiralInit2D, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc _ = ((11 / 40 : ℝ) * (Real.cos ((40 : ℝ) ^ 3 - Real.pi / 2) ^ 2 +
              Real.sin ((40 : ℝ) ^ 3 - Real.pi / 2) ^ 2)) / (11 / 40) := by ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq]; norm_num)
    intro t ht
    have hrne := (hr_pos t).ne'
    dsimp [r] at hrne ⊢
    have h1 : -z t 0 * Real.sin (θ t) + z t 1 * Real.cos (θ t) = 0 :=
      (div_eq_zero_iff.mp (hxθ_const t ht)).resolve_right hrne
    have h2 : z t 0 * Real.cos (θ t) + z t 1 * Real.sin (θ t) = ‖z t‖ :=
      (div_eq_one_iff_eq hrne).mp (hxr_const t ht)
    have hcs := Real.cos_sq_add_sin_sq (θ t)
    exact ⟨by linear_combination Real.cos (θ t) * h2 - Real.sin (θ t) * h1 - z t 0 * hcs,
           by linear_combination Real.sin (θ t) * h2 + Real.cos (θ t) * h1 - z t 1 * hcs⟩
  have hsin_cos_phi : ∀ t ≥ 0,
      sinPhi2D (z t) = Real.sin (φ t) ∧ cosPhi2D (z t) = Real.cos (φ t) := fun t ht ↦ by
    obtain ⟨hz0_eq, hz1_eq⟩ := hpolar t ht
    have hrne := (hr_pos t).ne'
    have h0div : z t 0 / r t = Real.cos (θ t) := by rw [hz0_eq]; exact mul_div_cancel_left₀ _ hrne
    have h1div : z t 1 / r t = Real.sin (θ t) := by rw [hz1_eq]; exact mul_div_cancel_left₀ _ hrne
    exact ⟨by simp only [sinPhi2D, φ, spiralPhase2D, θ, r, h0div, h1div, (Real.sin_sub _ _).symm],
           by simp only [cosPhi2D, φ, spiralPhase2D, θ, r, h0div, h1div, (Real.cos_sub _ _).symm]⟩
  have hφ_deriv : ∀ t ≥ 0, HasDerivAt φ
      (-c t * (Real.exp (-(u t)⁻¹ ^ 2) / u t ^ 8) *
        (3 * (3 * Real.cos (φ t) + 2 * u t * (2 + Real.sin (φ t))) +
          (u t ^ 8 / r t ^ 2) * Real.cos (φ t))) t := fun t ht ↦ by
    have hune := (hu_pos t).ne'
    have hrne := (hr_pos t).ne'
    have huinv : HasDerivAt (fun s ↦ (u s)⁻¹) (-(u t)⁻¹ ^ 2 * (c t * ar t)) t :=
      ((hasDerivAt_inv hune).comp t (hu_deriv t ht)).congr_deriv (by rw [inv_pow])
    have huinv3 : HasDerivAt (fun s ↦ (u s)⁻¹ ^ 3) (-3 * (u t)⁻¹ ^ 4 * (c t * ar t)) t := by
      convert (huinv.pow 3) using 1; ring
    refine ((hθ_deriv t).sub huinv3).congr_deriv ?_
    obtain ⟨hsφ, hcφ⟩ := hsin_cos_phi t ht
    simp only [ar, coeffRad2D, coeffTan2D, c, r, u]; rw [hsφ, hcφ]
    generalize Real.exp (-(‖z t‖ - 1 / 4)⁻¹ ^ 2) = E
    generalize Real.cos (φ t) = C
    generalize Real.sin (φ t) = S
    dsimp [u, r] at hune hrne
    generalize ‖z t‖ = R at hune hrne ⊢
    generalize hU_def : R - 1 / 4 = U at hune ⊢
    simp only [inv_pow]
    field_simp
    ring
  have hφ_cont : Continuous φ :=
    hθ_cont.sub (((hz_cont.norm.sub continuous_const).inv₀ (fun t ↦ (hu_pos t).ne')).pow 3)
  have hφ_upper : ∀ t ≥ 0, φ t ≤ -Real.pi / 2 := by
    have h1 := no_right_crossing_of_deriv_neg (f := fun t ↦ φ t + Real.pi / 2)
      (hφ_cont.add continuous_const).continuousOn
      (by simp [φ, spiralPhase2D, spiralAngle2D, hz0, norm_spiralInit2D]; norm_num)
      fun s hs hfs0 ↦ by
        have hφs : φ s = -Real.pi / 2 := by linarith
        refine ⟨_, ?_, (hφ_deriv s hs).add_const (Real.pi / 2)⟩
        rw [hφs, neg_div, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
        have hc_pos : 0 < c s := by dsimp [c]; positivity
        have hexp_pos : 0 < Real.exp (-(u s)⁻¹ ^ 2) := Real.exp_pos _
        have hu8_pos : 0 < u s ^ 8 := pow_pos (hu_pos s) 8
        have hus : 0 < u s := hu_pos s
        rw [show 3 * (3 * 0 + 2 * u s * (2 + -1)) + u s ^ 8 / r s ^ 2 * 0 = 6 * u s by ring]
        have hprod_pos : 0 < c s * (Real.exp (-(u s)⁻¹ ^ 2) / u s ^ 8) * (6 * u s) := by
          positivity
        linarith
    exact fun t ht ↦ by linarith [h1 t ht]
  have hφ_lower : ∀ t ≥ 0, -Real.pi / 2 - u t ≤ φ t := by
    have h2 := no_right_crossing_of_deriv_neg (f := fun t ↦ -Real.pi / 2 - u t - φ t)
      ((continuous_const.sub (hz_cont.norm.sub continuous_const)).sub hφ_cont).continuousOn
      (by simp [φ, spiralPhase2D, spiralAngle2D, u, r, hz0, norm_spiralInit2D]; linarith)
      fun s hs hfs0 ↦ by
        have hφs : φ s = -Real.pi / 2 - u s := by linarith
        have hus : 0 < u s := hu_pos s
        have hrs : 0 < r s := hr_pos s
        have hus_lt : u s < 1 / 20 := by dsimp [u, r]; linarith [hupper s hs]
        have hcos_eq : Real.cos (φ s) = -Real.sin (u s) := by
          rw [hφs, show -Real.pi / 2 - u s = -(Real.pi / 2 + u s) by ring,
            Real.cos_neg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
          ring
        have hsin_eq : Real.sin (φ s) = -Real.cos (u s) := by
          rw [hφs, show -Real.pi / 2 - u s = -(Real.pi / 2 + u s) by ring,
            Real.sin_neg, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
          ring
        have hsin_ub : Real.sin (u s) ≤ u s := (Real.sin_lt hus).le
        have hsin_lb : (99 / 100 : ℝ) * u s ≤ Real.sin (u s) := by
          have hgt := Real.sin_gt_sub_cube hus
          have hu2 : u s ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (u s)]
        have hcos_lb : (99 / 100 : ℝ) ≤ Real.cos (u s) := by
          have hcos_pos : 0 ≤ Real.cos (u s) := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
          have hsq := Real.cos_sq_add_sin_sq (u s); nlinarith
        have hS_neg : 3 * Real.cos (φ s) + 2 * u s * (2 + Real.sin (φ s)) ≤
            -(19 / 20 : ℝ) * u s := by rw [hcos_eq, hsin_eq]; nlinarith
        have hcos_neg : Real.cos (φ s) < 0 := by rw [hcos_eq]; linarith
        have hc_pos : 0 < c s := by dsimp [c]; positivity
        have hexp_pos : 0 < Real.exp (-(u s)⁻¹ ^ 2) := Real.exp_pos _
        have hu8_pos : 0 < u s ^ 8 := pow_pos hus 8
        have hu4_pos : 0 < u s ^ 4 := pow_pos hus 4
        have hr2_pos : 0 < r s ^ 2 := pow_pos hrs 2
        have hφd_pos : 0 < -c s * (Real.exp (-(u s)⁻¹ ^ 2) / u s ^ 8) *
            (3 * (3 * Real.cos (φ s) + 2 * u s * (2 + Real.sin (φ s))) +
              (u s ^ 8 / r s ^ 2) * Real.cos (φ s)) := by
          have hterm2 := mul_neg_of_pos_of_neg (div_pos hu8_pos hr2_pos) hcos_neg
          have hpref : 0 < c s * (Real.exp (-(u s)⁻¹ ^ 2) / u s ^ 8) := by positivity
          nlinarith
        have hud_pos : 0 < c s * ar s := by
          obtain ⟨hsφ, hcφ⟩ := hsin_cos_phi s hs; simp only [ar, coeffRad2D]; rw [hsφ, hcφ]
          have hpref : 0 < Real.exp (-(u s)⁻¹ ^ 2) / u s ^ 4 := div_pos hexp_pos hu4_pos
          dsimp [u, r] at hS_neg hpref hus
          exact mul_pos hc_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hpref) (by linarith))
        refine ⟨_, by linarith,
          ((hasDerivAt_const s (-Real.pi / 2)).sub (hu_deriv s hs)).sub (hφ_deriv s hs)⟩
    exact fun t ht ↦ by linarith [h2 t ht]
  exact ⟨hθ_cont, fun t ht ↦ ⟨(hpolar t ht).1, (hpolar t ht).2, hφ_lower t ht, hφ_upper t ht⟩⟩

private lemma spiralFlow2D_tendsto_angle_atTop {z : ℝ → R2}
    (hz0 : z 0 = spiralInit2D) (hz_sol : ∀ t : ℝ, HasDerivAt z (spiralField2D (z t)) t) :
    Tendsto (spiralAngle2D z) atTop atTop := by
  obtain ⟨hlower, hupper⟩ := spiralFlow2D_norm_bounds hz0 hz_sol
  obtain ⟨hr_deriv, _⟩ := hasDerivAt_spiralNorm_and_angle hz0 hz_sol
  obtain ⟨_, hpolar⟩ := spiralFlow2D_polar_and_wedge hz0 hz_sol
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_sol t).continuousAt
  let r : ℝ → ℝ := fun t ↦ ‖z t‖
  let u : ℝ → ℝ := fun t ↦ r t - 1 / 4
  let c : ℝ → ℝ := fun t ↦ (1 + r t ^ 2 / 16) ^ 2
  let ar : ℝ → ℝ := fun t ↦ coeffRad2D (z t)
  let aθ : ℝ → ℝ := fun t ↦ coeffTan2D (z t)
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t ↦ by dsimp [r]; linarith [hlower t]
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ by dsimp [u, r]; linarith [hlower t]
  have hsin_cos_phi : ∀ t ≥ 0,
      sinPhi2D (z t) = Real.sin (spiralPhase2D z t) ∧
        cosPhi2D (z t) = Real.cos (spiralPhase2D z t) := fun t ht ↦ by
    obtain ⟨hz0_eq, hz1_eq, _, _⟩ := hpolar t ht
    have hrne := (hr_pos t).ne'
    have h0div : z t 0 / r t = Real.cos (spiralAngle2D z t) := by
      rw [hz0_eq]; exact mul_div_cancel_left₀ _ hrne
    have h1div : z t 1 / r t = Real.sin (spiralAngle2D z t) := by
      rw [hz1_eq]; exact mul_div_cancel_left₀ _ hrne
    exact ⟨by simp only [sinPhi2D, spiralPhase2D, r, h0div, h1div, (Real.sin_sub _ _).symm],
           by simp only [cosPhi2D, spiralPhase2D, r, h0div, h1div, (Real.cos_sub _ _).symm]⟩
  have hgrad_lb : ∀ {ε' : ℝ}, 0 < ε' → ε' ≤ 1 / 20 →
      ∃ δ > 0, ∀ t ≥ 0, ε' ≤ u t → δ ≤ ‖gradient spiralPotential2D (z t)‖ ^ 2 := by
    intro ε' hε'_pos hε'_le
    let δ₁ : ℝ := (Real.exp (-ε'⁻¹ ^ 2) / (3 / 10) * ((99 / 100) * ε' ^ 2)) ^ 2
    let δ₂ : ℝ := (Real.exp (-ε'⁻¹ ^ 2) / (1 / 20) ^ 4 * ((37 / 20) * ε')) ^ 2
    refine ⟨min δ₁ δ₂, lt_min (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)),
      fun t ht hε't ↦ ?_⟩
    have hgrad := gradient_spiralPotential2D_collar (hlower t) (by linarith [hupper t ht])
    have hnorm_sq : ‖gradient spiralPotential2D (z t)‖ ^ 2 = ar t ^ 2 + aθ t ^ 2 := by
      rw [hgrad, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, inner_unitRad2D_self (hr_pos t).ne',
        inner_unitTan2D_self (hr_pos t).ne', real_inner_comm (unitRad2D (z t)),
        inner_unitRad2D_unitTan2D]
      dsimp [ar, aθ]
      ring
    rw [hnorm_sq]
    obtain ⟨hsφ, hcφ⟩ := hsin_cos_phi t ht
    obtain ⟨_, _, hφ_lb, hφ_ub⟩ := hpolar t ht
    have hus : 0 < u t := hu_pos t
    have hrs_pos : 0 < r t := hr_pos t
    have hus_lt : u t < 1 / 20 := by dsimp [u, r]; linarith [hupper t ht]
    have hrs_lt : r t < 3 / 10 := hupper t ht
    have hexp_ge : Real.exp (-ε'⁻¹ ^ 2) ≤ Real.exp (-(u t)⁻¹ ^ 2) := by
      refine Real.exp_le_exp.mpr (neg_le_neg (sq_le_sq.mpr ?_))
      rw [abs_of_pos (inv_pos.mpr hus), abs_of_pos (inv_pos.mpr hε'_pos)]
      exact inv_anti₀ hε'_pos hε't
    set α : ℝ := -Real.pi / 2 - spiralPhase2D z t
    have hα_nonneg : 0 ≤ α := by dsimp [α]; linarith
    have hα_le : α ≤ u t := by dsimp [α, u, r]; linarith
    have hcos_α : Real.cos (spiralPhase2D z t) = -Real.sin α := by
      rw [show spiralPhase2D z t = -(Real.pi / 2 + α) by dsimp [α]; ring,
        Real.cos_neg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    have hsin_α : Real.sin (spiralPhase2D z t) = -Real.cos α := by
      rw [show spiralPhase2D z t = -(Real.pi / 2 + α) by dsimp [α]; ring,
        Real.sin_neg, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    rcases le_or_gt (u t ^ 2) α with hcase | hcase
    · have hα_pos : 0 < α := lt_of_lt_of_le (sq_pos_of_pos hus) hcase
      have hα_lt : α < 1 / 20 := lt_of_le_of_lt hα_le hus_lt
      have hsin_lb : (99 / 100 : ℝ) * ε' ^ 2 ≤ Real.sin α := by
        have hgt := Real.sin_gt_sub_cube hα_pos
        have hα2 : α ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith
        have h1 : (99 / 100 : ℝ) * α ≤ Real.sin α := by nlinarith [sq_nonneg α]
        have h2 : ε' ^ 2 ≤ α :=
          (sq_le_sq.mpr (by rw [abs_of_pos hε'_pos, abs_of_pos hus]; exact hε't)).trans hcase
        linarith
      have hsin_pos : 0 < Real.sin α := lt_of_lt_of_le (by positivity) hsin_lb
      have haθ_ge : Real.exp (-ε'⁻¹ ^ 2) / (3 / 10) * ((99 / 100) * ε' ^ 2) ≤ |aθ t| := by
        simp only [aθ, coeffTan2D]; dsimp [r] at hrs_pos
        rw [hcφ, hcos_α, abs_mul, abs_neg, abs_div, abs_of_pos (Real.exp_pos _),
          abs_of_pos hrs_pos, abs_neg, abs_of_pos hsin_pos]
        exact mul_le_mul (div_le_div₀ (Real.exp_pos _).le hexp_ge hrs_pos hrs_lt.le)
          hsin_lb (by positivity) (by positivity)
      have hsq : δ₁ ≤ aθ t ^ 2 := by
        dsimp [δ₁]; rw [← sq_abs (aθ t)]; exact sq_le_sq.mpr
          (by rw [abs_of_pos (by positivity), abs_of_nonneg (abs_nonneg _)]; exact haθ_ge)
      exact (min_le_left _ _).trans (hsq.trans (le_add_of_nonneg_left (sq_nonneg _)))
    · have hsin_ub : Real.sin α ≤ u t ^ 2 := by
        rcases eq_or_lt_of_le hα_nonneg with h0 | hα_pos
        · rw [← h0, Real.sin_zero]; positivity
        · exact ((Real.sin_lt hα_pos).trans hcase).le
      have hcos_ub : Real.cos α ≤ 1 := Real.cos_le_one α
      have hS_ge : (37 / 20 : ℝ) * ε' ≤
          3 * Real.cos (spiralPhase2D z t) + 2 * u t * (2 + Real.sin (spiralPhase2D z t)) := by
        rw [hcos_α, hsin_α]; nlinarith
      have har_ge : Real.exp (-ε'⁻¹ ^ 2) / (1 / 20) ^ 4 * ((37 / 20) * ε') ≤ |ar t| := by
        simp only [ar, coeffRad2D]
        rw [hsφ, hcφ, abs_mul, abs_neg, abs_div, abs_of_pos (Real.exp_pos _),
          abs_of_pos (pow_pos hus 4), abs_of_pos (lt_of_lt_of_le (by positivity) hS_ge)]
        exact mul_le_mul (div_le_div₀ (Real.exp_pos _).le hexp_ge (pow_pos hus 4)
          (pow_le_pow_left₀ hus.le hus_lt.le 4)) hS_ge (by positivity) (by positivity)
      have hsq : δ₂ ≤ ar t ^ 2 := by
        dsimp [δ₂]; rw [← sq_abs (ar t)]; exact sq_le_sq.mpr
          (by rw [abs_of_pos (by positivity), abs_of_nonneg (abs_nonneg _)]; exact har_ge)
      exact (min_le_right _ _).trans (hsq.trans (le_add_of_nonneg_right (sq_nonneg _)))
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    set ε₀ : ℝ := min (ε / 2) (1 / 20)
    have hε₀_pos : 0 < ε₀ := lt_min (half_pos hε) (by norm_num)
    have hfreq : ∀ N : ℝ, ∃ t ≥ N, 2 * ε₀ ≤ u t := fun N ↦ by
      obtain ⟨t, htN, htd⟩ := hnot (max N 0)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hu_pos t)] at htd
      exact ⟨t, (le_max_left N 0).trans htN, by dsimp [ε₀]; linarith [min_le_left (ε / 2) (1 / 20)]⟩
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_closedBall (0 : R2) (3 / 8)).exists_bound_of_continuousOn
        contDiff_spiralField2D.continuous.norm.continuousOn
    set M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    have hu_deriv_bound : ∀ s ≥ 0, |c s * ar s| ≤ M := fun s hs ↦ by
      have hnorm_le : ‖spiralField2D (z s)‖ ≤ M :=
        (by simpa using hM₀ (z s) (by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith [hupper s hs]) :
          ‖spiralField2D (z s)‖ ≤ M₀).trans (le_max_left M₀ 1)
      have hgrad := gradient_spiralPotential2D_collar (hlower s) (by linarith [hupper s hs])
      have hsq : (c s * ar s) ^ 2 ≤ ‖spiralField2D (z s)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [spiralField2D, hgrad, inner_smul_left, inner_smul_right,
          inner_add_left, inner_add_right, RCLike.conj_to_real,
          inner_unitRad2D_self (hr_pos s).ne', inner_unitTan2D_self (hr_pos s).ne',
          real_inner_comm (unitRad2D (z s)), inner_unitRad2D_unitTan2D]
        dsimp [c, ar, r]; nlinarith [sq_nonneg ((1 + ‖z s‖ ^ 2 / 16) ^ 2 * coeffTan2D (z s))]
      nlinarith [abs_nonneg (c s * ar s), norm_nonneg (spiralField2D (z s)), sq_abs (c s * ar s)]
    obtain ⟨δ, hδ_pos, hδ⟩ := hgrad_lb hε₀_pos (min_le_right _ _)
    set Δ : ℝ := ε₀ / M
    have hΔ_pos : 0 < Δ := div_pos hε₀_pos hM_pos
    have hdiff_pot := contDiff_spiralPotential2D.differentiable (by simp)
    have hpot_deriv : ∀ s ≥ 0, HasDerivAt (fun τ ↦ spiralPotential2D (z τ))
        (c s * ‖gradient spiralPotential2D (z s)‖ ^ 2) s := fun s _ ↦ by
      have hd := (hdiff_pot.differentiableAt (x := z s)).hasFDerivAt.comp_hasDerivAt s (hz_sol s)
      refine hd.congr_deriv ?_
      have hfg : fderiv ℝ spiralPotential2D (z s) (gradient spiralPotential2D (z s)) =
          inner ℝ (gradient spiralPotential2D (z s)) (gradient spiralPotential2D (z s)) :=
        InnerProductSpace.toDual_symm_apply.symm
      dsimp only [spiralField2D]; rw [map_smul, smul_eq_mul, hfg, real_inner_self_eq_norm_sq]
    have hpot_mono : MonotoneOn (fun τ ↦ spiralPotential2D (z τ)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (hdiff_pot.continuous.comp hz_cont).continuousOn
        (fun s hs ↦ (hpot_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [(hpot_deriv s (interior_subset hs)).deriv]
          exact mul_nonneg (by dsimp [c]; positivity : (0 : ℝ) ≤ c s) (sq_nonneg _)
    have hgain : ∀ t₀ ≥ 0, 2 * ε₀ ≤ u t₀ →
        δ * Δ ≤ spiralPotential2D (z (t₀ + Δ)) - spiralPotential2D (z t₀) := fun t₀ ht₀ hu_t₀ ↦ by
      have hu_on : ∀ s ∈ Icc t₀ (t₀ + Δ), ε₀ ≤ u s := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hlt
        · linarith
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u (fun τ ↦ c τ * ar τ) hlt
            (hz_cont.norm.sub continuous_const).continuousOn
            fun τ hτ ↦ (hr_deriv τ (ht₀.trans hτ.1.le)).sub_const (1 / 4)
          have hb := hu_deriv_bound ξ (ht₀.trans hξ.1.le)
          have hdiff_le : |u s - u t₀| ≤ M * (s - t₀) := by
            rw [← div_mul_cancel₀ (u s - u t₀) (sub_ne_zero.mpr hlt.ne'), ← hslope,
              abs_mul, abs_of_pos (sub_pos.mpr hlt)]
            exact mul_le_mul_of_nonneg_right hb (sub_pos.mpr hlt).le
          have hs_sub : s - t₀ ≤ Δ := by linarith [hs.2]
          have hMΔ : M * Δ = ε₀ := mul_div_cancel₀ ε₀ hM_pos.ne'
          linarith [(abs_le.mp hdiff_le).1, mul_le_mul_of_nonneg_left hs_sub hM_pos.le]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ spiralPotential2D (z τ))
        (fun τ ↦ c τ * ‖gradient spiralPotential2D (z τ)‖ ^ 2) (by linarith : t₀ < t₀ + Δ)
        (hdiff_pot.continuous.comp hz_cont).continuousOn
        fun τ hτ ↦ hpot_deriv τ (ht₀.trans hτ.1.le)
      rw [add_sub_cancel_left] at hslope
      have heq : spiralPotential2D (z (t₀ + Δ)) - spiralPotential2D (z t₀) =
          (c ξ * ‖gradient spiralPotential2D (z ξ)‖ ^ 2) * Δ := by
        rw [hslope, div_mul_cancel₀ _ hΔ_pos.ne']
      have hc_ge : 1 ≤ c ξ := by dsimp [c]; nlinarith [sq_nonneg (r ξ)]
      have hg_ge := hδ ξ (ht₀.trans hξ.1.le) (hu_on ξ ⟨hξ.1.le, hξ.2.le⟩)
      have hcg : δ ≤ c ξ * ‖gradient spiralPotential2D (z ξ)‖ ^ 2 := by
        nlinarith [sq_nonneg ‖gradient spiralPotential2D (z ξ)‖]
      nlinarith
    have hseq : ∀ n : ℕ, ∃ t ≥ (0 : ℝ),
        spiralPotential2D (z 0) + (n : ℝ) * (δ * Δ) ≤ spiralPotential2D (z t) := fun n ↦ by
      induction n with
      | zero => exact ⟨0, le_rfl, by simp⟩
      | succ n ih =>
        obtain ⟨tₙ, htₙ0, hVn⟩ := ih
        obtain ⟨t', ht'tₙ, hu'⟩ := hfreq tₙ
        have ht'0 : 0 ≤ t' := htₙ0.trans ht'tₙ
        have hmono := hpot_mono (mem_Ici.mpr htₙ0) (mem_Ici.mpr ht'0) ht'tₙ
        have hg := hgain t' ht'0 hu'
        refine ⟨t' + Δ, by linarith, ?_⟩
        rw [Nat.cast_succ]
        linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((-spiralPotential2D (z 0)) / (δ * Δ))
    obtain ⟨tN, htN0, hVN⟩ := hseq N
    have hN_mul := (div_lt_iff₀ (mul_pos hδ_pos hΔ_pos)).mp hN
    have hpot_le0 : spiralPotential2D (z tN) ≤ 0 := by
      rw [spiralPotential2D_collar_eq (hlower tN) (by linarith [hupper tN htN0]),
        (hsin_cos_phi tN htN0).1]
      have hsin_ge := Real.neg_one_le_sin (spiralPhase2D z tN)
      nlinarith [Real.exp_pos (-((‖z tN‖ - 1 / 4)⁻¹ ^ 2))]
    linarith
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hinv_tend : Tendsto (fun t ↦ (u t)⁻¹ ^ 3) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    set M₁ : ℝ := max M 1
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hu_tendsto (M₁⁻¹) (inv_pos.mpr hM₁_pos)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have hu_small : u t < M₁⁻¹ := by
      have h1 := hT t ((le_max_left T 0).trans ht)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hu_pos t)] at h1
    have hinv_gt : M₁ < (u t)⁻¹ := (lt_inv_comm₀ (hu_pos t) hM₁_pos).mp hu_small
    have hgt1 : 1 ≤ (u t)⁻¹ := (le_max_right M 1).trans hinv_gt.le
    have hpow_ge : (u t)⁻¹ ≤ (u t)⁻¹ ^ 3 := by nlinarith [sq_nonneg ((u t)⁻¹)]
    exact (le_max_left M 1).trans (hinv_gt.le.trans hpow_ge)
  obtain ⟨T, hT⟩ := Filter.tendsto_atTop_atTop.mp hinv_tend (B + Real.pi / 2 + 1)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have hinv3 := hT t ((le_max_left T 0).trans ht)
  have hu_lt1 : u t < 1 := by dsimp [u, r]; linarith [hupper t ht0]
  obtain ⟨_, _, hφ_lb, _⟩ := hpolar t ht0
  dsimp [spiralPhase2D, u, r] at hφ_lb hu_lt1 hinv3
  linarith

private lemma spiralFlow2D_not_tendsto {z : ℝ → R2}
    (hz0 : z 0 = spiralInit2D) (hz_sol : ∀ t : ℝ, HasDerivAt z (spiralField2D (z t)) t) :
    ¬ ∃ z_star : R2, Filter.Tendsto z Filter.atTop (nhds z_star) := by
  obtain ⟨hlower, _⟩ := spiralFlow2D_norm_bounds hz0 hz_sol
  obtain ⟨hθ_cont, hpolar⟩ := spiralFlow2D_polar_and_wedge hz0 hz_sol
  have hθ_tend := spiralFlow2D_tendsto_angle_atTop hz0 hz_sol
  rintro ⟨z_star, hz_tend⟩
  have hz0_tend : Tendsto (fun t ↦ z t 0) atTop (𝓝 (z_star 0)) :=
    (coordProj 2 0).continuous.tendsto z_star |>.comp hz_tend
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hz0_tend (1 / 4) (by norm_num)
  set T : ℝ := max T₀ 0
  obtain ⟨m, hm⟩ := exists_nat_gt (spiralAngle2D z T / (2 * Real.pi))
  have hθT_lt : spiralAngle2D z T < 2 * Real.pi * m := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hm; linarith
  obtain ⟨T₂, hT₂⟩ := Filter.tendsto_atTop_atTop.mp hθ_tend (2 * Real.pi * m + Real.pi)
  set t₂ : ℝ := max T T₂
  have hle_t₂ : 2 * Real.pi * m + Real.pi ≤ spiralAngle2D z t₂ := hT₂ t₂ (le_max_right T T₂)
  obtain ⟨s₁, hs₁_mem, hs₁⟩ := intermediate_value_Icc (le_max_left T T₂) hθ_cont.continuousOn
    ⟨hθT_lt.le, by linarith [Real.pi_pos]⟩
  obtain ⟨s₂, hs₂_mem, hs₂⟩ := intermediate_value_Icc (le_max_left T T₂) hθ_cont.continuousOn
    ⟨by linarith [Real.pi_pos], hle_t₂⟩
  have hs₁_ge0 : 0 ≤ s₁ := (le_max_right T₀ 0).trans hs₁_mem.1
  have hs₂_ge0 : 0 ≤ s₂ := (le_max_right T₀ 0).trans hs₂_mem.1
  have hzs₁_gt : 1 / 4 < z s₁ 0 := by
    rw [(hpolar s₁ hs₁_ge0).1, hs₁, mul_comm (2 * Real.pi) (m : ℝ),
      Real.cos_nat_mul_two_pi, mul_one]
    exact hlower s₁
  have hzs₂_lt : z s₂ 0 < -1 / 4 := by
    rw [(hpolar s₂ hs₂_ge0).1, hs₂, mul_comm (2 * Real.pi) (m : ℝ),
      Real.cos_add_pi, Real.cos_nat_mul_two_pi, mul_neg, mul_one]
    linarith [hlower s₂]
  have hd₁ := hT₀ s₁ ((le_max_left T₀ 0).trans hs₁_mem.1)
  have hd₂ := hT₀ s₂ ((le_max_left T₀ 0).trans hs₂_mem.1)
  rw [Real.dist_eq, abs_lt] at hd₁ hd₂
  linarith

/-- Palis–de Melo smooth compactly supported spiral potential on `ℝ²`: there exist a $C^\infty$
function `V : EuclideanSpace ℝ (Fin 2) → ℝ` with compact support contained in the open ball
`Metric.ball 0 (1 / 2)` and globally Lipschitz gradient `gradient V`, together with an initial
point `z₀ : EuclideanSpace ℝ (Fin 2)` of Euclidean norm `11 / 40`, such that the unique global
solution `z : ℝ → EuclideanSpace ℝ (Fin 2)` of the conformally rescaled gradient ascent equation
`z'(t) = (1 + ‖z t‖ ^ 2 / 16) ^ 2 • gradient V (z t)` with `z 0 = z₀` satisfies `‖z t‖ < 3 / 8`
for all `t ≥ 0` and fails to converge to any limit point in `EuclideanSpace ℝ (Fin 2)` as
`t → +∞`. -/
theorem exists_spiralObstruction_plane :
    ∃ (V : EuclideanSpace ℝ (Fin 2) → ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ V ∧
      HasCompactSupport V ∧
      tsupport V ⊆ Metric.ball 0 (1 / 2) ∧
      (∃ K : ℝ≥0, LipschitzWith K (gradient V)) ∧
      ‖z₀‖ = 11 / 40 ∧
      ∃! z : ℝ → EuclideanSpace ℝ (Fin 2),
        (z 0 = z₀ ∧ ∀ t : ℝ, HasDerivAt z ((1 + ‖z t‖ ^ 2 / 16) ^ 2 • gradient V (z t)) t) ∧
        (∀ t ≥ 0, ‖z t‖ < 3 / 8) ∧
        ¬ ∃ z_star : EuclideanSpace ℝ (Fin 2), Filter.Tendsto z Filter.atTop (nhds z_star) := by
  obtain ⟨K_G, hK_G⟩ := exists_lipschitzWith_spiralField2D
  obtain ⟨z, ⟨hz0, hz_sol⟩, hz_uniq⟩ := exists_unique_integralCurve_of_lipschitz hK_G spiralInit2D
  obtain ⟨_, hupper⟩ := spiralFlow2D_norm_bounds hz0 hz_sol
  exact ⟨spiralPotential2D, spiralInit2D, contDiff_spiralPotential2D,
    hasCompactSupport_spiralPotential2D, tsupport_spiralPotential2D_subset,
    exists_lipschitzWith_gradient_of_contDiff_hasCompactSupport
      contDiff_spiralPotential2D hasCompactSupport_spiralPotential2D,
    norm_spiralInit2D, z,
    ⟨⟨hz0, hz_sol⟩, fun t ht ↦ lt_trans (hupper t ht) (by norm_num),
      spiralFlow2D_not_tendsto hz0 hz_sol⟩,
    fun z' ⟨hz'ode, _, _⟩ ↦ hz_uniq z' hz'ode⟩

end PlaneSpiralFlow

end PaperLib.InformationGeometry
