module

public import PaperLib.Analysis.Spectral.TransferCocycle.Convexity
public import Mathlib.Analysis.Analytic.Basic
import PaperLib.Analysis.Spectral.TransferCocycle.Lyapunov
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.RadialUniqueness
import TauCeti.Analysis.Meromorphic.Order

/-!
# Periodic Jensen Formula and Disk Mean-Value Inequality

This module establishes the complex-analytic tools for Avila's quantization of acceleration:

1. **Periodic Jensen formula on a horizontal strip**: for any $1$-periodic holomorphic function
   $g : \mathbb{C} \to \mathbb{C}$ on $S_H$ ($H > 0$) not identically zero, the horizontal
   logarithmic average $\psi(\eta) = \int_0^1 \log |g(x + i\eta)| \, dx$ is locally a finite sum
   of affine functions and $\max(-2\pi \eta, c_j)$ with nonnegative integer weights; hence $\psi$
   is convex on $(-H, H)$ with right-derivative in $2\pi \mathbb{Z}$ at every point.
2. **Disk mean-value inequality**: for holomorphic $f$ on a closed disk, $\log |f(z_0)|$ is
   bounded above by the disk average of $\log |f|$, yielding an inscribed-square excess bound
   for nonnegative $M - \log |f|$.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator Real Interval

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Periodic Jensen Formula on a Horizontal Strip -/

section PeriodicJensen

private lemma periodic_add_int_on_strip {H : ℝ} {g : ℂ → ℂ}
    (hper : ∀ z ∈ TransferCocycle.horizontalStrip H, g (z + 1) = g z)
    (n : ℤ) {z : ℂ} (hz : z ∈ TransferCocycle.horizontalStrip H) :
    g (z + (n : ℂ)) = g z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hzk : z + ((k : ℤ) : ℂ) ∈ TransferCocycle.horizontalStrip H := by
      simpa [TransferCocycle.mem_horizontalStrip] using hz
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hper _ hzk, ih]
  | pred k ih =>
    have hz1 : z + (-(k : ℤ) - 1 : ℤ) ∈ TransferCocycle.horizontalStrip H := by
      simpa [TransferCocycle.mem_horizontalStrip] using hz
    have hstep := hper (z + (-(k : ℤ) - 1 : ℤ)) hz1
    have heq : z + (-(k : ℤ) - 1 : ℤ) + 1 = z + (-(k : ℤ) : ℤ) := by push_cast; ring
    rw [heq] at hstep
    rw [← hstep, ih]

private lemma invQParam_mem_horizontalStrip {H : ℝ} {w : ℂ}
    (hw_lt : ‖w‖ < Real.exp (2 * π * H)) (hw_gt : Real.exp (-2 * π * H) < ‖w‖) :
    Function.Periodic.invQParam 1 w ∈ TransferCocycle.horizontalStrip H := by
  have hw_pos : 0 < ‖w‖ := lt_trans (Real.exp_pos _) hw_gt
  have hlog1 : -2 * π * H < Real.log ‖w‖ := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hw_gt
  have hlog2 : Real.log ‖w‖ < 2 * π * H := by
    simpa [Real.log_exp] using Real.log_lt_log hw_pos hw_lt
  have h2pi : 0 < 2 * π := by positivity
  rw [TransferCocycle.mem_horizontalStrip, Function.Periodic.im_invQParam, abs_lt]
  have hrew : -1 / (2 * π) * Real.log ‖w‖ = -(Real.log ‖w‖ / (2 * π)) := by ring
  rw [hrew]
  have h1 : Real.log ‖w‖ / (2 * π) < H := (div_lt_iff₀ h2pi).mpr (by linarith)
  have h2 : -H < Real.log ‖w‖ / (2 * π) := (lt_div_iff₀ h2pi).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma cuspFunction_qParam_eq_on_strip {H : ℝ} {g : ℂ → ℂ}
    (hper : ∀ z ∈ TransferCocycle.horizontalStrip H, g (z + 1) = g z)
    {z : ℂ} (hz : z ∈ TransferCocycle.horizontalStrip H) :
    Function.Periodic.cuspFunction 1 g (Function.Periodic.qParam 1 z) = g z := by
  rw [Function.Periodic.cuspFunction_eq_of_ne_zero 1 g
    (Function.Periodic.qParam_ne_zero (h := 1) z)]
  obtain ⟨k, hk⟩ := Function.Periodic.qParam_left_inv_mod_period one_ne_zero z
  have heq : Function.Periodic.invQParam 1 (Function.Periodic.qParam 1 z) = z + (k : ℂ) := by
    simpa [zsmul_eq_mul, mul_one] using hk
  rw [heq, periodic_add_int_on_strip hper k hz]

private lemma intervalIntegral_eq_circleAverage_cuspFunction {H : ℝ} {g : ℂ → ℂ}
    (hper : ∀ z ∈ TransferCocycle.horizontalStrip H, g (z + 1) = g z)
    {η : ℝ} (hη : η ∈ Ioo (-H) H) :
    (∫ x in (0 : ℝ)..1, Real.log ‖g ((x : ℂ) + (η : ℂ) * I)‖) =
      Real.circleAverage (fun w ↦ Real.log ‖Function.Periodic.cuspFunction 1 g w‖)
        0 (Real.exp (-2 * π * η)) := by
  let G : ℂ → ℂ := Function.Periodic.cuspFunction 1 g
  have hcircle : ∀ x : ℝ,
      Function.Periodic.qParam 1 ((x : ℂ) + (η : ℂ) * I) =
        circleMap 0 (Real.exp (-2 * π * η)) (2 * π * x) := by
    intro x
    rw [Function.Periodic.qParam, circleMap, zero_add, Complex.ofReal_one, div_one,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [Real.circleAverage_def, smul_eq_mul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun θ ↦ Real.log ‖G (circleMap 0 (Real.exp (-2 * π * η)) θ)‖)
    (a := (0 : ℝ)) (b := 1) (show 2 * π ≠ 0 by positivity)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only [G]
  rw [← hcircle x, cuspFunction_qParam_eq_on_strip hper
    (TransferCocycle.slice_mem_horizontalStrip hη x)]

private lemma analyticOnNhd_cuspFunction_annulus {H : ℝ} {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (TransferCocycle.horizontalStrip H))
    (hg_per : ∀ z ∈ TransferCocycle.horizontalStrip H, g (z + 1) = g z) :
    AnalyticOnNhd ℂ (Function.Periodic.cuspFunction 1 g)
      (ball (0 : ℂ) (Real.exp (2 * π * H)) \ closedBall (0 : ℂ) (Real.exp (-2 * π * H))) := by
  have hopen : IsOpen
      (ball (0 : ℂ) (Real.exp (2 * π * H)) \ closedBall (0 : ℂ) (Real.exp (-2 * π * H))) :=
    isOpen_ball.sdiff isClosed_closedBall
  refine (DifferentiableOn.analyticOnNhd ?_ hopen)
  intro w hw
  have hw_lt : ‖w‖ < Real.exp (2 * π * H) := mem_ball_zero_iff.mp hw.1
  have hw_gt : Real.exp (-2 * π * H) < ‖w‖ := by
    by_contra! hle
    exact hw.2 (mem_closedBall_zero_iff.mpr hle)
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (Real.exp_pos _) hw_gt)
  let gt : ℂ → ℂ := fun z ↦ g (z - (⌊z.re⌋ : ℂ))
  have hgt_eq : ∀ z ∈ TransferCocycle.horizontalStrip H, gt z = g z := by
    intro z hz
    have hmem : z - (⌊z.re⌋ : ℂ) ∈ TransferCocycle.horizontalStrip H := by
      simpa [TransferCocycle.mem_horizontalStrip] using hz
    simpa [gt, sub_add_cancel] using (periodic_add_int_on_strip hg_per ⌊z.re⌋ hmem).symm
  have hgt_per : Function.Periodic gt 1 := by
    intro z
    dsimp [gt]
    rw [Int.floor_add_one]
    congr 1; push_cast; ring
  have hcusp_eq : ∀ u ∈
      ball (0 : ℂ) (Real.exp (2 * π * H)) \ closedBall (0 : ℂ) (Real.exp (-2 * π * H)),
      Function.Periodic.cuspFunction 1 g u = Function.Periodic.cuspFunction 1 gt u := by
    intro u hu
    have hu_lt : ‖u‖ < Real.exp (2 * π * H) := mem_ball_zero_iff.mp hu.1
    have hu_gt : Real.exp (-2 * π * H) < ‖u‖ := by
      by_contra! hle; exact hu.2 (mem_closedBall_zero_iff.mpr hle)
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (lt_trans (Real.exp_pos _) hu_gt)
    rw [Function.Periodic.cuspFunction_eq_of_ne_zero 1 g hu_ne,
      Function.Periodic.cuspFunction_eq_of_ne_zero 1 gt hu_ne]
    exact (hgt_eq _ (invQParam_mem_horizontalStrip hu_lt hu_gt)).symm
  have hz_mem : Function.Periodic.invQParam 1 w ∈ TransferCocycle.horizontalStrip H :=
    invQParam_mem_horizontalStrip hw_lt hw_gt
  have hgt_diff : DifferentiableAt ℂ gt (Function.Periodic.invQParam 1 w) := by
    have hge : gt =ᶠ[𝓝 (Function.Periodic.invQParam 1 w)] g := by
      filter_upwards [(TransferCocycle.isOpen_horizontalStrip H).mem_nhds hz_mem] with z hz
      exact hgt_eq z hz
    exact ((hg_diff _ hz_mem).differentiableAt
      ((TransferCocycle.isOpen_horizontalStrip H).mem_nhds hz_mem)).congr_of_eventuallyEq hge
  have hcusp_gt_diff : DifferentiableAt ℂ (Function.Periodic.cuspFunction 1 gt) w := by
    have := Function.Periodic.differentiableAt_cuspFunction one_ne_zero hgt_per hgt_diff
    rwa [Function.Periodic.qParam_right_inv one_ne_zero hw_ne] at this
  have hcusp_ev : Function.Periodic.cuspFunction 1 g =ᶠ[𝓝 w]
      Function.Periodic.cuspFunction 1 gt := by
    filter_upwards [hopen.mem_nhds hw] with u hu
    exact hcusp_eq u hu
  exact (hcusp_gt_diff.congr_of_eventuallyEq hcusp_ev).differentiableWithinAt

private lemma const_integral_of_holomorphic_periodic {a' b' : ℝ} (hab : a' < b') {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h {z : ℂ | a' < z.im ∧ z.im < b'})
    (hh_per : ∀ z, a' < z.im → z.im < b' → h (z + 1) = h z) :
    ∃ c : ℂ, ∀ η ∈ Ioo a' b',
      (∫ x in (0 : ℝ)..1, h ((x : ℂ) + (η : ℂ) * I)) = c := by
  let U : Set ℂ := {z : ℂ | a' < z.im ∧ z.im < b'}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  let φ : ℝ → ℂ := fun η ↦ ∫ x in (0 : ℝ)..1, h ((x : ℂ) + (η : ℂ) * I)
  have hderiv : ∀ η ∈ Ioo a' b', HasDerivAt φ 0 η := by
    intro η hη
    set d : ℝ := min (η - a') (b' - η) / 2 with hd_def
    have hd_pos : 0 < d := by
      have : 0 < min (η - a') (b' - η) := lt_min (sub_pos.mpr hη.1) (sub_pos.mpr hη.2)
      linarith
    let s : Set ℝ := Ioo (η - d) (η + d)
    have hs_nhds : s ∈ 𝓝 η := Ioo_mem_nhds (by linarith) (by linarith)
    have hK_sub : ∀ p ∈ Icc (η - d) (η + d) ×ˢ Icc (0 : ℝ) 1,
        (p.2 : ℂ) + (p.1 : ℂ) * I ∈ U := by
      intro p hp
      have hd1 : d ≤ (η - a') / 2 := by rw [hd_def]; gcongr; exact min_le_left _ _
      have hd2 : d ≤ (b' - η) / 2 := by rw [hd_def]; gcongr; exact min_le_right _ _
      simp only [U, Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add]
      exact ⟨by linarith [hp.1.1, hη.1], by linarith [hp.1.2, hη.2]⟩
    have hh_ana : AnalyticOnNhd ℂ h U := hh_diff.analyticOnNhd hU_open
    have hh'_cont : ContinuousOn (deriv h) U := (hh_ana.deriv).continuousOn
    let K : Set (ℝ × ℝ) := Icc (η - d) (η + d) ×ˢ Icc (0 : ℝ) 1
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hF'_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ deriv h ((p.2 : ℂ) + (p.1 : ℂ) * I) * I) K :=
      (hh'_cont.comp (by fun_prop) hK_sub).mul continuousOn_const
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont
    have hF_meas : ∀ᶠ (y : ℝ) in 𝓝 η,
        AEStronglyMeasurable (fun x : ℝ ↦ h ((x : ℂ) + (y : ℂ) * I))
          (volume.restrict (Ι 0 1)) := by
      filter_upwards [hs_nhds] with y hy
      have hcont : ContinuousOn (fun x : ℝ ↦ h ((x : ℂ) + (y : ℂ) * I)) (Icc 0 1) :=
        hh_diff.continuousOn.comp (by fun_prop) fun x hx ↦
          hK_sub (y, x) ⟨⟨hy.1.le, hy.2.le⟩, hx⟩
      have hsubI : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
        rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
      exact (hcont.mono hsubI).aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable
        (fun x : ℝ ↦ h ((x : ℂ) + (η : ℂ) * I)) volume 0 1 := by
      have hcont : ContinuousOn (fun x : ℝ ↦ h ((x : ℂ) + (η : ℂ) * I)) (Icc 0 1) :=
        hh_diff.continuousOn.comp (by fun_prop) fun x hx ↦
          hK_sub (η, x) ⟨⟨by linarith, by linarith⟩, hx⟩
      exact (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    have hF'_meas : AEStronglyMeasurable
        (fun x : ℝ ↦ deriv h ((x : ℂ) + (η : ℂ) * I) * I) (volume.restrict (Ι 0 1)) := by
      have hcont : ContinuousOn
          (fun x : ℝ ↦ deriv h ((x : ℂ) + (η : ℂ) * I) * I) (Icc 0 1) :=
        (hh'_cont.comp (by fun_prop) fun x hx ↦
          hK_sub (η, x) ⟨⟨by linarith, by linarith⟩, hx⟩).mul continuousOn_const
      have hsubI : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
        rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
      exact (hcont.mono hsubI).aestronglyMeasurable measurableSet_uIoc
    have h_bound : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → ∀ y ∈ s,
        ‖deriv h ((x : ℂ) + (y : ℂ) * I) * I‖ ≤ B := by
      filter_upwards with x hx y hy
      rw [uIoc_of_le zero_le_one] at hx
      exact hB (y, x) ⟨⟨hy.1.le, hy.2.le⟩, ⟨hx.1.le, hx.2⟩⟩
    have h_diff : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → ∀ y ∈ s,
        HasDerivAt (fun y : ℝ ↦ h ((x : ℂ) + (y : ℂ) * I))
          (deriv h ((x : ℂ) + (y : ℂ) * I) * I) y := by
      filter_upwards with x hx y hy
      rw [uIoc_of_le zero_le_one] at hx
      have hmem : (x : ℂ) + (y : ℂ) * I ∈ U :=
        hK_sub (y, x) ⟨⟨hy.1.le, hy.2.le⟩, ⟨hx.1.le, hx.2⟩⟩
      have hhd : HasDerivAt h (deriv h ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) :=
        ((hh_diff _ hmem).differentiableAt (hU_open.mem_nhds hmem)).hasDerivAt
      have harg : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ)
      have hcomp := hhd.scomp y harg
      rw [smul_eq_mul, mul_comm I] at hcomp
      exact hcomp
    have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
    have hint0 : (∫ x in (0 : ℝ)..1, deriv h ((x : ℂ) + (η : ℂ) * I) * I) = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ h ((x : ℂ) + (η : ℂ) * I) * I)
        (f' := fun x : ℝ ↦ deriv h ((x : ℂ) + (η : ℂ) * I) * I)
        (a := (0 : ℝ)) (b := 1)
        (fun x hx ↦ by
          rw [uIcc_of_le zero_le_one] at hx
          have hmem : (x : ℂ) + (η : ℂ) * I ∈ U :=
            hK_sub (η, x) ⟨⟨by linarith, by linarith⟩, hx⟩
          have hhd : HasDerivAt h (deriv h ((x : ℂ) + (η : ℂ) * I))
              ((x : ℂ) + (η : ℂ) * I) :=
            ((hh_diff _ hmem).differentiableAt (hU_open.mem_nhds hmem)).hasDerivAt
          have harg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (η : ℂ) * I) 1 x := by
            simpa using Complex.ofRealCLM.hasDerivAt.add_const ((η : ℂ) * I)
          have hcomp := (hhd.scomp x harg).mul_const I
          rw [one_smul] at hcomp
          exact hcomp)
        (by
          have hcont : ContinuousOn
              (fun x : ℝ ↦ deriv h ((x : ℂ) + (η : ℂ) * I) * I) (Icc 0 1) :=
            (hh'_cont.comp (by fun_prop) fun x hx ↦
              hK_sub (η, x) ⟨⟨by linarith, by linarith⟩, hx⟩).mul continuousOn_const
          exact (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable)
      rw [hftc]
      have hper_η : h ((1 : ℂ) + (η : ℂ) * I) = h ((0 : ℂ) + (η : ℂ) * I) := by
        rw [zero_add, show (1 : ℂ) + (η : ℂ) * I = (η : ℂ) * I + 1 by ring]
        exact hh_per ((η : ℂ) * I) (by simpa using hη.1) (by simpa using hη.2)
      simp [hper_η]
    simpa [φ, hint0] using hmain
  have hmid : (a' + b') / 2 ∈ Ioo a' b' := ⟨by linarith, by linarith⟩
  refine ⟨φ ((a' + b') / 2), fun η hη ↦ ?_⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy ↦ (hderiv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hderiv y hy).deriv) hη hmid

/-- Local periodic Jensen formula on a horizontal strip: on any compact subinterval `[a, b]` of
`(-H, H)`, the horizontal logarithmic average $\eta \mapsto \int_0^1 \log |g(x + i\eta)| \, dx$
of a non-identically-zero $1$-periodic holomorphic function $g$ on $S_H$ equals
$c - 2\pi m \eta + \sum_{u \in S} n_u \max(-2\pi \eta, \log |u|)$ for some $c \in \mathbb{R}$,
$m \in \mathbb{Z}$, finite $S \subset \mathbb{C} \setminus \{0\}$, and $n_u \in \mathbb{N}$. -/
theorem periodic_jensen_formula_local {H : ℝ} {g : ℂ → ℂ} (hH : 0 < H)
    (hg_diff : DifferentiableOn ℂ g (TransferCocycle.horizontalStrip H))
    (hg_per : ∀ z ∈ TransferCocycle.horizontalStrip H, g (z + 1) = g z)
    (hg_ne : ∃ z ∈ TransferCocycle.horizontalStrip H, g z ≠ 0)
    {a b : ℝ} (ha : -H < a) (hb : b < H) (hab : a ≤ b) :
    ∃ (c : ℝ) (m : ℤ) (S : Finset ℂ) (n : ℂ → ℕ),
      (∀ u ∈ S, 0 < ‖u‖) ∧
      ∀ η ∈ Icc a b,
        (∫ x in (0 : ℝ)..1, Real.log ‖g ((x : ℂ) + (η : ℂ) * I)‖) =
          c - 2 * π * (m : ℝ) * η +
            ∑ u ∈ S, (n u : ℝ) * max (-2 * π * η) (Real.log ‖u‖) := by
  set a' : ℝ := (-H + a) / 2
  set b' : ℝ := (b + H) / 2
  have ha'1 : -H < a' := by dsimp [a']; linarith
  have ha'2 : a' < a := by dsimp [a']; linarith
  have hb'1 : b < b' := by dsimp [b']; linarith
  have hb'2 : b' < H := by dsimp [b']; linarith
  have hab' : a' < b' := by linarith
  let Aopen : Set ℂ :=
    ball (0 : ℂ) (Real.exp (2 * π * H)) \ closedBall (0 : ℂ) (Real.exp (-2 * π * H))
  let G : ℂ → ℂ := Function.Periodic.cuspFunction 1 g
  have hG_ana : AnalyticOnNhd ℂ G Aopen := analyticOnNhd_cuspFunction_annulus hg_diff hg_per
  have hAopen_conn : IsConnected Aopen := by
    refine ⟨⟨1, ?_⟩,
      TauCeti.Complex.isPreconnected_ball_diff_closedBall (Real.exp_pos _).le _⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_one]; exact Real.one_lt_exp_iff.mpr (by positivity)
    · rw [mem_closedBall_zero_iff, norm_one, not_le]
      exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hH])
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hg_ne
  have hG_ne : ∃ w ∈ Aopen, G w ≠ 0 := by
    refine ⟨Function.Periodic.qParam 1 z₀, ?_, ?_⟩
    · have hz₀_abs : |z₀.im| < H := TransferCocycle.mem_horizontalStrip.mp hz₀_mem
      rw [abs_lt] at hz₀_abs
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Function.Periodic.norm_qParam, div_one]
        exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, hz₀_abs.1])
      · rw [mem_closedBall_zero_iff, Function.Periodic.norm_qParam, div_one, not_le]
        exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, hz₀_abs.2])
    · dsimp only [G]
      rw [cuspFunction_qParam_eq_on_strip hg_per hz₀_mem]
      exact hz₀_ne
  let r₁ : ℝ := Real.exp (-2 * π * b')
  let r₂ : ℝ := Real.exp (-2 * π * a')
  let K : Set ℂ := closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁
  have hK_sub : K ⊆ Aopen := by
    intro w hw
    have hw_le : ‖w‖ ≤ r₂ := mem_closedBall_zero_iff.mp hw.1
    have hw_ge : r₁ ≤ ‖w‖ := by
      by_contra! hlt
      exact hw.2 (mem_ball_zero_iff.mpr hlt)
    refine ⟨mem_ball_zero_iff.mpr ?_, fun hle ↦ ?_⟩
    · exact hw_le.trans_lt (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, ha'1]))
    · have h1 : Real.exp (-2 * π * H) < r₁ :=
        Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, hb'2])
      linarith [mem_closedBall_zero_iff.mp hle]
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) r₂).diff isOpen_ball
  have hG_K : AnalyticOnNhd ℂ G K := hG_ana.mono hK_sub
  have hG_ord : ∀ u : K, meromorphicOrderAt G u ≠ ⊤ := fun u ↦
    hG_ana.meromorphicOrderAt_ne_top_of_exists_ne_zero hAopen_conn hG_ne (hK_sub u.2)
  have hD_fin : (MeromorphicOn.divisor G K).support.Finite :=
    (MeromorphicOn.divisor G K).finiteSupport hK_comp
  obtain ⟨F, hF_ana, hF_ne, hGF⟩ :=
    hG_K.meromorphicOn.extract_zeros_poles hG_ord hD_fin
  let U' : Set ℂ := {z : ℂ | a' < z.im ∧ z.im < b'}
  have hU'_open : IsOpen U' :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hU'_conv : Convex ℝ U' := by
    intro z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ ht12
    simp only [U', Set.mem_ofPred_eq, add_im, real_smul, mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero] at hz₁ hz₂ ⊢
    constructor
    · rcases ht₁.eq_or_lt with rfl | ht₁_pos
      · have : t₂ = 1 := by linarith
        subst this; simpa using hz₂.1
      · nlinarith
    · rcases ht₁.eq_or_lt with rfl | ht₁_pos
      · have : t₂ = 1 := by linarith
        subst this; simpa using hz₂.2
      · nlinarith
  have hU'_ne : U'.Nonempty :=
    ⟨(((a' + b') / 2 : ℝ) : ℂ) * I, by simp [U']; constructor <;> linarith⟩
  have hU'_sc : IsSimplyConnected U' := by
    have : ContractibleSpace U' := hU'_conv.contractibleSpace hU'_ne
    exact SimplyConnectedSpace.ofContractible _
  have hq_mem_K : ∀ z ∈ U', Function.Periodic.qParam 1 z ∈ K := by
    intro z hz
    refine ⟨mem_closedBall_zero_iff.mpr ?_, fun hlt ↦ ?_⟩
    · rw [Function.Periodic.norm_qParam, div_one]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hz.1])
    · rw [mem_ball_zero_iff, Function.Periodic.norm_qParam, div_one] at hlt
      have : -2 * π * b' < -2 * π * z.im := by nlinarith [Real.pi_pos, hz.2]
      linarith [Real.exp_lt_exp.mpr this]
  let f : ℂ → ℂ := fun z ↦ F (Function.Periodic.qParam 1 z)
  have hf_diff : DifferentiableOn ℂ f U' := fun z hz ↦
    ((hF_ana _ (hq_mem_K z hz)).differentiableAt.comp z
      ((Function.Periodic.differentiable_qParam (h := 1)) z)).differentiableWithinAt
  have hf_ne : (0 : ℂ) ∉ f '' U' := by
    rintro ⟨z, hz, hfz⟩
    exact hF_ne ⟨Function.Periodic.qParam 1 z, hq_mem_K z hz⟩ hfz
  obtain ⟨L, hL_diff, hL_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hU'_sc hU'_open
    hf_diff hf_ne
  have hU'_conn : IsPreconnected U' := hU'_conv.isPreconnected
  have hL_shift_exp : ∀ z ∈ U', Complex.exp (L (z + 1) - L z) = 1 := by
    intro z hz
    have hz1 : z + 1 ∈ U' := by simpa [U'] using hz
    have h1 : Complex.exp (L (z + 1)) = f (z + 1) := hL_exp hz1
    have h2 : Complex.exp (L z) = f z := hL_exp hz
    rw [Complex.exp_sub, h1, h2]
    have hq1 : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
      rw [Function.Periodic.qParam, Function.Periodic.qParam, Complex.ofReal_one, div_one, div_one,
        mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hne : f z ≠ 0 := hF_ne ⟨Function.Periodic.qParam 1 z, hq_mem_K z hz⟩
    dsimp [f]; rw [hq1, div_self hne]
  have hdiff_cont : ContinuousOn (fun z ↦ L (z + 1) - L z) U' :=
    (hL_diff.continuousOn.comp (continuousOn_id.add continuousOn_const) fun z hz ↦ by
      simpa [U'] using hz).sub hL_diff.continuousOn
  obtain ⟨z₁, hz₁⟩ := hU'_ne
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hL_shift_exp z₁ hz₁)
  have hL_shift : ∀ z ∈ U', L (z + 1) - L z = (m : ℂ) * (2 * π * I) := by
    intro z hz
    have heq := TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one
      (hU'_conn.image _ hdiff_cont)
      (by rintro _ ⟨w, hw, rfl⟩; exact hL_shift_exp w hw)
      ⟨z, hz, rfl⟩ ⟨z₁, hz₁, rfl⟩
    exact heq.trans hm
  let h : ℂ → ℂ := fun z ↦ L z - (m : ℂ) * (2 * π * I) * z
  have hh_diff : DifferentiableOn ℂ h U' :=
    hL_diff.sub ((differentiableOn_const _).mul differentiableOn_id)
  have hh_per : ∀ z, a' < z.im → z.im < b' → h (z + 1) = h z := by
    intro z hz1 hz2
    have hsub := hL_shift z ⟨hz1, hz2⟩
    dsimp [h]
    linear_combination hsub
  obtain ⟨c_comp, hc_comp⟩ := const_integral_of_holomorphic_periodic hab' hh_diff hh_per
  let S : Finset ℂ := hD_fin.toFinset
  let n : ℂ → ℕ := fun u ↦ (MeromorphicOn.divisor G K u).toNat
  refine ⟨c_comp.re, m, S, n, ?_, fun η hη ↦ ?_⟩
  · intro u hu
    have hu_supp : u ∈ (MeromorphicOn.divisor G K).support :=
      (Set.Finite.mem_toFinset hD_fin).mp hu
    have hu_K : u ∈ K := (MeromorphicOn.divisor G K).supportWithinDomain hu_supp
    have hr1_le : r₁ ≤ ‖u‖ := by
      by_contra! hlt; exact hu_K.2 (mem_ball_zero_iff.mpr hlt)
    exact lt_of_lt_of_le (Real.exp_pos _) hr1_le
  · have hη_Ioo : η ∈ Ioo (-H) H := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    have hη_Ioo' : η ∈ Ioo a' b' := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    set r : ℝ := Real.exp (-2 * π * η)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hsph_K : sphere (0 : ℂ) r ⊆ K := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨mem_closedBall_zero_iff.mpr ?_, fun hlt ↦ ?_⟩
      · rw [hw]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hη_Ioo'.1])
      · rw [mem_ball_zero_iff, hw] at hlt
        linarith [Real.exp_lt_exp.mpr (show -2 * π * b' < -2 * π * η by
          nlinarith [Real.pi_pos, hη_Ioo'.2])]
    rw [intervalIntegral_eq_circleAverage_cuspFunction hg_per hη_Ioo]
    have hlog_cod : (fun w ↦ Real.log ‖G w‖) =ᶠ[codiscreteWithin K]
        (∑ᶠ u, (MeromorphicOn.divisor G K u * Real.log ‖· - u‖)) +
          (fun w ↦ Real.log ‖F w‖) :=
      MeromorphicOn.extract_zeros_poles_log hF_ne hGF
    have h1 := Real.circleAverage_congr_codiscreteWithin (c := 0) (R := r)
      (codiscreteWithin_mono (by rwa [abs_of_pos hr_pos]) hlog_cod) hr_ne
    have hci1 :
        CircleIntegrable (∑ᶠ u, (MeromorphicOn.divisor G K u * Real.log ‖· - u‖)) 0 r := by
      have := circleIntegrable_log_norm_factorizedRational
        (c := 0) (R := r) (MeromorphicOn.divisor G K)
      simpa using this
    have hci2 : CircleIntegrable (fun w ↦ Real.log ‖F w‖) 0 r :=
      (hF_ana.mono (by rwa [abs_of_pos hr_pos])).meromorphicOn.circleIntegrable_log_norm
    rw [h1, Real.circleAverage_add hci1 hci2]
    have hF_avg : Real.circleAverage (fun w ↦ Real.log ‖F w‖) 0 r =
        c_comp.re - 2 * π * (m : ℝ) * η := by
      rw [Real.circleAverage_def, smul_eq_mul]
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun θ ↦ Real.log ‖F (circleMap 0 r θ)‖)
        (a := (0 : ℝ)) (b := 1) (show 2 * π ≠ 0 by positivity)
      rw [mul_zero, mul_one, smul_eq_mul] at hsub
      rw [← hsub]
      have hpt : ∀ x : ℝ, Real.log ‖F (circleMap 0 r (2 * π * x))‖ =
          (h ((x : ℂ) + (η : ℂ) * I)).re - 2 * π * (m : ℝ) * η := by
        intro x
        have hq : Function.Periodic.qParam 1 ((x : ℂ) + (η : ℂ) * I) =
            circleMap 0 r (2 * π * x) := by
          rw [Function.Periodic.qParam, circleMap, zero_add, Complex.ofReal_one, div_one,
            Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
        have hx_mem : (x : ℂ) + (η : ℂ) * I ∈ U' := by
          simp only [U', Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re,
            I_im, mul_one, zero_add, add_zero]
          exact hη_Ioo'
        have hLx : Complex.exp (L ((x : ℂ) + (η : ℂ) * I)) = f ((x : ℂ) + (η : ℂ) * I) :=
          hL_exp hx_mem
        rw [← hq, show F (Function.Periodic.qParam 1 ((x : ℂ) + (η : ℂ) * I)) =
            f ((x : ℂ) + (η : ℂ) * I) from rfl, ← hLx, Complex.norm_exp, Real.log_exp]
        have hL_eq : L ((x : ℂ) + (η : ℂ) * I) =
            h ((x : ℂ) + (η : ℂ) * I) +
              (m : ℂ) * (2 * π * I) * ((x : ℂ) + (η : ℂ) * I) := by
          dsimp [h]; ring
        rw [hL_eq, add_re]
        have hterm : ((m : ℂ) * (2 * π * I) * ((x : ℂ) + (η : ℂ) * I)).re =
            -2 * π * (m : ℝ) * η := by
          have : (m : ℂ) * (2 * π * I) * ((x : ℂ) + (η : ℂ) * I) =
              ((-2 * π * (m : ℝ) * η : ℝ) : ℂ) +
                ((2 * π * (m : ℝ) * x : ℝ) : ℂ) * I := by
            push_cast; ring_nf; rw [Complex.I_sq]; ring
          rw [this]; simp
        rw [hterm]; ring
      simp_rw [hpt]
      have hh_cont : ContinuousOn (fun x : ℝ ↦ h ((x : ℂ) + (η : ℂ) * I)) (Icc 0 1) :=
        hh_diff.continuousOn.comp (by fun_prop) fun x _ ↦ by
          simp only [U', Set.mem_ofPred_eq, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re,
            I_im, mul_one, zero_add, add_zero]
          exact hη_Ioo'
      have hh_int :
          IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (η : ℂ) * I)) volume 0 1 :=
        (hh_cont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      have hre_int :
          IntervalIntegrable (fun x : ℝ ↦ (h ((x : ℂ) + (η : ℂ) * I)).re) volume 0 1 :=
        (Complex.continuous_re.comp_continuousOn hh_cont |>.mono
          (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      rw [intervalIntegral.integral_sub hre_int intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
      have hre_comm : (∫ x in (0 : ℝ)..1, (h ((x : ℂ) + (η : ℂ) * I)).re) =
          (∫ x in (0 : ℝ)..1, h ((x : ℂ) + (η : ℂ) * I)).re :=
        Complex.reCLM.intervalIntegral_comp_comm hh_int
      rw [hre_comm, hc_comp η hη_Ioo']
    have hrat_avg :
        Real.circleAverage (∑ᶠ u, (MeromorphicOn.divisor G K u * Real.log ‖· - u‖)) 0 r =
        ∑ u ∈ S, (n u : ℝ) * max (-2 * π * η) (Real.log ‖u‖) := by
      have hsupp_sub :
          (fun u ↦ fun w : ℂ ↦
            (MeromorphicOn.divisor G K u : ℝ) * Real.log ‖w - u‖).support ⊆
          (S : Set ℂ) := by
        intro u hu
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra h0
        simp only [Function.mem_support, not_not] at h0
        apply hu
        ext w; simp [h0]
      have hfin_eq : (∑ᶠ u, (MeromorphicOn.divisor G K u * Real.log ‖· - u‖)) =
          ∑ u ∈ S,
            fun w : ℂ ↦ (MeromorphicOn.divisor G K u : ℝ) * Real.log ‖w - u‖ := by
        simpa using finsum_eq_sum_of_support_subset _ hsupp_sub
      rw [hfin_eq, Real.circleAverage_sum]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hD_nn : 0 ≤ MeromorphicOn.divisor G K u :=
          MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG_K u
        have hn_cast : (n u : ℝ) = (MeromorphicOn.divisor G K u : ℝ) := by
          dsimp [n]
          exact_mod_cast Int.toNat_of_nonneg hD_nn
        rw [← hn_cast]
        simp_rw [← smul_eq_mul]
        rw [Real.circleAverage_fun_smul, smul_eq_mul]
        congr 1
        rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr_ne]
        have hu_supp : u ∈ (MeromorphicOn.divisor G K).support :=
          (Set.Finite.mem_toFinset hD_fin).mp hu
        have hu_K : u ∈ K := (MeromorphicOn.divisor G K).supportWithinDomain hu_supp
        have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (Real.exp_pos _) (by
          by_contra! hlt; exact hu_K.2 (mem_ball_zero_iff.mpr hlt))
        rw [zero_sub, norm_neg, Real.posLog_def]
        change Real.log r + max 0 (Real.log (r⁻¹ * ‖u‖)) =
          max (-2 * π * η) (Real.log ‖u‖)
        rw [Real.log_mul (inv_ne_zero hr_ne) hu_pos.ne', Real.log_inv, Real.log_exp]
        rcases le_total (-2 * π * η) (Real.log ‖u‖) with hle | hle
        · rw [max_eq_right hle, max_eq_right (by linarith)]
          ring
        · rw [max_eq_left hle, max_eq_left (by linarith)]
          ring
      · intro u _
        have h1 : CircleIntegrable (fun w : ℂ ↦ Real.log ‖w - u‖) 0 r :=
          ((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn
            (U := sphere 0 |r|)).circleIntegrable_log_norm
        exact h1.const_mul (MeromorphicOn.divisor G K u : ℝ)
    rw [hrat_avg, hF_avg, add_comm]

/-- Convexity of the horizontal logarithmic average
$\psi(\eta) = \int_0^1 \log |g(x + i\eta)| \, dx$ of a non-identically-zero $1$-periodic
holomorphic function $g$ on $S_H$. -/
theorem periodic_jensen_convexOn {H : ℝ} {g : ℂ → ℂ} (hH : 0 < H)
    (hg_diff : DifferentiableOn ℂ g (TransferCocycle.horizontalStrip H))
    (hg_per : ∀ z ∈ TransferCocycle.horizontalStrip H, g (z + 1) = g z)
    (hg_ne : ∃ z ∈ TransferCocycle.horizontalStrip H, g z ≠ 0) :
    ConvexOn ℝ (Ioo (-H) H)
      (fun η : ℝ ↦ ∫ x in (0 : ℝ)..1, Real.log ‖g ((x : ℂ) + (η : ℂ) * I)‖) := by
  refine ⟨convex_Ioo (-H) H, fun η₁ hη₁ η₂ hη₂ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  let a := min η₁ η₂
  let b := max η₁ η₂
  have ha : -H < a := lt_min hη₁.1 hη₂.1
  have hb : b < H := max_lt hη₁.2 hη₂.2
  obtain ⟨c, m, S, n, _, hform⟩ := periodic_jensen_formula_local hH hg_diff hg_per hg_ne ha hb
    (min_le_max)
  have h1 : η₁ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have h2 : η₂ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have h12 : t₁ • η₁ + t₂ • η₂ ∈ Icc a b := (convex_Icc a b) h1 h2 ht₁ ht₂ ht12
  dsimp only
  rw [hform _ h12, hform _ h1, hform _ h2]
  simp only [smul_eq_mul]
  have hlin : c - 2 * π * (m : ℝ) * (t₁ * η₁ + t₂ * η₂) =
      t₁ * (c - 2 * π * (m : ℝ) * η₁) + t₂ * (c - 2 * π * (m : ℝ) * η₂) := by
    linear_combination -c * ht12
  have hsum :
      ∑ u ∈ S,
        (n u : ℝ) * max (-2 * π * (t₁ * η₁ + t₂ * η₂)) (Real.log ‖u‖) ≤
      t₁ * (∑ u ∈ S, (n u : ℝ) * max (-2 * π * η₁) (Real.log ‖u‖)) +
      t₂ * (∑ u ∈ S, (n u : ℝ) * max (-2 * π * η₂) (Real.log ‖u‖)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hmax : max (-2 * π * (t₁ * η₁ + t₂ * η₂)) (Real.log ‖u‖) ≤
        t₁ * max (-2 * π * η₁) (Real.log ‖u‖) +
          t₂ * max (-2 * π * η₂) (Real.log ‖u‖) := by
      rw [max_le_iff]
      constructor
      · have hle1 : -2 * π * η₁ ≤ max (-2 * π * η₁) (Real.log ‖u‖) := le_max_left _ _
        have hle2 : -2 * π * η₂ ≤ max (-2 * π * η₂) (Real.log ‖u‖) := le_max_left _ _
        nlinarith
      · have hle1 : Real.log ‖u‖ ≤ max (-2 * π * η₁) (Real.log ‖u‖) :=
          le_max_right _ _
        have hle2 : Real.log ‖u‖ ≤ max (-2 * π * η₂) (Real.log ‖u‖) :=
          le_max_right _ _
        calc Real.log ‖u‖ = t₁ * Real.log ‖u‖ + t₂ * Real.log ‖u‖ := by
              linear_combination -Real.log ‖u‖ * ht12
          _ ≤ t₁ * max (-2 * π * η₁) (Real.log ‖u‖) +
                t₂ * max (-2 * π * η₂) (Real.log ‖u‖) := by gcongr
    have hnu : (0 : ℝ) ≤ (n u : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

/-- Quantized local right-linearity of the horizontal logarithmic average: at every
$\eta \in (-H, H)$, there exist $k \in \mathbb{Z}$ and $h_0 > 0$ such that
$\psi(\eta + h) - \psi(\eta) = 2\pi k h$ for all $h \in [0, h_0]$. -/
theorem periodic_jensen_rightSlope_int {H : ℝ} {g : ℂ → ℂ} (hH : 0 < H)
    (hg_diff : DifferentiableOn ℂ g (TransferCocycle.horizontalStrip H))
    (hg_per : ∀ z ∈ TransferCocycle.horizontalStrip H, g (z + 1) = g z)
    (hg_ne : ∃ z ∈ TransferCocycle.horizontalStrip H, g z ≠ 0)
    {η : ℝ} (hη : η ∈ Ioo (-H) H) :
    ∃ (k : ℤ) (h₀ : ℝ), 0 < h₀ ∧ η + h₀ < H ∧
      ∀ h ∈ Icc (0 : ℝ) h₀,
        (∫ x in (0 : ℝ)..1, Real.log ‖g ((x : ℂ) + ((η + h : ℝ) : ℂ) * I)‖) -
        (∫ x in (0 : ℝ)..1, Real.log ‖g ((x : ℂ) + (η : ℂ) * I)‖) =
          2 * π * (k : ℝ) * h := by
  set δ : ℝ := (H - η) / 2 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith [hη.2]
  have hηδ_lt : η + δ < H := by rw [hδ_def]; linarith [hη.2]
  obtain ⟨c, m, S, n, _, hform⟩ := periodic_jensen_formula_local hH hg_diff hg_per hg_ne
    (a := η) (b := η + δ) hη.1 hηδ_lt (by linarith)
  let Spos : Finset ℂ := S.filter (fun u ↦ Real.log ‖u‖ < -2 * π * η)
  have hgap : ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ δ ∧
      ∀ u ∈ Spos, 2 * π * h₀ ≤ -2 * π * η - Real.log ‖u‖ := by
    by_cases hne : Spos.Nonempty
    · let gaps : Finset ℝ := Spos.image (fun u ↦ (-2 * π * η - Real.log ‖u‖) / (2 * π))
      have hgaps_ne : gaps.Nonempty := hne.image _
      set g₀ : ℝ := gaps.min' hgaps_ne with hg₀_def
      have hg₀_pos : 0 < g₀ := by
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne)
        have hlt : Real.log ‖u‖ < -2 * π * η := (Finset.mem_filter.mp hu).2
        rw [hg₀_def, ← heq]
        exact div_pos (sub_pos.mpr hlt) (by positivity)
      refine ⟨min δ g₀, lt_min hδ_pos hg₀_pos, min_le_left _ _, fun u hu ↦ ?_⟩
      have hle : min δ g₀ ≤ (-2 * π * η - Real.log ‖u‖) / (2 * π) :=
        (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu))
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp hle
      linarith
    · refine ⟨δ, hδ_pos, le_rfl, fun u hu ↦ False.elim (hne ⟨u, hu⟩)⟩
  obtain ⟨h₀, hh₀_pos, hh₀_le, hSpos_gap⟩ := hgap
  let k : ℤ := -m - ∑ u ∈ Spos, (n u : ℤ)
  refine ⟨k, h₀, hh₀_pos, by linarith, fun h hh ↦ ?_⟩
  have hη_mem : η ∈ Icc η (η + δ) := ⟨le_rfl, by linarith⟩
  have hηh_mem : η + h ∈ Icc η (η + δ) :=
    ⟨by linarith [hh.1], by linarith [hh.2, hh₀_le]⟩
  rw [hform _ hηh_mem, hform _ hη_mem]
  have hdiff_sum :
      (∑ u ∈ S, (n u : ℝ) * max (-2 * π * (η + h)) (Real.log ‖u‖)) -
      (∑ u ∈ S, (n u : ℝ) * max (-2 * π * η) (Real.log ‖u‖)) =
        -(2 * π * h) * ∑ u ∈ Spos, (n u : ℝ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsplit : ∑ u ∈ S, ((n u : ℝ) * max (-2 * π * (η + h)) (Real.log ‖u‖) -
        (n u : ℝ) * max (-2 * π * η) (Real.log ‖u‖)) =
        ∑ u ∈ Spos, ((n u : ℝ) * max (-2 * π * (η + h)) (Real.log ‖u‖) -
          (n u : ℝ) * max (-2 * π * η) (Real.log ‖u‖)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ ?_).symm
      have hge : -2 * π * η ≤ Real.log ‖u‖ := by
        by_contra! hlt
        exact hnot (Finset.mem_filter.mpr ⟨hu, hlt⟩)
      have hge2 : -2 * π * (η + h) ≤ Real.log ‖u‖ := by nlinarith [Real.pi_pos, hh.1]
      rw [max_eq_right hge, max_eq_right hge2, sub_self]
    rw [hsplit]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hlt : Real.log ‖u‖ < -2 * π * η := (Finset.mem_filter.mp hu).2
    have hle1 : Real.log ‖u‖ ≤ -2 * π * (η + h) := by
      have := hSpos_gap u hu
      nlinarith [Real.pi_pos, hh.2]
    rw [max_eq_left hlt.le, max_eq_left hle1]
    ring
  have hk_cast : (k : ℝ) = -(m : ℝ) - ∑ u ∈ Spos, (n u : ℝ) := by
    dsimp [k]; push_cast; rfl
  rw [hk_cast]
  linarith [hdiff_sum]

/-- Horizontal interval integrability of $x \mapsto \log |g(x + i\eta)|$ on any $[a, b]$ for a
$1$-periodic holomorphic function $g$ on $S_H$ and $\eta \in (-H, H)$. -/
theorem periodic_log_norm_intervalIntegrable {H : ℝ} {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (TransferCocycle.horizontalStrip H))
    (hg_per : ∀ z ∈ TransferCocycle.horizontalStrip H, g (z + 1) = g z)
    {η : ℝ} (hη : η ∈ Ioo (-H) H) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log ‖g ((x : ℂ) + (η : ℂ) * I)‖) volume a b := by
  let G : ℂ → ℂ := Function.Periodic.cuspFunction 1 g
  set r : ℝ := Real.exp (-2 * π * η)
  have hr_pos : 0 < r := Real.exp_pos _
  have hG_ana := analyticOnNhd_cuspFunction_annulus hg_diff hg_per
  have hsph_sub : sphere (0 : ℂ) |r| ⊆
      ball (0 : ℂ) (Real.exp (2 * π * H)) \ closedBall (0 : ℂ) (Real.exp (-2 * π * H)) := by
    intro w hw
    rw [abs_of_pos hr_pos, mem_sphere_zero_iff_norm] at hw
    refine ⟨mem_ball_zero_iff.mpr ?_, fun hle ↦ ?_⟩
    · rw [hw]; exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, hη.1])
    · rw [mem_closedBall_zero_iff, hw] at hle
      linarith [Real.exp_lt_exp.mpr (show -2 * π * H < -2 * π * η by
        nlinarith [Real.pi_pos, hη.2])]
  have hci : CircleIntegrable (fun w ↦ Real.log ‖G w‖) 0 r :=
    (hG_ana.mono hsph_sub).meromorphicOn.circleIntegrable_log_norm
  have hint_01 : IntervalIntegrable
      (fun x : ℝ ↦ Real.log ‖g ((x : ℂ) + (η : ℂ) * I)‖) volume 0 1 := by
    have hcomp : IntervalIntegrable
        (fun x : ℝ ↦ Real.log ‖G (circleMap 0 r (2 * π * x))‖) volume 0 1 := by
      have h1 := IntervalIntegrable.comp_mul_left hci (c := 2 * π)
      simpa [zero_div, div_self (show (2 * π : ℝ) ≠ 0 by positivity)] using h1
    refine hcomp.congr fun x _ ↦ ?_
    have hcircle : Function.Periodic.qParam 1 ((x : ℂ) + (η : ℂ) * I) =
        circleMap 0 r (2 * π * x) := by
      rw [Function.Periodic.qParam, circleMap, zero_add, Complex.ofReal_one, div_one,
        show (r : ℂ) = Complex.exp (-2 * π * η : ℝ) from Complex.ofReal_exp _,
        ← Complex.exp_add]
      congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
    dsimp only [G]
    rw [← hcircle, cuspFunction_qParam_eq_on_strip hg_per
      (TransferCocycle.slice_mem_horizontalStrip hη x)]
  have hper_f : Function.Periodic (fun x : ℝ ↦ Real.log ‖g ((x : ℂ) + (η : ℂ) * I)‖) 1 := by
    intro x
    dsimp only
    rw [show ((x + 1 : ℝ) : ℂ) + (η : ℂ) * I = ((x : ℂ) + (η : ℂ) * I) + 1 by push_cast; ring,
      hg_per _ (TransferCocycle.slice_mem_horizontalStrip hη x)]
  exact hper_f.intervalIntegrable₀ one_ne_zero hint_01 a b

end PeriodicJensen

/-! ### 2. Disk Mean-Value Inequality and Square Excess Bound -/

section DiskMeanValue

private lemma intervalIntegral_le_toReal_lintegral_of_nonneg {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x ∈ Ioc a b, 0 ≤ φ x) :
    (∫ x in a..b, φ x) ≤ (∫⁻ x in Ioc a b, ENNReal.ofReal (φ x)).toReal := by
  rw [intervalIntegral.integral_of_le hab]
  by_cases hint : IntegrableOn φ (Ioc a b) volume
  · rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc hφ_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc hφ_nn)]
  · rw [integral_undef hint]
    exact ENNReal.toReal_nonneg

/-- Disk mean-value inequality for a holomorphic function $f$ on `closedBall z₀ r` ($r > 0$):
if $f(z_0) \neq 0$ and $M - \log |f(z)| \ge 0$ on `closedBall z₀ r`, then the integral of
$M - \log |f(z_0 + x + iy)|$ over the inscribed square $[-r/2, r/2]^2$ is at most
$\pi r^2 (M - \log |f(z_0)|)$. -/
theorem square_integral_sub_log_norm_le {f : ℂ → ℂ} {z₀ : ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall z₀ r)) (hfz₀ : f z₀ ≠ 0)
    (hM : ∀ w ∈ closedBall z₀ r, Real.log ‖f w‖ ≤ M) :
    (∫ v in (-r / 2)..(r / 2), ∫ u in (-r / 2)..(r / 2),
        (M - Real.log ‖f (z₀ + (u : ℂ) + (v : ℂ) * I)‖)) ≤
      π * r ^ 2 * (M - Real.log ‖f z₀‖) := by
  classical
  let f0 : ℂ → ℂ := (ball (0 : ℂ) r).piecewise (fun w ↦ f (z₀ + w)) (fun _ ↦ 0)
  have hf0_cont : ContinuousOn (fun w ↦ f (z₀ + w)) (ball (0 : ℂ) r) :=
    (hf.continuousOn.mono ball_subset_closedBall).comp
      (continuousOn_const.add continuousOn_id) fun w hw ↦ by
        simpa [mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hw
  have hf0_meas : Measurable f0 :=
    hf0_cont.measurable_piecewise continuousOn_const measurableSet_ball
  let h : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) r).indicator (fun w ↦ ENNReal.ofReal (M - Real.log ‖f0 w‖))
  have hmeas_h : Measurable h :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.sub (Real.measurable_log.comp
        (continuous_norm.measurable.comp hf0_meas)))).indicator measurableSet_ball
  have h_apply_ball :
      ∀ w ∈ ball (0 : ℂ) r, h w = ENNReal.ofReal (M - Real.log ‖f (z₀ + w)‖) := by
    intro w hw; simp [h, f0, hw]
  have hM0_nn : 0 ≤ M - Real.log ‖f z₀‖ :=
    sub_nonneg.mpr (hM z₀ (mem_closedBall_self hr.le))
  have hpolar_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact hcont.measurable
  -- Step 1: Bound `∫⁻ w : ℂ, h w` via polar coordinates and circle Jensen's inequality
  have hdisk_bound :
      (∫⁻ w : ℂ, h w) ≤ ENNReal.ofReal (π * r ^ 2 * (M - Real.log ‖f z₀‖)) := by
    rw [← Complex.lintegral_comp_polarCoord_symm h, polarCoord_target, Measure.volume_eq_prod,
      MeasureTheory.setLIntegral_prod]
    · simp_rw [smul_eq_mul]
      have h1 : (∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ * h (Complex.polarCoord.symm (ρ, θ))) =
          ∫⁻ ρ in Ioo (0 : ℝ) r, ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ * h (Complex.polarCoord.symm (ρ, θ)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun ρ ↦ ?_
        by_cases hρ : ρ ∈ Ioo (0 : ℝ) r
        · simp [hρ, hρ.1]
        · by_cases hρ0 : 0 < ρ
          · have hge : r ≤ ρ := by by_contra! hlt; exact hρ ⟨hρ0, hlt⟩
            simp only [Set.indicator_of_notMem hρ, Set.indicator_of_mem (mem_Ioi.mpr hρ0)]
            have hmeas_θ : Measurable (fun θ : ℝ ↦
                ENNReal.ofReal ρ * h (Complex.polarCoord.symm (ρ, θ))) :=
              measurable_const.mul
                (hmeas_h.comp (hpolar_meas.comp (measurable_const.prodMk measurable_id)))
            refine (lintegral_eq_zero_iff hmeas_θ).mpr ?_
            filter_upwards with θ
            have hnot : Complex.polarCoord.symm (ρ, θ) ∉ ball (0 : ℂ) r := by
              rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ0, not_lt]
              exact hge
            dsimp only [h]
            rw [Set.indicator_of_notMem hnot, mul_zero]; rfl
          · simp [hρ, hρ0]
      rw [h1]
      have h2 : ∀ ρ ∈ Ioo (0 : ℝ) r,
          (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * h (Complex.polarCoord.symm (ρ, θ))) ≤
            ENNReal.ofReal ρ * ENNReal.ofReal (2 * π * (M - Real.log ‖f z₀‖)) := by
        intro ρ hρ
        have hmeas_θ : Measurable (fun θ : ℝ ↦ h (Complex.polarCoord.symm (ρ, θ))) :=
          hmeas_h.comp (hpolar_meas.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_const_mul _ hmeas_θ]
        gcongr
        have hmem_ball :
            ∀ θ : ℝ, Complex.polarCoord.symm (ρ, θ) ∈ ball (0 : ℂ) r := fun θ ↦ by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hρ.1]
          exact hρ.2
        have hpolar_eq :
            ∀ θ : ℝ, z₀ + Complex.polarCoord.symm (ρ, θ) = circleMap z₀ ρ θ := by
          intro θ
          rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
          push_cast; ring
        have hcongr_θ :
            (∫⁻ θ in Ioo (-π) π, h (Complex.polarCoord.symm (ρ, θ))) =
            ∫⁻ θ in Ioc (-π) π,
              ENNReal.ofReal (M - Real.log ‖f (circleMap z₀ ρ θ)‖) := by
          rw [MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ioc]
          refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
          rw [h_apply_ball _ (hmem_ball θ), hpolar_eq θ]
        rw [hcongr_θ]
        have hf_sub : AnalyticOnNhd ℂ f (closedBall z₀ |ρ|) :=
          hf.mono (by rw [abs_of_pos hρ.1]; exact closedBall_subset_closedBall hρ.2.le)
        have hci : CircleIntegrable (fun w ↦ Real.log ‖f w‖) z₀ ρ :=
          (hf_sub.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
        have hper_log :
            Function.Periodic (fun θ ↦ M - Real.log ‖f (circleMap z₀ ρ θ)‖) (2 * π) := by
          intro θ
          have hcm : circleMap z₀ ρ (θ + 2 * π) = circleMap z₀ ρ θ := by
            rw [circleMap, circleMap]
            congr 1; congr 1
            push_cast
            rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          dsimp only
          rw [hcm]
        have hint_02pi : IntervalIntegrable (fun θ ↦ M - Real.log ‖f (circleMap z₀ ρ θ)‖)
            volume 0 (2 * π) := intervalIntegrable_const.sub hci
        have hint_pipi : IntervalIntegrable (fun θ ↦ M - Real.log ‖f (circleMap z₀ ρ θ)‖)
            volume (-π) π :=
          hper_log.intervalIntegrable₀ (by positivity) hint_02pi (-π) π
        have hint_Ioc : IntegrableOn (fun θ ↦ M - Real.log ‖f (circleMap z₀ ρ θ)‖)
            (Ioc (-π) π) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp hint_pipi
        have hnn_θ :
            ∀ θ ∈ Ioc (-π) π, 0 ≤ M - Real.log ‖f (circleMap z₀ ρ θ)‖ := by
          intro θ _
          refine sub_nonneg.mpr (hM _ ?_)
          rw [← hpolar_eq θ]
          have := ball_subset_closedBall (hmem_ball θ)
          simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.mp this
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ioc
          (ae_restrict_of_forall_mem measurableSet_Ioc hnn_θ),
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        have hper_eq : (∫ θ in (-π)..π, (M - Real.log ‖f (circleMap z₀ ρ θ)‖)) =
            ∫ θ in (0 : ℝ)..(2 * π), (M - Real.log ‖f (circleMap z₀ ρ θ)‖) := by
          have h := hper_log.intervalIntegral_add_eq (-π) 0
          simpa [show -π + 2 * π = π by ring, zero_add] using h
        rw [hper_eq, intervalIntegral.integral_sub intervalIntegrable_const hci,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hjensen := hf_sub.le_circleAverage_log_norm hρ.1.ne'
        have hord0 : analyticOrderNatAt f z₀ = 0 :=
          by_contra fun hne ↦ hfz₀ (apply_eq_zero_of_analyticOrderNatAt_ne_zero hne)
        have htrail : meromorphicTrailingCoeffAt f z₀ = f z₀ :=
          (hf z₀ (mem_closedBall_self hr.le)).meromorphicTrailingCoeffAt_of_ne_zero hfz₀
        rw [hord0, htrail, Nat.cast_zero, zero_mul, zero_add, Real.circleAverage_def,
          smul_eq_mul] at hjensen
        have h2pi_pos : 0 < 2 * π := by positivity
        have hint_ge : 2 * π * Real.log ‖f z₀‖ ≤
            ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖f (circleMap z₀ ρ θ)‖ := by
          have := mul_le_mul_of_nonneg_left hjensen h2pi_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul] at this
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc (∫⁻ ρ in Ioo (0 : ℝ) r, ∫⁻ θ in Ioo (-π) π,
              ENNReal.ofReal ρ * h (Complex.polarCoord.symm (ρ, θ)))
          ≤ ∫⁻ ρ in Ioo (0 : ℝ) r,
              ENNReal.ofReal ρ * ENNReal.ofReal (2 * π * (M - Real.log ‖f z₀‖)) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo h2)
        _ = (∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ρ) *
              ENNReal.ofReal (2 * π * (M - Real.log ‖f z₀‖)) :=
            lintegral_mul_const _ (ENNReal.measurable_ofReal)
        _ = ENNReal.ofReal (r ^ 2 / 2) * ENNReal.ofReal (2 * π * (M - Real.log ‖f z₀‖)) := by
            congr 1
            rw [MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ioc]
            have hint_ρ : IntegrableOn (fun ρ : ℝ ↦ ρ) (Ioc 0 r) volume :=
              continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
            rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_ρ
              (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hρ ↦ hρ.1.le),
              ← intervalIntegral.integral_of_le hr.le, integral_id]
            ring_nf
        _ = ENNReal.ofReal (π * r ^ 2 * (M - Real.log ‖f z₀‖)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    · exact ((ENNReal.measurable_ofReal.comp measurable_fst).smul
        (hmeas_h.comp hpolar_meas)).aemeasurable
  -- Step 2: Compare the inscribed square `[-r/2, r/2]^2` to the disk `ball 0 r`
  have hsq_mem : ∀ u ∈ Ioc (-r / 2) (r / 2), ∀ v ∈ Ioc (-r / 2) (r / 2),
      (u : ℂ) + (v : ℂ) * I ∈ ball (0 : ℂ) r := by
    intro u hu v hv
    rw [mem_ball_zero_iff, Complex.norm_def]
    have hnsq : Complex.normSq ((u : ℂ) + (v : ℂ) * I) = u ^ 2 + v ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [hnsq, Real.sqrt_lt' hr]
    have hu2 : u ^ 2 ≤ (r / 2) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos (half_pos hr)]; exact abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)
    have hv2 : v ^ 2 ≤ (r / 2) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos (half_pos hr)]; exact abs_le.mpr ⟨by linarith [hv.1], hv.2⟩)
    nlinarith
  let ψ : ℝ → ℝ → ℝ :=
    fun v u ↦ M - Real.log ‖f (z₀ + (u : ℂ) + (v : ℂ) * I)‖
  have hsq_lint : (∫⁻ v in Ioc (-r / 2) (r / 2), ∫⁻ u in Ioc (-r / 2) (r / 2),
        ENNReal.ofReal (ψ v u)) ≤ ∫⁻ w : ℂ, h w := by
    have hswap : (∫⁻ v in Ioc (-r / 2) (r / 2), ∫⁻ u in Ioc (-r / 2) (r / 2),
          ENNReal.ofReal (ψ v u)) =
        ∫⁻ p in Ioc (-r / 2) (r / 2) ×ˢ Ioc (-r / 2) (r / 2),
          h ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
      symm
      rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod_symm]
      · refine setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
        refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        rw [h_apply_ball _ (hsq_mem u hu v hv)]
        dsimp [ψ]; rw [add_assoc]
      · exact (hmeas_h.comp ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const)).measurable).aemeasurable
    rw [hswap]
    have heq_map :
        (∫⁻ w : ℂ, h w) = ∫⁻ p : ℝ × ℝ, h ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
      rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
      refine lintegral_congr fun p ↦ ?_
      congr 1
      exact Complex.equivRealProd_symm_apply p
    rw [heq_map]
    exact setLIntegral_le_lintegral _ _
  have hsq_bound : (∫⁻ v in Ioc (-r / 2) (r / 2), ∫⁻ u in Ioc (-r / 2) (r / 2),
      ENNReal.ofReal (ψ v u)) ≤ ENNReal.ofReal (π * r ^ 2 * (M - Real.log ‖f z₀‖)) :=
    hsq_lint.trans hdisk_bound
  -- Step 3: Convert lintegral bound to iterated intervalIntegral bound
  have hψ_nn : ∀ v ∈ Ioc (-r / 2) (r / 2), ∀ u ∈ Ioc (-r / 2) (r / 2), 0 ≤ ψ v u := by
    intro v hv u hu
    dsimp [ψ]
    have hmem := ball_subset_closedBall (hsq_mem u hu v hv)
    refine sub_nonneg.mpr (hM _ ?_)
    rw [add_assoc]
    simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.mp hmem
  have hinner_le : ∀ᵐ v ∂(volume.restrict (Ioc (-r / 2) (r / 2))),
      (∫ u in (-r / 2)..(r / 2), ψ v u) ≤
        (∫⁻ u in Ioc (-r / 2) (r / 2), ENNReal.ofReal (ψ v u)).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact intervalIntegral_le_toReal_lintegral_of_nonneg (by linarith) (hψ_nn v hv)
  have houter_nn :
      ∀ v ∈ Ioc (-r / 2) (r / 2), 0 ≤ ∫ u in (-r / 2)..(r / 2), ψ v u := fun v hv ↦ by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_nonneg measurableSet_Ioc (hψ_nn v hv)
  have hofReal_le : (∫⁻ v in Ioc (-r / 2) (r / 2),
        ENNReal.ofReal (∫ u in (-r / 2)..(r / 2), ψ v u)) ≤
      ∫⁻ v in Ioc (-r / 2) (r / 2),
        ∫⁻ u in Ioc (-r / 2) (r / 2), ENNReal.ofReal (ψ v u) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hinner_le] with v hle
    exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_toReal_le
  calc (∫ v in (-r / 2)..(r / 2), ∫ u in (-r / 2)..(r / 2), ψ v u)
      ≤ (∫⁻ v in Ioc (-r / 2) (r / 2),
          ENNReal.ofReal (∫ u in (-r / 2)..(r / 2), ψ v u)).toReal :=
        intervalIntegral_le_toReal_lintegral_of_nonneg (by linarith) houter_nn
    _ ≤ (ENNReal.ofReal (π * r ^ 2 * (M - Real.log ‖f z₀‖))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hofReal_le.trans hsq_bound)
    _ = π * r ^ 2 * (M - Real.log ‖f z₀‖) :=
        ENNReal.toReal_ofReal (by positivity)

end DiskMeanValue

end Dynamics
