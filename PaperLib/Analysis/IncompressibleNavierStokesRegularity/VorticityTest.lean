module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Truncated Power Test Functions for Vorticity Moser Iteration

Constructs the family of $C^\infty$ truncated power test functions $h_{p,M}, \psi_{p,M},
\Phi_{p,M}, H_{p,M}$ and establishes the key convexity, growth, and truncation bounds used
in the Moser $L^\infty$ iteration for the vertical vorticity.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Topology

/-! ### 2. Smooth truncated power test functions -/

/-- Canonical unit bump function on $\mathbb{R}$ equal to $1$ on $[-1, 1]$ and supported in
$[-2, 2]$. -/
def vortBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Unbounded smooth weight $h_p(t) = p ((p - 1) t^2 + 1) (t^2 + 1)^{(p - 4)/2}$. -/
def vortHWeightInf (p t : ℝ) : ℝ :=
  p * ((p - 1) * t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2)

lemma vortHWeightInf_def (p t : ℝ) :
    vortHWeightInf p t = p * ((p - 1) * t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2) := rfl

/-- Truncated smooth weight $h_{p,M}(t) = \rho(t / M) h_p(t)$ ($M \ge 1$). -/
def vortHWeight (p M t : ℝ) : ℝ :=
  vortBump (t / M) * vortHWeightInf p t

/-- Antiderivative $\psi_{p,M}(y) = \int_0^y h_{p,M}(t)\,dt$. -/
def vortPsi (p M y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, vortHWeight p M t

/-- Convex integral $\Phi_{p,M}(y) = \int_0^y \psi_{p,M}(t)\,dt$. -/
def vortPhi (p M y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, vortPsi p M t

lemma vortPhi_def (p M y : ℝ) :
    vortPhi p M y = ∫ t in (0 : ℝ)..y, vortPsi p M t := rfl

/-- Energy-gradient test function $H_{p,M}(y) = \int_0^y \sqrt{h_{p,M}(t)}\,dt$. -/
def vortG (p M y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, Real.sqrt (vortHWeight p M t)

lemma vortG_def (p M y : ℝ) :
    vortG p M y = ∫ t in (0 : ℝ)..y, Real.sqrt (vortHWeight p M t) := rfl

/-- Unbounded limit $H_p(y) = \int_0^y \sqrt{h_p(t)}\,dt$. -/
def vortGInf (p y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, Real.sqrt (vortHWeightInf p t)

lemma vortGInf_def (p y : ℝ) :
    vortGInf p y = ∫ t in (0 : ℝ)..y, Real.sqrt (vortHWeightInf p t) := rfl

@[simp] lemma vortPsi_zero (p M : ℝ) : vortPsi p M 0 = 0 := intervalIntegral.integral_same

@[simp] lemma vortPhi_zero (p M : ℝ) : vortPhi p M 0 = 0 := intervalIntegral.integral_same

@[simp] lemma vortG_zero (p M : ℝ) : vortG p M 0 = 0 := intervalIntegral.integral_same

lemma vortHWeightInf_pos {p : ℝ} (hp : 7 / 5 ≤ p) (t : ℝ) : 0 < vortHWeightInf p t := by
  dsimp only [vortHWeightInf]
  have hp1 : 0 ≤ p - 1 := by linarith
  have h1 : 0 < (p - 1) * t ^ 2 + 1 := by positivity
  have h2 : 0 < t ^ 2 + 1 := by positivity
  exact mul_pos (mul_pos (by linarith) h1) (Real.rpow_pos_of_pos h2 _)

lemma vortHWeight_nonneg {p : ℝ} (hp : 7 / 5 ≤ p) (M t : ℝ) : 0 ≤ vortHWeight p M t :=
  mul_nonneg vortBump.nonneg (vortHWeightInf_pos hp t).le

lemma vortHWeight_le_inf {p : ℝ} (hp : 7 / 5 ≤ p) (M t : ℝ) :
    vortHWeight p M t ≤ vortHWeightInf p t := by
  dsimp only [vortHWeight]
  exact mul_le_of_le_one_left (vortHWeightInf_pos hp t).le vortBump.le_one

lemma vortHWeight_even (p M t : ℝ) : vortHWeight p M (-t) = vortHWeight p M t := by
  dsimp only [vortHWeight, vortHWeightInf]
  rw [neg_div, vortBump.neg, neg_sq]

lemma vortHWeight_eq_inf_of_abs_le {p M : ℝ} (hM : 0 < M) {t : ℝ} (ht : |t| ≤ M) :
    vortHWeight p M t = vortHWeightInf p t := by
  dsimp only [vortHWeight]
  have hmem : t / M ∈ closedBall (0 : ℝ) vortBump.rIn := by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hM]
    exact (div_le_one hM).mpr ht
  rw [vortBump.one_of_mem_closedBall hmem, one_mul]

lemma vortHWeight_eq_zero_of_le_abs {p M : ℝ} (hM : 0 < M) {t : ℝ} (ht : 2 * M ≤ |t|) :
    vortHWeight p M t = 0 := by
  dsimp only [vortHWeight]
  have hdist : vortBump.rOut ≤ dist (t / M) 0 := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hM]
    exact (le_div_iff₀ hM).mpr ht
  rw [vortBump.zero_of_le_dist hdist, zero_mul]

lemma contDiff_vortHWeightInf (p : ℝ) : ContDiff ℝ ∞ (vortHWeightInf p) := by
  have hbase : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 2 + 1) := (contDiff_id.pow 2).add contDiff_const
  have hrpow : ContDiff ℝ ∞ (fun t : ℝ ↦ (t ^ 2 + 1) ^ ((p - 4) / 2)) :=
    hbase.rpow_const_of_ne (p := (p - 4) / 2) fun t ↦ by positivity
  exact (contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const)).mul
    hrpow

lemma contDiff_vortHWeight (p M : ℝ) : ContDiff ℝ ∞ (vortHWeight p M) := by
  have hb : ContDiff ℝ ∞ (fun t : ℝ ↦ vortBump (t / M)) :=
    vortBump.contDiff.comp (contDiff_id.div_const M)
  exact hb.mul (contDiff_vortHWeightInf p)

lemma hasDerivAt_vortPsi (p M y : ℝ) :
    HasDerivAt (vortPsi p M) (vortHWeight p M y) y :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_vortHWeight p M).continuous.intervalIntegrable 0 y)
    ((contDiff_vortHWeight p M).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_vortHWeight p M).continuous.continuousAt

lemma contDiff_vortPsi (p M : ℝ) : ContDiff ℝ ∞ (vortPsi p M) := by
  have hder : deriv (vortPsi p M) = vortHWeight p M := funext fun y ↦
    (hasDerivAt_vortPsi p M y).deriv
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun y ↦ (hasDerivAt_vortPsi p M y).differentiableAt, hder ▸ contDiff_vortHWeight p M⟩

lemma hasDerivAt_vortPhi (p M y : ℝ) :
    HasDerivAt (vortPhi p M) (vortPsi p M y) y :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_vortPsi p M).continuous.intervalIntegrable 0 y)
    ((contDiff_vortPsi p M).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_vortPsi p M).continuous.continuousAt

lemma contDiff_vortPhi (p M : ℝ) : ContDiff ℝ ∞ (vortPhi p M) := by
  have hder : deriv (vortPhi p M) = vortPsi p M := funext fun y ↦
    (hasDerivAt_vortPhi p M y).deriv
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun y ↦ (hasDerivAt_vortPhi p M y).differentiableAt, hder ▸ contDiff_vortPsi p M⟩

lemma hasDerivAt_vortG (p M y : ℝ) :
    HasDerivAt (vortG p M) (Real.sqrt (vortHWeight p M y)) y := by
  have hc : Continuous (fun t ↦ Real.sqrt (vortHWeight p M t)) :=
    (contDiff_vortHWeight p M).continuous.sqrt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma vortPsi_odd (p M y : ℝ) : vortPsi p M (-y) = -vortPsi p M y := by
  dsimp only [vortPsi]
  calc ∫ t in (0 : ℝ)..(-y), vortHWeight p M t
      = ∫ t in (-0 : ℝ)..(-y), vortHWeight p M t := by rw [neg_zero]
    _ = -∫ t in (-y)..(-0 : ℝ), vortHWeight p M t := intervalIntegral.integral_symm (-y) (-0)
    _ = -∫ t in (0 : ℝ)..y, vortHWeight p M (-t) := by
        congr 1; exact (intervalIntegral.integral_comp_neg (vortHWeight p M)).symm
    _ = -∫ t in (0 : ℝ)..y, vortHWeight p M t := by
        simp only [vortHWeight_even]

lemma vortPhi_even (p M y : ℝ) : vortPhi p M (-y) = vortPhi p M y := by
  dsimp only [vortPhi]
  calc ∫ t in (0 : ℝ)..(-y), vortPsi p M t
      = ∫ t in (-0 : ℝ)..(-y), vortPsi p M t := by rw [neg_zero]
    _ = -∫ t in (-y)..(-0 : ℝ), vortPsi p M t := intervalIntegral.integral_symm (-y) (-0)
    _ = -∫ t in (0 : ℝ)..y, vortPsi p M (-t) := by
        congr 1; exact (intervalIntegral.integral_comp_neg (vortPsi p M)).symm
    _ = -∫ t in (0 : ℝ)..y, -vortPsi p M t := by
        congr 1; exact intervalIntegral.integral_congr fun x _ ↦ vortPsi_odd p M x
    _ = ∫ t in (0 : ℝ)..y, vortPsi p M t := by rw [intervalIntegral.integral_neg, neg_neg]

lemma vortG_odd (p M y : ℝ) : vortG p M (-y) = -vortG p M y := by
  dsimp only [vortG]
  calc ∫ t in (0 : ℝ)..(-y), Real.sqrt (vortHWeight p M t)
      = ∫ t in (-0 : ℝ)..(-y), Real.sqrt (vortHWeight p M t) := by rw [neg_zero]
    _ = -∫ t in (-y)..(-0 : ℝ), Real.sqrt (vortHWeight p M t) :=
        intervalIntegral.integral_symm (-y) (-0)
    _ = -∫ t in (0 : ℝ)..y, Real.sqrt (vortHWeight p M (-t)) := by
        congr 1
        exact (intervalIntegral.integral_comp_neg (fun t ↦ Real.sqrt (vortHWeight p M t))).symm
    _ = -∫ t in (0 : ℝ)..y, Real.sqrt (vortHWeight p M t) := by
        simp only [vortHWeight_even]

lemma vortPsi_nonneg_of_nonneg {p : ℝ} (hp : 7 / 5 ≤ p) (M : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ vortPsi p M y :=
  intervalIntegral.integral_nonneg hy fun t _ ↦ vortHWeight_nonneg hp M t

lemma vortPhi_nonneg {p : ℝ} (hp : 7 / 5 ≤ p) (M : ℝ) (y : ℝ) : 0 ≤ vortPhi p M y := by
  rcases le_total 0 y with hy | hy
  · exact intervalIntegral.integral_nonneg hy fun t ht ↦ vortPsi_nonneg_of_nonneg hp M ht.1
  · rw [← vortPhi_even]
    exact intervalIntegral.integral_nonneg (neg_nonneg.mpr hy)
      fun t ht ↦ vortPsi_nonneg_of_nonneg hp M ht.1

lemma vortPsi_bdd {p : ℝ} (hp : 7 / 5 ≤ p) {M : ℝ} (hM : 0 < M) :
    ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ y : ℝ, |vortPsi p M y| ≤ Cψ := by
  refine ⟨vortPsi p M (2 * M), vortPsi_nonneg_of_nonneg hp M (by linarith), fun y ↦ ?_⟩
  wlog hy : 0 ≤ y generalizing y
  · rw [← abs_neg, ← vortPsi_odd]; exact this (-y) (by linarith)
  rw [abs_of_nonneg (vortPsi_nonneg_of_nonneg hp M hy)]
  have hc := (contDiff_vortHWeight p M).continuous
  rcases le_total y (2 * M) with hle | hge
  · dsimp only [vortPsi]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 y)
      (hc.intervalIntegrable y (2 * M))]
    have hnn : 0 ≤ ∫ t in y..(2 * M), vortHWeight p M t ∂volume :=
      intervalIntegral.integral_nonneg hle fun t _ ↦ vortHWeight_nonneg hp M t
    linarith
  · dsimp only [vortPsi]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (2 * M))
      (hc.intervalIntegrable (2 * M) y)]
    have hz : ∫ t in (2 * M)..y, vortHWeight p M t = 0 := by
      have hcon : ∫ t in (2 * M)..y, vortHWeight p M t = ∫ t in (2 * M)..y, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hge] at ht
          exact vortHWeight_eq_zero_of_le_abs hM
            (by rw [abs_of_nonneg (by linarith [ht.1, hM])]; exact ht.1)
      rw [hcon, intervalIntegral.integral_zero]
    rw [hz, add_zero]

lemma vortG_lipschitz {p : ℝ} {M : ℝ} (hM : 0 < M) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ y₁ y₂ : ℝ, |vortG p M y₁ - vortG p M y₂| ≤ CG * |y₁ - y₂| := by
  obtain ⟨CG, hCG_pos, hCG⟩ : ∃ CG : ℝ, 0 ≤ CG ∧
      ∀ t : ℝ, Real.sqrt (vortHWeight p M t) ≤ CG := by
    have hc : Continuous (fun t ↦ Real.sqrt (vortHWeight p M t)) :=
      (contDiff_vortHWeight p M).continuous.sqrt
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn : ContinuousOn _ (Icc (-(2 * M)) (2 * M)))
    refine ⟨max B 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : |t| ≤ 2 * M
    · have hmem : t ∈ Icc (-(2 * M)) (2 * M) := abs_le.mp ht
      exact (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hB t hmem)).trans
        (le_max_left _ _)
    · rw [not_le] at ht
      rw [vortHWeight_eq_zero_of_le_abs hM ht.le, Real.sqrt_zero]
      exact le_max_right _ _
  refine ⟨CG, hCG_pos, fun y₁ y₂ ↦ ?_⟩
  have hder : ∀ x ∈ univ, HasDerivAt (vortG p M) (Real.sqrt (vortHWeight p M x)) x :=
    fun x _ ↦ hasDerivAt_vortG p M x
  have hnorm : ∀ x ∈ univ, ‖Real.sqrt (vortHWeight p M x)‖ ≤ CG := fun x _ ↦ by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hCG x
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hder x hx).hasDerivWithinAt) hnorm convex_univ (mem_univ y₂) (mem_univ y₁)

private lemma hasDerivAt_vortPsiInf (p t : ℝ) :
    HasDerivAt (fun s ↦ p * s * (s ^ 2 + 1) ^ ((p - 2) / 2)) (vortHWeightInf p t) t := by
  have hpos : t ^ 2 + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ p * s) p t := by
    simpa using (hasDerivAt_id t).const_mul p
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const 1)
  have h3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) ^ ((p - 2) / 2))
      (((p - 2) / 2) * (t ^ 2 + 1) ^ ((p - 2) / 2 - 1) * (2 * t)) t := by
    convert h2.rpow_const (p := (p - 2) / 2) (Or.inl hpos) using 1
    ring
  convert h1.mul h3 using 1
  have hexp : (t ^ 2 + 1) ^ ((p - 2) / 2) =
      (t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2) := by
    conv_lhs => rw [show (p - 2) / 2 = 1 + (p - 4) / 2 by ring,
      Real.rpow_add (by positivity : (0 : ℝ) < t ^ 2 + 1), Real.rpow_one]
  rw [show (p - 2) / 2 - 1 = (p - 4) / 2 by ring, hexp]
  dsimp only [vortHWeightInf]
  ring

private lemma hasDerivAt_vortPhiInf (p t : ℝ) :
    HasDerivAt (fun s ↦ (s ^ 2 + 1) ^ (p / 2) - 1)
      (p * t * (t ^ 2 + 1) ^ ((p - 2) / 2)) t := by
  have hpos : t ^ 2 + 1 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const 1)
  have h3 := (h2.rpow_const (p := p / 2) (Or.inl hpos)).sub_const 1
  convert h3 using 1
  rw [show p / 2 - 1 = (p - 2) / 2 by ring]
  ring

lemma vortPsi_le_inf_of_pos {p : ℝ} (hp : 7 / 5 ≤ p) (M : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    vortPsi p M y ≤ p * y * (y ^ 2 + 1) ^ ((p - 2) / 2) := by
  have hinf : ∫ t in (0 : ℝ)..y, vortHWeightInf p t = p * y * (y ^ 2 + 1) ^ ((p - 2) / 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_vortPsiInf p t)
      ((contDiff_vortHWeightInf p).continuous.intervalIntegrable 0 y)]
    simp
  rw [← hinf]
  exact intervalIntegral.integral_mono_on hy
    ((contDiff_vortHWeight p M).continuous.intervalIntegrable 0 y)
    ((contDiff_vortHWeightInf p).continuous.intervalIntegrable 0 y)
    (fun t _ ↦ vortHWeight_le_inf hp M t)

lemma vortPsi_eq_inf_of_le {p : ℝ} {M : ℝ} (hM : 0 < M) {y : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    vortPsi p M y = p * y * (y ^ 2 + 1) ^ ((p - 2) / 2) := by
  have hinf : ∫ t in (0 : ℝ)..y, vortHWeightInf p t = p * y * (y ^ 2 + 1) ^ ((p - 2) / 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_vortPsiInf p t)
      ((contDiff_vortHWeightInf p).continuous.intervalIntegrable 0 y)]
    simp
  rw [← hinf]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hy0] at ht
  exact vortHWeight_eq_inf_of_abs_le hM (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hyM)

lemma vortPhi_le_rpow {p : ℝ} (hp : 7 / 5 ≤ p) (M : ℝ) (y : ℝ) :
    vortPhi p M y ≤ (y ^ 2 + 1) ^ (p / 2) - 1 := by
  wlog hy : 0 ≤ y generalizing y
  · rw [← vortPhi_even, ← neg_sq y]; exact this (-y) (by linarith)
  have hc : Continuous (fun t : ℝ ↦ p * t * (t ^ 2 + 1) ^ ((p - 2) / 2)) :=
    (continuous_const.mul continuous_id).mul
      (Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (by positivity))
  have hinf : ∫ t in (0 : ℝ)..y, (p * t * (t ^ 2 + 1) ^ ((p - 2) / 2)) =
      (y ^ 2 + 1) ^ (p / 2) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_vortPhiInf p t)
      (hc.intervalIntegrable 0 y)]
    simp
  rw [← hinf]
  exact intervalIntegral.integral_mono_on hy
    ((contDiff_vortPsi p M).continuous.intervalIntegrable 0 y)
    (hc.intervalIntegrable 0 y)
    (fun t ht ↦ vortPsi_le_inf_of_pos hp M ht.1)

lemma vortPhi_eq_rpow_of_abs_le {p : ℝ} {M : ℝ} (hM : 0 < M) {y : ℝ} (hyM : |y| ≤ M) :
    vortPhi p M y = (y ^ 2 + 1) ^ (p / 2) - 1 := by
  wlog hy : 0 ≤ y generalizing y hyM
  · have h := this (y := -y) (by rwa [abs_neg]) (by linarith)
    rw [vortPhi_even, neg_sq] at h
    exact h
  rw [abs_of_nonneg hy] at hyM
  have hc : Continuous (fun t : ℝ ↦ p * t * (t ^ 2 + 1) ^ ((p - 2) / 2)) :=
    (continuous_const.mul continuous_id).mul
      (Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (by positivity))
  have hinf : ∫ t in (0 : ℝ)..y, (p * t * (t ^ 2 + 1) ^ ((p - 2) / 2)) =
      (y ^ 2 + 1) ^ (p / 2) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_vortPhiInf p t)
      (hc.intervalIntegrable 0 y)]
    simp
  rw [← hinf]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hy] at ht
  exact vortPsi_eq_inf_of_le hM ht.1 (ht.2.trans hyM)

private lemma vortGInf_le_of_nonneg {p : ℝ} (hp : 7 / 5 ≤ p) {y : ℝ} (hy : 0 ≤ y) :
    vortGInf p y ≤ 2 * p * (y ^ 2 + 1) ^ (p / 4) := by
  have hsqrt_le : ∀ t : ℝ, Real.sqrt (vortHWeightInf p t) ≤
      p * (t ^ 2 + 1) ^ ((p - 2) / 4) := fun t ↦ by
    have h1 : (p - 1) * t ^ 2 + 1 ≤ p * (t ^ 2 + 1) := by nlinarith [sq_nonneg t]
    have h2 : vortHWeightInf p t ≤ p ^ 2 * (t ^ 2 + 1) ^ ((p - 2) / 2) := by
      dsimp only [vortHWeightInf]
      calc p * ((p - 1) * t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2)
          ≤ p * (p * (t ^ 2 + 1)) * (t ^ 2 + 1) ^ ((p - 4) / 2) := by gcongr
        _ = p ^ 2 * ((t ^ 2 + 1) ^ (1 : ℝ) * (t ^ 2 + 1) ^ ((p - 4) / 2)) := by
            rw [Real.rpow_one]; ring
        _ = p ^ 2 * (t ^ 2 + 1) ^ ((p - 2) / 2) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < t ^ 2 + 1)]; ring_nf
    refine (Real.sqrt_le_sqrt h2).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq (by linarith),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ t ^ 2 + 1)]
    ring_nf
  have hc_inf : Continuous (fun t ↦ Real.sqrt (vortHWeightInf p t)) :=
    (contDiff_vortHWeightInf p).continuous.sqrt
  by_cases hp2 : 2 ≤ p
  · have hmono : ∀ t ∈ Icc (0 : ℝ) y, Real.sqrt (vortHWeightInf p t) ≤
        p * (y ^ 2 + 1) ^ ((p - 2) / 4) := fun t ht ↦ by
      refine (hsqrt_le t).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [ht.1, ht.2]) (by linarith)
    have hbd : vortGInf p y ≤ y * (p * (y ^ 2 + 1) ^ ((p - 2) / 4)) := by
      have hi := intervalIntegral.integral_mono_on hy (hc_inf.intervalIntegrable 0 y)
        (intervalIntegrable_const : IntervalIntegrable
          (fun _ : ℝ ↦ p * (y ^ 2 + 1) ^ ((p - 2) / 4)) volume 0 y) hmono
      simpa [vortGInf, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_left_comm]
        using hi
    have hy_le : y ≤ (y ^ 2 + 1) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_sq hy).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    calc vortGInf p y ≤ p * y * (y ^ 2 + 1) ^ ((p - 2) / 4) := by linarith
      _ ≤ p * (y ^ 2 + 1) ^ (1 / 2 : ℝ) * (y ^ 2 + 1) ^ ((p - 2) / 4) := by gcongr
      _ = p * (y ^ 2 + 1) ^ (p / 4) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < y ^ 2 + 1)]; ring_nf
      _ ≤ 2 * p * (y ^ 2 + 1) ^ (p / 4) := by
          have : 0 ≤ p * (y ^ 2 + 1) ^ (p / 4) := by positivity
          linarith
  · push Not at hp2
    have hpow_le : ∀ t ∈ Ioc (0 : ℝ) y,
        Real.sqrt (vortHWeightInf p t) ≤ p * t ^ ((p - 2) / 2) := fun t ht ↦ by
      refine (hsqrt_le t).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have hsq : t ^ 2 ≤ t ^ 2 + 1 := by linarith
      have hex : (p - 2) / 4 ≤ 0 := by linarith
      calc (t ^ 2 + 1) ^ ((p - 2) / 4) ≤ (t ^ 2) ^ ((p - 2) / 4) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht.1) hsq hex
        _ = (t ^ (2 : ℝ)) ^ ((p - 2) / 4) := by
            rw [show t ^ 2 = t ^ (2 : ℝ) by simp]
        _ = t ^ ((p - 2) / 2) := by
            rw [← Real.rpow_mul ht.1.le]; ring_nf
    have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ t ^ ((p - 2) / 2)) volume 0 y :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hval : ∫ t in (0 : ℝ)..y, p * t ^ ((p - 2) / 2) = 2 * y ^ (p / 2) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (p - 2) / 2))]
      rw [Real.zero_rpow (by linarith), sub_zero, show (p - 2) / 2 + 1 = p / 2 by ring]
      field_simp [show p ≠ 0 by linarith]
    have hbd : vortGInf p y ≤ ∫ t in (0 : ℝ)..y, p * t ^ ((p - 2) / 2) := by
      refine intervalIntegral.integral_mono_ae_restrict hy (hc_inf.intervalIntegrable 0 y)
        (hint_rpow.const_mul p) ?_
      have hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) y), t ∈ Ioc (0 : ℝ) y := by
        have hdiff : Icc (0 : ℝ) y \ Ioc (0 : ℝ) y ⊆ {0} := fun t ⟨ht1, ht2⟩ ↦ by
          by_contra hne
          exact ht2 ⟨lt_of_le_of_ne ht1.1 (Ne.symm hne), ht1.2⟩
        rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
        refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton 0)
        exact hdiff ⟨ht.2, ht.1⟩
      filter_upwards [hae] with t ht
      exact hpow_le t ht
    rw [hval] at hbd
    have hy_le : y ^ (p / 2) ≤ (y ^ 2 + 1) ^ (p / 4) := by
      have h1 : y ^ (2 : ℝ) ≤ y ^ 2 + 1 := by
        rw [show y ^ (2 : ℝ) = y ^ 2 by simp]; linarith
      calc y ^ (p / 2) = (y ^ (2 : ℝ)) ^ (p / 4) := by
            rw [← Real.rpow_mul hy]; ring_nf
        _ ≤ (y ^ 2 + 1) ^ (p / 4) := Real.rpow_le_rpow (by positivity) h1 (by linarith)
    calc vortGInf p y ≤ 2 * y ^ (p / 2) := hbd
      _ ≤ 2 * (y ^ 2 + 1) ^ (p / 4) := by gcongr
      _ ≤ 2 * p * (y ^ 2 + 1) ^ (p / 4) := by
          have : 0 ≤ (y ^ 2 + 1) ^ (p / 4) := by positivity
          nlinarith

lemma vortG_sq_le_rpow {p : ℝ} (hp : 7 / 5 ≤ p) (M : ℝ) (y : ℝ) :
    (vortG p M y) ^ 2 ≤ 4 * p ^ 2 * (y ^ 2 + 1) ^ (p / 2) := by
  wlog hy : 0 ≤ y generalizing y
  · have h := this (-y) (by linarith)
    rw [vortG_odd, neg_sq, neg_sq] at h
    exact h
  have hnn : 0 ≤ vortG p M y :=
    intervalIntegral.integral_nonneg hy fun _ _ ↦ Real.sqrt_nonneg _
  have hle : vortG p M y ≤ vortGInf p y := by
    refine intervalIntegral.integral_mono_on hy
      (((contDiff_vortHWeight p M).continuous.sqrt).intervalIntegrable 0 y)
      (((contDiff_vortHWeightInf p).continuous.sqrt).intervalIntegrable 0 y)
      fun t _ ↦ Real.sqrt_le_sqrt (vortHWeight_le_inf hp M t)
  have hbd := hle.trans (vortGInf_le_of_nonneg hp hy)
  calc (vortG p M y) ^ 2 ≤ (2 * p * (y ^ 2 + 1) ^ (p / 4)) ^ 2 :=
        pow_le_pow_left₀ hnn hbd 2
    _ = 4 * p ^ 2 * ((y ^ 2 + 1) ^ (p / 4)) ^ 2 := by ring
    _ = 4 * p ^ 2 * (y ^ 2 + 1) ^ (p / 2) := by
        rw [← Real.rpow_natCast ((y ^ 2 + 1) ^ (p / 4)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ y ^ 2 + 1)]
        ring_nf

lemma vortG_sq_le_vortPhi {p : ℝ} (hp : 7 / 5 ≤ p) {M : ℝ} (hM : 1 ≤ M) (y : ℝ) :
    (vortG p M y) ^ 2 ≤ 4 * p ^ 2 * (2 : ℝ) ^ p * (vortPhi p M y + 1) := by
  wlog hy : 0 ≤ y generalizing y
  · have h := this (-y) (by linarith)
    rw [vortG_odd, neg_sq, vortPhi_even] at h
    exact h
  have hM0 : 0 < M := by linarith
  by_cases hyM : y ≤ M
  · have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) (by linarith)
    calc (vortG p M y) ^ 2 ≤ 4 * p ^ 2 * (y ^ 2 + 1) ^ (p / 2) := vortG_sq_le_rpow hp M y
      _ = 4 * p ^ 2 * (vortPhi p M y + 1) := by
          rw [vortPhi_eq_rpow_of_abs_le hM0 (by rwa [abs_of_nonneg hy])]; ring
      _ ≤ 4 * p ^ 2 * (2 : ℝ) ^ p * (vortPhi p M y + 1) := by
          have hnn : 0 ≤ vortPhi p M y + 1 := by linarith [vortPhi_nonneg hp M y]
          have : 0 ≤ 4 * p ^ 2 * (vortPhi p M y + 1) := by positivity
          calc 4 * p ^ 2 * (vortPhi p M y + 1)
              = 1 * (4 * p ^ 2 * (vortPhi p M y + 1)) := (one_mul _).symm
            _ ≤ (2 : ℝ) ^ p * (4 * p ^ 2 * (vortPhi p M y + 1)) := by gcongr
            _ = 4 * p ^ 2 * (2 : ℝ) ^ p * (vortPhi p M y + 1) := by ring
  · push Not at hyM
    have hG_const : vortG p M y ≤ vortG p M (2 * M) := by
      have hc := (contDiff_vortHWeight p M).continuous.sqrt
      rcases le_total y (2 * M) with h2 | h2
      · dsimp only [vortG]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 y)
          (hc.intervalIntegrable y (2 * M))]
        have hnn : 0 ≤ ∫ t in y..(2 * M), Real.sqrt (vortHWeight p M t) ∂volume :=
          intervalIntegral.integral_nonneg h2 fun _ _ ↦ Real.sqrt_nonneg _
        linarith
      · dsimp only [vortG]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (2 * M))
          (hc.intervalIntegrable (2 * M) y)]
        have hz : ∫ t in (2 * M)..y, Real.sqrt (vortHWeight p M t) = 0 := by
          have hcon : ∫ t in (2 * M)..y, Real.sqrt (vortHWeight p M t) =
              ∫ t in (2 * M)..y, (0 : ℝ) :=
            intervalIntegral.integral_congr fun t ht ↦ by
              rw [uIcc_of_le h2] at ht
              rw [vortHWeight_eq_zero_of_le_abs hM0
                (by rw [abs_of_nonneg (by linarith [ht.1, hM0])]; exact ht.1), Real.sqrt_zero]
          rw [hcon, intervalIntegral.integral_zero]
        rw [hz, add_zero]
    have hG_nn : 0 ≤ vortG p M y :=
      intervalIntegral.integral_nonneg hy fun _ _ ↦ Real.sqrt_nonneg _
    have h4M : (2 * M) ^ 2 + 1 ≤ 4 * (M ^ 2 + 1) := by nlinarith
    have hpow_4M : ((2 * M) ^ 2 + 1) ^ (p / 2) ≤ (2 : ℝ) ^ p * (M ^ 2 + 1) ^ (p / 2) := by
      calc ((2 * M) ^ 2 + 1) ^ (p / 2) ≤ (4 * (M ^ 2 + 1)) ^ (p / 2) :=
            Real.rpow_le_rpow (by positivity) h4M (by linarith)
        _ = (4 : ℝ) ^ (p / 2) * (M ^ 2 + 1) ^ (p / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ p * (M ^ 2 + 1) ^ (p / 2) := by
            congr 1
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            ring_nf
    have hPhi_mono : vortPhi p M M ≤ vortPhi p M y := by
      have hc := (contDiff_vortPsi p M).continuous
      dsimp only [vortPhi]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 M)
        (hc.intervalIntegrable M y)]
      have hnn : 0 ≤ ∫ t in M..y, vortPsi p M t ∂volume :=
        intervalIntegral.integral_nonneg hyM.le fun t ht ↦
          vortPsi_nonneg_of_nonneg hp M (by linarith [ht.1])
      linarith
    calc (vortG p M y) ^ 2 ≤ (vortG p M (2 * M)) ^ 2 := pow_le_pow_left₀ hG_nn hG_const 2
      _ ≤ 4 * p ^ 2 * ((2 * M) ^ 2 + 1) ^ (p / 2) := vortG_sq_le_rpow hp M (2 * M)
      _ ≤ 4 * p ^ 2 * ((2 : ℝ) ^ p * (M ^ 2 + 1) ^ (p / 2)) := by gcongr
      _ = 4 * p ^ 2 * (2 : ℝ) ^ p * (vortPhi p M M + 1) := by
          rw [vortPhi_eq_rpow_of_abs_le hM0 (by rw [abs_of_pos hM0])]; ring
      _ ≤ 4 * p ^ 2 * (2 : ℝ) ^ p * (vortPhi p M y + 1) := by gcongr

lemma vortG_eq_inf_of_abs_le {p M : ℝ} (hM : 0 < M) {y : ℝ} (hyM : |y| ≤ M) :
    vortG p M y = vortGInf p y := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hab : |t| ≤ |y| := by
    rcases le_total 0 y with hy | hy
    · rw [uIcc_of_le hy] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg hy]; exact ht.2
    · rw [uIcc_of_ge hy] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos hy]; linarith [ht.1]
  rw [vortHWeight_eq_inf_of_abs_le hM (hab.trans hyM)]

private lemma vortGInf_odd (p y : ℝ) : vortGInf p (-y) = -vortGInf p y := by
  dsimp only [vortGInf]
  have hev : ∀ t, vortHWeightInf p (-t) = vortHWeightInf p t := fun t ↦ by
    simp [vortHWeightInf]
  calc ∫ t in (0 : ℝ)..(-y), Real.sqrt (vortHWeightInf p t)
      = ∫ t in (-0 : ℝ)..(-y), Real.sqrt (vortHWeightInf p t) := by rw [neg_zero]
    _ = -∫ t in (-y)..(-0 : ℝ), Real.sqrt (vortHWeightInf p t) :=
        intervalIntegral.integral_symm (-y) (-0)
    _ = -∫ t in (0 : ℝ)..y, Real.sqrt (vortHWeightInf p (-t)) := by
        congr 1
        exact (intervalIntegral.integral_comp_neg (fun t ↦ Real.sqrt (vortHWeightInf p t))).symm
    _ = -∫ t in (0 : ℝ)..y, Real.sqrt (vortHWeightInf p t) := by
        simp only [hev]

lemma rpow_le_vortGInf_sq {p : ℝ} (hp : 7 / 5 ≤ p) (y : ℝ) :
    |y| ^ p ≤ 10 * p ^ 2 * (vortGInf p y) ^ 2 + (4 : ℝ) ^ p := by
  wlog hy : 0 ≤ y generalizing y
  · have h := this (-y) (by linarith)
    rw [vortGInf_odd, neg_sq, abs_neg] at h
    exact h
  rw [abs_of_nonneg hy]
  by_cases hy4 : y < 4
  · have h1 : y ^ p ≤ (4 : ℝ) ^ p := Real.rpow_le_rpow hy hy4.le (by linarith)
    have hnn : 0 ≤ 10 * p ^ 2 * (vortGInf p y) ^ 2 := by positivity
    linarith
  · push Not at hy4
    have hlow : ∀ t : ℝ, 1 ≤ t →
        Real.sqrt (2 / 5 : ℝ) * (t ^ ((p - 2) / 2)) / 2 ≤ Real.sqrt (vortHWeightInf p t) := by
      intro t ht
      have hp1 : (2 / 5 : ℝ) * (t ^ 2 + 1) ≤ (p - 1) * t ^ 2 + 1 := by
        nlinarith [sq_nonneg t]
      have hvw : (2 / 5 : ℝ) * (t ^ 2 + 1) ^ ((p - 2) / 2) ≤ vortHWeightInf p t := by
        dsimp only [vortHWeightInf]
        have hrp_nn : 0 ≤ (t ^ 2 + 1) ^ ((p - 4) / 2) := by positivity
        calc (2 / 5 : ℝ) * (t ^ 2 + 1) ^ ((p - 2) / 2)
            = (2 / 5 : ℝ) * ((t ^ 2 + 1) ^ (1 : ℝ) * (t ^ 2 + 1) ^ ((p - 4) / 2)) := by
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < t ^ 2 + 1)]; ring_nf
          _ = (2 / 5 : ℝ) * (t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2) := by
              rw [Real.rpow_one]; ring
          _ ≤ ((p - 1) * t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2) :=
              mul_le_mul_of_nonneg_right hp1 hrp_nn
          _ ≤ p * ((p - 1) * t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2) := by
              have hp1' : 0 ≤ (p - 1) * t ^ 2 + 1 := by nlinarith [sq_nonneg t]
              have hnn : 0 ≤ ((p - 1) * t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2) :=
                mul_nonneg hp1' hrp_nn
              have hp_one : (1 : ℝ) ≤ p := by linarith
              calc ((p - 1) * t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2)
                  = 1 * (((p - 1) * t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2)) := (one_mul _).symm
                _ ≤ p * (((p - 1) * t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2)) :=
                    mul_le_mul_of_nonneg_right hp_one hnn
                _ = p * ((p - 1) * t ^ 2 + 1) * (t ^ 2 + 1) ^ ((p - 4) / 2) := by ring
      have hsq_t : (t ^ 2) ^ ((p - 2) / 4) ≤ 2 * (t ^ 2 + 1) ^ ((p - 2) / 4) := by
        by_cases hp2 : 2 ≤ p
        · have h1 : (t ^ 2) ^ ((p - 2) / 4) ≤ (t ^ 2 + 1) ^ ((p - 2) / 4) :=
            Real.rpow_le_rpow (sq_nonneg t) (by linarith) (by linarith)
          have h2 : 0 ≤ (t ^ 2 + 1) ^ ((p - 2) / 4) := by positivity
          linarith
        · push Not at hp2
          have h1 : t ^ 2 + 1 ≤ 2 * t ^ 2 := by nlinarith
          have h2 : (2 * t ^ 2) ^ ((p - 2) / 4) ≤ (t ^ 2 + 1) ^ ((p - 2) / 4) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
          rw [Real.mul_rpow (by positivity) (by positivity)] at h2
          have h2inv : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((p - 2) / 4) := by
            calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ ((p - 2) / 4) := Real.rpow_le_rpow_of_exponent_le
                  (by norm_num) (by linarith)
          calc (t ^ 2) ^ ((p - 2) / 4) = 2 * ((1 / 2 : ℝ) * (t ^ 2) ^ ((p - 2) / 4)) := by ring
            _ ≤ 2 * ((2 : ℝ) ^ ((p - 2) / 4) * (t ^ 2) ^ ((p - 2) / 4)) := by gcongr
            _ ≤ 2 * (t ^ 2 + 1) ^ ((p - 2) / 4) := by gcongr
      have hrp : (t ^ 2) ^ ((p - 2) / 4) = t ^ ((p - 2) / 2) := by
        calc (t ^ 2) ^ ((p - 2) / 4) = (t ^ (2 : ℝ)) ^ ((p - 2) / 4) := by
              rw [show t ^ 2 = t ^ (2 : ℝ) by simp]
          _ = t ^ ((p - 2) / 2) := by rw [← Real.rpow_mul (by linarith)]; ring_nf
      rw [hrp] at hsq_t
      have hsq_vw := Real.sqrt_le_sqrt hvw
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((t ^ 2 + 1) ^ ((p - 2) / 2)),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ t ^ 2 + 1),
        show (p - 2) / 2 * (1 / 2 : ℝ) = (p - 2) / 4 by ring] at hsq_vw
      have hmul : Real.sqrt (2 / 5 : ℝ) * t ^ ((p - 2) / 2) ≤
          Real.sqrt (2 / 5 : ℝ) * (2 * (t ^ 2 + 1) ^ ((p - 2) / 4)) :=
        mul_le_mul_of_nonneg_left hsq_t (Real.sqrt_nonneg _)
      linarith
    have hc_inf := (contDiff_vortHWeightInf p).continuous.sqrt
    have hint_low : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (2 / 5 : ℝ) * t ^ ((p - 2) / 2) / 2)
        volume 1 y :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _).div_const 2
    have hsplit : vortGInf p y = (∫ t in (0 : ℝ)..1, Real.sqrt (vortHWeightInf p t)) +
        (∫ t in (1 : ℝ)..y, Real.sqrt (vortHWeightInf p t)) :=
      (intervalIntegral.integral_add_adjacent_intervals (hc_inf.intervalIntegrable 0 1)
        (hc_inf.intervalIntegrable 1 y)).symm
    have h01 : 0 ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (vortHWeightInf p t) :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _
    have hint_1y : ∫ t in (1 : ℝ)..y, Real.sqrt (2 / 5 : ℝ) * t ^ ((p - 2) / 2) / 2 ≤
        ∫ t in (1 : ℝ)..y, Real.sqrt (vortHWeightInf p t) :=
      intervalIntegral.integral_mono_on (by linarith) hint_low (hc_inf.intervalIntegrable 1 y)
        fun t ht ↦ hlow t ht.1
    have hval : ∫ t in (1 : ℝ)..y, Real.sqrt (2 / 5 : ℝ) * t ^ ((p - 2) / 2) / 2 =
        Real.sqrt (2 / 5 : ℝ) / p * (y ^ (p / 2) - 1) := by
      have heq : (fun t : ℝ ↦ Real.sqrt (2 / 5 : ℝ) * t ^ ((p - 2) / 2) / 2) =
          fun t ↦ (Real.sqrt (2 / 5 : ℝ) / 2) * t ^ ((p - 2) / 2) := funext fun t ↦ by ring
      rw [heq, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (p - 2) / 2)),
        Real.one_rpow, show (p - 2) / 2 + 1 = p / 2 by ring]
      field_simp [show p ≠ 0 by linarith]
    have hy_p2 : 2 ≤ y ^ (p / 2) := by
      calc (2 : ℝ) ≤ (4 : ℝ) ^ (7 / 10 : ℝ) := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [h4, ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (7 / 10) = 7 / 5 by norm_num]
            exact le_trans (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by norm_num : (1 : ℝ) ≤ 7 / 5))
        _ ≤ (4 : ℝ) ^ (p / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ y ^ (p / 2) := Real.rpow_le_rpow (by norm_num) hy4 (by linarith)
    have hG_lb : Real.sqrt (2 / 5 : ℝ) / (2 * p) * y ^ (p / 2) ≤ vortGInf p y := by
      have h1 : Real.sqrt (2 / 5 : ℝ) / p * (y ^ (p / 2) / 2) ≤
          Real.sqrt (2 / 5 : ℝ) / p * (y ^ (p / 2) - 1) := by
        gcongr; linarith
      have h2 : Real.sqrt (2 / 5 : ℝ) / (2 * p) * y ^ (p / 2) =
          Real.sqrt (2 / 5 : ℝ) / p * (y ^ (p / 2) / 2) := by ring
      linarith [hsplit, h01, hint_1y, hval, h1, h2]
    have hsq := pow_le_pow_left₀ (by positivity) hG_lb 2
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), mul_pow,
      ← Real.rpow_natCast (y ^ (p / 2)) 2, ← Real.rpow_mul hy,
      show p / 2 * (2 : ℕ) = p by norm_num] at hsq
    have hfin : y ^ p ≤ 10 * p ^ 2 * (vortGInf p y) ^ 2 := by
      calc y ^ p = 10 * p ^ 2 * ((2 / 5 : ℝ) / (2 ^ 2 * p ^ 2) * y ^ p) := by
            field_simp [show p ≠ 0 by linarith]; ring
        _ ≤ 10 * p ^ 2 * (vortGInf p y) ^ 2 := by gcongr
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) p]

end IncompressibleNavierStokes

end
