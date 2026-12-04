module

public import PaperLib.Analysis.PDE.IsotropicWaveKinetic.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Isotropic Four-Wave Kinetic Theory: Kernel Bounds, Concavity, and Support Sharpness

Analytic kernel-test product bounds, concavity dissipation inequalities, and asymptotic support
sharpness for the isotropic three-dimensional four-wave kinetic equation on `[0, ∞)`.

## Main declarations

* **Second-difference Taylor and kernel-test product estimates**:
  `abs_wkeTestDiff_le`, `abs_wkeTestDiff_le_of_iteratedDeriv`,
  `min_abs_sub_le_wkeMid`, `min_abs_sub_le_two_mul_wkeMid`, `max_abs_sub_le_wkeMax`,
  `abs_wkeKernel_mul_wkeTestDiff_le`, `abs_wkeKernel_mul_wkeTestDiff_le_two_mul_wkeMax`.
* **Concavity dissipation inequalities**:
  `wkeH1_nonpos_of_concaveOn`, `wkeH2_nonpos_of_concaveOn`, `wkeG_nonpos_of_concaveOn`,
  `wkeCollision_nonpos_of_concaveOn`.
* **Sharpness counterexample for non-separated asymptotic support**:
  `wkeHarmonicSupport`, `wkeHarmonicSupport_def`, `mem_wkeHarmonicSupport_iff`,
  `wkeHarmonicSupport_subset_Ioo`, `wkeHarmonicSupport_asymptotic_arbitrarily_small`,
  `wkeHarmonicSupport_asymptotic_inter_Ioo`, `wkeHarmonicSupport_asymptotic_dense_Ioi`,
  `closure_wkeHarmonicSupport_asymptotic`, `dense_subtype_wkeHarmonicSupport_asymptotic`.
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace MeasureTheory

/-! ### 1. Second-Difference Taylor Bounds and Kernel-Test Product Estimates -/

/-- Two-variable second-difference Taylor bound: for `φ ∈ C²(ℝ)` with `‖φ''(x)‖ ≤ C₂` on `ℝ`,
`|Δ_φ(ω₁, ω₂, ω₃)| ≤ C₂ * |ω₁ - ω₃| * |ω₂ - ω₃|` for all `ω₁, ω₂, ω₃ ∈ ℝ`. -/
theorem abs_wkeTestDiff_le {φ : ℝ → ℝ} {C₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hC₂ : ∀ x, ‖deriv (deriv φ) x‖ ≤ C₂) (ω₁ ω₂ ω₃ : ℝ) :
    |wkeTestDiff φ ω₁ ω₂ ω₃| ≤ C₂ * |ω₁ - ω₃| * |ω₂ - ω₃| := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hdφ_diff : Differentiable ℝ (deriv φ) := by
    rw [← iteratedDeriv_one]; exact hφ.differentiable_iteratedDeriv 1 (by decide)
  let δ : ℝ := ω₂ - ω₃
  let ψ : ℝ → ℝ := fun t ↦ φ (t + δ) - φ t
  have hψ_diff : Differentiable ℝ ψ := fun t ↦
    ((hφ_diff (t + δ)).comp t (differentiableAt_id.add (differentiableAt_const δ))).sub
      (hφ_diff t)
  have hψ_deriv : ∀ t : ℝ, deriv ψ t = deriv φ (t + δ) - deriv φ t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (s + δ)) (deriv φ (t + δ) * 1) t :=
      _root_.HasDerivAt.comp t (hφ_diff (t + δ)).hasDerivAt ((hasDerivAt_id t).add_const δ)
    rw [mul_one] at h1
    exact (h1.sub (hφ_diff t).hasDerivAt).deriv
  have hψ_bound : ∀ t : ℝ, ‖deriv ψ t‖ ≤ C₂ * |ω₂ - ω₃| := fun t ↦ by
    rw [hψ_deriv t]
    simpa [δ, Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hdφ_diff x) (fun x _ ↦ hC₂ x) (mem_univ t) (mem_univ (t + δ))
  have hmv2 := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hψ_diff t)
    (fun t _ ↦ hψ_bound t) (mem_univ ω₃) (mem_univ ω₁)
  have heq : ψ ω₁ - ψ ω₃ = wkeTestDiff φ ω₁ ω₂ ω₃ := by
    have h1 : ω₁ + δ = ω₁ + ω₂ - ω₃ := by dsimp [δ]; ring
    have h2 : ω₃ + δ = ω₂ := by dsimp [δ]; ring
    dsimp [ψ]; rw [h1, h2, wkeTestDiff_def]; ring
  rw [← heq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv2
  exact hmv2.trans_eq (by ring)

/-- Second-difference Taylor bound phrased in terms of `iteratedDeriv 2 φ`. -/
theorem abs_wkeTestDiff_le_of_iteratedDeriv {φ : ℝ → ℝ} {C₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hC₂ : ∀ x, ‖iteratedDeriv 2 φ x‖ ≤ C₂) (ω₁ ω₂ ω₃ : ℝ) :
    |wkeTestDiff φ ω₁ ω₂ ω₃| ≤ C₂ * |ω₁ - ω₃| * |ω₂ - ω₃| :=
  abs_wkeTestDiff_le hφ (fun x ↦ by
    have h2 : iteratedDeriv 2 φ x = deriv (deriv φ) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← h2]; exact hC₂ x) ω₁ ω₂ ω₃

private lemma wke_sorted_coords {q m p : ℝ} (hqm : q ≤ m) (hmp : m ≤ p) :
    wkeMin q m p = q ∧ wkeMid q m p = m ∧ wkeMax q m p = p := by
  have hmax : wkeMax q m p = p := by rw [wkeMax_def, max_eq_right hqm, max_eq_right hmp]
  have hmin : wkeMin q m p = q := by rw [wkeMin_def, min_eq_left hqm, min_eq_left (hqm.trans hmp)]
  exact ⟨hmin, by rw [wkeMid_def, hmax, hmin]; ring, hmax⟩

/-- Sharp median bound `min |ω₁ - ω₃| |ω₂ - ω₃| ≤ wkeMid ω₁ ω₂ ω₃` on the positive resonant
cone `ω₁, ω₂, ω₃ > 0`, `ω₁ + ω₂ - ω₃ > 0`. -/
theorem min_abs_sub_le_wkeMid {ω₁ ω₂ ω₃ : ℝ}
    (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃) (h4 : 0 < ω₁ + ω₂ - ω₃) :
    min |ω₁ - ω₃| |ω₂ - ω₃| ≤ wkeMid ω₁ ω₂ ω₃ := by
  have hsymm : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b → 0 < a + b - ω₃ →
      min |a - ω₃| |b - ω₃| ≤ wkeMid a b ω₃ := by
    intro a b ha hb hab hab3
    rcases le_total b ω₃ with hb3 | h3b
    · obtain ⟨_, hmid, _⟩ := wke_sorted_coords hab hb3
      rw [hmid, abs_of_nonpos (sub_nonpos.mpr hb3)]
      exact (min_le_right _ _).trans (by linarith)
    · rcases le_total a ω₃ with ha3 | h3a
      · obtain ⟨_, hmid, _⟩ := wke_sorted_coords ha3 h3b
        rw [← wkeMid_swap23, hmid, abs_of_nonpos (sub_nonpos.mpr ha3)]
        exact (min_le_left _ _).trans (by linarith)
      · obtain ⟨_, hmid, _⟩ := wke_sorted_coords h3a hab
        rw [← wkeMid_swap23, ← wkeMid_swap12, hmid, abs_of_nonneg (sub_nonneg.mpr h3a)]
        exact (min_le_left _ _).trans (by linarith)
  rcases le_total ω₁ ω₂ with h12 | h21
  · exact hsymm ω₁ ω₂ h1 h2 h12 h4
  · rw [min_comm, wkeMid_swap12]; exact hsymm ω₂ ω₁ h2 h1 h21 (by linarith)

/-- Sorted-triple difference bound `min |ω₁ - ω₃| |ω₂ - ω₃| ≤ 2 * wkeMid ω₁ ω₂ ω₃` on the
positive resonant cone `ω₁, ω₂, ω₃ > 0`, `ω₁ + ω₂ - ω₃ > 0`. -/
theorem min_abs_sub_le_two_mul_wkeMid {ω₁ ω₂ ω₃ : ℝ}
    (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃) (h4 : 0 < ω₁ + ω₂ - ω₃) :
    min |ω₁ - ω₃| |ω₂ - ω₃| ≤ 2 * wkeMid ω₁ ω₂ ω₃ := by
  have hmid_pos : 0 < wkeMid ω₁ ω₂ ω₃ :=
    (lt_min (lt_min h1 h2) h3).trans_le (wkeMin_le_wkeMid ω₁ ω₂ ω₃)
  exact (min_abs_sub_le_wkeMid h1 h2 h3 h4).trans (by linarith)

/-- Sorted-triple difference bound `max |ω₁ - ω₃| |ω₂ - ω₃| ≤ wkeMax ω₁ ω₂ ω₃` for all
positive frequencies `ω₁, ω₂, ω₃ > 0`. -/
theorem max_abs_sub_le_wkeMax {ω₁ ω₂ ω₃ : ℝ}
    (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃) :
    max |ω₁ - ω₃| |ω₂ - ω₃| ≤ wkeMax ω₁ ω₂ ω₃ := by
  have h1_le : ω₁ ≤ wkeMax ω₁ ω₂ ω₃ := (le_max_left ω₁ ω₂).trans (le_max_left _ ω₃)
  have h2_le : ω₂ ≤ wkeMax ω₁ ω₂ ω₃ := (le_max_right ω₁ ω₂).trans (le_max_left _ ω₃)
  have h3_le : ω₃ ≤ wkeMax ω₁ ω₂ ω₃ := le_max_right _ ω₃
  refine max_le ?_ ?_
  · rcases le_total ω₁ ω₃ with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · rcases le_total ω₂ ω₃ with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith

/-- Uniform kernel-test product bound: for `φ ∈ C²(ℝ)` with `‖φ''(x)‖ ≤ C₂` (`0 ≤ C₂`) and all
`ω₁, ω₂, ω₃ ∈ ℝ`, `K(ω₁, ω₂, ω₃) |Δ_φ(ω₁, ω₂, ω₃)| ≤ 2 C₂ √(ω_0 ω_+)`. -/
theorem abs_wkeKernel_mul_wkeTestDiff_le {φ : ℝ → ℝ} {C₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hC₂ : ∀ x, ‖deriv (deriv φ) x‖ ≤ C₂) (hC₂_nonneg : 0 ≤ C₂) (ω₁ ω₂ ω₃ : ℝ) :
    wkeKernel ω₁ ω₂ ω₃ * |wkeTestDiff φ ω₁ ω₂ ω₃| ≤
      2 * C₂ * Real.sqrt (wkeMid ω₁ ω₂ ω₃ * wkeMax ω₁ ω₂ ω₃) := by
  by_cases hpos : 0 < ω₁ ∧ 0 < ω₂ ∧ 0 < ω₃ ∧ 0 < ω₁ + ω₂ - ω₃
  · obtain ⟨h1, h2, h3, h4⟩ := hpos
    set m : ℝ := wkeMid ω₁ ω₂ ω₃
    set p : ℝ := wkeMax ω₁ ω₂ ω₃
    have hm_pos : 0 < m := (lt_min (lt_min h1 h2) h3).trans_le (wkeMin_le_wkeMid ω₁ ω₂ ω₃)
    have hp_pos : 0 < p := hm_pos.trans_le (wkeMid_le_wkeMax ω₁ ω₂ ω₃)
    have hprod_pos : 0 < m * p := mul_pos hm_pos hp_pos
    have hmul_le : |ω₁ - ω₃| * |ω₂ - ω₃| ≤ 2 * (m * p) := by
      rw [← min_mul_max |ω₁ - ω₃| |ω₂ - ω₃|]
      exact (mul_le_mul (min_abs_sub_le_two_mul_wkeMid h1 h2 h3 h4)
        (max_abs_sub_le_wkeMax h1 h2 h3) (le_max_of_le_left (abs_nonneg _)) (by linarith)).trans_eq
        (by ring)
    have hdiff_le : |wkeTestDiff φ ω₁ ω₂ ω₃| ≤ 2 * C₂ * (m * p) :=
      ((abs_wkeTestDiff_le hφ hC₂ ω₁ ω₂ ω₃).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hmul_le hC₂_nonneg).trans_eq (by ring))
    calc wkeKernel ω₁ ω₂ ω₃ * |wkeTestDiff φ ω₁ ω₂ ω₃|
        ≤ (1 / Real.sqrt (m * p)) * (2 * C₂ * (m * p)) :=
          mul_le_mul (wkeKernel_le_inv_sqrt_prod h1 h2 h3) hdiff_le (abs_nonneg _) (by positivity)
      _ = 2 * C₂ * (Real.sqrt (m * p) * Real.sqrt (m * p) / Real.sqrt (m * p)) := by
          rw [Real.mul_self_sqrt hprod_pos.le]; ring
      _ = 2 * C₂ * Real.sqrt (m * p) := by
          rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hprod_pos).ne']
  · rw [wkeKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpos, zero_mul]
    exact mul_nonneg (mul_nonneg zero_le_two hC₂_nonneg) (Real.sqrt_nonneg _)

/-- Linear growth bound `K(ω₁, ω₂, ω₃) |Δ_φ(ω₁, ω₂, ω₃)| ≤ 2 C₂ ω_+` for `ω₁, ω₂, ω₃ > 0`. -/
theorem abs_wkeKernel_mul_wkeTestDiff_le_two_mul_wkeMax {φ : ℝ → ℝ} {C₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hC₂ : ∀ x, ‖deriv (deriv φ) x‖ ≤ C₂) (hC₂_nonneg : 0 ≤ C₂)
    {ω₁ ω₂ ω₃ : ℝ} (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃) :
    wkeKernel ω₁ ω₂ ω₃ * |wkeTestDiff φ ω₁ ω₂ ω₃| ≤ 2 * C₂ * wkeMax ω₁ ω₂ ω₃ := by
  have hm_pos : 0 < wkeMid ω₁ ω₂ ω₃ :=
    (lt_min (lt_min h1 h2) h3).trans_le (wkeMin_le_wkeMid ω₁ ω₂ ω₃)
  have hmp : wkeMid ω₁ ω₂ ω₃ ≤ wkeMax ω₁ ω₂ ω₃ := wkeMid_le_wkeMax ω₁ ω₂ ω₃
  have hp_nonneg : 0 ≤ wkeMax ω₁ ω₂ ω₃ := hm_pos.le.trans hmp
  have hsq : Real.sqrt (wkeMid ω₁ ω₂ ω₃ * wkeMax ω₁ ω₂ ω₃) ≤ wkeMax ω₁ ω₂ ω₃ :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmp hp_nonneg)).trans_eq
      (Real.sqrt_mul_self hp_nonneg)
  exact (abs_wkeKernel_mul_wkeTestDiff_le hφ hC₂ hC₂_nonneg ω₁ ω₂ ω₃).trans
    (mul_le_mul_of_nonneg_left hsq (mul_nonneg zero_le_two hC₂_nonneg))

/-! ### 2. Concavity Dissipation Inequalities for `wkeG` and `wkeCollision` -/

/-- Non-positivity of `wkeH1 φ` on `(0, ∞)³` when `φ` is concave on `(0, ∞)`. -/
theorem wkeH1_nonpos_of_concaveOn {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Ioi 0) φ)
    {ω₁ ω₂ ω₃ : ℝ} (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃) :
    wkeH1 φ ω₁ ω₂ ω₃ ≤ 0 := by
  set p : ℝ := wkeMax ω₁ ω₂ ω₃
  set m : ℝ := wkeMid ω₁ ω₂ ω₃
  set q : ℝ := wkeMin ω₁ ω₂ ω₃
  have hq_pos : 0 < q := lt_min (lt_min h1 h2) h3
  have hqm : q ≤ m := wkeMin_le_wkeMid ω₁ ω₂ ω₃
  have hmp : m ≤ p := wkeMid_le_wkeMax ω₁ ω₂ ω₃
  have hconc := hφ.2 (by dsimp [Ioi]; linarith : p + m - q ∈ Ioi 0)
    (by dsimp [Ioi]; linarith : q + p - m ∈ Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (p + m - q) + (1 / 2 : ℝ) • (q + p - m) = p by
    simp only [smul_eq_mul]; ring, smul_eq_mul, smul_eq_mul] at hconc
  rw [wkeH1_def]; change φ (p + m - q) + φ (q + p - m) - 2 * φ p ≤ 0; linarith

/-- Non-positivity of `wkeH2 φ` when `φ` is concave on `(0, ∞)` and `ω_0 + ω_- - ω_+ > 0`. -/
theorem wkeH2_nonpos_of_concaveOn {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Ioi 0) φ)
    {ω₁ ω₂ ω₃ : ℝ} (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃)
    (h4 : 0 < wkeMid ω₁ ω₂ ω₃ + wkeMin ω₁ ω₂ ω₃ - wkeMax ω₁ ω₂ ω₃) :
    wkeH2 φ ω₁ ω₂ ω₃ ≤ 0 := by
  set p : ℝ := wkeMax ω₁ ω₂ ω₃
  set m : ℝ := wkeMid ω₁ ω₂ ω₃
  set q : ℝ := wkeMin ω₁ ω₂ ω₃
  set r : ℝ := q + m - p
  have hq_pos : 0 < q := lt_min (lt_min h1 h2) h3
  have hqm : q ≤ m := wkeMin_le_wkeMid ω₁ ω₂ ω₃
  have hmp : m ≤ p := wkeMid_le_wkeMax ω₁ ω₂ ω₃
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hp_pos : 0 < p := hq_pos.trans_le (hqm.trans hmp)
  by_cases hmp_eq : m = p
  · rw [wkeH2_def]; change φ p + φ r - φ m - φ q ≤ 0
    have hrq : r = q := by dsimp [r]; linarith
    rw [hmp_eq, hrq]; ring_nf; exact le_rfl
  · have hmp_lt : m < p := lt_of_le_of_ne hmp hmp_eq
    have hpr_pos : 0 < p - r := by dsimp [r]; linarith
    set t : ℝ := (m - r) / (p - r)
    have ht0 : 0 ≤ t := div_nonneg (by dsimp [r]; linarith) hpr_pos.le
    have ht1 : 0 ≤ 1 - t := by
      have : 1 - t = (p - m) / (p - r) := by
        dsimp [t]; rw [one_sub_div hpr_pos.ne']; congr 1; ring
      rw [this]; exact div_nonneg (sub_nonneg.mpr hmp_lt.le) hpr_pos.le
    have hm_comb : t • p + (1 - t) • r = m := by
      simp only [smul_eq_mul, t]; field_simp [hpr_pos.ne']; ring
    have hq_comb : (1 - t) • p + t • r = q := by
      simp only [smul_eq_mul, t]; field_simp [hpr_pos.ne']; dsimp [r]; ring
    have hc1 := hφ.2 hp_pos hr_pos ht0 ht1 (add_sub_cancel t 1)
    have hc2 := hφ.2 hp_pos hr_pos ht1 ht0 (by linarith)
    rw [hm_comb, smul_eq_mul, smul_eq_mul] at hc1
    rw [hq_comb, smul_eq_mul, smul_eq_mul] at hc2
    rw [wkeH2_def]; change φ p + φ r - φ m - φ q ≤ 0; linarith

/-- Non-positivity of the symmetrized collision factor `wkeG φ ω₁ ω₂ ω₃ ≤ 0` for any observable
`φ` concave on `(0, ∞)` and any positive frequency triple `ω₁, ω₂, ω₃ > 0`. -/
theorem wkeG_nonpos_of_concaveOn {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Ioi 0) φ)
    {ω₁ ω₂ ω₃ : ℝ} (h1 : 0 < ω₁) (h2 : 0 < ω₂) (h3 : 0 < ω₃) :
    wkeG φ ω₁ ω₂ ω₃ ≤ 0 := by
  rw [wkeG_def]
  have hterm1 : Real.sqrt (wkeMin ω₁ ω₂ ω₃) * wkeH1 φ ω₁ ω₂ ω₃ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (wkeH1_nonpos_of_concaveOn hφ h1 h2 h3)
  have hterm2 :
      Real.sqrt (max (wkeMid ω₁ ω₂ ω₃ + wkeMin ω₁ ω₂ ω₃ - wkeMax ω₁ ω₂ ω₃) 0) *
        wkeH2 φ ω₁ ω₂ ω₃ ≤ 0 := by
    by_cases h4 : 0 < wkeMid ω₁ ω₂ ω₃ + wkeMin ω₁ ω₂ ω₃ - wkeMax ω₁ ω₂ ω₃
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
        (wkeH2_nonpos_of_concaveOn hφ h1 h2 h3 h4)
    · rw [max_eq_right (not_lt.mp h4), Real.sqrt_zero, zero_mul]
  linarith

private lemma wkeKernel_mul_wkeTestDiff_six_perms_nonpos {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Ioi 0) φ) (p : ℝ × ℝ × ℝ) :
    wkeKernel p.1 p.2.1 p.2.2 * wkeTestDiff φ p.1 p.2.1 p.2.2 +
      wkeKernel p.2.1 p.1 p.2.2 * wkeTestDiff φ p.2.1 p.1 p.2.2 +
      wkeKernel p.1 p.2.2 p.2.1 * wkeTestDiff φ p.1 p.2.2 p.2.1 +
      wkeKernel p.2.2 p.1 p.2.1 * wkeTestDiff φ p.2.2 p.1 p.2.1 +
      wkeKernel p.2.1 p.2.2 p.1 * wkeTestDiff φ p.2.1 p.2.2 p.1 +
      wkeKernel p.2.2 p.2.1 p.1 * wkeTestDiff φ p.2.2 p.2.1 p.1 ≤ 0 := by
  by_cases hpos : 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2
  · obtain ⟨h1, h2, h3⟩ := hpos
    have havg := wkeKernel_mul_wkeTestDiff_symm φ h1 h2 h3
    have hg := div_nonpos_of_nonpos_of_nonneg (wkeG_nonpos_of_concaveOn hφ h1 h2 h3)
      (Real.sqrt_nonneg (p.1 * p.2.1 * p.2.2))
    linarith
  · have hzero : ∀ a b c : ℝ, ¬ (0 < a ∧ 0 < b ∧ 0 < c) →
        wkeKernel a b c * wkeTestDiff φ a b c = 0 := fun a b c h ↦ by
      rw [wkeKernel_def,
        ite_eq_right_iff.mpr (fun h' ↦ absurd ⟨h'.1, h'.2.1, h'.2.2.1⟩ h), zero_mul]
    rw [hzero p.1 p.2.1 p.2.2 hpos,
      hzero p.2.1 p.1 p.2.2 (fun h ↦ hpos ⟨h.2.1, h.1, h.2.2⟩),
      hzero p.1 p.2.2 p.2.1 (fun h ↦ hpos ⟨h.1, h.2.2, h.2.1⟩),
      hzero p.2.2 p.1 p.2.1 (fun h ↦ hpos ⟨h.2.1, h.2.2, h.1⟩),
      hzero p.2.1 p.2.2 p.1 (fun h ↦ hpos ⟨h.2.2, h.1, h.2.1⟩),
      hzero p.2.2 p.2.1 p.1 (fun h ↦ hpos ⟨h.2.2, h.2.1, h.1⟩)]
    norm_num

/-- Non-positivity of the weak collision functional `wkeCollision μ φ ≤ 0` for any concave
observable `φ` on `(0, ∞)`. -/
theorem wkeCollision_nonpos_of_concaveOn {μ : Measure ℝ} [SFinite μ] {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Ioi 0) φ)
    (hInt : Integrable (fun p : ℝ × ℝ × ℝ ↦
      wkeKernel p.1 p.2.1 p.2.2 * wkeTestDiff φ p.1 p.2.1 p.2.2) (μ.prod (μ.prod μ))) :
    wkeCollision μ φ ≤ 0 := by
  set μ₃ : Measure (ℝ × ℝ × ℝ) := μ.prod (μ.prod μ)
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ wkeKernel p.1 p.2.1 p.2.2 * wkeTestDiff φ p.1 p.2.1 p.2.2
  let σ₂₃ : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
    (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm
  let σ₁₂ : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
        MeasurableEquiv.prodAssoc)
  have hmp₂₃ : MeasurePreserving σ₂₃ μ₃ μ₃ :=
    (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  have hmp₁₂ : MeasurePreserving σ₁₂ μ₃ μ₃ :=
    (measurePreserving_prodAssoc μ μ μ).symm.trans
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id μ)).trans
        (measurePreserving_prodAssoc μ μ μ))
  have hmp_cyc : MeasurePreserving (σ₁₂.trans σ₂₃) μ₃ μ₃ := hmp₁₂.trans hmp₂₃
  have hIntF : Integrable F μ₃ := hInt
  have hInt₂₃ : Integrable (fun p ↦ F (σ₂₃ p)) μ₃ :=
    (hmp₂₃.integrable_comp_emb σ₂₃.measurableEmbedding).mpr hIntF
  have hInt_cyc : Integrable (fun p ↦ F ((σ₁₂.trans σ₂₃) p)) μ₃ :=
    (hmp_cyc.integrable_comp_emb (σ₁₂.trans σ₂₃).measurableEmbedding).mpr hIntF
  have hsum_le :
      (∫ p, (F p + F (σ₂₃ p) + F ((σ₁₂.trans σ₂₃) p)) ∂μ₃) ≤ 0 := by
    refine integral_nonpos_of_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have hswap : ∀ a b c : ℝ, F (b, a, c) = F (a, b, c) := fun a b c ↦ by
      simp only [F, wkeKernel_swap12, wkeTestDiff_swap12]
    have h6 := wkeKernel_mul_wkeTestDiff_six_perms_nonpos hφ p
    have hgrp :
        F p + F (σ₂₃ p) + F ((σ₁₂.trans σ₂₃) p) =
          (1 / 2 : ℝ) * (F p + F (p.2.1, p.1, p.2.2) + F (p.1, p.2.2, p.2.1) +
            F (p.2.2, p.1, p.2.1) + F (p.2.1, p.2.2, p.1) + F (p.2.2, p.2.1, p.1)) := by
      have h1 : F (σ₂₃ p) = F (p.1, p.2.2, p.2.1) := rfl
      have h2 : F ((σ₁₂.trans σ₂₃) p) = F (p.2.1, p.2.2, p.1) := rfl
      rw [h1, h2, hswap p.1 p.2.1 p.2.2, hswap p.1 p.2.2 p.2.1, hswap p.2.1 p.2.2 p.1]
      ring
    change F p + F (σ₂₃ p) + F ((σ₁₂.trans σ₂₃) p) ≤ 0
    linarith
  have hadd1 : (∫ p, (F p + F (σ₂₃ p) + F ((σ₁₂.trans σ₂₃) p)) ∂μ₃) =
      (∫ p, (F p + F (σ₂₃ p)) ∂μ₃) + (∫ p, F ((σ₁₂.trans σ₂₃) p) ∂μ₃) :=
    integral_add (hIntF.add hInt₂₃) hInt_cyc
  rw [hadd1, integral_add hIntF hInt₂₃, hmp₂₃.integral_comp' F,
    hmp_cyc.integral_comp' F] at hsum_le
  rw [wkeCollision_def]; change (∫ p, F p ∂μ₃) ≤ 0; linarith

/-! ### 3. Sharpness Counterexample for Non-Separated Asymptotic Support -/

/-- The bounded harmonic-accumulation frequency set `{1 - 1 / (k + 2) : k ∈ ℕ} ⊆ (0, 1)`. -/
@[expose] def wkeHarmonicSupport : Set ℝ := {x : ℝ | ∃ k : ℕ, x = 1 - 1 / ((k : ℝ) + 2)}

theorem wkeHarmonicSupport_def :
    wkeHarmonicSupport = {x : ℝ | ∃ k : ℕ, x = 1 - 1 / ((k : ℝ) + 2)} := rfl

@[simp] theorem mem_wkeHarmonicSupport_iff {x : ℝ} :
    x ∈ wkeHarmonicSupport ↔ ∃ k : ℕ, x = 1 - 1 / ((k : ℝ) + 2) := Iff.rfl

/-- `wkeHarmonicSupport` is contained in the open unit interval `(0, 1)`. -/
theorem wkeHarmonicSupport_subset_Ioo : wkeHarmonicSupport ⊆ Ioo 0 1 := by
  rintro x ⟨k, rfl⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hinv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
  have hinv_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
  exact ⟨by linarith, by linarith⟩

private lemma mem_wkeAsymptoticSupport_harmonic_one :
    (1 : ℝ) ∈ wkeAsymptoticSupport wkeHarmonicSupport := by
  have hApos := wkeHarmonicSupport_subset_Ioo.trans Ioo_subset_Ioi_self
  have ha0 : (1 / 2 : ℝ) ∈ wkeAsymptoticSupport wkeHarmonicSupport :=
    subset_wkeAsymptoticSupport _ ⟨0, by norm_num⟩
  have ha1 : (2 / 3 : ℝ) ∈ wkeAsymptoticSupport wkeHarmonicSupport :=
    subset_wkeAsymptoticSupport _ ⟨1, by norm_num⟩
  have h56 : (5 / 6 : ℝ) ∈ wkeAsymptoticSupport wkeHarmonicSupport := by
    convert wkeAsymptoticSupport_closed_three hApos ha1 ha1 ha0 (by norm_num) using 1
    norm_num
  convert wkeAsymptoticSupport_closed_three hApos h56 ha1 ha0 (by norm_num) using 1; norm_num

private lemma mem_wkeAsymptoticSupport_harmonic_unit_fractions :
    ∀ k : ℕ, 1 / ((k : ℝ) + 2) ∈ wkeAsymptoticSupport wkeHarmonicSupport := by
  have hApos := wkeHarmonicSupport_subset_Ioo.trans Ioo_subset_Ioi_self
  have ha0 : (1 / 2 : ℝ) ∈ wkeAsymptoticSupport wkeHarmonicSupport :=
    subset_wkeAsymptoticSupport _ ⟨0, by norm_num⟩
  have h1 := mem_wkeAsymptoticSupport_harmonic_one
  have h32 : (3 / 2 : ℝ) ∈ wkeAsymptoticSupport wkeHarmonicSupport := by
    convert wkeAsymptoticSupport_closed_three hApos h1 h1 ha0 (by norm_num) using 1; norm_num
  have h2 : (2 : ℝ) ∈ wkeAsymptoticSupport wkeHarmonicSupport := by
    convert wkeAsymptoticSupport_closed_three hApos h32 h1 ha0 (by norm_num) using 1; norm_num
  intro k
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hinv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
  have hak : 1 - 1 / ((k : ℝ) + 2) ∈ wkeAsymptoticSupport wkeHarmonicSupport :=
    subset_wkeAsymptoticSupport _ ⟨k, rfl⟩
  have h1_plus : 1 + 1 / ((k : ℝ) + 2) ∈ wkeAsymptoticSupport wkeHarmonicSupport := by
    convert wkeAsymptoticSupport_closed_three hApos h1 h1 hak (by linarith) using 1; ring
  convert wkeAsymptoticSupport_closed_three hApos h1 h1_plus h2 (by linarith) using 1; ring

private lemma mem_wkeAsymptoticSupport_harmonic_nat_mul_unit (k : ℕ) :
    ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) / ((k : ℝ) + 2) ∈ wkeAsymptoticSupport wkeHarmonicSupport := by
  have hApos := wkeHarmonicSupport_subset_Ioo.trans Ioo_subset_Ioi_self
  have h1 := mem_wkeAsymptoticSupport_harmonic_one
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hinv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
  have hak : 1 - 1 / ((k : ℝ) + 2) ∈ wkeAsymptoticSupport wkeHarmonicSupport :=
    subset_wkeAsymptoticSupport _ ⟨k, rfl⟩
  have h1_plus : 1 + 1 / ((k : ℝ) + 2) ∈ wkeAsymptoticSupport wkeHarmonicSupport := by
    convert wkeAsymptoticSupport_closed_three hApos h1 h1 hak (by linarith) using 1; ring
  intro n; induction n with
  | zero => simpa using mem_wkeAsymptoticSupport_harmonic_unit_fractions k
  | succ n ih =>
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / ((k : ℝ) + 2) + (1 + 1 / ((k : ℝ) + 2)) - 1 := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / ((k : ℝ) + 2) := by positivity
      linarith
    convert wkeAsymptoticSupport_closed_three hApos ih h1_plus h1 hpos using 1; push_cast; ring

/-- When `inf A* = 0`, `wkeAsymptoticSupport wkeHarmonicSupport` contains arbitrarily small
positive frequencies (`∀ ε > 0, ∃ x ∈ wkeAsymptoticSupport wkeHarmonicSupport, x < ε`). -/
theorem wkeHarmonicSupport_asymptotic_arbitrarily_small {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ wkeAsymptoticSupport wkeHarmonicSupport, x < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk2 : 1 / ε < (k : ℝ) + 2 := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := (one_div_pos.mpr hε).trans hk2
  refine ⟨1 / ((k : ℝ) + 2), mem_wkeAsymptoticSupport_harmonic_unit_fractions k, ?_⟩
  rw [div_lt_iff₀ hk2_pos]; have h1 := (div_lt_iff₀ hε).mp hk2; linarith

/-- Every nonempty open subinterval `(a, b) ⊆ (0, ∞)` meets
`wkeAsymptoticSupport wkeHarmonicSupport`. -/
theorem wkeHarmonicSupport_asymptotic_inter_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ x ∈ wkeAsymptoticSupport wkeHarmonicSupport, a < x ∧ x < b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (b - a))
  have hk2 : 1 / (b - a) < (k : ℝ) + 2 := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := (one_div_pos.mpr hba).trans hk2
  set d : ℝ := 1 / ((k : ℝ) + 2)
  have hd_pos : 0 < d := by positivity
  have hd_lt : d < b - a := by
    rw [div_lt_iff₀ hk2_pos]; have h1 := (div_lt_iff₀ hba).mp hk2; linarith
  set n : ℕ := ⌊a / d⌋₊
  have hn_le : (n : ℝ) * d ≤ a := (le_div_iff₀ hd_pos).mp (Nat.floor_le (by positivity))
  have ha_lt : a < ((n + 1 : ℕ) : ℝ) * d := by
    simpa [Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hd_pos).mp (Nat.lt_floor_add_one (a / d))
  refine ⟨((n + 1 : ℕ) : ℝ) / ((k : ℝ) + 2),
    mem_wkeAsymptoticSupport_harmonic_nat_mul_unit k n, ?_, ?_⟩
  · simpa [d, div_eq_mul_inv] using ha_lt
  · have hstep : ((n + 1 : ℕ) : ℝ) * d = (n : ℝ) * d + d := by push_cast; ring
    have hlt_b : ((n + 1 : ℕ) : ℝ) * d < b := by linarith
    simpa [d, div_eq_mul_inv] using hlt_b

/-- `wkeAsymptoticSupport wkeHarmonicSupport` is dense in `(0, ∞)` (`Ioi 0 ⊆ closure A*`). -/
theorem wkeHarmonicSupport_asymptotic_dense_Ioi :
    Ioi (0 : ℝ) ⊆ closure (wkeAsymptoticSupport wkeHarmonicSupport) := by
  intro y hy; rw [Metric.mem_closure_iff]; intro ε hε
  set a : ℝ := max (y / 2) (y - ε / 2)
  set b : ℝ := y + ε / 2
  have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hy) (le_max_left _ _)
  have hay : a < y := max_lt (half_lt_self hy) (by linarith)
  have hyb : y < b := by dsimp [b]; linarith
  obtain ⟨x, hx, hax, hxb⟩ := wkeHarmonicSupport_asymptotic_inter_Ioo ha_pos (hay.trans hyb)
  refine ⟨x, hx, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : y - ε / 2 ≤ a := le_max_right _ _
  dsimp [b] at hxb; exact ⟨by linarith, by linarith⟩

/-- The topological closure of `wkeAsymptoticSupport wkeHarmonicSupport` in `ℝ` is `[0, ∞)`. -/
theorem closure_wkeHarmonicSupport_asymptotic :
    closure (wkeAsymptoticSupport wkeHarmonicSupport) = Ici 0 := by
  refine Subset.antisymm ?_ ?_
  · exact isClosed_Ici.closure_subset_iff.mpr
      ((wkeAsymptoticSupport_subset_Ioi
        (wkeHarmonicSupport_subset_Ioo.trans Ioo_subset_Ioi_self)).trans Ioi_subset_Ici_self)
  · rw [← closure_Ioi (0 : ℝ)]
    exact isClosed_closure.closure_subset_iff.mpr wkeHarmonicSupport_asymptotic_dense_Ioi

/-- Subspace density of `wkeAsymptoticSupport wkeHarmonicSupport` inside `Set.Ioi (0 : ℝ)`. -/
theorem dense_subtype_wkeHarmonicSupport_asymptotic :
    Dense {x : Ioi (0 : ℝ) | (x : ℝ) ∈ wkeAsymptoticSupport wkeHarmonicSupport} := by
  rw [dense_iff_closure_eq, Set.ext_iff]; rintro ⟨y, hy0⟩; simp only [mem_univ, iff_true]
  have hycl := wkeHarmonicSupport_asymptotic_dense_Ioi hy0
  rw [Metric.mem_closure_iff] at hycl ⊢; intro ε hε
  obtain ⟨x, hx, hdist⟩ := hycl (min ε (y / 2)) (lt_min hε (half_pos hy0))
  rw [Real.dist_eq, abs_lt] at hdist
  have hx0 : 0 < x := by linarith [(min_le_right ε (y / 2))]
  refine ⟨⟨x, hx0⟩, hx, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
  have hmin : min ε (y / 2) ≤ ε := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

end MeasureTheory
