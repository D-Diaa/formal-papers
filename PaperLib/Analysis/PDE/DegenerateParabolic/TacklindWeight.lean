module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Täcklind Weight Functions and Log-Radial Growth Classes

This module develops the functional-analytic growth classes underlying generalized
Tikhonov–Täcklind uniqueness theorems for degenerate second-order parabolic equations:

* **Täcklind weight functions** `PaperLib.DegenerateParabolic.IsTacklindFunction`: positive,
  nondecreasing functions `h : ℝ → ℝ` on `[1, ∞)` whose reciprocals fail to be Lebesgue integrable
  on `[1, ∞)` (`∫_1^∞ ds / h(s) = ∞`), together with constant constructors, monotonicity comparison,
  argument-and-value scaling, divergence of finite-interval integrals `∫_{r₀}^R ds / h(s) → +∞`,
  and dyadic Täcklind time-step grid divergence
  `PaperLib.DegenerateParabolic.exists_tacklind_grid_sum_gt`.
* **Log-radial generalized Tikhonov–Täcklind growth**
  `PaperLib.DegenerateParabolic.HasLogRadialTacklindGrowth`: spatial growth controlled by
  `C * exp(ρ(x) * h(ρ(x)))` where `ρ(x) = log √(‖x‖² + e²) ≥ 1` (`logRadialCoord`), closed under
  negation, addition, subtraction, and scalar multiplication, and implied by asymptotic growth
  `C₀ * exp(log ‖x‖ * h(log ‖x‖))` outside a ball (`HasLogRadialTacklindGrowth.of_asymptotic`).

## Main declarations

* `PaperLib.DegenerateParabolic.IsTacklindFunction`,
  `PaperLib.DegenerateParabolic.isTacklindFunction_def`,
  `PaperLib.DegenerateParabolic.isTacklindFunction_iff`,
  `PaperLib.DegenerateParabolic.IsTacklindFunction.monotoneOn`,
  `PaperLib.DegenerateParabolic.IsTacklindFunction.pos`,
  `PaperLib.DegenerateParabolic.IsTacklindFunction.not_integrableOn`,
  `PaperLib.DegenerateParabolic.IsTacklindFunction.of_const`,
  `PaperLib.DegenerateParabolic.IsTacklindFunction.of_le`,
  `PaperLib.DegenerateParabolic.IsTacklindFunction.comp_mul_const`,
  `PaperLib.DegenerateParabolic.IsTacklindFunction.exists_intervalIntegral_ge`,
  `PaperLib.DegenerateParabolic.exists_tacklind_grid_sum_gt`.
* `PaperLib.DegenerateParabolic.logRadialCoord`,
  `PaperLib.DegenerateParabolic.logRadialCoord_def`,
  `PaperLib.DegenerateParabolic.one_le_logRadialCoord`,
  `PaperLib.DegenerateParabolic.log_norm_le_logRadialCoord`,
  `PaperLib.DegenerateParabolic.HasLogRadialTacklindGrowth`,
  `PaperLib.DegenerateParabolic.hasLogRadialTacklindGrowth_def`,
  `PaperLib.DegenerateParabolic.hasLogRadialTacklindGrowth_iff`,
  `PaperLib.DegenerateParabolic.hasLogRadialTacklindGrowth_zero`,
  `PaperLib.DegenerateParabolic.HasLogRadialTacklindGrowth.neg`,
  `PaperLib.DegenerateParabolic.HasLogRadialTacklindGrowth.add`,
  `PaperLib.DegenerateParabolic.HasLogRadialTacklindGrowth.sub`,
  `PaperLib.DegenerateParabolic.HasLogRadialTacklindGrowth.smul`,
  `PaperLib.DegenerateParabolic.HasLogRadialTacklindGrowth.of_asymptotic`.

## References

* D. G. Aronson and P. Besala, *Uniqueness of solutions of the Cauchy problem for parabolic
  equations*, J. Math. Anal. Appl. 13 (1966), 516–526. doi:10.1016/0022-247x(66)90046-1.
* S. Eidelman, S. Kamin, and F. Porper, *Uniqueness of solutions of the Cauchy problem for
  parabolic equations degenerating at infinity*, Asymptotic Anal. 22 (2000), 349–358.
  doi:10.3233/asy-2000-388.
* O. A. Oleĭnik and E. V. Radkevič, *Second Order Equations with Nonnegative Characteristic Form*,
  Plenum Press / Springer, 1973. doi:10.1007/978-1-4684-8965-1.
-/

public section

noncomputable section

open Filter Set Real MeasureTheory
open scoped Topology

namespace PaperLib.DegenerateParabolic

/-! ### Part 1: Täcklind Weight Functions -/

section TacklindFunctions

/-- A Täcklind weight function `h : ℝ → ℝ` is positive and nondecreasing on `[1, ∞)` with
non-integrable reciprocal `∫_1^∞ (h s)⁻¹ ds = ∞`. -/
@[expose]
def IsTacklindFunction (h : ℝ → ℝ) : Prop :=
  MonotoneOn h (Ici 1) ∧ (∀ s ≥ 1, 0 < h s) ∧ ¬ IntegrableOn (fun s ↦ (h s)⁻¹) (Ici 1)

/-- Defining formula for `IsTacklindFunction`. -/
theorem isTacklindFunction_def (h : ℝ → ℝ) :
    IsTacklindFunction h =
      (MonotoneOn h (Ici 1) ∧ (∀ s ≥ 1, 0 < h s) ∧ ¬ IntegrableOn (fun s ↦ (h s)⁻¹) (Ici 1)) :=
  rfl

/-- Characterization of `IsTacklindFunction`. -/
@[grind =]
theorem isTacklindFunction_iff {h : ℝ → ℝ} :
    IsTacklindFunction h ↔
      MonotoneOn h (Ici 1) ∧ (∀ s ≥ 1, 0 < h s) ∧ ¬ IntegrableOn (fun s ↦ (h s)⁻¹) (Ici 1) :=
  Iff.rfl

/-- Monotonicity of a Täcklind function on `[1, ∞)`. -/
theorem IsTacklindFunction.monotoneOn {h : ℝ → ℝ} (hh : IsTacklindFunction h) :
    MonotoneOn h (Ici 1) :=
  hh.1

/-- Strict positivity of a Täcklind function on `[1, ∞)`. -/
theorem IsTacklindFunction.pos {h : ℝ → ℝ} (hh : IsTacklindFunction h) {s : ℝ} (hs : 1 ≤ s) :
    0 < h s :=
  hh.2.1 s hs

/-- Non-integrability of `(h s)⁻¹` on `[1, ∞)` for a Täcklind function `h`. -/
theorem IsTacklindFunction.not_integrableOn {h : ℝ → ℝ} (hh : IsTacklindFunction h) :
    ¬ IntegrableOn (fun s ↦ (h s)⁻¹) (Ici 1) :=
  hh.2.2

/-- Every strictly positive constant function is a Täcklind function. -/
theorem IsTacklindFunction.of_const {c : ℝ} (hc : 0 < c) :
    IsTacklindFunction (fun _ ↦ c) := by
  refine ⟨monotoneOn_const, fun _ _ ↦ hc, fun hint ↦ ?_⟩
  rw [integrableOn_const_iff] at hint
  rcases hint with h0 | hfin
  · simp [hc.ne'] at h0
  · simp at hfin

/-- Comparison principle for Täcklind functions: any positive nondecreasing function on `[1, ∞)`
bounded above by a Täcklind function `h₂` is itself a Täcklind function. -/
theorem IsTacklindFunction.of_le {h₁ h₂ : ℝ → ℝ}
    (h₁_pos : ∀ s ≥ 1, 0 < h₁ s) (h₁_mono : MonotoneOn h₁ (Ici 1))
    (hle : ∀ s ≥ 1, h₁ s ≤ h₂ s) (hh₂ : IsTacklindFunction h₂) :
    IsTacklindFunction h₁ := by
  refine ⟨h₁_mono, h₁_pos, fun hint₁ ↦ hh₂.not_integrableOn ?_⟩
  have haes : AEStronglyMeasurable (fun s ↦ (h₂ s)⁻¹) (volume.restrict (Ici 1)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ici hh₂.monotoneOn).inv.aestronglyMeasurable
  refine hint₁.mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 1 ≤ s)
  have h1 : 0 < h₁ s := h₁_pos s hs
  have h2 : 0 < h₂ s := hh₂.pos hs
  rw [Real.norm_of_nonneg (inv_nonneg.2 h2.le)]
  exact inv_anti₀ h1 (hle s hs)

private theorem antitoneOn_inv_intervalIntegrable {h : ℝ → ℝ} (hh : IsTacklindFunction h)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ (h s)⁻¹) (volume : Measure ℝ) a b := by
  have hmono : MonotoneOn (fun s ↦ -(h s)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx y hy hxy
    exact neg_le_neg (inv_anti₀ (hh.pos (ha.trans hx.1))
      (hh.monotoneOn (ha.trans hx.1) (ha.trans hy.1) hxy))
  convert (hmono.intervalIntegrable (μ := volume)).neg using 1
  ext s
  simp

/-- Scaling the argument and value of a Täcklind function by a positive factor `c ≥ 1` preserves
`IsTacklindFunction`. -/
theorem IsTacklindFunction.comp_mul_const {h : ℝ → ℝ} (hh : IsTacklindFunction h)
    {c : ℝ} (hc : 1 ≤ c) :
    IsTacklindFunction (fun s ↦ c * h (c * s)) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hcs_ge : ∀ s ≥ 1, 1 ≤ c * s := fun s hs ↦ one_le_mul_of_one_le_of_one_le hc hs
  refine ⟨fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left
      (hh.monotoneOn (hcs_ge x hx) (hcs_ge y hy) (mul_le_mul_of_nonneg_left hxy hc_pos.le))
      hc_pos.le,
    fun s hs ↦ mul_pos hc_pos (hh.pos (hcs_ge s hs)), fun hint ↦ hh.not_integrableOn ?_⟩
  let g : ℝ → ℝ := fun u ↦ (h u)⁻¹
  have hg_anti : AntitoneOn g (Ici 1) := fun x hx y hy hxy ↦
    inv_anti₀ (hh.pos hx) (hh.monotoneOn hx hy hxy)
  have hg_nonneg : ∀ u ≥ 1, 0 ≤ g u := fun u hu ↦ inv_nonneg.2 (hh.pos hu).le
  let I₀ : ℝ := ∫ s in Ici (1 : ℝ), (c * h (c * s))⁻¹
  have hI₀_nonneg : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ici fun s hs ↦
    inv_nonneg.2 (mul_pos hc_pos (hh.pos (hcs_ge s hs))).le
  have hbnd : ∀ R' : ℝ, ∫ u in c..R', ‖g u‖ ≤ c ^ 2 * I₀ := fun R' ↦ by
    by_cases hR' : c ≤ R'
    · let R : ℝ := R' / c
      have hR_ge : 1 ≤ R := (one_le_div hc_pos).2 hR'
      have hcR : c * R = R' := mul_div_cancel₀ R' hc_pos.ne'
      have heq_norm : ∫ u in c..R', ‖g u‖ = ∫ u in c..R', g u := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hR']
        filter_upwards with u hu
        exact Real.norm_of_nonneg (hg_nonneg u (hc.trans hu.1.le))
      have hcomp : ∫ u in c..R', g u = c * ∫ s in 1..R, g (c * s) := by
        have h1 := intervalIntegral.integral_comp_mul_left g hc_pos.ne' (a := (1 : ℝ)) (b := R)
        rw [mul_one, hcR, smul_eq_mul] at h1
        have h2 : c * (c⁻¹ * ∫ u in c..R', g u) = c * ∫ s in 1..R, g (c * s) := by rw [h1]
        simpa [mul_inv_cancel_left₀ hc_pos.ne'] using h2
      have hscaled : ∫ s in 1..R, g (c * s) = c * ∫ s in 1..R, (c * h (c * s))⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp [g]
        field_simp
      have hsub : ∫ s in 1..R, (c * h (c * s))⁻¹ ≤ I₀ := by
        rw [intervalIntegral.integral_of_le hR_ge]
        exact setIntegral_mono_set hint
          (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦
            inv_nonneg.2 (mul_pos hc_pos (hh.pos (hcs_ge s hs))).le)
          (ae_of_all _ fun _ h ↦ h.1.le)
      rw [heq_norm, hcomp, hscaled]
      nlinarith [sq_nonneg c]
    · push Not at hR'
      rw [intervalIntegral.integral_of_ge hR'.le]
      have hnonneg : 0 ≤ ∫ u in Ioc R' c, ‖g u‖ :=
        setIntegral_nonneg measurableSet_Ioc fun u _ ↦ norm_nonneg _
      have : 0 ≤ c ^ 2 * I₀ := mul_nonneg (sq_nonneg c) hI₀_nonneg
      linarith
  have hfi : ∀ R' : ℝ, IntegrableOn g (Ioc c R') := fun R' ↦ by
    by_cases hR' : c ≤ R'
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR').1
        (antitoneOn_inv_intervalIntegrable hh hc hR')
    · push Not at hR'
      rw [Ioc_eq_empty_of_le hR'.le]
      exact integrableOn_empty
  have hint_Ioi : IntegrableOn g (Ioi c) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (c ^ 2 * I₀) c
      hfi tendsto_id (Eventually.of_forall hbnd)
  have hIcc : IntegrableOn g (Icc 1 c) :=
    (hg_anti.mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  rw [← Icc_union_Ioi_eq_Ici hc]
  exact hIcc.union hint_Ioi

/-- For any Täcklind function `h`, base point `r₀ ≥ 1`, and threshold `M : ℝ`, the finite-interval
integral `∫ s in r₀..R, (h s)⁻¹` exceeds `M` for sufficiently large `R > r₀`. -/
theorem IsTacklindFunction.exists_intervalIntegral_ge {h : ℝ → ℝ} (hh : IsTacklindFunction h)
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀) (M : ℝ) :
    ∃ R > r₀, M ≤ ∫ s in r₀..R, (h s)⁻¹ := by
  let g : ℝ → ℝ := fun s ↦ (h s)⁻¹
  have hg_anti : AntitoneOn g (Ici 1) := fun x hx y hy hxy ↦
    inv_anti₀ (hh.pos hx) (hh.monotoneOn hx hy hxy)
  have hg_nonneg : ∀ s ∈ Ici (1 : ℝ), 0 ≤ g s := fun s hs ↦ inv_nonneg.2 (hh.pos hs).le
  have hg_not_Ioi : ¬ IntegrableOn g (Ioi r₀) := by
    intro hint_Ioi
    have hg_Icc : IntegrableOn g (Icc 1 r₀) :=
      (hg_anti.mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
    have hunion : Ici (1 : ℝ) = Icc 1 r₀ ∪ Ioi r₀ := (Icc_union_Ioi_eq_Ici hr₀).symm
    have hint_Ici : IntegrableOn g (Ici 1) := by
      rw [hunion]
      exact hg_Icc.union hint_Ioi
    exact hh.not_integrableOn hint_Ici
  by_contra! hlt
  have hbnd : ∀ R : ℝ, ∫ s in r₀..R, ‖g s‖ ≤ max M 0 := fun R ↦ by
    by_cases hR : r₀ ≤ R
    · have heq : ∫ s in r₀..R, ‖g s‖ = ∫ s in r₀..R, g s := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hR]
        filter_upwards with s hs
        exact Real.norm_of_nonneg (hg_nonneg s (hr₀.trans hs.1.le))
      rw [heq]
      rcases eq_or_lt_of_le hR with rfl | hR_gt
      · simp
      · exact ((hlt R hR_gt).le).trans (le_max_left M 0)
    · push Not at hR
      rw [intervalIntegral.integral_of_ge hR.le]
      have hnonneg : 0 ≤ ∫ s in Ioc R r₀, ‖g s‖ :=
        setIntegral_nonneg measurableSet_Ioc fun s _ ↦ norm_nonneg _
      linarith [le_max_right M 0]
  have hfi : ∀ R : ℝ, IntegrableOn g (Ioc r₀ R) := fun R ↦ by
    by_cases hR : r₀ ≤ R
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1
        (antitoneOn_inv_intervalIntegrable hh hr₀ hR)
    · push Not at hR
      rw [Ioc_eq_empty_of_le hR.le]
      exact integrableOn_empty
  exact hg_not_Ioi (integrableOn_Ioi_of_intervalIntegral_norm_bounded (max M 0) r₀
    hfi tendsto_id (Eventually.of_forall hbnd))

/-- Dyadic Täcklind time-step divergence lemma: for `r_k = 2^k r₀`, `α_k = max (2 h(r_k)) 1`,
`β_k = A α_k² + 1`, and `Δt_k = α_k (r_k - r_{k-1}) / β_{k+1}`, the partial sums
`∑_{k=1}^N Δt_k` exceed any prescribed time horizon `T₀`. -/
theorem exists_tacklind_grid_sum_gt {h : ℝ → ℝ} (hh : IsTacklindFunction h)
    {r₀ A T₀ : ℝ} (hr₀ : 1 ≤ r₀) (hA : 0 < A) :
    ∃ N : ℕ, 1 ≤ N ∧
      T₀ < ∑ k ∈ Finset.Icc 1 N,
        (max (2 * h ((2 : ℝ) ^ k * r₀)) 1 *
          ((2 : ℝ) ^ k * r₀ - (2 : ℝ) ^ (k - 1) * r₀)) /
          (A * (max (2 * h ((2 : ℝ) ^ (k + 1) * r₀)) 1) ^ 2 + 1) := by
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * r₀
  have hr_ge : ∀ k : ℕ, r₀ ≤ r k := fun k ↦ by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    simpa [r] using mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hr₀)
  have hr_one : ∀ k : ℕ, 1 ≤ r k := fun k ↦ hr₀.trans (hr_ge k)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ zero_lt_one.trans_le (hr_one k)
  have hr_succ : ∀ k : ℕ, r (k + 1) = 2 * r k := fun k ↦ by
    simp only [r, pow_succ, mul_comm, mul_left_comm]
  have hh_pos : ∀ k : ℕ, 0 < h (r k) := fun k ↦ hh.pos (hr_one k)
  have hh_mono : ∀ {i k : ℕ}, i ≤ k → h (r i) ≤ h (r k) := fun {i k} hik ↦
    hh.monotoneOn (hr_one i) (hr_one k)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hik) (zero_le_one.trans hr₀))
  let α : ℕ → ℝ := fun k ↦ max (2 * h (r k)) 1
  let β : ℕ → ℝ := fun k ↦ A * (α k) ^ 2 + 1
  let Δt : ℕ → ℝ := fun k ↦ (α k * (r k - r (k - 1))) / β (k + 1)
  let a : ℕ → ℝ := fun k ↦ r k / h (r k)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ div_pos (hr_pos k) (hh_pos k)
  have hr₀_hpos : 0 < h (r 0) := hh_pos 0
  let Cα : ℝ := 2 + (h (r 0))⁻¹
  have _hCα_pos : 0 < Cα := by positivity
  have hα_le : ∀ k : ℕ, α k ≤ Cα * h (r k) := fun k ↦ by
    refine max_le ?_ ?_
    · have : (2 : ℝ) ≤ Cα := by dsimp [Cα]; linarith [inv_pos.2 hr₀_hpos]
      exact mul_le_mul_of_nonneg_right this (hh_pos k).le
    · have h0 : 1 = (h (r 0))⁻¹ * h (r 0) := (inv_mul_cancel₀ hr₀_hpos.ne').symm
      have h1 : 1 ≤ (h (r 0))⁻¹ * h (r k) :=
        h0 ▸ mul_le_mul_of_nonneg_left (hh_mono (Nat.zero_le k)) (inv_nonneg.2 hr₀_hpos.le)
      have h2 : (h (r 0))⁻¹ * h (r k) ≤ Cα * h (r k) := by
        dsimp [Cα]
        nlinarith [hh_pos k]
      exact h1.trans h2
  let B : ℝ := A * Cα ^ 2 + ((h (r 0))⁻¹) ^ 2
  have hB_pos : 0 < B := by positivity
  have hβ_le : ∀ k : ℕ, β (k + 1) ≤ B * (h (r (k + 1))) ^ 2 := fun k ↦ by
    have hα_sq : (α (k + 1)) ^ 2 ≤ Cα ^ 2 * (h (r (k + 1))) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (hα_le (k + 1)) 2
      linarith [show (Cα * h (r (k + 1))) ^ 2 = Cα ^ 2 * (h (r (k + 1))) ^ 2 by ring]
    have h1 : (1 : ℝ) ≤ ((h (r 0))⁻¹) ^ 2 * (h (r (k + 1))) ^ 2 := by
      have h0 : (1 : ℝ) = ((h (r 0))⁻¹ * h (r 0)) ^ 2 := by
        rw [inv_mul_cancel₀ hr₀_hpos.ne', one_pow]
      calc (1 : ℝ) = ((h (r 0))⁻¹ * h (r 0)) ^ 2 := h0
        _ ≤ ((h (r 0))⁻¹ * h (r (k + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hh_mono (Nat.zero_le _)) (inv_nonneg.2 hr₀_hpos.le)) 2
        _ = ((h (r 0))⁻¹) ^ 2 * (h (r (k + 1))) ^ 2 := by ring
    dsimp [β, B]
    nlinarith
  have hΔt_ge : ∀ k ≥ 1, (1 / (4 * B)) * (a (k + 1) ^ 2 / a k) ≤ Δt k := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    have hdiff : r (m + 1) - r m = r m := by rw [hr_succ]; ring
    have hnum : r (m + 1) * h (r (m + 1)) ≤ α (m + 1) * (r (m + 1) - r m) := by
      rw [hdiff]
      have h1 : 2 * h (r (m + 1)) ≤ α (m + 1) := le_max_left _ _
      calc r (m + 1) * h (r (m + 1)) = (2 * h (r (m + 1))) * r m := by rw [hr_succ]; ring
        _ ≤ α (m + 1) * r m := mul_le_mul_of_nonneg_right h1 (hr_pos m).le
    have hden_pos : 0 < β (m + 2) := by dsimp [β]; positivity
    have _hden2_pos : 0 < B * (h (r (m + 2))) ^ 2 := mul_pos hB_pos (sq_pos_of_pos (hh_pos _))
    have hquot : (r (m + 1) * h (r (m + 1))) / (B * (h (r (m + 2))) ^ 2) ≤ Δt (m + 1) := by
      dsimp [Δt]
      calc (r (m + 1) * h (r (m + 1))) / (B * (h (r (m + 2))) ^ 2)
          ≤ (r (m + 1) * h (r (m + 1))) / β (m + 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (hr_pos _).le (hh_pos _).le) hden_pos (hβ_le _)
        _ ≤ (α (m + 1) * (r (m + 1) - r m)) / β (m + 2) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
    have hid : (1 / (4 * B)) * (a (m + 2) ^ 2 / a (m + 1)) =
        (r (m + 1) * h (r (m + 1))) / (B * (h (r (m + 2))) ^ 2) := by
      dsimp [a]
      rw [hr_succ (m + 1)]
      have h1 : r (m + 1) ≠ 0 := (hr_pos _).ne'
      have h2 : h (r (m + 1)) ≠ 0 := (hh_pos _).ne'
      have _h3 : h (r (m + 2)) ≠ 0 := (hh_pos _).ne'
      have hB' : B ≠ 0 := hB_pos.ne'
      field_simp
      ring
    exact (hid.trans_le hquot)
  have hint_le_a : ∀ k : ℕ, ∫ s in r k..r (k + 1), (h s)⁻¹ ≤ a k := fun k ↦ by
    have hle_rk : r k ≤ r (k + 1) := by rw [hr_succ]; linarith [hr_pos k]
    have hint_const : ∫ _ in r k..r (k + 1), (h (r k))⁻¹ = a k := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hr_succ]
      dsimp [a]
      have hh' : h (r k) ≠ 0 := (hh_pos k).ne'
      field_simp
      ring
    have hmono_int : ∫ s in r k..r (k + 1), (h s)⁻¹ ≤ ∫ _ in r k..r (k + 1), (h (r k))⁻¹ := by
      refine intervalIntegral.integral_mono_on hle_rk
        (antitoneOn_inv_intervalIntegrable hh (hr_one k) hle_rk) intervalIntegrable_const
        fun s hs ↦ ?_
      exact inv_anti₀ (hh_pos k) (hh.monotoneOn (hr_one k) ((hr_one k).trans hs.1) hs.1)
    linarith
  have hint_sum : ∀ N : ℕ, ∫ s in r 0..r (N + 2), (h s)⁻¹ ≤ ∑ k ∈ Finset.range (N + 2), a k := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h01 : r 0 ≤ r 1 := by rw [hr_succ]; linarith [hr_pos 0]
      have h12 : r 1 ≤ r 2 := by rw [hr_succ]; linarith [hr_pos 1]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (antitoneOn_inv_intervalIntegrable hh (hr_one 0) h01)
        (antitoneOn_inv_intervalIntegrable hh (hr_one 1) h12)]
      exact add_le_add (hint_le_a 0) (hint_le_a 1)
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h0n : r 0 ≤ r (N + 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.zero_le _))
          (zero_le_one.trans hr₀)
      have hnn : r (N + 2) ≤ r (N + 3) := by rw [hr_succ (N + 2)]; linarith [hr_pos (N + 2)]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (antitoneOn_inv_intervalIntegrable hh (hr_one 0) h0n)
        (antitoneOn_inv_intervalIntegrable hh (hr_one (N + 2)) hnn)]
      exact add_le_add ih (hint_le_a (N + 2))
  let M₀ : ℝ := max (a 1) (8 * B * (max T₀ 1 + 1))
  obtain ⟨R, hR_gt, hR_int⟩ := hh.exists_intervalIntegral_ge hr₀ (a 0 + a 1 + M₀)
  have hr0_eq : r 0 = r₀ := by simp [r]
  rw [← hr0_eq] at hR_gt hR_int
  have h_tendsto : Tendsto (fun N : ℕ ↦ r (N + 2)) atTop atTop := by
    have hp : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ (N + 2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (Filter.tendsto_add_atTop_nat 2)
    exact Tendsto.atTop_mul_const (zero_lt_one.trans_le hr₀) hp
  obtain ⟨N₀, hN₀⟩ :=
    ((h_tendsto.eventually (eventually_ge_atTop R)).and (eventually_ge_atTop 1)).exists
  refine ⟨N₀, hN₀.2, ?_⟩
  have hR_le : R ≤ r (N₀ + 2) := hN₀.1
  have hint_mono : ∫ s in r 0..R, (h s)⁻¹ ≤ ∫ s in r 0..r (N₀ + 2), (h s)⁻¹ := by
    have hsub_nonneg : 0 ≤ ∫ s in R..r (N₀ + 2), (h s)⁻¹ :=
      intervalIntegral.integral_nonneg hR_le fun s hs ↦
        inv_nonneg.2 (hh.pos ((hr_one 0).trans (hR_gt.le.trans hs.1))).le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (antitoneOn_inv_intervalIntegrable hh (hr_one 0) hR_gt.le)
      (antitoneOn_inv_intervalIntegrable hh ((hr_one 0).trans hR_gt.le) hR_le)]
    linarith
  have hrange_split : ∑ k ∈ Finset.range (N₀ + 2), a k =
      a 0 + a 1 + ∑ k ∈ Finset.Icc 1 N₀, a (k + 1) := by
    have h0 := Finset.sum_range_succ' a (N₀ + 1)
    have h1 := Finset.sum_range_succ' (fun k ↦ a (k + 1)) N₀
    have h2 : ∑ k ∈ Finset.range N₀, a (k + 1 + 1) = ∑ k ∈ Finset.Icc 1 N₀, a (k + 1) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    linarith
  let S : ℝ := ∑ k ∈ Finset.Icc 1 N₀, a (k + 1)
  have hS_ge : M₀ ≤ S := by
    have := hR_int.trans (hint_mono.trans (hint_sum N₀))
    rw [hrange_split] at this
    linarith
  have hS_pos : 0 < S := lt_of_lt_of_le (lt_of_lt_of_le (ha_pos 1) (le_max_left _ _)) hS_ge
  have hsum_ak_le : ∑ k ∈ Finset.Icc 1 N₀, a k ≤ a 1 + S := by
    have hsub : Finset.Icc 1 N₀ ⊆ insert 1 ((Finset.Icc 1 N₀).image (· + 1)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rcases eq_or_lt_of_le hk.1 with rfl | hgt
      · exact Finset.mem_insert_self 1 _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    have hle1 : ∑ k ∈ Finset.Icc 1 N₀, a k ≤
        ∑ k ∈ insert 1 ((Finset.Icc 1 N₀).image (· + 1)), a k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (ha_pos k).le
    have hnotmem : (1 : ℕ) ∉ (Finset.Icc 1 N₀).image (· + 1) := by simp
    rw [Finset.sum_insert hnotmem, Finset.sum_image (fun x _ y _ hxy ↦ by omega)] at hle1
    exact hle1
  have hcs : S ^ 2 ≤ (∑ k ∈ Finset.Icc 1 N₀, a k) * ∑ k ∈ Finset.Icc 1 N₀, a (k + 1) ^ 2 / a k := by
    have hsq : S = ∑ k ∈ Finset.Icc 1 N₀, Real.sqrt (a k) * (a (k + 1) / Real.sqrt (a k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq_ne : Real.sqrt (a k) ≠ 0 := (Real.sqrt_pos.2 (ha_pos k)).ne'
      field_simp
    rw [hsq]
    have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N₀)
      (fun k ↦ Real.sqrt (a k)) (fun k ↦ a (k + 1) / Real.sqrt (a k))
    refine hcs'.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (ha_pos k).le
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (ha_pos k).le]
  have hquad_ge : S ^ 2 / (a 1 + S) ≤ ∑ k ∈ Finset.Icc 1 N₀, a (k + 1) ^ 2 / a k := by
    have hden_pos : 0 < a 1 + S := add_pos (ha_pos 1) hS_pos
    rw [div_le_iff₀ hden_pos]
    calc S ^ 2 ≤ (∑ k ∈ Finset.Icc 1 N₀, a k) * ∑ k ∈ Finset.Icc 1 N₀, a (k + 1) ^ 2 / a k := hcs
      _ ≤ (a 1 + S) * ∑ k ∈ Finset.Icc 1 N₀, a (k + 1) ^ 2 / a k :=
        mul_le_mul_of_nonneg_right hsum_ak_le
          (Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (ha_pos k).le)
      _ = (∑ k ∈ Finset.Icc 1 N₀, a (k + 1) ^ 2 / a k) * (a 1 + S) := mul_comm _ _
  have hS_half : S / 2 ≤ S ^ 2 / (a 1 + S) := by
    have hden_pos : 0 < a 1 + S := add_pos (ha_pos 1) hS_pos
    rw [div_le_div_iff₀ zero_lt_two hden_pos]
    have ha1_le : a 1 ≤ S := (le_max_left _ _).trans hS_ge
    nlinarith
  have hfinal_sum : (1 / (4 * B)) * (S / 2) ≤ ∑ k ∈ Finset.Icc 1 N₀, Δt k := by
    calc (1 / (4 * B)) * (S / 2)
        ≤ (1 / (4 * B)) * ∑ k ∈ Finset.Icc 1 N₀, a (k + 1) ^ 2 / a k :=
          mul_le_mul_of_nonneg_left (hS_half.trans hquad_ge) (by positivity)
      _ = ∑ k ∈ Finset.Icc 1 N₀, (1 / (4 * B)) * (a (k + 1) ^ 2 / a k) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N₀, Δt k :=
        Finset.sum_le_sum fun k hk ↦ hΔt_ge k (Finset.mem_Icc.mp hk).1
  have hT₀_lt : T₀ < (1 / (4 * B)) * (S / 2) := by
    have h8B : 8 * B * (max T₀ 1 + 1) ≤ S := (le_max_right _ _).trans hS_ge
    have hTmax : T₀ < max T₀ 1 + 1 := by linarith [le_max_left T₀ 1]
    have hB' : B ≠ 0 := hB_pos.ne'
    have hmul_eq : (1 / (4 * B)) * (8 * B * (max T₀ 1 + 1) / 2) = max T₀ 1 + 1 := by
      field_simp; ring
    have hle_S : max T₀ 1 + 1 ≤ (1 / (4 * B)) * (S / 2) := by
      rw [← hmul_eq]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8B zero_le_two) (by positivity)
    exact hTmax.trans_le hle_S
  exact hT₀_lt.trans_le hfinal_sum

end TacklindFunctions

/-! ### Part 2: Log-Radial Generalized Tikhonov–Täcklind Growth -/

section LogRadialGrowth

/-- Regularized logarithmic radial coordinate `ρ(x) = log √(‖x‖² + e²)` on
`EuclideanSpace ℝ (Fin m)`. Everywhere satisfies `1 ≤ ρ(x)` and `log ‖x‖ ≤ ρ(x)` for `‖x‖ > 0`. -/
@[expose]
def logRadialCoord {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.log (Real.sqrt (‖x‖ ^ 2 + Real.exp 2))

theorem logRadialCoord_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    logRadialCoord x = Real.log (Real.sqrt (‖x‖ ^ 2 + Real.exp 2)) :=
  rfl

/-- Lower bound `1 ≤ logRadialCoord x` for every `x : EuclideanSpace ℝ (Fin m)`. -/
theorem one_le_logRadialCoord {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    1 ≤ logRadialCoord x := by
  have h1 : Real.exp 2 ≤ ‖x‖ ^ 2 + Real.exp 2 := le_add_of_nonneg_left (sq_nonneg _)
  have h2 : Real.exp 1 ≤ Real.sqrt (‖x‖ ^ 2 + Real.exp 2) := by
    rw [← Real.sqrt_sq (Real.exp_pos 1).le, ← Real.exp_nat_mul]
    simpa [Nat.cast_ofNat, mul_one] using Real.sqrt_le_sqrt h1
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.sqrt (‖x‖ ^ 2 + Real.exp 2)) :=
      Real.log_le_log (Real.exp_pos 1) h2

/-- Comparison `Real.log ‖x‖ ≤ logRadialCoord x` whenever `0 < ‖x‖`. -/
theorem log_norm_le_logRadialCoord {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : 0 < ‖x‖) :
    Real.log ‖x‖ ≤ logRadialCoord x := by
  have h1 : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + Real.exp 2) := by
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq hx.le).symm
      _ ≤ Real.sqrt (‖x‖ ^ 2 + Real.exp 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.exp_pos 2).le)
  exact Real.log_le_log hx h1

/-- Generalized Tikhonov–Täcklind growth class with logarithmic weight `G(|x|) ~ log ‖x‖`:
`|u τ x| ≤ C * exp(ρ(x) * h(ρ(x)))` uniformly for `τ ∈ [0, T]` and `x : EuclideanSpace ℝ (Fin m)`,
where `ρ(x) = logRadialCoord x`. -/
@[expose]
def HasLogRadialTacklindGrowth {m : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (T : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ x : EuclideanSpace ℝ (Fin m),
    |u τ x| ≤ C * Real.exp (logRadialCoord x * h (logRadialCoord x))

theorem hasLogRadialTacklindGrowth_def {m : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (T : ℝ) (h : ℝ → ℝ) :
    HasLogRadialTacklindGrowth u T h =
      (∃ C > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ x : EuclideanSpace ℝ (Fin m),
        |u τ x| ≤ C * Real.exp (logRadialCoord x * h (logRadialCoord x))) :=
  rfl

@[grind =]
theorem hasLogRadialTacklindGrowth_iff {m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {T : ℝ} {h : ℝ → ℝ} :
    HasLogRadialTacklindGrowth u T h ↔
      ∃ C > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ x : EuclideanSpace ℝ (Fin m),
        |u τ x| ≤ C * Real.exp (logRadialCoord x * h (logRadialCoord x)) :=
  Iff.rfl

@[simp]
theorem hasLogRadialTacklindGrowth_zero {m : ℕ} (T : ℝ) (h : ℝ → ℝ) :
    HasLogRadialTacklindGrowth (fun _ (_ : EuclideanSpace ℝ (Fin m)) ↦ (0 : ℝ)) T h :=
  ⟨1, zero_lt_one, fun _ _ _ ↦ by simp only [abs_zero, one_mul]; exact (Real.exp_pos _).le⟩

theorem HasLogRadialTacklindGrowth.neg {m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (hu : HasLogRadialTacklindGrowth u T h) :
    HasLogRadialTacklindGrowth (-u) T h := by
  obtain ⟨C, hC, hbound⟩ := hu
  exact ⟨C, hC, fun τ hτ x ↦ by simpa [Pi.neg_apply] using hbound hτ x⟩

theorem HasLogRadialTacklindGrowth.add {m : ℕ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (hu₁ : HasLogRadialTacklindGrowth u₁ T h) (hu₂ : HasLogRadialTacklindGrowth u₂ T h) :
    HasLogRadialTacklindGrowth (u₁ + u₂) T h := by
  obtain ⟨C₁, hC₁, hb₁⟩ := hu₁
  obtain ⟨C₂, hC₂, hb₂⟩ := hu₂
  refine ⟨C₁ + C₂, by positivity, fun τ hτ x ↦ ?_⟩
  simp only [Pi.add_apply]
  linarith [abs_add_le (u₁ τ x) (u₂ τ x), hb₁ hτ x, hb₂ hτ x]

theorem HasLogRadialTacklindGrowth.sub {m : ℕ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (hu₁ : HasLogRadialTacklindGrowth u₁ T h) (hu₂ : HasLogRadialTacklindGrowth u₂ T h) :
    HasLogRadialTacklindGrowth (u₁ - u₂) T h := by
  rw [sub_eq_add_neg]
  exact hu₁.add hu₂.neg

theorem HasLogRadialTacklindGrowth.smul {m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (c : ℝ) (hu : HasLogRadialTacklindGrowth u T h) :
    HasLogRadialTacklindGrowth (c • u) T h := by
  obtain ⟨C, hC, hb⟩ := hu
  refine ⟨(|c| + 1) * C, by positivity, fun τ hτ x ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  calc |c| * |u τ x| ≤ (|c| + 1) * (C * Real.exp (logRadialCoord x * h (logRadialCoord x))) :=
        mul_le_mul (by linarith) (hb hτ x) (abs_nonneg _) (by positivity)
    _ = ((|c| + 1) * C) * Real.exp (logRadialCoord x * h (logRadialCoord x)) := by ring

/-- Asymptotic growth `|u τ x| ≤ C₀ * exp(log ‖x‖ * h(log ‖x‖))` outside a ball `‖x‖ ≥ R₀ ≥ e`,
combined with a uniform bound `M` on `‖x‖ ≤ R₀`, implies `HasLogRadialTacklindGrowth u T h`. -/
theorem HasLogRadialTacklindGrowth.of_asymptotic {m : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (hh : IsTacklindFunction h)
    {C₀ R₀ M : ℝ} (hC₀ : 0 < C₀) (hR₀ : Real.exp 1 ≤ R₀)
    (hbdd : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ R₀ → |u τ x| ≤ M)
    (hasymp : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ x : EuclideanSpace ℝ (Fin m), R₀ ≤ ‖x‖ →
      |u τ x| ≤ C₀ * Real.exp (Real.log ‖x‖ * h (Real.log ‖x‖))) :
    HasLogRadialTacklindGrowth u T h := by
  refine ⟨max C₀ (max M 1), lt_max_of_lt_left hC₀, fun τ hτ x ↦ ?_⟩
  have hρ1 : 1 ≤ logRadialCoord x := one_le_logRadialCoord x
  by_cases hx : R₀ ≤ ‖x‖
  · have hx_pos : 0 < ‖x‖ := (Real.exp_pos 1).trans_le (hR₀.trans hx)
    have hlog1 : 1 ≤ Real.log ‖x‖ := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (hR₀.trans hx)
    have hlog_le : Real.log ‖x‖ ≤ logRadialCoord x := log_norm_le_logRadialCoord hx_pos
    have hh_le : h (Real.log ‖x‖) ≤ h (logRadialCoord x) :=
      hh.monotoneOn hlog1 hρ1 hlog_le
    have hprod : Real.log ‖x‖ * h (Real.log ‖x‖) ≤
        logRadialCoord x * h (logRadialCoord x) :=
      mul_le_mul hlog_le hh_le (hh.pos hlog1).le (zero_le_one.trans hρ1)
    calc |u τ x| ≤ C₀ * Real.exp (Real.log ‖x‖ * h (Real.log ‖x‖)) := hasymp hτ x hx
      _ ≤ max C₀ (max M 1) * Real.exp (logRadialCoord x * h (logRadialCoord x)) :=
        mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 hprod) (Real.exp_pos _).le (by positivity)
  · push Not at hx
    have hprod_nonneg : 0 ≤ logRadialCoord x * h (logRadialCoord x) :=
      mul_nonneg (zero_le_one.trans hρ1) (hh.pos hρ1).le
    have hexp_ge : 1 ≤ Real.exp (logRadialCoord x * h (logRadialCoord x)) :=
      Real.one_le_exp hprod_nonneg
    calc |u τ x| ≤ M := hbdd hτ x hx.le
      _ ≤ max C₀ (max M 1) * 1 := by
        have : M ≤ max C₀ (max M 1) := (le_max_left M 1).trans (le_max_right _ _)
        linarith
      _ ≤ max C₀ (max M 1) * Real.exp (logRadialCoord x * h (logRadialCoord x)) :=
        mul_le_mul_of_nonneg_left hexp_ge (by positivity)

end LogRadialGrowth

end PaperLib.DegenerateParabolic
