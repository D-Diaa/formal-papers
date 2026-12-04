module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Hardy's Ramanujan Master Theorem

This module formalizes Hardy's Ramanujan Master Theorem expressing the Mellin transform and
Mellin--Barnes contour integral of a function in terms of the analytic continuation of its
alternating exponential Taylor coefficients, under standard Lean axioms.

## Main declarations

- `Complex.IsHardyRamanujanGrowth`: Hardy's right half-plane holomorphicity and exponential
  growth bound `‖φ z‖ ≤ C * exp (P * z.re + A * |z.im|)` with `0 ≤ A < π / 2` on `{z | -δ < z.re}`.
- `Complex.ramanujanMasterSeries`: the alternating exponential series
  `∑' n : ℕ, (-1 : ℂ) ^ n * φ n / (n.factorial : ℂ) * (x : ℂ) ^ n`.
- `Complex.summable_ramanujanMasterSeries`: global summability of `ramanujanMasterSeries φ x`
  for all `x : ℝ`.
- `Complex.ramanujanMasterMellinBarnes`: the Mellin--Barnes inverse Mellin integral
  `mellinInv σ (fun s ↦ Complex.Gamma s * φ (-s)) x`.
- `Complex.ramanujanMasterMellinBarnes_eq_series`: evaluation of `ramanujanMasterMellinBarnes`
  as `ramanujanMasterSeries φ x` for `0 < σ < δ` and `0 < x` by rectangle residue calculus.
- `Complex.mellin_ramanujanMasterMellinBarnes`: Mellin transform identity
  `mellin (ramanujanMasterMellinBarnes φ σ) s = Complex.Gamma s * φ (-s)` on `0 < s.re < δ`.
- `Complex.mellin_eq_Gamma_mul_of_analyticOnNhd`: uniqueness extension giving
  `mellin f s = Complex.Gamma s * φ (-s)` for any real-analytic function `f` on `(0, ∞)` matching
  `ramanujanMasterSeries φ` on a right neighborhood `(0, r)` of `0`.
- `Complex.mellinConvergent_of_analyticOnNhd`: Mellin convergence in the same real-analytic
  uniqueness form.
- `Real.mellin_ramanujanMaster_real`: real-part Mellin evaluation for
  `Complex.ramanujanMasterMellinBarnes`.

## Source correspondence

- G. H. Hardy, *Ramanujan: Twelve Lectures on Subjects Suggested by His Life and Work*, AMS, 1999,
  Chapter XI (Theorem 11.1).
- T. Amdeberhan, O. Espinosa, I. Gonzalez, M. Harrison, V. H. Moll, and A. Straub,
  *Ramanujan's master theorem*, Ramanujan J. 29 (2012), 103--120.
-/

open Complex Real MeasureTheory Set Filter Topology

namespace Complex

public section

/-! ### 1. Growth hypothesis, alternating series, and Mellin--Barnes integral -/

/-- Hardy's right half-plane holomorphicity and exponential growth condition: `0 < δ`,
`0 ≤ A < π / 2`, `φ` is complex-differentiable on `{z : ℂ | -δ < z.re}`, and there exists
`C ≥ 0` such that `‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|)` whenever `-δ < z.re`. -/
def IsHardyRamanujanGrowth (φ : ℂ → ℂ) (δ P A : ℝ) : Prop :=
  0 < δ ∧ 0 ≤ A ∧ A < Real.pi / 2 ∧
    DifferentiableOn ℂ φ {z : ℂ | -δ < z.re} ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -δ < z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|)

/-- Defining equivalence for `Complex.IsHardyRamanujanGrowth`. -/
theorem isHardyRamanujanGrowth_def (φ : ℂ → ℂ) (δ P A : ℝ) :
    IsHardyRamanujanGrowth φ δ P A ↔
      0 < δ ∧ 0 ≤ A ∧ A < Real.pi / 2 ∧
        DifferentiableOn ℂ φ {z : ℂ | -δ < z.re} ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -δ < z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|) :=
  Iff.rfl

/-- Characterization equivalence for `Complex.IsHardyRamanujanGrowth`. -/
theorem isHardyRamanujanGrowth_iff (φ : ℂ → ℂ) (δ P A : ℝ) :
    IsHardyRamanujanGrowth φ δ P A ↔
      0 < δ ∧ 0 ≤ A ∧ A < Real.pi / 2 ∧
        DifferentiableOn ℂ φ {z : ℂ | -δ < z.re} ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -δ < z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|) :=
  Iff.rfl

/-- Positivity of the strip width `δ` in `Complex.IsHardyRamanujanGrowth`. -/
theorem IsHardyRamanujanGrowth.pos_delta {φ : ℂ → ℂ} {δ P A : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) : 0 < δ :=
  hφ.1

/-- Nonnegativity of the vertical growth rate `A` in `Complex.IsHardyRamanujanGrowth`. -/
theorem IsHardyRamanujanGrowth.nonneg_A {φ : ℂ → ℂ} {δ P A : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) : 0 ≤ A :=
  hφ.2.1

/-- Strict upper bound `A < π / 2` in `Complex.IsHardyRamanujanGrowth`. -/
theorem IsHardyRamanujanGrowth.lt_half_pi {φ : ℂ → ℂ} {δ P A : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) : A < Real.pi / 2 :=
  hφ.2.2.1

/-- Right half-plane holomorphicity of `φ` in `Complex.IsHardyRamanujanGrowth`. -/
theorem IsHardyRamanujanGrowth.differentiableOn {φ : ℂ → ℂ} {δ P A : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) : DifferentiableOn ℂ φ {z : ℂ | -δ < z.re} :=
  hφ.2.2.2.1

/-- Exponential growth bound on `{z : ℂ | -δ < z.re}` in `Complex.IsHardyRamanujanGrowth`. -/
theorem IsHardyRamanujanGrowth.exists_bound {φ : ℂ → ℂ} {δ P A : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -δ < z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|) :=
  hφ.2.2.2.2

/-- The alternating exponential Taylor series `∑' n : ℕ, (-1)^n * φ(n) / n! * x^n`. -/
noncomputable def ramanujanMasterSeries (φ : ℂ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * φ n / (n.factorial : ℂ) * (x : ℂ) ^ n

/-- Unapplied defining equation for `Complex.ramanujanMasterSeries`. -/
theorem ramanujanMasterSeries_def (φ : ℂ → ℂ) :
    ramanujanMasterSeries φ =
      fun x : ℝ ↦ ∑' n : ℕ, (-1 : ℂ) ^ n * φ n / (n.factorial : ℂ) * (x : ℂ) ^ n := by
  rfl

/-- Pointwise evaluation of `Complex.ramanujanMasterSeries`. -/
@[simp]
theorem ramanujanMasterSeries_apply (φ : ℂ → ℂ) (x : ℝ) :
    ramanujanMasterSeries φ x =
      ∑' n : ℕ, (-1 : ℂ) ^ n * φ n / (n.factorial : ℂ) * (x : ℂ) ^ n := by
  rfl

/-- Under `Complex.IsHardyRamanujanGrowth`, the alternating series defining
`Complex.ramanujanMasterSeries` is summable for every real `x`. -/
theorem summable_ramanujanMasterSeries {φ : ℂ → ℂ} {δ P A : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (x : ℝ) :
    Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * φ n / (n.factorial : ℂ) * (x : ℂ) ^ n) := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_bound
  have hsum : Summable (fun n : ℕ ↦ C * ((Real.exp P * |x|) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (Real.exp P * |x|)).mul_left C
  refine Summable.of_norm_bounded hsum fun n ↦ ?_
  have hn_re : -δ < ((n : ℂ)).re := by
    simp only [natCast_re]
    linarith [hφ.pos_delta, Nat.cast_nonneg (α := ℝ) n]
  have hφn : ‖φ n‖ ≤ C * (Real.exp P) ^ n := by
    have hb := hC n hn_re
    simp only [natCast_re, natCast_im, abs_zero, mul_zero, add_zero] at hb
    rwa [Real.exp_mul, Real.rpow_natCast] at hb
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  rw [div_mul_eq_mul_div, mul_pow]
  have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
  calc ‖φ n‖ * |x| ^ n / (n.factorial : ℝ)
      ≤ (C * (Real.exp P) ^ n) * |x| ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hφn (pow_nonneg (abs_nonneg x) n)) hfac
    _ = C * ((Real.exp P) ^ n * |x| ^ n / (n.factorial : ℝ)) := by ring

/-- The Mellin--Barnes contour integral `mellinInv σ (fun s ↦ Complex.Gamma s * φ (-s)) x`. -/
noncomputable def ramanujanMasterMellinBarnes (φ : ℂ → ℂ) (σ : ℝ) (x : ℝ) : ℂ :=
  mellinInv σ (fun s ↦ Complex.Gamma s * φ (-s)) x

/-- Unapplied defining equation for `Complex.ramanujanMasterMellinBarnes`. -/
theorem ramanujanMasterMellinBarnes_def (φ : ℂ → ℂ) (σ : ℝ) :
    ramanujanMasterMellinBarnes φ σ = mellinInv σ (fun s ↦ Complex.Gamma s * φ (-s)) := by
  rfl

/-- Pointwise evaluation of `Complex.ramanujanMasterMellinBarnes`. -/
@[simp]
theorem ramanujanMasterMellinBarnes_apply (φ : ℂ → ℂ) (σ : ℝ) (x : ℝ) :
    ramanujanMasterMellinBarnes φ σ x = mellinInv σ (fun s ↦ Complex.Gamma s * φ (-s)) x := by
  rfl

/-! ### 2. Stirling strip decay and vertical integrability -/

private lemma gamma_strip_exp_decay {σ₁ σ₂ ε : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ,
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K * Real.exp (-(Real.pi / 2 - ε) * |t|) := by
  have hσ₂ : 0 < σ₂ := lt_of_lt_of_le hσ₁ hσ₁₂
  set T₁ : ℝ := max 1 σ₂
  have hT₁_one : 1 ≤ T₁ := le_max_left 1 σ₂
  have hT₁_σ₂ : σ₂ ≤ T₁ := le_max_right 1 σ₂
  set c : ℝ := ε / (2 * σ₂)
  have hc_pos : 0 < c := by positivity
  set C_exp : ℝ :=
    -σ₂ * Real.log c + (Real.pi / 2) * σ₂ + Real.log (2 * Real.pi) / 2 + 2
  have h_large : ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₁ ≤ |t| →
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        Real.exp C_exp * Real.exp (-(Real.pi / 2 - ε) * |t|) := by
    intro σ hσ t ht
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hs_re_pos : 0 < s.re := hs_re ▸ lt_of_lt_of_le hσ₁ hσ.1
    have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_re_pos
    have ht_one : 1 ≤ |t| := hT₁_one.trans ht
    have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht_one
    have hs_norm_ge : |t| ≤ ‖s‖ := hs_im ▸ Complex.abs_im_le_norm s
    have hs_norm_one : 1 ≤ ‖s‖ := ht_one.trans hs_norm_ge
    have hs_norm_le : ‖s‖ ≤ 2 * |t| := by
      have h1 : ‖(σ : ℂ)‖ ≤ |t| := by
        rw [Complex.norm_real, Real.norm_of_nonneg (lt_of_lt_of_le hσ₁ hσ.1).le]
        exact hσ.2.trans (hT₁_σ₂.trans ht)
      have h2 : ‖(t : ℂ) * I‖ = |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      calc ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ ≤ |t| + |t| := add_le_add h1 h2.le
        _ = 2 * |t| := by ring
    have hs_arg_le : |s.arg| ≤ Real.pi - Real.pi / 2 := by
      have harg := Complex.abs_arg_le_pi_div_two_iff.mpr hs_re_pos.le
      linarith [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    have hst : |Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
        Real.log (2 * Real.pi) / 2)| ≤
        2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * ‖s‖) :=
      TauCeti.abs_log_norm_Gamma_sub_stirling_le (half_pos Real.pi_pos)
        (half_lt_self Real.pi_pos) hs_arg_le hs_ne
    have hlog_s : (s.re - 1 / 2) * Real.log ‖s‖ ≤ σ₂ * Real.log (2 * |t|) := by
      have hlog_nonneg : 0 ≤ Real.log ‖s‖ := Real.log_nonneg hs_norm_one
      have hlog_le : Real.log ‖s‖ ≤ Real.log (2 * |t|) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one hs_norm_one) hs_norm_le
      calc (s.re - 1 / 2) * Real.log ‖s‖
          ≤ σ₂ * Real.log ‖s‖ := mul_le_mul_of_nonneg_right (by linarith [hσ.2]) hlog_nonneg
        _ ≤ σ₂ * Real.log (2 * |t|) := mul_le_mul_of_nonneg_left hlog_le hσ₂.le
    have h_im_arg : s.im * s.arg = |t| * |s.arg| := by
      rcases le_total 0 t with ht0 | ht0
      · have ha0 : 0 ≤ s.arg := Complex.arg_nonneg_iff.mpr (hs_im ▸ ht0)
        rw [hs_im, abs_of_nonneg ht0, abs_of_nonneg ha0]
      · have ha0 : s.arg ≤ 0 := by
          rcases eq_or_lt_of_le ht0 with rfl | htlt
          · simp [s, Complex.arg_ofReal_of_nonneg (lt_of_lt_of_le hσ₁ hσ.1).le]
          · exact (Complex.arg_neg_iff.mpr (hs_im ▸ htlt)).le
        rw [hs_im, abs_of_nonpos ht0, abs_of_nonpos ha0, neg_mul_neg]
    have h_arg_low : (Real.pi / 2) * |t| - (Real.pi / 2) * σ₂ ≤ s.im * s.arg := by
      set α : ℝ := Real.pi / 2 - |s.arg|
      have hs_arg_le' : |s.arg| ≤ Real.pi / 2 :=
        Complex.abs_arg_le_pi_div_two_iff.mpr hs_re_pos.le
      have hα0 : 0 ≤ α := by dsimp only [α]; linarith
      have hα_pi : α ≤ Real.pi / 2 := by dsimp only [α]; linarith [abs_nonneg s.arg]
      have hsin1 : (2 / Real.pi) * α ≤ Real.sin α := Real.mul_le_sin hα0 hα_pi
      have hsin2 : Real.sin α = Real.cos s.arg := by
        simp only [α, Real.sin_pi_div_two_sub, Real.cos_abs]
      have hcos : Real.cos s.arg = s.re / ‖s‖ := by
        simp [Complex.cos_arg, hs_ne]
      have hdiv : s.re / ‖s‖ ≤ σ₂ / |t| := by
        rw [hs_re]
        exact div_le_div₀ hσ₂.le hσ.2 ht_pos hs_norm_ge
      have hmul : (2 / Real.pi) * α ≤ σ₂ / |t| := by linarith
      have hmul' := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (Real.pi / 2) * |t|)
      have hleft : (Real.pi / 2) * |t| * ((2 / Real.pi) * α) = α * |t| := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
      have hright : (Real.pi / 2) * |t| * (σ₂ / |t|) = (Real.pi / 2) * σ₂ := by
        field_simp [ht_pos.ne']
      rw [hleft, hright] at hmul'
      rw [h_im_arg]
      dsimp only [α] at hmul'
      linarith
    have herr : 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * ‖s‖) ≤ 2 := by
      rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul]
      exact div_le_self zero_le_two hs_norm_one
    have hlog_elim : σ₂ * Real.log (2 * |t|) ≤ ε * |t| - σ₂ * Real.log c := by
      have h1 : Real.log (c * (2 * |t|)) ≤ c * (2 * |t|) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [Real.log_mul hc_pos.ne' (by positivity)] at h1
      have h2 : Real.log (2 * |t|) ≤ c * (2 * |t|) - Real.log c := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hσ₂.le
      have hc_eq : σ₂ * (c * (2 * |t|)) = ε * |t| := by
        dsimp only [c]
        field_simp [hσ₂.ne']
      linarith
    have hlog_tot : Real.log ‖Complex.Gamma s‖ ≤ C_exp - (Real.pi / 2 - ε) * |t| := by
      have hup := (abs_le.mp hst).2
      dsimp only [C_exp]
      linarith
    have hΓ_pos : 0 < ‖Complex.Gamma s‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs_re_pos)
    calc ‖Complex.Gamma s‖ = Real.exp (Real.log ‖Complex.Gamma s‖) := (Real.exp_log hΓ_pos).symm
      _ ≤ Real.exp (C_exp - (Real.pi / 2 - ε) * |t|) := Real.exp_le_exp.mpr hlog_tot
      _ = Real.exp C_exp * Real.exp (-(Real.pi / 2 - ε) * |t|) := by
          rw [← Real.exp_add]; congr 1; ring
  have hcomp : IsCompact (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-T₁) T₁) :=
    isCompact_Icc.prod isCompact_Icc
  have hne_comp : (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-T₁) T₁).Nonempty :=
    ⟨(σ₁, 0), ⟨le_rfl, hσ₁₂⟩, ⟨by linarith, by linarith⟩⟩
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        ‖Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ * Real.exp ((Real.pi / 2 - ε) * |p.2|))
      (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-T₁) T₁) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine Continuous.comp_continuousOn continuous_norm ?_
    intro p hp
    have hre : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * I).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      exact lt_of_lt_of_le hσ₁ hp.1.1
    have hdiff : DifferentiableAt ℂ Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * I) :=
      Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have := congrArg Complex.re hm
        simp only [neg_re, natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have harg_cont :
        ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * I) p := by
      fun_prop
    exact (ContinuousAt.comp (g := Complex.Gamma)
      (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * I)
      hdiff.continuousAt harg_cont).continuousWithinAt
  obtain ⟨⟨σ₀, t₀⟩, hp₀, hmax⟩ := hcomp.exists_isMaxOn hne_comp hcont
  set K₁ : ℝ :=
    ‖Complex.Gamma ((σ₀ : ℂ) + (t₀ : ℂ) * I)‖ * Real.exp ((Real.pi / 2 - ε) * |t₀|)
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨max K₁ (Real.exp C_exp), le_max_of_le_left hK₁0, fun σ hσ t ↦ ?_⟩
  by_cases ht : T₁ ≤ |t|
  · exact (h_large σ hσ t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · push Not at ht
    have hp_mem : (σ, t) ∈ Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-T₁) T₁ :=
      ⟨hσ, abs_le.mp ht.le⟩
    have hbd := hmax hp_mem
    have he : Real.exp ((Real.pi / 2 - ε) * |t|) * Real.exp (-(Real.pi / 2 - ε) * |t|) = 1 := by
      rw [← Real.exp_add, show (Real.pi / 2 - ε) * |t| + -(Real.pi / 2 - ε) * |t| = 0 by ring,
        Real.exp_zero]
    calc ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖
        = ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * Real.exp ((Real.pi / 2 - ε) * |t|) *
            Real.exp (-(Real.pi / 2 - ε) * |t|) := by
          rw [mul_assoc, he, mul_one]
      _ ≤ K₁ * Real.exp (-(Real.pi / 2 - ε) * |t|) :=
          mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
      _ ≤ max K₁ (Real.exp C_exp) * Real.exp (-(Real.pi / 2 - ε) * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Under `Complex.IsHardyRamanujanGrowth φ δ P A`, the Mellin--Barnes integrand
`s ↦ Complex.Gamma s * φ (-s)` decays exponentially along vertical lines uniformly on every
closed strip `σ ∈ [σ₁, σ₂] ⊆ (0, δ)`. -/
theorem gamma_mul_neg_strip_exp_decay {φ : ℂ → ℂ} {δ P A σ₁ σ₂ : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) (hσ₂ : σ₂ < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ,
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * φ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
        M * Real.exp (-((Real.pi / 2 - A) / 2) * |t|) := by
  set ε : ℝ := (Real.pi / 2 - A) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hφ.lt_half_pi)
  obtain ⟨K, hK0, hK⟩ := gamma_strip_exp_decay hσ₁ hσ₁₂ hε
  obtain ⟨C, hC0, hC⟩ := hφ.exists_bound
  set M : ℝ := K * C * Real.exp (|P| * σ₂)
  refine ⟨M, by positivity, fun σ hσ t ↦ ?_⟩
  have hneg_re : -δ < (-((σ : ℂ) + (t : ℂ) * I)).re := by
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    linarith [hσ.2]
  have hφ_bd : ‖φ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ C * Real.exp (|P| * σ₂ + A * |t|) := by
    have hb := hC _ hneg_re
    have hre_eq : (-((σ : ℂ) + (t : ℂ) * I)).re = -σ := by simp
    have him_eq : |(-((σ : ℂ) + (t : ℂ) * I)).im| = |t| := by simp [abs_neg]
    rw [hre_eq, him_eq] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0)
    have hP : P * -σ ≤ |P| * σ₂ := by
      have hσ0 : 0 ≤ σ := (lt_of_lt_of_le hσ₁ hσ.1).le
      calc P * -σ = (-P) * σ := by ring
        _ ≤ |P| * σ := mul_le_mul_of_nonneg_right (neg_le_abs P) hσ0
        _ ≤ |P| * σ₂ := mul_le_mul_of_nonneg_left hσ.2 (abs_nonneg P)
    linarith
  rw [norm_mul]
  calc ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * ‖φ (-((σ : ℂ) + (t : ℂ) * I))‖
      ≤ (K * Real.exp (-(Real.pi / 2 - ε) * |t|)) *
          (C * Real.exp (|P| * σ₂ + A * |t|)) :=
        mul_le_mul (hK σ hσ t) hφ_bd (norm_nonneg _) (by positivity)
    _ = M * Real.exp (-ε * |t|) := by
        dsimp only [M, ε]
        rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (K * C), ← Real.exp_add]
        congr 2; ring

/-- Under `Complex.IsHardyRamanujanGrowth φ δ P A`, the Mellin--Barnes integrand
`s ↦ Complex.Gamma s * φ (-s)` is holomorphic on the open vertical strip `{s | 0 < s.re < δ}`. -/
theorem differentiableOn_gamma_mul_neg {φ : ℂ → ℂ} {δ P A : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) :
    DifferentiableOn ℂ (fun s ↦ Complex.Gamma s * φ (-s)) {s : ℂ | 0 < s.re ∧ s.re < δ} := by
  intro s hs
  have hΓ : DifferentiableAt ℂ Complex.Gamma s :=
    Complex.differentiableAt_Gamma s fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at this
      linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]
  have hφ_at : DifferentiableAt ℂ φ (-s) := by
    have hopen : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    refine hφ.differentiableOn.differentiableAt (hopen.mem_nhds ?_)
    simp only [Set.mem_ofPred_eq, neg_re]
    linarith [hs.2]
  exact (hΓ.mul (hφ_at.comp s differentiable_neg.differentiableAt)).differentiableWithinAt

/-- Under `Complex.IsHardyRamanujanGrowth φ δ P A`, the Mellin--Barnes integrand
`s ↦ Complex.Gamma s * φ (-s)` is vertically integrable on every line `Re(s) = σ` with
`0 < σ < δ`. -/
theorem verticalIntegrable_gamma_mul_neg {φ : ℂ → ℂ} {δ P A σ : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hσ0 : 0 < σ) (hσδ : σ < δ) :
    VerticalIntegrable (fun s ↦ Complex.Gamma s * φ (-s)) σ := by
  obtain ⟨M, _, hM⟩ := gamma_mul_neg_strip_exp_decay hφ hσ0 le_rfl hσδ
  have hθ : 0 < (Real.pi / 2 - A) / 2 := half_pos (sub_pos.mpr hφ.lt_half_pi)
  have hcont : Continuous (fun t : ℝ ↦
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * φ (-((σ : ℂ) + (t : ℂ) * I))) := by
    have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < δ} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hmem : (σ : ℂ) + (t : ℂ) * I ∈ {s : ℂ | 0 < s.re ∧ s.re < δ} := by
      simp [hσ0, hσδ]
    have hdiff := (differentiableOn_gamma_mul_neg hφ).differentiableAt (hopen.mem_nhds hmem)
    exact ContinuousAt.comp (g := fun s : ℂ ↦ Complex.Gamma s * φ (-s))
      (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) hdiff.continuousAt (by fun_prop)
  refine Integrable.mono'
    ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs hθ).const_mul M)
    hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ hM σ ⟨le_rfl, le_rfl⟩ t)

/-! ### 3. Residue evaluation and Mellin inversion -/

private noncomputable def rmtKernel (φ : ℂ → ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  -((Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z))) *
    φ z * (x : ℂ) ^ z

private lemma sin_pi_mul_ne_zero_of_re_gt_neg_one {z : ℂ}
    (hz1 : -1 < z.re) (hzn : ∀ n : ℕ, z ≠ (n : ℂ)) :
    Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
  intro h0
  have hsplit :
      (Real.pi : ℂ) * z = ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 = 0 := by simp [h0]
  rw [hsplit, ExplicitPrimeAbundancy.sq_norm_sin_add_mul_I] at hsq
  have hsin0 : Real.sin (Real.pi * z.re) = 0 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * z.re)), sq_nonneg (Real.sinh (Real.pi * z.im))]
  have hsinh0 : Real.sinh (Real.pi * z.im) = 0 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * z.re)), sq_nonneg (Real.sinh (Real.pi * z.im))]
  have him0 : z.im = 0 :=
    (mul_eq_zero.mp (Real.sinh_eq_zero.mp hsinh0)).resolve_left Real.pi_pos.ne'
  rw [Real.sin_eq_zero_iff] at hsin0
  obtain ⟨k, hk⟩ := hsin0
  have hre : z.re = (k : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at hk
    linarith
  have hk0 : (0 : ℤ) ≤ k := by
    have : (-1 : ℝ) < (k : ℝ) := hre ▸ hz1
    exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
  have hzn' : z = (k.toNat : ℂ) := by
    apply Complex.ext
    · simp only [natCast_re, hre]
      exact_mod_cast (Int.toNat_of_nonneg hk0).symm
    · simp [him0]
  exact hzn k.toNat hzn'

private lemma rmtKernel_left_line (φ : ℂ → ℂ) (x σ₀ t : ℝ)
    (hσ₀0 : 0 < σ₀) (hσ₀1 : σ₀ < 1) :
    rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I) =
      (x : ℂ) ^ ((-σ₀ : ℂ) + (t : ℂ) * I) * Complex.Gamma ((σ₀ : ℂ) - (t : ℂ) * I) *
        φ ((-σ₀ : ℂ) + (t : ℂ) * I) := by
  set z : ℂ := (-σ₀ : ℂ) + (t : ℂ) * I
  have hz_re : z.re = -σ₀ := by simp [z]
  have h1z_re : 0 < (1 + z).re := by simp [z]; linarith
  have hΓ_ne : Complex.Gamma (1 + z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1z_re
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
    refine sin_pi_mul_ne_zero_of_re_gt_neg_one (by linarith) fun n hn ↦ ?_
    have := congrArg Complex.re hn
    simp only [hz_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (-z)
  have h1sub : (1 : ℂ) - -z = 1 + z := by ring
  have hsin_neg : Complex.sin ((Real.pi : ℂ) * -z) = -Complex.sin ((Real.pi : ℂ) * z) := by
    rw [mul_neg, Complex.sin_neg]
  rw [h1sub, hsin_neg, div_neg] at hrefl
  have hΓ_neg : Complex.Gamma (-z) =
      -((Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z))) := by
    rw [← neg_div, eq_div_iff (mul_ne_zero hsin_ne hΓ_ne), ← mul_assoc,
      mul_comm _ (Complex.sin ((Real.pi : ℂ) * z)), mul_assoc, hrefl]
    field_simp [hsin_ne]
  have hnegz : -z = (σ₀ : ℂ) - (t : ℂ) * I := by simp [z]; ring
  dsimp only [rmtKernel]
  rw [← hΓ_neg, hnegz]
  ring

private lemma integral_rmtKernel_left_eq_mellinBarnes (φ : ℂ → ℂ) (x σ₀ : ℝ)
    (hσ₀0 : 0 < σ₀) (hσ₀1 : σ₀ < 1) :
    (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I) =
      ramanujanMasterMellinBarnes φ σ₀ x := by
  rw [ramanujanMasterMellinBarnes_apply, mellinInv, one_div]
  have hneg_int :
      (∫ t : ℝ, (x : ℂ) ^ (-((σ₀ : ℂ) + (t : ℂ) * I)) •
        (Complex.Gamma ((σ₀ : ℂ) + (t : ℂ) * I) * φ (-((σ₀ : ℂ) + (t : ℂ) * I)))) =
      ∫ t : ℝ, rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I) := by
    rw [← MeasureTheory.integral_neg_eq_self]
    congr 1; ext t
    have h1 : -((σ₀ : ℂ) + ((-t : ℝ) : ℂ) * I) = (-σ₀ : ℂ) + (t : ℂ) * I := by
      push_cast; ring
    have h2 : (σ₀ : ℂ) + ((-t : ℝ) : ℂ) * I = (σ₀ : ℂ) - (t : ℂ) * I := by
      push_cast; ring
    rw [smul_eq_mul, h1, h2, ← mul_assoc, rmtKernel_left_line φ x σ₀ t hσ₀0 hσ₀1]
  rw [hneg_int, Complex.real_smul, Complex.ofReal_inv]
  push_cast; rfl

private lemma rmtKernel_differentiableAt {φ : ℂ → ℂ} {δ P A x : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hx0 : 0 < x) {z : ℂ}
    (hzδ : -δ < z.re) (hz1 : -1 < z.re) (hzn : ∀ n : ℕ, z ≠ (n : ℂ)) :
    DifferentiableAt ℂ (rmtKernel φ x) z := by
  have h1z_re : 0 < (1 + z).re := by simp; linarith
  have hΓ_diff : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 + w)) z :=
    (Complex.differentiableAt_Gamma (1 + z) fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp z
      (differentiableAt_const (1 : ℂ) |>.add differentiableAt_id)
  have hsin_diff : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w)) z :=
    (Complex.differentiable_sin ((Real.pi : ℂ) * z)).comp z
      (differentiableAt_const (Real.pi : ℂ) |>.mul differentiableAt_id)
  have hden_ne : Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z) ≠ 0 :=
    mul_ne_zero (sin_pi_mul_ne_zero_of_re_gt_neg_one hz1 hzn)
      (Complex.Gamma_ne_zero_of_re_pos h1z_re)
  have hφ_diff : DifferentiableAt ℂ φ z := by
    have hopen : IsOpen {w : ℂ | -δ < w.re} := isOpen_lt continuous_const Complex.continuous_re
    exact hφ.differentiableOn.differentiableAt (hopen.mem_nhds hzδ)
  have hpow_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ w) z := by
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have heq : (fun w : ℂ ↦ (x : ℂ) ^ w) = fun w : ℂ ↦ Complex.exp (Complex.log (x : ℂ) * w) := by
      ext w; rw [Complex.cpow_def_of_ne_zero hx_ne]
    rw [heq]
    exact ((differentiableAt_const (Complex.log (x : ℂ)) |>.mul differentiableAt_id).cexp)
  exact (((differentiableAt_const (Real.pi : ℂ)).div (hsin_diff.mul hΓ_diff) hden_ne).neg.mul
    hφ_diff).mul hpow_diff

private lemma rmtKernel_simple_pole {φ : ℂ → ℂ} {δ P A x : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hx0 : 0 < x) (n : ℕ) :
    ∃ L : ℂ, Tendsto
      (fun z ↦ rmtKernel φ x z -
        ((-1 : ℂ) ^ (n + 1) / (n.factorial : ℂ) * φ n * (x : ℂ) ^ n) * (z - (n : ℂ))⁻¹)
      (𝓝[≠] (n : ℂ)) (𝓝 L) := by
  set p : ℂ := (n : ℂ)
  set r : ℂ := (-1 : ℂ) ^ (n + 1) / (n.factorial : ℂ) * φ n * (x : ℂ) ^ n
  set num : ℂ → ℂ := fun z ↦ -(Real.pi : ℂ) * φ z * (x : ℂ) ^ z
  set den : ℂ → ℂ := fun z ↦ Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z)
  have hp_re : (0 : ℝ) ≤ p.re := by simp [p]
  have hsin_p : Complex.sin ((Real.pi : ℂ) * p) = 0 := by
    dsimp only [p]
    rw [mul_comm]
    exact Complex.sin_nat_mul_pi n
  have hΓ_p : Complex.Gamma (1 + p) = (n.factorial : ℂ) := by
    have : (1 : ℂ) + p = (n : ℂ) + 1 := by simp [p]; ring
    rw [this, Complex.Gamma_nat_eq_factorial]
  have hden_p : den p = 0 := by simp [den, hsin_p]
  have hderiv_sin : HasDerivAt (fun z ↦ Complex.sin ((Real.pi : ℂ) * z))
      ((Real.pi : ℂ) * (-1 : ℂ) ^ n) p := by
    have h1 := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * p)).comp p
      ((hasDerivAt_id p).const_mul (Real.pi : ℂ))
    have hcos : Complex.cos ((Real.pi : ℂ) * p) = (-1 : ℂ) ^ n := by
      dsimp only [p]
      rw [mul_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
        Real.cos_nat_mul_pi]
      push_cast; rfl
    rw [hcos, mul_one, mul_comm] at h1
    exact h1
  have hΓ_diff_p : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z)) p :=
    (Complex.differentiableAt_Gamma (1 + p) fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [add_re, one_re, p, natCast_re, neg_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]).comp p
      (differentiableAt_const (1 : ℂ) |>.add differentiableAt_id)
  have hderiv_den : HasDerivAt den ((Real.pi : ℂ) * (-1 : ℂ) ^ n * (n.factorial : ℂ)) p := by
    have h1 := hderiv_sin.mul hΓ_diff_p.hasDerivAt
    rw [hsin_p, zero_mul, add_zero, hΓ_p] at h1
    exact h1
  set d₀ : ℂ := (Real.pi : ℂ) * (-1 : ℂ) ^ n * (n.factorial : ℂ)
  have hd₀_ne : d₀ ≠ 0 := by
    simp [d₀, Real.pi_ne_zero, Nat.factorial_ne_zero]
  have hnum_diff : DifferentiableAt ℂ num p := by
    have hopen : IsOpen {w : ℂ | -δ < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hφ_p : DifferentiableAt ℂ φ p := by
      refine hφ.differentiableOn.differentiableAt (hopen.mem_nhds ?_)
      simp only [Set.mem_ofPred_eq, p, natCast_re]
      linarith [hφ.pos_delta, Nat.cast_nonneg (α := ℝ) n]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ w) p := by
      have heq : (fun w : ℂ ↦ (x : ℂ) ^ w) = fun w : ℂ ↦ Complex.exp (Complex.log (x : ℂ) * w) := by
        ext w; rw [Complex.cpow_def_of_ne_zero hx_ne]
      rw [heq]
      exact ((differentiableAt_const (Complex.log (x : ℂ)) |>.mul differentiableAt_id).cexp)
    exact ((differentiableAt_const (-(Real.pi : ℂ))).mul hφ_p).mul hpow
  have hden_ball : DifferentiableOn ℂ den (Metric.ball p (1 / 2)) := by
    intro w hw
    have hw_re : (n : ℝ) - 1 / 2 < w.re := by
      have hdist : |w.re - p.re| ≤ ‖w - p‖ :=
        (Complex.abs_re_le_norm (w - p))
      have hball : dist w p < 1 / 2 := Metric.mem_ball.mp hw
      rw [dist_eq_norm] at hball
      have := (abs_lt.mp (lt_of_le_of_lt hdist hball)).1
      simp only [p, natCast_re] at this
      linarith
    have hsin_w : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z)) w :=
      (Complex.differentiable_sin ((Real.pi : ℂ) * w)).comp w
        (differentiableAt_const (Real.pi : ℂ) |>.mul differentiableAt_id)
    have hΓ_w : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z)) w :=
      (Complex.differentiableAt_Gamma (1 + w) fun m hm ↦ by
        have := congrArg Complex.re hm
        simp only [add_re, one_re, neg_re, natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]).comp w
        (differentiableAt_const (1 : ℂ) |>.add differentiableAt_id)
    exact (hsin_w.mul hΓ_w).differentiableWithinAt
  have hq_diff : DifferentiableAt ℂ (dslope den p) p :=
    ((Complex.differentiableOn_dslope
      (Metric.ball_mem_nhds p (by norm_num))).mpr hden_ball).differentiableAt
      (Metric.ball_mem_nhds p (by norm_num))
  have hdslope_val : dslope den p p = d₀ := by
    rw [dslope_same, hderiv_den.deriv]
  have hr_eq : num p = r * d₀ := by
    dsimp only [num, r, d₀, p]
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcpow : (x : ℂ) ^ (n : ℂ) = (x : ℂ) ^ n := Complex.cpow_natCast _ _
    have hpow2 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    rw [pow_succ, hcpow]
    calc -(Real.pi : ℂ) * φ n * (x : ℂ) ^ n
        = -((Real.pi : ℂ) * φ n * (x : ℂ) ^ n) * 1 * 1 := by ring
      _ = -((Real.pi : ℂ) * φ n * (x : ℂ) ^ n) *
            ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((n.factorial : ℂ) / (n.factorial : ℂ)) := by
          rw [hpow2, div_self hfac_ne]
      _ = ((-1 : ℂ) ^ n * (-1 : ℂ) / (n.factorial : ℂ) * φ n * (x : ℂ) ^ n) *
            ((Real.pi : ℂ) * (-1 : ℂ) ^ n * (n.factorial : ℂ)) := by
          ring
  have hnum_slope : Tendsto (fun z ↦ (z - p)⁻¹ * (num z - num p)) (𝓝[≠] p)
      (𝓝 (deriv num p)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hnum_diff.hasDerivAt).congr fun z ↦ ?_
    rw [slope_def_field, div_eq_inv_mul]
  have hden_slope : Tendsto (fun z ↦ (z - p)⁻¹ * (dslope den p z - d₀)) (𝓝[≠] p)
      (𝓝 (deriv (dslope den p) p)) := by
    rw [← hdslope_val]
    refine (hasDerivAt_iff_tendsto_slope.mp hq_diff.hasDerivAt).congr fun z ↦ ?_
    rw [slope_def_field, div_eq_inv_mul]
  have hden_lim : Tendsto (dslope den p) (𝓝[≠] p) (𝓝 d₀) :=
    hdslope_val ▸ hq_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨(deriv num p - r * deriv (dslope den p) p) / d₀, ?_⟩
  have hcomb : Tendsto (fun z ↦
      ((z - p)⁻¹ * (num z - num p) - r * ((z - p)⁻¹ * (dslope den p z - d₀))) / dslope den p z)
      (𝓝[≠] p) (𝓝 ((deriv num p - r * deriv (dslope den p) p) / d₀)) :=
    (hnum_slope.sub (hden_slope.const_mul r)).div hden_lim hd₀_ne
  refine hcomb.congr' ?_
  have hev_ne : ∀ᶠ z in 𝓝[≠] p, dslope den p z ≠ 0 :=
    (hq_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne
      (hdslope_val.symm ▸ hd₀_ne)
  filter_upwards [self_mem_nhdsWithin, hev_ne] with z hzp hqne
  have hzp' : z - p ≠ 0 := sub_ne_zero.mpr hzp
  have hdz : den z = (z - p) * dslope den p z := by
    have := sub_smul_dslope den p z
    rw [hden_p, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hkernel : rmtKernel φ x z = num z / den z := by
    dsimp only [rmtKernel, num, den]; ring
  rw [hkernel, hdz, hr_eq]
  field_simp [hzp', hqne]
  ring

private noncomputable def subrectLeft (σ₀ : ℝ) : ℕ → ℝ
  | 0 => -σ₀
  | k + 1 => (k : ℝ) + 1 / 2

private lemma rmtKernel_subrect_integral {φ : ℂ → ℂ} {δ P A x σ₀ T : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hx0 : 0 < x)
    (hσ₀0 : 0 < σ₀) (hσ₀δ : σ₀ < δ) (hσ₀1 : σ₀ < 1) (hT : 0 < T) (k : ℕ) :
    (∫ u : ℝ in (subrectLeft σ₀ k)..((k : ℝ) + 1 / 2),
        rmtKernel φ x ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ u : ℝ in (subrectLeft σ₀ k)..((k : ℝ) + 1 / 2),
        rmtKernel φ x ((u : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T,
        rmtKernel φ x ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T,
        rmtKernel φ x ((subrectLeft σ₀ k : ℂ) + (t : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I *
        ((-1 : ℂ) ^ (k + 1) / (k.factorial : ℂ) * φ k * (x : ℂ) ^ k) := by
  set a : ℝ := subrectLeft σ₀ k
  set b : ℝ := (k : ℝ) + 1 / 2
  set z₀ : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * I
  set w₀ : ℂ := (b : ℂ) + (T : ℂ) * I
  have ha_lt : a < (k : ℝ) := by
    cases k with
    | zero => simp [a, subrectLeft, hσ₀0]
    | succ m => simp [a, subrectLeft]; linarith
  have hb_gt : (k : ℝ) < b := by simp [b]
  have ha_gt_neg1 : -1 < a := by
    cases k with
    | zero => simp [a, subrectLeft]; linarith
    | succ m => simp [a, subrectLeft]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha_gt_negδ : -δ < a := by
    cases k with
    | zero => simp [a, subrectLeft]; linarith
    | succ m => simp [a, subrectLeft]; linarith [hφ.pos_delta, Nat.cast_nonneg (α := ℝ) m]
  have hp_in : (k : ℂ) ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z₀, w₀, ha_lt, hb_gt, hT]
  have hdiff_rect : ∀ u ∈ Complex.Rectangle z₀ w₀, u ≠ (k : ℂ) →
      DifferentiableAt ℂ (rmtKernel φ x) u := by
    intro u hu huk
    have hu_re := hu.1
    rw [Set.uIcc_of_le (by simp [z₀, w₀]; linarith)] at hu_re
    simp only [z₀, w₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at hu_re
    refine rmtKernel_differentiableAt hφ hx0 (ha_gt_negδ.trans_le hu_re.1)
      (ha_gt_neg1.trans_le hu_re.1) fun n hun ↦ ?_
    have hnk : n = k := by
      have hun_re : u.re = (n : ℝ) := by simpa using congrArg Complex.re hun
      have h1 : a ≤ (n : ℝ) := hun_re ▸ hu_re.1
      have h2 : (n : ℝ) ≤ (k : ℝ) + 1 / 2 := hun_re ▸ hu_re.2
      have hlt1 : (k : ℝ) - 1 < (n : ℝ) := by
        cases k with
        | zero =>
          simp only [Nat.cast_zero, zero_sub]
          linarith [ha_gt_neg1, Nat.cast_nonneg (α := ℝ) n]
        | succ m =>
          dsimp only [a] at h1
          rw [subrectLeft] at h1
          push_cast
          linarith
      have hk_gt : (k : ℤ) - 1 < (n : ℤ) := by exact_mod_cast hlt1
      have hk_lt : (n : ℤ) < (k : ℤ) + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (k : ℝ) + 1)
      omega
    exact huk (hun.trans (congrArg Nat.cast hnk))
  obtain ⟨L, hL⟩ := rmtKernel_simple_pole hφ hx0 k
  have hres := ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole hp_in hdiff_rect hL
  have hzre : z₀.re = a := by simp [z₀]
  have hzim : z₀.im = -T := by simp [z₀]
  have hwre : w₀.re = b := by simp [w₀]
  have hwim : w₀.im = T := by simp [w₀]
  rw [hzre, hzim, hwre, hwim] at hres
  exact hres

private lemma norm_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ‖(x : ℂ) ^ z‖ = x ^ z.re := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx_ne, Complex.norm_exp, mul_re, ← Complex.ofReal_log hx.le,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.rpow_def_of_pos hx]

private lemma rmtKernel_intervalIntegrable_horizontal {φ : ℂ → ℂ} {δ P A x σ₀ y₀ a b : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hx0 : 0 < x)
    (hσ₀δ : σ₀ < δ) (hσ₀1 : σ₀ < 1) (hy₀ : y₀ ≠ 0)
    (ha : -σ₀ ≤ a) (hb : -σ₀ ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ rmtKernel φ x ((u : ℂ) + (y₀ : ℂ) * I)) volume a b := by
  refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
  have hu_ge : -σ₀ ≤ u := (le_min ha hb).trans hu.1
  have hdiff : DifferentiableAt ℂ (rmtKernel φ x) ((u : ℂ) + (y₀ : ℂ) * I) := by
    refine rmtKernel_differentiableAt hφ hx0 ?_ ?_ fun n hn ↦ ?_
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      linarith
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      linarith
    · have := congrArg Complex.im hn
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add, add_zero, natCast_im] at this
      exact hy₀ this
  exact (ContinuousAt.comp (g := rmtKernel φ x) (f := fun v : ℝ ↦ (v : ℂ) + (y₀ : ℂ) * I)
    hdiff.continuousAt (by fun_prop)).continuousWithinAt

private lemma rmtKernel_rect_integral {φ : ℂ → ℂ} {δ P A x σ₀ T : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hx0 : 0 < x)
    (hσ₀0 : 0 < σ₀) (hσ₀δ : σ₀ < δ) (hσ₀1 : σ₀ < 1) (hT : 0 < T) (N : ℕ) :
    (∫ u : ℝ in (-σ₀)..((N : ℝ) + 1 / 2),
        rmtKernel φ x ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ u : ℝ in (-σ₀)..((N : ℝ) + 1 / 2),
        rmtKernel φ x ((u : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T,
        rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T,
        rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I *
        (∑ k ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ (k + 1) / (k.factorial : ℂ) * φ k * (x : ℂ) ^ k) := by
  induction N with
  | zero =>
    simpa [subrectLeft] using rmtKernel_subrect_integral hφ hx0 hσ₀0 hσ₀δ hσ₀1 hT 0
  | succ m ih =>
    have hsub := rmtKernel_subrect_integral hφ hx0 hσ₀0 hσ₀δ hσ₀1 hT (m + 1)
    simp only [subrectLeft] at hsub
    have hm1 : -σ₀ ≤ (m : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm2 : -σ₀ ≤ ((m + 1 : ℕ) : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
    have hbot :
        (∫ u : ℝ in (-σ₀)..(((m + 1 : ℕ) : ℝ) + 1 / 2),
          rmtKernel φ x ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) =
        (∫ u : ℝ in (-σ₀)..((m : ℝ) + 1 / 2),
          rmtKernel φ x ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) +
        (∫ u : ℝ in ((m : ℝ) + 1 / 2)..(((m + 1 : ℕ) : ℝ) + 1 / 2),
          rmtKernel φ x ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (rmtKernel_intervalIntegrable_horizontal hφ hx0 hσ₀δ hσ₀1
          (neg_ne_zero.mpr hT.ne') le_rfl hm1)
        (rmtKernel_intervalIntegrable_horizontal hφ hx0 hσ₀δ hσ₀1
          (neg_ne_zero.mpr hT.ne') hm1 hm2)).symm
    have htop :
        (∫ u : ℝ in (-σ₀)..(((m + 1 : ℕ) : ℝ) + 1 / 2),
          rmtKernel φ x ((u : ℂ) + (T : ℂ) * I)) =
        (∫ u : ℝ in (-σ₀)..((m : ℝ) + 1 / 2),
          rmtKernel φ x ((u : ℂ) + (T : ℂ) * I)) +
        (∫ u : ℝ in ((m : ℝ) + 1 / 2)..(((m + 1 : ℕ) : ℝ) + 1 / 2),
          rmtKernel φ x ((u : ℂ) + (T : ℂ) * I)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (rmtKernel_intervalIntegrable_horizontal hφ hx0 hσ₀δ hσ₀1 hT.ne' le_rfl hm1)
        (rmtKernel_intervalIntegrable_horizontal hφ hx0 hσ₀δ hσ₀1 hT.ne' hm1 hm2)).symm
    rw [hbot, htop, Finset.sum_range_succ, mul_add]
    linear_combination ih + hsub

private lemma norm_gamma_add_one_strip_ge {σ₀ : ℝ} (hσ₀1 : σ₀ ≤ 1 / 2)
    (N : ℕ) {u T : ℝ} (hu1 : -σ₀ ≤ u) (hu2 : u ≤ (N : ℝ) + 1 / 2) (hT : 1 ≤ |T|) :
    Real.exp (-((N : ℝ) + 7 / 2)) * Real.exp (-(Real.pi / 2) * |T|) ≤
      ‖Complex.Gamma (1 + ((u : ℂ) + (T : ℂ) * I))‖ := by
  set w : ℂ := 1 + ((u : ℂ) + (T : ℂ) * I)
  have hw_re : w.re = 1 + u := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hw_re_half : 1 / 2 ≤ w.re := by linarith [hw_re, hu1, hσ₀1]
  have hw_re_pos : 0 < w.re := by linarith [hw_re_half]
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re_pos
  have hw_norm : 1 ≤ ‖w‖ := hT.trans (hw_im ▸ Complex.abs_im_le_norm w)
  have hw_arg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    have h := Complex.abs_arg_le_pi_div_two_iff.mpr hw_re_pos.le
    linarith [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (half_pos Real.pi_pos)
    (half_lt_self Real.pi_pos) hw_arg hw_ne
  have h1 : 0 ≤ (w.re - 1 / 2) * Real.log ‖w‖ :=
    mul_nonneg (by linarith) (Real.log_nonneg hw_norm)
  have h2 : w.im * w.arg ≤ (Real.pi / 2) * |T| := by
    calc w.im * w.arg ≤ |w.im * w.arg| := le_abs_self _
      _ = |T| * |w.arg| := by rw [abs_mul, hw_im]
      _ ≤ |T| * (Real.pi / 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg T)
      _ = (Real.pi / 2) * |T| := by ring
  have h3 : 0 ≤ Real.log (2 * Real.pi) / 2 := by
    have : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    exact div_nonneg (Real.log_nonneg this) zero_le_two
  have herr : 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * ‖w‖) ≤ 2 := by
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul]
    exact div_le_self zero_le_two hw_norm
  have hlow := (abs_le.mp hst).1
  have hlog_ge : -((N : ℝ) + 7 / 2) - (Real.pi / 2) * |T| ≤ Real.log ‖Complex.Gamma w‖ := by
    linarith
  have hΓ_pos : 0 < ‖Complex.Gamma w‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hw_re_pos)
  calc Real.exp (-((N : ℝ) + 7 / 2)) * Real.exp (-(Real.pi / 2) * |T|)
      = Real.exp (-((N : ℝ) + 7 / 2) - (Real.pi / 2) * |T|) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (Real.log ‖Complex.Gamma w‖) := Real.exp_le_exp.mpr hlog_ge
    _ = ‖Complex.Gamma w‖ := Real.exp_log hΓ_pos

private lemma tendsto_rmtKernel_horizontal_zero {φ : ℂ → ℂ} {δ P A x σ₀ : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hx0 : 0 < x)
    (hσ₀0 : 0 < σ₀) (hσ₀δ : σ₀ < δ) (hσ₀1 : σ₀ ≤ 1 / 2) (N : ℕ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun T : ℝ ↦
        ∫ u : ℝ in (-σ₀)..((N : ℝ) + 1 / 2),
          rmtKernel φ x ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_bound
  set B_x : ℝ := max (x ^ (-σ₀)) (x ^ ((N : ℝ) + 1 / 2))
  have hBx0 : 0 ≤ B_x := le_max_of_le_left (Real.rpow_nonneg hx0.le _)
  set M_N : ℝ :=
    Real.pi * (3 * Real.exp ((N : ℝ) + 7 / 2)) * (C * Real.exp (|P| * ((N : ℝ) + 1))) * B_x
  set L_N : ℝ := (N : ℝ) + 1 / 2 + σ₀
  have hLN0 : 0 ≤ L_N := by positivity
  have hθ : 0 < Real.pi / 2 - A := sub_pos.mpr hφ.lt_half_pi
  have hlim : Tendsto (fun T : ℝ ↦ L_N * M_N * Real.exp (-(Real.pi / 2 - A) * T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ))).const_mul (L_N * M_N)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have habs_sT : |sgn * T| = T := by
    rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
  have hbd : ∀ u ∈ Set.uIoc (-σ₀) ((N : ℝ) + 1 / 2),
      ‖rmtKernel φ x ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        M_N * Real.exp (-(Real.pi / 2 - A) * T) := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])] at hu
    have hu1 : -σ₀ ≤ u := hu.1.le
    have hu2 : u ≤ (N : ℝ) + 1 / 2 := hu.2
    set z : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * I
    have hsin_low : (1 / 3) * Real.exp (Real.pi * T) ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
      have hsplit : (Real.pi : ℂ) * z =
          ((Real.pi * u : ℝ) : ℂ) + ((Real.pi * (sgn * T) : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [z]
      rw [hsplit]
      have h1 := ExplicitPrimeAbundancy.abs_sinh_le_norm_sin_add_mul_I
        (Real.pi * u) (Real.pi * (sgn * T))
      have habs : |Real.sinh (Real.pi * (sgn * T))| = Real.sinh (Real.pi * T) := by
        rw [ExplicitPrimeAbundancy.abs_sinh_eq_sinh_abs, abs_mul,
          abs_of_pos Real.pi_pos, habs_sT]
      rw [habs] at h1
      have hpiT : 1 ≤ Real.pi * T := by nlinarith [Real.two_le_pi]
      have hinv := ExplicitPrimeAbundancy.inv_sinh_le_three_exp_neg hpiT
      have hsh_pos : 0 < Real.sinh (Real.pi * T) := Real.sinh_pos_iff.mpr (by positivity)
      rw [inv_le_iff_one_le_mul₀' hsh_pos, Real.exp_neg] at hinv
      have hexp_pos : 0 < Real.exp (Real.pi * T) := Real.exp_pos _
      have h3sh : Real.exp (Real.pi * T) ≤ Real.sinh (Real.pi * T) * 3 := by
        have hmul := mul_le_mul_of_nonneg_right hinv hexp_pos.le
        rw [one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one] at hmul
        exact hmul
      calc (1 / 3) * Real.exp (Real.pi * T)
          ≤ Real.sinh (Real.pi * T) := by linarith
        _ ≤ _ := h1
    have hΓ_low : Real.exp (-((N : ℝ) + 7 / 2)) * Real.exp (-(Real.pi / 2) * T) ≤
        ‖Complex.Gamma (1 + z)‖ := by
      have h := norm_gamma_add_one_strip_ge hσ₀1 N hu1 hu2 (habs_sT ▸ hT)
      rwa [habs_sT] at h
    have hden_low :
        ((1 / 3) * Real.exp (-((N : ℝ) + 7 / 2))) * Real.exp ((Real.pi / 2) * T) ≤
          ‖Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z)‖ := by
      rw [norm_mul]
      have h1 : 0 < (1 / 3) * Real.exp (Real.pi * T) := by positivity
      have h2 : 0 < Real.exp (-((N : ℝ) + 7 / 2)) * Real.exp (-(Real.pi / 2) * T) := by positivity
      calc ((1 / 3) * Real.exp (-((N : ℝ) + 7 / 2))) * Real.exp ((Real.pi / 2) * T)
          = ((1 / 3) * Real.exp (Real.pi * T)) *
              (Real.exp (-((N : ℝ) + 7 / 2)) * Real.exp (-(Real.pi / 2) * T)) := by
            have he : Real.exp (Real.pi * T) * Real.exp (-(Real.pi / 2) * T) =
                Real.exp ((Real.pi / 2) * T) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination -((1 / 3) * Real.exp (-((N : ℝ) + 7 / 2))) * he
        _ ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ * ‖Complex.Gamma (1 + z)‖ :=
            mul_le_mul hsin_low hΓ_low h2.le (norm_nonneg _)
    have hφ_up : ‖φ z‖ ≤ C * Real.exp (|P| * ((N : ℝ) + 1) + A * T) := by
      have hz_re : -δ < z.re := by
        simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        linarith [hσ₀δ, hu1]
      have hb := hC z hz_re
      have hz_re_eq : z.re = u := by simp [z]
      have hz_im_eq : |z.im| = T := by simp [z, habs_sT]
      rw [hz_re_eq, hz_im_eq] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0)
      have hu_abs : |u| ≤ (N : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hPu : P * u ≤ |P| * ((N : ℝ) + 1) := by
        calc P * u ≤ |P * u| := le_abs_self _
          _ = |P| * |u| := abs_mul P u
          _ ≤ |P| * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hu_abs (abs_nonneg P)
      linarith
    have hx_up : ‖(x : ℂ) ^ z‖ ≤ B_x := by
      rw [norm_ofReal_cpow_of_pos hx0]
      have hz_re_eq : z.re = u := by simp [z]
      rw [hz_re_eq]
      rcases le_total 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 hu2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hu1).trans (le_max_left _ _)
    have hden_pos :
        0 < ((1 / 3) * Real.exp (-((N : ℝ) + 7 / 2))) * Real.exp ((Real.pi / 2) * T) := by
      positivity
    dsimp only [rmtKernel]
    rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hfrac : Real.pi / ‖Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z)‖ ≤
        Real.pi * (3 * Real.exp ((N : ℝ) + 7 / 2)) * Real.exp (-(Real.pi / 2) * T) := by
      refine (div_le_div_of_nonneg_left Real.pi_pos.le hden_pos hden_low).trans_eq ?_
      have hexp_inv : (Real.exp ((Real.pi / 2) * T))⁻¹ = Real.exp (-(Real.pi / 2) * T) := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [div_mul_eq_div_div, ← hexp_inv, Real.exp_neg]
      field_simp
    calc Real.pi / ‖Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z)‖ * ‖φ z‖ *
          ‖(x : ℂ) ^ z‖
        ≤ (Real.pi * (3 * Real.exp ((N : ℝ) + 7 / 2)) * Real.exp (-(Real.pi / 2) * T)) *
            (C * Real.exp (|P| * ((N : ℝ) + 1) + A * T)) * B_x := by
          refine mul_le_mul (mul_le_mul hfrac hφ_up (norm_nonneg _) (by positivity))
            hx_up (norm_nonneg _) (by positivity)
      _ = M_N * Real.exp (-(Real.pi / 2 - A) * T) := by
          dsimp only [M_N]
          have he : Real.exp (-(Real.pi / 2) * T) * Real.exp (|P| * ((N : ℝ) + 1) + A * T) =
              Real.exp (|P| * ((N : ℝ) + 1)) * Real.exp (-(Real.pi / 2 - A) * T) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination Real.pi * (3 * Real.exp ((N : ℝ) + 7 / 2)) * C * B_x * he
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hlen : |((N : ℝ) + 1 / 2) - (-σ₀)| = L_N := by
    rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])]
    dsimp only [L_N]; ring
  rw [hlen] at hnorm
  convert hnorm using 1
  ring

private lemma norm_gamma_half_int_ge (N : ℕ) (t : ℝ) :
    (1 / 2) * (N.factorial : ℝ) * ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      ‖Complex.Gamma ((((N : ℝ) + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  have hprod_ge : (1 / 2) * (N.factorial : ℝ) ≤
      ∏ k ∈ Finset.range (N + 1), ((k : ℝ) + 1 / 2) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
      have hstep : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 / 2 := by linarith
      calc (1 / 2) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))
          = ((m + 1 : ℕ) : ℝ) * ((1 / 2) * (m.factorial : ℝ)) := by ring
        _ ≤ (((m + 1 : ℕ) : ℝ) + 1 / 2) * (∏ k ∈ Finset.range (m + 1), ((k : ℝ) + 1 / 2)) :=
            mul_le_mul hstep ih (by positivity) (by positivity)
        _ = (∏ k ∈ Finset.range (m + 1), ((k : ℝ) + 1 / 2)) * (((m + 1 : ℕ) : ℝ) + 1 / 2) := by
            ring
  have hprod_eq : Complex.Gamma ((((N : ℝ) + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      (∏ k ∈ Finset.range (N + 1), (((k : ℝ) + 1 / 2 : ℂ) + (t : ℂ) * I)) *
        Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    clear hprod_ge
    induction N with
    | zero =>
      rw [Finset.range_one, Finset.prod_singleton]
      have harg : ((((0 : ℕ) : ℝ) + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * I =
          ((1 / 2 : ℂ) + (t : ℂ) * I) + 1 := by push_cast; ring
      have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; norm_num at this
      rw [harg, Complex.Gamma_add_one _ hne]
      push_cast; ring
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have harg : ((((m + 1 : ℕ) : ℝ) + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * I =
          ((((m : ℝ) + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + 1 := by push_cast; ring
      have hne : (((m : ℝ) + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, zero_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [harg, Complex.Gamma_add_one _ hne, ih]
      push_cast; ring
  have hnorm_prod : (∏ k ∈ Finset.range (N + 1), ((k : ℝ) + 1 / 2)) ≤
      ∏ k ∈ Finset.range (N + 1), ‖((k : ℝ) + 1 / 2 : ℂ) + (t : ℂ) * I‖ := by
    refine Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k _ ↦ ?_
    have hre : (((k : ℝ) + 1 / 2 : ℂ) + (t : ℂ) * I).re = (k : ℝ) + 1 / 2 := by simp
    calc (k : ℝ) + 1 / 2 ≤ |(((k : ℝ) + 1 / 2 : ℂ) + (t : ℂ) * I).re| := by
          rw [hre, abs_of_pos (by positivity)]
      _ ≤ ‖((k : ℝ) + 1 / 2 : ℂ) + (t : ℂ) * I‖ := Complex.abs_re_le_norm _
  rw [hprod_eq, norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_right (hprod_ge.trans hnorm_prod) (norm_nonneg _)

private lemma exists_norm_gamma_half_ge :
    ∃ c_half : ℝ, 0 < c_half ∧ ∀ t : ℝ,
      c_half * Real.exp (-(Real.pi / 2) * |t|) ≤
        ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
      (Set.Icc (-1 : ℝ) 1) := by
    refine Continuous.comp_continuousOn continuous_norm fun t _ ↦ ?_
    have hdiff : DifferentiableAt ℂ Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I) :=
      Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have := congrArg Complex.re hm
        simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, add_zero, neg_re, natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (ContinuousAt.comp (g := Complex.Gamma)
      (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
      hdiff.continuousAt (by fun_prop)).continuousWithinAt
  obtain ⟨t₀, _, ht₀_min⟩ := hcomp.exists_isMinOn hne hcont
  set c₁ : ℝ := ‖Complex.Gamma ((1 / 2 : ℂ) + (t₀ : ℂ) * I)‖
  have hc₁_pos : 0 < c₁ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
  refine ⟨min c₁ (Real.exp (-4)), lt_min hc₁_pos (Real.exp_pos _), fun t ↦ ?_⟩
  by_cases ht1 : 1 ≤ |t|
  · have hst := norm_gamma_add_one_strip_ge (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
      0 (u := -(1 / 2 : ℝ)) (by norm_num) (by norm_num) ht1
    have harg : (1 : ℂ) + (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I) =
        (1 / 2 : ℂ) + (t : ℂ) * I := by push_cast; ring
    rw [harg] at hst
    have hexp_le : Real.exp (-4) ≤ Real.exp (-((0 : ℕ) + 7 / 2)) :=
      Real.exp_le_exp.mpr (by norm_num)
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hexp_le)
      (Real.exp_pos _).le).trans hst
  · push Not at ht1
    have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht1.le
    have hexp_le1 : Real.exp (-(Real.pi / 2) * |t|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg t])
    calc min c₁ (Real.exp (-4)) * Real.exp (-(Real.pi / 2) * |t|)
        ≤ c₁ * 1 := mul_le_mul (min_le_left _ _) hexp_le1 (Real.exp_pos _).le hc₁_pos.le
      _ = c₁ := mul_one _
      _ ≤ ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := ht₀_min hmem

private lemma integrable_rmtKernel_vertical {φ : ℂ → ℂ} {δ P A x σ₀ : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hx0 : 0 < x)
    (hσ₀0 : 0 < σ₀) (hσ₀δ : σ₀ < δ) (hσ₀1 : σ₀ < 1) :
    Integrable (fun t : ℝ ↦ rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I)) volume := by
  have hint := verticalIntegrable_gamma_mul_neg hφ hσ₀0 hσ₀δ
  have heq : (fun t : ℝ ↦ rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ ↦ (x : ℂ) ^ ((-σ₀ : ℂ) + (t : ℂ) * I) *
        (Complex.Gamma ((σ₀ : ℂ) - (t : ℂ) * I) * φ ((-σ₀ : ℂ) + (t : ℂ) * I)) := by
    ext t; rw [rmtKernel_left_line φ x σ₀ t hσ₀0 hσ₀1, mul_assoc]
  rw [heq]
  have hneg_int : Integrable (fun t : ℝ ↦
      Complex.Gamma ((σ₀ : ℂ) - (t : ℂ) * I) * φ ((-σ₀ : ℂ) + (t : ℂ) * I)) volume := by
    have h1 : (fun t : ℝ ↦ Complex.Gamma ((σ₀ : ℂ) - (t : ℂ) * I) * φ ((-σ₀ : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ Complex.Gamma ((σ₀ : ℂ) + ((-t : ℝ) : ℂ) * I) *
          φ (-((σ₀ : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
      ext t; congr 2 <;> (push_cast; ring)
    rw [h1]
    exact hint.comp_neg
  have hcont : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((-σ₀ : ℂ) + (t : ℂ) * I)) := by
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have h1 : (fun t : ℝ ↦ (x : ℂ) ^ ((-σ₀ : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ Complex.exp (Complex.log (x : ℂ) * ((-σ₀ : ℂ) + (t : ℂ) * I)) := by
      ext t; rw [Complex.cpow_def_of_ne_zero hx_ne]
    rw [h1]; fun_prop
  refine Integrable.mono' (hneg_int.norm.const_mul (x ^ (-σ₀)))
    (hcont.aestronglyMeasurable.mul hneg_int.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_ofReal_cpow_of_pos hx0]
  have hre : ((-σ₀ : ℂ) + (t : ℂ) * I).re = -σ₀ := by simp
  rw [hre]

private lemma norm_rmtKernel_right_vertical_le {φ : ℂ → ℂ} {δ P A x : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hx0 : 0 < x) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (N : ℕ) (t : ℝ),
      ‖rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        K₀ * ((x * Real.exp P) ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) *
          Real.exp (-(Real.pi / 2 - A) * |t|) := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_bound
  obtain ⟨c_half, hc_pos, hc_half⟩ := exists_norm_gamma_half_ge
  set K₀ : ℝ := (4 * Real.pi * C) / c_half
  refine ⟨K₀, by positivity, fun N t ↦ ?_⟩
  set z : ℂ := (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hsin_low : (1 / 2) * Real.exp (Real.pi * |t|) ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
    have hsplit : (Real.pi : ℂ) * z =
        ((Real.pi * ((N : ℝ) + 1 / 2) : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [z]
    have hsq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 = Real.cosh (Real.pi * t) ^ 2 := by
      rw [hsplit, ExplicitPrimeAbundancy.sq_norm_sin_add_mul_I]
      have harg : Real.pi * ((N : ℝ) + 1 / 2) = (N : ℝ) * Real.pi + Real.pi / 2 := by ring
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
      have hpow : ((-1 : ℝ) ^ N) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hpow]
      nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t)]
    have hcosh_eq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ = Real.cosh (Real.pi * t) := by
      nlinarith [norm_nonneg (Complex.sin ((Real.pi : ℂ) * z)), Real.cosh_pos (Real.pi * t)]
    rw [hcosh_eq, ← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |t|))]
  have hΓ_low :
      (1 / 2) * (N.factorial : ℝ) * c_half * Real.exp (-(Real.pi / 2) * |t|) ≤
        ‖Complex.Gamma (1 + z)‖ := by
    have h1z : 1 + z = (((N : ℝ) + 3 / 2 : ℝ) : ℂ) + (t : ℂ) * I := by
      simp only [z]; push_cast; ring
    rw [h1z]
    calc (1 / 2) * (N.factorial : ℝ) * c_half * Real.exp (-(Real.pi / 2) * |t|)
        = (1 / 2) * (N.factorial : ℝ) * (c_half * Real.exp (-(Real.pi / 2) * |t|)) := by ring
      _ ≤ (1 / 2) * (N.factorial : ℝ) * ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_left (hc_half t) (by positivity)
      _ ≤ _ := norm_gamma_half_int_ge N t
  have hden_low :
      ((1 / 4) * c_half * (N.factorial : ℝ)) * Real.exp ((Real.pi / 2) * |t|) ≤
        ‖Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z)‖ := by
    rw [norm_mul]
    calc ((1 / 4) * c_half * (N.factorial : ℝ)) * Real.exp ((Real.pi / 2) * |t|)
        = ((1 / 2) * Real.exp (Real.pi * |t|)) *
            ((1 / 2) * (N.factorial : ℝ) * c_half * Real.exp (-(Real.pi / 2) * |t|)) := by
          have he : Real.exp (Real.pi * |t|) * Real.exp (-(Real.pi / 2) * |t|) =
              Real.exp ((Real.pi / 2) * |t|) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination -((1 / 4) * c_half * (N.factorial : ℝ)) * he
      _ ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ * ‖Complex.Gamma (1 + z)‖ :=
          mul_le_mul hsin_low hΓ_low (by positivity) (norm_nonneg _)
  have hφ_up : ‖φ z‖ ≤ C * (Real.exp P) ^ ((N : ℝ) + 1 / 2) * Real.exp (A * |t|) := by
    have hz_re : -δ < z.re := by simp [z]; linarith [hφ.pos_delta, Nat.cast_nonneg (α := ℝ) N]
    have hb := hC z hz_re
    have hz_re_eq : z.re = (N : ℝ) + 1 / 2 := by simp [z]
    have hz_im_eq : |z.im| = |t| := by simp [z]
    rw [hz_re_eq, hz_im_eq, Real.exp_add, Real.exp_mul] at hb
    simpa only [mul_assoc] using hb
  have hx_up : ‖(x : ℂ) ^ z‖ = x ^ ((N : ℝ) + 1 / 2) := by
    rw [norm_ofReal_cpow_of_pos hx0]; simp [z]
  have hden_pos :
      0 < ((1 / 4) * c_half * (N.factorial : ℝ)) * Real.exp ((Real.pi / 2) * |t|) := by
    positivity
  dsimp only [rmtKernel]
  rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, hx_up]
  have hfrac : Real.pi / ‖Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z)‖ ≤
      (4 * Real.pi / (c_half * (N.factorial : ℝ))) * Real.exp (-(Real.pi / 2) * |t|) := by
    refine (div_le_div_of_nonneg_left Real.pi_pos.le hden_pos hden_low).trans_eq ?_
    have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hexp_inv : (Real.exp ((Real.pi / 2) * |t|))⁻¹ = Real.exp (-(Real.pi / 2) * |t|) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [div_mul_eq_div_div, ← hexp_inv]
    field_simp [hc_pos.ne', hfac_ne]
  calc Real.pi / ‖Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 + z)‖ * ‖φ z‖ *
        x ^ ((N : ℝ) + 1 / 2)
      ≤ ((4 * Real.pi / (c_half * (N.factorial : ℝ))) * Real.exp (-(Real.pi / 2) * |t|)) *
          (C * (Real.exp P) ^ ((N : ℝ) + 1 / 2) * Real.exp (A * |t|)) *
          x ^ ((N : ℝ) + 1 / 2) := by
        refine mul_le_mul (mul_le_mul hfrac hφ_up (norm_nonneg _) (by positivity))
          le_rfl (Real.rpow_nonneg hx0.le _) (by positivity)
    _ = K₀ * ((x * Real.exp P) ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) *
          Real.exp (-(Real.pi / 2 - A) * |t|) := by
        dsimp only [K₀]
        rw [Real.mul_rpow hx0.le (Real.exp_pos P).le]
        have he : Real.exp (-(Real.pi / 2) * |t|) * Real.exp (A * |t|) =
            Real.exp (-(Real.pi / 2 - A) * |t|) := by
          rw [← Real.exp_add]; congr 1; ring
        have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        calc ((4 * Real.pi / (c_half * (N.factorial : ℝ))) * Real.exp (-(Real.pi / 2) * |t|)) *
              (C * (Real.exp P) ^ ((N : ℝ) + 1 / 2) * Real.exp (A * |t|)) *
              x ^ ((N : ℝ) + 1 / 2)
            = (4 * Real.pi * C / c_half) *
                (x ^ ((N : ℝ) + 1 / 2) * (Real.exp P) ^ ((N : ℝ) + 1 / 2) /
                  (N.factorial : ℝ)) *
                (Real.exp (-(Real.pi / 2) * |t|) * Real.exp (A * |t|)) := by
              field_simp [hc_pos.ne', hfac_ne]
          _ = _ := by rw [he]

private lemma gamma_mul_neg_horizontal_decay {φ : ℂ → ℂ} {δ P A : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (σ₁ σ₂ : ℝ) (h1 : 0 < σ₁) (h2 : σ₂ < δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → ∀ c ∈ Set.Icc σ₁ σ₂,
      ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * I) * φ (-((c : ℂ) + (t : ℂ) * I))‖ ≤ ε := by
  by_cases h12 : σ₁ ≤ σ₂
  · obtain ⟨M, _, hM⟩ := gamma_mul_neg_strip_exp_decay hφ h1 h12 h2
    have hθ : 0 < (Real.pi / 2 - A) / 2 := half_pos (sub_pos.mpr hφ.lt_half_pi)
    have ht0 : Tendsto (fun t : ℝ ↦ M * Real.exp (-((Real.pi / 2 - A) / 2) * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ))).const_mul M
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (ht0.eventually (Iic_mem_nhds hε))
    refine ⟨max 0 T₀, fun t ht c hc ↦ ?_⟩
    exact (hM c hc t).trans (hT₀ |t| ((le_max_right 0 T₀).trans ht))
  · refine ⟨0, fun _ _ c hc ↦ False.elim (h12 (hc.1.trans hc.2))⟩

/-- **Hardy's Ramanujan Master Theorem (Mellin--Barnes series identity)**: for `0 < σ < δ` and
`0 < x`, the Mellin--Barnes integral `ramanujanMasterMellinBarnes φ σ x` equals the alternating
exponential series `ramanujanMasterSeries φ x`. -/
theorem ramanujanMasterMellinBarnes_eq_series {φ : ℂ → ℂ} {δ P A σ x : ℝ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hσ0 : 0 < σ) (hσδ : σ < δ) (hx0 : 0 < x) :
    ramanujanMasterMellinBarnes φ σ x = ramanujanMasterSeries φ x := by
  set σ₀ : ℝ := min σ (1 / 2)
  have hσ₀0 : 0 < σ₀ := lt_min hσ0 (by norm_num)
  have hσ₀δ : σ₀ < δ := lt_of_le_of_lt (min_le_left _ _) hσδ
  have hσ₀_half : σ₀ ≤ 1 / 2 := min_le_right _ _
  have hσ₀1 : σ₀ < 1 := lt_of_le_of_lt hσ₀_half (by norm_num)
  have hshift : ramanujanMasterMellinBarnes φ σ x = ramanujanMasterMellinBarnes φ σ₀ x := by
    rw [ramanujanMasterMellinBarnes_apply, ramanujanMasterMellinBarnes_apply]
    exact MeasureTheory.mellinInv_eq_of_differentiableOn_strip ⟨hσ0, hσδ⟩ ⟨hσ₀0, hσ₀δ⟩ hx0
      (differentiableOn_gamma_mul_neg hφ)
      (verticalIntegrable_gamma_mul_neg hφ hσ0 hσδ)
      (verticalIntegrable_gamma_mul_neg hφ hσ₀0 hσ₀δ)
      (gamma_mul_neg_horizontal_decay hφ (min σ σ₀) (max σ σ₀)
        (lt_min hσ0 hσ₀0) (max_lt hσδ hσ₀δ))
  rw [hshift, ← integral_rmtKernel_left_eq_mellinBarnes φ x σ₀ hσ₀0 hσ₀1]
  obtain ⟨K₀, hK₀0, hK₀⟩ := norm_rmtKernel_right_vertical_le hφ hx0
  have hθ : 0 < Real.pi / 2 - A := sub_pos.mpr hφ.lt_half_pi
  have hint_right : ∀ N : ℕ,
      Integrable (fun t : ℝ ↦ rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))
        volume := by
    intro N
    have hcont : Continuous (fun t : ℝ ↦
        rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hdiff : DifferentiableAt ℂ (rmtKernel φ x)
          ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
        refine rmtKernel_differentiableAt hφ hx0 ?_ ?_ fun n hn ↦ ?_
        · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          linarith [hφ.pos_delta, Nat.cast_nonneg (α := ℝ) N]
        · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          linarith [Nat.cast_nonneg (α := ℝ) N]
        · have := congrArg Complex.re hn
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, natCast_re] at this
          have hlt1 : (N : ℤ) < (n : ℤ) := by exact_mod_cast (by linarith : (N : ℝ) < (n : ℝ))
          have hlt2 : (n : ℤ) < (N : ℤ) + 1 := by
            exact_mod_cast (by linarith : (n : ℝ) < (N : ℝ) + 1)
          omega
      exact ContinuousAt.comp (g := rmtKernel φ x)
        (f := fun u : ℝ ↦ (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (u : ℂ) * I)
        hdiff.continuousAt (by fun_prop)
    refine Integrable.mono'
      ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs hθ).const_mul
        (K₀ * ((x * Real.exp P) ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ))))
      hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ hK₀ N t)
  have hint_left := integrable_rmtKernel_vertical hφ hx0 hσ₀0 hσ₀δ hσ₀1
  have h2piI_ne : 2 * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h_ident_N : ∀ N : ℕ,
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I) =
        (∑ k ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ k * φ k / (k.factorial : ℂ) * (x : ℂ) ^ k) +
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ t : ℝ, rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
    intro N
    have hbot_t :=
      tendsto_rmtKernel_horizontal_zero hφ hx0 hσ₀0 hσ₀δ hσ₀_half N (-1) (by norm_num)
    have htop_t :=
      tendsto_rmtKernel_horizontal_zero hφ hx0 hσ₀0 hσ₀δ hσ₀_half N 1 (by norm_num)
    have hright_t := intervalIntegral_tendsto_integral (hint_right N)
      tendsto_neg_atTop_atBot tendsto_id
    have hleft_t := intervalIntegral_tendsto_integral hint_left tendsto_neg_atTop_atBot tendsto_id
    let rectInt : ℝ → ℂ := fun T ↦
      (∫ u : ℝ in (-σ₀)..((N : ℝ) + 1 / 2), rmtKernel φ x ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ u : ℝ in (-σ₀)..((N : ℝ) + 1 / 2), rmtKernel φ x ((u : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T,
        rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T, rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I))
    have hlim_lhs : Tendsto rectInt atTop
        (𝓝 (I * (∫ t : ℝ, rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
          I * (∫ t : ℝ, rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I)))) := by
      simpa [rectInt] using
        ((hbot_t.sub htop_t).add (hright_t.const_mul I)).sub (hleft_t.const_mul I)
    have hlim_rhs : Tendsto rectInt atTop
        (𝓝 (2 * (Real.pi : ℂ) * I *
          (∑ k ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ (k + 1) / (k.factorial : ℂ) * φ k * (x : ℂ) ^ k))) :=
      tendsto_const_nhds.congr'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦
          (rmtKernel_rect_integral hφ hx0 hσ₀0 hσ₀δ hσ₀1 hT N).symm)
    have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
    have hsum_sign :
        (∑ k ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ (k + 1) / (k.factorial : ℂ) * φ k * (x : ℂ) ^ k) =
        -(∑ k ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ k * φ k / (k.factorial : ℂ) * (x : ℂ) ^ k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    rw [hsum_sign] at heq
    have hdiv := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * z) heq
    have hI_ne : (I : ℂ) ≠ 0 := I_ne_zero
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hsimp1 : (2 * (Real.pi : ℂ) * I)⁻¹ *
        (I * (∫ t : ℝ, rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
          I * (∫ t : ℝ, rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I))) =
        (2 * (Real.pi : ℂ))⁻¹ *
          (∫ t : ℝ, rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
        (2 * (Real.pi : ℂ))⁻¹ *
          (∫ t : ℝ, rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I)) := by
      field_simp [hI_ne, h2pi_ne]
    have hsimp2 : (2 * (Real.pi : ℂ) * I)⁻¹ *
        (2 * (Real.pi : ℂ) * I *
          -(∑ k ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ k * φ k / (k.factorial : ℂ) * (x : ℂ) ^ k)) =
        -(∑ k ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ k * φ k / (k.factorial : ℂ) * (x : ℂ) ^ k) := by
      rw [← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul]
    rw [hsimp1, hsimp2] at hdiv
    linear_combination -hdiv
  have hsum_tend : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range (N + 1), (-1 : ℂ) ^ k * φ k / (k.factorial : ℂ) * (x : ℂ) ^ k)
      atTop (𝓝 (ramanujanMasterSeries φ x)) :=
    (summable_ramanujanMasterSeries hφ x).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hrem_tend : Tendsto (fun N : ℕ ↦
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))
      atTop (𝓝 0) := by
    set I_exp : ℝ := ∫ t : ℝ, Real.exp (-(Real.pi / 2 - A) * |t|)
    set C_rem : ℝ := (2 * Real.pi)⁻¹ * K₀ * I_exp * (x * Real.exp P) ^ (1 / 2 : ℝ)
    have hfac_zero : Tendsto (fun N : ℕ ↦ (x * Real.exp P) ^ N / (N.factorial : ℝ))
        atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial (x * Real.exp P)).tendsto_atTop_zero
    have hlim_rem : Tendsto (fun N : ℕ ↦ C_rem * ((x * Real.exp P) ^ N / (N.factorial : ℝ)))
        atTop (𝓝 0) := by simpa using hfac_zero.const_mul C_rem
    refine squeeze_zero_norm (fun N ↦ ?_) hlim_rem
    rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hint_bd :
        ‖∫ t : ℝ, rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          K₀ * ((x * Real.exp P) ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) * I_exp := by
      calc ‖∫ t : ℝ, rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t : ℝ, ‖rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, K₀ * ((x * Real.exp P) ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) *
              Real.exp (-(Real.pi / 2 - A) * |t|) :=
            integral_mono (hint_right N).norm
              ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs hθ).const_mul _)
              (fun t ↦ hK₀ N t)
        _ = K₀ * ((x * Real.exp P) ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) * I_exp :=
            integral_const_mul _ _
    have hpow_split : (x * Real.exp P) ^ ((N : ℝ) + 1 / 2) =
        (x * Real.exp P) ^ (1 / 2 : ℝ) * (x * Real.exp P) ^ N := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast, mul_comm]
    calc (2 * Real.pi)⁻¹ *
          ‖∫ t : ℝ, rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ *
            (K₀ * ((x * Real.exp P) ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) * I_exp) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = C_rem * ((x * Real.exp P) ^ N / (N.factorial : ℝ)) := by
          dsimp only [C_rem]; rw [hpow_split]; ring
  have h_rhs_tend : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ k * φ k / (k.factorial : ℂ) * (x : ℂ) ^ k) +
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, rmtKernel φ x ((((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (ramanujanMasterSeries φ x + 0)) :=
    hsum_tend.add hrem_tend
  rw [add_zero] at h_rhs_tend
  have h_lhs_tend : Tendsto (fun _ : ℕ ↦
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, rmtKernel φ x ((-σ₀ : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (ramanujanMasterSeries φ x)) :=
    h_rhs_tend.congr fun N ↦ (h_ident_N N).symm
  exact tendsto_nhds_unique tendsto_const_nhds h_lhs_tend

/-- **Mellin transform of the Mellin--Barnes integral**: for `0 < σ < δ` and every `s : ℂ` in the
strip `0 < s.re < δ`, `mellin (ramanujanMasterMellinBarnes φ σ) s = Complex.Gamma s * φ (-s)`. -/
theorem mellin_ramanujanMasterMellinBarnes {φ : ℂ → ℂ} {δ P A σ : ℝ} {s : ℂ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hσ0 : 0 < σ) (hσδ : σ < δ)
    (hs0 : 0 < s.re) (hsδ : s.re < δ) :
    mellin (ramanujanMasterMellinBarnes φ σ) s = Complex.Gamma s * φ (-s) := by
  rw [ramanujanMasterMellinBarnes_def]
  exact MeasureTheory.mellin_mellinInv_eq_of_strip ⟨hσ0, hσδ⟩ hs0 hsδ
    (differentiableOn_gamma_mul_neg hφ)
    (fun c hc ↦ verticalIntegrable_gamma_mul_neg hφ hc.1 hc.2)
    (gamma_mul_neg_horizontal_decay hφ)

/-- **Mellin convergence of the Mellin--Barnes integral**: for `0 < σ < δ` and every `s : ℂ`
in the strip `0 < s.re < δ`, `MellinConvergent (ramanujanMasterMellinBarnes φ σ) s`. -/
theorem mellinConvergent_ramanujanMasterMellinBarnes {φ : ℂ → ℂ} {δ P A σ : ℝ} {s : ℂ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hσ0 : 0 < σ) (hσδ : σ < δ)
    (hs0 : 0 < s.re) (hsδ : s.re < δ) :
    MellinConvergent (ramanujanMasterMellinBarnes φ σ) s := by
  rw [ramanujanMasterMellinBarnes_def]
  exact MeasureTheory.mellinConvergent_mellinInv_of_strip ⟨hσ0, hσδ⟩ hs0 hsδ
    (differentiableOn_gamma_mul_neg hφ)
    (fun c hc ↦ verticalIntegrable_gamma_mul_neg hφ hc.1 hc.2)
    (gamma_mul_neg_horizontal_decay hφ)

private lemma eqOn_ramanujanMasterMellinBarnes_of_analyticOnNhd
    {φ : ℂ → ℂ} {δ P A r : ℝ} {f : ℝ → ℂ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hr : 0 < r)
    (hf : AnalyticOnNhd ℝ f (Ioi 0))
    (heq : EqOn f (ramanujanMasterSeries φ) (Ioo 0 r)) :
    EqOn f (ramanujanMasterMellinBarnes φ (δ / 2)) (Ioi 0) := by
  set σ : ℝ := δ / 2
  have hσ0 : 0 < σ := half_pos hφ.pos_delta
  have hσδ : σ < δ := half_lt_self hφ.pos_delta
  obtain ⟨M, _, hM⟩ := gamma_mul_neg_strip_exp_decay hφ hσ0 le_rfl hσδ
  have hθ : 0 < (Real.pi / 2 - A) / 2 := half_pos (sub_pos.mpr hφ.lt_half_pi)
  have hmb_ana : AnalyticOnNhd ℝ (ramanujanMasterMellinBarnes φ σ) (Ioi 0) := by
    rw [ramanujanMasterMellinBarnes_def]
    exact MeasureTheory.analyticOnNhd_real_mellinInv_of_exp_decay hθ
      (verticalIntegrable_gamma_mul_neg hφ hσ0 hσδ).aestronglyMeasurable
      (fun t ↦ hM σ ⟨le_rfl, le_rfl⟩ t)
  have heq_Ioo : EqOn f (ramanujanMasterMellinBarnes φ σ) (Ioo 0 r) := fun x hx ↦ by
    rw [heq hx, ramanujanMasterMellinBarnes_eq_series hφ hσ0 hσδ hx.1]
  exact MeasureTheory.eqOn_Ioi_of_analyticOnNhd_real_of_eqOn_Ioo hr hf hmb_ana heq_Ioo

/-- **Hardy's Ramanujan Master Theorem (real-analytic identity form)**: if `f : ℝ → ℂ` is
real-analytic on `(0, ∞)` and equals `ramanujanMasterSeries φ` on `(0, r)` for some `r > 0`,
then for every `s : ℂ` with `0 < s.re < δ`, `mellin f s = Complex.Gamma s * φ (-s)`. -/
theorem mellin_eq_Gamma_mul_of_analyticOnNhd {φ : ℂ → ℂ} {δ P A r : ℝ} {f : ℝ → ℂ} {s : ℂ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hr : 0 < r)
    (hf : AnalyticOnNhd ℝ f (Ioi 0))
    (heq : EqOn f (ramanujanMasterSeries φ) (Ioo 0 r))
    (hs0 : 0 < s.re) (hsδ : s.re < δ) :
    mellin f s = Complex.Gamma s * φ (-s) := by
  have heq_Ioi := eqOn_ramanujanMasterMellinBarnes_of_analyticOnNhd hφ hr hf heq
  have hmellin : mellin f s = mellin (ramanujanMasterMellinBarnes φ (δ / 2)) s :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [heq_Ioi hx]
  rw [hmellin, mellin_ramanujanMasterMellinBarnes hφ (half_pos hφ.pos_delta)
    (half_lt_self hφ.pos_delta) hs0 hsδ]

/-- **Mellin convergence in the real-analytic uniqueness form**: if `f : ℝ → ℂ` is real-analytic
on `(0, ∞)` and equals `ramanujanMasterSeries φ` on `(0, r)` for some `r > 0`, then
`MellinConvergent f s` for every `s : ℂ` with `0 < s.re < δ`. -/
theorem mellinConvergent_of_analyticOnNhd {φ : ℂ → ℂ} {δ P A r : ℝ} {f : ℝ → ℂ} {s : ℂ}
    (hφ : IsHardyRamanujanGrowth φ δ P A) (hr : 0 < r)
    (hf : AnalyticOnNhd ℝ f (Ioi 0))
    (heq : EqOn f (ramanujanMasterSeries φ) (Ioo 0 r))
    (hs0 : 0 < s.re) (hsδ : s.re < δ) :
    MellinConvergent f s := by
  have heq_Ioi := eqOn_ramanujanMasterMellinBarnes_of_analyticOnNhd hφ hr hf heq
  have hconv := mellinConvergent_ramanujanMasterMellinBarnes hφ (half_pos hφ.pos_delta)
    (half_lt_self hφ.pos_delta) hs0 hsδ
  exact hconv.congr_fun (fun x hx ↦ by dsimp only; rw [heq_Ioi hx]) measurableSet_Ioi

end

end Complex

namespace Real

open Complex MeasureTheory Set

public section

/-- **Real-part specialization of Hardy's Ramanujan Master Theorem**: if `φ : ℂ → ℂ` satisfies
`Complex.IsHardyRamanujanGrowth φ δ P A`, then for `0 < σ < δ` and `0 < s < δ`, the real Mellin
integral of `(Complex.ramanujanMasterMellinBarnes φ σ ·).re` equals
`Real.Gamma s * (φ (-s)).re`. -/
theorem mellin_ramanujanMaster_real {φ : ℂ → ℂ} {δ P A σ s : ℝ}
    (hφ : Complex.IsHardyRamanujanGrowth φ δ P A)
    (hσ0 : 0 < σ) (hσδ : σ < δ) (hs0 : 0 < s) (hsδ : s < δ) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * (Complex.ramanujanMasterMellinBarnes φ σ x).re =
      Real.Gamma s * (φ (-s)).re := by
  have hs_re0 : 0 < (s : ℂ).re := by simpa using hs0
  have hs_reδ : (s : ℂ).re < δ := by simpa using hsδ
  have hm := Complex.mellin_ramanujanMasterMellinBarnes hφ hσ0 hσδ hs_re0 hs_reδ
  have hconv := Complex.mellinConvergent_ramanujanMasterMellinBarnes hφ hσ0 hσδ hs_re0 hs_reδ
  have hcomm :
      (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((s : ℂ) - 1) •
        Complex.ramanujanMasterMellinBarnes φ σ x).re =
        ∫ x in Ioi (0 : ℝ),
          ((x : ℂ) ^ ((s : ℂ) - 1) • Complex.ramanujanMasterMellinBarnes φ σ x).re :=
    (Complex.reCLM.integral_comp_comm hconv).symm
  have hcongr : EqOn
      (fun x : ℝ ↦ ((x : ℂ) ^ ((s : ℂ) - 1) • Complex.ramanujanMasterMellinBarnes φ σ x).re)
      (fun x : ℝ ↦ x ^ (s - 1) * (Complex.ramanujanMasterMellinBarnes φ σ x).re)
      (Ioi (0 : ℝ)) := by
    intro x hx
    dsimp only
    rw [smul_eq_mul, show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hx.le, Complex.re_ofReal_mul]
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, ← hcomm]
  change (mellin (Complex.ramanujanMasterMellinBarnes φ σ) (s : ℂ)).re = _
  rw [hm, ← Complex.ofReal_neg, Complex.Gamma_ofReal, Complex.re_ofReal_mul]

end

end Real
