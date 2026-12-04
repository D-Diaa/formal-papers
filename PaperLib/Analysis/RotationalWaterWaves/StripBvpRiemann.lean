module

public import PaperLib.Analysis.RotationalWaterWaves.StripBvpEnergy

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# High-Frequency Complex Riemann Invariants & Phragmén–Lindelöf Uniqueness

This module proves the uniform high-frequency $L^\infty$ estimate for the complex 1D strip BVP
via Riemann invariants $z_\pm = \xi u \pm a^2 w$, combines it with the low-frequency energy
estimate from `StripBvpEnergy` into a global frequency-uniform resolvent bound, and establishes
the Phragmén–Lindelöf uniqueness principle for $E'' \ge \kappa^2 E$.
-/

@[expose] public section

namespace WaterWave

open Set MeasureTheory
open scoped Topology ComplexConjugate
/-! ### High-Frequency Riemann Invariants and Combined Uniform $L^\infty$ Bound -/

private lemma integral_exp_neg_sub_le {α p : ℝ} (hα : 0 < α) :
    (∫ q in p..1, Real.exp (-α * (q - p))) ≤ α⁻¹ ∧
    (∫ q in (0 : ℝ)..p, Real.exp (-α * (p - q))) ≤ α⁻¹ := by
  constructor
  · have hftc' : (∫ q in p..1, Real.exp (-α * (q - p))) =
        -α⁻¹ * Real.exp (-α * (1 - p)) - (-α⁻¹ * Real.exp (-α * (p - p))) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ -α⁻¹ * Real.exp (-α * (τ - p)))
        (fun q _ ↦ by
          have h1 : HasDerivAt (fun τ ↦ -α * (τ - p)) (-α) q :=
            (((hasDerivAt_id q).sub_const p).const_mul (-α)).congr_deriv (by ring)
          have h2 : HasDerivAt (fun τ ↦ Real.exp (-α * (τ - p)))
              (Real.exp (-α * (q - p)) * (-α)) q := (Real.hasDerivAt_exp _).comp q h1
          exact (h2.const_mul (-α⁻¹)).congr_deriv (by field_simp [hα.ne']))
        (Continuous.intervalIntegrable (by fun_prop) p 1)
    rw [hftc', sub_self, mul_zero, Real.exp_zero, mul_one]
    have hexp_pos : 0 ≤ α⁻¹ * Real.exp (-α * (1 - p)) := by positivity
    linarith
  · have hftc' : (∫ q in (0 : ℝ)..p, Real.exp (-α * (p - q))) =
        α⁻¹ * Real.exp (-α * (p - p)) - α⁻¹ * Real.exp (-α * (p - 0)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ α⁻¹ * Real.exp (-α * (p - τ)))
        (fun q _ ↦ by
          have h1 : HasDerivAt (fun τ ↦ -α * (p - τ)) α q :=
            (((hasDerivAt_id q).const_sub p).const_mul (-α)).congr_deriv (by ring)
          have h2 : HasDerivAt (fun τ ↦ Real.exp (-α * (p - τ)))
              (Real.exp (-α * (p - q)) * α) q := (Real.hasDerivAt_exp _).comp q h1
          exact (h2.const_mul α⁻¹).congr_deriv (by field_simp [hα.ne']))
        (Continuous.intervalIntegrable (by fun_prop) 0 p)
    rw [hftc', sub_self, mul_zero, Real.exp_zero, mul_one]
    have hexp_pos : 0 ≤ α⁻¹ * Real.exp (-α * (p - 0)) := by positivity
    linarith

private lemma laminarHeightProfile_sub_ge {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s m₀ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (ha_lo : ∀ p ∈ Icc (0 : ℝ) 1, m₀ ≤ laminarDerivProfile Ω s p)
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p ≤ q) :
    m₀ * (q - p) ≤ laminarHeightProfile Ω s q - laminarHeightProfile Ω s p := by
  have ha_cont := continuousOn_laminarDerivProfile hΩ hs
  have h1 : IntervalIntegrable (laminarDerivProfile Ω s) volume 0 p :=
    (ha_cont.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc (μ := volume) hp.1
  have h2 : IntervalIntegrable (laminarDerivProfile Ω s) volume p q :=
    (ha_cont.mono (Icc_subset_Icc hp.1 hq.2)).intervalIntegrable_of_Icc (μ := volume) hpq
  have hsub : laminarHeightProfile Ω s q - laminarHeightProfile Ω s p =
      ∫ τ in p..q, laminarDerivProfile Ω s τ := by
    simp only [laminarHeightProfile_apply]
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [hsub]
  have hmono := intervalIntegral.integral_mono_on hpq intervalIntegrable_const h2
    fun τ hτ ↦ ha_lo τ ⟨hp.1.trans hτ.1, hτ.2.trans hq.2⟩
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono

private lemma riemann_upper_bound {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s m₀ η G : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hη : 0 < η) (hG : 0 ≤ G)
    (ha_lo : ∀ p ∈ Icc (0 : ℝ) 1, m₀ ≤ laminarDerivProfile Ω s p)
    {ξ : ℂ} (hξ_re : ξ.re = η)
    {z g : ℝ → ℂ} (hg_cont : ContinuousOn g (Icc (0 : ℝ) 1))
    (hdz : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt z (ξ * (laminarDerivProfile Ω s p : ℂ) * z p + g p) (Icc (0 : ℝ) 1) p)
    (hg_le : ∀ p ∈ Icc (0 : ℝ) 1, ‖g p‖ ≤ G) :
    ∀ p ∈ Icc (0 : ℝ) 1,
      ‖z p‖ ≤ Real.exp (-(η * m₀) * (1 - p)) * ‖z 1‖ + G * (η * m₀)⁻¹ := fun p hp ↦ by
  let a := laminarDerivProfile Ω s
  let H := laminarHeightProfile Ω s
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1) := continuousOn_laminarHeightProfile hΩ hs
  set F : ℝ → ℂ := fun q ↦ Complex.exp (-ξ * (H q : ℂ)) * z q
  set F' : ℝ → ℂ := fun q ↦ Complex.exp (-ξ * (H q : ℂ)) * g q
  have hdF : ∀ q ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' q) (Icc (0 : ℝ) 1) q := fun q hq ↦ by
    have hdH : HasDerivWithinAt (fun τ ↦ -ξ * (H τ : ℂ)) (-ξ * (a q : ℂ)) (Icc (0 : ℝ) 1) q :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt q
        (hasDerivWithinAt_laminarHeightProfile hΩ hs hq)).const_mul (-ξ)
    have hdE := (Complex.hasDerivAt_exp _).comp_hasDerivWithinAt q hdH
    refine (hdE.mul (hdz q hq)).congr_deriv ?_
    dsimp only [F', a, Function.comp_apply]; ring
  have hF'_cont : ContinuousOn F' (Icc (0 : ℝ) 1) :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hH_cont))).mul hg_cont
  have hftc : (∫ q in p..1, F' q) = F 1 - F p := by
    have hcontF : ContinuousOn F (Icc p 1) :=
      fun q hq ↦ (hdF q ⟨hp.1.trans hq.1, hq.2⟩).continuousWithinAt.mono (Icc_subset_Icc_left hp.1)
    have hd_o : ∀ q ∈ Ioo p 1, HasDerivAt F (F' q) q := fun q hq ↦
      (hdF q ⟨hp.1.trans hq.1.le, hq.2.le⟩).hasDerivAt
        (Icc_mem_nhds (hp.1.trans_lt hq.1) hq.2)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.2 hcontF hd_o
      ((hF'_cont.mono (Icc_subset_Icc_left hp.1)).intervalIntegrable_of_Icc (μ := volume) hp.2)
  have hrepr : z p = Complex.exp (-ξ * ((H 1 - H p : ℝ) : ℂ)) * z 1 -
      ∫ q in p..1, Complex.exp (-ξ * ((H q - H p : ℝ) : ℂ)) * g q := by
    have hmul : Complex.exp (ξ * (H p : ℂ)) * (∫ q in p..1, F' q) =
        ∫ q in p..1, Complex.exp (-ξ * ((H q - H p : ℝ) : ℂ)) * g q := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      dsimp only [F']
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hterm1 : Complex.exp (ξ * (H p : ℂ)) * F 1 =
        Complex.exp (-ξ * ((H 1 - H p : ℝ) : ℂ)) * z 1 := by
      dsimp only [F]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hterm0 : Complex.exp (ξ * (H p : ℂ)) * F p = z p := by
      dsimp only [F]
      rw [← mul_assoc, ← Complex.exp_add, show ξ * (H p : ℂ) + -ξ * (H p : ℂ) = 0 by ring,
        Complex.exp_zero, one_mul]
    have hcomb := congrArg (fun x ↦ Complex.exp (ξ * (H p : ℂ)) * x) hftc
    rw [hmul, mul_sub, hterm1, hterm0] at hcomb
    linear_combination hcomb
  have hexp_re : ∀ r : ℝ, ‖Complex.exp (-ξ * (r : ℂ))‖ = Real.exp (-η * r) := fun r ↦ by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, hξ_re]; ring_nf
  have hbd1 : ‖Complex.exp (-ξ * ((H 1 - H p : ℝ) : ℂ)) * z 1‖ ≤
      Real.exp (-(η * m₀) * (1 - p)) * ‖z 1‖ := by
    rw [norm_mul, hexp_re]
    have hH := laminarHeightProfile_sub_ge hΩ hs ha_lo hp (right_mem_Icc.mpr zero_le_one) hp.2
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [hη])) (norm_nonneg _)
  have hbd2 : ‖∫ q in p..1, Complex.exp (-ξ * ((H q - H p : ℝ) : ℂ)) * g q‖ ≤
      G * (η * m₀)⁻¹ := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun q ↦ Complex.exp (-ξ * ((H q - H p : ℝ) : ℂ)) * g q) hp.2
    have h2 : (∫ q in p..1, ‖Complex.exp (-ξ * ((H q - H p : ℝ) : ℂ)) * g q‖) ≤
        ∫ q in p..1, G * Real.exp (-(η * m₀) * (q - p)) := by
      refine intervalIntegral.integral_mono_on hp.2 ?_
        (Continuous.intervalIntegrable (by fun_prop) p 1) fun q hq ↦ ?_
      · exact (((Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (hH_cont.sub continuousOn_const)))).mul hg_cont).norm.mono
            (Icc_subset_Icc_left hp.1)).intervalIntegrable_of_Icc (μ := volume) hp.2
      · rw [norm_mul, hexp_re]
        have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hq.1, hq.2⟩
        have hH := laminarHeightProfile_sub_ge hΩ hs ha_lo hp hq' hq.1
        have he : Real.exp (-η * (H q - H p)) ≤ Real.exp (-(η * m₀) * (q - p)) :=
          Real.exp_le_exp.mpr (by nlinarith [hη])
        calc Real.exp (-η * (H q - H p)) * ‖g q‖
            ≤ Real.exp (-(η * m₀) * (q - p)) * G :=
              mul_le_mul he (hg_le q hq') (norm_nonneg _) (Real.exp_nonneg _)
          _ = G * Real.exp (-(η * m₀) * (q - p)) := mul_comm _ _
    rw [intervalIntegral.integral_const_mul] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
      (integral_exp_neg_sub_le (mul_pos hη hm₀)).1 hG))
  calc ‖z p‖ ≤ ‖Complex.exp (-ξ * ((H 1 - H p : ℝ) : ℂ)) * z 1‖ +
        ‖∫ q in p..1, Complex.exp (-ξ * ((H q - H p : ℝ) : ℂ)) * g q‖ := by
        rw [hrepr]; exact norm_sub_le _ _
    _ ≤ _ := add_le_add hbd1 hbd2

private lemma riemann_lower_bound {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s m₀ η G : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hη : 0 < η) (hG : 0 ≤ G)
    (ha_lo : ∀ p ∈ Icc (0 : ℝ) 1, m₀ ≤ laminarDerivProfile Ω s p)
    {ξ : ℂ} (hξ_re : ξ.re = η)
    {z g : ℝ → ℂ} (hg_cont : ContinuousOn g (Icc (0 : ℝ) 1))
    (hdz : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt z (-(ξ * (laminarDerivProfile Ω s p : ℂ)) * z p + g p) (Icc (0 : ℝ) 1) p)
    (hg_le : ∀ p ∈ Icc (0 : ℝ) 1, ‖g p‖ ≤ G) :
    ∀ p ∈ Icc (0 : ℝ) 1,
      ‖z p‖ ≤ Real.exp (-(η * m₀) * p) * ‖z 0‖ + G * (η * m₀)⁻¹ := fun p hp ↦ by
  let a := laminarDerivProfile Ω s
  let H := laminarHeightProfile Ω s
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1) := continuousOn_laminarHeightProfile hΩ hs
  set F : ℝ → ℂ := fun q ↦ Complex.exp (ξ * (H q : ℂ)) * z q
  set F' : ℝ → ℂ := fun q ↦ Complex.exp (ξ * (H q : ℂ)) * g q
  have hdF : ∀ q ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' q) (Icc (0 : ℝ) 1) q := fun q hq ↦ by
    have hdH : HasDerivWithinAt (fun τ ↦ ξ * (H τ : ℂ)) (ξ * (a q : ℂ)) (Icc (0 : ℝ) 1) q :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt q
        (hasDerivWithinAt_laminarHeightProfile hΩ hs hq)).const_mul ξ
    have hdE := (Complex.hasDerivAt_exp _).comp_hasDerivWithinAt q hdH
    refine (hdE.mul (hdz q hq)).congr_deriv ?_
    dsimp only [F', a, Function.comp_apply]; ring
  have hF'_cont : ContinuousOn F' (Icc (0 : ℝ) 1) :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hH_cont))).mul hg_cont
  have hftc : (∫ q in (0 : ℝ)..p, F' q) = F p - F 0 := by
    have hcontF : ContinuousOn F (Icc (0 : ℝ) p) :=
      fun q hq ↦ (hdF q ⟨hq.1, hq.2.trans hp.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right hp.2)
    have hd_o : ∀ q ∈ Ioo (0 : ℝ) p, HasDerivAt F (F' q) q := fun q hq ↦
      (hdF q ⟨hq.1.le, hq.2.le.trans hp.2⟩).hasDerivAt
        (Icc_mem_nhds hq.1 (hq.2.trans_le hp.2))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1 hcontF hd_o
      ((hF'_cont.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc (μ := volume) hp.1)
  have hrepr : z p = Complex.exp (-ξ * ((H p - H 0 : ℝ) : ℂ)) * z 0 +
      ∫ q in (0 : ℝ)..p, Complex.exp (-ξ * ((H p - H q : ℝ) : ℂ)) * g q := by
    have hmul : Complex.exp (-ξ * (H p : ℂ)) * (∫ q in (0 : ℝ)..p, F' q) =
        ∫ q in (0 : ℝ)..p, Complex.exp (-ξ * ((H p - H q : ℝ) : ℂ)) * g q := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      dsimp only [F']
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hterm0 : Complex.exp (-ξ * (H p : ℂ)) * F 0 =
        Complex.exp (-ξ * ((H p - H 0 : ℝ) : ℂ)) * z 0 := by
      dsimp only [F]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hterm1 : Complex.exp (-ξ * (H p : ℂ)) * F p = z p := by
      dsimp only [F]
      rw [← mul_assoc, ← Complex.exp_add, show -ξ * (H p : ℂ) + ξ * (H p : ℂ) = 0 by ring,
        Complex.exp_zero, one_mul]
    have hcomb := congrArg (fun x ↦ Complex.exp (-ξ * (H p : ℂ)) * x) hftc
    rw [hmul, mul_sub, hterm1, hterm0] at hcomb
    linear_combination -hcomb
  have hexp_re : ∀ r : ℝ, ‖Complex.exp (-ξ * (r : ℂ))‖ = Real.exp (-η * r) := fun r ↦ by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, hξ_re]; ring_nf
  have hbd1 : ‖Complex.exp (-ξ * ((H p - H 0 : ℝ) : ℂ)) * z 0‖ ≤
      Real.exp (-(η * m₀) * p) * ‖z 0‖ := by
    rw [norm_mul, hexp_re]
    have hH := laminarHeightProfile_sub_ge hΩ hs ha_lo (left_mem_Icc.mpr zero_le_one) hp hp.1
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [hη])) (norm_nonneg _)
  have hbd2 : ‖∫ q in (0 : ℝ)..p, Complex.exp (-ξ * ((H p - H q : ℝ) : ℂ)) * g q‖ ≤
      G * (η * m₀)⁻¹ := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun q ↦ Complex.exp (-ξ * ((H p - H q : ℝ) : ℂ)) * g q) hp.1
    have h2 : (∫ q in (0 : ℝ)..p, ‖Complex.exp (-ξ * ((H p - H q : ℝ) : ℂ)) * g q‖) ≤
        ∫ q in (0 : ℝ)..p, G * Real.exp (-(η * m₀) * (p - q)) := by
      refine intervalIntegral.integral_mono_on hp.1 ?_
        (Continuous.intervalIntegrable (by fun_prop) 0 p) fun q hq ↦ ?_
      · exact (((Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_const.sub hH_cont)))).mul hg_cont).norm.mono
            (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc (μ := volume) hp.1
      · rw [norm_mul, hexp_re]
        have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.trans hp.2⟩
        have hH := laminarHeightProfile_sub_ge hΩ hs ha_lo hq' hp hq.2
        have he : Real.exp (-η * (H p - H q)) ≤ Real.exp (-(η * m₀) * (p - q)) :=
          Real.exp_le_exp.mpr (by nlinarith [hη])
        calc Real.exp (-η * (H p - H q)) * ‖g q‖
            ≤ Real.exp (-(η * m₀) * (p - q)) * G :=
              mul_le_mul he (hg_le q hq') (norm_nonneg _) (Real.exp_nonneg _)
          _ = G * Real.exp (-(η * m₀) * (p - q)) := mul_comm _ _
    rw [intervalIntegral.integral_const_mul] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
      (integral_exp_neg_sub_le (mul_pos hη hm₀)).2 hG))
  calc ‖z p‖ ≤ ‖Complex.exp (-ξ * ((H p - H 0 : ℝ) : ℂ)) * z 0‖ +
        ‖∫ q in (0 : ℝ)..p, Complex.exp (-ξ * ((H p - H q : ℝ) : ℂ)) * g q‖ := by
        rw [hrepr]; exact norm_add_le _ _
    _ ≤ _ := add_le_add hbd1 hbd2

/-- High-frequency uniform $L^\infty$ resolvent bound (Regime II: $2\pi\lambda|k| \ge K_0$) via
complex Riemann invariants $z_\pm = \xi u \pm a^2 w$. -/
theorem stripBvpSol_linf_high_freq {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ Mω cφ Cφ m₁ : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hm₀ : 0 < m₀) (hMω : 0 ≤ Mω) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀)
    (hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1,
      φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)
    {σ k : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hlam_sq : lam ^ 2 ≤ 1 / 4)
    (hhigh : max (max (4 * M₀ ^ 2) (3 / m₀)) (max (24 * Mω * M₀ ^ 2 / m₀) 1) ≤
      2 * Real.pi * lam * |k|)
    {n₁ m₂ : StripSlice} {u w : ℝ → ℂ}
    (hsol : IsStripBvpSol (vorticityPrimitive ω) s lam φ σ k n₁ m₂ u w) :
    let C_g := 2 * M₀ ^ 3 + 2 * M₀ ^ 2 + 2 * M₀ * Cφ ^ 2 / m₁
    let C_hi := (2 + 1 / m₀ ^ 2) * (12 * C_g / m₀)
    ∀ p ∈ Icc (0 : ℝ) 1, (1 + lam * |k|) * ‖u p‖ + ‖w p‖ ≤ C_hi * (‖n₁‖ + ‖m₂‖) := by
  intro C_g C_hi
  set Ω := vorticityPrimitive ω
  set a := laminarDerivProfile Ω s
  set H := laminarHeightProfile Ω s
  set ζ := stripFreq lam σ k
  set c := stripProjCoeff Ω s lam φ σ k n₁ m₂
  set η : ℝ := 2 * Real.pi * lam * |k|
  set ξ : ℂ := if 0 ≤ k then ζ else -ζ
  have hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1) := continuousOn_vorticityPrimitive_Icc hω
  have hM₀ : 0 < M₀ := hm₀.trans_le ((ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2)
  have hCφ_pos : 0 < Cφ := hcφ.trans_le hCφ
  have hlam_pos : 0 < lam := hprinc.lam_pos
  have hlam_le : lam ≤ 1 / 2 := by nlinarith [hlam_sq]
  have hη_ge1 : 1 ≤ η := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hhigh
  have hη_pos : 0 < η := zero_lt_one.trans_le hη_ge1
  have hη_4M : 4 * M₀ ^ 2 ≤ η := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hhigh
  have hη_m0 : 3 / m₀ ≤ η := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hhigh
  have hη_Mω : 24 * Mω * M₀ ^ 2 / m₀ ≤ η :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hhigh
  have hξ_sq : ξ ^ 2 = ζ ^ 2 := by dsimp only [ξ]; split_ifs <;> ring
  have hξ_re : ξ.re = η := by
    dsimp only [ξ, η, ζ]
    split_ifs with hk
    · rw [stripFreq_re, abs_of_nonneg hk]
    · rw [Complex.neg_re, stripFreq_re, abs_of_neg (not_le.mp hk)]; ring
  have hξ_im : |ξ.im| = lam * σ := by
    dsimp only [ξ, ζ]
    split_ifs
    · rw [stripFreq_im, abs_of_nonneg (mul_nonneg hlam_pos.le hσ.1)]
    · rw [Complex.neg_im, stripFreq_im, abs_neg, abs_of_nonneg (mul_nonneg hlam_pos.le hσ.1)]
  have hξ_norm_eq : ‖ξ‖ = ‖ζ‖ := by dsimp only [ξ]; split_ifs <;> simp
  have hξ_ge_η : η ≤ ‖ξ‖ := by rw [← hξ_re]; exact Complex.re_le_norm ξ
  have hξ_le_2η : ‖ξ‖ ≤ 2 * η := by
    calc ‖ξ‖ ≤ |ξ.re| + |ξ.im| := Complex.norm_le_abs_re_add_abs_im ξ
      _ = η + lam * σ := by rw [hξ_re, abs_of_pos hη_pos, hξ_im]
      _ ≤ η + 1 := by nlinarith [hlam_le, hσ.2]
      _ ≤ 2 * η := by linarith
  -- Riemann invariants `zp = ξ u + a² w`, `zm = ξ u - a² w`.
  set zp : ℝ → ℂ := fun p ↦ ξ * u p + ((a p ^ 2 : ℝ) : ℂ) * w p
  set zm : ℝ → ℂ := fun p ↦ ξ * u p - ((a p ^ 2 : ℝ) : ℂ) * w p
  set gp : ℝ → ℂ := fun p ↦
    ((ω p * a p ^ 2 : ℝ) : ℂ) * (zp p - zm p) -
      ξ * ((a p ^ 3 : ℝ) : ℂ) * evalClamped n₁ p -
      (Complex.I * ζ) * ((a p ^ 2 : ℝ) : ℂ) * evalClamped m₂ p +
      c * ((a p * φ p : ℝ) : ℂ)
  set gm : ℝ → ℂ := fun p ↦
    -((ω p * a p ^ 2 : ℝ) : ℂ) * (zp p - zm p) -
      ξ * ((a p ^ 3 : ℝ) : ℂ) * evalClamped n₁ p +
      (Complex.I * ζ) * ((a p ^ 2 : ℝ) : ℂ) * evalClamped m₂ p -
      c * ((a p * φ p : ℝ) : ℂ)
  have ha_cont : ContinuousOn a (Icc (0 : ℝ) 1) := continuousOn_laminarDerivProfile hΩ hs
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun p hp ↦ (hsol.1 p hp).continuousWithinAt
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := fun p hp ↦ (hsol.2.1 p hp).continuousWithinAt
  have hzp_cont : ContinuousOn zp (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hu_cont).add
      ((Complex.continuous_ofReal.comp_continuousOn (ha_cont.pow 2)).mul hw_cont)
  have hzm_cont : ContinuousOn zm (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hu_cont).sub
      ((Complex.continuous_ofReal.comp_continuousOn (ha_cont.pow 2)).mul hw_cont)
  have hgp_cont : ContinuousOn gp (Icc (0 : ℝ) 1) :=
    (((Complex.continuous_ofReal.comp_continuousOn (hω.mul (ha_cont.pow 2))).mul
      (hzp_cont.sub hzm_cont)).sub
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (ha_cont.pow 3))).mul
        (continuous_evalClamped n₁).continuousOn)).sub
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (ha_cont.pow 2))).mul
        (continuous_evalClamped m₂).continuousOn) |>.add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (ha_cont.mul hprinc.robin.continuousOn_phi)))
  have hgm_cont : ContinuousOn gm (Icc (0 : ℝ) 1) :=
    ((((Complex.continuous_ofReal.comp_continuousOn (hω.mul (ha_cont.pow 2))).neg.mul
      (hzp_cont.sub hzm_cont)).sub
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (ha_cont.pow 3))).mul
        (continuous_evalClamped n₁).continuousOn)).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (ha_cont.pow 2))).mul
        (continuous_evalClamped m₂).continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (ha_cont.mul hprinc.robin.continuousOn_phi)))
  -- Derivatives `zp' = ξ a zp + gp` and `zm' = -ξ a zm + gm`.
  have hdzp : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt zp (ξ * (a p : ℂ) * zp p + gp p) (Icc (0 : ℝ) 1) p := fun p hp ↦ by
    have hda : HasDerivWithinAt a (ω p * a p ^ 3) (Icc (0 : ℝ) 1) p :=
      hasDerivWithinAt_laminarDerivProfile_Icc hω hs hp
    have hda2 : HasDerivWithinAt (fun τ ↦ ((a τ ^ 2 : ℝ) : ℂ))
        ((2 * ω p * a p ^ 4 : ℝ) : ℂ) (Icc (0 : ℝ) 1) p := by
      have h2 : HasDerivWithinAt (fun τ ↦ a τ ^ 2) (2 * ω p * a p ^ 4) (Icc (0 : ℝ) 1) p :=
        (hda.pow 2).congr_deriv (by ring)
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt p h2
    have hprod := ((hsol.1 p hp).const_mul ξ).add (hda2.mul (hsol.2.1 p hp))
    refine hprod.congr_deriv ?_
    have hap : (laminarDerivProfile Ω s p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hm₀.trans_le (ha_bdd p hp).1).ne'
    dsimp only [zp, zm, gp, a, ζ, c]
    rw [← hξ_sq]; push_cast; field_simp [hap]; ring
  have hdzm : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt zm (-(ξ * (a p : ℂ)) * zm p + gm p) (Icc (0 : ℝ) 1) p := fun p hp ↦ by
    have hda : HasDerivWithinAt a (ω p * a p ^ 3) (Icc (0 : ℝ) 1) p :=
      hasDerivWithinAt_laminarDerivProfile_Icc hω hs hp
    have hda2 : HasDerivWithinAt (fun τ ↦ ((a τ ^ 2 : ℝ) : ℂ))
        ((2 * ω p * a p ^ 4 : ℝ) : ℂ) (Icc (0 : ℝ) 1) p := by
      have h2 : HasDerivWithinAt (fun τ ↦ a τ ^ 2) (2 * ω p * a p ^ 4) (Icc (0 : ℝ) 1) p :=
        (hda.pow 2).congr_deriv (by ring)
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt p h2
    have hprod := ((hsol.1 p hp).const_mul ξ).sub (hda2.mul (hsol.2.1 p hp))
    refine hprod.congr_deriv ?_
    have hap : (laminarDerivProfile Ω s p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hm₀.trans_le (ha_bdd p hp).1).ne'
    dsimp only [zp, zm, gm, a, ζ, c]
    rw [← hξ_sq]; push_cast; field_simp [hap]; ring
  -- Sup-norm `Z` of `(zp, zm)` on `[0, 1]` and uniform bound `G` on `gp, gm`.
  let zp_s : StripSlice :=
    ⟨fun x ↦ zp x.1, hzp_cont.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  let zm_s : StripSlice :=
    ⟨fun x ↦ zm x.1, hzm_cont.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  set Z : ℝ := max ‖zp_s‖ ‖zm_s‖
  have hZ_nn : 0 ≤ Z := le_trans (norm_nonneg _) (le_max_left _ _)
  have hz_le_Z : ∀ p ∈ Icc (0 : ℝ) 1, ‖zp p‖ ≤ Z ∧ ‖zm p‖ ≤ Z := fun p hp ↦
    ⟨(zp_s.norm_coe_le_norm ⟨p, hp⟩).trans (le_max_left _ _),
      (zm_s.norm_coe_le_norm ⟨p, hp⟩).trans (le_max_right _ _)⟩
  set G : ℝ := 2 * Mω * M₀ ^ 2 * Z + η * C_g * (‖n₁‖ + ‖m₂‖)
  have hG_nn : 0 ≤ G := by dsimp only [G, C_g]; positivity
  have hφ_hi : ∀ q ∈ Icc (0 : ℝ) 1, |φ q| ≤ Cφ ∧ |derivWithin φ (Icc (0 : ℝ) 1) q| ≤ Cφ :=
    fun q hq ↦ ⟨abs_le.mpr ⟨by nlinarith [(hφ_bdd q hq).1, hq.1], (hφ_bdd q hq).2.1⟩,
      abs_le.mpr ⟨by linarith [(hφ_bdd q hq).2.2.1, hcφ, hCφ], (hφ_bdd q hq).2.2.2⟩⟩
  have hc_le : ‖c‖ ≤ (Cφ / m₁) * (2 * η) * (‖n₁‖ + ‖m₂‖) := by
    have h1 := norm_stripProjCoeff_le (lam := lam) hm₁ hCφ_pos.le hφ_hi hM1_lo σ k n₁ m₂
    have h2 : ‖n₁‖ + ‖ζ‖ * ‖m₂‖ ≤ 2 * η * (‖n₁‖ + ‖m₂‖) := by
      have : ‖ζ‖ ≤ 2 * η := by rwa [← hξ_norm_eq]
      nlinarith [norm_nonneg n₁, norm_nonneg m₂]
    calc ‖c‖ ≤ (Cφ / m₁) * (‖n₁‖ + ‖ζ‖ * ‖m₂‖) := h1
      _ ≤ (Cφ / m₁) * (2 * η * (‖n₁‖ + ‖m₂‖)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hCφ_pos.le hm₁.le)
      _ = (Cφ / m₁) * (2 * η) * (‖n₁‖ + ‖m₂‖) := by ring
  have hg_le : ∀ q ∈ Icc (0 : ℝ) 1, ‖gp q‖ ≤ G ∧ ‖gm q‖ ≤ G := fun q hq ↦ by
    have haq : 0 < a q := hm₀.trans_le (ha_bdd q hq).1
    have haq_le : a q ≤ M₀ := (ha_bdd q hq).2
    have h1 : ‖((ω q * a q ^ 2 : ℝ) : ℂ) * (zp q - zm q)‖ ≤ 2 * Mω * M₀ ^ 2 * Z := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg (a q))]
      have hwa : |ω q| * a q ^ 2 ≤ Mω * M₀ ^ 2 :=
        mul_le_mul (hω_bdd q hq) (pow_le_pow_left₀ haq.le haq_le 2) (sq_nonneg _) hMω
      have hdiff : ‖zp q - zm q‖ ≤ 2 * Z := by
        linarith [norm_sub_le (zp q) (zm q), (hz_le_Z q hq).1, (hz_le_Z q hq).2]
      calc |ω q| * a q ^ 2 * ‖zp q - zm q‖ ≤ (Mω * M₀ ^ 2) * (2 * Z) :=
            mul_le_mul hwa hdiff (norm_nonneg _) (by positivity)
        _ = 2 * Mω * M₀ ^ 2 * Z := by ring
    have h2 : ‖ξ * ((a q ^ 3 : ℝ) : ℂ) * evalClamped n₁ q‖ ≤ 2 * η * M₀ ^ 3 * ‖n₁‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos haq 3)]
      have ha3 : a q ^ 3 ≤ M₀ ^ 3 := pow_le_pow_left₀ haq.le haq_le 3
      exact mul_le_mul (mul_le_mul hξ_le_2η ha3 (by positivity) (by positivity))
        (norm_evalClamped_le n₁ q) (norm_nonneg _) (by positivity)
    have h3 : ‖(Complex.I * ζ) * ((a q ^ 2 : ℝ) : ℂ) * evalClamped m₂ q‖ ≤
        2 * η * M₀ ^ 2 * ‖m₂‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, ← hξ_norm_eq,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (a q))]
      have ha2 : a q ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ haq.le haq_le 2
      exact mul_le_mul (mul_le_mul hξ_le_2η ha2 (sq_nonneg _) (by positivity))
        (norm_evalClamped_le m₂ q) (norm_nonneg _) (by positivity)
    have h4 : ‖c * ((a q * φ q : ℝ) : ℂ)‖ ≤ η * (2 * M₀ * Cφ ^ 2 / m₁) * (‖n₁‖ + ‖m₂‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos haq]
      have haφ : a q * |φ q| ≤ M₀ * Cφ :=
        mul_le_mul haq_le (hφ_hi q hq).1 (abs_nonneg _) hM₀.le
      calc ‖c‖ * (a q * |φ q|)
          ≤ ((Cφ / m₁) * (2 * η) * (‖n₁‖ + ‖m₂‖)) * (M₀ * Cφ) :=
            mul_le_mul hc_le haφ (by positivity) (by positivity)
        _ = η * (2 * M₀ * Cφ ^ 2 / m₁) * (‖n₁‖ + ‖m₂‖) := by ring
    have hsum_le : 2 * η * M₀ ^ 3 * ‖n₁‖ + 2 * η * M₀ ^ 2 * ‖m₂‖ +
        η * (2 * M₀ * Cφ ^ 2 / m₁) * (‖n₁‖ + ‖m₂‖) ≤ η * C_g * (‖n₁‖ + ‖m₂‖) := by
      have hdiff : η * C_g * (‖n₁‖ + ‖m₂‖) - (2 * η * M₀ ^ 3 * ‖n₁‖ + 2 * η * M₀ ^ 2 * ‖m₂‖ +
          η * (2 * M₀ * Cφ ^ 2 / m₁) * (‖n₁‖ + ‖m₂‖)) =
          2 * η * M₀ ^ 3 * ‖m₂‖ + 2 * η * M₀ ^ 2 * ‖n₁‖ := by
        dsimp only [C_g]; ring
      have hnn1 : 0 ≤ 2 * η * M₀ ^ 3 * ‖m₂‖ := by positivity
      have hnn2 : 0 ≤ 2 * η * M₀ ^ 2 * ‖n₁‖ := by positivity
      linarith
    constructor
    · dsimp only [gp]
      have t1 := norm_add_le
        (((ω q * a q ^ 2 : ℝ) : ℂ) * (zp q - zm q) -
          ξ * ((a q ^ 3 : ℝ) : ℂ) * evalClamped n₁ q -
          (Complex.I * ζ) * ((a q ^ 2 : ℝ) : ℂ) * evalClamped m₂ q)
        (c * ((a q * φ q : ℝ) : ℂ))
      have t2 := norm_sub_le
        (((ω q * a q ^ 2 : ℝ) : ℂ) * (zp q - zm q) -
          ξ * ((a q ^ 3 : ℝ) : ℂ) * evalClamped n₁ q)
        ((Complex.I * ζ) * ((a q ^ 2 : ℝ) : ℂ) * evalClamped m₂ q)
      have t3 := norm_sub_le
        (((ω q * a q ^ 2 : ℝ) : ℂ) * (zp q - zm q))
        (ξ * ((a q ^ 3 : ℝ) : ℂ) * evalClamped n₁ q)
      dsimp only [G]; linarith
    · dsimp only [gm]
      have t1 := norm_sub_le
        (-((ω q * a q ^ 2 : ℝ) : ℂ) * (zp q - zm q) -
          ξ * ((a q ^ 3 : ℝ) : ℂ) * evalClamped n₁ q +
          (Complex.I * ζ) * ((a q ^ 2 : ℝ) : ℂ) * evalClamped m₂ q)
        (c * ((a q * φ q : ℝ) : ℂ))
      have t2 := norm_add_le
        (-((ω q * a q ^ 2 : ℝ) : ℂ) * (zp q - zm q) -
          ξ * ((a q ^ 3 : ℝ) : ℂ) * evalClamped n₁ q)
        ((Complex.I * ζ) * ((a q ^ 2 : ℝ) : ℂ) * evalClamped m₂ q)
      have h1' : ‖-((ω q * a q ^ 2 : ℝ) : ℂ) * (zp q - zm q)‖ ≤ 2 * Mω * M₀ ^ 2 * Z := by
        rw [neg_mul, norm_neg]; exact h1
      have t3 := norm_sub_le
        (-((ω q * a q ^ 2 : ℝ) : ℂ) * (zp q - zm q))
        (ξ * ((a q ^ 3 : ℝ) : ℂ) * evalClamped n₁ q)
      dsimp only [G]; linarith
  -- Integrating factor bounds for `zp` and `zm`.
  have hzp_bd : ∀ p ∈ Icc (0 : ℝ) 1,
      ‖zp p‖ ≤ Real.exp (-(η * m₀) * (1 - p)) * ‖zp 1‖ + G * (η * m₀)⁻¹ :=
    riemann_upper_bound hΩ hs hm₀ hη_pos hG_nn (fun p hp ↦ (ha_bdd p hp).1) hξ_re
      hgp_cont hdzp (fun p hp ↦ (hg_le p hp).1)
  have hzm_bd : ∀ p ∈ Icc (0 : ℝ) 1,
      ‖zm p‖ ≤ Real.exp (-(η * m₀) * p) * ‖zm 0‖ + G * (η * m₀)⁻¹ :=
    riemann_lower_bound hΩ hs hm₀ hη_pos hG_nn (fun p hp ↦ (ha_bdd p hp).1) hξ_re
      hgm_cont hdzm (fun p hp ↦ (hg_le p hp).2)
  -- Close the boundary reflection loop using `u(0) = 0`, `w(1) = u(1)`, and `exp(-η m₀) ≤ 1/4`.
  have hbc0 : ‖zm 0‖ = ‖zp 0‖ := by
    simp only [zm, zp, hsol.2.2.1, mul_zero, zero_sub, zero_add, norm_neg]
  have hbc1 : ‖zp 1‖ ≤ 2 * ‖zm 1‖ := by
    have ha1_sq : a 1 ^ 2 ≤ M₀ ^ 2 :=
      pow_le_pow_left₀ (hm₀.trans_le (ha_bdd 1 (right_mem_Icc.mpr zero_le_one)).1).le
        (ha_bdd 1 (right_mem_Icc.mpr zero_le_one)).2 2
    have hnorm_a1 : ‖((a 1 ^ 2 : ℝ) : ℂ)‖ = a 1 ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hfac : ‖ξ + ((a 1 ^ 2 : ℝ) : ℂ)‖ ≤ 2 * ‖ξ - ((a 1 ^ 2 : ℝ) : ℂ)‖ := by
      have h1 : ‖ξ + ((a 1 ^ 2 : ℝ) : ℂ)‖ ≤ ‖ξ‖ + a 1 ^ 2 :=
        (norm_add_le ξ ((a 1 ^ 2 : ℝ) : ℂ)).trans_eq (by rw [hnorm_a1])
      have h2 : ‖ξ‖ - a 1 ^ 2 ≤ ‖ξ - ((a 1 ^ 2 : ℝ) : ℂ)‖ :=
        (by rw [hnorm_a1] : ‖ξ‖ - a 1 ^ 2 = ‖ξ‖ - ‖((a 1 ^ 2 : ℝ) : ℂ)‖).trans_le
          (norm_sub_norm_le ξ ((a 1 ^ 2 : ℝ) : ℂ))
      linarith
    have hp1 : zp 1 = (ξ + ((a 1 ^ 2 : ℝ) : ℂ)) * u 1 := by
      simp only [zp, hsol.2.2.2]; ring
    have hm1' : zm 1 = (ξ - ((a 1 ^ 2 : ℝ) : ℂ)) * u 1 := by
      simp only [zm, hsol.2.2.2]; ring
    rw [hp1, hm1', norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)).trans (by ring_nf; rfl)
  have hexp_quarter : Real.exp (-(η * m₀)) ≤ 1 / 4 := by
    have h3 : 3 ≤ η * m₀ := (div_le_iff₀ hm₀).mp hη_m0
    have h4 : 4 ≤ Real.exp (η * m₀) := by linarith [Real.add_one_le_exp (η * m₀)]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h4).trans (by norm_num)
  have hzp0 := hzp_bd 0 (left_mem_Icc.mpr zero_le_one)
  have hzm1 := hzm_bd 1 (right_mem_Icc.mpr zero_le_one)
  simp only [sub_zero, mul_one] at hzp0 hzm1
  have hGη_nn : 0 ≤ G * (η * m₀)⁻¹ :=
    mul_nonneg hG_nn (inv_nonneg.mpr (mul_pos hη_pos hm₀).le)
  have hzm1_tight : ‖zm 1‖ ≤ 2 * (G * (η * m₀)⁻¹) := by
    have hstep1 : ‖zp 0‖ ≤ (1 / 4) * (2 * ‖zm 1‖) + G * (η * m₀)⁻¹ := by
      have : Real.exp (-(η * m₀)) * ‖zp 1‖ ≤ (1 / 4) * (2 * ‖zm 1‖) :=
        mul_le_mul hexp_quarter hbc1 (norm_nonneg _) (by norm_num)
      linarith
    have hstep2 : ‖zm 1‖ ≤ (1 / 4) * ‖zp 0‖ + G * (η * m₀)⁻¹ := by
      rw [hbc0] at hzm1
      have : Real.exp (-(η * m₀)) * ‖zp 0‖ ≤ (1 / 4) * ‖zp 0‖ :=
        mul_le_mul_of_nonneg_right hexp_quarter (norm_nonneg _)
      linarith
    linarith [hstep1, hstep2, hGη_nn]
  have hzp1_le : ‖zp 1‖ ≤ 4 * (G * (η * m₀)⁻¹) := by linarith
  have hzm0_le : ‖zm 0‖ ≤ 2 * (G * (η * m₀)⁻¹) := by
    rw [hbc0]
    have : Real.exp (-(η * m₀)) * ‖zp 1‖ ≤ (1 / 4) * (4 * (G * (η * m₀)⁻¹)) :=
      mul_le_mul hexp_quarter hzp1_le (norm_nonneg _) (by norm_num)
    linarith [hzp0, this]
  have hZ_le_5 : Z ≤ 5 * (G * (η * m₀)⁻¹) := by
    have hB_nn : 0 ≤ 5 * (G * (η * m₀)⁻¹) := mul_nonneg (by norm_num) hGη_nn
    refine max_le ((ContinuousMap.norm_le _ hB_nn).mpr fun x ↦ ?_)
      ((ContinuousMap.norm_le _ hB_nn).mpr fun x ↦ ?_)
    · have h1 := hzp_bd x.1 x.2
      have harg : -(η * m₀) * (1 - x.1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hη_pos hm₀).le)
          (sub_nonneg.mpr x.2.2)
      have he1 : Real.exp (-(η * m₀) * (1 - x.1)) ≤ 1 := Real.exp_le_one_iff.mpr harg
      have h2 : Real.exp (-(η * m₀) * (1 - x.1)) * ‖zp 1‖ ≤ 4 * (G * (η * m₀)⁻¹) :=
        (mul_le_mul_of_nonneg_right he1 (norm_nonneg _)).trans (by linarith)
      exact h1.trans (by linarith)
    · have h1 := hzm_bd x.1 x.2
      have harg : -(η * m₀) * x.1 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hη_pos hm₀).le) x.2.1
      have he1 : Real.exp (-(η * m₀) * x.1) ≤ 1 := Real.exp_le_one_iff.mpr harg
      have h2 : Real.exp (-(η * m₀) * x.1) * ‖zm 0‖ ≤ 2 * (G * (η * m₀)⁻¹) :=
        (mul_le_mul_of_nonneg_right he1 (norm_nonneg _)).trans (by linarith)
      exact h1.trans (by linarith)
  have hZ_final : Z ≤ (12 * C_g / m₀) * (‖n₁‖ + ‖m₂‖) := by
    have h1 : 10 * Mω * M₀ ^ 2 * (η * m₀)⁻¹ ≤ 1 / 2 := by
      have h24 : 24 * Mω * M₀ ^ 2 ≤ η * m₀ := (div_le_iff₀ hm₀).mp hη_Mω
      have hnn : 0 ≤ Mω * M₀ ^ 2 := mul_nonneg hMω (sq_nonneg M₀)
      rw [mul_inv_le_iff₀ (mul_pos hη_pos hm₀)]
      linarith
    have hsplit : 5 * (G * (η * m₀)⁻¹) =
        (10 * Mω * M₀ ^ 2 * (η * m₀)⁻¹) * Z + 5 * ((C_g / m₀) * (‖n₁‖ + ‖m₂‖)) := by
      dsimp only [G]
      field_simp [hη_pos.ne', hm₀.ne']
      ring
    have hhalf : (10 * Mω * M₀ ^ 2 * (η * m₀)⁻¹) * Z ≤ (1 / 2) * Z :=
      mul_le_mul_of_nonneg_right h1 hZ_nn
    have hCg_nn : 0 ≤ C_g := by dsimp only [C_g]; positivity
    have hpos : 0 ≤ (C_g / m₀) * (‖n₁‖ + ‖m₂‖) := by positivity
    have h12 : (12 * C_g / m₀) * (‖n₁‖ + ‖m₂‖) = 12 * ((C_g / m₀) * (‖n₁‖ + ‖m₂‖)) := by ring
    linarith [hZ_le_5, hsplit, hhalf, hpos, h12]
  -- Recover `u` and `w` from `zp ± zm`.
  intro p hp
  have hu_Z : η * ‖u p‖ ≤ Z := by
    have hsum : (2 : ℂ) * (ξ * u p) = zp p + zm p := by dsimp only [zp, zm]; ring
    have hnorm : 2 * (‖ξ‖ * ‖u p‖) ≤ 2 * Z := by
      calc 2 * (‖ξ‖ * ‖u p‖) = ‖(2 : ℂ) * (ξ * u p)‖ := by rw [norm_mul, norm_mul]; norm_num
        _ = ‖zp p + zm p‖ := by rw [hsum]
        _ ≤ ‖zp p‖ + ‖zm p‖ := norm_add_le _ _
        _ ≤ 2 * Z := by linarith [(hz_le_Z p hp).1, (hz_le_Z p hp).2]
    have h1 : ‖ξ‖ * ‖u p‖ ≤ Z := by linarith
    exact (mul_le_mul_of_nonneg_right hξ_ge_η (norm_nonneg _)).trans h1
  have hw_Z : m₀ ^ 2 * ‖w p‖ ≤ Z := by
    have hdiff : (2 : ℂ) * (((a p ^ 2 : ℝ) : ℂ) * w p) = zp p - zm p := by
      dsimp only [zp, zm]; ring
    have hnorm : 2 * (a p ^ 2 * ‖w p‖) ≤ 2 * Z := by
      calc 2 * (a p ^ 2 * ‖w p‖) = ‖(2 : ℂ) * (((a p ^ 2 : ℝ) : ℂ) * w p)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg _)]; norm_num
        _ = ‖zp p - zm p‖ := by rw [hdiff]
        _ ≤ ‖zp p‖ + ‖zm p‖ := norm_sub_le _ _
        _ ≤ 2 * Z := by linarith [(hz_le_Z p hp).1, (hz_le_Z p hp).2]
    have h1 : a p ^ 2 * ‖w p‖ ≤ Z := by linarith
    have ha2 : m₀ ^ 2 ≤ a p ^ 2 := pow_le_pow_left₀ hm₀.le (ha_bdd p hp).1 2
    exact (mul_le_mul_of_nonneg_right ha2 (norm_nonneg _)).trans h1
  have hu_le_Z : ‖u p‖ ≤ Z := (le_mul_of_one_le_left (norm_nonneg (u p)) hη_ge1).trans hu_Z
  have hlk_u : lam * |k| * ‖u p‖ ≤ Z := by
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hlk_le : lam * |k| ≤ η := by
      simpa only [η, one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hpi (mul_nonneg hlam_pos.le (abs_nonneg k))
    exact (mul_le_mul_of_nonneg_right hlk_le (norm_nonneg _)).trans hu_Z
  have hw_le_Z : ‖w p‖ ≤ (1 / m₀ ^ 2) * Z := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hm₀)]
    linarith
  calc (1 + lam * |k|) * ‖u p‖ + ‖w p‖
      = ‖u p‖ + lam * |k| * ‖u p‖ + ‖w p‖ := by ring
    _ ≤ Z + Z + (1 / m₀ ^ 2) * Z := by linarith
    _ = (2 + 1 / m₀ ^ 2) * Z := by ring
    _ ≤ (2 + 1 / m₀ ^ 2) * ((12 * C_g / m₀) * (‖n₁‖ + ‖m₂‖)) :=
        mul_le_mul_of_nonneg_left hZ_final (by positivity)
    _ = C_hi * (‖n₁‖ + ‖m₂‖) := by dsimp only [C_hi]; ring

/-- Explicit uniform $L^\infty$ resolvent constant depending only on the uniform background
constants `(m₀, M₀, Mω, cφ, Cφ, m₁)`. -/
noncomputable def stripResolventConst (m₀ M₀ Mω cφ Cφ m₁ : ℝ) : ℝ :=
  let μstar := (cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)
  let C_tr := M₀ + 2 * M₀ ^ 4
  let θ := μstar / (2 * (C_tr + μstar))
  let C_u := Real.sqrt ((4 * M₀ ^ 3 / θ) * max (M₀ ^ 3 / θ) (2 * M₀ / μstar))
  let K₀ := max (max (4 * M₀ ^ 2) (3 / m₀)) (max (24 * Mω * M₀ ^ 2 / m₀) 1)
  let C_low := (1 + K₀ + (1 + (2 * K₀) ^ 2 / m₀)) * (C_u * (2 * K₀)) +
    2 * K₀ + (Cφ / m₁) * (2 * K₀) * (Cφ / m₀)
  let C_g := 2 * M₀ ^ 3 + 2 * M₀ ^ 2 + 2 * M₀ * Cφ ^ 2 / m₁
  let C_hi := (2 + 1 / m₀ ^ 2) * (12 * C_g / m₀)
  max C_low C_hi

lemma stripResolventConst_pos {m₀ M₀ Mω cφ Cφ m₁ : ℝ}
    (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁) :
    0 < stripResolventConst m₀ M₀ Mω cφ Cφ m₁ := by
  have hCφ_pos : 0 < Cφ := hcφ.trans_le hCφ
  unfold stripResolventConst
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  positivity

/-- Combined uniform $L^\infty$ resolvent bound across all horizontal frequencies $k \in \mathbb{R}$
and all shift parameters $\sigma \in [0, 3/2] \setminus \{1\}$. -/
theorem stripBvpSol_linf_bound {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ Mω cφ Cφ m₁ : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hm₀ : 0 < m₀) (hMω : 0 ≤ Mω) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀)
    (hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1,
      φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)
    {σ k : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10) (1 / 4))
    {n₁ m₂ : StripSlice} {u w : ℝ → ℂ}
    (hsol : IsStripBvpSol (vorticityPrimitive ω) s lam φ σ k n₁ m₂ u w) :
    ∀ p ∈ Icc (0 : ℝ) 1,
      (1 + lam * |k|) * ‖u p‖ + ‖w p‖ ≤
        stripResolventConst m₀ M₀ Mω cφ Cφ m₁ * (‖n₁‖ + ‖m₂‖) := by
  set K₀ := max (max (4 * M₀ ^ 2) (3 / m₀)) (max (24 * Mω * M₀ ^ 2 / m₀) 1)
  have hK₀ : 1 ≤ K₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  intro p hp
  by_cases hcase : 2 * Real.pi * lam * |k| ≤ K₀
  · have h := stripBvpSol_linf_low_freq (continuousOn_vorticityPrimitive_Icc hω) hs hm₀ hcφ hCφ
      hm₁ hK₀ ha_bdd hprinc hφ_bdd hM1_lo hσ hσ1 hlam_sq hcase hsol p hp
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h := stripBvpSol_linf_high_freq hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd
      hM1_lo hσ (hlam_sq.trans (min_le_right _ _)) (le_of_not_ge hcase) hsol p hp
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))


/-! ### Phragmén–Lindelöf Uniqueness Principle -/

/-- **Phragmén–Lindelöf uniqueness for $E'' \ge \kappa^2 E$**: any nonnegative $C^2$ function on
$\mathbb{R}$ satisfying $E'' \ge \kappa^2 E$, bounded on $[0, \infty)$, and growing at most like
$e^{\beta |x|}$ with $\beta < \kappa$ on $(-\infty, 0]$, vanishes identically. -/
theorem eq_zero_of_second_deriv_ge {E E' E'' : ℝ → ℝ} {κ β C : ℝ}
    (hκ : 0 < κ) (hβκ : β < κ)
    (hE_nn : ∀ x, 0 ≤ E x)
    (hd1 : ∀ x, HasDerivAt E (E' x) x)
    (hd2 : ∀ x, HasDerivAt E' (E'' x) x)
    (hineq : ∀ x, κ ^ 2 * E x ≤ E'' x)
    (hpos_bd : ∀ x, 0 ≤ x → E x ≤ C)
    (hneg_bd : ∀ x, x ≤ 0 → E x ≤ C * Real.exp (-β * x)) :
    ∀ x, E x = 0 := by
  intro x₀
  suffices hle : E x₀ ≤ 0 by exact le_antisymm hle (hE_nn x₀)
  by_contra hgt
  push Not at hgt
  set ε : ℝ := E x₀ / (2 * (Real.exp (κ * x₀) + Real.exp (-κ * x₀)))
  have hdenom_pos : 0 < Real.exp (κ * x₀) + Real.exp (-κ * x₀) := by positivity
  have hε : 0 < ε := div_pos hgt (by positivity)
  set G : ℝ → ℝ := fun x ↦ E x - ε * (Real.exp (κ * x) + Real.exp (-κ * x))
  set G' : ℝ → ℝ := fun x ↦ E' x - ε * (κ * Real.exp (κ * x) - κ * Real.exp (-κ * x))
  set G'' : ℝ → ℝ := fun x ↦ E'' x - ε * κ ^ 2 * (Real.exp (κ * x) + Real.exp (-κ * x))
  have hdG1 : ∀ x, HasDerivAt G (G' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp (κ * t)) (κ * Real.exp (κ * x)) x :=
      ((Real.hasDerivAt_exp (κ * x)).comp x ((hasDerivAt_id x).const_mul κ)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun t ↦ Real.exp (-κ * t)) (-κ * Real.exp (-κ * x)) x :=
      ((Real.hasDerivAt_exp (-κ * x)).comp x ((hasDerivAt_id x).const_mul (-κ))).congr_deriv
        (by ring)
    refine ((hd1 x).sub ((h1.add h2).const_mul ε)).congr_deriv ?_
    dsimp only [G']; ring
  have hdG2 : ∀ x, HasDerivAt G' (G'' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ κ * Real.exp (κ * t)) (κ ^ 2 * Real.exp (κ * x)) x := by
      have := ((Real.hasDerivAt_exp (κ * x)).comp x
        ((hasDerivAt_id x).const_mul κ)).const_mul κ
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t ↦ κ * Real.exp (-κ * t)) (-κ ^ 2 * Real.exp (-κ * x)) x := by
      have := ((Real.hasDerivAt_exp (-κ * x)).comp x
        ((hasDerivAt_id x).const_mul (-κ))).const_mul κ
      refine this.congr_deriv ?_; ring
    refine ((hd2 x).sub ((h1.sub h2).const_mul ε)).congr_deriv ?_
    dsimp only [G'']; ring
  have hGx₀ : 0 < G x₀ := by
    have hmul : ε * (Real.exp (κ * x₀) + Real.exp (-κ * x₀)) = E x₀ / 2 := by
      dsimp only [ε]; field_simp [hdenom_pos.ne']
    dsimp only [G]; linarith
  -- Choose `R > |x₀|` large enough that `G(R) ≤ 0` and `G(-R) ≤ 0`.
  set R : ℝ := max (|x₀| + 1) (max (C / (ε * κ)) (C / (ε * (κ - β))))
  have hR_gt : |x₀| < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_pos : 0 < R := (abs_nonneg x₀).trans_lt hR_gt
  have hGR : G R ≤ 0 := by
    have h1 : C / (ε * κ) ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : C ≤ ε * (κ * R) := by
      have := (div_le_iff₀ (mul_pos hε hκ)).mp h1; linarith
    have hexp : κ * R ≤ Real.exp (κ * R) := by linarith [Real.add_one_le_exp (κ * R)]
    have h3 : E R ≤ C := hpos_bd R hR_pos.le
    have h4 : 0 ≤ Real.exp (-κ * R) := Real.exp_nonneg _
    dsimp only [G]; nlinarith
  have hGnegR : G (-R) ≤ 0 := by
    have h1 : C / (ε * (κ - β)) ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : C ≤ ε * ((κ - β) * R) := by
      have := (div_le_iff₀ (mul_pos hε (sub_pos.mpr hβκ))).mp h1; linarith
    have hexp : (κ - β) * R ≤ Real.exp ((κ - β) * R) := by
      linarith [Real.add_one_le_exp ((κ - β) * R)]
    have h3 : E (-R) ≤ C * Real.exp (β * R) := by
      simpa [mul_neg, neg_mul] using hneg_bd (-R) (by linarith)
    have h4 : Real.exp (β * R) * Real.exp ((κ - β) * R) = Real.exp (κ * R) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : C * Real.exp (β * R) ≤ ε * Real.exp (κ * R) := by
      have hmul : C * Real.exp (β * R) ≤ (ε * Real.exp ((κ - β) * R)) * Real.exp (β * R) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_nonneg _)
      have hrearr : (ε * Real.exp ((κ - β) * R)) * Real.exp (β * R) = ε * Real.exp (κ * R) := by
        rw [mul_assoc, mul_comm (Real.exp ((κ - β) * R)), h4]
      linarith
    have h6 : 0 ≤ Real.exp (κ * (-R)) := Real.exp_nonneg _
    have h7 : -κ * (-R) = κ * R := by ring
    dsimp only [G]; rw [h7]; nlinarith
  -- Maximize `G` on the compact interval `[-R, R]`.
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hdG1 x).continuousAt
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -R ≤ R)) hG_cont.continuousOn
  have hx₀_mem : x₀ ∈ Icc (-R) R := by
    have := abs_lt.mp hR_gt; exact ⟨this.1.le, this.2.le⟩
  have hGc_pos : 0 < G c := hGx₀.trans_le (hc_max hx₀_mem)
  have hc_lt_R : c < R := lt_of_le_of_ne hc_mem.2 fun h ↦ by subst h; linarith
  have hc_gt_negR : -R < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by subst h; linarith
  have hc_localMax : IsLocalMax G c := hc_max.isLocalMax (Icc_mem_nhds hc_gt_negR hc_lt_R)
  have hG'c : G' c = 0 := hc_localMax.hasDerivAt_eq_zero (hdG1 c)
  have hG''c_pos : 0 < G'' c := by
    have h1 := hineq c
    dsimp only [G, G''] at hGc_pos ⊢
    nlinarith [sq_pos_of_pos hκ]
  -- Since `G'(c) = 0` and `G''(c) > 0`, `G'` is positive on `(c, c + δ)`, contradicting max.
  have hlim := (hdG2 c).tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (G' (c + t) - G' c) :=
    hlim.eventually (lt_mem_nhds hG''c_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁, hpos_slope⟩ := hev
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hc_localMax
  obtain ⟨δ₂, hδ₂, hmax_loc⟩ := hc_localMax
  set δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hle_max : G (c + δ) ≤ G c := hmax_loc (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _))
  obtain ⟨ξ, hξ_mem, hξ_mvt⟩ := exists_hasDerivAt_eq_slope G G' (by linarith : c < c + δ)
    hG_cont.continuousOn (fun x _ ↦ hdG1 x)
  have hξ_pos : 0 < G' ξ := by
    have ht_pos : 0 < ξ - c := sub_pos.mpr hξ_mem.1
    have ht_lt : dist (ξ - c) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      have : ξ - c < δ := by linarith [hξ_mem.2]
      exact this.trans ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _))
    have hpos := hpos_slope ht_lt ht_pos
    rw [hG'c, sub_zero, smul_eq_mul, add_sub_cancel] at hpos
    exact pos_of_mul_pos_right hpos (inv_nonneg.mpr ht_pos.le)
  have hslope_le : (G (c + δ) - G c) / (c + δ - c) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_max) (by linarith)
  linarith

end WaterWave
