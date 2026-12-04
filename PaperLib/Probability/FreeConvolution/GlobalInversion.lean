module

public import PaperLib.Probability.FreeConvolution.NevanlinnaDomain

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Global Inversion of the Nevanlinna Difference Function

This module develops the global inversion theory of the Nevanlinna difference function
`H(z) = a + b z - ∫ TauCeti.nevanlinnaKernel z s ∂ρ = a + b z + ∫ (1 + s z) / (z - s) ∂ρ`
on the inversion domain `Ω` and its closure `closure Ω` for `a ∈ ℝ`, `b > 0`, and a nonzero
finite Borel measure `ρ` on `ℝ`, following Belinschi–Bercovici (2005) and Huang–Wang (2022).
It builds on the domain and boundary-height API in
`PaperLib.Probability.FreeConvolution.NevanlinnaDomain` to establish the `2 b`-Lipschitz bound
and biholomorphic bijection `H : Ω → ℂ⁺`, the continuous global inverse
`ω : {z | 0 ≤ z.im} → closure Ω`, the strictly increasing boundary homeomorphism
`h(x) = H(x + i f(x))`, and divergence of `‖ω(z)‖` at infinity.

## Main declarations

* `ProbabilityTheory.norm_nevanlinnaDifference_sub_le`,
  `ProbabilityTheory.continuousOn_nevanlinnaDifference`,
  `ProbabilityTheory.re_nevanlinnaDifference_sub_div_pos`,
  `ProbabilityTheory.injOn_nevanlinnaDifference_closure`: global `2 b`-Lipschitz estimate,
  continuity, positive real difference quotient, and injectivity of `H` on `closure Ω`.
* `ProbabilityTheory.bijOn_nevanlinnaDifference_inversionDomain`,
  `ProbabilityTheory.bijOn_nevanlinnaDifference_closure`: bijectivity of `H` from `Ω` onto `ℂ⁺`
  and from `closure Ω` onto `{z : ℂ | 0 ≤ z.im}`.
* `ProbabilityTheory.inversionBoundaryMap`, `ProbabilityTheory.im_nevanlinnaDifference_boundary`,
  `ProbabilityTheory.nevanlinnaDifference_boundary_eq`,
  `ProbabilityTheory.continuous_inversionBoundaryMap`,
  `ProbabilityTheory.strictMono_inversionBoundaryMap`,
  `ProbabilityTheory.surjective_inversionBoundaryMap`,
  `ProbabilityTheory.inversionBoundaryHomeomorph`,
  `ProbabilityTheory.strictMono_inversionBoundaryHomeomorph_symm`: the boundary map
  `h(x) = H(x + i f(x))` as a strictly increasing homeomorphism `ℝ ≃ₜ ℝ`.
* `ProbabilityTheory.nevanlinnaGlobalInverse`,
  `ProbabilityTheory.nevanlinnaDifference_nevanlinnaGlobalInverse`,
  `ProbabilityTheory.nevanlinnaGlobalInverse_nevanlinnaDifference`,
  `ProbabilityTheory.bijOn_nevanlinnaGlobalInverse_closure`,
  `ProbabilityTheory.bijOn_nevanlinnaGlobalInverse_uhp`,
  `ProbabilityTheory.image_nevanlinnaGlobalInverse_ofReal`,
  `ProbabilityTheory.differentiableOn_nevanlinnaGlobalInverse`,
  `ProbabilityTheory.continuousOn_nevanlinnaGlobalInverse`,
  `ProbabilityTheory.div_le_norm_nevanlinnaGlobalInverse_sub`,
  `ProbabilityTheory.nevanlinnaGlobalInverse_inversionBoundaryMap`,
  `ProbabilityTheory.tendsto_norm_nevanlinnaGlobalInverse_atTop`: the continuous global inverse
  `ω`, its holomorphic and boundary bijection properties, lower Lipschitz bound, and growth at
  infinity.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Lipschitz Continuity, Difference Quotients, and Bijectivity on `Ω` -/

private lemma norm_ofReal_sub_sq (s : ℝ) (z : ℂ) :
    ‖(s : ℂ) - z‖ ^ 2 = (z.re - s) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, zero_sub]; ring

private lemma poissonIntegrand_nonneg (x y s : ℝ) :
    0 ≤ (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) := by positivity

private lemma poissonIntegrand_le (x y s : ℝ) {ε : ℝ} (hε : 0 < ε) (hy : ε ≤ |y|) :
    (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2) ≤ (1 + 2 * x ^ 2) / ε ^ 2 + 2 := by
  have h1 : 1 + s ^ 2 ≤ (1 + 2 * x ^ 2) + 2 * (x - s) ^ 2 := by nlinarith [sq_nonneg (2 * x - s)]
  have h2 : ε ^ 2 ≤ (x - s) ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (x - s), (sq_le_sq₀ hε.le (abs_nonneg y)).mpr hy, sq_abs y]
  rw [div_le_iff₀ (lt_of_lt_of_le (sq_pos_of_pos hε) h2)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 + 2 * x ^ 2) / ε ^ 2)
  rw [div_mul_cancel₀ _ (sq_pos_of_pos hε).ne'] at h3; nlinarith [sq_nonneg y]

private lemma integrable_poissonIntegrand (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Integrable (fun s : ℝ ↦ (1 + s ^ 2) / ((x - s) ^ 2 + y ^ 2)) ρ :=
  Integrable.of_bound
    (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
    ((1 + 2 * x ^ 2) / |y| ^ 2 + 2) (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonIntegrand_nonneg x y s)]
      exact poissonIntegrand_le x y s (abs_pos.mpr hy) le_rfl)

private lemma convex_uhp : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := by
  intro x hx y hy u v hu _ huv; change 0 < (u • x + v • y).im
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_add] at huv; rw [huv]; simpa using (show 0 < y.im from hy)
  · have := lt_of_le_of_ne hu (Ne.symm hu0)
    nlinarith [show 0 < x.im from hx, show 0 < y.im from hy]

private lemma bd_mem_cl (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) (x : ℝ) :
    (x : ℂ) + (inversionHeight b ρ x : ℂ) * I ∈ closure (inversionDomain a b ρ) := by
  rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq]; simp

private lemma mul_inv_le {w₁ w₂ a b : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂)
    (h14 : 1 ≤ 4 * w₁ * w₂) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b)⁻¹ ≤ w₁ * (a ^ 2)⁻¹ + w₂ * (b ^ 2)⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_mul, inv_zero]; positivity
  · by_cases hb0 : b = 0
    · subst hb0; rw [mul_zero, inv_zero]; positivity
    · simp_rw [← one_div]
      rw [div_le_iff₀ (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0))
        (lt_of_le_of_ne hb (Ne.symm hb0)))]; field_simp
      nlinarith [sq_nonneg (2 * w₁ * b - a), mul_le_mul_of_nonneg_left h14 (sq_nonneg a)]

private lemma meas_sing_zero {ρ : Measure ℝ} {x : ℝ}
    (hlt : singularNevanlinnaIntegral ρ x < ⊤) : ρ {x} = 0 := by
  by_contra hne; refine hlt.ne (eq_top_iff.mpr ?_); rw [singularNevanlinnaIntegral_def]
  have htop : ⊤ = (ENNReal.ofReal (1 + x ^ 2) / ENNReal.ofReal ((x - x) ^ 2)) * ρ {x} := by
    rw [sub_self, zero_pow two_ne_zero, ENNReal.ofReal_zero,
      ENNReal.div_zero (by simp [show (0 : ℝ) < 1 + x ^ 2 by positivity]), ENNReal.top_mul hne]
  rw [htop, ← setLIntegral_const ({x} : Set ℝ) _]
  exact (setLIntegral_congr_fun (measurableSet_singleton x) fun s hs => by
    rw [mem_singleton_iff.mp hs]).le.trans (setLIntegral_le_lintegral _ _)

private lemma closure_real_le (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) {z : ℂ} (hz : z ∈ closure (inversionDomain a b ρ))
    (hzim : ¬ 0 < z.im) :
    z.im = 0 ∧ singularNevanlinnaIntegral ρ z.re ≤ ENNReal.ofReal b := by
  rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq] at hz
  have hzim0 := le_antisymm (not_lt.mp hzim) ((inversionHeight_nonneg b ρ z.re).trans hz)
  have hfx0 := le_antisymm (hz.trans hzim0.le) (inversionHeight_nonneg b ρ z.re)
  refine ⟨hzim0, ?_⟩; by_contra hlt; push Not at hlt
  have hmem : z.re ∈ inversionPosSet b ρ := by rw [inversionPosSet_eq hb hρ]; exact hlt
  rw [mem_inversionPosSet_iff, hfx0] at hmem; exact lt_irrefl _ hmem

private lemma ae_ne_cl (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hb : 0 < b)
    (hρ : ρ ≠ 0) {z : ℂ} (hz : z ∈ closure (inversionDomain a b ρ)) :
    ∀ᵐ s : ℝ ∂ρ, (s : ℂ) ≠ z := by
  by_cases hzim : 0 < z.im
  · exact ae_of_all _ fun s hs => by
      have := congrArg Complex.im hs; simp only [Complex.ofReal_im] at this; linarith
  · obtain ⟨_, hg_le⟩ := closure_real_le a b hb hρ hz hzim
    have hae : ∀ᵐ s ∂ρ, s ≠ z.re := by
      rw [ae_iff]; convert meas_sing_zero (hg_le.trans_lt ENNReal.ofReal_lt_top) using 2
      ext s; simp
    exact hae.mono fun s hs hcs => hs (by simpa using congrArg Complex.re hcs)

private lemma int_inv_normSq (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hb : 0 < b)
    (hρ : ρ ≠ 0) {z : ℂ} (hz : z ∈ closure (inversionDomain a b ρ)) :
    Integrable (fun s : ℝ => (1 + s ^ 2) / ‖(s : ℂ) - z‖ ^ 2) ρ ∧
      ∫ s, (1 + s ^ 2) / ‖(s : ℂ) - z‖ ^ 2 ∂ρ ≤ b := by
  have hcl := hz; rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq] at hz
  simp_rw [norm_ofReal_sub_sq]
  by_cases hzim : 0 < z.im
  · refine ⟨integrable_poissonIntegrand ρ z.re hzim.ne', ?_⟩
    rw [← poissonNevanlinnaIntegral_def]
    rcases hz.eq_or_lt with heq | hlt
    · exact (poissonNevanlinnaIntegral_inversionHeight hb hρ
        (by rw [mem_inversionPosSet_iff, heq]; exact hzim)).le.trans' (by rw [← heq])
    · obtain ⟨t, hm, hl⟩ := exists_lt_of_csInf_lt (nonempty_inversionHeightSet hb ρ z.re)
        (by rwa [← inversionHeight_def])
      exact (antitoneOn_poissonNevanlinnaIntegral ρ z.re hm.1 hzim hl.le).trans hm.2.le
  · obtain ⟨hzim0, hg_le⟩ := closure_real_le a b hb hρ hcl hzim
    have hofReal : ∫⁻ s, ‖(1 + s ^ 2) / ((z.re - s) ^ 2 + z.im ^ 2)‖ₑ ∂ρ =
        singularNevanlinnaIntegral ρ z.re := by
      rw [singularNevanlinnaIntegral_def]
      refine lintegral_congr_ae ((ae_ne_cl a b hb hρ hcl).mono fun s hs => ?_)
      have hsx : z.re - s ≠ 0 := fun h0 => hs (Complex.ext (by simp; linarith) (by simp [hzim0]))
      simp only [hzim0, zero_pow two_ne_zero, add_zero]
      rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_div_of_pos (sq_pos_of_ne_zero hsx)]
    have hint : Integrable (fun s : ℝ => (1 + s ^ 2) / ((z.re - s) ^ 2 + z.im ^ 2)) ρ :=
      ⟨(by fun_prop : Measurable _).aestronglyMeasurable,
        by rw [HasFiniteIntegral, hofReal]; exact hg_le.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hb.le).mp ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun s => by positivity)]
    exact ((lintegral_congr fun s => (Real.eNorm_eq_ofReal (by positivity)).symm).trans
      hofReal).le.trans hg_le

private lemma int_kernel_cl (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hb : 0 < b)
    (hρ : ρ ≠ 0) {z : ℂ} (hz : z ∈ closure (inversionDomain a b ρ)) :
    Integrable (TauCeti.nevanlinnaKernel z) ρ := by
  by_cases hzim : 0 < z.im
  · exact TauCeti.integrable_nevanlinnaKernel hzim ρ
  · obtain ⟨hzim0, _⟩ := closure_real_le a b hb hρ hz hzim
    refine ((integrable_const (1 : ℝ)).add
      ((int_inv_normSq a b hb hρ hz).1.const_mul (1 + z.re ^ 2))).mono'
      (TauCeti.measurable_nevanlinnaKernel z).aestronglyMeasurable
      ((ae_ne_cl a b hb hρ hz).mono fun s _ => ?_)
    have hsq : ‖TauCeti.nevanlinnaKernel z s‖ ^ 2 ≤
        (1 + z.re ^ 2) * ((1 + s ^ 2) / ‖(s : ℂ) - z‖ ^ 2) := by
      rw [TauCeti.nevanlinnaKernel_def, norm_div, div_pow, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      conv_lhs => rw [show z = (z.re : ℂ) from Complex.ext rfl hzim0]
      rw [show (1 : ℂ) + (s : ℂ) * (z.re : ℂ) = ((1 + s * z.re : ℝ) : ℂ) by
          push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (s - z.re)]
    exact (by nlinarith [sq_nonneg (‖TauCeti.nevanlinnaKernel z s‖ - 1)] :
      ‖TauCeti.nevanlinnaKernel z s‖ ≤ 1 + ‖TauCeti.nevanlinnaKernel z s‖ ^ 2).trans
      (add_le_add le_rfl hsq)

private lemma H_sub_eq (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hb : 0 < b)
    (hρ : ρ ≠ 0) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closure (inversionDomain a b ρ))
    (hz₂ : z₂ ∈ closure (inversionDomain a b ρ)) :
    Integrable (fun s : ℝ =>
        ((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂))) ρ ∧
      nevanlinnaDifference a b ρ z₁ - nevanlinnaDifference a b ρ z₂ = (z₁ - z₂) *
        ((b : ℂ) -
          ∫ s, ((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂)) ∂ρ) := by
  refine ⟨(((int_inv_normSq a b hb hρ hz₁).1.const_mul (1 / 2 : ℝ)).add
      ((int_inv_normSq a b hb hρ hz₂).1.const_mul (1 / 2 : ℝ))).mono'
      (((Complex.measurable_ofReal.comp (by fun_prop)).div
        ((Complex.measurable_ofReal.sub measurable_const).mul
          (Complex.measurable_ofReal.sub measurable_const))).aestronglyMeasurable)
      (ae_of_all _ fun s => ?_), ?_⟩
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left (mul_inv_le (w₁ := 1 / 2) (w₂ := 1 / 2) (by positivity)
      (by positivity) (by norm_num)
      (norm_nonneg ((s : ℂ) - z₁)) (norm_nonneg ((s : ℂ) - z₂)))
      (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)).trans_eq ?_
    dsimp only [Pi.add_apply]; simp only [div_eq_mul_inv]; ring
  · have hker_eq :
        ∫ s, (TauCeti.nevanlinnaKernel z₁ s - TauCeti.nevanlinnaKernel z₂ s) ∂ρ =
        (z₁ - z₂) *
          ∫ s, ((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂)) ∂ρ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (((ae_ne_cl a b hb hρ hz₁).and (ae_ne_cl a b hb hρ hz₂)).mono
        fun s ⟨hs₁, hs₂⟩ => ?_)
      dsimp only; simp_rw [TauCeti.nevanlinnaKernel_def]
      push_cast; field_simp [sub_ne_zero.mpr hs₁, sub_ne_zero.mpr hs₂]; ring
    rw [nevanlinnaDifference_def, nevanlinnaDifference_def,
      show ((a : ℂ) + (b : ℂ) * z₁ - ∫ s, TauCeti.nevanlinnaKernel z₁ s ∂ρ) -
          ((a : ℂ) + (b : ℂ) * z₂ - ∫ s, TauCeti.nevanlinnaKernel z₂ s ∂ρ) =
        (b : ℂ) * (z₁ - z₂) - (∫ s, TauCeti.nevanlinnaKernel z₁ s ∂ρ -
          ∫ s, TauCeti.nevanlinnaKernel z₂ s ∂ρ) by ring,
      ← integral_sub (int_kernel_cl a b hb hρ hz₁) (int_kernel_cl a b hb hρ hz₂),
      hker_eq]; ring

private lemma norm_int_quot_le (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hb : 0 < b)
    (hρ : ρ ≠ 0) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closure (inversionDomain a b ρ))
    (hz₂ : z₂ ∈ closure (inversionDomain a b ρ))
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂)
    (h14 : 1 ≤ 4 * w₁ * w₂) :
    ‖∫ s, ((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂)) ∂ρ‖ ≤
      w₁ * (∫ s, (1 + s ^ 2) / ‖(s : ℂ) - z₁‖ ^ 2 ∂ρ) +
      w₂ * (∫ s, (1 + s ^ 2) / ‖(s : ℂ) - z₂‖ ^ 2 ∂ρ) := by
  obtain ⟨hint_g, _⟩ := H_sub_eq a b hb hρ hz₁ hz₂
  obtain ⟨hsq₁, _⟩ := int_inv_normSq a b hb hρ hz₁
  obtain ⟨hsq₂, _⟩ := int_inv_normSq a b hb hρ hz₂
  calc
    ‖∫ s, ((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂)) ∂ρ‖
        ≤ ∫ s,
          ‖((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂))‖ ∂ρ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s, (w₁ * ((1 + s ^ 2) / ‖(s : ℂ) - z₁‖ ^ 2) +
        w₂ * ((1 + s ^ 2) / ‖(s : ℂ) - z₂‖ ^ 2)) ∂ρ := by
      refine integral_mono hint_g.norm ((hsq₁.const_mul w₁).add (hsq₂.const_mul w₂))
        fun s => ?_
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left (mul_inv_le hw₁ hw₂ h14
        (norm_nonneg ((s : ℂ) - z₁)) (norm_nonneg ((s : ℂ) - z₂)))
        (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)).trans_eq ?_
      simp only [div_eq_mul_inv]; ring
    _ = w₁ * (∫ s, (1 + s ^ 2) / ‖(s : ℂ) - z₁‖ ^ 2 ∂ρ) +
        w₂ * (∫ s, (1 + s ^ 2) / ‖(s : ℂ) - z₂‖ ^ 2 ∂ρ) := by
      rw [integral_add (hsq₁.const_mul w₁) (hsq₂.const_mul w₂),
        integral_const_mul, integral_const_mul]

/-- Global `2 b`-Lipschitz bound on `closure (inversionDomain a b ρ)`:
`‖H(z₁) - H(z₂)‖ ≤ 2 * b * ‖z₁ - z₂‖`. -/
theorem norm_nevanlinnaDifference_sub_le (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ closure (inversionDomain a b ρ))
    (hz₂ : z₂ ∈ closure (inversionDomain a b ρ)) :
    ‖nevanlinnaDifference a b ρ z₁ - nevanlinnaDifference a b ρ z₂‖ ≤
      2 * b * ‖z₁ - z₂‖ := by
  have hle₁ := (int_inv_normSq a b hb hρ hz₁).2
  have hle₂ := (int_inv_normSq a b hb hρ hz₂).2
  have hnorm_int :
      ‖∫ s, ((1 + s ^ 2 : ℝ) : ℂ) /
          (((s : ℂ) - z₁) * ((s : ℂ) - z₂)) ∂ρ‖ ≤ b :=
    (norm_int_quot_le a b hb hρ hz₁ hz₂ (w₁ := 1 / 2) (w₂ := 1 / 2)
      (by positivity) (by positivity) (by norm_num)).trans (by linarith)
  have hfac :
      ‖(b : ℂ) -
          ∫ s, ((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂)) ∂ρ‖ ≤
        2 * b :=
    (norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg hb.le]; linarith)
  rw [(H_sub_eq a b hb hρ hz₁ hz₂).2, norm_mul]
  exact (mul_le_mul_of_nonneg_left hfac (norm_nonneg _)).trans_eq (by ring)

/-- Continuity of `nevanlinnaDifference a b ρ` on `closure (inversionDomain a b ρ)`. -/
theorem continuousOn_nevanlinnaDifference (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) :
    ContinuousOn (nevanlinnaDifference a b ρ) (closure (inversionDomain a b ρ)) := by
  rw [Metric.continuousOn_iff]; intro z hz ε hε
  refine ⟨ε / (2 * b), by positivity, fun w hw hdist => ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  exact (norm_nevanlinnaDifference_sub_le a b hb hρ hw hz).trans_lt
    ((mul_lt_mul_of_pos_left hdist (by positivity)).trans_eq (by field_simp))

/-- Strict positivity of the real part of `(H(z₁) - H(z₂)) / (z₁ - z₂)` for distinct points
`z₁ ≠ z₂` in `closure (inversionDomain a b ρ)`. -/
theorem re_nevanlinnaDifference_sub_div_pos (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ closure (inversionDomain a b ρ))
    (hz₂ : z₂ ∈ closure (inversionDomain a b ρ)) (hne : z₁ ≠ z₂) :
    0 <
      ((nevanlinnaDifference a b ρ z₁ - nevanlinnaDifference a b ρ z₂) /
        (z₁ - z₂)).re := by
  obtain ⟨hint_g, hsub⟩ := H_sub_eq a b hb hρ hz₁ hz₂
  obtain ⟨hsq₁, hle₁⟩ := int_inv_normSq a b hb hρ hz₁
  obtain ⟨hsq₂, hle₂⟩ := int_inv_normSq a b hb hρ hz₂
  rw [hsub, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne), Complex.sub_re, Complex.ofReal_re,
    show (∫ s, ((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂)) ∂ρ).re =
      ∫ s, (((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂))).re ∂ρ by
      simpa using (Complex.reCLM.integral_comp_comm hint_g).symm]
  have hint_re : Integrable (fun s : ℝ =>
      (((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂))).re) ρ := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hint_g
  have hint_avg : Integrable (fun s : ℝ => (1 / 2 : ℝ) *
      ((1 + s ^ 2) / ‖(s : ℂ) - z₁‖ ^ 2 + (1 + s ^ 2) / ‖(s : ℂ) - z₂‖ ^ 2)) ρ :=
    (hsq₁.add hsq₂).const_mul (1 / 2 : ℝ)
  have havg_le : ∫ s, (1 / 2 : ℝ) * ((1 + s ^ 2) / ‖(s : ℂ) - z₁‖ ^ 2 +
      (1 + s ^ 2) / ‖(s : ℂ) - z₂‖ ^ 2) ∂ρ ≤ b := by
    rw [integral_const_mul, integral_add hsq₁ hsq₂]; linarith
  have hc_pos : 0 < (z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2 := by
    by_contra h0; push Not at h0
    have hz1_im : 0 ≤ z₁.im := (inversionHeight_nonneg b ρ z₁.re).trans
      (by rw [closure_inversionDomain_eq a b hb hρ] at hz₁; exact hz₁)
    have hz2_im : 0 ≤ z₂.im := (inversionHeight_nonneg b ρ z₂.re).trans
      (by rw [closure_inversionDomain_eq a b hb hρ] at hz₂; exact hz₂)
    have hsum0 : z₁.im + z₂.im = 0 := by
      nlinarith [sq_nonneg (z₁.re - z₂.re), sq_nonneg (z₁.im + z₂.im)]
    exact hne (Complex.ext (by nlinarith [sq_nonneg (z₁.re - z₂.re)]) (by linarith))
  have hae_pos : ∀ᵐ s : ℝ ∂ρ,
      0 < (1 / 2 : ℝ) * ((1 + s ^ 2) / ‖(s : ℂ) - z₁‖ ^ 2 +
          (1 + s ^ 2) / ‖(s : ℂ) - z₂‖ ^ 2) -
        (((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂))).re :=
    ((ae_ne_cl a b hb hρ hz₁).and (ae_ne_cl a b hb hρ hz₂)).mono
      fun s ⟨hs₁, hs₂⟩ => by
      have hn1 : 0 < (z₁.re - s) ^ 2 + z₁.im ^ 2 := by
        rw [← norm_ofReal_sub_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hs₁))
      have hn2 : 0 < (z₂.re - s) ^ 2 + z₂.im ^ 2 := by
        rw [← norm_ofReal_sub_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hs₂))
      have hre_id : (((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂))).re =
          (1 + s ^ 2) * (((s - z₁.re) * (s - z₂.re) - z₁.im * z₂.im) /
            (‖(s : ℂ) - z₁‖ ^ 2 * ‖(s : ℂ) - z₂‖ ^ 2)) := by
        rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_mul,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        simp only [Complex.mul_re, sub_re, sub_im, ofReal_re, ofReal_im, zero_sub]; ring
      have hsub_id : (1 / 2 : ℝ) * ((1 + s ^ 2) / ((z₁.re - s) ^ 2 + z₁.im ^ 2) +
            (1 + s ^ 2) / ((z₂.re - s) ^ 2 + z₂.im ^ 2)) -
          (1 + s ^ 2) * (((s - z₁.re) * (s - z₂.re) - z₁.im * z₂.im) /
            (((z₁.re - s) ^ 2 + z₁.im ^ 2) * ((z₂.re - s) ^ 2 + z₂.im ^ 2))) =
          (1 + s ^ 2) * ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2) /
            (2 * ((z₁.re - s) ^ 2 + z₁.im ^ 2) * ((z₂.re - s) ^ 2 + z₂.im ^ 2)) := by
        field_simp [hn1.ne', hn2.ne']; ring
      rw [hre_id, norm_ofReal_sub_sq s z₁, norm_ofReal_sub_sq s z₂, hsub_id]; positivity
  have hsupp_pos : 0 < ρ (Function.support fun s : ℝ => (1 / 2 : ℝ) *
      ((1 + s ^ 2) / ‖(s : ℂ) - z₁‖ ^ 2 + (1 + s ^ 2) / ‖(s : ℂ) - z₂‖ ^ 2) -
      (((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂))).re) := by
    have hsupp_ae : (Function.support fun s : ℝ => (1 / 2 : ℝ) *
        ((1 + s ^ 2) / ‖(s : ℂ) - z₁‖ ^ 2 + (1 + s ^ 2) / ‖(s : ℂ) - z₂‖ ^ 2) -
        (((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂))).re) =ᵐ[ρ] univ :=
      Filter.eventuallyEqSet_univ.mpr (hae_pos.mono fun s hs => ne_of_gt hs)
    rw [measure_congr hsupp_ae, Measure.measure_univ_pos]; exact hρ
  have hdiff_pos := (integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h => h.le)
    (hint_avg.sub hint_re)).mpr hsupp_pos
  have hdiff_eq : ∫ s : ℝ, ((1 / 2 : ℝ) * ((1 + s ^ 2) / ‖(s : ℂ) - z₁‖ ^ 2 +
      (1 + s ^ 2) / ‖(s : ℂ) - z₂‖ ^ 2) - (((1 + s ^ 2 : ℝ) : ℂ) /
        (((s : ℂ) - z₁) * ((s : ℂ) - z₂))).re) ∂ρ =
      (∫ s, (1 / 2 : ℝ) * ((1 + s ^ 2) / ‖(s : ℂ) - z₁‖ ^ 2 +
        (1 + s ^ 2) / ‖(s : ℂ) - z₂‖ ^ 2) ∂ρ) -
      ∫ s, (((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z₁) * ((s : ℂ) - z₂))).re ∂ρ :=
    integral_sub hint_avg hint_re
  linarith

/-- Injectivity of `nevanlinnaDifference a b ρ` on `closure (inversionDomain a b ρ)`. -/
theorem injOn_nevanlinnaDifference_closure (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) :
    InjOn (nevanlinnaDifference a b ρ) (closure (inversionDomain a b ρ)) := by
  intro z₁ hz₁ z₂ hz₂ heq; by_contra hne
  have hpos := re_nevanlinnaDifference_sub_div_pos a b hb hρ hz₁ hz₂ hne
  rw [heq, sub_self, zero_div, Complex.zero_re] at hpos; exact lt_irrefl _ hpos

private lemma exists_poisson_quarter {b : ℝ} (hb : 0 < b) (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] :
    ∃ Y : ℝ, 0 < Y ∧ poissonNevanlinnaIntegral ρ 0 Y ≤ b / 4 :=
  ((eventually_gt_atTop (0 : ℝ)).and ((tendsto_poissonNevanlinnaIntegral_atTop ρ 0).eventually
    (Iic_mem_nhds (by linarith : (0 : ℝ) < b / 4)))).exists

private lemma coercive_H (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hb : 0 < b)
    {Y : ℝ} (hY_pos : 0 < Y) (hY : poissonNevanlinnaIntegral ρ 0 Y ≤ b / 4) :
    ∀ z ∈ closure (inversionDomain a b ρ),
      (b / 2) * ‖z - (Y : ℂ) * I‖ ≤
        ‖nevanlinnaDifference a b ρ z - nevanlinnaDifference a b ρ ((Y : ℂ) * I)‖ := by
  by_cases hρ : ρ = 0
  · intro z _
    have hH : ∀ u : ℂ, nevanlinnaDifference a b 0 u = (a : ℂ) + (b : ℂ) * u := fun u => by
      simp [nevanlinnaDifference_def]
    rw [hρ, hH, hH, show ((a : ℂ) + (b : ℂ) * z) - ((a : ℂ) + (b : ℂ) * ((Y : ℂ) * I)) =
        (b : ℂ) * (z - (Y : ℂ) * I) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hb.le]; nlinarith [norm_nonneg (z - (Y : ℂ) * I)]
  · intro z hz
    have hY_mem : (Y : ℂ) * I ∈ closure (inversionDomain a b ρ) := by
      refine subset_closure (mem_inversionDomain_iff.mpr ⟨by simpa using hY_pos, ?_⟩)
      rw [show (Y : ℂ) * I = ((0 : ℝ) : ℂ) + (Y : ℂ) * I by simp,
        im_nevanlinnaDifference a b ρ 0 hY_pos]; exact mul_pos hY_pos (by linarith)
    have hle₁ := (int_inv_normSq a b hb hρ hz).2
    have hle₂ : ∫ s, (1 + s ^ 2) / ‖(s : ℂ) - (Y : ℂ) * I‖ ^ 2 ∂ρ ≤ b / 4 := by
      rwa [show ∫ s, (1 + s ^ 2) / ‖(s : ℂ) - (Y : ℂ) * I‖ ^ 2 ∂ρ =
          poissonNevanlinnaIntegral ρ 0 Y by
        rw [poissonNevanlinnaIntegral_def]; congr 1; ext s; rw [norm_ofReal_sub_sq]; simp]
    have hnorm_int : ‖∫ s, ((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z) *
        ((s : ℂ) - (Y : ℂ) * I)) ∂ρ‖ ≤ b / 2 :=
      (norm_int_quot_le a b hb hρ hz hY_mem (w₁ := 1 / 4) (w₂ := 1)
        (by positivity) (by positivity) (by norm_num)).trans (by linarith)
    have htri := norm_sub_norm_le (b : ℂ)
      (∫ s, ((1 + s ^ 2 : ℝ) : ℂ) / (((s : ℂ) - z) * ((s : ℂ) - (Y : ℂ) * I)) ∂ρ)
    rw [Complex.norm_real, Real.norm_of_nonneg hb.le] at htri
    rw [(H_sub_eq a b hb hρ hz hY_mem).2, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

private lemma norm_sub_lt_of_im_neg {u v : ℂ} (hu : u.im < 0) (hv : v.im < 0) :
    ‖u - v‖ < ‖u‖ + ‖v‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity)]
  have hu2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hv2 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have huv2 : ‖u - v‖ ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im]; ring
  have hstrict : -(u.re * v.re + u.im * v.im) < ‖u‖ * ‖v‖ := by
    by_contra hle; push Not at hle
    have hsq : (‖u‖ * ‖v‖) ^ 2 ≤ (u.re * v.re + u.im * v.im) ^ 2 := by
      have h1 := (sq_le_sq₀ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
        ((mul_nonneg (norm_nonneg u) (norm_nonneg v)).trans hle)).mpr hle
      rwa [neg_sq] at h1
    rw [mul_pow, hu2, hv2] at hsq
    have hzero : u.re * v.im = u.im * v.re := by nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
    have huv_re : u.re * v.re < 0 := by
      linarith [mul_nonneg (norm_nonneg u) (norm_nonneg v), mul_pos_of_neg_of_neg hu hv]
    have hneg := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hu hv) huv_re
    nlinarith [sq_nonneg (u.im * v.re)]
  nlinarith

private lemma exists_H_eq_cpt (a b : ℝ) {σ : Measure ℝ} [IsFiniteMeasure σ] (hb : 0 < b)
    {L : ℝ} (hL : 0 ≤ L) (hsupp : σ ((Icc (-L) L)ᶜ) = 0)
    {w : ℂ} (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ∃ z ∈ UpperHalfPlane.upperHalfPlaneSet, nevanlinnaDifference a b σ z = w := by
  have hw_im : 0 < w.im := hw
  set ε := w.im / (2 * b); have hε : 0 < ε := by positivity
  set M := |a| + 2 * (L + 1) * σ.real univ; have hM : 0 ≤ M := by positivity
  set Y := max (2 * ε + 1) (max ((M + ‖w‖ + 1) ^ 2 / (b ^ 2 * ε) + 1)
    (max ((w.re / b) ^ 2 / (2 * ε) + 2 * ε + 1) ((2 * L + 2) ^ 2 / ε + 1)))
  have hY1 : 2 * ε + 1 ≤ Y := le_max_left _ _
  have hY2 : (M + ‖w‖ + 1) ^ 2 / (b ^ 2 * ε) + 1 ≤ Y :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hY3 : (w.re / b) ^ 2 / (2 * ε) + 2 * ε + 1 ≤ Y :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hY4 : (2 * L + 2) ^ 2 / ε + 1 ≤ Y :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set R := Y - ε; have hR : 0 < R := by linarith
  have hball_uhp : closedBall ((Y : ℂ) * I) R ⊆ UpperHalfPlane.upperHalfPlaneSet :=
    fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      have him : |z.im - Y| ≤ ‖z - (Y : ℂ) * I‖ := by
        simpa [sub_im] using abs_im_le_norm (z - (Y : ℂ) * I)
      change 0 < z.im; dsimp only [R] at hz; linarith [(abs_le.mp (him.trans hz)).1]
  let f : ℂ → ℂ := fun z => (b : ℂ) * z - w
  let g : ℂ → ℂ := fun z => nevanlinnaDifference a b σ z - w
  have hs : ∀ z ∈ sphere ((Y : ℂ) * I) R, ‖f z - g z‖ < ‖f z‖ + ‖g z‖ :=
    fun z hz => by
      have hz_uhp := hball_uhp (sphere_subset_closedBall hz); rw [mem_sphere_iff_norm] at hz
      by_cases hzim : z.im ≤ 3 / 2 * ε
      · have h34 : b * (3 / 2 * ε) = 3 / 4 * w.im := by dsimp only [ε]; field_simp; ring
        have hHim : (nevanlinnaDifference a b σ z).im ≤ b * z.im := by
          conv_lhs => rw [← Complex.re_add_im z, im_nevanlinnaDifference a b σ z.re hz_uhp]
          have hpos_int : 0 ≤ poissonNevanlinnaIntegral σ z.re z.im := by
            rw [poissonNevanlinnaIntegral_def]
            exact integral_nonneg fun s => poissonIntegrand_nonneg z.re z.im s
          nlinarith [show (0 : ℝ) < z.im from hz_uhp]
        exact norm_sub_lt_of_im_neg (by dsimp only [f]; simp [sub_im, mul_im]; nlinarith)
          (by dsimp only [g]; rw [sub_im]; nlinarith)
      · push Not at hzim
        have hnorm_sq : ‖z‖ ^ 2 = 2 * Y * (z.im - ε) + ε ^ 2 := by
          have h1 : ‖z - (Y : ℂ) * I‖ ^ 2 = R ^ 2 := by rw [hz]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im] at h1
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
            mul_one, R] at h1 ⊢; nlinarith
        have hnorm_gt : Y * ε < ‖z‖ ^ 2 := by nlinarith [sq_nonneg ε]
        have hnorm_ge_L : 2 * L + 2 ≤ ‖z‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
          (((div_le_iff₀ hε).mp (by linarith)).trans hnorm_gt.le)
        have hzpos : 0 < ‖z‖ := by linarith
        have hdiff_le : ‖f z - g z‖ ≤ M := by
          rw [show f z - g z = -(a : ℂ) + ∫ s, TauCeti.nevanlinnaKernel z s ∂σ by
            dsimp only [f, g]; rw [nevanlinnaDifference_def]; ring]
          have hint_le : ‖∫ s, TauCeti.nevanlinnaKernel z s ∂σ‖ ≤
              2 * (L + 1) * σ.real univ :=
            (norm_integral_le_integral_norm _).trans ((integral_mono_ae
              (TauCeti.integrable_nevanlinnaKernel hz_uhp σ).norm
              (integrable_const (2 * (L + 1)))
              ((by rw [ae_iff]; convert hsupp using 2 : ∀ᵐ s ∂σ, s ∈ Icc (-L) L).mono
                fun s hs => by
                have hs_abs := abs_le.mpr ⟨hs.1, hs.2⟩
                have h1 := norm_sub_norm_le z (s : ℂ)
                rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h1
                have hnum : ‖(1 : ℂ) + (s : ℂ) * z‖ ≤ (L + 1) * ‖z‖ :=
                  (norm_add_le _ _).trans (by
                    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                    nlinarith [norm_nonneg z])
                have hden : ‖z‖ / 2 ≤ ‖(s : ℂ) - z‖ := by linarith
                dsimp only; rw [TauCeti.nevanlinnaKernel_def, norm_div]
                exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
                  (by field_simp [hzpos.ne']))).trans_eq (by rw [integral_const, smul_eq_mul,
                    mul_comm]))
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; dsimp only [M]; linarith
        have hlt_fz : M < ‖f z‖ := by
          have h2 : (M + ‖w‖ + 1) ^ 2 < b ^ 2 * (Y * ε) := by
            rw [show b ^ 2 * (Y * ε) = Y * (b ^ 2 * ε) by ring, ← div_lt_iff₀ (by positivity)]
            linarith
          have h3 := mul_lt_mul_of_pos_left hnorm_gt (sq_pos_of_pos hb); rw [← mul_pow] at h3
          have h1 : (M + ‖w‖) ^ 2 < (M + ‖w‖ + 1) ^ 2 := by nlinarith [norm_nonneg w]
          have hbz :=
            (sq_lt_sq₀ (by positivity) (by positivity)).mp (lt_trans h1 (lt_trans h2 h3))
          have htri := norm_sub_norm_le ((b : ℂ) * z) w
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le] at htri
          dsimp only [f]; linarith
        exact hdiff_le.trans_lt (lt_of_lt_of_le hlt_fz (le_add_of_nonneg_right (norm_nonneg _)))
  obtain ⟨z, hz_ball, hz_eq⟩ := (TauCeti.rouche_symm_exists_eq_zero_iff
    (((analyticOnNhd_const.mul analyticOnNhd_id).sub analyticOnNhd_const).mono (subset_univ _))
    ((((differentiableOn_nevanlinnaDifference a b σ).sub (differentiableOn_const w)).analyticOnNhd
      UpperHalfPlane.isOpen_upperHalfPlaneSet).mono hball_uhp) hs).mp
    ⟨w / (b : ℂ), by
      rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hR.le,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, sub_im, div_ofReal_re, div_ofReal_im, mul_re, mul_im, ofReal_re,
        ofReal_im, I_re, I_im, mul_zero, sub_zero, mul_one]
      rw [show w.im / b = 2 * ε by dsimp only [ε]; field_simp]
      have hbd := (div_lt_iff₀ (by positivity)).mp
        (by linarith : (w.re / b) ^ 2 / (2 * ε) < Y - 2 * ε)
      nlinarith, by dsimp; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne'), sub_self]⟩
  exact ⟨z, hball_uhp (ball_subset_closedBall hz_ball), sub_eq_zero.mp hz_eq⟩

private lemma montel_seq_exists (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) {N : ℕ} (hN : ρ (Icc (-(N : ℝ)) N) ≠ 0) :
    let L : ℕ → ℝ := fun n => (N : ℝ) + n
    let ρn : ℕ → Measure ℝ := fun n => ρ.restrict (Icc (-L n) (L n))
    let Hn : ℕ → ℂ → ℂ := fun n => nevanlinnaDifference a b (ρn n)
    let Ωn : ℕ → Set ℂ := fun n => inversionDomain a b (ρn n)
    let ωn : ℕ → ℂ → ℂ := fun n => Function.invFunOn (Hn n) (Ωn n)
    ∃ (φ : ℕ → ℕ) (ω : ℂ → ℂ), StrictMono φ ∧
      DifferentiableOn ℂ ω UpperHalfPlane.upperHalfPlaneSet ∧
      TendstoLocallyUniformlyOn (fun k => ωn (φ k)) ω atTop UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ n, MapsTo (ωn n) UpperHalfPlane.upperHalfPlaneSet (Ωn n)) ∧
      (∀ n, ∀ u ∈ UpperHalfPlane.upperHalfPlaneSet, Hn n (ωn n u) = u) ∧
      (∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, ω w ∈ UpperHalfPlane.upperHalfPlaneSet) := by
  intro L ρn Hn Ωn ωn
  have hρn_fin : ∀ n, IsFiniteMeasure (ρn n) := fun _ => inferInstance
  have hρn_ne : ∀ n, ρn n ≠ 0 := fun n h0 => hN <| by
    have h1 : ρn n (Icc (-(N : ℝ)) N) = 0 := by simp [h0]
    have hsub : Icc (-(N : ℝ)) N ⊆ Icc (-L n) (L n) := fun x hx =>
      ⟨by simp only [L]; linarith [hx.1], by simp only [L]; linarith [hx.2]⟩
    rwa [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub] at h1
  have hρn_supp : ∀ n, ρn n ((Icc (-L n) (L n))ᶜ) = 0 := fun n => by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  obtain ⟨Y, hY_pos, hY_le⟩ := exists_poisson_quarter hb ρ
  have hYn_le : ∀ n, poissonNevanlinnaIntegral (ρn n) 0 Y ≤ b / 4 := fun n => by
    rw [poissonNevanlinnaIntegral_def]
    refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun s =>
      poissonIntegrand_nonneg 0 Y s) (integrable_poissonIntegrand ρ 0 hY_pos.ne')).trans ?_
    rwa [← poissonNevanlinnaIntegral_def]
  have hHn_bij : ∀ n, BijOn (Hn n) (Ωn n) UpperHalfPlane.upperHalfPlaneSet := fun n =>
    ⟨fun z hz => (mem_inversionDomain_iff.mp hz).2,
      (injOn_nevanlinnaDifference_closure a b hb (hρn_ne n)).mono subset_closure, fun u hu => by
        obtain ⟨z, hz_uhp, hz_eq⟩ := exists_H_eq_cpt a b hb (by dsimp only [L]; positivity)
          (hρn_supp n) hu
        exact ⟨z, mem_inversionDomain_iff.mpr ⟨hz_uhp, by rwa [hz_eq]⟩, hz_eq⟩⟩
  have hωn_maps : ∀ n, MapsTo (ωn n) UpperHalfPlane.upperHalfPlaneSet (Ωn n) :=
    fun n u hu => by
      rw [← (hHn_bij n).image_eq] at hu; exact Function.invFunOn_mem hu
  have hωn_right : ∀ n, ∀ u ∈ UpperHalfPlane.upperHalfPlaneSet, Hn n (ωn n u) = u :=
    fun n u hu => by rw [← (hHn_bij n).image_eq] at hu; exact Function.invFunOn_eq hu
  have hωn_diff : ∀ n, DifferentiableOn ℂ (ωn n) UpperHalfPlane.upperHalfPlaneSet :=
    fun n => by
      have hinv := (differentiableOn_nevanlinnaDifference a b (ρn n) |>.mono fun _ hz =>
        (mem_inversionDomain_iff.mp hz).1).invFunOn (isOpen_inversionDomain a b hb (hρn_ne n))
        (hHn_bij n).injOn
      rwa [(hHn_bij n).image_eq] at hinv
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n, ‖Hn n ((Y : ℂ) * I)‖ ≤ C := by
    have hY_uhp : (Y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hY_pos
    set K₀ := (‖(Y : ℂ) * I + I‖ + ‖(Y : ℂ) * I - I‖) /
      (‖(Y : ℂ) * I + I‖ - ‖(Y : ℂ) * I - I‖)
    have hlt : ‖(Y : ℂ) * I - I‖ < ‖(Y : ℂ) * I + I‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
        (by rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
            simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
              ofReal_re, ofReal_im, I_re, I_im]; nlinarith)
    have hK₀ : 0 ≤ K₀ := div_nonneg (by positivity) (sub_nonneg.mpr hlt.le)
    refine ⟨‖(a : ℂ) + (b : ℂ) * ((Y : ℂ) * I)‖ + ρ.real univ * K₀, fun n => ?_⟩
    dsimp only [Hn]; rw [nevanlinnaDifference_def]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    have hbd := integral_mono_of_nonneg (μ := ρn n) (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_const _) (ae_of_all _ fun s => TauCeti.norm_nevanlinnaKernel_le hY_uhp s)
    rw [integral_const, smul_eq_mul] at hbd
    exact (norm_integral_le_integral_norm _).trans (hbd.trans (mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono (measure_ne_top ρ univ) (Measure.restrict_le_self univ)) hK₀))
  have hωn_locbd : TauCeti.IsLocallyBoundedOn ωn UpperHalfPlane.upperHalfPlaneSet := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K hK_sub hK_cpt
    obtain ⟨M, hM⟩ := hK_cpt.isBounded.exists_norm_le
    refine ⟨Y + 2 / b * (M + C), fun n u hu => ?_⟩
    have hcoerc := coercive_H a b hb (ρ := ρn n) hY_pos (hYn_le n) (ωn n u)
      (subset_closure (hωn_maps n (hK_sub hu)))
    change (b / 2) * ‖ωn n u - (Y : ℂ) * I‖ ≤
      ‖Hn n (ωn n u) - Hn n ((Y : ℂ) * I)‖ at hcoerc
    rw [hωn_right n u (hK_sub hu)] at hcoerc
    have h1 : ‖ωn n u - (Y : ℂ) * I‖ ≤ 2 / b * (M + C) := by
      have h2 := (norm_sub_le u (Hn n ((Y : ℂ) * I))).trans (add_le_add (hM u hu) (hC n))
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]; linarith
    have h3 := norm_add_le (ωn n u - (Y : ℂ) * I) ((Y : ℂ) * I)
    rw [sub_add_cancel, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hY_pos.le] at h3; linarith
  obtain ⟨φ, ω, hφ, hω_diff, hω_lim⟩ :=
    TauCeti.montel UpperHalfPlane.isOpen_upperHalfPlaneSet hωn_diff hωn_locbd
  refine ⟨φ, ω, hφ, hω_diff, hω_lim, hωn_maps, hωn_right, fun w hw => ?_⟩
  have him_nn : ∀ u ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (ω u).im := fun u hu =>
    ge_of_tendsto (Complex.continuous_im.tendsto _ |>.comp (hω_lim.tendsto_at hu))
      (Eventually.of_forall fun k => (mem_inversionDomain_iff.mp (hωn_maps (φ k) hu)).1.le)
  rcases (him_nn w hw).eq_or_lt with him0 | him_pos
  · exfalso
    have hmax : EqOn (fun z => cexp (I * ω z)) (Function.const ℂ (cexp (I * ω w)))
        UpperHalfPlane.upperHalfPlaneSet :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm convex_uhp.isPreconnected
        UpperHalfPlane.isOpen_upperHalfPlaneSet ((hω_diff.const_mul I).cexp) hw fun z hz => by
          change ‖cexp (I * ω z)‖ ≤ ‖cexp (I * ω w)‖
          rw [Complex.norm_exp, Complex.norm_exp, Real.exp_le_exp]
          simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, ← him0, neg_zero]
          linarith [him_nn z hz]
    obtain ⟨c, hc⟩ := (hω_diff.analyticOnNhd
      UpperHalfPlane.isOpen_upperHalfPlaneSet).eq_const_of_im_eq_const (fun z hz => by
        have hexp := Real.exp_injective (by simpa [Complex.norm_exp] using congrArg norm (hmax hz))
        simp only [← him0] at hexp; linarith)
      UpperHalfPlane.isOpen_upperHalfPlaneSet (convex_uhp.isConnected ⟨I, by simp⟩)
    have h2I : (2 : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
    have h1I : I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
    have hω_lip : ‖(2 : ℂ) * I - I‖ / (2 * b) ≤ ‖ω ((2 : ℂ) * I) - ω I‖ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        ((hω_lim.tendsto_at h2I).sub (hω_lim.tendsto_at h1I)).norm
        (Eventually.of_forall fun k => by
          have hlip := norm_nevanlinnaDifference_sub_le a b hb (hρn_ne (φ k))
            (subset_closure (hωn_maps (φ k) h2I)) (subset_closure (hωn_maps (φ k) h1I))
          change ‖Hn (φ k) (ωn (φ k) (2 * I)) - Hn (φ k) (ωn (φ k) I)‖ ≤ _ at hlip
          rw [hωn_right (φ k) _ h2I, hωn_right (φ k) _ h1I] at hlip
          rwa [div_le_iff₀' (by positivity)])
    have hlow := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * b)).mp hω_lip
    rw [hc _ h2I, hc _ h1I, sub_self, norm_zero, zero_mul,
      show (2 : ℂ) * I - I = I by ring, norm_I] at hlow; norm_num at hlow
  · exact him_pos

private lemma exists_H_eq_uhp (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) {w : ℂ} (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ∃ z ∈ inversionDomain a b ρ, nevanlinnaDifference a b ρ z = w := by
  have hex_N : ∃ N : ℕ, ρ (Icc (-(N : ℝ)) N) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hρ (Measure.measure_univ_eq_zero.mp (by
      rw [show (univ : Set ℝ) = ⋃ N : ℕ, Icc (-(N : ℝ)) N by
        ext x; simp only [mem_univ, mem_iUnion, mem_Icc, true_iff]
        obtain ⟨N, hN⟩ := exists_nat_gt |x|
        exact ⟨N, (abs_le.mp hN.le).1, (abs_le.mp hN.le).2⟩]
      exact measure_iUnion_null hall))
  obtain ⟨N, hN⟩ := hex_N
  let L : ℕ → ℝ := fun n => (N : ℝ) + n
  let ρn : ℕ → Measure ℝ := fun n => ρ.restrict (Icc (-L n) (L n))
  let Hn : ℕ → ℂ → ℂ := fun n => nevanlinnaDifference a b (ρn n)
  let Ωn : ℕ → Set ℂ := fun n => inversionDomain a b (ρn n)
  let ωn : ℕ → ℂ → ℂ := fun n => Function.invFunOn (Hn n) (Ωn n)
  obtain ⟨φ, ω, hφ, _, hω_lim, _, hωn_right, hω_uhp⟩ := montel_seq_exists a b hb hN
  have hωw_uhp := hω_uhp w hw
  set r₀ := (ω w).im / 2; have hr₀ : 0 < r₀ := half_pos hωw_uhp
  have hball_sub : closedBall (ω w) r₀ ⊆ UpperHalfPlane.upperHalfPlaneSet := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : |z.im - (ω w).im| ≤ ‖z - ω w‖ := by
      simpa [sub_im] using abs_im_le_norm (z - ω w)
    change 0 < z.im; dsimp only [r₀] at hz
    linarith [(abs_le.mp (h1.trans hz)).1, show 0 < (ω w).im from hωw_uhp]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ closedBall (ω w) r₀, ∀ s : ℝ,
      ‖TauCeti.nevanlinnaKernel z s‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (ω w) r₀).exists_bound_of_continuousOn
      (ContinuousOn.div (f := fun z : ℂ => ‖z + I‖ + ‖z - I‖)
        (g := fun z : ℂ => ‖z + I‖ - ‖z - I‖) (by fun_prop) (by fun_prop) fun z hz => by
        have hzim : 0 < z.im := hball_sub hz
        have hsq : ‖z + I‖ ^ 2 - ‖z - I‖ ^ 2 = 4 * z.im := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]; ring
        exact (sub_pos.mpr (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
          (by linarith : ‖z - I‖ ^ 2 < ‖z + I‖ ^ 2))).ne')
    exact ⟨M, fun z hz s =>
      (TauCeti.norm_nevanlinnaKernel_le (hball_sub hz) s).trans ((le_abs_self _).trans (hM z hz))⟩
  have htail : Tendsto (fun k : ℕ => M * ρ.real ((Icc (-L (φ k)) (L (φ k)))ᶜ))
      atTop (𝓝 0) := by
    have hcompl : Tendsto (fun k : ℕ => ρ ((Icc (-L (φ k)) (L (φ k)))ᶜ)) atTop (𝓝 0) := by
      have hL_le : ∀ {a b : ℕ}, a ≤ b → L a ≤ L b := fun {a b} hab => by
        change (N : ℝ) + a ≤ (N : ℝ) + b; gcongr
      have hm := tendsto_measure_iInter_atTop (μ := ρ)
        (s := fun n : ℕ => (Icc (-L n) (L n))ᶜ)
        (fun n => measurableSet_Icc.compl.nullMeasurableSet)
        (fun a b hab => compl_subset_compl.mpr fun x hx =>
          ⟨by linarith [hx.1, hL_le hab], by linarith [hx.2, hL_le hab]⟩)
        ⟨0, measure_ne_top ρ _⟩
      rw [show (⋂ n : ℕ, (Icc (-L n) (L n))ᶜ) = ∅ by
        ext x; simp only [mem_iInter, mem_compl_iff, mem_Icc, not_and, not_le,
          mem_empty_iff_false, iff_false, not_forall, not_lt]
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        exact ⟨n, (abs_le.mp (by simp only [L]; linarith [hn.le])).1,
          (abs_le.mp (by simp only [L]; linarith [hn.le])).2⟩, measure_empty] at hm
      exact hm.comp hφ.tendsto_atTop
    simpa [Measure.real_def] using (tendsto_const_nhds (x := M)).mul
      ((ENNReal.continuousOn_toReal.continuousWithinAt (by simp)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hcompl, Eventually.of_forall fun k => measure_ne_top ρ _⟩))
  have hlim_w : Tendsto (fun k => Hn (φ k) (ωn (φ k) w)) atTop
      (𝓝 (nevanlinnaDifference a b ρ (ω w))) := by
    have h1 : Tendsto
        (fun k => Hn (φ k) (ωn (φ k) w) - nevanlinnaDifference a b ρ (ωn (φ k) w))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero_norm' ?_ htail
      filter_upwards
        [(hω_lim.tendsto_at hw).eventually (closedBall_mem_nhds (ω w) hr₀)] with k hk
      have hint := TauCeti.integrable_nevanlinnaKernel (hball_sub hk) ρ
      have hdiff_int : Hn (φ k) (ωn (φ k) w) - nevanlinnaDifference a b ρ (ωn (φ k) w) =
          ∫ s in (Icc (-L (φ k)) (L (φ k)))ᶜ,
            TauCeti.nevanlinnaKernel (ωn (φ k) w) s ∂ρ := by
        dsimp only [Hn, ρn]; rw [nevanlinnaDifference_def, nevanlinnaDifference_def,
          show ((a : ℂ) + (b : ℂ) * ωn (φ k) w -
              ∫ s, TauCeti.nevanlinnaKernel (ωn (φ k) w) s ∂ρ.restrict
                (Icc (-L (φ k)) (L (φ k)))) -
            ((a : ℂ) + (b : ℂ) * ωn (φ k) w -
              ∫ s, TauCeti.nevanlinnaKernel (ωn (φ k) w) s ∂ρ) =
          ∫ s, TauCeti.nevanlinnaKernel (ωn (φ k) w) s ∂ρ -
            ∫ s, TauCeti.nevanlinnaKernel (ωn (φ k) w) s ∂ρ.restrict
              (Icc (-L (φ k)) (L (φ k))) by ring]
        exact sub_eq_of_eq_add' (integral_add_compl (μ := ρ) measurableSet_Icc hint).symm
      rw [Real.norm_of_nonneg (norm_nonneg _), hdiff_int]
      exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint.norm.integrableOn
        (integrable_const _) measurableSet_Icc.compl fun s _ => hM _ hk s).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]))
    have hcont_H : ContinuousAt (nevanlinnaDifference a b ρ) (ω w) :=
      ((differentiableOn_nevanlinnaDifference a b ρ).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hωw_uhp)).continuousAt
    have h2 : Tendsto (fun k => nevanlinnaDifference a b ρ (ωn (φ k) w)) atTop
        (𝓝 (nevanlinnaDifference a b ρ (ω w))) := hcont_H.tendsto.comp (hω_lim.tendsto_at hw)
    simpa using h1.add h2
  have hHw : nevanlinnaDifference a b ρ (ω w) = w :=
    tendsto_nhds_unique hlim_w (tendsto_const_nhds.congr fun k => (hωn_right (φ k) w hw).symm)
  exact ⟨ω w, mem_inversionDomain_iff.mpr ⟨hωw_uhp, by rwa [hHw]⟩, hHw⟩

/-- **Bijectivity of `nevanlinnaDifference a b ρ` from `inversionDomain a b ρ` onto `ℂ⁺`.** -/
theorem bijOn_nevanlinnaDifference_inversionDomain (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) :
    BijOn (nevanlinnaDifference a b ρ) (inversionDomain a b ρ) UpperHalfPlane.upperHalfPlaneSet :=
  ⟨fun _ hz => (mem_inversionDomain_iff.mp hz).2,
    (injOn_nevanlinnaDifference_closure a b hb hρ).mono subset_closure,
    fun _ hw => exists_H_eq_uhp a b hb hρ hw⟩

/-! ### Section 2: Global Inverse, Boundary Homeomorphism, and Behavior at Infinity -/

/-- The boundary map `h(x) = (H(x + i f(x))).re` on `ℝ`. -/
def inversionBoundaryMap (a b : ℝ) (ρ : Measure ℝ) (x : ℝ) : ℝ :=
  (nevanlinnaDifference a b ρ ((x : ℂ) + (inversionHeight b ρ x : ℂ) * I)).re

/-- Definitional unfolding of `inversionBoundaryMap`. -/
theorem inversionBoundaryMap_def (a b : ℝ) (ρ : Measure ℝ) (x : ℝ) :
    inversionBoundaryMap a b ρ x =
      (nevanlinnaDifference a b ρ ((x : ℂ) + (inversionHeight b ρ x : ℂ) * I)).re := by
  rw [inversionBoundaryMap]

/-- Vanishing of the imaginary part of `H` along `∂Ω`: `Im H(x + i f(x)) = 0`. -/
theorem im_nevanlinnaDifference_boundary (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) (x : ℝ) :
    (nevanlinnaDifference a b ρ ((x : ℂ) + (inversionHeight b ρ x : ℂ) * I)).im = 0 := by
  by_cases hx : 0 < inversionHeight b ρ x
  · rw [im_nevanlinnaDifference a b ρ x hx,
      poissonNevanlinnaIntegral_inversionHeight hb hρ (mem_inversionPosSet_iff.mpr hx),
      sub_self, mul_zero]
  · have hfx0 := le_antisymm (not_lt.mp hx) (inversionHeight_nonneg b ρ x)
    have hmem : (x : ℂ) ∈ closure (inversionDomain a b ρ) := by
      simpa [hfx0] using bd_mem_cl a b hb hρ x
    have hswap : (∫ s, TauCeti.nevanlinnaKernel (x : ℂ) s ∂ρ).im =
        ∫ s, (TauCeti.nevanlinnaKernel (x : ℂ) s).im ∂ρ := by
      simpa using (Complex.imCLM.integral_comp_comm (int_kernel_cl a b hb hρ hmem)).symm
    have him0 : ∫ s, (TauCeti.nevanlinnaKernel (x : ℂ) s).im ∂ρ = 0 := by
      simp_rw [TauCeti.nevanlinnaKernel_ofReal, Complex.ofReal_im, integral_zero]
    rw [hfx0, Complex.ofReal_zero, zero_mul, add_zero, nevanlinnaDifference_def]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero, hswap, him0, sub_zero]

/-- On the boundary curve `∂Ω`, `H(x + i f(x)) = (inversionBoundaryMap a b ρ x : ℂ)`. -/
theorem nevanlinnaDifference_boundary_eq (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) (x : ℝ) :
    nevanlinnaDifference a b ρ ((x : ℂ) + (inversionHeight b ρ x : ℂ) * I) =
      (inversionBoundaryMap a b ρ x : ℂ) :=
  Complex.ext (by rw [inversionBoundaryMap_def, Complex.ofReal_re])
    (by simp [im_nevanlinnaDifference_boundary a b hb hρ x])

/-- Continuity of `inversionBoundaryMap a b ρ : ℝ → ℝ`. -/
theorem continuous_inversionBoundaryMap (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) : Continuous (inversionBoundaryMap a b ρ) :=
  Complex.continuous_re.comp <| continuousOn_univ.mp <|
    (continuousOn_nevanlinnaDifference a b hb hρ).comp (Complex.continuous_ofReal.add
      ((Complex.continuous_ofReal.comp (continuous_inversionHeight hb hρ)).mul
        continuous_const)).continuousOn fun x _ => bd_mem_cl a b hb hρ x

/-- Strict monotonicity of `inversionBoundaryMap a b ρ : ℝ → ℝ`. -/
theorem strictMono_inversionBoundaryMap (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) : StrictMono (inversionBoundaryMap a b ρ) := by
  intro x₁ x₂ hlt
  set z₁ : ℂ := (x₁ : ℂ) + (inversionHeight b ρ x₁ : ℂ) * I
  set z₂ : ℂ := (x₂ : ℂ) + (inversionHeight b ρ x₂ : ℂ) * I
  have hne : z₂ ≠ z₁ := fun heq => by
    have := congrArg Complex.re heq; simp [z₁, z₂] at this; linarith
  have hpos := re_nevanlinnaDifference_sub_div_pos a b hb hρ
    (bd_mem_cl a b hb hρ x₂) (bd_mem_cl a b hb hρ x₁) hne
  rw [nevanlinnaDifference_boundary_eq a b hb hρ x₁,
    nevanlinnaDifference_boundary_eq a b hb hρ x₂, div_eq_mul_inv, ← Complex.ofReal_sub,
    Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq] at hpos
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero] at hpos
  have hnum : 0 < (inversionBoundaryMap a b ρ x₂ - inversionBoundaryMap a b ρ x₁) *
      (x₂ - x₁) := by
    nlinarith [div_pos (by linarith : 0 < x₂ - x₁)
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]
  nlinarith [show 0 < x₂ - x₁ by linarith]

/-- Surjectivity of `inversionBoundaryMap a b ρ : ℝ → ℝ`. -/
theorem surjective_inversionBoundaryMap (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) : Function.Surjective (inversionBoundaryMap a b ρ) := by
  obtain ⟨Y, hY_pos, hY_le⟩ := exists_poisson_quarter hb ρ
  have hcoerc : ∀ x : ℝ, (b / 2) * |x| - (b / 2) * Y -
      ‖nevanlinnaDifference a b ρ ((Y : ℂ) * I)‖ ≤
        |inversionBoundaryMap a b ρ x| := fun x => by
    set z : ℂ := (x : ℂ) + (inversionHeight b ρ x : ℂ) * I
    have hc := coercive_H a b hb hY_pos hY_le z (bd_mem_cl a b hb hρ x)
    rw [nevanlinnaDifference_boundary_eq a b hb hρ x] at hc
    have hnorm_h := (norm_sub_le (inversionBoundaryMap a b ρ x : ℂ)
      (nevanlinnaDifference a b ρ ((Y : ℂ) * I))).trans (by
        rw [Complex.norm_real, Real.norm_eq_abs])
    have hx_le : |x| ≤ ‖z - (Y : ℂ) * I‖ + Y := by
      have h1 : |x| ≤ ‖z‖ := by simpa [z] using abs_re_le_norm z
      have h2 := norm_add_le (z - (Y : ℂ) * I) ((Y : ℂ) * I)
      rw [sub_add_cancel, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hY_pos.le] at h2; linarith
    nlinarith
  have hmono := strictMono_inversionBoundaryMap a b hb hρ; intro s
  set M₀ := max |s| |inversionBoundaryMap a b ρ 0| + 1
  set C₀ := (b / 2) * Y + ‖nevanlinnaDifference a b ρ ((Y : ℂ) * I)‖
  set R := max 1 ((M₀ + C₀) / (b / 2))
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2R : M₀ + C₀ ≤ (b / 2) * R := (div_le_iff₀' (by positivity)).mp (le_max_right _ _)
  dsimp only [C₀] at h2R
  have hbig_pos : M₀ ≤ |inversionBoundaryMap a b ρ R| := by
    have := hcoerc R; rw [abs_of_pos hR] at this; linarith
  have hbig_neg : M₀ ≤ |inversionBoundaryMap a b ρ (-R)| := by
    have := hcoerc (-R); rw [abs_neg, abs_of_pos hR] at this; linarith
  have hM0_0 : |inversionBoundaryMap a b ρ 0| < M₀ := by
    dsimp only [M₀]; linarith [le_max_right |s| |inversionBoundaryMap a b ρ 0|]
  have hM0_s : |s| < M₀ := by
    dsimp only [M₀]; linarith [le_max_left |s| |inversionBoundaryMap a b ρ 0|]
  have h_pos : s ≤ inversionBoundaryMap a b ρ R := by
    have h0_lt := hmono hR
    have hsign : 0 ≤ inversionBoundaryMap a b ρ R := by
      by_contra hneg; push Not at hneg; rw [abs_of_neg hneg] at hbig_pos
      linarith [neg_le_abs (inversionBoundaryMap a b ρ 0)]
    rw [abs_of_nonneg hsign] at hbig_pos; linarith [le_abs_self s]
  have h_neg : inversionBoundaryMap a b ρ (-R) ≤ s := by
    have h0_gt := hmono (neg_lt_zero.mpr hR)
    have hsign : inversionBoundaryMap a b ρ (-R) < 0 := by
      by_contra hnn; push Not at hnn; rw [abs_of_nonneg hnn] at hbig_neg
      linarith [le_abs_self (inversionBoundaryMap a b ρ 0)]
    rw [abs_of_neg hsign] at hbig_neg; linarith [neg_le_abs s]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    (continuous_inversionBoundaryMap a b hb hρ).continuousOn ⟨h_neg, h_pos⟩
  exact ⟨x, hx⟩

/-- Bijectivity of `nevanlinnaDifference a b ρ` from `closure (inversionDomain a b ρ)` onto
the closed upper half-plane `{z : ℂ | 0 ≤ z.im}`. -/
theorem bijOn_nevanlinnaDifference_closure (a b : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) :
    BijOn (nevanlinnaDifference a b ρ) (closure (inversionDomain a b ρ))
      {z : ℂ | 0 ≤ z.im} := by
  refine ⟨fun z hz => ?_, injOn_nevanlinnaDifference_closure a b hb hρ, fun w hw => ?_⟩
  · rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq] at hz
    rcases (lt_or_eq_of_le ((inversionHeight_nonneg b ρ z.re).trans hz)).symm with hzim0 | hzim
    · have hfx0 := le_antisymm (hz.trans hzim0.symm.le) (inversionHeight_nonneg b ρ z.re)
      rw [show z = (z.re : ℂ) + (inversionHeight b ρ z.re : ℂ) * I from
          Complex.ext (by simp) (by simp [hzim0, hfx0]),
        mem_ofPred_eq, im_nevanlinnaDifference_boundary a b hb hρ z.re]
    · rcases hz.eq_or_lt with heq | hlt
      · rw [show z = (z.re : ℂ) + (inversionHeight b ρ z.re : ℂ) * I from
            Complex.ext (by simp) (by simp [heq]),
          mem_ofPred_eq, im_nevanlinnaDifference_boundary a b hb hρ z.re]
      · exact le_of_lt (show 0 < (nevanlinnaDifference a b ρ z).im from
          (bijOn_nevanlinnaDifference_inversionDomain a b hb hρ).mapsTo
            (by rw [inversionDomain_eq a b hb hρ]; exact hlt))
  · rw [mem_ofPred_eq] at hw; rcases hw.eq_or_lt with hw0 | hw_pos
    · obtain ⟨x, hx⟩ := surjective_inversionBoundaryMap a b hb hρ w.re
      refine ⟨(x : ℂ) + (inversionHeight b ρ x : ℂ) * I, bd_mem_cl a b hb hρ x, ?_⟩
      rw [nevanlinnaDifference_boundary_eq a b hb hρ x, hx]
      exact Complex.ext (by simp) (by simp [hw0])
    · obtain ⟨z, hz_dom, hz_eq⟩ :=
        (bijOn_nevanlinnaDifference_inversionDomain a b hb hρ).surjOn hw_pos
      exact ⟨z, subset_closure hz_dom, hz_eq⟩

/-- The global inverse `ω : ℂ → ℂ` of `nevanlinnaDifference a b ρ` on
`{z : ℂ | 0 ≤ z.im}`, mapping `ℂ⁺` onto `inversionDomain a b ρ` and `{z | 0 ≤ z.im}` onto
`closure (inversionDomain a b ρ)`. -/
def nevanlinnaGlobalInverse (a b : ℝ) (ρ : Measure ℝ) : ℂ → ℂ :=
  Function.invFunOn (nevanlinnaDifference a b ρ) (closure (inversionDomain a b ρ))

/-- Definitional unfolding of `nevanlinnaGlobalInverse`. -/
theorem nevanlinnaGlobalInverse_def (a b : ℝ) (ρ : Measure ℝ) :
    nevanlinnaGlobalInverse a b ρ =
      Function.invFunOn (nevanlinnaDifference a b ρ) (closure (inversionDomain a b ρ)) := by
  rw [nevanlinnaGlobalInverse]

/-- Right-inverse identity `H(ω(z)) = z` for all `z` with `0 ≤ z.im`. -/
theorem nevanlinnaDifference_nevanlinnaGlobalInverse (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) {z : ℂ} (hz : 0 ≤ z.im) :
    nevanlinnaDifference a b ρ (nevanlinnaGlobalInverse a b ρ z) = z := by
  have hz' : z ∈ nevanlinnaDifference a b ρ '' closure (inversionDomain a b ρ) := by
    rw [(bijOn_nevanlinnaDifference_closure a b hb hρ).image_eq]; exact hz
  rw [nevanlinnaGlobalInverse_def]; exact Function.invFunOn_eq hz'

/-- Left-inverse identity `ω(H(z)) = z` for all `z ∈ closure (inversionDomain a b ρ)`. -/
theorem nevanlinnaGlobalInverse_nevanlinnaDifference (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) {z : ℂ}
    (hz : z ∈ closure (inversionDomain a b ρ)) :
    nevanlinnaGlobalInverse a b ρ (nevanlinnaDifference a b ρ z) = z := by
  rw [nevanlinnaGlobalInverse_def]
  exact (injOn_nevanlinnaDifference_closure a b hb hρ).leftInvOn_invFunOn hz

/-- Bijectivity of `nevanlinnaGlobalInverse a b ρ` from `{z : ℂ | 0 ≤ z.im}` onto
`closure (inversionDomain a b ρ)`. -/
theorem bijOn_nevanlinnaGlobalInverse_closure (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) :
    BijOn (nevanlinnaGlobalInverse a b ρ) {z : ℂ | 0 ≤ z.im}
      (closure (inversionDomain a b ρ)) := by
  have hbij := bijOn_nevanlinnaDifference_closure a b hb hρ
  refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ heq => ?_, fun w hw =>
      ⟨nevanlinnaDifference a b ρ w, hbij.mapsTo hw,
        nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ hw⟩⟩
  · rw [← hbij.image_eq] at hz; rw [nevanlinnaGlobalInverse_def]; exact Function.invFunOn_mem hz
  · rw [← nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ hz₁,
      ← nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ hz₂, heq]

/-- Bijectivity of `nevanlinnaGlobalInverse a b ρ` from `ℂ⁺` onto `inversionDomain a b ρ`. -/
theorem bijOn_nevanlinnaGlobalInverse_uhp (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) :
    BijOn (nevanlinnaGlobalInverse a b ρ) UpperHalfPlane.upperHalfPlaneSet
      (inversionDomain a b ρ) := by
  have hbij := bijOn_nevanlinnaDifference_inversionDomain a b hb hρ
  refine ⟨fun z hz => ?_, (bijOn_nevanlinnaGlobalInverse_closure a b hb hρ).injOn.mono
      (fun z hz => le_of_lt (show 0 < z.im from hz)),
    fun w hw => ⟨nevanlinnaDifference a b ρ w, hbij.mapsTo hw,
      nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ (subset_closure hw)⟩⟩
  have hmem := (bijOn_nevanlinnaGlobalInverse_closure a b hb hρ).mapsTo
    (le_of_lt (show 0 < z.im from hz))
  rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq] at hmem
  rcases hmem.eq_or_lt with heq | hlt
  · exfalso
    have him0 : (nevanlinnaDifference a b ρ (nevanlinnaGlobalInverse a b ρ z)).im = 0 := by
      rw [show nevanlinnaGlobalInverse a b ρ z = ((nevanlinnaGlobalInverse a b ρ z).re : ℂ) +
        (inversionHeight b ρ (nevanlinnaGlobalInverse a b ρ z).re : ℂ) * I from
        Complex.ext (by simp) (by simp [heq])]
      exact im_nevanlinnaDifference_boundary a b hb hρ _
    rw [nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ (le_of_lt hz)] at him0
    exact (ne_of_gt hz) him0
  · rw [inversionDomain_eq a b hb hρ]; exact hlt

/-- Boundary image `(nevanlinnaGlobalInverse a b ρ) '' (Complex.ofReal '' univ) = ∂Ω`. -/
theorem image_nevanlinnaGlobalInverse_ofReal (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) :
    (nevanlinnaGlobalInverse a b ρ) '' (Complex.ofReal '' univ) =
      frontier (inversionDomain a b ρ) := by
  rw [frontier_inversionDomain_eq a b hb hρ]
  ext z; simp only [mem_image, mem_univ, true_and, exists_exists_eq_and]; constructor
  · rintro ⟨s, hs⟩
    have hz_cl := hs ▸ (bijOn_nevanlinnaGlobalInverse_closure a b hb hρ).mapsTo
      (by simp : (0 : ℝ) ≤ (s : ℂ).im)
    have hHz : nevanlinnaDifference a b ρ z = (s : ℂ) :=
      hs ▸ nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ (by simp)
    have hz_not_dom : z ∉ inversionDomain a b ρ := fun hdom => by
      have him := (bijOn_nevanlinnaDifference_inversionDomain a b hb hρ).mapsTo hdom
      rw [hHz] at him; simp at him
    rw [closure_inversionDomain_eq a b hb hρ, mem_ofPred_eq] at hz_cl
    rw [inversionDomain_eq a b hb hρ, mem_ofPred_eq, not_lt] at hz_not_dom
    exact ⟨z.re, Complex.ext (by simp) (by simp [le_antisymm hz_not_dom hz_cl])⟩
  · rintro ⟨x, rfl⟩; refine ⟨inversionBoundaryMap a b ρ x, ?_⟩
    rw [← nevanlinnaDifference_boundary_eq a b hb hρ x]
    exact nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ (bd_mem_cl a b hb hρ x)

/-- Holomorphy of `nevanlinnaGlobalInverse a b ρ` on `ℂ⁺`. -/
theorem differentiableOn_nevanlinnaGlobalInverse (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) :
    DifferentiableOn ℂ (nevanlinnaGlobalInverse a b ρ) UpperHalfPlane.upperHalfPlaneSet := by
  have hbij := bijOn_nevanlinnaDifference_inversionDomain a b hb hρ
  have hinv : DifferentiableOn ℂ
      (Function.invFunOn (nevanlinnaDifference a b ρ) (inversionDomain a b ρ))
      UpperHalfPlane.upperHalfPlaneSet := by
    have hd := ((differentiableOn_nevanlinnaDifference a b ρ).mono fun _ hz =>
      (mem_inversionDomain_iff.mp hz).1).invFunOn (isOpen_inversionDomain a b hb hρ) hbij.injOn
    rwa [hbij.image_eq] at hd
  refine hinv.congr fun w hw => ?_
  have hz_dom := (bijOn_nevanlinnaGlobalInverse_uhp a b hb hρ).mapsTo hw
  conv_rhs => rw [← nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ (le_of_lt hw)]
  exact (hbij.injOn.leftInvOn_invFunOn hz_dom).symm

/-- Continuity of `nevanlinnaGlobalInverse a b ρ` on `{z : ℂ | 0 ≤ z.im}`. -/
theorem continuousOn_nevanlinnaGlobalInverse (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) :
    ContinuousOn (nevanlinnaGlobalInverse a b ρ) {z : ℂ | 0 ≤ z.im} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  obtain ⟨Y, hY_pos, hY_le⟩ := exists_poisson_quarter hb ρ
  intro w_seq w₀ hlim
  let z_seq : ℕ → ℂ := fun n => nevanlinnaGlobalInverse a b ρ (w_seq n).1
  have hz_cl : ∀ n, z_seq n ∈ closure (inversionDomain a b ρ) := fun n =>
    (bijOn_nevanlinnaGlobalInverse_closure a b hb hρ).mapsTo (w_seq n).2
  obtain ⟨M, hM⟩ := ((tendsto_subtype_rng.mp hlim).norm).bddAbove_range
  set C₀ := ‖nevanlinnaDifference a b ρ ((Y : ℂ) * I)‖
  set R := 2 / b * (M + C₀)
  have hz_ball : ∀ n, z_seq n ∈ closedBall ((Y : ℂ) * I) R := fun n => by
    have hc := coercive_H a b hb hY_pos hY_le (z_seq n) (hz_cl n)
    rw [nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ (w_seq n).2] at hc
    rw [mem_closedBall, dist_eq_norm]
    have h1 := (norm_sub_le (w_seq n).1 (nevanlinnaDifference a b ρ ((Y : ℂ) * I))).trans
      (add_le_add (hM ⟨n, rfl⟩) le_rfl)
    calc
      ‖z_seq n - (Y : ℂ) * I‖ = (2 / b) * ((b / 2) * ‖z_seq n - (Y : ℂ) * I‖) := by
        field_simp
      _ ≤ R := by dsimp only [R]; gcongr; linarith
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨z_star, _, ψ, hψ, hz_sub⟩ :=
    (isCompact_closedBall ((Y : ℂ) * I) R).tendsto_subseq fun n => hz_ball (φ n)
  have hz_star_cl : z_star ∈ closure (inversionDomain a b ρ) :=
    isClosed_closure.mem_of_tendsto hz_sub (Eventually.of_forall fun k => hz_cl (φ (ψ k)))
  have hH_sub := ((continuousOn_nevanlinnaDifference a b hb hρ).continuousWithinAt
    hz_star_cl).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz_sub, Eventually.of_forall fun k =>
      hz_cl (φ (ψ k))⟩)
  have hH_w : Tendsto (fun k => nevanlinnaDifference a b ρ (z_seq (φ (ψ k)))) atTop
      (𝓝 w₀.1) :=
    ((continuous_subtype_val.tendsto w₀ |>.comp hlim).comp
      (hφ.comp hψ.tendsto_atTop)).congr fun k =>
        (nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ (w_seq (φ (ψ k))).2).symm
  have hz_star_eq : z_star = nevanlinnaGlobalInverse a b ρ w₀.1 := by
    rw [← tendsto_nhds_unique hH_sub hH_w]
    exact (nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ hz_star_cl).symm
  refine ⟨ψ, ?_⟩
  change Tendsto (fun k => z_seq (φ (ψ k))) atTop (𝓝 (nevanlinnaGlobalInverse a b ρ w₀.1))
  rw [← hz_star_eq]; exact hz_sub

/-- Lower Lipschitz bound `‖z₁ - z₂‖ / (2 * b) ≤ ‖ω(z₁) - ω(z₂)‖` on
`{z : ℂ | 0 ≤ z.im}`. -/
theorem div_le_norm_nevanlinnaGlobalInverse_sub (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) {z₁ z₂ : ℂ}
    (hz₁ : 0 ≤ z₁.im) (hz₂ : 0 ≤ z₂.im) :
    ‖z₁ - z₂‖ / (2 * b) ≤
      ‖nevanlinnaGlobalInverse a b ρ z₁ - nevanlinnaGlobalInverse a b ρ z₂‖ := by
  have hlip := norm_nevanlinnaDifference_sub_le a b hb hρ
    ((bijOn_nevanlinnaGlobalInverse_closure a b hb hρ).mapsTo hz₁)
    ((bijOn_nevanlinnaGlobalInverse_closure a b hb hρ).mapsTo hz₂)
  rw [nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ hz₁,
    nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ hz₂] at hlip
  rwa [div_le_iff₀' (by positivity)]

/-- The boundary homeomorphism `h(x) = H(x + i f(x))` from `ℝ` onto `ℝ`. -/
@[expose] def inversionBoundaryHomeomorph (a b : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) : ℝ ≃ₜ ℝ where
  toFun := inversionBoundaryMap a b ρ
  invFun s := (nevanlinnaGlobalInverse a b ρ (s : ℂ)).re
  left_inv x := by
    have heq := nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ (bd_mem_cl a b hb hρ x)
    rw [nevanlinnaDifference_boundary_eq a b hb hρ x] at heq; simpa using congrArg Complex.re heq
  right_inv s := by
    have hmem : nevanlinnaGlobalInverse a b ρ (s : ℂ) ∈ frontier (inversionDomain a b ρ) := by
      rw [← image_nevanlinnaGlobalInverse_ofReal a b hb hρ]
      exact ⟨(s : ℂ), ⟨s, mem_univ s, rfl⟩, rfl⟩
    rw [frontier_inversionDomain_eq a b hb hρ] at hmem
    obtain ⟨x, -, hx⟩ := hmem; dsimp only at hx
    have hx_re : x = (nevanlinnaGlobalInverse a b ρ (s : ℂ)).re := by
      simpa using congrArg Complex.re hx
    dsimp only; rw [inversionBoundaryMap_def, ← hx_re, hx]
    simpa using congrArg Complex.re
      (nevanlinnaDifference_nevanlinnaGlobalInverse a b hb hρ
        (by simp : (0 : ℝ) ≤ (s : ℂ).im))
  continuous_toFun := continuous_inversionBoundaryMap a b hb hρ
  continuous_invFun := Complex.continuous_re.comp <| continuousOn_univ.mp <|
    (continuousOn_nevanlinnaGlobalInverse a b hb hρ).comp
      Complex.continuous_ofReal.continuousOn fun s _ => by simp

/-- Forward evaluation of `inversionBoundaryHomeomorph` as `inversionBoundaryMap`. -/
@[simp, grind =]
theorem inversionBoundaryHomeomorph_apply (a b : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) (x : ℝ) :
    inversionBoundaryHomeomorph a b ρ hb hρ x = inversionBoundaryMap a b ρ x := rfl

/-- Inverse evaluation of `inversionBoundaryHomeomorph` at `s`. -/
@[simp, grind =]
theorem inversionBoundaryHomeomorph_symm_apply (a b : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hb : 0 < b) (hρ : ρ ≠ 0) (s : ℝ) :
    (inversionBoundaryHomeomorph a b ρ hb hρ).symm s =
      (nevanlinnaGlobalInverse a b ρ (s : ℂ)).re := rfl

/-- Strict monotonicity of `(inversionBoundaryHomeomorph a b ρ hb hρ).symm`. -/
theorem strictMono_inversionBoundaryHomeomorph_symm (a b : ℝ) (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) :
    StrictMono (inversionBoundaryHomeomorph a b ρ hb hρ).symm := by
  intro s₁ s₂ hlt; by_contra hle; push Not at hle
  have h1 := (strictMono_inversionBoundaryMap a b hb hρ).monotone hle
  have h2 := (inversionBoundaryHomeomorph a b ρ hb hρ).apply_symm_apply s₁
  have h3 := (inversionBoundaryHomeomorph a b ρ hb hρ).apply_symm_apply s₂
  change inversionBoundaryMap a b ρ
    ((inversionBoundaryHomeomorph a b ρ hb hρ).symm s₁) = s₁ at h2
  change inversionBoundaryMap a b ρ
    ((inversionBoundaryHomeomorph a b ρ hb hρ).symm s₂) = s₂ at h3
  linarith

/-- Boundary inversion identity `ω(h(x)) = x + i f(x)` for all `x ∈ ℝ`. -/
theorem nevanlinnaGlobalInverse_inversionBoundaryMap (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) (x : ℝ) :
    nevanlinnaGlobalInverse a b ρ (inversionBoundaryMap a b ρ x : ℂ) =
      (x : ℂ) + (inversionHeight b ρ x : ℂ) * I := by
  rw [← nevanlinnaDifference_boundary_eq a b hb hρ x]
  exact nevanlinnaGlobalInverse_nevanlinnaDifference a b hb hρ (bd_mem_cl a b hb hρ x)

/-- Behavior at infinity: `‖ω(z)‖ → +∞` as `‖z‖ → +∞` on
`{z : ℂ | 0 ≤ z.im}`. -/
theorem tendsto_norm_nevanlinnaGlobalInverse_atTop (a b : ℝ) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hb : 0 < b) (hρ : ρ ≠ 0) :
    Tendsto (fun z : ℂ => ‖nevanlinnaGlobalInverse a b ρ z‖)
      (Filter.comap Norm.norm atTop ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) atTop := by
  refine tendsto_atTop_mono' _ ?_ (((tendsto_comap.mono_left inf_le_left).atTop_div_const
    (r := 2 * b) (by positivity)).atTop_add
      (tendsto_const_nhds (x := -‖nevanlinnaGlobalInverse a b ρ 0‖)))
  filter_upwards [tendsto_principal.mp (tendsto_id.mono_left inf_le_right)] with z hz
  have hlip := div_le_norm_nevanlinnaGlobalInverse_sub a b hb hρ hz
    (by simp : (0 : ℝ) ≤ (0 : ℂ).im)
  simp only [id_eq, sub_zero] at hlip
  have htri := norm_sub_le (nevanlinnaGlobalInverse a b ρ z) (nevanlinnaGlobalInverse a b ρ 0)
  linarith

end ProbabilityTheory

end
