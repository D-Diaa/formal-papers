module

public import PaperLib.NumberTheory.MordellTornheim.Continuation

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Beta--Mellin Box Dirichlet Series Agreement and Global Swap Symmetry

Connects the global Mellin--Barnes continuation `MultipleZeta.mordellTornheimZeta` to the
convergent double Dirichlet series on the nonempty open complex box
`(3, 4) × (2, 9/4) × (4, 5) + iℝ³` via Euler's Beta integral and Mellin inversion of
`(1 + x) ^ (-s₃)`, and deduces global `(s₁, s₂)`-swap symmetry across all of `ℂ³` by the
several-complex-variables identity theorem on the preconnected regular locus `ℂ³ \ S_MT`.

## Main declarations

* `MultipleZeta.mordellTornheimZeta_eq_tsum_box`: agreement of `mordellTornheimZeta` with the
  double Dirichlet series
  `∑' mn : ℕ × ℕ, (mn.1 + 1)^(-s₁) * (mn.2 + 1)^(-s₂) * (mn.1 + mn.2 + 2)^(-s₃)`
  on `3 < s₁.re < 4`, `2 < s₂.re < 9 / 4`, `4 < s₃.re < 5`.
* `MultipleZeta.mordellTornheimZeta_swap`: global swap symmetry
  `mordellTornheimZeta s₁ s₂ s₃ = mordellTornheimZeta s₂ s₁ s₃` for all `s₁, s₂, s₃ : ℂ`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace MultipleZeta

/-! ### Mellin Transform and Inversion of `(1 + x) ^ (-s₃)` -/

section MellinBeta

private lemma hasDerivAt_one_sub_inv_one_add (t : ℝ) (_ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ 1 - (1 + u)⁻¹) ((1 + t) ^ (-2 : ℤ)) t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by positivity
  have hinv := ((hasDerivAt_id t).const_add 1).fun_inv h1t
  have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub hinv
  refine hsub.congr_deriv ?_
  rw [id_eq, zpow_neg, zpow_two]
  field_simp [h1t]; ring

private lemma mellin_one_add_neg_cpow {s₃ w : ℂ} (hw_pos : 0 < w.re) (hw_lt : w.re < s₃.re) :
    mellin (fun x : ℝ ↦ if 0 < x then ((1 + x : ℝ) : ℂ) ^ (-s₃) else 0) w =
      Complex.Gamma w * Complex.Gamma (s₃ - w) / Complex.Gamma s₃ := by
  have hsub_pos : 0 < (s₃ - w).re := by simp only [sub_re]; linarith
  have hs₃_pos : 0 < s₃.re := lt_trans hw_pos hw_lt
  have hs₃_ne : Complex.Gamma s₃ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs₃_pos
  let f : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (w - 1) * (1 - (y : ℂ)) ^ (s₃ - w - 1)
  let φ : ℝ → ℝ := fun t ↦ 1 - (1 + t)⁻¹
  let φ' : ℝ → ℝ := fun t ↦ (1 + t) ^ (-2 : ℤ)
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ioi 0) t := fun t ht ↦
    (hasDerivAt_one_sub_inv_one_add t ht).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := fun t₁ _ t₂ _ heq ↦ by
    have h1 : (1 + t₁)⁻¹ = (1 + t₂)⁻¹ := by dsimp [φ] at heq; linarith
    linarith [inv_inj.mp h1]
  have hφ_img : φ '' Ioi 0 = Ioo 0 1 := by
    ext y; simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h1 : 0 < (1 + t)⁻¹ := by positivity
      have h2 : (1 + t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      dsimp [φ]; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨(1 - y)⁻¹ - 1, ?_, ?_⟩
      · have : 1 < (1 - y)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
        linarith
      · dsimp [φ]
        have hne : 1 - y ≠ 0 := by linarith
        field_simp [hne]; ring
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj f
  rw [hφ_img] at hchg
  have hbeta : Complex.betaIntegral w (s₃ - w) = ∫ y in Ioo 0 1, f y := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  have hmellin_congr : mellin (fun x : ℝ ↦ if 0 < x then ((1 + x : ℝ) : ℂ) ^ (-s₃) else 0) w =
      ∫ t in Ioi (0 : ℝ), |φ' t| • f (φ t) := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have h1t_pos : 0 < 1 + t := by linarith
    have hinv_pos : 0 < (1 + t)⁻¹ := by positivity
    have hφ'_pos : 0 < φ' t := zpow_pos h1t_pos (-2)
    have hφ_eq : φ t = t * (1 + t)⁻¹ := by dsimp [φ]; field_simp [h1t_pos.ne']; ring
    have h1sub_eq : (1 : ℂ) - (φ t : ℂ) = (((1 + t)⁻¹ : ℝ) : ℂ) := by
      dsimp [φ]; push_cast; ring
    have hite : (if 0 < t then ((1 + t : ℝ) : ℂ) ^ (-s₃) else 0) =
        ((1 + t : ℝ) : ℂ) ^ (-s₃) := ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [hite, abs_of_pos hφ'_pos]
    simp only [Complex.real_smul, smul_eq_mul, f, h1sub_eq]
    rw [hφ_eq, ofReal_mul, mul_cpow_ofReal_nonneg ht.le hinv_pos.le]
    have hc1 : (((1 + t)⁻¹ : ℝ) : ℂ) ^ (w - 1) = ((1 + t : ℝ) : ℂ) ^ (-(w - 1)) := by
      rw [ofReal_inv, inv_cpow_ofReal_nonneg h1t_pos.le, ← cpow_neg]
    have hc2 : (((1 + t)⁻¹ : ℝ) : ℂ) ^ (s₃ - w - 1) = ((1 + t : ℝ) : ℂ) ^ (-(s₃ - w - 1)) := by
      rw [ofReal_inv, inv_cpow_ofReal_nonneg h1t_pos.le, ← cpow_neg]
    have hc3 : (φ' t : ℂ) = ((1 + t : ℝ) : ℂ) ^ (-2 : ℂ) := by
      dsimp [φ']
      rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, cpow_intCast]
      push_cast; rfl
    have h1t_ne : ((1 + t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1t_pos.ne'
    rw [hc1, hc2, hc3]
    calc (t : ℂ) ^ (w - 1) * (((1 + t : ℝ) : ℂ) ^ (-s₃))
        = (t : ℂ) ^ (w - 1) * (((1 + t : ℝ) : ℂ) ^ ((-2 : ℂ) + -(w - 1) + -(s₃ - w - 1))) := by
          congr 2; ring
      _ = ((1 + t : ℝ) : ℂ) ^ (-2 : ℂ) *
            ((t : ℂ) ^ (w - 1) * ((1 + t : ℝ) : ℂ) ^ (-(w - 1)) *
              ((1 + t : ℝ) : ℂ) ^ (-(s₃ - w - 1))) := by
          rw [cpow_add _ _ h1t_ne, cpow_add _ _ h1t_ne]; ring
  rw [hmellin_congr, ← hchg, ← hbeta]
  have hgb := Complex.Gamma_mul_Gamma_eq_betaIntegral hw_pos hsub_pos
  rw [show w + (s₃ - w) = s₃ by ring] at hgb
  exact eq_div_of_mul_eq hs₃_ne (by rw [mul_comm]; exact hgb.symm)

private lemma mellinConvergent_one_add_neg_cpow {s₃ : ℂ} {σ : ℝ} (hσ0 : 0 < σ)
    (hσs : σ < s₃.re) :
    MellinConvergent (fun x : ℝ ↦ if 0 < x then ((1 + x : ℝ) : ℂ) ^ (-s₃) else 0) σ := by
  have hcont_pos : ∀ x : ℝ, 0 < x → ContinuousAt (fun u : ℝ ↦
      (u : ℂ) ^ ((σ : ℂ) - 1) • (if 0 < u then ((1 + u : ℝ) : ℂ) ^ (-s₃) else 0)) x :=
    fun x hx0 ↦ by
      have hc1 : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ ((σ : ℂ) - 1)) x :=
        ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Complex.ofReal_mem_slitPlane.mpr hx0)
      have hc2 : ContinuousAt (fun u : ℝ ↦ ((1 + u : ℝ) : ℂ) ^ (-s₃)) x :=
        ContinuousAt.cpow
          (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id))
          continuousAt_const (Complex.ofReal_mem_slitPlane.mpr (by linarith))
      exact (hc1.mul hc2).congr (Filter.eventually_of_mem (Ioi_mem_nhds hx0) fun u (hu : 0 < u) ↦ by
        simp only [Pi.mul_apply, smul_eq_mul, ite_eq_left_iff.mpr fun h ↦ absurd hu h])
  rw [MellinConvergent, ← Ioo_union_Ici_eq_Ioi zero_lt_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hint : IntegrableOn (fun x : ℝ ↦ x ^ (σ - 1)) (Ioo 0 1) := by
      have hii := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := σ - 1) (by linarith))
      exact hii.mono_set Ioo_subset_Ioc_self
    refine (hint.const_mul (max 1 ((2 : ℝ) ^ (-s₃.re)))).mono'
      (ContinuousOn.aestronglyMeasurable
        (continuousOn_of_forall_continuousAt fun x hx ↦ hcont_pos x hx.1) measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    have hite : (if 0 < x then ((1 + x : ℝ) : ℂ) ^ (-s₃) else 0) =
        ((1 + x : ℝ) : ℂ) ^ (-s₃) := ite_eq_left_iff.mpr fun h ↦ absurd hx.1 h
    simp only [smul_eq_mul, hite, norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1] : 0 < 1 + x)]
    simp only [sub_re, ofReal_re, one_re, neg_re]
    have h1x : (1 + x) ^ (-s₃.re) ≤ max 1 ((2 : ℝ) ^ (-s₃.re)) := by
      rcases le_or_gt 0 (-s₃.re) with hge | hlt
      · exact (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2] : 1 + x ≤ 2)
          hge).trans (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) hlt.le).trans
          (le_max_left _ _)
    calc x ^ (σ - 1) * (1 + x) ^ (-s₃.re)
        ≤ x ^ (σ - 1) * max 1 ((2 : ℝ) ^ (-s₃.re)) :=
          mul_le_mul_of_nonneg_left h1x (Real.rpow_nonneg hx.1.le _)
      _ = max 1 ((2 : ℝ) ^ (-s₃.re)) * x ^ (σ - 1) := mul_comm _ _
  · have hint : IntegrableOn (fun x : ℝ ↦ x ^ (σ - s₃.re - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
        (x : ℂ) ^ ((σ : ℂ) - 1) • (if 0 < x then ((1 + x : ℝ) : ℂ) ^ (-s₃) else 0))
        (volume.restrict (Ici 1)) := by
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      exact ContinuousOn.aestronglyMeasurable
        (continuousOn_of_forall_continuousAt fun x hx ↦ hcont_pos x (zero_lt_one.trans hx))
        measurableSet_Ioi
    refine (hint.congr_set_ae Ioi_ae_eq_Ici.symm).mono' hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ici fun x (hx : 1 ≤ x) ↦ ?_
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hite : (if 0 < x then ((1 + x : ℝ) : ℂ) ^ (-s₃) else 0) =
        ((1 + x : ℝ) : ℂ) ^ (-s₃) := ite_eq_left_iff.mpr fun h ↦ absurd hx0 h
    simp only [smul_eq_mul, hite, norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1 + x)]
    simp only [sub_re, ofReal_re, one_re, neg_re]
    have hle : (1 + x) ^ (-s₃.re) ≤ x ^ (-s₃.re) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
    calc x ^ (σ - 1) * (1 + x) ^ (-s₃.re)
        ≤ x ^ (σ - 1) * x ^ (-s₃.re) := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hx0.le _)
      _ = x ^ (σ - s₃.re - 1) := by rw [← Real.rpow_add hx0]; congr 1; ring

private lemma verticalIntegrable_betaRatio {s₃ : ℂ} {σ : ℝ} (hσ0 : 0 < σ) (hσs : σ < s₃.re) :
    VerticalIntegrable (fun w : ℂ ↦ Complex.Gamma w * Complex.Gamma (s₃ - w) / Complex.Gamma s₃)
      σ := by
  rw [VerticalIntegrable]
  have hcont : Continuous (fun y : ℝ ↦
      Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) *
        Complex.Gamma (s₃ - ((σ : ℂ) + (y : ℂ) * Complex.I)) / Complex.Gamma s₃) := by
    refine Continuous.div_const (Continuous.mul ?_ ?_) _
    · refine continuous_iff_continuousAt.mpr fun y ↦
        (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp
          (by fun_prop : Continuous fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I).continuousAt
      have hre := congrArg Complex.re hm
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · refine continuous_iff_continuousAt.mpr fun y ↦
        (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp
          (by fun_prop : Continuous fun u : ℝ ↦ s₃ - ((σ : ℂ) + (u : ℂ) * Complex.I)).continuousAt
      have hre := congrArg Complex.re hm
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨_, c₁, _, hc₁, hstrip₁⟩ := Complex.exists_vertical_strip_Gamma_bounds σ σ
  obtain ⟨_, c₂, _, hc₂, hstrip₂⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds (s₃.re - σ) (s₃.re - σ)
  let B₁ : ℝ := max (σ - 1 / 2) 0
  let B₂ : ℝ := max (s₃.re - σ - 1 / 2) 0
  let T₀ : ℝ := 2 + 2 * |s₃.im|
  let N : ℕ := Nat.ceil (B₁ + B₂)
  let Ctail : ℝ := ‖(Complex.Gamma s₃)⁻¹‖ * c₁ * c₂ * (2 : ℝ) ^ B₂ *
    Real.exp (Real.pi * |s₃.im| / 2) * (N.factorial : ℝ) * Real.exp 1
  obtain ⟨Ccpt, hCcpt⟩ := (isCompact_Icc (a := -T₀) (b := T₀)).exists_bound_of_continuousOn
    hcont.continuousOn
  let Ctot : ℝ := Ctail + max Ccpt 0 * Real.exp T₀
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (-|y|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_exp_Iic 0).congr_fun (fun _ ht ↦ by simp [abs_of_nonpos ht])
        measurableSet_Iic,
      (integrableOn_exp_neg_Ioi 0).congr_fun (fun _ ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi⟩
  refine (hint_exp.const_mul Ctot).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rcases le_or_gt T₀ |y| with hy | hy
  · have hy1 : 1 ≤ |y| := by dsimp [T₀] at hy; linarith [abs_nonneg s₃.im]
    have him2_lo : 1 ≤ |s₃.im - y| := by
      have h1 := abs_sub_abs_le_abs_sub y s₃.im
      rw [abs_sub_comm] at h1; dsimp [T₀] at hy; linarith
    have him2_hi : |s₃.im - y| ≤ 2 * (1 + |y|) := by
      have h1 := abs_sub s₃.im y; dsimp [T₀] at hy; linarith
    have hg1 := (hstrip₁ σ ⟨le_rfl, le_rfl⟩ y hy1).2
    have hg2 := (hstrip₂ (s₃.re - σ) ⟨le_rfl, le_rfl⟩ (s₃.im - y) him2_lo).2
    have heq2 : s₃ - ((σ : ℂ) + (y : ℂ) * Complex.I) =
        ((s₃.re - σ : ℝ) : ℂ) + ((s₃.im - y : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [← heq2] at hg2
    have hp1 : |y| ^ (σ - 1 / 2) ≤ (1 + |y|) ^ B₁ :=
      (Real.rpow_le_rpow_of_exponent_le hy1 (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by positivity) (by linarith) (le_max_right _ _))
    have hp2 : |s₃.im - y| ^ (s₃.re - σ - 1 / 2) ≤ (2 : ℝ) ^ B₂ * (1 + |y|) ^ B₂ :=
      (Real.rpow_le_rpow_of_exponent_le him2_lo (le_max_left _ _)).trans
        ((Real.rpow_le_rpow (by linarith) him2_hi (le_max_right _ _)).trans_eq
          (Real.mul_rpow zero_le_two (by positivity)))
    have hexp2 : Real.exp (-Real.pi * |s₃.im - y| / 2) ≤
        Real.exp (Real.pi * |s₃.im| / 2) * Real.exp (-Real.pi * |y| / 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 := abs_sub_abs_le_abs_sub y s₃.im
      rw [abs_sub_comm] at h1; nlinarith [Real.pi_pos]
    have hrpow_exp : (1 + |y|) ^ B₁ * (1 + |y|) ^ B₂ *
        (Real.exp (-Real.pi * |y| / 2) * Real.exp (-Real.pi * |y| / 2)) ≤
        (N.factorial : ℝ) * Real.exp 1 * Real.exp (-|y|) := by
      have hrp : (1 + |y|) ^ B₁ * (1 + |y|) ^ B₂ ≤ (1 + |y|) ^ N := by
        rw [← Real.rpow_add (by positivity)]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y])
          (Nat.le_ceil _)).trans_eq (Real.rpow_natCast _ N)
      have hfac : (1 + |y|) ^ N ≤ (N.factorial : ℝ) * Real.exp 1 * Real.exp |y| := by
        have hm := (div_le_iff₀ (by positivity : (0 : ℝ) < N.factorial)).mp
          (Real.pow_div_factorial_le_exp (x := 1 + |y|) (by positivity) N)
        rw [Real.exp_add] at hm; nlinarith [Real.exp_pos 1, Real.exp_pos |y|]
      have hexp_pi : Real.exp |y| *
          (Real.exp (-Real.pi * |y| / 2) * Real.exp (-Real.pi * |y| / 2)) ≤
          Real.exp (-|y|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg y, Real.pi_gt_three])
      calc ((1 + |y|) ^ B₁ * (1 + |y|) ^ B₂) *
            (Real.exp (-Real.pi * |y| / 2) * Real.exp (-Real.pi * |y| / 2))
          ≤ ((N.factorial : ℝ) * Real.exp 1 * Real.exp |y|) *
              (Real.exp (-Real.pi * |y| / 2) * Real.exp (-Real.pi * |y| / 2)) :=
            mul_le_mul_of_nonneg_right (hrp.trans hfac) (by positivity)
        _ = (N.factorial : ℝ) * Real.exp 1 *
              (Real.exp |y| * (Real.exp (-Real.pi * |y| / 2) *
                Real.exp (-Real.pi * |y| / 2))) := by ring
        _ ≤ (N.factorial : ℝ) * Real.exp 1 * Real.exp (-|y|) := by gcongr
    rw [div_eq_mul_inv, norm_mul, norm_mul]
    have hbd1 : ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        c₁ * (1 + |y|) ^ B₁ * Real.exp (-Real.pi * |y| / 2) :=
      hg1.trans (by gcongr)
    have hbd2 : ‖Complex.Gamma (s₃ - ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        c₂ * ((2 : ℝ) ^ B₂ * (1 + |y|) ^ B₂) *
          (Real.exp (Real.pi * |s₃.im| / 2) * Real.exp (-Real.pi * |y| / 2)) :=
      hg2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp2 hc₂.le) hexp2
        (Real.exp_pos _).le (by positivity))
    have hprod := mul_le_mul_of_nonneg_right (mul_le_mul hbd1 hbd2 (norm_nonneg _) (by positivity))
      (norm_nonneg (Complex.Gamma s₃)⁻¹)
    calc ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖Complex.Gamma (s₃ - ((σ : ℂ) + (y : ℂ) * Complex.I))‖ * ‖(Complex.Gamma s₃)⁻¹‖
        ≤ (‖(Complex.Gamma s₃)⁻¹‖ * c₁ * c₂ * (2 : ℝ) ^ B₂ *
            Real.exp (Real.pi * |s₃.im| / 2)) *
            ((1 + |y|) ^ B₁ * (1 + |y|) ^ B₂ *
              (Real.exp (-Real.pi * |y| / 2) * Real.exp (-Real.pi * |y| / 2))) :=
          hprod.trans_eq (by ring)
      _ ≤ Ctail * Real.exp (-|y|) :=
          (mul_le_mul_of_nonneg_left hrpow_exp (by positivity)).trans_eq (by dsimp [Ctail]; ring)
      _ ≤ Ctot * Real.exp (-|y|) := by
          gcongr; dsimp [Ctot]; linarith [mul_nonneg (le_max_right Ccpt 0) (Real.exp_pos T₀).le]
  · have hm : ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) *
        Complex.Gamma (s₃ - ((σ : ℂ) + (y : ℂ) * Complex.I)) / Complex.Gamma s₃‖ ≤ max Ccpt 0 :=
      (hCcpt y (abs_le.mp hy.le)).trans (le_max_left Ccpt 0)
    have hexp : 1 ≤ Real.exp T₀ * Real.exp (-|y|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.Gamma (s₃ - ((σ : ℂ) + (y : ℂ) * Complex.I)) / Complex.Gamma s₃‖
        ≤ max Ccpt 0 * (Real.exp T₀ * Real.exp (-|y|)) :=
          hm.trans (le_mul_of_one_le_right (le_max_right _ _) hexp)
      _ = (max Ccpt 0 * Real.exp T₀) * Real.exp (-|y|) := by ring
      _ ≤ Ctot * Real.exp (-|y|) := by gcongr; dsimp [Ctot]; linarith [(by positivity : 0 ≤ Ctail)]

private lemma one_add_neg_cpow_eq_vertical_integral {s₃ : ℂ} {c x : ℝ} (hx : 0 < x)
    (hc_lt : c < 0) (hc_gt : -s₃.re < c) :
    ((1 + x : ℝ) : ℂ) ^ (-s₃) =
      (1 / (2 * Real.pi)) * (Complex.Gamma s₃)⁻¹ *
        ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.Gamma (s₃ + ((c : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.Gamma (-((c : ℂ) + (t : ℂ) * Complex.I)) := by
  let g : ℝ → ℂ := fun u ↦ if 0 < u then ((1 + u : ℝ) : ℂ) ^ (-s₃) else 0
  let σ : ℝ := -c
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hσs : σ < s₃.re := by dsimp [σ]; linarith
  have hmc : MellinConvergent g σ := mellinConvergent_one_add_neg_cpow hσ0 hσs
  have hvi : VerticalIntegrable (mellin g) σ := by
    rw [VerticalIntegrable]
    have hcongr : (fun y : ℝ ↦ mellin g ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        fun y : ℝ ↦ Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.Gamma (s₃ - ((σ : ℂ) + (y : ℂ) * Complex.I)) / Complex.Gamma s₃ := by
      ext y; exact mellin_one_add_neg_cpow (by simpa using hσ0) (by simpa using hσs)
    rw [hcongr]; exact verticalIntegrable_betaRatio hσ0 hσs
  have hgx : ContinuousAt g x := by
    have hc : ContinuousAt (fun u : ℝ ↦ ((1 + u : ℝ) : ℂ) ^ (-s₃)) x :=
      ContinuousAt.cpow
        (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id))
        continuousAt_const (Complex.ofReal_mem_slitPlane.mpr (by linarith))
    exact hc.congr (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun u (hu : 0 < u) ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd hu h).symm)
  have hinv := mellinInv_mellin_eq σ g hx hmc hvi hgx
  have hgx_val : g x = ((1 + x : ℝ) : ℂ) ^ (-s₃) := ite_eq_left_iff.mpr fun h ↦ absurd hx h
  rw [hgx_val, mellinInv, Complex.real_smul] at hinv
  rw [← hinv]
  have hneg_chg : (∫ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) •
      mellin g ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ t : ℝ, (x : ℂ) ^ (-((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) •
        mellin g ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) :=
    (integral_neg_eq_self (μ := volume)
      (fun y : ℝ ↦ (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) •
        mellin g ((σ : ℂ) + (y : ℂ) * Complex.I))).symm
  rw [hneg_chg]
  have hcongr : (∫ t : ℝ, (x : ℂ) ^ (-((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) •
      mellin g ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) =
      (Complex.Gamma s₃)⁻¹ * ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
        Complex.Gamma (s₃ + ((c : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma (-((c : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have hm := mellin_one_add_neg_cpow (s₃ := s₃) (w := (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)
      (by simp [hσ0]) (by simp [hσs])
    have heq0 : (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = -((c : ℂ) + (t : ℂ) * Complex.I) := by
      dsimp [σ]; push_cast; ring
    have heq1 : -((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = (c : ℂ) + (t : ℂ) * Complex.I := by
      rw [heq0, neg_neg]
    have heq2 : s₃ - ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
        s₃ + ((c : ℂ) + (t : ℂ) * Complex.I) := by
      rw [heq0, sub_neg_eq_add]
    dsimp only [g]
    rw [smul_eq_mul, hm, heq1, heq2, heq0, div_eq_mul_inv]
    ring
  rw [hcongr]
  push_cast; ring

private lemma summable_cpow_neg {w : ℂ} (hw : 1 < w.re) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℂ) ^ (-w))) := by
  have hs := (Complex.summable_one_div_nat_cpow (p := w)).mpr hw
  rw [← summable_nat_add_iff 1] at hs
  refine hs.congr fun n ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, one_div, cpow_neg]

private lemma riemannZeta_eq_tsum_cpow_neg {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w = ∑' n : ℕ, ((n + 1 : ℂ) ^ (-w)) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
  refine tsum_congr fun n ↦ ?_
  rw [one_div, cpow_neg]

private lemma mbIntegral_neg_half_eq_tsum_box {s₁ s₂ s₃ : ℂ}
    (hs₁ : 2 < s₁.re) (hs₂ : 2 < s₂.re) (hs₃ : 4 < s₃.re) :
    (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ (-1 / 2) =
      ∑' mn : ℕ × ℕ,
        ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) * ((mn.1 + mn.2 + 2 : ℂ) ^ (-s₃)) := by
  let c : ℝ := -1 / 2
  have hc_lt : c < 0 := by norm_num
  have hc_gt : -s₃.re < c := by dsimp [c]; linarith
  let term : ℕ × ℕ → ℝ → ℂ := fun mn t ↦
    let z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    ((mn.1 + 1 : ℂ) ^ (-(s₁ + s₃ + z))) * ((mn.2 + 1 : ℂ) ^ (-(s₂ - z))) *
      Complex.Gamma (s₃ + z) * Complex.Gamma (-z)
  have hterm_rewrite : ∀ (mn : ℕ × ℕ) (t : ℝ),
      let x : ℝ := ((mn.2 : ℝ) + 1) / ((mn.1 : ℝ) + 1)
      term mn t =
        (((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) * ((mn.1 + 1 : ℂ) ^ (-s₃))) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
            Complex.Gamma (s₃ + ((c : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.Gamma (-((c : ℂ) + (t : ℂ) * Complex.I))) := fun mn t ↦ by
    intro x
    let z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hm1_pos : (0 : ℝ) < (mn.1 : ℝ) + 1 := by positivity
    have hn1_pos : (0 : ℝ) < (mn.2 : ℝ) + 1 := by positivity
    have hm1_ne : ((mn.1 : ℂ) + 1) ≠ 0 := by exact_mod_cast hm1_pos.ne'
    have hn1_ne : ((mn.2 : ℂ) + 1) ≠ 0 := by exact_mod_cast hn1_pos.ne'
    have hx_cpow : (x : ℂ) ^ z = ((mn.2 + 1 : ℂ) ^ z) * ((mn.1 + 1 : ℂ) ^ (-z)) := by
      have hx_eq : x = ((mn.2 : ℝ) + 1) * ((mn.1 : ℝ) + 1)⁻¹ := div_eq_mul_inv _ _
      rw [hx_eq, ofReal_mul, mul_cpow_ofReal_nonneg hn1_pos.le (by positivity)]
      have hm_cast : (((mn.1 : ℝ) + 1 : ℝ) : ℂ) = (mn.1 + 1 : ℂ) := by push_cast; ring
      have hn_cast : (((mn.2 : ℝ) + 1 : ℝ) : ℂ) = (mn.2 + 1 : ℂ) := by push_cast; ring
      rw [ofReal_inv, inv_cpow_ofReal_nonneg hm1_pos.le, ← cpow_neg, hm_cast, hn_cast]
    have hm_split : ((mn.1 + 1 : ℂ) ^ (-(s₁ + s₃ + z))) =
        ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.1 + 1 : ℂ) ^ (-s₃)) * ((mn.1 + 1 : ℂ) ^ (-z)) := by
      rw [← cpow_add _ _ hm1_ne, ← cpow_add _ _ hm1_ne]; congr 1; ring
    have hn_split : ((mn.2 + 1 : ℂ) ^ (-(s₂ - z))) =
        ((mn.2 + 1 : ℂ) ^ (-s₂)) * ((mn.2 + 1 : ℂ) ^ z) := by
      rw [← cpow_add _ _ hn1_ne]; congr 1; ring
    dsimp only [term]
    rw [hm_split, hn_split, hx_cpow]
    ring
  have hterm_int_eq : ∀ mn : ℕ × ℕ,
      (1 / (2 * Real.pi)) * (Complex.Gamma s₃)⁻¹ * (∫ t : ℝ, term mn t) =
        ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) *
          ((mn.1 + mn.2 + 2 : ℂ) ^ (-s₃)) := fun mn ↦ by
    let x : ℝ := ((mn.2 : ℝ) + 1) / ((mn.1 : ℝ) + 1)
    have hm1_pos : (0 : ℝ) < (mn.1 : ℝ) + 1 := by positivity
    have hn1_pos : (0 : ℝ) < (mn.2 : ℝ) + 1 := by positivity
    have hx_pos : 0 < x := div_pos hn1_pos hm1_pos
    have hcongr : (∫ t : ℝ, term mn t) =
        (((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) * ((mn.1 + 1 : ℂ) ^ (-s₃))) *
          ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
            Complex.Gamma (s₃ + ((c : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.Gamma (-((c : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ hterm_rewrite mn t)
    have hmellin_inv := one_add_neg_cpow_eq_vertical_integral hx_pos hc_lt hc_gt
    have h1x_sum : ((mn.1 + 1 : ℂ) ^ (-s₃)) * (((1 + x : ℝ) : ℂ) ^ (-s₃)) =
        ((mn.1 + mn.2 + 2 : ℂ) ^ (-s₃)) := by
      have hm_cast : (((mn.1 : ℝ) + 1 : ℝ) : ℂ) = (mn.1 + 1 : ℂ) := by push_cast; ring
      rw [← hm_cast, ← mul_cpow_ofReal_nonneg hm1_pos.le (by positivity)]
      congr 1; dsimp [x]
      have hne : ((mn.1 : ℂ) + 1) ≠ 0 := by exact_mod_cast hm1_pos.ne'
      push_cast; field_simp [hne]; ring
    rw [hcongr]
    calc (1 / (2 * Real.pi)) * (Complex.Gamma s₃)⁻¹ *
          ((((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) * ((mn.1 + 1 : ℂ) ^ (-s₃))) *
            ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
              Complex.Gamma (s₃ + ((c : ℂ) + (t : ℂ) * Complex.I)) *
              Complex.Gamma (-((c : ℂ) + (t : ℂ) * Complex.I)))
        = ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) *
            (((mn.1 + 1 : ℂ) ^ (-s₃)) *
              ((1 / (2 * Real.pi)) * (Complex.Gamma s₃)⁻¹ *
                ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
                  Complex.Gamma (s₃ + ((c : ℂ) + (t : ℂ) * Complex.I)) *
                  Complex.Gamma (-((c : ℂ) + (t : ℂ) * Complex.I)))) := by ring
      _ = ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) *
            (((mn.1 + 1 : ℂ) ^ (-s₃)) * (((1 + x : ℝ) : ℂ) ^ (-s₃))) := by rw [← hmellin_inv]
      _ = ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) *
            ((mn.1 + mn.2 + 2 : ℂ) ^ (-s₃)) := by rw [h1x_sum]
  let g_ker : ℝ → ℝ := fun t ↦
    ‖Complex.Gamma (s₃ + ((c : ℂ) + (t : ℂ) * Complex.I)) *
      Complex.Gamma (-((c : ℂ) + (t : ℂ) * Complex.I))‖
  have hg_int : Integrable g_ker := by
    have hvi := verticalIntegrable_betaRatio (s₃ := s₃) (σ := -c) (by dsimp [c]; norm_num)
      (by dsimp [c]; linarith)
    rw [VerticalIntegrable] at hvi
    have hs₃_ne : Complex.Gamma s₃ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hmul := (hvi.comp_neg.const_mul (Complex.Gamma s₃)).norm
    refine hmul.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [g_ker]
    have h1 : ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
        -((c : ℂ) + (t : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, sub_neg_eq_add]
    congr 1; field_simp [hs₃_ne]
  have hp1 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(s₁.re + s₃.re + c))) := by
    have hs := (Real.summable_one_div_nat_rpow (p := s₁.re + s₃.re + c)).mpr
      (by dsimp [c]; linarith)
    rw [← summable_nat_add_iff 1] at hs
    exact hs.congr fun m ↦ by
      rw [Nat.cast_add, Nat.cast_one, one_div, Real.rpow_neg (by positivity)]
  have hp2 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(s₂.re - c))) := by
    have hs := (Real.summable_one_div_nat_rpow (p := s₂.re - c)).mpr (by dsimp [c]; linarith)
    rw [← summable_nat_add_iff 1] at hs
    exact hs.congr fun n ↦ by
      rw [Nat.cast_add, Nat.cast_one, one_div, Real.rpow_neg (by positivity)]
  have hp_prod : Summable (fun mn : ℕ × ℕ ↦
      ((mn.1 : ℝ) + 1) ^ (-(s₁.re + s₃.re + c)) * ((mn.2 : ℝ) + 1) ^ (-(s₂.re - c))) :=
    Summable.mul_of_nonneg hp1 hp2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hnorm_term : ∀ (mn : ℕ × ℕ) (t : ℝ),
      ‖term mn t‖ =
        (((mn.1 : ℝ) + 1) ^ (-(s₁.re + s₃.re + c)) * ((mn.2 : ℝ) + 1) ^ (-(s₂.re - c))) *
          g_ker t := fun mn t ↦ by
    dsimp [term, g_ker]
    have hm_cast : ((mn.1 + 1 : ℂ)) = (((mn.1 : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hn_cast : ((mn.2 + 1 : ℂ)) = (((mn.2 : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, norm_mul, norm_mul, norm_mul (Complex.Gamma _) (Complex.Gamma _),
      hm_cast, hn_cast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp only [neg_re, add_re, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    ring
  have hterm_int : ∀ mn : ℕ × ℕ, Integrable (term mn) := fun mn ↦ by
    have hcont : Continuous (term mn) := by
      dsimp [term]
      have hm_cast : ((mn.1 + 1 : ℂ)) = (((mn.1 : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      have hn_cast : ((mn.2 + 1 : ℂ)) = (((mn.2 : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      have hc1 : Continuous (fun t : ℝ ↦
          ((mn.1 + 1 : ℂ) ^ (-(s₁ + s₃ + ((c : ℂ) + (t : ℂ) * Complex.I))))) :=
        continuous_iff_continuousAt.mpr fun t ↦
          ContinuousAt.cpow continuousAt_const (by fun_prop)
            (by rw [hm_cast]; exact Complex.ofReal_mem_slitPlane.mpr (by positivity))
      have hc2 : Continuous (fun t : ℝ ↦
          ((mn.2 + 1 : ℂ) ^ (-(s₂ - ((c : ℂ) + (t : ℂ) * Complex.I))))) :=
        continuous_iff_continuousAt.mpr fun t ↦
          ContinuousAt.cpow continuousAt_const (by fun_prop)
            (by rw [hn_cast]; exact Complex.ofReal_mem_slitPlane.mpr (by positivity))
      have hc3 : Continuous (fun t : ℝ ↦ Complex.Gamma (s₃ + ((c : ℂ) + (t : ℂ) * Complex.I))) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (Complex.differentiableAt_Gamma _ fun m hm ↦ by
            have hre := congrArg Complex.re hm
            simp only [c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, neg_re, natCast_re] at hre
            linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp (by fun_prop)
      have hc4 : Continuous (fun t : ℝ ↦ Complex.Gamma (-((c : ℂ) + (t : ℂ) * Complex.I))) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (Complex.differentiableAt_Gamma _ fun m hm ↦ by
            have hre := congrArg Complex.re hm
            simp only [c, neg_add, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
              I_im, mul_one, sub_self, neg_zero, add_zero, natCast_re] at hre
            linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp (by fun_prop)
      exact ((hc1.mul hc2).mul hc3).mul hc4
    exact (hg_int.const_mul
      (((mn.1 : ℝ) + 1) ^ (-(s₁.re + s₃.re + c)) * ((mn.2 : ℝ) + 1) ^ (-(s₂.re - c)))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ (hnorm_term mn t).le)
  have hsum_int_norm : Summable (fun mn : ℕ × ℕ ↦ ∫ t : ℝ, ‖term mn t‖) := by
    refine (hp_prod.mul_right (∫ t : ℝ, g_ker t)).congr fun mn ↦ ?_
    simp_rw [hnorm_term mn, integral_const_mul]
  have hfubini := integral_tsum_of_summable_integral_norm hterm_int hsum_int_norm
  have hpointwise : ∀ t : ℝ,
      (∑' mn : ℕ × ℕ, term mn t) =
        mordellTornheimMBIntegrand s₁ s₂ s₃ ((c : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    let z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hz1 : 1 < (s₁ + s₃ + z).re := by
      simp only [z, c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]; linarith
    have hz2 : 1 < (s₂ - z).re := by
      simp only [z, c, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]; linarith
    have hsm1_norm := (summable_cpow_neg hz1).norm
    have hsm2_norm := (summable_cpow_neg hz2).norm
    have hprod_sum : (∑' mn : ℕ × ℕ, ((mn.1 + 1 : ℂ) ^ (-(s₁ + s₃ + z))) *
        ((mn.2 + 1 : ℂ) ^ (-(s₂ - z)))) =
        riemannZeta (s₁ + s₃ + z) * riemannZeta (s₂ - z) := by
      rw [riemannZeta_eq_tsum_cpow_neg hz1, riemannZeta_eq_tsum_cpow_neg hz2,
        tsum_mul_tsum_of_summable_norm hsm1_norm hsm2_norm]
    calc (∑' mn : ℕ × ℕ, term mn t)
        = (∑' mn : ℕ × ℕ, ((mn.1 + 1 : ℂ) ^ (-(s₁ + s₃ + z))) *
            ((mn.2 + 1 : ℂ) ^ (-(s₂ - z))) * (Complex.Gamma (s₃ + z) * Complex.Gamma (-z))) :=
          tsum_congr fun mn ↦ by dsimp [term, z]; ring
      _ = (∑' mn : ℕ × ℕ, ((mn.1 + 1 : ℂ) ^ (-(s₁ + s₃ + z))) *
            ((mn.2 + 1 : ℂ) ^ (-(s₂ - z)))) * (Complex.Gamma (s₃ + z) * Complex.Gamma (-z)) :=
          tsum_mul_right
      _ = mordellTornheimMBIntegrand s₁ s₂ s₃ z := by
          rw [hprod_sum, mordellTornheimMBIntegrand_apply]; ring
  rw [mordellTornheimMBIntegral_def, show (-1 / 2 : ℝ) = c from rfl]
  simp_rw [← hpointwise]
  rw [← hfubini, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun mn ↦ ?_
  rw [← hterm_int_eq mn]; ring

end MellinBeta

/-! ### Box Contour Shift and Main Continuation Theorems -/

section BoxAndSwap

private lemma box_line_poleFree {s₁ s₂ s₃ : ℂ} {c_line : ℝ}
    (h1 : 0 < s₃.re + c_line) (h2 : ∀ n : ℕ, c_line ≠ (n : ℝ))
    (h3 : 1 < s₁.re + s₃.re + c_line) (h4 : s₂.re - c_line ≠ 1) (t : ℝ) :
    let z := (c_line : ℂ) + (t : ℂ) * Complex.I
    (∀ n : ℕ, s₃ + z ≠ -(n : ℂ)) ∧ (∀ n : ℕ, -z ≠ -(n : ℂ)) ∧
      s₁ + s₃ + z ≠ 1 ∧ s₂ - z ≠ 1 := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre := congrArg Complex.re hn
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · have hre := congrArg Complex.re hn
    simp only [neg_add, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, neg_zero, add_zero, natCast_re] at hre
    exact h2 n (by linarith)
  · have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, one_re] at hre
    linarith
  · have hre := congrArg Complex.re h
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, one_re] at hre
    exact h4 hre

private lemma gamma_zero_shift_box {s₁ s₂ s₃ : ℂ} (hs₁ : 2 < s₁.re) (hs₂ : 2 < s₂.re)
    (hs₃ : 4 < s₃.re) :
    (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ (-1 / 2) =
      (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ (1 / 2) +
        riemannZeta (s₁ + s₃) * riemannZeta s₂ := by
  let h : ℂ → ℂ := fun z ↦ Complex.Gamma (s₃ + z) * Complex.Gamma (1 - z) *
    riemannZeta (s₁ + s₃ + z) * riemannZeta (s₂ - z)
  let δ : ℝ := 1 / 4
  have h_diff : DifferentiableOn ℂ h {z : ℂ | -1 / 2 - δ < z.re ∧ z.re < 1 / 2 + δ} :=
    fun z hz ↦ by
      have hz1 : -3 / 4 < z.re := by dsimp [δ] at hz; linarith [hz.1]
      have hz2 : z.re < 3 / 4 := by dsimp [δ] at hz; linarith [hz.2]
      have hd1 : DifferentiableAt ℂ (fun w ↦ Complex.Gamma (s₃ + w)) z :=
        (Complex.differentiableAt_Gamma _ fun n hn ↦ by
          have hre := congrArg Complex.re hn
          simp only [add_re, neg_re, natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) n]).comp z (by fun_prop)
      have hd2 : DifferentiableAt ℂ (fun w ↦ Complex.Gamma (1 - w)) z :=
        (Complex.differentiableAt_Gamma _ fun n hn ↦ by
          have hre := congrArg Complex.re hn
          simp only [sub_re, one_re, neg_re, natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) n]).comp z (by fun_prop)
      have hd3 : DifferentiableAt ℂ (fun w ↦ riemannZeta (s₁ + s₃ + w)) z :=
        (differentiableAt_riemannZeta fun h1 ↦ by
          have hre := congrArg Complex.re h1; simp only [add_re, one_re] at hre
          linarith).comp z (by fun_prop)
      have hd4 : DifferentiableAt ℂ (fun w ↦ riemannZeta (s₂ - w)) z :=
        (differentiableAt_riemannZeta fun h1 ↦ by
          have hre := congrArg Complex.re h1; simp only [sub_re, one_re] at hre
          linarith).comp z (by fun_prop)
      exact (((hd1.fun_mul hd2).fun_mul hd3).fun_mul hd4).differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ (fun z ↦ -dslope h 0 z)
      {z : ℂ | -1 / 2 - δ < z.re ∧ z.re < 1 / 2 + δ} := by
    have hopen : IsOpen {z : ℂ | -1 / 2 - δ < z.re ∧ z.re < 1 / 2 + δ} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have h0 : (0 : ℂ) ∈ {z : ℂ | -1 / 2 - δ < z.re ∧ z.re < 1 / 2 + δ} := by
      simp only [mem_ofPred_eq, zero_re, δ]; norm_num
    exact ((Complex.differentiableOn_dslope (hopen.mem_nhds h0)).mpr h_diff).neg
  have hFG : ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 1 / 2 → z ≠ 0 →
      -dslope h 0 z = mordellTornheimMBIntegrand s₁ s₂ s₃ z - (-h 0) / (z - 0) :=
    fun z _ _ hz0 ↦ by
      have hg1 : Complex.Gamma (1 - z) = (-z) * Complex.Gamma (-z) := by
        simpa [sub_eq_add_neg, add_comm] using Complex.Gamma_add_one (-z) (neg_ne_zero.mpr hz0)
      have hg_inv : Complex.Gamma (-z) = -(Complex.Gamma (1 - z) / z) := by
        have h1 : Complex.Gamma (-z) * (-z) = Complex.Gamma (1 - z) := by rw [mul_comm, ← hg1]
        rw [eq_div_of_mul_eq (neg_ne_zero.mpr hz0) h1]; ring
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, mordellTornheimMBIntegrand_apply, hg_inv]
      dsimp [h]; field_simp [hz0]; ring
  have hpole_line : ∀ (c_line : ℝ), (c_line = -1 / 2 ∨ c_line = 1 / 2) → ∀ t : ℝ,
      let z := (c_line : ℂ) + (t : ℂ) * Complex.I
      (∀ n : ℕ, s₃ + z ≠ -(n : ℂ)) ∧ (∀ n : ℕ, -z ≠ -(n : ℂ)) ∧
        s₁ + s₃ + z ≠ 1 ∧ s₂ - z ≠ 1 := fun c_line hc t ↦ by
    have hc_bounds : -1 / 2 ≤ c_line ∧ c_line ≤ 1 / 2 ∧ c_line ≠ 0 := by
      rcases hc with rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num⟩
    refine box_line_poleFree (by linarith) (fun n hn ↦ ?_) (by linarith) (by linarith) t
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp only [Nat.cast_zero] at hn; exact hc_bounds.2.2 hn
    · linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn_pos]
  have hhoriz := tendstoUniformlyOn_mordellTornheimMBIntegrand s₁ s₂ s₃
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
  have hshift := integral_vertical_shift_simple_pole (a := -1 / 2) (b := 1 / 2) (δ := δ)
    (z₀ := 0) (R := -h 0) (by norm_num) (by dsimp [δ]; norm_num)
    (by rw [zero_re]; norm_num) (by rw [zero_re]; norm_num)
    hG_diff hFG
    (integrable_mordellTornheimMBIntegrand_of_poleFree (hpole_line (-1 / 2) (Or.inl rfl)))
    (integrable_mordellTornheimMBIntegrand_of_poleFree (hpole_line (1 / 2) (Or.inr rfl)))
    hhoriz.1 hhoriz.2
  rw [← mordellTornheimMBIntegral_def, ← mordellTornheimMBIntegral_def] at hshift
  have hmul := congrArg ((Complex.Gamma s₃)⁻¹ * ·) hshift
  have hs₃_ne : Complex.Gamma s₃ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hh0 : (Complex.Gamma s₃)⁻¹ * (-(-h 0)) = riemannZeta (s₁ + s₃) * riemannZeta s₂ := by
    dsimp [h]; rw [add_zero, sub_zero, Complex.Gamma_one, mul_one, add_zero, sub_zero]
    field_simp [hs₃_ne]
  rw [mul_sub] at hmul
  linear_combination hmul + hh0

private lemma gamma_one_shift_box {s₁ s₂ s₃ : ℂ} (hs₁ : 2 < s₁.re) (hs₂_lo : 2 < s₂.re)
    (hs₂_hi : s₂.re < 9 / 4) (hs₃ : 4 < s₃.re) :
    let b : ℝ := (1 + (s₂.re - 1)) / 2
    (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ (1 / 2) =
      (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ b +
        Ring.choose (-s₃) 1 * riemannZeta (s₁ + s₃ + 1) * riemannZeta (s₂ - 1) := by
  intro b
  let h : ℂ → ℂ := fun z ↦ -Complex.Gamma (s₃ + z) * Complex.Gamma (2 - z) / z *
    riemannZeta (s₁ + s₃ + z) * riemannZeta (s₂ - z)
  let δ : ℝ := (s₂.re - 2) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hb_gt1 : 1 < b := by dsimp [b]; linarith
  have hb_lt_s2 : b + δ < s₂.re - 1 := by dsimp [b, δ]; linarith
  have hb_lt_2 : b + δ < 2 := by dsimp [b, δ]; linarith
  have ha_gt_0 : 0 < 1 / 2 - δ := by dsimp [δ]; linarith
  have hopen : IsOpen {z : ℂ | 1 / 2 - δ < z.re ∧ z.re < b + δ} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have h1_mem : (1 : ℂ) ∈ {z : ℂ | 1 / 2 - δ < z.re ∧ z.re < b + δ} := by
    simp only [mem_ofPred_eq, one_re]; exact ⟨by dsimp [δ]; linarith, by linarith⟩
  have hh_diff : DifferentiableOn ℂ h {z : ℂ | 1 / 2 - δ < z.re ∧ z.re < b + δ} :=
    fun z hz ↦ by
      have hz1 : 0 < z.re := lt_trans ha_gt_0 hz.1
      have hz2 : z.re < b + δ := hz.2
      have hd1 : DifferentiableAt ℂ (fun w ↦ Complex.Gamma (s₃ + w)) z :=
        (Complex.differentiableAt_Gamma _ fun n hn ↦ by
          have hre := congrArg Complex.re hn; simp only [add_re, neg_re, natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) n]).comp z (by fun_prop)
      have hd2 : DifferentiableAt ℂ (fun w ↦ Complex.Gamma (2 - w)) z :=
        (Complex.differentiableAt_Gamma _ fun n hn ↦ by
          have hre := congrArg Complex.re hn
          simp only [sub_re, neg_re, natCast_re] at hre
          have h2re : ((2 : ℂ)).re = 2 := rfl
          linarith [Nat.cast_nonneg (α := ℝ) n]).comp z (by fun_prop)
      have hdz : z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hz1; linarith
      have hd3 : DifferentiableAt ℂ (fun w ↦ riemannZeta (s₁ + s₃ + w)) z :=
        (differentiableAt_riemannZeta fun h1 ↦ by
          have hre := congrArg Complex.re h1; simp only [add_re, one_re] at hre
          linarith).comp z (by fun_prop)
      have hd4 : DifferentiableAt ℂ (fun w ↦ riemannZeta (s₂ - w)) z :=
        (differentiableAt_riemannZeta fun h1 ↦ by
          have hre := congrArg Complex.re h1; simp only [sub_re, one_re] at hre
          linarith).comp z (by fun_prop)
      exact (((((hd1.fun_neg).fun_mul hd2).fun_div differentiableAt_id hdz).fun_mul hd3).fun_mul
        hd4).differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ (fun z ↦ -dslope h 1 z)
      {z : ℂ | 1 / 2 - δ < z.re ∧ z.re < b + δ} :=
    ((Complex.differentiableOn_dslope (hopen.mem_nhds h1_mem)).mpr hh_diff).neg
  have hFG : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ b → z ≠ 1 →
      -dslope h 1 z = mordellTornheimMBIntegrand s₁ s₂ s₃ z - (-h 1) / (z - 1) :=
    fun z hz1 _ hz_ne1 ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hz1; linarith
      have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
      have hneg0 : -z ≠ 0 := neg_ne_zero.mpr hz0
      have hg_step2 : Complex.Gamma (1 - z) = (-z) * Complex.Gamma (-z) := by
        simpa [show -z + 1 = 1 - z by ring] using Complex.Gamma_add_one (-z) hneg0
      have hg_step3 : Complex.Gamma (2 - z) = (1 - z) * Complex.Gamma (1 - z) := by
        have h1z : 1 - z ≠ 0 := fun h0 ↦ hz_ne1 (by linear_combination -h0)
        simpa [show 1 - z + 1 = 2 - z by ring] using Complex.Gamma_add_one (1 - z) h1z
      have hg_rel : Complex.Gamma (-z) = Complex.Gamma (2 - z) / (z * (z - 1)) := by
        rw [hg_step3, hg_step2]
        field_simp [hz0, hsub_ne]; ring
      rw [dslope_of_ne _ hz_ne1, slope_def_field, mordellTornheimMBIntegrand_apply, hg_rel]
      dsimp [h]; field_simp [hz0, hsub_ne]; ring
  have hpole_line : ∀ (c_line : ℝ), (c_line = 1 / 2 ∨ c_line = b) → ∀ t : ℝ,
      let z := (c_line : ℂ) + (t : ℂ) * Complex.I
      (∀ n : ℕ, s₃ + z ≠ -(n : ℂ)) ∧ (∀ n : ℕ, -z ≠ -(n : ℂ)) ∧
        s₁ + s₃ + z ≠ 1 ∧ s₂ - z ≠ 1 := fun c_line hc t ↦ by
    have hc_bounds : 0 < c_line ∧ c_line ≤ b ∧ c_line ≠ 1 := by
      rcases hc with rfl | rfl
      · exact ⟨by norm_num, by dsimp [b]; linarith, by norm_num⟩
      · exact ⟨by linarith, le_rfl, hb_gt1.ne'⟩
    refine box_line_poleFree (by linarith) (fun n hn ↦ ?_) (by linarith) (by linarith) t
    have hn0 : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have hn2 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
    have hn_eq : n = 1 := by omega
    subst hn_eq; simp only [Nat.cast_one] at hn; exact hc_bounds.2.2 hn
  have hab : (1 / 2 : ℝ) < b := by linarith
  have hhoriz := tendstoUniformlyOn_mordellTornheimMBIntegrand s₁ s₂ s₃ hab.le
  have hshift := integral_vertical_shift_simple_pole (a := 1 / 2) (b := b) (δ := δ)
    (z₀ := 1) (R := -h 1) hab hδ (by rw [one_re]; norm_num) (by rw [one_re]; exact hb_gt1)
    hG_diff hFG
    (integrable_mordellTornheimMBIntegrand_of_poleFree (hpole_line (1 / 2) (Or.inl rfl)))
    (integrable_mordellTornheimMBIntegrand_of_poleFree (hpole_line b (Or.inr rfl)))
    hhoriz.1 hhoriz.2
  rw [← mordellTornheimMBIntegral_def, ← mordellTornheimMBIntegral_def] at hshift
  have hmul := congrArg ((Complex.Gamma s₃)⁻¹ * ·) hshift
  have hs₃_ne : Complex.Gamma s₃ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hs₃_ne0 : s₃ ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hs₃; linarith
  have hh1 : (Complex.Gamma s₃)⁻¹ * (-(-h 1)) =
      Ring.choose (-s₃) 1 * riemannZeta (s₁ + s₃ + 1) * riemannZeta (s₂ - 1) := by
    dsimp [h]
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.Gamma_one, mul_one, div_one,
      Complex.Gamma_add_one s₃ hs₃_ne0, Ring.choose_one_right]
    field_simp [hs₃_ne]
  rw [mul_sub] at hmul
  linear_combination hmul + hh1

private lemma zeta_pole_shift_box {s₁ s₂ s₃ : ℂ} (hs₁ : 2 < s₁.re) (hs₂_lo : 2 < s₂.re)
    (hs₂_hi : s₂.re < 9 / 4) (hs₃ : 4 < s₃.re) :
    let a : ℝ := (1 + (s₂.re - 1)) / 2
    (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ a =
      (Complex.Gamma s₃)⁻¹ * mordellTornheimMBIntegral s₁ s₂ s₃ (3 / 2) +
        (Complex.Gamma (s₂ + s₃ - 1) * Complex.Gamma (1 - s₂) / Complex.Gamma s₃) *
          riemannZeta (s₁ + s₂ + s₃ - 1) := by
  intro a
  let z₀ : ℂ := s₂ - 1
  let k : ℂ → ℂ := fun z ↦ Complex.Gamma (s₃ + z) * Complex.Gamma (-z) *
    riemannZeta (s₁ + s₃ + z)
  let δ : ℝ := min ((s₂.re - 2) / 4) ((9 / 4 - s₂.re) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ (s₂.re - 2) / 4 := min_le_left _ _
  have hδ2 : δ ≤ (9 / 4 - s₂.re) / 2 := min_le_right _ _
  have ha_gt1 : 1 < a - δ := by dsimp [a]; linarith
  have hb_lt2 : (3 / 2 : ℝ) + δ < 2 := by linarith
  have hab : a < 3 / 2 := by dsimp [a]; linarith
  let U : Set ℂ := {z : ℂ | a - δ < z.re ∧ z.re < 3 / 2 + δ}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hz₀U : z₀ ∈ U := by
    simp only [U, z₀, mem_ofPred_eq, sub_re, one_re]
    exact ⟨by dsimp [a]; linarith, by linarith⟩
  have hk_diff : DifferentiableOn ℂ k U := fun z hz ↦ by
    have hz1 : 1 < z.re := lt_trans ha_gt1 hz.1
    have hz2 : z.re < 2 := lt_trans hz.2 hb_lt2
    have hd1 : DifferentiableAt ℂ (fun w ↦ Complex.Gamma (s₃ + w)) z :=
      (Complex.differentiableAt_Gamma _ fun n hn ↦ by
        have hre := congrArg Complex.re hn; simp only [add_re, neg_re, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]).comp z (by fun_prop)
    have hd2 : DifferentiableAt ℂ (fun w ↦ Complex.Gamma (-w)) z :=
      (Complex.differentiableAt_Gamma _ fun n hn ↦ by
        have hre := congrArg Complex.re hn; simp only [neg_re, natCast_re] at hre
        have hn1 : 1 < n := by exact_mod_cast (by linarith : (1 : ℝ) < n)
        have hn2 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
        omega).comp z (by fun_prop)
    have hd3 : DifferentiableAt ℂ (fun w ↦ riemannZeta (s₁ + s₃ + w)) z :=
      (differentiableAt_riemannZeta fun h1 ↦ by
        have hre := congrArg Complex.re h1; simp only [add_re, one_re] at hre
        linarith).comp z (by fun_prop)
    exact ((hd1.fun_mul hd2).fun_mul hd3).differentiableWithinAt
  let G : ℂ → ℂ := fun z ↦ -dslope k z₀ z + k z * riemannZeta₀ (s₂ - z)
  have hG_diff : DifferentiableOn ℂ G U := by
    have hdsl := ((Complex.differentiableOn_dslope (hU_open.mem_nhds hz₀U)).mpr hk_diff).neg
    have hrem : DifferentiableOn ℂ (fun z ↦ k z * riemannZeta₀ (s₂ - z)) U :=
      hk_diff.mul fun z _ ↦ ((differentiable_riemannZeta₀ _).comp z (by fun_prop)
        ).differentiableWithinAt
    exact hdsl.add hrem
  have hFG : ∀ z : ℂ, a ≤ z.re → z.re ≤ 3 / 2 → z ≠ z₀ →
      G z = mordellTornheimMBIntegrand s₁ s₂ s₃ z - (-k z₀) / (z - z₀) :=
    fun z _ _ hne ↦ by
      have hs₂z : s₂ - z ≠ 1 := fun h1 ↦ hne (by dsimp [z₀]; linear_combination -h1)
      have hz_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
      have hzeta := riemannZeta_eq_inv_sub_add hs₂z
      have hsub_eq : s₂ - z - 1 = -(z - z₀) := by dsimp [z₀]; ring
      rw [hsub_eq] at hzeta
      dsimp only [G]
      rw [dslope_of_ne _ hne, slope_def_field, mordellTornheimMBIntegrand_apply, hzeta]
      dsimp [k]; field_simp [hz_ne]; ring
  have hpole_line : ∀ (c_line : ℝ), (c_line = a ∨ c_line = 3 / 2) → ∀ t : ℝ,
      let z := (c_line : ℂ) + (t : ℂ) * Complex.I
      (∀ n : ℕ, s₃ + z ≠ -(n : ℂ)) ∧ (∀ n : ℕ, -z ≠ -(n : ℂ)) ∧
        s₁ + s₃ + z ≠ 1 ∧ s₂ - z ≠ 1 := fun c_line hc t ↦ by
    have hc_bounds : 1 < c_line ∧ c_line < 2 ∧ c_line ≠ s₂.re - 1 := by
      rcases hc with rfl | rfl
      · exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith, by dsimp [a]; linarith⟩
      · exact ⟨by norm_num, by norm_num, by linarith⟩
    refine box_line_poleFree (by linarith) (fun n hn ↦ ?_) (by linarith)
      (fun h ↦ hc_bounds.2.2 (by linarith)) t
    have hn1 : 1 < n := by exact_mod_cast (by linarith : (1 : ℝ) < n)
    have hn2 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
    omega
  have hhoriz := tendstoUniformlyOn_mordellTornheimMBIntegrand s₁ s₂ s₃ hab.le
  have hz₀_re : z₀.re = s₂.re - 1 := by dsimp only [z₀]; simp only [sub_re, one_re]
  have hshift := integral_vertical_shift_simple_pole (a := a) (b := 3 / 2) (δ := δ)
    (z₀ := z₀) (R := -k z₀) hab hδ
    (by rw [hz₀_re]; dsimp [a]; linarith) (by rw [hz₀_re]; linarith)
    hG_diff hFG
    (integrable_mordellTornheimMBIntegrand_of_poleFree (hpole_line a (Or.inl rfl)))
    (integrable_mordellTornheimMBIntegrand_of_poleFree (hpole_line (3 / 2) (Or.inr rfl)))
    hhoriz.1 hhoriz.2
  rw [← mordellTornheimMBIntegral_def, ← mordellTornheimMBIntegral_def] at hshift
  have hmul := congrArg ((Complex.Gamma s₃)⁻¹ * ·) hshift
  have hkz0 : (Complex.Gamma s₃)⁻¹ * (-(-k z₀)) =
      (Complex.Gamma (s₂ + s₃ - 1) * Complex.Gamma (1 - s₂) / Complex.Gamma s₃) *
        riemannZeta (s₁ + s₂ + s₃ - 1) := by
    dsimp [k, z₀]
    rw [show s₃ + (s₂ - 1) = s₂ + s₃ - 1 by ring, show -(s₂ - 1) = 1 - s₂ by ring,
      show s₁ + s₃ + (s₂ - 1) = s₁ + s₂ + s₃ - 1 by ring, div_eq_mul_inv]
    ring
  rw [mul_sub] at hmul
  linear_combination hmul + hkz0

private lemma mordellTornheimZeta_eq_tsum_open_box {s₁ s₂ s₃ : ℂ}
    (hs₁_lo : 2 < s₁.re) (hs₂_lo : 2 < s₂.re) (hs₂_hi : s₂.re < 9 / 4) (hs₃_lo : 4 < s₃.re) :
    mordellTornheimZeta s₁ s₂ s₃ =
      ∑' mn : ℕ × ℕ,
        ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) *
          ((mn.1 + mn.2 + 2 : ℂ) ^ (-s₃)) := by
  have hs_dom2 : (s₁, s₂, s₃) ∈ mordellTornheimMBDomain 2 (1 / 2) := by
    simp only [mem_mordellTornheimMBDomain_iff, Nat.cast_ofNat, add_re]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hs_ns : (s₁, s₂, s₃) ∉ mordellTornheimSingularSet := by
    rw [mem_mordellTornheimSingularSet_iff]
    push Not
    refine ⟨fun h ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · have hre := congrArg Complex.re h
      have h2re : ((2 : ℂ)).re = 2 := rfl
      simp only [add_re] at hre; linarith
    · have hre := congrArg Complex.re hl; simp only [add_re, sub_re, one_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) l]
    · have hre := congrArg Complex.re hl; simp only [add_re, sub_re, one_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) l]
  have hs₂_ne : ∀ k : ℕ, k < 2 → s₂ ≠ (k + 1 : ℂ) := fun k hk h ↦ by
    have hre := congrArg Complex.re h; simp only [add_re, natCast_re, one_re] at hre
    have hk_le : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
    linarith
  have hmemb := mordellTornheimZeta_eq_mellinBarnes (M := 2) (η := 1 / 2)
    (by omega) (by norm_num) (by norm_num) hs_dom2 hs_ns hs₂_ne
  rw [hmemb, mordellTornheimMBRaw_def, ← mbIntegral_neg_half_eq_tsum_box hs₁_lo hs₂_lo hs₃_lo]
  have hsh0 := gamma_zero_shift_box hs₁_lo hs₂_lo hs₃_lo
  have hsh1 := gamma_one_shift_box hs₁_lo hs₂_lo hs₂_hi hs₃_lo
  have hshz := zeta_pole_shift_box hs₁_lo hs₂_lo hs₂_hi hs₃_lo
  dsimp only at hsh1 hshz
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, add_zero, sub_zero, Ring.choose_zero_right, one_mul, Nat.cast_one]
  rw [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num]
  linear_combination -(hsh0 + hsh1 + hshz)

/-- **Beta--Mellin Box Dirichlet Series Identity**: on the open complex box
`3 < s₁.re < 4`, `2 < s₂.re < 9 / 4`, `4 < s₃.re < 5`, the global continuation
`mordellTornheimZeta s₁ s₂ s₃` agrees with the convergent double Dirichlet series. -/
theorem mordellTornheimZeta_eq_tsum_box {s₁ s₂ s₃ : ℂ}
    (hs₁_lo : 3 < s₁.re) (_hs₁_hi : s₁.re < 4)
    (hs₂_lo : 2 < s₂.re) (hs₂_hi : s₂.re < 9 / 4)
    (hs₃_lo : 4 < s₃.re) (_hs₃_hi : s₃.re < 5) :
    mordellTornheimZeta s₁ s₂ s₃ =
      ∑' mn : ℕ × ℕ,
        ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂)) *
          ((mn.1 + mn.2 + 2 : ℂ) ^ (-s₃)) :=
  mordellTornheimZeta_eq_tsum_open_box (by linarith) hs₂_lo hs₂_hi hs₃_lo

/-- Global `(s₁, s₂)`-swap symmetry of `MultipleZeta.mordellTornheimZeta` across all of `ℂ³`. -/
theorem mordellTornheimZeta_swap (s₁ s₂ s₃ : ℂ) :
    mordellTornheimZeta s₁ s₂ s₃ = mordellTornheimZeta s₂ s₁ s₃ := by
  by_cases hs : (s₁, s₂, s₃) ∈ mordellTornheimSingularSet
  · have hs' : (s₂, s₁, s₃) ∈ mordellTornheimSingularSet :=
      (mordellTornheimSingularSet_swap_iff s₁ s₂ s₃).mp hs
    rw [mordellTornheimZeta_of_mem_singularSet hs, mordellTornheimZeta_of_mem_singularSet hs']
  · have hswap_diff : Differentiable ℂ (fun s : ℂ × ℂ × ℂ ↦ (s.2.1, s.1, s.2.2)) := by fun_prop
    have hf_an : AnalyticOnNhd ℂ (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimZeta s.1 s.2.1 s.2.2)
        mordellTornheimSingularSetᶜ :=
      differentiableOn_mordellTornheimZeta.analyticOnNhd_of_finiteDimensional
        isOpen_compl_mordellTornheimSingularSet
    have hg_diff : DifferentiableOn ℂ (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimZeta s.2.1 s.1 s.2.2)
        mordellTornheimSingularSetᶜ :=
      differentiableOn_mordellTornheimZeta.comp hswap_diff.differentiableOn fun s hs_mem ↦ by
        rw [mem_compl_iff] at hs_mem ⊢
        exact fun h ↦ hs_mem ((mordellTornheimSingularSet_swap_iff s.1 s.2.1 s.2.2).mpr h)
    have hg_an : AnalyticOnNhd ℂ (fun s : ℂ × ℂ × ℂ ↦ mordellTornheimZeta s.2.1 s.1 s.2.2)
        mordellTornheimSingularSetᶜ :=
      hg_diff.analyticOnNhd_of_finiteDimensional isOpen_compl_mordellTornheimSingularSet
    let B : Set (ℂ × ℂ × ℂ) :=
      {w | 2 < w.1.re ∧ w.1.re < 9 / 4 ∧ 2 < w.2.1.re ∧ w.2.1.re < 9 / 4 ∧ 4 < w.2.2.re}
    have hB_open : IsOpen B :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter <|
      (isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const).inter <|
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_fst.comp continuous_snd))).inter <|
      (isOpen_lt (Complex.continuous_re.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter <|
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_snd.comp continuous_snd)))
    let p₀ : ℂ × ℂ × ℂ := (17 / 8, 17 / 8, 9 / 2)
    have hp₀_re1 : p₀.1.re = 17 / 8 := by dsimp [p₀]; norm_num
    have hp₀_re2 : p₀.2.1.re = 17 / 8 := by dsimp [p₀]; norm_num
    have hp₀_re3 : p₀.2.2.re = 9 / 2 := by dsimp [p₀]; norm_num
    have hp₀B : p₀ ∈ B := by
      simp only [B, mem_ofPred_eq, hp₀_re1, hp₀_re2, hp₀_re3]
      norm_num
    have hp₀_reg : p₀ ∈ mordellTornheimSingularSetᶜ := by
      rw [mem_compl_iff, mem_mordellTornheimSingularSet_iff]
      push Not
      refine ⟨fun h ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
      · have hre := congrArg Complex.re h
        have h2re : ((2 : ℂ)).re = 2 := rfl
        simp only [add_re, hp₀_re1, hp₀_re2, hp₀_re3] at hre; linarith
      · have hre := congrArg Complex.re hl
        simp only [add_re, sub_re, one_re, natCast_re, hp₀_re1, hp₀_re3] at hre
        linarith [Nat.cast_nonneg (α := ℝ) l]
      · have hre := congrArg Complex.re hl
        simp only [add_re, sub_re, one_re, natCast_re, hp₀_re2, hp₀_re3] at hre
        linarith [Nat.cast_nonneg (α := ℝ) l]
    have hev : (fun w : ℂ × ℂ × ℂ ↦ mordellTornheimZeta w.1 w.2.1 w.2.2) =ᶠ[𝓝 p₀]
        fun w ↦ mordellTornheimZeta w.2.1 w.1 w.2.2 := by
      filter_upwards [hB_open.mem_nhds hp₀B] with w hw
      rw [mordellTornheimZeta_eq_tsum_open_box hw.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2,
        mordellTornheimZeta_eq_tsum_open_box hw.2.2.1 hw.1 hw.2.1 hw.2.2.2.2,
        ← (Equiv.prodComm ℕ ℕ).tsum_eq]
      refine tsum_congr fun mn ↦ ?_
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [show (mn.2 : ℂ) + mn.1 + 2 = (mn.1 : ℂ) + mn.2 + 2 by ring]
      ring
    exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an
      isPreconnected_compl_mordellTornheimSingularSet hp₀_reg hev hs

end BoxAndSwap

end MultipleZeta
