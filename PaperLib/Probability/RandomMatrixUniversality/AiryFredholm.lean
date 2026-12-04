module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholmCore
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeDet
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeOde
public import PaperLib.Probability.RandomMatrixUniversality.FredholmDyadic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Matrix.PosDef

/-!
# GOE Airy Fredholm Determinant Equals the Square of the Airy Hankel Determinant

This module completes the proof of the Tracy–Widom / Ferrari–Spohn identity for all `s : ℝ`:
* `ProbabilityTheory.goeAiryFredholmDet_eq_airyHankelCdf_sq`:
  `goeAiryFredholmDet s = (airyHankelCdf s) ^ 2` for all `s : ℝ`, obtained by analytic
  continuation of `goeAiryFredholmDetC` and `airyHankelCdfC ^ 2` from the large-`s` identity
  `goeAiryFredholmDet_eq_airyHankelCdf_sq_of_large`.
* `ProbabilityTheory.airyHankelCdf_nonneg`:
  `0 ≤ airyHankelCdf s` for all `s : ℝ`, proved via Plancherel's theorem on the shifted-contour
  Airy integral, smooth bump approximation of dyadic step functions, positive semidefiniteness
  of the finite-dimensional matrix `1 - A_n`, and dominated convergence of step-kernel Fredholm
  determinants.
* `ProbabilityTheory.sqrt_goeAiryFredholmDet_eq_airyHankelCdf`:
  `Real.sqrt (goeAiryFredholmDet s) = airyHankelCdf s` for all `s : ℝ`.
-/

open scoped BigOperators Topology FourierTransform Matrix Real
open MeasureTheory Set Filter

public section

noncomputable section

namespace ProbabilityTheory

/-- For any `s : ℝ` and smooth compactly supported `φ` vanishing on `(-∞, 0]`, the Airy Hankel
quadratic form is bounded in magnitude by the `L²` norm squared `∫ x in Ioi 0, φ x ^ 2`. -/
private lemma abs_quadForm_airyHankel_schwartz (s : ℝ) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : ∀ x ≤ 0, φ x = 0) :
    |∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * φ x * φ y| ≤
      ∫ x in Ioi (0 : ℝ), φ x ^ 2 := by
  have hφ_ct : Continuous φ := hφ_smooth.continuous
  have hφ_int : Integrable φ := hφ_ct.integrable_of_hasCompactSupport hφ_supp
  have hφ_sq_int : Integrable (fun x ↦ φ x ^ 2) :=
    (hφ_ct.pow 2).integrable_of_hasCompactSupport (hφ_supp.comp_left (zero_pow two_ne_zero))
  have hbound : ∀ σ > 0,
      |∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * φ x * φ y| ≤
        Real.exp (σ ^ 3 / 3 - σ * s) * ∫ x in Ioi (0 : ℝ), φ x ^ 2 := fun σ hσ ↦ by
    let g : ℝ → ℂ := fun x ↦ ((Real.exp (-σ * x) * φ x : ℝ) : ℂ)
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
      Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hφ_smooth)
    have hg_supp : HasCompactSupport g :=
      (hφ_supp.mul_left).comp_left Complex.ofReal_zero
    let G : SchwartzMap ℝ ℂ := hg_supp.toSchwartzMap hg_smooth
    have hG_apply : ∀ x : ℝ, G x = g x := fun _ ↦ rfl
    have hRe_phase : ∀ a t : ℝ,
        (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
          Complex.I * (a : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)).re =
        -σ * t ^ 2 + σ ^ 3 / 3 - a * σ := fun a t ↦ by
      have h1 : Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
          Complex.I * (a : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I) =
          ((-σ * t ^ 2 + σ ^ 3 / 3 - a * σ : ℝ) : ℂ) +
            ((t ^ 3 / 3 - σ ^ 2 * t + a * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        add_zero]
    have hnorm_phase : ∀ a t : ℝ,
        ‖twAiContourInt₁ σ a t‖ = Real.exp (-σ * t ^ 2 + σ ^ 3 / 3 - a * σ) := fun a t ↦ by
      rw [tw_aiContourInt_def₁, Complex.norm_exp, hRe_phase]
    have hfactor : ∀ x y t : ℝ,
        twAiContourInt₁ σ (x + y + s) t * ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ) =
        twAiContourInt₁ σ s t *
          (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x) *
          (Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * g y) := fun x y t ↦ by
      rw [tw_aiContourInt_def₁, tw_aiContourInt_def₁]
      dsimp only [g]
      have hx : Complex.exp (Complex.I * (x : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) =
          Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * ((Real.exp (-σ * x) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      have hy : Complex.exp (Complex.I * (y : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) =
          Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * ((Real.exp (-σ * y) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      have hsum : Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
          Complex.I * ((x + y + s : ℝ) : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I) =
          (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
            Complex.I * (s : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I)) +
          Complex.I * (x : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I) +
          Complex.I * (y : ℂ) * ((t : ℂ) + (σ : ℂ) * Complex.I) := by push_cast; ring
      rw [hsum, Complex.exp_add, Complex.exp_add, hx, hy]; push_cast; ring
    have hg_norm_le : ∀ x : ℝ, ‖g x‖ ≤ |φ x| := fun x ↦ by
      dsimp only [g]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      by_cases hx : x ≤ 0
      · rw [hφ_pos x hx, abs_zero, mul_zero]
      · exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [not_le.mp hx]))
    have hF_int : Integrable (fun p : (ℝ × ℝ) × ℝ ↦
        twAiContourInt₁ σ (p.1.1 + p.1.2 + s) p.2 *
          ((φ p.1.1 : ℝ) : ℂ) * ((φ p.1.2 : ℝ) : ℂ)) := by
      have hct : Continuous fun p : (ℝ × ℝ) × ℝ ↦
          twAiContourInt₁ σ (p.1.1 + p.1.2 + s) p.2 *
            ((φ p.1.1 : ℝ) : ℂ) * ((φ p.1.2 : ℝ) : ℂ) := by
        have h1 : Continuous fun p : (ℝ × ℝ) × ℝ ↦
            twAiContourInt₁ σ (p.1.1 + p.1.2 + s) p.2 :=
          (show (fun p : (ℝ × ℝ) × ℝ ↦ twAiContourInt₁ σ (p.1.1 + p.1.2 + s) p.2) =
            fun p ↦ Complex.exp (Complex.I * ((p.2 : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
              Complex.I * ((p.1.1 + p.1.2 + s : ℝ) : ℂ) * ((p.2 : ℂ) + (σ : ℂ) * Complex.I)) from
            funext fun _ ↦ tw_aiContourInt_def₁ _ _ _) ▸ by fun_prop
        exact (h1.mul (Complex.continuous_ofReal.comp (hφ_ct.comp (continuous_fst.comp
          continuous_fst)))).mul (Complex.continuous_ofReal.comp (hφ_ct.comp (continuous_snd.comp
          continuous_fst)))
      have hdom : Integrable fun p : (ℝ × ℝ) × ℝ ↦
          (Real.exp (σ ^ 3 / 3 - σ * s) * (|φ p.1.1| * |φ p.1.2|)) * Real.exp (-σ * p.2 ^ 2) :=
        (((hφ_int.norm.mul_prod hφ_int.norm).const_mul (Real.exp (σ ^ 3 / 3 - σ * s))).mul_prod
          (integrable_exp_neg_mul_sq hσ))
      refine hdom.mono' hct.aestronglyMeasurable (Eventually.of_forall fun ⟨⟨x, y⟩, t⟩ ↦ ?_)
      rw [hfactor x y t, norm_mul, norm_mul, norm_mul, norm_mul, hnorm_phase s t]
      have hne : Real.exp (-σ * t ^ 2 + σ ^ 3 / 3 - s * σ) =
          Real.exp (σ ^ 3 / 3 - σ * s) * Real.exp (-σ * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hn1 : ‖Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ = 1 := by
        rw [show Complex.I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hn2 : ‖Complex.exp (Complex.I * (y : ℂ) * (t : ℂ))‖ = 1 := by
        rw [show Complex.I * (y : ℂ) * (t : ℂ) = ((y * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hne, hn1, hn2, one_mul, one_mul]
      calc Real.exp (σ ^ 3 / 3 - σ * s) * Real.exp (-σ * t ^ 2) * ‖g x‖ * ‖g y‖
          ≤ Real.exp (σ ^ 3 / 3 - σ * s) * Real.exp (-σ * t ^ 2) * |φ x| * |φ y| := by
            gcongr
            · exact hg_norm_le x
            · exact hg_norm_le y
        _ = _ := by ring
    have hlhs : (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * φ x * φ y) =
        ((2 * Real.pi)⁻¹ : ℝ) *
          (∫ t : ℝ, twAiContourInt₁ σ s t *
            (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x) ^ 2).re := by
      have hR1 : ∀ x : ℝ, (∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * φ x * φ y) =
          ∫ y : ℝ, Real.airyAi (x + y + s) * φ x * φ y := fun x ↦
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          rw [hφ_pos y (not_lt.mp hy), mul_zero]
      simp_rw [hR1]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hφ_pos x (not_lt.mp hx)]]
      have hre : ∀ x y : ℝ, Real.airyAi (x + y + s) * φ x * φ y =
          ((2 * Real.pi)⁻¹ : ℝ) *
            (∫ t : ℝ, twAiContourInt₁ σ (x + y + s) t *
              ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ)).re := fun x y ↦ by
        rw [tw_ai_eq_contourInt₁ hσ (x + y + s)]
        simp_rw [mul_assoc, integral_mul_const]
        rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      simp_rw [hre, integral_const_mul]
      congr 1
      have hswap1 : ∫ x : ℝ, ∫ y : ℝ, (∫ t : ℝ, twAiContourInt₁ σ (x + y + s) t *
          ((φ x : ℝ) : ℂ) * ((φ y : ℝ) : ℂ)).re =
          (∫ p : ℝ × ℝ, ∫ t : ℝ, twAiContourInt₁ σ (p.1 + p.2 + s) t *
            ((φ p.1 : ℝ) : ℂ) * ((φ p.2 : ℝ) : ℂ)).re := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hF_int.integral_prod_left]
        simp only [Complex.reCLM_apply]
        exact (integral_prod (fun p : ℝ × ℝ ↦ (∫ t : ℝ, twAiContourInt₁ σ (p.1 + p.2 + s) t *
          ((φ p.1 : ℝ) : ℂ) * ((φ p.2 : ℝ) : ℂ)).re)
          (Complex.reCLM.integrable_comp hF_int.integral_prod_left)).symm
      rw [hswap1, integral_integral_swap hF_int]
      congr 1; congr 1; funext t
      simp_rw [hfactor]
      have hreassoc : (fun p : ℝ × ℝ ↦ twAiContourInt₁ σ s t *
            (Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) * g p.1) *
            (Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ)) * g p.2)) =
          fun p : ℝ × ℝ ↦ twAiContourInt₁ σ s t *
            ((Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) * g p.1) *
            (Complex.exp (Complex.I * (p.2 : ℂ) * (t : ℂ)) * g p.2)) :=
        funext fun _ ↦ mul_assoc _ _ _
      rw [hreassoc, integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul
          (f := fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x)
          (g := fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * g y), sq]
    have hsub : ((2 * Real.pi)⁻¹ : ℝ) •
        (∫ t : ℝ, twAiContourInt₁ σ s t *
          (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x) ^ 2) =
        ∫ ξ : ℝ, twAiContourInt₁ σ s (-2 * Real.pi * ξ) * (𝓕 G ξ) ^ 2 := by
      have hsc := Measure.integral_comp_mul_left
        (fun t : ℝ ↦ twAiContourInt₁ σ s t *
          (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x) ^ 2) (-2 * Real.pi)
      have hsc_c : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
        rw [abs_inv, show -2 * Real.pi = -(2 * Real.pi) by ring, abs_neg,
          abs_of_pos Real.two_pi_pos]
      rw [hsc_c] at hsc
      rw [← hsc]
      congr 1; funext ξ; congr 2
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      congr 1; funext x
      rw [hG_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 2; push_cast; ring
    have hre_eq : ((2 * Real.pi)⁻¹ : ℝ) *
        (∫ t : ℝ, twAiContourInt₁ σ s t *
          (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) * g x) ^ 2).re =
        (∫ ξ : ℝ, twAiContourInt₁ σ s (-2 * Real.pi * ξ) * (𝓕 G ξ) ^ 2).re := by
      have h := congrArg Complex.re hsub
      simpa [Complex.real_smul] using h
    rw [hlhs, hre_eq]
    have hPl : ∫ ξ : ℝ, ‖𝓕 G ξ‖ ^ 2 = ∫ x : ℝ, ‖G x‖ ^ 2 := G.integral_norm_sq_fourier
    have hF_sq_int : Integrable fun ξ : ℝ ↦ ‖𝓕 G ξ‖ ^ 2 :=
      ((𝓕 G).integrable.norm.const_mul (∫ x : ℝ, ‖G x‖)).mono'
        ((𝓕 G).continuous.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right
            (by
              simpa [SchwartzMap.fourier_coe] using
                Real.norm_fourier_le_integral_norm (G : ℝ → ℂ) ξ)
            (norm_nonneg _))
    have hnorm_le : |(∫ ξ : ℝ, twAiContourInt₁ σ s (-2 * Real.pi * ξ) * (𝓕 G ξ) ^ 2).re| ≤
        Real.exp (σ ^ 3 / 3 - σ * s) * ∫ ξ : ℝ, ‖𝓕 G ξ‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hF_sq_int.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [norm_mul, norm_pow, hnorm_phase s (-2 * Real.pi * ξ)]
      have he : Real.exp (-σ * (-2 * Real.pi * ξ) ^ 2 + σ ^ 3 / 3 - s * σ) ≤
          Real.exp (σ ^ 3 / 3 - σ * s) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (-2 * Real.pi * ξ)])
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
    refine hnorm_le.trans ?_
    rw [hPl]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
      (f := fun x ↦ φ x ^ 2) fun x hx ↦ by rw [hφ_pos x (not_lt.mp hx), zero_pow two_ne_zero]]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hφ_sq_int
      (Eventually.of_forall fun x ↦ ?_)
    have h1 := hg_norm_le x
    calc ‖G x‖ ^ 2 ≤ |φ x| ^ 2 := by rw [hG_apply]; gcongr
      _ = φ x ^ 2 := sq_abs (φ x)
  have htend : Tendsto (fun σ : ℝ ↦ Real.exp (σ ^ 3 / 3 - σ * s) * ∫ x in Ioi (0 : ℝ), φ x ^ 2)
      (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), φ x ^ 2)) := by
    have hc : Continuous fun σ : ℝ ↦ Real.exp (σ ^ 3 / 3 - σ * s) * ∫ x in Ioi (0 : ℝ), φ x ^ 2 :=
      by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun σ hσ ↦ hbound σ hσ)

/-- For every dyadic mesh `n` and every `s : ℝ`, the cell-averaged Airy Hankel matrix `A_n`
satisfies `0 ≤ (1 - A_n).det`. -/
private lemma det_one_sub_dyadicAvg_nonneg (s : ℝ) (n : ℕ) :
    let h : ℝ := (2 : ℝ) ^ (-(n : ℤ))
    let A : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ :=
      Matrix.of fun i j ↦
        h⁻¹ * ∫ x in dyadicCell n i, ∫ y in dyadicCell n j, Real.airyAi (x + y + s)
    0 ≤ (1 - A).det := by
  intro h A
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hcell_eq : ∀ i : Fin (4 ^ n),
      dyadicCell n i = Ioc ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h) := fun i ↦ by
    rw [dyadicCell_def]; dsimp only [h]
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
  have hcell_oo : ∀ i : Fin (4 ^ n),
      Metric.ball (((i.1 : ℝ) + 1 / 2) * h) (h / 2) =
        Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h) := fun i ↦ by
    ext x; simp only [Metric.mem_ball, Real.dist_eq, mem_Ioo, abs_lt]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hcell_sub : ∀ i : Fin (4 ^ n),
      Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h) ⊆ Ioo (0 : ℝ) ((2 : ℝ) ^ n) := fun i x hx ↦ by
    have hi_le : ((i.1 : ℝ) + 1) * h ≤ (2 : ℝ) ^ n := by
      have hi_lt : (i.1 + 1 : ℕ) ≤ 4 ^ n := i.2
      have hi_r : ((i.1 : ℝ) + 1) ≤ (4 : ℝ) ^ n := by exact_mod_cast hi_lt
      calc ((i.1 : ℝ) + 1) * h ≤ (4 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_right hi_r hh_pos.le
        _ = (2 : ℝ) ^ n := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, zpow_neg, zpow_natCast]
            rw [show 2 * n = n + n by omega, pow_add, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), mul_one]
    exact ⟨by nlinarith [hx.1, (Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)], lt_of_lt_of_le hx.2 hi_le⟩
  have hA_symm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, A, Matrix.of_apply]
    congr 1
    have hcont : Continuous (Function.uncurry fun x y : ℝ ↦ Real.airyAi (x + y + s)) :=
      Real.continuous_airyAi.comp ((continuous_fst.add continuous_snd).add continuous_const)
    have hmem_int : Integrable (Function.uncurry fun x y : ℝ ↦ Real.airyAi (x + y + s))
        ((volume.restrict (dyadicCell n i)).prod (volume.restrict (dyadicCell n j))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (by rw [hcell_eq]; exact Ioc_subset_Icc_self)
          (by rw [hcell_eq]; exact Ioc_subset_Icc_self))
    rw [integral_integral_swap hmem_int]
    exact setIntegral_congr_fun (by rw [hcell_eq]; exact measurableSet_Ioc) fun y _ ↦
      setIntegral_congr_fun (by rw [hcell_eq]; exact measurableSet_Ioc) fun x _ ↦ by congr 1; ring
  have h1A_herm : (1 - A).IsHermitian := Matrix.isHermitian_one.sub hA_symm
  refine Matrix.PosSemidef.det_nonneg ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨h1A_herm, fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg]
  have hint_ind : ∀ (a b c : ℝ),
      IntegrableOn (fun x : ℝ ↦ c * (Ioo a b).indicator 1 x) (Ioi 0) := fun a b c ↦
    (((integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))).const_mul c).mono_measure
      Measure.restrict_le_self
  -- Approximate `f(x) = ∑ i, (v i / √h) * 1_{Ioo_i}(x)` by smooth bump functions `φ_k`.
  let cb : ∀ i : Fin (4 ^ n), ℕ → ContDiffBump (((i.1 : ℝ) + 1 / 2) * h) := fun i k ↦
    ⟨(h / 2) * (1 - 1 / ((k : ℝ) + 2)), h / 2,
      mul_pos (half_pos hh_pos) (sub_pos.mpr (div_lt_one (by positivity) |>.mpr (by linarith))),
      mul_lt_of_lt_one_right (half_pos hh_pos) (by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith)⟩
  let b : Fin (4 ^ n) → ℕ → ℝ → ℝ := fun i k x ↦ cb i k x
  have hb_smooth : ∀ i k, ContDiff ℝ (⊤ : ℕ∞) (b i k) := fun i k ↦ (cb i k).contDiff
  have hb_supp : ∀ i k, HasCompactSupport (b i k) := fun i k ↦ (cb i k).hasCompactSupport
  have hb_le : ∀ i k x, 0 ≤ b i k x ∧
      b i k x ≤ (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x :=
    fun i k x ↦ by
      refine ⟨(cb i k).nonneg, ?_⟩
      by_cases hx : x ∈ Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)
      · rw [indicator_of_mem hx, Pi.one_apply]; exact (cb i k).le_one
      · rw [indicator_of_notMem hx]
        have hns : x ∉ Function.support (b i k) := by
          dsimp only [b]; rw [(cb i k).support_eq]
          change x ∉ Metric.ball (((i.1 : ℝ) + 1 / 2) * h) (h / 2)
          rw [hcell_oo i]; exact hx
        rw [Function.notMem_support.mp hns]
  have hb_lim : ∀ i x, Tendsto (fun k ↦ b i k x) atTop
      (𝓝 ((Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x)) := fun i x ↦ by
    by_cases hx : x ∈ Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)
    · rw [indicator_of_mem hx, Pi.one_apply]
      have hd : |x - ((i.1 : ℝ) + 1 / 2) * h| < h / 2 := by
        rw [← Real.dist_eq, ← Metric.mem_ball, hcell_oo i]; exact hx
      have hε : 0 < 1 - |x - ((i.1 : ℝ) + 1 / 2) * h| / (h / 2) := by
        rw [sub_pos, div_lt_one (half_pos hh_pos)]; exact hd
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - |x - ((i.1 : ℝ) + 1 / 2) * h| / (h / 2)))
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
      have hk1 : 1 / ((k : ℝ) + 2) ≤ 1 - |x - ((i.1 : ℝ) + 1 / 2) * h| / (h / 2) := by
        have hk_gt : 1 / (1 - |x - ((i.1 : ℝ) + 1 / 2) * h| / (h / 2)) < (k : ℝ) + 2 := by
          have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have hmul := (div_lt_iff₀ hε).mp hk_gt
        linarith
      refine (cb i k).one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq]
      have hmul := mul_le_mul_of_nonneg_left hk1 (half_pos hh_pos).le
      have hne : h / 2 ≠ 0 := (half_pos hh_pos).ne'
      have hsimp : h / 2 * (1 - |x - ((i.1 : ℝ) + 1 / 2) * h| / (h / 2)) =
          h / 2 - |x - ((i.1 : ℝ) + 1 / 2) * h| := by field_simp [hne]
      have hr : (cb i k).rIn = h / 2 - h / 2 * (1 / ((k : ℝ) + 2)) := by dsimp only [cb]; ring
      linarith
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr fun k ↦ ?_
      have hns : x ∉ Function.support (b i k) := by
        dsimp only [b]; rw [(cb i k).support_eq]
        change x ∉ Metric.ball (((i.1 : ℝ) + 1 / 2) * h) (h / 2)
        rw [hcell_oo i]; exact hx
      exact (Function.notMem_support.mp hns).symm
  let φ : ℕ → ℝ → ℝ := fun k x ↦ ∑ i : Fin (4 ^ n), (v i / Real.sqrt h) * b i k x
  let f : ℝ → ℝ := fun x ↦
    ∑ i : Fin (4 ^ n),
      (v i / Real.sqrt h) * (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x
  have hφ_ineq : ∀ k : ℕ,
      |∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * φ k x * φ k y| ≤
        ∫ x in Ioi (0 : ℝ), φ k x ^ 2 := fun k ↦
    abs_quadForm_airyHankel_schwartz s
      (ContDiff.sum fun i _ ↦ contDiff_const.mul (hb_smooth i k))
      (by
        have hfun : φ k = ∑ i : Fin (4 ^ n), fun x ↦ (v i / Real.sqrt h) * b i k x :=
          funext fun x ↦ by simp [φ]
        rw [hfun]
        exact HasCompactSupport.finset_sum fun i _ ↦ (hb_supp i k).mul_left)
      (fun x hx ↦ Finset.sum_eq_zero fun i _ ↦ by
        have hnot : x ∉ Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h) := fun hmem ↦
          not_lt.mpr hx (hcell_sub i hmem).1
        have h0 := hb_le i k x
        rw [indicator_of_notMem hnot] at h0
        rw [le_antisymm h0.2 h0.1, mul_zero])
  let V : ℝ := ∑ i : Fin (4 ^ n), |v i / Real.sqrt h|
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hφ_bd : ∀ k x, |φ k x| ≤ V * (Ioo (0 : ℝ) ((2 : ℝ) ^ n)).indicator 1 x := fun k x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    by_cases hx : x ∈ Ioo (0 : ℝ) ((2 : ℝ) ^ n)
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hb_le i k x).1]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((hb_le i k x).2.trans (by by_cases h' : x ∈ Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h) <;>
          simp [h']))
    · rw [indicator_of_notMem hx, mul_zero]
      have h0 : ∑ i : Fin (4 ^ n), |(v i / Real.sqrt h) * b i k x| = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hnot : x ∉ Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h) := fun hmem ↦
            hx (hcell_sub i hmem)
          have hle := hb_le i k x; rw [indicator_of_notMem hnot] at hle
          rw [le_antisymm hle.2 hle.1, mul_zero, abs_zero]
      linarith
  have hφ_lim : ∀ x, Tendsto (fun k ↦ φ k x) atTop (𝓝 (f x)) := fun x ↦
    tendsto_finsetSum _ fun i _ ↦ (hb_lim i x).const_mul _
  -- RHS limit: `∫ x in Ioi 0, φ k x ^ 2 → v ⬝ᵥ v`
  have hrhs_lim : Tendsto (fun k ↦ ∫ x in Ioi (0 : ℝ), φ k x ^ 2) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), f x ^ 2)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ V ^ 2 * (Ioo (0 : ℝ) ((2 : ℝ) ^ n)).indicator 1 x)
      (fun k ↦ ((continuous_finsetSum _ fun i _ ↦
        continuous_const.mul (hb_smooth i k).continuous).pow 2).aestronglyMeasurable)
      (hint_ind 0 ((2 : ℝ) ^ n) (V ^ 2))
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := hφ_bd k x
        by_cases hx : x ∈ Ioo (0 : ℝ) ((2 : ℝ) ^ n)
        · rw [indicator_of_mem hx, Pi.one_apply, mul_one] at h1 ⊢
          calc φ k x ^ 2 = |φ k x| ^ 2 := (sq_abs _).symm
            _ ≤ V ^ 2 := by gcongr
        · rw [indicator_of_notMem hx, mul_zero] at h1 ⊢
          have h0 : φ k x = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
          rw [h0, zero_pow two_ne_zero])
      (Eventually.of_forall fun x ↦ (hφ_lim x).pow 2)
  have hrhs_val : ∫ x in Ioi (0 : ℝ), f x ^ 2 = v ⬝ᵥ v := by
    have hsq : ∀ x : ℝ, f x ^ 2 = ∑ i : Fin (4 ^ n),
        (v i ^ 2 / h) * (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x := fun x ↦ by
      dsimp only [f]; rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd
        (Finset.mem_univ i) h)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hx : x ∈ Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)
        · simp only [indicator_of_mem hx, Pi.one_apply, mul_one]
          rw [div_mul_div_comm, Real.mul_self_sqrt hh_pos.le, sq]
        · simp [indicator_of_notMem hx]
      · by_cases hxi : x ∈ Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)
        · have hxj : x ∉ Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) := fun hxj ↦
            Set.disjoint_left.mp (dyadicCell_pairwise_disjoint n hji.symm)
              (by rw [hcell_eq]; exact Ioo_subset_Ioc_self hxi)
              (by rw [hcell_eq]; exact Ioo_subset_Ioc_self hxj)
          simp [indicator_of_notMem hxj]
        · simp [indicator_of_notMem hxi]
    simp_rw [hsq]
    rw [integral_finsetSum _ fun i _ ↦ hint_ind _ _ _]
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_indicator measurableSet_Ioo, Measure.restrict_restrict
      measurableSet_Ioo, inter_eq_left.mpr fun x hx ↦ (hcell_sub i hx).1]
    simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    have hdiff : ((i.1 : ℝ) + 1) * h - (i.1 : ℝ) * h = h := by ring
    rw [hdiff, ENNReal.toReal_ofReal hh_pos.le]
    field_simp [hh_pos.ne']
  -- LHS limit: `∫ x in Ioi 0, ∫ y in Ioi 0, Ai(x+y+s) φ k x φ k y → v ⬝ᵥ (A *ᵥ v)`
  obtain ⟨C, hC, hAi⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hAi_bd : ∀ t ≥ s, |Real.airyAi t| ≤ C * Real.exp (-s) := fun t ht ↦ by
    have h1 := hAi t; rw [neg_one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le)
  have hlhs_lim : Tendsto (fun k ↦ ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      Real.airyAi (x + y + s) * φ k x * φ k y) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * f x * f y)) := by
    have hinner : ∀ x > 0, Tendsto (fun k ↦ ∫ y in Ioi (0 : ℝ),
        Real.airyAi (x + y + s) * φ k x * φ k y) atTop
        (𝓝 (∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * f x * f y)) := fun x hx ↦
      tendsto_integral_of_dominated_convergence
        (fun y ↦ C * Real.exp (-s) * V ^ 2 * (Ioo (0 : ℝ) ((2 : ℝ) ^ n)).indicator 1 y)
        (fun k ↦ ((Real.continuous_airyAi.comp
          ((continuous_const.add continuous_id).add continuous_const)).mul continuous_const |>.mul
          (continuous_finsetSum _ fun i _ ↦
            continuous_const.mul (hb_smooth i k).continuous)).aestronglyMeasurable)
        (hint_ind 0 ((2 : ℝ) ^ n) _)
        (fun k ↦ (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 := hφ_bd k x
          have h2 := hφ_bd k y
          have h1' : |φ k x| ≤ V := h1.trans (mul_le_of_le_one_right hV_nn
            (by by_cases h' : x ∈ Ioo (0 : ℝ) ((2 : ℝ) ^ n) <;> simp [h']))
          calc _ ≤ (C * Real.exp (-s)) * V * (V * (Ioo (0 : ℝ) ((2 : ℝ) ^ n)).indicator 1 y) :=
                mul_le_mul (mul_le_mul (hAi_bd (x + y + s) (by linarith [hy.out])) h1'
                  (abs_nonneg _) (by positivity)) h2 (abs_nonneg _) (by positivity)
            _ = _ := by ring)
        (Eventually.of_forall fun y ↦ ((tendsto_const_nhds.mul (hφ_lim x)).mul (hφ_lim y)))
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (C * Real.exp (-s) * V ^ 2 * (2 : ℝ) ^ n) *
        (Ioo (0 : ℝ) ((2 : ℝ) ^ n)).indicator 1 x)
      (fun k ↦ ?_)
      (hint_ind 0 ((2 : ℝ) ^ n) _)
      (fun k ↦ (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]
        have hdom_y : IntegrableOn (fun y ↦ C * Real.exp (-s) * |φ k x| *
            (V * (Ioo (0 : ℝ) ((2 : ℝ) ^ n)).indicator 1 y)) (Ioi 0) :=
          (hint_ind 0 ((2 : ℝ) ^ n) V).const_mul _
        have hle := (norm_integral_le_integral_norm
            (f := fun y ↦ Real.airyAi (x + y + s) * φ k x * φ k y)).trans
          (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_y
            ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
              dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul_of_nonneg_right
                (hAi_bd (x + y + s) (by linarith [hx.out, hy.out])) (abs_nonneg _))
                (hφ_bd k y) (abs_nonneg _) (by positivity)))
        rw [integral_const_mul, integral_const_mul, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr fun y (hy : y ∈ Ioo (0 : ℝ) ((2 : ℝ) ^ n)) ↦ hy.1] at hle
        simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, Measure.real,
          Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)] at hle
        rw [Real.norm_eq_abs] at hle
        refine hle.trans ?_
        have h1 := hφ_bd k x
        calc C * Real.exp (-s) * |φ k x| * (V * (2 : ℝ) ^ n)
            ≤ C * Real.exp (-s) * (V * (Ioo (0 : ℝ) ((2 : ℝ) ^ n)).indicator 1 x) *
                (V * (2 : ℝ) ^ n) := by gcongr
          _ = _ := by ring)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hinner x hx.out)
    have hct2 : Continuous fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s) * φ k p.1 * φ k p.2 :=
      ((Real.continuous_airyAi.comp ((continuous_fst.add continuous_snd).add continuous_const)).mul
        ((continuous_finsetSum _ fun i _ ↦
          continuous_const.mul (hb_smooth i k).continuous).comp continuous_fst)).mul
        ((continuous_finsetSum _ fun i _ ↦
          continuous_const.mul (hb_smooth i k).continuous).comp continuous_snd)
    exact (hct2.aestronglyMeasurable).integral_prod_right'
  have hlhs_val : (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      Real.airyAi (x + y + s) * f x * f y) = v ⬝ᵥ (A *ᵥ v) := by
    have hprod : ∀ x y : ℝ, Real.airyAi (x + y + s) * f x * f y =
        ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n),
          (v i * v j / h) * (Real.airyAi (x + y + s) *
            (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
            (Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h)).indicator 1 y) := fun x y ↦ by
      dsimp only [f]
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh_pos.le
      have : (v i / Real.sqrt h) * (v j / Real.sqrt h) = v i * v j / h := by
        rw [div_mul_div_comm, hsq]
      calc Real.airyAi (x + y + s) * (((v i / Real.sqrt h) *
              (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x) *
            ((v j / Real.sqrt h) *
              (Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h)).indicator 1 y))
          = ((v i / Real.sqrt h) * (v j / Real.sqrt h)) *
              (Real.airyAi (x + y + s) *
                (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
                (Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h)).indicator 1 y) := by ring
        _ = _ := by rw [this]
    have hint_ij : ∀ (i j : Fin (4 ^ n)) (x : ℝ), IntegrableOn (fun y ↦
        (v i * v j / h) * (Real.airyAi (x + y + s) *
          (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
          (Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h)).indicator 1 y)) (Ioi 0) := fun i j x ↦ by
      have hf : (fun y ↦ Real.airyAi (x + y + s) *
          (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
          (Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h)).indicator 1 y) =
          (Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h)).indicator (fun y ↦
            Real.airyAi (x + y + s) *
              (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x) :=
        funext fun y ↦ by by_cases hy : y ∈ Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) <;> simp [hy]
      refine Integrable.const_mul ?_ _
      rw [hf]
      have hct : Continuous fun y : ℝ ↦ Real.airyAi (x + y + s) *
          (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x :=
        (Real.continuous_airyAi.comp
          ((continuous_const.add continuous_id).add continuous_const)).mul continuous_const
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr
        (hct.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mono_measure
        Measure.restrict_le_self
    simp_rw [hprod]
    have hinner_eq : ∀ x : ℝ, (∫ y in Ioi (0 : ℝ), ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n),
        (v i * v j / h) * (Real.airyAi (x + y + s) *
          (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
          (Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h)).indicator 1 y)) =
        ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n),
          (v i * v j / h) * ((Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
            ∫ y in dyadicCell n j, Real.airyAi (x + y + s)) := fun x ↦ by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hf : (fun y ↦ Real.airyAi (x + y + s) *
          (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
          (Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h)).indicator 1 y) =
          (Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h)).indicator (fun y ↦
            (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
              Real.airyAi (x + y + s)) :=
        funext fun y ↦ by by_cases hy : y ∈ Ioo ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) <;>
          simp [hy, mul_comm]
      rw [hf, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr fun y hy ↦ (hcell_sub j hy).1, integral_const_mul, hcell_eq j,
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    simp_rw [hinner_eq]
    have hout_int : ∀ i j : Fin (4 ^ n), IntegrableOn (fun x ↦
        (v i * v j / h) * ((Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
          ∫ y in dyadicCell n j, Real.airyAi (x + y + s))) (Ioi 0) := fun i j ↦ by
      have hf : (fun x ↦ (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
          ∫ y in dyadicCell n j, Real.airyAi (x + y + s)) =
          (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator (fun x ↦
            ∫ y in dyadicCell n j, Real.airyAi (x + y + s)) :=
        funext fun x ↦ by by_cases hx : x ∈ Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h) <;> simp [hx]
      have hct : Continuous fun x : ℝ ↦ ∫ y in dyadicCell n j, Real.airyAi (x + y + s) := by
        refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (f := fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s))
          (Real.continuous_airyAi.comp ((continuous_fst.add continuous_snd).add
            continuous_const)).continuousOn
            (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h))
        refine continuousAt_of_dominated (bound := fun _ ↦ M)
          (Eventually.of_forall fun x ↦
            (Real.continuous_airyAi.comp
              ((continuous_const.add continuous_id).add continuous_const)).aestronglyMeasurable)
          (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
            (ae_restrict_mem (by rw [hcell_eq]; exact measurableSet_Ioc)).mono fun y hy ↦ by
              have h1 : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
              have hxI : x ∈ Icc (x₀ - 1) (x₀ + 1) :=
                ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
              have hyI : y ∈ Icc ((j.1 : ℝ) * h) (((j.1 : ℝ) + 1) * h) := by
                rw [hcell_eq] at hy; exact Ioc_subset_Icc_self hy
              exact hM (x, y) ⟨hxI, hyI⟩)
          (integrableOn_const (hs := by rw [hcell_eq]; exact measure_Ioc_lt_top.ne))
          (Eventually.of_forall fun y ↦
            (Real.continuous_airyAi.comp
              ((continuous_id.add continuous_const).add continuous_const)).continuousAt)
      refine Integrable.const_mul ?_ _
      rw [hf]
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr
        (hct.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mono_measure
        Measure.restrict_le_self
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hout_int i j]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hout_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hf : (fun x ↦ (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator 1 x *
        ∫ y in dyadicCell n j, Real.airyAi (x + y + s)) =
        (Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h)).indicator (fun x ↦
          ∫ y in dyadicCell n j, Real.airyAi (x + y + s)) :=
      funext fun x ↦ by by_cases hx : x ∈ Ioo ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h) <;> simp [hx]
    rw [integral_const_mul, hf, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr fun x hx ↦ (hcell_sub i hx).1, hcell_eq i,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
    ring
  have habs_le : |v ⬝ᵥ (A *ᵥ v)| ≤ v ⬝ᵥ v := by
    rw [← hlhs_val, ← hrhs_val]
    exact le_of_tendsto_of_tendsto hlhs_lim.abs hrhs_lim (Eventually.of_forall hφ_ineq)
  exact (le_abs_self _).trans habs_le

/-- **Nonnegativity of the Airy Hankel Fredholm determinant**: `0 ≤ airyHankelCdf s` for all
`s : ℝ`. -/
theorem airyHankelCdf_nonneg (s : ℝ) : 0 ≤ airyHankelCdf s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let h : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))
  have hcell_eq : ∀ (n : ℕ) (k : Fin (4 ^ n)),
      dyadicCell n k = Ioc ((k.1 : ℝ) * h n) (((k.1 : ℝ) + 1) * h n) := fun n k ↦ by
    rw [dyadicCell_def]; dsimp only [h]
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
  have hvol : ∀ (n : ℕ) (k : Fin (4 ^ n)), (volume (dyadicCell n k)).toReal = h n := fun n k ↦ by
    have hh : 0 < h n := by dsimp only [h]; positivity
    rw [hcell_eq n k, Real.volume_Ioc, show ((k.1 : ℝ) + 1) * h n - (k.1 : ℝ) * h n = h n by ring,
      ENNReal.toReal_ofReal hh.le]
  have hcell_lt : ∀ (n : ℕ) (k : Fin (4 ^ n)), volume (dyadicCell n k) < ⊤ := fun n k ↦ by
    rw [hcell_eq]; exact measure_Ioc_lt_top
  let M : ∀ n : ℕ, Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ := fun n ↦
    Matrix.of fun i j ↦
      (h n)⁻¹ * (h n)⁻¹ *
        ∫ x in dyadicCell n i, ∫ y in dyadicCell n j, Real.airyAi (x + y + s)
  let K : ℕ → ℝ → ℝ → ℝ := fun n ↦ twStepKer (dyadicCell n) (M n)
  have hdet_nn : ∀ n : ℕ, 0 ≤ measureFredholmDet μ (K n) := fun n ↦ by
    have hEm : ∀ i : Fin (4 ^ n), MeasurableSet (dyadicCell n i) := fun i ↦ by
      rw [hcell_eq]; exact measurableSet_Ioc
    have hE_meas : ∀ i : Fin (4 ^ n), μ (dyadicCell n i) = ENNReal.ofReal (h n) := fun i ↦ by
      have hsub : dyadicCell n i ⊆ Ioi (0 : ℝ) := fun x hx ↦ by
        rw [hcell_eq] at hx; exact lt_of_le_of_lt (by positivity) hx.1
      rw [Measure.restrict_apply (hEm i), inter_eq_left.mpr hsub, hcell_eq n i, Real.volume_Ioc]
      congr 1; ring
    have hEf : ∀ i : Fin (4 ^ n), μ (dyadicCell n i) ≠ ⊤ := fun i ↦ by
      rw [hE_meas i]; exact ENNReal.ofReal_ne_top
    rw [measureFredholmDet_step hEm (dyadicCell_pairwise_disjoint n) hEf (M n)]
    have hmat : M n * Matrix.diagonal (fun j : Fin (4 ^ n) ↦ (μ (dyadicCell n j)).toReal) =
        Matrix.of fun i j : Fin (4 ^ n) ↦
          (h n)⁻¹ * ∫ x in dyadicCell n i, ∫ y in dyadicCell n j, Real.airyAi (x + y + s) := by
      ext i j
      have hh : 0 < h n := by dsimp only [h]; positivity
      simp only [Matrix.mul_diagonal, hE_meas j, ENNReal.toReal_ofReal hh.le, M, Matrix.of_apply]
      field_simp [hh.ne']
    rw [hmat]
    exact det_one_sub_dyadicAvg_nonneg s n
  obtain ⟨C, hC, hAi1⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  have hAi : ∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t) := fun t ↦ by simpa using hAi1 t
  let w : ℝ → ℝ := fun x ↦ Real.sqrt (C * Real.exp (2 - s)) * Real.exp (-x)
  have hw_nn : ∀ x : ℝ, 0 ≤ w x := fun _ ↦ by positivity
  have hw_int : Integrable (fun x ↦ w x * w x) μ := by
    have hf : (fun x : ℝ ↦ w x * w x) = fun x ↦ (C * Real.exp (2 - s)) * Real.exp (-2 * x) :=
      funext fun x ↦ by
        dsimp only [w]
        have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ C * Real.exp (2 - s))
        have ex : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = (Real.sqrt (C * Real.exp (2 - s)) * Real.sqrt (C * Real.exp (2 - s))) *
              (Real.exp (-x) * Real.exp (-x)) := by ring
          _ = _ := by rw [hsq, ex]
    exact hf ▸ (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _
  have hKm : ∀ n : ℕ, Measurable (Function.uncurry (K n)) := fun n ↦ by
    have hEm : ∀ i : Fin (4 ^ n), MeasurableSet (dyadicCell n i) := fun i ↦ by
      rw [hcell_eq]; exact measurableSet_Ioc
    have hf : Function.uncurry (K n) = fun p : ℝ × ℝ ↦
        ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n),
          M n i j * (dyadicCell n i).indicator 1 p.1 * (dyadicCell n j).indicator 1 p.2 :=
      funext fun ⟨_, _⟩ ↦ twStepKer_def _ _ _ _
    rw [hf]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_const.mul ((measurable_const.indicator (hEm i)).comp measurable_fst)).mul
        ((measurable_const.indicator (hEm j)).comp measurable_snd))
  have hK_bd : ∀ n x y, |K n x y| ≤ w x * w y := fun n x y ↦ by
    have hh : 0 < h n := by dsimp only [h]; positivity
    have hh_le : h n ≤ 1 := by
      dsimp only [h]; rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    by_cases hxy : (0 < x ∧ x ≤ (2 : ℝ) ^ n) ∧ (0 < y ∧ y ≤ (2 : ℝ) ^ n)
    · obtain ⟨i, hi, _⟩ := dyadicCell_mem_iff hxy.1.1 hxy.1.2
      obtain ⟨j, hj, _⟩ := dyadicCell_mem_iff hxy.2.1 hxy.2.2
      dsimp only [K]; rw [stepKernel_dyadic_eq_of_mem hi hj]
      dsimp only [M]; rw [Matrix.of_apply, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      have hbd_in : ∀ u ∈ dyadicCell n i, ∀ v ∈ dyadicCell n j,
          |Real.airyAi (u + v + s)| ≤ C * Real.exp (2 - s) * Real.exp (-x) * Real.exp (-y) :=
        fun u hu v hv ↦ by
          rw [hcell_eq] at hi hj hu hv
          have hdi : ((i.1 : ℝ) + 1) * h n - (i.1 : ℝ) * h n = h n := by ring
          have hdj : ((j.1 : ℝ) + 1) * h n - (j.1 : ℝ) * h n = h n := by ring
          have hux : x - 1 ≤ u := by linarith [hi.2, hu.1, hdi, hh_le]
          have hvy : y - 1 ≤ v := by linarith [hj.2, hv.1, hdj, hh_le]
          refine (hAi (u + v + s)).trans ?_
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
      have hnorm_inner : ∀ u ∈ dyadicCell n i,
          |∫ v in dyadicCell n j, Real.airyAi (u + v + s)| ≤
            h n * (C * Real.exp (2 - s) * Real.exp (-x) * Real.exp (-y)) := fun u hu ↦ by
        have hle := norm_setIntegral_le_of_norm_le_const (hcell_lt n j)
          (C := C * Real.exp (2 - s) * Real.exp (-x) * Real.exp (-y))
          fun v hv ↦ by rw [Real.norm_eq_abs]; exact hbd_in u hu v hv
        rw [Real.norm_eq_abs, Measure.real, hvol n j] at hle
        exact hle.trans_eq (mul_comm _ _)
      have hnorm_out : |∫ u in dyadicCell n i, ∫ v in dyadicCell n j, Real.airyAi (u + v + s)| ≤
          h n * (h n * (C * Real.exp (2 - s) * Real.exp (-x) * Real.exp (-y))) := by
        have hle := norm_setIntegral_le_of_norm_le_const (hcell_lt n i)
          (C := h n * (C * Real.exp (2 - s) * Real.exp (-x) * Real.exp (-y)))
          fun u hu ↦ by rw [Real.norm_eq_abs]; exact hnorm_inner u hu
        rw [Real.norm_eq_abs, Measure.real, hvol n i] at hle
        exact hle.trans_eq (mul_comm _ _)
      have hw_eq : w x * w y = C * Real.exp (2 - s) * Real.exp (-x) * Real.exp (-y) := by
        dsimp only [w]
        have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ C * Real.exp (2 - s))
        calc _ = (Real.sqrt (C * Real.exp (2 - s)) * Real.sqrt (C * Real.exp (2 - s))) *
              Real.exp (-x) * Real.exp (-y) := by ring
          _ = _ := by rw [hsq]
      rw [hw_eq]
      calc (h n)⁻¹ * (h n)⁻¹ *
            |∫ u in dyadicCell n i, ∫ v in dyadicCell n j, Real.airyAi (u + v + s)|
          ≤ (h n)⁻¹ * (h n)⁻¹ *
              (h n * (h n * (C * Real.exp (2 - s) * Real.exp (-x) * Real.exp (-y)))) := by gcongr
        _ = _ := by field_simp [hh.ne']
    · have h0 : K n x y = 0 := by
        dsimp only [K]; rw [twStepKer_def]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬(x ∈ dyadicCell n i ∧ y ∈ dyadicCell n j) := by
          rintro ⟨hi, hj⟩
          apply hxy
          have hmem : ∀ (k : Fin (4 ^ n)) (z : ℝ), z ∈ dyadicCell n k → 0 < z ∧ z ≤ (2 : ℝ) ^ n :=
            fun k z hz ↦ by
              rw [hcell_eq] at hz
              have hk : ((k.1 : ℝ) + 1) * h n ≤ (2 : ℝ) ^ n := by
                have hk' : ((k.1 : ℝ) + 1) ≤ (4 : ℝ) ^ n := by exact_mod_cast k.2
                dsimp only [h]
                calc _ ≤ (4 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) :=
                      mul_le_mul_of_nonneg_right hk' (by positivity)
                  _ = (2 : ℝ) ^ n := by
                      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, zpow_neg,
                        zpow_natCast, show 2 * n = n + n by omega, pow_add, mul_assoc,
                        mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), mul_one]
              exact ⟨lt_of_le_of_lt (by positivity) hz.1, hz.2.trans hk⟩
          exact ⟨hmem i x hi, hmem j y hj⟩
        by_cases h1 : x ∈ dyadicCell n i
        · have h2 : y ∉ dyadicCell n j := fun h2 ↦ hnot ⟨h1, h2⟩
          simp [indicator_of_notMem h2]
        · simp [indicator_of_notMem h1]
      rw [h0, abs_zero]; exact mul_nonneg (hw_nn x) (hw_nn y)
  have hK_lim : ∀ x y : ℝ, Tendsto (fun n ↦ K n x y) atTop
      (𝓝 (if 0 < x ∧ 0 < y then airyHankelShift s x y else 0)) := fun x y ↦ by
    split_ifs with hpos
    · rw [airyHankelShift_def]
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
        (Real.continuous_airyAi.continuousAt (x := x + y + s)) (ε / 2) (half_pos hε)
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max x y)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hh : 0 < h n := by dsimp only [h]; positivity
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by
        have hlt : n < 2 ^ n := Nat.lt_two_pow_self
        exact_mod_cast hlt
      have hxn : x ≤ (2 : ℝ) ^ n := by
        have : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hn
        linarith [le_max_left x y]
      have hyn : y ≤ (2 : ℝ) ^ n := by
        have : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hn
        linarith [le_max_right x y]
      have hhn : h n < δ / 2 := by
        have hn2 : 2 / δ < (2 : ℝ) ^ n := by
          have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hn
          linarith
        dsimp only [h]; rw [zpow_neg, zpow_natCast]
        have hmul := (div_lt_iff₀ hδ).mp hn2
        rw [inv_lt_comm₀ (pow_pos zero_lt_two n) (half_pos hδ)]
        linarith [show (δ / 2)⁻¹ = 2 / δ by field_simp [hδ.ne']]
      obtain ⟨i, hi, _⟩ := dyadicCell_mem_iff hpos.1 hxn
      obtain ⟨j, hj, _⟩ := dyadicCell_mem_iff hpos.2 hyn
      dsimp only [K]; rw [stepKernel_dyadic_eq_of_mem hi hj, Real.dist_eq]
      dsimp only [M]; rw [Matrix.of_apply]
      have hsub : (h n)⁻¹ * (h n)⁻¹ *
          (∫ u in dyadicCell n i, ∫ v in dyadicCell n j, Real.airyAi (u + v + s)) -
          Real.airyAi (x + y + s) =
          (h n)⁻¹ * (h n)⁻¹ *
            ∫ u in dyadicCell n i, ∫ v in dyadicCell n j,
              (Real.airyAi (u + v + s) - Real.airyAi (x + y + s)) := by
        have hsub1 : ∀ u : ℝ, ∫ v in dyadicCell n j,
            (Real.airyAi (u + v + s) - Real.airyAi (x + y + s)) =
            (∫ v in dyadicCell n j, Real.airyAi (u + v + s)) -
              h n * Real.airyAi (x + y + s) := fun u ↦ by
          have hct_v : Continuous fun v : ℝ ↦ Real.airyAi (u + v + s) :=
            Real.continuous_airyAi.comp ((continuous_const.add continuous_id).add continuous_const)
          rw [integral_sub
            (hct_v.integrableOn_Icc.mono_set (by rw [hcell_eq]; exact Ioc_subset_Icc_self))
            (integrableOn_const (hs := (hcell_lt n j).ne))]
          simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol n j,
            smul_eq_mul]
        simp_rw [hsub1]
        have hint_u : IntegrableOn (fun u ↦ ∫ v in dyadicCell n j, Real.airyAi (u + v + s))
            (dyadicCell n i) := by
          have hct : Continuous fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s) :=
            Real.continuous_airyAi.comp ((continuous_fst.add continuous_snd).add continuous_const)
          have hp : IntegrableOn (fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s))
              (dyadicCell n i ×ˢ dyadicCell n j) :=
            (hct.continuousOn.integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono (by rw [hcell_eq]; exact Ioc_subset_Icc_self)
                (by rw [hcell_eq]; exact Ioc_subset_Icc_self))
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
          exact hp.integral_prod_left
        rw [integral_sub hint_u (integrableOn_const (hs := (hcell_lt n i).ne))]
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol n i, smul_eq_mul]
        field_simp [hh.ne']
      rw [hsub, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      have hdiff_lt : ∀ u ∈ dyadicCell n i, ∀ v ∈ dyadicCell n j,
          |Real.airyAi (u + v + s) - Real.airyAi (x + y + s)| ≤ ε / 2 := fun u hu v hv ↦ by
        rw [hcell_eq] at hi hj hu hv
        have hdi : ((i.1 : ℝ) + 1) * h n - (i.1 : ℝ) * h n = h n := by ring
        have hdj : ((j.1 : ℝ) + 1) * h n - (j.1 : ℝ) * h n = h n := by ring
        have hd1 : |(u + v + s) - (x + y + s)| < δ := by
          rw [show (u + v + s) - (x + y + s) = (u - x) + (v - y) by ring]
          have hux : |u - x| ≤ h n :=
            abs_le.mpr ⟨by linarith [hi.2, hu.1, hdi], by linarith [hi.1, hu.2, hdi]⟩
          have hvy : |v - y| ≤ h n :=
            abs_le.mpr ⟨by linarith [hj.2, hv.1, hdj], by linarith [hj.1, hv.2, hdj]⟩
          exact (abs_add_le _ _).trans_lt (by linarith)
        have hlt := hcont (x := u + v + s) (by rw [Real.dist_eq]; exact hd1)
        rw [Real.dist_eq] at hlt
        exact hlt.le
      have hin : ∀ u ∈ dyadicCell n i,
          |∫ v in dyadicCell n j, (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))| ≤
            h n * (ε / 2) := fun u hu ↦ by
        have hle := norm_setIntegral_le_of_norm_le_const (hcell_lt n j) (C := ε / 2)
          fun v hv ↦ by rw [Real.norm_eq_abs]; exact hdiff_lt u hu v hv
        rw [Real.norm_eq_abs, Measure.real, hvol n j] at hle
        exact hle.trans_eq (mul_comm _ _)
      have hout : |∫ u in dyadicCell n i, ∫ v in dyadicCell n j,
          (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))| ≤ h n * (h n * (ε / 2)) := by
        have hle := norm_setIntegral_le_of_norm_le_const (hcell_lt n i) (C := h n * (ε / 2))
          fun u hu ↦ by rw [Real.norm_eq_abs]; exact hin u hu
        rw [Real.norm_eq_abs, Measure.real, hvol n i] at hle
        exact hle.trans_eq (mul_comm _ _)
      have hle : (h n)⁻¹ * (h n)⁻¹ * |∫ u in dyadicCell n i, ∫ v in dyadicCell n j,
          (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))| ≤ ε / 2 := by
        calc _ ≤ (h n)⁻¹ * (h n)⁻¹ * (h n * (h n * (ε / 2))) := by gcongr
          _ = ε / 2 := by field_simp [hh.ne']
      linarith
    · refine tendsto_const_nhds.congr fun n ↦ (stepKernel_dyadic_eq_zero_of_nonpos
        (by by_contra h'; push Not at h'; exact hpos h')).symm
  have hlim := tendsto_measureFredholmDet_of_dominated hKm hw_nn hw_nn hK_bd hw_int hK_lim
  have hdet_eq :
      measureFredholmDet μ (fun x y ↦ if 0 < x ∧ 0 < y then airyHankelShift s x y else 0) =
        airyHankelCdf s := by
    rw [airyHankelCdf_eq_measureFredholmDet]
    exact measureFredholmDet_congr_ae_Ioi fun x hx y hy ↦ by
      simp [hx, hy, airyHankelShift_def]
  rw [hdet_eq] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hdet_nn)

/-- **Tracy–Widom / Ferrari–Spohn determinant identity**: for all `s : ℝ`,
`goeAiryFredholmDet s = (airyHankelCdf s) ^ 2`. -/
theorem goeAiryFredholmDet_eq_airyHankelCdf_sq (s : ℝ) :
    goeAiryFredholmDet s = (airyHankelCdf s) ^ 2 := by
  obtain ⟨s₀, hs₀⟩ := goeAiryFredholmDet_eq_airyHankelCdf_sq_of_large
  let f : ℂ → ℂ := goeAiryFredholmDetC
  let g : ℂ → ℂ := fun z ↦ (airyHankelCdfC z) ^ 2
  have hf : AnalyticOnNhd ℂ f Set.univ :=
    differentiable_goeAiryFredholmDetC.differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    (differentiable_airyHankelCdfC.pow 2).differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] ((s₀ + 1 : ℝ) : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVo, hVm, hVU⟩ := hU
    obtain ⟨r, hr0, hrV⟩ := Metric.isOpen_iff.mp hVo _ hVm
    let t : ℝ := s₀ + 1 + min (r / 2) 1
    have ht_ge : s₀ ≤ t := by
      have : 0 < min (r / 2) 1 := lt_min (half_pos hr0) zero_lt_one
      linarith
    have ht_ne : (t : ℂ) ≠ ((s₀ + 1 : ℝ) : ℂ) := by
      intro heq
      have h1 : t = s₀ + 1 := Complex.ofReal_injective heq
      have : 0 < min (r / 2) 1 := lt_min (half_pos hr0) zero_lt_one
      linarith
    have ht_V : (t : ℂ) ∈ V := hrV (by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have hpos : 0 < min (r / 2) 1 := lt_min (half_pos hr0) zero_lt_one
      have hle : min (r / 2) 1 ≤ r / 2 := min_le_left _ _
      rw [show t - (s₀ + 1) = min (r / 2) 1 by dsimp only [t]; ring, abs_of_pos hpos]
      linarith)
    refine ⟨(t : ℂ), hVU ⟨ht_V, ht_ne⟩, ?_⟩
    dsimp only [f, g]
    rw [goeAiryFredholmDetC_ofReal, airyHankelCdfC_ofReal, ← Complex.ofReal_pow, hs₀ t ht_ge]
  have heq : f (s : ℂ) = g (s : ℂ) :=
    hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ (Set.mem_univ _) hfreq
      (Set.mem_univ _)
  dsimp only [f, g] at heq
  rw [goeAiryFredholmDetC_ofReal, airyHankelCdfC_ofReal, ← Complex.ofReal_pow] at heq
  exact Complex.ofReal_injective heq

/-- **Square-root GOE Airy identity**: for all `s : ℝ`,
`Real.sqrt (goeAiryFredholmDet s) = airyHankelCdf s`. -/
theorem sqrt_goeAiryFredholmDet_eq_airyHankelCdf (s : ℝ) :
    Real.sqrt (goeAiryFredholmDet s) = airyHankelCdf s := by
  rw [goeAiryFredholmDet_eq_airyHankelCdf_sq, Real.sqrt_sq (airyHankelCdf_nonneg s)]

/-- Nonnegativity of `goeAiryFredholmDet s` for all `s : ℝ`. -/
theorem goeAiryFredholmDet_nonneg (s : ℝ) : 0 ≤ goeAiryFredholmDet s := by
  rw [goeAiryFredholmDet_eq_airyHankelCdf_sq]; positivity

/-- Right-tail limit `goeAiryFredholmDet s → 1` as `s → +∞`. -/
theorem tendsto_goeAiryFredholmDet_atTop : Tendsto goeAiryFredholmDet atTop (𝓝 1) := by
  have hfun : goeAiryFredholmDet = fun s ↦ (airyHankelCdf s) ^ 2 :=
    funext goeAiryFredholmDet_eq_airyHankelCdf_sq
  rw [hfun]
  simpa using tendsto_airyHankelCdf_atTop.pow 2

/-- Explicit Fredholm series expansion of `airyHankelCdf s`, matching
`EdgeUniversality.tracyWidomGOECdf s` term-by-term. -/
theorem airyHankelCdf_eq_series (s : ℝ) :
    airyHankelCdf s =
      ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
          (Matrix.of fun i j : Fin k ↦ (TauCeti.airyAi (x i + x j + s)).re).det := by
  rw [airyHankelCdf_def]
  simp_rw [airyHankelTerm_def]

end ProbabilityTheory

end
