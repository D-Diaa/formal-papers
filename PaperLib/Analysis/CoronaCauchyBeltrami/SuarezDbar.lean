module

public import TauCeti.Analysis.Complex.Pompeiu.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaWolffTheorem
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.Poisson.Series

/-!
# Bounded Carleson $\bar\partial$-Solver on the Open Unit Disc

This module proves a (under standard Lean axioms) bounded $\bar\partial$-solver on `ball (0 : ℂ) 1`
for compactly
supported $C^2$ data `G : ℂ → ℂ` satisfying a Euclidean boundary-ball Carleson bound and a local
`(1 - ‖z‖)`-weighted supremum bound:

1. **Boundary-ball Carleson measure and $H^2$ embedding**: translates the boundary-ball Carleson
   condition into `IsCarlesonMeasureWith` for `CoronaWolff.discCarlesonMeasure (fun z ↦ ‖G z‖)` and
   derives the Carleson $H^2$ embedding for functions holomorphic across `closedBall 0 1`.
2. **Cauchy–Fourier and Poisson–Cauchy kernel identities**: computes the circle integrals of
   `(e^{iθ} - z)⁻¹ e^{imθ}` and `P_w(e^{iθ}) (e^{iθ} - z)⁻¹` by termwise geometric-series
   integration.
3. **Cauchy-transform $H^1$-duality pairing bound**: combines Fubini's theorem for
   `TauCeti.cauchyTransform G` with polynomial Riesz factorization and the Carleson $H^2$ embedding.
4. **Bounded $\bar\partial$-solver (`exists_dbar_bounded_of_carleson`)**: corrects the Cauchy
   transform by a holomorphic Poisson integral via Hahn–Banach / $L^1$–$L^\infty$ duality and bounds
   the resulting Möbius Cauchy–Green integral via a near-disc and dyadic far-annulus decomposition.
-/

public section

open Set Metric Filter MeasureTheory Complex TauCeti
open scoped ComplexConjugate Topology Real Interval ENNReal NNReal

namespace Complex

/-- Explicit universal Carleson constant in the bounded $\bar\partial$-solver on
`ball (0 : ℂ) 1`. -/
noncomputable def dbarCarlesonConst : ℝ := (10 : ℝ) ^ 9

/-- Definitional unfolding of `Complex.dbarCarlesonConst`. -/
theorem dbarCarlesonConst_def : dbarCarlesonConst = (10 : ℝ) ^ 9 := by
  rw [dbarCarlesonConst]

/-- Positivity of `Complex.dbarCarlesonConst`. -/
theorem dbarCarlesonConst_pos : 0 < dbarCarlesonConst := by
  rw [dbarCarlesonConst_def]
  norm_num

/-! ### Section 1: Boundary-ball Carleson measure and $H^2$ embedding -/

/-- Chordal distance on the unit circle is bounded by angular distance:
`‖exp (x * I) - exp (y * I)‖ ≤ |x - y|`. -/
private lemma norm_exp_sub_exp_le (x y : ℝ) :
    ‖Complex.exp (x * I) - Complex.exp (y * I)‖ ≤ |x - y| := by
  have hfac : Complex.exp (x * I) - Complex.exp (y * I) =
      Complex.exp (y * I) * (Complex.exp (((x - y : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp (((x - y : ℝ) : ℂ) * I) - 1‖ ^ 2 ≤ |x - y| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hcos := Real.cos_two_mul' ((x - y) / 2)
    rw [show 2 * ((x - y) / 2) = x - y by ring] at hcos
    have hsin_sq : Real.sin ((x - y) / 2) ^ 2 ≤ ((x - y) / 2) ^ 2 := by
      rw [← sq_abs, ← sq_abs ((x - y) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    nlinarith [Real.cos_sq_add_sin_sq (x - y), Real.cos_sq_add_sin_sq ((x - y) / 2), hcos,
      sq_abs (x - y)]
  nlinarith [norm_nonneg (Complex.exp (((x - y : ℝ) : ℂ) * I) - 1), abs_nonneg (x - y)]

/-- A boundary-ball Carleson bound for `‖G‖` implies `IsCarlesonMeasureWith Λ.toNNReal` for the
corresponding disc Carleson measure on `ℝ × ℝ`. -/
private theorem isCarlesonMeasureWith_of_boundary_ball_carleson
    {G : ℂ → ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hG_cont : Continuous G) (hG_supp : HasCompactSupport G)
    (hG_carl : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ r : ℝ, 0 < r →
      ∫ z in ball (0 : ℂ) 1 ∩ ball ζ r, ‖G z‖ ≤ Λ * r) :
    IsCarlesonMeasureWith Λ.toNNReal (volume : Measure ℝ)
      (CoronaWolff.discCarlesonMeasure fun z ↦ ‖G z‖) := by
  set g : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
      ENNReal.ofReal (‖G ((1 - p.2) • Complex.exp (p.1 * I))‖ * (1 - p.2))
    else 0
  rw [isCarlesonMeasureWith_iff]
  refine ⟨?_, fun c r hr ↦ ?_⟩
  · rw [CoronaWolff.discCarlesonMeasure_def,
      withDensity_apply _ (MeasurableSet.univ.prod measurableSet_Iic)]
    trans ∫⁻ _ in (univ : Set ℝ) ×ˢ Iic (0 : ℝ), (0 : ℝ≥0∞)
    · refine setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Iic) fun p hp ↦ ?_
      have hnot : ¬(p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1) :=
        fun h ↦ not_lt.mpr hp.2 h.2.1
      simp only [hnot, ↓reduceIte]
    · exact lintegral_zero
  · rw [CoronaWolff.discCarlesonMeasure_def,
      withDensity_apply _ (measurableSet_carlesonTent c r), Real.volume_ball]
    set ζ : ℂ := Complex.exp (c * I)
    have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I c
    set h : ℂ → ℝ≥0∞ := (ball ζ (2 * r)).indicator (fun z ↦ ENNReal.ofReal ‖G z‖)
    have hh_meas : Measurable h :=
      (ENNReal.measurable_ofReal.comp hG_cont.measurable.norm).indicator measurableSet_ball
    have hdom_m : MeasurableSet (Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1) :=
      measurableSet_Ico.prod measurableSet_Ioo
    have hpt : ∀ p : ℝ × ℝ,
        (carlesonTent c r).indicator g p ≤
          (Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1).indicator
            (fun p ↦ ENNReal.ofReal (1 - p.2) * h ((1 - p.2) • Complex.exp (p.1 * I))) p := by
      intro p
      by_cases htent : p ∈ carlesonTent c r
      · rw [Set.indicator_of_mem htent]
        by_cases hdom : p ∈ Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hdom]
          have hmem_z : (1 - p.2) • Complex.exp (p.1 * I) ∈ ball ζ (2 * r) := by
            rw [mem_ball, dist_eq_norm]
            have hdecomp : (1 - p.2) • Complex.exp (p.1 * I) - ζ =
                (1 - p.2) • (Complex.exp (p.1 * I) - ζ) - p.2 • ζ := by
              simp only [Complex.real_smul]; push_cast; ring
            have h1mp_pos : 0 < 1 - p.2 := by linarith [hdom.2.2]
            have h1mp_lt1 : 1 - p.2 < 1 := by linarith [hdom.2.1]
            have hθ : |p.1 - c| < r := by
              simpa [Real.dist_eq] using (mem_carlesonTent_iff.mp htent).1
            have hp2 : p.2 < r := (mem_carlesonTent_iff.mp htent).2.2
            rw [hdecomp]
            calc ‖(1 - p.2) • (Complex.exp (p.1 * I) - ζ) - p.2 • ζ‖
                ≤ ‖(1 - p.2) • (Complex.exp (p.1 * I) - ζ)‖ + ‖p.2 • ζ‖ := norm_sub_le _ _
              _ = (1 - p.2) * ‖Complex.exp (p.1 * I) - ζ‖ + p.2 * ‖ζ‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg h1mp_pos.le,
                    Real.norm_of_nonneg hdom.2.1.le]
              _ ≤ 1 * |p.1 - c| + p.2 * 1 := by
                  rw [hζ]
                  exact add_le_add (mul_le_mul h1mp_lt1.le (norm_exp_sub_exp_le p.1 c)
                    (norm_nonneg _) zero_le_one) le_rfl
              _ < 2 * r := by linarith
          simp only [g, hdom.1, hdom.2, and_self, ↓reduceIte, h, Set.indicator_of_mem hmem_z]
          rw [mul_comm (‖G _‖), ENNReal.ofReal_mul (by linarith [hdom.2.2])]
        · have hnot : ¬(p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1) :=
            fun h' ↦ hdom ⟨h'.1, h'.2⟩
          simp only [g, hnot, ↓reduceIte, zero_le]
      · simp only [Set.indicator_of_notMem htent, zero_le]
    have hG_int : IntegrableOn (fun z : ℂ ↦ ‖G z‖) (ball (0 : ℂ) 1 ∩ ball ζ (2 * r)) volume :=
      (hG_cont.integrable_of_hasCompactSupport hG_supp).norm.integrableOn
    calc ∫⁻ p in carlesonTent c r, g p
        = ∫⁻ p, (carlesonTent c r).indicator g p :=
          (lintegral_indicator (measurableSet_carlesonTent c r) g).symm
      _ ≤ ∫⁻ p, (Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1).indicator
            (fun p ↦ ENNReal.ofReal (1 - p.2) * h ((1 - p.2) • Complex.exp (p.1 * I))) p :=
          lintegral_mono hpt
      _ = ∫⁻ p in Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1,
            ENNReal.ofReal (1 - p.2) * h ((1 - p.2) • Complex.exp (p.1 * I)) :=
          lintegral_indicator hdom_m _
      _ = ∫⁻ z in ball (0 : ℂ) 1, h z :=
          CoronaWolff.lintegral_discCarleson_eq_setLIntegral_ball hh_meas
      _ = ∫⁻ z in ball (0 : ℂ) 1 ∩ ball ζ (2 * r), ENNReal.ofReal ‖G z‖ := by
          dsimp only [h]
          rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
            Set.inter_comm]
      _ = ENNReal.ofReal (∫ z in ball (0 : ℂ) 1 ∩ ball ζ (2 * r), ‖G z‖) :=
          (ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
      _ ≤ ENNReal.ofReal (Λ * (2 * r)) :=
          ENNReal.ofReal_le_ofReal (hG_carl ζ hζ (2 * r) (by positivity))
      _ = (Λ.toNNReal : ℝ≥0∞) * ENNReal.ofReal (2 * r) := by
          rw [ENNReal.ofReal_mul hΛ]; rfl

/-- **Carleson $H^2$ embedding** for a boundary-ball Carleson weight `‖G‖` on `ball (0 : ℂ) 1`:
for every `F` holomorphic on `ball 0 R` (`1 < R`),
`∫⁻ z in ball 0 1, ofReal (‖F z‖ ^ 2 * ‖G z‖)` is bounded by
`ofReal (4 * 10 ^ 7 * Λ) * ofReal (∫ θ in 0..(2 * π), ‖F (e^{iθ})‖ ^ 2)`. -/
private theorem carleson_h2_embedding
    {G F : ℂ → ℂ} {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 1 < R)
    (hG_cont : Continuous G) (hG_supp : HasCompactSupport G)
    (hG_carl : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ r : ℝ, 0 < r →
      ∫ z in ball (0 : ℂ) 1 ∩ ball ζ r, ‖G z‖ ≤ Λ * r)
    (hF : DifferentiableOn ℂ F (ball 0 R)) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖F z‖ ^ 2 * ‖G z‖) ≤
      ENNReal.ofReal (4 * (10 : ℝ) ^ 7 * Λ) *
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖F (Complex.exp (θ * I))‖ ^ 2) := by
  let ν : Measure (ℝ × ℝ) := CoronaWolff.discCarlesonMeasure fun z ↦ ‖G z‖
  let u : ℝ × ℝ → ℂ := fun p ↦
    if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
      F ((1 - p.2) • Complex.exp (p.1 * I))
    else 0
  let φ : ℝ → ℂ := fun θ ↦
    if θ ∈ Ico (-2 * π) (4 * π) then F (Complex.exp (θ * I)) else 0
  have hcarl : IsCarlesonMeasureWith Λ.toNNReal (volume : Measure ℝ) ν :=
    isCarlesonMeasureWith_of_boundary_ball_carleson hΛ hG_cont hG_supp hG_carl
  have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ (1 - p.2) • Complex.exp (p.1 * I)) := by fun_prop
  have hu_meas : Measurable u := by
    have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦ F ((1 - p.2) • Complex.exp (p.1 * I)))
        (Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1) := by
      refine hF.continuousOn.comp hmap_cont.continuousOn fun p hp ↦ ?_
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hp.2.2]),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith [hp.2.1, hR]
    exact hcont_on.measurable_piecewise continuousOn_const
      (measurableSet_Ico.prod measurableSet_Ioo)
  have hφ_meas : Measurable φ := by
    have hcont_on : ContinuousOn (fun θ : ℝ ↦ F (Complex.exp (θ * I))) (Ico (-2 * π) (4 * π)) :=
      hF.continuousOn.comp (by fun_prop) fun θ _ ↦ by simp [hR]
    exact hcont_on.measurable_piecewise continuousOn_const measurableSet_Ico
  let h_ball : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (‖F z‖ ^ 2 * ‖G z‖))
  have hh_meas : Measurable h_ball := by
    classical
    have hF_ind : Measurable ((ball (0 : ℂ) 1).piecewise F (fun _ ↦ 0)) :=
      (hF.continuousOn.mono (ball_subset_ball hR.le)).measurable_piecewise continuousOn_const
        isOpen_ball.measurableSet
    have h_eq : h_ball = (ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal (‖(ball (0 : ℂ) 1).piecewise F (fun _ ↦ 0) z‖ ^ 2 * ‖G z‖)) := by
      ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [h_ball, Set.indicator_of_mem hz, Set.piecewise_eq_of_mem _ _ _ hz]
      · simp [h_ball, Set.indicator_of_notMem hz]
    rw [h_eq]
    exact (ENNReal.measurable_ofReal.comp
      ((hF_ind.norm.pow_const 2).mul hG_cont.measurable.norm)).indicator isOpen_ball.measurableSet
  have hlhs_eq : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖F z‖ ^ 2 * ‖G z‖) =
      ∫⁻ q, ‖u q‖ₑ ^ (2 : ℝ) ∂ν := by
    have hdens_m : Measurable (fun p : ℝ × ℝ ↦
        if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
          ENNReal.ofReal (‖G ((1 - p.2) • Complex.exp (p.1 * I))‖ * (1 - p.2))
        else 0) :=
      Measurable.ite (measurableSet_Ico.prod measurableSet_Ioo)
        (ENNReal.measurable_ofReal.comp
          ((hG_cont.measurable.norm.comp hmap_cont.measurable).mul
            (measurable_const.sub measurable_snd))) measurable_const
    have h1 : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖F z‖ ^ 2 * ‖G z‖) =
        ∫⁻ z in ball (0 : ℂ) 1, h_ball z :=
      setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
        simp [h_ball, Set.indicator_of_mem hz]
    rw [h1, ← CoronaWolff.lintegral_discCarleson_eq_setLIntegral_ball hh_meas,
      show ν = CoronaWolff.discCarlesonMeasure (fun z ↦ ‖G z‖) from rfl,
      CoronaWolff.discCarlesonMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ hdens_m (hu_meas.eNorm.pow_const 2),
      ← lintegral_indicator (measurableSet_Ico.prod measurableSet_Ioo)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1
    · have hz_ball : (1 - p.2) • Complex.exp (p.1 * I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hp.2.2]),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith [hp.2.1]
      have h1mt : 0 ≤ 1 - p.2 := by linarith [hp.2.2]
      have hsq_enorm : ‖F ((1 - p.2) • Complex.exp (p.1 * I))‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖F ((1 - p.2) • Complex.exp (p.1 * I))‖ ^ 2) := by
        rw [← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two]
      simp only [Set.indicator_of_mem hp, h_ball, Set.indicator_of_mem hz_ball,
        Pi.mul_apply, u, hp.1, hp.2, and_self, ↓reduceIte, hsq_enorm]
      rw [← ENNReal.ofReal_mul h1mt, ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) h1mt)]
      congr 1; ring
    · have hnot : ¬(p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1) := fun h ↦ hp ⟨h.1, h.2⟩
      simp only [Set.indicator_of_notMem hp, Pi.mul_apply, u, hnot, ↓reduceIte, zero_mul]
  have hφ_int : ∫⁻ x : ℝ, ‖φ x‖ₑ ^ (2 : ℝ) =
      3 * ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖F (Complex.exp (θ * I))‖ ^ 2) := by
    have h1 : ∫⁻ x : ℝ, ‖φ x‖ₑ ^ (2 : ℝ) =
        ∫⁻ θ in Ico (-2 * π) (4 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθ : θ ∈ Ico (-2 * π) (4 * π)
      · simp only [Set.indicator_of_mem hθ, φ, hθ, ↓reduceIte]
        rw [← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      · simp only [Set.indicator_of_notMem hθ, φ, hθ, ↓reduceIte, eNorm_zero]
        exact ENNReal.zero_rpow_of_pos (by norm_num)
    have hsplit : Ico (-2 * π) (4 * π) =
        Ico (-2 * π) 0 ∪ (Ico 0 (2 * π) ∪ Ico (2 * π) (4 * π)) := by
      ext θ; simp only [mem_Ico, mem_union]; constructor
      · intro ⟨h1, h2⟩
        by_cases h0 : θ < 0
        · exact Or.inl ⟨h1, h0⟩
        · by_cases h2p : θ < 2 * π
          · exact Or.inr (Or.inl ⟨not_lt.mp h0, h2p⟩)
          · exact Or.inr (Or.inr ⟨not_lt.mp h2p, h2⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [Real.pi_pos]
    have hshift : ∀ n : ℤ,
        ∫⁻ θ in Ico ((n : ℝ) * (2 * π)) ((n : ℝ) * (2 * π) + 2 * π),
          ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) =
        ∫⁻ θ in Ico (0 : ℝ) (2 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) := by
      intro n
      set a : ℝ := (n : ℝ) * (2 * π)
      have hpre : (fun θ : ℝ ↦ θ + -a) ⁻¹' Ico (0 : ℝ) (2 * π) = Ico a (a + 2 * π) := by
        ext θ; simp only [mem_preimage, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
          constructor <;> linarith
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (-a)
      have hsh := hmp.setLIntegral_comp_preimage_emb
        (Homeomorph.addRight (-a)).measurableEmbedding
        (fun θ : ℝ ↦ ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2)) (Ico (0 : ℝ) (2 * π))
      rw [hpre] at hsh
      rw [← hsh]
      refine setLIntegral_congr_fun measurableSet_Ico fun θ _ ↦ ?_
      have harg : (((θ + -a : ℝ) : ℂ) * I) = (θ : ℂ) * I + (-n : ℤ) * (2 * π * I) := by
        simp only [a, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
          Complex.ofReal_intCast, Complex.ofReal_ofNat, Int.cast_neg]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hcontF : ContinuousOn (fun θ : ℝ ↦ ‖F (Complex.exp (θ * I))‖ ^ 2) (Icc 0 (2 * π)) :=
      ((hF.continuousOn.comp (by fun_prop) fun θ _ ↦ by simp [hR]).norm).pow 2
    have hint_eq : ∫⁻ θ in Ico (0 : ℝ) (2 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖F (Complex.exp (θ * I))‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by positivity),
        ofReal_integral_eq_lintegral_ofReal (hcontF.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ ↦ sq_nonneg _), setLIntegral_congr Ico_ae_eq_Ioc]
    have hdisj1 : Disjoint (Ico (-2 * π) (0 : ℝ)) (Ico 0 (2 * π) ∪ Ico (2 * π) (4 * π)) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ by
        rcases hy with h | h <;> linarith [hx.2, h.1, Real.pi_pos]
    have hdisj2 : Disjoint (Ico (0 : ℝ) (2 * π)) (Ico (2 * π) (4 * π)) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ not_lt.mpr hy.1 hx.2
    rw [h1, hsplit, lintegral_union (measurableSet_Ico.union measurableSet_Ico) hdisj1,
      lintegral_union measurableSet_Ico hdisj2]
    have hs1 : ∫⁻ θ in Ico (-2 * π) 0, ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) =
        ∫⁻ θ in Ico (0 : ℝ) (2 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) := by
      have h := hshift (-1)
      rwa [show ((-1 : ℤ) : ℝ) * (2 * π) = -2 * π by norm_num,
        show (-2 * π : ℝ) + 2 * π = 0 by ring] at h
    have hs2 : ∫⁻ θ in Ico (2 * π) (4 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) =
        ∫⁻ θ in Ico (0 : ℝ) (2 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) := by
      have h := hshift 1
      rwa [show ((1 : ℤ) : ℝ) * (2 * π) = 2 * π by norm_num,
        show (2 : ℝ) * π + 2 * π = 4 * π by ring] at h
    rw [hs1, hs2, hint_eq]; ring
  have hD : IsDoublingMeasureWith 2 (volume : Measure ℝ) := isDoublingMeasureWith_two_volume_real
  have hM2 : ∫⁻ x : ℝ, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 *
        ∫⁻ x : ℝ, ‖φ x‖ₑ ^ (2 : ℝ) := by
    rw [← TauCeti.uncenteredMaximalFunction_enorm]
    exact hD.lintegral_rpow_uncenteredMaximalFunction_ennreal_le hφ_meas.eNorm.aemeasurable
      (by norm_num)
  calc ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖F z‖ ^ 2 * ‖G z‖)
      = ∫⁻ q, ‖u q‖ₑ ^ (2 : ℝ) ∂ν := hlhs_eq
    _ ≤ (Λ.toNNReal : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          ∫⁻ x : ℝ, nontangentialMaximalFunction 1 u x ^ (2 : ℝ) :=
        lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one
          hD hcarl hu_meas.eNorm.aemeasurable (by norm_num)
    _ ≤ (Λ.toNNReal : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          ∫⁻ x : ℝ, (ENNReal.ofReal (5 * π) *
            TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x) ^ (2 : ℝ) :=
        mul_le_mul_right (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
          (CoronaWolff.nontangentialMaximalFunction_holo_le hR hF x) (by norm_num)) _
    _ = (Λ.toNNReal : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 * (ENNReal.ofReal (5 * π) ^ (2 : ℝ) *
          ∫⁻ x : ℝ, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x ^ (2 : ℝ)) := by
        have hpow : (fun x : ℝ ↦ (ENNReal.ofReal (5 * π) *
            TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x) ^ (2 : ℝ)) =
            fun x : ℝ ↦ ENNReal.ofReal (5 * π) ^ (2 : ℝ) *
              TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x ^ (2 : ℝ) := by
          ext x; exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        rw [hpow, lintegral_const_mul _
          ((TauCeti.measurable_uncenteredMaximalFunction _ _).pow_const _)]
    _ ≤ (Λ.toNNReal : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 * (ENNReal.ofReal (5 * π) ^ (2 : ℝ) *
          (ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 *
            ∫⁻ x : ℝ, ‖φ x‖ₑ ^ (2 : ℝ))) :=
        mul_le_mul_right (mul_le_mul_right hM2 _) _
    _ = ((Λ.toNNReal : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 * ENNReal.ofReal (5 * π) ^ (2 : ℝ) *
          ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 * 3) *
          ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖F (Complex.exp (θ * I))‖ ^ 2) := by
        rw [hφ_int]; ring
    _ ≤ ENNReal.ofReal (4 * (10 : ℝ) ^ 7 * Λ) *
          ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖F (Complex.exp (θ * I))‖ ^ 2) := by
        refine mul_le_mul_left ?_ _
        have h5pi : ENNReal.ofReal (5 * π) ^ (2 : ℝ) = ENNReal.ofReal ((5 * π) ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 5 * π)
            (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
        have hconst : (Λ.toNNReal : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 * ENNReal.ofReal (5 * π) ^ (2 : ℝ) *
            ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 * 3 =
            ENNReal.ofReal (Λ * (64 * (5 * π) ^ 2 * 8 * 64 * 3)) := by
          rw [h5pi, show (Λ.toNNReal : ℝ≥0∞) = ENNReal.ofReal Λ from rfl,
            show (2 : ℝ≥0∞) ^ 6 = ENNReal.ofReal 64 by norm_num,
            show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
            show 2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1) = (8 : ℝ) by norm_num,
            ← ENNReal.ofReal_mul hΛ, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [hconst]
        have hnum : 64 * (5 * π) ^ 2 * 8 * 64 * 3 ≤ 4 * (10 : ℝ) ^ 7 := by
          nlinarith [Real.pi_lt_four, Real.pi_pos]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ### Section 2: Fourier, Cauchy, and Poisson–Cauchy circle integral identities -/

/-- Orthogonality of nonzero integer Fourier modes on `[0, 2π]`. -/
private lemma integral_exp_int_mul_I {m : ℤ} (hm : m ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp ((m : ℂ) * (θ * I)) = 0 := by
  set c : ℂ := (m : ℂ) * I
  have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) I_ne_zero
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c)
      (Complex.exp ((m : ℂ) * (θ * I))) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp.const_mul c
    refine (h1.cexp.div_const c).congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hc]
    congr 1; dsimp only [c]; ring
  have hcont : Continuous (fun θ : ℝ ↦ Complex.exp ((m : ℂ) * (θ * I))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
    (hcont.intervalIntegrable 0 (2 * π))]
  have h2pi : c * ((2 * π : ℝ) : ℂ) = (m : ℂ) * (2 * π * I) := by
    dsimp only [c]; push_cast; ring
  rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    sub_self]

/-- Unified Fourier–Cauchy circle integral: for `‖z‖ < 1` and `m : ℤ`,
`∫_0^{2π} (e^{iθ} - z)⁻¹ e^{imθ} dθ` equals `2π z^n` if `m = n + 1` (`n : ℕ`) and `0` if `m ≤ 0`. -/
private theorem integral_inv_exp_sub_mul_exp_int {z : ℂ} (hz : ‖z‖ < 1) (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), (Complex.exp (θ * I) - z)⁻¹ * Complex.exp ((m : ℂ) * (θ * I)) =
      if 0 < m then ((2 * π : ℝ) : ℂ) * z ^ (m - 1).toNat else 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hμ_univ : μ.real univ = 2 * π := by
    simp [μ, Measure.real, Real.volume_Ioc, Real.pi_nonneg]
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    z ^ k * Complex.exp ((((m - (k + 1 : ℕ) : ℤ) : ℂ)) * (θ * I))
  have hnorm_exp : ∀ (a : ℤ) (θ : ℝ), ‖Complex.exp ((a : ℂ) * (θ * I))‖ = 1 := fun a θ ↦ by
    rw [show (a : ℂ) * (θ * I) = (((a : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    (by dsimp only [F]; fun_prop : Continuous (F k)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_sum : Summable (fun k : ℕ ↦ ∫ θ, ‖F k θ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (2 * π))
    have hle : ∫ θ, ‖F k θ‖ ∂μ ≤ ‖z‖ ^ k * μ.real univ := by
      rw [← Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, hnorm_exp, mul_one]
    rw [hμ_univ] at hle; linarith
  have hpt : ∀ θ : ℝ, (Complex.exp (θ * I) - z)⁻¹ * Complex.exp ((m : ℂ) * (θ * I)) =
      ∑' k : ℕ, F k θ := fun θ ↦ by
    have hq_norm : ‖z * Complex.exp (-(θ * I))‖ < 1 := by
      rw [norm_mul, show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hz
    have hgeom := (hasSum_geometric_of_norm_lt_one hq_norm).tsum_eq
    have hinv : (Complex.exp (θ * I) - z)⁻¹ =
        Complex.exp (-(θ * I)) * (1 - z * Complex.exp (-(θ * I)))⁻¹ := by
      have hprod : (Complex.exp (θ * I) - z) * Complex.exp (-(θ * I)) =
          1 - z * Complex.exp (-(θ * I)) := by
        rw [sub_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [← hprod, mul_inv, mul_left_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
    rw [hinv, ← hgeom, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp_eq : Complex.exp (-(θ * I)) * Complex.exp ((k : ℂ) * -(θ * I)) *
        Complex.exp ((m : ℂ) * (θ * I)) =
        Complex.exp (((m - (k + 1 : ℕ) : ℤ) : ℂ) * (θ * I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-(θ * I)) * (z ^ k * Complex.exp ((k : ℂ) * -(θ * I))) *
          Complex.exp ((m : ℂ) * (θ * I))
        = z ^ k * (Complex.exp (-(θ * I)) * Complex.exp ((k : ℂ) * -(θ * I)) *
            Complex.exp ((m : ℂ) * (θ * I))) := by ring
      _ = z ^ k * Complex.exp (((m - (k + 1 : ℕ) : ℤ) : ℂ) * (θ * I)) := by rw [hexp_eq]
  have hswap := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  rw [intervalIntegral.integral_of_le (by positivity)]
  change ∫ θ, (Complex.exp (θ * I) - z)⁻¹ * Complex.exp ((m : ℂ) * (θ * I)) ∂μ = _
  simp_rw [hpt]
  rw [← hswap]
  have hterm : ∀ k : ℕ, ∫ θ, F k θ ∂μ =
      if m = (k + 1 : ℕ) then ((2 * π : ℝ) : ℂ) * z ^ k else 0 := fun k ↦ by
    rw [← intervalIntegral.integral_of_le (by positivity)]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul]
    by_cases hmk : m = (k + 1 : ℕ)
    · simp only [hmk, ↓reduceIte, sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
      ring
    · have hne : m - (k + 1 : ℕ) ≠ 0 := sub_ne_zero.mpr hmk
      simp only [hmk, ↓reduceIte, integral_exp_int_mul_I hne, mul_zero]
  simp_rw [hterm]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceIte]
    set n : ℕ := (m - 1).toNat
    have hmn : m = ((n + 1 : ℕ) : ℤ) := by omega
    rw [tsum_eq_single n]
    · simp only [hmn, ↓reduceIte]
    · intro k hkn
      have hne : m ≠ (k + 1 : ℕ) := by omega
      simp only [hne, ↓reduceIte]
  · simp only [hm, ↓reduceIte]
    have hzero : ∀ k : ℕ, (if m = (k + 1 : ℕ) then ((2 * π : ℝ) : ℂ) * z ^ k else 0) = 0 :=
      fun k ↦ by
        have hne : m ≠ (k + 1 : ℕ) := by omega
        simp only [hne, ↓reduceIte]
    simp_rw [hzero]
    exact tsum_zero

/-- Algebraic Cauchy integral formula on the unit circle for polynomials:
for `‖z‖ < 1` and `Q : Polynomial ℂ`,
`∫_0^{2π} (e^{iθ} - z)⁻¹ e^{iθ} Q(e^{iθ}) dθ = 2π Q(z)`. -/
private theorem integral_inv_exp_sub_mul_poly {z : ℂ} (hz : ‖z‖ < 1) (Q : Polynomial ℂ) :
    ∫ θ in (0 : ℝ)..(2 * π),
      (Complex.exp (θ * I) - z)⁻¹ * Complex.exp (θ * I) * Q.eval (Complex.exp (θ * I)) =
      ((2 * π : ℝ) : ℂ) * Q.eval z := by
  have hQ_eval : ∀ w : ℂ, Q.eval w = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * w ^ k :=
    fun w ↦ Polynomial.eval_eq_sum_range w
  have hrewrite : (fun θ : ℝ ↦ (Complex.exp (θ * I) - z)⁻¹ * Complex.exp (θ * I) *
        Q.eval (Complex.exp (θ * I))) =
      fun θ : ℝ ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * ((Complex.exp (θ * I) - z)⁻¹ * Complex.exp (((k + 1 : ℕ) : ℂ) * (θ * I))) := by
    ext θ
    rw [hQ_eval (Complex.exp (θ * I)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul, show ((k + 1 : ℕ) : ℂ) * (θ * I) = (θ * I) + (k : ℂ) * (θ * I) by
      push_cast; ring, Complex.exp_add]
    ring
  rw [hrewrite, intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_finsetSum]
  · rw [hQ_eval z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul]
    have hmode := integral_inv_exp_sub_mul_exp_int hz ((k + 1 : ℕ) : ℤ)
    have hpos : (0 : ℤ) < (k + 1 : ℕ) := by omega
    have htoNat : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
    simp only [hpos, ↓reduceIte, htoNat, Int.cast_natCast] at hmode
    rw [hmode]; ring
  · intro k _
    have hne : ∀ θ : ℝ, Complex.exp (θ * I) - z ≠ 0 := fun θ h0 ↦ by
      have : ‖Complex.exp (θ * I)‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
      rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
    have hcont : Continuous (fun θ : ℝ ↦ Q.coeff k *
        ((Complex.exp (θ * I) - z)⁻¹ * Complex.exp (((k + 1 : ℕ) : ℂ) * (θ * I)))) :=
      continuous_const.mul (((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (θ * I) - z).inv₀
        hne).mul (by fun_prop))
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Continuity of `θ ↦ poissonKernel 0 w (e^{iθ})` for `w ∈ ball (0 : ℂ) 1`. -/
private lemma continuous_poissonKernel_exp {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Continuous (fun θ : ℝ ↦ poissonKernel 0 w (Complex.exp (θ * I))) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpos : ∀ θ : ℝ, Complex.exp (θ * I) - w ≠ 0 := fun θ h0 ↦ by
    have : ‖Complex.exp (θ * I)‖ = ‖w‖ := by rw [sub_eq_zero.mp h0]
    rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
  have hK_eq : (fun θ : ℝ ↦ poissonKernel 0 w (Complex.exp (θ * I))) =
      fun θ : ℝ ↦ (1 - ‖w‖ ^ 2) / ‖Complex.exp (θ * I) - w‖ ^ 2 := by
    ext θ; rw [poissonKernel_def]; simp [Complex.norm_exp_ofReal_mul_I]
  rw [hK_eq]
  exact continuous_const.div (by fun_prop) fun θ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hpos θ))

/-- Complex Fourier series of the Poisson kernel on the unit circle. -/
private lemma poissonKernel_eq_tsum_add_tsum {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) =
      (∑' n : ℕ, (w * Complex.exp (-(θ * I))) ^ n) +
        (∑' n : ℕ, (conj w * Complex.exp (θ * I)) ^ (n + 1)) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hlt : ‖w - 0‖ < ‖Complex.exp (θ * I) - 0‖ := by
    simpa [Complex.norm_exp_ofReal_mul_I] using hw1
  have hsum := Complex.ofRealCLM.hasSum (TauCeti.hasSum_poissonKernel hlt)
  have hq : w / Complex.exp (θ * I) = w * Complex.exp (-(θ * I)) := by
    rw [div_eq_mul_inv, Complex.exp_neg]
  have hq_conj : conj (w * Complex.exp (-(θ * I))) = conj w * Complex.exp (θ * I) := by
    rw [map_mul, ← Complex.exp_conj]
    congr 2; simp [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hterm : ∀ n : ℕ,
      (Complex.ofRealCLM (2 * (((w - 0) / (Complex.exp (θ * I) - 0)) ^ (n + 1)).re)) =
        (w * Complex.exp (-(θ * I))) ^ (n + 1) + (conj w * Complex.exp (θ * I)) ^ (n + 1) := by
    intro n
    simp only [sub_zero, hq, Complex.ofRealCLM_apply]
    have hre := Complex.add_conj ((w * Complex.exp (-(θ * I))) ^ (n + 1))
    rw [map_pow, hq_conj] at hre
    exact hre.symm
  have hq_norm : ‖w * Complex.exp (-(θ * I))‖ < 1 := by
    rw [norm_mul, show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hw1
  have hqc_norm : ‖conj w * Complex.exp (θ * I)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hw1
  have hs1 : Summable (fun n : ℕ ↦ (w * Complex.exp (-(θ * I))) ^ n) :=
    summable_geometric_of_norm_lt_one hq_norm
  have hs1' : Summable (fun n : ℕ ↦ (w * Complex.exp (-(θ * I))) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs1
  have hs2' : Summable (fun n : ℕ ↦ (conj w * Complex.exp (θ * I)) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hqc_norm)
  have hsum_eq : (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) - 1 =
      (∑' n : ℕ, (w * Complex.exp (-(θ * I))) ^ (n + 1)) +
        (∑' n : ℕ, (conj w * Complex.exp (θ * I)) ^ (n + 1)) := by
    have h1 := hsum.tsum_eq
    simp_rw [hterm] at h1
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_sub, Complex.ofReal_one] at h1
    rw [← h1]
    exact hs1'.tsum_add hs2'
  have hshift : (∑' n : ℕ, (w * Complex.exp (-(θ * I))) ^ n) =
      1 + ∑' n : ℕ, (w * Complex.exp (-(θ * I))) ^ (n + 1) := by
    simpa [pow_zero] using hs1.tsum_eq_zero_add
  linear_combination hsum_eq - hshift

/-- Integrability of a pointwise `tsum` dominated by a uniform geometric majorant on
`Ioc 0 (2 * π)`. -/
private lemma integrable_tsum_of_geom_bound {G : ℕ → ℝ → ℂ} {r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Ioc (0 : ℝ) (2 * π))))
    (hG_bd : ∀ (n : ℕ) (θ : ℝ), ‖G n θ‖ ≤ r ^ n * C) :
    Integrable (fun θ : ℝ ↦ ∑' n : ℕ, G n θ) (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hsM : Summable (fun n : ℕ ↦ r ^ n * C) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right C
  have hs_pt : ∀ θ : ℝ, Summable (fun n : ℕ ↦ ‖G n θ‖) := fun θ ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hG_bd n θ) hsM
  have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ ∑' n : ℕ, G n θ) μ :=
    aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun N θ ↦ ∑ n ∈ Finset.range N, G n θ)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ (hG_int n).1)
      (ae_of_all _ fun θ ↦ (hs_pt θ).of_norm.hasSum.tendsto_sum_nat)
  refine Integrable.of_bound hmeas ((1 - r)⁻¹ * C) (ae_of_all _ fun θ ↦ ?_)
  calc ‖∑' n : ℕ, G n θ‖
      ≤ ∑' n : ℕ, ‖G n θ‖ := norm_tsum_le_tsum_norm (hs_pt θ)
    _ ≤ ∑' n : ℕ, r ^ n * C := (hs_pt θ).tsum_le_tsum (fun n ↦ hG_bd n θ) hsM
    _ = (1 - r)⁻¹ * C := by rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]

/-- **Poisson–Cauchy kernel identity**: for `w, z ∈ ball (0 : ℂ) 1`,
`(2π)⁻¹ ∫_0^{2π} P_w(e^{iθ}) (e^{iθ} - z)⁻¹ dθ = conj w / (1 - z * conj w)`. -/
private theorem integral_poissonKernel_mul_inv_exp_sub
    {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    (2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
      (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * (Complex.exp (θ * I) - z)⁻¹ =
      conj w / (1 - z * conj w) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hμ_univ : μ.real univ = 2 * π := by
    simp [μ, Measure.real, Real.volume_Ioc, Real.pi_nonneg]
  have hden_ge : ∀ θ : ℝ, 1 - ‖z‖ ≤ ‖Complex.exp (θ * I) - z‖ := fun θ ↦ by
    have := norm_sub_norm_le (Complex.exp (θ * I)) z
    rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
  have hden_ne : ∀ θ : ℝ, Complex.exp (θ * I) - z ≠ 0 := fun θ h0 ↦ by
    have := hden_ge θ; rw [h0, norm_zero] at this; linarith
  have hinv_le : ∀ θ : ℝ, ‖(Complex.exp (θ * I) - z)⁻¹‖ ≤ (1 - ‖z‖)⁻¹ := fun θ ↦ by
    rw [norm_inv]; exact inv_anti₀ (by linarith) (hden_ge θ)
  let G₁ : ℕ → ℝ → ℂ := fun n θ ↦ (w * Complex.exp (-(θ * I))) ^ n * (Complex.exp (θ * I) - z)⁻¹
  let G₂ : ℕ → ℝ → ℂ := fun n θ ↦
    (conj w * Complex.exp (θ * I)) ^ (n + 1) * (Complex.exp (θ * I) - z)⁻¹
  have hG₁_bd : ∀ (n : ℕ) (θ : ℝ), ‖G₁ n θ‖ ≤ ‖w‖ ^ n * (1 - ‖z‖)⁻¹ := fun n θ ↦ by
    have hexp1 : ‖Complex.exp (-(θ * I))‖ = 1 := by
      rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    dsimp only [G₁]
    rw [norm_mul, norm_pow, norm_mul, hexp1, mul_one]
    exact mul_le_mul_of_nonneg_left (hinv_le θ) (by positivity)
  have hG₂_bd : ∀ (n : ℕ) (θ : ℝ), ‖G₂ n θ‖ ≤ ‖w‖ ^ n * (1 - ‖z‖)⁻¹ := fun n θ ↦ by
    dsimp only [G₂]
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hpow : ‖w‖ ^ (n + 1) ≤ ‖w‖ ^ n := by
      rw [pow_succ]; nlinarith [pow_nonneg (norm_nonneg w) n]
    exact mul_le_mul hpow (hinv_le θ) (norm_nonneg _) (by positivity)
  have hG₁_int : ∀ n : ℕ, Integrable (G₁ n) μ := fun n ↦
    ((by fun_prop : Continuous fun θ : ℝ ↦ (w * Complex.exp (-(θ * I))) ^ n).mul
      ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (θ * I) - z).inv₀
        hden_ne)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hG₂_int : ∀ n : ℕ, Integrable (G₂ n) μ := fun n ↦
    ((by fun_prop : Continuous fun θ : ℝ ↦ (conj w * Complex.exp (θ * I)) ^ (n + 1)).mul
      ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (θ * I) - z).inv₀
        hden_ne)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hG₁_sum : Summable (fun n : ℕ ↦ ∫ θ, ‖G₁ n θ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left ((1 - ‖z‖)⁻¹ * (2 * π)))
    have hle : ∫ θ, ‖G₁ n θ‖ ∂μ ≤ (‖w‖ ^ n * (1 - ‖z‖)⁻¹) * μ.real univ := by
      rw [← Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hG₁_bd n θ
    rw [hμ_univ] at hle; linarith
  have hG₂_sum : Summable (fun n : ℕ ↦ ∫ θ, ‖G₂ n θ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left ((1 - ‖z‖)⁻¹ * (2 * π)))
    have hle : ∫ θ, ‖G₂ n θ‖ ∂μ ≤ (‖w‖ ^ n * (1 - ‖z‖)⁻¹) * μ.real univ := by
      rw [← Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hG₂_bd n θ
    rw [hμ_univ] at hle; linarith
  have hswap1 := (hasSum_integral_of_summable_integral_norm hG₁_int hG₁_sum).tsum_eq
  have hswap2 := (hasSum_integral_of_summable_integral_norm hG₂_int hG₂_sum).tsum_eq
  have hpt : ∀ θ : ℝ,
      (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * (Complex.exp (θ * I) - z)⁻¹ =
        (∑' n : ℕ, G₁ n θ) + (∑' n : ℕ, G₂ n θ) := fun θ ↦ by
    rw [poissonKernel_eq_tsum_add_tsum hw θ, add_mul, ← tsum_mul_right, ← tsum_mul_right]
  have hint_s1 := integrable_tsum_of_geom_bound (norm_nonneg w) hw1 hG₁_int hG₁_bd
  have hint_s2 := integrable_tsum_of_geom_bound (norm_nonneg w) hw1 hG₂_int hG₂_bd
  have hzero1 : ∑' n : ℕ, ∫ θ, G₁ n θ ∂μ = 0 := by
    have h0 : ∀ n : ℕ, ∫ θ, G₁ n θ ∂μ = 0 := fun n ↦ by
      rw [← intervalIntegral.integral_of_le (by positivity)]
      have heq : G₁ n = fun θ : ℝ ↦
          w ^ n * ((Complex.exp (θ * I) - z)⁻¹ *
            Complex.exp (((-(n : ℤ) : ℤ) : ℂ) * (θ * I))) := by
        ext θ; dsimp only [G₁]
        rw [mul_pow, ← Complex.exp_nat_mul]
        have : (n : ℂ) * -(θ * I) = ((-(n : ℤ) : ℤ) : ℂ) * (θ * I) := by push_cast; ring
        rw [this]; ring
      rw [heq, intervalIntegral.integral_const_mul]
      have hmode := integral_inv_exp_sub_mul_exp_int hz1 (-(n : ℤ))
      have hnot : ¬((0 : ℤ) < -(n : ℤ)) := by omega
      simp only [hnot, ↓reduceIte] at hmode
      rw [hmode, mul_zero]
    simp [h0]
  have hsum2 : ∑' n : ℕ, ∫ θ, G₂ n θ ∂μ = ((2 * π : ℝ) : ℂ) * (conj w / (1 - z * conj w)) := by
    have hterm : ∀ n : ℕ, ∫ θ, G₂ n θ ∂μ =
        (((2 * π : ℝ) : ℂ) * conj w) * (z * conj w) ^ n := fun n ↦ by
      rw [← intervalIntegral.integral_of_le (by positivity)]
      have heq : G₂ n = fun θ : ℝ ↦
          conj w ^ (n + 1) *
            ((Complex.exp (θ * I) - z)⁻¹ * Complex.exp ((((n + 1 : ℕ) : ℤ) : ℂ) * (θ * I))) := by
        ext θ; dsimp only [G₂]
        rw [mul_pow, ← Complex.exp_nat_mul]
        have : ((n + 1 : ℕ) : ℂ) * (θ * I) = ((((n + 1 : ℕ) : ℤ) : ℂ) * (θ * I)) := by
          push_cast; ring
        rw [this]; ring
      rw [heq, intervalIntegral.integral_const_mul]
      have hmode := integral_inv_exp_sub_mul_exp_int hz1 ((n + 1 : ℕ) : ℤ)
      have hpos : (0 : ℤ) < (n + 1 : ℕ) := by omega
      have htoNat : (((n + 1 : ℕ) : ℤ) - 1).toNat = n := by omega
      simp only [hpos, ↓reduceIte, htoNat] at hmode
      rw [hmode, mul_pow, pow_succ]; ring
    simp_rw [hterm]
    rw [tsum_mul_left]
    have hzw_norm : ‖z * conj w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg z, norm_nonneg w]
    rw [tsum_geometric_of_norm_lt_one hzw_norm, div_eq_mul_inv]; ring
  rw [intervalIntegral.integral_of_le (by positivity)]
  change (2 * π : ℝ)⁻¹ •
    ∫ θ, (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * (Complex.exp (θ * I) - z)⁻¹ ∂μ = _
  simp_rw [hpt]
  rw [integral_add hint_s1 hint_s2, ← hswap1, ← hswap2, hzero1, zero_add, hsum2,
    Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]

/-! ### Section 3: Cauchy-transform Fubini identity and $H^1$ Carleson pairing bound -/

/-- A compact subset of `ball (0 : ℂ) 1` lies inside `closedBall (0 : ℂ) r₀` for some `r₀ ∈ [0, 1)`.
-/
private lemma exists_closedBall_subset_of_tsupport_ball {G : ℂ → ℂ}
    (hG_supp : HasCompactSupport G) (hG_ball : tsupport G ⊆ ball (0 : ℂ) 1) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧ tsupport G ⊆ closedBall (0 : ℂ) r₀ := by
  by_cases hne : (tsupport G).Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hG_supp.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖z₀‖, norm_nonneg z₀, mem_ball_zero_iff.mp (hG_ball hz₀), fun z hz ↦ ?_⟩
    exact mem_closedBall_zero_iff.mpr (hmax hz)
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, zero_lt_one, by simp [hne]⟩

/-- Fubini pairing identity for the Cauchy transform `b₀ = cauchyTransform G`: for every polynomial
`P = X * Q` (`P.eval 0 = 0`),
`∫_0^{2π} b₀(e^{iθ}) P(e^{iθ}) dθ = 2 ∫_{B(0, 1)} G(z) Q(z) dA(z)`. -/
private theorem integral_cauchyTransform_mul_poly
    {G : ℂ → ℂ} (hG_cont : Continuous G) (hG_supp : HasCompactSupport G)
    (hG_ball : tsupport G ⊆ ball (0 : ℂ) 1) (Q : Polynomial ℂ) :
    ∫ θ in (0 : ℝ)..(2 * π),
      TauCeti.cauchyTransform G (Complex.exp (θ * I)) *
        (Complex.exp (θ * I) * Q.eval (Complex.exp (θ * I))) =
      2 * ∫ z in ball (0 : ℂ) 1, G z * Q.eval z := by
  obtain ⟨r₀, hr₀_nn, hr₀_lt, hr₀_sub⟩ :=
    exists_closedBall_subset_of_tsupport_ball hG_supp hG_ball
  have hsupp_sub : Function.support G ⊆ closedBall (0 : ℂ) r₀ := (subset_tsupport G).trans hr₀_sub
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let μz : Measure ℂ := volume.restrict (closedBall (0 : ℂ) r₀)
  let F : ℝ → ℂ → ℂ := fun θ z ↦
    (Complex.exp (θ * I) - z)⁻¹ * G z * (Complex.exp (θ * I) * Q.eval (Complex.exp (θ * I)))
  have hF_int : Integrable (Function.uncurry F) (μθ.prod μz) := by
    have hcont : ContinuousOn (Function.uncurry F)
        (Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r₀) := by
      have hne : ∀ p ∈ Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r₀,
          Complex.exp (p.1 * I) - p.2 ≠ 0 := fun p hp h0 ↦ by
        have h1 : ‖Complex.exp (p.1 * I)‖ = ‖p.2‖ := by rw [sub_eq_zero.mp h0]
        rw [Complex.norm_exp_ofReal_mul_I] at h1
        linarith [mem_closedBall_zero_iff.mp hp.2]
      have hinv : ContinuousOn (fun p : ℝ × ℂ ↦ (Complex.exp (p.1 * I) - p.2)⁻¹)
          (Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r₀) :=
        ((by fun_prop : Continuous fun p : ℝ × ℂ ↦ Complex.exp (p.1 * I) - p.2).continuousOn).inv₀
          hne
      have hP_p : ContinuousOn
          (fun p : ℝ × ℂ ↦ Complex.exp (p.1 * I) * Q.eval (Complex.exp (p.1 * I)))
          (Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r₀) :=
        ((by fun_prop : Continuous fun p : ℝ × ℂ ↦ Complex.exp (p.1 * I)).mul
          (Q.continuous_aeval.comp (by fun_prop))).continuousOn
      exact (hinv.mul (hG_cont.comp continuous_snd).continuousOn).mul hP_p
    have hint_prod : IntegrableOn (Function.uncurry F)
        (Ioc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r₀) volume :=
      (hcont.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) r₀))).mono_set
        (prod_mono Ioc_subset_Icc_self Subset.rfl)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
  have hlhs_eq : ∫ θ in (0 : ℝ)..(2 * π),
        TauCeti.cauchyTransform G (Complex.exp (θ * I)) *
          (Complex.exp (θ * I) * Q.eval (Complex.exp (θ * I))) =
      (π : ℂ)⁻¹ * ∫ θ, ∫ z, F θ z ∂μz ∂μθ := by
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    have hb := TauCeti.cauchyTransform_eq_integral_closedBall (r := ⟨r₀, hr₀_nn⟩) hsupp_sub
      (Complex.exp (θ * I))
    simp only [smul_eq_mul] at hb
    rw [hb, mul_assoc, ← integral_mul_const]; rfl
  rw [hlhs_eq, integral_integral_swap hF_int]
  have hinner : ∀ z ∈ closedBall (0 : ℂ) r₀,
      ∫ θ, F θ z ∂μθ = ((2 * π : ℝ) : ℂ) * (G z * Q.eval z) := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.mp hz).trans_lt hr₀_lt
    rw [← intervalIntegral.integral_of_le (by positivity)]
    have hre : (fun θ : ℝ ↦ F θ z) = fun θ : ℝ ↦
        G z * ((Complex.exp (θ * I) - z)⁻¹ * Complex.exp (θ * I) *
          Q.eval (Complex.exp (θ * I))) := by ext θ; dsimp only [F]; ring
    rw [hre, intervalIntegral.integral_const_mul, integral_inv_exp_sub_mul_poly hz1 Q]; ring
  have hswap_eq : ∫ z, ∫ θ, F θ z ∂μθ ∂μz =
      ((2 * π : ℝ) : ℂ) * ∫ z in closedBall (0 : ℂ) r₀, G z * Q.eval z := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_closedBall hinner
  have hball_eq : ∫ z in closedBall (0 : ℂ) r₀, G z * Q.eval z =
      ∫ z in ball (0 : ℂ) 1, G z * Q.eval z := by
    have h1 : ∫ z in closedBall (0 : ℂ) r₀, G z * Q.eval z = ∫ z, G z * Q.eval z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [Function.notMem_support.mp fun h ↦ hz (hsupp_sub h)]
    have h2 : ∫ z in ball (0 : ℂ) 1, G z * Q.eval z = ∫ z, G z * Q.eval z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [Function.notMem_support.mp fun h ↦ hz ((subset_tsupport G).trans hG_ball h)]
    rw [h1, h2]
  rw [hswap_eq, hball_eq, ← mul_assoc]
  have hpi : (π : ℂ)⁻¹ * ((2 * π : ℝ) : ℂ) = 2 := by push_cast; field_simp [Real.pi_ne_zero]
  rw [hpi]

/-- **$H^1$ Carleson pairing bound** for `b₀ = cauchyTransform G`: for every polynomial `P` with
`P.eval 0 = 0`, `‖∫_0^{2π} b₀(e^{iθ}) P(e^{iθ}) dθ‖ ≤ (8 * 10 ^ 7 * Λ) * ∫_0^{2π} ‖P(e^{iθ})‖ dθ`.
-/
private theorem cauchyTransform_h1_pairing_le
    {G : ℂ → ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hG_cd : ContDiff ℝ 1 G) (hG_supp : HasCompactSupport G)
    (hG_ball : tsupport G ⊆ ball (0 : ℂ) 1)
    (hG_carl : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ r : ℝ, 0 < r →
      ∫ z in ball (0 : ℂ) 1 ∩ ball ζ r, ‖G z‖ ≤ Λ * r)
    (P : Polynomial ℂ) (hP0 : P.eval 0 = 0) :
    ‖∫ θ in (0 : ℝ)..(2 * π),
        TauCeti.cauchyTransform G (Complex.exp (θ * I)) * P.eval (Complex.exp (θ * I))‖ ≤
      (8 * (10 : ℝ) ^ 7 * Λ) * ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (Complex.exp (θ * I))‖ := by
  have hb₀_cont : ContinuousOn (TauCeti.cauchyTransform G) (closedBall 0 1) :=
    (hG_supp.contDiff_cauchyTransform hG_cd).continuous.continuousOn
  refine CoronaWolff.wolff_pairing_bound_of_poly hb₀_cont (fun P₀ hP₀0 hP₀_roots ↦ ?_) P hP0
  by_cases hP₀_zero : P₀ = 0
  · simp [hP₀_zero]
  · have hdvd : Polynomial.X ∣ P₀ :=
      Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero, hP₀0])
    obtain ⟨Q, hP₀_eq⟩ := hdvd
    have hQ_ne : Q ≠ 0 := by intro hQ0; apply hP₀_zero; rw [hP₀_eq, hQ0, mul_zero]
    have hQ_roots : ∀ w ∈ Q.roots, ‖w‖ ≠ 1 := fun w hw ↦ by
      have hw_root : Q.eval w = 0 := (Polynomial.mem_roots hQ_ne).mp hw
      have hP_root : P₀.eval w = 0 := by rw [hP₀_eq, Polynomial.eval_mul, hw_root, mul_zero]
      exact hP₀_roots w ((Polynomial.mem_roots hP₀_zero).mpr hP_root)
    obtain ⟨R, hR, F₁, F₂, hF₁, hF₂, hQ_fac, hF₁_sq, hF₂_sq⟩ :=
      CoronaWolff.exists_poly_factor_on_ball Q hQ_roots
    have hP₀_eval : ∀ w : ℂ, P₀.eval w = w * Q.eval w := fun w ↦ by
      rw [hP₀_eq, Polynomial.eval_mul, Polynomial.eval_X]
    have hP_norm : ∀ θ : ℝ, ‖P₀.eval (Complex.exp (θ * I))‖ = ‖Q.eval (Complex.exp (θ * I))‖ :=
      fun θ ↦ by rw [hP₀_eval, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    set I_P : ℝ := ∫ θ in (0 : ℝ)..(2 * π), ‖P₀.eval (Complex.exp (θ * I))‖
    have hI_P_nn : 0 ≤ I_P :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ norm_nonneg _
    have hF₁_int : ∫ θ in (0 : ℝ)..(2 * π), ‖F₁ (Complex.exp (θ * I))‖ ^ 2 = I_P :=
      intervalIntegral.integral_congr fun θ _ ↦ by rw [hF₁_sq θ, hP_norm θ]
    have hF₂_int : ∫ θ in (0 : ℝ)..(2 * π), ‖F₂ (Complex.exp (θ * I))‖ ^ 2 = I_P :=
      intervalIntegral.integral_congr fun θ _ ↦ by rw [hF₂_sq θ, hP_norm θ]
    have hemb1 := carleson_h2_embedding hΛ hR hG_cd.continuous hG_supp hG_carl hF₁
    have hemb2 := carleson_h2_embedding hΛ hR hG_cd.continuous hG_supp hG_carl hF₂
    rw [hF₁_int] at hemb1; rw [hF₂_int] at hemb2
    have hGQ_int : IntegrableOn (fun z : ℂ ↦ ‖G z * Q.eval z‖) (ball (0 : ℂ) 1) volume :=
      ((hG_cd.continuous.mul Q.continuous_aeval).integrable_of_hasCompactSupport
        hG_supp.mul_right).norm.integrableOn
    have hfub : ∫ θ in (0 : ℝ)..(2 * π),
        TauCeti.cauchyTransform G (Complex.exp (θ * I)) * P₀.eval (Complex.exp (θ * I)) =
        2 * ∫ z in ball (0 : ℂ) 1, G z * Q.eval z := by
      simpa only [hP₀_eval] using
        integral_cauchyTransform_mul_poly hG_cd.continuous hG_supp hG_ball Q
    have hnorm_le : ‖∫ θ in (0 : ℝ)..(2 * π),
        TauCeti.cauchyTransform G (Complex.exp (θ * I)) * P₀.eval (Complex.exp (θ * I))‖ ≤
        ∫ z in ball (0 : ℂ) 1, 2 * ‖G z * Q.eval z‖ := by
      rw [hfub, norm_mul, norm_ofNat, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
    have hm1 : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal (‖F₁ z‖ ^ 2 * ‖G z‖))
        (volume.restrict (ball 0 1)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((((hF₁.continuousOn.mono (ball_subset_ball hR.le)).norm.aemeasurable
          measurableSet_ball).pow_const 2).mul hG_cd.continuous.measurable.norm.aemeasurable)
    have hC4_nn : 0 ≤ 4 * (10 : ℝ) ^ 7 * Λ := by positivity
    have henn : ENNReal.ofReal ‖∫ θ in (0 : ℝ)..(2 * π),
          TauCeti.cauchyTransform G (Complex.exp (θ * I)) * P₀.eval (Complex.exp (θ * I))‖ ≤
        ENNReal.ofReal ((8 * (10 : ℝ) ^ 7 * Λ) * I_P) := by
      calc ENNReal.ofReal ‖∫ θ in (0 : ℝ)..(2 * π),
              TauCeti.cauchyTransform G (Complex.exp (θ * I)) * P₀.eval (Complex.exp (θ * I))‖
          ≤ ENNReal.ofReal (∫ z in ball (0 : ℂ) 1, 2 * ‖G z * Q.eval z‖) :=
            ENNReal.ofReal_le_ofReal hnorm_le
        _ = ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (2 * ‖G z * Q.eval z‖) :=
            ofReal_integral_eq_lintegral_ofReal (hGQ_int.const_mul 2)
              (ae_of_all _ fun _ ↦ by positivity)
        _ ≤ ∫⁻ z in ball (0 : ℂ) 1,
              (ENNReal.ofReal (‖F₁ z‖ ^ 2 * ‖G z‖) + ENNReal.ofReal (‖F₂ z‖ ^ 2 * ‖G z‖)) := by
            refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun z hz ↦ ?_)
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hQz := hQ_fac z (ball_subset_ball hR.le hz)
            rw [norm_mul, hQz, norm_mul]
            nlinarith [sq_nonneg (‖F₁ z‖ - ‖F₂ z‖), norm_nonneg (G z)]
        _ = (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖F₁ z‖ ^ 2 * ‖G z‖)) +
              (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖F₂ z‖ ^ 2 * ‖G z‖)) :=
            lintegral_add_left' hm1 _
        _ ≤ ENNReal.ofReal (4 * (10 : ℝ) ^ 7 * Λ) * ENNReal.ofReal I_P +
              ENNReal.ofReal (4 * (10 : ℝ) ^ 7 * Λ) * ENNReal.ofReal I_P :=
            add_le_add hemb1 hemb2
        _ = ENNReal.ofReal ((8 * (10 : ℝ) ^ 7 * Λ) * I_P) := by
            rw [← ENNReal.ofReal_mul hC4_nn,
              ← ENNReal.ofReal_add (mul_nonneg hC4_nn hI_P_nn) (mul_nonneg hC4_nn hI_P_nn)]
            congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn

/-! ### Section 4: Möbius Cauchy–Green formula, near/far estimates, and main theorem -/

/-- Fubini Möbius Cauchy–Green representation for `b₀ - P[b₀]` together with integrability of the
Möbius Cauchy–Green integrand on `ball (0 : ℂ) 1`. -/
private theorem cauchyTransform_sub_poisson_eq
    {G : ℂ → ℂ} (hG_cont : Continuous G) (hG_supp : HasCompactSupport G)
    (hG_ball : tsupport G ⊆ ball (0 : ℂ) 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    IntegrableOn
        (fun z : ℂ ↦ G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w))))
        (ball (0 : ℂ) 1) volume ∧
      TauCeti.cauchyTransform G w -
          (2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
            (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) *
              TauCeti.cauchyTransform G (Complex.exp (θ * I)) =
        (π : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1,
          G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w))) := by
  obtain ⟨r₀, hr₀_nn, hr₀_lt, hr₀_sub⟩ :=
    exists_closedBall_subset_of_tsupport_ball hG_supp hG_ball
  have hsupp_sub : Function.support G ⊆ closedBall (0 : ℂ) r₀ := (subset_tsupport G).trans hr₀_sub
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let μz : Measure ℂ := volume.restrict (closedBall (0 : ℂ) r₀)
  let F : ℝ → ℂ → ℂ := fun θ z ↦
    (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * ((Complex.exp (θ * I) - z)⁻¹ * G z)
  have hK_cont := continuous_poissonKernel_exp hw
  have hF_int : Integrable (Function.uncurry F) (μθ.prod μz) := by
    have hcont : ContinuousOn (Function.uncurry F)
        (Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r₀) := by
      have hne : ∀ p ∈ Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r₀,
          Complex.exp (p.1 * I) - p.2 ≠ 0 := fun p hp h0 ↦ by
        have h1 : ‖Complex.exp (p.1 * I)‖ = ‖p.2‖ := by rw [sub_eq_zero.mp h0]
        rw [Complex.norm_exp_ofReal_mul_I] at h1
        linarith [mem_closedBall_zero_iff.mp hp.2]
      have hK_p : ContinuousOn (fun p : ℝ × ℂ ↦ (poissonKernel 0 w (Complex.exp (p.1 * I)) : ℂ))
          (Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r₀) :=
        ((Complex.continuous_ofReal.comp hK_cont).comp continuous_fst).continuousOn
      have hinv_p : ContinuousOn (fun p : ℝ × ℂ ↦ (Complex.exp (p.1 * I) - p.2)⁻¹)
          (Icc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r₀) :=
        ((by fun_prop : Continuous fun p : ℝ × ℂ ↦ Complex.exp (p.1 * I) - p.2).continuousOn).inv₀
          hne
      exact hK_p.mul (hinv_p.mul (hG_cont.comp continuous_snd).continuousOn)
    have hint_prod : IntegrableOn (Function.uncurry F)
        (Ioc (0 : ℝ) (2 * π) ×ˢ closedBall (0 : ℂ) r₀) volume :=
      (hcont.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) r₀))).mono_set
        (prod_mono Ioc_subset_Icc_self Subset.rfl)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
  have hP_eq : (2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
        (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) *
          TauCeti.cauchyTransform G (Complex.exp (θ * I)) =
      (π : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1, G z * (conj w / (1 - z * conj w)) := by
    have hstep1 : (2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) *
            TauCeti.cauchyTransform G (Complex.exp (θ * I)) =
        (π : ℂ)⁻¹ * ((2 * π : ℝ)⁻¹ • ∫ θ, ∫ z, F θ z ∂μz ∂μθ) := by
      rw [intervalIntegral.integral_of_le (by positivity), mul_smul_comm, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      have hb := TauCeti.cauchyTransform_eq_integral_closedBall (r := ⟨r₀, hr₀_nn⟩) hsupp_sub
        (Complex.exp (θ * I))
      simp only [smul_eq_mul] at hb
      rw [hb, ← mul_assoc, mul_comm _ (π : ℂ)⁻¹, mul_assoc, ← integral_const_mul]; rfl
    rw [hstep1, integral_integral_swap hF_int, ← integral_smul]
    congr 1
    have hinner : ∀ z ∈ closedBall (0 : ℂ) r₀,
        (2 * π : ℝ)⁻¹ • ∫ θ, F θ z ∂μθ = G z * (conj w / (1 - z * conj w)) := fun z hz ↦ by
      have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr₀_lt hz
      rw [← intervalIntegral.integral_of_le (by positivity)]
      have hre : (fun θ : ℝ ↦ F θ z) = fun θ : ℝ ↦
          G z * ((poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * (Complex.exp (θ * I) - z)⁻¹) := by
        ext θ; dsimp only [F]; ring
      rw [hre, intervalIntegral.integral_const_mul, ← mul_smul_comm,
        integral_poissonKernel_mul_inv_exp_sub hw hz_ball]
    rw [setIntegral_congr_fun measurableSet_closedBall hinner]
    have h1 : ∫ z in closedBall (0 : ℂ) r₀, G z * (conj w / (1 - z * conj w)) =
        ∫ z, G z * (conj w / (1 - z * conj w)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [Function.notMem_support.mp fun h ↦ hz (hsupp_sub h)]
    have h2 : ∫ z in ball (0 : ℂ) 1, G z * (conj w / (1 - z * conj w)) =
        ∫ z, G z * (conj w / (1 - z * conj w)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [Function.notMem_support.mp fun h ↦ hz ((subset_tsupport G).trans hG_ball h)]
    rw [h1, h2]
  have hb₀_ball : TauCeti.cauchyTransform G w =
      (π : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1, G z * (w - z)⁻¹ := by
    rw [TauCeti.cauchyTransform_apply, smul_eq_mul]
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) 1) (fun z hz ↦ by
      have hG0 : G z = 0 := Function.notMem_support.mp fun h ↦
        hz ((subset_tsupport G).trans hG_ball h)
      simp [hG0])]
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ by rw [smul_eq_mul, mul_comm]
  have hint1 : IntegrableOn (fun z : ℂ ↦ G z * (w - z)⁻¹) (ball (0 : ℂ) 1) volume := by
    have h1 := (Complex.locallyIntegrable_sub_inv w).integrable_smul_right_of_hasCompactSupport
      hG_cont hG_supp
    exact (h1.congr (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])).integrableOn
  have hint2 : IntegrableOn (fun z : ℂ ↦ G z * (conj w / (1 - z * conj w)))
      (ball (0 : ℂ) 1) volume := by
    have hne : ∀ z ∈ closedBall (0 : ℂ) r₀, 1 - z * conj w ≠ 0 := fun z hz h0 ↦ by
      have h1 : ‖z * conj w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z, norm_nonneg w]
    have hcont : ContinuousOn (fun z : ℂ ↦ G z * (conj w / (1 - z * conj w)))
        (closedBall (0 : ℂ) r₀) :=
      hG_cont.continuousOn.mul (continuousOn_const.div
        (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) hne)
    refine (hcont.integrableOn_compact (isCompact_closedBall 0 r₀)).of_forall_sdiff_eq_zero
      measurableSet_ball fun z hz ↦ ?_
    have hG0 : G z = 0 := Function.notMem_support.mp fun h ↦ hz.2 (hsupp_sub h)
    simp [hG0]
  have hae_eq : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)),
      G z * (w - z)⁻¹ - G z * (conj w / (1 - z * conj w)) =
        G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w))) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton w)),
      ae_restrict_mem measurableSet_ball] with z hzw hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1 : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hzw))
    have h2 : 1 - z * conj w ≠ 0 := fun h0 ↦ by
      have : ‖z * conj w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, Complex.norm_conj] at this
      nlinarith [norm_nonneg z, norm_nonneg w]
    have hwsq : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    push_cast
    rw [show (‖w‖ : ℂ) ^ 2 = w * conj w by exact_mod_cast hwsq]
    field_simp [h1, h2]; ring
  refine ⟨(hint1.sub hint2).congr_fun_ae hae_eq, ?_⟩
  rw [hb₀_ball, hP_eq, ← mul_sub, ← integral_sub hint1 hint2]
  congr 1
  exact integral_congr_ae hae_eq

/-- Near-disc estimate on `ball 0 1 ∩ ball w ((1 - ‖w‖) / 2)`: the Möbius Cauchy–Green integral over
the near disc is bounded by `4 * π * B`. -/
private theorem near_integral_bound
    {G : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hG_loc : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖) * ‖G z‖ ≤ B)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hint : IntegrableOn (fun z : ℂ ↦
      ‖G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w)))‖)
      (ball (0 : ℂ) 1 ∩ ball w ((1 - ‖w‖) / 2)) volume) :
    ∫ z in ball (0 : ℂ) 1 ∩ ball w ((1 - ‖w‖) / 2),
        ‖G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w)))‖ ≤
      4 * π * B := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1mw_pos : 0 < 1 - ‖w‖ := by linarith
  set h₀ : ℝ := (1 - ‖w‖) / 2
  have hh₀_pos : 0 < h₀ := by dsimp only [h₀]; linarith
  have hinv_int : IntegrableOn (fun z : ℂ ↦ (4 * B / (1 - ‖w‖)) * ‖z - w‖⁻¹)
      (closedBall w h₀) volume := by
    have h1 := ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
      (isCompact_closedBall w h₀)).norm
    refine IntegrableOn.congr_fun (h1.const_mul (4 * B / (1 - ‖w‖)))
      (fun z _ ↦ ?_) measurableSet_closedBall
    rw [norm_inv, norm_sub_rev]
  have hsub : ball (0 : ℂ) 1 ∩ ball w h₀ ⊆ closedBall w h₀ :=
    inter_subset_right.trans ball_subset_closedBall
  have hpt : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball w h₀,
      ‖G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w)))‖ ≤
        (4 * B / (1 - ‖w‖)) * ‖z - w‖⁻¹ := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
    have hzw : ‖z - w‖ < h₀ := by simpa [mem_ball, dist_eq_norm] using hz.2
    have h1mz_ge : h₀ ≤ 1 - ‖z‖ := by
      have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa [add_sub_cancel] using norm_add_le w (z - w)
      dsimp only [h₀] at hzw ⊢; linarith
    have hG_le : ‖G z‖ ≤ 2 * B / (1 - ‖w‖) := by
      have h1 : ‖G z‖ ≤ B / (1 - ‖z‖) := (le_div_iff₀' (by linarith)).mpr (hG_loc z hz.1)
      have h2 : B / (1 - ‖z‖) ≤ B / h₀ := div_le_div_of_nonneg_left hB hh₀_pos h1mz_ge
      have h3 : B / h₀ = 2 * B / (1 - ‖w‖) := by
        dsimp only [h₀]; field_simp [h1mw_pos.ne']
      linarith
    have hden_ge : 1 - ‖w‖ ≤ ‖1 - z * conj w‖ := by
      have h1 : 1 - ‖z * conj w‖ ≤ ‖1 - z * conj w‖ := by
        simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (z * conj w)
      have h2 : ‖z * conj w‖ ≤ ‖w‖ := by
        rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg z, norm_nonneg w]
      linarith
    have hnum_le : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by nlinarith [norm_nonneg w]
    have hnum_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hnum_nn, norm_mul,
      norm_sub_rev w z]
    by_cases hzw0 : ‖z - w‖ = 0
    · simp [hzw0]
    · have hzw_pos : 0 < ‖z - w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzw0)
      calc ‖G z‖ * ((1 - ‖w‖ ^ 2) / (‖z - w‖ * ‖1 - z * conj w‖))
          ≤ (2 * B / (1 - ‖w‖)) * ((2 * (1 - ‖w‖)) / (‖z - w‖ * (1 - ‖w‖))) := by
            refine mul_le_mul hG_le ?_ (by positivity) (by positivity)
            exact div_le_div₀ (by positivity) hnum_le (by positivity)
              (mul_le_mul_of_nonneg_left hden_ge hzw_pos.le)
        _ = (4 * B / (1 - ‖w‖)) * ‖z - w‖⁻¹ := by
            field_simp [h1mw_pos.ne', hzw_pos.ne']; ring
  calc ∫ z in ball (0 : ℂ) 1 ∩ ball w h₀,
          ‖G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w)))‖
      ≤ ∫ z in ball (0 : ℂ) 1 ∩ ball w h₀, (4 * B / (1 - ‖w‖)) * ‖z - w‖⁻¹ :=
        setIntegral_mono_on hint (hinv_int.mono_set hsub)
          (measurableSet_ball.inter measurableSet_ball) hpt
    _ ≤ ∫ z in closedBall w h₀, (4 * B / (1 - ‖w‖)) * ‖z - w‖⁻¹ :=
        setIntegral_mono_set hinv_int (ae_of_all _ fun _ ↦ by positivity) hsub.eventuallySubset
    _ = (4 * B / (1 - ‖w‖)) * ∫ z in closedBall w h₀, ‖z - w‖⁻¹ := integral_const_mul _ _
    _ = (4 * B / (1 - ‖w‖)) * (2 * π * h₀) := by
        rw [TauCeti.integral_norm_sub_inv_closedBall hh₀_pos.le w]
    _ = 4 * π * B := by dsimp only [h₀]; field_simp [h1mw_pos.ne']

/-- Dyadic far-annulus estimate on `ball 0 1 \ ball w ((1 - ‖w‖) / 2)`: the Möbius Cauchy–Green
integral over the far region is bounded by `32 * Λ`. -/
private theorem far_integral_bound
    {G : ℂ → ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hG_cont : Continuous G) (hG_supp : HasCompactSupport G)
    (hG_carl : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ r : ℝ, 0 < r →
      ∫ z in ball (0 : ℂ) 1 ∩ ball ζ r, ‖G z‖ ≤ Λ * r)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hint : IntegrableOn (fun z : ℂ ↦
      ‖G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w)))‖)
      (ball (0 : ℂ) 1 \ ball w ((1 - ‖w‖) / 2)) volume) :
    ∫ z in ball (0 : ℂ) 1 \ ball w ((1 - ‖w‖) / 2),
        ‖G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w)))‖ ≤
      32 * Λ := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  set h₀ : ℝ := (1 - ‖w‖) / 2
  have hh₀_pos : 0 < h₀ := by dsimp only [h₀]; linarith
  set ζ : ℂ := if w = 0 then 1 else w / (‖w‖ : ℂ)
  have hζ_norm : ‖ζ‖ = 1 := by
    by_cases hw0 : w = 0
    · simp [ζ, hw0]
    · simp only [ζ, hw0, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w)]
      exact div_self (norm_ne_zero_iff.mpr hw0)
  have hwζ : ‖w - ζ‖ = 2 * h₀ := by
    dsimp only [h₀]
    by_cases hw0 : w = 0
    · simp [ζ, hw0]
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hsub : w - w / (‖w‖ : ℂ) = (((‖w‖ - 1 : ℝ) / ‖w‖ : ℝ) : ℂ) * w := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hwn]
      simp only [ζ, hw0, ↓reduceIte, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hwn_pos, abs_of_neg (by linarith : ‖w‖ - 1 < 0)]
      field_simp [hwn]; ring
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / h₀)
  have hM_ge : 2 ≤ (2 : ℝ) ^ M * h₀ := by
    have hlt : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : 2 < (M : ℝ) * h₀ := (div_lt_iff₀ hh₀_pos).mp hM
    nlinarith
  set D : ℕ → Set ℂ := fun k ↦
    ball (0 : ℂ) 1 ∩ (ball w ((2 : ℝ) ^ (k + 1) * h₀) \ ball w ((2 : ℝ) ^ k * h₀))
  have hD_meas : ∀ k : ℕ, MeasurableSet (D k) := fun _ ↦
    measurableSet_ball.inter (measurableSet_ball.diff measurableSet_ball)
  have hFar_eq : ball (0 : ℂ) 1 \ ball w h₀ = ⋃ k ∈ Finset.range M, D k := by
    ext z
    simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hz1, hzw⟩
      have hlow : h₀ ≤ dist z w := not_lt.mp (by simpa [mem_ball] using hzw)
      have hhigh : dist z w < (2 : ℝ) ^ M * h₀ := by
        have hlt2 : dist z w < 2 := by
          rw [dist_eq_norm]
          exact (norm_sub_le z w).trans_lt (by linarith [mem_ball_zero_iff.mp hz1])
        exact hlt2.trans_le hM_ge
      have hex : ∀ m : ℕ, h₀ ≤ dist z w → dist z w < (2 : ℝ) ^ m * h₀ →
          ∃ k < m, (2 : ℝ) ^ k * h₀ ≤ dist z w ∧ dist z w < (2 : ℝ) ^ (k + 1) * h₀ := by
        intro m
        induction m with
        | zero => intro h1 h2; simp only [pow_zero, one_mul] at h2; linarith
        | succ m ih =>
          intro h1 h2
          by_cases hm : dist z w < (2 : ℝ) ^ m * h₀
          · obtain ⟨k, hkm, hk1, hk2⟩ := ih h1 hm
            exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
          · exact ⟨m, Nat.lt_succ_self m, not_lt.mp hm, h2⟩
      obtain ⟨k, hkM, hk1, hk2⟩ := hex M hlow hhigh
      exact ⟨k, hkM, hz1, mem_ball.mpr hk2, by simpa [mem_ball] using hk1⟩
    · rintro ⟨k, _, hz1, _, hk_out⟩
      refine ⟨hz1, fun hmem ↦ hk_out ?_⟩
      have hge : h₀ ≤ (2 : ℝ) ^ k * h₀ := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      exact ball_subset_ball hge hmem
  have hD_disj : PairwiseDisjoint (↑(Finset.range M) : Set ℕ) D := by
    intro k₁ hk₁ k₂ hk₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this hk₂ hk₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))).symm
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₂.2.2 ?_
    have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    exact ball_subset_ball (by nlinarith) hz₁.2.1
  have hD_sub_Far : ∀ k ∈ Finset.range M, D k ⊆ ball (0 : ℂ) 1 \ ball w h₀ := fun k hk ↦ by
    rw [hFar_eq]; exact subset_biUnion_of_mem hk
  have hG_int_all : Integrable (fun z : ℂ ↦ ‖G z‖) volume :=
    (hG_cont.integrable_of_hasCompactSupport hG_supp).norm
  have hden_ge_sub : ∀ z ∈ ball (0 : ℂ) 1, ‖w - z‖ ≤ ‖1 - z * conj w‖ := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hdiff : ‖1 - z * conj w‖ ^ 2 - ‖w - z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      have hc : (((‖1 - z * conj w‖ ^ 2 - ‖w - z‖ ^ 2 : ℝ) : ℂ)) =
          (((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) : ℝ) : ℂ) := by
        have hsq : ∀ u : ℂ, ((‖u‖ : ℂ) ^ 2) = u * conj u := fun u ↦ by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        push_cast; rw [hsq, hsq, hsq, hsq]
        simp only [map_sub, map_mul, map_one, Complex.conj_conj]; ring
      exact Complex.ofReal_injective hc
    have hnn : 0 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
      mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
    nlinarith [norm_nonneg (w - z), norm_nonneg (1 - z * conj w)]
  have htermk : ∀ k ∈ Finset.range M,
      ∫ z in D k, ‖G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w)))‖ ≤
        16 * (1 / 2 : ℝ) ^ k * Λ := fun k hk ↦ by
    have hDk_sub : D k ⊆ ball (0 : ℂ) 1 ∩ ball ζ ((2 : ℝ) ^ (k + 2) * h₀) := fun z hz ↦ by
      refine ⟨hz.1, ?_⟩
      rw [mem_ball, dist_eq_norm]
      have hzw : ‖z - w‖ < (2 : ℝ) ^ (k + 1) * h₀ := by
        simpa [mem_ball, dist_eq_norm] using hz.2.1
      have h2_le : 2 * h₀ ≤ (2 : ℝ) ^ (k + 1) * h₀ := by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; linarith [one_le_pow₀ (a := (2 : ℝ)) (n := k) (by norm_num)]
        nlinarith
      calc ‖z - ζ‖ = ‖(z - w) + (w - ζ)‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w - ζ‖ := norm_add_le _ _
        _ < (2 : ℝ) ^ (k + 1) * h₀ + 2 * h₀ := by rw [hwζ]; linarith
        _ ≤ (2 : ℝ) ^ (k + 1) * h₀ + (2 : ℝ) ^ (k + 1) * h₀ := by linarith
        _ = (2 : ℝ) ^ (k + 2) * h₀ := by rw [pow_succ]; ring
    have hpt : ∀ z ∈ D k,
        ‖G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w)))‖ ≤
          (4 / ((4 : ℝ) ^ k * h₀)) * ‖G z‖ := fun z hz ↦ by
      have hnum_le : 1 - ‖w‖ ^ 2 ≤ 4 * h₀ := by dsimp only [h₀]; nlinarith [norm_nonneg w]
      have hnum_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hzw_ge : (2 : ℝ) ^ k * h₀ ≤ ‖w - z‖ := by
        rw [norm_sub_rev]
        exact not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz.2.2)
      have hden_ge : (4 : ℝ) ^ k * h₀ ^ 2 ≤ ‖w - z‖ * ‖1 - z * conj w‖ := by
        have hsq : ((2 : ℝ) ^ k * h₀) ^ 2 = (4 : ℝ) ^ k * h₀ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        rw [← hsq, sq]
        exact mul_le_mul hzw_ge (hzw_ge.trans (hden_ge_sub z hz.1)) (by positivity) (norm_nonneg _)
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hnum_nn, norm_mul]
      calc ‖G z‖ * ((1 - ‖w‖ ^ 2) / (‖w - z‖ * ‖1 - z * conj w‖))
          ≤ ‖G z‖ * ((4 * h₀) / ((4 : ℝ) ^ k * h₀ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge) (norm_nonneg _)
        _ = (4 / ((4 : ℝ) ^ k * h₀)) * ‖G z‖ := by
            field_simp [hh₀_pos.ne', (by positivity : (4 : ℝ) ^ k ≠ 0)]
    calc ∫ z in D k, ‖G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w)))‖
        ≤ ∫ z in D k, (4 / ((4 : ℝ) ^ k * h₀)) * ‖G z‖ :=
          setIntegral_mono_on (hint.mono_set (hD_sub_Far k hk))
            (hG_int_all.integrableOn.const_mul _) (hD_meas k) hpt
      _ = (4 / ((4 : ℝ) ^ k * h₀)) * ∫ z in D k, ‖G z‖ := integral_const_mul _ _
      _ ≤ (4 / ((4 : ℝ) ^ k * h₀)) *
            ∫ z in ball (0 : ℂ) 1 ∩ ball ζ ((2 : ℝ) ^ (k + 2) * h₀), ‖G z‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hG_int_all.integrableOn (ae_of_all _ fun _ ↦ norm_nonneg _)
              hDk_sub.eventuallySubset) (by positivity)
      _ ≤ (4 / ((4 : ℝ) ^ k * h₀)) * (Λ * ((2 : ℝ) ^ (k + 2) * h₀)) :=
          mul_le_mul_of_nonneg_left (hG_carl ζ hζ_norm _ (by positivity)) (by positivity)
      _ = 16 * (1 / 2 : ℝ) ^ k * Λ := by
          have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
          rw [one_div, inv_pow, h4k, pow_add]
          field_simp [hh₀_pos.ne', (by positivity : (2 : ℝ) ^ k ≠ 0)]
          ring
  have hsum_le : ∑ k ∈ Finset.range M, (16 * (1 / 2 : ℝ) ^ k * Λ) ≤ 32 * Λ := by
    have hfac : ∑ k ∈ Finset.range M, (16 * (1 / 2 : ℝ) ^ k * Λ) =
        (16 * Λ) * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hgeom : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
      linarith [show ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ M) by ring]
    rw [hfac]; nlinarith
  rw [hFar_eq, integral_biUnion_finset (Finset.range M) (fun k _ ↦ hD_meas k) hD_disj
    (fun k hk ↦ hint.mono_set (hD_sub_Far k hk))]
  exact (Finset.sum_le_sum htermk).trans hsum_le

/-- **Bounded Carleson $\bar\partial$-solver on the unit disc**: given compactly supported $C^1$
data `G : ℂ → ℂ` with `tsupport G ⊆ ball 0 1`, boundary-ball Carleson norm `Λ ≥ 0`, and local
bound `(1 - ‖z‖) * ‖G z‖ ≤ B`, there exists `v : ℂ → ℂ` with `ContDiffOn ℝ 1 v (ball 0 1)`,
`∀ z ∈ ball 0 1, TauCeti.conjWirtingerDeriv v z 1 = G z`, and
`∀ z ∈ ball 0 1, ‖v z‖ ≤ dbarCarlesonConst * Λ + 4 * B`. -/
theorem exists_dbar_bounded_of_carleson
    {G : ℂ → ℂ} {Λ B : ℝ} (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hG_cd : ContDiff ℝ 1 G)
    (hG_supp : HasCompactSupport G)
    (hG_ball : tsupport G ⊆ ball (0 : ℂ) 1)
    (hG_carl : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ r : ℝ, 0 < r →
      ∫ z in ball (0 : ℂ) 1 ∩ ball ζ r, ‖G z‖ ≤ Λ * r)
    (hG_loc : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖) * ‖G z‖ ≤ B) :
    ∃ v : ℂ → ℂ,
      ContDiffOn ℝ 1 v (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv v z 1 = G z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖v z‖ ≤ dbarCarlesonConst * Λ + 4 * B) := by
  let b₀ : ℂ → ℂ := TauCeti.cauchyTransform G
  have hb₀_cd : ContDiff ℝ 1 b₀ := hG_supp.contDiff_cauchyTransform hG_cd
  have hb₀_dbar : ∀ z : ℂ, TauCeti.conjWirtingerDeriv b₀ z 1 = G z :=
    hG_supp.conjWirtingerDeriv_cauchyTransform hG_cd
  have hb₀_cont : ContinuousOn b₀ (closedBall 0 1) := hb₀_cd.continuous.continuousOn
  set C : ℝ := 8 * (10 : ℝ) ^ 7 * Λ
  have hC_nn : 0 ≤ C := by positivity
  obtain ⟨bt, hbt_meas, hbt_ae, hbt_mom⟩ :=
    CoronaWolff.exists_lInfty_agreeing_on_poly_zero hC_nn hb₀_cont
      (cauchyTransform_h1_pairing_le hΛ hG_cd hG_supp hG_ball hG_carl)
  obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hb₀_cont
  have hMb_nn : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 (mem_closedBall_self zero_le_one))
  let h : ℝ → ℂ := fun θ ↦ b₀ (Complex.exp (θ * I)) - bt θ
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
    (hb₀_cont.comp_continuous (by fun_prop) fun θ ↦ by simp).aestronglyMeasurable.sub hbt_meas
  have hh_ae : ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))), ‖h θ‖ ≤ Mb + C := by
    filter_upwards [hbt_ae] with θ hθ
    exact (norm_sub_le _ _).trans (add_le_add (hMb _ (by simp)) hθ)
  obtain ⟨H, hH_diff, hH_eq⟩ :=
    CoronaWolff.exists_holo_poisson_eq_of_moments_zero (add_nonneg hMb_nn hC_nn)
      hh_meas hh_ae hbt_mom
  let v : ℂ → ℂ := fun w ↦ b₀ w - H w
  have hH_cd : ContDiffOn ℝ 1 H (ball 0 1) :=
    (((hH_diff.analyticOnNhd isOpen_ball).contDiffOn
      isOpen_ball.uniqueDiffOn).of_le le_top).restrict_scalars ℝ
  refine ⟨v, hb₀_cd.contDiffOn.sub hH_cd, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hb₀_d : DifferentiableAt ℝ b₀ w := (hb₀_cd.differentiable (by norm_num)) w
    have hH_d : DifferentiableAt ℂ H w := hH_diff.differentiableAt (isOpen_ball.mem_nhds hw)
    have hsub := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
      (conjWirtingerDeriv_sub hb₀_d (hH_d.restrictScalars ℝ))
    have hveq : v = b₀ - H := rfl
    rw [hveq, hsub, sub_apply, hb₀_dbar w, hH_d.conjWirtingerDeriv_eq_zero, zero_apply, sub_zero]
  · have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hK_cont := continuous_poissonKernel_exp hw
    obtain ⟨MK, hMK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      hK_cont.continuousOn
    have hK_nn : ∀ θ : ℝ, 0 ≤ poissonKernel 0 w (Complex.exp (θ * I)) := fun θ ↦
      TauCeti.poissonKernel_nonneg (by simpa [Complex.norm_exp_ofReal_mul_I] using hw1.le)
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
    have hint1 : IntervalIntegrable (fun θ : ℝ ↦
        (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * b₀ (Complex.exp (θ * I)))
        volume 0 (2 * π) :=
      ((Complex.continuous_ofReal.comp hK_cont).mul
        (hb₀_cont.comp_continuous (by fun_prop) fun θ ↦ by simp)).intervalIntegrable 0 (2 * π)
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦
        (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ) volume 0 (2 * π) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      refine Integrable.of_bound
        ((Complex.continuous_ofReal.comp hK_cont).aestronglyMeasurable.mul hbt_meas) (MK * C) ?_
      filter_upwards [hbt_ae, ae_restrict_mem measurableSet_Ioc] with θ hθ hθ_mem
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hMK θ ⟨hθ_mem.1.le, hθ_mem.2⟩) hθ (norm_nonneg _)
        ((norm_nonneg _).trans (hMK 0 ⟨le_rfl, by positivity⟩))
    have hH_sub : H w =
        ((2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * b₀ (Complex.exp (θ * I))) -
        ((2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ) := by
      rw [hH_eq w hw, ← smul_sub, ← intervalIntegral.integral_sub hint1 hint2]
      congr 2; ext θ; dsimp only [h]; ring
    have hPb_le : ‖(2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
        (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ‖ ≤ C := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        intervalIntegral.integral_of_le (by positivity)]
      have hdom : Integrable (fun θ : ℝ ↦ poissonKernel 0 w (Complex.exp (θ * I)) * C) μ :=
        (hK_cont.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hle_int : ‖∫ θ, (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ ∂μ‖ ≤
          ∫ θ, poissonKernel 0 w (Complex.exp (θ * I)) * C ∂μ := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [hbt_ae] with θ hθ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_nn θ)]
        exact mul_le_mul_of_nonneg_left hθ (hK_nn θ)
      have havg : (2 * π)⁻¹ * ∫ θ, poissonKernel 0 w (Complex.exp (θ * I)) * C ∂μ = C := by
        rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_mul_const]
        have h1 : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), poissonKernel 0 w (Complex.exp (θ * I)) =
            1 := by
          have hca := TauCeti.circleAverage_poissonKernel (c := 0) (R := 1) (w := w)
            (by simpa using hw)
          simpa [Real.circleAverage_def, circleMap, smul_eq_mul] using hca
        calc (2 * π)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * π),
              poissonKernel 0 w (Complex.exp (θ * I))) * C)
            = ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
                poissonKernel 0 w (Complex.exp (θ * I))) * C := by ring
          _ = C := by rw [h1, one_mul]
      calc (2 * π)⁻¹ * ‖∫ θ, (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ ∂μ‖
          ≤ (2 * π)⁻¹ * ∫ θ, poissonKernel 0 w (Complex.exp (θ * I)) * C ∂μ :=
            mul_le_mul_of_nonneg_left hle_int (by positivity)
        _ = C := havg
    let K : ℂ → ℂ := fun z ↦ G z * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / ((w - z) * (1 - z * conj w)))
    obtain ⟨hK_int, hcg⟩ := cauchyTransform_sub_poisson_eq hG_cd.continuous hG_supp hG_ball hw
    set h₀ : ℝ := (1 - ‖w‖) / 2
    have hsplit_ball :
        ball (0 : ℂ) 1 = (ball (0 : ℂ) 1 ∩ ball w h₀) ∪ (ball (0 : ℂ) 1 \ ball w h₀) :=
      (Set.inter_union_sdiff (ball (0 : ℂ) 1) (ball w h₀)).symm
    have hdisj : Disjoint (ball (0 : ℂ) 1 ∩ ball w h₀) (ball (0 : ℂ) 1 \ ball w h₀) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hK_norm : IntegrableOn (fun z : ℂ ↦ ‖K z‖) (ball (0 : ℂ) 1) volume := hK_int.norm
    have hnear := near_integral_bound hB hG_loc hw (hK_norm.mono_set inter_subset_left)
    have hfar := far_integral_bound hΛ hG_cd.continuous hG_supp hG_carl hw
      (hK_norm.mono_set sdiff_subset)
    have hCG_le : ‖(π : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1, K z‖ ≤ 12 * Λ + 4 * B := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hint_split : ∫ z in ball (0 : ℂ) 1, ‖K z‖ =
          (∫ z in ball (0 : ℂ) 1 ∩ ball w h₀, ‖K z‖) +
            (∫ z in ball (0 : ℂ) 1 \ ball w h₀, ‖K z‖) := by
        conv_lhs => rw [hsplit_ball]
        exact setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
          (hK_norm.mono_set inter_subset_left) (hK_norm.mono_set sdiff_subset)
      have h1 : ‖∫ z in ball (0 : ℂ) 1, K z‖ ≤ 4 * π * B + 32 * Λ := by
        calc ‖∫ z in ball (0 : ℂ) 1, K z‖
            ≤ ∫ z in ball (0 : ℂ) 1, ‖K z‖ := norm_integral_le_integral_norm _
          _ = (∫ z in ball (0 : ℂ) 1 ∩ ball w h₀, ‖K z‖) +
                (∫ z in ball (0 : ℂ) 1 \ ball w h₀, ‖K z‖) := hint_split
          _ ≤ 4 * π * B + 32 * Λ := add_le_add hnear hfar
      have h32 : π⁻¹ * (32 * Λ) ≤ 12 * Λ := by
        have hpi32 : π⁻¹ * 32 ≤ 12 := by
          rw [inv_mul_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
        nlinarith
      calc π⁻¹ * ‖∫ z in ball (0 : ℂ) 1, K z‖
          ≤ π⁻¹ * (4 * π * B + 32 * Λ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * B + π⁻¹ * (32 * Λ) := by field_simp [Real.pi_ne_zero]
        _ ≤ 12 * Λ + 4 * B := by linarith
    have hv_eq : v w = ((2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ) +
        (π : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1, K z := by
      dsimp only [v, K]; rw [hH_sub]; linear_combination hcg
    rw [hv_eq]
    have htri := (norm_add_le _ _).trans (add_le_add hPb_le hCG_le)
    rw [dbarCarlesonConst_def]
    dsimp only [C] at htri
    nlinarith

end Complex
