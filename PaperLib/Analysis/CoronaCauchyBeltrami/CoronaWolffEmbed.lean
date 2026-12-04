module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaWolff
public import Mathlib.Analysis.Complex.Poisson

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Poisson.Basic

/-!
# Carleson $H^2$ Embedding on the Unit Disc for Wolff's Corona Proof

Building on `PaperLib.Analysis.CoronaCauchyBeltrami.CoronaWolff`, this module establishes
Poisson-kernel dyadic majorization by the uncentered Hardy–Littlewood maximal function and the
resulting Carleson $H^2$ embedding
$$\int_{B(0, 1)} |F(z)|^2 |f'(z)|^2 \log\frac{1}{|z|}\, dA(z) \le 10^{10}
\int_0^{2\pi} |F(e^{i\theta})|^2\, d\theta$$
for holomorphic `f, F` on `ball 0 R` (`1 < R`) with `‖f‖ ≤ 1` on `closedBall 0 1`.
-/

public section

open Set Metric Filter MeasureTheory Complex TauCeti
open scoped ComplexConjugate Topology Real Interval ENNReal NNReal

namespace Complex

namespace CoronaWolff

/-! ### Section 1: Poisson majorization and Carleson $H^2$ embedding on $B(0, 1)$ -/

/-- Elementary denominator identity for the Poisson kernel on the unit circle:
`‖exp (s * I) - (1 - t) • exp (y * I)‖ ^ 2 = t ^ 2 + 4 * (1 - t) * sin ((s - y) / 2) ^ 2`. -/
theorem norm_exp_sub_smul_exp_sq (t y s : ℝ) :
    ‖Complex.exp (s * I) - (1 - t) • Complex.exp (y * I)‖ ^ 2 =
      t ^ 2 + 4 * (1 - t) * Real.sin ((s - y) / 2) ^ 2 := by
  have hfac : Complex.exp (s * I) - (1 - t) • Complex.exp (y * I) =
      Complex.exp (y * I) * (Complex.exp (((s - y : ℝ) : ℂ) * I) - ((1 - t : ℝ) : ℂ)) := by
    rw [mul_sub, ← Complex.exp_add, Complex.real_smul]
    congr 1
    · congr 1; push_cast; ring
    · ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  have hre : (Complex.exp (((s - y : ℝ) : ℂ) * I) - ((1 - t : ℝ) : ℂ)).re =
      Real.cos (s - y) - (1 - t) := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
  have him : (Complex.exp (((s - y : ℝ) : ℂ) * I) - ((1 - t : ℝ) : ℂ)).im =
      Real.sin (s - y) := by
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, sub_zero]
  rw [hre, him, ← sq, ← sq]
  have hcs := Real.cos_sq_add_sin_sq (s - y)
  have hcos : Real.cos (s - y) = 1 - 2 * Real.sin ((s - y) / 2) ^ 2 := by
    have h2 := Real.cos_two_mul ((s - y) / 2)
    have h2' : 2 * ((s - y) / 2) = s - y := by ring
    rw [h2'] at h2
    have hsq := Real.cos_sq_add_sin_sq ((s - y) / 2)
    linarith
  calc (Real.cos (s - y) - (1 - t)) ^ 2 + Real.sin (s - y) ^ 2
      = (Real.cos (s - y) ^ 2 + Real.sin (s - y) ^ 2) -
          2 * (1 - t) * Real.cos (s - y) + (1 - t) ^ 2 := by ring
    _ = t ^ 2 + 4 * (1 - t) * Real.sin ((s - y) / 2) ^ 2 := by rw [hcs, hcos]; ring

/-- Pointwise bound on the Poisson kernel for `1 / 2 ≤ t < 1`: `P((1-t)e^{iy}, e^{is}) ≤ 4`. -/
theorem poissonKernel_exp_le_four {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t < 1) (y s : ℝ) :
    poissonKernel 0 ((1 - t) • Complex.exp (y * I)) (Complex.exp (s * I)) ≤ 4 := by
  rw [poissonKernel_def, sub_zero, sub_zero, Complex.norm_exp_ofReal_mul_I, norm_smul,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t), Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_exp_sub_smul_exp_sq]
  have hden_ge : 1 / 4 ≤ t ^ 2 + 4 * (1 - t) * Real.sin ((s - y) / 2) ^ 2 := by
    have hnn : 0 ≤ 4 * (1 - t) * Real.sin ((s - y) / 2) ^ 2 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    nlinarith
  have hnum_le : 1 ^ 2 - (1 - t) ^ 2 ≤ 1 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Pointwise decay bound on the Poisson kernel for `0 < t < 1 / 2` and `|s - y| ≤ π`:
`P((1-t)e^{iy}, e^{is}) ≤ π ^ 2 * t / (t ^ 2 + (s - y) ^ 2)`. -/
theorem poissonKernel_exp_le_decay {t y s : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hsy : |s - y| ≤ π) :
    poissonKernel 0 ((1 - t) • Complex.exp (y * I)) (Complex.exp (s * I)) ≤
      π ^ 2 * t / (t ^ 2 + (s - y) ^ 2) := by
  rw [poissonKernel_def, sub_zero, sub_zero, Complex.norm_exp_ofReal_mul_I, norm_smul,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t), Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_exp_sub_smul_exp_sq]
  have hsin_ge : |s - y| / π ≤ |Real.sin ((s - y) / 2)| := by
    have h1 := Real.mul_le_sin (x := |s - y| / 2) (by positivity) (by linarith)
    have h2 : |Real.sin ((s - y) / 2)| = Real.sin (|s - y| / 2) := by
      rcases le_or_gt 0 (s - y) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith) (by linarith [abs_of_nonneg h]))]
      · have hsn : 0 ≤ Real.sin (-(s - y) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg h])
        have hneg : Real.sin ((s - y) / 2) = -Real.sin (-(s - y) / 2) := by
          rw [show (s - y) / 2 = -(-(s - y) / 2) by ring, Real.sin_neg]
        rw [abs_of_neg h, hneg, abs_neg, abs_of_nonneg hsn]
    rw [h2]
    have heq : 2 / π * (|s - y| / 2) = |s - y| / π := by field_simp [Real.pi_ne_zero]
    linarith
  have hsin_sq : (s - y) ^ 2 / π ^ 2 ≤ Real.sin ((s - y) / 2) ^ 2 := by
    have hsq : (|s - y| / π) ^ 2 ≤ Real.sin ((s - y) / 2) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : 0 ≤ |s - y| / π)])
    simpa [div_pow, sq_abs] using hsq
  have hden_ge : 2 / π ^ 2 * (t ^ 2 + (s - y) ^ 2) ≤
      t ^ 2 + 4 * (1 - t) * Real.sin ((s - y) / 2) ^ 2 := by
    have hpi2 : 2 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    have hcoeff : 2 / π ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hpi2
    have hterm1 : 2 / π ^ 2 * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    have hterm2 : 2 * ((s - y) ^ 2 / π ^ 2) ≤ 4 * (1 - t) * Real.sin ((s - y) / 2) ^ 2 := by
      have : 2 ≤ 4 * (1 - t) := by linarith
      nlinarith [sq_nonneg (s - y), Real.pi_pos]
    have : 2 / π ^ 2 * (s - y) ^ 2 = 2 * ((s - y) ^ 2 / π ^ 2) := by ring
    linarith
  have hden_pos : 0 < t ^ 2 + 4 * (1 - t) * Real.sin ((s - y) / 2) ^ 2 :=
    lt_of_lt_of_le (by positivity) hden_ge
  have hnum_le : 1 ^ 2 - (1 - t) ^ 2 ≤ 2 * t := by nlinarith
  have hdiv : 2 * t / (2 / π ^ 2 * (t ^ 2 + (s - y) ^ 2)) =
      π ^ 2 * t / (t ^ 2 + (s - y) ^ 2) := by
    field_simp [Real.pi_ne_zero, (by positivity : t ^ 2 + (s - y) ^ 2 ≠ 0)]
  rw [← hdiv]
  calc (1 ^ 2 - (1 - t) ^ 2) / (t ^ 2 + 4 * (1 - t) * Real.sin ((s - y) / 2) ^ 2)
      ≤ (2 * t) / (t ^ 2 + 4 * (1 - t) * Real.sin ((s - y) / 2) ^ 2) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ (2 * t) / (2 / π ^ 2 * (t ^ 2 + (s - y) ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge

/-- Decomposition of `Ioo (y - π) (y + π)` into `ball y t` and finitely many dyadic annuli when
`π ≤ 2 ^ N * t`. -/
private lemma Ioo_sub_add_pi_subset_dyadic {y t : ℝ} (_ht : 0 < t) {N : ℕ}
    (hN : π ≤ (2 : ℝ) ^ N * t) :
    Ioo (y - π) (y + π) ⊆
      ball y t ∪ ⋃ k ∈ Finset.range N,
        (ball y ((2 : ℝ) ^ (k + 1) * t) \ ball y ((2 : ℝ) ^ k * t)) := by
  intro s hs
  have hdist : dist s y < π := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdistN : dist s y < (2 : ℝ) ^ N * t := hdist.trans_le hN
  by_cases h0 : dist s y < t
  · exact Or.inl (mem_ball.mpr h0)
  · right
    have hex : ∀ m : ℕ, t ≤ dist s y → dist s y < (2 : ℝ) ^ m * t →
        ∃ k < m, (2 : ℝ) ^ k * t ≤ dist s y ∧ dist s y < (2 : ℝ) ^ (k + 1) * t := by
      intro m
      induction m with
      | zero =>
        intro h1 h2
        simp only [pow_zero, one_mul] at h2
        linarith
      | succ m ih =>
        intro h1 h2
        by_cases hm : dist s y < (2 : ℝ) ^ m * t
        · obtain ⟨k, hkm, hk1, hk2⟩ := ih h1 hm
          exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
        · exact ⟨m, Nat.lt_succ_self m, not_lt.mp hm, h2⟩
    obtain ⟨k, hkN, hk1, hk2⟩ := hex N (not_lt.mp h0) hdistN
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkN,
      ⟨mem_ball.mpr hk2, by simpa [mem_ball] using hk1⟩⟩

/-- Pointwise nontangential maximal bound for a holomorphic function `F` on `ball 0 R` (`1 < R`)
by `5 * π` times the uncentered Hardy–Littlewood maximal function of its boundary restriction to
`[-2π, 4π)`. -/
theorem nontangentialMaximalFunction_holo_le {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (ball 0 R)) (x : ℝ) :
    let u : ℝ × ℝ → ℂ := fun p ↦
      if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
        F ((1 - p.2) • Complex.exp (p.1 * I))
      else 0
    let φ : ℝ → ℂ := fun θ ↦
      if θ ∈ Ico (-2 * π) (4 * π) then F (Complex.exp (θ * I)) else 0
    nontangentialMaximalFunction 1 u x ≤
      ENNReal.ofReal (5 * π) * TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x := by
  intro u φ
  refine nontangentialMaximalFunction_le fun p hp ↦ ?_
  rw [mem_nontangentialCone_iff, one_mul] at hp
  by_cases hdom : p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1
  · simp only [u, hdom]
    set y : ℝ := p.1
    set t : ℝ := p.2
    set w : ℂ := (1 - t) • Complex.exp (y * I)
    have ht0 : 0 < t := hdom.2.1
    have ht1 : t < 1 := hdom.2.2
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    have hw_le1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw_ball).le
    have hKnn_all : ∀ s : ℝ, 0 ≤ poissonKernel 0 w (Complex.exp (s * I)) := fun s ↦
      TauCeti.poissonKernel_nonneg (by simpa [Complex.norm_exp_ofReal_mul_I] using hw_le1)
    have hdiff_cl : DiffContOnCl ℂ F (ball (0 : ℂ) 1) := by
      refine ⟨hF.mono (ball_subset_ball hR.le), ?_⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact (hF.continuousOn).mono (closedBall_subset_ball hR)
    have hpois : F w = Real.circleAverage (poissonKernel 0 w • F) 0 1 :=
      (hdiff_cl.circleAverage_poissonKernel_smul hw_ball).symm
    have hF_norm_le : ‖F w‖ ≤ (2 * π)⁻¹ *
        ∫ s in (y - π)..(y + π),
          poissonKernel 0 w (Complex.exp (s * I)) * ‖F (Complex.exp (s * I))‖ := by
      rw [hpois, Real.circleAverage_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hper : Function.Periodic
          (fun θ : ℝ ↦ poissonKernel 0 w (Complex.exp (θ * I)) * ‖F (Complex.exp (θ * I))‖)
          (2 * π) := fun θ ↦ by
        have hexp : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
        simp only [hexp]
      have hshift : ∫ s in (y - π)..(y + π),
          poissonKernel 0 w (Complex.exp (s * I)) * ‖F (Complex.exp (s * I))‖ =
          ∫ θ in (0 : ℝ)..(2 * π),
            poissonKernel 0 w (Complex.exp (θ * I)) * ‖F (Complex.exp (θ * I))‖ := by
        have h1 := hper.intervalIntegral_add_eq (y - π) 0
        rw [zero_add, show y - π + 2 * π = y + π by ring] at h1
        exact h1
      rw [hshift]
      calc ‖∫ θ in (0 : ℝ)..(2 * π),
            (poissonKernel 0 w • F) (circleMap 0 1 θ)‖
          ≤ ∫ θ in (0 : ℝ)..(2 * π),
              ‖(poissonKernel 0 w • F) (circleMap 0 1 θ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by positivity)
        _ = ∫ θ in (0 : ℝ)..(2 * π),
              poissonKernel 0 w (Complex.exp (θ * I)) * ‖F (Complex.exp (θ * I))‖ := by
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            simp [circleMap, Real.norm_of_nonneg (hKnn_all θ)]
    have hint_le : ‖F w‖ₑ ≤ ENNReal.ofReal (2 * π)⁻¹ *
        ∫⁻ s in Ioo (y - π) (y + π),
          ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ := by
      have h1 : ‖F w‖ₑ = ENNReal.ofReal ‖F w‖ := by
        rw [eNorm_eq_nnNorm]; exact (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm
      rw [h1]
      refine (ENNReal.ofReal_le_ofReal hF_norm_le).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_right ?_ _
      have hcont_K : ContinuousOn (fun s : ℝ ↦ poissonKernel 0 w (Complex.exp (s * I)))
          (Icc (y - π) (y + π)) := by
        have hK := TauCeti.continuousOn_poissonKernel (c := (0 : ℂ)) (w := w) (s := sphere 0 1)
          (fun h ↦ by
            have := mem_ball_zero_iff.mp hw_ball
            rw [mem_sphere_zero_iff_norm] at h
            linarith)
        exact hK.comp (by fun_prop) fun s _ ↦ by simp
      have hcont_F : ContinuousOn (fun s : ℝ ↦ ‖F (Complex.exp (s * I))‖)
          (Icc (y - π) (y + π)) := by
        refine (hF.continuousOn.comp (by fun_prop) fun s _ ↦ ?_).norm
        simp [hR]
      have hint_on : IntegrableOn
          (fun s : ℝ ↦ poissonKernel 0 w (Complex.exp (s * I)) * ‖F (Complex.exp (s * I))‖)
          (Ioc (y - π) (y + π)) volume :=
        (hcont_K.mul hcont_F).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun s ↦
          mul_nonneg (hKnn_all s) (norm_nonneg _))]
      rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s hs ↦ ?_)
      have hs_mem : s ∈ Ico (-2 * π) (4 * π) :=
        ⟨by linarith [hdom.1.1, hs.1, Real.pi_pos], by linarith [hdom.1.2, hs.2, Real.pi_pos]⟩
      rw [ENNReal.ofReal_mul (hKnn_all s), ofReal_norm]
      simp only [φ, hs_mem, ↓reduceIte, le_rfl]
    refine hint_le.trans ?_
    set M : ℝ≥0∞ := TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x
    have hball_avg : ∀ (r : ℝ), t ≤ r →
        ∫⁻ s in ball y r, ‖φ s‖ₑ ≤ ENNReal.ofReal (2 * r) * M := fun r hr ↦ by
      have hx_mem : x ∈ ball y r := by
        rw [mem_ball, dist_comm]
        exact hp.2.trans_le hr
      have hle := TauCeti.setLAverage_le_uncenteredMaximalFunction (volume : Measure ℝ) φ hx_mem
      rw [setLAverage_eq, Real.volume_ball] at hle
      have hrpos : 0 < r := ht0.trans_le hr
      have hne0 : ENNReal.ofReal (2 * r) ≠ 0 := by positivity
      calc ∫⁻ s in ball y r, ‖φ s‖ₑ
          = ENNReal.ofReal (2 * r) * ((∫⁻ s in ball y r, ‖φ s‖ₑ) / ENNReal.ofReal (2 * r)) := by
            rw [mul_comm, ENNReal.div_mul_cancel hne0 ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (2 * r) * M := mul_le_mul_right hle _
    by_cases hhalf : 1 / 2 ≤ t
    · -- Case A: `1 / 2 ≤ t < 1`.
      have hsub : Ioo (y - π) (y + π) ⊆ ball y (2 * π) := fun s hs ↦ by
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩
      calc ENNReal.ofReal (2 * π)⁻¹ *
            ∫⁻ s in Ioo (y - π) (y + π),
              ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ
          ≤ ENNReal.ofReal (2 * π)⁻¹ *
            ∫⁻ s in Ioo (y - π) (y + π), ENNReal.ofReal 4 * ‖φ s‖ₑ := by
            refine mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioo
              (ae_of_all _ fun s _ ↦ mul_le_mul_left
                (ENNReal.ofReal_le_ofReal (poissonKernel_exp_le_four hhalf ht1 y s)) _)) _
        _ ≤ ENNReal.ofReal (2 * π)⁻¹ *
            (ENNReal.ofReal 4 * ∫⁻ s in ball y (2 * π), ‖φ s‖ₑ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set hsub) _) _
        _ ≤ ENNReal.ofReal (2 * π)⁻¹ *
            (ENNReal.ofReal 4 * (ENNReal.ofReal (2 * (2 * π)) * M)) := by
            exact mul_le_mul_right (mul_le_mul_right
              (hball_avg (2 * π) (by linarith [Real.pi_gt_three])) _) _
        _ ≤ ENNReal.ofReal (5 * π) * M := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) M
            have h8 : (2 * π)⁻¹ * 4 * (2 * (2 * π)) = 8 := by field_simp [Real.pi_ne_zero]; ring
            linarith [Real.pi_gt_three]
    · -- Case B: `0 < t < 1 / 2`.
      push Not at hhalf
      obtain ⟨N, hN⟩ := exists_nat_gt (π / t)
      have hN' : π ≤ (2 : ℝ) ^ N * t := by
        have hlt : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
        have hpt : π < (N : ℝ) * t := (div_lt_iff₀ ht0).mp hN
        nlinarith
      have hcov := Ioo_sub_add_pi_subset_dyadic (y := y) ht0 hN'
      set A : ℕ → Set ℝ := fun k ↦
        (Ioo (y - π) (y + π)) ∩ (ball y ((2 : ℝ) ^ (k + 1) * t) \ ball y ((2 : ℝ) ^ k * t))
      have hcov' : Ioo (y - π) (y + π) ⊆
          (Ioo (y - π) (y + π) ∩ ball y t) ∪ ⋃ k ∈ Finset.range N, A k := fun s hs ↦ by
        rcases hcov hs with h0 | hk
        · exact Or.inl ⟨hs, h0⟩
        · rcases mem_iUnion₂.mp hk with ⟨k, hkN, hsk⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨k, hkN, hs, hsk⟩)
      have hterm0 : ENNReal.ofReal (2 * π)⁻¹ *
          ∫⁻ s in Ioo (y - π) (y + π) ∩ ball y t,
            ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ ≤
          ENNReal.ofReal π * M := by
        calc ENNReal.ofReal (2 * π)⁻¹ *
              ∫⁻ s in Ioo (y - π) (y + π) ∩ ball y t,
                ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ
            ≤ ENNReal.ofReal (2 * π)⁻¹ *
              ∫⁻ s in Ioo (y - π) (y + π) ∩ ball y t,
                ENNReal.ofReal (π ^ 2 / t) * ‖φ s‖ₑ := by
              refine mul_le_mul_right (setLIntegral_mono_ae'
                (measurableSet_Ioo.inter measurableSet_ball)
                (ae_of_all _ fun s hs ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)) _
              have hsy : |s - y| ≤ π :=
                abs_le.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
              refine (poissonKernel_exp_le_decay ht0 hhalf hsy).trans ?_
              rw [div_le_div_iff₀ (by positivity) ht0]
              nlinarith [sq_nonneg (s - y), Real.pi_pos]
          _ ≤ ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal (π ^ 2 / t) *
                ∫⁻ s in ball y t, ‖φ s‖ₑ) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set inter_subset_right) _) _
          _ ≤ ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal (π ^ 2 / t) *
                (ENNReal.ofReal (2 * t) * M)) :=
              mul_le_mul_right (mul_le_mul_right (hball_avg t le_rfl) _) _
          _ = ENNReal.ofReal π * M := by
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              field_simp [Real.pi_ne_zero, ht0.ne']
      have htermk : ∀ k ∈ Finset.range N,
          ENNReal.ofReal (2 * π)⁻¹ *
            ∫⁻ s in A k,
              ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ ≤
            ENNReal.ofReal (2 * π * (1 / 2 : ℝ) ^ k) * M := fun k _ ↦ by
        have hAk_m : MeasurableSet (A k) :=
          measurableSet_Ioo.inter (measurableSet_ball.diff measurableSet_ball)
        calc ENNReal.ofReal (2 * π)⁻¹ *
              ∫⁻ s in A k,
                ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ
            ≤ ENNReal.ofReal (2 * π)⁻¹ *
              ∫⁻ s in A k,
                ENNReal.ofReal (π ^ 2 / ((4 : ℝ) ^ k * t)) * ‖φ s‖ₑ := by
              refine mul_le_mul_right (setLIntegral_mono_ae' hAk_m
                (ae_of_all _ fun s hs ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)) _
              have hsy : |s - y| ≤ π :=
                abs_le.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
              have hlow : (2 : ℝ) ^ k * t ≤ |s - y| := by
                have hnb := hs.2.2
                rw [mem_ball, Real.dist_eq] at hnb
                exact not_lt.mp hnb
              refine (poissonKernel_exp_le_decay ht0 hhalf hsy).trans ?_
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hsq : (4 : ℝ) ^ k * t ^ 2 ≤ (s - y) ^ 2 := by
                have h2k : ((2 : ℝ) ^ k * t) ^ 2 = (4 : ℝ) ^ k * t ^ 2 := by
                  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
                rw [← h2k]
                exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity)]; exact hlow)
              nlinarith [sq_nonneg t, Real.pi_pos]
          _ ≤ ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal (π ^ 2 / ((4 : ℝ) ^ k * t)) *
                ∫⁻ s in ball y ((2 : ℝ) ^ (k + 1) * t), ‖φ s‖ₑ) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact mul_le_mul_right (mul_le_mul_right
                (lintegral_mono_set (inter_subset_right.trans sdiff_subset)) _) _
          _ ≤ ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal (π ^ 2 / ((4 : ℝ) ^ k * t)) *
                (ENNReal.ofReal (2 * ((2 : ℝ) ^ (k + 1) * t)) * M)) := by
              have hge : t ≤ (2 : ℝ) ^ (k + 1) * t := by
                have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
                nlinarith
              exact mul_le_mul_right (mul_le_mul_right (hball_avg _ hge) _) _
          _ = ENNReal.ofReal (2 * π * (1 / 2 : ℝ) ^ k) * M := by
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
                rw [← mul_pow]; norm_num
              rw [one_div, inv_pow, h4k]
              field_simp [Real.pi_ne_zero, ht0.ne', (by positivity : (2 : ℝ) ^ k ≠ 0)]
              ring
      have hgeom : ∑ k ∈ Finset.range N, (2 * π * (1 / 2 : ℝ) ^ k) ≤ 4 * π := by
        rw [← Finset.mul_sum]
        have hsum : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
          rw [geom_sum_eq (by norm_num)]
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
          have heq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
          linarith
        nlinarith [Real.pi_pos]
      have hbiUnion_le : ∀ (S : Finset ℕ) (g : ℝ → ℝ≥0∞),
          ∫⁻ s in ⋃ k ∈ S, A k, g s ≤ ∑ k ∈ S, ∫⁻ s in A k, g s := by
        intro S g
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
      calc ENNReal.ofReal (2 * π)⁻¹ *
            ∫⁻ s in Ioo (y - π) (y + π),
              ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ
          ≤ ENNReal.ofReal (2 * π)⁻¹ *
            ((∫⁻ s in Ioo (y - π) (y + π) ∩ ball y t,
                ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ) +
              ∑ k ∈ Finset.range N, ∫⁻ s in A k,
                ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ) := by
            refine mul_le_mul_right ?_ _
            refine (lintegral_mono_set hcov').trans ?_
            exact (lintegral_union_le _ _ _).trans (add_le_add_right (hbiUnion_le _ _) _)
        _ = ENNReal.ofReal (2 * π)⁻¹ *
              (∫⁻ s in Ioo (y - π) (y + π) ∩ ball y t,
                ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ) +
              ∑ k ∈ Finset.range N, ENNReal.ofReal (2 * π)⁻¹ *
                ∫⁻ s in A k,
                  ENNReal.ofReal (poissonKernel 0 w (Complex.exp (s * I))) * ‖φ s‖ₑ := by
            rw [mul_add, Finset.mul_sum]
        _ ≤ ENNReal.ofReal π * M +
              ∑ k ∈ Finset.range N, ENNReal.ofReal (2 * π * (1 / 2 : ℝ) ^ k) * M :=
            add_le_add hterm0 (Finset.sum_le_sum htermk)
        _ = (ENNReal.ofReal π +
              ENNReal.ofReal (∑ k ∈ Finset.range N, 2 * π * (1 / 2 : ℝ) ^ k)) * M := by
            rw [← Finset.sum_mul, ← add_mul,
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        _ ≤ ENNReal.ofReal (5 * π) * M := by
            rw [← ENNReal.ofReal_add Real.pi_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity)]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) M
  · simp only [u, hdom, ↓reduceIte, eNorm_zero, zero_le]

/-- **Carleson $H^2$ embedding on the unit disc**: for holomorphic `f, F` on `ball 0 R` (`1 < R`)
with `‖f‖ ≤ 1` on `closedBall 0 1`,
`∫⁻ z in ball 0 1, ofReal (‖F z‖^2 * ‖f' z‖^2 * (-log ‖z‖))`
is bounded by `ofReal (10^10) * ofReal (∫_0^{2π} ‖F(e^{iθ})‖^2 dθ)`. -/
theorem lintegral_ball_norm_sq_mul_norm_deriv_sq_mul_neg_log_le
    {f F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hf1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hF : DifferentiableOn ℂ F (ball 0 R)) :
    ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (‖F z‖ ^ 2 * (‖deriv f z‖ ^ 2 * (-Real.log ‖z‖))) ≤
      ENNReal.ofReal ((10 : ℝ) ^ 10) *
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖F (Complex.exp (θ * I))‖ ^ 2) := by
  let w : ℂ → ℝ := fun z ↦ ‖deriv f z‖ ^ 2 * (-Real.log ‖z‖)
  let ν : Measure (ℝ × ℝ) := discCarlesonMeasure w
  let u : ℝ × ℝ → ℂ := fun p ↦
    if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
      F ((1 - p.2) • Complex.exp (p.1 * I))
    else 0
  let φ : ℝ → ℂ := fun θ ↦
    if θ ∈ Ico (-2 * π) (4 * π) then F (Complex.exp (θ * I)) else 0
  have hcarl : IsCarlesonMeasureWith 36 (volume : Measure ℝ) ν :=
    isCarlesonMeasureWith_norm_deriv_sq_mul_neg_log hR hf hf1
  have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ (1 - p.2) • Complex.exp (p.1 * I)) := by fun_prop
  have hu_meas : Measurable u := by
    have hdom_m : MeasurableSet (Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1) :=
      measurableSet_Ico.prod measurableSet_Ioo
    have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦ F ((1 - p.2) • Complex.exp (p.1 * I)))
        (Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1) := by
      refine hF.continuousOn.comp hmap_cont.continuousOn fun p hp ↦ ?_
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hp.2.2]),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith [hp.2.1, hR]
    have h1 : u = (Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1).piecewise
        (fun p : ℝ × ℝ ↦ F ((1 - p.2) • Complex.exp (p.1 * I))) (fun _ ↦ 0) := by
      ext p; rfl
    rw [h1]
    exact hcont_on.measurable_piecewise continuousOn_const hdom_m
  have hφ_meas : Measurable φ := by
    have hcont_on : ContinuousOn (fun θ : ℝ ↦ F (Complex.exp (θ * I))) (Ico (-2 * π) (4 * π)) := by
      refine hF.continuousOn.comp (by fun_prop) fun θ _ ↦ ?_
      simp [hR]
    have h1 : φ = (Ico (-2 * π) (4 * π)).piecewise
        (fun θ : ℝ ↦ F (Complex.exp (θ * I))) (fun _ ↦ 0) := by
      ext θ; rfl
    rw [h1]
    exact hcont_on.measurable_piecewise continuousOn_const measurableSet_Ico
  -- Identify the ball integral with `∫⁻ q, ‖u q‖ₑ ^ (2 : ℝ) ∂ν`.
  let h_ball : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator
    (fun z ↦ ENNReal.ofReal (‖F z‖ ^ 2 * w z))
  have hh_meas : Measurable h_ball := by
    classical
    have hF_ind : Measurable ((ball (0 : ℂ) 1).piecewise F (fun _ ↦ 0)) :=
      (hF.continuousOn.mono (ball_subset_ball hR.le)).measurable_piecewise continuousOn_const
        isOpen_ball.measurableSet
    have hw_m : Measurable w :=
      ((measurable_deriv f).norm.pow_const 2).mul (Real.measurable_log.comp measurable_norm).neg
    have h_eq : h_ball = (ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal (‖(ball (0 : ℂ) 1).piecewise F (fun _ ↦ 0) z‖ ^ 2 * w z)) := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [h_ball, Set.indicator_of_mem hz, Set.piecewise_eq_of_mem _ _ _ hz]
      · simp [h_ball, Set.indicator_of_notMem hz]
    rw [h_eq]
    exact (ENNReal.measurable_ofReal.comp ((hF_ind.norm.pow_const 2).mul hw_m)).indicator
      isOpen_ball.measurableSet
  have hlhs_eq : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖F z‖ ^ 2 * w z) =
      ∫⁻ q, ‖u q‖ₑ ^ (2 : ℝ) ∂ν := by
    have hdens_m : Measurable (fun p : ℝ × ℝ ↦
        if p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
          ENNReal.ofReal (w ((1 - p.2) • Complex.exp (p.1 * I)) * (1 - p.2))
        else 0) := by
      have hw_m : Measurable w :=
        ((measurable_deriv f).norm.pow_const 2).mul (Real.measurable_log.comp measurable_norm).neg
      have hdom_m : MeasurableSet (Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1) :=
        measurableSet_Ico.prod measurableSet_Ioo
      refine Measurable.ite hdom_m ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp
        ((hw_m.comp hmap_cont.measurable).mul (measurable_const.sub measurable_snd))
    have h1 : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖F z‖ ^ 2 * w z) =
        ∫⁻ z in ball (0 : ℂ) 1, h_ball z :=
      setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
        simp [h_ball, Set.indicator_of_mem hz]
    rw [h1, ← lintegral_discCarleson_eq_setLIntegral_ball hh_meas,
      show ν = discCarlesonMeasure w from rfl, discCarlesonMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ hdens_m (hu_meas.eNorm.pow_const 2)]
    rw [← lintegral_indicator (measurableSet_Ico.prod measurableSet_Ioo)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ Ico (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1
    · have hz_ball : (1 - p.2) • Complex.exp (p.1 * I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hp.2.2]),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith [hp.2.1]
      have hw_nn : 0 ≤ w ((1 - p.2) • Complex.exp (p.1 * I)) := by
        have hnorm_le : ‖(1 - p.2) • Complex.exp (p.1 * I)‖ ≤ 1 :=
          (mem_ball_zero_iff.mp hz_ball).le
        have hnorm_pos : 0 < ‖(1 - p.2) • Complex.exp (p.1 * I)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [hp.2.2]),
            Complex.norm_exp_ofReal_mul_I, mul_one]
          linarith [hp.2.2]
        exact mul_nonneg (sq_nonneg _) (neg_nonneg.mpr (Real.log_nonpos hnorm_pos.le hnorm_le))
      have h1mt : 0 ≤ 1 - p.2 := by linarith [hp.2.2]
      have hsq_enorm : ‖F ((1 - p.2) • Complex.exp (p.1 * I))‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖F ((1 - p.2) • Complex.exp (p.1 * I))‖ ^ 2) := by
        rw [← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two]
      simp only [Set.indicator_of_mem hp, h_ball, Set.indicator_of_mem hz_ball,
        Pi.mul_apply, u, hp.1, hp.2, and_self, ↓reduceIte, hsq_enorm]
      rw [← ENNReal.ofReal_mul h1mt, ← ENNReal.ofReal_mul (mul_nonneg hw_nn h1mt)]
      congr 1; ring
    · have hnot : ¬ (p.1 ∈ Ico (0 : ℝ) (2 * π) ∧ p.2 ∈ Ioo (0 : ℝ) 1) := fun h ↦ hp ⟨h.1, h.2⟩
      simp only [Set.indicator_of_notMem hp, Pi.mul_apply, u, hnot, ↓reduceIte, zero_mul]
  -- Bound the `φ` integral by `3` times the `[0, 2π]` integral.
  have hφ_int : ∫⁻ x : ℝ, ‖φ x‖ₑ ^ (2 : ℝ) =
      3 * ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖F (Complex.exp (θ * I))‖ ^ 2) := by
    have h1 : ∫⁻ x : ℝ, ‖φ x‖ₑ ^ (2 : ℝ) =
        ∫⁻ θ in Ico (-2 * π) (4 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθ : θ ∈ Ico (-2 * π) (4 * π)
      · simp only [Set.indicator_of_mem hθ, φ, hθ, ↓reduceIte]
        rw [← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two]
      · simp only [Set.indicator_of_notMem hθ, φ, hθ, ↓reduceIte, eNorm_zero]
        exact ENNReal.zero_rpow_of_pos (by norm_num)
    rw [h1]
    have hsplit : Ico (-2 * π) (4 * π) =
        Ico (-2 * π) 0 ∪ (Ico 0 (2 * π) ∪ Ico (2 * π) (4 * π)) := by
      ext θ; simp only [mem_Ico, mem_union]; constructor
      · intro ⟨h1, h2⟩
        by_cases h0 : θ < 0
        · exact Or.inl ⟨h1, h0⟩
        · by_cases h2p : θ < 2 * π
          · exact Or.inr (Or.inl ⟨not_lt.mp h0, h2p⟩)
          · exact Or.inr (Or.inr ⟨not_lt.mp h2p, h2⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          constructor <;> linarith [Real.pi_pos]
    have hdisj1 : Disjoint (Ico (-2 * π) (0 : ℝ)) (Ico 0 (2 * π) ∪ Ico (2 * π) (4 * π)) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ by
        rcases hy with h | h <;> linarith [hx.2, h.1, Real.pi_pos]
    have hdisj2 : Disjoint (Ico (0 : ℝ) (2 * π)) (Ico (2 * π) (4 * π)) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ not_lt.mpr hy.1 hx.2
    have hshift : ∀ n : ℤ,
        ∫⁻ θ in Ico ((n : ℝ) * (2 * π)) ((n : ℝ) * (2 * π) + 2 * π),
          ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) =
        ∫⁻ θ in Ico (0 : ℝ) (2 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) := by
      intro n
      set a : ℝ := (n : ℝ) * (2 * π)
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (-a)
      have hpre : (fun θ : ℝ ↦ θ + -a) ⁻¹' Ico (0 : ℝ) (2 * π) = Ico a (a + 2 * π) := by
        ext θ; simp only [mem_preimage, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
          constructor <;> linarith
      have hsh := hmp.setLIntegral_comp_preimage_emb
        (Homeomorph.addRight (-a)).measurableEmbedding
        (fun θ : ℝ ↦ ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2)) (Ico (0 : ℝ) (2 * π))
      rw [hpre] at hsh
      rw [← hsh]
      refine setLIntegral_congr_fun measurableSet_Ico fun θ _ ↦ ?_
      have hexp : Complex.exp (((θ + -a : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
        have harg : (((θ + -a : ℝ) : ℂ) * I) = (θ : ℂ) * I + (-n : ℤ) * (2 * π * I) := by
          simp only [a, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
            Complex.ofReal_intCast, Complex.ofReal_ofNat, Int.cast_neg]
          ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp]
    have hcontF : ContinuousOn (fun θ : ℝ ↦ ‖F (Complex.exp (θ * I))‖ ^ 2) (Icc 0 (2 * π)) := by
      refine ((hF.continuousOn.comp (by fun_prop) fun θ _ ↦ ?_).norm).pow 2
      simp [hR]
    have hint_eq : ∫⁻ θ in Ico (0 : ℝ) (2 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖F (Complex.exp (θ * I))‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by positivity),
        ofReal_integral_eq_lintegral_ofReal (hcontF.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ ↦ sq_nonneg _),
        setLIntegral_congr Ico_ae_eq_Ioc]
    rw [hsplit, lintegral_union (measurableSet_Ico.union measurableSet_Ico) hdisj1,
      lintegral_union measurableSet_Ico hdisj2]
    have hs1 : ∫⁻ θ in Ico (-2 * π) 0, ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) =
        ∫⁻ θ in Ico (0 : ℝ) (2 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) := by
      simpa [show ((-1 : ℤ) : ℝ) * (2 * π) = -2 * π by norm_num,
        show -2 * π + 2 * π = (0 : ℝ) by ring] using hshift (-1)
    have hs2 : ∫⁻ θ in Ico (2 * π) (4 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) =
        ∫⁻ θ in Ico (0 : ℝ) (2 * π), ENNReal.ofReal (‖F (Complex.exp (θ * I))‖ ^ 2) := by
      simpa [show ((1 : ℤ) : ℝ) * (2 * π) = 2 * π by norm_num,
        show 2 * π + 2 * π = 4 * π by ring] using hshift 1
    rw [hs1, hs2, hint_eq]
    ring
  -- Chain Carleson embedding, Poisson majorization, and Hardy–Littlewood strong-type (2, 2).
  have hD : IsDoublingMeasureWith 2 (volume : Measure ℝ) :=
    isDoublingMeasureWith_two_volume_real
  have hM2 : ∫⁻ x : ℝ, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 *
        ∫⁻ x : ℝ, ‖φ x‖ₑ ^ (2 : ℝ) := by
    rw [← TauCeti.uncenteredMaximalFunction_enorm]
    exact hD.lintegral_rpow_uncenteredMaximalFunction_ennreal_le hφ_meas.eNorm.aemeasurable
      (by norm_num)
  calc ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖F z‖ ^ 2 * w z)
      = ∫⁻ q, ‖u q‖ₑ ^ (2 : ℝ) ∂ν := hlhs_eq
    _ ≤ (36 : ℝ≥0) * (2 : ℝ≥0∞) ^ 6 *
          ∫⁻ x : ℝ, nontangentialMaximalFunction 1 u x ^ (2 : ℝ) :=
        lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one
          hD hcarl hu_meas.eNorm.aemeasurable (by norm_num)
    _ ≤ (36 : ℝ≥0) * (2 : ℝ≥0∞) ^ 6 *
          ∫⁻ x : ℝ, (ENNReal.ofReal (5 * π) *
            TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x) ^ (2 : ℝ) :=
        mul_le_mul_right (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
          (nontangentialMaximalFunction_holo_le hR hF x) (by norm_num)) _
    _ = (36 : ℝ≥0) * (2 : ℝ≥0∞) ^ 6 * (ENNReal.ofReal (5 * π) ^ (2 : ℝ) *
          ∫⁻ x : ℝ, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x ^ (2 : ℝ)) := by
        have hpow : (fun x : ℝ ↦ (ENNReal.ofReal (5 * π) *
            TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x) ^ (2 : ℝ)) =
            fun x : ℝ ↦ ENNReal.ofReal (5 * π) ^ (2 : ℝ) *
              TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) φ x ^ (2 : ℝ) := by
          ext x; exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        rw [hpow, lintegral_const_mul _
          ((TauCeti.measurable_uncenteredMaximalFunction _ _).pow_const _)]
    _ ≤ (36 : ℝ≥0) * (2 : ℝ≥0∞) ^ 6 * (ENNReal.ofReal (5 * π) ^ (2 : ℝ) *
          (ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 *
            ∫⁻ x : ℝ, ‖φ x‖ₑ ^ (2 : ℝ))) :=
        mul_le_mul_right (mul_le_mul_right hM2 _) _
    _ = ((36 : ℝ≥0) * (2 : ℝ≥0∞) ^ 6 * ENNReal.ofReal (5 * π) ^ (2 : ℝ) *
          ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 * 3) *
          ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖F (Complex.exp (θ * I))‖ ^ 2) := by
        rw [hφ_int]; ring
    _ ≤ ENNReal.ofReal ((10 : ℝ) ^ 10) *
          ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), ‖F (Complex.exp (θ * I))‖ ^ 2) := by
        refine mul_le_mul_left ?_ _
        have h5pi : ENNReal.ofReal (5 * π) ^ (2 : ℝ) = ENNReal.ofReal ((5 * π) ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 5 * π)
            (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
        have hconst : (36 : ℝ≥0) * (2 : ℝ≥0∞) ^ 6 * ENNReal.ofReal (5 * π) ^ (2 : ℝ) *
            ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 * 3 =
            ENNReal.ofReal (36 * 64 * (5 * π) ^ 2 * 8 * 64 * 3) := by
          rw [h5pi,
            show ((36 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 36 by norm_num,
            show (2 : ℝ≥0∞) ^ 6 = ENNReal.ofReal 64 by norm_num,
            show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
            show 2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1) = (8 : ℝ) by norm_num,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
        rw [hconst]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_lt_four, Real.pi_pos])


end CoronaWolff

end Complex
