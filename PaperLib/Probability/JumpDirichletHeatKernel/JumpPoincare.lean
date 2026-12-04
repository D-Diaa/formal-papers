module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTentCutoff
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Local Jump Kernel Lower Bounds and Weighted Nonlocal Poincaré Inequality

This module proves the local lower bound for admissible stable-like jump kernels and the
scale-adapted weighted nonlocal Poincaré inequality on Euclidean balls for the concave tent
cutoff `ProbabilityTheory.tentCutoff` across all tempering exponents $\beta \in [0, \infty]$
and all radii $r > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Local Jump Kernel Lower Bound and Weighted Nonlocal Poincaré Inequality -/

section WeightedPoincare

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Uniform local lower bound on an admissible stable-like jump kernel: there exists $c_J > 0$
such that $c_J \|x - y\|^{-d - \alpha} \le J(x, y)$ whenever $0 < \|x - y\| \le 1$, and globally
for all $x \neq y$ when $\beta = 0$. -/
theorem exists_jumpKernel_lower_local (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ c_J > 0,
      (∀ x y : EuclideanSpace ℝ (Fin d), 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 →
        c_J * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y) ∧
      (β = 0 → ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
        c_J * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y) := by
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hL₂ : 0 < L₂ := hψ.L₂_pos
  let M_ψ : ℝ := max 1 (L₂ * Real.exp γ₂)
  have hM_ψ : 0 < M_ψ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c_J : ℝ := (L₃ * M_ψ)⁻¹
  have hc_J : 0 < c_J := by positivity
  refine ⟨c_J, hc_J, fun x y hpos hle1 ↦ ?_, fun hβ x y hne ↦ ?_⟩
  · have hlb := (stableLikeJumpKernel_bounds hψ.hasTemperingProfile hκ x y).1
    have hrad : stableLikeRadialProfile β d α ψ ‖x - y‖ = ‖x - y‖ ^ (-(d : ℝ) - α) := by
      by_cases htop : β = ⊤
      · subst htop; exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hpos, hle1⟩
      · rw [stableLikeRadialProfile_of_ne_top_of_pos htop d α ψ hpos,
          hψ.eq_one_of_mem_Ioc ⟨hpos, hle1⟩, inv_one, mul_one]
    rw [hrad] at hlb
    have hc_le : c_J ≤ L₃⁻¹ := by
      dsimp only [c_J]
      rw [mul_inv]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hL₃.le)
        (inv_le_one_of_one_le₀ (le_max_left _ _))
    exact (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hpos.le _)).trans hlb
  · subst hβ
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlb := (stableLikeJumpKernel_bounds hψ.hasTemperingProfile hκ x y).1
    rw [stableLikeRadialProfile_of_ne_top_of_pos ENNReal.zero_ne_top d α ψ hpos] at hlb
    have hψ_le : ψ ‖x - y‖ ≤ M_ψ := by
      by_cases h1 : ‖x - y‖ ≤ 1
      · rw [hψ.eq_one_of_mem_Ioc ⟨hpos, h1⟩]; exact le_max_left _ _
      · push Not at h1
        have hb := (hψ.bounds_of_ne_top ENNReal.zero_ne_top h1).2
        rw [ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hb
        exact hb.trans (le_max_right _ _)
    have hψ_pos : 0 < ψ ‖x - y‖ := hψ.pos_of_pos hpos
    have hinv_le : M_ψ⁻¹ ≤ (ψ ‖x - y‖)⁻¹ := inv_anti₀ hψ_pos hψ_le
    calc c_J * ‖x - y‖ ^ (-(d : ℝ) - α)
        = L₃⁻¹ * (‖x - y‖ ^ (-(d : ℝ) - α) * M_ψ⁻¹) := by dsimp only [c_J]; rw [mul_inv]; ring
      _ ≤ L₃⁻¹ * (‖x - y‖ ^ (-(d : ℝ) - α) * (ψ ‖x - y‖)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hpos.le _))
            (inv_nonneg.mpr hL₃.le)
      _ ≤ stableLikeJumpKernel 0 α ψ κ x y := hlb

/-- Change-of-variables invariance for step-$j$ segment increments of an integrable nonnegative
function $F : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$: for $k \ge 1$ and $j$,
$\iint F(x + \frac{j}{k}(y - x), x + \frac{j+1}{k}(y - x))\,\mathrm{d}y\,\mathrm{d}x =
k^d \iint F(u, w)\,\mathrm{d}w\,\mathrm{d}u$. -/
private lemma double_integral_segment_step {F : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_int : Integrable (Function.uncurry F) (volume.prod volume))
    {k : ℕ} (hk : 0 < k) (j : ℕ) :
    ∫ x, ∫ y, F (x + ((j : ℝ) / (k : ℝ)) • (y - x))
        (x + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (y - x)) =
      (k : ℝ) ^ d * ∫ u, ∫ w, F u w := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hstep1 : ∀ x,
      ∫ y, F (x + ((j : ℝ) / (k : ℝ)) • (y - x))
          (x + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (y - x)) =
        (k : ℝ) ^ d * ∫ h, F (x + (j : ℝ) • h) (x + (j : ℝ) • h + h) := fun x ↦ by
    have hshift := integral_add_left_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun y ↦ F (x + ((j : ℝ) / (k : ℝ)) • (y - x))
        (x + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (y - x))) x
    rw [← hshift]
    have hsimp : (fun z ↦ F (x + ((j : ℝ) / (k : ℝ)) • (x + z - x))
          (x + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (x + z - x))) =
        fun z ↦ F (x + ((j : ℝ) / (k : ℝ)) • z)
          (x + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • z) := by
      ext z; rw [add_sub_cancel_left]
    rw [hsimp]
    have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ F (x + ((j : ℝ) / (k : ℝ)) • z)
        (x + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • z)) (k : ℝ) (hR := hk_pos.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsc
    have harg : (fun h ↦ F (x + ((j : ℝ) / (k : ℝ)) • ((k : ℝ) • h))
          (x + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • ((k : ℝ) • h))) =
        fun h ↦ F (x + (j : ℝ) • h) (x + (j : ℝ) • h + h) := by
      ext h
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ hk_pos.ne', div_mul_cancel₀ _ hk_pos.ne',
        Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
    rw [harg] at hsc
    have hkd_ne : (k : ℝ) ^ d ≠ 0 := (pow_pos hk_pos d).ne'
    rw [hsc]; field_simp [hkd_ne]
  simp_rw [hstep1, integral_const_mul]
  congr 1
  -- Show `(x, h) ↦ F (x + j • h) (x + j • h + h)` is integrable on `volume.prod volume`
  -- by pulling back along the measure-preserving shear `(x, h) ↦ (x + j • h, x + j • h + h)`.
  let Φ_mp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (p.1 + (j : ℝ) • p.2, p.1 + (j : ℝ) • p.2 + p.2)
  have hΦ_meas : Measurable Φ_mp :=
    (continuous_fst.add ((continuous_const (y := (j : ℝ))).smul continuous_snd)).prodMk
      ((continuous_fst.add ((continuous_const (y := (j : ℝ))).smul continuous_snd)).add
        continuous_snd)
      |>.measurable
  -- Check measure preservation of `Φ_mp` via Tonelli on measurable sets.
  have hmp_Φ : MeasurePreserving Φ_mp (volume.prod volume) (volume.prod volume) := by
    refine ⟨hΦ_meas, ?_⟩
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hΦ_meas hs]
    have h1 : (volume.prod volume) (Φ_mp ⁻¹' s) =
        ∫⁻ p, s.indicator 1 (Φ_mp p) ∂(volume.prod volume) := by
      rw [← setLIntegral_one, ← lintegral_indicator (hΦ_meas hs)]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : Φ_mp p ∈ s
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Φ_mp ⁻¹' s from hp)]; rfl
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ Φ_mp ⁻¹' s from hp)]
    have hmeas_comp : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          s.indicator (1 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
            (Φ_mp p)) :=
      (measurable_one.indicator hs).comp hΦ_meas
    rw [h1, lintegral_prod_symm _ hmeas_comp.aemeasurable]
    have hinner_x : ∀ h, ∫⁻ x, s.indicator 1 (Φ_mp (x, h)) =
        ∫⁻ u, s.indicator 1 (u, u + h) := fun h ↦
      lintegral_add_right_eq_self (fun u ↦ s.indicator 1 (u, u + h)) ((j : ℝ) • h)
    simp_rw [hinner_x]
    have hmeas_uh : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          s.indicator (1 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
            (p.2, p.2 + p.1)) :=
      (measurable_one.indicator hs).comp
        (continuous_snd.prodMk (continuous_snd.add continuous_fst)).measurable
    rw [lintegral_lintegral_swap hmeas_uh.aemeasurable]
    have hinner_h : ∀ u, ∫⁻ h, s.indicator 1 (u, u + h) = ∫⁻ w, s.indicator 1 (u, w) := fun u ↦
      lintegral_add_left_eq_self (fun w ↦ s.indicator 1 (u, w)) u
    simp_rw [hinner_h]
    rw [← lintegral_prod _ (measurable_one.indicator hs).aemeasurable, lintegral_indicator hs]
    simpa only [Pi.one_apply] using setLIntegral_one s
  have hcomp_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      F (p.1 + (j : ℝ) • p.2) (p.1 + (j : ℝ) • p.2 + p.2)) (volume.prod volume) :=
    hmp_Φ.integrable_comp_of_integrable hF_int
  rw [integral_integral_swap hcomp_int]
  have hshift_x : ∀ h, ∫ x, F (x + (j : ℝ) • h) (x + (j : ℝ) • h + h) = ∫ u, F u (u + h) :=
    fun h ↦ integral_add_right_eq_self (fun u ↦ F u (u + h)) ((j : ℝ) • h)
  simp_rw [hshift_x]
  -- Swap `∫ h, ∫ u, F u (u + h)` back to `∫ u, ∫ h, F u (u + h)` using measure-preserving shear
  let Ψ_uh : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (p.2, p.2 + p.1)
  have hmp_uh : MeasurePreserving Ψ_uh (volume.prod volume) (volume.prod volume) := by
    have hmeas : Measurable Ψ_uh :=
      (continuous_snd.prodMk (continuous_snd.add continuous_fst)).measurable
    refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hmeas hs]
    have h1 : (volume.prod volume) (Ψ_uh ⁻¹' s) =
        ∫⁻ p, s.indicator 1 (Ψ_uh p) ∂(volume.prod volume) := by
      rw [← setLIntegral_one, ← lintegral_indicator (hmeas hs)]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : Ψ_uh p ∈ s
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Ψ_uh ⁻¹' s from hp)]; rfl
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ Ψ_uh ⁻¹' s from hp)]
    have hmeas_comp : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          s.indicator (1 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
            (Ψ_uh p)) :=
      (measurable_one.indicator hs).comp hmeas
    rw [h1, lintegral_prod_symm _ hmeas_comp.aemeasurable]
    dsimp only [Ψ_uh]
    have hinner : ∀ u, ∫⁻ h, s.indicator 1 (u, u + h) = ∫⁻ w, s.indicator 1 (u, w) := fun u ↦
      lintegral_add_left_eq_self (fun w ↦ s.indicator 1 (u, w)) u
    simp_rw [hinner]
    rw [← lintegral_prod _ (measurable_one.indicator hs).aemeasurable, lintegral_indicator hs]
    simpa only [Pi.one_apply] using setLIntegral_one s
  have huh_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      F p.2 (p.2 + p.1)) (volume.prod volume) :=
    hmp_uh.integrable_comp_of_integrable hF_int
  rw [integral_integral_swap huh_int]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  exact integral_add_left_eq_self (fun w ↦ F u w) u

/-- Pointwise bound on $\min(\varphi(x), \varphi(y))^2 (v(x) - v(y))^2$ on $B(y_0, r)$. -/
private lemma min_tentCutoff_sq_diff_le {r : ℝ} (hr : 0 < r)
    (y₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {M_v : ℝ} (hMv : ∀ x ∈ Metric.ball y₀ r, |v x| ≤ M_v)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball y₀ r) (hy : y ∈ Metric.ball y₀ r) :
    min (tentCutoff y₀ r x) (tentCutoff y₀ r y) ^ 2 * (v x - v y) ^ 2 ≤ (2 * M_v) ^ 2 := by
  have h1 : min (tentCutoff y₀ r x) (tentCutoff y₀ r y) ≤ 1 :=
    (min_le_left _ _).trans (tentCutoff_le_one y₀ hr x)
  have h0 : 0 ≤ min (tentCutoff y₀ r x) (tentCutoff y₀ r y) :=
    le_min (tentCutoff_nonneg y₀ r x) (tentCutoff_nonneg y₀ r y)
  have hdiff : |v x - v y| ≤ 2 * M_v := (abs_sub _ _).trans (by linarith [hMv x hx, hMv y hy])
  have hsq1 : min (tentCutoff y₀ r x) (tentCutoff y₀ r y) ^ 2 ≤ 1 := by nlinarith
  have hsq2 : (v x - v y) ^ 2 ≤ (2 * M_v) ^ 2 := by
    rw [← sq_abs (v x - v y)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  nlinarith [sq_nonneg (v x - v y)]

/-- Integrability of $\min(\varphi(x), \varphi(y))^2 (v(x) - v(y))^2$ on $B(y_0, r)^2$. -/
private lemma integrableOn_min_tentCutoff_sq {r : ℝ} (hr : 0 < r)
    (y₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M_v : ℝ} (hMv : ∀ x ∈ Metric.ball y₀ r, |v x| ≤ M_v) :
    IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        min (tentCutoff y₀ r z.1) (tentCutoff y₀ r z.2) ^ 2 * (v z.1 - v z.2) ^ 2)
      (Metric.ball y₀ r ×ˢ Metric.ball y₀ r) (volume.prod volume) := by
  have hφ_cont : Continuous (tentCutoff y₀ r) := (lipschitzWith_tentCutoff y₀ hr).continuous
  have hB_fin : volume (Metric.ball y₀ r) < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hfin2 : (volume.prod volume) (Metric.ball y₀ r ×ˢ Metric.ball y₀ r) < ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hB_fin hB_fin
  refine (integrableOn_const hfin2.ne (C := (2 * M_v) ^ 2)).mono' ?_ ?_
  · exact ((((hφ_cont.comp continuous_fst).min
      (hφ_cont.comp continuous_snd)).measurable.pow_const 2).mul
      (((hv.comp measurable_fst).sub
        (hv.comp measurable_snd)).pow_const 2)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun z hz ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact min_tentCutoff_sq_diff_le hr y₀ hMv hz.1 hz.2

/-- Step 1 of the weighted Poincaré inequality: the $\rho$-variance of $v$ on $B(y_0, r)$ is
bounded by $(2 M_\varphi^2)^{-1} \iint_{H \times H} \min(\varphi(x), \varphi(y))^2
(v(x) - v(y))^2\,\mathrm{d}x\,\mathrm{d}y$ where $H = B(y_0, r/2)$. -/
private lemma variance_le_min_tentCutoff {r : ℝ} (hr : 0 < r)
    (y₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M_v : ℝ} (hMv : ∀ x ∈ Metric.ball y₀ r, |v x| ≤ M_v) :
    let B := Metric.ball y₀ r
    let H := Metric.ball y₀ (r / 2)
    let φ := tentCutoff y₀ r
    let M_φ := ∫ x in B, φ x ^ 2
    let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x ^ 2 / M_φ
    let vbar : ℝ := ∫ x in B, ρ x * v x
    ∫ x in B, ρ x * (v x - vbar) ^ 2 ≤
      (1 / (2 * M_φ ^ 2)) * ∫ z in H ×ˢ H,
        min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 ∂(volume.prod volume) := by
  intro B H φ M_φ ρ vbar
  have hCφ : 0 < tentCutoffMass d := tentCutoffMass_pos d
  have hMφ_eq : M_φ = tentCutoffMass d * r ^ d := integral_tentCutoff_sq_ball y₀ hr
  have hMφ_pos : 0 < M_φ := by rw [hMφ_eq]; positivity
  have hφ_cont : Continuous φ := (lipschitzWith_tentCutoff y₀ hr).continuous
  have hB_fin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hH_sub : H ⊆ B := Metric.ball_subset_ball (by linarith)
  have hH_fin : volume H < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hφ_out_H : ∀ x ∉ H, φ x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    exact tentCutoff_eq_zero_of_ge y₀ hr hx
  have hφ2_int : IntegrableOn (fun x ↦ φ x ^ 2) B volume :=
    (integrableOn_const hB_fin.ne (C := (1 : ℝ))).mono' (hφ_cont.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := tentCutoff_le_one y₀ hr x; have h0 := tentCutoff_nonneg y₀ r x
        nlinarith)
  have hρ_int : IntegrableOn ρ B volume := hφ2_int.div_const M_φ
  have hρ_mass : ∫ x in B, ρ x = 1 := by
    dsimp only [ρ]; rw [integral_div, div_self hMφ_pos.ne']
  have hρv_int : IntegrableOn (fun x ↦ ρ x * v x) B volume :=
    (hρ_int.const_mul M_v).mono' (hρ_int.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hMφ_pos.le)]
        calc ρ x * |v x| ≤ ρ x * M_v :=
              mul_le_mul_of_nonneg_left (hMv x hx) (div_nonneg (sq_nonneg _) hMφ_pos.le)
          _ = M_v * ρ x := mul_comm _ _)
  have hρv2_int : IntegrableOn (fun x ↦ ρ x * v x ^ 2) B volume :=
    (hρ_int.const_mul (M_v ^ 2)).mono'
      (hρ_int.aestronglyMeasurable.mul (hv.pow_const 2).aestronglyMeasurable)
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hMφ_pos.le),
          abs_of_nonneg (sq_nonneg _)]
        have hsq : v x ^ 2 ≤ M_v ^ 2 := by
          rw [← sq_abs (v x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hMv x hx) 2
        calc ρ x * v x ^ 2 ≤ ρ x * M_v ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (div_nonneg (sq_nonneg _) hMφ_pos.le)
          _ = M_v ^ 2 * ρ x := mul_comm _ _)
  have hrhs_in : ∀ x ∈ B, ∫ y in B, ρ x * ρ y * (v x - v y) ^ 2 =
      ρ x * v x ^ 2 - 2 * vbar * (ρ x * v x) + ρ x * (∫ y in B, ρ y * v y ^ 2) := fun x _ ↦ by
    have hfac : (fun y ↦ ρ x * ρ y * (v x - v y) ^ 2) =
        fun y ↦ ((ρ x * v x ^ 2) * ρ y - (2 * ρ x * v x) * (ρ y * v y)) +
          ρ x * (ρ y * v y ^ 2) := by ext y; ring
    have ht1 : IntegrableOn (fun y ↦ (ρ x * v x ^ 2) * ρ y) B volume :=
      hρ_int.const_mul (ρ x * v x ^ 2)
    have ht2 : IntegrableOn (fun y ↦ (2 * ρ x * v x) * (ρ y * v y)) B volume :=
      hρv_int.const_mul (2 * ρ x * v x)
    have ht12 : IntegrableOn
        (fun y ↦ (ρ x * v x ^ 2) * ρ y - (2 * ρ x * v x) * (ρ y * v y)) B volume := ht1.sub ht2
    have ht3 : IntegrableOn (fun y ↦ ρ x * (ρ y * v y ^ 2)) B volume :=
      hρv2_int.const_mul (ρ x)
    rw [hfac, integral_add ht12 ht3, integral_sub ht1 ht2,
      integral_const_mul, integral_const_mul, integral_const_mul, hρ_mass, mul_one]
    dsimp only [vbar]; ring
  have hvar_eq : ∫ x in B, ρ x * (v x - vbar) ^ 2 =
      (1 / 2 : ℝ) * ∫ x in B, ∫ y in B, ρ x * ρ y * (v x - v y) ^ 2 := by
    have h2v : IntegrableOn (fun x ↦ (2 * vbar) * (ρ x * v x)) B volume :=
      hρv_int.const_mul (2 * vbar)
    have hsub1 : IntegrableOn (fun x ↦ ρ x * v x ^ 2 - (2 * vbar) * (ρ x * v x)) B volume :=
      hρv2_int.sub h2v
    have hlhs : ∫ x in B, ρ x * (v x - vbar) ^ 2 = (∫ x in B, ρ x * v x ^ 2) - vbar ^ 2 := by
      have hfac : (fun x ↦ ρ x * (v x - vbar) ^ 2) =
          fun x ↦ (ρ x * v x ^ 2 - (2 * vbar) * (ρ x * v x)) + vbar ^ 2 * ρ x := by ext x; ring
      have hvb : IntegrableOn (fun x ↦ vbar ^ 2 * ρ x) B volume := hρ_int.const_mul (vbar ^ 2)
      rw [hfac, integral_add hsub1 hvb, integral_sub hρv2_int h2v, integral_const_mul,
        integral_const_mul, hρ_mass, mul_one]
      dsimp only [vbar]; ring
    have hmul1 : IntegrableOn (fun x ↦ ρ x * ∫ y in B, ρ y * v y ^ 2) B volume :=
      hρ_int.mul_const _
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hrhs_in,
      integral_add hsub1 hmul1, integral_sub hρv2_int h2v, integral_const_mul, integral_mul_const,
      hρ_mass, one_mul, hlhs]
    dsimp only [vbar]; ring
  have hmin_int_prod := integrableOn_min_tentCutoff_sq hr y₀ hv hMv
  rw [hvar_eq]
  have hB_to_H : ∫ x in B, ∫ y in B, ρ x * ρ y * (v x - v y) ^ 2 =
      ∫ x in H, ∫ y in H, ρ x * ρ y * (v x - v y) ^ 2 := by
    have hinner : ∀ x, ∫ y in B, ρ x * ρ y * (v x - v y) ^ 2 =
        ∫ y in H, ρ x * ρ y * (v x - v y) ^ 2 := fun x ↦ by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Metric.isOpen_ball.nullMeasurableSet
        hH_sub (ae_of_all _ fun y hy ↦ ?_)
      dsimp only [ρ]; rw [hφ_out_H y hy.2, zero_pow two_ne_zero, zero_div, mul_zero, zero_mul]
    simp_rw [hinner]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Metric.isOpen_ball.nullMeasurableSet
      hH_sub (ae_of_all _ fun x hx ↦ ?_)
    have h0 : ∀ y, ρ x * ρ y * (v x - v y) ^ 2 = 0 := fun y ↦ by
      dsimp only [ρ]; rw [hφ_out_H x hx.2, zero_pow two_ne_zero, zero_div, zero_mul, zero_mul]
    simp_rw [h0, integral_zero]
  rw [hB_to_H]
  have hprod_eq : ∫ z in H ×ˢ H, min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2
        ∂(volume.prod volume) =
      ∫ x in H, ∫ y in H, min (φ x) (φ y) ^ 2 * (v x - v y) ^ 2 :=
    setIntegral_prod _ (hmin_int_prod.mono_set (Set.prod_mono hH_sub hH_sub))
  rw [hprod_eq, ← integral_const_mul, ← integral_const_mul]
  have hfactor : ∀ x ∈ H, (1 / 2 : ℝ) * ∫ y in H, ρ x * ρ y * (v x - v y) ^ 2 ≤
      (1 / (2 * M_φ ^ 2)) * ∫ y in H, min (φ x) (φ y) ^ 2 * (v x - v y) ^ 2 := fun x hx ↦ by
    rw [← integral_const_mul, ← integral_const_mul]
    have hi1 : IntegrableOn (fun y ↦ (1 / 2 : ℝ) * (ρ x * ρ y * (v x - v y) ^ 2)) H volume := by
      refine (integrableOn_const hH_fin.ne
        (C := (1 / 2 : ℝ) * (M_φ⁻¹ * M_φ⁻¹ * (2 * M_v) ^ 2))).mono' ?_ ?_
      · exact (measurable_const.mul ((measurable_const.mul
          ((hφ_cont.measurable.pow_const 2).div_const M_φ)).mul
          ((measurable_const.sub hv).pow_const 2))).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
        have hρx : ρ x ≤ M_φ⁻¹ := by
          dsimp only [ρ]; rw [div_eq_mul_inv]
          have h1 := tentCutoff_le_one y₀ hr x; have h0 := tentCutoff_nonneg y₀ r x
          exact mul_le_of_le_one_left (inv_nonneg.mpr hMφ_pos.le) (by nlinarith)
        have hρy : ρ y ≤ M_φ⁻¹ := by
          dsimp only [ρ]; rw [div_eq_mul_inv]
          have h1 := tentCutoff_le_one y₀ hr y; have h0 := tentCutoff_nonneg y₀ r y
          exact mul_le_of_le_one_left (inv_nonneg.mpr hMφ_pos.le) (by nlinarith)
        have hdv : (v x - v y) ^ 2 ≤ (2 * M_v) ^ 2 := by
          rw [← sq_abs (v x - v y)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (by linarith [hMv x (hH_sub hx), hMv y (hH_sub hy)])) 2
        rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul (mul_le_mul hρx hρy (by positivity) (inv_nonneg.mpr hMφ_pos.le))
          hdv (sq_nonneg _) (by positivity)
    have hi2 : IntegrableOn (fun y ↦ (1 / (2 * M_φ ^ 2)) *
        (min (φ x) (φ y) ^ 2 * (v x - v y) ^ 2)) H volume := by
      refine (integrableOn_const hH_fin.ne (C := (1 / (2 * M_φ ^ 2)) * (2 * M_v) ^ 2)).mono' ?_ ?_
      · exact (measurable_const.mul (((measurable_const.min hφ_cont.measurable).pow_const 2).mul
          ((measurable_const.sub hv).pow_const 2))).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (min_tentCutoff_sq_diff_le hr y₀ hMv (hH_sub hx) (hH_sub hy)) (by positivity)
    refine setIntegral_mono_on hi1 hi2 Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
    have hφ2_le : φ x ^ 2 * φ y ^ 2 ≤ min (φ x) (φ y) ^ 2 := by
      have hx0 := tentCutoff_nonneg y₀ r x; have hx1 := tentCutoff_le_one y₀ hr x
      have hy0 := tentCutoff_nonneg y₀ r y; have hy1 := tentCutoff_le_one y₀ hr y
      have hx2 : φ x ^ 2 ≤ 1 := by nlinarith
      have hy2 : φ y ^ 2 ≤ 1 := by nlinarith
      rcases le_total (φ x) (φ y) with hxy | hyx
      · rw [min_eq_left hxy]; nlinarith [sq_nonneg (φ x), hy2]
      · rw [min_eq_right hyx]; nlinarith [sq_nonneg (φ y), hx2]
    have h1 : (1 / 2 : ℝ) * (ρ x * ρ y * (v x - v y) ^ 2) =
        (1 / (2 * M_φ ^ 2)) * ((φ x ^ 2 * φ y ^ 2) * (v x - v y) ^ 2) := by
      dsimp only [ρ]; field_simp [hMφ_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hφ2_le (sq_nonneg _)) (by positivity)
  have hleft_int : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * ∫ y in H, ρ x * ρ y * (v x - v y) ^ 2)
      H volume := by
    have h1 : IntegrableOn (fun x ↦ ∫ y in B, ρ x * ρ y * (v x - v y) ^ 2) B volume :=
      ((hρv2_int.sub (hρv_int.const_mul _)).add (hρ_int.mul_const _)).congr_fun
        (fun x hx ↦ (hrhs_in x hx).symm) Metric.isOpen_ball.measurableSet
    have heq_H : ∀ x ∈ H, ∫ y in H, ρ x * ρ y * (v x - v y) ^ 2 =
        ∫ y in B, ρ x * ρ y * (v x - v y) ^ 2 := fun x _ ↦
      (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Metric.isOpen_ball.nullMeasurableSet hH_sub
        (ae_of_all _ fun y hy ↦ by
          dsimp only [ρ]
          rw [hφ_out_H y hy.2, zero_pow two_ne_zero, zero_div, mul_zero, zero_mul])).symm
    exact ((h1.mono_set hH_sub).congr_fun (fun x hx ↦ (heq_H x hx).symm)
      Metric.isOpen_ball.measurableSet).const_mul _
  have hright_int : IntegrableOn (fun x ↦ (1 / (2 * M_φ ^ 2)) *
      ∫ y in H, min (φ x) (φ y) ^ 2 * (v x - v y) ^ 2) H volume := by
    have hHH := hmin_int_prod.mono_set (Set.prod_mono hH_sub hH_sub)
    rw [IntegrableOn, ← Measure.prod_restrict] at hHH
    exact hHH.integral_prod_left.const_mul _
  exact setIntegral_mono_on hleft_int hright_int Metric.isOpen_ball.measurableSet hfactor

/-- Local regime ($\beta = 0$ or $r \le 1$) of the weighted nonlocal Poincaré inequality. -/
private lemma poincare_local_case (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {c_J : ℝ} (hc_J : 0 < c_J)
    (hJ_loc : ∀ x y : EuclideanSpace ℝ (Fin d), 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 →
      c_J * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y)
    (hJ_zero : β = 0 → ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      c_J * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y)
    {C_P : ℝ} (hC_P_left : 1 / (2 * tentCutoffMass d * c_J) ≤ C_P)
    {r : ℝ} (hr : 0 < r) (hcase : β = 0 ∨ r ≤ 1)
    (y₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M_v : ℝ} (hMv : ∀ x ∈ Metric.ball y₀ r, |v x| ≤ M_v) :
    let M_φ := ∫ x in Metric.ball y₀ r, tentCutoff y₀ r x ^ 2
    ENNReal.ofReal (∫ x in Metric.ball y₀ r,
      (tentCutoff y₀ r x ^ 2 / M_φ) *
        (v x - ∫ z in Metric.ball y₀ r, (tentCutoff y₀ r z ^ 2 / M_φ) * v z) ^ 2) ≤
      ENNReal.ofReal (C_P * stableLikeScale β α r / M_φ) *
        ∫⁻ z in Metric.ball y₀ r ×ˢ Metric.ball y₀ r,
          ENNReal.ofReal (min (tentCutoff y₀ r z.1) (tentCutoff y₀ r z.2) ^ 2 *
            (v z.1 - v z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2)
          ∂(volume.prod volume) := by
  intro M_φ
  let B := Metric.ball y₀ r
  let φ := tentCutoff y₀ r
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x ^ 2 / M_φ
  let vbar : ℝ := ∫ x in B, ρ x * v x
  let H : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ (r / 2)
  have hH_sub : H ⊆ B := Metric.ball_subset_ball (by linarith)
  have hCφ : 0 < tentCutoffMass d := tentCutoffMass_pos d
  have hMφ_eq : M_φ = tentCutoffMass d * r ^ d := integral_tentCutoff_sq_ball y₀ hr
  have hMφ_pos : 0 < M_φ := by rw [hMφ_eq]; positivity
  have hvar_le_min := variance_le_min_tentCutoff hr y₀ hv hMv
  have hHH_int := (integrableOn_min_tentCutoff_sq hr y₀ hv hMv).mono_set
    (Set.prod_mono hH_sub hH_sub)
  have hΦ_eq : stableLikeScale β α r = r ^ α := by
    rcases hcase with rfl | hr1
    · rw [stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hr]
    · exact stableLikeScale_of_mem_Ioc β α ⟨hr, hr1⟩
  have hcoef_le : 1 / (2 * M_φ ^ 2) * (c_J⁻¹ * r ^ ((d : ℝ) + α)) ≤
      C_P * stableLikeScale β α r / M_φ := by
    have h1 : 1 / (2 * M_φ ^ 2) * (c_J⁻¹ * r ^ ((d : ℝ) + α)) =
        (1 / (2 * tentCutoffMass d * c_J)) * r ^ α / M_φ := by
      rw [Real.rpow_add hr, Real.rpow_natCast]
      have : M_φ ^ 2 = (tentCutoffMass d * r ^ d) * M_φ := by rw [sq, hMφ_eq]
      rw [this]; field_simp [hMφ_pos.ne', hCφ.ne', hc_J.ne', (pow_pos hr d).ne']
    rw [h1, hΦ_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_P_left (Real.rpow_nonneg hr.le _)) hMφ_pos.le
  calc ENNReal.ofReal (∫ x in B, ρ x * (v x - vbar) ^ 2)
      ≤ ENNReal.ofReal ((1 / (2 * M_φ ^ 2)) * ∫ z in H ×ˢ H,
          min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 ∂(volume.prod volume)) :=
        ENNReal.ofReal_le_ofReal hvar_le_min
    _ = ENNReal.ofReal (1 / (2 * M_φ ^ 2)) * ∫⁻ z in H ×ˢ H,
          ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2)
          ∂(volume.prod volume) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal hHH_int
            (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    _ ≤ ENNReal.ofReal (1 / (2 * M_φ ^ 2)) *
          (ENNReal.ofReal (c_J⁻¹ * r ^ ((d : ℝ) + α)) *
            ∫⁻ z in H ×ˢ H, ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
              stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume)) := by
        refine mul_le_mul le_rfl ?_ zero_le zero_le
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono'
          (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun z hz ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hne : z.1 = z.2
        · rw [hne, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, mul_zero]
        · have hdist_pos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          have hdist_lt : ‖z.1 - z.2‖ < r := by
            have h1 : ‖z.1 - y₀‖ < r / 2 := by
              simpa only [H, Metric.mem_ball, dist_eq_norm] using hz.1
            have h2 : ‖z.2 - y₀‖ < r / 2 := by
              simpa only [H, Metric.mem_ball, dist_eq_norm] using hz.2
            have htri : ‖z.1 - z.2‖ ≤ ‖z.1 - y₀‖ + ‖z.2 - y₀‖ := by
              have : z.1 - z.2 = (z.1 - y₀) - (z.2 - y₀) := by abel
              rw [this]; exact norm_sub_le _ _
            linarith
          have hJ_lb : c_J * r ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ z.1 z.2 := by
            have hrp_le : r ^ (-(d : ℝ) - α) ≤ ‖z.1 - z.2‖ ^ (-(d : ℝ) - α) :=
              Real.rpow_le_rpow_of_nonpos hdist_pos hdist_lt.le
                (by linarith [hadm.alpha_pos, Nat.cast_nonneg (α := ℝ) d])
            have hbase : c_J * ‖z.1 - z.2‖ ^ (-(d : ℝ) - α) ≤
                stableLikeJumpKernel β α ψ κ z.1 z.2 := by
              rcases hcase with hβ0 | hr1
              · exact hJ_zero hβ0 z.1 z.2 hne
              · exact hJ_loc z.1 z.2 hdist_pos (hdist_lt.le.trans hr1)
            exact (mul_le_mul_of_nonneg_left hrp_le hc_J.le).trans hbase
          have h1_le : 1 ≤ c_J⁻¹ * r ^ ((d : ℝ) + α) * stableLikeJumpKernel β α ψ κ z.1 z.2 := by
            have hprod : c_J⁻¹ * r ^ ((d : ℝ) + α) * (c_J * r ^ (-(d : ℝ) - α)) = 1 := by
              have hadd : ((d : ℝ) + α) + (-(d : ℝ) - α) = 0 := by ring
              calc c_J⁻¹ * r ^ ((d : ℝ) + α) * (c_J * r ^ (-(d : ℝ) - α))
                  = (c_J⁻¹ * c_J) * (r ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α)) := by ring
                _ = 1 * r ^ (((d : ℝ) + α) + (-(d : ℝ) - α)) := by
                    rw [inv_mul_cancel₀ hc_J.ne', ← Real.rpow_add hr]
                _ = 1 := by rw [hadd, Real.rpow_zero, one_mul]
            rw [← hprod]
            exact mul_le_mul_of_nonneg_left hJ_lb (by positivity)
          calc min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2
              = 1 * (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2) := (one_mul _).symm
            _ ≤ (c_J⁻¹ * r ^ ((d : ℝ) + α) * stableLikeJumpKernel β α ψ κ z.1 z.2) *
                  (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2) :=
                mul_le_mul_of_nonneg_right h1_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            _ = c_J⁻¹ * r ^ ((d : ℝ) + α) *
                  (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
                    stableLikeJumpKernel β α ψ κ z.1 z.2) := by ring
    _ ≤ ENNReal.ofReal (C_P * stableLikeScale β α r / M_φ) *
          ∫⁻ z in B ×ˢ B, ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul (ENNReal.ofReal_le_ofReal hcoef_le)
          (lintegral_mono_set (Set.prod_mono hH_sub hH_sub)) zero_le zero_le

/-- Integrability of the step-$j$ segment pullback of a bounded compactly-supported kernel $F$. -/
private lemma integrable_segment_step_F {y₀ : EuclideanSpace ℝ (Fin d)} {r C : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) {k : ℕ} (hk_pos_nat : 0 < k)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_nn : ∀ u w, 0 ≤ F u w)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_bound : ∀ u w, F u w ≤ C)
    (hF_supp : ∀ u w, F u w ≠ 0 →
      ‖u - y₀‖ < r / 2 ∧ ‖w - y₀‖ < r / 2 ∧ ‖u - w‖ < r / (k : ℝ))
    (j : ℕ) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
          (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)))
      (volume.prod volume) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  let B_big : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ (((j : ℝ) + 1) * r + r)
  have hbig_fin : (volume.prod volume) (B_big ×ˢ B_big) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top Metric.isBounded_ball.measure_lt_top
      Metric.isBounded_ball.measure_lt_top
  have hdom : Integrable ((B_big ×ˢ B_big).indicator (fun _ ↦ C)) (volume.prod volume) :=
    (integrable_indicator_iff
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)).mpr
      (integrableOn_const hbig_fin.ne (C := C))
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
        (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1))) :=
    hF_meas.comp
      ((continuous_fst.add
        ((continuous_const (y := (j : ℝ) / (k : ℝ))).smul
          (continuous_snd.sub continuous_fst))).prodMk
        (continuous_fst.add
          ((continuous_const (y := ((j + 1 : ℕ) : ℝ) / (k : ℝ))).smul
            (continuous_snd.sub continuous_fst)))).measurable
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (hF_nn _ _)]
  by_cases h0 : F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
      (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)) = 0
  · rw [h0]; exact Set.indicator_nonneg (fun _ _ ↦ hC) p
  · have hp := hF_supp _ _ h0
    have hdiff_lt : ‖p.2 - p.1‖ < r := by
      have hsub : (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1)) -
          (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)) =
          (-(k : ℝ)⁻¹) • (p.2 - p.1) := by
        rw [Nat.cast_add, Nat.cast_one, add_div, add_smul, ← add_assoc,
          sub_add_cancel_left, ← neg_smul, one_div]
      have hd := hp.2.2
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr hk_pos), div_eq_inv_mul] at hd
      exact lt_of_mul_lt_mul_left hd (inv_nonneg.mpr hk_pos.le)
    have hjk : (j : ℝ) / (k : ℝ) ≤ (j : ℝ) :=
      div_le_self (Nat.cast_nonneg j) (by exact_mod_cast hk_pos_nat)
    have hp1_mem : p.1 ∈ B_big := by
      have hz1 : ‖p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1) - y₀‖ < r / 2 := hp.1
      have htri : ‖p.1 - y₀‖ ≤
          ‖p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1) - y₀‖ +
            ((j : ℝ) / (k : ℝ)) * ‖p.2 - p.1‖ := by
        have h1 : p.1 - y₀ =
            (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1) - y₀) -
              ((j : ℝ) / (k : ℝ)) • (p.2 - p.1) := by abel
        rw [h1]
        exact (norm_sub_le _ _).trans_eq (by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg j) hk_pos.le)])
      rw [Metric.mem_ball, dist_eq_norm]
      nlinarith [norm_nonneg (p.2 - p.1)]
    have hp2_mem : p.2 ∈ B_big := by
      have hz1 : ‖p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1) - y₀‖ < r / 2 := hp.1
      have htri : ‖p.2 - y₀‖ ≤
          ‖p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1) - y₀‖ +
            (1 + (j : ℝ) / (k : ℝ)) * ‖p.2 - p.1‖ := by
        have h2 : p.2 - y₀ =
            (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1) - y₀) +
              (1 - (j : ℝ) / (k : ℝ)) • (p.2 - p.1) := by
          rw [sub_smul, one_smul]; abel
        rw [h2]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |1 - (j : ℝ) / (k : ℝ)| ≤ 1 + (j : ℝ) / (k : ℝ) :=
          (abs_sub _ _).trans (by
            rw [abs_of_pos zero_lt_one,
              abs_of_nonneg (div_nonneg (Nat.cast_nonneg j) hk_pos.le)])
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right habs (norm_nonneg (p.2 - p.1)))
      rw [Metric.mem_ball, dist_eq_norm]
      nlinarith [norm_nonneg (p.2 - p.1)]
    rw [Set.indicator_of_mem (show p ∈ B_big ×ˢ B_big from ⟨hp1_mem, hp2_mem⟩)]
    exact hF_bound _ _

/-- Large-scale diffusive chaining regime ($\beta \neq 0$ and $r > 1$) of the weighted nonlocal
Poincaré inequality. -/
private lemma poincare_chaining_case (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {c_J : ℝ} (hc_J : 0 < c_J)
    (hJ_loc : ∀ x y : EuclideanSpace ℝ (Fin d), 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 →
      c_J * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y)
    {C_P : ℝ} (hC_P_right : (2 : ℝ) ^ (d + 1) / (tentCutoffMass d * c_J) ≤ C_P)
    (hβ0 : β ≠ 0) {r : ℝ} (hr1 : 1 < r)
    (y₀ : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M_v : ℝ} (hMv : ∀ x ∈ Metric.ball y₀ r, |v x| ≤ M_v) :
    let B := Metric.ball y₀ r
    let φ := tentCutoff y₀ r
    let M_φ := ∫ x in B, φ x ^ 2
    let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x ^ 2 / M_φ
    let vbar : ℝ := ∫ x in B, ρ x * v x
    ENNReal.ofReal (∫ x in B, ρ x * (v x - vbar) ^ 2) ≤
      ENNReal.ofReal (C_P * stableLikeScale β α r / M_φ) *
        ∫⁻ z in B ×ˢ B,
          ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume) := by
  intro B φ M_φ ρ vbar
  have hr : 0 < r := zero_lt_one.trans hr1
  let H : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ (r / 2)
  have hH_sub : H ⊆ B := Metric.ball_subset_ball (by linarith)
  have hH_fin : volume H < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hCφ : 0 < tentCutoffMass d := tentCutoffMass_pos d
  have hMφ_eq : M_φ = tentCutoffMass d * r ^ d := integral_tentCutoff_sq_ball y₀ hr
  have hMφ_pos : 0 < M_φ := by rw [hMφ_eq]; positivity
  have hφ_cont : Continuous φ := (lipschitzWith_tentCutoff y₀ hr).continuous
  have hJ_nn : ∀ x y, 0 ≤ stableLikeJumpKernel β α ψ κ x y :=
    stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff
  have hvar_le_min := variance_le_min_tentCutoff hr y₀ hv hMv
  have hΦ_eq : stableLikeScale β α r = r ^ 2 := by
    rw [stableLikeScale_of_one_lt β α hr1,
      stableLikeAsymptoticScale_of_ne_zero_of_pos hβ0 α hr, Real.rpow_two]
  let k : ℕ := Nat.ceil r
  have hk_ge_r : r ≤ (k : ℝ) := Nat.le_ceil r
  have hk_pos_nat : 0 < k := Nat.cast_pos.mp (hr.trans_le hk_ge_r)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hk_le_2r : (k : ℝ) ≤ 2 * r := by
    have h1 : (k : ℝ) < r + 1 := Nat.ceil_lt_add_one hr.le
    linarith
  let wv : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator v
  have hwv_meas : Measurable wv := hv.indicator Metric.isOpen_ball.measurableSet
  have hwv_eq : ∀ x ∈ H, wv x = v x := fun x hx ↦ Set.indicator_of_mem (hH_sub hx) v
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun u w ↦
    if ‖u - y₀‖ < r / 2 ∧ ‖w - y₀‖ < r / 2 ∧ ‖u - w‖ < r / (k : ℝ) then
      min (φ u) (φ w) ^ 2 * (wv u - wv w) ^ 2
    else 0
  have hF_nn : ∀ u w, 0 ≤ F u w := fun u w ↦ by
    dsimp only [F]
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  have hF_bound : ∀ u w, F u w ≤ (2 * M_v) ^ 2 := fun u w ↦ by
    dsimp only [F]
    split_ifs with hp
    · have hp1 : u ∈ H := by simpa only [H, Metric.mem_ball, dist_eq_norm] using hp.1
      have hp2 : w ∈ H := by simpa only [H, Metric.mem_ball, dist_eq_norm] using hp.2.1
      rw [hwv_eq u hp1, hwv_eq w hp2]
      exact min_tentCutoff_sq_diff_le hr y₀ hMv (hH_sub hp1) (hH_sub hp2)
    · exact sq_nonneg _
  have hF_supp : ∀ u w, F u w ≠ 0 →
      ‖u - y₀‖ < r / 2 ∧ ‖w - y₀‖ < r / 2 ∧ ‖u - w‖ < r / (k : ℝ) := fun u w hne ↦ by
    dsimp only [F] at hne
    split_ifs at hne with h
    · exact h
    · exact absurd rfl hne
  have hF_meas : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          ‖p.1 - y₀‖ < r / 2 ∧ ‖p.2 - y₀‖ < r / 2 ∧ ‖p.1 - p.2‖ < r / (k : ℝ)} :=
      (measurableSet_lt (continuous_fst.sub continuous_const).norm.measurable
          measurable_const).inter
        ((measurableSet_lt (continuous_snd.sub continuous_const).norm.measurable
          measurable_const).inter
          (measurableSet_lt (continuous_fst.sub continuous_snd).norm.measurable measurable_const))
    exact Measurable.ite hset
      ((((hφ_cont.comp continuous_fst).min
        (hφ_cont.comp continuous_snd)).measurable.pow_const 2).mul
        (((hwv_meas.comp measurable_fst).sub (hwv_meas.comp measurable_snd)).pow_const 2))
      measurable_const
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hfin2 : (volume.prod volume) (H ×ˢ H) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hH_fin hH_fin
    have hdom : Integrable ((H ×ˢ H).indicator (fun _ ↦ (2 * M_v) ^ 2)) (volume.prod volume) :=
      (integrable_indicator_iff
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)).mpr
        (integrableOn_const hfin2.ne (C := (2 * M_v) ^ 2))
    refine hdom.mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (hF_nn p.1 p.2)]
    by_cases h0 : F p.1 p.2 = 0
    · rw [h0]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
    · have hp := hF_supp p.1 p.2 h0
      have hp1 : p.1 ∈ H := by simpa only [H, Metric.mem_ball, dist_eq_norm] using hp.1
      have hp2 : p.2 ∈ H := by simpa only [H, Metric.mem_ball, dist_eq_norm] using hp.2.1
      rw [Set.indicator_of_mem (show p ∈ H ×ˢ H from ⟨hp1, hp2⟩)]
      exact hF_bound p.1 p.2
  have hchain_pt : ∀ x ∈ H, ∀ y ∈ H,
      min (φ x) (φ y) ^ 2 * (v x - v y) ^ 2 ≤
        (k : ℝ) * ∑ j ∈ Finset.range k,
          F (x + ((j : ℝ) / (k : ℝ)) • (y - x))
            (x + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (y - x)) := fun x hx y hy ↦ by
    let z : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ x + ((j : ℝ) / (k : ℝ)) • (y - x)
    have hz0 : z 0 = x := by dsimp only [z]; simp
    have hzk : z k = y := by
      dsimp only [z]; rw [div_self hk_pos.ne', one_smul, add_sub_cancel]
    have hz_mem : ∀ j ≤ k, z j ∈ H := fun j hj ↦ by
      have ht0 : 0 ≤ (j : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg j) hk_pos.le
      have ht1 : (j : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hj)
      have hseg : z j - y₀ =
          (1 - (j : ℝ) / (k : ℝ)) • (x - y₀) + ((j : ℝ) / (k : ℝ)) • (y - y₀) := by
        dsimp only [z]; rw [smul_sub, sub_smul, one_smul, smul_sub, smul_sub]; abel
      rw [Metric.mem_ball, dist_eq_norm, hseg]
      have hx' : ‖x - y₀‖ < r / 2 := by simpa only [H, Metric.mem_ball, dist_eq_norm] using hx
      have hy' : ‖y - y₀‖ < r / 2 := by simpa only [H, Metric.mem_ball, dist_eq_norm] using hy
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
        Real.norm_of_nonneg ht0]
      by_cases h0 : (j : ℝ) / (k : ℝ) = 0
      · rw [h0, sub_zero, one_mul, zero_mul, add_zero]; exact hx'
      · have ht_pos : 0 < (j : ℝ) / (k : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
        nlinarith
    have htele : wv x - wv y = ∑ j ∈ Finset.range k, (wv (z j) - wv (z (j + 1))) := by
      have h1 := Finset.sum_range_sub' (fun j ↦ wv (z j)) k
      rw [hz0, hzk] at h1; exact h1.symm
    have hcs : (v x - v y) ^ 2 ≤
        (k : ℝ) * ∑ j ∈ Finset.range k, (wv (z j) - wv (z (j + 1))) ^ 2 := by
      rw [← hwv_eq x hx, ← hwv_eq y hy, htele]
      simpa only [Finset.card_range] using
        sq_sum_le_card_mul_sum_sq (s := Finset.range k)
          (f := fun j ↦ wv (z j) - wv (z (j + 1)))
    have hstep_le : ∀ j ∈ Finset.range k,
        min (φ x) (φ y) ^ 2 * (wv (z j) - wv (z (j + 1))) ^ 2 ≤ F (z j) (z (j + 1)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hmem1 : z j ∈ H := hz_mem j hj.le
      have hmem2 : z (j + 1) ∈ H := hz_mem (j + 1) hj
      have hdist : ‖z j - z (j + 1)‖ < r / (k : ℝ) := by
        have hsub : z j - z (j + 1) = (-(k : ℝ)⁻¹) • (y - x) := by
          dsimp only [z]
          rw [Nat.cast_add, Nat.cast_one, add_div, add_smul, ← add_assoc]
          rw [sub_add_cancel_left, ← neg_smul, one_div]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hk_pos)]
        have hx' : ‖x - y₀‖ < r / 2 := by simpa only [H, Metric.mem_ball, dist_eq_norm] using hx
        have hy' : ‖y - y₀‖ < r / 2 := by simpa only [H, Metric.mem_ball, dist_eq_norm] using hy
        have hxy : ‖y - x‖ < r := by
          have : y - x = (y - y₀) - (x - y₀) := by abel
          rw [this]; exact (norm_sub_le _ _).trans_lt (by linarith)
        rw [div_eq_inv_mul]
        exact mul_lt_mul_of_pos_left hxy (inv_pos.mpr hk_pos)
      have hcond : ‖z j - y₀‖ < r / 2 ∧ ‖z (j + 1) - y₀‖ < r / 2 ∧
          ‖z j - z (j + 1)‖ < r / (k : ℝ) :=
        ⟨by simpa only [H, Metric.mem_ball, dist_eq_norm] using hmem1,
          by simpa only [H, Metric.mem_ball, dist_eq_norm] using hmem2, hdist⟩
      dsimp only [F]
      split_ifs
      have hmin1 : min (φ x) (φ y) ≤ φ (z j) :=
        tentCutoff_segment_ge_min y₀ hr x y (div_nonneg (Nat.cast_nonneg j) hk_pos.le)
          ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hj.le))
      have hmin2 : min (φ x) (φ y) ≤ φ (z (j + 1)) :=
        tentCutoff_segment_ge_min y₀ hr x y (div_nonneg (Nat.cast_nonneg _) hk_pos.le)
          ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hj))
      have hmin_sq : min (φ x) (φ y) ^ 2 ≤ min (φ (z j)) (φ (z (j + 1))) ^ 2 :=
        pow_le_pow_left₀ (le_min (tentCutoff_nonneg y₀ r x) (tentCutoff_nonneg y₀ r y))
          (le_min hmin1 hmin2) 2
      exact mul_le_mul_of_nonneg_right hmin_sq (sq_nonneg _)
    calc min (φ x) (φ y) ^ 2 * (v x - v y) ^ 2
        ≤ min (φ x) (φ y) ^ 2 *
            ((k : ℝ) * ∑ j ∈ Finset.range k, (wv (z j) - wv (z (j + 1))) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (k : ℝ) * ∑ j ∈ Finset.range k,
            min (φ x) (φ y) ^ 2 * (wv (z j) - wv (z (j + 1))) ^ 2 := by
          rw [← mul_assoc, mul_comm (min (φ x) (φ y) ^ 2) (k : ℝ), mul_assoc, Finset.mul_sum]
      _ ≤ (k : ℝ) * ∑ j ∈ Finset.range k, F (z j) (z (j + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_le) hk_pos.le
  have hHH_le_F : ∫ z in H ×ˢ H, min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2
        ∂(volume.prod volume) ≤
      (k : ℝ) ^ (d + 2) * ∫ z in H ×ˢ H, F z.1 z.2 ∂(volume.prod volume) := by
    have hHH_int := (integrableOn_min_tentCutoff_sq hr y₀ hv hMv).mono_set
      (Set.prod_mono hH_sub hH_sub)
    have hstep_int : ∀ j : ℕ, Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
            (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)))
          (volume.prod volume) := fun j ↦
      integrable_segment_step_F hr (sq_nonneg _) hk_pos_nat hF_nn hF_meas hF_bound hF_supp j
    have hsum_raw_and_eq : ∀ s : Finset ℕ,
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∑ j ∈ s,
            F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
              (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1))) (volume.prod volume) ∧
        (∫ p, ∑ j ∈ s,
            F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
              (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)) ∂(volume.prod volume) =
          ∑ j ∈ s, ∫ p,
            F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
              (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)) ∂(volume.prod volume)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨?_, by simp⟩
        have h0 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (0 : ℝ)) (volume.prod volume) := integrable_zero _ _ _
        simpa only [Finset.sum_empty] using h0
      | @insert j s hj ih =>
        have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ∑ i ∈ insert j s,
              F (p.1 + ((i : ℝ) / (k : ℝ)) • (p.2 - p.1))
                (p.1 + (((i + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1))) =
            fun p ↦ F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
                (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)) +
              ∑ i ∈ s, F (p.1 + ((i : ℝ) / (k : ℝ)) • (p.2 - p.1))
                (p.1 + (((i + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)) :=
          funext fun p ↦ Finset.sum_insert hj
        refine ⟨by rw [heq]; exact (hstep_int j).add ih.1, ?_⟩
        rw [heq, integral_add (hstep_int j) ih.1, ih.2, Finset.sum_insert hj]
    have hsum_raw := (hsum_raw_and_eq (Finset.range k)).1
    have hsum_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (k : ℝ) * ∑ j ∈ Finset.range k,
          F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
            (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1))) (volume.prod volume) :=
      hsum_raw.const_mul (k : ℝ)
    have hmono1 := setIntegral_mono_on hHH_int hsum_int.integrableOn
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
      (fun z hz ↦ hchain_pt z.1 hz.1 z.2 hz.2)
    have hmono2 : ∫ p in H ×ˢ H,
          (k : ℝ) * ∑ j ∈ Finset.range k,
            F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
              (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)) ∂(volume.prod volume) ≤
        ∫ p, (k : ℝ) * ∑ j ∈ Finset.range k,
          F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
            (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)) ∂(volume.prod volume) :=
      setIntegral_le_integral hsum_int (ae_of_all _ fun p ↦
        mul_nonneg hk_pos.le (Finset.sum_nonneg fun j _ ↦ hF_nn _ _))
    have heval : ∫ p, (k : ℝ) * ∑ j ∈ Finset.range k,
          F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
            (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)) ∂(volume.prod volume) =
        (k : ℝ) ^ (d + 2) * ∫ z in H ×ˢ H, F z.1 z.2 ∂(volume.prod volume) := by
      rw [integral_const_mul, (hsum_raw_and_eq (Finset.range k)).2]
      have hterm : ∀ j ∈ Finset.range k,
          ∫ p, F (p.1 + ((j : ℝ) / (k : ℝ)) • (p.2 - p.1))
            (p.1 + (((j + 1 : ℕ) : ℝ) / (k : ℝ)) • (p.2 - p.1)) ∂(volume.prod volume) =
          (k : ℝ) ^ d * ∫ u, ∫ w, F u w := fun j _ ↦ by
        rw [integral_prod _ (hstep_int j)]
        exact double_integral_segment_step hF_int hk_pos_nat j
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hF_supp_int : ∫ u, ∫ w, F u w = ∫ z in H ×ˢ H, F z.1 z.2 ∂(volume.prod volume) := by
        have hfp : ∫ u, ∫ w, F u w = ∫ p, F p.1 p.2 ∂(volume.prod volume) := by
          have h1 := (integral_prod (Function.uncurry F) hF_int).symm
          dsimp only [Function.uncurry] at h1
          exact h1
        rw [hfp, ← integral_indicator
            (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        by_cases hp : p ∈ H ×ˢ H
        · exact (Set.indicator_of_mem hp (fun q ↦ F q.1 q.2)).symm
        · rw [Set.indicator_of_notMem hp (fun q ↦ F q.1 q.2)]
          dsimp only [F]
          have hneg : ¬(‖p.1 - y₀‖ < r / 2 ∧ ‖p.2 - y₀‖ < r / 2 ∧
              ‖p.1 - p.2‖ < r / (k : ℝ)) := fun h ↦
            hp ⟨by simpa only [H, Metric.mem_ball, dist_eq_norm] using h.1,
              by simpa only [H, Metric.mem_ball, dist_eq_norm] using h.2.1⟩
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hneg
      rw [hF_supp_int]
      have hpow : (k : ℝ) * (k : ℝ) * (k : ℝ) ^ d = (k : ℝ) ^ (d + 2) := by
        rw [pow_add, pow_two]; ring
      rw [← mul_assoc, ← mul_assoc, hpow]
    exact (hmono1.trans hmono2).trans_eq heval
  have hcoef_le : (1 / (2 * M_φ ^ 2)) * (k : ℝ) ^ (d + 2) * c_J⁻¹ ≤
      C_P * stableLikeScale β α r / M_φ := by
    have hkpow : (k : ℝ) ^ (d + 2) ≤ (2 * r) ^ (d + 2) :=
      pow_le_pow_left₀ hk_pos.le hk_le_2r (d + 2)
    have h1 : (1 / (2 * M_φ ^ 2)) * (2 * r) ^ (d + 2) * c_J⁻¹ =
        ((2 : ℝ) ^ (d + 1) / (tentCutoffMass d * c_J)) * r ^ 2 / M_φ := by
      have hM2 : M_φ ^ 2 = (tentCutoffMass d * r ^ d) * M_φ := by rw [sq, hMφ_eq]
      have h2pow : (2 * r) ^ (d + 2) = 2 * (2 : ℝ) ^ (d + 1) * r ^ d * r ^ 2 := by
        rw [mul_pow, pow_add, pow_add, pow_succ]; ring
      rw [hM2, h2pow]
      field_simp [hMφ_pos.ne', hCφ.ne', hc_J.ne', (pow_pos hr d).ne']
    calc (1 / (2 * M_φ ^ 2)) * (k : ℝ) ^ (d + 2) * c_J⁻¹
        ≤ (1 / (2 * M_φ ^ 2)) * (2 * r) ^ (d + 2) * c_J⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkpow (by positivity))
            (inv_nonneg.mpr hc_J.le)
      _ = ((2 : ℝ) ^ (d + 1) / (tentCutoffMass d * c_J)) * r ^ 2 / M_φ := h1
      _ ≤ C_P * stableLikeScale β α r / M_φ := by
          rw [hΦ_eq]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_P_right (sq_nonneg r)) hMφ_pos.le
  have hF_int_H : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      F z.1 z.2) (H ×ˢ H) (volume.prod volume) := hF_int.integrableOn
  calc ENNReal.ofReal (∫ x in B, ρ x * (v x - vbar) ^ 2)
      ≤ ENNReal.ofReal ((1 / (2 * M_φ ^ 2)) * ((k : ℝ) ^ (d + 2) *
          ∫ z in H ×ˢ H, F z.1 z.2 ∂(volume.prod volume))) :=
        ENNReal.ofReal_le_ofReal
          (hvar_le_min.trans (mul_le_mul_of_nonneg_left hHH_le_F (by positivity)))
    _ = ENNReal.ofReal ((1 / (2 * M_φ ^ 2)) * (k : ℝ) ^ (d + 2)) *
          ∫⁻ z in H ×ˢ H, ENNReal.ofReal (F z.1 z.2) ∂(volume.prod volume) := by
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal hF_int_H (ae_of_all _ fun z ↦ hF_nn z.1 z.2)]
    _ ≤ ENNReal.ofReal ((1 / (2 * M_φ ^ 2)) * (k : ℝ) ^ (d + 2)) *
          (ENNReal.ofReal c_J⁻¹ * ∫⁻ z in H ×ˢ H,
            ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
              stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume)) := by
        refine mul_le_mul le_rfl ?_ zero_le zero_le
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono'
          (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun z hz ↦ ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_J.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [F]
        split_ifs with hp
        · have hp1H : z.1 ∈ H := by simpa only [H, Metric.mem_ball, dist_eq_norm] using hp.1
          have hp2H : z.2 ∈ H := by simpa only [H, Metric.mem_ball, dist_eq_norm] using hp.2.1
          rw [hwv_eq z.1 hp1H, hwv_eq z.2 hp2H]
          by_cases hne : z.1 = z.2
          · rw [hne, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, mul_zero]
          · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
            have hle1 : ‖z.1 - z.2‖ ≤ 1 :=
              hp.2.2.le.trans ((div_le_one hk_pos).mpr hk_ge_r)
            have hJ_lb : c_J ≤ stableLikeJumpKernel β α ψ κ z.1 z.2 := by
              have hrp : (1 : ℝ) ≤ ‖z.1 - z.2‖ ^ (-(d : ℝ) - α) := by
                rw [← Real.one_rpow (-(d : ℝ) - α)]
                exact Real.rpow_le_rpow_of_nonpos hpos hle1
                  (by linarith [hadm.alpha_pos, Nat.cast_nonneg (α := ℝ) d])
              calc c_J = c_J * 1 := (mul_one c_J).symm
                _ ≤ c_J * ‖z.1 - z.2‖ ^ (-(d : ℝ) - α) :=
                    mul_le_mul_of_nonneg_left hrp hc_J.le
                _ ≤ stableLikeJumpKernel β α ψ κ z.1 z.2 := hJ_loc z.1 z.2 hpos hle1
            have h1_le : 1 ≤ c_J⁻¹ * stableLikeJumpKernel β α ψ κ z.1 z.2 := by
              rw [← inv_mul_cancel₀ hc_J.ne']
              exact mul_le_mul_of_nonneg_left hJ_lb (inv_nonneg.mpr hc_J.le)
            calc min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2
                = 1 * (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2) := (one_mul _).symm
              _ ≤ (c_J⁻¹ * stableLikeJumpKernel β α ψ κ z.1 z.2) *
                    (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2) :=
                  mul_le_mul_of_nonneg_right h1_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              _ = c_J⁻¹ * (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
                    stableLikeJumpKernel β α ψ κ z.1 z.2) := by ring
        · exact mul_nonneg (inv_nonneg.mpr hc_J.le)
            (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hJ_nn z.1 z.2))
    _ ≤ ENNReal.ofReal (C_P * stableLikeScale β α r / M_φ) *
          ∫⁻ z in B ×ˢ B, ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul (ENNReal.ofReal_le_ofReal hcoef_le)
          (lintegral_mono_set (Set.prod_mono hH_sub hH_sub)) zero_le zero_le

/-- Weighted nonlocal Poincaré inequality on balls for the concave tent density
$\rho(z) = \varphi_{y_0, r}(z)^2 / M_\varphi$: there exists $C_P > 0$ depending only on the
admissible jump kernel such that for every $r > 0$, $y_0 \in \mathbb{R}^d$, and bounded measurable
$v$ on $B = B(y_0, r)$,
$\int_B \rho(x) (v(x) - \bar v)^2\,\mathrm{d}x \le C_P (\Phi(r) / M_\varphi)
\iint_{B \times B} \min(\varphi(x), \varphi(y))^2 (v(x) - v(y))^2 J(x, y)\,\mathrm{d}x\,\mathrm{d}y$
in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem exists_weighted_nonlocal_poincare (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_P > 0, ∀ r > 0, ∀ y₀ : EuclideanSpace ℝ (Fin d),
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, Measurable v →
      (∃ M_v, ∀ x ∈ Metric.ball y₀ r, |v x| ≤ M_v) →
        let B := Metric.ball y₀ r
        let φ := tentCutoff y₀ r
        let M_φ := ∫ x in B, φ x ^ 2
        let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x ^ 2 / M_φ
        let vbar : ℝ := ∫ x in B, ρ x * v x
        ENNReal.ofReal (∫ x in B, ρ x * (v x - vbar) ^ 2) ≤
          ENNReal.ofReal (C_P * stableLikeScale β α r / M_φ) *
            ∫⁻ z in B ×ˢ B,
              ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
                stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume) := by
  obtain ⟨c_J, hc_J, hJ_loc, hJ_zero⟩ := exists_jumpKernel_lower_local hadm
  have hCφ : 0 < tentCutoffMass d := tentCutoffMass_pos d
  let C_P : ℝ := max (1 / (2 * tentCutoffMass d * c_J))
    ((2 : ℝ) ^ (d + 1) / (tentCutoffMass d * c_J))
  have hC_P : 0 < C_P := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_P, hC_P, fun r hr y₀ v hv ⟨M_v, hMv⟩ ↦ ?_⟩
  by_cases hcase : β = 0 ∨ r ≤ 1
  · exact poincare_local_case hadm hc_J hJ_loc hJ_zero (le_max_left _ _) hr hcase y₀ hv hMv
  · push Not at hcase
    exact poincare_chaining_case hadm hc_J hJ_loc (le_max_right _ _) hcase.1 hcase.2 y₀ hv hMv

end WeightedPoincare

end ProbabilityTheory
