module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Uniqueness
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Widder's Nonnegative Gaussian Lower Bounds, Uniqueness, and Gauss–Weierstrass Representation

Complementing the Li–Yau differential and path-integrated parabolic Harnack inequalities of
`PaperLib.Analysis.ParabolicCauchyRegularity.LiYauHarnack`, this module establishes Widder's
rigidity theory for nonnegative classical solutions of the heat equation `∂ₜ u = Δ u` on
`[0, T] × ℝⁿ` (`ℝⁿ = EuclideanSpace ℝ ι`): nonnegativity `u ≥ 0` alone — with **no** a priori
spatial growth assumption at infinity — forces the lower convolution bound
`∫ y, K_{t - s}(x - y) u(s, y) dy ≤ u(t, x)`, global Gaussian-weighted `L¹` integrability,
instantaneous strong positivity, Cauchy uniqueness among nonnegative
`C([0, T] × ℝⁿ) ∩ C^{1, 2}((0, T) × ℝⁿ)` solutions, and the Gauss–Weierstrass integral
representation `u(t, x) = ∫ y, K_t(x - y) u(0, y) dy`.

## Main declarations

* `TauCeti.PDE.setIntegral_ball_heatKernel_mul_le_of_nonneg`,
  `TauCeti.PDE.integrable_heatKernel_mul_of_nonneg`,
  `TauCeti.PDE.integral_heatKernel_mul_le_of_nonneg`,
  `TauCeti.PDE.pos_of_nonneg_of_pos`: truncated lower convolution bound, global Gaussian-weighted
  `L¹` integrability and upper bound, and instantaneous strong positivity (alongside open-slab
  `_Ioo` generalizations).
* `TauCeti.PDE.eq_of_deriv_eq_laplacian_of_nonneg`,
  `TauCeti.PDE.eq_integral_heatKernel_mul_of_nonneg`,
  `TauCeti.PDE.eq_heatCauchyPotential_of_nonneg_of_bddAbove`,
  `TauCeti.PDE.eq_integral_heatKernel_mul_Ioc_of_nonneg_of_bddAbove`: Widder's nonnegative Cauchy
  uniqueness theorem and Gauss–Weierstrass representation on `(0, T) × ℝⁿ` and `(0, T] × ℝⁿ`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory RealInnerProductSpace Set
open scoped Topology ContDiff Convolution Distributions ENNReal

/-! ### Gaussian lower convolution bound, weighted `L¹` integrability, and strong positivity -/

section RadialCutoff

variable {ι : Type*} [Fintype ι]
local notation "Euc" => EuclideanSpace ℝ ι

private lemma continuous_slice {X : Type*} [TopologicalSpace X] {f : ℝ → X → ℝ} {T t : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T) :
    Continuous (f t) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩

private def radialTentCutoff (R : ℝ) (m : ℕ) (y : Euc) : ℝ :=
  projIcc 0 1 zero_le_one (((m : ℝ) + 1) * (R - ‖y‖))

private lemma radialTentCutoff_nonneg (R : ℝ) (m : ℕ) (y : Euc) : 0 ≤ radialTentCutoff R m y :=
  (projIcc 0 1 zero_le_one _).2.1

private lemma radialTentCutoff_le_one (R : ℝ) (m : ℕ) (y : Euc) : radialTentCutoff R m y ≤ 1 :=
  (projIcc 0 1 zero_le_one _).2.2

private lemma radialTentCutoff_eq_zero_of_le (R : ℝ) (m : ℕ) {y : Euc} (hy : R ≤ ‖y‖) :
    radialTentCutoff R m y = 0 := by
  dsimp only [radialTentCutoff]
  rw [coe_projIcc, max_eq_left_iff, min_le_iff]; right; nlinarith

private lemma radialTentCutoff_eq_one_of_le (R : ℝ) {y : Euc} (hy : ‖y‖ ≤ R - 1) :
    radialTentCutoff R 0 y = 1 := by
  dsimp only [radialTentCutoff]
  rw [coe_projIcc, Nat.cast_zero, zero_add, one_mul, min_eq_left (by linarith),
    max_eq_right zero_le_one]

private lemma continuous_radialTentCutoff (R : ℝ) (m : ℕ) :
    Continuous (radialTentCutoff (ι := ι) R m) :=
  continuous_subtype_val.comp (continuous_projIcc.comp
    (continuous_const.mul (continuous_const.sub continuous_norm)))

private lemma exists_norm_radialTentCutoff_mul_le {f : Euc → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_cont : Continuous f) (hf_nonneg : ∀ y, 0 ≤ f y) (m : ℕ) :
    ∃ M ≥ 0, ∀ y, ‖radialTentCutoff R m y * f y‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc) R).exists_bound_of_continuousOn
    hf_cont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (Metric.mem_closedBall_self hR.le))
  refine ⟨M, hM0, fun y ↦ ?_⟩
  rw [Real.norm_of_nonneg (mul_nonneg (radialTentCutoff_nonneg R m y) (hf_nonneg y))]
  rcases le_or_gt R ‖y‖ with hy | hy
  · rw [radialTentCutoff_eq_zero_of_le R m hy, zero_mul]; exact hM0
  · have hyb : y ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hy.le
    exact (mul_le_mul (radialTentCutoff_le_one R m y) (Real.le_norm_self _) (hf_nonneg y)
      zero_le_one).trans (by rw [one_mul]; exact hM y hyb)

private lemma convolution_lsmul_eq (f g : Euc → ℝ) (x : Euc) :
    (f ⋆[lsmul ℝ ℝ, volume] g) x = ∫ y, f (x - y) * g y := by
  rw [convolution_def, ← MeasureTheory.integral_sub_left_eq_self _ volume x]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [sub_sub_cancel])

private lemma heatCauchyPotential_eq_integral_mul (f : Euc → ℝ) {s : ℝ} (hs : 0 < s) (x : Euc) :
    heatCauchyPotential f s x = ∫ y, heatKernel s (x - y) * f y :=
  (heatCauchyPotential_eq_convolution f hs x).trans (convolution_lsmul_eq _ f x)

private lemma le_of_deriv_eq_laplacian_of_hasTychonoffUpperBoundOn_sub {u v : ℝ → Euc → ℝ} {T : ℝ}
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (huv : HasTychonoffUpperBoundOn (u - v) T)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (huheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x)
    (hvheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ v s x) t = Δ (v t) x)
    (hinit : ∀ x, u 0 x ≤ v 0 x) : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ v t x := by
  classical
  exact le_of_hasTychonoffUpperBoundOn_sub
    (a := fun _ _ ↦ (1 : Matrix ι ι ℝ)) (b := 0) (c := 0) (Lam := 1) (β := 0) (γ := 0)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl)
    hucont hvcont huv hucd hvcd hudiff hvdiff
    (fun τ hτ y ↦ by
      simp only [Pi.zero_apply, map_zero, zero_mul, add_zero,
        sum_one_mul_fderiv_fderiv_single_eq_laplacian, huheat hτ y, hvheat hτ y, sub_self]
      exact le_rfl) hinit

end RadialCutoff

section WidderLowerConvolution

variable {ι : Type*} [Fintype ι] {u : ℝ → EuclideanSpace ℝ ι → ℝ} {T s t R : ℝ}
local notation "Euc" => EuclideanSpace ℝ ι

private lemma tendsto_radialTentCutoff_indicator_ball (R : ℝ) (y : Euc) :
    Tendsto (fun m ↦ radialTentCutoff R m y) atTop (𝓝 ((Metric.ball 0 R).indicator 1 y)) := by
  by_cases hy : y ∈ Metric.ball 0 R
  · rw [indicator_of_mem hy, Pi.one_apply]; rw [Metric.mem_ball, dist_zero_right] at hy
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (R - ‖y‖))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have h1 : 1 ≤ ((m : ℝ) + 1) * (R - ‖y‖) :=
      ((div_lt_iff₀ (sub_pos.mpr hy)).mp (hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm))).le
    symm; dsimp only [radialTentCutoff]
    rw [coe_projIcc, min_eq_left h1, max_eq_right zero_le_one]
  · rw [indicator_of_notMem hy]; rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
    exact tendsto_const_nhds.congr fun m ↦ (radialTentCutoff_eq_zero_of_le R m hy).symm

private lemma tendsto_integral_mul_radialTentCutoff {K f : Euc → ℝ} {R : ℝ} (hR : 0 < R)
    (hK : Integrable K volume) (hf : Continuous f) :
    Tendsto (fun m ↦ ∫ y, K y * (radialTentCutoff R m y * f y)) atTop
      (𝓝 (∫ y in Metric.ball 0 R, K y * f y)) := by
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : Euc) R).exists_bound_of_continuousOn
    hf.continuousOn
  have hMf0 : 0 ≤ Mf := (norm_nonneg (f 0)).trans (hMf 0 (Metric.mem_closedBall_self hR.le))
  rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖K y‖ * Mf)
    (fun m ↦ hK.aestronglyMeasurable.mul
      (((continuous_radialTentCutoff R m).mul hf).aestronglyMeasurable))
    (hK.norm.mul_const Mf) (fun m ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · rw [norm_mul, norm_mul]
    rcases le_or_gt R ‖y‖ with hy | hy
    · rw [radialTentCutoff_eq_zero_of_le R m hy, norm_zero, zero_mul, mul_zero]; positivity
    · have hη : ‖radialTentCutoff R m y‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (radialTentCutoff_nonneg R m y)]
        exact radialTentCutoff_le_one R m y
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hη
        (hMf y (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy.le))
        (norm_nonneg _) zero_le_one) (norm_nonneg _)).trans_eq (by ring)
  · refine (((tendsto_radialTentCutoff_indicator_ball R y).mul_const (f y)).const_mul
      (K y)).trans_eq ?_
    by_cases hy : y ∈ Metric.ball 0 R <;> simp [hy]

/-- **Truncated Gaussian lower convolution bound (open-slab `(0, T)` form).** If `u ≥ 0` on
`[0, T] × ℝⁿ` is continuous on `[0, T] × ℝⁿ` and solves `∂ₜu = Δu` classically on `(0, T) × ℝⁿ`
(with **no** upper spatial growth assumption), then for all `0 ≤ s < t ≤ T`, `x : ℝⁿ`, and
`0 < R`, `∫ y in ball 0 R, heatKernel (t - s) (x - y) * u s y ≤ u t x`. -/
theorem setIntegral_ball_heatKernel_mul_le_of_nonneg_Ioo
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hnonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hcd : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u τ) y)
    (hdiff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, DifferentiableAt ℝ (fun r ↦ u r y) τ)
    (hheat : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, deriv (fun r ↦ u r y) τ = Δ (u τ) y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x : EuclideanSpace ℝ ι) (hR : 0 < R) :
    ∫ y in Metric.ball 0 R, heatKernel (t - s) (x - y) * u s y ≤ u t x := by
  have hs_mem : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩; have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hus_cont : Continuous (u s) := continuous_slice hcont hs_mem
  have hstep_m : ∀ m : ℕ, heatCauchyPotential (fun y ↦ radialTentCutoff R m y * u s y)
      (t - s) x ≤ u t x := fun m ↦ by
    set φ : Euc → ℝ := fun y ↦ radialTentCutoff R m y * u s y
    have hφ_cont : Continuous φ := (continuous_radialTentCutoff R m).mul hus_cont
    obtain ⟨Mu, _, hφ_bound⟩ := exists_norm_radialTentCutoff_mul_le hR hus_cont (hnonneg hs_mem) m
    set u_shift : ℝ → Euc → ℝ := fun τ y ↦ u (τ + s) y
    have hu_shift_cont : ContinuousOn (Function.uncurry u_shift) (Icc 0 (T - s) ×ˢ univ) :=
      continuousOn_uncurry_add_time hcont hs (by linarith)
    have hdiff_bdd : HasTychonoffUpperBoundOn (heatCauchyPotential φ - u_shift) (T - s) := by
      refine hasTychonoffUpperBoundOn_of_bddAbove ⟨Mu, ?_⟩; rintro _ ⟨⟨τ, y⟩, ⟨hτ, -⟩, rfl⟩
      have hv_le : heatCauchyPotential φ τ y ≤ Mu :=
        (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_heatCauchyPotential_le hφ_bound τ y)
      have hu_ge : 0 ≤ u_shift τ y := hnonneg ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ y
      simp only [Function.uncurry_apply_pair, Pi.sub_apply]; linarith
    have hcmp := le_of_deriv_eq_laplacian_of_hasTychonoffUpperBoundOn_sub
      (continuous_heatCauchyPotential hφ_cont hφ_bound).continuousOn hu_shift_cont hdiff_bdd
      (fun τ hτ y ↦ by
        rw [heatCauchyPotential_eq_convolution_fun φ hτ.1]
        exact (contDiff_heatKernel_convolution hτ.1
          (ae_of_all _ hφ_bound)).contDiffAt.of_le (by simp))
      (fun τ hτ y ↦ hcd ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ y)
      (fun τ hτ y ↦ (hasDerivAt_heatCauchyPotential_of_ae_norm_le
        (ae_of_all _ hφ_bound) hτ.1 y).differentiableAt)
      (differentiableAt_add_time hdiff hs (by linarith))
      (fun τ hτ y ↦ (hasDerivAt_heatCauchyPotential_of_ae_norm_le
        (ae_of_all _ hφ_bound) hτ.1 y).deriv)
      (fun τ hτ y ↦ by
        rw [deriv_comp_add_const (fun r ↦ u r y) s τ]
        exact hheat ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ y)
      (fun y ↦ by simpa [u_shift] using
        mul_le_of_le_one_left (hnonneg hs_mem y) (radialTentCutoff_le_one R m y))
    simpa only [u_shift, sub_add_cancel] using hcmp ⟨hts_pos.le, by linarith⟩ x
  exact le_of_tendsto (tendsto_integral_mul_radialTentCutoff hR
    ((integrable_heatKernel (E := EuclideanSpace ℝ ι) hts_pos).comp_sub_left x) hus_cont)
    (Eventually.of_forall fun m ↦ (heatCauchyPotential_eq_integral_mul _ hts_pos x) ▸ hstep_m m)

/-- **Truncated Gaussian lower convolution bound (`(0, T]` slab form).** If `u ≥ 0` is continuous on
`[0, T] × ℝⁿ` and solves `∂ₜ u = Δ u` on `(0, T] × ℝⁿ` with no spatial growth assumption, then for
all `0 ≤ s < t ≤ T`, `x : ℝⁿ`, and `R > 0`,
`∫ y in Metric.ball 0 R, heatKernel (t - s) (x - y) * u s y ≤ u t x`. -/
theorem setIntegral_ball_heatKernel_mul_le_of_nonneg
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hnonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hcd : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, ContDiffAt ℝ 2 (u τ) y)
    (hdiff : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, DifferentiableAt ℝ (fun r ↦ u r y) τ)
    (hheat : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, deriv (fun r ↦ u r y) τ = Δ (u τ) y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x : EuclideanSpace ℝ ι) (hR : 0 < R) :
    ∫ y in Metric.ball 0 R, heatKernel (t - s) (x - y) * u s y ≤ u t x :=
  setIntegral_ball_heatKernel_mul_le_of_nonneg_Ioo hcont hnonneg
    (fun _ hτ ↦ hcd (Ioo_subset_Ioc_self hτ)) (fun _ hτ ↦ hdiff (Ioo_subset_Ioc_self hτ))
    (fun _ hτ ↦ hheat (Ioo_subset_Ioc_self hτ)) hs hst ht x hR

private lemma integrable_and_integral_le_of_setIntegral_ball_le {f : Euc → ℝ} {B : ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hball : ∀ R > 0, ∫ y in Metric.ball 0 R, f y ≤ B) : Integrable f volume ∧ ∫ y, f y ≤ B := by
  have hcov : AECover (volume : Measure Euc) atTop (fun k : ℕ ↦ Metric.ball 0 ((k : ℝ) + 1)) :=
    aecover_ball (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hint : Integrable f volume :=
    hcov.integrable_of_integral_bounded_of_nonneg_ae B
      (fun k ↦ (hf_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ((k : ℝ) + 1))).mono_set Metric.ball_subset_closedBall)
      (ae_of_all _ hf_nonneg) (Eventually.of_forall fun k ↦ hball ((k : ℝ) + 1) (by positivity))
  exact ⟨hint, le_of_tendsto (hcov.integral_tendsto_of_countably_generated hint)
    (Eventually.of_forall fun k ↦ hball ((k : ℝ) + 1) (by positivity))⟩

private lemma integrable_and_integral_heatKernel_mul_le_of_nonneg_Ioo
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hnonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hcd : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u τ) y)
    (hdiff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, DifferentiableAt ℝ (fun r ↦ u r y) τ)
    (hheat : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, deriv (fun r ↦ u r y) τ = Δ (u τ) y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x : Euc) :
    Integrable (fun y ↦ heatKernel (t - s) (x - y) * u s y) volume ∧
      ∫ y, heatKernel (t - s) (x - y) * u s y ≤ u t x := by
  have hs_mem : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  exact integrable_and_integral_le_of_setIntegral_ball_le
    ((((contDiff_heatKernel (t - s) (k := 0)).continuous).comp
      (continuous_const.sub continuous_id)).mul (continuous_slice hcont hs_mem))
    (fun y ↦ mul_nonneg (heatKernel_pos (sub_pos.mpr hst) _).le (hnonneg hs_mem y))
    (fun R hR ↦ setIntegral_ball_heatKernel_mul_le_of_nonneg_Ioo hcont hnonneg hcd hdiff hheat
      hs hst ht x hR)

/-- **Global Gaussian-weighted `L¹` integrability (open-slab `(0, T)` form).** For every
nonnegative classical heat solution `u` on `[0, T] × ℝⁿ` and `0 ≤ s < t ≤ T`,
`y ↦ heatKernel (t - s) (x - y) * u s y` is Lebesgue integrable on `ℝⁿ`. -/
theorem integrable_heatKernel_mul_of_nonneg_Ioo
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hnonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hcd : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u τ) y)
    (hdiff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, DifferentiableAt ℝ (fun r ↦ u r y) τ)
    (hheat : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, deriv (fun r ↦ u r y) τ = Δ (u τ) y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x : EuclideanSpace ℝ ι) :
    Integrable (fun y ↦ heatKernel (t - s) (x - y) * u s y) volume :=
  (integrable_and_integral_heatKernel_mul_le_of_nonneg_Ioo hcont hnonneg hcd hdiff hheat
    hs hst ht x).1

/-- **Global Gaussian lower convolution bound (open-slab `(0, T)` form).** For all `0 ≤ s < t ≤ T`
and `x : ℝⁿ`, `∫ y, heatKernel (t - s) (x - y) * u s y ≤ u t x`. -/
theorem integral_heatKernel_mul_le_of_nonneg_Ioo
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hnonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hcd : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u τ) y)
    (hdiff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, DifferentiableAt ℝ (fun r ↦ u r y) τ)
    (hheat : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, deriv (fun r ↦ u r y) τ = Δ (u τ) y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x : EuclideanSpace ℝ ι) :
    ∫ y, heatKernel (t - s) (x - y) * u s y ≤ u t x :=
  (integrable_and_integral_heatKernel_mul_le_of_nonneg_Ioo hcont hnonneg hcd hdiff hheat
    hs hst ht x).2

/-- **Global Gaussian-weighted `L¹` integrability (`(0, T]` slab form).** If `u ≥ 0` is continuous
on `[0, T] × ℝⁿ` and solves `∂ₜ u = Δ u` on `(0, T] × ℝⁿ` with no spatial growth assumption, then
`y ↦ heatKernel (t - s) (x - y) * u s y` is Lebesgue integrable on `ℝⁿ` for all `0 ≤ s < t ≤ T` and
`x : ℝⁿ`. -/
theorem integrable_heatKernel_mul_of_nonneg
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hnonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hcd : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, ContDiffAt ℝ 2 (u τ) y)
    (hdiff : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, DifferentiableAt ℝ (fun r ↦ u r y) τ)
    (hheat : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, deriv (fun r ↦ u r y) τ = Δ (u τ) y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x : EuclideanSpace ℝ ι) :
    Integrable (fun y ↦ heatKernel (t - s) (x - y) * u s y) volume :=
  integrable_heatKernel_mul_of_nonneg_Ioo hcont hnonneg
    (fun _ hτ ↦ hcd (Ioo_subset_Ioc_self hτ)) (fun _ hτ ↦ hdiff (Ioo_subset_Ioc_self hτ))
    (fun _ hτ ↦ hheat (Ioo_subset_Ioc_self hτ)) hs hst ht x

/-- **Global Gaussian lower convolution bound (`(0, T]` slab form).** If `u ≥ 0` is continuous on
`[0, T] × ℝⁿ` and solves `∂ₜ u = Δ u` on `(0, T] × ℝⁿ` with no spatial growth assumption, then
`∫ y, heatKernel (t - s) (x - y) * u s y ≤ u t x` for all `0 ≤ s < t ≤ T` and `x : ℝⁿ`. -/
theorem integral_heatKernel_mul_le_of_nonneg
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hnonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hcd : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, ContDiffAt ℝ 2 (u τ) y)
    (hdiff : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, DifferentiableAt ℝ (fun r ↦ u r y) τ)
    (hheat : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, deriv (fun r ↦ u r y) τ = Δ (u τ) y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x : EuclideanSpace ℝ ι) :
    ∫ y, heatKernel (t - s) (x - y) * u s y ≤ u t x :=
  integral_heatKernel_mul_le_of_nonneg_Ioo hcont hnonneg
    (fun _ hτ ↦ hcd (Ioo_subset_Ioc_self hτ)) (fun _ hτ ↦ hdiff (Ioo_subset_Ioc_self hτ))
    (fun _ hτ ↦ hheat (Ioo_subset_Ioc_self hτ)) hs hst ht x

/-- Top-slice specialization of `integral_heatKernel_mul_le_of_nonneg`: for every `t ∈ [0, T)` and
`x : ℝⁿ`, `∫ y, heatKernel (T - t) (x - y) * u t y ≤ u T x`. -/
theorem integral_heatKernel_sub_mul_le_top_of_nonneg
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hnonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hcd : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, ContDiffAt ℝ 2 (u τ) y)
    (hdiff : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, DifferentiableAt ℝ (fun r ↦ u r y) τ)
    (hheat : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, deriv (fun r ↦ u r y) τ = Δ (u τ) y)
    (ht : t ∈ Ico 0 T) (x : EuclideanSpace ℝ ι) :
    ∫ y, heatKernel (T - t) (x - y) * u t y ≤ u T x :=
  integral_heatKernel_mul_le_of_nonneg hcont hnonneg hcd hdiff hheat ht.1 ht.2 le_rfl x

/-- **Instantaneous strong positivity (open-slab `(0, T)` form).** If `u ≥ 0` solves `∂ₜu = Δu` on
`(0, T) × ℝⁿ`, is continuous on `[0, T] × ℝⁿ`, and satisfies `0 < u s y₀` at some `s ∈ [0, T)` and
`y₀ : ℝⁿ`, then `0 < u t x` for all `t ∈ (s, T]` and all `x : ℝⁿ`. -/
theorem pos_of_nonneg_of_pos_Ioo {y₀ : EuclideanSpace ℝ ι}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hnonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hcd : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u τ) y)
    (hdiff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, DifferentiableAt ℝ (fun r ↦ u r y) τ)
    (hheat : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, deriv (fun r ↦ u r y) τ = Δ (u τ) y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hpos₀ : 0 < u s y₀) (x : EuclideanSpace ℝ ι) :
    0 < u t x := by
  have hs_mem : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_slice hcont hs_mem).continuousAt (x := y₀)) (u s y₀ / 2) (half_pos hpos₀)
  have hts_pos : 0 < t - s := sub_pos.mpr hst; set r₁ : ℝ := r / 2
  have hr₁_pos : 0 < r₁ := half_pos hr_pos
  obtain ⟨y_min, _, hy_min⟩ := (isCompact_closedBall y₀ r₁).exists_isMinOn
    ⟨y₀, Metric.mem_closedBall_self hr₁_pos.le⟩
    (((contDiff_heatKernel (t - s) (k := 0)).continuous).comp
      ((continuous_const (y := x)).sub continuous_id)).continuousOn
  obtain ⟨hf_int, hf_le⟩ := integrable_and_integral_heatKernel_mul_le_of_nonneg_Ioo
    hcont hnonneg hcd hdiff hheat hs hst ht x
  set c₀ : ℝ := heatKernel (t - s) (x - y_min) * (u s y₀ / 2)
  have h1 : 0 < ∫ _ in Metric.ball y₀ r₁, c₀ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
    exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hr₁_pos).ne'
      (measure_ball_lt_top (x := y₀) (r := r₁)).ne)
      (mul_pos (heatKernel_pos hts_pos (x - y_min)) (half_pos hpos₀))
  have h2 : (∫ _ in Metric.ball y₀ r₁, c₀) ≤
      ∫ y in Metric.ball y₀ r₁, heatKernel (t - s) (x - y) * u s y :=
    setIntegral_mono_on (integrableOn_const (measure_ball_lt_top (x := y₀) (r := r₁)).ne)
      hf_int.integrableOn measurableSet_ball fun y hy ↦ by
        have hd := hr_ball (lt_trans (Metric.mem_ball.mp hy) (half_lt_self hr_pos))
        rw [Real.dist_eq, abs_lt] at hd
        exact mul_le_mul (hy_min (Metric.ball_subset_closedBall hy)) (by linarith)
          (half_pos hpos₀).le (heatKernel_pos hts_pos _).le
  exact h1.trans_le (h2.trans ((setIntegral_le_integral hf_int
    (ae_of_all _ fun y ↦ mul_nonneg (heatKernel_pos hts_pos _).le (hnonneg hs_mem y))).trans hf_le))

/-- **Instantaneous strong positivity (`(0, T]` slab form).** If `u ≥ 0` is continuous on
`[0, T] × ℝⁿ`, solves `∂ₜ u = Δ u` on `(0, T] × ℝⁿ`, and satisfies `0 < u s y₀` at some
`s ∈ [0, T)` and `y₀ : ℝⁿ`, then `0 < u t x` for all `t ∈ (s, T]` and all `x : ℝⁿ`. -/
theorem pos_of_nonneg_of_pos {y₀ : EuclideanSpace ℝ ι}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hnonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hcd : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, ContDiffAt ℝ 2 (u τ) y)
    (hdiff : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, DifferentiableAt ℝ (fun r ↦ u r y) τ)
    (hheat : ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ y, deriv (fun r ↦ u r y) τ = Δ (u τ) y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hpos₀ : 0 < u s y₀) (x : EuclideanSpace ℝ ι) :
    0 < u t x :=
  pos_of_nonneg_of_pos_Ioo hcont hnonneg
    (fun _ hτ ↦ hcd (Ioo_subset_Ioc_self hτ)) (fun _ hτ ↦ hdiff (Ioo_subset_Ioc_self hτ))
    (fun _ hτ ↦ hheat (Ioo_subset_Ioc_self hτ)) hs hst ht hpos₀ x

end WidderLowerConvolution

/-! ### Widder's nonnegative Cauchy uniqueness and Gauss–Weierstrass representation -/

section SlabExtension

variable {X : Type*} [TopologicalSpace X] {u v : ℝ → X → ℝ} {T : ℝ}

private lemma eq_on_Icc_of_eq_on_Ico
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hinit : ∀ x, u 0 x = v 0 x) (hIco : ∀ s ∈ Ico 0 T, ∀ x, u s x = v s x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = v t x := by
  rcases le_or_gt T 0 with hT | hT
  · intro t ht x; rcases hT.lt_or_eq with hneg | rfl
    · linarith [ht.1, ht.2]
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact hinit x
  · intro t ht x; rcases ht.2.lt_or_eq with hlt | rfl
    · exact hIco t ⟨ht.1, hlt⟩ x
    · have hle1 := TauCeti.le_of_continuousOn_of_forall_mem_Ico_le (u := u - v) (m := 0)
        ((hucont.sub hvcont).congr fun _ _ ↦ rfl) (mem_univ x) (sub_nonpos.mpr (hinit x).le)
        (fun s hs ↦ sub_nonpos.mpr (hIco s hs x).le) ⟨hT.le, le_rfl⟩
      have hle2 := TauCeti.le_of_continuousOn_of_forall_mem_Ico_le (u := v - u) (m := 0)
        ((hvcont.sub hucont).congr fun _ _ ↦ rfl) (mem_univ x) (sub_nonpos.mpr (hinit x).ge)
        (fun s hs ↦ sub_nonpos.mpr (hIco s hs x).ge) ⟨hT.le, le_rfl⟩
      simp only [Pi.sub_apply] at hle1 hle2; linarith

end SlabExtension

section WidderUniquenessAndRepresentation

variable {ι : Type*} [Fintype ι] {u v : ℝ → EuclideanSpace ℝ ι → ℝ} {T : ℝ}
local notation "Euc" => EuclideanSpace ℝ ι

private lemma laplacian_sub_left (χ : Euc → ℝ) (x y : Euc) :
    Δ (fun z ↦ χ (x - z)) y = Δ χ (x - y) :=
  congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right
    (AffineIsometryEquiv.constVSub ℝ x) χ) y

private lemma integrable_sub_mul_of_hasCompactSupport {χ g : Euc → ℝ}
    (hχc : HasCompactSupport χ) (hχ_cont : Continuous χ) (hg_cont : Continuous g) (x : Euc) :
    Integrable (fun y ↦ χ (x - y) * g y) volume := by
  simpa only [lsmul_apply, smul_eq_mul, sub_sub_cancel] using
    ((hχc.convolutionExists_left (lsmul ℝ ℝ) hχ_cont
      (hg_cont.locallyIntegrable (μ := volume)) x).integrable).comp_sub_left x

private lemma laplacian_mollify_eq {χ u_t : Euc → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hu_t : ContDiff ℝ 2 u_t) (x : Euc) :
    Δ (χ ⋆[lsmul ℝ ℝ, volume] u_t) x = (Δ χ ⋆[lsmul ℝ ℝ, volume] u_t) x := by
  have hflip : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by ext; simp
  rw [← convolution_symm (lsmul ℝ ℝ) hflip, hχc.laplacian_convolution_right (lsmul ℝ ℝ)
    hu_t.continuous.locallyIntegrable (hχ.of_le (by simp)), convolution_symm (lsmul ℝ ℝ) hflip]

private lemma integral_chi_mul_laplacian_eq {χ u_t : Euc → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hu_t : ContDiff ℝ 2 u_t) (x : Euc) :
    ∫ z, χ z * Δ u_t (x - z) = (Δ χ ⋆[lsmul ℝ ℝ, volume] u_t) x := by
  set ψ : Euc → ℝ := fun y ↦ χ (x - y)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (c := 0)).mp hχc.isCompact.isBounded
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R) fun y hy ↦ by
      have hxyR := hR (subset_tsupport χ hy); rw [Metric.mem_closedBall, dist_zero_right] at hxyR
      rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  let φ : 𝓓((⊤ : TopologicalSpace.Opens Euc), ℝ) :=
    ⟨ψ, hχ.comp (contDiff_const.sub contDiff_id), hψc, subset_univ _⟩
  have hL : (Δ χ ⋆[lsmul ℝ ℝ, volume] u_t) x = ∫ y, Δ (φ : Euc → ℝ) y • u_t y := by
    rw [convolution_def, ← MeasureTheory.integral_sub_left_eq_self
      (fun y ↦ Δ (φ : Euc → ℝ) y • u_t y) volume x]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      change Δ χ z * u_t (x - z) = Δ ψ (x - z) * u_t (x - z)
      rw [laplacian_sub_left χ x (x - z), sub_sub_cancel])
  have hR2 : ∫ z, χ z * Δ u_t (x - z) = ∫ y, (φ : Euc → ℝ) y • Δ u_t y := by
    rw [← MeasureTheory.integral_sub_left_eq_self (fun y ↦ (φ : Euc → ℝ) y • Δ u_t y) volume x]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      change χ z * Δ u_t (x - z) = ψ (x - z) * Δ u_t (x - z); simp [ψ])
  rw [hR2, ← hu_t.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
    (Ω := ⊤) (μ := volume) φ, hL]

private lemma hasDerivAt_mollify_time {χ : Euc → ℝ} {t₀ : ℝ} {x : Euc} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiff ℝ 2 (u t))
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ y, DifferentiableAt ℝ (fun s ↦ u s y) t)
    (hudcont : ContinuousOn (fun p : ℝ × Euc ↦ deriv (fun s ↦ u s p.2) p.1) (Ioo 0 T ×ˢ univ))
    (huheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ y, deriv (fun s ↦ u s y) t = Δ (u t) y) (ht₀ : t₀ ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ (χ ⋆[lsmul ℝ ℝ, volume] u s) x)
      (Δ (χ ⋆[lsmul ℝ ℝ, volume] u t₀) x) t₀ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (c := 0)).mp hχc.isCompact.isBounded
  set r : ℝ := min (t₀ / 2) ((T - t₀) / 2)
  have hr : 0 < r := lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2))
  have hsub_Ioo : Metric.closedBall t₀ r ⊆ Ioo 0 T := fun s hs ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
    exact ⟨by linarith [min_le_left (t₀ / 2) ((T - t₀) / 2)],
      by linarith [min_le_right (t₀ / 2) ((T - t₀) / 2)]⟩
  obtain ⟨Md, hMd⟩ := ((isCompact_closedBall t₀ r).prod
    (isCompact_closedBall x (max R 0 + 1))).exists_bound_of_continuousOn
    (hudcont.mono (prod_mono hsub_Ioo (subset_univ _)))
  rw [laplacian_mollify_eq hχ hχc (hucd ht₀) x, ← integral_chi_mul_laplacian_eq hχ hχc (hucd ht₀) x]
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hr)
    (F' := fun s z ↦ χ z * deriv (fun τ ↦ u τ (x - z)) s) (bound := fun z ↦ ‖χ z‖ * Md)
    ?_ ?_ ?_ ?_ ((hχ.continuous.integrable_of_hasCompactSupport hχc).norm.mul_const Md)
    ?_).2.congr_deriv (integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [huheat ht₀ _]))
  · filter_upwards [Metric.ball_mem_nhds t₀ hr] with s hs
    exact (hχ.continuous.mul ((hucd (hsub_Ioo (Metric.ball_subset_closedBall hs))).continuous.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact (hχc.convolutionExists_left (lsmul ℝ ℝ) hχ.continuous
      (hucd ht₀).continuous.locallyIntegrable x).integrable
  · exact (hχ.continuous.mul (hudcont.comp_continuous
      (continuous_const.prodMk (continuous_const.sub continuous_id))
      fun _ ↦ ⟨ht₀, mem_univ _⟩)).aestronglyMeasurable
  · refine ae_of_all _ fun z s hs ↦ ?_; rw [norm_mul]; by_cases hz : χ z = 0
    · simp [hz]
    · have hzR : ‖z‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          hR (subset_tsupport χ (Function.mem_support.mpr hz))
      exact mul_le_mul_of_nonneg_left (hMd (s, x - z) ⟨Metric.ball_subset_closedBall hs, by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        linarith [le_max_left R 0]⟩) (norm_nonneg _)
  · exact ae_of_all _ fun z s hs ↦
      (hudiff (hsub_Ioo (Metric.ball_subset_closedBall hs)) (x - z)).hasDerivAt.const_mul (χ z)

private lemma continuousOn_and_exp_bound_mollify {χ : Euc → ℝ} {T₁ : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ_nonneg : ∀ z, 0 ≤ χ z)
    (hχ_supp : tsupport χ ⊆ Metric.closedBall 0 1)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hunonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ y, 0 ≤ u τ y)
    (hucd : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ContDiff ℝ 2 (u τ))
    (hudiff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, DifferentiableAt ℝ (fun s ↦ u s y) τ)
    (huheat : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ y, deriv (fun s ↦ u s y) τ = Δ (u τ) y)
    (hT₁ : 0 < T₁) (hT₁T : T₁ < T) :
    ContinuousOn (Function.uncurry fun t x ↦ (χ ⋆[lsmul ℝ ℝ, volume] u t) x) (Icc 0 T₁ ×ˢ univ) ∧
      ∃ M ≥ 0, ∀ ⦃t⦄, t ∈ Icc 0 T₁ → ∀ x,
        |(χ ⋆[lsmul ℝ ℝ, volume] u t) x| ≤ M * Real.exp (1 / (2 * (T - T₁)) * ‖x‖ ^ 2) := by
  have hχi : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hχc
  have hcont_moll : ContinuousOn (Function.uncurry fun t x ↦ (χ ⋆[lsmul ℝ ℝ, volume] u t) x)
      (Icc 0 T₁ ×ˢ univ) := fun ⟨t₀, x₀⟩ hp₀ ↦ by
    set S : Set (ℝ × Euc) := Icc 0 T₁ ×ˢ Metric.closedBall x₀ 1
    obtain ⟨Mu, hMu⟩ := (isCompact_Icc.prod
      (isCompact_closedBall x₀ 2)).exists_bound_of_continuousOn
        (hucont.mono (prod_mono (Icc_subset_Icc_right hT₁T.le) (subset_univ _)))
    have hcont_S : Continuous (fun p : S ↦ (χ ⋆[lsmul ℝ ℝ, volume] u p.1.1) p.1.2) := by
      simp only [convolution_def, lsmul_apply, smul_eq_mul]
      refine continuous_of_dominated (bound := fun z ↦ ‖χ z‖ * Mu)
        (fun p ↦ (hχ.continuous.mul ((continuous_slice hucont ⟨p.2.1.1, p.2.1.2.trans hT₁T.le⟩).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (fun p ↦ ae_of_all _ fun z ↦ ?_) (hχi.norm.mul_const Mu)
        (ae_of_all _ fun z ↦ continuous_const.mul (hucont.comp_continuous
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).sub continuous_const))
          fun p ↦ ⟨⟨p.2.1.1, p.2.1.2.trans hT₁T.le⟩, mem_univ _⟩))
      rw [norm_mul]; by_cases hz : χ z = 0
      · simp [hz]
      · have hz1 : ‖z‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hχ_supp (subset_tsupport χ (Function.mem_support.mpr hz))
        have hx1 : ‖p.1.2 - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using p.2.2
        exact mul_le_mul_of_nonneg_left (hMu (p.1.1, p.1.2 - z) ⟨p.2.1, by
          rw [Metric.mem_closedBall, dist_eq_norm, show p.1.2 - z - x₀ = (p.1.2 - x₀) - z by abel]
          exact (norm_sub_le _ _).trans (by linarith)⟩) (norm_nonneg _)
    exact ((continuousOn_iff_continuous_domRestrict.mpr hcont_S :
      ContinuousOn (Function.uncurry fun t x ↦ (χ ⋆[lsmul ℝ ℝ, volume] u t) x) S) (t₀, x₀)
      ⟨hp₀.1, Metric.mem_closedBall_self zero_le_one⟩).mono_of_mem_nhdsWithin (by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact Filter.prod_mem_prod self_mem_nhdsWithin (Metric.closedBall_mem_nhds x₀ one_pos))
  obtain ⟨Mχ, hMχ⟩ := hχc.isCompact.exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hMχ_all : ∀ z, χ z ≤ max Mχ 0 := fun z ↦ by
    by_cases hz : z ∈ tsupport χ
    · exact (Real.le_norm_self _).trans ((hMχ z hz).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hz]; exact le_max_right _ _
  set δ := T - T₁; have hδ_pos : 0 < δ := sub_pos.mpr hT₁T; have hT_pos : 0 < T := hT₁.trans hT₁T
  set C_K : ℝ := (4 * Real.pi * T) ^ ((Fintype.card ι : ℝ) / 2)
  set M_tot : ℝ := max Mχ 0 * Real.exp (1 / (2 * δ)) * (C_K * u T 0)
  refine ⟨hcont_moll, M_tot, by have := hunonneg ⟨hT_pos.le, le_rfl⟩ 0; positivity, fun t ht x ↦ ?_⟩
  have ht_mem : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hT₁T.le⟩
  have hmoll_nn : 0 ≤ (χ ⋆[lsmul ℝ ℝ, volume] u t) x := by
    rw [convolution_def]; exact integral_nonneg fun z ↦ mul_nonneg (hχ_nonneg z) (hunonneg ht_mem _)
  rw [abs_of_nonneg hmoll_nn, convolution_lsmul_eq]
  obtain ⟨hK_int, hK_le⟩ := integrable_and_integral_heatKernel_mul_le_of_nonneg_Ioo hucont hunonneg
    (fun _ hτ y ↦ (hucd hτ).contDiffAt) hudiff huheat ht.1 (ht.2.trans_lt hT₁T) le_rfl 0
  have hint_lhs : Integrable (fun y ↦ χ (x - y) * u t y) volume :=
    integrable_sub_mul_of_hasCompactSupport hχc hχ.continuous (continuous_slice hucont ht_mem) x
  refine ((integral_mono hint_lhs (hK_int.const_mul
    (max Mχ 0 * Real.exp (1 / (2 * δ)) * Real.exp (1 / (2 * δ) * ‖x‖ ^ 2) * C_K))
    fun y ↦ ?_).trans_eq (integral_const_mul _ _)).trans
    ((mul_le_mul_of_nonneg_left hK_le (by positivity)).trans_eq (by simp only [M_tot]; ring))
  by_cases hxy0 : χ (x - y) = 0
  · rw [hxy0, zero_mul]; exact mul_nonneg (by positivity)
      (mul_nonneg (heatKernel_pos (by linarith [ht.2]) _).le (hunonneg ht_mem y))
  · have hxy1 : ‖x - y‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hχ_supp (subset_tsupport χ (Function.mem_support.mpr hxy0))
    have hy_sq : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 := by
      have h1 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa [sub_sub_cancel] using norm_sub_le x (x - y)
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg y]
    have hTt_pos : 0 < T - t := lt_of_lt_of_le hδ_pos (by simp only [δ]; linarith [ht.2])
    have hexp_1 : 1 ≤ Real.exp (1 / (2 * δ)) * Real.exp (1 / (2 * δ) * ‖x‖ ^ 2) *
        Real.exp (-‖0 - y‖ ^ 2 / (4 * (T - t))) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff, zero_sub, norm_neg, neg_div]
      have hdiv1 : ‖y‖ ^ 2 / (4 * (T - t)) ≤ (2 * ‖x‖ ^ 2 + 2) / (4 * δ) :=
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by simp only [δ]; linarith [ht.2])).trans
            (div_le_div_of_nonneg_right hy_sq (by positivity))
      linarith [show 1 / (2 * δ) + 1 / (2 * δ) * ‖x‖ ^ 2 = (2 * ‖x‖ ^ 2 + 2) / (4 * δ) by
        field_simp; ring]
    have hpow_1 : 1 ≤ C_K * (4 * Real.pi * (T - t)) ^ (-(Module.finrank ℝ Euc : ℝ) / 2) := by
      rw [finrank_euclideanSpace, neg_div, Real.rpow_neg (by positivity)]
      refine (le_mul_inv_iff₀ (by positivity)).mpr ?_; rw [one_mul]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos, ht.1]) (by positivity)
    have hK_prod : 1 ≤ Real.exp (1 / (2 * δ)) * Real.exp (1 / (2 * δ) * ‖x‖ ^ 2) * C_K *
        heatKernel (T - t) (0 - y) := by
      rw [heatKernel_apply]; exact (one_mul (1 : ℝ)).symm.le.trans
        ((mul_le_mul hpow_1 hexp_1 zero_le_one (by positivity)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_right ((mul_one (max Mχ 0)) ▸ hMχ_all (x - y) |>.trans
      (mul_le_mul_of_nonneg_left hK_prod (le_max_right _ _)))
      (hunonneg ht_mem y)).trans_eq (by ring)

private lemma continuous_integral_heatKernel_mul {g : Euc → ℝ} {t : ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ y, 0 ≤ g y) (ht : 0 < t)
    (hgi : Integrable (fun y ↦ heatKernel (2 * t) (0 - y) * g y) volume) :
    Continuous (fun x ↦ ∫ y, heatKernel t (x - y) * g y) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  set B : ℝ := (2 : ℝ) ^ ((Module.finrank ℝ Euc : ℝ) / 2) * Real.exp ((‖x₀‖ + 1) ^ 2 / (4 * t))
  refine continuousAt_of_dominated
    (Eventually.of_forall fun x ↦ ((((contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).mul hg_cont).aestronglyMeasurable))
    ?_ (hgi.const_mul B)
    (ae_of_all _ fun y ↦ ((((contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_id.sub (continuous_const (y := y)))).mul
      (continuous_const (y := g y)))).continuousAt)
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  refine ae_of_all _ fun y ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos ht _).le (hg_nonneg y))]
  have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hx; linarith [norm_sub_norm_le x x₀]
  have had := heatKernel_add_le ht (-y) x; rw [neg_add_eq_sub, ← zero_sub y] at had
  have hexp : Real.exp (‖x‖ ^ 2 / (4 * t)) ≤ Real.exp ((‖x₀‖ + 1) ^ 2 / (4 * t)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg x) hx_le 2) (by positivity))
  exact (mul_le_mul_of_nonneg_right (had.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (by positivity)) (heatKernel_pos (by positivity) _).le))
    (hg_nonneg y)).trans_eq (by simp only [B]; ring)

private lemma lintegral_ofReal_mul_integral_eq {K₁ K₂ g : Euc → ℝ} (hK₁_nn : ∀ z, 0 ≤ K₁ z)
    (hK₂_nn : ∀ z, 0 ≤ K₂ z) (hg_nn : ∀ y, 0 ≤ g y)
    (h_inner : ∀ w, Integrable (fun y ↦ K₂ (w - y) * g y) volume) (x : Euc) :
    (∫⁻ z, ENNReal.ofReal (K₁ (x - z) * ∫ y, K₂ (z - y) * g y)) =
      ∫⁻ u, ∫⁻ v, ENNReal.ofReal (K₁ u) * ENNReal.ofReal (K₂ v) *
        ENNReal.ofReal (g (x - u - v)) := by
  rw [← MeasureTheory.lintegral_sub_left_eq_self _ x]
  refine lintegral_congr fun u ↦ ?_
  rw [sub_sub_cancel, ENNReal.ofReal_mul (hK₁_nn u), ofReal_integral_eq_lintegral_ofReal
    (h_inner (x - u)) (ae_of_all _ fun y ↦ mul_nonneg (hK₂_nn _) (hg_nn y)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← MeasureTheory.lintegral_sub_left_eq_self _ (x - u)]
  exact lintegral_congr fun v ↦ by rw [sub_sub_cancel, ENNReal.ofReal_mul (hK₂_nn v), mul_assoc]

private lemma integral_mul_integral_eq_conv {K₁ K₂ g : Euc → ℝ} {C₁ : ℝ}
    (hK₁_c : Continuous K₁) (hK₂_c : Continuous K₂) (hg_c : Continuous g)
    (hK₁_nn : ∀ z, 0 ≤ K₁ z) (hK₂_nn : ∀ z, 0 ≤ K₂ z) (hg_nn : ∀ y, 0 ≤ g y)
    (hK₁_bdd : ∀ z, K₁ z ≤ C₁) (hK₂_i : Integrable K₂ volume)
    (h_inner : ∀ w, Integrable (fun y ↦ K₂ (w - y) * g y) volume) (x : Euc)
    (h_rhs : Integrable (fun y ↦ (K₁ ⋆[lsmul ℝ ℝ, volume] K₂) (x - y) * g y) volume) :
    ∫ z, K₁ (x - z) * (∫ y, K₂ (z - y) * g y) =
      ∫ y, (K₁ ⋆[lsmul ℝ ℝ, volume] K₂) (x - y) * g y := by
  have h1 : ∫ z, K₁ (x - z) * (∫ y, K₂ (z - y) * g y) =
      (∫⁻ z, ENNReal.ofReal (K₁ (x - z) * ∫ y, K₂ (z - y) * g y)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ mul_nonneg (hK₁_nn _)
      (integral_nonneg fun y ↦ mul_nonneg (hK₂_nn _) (hg_nn y)))
      (((hK₁_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        (StronglyMeasurable.integral_prod_right
          ((hK₂_c.comp (continuous_fst.sub continuous_snd)).mul
            (hg_c.comp continuous_snd)).stronglyMeasurable).aestronglyMeasurable)
  have h2 : ∫ y, (K₁ ⋆[lsmul ℝ ℝ, volume] K₂) (x - y) * g y =
      (∫⁻ y, ENNReal.ofReal ((K₁ ⋆[lsmul ℝ ℝ, volume] K₂) (x - y) * g y)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ mul_nonneg
      (by rw [convolution_def]; exact integral_nonneg fun z ↦ mul_nonneg (hK₁_nn _) (hK₂_nn _))
      (hg_nn y)) h_rhs.aestronglyMeasurable
  rw [h1, h2]; congr 1
  have hlhs : (∫⁻ z, ENNReal.ofReal (K₁ (x - z) * ∫ y, K₂ (z - y) * g y)) =
      ∫⁻ z, ∫⁻ y, ENNReal.ofReal (K₁ (x - z)) *
        (ENNReal.ofReal (K₂ (z - y)) * ENNReal.ofReal (g y)) :=
    lintegral_congr fun z ↦ by
      rw [ENNReal.ofReal_mul (hK₁_nn _), ofReal_integral_eq_lintegral_ofReal (h_inner z)
        (ae_of_all _ fun y ↦ mul_nonneg (hK₂_nn _) (hg_nn y)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun y ↦ by rw [ENNReal.ofReal_mul (hK₂_nn _)]
  rw [hlhs, lintegral_lintegral_swap
    ((((hK₁_c.comp (continuous_const.sub continuous_fst)).measurable.ennreal_ofReal).mul
      (((hK₂_c.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).mul
        ((hg_c.comp continuous_snd).measurable.ennreal_ofReal))).aemeasurable)]
  refine lintegral_congr fun y ↦ ?_
  have hconv_z : Integrable (fun z ↦ K₁ (x - z) * K₂ (z - y)) volume :=
    ((hK₂_i.comp_sub_right y).const_mul C₁).mono'
      (((hK₁_c.comp (continuous_const.sub continuous_id)).mul
        (hK₂_c.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ (Real.norm_of_nonneg (mul_nonneg (hK₁_nn _) (hK₂_nn _))).symm ▸
        mul_le_mul_of_nonneg_right (hK₁_bdd _) (hK₂_nn _))
  have hconv_eq : (K₁ ⋆[lsmul ℝ ℝ, volume] K₂) (x - y) = ∫ z, K₁ (x - z) * K₂ (z - y) := by
    rw [convolution_def, ← MeasureTheory.integral_sub_left_eq_self _ volume x]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [lsmul_apply, smul_eq_mul]; congr 2; abel)
  symm; rw [hconv_eq, ENNReal.ofReal_mul (integral_nonneg fun z ↦ mul_nonneg (hK₁_nn _) (hK₂_nn _)),
    ofReal_integral_eq_lintegral_ofReal hconv_z
      (ae_of_all _ fun z ↦ mul_nonneg (hK₁_nn _) (hK₂_nn _)),
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun z ↦ by rw [ENNReal.ofReal_mul (hK₁_nn _), mul_assoc]

private lemma integral_heatKernel_mul_mollify_eq {χ g : Euc → ℝ} {t : ℝ} (ht : 0 < t)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ) (hχ_nn : ∀ v, 0 ≤ χ v)
    (hg_c : Continuous g) (hg_nn : ∀ w, 0 ≤ g w)
    (hF_int : ∀ z, Integrable (fun w ↦ heatKernel t (z - w) * g w) volume)
    (hF_cont : Continuous (fun z ↦ ∫ w, heatKernel t (z - w) * g w)) (x : Euc)
    (huχ_int : Integrable (fun y ↦ heatKernel t (x - y) * (χ ⋆[lsmul ℝ ℝ, volume] g) y) volume) :
    ∫ y, heatKernel t (x - y) * (χ ⋆[lsmul ℝ ℝ, volume] g) y =
      (χ ⋆[lsmul ℝ ℝ, volume] fun z ↦ ∫ w, heatKernel t (z - w) * g w) x := by
  have hχg_int : ∀ y, Integrable (fun w ↦ χ (y - w) * g w) volume :=
    integrable_sub_mul_of_hasCompactSupport hχ_cpt hχ_cd.continuous hg_c
  have hrhs_int : Integrable (fun z ↦ χ (x - z) * ∫ w, heatKernel t (z - w) * g w) volume :=
    integrable_sub_mul_of_hasCompactSupport hχ_cpt hχ_cd.continuous hF_cont x
  have hχg_nn : ∀ y, 0 ≤ (χ ⋆[lsmul ℝ ℝ, volume] g) y := fun y ↦ by
    rw [convolution_lsmul_eq]; exact integral_nonneg fun w ↦ mul_nonneg (hχ_nn _) (hg_nn w)
  have h1 : ∫ y, heatKernel t (x - y) * (χ ⋆[lsmul ℝ ℝ, volume] g) y =
      (∫⁻ y, ENNReal.ofReal (heatKernel t (x - y) * ∫ w, χ (y - w) * g w)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ mul_nonneg
      (heatKernel_pos ht _).le (hχg_nn y)) huχ_int.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun y ↦ by rw [convolution_lsmul_eq]
  have h2 : (χ ⋆[lsmul ℝ ℝ, volume] fun z ↦ ∫ w, heatKernel t (z - w) * g w) x =
      (∫⁻ z, ENNReal.ofReal (χ (x - z) * ∫ w, heatKernel t (z - w) * g w)).toReal := by
    rw [convolution_lsmul_eq]
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ mul_nonneg (hχ_nn _)
      (integral_nonneg fun w ↦ mul_nonneg (heatKernel_pos ht _).le (hg_nn w)))
      hrhs_int.aestronglyMeasurable
  rw [h1, h2, lintegral_ofReal_mul_integral_eq (fun u ↦ (heatKernel_pos ht u).le) hχ_nn hg_nn
      hχg_int x, lintegral_ofReal_mul_integral_eq hχ_nn (fun v ↦ (heatKernel_pos ht v).le) hg_nn
      hF_int x]; congr 1
  rw [lintegral_lintegral_swap
    ((((contDiff_heatKernel t (k := 0)).continuous.comp
      continuous_fst).measurable.ennreal_ofReal.mul
      ((hχ_cd.continuous.comp continuous_snd).measurable.ennreal_ofReal)).mul
      ((hg_c.comp ((continuous_const.sub continuous_fst).sub
        continuous_snd)).measurable.ennreal_ofReal)).aemeasurable]
  exact lintegral_congr fun v ↦ lintegral_congr fun u ↦ by rw [sub_right_comm x u v]; ring

private lemma eq_integral_heatKernel_mul_of_nonneg_short {t : ℝ}
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hunonneg : ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ x, 0 ≤ u τ x)
    (hucd : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ContDiff ℝ 2 (u τ))
    (hudiff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) τ)
    (hudcont : ContinuousOn (fun p : ℝ × Euc ↦ deriv (fun s ↦ u s p.2) p.1) (Ioo 0 T ×ˢ univ))
    (huheat : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) τ = Δ (u τ) x)
    (ht : 0 < t) (h9t : 9 * t < T) (x : Euc) : u t x = ∫ y, heatKernel t (x - y) * u 0 y := by
  have hT_pos : 0 < T := by linarith
  refine le_antisymm ?_ (by simpa only [sub_zero] using
    (integral_heatKernel_mul_le_of_nonneg_Ioo hucont hunonneg
      (fun _ hτ y ↦ (hucd hτ).contDiffAt) hudiff huheat le_rfl ht (by linarith) x))
  set δ : ℝ := T - t; have hδ : 0 < δ := by simp only [δ]; linarith
  set A : ℝ := 1 / (2 * δ); have hA : 0 < A := by positivity
  set α : ℝ := 2 * A; have hα : 0 < α := by positivity
  have h4αt : 4 * α * t < 1 := by
    rw [show 4 * α * t = 4 * t / δ by simp only [α, A]; field_simp, div_lt_one hδ]; linarith
  have hg_cont : Continuous (u 0) := continuous_slice hucont ⟨le_rfl, hT_pos.le⟩
  have hg_nn : ∀ y, 0 ≤ u 0 y := hunonneg ⟨le_rfl, hT_pos.le⟩
  have hF_int : ∀ z, Integrable (fun w ↦ heatKernel t (z - w) * u 0 w) volume := fun z ↦ by
    simpa only [sub_zero] using (integrable_heatKernel_mul_of_nonneg_Ioo hucont hunonneg
      (fun _ hτ y ↦ (hucd hτ).contDiffAt) hudiff huheat le_rfl ht (by linarith) z)
  set F : Euc → ℝ := fun z ↦ ∫ w, heatKernel t (z - w) * u 0 w
  have hF_cont : Continuous F := continuous_integral_heatKernel_mul hg_cont hg_nn ht
    (by simpa only [sub_zero] using (integrable_heatKernel_mul_of_nonneg_Ioo hucont hunonneg
      (fun _ hτ y ↦ (hucd hτ).contDiffAt) hudiff huheat le_rfl (by positivity) (by linarith) 0))
  set ρ : ℕ → ContDiffBump (0 : Euc) := ContDiffBump.shrinking one_pos
  have hstep_n : ∀ n : ℕ, ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] u t) x ≤
      ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] F) x := fun n ↦ by
    set χ : Euc → ℝ := (ρ n).normed volume
    have hχ_cd : ContDiff ℝ ∞ χ := (ρ n).contDiff_normed
    have hχ_cpt : HasCompactSupport χ := (ρ n).hasCompactSupport_normed
    have hχ_nn : ∀ z, 0 ≤ χ z := (ρ n).nonneg_normed
    have hχ_supp : tsupport χ ⊆ Metric.closedBall 0 1 := by
      rw [(ρ n).tsupport_normed_eq]; refine Metric.closedBall_subset_closedBall ?_
      simp only [ρ, ContDiffBump.rOut_shrinking]; exact div_le_self zero_le_one (by simp)
    obtain ⟨hu_mcont, M, hM, hub⟩ := continuousOn_and_exp_bound_mollify hχ_cd hχ_cpt hχ_nn
      hχ_supp hucont hunonneg hucd hudiff huheat ht (by linarith)
    set u_χ : ℝ → Euc → ℝ := fun s z ↦ (χ ⋆[lsmul ℝ ℝ, volume] u s) z
    have huχ_nn : ∀ ⦃s⦄, s ∈ Icc 0 t → ∀ z, 0 ≤ u_χ s z := fun s hs z ↦ by
      rw [show u_χ s z = (χ ⋆[lsmul ℝ ℝ, volume] u s) z from rfl, convolution_def]
      exact integral_nonneg fun w ↦
        mul_nonneg (hχ_nn w) (hunonneg ⟨hs.1, hs.2.trans (by linarith)⟩ _)
    have huχ_cd : ∀ ⦃s⦄, s ∈ Ioo 0 t → ContDiff ℝ 2 (u_χ s) := fun s hs ↦
      hχ_cpt.contDiff_convolution_left (lsmul ℝ ℝ) (hχ_cd.of_le (by simp))
        (hucd ⟨hs.1, hs.2.trans (by linarith)⟩).continuous.locallyIntegrable
    have huχ_hd : ∀ ⦃s⦄, s ∈ Ioo 0 t → ∀ z, HasDerivAt (fun r ↦ u_χ r z) (Δ (u_χ s) z) s :=
      fun s hs z ↦ hasDerivAt_mollify_time hχ_cd hχ_cpt hucd hudiff hudcont huheat
        ⟨hs.1, hs.2.trans (by linarith)⟩
    have huχ0_cont : Continuous (u_χ 0) := continuous_slice hu_mcont ⟨le_rfl, ht.le⟩
    have huχ_int : Integrable (fun y ↦ heatKernel t (x - y) * u_χ 0 y) volume := by
      simpa only [sub_zero] using (integrable_heatKernel_mul_of_nonneg_Ioo hu_mcont huχ_nn
        (fun s hs z ↦ (huχ_cd hs).contDiffAt) (fun s hs z ↦ (huχ_hd hs z).differentiableAt)
        (fun s hs z ↦ (huχ_hd hs z).deriv) le_rfl ht le_rfl x)
    have hstep_k : ∀ k : ℕ, u_χ t x ≤ (∫ y, heatKernel t (x - y) * u_χ 0 y) +
        M * Real.exp (-A * ((k : ℝ) + 1) ^ 2) * upwardGaussianHeat α t x := fun k ↦ by
      set R : ℝ := (k : ℝ) + 2; set ck : ℝ := M * Real.exp (-A * ((k : ℝ) + 1) ^ 2)
      have hck : 0 ≤ ck := by positivity
      set φk : Euc → ℝ := fun y ↦ radialTentCutoff R 0 y * u_χ 0 y
      have hφ_cont : Continuous φk := (continuous_radialTentCutoff R 0).mul huχ0_cont
      obtain ⟨Mφ, _, hφ_bdd⟩ := exists_norm_radialTentCutoff_mul_le (R := R) (by positivity)
        huχ0_cont (huχ_nn ⟨le_rfl, ht.le⟩) 0
      set vk : ℝ → Euc → ℝ := fun s z ↦ heatCauchyPotential φk s z + ck * upwardGaussianHeat α s z
      have hdiff_ub : HasTychonoffUpperBoundOn (u_χ - vk) t := by
        refine hasTychonoffUpperBoundOn_iff.mpr ⟨M, hM, A, hA.le, fun s hs z ↦ ?_⟩
        have hpot_nn : 0 ≤ heatCauchyPotential φk s z := by
          rw [heatCauchyPotential_def]; exact integral_nonneg fun y ↦ mul_nonneg
            (heatKernel_pos one_pos y).le
            (mul_nonneg (radialTentCutoff_nonneg R 0 _) (huχ_nn ⟨le_rfl, ht.le⟩ _))
        have hup_nn : 0 ≤ ck * upwardGaussianHeat α s z := mul_nonneg hck (upwardGaussianHeat_pos
          (by linarith [mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ 4 * α)]) z).le
        simp only [Pi.sub_apply, vk]; linarith [(le_abs_self _).trans (hub hs z)]
      have hcd_pot : ∀ ⦃s⦄, s ∈ Ioo 0 t → ContDiff ℝ 2 (heatCauchyPotential φk s) := fun s hs ↦ by
        rw [heatCauchyPotential_eq_convolution_fun φk hs.1]
        exact (contDiff_heatKernel_convolution hs.1 (ae_of_all _ hφ_bdd)).of_le (by simp)
      have h1s : ∀ ⦃s⦄, s ∈ Ioo 0 t → 0 < 1 - 4 * α * s := fun s hs ↦ by
        linarith [mul_le_mul_of_nonneg_left hs.2.le (by positivity : 0 ≤ 4 * α)]
      have hvd_k : ∀ ⦃s⦄, s ∈ Ioo 0 t → ∀ z, HasDerivAt (fun r ↦ vk r z)
          (Δ (heatCauchyPotential φk s) z + ck * Δ (upwardGaussianHeat α s : Euc → ℝ) z) s :=
        fun s hs z ↦
        (hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hφ_bdd) hs.1 z).add
          ((hasDerivAt_upwardGaussianHeat (h1s hs) z).const_mul ck)
      have hvk_cont : ContinuousOn (Function.uncurry vk) (Icc 0 t ×ˢ univ) :=
        (continuous_heatCauchyPotential hφ_cont hφ_bdd).continuousOn.add
          (continuousOn_const.mul (continuousOn_uncurry_upwardGaussianHeat hα h4αt))
      have hcmp := le_of_deriv_eq_laplacian_of_hasTychonoffUpperBoundOn_sub hu_mcont hvk_cont
        hdiff_ub (fun s hs z ↦ (huχ_cd hs).contDiffAt)
        (fun s hs z ↦ ((hcd_pot hs).add
          ((contDiff_upwardGaussianHeat α s).const_smul ck)).contDiffAt)
        (fun s hs z ↦ (huχ_hd hs z).differentiableAt)
        (fun s hs z ↦ (hvd_k hs z).differentiableAt) (fun s hs z ↦ (huχ_hd hs z).deriv)
        (fun s hs z ↦ by
          have hcd_u : ContDiff ℝ 2 (upwardGaussianHeat α s : Euc → ℝ) :=
            contDiff_upwardGaussianHeat α s
          exact (hvd_k hs z).deriv.trans (by
            rw [show vk s = heatCauchyPotential φk s +
                fun w ↦ ck • upwardGaussianHeat α s w from rfl,
              (hcd_pot hs).contDiffAt.laplacian_add (hcd_u.const_smul ck).contDiffAt]
            congr 1; exact ((laplacian_smul ck hcd_u.contDiffAt).trans (smul_eq_mul _ _)).symm))
        (fun y ↦ by
          simp only [vk, heatCauchyPotential_of_nonpos φk le_rfl y, upwardGaussianHeat_zero]
          rcases le_or_gt ‖y‖ (R - 1) with hy_in | hy_out
          · rw [show φk y = u_χ 0 y by simp [φk, radialTentCutoff_eq_one_of_le R hy_in]]
            linarith [mul_nonneg hck (Real.exp_pos (α * ‖y‖ ^ 2)).le]
          · have hφ_nn : 0 ≤ φk y :=
              mul_nonneg (radialTentCutoff_nonneg R 0 y) (huχ_nn ⟨le_rfl, ht.le⟩ y)
            have hR1 : (k : ℝ) + 1 < ‖y‖ := by simp only [R] at hy_out; linarith
            have hsq : ((k : ℝ) + 1) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hR1.le 2
            have hub_y : u_χ 0 y ≤ ck * Real.exp (α * ‖y‖ ^ 2) := by
              calc u_χ 0 y ≤ M * Real.exp (A * ‖y‖ ^ 2) :=
                    (le_abs_self _).trans (hub ⟨le_rfl, ht.le⟩ y)
                _ = M * Real.exp (-A * ‖y‖ ^ 2 + α * ‖y‖ ^ 2) := by congr 2; simp only [α]; ring
                _ ≤ M * Real.exp (-A * ((k : ℝ) + 1) ^ 2 + α * ‖y‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM
                _ = ck * Real.exp (α * ‖y‖ ^ 2) := by simp only [ck, Real.exp_add]; ring
            linarith) ⟨ht.le, le_rfl⟩ x
      refine hcmp.trans (add_le_add ?_ le_rfl); rw [heatCauchyPotential_eq_integral_mul φk ht x]
      have hφ_le : ∀ y, heatKernel t (x - y) * φk y ≤ heatKernel t (x - y) * u_χ 0 y := fun y ↦
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (huχ_nn ⟨le_rfl, ht.le⟩ y) (radialTentCutoff_le_one R 0 y))
          (heatKernel_pos ht _).le
      refine integral_mono (huχ_int.mono' ((((contDiff_heatKernel t (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).mul hφ_cont).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)) huχ_int hφ_le
      rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos ht _).le
        (mul_nonneg (radialTentCutoff_nonneg R 0 y) (huχ_nn ⟨le_rfl, ht.le⟩ y)))]
      exact hφ_le y
    have hk1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    have h_atTop : Tendsto (fun k : ℕ ↦ A * ((k : ℝ) + 1) ^ 2) atTop atTop :=
      ((hk1.atTop_mul_atTop₀ hk1).const_mul_atTop hA).congr fun k ↦ by ring
    have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-A * ((k : ℝ) + 1) ^ 2)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_atTop)).congr
        fun k ↦ by simp [neg_mul]
    have hlim : Tendsto (fun k : ℕ ↦ (∫ y, heatKernel t (x - y) * u_χ 0 y) +
        M * Real.exp (-A * ((k : ℝ) + 1) ^ 2) * upwardGaussianHeat α t x) atTop
        (𝓝 (∫ y, heatKernel t (x - y) * u_χ 0 y)) := by
      simpa using (tendsto_const_nhds.add ((hexp0.const_mul M).mul_const _))
    exact (ge_of_tendsto hlim (Eventually.of_forall hstep_k)).trans_eq
      (integral_heatKernel_mul_mollify_eq ht hχ_cd hχ_cpt hχ_nn hg_cont hg_nn hF_int hF_cont x
        huχ_int)
  exact le_of_tendsto_of_tendsto
    (ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) (hucd ⟨ht, by linarith⟩).continuous x)
    (ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hF_cont x) (Eventually.of_forall hstep_n)

/-- **Widder's Gauss–Weierstrass representation theorem on `(0, T) × ℝⁿ`.** Every nonnegative
classical solution `u ≥ 0` of `∂ₜ u = Δ u` on `(0, T) × ℝⁿ` that is continuous on `[0, T] × ℝⁿ`,
slicewise `C²` in space, and continuously differentiable in time on `(0, T) × ℝⁿ` (with **no** a
priori spatial growth assumption at infinity) satisfies
`u t x = ∫ y, heatKernel t (x - y) * u 0 y` for all `t ∈ (0, T)` and `x : ℝⁿ`. -/
theorem eq_integral_heatKernel_mul_of_nonneg
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hunonneg : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, 0 ≤ u t x)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiff ℝ 2 (u t))
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hudcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun s ↦ u s p.2) p.1)
      (Ioo 0 T ×ˢ univ))
    (huheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x) :
    ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, u t x = ∫ y, heatKernel t (x - y) * u 0 y := by
  intro t₀ ht₀ x₀; have hT_pos : 0 < T := ht₀.1.trans ht₀.2
  have hdt : 0 < T - t₀ := sub_pos.mpr ht₀.2; obtain ⟨N, hN⟩ := exists_nat_gt (9 * t₀ / (T - t₀))
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set τ : ℝ := t₀ / ((N : ℝ) + 1); have hτ_pos : 0 < τ := div_pos ht₀.1 hN1_pos
  have hNτ : ((N : ℝ) + 1) * τ = t₀ := mul_div_cancel₀ t₀ hN1_pos.ne'
  have h9τ : 9 * τ < T - t₀ := by
    simp only [τ]; rw [← mul_div_assoc, div_lt_iff₀ hN1_pos]
    linarith [(div_lt_iff₀ hdt).mp (hN.trans (lt_add_one (N : ℝ)))]
  have hg_cont : Continuous (u 0) := continuous_slice hucont ⟨le_rfl, hT_pos.le⟩
  have hg_nn : ∀ y, 0 ≤ u 0 y := hunonneg ⟨le_rfl, hT_pos.le⟩
  have hstep : ∀ k ≤ N, ∀ x,
      u (((k : ℝ) + 1) * τ) x = ∫ y, heatKernel (((k : ℝ) + 1) * τ) (x - y) * u 0 y := by
    intro k; induction k with
    | zero =>
      intro _ x; simp only [Nat.cast_zero, zero_add, one_mul]
      exact eq_integral_heatKernel_mul_of_nonneg_short hucont hunonneg hucd hudiff hudcont huheat
        hτ_pos (by linarith [ht₀.1]) x
    | succ k ih =>
      intro hk1 x; set sk : ℝ := ((k : ℝ) + 1) * τ; have hsk_pos : 0 < sk := by positivity
      have hsk_lt : sk < t₀ := by
        nlinarith [show (k : ℝ) + 1 < (N : ℝ) + 1 by exact_mod_cast Nat.lt_succ_of_le hk1]
      set u_sh : ℝ → Euc → ℝ := fun s z ↦ u (s + sk) z
      have hsh_eq := eq_integral_heatKernel_mul_of_nonneg_short (u := u_sh) (T := T - sk)
        (continuousOn_uncurry_add_time hucont hsk_pos.le (by linarith))
        (fun s hs z ↦ hunonneg ⟨by linarith [hs.1], by linarith [hs.2]⟩ z)
        (fun s hs ↦ hucd ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (differentiableAt_add_time hudiff hsk_pos.le (by linarith))
        (continuousOn_deriv_add_time hudcont hsk_pos.le (by linarith))
        (fun s hs z ↦ by
          rw [deriv_comp_add_const (fun r ↦ u r z) sk s]
          exact huheat ⟨by linarith [hs.1], by linarith [hs.2]⟩ z)
        hτ_pos (by linarith [ht₀.1]) x
      have htau_sk : τ + sk = (((k + 1 : ℕ) : ℝ) + 1) * τ := by simp only [sk]; push_cast; ring
      have htot_le : τ + sk ≤ t₀ := by
        nlinarith [show ((k + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 1 by exact_mod_cast Nat.succ_le_succ hk1]
      simp only [u_sh, zero_add, ih (Nat.le_of_succ_le hk1)] at hsh_eq; rw [← htau_sk, hsh_eq]
      have hconv_semi := heatKernel_convolution_heatKernel (E := Euc) hτ_pos hsk_pos
      have hrhs_int : Integrable (fun y ↦ heatKernel (τ + sk) (x - y) * u 0 y) volume := by
        simpa only [sub_zero] using (integrable_heatKernel_mul_of_nonneg_Ioo hucont hunonneg
          (fun _ hτ' y ↦ (hucd hτ').contDiffAt) hudiff huheat le_rfl (add_pos hτ_pos hsk_pos)
          (htot_le.trans ht₀.2.le) x)
      exact (integral_mul_integral_eq_conv (contDiff_heatKernel τ (k := 0)).continuous
        (contDiff_heatKernel sk (k := 0)).continuous hg_cont
        (fun z ↦ (heatKernel_pos hτ_pos z).le) (fun z ↦ (heatKernel_pos hsk_pos z).le) hg_nn
        (heatKernel_le hτ_pos) (integrable_heatKernel hsk_pos)
        (fun z ↦ by simpa only [sub_zero] using (integrable_heatKernel_mul_of_nonneg_Ioo hucont
          hunonneg (fun _ hτ' y ↦ (hucd hτ').contDiffAt) hudiff huheat le_rfl hsk_pos
          (hsk_lt.le.trans ht₀.2.le) z))
        x (hconv_semi.symm ▸ hrhs_int)).trans (by rw [hconv_semi])
  simpa only [hNτ] using hstep N le_rfl x₀

/-- **Widder's nonnegative Cauchy uniqueness theorem.** Let `u` and `v` be nonnegative classical
solutions (`u, v ≥ 0`) of `∂ₜ w = Δ w` on `(0, T) × ℝⁿ` that are continuous on `[0, T] × ℝⁿ`,
slicewise `C²` in space, and continuously differentiable in time on `(0, T) × ℝⁿ` (with **no** a
priori growth assumption at spatial infinity). If `u 0 = v 0`, then `u = v` identically on
`[0, T] × ℝⁿ`. -/
theorem eq_of_deriv_eq_laplacian_of_nonneg
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hunonneg : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, 0 ≤ u t x)
    (hvnonneg : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, 0 ≤ v t x)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiff ℝ 2 (u t))
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiff ℝ 2 (v t))
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hudcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun s ↦ u s p.2) p.1)
      (Ioo 0 T ×ˢ univ))
    (hvdcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun s ↦ v s p.2) p.1)
      (Ioo 0 T ×ˢ univ))
    (huheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x)
    (hvheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ v s x) t = Δ (v t) x)
    (hinit : ∀ x, u 0 x = v 0 x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = v t x := by
  refine eq_on_Icc_of_eq_on_Ico hucont hvcont hinit fun t ht x ↦ ?_
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · exact hinit x
  · rw [eq_integral_heatKernel_mul_of_nonneg hucont hunonneg hucd hudiff hudcont huheat
      ⟨ht_pos, ht.2⟩ x, eq_integral_heatKernel_mul_of_nonneg hvcont hvnonneg hvcd hvdiff
      hvdcont hvheat ⟨ht_pos, ht.2⟩ x]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hinit y])

/-- **Widder's Cauchy-potential representation across `[0, T] × ℝⁿ` for bounded initial data.** If
`u ≥ 0` is continuous on `[0, T] × ℝⁿ`, slicewise `C²` in space and continuously differentiable in
time on `(0, T) × ℝⁿ`, solves `∂ₜ u = Δ u` on `(0, T) × ℝⁿ`, and has `u 0` bounded above on `ℝⁿ`,
then `u t x = heatCauchyPotential (u 0) t x` for all `t ∈ [0, T]` and `x : ℝⁿ`. -/
theorem eq_heatCauchyPotential_of_nonneg_of_bddAbove
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hunonneg : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, 0 ≤ u t x)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiff ℝ 2 (u t))
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hudcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun s ↦ u s p.2) p.1)
      (Ioo 0 T ×ˢ univ))
    (huheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x)
    (hbdd : BddAbove (range (u 0))) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = heatCauchyPotential (u 0) t x := by
  rcases lt_or_ge T 0 with hT | hT
  · intro t ht _; linarith [ht.1, ht.2]
  obtain ⟨M, hM⟩ := hbdd; have hg_cont : Continuous (u 0) := continuous_slice hucont ⟨le_rfl, hT⟩
  have hM_norm : ∀ y, ‖u 0 y‖ ≤ max M 0 := fun y ↦ (Real.norm_of_nonneg
    (hunonneg ⟨le_rfl, hT⟩ y)).symm ▸ (hM ⟨y, rfl⟩).trans (le_max_left _ _)
  refine eq_on_Icc_of_eq_on_Ico hucont (continuous_heatCauchyPotential hg_cont hM_norm).continuousOn
    (fun x ↦ (heatCauchyPotential_of_nonpos (u 0) le_rfl x).symm) fun s hs x ↦ ?_
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · exact (heatCauchyPotential_of_nonpos (u 0) le_rfl x).symm
  · exact (eq_integral_heatKernel_mul_of_nonneg hucont hunonneg hucd hudiff hudcont huheat
      ⟨hs_pos, hs.2⟩ x).trans (heatCauchyPotential_eq_integral_mul (u 0) hs_pos x).symm

/-- **Widder's Gauss–Weierstrass representation across the full slab `(0, T] × ℝⁿ` for bounded
initial data.** Whenever `u ≥ 0` satisfies the hypotheses of
`eq_heatCauchyPotential_of_nonneg_of_bddAbove` with `u 0` bounded above on `ℝⁿ`,
`u t x = ∫ y, heatKernel t (x - y) * u 0 y` holds for every `t ∈ (0, T]` and `x : ℝⁿ`. -/
theorem eq_integral_heatKernel_mul_Ioc_of_nonneg_of_bddAbove
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hunonneg : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, 0 ≤ u t x)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiff ℝ 2 (u t))
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hudcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ deriv (fun s ↦ u s p.2) p.1)
      (Ioo 0 T ×ˢ univ))
    (huheat : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x)
    (hbdd : BddAbove (range (u 0))) :
    ∀ ⦃t⦄, t ∈ Ioc 0 T → ∀ x, u t x = ∫ y, heatKernel t (x - y) * u 0 y := fun _ ht x ↦
  (eq_heatCauchyPotential_of_nonneg_of_bddAbove hucont hunonneg hucd hudiff hudcont huheat hbdd
    (Ioc_subset_Icc_self ht) x).trans (heatCauchyPotential_eq_integral_mul (u 0) ht.1 x)

end WidderUniquenessAndRepresentation

end PDE

end TauCeti

end
