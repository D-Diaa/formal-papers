module

public import PaperLib.Geometry.Finsler.Manifold

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Smooth Generalized $(\alpha, \beta)$-Profiles, Dual Regularity, and Fiber Calculus

Joint $C^\infty$ regularity of generalized $(\alpha, \beta)$-profiles $\Phi(q, s)$, the Randers
Zermelo navigation profile $\Phi_{\mathrm{nav}}(q, s) = (\sqrt{1 - q + s^2} - s) / (1 - q)$,
two-sided joint $C^\infty$ smoothness of the dual profile $\psi(q, r)$ and its partial derivatives,
right-sided $C^\infty$ smoothness on $[0, \infty)$ of even square-root substitutions and
Busemann--Hausdorff / Holmes--Thompson volume density ratios, and coordinate-free fiber generalized
$(\alpha, \beta)$-norms on real inner-product spaces.

## Main declarations

- `IsSmoothGenAlphaBetaProfile`, `randersNavProfile`,
  `isSmoothGenAlphaBetaProfile_randersNavProfile`, `genAlphaBetaDualProfile_randersNavProfile`,
  `busemannHausdorffSigma_randersNavProfile`, `alphaBetaBHVolumeFactor_randersNavProfile`.
- `IsSmoothGenAlphaBetaProfile.contDiffAt_uncurry_genAlphaBetaDualProfile`,
  `IsSmoothGenAlphaBetaProfile.contDiffAt_deriv_snd_genAlphaBetaDualProfile`,
  `IsSmoothGenAlphaBetaProfile.contDiffAt_deriv_fst_genAlphaBetaDualProfile`.
- `contDiffWithinAt_comp_sqrt_of_even`, `FinslerVolumeChoice.genAlphaBetaDensity`,
  `FinslerVolumeChoice.genAlphaBetaDensityDeriv`, `genAlphaBetaLambda`, `genAlphaBetaLambdaQ`,
  `genAlphaBetaLambdaR`, `IsSmoothGenAlphaBetaProfile.contDiffWithinAt_genAlphaBetaDensity`,
  `contDiffWithinAt_uncurry_genAlphaBetaLambda`, `contDiffWithinAt_uncurry_genAlphaBetaLambdaQ`,
  `contDiffWithinAt_uncurry_genAlphaBetaLambdaR`.
- `fiberGenAlphaBetaNorm`, `fiberGenAlphaBetaNorm_comp_symm`,
  `isFiberMinkowskiNorm_fiberGenAlphaBetaNorm`, `fiberDualNorm_fiberGenAlphaBetaNorm`,
  `densityRatio_fiberGenAlphaBetaNorm`, `fiber_genAlphaBeta_conormal_normal_comparison`,
  `fiber_genAlphaBeta_normal_volume_flux_comparison`, `fiberDualNorm_randersNavProfile`,
  `fiberLegendreInv_randersNavProfile`, `fiberBusemannHausdorffRatio_randersNavProfile`,
  `smooth_genAlphaBeta_one_add_sq_witness`, `even_sqrt_substitution_sharpness_witness`.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

namespace FinslerGeometry

/-! ### 1. Smooth Generalized $(\alpha, \beta)$-Profiles and Randers Navigation Profile -/

section SmoothProfile

/-- Jointly `C^∞` strong-convexity regularity of a generalized `(α, β)` profile `Φ` at `q`:
`IsRegularGenAlphaBetaProfile Φ q` together with `ContDiffAt ℝ ∞ (Function.uncurry Φ) (q, s)` for
every `s ∈ [-√q, √q]`. -/
def IsSmoothGenAlphaBetaProfile (Φ : ℝ → ℝ → ℝ) (q : ℝ) : Prop :=
  IsRegularGenAlphaBetaProfile Φ q ∧
    ∀ {s : ℝ}, s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) →
      ContDiffAt ℝ ∞ (Function.uncurry Φ) (q, s)

theorem isSmoothGenAlphaBetaProfile_def (Φ : ℝ → ℝ → ℝ) (q : ℝ) :
    IsSmoothGenAlphaBetaProfile Φ q = (IsRegularGenAlphaBetaProfile Φ q ∧
      ∀ {s : ℝ}, s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) →
        ContDiffAt ℝ ∞ (Function.uncurry Φ) (q, s)) := rfl

@[grind =]
theorem isSmoothGenAlphaBetaProfile_iff {Φ : ℝ → ℝ → ℝ} {q : ℝ} :
    IsSmoothGenAlphaBetaProfile Φ q ↔ IsRegularGenAlphaBetaProfile Φ q ∧
      ∀ {s : ℝ}, s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) →
        ContDiffAt ℝ ∞ (Function.uncurry Φ) (q, s) := Iff.rfl

section Projections
variable {Φ : ℝ → ℝ → ℝ} {q s : ℝ}
/-- Underlying slicewise regular generalized `(α, β)` profile of `IsSmoothGenAlphaBetaProfile`. -/
theorem IsSmoothGenAlphaBetaProfile.toIsRegularGenAlphaBetaProfile
    (hΦ : IsSmoothGenAlphaBetaProfile Φ q) : IsRegularGenAlphaBetaProfile Φ q := hΦ.1

/-- Joint `C^∞` smoothness of `Function.uncurry Φ` at `(q, s)` for `s ∈ [-√q, √q]`. -/
theorem IsSmoothGenAlphaBetaProfile.contDiffAt_uncurry (hΦ : IsSmoothGenAlphaBetaProfile Φ q)
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) :
    ContDiffAt ℝ ∞ (Function.uncurry Φ) (q, s) := hΦ.2 hs

/-- Constructor for `IsSmoothGenAlphaBetaProfile` from slice regularity and joint smoothness. -/
theorem IsSmoothGenAlphaBetaProfile.mk (hreg : IsRegularGenAlphaBetaProfile Φ q)
    (hcd : ∀ {s : ℝ}, s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) →
      ContDiffAt ℝ ∞ (Function.uncurry Φ) (q, s)) : IsSmoothGenAlphaBetaProfile Φ q := ⟨hreg, hcd⟩

/-- Smart constructor deriving slice smoothness from joint smoothness of `Function.uncurry Φ`. -/
theorem IsSmoothGenAlphaBetaProfile.mk' (hq : 0 ≤ q)
    (hcd : ∀ {s : ℝ}, s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) →
      ContDiffAt ℝ ∞ (Function.uncurry Φ) (q, s))
    (hpos : ∀ s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q),
      0 < Φ q s ∧ 0 < genAlphaBetaP Φ q s ∧ 0 < genAlphaBetaD0 Φ q s) :
    IsSmoothGenAlphaBetaProfile Φ q :=
  ⟨isRegularGenAlphaBetaProfile_iff.mpr
    ⟨hq, fun s hs ↦ show ContDiffAt ℝ ∞ (fun t ↦ Function.uncurry Φ (q, t)) s from
      (hcd hs).comp s ((contDiffAt_const (c := q)).prodMk contDiffAt_fun_id), hpos⟩, hcd⟩

/-- Nonnegativity `0 ≤ q` for a smooth generalized `(α, β)` profile at `q`. -/
theorem IsSmoothGenAlphaBetaProfile.nonneg (hΦ : IsSmoothGenAlphaBetaProfile Φ q) : 0 ≤ q :=
  hΦ.1.nonneg

/-- Slice `C^∞` smoothness of `Φ q` at `s ∈ [-√q, √q]`. -/
theorem IsSmoothGenAlphaBetaProfile.contDiffAt (hΦ : IsSmoothGenAlphaBetaProfile Φ q)
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) : ContDiffAt ℝ ∞ (Φ q) s := hΦ.1.contDiffAt hs

/-- Strict positivity `0 < Φ q s` for `s ∈ [-√q, √q]`. -/
theorem IsSmoothGenAlphaBetaProfile.pos (hΦ : IsSmoothGenAlphaBetaProfile Φ q)
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) : 0 < Φ q s := hΦ.1.pos hs

/-- Strict positivity `0 < genAlphaBetaP Φ q s` for `s ∈ [-√q, √q]`. -/
theorem IsSmoothGenAlphaBetaProfile.p_pos (hΦ : IsSmoothGenAlphaBetaProfile Φ q)
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) : 0 < genAlphaBetaP Φ q s := hΦ.1.p_pos hs

/-- Strict positivity `0 < genAlphaBetaD0 Φ q s` for `s ∈ [-√q, √q]`. -/
theorem IsSmoothGenAlphaBetaProfile.d0_pos (hΦ : IsSmoothGenAlphaBetaProfile Φ q)
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) : 0 < genAlphaBetaD0 Φ q s := hΦ.1.d0_pos hs

/-- Positive constant scaling preserves `IsSmoothGenAlphaBetaProfile`. -/
theorem IsSmoothGenAlphaBetaProfile.const_mul (hΦ : IsSmoothGenAlphaBetaProfile Φ q) {A : ℝ}
    (hA : 0 < A) : IsSmoothGenAlphaBetaProfile (fun q' s' ↦ A * Φ q' s') q :=
  ⟨hΦ.1.const_mul hA, fun hs ↦ contDiffAt_const.mul (hΦ.contDiffAt_uncurry hs)⟩
end Projections

/-- The constant Riemannian profile `Φ(q, s) = 1` is smooth and regular for all `q ≥ 0`. -/
theorem isSmoothGenAlphaBetaProfile_const_one {q : ℝ} (hq : 0 ≤ q) :
    IsSmoothGenAlphaBetaProfile (fun _ _ ↦ (1 : ℝ)) q :=
  ⟨isRegularGenAlphaBetaProfile_const_one hq, fun _ ↦ contDiffAt_const⟩

/-- The Randers profile `Φ(q, s) = 1 + s` is smooth and regular for all `0 ≤ q < 1`. -/
theorem isSmoothGenAlphaBetaProfile_randers {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    IsSmoothGenAlphaBetaProfile (fun _ s ↦ 1 + s) q :=
  ⟨isRegularGenAlphaBetaProfile_randers hq hq1, fun _ ↦ contDiffAt_const.add contDiffAt_snd⟩

/-- The quadratic perturbation profile `Φ(q, s) = 1 + s²` is smooth and regular for `0 ≤ q < 1`. -/
theorem isSmoothGenAlphaBetaProfile_one_add_sq {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    IsSmoothGenAlphaBetaProfile (fun _ s ↦ 1 + s ^ 2) q :=
  ⟨isRegularGenAlphaBetaProfile_one_add_sq hq hq1,
    fun _ ↦ contDiffAt_const.add (contDiffAt_snd.pow 2)⟩

/-- The **Randers Zermelo navigation profile**
`Φ_nav(q, s) = (√(1 - q + s²) - s) / (1 - q)` associated to wind squared norm `q = ‖W‖² < 1`. -/
noncomputable def randersNavProfile (q s : ℝ) : ℝ := (Real.sqrt (1 - q + s ^ 2) - s) / (1 - q)

theorem randersNavProfile_def :
    randersNavProfile = fun q s ↦ (Real.sqrt (1 - q + s ^ 2) - s) / (1 - q) := rfl

@[grind =] theorem randersNavProfile_apply (q s : ℝ) :
    randersNavProfile q s = (Real.sqrt (1 - q + s ^ 2) - s) / (1 - q) := rfl

@[simp] theorem randersNavProfile_zero_left (s : ℝ) :
    randersNavProfile 0 s = Real.sqrt (1 + s ^ 2) - s := by simp [randersNavProfile_apply]

private lemma randersNav_rad_pos {q : ℝ} (hq1 : q < 1) (s : ℝ) : 0 < 1 - q + s ^ 2 := by
  linarith [sq_nonneg s]

private lemma randersNav_abs_lt_sqrt {q : ℝ} (hq1 : q < 1) (s : ℝ) :
    |s| < Real.sqrt (1 - q + s ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)

private lemma randersNav_eq_inv_add {q : ℝ} (hq1 : q < 1) (s : ℝ) :
    randersNavProfile q s = (Real.sqrt (1 - q + s ^ 2) + s)⁻¹ := by
  set S := Real.sqrt (1 - q + s ^ 2); have h1q : 1 - q ≠ 0 := by linarith
  have hprod : (S - s) * (S + s) = 1 - q := by
    have hsq := Real.sq_sqrt (randersNav_rad_pos hq1 s).le; nlinarith
  exact eq_inv_of_mul_eq_one_left
    (by rw [randersNavProfile_apply, div_mul_eq_mul_div, hprod, div_self h1q])

private lemma hasDerivAt_randersNav_sqrt {q : ℝ} (hq1 : q < 1) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - q + t ^ 2)) (s / Real.sqrt (1 - q + s ^ 2)) s := by
  have hrad := randersNav_rad_pos hq1 s; have hS := Real.sqrt_pos.mpr hrad
  convert ((hasDerivAt_pow 2 s).const_add (1 - q)).sqrt hrad.ne' using 1; field_simp [hS.ne']; ring

private lemma deriv_randersNavProfile {q : ℝ} (hq1 : q < 1) (s : ℝ) :
    deriv (randersNavProfile q) s = -randersNavProfile q s / Real.sqrt (1 - q + s ^ 2) := by
  set S := Real.sqrt (1 - q + s ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (randersNav_rad_pos hq1 s)
  have hSs_pos : 0 < S + s := by linarith [(abs_lt.mp (randersNav_abs_lt_sqrt hq1 s)).1]
  have hS_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - q + t ^ 2)) (s / S) s :=
    hasDerivAt_randersNav_sqrt hq1 s
  have hsum : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - q + t ^ 2) + t) ((S + s) / S) s := by
    convert hS_d.add (hasDerivAt_id' s) using 1; field_simp [hS_pos.ne']; ring
  have hinv := (hsum.inv hSs_pos.ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ randersNav_eq_inv_add hq1 t)
  refine (hinv.congr_deriv ?_).deriv; rw [randersNav_eq_inv_add hq1 s]
  change -((S + s) / S) / (S + s) ^ 2 = -(S + s)⁻¹ / S; field_simp [hS_pos.ne', hSs_pos.ne']

private lemma genAlphaBetaP_randersNavProfile {q : ℝ} (hq1 : q < 1) (s : ℝ) :
    genAlphaBetaP randersNavProfile q s = (Real.sqrt (1 - q + s ^ 2))⁻¹ := by
  set S := Real.sqrt (1 - q + s ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (randersNav_rad_pos hq1 s)
  have hSs_pos : 0 < S + s := by linarith [(abs_lt.mp (randersNav_abs_lt_sqrt hq1 s)).1]
  rw [genAlphaBetaP_apply, deriv_randersNavProfile hq1 s, randersNav_eq_inv_add hq1 s]
  change (S + s)⁻¹ - s * (-(S + s)⁻¹ / S) = S⁻¹; field_simp [hS_pos.ne', hSs_pos.ne']; ring

private lemma deriv_deriv_randersNavProfile {q : ℝ} (hq1 : q < 1) (s : ℝ) :
    deriv (deriv (randersNavProfile q)) s = (Real.sqrt (1 - q + s ^ 2) ^ 3)⁻¹ := by
  set S := Real.sqrt (1 - q + s ^ 2); have hrad := randersNav_rad_pos hq1 s
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad; have h1q : 1 - q ≠ 0 := by linarith
  have hd1_eq : deriv (randersNavProfile q) =
      fun t : ℝ ↦ (t / Real.sqrt (1 - q + t ^ 2) - 1) / (1 - q) := by
    ext t; rw [deriv_randersNavProfile hq1 t, randersNavProfile_apply]
    field_simp [(Real.sqrt_pos.mpr (randersNav_rad_pos hq1 t)).ne', h1q]; ring
  have hS_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - q + t ^ 2)) (s / S) s :=
    hasDerivAt_randersNav_sqrt hq1 s
  have hquot : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 - q + t ^ 2)) ((1 - q) / S ^ 3) s := by
    convert (hasDerivAt_id' s).div hS_d hS_pos.ne' using 1
    change (1 - q) / S ^ 3 = (1 * S - s * (s / S)) / S ^ 2
    have hsq : S ^ 2 = 1 - q + s ^ 2 := Real.sq_sqrt hrad.le
    field_simp [hS_pos.ne']; nlinarith
  rw [hd1_eq]; refine (((hquot.sub_const 1).div_const (1 - q)).congr_deriv ?_).deriv
  field_simp [h1q, hS_pos.ne']

/-- **Smooth Regularity of the Randers Zermelo Navigation Profile (`0 ≤ q < 1`).** -/
theorem isSmoothGenAlphaBetaProfile_randersNavProfile {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    IsSmoothGenAlphaBetaProfile randersNavProfile q := by
  refine IsSmoothGenAlphaBetaProfile.mk' hq (fun {s} _ ↦ ?_) (fun s _ ↦ ?_)
  · have hrad : 1 - (q, s).1 + (q, s).2 ^ 2 ≠ 0 := (randersNav_rad_pos hq1 s).ne'
    have h1q : 1 - (q, s).1 ≠ 0 := by dsimp only; linarith
    exact ((((contDiffAt_const.sub contDiffAt_fst).add (contDiffAt_snd.pow 2)).sqrt hrad).sub
      contDiffAt_snd).div (contDiffAt_const.sub contDiffAt_fst) h1q
  · set S := Real.sqrt (1 - q + s ^ 2); have hrad := randersNav_rad_pos hq1 s
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad
    have hSs_pos : 0 < S + s := by linarith [(abs_lt.mp (randersNav_abs_lt_sqrt hq1 s)).1]
    refine ⟨by rw [randersNav_eq_inv_add hq1 s]; exact inv_pos.mpr hSs_pos,
      by rw [genAlphaBetaP_randersNavProfile hq1 s]; exact inv_pos.mpr hS_pos, ?_⟩
    rw [genAlphaBetaD0_apply, ← genAlphaBetaP_apply, genAlphaBetaP_randersNavProfile hq1 s,
      deriv_deriv_randersNavProfile hq1 s]
    have hsq : S ^ 2 = 1 - q + s ^ 2 := Real.sq_sqrt hrad.le
    have hd0 : S⁻¹ + (q - s ^ 2) * (S ^ 3)⁻¹ = (S ^ 3)⁻¹ := by field_simp [hS_pos.ne']; nlinarith
    rw [hd0]; exact inv_pos.mpr (pow_pos hS_pos 3)

/-- **Dual Profile of the Randers Navigation Profile (`ψ_nav(q, r) = 1 + r`).** -/
theorem genAlphaBetaDualProfile_randersNavProfile {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) {r : ℝ}
    (hr : r ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) :
    genAlphaBetaDualProfile randersNavProfile q r = 1 + r := by
  have hΦ := (isSmoothGenAlphaBetaProfile_randersNavProfile hq hq1).toIsRegularGenAlphaBetaProfile
  rw [← image_primalDualR_Icc hΦ] at hr; obtain ⟨s, hs, rfl⟩ := hr
  set S := Real.sqrt (1 - q + s ^ 2); have hrad := randersNav_rad_pos hq1 s
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad
  have hSs_pos : 0 < S + s := by linarith [(abs_lt.mp (randersNav_abs_lt_sqrt hq1 s)).1]
  have hsq : S ^ 2 = 1 - q + s ^ 2 := Real.sq_sqrt hrad.le
  set φ_val := randersNavProfile q s; have hφ_pos : 0 < φ_val := hΦ.pos hs
  have hE_eq : primalDualE randersNavProfile q s = φ_val / S := by
    have hE2 := sq_primalDualE hq hs (Φ := randersNavProfile)
    rw [deriv_randersNavProfile hq1 s] at hE2
    have htarget : φ_val ^ 2 + (q - s ^ 2) * (-φ_val / S) ^ 2 = (φ_val / S) ^ 2 := by
      field_simp [hS_pos.ne']; nlinarith
    rw [htarget] at hE2
    exact (sq_eq_sq₀ (primalDualE_pos hq hs hφ_pos.ne').le (div_pos hφ_pos hS_pos).le).mp hE2
  have hR_eq : primalDualR randersNavProfile q s = s * S + s ^ 2 - q := by
    rw [primalDualR_def, hE_eq, deriv_randersNavProfile hq1 s]
    field_simp [hS_pos.ne', hφ_pos.ne']; ring
  rw [genAlphaBetaDualProfile_comp_primalDualR hΦ hs, hE_eq, hR_eq,
    show φ_val = (S + s)⁻¹ from randersNav_eq_inv_add hq1 s]
  field_simp [hS_pos.ne', hSs_pos.ne']; nlinarith

/-- **Angular Derivative of the Randers Navigation Dual Profile (`∂_r ψ_nav(q, r) = 1`).** -/
theorem deriv_genAlphaBetaDualProfile_randersNavProfile {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) {r : ℝ}
    (hr : r ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) :
    deriv (genAlphaBetaDualProfile randersNavProfile q) r = 1 := by
  have hΦ := (isSmoothGenAlphaBetaProfile_randersNavProfile hq hq1).toIsRegularGenAlphaBetaProfile
  rw [← image_primalDualR_Icc hΦ] at hr; obtain ⟨s, hs, rfl⟩ := hr
  rw [(hasDerivAt_genAlphaBetaDualProfile hΦ hs).deriv, deriv_randersNavProfile hq1 s,
    genAlphaBetaP_randersNavProfile hq1 s]
  have hS_ne := (Real.sqrt_pos.mpr (randersNav_rad_pos hq1 s)).ne'
  have hφ_ne := (hΦ.pos hs).ne'; field_simp [hS_ne, hφ_ne]

private lemma indicatrixBall_randersNavProfile {n : ℕ} {W : EuclideanSpace ℝ (Fin n)}
    (hW : ‖W‖ ^ 2 < 1) :
    indicatrixBall (alphaBetaNorm 1 W (randersNavProfile (‖W‖ ^ 2))) = Metric.ball W 1 := by
  set q := ‖W‖ ^ 2; have hW_lt1 : ‖W‖ < 1 := by nlinarith [norm_nonneg W]
  ext y; rw [mem_indicatrixBall, Metric.mem_ball, dist_eq_norm]
  by_cases hy : y = 0
  · subst hy; simp [hW_lt1]
  · simp only [alphaBetaNorm_apply, hy, ↓reduceIte, riemannianNorm_one]
    set t := ‖y‖; have ht_pos : 0 < t := norm_pos_iff.mpr hy
    set s := ⟪W, y⟫ / t; set S := Real.sqrt (1 - q + s ^ 2)
    have hrad := randersNav_rad_pos hW s; have habs := randersNav_abs_lt_sqrt hW s
    have hSs_pos : 0 < S + s := by linarith [(abs_lt.mp habs).1]
    have hnegS_lt : -S < t - s := by linarith [(abs_lt.mp habs).2]
    have hsq_S : S ^ 2 = 1 - q + s ^ 2 := Real.sq_sqrt hrad.le
    have hts : t * s = ⟪y, W⟫ := by
      rw [real_inner_comm, show s = ⟪W, y⟫ / t from rfl, mul_div_cancel₀ _ ht_pos.ne']
    have hnorm_sub : ‖y - W‖ ^ 2 = t ^ 2 - 2 * (t * s) + q := by rw [norm_sub_sq_real, hts]
    rw [randersNav_eq_inv_add hW s, ← div_eq_mul_inv, div_lt_one hSs_pos]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have hsq_lt : (t - s) ^ 2 < S ^ 2 := by nlinarith
      nlinarith [norm_nonneg (y - W)]
    · have h1 : ‖y - W‖ ^ 2 < 1 := by nlinarith [norm_nonneg (y - W)]
      have hsq_lt : (t - s) ^ 2 < S ^ 2 := by linarith
      nlinarith [Real.sqrt_pos.mpr hrad]

/-- **Busemann--Hausdorff Invariance of Zermelo Navigation Randers Norms (`n ≥ 1`).** -/
theorem busemannHausdorffSigma_randersNavProfile {n : ℕ} (hn : 1 ≤ n)
    {W : EuclideanSpace ℝ (Fin n)} (hW : ‖W‖ ^ 2 < 1) :
    busemannHausdorffSigma (alphaBetaNorm 1 W (randersNavProfile (‖W‖ ^ 2))) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball W 1) =
      unitBallVolume n := by
    rw [unitBallVolume_def, Measure.real, Measure.real,
      EuclideanSpace.volume_ball (Fin n) W 1, EuclideanSpace.volume_ball (Fin n) 0 1]
  rw [busemannHausdorffSigma_def, indicatrixBall_randersNavProfile hW, hvol,
    div_self (unitBallVolume_ne_zero n)]

/-- **Randers Navigation Busemann--Hausdorff Scaling Factor (`n ≥ 2`).** -/
@[simp, grind =] theorem alphaBetaBHVolumeFactor_randersNavProfile {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) :
    alphaBetaBHVolumeFactor n (Real.sqrt q) (randersNavProfile q) = 1 := by
  let W : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (Real.sqrt q)
  have hcov : covectorNormSq (1 : Matrix (Fin n) (Fin n) ℝ) W = q := by
    rw [covectorNormSq_one_single, Real.sq_sqrt hq]
  have hW_sq : ‖W‖ ^ 2 = q := by rwa [← covectorNormSq_one]
  have hcs := busemannHausdorffSigma_genAlphaBeta hn Matrix.PosDef.one W
    (hcov ▸ (isSmoothGenAlphaBetaProfile_randersNavProfile hq hq1).toIsRegularGenAlphaBetaProfile)
  rw [hcov, Matrix.det_one, Real.sqrt_one, mul_one, ← hW_sq,
    busemannHausdorffSigma_randersNavProfile (by omega) (hW_sq ▸ hq1), hW_sq] at hcs
  exact hcs.symm

end SmoothProfile

/-! ### 2. Two-Sided Joint `C^∞` Smoothness of `genAlphaBetaDualProfile` and Partial Derivatives -/

section DualProfileSmoothness

private lemma exists_Icc_near {a b x δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hx : x ∈ Set.Ioo (a - δ) (b + δ)) : ∃ y ∈ Set.Icc a b, dist x y < δ := by
  rcases lt_or_ge x a with h1 | h1
  · exact ⟨a, ⟨le_rfl, hab⟩, by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hx.1]⟩
  · rcases le_or_gt x b with h2 | h2
    · exact ⟨x, ⟨h1, h2⟩, by simpa using hδ⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hx.2]⟩

private lemma isOpen_contDiffAt_nat (k : ℕ) (F : ℝ × ℝ → ℝ) :
    IsOpen {p : ℝ × ℝ | ContDiffAt ℝ (k : ℕ) F p} := by
  rw [isOpen_iff_mem_nhds]; intro p hp
  obtain ⟨U, hU_nhds, hU_cd⟩ := hp.contDiffOn (m := (k : ℕ)) le_rfl (by simp)
  exact Filter.mem_of_superset (interior_mem_nhds.mpr hU_nhds) fun z hz ↦
    hU_cd.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)

private lemma hasDerivAt_primalDualR_of_regPt {Φ : ℝ → ℝ → ℝ} {q s : ℝ}
    (hreg : genAlphaBetaRegPt Φ q s) :
    HasDerivAt (primalDualR Φ q)
      (Φ q s * genAlphaBetaP Φ q s * genAlphaBetaD0 Φ q s / primalDualE Φ q s ^ 3) s := by
  rw [genAlphaBetaRegPt_def] at hreg; obtain ⟨hcd, _, _, _, hE2⟩ := hreg
  have hd1 := (hcd.differentiableAt two_ne_zero).hasDerivAt
  have hd2 := ((hcd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hq_sub : HasDerivAt (fun t : ℝ ↦ q - t ^ 2) (-2 * s) s := by
    convert (hasDerivAt_pow 2 s).const_sub q using 1; ring
  have hE2_deriv : HasDerivAt (fun t : ℝ ↦ Φ q t ^ 2 + (q - t ^ 2) * deriv (Φ q) t ^ 2)
      (2 * deriv (Φ q) s * genAlphaBetaD0 Φ q s) s := by
    convert (hd1.pow 2).add (hq_sub.mul (hd2.pow 2)) using 1
    simp only [Pi.pow_apply, genAlphaBetaD0_apply]; ring
  have hE_pos : 0 < primalDualE Φ q s := by rw [primalDualE_def, Real.sqrt_pos]; exact hE2
  have hE_deriv : HasDerivAt (primalDualE Φ q)
      (deriv (Φ q) s * genAlphaBetaD0 Φ q s / primalDualE Φ q s) s := by
    convert hE2_deriv.sqrt hE2.ne' using 1
    · ext t; rfl
    · rw [primalDualE_def]; field_simp [(Real.sqrt_pos.mpr hE2).ne']
  have hN_deriv : HasDerivAt (fun t : ℝ ↦ t * Φ q t + (q - t ^ 2) * deriv (Φ q) t)
      (genAlphaBetaD0 Φ q s) s := by
    convert ((hasDerivAt_id' s).mul hd1).add (hq_sub.mul hd2) using 1
    rw [genAlphaBetaD0_apply]; ring
  have hE_sq : primalDualE Φ q s ^ 2 = Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2 := by
    rw [primalDualE_def, Real.sq_sqrt hE2.le]
  convert hN_deriv.div hE_deriv hE_pos.ne' using 1
  · ext t; rfl
  · rw [genAlphaBetaP_apply, show primalDualE Φ q s ^ 3 =
      primalDualE Φ q s ^ 2 * primalDualE Φ q s by ring]
    field_simp [hE_pos.ne']; rw [hE_sq]; ring

private lemma strictMonoOn_primalDualR_regDomain' (Φ : ℝ → ℝ → ℝ) (q : ℝ) :
    StrictMonoOn (primalDualR Φ q) (genAlphaBetaRegDomain Φ q) := by
  have hconv : Convex ℝ (genAlphaBetaRegDomain Φ q) := by
    rw [genAlphaBetaRegDomain_def, convex_iff_ordConnected]
    refine ⟨fun s₁ hs₁ s₂ hs₂ x hx t ht ↦ ?_⟩
    rcases le_total 0 t with ht0 | ht0
    · rcases le_total 0 x with hx0 | hx0
      · rw [Set.uIcc_of_le hx0] at ht
        exact hs₂ t (Set.mem_uIcc.mpr (Or.inl ⟨ht0, ht.2.trans hx.2⟩))
      · rw [Set.uIcc_of_ge hx0] at ht
        have h0 := le_antisymm ht.2 ht0; subst h0; exact hs₁ 0 left_mem_uIcc
    · rcases le_total x 0 with hx0 | hx0
      · rw [Set.uIcc_of_ge hx0] at ht
        exact hs₁ t (Set.mem_uIcc.mpr (Or.inr ⟨hx.1.trans ht.1, ht0⟩))
      · rw [Set.uIcc_of_le hx0] at ht
        have h0 := le_antisymm ht0 ht.1; subst h0; exact hs₁ 0 left_mem_uIcc
  refine strictMonoOn_of_deriv_pos hconv (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [genAlphaBetaRegDomain_def] at ht
    exact (hasDerivAt_primalDualR_of_regPt (ht t right_mem_uIcc)).continuousAt.continuousWithinAt
  · have ht' := interior_subset ht; rw [genAlphaBetaRegDomain_def] at ht'
    have ht0 := ht' t right_mem_uIcc
    rw [(hasDerivAt_primalDualR_of_regPt ht0).deriv]; rw [genAlphaBetaRegPt_def] at ht0
    obtain ⟨_, h1, h2, h3, hE2⟩ := ht0
    have hE : 0 < primalDualE Φ q t := by rw [primalDualE_def, Real.sqrt_pos]; exact hE2
    positivity

private lemma contDiffAt_deriv_snd_of_uncurry {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ × ℝ} {n m : WithTop ℕ∞}
    (hΨ : ContDiffAt ℝ n (Function.uncurry Ψ) p₀) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ deriv (Ψ p.1) p.2) p₀ := by
  let f : ℝ × ℝ → ℝ → ℝ := fun p s ↦ Ψ p.1 s
  have hf_cd : ContDiffAt ℝ n (Function.uncurry f) (p₀, p₀.2) :=
    hΨ.comp (p₀, p₀.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := m)).contDiffAt.comp p₀
    (ContDiffAt.fderiv hf_cd contDiffAt_snd hmn)

private lemma contDiffAt_deriv_fst_of_uncurry {Ψ : ℝ → ℝ → ℝ} {p₀ : ℝ × ℝ} {n m : WithTop ℕ∞}
    (hΨ : ContDiffAt ℝ n (Function.uncurry Ψ) p₀) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ deriv (fun q' ↦ Ψ q' p.2) p.1) p₀ := by
  let f : ℝ × ℝ → ℝ → ℝ := fun p q' ↦ Ψ q' p.2
  have hf_cd : ContDiffAt ℝ n (Function.uncurry f) (p₀, p₀.1) :=
    hΨ.comp (p₀, p₀.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := m)).contDiffAt.comp p₀
    (ContDiffAt.fderiv hf_cd contDiffAt_fst hmn)

private lemma isOpen_joint_regPt (Φ : ℝ → ℝ → ℝ) :
    IsOpen {p : ℝ × ℝ | ContDiffAt ℝ 2 (Function.uncurry Φ) p ∧ genAlphaBetaRegPt Φ p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]; intro p ⟨hcd2, hreg⟩; rw [genAlphaBetaRegPt_def] at hreg
  have hcd_ev : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 2 (Function.uncurry Φ) z :=
    (isOpen_contDiffAt_nat 2 (Function.uncurry Φ)).mem_nhds hcd2
  have hslice_ev : ∀ᶠ z : ℝ × ℝ in 𝓝 p, ContDiffAt ℝ 2 (Φ z.1) z.2 :=
    hcd_ev.mono fun z hz ↦ show ContDiffAt ℝ 2 (fun s ↦ Function.uncurry Φ (z.1, s)) z.2 from
      hz.comp z.2 ((contDiffAt_const (c := z.1)).prodMk contDiffAt_fun_id)
  have hf_cont : ContinuousAt (Function.uncurry Φ) p := hcd2.continuousAt
  have hd1_cd := contDiffAt_deriv_snd_of_uncurry (m := 1) hcd2 (by norm_num)
  have hd1_cont := hd1_cd.continuousAt
  have hd2_cont := (contDiffAt_deriv_snd_of_uncurry (Ψ := fun q s ↦ deriv (Φ q) s) (m := 0) hd1_cd
    (by norm_num)).continuousAt
  have hP_cont : ContinuousAt (fun z : ℝ × ℝ ↦ genAlphaBetaP Φ z.1 z.2) p :=
    hf_cont.sub (continuousAt_snd.mul hd1_cont)
  have hD0_cont : ContinuousAt (fun z : ℝ × ℝ ↦ genAlphaBetaD0 Φ z.1 z.2) p :=
    hP_cont.add ((continuousAt_fst.sub (continuousAt_snd.pow 2)).mul hd2_cont)
  have hE2_cont : ContinuousAt
      (fun z : ℝ × ℝ ↦ Φ z.1 z.2 ^ 2 + (z.1 - z.2 ^ 2) * deriv (Φ z.1) z.2 ^ 2) p :=
    (hf_cont.pow 2).add ((continuousAt_fst.sub (continuousAt_snd.pow 2)).mul (hd1_cont.pow 2))
  filter_upwards [hcd_ev, hslice_ev, hf_cont.eventually (lt_mem_nhds hreg.2.1),
    hP_cont.eventually (lt_mem_nhds hreg.2.2.1), hD0_cont.eventually (lt_mem_nhds hreg.2.2.2.1),
    hE2_cont.eventually (lt_mem_nhds hreg.2.2.2.2)] with z hz1 hz2 hz3 hz4 hz5 hz6
  exact ⟨hz1, (genAlphaBetaRegPt_def Φ z.1 z.2).mpr ⟨hz2, hz3, hz4, hz5, hz6⟩⟩

private lemma exists_regDomain_box {Φ : ℝ → ℝ → ℝ} {q₀ s₀ : ℝ}
    (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀)
    (hs₀ : s₀ ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)) :
    ∃ δ > 0, ∀ q ∈ Metric.ball q₀ δ,
      Set.Ioo (min 0 s₀ - δ) (max 0 s₀ + δ) ⊆ genAlphaBetaRegDomain Φ q := by
  let K : Set (ℝ × ℝ) := ({q₀} : Set ℝ) ×ˢ Set.uIcc 0 s₀
  let W := {p : ℝ × ℝ | ContDiffAt ℝ 2 (Function.uncurry Φ) p ∧ genAlphaBetaRegPt Φ p.1 p.2}
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀) :=
    ⟨neg_nonpos.mpr (Real.sqrt_nonneg q₀), Real.sqrt_nonneg q₀⟩
  have hKW : K ⊆ W := by
    rintro ⟨q', t⟩ ⟨hq', ht⟩
    dsimp only at hq' ht; rw [Set.mem_singleton_iff] at hq'; subst q'
    have htm := Set.ordConnected_Icc.uIcc_subset h0_mem hs₀ ht
    refine ⟨(hΦ.contDiffAt_uncurry htm).of_le (WithTop.coe_le_coe.mpr le_top),
      (genAlphaBetaRegPt_def Φ q₀ t).mpr
        ⟨(hΦ.contDiffAt htm).of_le (WithTop.coe_le_coe.mpr le_top),
          hΦ.pos htm, hΦ.p_pos htm, hΦ.d0_pos htm, ?_⟩⟩
    rw [← sq_primalDualE hΦ.nonneg htm]
    exact sq_pos_of_pos (primalDualE_pos hΦ.nonneg htm (hΦ.pos htm).ne')
  obtain ⟨ε, hε, hthick⟩ := (isCompact_singleton.prod isCompact_uIcc).exists_thickening_subset_open
    (isOpen_joint_regPt Φ) hKW
  refine ⟨ε / 2, half_pos hε, fun q hq s hs ↦ ?_⟩
  rw [genAlphaBetaRegDomain_def]; intro t ht
  have h0_ioo : (0 : ℝ) ∈ Set.Ioo (min 0 s₀ - ε / 2) (max 0 s₀ + ε / 2) :=
    ⟨by linarith [min_le_left (0 : ℝ) s₀], by linarith [le_max_left (0 : ℝ) s₀]⟩
  obtain ⟨t₀, ht₀, hdt⟩ := exists_Icc_near (min_le_max (a := (0 : ℝ)) (b := s₀)) (half_pos hε)
    ((convex_Ioo _ _).ordConnected.uIcc_subset h0_ioo hs ht)
  have hdist : dist (q, t) (q₀, t₀) < ε := by
    rw [Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hq).trans (half_lt_self hε)) (hdt.trans (half_lt_self hε))
  exact (hthick (Metric.mem_thickening_iff.mpr ⟨(q₀, t₀), ⟨Set.mem_singleton q₀, ht₀⟩, hdist⟩)).2

private noncomputable def shearScaleCLE (c₁ R_s : ℝ) (hRs : R_s ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + R_s • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (R_s⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ)))
    (fun ⟨_, _⟩ ↦ by
      ext; · rfl
      simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hRs]; ring)
    (fun ⟨_, _⟩ ↦ by
      ext; · rfl
      simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hRs]; ring)

/-- **Two-Sided Joint `C^∞` Smoothness of the Generalized `(α, β)` Dual Profile.** -/
theorem IsSmoothGenAlphaBetaProfile.contDiffAt_uncurry_genAlphaBetaDualProfile
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)) :
    ContDiffAt ℝ ∞ (Function.uncurry (genAlphaBetaDualProfile Φ)) (q₀, r₀) := by
  classical
  have hr₀' := hr₀; rw [← image_primalDualR_Icc hΦ.toIsRegularGenAlphaBetaProfile] at hr₀'
  obtain ⟨s₀, hs₀, hrs₀⟩ := hr₀'
  obtain ⟨δ, hδ, hbox⟩ := exists_regDomain_box hΦ hs₀
  have hΦ_cd := hΦ.contDiffAt_uncurry hs₀
  have hd1_cd := contDiffAt_deriv_snd_of_uncurry (m := ∞) hΦ_cd le_rfl
  have hΦ0 := hΦ.pos hs₀; have hP0 := hΦ.p_pos hs₀; have hD0 := hΦ.d0_pos hs₀
  have hE0 := primalDualE_pos hΦ.nonneg hs₀ hΦ0.ne'
  have hE2_ne : Φ q₀ s₀ ^ 2 + (q₀ - s₀ ^ 2) * deriv (Φ q₀) s₀ ^ 2 ≠ 0 := by
    rw [← sq_primalDualE hΦ.nonneg hs₀]; exact (sq_pos_of_pos hE0).ne'
  have hE_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ primalDualE Φ p.1 p.2) (q₀, s₀) :=
    ((hΦ_cd.pow 2).add ((contDiffAt_fst.sub (contDiffAt_snd.pow 2)).mul (hd1_cd.pow 2))).sqrt
      hE2_ne
  have hR_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ primalDualR Φ p.1 p.2) (q₀, s₀) :=
    ((contDiffAt_snd.mul hΦ_cd).add
      ((contDiffAt_fst.sub (contDiffAt_snd.pow 2)).mul hd1_cd)).div hE_cd hE0.ne'
  let G : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, primalDualR Φ p.1 p.2)
  have hG_cd : ContDiffAt ℝ ∞ G (q₀, s₀) := contDiffAt_fst.prodMk hR_cd
  have hR_diff := hR_cd.differentiableAt (by simp)
  set c₁ : ℝ := fderiv ℝ (fun p : ℝ × ℝ ↦ primalDualR Φ p.1 p.2) (q₀, s₀) (1, 0)
  set R_s : ℝ := Φ q₀ s₀ * genAlphaBetaP Φ q₀ s₀ * genAlphaBetaD0 Φ q₀ s₀ / primalDualE Φ q₀ s₀ ^ 3
  have hRs_pos : 0 < R_s := by positivity
  have hfderiv_01 : fderiv ℝ (fun p : ℝ × ℝ ↦ primalDualR Φ p.1 p.2) (q₀, s₀) (0, 1) = R_s :=
    (hR_diff.hasFDerivAt.comp_hasDerivAt s₀
      (HasDerivAt.prodMk (hasDerivAt_const s₀ q₀) (hasDerivAt_id' s₀))).unique
      (hasDerivAt_primalDualR hΦ.nonneg hs₀ hΦ0.ne'
        ((hΦ.contDiffAt hs₀).of_le (WithTop.coe_le_coe.mpr le_top)))
  let L := shearScaleCLE c₁ R_s hRs_pos.ne'
  have hR_fderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ primalDualR Φ p.1 p.2)
      (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + R_s • ContinuousLinearMap.snd ℝ ℝ ℝ) (q₀, s₀) := by
    refine hR_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    have hdecomp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, hfderiv_01]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]; dsimp only [c₁]; ring
  have hG_fderiv : HasFDerivAt G L.toContinuousLinearMap (q₀, s₀) :=
    hasFDerivAt_fst.prodMk hR_fderiv
  let H := hG_cd.localInverse hG_fderiv (by simp)
  have hG_pt : G (q₀, s₀) = (q₀, r₀) := by simp only [G, hrs₀]
  have hH_cd : ContDiffAt ℝ ∞ H (q₀, r₀) := hG_pt ▸ hG_cd.to_localInverse hG_fderiv (by simp)
  have hH_pt : H (q₀, r₀) = (q₀, s₀) := hG_pt ▸ hG_cd.localInverse_apply_image hG_fderiv (by simp)
  have hH_rinv : ∀ᶠ p in 𝓝 (q₀, r₀), G (H p) = p :=
    hG_pt ▸ (hG_cd.hasStrictFDerivAt hG_fderiv (by simp)).eventually_right_inverse
  let B_open : Set (ℝ × ℝ) := Metric.ball q₀ δ ×ˢ Set.Ioo (min 0 s₀ - δ) (max 0 s₀ + δ)
  have hpt_B : (q₀, s₀) ∈ B_open :=
    ⟨Metric.mem_ball_self hδ, ⟨by linarith [min_le_right (0 : ℝ) s₀],
      by linarith [le_max_right (0 : ℝ) s₀]⟩⟩
  have hH_in_B : ∀ᶠ p in 𝓝 (q₀, r₀), H p ∈ B_open :=
    hH_cd.continuousAt.eventually
      ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds (hH_pt.symm ▸ hpt_B))
  have hev_eq : Function.uncurry (genAlphaBetaDualProfile Φ) =ᶠ[𝓝 (q₀, r₀)]
      (fun z : ℝ × ℝ ↦ (primalDualE Φ z.1 z.2)⁻¹) ∘ H := by
    filter_upwards [hH_rinv, hH_in_B] with p hp_inv hp_B
    have hp1 : (H p).1 = p.1 := by simpa only [G] using congrArg Prod.fst hp_inv
    have hp2 : primalDualR Φ p.1 (H p).2 = p.2 := by
      rw [← hp1]; simpa only [G] using congrArg Prod.snd hp_inv
    have hmem_dom : (H p).2 ∈ genAlphaBetaRegDomain Φ p.1 := hbox p.1 (hp1 ▸ hp_B.1) hp_B.2
    have hex : ∃ s ∈ genAlphaBetaRegDomain Φ p.1, primalDualR Φ p.1 s = p.2 :=
      ⟨(H p).2, hmem_dom, hp2⟩
    change genAlphaBetaDualProfile Φ p.1 p.2 = (primalDualE Φ (H p).1 (H p).2)⁻¹
    rw [genAlphaBetaDualProfile_def, dite_eq_left hex, hp1]; congr 1
    exact congrArg (primalDualE Φ p.1)
      ((strictMonoOn_primalDualR_regDomain' Φ p.1).injOn hex.choose_spec.1 hmem_dom
        (hex.choose_spec.2.trans hp2.symm))
  have hE_inv_cd : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ (primalDualE Φ z.1 z.2)⁻¹) (H (q₀, r₀)) :=
    hH_pt.symm ▸ hE_cd.inv hE0.ne'
  exact (hE_inv_cd.comp (q₀, r₀) hH_cd).congr_of_eventuallyEq hev_eq

/-- **Two-Sided Joint `C^∞` Smoothness of `∂_r ψ(q, r)`.** -/
theorem IsSmoothGenAlphaBetaProfile.contDiffAt_deriv_snd_genAlphaBetaDualProfile
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (genAlphaBetaDualProfile Φ p.1) p.2) (q₀, r₀) :=
  contDiffAt_deriv_snd_of_uncurry (m := ∞)
    (hΦ.contDiffAt_uncurry_genAlphaBetaDualProfile hr₀) le_rfl

/-- **Two-Sided Joint `C^∞` Smoothness of `∂_q ψ(q, r)`.** -/
theorem IsSmoothGenAlphaBetaProfile.contDiffAt_deriv_fst_genAlphaBetaDualProfile
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun q' ↦ genAlphaBetaDualProfile Φ q' p.2) p.1)
      (q₀, r₀) :=
  contDiffAt_deriv_fst_of_uncurry (m := ∞)
    (hΦ.contDiffAt_uncurry_genAlphaBetaDualProfile hr₀) le_rfl

end DualProfileSmoothness

/-! ### 3. Even Square-Root Substitutions and Volume Density Smoothness on `[0, ∞)` -/

section EvenSqrtAndDensity

private lemma contDiffOn_fderiv_dir {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {k : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f U) (v : ℝ × ℝ) :
    ContDiffOn ℝ (k : ℕ) (fun p ↦ fderiv ℝ f p v) U := by
  have hf' : ContDiffOn ℝ (((k : ℕ) : WithTop ℕ∞) + 1) f U := hf
  exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff (n := (k : ℕ))).comp_contDiffOn
    ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp hf').2.2

private lemma contDiffOn_zero_comp_sqrt {K : ℝ × ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hK : ContDiffOn ℝ 0 K (Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r)) :
    ContDiffOn ℝ 0 (fun q ↦ K (q, Real.sqrt q)) (Set.Ico 0 (min (r / 2) ((r / 2) ^ 2))) := by
  rw [contDiffOn_zero] at hK ⊢
  refine hK.comp (continuousOn_id.prodMk Real.continuous_sqrt.continuousOn) fun q hq ↦ ?_
  have h1 : q < r / 2 := lt_of_lt_of_le hq.2 (min_le_left _ _)
  have h2 : q < (r / 2) ^ 2 := lt_of_lt_of_le hq.2 (min_le_right _ _)
  have hsqrt : Real.sqrt q < r / 2 := by
    simpa [Real.sqrt_sq (half_pos hr).le] using Real.sqrt_lt_sqrt hq.1 h2
  exact ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hq.1]; linarith,
    by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg q)]; linarith⟩

private lemma fderiv_comp_reflect_snd {g : ℝ × ℝ → ℝ} {r c : ℝ}
    (hg : DifferentiableOn ℝ g (Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r))
    (hsym : ∀ q u, (q, u) ∈ Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r →
      g (q, -u) = c * g (q, u)) {q u : ℝ}
    (hp : (q, u) ∈ Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r) :
    fderiv ℝ g (q, -u) (1, 0) = c * fderiv ℝ g (q, u) (1, 0) ∧
      fderiv ℝ g (q, -u) (0, 1) = -c * fderiv ℝ g (q, u) (0, 1) := by
  set W := Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r
  have hW_open : IsOpen W := Metric.isOpen_ball.prod Metric.isOpen_ball
  let σ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hσp : σ (q, u) ∈ W :=
    ⟨hp.1, by have hu := hp.2; rw [Metric.mem_ball, dist_zero_right] at hu ⊢; simpa [σ] using hu⟩
  have hd_p := (hg _ hp).differentiableAt (hW_open.mem_nhds hp)
  have hd_σp := (hg _ hσp).differentiableAt (hW_open.mem_nhds hσp)
  have hev : (fun z ↦ c * g z) =ᶠ[𝓝 (q, u)] g ∘ σ := by
    filter_upwards [hW_open.mem_nhds hp] with z hz; exact (hsym z.1 z.2 hz).symm
  have hf := ((hd_σp.hasFDerivAt.comp (q, u) σ.hasFDerivAt).congr_of_eventuallyEq hev).unique
    (hd_p.hasFDerivAt.const_mul c)
  have h10 := DFunLike.congr_fun hf (1, 0); have h01 := DFunLike.congr_fun hf (0, 1)
  have hneg01 : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  change fderiv ℝ g (q, -u) (0, -1) = c * fderiv ℝ g (q, u) (0, 1) at h01
  rw [hneg01, map_neg] at h01; exact ⟨by simpa [σ] using h10, by linarith⟩

private lemma contDiffOn_Ico_comp_sqrt_zero (m : ℕ) {K : ℝ × ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hK : ContDiffOn ℝ (2 * m : ℕ) K (Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r))
    (heven : ∀ q u, (q, u) ∈ Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r →
      K (q, -u) = K (q, u)) :
    ContDiffOn ℝ m (fun q ↦ K (q, Real.sqrt q)) (Set.Ico 0 (min (r / 2) ((r / 2) ^ 2))) := by
  induction m generalizing K with
  | zero => exact contDiffOn_zero_comp_sqrt hr hK
  | succ m ih =>
    set W : Set (ℝ × ℝ) := Metric.ball (0 : ℝ) r ×ˢ Metric.ball (0 : ℝ) r
    have hW_open : IsOpen W := Metric.isOpen_ball.prod Metric.isOpen_ball
    set δ₁ := min (r / 2) ((r / 2) ^ 2)
    have hδ₁ : 0 < δ₁ := lt_min (half_pos hr) (sq_pos_of_pos (half_pos hr))
    have hK' : ContDiffOn ℝ ((2 * m + 1 + 1 : ℕ) : WithTop ℕ∞) K W := by
      simpa [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] using hK
    let K_q : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ K p (1, 0)
    let K_u : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ K p (0, 1)
    have hKq_cd := (contDiffOn_fderiv_dir hW_open hK' (1, 0)).of_le
      (by norm_cast; omega : ((2 * m : ℕ) : WithTop ℕ∞) ≤ (2 * m + 1 : ℕ))
    have hKu_cd1 := contDiffOn_fderiv_dir hW_open hK' (0, 1)
    let K_uu : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ K_u p (0, 1)
    have hKuu_cd := contDiffOn_fderiv_dir hW_open hKu_cd1 (0, 1)
    let F_int : (ℝ × ℝ) → ℝ → ℝ := fun p t ↦ K_uu (p.1, t * p.2)
    have hF_int_cd : ContDiffOn ℝ (2 * m : ℕ) F_int.uncurry (W ×ˢ Set.uIcc (0 : ℝ) 1) := by
      have hmap : ContDiff ℝ (2 * m : ℕ) (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.1, z.2 * z.1.2)) :=
        contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
      refine hKuu_cd.comp hmap.contDiffOn ?_
      rintro ⟨⟨q, u⟩, t⟩ ⟨⟨hq, hu⟩, ht⟩; rw [Set.uIcc_of_le zero_le_one] at ht; refine ⟨hq, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu ⊢
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg u) ht.2).trans_lt hu
    let K₁ : ℝ × ℝ → ℝ := fun p ↦ K_q p + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, F_int p t
    have hK₁_cd : ContDiffOn ℝ (2 * m : ℕ) K₁ W := hKq_cd.add (contDiffOn_const.mul
      (ContDiffOn.parametric_intervalIntegral hW_open (n := (2 * m : ℕ)) hF_int_cd))
    have hK_diff : DifferentiableOn ℝ K W := hK'.differentiableOn (by norm_cast)
    have heven1 : ∀ q u, (q, u) ∈ W → K (q, -u) = 1 * K (q, u) := fun q u hp ↦ by
      rw [one_mul]; exact heven q u hp
    have hKu_odd : ∀ q u, (q, u) ∈ W → K_u (q, -u) = (-1 : ℝ) * K_u (q, u) := fun q u hp ↦ by
      have h := (fderiv_comp_reflect_snd hK_diff heven1 hp).2; dsimp only [K_u]; linarith
    have hKuu_even : ∀ q u, (q, u) ∈ W → K_uu (q, -u) = K_uu (q, u) := fun q u hp ↦ by
      have h := (fderiv_comp_reflect_snd (hKu_cd1.differentiableOn (by norm_cast)) hKu_odd hp).2
      dsimp only [K_uu]; linarith
    have hK₁_even : ∀ q u, (q, u) ∈ W → K₁ (q, -u) = K₁ (q, u) := by
      intro q u hp; dsimp only [K₁, K_q, F_int]
      have hq_ev := (fderiv_comp_reflect_snd hK_diff heven1 hp).1; rw [one_mul] at hq_ev
      rw [hq_ev]; congr 2; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htu : (q, t * u) ∈ W := by
        refine ⟨hp.1, ?_⟩
        have hu_lt := hp.2; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu_lt ⊢
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg u) ht.2).trans_lt hu_lt
      simpa [mul_neg] using hKuu_even q (t * u) htu
    have hIH := ih hK₁_cd hK₁_even
    have hftc : ∀ q u, |q| < r / 2 → |u| < r / 2 →
        K_u (q, u) = u * ∫ t in (0 : ℝ)..1, K_uu (q, t * u) := by
      intro q u hq hu; let γ : ℝ → ℝ × ℝ := fun t ↦ (q, t * u)
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ W := fun t ht ↦
        ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith,
          by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
             linarith [mul_le_of_le_one_left (abs_nonneg u) ht.2]⟩
      have hg_cd : ContDiffOn ℝ 1 (K_u ∘ γ) (Set.Icc 0 1) :=
        (hKu_cd1.of_le (by norm_cast; omega)).comp
          (contDiff_const.prodMk (contDiff_id.mul contDiff_const)).contDiffOn hγ_mem
      have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (K_u ∘ γ) t = u * K_uu (q, t * u) := by
        intro t ht
        have hd_Ku := (hKu_cd1.contDiffAt (hW_open.mem_nhds (hγ_mem t ht))).differentiableAt
          (by simp)
        have hd_γ : HasDerivAt γ (0, u) t :=
          HasDerivAt.prodMk (hasDerivAt_const t q) (by simpa using (hasDerivAt_id' t).mul_const u)
        rw [(hd_Ku.hasFDerivAt.comp_hasDerivAt t hd_γ).deriv,
          show ((0 : ℝ), u) = u • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]
      have hint := intervalIntegral.integral_deriv_of_contDiffOn_Icc hg_cd zero_le_one
      have h0_mem : (q, (0 : ℝ)) ∈ W :=
        ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith,
          Metric.mem_ball_self hr⟩
      have hKu0 : K_u (q, 0) = 0 := by have h := hKu_odd q 0 h0_mem; rw [neg_zero] at h; linarith
      have hcongr : (∫ t in (0 : ℝ)..1, deriv (K_u ∘ γ) t) =
          ∫ t in (0 : ℝ)..1, u * K_uu (q, t * u) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le zero_le_one] at ht; exact hg_deriv t ht
      simp only [Function.comp_apply, γ, one_mul, zero_mul, hKu0, sub_zero] at hint
      rw [← hint, hcongr, intervalIntegral.integral_const_mul]
    set f : ℝ → ℝ := fun q ↦ K (q, Real.sqrt q)
    have hderiv_pos : ∀ q ∈ Set.Ioo 0 δ₁, HasDerivAt f (K₁ (q, Real.sqrt q)) q := by
      intro q ⟨hq0, hqδ⟩
      have hq_lt : |q| < r / 2 := by rw [abs_of_pos hq0]; exact lt_of_lt_of_le hqδ (min_le_left _ _)
      have hsqrt_lt : |Real.sqrt q| < r / 2 := by
        rw [abs_of_pos (Real.sqrt_pos.mpr hq0)]
        simpa [Real.sqrt_sq (half_pos hr).le] using
          Real.sqrt_lt_sqrt hq0.le (lt_of_lt_of_le hqδ (min_le_right _ _))
      have hpW : (q, Real.sqrt q) ∈ W :=
        ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith,
          by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith⟩
      have hdK := (hK_diff _ hpW).differentiableAt (hW_open.mem_nhds hpW)
      have hcurve : HasDerivAt (fun q' : ℝ ↦ (q', Real.sqrt q')) (1, (2 * Real.sqrt q)⁻¹) q :=
        HasDerivAt.prodMk (hasDerivAt_id' q)
          (by simpa [one_div] using Real.hasDerivAt_sqrt hq0.ne')
      refine (hdK.hasFDerivAt.comp_hasDerivAt q hcurve).congr_deriv ?_
      rw [show ((1 : ℝ), (2 * Real.sqrt q)⁻¹) =
          (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (2 * Real.sqrt q)⁻¹ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, map_smul, one_smul, smul_eq_mul]
      change K_q (q, Real.sqrt q) + (2 * Real.sqrt q)⁻¹ * K_u (q, Real.sqrt q) = _
      rw [hftc q (Real.sqrt q) hq_lt hsqrt_lt]
      dsimp only [K₁, F_int]; field_simp [(Real.sqrt_pos.mpr hq0).ne']
    have hderiv_zero : HasDerivWithinAt f (K₁ (0, Real.sqrt 0)) (Set.Ico 0 δ₁) 0 := by
      have hf_cont : ContinuousWithinAt f (Set.Ioo 0 δ₁) 0 :=
        ((contDiffOn_zero.mp (contDiffOn_zero_comp_sqrt hr
          (hK.of_le (by norm_cast; omega)))) 0 ⟨le_rfl, hδ₁⟩).mono Ioo_subset_Ico_self
      have hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 δ₁) := fun q hq ↦
        (hderiv_pos q hq).differentiableAt.differentiableWithinAt
      have hf'_cont : ContinuousWithinAt (fun q ↦ K₁ (q, Real.sqrt q)) (Set.Ico 0 δ₁) 0 :=
        (contDiffOn_zero.mp (hIH.of_le (by norm_cast; omega))) 0 ⟨le_rfl, hδ₁⟩
      have hlim : Tendsto (deriv f) (𝓝[>] 0) (𝓝 (K₁ (0, Real.sqrt 0))) := by
        refine ((hf'_cont.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hδ₁)).mono
          Ioi_subset_Ici_self).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ₁] with q hq; exact (hderiv_pos q hq).deriv.symm
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv hf_diff hf_cont (Ioo_mem_nhdsGT hδ₁) hlim).mono
        Ico_subset_Ici_self
    have hall : ∀ q ∈ Set.Ico 0 δ₁, HasDerivWithinAt f (K₁ (q, Real.sqrt q)) (Set.Ico 0 δ₁) q := by
      intro q hq; rcases hq.1.eq_or_lt with rfl | hq_pos
      · exact hderiv_zero
      · exact (hderiv_pos q ⟨hq_pos, hq.2⟩).hasDerivWithinAt
    change ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) f (Set.Ico 0 δ₁)
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 δ₁)]
    exact ⟨fun q hq ↦ (hall q hq).differentiableWithinAt, fun hω ↦ by simp at hω,
      hIH.congr fun q hq ↦ (hall q hq).derivWithin (uniqueDiffOn_Ico 0 δ₁ q hq)⟩

private lemma contDiffWithinAt_nat_comp_sqrt_of_even (m : ℕ) {K : ℝ × ℝ → ℝ} {q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) {r : ℝ} (hr : 0 < r)
    (hK : ContDiffOn ℝ (2 * m : ℕ) K (Metric.ball q₀ r ×ˢ Metric.ball 0 (Real.sqrt q₀ + r)))
    (heven : ∀ q u, (q, u) ∈ Metric.ball q₀ r ×ˢ Metric.ball 0 (Real.sqrt q₀ + r) →
      K (q, -u) = K (q, u)) :
    ContDiffWithinAt ℝ m (fun q ↦ K (q, Real.sqrt q)) (Set.Ici 0) q₀ := by
  rcases hq₀.eq_or_lt with rfl | hq_pos
  · rw [Real.sqrt_zero, zero_add] at hK heven
    have hδ₁ : 0 < min (r / 2) ((r / 2) ^ 2) := lt_min (half_pos hr) (sq_pos_of_pos (half_pos hr))
    exact ((contDiffOn_Ico_comp_sqrt_zero m hr hK heven) 0 ⟨le_rfl, hδ₁⟩).mono_of_mem_nhdsWithin
      (Ico_mem_nhdsGE hδ₁)
  · have hU : IsOpen (Metric.ball q₀ r ×ˢ Metric.ball (0 : ℝ) (Real.sqrt q₀ + r)) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hp₀ : (q₀, Real.sqrt q₀) ∈ Metric.ball q₀ r ×ˢ Metric.ball (0 : ℝ) (Real.sqrt q₀ + r) :=
      ⟨Metric.mem_ball_self hr, by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (Real.sqrt_nonneg q₀)]; linarith⟩
    have hK_at := (hK.contDiffAt (hU.mem_nhds hp₀)).of_le
      (by norm_cast; omega : (m : WithTop ℕ∞) ≤ (2 * m : ℕ))
    have hsq_at : ContDiffAt ℝ m (fun q ↦ (q, Real.sqrt q)) q₀ :=
      (contDiffAt_id.prodMk (Real.contDiffAt_sqrt hq_pos.ne')).of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact (hK_at.comp q₀ hsq_at).contDiffWithinAt

/-- **Smoothness of Even Square-Root Substitutions on `[0, ∞)`.** -/
theorem contDiffWithinAt_comp_sqrt_of_even {K : ℝ × ℝ → ℝ} {q₀ : ℝ} (hq₀ : 0 ≤ q₀) {r : ℝ}
    (hr : 0 < r)
    (hK : ContDiffOn ℝ ∞ K (Metric.ball q₀ r ×ˢ Metric.ball 0 (Real.sqrt q₀ + r)))
    (heven : ∀ q u, (q, u) ∈ Metric.ball q₀ r ×ˢ Metric.ball 0 (Real.sqrt q₀ + r) →
      K (q, -u) = K (q, u)) :
    ContDiffWithinAt ℝ ∞ (fun q ↦ K (q, Real.sqrt q)) (Set.Ici 0) q₀ :=
  contDiffWithinAt_infty.mpr fun m ↦
    contDiffWithinAt_nat_comp_sqrt_of_even m hq₀ hr
      (hK.of_le (WithTop.coe_le_coe.mpr le_top)) heven

/-- Generalized `(α, β)` ambient volume density ratio `σ_vol(n, Φ, q)` at `q = ‖B‖²`. -/
noncomputable def FinslerVolumeChoice.genAlphaBetaDensity (vol : FinslerVolumeChoice) (n : ℕ)
    (Φ : ℝ → ℝ → ℝ) (q : ℝ) : ℝ := match vol with
  | .busemannHausdorff => alphaBetaBHVolumeFactor n (Real.sqrt q) (Φ q)
  | .holmesThompson => alphaBetaHTVolumeFactor n (Real.sqrt q) (Φ q)

theorem FinslerVolumeChoice.genAlphaBetaDensity_def (vol : FinslerVolumeChoice) (n : ℕ)
    (Φ : ℝ → ℝ → ℝ) (q : ℝ) : vol.genAlphaBetaDensity n Φ q = match vol with
      | .busemannHausdorff => alphaBetaBHVolumeFactor n (Real.sqrt q) (Φ q)
      | .holmesThompson => alphaBetaHTVolumeFactor n (Real.sqrt q) (Φ q) := rfl

@[simp, grind =] theorem FinslerVolumeChoice.genAlphaBetaDensity_busemannHausdorff (n : ℕ)
    (Φ : ℝ → ℝ → ℝ) (q : ℝ) : FinslerVolumeChoice.busemannHausdorff.genAlphaBetaDensity n Φ q =
      alphaBetaBHVolumeFactor n (Real.sqrt q) (Φ q) := rfl

@[simp, grind =] theorem FinslerVolumeChoice.genAlphaBetaDensity_holmesThompson (n : ℕ)
    (Φ : ℝ → ℝ → ℝ) (q : ℝ) : FinslerVolumeChoice.holmesThompson.genAlphaBetaDensity n Φ q =
      alphaBetaHTVolumeFactor n (Real.sqrt q) (Φ q) := rfl

@[simp, grind =] theorem FinslerVolumeChoice.genAlphaBetaDensity_const_one
    (vol : FinslerVolumeChoice) (n : ℕ) (q : ℝ) :
    vol.genAlphaBetaDensity n (fun _ _ ↦ (1 : ℝ)) q = 1 := by
  cases vol
  · exact alphaBetaBHVolumeFactor_const_one n (Real.sqrt q)
  · exact alphaBetaHTVolumeFactor_const_one n (Real.sqrt q)

@[grind =] theorem FinslerVolumeChoice.genAlphaBetaDensity_holmesThompson_randers (n : ℕ) (q : ℝ) :
    FinslerVolumeChoice.holmesThompson.genAlphaBetaDensity n (fun _ s ↦ 1 + s) q = 1 :=
  alphaBetaHTVolumeFactor_randers n (Real.sqrt q)

@[grind =] theorem FinslerVolumeChoice.genAlphaBetaDensity_busemannHausdorff_randersNavProfile
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    FinslerVolumeChoice.busemannHausdorff.genAlphaBetaDensity n randersNavProfile q = 1 :=
  alphaBetaBHVolumeFactor_randersNavProfile hn hq hq1

/-- Right-sided `q`-derivative `∂_q⁺ σ_vol(n, Φ, q)` along `[0, ∞)`. -/
noncomputable def FinslerVolumeChoice.genAlphaBetaDensityDeriv (vol : FinslerVolumeChoice) (n : ℕ)
    (Φ : ℝ → ℝ → ℝ) (q : ℝ) : ℝ := derivWithin (vol.genAlphaBetaDensity n Φ) (Set.Ici 0) q

theorem FinslerVolumeChoice.genAlphaBetaDensityDeriv_def (vol : FinslerVolumeChoice) (n : ℕ)
    (Φ : ℝ → ℝ → ℝ) (q : ℝ) : vol.genAlphaBetaDensityDeriv n Φ q =
      derivWithin (vol.genAlphaBetaDensity n Φ) (Set.Ici 0) q := rfl

/-- For `0 < q`, `genAlphaBetaDensityDeriv` agrees with the two-sided derivative `deriv`. -/
theorem FinslerVolumeChoice.genAlphaBetaDensityDeriv_eq_deriv_of_pos (vol : FinslerVolumeChoice)
    (n : ℕ) (Φ : ℝ → ℝ → ℝ) {q : ℝ} (hq : 0 < q) :
    vol.genAlphaBetaDensityDeriv n Φ q = deriv (vol.genAlphaBetaDensity n Φ) q :=
  derivWithin_of_mem_nhds (Ici_mem_nhds hq)

/-- Strict positivity `0 < vol.genAlphaBetaDensity n Φ q₀` for `n ≥ 2` and regular `Φ` at `q₀`. -/
theorem IsRegularGenAlphaBetaProfile.genAlphaBetaDensity_pos {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ q₀) (vol : FinslerVolumeChoice) {n : ℕ} (hn : 2 ≤ n) :
    0 < vol.genAlphaBetaDensity n Φ q₀ := by
  let b : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (Real.sqrt q₀)
  have hcov : covectorNormSq (1 : Matrix (Fin n) (Fin n) ℝ) b = q₀ := by
    rw [covectorNormSq_one_single, Real.sq_sqrt hΦ.nonneg]
  have hF := hcov ▸ isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile Matrix.PosDef.one
    b (hcov ▸ hΦ)
  cases vol with
  | busemannHausdorff =>
    have hcs := busemannHausdorffSigma_genAlphaBeta hn Matrix.PosDef.one b (hcov ▸ hΦ)
    rw [hcov, Matrix.det_one, Real.sqrt_one, mul_one] at hcs
    simpa [← hcs] using hF.busemannHausdorffSigma_pos
  | holmesThompson =>
    have hcs := holmesThompsonSigma_genAlphaBeta hn Matrix.PosDef.one b (hcov ▸ hΦ)
    rw [hcov, Matrix.det_one, Real.sqrt_one, mul_one] at hcs
    simpa [← hcs] using hF.holmesThompsonSigma_pos

private lemma exists_smooth_pos_box (k : ℕ) {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ}
    (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) :
    ∃ r > 0, ContDiffOn ℝ (k : ℕ) (Function.uncurry Φ)
        (Metric.ball q₀ r ×ˢ Metric.ball (0 : ℝ) (Real.sqrt q₀ + r)) ∧
      ∀ p ∈ Metric.ball q₀ r ×ˢ Metric.ball (0 : ℝ) (Real.sqrt q₀ + r),
        0 < Function.uncurry Φ p := by
  let K : Set (ℝ × ℝ) := ({q₀} : Set ℝ) ×ˢ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)
  let W := {p : ℝ × ℝ | ContDiffAt ℝ (k : ℕ) (Function.uncurry Φ) p ∧ 0 < Function.uncurry Φ p}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]; intro p ⟨hcd, hpos⟩
    exact Filter.inter_mem ((isOpen_contDiffAt_nat k (Function.uncurry Φ)).mem_nhds hcd)
      (hcd.continuousAt.eventually (lt_mem_nhds hpos))
  have hKW : K ⊆ W := by
    rintro ⟨q', s⟩ ⟨hq', hs⟩
    dsimp only at hq' hs; rw [Set.mem_singleton_iff] at hq'; subst q'
    exact ⟨(hΦ.contDiffAt_uncurry hs).of_le (WithTop.coe_le_coe.mpr le_top), hΦ.pos hs⟩
  obtain ⟨ε, hε, hthick⟩ :=
    (isCompact_singleton.prod isCompact_Icc).exists_thickening_subset_open hW_open hKW
  have hsub : Metric.ball q₀ (ε / 2) ×ˢ Metric.ball (0 : ℝ) (Real.sqrt q₀ + ε / 2) ⊆ W := by
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    dsimp only at hq hs; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    obtain ⟨s₀, hs₀, hds⟩ := exists_Icc_near (a := -Real.sqrt q₀) (b := Real.sqrt q₀)
      (by linarith [Real.sqrt_nonneg q₀]) (half_pos hε)
      ⟨by linarith [(abs_lt.mp hs).1], (abs_lt.mp hs).2⟩
    have hdist : dist (q, s) (q₀, s₀) < ε := by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hq).trans (half_lt_self hε)) (hds.trans (half_lt_self hε))
    exact hthick (Metric.mem_thickening_iff.mpr ⟨(q₀, s₀), ⟨Set.mem_singleton q₀, hs₀⟩, hdist⟩)
  exact ⟨ε / 2, half_pos hε, fun p hp ↦ (hsub hp).1.contDiffWithinAt, fun p hp ↦ (hsub hp).2⟩

private lemma integral_pi_even_cos (n : ℕ) (g : ℝ → ℝ) (u : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (n - 2) * g (-u * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (n - 2) * g (u * Real.cos θ) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ Real.sin θ ^ (n - 2) * g (u * Real.cos θ)) Real.pi (a := 0) (b := Real.pi)
  rw [sub_self, sub_zero] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.sin_pi_sub, Real.cos_pi_sub, mul_neg, neg_mul]

private lemma cos_prod_mem_box {q₀ r : ℝ} (z : (ℝ × ℝ) × ℝ)
    (hz : z ∈ (Metric.ball q₀ r ×ˢ Metric.ball (0 : ℝ) (Real.sqrt q₀ + r)) ×ˢ
      Set.uIcc (0 : ℝ) Real.pi) :
    (z.1.1, z.1.2 * Real.cos z.2) ∈
      Metric.ball q₀ r ×ˢ Metric.ball (0 : ℝ) (Real.sqrt q₀ + r) := by
  rcases z with ⟨⟨q, u⟩, θ⟩; refine ⟨hz.1.1, ?_⟩
  have hu := hz.1.2; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu ⊢; rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one θ)).trans_lt hu

private lemma contDiffWithinAt_bh_density (m n : ℕ) {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ}
    (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) :
    ContDiffWithinAt ℝ m (FinslerVolumeChoice.busemannHausdorff.genAlphaBetaDensity n Φ)
      (Set.Ici 0) q₀ := by
  obtain ⟨r, hr, hΦ_cd, hΦ_pos⟩ := exists_smooth_pos_box (2 * m) hΦ
  set V : Set (ℝ × ℝ) := Metric.ball q₀ r ×ˢ Metric.ball (0 : ℝ) (Real.sqrt q₀ + r)
  have hV_open : IsOpen V := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hcos_map : ContDiff ℝ (2 * m : ℕ) (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.1, z.1.2 * Real.cos z.2)) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.mul (Real.contDiff_cos.comp contDiff_snd))
  let F_bh : (ℝ × ℝ) → ℝ → ℝ := fun p θ ↦
    Real.sin θ ^ (n - 2) / (Function.uncurry Φ (p.1, p.2 * Real.cos θ)) ^ n
  have hF_bh_cd : ContDiffOn ℝ (2 * m : ℕ) F_bh.uncurry (V ×ˢ Set.uIcc (0 : ℝ) Real.pi) :=
    ((Real.contDiff_sin.comp contDiff_snd).pow (n - 2)).contDiffOn.div
      ((hΦ_cd.comp hcos_map.contDiffOn fun z hz ↦ cos_prod_mem_box z hz).pow n)
      fun z hz ↦ pow_ne_zero n (hΦ_pos _ (cos_prod_mem_box z hz)).ne'
  let D : ℝ × ℝ → ℝ := fun p ↦ ∫ θ in (0 : ℝ)..Real.pi, F_bh p θ
  have hD_cd : ContDiffOn ℝ (2 * m : ℕ) D V :=
    ContDiffOn.parametric_intervalIntegral hV_open (n := (2 * m : ℕ)) hF_bh_cd
  have hD_pos : ∀ p ∈ V, 0 < D p := fun p hp ↦ by
    have hcont : ContinuousOn (F_bh p) (Set.Icc 0 Real.pi) :=
      (Real.continuous_sin.pow (n - 2)).continuousOn.div
        ((hΦ_cd.continuousOn.comp
          (continuousOn_const.prodMk (continuousOn_const.mul Real.continuous_cos.continuousOn))
          fun θ hθ ↦ cos_prod_mem_box (p, θ) ⟨hp, by rwa [Set.uIcc_of_le Real.pi_pos.le]⟩).pow n)
        fun θ hθ ↦ pow_ne_zero n
          (hΦ_pos _ (cos_prod_mem_box (p, θ) ⟨hp, by rwa [Set.uIcc_of_le Real.pi_pos.le]⟩)).ne'
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont.intervalIntegrable_of_Icc Real.pi_pos.le) (fun θ hθ ↦ ?_) Real.pi_pos
    exact div_pos (pow_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (n - 2))
      (pow_pos (hΦ_pos _ (cos_prod_mem_box (p, θ)
        ⟨hp, by rw [Set.uIcc_of_le Real.pi_pos.le]; exact Ioo_subset_Icc_self hθ⟩)) n)
  let K : ℝ × ℝ → ℝ := fun p ↦ (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (n - 2)) / D p
  have hK_cd : ContDiffOn ℝ (2 * m : ℕ) K V :=
    contDiffOn_const.div hD_cd fun p hp ↦ (hD_pos p hp).ne'
  have hK_even : ∀ q u, (q, u) ∈ V → K (q, -u) = K (q, u) := fun q u _ ↦ by
    dsimp only [K, D, F_bh]; congr 1
    simpa only [div_eq_mul_inv] using
      integral_pi_even_cos n (fun s ↦ ((Function.uncurry Φ (q, s)) ^ n)⁻¹) u
  exact contDiffWithinAt_nat_comp_sqrt_of_even m hΦ.nonneg hr hK_cd hK_even

private lemma contDiffWithinAt_ht_density (m n : ℕ) {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ}
    (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) :
    ContDiffWithinAt ℝ m (FinslerVolumeChoice.holmesThompson.genAlphaBetaDensity n Φ)
      (Set.Ici 0) q₀ := by
  set k : ℕ := 2 * m
  obtain ⟨r, hr, hΦ_cd, _⟩ := exists_smooth_pos_box (k + 2) hΦ
  set V : Set (ℝ × ℝ) := Metric.ball q₀ r ×ˢ Metric.ball (0 : ℝ) (Real.sqrt q₀ + r)
  have hV_open : IsOpen V := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hcos_map : ContDiff ℝ (k : ℕ) (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.1, z.1.2 * Real.cos z.2)) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.mul (Real.contDiff_cos.comp contDiff_snd))
  have hd1_eq : ∀ p ∈ V, deriv (Φ p.1) p.2 = fderiv ℝ (Function.uncurry Φ) p (0, 1) := by
    intro p hp; have hd := (hΦ_cd.contDiffAt (hV_open.mem_nhds hp)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).deriv
  let Φ_s : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry Φ) p (0, 1)
  have hΦs_cd1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Φ_s V :=
    contDiffOn_fderiv_dir hV_open (by simpa [show k + 2 = k + 1 + 1 by omega] using hΦ_cd) (0, 1)
  let Φ_ss : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Φ_s p (0, 1)
  have hΦss_cd : ContDiffOn ℝ (k : ℕ) Φ_ss V := contDiffOn_fderiv_dir hV_open hΦs_cd1 (0, 1)
  have hd2_eq : ∀ p ∈ V, deriv (deriv (Φ p.1)) p.2 = Φ_ss p := by
    intro p hp
    have hev : (fun s ↦ Φ_s (p.1, s)) =ᶠ[𝓝 p.2] deriv (Φ p.1) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hV_open.mem_nhds hp)] with s hs
      exact (hd1_eq (p.1, s) hs).symm
    have hd := (hΦs_cd1.contDiffAt (hV_open.mem_nhds hp)).differentiableAt (by simp)
    exact ((hd.hasFDerivAt.comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1)
        (hasDerivAt_id' p.2))).congr_of_eventuallyEq hev.symm).deriv
  let T₂ : ℝ × ℝ → ℝ := fun p ↦
    Function.uncurry Φ p * (Function.uncurry Φ p - p.2 * Φ_s p) ^ (n - 2) *
      (Function.uncurry Φ p - p.2 * Φ_s p + (p.1 - p.2 ^ 2) * Φ_ss p)
  have hΦ0_cd : ContDiffOn ℝ (k : ℕ) (Function.uncurry Φ) V := hΦ_cd.of_le (by norm_cast; omega)
  have hP_cd : ContDiffOn ℝ (k : ℕ) (fun p ↦ Function.uncurry Φ p - p.2 * Φ_s p) V :=
    hΦ0_cd.sub (contDiffOn_snd.mul (hΦs_cd1.of_le (by norm_cast; omega)))
  have hT₂_cd : ContDiffOn ℝ (k : ℕ) T₂ V :=
    (hΦ0_cd.mul (hP_cd.pow (n - 2))).mul
      (hP_cd.add ((contDiffOn_fst.sub (contDiffOn_snd.pow 2)).mul hΦss_cd))
  let F_ht : (ℝ × ℝ) → ℝ → ℝ := fun p θ ↦ Real.sin θ ^ (n - 2) * T₂ (p.1, p.2 * Real.cos θ)
  have hF_ht_cd : ContDiffOn ℝ (k : ℕ) F_ht.uncurry (V ×ˢ Set.uIcc (0 : ℝ) Real.pi) :=
    ((Real.contDiff_sin.comp contDiff_snd).pow (n - 2)).contDiffOn.mul
      (hT₂_cd.comp hcos_map.contDiffOn fun z hz ↦ cos_prod_mem_box z hz)
  set C_sin := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (n - 2)
  let K : ℝ × ℝ → ℝ := fun p ↦ (∫ θ in (0 : ℝ)..Real.pi, F_ht p θ) / C_sin
  have hK_cd : ContDiffOn ℝ (k : ℕ) K V :=
    (ContDiffOn.parametric_intervalIntegral hV_open (n := (k : ℕ)) hF_ht_cd).div_const C_sin
  have hK_even : ∀ q u, (q, u) ∈ V → K (q, -u) = K (q, u) := fun q u _ ↦ by
    dsimp only [K, F_ht]; congr 1; exact integral_pi_even_cos n (fun s ↦ T₂ (q, s)) u
  have hcomp := contDiffWithinAt_nat_comp_sqrt_of_even m hΦ.nonneg hr hK_cd hK_even
  have hball_q : Metric.ball q₀ r ∈ 𝓝[Set.Ici 0] q₀ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds q₀ hr)
  have hsqrt_mem : ∀ᶠ q in 𝓝[Set.Ici 0] q₀,
      Real.sqrt q ∈ Metric.ball (0 : ℝ) (Real.sqrt q₀ + r) :=
    Real.continuous_sqrt.continuousWithinAt.eventually (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (Real.sqrt_nonneg q₀)]; linarith))
  have hht_eq : ∀ q ≥ 0, q ∈ Metric.ball q₀ r →
      Real.sqrt q ∈ Metric.ball (0 : ℝ) (Real.sqrt q₀ + r) →
      FinslerVolumeChoice.holmesThompson.genAlphaBetaDensity n Φ q = K (q, Real.sqrt q) := by
    intro q hq0 hqb hsqb
    simp only [FinslerVolumeChoice.genAlphaBetaDensity_holmesThompson, alphaBetaHTVolumeFactor_def,
      K, F_ht]; congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hpθ := cos_prod_mem_box ((q, Real.sqrt q), θ) ⟨⟨hqb, hsqb⟩, hθ⟩
    rw [alphaBetaT_eq_genAlphaBeta n hq0 Φ]; dsimp only [T₂, Function.uncurry]
    rw [genAlphaBetaP_apply, genAlphaBetaD0_apply, hd1_eq _ hpθ, hd2_eq _ hpθ]
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hball_q, hsqrt_mem] with q hq0 hqb hsqb
    exact hht_eq q hq0 hqb hsqb
  · refine hht_eq q₀ hΦ.nonneg (Metric.mem_ball_self hr) ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (Real.sqrt_nonneg q₀)]; linarith

/-- **Right-Sided `C^∞` Smoothness of Generalized `(α, β)` Volume Densities on `[0, ∞)`.** -/
theorem IsSmoothGenAlphaBetaProfile.contDiffWithinAt_genAlphaBetaDensity
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) (vol : FinslerVolumeChoice)
    (n : ℕ) : ContDiffWithinAt ℝ ∞ (vol.genAlphaBetaDensity n Φ) (Set.Ici 0) q₀ := by
  refine contDiffWithinAt_infty.mpr fun m ↦ ?_
  cases vol
  · exact contDiffWithinAt_bh_density m n hΦ
  · exact contDiffWithinAt_ht_density m n hΦ

/-- **Right-Sided `C^∞` Smoothness of `genAlphaBetaDensityDeriv` on `[0, ∞)`.** -/
theorem IsSmoothGenAlphaBetaProfile.contDiffWithinAt_genAlphaBetaDensityDeriv
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) (vol : FinslerVolumeChoice)
    (n : ℕ) : ContDiffWithinAt ℝ ∞ (vol.genAlphaBetaDensityDeriv n Φ) (Set.Ici 0) q₀ :=
  (hΦ.contDiffWithinAt_genAlphaBetaDensity vol n).derivWithin (uniqueDiffOn_Ici 0) le_rfl
    hΦ.nonneg

/-- **Right-Sided Derivative of `genAlphaBetaDensity` on `[0, ∞)`.** -/
theorem IsSmoothGenAlphaBetaProfile.hasDerivWithinAt_genAlphaBetaDensity
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) (vol : FinslerVolumeChoice)
    (n : ℕ) : HasDerivWithinAt (vol.genAlphaBetaDensity n Φ)
      (vol.genAlphaBetaDensityDeriv n Φ q₀) (Set.Ici 0) q₀ :=
  ((hΦ.contDiffWithinAt_genAlphaBetaDensity vol n).differentiableWithinAt
    (by simp)).hasDerivWithinAt

private lemma hasFDerivAt_comp_of_eventually_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → ℝ} {g' : ℝ} {s : Set ℝ} {q : E → ℝ} {q' : E →L[ℝ] ℝ} {x : E}
    (hg : HasDerivWithinAt g g' s (q x)) (hq : HasFDerivAt q q' x)
    (hmem : ∀ᶠ y in 𝓝 x, q y ∈ s) : HasFDerivAt (g ∘ q) (g' • q') x := hg.comp_hasFDerivAt x hq hmem

/-- Combined hypersurface volume conversion factor `Λ(q, r) = σ_vol(n, Φ, q) * ψ(q, r)`. -/
noncomputable def genAlphaBetaLambda (vol : FinslerVolumeChoice) (n : ℕ) (Φ : ℝ → ℝ → ℝ)
    (q r : ℝ) : ℝ := vol.genAlphaBetaDensity n Φ q * genAlphaBetaDualProfile Φ q r

theorem genAlphaBetaLambda_def (vol : FinslerVolumeChoice) (n : ℕ) (Φ : ℝ → ℝ → ℝ) (q r : ℝ) :
    genAlphaBetaLambda vol n Φ q r =
      vol.genAlphaBetaDensity n Φ q * genAlphaBetaDualProfile Φ q r := rfl

@[simp, grind =] theorem genAlphaBetaLambda_apply (vol : FinslerVolumeChoice) (n : ℕ)
    (Φ : ℝ → ℝ → ℝ) (q r : ℝ) : genAlphaBetaLambda vol n Φ q r =
      vol.genAlphaBetaDensity n Φ q * genAlphaBetaDualProfile Φ q r := rfl

/-- Right-sided `q`-partial derivative `Λ_q(q, r)` of `genAlphaBetaLambda`. -/
noncomputable def genAlphaBetaLambdaQ (vol : FinslerVolumeChoice) (n : ℕ) (Φ : ℝ → ℝ → ℝ)
    (q r : ℝ) : ℝ :=
  vol.genAlphaBetaDensityDeriv n Φ q * genAlphaBetaDualProfile Φ q r +
    vol.genAlphaBetaDensity n Φ q * deriv (fun q' ↦ genAlphaBetaDualProfile Φ q' r) q

theorem genAlphaBetaLambdaQ_def (vol : FinslerVolumeChoice) (n : ℕ) (Φ : ℝ → ℝ → ℝ) (q r : ℝ) :
    genAlphaBetaLambdaQ vol n Φ q r =
      vol.genAlphaBetaDensityDeriv n Φ q * genAlphaBetaDualProfile Φ q r +
        vol.genAlphaBetaDensity n Φ q * deriv (fun q' ↦ genAlphaBetaDualProfile Φ q' r) q := rfl

@[simp, grind =] theorem genAlphaBetaLambdaQ_apply (vol : FinslerVolumeChoice) (n : ℕ)
    (Φ : ℝ → ℝ → ℝ) (q r : ℝ) : genAlphaBetaLambdaQ vol n Φ q r =
      vol.genAlphaBetaDensityDeriv n Φ q * genAlphaBetaDualProfile Φ q r +
        vol.genAlphaBetaDensity n Φ q * deriv (fun q' ↦ genAlphaBetaDualProfile Φ q' r) q := rfl

/-- Angular `r`-partial derivative `Λ_r(q, r)` of `genAlphaBetaLambda`. -/
noncomputable def genAlphaBetaLambdaR (vol : FinslerVolumeChoice) (n : ℕ) (Φ : ℝ → ℝ → ℝ)
    (q r : ℝ) : ℝ := vol.genAlphaBetaDensity n Φ q * deriv (genAlphaBetaDualProfile Φ q) r

theorem genAlphaBetaLambdaR_def (vol : FinslerVolumeChoice) (n : ℕ) (Φ : ℝ → ℝ → ℝ) (q r : ℝ) :
    genAlphaBetaLambdaR vol n Φ q r =
      vol.genAlphaBetaDensity n Φ q * deriv (genAlphaBetaDualProfile Φ q) r := rfl

@[simp, grind =] theorem genAlphaBetaLambdaR_apply (vol : FinslerVolumeChoice) (n : ℕ)
    (Φ : ℝ → ℝ → ℝ) (q r : ℝ) : genAlphaBetaLambdaR vol n Φ q r =
      vol.genAlphaBetaDensity n Φ q * deriv (genAlphaBetaDualProfile Φ q) r := rfl

/-- Strict positivity `0 < genAlphaBetaLambda vol n Φ q₀ r₀` for `n ≥ 2` and `r₀ ∈ [-√q₀, √q₀]`. -/
theorem genAlphaBetaLambda_pos (vol : FinslerVolumeChoice) {n : ℕ} (hn : 2 ≤ n)
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsRegularGenAlphaBetaProfile Φ q₀) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)) :
    0 < genAlphaBetaLambda vol n Φ q₀ r₀ :=
  mul_pos (hΦ.genAlphaBetaDensity_pos vol hn) (genAlphaBetaDualProfile_pos hΦ hr₀)

/-- `genAlphaBetaLambdaQ` equals `derivWithin` of `q' ↦ genAlphaBetaLambda vol n Φ q' r₀` on
`Set.Ici 0`. -/
theorem genAlphaBetaLambdaQ_eq_derivWithin (vol : FinslerVolumeChoice) (n : ℕ)
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)) :
    genAlphaBetaLambdaQ vol n Φ q₀ r₀ =
      derivWithin (fun q' ↦ genAlphaBetaLambda vol n Φ q' r₀) (Set.Ici 0) q₀ := by
  have hd_σ := hΦ.hasDerivWithinAt_genAlphaBetaDensity vol n
  have hψ_cd : ContDiffAt ℝ ∞ (fun q' ↦ genAlphaBetaDualProfile Φ q' r₀) q₀ :=
    (hΦ.contDiffAt_uncurry_genAlphaBetaDualProfile hr₀).comp q₀
      (contDiffAt_id.prodMk contDiffAt_const)
  have hd_ψ := ((hψ_cd.differentiableAt (by simp)).hasDerivAt).hasDerivWithinAt (s := Set.Ici 0)
  exact ((hd_σ.mul hd_ψ).derivWithin (uniqueDiffOn_Ici 0 q₀ hΦ.nonneg)).symm

/-- For `0 < q₀`, `genAlphaBetaLambdaQ` agrees with the two-sided `q`-derivative `deriv`. -/
theorem genAlphaBetaLambdaQ_eq_deriv_of_pos (vol : FinslerVolumeChoice) (n : ℕ)
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) (hq₀ : 0 < q₀) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)) :
    genAlphaBetaLambdaQ vol n Φ q₀ r₀ =
      deriv (fun q' ↦ genAlphaBetaLambda vol n Φ q' r₀) q₀ := by
  rw [genAlphaBetaLambdaQ_eq_derivWithin vol n hΦ hr₀, derivWithin_of_mem_nhds (Ici_mem_nhds hq₀)]

/-- `genAlphaBetaLambdaR` equals the partial `r`-derivative of `genAlphaBetaLambda`. -/
theorem genAlphaBetaLambdaR_eq_deriv (vol : FinslerVolumeChoice) (n : ℕ) (Φ : ℝ → ℝ → ℝ)
    (q r : ℝ) : genAlphaBetaLambdaR vol n Φ q r = deriv (genAlphaBetaLambda vol n Φ q) r :=
  (deriv_const_mul_field (vol.genAlphaBetaDensity n Φ q)).symm

private lemma contDiffWithinAt_comp_fst_Ici {g : ℝ → ℝ} {q₀ r₀ : ℝ}
    (hg : ContDiffWithinAt ℝ ∞ g (Set.Ici 0) q₀) :
    ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ ↦ g p.1) (Set.Ici 0 ×ˢ Set.univ) (q₀, r₀) :=
  hg.comp (q₀, r₀) contDiffWithinAt_fst fun _ hp ↦ hp.1

/-- Joint `ContDiffWithinAt ℝ ∞` of `Function.uncurry (genAlphaBetaLambda vol n Φ)`. -/
theorem contDiffWithinAt_uncurry_genAlphaBetaLambda (vol : FinslerVolumeChoice) (n : ℕ)
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)) :
    ContDiffWithinAt ℝ ∞ (Function.uncurry (genAlphaBetaLambda vol n Φ))
      (Set.Ici 0 ×ˢ Set.univ) (q₀, r₀) :=
  (contDiffWithinAt_comp_fst_Ici (hΦ.contDiffWithinAt_genAlphaBetaDensity vol n)).mul
    (hΦ.contDiffAt_uncurry_genAlphaBetaDualProfile hr₀).contDiffWithinAt

/-- Joint `ContDiffWithinAt ℝ ∞` of `Function.uncurry (genAlphaBetaLambdaQ vol n Φ)`. -/
theorem contDiffWithinAt_uncurry_genAlphaBetaLambdaQ (vol : FinslerVolumeChoice) (n : ℕ)
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)) :
    ContDiffWithinAt ℝ ∞ (Function.uncurry (genAlphaBetaLambdaQ vol n Φ))
      (Set.Ici 0 ×ˢ Set.univ) (q₀, r₀) :=
  ((contDiffWithinAt_comp_fst_Ici (hΦ.contDiffWithinAt_genAlphaBetaDensityDeriv vol n)).mul
    (hΦ.contDiffAt_uncurry_genAlphaBetaDualProfile hr₀).contDiffWithinAt).add
    ((contDiffWithinAt_comp_fst_Ici (hΦ.contDiffWithinAt_genAlphaBetaDensity vol n)).mul
      (hΦ.contDiffAt_deriv_fst_genAlphaBetaDualProfile hr₀).contDiffWithinAt)

/-- Joint `ContDiffWithinAt ℝ ∞` of `Function.uncurry (genAlphaBetaLambdaR vol n Φ)`. -/
theorem contDiffWithinAt_uncurry_genAlphaBetaLambdaR (vol : FinslerVolumeChoice) (n : ℕ)
    {Φ : ℝ → ℝ → ℝ} {q₀ : ℝ} (hΦ : IsSmoothGenAlphaBetaProfile Φ q₀) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc (-Real.sqrt q₀) (Real.sqrt q₀)) :
    ContDiffWithinAt ℝ ∞ (Function.uncurry (genAlphaBetaLambdaR vol n Φ))
      (Set.Ici 0 ×ˢ Set.univ) (q₀, r₀) :=
  (contDiffWithinAt_comp_fst_Ici (hΦ.contDiffWithinAt_genAlphaBetaDensity vol n)).mul
    (hΦ.contDiffAt_deriv_snd_genAlphaBetaDualProfile hr₀).contDiffWithinAt

end EvenSqrtAndDensity

/-! ### 4. Coordinate-Free Fiber Generalized $(\alpha, \beta)$-Norms -/

section FiberGenAlphaBetaBasic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinate-free generalized `(α, β)` norm `F(y) = ‖y‖ * Φ(‖B‖², ⟪B, y⟫ / ‖y‖)` on a real
inner-product space `V`, vanishing at `y = 0`. -/
noncomputable def fiberGenAlphaBetaNorm (B : V) (Φ : ℝ → ℝ → ℝ) (y : V) : ℝ := by
  classical exact if y = 0 then 0 else ‖y‖ * Φ (‖B‖ ^ 2) (⟪B, y⟫ / ‖y‖)

theorem fiberGenAlphaBetaNorm_def (B : V) (Φ : ℝ → ℝ → ℝ) (y : V) [Decidable (y = 0)] :
    fiberGenAlphaBetaNorm B Φ y = if y = 0 then 0 else ‖y‖ * Φ (‖B‖ ^ 2) (⟪B, y⟫ / ‖y‖) := by
  rw [fiberGenAlphaBetaNorm]; congr

@[simp, grind =] theorem fiberGenAlphaBetaNorm_zero (B : V) (Φ : ℝ → ℝ → ℝ) :
    fiberGenAlphaBetaNorm B Φ 0 = 0 := by simp [fiberGenAlphaBetaNorm]

@[grind =] theorem fiberGenAlphaBetaNorm_of_ne_zero (B : V) (Φ : ℝ → ℝ → ℝ) {y : V} (hy : y ≠ 0) :
    fiberGenAlphaBetaNorm B Φ y = ‖y‖ * Φ (‖B‖ ^ 2) (⟪B, y⟫ / ‖y‖) := by
  simp [fiberGenAlphaBetaNorm, hy]

/-- Positive homogeneity `F(t • y) = t * F(y)` (`0 < t`) for `fiberGenAlphaBetaNorm`. -/
theorem fiberGenAlphaBetaNorm_pos_smul (B : V) (Φ : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 < t) (y : V) :
    fiberGenAlphaBetaNorm B Φ (t • y) = t * fiberGenAlphaBetaNorm B Φ y := by
  by_cases hy : y = 0
  · subst hy; simp
  rw [fiberGenAlphaBetaNorm_of_ne_zero B Φ (smul_ne_zero ht.ne' hy),
    fiberGenAlphaBetaNorm_of_ne_zero B Φ hy, norm_smul, Real.norm_of_nonneg ht.le,
    real_inner_smul_right, mul_div_mul_left _ _ ht.ne', mul_assoc]

@[simp]
theorem fiberGenAlphaBetaNorm_const_one (B : V) (y : V) :
    fiberGenAlphaBetaNorm B (fun _ _ ↦ (1 : ℝ)) y = ‖y‖ := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [fiberGenAlphaBetaNorm_of_ne_zero B _ hy, mul_one]

/-- Isometric coordinate transport `fiberGenAlphaBetaNorm B Φ ∘ e.symm =
alphaBetaNorm 1 (e B) (Φ (‖B‖²))` under `e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`. -/
theorem fiberGenAlphaBetaNorm_comp_symm {n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : V) (Φ : ℝ → ℝ → ℝ) :
    fiberGenAlphaBetaNorm B Φ ∘ e.symm = alphaBetaNorm 1 (e B) (Φ (‖B‖ ^ 2)) := by
  ext u; by_cases hu : u = 0
  · subst hu; simp [alphaBetaNorm_apply]
  have heu : e.symm u ≠ 0 := fun h0 ↦ hu (by simpa using congrArg e h0)
  have hinner : ⟪B, e.symm u⟫ = ⟪e B, u⟫ := by
    rw [← e.inner_map_map B (e.symm u), e.apply_symm_apply]
  simp only [Function.comp_apply, fiberGenAlphaBetaNorm_of_ne_zero B Φ heu, alphaBetaNorm_apply,
    hu, ↓reduceIte, e.symm.norm_map, riemannianNorm_one, hinner]

private lemma norm_dualVec_eq {n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : V →L[ℝ] ℝ) :
    ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (ξ.comp e.symm.toLinearIsometry.toContinuousLinearMap)‖ = ‖ξ‖ := by
  rw [LinearIsometryEquiv.norm_map]
  exact le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun u ↦ by
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, e.symm.norm_map] using ξ.le_opNorm (e.symm u))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, e.symm_apply_apply, e.norm_map] using
        (ξ.comp e.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (e v))

private lemma inner_mem_Icc_sqrt_sq {nBar : V} (hnBar : ‖nBar‖ = 1) (B : V) :
    ⟪nBar, B⟫ ∈ Set.Icc (-Real.sqrt (‖B‖ ^ 2)) (Real.sqrt (‖B‖ ^ 2)) := abs_le.mp <|
  calc |⟪nBar, B⟫| ≤ ‖nBar‖ * ‖B‖ := abs_real_inner_le_norm nBar B
    _ = Real.sqrt (‖B‖ ^ 2) := by rw [hnBar, one_mul, Real.sqrt_sq (norm_nonneg B)]

end FiberGenAlphaBetaBasic

section FiberGenAlphaBetaFiniteDim
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Fiber Strong Convexity of Regular Generalized `(α, β)` Norms.** -/
theorem isFiberMinkowskiNorm_fiberGenAlphaBetaNorm {B : V} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B‖ ^ 2)) :
    IsFiberMinkowskiNorm (fiberGenAlphaBetaNorm B Φ) := by
  let e := (stdOrthonormalBasis ℝ V).repr
  rw [isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e, fiberGenAlphaBetaNorm_comp_symm e]
  have hnorm : ‖e B‖ ^ 2 = ‖B‖ ^ 2 := by rw [e.norm_map]
  exact hnorm ▸ isMinkowskiNorm_alphaBetaNorm_one_of_isRegularGenAlphaBetaProfile (hnorm ▸ hΦ)

/-- **Coordinate-Free Dual Norm of a Generalized `(α, β)` Norm (`ξ ≠ 0`).** -/
theorem fiberDualNorm_fiberGenAlphaBetaNorm {B : V} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B‖ ^ 2)) {ξ : V →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    fiberDualNorm (fiberGenAlphaBetaNorm B Φ) ξ =
      ‖ξ‖ * genAlphaBetaDualProfile Φ (‖B‖ ^ 2) (ξ B / ‖ξ‖) := by
  let e := (stdOrthonormalBasis ℝ V).repr
  let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))).symm
    (ξ.comp e.symm.toLinearIsometry.toContinuousLinearMap)
  have hu_norm : ‖u‖ = ‖ξ‖ := norm_dualVec_eq e ξ
  have hu_ne : u ≠ 0 := by rw [← norm_ne_zero_iff, hu_norm, norm_ne_zero_iff]; exact hξ
  have hu_B : ⟪u, e B⟫ = ξ B := by simp [u, InnerProductSpace.toDual_symm_apply]
  have hnorm_B : ‖e B‖ ^ 2 = ‖B‖ ^ 2 := by rw [e.norm_map]
  rw [fiberDualNorm_eq_dualNorm_comp e, fiberGenAlphaBetaNorm_comp_symm e]
  change dualNorm (alphaBetaNorm 1 (e B) (Φ (‖B‖ ^ 2))) u = _
  rw [← hnorm_B, dualNorm_alphaBetaNorm_one (hnorm_B ▸ hΦ) hu_ne, hnorm_B, hu_norm, hu_B]

/-- **Coordinate-Free Volume Density Ratio of a Generalized `(α, β)` Norm (`dim V ≥ 2`).** -/
theorem densityRatio_fiberGenAlphaBetaNorm (vol : FinslerVolumeChoice)
    (hn : 2 ≤ Module.finrank ℝ V) {B : V} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B‖ ^ 2)) :
    vol.densityRatio (fiberGenAlphaBetaNorm B Φ) =
      vol.genAlphaBetaDensity (Module.finrank ℝ V) Φ (‖B‖ ^ 2) := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hcov : covectorNormSq (1 : Matrix (Fin (Module.finrank ℝ V))
      (Fin (Module.finrank ℝ V)) ℝ) (e B) = ‖B‖ ^ 2 := by rw [covectorNormSq_one, e.norm_map]
  rw [vol.densityRatio_eq_comp e, fiberGenAlphaBetaNorm_comp_symm e]
  cases vol with
  | busemannHausdorff =>
    simpa only [FinslerVolumeChoice.genAlphaBetaDensity_busemannHausdorff, hcov, Matrix.det_one,
      Real.sqrt_one, mul_one] using
      busemannHausdorffSigma_genAlphaBeta hn Matrix.PosDef.one (e B) (hcov ▸ hΦ)
  | holmesThompson =>
    simpa only [FinslerVolumeChoice.genAlphaBetaDensity_holmesThompson, hcov, Matrix.det_one,
      Real.sqrt_one, mul_one] using
      holmesThompsonSigma_genAlphaBeta hn Matrix.PosDef.one (e B) (hcov ▸ hΦ)

/-- **Coordinate-Free Conormal and Inverse-Legendre Comparison.** -/
theorem fiber_genAlphaBeta_conormal_normal_comparison {B : V} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B‖ ^ 2)) {nBar : V} (hnBar : ‖nBar‖ = 1) :
    let F := fiberGenAlphaBetaNorm B Φ; let νBar : V →L[ℝ] ℝ := innerSL ℝ nBar
    let q := ‖B‖ ^ 2; let r := ⟪nBar, B⟫; let B_top := B - r • nBar
    let ψ := genAlphaBetaDualProfile Φ q r; let ψ_r := deriv (genAlphaBetaDualProfile Φ q) r
    fiberDualNorm F (ψ⁻¹ • νBar) = 1 ∧
      fiberLegendreInv F (ψ⁻¹ • νBar) = ψ • nBar + ψ_r • B_top ∧
      fiberLegendreInv F νBar = ψ • (ψ • nBar + ψ_r • B_top) := by
  intro F νBar q r B_top ψ ψ_r
  let iso := (stdOrthonormalBasis ℝ V).repr
  have hF := isFiberMinkowskiNorm_fiberGenAlphaBetaNorm hΦ
  have hcov_B : covectorNormSq (1 : Matrix (Fin (Module.finrank ℝ V))
      (Fin (Module.finrank ℝ V)) ℝ) (iso B) = ‖B‖ ^ 2 := by rw [covectorNormSq_one, iso.norm_map]
  have hcov_n : covectorNormSq (1 : Matrix (Fin (Module.finrank ℝ V))
      (Fin (Module.finrank ℝ V)) ℝ) (iso nBar) = 1 := by
    rw [covectorNormSq_one, iso.norm_map, hnBar, one_pow]
  have hr_eq : ⟪iso nBar, WithLp.toLp 2 ((1 : Matrix _ _ ℝ)⁻¹ *ᵥ (iso B).ofLp)⟫ = r := by
    rw [inv_one, one_mulVec, WithLp.toLp_ofLp, iso.inner_map_map]
  have hψ_pos : 0 < ψ := genAlphaBetaDualProfile_pos hΦ (inner_mem_Icc_sqrt_sq hnBar B)
  have hdual_vec : (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))).symm
      ((ψ⁻¹ • νBar).comp iso.symm.toLinearIsometry.toContinuousLinearMap) = ψ⁻¹ • iso nBar := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, real_inner_smul_left]
    simp [νBar, innerSL_apply_apply, ← iso.inner_map_map nBar (iso.symm u)]
  have hconormal : fiberDualNorm F (ψ⁻¹ • νBar) = 1 := by
    rw [fiberDualNorm_eq_dualNorm_comp iso, hdual_vec, fiberGenAlphaBetaNorm_comp_symm iso]
    have hc := conormal_comparison Matrix.PosDef.one (iso B) (hcov_B ▸ hΦ) hcov_n
    dsimp only at hc; rwa [hcov_B, hr_eq] at hc
  have hnormal : fiberLegendreInv F (ψ⁻¹ • νBar) = ψ • nBar + ψ_r • B_top := by
    apply iso.injective
    rw [hF.map_fiberLegendreInv iso, hdual_vec, fiberGenAlphaBetaNorm_comp_symm iso]
    have hn := normal_comparison Matrix.PosDef.one (iso B) (hcov_B ▸ hΦ) hcov_n
    dsimp only at hn; rw [hcov_B, hr_eq] at hn
    rw [hn, inv_one, one_mulVec, one_mulVec, WithLp.toLp_ofLp, WithLp.toLp_ofLp,
      map_add, map_smul, map_smul, map_sub, map_smul]
  have hleg_unnorm : fiberLegendreInv F νBar = ψ • (ψ • nBar + ψ_r • B_top) := by
    conv_lhs => rw [show νBar = ψ • (ψ⁻¹ • νBar) by
      rw [smul_smul, mul_inv_cancel₀ hψ_pos.ne', one_smul]]
    rw [hF.fiberLegendreInv_pos_smul hψ_pos, hnormal]
  exact ⟨hconormal, hnormal, hleg_unnorm⟩

/-- **Coordinate-Free Normal, Contracted Hypersurface Volume, and Flux Comparison.** -/
theorem fiber_genAlphaBeta_normal_volume_flux_comparison (vol : FinslerVolumeChoice) {m : ℕ}
    (hm : 1 ≤ m) (hdim : Module.finrank ℝ V = m + 1) {B : V} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖B‖ ^ 2))
    (Ω : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) {nBar : V} (hnBar : ‖nBar‖ = 1)
    (e : Fin m → V) (he_orth : ∀ i, ⟪nBar, e i⟫ = 0) :
    let F := fiberGenAlphaBetaNorm B Φ; let νBar : V →L[ℝ] ℝ := innerSL ℝ nBar
    let q := ‖B‖ ^ 2; let r := ⟪nBar, B⟫; let B_top := B - r • nBar
    let ψ := genAlphaBetaDualProfile Φ q r; let ψ_r := deriv (genAlphaBetaDualProfile Φ q) r
    fiberDualNorm F (ψ⁻¹ • νBar) = 1 ∧
      fiberLegendreInv F (ψ⁻¹ • νBar) = ψ • nBar + ψ_r • B_top ∧
      fiberLegendreInv F νBar = ψ • (ψ • nBar + ψ_r • B_top) ∧
      (vol.densityRatio F • Ω) (Fin.cons (fiberLegendreInv F (ψ⁻¹ • νBar)) e) =
        genAlphaBetaLambda vol (m + 1) Φ q r * Ω (Fin.cons nBar e) ∧
      ∀ X : V, ((ψ⁻¹ • νBar) X) * genAlphaBetaLambda vol (m + 1) Φ q r =
        vol.densityRatio F * ⟪nBar, X⟫ := by
  intro F νBar q r B_top ψ ψ_r
  obtain ⟨hc, hn, hn_unnorm⟩ := fiber_genAlphaBeta_conormal_normal_comparison hΦ hnBar
  have hnBar_ne : nBar ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnBar; norm_num at hnBar
  have hB_orth : ⟪nBar, B_top⟫ = 0 := by
    simp only [B_top, r, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hnBar, one_pow, mul_one, sub_self]
  have hrho : vol.densityRatio F = vol.genAlphaBetaDensity (m + 1) Φ q := by
    rw [densityRatio_fiberGenAlphaBetaNorm vol (by omega) hΦ, hdim]
  have hvol_eq : (vol.densityRatio F • Ω) (Fin.cons (fiberLegendreInv F (ψ⁻¹ • νBar)) e) =
      genAlphaBetaLambda vol (m + 1) Φ q r * Ω (Fin.cons nBar e) := by
    rw [hn, induced_volume_contraction_of_orthogonal hdim Ω (vol.densityRatio F) ψ ψ_r nBar nBar
      B_top hnBar_ne e he_orth hB_orth, hrho, genAlphaBetaLambda_apply]
  have hψ_pos : 0 < ψ := genAlphaBetaDualProfile_pos hΦ (inner_mem_Icc_sqrt_sq hnBar B)
  refine ⟨hc, hn, hn_unnorm, hvol_eq, fun X ↦ ?_⟩
  simp only [smul_apply, νBar, innerSL_apply_apply, smul_eq_mul, genAlphaBetaLambda_apply, ← hrho]
  calc (ψ⁻¹ * ⟪nBar, X⟫) * (vol.densityRatio F * ψ)
      = (ψ⁻¹ * ψ) * (vol.densityRatio F * ⟪nBar, X⟫) := by ring
    _ = vol.densityRatio F * ⟪nBar, X⟫ := by rw [inv_mul_cancel₀ hψ_pos.ne', one_mul]

/-- **Randers Navigation Dual Norm (`F*(ξ) = ‖ξ‖ + ξ W`).** -/
theorem fiberDualNorm_randersNavProfile {W : V} (hW : ‖W‖ ^ 2 < 1) (ξ : V →L[ℝ] ℝ) :
    fiberDualNorm (fiberGenAlphaBetaNorm W randersNavProfile) ξ = ‖ξ‖ + ξ W := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hreg := (isSmoothGenAlphaBetaProfile_randersNavProfile (sq_nonneg ‖W‖)
    hW).toIsRegularGenAlphaBetaProfile
  have hr_mem : ξ W / ‖ξ‖ ∈ Set.Icc (-Real.sqrt (‖W‖ ^ 2)) (Real.sqrt (‖W‖ ^ 2)) := by
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos hξ_pos, div_le_iff₀ hξ_pos, Real.sqrt_sq (norm_nonneg W), mul_comm]
    exact ξ.le_opNorm W
  rw [fiberDualNorm_fiberGenAlphaBetaNorm hreg hξ,
    genAlphaBetaDualProfile_randersNavProfile (sq_nonneg ‖W‖) hW hr_mem]
  field_simp [hξ_pos.ne']

/-- **Zermelo Wind Navigation Unit-Normal Formula (`ℒ_F⁻¹((1 + ⟪nBar, W⟫)⁻¹ νBar) = nBar + W`).** -/
theorem fiberLegendreInv_randersNavProfile {W nBar : V} (hW : ‖W‖ ^ 2 < 1) (hnBar : ‖nBar‖ = 1) :
    fiberLegendreInv (fiberGenAlphaBetaNorm W randersNavProfile)
      ((1 + ⟪nBar, W⟫)⁻¹ • innerSL ℝ nBar) = nBar + W := by
  have hreg := (isSmoothGenAlphaBetaProfile_randersNavProfile (sq_nonneg ‖W‖)
    hW).toIsRegularGenAlphaBetaProfile
  have hr_mem := inner_mem_Icc_sqrt_sq hnBar W
  obtain ⟨_, hn, _⟩ := fiber_genAlphaBeta_conormal_normal_comparison hreg hnBar
  change fiberLegendreInv (fiberGenAlphaBetaNorm W randersNavProfile)
    ((genAlphaBetaDualProfile randersNavProfile (‖W‖ ^ 2) ⟪nBar, W⟫)⁻¹ • innerSL ℝ nBar) =
    genAlphaBetaDualProfile randersNavProfile (‖W‖ ^ 2) ⟪nBar, W⟫ • nBar +
      deriv (genAlphaBetaDualProfile randersNavProfile (‖W‖ ^ 2)) ⟪nBar, W⟫ •
        (W - ⟪nBar, W⟫ • nBar) at hn
  rw [genAlphaBetaDualProfile_randersNavProfile (sq_nonneg ‖W‖) hW hr_mem,
    deriv_genAlphaBetaDualProfile_randersNavProfile (sq_nonneg ‖W‖) hW hr_mem] at hn
  rw [hn, one_smul, add_smul, one_smul]; abel

/-- **Coordinate-Free Busemann--Hausdorff Invariance of Randers Navigation Norms (`dim V ≥ 1`).** -/
theorem fiberBusemannHausdorffRatio_randersNavProfile (hn : 1 ≤ Module.finrank ℝ V)
    {W : V} (hW : ‖W‖ ^ 2 < 1) :
    fiberBusemannHausdorffRatio (fiberGenAlphaBetaNorm W randersNavProfile) = 1 := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hW_e : ‖e W‖ ^ 2 < 1 := by rwa [e.norm_map]
  rw [fiberBusemannHausdorffRatio_eq_comp e, fiberGenAlphaBetaNorm_comp_symm e, ← e.norm_map W]
  exact busemannHausdorffSigma_randersNavProfile hn hW_e

end FiberGenAlphaBetaFiniteDim

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Witness 1 (Non-Randers Smooth Generalized `(α, β)` Profile on `ℝ²`).** -/
theorem smooth_genAlphaBeta_one_add_sq_witness :
    let Φ : ℝ → ℝ → ℝ := fun _ s ↦ 1 + s ^ 2
    let B : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
    let nBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let e : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    IsSmoothGenAlphaBetaProfile Φ (1 / 4) ∧
      ContDiffWithinAt ℝ ∞ (FinslerVolumeChoice.busemannHausdorff.genAlphaBetaDensity 2 Φ)
        (Set.Ici 0) 0 ∧
      ContDiffWithinAt ℝ ∞ (FinslerVolumeChoice.holmesThompson.genAlphaBetaDensity 2 Φ)
        (Set.Ici 0) 0 ∧
      IsFiberMinkowskiNorm (fiberGenAlphaBetaNorm B Φ) ∧
      (∀ Ω : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→ₗ[ℝ] ℝ,
        (FinslerVolumeChoice.busemannHausdorff.densityRatio (fiberGenAlphaBetaNorm B Φ) • Ω)
            (Fin.cons (fiberLegendreInv (fiberGenAlphaBetaNorm B Φ)
              ((genAlphaBetaDualProfile Φ (‖B‖ ^ 2) ⟪nBar, B⟫)⁻¹ • innerSL ℝ nBar)) e) =
          genAlphaBetaLambda .busemannHausdorff 2 Φ (‖B‖ ^ 2) ⟪nBar, B⟫ *
            Ω (Fin.cons nBar e)) := by
  intro Φ B nBar e
  have hΦ_quarter := isSmoothGenAlphaBetaProfile_one_add_sq (q := 1 / 4) (by norm_num) (by norm_num)
  have hΦ_zero := isSmoothGenAlphaBetaProfile_one_add_sq (q := 0) le_rfl zero_lt_one
  have hB_sq : ‖B‖ ^ 2 = 1 / 4 := by simp [B, norm_smul, PiLp.norm_single]; norm_num
  have hreg_B : IsRegularGenAlphaBetaProfile Φ (‖B‖ ^ 2) :=
    hB_sq ▸ hΦ_quarter.toIsRegularGenAlphaBetaProfile
  have hnBar_norm : ‖nBar‖ = 1 := by simp [nBar, PiLp.norm_single]
  have he_orth : ∀ i : Fin 1, ⟪nBar, e i⟫ = 0 := fun _ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp [nBar, e, EuclideanSpace.single]
  refine ⟨hΦ_quarter, hΦ_zero.contDiffWithinAt_genAlphaBetaDensity .busemannHausdorff 2,
    hΦ_zero.contDiffWithinAt_genAlphaBetaDensity .holmesThompson 2,
    isFiberMinkowskiNorm_fiberGenAlphaBetaNorm hreg_B, fun Ω ↦ ?_⟩
  exact (fiber_genAlphaBeta_normal_volume_flux_comparison .busemannHausdorff (m := 1) le_rfl
    finrank_euclideanSpace_fin hreg_B Ω hnBar_norm e he_orth).2.2.2.1

/-- **Witness 2 (Sharpness of Evenness and `Set.Ici 0` in
`contDiffWithinAt_comp_sqrt_of_even`).** -/
theorem even_sqrt_substitution_sharpness_witness :
    ¬ DifferentiableWithinAt ℝ Real.sqrt (Set.Ici 0) 0 ∧
      ContDiffWithinAt ℝ ∞ (fun q : ℝ ↦ Real.sqrt q ^ 2) (Set.Ici 0) 0 ∧
      ¬ DifferentiableAt ℝ (fun q : ℝ ↦ Real.sqrt q ^ 2) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    let sq : ℝ → ℝ := fun t ↦ t ^ 2
    have hsq : HasDerivWithinAt sq 0 (Set.Ici 0) 0 := by
      simpa [sq] using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
    have hsqrt_d : HasDerivWithinAt Real.sqrt (derivWithin Real.sqrt (Set.Ici 0) 0)
        (Set.Ici 0) (sq 0) := by simpa [sq] using hd.hasDerivWithinAt
    have hcomp := hsqrt_d.comp (0 : ℝ) hsq (fun t _ ↦ sq_nonneg t)
    have hid : HasDerivWithinAt (Real.sqrt ∘ sq) 1 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr (fun t ht ↦ Real.sqrt_sq ht) (by simp [sq])
    have heq := (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _ hcomp hid
    norm_num at heq
  · exact contDiffWithinAt_comp_sqrt_of_even (K := fun p : ℝ × ℝ ↦ p.2 ^ 2) le_rfl one_pos
      (contDiffOn_snd.pow 2) (fun _ _ _ ↦ by simp)
  · intro hd
    set f : ℝ → ℝ := fun q ↦ Real.sqrt q ^ 2
    have hright : HasDerivWithinAt f 1 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr (fun q hq ↦ Real.sq_sqrt hq) (by simp [f])
    have hleft : HasDerivWithinAt f 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun q hq ↦ by simp [f, Real.sqrt_eq_zero_of_nonpos hq]) (by simp [f])
    have h1 := (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hright
    have h0 := (uniqueDiffOn_Iic 0 0 le_rfl).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hleft
    linarith

end Witnesses

end FinslerGeometry
