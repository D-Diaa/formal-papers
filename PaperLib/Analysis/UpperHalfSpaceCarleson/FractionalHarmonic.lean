module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicScaling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Balakrishnan Vertical Fractional Calculus on the Upper Half-Space

This module develops the vertical Balakrishnan fractional operators `(-Δ)^{-α/2}` and `(-Δ)^{α/2}`
for `α ∈ (-1, 1)` on harmonic functions on `E × (0, ∞)`, proving preservation of harmonicity,
exact Fréchet differentiation under the integral sign, exact isotropic dilation scaling, exact
left and right inversion modulo additive constants, and the two-sided auxiliary Carleson seminorm
equivalence `‖u‖_{ℋ^{α, 2}} ∼ ‖u‖_{α, 2, ⋆}` (`\label{lem:uhc-balakrishnan}`).

## Main declarations

* `MeasureTheory.balakrishnanNeg`, `MeasureTheory.balakrishnanPos`,
  `MeasureTheory.balakrishnanOp`, `MeasureTheory.balakrishnanCarlesonSeminorm`.
* `MeasureTheory.hasFDerivAt_balakrishnanNeg`, `MeasureTheory.hasFDerivAt_balakrishnanPos`,
  `MeasureTheory.isHarmonicOnUpperHalfSpace_balakrishnanNeg`,
  `MeasureTheory.isHarmonicOnUpperHalfSpace_balakrishnanPos`,
  `MeasureTheory.isHarmonicOnUpperHalfSpace_balakrishnanOp`.
* `MeasureTheory.fderiv_balakrishnanOp_isotropicDilation`,
  `MeasureTheory.totalGradNormSq_balakrishnanOp_isotropicDilation`.
* `MeasureTheory.fderiv_balakrishnanOp_neg_balakrishnanOp`,
  `MeasureTheory.fderiv_balakrishnanOp_balakrishnanOp_neg`,
  `MeasureTheory.exists_eq_add_const_balakrishnanOp_neg_balakrishnanOp`,
  `MeasureTheory.exists_eq_add_const_balakrishnanOp_balakrishnanOp_neg`.
* `MeasureTheory.balakrishnanCarlesonSeminorm_le_scaledHarmonicCarlesonSeminorm`,
  `MeasureTheory.scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le`,
  `MeasureTheory.scaledHarmonicCarlesonSeminorm_le_balakrishnanCarlesonSeminorm`.
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma ennrpow_sq_half_fh (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_half_eq_sqrt_fh {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← Real.sqrt_eq_rpow]

private lemma withLp_ext_fh {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

/-! ### 1. Beta/power integrals and harmonic second-derivative interior bounds -/

/-- Scaled Beta integral on `(0, ∞)`:
`∫_{s > 0} (t + s)^{-(a + b)} s^{a - 1} ds = t^{-b} Γ(a) Γ(b) / Γ(a + b)` for `a, b, t > 0`. -/
theorem integral_rpow_mul_add_rpow_Ioi {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), (t + s) ^ (-(a + b)) * s ^ (a - 1) =
      t ^ (-b) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hcomp := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ t ^ (-b - 1) * (u ^ (a - 1) * (1 + u) ^ (-(a + b)))) 0 (inv_pos.mpr ht)
  rw [mul_zero, inv_inv, smul_eq_mul, integral_const_mul, integral_const_mul,
    TauCeti.integral_rpow_mul_one_add_rpow ha hb, ProbabilityTheory.beta] at hcomp
  have hcongr : ∫ s in Ioi (0 : ℝ), (t + s) ^ (-(a + b)) * s ^ (a - 1) =
      ∫ s in Ioi (0 : ℝ), t ^ (-b - 1) *
        ((t⁻¹ * s) ^ (a - 1) * (1 + t⁻¹ * s) ^ (-(a + b))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have h1 : 1 + t⁻¹ * s = t⁻¹ * (t + s) := by field_simp
    rw [h1, Real.mul_rpow (inv_pos.mpr ht).le hs0.le,
      Real.mul_rpow (inv_pos.mpr ht).le (by positivity),
      Real.inv_rpow ht.le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le,
      neg_neg]
    have htpow : t ^ (-b - 1) * t ^ (-(a - 1)) * t ^ (a + b) = 1 := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      have : -b - 1 + -(a - 1) + (a + b) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc (t + s) ^ (-(a + b)) * s ^ (a - 1)
      _ = (t ^ (-b - 1) * t ^ (-(a - 1)) * t ^ (a + b)) * ((t + s) ^ (-(a + b)) * s ^ (a - 1)) := by
          rw [htpow, one_mul]
      _ = _ := by ring
  rw [hcongr, integral_const_mul] at *
  rw [hcomp, ← mul_assoc]
  congr 1
  calc t * t ^ (-b - 1) = t ^ (1 : ℝ) * t ^ (-b - 1) := by rw [Real.rpow_one]
    _ = t ^ (-b) := by rw [← Real.rpow_add ht]; congr 1; ring

/-- Integrability of `(t + s)^{-(a + b)} s^{a - 1}` on `(0, ∞)` for `a, b, t > 0`. -/
theorem integrableOn_rpow_mul_add_rpow_Ioi {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t + s) ^ (-(a + b)) * s ^ (a - 1)) (Ioi 0) volume := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rpow_mul_add_rpow_Ioi ha hb ht]
  have hbeta : 0 < Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
      (Real.Gamma_pos_of_pos (by linarith))
  positivity

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma deriv_time_eq_fderiv_apply {u : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hu : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t))) :
    deriv (fun s ↦ u x s) t =
      fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t)) (WithLp.toLp 2 ((0 : E), (1 : ℝ))) := by
  let inrLp : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E ℝ)
  have hslice : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (x, s)) (WithLp.toLp 2 ((0 : E), 1)) t := by
    have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (x, (0 : ℝ))) t).fun_add
      (inrLp.hasFDerivAt (x := t))).hasDerivAt
    rw [show (fun s : ℝ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + inrLp s) = fun s ↦ WithLp.toLp 2 (x, s)
      from funext fun s ↦ withLp_ext_fh (by simp [inrLp]) (by simp [inrLp])] at h1
    simpa [inrLp] using h1
  exact (hu.hasFDerivAt.comp_hasDerivAt t hslice).deriv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_deriv_time_le_norm_fderiv {u : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hu : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t))) :
    |deriv (fun s ↦ u x s) t| ≤ ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t))‖ := by
  rw [deriv_time_eq_fderiv_apply hu, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  have h1 : ‖WithLp.toLp 2 ((0 : E), (1 : ℝ))‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L2]; simp
  rw [h1, mul_one]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The vertical partial derivative `∂_t u` of a harmonic function on `E × (0, ∞)` is harmonic. -/
theorem isHarmonicOnUpperHalfSpace_timeDeriv {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) :
    IsHarmonicOnUpperHalfSpace (fun x t ↦ deriv (fun s ↦ u x s) t) := by
  have hharm := hu.fderiv_apply (WithLp.toLp 2 ((0 : E), (1 : ℝ)))
  intro z hz
  have heq : toUpperHalfSpace (fun x t ↦ deriv (fun s ↦ u x s) t) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ (toUpperHalfSpace u) w (WithLp.toLp 2 ((0 : E), (1 : ℝ))) := by
    filter_upwards [(isOpen_upperHalfSpaceSet E).mem_nhds hz] with w hw
    have hw_eq : WithLp.toLp 2 (w.fst, w.snd) = w := withLp_ext_fh rfl rfl
    have hdiff : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (w.fst, w.snd)) :=
      hw_eq.symm ▸ (hu w hw).1.differentiableAt (by simp)
    simpa [toUpperHalfSpace_apply, hw_eq] using deriv_time_eq_fderiv_apply hdiff
  refine ⟨(hharm z hz).1.congr_of_eventuallyEq heq, ?_⟩
  filter_upwards [(hharm z hz).2, heq.eventuallyEq_nhds] with w hw heqw
  have hlap : Δ (toUpperHalfSpace (fun x t ↦ deriv (fun s ↦ u x s) t)) w =
      Δ (fun y ↦ fderiv ℝ (toUpperHalfSpace u) y (WithLp.toLp 2 ((0 : E), (1 : ℝ)))) w := by
    have heqw' : toUpperHalfSpace (fun x t ↦ deriv (fun s ↦ u x s) t) =ᶠ[𝓝 w]
        fun y ↦ fderiv ℝ (toUpperHalfSpace u) y (WithLp.toLp 2 ((0 : E), (1 : ℝ))) := heqw
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(heqw'.iteratedFDeriv ℝ 2).self_of_nhds]
  exact hlap.trans hw

omit [MeasurableSpace E] [BorelSpace E] in
/-- Interior second-derivative decay bound: if `u` is harmonic on `E × (0, ∞)` and
`‖fderiv ℝ (toUpperHalfSpace u) (toLp 2 (y, s))‖ ≤ A * s ^ (γ - 1)`, then `∂_t u` obeys
`‖fderiv ℝ (toUpperHalfSpace (∂_t u)) (toLp 2 (x, t))‖ ≤ C(E, γ) * A * t ^ (γ - 2)`. -/
theorem norm_fderiv_timeDeriv_le_of_grad_bound {u : E → ℝ → ℝ} {γ A : ℝ} (hA : 0 ≤ A)
    (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {s : ℝ}, 0 < s →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, s))‖ ≤ A * s ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (toUpperHalfSpace (fun y s ↦ deriv (fun τ ↦ u y τ) s)) (WithLp.toLp 2 (x, t))‖ ≤
      (2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
        max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1))) * A * t ^ (γ - 2) := by
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t)
  set w : WithLp 2 (E × ℝ) → ℝ := toUpperHalfSpace (fun y s ↦ deriv (fun τ ↦ u y τ) s)
  have hsub : ball z₀ (2 * (t / 4)) ⊆ upperHalfSpaceSet E := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hsnd : |z.snd - t| < t / 2 := by
      have h1 : |z.snd - t| < 2 * (t / 4) := by
        simpa [z₀, Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans_lt hz
      linarith
    exact show 0 < z.snd by linarith [(abs_lt.mp hsnd).1]
  have hw_harm : HarmonicOnNhd w (ball z₀ (2 * (t / 4))) :=
    (isHarmonicOnUpperHalfSpace_timeDeriv hu).mono hsub
  set M : ℝ := A * max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1)) * t ^ (γ - 1)
  have hM : ∀ z ∈ ball z₀ (2 * (t / 4)), ‖w z‖ ≤ M := fun z hz ↦ by
    have hz_pos : 0 < z.snd := hsub hz
    rw [mem_ball, dist_eq_norm] at hz
    have hsnd : |z.snd - t| < t / 2 := by
      have h1 : |z.snd - t| < 2 * (t / 4) := by
        simpa [z₀, Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans_lt hz
      linarith
    have hlow : t / 2 < z.snd := by linarith [(abs_lt.mp hsnd).1]
    have hhi : z.snd < 3 * t / 2 := by linarith [(abs_lt.mp hsnd).2]
    have hdiff : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (z.fst, z.snd)) := by
      have hz_eq : WithLp.toLp 2 (z.fst, z.snd) = z := withLp_ext_fh rfl rfl
      exact hz_eq.symm ▸ (hu z hz_pos).1.differentiableAt (by simp)
    have h1 : ‖w z‖ ≤ A * z.snd ^ (γ - 1) := by
      simpa [w, Real.norm_eq_abs] using
        (abs_deriv_time_le_norm_fderiv hdiff).trans (hgrad z.fst hz_pos)
    refine h1.trans ?_
    have hrpow :
        z.snd ^ (γ - 1) ≤ max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1)) * t ^ (γ - 1) := by
      by_cases hγ : γ - 1 ≤ 0
      · calc z.snd ^ (γ - 1)
          _ ≤ (t / 2) ^ (γ - 1) := Real.rpow_le_rpow_of_nonpos (half_pos ht) hlow.le hγ
          _ = (2 : ℝ) ^ (1 - γ) * t ^ (γ - 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow ht.le (by positivity), Real.inv_rpow zero_le_two,
                ← Real.rpow_neg zero_le_two, mul_comm]; congr 2; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _)
      · calc z.snd ^ (γ - 1)
          _ ≤ (3 / 2 * t) ^ (γ - 1) :=
              Real.rpow_le_rpow hz_pos.le (by linarith) (by linarith)
          _ = (3 / 2 : ℝ) ^ (γ - 1) * t ^ (γ - 1) := Real.mul_rpow (by positivity) ht.le
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)
    have := mul_le_mul_of_nonneg_left hrpow hA
    linarith [show A * (max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1)) * t ^ (γ - 1)) = M by
      dsimp [M]; ring]
  have hbd := hw_harm.norm_fderiv_le_of_norm_le hM (by positivity : 0 < t / 4)
  have hfin : finrank ℝ (WithLp 2 (E × ℝ)) = finrank ℝ E + 1 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self]
  rw [hfin] at hbd
  refine hbd.trans_eq ?_
  have htpow : t ^ (γ - 1) / t = t ^ (γ - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht]; congr 1; ring
  dsimp only [M]
  calc (2 : ℝ) ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) / (t / 4) *
        (A * max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1)) * t ^ (γ - 1))
    _ = (2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
          max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1))) * A * (t ^ (γ - 1) / t) := by
        field_simp
    _ = _ := by rw [htpow]

/-- Local `L²` mean-value bound for `|∇_{x, t} (∂_t u)(x, τ)|²` over a cylinder of radius
`ρ ≤ τ / 2`. -/
theorem norm_fderiv_timeDeriv_sq_le_setLIntegral_box {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) (x : E) {τ ρ : ℝ} (hρ : 0 < ρ) (hρτ : ρ ≤ τ / 2) :
    ENNReal.ofReal
      (‖fderiv ℝ (toUpperHalfSpace (fun y s ↦ deriv (fun σ ↦ u y σ) s))
        (WithLp.toLp 2 (x, τ))‖ ^ 2) ≤
      ENNReal.ofReal ((2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4) ^ 2 *
        (2 : ℝ) ^ (finrank ℝ E + 1) / volume.real (ball (0 : WithLp 2 (E × ℝ)) 1) *
        ρ ^ (-((finrank ℝ E : ℝ) + 3))) *
        ∫⁻ y in ball x ρ, ∫⁻ σ in Ioo (τ - ρ) (τ + ρ), ENNReal.ofReal (totalGradNormSq u y σ) := by
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, τ)
  set w : WithLp 2 (E × ℝ) → ℝ := toUpperHalfSpace (fun y s ↦ deriv (fun σ ↦ u y σ) s)
  have hτ : 0 < τ := by linarith
  have hfin : finrank ℝ (WithLp 2 (E × ℝ)) = finrank ℝ E + 1 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self]
  have hsub_uhs : closedBall z₀ ρ ⊆ upperHalfSpaceSet E := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsnd : |z.snd - τ| ≤ ρ := by
      simpa [z₀, Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans hz
    exact show 0 < z.snd by linarith [(abs_le.mp hsnd).1]
  have hw_harm : HarmonicOnNhd w (closedBall z₀ ρ) :=
    (isHarmonicOnUpperHalfSpace_timeDeriv hu).mono hsub_uhs
  have hw_int : IntegrableOn (fun z : WithLp 2 (E × ℝ) ↦ ‖w z‖ ^ 2) (ball z₀ ρ) volume :=
    ((hw_harm.continuousOn.norm.pow 2).integrableOn_compact
      (isCompact_closedBall z₀ ρ)).mono_set ball_subset_closedBall
  set I_ball : ℝ := ∫ z in ball z₀ ρ, ‖w z‖ ^ 2
  have hI_nonneg : 0 ≤ I_ball := setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  set V_half : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) (ρ / 2))
  have hV_pos : 0 < V_half :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (half_pos hρ)).ne' measure_ball_lt_top.ne
  set M : ℝ := Real.sqrt (I_ball / V_half)
  have hM : ∀ z ∈ ball z₀ (2 * (ρ / 4)), ‖w z‖ ≤ M := fun z hz ↦ by
    have hcb : closedBall z (ρ / 2) ⊆ ball z₀ ρ := by
      intro y hy
      rw [mem_ball] at hz ⊢
      linarith [mem_closedBall.mp hy, dist_triangle y z z₀]
    have hpt := (hw_harm.mono (hcb.trans ball_subset_closedBall))
      |>.measureReal_ball_mul_norm_sq_le_setIntegral (μ := volume) (y := z) (s := ρ / 2)
    have hvol : volume.real (ball z (ρ / 2)) = V_half := by
      simp [V_half, measureReal_def, Measure.addHaar_ball_center]
    rw [hvol] at hpt
    have hmono : ∫ y in ball z (ρ / 2), ‖w y‖ ^ 2 ≤ I_ball :=
      setIntegral_mono_set hw_int (.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (ball_subset_closedBall.trans hcb))
    have hsq : ‖w z‖ ^ 2 ≤ I_ball / V_half := (le_div_iff₀ hV_pos).mpr (by linarith)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hbd := (hw_harm.mono ((ball_subset_ball (by linarith : 2 * (ρ / 4) ≤ ρ)).trans
    ball_subset_closedBall)).norm_fderiv_le_of_norm_le hM (by positivity : 0 < ρ / 4)
  rw [hfin] at hbd
  have hsq_real : ‖fderiv ℝ w z₀‖ ^ 2 ≤
      ((2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4) ^ 2 *
        (2 : ℝ) ^ (finrank ℝ E + 1) / volume.real (ball (0 : WithLp 2 (E × ℝ)) 1) *
        ρ ^ (-((finrank ℝ E : ℝ) + 3))) * I_ball := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hI_nonneg hV_pos.le)] at h1
    have hV_eq : V_half = (ρ / 2) ^ (finrank ℝ E + 1) *
        volume.real (ball (0 : WithLp 2 (E × ℝ)) 1) := by
      dsimp only [V_half]
      rw [measureReal_def, measureReal_def,
        Measure.addHaar_ball_of_pos volume (0 : WithLp 2 (E × ℝ)) (half_pos hρ), hfin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    refine h1.trans_eq ?_
    rw [hV_eq]
    have hρpow : (ρ ^ 2)⁻¹ * ((ρ / 2) ^ (finrank ℝ E + 1))⁻¹ =
        (2 : ℝ) ^ (finrank ℝ E + 1) * ρ ^ (-((finrank ℝ E : ℝ) + 3)) := by
      rw [div_pow, inv_div, div_eq_mul_inv, ← Real.rpow_natCast ρ 2,
        ← Real.rpow_natCast ρ (finrank ℝ E + 1), ← Real.rpow_neg hρ.le, ← Real.rpow_neg hρ.le]
      calc ρ ^ (-((2 : ℕ) : ℝ)) * (2 ^ (finrank ℝ E + 1) * ρ ^ (-((finrank ℝ E + 1 : ℕ) : ℝ)))
        _ = (2 : ℝ) ^ (finrank ℝ E + 1) *
              (ρ ^ (-((2 : ℕ) : ℝ)) * ρ ^ (-((finrank ℝ E + 1 : ℕ) : ℝ))) := by ring
        _ = (2 : ℝ) ^ (finrank ℝ E + 1) * ρ ^ (-((finrank ℝ E : ℝ) + 3)) := by
            rw [← Real.rpow_add hρ]; congr 2; push_cast; ring
    have hV1_ne : volume.real (ball (0 : WithLp 2 (E × ℝ)) 1) ≠ 0 :=
      (ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne).ne'
    have hρ2_ne : (ρ / 2) ^ (finrank ℝ E + 1) ≠ 0 := by positivity
    calc (2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) / (ρ / 4)) ^ 2 *
          (I_ball / ((ρ / 2) ^ (finrank ℝ E + 1) *
            volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)))
      _ = (2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4) ^ 2 /
            volume.real (ball (0 : WithLp 2 (E × ℝ)) 1) *
            ((ρ ^ 2)⁻¹ * ((ρ / 2) ^ (finrank ℝ E + 1))⁻¹) * I_ball := by
          field_simp
      _ = _ := by rw [hρpow]; ring
  refine (ENNReal.ofReal_le_ofReal hsq_real).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right ?_ _
  rw [ofReal_integral_eq_lintegral_ofReal hw_int (.of_forall fun _ ↦ sq_nonneg _)]
  have hball_sub : ball z₀ ρ ⊆
      (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹' (ball x ρ ×ˢ Ioo (τ - ρ) (τ + ρ)) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hfst : ‖z.fst - x‖ < ρ := by
      simpa [z₀] using (WithLp.norm_fst_le (p := 2) (x := z - z₀)).trans_lt hz
    have hsnd : |z.snd - τ| < ρ := by
      simpa [z₀, Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans_lt hz
    refine ⟨by simpa [mem_ball, dist_eq_norm] using hfst, ?_, ?_⟩
    · change τ - ρ < z.snd; linarith [(abs_lt.mp hsnd).1]
    · change z.snd < τ + ρ; linarith [(abs_lt.mp hsnd).2]
  have hpt_le : ∀ z ∈ ball z₀ ρ, ENNReal.ofReal (‖w z‖ ^ 2) ≤
      ENNReal.ofReal (totalGradNormSq u z.fst z.snd) := fun z hz ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hz_eq : WithLp.toLp 2 (z.fst, z.snd) = z := withLp_ext_fh rfl rfl
    have hdiff : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (z.fst, z.snd)) :=
      hz_eq.symm ▸ (hu z (hsub_uhs (ball_subset_closedBall hz))).1.differentiableAt (by simp)
    rw [totalGradNormSq_def]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [w, Real.norm_eq_abs] using abs_deriv_time_le_norm_fderiv hdiff) 2
  have hcont_tot : ContinuousOn (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq u p.1 p.2))
      (ball x ρ ×ˢ Ioo (τ - ρ) (τ + ρ)) := by
    have hgrad_c : ContinuousOn (fun z : WithLp 2 (E × ℝ) ↦
        ENNReal.ofReal (‖gradient (toUpperHalfSpace u) z‖ ^ 2)) (upperHalfSpaceSet E) :=
      ENNReal.continuous_ofReal.comp_continuousOn ((hu.gradient.continuousOn.norm).pow 2)
    have heq : (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq u p.1 p.2)) =
        (fun z : WithLp 2 (E × ℝ) ↦ ENNReal.ofReal (‖gradient (toUpperHalfSpace u) z‖ ^ 2)) ∘
          (WithLp.equiv 2 (E × ℝ)).symm := by
      ext ⟨y, σ⟩; exact congrArg ENNReal.ofReal (totalGradNormSq_eq_norm_gradient_sq u y σ)
    rw [heq]
    refine hgrad_c.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
      fun p hp ↦ show 0 < p.2 by linarith [hp.2.1]
  have hmp : MeasurePreserving (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)
      (volume : Measure (WithLp 2 (E × ℝ))) ((volume : Measure E).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using WithLp.volume_preserving_ofLp E ℝ
  calc ∫⁻ z in ball z₀ ρ, ENNReal.ofReal (‖w z‖ ^ 2)
    _ ≤ ∫⁻ z in ball z₀ ρ, ENNReal.ofReal (totalGradNormSq u z.fst z.snd) :=
        setLIntegral_mono' measurableSet_ball hpt_le
    _ ≤ ∫⁻ z in (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹' (ball x ρ ×ˢ Ioo (τ - ρ) (τ + ρ)),
          ENNReal.ofReal (totalGradNormSq u z.fst z.snd) := lintegral_mono_set hball_sub
    _ = ∫⁻ p in ball x ρ ×ˢ Ioo (τ - ρ) (τ + ρ),
          ENNReal.ofReal (totalGradNormSq u p.1 p.2) ∂((volume : Measure E).prod volume) := by
        rw [← hmp.setLIntegral_comp_preimage_emb
          (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toHomeomorph.measurableEmbedding
          (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq u p.1 p.2))
          (ball x ρ ×ˢ Ioo (τ - ρ) (τ + ρ))]; rfl
    _ = ∫⁻ y in ball x ρ, ∫⁻ σ in Ioo (τ - ρ) (τ + ρ), ENNReal.ofReal (totalGradNormSq u y σ) := by
        rw [← Measure.prod_restrict, lintegral_prod _ (by
          rw [Measure.prod_restrict]
          exact hcont_tot.aemeasurable (measurableSet_ball.prod measurableSet_Ioo))]

end Helpers

/-! ### 2. Vertical Balakrishnan fractional operators (`lem:uhc-balakrishnan`(i)) -/

section BalakrishnanDefs

variable {E : Type*} [Zero E]

/-- **Vertical Balakrishnan Riesz integral** `(-Δ)^{-β/2} u` for `β ∈ (0, 1)`, normalized modulo
constants by subtracting `u(0, 1 + s)` for absolute convergence on `HB(E × (0, ∞))`:
`balakrishnanNeg β u x t = (Γ β)⁻¹ ∫_{s > 0} (u x (t + s) - u 0 (1 + s)) s^{β - 1} ds`. -/
def balakrishnanNeg (β : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  (Real.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ), (u x (t + s) - u 0 (1 + s)) * s ^ (β - 1)

theorem balakrishnanNeg_def (β : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    balakrishnanNeg β u x t =
      (Real.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ), (u x (t + s) - u 0 (1 + s)) * s ^ (β - 1) := rfl

@[simp] theorem balakrishnanNeg_zero_fun (β : ℝ) (x : E) (t : ℝ) :
    balakrishnanNeg β (0 : E → ℝ → ℝ) x t = 0 := by simp [balakrishnanNeg_def]

@[simp] theorem balakrishnanNeg_const (β c : ℝ) (x : E) (t : ℝ) :
    balakrishnanNeg β (fun (_ : E) (_ : ℝ) ↦ c) x t = 0 := by simp [balakrishnanNeg_def]

/-- **Vertical Balakrishnan fractional derivative** `(-Δ)^{β/2} u` for `β ∈ (0, 1)`, normalized
modulo constants by subtracting `-∂_t u(0, 1 + s)` so it converges on both `HB` and `H^{β, 2}`:
`balakrishnanPos β u x t = (Γ (1 - β))⁻¹ ∫_{s > 0} (-∂_t u(x, t+s) + ∂_t u(0, 1+s)) s^{-β} ds`. -/
def balakrishnanPos (β : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  (Real.Gamma (1 - β))⁻¹ *
    ∫ s in Ioi (0 : ℝ),
      (-(deriv (fun τ ↦ u x τ) (t + s)) - (-(deriv (fun τ ↦ u 0 τ) (1 + s)))) * s ^ (-β)

theorem balakrishnanPos_def (β : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    balakrishnanPos β u x t =
      (Real.Gamma (1 - β))⁻¹ *
        ∫ s in Ioi (0 : ℝ),
          (-(deriv (fun τ ↦ u x τ) (t + s)) - (-(deriv (fun τ ↦ u 0 τ) (1 + s)))) *
            s ^ (-β) := rfl

@[simp] theorem balakrishnanPos_zero_fun (β : ℝ) (x : E) (t : ℝ) :
    balakrishnanPos β (0 : E → ℝ → ℝ) x t = 0 := by simp [balakrishnanPos_def]

@[simp] theorem balakrishnanPos_const (β c : ℝ) (x : E) (t : ℝ) :
    balakrishnanPos β (fun (_ : E) (_ : ℝ) ↦ c) x t = 0 := by simp [balakrishnanPos_def]

/-- **Unified vertical Balakrishnan fractional operator** `(-Δ)^{-α/2} u` for `α ∈ (-1, 1)`:
equals `balakrishnanNeg α u` for `α > 0`, `u` for `α = 0`, and `balakrishnanPos (-α) u` for
`α < 0`. The opposite-order operator `(-Δ)^{α/2} u` is `balakrishnanOp (-α) u`. -/
def balakrishnanOp (α : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  if 0 < α then balakrishnanNeg α u x t
  else if α < 0 then balakrishnanPos (-α) u x t
  else u x t

theorem balakrishnanOp_def (α : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    balakrishnanOp α u x t =
      if 0 < α then balakrishnanNeg α u x t
      else if α < 0 then balakrishnanPos (-α) u x t
      else u x t := rfl

theorem balakrishnanOp_pos {α : ℝ} (hα : 0 < α) (u : E → ℝ → ℝ) :
    balakrishnanOp α u = balakrishnanNeg α u := by
  ext x t; simp [balakrishnanOp_def, hα]

@[simp] theorem balakrishnanOp_zero (u : E → ℝ → ℝ) : balakrishnanOp 0 u = u := by
  ext x t; simp [balakrishnanOp_def]

theorem balakrishnanOp_neg {α : ℝ} (hα : α < 0) (u : E → ℝ → ℝ) :
    balakrishnanOp α u = balakrishnanPos (-α) u := by
  ext x t; simp [balakrishnanOp_def, hα, not_lt.mpr hα.le]

@[simp] theorem balakrishnanOp_zero_fun (α : ℝ) (x : E) (t : ℝ) :
    balakrishnanOp α (0 : E → ℝ → ℝ) x t = 0 := by
  rw [balakrishnanOp_def]; split_ifs <;> simp

end BalakrishnanDefs

section BalakrishnanRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_sub_shifted_le_of_grad_bound {u : E → ℝ → ℝ} {γ A : ℝ} (hA : 0 ≤ A)
    (hu : DifferentiableOn ℝ (toUpperHalfSpace u) (upperHalfSpaceSet E))
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    {R t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (ht₁ : 1 ≤ t₁)
    {z : WithLp 2 (E × ℝ)} (hzx : ‖z.fst‖ ≤ R) (hzt1 : t₀ ≤ z.snd) (hzt2 : z.snd ≤ t₁)
    {s : ℝ} (hs : 0 < s) :
    |u z.fst (z.snd + s) - u 0 (1 + s)| ≤
      A * (R + (t₁ - t₀)) *
        max ((t₀ + s) ^ (γ - 1)) ((t₁ + s) ^ (γ - 1)) := by
  set z₁ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (z.fst, z.snd + s)
  set z₂ : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), 1 + s)
  have hseg_sub : segment ℝ z₂ z₁ ⊆ upperHalfSpaceSet E := by
    intro w hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    change 0 < ((1 - θ) • z₂ + θ • z₁).snd
    have : ((1 - θ) • z₂ + θ • z₁).snd = (1 - θ) * (1 + s) + θ * (z.snd + s) := by
      simp [z₁, z₂]
    rw [this]; nlinarith
  set M : ℝ := A * max ((t₀ + s) ^ (γ - 1)) ((t₁ + s) ^ (γ - 1))
  have hbd : ∀ w ∈ segment ℝ z₂ z₁, ‖fderiv ℝ (toUpperHalfSpace u) w‖ ≤ M := fun w hw ↦ by
    have hw_pos : 0 < w.snd := hseg_sub hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hwsnd : ((1 - θ) • z₂ + θ • z₁).snd = (1 - θ) * (1 + s) + θ * (z.snd + s) := by
      simp [z₁, z₂]
    have hlow : t₀ + s ≤ ((1 - θ) • z₂ + θ • z₁).snd := by rw [hwsnd]; nlinarith
    have hhi : ((1 - θ) • z₂ + θ • z₁).snd ≤ t₁ + s := by rw [hwsnd]; nlinarith
    refine (hgrad _ hw_pos).trans (mul_le_mul_of_nonneg_left ?_ hA)
    by_cases hγ : γ - 1 ≤ 0
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith) hlow hγ).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hw_pos.le hhi (by linarith)).trans (le_max_right _ _)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hu w (hseg_sub hw)).differentiableAt
      ((isOpen_upperHalfSpaceSet E).mem_nhds (hseg_sub hw)))
    hbd (convex_segment z₂ z₁) (right_mem_segment ℝ z₂ z₁) (left_mem_segment ℝ z₂ z₁)
  have hnorm_diff : ‖z₁ - z₂‖ ≤ R + (t₁ - t₀) := by
    have h1 : ‖z₁ - z₂‖ ≤ ‖(z₁ - z₂).fst‖ + ‖(z₁ - z₂).snd‖ := by
      rw [WithLp.prod_norm_eq_of_L2]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [norm_nonneg ((z₁ - z₂).fst), norm_nonneg ((z₁ - z₂).snd)]⟩
    have hfst : ‖(z₁ - z₂).fst‖ = ‖z.fst‖ := by simp [z₁, z₂]
    have hsnd : ‖(z₁ - z₂).snd‖ = |z.snd - 1| := by
      have hsub : (z₁ - z₂).snd = z.snd - 1 := by simp [z₁, z₂]
      rw [hsub, Real.norm_eq_abs]
    rw [hfst, hsnd] at h1
    have habs : |z.snd - 1| ≤ t₁ - t₀ := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hM0 : 0 ≤ M := mul_nonneg hA (le_trans (Real.rpow_nonneg (by linarith) _) (le_max_left _ _))
  calc |u z.fst (z.snd + s) - u 0 (1 + s)|
    _ = ‖toUpperHalfSpace u z₂ - toUpperHalfSpace u z₁‖ := by
        rw [norm_sub_rev]; simp [z₁, z₂, Real.norm_eq_abs]
    _ ≤ M * ‖z₂ - z₁‖ := hmvt
    _ = M * ‖z₁ - z₂‖ := by rw [norm_sub_rev]
    _ ≤ M * (R + (t₁ - t₀)) := mul_le_mul_of_nonneg_left hnorm_diff hM0
    _ = _ := by dsimp [M]; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Differentiation under the integral sign for `balakrishnanNeg`**: for `β > 0`, harmonic `u`
with gradient decay `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` where `γ < 1 - β`, `balakrishnanNeg β u` is
differentiable on `E × (0, ∞)` with
`fderiv (balakrishnanNeg β u)(x, t) = (Γ β)⁻¹ ∫_{s > 0} (fderiv u)(x, t + s) s^{β - 1} ds`. -/
theorem hasFDerivAt_balakrishnanNeg {β γ A : ℝ} (hβ0 : 0 < β) (hγ : γ < 1 - β) (hA : 0 ≤ A)
    {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (toUpperHalfSpace (balakrishnanNeg β u))
      ((Real.Gamma β)⁻¹ • ∫ s in Ioi (0 : ℝ),
        s ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t + s)))
      (WithLp.toLp 2 (x, t)) := by
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t)
  set ε : ℝ := t / 2
  have hε : 0 < ε := half_pos ht
  set t₀ : ℝ := min 1 (t / 2)
  set t₁ : ℝ := max 1 (3 * t / 2)
  have ht₀ : 0 < t₀ := lt_min one_pos hε
  have ht₀1 : t₀ ≤ 1 := min_le_left _ _
  have ht₁ : 1 ≤ t₁ := le_max_left _ _
  set R : ℝ := ‖x‖ + ε
  set F : WithLp 2 (E × ℝ) → ℝ → ℝ := fun z s ↦ (u z.fst (z.snd + s) - u 0 (1 + s)) * s ^ (β - 1)
  set F' : WithLp 2 (E × ℝ) → ℝ → WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
    fun z s ↦ s ^ (β - 1) • fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (z.fst, z.snd + s))
  have hb_pos : 0 < 1 - γ - β := by linarith
  set bound : ℝ → ℝ := fun s ↦
    A * max ((t₀ + s) ^ (γ - 1)) ((t₁ + s) ^ (γ - 1)) * s ^ (β - 1)
  have hbound_int : IntegrableOn bound (Ioi 0) volume := by
    have h1 : IntegrableOn (fun s : ℝ ↦ (t₀ + s) ^ (γ - 1) * s ^ (β - 1)) (Ioi 0) volume := by
      simpa [show -(β + (1 - γ - β)) = γ - 1 by ring] using
        integrableOn_rpow_mul_add_rpow_Ioi (a := β) (b := 1 - γ - β) (t := t₀) hβ0 hb_pos ht₀
    have h2 : IntegrableOn (fun s : ℝ ↦ (t₁ + s) ^ (γ - 1) * s ^ (β - 1)) (Ioi 0) volume := by
      simpa [show -(β + (1 - γ - β)) = γ - 1 by ring] using
        integrableOn_rpow_mul_add_rpow_Ioi (a := β) (b := 1 - γ - β) (t := t₁) hβ0 hb_pos
          (by linarith)
    have hcont_b : ContinuousOn bound (Ioi 0) :=
      (continuousOn_const.mul
        ((continuousOn_const.add continuousOn_id).rpow_const (fun s hs ↦
          Or.inl (show (0 : ℝ) < t₀ + s by linarith [mem_Ioi.mp hs]).ne')
        |>.sup ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
          Or.inl (show (0 : ℝ) < t₁ + s by linarith [mem_Ioi.mp hs]).ne'))).mul
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne')
    refine ((h1.add h2).const_mul A).mono' (hcont_b.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hs0 : 0 < s := hs
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hA (le_trans
      (Real.rpow_nonneg (by linarith) _) (le_max_left _ _))) (Real.rpow_nonneg hs0.le (β - 1)))]
    have hmax : max ((t₀ + s) ^ (γ - 1)) ((t₁ + s) ^ (γ - 1)) ≤
        (t₀ + s) ^ (γ - 1) + (t₁ + s) ^ (γ - 1) :=
      max_le (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
        (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _))
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hA)
      (Real.rpow_nonneg hs0.le (β - 1))
    simpa [bound, mul_add, add_mul, mul_assoc] using hmul
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := by
    filter_upwards [ball_mem_nhds z₀ hε] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hzsnd : t / 2 < z.snd := by
      have h1 : |z.snd - t| < t / 2 := by
        simpa [z₀, ε, Real.norm_eq_abs] using
          (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans_lt hz
      linarith [(abs_lt.mp h1).1]
    have hcont : ContinuousOn (F z) (Ioi 0) := by
      have hu_c : ContinuousOn (toUpperHalfSpace u) (upperHalfSpaceSet E) := hu.continuousOn
      have h1 : ContinuousOn (fun s : ℝ ↦ u z.fst (z.snd + s)) (Ioi 0) :=
        hu_c.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
          fun s hs ↦ show 0 < z.snd + s by linarith [mem_Ioi.mp hs]
      have h2 : ContinuousOn (fun s : ℝ ↦ u 0 (1 + s)) (Ioi 0) :=
        hu_c.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
          fun s hs ↦ show 0 < 1 + s by linarith [mem_Ioi.mp hs]
      exact (h1.sub h2).mul (continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne')
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F z₀) (volume.restrict (Ioi 0)) := by
    refine (hbound_int.const_mul (R + (t₁ - t₀))).mono' hF_meas.self_of_nhds
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hs0 : 0 < s := hs
    have hdiff : DifferentiableOn ℝ (toUpperHalfSpace u) (upperHalfSpaceSet E) :=
      fun w hw ↦ (hu w hw).1.differentiableAt (by simp) |>.differentiableWithinAt
    have hzx0 : ‖z₀.fst‖ ≤ R := by change ‖x‖ ≤ ‖x‖ + ε; linarith
    have hzt1 : t₀ ≤ z₀.snd := (min_le_right 1 (t / 2)).trans (by change t / 2 ≤ t; linarith)
    have hzt2 : z₀.snd ≤ t₁ :=
      (show z₀.snd ≤ 3 * t / 2 by change t ≤ 3 * t / 2; linarith).trans (le_max_right 1 _)
    have hsub := abs_sub_shifted_le_of_grad_bound hA hdiff hgrad ht₀ ht₀1 ht₁ hzx0 hzt1 hzt2 hs0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le _)]
    calc |u z₀.fst (z₀.snd + s) - u 0 (1 + s)| * s ^ (β - 1)
      _ ≤ (A * (R + (t₁ - t₀)) * max ((t₀ + s) ^ (γ - 1)) ((t₁ + s) ^ (γ - 1))) * s ^ (β - 1) :=
          mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hs0.le _)
      _ = (R + (t₁ - t₀)) * bound s := by dsimp [bound]; ring
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) := by
    have hcd : ContDiffOn ℝ 2 (toUpperHalfSpace u) (upperHalfSpaceSet E) := hu.contDiffOn
    have hfd_c : ContinuousOn (fderiv ℝ (toUpperHalfSpace u)) (upperHalfSpaceSet E) :=
      hcd.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)
    have hcont : ContinuousOn (F' z₀) (Ioi 0) :=
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').smul
        (hfd_c.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
          fun s hs ↦ show 0 < z₀.snd + s by change 0 < t + s; linarith [mem_Ioi.mp hs])
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_bound : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ z ∈ ball z₀ ε, ‖F' z s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
    have hs0 : 0 < s := hs
    rw [mem_ball, dist_eq_norm] at hz
    have hsnd : |z.snd - t| < t / 2 := by
      simpa [z₀, ε, Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans_lt hz
    have hlow : t₀ + s ≤ z.snd + s := by linarith [(abs_lt.mp hsnd).1, min_le_right (1 : ℝ) (t / 2)]
    have hhi : z.snd + s ≤ t₁ + s := by
      linarith [(abs_lt.mp hsnd).2, le_max_right (1 : ℝ) (3 * t / 2)]
    have hzs : 0 < z.snd + s := by linarith
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), mul_comm]
    refine mul_le_mul_of_nonneg_right ((hgrad z.fst hzs).trans (mul_le_mul_of_nonneg_left ?_ hA))
      (Real.rpow_nonneg hs0.le _)
    by_cases hγ' : γ - 1 ≤ 0
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith) hlow hγ').trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hzs.le hhi (by linarith)).trans (le_max_right _ _)
  have hF_deriv : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ z ∈ ball z₀ ε,
      HasFDerivAt (F · s) (F' z s) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
    have hs0 : 0 < s := hs
    rw [mem_ball, dist_eq_norm] at hz
    have hsnd : |z.snd - t| < t / 2 := by
      simpa [z₀, ε, Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans_lt hz
    have hzs : 0 < z.snd + s := by linarith [(abs_lt.mp hsnd).1]
    set v_s : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), s)
    have hshift : (fun w : WithLp 2 (E × ℝ) ↦ u w.fst (w.snd + s)) =
        toUpperHalfSpace u ∘ (fun w ↦ w + v_s) := by
      ext w; simp [Function.comp, v_s, toUpperHalfSpace_apply]
    have hd_u : HasFDerivAt (fun w : WithLp 2 (E × ℝ) ↦ u w.fst (w.snd + s))
        (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (z.fst, z.snd + s))) z := by
      rw [hshift]
      have hzvs : z + v_s = WithLp.toLp 2 (z.fst, z.snd + s) :=
        withLp_ext_fh (by simp [v_s]) (by simp [v_s])
      have h1 := ((hu (z + v_s) (by simpa [hzvs] using hzs)).1.differentiableAt
        (by simp)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const v_s)
      simpa [hzvs] using h1
    simpa [F, F', mul_comm] using (hd_u.sub_const (u 0 (1 + s))).mul_const (s ^ (β - 1))
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (bound := bound) (ball_mem_nhds z₀ hε) hF_meas hF_int hF'_meas
    hF'_bound hbound_int hF_deriv
  have heq : toUpperHalfSpace (balakrishnanNeg β u) =
      fun z ↦ (Real.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ), F z s := rfl
  rw [heq]
  simpa [F', z₀] using hmain.const_mul (Real.Gamma β)⁻¹

/-- **Harmonicity of `balakrishnanNeg β u`**: for `β ∈ (0, 1)`, harmonic `u` with gradient decay
`‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` (`γ < 1 - β`), `balakrishnanNeg β u` is harmonic on `E × (0, ∞)`. -/
theorem isHarmonicOnUpperHalfSpace_balakrishnanNeg {β γ A : ℝ} (hβ0 : 0 < β) (hγ : γ < 1 - β)
    (hA : 0 ≤ A) {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1)) :
    IsHarmonicOnUpperHalfSpace (balakrishnanNeg β u) := by
  have hcont : ContinuousOn (toUpperHalfSpace (balakrishnanNeg β u)) (upperHalfSpaceSet E) := by
    intro z hz
    have hz_eq : WithLp.toLp 2 (z.fst, z.snd) = z := withLp_ext_fh rfl rfl
    exact (hz_eq ▸ hasFDerivAt_balakrishnanNeg hβ0 hγ hA hu hgrad z.fst
      hz).continuousAt.continuousWithinAt
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq
    (μ := (volume : Measure (WithLp 2 (E × ℝ)))) (isOpen_upperHalfSpaceSet E) hcont ?_
  intro z₀ hz₀
  have hz₀' : 0 < z₀.snd := hz₀
  refine (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hz₀')) fun r hr ↦ ?_).frequently
  have hcb : closedBall z₀ r ⊆ upperHalfSpaceSet E := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hsnd : |w.snd - z₀.snd| ≤ r := by
      simpa [Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (x := w - z₀)).trans hw
    exact show 0 < w.snd by linarith [(abs_le.mp hsnd).1, hr.2, hz₀']
  have hr0 : 0 < r := hr.1
  set t₀ : ℝ := min 1 (z₀.snd - r)
  set t₁ : ℝ := max 1 (z₀.snd + r)
  have hlow_r : 0 < z₀.snd - r := by linarith [hr.2, hz₀']
  have ht₀ : 0 < t₀ := lt_min one_pos hlow_r
  have ht₀1 : t₀ ≤ 1 := min_le_left _ _
  have ht₁ : 1 ≤ t₁ := le_max_left _ _
  set R : ℝ := ‖z₀.fst‖ + r
  have hb_pos : 0 < 1 - γ - β := by linarith
  have hdiff : DifferentiableOn ℝ (toUpperHalfSpace u) (upperHalfSpaceSet E) :=
    fun w hw ↦ (hu w hw).1.differentiableAt (by simp) |>.differentiableWithinAt
  set K : ℝ → ℝ := fun s ↦
    A * (R + (t₁ - t₀)) * max ((t₀ + s) ^ (γ - 1)) ((t₁ + s) ^ (γ - 1)) * s ^ (β - 1)
  have hK_int : IntegrableOn K (Ioi 0) volume := by
    have h1 : IntegrableOn (fun s : ℝ ↦ (t₀ + s) ^ (γ - 1) * s ^ (β - 1)) (Ioi 0) volume := by
      simpa [show -(β + (1 - γ - β)) = γ - 1 by ring] using
        integrableOn_rpow_mul_add_rpow_Ioi (a := β) (b := 1 - γ - β) (t := t₀) hβ0 hb_pos ht₀
    have h2 : IntegrableOn (fun s : ℝ ↦ (t₁ + s) ^ (γ - 1) * s ^ (β - 1)) (Ioi 0) volume := by
      simpa [show -(β + (1 - γ - β)) = γ - 1 by ring] using
        integrableOn_rpow_mul_add_rpow_Ioi (a := β) (b := 1 - γ - β) (t := t₁) hβ0 hb_pos
          (by linarith)
    have hcont_K : ContinuousOn K (Ioi 0) :=
      (continuousOn_const.mul
        ((continuousOn_const.add continuousOn_id).rpow_const (fun s hs ↦
          Or.inl (show (0 : ℝ) < t₀ + s by linarith [mem_Ioi.mp hs]).ne')
        |>.sup ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
          Or.inl (show (0 : ℝ) < t₁ + s by linarith [mem_Ioi.mp hs]).ne'))).mul
        (continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne')
    refine ((h1.add h2).const_mul (A * (R + (t₁ - t₀)))).mono'
      (hcont_K.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hs0 : 0 < s := hs
    have hRt : 0 ≤ R + (t₁ - t₀) := by dsimp [R]; linarith [norm_nonneg z₀.fst]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA hRt)
      (le_trans (Real.rpow_nonneg (by linarith) _) (le_max_left _ _)))
      (Real.rpow_nonneg hs0.le (β - 1)))]
    have hmax : max ((t₀ + s) ^ (γ - 1)) ((t₁ + s) ^ (γ - 1)) ≤
        (t₀ + s) ^ (γ - 1) + (t₁ + s) ^ (γ - 1) :=
      max_le (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
        (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _))
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (mul_nonneg hA hRt))
      (Real.rpow_nonneg hs0.le (β - 1))
    simpa [K, mul_add, add_mul, mul_assoc] using hmul
  set G : WithLp 2 (E × ℝ) × ℝ → ℝ :=
    fun p ↦ (u p.1.fst (p.1.snd + p.2) - u 0 (1 + p.2)) * p.2 ^ (β - 1)
  have : IsFiniteMeasure (volume.restrict (ball z₀ r)) := ⟨by simp [measure_ball_lt_top]⟩
  have hG_int : Integrable G ((volume.restrict (ball z₀ r)).prod (volume.restrict (Ioi 0))) := by
    have hcont_G : ContinuousOn G (ball z₀ r ×ˢ Ioi 0) := by
      have hu_c : ContinuousOn (toUpperHalfSpace u) (upperHalfSpaceSet E) := hu.continuousOn
      have h1 : ContinuousOn (fun p : WithLp 2 (E × ℝ) × ℝ ↦ u p.1.fst (p.1.snd + p.2))
          (ball z₀ r ×ˢ Ioi 0) :=
        hu_c.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (((WithLp.fstL 2 ℝ E ℝ).continuous.comp continuous_fst).prodMk
            (((WithLp.sndL 2 ℝ E ℝ).continuous.comp continuous_fst).add
              continuous_snd))).continuousOn
          fun p hp ↦ show 0 < p.1.snd + p.2 by
            have hp1 : 0 < p.1.snd := hcb (ball_subset_closedBall hp.1)
            linarith [mem_Ioi.mp hp.2]
      have h2 : ContinuousOn (fun p : WithLp 2 (E × ℝ) × ℝ ↦ u 0 (1 + p.2))
          (ball z₀ r ×ˢ Ioi 0) :=
        hu_c.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_const.prodMk (continuous_const.add continuous_snd))).continuousOn
          fun p hp ↦ show 0 < 1 + p.2 by linarith [mem_Ioi.mp hp.2]
      exact (h1.sub h2).mul (continuousOn_snd.rpow_const fun p hp ↦ Or.inl (mem_Ioi.mp hp.2).ne')
    have hmeas_G : AEStronglyMeasurable G
        ((volume.restrict (ball z₀ r)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      exact hcont_G.aestronglyMeasurable (measurableSet_ball.prod measurableSet_Ioi)
    have hdom_int : Integrable (fun p : WithLp 2 (E × ℝ) × ℝ ↦ K p.2)
        ((volume.restrict (ball z₀ r)).prod (volume.restrict (Ioi 0))) :=
      (integrable_const (1 : ℝ)).mul_prod hK_int |>.congr (.of_forall fun _ ↦ one_mul _)
    refine hdom_int.mono' hmeas_G ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_Ioi)] with p hp
    rcases hp with ⟨hz, hs⟩
    have hz_dist : ‖p.1 - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
    have hzx : ‖p.1.fst‖ ≤ R := by
      have h1 : ‖p.1.fst - z₀.fst‖ ≤ r :=
        (WithLp.norm_fst_le (p := 2) (x := p.1 - z₀)).trans hz_dist.le
      have h2 := norm_le_norm_sub_add p.1.fst z₀.fst
      dsimp [R]; linarith
    have hzsnd : |p.1.snd - z₀.snd| ≤ r := by
      simpa [Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (x := p.1 - z₀)).trans hz_dist.le
    have hsub := abs_sub_shifted_le_of_grad_bound hA hdiff hgrad ht₀ ht₀1 ht₁ hzx
      ((min_le_right 1 _).trans (by linarith [(abs_le.mp hzsnd).1]))
      ((by linarith [(abs_le.mp hzsnd).2] : p.1.snd ≤ z₀.snd + r).trans (le_max_right 1 _)) hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _)]
    exact mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg (mem_Ioi.mp hs).le _)
  rw [setAverage_eq, smul_eq_mul]
  change (volume.real (ball z₀ r))⁻¹ *
      ∫ z in ball z₀ r, (Real.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ), G (z, s) =
    (Real.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ), G (z₀, s)
  rw [integral_const_mul, ← mul_assoc, mul_comm (volume.real (ball z₀ r))⁻¹, mul_assoc,
    integral_integral_swap hG_int, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := hs
  have hshift_harm : HarmonicOnNhd (fun z : WithLp 2 (E × ℝ) ↦ u z.fst (z.snd + s) - u 0 (1 + s))
      (closedBall z₀ r) :=
    ((isHarmonicOnUpperHalfSpace_shift hu hs0.le).mono hcb).sub (harmonicOnNhd_const (u 0 (1 + s)))
  have hmv := hshift_harm.setAverage_ball_eq (μ := volume) hr0
  rw [setAverage_eq, smul_eq_mul] at hmv
  dsimp only [G]
  rw [integral_mul_const, ← mul_assoc, hmv]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Differentiation under the integral sign for `balakrishnanPos`**: for `β < 1`, harmonic `u`
with gradient decay `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` where `γ < 1 + β`, `balakrishnanPos β u` is
differentiable on `E × (0, ∞)` with
`fderiv (balakrishnanPos β u)(x, t) = (Γ (1 - β))⁻¹ ∫_{s > 0} s^{-β} • fderiv (-∂_t u)(x, t+s) ds`.
-/
theorem hasFDerivAt_balakrishnanPos {β γ A : ℝ} (hβ1 : β < 1) (hγ : γ < 1 + β) (hA : 0 ≤ A)
    {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1))
    (x : E) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (toUpperHalfSpace (balakrishnanPos β u))
      ((Real.Gamma (1 - β))⁻¹ • ∫ s in Ioi (0 : ℝ),
        s ^ (-β) • fderiv ℝ (toUpperHalfSpace (fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)))
          (WithLp.toLp 2 (x, t + s)))
      (WithLp.toLp 2 (x, t)) := by
  set w : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)
  have hw_harm : IsHarmonicOnUpperHalfSpace w := (isHarmonicOnUpperHalfSpace_timeDeriv hu).neg
  set C_d : ℝ := 2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
    max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1))
  have hw_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (y, τ))‖ ≤ (C_d * A) * τ ^ ((γ - 1) - 1) := by
    intro y τ hτ
    have hneg : toUpperHalfSpace w = -(toUpperHalfSpace (fun a b ↦ deriv (fun σ ↦ u a σ) b)) := rfl
    rw [hneg, fderiv_neg, norm_neg, show γ - 1 - 1 = γ - 2 by ring]
    exact norm_fderiv_timeDeriv_le_of_grad_bound hA hu hgrad y hτ
  have heq : balakrishnanPos β u = balakrishnanNeg (1 - β) w := by
    ext y τ; simp [balakrishnanPos_def, balakrishnanNeg_def, w]
  rw [heq]
  have h1 := hasFDerivAt_balakrishnanNeg (β := 1 - β) (γ := γ - 1) (A := C_d * A)
    (by linarith) (by linarith) (mul_nonneg (by positivity) hA) hw_harm hw_grad x ht
  simpa [show (1 - β) - 1 = -β by ring, w] using h1

/-- **Harmonicity of `balakrishnanPos β u`**: for `β ∈ (0, 1)`, harmonic `u` with gradient decay
`‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` (`γ < 1 + β`), `balakrishnanPos β u` is harmonic on `E × (0, ∞)`. -/
theorem isHarmonicOnUpperHalfSpace_balakrishnanPos {β γ A : ℝ} (hβ1 : β < 1) (hγ : γ < 1 + β)
    (hA : 0 ≤ A) {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1)) :
    IsHarmonicOnUpperHalfSpace (balakrishnanPos β u) := by
  set w : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)
  have hw_harm : IsHarmonicOnUpperHalfSpace w := (isHarmonicOnUpperHalfSpace_timeDeriv hu).neg
  set C_d : ℝ := 2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
    max ((2 : ℝ) ^ (1 - γ)) ((3 / 2 : ℝ) ^ (γ - 1))
  have hw_grad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (y, τ))‖ ≤ (C_d * A) * τ ^ ((γ - 1) - 1) := by
    intro y τ hτ
    have hneg : toUpperHalfSpace w = -(toUpperHalfSpace (fun a b ↦ deriv (fun σ ↦ u a σ) b)) := rfl
    rw [hneg, fderiv_neg, norm_neg, show γ - 1 - 1 = γ - 2 by ring]
    exact norm_fderiv_timeDeriv_le_of_grad_bound hA hu hgrad y hτ
  have heq : balakrishnanPos β u = balakrishnanNeg (1 - β) w := by
    ext y τ; simp [balakrishnanPos_def, balakrishnanNeg_def, w]
  rw [heq]
  exact isHarmonicOnUpperHalfSpace_balakrishnanNeg (β := 1 - β) (γ := γ - 1) (A := C_d * A)
    (by linarith) (by linarith) (mul_nonneg (by positivity) hA) hw_harm hw_grad

/-- **Unified harmonicity of `balakrishnanOp α u`** (`\label{lem:uhc-balakrishnan}`(i)): for every
`α ∈ (-1, 1)` and harmonic `u` with gradient decay `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` where `γ < 1 - α`,
`balakrishnanOp α u` is harmonic on `E × (0, ∞)`. -/
theorem isHarmonicOnUpperHalfSpace_balakrishnanOp {α γ A : ℝ} (hα_gt : -1 < α) (hγ : γ < 1 - α)
    (hA : 0 ≤ A) {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1)) :
    IsHarmonicOnUpperHalfSpace (balakrishnanOp α u) := by
  by_cases hpos : 0 < α
  · rw [balakrishnanOp_pos hpos]
    exact isHarmonicOnUpperHalfSpace_balakrishnanNeg hpos hγ hA hu hgrad
  · by_cases hneg : α < 0
    · rw [balakrishnanOp_neg hneg]
      exact isHarmonicOnUpperHalfSpace_balakrishnanPos (by linarith) (by linarith) hA hu hgrad
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0; simpa using hu

/-- Harmonicity of `balakrishnanOp α u` on `HB(E × (0, ∞))` (in particular on every `ℋ^{α, 2}`). -/
theorem isHarmonicOnUpperHalfSpace_balakrishnanOp_of_memHarmonicBloch {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) {u : E → ℝ → ℝ} (hu : MemHarmonicBloch u) :
    IsHarmonicOnUpperHalfSpace (balakrishnanOp α u) := by
  refine isHarmonicOnUpperHalfSpace_balakrishnanOp (γ := 0) (A := (harmonicBlochSeminorm u).toReal)
    hα_gt (by linarith) ENNReal.toReal_nonneg hu.1 fun y τ hτ ↦ ?_
  have hle := le_harmonicBlochSeminorm (u := u) y hτ
  have hreal : τ * Real.sqrt (totalGradNormSq u y τ) ≤ (harmonicBlochSeminorm u).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hu.2.ne).mp hle
  rw [sqrt_totalGradNormSq] at hreal
  rw [show (0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one, ← div_eq_mul_inv]
  exact (le_div_iff₀ hτ).mpr (by linarith)

/-- Harmonicity of `balakrishnanOp (-α) v` on `H^{α, 2}(E × (0, ∞))` for `α < 1`. -/
theorem isHarmonicOnUpperHalfSpace_balakrishnanOp_neg_of_memHarmonicCarleson {α : ℝ}
    (hα_lt : α < 1) {v : E → ℝ → ℝ} (hv : MemHarmonicCarleson α v) :
    IsHarmonicOnUpperHalfSpace (balakrishnanOp (-α) v) := by
  set C : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 2 * α + 2) /
    volume.real (ball (0 : WithLp 2 (E × ℝ)) 1))
  refine isHarmonicOnUpperHalfSpace_balakrishnanOp (γ := α)
    (A := C * (harmonicCarlesonSeminorm α v).toReal)
    (by linarith) (by linarith) (by positivity) hv.1 fun y τ hτ ↦ ?_
  have hle := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hv.1 y hτ
  rw [← ENNReal.ofReal_toReal hv.2.ne, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  rw [← sqrt_totalGradNormSq]
  exact hle.trans_eq (by dsimp [C]; ring)

end BalakrishnanRegularity

end MeasureTheory
