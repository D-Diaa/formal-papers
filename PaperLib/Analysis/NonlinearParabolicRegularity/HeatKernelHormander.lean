module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatResolventKernel
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCalderonZygmund

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Parabolic Hörmander Bounds for the Heat Resolvent Hessian Kernel

Establishes the uniform-in-`λ` parabolic Hörmander condition and off-origin pointwise decay bound
for the causal heat resolvent spatial Hessian kernel
`K_{v,w,λ}(x, t) = 1_{t > 0} e^{-λ t} D² K_t(x)(v, w)` on `ParabolicPoint (Fin N)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TauCeti Real
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-- Elementary bound `u * exp (-u) ≤ 1` for `u ≥ 0`. -/
private lemma mul_exp_neg_le_one {u : ℝ} (_hu : 0 ≤ u) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Elementary bound `|exp (-lam * b) - exp (-lam * a)| ≤ a⁻¹ * (b - a)` for
`0 < a ≤ b` and `0 < lam`. -/
private lemma abs_exp_neg_mul_sub_le {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) :
    |Real.exp (-lam * b) - Real.exp (-lam * a)| ≤ a⁻¹ * (b - a) := by
  have hle : Real.exp (-lam * b) ≤ Real.exp (-lam * a) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h1 : Real.exp (-lam * a) - Real.exp (-lam * b) =
      Real.exp (-lam * a) * (1 - Real.exp (-(lam * (b - a)))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  have h2 : 1 - Real.exp (-(lam * (b - a))) ≤ lam * (b - a) := by
    have := Real.add_one_le_exp (-(lam * (b - a)))
    linarith
  rw [h1]
  calc Real.exp (-lam * a) * (1 - Real.exp (-(lam * (b - a))))
      ≤ Real.exp (-lam * a) * (lam * (b - a)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = (lam * a * Real.exp (-(lam * a))) * (a⁻¹ * (b - a)) := by
        rw [neg_mul]; field_simp
    _ ≤ 1 * (a⁻¹ * (b - a)) :=
        mul_le_mul_of_nonneg_right (mul_exp_neg_le_one (by positivity)) (by positivity)
    _ = a⁻¹ * (b - a) := one_mul _


/-! ### Uniform parabolic Hörmander estimate for `heatResolventHessKernel` -/

section ParabolicHormander

variable {N : ℕ}

/-- Sup norm on `Fin N → ℝ` is bounded by Euclidean `L²` norm. -/
private lemma pi_norm_ofLp_le (x : EuclideanSpace ℝ (Fin N)) :
    ‖WithLp.ofLp x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => PiLp.norm_apply_le x i

/-- Euclidean `L²` norm is bounded by `√N` times sup norm. -/
private lemma norm_toLp_le_sqrt_mul (x : Fin N → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ Real.sqrt N * ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt N * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ i : Fin N, ‖x i‖ ^ 2 ≤ ∑ _i : Fin N, ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm x i
      _ = N * ‖x‖ ^ 2 := by simp
  nlinarith [norm_nonneg (WithLp.toLp 2 x), mul_nonneg (Real.sqrt_nonneg N) (norm_nonneg x)]

/-- Directional FTC inequality for `x ↦ D² K_t(x)(v, w)` along a spatial shift `h`. -/
private lemma norm_hess_heatKernel_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (_ht : 0 < t) {v w : E} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (x h : E) :
    ‖iteratedFDeriv ℝ 2 (heatKernel t) (x - h) ![v, w] -
      iteratedFDeriv ℝ 2 (heatKernel t) x ![v, w]‖ ≤
      ∫ θ in Ioo (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 (heatKernel t) (x - θ • h)‖ * ‖h‖ := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![v, w]
  let g : E → ℝ := fun z => ev (iteratedFDeriv ℝ 2 (heatKernel t) z)
  have hg_smooth : ContDiff ℝ ⊤ g :=
    ev.contDiff.comp ((contDiff_heatKernel (E := E) (k := ⊤) t).iteratedFDeriv_right le_top)
  let φ : ℝ → ℝ := fun θ => g (x - θ • h)
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ
      (fderiv ℝ g (x - θ • h) (-h)) θ := fun θ => by
    have hpath : HasDerivAt (fun s : ℝ => x - s • h) (-h) θ := by
      have h1 : HasDerivAt (fun s : ℝ => x - s • h) (0 - (1 : ℝ) • h) θ :=
        (hasDerivAt_const θ x).sub ((hasDerivAt_id θ).smul_const h)
      simpa using h1
    exact (hg_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hpath
  have hcont : Continuous (fun θ : ℝ => fderiv ℝ g (x - θ • h) (-h)) :=
    ((hg_smooth.continuous_fderiv (by simp)).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc : ∫ θ in (0 : ℝ)..1, fderiv ℝ g (x - θ • h) (-h) = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hφ_deriv θ)
      (hcont.intervalIntegrable 0 1)
  have hφ10 : φ 1 - φ 0 =
      iteratedFDeriv ℝ 2 (heatKernel t) (x - h) ![v, w] -
        iteratedFDeriv ℝ 2 (heatKernel t) x ![v, w] := by
    simp [φ, g, ev]
  have hev_norm : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m => ?_
    have := ContinuousMultilinearMap.le_opNorm m ![v, w]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    calc ‖ev m‖ ≤ ‖m‖ * (‖v‖ * ‖w‖) := this
      _ ≤ ‖m‖ * (1 * 1) := by gcongr
      _ = 1 * ‖m‖ := by ring
  have hbound : ∀ θ : ℝ, ‖fderiv ℝ g (x - θ • h) (-h)‖ ≤
      ‖iteratedFDeriv ℝ 3 (heatKernel t) (x - θ • h)‖ * ‖h‖ := fun θ => by
    have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (heatKernel t)) (x - θ • h) :=
      ((contDiff_heatKernel (E := E) (k := ⊤) t).iteratedFDeriv_right (m := ⊤)
        le_top).differentiable (by simp) _
    have hfg : fderiv ℝ g (x - θ • h) =
        ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (heatKernel t)) (x - θ • h)) :=
      (ev.hasFDerivAt.comp (x - θ • h) hd2.hasFDerivAt).fderiv
    rw [hfg, ContinuousLinearMap.comp_apply]
    calc ‖ev (fderiv ℝ (iteratedFDeriv ℝ 2 (heatKernel t)) (x - θ • h) (-h))‖
        ≤ ‖ev‖ * ‖fderiv ℝ (iteratedFDeriv ℝ 2 (heatKernel t)) (x - θ • h) (-h)‖ :=
          ev.le_opNorm _
      _ ≤ 1 * (‖fderiv ℝ (iteratedFDeriv ℝ 2 (heatKernel t)) (x - θ • h)‖ * ‖-h‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 3 (heatKernel t) (x - θ • h)‖ * ‖h‖ := by
          rw [one_mul, norm_neg, norm_fderiv_iteratedFDeriv]
  rw [← hφ10, ← hftc, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hint_rhs : IntegrableOn (fun θ : ℝ =>
      ‖iteratedFDeriv ℝ 3 (heatKernel t) (x - θ • h)‖ * ‖h‖) (Ioo 0 1) := by
    have hc3 : Continuous (fun θ : ℝ => ‖iteratedFDeriv ℝ 3 (heatKernel t) (x - θ • h)‖ * ‖h‖) :=
      (((contDiff_heatKernel (E := E) (k := ⊤) t).continuous_iteratedFDeriv le_top).comp
        (continuous_const.sub (continuous_id.smul continuous_const))).norm.mul continuous_const
    exact hc3.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).norm
      hint_rhs measurableSet_Ioo fun θ _ => hbound θ)

/-- Spatial-shift `L¹` integral for a positive time `τ`. -/
private lemma lintegral_spatial_shift_large {lam : ℝ} (hlam : 0 < lam)
    {v w : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {C₃ : ℝ} (hC₃ : ∀ τ > 0, ∫ z : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ ≤ C₃ * τ ^ (-3 / 2 : ℝ))
    (hx : EuclideanSpace ℝ (Fin N)) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin N),
      ‖heatResolventHessKernel lam v w (x - hx, τ) -
        heatResolventHessKernel lam v w (x, τ)‖ₑ ≤
      ENNReal.ofReal (C₃ * ‖hx‖ * τ ^ (-3 / 2 : ℝ)) := by
  have hc3_cont : Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ =>
      ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (p.1 - p.2 • hx)‖ * ‖hx‖)) :=
    ENNReal.continuous_ofReal.comp
      ((((contDiff_heatKernel (k := ⊤) τ).continuous_iteratedFDeriv le_top).comp
        (continuous_fst.sub (continuous_snd.smul continuous_const))).norm.mul continuous_const)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N),
      ‖heatResolventHessKernel lam v w (x - hx, τ) -
        heatResolventHessKernel lam v w (x, τ)‖ₑ ≤
      ∫⁻ θ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) := by
    intro x
    simp only [heatResolventHessKernel_apply, hτ, ↓reduceIte, ← mul_sub]
    have hnorm : ‖Real.exp (-lam * τ) *
        (iteratedFDeriv ℝ 2 (heatKernel τ) (x - hx) ![v, w] -
          iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w])‖ ≤
        ∫ θ in Ioo (0 : ℝ) 1,
          ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖ := by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith))).trans
        (norm_hess_heatKernel_sub_le hτ hv hw x hx)
    have hint_θ : IntegrableOn (fun θ : ℝ =>
        ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) (Ioo 0 1) := by
      have hc : Continuous (fun θ : ℝ =>
          ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) :=
        (((contDiff_heatKernel (k := ⊤) τ).continuous_iteratedFDeriv le_top).comp
          (continuous_const.sub (continuous_id.smul continuous_const))).norm.mul continuous_const
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc ‖Real.exp (-lam * τ) *
            (iteratedFDeriv ℝ 2 (heatKernel τ) (x - hx) ![v, w] -
              iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w])‖ₑ
        = ENNReal.ofReal ‖Real.exp (-lam * τ) *
            (iteratedFDeriv ℝ 2 (heatKernel τ) (x - hx) ![v, w] -
              iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w])‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) 1,
            ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ∫⁻ θ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) :=
          ofReal_integral_eq_lintegral_ofReal hint_θ (Eventually.of_forall fun _ => by positivity)
  calc ∫⁻ x : EuclideanSpace ℝ (Fin N), ‖heatResolventHessKernel lam v w (x - hx, τ) -
          heatResolventHessKernel lam v w (x, τ)‖ₑ
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin N), ∫⁻ θ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) :=
        lintegral_mono hpt
    _ = ∫⁻ θ in Ioo (0 : ℝ) 1, ∫⁻ x : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) :=
        lintegral_lintegral_swap hc3_cont.measurable.aemeasurable
    _ = ∫⁻ _θ in Ioo (0 : ℝ) 1, ∫⁻ z : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ * ‖hx‖) := by
        refine lintegral_congr fun θ => ?_
        exact lintegral_sub_right_eq_self
          (fun z : EuclideanSpace ℝ (Fin N) =>
            ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ * ‖hx‖)) (θ • hx)
    _ = ∫⁻ z : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ * ‖hx‖) := by
        simp [Real.volume_Ioo]
    _ = ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin N),
          ‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ * ‖hx‖) :=
        (ofReal_integral_eq_lintegral_ofReal
          ((integrable_iteratedFDeriv_heatKernel (E := EuclideanSpace ℝ (Fin N))
            hτ 3).norm.mul_const ‖hx‖)
          (Eventually.of_forall fun _ => by positivity)).symm
    _ ≤ ENNReal.ofReal (C₃ * ‖hx‖ * τ ^ (-3 / 2 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_mul_const]
        have h := mul_le_mul_of_nonneg_right (hC₃ τ hτ) (norm_nonneg hx)
        linarith

/-- Spatial-shift `L¹` integral outside `{‖x‖_∞ ≤ 2 r}` using the `‖z‖²`-weighted bound. -/
private lemma lintegral_spatial_shift_small {lam : ℝ} (hlam : 0 < lam)
    {v w : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {C₃₂ : ℝ} (hC₃₂ : ∀ τ > 0, ∫ z : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ * ‖z‖ ^ (2 : ℝ) ≤ C₃₂ * τ ^ (-1 / 2 : ℝ))
    {r : ℝ} (hr : 0 < r) {hx : EuclideanSpace ℝ (Fin N)} (hhx : ‖WithLp.ofLp hx‖ ≤ r)
    {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
      ‖heatResolventHessKernel lam v w (x - hx, τ) -
        heatResolventHessKernel lam v w (x, τ)‖ₑ ≤
      ENNReal.ofReal (C₃₂ * ‖hx‖ * r ^ (-2 : ℝ) * τ ^ (-1 / 2 : ℝ)) := by
  have hS_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖} :=
    (isOpen_lt continuous_const
      (continuous_norm.comp (EuclideanSpace.equiv (Fin N) ℝ).continuous)).measurableSet
  have hc3_cont : Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ =>
      ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (p.1 - p.2 • hx)‖ *
        ‖p.1 - p.2 • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ)))) :=
    ENNReal.continuous_ofReal.comp
      ((((((contDiff_heatKernel (k := ⊤) τ).continuous_iteratedFDeriv le_top).comp
        (continuous_fst.sub (continuous_snd.smul continuous_const))).norm.mul
        ((continuous_norm.comp
          (continuous_fst.sub (continuous_snd.smul continuous_const))).rpow_const
          fun _ => Or.inr (by norm_num))).mul continuous_const))
  have hpt : ∀ x ∈ {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
      ‖heatResolventHessKernel lam v w (x - hx, τ) -
        heatResolventHessKernel lam v w (x, τ)‖ₑ ≤
      ∫⁻ θ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
          ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) := by
    intro x hx_out
    simp only [mem_ofPred_eq] at hx_out
    simp only [heatResolventHessKernel_apply, hτ, ↓reduceIte, ← mul_sub]
    have hstep : ∀ θ ∈ Ioo (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖ ≤
          ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
            ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ)) := by
      intro θ hθ
      have hdist : r < ‖x - θ • hx‖ := by
        have htri : ‖WithLp.ofLp x‖ ≤ ‖WithLp.ofLp (x - θ • hx)‖ + ‖WithLp.ofLp (θ • hx)‖ := by
          simpa using norm_add_le (WithLp.ofLp (x - θ • hx)) (WithLp.ofLp (θ • hx))
        have hθhx : ‖WithLp.ofLp (θ • hx)‖ ≤ r := by
          change ‖θ • WithLp.ofLp hx‖ ≤ r
          rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
          nlinarith [hθ.2, norm_nonneg (WithLp.ofLp hx)]
        have h1 : r < ‖WithLp.ofLp (x - θ • hx)‖ := by linarith
        exact h1.trans_le (pi_norm_ofLp_le _)
      have hsq : 1 ≤ ‖x - θ • hx‖ ^ (2 : ℝ) * r ^ (-2 : ℝ) := by
        rw [rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_natCast,
          ← div_eq_mul_inv, one_le_div (by positivity)]
        nlinarith
      calc ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖
          = (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) * 1 := (mul_one _).symm
        _ ≤ (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) *
              (‖x - θ • hx‖ ^ (2 : ℝ) * r ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
              ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ)) := by ring
    have hint1 : IntegrableOn (fun θ : ℝ =>
        ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) (Ioo 0 1) := by
      have hc : Continuous (fun θ : ℝ =>
          ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ * ‖hx‖) :=
        (((contDiff_heatKernel (k := ⊤) τ).continuous_iteratedFDeriv le_top).comp
          (continuous_const.sub (continuous_id.smul continuous_const))).norm.mul continuous_const
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun θ : ℝ =>
        ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
          ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) (Ioo 0 1) := by
      have hc : Continuous (fun θ : ℝ =>
          ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
            ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) :=
        ((((contDiff_heatKernel (k := ⊤) τ).continuous_iteratedFDeriv le_top).comp
          (continuous_const.sub (continuous_id.smul continuous_const))).norm.mul
          ((continuous_norm.comp
            (continuous_const.sub (continuous_id.smul continuous_const))).rpow_const
            fun _ => Or.inr (by norm_num))).mul continuous_const
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnorm : ‖Real.exp (-lam * τ) *
        (iteratedFDeriv ℝ 2 (heatKernel τ) (x - hx) ![v, w] -
          iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w])‖ ≤
        ∫ θ in Ioo (0 : ℝ) 1,
          ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
            ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ)) := by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact ((mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith))).trans
        (norm_hess_heatKernel_sub_le hτ hv hw x hx)).trans
        (setIntegral_mono_on hint1 hint2 measurableSet_Ioo hstep)
    calc ‖Real.exp (-lam * τ) *
            (iteratedFDeriv ℝ 2 (heatKernel τ) (x - hx) ![v, w] -
              iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w])‖ₑ
        = ENNReal.ofReal ‖Real.exp (-lam * τ) *
            (iteratedFDeriv ℝ 2 (heatKernel τ) (x - hx) ![v, w] -
              iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w])‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) 1,
            ‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
              ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ∫⁻ θ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
              ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) :=
          ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ => by positivity)
  calc ∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
          ‖heatResolventHessKernel lam v w (x - hx, τ) -
            heatResolventHessKernel lam v w (x, τ)‖ₑ
      ≤ ∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
          ∫⁻ θ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
              ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) :=
        lintegral_mono_ae ((ae_restrict_mem hS_meas).mono hpt)
    _ ≤ ∫⁻ x : EuclideanSpace ℝ (Fin N), ∫⁻ θ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
            ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ θ in Ioo (0 : ℝ) 1, ∫⁻ x : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) (x - θ • hx)‖ *
            ‖x - θ • hx‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) :=
        lintegral_lintegral_swap hc3_cont.measurable.aemeasurable
    _ = ∫⁻ _θ in Ioo (0 : ℝ) 1, ∫⁻ z : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ *
            ‖z‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) := by
        refine lintegral_congr fun θ => ?_
        exact lintegral_sub_right_eq_self
          (fun z : EuclideanSpace ℝ (Fin N) =>
            ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ *
              ‖z‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ)))) (θ • hx)
    _ = ∫⁻ z : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ *
          ‖z‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) := by
        simp [Real.volume_Ioo]
    _ = ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ *
          ‖z‖ ^ (2 : ℝ) * (‖hx‖ * r ^ (-2 : ℝ))) :=
        (ofReal_integral_eq_lintegral_ofReal
          ((integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := EuclideanSpace ℝ (Fin N))
            hτ 3 (by norm_num)).mul_const _)
          (Eventually.of_forall fun _ => by positivity)).symm
    _ ≤ ENNReal.ofReal (C₃₂ * ‖hx‖ * r ^ (-2 : ℝ) * τ ^ (-1 / 2 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_mul_const]
        have h := mul_le_mul_of_nonneg_right (hC₃₂ τ hτ)
          (show 0 ≤ ‖hx‖ * r ^ (-2 : ℝ) by positivity)
        linarith

/-- Time-shift `L¹` integral for large time `t > 4 r²` when `|ht| ≤ 2 r²`. -/
private lemma lintegral_time_shift_large {lam : ℝ} (hlam : 0 < lam)
    {v w : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {C_sub C₂ : ℝ} (hC_sub0 : 0 ≤ C_sub) (hC₂0 : 0 ≤ C₂)
    (hC_sub : ∀ a b, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ x : EuclideanSpace ℝ (Fin N),
        ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖ ≤
        C_sub * (b - a) * a ^ (-2 : ℝ))
    (hC₂ : ∀ b > 0, ∫ x : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖ ≤ C₂ * b ^ (-1 : ℝ))
    {r ht t : ℝ} (hr : 0 < r) (hht : |ht| ≤ 2 * r ^ 2) (ht_big : 4 * r ^ 2 < t) :
    ∫⁻ x : EuclideanSpace ℝ (Fin N),
      ‖heatResolventHessKernel lam v w (x, t - ht) -
        heatResolventHessKernel lam v w (x, t)‖ₑ ≤
      ENNReal.ofReal (8 * (C_sub + C₂) * r ^ 2 * t ^ (-2 : ℝ)) := by
  set a := min t (t - ht)
  set b := max t (t - ht)
  have ht_pos : 0 < t := by nlinarith [sq_pos_of_pos hr]
  have hht_le : -ht ≤ 2 * r ^ 2 ∧ ht ≤ 2 * r ^ 2 := by
    have := abs_le.mp hht; exact ⟨by linarith, this.2⟩
  have ha_ge : t / 2 < a := by
    simp only [a, lt_min_iff]; constructor <;> linarith
  have ha_pos : 0 < a := by linarith
  have hab : a ≤ b := min_le_max
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have hb_le : b ≤ 2 * a := by
    simp only [a, b]
    rcases le_total ht 0 with hle | hge
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
  have hba : b - a = |ht| := by
    simp only [a, b]
    rcases le_total ht 0 with hle | hge
    · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonpos hle]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg hge]; ring
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N),
      ‖heatResolventHessKernel lam v w (x, t - ht) -
        heatResolventHessKernel lam v w (x, t)‖ ≤
        ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖ +
          a⁻¹ * (b - a) * ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖ := by
    intro x
    have ht_sub_pos : 0 < t - ht := by linarith
    have heq : ‖heatResolventHessKernel lam v w (x, t - ht) -
        heatResolventHessKernel lam v w (x, t)‖ =
        ‖Real.exp (-lam * b) * iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w] -
          Real.exp (-lam * a) * iteratedFDeriv ℝ 2 (heatKernel a) x ![v, w]‖ := by
      simp only [heatResolventHessKernel_apply, ht_sub_pos, ht_pos, ↓reduceIte, a, b]
      rcases le_total ht 0 with hle | hge
      · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      · rw [max_eq_left (by linarith), min_eq_right (by linarith), norm_sub_rev]
    rw [heq]
    have hsplit : Real.exp (-lam * b) * iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w] -
        Real.exp (-lam * a) * iteratedFDeriv ℝ 2 (heatKernel a) x ![v, w] =
        Real.exp (-lam * a) * (iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w] -
          iteratedFDeriv ℝ 2 (heatKernel a) x ![v, w]) +
        (Real.exp (-lam * b) - Real.exp (-lam * a)) *
          iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w] := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-lam * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hvw : ‖iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w] -
          iteratedFDeriv ℝ 2 (heatKernel a) x ![v, w]‖ ≤
          ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖ := by
        have hle := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x) ![v, w]
        simp only [sub_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hle
        exact hle.trans (mul_le_of_le_one_right (norm_nonneg _)
          (by nlinarith [norm_nonneg v, norm_nonneg w]))
      exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans hvw
    · rw [norm_mul, Real.norm_eq_abs]
      have hvw : ‖iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w]‖ ≤
          ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖ := by
        have hle := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 2 (heatKernel b) x) ![v, w]
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
        exact hle.trans (mul_le_of_le_one_right (norm_nonneg _)
          (by nlinarith [norm_nonneg v, norm_nonneg w]))
      exact mul_le_mul (abs_exp_neg_mul_sub_le hlam ha_pos hab) hvw (norm_nonneg _) (by positivity)
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin N) =>
      ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖) :=
    ((integrable_iteratedFDeriv_heatKernel hb_pos 2).sub
      (integrable_iteratedFDeriv_heatKernel ha_pos 2)).norm
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin N) =>
      a⁻¹ * (b - a) * ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖) :=
    (integrable_iteratedFDeriv_heatKernel hb_pos 2).norm.const_mul _
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin N) =>
      ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖ +
        a⁻¹ * (b - a) * ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖) :=
    hint1.add hint2
  calc ∫⁻ x : EuclideanSpace ℝ (Fin N), ‖heatResolventHessKernel lam v w (x, t - ht) -
          heatResolventHessKernel lam v w (x, t)‖ₑ
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (‖iteratedFDeriv ℝ 2 (heatKernel b) x -
            iteratedFDeriv ℝ 2 (heatKernel a) x‖ +
            a⁻¹ * (b - a) * ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖) :=
        lintegral_mono fun x => by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin N),
          (‖iteratedFDeriv ℝ 2 (heatKernel b) x -
            iteratedFDeriv ℝ 2 (heatKernel a) x‖ +
            a⁻¹ * (b - a) * ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖)) :=
        (ofReal_integral_eq_lintegral_ofReal hint_rhs
          (Eventually.of_forall fun _ => by positivity)).symm
    _ ≤ ENNReal.ofReal (8 * (C_sub + C₂) * r ^ 2 * t ^ (-2 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add hint1 hint2, integral_const_mul]
        have h1 := hC_sub a b ha_pos hab hb_le
        have h2 := hC₂ b hb_pos
        have ha2 : a ^ (-2 : ℝ) ≤ (t / 2) ^ (-2 : ℝ) :=
          rpow_le_rpow_of_nonpos (by positivity) ha_ge.le (by norm_num)
        have ht2 : (t / 2) ^ (-2 : ℝ) = 4 * t ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity),
            rpow_neg ht_pos.le, rpow_natCast, rpow_natCast, div_pow, inv_div]
          ring
        have hab2 : a⁻¹ * b ^ (-1 : ℝ) ≤ a ^ (-2 : ℝ) := by
          rw [rpow_neg_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            rpow_neg ha_pos.le, rpow_natCast, sq, mul_inv]
          gcongr
        have hba_le : b - a ≤ 2 * r ^ 2 := by rw [hba]; exact hht
        have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
        calc (∫ x : EuclideanSpace ℝ (Fin N),
                ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖) +
              a⁻¹ * (b - a) * ∫ x : EuclideanSpace ℝ (Fin N),
                ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖
            ≤ C_sub * (b - a) * a ^ (-2 : ℝ) + a⁻¹ * (b - a) * (C₂ * b ^ (-1 : ℝ)) := by gcongr
          _ = C_sub * (b - a) * a ^ (-2 : ℝ) + C₂ * (b - a) * (a⁻¹ * b ^ (-1 : ℝ)) := by ring
          _ ≤ C_sub * (b - a) * a ^ (-2 : ℝ) + C₂ * (b - a) * a ^ (-2 : ℝ) := by gcongr
          _ = (C_sub + C₂) * (b - a) * a ^ (-2 : ℝ) := by ring
          _ ≤ (C_sub + C₂) * (2 * r ^ 2) * (4 * t ^ (-2 : ℝ)) := by
              rw [← ht2]; gcongr
          _ = 8 * (C_sub + C₂) * r ^ 2 * t ^ (-2 : ℝ) := by ring

/-- Outer spatial slice bound for `K(x, τ)` using the `‖x‖¹`-weighted bound. -/
private lemma lintegral_time_slice_outer {lam : ℝ} (hlam : 0 < lam)
    {v w : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {C₂₁ : ℝ} (hC₂₁ : ∀ τ > 0, ∫ x : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ * ‖x‖ ^ (1 : ℝ) ≤ C₂₁ * τ ^ (-1 / 2 : ℝ))
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
      ‖heatResolventHessKernel lam v w (x, τ)‖ₑ ≤
      ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * τ ^ (-1 / 2 : ℝ)) := by
  have hS_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖} :=
    (isOpen_lt continuous_const
      (continuous_norm.comp (EuclideanSpace.equiv (Fin N) ℝ).continuous)).measurableSet
  have hpt : ∀ x ∈ {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
      ‖heatResolventHessKernel lam v w (x, τ)‖ₑ ≤
      ENNReal.ofReal (‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ * ‖x‖ ^ (1 : ℝ) * (2 * r)⁻¹) := by
    intro x hx_out
    simp only [mem_ofPred_eq] at hx_out
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [heatResolventHessKernel_apply, hτ, ↓reduceIte, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, rpow_one]
    have hle := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 (heatKernel τ) x) ![v, w]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    have hvw : ‖iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w]‖ ≤
        ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ :=
      hle.trans (mul_le_of_le_one_right (norm_nonneg _)
        (by nlinarith [norm_nonneg v, norm_nonneg w]))
    have hx_gt : 2 * r < ‖x‖ := hx_out.trans_le (pi_norm_ofLp_le x)
    have h1 : 1 ≤ ‖x‖ * (2 * r)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact hx_gt.le
    calc Real.exp (-lam * τ) * ‖iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w]‖
        ≤ ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ :=
          (mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith))).trans hvw
      _ = ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ * 1 := (mul_one _).symm
      _ ≤ ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ * (‖x‖ * (2 * r)⁻¹) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ * ‖x‖ * (2 * r)⁻¹ := by ring
  calc ∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
          ‖heatResolventHessKernel lam v w (x, τ)‖ₑ
      ≤ ∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
          ENNReal.ofReal (‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ * ‖x‖ ^ (1 : ℝ) * (2 * r)⁻¹) :=
        lintegral_mono_ae ((ae_restrict_mem hS_meas).mono hpt)
    _ ≤ ∫⁻ x : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ * ‖x‖ ^ (1 : ℝ) * (2 * r)⁻¹) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin N),
          ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ * ‖x‖ ^ (1 : ℝ) * (2 * r)⁻¹) :=
        (ofReal_integral_eq_lintegral_ofReal
          ((integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := EuclideanSpace ℝ (Fin N))
            hτ 2 zero_le_one).mul_const _)
          (Eventually.of_forall fun _ => by positivity)).symm
    _ ≤ ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * τ ^ (-1 / 2 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_mul_const]
        have h := mul_le_mul_of_nonneg_right (hC₂₁ τ hτ) (show 0 ≤ (2 * r)⁻¹ by positivity)
        linarith

private lemma lintegral_Ioi_rpow_neg_three_halves {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∫⁻ τ in Ioi c, ENNReal.ofReal (A * τ ^ (-3 / 2 : ℝ)) =
      ENNReal.ofReal (2 * A * c ^ (-1 / 2 : ℝ)) := by
  have hint : IntegrableOn (fun τ : ℝ => A * τ ^ (-3 / 2 : ℝ)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul A
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ =>
      mul_nonneg hA (rpow_nonneg (hc.trans hτ).le _))]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hc]
  congr 1; norm_num; ring

private lemma lintegral_Ioi_rpow_neg_two {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∫⁻ τ in Ioi c, ENNReal.ofReal (A * τ ^ (-2 : ℝ)) = ENNReal.ofReal (A * c⁻¹) := by
  have hint : IntegrableOn (fun τ : ℝ => A * τ ^ (-2 : ℝ)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul A
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ =>
      mul_nonneg hA (rpow_nonneg (hc.trans hτ).le _))]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hc]
  congr 1; norm_num [rpow_neg_one]

private lemma lintegral_Ioc_rpow_neg_half {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∫⁻ τ in Ioc 0 c, ENNReal.ofReal (A * τ ^ (-1 / 2 : ℝ)) =
      ENNReal.ofReal (2 * A * Real.sqrt c) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hint : IntegrableOn (fun τ : ℝ => A * τ ^ (-1 / 2 : ℝ)) (Ioo 0 c) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hc).mpr (by norm_num)).const_mul A
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ =>
      mul_nonneg hA (rpow_nonneg hτ.1.le _))]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc.le,
    integral_rpow (Or.inl (by norm_num)), zero_rpow (by norm_num), sub_zero]
  congr 1
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  ring

/-- **Uniform parabolic Hörmander condition for `heatResolventHessKernel`**.
The constant `B(N) < ∞` is completely independent of `λ > 0` and unit vectors `v, w`. -/
theorem exists_heatResolventHessKernel_hormander (N : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      ∀ {lam : ℝ}, 0 < lam →
      ∀ {v w : EuclideanSpace ℝ (Fin N)}, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ∀ y y' : ParabolicPoint (Fin N),
        ∫⁻ x in {x : ParabolicPoint (Fin N) | 2 * dist y y' < dist x y'},
          ‖heatResolventHessKernel lam v w
              (WithLp.toLp 2 (x.space - y.space), x.time - y.time) -
            heatResolventHessKernel lam v w
              (WithLp.toLp 2 (x.space - y'.space), x.time - y'.time)‖ₑ ≤ B := by
  obtain ⟨C₃_raw, hC₃_raw⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_le (E := EuclideanSpace ℝ (Fin N)) 3
  obtain ⟨C₃₂, hC₃₂0, hC₃₂⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le
      (E := EuclideanSpace ℝ (Fin N)) 3 (α := 2) (by norm_num)
  obtain ⟨C_sub, hC_sub0, hC_sub_raw⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le
      (E := EuclideanSpace ℝ (Fin N)) 2 (α := 0) le_rfl
  obtain ⟨C₂_raw, hC₂_raw⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_le (E := EuclideanSpace ℝ (Fin N)) 2
  obtain ⟨C₂₁, hC₂₁0, hC₂₁⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le
      (E := EuclideanSpace ℝ (Fin N)) 2 (α := 1) zero_le_one
  set C₃ := max C₃_raw 1
  set C₂ := max C₂_raw 1
  have hC₃0 : 0 ≤ C₃ := le_trans zero_le_one (le_max_right _ _)
  have hC₂0 : 0 ≤ C₂ := le_trans zero_le_one (le_max_right _ _)
  have hC₃ : ∀ τ > 0, ∫ z : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ ≤ C₃ * τ ^ (-3 / 2 : ℝ) := fun τ hτ => by
    have h1 := hC₃_raw τ hτ
    have hexp : -((3 : ℕ) : ℝ) / 2 = (-3 / 2 : ℝ) := by norm_num
    rw [hexp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₃_raw 1) (rpow_nonneg hτ.le _))
  have hC₃₂' : ∀ τ > 0, ∫ z : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ 3 (heatKernel τ) z‖ * ‖z‖ ^ (2 : ℝ) ≤ C₃₂ * τ ^ (-1 / 2 : ℝ) :=
    fun τ hτ => by
      have h1 := hC₃₂ τ hτ
      have hexp : ((2 : ℝ) - ((3 : ℕ) : ℝ)) / 2 = (-1 / 2 : ℝ) := by norm_num
      rwa [hexp] at h1
  have hC_sub : ∀ a b, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ x : EuclideanSpace ℝ (Fin N),
        ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖ ≤
        C_sub * (b - a) * a ^ (-2 : ℝ) := fun a b ha hab hb2 => by
    have h1 := hC_sub_raw a b ha hab hb2
    have hexp : ((0 : ℝ) - ((2 : ℕ) : ℝ) - 2) / 2 = (-2 : ℝ) := by norm_num
    simp only [rpow_zero, mul_one] at h1
    rwa [hexp] at h1
  have hC₂ : ∀ b > 0, ∫ x : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖ ≤ C₂ * b ^ (-1 : ℝ) := fun b hb => by
    have h1 := hC₂_raw b hb
    have hexp : -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) := by norm_num
    rw [hexp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₂_raw 1) (rpow_nonneg hb.le _))
  have hC₂₁' : ∀ τ > 0, ∫ x : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ * ‖x‖ ^ (1 : ℝ) ≤ C₂₁ * τ ^ (-1 / 2 : ℝ) :=
    fun τ hτ => by
      have h1 := hC₂₁ τ hτ
      have hexp : ((1 : ℝ) - ((2 : ℕ) : ℝ)) / 2 = (-1 / 2 : ℝ) := by norm_num
      rwa [hexp] at h1
  set B_real : ℝ :=
    C₃ * Real.sqrt N * Real.sqrt 2 +
    2 * C₃₂ * Real.sqrt N * Real.sqrt 2 +
    2 * (C_sub + C₂) +
    (2 + Real.sqrt 6) * C₂₁
  refine ⟨ENNReal.ofReal B_real, ENNReal.ofReal_ne_top, fun {lam} hlam {v w} hv hw y y' => ?_⟩
  rcases eq_or_ne y y' with rfl | hyy'
  · simp
  set r : ℝ := dist y y'
  have hr : 0 < r := dist_pos.mpr hyy'
  set h_sp : Fin N → ℝ := y.space - y'.space
  set hx : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 h_sp
  set ht : ℝ := y.time - y'.time
  have hh_sp : ‖h_sp‖ ≤ r := by
    have : dist y.space y'.space ≤ r := le_max_left _ _
    simpa [h_sp, dist_eq_norm] using this
  have hhx_norm : ‖hx‖ ≤ Real.sqrt N * r :=
    (norm_toLp_le_sqrt_mul h_sp).trans (mul_le_mul_of_nonneg_left hh_sp (Real.sqrt_nonneg N))
  have hht : |ht| ≤ 2 * r ^ 2 := by
    have h1 : Real.sqrt (|ht| / 2) ≤ r := le_max_right _ _
    have h2 := (Real.sqrt_le_iff.mp h1).2
    linarith
  have hht_bounds : -2 * r ^ 2 ≤ ht ∧ ht ≤ 2 * r ^ 2 := by
    have := abs_le.mp hht; exact ⟨by linarith, this.2⟩
  -- Change of variables `ParabolicPoint (Fin N) → EuclideanSpace ℝ (Fin N) × ℝ` with shift by `y'`.
  let φ : EuclideanSpace ℝ (Fin N) × ℝ → ParabolicPoint (Fin N) :=
    fun p => ⟨WithLp.ofLp p.1 + y'.space, p.2 + y'.time⟩
  have hmp_φ : MeasurePreserving φ (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ))
      (volume : Measure (ParabolicPoint (Fin N))) := by
    have h1 : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin N) × ℝ =>
        (WithLp.ofLp p.1 + y'.space, p.2 + y'.time))
        (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ))
        (volume : Measure ((Fin N → ℝ) × ℝ)) := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact ((measurePreserving_add_right volume y'.space).comp
        (PiLp.volume_preserving_ofLp (Fin N))).prod
        (measurePreserving_add_right volume y'.time)
    exact (ParabolicPoint.measurePreserving_symm_toProd (ι := Fin N)).comp h1
  let S : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
    {p | 2 * r < max ‖WithLp.ofLp p.1‖ (Real.sqrt (|p.2| / 2))}
  have hpre : φ ⁻¹' {x : ParabolicPoint (Fin N) | 2 * r < dist x y'} = S := by
    ext ⟨x, t⟩
    simp [φ, S, ParabolicPoint.dist_eq, dist_eq_norm]
  have hS_meas : MeasurableSet S := by
    rw [← hpre]
    exact hmp_φ.measurable
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hS_outer : ∀ x t, |t| ≤ 8 * r ^ 2 → (x, t) ∈ S → 2 * r < ‖WithLp.ofLp x‖ := by
    intro x t htabs hmem
    have hrt : Real.sqrt (|t| / 2) ≤ 2 * r := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    have hmem' : 2 * r < max ‖WithLp.ofLp x‖ (Real.sqrt (|t| / 2)) := hmem
    rcases lt_max_iff.mp hmem' with h1 | h2
    · exact h1
    · exact absurd h2 (not_lt_of_ge hrt)
  -- Rewrite the integral on `EuclideanSpace ℝ (Fin N) × ℝ` via `hmp_φ`.
  have hrew :
      ∫⁻ x in {x : ParabolicPoint (Fin N) | 2 * r < dist x y'},
        ‖heatResolventHessKernel lam v w
            (WithLp.toLp 2 (x.space - y.space), x.time - y.time) -
          heatResolventHessKernel lam v w
            (WithLp.toLp 2 (x.space - y'.space), x.time - y'.time)‖ₑ =
      ∫⁻ p in S,
        ‖heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
          heatResolventHessKernel lam v w (p.1, p.2)‖ₑ := by
    have hmeas_set : MeasurableSet {x : ParabolicPoint (Fin N) | 2 * r < dist x y'} :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
    rw [← lintegral_indicator hmeas_set, ← hmp_φ.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding
        { toFun := φ
          invFun := fun z => (WithLp.toLp 2 (z.space - y'.space), z.time - y'.time)
          left_inv := fun ⟨x, t⟩ => by ext <;> simp [φ]
          right_inv := fun ⟨x, t⟩ => by ext <;> simp [φ]
          measurable_toFun := hmp_φ.measurable
          measurable_invFun := by
            have hsp : Measurable (fun z : ParabolicPoint (Fin N) =>
                WithLp.toLp 2 (z.space - y'.space)) :=
              (PiLp.volume_preserving_toLp (Fin N)).measurable.comp
                (((ParabolicPoint.measurePreserving_toProd (ι := Fin N)).measurable.fst).sub
                  measurable_const)
            have htm : Measurable (fun z : ParabolicPoint (Fin N) => z.time - y'.time) :=
              ((ParabolicPoint.measurePreserving_toProd (ι := Fin N)).measurable.snd).sub
                measurable_const
            exact hsp.prodMk htm }),
      ← lintegral_indicator hS_meas]
    refine lintegral_congr fun ⟨x, t⟩ => ?_
    have hmem : φ (x, t) ∈ {z : ParabolicPoint (Fin N) | 2 * r < dist z y'} ↔ (x, t) ∈ S := by
      rw [← hpre]; rfl
    by_cases h : (x, t) ∈ S
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
      have h1 : (WithLp.toLp 2 ((φ (x, t)).space - y.space), (φ (x, t)).time - y.time) =
          (x - hx, t - ht) := by
        apply Prod.ext
        · ext i; simp [φ, hx, h_sp]; ring
        · simp [φ, ht]; ring
      have h2 : (WithLp.toLp 2 ((φ (x, t)).space - y'.space), (φ (x, t)).time - y'.time) =
          (x, t) := by
        apply Prod.ext
        · ext i; simp [φ]
        · simp [φ]
      rw [h1, h2]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
  rw [hrew]
  -- Triangle split into spatial shift (Term 1) and time shift (Term 2).
  have hmeas_t1 : Measurable (fun p : EuclideanSpace ℝ (Fin N) × ℝ =>
      ‖heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
        heatResolventHessKernel lam v w (p.1, p.2 - ht)‖ₑ) :=
    (((measurable_heatResolventHessKernel lam v w).comp
        ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))).sub
      ((measurable_heatResolventHessKernel lam v w).comp
        (measurable_fst.prodMk (measurable_snd.sub measurable_const)))).eNorm
  have hmeas_t2 : Measurable (fun p : EuclideanSpace ℝ (Fin N) × ℝ =>
      ‖heatResolventHessKernel lam v w (p.1, p.2 - ht) -
        heatResolventHessKernel lam v w (p.1, p.2)‖ₑ) :=
    (((measurable_heatResolventHessKernel lam v w).comp
        (measurable_fst.prodMk (measurable_snd.sub measurable_const))).sub
      (measurable_heatResolventHessKernel lam v w)).eNorm
  have hS_outer_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖} :=
    (isOpen_lt continuous_const
      (continuous_norm.comp (EuclideanSpace.equiv (Fin N) ℝ).continuous)).measurableSet
  -- Bound Term 1 (spatial shift).
  have hTerm1 : ∫⁻ p in S,
      ‖heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
        heatResolventHessKernel lam v w (p.1, p.2 - ht)‖ₑ ≤
      ENNReal.ofReal (C₃ * Real.sqrt N * Real.sqrt 2) +
        ENNReal.ofReal (2 * C₃₂ * Real.sqrt N * Real.sqrt 2) := by
    rw [← lintegral_indicator hS_meas, Measure.volume_eq_prod,
      lintegral_prod_symm _ (hmeas_t1.indicator hS_meas).aemeasurable]
    have hsplit_t : ∀ t : ℝ,
        (∫⁻ x, S.indicator (fun p =>
          ‖heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
            heatResolventHessKernel lam v w (p.1, p.2 - ht)‖ₑ) (x, t)) ≤
        (Ioi (ht + 2 * r ^ 2)).indicator
          (fun t => ENNReal.ofReal (C₃ * (Real.sqrt N * r) * (t - ht) ^ (-3 / 2 : ℝ))) t +
        (Ioc ht (ht + 2 * r ^ 2)).indicator
          (fun t => ENNReal.ofReal
            (C₃₂ * (Real.sqrt N * r) * r ^ (-2 : ℝ) * (t - ht) ^ (-1 / 2 : ℝ))) t := by
      intro t
      by_cases hgt : ht + 2 * r ^ 2 < t
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hgt),
          Set.indicator_of_notMem (show t ∉ Ioc ht (ht + 2 * r ^ 2) from
            fun h => not_lt_of_ge h.2 hgt), add_zero]
        have hτ : 0 < t - ht := by nlinarith [sq_pos_of_pos hr]
        refine (lintegral_mono fun x => Set.indicator_le_self S _ (x, t)).trans ?_
        exact (lintegral_spatial_shift_large hlam hv hw hC₃ hx hτ).trans
          (ENNReal.ofReal_le_ofReal (by gcongr))
      · by_cases hmid : ht < t
        · have hmem : t ∈ Ioc ht (ht + 2 * r ^ 2) := ⟨hmid, le_of_not_gt hgt⟩
          rw [Set.indicator_of_notMem (show t ∉ Ioi (ht + 2 * r ^ 2) from hgt),
            Set.indicator_of_mem hmem, zero_add]
          have hτ : 0 < t - ht := sub_pos.mpr hmid
          have htabs : |t| ≤ 8 * r ^ 2 := abs_le.mpr ⟨by linarith [hht_bounds.1, sq_nonneg r],
            by linarith [hht_bounds.2, hmem.2, sq_nonneg r]⟩
          have hdom_x : ∀ x : EuclideanSpace ℝ (Fin N),
              S.indicator (fun p =>
                ‖heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
                  heatResolventHessKernel lam v w (p.1, p.2 - ht)‖ₑ) (x, t) ≤
              {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖}.indicator
                (fun x => ‖heatResolventHessKernel lam v w (x - hx, t - ht) -
                  heatResolventHessKernel lam v w (x, t - ht)‖ₑ) x := fun x => by
            by_cases hS : (x, t) ∈ S
            · rw [Set.indicator_of_mem hS,
                Set.indicator_of_mem (show x ∈ {x | 2 * r < ‖WithLp.ofLp x‖} from
                  hS_outer x t htabs hS)]
            · rw [Set.indicator_of_notMem hS]; exact zero_le
          calc ∫⁻ x, S.indicator (fun p =>
                ‖heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
                  heatResolventHessKernel lam v w (p.1, p.2 - ht)‖ₑ) (x, t)
              ≤ ∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
                  ‖heatResolventHessKernel lam v w (x - hx, t - ht) -
                    heatResolventHessKernel lam v w (x, t - ht)‖ₑ := by
                rw [← lintegral_indicator hS_outer_meas]
                exact lintegral_mono hdom_x
            _ ≤ ENNReal.ofReal (C₃₂ * ‖hx‖ * r ^ (-2 : ℝ) * (t - ht) ^ (-1 / 2 : ℝ)) :=
                lintegral_spatial_shift_small hlam hv hw hC₃₂' hr hh_sp hτ
            _ ≤ ENNReal.ofReal
                  (C₃₂ * (Real.sqrt N * r) * r ^ (-2 : ℝ) * (t - ht) ^ (-1 / 2 : ℝ)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have : 0 ≤ C₃₂ * r ^ (-2 : ℝ) * (t - ht) ^ (-1 / 2 : ℝ) := by positivity
                nlinarith
        · have hzero : ∀ x : EuclideanSpace ℝ (Fin N),
              S.indicator (fun p =>
                ‖heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
                  heatResolventHessKernel lam v w (p.1, p.2 - ht)‖ₑ) (x, t) = 0 := fun x => by
            have hle : ¬ 0 < t - ht := by linarith
            by_cases hS : (x, t) ∈ S
            · rw [Set.indicator_of_mem hS]
              simp [heatResolventHessKernel_apply, hle]
            · exact Set.indicator_of_notMem hS _
          simp_rw [hzero, lintegral_zero]
          exact zero_le
    have h1a : ∫⁻ t in Ioi (ht + 2 * r ^ 2),
        ENNReal.ofReal (C₃ * (Real.sqrt N * r) * (t - ht) ^ (-3 / 2 : ℝ)) =
        ENNReal.ofReal (C₃ * Real.sqrt N * Real.sqrt 2) := by
      have hshift : ∫⁻ t in Ioi (ht + 2 * r ^ 2),
          ENNReal.ofReal (C₃ * (Real.sqrt N * r) * (t - ht) ^ (-3 / 2 : ℝ)) =
          ∫⁻ τ in Ioi (2 * r ^ 2),
          ENNReal.ofReal (C₃ * (Real.sqrt N * r) * τ ^ (-3 / 2 : ℝ)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_add_right_eq_self _ ht]
        refine lintegral_congr fun τ => ?_
        by_cases h : 2 * r ^ 2 < τ
        · rw [Set.indicator_of_mem (show τ + ht ∈ Ioi (ht + 2 * r ^ 2) by
              simp only [mem_Ioi]; linarith),
            Set.indicator_of_mem (mem_Ioi.mpr h), add_sub_cancel_right]
        · rw [Set.indicator_of_notMem (show τ + ht ∉ Ioi (ht + 2 * r ^ 2) by
              simp only [mem_Ioi]; linarith),
            Set.indicator_of_notMem (show τ ∉ Ioi (2 * r ^ 2) from h)]
      rw [hshift, lintegral_Ioi_rpow_neg_three_halves (by positivity) (by positivity)]
      congr 1
      have hsq : (2 * r ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt 2 * r)⁻¹ := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg (by positivity),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hr.le]
      rw [hsq]
      field_simp [hr.ne', (Real.sqrt_pos.mpr two_pos).ne']
      rw [Real.sq_sqrt (by norm_num)]; ring
    have h1b : ∫⁻ t in Ioc ht (ht + 2 * r ^ 2),
        ENNReal.ofReal (C₃₂ * (Real.sqrt N * r) * r ^ (-2 : ℝ) * (t - ht) ^ (-1 / 2 : ℝ)) =
        ENNReal.ofReal (2 * C₃₂ * Real.sqrt N * Real.sqrt 2) := by
      have hshift : ∫⁻ t in Ioc ht (ht + 2 * r ^ 2),
          ENNReal.ofReal (C₃₂ * (Real.sqrt N * r) * r ^ (-2 : ℝ) * (t - ht) ^ (-1 / 2 : ℝ)) =
          ∫⁻ τ in Ioc 0 (2 * r ^ 2),
          ENNReal.ofReal (C₃₂ * (Real.sqrt N * r) * r ^ (-2 : ℝ) * τ ^ (-1 / 2 : ℝ)) := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
          ← lintegral_add_right_eq_self _ ht]
        refine lintegral_congr fun τ => ?_
        by_cases h : τ ∈ Ioc 0 (2 * r ^ 2)
        · rw [Set.indicator_of_mem (show τ + ht ∈ Ioc ht (ht + 2 * r ^ 2) from
              ⟨by linarith [h.1], by linarith [h.2]⟩),
            Set.indicator_of_mem h, add_sub_cancel_right]
        · rw [Set.indicator_of_notMem (show τ + ht ∉ Ioc ht (ht + 2 * r ^ 2) from fun h' =>
              h ⟨by linarith [h'.1], by linarith [h'.2]⟩),
            Set.indicator_of_notMem h]
      rw [hshift, lintegral_Ioc_rpow_neg_half (by positivity) (by positivity)]
      congr 1
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr.le,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hr.le, rpow_natCast]
      field_simp [hr.ne']
    calc ∫⁻ t, ∫⁻ x, S.indicator (fun p =>
            ‖heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
              heatResolventHessKernel lam v w (p.1, p.2 - ht)‖ₑ) (x, t)
        ≤ ∫⁻ t, ((Ioi (ht + 2 * r ^ 2)).indicator
            (fun t => ENNReal.ofReal (C₃ * (Real.sqrt N * r) * (t - ht) ^ (-3 / 2 : ℝ))) t +
          (Ioc ht (ht + 2 * r ^ 2)).indicator
            (fun t => ENNReal.ofReal
              (C₃₂ * (Real.sqrt N * r) * r ^ (-2 : ℝ) * (t - ht) ^ (-1 / 2 : ℝ))) t) :=
          lintegral_mono hsplit_t
      _ = (∫⁻ t in Ioi (ht + 2 * r ^ 2),
            ENNReal.ofReal (C₃ * (Real.sqrt N * r) * (t - ht) ^ (-3 / 2 : ℝ))) +
          (∫⁻ t in Ioc ht (ht + 2 * r ^ 2),
            ENNReal.ofReal (C₃₂ * (Real.sqrt N * r) * r ^ (-2 : ℝ) * (t - ht) ^ (-1 / 2 : ℝ))) := by
          rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioi),
            lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioc]
      _ = ENNReal.ofReal (C₃ * Real.sqrt N * Real.sqrt 2) +
            ENNReal.ofReal (2 * C₃₂ * Real.sqrt N * Real.sqrt 2) := by
          rw [h1a, h1b]
  -- Bound Term 2 (time shift).
  have hTerm2 : ∫⁻ p in S,
      ‖heatResolventHessKernel lam v w (p.1, p.2 - ht) -
        heatResolventHessKernel lam v w (p.1, p.2)‖ₑ ≤
      ENNReal.ofReal (2 * (C_sub + C₂)) +
        ENNReal.ofReal ((2 + Real.sqrt 6) * C₂₁) := by
    rw [← lintegral_indicator hS_meas, Measure.volume_eq_prod,
      lintegral_prod_symm _ (hmeas_t2.indicator hS_meas).aemeasurable]
    have hsplit_t : ∀ t : ℝ,
        (∫⁻ x, S.indicator (fun p =>
          ‖heatResolventHessKernel lam v w (p.1, p.2 - ht) -
            heatResolventHessKernel lam v w (p.1, p.2)‖ₑ) (x, t)) ≤
        (Ioi (4 * r ^ 2)).indicator
          (fun t => ENNReal.ofReal (8 * (C_sub + C₂) * r ^ 2 * t ^ (-2 : ℝ))) t +
        ((Ioc 0 (4 * r ^ 2)).indicator
          (fun t => ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * t ^ (-1 / 2 : ℝ))) t +
        (Ioc ht (ht + 6 * r ^ 2)).indicator
          (fun t => ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * (t - ht) ^ (-1 / 2 : ℝ))) t) := by
      intro t
      by_cases hgt : 4 * r ^ 2 < t
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hgt)]
        refine (lintegral_mono fun x => Set.indicator_le_self S _ (x, t)).trans ?_
        exact (lintegral_time_shift_large hlam hv hw hC_sub0.le hC₂0 hC_sub hC₂ hr hht hgt).trans
          le_self_add
      · by_cases hlow : -2 * r ^ 2 < t
        · have htabs : |t| ≤ 8 * r ^ 2 := abs_le.mpr ⟨by linarith [sq_nonneg r],
            by linarith [le_of_not_gt hgt, sq_nonneg r]⟩
          have hdom_x : ∀ x : EuclideanSpace ℝ (Fin N),
              S.indicator (fun p =>
                ‖heatResolventHessKernel lam v w (p.1, p.2 - ht) -
                  heatResolventHessKernel lam v w (p.1, p.2)‖ₑ) (x, t) ≤
              {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖}.indicator
                (fun x => ‖heatResolventHessKernel lam v w (x, t)‖ₑ) x +
              {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖}.indicator
                (fun x => ‖heatResolventHessKernel lam v w (x, t - ht)‖ₑ) x := fun x => by
            by_cases hS : (x, t) ∈ S
            · have hx_out : x ∈ {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖} :=
                hS_outer x t htabs hS
              rw [Set.indicator_of_mem hS, Set.indicator_of_mem hx_out, Set.indicator_of_mem hx_out,
                add_comm]
              exact eNorm_sub_le
            · rw [Set.indicator_of_notMem hS]; exact zero_le
          have hb_t : ∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
              ‖heatResolventHessKernel lam v w (x, t)‖ₑ ≤
              (Ioc 0 (4 * r ^ 2)).indicator
                (fun t => ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * t ^ (-1 / 2 : ℝ))) t := by
            by_cases htpos : 0 < t
            · rw [Set.indicator_of_mem (show t ∈ Ioc 0 (4 * r ^ 2) from ⟨htpos, le_of_not_gt hgt⟩)]
              exact lintegral_time_slice_outer hlam hv hw hC₂₁' hr htpos
            · simp [heatResolventHessKernel_apply, htpos]
          have hb_th : ∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
              ‖heatResolventHessKernel lam v w (x, t - ht)‖ₑ ≤
              (Ioc ht (ht + 6 * r ^ 2)).indicator
                (fun t => ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * (t - ht) ^ (-1 / 2 : ℝ))) t := by
            by_cases hth : 0 < t - ht
            · have hmem : t ∈ Ioc ht (ht + 6 * r ^ 2) :=
                ⟨by linarith, by linarith [le_of_not_gt hgt, hht_bounds.1]⟩
              rw [Set.indicator_of_mem hmem]
              exact lintegral_time_slice_outer hlam hv hw hC₂₁' hr hth
            · simp [heatResolventHessKernel_apply, hth]
          calc ∫⁻ x, S.indicator (fun p =>
                ‖heatResolventHessKernel lam v w (p.1, p.2 - ht) -
                  heatResolventHessKernel lam v w (p.1, p.2)‖ₑ) (x, t)
              ≤ (∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
                  ‖heatResolventHessKernel lam v w (x, t)‖ₑ) +
                (∫⁻ x in {x : EuclideanSpace ℝ (Fin N) | 2 * r < ‖WithLp.ofLp x‖},
                  ‖heatResolventHessKernel lam v w (x, t - ht)‖ₑ) := by
                rw [← lintegral_indicator hS_outer_meas, ← lintegral_indicator hS_outer_meas,
                  ← lintegral_add_left]
                · exact lintegral_mono hdom_x
                · exact ((measurable_heatResolventHessKernel lam v w).comp
                    (measurable_id.prodMk measurable_const)).eNorm.indicator hS_outer_meas
            _ ≤ (Ioc 0 (4 * r ^ 2)).indicator
                  (fun t => ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * t ^ (-1 / 2 : ℝ))) t +
                (Ioc ht (ht + 6 * r ^ 2)).indicator
                  (fun t => ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * (t - ht) ^ (-1 / 2 : ℝ))) t :=
                add_le_add hb_t hb_th
            _ ≤ _ := le_add_self
        · have hzero : ∀ x : EuclideanSpace ℝ (Fin N),
              S.indicator (fun p =>
                ‖heatResolventHessKernel lam v w (p.1, p.2 - ht) -
                  heatResolventHessKernel lam v w (p.1, p.2)‖ₑ) (x, t) = 0 := fun x => by
            have h1 : ¬ 0 < t := by linarith [sq_nonneg r]
            have h2 : ¬ 0 < t - ht := by linarith [hht_bounds.1]
            by_cases hS : (x, t) ∈ S
            · rw [Set.indicator_of_mem hS]
              simp [heatResolventHessKernel_apply, h1, h2]
            · exact Set.indicator_of_notMem hS _
          simp_rw [hzero, lintegral_zero]
          exact zero_le
    have h2a : ∫⁻ t in Ioi (4 * r ^ 2),
        ENNReal.ofReal (8 * (C_sub + C₂) * r ^ 2 * t ^ (-2 : ℝ)) =
        ENNReal.ofReal (2 * (C_sub + C₂)) := by
      rw [lintegral_Ioi_rpow_neg_two (by positivity) (by positivity)]
      congr 1; field_simp [hr.ne']; ring
    have h2b1 : ∫⁻ t in Ioc 0 (4 * r ^ 2),
        ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * t ^ (-1 / 2 : ℝ)) =
        ENNReal.ofReal (2 * C₂₁) := by
      rw [lintegral_Ioc_rpow_neg_half (by positivity) (by positivity)]
      congr 1
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr.le,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      field_simp [hr.ne']
    have h2b2 : ∫⁻ t in Ioc ht (ht + 6 * r ^ 2),
        ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * (t - ht) ^ (-1 / 2 : ℝ)) =
        ENNReal.ofReal (Real.sqrt 6 * C₂₁) := by
      have hshift : ∫⁻ t in Ioc ht (ht + 6 * r ^ 2),
          ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * (t - ht) ^ (-1 / 2 : ℝ)) =
          ∫⁻ τ in Ioc 0 (6 * r ^ 2),
          ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * τ ^ (-1 / 2 : ℝ)) := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
          ← lintegral_add_right_eq_self _ ht]
        refine lintegral_congr fun τ => ?_
        by_cases h : τ ∈ Ioc 0 (6 * r ^ 2)
        · rw [Set.indicator_of_mem (show τ + ht ∈ Ioc ht (ht + 6 * r ^ 2) from
              ⟨by linarith [h.1], by linarith [h.2]⟩),
            Set.indicator_of_mem h, add_sub_cancel_right]
        · rw [Set.indicator_of_notMem (show τ + ht ∉ Ioc ht (ht + 6 * r ^ 2) from fun h' =>
              h ⟨by linarith [h'.1], by linarith [h'.2]⟩),
            Set.indicator_of_notMem h]
      rw [hshift, lintegral_Ioc_rpow_neg_half (by positivity) (by positivity)]
      congr 1
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr.le]
      field_simp [hr.ne']
    calc ∫⁻ t, ∫⁻ x, S.indicator (fun p =>
            ‖heatResolventHessKernel lam v w (p.1, p.2 - ht) -
              heatResolventHessKernel lam v w (p.1, p.2)‖ₑ) (x, t)
        ≤ ∫⁻ t, ((Ioi (4 * r ^ 2)).indicator
            (fun t => ENNReal.ofReal (8 * (C_sub + C₂) * r ^ 2 * t ^ (-2 : ℝ))) t +
          ((Ioc 0 (4 * r ^ 2)).indicator
            (fun t => ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * t ^ (-1 / 2 : ℝ))) t +
          (Ioc ht (ht + 6 * r ^ 2)).indicator
            (fun t => ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * (t - ht) ^ (-1 / 2 : ℝ))) t)) :=
          lintegral_mono hsplit_t
      _ = (∫⁻ t in Ioi (4 * r ^ 2),
            ENNReal.ofReal (8 * (C_sub + C₂) * r ^ 2 * t ^ (-2 : ℝ))) +
          ((∫⁻ t in Ioc 0 (4 * r ^ 2),
            ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * t ^ (-1 / 2 : ℝ))) +
          (∫⁻ t in Ioc ht (ht + 6 * r ^ 2),
            ENNReal.ofReal (C₂₁ * (2 * r)⁻¹ * (t - ht) ^ (-1 / 2 : ℝ)))) := by
          rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioi),
            lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioc),
            lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioc,
            lintegral_indicator measurableSet_Ioc]
      _ = ENNReal.ofReal (2 * (C_sub + C₂)) +
            (ENNReal.ofReal (2 * C₂₁) + ENNReal.ofReal (Real.sqrt 6 * C₂₁)) := by
          rw [h2a, h2b1, h2b2]
      _ = ENNReal.ofReal (2 * (C_sub + C₂)) + ENNReal.ofReal ((2 + Real.sqrt 6) * C₂₁) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  calc ∫⁻ p in S,
          ‖heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
            heatResolventHessKernel lam v w (p.1, p.2)‖ₑ
      ≤ (∫⁻ p in S,
          ‖heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
            heatResolventHessKernel lam v w (p.1, p.2 - ht)‖ₑ) +
        (∫⁻ p in S,
          ‖heatResolventHessKernel lam v w (p.1, p.2 - ht) -
            heatResolventHessKernel lam v w (p.1, p.2)‖ₑ) := by
        rw [← lintegral_add_left hmeas_t1]
        refine lintegral_mono fun p => ?_
        simpa [sub_add_sub_cancel] using
          eNorm_add_le
            (heatResolventHessKernel lam v w (p.1 - hx, p.2 - ht) -
              heatResolventHessKernel lam v w (p.1, p.2 - ht))
            (heatResolventHessKernel lam v w (p.1, p.2 - ht) -
              heatResolventHessKernel lam v w (p.1, p.2))
    _ ≤ (ENNReal.ofReal (C₃ * Real.sqrt N * Real.sqrt 2) +
          ENNReal.ofReal (2 * C₃₂ * Real.sqrt N * Real.sqrt 2)) +
        (ENNReal.ofReal (2 * (C_sub + C₂)) +
          ENNReal.ofReal ((2 + Real.sqrt 6) * C₂₁)) :=
        add_le_add hTerm1 hTerm2
    _ = ENNReal.ofReal B_real := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; simp only [B_real]; ring

/-- Uniform pointwise bound on `heatResolventHessKernel` away from the parabolic origin:
if `d_P(z, 0) ≥ δ > 0`, then `|K_{v,w,λ}(z)| ≤ M(N, v, w, δ)`. -/
theorem exists_bound_heatResolventHessKernel_off_origin (N : ℕ) :
    ∃ C > 0, ∀ {lam : ℝ}, 0 < lam → ∀ (v w : EuclideanSpace ℝ (Fin N)) {δ : ℝ}, 0 < δ →
      ∀ (x : EuclideanSpace ℝ (Fin N)) (t : ℝ),
        δ ≤ max ‖WithLp.ofLp x‖ (Real.sqrt (|t| / 2)) →
        ‖heatResolventHessKernel lam v w (x, t)‖ ≤
          C * ‖v‖ * ‖w‖ * (δ ^ (-((N : ℝ) + 2)) + (2 * δ ^ 2) ^ (-((N : ℝ) + 2) / 2)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := EuclideanSpace ℝ (Fin N)) 2
      (α := (N : ℝ) + 2) (by positivity)
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel
      (E := EuclideanSpace ℝ (Fin N)) 2
  set C := max (C₁ * (16 * π) ^ (-(N : ℝ) / 2)) (C₂ * (8 * π) ^ (-(N : ℝ) / 2))
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun {lam} hlam v w {δ} hδ x t hdist => ?_⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by
    simp
  by_cases ht : 0 < t
  · simp only [heatResolventHessKernel_apply, ht, ↓reduceIte, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle_vw : ‖iteratedFDeriv ℝ 2 (heatKernel t) x ![v, w]‖ ≤
        ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ * (‖v‖ * ‖w‖) := by
      have := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 (heatKernel t) x) ![v, w]
      simpa [Fin.prod_univ_two] using this
    have hexp : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hstep1 : Real.exp (-lam * t) * ‖iteratedFDeriv ℝ 2 (heatKernel t) x ![v, w]‖ ≤
        ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ * (‖v‖ * ‖w‖) :=
      (mul_le_of_le_one_left (norm_nonneg _) hexp).trans hle_vw
    refine hstep1.trans ?_
    rcases le_max_iff.mp hdist with hx_big | ht_big
    · have hx_ge : δ ≤ ‖x‖ := hx_big.trans (pi_norm_ofLp_le x)
      have hK4 := heatKernel_le (E := EuclideanSpace ℝ (Fin N)) (by positivity : 0 < 4 * t) x
      rw [hfin] at hK4
      have hmul := hC₁ t ht x
      have hpow_cancel : t ^ (((N : ℝ) + 2 - (2 : ℕ)) / 2) *
          (4 * π * (4 * t)) ^ (-(N : ℝ) / 2) = (16 * π) ^ (-(N : ℝ) / 2) := by
        rw [show ((N : ℝ) + 2 - (2 : ℕ)) / 2 = (N : ℝ) / 2 by norm_num,
          show 4 * π * (4 * t) = (16 * π) * t by ring,
          mul_rpow (by positivity) ht.le, mul_left_comm, ← rpow_add ht]
        have : (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 := by ring
        rw [this, rpow_zero, mul_one]
      have hprod : ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ * ‖x‖ ^ ((N : ℝ) + 2) ≤
          C₁ * (16 * π) ^ (-(N : ℝ) / 2) := by
        calc ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ * ‖x‖ ^ ((N : ℝ) + 2)
            ≤ C₁ * t ^ (((N : ℝ) + 2 - (2 : ℕ)) / 2) * heatKernel (4 * t) x := hmul
          _ ≤ C₁ * t ^ (((N : ℝ) + 2 - (2 : ℕ)) / 2) *
                (4 * π * (4 * t)) ^ (-(N : ℝ) / 2) := by gcongr
          _ = C₁ * (16 * π) ^ (-(N : ℝ) / 2) := by rw [mul_assoc, hpow_cancel]
      have hD2 : ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ ≤ C * δ ^ (-((N : ℝ) + 2)) := by
        have hδ_pow : δ ^ ((N : ℝ) + 2) ≤ ‖x‖ ^ ((N : ℝ) + 2) :=
          rpow_le_rpow hδ.le hx_ge (by positivity)
        have h1 : ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ * δ ^ ((N : ℝ) + 2) ≤
            C * 1 := by
          calc ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ * δ ^ ((N : ℝ) + 2)
              ≤ ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ * ‖x‖ ^ ((N : ℝ) + 2) := by gcongr
            _ ≤ C₁ * (16 * π) ^ (-(N : ℝ) / 2) := hprod
            _ ≤ C * 1 := by rw [mul_one]; exact le_max_left _ _
        rw [rpow_neg hδ.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        linarith
      calc ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ * (‖v‖ * ‖w‖)
          ≤ (C * δ ^ (-((N : ℝ) + 2))) * (‖v‖ * ‖w‖) := by gcongr
        _ ≤ C * (δ ^ (-((N : ℝ) + 2)) + (2 * δ ^ 2) ^ (-((N : ℝ) + 2) / 2)) * (‖v‖ * ‖w‖) := by
            gcongr; exact le_add_of_nonneg_right (by positivity)
        _ = C * ‖v‖ * ‖w‖ * (δ ^ (-((N : ℝ) + 2)) + (2 * δ ^ 2) ^ (-((N : ℝ) + 2) / 2)) := by
            ring
    · have ht_ge : 2 * δ ^ 2 ≤ t := by
        have h1 : δ ^ 2 ≤ |t| / 2 := by
          have := (Real.le_sqrt hδ.le (by positivity)).mp ht_big
          exact this
        rw [abs_of_pos ht] at h1
        linarith
      have hK2 := heatKernel_le (E := EuclideanSpace ℝ (Fin N)) (by positivity : 0 < 2 * t) x
      rw [hfin] at hK2
      have hpow_comb : t ^ (-((2 : ℕ) : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(N : ℝ) / 2) =
          (8 * π) ^ (-(N : ℝ) / 2) * t ^ (-((N : ℝ) + 2) / 2) := by
        rw [show 4 * π * (2 * t) = (8 * π) * t by ring, mul_rpow (by positivity) ht.le,
          mul_left_comm, ← rpow_add ht]
        congr 2; norm_num; ring
      have hD2 : ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ ≤
          C * (2 * δ ^ 2) ^ (-((N : ℝ) + 2) / 2) := by
        have hexp_nonpos : -((N : ℝ) + 2) / 2 ≤ 0 := by
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          linarith
        calc ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖
            ≤ C₂ * t ^ (-((2 : ℕ) : ℝ) / 2) * heatKernel (2 * t) x := hC₂ t ht x
          _ ≤ C₂ * t ^ (-((2 : ℕ) : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(N : ℝ) / 2) := by gcongr
          _ = C₂ * (8 * π) ^ (-(N : ℝ) / 2) * t ^ (-((N : ℝ) + 2) / 2) := by
              rw [mul_assoc, hpow_comb, mul_assoc]
          _ ≤ C * t ^ (-((N : ℝ) + 2) / 2) := by
              gcongr; exact le_max_right _ _
          _ ≤ C * (2 * δ ^ 2) ^ (-((N : ℝ) + 2) / 2) :=
              mul_le_mul_of_nonneg_left
                (rpow_le_rpow_of_nonpos (by positivity) ht_ge hexp_nonpos) hC.le
      calc ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ * (‖v‖ * ‖w‖)
          ≤ (C * (2 * δ ^ 2) ^ (-((N : ℝ) + 2) / 2)) * (‖v‖ * ‖w‖) := by gcongr
        _ ≤ C * (δ ^ (-((N : ℝ) + 2)) + (2 * δ ^ 2) ^ (-((N : ℝ) + 2) / 2)) * (‖v‖ * ‖w‖) := by
            gcongr; exact le_add_of_nonneg_left (by positivity)
        _ = C * ‖v‖ * ‖w‖ * (δ ^ (-((N : ℝ) + 2)) + (2 * δ ^ 2) ^ (-((N : ℝ) + 2) / 2)) := by
            ring
  · simp only [heatResolventHessKernel_apply, ht, ↓reduceIte, norm_zero]
    positivity

end ParabolicHormander


end TauCeti.PDE
