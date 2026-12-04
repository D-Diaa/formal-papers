module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricCutoff
public import PaperLib.Analysis.UpperHalfSpaceCarleson.Campanato

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Caloric Interior Bounds, Parabolic Scaling, Bloch Equivalence, and Thermic Besov Spaces

This module builds on `PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricCutoff` to establish:

1. **Interior spatial-gradient and time-derivative bounds** (`\label{lem:uhc-caloric-interior}`(i)):
   pointwise `|∇_x u(x₀, t₀)|` and `|∂_t u(x₀, t₀)|` estimates on `T^{α, 2}` and `𝒯^{α, 2}`.
2. **Exact parabolic scaling and monotonicity** (`\label{lem:uhc-caloric-interior}`(ii)–(iii)):
   scaling covariance of `T^{α, 2}`, exact invariance of `𝒯^{α, 2}` and `CB`, and monotonicity
   `𝒯^{γ, 2} ⊆ 𝒯^{α, 2}` for `γ ≤ α`.
3. **Unconditional caloric Bloch equivalence** (`\label{thm:uhc-caloric-trace}`(iii)):
   `𝒯^{β, 2}(E × (0, ∞)) = CB(E × (0, ∞))` with equivalent seminorms for every `β > 0`.
4. **Thermic Besov `Ḃ^{-1, ∞}_∞` characterization and inclusion chain**
   (`\label{thm:uhc-thermic-besov}`(ii), (iv)):
   equivalence `‖f‖_{n + 2α, -1, ∞} ~ ‖f‖_{Ḃ^{-1, ∞}_∞}` for `α > 0` (when `heatExtension f` is
   caloric on `E × (0, ∞)`) and monotonicity `heatCarlesonInitialSeminorm_mono`.

## Main declarations

* `MeasureTheory.caloric_grad_interior_l2_bound`,
  `MeasureTheory.norm_spatialGrad_le_caloricCarlesonSeminorm`,
  `MeasureTheory.caloric_timeDeriv_bound`,
  `MeasureTheory.caloric_scaled_grad_bound`,
  `MeasureTheory.norm_spatialGrad_le_scaledCaloricCarlesonSeminorm`.
* `MeasureTheory.caloricBlochSeminorm_parabolicRescale`,
  `MeasureTheory.caloricCarlesonSeminorm_parabolicRescale`,
  `MeasureTheory.scaledCaloricCarlesonSeminorm_parabolicRescale`,
  `MeasureTheory.scaledCaloricCarlesonSeminorm_mono`.
* `MeasureTheory.scaledCaloricCarlesonSeminorm_le_of_caloricBlochSeminorm`,
  `MeasureTheory.caloricBlochSeminorm_le_of_scaledCaloricCarlesonSeminorm`,
  `MeasureTheory.memScaledCaloricCarleson_iff_memCaloricBloch`.
* `MeasureTheory.heatCarlesonInitialSeminorm_le_homBesovNegOneInftySeminorm`,
  `MeasureTheory.homBesovNegOneInftySeminorm_le_heatCarlesonInitialSeminorm_top`,
  `MeasureTheory.memHeatCarlesonInitial_top_iff_memHomBesovNegOneInfty`,
  `MeasureTheory.heatCarlesonInitialSeminorm_mono`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 0. Shared Real / `ℝ≥0∞` Algebra Helpers -/

section Helpers

private lemma ennreal_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have hr := ENNReal.rpow_le_rpow h (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul] at hr
  simpa [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using hr

private lemma ennreal_eq_of_sq_eq {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b :=
  le_antisymm (ennreal_le_of_sq_le h.le) (ennreal_le_of_sq_le h.ge)

private lemma ennreal_le_mul_of_sq_le {c : ℝ} (hc : 0 ≤ c) {a b : ℝ≥0∞}
    (h : a ^ 2 ≤ ENNReal.ofReal c * b ^ 2) : a ≤ ENNReal.ofReal (Real.sqrt c) * b := by
  have hr := ENNReal.rpow_le_rpow h (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg hc (by positivity), ← Real.sqrt_eq_rpow] at hr
  simpa [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using hr

private lemma half_sqrt_rpow_neg {t₀ : ℝ} (ht₀ : 0 < t₀) (p : ℝ) :
    (Real.sqrt t₀ / 2) ^ (-p) = (2 : ℝ) ^ p * t₀ ^ (-(p / 2)) := by
  rw [Real.div_rpow (Real.sqrt_nonneg t₀) zero_le_two, Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht₀.le, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
  congr 2; ring

private lemma cylinder_weight_one_le (α : ℝ) {t₀ s : ℝ} (ht₀ : 0 < t₀)
    (hs : s ∈ Ioo (t₀ - (Real.sqrt t₀ / 2) ^ 2) t₀) :
    (1 : ℝ) ≤ max ((3 / 4 : ℝ) ^ (-α)) 1 * t₀ ^ (-α) * s ^ α := by
  have hρsq : (Real.sqrt t₀ / 2) ^ 2 = t₀ / 4 := by rw [div_pow, Real.sq_sqrt ht₀.le]; norm_num
  have hs_lo : (3 / 4 : ℝ) * t₀ < s := by linarith [hs.1, hρsq]
  have hs_pos : 0 < s := by linarith
  have hratio : (s / t₀) ^ (-α) ≤ max ((3 / 4 : ℝ) ^ (-α)) 1 := by
    rcases le_or_gt 0 α with hα | hα
    · exact (Real.rpow_le_rpow_of_nonpos (by positivity)
        ((le_div_iff₀ ht₀).mpr hs_lo.le) (by linarith)).trans (le_max_left _ _)
    · exact (Real.rpow_le_one (by positivity) ((div_le_one ht₀).mpr hs.2.le)
        (by linarith)).trans (le_max_right _ _)
  have hprod : (s / t₀) ^ (-α) * (t₀ ^ (-α) * s ^ α) = 1 := by
    rw [Real.div_rpow hs_pos.le ht₀.le, div_eq_mul_inv, ← Real.rpow_neg ht₀.le, neg_neg]
    calc s ^ (-α) * t₀ ^ α * (t₀ ^ (-α) * s ^ α)
      _ = (s ^ (-α) * s ^ α) * (t₀ ^ α * t₀ ^ (-α)) := by ring
      _ = 1 := by rw [← Real.rpow_add hs_pos, ← Real.rpow_add ht₀, neg_add_cancel,
          add_neg_cancel, Real.rpow_zero, Real.rpow_zero, one_mul]
  calc (1 : ℝ) = (s / t₀) ^ (-α) * (t₀ ^ (-α) * s ^ α) := hprod.symm
    _ ≤ max ((3 / 4 : ℝ) ^ (-α)) 1 * (t₀ ^ (-α) * s ^ α) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by ring

private lemma rpow_mono_weight {γ α n r t : ℝ} (hγα : γ ≤ α) (hr : 0 < r)
    (ht : t ∈ Ioo (0 : ℝ) (r ^ 2)) :
    r ^ (-(2 * α + n)) * t ^ α ≤ r ^ (-(2 * γ + n)) * t ^ γ := by
  have hrat : (t / r ^ 2) ^ (α - γ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg ht.1.le (sq_nonneg r))
      ((div_le_one (sq_pos_of_pos hr)).mpr ht.2.le) (sub_nonneg.mpr hγα)
  have hwt : r ^ (-(2 * α + n)) * t ^ α =
      (t / r ^ 2) ^ (α - γ) * (r ^ (-(2 * γ + n)) * t ^ γ) := by
    rw [Real.div_rpow ht.1.le (sq_nonneg r), div_eq_mul_inv, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
    calc r ^ (-(2 * α + n)) * t ^ α
      _ = (r ^ (-(((2 : ℕ) : ℝ) * (α - γ))) * r ^ (-(2 * γ + n))) * (t ^ (α - γ) * t ^ γ) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add ht.1]; congr 2 <;> push_cast <;> ring
      _ = _ := by ring
  rw [hwt]
  exact (mul_le_mul_of_nonneg_right hrat
    (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg ht.1.le _))).trans_eq (one_mul _)

private lemma lintegral_Ioo_rpow_sub_one {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (t ^ (β - 1)) =
      ENNReal.ofReal (r ^ (2 * β) / β) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1)) (Ioo 0 (r ^ 2)) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r ^ 2) (by linarith)).1.mono_set
      Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sq_nonneg r),
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero, sub_add_cancel,
    ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, show ((2 : ℕ) : ℝ) * β = 2 * β by norm_num]

private lemma ofReal_box_cancel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (x₀ : E) (S : ℝ≥0∞) :
    ENNReal.ofReal (r ^ (-(2 * β + (finrank ℝ E : ℝ)))) *
        (S * ENNReal.ofReal (r ^ (2 * β) / β) * volume (ball x₀ r)) =
      ENNReal.ofReal (volume.real (ball (0 : E) 1) / β) * S := by
  set n : ℝ := (finrank ℝ E : ℝ); set ω : ℝ := volume.real (ball (0 : E) 1)
  rw [Measure.addHaar_ball_of_pos volume x₀ hr,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
    ← measureReal_def, ← Real.rpow_natCast r,
    show ENNReal.ofReal (r ^ (-(2 * β + n))) *
        (S * ENNReal.ofReal (r ^ (2 * β) / β) * (ENNReal.ofReal (r ^ n) * ENNReal.ofReal ω)) =
      (ENNReal.ofReal (r ^ (-(2 * β + n))) * ENNReal.ofReal (r ^ n) *
        ENNReal.ofReal (r ^ (2 * β) / β) * ENNReal.ofReal ω) * S by ring]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpow : r ^ (-(2 * β + n)) * r ^ n * r ^ (2 * β) = 1 := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr,
      show -(2 * β + n) + n + 2 * β = 0 by ring, Real.rpow_zero]
  field_simp [hβ.ne']; rw [hpow, one_mul]

private lemma ofReal_sq_mul_rpow_le_of_sqrt_bound {a t β : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    {S : ℝ≥0∞} (h : ENNReal.ofReal (Real.sqrt t * Real.sqrt a) ≤ S) :
    ENNReal.ofReal (a * t ^ β) ≤ S ^ 2 * ENNReal.ofReal (t ^ (β - 1)) := by
  have h1 := pow_le_pow_left' h 2
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt ha] at h1
  have ht1 : t ^ (β - 1) * t = t ^ β := by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
  rw [show a * t ^ β = (t * a) * t ^ (β - 1) by rw [← ht1]; ring,
    ENNReal.ofReal_mul (mul_nonneg ht.le ha)]
  exact mul_le_mul_left h1 _

private lemma lintegral_weighted_box_to_real {M n α t₀ W : ℝ} (ht₀ : 0 < t₀)
    (hW : 0 ≤ W) {I S : ℝ≥0∞} (hS : S ≠ ⊤)
    (hlint : ENNReal.ofReal M ≤ ENNReal.ofReal (W * t₀ ^ (-α)) * I)
    (hcar : ENNReal.ofReal (Real.sqrt t₀ ^ (-(2 * α + n))) * I ≤ S ^ 2) :
    M ≤ W * t₀ ^ (n / 2) * S.toReal ^ 2 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht₀.le,
    show (1 / 2 : ℝ) * -(2 * α + n) = -(α + n / 2) by ring] at hcar
  have hcoef : ENNReal.ofReal (W * t₀ ^ (-α)) =
      ENNReal.ofReal (W * t₀ ^ (n / 2)) * ENNReal.ofReal (t₀ ^ (-(α + n / 2))) := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add ht₀]; congr 3; ring
  have h1 : ENNReal.ofReal M ≤ ENNReal.ofReal (W * t₀ ^ (n / 2)) * S ^ 2 :=
    hlint.trans (by rw [hcoef, mul_assoc]; exact mul_le_mul_right hcar _)
  rw [← ENNReal.ofReal_toReal (ENNReal.pow_ne_top hS), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.toReal_pow] at h1
  exact h1

private lemma sqrt_mul_le_of_cylinder_weighted {val C₀ n t₀ W M S : ℝ}
    (hC₀ : 0 < C₀) (ht₀ : 0 < t₀) (hW : 0 ≤ W) (hS : 0 ≤ S)
    (h1 : val ≤ C₀ * (Real.sqrt t₀ / 2) ^ (-(n + 2)) * M)
    (hM : M ≤ W * t₀ ^ (n / 2) * S ^ 2) :
    Real.sqrt t₀ * Real.sqrt val ≤ Real.sqrt (C₀ * (2 : ℝ) ^ (n + 2) * W) * S := by
  have hsq : t₀ * val ≤ (C₀ * (2 : ℝ) ^ (n + 2) * W) * S ^ 2 := by
    calc t₀ * val
      _ ≤ t₀ * (C₀ * ((2 : ℝ) ^ (n + 2) * t₀ ^ (-((n + 2) / 2))) * (W * t₀ ^ (n / 2) * S ^ 2)) := by
          rw [← half_sqrt_rpow_neg ht₀ (n + 2)]
          exact mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hM (by positivity))) ht₀.le
      _ = (C₀ * (2 : ℝ) ^ (n + 2) * W) *
            (t₀ ^ (1 : ℝ) * t₀ ^ (-((n + 2) / 2)) * t₀ ^ (n / 2)) * S ^ 2 := by
          rw [Real.rpow_one]; ring
      _ = _ := by
          rw [← Real.rpow_add ht₀, ← Real.rpow_add ht₀,
            show (1 : ℝ) + -((n + 2) / 2) + n / 2 = 0 by ring, Real.rpow_zero, mul_one]
  rw [← Real.sqrt_mul ht₀.le]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hS])

end Helpers

/-! ### 1. Interior Gradient and Time-Derivative Bounds on `T^{α, 2}` and `𝒯^{α, 2}`
(`lem:uhc-caloric-interior`(i)) -/

section CarlesonInteriorBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma contDiff_spatial_of_caloric {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ 2 (fun y : E ↦ u y t) :=
  hu.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < t from ht

private lemma isCaloricOnUpperHalfSpace_comp_add_left {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) (a : E) :
    IsCaloricOnUpperHalfSpace (fun x t ↦ u (x + a) t) := by
  have heq : toUpperHalfSpace (fun x t ↦ u (x + a) t) =
      fun z ↦ toUpperHalfSpace u (z + WithLp.toLp 2 (a, (0 : ℝ))) := by
    ext z; simp [toUpperHalfSpace_apply]
  refine ⟨?_, fun x t ht ↦ ?_⟩
  · rw [heq]
    exact hu.1.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz ↦
      show 0 < z.snd + 0 by linarith [show 0 < z.snd from hz]
  · rw [TauCeti.laplacian_comp_add_right (fun y ↦ u y t) a]; exact hu.2 (x + a) ht

private lemma isCaloricOnUpperHalfSpace_diffQuot {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) {h : ℝ} (v : E) :
    IsCaloricOnUpperHalfSpace (fun x t ↦ h⁻¹ * (u (x + h • v) t - u x t)) :=
  ((isCaloricOnUpperHalfSpace_comp_add_left hu (h • v)).sub hu).const_mul h⁻¹

private lemma continuousOn_spatialGradNormSq_of_caloric {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) {t_lo t_hi : ℝ} (hlo : 0 < t_lo) (x₀ : E) (R : ℝ) :
    ContinuousOn (fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2)
      (closedBall x₀ R ×ˢ Icc t_lo t_hi) := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hsub : MapsTo (fun p : E × ℝ ↦ WithLp.toLp 2 (p.1, p.2))
      (closedBall x₀ R ×ˢ Icc t_lo t_hi) (upperHalfSpaceSet E) := fun p hp ↦
    show 0 < p.2 by linarith [hp.2.1]
  have hfd_c : ContinuousOn (fun p : E × ℝ ↦
      ‖(fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (p.1, p.2))).comp jx‖ ^ 2)
      (closedBall x₀ R ×ˢ Icc t_lo t_hi) :=
    (((((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx).continuous).comp_continuousOn
      ((hu.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn hsub)).norm).pow 2
  refine hfd_c.congr fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (p.1, p.2)) :=
    (hu.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds (hsub hp))).differentiableAt
      (by norm_num)
  have hslice : HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (y, p.2)) jx p.1 := by
    have h1 := (jx.hasFDerivAt (x := p.1)).fun_add
      (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), p.2)) p.1)
    have hf : (fun y : E ↦ jx y + WithLp.toLp 2 ((0 : E), p.2)) =
        fun y ↦ WithLp.toLp 2 (y, p.2) := funext fun y ↦ by
      apply (WithLp.equiv 2 (E × ℝ)).injective; ext <;> simp [jx]
    rw [hf] at h1; simpa using h1
  rw [spatialGradNormSq_def]
  have hcomp_eq : fderiv ℝ (fun y ↦ u y p.2) p.1 =
      (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (p.1, p.2))).comp jx := by
    simpa only [Function.comp_def, toUpperHalfSpace_apply, WithLp.toLp_fst, WithLp.toLp_snd] using
      (hd.hasFDerivAt.comp p.1 hslice).fderiv
  rw [hcomp_eq]

variable [MeasurableSpace E] [BorelSpace E]

private lemma sq_integral_Ioo_le {f : ℝ → ℝ} {h : ℝ} (hh0 : 0 < h) (hf : Continuous f) :
    |∫ r in Ioo (0 : ℝ) h, f r| ^ 2 ≤ h * ∫ r in Ioo (0 : ℝ) h, |f r| ^ 2 := by
  have hg1 : IntegrableOn (fun r ↦ |f r|) (Ioo 0 h) volume :=
    (hf.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hg2 : IntegrableOn (fun r ↦ |f r| ^ 2) (Ioo 0 h) volume :=
    ((hf.abs.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  set I1 := ∫ r in Ioo 0 h, |f r|; set I2 := ∫ r in Ioo 0 h, |f r| ^ 2
  have habs : |∫ r in Ioo 0 h, f r| ≤ I1 := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := f)
      (μ := volume.restrict (Ioo 0 h))
  have h0 : 0 ≤ ∫ r in Ioo 0 h, (|f r| - I1 / h) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have h1 := integral_add (hg2.sub (hg1.const_mul (2 * (I1 / h))))
    (integrableOn_const (C := (I1 / h) ^ 2) measure_Ioo_lt_top.ne)
  have h2 := integral_sub hg2 (hg1.const_mul (2 * (I1 / h)))
  rw [show (fun r ↦ (|f r| - I1 / h) ^ 2) = fun r ↦
    (|f r| ^ 2 - (2 * (I1 / h)) * |f r|) + (I1 / h) ^ 2 from funext fun _ ↦ by ring] at h0
  simp only [Pi.sub_apply] at h1 h2
  rw [h1, h2, integral_const_mul, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le hh0.le, sub_zero] at h0
  change 0 ≤ I2 - 2 * (I1 / h) * I1 + h * (I1 / h) ^ 2 at h0
  have hEq : I2 - 2 * (I1 / h) * I1 + h * (I1 / h) ^ 2 = I2 - I1 ^ 2 / h := by
    field_simp [hh0.ne']; ring
  rw [hEq] at h0
  exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
    (by rw [mul_comm, ← div_le_iff₀ hh0]; linarith)

private lemma diffQuot_cylinder_l2_le {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    (x₀ : E) {t₀ ρ : ℝ} (hρt₀ : ρ ^ 2 < t₀) {v : E} (hv : ‖v‖ = 1)
    {h : ℝ} (hh0 : 0 < h) (hhρ : h ≤ ρ) :
    ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ ρ,
        |h⁻¹ * (u (y + h • v) s - u y s)| ^ 2 ≤
      ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ (2 * ρ), spatialGradNormSq u y s := by
  have hlo : 0 < t₀ - ρ ^ 2 := sub_pos.mpr hρt₀
  have hsg_int : IntegrableOn (fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2)
      (ball x₀ (2 * ρ) ×ˢ Ioo (t₀ - ρ ^ 2) t₀) (volume.prod volume) :=
    ((continuousOn_spatialGradNormSq_of_caloric hu hlo x₀ (2 * ρ)).integrableOn_compact
      ((isCompact_closedBall x₀ (2 * ρ)).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  have hdq_int : IntegrableOn (fun p : E × ℝ ↦ |h⁻¹ * (u (p.1 + h • v) p.2 - u p.1 p.2)| ^ 2)
      (ball x₀ ρ ×ˢ Ioo (t₀ - ρ ^ 2) t₀) (volume.prod volume) :=
    ((((((isCaloricOnUpperHalfSpace_diffQuot hu (h := h) v).1.continuousOn.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
      fun (p : E × ℝ) hp ↦ show 0 < p.2 by linarith [hp.2.1]).abs).pow 2).integrableOn_compact
      ((isCompact_closedBall x₀ ρ).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioo_subset_Icc_self))
  have hslice_le (s : ℝ) (hs : s ∈ Ioo (t₀ - ρ ^ 2) t₀) :
      ∫ y in ball x₀ ρ, |h⁻¹ * (u (y + h • v) s - u y s)| ^ 2 ≤
        ∫ y in ball x₀ (2 * ρ), spatialGradNormSq u y s := by
    have hu_cd := contDiff_spatial_of_caloric hu (t := s) (by linarith [hs.1])
    have hsg_c : Continuous (fun y : E ↦ spatialGradNormSq u y s) :=
      (hu_cd.continuous_fderiv (by norm_num)).norm.pow 2
    have hpt (y : E) : |h⁻¹ * (u (y + h • v) s - u y s)| ^ 2 ≤
        h⁻¹ * ∫ r in Ioo (0 : ℝ) h, spatialGradNormSq u (y + r • v) s := by
      have hderiv (r : ℝ) : HasDerivAt (fun τ : ℝ ↦ u (y + τ • v) s)
          (fderiv ℝ (fun z ↦ u z s) (y + r • v) v) r := by
        have hline : HasDerivAt (fun τ : ℝ ↦ y + τ • v) v r := by
          simpa using (hasDerivAt_const r y).fun_add ((hasDerivAt_id r).smul_const v)
        exact ((hu_cd.differentiable (by norm_num) (y + r • v)).hasFDerivAt).comp_hasDerivAt r hline
      have hcont_d : Continuous (fun r : ℝ ↦ fderiv ℝ (fun z ↦ u z s) (y + r • v) v) :=
        ((hu_cd.continuous_fderiv (by norm_num)).comp
          (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
      have hftc : u (y + h • v) s - u y s =
          ∫ r in Ioo (0 : ℝ) h, fderiv ℝ (fun z ↦ u z s) (y + r • v) v := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh0.le]
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
          (hcont_d.intervalIntegrable 0 h)).symm
      rw [hftc, abs_mul, abs_inv, abs_of_pos hh0, mul_pow]
      have hle2 : ∫ r in Ioo 0 h, |fderiv ℝ (fun z ↦ u z s) (y + r • v) v| ^ 2 ≤
          ∫ r in Ioo 0 h, spatialGradNormSq u (y + r • v) s :=
        setIntegral_mono_on
          (((hcont_d.abs.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioo_subset_Icc_self)
          (((hsg_c.comp (continuous_const.add (continuous_id.smul continuous_const))
            ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
          measurableSet_Ioo fun r _ ↦ by
            rw [spatialGradNormSq_def]
            exact pow_le_pow_left₀ (abs_nonneg _) (by
              simpa [Real.norm_eq_abs, hv, mul_one] using
                (fderiv ℝ (fun z ↦ u z s) (y + r • v)).le_opNorm v) 2
      calc (h⁻¹) ^ 2 * |∫ r in Ioo 0 h, fderiv ℝ (fun z ↦ u z s) (y + r • v) v| ^ 2
        _ ≤ (h⁻¹) ^ 2 * (h * ∫ r in Ioo 0 h, |fderiv ℝ (fun z ↦ u z s) (y + r • v) v| ^ 2) :=
            mul_le_mul_of_nonneg_left (sq_integral_Ioo_le hh0 hcont_d) (by positivity)
        _ = h⁻¹ * ∫ r in Ioo 0 h, |fderiv ℝ (fun z ↦ u z s) (y + r • v) v| ^ 2 := by
            field_simp [hh0.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hle2 (by positivity)
    have hprod_int : Integrable (fun p : E × ℝ ↦ spatialGradNormSq u (p.1 + p.2 • v) s)
        ((volume.restrict (ball x₀ ρ)).prod (volume.restrict (Ioo 0 h))) := by
      rw [Measure.prod_restrict]
      exact ((hsg_c.comp (continuous_fst.add (continuous_snd.smul continuous_const))
        ).continuousOn.integrableOn_compact
        ((isCompact_closedBall x₀ ρ).prod isCompact_Icc)).mono_set
        (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
    have hdq_slice : IntegrableOn (fun y : E ↦ |h⁻¹ * (u (y + h • v) s - u y s)| ^ 2)
        (ball x₀ ρ) volume :=
      ((((((hu_cd.continuous.comp (continuous_id.add continuous_const)).sub hu_cd.continuous
        ).const_mul h⁻¹).abs).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ ρ)).mono_set ball_subset_closedBall
    have hsg_2ρ : IntegrableOn (fun y : E ↦ spatialGradNormSq u y s) (ball x₀ (2 * ρ)) volume :=
      (hsg_c.continuousOn.integrableOn_compact (isCompact_closedBall x₀ (2 * ρ))).mono_set
        ball_subset_closedBall
    calc ∫ y in ball x₀ ρ, |h⁻¹ * (u (y + h • v) s - u y s)| ^ 2
      _ ≤ ∫ y in ball x₀ ρ, h⁻¹ * ∫ r in Ioo 0 h, spatialGradNormSq u (y + r • v) s :=
          setIntegral_mono_on hdq_slice (hprod_int.integral_prod_left.const_mul h⁻¹)
            measurableSet_ball fun y _ ↦ hpt y
      _ = h⁻¹ * ∫ r in Ioo 0 h, ∫ y in ball x₀ ρ, spatialGradNormSq u (y + r • v) s := by
          rw [integral_const_mul, integral_integral_swap hprod_int]
      _ ≤ h⁻¹ * ∫ _ in Ioo 0 h, ∫ y in ball x₀ (2 * ρ), spatialGradNormSq u y s := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hprod_int.integral_prod_right
            (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun r hr ↦ ?_)
            (by positivity)
          have htr : ∫ y in ball x₀ ρ, spatialGradNormSq u (y + r • v) s =
              ∫ z in ball (x₀ + r • v) ρ, spatialGradNormSq u z s := by
            have h1 := integral_add_right_eq_self (μ := (volume : Measure E))
              (fun z ↦ (ball (x₀ + r • v) ρ).indicator (fun w ↦ spatialGradNormSq u w s) z) (r • v)
            rw [integral_indicator measurableSet_ball] at h1
            rw [← h1, ← integral_indicator measurableSet_ball]
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            have hmem : y + r • v ∈ ball (x₀ + r • v) ρ ↔ y ∈ ball x₀ ρ := by
              simp [mem_ball, dist_eq_norm]
            by_cases hy : y ∈ ball x₀ ρ
            · simp [hy, hmem.mpr hy]
            · simp [hy, mt hmem.mp hy]
          rw [htr]
          refine setIntegral_mono_set hsg_2ρ
            (.of_forall fun z ↦ spatialGradNormSq_nonneg u z s) (Eventually.of_forall fun z hz ↦ ?_)
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have htri : ‖z - x₀‖ ≤ ‖z - (x₀ + r • v)‖ + ‖r • v‖ := by
            rw [show z - x₀ = (z - (x₀ + r • v)) + r • v by abel]; exact norm_add_le _ _
          rw [norm_smul, Real.norm_of_nonneg hr.1.le, hv, mul_one] at htri; linarith [hr.2]
      _ = ∫ y in ball x₀ (2 * ρ), spatialGradNormSq u y s := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hh0.le, sub_zero, smul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hh0.ne', one_mul]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo hslice_le
  · exact (by rw [Measure.prod_restrict]; exact hdq_int.swap :
      Integrable ((fun p : E × ℝ ↦ |h⁻¹ * (u (p.1 + h • v) p.2 - u p.1 p.2)| ^ 2) ∘ Prod.swap)
        ((volume.restrict (Ioo (t₀ - ρ ^ 2) t₀)).prod (volume.restrict (ball x₀ ρ)))
      ).integral_prod_left
  · exact (by rw [Measure.prod_restrict]; exact hsg_int.swap :
      Integrable ((fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2) ∘ Prod.swap)
        ((volume.restrict (Ioo (t₀ - ρ ^ 2) t₀)).prod (volume.restrict (ball x₀ (2 * ρ))))
      ).integral_prod_left

private lemma ofReal_cyl_integral_eq_lintegral {f : E → ℝ → ℝ} (x₀ : E) {t_lo t_hi R : ℝ}
    (hcont : ContinuousOn (fun p : E × ℝ ↦ f p.1 p.2) (closedBall x₀ R ×ˢ Icc t_lo t_hi))
    (hnn : ∀ y s, 0 ≤ f y s) :
    ENNReal.ofReal (∫ s in Ioo t_lo t_hi, ∫ y in ball x₀ R, f y s) =
      ∫⁻ s in Ioo t_lo t_hi, ∫⁻ y in ball x₀ R, ENNReal.ofReal (f y s) := by
  have houter : IntegrableOn (fun s : ℝ ↦ ∫ y in ball x₀ R, f y s) (Ioo t_lo t_hi) volume := by
    have hswap : Integrable ((fun p : E × ℝ ↦ f p.1 p.2) ∘ Prod.swap)
        ((volume.restrict (Ioo t_lo t_hi)).prod (volume.restrict (ball x₀ R))) := by
      rw [Measure.prod_restrict]
      exact ((hcont.integrableOn_compact ((isCompact_closedBall x₀ R).prod isCompact_Icc)).mono_set
        (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)).swap
    exact hswap.integral_prod_left
  rw [ofReal_integral_eq_lintegral_ofReal houter
    (.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦ hnn _ _)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hslice : IntegrableOn (fun y : E ↦ f y s) (ball x₀ R) volume :=
    ((hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hy, hs.1.le, hs.2.le⟩).integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  exact ofReal_integral_eq_lintegral_ofReal hslice (.of_forall fun _ ↦ hnn _ _)

private lemma ofReal_cyl_integral_eq_lintegral_swap {f : E → ℝ → ℝ} (x₀ : E) {t_lo t_hi R : ℝ}
    (hcont : ContinuousOn (fun p : E × ℝ ↦ f p.1 p.2) (closedBall x₀ R ×ˢ Icc t_lo t_hi))
    (hnn : ∀ y s, 0 ≤ f y s) :
    ENNReal.ofReal (∫ s in Ioo t_lo t_hi, ∫ y in ball x₀ R, f y s) =
      ∫⁻ y in ball x₀ R, ∫⁻ s in Ioo t_lo t_hi, ENNReal.ofReal (f y s) := by
  have hint : Integrable (fun p : E × ℝ ↦ f p.1 p.2)
      ((volume.restrict (ball x₀ R)).prod (volume.restrict (Ioo t_lo t_hi))) := by
    rw [Measure.prod_restrict]
    exact (hcont.integrableOn_compact ((isCompact_closedBall x₀ R).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  rw [← integral_integral_swap hint,
    ofReal_integral_eq_lintegral_ofReal hint.integral_prod_left
      (.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hnn _ _)]
  refine setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  have hslice : IntegrableOn (fun s : ℝ ↦ f y s) (Ioo t_lo t_hi) volume :=
    ((hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨ball_subset_closedBall hy, hs⟩).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  exact ofReal_integral_eq_lintegral_ofReal hslice (.of_forall fun _ ↦ hnn _ _)

private lemma caloric_spatialGradNormSq_le_cylinder [Nontrivial E] :
    ∃ C₀ > 0, ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      ∀ (x₀ : E) {t₀ ρ : ℝ}, 0 < ρ → ρ ^ 2 < t₀ →
        spatialGradNormSq u x₀ t₀ ≤ C₀ * ρ ^ (-((finrank ℝ E : ℝ) + 2)) *
          ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ (2 * ρ), spatialGradNormSq u y s := by
  set n : ℝ := (finrank ℝ E : ℝ)
  obtain ⟨C₀, hC₀, hbase⟩ := caloric_interior_l2_bound (E := E)
  refine ⟨C₀, hC₀, fun {u} hu x₀ {t₀ ρ} hρ hρt₀ ↦ ?_⟩
  set M : ℝ := ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ (2 * ρ), spatialGradNormSq u y s
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ spatialGradNormSq_nonneg u _ _
  have hdir (v : E) (hv : ‖v‖ = 1) :
      |fderiv ℝ (fun y ↦ u y t₀) x₀ v| ^ 2 ≤ C₀ * ρ ^ (-(n + 2)) * M := by
    have hcd := contDiff_spatial_of_caloric hu (t := t₀) (by linarith [sq_pos_of_pos hρ])
    have hderiv : HasDerivAt (fun h : ℝ ↦ u (x₀ + h • v) t₀)
        (fderiv ℝ (fun y ↦ u y t₀) x₀ v) (0 : ℝ) := by
      have hline : HasDerivAt (fun h : ℝ ↦ x₀ + h • v) v (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) x₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have hfd0 : HasFDerivAt (fun y ↦ u y t₀) (fderiv ℝ (fun y ↦ u y t₀) x₀)
          (x₀ + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using (hcd.differentiable (by norm_num) x₀).hasFDerivAt
      exact hfd0.comp_hasDerivAt 0 hline
    refine le_of_tendsto ((show Tendsto (fun h : ℝ ↦ h⁻¹ * (u (x₀ + h • v) t₀ - u x₀ t₀)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fun y ↦ u y t₀) x₀ v)) by
        simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right).abs.pow 2) ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with h hh
    exact (hbase (isCaloricOnUpperHalfSpace_diffQuot hu (h := h) v) x₀ hρ hρt₀).trans
      (mul_le_mul_of_nonneg_left (diffQuot_cylinder_l2_le hu x₀ hρt₀ hv hh.1 hh.2.le)
        (by positivity))
  rw [spatialGradNormSq_def]
  have hnorm_le : ‖fderiv ℝ (fun y ↦ u y t₀) x₀‖ ≤ Real.sqrt (C₀ * ρ ^ (-(n + 2)) * M) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
    by_cases hw : w = 0
    · simp [hw]
    have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hd := hdir (‖w‖⁻¹ • w) hunit
    rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, mul_pow, inv_pow, ← div_eq_inv_mul,
      div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hw))] at hd
    rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg w),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hd
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (Real.sq_sqrt (by positivity))

private lemma cylinder_spatialGradNormSq_le_carleson {α : ℝ} {u : E → ℝ → ℝ}
    (hu : MemCaloricCarleson α u) (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∫ s in Ioo (t₀ - (Real.sqrt t₀ / 2) ^ 2) t₀,
        ∫ y in ball x₀ (2 * (Real.sqrt t₀ / 2)), spatialGradNormSq u y s ≤
      t₀ ^ (α + (finrank ℝ E : ℝ) / 2) * (caloricCarlesonSeminorm α u).toReal ^ 2 := by
  have hρsq : (Real.sqrt t₀ / 2) ^ 2 = t₀ / 4 := by rw [div_pow, Real.sq_sqrt ht₀.le]; norm_num
  have hlint : ENNReal.ofReal (∫ s in Ioo (t₀ - (Real.sqrt t₀ / 2) ^ 2) t₀,
        ∫ y in ball x₀ (2 * (Real.sqrt t₀ / 2)), spatialGradNormSq u y s) ≤
      ENNReal.ofReal (t₀ ^ α * t₀ ^ (-α)) *
        ∫⁻ y in ball x₀ (Real.sqrt t₀), ∫⁻ s in Ioo (0 : ℝ) (Real.sqrt t₀ ^ 2),
          ENNReal.ofReal (spatialGradNormSq u y s) := by
    rw [← Real.rpow_add ht₀, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      show 2 * (Real.sqrt t₀ / 2) = Real.sqrt t₀ by ring,
      ofReal_cyl_integral_eq_lintegral_swap x₀
        (continuousOn_spatialGradNormSq_of_caloric hu.1 (by linarith) x₀ _)
        (spatialGradNormSq_nonneg u)]
    refine setLIntegral_mono' measurableSet_ball fun _ _ ↦ lintegral_mono_set ?_
    rw [Real.sq_sqrt ht₀.le]; exact Ioo_subset_Ioo (by linarith) le_rfl
  have h := lintegral_weighted_box_to_real ht₀ (by positivity : 0 ≤ t₀ ^ α) hu.2.ne hlint
    (le_caloricCarlesonSeminorm_sq (α := α) (u := u) x₀ (Real.sqrt_pos.mpr ht₀))
  rwa [← Real.rpow_add ht₀] at h

/-- **Caloric interior spatial-gradient bound on `T^{α, 2}`** (`lem:uhc-caloric-interior`(i)):
for `u ∈ T^{α, 2}(E × (0, ∞))`,
`|∇_x u(x₀, t₀)|² ≤ C(E, α) t₀^{α - 1} ‖u‖_{T^{α, 2}}²`. -/
theorem caloric_grad_interior_l2_bound [Nontrivial E] (α : ℝ) :
    ∃ C > 0, ∀ {u : E → ℝ → ℝ}, MemCaloricCarleson α u →
      ∀ (x₀ : E) {t₀ : ℝ}, 0 < t₀ →
        spatialGradNormSq u x₀ t₀ ≤
          C * t₀ ^ (α - 1) * (caloricCarlesonSeminorm α u).toReal ^ 2 := by
  set n : ℝ := (finrank ℝ E : ℝ)
  obtain ⟨C₀, hC₀, hcyl⟩ := caloric_spatialGradNormSq_le_cylinder (E := E)
  refine ⟨C₀ * (2 : ℝ) ^ (n + 2), by positivity, fun {u} hu x₀ {t₀} ht₀ ↦ ?_⟩
  have hρsq : (Real.sqrt t₀ / 2) ^ 2 = t₀ / 4 := by rw [div_pow, Real.sq_sqrt ht₀.le]; norm_num
  calc spatialGradNormSq u x₀ t₀
    _ ≤ C₀ * ((2 : ℝ) ^ (n + 2) * t₀ ^ (-((n + 2) / 2))) *
          (t₀ ^ (α + n / 2) * (caloricCarlesonSeminorm α u).toReal ^ 2) := by
        rw [← half_sqrt_rpow_neg ht₀ (n + 2)]
        exact (hcyl hu.1 x₀ (by positivity) (by linarith)).trans
          (mul_le_mul_of_nonneg_left (cylinder_spatialGradNormSq_le_carleson hu x₀ ht₀)
            (by positivity))
    _ = (C₀ * (2 : ℝ) ^ (n + 2)) * (t₀ ^ (-((n + 2) / 2)) * t₀ ^ (α + n / 2)) *
          (caloricCarlesonSeminorm α u).toReal ^ 2 := by ring
    _ = _ := by rw [← Real.rpow_add ht₀]; congr 3; ring

/-- **Spatial-gradient `ℝ≥0∞` bound on `T^{α, 2}`** (`lem:uhc-caloric-interior`(i)):
`ofReal (|∇_x u(x₀, t₀)|) ≤ ofReal (C * t₀^{(α - 1) / 2}) * caloricCarlesonSeminorm α u`. -/
theorem norm_spatialGrad_le_caloricCarlesonSeminorm [Nontrivial E] (α : ℝ) :
    ∃ C > 0, ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      ∀ (x₀ : E) {t₀ : ℝ}, 0 < t₀ →
        ENNReal.ofReal (Real.sqrt (spatialGradNormSq u x₀ t₀)) ≤
          ENNReal.ofReal (C * t₀ ^ ((α - 1) / 2)) * caloricCarlesonSeminorm α u := by
  obtain ⟨C, hC, hbd⟩ := caloric_grad_interior_l2_bound (E := E) α
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun {u} hu x₀ {t₀} ht₀ ↦ ?_⟩
  by_cases htop : caloricCarlesonSeminorm α u = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  · have h1 := hbd ⟨hu, lt_top_iff_ne_top.mpr htop⟩ x₀ ht₀
    rw [show C * t₀ ^ (α - 1) * (caloricCarlesonSeminorm α u).toReal ^ 2 =
        C * (t₀ ^ ((α - 1) / 2) * (caloricCarlesonSeminorm α u).toReal) ^ 2 by
      rw [mul_pow, ← Real.rpow_natCast (t₀ ^ ((α - 1) / 2)) 2, ← Real.rpow_mul ht₀.le,
        show (α - 1) / 2 * ((2 : ℕ) : ℝ) = α - 1 by push_cast; ring, mul_assoc]] at h1
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt h1).trans_eq <| by
      rw [Real.sqrt_mul hC.le, Real.sqrt_sq (by positivity), mul_assoc])

/-- **Caloric interior time-derivative bound on `T^{α, 2}`** (`lem:uhc-caloric-interior`(i)):
for `u ∈ T^{α, 2}(E × (0, ∞))`,
`|∂_t u(x₀, t₀)| ≤ C(E, α) t₀^{α/2 - 1} ‖u‖_{T^{α, 2}}`. -/
theorem caloric_timeDeriv_bound [Nontrivial E] (α : ℝ) :
    ∃ C > 0, ∀ {u : E → ℝ → ℝ}, MemCaloricCarleson α u →
      ∀ (x₀ : E) {t₀ : ℝ}, 0 < t₀ →
        |deriv (fun s ↦ u x₀ s) t₀| ≤
          C * t₀ ^ (α / 2 - 1) * (caloricCarlesonSeminorm α u).toReal := by
  set n : ℝ := (finrank ℝ E : ℝ)
  obtain ⟨C₀, hC₀, hgrad⟩ := caloric_interior_grad_l2_bound (E := E)
  set K : ℝ := (finrank ℝ E : ℝ) * Real.sqrt (C₀ * (2 : ℝ) ^ (n + 4))
  have hn_pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨K, by positivity, fun {u} hu x₀ {t₀} ht₀ ↦ ?_⟩
  set ρ : ℝ := Real.sqrt t₀ / 2
  have hρ : 0 < ρ := by positivity
  have hρsq : ρ ^ 2 = t₀ / 4 := by dsimp only [ρ]; rw [div_pow, Real.sq_sqrt ht₀.le]; norm_num
  have hρt₀ : ρ ^ 2 < t₀ := by linarith
  set M : ℝ := ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ (2 * ρ), spatialGradNormSq u y s
  have hhess (v : E) (hv : ‖v‖ = 1) :
      |fderiv ℝ (fderiv ℝ (fun y ↦ u y t₀)) x₀ v v| ≤ Real.sqrt (C₀ * ρ ^ (-(n + 4)) * M) := by
    have hcd := contDiff_spatial_of_caloric hu.1 ht₀
    have hfd_v : HasDerivAt (fun h : ℝ ↦ fderiv ℝ (fun y ↦ u y t₀) (x₀ + h • v) v)
        (fderiv ℝ (fderiv ℝ (fun y ↦ u y t₀)) x₀ v v) (0 : ℝ) := by
      have h1 : HasFDerivAt (fun z ↦ fderiv ℝ (fun y ↦ u y t₀) z v)
          ((fderiv ℝ (fderiv ℝ (fun y ↦ u y t₀)) x₀).flip v) (x₀ + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero, Function.comp_def, ContinuousLinearMap.apply_apply] using
          ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x₀
            (((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x₀
              ).hasFDerivAt)).congr_fderiv (by ext w; simp)
      have hline : HasDerivAt (fun h : ℝ ↦ x₀ + h • v) v (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) x₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      exact h1.comp_hasDerivAt 0 hline
    refine le_of_tendsto (by simpa [smul_eq_mul] using hfd_v.tendsto_slope_zero_right.abs) ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with h hh
    have hfd_dq : fderiv ℝ (fun y ↦ h⁻¹ * (u (y + h • v) t₀ - u y t₀)) x₀ v =
        h⁻¹ * (fderiv ℝ (fun y ↦ u y t₀) (x₀ + h • v) v - fderiv ℝ (fun y ↦ u y t₀) x₀ v) := by
      have hd1 : HasFDerivAt (fun y ↦ u (y + h • v) t₀)
          (fderiv ℝ (fun y ↦ u y t₀) (x₀ + h • v)) x₀ :=
        (((hcd.differentiable (by norm_num) _).hasFDerivAt).comp x₀
          ((hasFDerivAt_id x₀).add_const (h • v))).congr_fderiv (by ext w; simp)
      rw [((hd1.fun_sub (hcd.differentiable (by norm_num) x₀).hasFDerivAt).const_mul h⁻¹).fderiv]
      simp
    have hle1 : |fderiv ℝ (fun y ↦ h⁻¹ * (u (y + h • v) t₀ - u y t₀)) x₀ v| ^ 2 ≤
        spatialGradNormSq (fun y s ↦ h⁻¹ * (u (y + h • v) s - u y s)) x₀ t₀ := by
      rw [spatialGradNormSq_def]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        simpa [Real.norm_eq_abs, hv, mul_one] using
          (fderiv ℝ (fun y ↦ h⁻¹ * (u (y + h • v) t₀ - u y t₀)) x₀).le_opNorm v) 2
    rw [← abs_inv, ← abs_mul, ← hfd_dq, ← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt
      ((hle1.trans (hgrad (isCaloricOnUpperHalfSpace_diffQuot hu.1 (h := h) v) x₀ hρ hρt₀)).trans
        (mul_le_mul_of_nonneg_left (diffQuot_cylinder_l2_le hu.1 x₀ hρt₀ hv hh.1 hh.2.le)
          (by positivity)))
  have hsqrt_le : Real.sqrt (C₀ * ρ ^ (-(n + 4)) * M) ≤
      Real.sqrt (C₀ * (2 : ℝ) ^ (n + 4)) * t₀ ^ (α / 2 - 1) *
        (caloricCarlesonSeminorm α u).toReal := by
    have hsq : C₀ * ρ ^ (-(n + 4)) * M ≤
        (C₀ * (2 : ℝ) ^ (n + 4)) *
          (t₀ ^ (α / 2 - 1) * (caloricCarlesonSeminorm α u).toReal) ^ 2 := by
      rw [half_sqrt_rpow_neg ht₀ (n + 4), mul_pow, ← Real.rpow_natCast (t₀ ^ (α / 2 - 1)) 2,
        ← Real.rpow_mul ht₀.le]
      calc C₀ * ((2 : ℝ) ^ (n + 4) * t₀ ^ (-((n + 4) / 2))) * M
        _ ≤ C₀ * ((2 : ℝ) ^ (n + 4) * t₀ ^ (-((n + 4) / 2))) *
              (t₀ ^ (α + n / 2) * (caloricCarlesonSeminorm α u).toReal ^ 2) :=
            mul_le_mul_of_nonneg_left (cylinder_spatialGradNormSq_le_carleson hu x₀ ht₀)
              (by positivity)
        _ = (C₀ * (2 : ℝ) ^ (n + 4)) * ((t₀ ^ (-((n + 4) / 2)) * t₀ ^ (α + n / 2)) *
              (caloricCarlesonSeminorm α u).toReal ^ 2) := by ring
        _ = _ := by rw [← Real.rpow_add ht₀]; congr 4; push_cast; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq <| by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
  rw [hu.1.2 x₀ ht₀, TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  calc |∑ i : Fin (finrank ℝ E),
          fderiv ℝ (fderiv ℝ (fun y ↦ u y t₀)) x₀ (stdOrthonormalBasis ℝ E i)
            (stdOrthonormalBasis ℝ E i)|
    _ ≤ ∑ _i : Fin (finrank ℝ E), Real.sqrt (C₀ * ρ ^ (-(n + 4)) * M) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ hhess _ ((stdOrthonormalBasis ℝ E).norm_eq_one i))
    _ = (finrank ℝ E : ℝ) * Real.sqrt (C₀ * ρ ^ (-(n + 4)) * M) := by simp
    _ ≤ K * t₀ ^ (α / 2 - 1) * (caloricCarlesonSeminorm α u).toReal :=
        (mul_le_mul_of_nonneg_left hsqrt_le hn_pos.le).trans_eq (by dsimp only [K]; ring)

/-- **Caloric interior spatial-gradient bound on `𝒯^{α, 2}`** (`lem:uhc-caloric-interior`(i)):
for `u ∈ 𝒯^{α, 2}(E × (0, ∞))`,
`√t₀ |∇_x u(x₀, t₀)| ≤ C(E, α) ‖u‖_{𝒯^{α, 2}}`. -/
theorem caloric_scaled_grad_bound [Nontrivial E] (α : ℝ) :
    ∃ C > 0, ∀ {u : E → ℝ → ℝ}, MemScaledCaloricCarleson α u →
      ∀ (x₀ : E) {t₀ : ℝ}, 0 < t₀ →
        Real.sqrt t₀ * Real.sqrt (spatialGradNormSq u x₀ t₀) ≤
          C * (scaledCaloricCarlesonSeminorm α u).toReal := by
  set n : ℝ := (finrank ℝ E : ℝ); set W : ℝ := max ((3 / 4 : ℝ) ^ (-α)) 1
  obtain ⟨C₀, hC₀, hcyl⟩ := caloric_spatialGradNormSq_le_cylinder (E := E)
  refine ⟨Real.sqrt (C₀ * (2 : ℝ) ^ (n + 2) * W), by positivity, fun {u} hu x₀ {t₀} ht₀ ↦ ?_⟩
  set ρ : ℝ := Real.sqrt t₀ / 2
  have hρsq : ρ ^ 2 = t₀ / 4 := by dsimp only [ρ]; rw [div_pow, Real.sq_sqrt ht₀.le]; norm_num
  set M : ℝ := ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ (2 * ρ), spatialGradNormSq u y s
  have hlint_le : ENNReal.ofReal M ≤ ENNReal.ofReal (W * t₀ ^ (-α)) *
      ∫⁻ y in ball x₀ (Real.sqrt t₀), ∫⁻ s in Ioo (0 : ℝ) (Real.sqrt t₀ ^ 2),
        ENNReal.ofReal (spatialGradNormSq u y s * s ^ α) := by
    dsimp only [M]
    rw [show 2 * ρ = Real.sqrt t₀ by dsimp only [ρ]; ring,
      ofReal_cyl_integral_eq_lintegral_swap x₀
        (continuousOn_spatialGradNormSq_of_caloric hu.1 (by linarith) x₀ _)
        (spatialGradNormSq_nonneg u),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
      (lintegral_mono_set (by rw [Real.sq_sqrt ht₀.le]; exact Ioo_subset_Ioo (by linarith) le_rfl))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw := cylinder_weight_one_le α ht₀ hs
    linarith [mul_le_mul_of_nonneg_left hw (spatialGradNormSq_nonneg u y s)]
  exact sqrt_mul_le_of_cylinder_weighted hC₀ ht₀ (by positivity) ENNReal.toReal_nonneg
    (hcyl hu.1 x₀ (ρ := ρ) (by positivity) (by linarith))
    (lintegral_weighted_box_to_real ht₀ (by positivity) hu.2.ne hlint_le
      (le_scaledCaloricCarlesonSeminorm_sq (α := α) (u := u) x₀ (Real.sqrt_pos.mpr ht₀)))

/-- **Spatial-gradient `ℝ≥0∞` bound on `𝒯^{α, 2}`** (`lem:uhc-caloric-interior`(i)):
`ofReal (√t₀ |∇_x u(x₀, t₀)|) ≤ ofReal C * scaledCaloricCarlesonSeminorm α u`. -/
theorem norm_spatialGrad_le_scaledCaloricCarlesonSeminorm [Nontrivial E] (α : ℝ) :
    ∃ C > 0, ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      ∀ (x₀ : E) {t₀ : ℝ}, 0 < t₀ →
        ENNReal.ofReal (Real.sqrt t₀ * Real.sqrt (spatialGradNormSq u x₀ t₀)) ≤
          ENNReal.ofReal C * scaledCaloricCarlesonSeminorm α u := by
  obtain ⟨C, hC, hbd⟩ := caloric_scaled_grad_bound (E := E) α
  refine ⟨C, hC, fun {u} hu x₀ {t₀} ht₀ ↦ ?_⟩
  by_cases htop : scaledCaloricCarlesonSeminorm α u = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']; exact le_top
  · rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (hbd ⟨hu, lt_top_iff_ne_top.mpr htop⟩ x₀ ht₀)

end CarlesonInteriorBounds

/-! ### 2. Parabolic Scaling, Monotonicity, and Caloric Bloch Equivalence
(`lem:uhc-caloric-interior`(ii)–(iii), `thm:uhc-caloric-trace`(iii)) -/

section ScalingAndBloch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma spatialGradNormSq_parabolicRescale (u : E → ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (x : E) (t : ℝ) :
    spatialGradNormSq (fun y s ↦ u (c • y) (c ^ 2 * s)) x t =
      c ^ 2 * spatialGradNormSq u (c • x) (c ^ 2 * t) := by
  rw [spatialGradNormSq_def, spatialGradNormSq_def]
  let sc : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  let scInv : E →L[ℝ] E := c⁻¹ • ContinuousLinearMap.id ℝ E
  by_cases hd : DifferentiableAt ℝ (fun y ↦ u y (c ^ 2 * t)) (c • x)
  · have hfd : fderiv ℝ (fun y ↦ u (c • y) (c ^ 2 * t)) x =
        c • fderiv ℝ (fun y ↦ u y (c ^ 2 * t)) (c • x) := by
      have h1 := (hd.hasFDerivAt.comp x (sc.hasFDerivAt (x := x))).fderiv
      change fderiv ℝ (fun y ↦ u (c • y) (c ^ 2 * t)) x = _ at h1
      ext v; simpa [sc] using congrArg (fun L ↦ L v) h1
    rw [hfd, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ u (c • y) (c ^ 2 * t)) x := fun h ↦ hd <| by
      have hsc : scInv (c • x) = x := by simp [scInv, smul_smul, mul_inv_cancel₀ hc.ne']
      have h2 := (hsc.symm ▸ h).comp (c • x) (scInv.differentiableAt (x := c • x))
      have hf : ((fun y ↦ u (c • y) (c ^ 2 * t)) ∘ scInv) = fun y ↦ u y (c ^ 2 * t) := by
        ext y; simp [Function.comp, scInv, smul_smul, mul_inv_cancel₀ hc.ne']
      rwa [hf] at h2
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]; simp

omit [FiniteDimensional ℝ E] in
/-- **Exact parabolic scaling invariance of `CB`** (`lem:uhc-caloric-interior`(ii)). -/
theorem caloricBlochSeminorm_parabolicRescale (u : E → ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    caloricBlochSeminorm (fun x t ↦ u (c • x) (c ^ 2 * t)) = caloricBlochSeminorm u := by
  have hpt (x : E) {t : ℝ} (ht : 0 < t) :
      Real.sqrt t * Real.sqrt (spatialGradNormSq (fun y s ↦ u (c • y) (c ^ 2 * s)) x t) =
        Real.sqrt (c ^ 2 * t) * Real.sqrt (spatialGradNormSq u (c • x) (c ^ 2 * t)) := by
    rw [spatialGradNormSq_parabolicRescale u hc x t, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]; ring
  refine le_antisymm (caloricBlochSeminorm_le_iff.mpr fun x t ht ↦ ?_)
    (caloricBlochSeminorm_le_iff.mpr fun y s hs ↦ ?_)
  · rw [hpt x ht]; exact le_caloricBlochSeminorm (c • x) (by positivity)
  · have h1 := le_caloricBlochSeminorm (u := fun x t ↦ u (c • x) (c ^ 2 * t)) (c⁻¹ • y)
      (t := (c ^ 2)⁻¹ * s) (by positivity)
    rwa [hpt (c⁻¹ • y) (by positivity), smul_inv_smul₀ hc.ne',
      mul_inv_cancel_left₀ (sq_pos_of_pos hc).ne'] at h1

variable [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_set_smul_addHaar {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    {a : ℝ} (ha : 0 < a) (s t : Set G) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hmem : ∀ x, a • x ∈ t ↔ x ∈ s) (F : G → ℝ≥0∞) :
    ∫⁻ x in s, F (a • x) = ENNReal.ofReal (a ^ (-(finrank ℝ G : ℝ))) * ∫⁻ y in t, F y := by
  have hmap : (volume : Measure G).map (MeasurableEquiv.smul₀ a ha.ne') =
      ENNReal.ofReal (a ^ (-(finrank ℝ G : ℝ))) • (volume : Measure G) := by
    have h2 : ENNReal.ofReal (|a| ^ finrank ℝ G)⁻¹ = ENNReal.ofReal (a ^ (-(finrank ℝ G : ℝ))) := by
      rw [abs_of_pos ha, ← Real.rpow_natCast a, Real.rpow_neg ha.le]
    simpa [MeasurableEquiv.coe_smul₀, h2] using Measure.map_addHaar_smul (volume : Measure G) ha.ne'
  have h1 := lintegral_map_equiv (μ := (volume : Measure G)) (t.indicator F)
    (MeasurableEquiv.smul₀ a ha.ne')
  rw [hmap, lintegral_smul_measure, lintegral_indicator ht, smul_eq_mul] at h1
  rw [h1, ← lintegral_indicator hs]; refine lintegral_congr fun x ↦ ?_
  simp only [MeasurableEquiv.coe_smul₀]
  by_cases hx : x ∈ s <;> simp [hx, hmem x]

private lemma lintegral_parabolic_box_rescale (u : E → ℝ → ℝ) (γ : ℝ) {c : ℝ} (hc : 0 < c)
    (x₀ : E) (r : ℝ) :
    ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq (fun y s ↦ u (c • y) (c ^ 2 * s)) x t * t ^ γ) =
      ENNReal.ofReal (c ^ (-(2 * γ + (finrank ℝ E : ℝ)))) *
        ∫⁻ y in ball (c • x₀) (c * r), ∫⁻ s in Ioo (0 : ℝ) ((c * r) ^ 2),
          ENNReal.ofReal (spatialGradNormSq u y s * s ^ γ) := by
  set n : ℝ := (finrank ℝ E : ℝ); have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hinner (x : E) : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq (fun y s ↦ u (c • y) (c ^ 2 * s)) x t * t ^ γ) =
      ENNReal.ofReal (c ^ (-(2 * γ))) * ∫⁻ s in Ioo (0 : ℝ) ((c * r) ^ 2),
        ENNReal.ofReal (spatialGradNormSq u (c • x) s * s ^ γ) := by
    have hchg := lintegral_set_smul_addHaar (G := ℝ) hc2 (Ioo (0 : ℝ) (r ^ 2))
      (Ioo (0 : ℝ) ((c * r) ^ 2)) measurableSet_Ioo measurableSet_Ioo
      (fun t ↦ by rw [smul_eq_mul, mul_pow, mem_Ioo, mem_Ioo, mul_pos_iff_of_pos_left hc2,
        mul_lt_mul_iff_right₀ hc2])
      (fun s ↦ ENNReal.ofReal (spatialGradNormSq u (c • x) s * s ^ γ))
    simp only [smul_eq_mul, Module.finrank_self, Nat.cast_one, Real.rpow_neg_one] at hchg
    have hmul : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq (fun y s ↦ u (c • y) (c ^ 2 * s)) x t * t ^ γ) =
        ENNReal.ofReal (c ^ (2 - 2 * γ)) * ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq u (c • x) (c ^ 2 * t) * (c ^ 2 * t) ^ γ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [spatialGradNormSq_parabolicRescale u hc x t, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Real.mul_rpow hc2.le ht.1.le]
      have hpow : c ^ (2 - 2 * γ) * (c ^ 2) ^ γ = c ^ 2 := by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]; congr 1
        push_cast; ring
      calc c ^ 2 * spatialGradNormSq u (c • x) (c ^ 2 * t) * t ^ γ
        _ = (c ^ (2 - 2 * γ) * (c ^ 2) ^ γ) *
              spatialGradNormSq u (c • x) (c ^ 2 * t) * t ^ γ := by rw [hpow]
        _ = _ := by ring
    rw [hmul, hchg, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [← Real.rpow_natCast c 2, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
    congr 1; push_cast; ring
  calc _ = ∫⁻ x in ball x₀ r, ENNReal.ofReal (c ^ (-(2 * γ))) *
            ∫⁻ s in Ioo (0 : ℝ) ((c * r) ^ 2),
              ENNReal.ofReal (spatialGradNormSq u (c • x) s * s ^ γ) :=
          setLIntegral_congr_fun measurableSet_ball fun x _ ↦ hinner x
    _ = ENNReal.ofReal (c ^ (-(2 * γ))) * (ENNReal.ofReal (c ^ (-n)) *
          ∫⁻ y in ball (c • x₀) (c * r), ∫⁻ s in Ioo (0 : ℝ) ((c * r) ^ 2),
            ENNReal.ofReal (spatialGradNormSq u y s * s ^ γ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_set_smul_addHaar hc (ball x₀ r) (ball (c • x₀) (c * r))
            measurableSet_ball measurableSet_ball
            (fun x ↦ by simp only [mem_ball, dist_eq_norm, ← smul_sub, norm_smul,
              Real.norm_of_nonneg hc.le, mul_lt_mul_iff_right₀ hc])
            (fun y ↦ ∫⁻ s in Ioo (0 : ℝ) ((c * r) ^ 2),
              ENNReal.ofReal (spatialGradNormSq u y s * s ^ γ))
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hc]; ring_nf

/-- **Exact parabolic scaling of `T^{α, 2}`** (`lem:uhc-caloric-interior`(ii)):
`‖u(λ·, λ²·)‖_{T^{α, 2}} = λ^α ‖u‖_{T^{α, 2}}`. -/
theorem caloricCarlesonSeminorm_parabolicRescale (α : ℝ) (u : E → ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    caloricCarlesonSeminorm α (fun x t ↦ u (c • x) (c ^ 2 * t)) =
      ENNReal.ofReal (c ^ α) * caloricCarlesonSeminorm α u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  suffices hsq : caloricCarlesonSeminorm α (fun x t ↦ u (c • x) (c ^ 2 * t)) ^ 2 =
      (ENNReal.ofReal (c ^ α) * caloricCarlesonSeminorm α u) ^ 2 from ennreal_eq_of_sq_eq hsq
  rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast (c ^ α) 2,
    ← Real.rpow_mul hc.le, show α * ((2 : ℕ) : ℝ) = 2 * α by push_cast; ring]
  have hbox (x₀ : E) {r : ℝ} (hr : 0 < r) :
      ENNReal.ofReal (r ^ (-(2 * α + n))) * ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq (fun y s ↦ u (c • y) (c ^ 2 * s)) x t) =
        ENNReal.ofReal (c ^ (2 * α)) * (ENNReal.ofReal ((c * r) ^ (-(2 * α + n))) *
          ∫⁻ y in ball (c • x₀) (c * r), ∫⁻ s in Ioo (0 : ℝ) ((c * r) ^ 2),
            ENNReal.ofReal (spatialGradNormSq u y s)) := by
    have h1 := lintegral_parabolic_box_rescale u 0 hc x₀ r
    simp only [Real.rpow_zero, mul_one, mul_zero, zero_add] at h1
    rw [h1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.mul_rpow hc.le hr.le, ← mul_assoc, ← Real.rpow_add hc, mul_comm (r ^ (-(2 * α + n)))]
    congr 2; ring
  apply le_antisymm
  · rw [caloricCarlesonSeminorm_sq_le_iff]; intro x₀ r hr
    rw [hbox x₀ hr]
    exact mul_le_mul_right (le_caloricCarlesonSeminorm_sq (c • x₀) (mul_pos hc hr)) _
  · have hinv : ENNReal.ofReal (c ^ (2 * α)) * ENNReal.ofReal (c ^ (-(2 * α))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero,
        ENNReal.ofReal_one]
    have hle : caloricCarlesonSeminorm α u ^ 2 ≤
        ENNReal.ofReal (c ^ (-(2 * α))) *
          caloricCarlesonSeminorm α (fun x t ↦ u (c • x) (c ^ 2 * t)) ^ 2 := by
      rw [caloricCarlesonSeminorm_sq_le_iff]; intro y₀ R hR
      have hb := hbox (c⁻¹ • y₀) (r := c⁻¹ * R) (mul_pos (inv_pos.mpr hc) hR)
      rw [smul_inv_smul₀ hc.ne', mul_inv_cancel_left₀ hc.ne'] at hb
      calc _ = ENNReal.ofReal (c ^ (-(2 * α))) * (ENNReal.ofReal (c ^ (2 * α)) * _) := by
              rw [← mul_assoc, mul_comm (ENNReal.ofReal (c ^ (-(2 * α)))), hinv, one_mul]
        _ ≤ _ := mul_le_mul_right (hb ▸ le_caloricCarlesonSeminorm_sq (c⁻¹ • y₀)
              (mul_pos (inv_pos.mpr hc) hR)) _
    calc _ ≤ ENNReal.ofReal (c ^ (2 * α)) * (ENNReal.ofReal (c ^ (-(2 * α))) * _) :=
            mul_le_mul_right hle _
      _ = _ := by rw [← mul_assoc, hinv, one_mul]

/-- **Exact parabolic scaling invariance of `𝒯^{α, 2}`** (`lem:uhc-caloric-interior`(ii)). -/
theorem scaledCaloricCarlesonSeminorm_parabolicRescale (α : ℝ) (u : E → ℝ → ℝ) {c : ℝ}
    (hc : 0 < c) :
    scaledCaloricCarlesonSeminorm α (fun x t ↦ u (c • x) (c ^ 2 * t)) =
      scaledCaloricCarlesonSeminorm α u := by
  refine ennreal_eq_of_sq_eq ?_
  have hbox (x₀ : E) {r : ℝ} (hr : 0 < r) :
      ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
          ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
            ENNReal.ofReal (spatialGradNormSq (fun y s ↦ u (c • y) (c ^ 2 * s)) x t * t ^ α) =
        ENNReal.ofReal ((c * r) ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
          ∫⁻ y in ball (c • x₀) (c * r), ∫⁻ s in Ioo (0 : ℝ) ((c * r) ^ 2),
            ENNReal.ofReal (spatialGradNormSq u y s * s ^ α) := by
    rw [lintegral_parabolic_box_rescale u α hc x₀ r, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hc.le hr.le, mul_comm (c ^ _)]
  apply le_antisymm
  · rw [scaledCaloricCarlesonSeminorm_sq_le_iff]; intro x₀ r hr
    rw [hbox x₀ hr]; exact le_scaledCaloricCarlesonSeminorm_sq (c • x₀) (mul_pos hc hr)
  · rw [scaledCaloricCarlesonSeminorm_sq_le_iff]; intro y₀ R hR
    have hb := hbox (c⁻¹ • y₀) (r := c⁻¹ * R) (mul_pos (inv_pos.mpr hc) hR)
    rw [smul_inv_smul₀ hc.ne', mul_inv_cancel_left₀ hc.ne'] at hb
    exact hb ▸ le_scaledCaloricCarlesonSeminorm_sq (c⁻¹ • y₀) (mul_pos (inv_pos.mpr hc) hR)

/-- **Monotonicity of scaling-invariant caloric Carleson spaces** (`lem:uhc-caloric-interior`(iii)):
for `γ ≤ α`, `‖u‖_{𝒯^{α, 2}} ≤ ‖u‖_{𝒯^{γ, 2}}`. -/
theorem scaledCaloricCarlesonSeminorm_mono {γ α : ℝ} (hγα : γ ≤ α) (u : E → ℝ → ℝ) :
    scaledCaloricCarlesonSeminorm α u ≤ scaledCaloricCarlesonSeminorm γ u := by
  refine ennreal_le_of_sq_le ?_
  rw [scaledCaloricCarlesonSeminorm_sq_le_iff]; intro x₀ r hr
  refine le_trans ?_ (le_scaledCaloricCarlesonSeminorm_sq (α := γ) x₀ hr)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun x _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw := rpow_mono_weight (n := (finrank ℝ E : ℝ)) hγα hr ht
  linarith [mul_le_mul_of_nonneg_right hw (spatialGradNormSq_nonneg u x t)]

/-- **Bloch-to-`𝒯^{β, 2}` embedding** (`thm:uhc-caloric-trace`(iii)): for `β > 0`,
`‖u‖_{𝒯^{β, 2}} ≤ √(ω_n / β) ‖u‖_{CB}`. -/
theorem scaledCaloricCarlesonSeminorm_le_of_caloricBlochSeminorm {β : ℝ} (hβ : 0 < β)
    (u : E → ℝ → ℝ) :
    scaledCaloricCarlesonSeminorm β u ≤
      ENNReal.ofReal (Real.sqrt (volume.real (ball (0 : E) 1) / β)) * caloricBlochSeminorm u := by
  refine ennreal_le_mul_of_sq_le (by positivity) ?_
  rw [scaledCaloricCarlesonSeminorm_sq_le_iff]; intro x₀ r hr
  have hm1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (β - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  calc ENNReal.ofReal (r ^ (-(2 * β + (finrank ℝ E : ℝ)))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq u x t * t ^ β)
    _ ≤ ENNReal.ofReal (r ^ (-(2 * β + (finrank ℝ E : ℝ)))) * ∫⁻ _ in ball x₀ r,
          caloricBlochSeminorm u ^ 2 * ENNReal.ofReal (r ^ (2 * β) / β) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_ball fun x _ ↦ ?_) _
        calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
                  caloricBlochSeminorm u ^ 2 * ENNReal.ofReal (t ^ (β - 1)) :=
              setLIntegral_mono' measurableSet_Ioo fun t ht ↦
                ofReal_sq_mul_rpow_le_of_sqrt_bound (spatialGradNormSq_nonneg u x t) ht.1
                  (le_caloricBlochSeminorm x ht.1)
          _ = caloricBlochSeminorm u ^ 2 * ENNReal.ofReal (r ^ (2 * β) / β) := by
              rw [lintegral_const_mul _ hm1, lintegral_Ioo_rpow_sub_one hβ hr]
    _ = ENNReal.ofReal (volume.real (ball (0 : E) 1) / β) * caloricBlochSeminorm u ^ 2 := by
        rw [setLIntegral_const]; exact ofReal_box_cancel hβ hr x₀ (caloricBlochSeminorm u ^ 2)

/-- **`𝒯^{α, 2}`-to-Bloch embedding** (`thm:uhc-caloric-trace`(iii)): for every `α : ℝ`, there is
`C > 0` such that `‖u‖_{CB} ≤ C ‖u‖_{𝒯^{α, 2}}` for all `u` caloric on `E × (0, ∞)`. -/
theorem caloricBlochSeminorm_le_of_scaledCaloricCarlesonSeminorm [Nontrivial E] (α : ℝ) :
    ∃ C > 0, ∀ {u : E → ℝ → ℝ}, IsCaloricOnUpperHalfSpace u →
      caloricBlochSeminorm u ≤ ENNReal.ofReal C * scaledCaloricCarlesonSeminorm α u := by
  obtain ⟨C, hC, hbd⟩ := norm_spatialGrad_le_scaledCaloricCarlesonSeminorm (E := E) α
  exact ⟨C, hC, fun {u} hu ↦ caloricBlochSeminorm_le_iff.mpr fun x _ ht ↦ hbd hu x ht⟩

/-- **Caloric Bloch equivalence** (`thm:uhc-caloric-trace`(iii)): for every `β > 0`,
`𝒯^{β, 2}(E × (0, ∞)) = CB(E × (0, ∞))`. -/
theorem memScaledCaloricCarleson_iff_memCaloricBloch [Nontrivial E] {β : ℝ} (hβ : 0 < β)
    {u : E → ℝ → ℝ} :
    MemScaledCaloricCarleson β u ↔ MemCaloricBloch u := by
  obtain ⟨C, _, hle⟩ := caloricBlochSeminorm_le_of_scaledCaloricCarlesonSeminorm (E := E) β
  constructor
  · rintro ⟨hu, hfin⟩
    exact ⟨hu, (hle hu).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩
  · rintro ⟨hu, hfin⟩
    exact ⟨hu, (scaledCaloricCarlesonSeminorm_le_of_caloricBlochSeminorm hβ u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩

end ScalingAndBloch

/-! ### 3. Thermic Besov `Ḃ^{-1, ∞}_∞` Characterization and Inclusion Chain
(`thm:uhc-thermic-besov`(ii), (iv)) -/

section ThermicBesov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Besov-to-heat-Carleson embedding** (`thm:uhc-thermic-besov`(ii)): for `α > 0` and any
horizon `T : ℝ≥0∞` (including `T = ⊤`),
`‖f‖_{n + 2α, -1, T} ≤ √(ω_n / α) ‖f‖_{Ḃ^{-1, ∞}_∞}`. -/
theorem heatCarlesonInitialSeminorm_le_homBesovNegOneInftySeminorm {α : ℝ} (hα : 0 < α)
    (T : ℝ≥0∞) (f : E → ℝ) :
    heatCarlesonInitialSeminorm α T f ≤
      ENNReal.ofReal (Real.sqrt (volume.real (ball (0 : E) 1) / α)) *
        homBesovNegOneInftySeminorm f := by
  refine ennreal_le_mul_of_sq_le (by positivity) ?_
  rw [heatCarlesonInitialSeminorm_sq_le_iff]; intro x₀ r hr _
  have hm1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (α - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  calc ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) * ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ∫⁻ y in ball x₀ r, ENNReal.ofReal (|heatExtension f y t| ^ 2 * t ^ α)
    _ ≤ ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) * ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          (homBesovNegOneInftySeminorm f ^ 2 * ENNReal.ofReal (t ^ (α - 1))) *
            volume (ball x₀ r) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_) _
        exact (setLIntegral_mono' measurableSet_ball fun y _ ↦
          ofReal_sq_mul_rpow_le_of_sqrt_bound (sq_nonneg _) ht.1
            (by rw [Real.sqrt_sq (abs_nonneg _)]; exact le_homBesovNegOneInftySeminorm y ht.1)
          ).trans_eq (setLIntegral_const _ _)
    _ = ENNReal.ofReal (volume.real (ball (0 : E) 1) / α) * homBesovNegOneInftySeminorm f ^ 2 := by
        rw [lintegral_mul_const _ (hm1.const_mul _), lintegral_const_mul _ hm1,
          lintegral_Ioo_rpow_sub_one hα hr]
        exact ofReal_box_cancel hα hr x₀ (homBesovNegOneInftySeminorm f ^ 2)

/-- **Heat-Carleson-to-Besov embedding** (`thm:uhc-thermic-besov`(ii)): for every `α : ℝ`, there is
`C > 0` such that whenever `heatExtension f` is caloric on `E × (0, ∞)`,
`‖f‖_{Ḃ^{-1, ∞}_∞} ≤ C ‖f‖_{n + 2α, -1, ∞}`. -/
theorem homBesovNegOneInftySeminorm_le_heatCarlesonInitialSeminorm_top [Nontrivial E] (α : ℝ) :
    ∃ C > 0, ∀ {f : E → ℝ}, IsCaloricOnUpperHalfSpace (heatExtension f) →
      homBesovNegOneInftySeminorm f ≤ ENNReal.ofReal C * heatCarlesonInitialSeminorm α ⊤ f := by
  set n : ℝ := (finrank ℝ E : ℝ); set W : ℝ := max ((3 / 4 : ℝ) ^ (-α)) 1
  obtain ⟨C₀, hC₀, hbase⟩ := caloric_interior_l2_bound (E := E)
  refine ⟨Real.sqrt (C₀ * (2 : ℝ) ^ (n + 2) * W), by positivity, fun {f} hf ↦ ?_⟩
  by_cases htop : heatCarlesonInitialSeminorm α ⊤ f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  rw [homBesovNegOneInftySeminorm_le_iff]; intro x₀ t₀ ht₀
  set ρ : ℝ := Real.sqrt t₀ / 2
  have hρsq : ρ ^ 2 = t₀ / 4 := by dsimp only [ρ]; rw [div_pow, Real.sq_sqrt ht₀.le]; norm_num
  set M : ℝ := ∫ s in Ioo (t₀ - ρ ^ 2) t₀, ∫ y in ball x₀ ρ, |heatExtension f y s| ^ 2
  have hcont : ContinuousOn (fun p : E × ℝ ↦ |heatExtension f p.1 p.2| ^ 2)
      (closedBall x₀ ρ ×ˢ Icc (t₀ - ρ ^ 2) t₀) :=
    ((hf.1.continuousOn.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
      fun (p : E × ℝ) hp ↦ show 0 < p.2 by linarith [hp.2.1]).abs).pow 2
  have hlint_le : ENNReal.ofReal M ≤ ENNReal.ofReal (W * t₀ ^ (-α)) *
      ∫⁻ s in Ioo (0 : ℝ) (Real.sqrt t₀ ^ 2), ∫⁻ y in ball x₀ (Real.sqrt t₀),
        ENNReal.ofReal (|heatExtension f y s| ^ 2 * s ^ α) := by
    rw [ofReal_cyl_integral_eq_lintegral x₀ hcont (fun _ _ ↦ sq_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
      (lintegral_mono_set (by rw [Real.sq_sqrt ht₀.le]; exact Ioo_subset_Ioo (by linarith) le_rfl))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_).trans
      (lintegral_mono_set (ball_subset_ball (by dsimp only [ρ]; linarith [Real.sqrt_pos.mpr ht₀])))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw := cylinder_weight_one_le α ht₀ hs
    linarith [mul_le_mul_of_nonneg_left hw (sq_nonneg |heatExtension f y s|)]
  have hrt := sqrt_mul_le_of_cylinder_weighted hC₀ ht₀ (by positivity) ENNReal.toReal_nonneg
    (hbase hf x₀ (ρ := ρ) (by positivity) (by linarith))
    (lintegral_weighted_box_to_real ht₀ (by positivity) htop hlint_le
      (le_heatCarlesonInitialSeminorm_sq (α := α) (T := ⊤) (f := f) x₀ (Real.sqrt_pos.mpr ht₀)
        ENNReal.ofReal_lt_top))
  rw [Real.sqrt_sq (abs_nonneg _)] at hrt
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hrt

/-- **Thermic Besov characterization** (`thm:uhc-thermic-besov`(ii)): for `α > 0`, whenever
`heatExtension f` is caloric on `E × (0, ∞)`,
`MemHeatCarlesonInitial α ⊤ f ↔ MemHomBesovNegOneInfty f`. -/
theorem memHeatCarlesonInitial_top_iff_memHomBesovNegOneInfty [Nontrivial E] {α : ℝ}
    (hα : 0 < α) {f : E → ℝ} (hf : IsCaloricOnUpperHalfSpace (heatExtension f)) :
    MemHeatCarlesonInitial α ⊤ f ↔ MemHomBesovNegOneInfty f := by
  obtain ⟨C, _, hle⟩ := homBesovNegOneInftySeminorm_le_heatCarlesonInitialSeminorm_top (E := E) α
  constructor
  · rintro ⟨hm, hfin⟩
    exact ⟨hm, (hle hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩
  · rintro ⟨hm, hfin⟩
    exact ⟨hm, (heatCarlesonInitialSeminorm_le_homBesovNegOneInftySeminorm hα ⊤ f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩

/-- **Monotonicity of scaling-critical initial-data seminorms** (`thm:uhc-thermic-besov`(iv)):
for `γ ≤ α` and any horizon `T : ℝ≥0∞`, `‖f‖_{n + 2α, -1, T} ≤ ‖f‖_{n + 2γ, -1, T}`. -/
theorem heatCarlesonInitialSeminorm_mono {γ α : ℝ} (hγα : γ ≤ α) (T : ℝ≥0∞) (f : E → ℝ) :
    heatCarlesonInitialSeminorm α T f ≤ heatCarlesonInitialSeminorm γ T f := by
  refine ennreal_le_of_sq_le ?_
  rw [heatCarlesonInitialSeminorm_sq_le_iff]; intro x₀ r hr hrT
  refine le_trans ?_ (le_heatCarlesonInitialSeminorm_sq (α := γ) x₀ hr hrT)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw := rpow_mono_weight (n := (finrank ℝ E : ℝ)) hγα hr ht
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg |heatExtension f y t|)]

end ThermicBesov

end MeasureTheory
