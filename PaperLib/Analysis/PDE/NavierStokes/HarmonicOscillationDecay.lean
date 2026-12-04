module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.PressureDecay
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Harmonic $L^{3/2}$ Oscillation Decay on Three-Dimensional Parabolic Cylinders

This module establishes elementary $L^{3/2}$ mean-free oscillation inequalities, an explicit
interior gradient estimate for three-dimensional harmonic functions in $L^{3/2}$, ball-level
$L^{3/2}$ oscillation decay at rate $(r / R)^{9/2}$, and parabolic-cylinder decay for
`meanFreePressureD` at rate $(r / R)^{5/2}$ under slicewise harmonicity. All results are proved
under standard Lean axioms.

## Main declarations

* `IncompressibleNavierStokes.rpow_three_halves_add_le`:
  sharp convexity bound $|a + b|^{3/2} \le 2^{1/2} (|a|^{3/2} + |b|^{3/2})$.
* `IncompressibleNavierStokes.rpow_three_halves_sub_le`:
  sharp convexity bound $|a - b|^{3/2} \le 2^{1/2} (|a|^{3/2} + |b|^{3/2})$.
* `IncompressibleNavierStokes.setIntegral_ball_sub_average_rpow_three_halves_le`:
  quasi-minimality of the ball average in $L^{3/2}$ with sharp factor $2^{3/2}$.
* `IncompressibleNavierStokes.meanFreePressureD_mono_scale`:
  scale monotonicity
  $D_{\mathrm{mf}}(\pi; z_0, r) \le 2^{3/2} (R / r)^2 D_{\mathrm{mf}}(\pi; z_0, R)$.
* `IncompressibleNavierStokes.meanFreePressureD_le_const_mul_scaledPressureD`:
  comparison $D_{\mathrm{mf}}(\pi; z_0, r) \le 2^{3/2} D(\pi; z_0, r)$.
* `IncompressibleNavierStokes.harmonicGradL32Const`,
  `IncompressibleNavierStokes.harmonic_norm_fderiv_le_l32`:
  interior gradient bound on $B(x_0, R/2)$ in terms of the $L^{3/2}$ oscillation on $B(x_0, R)$.
* `IncompressibleNavierStokes.harmonicBallOscConst`,
  `IncompressibleNavierStokes.harmonic_ball_oscillation_l32_le`:
  spatial $L^{3/2}$ oscillation decay at rate $(r / R)^{9/2}$ for $0 < r \le R/2$.
* `IncompressibleNavierStokes.harmonicCylDecayConst`,
  `IncompressibleNavierStokes.meanFreePressureD_harmonic_decay`:
  parabolic-cylinder decay
  $D_{\mathrm{mf}}(h; z_0, r) \le C (r / R)^{5/2} D_{\mathrm{mf}}(h; z_0, R)$
  for slicewise harmonic functions on $Q(z_0, R)$.

## Source correspondence

* Classical interior gradient estimates and $L^{3/2}$ Campanato-type oscillation decay for
  three-dimensional harmonic functions on Euclidean balls and backward parabolic cylinders.
-/

public section
noncomputable section

namespace IncompressibleNavierStokes

open MeasureTheory Metric Set Filter InnerProductSpace
open scoped ENNReal

/-! ### Elementary $L^{3/2}$ and mean-free oscillation inequalities -/

/-- Sharp convexity inequality $|a + b|^{3/2} \le 2^{1/2} (|a|^{3/2} + |b|^{3/2})$
on $\mathbb{R}$. -/
theorem rpow_three_halves_add_le (a b : ℝ) :
    |a + b| ^ (3 / 2 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ)) := by
  have hconv := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).2
    (show |a| ∈ Ici (0 : ℝ) from abs_nonneg a)
    (show |b| ∈ Ici (0 : ℝ) from abs_nonneg b)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hhalf_nn : 0 ≤ (1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b| := by positivity
  have hsum : |a + b| ≤ 2 * ((1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b|) := by
    linarith [abs_add_le a b]
  have hpow : (2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
    ring
  calc |a + b| ^ (3 / 2 : ℝ)
      ≤ (2 * ((1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b|)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hsum (by norm_num)
    _ = 2 ^ (3 / 2 : ℝ) * ((1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b|) ^ (3 / 2 : ℝ) :=
        Real.mul_rpow (by norm_num) hhalf_nn
    _ ≤ 2 ^ (3 / 2 : ℝ) * ((1 / 2 : ℝ) * |a| ^ (3 / 2 : ℝ) +
          (1 / 2 : ℝ) * |b| ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = (2 ^ (3 / 2 : ℝ) * (1 / 2 : ℝ)) * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ)) := by ring
    _ = 2 ^ (1 / 2 : ℝ) * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ)) := by rw [hpow]

/-- Sharp convexity inequality $|a - b|^{3/2} \le 2^{1/2} (|a|^{3/2} + |b|^{3/2})$
on $\mathbb{R}$. -/
theorem rpow_three_halves_sub_le (a b : ℝ) :
    |a - b| ^ (3 / 2 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ)) := by
  simpa only [sub_eq_add_neg, abs_neg] using rpow_three_halves_add_le a (-b)

private lemma volume_real_ball_vec3 (x₀ : Vec3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x₀ r) = r ^ 3 * volume.real (ball (0 : Vec3) 1) := by
  have hfin : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  rw [Measure.real_def, Measure.addHaar_ball volume x₀ hr, hfin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr 3), Measure.real_def]

private lemma volume_real_unitBall_pos : 0 < volume.real (ball (0 : Vec3) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : Vec3) zero_lt_one).ne' measure_ball_lt_top.ne

private lemma volume_real_ball_pos (x₀ : Vec3) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x₀ r) := by
  rw [volume_real_ball_vec3 x₀ hr.le]
  exact mul_pos (pow_pos hr 3) volume_real_unitBall_pos

private lemma holder_abs_ball_l32 {x₀ : Vec3} {r : ℝ} {f : Vec3 → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (ball x₀ r)))
    (hint : IntegrableOn (fun x ↦ |f x| ^ (3 / 2 : ℝ)) (ball x₀ r) volume) :
    IntegrableOn f (ball x₀ r) volume ∧
      (∫ x in ball x₀ r, |f x|) ≤
        volume.real (ball x₀ r) ^ (1 / 3 : ℝ) *
          (∫ x in ball x₀ r, |f x| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hf_mem : MemLp (fun x ↦ |f x|) (ENNReal.ofReal (3 / 2)) (volume.restrict (ball x₀ r)) := by
    rw [← integrable_norm_rpow_iff (continuous_abs.comp_aestronglyMeasurable hm)
      (by norm_num) ENNReal.ofReal_ne_top]
    refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_abs,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hf_abs_int : IntegrableOn (fun x ↦ |f x|) (ball x₀ r) volume :=
    hf_mem.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  refine ⟨hf_abs_int.mono' hm (Filter.Eventually.of_forall fun _ ↦ le_rfl), ?_⟩
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    hf_mem (memLp_const 1)
  have hmeas : (volume.restrict (ball x₀ r)).real Set.univ = volume.real (ball x₀ r) := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, hmeas,
    show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hhold
  simpa [mul_comm] using hhold

private lemma integrableOn_ball_sub_const_rpow_three_halves {x₀ : Vec3} {r : ℝ} {f : Vec3 → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (ball x₀ r)))
    (hint : IntegrableOn (fun x ↦ |f x| ^ (3 / 2 : ℝ)) (ball x₀ r) volume) (c : ℝ) :
    IntegrableOn (fun x ↦ |f x - c| ^ (3 / 2 : ℝ)) (ball x₀ r) volume := by
  have hm_sub : AEStronglyMeasurable (fun x ↦ |f x - c| ^ (3 / 2 : ℝ))
      (volume.restrict (ball x₀ r)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable (hm.sub aestronglyMeasurable_const))
  have hc_int : IntegrableOn (fun _ : Vec3 ↦ |c| ^ (3 / 2 : ℝ)) (ball x₀ r) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  refine ((hint.add hc_int).const_mul (2 ^ (1 / 2 : ℝ))).mono' hm_sub
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact rpow_three_halves_sub_le (f x) c

private lemma setIntegral_ball_sub_average_rpow_three_halves_zero {x₀ : Vec3} {r : ℝ}
    (hr : 0 < r) {g : Vec3 → ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (ball x₀ r)))
    (hint : IntegrableOn (fun x ↦ |g x| ^ (3 / 2 : ℝ)) (ball x₀ r) volume) :
    ∫ x in ball x₀ r, |g x - ⨍ y in ball x₀ r, g y| ^ (3 / 2 : ℝ) ≤
      2 ^ (3 / 2 : ℝ) * ∫ x in ball x₀ r, |g x| ^ (3 / 2 : ℝ) := by
  set m : ℝ := ⨍ y in ball x₀ r, g y
  set V : ℝ := volume.real (ball x₀ r)
  set I : ℝ := ∫ x in ball x₀ r, |g x| ^ (3 / 2 : ℝ)
  have hV_pos : 0 < V := volume_real_ball_pos x₀ hr
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hm_abs : |m| ≤ V⁻¹ * (V ^ (1 / 3 : ℝ) * I ^ (2 / 3 : ℝ)) := by
    rw [show m = V⁻¹ * ∫ y in ball x₀ r, g y by
      simp only [m, V, setAverage_eq, smul_eq_mul], abs_mul,
      abs_of_pos (inv_pos.mpr hV_pos)]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_le_integral_abs.trans (holder_abs_ball_l32 hm hint).2)
      (inv_nonneg.mpr hV_pos.le)
  have hm_rpow : V * |m| ^ (3 / 2 : ℝ) ≤ I := by
    have hrpow := Real.rpow_le_rpow (abs_nonneg m) hm_abs (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hV_simp : (V⁻¹ * (V ^ (1 / 3 : ℝ) * I ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ) = V⁻¹ * I := by
      rw [Real.mul_rpow (inv_nonneg.mpr hV_pos.le) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hV_pos.le _) (Real.rpow_nonneg hI_nn _),
        ← Real.rpow_mul hV_pos.le, ← Real.rpow_mul hI_nn,
        show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num,
        show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one, Real.inv_rpow hV_pos.le,
        show V ^ (3 / 2 : ℝ) = V * V ^ (1 / 2 : ℝ) by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hV_pos, Real.rpow_one]]
      have hV12 : V ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hV_pos _).ne'
      field_simp [hV_pos.ne', hV12]
    rw [hV_simp] at hrpow
    exact (mul_le_mul_of_nonneg_left hrpow hV_pos.le).trans_eq (mul_inv_cancel_left₀ hV_pos.ne' I)
  have hm_int : IntegrableOn (fun _ : Vec3 ↦ |m| ^ (3 / 2 : ℝ)) (ball x₀ r) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hsub_int : IntegrableOn (fun x ↦ |g x - m| ^ (3 / 2 : ℝ)) (ball x₀ r) volume :=
    integrableOn_ball_sub_const_rpow_three_halves hm hint m
  have h1 : (∫ x in ball x₀ r, |g x - m| ^ (3 / 2 : ℝ)) ≤
      ∫ x in ball x₀ r, 2 ^ (1 / 2 : ℝ) * (|g x| ^ (3 / 2 : ℝ) + |m| ^ (3 / 2 : ℝ)) :=
    setIntegral_mono_on hsub_int ((hint.add hm_int).const_mul _) measurableSet_ball
      fun x _ ↦ rpow_three_halves_sub_le (g x) m
  have h2 : (∫ x in ball x₀ r, 2 ^ (1 / 2 : ℝ) * (|g x| ^ (3 / 2 : ℝ) + |m| ^ (3 / 2 : ℝ))) =
      2 ^ (1 / 2 : ℝ) * (I + V * |m| ^ (3 / 2 : ℝ)) := by
    rw [integral_const_mul, integral_add hint hm_int, setIntegral_const, smul_eq_mul]
  have hpow : (2 : ℝ) ^ (1 / 2 : ℝ) * 2 = 2 ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
  calc ∫ x in ball x₀ r, |g x - m| ^ (3 / 2 : ℝ)
      ≤ 2 ^ (1 / 2 : ℝ) * (I + V * |m| ^ (3 / 2 : ℝ)) := h1.trans_eq h2
    _ ≤ 2 ^ (1 / 2 : ℝ) * (I + I) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hm_rpow) (by positivity)
    _ = (2 ^ (1 / 2 : ℝ) * 2) * I := by ring
    _ = 2 ^ (3 / 2 : ℝ) * I := by rw [hpow]

/-- Quasi-minimality of the ball average in $L^{3/2}$: subtracting the average over $B(x_0, r)$
increases the $L^{3/2}$ integral by at most the sharp factor $2^{3/2}$ relative to subtracting
any constant $c \in \mathbb{R}$. -/
theorem setIntegral_ball_sub_average_rpow_three_halves_le {f : Vec3 → ℝ} {x₀ : Vec3} {r : ℝ}
    (hr : 0 < r) (hm : AEStronglyMeasurable f (volume.restrict (ball x₀ r)))
    (hint : IntegrableOn (fun x ↦ |f x| ^ (3 / 2 : ℝ)) (ball x₀ r) volume) (c : ℝ) :
    ∫ x in ball x₀ r, |f x - ⨍ y in ball x₀ r, f y| ^ (3 / 2 : ℝ) ≤
      2 ^ (3 / 2 : ℝ) * ∫ x in ball x₀ r, |f x - c| ^ (3 / 2 : ℝ) := by
  have hf_int : IntegrableOn f (ball x₀ r) volume := (holder_abs_ball_l32 hm hint).1
  have hpos : volume (ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hfin : volume (ball x₀ r) ≠ (⊤ : ℝ≥0∞) := measure_ball_lt_top.ne
  have havg : (⨍ y in ball x₀ r, (f y - c)) = (⨍ y in ball x₀ r, f y) - c := by
    rw [setAverage_fun_sub hf_int (integrableOn_const (hs := hfin)), setAverage_const hpos hfin]
  have hfun : (fun x ↦ |f x - ⨍ y in ball x₀ r, f y| ^ (3 / 2 : ℝ)) =
      fun x ↦ |(f x - c) - ⨍ y in ball x₀ r, (f y - c)| ^ (3 / 2 : ℝ) := by
    ext x; rw [havg, sub_sub_sub_cancel_right]
  rw [hfun]
  exact setIntegral_ball_sub_average_rpow_three_halves_zero hr
    (hm.sub aestronglyMeasurable_const)
    (integrableOn_ball_sub_const_rpow_three_halves hm hint c)

private lemma integrable_meanFree_parabolicCyl {π : Spacetime3 → ℝ} {z₀ : Spacetime3} {r : ℝ}
    (hr : 0 < r)
    (hm : AEStronglyMeasurable π (volume.restrict (parabolicCyl z₀ r)))
    (hint : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (parabolicCyl z₀ r) volume) :
    Integrable
      (fun z : Spacetime3 ↦ |π z - ⨍ x in ball z₀.1 r, π (x, z.2)| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2))) := by
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ r) =
      (volume.restrict (ball z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2)) := by
    rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hm' : AEStronglyMeasurable π
      ((volume.restrict (ball z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2))) :=
    hprod ▸ hm
  have hint' : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2))) :=
    hprod ▸ hint.integrable
  have havg_m : AEStronglyMeasurable (fun t : ℝ ↦ ⨍ x in ball z₀.1 r, π (x, t))
      (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2)) := by
    have heq : (fun t : ℝ ↦ ⨍ x in ball z₀.1 r, π (x, t)) =
        (volume.real (ball z₀.1 r))⁻¹ • fun t ↦ ∫ x in ball z₀.1 r, π (x, t) :=
      funext fun t ↦ setAverage_eq (μ := volume) (f := fun x ↦ π (x, t)) (ball z₀.1 r)
    rw [heq]
    exact hm'.prod_swap.integral_prod_right'.const_smul _
  have hdiff_m : AEStronglyMeasurable
      (fun z : Spacetime3 ↦ |π z - ⨍ x in ball z₀.1 r, π (x, z.2)| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2))) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable (hm'.sub havg_m.comp_snd))
  have hπ_sl := ((integrable_prod_iff' hint'.aestronglyMeasurable).mp hint').1
  have hπ_msl : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      AEStronglyMeasurable (fun x ↦ π (x, t)) (volume.restrict (ball z₀.1 r)) :=
    hm'.prod_swap.prodMk_left
  rw [integrable_prod_iff' hdiff_m]
  refine ⟨(hπ_msl.and hπ_sl).mono fun t ⟨hmt, hint_t⟩ ↦ ?_, ?_⟩
  · exact integrableOn_ball_sub_const_rpow_three_halves hmt hint_t (⨍ y in ball z₀.1 r, π (y, t))
  refine (hint'.integral_prod_right.const_mul (2 ^ (3 / 2 : ℝ))).mono'
    hdiff_m.prod_swap.norm.integral_prod_right' ((hπ_msl.and hπ_sl).mono fun t ⟨hmt, hint_t⟩ ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hnorm_eq : (∫ x in ball z₀.1 r,
        ‖|π (x, t) - ⨍ y in ball z₀.1 r, π (y, t)| ^ (3 / 2 : ℝ)‖) =
      ∫ x in ball z₀.1 r, |π (x, t) - ⨍ y in ball z₀.1 r, π (y, t)| ^ (3 / 2 : ℝ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _))
  rw [hnorm_eq]
  exact setIntegral_ball_sub_average_rpow_three_halves_zero hr hmt hint_t

private lemma meanFreePressureD_eq_iterated {π : Spacetime3 → ℝ} {z₀ : Spacetime3} {r : ℝ}
    (hr : 0 < r)
    (hm : AEStronglyMeasurable π (volume.restrict (parabolicCyl z₀ r)))
    (hint : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (parabolicCyl z₀ r) volume) :
    meanFreePressureD π z₀ r = (r ^ 2)⁻¹ * ∫ t in Ioo (z₀.2 - r ^ 2) z₀.2,
      ∫ x in ball z₀.1 r, |π (x, t) - ⨍ y in ball z₀.1 r, π (y, t)| ^ (3 / 2 : ℝ) := by
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ r) =
      (volume.restrict (ball z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2)) := by
    rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_restrict]
  rw [meanFreePressureD_def]
  simp only [euclidBall_def]
  congr 1
  exact hprod ▸ integral_prod_symm _ (integrable_meanFree_parabolicCyl hr hm hint)

/-- Scale monotonicity of `meanFreePressureD`: shrinking the radius from $R$ to $r \in (0, R]$
increases $D_{\mathrm{mf}}$ by at most $2^{3/2} (R / r)^2$. -/
theorem meanFreePressureD_mono_scale {π : Spacetime3 → ℝ} {z₀ : Spacetime3} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hm : AEStronglyMeasurable π (volume.restrict (parabolicCyl z₀ R)))
    (hint : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (parabolicCyl z₀ R) volume) :
    meanFreePressureD π z₀ r ≤ 2 ^ (3 / 2 : ℝ) * (R / r) ^ 2 * meanFreePressureD π z₀ R := by
  have hR : 0 < R := hr.trans_le hrR
  have hsub_cyl : parabolicCyl z₀ r ⊆ parabolicCyl z₀ R := parabolicCyl_mono z₀ hr.le hrR
  have hm_r : AEStronglyMeasurable π (volume.restrict (parabolicCyl z₀ r)) :=
    hm.mono_measure (Measure.restrict_mono hsub_cyl le_rfl)
  have hint_r : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (parabolicCyl z₀ r) volume :=
    hint.mono_set hsub_cyl
  rw [meanFreePressureD_eq_iterated hr hm_r hint_r, meanFreePressureD_eq_iterated hR hm hint]
  have hprodR : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ R) =
      (volume.restrict (ball z₀.1 R)).prod (volume.restrict (Ioo (z₀.2 - R ^ 2) z₀.2)) := by
    rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hsub_Ioo : Ioo (z₀.2 - r ^ 2) z₀.2 ⊆ Ioo (z₀.2 - R ^ 2) z₀.2 :=
    Ioo_subset_Ioo (sub_le_sub_left (pow_le_pow_left₀ hr.le hrR 2) _) le_rfl
  have hsub_ball : ball z₀.1 r ⊆ ball z₀.1 R := ball_subset_ball hrR
  have hint_mf_r := integrable_meanFree_parabolicCyl hr hm_r hint_r
  have hint_mf_R := integrable_meanFree_parabolicCyl hR hm hint
  have hmR' : AEStronglyMeasurable π
      ((volume.restrict (ball z₀.1 R)).prod (volume.restrict (Ioo (z₀.2 - R ^ 2) z₀.2))) :=
    hprodR ▸ hm
  have hintR' : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball z₀.1 R)).prod (volume.restrict (Ioo (z₀.2 - R ^ 2) z₀.2))) :=
    hprodR ▸ hint.integrable
  have hπ_sl_R := ((integrable_prod_iff' hintR'.aestronglyMeasurable).mp hintR').1
  have hπ_msl_R : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - R ^ 2) z₀.2),
      AEStronglyMeasurable (fun x ↦ π (x, t)) (volume.restrict (ball z₀.1 R)) :=
    hmR'.prod_swap.prodMk_left
  have hmf_sl_R := ((integrable_prod_iff' hint_mf_R.aestronglyMeasurable).mp hint_mf_R).1
  have hslice_ae : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      (∫ x in ball z₀.1 r, |π (x, t) - ⨍ y in ball z₀.1 r, π (y, t)| ^ (3 / 2 : ℝ)) ≤
        2 ^ (3 / 2 : ℝ) *
          ∫ x in ball z₀.1 R, |π (x, t) - ⨍ y in ball z₀.1 R, π (y, t)| ^ (3 / 2 : ℝ) := by
    refine (ae_restrict_of_ae_restrict_of_subset hsub_Ioo
      (hπ_msl_R.and (hπ_sl_R.and hmf_sl_R))).mono fun t ⟨hmt, hint_t, hmf_t⟩ ↦ ?_
    have h1 := setIntegral_ball_sub_average_rpow_three_halves_le hr
      (hmt.mono_measure (Measure.restrict_mono hsub_ball le_rfl))
      (IntegrableOn.mono_set hint_t hsub_ball) (⨍ y in ball z₀.1 R, π (y, t))
    have h2 : (∫ x in ball z₀.1 r, |π (x, t) - ⨍ y in ball z₀.1 R, π (y, t)| ^ (3 / 2 : ℝ)) ≤
        ∫ x in ball z₀.1 R, |π (x, t) - ⨍ y in ball z₀.1 R, π (y, t)| ^ (3 / 2 : ℝ) :=
      setIntegral_mono_set hmf_t
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsub_ball.eventuallySubset
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hint_t_r : IntegrableOn
      (fun t ↦ ∫ x in ball z₀.1 r, |π (x, t) - ⨍ y in ball z₀.1 r, π (y, t)| ^ (3 / 2 : ℝ))
      (Ioo (z₀.2 - r ^ 2) z₀.2) volume :=
    hint_mf_r.integral_prod_right
  have hint_t_R : IntegrableOn
      (fun t ↦ ∫ x in ball z₀.1 R, |π (x, t) - ⨍ y in ball z₀.1 R, π (y, t)| ^ (3 / 2 : ℝ))
      (Ioo (z₀.2 - R ^ 2) z₀.2) volume :=
    hint_mf_R.integral_prod_right
  have htime_le : (∫ t in Ioo (z₀.2 - r ^ 2) z₀.2,
        ∫ x in ball z₀.1 r, |π (x, t) - ⨍ y in ball z₀.1 r, π (y, t)| ^ (3 / 2 : ℝ)) ≤
      2 ^ (3 / 2 : ℝ) * ∫ t in Ioo (z₀.2 - R ^ 2) z₀.2,
        ∫ x in ball z₀.1 R, |π (x, t) - ⨍ y in ball z₀.1 R, π (y, t)| ^ (3 / 2 : ℝ) := by
    have h1 := integral_mono_ae hint_t_r ((hint_t_R.mono_set hsub_Ioo).const_mul (2 ^ (3 / 2 : ℝ)))
      hslice_ae
    rw [integral_const_mul] at h1
    have h2 : (∫ t in Ioo (z₀.2 - r ^ 2) z₀.2,
          ∫ x in ball z₀.1 R, |π (x, t) - ⨍ y in ball z₀.1 R, π (y, t)| ^ (3 / 2 : ℝ)) ≤
        ∫ t in Ioo (z₀.2 - R ^ 2) z₀.2,
          ∫ x in ball z₀.1 R, |π (x, t) - ⨍ y in ball z₀.1 R, π (y, t)| ^ (3 / 2 : ℝ) :=
      setIntegral_mono_set hint_t_R
        (Filter.Eventually.of_forall fun _ ↦
          setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsub_Ioo.eventuallySubset
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hscale : (r ^ 2)⁻¹ * (2 ^ (3 / 2 : ℝ) * ∫ t in Ioo (z₀.2 - R ^ 2) z₀.2,
        ∫ x in ball z₀.1 R, |π (x, t) - ⨍ y in ball z₀.1 R, π (y, t)| ^ (3 / 2 : ℝ)) =
      2 ^ (3 / 2 : ℝ) * (R / r) ^ 2 * ((R ^ 2)⁻¹ * ∫ t in Ioo (z₀.2 - R ^ 2) z₀.2,
        ∫ x in ball z₀.1 R, |π (x, t) - ⨍ y in ball z₀.1 R, π (y, t)| ^ (3 / 2 : ℝ)) := by
    field_simp [hr.ne', hR.ne']
  exact (mul_le_mul_of_nonneg_left htime_le (inv_nonneg.mpr (sq_nonneg r))).trans_eq hscale

/-- Direct comparison $D_{\mathrm{mf}}(\pi; z_0, r) \le 2^{3/2} D(\pi; z_0, r)$ between the
mean-free and uncentered scaled $L^{3/2}$ pressure functionals. -/
theorem meanFreePressureD_le_const_mul_scaledPressureD {π : Spacetime3 → ℝ} {z₀ : Spacetime3}
    {r : ℝ} (hr : 0 < r)
    (hm : AEStronglyMeasurable π (volume.restrict (parabolicCyl z₀ r)))
    (hint : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (parabolicCyl z₀ r) volume) :
    meanFreePressureD π z₀ r ≤ 2 ^ (3 / 2 : ℝ) * scaledPressureD π z₀ r := by
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ r) =
      (volume.restrict (ball z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2)) := by
    rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hm' : AEStronglyMeasurable π
      ((volume.restrict (ball z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2))) :=
    hprod ▸ hm
  have hint' : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2))) :=
    hprod ▸ hint.integrable
  have hint_mf := integrable_meanFree_parabolicCyl hr hm hint
  rw [meanFreePressureD_eq_iterated hr hm hint, scaledPressureD_apply,
    show (∫ z in parabolicCyl z₀ r, |π z| ^ (3 / 2 : ℝ)) =
      ∫ t in Ioo (z₀.2 - r ^ 2) z₀.2, ∫ x in ball z₀.1 r, |π (x, t)| ^ (3 / 2 : ℝ) from
      hprod ▸ integral_prod_symm _ hint']
  have hπ_sl := ((integrable_prod_iff' hint'.aestronglyMeasurable).mp hint').1
  have hπ_msl : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      AEStronglyMeasurable (fun x ↦ π (x, t)) (volume.restrict (ball z₀.1 r)) :=
    hm'.prod_swap.prodMk_left
  have hslice_ae : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      (∫ x in ball z₀.1 r, |π (x, t) - ⨍ y in ball z₀.1 r, π (y, t)| ^ (3 / 2 : ℝ)) ≤
        2 ^ (3 / 2 : ℝ) * ∫ x in ball z₀.1 r, |π (x, t)| ^ (3 / 2 : ℝ) :=
    (hπ_msl.and hπ_sl).mono fun t ⟨hmt, hint_t⟩ ↦
      setIntegral_ball_sub_average_rpow_three_halves_zero hr hmt hint_t
  have htime := integral_mono_ae hint_mf.integral_prod_right
    (hint'.integral_prod_right.const_mul (2 ^ (3 / 2 : ℝ))) hslice_ae
  rw [integral_const_mul] at htime
  have hle := mul_le_mul_of_nonneg_left htime (inv_nonneg.mpr (sq_nonneg r))
  linarith

/-! ### Interior gradient estimate for 3D harmonic functions in $L^{3/2}$ -/

/-- Explicit positive constant in the interior $L^{3/2}$ gradient estimate for three-dimensional
harmonic functions on $B(x_0, R/2) \subset B(x_0, R)$. -/
def harmonicGradL32Const : ℝ :=
  12288 * volume.real (ball (0 : Vec3) 1) ^ (-(2 / 3 : ℝ))

/-- Definitional formula for `harmonicGradL32Const`. -/
lemma harmonicGradL32Const_def :
    harmonicGradL32Const = 12288 * volume.real (ball (0 : Vec3) 1) ^ (-(2 / 3 : ℝ)) := by
  rw [harmonicGradL32Const]

/-- Positivity of `harmonicGradL32Const`. -/
@[simp]
theorem harmonicGradL32Const_pos : 0 < harmonicGradL32Const := by
  rw [harmonicGradL32Const_def]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos volume_real_unitBall_pos _)

/-- Interior gradient estimate for a three-dimensional harmonic function in $L^{3/2}$:
for any $c \in \mathbb{R}$ and any $x \in B(x_0, R/2)$,
$\|D h(x)\| \le C_{\mathrm{grad}} R^{-3} \left(\int_{B(x_0, R)} |h - c|^{3/2}\right)^{2/3}$. -/
theorem harmonic_norm_fderiv_le_l32 {x₀ : Vec3} {R : ℝ} (hR : 0 < R)
    {h : Vec3 → ℝ} (hh : HarmonicOnNhd h (ball x₀ R)) (c : ℝ)
    (hint : IntegrableOn (fun x ↦ |h x - c| ^ (3 / 2 : ℝ)) (ball x₀ R) volume)
    {x : Vec3} (hx : x ∈ ball x₀ (R / 2)) :
    ‖fderiv ℝ h x‖ ≤
      harmonicGradL32Const * R ^ (-3 : ℝ) *
        (∫ y in ball x₀ R, |h y - c| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  let u : Vec3 → ℝ := fun z ↦ h z - c
  have hu_harm : HarmonicOnNhd u (ball x₀ R) := hh.sub (harmonicOnNhd_const c)
  have hu_m : AEStronglyMeasurable u (volume.restrict (ball x₀ R)) :=
    hu_harm.continuousOn.aestronglyMeasurable measurableSet_ball
  obtain ⟨hu_int, hu_l1_le⟩ := holder_abs_ball_l32 hu_m hint
  set ω₃ : ℝ := volume.real (ball (0 : Vec3) 1)
  set I : ℝ := ∫ y in ball x₀ R, |h y - c| ^ (3 / 2 : ℝ)
  have hω_pos : 0 < ω₃ := volume_real_unitBall_pos
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  set M : ℝ := 64 * ω₃ ^ (-(2 / 3 : ℝ)) * R ^ (-2 : ℝ) * I ^ (2 / 3 : ℝ)
  have hvol_factor :
      (volume.real (ball (0 : Vec3) (R / 4)))⁻¹ * volume.real (ball x₀ R) ^ (1 / 3 : ℝ) =
        64 * ω₃ ^ (-(2 / 3 : ℝ)) * R ^ (-2 : ℝ) := by
    rw [volume_real_ball_vec3 (0 : Vec3) (by positivity), volume_real_ball_vec3 x₀ hR.le,
      Real.mul_rpow (pow_nonneg hR.le 3) hω_pos.le,
      ← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le,
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
    have hω_exp : ω₃⁻¹ * ω₃ ^ (1 / 3 : ℝ) = ω₃ ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one ω₃, ← Real.rpow_add hω_pos]; norm_num
    have hR_exp : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
    rw [hR_exp, ← hω_exp]
    dsimp only [ω₃]
    field_simp [hR.ne', volume_real_unitBall_pos.ne']
    norm_num
  have hsub_2rho : ball x (2 * (R / 8)) ⊆ ball x₀ R := by
    intro y hy
    rw [mem_ball] at hx hy ⊢
    calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
      _ < 2 * (R / 8) + R / 2 := add_lt_add hy hx
      _ < R := by linarith
  have hM : ∀ y ∈ ball x (2 * (R / 8)), ‖u y‖ ≤ M := by
    intro y hy
    have hcl_sub : closedBall y (R / 4) ⊆ ball x₀ R := by
      intro z hz
      rw [mem_closedBall] at hz
      rw [mem_ball] at hx hy ⊢
      calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
        _ ≤ dist z y + (dist y x + dist x x₀) := add_le_add le_rfl (dist_triangle y x x₀)
        _ < R / 4 + (2 * (R / 8) + R / 2) := add_lt_add_of_le_of_lt hz (add_lt_add hy hx)
        _ = R := by ring
    have h1 := hu_harm.norm_le_inv_measureReal_mul_integral_norm hu_int
      (by positivity : 0 < R / 4) hcl_sub
    have h2 : (∫ z in ball x₀ R, ‖u z‖) ≤
        volume.real (ball x₀ R) ^ (1 / 3 : ℝ) * I ^ (2 / 3 : ℝ) := by
      simpa only [Real.norm_eq_abs] using hu_l1_le
    calc ‖u y‖ ≤ (volume.real (ball (0 : Vec3) (R / 4)))⁻¹ * ∫ z in ball x₀ R, ‖u z‖ := h1
      _ ≤ (volume.real (ball (0 : Vec3) (R / 4)))⁻¹ *
            (volume.real (ball x₀ R) ^ (1 / 3 : ℝ) * I ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr measureReal_nonneg)
      _ = ((volume.real (ball (0 : Vec3) (R / 4)))⁻¹ *
            volume.real (ball x₀ R) ^ (1 / 3 : ℝ)) * I ^ (2 / 3 : ℝ) := by ring
      _ = M := by rw [hvol_factor]
  have hgrad := (hu_harm.mono hsub_2rho).norm_fderiv_le_of_norm_le hM (by positivity : 0 < R / 8)
  have hfderiv_eq : fderiv ℝ u x = fderiv ℝ h x := fderiv_sub_const c
  rw [hfderiv_eq, finrank_euclideanSpace_fin] at hgrad
  refine hgrad.trans_eq ?_
  rw [harmonicGradL32Const_def]
  have hR_neg2 : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
  have hR_neg3 : R ^ (-3 : ℝ) = (R ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
  dsimp only [M, ω₃]
  rw [hR_neg2, hR_neg3]
  field_simp [hR.ne']
  norm_num
  ring

/-! ### Ball-level $L^{3/2}$ oscillation decay at rate $(r / R)^{9/2}$ -/

/-- Explicit dimensionless positive constant in the three-dimensional harmonic $L^{3/2}$
ball-oscillation decay inequality. -/
def harmonicBallOscConst : ℝ := (24576 : ℝ) ^ (3 / 2 : ℝ)

/-- Definitional formula for `harmonicBallOscConst`. -/
lemma harmonicBallOscConst_def : harmonicBallOscConst = (24576 : ℝ) ^ (3 / 2 : ℝ) := by
  rw [harmonicBallOscConst]

/-- Positivity of `harmonicBallOscConst`. -/
@[simp]
theorem harmonicBallOscConst_pos : 0 < harmonicBallOscConst := by
  rw [harmonicBallOscConst_def]
  positivity

/-- Spatial $L^{3/2}$ oscillation decay for a three-dimensional harmonic function:
for $0 < r \le R / 2$ and any constant $c \in \mathbb{R}$,
$\int_{B(x_0, r)} |h - \fint_{B(x_0, r)} h|^{3/2} \le
  C_{\mathrm{osc}} (r / R)^{9/2} \int_{B(x_0, R)} |h - c|^{3/2}$. -/
theorem harmonic_ball_oscillation_l32_le {x₀ : Vec3} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R / 2)
    {h : Vec3 → ℝ} (hh : HarmonicOnNhd h (ball x₀ R)) (c : ℝ)
    (hint : IntegrableOn (fun x ↦ |h x - c| ^ (3 / 2 : ℝ)) (ball x₀ R) volume) :
    ∫ x in ball x₀ r, |h x - ⨍ y in ball x₀ r, h y| ^ (3 / 2 : ℝ) ≤
      harmonicBallOscConst * (r / R) ^ (9 / 2 : ℝ) *
        ∫ x in ball x₀ R, |h x - c| ^ (3 / 2 : ℝ) := by
  have hR : 0 < R := by linarith
  have hsub_half : ball x₀ r ⊆ ball x₀ (R / 2) := ball_subset_ball hrR
  have hsub_R : ball x₀ r ⊆ ball x₀ R := ball_subset_ball (by linarith)
  set I : ℝ := ∫ y in ball x₀ R, |h y - c| ^ (3 / 2 : ℝ)
  set G : ℝ := harmonicGradL32Const * R ^ (-3 : ℝ) * I ^ (2 / 3 : ℝ)
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hG_nn : 0 ≤ G := mul_nonneg (mul_nonneg harmonicGradL32Const_pos.le
    (Real.rpow_nonneg hR.le _)) (Real.rpow_nonneg hI_nn _)
  have hdiff : ∀ x ∈ ball x₀ r, DifferentiableAt ℝ h x := fun x hx ↦
    (hh.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hsub_R hx))).differentiableAt (by simp)
  have hgrad_bd : ∀ x ∈ ball x₀ r, ‖fderiv ℝ h x‖ ≤ G := fun x hx ↦
    harmonic_norm_fderiv_le_l32 hR hh c hint (hsub_half hx)
  have hosc : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, |h x - h y| ≤ 2 * r * G := by
    intro x hx y hy
    have hmvt := (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le hdiff hgrad_bd hy hx
    rw [Real.norm_eq_abs] at hmvt
    have hxy : ‖x - y‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      have hx' : dist x x₀ < r := mem_ball.mp hx
      have hy' : dist y x₀ < r := mem_ball.mp hy
      linarith [dist_triangle_right x y x₀]
    calc |h x - h y| ≤ G * ‖x - y‖ := hmvt
      _ ≤ G * (2 * r) := mul_le_mul_of_nonneg_left hxy hG_nn
      _ = 2 * r * G := by ring
  have hh_int_r : IntegrableOn h (ball x₀ r) volume := by
    have hu_int : IntegrableOn (fun x ↦ h x - c) (ball x₀ R) volume :=
      (holder_abs_ball_l32
        ((hh.sub (harmonicOnNhd_const c)).continuousOn.aestronglyMeasurable measurableSet_ball)
        hint).1
    have hadd := (hu_int.mono_set hsub_R).add
      (integrableOn_const (C := c) (hs := measure_ball_lt_top.ne))
    exact hadd.congr_fun (fun x _ ↦ sub_add_cancel (h x) c) measurableSet_ball
  have hdev : ∀ x ∈ ball x₀ r, |h x - ⨍ y in ball x₀ r, h y| ≤ 2 * r * G := fun x hx ↦ by
    have hmem := Convex.set_average_mem (convex_closedBall (h x) (2 * r * G))
      isClosed_closedBall (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
      ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
        rw [mem_closedBall, Real.dist_eq, abs_sub_comm]
        exact hosc x hx y hy) hh_int_r
    rwa [mem_closedBall, Real.dist_eq, abs_sub_comm] at hmem
  have hdev_int : IntegrableOn (fun x ↦ |h x - ⨍ y in ball x₀ r, h y| ^ (3 / 2 : ℝ))
      (ball x₀ r) volume := by
    have hm_dev : AEStronglyMeasurable
        (fun x ↦ |h x - ⨍ y in ball x₀ r, h y| ^ (3 / 2 : ℝ)) (volume.restrict (ball x₀ r)) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable
          ((hh.continuousOn.mono hsub_R).aestronglyMeasurable measurableSet_ball
            |>.sub aestronglyMeasurable_const))
    refine (integrableOn_const (C := (2 * r * G) ^ (3 / 2 : ℝ))
      (hs := measure_ball_lt_top.ne)).mono' hm_dev ((ae_restrict_mem measurableSet_ball).mono
        fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hdev x hx) (by norm_num)
  have hint_le : (∫ x in ball x₀ r, |h x - ⨍ y in ball x₀ r, h y| ^ (3 / 2 : ℝ)) ≤
      volume.real (ball x₀ r) * (2 * r * G) ^ (3 / 2 : ℝ) := by
    have h1 := setIntegral_mono_on hdev_int
      (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
      fun x hx ↦ Real.rpow_le_rpow (abs_nonneg _) (hdev x hx) (by norm_num)
    simpa only [setIntegral_const, smul_eq_mul] using h1
  refine hint_le.trans_eq ?_
  set ω₃ : ℝ := volume.real (ball (0 : Vec3) 1)
  have hω_pos : 0 < ω₃ := volume_real_unitBall_pos
  have h2rG : 2 * r * G =
      ((24576 * ω₃ ^ (-(2 / 3 : ℝ))) * (r * R ^ (-3 : ℝ))) * I ^ (2 / 3 : ℝ) := by
    dsimp only [G]
    rw [harmonicGradL32Const_def]
    ring
  rw [volume_real_ball_vec3 x₀ hr.le, h2rG,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hI_nn _),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg hω_pos.le _),
    Real.mul_rpow hr.le (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hω_pos.le, ← Real.rpow_mul hR.le, ← Real.rpow_mul hI_nn,
    show -(2 / 3 : ℝ) * (3 / 2) = -1 by norm_num,
    show (-3 : ℝ) * (3 / 2) = -(9 / 2 : ℝ) by norm_num,
    show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
    Real.rpow_neg_one, Real.rpow_one]
  have hr_exp : r ^ 3 * r ^ (3 / 2 : ℝ) = r ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]; norm_num
  have hrR_exp : r ^ (9 / 2 : ℝ) * R ^ (-(9 / 2 : ℝ)) = (r / R) ^ (9 / 2 : ℝ) := by
    rw [Real.rpow_neg hR.le, Real.div_rpow hr.le hR.le, ← div_eq_mul_inv]
  rw [harmonicBallOscConst_def]
  calc r ^ 3 * ω₃ * ((24576 : ℝ) ^ (3 / 2 : ℝ) * ω₃⁻¹ *
          (r ^ (3 / 2 : ℝ) * R ^ (-(9 / 2 : ℝ))) * I)
      = (24576 : ℝ) ^ (3 / 2 : ℝ) * (ω₃ * ω₃⁻¹) *
          ((r ^ 3 * r ^ (3 / 2 : ℝ)) * R ^ (-(9 / 2 : ℝ))) * I := by ring
    _ = (24576 : ℝ) ^ (3 / 2 : ℝ) * (r / R) ^ (9 / 2 : ℝ) * I := by
        rw [mul_inv_cancel₀ hω_pos.ne', mul_one, hr_exp, hrR_exp]

/-! ### Parabolic-cylinder decay for slicewise harmonic functions -/

/-- Explicit positive constant in the parabolic-cylinder $(r / R)^{5/2}$ decay estimate for
`meanFreePressureD` of slicewise harmonic functions. -/
def harmonicCylDecayConst : ℝ := harmonicBallOscConst

/-- Definitional formula for `harmonicCylDecayConst`. -/
lemma harmonicCylDecayConst_def : harmonicCylDecayConst = harmonicBallOscConst := by
  rw [harmonicCylDecayConst]

/-- Positivity of `harmonicCylDecayConst`. -/
@[simp]
theorem harmonicCylDecayConst_pos : 0 < harmonicCylDecayConst := harmonicBallOscConst_pos

/-- Parabolic-cylinder decay for `meanFreePressureD` of a slicewise harmonic function:
if $h(\cdot, t)$ is harmonic on $B(x_0, R)$ for a.e. $t \in (t_0 - R^2, t_0)$, then for every
$0 < r \le R / 2$,
$D_{\mathrm{mf}}(h; z_0, r) \le C_{\mathrm{cyl}} (r / R)^{5/2} D_{\mathrm{mf}}(h; z_0, R)$. -/
theorem meanFreePressureD_harmonic_decay
    {h : Spacetime3 → ℝ} {z₀ : Spacetime3} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R / 2)
    (hm : AEStronglyMeasurable h (volume.restrict (parabolicCyl z₀ R)))
    (hint : IntegrableOn (fun z ↦ |h z| ^ (3 / 2 : ℝ)) (parabolicCyl z₀ R) volume)
    (hharm : ∀ᵐ t ∂volume.restrict (Set.Ioo (z₀.2 - R ^ 2) z₀.2),
      HarmonicOnNhd (fun x ↦ h (x, t)) (euclidBall z₀.1 R)) :
    meanFreePressureD h z₀ r ≤
      harmonicCylDecayConst * (r / R) ^ (5 / 2 : ℝ) * meanFreePressureD h z₀ R := by
  have hR : 0 < R := by linarith
  have hr_le_R : r ≤ R := by linarith
  have hsub_cyl : parabolicCyl z₀ r ⊆ parabolicCyl z₀ R := parabolicCyl_mono z₀ hr.le hr_le_R
  have hsub_Ioo : Ioo (z₀.2 - r ^ 2) z₀.2 ⊆ Ioo (z₀.2 - R ^ 2) z₀.2 :=
    Ioo_subset_Ioo (sub_le_sub_left (pow_le_pow_left₀ hr.le hr_le_R 2) _) le_rfl
  have hm_r : AEStronglyMeasurable h (volume.restrict (parabolicCyl z₀ r)) :=
    hm.mono_measure (Measure.restrict_mono hsub_cyl le_rfl)
  have hint_r : IntegrableOn (fun z ↦ |h z| ^ (3 / 2 : ℝ)) (parabolicCyl z₀ r) volume :=
    hint.mono_set hsub_cyl
  rw [meanFreePressureD_eq_iterated hr hm_r hint_r, meanFreePressureD_eq_iterated hR hm hint]
  have hint_mf_r := integrable_meanFree_parabolicCyl hr hm_r hint_r
  have hint_mf_R := integrable_meanFree_parabolicCyl hR hm hint
  have hmf_sl_R := ((integrable_prod_iff' hint_mf_R.aestronglyMeasurable).mp hint_mf_R).1
  have hslice_ae : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      (∫ x in ball z₀.1 r, |h (x, t) - ⨍ y in ball z₀.1 r, h (y, t)| ^ (3 / 2 : ℝ)) ≤
        harmonicBallOscConst * (r / R) ^ (9 / 2 : ℝ) *
          ∫ x in ball z₀.1 R, |h (x, t) - ⨍ y in ball z₀.1 R, h (y, t)| ^ (3 / 2 : ℝ) := by
    refine (ae_restrict_of_ae_restrict_of_subset hsub_Ioo
      (hharm.and hmf_sl_R)).mono fun t ⟨hh_t, hmf_t⟩ ↦ ?_
    rw [euclidBall_def] at hh_t
    exact harmonic_ball_oscillation_l32_le hr hrR hh_t (⨍ y in ball z₀.1 R, h (y, t)) hmf_t
  have hint_t_r : IntegrableOn
      (fun t ↦ ∫ x in ball z₀.1 r, |h (x, t) - ⨍ y in ball z₀.1 r, h (y, t)| ^ (3 / 2 : ℝ))
      (Ioo (z₀.2 - r ^ 2) z₀.2) volume :=
    hint_mf_r.integral_prod_right
  have hint_t_R : IntegrableOn
      (fun t ↦ ∫ x in ball z₀.1 R, |h (x, t) - ⨍ y in ball z₀.1 R, h (y, t)| ^ (3 / 2 : ℝ))
      (Ioo (z₀.2 - R ^ 2) z₀.2) volume :=
    hint_mf_R.integral_prod_right
  have htime_le : (∫ t in Ioo (z₀.2 - r ^ 2) z₀.2,
        ∫ x in ball z₀.1 r, |h (x, t) - ⨍ y in ball z₀.1 r, h (y, t)| ^ (3 / 2 : ℝ)) ≤
      harmonicBallOscConst * (r / R) ^ (9 / 2 : ℝ) * ∫ t in Ioo (z₀.2 - R ^ 2) z₀.2,
        ∫ x in ball z₀.1 R, |h (x, t) - ⨍ y in ball z₀.1 R, h (y, t)| ^ (3 / 2 : ℝ) := by
    have h1 := integral_mono_ae hint_t_r
      ((hint_t_R.mono_set hsub_Ioo).const_mul (harmonicBallOscConst * (r / R) ^ (9 / 2 : ℝ)))
      hslice_ae
    rw [integral_const_mul] at h1
    have h2 : (∫ t in Ioo (z₀.2 - r ^ 2) z₀.2,
          ∫ x in ball z₀.1 R, |h (x, t) - ⨍ y in ball z₀.1 R, h (y, t)| ^ (3 / 2 : ℝ)) ≤
        ∫ t in Ioo (z₀.2 - R ^ 2) z₀.2,
          ∫ x in ball z₀.1 R, |h (x, t) - ⨍ y in ball z₀.1 R, h (y, t)| ^ (3 / 2 : ℝ) :=
      setIntegral_mono_set hint_t_R
        (Filter.Eventually.of_forall fun _ ↦
          setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsub_Ioo.eventuallySubset
    exact h1.trans (mul_le_mul_of_nonneg_left h2
      (mul_nonneg harmonicBallOscConst_pos.le (Real.rpow_nonneg (div_nonneg hr.le hR.le) _)))
  have hscale : (r ^ 2)⁻¹ * (harmonicBallOscConst * (r / R) ^ (9 / 2 : ℝ)) =
      harmonicCylDecayConst * (r / R) ^ (5 / 2 : ℝ) * (R ^ 2)⁻¹ := by
    rw [harmonicCylDecayConst_def,
      show (9 / 2 : ℝ) = 5 / 2 + (2 : ℕ) by norm_num,
      Real.rpow_add (div_pos hr hR), Real.rpow_natCast]
    field_simp [hr.ne', hR.ne']
  calc (r ^ 2)⁻¹ * ∫ t in Ioo (z₀.2 - r ^ 2) z₀.2,
        ∫ x in ball z₀.1 r, |h (x, t) - ⨍ y in ball z₀.1 r, h (y, t)| ^ (3 / 2 : ℝ)
      ≤ (r ^ 2)⁻¹ * (harmonicBallOscConst * (r / R) ^ (9 / 2 : ℝ) *
          ∫ t in Ioo (z₀.2 - R ^ 2) z₀.2,
            ∫ x in ball z₀.1 R, |h (x, t) - ⨍ y in ball z₀.1 R, h (y, t)| ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left htime_le (inv_nonneg.mpr (sq_nonneg r))
    _ = ((r ^ 2)⁻¹ * (harmonicBallOscConst * (r / R) ^ (9 / 2 : ℝ))) *
          ∫ t in Ioo (z₀.2 - R ^ 2) z₀.2,
            ∫ x in ball z₀.1 R, |h (x, t) - ⨍ y in ball z₀.1 R, h (y, t)| ^ (3 / 2 : ℝ) := by ring
    _ = harmonicCylDecayConst * (r / R) ^ (5 / 2 : ℝ) * ((R ^ 2)⁻¹ *
          ∫ t in Ioo (z₀.2 - R ^ 2) z₀.2,
            ∫ x in ball z₀.1 R, |h (x, t) - ⨍ y in ball z₀.1 R, h (y, t)| ^ (3 / 2 : ℝ)) := by
        rw [hscale]; ring

end IncompressibleNavierStokes
end
end
