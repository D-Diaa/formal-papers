module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Convective Force Bounds and Divergence-Free Integration by Parts

Pointwise, mixed-norm $L^{3/2}_t L^{9/8}_x$, and space-time $L^{9/8}$ estimates for the
Navier–Stokes convective force $b = (u \cdot \nabla) u$, together with the divergence-free weak
integration-by-parts identity rewriting $\int_\Omega (w \otimes w) : \nabla \Phi =
-\int_\Omega \langle (w \cdot \nabla) w, \Phi \rangle$.

## Main declarations
* `IncompressibleNavierStokes.sliceConvectiveForce`
* `IncompressibleNavierStokes.convectiveForce`
* `IncompressibleNavierStokes.norm_sliceConvectiveForce_le`
* `IncompressibleNavierStokes.norm_convectiveForce_le`
* `IncompressibleNavierStokes.aestronglyMeasurable_convectiveForce`
* `IncompressibleNavierStokes.integrableOn_Ioo_convectiveForce_l98_rpow`
* `IncompressibleNavierStokes.setIntegral_Ioo_convectiveForce_l98_rpow_le`
* `IncompressibleNavierStokes.integrableOn_parabolicCyl_convectiveForce_rpow`
* `IncompressibleNavierStokes.ae_trace_velGrad_eq_zero_of_isDistributionalDivFreeOn`
* `IncompressibleNavierStokes.integral_convPairing_eq_neg_integral_inner_convectiveForce`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

/-- Spatial-slice convective force $((w \cdot \nabla) w)_i = \sum_j w_j G_{i,j}$ built from a
velocity field $w$ and its spatial velocity-gradient array $G$. -/
def sliceConvectiveForce (w : Vec3 → Vec3) (G : Vec3 → VelGrad3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, w x j * G x i j

@[simp, grind =] lemma sliceConvectiveForce_apply (w : Vec3 → Vec3) (G : Vec3 → VelGrad3)
    (x : Vec3) (i : Fin 3) :
    sliceConvectiveForce w G x i = ∑ j : Fin 3, w x j * G x i j := rfl

/-- Space-time convective force $((u \cdot \nabla) u)_i = \sum_j u_j G_{i,j}$. -/
def convectiveForce (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3) (z : Spacetime3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, u z j * G z i j

@[simp, grind =] lemma convectiveForce_apply (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3)
    (z : Spacetime3) (i : Fin 3) :
    convectiveForce u G z i = ∑ j : Fin 3, u z j * G z i j := rfl

lemma convectiveForce_eq_sliceConvectiveForce (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3)
    (x : Vec3) (t : ℝ) :
    convectiveForce u G (x, t) =
      sliceConvectiveForce (fun y ↦ u (y, t)) (fun y ↦ G (y, t)) x := rfl

/-- Pointwise Cauchy–Schwarz bound $\|((w \cdot \nabla) w)(x)\| \le \|w(x)\| \,
\|G(x)\|_{\mathrm{HS}}$. -/
theorem norm_sliceConvectiveForce_le (w : Vec3 → Vec3) (G : Vec3 → VelGrad3) (x : Vec3) :
    ‖sliceConvectiveForce w G x‖ ≤ ‖w x‖ * Real.sqrt (velGradNormSq (G x)) := by
  have hsq : ‖sliceConvectiveForce w G x‖ ^ 2 ≤
      (‖w x‖ * Real.sqrt (velGradNormSq (G x))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (velGradNormSq_nonneg _),
      EuclideanSpace.norm_sq_eq, velGradNormSq_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [sliceConvectiveForce_apply, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ w x j) (fun j ↦ G x i j)
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

/-- Pointwise Cauchy–Schwarz bound $\|((u \cdot \nabla) u)(z)\| \le \|u(z)\| \,
\|G(z)\|_{\mathrm{HS}}$. -/
theorem norm_convectiveForce_le (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3)
    (z : Spacetime3) :
    ‖convectiveForce u G z‖ ≤ ‖u z‖ * Real.sqrt (velGradNormSq (G z)) :=
  norm_sliceConvectiveForce_le (fun y ↦ u (y, z.2)) (fun y ↦ G (y, z.2)) z.1

/-- Joint space-time measurability of `convectiveForce u G` from that of `u` and `G`. -/
theorem aestronglyMeasurable_convectiveForce {μ : Measure Spacetime3} {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} (hu : AEStronglyMeasurable u μ) (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (convectiveForce u G) μ := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous
    |>.comp_aestronglyMeasurable
    (aestronglyMeasurable_iff_aemeasurable.mpr (aemeasurable_pi_iff.mpr fun i ↦
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_).aemeasurable))
  have huj : AEStronglyMeasurable (fun z ↦ u z j) μ :=
    (proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hu
  have hGij : AEStronglyMeasurable (fun z ↦ G z i j) μ :=
    (continuous_apply j).comp_aestronglyMeasurable
      ((continuous_apply i).comp_aestronglyMeasurable hG)
  exact huj.mul hGij

/-! ### Mixed-norm $L^{3/2}_t L^{9/8}_x$ bounds for the convective force -/

private lemma ae_aestronglyMeasurable_slice {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SFinite ν] {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    ∀ᵐ t ∂ν, AEStronglyMeasurable (fun x ↦ f (x, t)) μ := by
  obtain ⟨g, hgm, hgae⟩ := hf.prod_swap
  refine (Measure.ae_ae_of_ae_prod hgae).mono fun t ht ↦ ?_
  exact ⟨fun x ↦ g (t, x), hgm.comp_measurable measurable_prodMk_left, ht⟩

private lemma ae_w1p_slice_and_l2_bound {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3}
    {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a) (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      (∃ v : Fin 3 → TauCeti.W1p volume ⟨ball z₀.1 a, isOpen_ball⟩ 2,
        (∀ i : Fin 3,
          TauCeti.W1p.value (v i) =ᵐ[volume.restrict (ball z₀.1 a)] fun x ↦ u (x, t) i) ∧
        (∀ i : Fin 3,
          TauCeti.W1p.gradient (v i) =ᵐ[volume.restrict (ball z₀.1 a)]
            fun x ↦ WithLp.toLp 2 (G (x, t) i))) ∧
      IntegrableOn (fun x ↦ velGradNormSq (G (x, t))) (euclidBall z₀.1 a) volume ∧
      ∫ x in ball z₀.1 a, ‖u (x, t)‖ ^ 2 ≤ a * scaledEnergyA u z₀ a := by
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ a) =
      (volume.restrict (ball z₀.1 a)).prod (volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2)) := by
    rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hG_prod : Integrable (fun z ↦ velGradNormSq (G z))
      ((volume.restrict (ball z₀.1 a)).prod (volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2))) := by
    rwa [IntegrableOn, hprod] at hG_int
  have hslice_G := ((integrable_prod_iff' hG_prod.aestronglyMeasurable).mp hG_prod).1
  refine ((hw.and hslice_G).and (ae_setIntegral_ball_norm_sq_le_scaledEnergyA ha hbddA)).mono
    fun t ⟨⟨hwt, hint_t⟩, ⟨hlp_u, hle_u⟩⟩ ↦ ?_
  rw [euclidBall_def] at hwt hlp_u hle_u ⊢
  have hex (i : Fin 3) := exists_w1p_of_hasWeakVelGradOn isOpen_ball hwt hlp_u
    (memLp_velGrad_of_hasWeakVelGradOn hwt hint_t) i
  exact ⟨⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1,
    fun i ↦ (hex i).choose_spec.2⟩, hint_t, hle_u⟩

private lemma integrableOn_Ioo_norm_rpow_eighteen_div_seven_rpow {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (parabolicCyl z₀ a)))
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    IntegrableOn (fun t ↦ (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ))
      (Ioo (z₀.2 - a ^ 2) z₀.2) volume := by
  let A₀ := scaledEnergyA u z₀ a
  let μB := volume.restrict (ball z₀.1 a)
  let νI := volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2)
  have : IsFiniteMeasure νI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ a) = μB.prod νI := by
    dsimp only [μB, νI]; rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hf_meas : AEStronglyMeasurable (fun z ↦ ‖u z‖ ^ (18 / 7 : ℝ)) (μB.prod νI) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 18 / 7)).comp_aestronglyMeasurable
      (hprod ▸ hu_meas.norm)
  have hg_slice_meas : AEStronglyMeasurable
      (fun t ↦ (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ)) νI := by
    rw [euclidBall_def]
    exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 7 / 3)).comp_aestronglyMeasurable
      hf_meas.prod_swap.integral_prod_right'
  have hG_prod : Integrable (fun z ↦ velGradNormSq (G z)) (μB.prod νI) := by
    rwa [IntegrableOn, hprod] at hG_int
  let maj : ℝ → ℝ := fun t ↦ ballH1L6Const * (a * A₀) ^ 2 *
    ((∫ x, velGradNormSq (G (x, t)) ∂μB) + a⁻¹ ^ 2 * (a * A₀))
  have hmaj_int : Integrable maj νI :=
    (hG_prod.integral_prod_right.add (integrable_const _)).const_mul _
  refine hmaj_int.mono' hg_slice_meas ?_
  refine (ae_w1p_slice_and_l2_bound ha hbddA hG_int hw).mono fun t ⟨⟨v, hv, hG⟩, _, hA_t⟩ ↦ ?_
  rw [euclidBall_def, Real.norm_of_nonneg (Real.rpow_nonneg
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
  have h18 := setIntegral_ball_norm_rpow_eighteen_div_seven_le_of_w1p_coords ha v hv hG
  have hI2_nn : 0 ≤ ∫ x in ball z₀.1 a, ‖u (x, t)‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hG_nn : 0 ≤ ∫ x, velGradNormSq (G (x, t)) ∂μB :=
    integral_nonneg fun _ ↦ velGradNormSq_nonneg _
  rw [show (∫ x in ball z₀.1 a, ∑ i : Fin 3, ∑ j : Fin 3, G (x, t) i j ^ 2) =
    ∫ x, velGradNormSq (G (x, t)) ∂μB from
      integral_congr_ae (Eventually.of_forall fun _ ↦ (velGradNormSq_apply _).symm)] at h18
  exact h18.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hI2_nn hA_t 2) ballH1L6Const_pos.le)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA_t (sq_nonneg _)))
    (add_nonneg hG_nn (mul_nonneg (sq_nonneg _) hI2_nn))
    (mul_nonneg ballH1L6Const_pos.le (sq_nonneg _)))

private lemma slice_convectiveForce_l98_bound {w : Vec3 → Vec3} {G : Vec3 → VelGrad3}
    {Ω : Set Vec3}
    (hw_meas : AEStronglyMeasurable w (volume.restrict Ω))
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω))
    (hw18 : IntegrableOn (fun x ↦ ‖w x‖ ^ (18 / 7 : ℝ)) Ω volume)
    (hG2 : IntegrableOn (fun x ↦ velGradNormSq (G x)) Ω volume) :
    IntegrableOn (fun x ↦ ‖sliceConvectiveForce w G x‖ ^ (9 / 8 : ℝ)) Ω volume ∧
      (∫ x in Ω, ‖sliceConvectiveForce w G x‖ ^ (9 / 8 : ℝ)) ≤
        (∫ x in Ω, ‖w x‖ ^ (18 / 7 : ℝ)) ^ (7 / 16 : ℝ) *
          (∫ x in Ω, velGradNormSq (G x)) ^ (9 / 16 : ℝ) := by
  let μ := volume.restrict Ω
  have hb_meas : AEStronglyMeasurable (sliceConvectiveForce w G) μ := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous
      |>.comp_aestronglyMeasurable
      (aestronglyMeasurable_iff_aemeasurable.mpr (aemeasurable_pi_iff.mpr fun i ↦
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_).aemeasurable))
    have hGij : AEStronglyMeasurable (fun x ↦ G x i j) μ :=
      (continuous_apply j).comp_aestronglyMeasurable
        ((continuous_apply i).comp_aestronglyMeasurable hG_meas)
    exact ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_meas).mul hGij
  have hGsq_meas : AEStronglyMeasurable (fun x ↦ velGradNormSq (G x)) μ :=
    hG2.aestronglyMeasurable
  have hpq : Real.HolderConjugate (16 / 7 : ℝ) (16 / 9 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have : ENNReal.HolderTriple (ENNReal.ofReal (16 / 7)) (ENNReal.ofReal (16 / 9)) 1 := ⟨by
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hf_meas : AEStronglyMeasurable (fun x ↦ ‖w x‖ ^ (9 / 8 : ℝ)) μ :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
      hw_meas.norm
  have hg_meas : AEStronglyMeasurable (fun x ↦ (velGradNormSq (G x)) ^ (9 / 16 : ℝ)) μ :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 16)).comp_aestronglyMeasurable
      hGsq_meas
  have hmem_f : MemLp (fun x ↦ ‖w x‖ ^ (9 / 8 : ℝ)) (ENNReal.ofReal (16 / 7)) μ :=
    (integrable_norm_rpow_iff hf_meas (by norm_num) ENNReal.ofReal_ne_top).mp (by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 16 / 7),
        ← Real.rpow_mul (norm_nonneg _),
        show (9 / 8 : ℝ) * (16 / 7) = 18 / 7 by norm_num] using hw18.integrable)
  have hmem_g : MemLp (fun x ↦ (velGradNormSq (G x)) ^ (9 / 16 : ℝ)) (ENNReal.ofReal (16 / 9)) μ :=
    (integrable_norm_rpow_iff hg_meas (by norm_num) ENNReal.ofReal_ne_top).mp (by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (velGradNormSq_nonneg _) _),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 16 / 9),
        ← Real.rpow_mul (velGradNormSq_nonneg _),
        show (9 / 16 : ℝ) * (16 / 9) = 1 by norm_num, Real.rpow_one] using hG2.integrable)
  have hprod_int : Integrable (fun x ↦ ‖w x‖ ^ (9 / 8 : ℝ) * (velGradNormSq (G x)) ^ (9 / 16 : ℝ))
      μ := hmem_f.integrable_mul hmem_g
  have hpt : ∀ x, ‖sliceConvectiveForce w G x‖ ^ (9 / 8 : ℝ) ≤
      ‖w x‖ ^ (9 / 8 : ℝ) * (velGradNormSq (G x)) ^ (9 / 16 : ℝ) := fun x ↦ by
    calc ‖sliceConvectiveForce w G x‖ ^ (9 / 8 : ℝ)
        ≤ (‖w x‖ * Real.sqrt (velGradNormSq (G x))) ^ (9 / 8 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_sliceConvectiveForce_le w G x) (by norm_num)
      _ = ‖w x‖ ^ (9 / 8 : ℝ) * (Real.sqrt (velGradNormSq (G x))) ^ (9 / 8 : ℝ) :=
          Real.mul_rpow (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖w x‖ ^ (9 / 8 : ℝ) * (velGradNormSq (G x)) ^ (9 / 16 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (velGradNormSq_nonneg _)]; norm_num
  have hb98_int : Integrable (fun x ↦ ‖sliceConvectiveForce w G x‖ ^ (9 / 8 : ℝ)) μ :=
    hprod_int.mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
        hb_meas.norm)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hpt x)
  refine ⟨hb98_int, ?_⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (velGradNormSq_nonneg _) _) hmem_f hmem_g
  rw [show (fun x ↦ (‖w x‖ ^ (9 / 8 : ℝ)) ^ (16 / 7 : ℝ)) =
        fun x ↦ ‖w x‖ ^ (18 / 7 : ℝ) from funext fun x ↦ by
      rw [← Real.rpow_mul (norm_nonneg _)]; norm_num,
    show (fun x ↦ ((velGradNormSq (G x)) ^ (9 / 16 : ℝ)) ^ (16 / 9 : ℝ)) =
        fun x ↦ velGradNormSq (G x) from funext fun x ↦ by
      rw [← Real.rpow_mul (velGradNormSq_nonneg _),
        show (9 / 16 : ℝ) * (16 / 9) = 1 by norm_num, Real.rpow_one],
    show (1 : ℝ) / (16 / 7) = 7 / 16 by norm_num,
    show (1 : ℝ) / (16 / 9) = 9 / 16 by norm_num] at hhold
  exact (integral_mono hb98_int hprod_int hpt).trans hhold

private lemma integrableOn_and_bound_Ioo_convectiveForce_l98_rpow {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (parabolicCyl z₀ a)))
    (hG_meas : AEStronglyMeasurable G (volume.restrict (parabolicCyl z₀ a)))
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    IntegrableOn
        (fun t ↦ (∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^
          (4 / 3 : ℝ)) (Ioo (z₀.2 - a ^ 2) z₀.2) volume ∧
      ∫ t in Ioo (z₀.2 - a ^ 2) z₀.2,
          (∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
        (ballH1L6Const * a ^ 3 * scaledEnergyA u z₀ a ^ 2 *
          (scaledDirichletE u z₀ a + scaledEnergyA u z₀ a)) ^ (1 / 4 : ℝ) *
          (a * scaledDirichletE u z₀ a) ^ (3 / 4 : ℝ) := by
  let μB := volume.restrict (euclidBall z₀.1 a)
  let νI := volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2)
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ a) = μB.prod νI := by
    dsimp only [μB, νI]
    rw [parabolicCyl_def, euclidBall_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hb_meas : AEStronglyMeasurable (convectiveForce u G) (μB.prod νI) :=
    hprod ▸ aestronglyMeasurable_convectiveForce hu_meas hG_meas
  have hb98_meas : AEStronglyMeasurable (fun z ↦ ‖convectiveForce u G z‖ ^ (9 / 8 : ℝ))
      (μB.prod νI) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
      hb_meas.norm
  have hLHS_meas : AEStronglyMeasurable
      (fun t ↦ (∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^
        (4 / 3 : ℝ)) νI :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_aestronglyMeasurable
      hb98_meas.prod_swap.integral_prod_right'
  have hu_slice_meas : ∀ᵐ t ∂νI, AEStronglyMeasurable (fun x ↦ u (x, t)) μB :=
    ae_aestronglyMeasurable_slice (hprod ▸ hu_meas)
  have hG_slice_meas : ∀ᵐ t ∂νI, AEStronglyMeasurable (fun x ↦ G (x, t)) μB :=
    ae_aestronglyMeasurable_slice (hprod ▸ hG_meas)
  have hu18_slice := ae_integrableOn_ball_norm_rpow_eighteen_div_seven ha hbddA hG_int hw
  have hG_prod : Integrable (fun z ↦ velGradNormSq (G z)) (μB.prod νI) := by
    rwa [IntegrableOn, hprod] at hG_int
  have hG_slice := ((integrable_prod_iff' hG_prod.aestronglyMeasurable).mp hG_prod).1
  let f : ℝ → ℝ := fun t ↦ (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 12 : ℝ)
  let g : ℝ → ℝ := fun t ↦ (∫ x in euclidBall z₀.1 a, velGradNormSq (G (x, t))) ^ (3 / 4 : ℝ)
  have hu18_int : Integrable
      (fun t ↦ (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ)) νI :=
    integrableOn_Ioo_norm_rpow_eighteen_div_seven_rpow ha hu_meas hbddA hG_int hw
  have hf_meas : AEStronglyMeasurable f νI := by
    have hu18_m : AEStronglyMeasurable (fun z ↦ ‖u z‖ ^ (18 / 7 : ℝ)) (μB.prod νI) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 18 / 7)).comp_aestronglyMeasurable
        (hprod ▸ hu_meas.norm)
    exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 7 / 12)).comp_aestronglyMeasurable
      hu18_m.prod_swap.integral_prod_right'
  have hg_meas : AEStronglyMeasurable g νI :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).comp_aestronglyMeasurable
      hG_prod.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hmem_f : MemLp f (ENNReal.ofReal 4) νI :=
    (integrable_norm_rpow_iff hf_meas (by norm_num) ENNReal.ofReal_ne_top).mp (by
      have hnn : ∀ t, 0 ≤ ∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ) := fun t ↦
        setIntegral_nonneg (isOpen_euclidBall _ _).measurableSet fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _
      simpa only [f, Real.norm_of_nonneg (Real.rpow_nonneg (hnn _) _),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.rpow_mul (hnn _), show (7 / 12 : ℝ) * 4 = 7 / 3 by norm_num] using hu18_int)
  have hmem_g : MemLp g (ENNReal.ofReal (4 / 3)) νI :=
    (integrable_norm_rpow_iff hg_meas (by norm_num) ENNReal.ofReal_ne_top).mp (by
      have hnn : ∀ t, 0 ≤ ∫ x in euclidBall z₀.1 a, velGradNormSq (G (x, t)) := fun t ↦
        setIntegral_nonneg (isOpen_euclidBall _ _).measurableSet fun _ _ ↦ velGradNormSq_nonneg _
      simpa only [g, Real.norm_of_nonneg (Real.rpow_nonneg (hnn _) _),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3),
        ← Real.rpow_mul (hnn _), show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num, Real.rpow_one] using
          hG_prod.integral_prod_right)
  have : ENNReal.HolderTriple (ENNReal.ofReal 4) (ENNReal.ofReal (4 / 3)) 1 := ⟨by
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hfg_int : Integrable (fun t ↦ f t * g t) νI := hmem_f.integrable_mul hmem_g
  have hae_le : ∀ᵐ t ∂νI,
      (∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
        f t * g t := by
    refine (((hu_slice_meas.and hG_slice_meas).and hu18_slice).and hG_slice).mono
      fun t ⟨⟨⟨hum, hGm⟩, hu18⟩, hGt⟩ ↦ ?_
    have hbd := (slice_convectiveForce_l98_bound hum hGm hu18 hGt).2
    have hnn_b : 0 ≤ ∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ) :=
      setIntegral_nonneg (isOpen_euclidBall _ _).measurableSet fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
    have hnn_u : 0 ≤ ∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ) :=
      setIntegral_nonneg (isOpen_euclidBall _ _).measurableSet fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
    have hnn_G : 0 ≤ ∫ x in euclidBall z₀.1 a, velGradNormSq (G (x, t)) :=
      setIntegral_nonneg (isOpen_euclidBall _ _).measurableSet fun _ _ ↦ velGradNormSq_nonneg _
    calc (∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
        ≤ ((∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 16 : ℝ) *
            (∫ x in euclidBall z₀.1 a, velGradNormSq (G (x, t))) ^ (9 / 16 : ℝ)) ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow hnn_b hbd (by norm_num)
      _ = ((∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 16 : ℝ)) ^ (4 / 3 : ℝ) *
          ((∫ x in euclidBall z₀.1 a, velGradNormSq (G (x, t))) ^ (9 / 16 : ℝ)) ^ (4 / 3 : ℝ) :=
          Real.mul_rpow (Real.rpow_nonneg hnn_u _) (Real.rpow_nonneg hnn_G _)
      _ = f t * g t := by
          dsimp only [f, g]
          rw [← Real.rpow_mul hnn_u, ← Real.rpow_mul hnn_G]; norm_num
  have hLHS_int : Integrable
      (fun t ↦ (∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^
        (4 / 3 : ℝ)) νI :=
    hfg_int.mono' hLHS_meas (hae_le.mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (setIntegral_nonneg
        (isOpen_euclidBall _ _).measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
      exact ht)
  refine ⟨hLHS_int, ?_⟩
  have hpq : Real.HolderConjugate (4 : ℝ) (4 / 3 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun t ↦ Real.rpow_nonneg (setIntegral_nonneg
      (isOpen_euclidBall _ _).measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
    (Eventually.of_forall fun t ↦ Real.rpow_nonneg (setIntegral_nonneg
      (isOpen_euclidBall _ _).measurableSet fun _ _ ↦ velGradNormSq_nonneg _) _)
    hmem_f hmem_g
  have hfn4 : (fun t ↦ (f t) ^ (4 : ℝ)) =
      fun t ↦ (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ) :=
    funext fun t ↦ by
    dsimp only [f]
    rw [← Real.rpow_mul (setIntegral_nonneg (isOpen_euclidBall _ _).measurableSet fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)]; norm_num
  have hgn43 : (fun t ↦ (g t) ^ (4 / 3 : ℝ)) =
      fun t ↦ ∫ x in euclidBall z₀.1 a, velGradNormSq (G (x, t)) := funext fun t ↦ by
    dsimp only [g]
    rw [← Real.rpow_mul (setIntegral_nonneg (isOpen_euclidBall _ _).measurableSet fun _ _ ↦
      velGradNormSq_nonneg _), show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num, Real.rpow_one]
  rw [hfn4, hgn43, show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at hhold
  have hfub_G : ∫ t, (∫ x in euclidBall z₀.1 a, velGradNormSq (G (x, t))) ∂νI =
      a * scaledDirichletE u z₀ a := by
    rw [show ∫ t, (∫ x in euclidBall z₀.1 a, velGradNormSq (G (x, t))) ∂νI =
        ∫ z in parabolicCyl z₀ a, velGradNormSq (G z) by
      rw [hprod]; exact (integral_prod_symm _ hG_prod).symm,
      scaledDirichletE_eq_of_hasWeakVelGradOn hG_int hw, mul_inv_cancel_left₀ ha.ne']
  have h18_le := setIntegral_Ioo_setIntegral_ball_norm_rpow_eighteen_div_seven_le
    ha hu_meas hbddA hG_int hw
  have h18_nn : 0 ≤ ∫ t in Ioo (z₀.2 - a ^ 2) z₀.2,
      (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      Real.rpow_nonneg (setIntegral_nonneg (isOpen_euclidBall _ _).measurableSet fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _
  have hG_int_nn : 0 ≤ a * scaledDirichletE u z₀ a := by
    rw [← hfub_G]
    exact integral_nonneg fun _ ↦ setIntegral_nonneg (isOpen_euclidBall _ _).measurableSet
      fun _ _ ↦ velGradNormSq_nonneg _
  calc ∫ t in Ioo (z₀.2 - a ^ 2) z₀.2,
        (∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
      ≤ ∫ t, f t * g t ∂νI := integral_mono_ae hLHS_int hfg_int hae_le
    _ ≤ (∫ t in Ioo (z₀.2 - a ^ 2) z₀.2,
          (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ)) ^ (1 / 4 : ℝ) *
        (a * scaledDirichletE u z₀ a) ^ (3 / 4 : ℝ) := by
          simpa only [hfub_G] using hhold
    _ ≤ (ballH1L6Const * a ^ 3 * scaledEnergyA u z₀ a ^ 2 *
          (scaledDirichletE u z₀ a + scaledEnergyA u z₀ a)) ^ (1 / 4 : ℝ) *
        (a * scaledDirichletE u z₀ a) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h18_nn h18_le (by norm_num))
            (Real.rpow_nonneg hG_int_nn _)

/-- Mixed-norm $L^{3/2}_t L^{9/8}_x$ integrability of the convective force on $Q_a(z_0)$. -/
theorem integrableOn_Ioo_convectiveForce_l98_rpow {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (parabolicCyl z₀ a)))
    (hG_meas : AEStronglyMeasurable G (volume.restrict (parabolicCyl z₀ a)))
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    IntegrableOn
      (fun t ↦ (∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^
        (4 / 3 : ℝ)) (Ioo (z₀.2 - a ^ 2) z₀.2) volume :=
  (integrableOn_and_bound_Ioo_convectiveForce_l98_rpow ha hu_meas hG_meas hbddA hG_int hw).1

/-- Quantitative mixed-norm $L^{3/2}_t L^{9/8}_x$ bound for the convective force on $Q_a(z_0)$
controlled solely by $a$, $A(u; z_0, a)$, and $E(u; z_0, a)$. -/
theorem setIntegral_Ioo_convectiveForce_l98_rpow_le {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (parabolicCyl z₀ a)))
    (hG_meas : AEStronglyMeasurable G (volume.restrict (parabolicCyl z₀ a)))
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    ∫ t in Ioo (z₀.2 - a ^ 2) z₀.2,
        (∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
      (ballH1L6Const * a ^ 3 * scaledEnergyA u z₀ a ^ 2 *
        (scaledDirichletE u z₀ a + scaledEnergyA u z₀ a)) ^ (1 / 4 : ℝ) *
        (a * scaledDirichletE u z₀ a) ^ (3 / 4 : ℝ) :=
  (integrableOn_and_bound_Ioo_convectiveForce_l98_rpow ha hu_meas hG_meas hbddA hG_int hw).2

/-- Space-time $L^{9/8}(Q_a(z_0))$ integrability of the convective force $(u \cdot \nabla) u$. -/
theorem integrableOn_parabolicCyl_convectiveForce_rpow {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (parabolicCyl z₀ a)))
    (hG_meas : AEStronglyMeasurable G (volume.restrict (parabolicCyl z₀ a)))
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    IntegrableOn (fun z ↦ ‖convectiveForce u G z‖ ^ (9 / 8 : ℝ)) (parabolicCyl z₀ a) volume := by
  let μB := volume.restrict (euclidBall z₀.1 a)
  let νI := volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2)
  have : IsFiniteMeasure νI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ a) = μB.prod νI := by
    dsimp only [μB, νI]
    rw [parabolicCyl_def, euclidBall_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hb98_meas : AEStronglyMeasurable (fun z ↦ ‖convectiveForce u G z‖ ^ (9 / 8 : ℝ))
      (μB.prod νI) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
      (hprod ▸ (aestronglyMeasurable_convectiveForce hu_meas hG_meas).norm)
  have hG_prod : Integrable (fun z ↦ velGradNormSq (G z)) (μB.prod νI) := by
    rwa [IntegrableOn, hprod] at hG_int
  have hslice_int : ∀ᵐ t ∂νI,
      Integrable (fun x ↦ ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) μB := by
    have hum := ae_aestronglyMeasurable_slice (hprod ▸ hu_meas)
    have hGm := ae_aestronglyMeasurable_slice (hprod ▸ hG_meas)
    have hu18 := ae_integrableOn_ball_norm_rpow_eighteen_div_seven ha hbddA hG_int hw
    have hGs := ((integrable_prod_iff' hG_prod.aestronglyMeasurable).mp hG_prod).1
    exact (((hum.and hGm).and hu18).and hGs).mono fun t ⟨⟨⟨hm1, hm2⟩, h18⟩, hGt⟩ ↦
      (slice_convectiveForce_l98_bound hm1 hm2 h18 hGt).1
  have h43_int := integrableOn_Ioo_convectiveForce_l98_rpow ha hu_meas hG_meas hbddA hG_int hw
  rw [IntegrableOn, hprod, integrable_prod_iff' hb98_meas]
  refine ⟨hslice_int, ((integrable_const (1 : ℝ)).add h43_int).mono'
    hb98_meas.prod_swap.norm.integral_prod_right' (Eventually.of_forall fun t ↦ ?_)⟩
  have hnn : 0 ≤ ∫ x, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ) ∂μB :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have heq : ‖∫ x, ‖‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)‖ ∂μB‖ =
      ∫ x, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ) ∂μB := by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
  rw [heq, Pi.add_apply]
  set y := ∫ x in euclidBall z₀.1 a, ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)
  change y ≤ 1 + y ^ (4 / 3 : ℝ)
  by_cases hy : y ≤ 1
  · linarith [Real.rpow_nonneg hnn (4 / 3 : ℝ)]
  · push Not at hy
    have hle : y ≤ y ^ (4 / 3 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num : (1 : ℝ) ≤ 4 / 3)
    linarith

/-! ### Divergence-free trace vanishing and convective integration by parts -/

/-- If a vector field $w$ is distributionally divergence-free on an open set $\Omega$ and admits
weak spatial gradient $G$, then $\mathrm{tr}(G) = \sum_{i=0}^2 G_{i,i} = 0$ almost everywhere on
$\Omega$. -/
theorem ae_trace_velGrad_eq_zero_of_isDistributionalDivFreeOn {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (hdiv : IsDistributionalDivFreeOn Ω w)
    (hG : HasWeakVelGradOn Ω w G) :
    (fun x ↦ ∑ i : Fin 3, G x i i) =ᵐ[volume.restrict Ω] 0 := by
  have htr_loc : LocallyIntegrableOn (fun x ↦ ∑ i : Fin 3, G x i i) Ω volume := by
    convert Finset.sum_induction (s := Finset.univ)
      (p := fun f : Vec3 → ℝ ↦ LocallyIntegrableOn f Ω volume)
      (fun i ↦ fun x ↦ G x i i) (fun _ _ ha hb ↦ ha.add hb) locallyIntegrableOn_zero
      (fun i _ ↦ hG.2.1 i i) using 1
    ext x; simp
  have hzero := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero htr_loc fun φ hφ hφ_cs hφ_sub ↦ ?_
  · exact (ae_restrict_iff' hΩ.measurableSet).mpr hzero
  · let φ_tf : 𝓓(⟨Ω, hΩ⟩, ℝ) := ⟨φ, hφ, hφ_cs, hφ_sub⟩
    have hF := (hasWeakVelGradOn_iff_hasWeakFDerivOn hΩ).mp hG
    have hterm (i : Fin 3) :
        ∫ x, φ x * G x i i = -∫ x, w x i * ∇ φ x i := by
      have hld := (hF i).hasWeakLineDerivOn (single i 1)
      have hibp := hld.integral_lineDeriv_smul_eq_neg_integral_smul φ_tf
      have hptL : (fun x ↦ lineDeriv ℝ (φ_tf : Vec3 → ℝ) x (single i 1) • w x i) =
          fun x ↦ w x i * ∇ φ x i := funext fun x ↦ by
        change lineDeriv ℝ φ x (single i 1) * w x i = w x i * ∇ φ x i
        rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
          PiLp.inner_apply]; simp [mul_comm]
      have hptR : (fun x ↦ (φ_tf : Vec3 → ℝ) x •
            innerSL ℝ (WithLp.toLp 2 (G x i)) (single i 1)) = fun x ↦ φ x * G x i i :=
        funext fun x ↦ by rw [innerSL_apply_apply, PiLp.inner_apply]; simp [φ_tf]
      rw [hptL, hptR] at hibp
      linarith
    have hint_L (i : Fin 3) : Integrable (fun x ↦ φ x * G x i i) volume :=
      φ_tf.integrable_smul (hG.2.1 i i)
    have hint_R (i : Fin 3) : Integrable (fun x ↦ w x i * ∇ φ x i) volume := by
      have hld := (hF i).hasWeakLineDerivOn (single i 1)
      convert TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        hld.locallyIntegrableOn φ_tf (single i 1) using 1
      ext x
      change w x i * ∇ φ x i = lineDeriv ℝ φ x (single i 1) * w x i
      rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
        PiLp.inner_apply]; simp [mul_comm]
    have hinner_eq : ∫ x, (∑ i : Fin 3, w x i * ∇ φ x i) = ∫ x in Ω, ⟪w x, ∇ φ x⟫ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (f := fun x ↦ ⟪w x, ∇ φ x⟫) fun x hx ↦ by
          rw [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm), inner_zero_right]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [PiLp.inner_apply]; simp [mul_comm]
    calc ∫ x, φ x • ∑ i : Fin 3, G x i i
        = ∫ x, ∑ i : Fin 3, φ x * G x i i := by simp only [smul_eq_mul, Finset.mul_sum]
      _ = ∑ i : Fin 3, ∫ x, φ x * G x i i := integral_finsetSum _ fun i _ ↦ hint_L i
      _ = ∑ i : Fin 3, -(∫ x, w x i * ∇ φ x i) := Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = -(∑ i : Fin 3, ∫ x, w x i * ∇ φ x i) := Finset.sum_neg_distrib _
      _ = -∫ x, ∑ i : Fin 3, w x i * ∇ φ x i := by
          rw [integral_finsetSum _ fun i _ ↦ hint_R i]
      _ = -∫ x in Ω, ⟪w x, ∇ φ x⟫ := by rw [hinner_eq]
      _ = 0 := by rw [hdiv.2 φ hφ hφ_cs hφ_sub, neg_zero]

/-- Divergence-free convective integration by parts on an open set $\Omega$:
$\int_\Omega (w \otimes w) : \nabla \Phi = -\int_\Omega \langle (w \cdot \nabla) w, \Phi \rangle$
for every smooth compactly supported $\Phi : \mathbb{R}^3 \to \mathbb{R}^3$ with
$\mathrm{supp}\, \Phi \subseteq \Omega$. -/
theorem integral_convPairing_eq_neg_integral_inner_convectiveForce {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (hdiv : IsDistributionalDivFreeOn Ω w)
    (hG : HasWeakVelGradOn Ω w G) (hw_lp : MemLp w 2 (volume.restrict Ω))
    (hG_lp : ∀ i j, MemLp (fun x ↦ G x i j) 2 (volume.restrict Ω))
    {Φ : Vec3 → Vec3} (hΦ : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    (hΦ_sub : tsupport Φ ⊆ Ω) :
    ∫ x in Ω, convPairing (w x) (fun i j ↦ ∇ (fun y ↦ Φ y i) x j) =
      -∫ x in Ω, ⟪sliceConvectiveForce w G x, Φ x⟫ := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h22 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_two_add_inv_two]
  have hF := (hasWeakVelGradOn_iff_hasWeakFDerivOn hΩ).mp hG
  have hld (i j : Fin 3) : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩
      (fun x ↦ w x i) (fun x ↦ G x i j) (single j 1) := by
    have h := (hF i).hasWeakLineDerivOn (single j 1)
    convert h using 1
    ext x; rw [innerSL_apply_apply, PiLp.inner_apply]; simp
  have hwi_lp (i : Fin 3) : MemLp (fun x ↦ w x i) 2 (volume.restrict Ω) :=
    (memLp_piLp_iff.mp hw_lp) i
  have hprod_ld (i j : Fin 3) : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩
      (fun x ↦ w x i * w x j) (fun x ↦ G x i j * w x j + w x i * G x j j) (single j 1) := by
    have h := (hld i j).bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
      (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h22 h22 h22
      (hld j j)
      (fun K _ hK ↦ (hwi_lp i).mono_measure (Measure.restrict_mono hK le_rfl))
      (fun K _ hK ↦ (hG_lp i j).mono_measure (Measure.restrict_mono hK le_rfl))
      (fun K _ hK ↦ (hwi_lp j).mono_measure (Measure.restrict_mono hK le_rfl))
      (fun K _ hK ↦ (hG_lp j j).mono_measure (Measure.restrict_mono hK le_rfl))
    simpa only [ContinuousLinearMap.mul_apply'] using h
  have hΦi_cd (i : Fin 3) : ContDiff ℝ ∞ (fun y ↦ Φ y i) :=
    (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hΦ
  have hΦi_cs (i : Fin 3) : HasCompactSupport (fun y ↦ Φ y i) :=
    hΦ_cs.comp_left (g := fun v : Vec3 ↦ v i) rfl
  have hΦi_sub (i : Fin 3) : tsupport (fun y ↦ Φ y i) ⊆ Ω :=
    (tsupport_comp_subset (f := Φ) (g := fun v : Vec3 ↦ v i) rfl).trans hΦ_sub
  let φ_tf (i : Fin 3) : 𝓓(⟨Ω, hΩ⟩, ℝ) := ⟨fun y ↦ Φ y i, hΦi_cd i, hΦi_cs i, hΦi_sub i⟩
  have hterm (i j : Fin 3) :
      ∫ x, w x i * w x j * ∇ (fun y ↦ Φ y i) x j =
        -∫ x, Φ x i * (G x i j * w x j + w x i * G x j j) := by
    have hibp := (hprod_ld i j).integral_lineDeriv_smul_eq_neg_integral_smul (φ_tf i)
    have hptL : (fun x ↦ lineDeriv ℝ (φ_tf i : Vec3 → ℝ) x (single j 1) • (w x i * w x j)) =
        fun x ↦ w x i * w x j * ∇ (fun y ↦ Φ y i) x j := funext fun x ↦ by
      change lineDeriv ℝ (fun y ↦ Φ y i) x (single j 1) * (w x i * w x j) =
        w x i * w x j * ∇ (fun y ↦ Φ y i) x j
      rw [(((hΦi_cd i).differentiable (by simp)) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
        PiLp.inner_apply]; simp [mul_comm]
    rw [hptL] at hibp
    simpa only [φ_tf, TestFunction.coe_mk, smul_eq_mul] using hibp
  have hint_L (i j : Fin 3) :
      Integrable (fun x ↦ w x i * w x j * ∇ (fun y ↦ Φ y i) x j) volume := by
    convert TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hprod_ld i j).locallyIntegrableOn (φ_tf i) (single j 1) using 1
    ext x
    change w x i * w x j * ∇ (fun y ↦ Φ y i) x j =
      lineDeriv ℝ (fun y ↦ Φ y i) x (single j 1) * (w x i * w x j)
    rw [(((hΦi_cd i).differentiable (by simp)) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
      PiLp.inner_apply]; simp [mul_comm]
  have hint_R (i j : Fin 3) :
      Integrable (fun x ↦ Φ x i * (G x i j * w x j + w x i * G x j j)) volume :=
    (φ_tf i).integrable_smul (hprod_ld i j).locallyIntegrableOn_deriv
  have hLHS_eq : ∫ x in Ω, convPairing (w x) (fun i j ↦ ∇ (fun y ↦ Φ y i) x j) =
      ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, w x i * w x j * ∇ (fun y ↦ Φ y i) x j := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [convPairing_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hgrad0 : ∇ (fun y ↦ Φ y i) x = 0 :=
        TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hΦi_sub i hm)
      simp [hgrad0]]
    rfl
  have htr0 := ae_trace_velGrad_eq_zero_of_isDistributionalDivFreeOn hΩ hdiv hG
  have hRHS_eq : ∫ x, (∑ i : Fin 3, ∑ j : Fin 3, Φ x i * (G x i j * w x j + w x i * G x j j)) =
      ∫ x in Ω, ⟪sliceConvectiveForce w G x, Φ x⟫ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hΦi_sub i hm), zero_mul]]
    refine integral_congr_ae (htr0.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [Pi.zero_apply] at hx
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sliceConvectiveForce_apply, RCLike.inner_apply, conj_trivial]
    have hsplit : ∑ j : Fin 3, Φ x i * (G x i j * w x j + w x i * G x j j) =
        Φ x i * (∑ j : Fin 3, w x j * G x i j) + Φ x i * w x i * (∑ j : Fin 3, G x j j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hx, mul_zero, add_zero]
  rw [hLHS_eq, ← hRHS_eq,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_L i j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_R i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint_L _ j,
    integral_finsetSum _ fun j _ ↦ hint_R _ j, hterm, Finset.sum_neg_distrib]

end IncompressibleNavierStokes

end
