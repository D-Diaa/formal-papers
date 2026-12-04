module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.GalerkinLimit
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SolenoidalBasis
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak Formulation Helpers for Leray–Hopf Navier–Stokes Solutions

This module establishes the weak spatial gradient identification on almost every time slice and the
limit passage in the weak momentum identity for separated basis-mode test functions, supporting the
global Leray–Hopf existence construction in `LerayExistence`.

## Main declarations

* `IncompressibleNavierStokes.velGradPairing_lsc_bound`
* `IncompressibleNavierStokes.memLp_u_slab`
* `IncompressibleNavierStokes.spatialVelGrad_double_sum`
* `IncompressibleNavierStokes.timeDerivSpacetime_double_sum`
* `IncompressibleNavierStokes.ae_hasWeakVelGradOn_of_galerkin_limit`
* `IncompressibleNavierStokes.weak_momentum_mode_of_galerkin_limit`
-/

@[expose] public section

open MeasureTheory Set Filter Topology EuclideanSpace
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

namespace IncompressibleNavierStokes

/-! ### 1. Pointwise algebraic and measure-theoretic helpers -/

private lemma restrict_univ_prod_Ioo (T : ℝ) :
    (volume : Measure Spacetime3).restrict (Set.univ ×ˢ Set.Ioo 0 T) =
      (volume : Measure Vec3).prod (volume.restrict (Set.Ioo 0 T)) := by
  have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
  rw [hvol, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma ae_ae_right_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α × β → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) := by
  let S : Set (α × β) := toMeasurable (μ.prod ν) {z | ¬ p z}
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable (μ.prod ν) _
  have hS_zero : (μ.prod ν) S = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp h
  have hlint : ∫⁻ y, μ ((fun x ↦ (x, y)) ⁻¹' S) ∂ν = 0 := by
    rw [← Measure.prod_apply_symm hS_meas, hS_zero]
  have h0 := (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_meas)).mp hlint
  filter_upwards [h0] with y hy
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ subset_toMeasurable (μ.prod ν) {z | ¬ p z} hx) hy

private lemma convPairing_sub_le (a b : Vec3) (H : VelGrad3) {M : ℝ}
    (hH : ∀ i j, |H i j| ≤ M) :
    |convPairing a H - convPairing b H| ≤ 9 * M * (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have hcoord : ∀ v : Vec3, ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun v i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  rw [convPairing_apply, convPairing_apply, ← Finset.sum_sub_distrib]
  have hterm : ∀ i j : Fin 3,
      |a i * a j * H i j - b i * b j * H i j| ≤ M * (‖a‖ + ‖b‖) * ‖a - b‖ := fun i j ↦ by
    have hsplit : a i * a j * H i j - b i * b j * H i j =
        (a i * (a j - b j) + (a i - b i) * b j) * H i j := by ring
    rw [hsplit, abs_mul]
    have h1 : |a i * (a j - b j) + (a i - b i) * b j| ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
      have ha_i : |a i| ≤ ‖a‖ := hcoord a i
      have hb_j : |b j| ≤ ‖b‖ := hcoord b j
      have hdj : |a j - b j| ≤ ‖a - b‖ := hcoord (a - b) j
      have hdi : |a i - b i| ≤ ‖a - b‖ := hcoord (a - b) i
      calc |a i * (a j - b j) + (a i - b i) * b j|
          ≤ |a i * (a j - b j)| + |(a i - b i) * b j| := abs_add_le _ _
        _ = |a i| * |a j - b j| + |a i - b i| * |b j| := by rw [abs_mul, abs_mul]
        _ ≤ ‖a‖ * ‖a - b‖ + ‖a - b‖ * ‖b‖ :=
            add_le_add (mul_le_mul ha_i hdj (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hdi hb_j (abs_nonneg _) (norm_nonneg _))
        _ = (‖a‖ + ‖b‖) * ‖a - b‖ := by ring
    calc |a i * (a j - b j) + (a i - b i) * b j| * |H i j|
        ≤ ((‖a‖ + ‖b‖) * ‖a - b‖) * M :=
          mul_le_mul h1 (hH i j) (abs_nonneg _) (by positivity)
      _ = M * (‖a‖ + ‖b‖) * ‖a - b‖ := by ring
  calc |∑ i : Fin 3, ((∑ j : Fin 3, a i * a j * H i j) - ∑ j : Fin 3, b i * b j * H i j)|
      ≤ ∑ i : Fin 3, |(∑ j : Fin 3, a i * a j * H i j) - ∑ j : Fin 3, b i * b j * H i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |a i * a j * H i j - b i * b j * H i j| :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (M * (‖a‖ + ‖b‖) * ‖a - b‖) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = 9 * M * (‖a‖ + ‖b‖) * ‖a - b‖ := by norm_num; ring

/-- Pointwise quadratic lower semicontinuity inequality for the Frobenius velocity-gradient
pairing. -/
lemma velGradPairing_lsc_bound (A B : VelGrad3) :
    2 * velGradPairing A B - velGradNormSq B ≤ velGradNormSq A := by
  rw [velGradPairing_apply, velGradNormSq_apply, velGradNormSq_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  nlinarith [sq_nonneg (A i j - B i j)]

/-- A space-time measurable velocity field with uniformly $L^2$-bounded time slices on
$[0, T]$ belongs to $L^2(\mathbb{R}^3 \times (0, T))$. -/
lemma memLp_u_slab {T E₀ : ℝ} (hT : 0 < T) (hE₀ : 0 ≤ E₀) {u : Spacetime3 → Vec3}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)))
    (hu_slice_lp : ∀ t ∈ Set.Icc 0 T,
      MemLp (fun x ↦ u (x, t)) 2 volume ∧ (∫ x, ‖u (x, t)‖ ^ 2) ≤ E₀) :
    MemLp u 2 (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)) ∧
      ∫ z in Set.univ ×ˢ Set.Ioo 0 T, ‖u z‖ ^ 2 ≤ T * E₀ := by
  let μQ : Measure Spacetime3 := volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)
  have hμQ_prod : μQ = (volume : Measure Vec3).prod (volume.restrict (Set.Ioo 0 T)) :=
    restrict_univ_prod_Ioo T
  let u_m : Spacetime3 → Vec3 := hu_meas.mk u
  have hu_m_sm : StronglyMeasurable u_m := hu_meas.stronglyMeasurable_mk
  have hu_m_ae : u =ᵐ[μQ] u_m := hu_meas.ae_eq_mk
  have hslice_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      (fun x ↦ u (x, t)) =ᵐ[volume] fun x ↦ u_m (x, t) := by
    have h := hu_m_ae
    rw [hμQ_prod] at h
    exact ae_ae_right_of_ae_prod h
  have hlint_le : ∫⁻ z, ENNReal.ofReal (‖u_m z‖ ^ 2) ∂μQ ≤ ENNReal.ofReal (T * E₀) := by
    rw [hμQ_prod]
    have hm : Measurable (fun z : Spacetime3 ↦ ENNReal.ofReal (‖u_m z‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hu_m_sm.measurable.norm.pow_const 2)
    rw [lintegral_prod_symm _ hm.aemeasurable]
    have hae_le : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x, ENNReal.ofReal (‖u_m (x, t)‖ ^ 2) ≤ ENNReal.ofReal E₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hslice_ae] with t ht hst
      have hcongr : ∫⁻ x, ENNReal.ofReal (‖u_m (x, t)‖ ^ 2) =
          ∫⁻ x, ENNReal.ofReal (‖u (x, t)‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hst] with x hx; rw [hx]
      rw [hcongr]
      have hint := (hu_slice_lp t (Ioo_subset_Icc_self ht)).1.norm.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hu_slice_lp t (Ioo_subset_Icc_self ht)).2
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ENNReal.ofReal (‖u_m (x, t)‖ ^ 2)
        ≤ ∫⁻ _t in Set.Ioo 0 T, ENNReal.ofReal E₀ := lintegral_mono_ae hae_le
      _ = ENNReal.ofReal E₀ * volume (Set.Ioo (0 : ℝ) T) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (T * E₀) := by
          rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hE₀, mul_comm]
  have hsq_int_m : Integrable (fun z ↦ ‖u_m z‖ ^ 2) μQ := by
    refine ⟨(hu_m_sm.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : (fun z ↦ ‖‖u_m z‖ ^ 2‖ₑ) = fun z ↦ ENNReal.ofReal (‖u_m z‖ ^ 2) := by
      ext z; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [hrew]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hsq_int : Integrable (fun z ↦ ‖u z‖ ^ 2) μQ :=
    hsq_int_m.congr (hu_m_ae.symm.mono fun _ h ↦ by dsimp only; rw [h])
  have hu_lpQ : MemLp u 2 μQ := (memLp_two_iff_integrable_sq_norm hu_meas).mpr hsq_int
  refine ⟨hu_lpQ, ?_⟩
  have hcongr : ∫ z in Set.univ ×ˢ Set.Ioo 0 T, ‖u z‖ ^ 2 = ∫ z, ‖u_m z‖ ^ 2 ∂μQ :=
    integral_congr_ae (hu_m_ae.mono fun _ h ↦ by dsimp only; rw [h])
  rw [hcongr]
  have h1 : ENNReal.ofReal (∫ z, ‖u_m z‖ ^ 2 ∂μQ) ≤ ENNReal.ofReal (T * E₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int_m (.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT.le hE₀)).mp h1

private lemma tendsto_setIntegral_of_tendstoUniformlyOn {T : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {s : Set ℝ} (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Set.Icc 0 T)
    (hunif : TendstoUniformlyOn f g atTop (Set.Icc 0 T))
    (hf_int : ∀ r, IntegrableOn (f r) s volume) (hg_int : IntegrableOn g s volume) :
    Tendsto (fun r ↦ ∫ t in s, f r t) atTop (𝓝 (∫ t in s, g t)) := by
  have hs_fin : volume s < ⊤ :=
    (measure_mono hs_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  let V : ℝ := (volume s).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / (V + 1)) (by positivity))
  refine ⟨N, fun r hr ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hf_int r) hg_int]
  have hle : |∫ t in s, (f r t - g t)| ≤ ∫ t in s, (ε / (V + 1)) := by
    calc |∫ t in s, (f r t - g t)|
        ≤ ∫ t in s, ‖f r t - g t‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t ↦ f r t - g t)
      _ ≤ ∫ t in s, (ε / (V + 1)) := by
          refine setIntegral_mono_on ((hf_int r).sub hg_int).norm
            (integrableOn_const (hs := hs_fin.ne)) hs_meas fun t ht ↦ ?_
          rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
          exact (hN r hr t (hs_sub ht)).le
  rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
  have hlt : V * (ε / (V + 1)) < ε := by
    have hpos : 0 < V + 1 := by linarith
    have h1 : V * (ε / (V + 1)) = ε * (V / (V + 1)) := by ring
    rw [h1]
    have hfrac : V / (V + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
    nlinarith
  exact hle.trans_lt hlt

/-- Spatial velocity gradient formula for finite sums of separated space-time modes. -/
lemma spatialVelGrad_double_sum {M K : ℕ} {η : Fin M → ℝ → ℝ} {a : Fin M → Fin K → ℝ}
    {e : ℕ → Vec3 → Vec3} (he_cd : ∀ k, ContDiff ℝ ∞ (e k)) (z : Spacetime3) (i j : Fin 3) :
    spatialVelGrad (fun w : Spacetime3 ↦
        ∑ m : Fin M, η m w.2 • ∑ k : Fin K, a m k • e k w.1) z i j =
      ∑ m : Fin M, ∑ k : Fin K, a m k * (η m z.2 * ∇ (fun y ↦ e k y i) z.1 j) := by
  rw [spatialVelGrad_apply]
  have heval : ∀ (f : Vec3 → ℝ), ∇ f z.1 j = fderiv ℝ f z.1 (single j 1) := fun f ↦ by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
      (y := fderiv ℝ f z.1) (x := single j 1)
    rw [show ((InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ f z.1)) = ∇ f z.1 from rfl] at h
    rw [← h, EuclideanSpace.inner_single_right]; simp
  have hfun : (fun x : Vec3 ↦ (∑ m : Fin M, η m z.2 • ∑ k : Fin K, a m k • e k x) i) =
      fun x : Vec3 ↦ ∑ m : Fin M, ∑ k : Fin K, (a m k * η m z.2) * e k x i := by
    funext x
    change (proj i : Vec3 →L[ℝ] ℝ)
      (∑ m : Fin M, η m z.2 • ∑ k : Fin K, a m k • e k x) = _
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      change η m z.2 * (a m k * e k x i) = _; ring
  rw [hfun, heval]
  have hek : ∀ k : Fin K, DifferentiableAt ℝ (fun x : Vec3 ↦ e k x i) z.1 := fun k ↦
    ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (he_cd k)).differentiable (by simp) z.1
  have hterm : ∀ m : Fin M, ∀ k : Fin K,
      DifferentiableAt ℝ (fun x : Vec3 ↦ (a m k * η m z.2) * e k x i) z.1 := fun m k ↦
    (differentiableAt_const _).mul (hek k)
  rw [fderiv_fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun k _ ↦ hterm m k,
    sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fderiv_fun_sum fun k _ ↦ hterm m k, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_const_mul (hek k), smul_apply, smul_eq_mul, ← heval]
  ring

/-- Time derivative formula for finite sums of separated space-time modes. -/
lemma timeDerivSpacetime_double_sum {M K : ℕ} {η : Fin M → ℝ → ℝ}
    (hη_cd : ∀ m, ContDiff ℝ ∞ (η m)) (a : Fin M → Fin K → ℝ) (e : ℕ → Vec3 → Vec3)
    (z : Spacetime3) :
    timeDerivSpacetime (fun w : Spacetime3 ↦
        ∑ m : Fin M, η m w.2 • ∑ k : Fin K, a m k • e k w.1) z =
      ∑ m : Fin M, ∑ k : Fin K, a m k • (deriv (η m) z.2 • e k z.1) := by
  rw [timeDerivSpacetime_apply]
  have hd : ∀ m : Fin M,
      HasDerivAt (fun s : ℝ ↦ η m s • ∑ k : Fin K, a m k • e k z.1)
        (deriv (η m) z.2 • ∑ k : Fin K, a m k • e k z.1) z.2 := fun m ↦
    ((hη_cd m).differentiable (by simp) z.2).hasDerivAt.smul_const _
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ m : Fin M, η m s • ∑ k : Fin K, a m k • e k z.1)
      (∑ m : Fin M, deriv (η m) z.2 • ∑ k : Fin K, a m k • e k z.1) z.2 :=
    HasDerivAt.fun_sum fun m _ ↦ hd m
  rw [hsum.deriv]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm]

/-! ### 2. Weak gradient, weak momentum equation, and energy inequality -/

/-- Almost-everywhere time-slice weak spatial gradient identification for a Galerkin limit. -/
lemma ae_hasWeakVelGradOn_of_galerkin_limit {T : ℝ} {u₀ : Vec3 → Vec3}
    {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧
      ∀ x, spatialDiv (e k) x = 0)
    {c : ℕ → ℕ → ℝ → ℝ} (hc_cont : ∀ m k, Continuous (c m k))
    {φ : ℕ → ℕ} {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3}
    (hu_slice_lp : ∀ t ∈ Set.Icc 0 T,
      MemLp (fun x ↦ u (x, t)) 2 volume ∧ (∫ x, ‖u (x, t)‖ ^ 2) ≤ ∫ x, ‖u₀ x‖ ^ 2)
    (hu_weak : ∀ v : Vec3 → Vec3, MemLp v 2 volume →
      TendstoUniformlyOn
        (fun r t ↦ ∫ x, ⟪∑ k ∈ Finset.range (φ r), c (φ r) k t • e k x, v x⟫)
        (fun t ↦ ∫ x, ⟪u (x, t), v x⟫) atTop (Set.Icc 0 T))
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (Set.univ ×ˢ Set.Ioo 0 T) volume)
    (hG_meas : ∀ i j, AEStronglyMeasurable (fun z ↦ G z i j)
      (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)))
    (hG_weak : ∀ H : Spacetime3 → VelGrad3,
      (∀ i j, AEStronglyMeasurable (fun z ↦ H z i j)
        (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T))) →
      IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Set.Ioo 0 T) volume →
      Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          velGradPairing (spatialVelGrad
            (fun w ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k w.2 • e k w.1) z) (H z))
        atTop (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (H z)))) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      HasWeakVelGradOn Set.univ (fun x ↦ u (x, t)) (fun x ↦ G (x, t)) := by
  let μQ : Measure Spacetime3 := volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)
  have hμQ_prod : μQ = (volume : Measure Vec3).prod (volume.restrict (Set.Ioo 0 T)) :=
    restrict_univ_prod_Ioo T
  let u_r : ℕ → Spacetime3 → Vec3 := fun r z ↦
    ∑ k ∈ Finset.range (φ r), c (φ r) k z.2 • e k z.1
  have hG_lpQ : ∀ i j : Fin 3, MemLp (fun z ↦ G z i j) 2 μQ := fun i j ↦ by
    refine (memLp_two_iff_integrable_sq (hG_meas i j)).mpr ?_
    refine hG_int.mono' ((hG_meas i j).pow 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
  -- Slice integrability and measurability of `G`.
  have hG_slice_int : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      Integrable (fun x ↦ velGradNormSq (G (x, t))) volume := by
    have h := hG_int
    change Integrable (fun z ↦ velGradNormSq (G z)) μQ at h
    rw [hμQ_prod] at h
    exact h.prod_left_ae
  have hG_slice_meas : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∀ i j : Fin 3, AEStronglyMeasurable (fun x ↦ G (x, t) i j) volume := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have hm : AEStronglyMeasurable (fun z ↦ G z i j) μQ := hG_meas i j
    rw [hμQ_prod] at hm
    let gm := hm.mk (fun z ↦ G z i j)
    have hsm : StronglyMeasurable gm := hm.stronglyMeasurable_mk
    filter_upwards [ae_ae_right_of_ae_prod hm.ae_eq_mk] with t ht
    exact (hsm.comp_measurable measurable_prodMk_right).aestronglyMeasurable.congr
      (ht.mono fun _ h ↦ h.symm)
  -- Countable C¹-dense scalar test family.
  obtain ⟨φ_sc, hφ_prop, hφ_dense⟩ := exists_countable_dense_scalar_test
  have hibp_count : ∀ n : ℕ, ∀ i j : Fin 3, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∫ x, (u (x, t) i * ∇ (φ_sc n) x j + G (x, t) i j * φ_sc n x) = 0 := by
    intro n i j
    have hφ_cd : ContDiff ℝ ∞ (φ_sc n) := (hφ_prop n).1
    have hφ_cs : HasCompactSupport (φ_sc n) := (hφ_prop n).2
    let v : Vec3 → Vec3 := fun x ↦ ∇ (φ_sc n) x j • single i (1 : ℝ)
    have hv_cd : ContDiff ℝ ∞ v :=
      ((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp (hφ_cd.gradient_right (m := ∞) (by simp))).smul
        contDiff_const
    have hv_cs : HasCompactSupport v :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ by
        by_contra hnot
        have h0 : ∇ (φ_sc n) x = 0 := TauCeti.gradient_of_notMem_tsupport hnot
        exact hx (by simp [v, h0])
    have hv_lp : MemLp v 2 volume := hv_cd.continuous.memLp_of_hasCompactSupport hv_cs
    have hinner_v : ∀ (w : Vec3 → Vec3) (x : Vec3), ⟪w x, v x⟫ = w x i * ∇ (φ_sc n) x j :=
      fun w x ↦ by
        dsimp only [v]
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
        simp only [RCLike.conj_to_real]; ring
    have hφ_lpQ : MemLp (fun z : Spacetime3 ↦ φ_sc n z.1) 2 μQ := by
      refine (memLp_two_iff_integrable_sq
        ((hφ_cd.continuous.comp continuous_fst).aestronglyMeasurable)).mpr ?_
      rw [hμQ_prod]
      have h1 : Integrable (fun x : Vec3 ↦ φ_sc n x ^ 2) volume :=
        (hφ_cd.continuous.pow 2).integrable_of_hasCompactSupport
          (hφ_cs.comp_left (zero_pow two_ne_zero))
      have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioo 0 T)) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      simpa using h1.mul_prod h2
    have hGφ_intQ : Integrable (fun z : Spacetime3 ↦ G z i j * φ_sc n z.1)
        ((volume : Measure Vec3).prod (volume.restrict (Set.Ioo 0 T))) := by
      rw [← hμQ_prod]
      exact (hG_lpQ i j).integrable_mul hφ_lpQ
    let F1 : ℝ → ℝ := fun t ↦ ∫ x, u (x, t) i * ∇ (φ_sc n) x j
    let F2 : ℝ → ℝ := fun t ↦ ∫ x, G (x, t) i j * φ_sc n x
    have hF1_cont : ContinuousOn F1 (Set.Icc 0 T) := by
      have hunif := hu_weak v hv_lp
      have hcont_r : ∀ r, ContinuousOn
          (fun t ↦ ∫ x, ⟪u_r r (x, t), v x⟫) (Set.Icc 0 T) := fun r ↦ by
        have hrew : (fun t ↦ ∫ x, ⟪u_r r (x, t), v x⟫) =
            fun t ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k t * ∫ x, ⟪e k x, v x⟫ := by
          funext t
          have hpt : (fun x ↦ ⟪u_r r (x, t), v x⟫) =
              fun x ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k t * ⟪e k x, v x⟫ := by
            funext x; dsimp only [u_r]
            rw [sum_inner]
            refine Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ _ _
          rw [hpt, integral_finsetSum]
          · refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
          · intro k _
            exact (integrable_inner_of_memLp_two
              ((he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1)
              hv_lp).const_mul _
        rw [hrew]
        exact (continuous_finsetSum _ fun k _ ↦
          (hc_cont (φ r) k).mul continuous_const).continuousOn
      have hc := hunif.continuousOn (.of_forall hcont_r)
      have hF1_eq : F1 = fun t ↦ ∫ x, ⟪u (x, t), v x⟫ := by
        funext t; dsimp only [F1]
        exact integral_congr_ae (.of_forall fun x ↦ (hinner_v (fun y ↦ u (y, t)) x).symm)
      rwa [hF1_eq]
    have hF1_int : Integrable F1 (volume.restrict (Set.Ioo 0 T)) :=
      hF1_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hF2_int : Integrable F2 (volume.restrict (Set.Ioo 0 T)) :=
      hGφ_intQ.integral_prod_right
    have hsum_zero_ae : (fun t ↦ F1 t + F2 t) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
      refine (hF1_int.add hF2_int).ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
      let s' : Set ℝ := s ∩ Set.Ioo 0 T
      have hs'_meas : MeasurableSet s' := hs.inter measurableSet_Ioo
      have hrest : (volume.restrict (Set.Ioo 0 T)).restrict s = volume.restrict s' :=
        Measure.restrict_restrict hs
      rw [hrest]
      change ∫ t in s', (F1 t + F2 t) = 0
      rw [integral_add
        (hF1_int.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl))
        (hF2_int.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl))]
      -- Weak limit of the `F1` term via `hu_weak`.
      have hF1_lim : Tendsto
          (fun r ↦ ∫ t in s', ∫ x, u_r r (x, t) i * ∇ (φ_sc n) x j) atTop
          (𝓝 (∫ t in s', F1 t)) := by
        have hunif := hu_weak v hv_lp
        have hrew_r : ∀ r t, ∫ x, u_r r (x, t) i * ∇ (φ_sc n) x j =
            ∫ x, ⟪u_r r (x, t), v x⟫ := fun r t ↦
          integral_congr_ae (.of_forall fun x ↦ (hinner_v (fun y ↦ u_r r (y, t)) x).symm)
        have hrew_u : ∀ t, F1 t = ∫ x, ⟪u (x, t), v x⟫ := fun t ↦
          integral_congr_ae (.of_forall fun x ↦ (hinner_v (fun y ↦ u (y, t)) x).symm)
        simp_rw [hrew_r, hrew_u]
        refine tendsto_setIntegral_of_tendstoUniformlyOn hs'_meas
          (Set.inter_subset_right.trans Ioo_subset_Icc_self) hunif (fun r ↦ ?_) ?_
        · have hcr : Continuous (fun t ↦ ∫ x, ⟪u_r r (x, t), v x⟫) := by
            have hpt : (fun t ↦ ∫ x, ⟪u_r r (x, t), v x⟫) =
                fun t ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k t * ∫ x, ⟪e k x, v x⟫ := by
              funext t
              have hx : (fun x ↦ ⟪u_r r (x, t), v x⟫) =
                  fun x ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k t * ⟪e k x, v x⟫ := by
                funext x; dsimp only [u_r]
                rw [sum_inner]
                exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ _ _
              rw [hx, integral_finsetSum]
              · exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
              · intro k _
                exact (integrable_inner_of_memLp_two
                  ((he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1)
                  hv_lp).const_mul _
            rw [hpt]
            exact continuous_finsetSum _ fun k _ ↦ (hc_cont (φ r) k).mul continuous_const
          exact hcr.continuousOn.integrableOn_Icc.mono_set
            (Set.inter_subset_right.trans Ioo_subset_Icc_self)
        · exact (hF1_cont.congr fun t _ ↦ (hrew_u t).symm).integrableOn_Icc.mono_set
            (Set.inter_subset_right.trans Ioo_subset_Icc_self)
      -- Weak limit of the `F2` term via `hG_weak`.
      let H : Spacetime3 → VelGrad3 := fun z a b ↦
        if a = i then if b = j then s'.indicator (fun _ ↦ φ_sc n z.1) z.2 else 0 else 0
      have hH_meas : ∀ a b : Fin 3, AEStronglyMeasurable (fun z ↦ H z a b) μQ := fun a b ↦ by
        by_cases ha : a = i
        · by_cases hb : b = j
          · have hrew : (fun z : Spacetime3 ↦ H z a b) =
                ((Set.univ : Set Vec3) ×ˢ s').indicator fun z ↦ φ_sc n z.1 := by
              funext z; by_cases hz : z.2 ∈ s' <;> simp [H, ha, hb, hz]
            rw [hrew]
            exact (hφ_cd.continuous.comp continuous_fst).aestronglyMeasurable.indicator
              (MeasurableSet.univ.prod hs'_meas)
          · have hrew : (fun z : Spacetime3 ↦ H z a b) = 0 := by
              funext z; simp [H, ha, hb]
            rw [hrew]; exact aestronglyMeasurable_zero
        · have hrew : (fun z : Spacetime3 ↦ H z a b) = 0 := by
            funext z; simp [H, ha]
          rw [hrew]; exact aestronglyMeasurable_zero
      have hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z))
          (Set.univ ×ˢ Set.Ioo 0 T) volume := by
        have hrew : (fun z : Spacetime3 ↦ velGradNormSq (H z)) =
            ((Set.univ : Set Vec3) ×ˢ s').indicator fun z ↦ φ_sc n z.1 ^ 2 := by
          funext z
          rw [velGradNormSq_apply]
          by_cases hz : z.2 ∈ s' <;> simp [H, hz]
        rw [hrew]
        exact (hφ_lpQ.norm.integrable_sq.congr (.of_forall fun z ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs])).indicator
            (MeasurableSet.univ.prod hs'_meas)
      have hF2_lim := hG_weak H hH_meas hH_int
      have hpair_eq : ∀ (A : Spacetime3 → VelGrad3) (z : Spacetime3),
          velGradPairing (A z) (H z) =
            ((Set.univ : Set Vec3) ×ˢ s').indicator (fun w ↦ A w i j * φ_sc n w.1) z :=
        fun A z ↦ by
          rw [velGradPairing_apply]
          by_cases hz : z.2 ∈ s' <;> simp [H, hz]
      have hpair_r : ∀ r, ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
            velGradPairing (spatialVelGrad (u_r r) z) (H z) =
          ∫ t in s', ∫ x, spatialVelGrad (u_r r) (x, t) i j * φ_sc n x := fun r ↦ by
        simp_rw [hpair_eq]
        change ∫ z, ((Set.univ : Set Vec3) ×ˢ s').indicator
          (fun w ↦ spatialVelGrad (u_r r) w i j * φ_sc n w.1) z ∂μQ = _
        rw [integral_indicator (MeasurableSet.univ.prod hs'_meas)]
        have hrest2 : μQ.restrict ((Set.univ : Set Vec3) ×ˢ s') =
            (volume : Measure Vec3).prod (volume.restrict s') := by
          have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
          dsimp only [μQ]
          rw [Measure.restrict_restrict (MeasurableSet.univ.prod hs'_meas), Set.prod_inter_prod,
            Set.inter_univ, Set.inter_eq_left.mpr Set.inter_subset_right, hvol,
            ← Measure.prod_restrict, Measure.restrict_univ]
        rw [hrest2]
        have hint_r : Integrable (fun z : Spacetime3 ↦
            spatialVelGrad (u_r r) z i j * φ_sc n z.1)
            ((volume : Measure Vec3).prod (volume.restrict s')) := by
          have hcont_g : Continuous (fun z : Spacetime3 ↦ spatialVelGrad (u_r r) z i j) := by
            have hgrad_r : ∀ z, spatialVelGrad (u_r r) z i j =
                ∑ k ∈ Finset.range (φ r), c (φ r) k z.2 * ∇ (fun y ↦ e k y i) z.1 j := by
              intro z
              rw [spatialVelGrad_apply]
              have heval : ∀ (f : Vec3 → ℝ), ∇ f z.1 j = fderiv ℝ f z.1 (single j 1) := fun f ↦ by
                have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
                  (y := fderiv ℝ f z.1) (x := single j 1)
                rw [show ((InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ f z.1)) =
                  ∇ f z.1 from rfl] at h
                rw [← h, EuclideanSpace.inner_single_right]; simp
              have hfun : (fun x : Vec3 ↦ u_r r (x, z.2) i) =
                  fun x : Vec3 ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k z.2 * e k x i := by
                funext x; dsimp only [u_r]
                change (proj i : Vec3 →L[ℝ] ℝ) (∑ k ∈ Finset.range (φ r), c (φ r) k z.2 • e k x) = _
                simp only [map_sum, map_smul, smul_eq_mul]
                exact Finset.sum_congr rfl fun k _ ↦ rfl
              rw [hfun, heval]
              have hek : ∀ k, DifferentiableAt ℝ (fun x : Vec3 ↦ e k x i) z.1 := fun k ↦
                ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (he_prop k).1).differentiable (by simp) z.1
              rw [fderiv_fun_sum fun k _ ↦ (hek k).const_mul (c (φ r) k z.2),
                sum_apply]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [fderiv_const_mul (hek k), smul_apply, smul_eq_mul, ← heval]
            simp_rw [hgrad_r]
            exact continuous_finsetSum _ fun k _ ↦
              ((hc_cont (φ r) k).comp continuous_snd).mul
                ((((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp
                  (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp
                    (he_prop k).1).gradient_right (m := ∞) (by simp))).continuous).comp
                  continuous_fst)
          have h1 : IntegrableOn (fun z : Spacetime3 ↦ spatialVelGrad (u_r r) z i j * φ_sc n z.1)
              (tsupport (φ_sc n) ×ˢ s') volume :=
            ((hcont_g.mul (hφ_cd.continuous.comp continuous_fst)).continuousOn.integrableOn_compact
              (hφ_cs.prod isCompact_Icc)).mono_set
              (Set.prod_mono Subset.rfl (Set.inter_subset_right.trans Ioo_subset_Icc_self))
          have h2 : IntegrableOn (fun z : Spacetime3 ↦ spatialVelGrad (u_r r) z i j * φ_sc n z.1)
              ((tsupport (φ_sc n))ᶜ ×ˢ s') volume := by
            refine (integrableOn_zero (μ := volume) (s := (tsupport (φ_sc n))ᶜ ×ˢ s')).congr_fun ?_
              (hφ_cs.isClosed.isOpen_compl.measurableSet.prod hs'_meas)
            intro z hz
            symm; dsimp only
            rw [image_eq_zero_of_notMem_tsupport hz.1, mul_zero]
          have hunion : (Set.univ : Set Vec3) ×ˢ s' =
              (tsupport (φ_sc n) ×ˢ s') ∪ ((tsupport (φ_sc n))ᶜ ×ˢ s') := by
            ext ⟨x, t⟩; simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union,
              Set.mem_compl_iff]; tauto
          have hint_all := hunion ▸ (h1.union h2)
          have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
          rw [IntegrableOn, hvol, ← Measure.prod_restrict, Measure.restrict_univ] at hint_all
          exact hint_all
        exact integral_prod_symm _ hint_r
      have hpair_G : ∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (H z) =
          ∫ t in s', F2 t := by
        simp_rw [hpair_eq]
        change ∫ z, ((Set.univ : Set Vec3) ×ˢ s').indicator (fun w ↦ G w i j * φ_sc n w.1) z ∂μQ = _
        rw [integral_indicator (MeasurableSet.univ.prod hs'_meas)]
        have hrest2 : μQ.restrict ((Set.univ : Set Vec3) ×ˢ s') =
            (volume : Measure Vec3).prod (volume.restrict s') := by
          have hvol : (volume : Measure Spacetime3) = volume.prod volume := rfl
          dsimp only [μQ]
          rw [Measure.restrict_restrict (MeasurableSet.univ.prod hs'_meas), Set.prod_inter_prod,
            Set.inter_univ, Set.inter_eq_left.mpr Set.inter_subset_right, hvol,
            ← Measure.prod_restrict, Measure.restrict_univ]
        rw [hrest2]
        have hint_s' : Integrable (fun z : Spacetime3 ↦ G z i j * φ_sc n z.1)
            ((volume : Measure Vec3).prod (volume.restrict s')) :=
          hGφ_intQ.mono_measure
            (Measure.prod_mono le_rfl (Measure.restrict_mono Set.inter_subset_right le_rfl))
        exact integral_prod_symm _ hint_s'
      change Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
        velGradPairing (spatialVelGrad (u_r r) z) (H z)) atTop _ at hF2_lim
      simp_rw [hpair_r, hpair_G] at hF2_lim
      -- Classical IBP at every Galerkin level `r` and every time `t`.
      have hzero_r : ∀ r,
          (∫ t in s', ∫ x, u_r r (x, t) i * ∇ (φ_sc n) x j) +
            (∫ t in s', ∫ x, spatialVelGrad (u_r r) (x, t) i j * φ_sc n x) = 0 := fun r ↦ by
        have hslice_ibp : ∀ t : ℝ,
            (∫ x, u_r r (x, t) i * ∇ (φ_sc n) x j) =
              -(∫ x, spatialVelGrad (u_r r) (x, t) i j * φ_sc n x) := fun t ↦ by
          have hcd_sl : ContDiff ℝ ∞ (fun x ↦ u_r r (x, t)) := by
            change ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k t • e k x)
            exact ContDiff.sum fun k _ ↦ (he_prop k).1.const_smul (c (φ r) k t)
          have hwk := hasWeakVelGradOn_of_contDiffOn isOpen_univ
            (hcd_sl.of_le (by simp)).contDiffOn
          have hibp := hwk.2.2 i (φ_sc n) hφ_cd hφ_cs (Set.subset_univ _)
          rw [Measure.restrict_univ] at hibp
          have hcoord_eq := congr_arg (fun w : Vec3 ↦ w j) hibp
          have hlhs_int : ∀ a : Fin 3, Integrable (fun x ↦ (u_r r (x, t) i • ∇ (φ_sc n) x) a)
              volume := fun a ↦
            ((((proj i : Vec3 →L[ℝ] ℝ).continuous.comp hcd_sl.continuous).mul
              ((proj a : Vec3 →L[ℝ] ℝ).continuous.comp
                (hφ_cd.gradient_right (m := ∞)
                  (by simp)).continuous)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ by
                by_contra hnot
                exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hnot])))
          have hrhs_int : ∀ a : Fin 3, Integrable (fun x ↦
              (φ_sc n x • WithLp.toLp 2 (fun b ↦ ∇ (fun y ↦ u_r r (y, t) i) x b)) a) volume :=
            fun a ↦
              ((hφ_cd.continuous.mul ((proj a : Vec3 →L[ℝ] ℝ).continuous.comp
                (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp
                  hcd_sl).gradient_right (m := ∞)
                    (by simp)).continuous)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ by
                  by_contra hnot
                  exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])))
          rw [PiLp.neg_apply, eval_integral_piLp hlhs_int j,
            eval_integral_piLp hrhs_int j] at hcoord_eq
          have h1 : (fun x ↦ (u_r r (x, t) i • ∇ (φ_sc n) x) j) =
              fun x ↦ u_r r (x, t) i * ∇ (φ_sc n) x j := funext fun _ ↦ rfl
          have h2 : (fun x ↦ (φ_sc n x • WithLp.toLp 2
                (fun b ↦ ∇ (fun y ↦ u_r r (y, t) i) x b)) j) =
              fun x ↦ spatialVelGrad (u_r r) (x, t) i j * φ_sc n x :=
            funext fun x ↦ by
              change φ_sc n x * ∇ (fun y ↦ u_r r (y, t) i) x j = _
              rw [spatialVelGrad_apply, mul_comm]
          rw [h1, h2] at hcoord_eq
          exact hcoord_eq
        simp_rw [hslice_ibp, integral_neg, neg_add_cancel]
      have hadd := hF1_lim.add hF2_lim
      exact tendsto_nhds_unique hadd (by simp_rw [hzero_r]; exact tendsto_const_nhds)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_slice_int, hG_slice_meas,
      hsum_zero_ae] with t ht hGi hGm h0
    have hu_int : Integrable (fun x ↦ u (x, t) i * ∇ (φ_sc n) x j) volume := by
      have h1 := integrable_inner_of_memLp_two (hu_slice_lp t (Ioo_subset_Icc_self ht)).1 hv_lp
      exact h1.congr (.of_forall fun x ↦ hinner_v (fun y ↦ u (y, t)) x)
    have hG_lp_t : MemLp (fun x ↦ G (x, t) i j) 2 volume := by
      refine (memLp_two_iff_integrable_sq (hGm i j)).mpr ?_
      refine hGi.mono' ((hGm i j).pow 2) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    have hG_int_t : Integrable (fun x ↦ G (x, t) i j * φ_sc n x) volume :=
      hG_lp_t.integrable_mul (hφ_cd.continuous.memLp_of_hasCompactSupport (p := 2) hφ_cs)
    rw [integral_add hu_int hG_int_t]
    exact h0
  have hibp_all : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∀ (n : ℕ) (i j : Fin 3),
        ∫ x, (u (x, t) i * ∇ (φ_sc n) x j + G (x, t) i j * φ_sc n x) = 0 :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hibp_count n i j
  -- Pass from countable `φ_sc` to every smooth compactly supported scalar test `ψ`.
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_slice_int, hG_slice_meas,
    hibp_all] with t ht hGi hGm hibp
  have hu_t_lp : MemLp (fun x ↦ u (x, t)) 2 volume := (hu_slice_lp t (Ioo_subset_Icc_self ht)).1
  have hG_t_lp : ∀ i j : Fin 3, MemLp (fun x ↦ G (x, t) i j) 2 volume := fun i j ↦ by
    refine (memLp_two_iff_integrable_sq (hGm i j)).mpr ?_
    refine hGi.mono' ((hGm i j).pow 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
  refine ⟨(hu_t_lp.locallyIntegrable one_le_two).locallyIntegrableOn _,
    fun i j ↦ ((hG_t_lp i j).locallyIntegrable one_le_two).locallyIntegrableOn _,
    fun i ψ hψ_cd hψ_cs _ ↦ ?_⟩
  rw [Measure.restrict_univ]
  have hcoord_ibp : ∀ j : Fin 3,
      ∫ x, u (x, t) i * ∇ ψ x j = -(∫ x, ψ x * G (x, t) i j) := fun j ↦ by
    obtain ⟨R, hR⟩ := hψ_cs.isBounded.subset_ball (0 : Vec3)
    let N : ℕ := ⌈max R 0⌉₊
    have hψ_sub : tsupport ψ ⊆ unitBall ((N : ℝ) + 1) := fun x hx ↦ by
      rw [mem_unitBall_iff]
      have h1 : ‖x‖ < R := mem_ball_zero_iff.mp (hR hx)
      have h2 : max R 0 ≤ N := Nat.le_ceil _
      linarith [le_max_left R 0]
    let K : Set Vec3 := Metric.closedBall (0 : Vec3) ((N : ℝ) + 1)
    have hK_comp : IsCompact K := isCompact_closedBall _ _
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have hu_K : IntegrableOn (fun x ↦ |u (x, t) i|) K volume :=
      (((hu_t_lp.locallyIntegrable one_le_two).integrableOn_isCompact hK_comp).norm.mono'
        ((continuous_abs.comp (proj i : Vec3 →L[ℝ] ℝ).continuous).comp_aestronglyMeasurable
          hu_t_lp.aestronglyMeasurable.restrict) (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u (x, t)) i))
    have hG_K : IntegrableOn (fun x ↦ |G (x, t) i j|) K volume :=
      (((hG_t_lp i j).locallyIntegrable one_le_two).integrableOn_isCompact hK_comp).norm.congr
        (.of_forall fun x ↦ Real.norm_eq_abs _)
    let C : ℝ := ∫ x in K, (|u (x, t) i| + |G (x, t) i j|)
    have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hψ_grad_lp : MemLp (fun x ↦ ∇ ψ x j • single i (1 : ℝ)) 2 volume :=
      (((proj j : Vec3 →L[ℝ] ℝ).continuous.comp
        (hψ_cd.gradient_right (m := ∞) (by simp)).continuous).smul
        continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx ↦ by
          by_contra hnot; exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hnot]))
    have huψ_int : Integrable (fun x ↦ u (x, t) i * ∇ ψ x j) volume :=
      (integrable_inner_of_memLp_two hu_t_lp hψ_grad_lp).congr (.of_forall fun x ↦ by
        dsimp only
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
        simp only [RCLike.conj_to_real]; ring)
    have hGψ_int : Integrable (fun x ↦ G (x, t) i j * ψ x) volume :=
      (hG_t_lp i j).integrable_mul (hψ_cd.continuous.memLp_of_hasCompactSupport (p := 2) hψ_cs)
    have hval_zero : ∫ x, (u (x, t) i * ∇ ψ x j + G (x, t) i j * ψ x) = 0 := by
      have habs_le : ∀ ε : ℝ, 0 < ε →
          |∫ x, (u (x, t) i * ∇ ψ x j + G (x, t) i j * ψ x)| ≤ ε * C := fun ε hε ↦ by
        obtain ⟨n, hn_supp, hn_val, hn_grad⟩ := hφ_dense N ψ hψ_cd hψ_cs hψ_sub ε hε
        have hφ_cd := (hφ_prop n).1
        have hφ_cs := (hφ_prop n).2
        have hφ_grad_lp : MemLp (fun x ↦ ∇ (φ_sc n) x j • single i (1 : ℝ)) 2 volume :=
          (((proj j : Vec3 →L[ℝ] ℝ).continuous.comp
            (hφ_cd.gradient_right (m := ∞) (by simp)).continuous).smul
            continuous_const).memLp_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ by
              by_contra hnot; exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hnot]))
        have huφ_int : Integrable (fun x ↦ u (x, t) i * ∇ (φ_sc n) x j) volume :=
          (integrable_inner_of_memLp_two hu_t_lp hφ_grad_lp).congr (.of_forall fun x ↦ by
            dsimp only
            rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
            simp only [RCLike.conj_to_real]; ring)
        have hGφ_int : Integrable (fun x ↦ G (x, t) i j * φ_sc n x) volume :=
          (hG_t_lp i j).integrable_mul (hφ_cd.continuous.memLp_of_hasCompactSupport (p := 2) hφ_cs)
        have hψ_sum : Integrable
            (fun x ↦ u (x, t) i * ∇ ψ x j + G (x, t) i j * ψ x) volume := huψ_int.add hGψ_int
        have hφ_sum : Integrable
            (fun x ↦ u (x, t) i * ∇ (φ_sc n) x j + G (x, t) i j * φ_sc n x) volume :=
          huφ_int.add hGφ_int
        have hdiff_eq : ∫ x, (u (x, t) i * ∇ ψ x j + G (x, t) i j * ψ x) =
            ∫ x, (u (x, t) i * (∇ ψ x j - ∇ (φ_sc n) x j) +
              G (x, t) i j * (ψ x - φ_sc n x)) := by
          rw [← sub_zero (∫ x, _), ← hibp n i j, ← integral_sub hψ_sum hφ_sum]
          refine integral_congr_ae (.of_forall fun x ↦ by ring)
        rw [hdiff_eq]
        have hout_zero : ∀ x ∉ K,
            u (x, t) i * (∇ ψ x j - ∇ (φ_sc n) x j) + G (x, t) i j * (ψ x - φ_sc n x) = 0 := by
          intro x hx
          have hnot_u : x ∉ unitBall ((N : ℝ) + 1) := fun hm ↦
            hx (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp hm).le)
          have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_u (hψ_sub hm)
          have hgradψ0 : ∇ ψ x = 0 :=
            TauCeti.gradient_of_notMem_tsupport fun hm ↦ hnot_u (hψ_sub hm)
          have hφ0 : φ_sc n x = 0 := hn_supp x hnot_u
          have hgradφ0 : ∇ (φ_sc n) x = 0 := by
            have hnot_ts : x ∉ tsupport (φ_sc n) := by
              rw [notMem_tsupport_iff_eventuallyEq]
              filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
              exact hn_supp y fun hm ↦
                hy (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp hm).le)
            exact TauCeti.gradient_of_notMem_tsupport hnot_ts
          simp [hψ0, hgradψ0, hφ0, hgradφ0]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout_zero]
        have hint_diff : IntegrableOn
            (fun x ↦ u (x, t) i * (∇ ψ x j - ∇ (φ_sc n) x j) +
              G (x, t) i j * (ψ x - φ_sc n x)) K volume :=
          (hψ_sum.sub hφ_sum).integrableOn.congr_fun
            (fun x _ ↦ by simp only [Pi.sub_apply]; ring) hK_meas
        calc |∫ x in K, (u (x, t) i * (∇ ψ x j - ∇ (φ_sc n) x j) +
                G (x, t) i j * (ψ x - φ_sc n x))|
            ≤ ∫ x in K, ‖u (x, t) i * (∇ ψ x j - ∇ (φ_sc n) x j) +
                G (x, t) i j * (ψ x - φ_sc n x)‖ := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun x ↦ u (x, t) i * (∇ ψ x j - ∇ (φ_sc n) x j) +
                  G (x, t) i j * (ψ x - φ_sc n x))
          _ ≤ ∫ x in K, ε * (|u (x, t) i| + |G (x, t) i j|) := by
              refine setIntegral_mono_on hint_diff.norm ((hu_K.add hG_K).const_mul ε) hK_meas
                fun x _ ↦ ?_
              rw [Real.norm_eq_abs]
              have hgj : |∇ ψ x j - ∇ (φ_sc n) x j| ≤ ε := by
                have h1 : |∇ (φ_sc n) x j - ∇ ψ x j| ≤ ‖∇ (φ_sc n) x - ∇ ψ x‖ := by
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ (φ_sc n) x - ∇ ψ x) j
                rw [abs_sub_comm] at h1
                exact h1.trans (hn_grad x)
              have hval : |ψ x - φ_sc n x| ≤ ε := by
                rw [abs_sub_comm]; exact hn_val x
              calc |u (x, t) i * (∇ ψ x j - ∇ (φ_sc n) x j) + G (x, t) i j * (ψ x - φ_sc n x)|
                  ≤ |u (x, t) i * (∇ ψ x j - ∇ (φ_sc n) x j)| +
                      |G (x, t) i j * (ψ x - φ_sc n x)| := abs_add_le _ _
                _ = |u (x, t) i| * |∇ ψ x j - ∇ (φ_sc n) x j| +
                      |G (x, t) i j| * |ψ x - φ_sc n x| := by rw [abs_mul, abs_mul]
                _ ≤ |u (x, t) i| * ε + |G (x, t) i j| * ε :=
                    add_le_add (mul_le_mul_of_nonneg_left hgj (abs_nonneg _))
                      (mul_le_mul_of_nonneg_left hval (abs_nonneg _))
                _ = ε * (|u (x, t) i| + |G (x, t) i j|) := by ring
          _ = ε * C := integral_const_mul ε _
      by_contra hne
      have hpos : 0 < |∫ x, (u (x, t) i * ∇ ψ x j + G (x, t) i j * ψ x)| := abs_pos.mpr hne
      have hle := habs_le (|∫ x, (u (x, t) i * ∇ ψ x j + G (x, t) i j * ψ x)| / (2 * (C + 1)))
        (by positivity)
      have hC1 : 0 < 2 * (C + 1) := by linarith
      have hfrac : C / (2 * (C + 1)) < 1 := (div_lt_one hC1).mpr (by linarith)
      have hmul : |∫ x, (u (x, t) i * ∇ ψ x j + G (x, t) i j * ψ x)| / (2 * (C + 1)) * C =
          |∫ x, (u (x, t) i * ∇ ψ x j + G (x, t) i j * ψ x)| * (C / (2 * (C + 1))) := by ring
      rw [hmul] at hle
      nlinarith
    rw [integral_add huψ_int hGψ_int] at hval_zero
    have hcomm : ∫ x, ψ x * G (x, t) i j = ∫ x, G (x, t) i j * ψ x :=
      integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    linarith
  have hlhs_int : ∀ j : Fin 3, Integrable (fun x ↦ (u (x, t) i • ∇ ψ x) j) volume := fun j ↦ by
    have hgrad_lp : MemLp (fun x ↦ ∇ ψ x j • single i (1 : ℝ)) 2 volume :=
      (((proj j : Vec3 →L[ℝ] ℝ).continuous.comp
        (hψ_cd.gradient_right (m := ∞) (by simp)).continuous).smul
        continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx ↦ by
          by_contra hnot; exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hnot]))
    exact (integrable_inner_of_memLp_two hu_t_lp hgrad_lp).congr (.of_forall fun x ↦ by
      change ⟪u (x, t), ∇ ψ x j • single i (1 : ℝ)⟫ = u (x, t) i * ∇ ψ x j
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [RCLike.conj_to_real]; ring)
  have hrhs_int : ∀ j : Fin 3, Integrable (fun x ↦ (ψ x • WithLp.toLp 2 (G (x, t) i)) j) volume :=
    fun j ↦ ((hG_t_lp i j).integrable_mul
      (hψ_cd.continuous.memLp_of_hasCompactSupport (p := 2) hψ_cs)).congr
      (.of_forall fun x ↦ mul_comm _ _)
  ext j
  rw [PiLp.neg_apply, eval_integral_piLp hlhs_int j, eval_integral_piLp hrhs_int j]
  exact hcoord_ibp j

/-- Passage to the limit in the weak momentum identity for a separated basis mode test
function. -/
lemma weak_momentum_mode_of_galerkin_limit {T : ℝ} (hT : 0 < T) {u₀ : Vec3 → Vec3}
    {e : ℕ → Vec3 → Vec3}
    (he_prop : ∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧
      ∀ x, spatialDiv (e k) x = 0)
    {c : ℕ → ℕ → ℝ → ℝ}
    (hc_cont : ∀ m k, Continuous (c m k))
    (hc_norm : ∀ m t, ∑ k ∈ Finset.range m, c m k t ^ 2 =
      ∫ x, ‖∑ k ∈ Finset.range m, c m k t • e k x‖ ^ 2)
    (hc_bdd : ∀ m t, 0 ≤ t → ∑ k ∈ Finset.range m, c m k t ^ 2 ≤ ∫ x, ‖u₀ x‖ ^ 2)
    (hc_mom : ∀ m k, k < m → ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo 0 T →
      ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
        (-⟪∑ r ∈ Finset.range m, c m r z.2 • e r z.1, deriv η z.2 • e k z.1⟫ +
          velGradPairing (spatialVelGrad
            (fun w ↦ ∑ r ∈ Finset.range m, c m r w.2 • e r w.1) z)
            (fun i j ↦ η z.2 * ∇ (fun y ↦ e k y i) z.1 j) -
          convPairing (∑ r ∈ Finset.range m, c m r z.2 • e r z.1)
            (fun i j ↦ η z.2 * ∇ (fun y ↦ e k y i) z.1 j)) = 0)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3}
    (hu_lpQ : MemLp u 2 (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)))
    (hu_norm_sq : ∫ z in Set.univ ×ˢ Set.Ioo 0 T, ‖u z‖ ^ 2 ≤ T * ∫ x, ‖u₀ x‖ ^ 2)
    (hu_weak : ∀ v : Vec3 → Vec3, MemLp v 2 volume →
      TendstoUniformlyOn
        (fun r t ↦ ∫ x, ⟪∑ k ∈ Finset.range (φ r), c (φ r) k t • e k x, v x⟫)
        (fun t ↦ ∫ x, ⟪u (x, t), v x⟫) atTop (Set.Icc 0 T))
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (Set.univ ×ˢ Set.Ioo 0 T) volume)
    (hG_meas : ∀ i j, AEStronglyMeasurable (fun z ↦ G z i j)
      (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)))
    (hG_weak : ∀ H : Spacetime3 → VelGrad3,
      (∀ i j, AEStronglyMeasurable (fun z ↦ H z i j)
        (volume.restrict (Set.univ ×ˢ Set.Ioo 0 T))) →
      IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Set.Ioo 0 T) volume →
      Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          velGradPairing (spatialVelGrad
            (fun w ↦ ∑ k ∈ Finset.range (φ r), c (φ r) k w.2 • e k w.1) z) (H z))
        atTop (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (H z))))
    (hstrong : ∀ R : ℝ, 0 < R →
      Tendsto (fun r ↦ ∫ z in Metric.ball (0 : Vec3) R ×ˢ Set.Ioo 0 T,
        ‖(∑ k ∈ Finset.range (φ r), c (φ r) k z.2 • e k z.1) - u z‖ ^ 2) atTop (𝓝 0))
    (k : ℕ) {η : ℝ → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Set.Ioo 0 T) :
    let Hk : Spacetime3 → VelGrad3 := fun z i j ↦ η z.2 * ∇ (fun y ↦ e k y i) z.1 j
    IntegrableOn (fun z ↦ -⟪u z, deriv η z.2 • e k z.1⟫ +
        velGradPairing (G z) (Hk z) - convPairing (u z) (Hk z))
      (Set.univ ×ˢ Set.Ioo 0 T) volume ∧
    ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
      (-⟪u z, deriv η z.2 • e k z.1⟫ +
        velGradPairing (G z) (Hk z) - convPairing (u z) (Hk z)) = 0 := by
  intro Hk
  let μQ : Measure Spacetime3 := volume.restrict (Set.univ ×ˢ Set.Ioo 0 T)
  have hμQ_prod : μQ = (volume : Measure Vec3).prod (volume.restrict (Set.Ioo 0 T)) :=
    restrict_univ_prod_Ioo T
  let E₀ : ℝ := ∫ x, ‖u₀ x‖ ^ 2
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let u_r : ℕ → Spacetime3 → Vec3 := fun r z ↦
    ∑ j ∈ Finset.range (φ r), c (φ r) j z.2 • e j z.1
  have hu_r_cont : ∀ r, Continuous (u_r r) := fun r ↦
    continuous_finsetSum _ fun j _ ↦
      ((hc_cont (φ r) j).comp continuous_snd).smul ((he_prop j).1.continuous.comp continuous_fst)
  have he_lp : MemLp (e k) 2 volume :=
    (he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1
  have hdt_cd : Continuous (deriv η) := hη_cd.continuous_deriv (by simp)
  have hHk_cont : ∀ i j : Fin 3, Continuous (fun z ↦ Hk z i j) := fun i j ↦
    (hη_cd.continuous.comp continuous_snd).mul
      ((((proj j : Vec3 →L[ℝ] ℝ).contDiff.comp
        (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp
          (he_prop k).1).gradient_right (m := ∞) (by simp))).continuous).comp continuous_fst)
  obtain ⟨R0, hR0⟩ := (he_prop k).2.1.isBounded.subset_ball (0 : Vec3)
  let R : ℝ := max R0 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htsupp_ek : tsupport (e k) ⊆ Metric.ball (0 : Vec3) R := fun x hx ↦
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp (hR0 hx)).trans_le (le_max_left _ _))
  have hHk_zero_out : ∀ z : Spacetime3, z.1 ∉ Metric.ball (0 : Vec3) R → ∀ i j, Hk z i j = 0 := by
    intro z hz i j
    have hnot_ek : z.1 ∉ tsupport (e k) := fun hm ↦ hz (htsupp_ek hm)
    have hnot_i : z.1 ∉ tsupport (fun y ↦ e k y i) :=
      notMem_tsupport_iff_eventuallyEq.mpr
        ((notMem_tsupport_iff_eventuallyEq.mp hnot_ek).mono fun y hy ↦ by simp [hy])
    simp [Hk, TauCeti.gradient_of_notMem_tsupport hnot_i]
  have hHk_cs : ∀ i j : Fin 3, HasCompactSupport (fun z ↦ Hk z i j) := fun i j ↦
    HasCompactSupport.of_support_subset_isCompact ((isCompact_closedBall 0 R).prod hη_cs) fun z hz ↦
      ⟨by by_contra hnot
          have hb : z.1 ∉ Metric.ball (0 : Vec3) R := fun hm ↦
            hnot (Metric.ball_subset_closedBall hm)
          exact hz (hHk_zero_out z hb i j),
       by by_contra hnot
          exact hz (by simp [Hk, image_eq_zero_of_notMem_tsupport hnot])⟩
  have hHk_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z i j, |Hk z i j| ≤ M := by
    have h1 : ∀ i j : Fin 3, ∃ Mij : ℝ, ∀ z, |Hk z i j| ≤ Mij := fun i j ↦ by
      obtain ⟨Mij, hMij⟩ := (hHk_cs i j).exists_bound_of_continuous (hHk_cont i j)
      exact ⟨Mij, fun z ↦ by simpa [Real.norm_eq_abs] using hMij z⟩
    choose Mij hMij using h1
    let M : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 3 × Fin 3 ↦ Mij p.1 p.2)
    exact ⟨M, le_max_left _ _, fun z i j ↦ (hMij i j z).trans
      ((Finset.le_sup' (fun p : Fin 3 × Fin 3 ↦ Mij p.1 p.2)
        (Finset.mem_univ (i, j))).trans (le_max_right _ _))⟩
  obtain ⟨M, hM0, hM⟩ := hHk_bdd
  -- Integrability of the three limit terms on `univ ×ˢ Ioo 0 T`.
  have hdt_lpQ : MemLp (fun z : Spacetime3 ↦ deriv η z.2 • e k z.1) 2 μQ := by
    have hcont : Continuous (fun z : Spacetime3 ↦ deriv η z.2 • e k z.1) :=
      (hdt_cd.comp continuous_snd).smul ((he_prop k).1.continuous.comp continuous_fst)
    have hcs : HasCompactSupport (fun z : Spacetime3 ↦ deriv η z.2 • e k z.1) :=
      HasCompactSupport.of_support_subset_isCompact ((he_prop k).2.1.prod hη_cs) fun z hz ↦
        ⟨by by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot]),
         by by_contra hnot
            exact hz (by
              dsimp only; rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]; simp)⟩
    exact (hcont.memLp_of_hasCompactSupport hcs).restrict (Set.univ ×ˢ Set.Ioo 0 T)
  have hint1 : IntegrableOn (fun z ↦ -⟪u z, deriv η z.2 • e k z.1⟫)
      (Set.univ ×ˢ Set.Ioo 0 T) volume :=
    (integrable_inner_of_memLp_two hu_lpQ hdt_lpQ).neg
  have hHk_int : IntegrableOn (fun z ↦ velGradNormSq (Hk z)) (Set.univ ×ˢ Set.Ioo 0 T) volume := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((hHk_cont i j).pow 2).integrable_of_hasCompactSupport
      ((hHk_cs i j).comp_left (zero_pow two_ne_zero))).integrableOn
  have hint2 : IntegrableOn (fun z ↦ velGradPairing (G z) (Hk z))
      (Set.univ ×ˢ Set.Ioo 0 T) volume := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hGij : MemLp (fun z ↦ G z i j) 2 μQ := by
      refine (memLp_two_iff_integrable_sq (hG_meas i j)).mpr ?_
      refine hG_int.mono' ((hG_meas i j).pow 2) (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    exact hGij.integrable_mul
      (((hHk_cont i j).memLp_of_hasCompactSupport (p := 2) (hHk_cs i j)).restrict
        (Set.univ ×ˢ Set.Ioo 0 T))
  have hint3 : IntegrableOn (fun z ↦ convPairing (u z) (Hk z))
      (Set.univ ×ˢ Set.Ioo 0 T) volume := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hmeas : AEStronglyMeasurable (fun z ↦ u z i * u z j * Hk z i j) μQ :=
      ((((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
            hu_lpQ.aestronglyMeasurable).mul
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
            hu_lpQ.aestronglyMeasurable)).mul
        (hHk_cont i j).aestronglyMeasurable)
    refine (hu_lpQ.norm.integrable_sq.const_mul M).mono' hmeas (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hi : |u z i| ≤ ‖u z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u z) i
    have hj : |u z j| ≤ ‖u z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u z) j
    calc |u z i| * |u z j| * |Hk z i j|
        ≤ (‖u z‖ * ‖u z‖) * M :=
          mul_le_mul (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) (hM z i j)
            (abs_nonneg _) (by positivity)
      _ = M * ‖u z‖ ^ 2 := by ring
  refine ⟨(hint1.add hint2).sub hint3, ?_⟩
  -- Term 1 limit (time derivative).
  have hlim1 : Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
        -⟪u_r r z, deriv η z.2 • e k z.1⟫) atTop
      (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 T, -⟪u z, deriv η z.2 • e k z.1⟫)) := by
    have hprod_r : ∀ r, ∫ z in Set.univ ×ˢ Set.Ioo 0 T, -⟪u_r r z, deriv η z.2 • e k z.1⟫ =
        ∫ t in Set.Ioo 0 T, -(deriv η t * ∫ x, ⟪u_r r (x, t), e k x⟫) := fun r ↦ by
      have hint_r : Integrable (fun z ↦ -⟪u_r r z, deriv η z.2 • e k z.1⟫)
          ((volume : Measure Vec3).prod (volume.restrict (Set.Ioo 0 T))) := by
        rw [← hμQ_prod]
        have hu_r_lpQ : MemLp (u_r r) 2 μQ := by
          refine (memLp_two_iff_integrable_sq_norm (hu_r_cont r).aestronglyMeasurable).mpr ?_
          let Kr : Set Vec3 := ⋃ j ∈ Finset.range (φ r), tsupport (e j)
          have hKr : IsCompact Kr :=
            (Finset.range (φ r)).isCompact_biUnion fun j _ ↦ (he_prop j).2.1
          have h1 : IntegrableOn (fun z ↦ ‖u_r r z‖ ^ 2) (Kr ×ˢ Set.Ioo 0 T) volume :=
            (((hu_r_cont r).norm.pow 2).continuousOn.integrableOn_compact
              (hKr.prod isCompact_Icc)).mono_set (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
          have h2 : IntegrableOn (fun z ↦ ‖u_r r z‖ ^ 2) (Krᶜ ×ˢ Set.Ioo 0 T) volume := by
            refine (integrableOn_zero (μ := volume) (s := Krᶜ ×ˢ Set.Ioo 0 T)).congr_fun ?_
              (hKr.isClosed.isOpen_compl.measurableSet.prod measurableSet_Ioo)
            intro z hz
            have h0 : u_r r z = 0 := Finset.sum_eq_zero fun j hj ↦ by
              rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hz.1 (Set.mem_biUnion hj hm), smul_zero]
            simp [h0]
          have hunion : (Set.univ : Set Vec3) ×ˢ Set.Ioo 0 T =
              (Kr ×ˢ Set.Ioo 0 T) ∪ (Krᶜ ×ˢ Set.Ioo 0 T) := by
            ext ⟨x, t⟩; simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union,
              Set.mem_compl_iff]; tauto
          change IntegrableOn (fun z ↦ ‖u_r r z‖ ^ 2) (Set.univ ×ˢ Set.Ioo 0 T) volume
          rw [hunion]; exact h1.union h2
        exact (integrable_inner_of_memLp_two hu_r_lpQ hdt_lpQ).neg
      change ∫ z, -⟪u_r r z, deriv η z.2 • e k z.1⟫ ∂μQ = _
      rw [hμQ_prod, integral_prod_symm _ hint_r]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      simp_rw [real_inner_smul_right, integral_neg, integral_const_mul]
    have hprod_u : ∫ z in Set.univ ×ˢ Set.Ioo 0 T, -⟪u z, deriv η z.2 • e k z.1⟫ =
        ∫ t in Set.Ioo 0 T, -(deriv η t * ∫ x, ⟪u (x, t), e k x⟫) := by
      have hint_u : Integrable (fun z ↦ -⟪u z, deriv η z.2 • e k z.1⟫)
          ((volume : Measure Vec3).prod (volume.restrict (Set.Ioo 0 T))) := by
        rwa [← hμQ_prod]
      change ∫ z, -⟪u z, deriv η z.2 • e k z.1⟫ ∂μQ = _
      rw [hμQ_prod, integral_prod_symm _ hint_u]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      simp_rw [real_inner_smul_right, integral_neg, integral_const_mul]
    simp_rw [hprod_r, hprod_u]
    obtain ⟨Md, hMd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hdt_cd.continuousOn
    have hunif_mul : TendstoUniformlyOn
        (fun r t ↦ -(deriv η t * ∫ x, ⟪u_r r (x, t), e k x⟫))
        (fun t ↦ -(deriv η t * ∫ x, ⟪u (x, t), e k x⟫)) atTop (Set.Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h1 := Metric.tendstoUniformlyOn_iff.mp (hu_weak (e k) he_lp)
        (ε / (max Md 0 + 1)) (by positivity)
      filter_upwards [h1] with r hr t ht
      have hrt := hr t ht
      rw [Real.dist_eq] at hrt ⊢
      have hrew : -(deriv η t * ∫ x, ⟪u (x, t), e k x⟫) -
            -(deriv η t * ∫ x, ⟪u_r r (x, t), e k x⟫) =
          deriv η t * ((∫ x, ⟪u_r r (x, t), e k x⟫) - ∫ x, ⟪u (x, t), e k x⟫) := by ring
      rw [hrew, abs_mul]
      have hdt_le : |deriv η t| ≤ max Md 0 :=
        (show |deriv η t| ≤ Md by simpa [Real.norm_eq_abs] using hMd t ht).trans (le_max_left _ _)
      have hdiff_lt : |(∫ x, ⟪u_r r (x, t), e k x⟫) - ∫ x, ⟪u (x, t), e k x⟫| <
          ε / (max Md 0 + 1) := by
        rw [abs_sub_comm]; exact hrt
      have hpos : 0 < max Md 0 + 1 := by linarith [le_max_right Md 0]
      calc |deriv η t| * |(∫ x, ⟪u_r r (x, t), e k x⟫) - ∫ x, ⟪u (x, t), e k x⟫|
          ≤ max Md 0 * (ε / (max Md 0 + 1)) :=
            mul_le_mul hdt_le hdiff_lt.le (abs_nonneg _) (le_max_right _ _)
        _ < ε := by
            have hfrac : max Md 0 / (max Md 0 + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
            have hmul : max Md 0 * (ε / (max Md 0 + 1)) = ε * (max Md 0 / (max Md 0 + 1)) := by
              ring
            rw [hmul]; nlinarith
    have hcont_r : ∀ r, Continuous (fun t ↦ -(deriv η t * ∫ x, ⟪u_r r (x, t), e k x⟫)) := fun r ↦ by
      have hrew : (fun t ↦ ∫ x, ⟪u_r r (x, t), e k x⟫) =
          fun t ↦ ∑ j ∈ Finset.range (φ r), c (φ r) j t * ∫ x, ⟪e j x, e k x⟫ := by
        funext t
        have hpt : (fun x ↦ ⟪u_r r (x, t), e k x⟫) =
            fun x ↦ ∑ j ∈ Finset.range (φ r), c (φ r) j t * ⟪e j x, e k x⟫ := by
          funext x; dsimp only [u_r]
          rw [sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
        rw [hpt, integral_finsetSum]
        · exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
        · intro j _
          exact (integrable_inner_of_memLp_two
            ((he_prop j).1.continuous.memLp_of_hasCompactSupport (he_prop j).2.1)
            he_lp).const_mul _
      rw [show (fun t ↦ -(deriv η t * ∫ x, ⟪u_r r (x, t), e k x⟫)) =
        fun t ↦ -(deriv η t * ∑ j ∈ Finset.range (φ r),
          c (φ r) j t * ∫ x, ⟪e j x, e k x⟫) from
          funext fun t ↦ by rw [congr_fun hrew t]]
      exact (hdt_cd.mul (continuous_finsetSum _ fun j _ ↦
        (hc_cont (φ r) j).mul continuous_const)).neg
    have hcont_u : ContinuousOn (fun t ↦ -(deriv η t * ∫ x, ⟪u (x, t), e k x⟫)) (Set.Icc 0 T) :=
      hunif_mul.continuousOn (.of_forall fun r ↦ (hcont_r r).continuousOn)
    exact tendsto_setIntegral_of_tendstoUniformlyOn measurableSet_Ioo Ioo_subset_Icc_self hunif_mul
      (fun r ↦ (hcont_r r).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hcont_u.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  -- Term 2 limit (viscous term via `hG_weak`).
  have hlim2 : Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
        velGradPairing (spatialVelGrad (u_r r) z) (Hk z)) atTop
      (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (Hk z))) :=
    hG_weak Hk (fun i j ↦ (hHk_cont i j).aestronglyMeasurable) hHk_int
  -- Term 3 limit (convective term via strong L²(B_R × (0, T)) convergence).
  have hlim3 : Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
        convPairing (u_r r z) (Hk z)) atTop
      (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 T, convPairing (u z) (Hk z))) := by
    let BR : Set Spacetime3 := Metric.ball (0 : Vec3) R ×ˢ Set.Ioo 0 T
    let μR : Measure Spacetime3 := volume.restrict BR
    have hBR_meas : MeasurableSet BR := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
    have hBR_sub : BR ⊆ Set.univ ×ˢ Set.Ioo 0 T := Set.prod_mono (Set.subset_univ _) Subset.rfl
    have hrew_r : ∀ r, ∫ z in Set.univ ×ˢ Set.Ioo 0 T, convPairing (u_r r z) (Hk z) =
        ∫ z in BR, convPairing (u_r r z) (Hk z) := fun r ↦ by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := BR),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.univ ×ˢ Set.Ioo 0 T)]
      · intro z hz
        by_cases h1 : z.1 ∈ Metric.ball (0 : Vec3) R
        · have h2 : z.2 ∉ Set.Ioo 0 T := fun hm ↦ hz ⟨Set.mem_univ _, hm⟩
          have hη0 : η z.2 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ h2 (hη_sub hm)
          simp [convPairing_apply, Hk, hη0]
        · simp [convPairing_apply, hHk_zero_out z h1]
      · intro z hz
        rw [Set.mem_prod, not_and_or] at hz
        rcases hz with h1 | h2
        · simp [convPairing_apply, hHk_zero_out z h1]
        · have hη0 : η z.2 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ h2 (hη_sub hm)
          simp [convPairing_apply, Hk, hη0]
    have hrew_u : ∫ z in Set.univ ×ˢ Set.Ioo 0 T, convPairing (u z) (Hk z) =
        ∫ z in BR, convPairing (u z) (Hk z) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := BR),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.univ ×ˢ Set.Ioo 0 T)]
      · intro z hz
        by_cases h1 : z.1 ∈ Metric.ball (0 : Vec3) R
        · have h2 : z.2 ∉ Set.Ioo 0 T := fun hm ↦ hz ⟨Set.mem_univ _, hm⟩
          have hη0 : η z.2 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ h2 (hη_sub hm)
          simp [convPairing_apply, Hk, hη0]
        · simp [convPairing_apply, hHk_zero_out z h1]
      · intro z hz
        rw [Set.mem_prod, not_and_or] at hz
        rcases hz with h1 | h2
        · simp [convPairing_apply, hHk_zero_out z h1]
        · have hη0 : η z.2 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ h2 (hη_sub hm)
          simp [convPairing_apply, Hk, hη0]
    simp_rw [hrew_r, hrew_u]
    have hu_lpR : MemLp u 2 μR := hu_lpQ.mono_measure (Measure.restrict_mono hBR_sub le_rfl)
    have hbound : ∀ r,
        ‖(∫ z in BR, convPairing (u_r r z) (Hk z)) - ∫ z in BR, convPairing (u z) (Hk z)‖ ≤
          9 * M * Real.sqrt (4 * T * E₀) *
            Real.sqrt (∫ z in BR, ‖u_r r z - u z‖ ^ 2) := fun r ↦ by
      have hu_r_lpR : MemLp (u_r r) 2 μR := by
        refine (memLp_two_iff_integrable_sq_norm (hu_r_cont r).aestronglyMeasurable).mpr ?_
        exact (((hu_r_cont r).norm.pow 2).continuousOn.integrableOn_compact
          ((isCompact_closedBall 0 R).prod isCompact_Icc)).mono_set
          (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
      have hint_cr : IntegrableOn (fun z ↦ convPairing (u_r r z) (Hk z)) BR volume := by
        refine integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ ?_
        have hcont_c : Continuous (fun z ↦ u_r r z i * u_r r z j * Hk z i j) :=
          (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp (hu_r_cont r)).mul
            ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp (hu_r_cont r))).mul (hHk_cont i j)
        exact (hcont_c.continuousOn.integrableOn_compact
          ((isCompact_closedBall 0 R).prod isCompact_Icc)).mono_set
          (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
      have hint_cu : IntegrableOn (fun z ↦ convPairing (u z) (Hk z)) BR volume :=
        hint3.mono_set hBR_sub
      rw [← integral_sub hint_cr hint_cu]
      have hsum_lp : MemLp (fun z ↦ ‖u_r r z‖ + ‖u z‖) 2 μR := hu_r_lpR.norm.add hu_lpR.norm
      have hdiff_lp : MemLp (fun z ↦ ‖u_r r z - u z‖) 2 μR := (hu_r_lpR.sub hu_lpR).norm
      have hprod_int : Integrable (fun z ↦ (‖u_r r z‖ + ‖u z‖) * ‖u_r r z - u z‖) μR :=
        hsum_lp.integrable_mul hdiff_lp
      have hcs : ∫ z in BR, (‖u_r r z‖ + ‖u z‖) * ‖u_r r z - u z‖ ≤
          Real.sqrt (∫ z in BR, (‖u_r r z‖ + ‖u z‖) ^ 2) *
            Real.sqrt (∫ z in BR, ‖u_r r z - u z‖ ^ 2) := by
        have h1 := abs_real_inner_le_norm (hsum_lp.toLp _) (hdiff_lp.toLp _)
        have hin : ⟪hsum_lp.toLp _, hdiff_lp.toLp _⟫ =
            ∫ z in BR, (‖u_r r z‖ + ‖u z‖) * ‖u_r r z - u z‖ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hsum_lp.coeFn_toLp, hdiff_lp.coeFn_toLp] with z hz1 hz2
          rw [hz1, hz2, RCLike.inner_apply]; simp only [RCLike.conj_to_real]; ring
        have hn1 : ‖hsum_lp.toLp _‖ = Real.sqrt (∫ z in BR, (‖u_r r z‖ + ‖u z‖) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          simp_rw [real_inner_self_eq_norm_sq]
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [hsum_lp.coeFn_toLp] with z hz
          rw [hz, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have hn2 : ‖hdiff_lp.toLp _‖ = Real.sqrt (∫ z in BR, ‖u_r r z - u z‖ ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          simp_rw [real_inner_self_eq_norm_sq]
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [hdiff_lp.coeFn_toLp] with z hz
          rw [hz, Real.norm_of_nonneg (norm_nonneg _)]
        rw [hin, hn1, hn2] at h1
        exact (le_abs_self _).trans h1
      have hur_sq_le : ∫ z in BR, ‖u_r r z‖ ^ 2 ≤ T * E₀ := by
        let Kr : Set Vec3 := ⋃ j ∈ Finset.range (φ r), tsupport (e j)
        have hKr : IsCompact Kr := (Finset.range (φ r)).isCompact_biUnion fun j _ ↦ (he_prop j).2.1
        have hint_urQ : IntegrableOn (fun z ↦ ‖u_r r z‖ ^ 2) (Set.univ ×ˢ Set.Ioo 0 T) volume := by
          have h1 : IntegrableOn (fun z ↦ ‖u_r r z‖ ^ 2) (Kr ×ˢ Set.Ioo 0 T) volume :=
            (((hu_r_cont r).norm.pow 2).continuousOn.integrableOn_compact
              (hKr.prod isCompact_Icc)).mono_set (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
          have h2 : IntegrableOn (fun z ↦ ‖u_r r z‖ ^ 2) (Krᶜ ×ˢ Set.Ioo 0 T) volume := by
            refine (integrableOn_zero (μ := volume) (s := Krᶜ ×ˢ Set.Ioo 0 T)).congr_fun ?_
              (hKr.isClosed.isOpen_compl.measurableSet.prod measurableSet_Ioo)
            intro z hz
            have h0 : u_r r z = 0 := Finset.sum_eq_zero fun j hj ↦ by
              rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hz.1 (Set.mem_biUnion hj hm), smul_zero]
            simp [h0]
          have hunion : (Set.univ : Set Vec3) ×ˢ Set.Ioo 0 T =
              (Kr ×ˢ Set.Ioo 0 T) ∪ (Krᶜ ×ˢ Set.Ioo 0 T) := by
            ext ⟨x, t⟩; simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union,
              Set.mem_compl_iff]; tauto
          change IntegrableOn (fun z ↦ ‖u_r r z‖ ^ 2) (Set.univ ×ˢ Set.Ioo 0 T) volume
          rw [hunion]; exact h1.union h2
        calc ∫ z in BR, ‖u_r r z‖ ^ 2
            ≤ ∫ z in Set.univ ×ˢ Set.Ioo 0 T, ‖u_r r z‖ ^ 2 :=
              setIntegral_mono_set hint_urQ (.of_forall fun _ ↦ sq_nonneg _)
                (Eventually.of_forall hBR_sub)
          _ = ∫ t in Set.Ioo 0 T, ∫ x, ‖u_r r (x, t)‖ ^ 2 := by
              have hp : Integrable (fun z ↦ ‖u_r r z‖ ^ 2)
                  ((volume : Measure Vec3).prod (volume.restrict (Set.Ioo 0 T))) := by
                rwa [← hμQ_prod]
              change ∫ z, ‖u_r r z‖ ^ 2 ∂μQ = _
              rw [hμQ_prod, integral_prod_symm _ hp]
          _ ≤ ∫ _t in Set.Ioo 0 T, E₀ := by
              refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                measurableSet_Ioo fun t ht ↦ ?_
              · have hp : Integrable (fun z ↦ ‖u_r r z‖ ^ 2)
                    ((volume : Measure Vec3).prod (volume.restrict (Set.Ioo 0 T))) := by
                  rwa [← hμQ_prod]
                exact hp.integral_prod_right
              · rw [← hc_norm (φ r) t]
                exact hc_bdd (φ r) t (Ioo_subset_Icc_self ht).1
          _ = T * E₀ := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
                ENNReal.toReal_ofReal hT.le]
      have hu_sq_le : ∫ z in BR, ‖u z‖ ^ 2 ≤ T * E₀ :=
        (setIntegral_mono_set hu_lpQ.norm.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hBR_sub)).trans hu_norm_sq
      have hsum_sq_le : ∫ z in BR, (‖u_r r z‖ + ‖u z‖) ^ 2 ≤ 4 * T * E₀ := by
        have h1 : ∫ z in BR, (‖u_r r z‖ + ‖u z‖) ^ 2 ≤
            (2 * ∫ z in BR, ‖u_r r z‖ ^ 2) + (2 * ∫ z in BR, ‖u z‖ ^ 2) := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hu_r_lpR.norm.integrable_sq.const_mul 2)
              (hu_lpR.norm.integrable_sq.const_mul 2)]
          refine setIntegral_mono_on hsum_lp.integrable_sq
            ((hu_r_lpR.norm.integrable_sq.const_mul 2).add (hu_lpR.norm.integrable_sq.const_mul 2))
            hBR_meas fun z _ ↦ ?_
          nlinarith [sq_nonneg (‖u_r r z‖ - ‖u z‖)]
        linarith
      calc ‖∫ z in BR, (convPairing (u_r r z) (Hk z) - convPairing (u z) (Hk z))‖
          ≤ ∫ z in BR, ‖convPairing (u_r r z) (Hk z) - convPairing (u z) (Hk z)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z in BR, (9 * M) * ((‖u_r r z‖ + ‖u z‖) * ‖u_r r z - u z‖) := by
            refine setIntegral_mono_on (hint_cr.sub hint_cu).norm (hprod_int.const_mul (9 * M))
              hBR_meas fun z _ ↦ ?_
            rw [Real.norm_eq_abs, ← mul_assoc]
            exact convPairing_sub_le (u_r r z) (u z) (Hk z) (fun i j ↦ hM z i j)
        _ = 9 * M * ∫ z in BR, (‖u_r r z‖ + ‖u z‖) * ‖u_r r z - u z‖ := integral_const_mul _ _
        _ ≤ 9 * M * (Real.sqrt (∫ z in BR, (‖u_r r z‖ + ‖u z‖) ^ 2) *
              Real.sqrt (∫ z in BR, ‖u_r r z - u z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ 9 * M * (Real.sqrt (4 * T * E₀) * Real.sqrt (∫ z in BR, ‖u_r r z - u z‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum_sq_le) (Real.sqrt_nonneg _)
        _ = 9 * M * Real.sqrt (4 * T * E₀) * Real.sqrt (∫ z in BR, ‖u_r r z - u z‖ ^ 2) := by ring
    have hsqrt_tend : Tendsto (fun r ↦ 9 * M * Real.sqrt (4 * T * E₀) *
        Real.sqrt (∫ z in BR, ‖u_r r z - u z‖ ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r ↦ Real.sqrt (∫ z in BR, ‖u_r r z - u z‖ ^ 2)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun r ↦ Real.sqrt (∫ z in BR, ‖u_r r z - u z‖ ^ 2)) atTop
            (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp (hstrong R hR)
        rwa [Real.sqrt_zero] at h0
      simpa using h1.const_mul (9 * M * Real.sqrt (4 * T * E₀))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hsqrt_tend
  -- Combine all three limits with the Galerkin identity `hc_mom`.
  have hcomb : Tendsto (fun r ↦ ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
        (-⟪u_r r z, deriv η z.2 • e k z.1⟫ +
          velGradPairing (spatialVelGrad (u_r r) z) (Hk z) -
          convPairing (u_r r z) (Hk z))) atTop
      (𝓝 (∫ z in Set.univ ×ˢ Set.Ioo 0 T,
        (-⟪u z, deriv η z.2 • e k z.1⟫ +
          velGradPairing (G z) (Hk z) - convPairing (u z) (Hk z)))) := by
    have hsplit_u : ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
          (-⟪u z, deriv η z.2 • e k z.1⟫ +
            velGradPairing (G z) (Hk z) - convPairing (u z) (Hk z)) =
        ((∫ z in Set.univ ×ˢ Set.Ioo 0 T, -⟪u z, deriv η z.2 • e k z.1⟫) +
          (∫ z in Set.univ ×ˢ Set.Ioo 0 T, velGradPairing (G z) (Hk z))) -
          (∫ z in Set.univ ×ˢ Set.Ioo 0 T, convPairing (u z) (Hk z)) := by
      have hint12 : IntegrableOn (fun z ↦ -⟪u z, deriv η z.2 • e k z.1⟫ +
          velGradPairing (G z) (Hk z)) (Set.univ ×ˢ Set.Ioo 0 T) volume := hint1.add hint2
      rw [integral_sub hint12 hint3, integral_add hint1 hint2]
    rw [hsplit_u]
    refine ((hlim1.add hlim2).sub hlim3).congr fun r ↦ ?_
    have hint_r1 : IntegrableOn (fun z ↦ -⟪u_r r z, deriv η z.2 • e k z.1⟫)
        (Set.univ ×ˢ Set.Ioo 0 T) volume := by
      have hcont : Continuous (fun z ↦ -⟪u_r r z, deriv η z.2 • e k z.1⟫) :=
        ((hu_r_cont r).inner ((hdt_cd.comp continuous_snd).smul
          ((he_prop k).1.continuous.comp continuous_fst))).neg
      have hcs : HasCompactSupport (fun z ↦ -⟪u_r r z, deriv η z.2 • e k z.1⟫) :=
        HasCompactSupport.of_support_subset_isCompact ((he_prop k).2.1.prod hη_cs) fun z hz ↦
          ⟨by by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot]),
           by by_contra hnot
              exact hz (by
                dsimp only; rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]; simp)⟩
      exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    have hint_r2 : IntegrableOn (fun z ↦ velGradPairing (spatialVelGrad (u_r r) z) (Hk z))
        (Set.univ ×ˢ Set.Ioo 0 T) volume := by
      refine integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ ?_
      have hlp := integrable_velGradNormSq_galerkin_subseq (T := T) he_prop (hc_cont (φ r)) (φ r)
      have hgr_lp : MemLp (fun z ↦ spatialVelGrad (u_r r) z i j) 2 μQ := by
        have h1 := (memLp_piLp_iff.mp hlp) (i, j)
        exact h1
      exact hgr_lp.integrable_mul
        (((hHk_cont i j).memLp_of_hasCompactSupport (p := 2) (hHk_cs i j)).restrict
          (Set.univ ×ˢ Set.Ioo 0 T))
    have hint_r3 : IntegrableOn (fun z ↦ convPairing (u_r r z) (Hk z))
        (Set.univ ×ˢ Set.Ioo 0 T) volume := by
      refine integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ ?_
      have hcont : Continuous (fun z ↦ u_r r z i * u_r r z j * Hk z i j) :=
        (((proj i : Vec3 →L[ℝ] ℝ).continuous.comp (hu_r_cont r)).mul
          ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp (hu_r_cont r))).mul (hHk_cont i j)
      have hcs : HasCompactSupport (fun z ↦ u_r r z i * u_r r z j * Hk z i j) :=
        HasCompactSupport.of_support_subset_isCompact (hHk_cs i j) fun z hz ↦ by
          by_contra hnot
          exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
      exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    have hint_r12 : IntegrableOn (fun z ↦ -⟪u_r r z, deriv η z.2 • e k z.1⟫ +
          velGradPairing (spatialVelGrad (u_r r) z) (Hk z))
          (Set.univ ×ˢ Set.Ioo 0 T) volume := hint_r1.add hint_r2
    rw [integral_sub hint_r12 hint_r3, integral_add hint_r1 hint_r2]
  have hev0 : ∀ᶠ r in atTop, ∫ z in Set.univ ×ˢ Set.Ioo 0 T,
      (-⟪u_r r z, deriv η z.2 • e k z.1⟫ +
        velGradPairing (spatialVelGrad (u_r r) z) (Hk z) -
        convPairing (u_r r z) (Hk z)) = 0 := by
    filter_upwards [eventually_gt_atTop k] with r hr
    exact hc_mom (φ r) k (hr.trans_le (hφ_mono.id_le r)) η hη_cd hη_cs hη_sub
  exact tendsto_nhds_unique hcomb (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))


end IncompressibleNavierStokes
