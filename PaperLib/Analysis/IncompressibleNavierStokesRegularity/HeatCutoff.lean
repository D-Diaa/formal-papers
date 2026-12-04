module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SlabPressure
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.LocalEnergy
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Backward Heat-Kernel Cutoffs and Parabolic Sobolev Bound

Provides the building blocks for the quantitative Caffarelli–Kohn–Nirenberg
backward-heat-kernel $\varepsilon$-regularity iteration:
1. Quantitative parabolic Sobolev control `scaledL3VelC_le_of_scaledEnergy` bounding
   $C(v; (0, 0), r)$ by $(A(v; (0, 0), r) + E(v; (0, 0), r))^{3/2}$.
2. Pointwise, gradient, and backward-heat-equation identities for `TauCeti.heatKernel` on `Vec3`.
3. Admissible backward-heat-kernel test functions `backHeatCutoff` and multiscale spatial-temporal
   shell cutoffs `shellBump` for `IsLocalEnergyCutoffOn Set.univ (-1)`.

## Main declarations
* `IncompressibleNavierStokes.cknSobolevConst`
* `IncompressibleNavierStokes.scaledL3VelC_le_of_scaledEnergy`
* `IncompressibleNavierStokes.cknHeatLowerConst`
* `IncompressibleNavierStokes.heatKernel_vec3_lower`
* `IncompressibleNavierStokes.heatKernel_vec3_le_of_time_ge`
* `IncompressibleNavierStokes.heatKernel_vec3_le_of_norm_ge`
* `IncompressibleNavierStokes.norm_gradient_heatKernel_vec3_le_time`
* `IncompressibleNavierStokes.norm_gradient_heatKernel_vec3_le_norm`
* `IncompressibleNavierStokes.shellBump`
* `IncompressibleNavierStokes.backHeatCutoff`
* `IncompressibleNavierStokes.backHeatCutoff_admissible`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Module Set Filter InnerProductSpace Laplacian
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

/-! ### Parabolic Sobolev bound from $A + E$ -/

/-- Universal constant in `scaledL3VelC_le_of_scaledEnergy`. -/
def cknSobolevConst : ℝ :=
  ballH1L6Const ^ (9 / 10 : ℝ) * volume.real (ball (0 : Vec3) 1) ^ (1 / 10 : ℝ)

/-- Positivity of `cknSobolevConst`. -/
theorem cknSobolevConst_pos : 0 < cknSobolevConst :=
  mul_pos (Real.rpow_pos_of_pos ballH1L6Const_pos _)
    (Real.rpow_pos_of_pos volume_real_unitBall_pos _)

/-- Every suitable weak solution on $B_1 \times (-1, 0)$ satisfies
`HasSliceL2BoundOn u (0, 0) r` for all $0 < r \le 1$. -/
theorem hasSliceL2BoundOn_origin_unitBall_of_suitable {u : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn (unitBall 1) (-1) 0 u π)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    HasSliceL2BoundOn u (0, 0) r := by
  obtain ⟨_, _, _, _, _, _, _, _, E₀, _, hE₀, hslice, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  refine hasSliceL2BoundOn_iff.mpr ⟨E₀, hE₀, ?_⟩
  rw [zero_sub]
  have hI : Ioo (-(r ^ 2)) 0 ⊆ Ioo (-1 : ℝ) 0 :=
    Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl
  have hB : euclidBall (0 : Vec3) r ⊆ unitBall 1 := by
    rw [unitBall_def, euclidBall_def, euclidBall_def]
    exact ball_subset_ball hr1
  refine (ae_restrict_of_ae_restrict_of_subset hI hslice).mono fun t ⟨hlp, hle, _⟩ ↦ ?_
  refine ⟨hlp.mono_measure (Measure.restrict_mono hB le_rfl), ?_⟩
  exact (setIntegral_mono_set hlp.norm.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hB.eventuallySubset).trans hle

/-- Every suitable weak solution on $B_1 \times (-1, 0)$ has $L^3(Q_\rho)$
integrable velocity for every $0 < \rho \le 1$. -/
theorem integrableOn_unitParabolicCyl_norm_pow_three_unitBall_of_suitable {u : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn (unitBall 1) (-1) 0 u π)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl ρ) volume := by
  obtain ⟨_, _, hu_m, _, _, _, _, _, _, H, _, hslice, _, hH_int, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hB : euclidBall (0 : Vec3) ρ ⊆ unitBall 1 := by
    rw [unitBall_def, euclidBall_def, euclidBall_def]
    exact ball_subset_ball hρ1
  have hI : Ioo (-(ρ ^ 2)) 0 ⊆ Ioo (-1 : ℝ) 0 :=
    Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl
  have hQ_sub : parabolicCyl (0, 0) ρ ⊆ unitBall 1 ×ˢ Ioo (-1) 0 := by
    rw [parabolicCyl_def, zero_sub]
    exact prod_mono hB hI
  have hu_mρ : AEStronglyMeasurable u (volume.restrict (parabolicCyl (0, 0) ρ)) :=
    hu_m.mono_measure (Measure.restrict_mono hQ_sub le_rfl)
  have h103 := integrableOn_parabolicCyl_norm_rpow_ten_div_three hρ hu_mρ
    (hasSliceL2BoundOn_origin_unitBall_of_suitable hsw hρ hρ1)
    (hH_int.mono_set hQ_sub)
    (by
      rw [zero_sub]
      exact (ae_restrict_of_ae_restrict_of_subset hI hslice).mono fun _ ht ↦ ht.2.2.mono hB)
  have : IsFiniteMeasure (volume.restrict (parabolicCyl (0, 0) ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_parabolicCyl_lt_top _ _⟩
  have hm103 : MemLp u (ENNReal.ofReal (10 / 3)) (volume.restrict (parabolicCyl (0, 0) ρ)) :=
    (integrable_norm_rpow_iff hu_mρ (by norm_num) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact h103)
  have hm3 := hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (3 : ℝ) ≤ 10 / 3))
  simpa [unitParabolicCyl_def, IntegrableOn, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
    Real.rpow_ofNat] using hm3.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top

/-- Parabolic Sobolev control $C(v; (0, 0), r) \le C_{\mathrm{sob}} (A(v; (0, 0), r) +
E(v; (0, 0), r))^{3/2}$ for any suitable weak solution $(v, q)$ on
$B_1 \times (-1, 0)$ and $0 < r \le 1$. -/
theorem scaledL3VelC_le_of_scaledEnergy {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn (unitBall 1) (-1) 0 v q) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    scaledL3VelC v (0, 0) r ≤
      cknSobolevConst * (scaledEnergyA v (0, 0) r + scaledDirichletE v (0, 0) r) ^ (3 / 2 : ℝ) := by
  obtain ⟨_, _, hu_m, _, _, _, _, _, _, H, _, hslice, _, hH_int, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hB : euclidBall (0 : Vec3) r ⊆ unitBall 1 := by
    rw [unitBall_def, euclidBall_def, euclidBall_def]
    exact ball_subset_ball hr1
  have hQ_sub : parabolicCyl (0, 0) r ⊆ unitBall 1 ×ˢ Ioo (-1) 0 := by
    rw [← unitParabolicCyl_def, unitParabolicCyl_def, parabolicCyl_def, zero_sub]
    exact prod_mono hB (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl)
  have hu_mr : AEStronglyMeasurable v (volume.restrict (parabolicCyl (0, 0) r)) :=
    hu_m.mono_measure (Measure.restrict_mono hQ_sub le_rfl)
  have hbddA : HasSliceL2BoundOn v (0, 0) r :=
    hasSliceL2BoundOn_origin_unitBall_of_suitable hsw hr hr1
  have hG_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) r) volume :=
    hH_int.mono_set hQ_sub
  have hw : ∀ᵐ t ∂volume.restrict (Ioo ((0 : ℝ) - r ^ 2) 0),
      HasWeakVelGradOn (euclidBall 0 r) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) := by
    rw [zero_sub]
    have hI : Ioo (-(r ^ 2)) 0 ⊆ Ioo (-1 : ℝ) 0 :=
      Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl
    exact (ae_restrict_of_ae_restrict_of_subset hI hslice).mono fun _ ht ↦
      ht.2.2.mono hB
  have h103_int := integrableOn_parabolicCyl_norm_rpow_ten_div_three hr hu_mr hbddA hG_int hw
  have h103_le := setIntegral_parabolicCyl_norm_rpow_ten_div_three_le hr hu_mr hbddA hG_int hw
  let μQ := (volume : Measure Spacetime3).restrict (parabolicCyl (0, 0) r)
  have : IsFiniteMeasure μQ := ⟨by
    dsimp only [μQ]
    rw [Measure.restrict_apply_univ]
    exact volume_parabolicCyl_lt_top _ _⟩
  have hpq : Real.HolderConjugate (10 / 9 : ℝ) 10 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hf_asm : AEStronglyMeasurable (fun z ↦ ‖v z‖ ^ 3) μQ :=
    (continuous_norm.pow 3).comp_aestronglyMeasurable hu_mr
  have hf_mem : MemLp (fun z ↦ ‖v z‖ ^ 3) (ENNReal.ofReal (10 / 9)) μQ := by
    refine (integrable_norm_rpow_iff hf_asm (by norm_num) ENNReal.ofReal_ne_top).1 ?_
    have h109 : (ENNReal.ofReal (10 / 9)).toReal = 10 / 9 := ENNReal.toReal_ofReal (by norm_num)
    simp_rw [h109, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),
      ← Real.rpow_natCast ‖v _‖ 3, ← Real.rpow_mul (norm_nonneg _),
      show (3 : ℕ) * (10 / 9 : ℝ) = 10 / 3 by norm_num]
    exact h103_int
  have h1_mem : MemLp (fun _ : Spacetime3 ↦ (1 : ℝ)) (ENNReal.ofReal 10) μQ := memLp_const 1
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)
    (Eventually.of_forall fun _ ↦ zero_le_one) hf_mem h1_mem
  have hvolQ : μQ.real Set.univ = r ^ 5 * volume.real (ball (0 : Vec3) 1) := by
    dsimp only [μQ]
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def, ← unitParabolicCyl_def]
    exact volume_real_unitParabolicCyl hr.le
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, hvolQ,
    show (1 : ℝ) / (10 / 9) = 9 / 10 by norm_num] at hhold
  have hpow_eq : (fun z ↦ (‖v z‖ ^ 3) ^ (10 / 9 : ℝ)) = fun z ↦ ‖v z‖ ^ (10 / 3 : ℝ) := by
    funext z
    rw [← Real.rpow_natCast ‖v z‖ 3, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hpow_eq] at hhold
  let A₀ := scaledEnergyA v (0, 0) r
  let E₀ := scaledDirichletE v (0, 0) r
  have hA_nn : 0 ≤ A₀ := scaledEnergyA_nonneg v (0, 0) hr.le
  have hE_nn : 0 ≤ E₀ := scaledDirichletE_nonneg v (0, 0) hr.le
  have hAE_nn : 0 ≤ A₀ + E₀ := add_nonneg hA_nn hE_nn
  have h103_ae : ∫ z in parabolicCyl (0, 0) r, ‖v z‖ ^ (10 / 3 : ℝ) ≤
      ballH1L6Const * r ^ (5 / 3 : ℝ) * (A₀ + E₀) ^ (5 / 3 : ℝ) := by
    refine h103_le.trans ?_
    have hA_le : A₀ ^ (2 / 3 : ℝ) ≤ (A₀ + E₀) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hA_nn (le_add_of_nonneg_right hE_nn) (by norm_num)
    have hsum_comm : E₀ + A₀ = A₀ + E₀ := add_comm _ _
    have hprod_ae : (A₀ + E₀) ^ (2 / 3 : ℝ) * (A₀ + E₀) = (A₀ + E₀) ^ (5 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (A₀ + E₀)]
      by_cases h0 : A₀ + E₀ = 0
      · simp [h0]
      · rw [← Real.rpow_add (lt_of_le_of_ne hAE_nn (Ne.symm h0))]; norm_num
    rw [hsum_comm]
    calc ballH1L6Const * r ^ (5 / 3 : ℝ) * A₀ ^ (2 / 3 : ℝ) * (A₀ + E₀)
        ≤ ballH1L6Const * r ^ (5 / 3 : ℝ) * (A₀ + E₀) ^ (2 / 3 : ℝ) * (A₀ + E₀) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le ?_) hAE_nn
          exact mul_nonneg ballH1L6Const_pos.le (Real.rpow_nonneg hr.le _)
      _ = ballH1L6Const * r ^ (5 / 3 : ℝ) * ((A₀ + E₀) ^ (2 / 3 : ℝ) * (A₀ + E₀)) := by ring
      _ = ballH1L6Const * r ^ (5 / 3 : ℝ) * (A₀ + E₀) ^ (5 / 3 : ℝ) := by rw [hprod_ae]
  have hrhs1 : (∫ z in parabolicCyl (0, 0) r, ‖v z‖ ^ (10 / 3 : ℝ)) ^ (9 / 10 : ℝ) ≤
      ballH1L6Const ^ (9 / 10 : ℝ) * r ^ (3 / 2 : ℝ) * (A₀ + E₀) ^ (3 / 2 : ℝ) := by
    have hrpow := Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_parabolicCyl _ _)
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) h103_ae (by norm_num : (0 : ℝ) ≤ 9 / 10)
    refine hrpow.trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg ballH1L6Const_pos.le (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg hAE_nn _),
      Real.mul_rpow ballH1L6Const_pos.le (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hAE_nn]
    norm_num
  have hvol_pow : (r ^ 5 * volume.real (ball (0 : Vec3) 1)) ^ (1 / 10 : ℝ) =
      volume.real (ball (0 : Vec3) 1) ^ (1 / 10 : ℝ) * r ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (pow_nonneg hr.le 5) volume_real_unitBall_pos.le,
      ← Real.rpow_natCast r 5, ← Real.rpow_mul hr.le]
    norm_num; ring
  have hvol_nn : 0 ≤ (r ^ 5 * volume.real (ball (0 : Vec3) 1)) ^ (1 / 10 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (pow_nonneg hr.le 5) volume_real_unitBall_pos.le) _
  have hQr_le : (∫ z in parabolicCyl (0, 0) r, ‖v z‖ ^ 3) ≤
      cknSobolevConst * r ^ 2 * (A₀ + E₀) ^ (3 / 2 : ℝ) := by
    refine hhold.trans ((mul_le_mul_of_nonneg_right hrhs1 hvol_nn).trans_eq ?_)
    rw [hvol_pow, cknSobolevConst]
    have hr_sq : r ^ (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r ^ 2 := by
      rw [← Real.rpow_add hr, show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc ballH1L6Const ^ (9 / 10 : ℝ) * r ^ (3 / 2 : ℝ) * (A₀ + E₀) ^ (3 / 2 : ℝ) *
          (volume.real (ball (0 : Vec3) 1) ^ (1 / 10 : ℝ) * r ^ (1 / 2 : ℝ))
        = (ballH1L6Const ^ (9 / 10 : ℝ) * volume.real (ball (0 : Vec3) 1) ^ (1 / 10 : ℝ)) *
            (r ^ (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) * (A₀ + E₀) ^ (3 / 2 : ℝ) := by ring
      _ = _ := by rw [hr_sq]
  dsimp only [A₀, E₀] at hQr_le
  rw [scaledL3VelC_apply]
  refine (mul_le_mul_of_nonneg_left hQr_le (inv_nonneg.mpr (sq_nonneg r))).trans_eq ?_
  field_simp [hr.ne']

/-! ### Heat kernel estimates on $\mathbb{R}^3$ -/

private lemma finrank_vec3 : Module.finrank ℝ Vec3 = 3 :=
  finrank_euclideanSpace_fin

/-- Heat kernel formula specialized to `Vec3`. -/
lemma heatKernel_vec3_apply (s : ℝ) (x : Vec3) :
    TauCeti.heatKernel s x =
      (4 * Real.pi * s) ^ (-3 / 2 : ℝ) * Real.exp (-‖x‖ ^ 2 / (4 * s)) := by
  rw [TauCeti.heatKernel_apply, finrank_vec3]
  norm_num

/-- Universal lower-bound constant for the backward heat kernel on a cylinder. -/
def cknHeatLowerConst : ℝ :=
  (8 * Real.pi) ^ (-3 / 2 : ℝ) * Real.exp (-1 / 4)

/-- Positivity of `cknHeatLowerConst`. -/
theorem cknHeatLowerConst_pos : 0 < cknHeatLowerConst :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Lower bound $K_s(x) \ge c_0 r^{-3}$ whenever $r^2 \le s \le 2 r^2$ and $\|x\| \le r$. -/
theorem heatKernel_vec3_lower {r s : ℝ} (hr : 0 < r) (hs_lo : r ^ 2 ≤ s) (hs_hi : s ≤ 2 * r ^ 2)
    {x : Vec3} (hx : ‖x‖ ≤ r) :
    cknHeatLowerConst * r ^ (-3 : ℝ) ≤ TauCeti.heatKernel s x := by
  have hs : 0 < s := lt_of_lt_of_le (sq_pos_of_pos hr) hs_lo
  rw [heatKernel_vec3_apply]
  have hpref : (8 * Real.pi) ^ (-3 / 2 : ℝ) * r ^ (-3 : ℝ) ≤ (4 * Real.pi * s) ^ (-3 / 2 : ℝ) := by
    have h4pi : 4 * Real.pi * s ≤ 8 * Real.pi * r ^ 2 := by
      nlinarith [Real.pi_pos]
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h4pi (by norm_num : (-3 / 2 : ℝ) ≤ 0)
    refine le_trans ?_ hpow
    rw [Real.mul_rpow (by positivity) (sq_nonneg r), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le]
    norm_num
  have hexp : Real.exp (-1 / 4) ≤ Real.exp (-‖x‖ ^ 2 / (4 * s)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    calc ‖x‖ ^ 2 / (4 * s) ≤ r ^ 2 / (4 * r ^ 2) :=
          div_le_div₀ (sq_nonneg r) (pow_le_pow_left₀ (norm_nonneg _) hx 2)
            (by positivity) (by linarith)
      _ = 1 / 4 := by field_simp [hr.ne']
  rw [cknHeatLowerConst]
  calc (8 * Real.pi) ^ (-3 / 2 : ℝ) * Real.exp (-1 / 4) * r ^ (-3 : ℝ)
      = ((8 * Real.pi) ^ (-3 / 2 : ℝ) * r ^ (-3 : ℝ)) * Real.exp (-1 / 4) := by ring
    _ ≤ (4 * Real.pi * s) ^ (-3 / 2 : ℝ) * Real.exp (-‖x‖ ^ 2 / (4 * s)) :=
        mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)

private lemma rpow_mul_exp_neg_le {p y : ℝ} (hp : 0 < p) (hy : 0 ≤ y) :
    y ^ p * Real.exp (-y) ≤ p ^ p := by
  have hlin : y / p ≤ Real.exp (y / p) := by linarith [Real.add_one_le_exp (y / p)]
  have hpow : (y / p) ^ p ≤ Real.exp (y / p) ^ p :=
    Real.rpow_le_rpow (div_nonneg hy hp.le) hlin hp.le
  rw [Real.div_rpow hy hp.le, ← Real.exp_mul, div_mul_cancel₀ _ hp.ne',
    div_le_iff₀ (Real.rpow_pos_of_pos hp p)] at hpow
  have hres := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-y)).le
  rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hres
  exact hres

/-- Time-dominated upper bound on `TauCeti.heatKernel s x` when `c * r ^ 2 ≤ s`. -/
theorem heatKernel_vec3_le_of_time_ge {c r s : ℝ} (hc : 0 < c) (hr : 0 < r) (hs : c * r ^ 2 ≤ s)
    (x : Vec3) :
    TauCeti.heatKernel s x ≤ (4 * Real.pi * c) ^ (-3 / 2 : ℝ) * r ^ (-3 : ℝ) := by
  have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos hr)) hs
  refine (TauCeti.heatKernel_le hs_pos x).trans ?_
  rw [finrank_vec3]
  have h4pi : 4 * Real.pi * (c * r ^ 2) ≤ 4 * Real.pi * s :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h4pi
    (by norm_num : (-(3 : ℕ) : ℝ) / 2 ≤ 0)
  refine hpow.trans_eq ?_
  rw [← mul_assoc, Real.mul_rpow (by positivity) (sq_nonneg r), ← Real.rpow_natCast r 2,
    ← Real.rpow_mul hr.le]
  norm_num

/-- Space-dominated upper bound on `TauCeti.heatKernel s x` uniform in `s > 0`. -/
theorem heatKernel_vec3_le_of_norm_ge {s : ℝ} (hs : 0 < s) {x : Vec3} (hx : x ≠ 0) :
    TauCeti.heatKernel s x ≤
      (Real.pi ^ (-3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ)) * ‖x‖ ^ (-3 : ℝ) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : ℝ := ‖x‖ ^ 2 / (4 * s)
  have hy : 0 ≤ y := div_nonneg (sq_nonneg _) (by positivity)
  have hK : TauCeti.heatKernel s x =
      Real.pi ^ (-3 / 2 : ℝ) * ‖x‖ ^ (-3 : ℝ) * (y ^ (3 / 2 : ℝ) * Real.exp (-y)) := by
    rw [heatKernel_vec3_apply]
    have hneg : -‖x‖ ^ 2 / (4 * s) = -y := by simp only [y, neg_div]
    rw [hneg]
    have hy_pow : y ^ (3 / 2 : ℝ) = ‖x‖ ^ 3 * (4 * s) ^ (-3 / 2 : ℝ) := by
      dsimp only [y]
      rw [Real.div_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast ‖x‖ 2,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      norm_num
    have h4pi : (4 * Real.pi * s) ^ (-3 / 2 : ℝ) =
        Real.pi ^ (-3 / 2 : ℝ) * (4 * s) ^ (-3 / 2 : ℝ) := by
      rw [show 4 * Real.pi * s = Real.pi * (4 * s) by ring,
        Real.mul_rpow Real.pi_pos.le (by positivity)]
    have hx3 : ‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ 3 = 1 := by
      rw [← Real.rpow_natCast ‖x‖ 3, ← Real.rpow_add hxn]; norm_num
    rw [hy_pow, h4pi]
    calc Real.pi ^ (-3 / 2 : ℝ) * (4 * s) ^ (-3 / 2 : ℝ) * Real.exp (-y)
        = Real.pi ^ (-3 / 2 : ℝ) * (‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ 3) *
            (4 * s) ^ (-3 / 2 : ℝ) * Real.exp (-y) := by rw [hx3, mul_one]
      _ = Real.pi ^ (-3 / 2 : ℝ) * ‖x‖ ^ (-3 : ℝ) *
            (‖x‖ ^ 3 * (4 * s) ^ (-3 / 2 : ℝ) * Real.exp (-y)) := by ring
  rw [hK]
  have hpref_nn : 0 ≤ Real.pi ^ (-3 / 2 : ℝ) * ‖x‖ ^ (-3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.rpow_nonneg hxn.le _)
  exact (mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le (by norm_num) hy) hpref_nn).trans_eq
    (by ring)

/-- Spatial gradient formula for `TauCeti.heatKernel s` on `Vec3`. -/
lemma gradient_heatKernel_vec3 {s : ℝ} (hs : 0 < s) (x : Vec3) :
    ∇ (TauCeti.heatKernel s : Vec3 → ℝ) x = (-(2 * s)⁻¹ * TauCeti.heatKernel s x) • x := by
  let c : ℝ := (4 * Real.pi * s) ^ (-3 / 2 : ℝ)
  have hK : (TauCeti.heatKernel s : Vec3 → ℝ) =
      fun y ↦ c * Real.exp (-‖y‖ ^ 2 / (4 * s)) :=
    funext fun y ↦ heatKernel_vec3_apply s y
  have hnorm_sq : HasFDerivAt (fun y : Vec3 ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_id x).norm_sq
    simpa only [id_eq, ContinuousLinearMap.comp_id] using h1
  have harg : HasFDerivAt (fun y : Vec3 ↦ -‖y‖ ^ 2 / (4 * s))
      (-(2 * s)⁻¹ • innerSL ℝ x) x := by
    have hfun : (fun y : Vec3 ↦ -‖y‖ ^ 2 / (4 * s)) = fun y ↦ (-(4 * s)⁻¹) * ‖y‖ ^ 2 :=
      funext fun y ↦ by ring
    rw [hfun]
    refine (hnorm_sq.const_mul (-(4 * s)⁻¹)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hs.ne']; ring
  have hd : HasFDerivAt (TauCeti.heatKernel s : Vec3 → ℝ)
      ((-(2 * s)⁻¹ * TauCeti.heatKernel s x) • innerSL ℝ x) x := by
    rw [hK]
    refine (harg.exp.const_mul c).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, c]
    ring
  rw [gradient, hd.fderiv]
  apply ext_inner_right ℝ
  intro v
  rw [toDual_symm_apply]
  simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

/-- Time-dominated gradient bound on `TauCeti.heatKernel s` when `c * r ^ 2 ≤ s`. -/
theorem norm_gradient_heatKernel_vec3_le_time {c r s : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hs : c * r ^ 2 ≤ s) (x : Vec3) :
    ‖∇ (TauCeti.heatKernel s : Vec3 → ℝ) x‖ ≤
      (4 * Real.pi) ^ (-3 / 2 : ℝ) * c ^ (-2 : ℝ) * r ^ (-4 : ℝ) := by
  have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos hr)) hs
  rw [gradient_heatKernel_vec3 hs_pos, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr (by positivity)), abs_of_pos (TauCeti.heatKernel_pos hs_pos x)]
  let y : ℝ := ‖x‖ ^ 2 / (4 * s)
  have hy : 0 ≤ y := div_nonneg (sq_nonneg _) (by positivity)
  have hsqrt_le : Real.sqrt y * Real.exp (-y) ≤ 1 := by
    have hsq1 : Real.sqrt y ≤ 1 + y := by
      by_cases hy1 : y ≤ 1
      · exact (Real.sqrt_le_one.mpr hy1).trans (by linarith)
      · push Not at hy1
        have hy_sq : Real.sqrt y ≤ y := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        linarith
    have hexp : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have hmul := mul_le_mul_of_nonneg_right (hsq1.trans hexp) (Real.exp_pos (-y)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hsqrt_y : Real.sqrt y = ‖x‖ / (2 * Real.sqrt s) := by
    dsimp only [y]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      show (4 : ℝ) * s = 2 ^ 2 * s by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hnorm_eq : (2 * s)⁻¹ * TauCeti.heatKernel s x * ‖x‖ =
      (4 * Real.pi) ^ (-3 / 2 : ℝ) * s ^ (-2 : ℝ) * (Real.sqrt y * Real.exp (-y)) := by
    rw [heatKernel_vec3_apply, hsqrt_y]
    have hneg : -‖x‖ ^ 2 / (4 * s) = -y := by simp only [y, neg_div]
    rw [hneg]
    have h4pi : (4 * Real.pi * s) ^ (-3 / 2 : ℝ) =
        (4 * Real.pi) ^ (-3 / 2 : ℝ) * s ^ (-3 / 2 : ℝ) :=
      Real.mul_rpow (by positivity) hs_pos.le
    have hs_rel : s⁻¹ * s ^ (-3 / 2 : ℝ) * Real.sqrt s = s ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one s, Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos,
        ← Real.rpow_add hs_pos]
      norm_num
    rw [h4pi]
    calc (2 * s)⁻¹ * ((4 * Real.pi) ^ (-3 / 2 : ℝ) * s ^ (-3 / 2 : ℝ) * Real.exp (-y)) * ‖x‖
        = (4 * Real.pi) ^ (-3 / 2 : ℝ) * (s⁻¹ * s ^ (-3 / 2 : ℝ) * Real.sqrt s) *
            ((‖x‖ / (2 * Real.sqrt s)) * Real.exp (-y)) := by
          field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
      _ = _ := by rw [hs_rel]
  rw [hnorm_eq]
  have hs_pow : s ^ (-2 : ℝ) ≤ (c * r ^ 2) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc (sq_pos_of_pos hr)) hs (by norm_num)
  have hcr : (c * r ^ 2) ^ (-2 : ℝ) = c ^ (-2 : ℝ) * r ^ (-4 : ℝ) := by
    rw [Real.mul_rpow hc.le (sq_nonneg r), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    norm_num
  calc (4 * Real.pi) ^ (-3 / 2 : ℝ) * s ^ (-2 : ℝ) * (Real.sqrt y * Real.exp (-y))
      ≤ (4 * Real.pi) ^ (-3 / 2 : ℝ) * s ^ (-2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ ≤ (4 * Real.pi) ^ (-3 / 2 : ℝ) * (c ^ (-2 : ℝ) * r ^ (-4 : ℝ)) := by
        rw [mul_one, ← hcr]
        exact mul_le_mul_of_nonneg_left hs_pow (by positivity)
    _ = (4 * Real.pi) ^ (-3 / 2 : ℝ) * c ^ (-2 : ℝ) * r ^ (-4 : ℝ) := by ring

/-- Space-dominated gradient bound on `TauCeti.heatKernel s` uniform in `s > 0`. -/
theorem norm_gradient_heatKernel_vec3_le_norm {s : ℝ} (hs : 0 < s) {x : Vec3} (hx : x ≠ 0) :
    ‖∇ (TauCeti.heatKernel s : Vec3 → ℝ) x‖ ≤
      (2 * Real.pi ^ (-3 / 2 : ℝ) * (5 / 2 : ℝ) ^ (5 / 2 : ℝ)) * ‖x‖ ^ (-4 : ℝ) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [gradient_heatKernel_vec3 hs, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr (by positivity)), abs_of_pos (TauCeti.heatKernel_pos hs x)]
  let y : ℝ := ‖x‖ ^ 2 / (4 * s)
  have hy : 0 ≤ y := div_nonneg (sq_nonneg _) (by positivity)
  have hy52 : y ^ (5 / 2 : ℝ) * Real.exp (-y) ≤ (5 / 2 : ℝ) ^ (5 / 2 : ℝ) :=
    rpow_mul_exp_neg_le (p := 5 / 2) (by norm_num) hy
  have hnorm_eq : (2 * s)⁻¹ * TauCeti.heatKernel s x * ‖x‖ =
      2 * Real.pi ^ (-3 / 2 : ℝ) * ‖x‖ ^ (-4 : ℝ) * (y ^ (5 / 2 : ℝ) * Real.exp (-y)) := by
    rw [heatKernel_vec3_apply]
    have hneg : -‖x‖ ^ 2 / (4 * s) = -y := by simp only [y, neg_div]
    rw [hneg]
    have h4pi : (4 * Real.pi * s) ^ (-3 / 2 : ℝ) =
        Real.pi ^ (-3 / 2 : ℝ) * (4 * s) ^ (-3 / 2 : ℝ) := by
      rw [show 4 * Real.pi * s = Real.pi * (4 * s) by ring,
        Real.mul_rpow Real.pi_pos.le (by positivity)]
    have hy_pow : y ^ (5 / 2 : ℝ) = ‖x‖ ^ 5 * (4 * s) ^ (-5 / 2 : ℝ) := by
      dsimp only [y]
      rw [Real.div_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast ‖x‖ 2,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (5 / 2 : ℝ) = (5 : ℕ) by norm_num,
        Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      norm_num
    have h4s_exp : (2 * s)⁻¹ * (4 * s) ^ (-3 / 2 : ℝ) = 2 * (4 * s) ^ (-5 / 2 : ℝ) := by
      rw [show (2 * s)⁻¹ = 2 * (4 * s)⁻¹ by field_simp [hs.ne']; norm_num, mul_assoc,
        ← Real.rpow_neg_one (4 * s), ← Real.rpow_add (by positivity)]
      norm_num
    have hx4 : ‖x‖ ^ (-4 : ℝ) * ‖x‖ ^ 5 = ‖x‖ := by
      rw [← Real.rpow_natCast ‖x‖ 5, ← Real.rpow_add hxn]
      norm_num
    rw [h4pi, hy_pow]
    calc (2 * s)⁻¹ * (Real.pi ^ (-3 / 2 : ℝ) * (4 * s) ^ (-3 / 2 : ℝ) * Real.exp (-y)) * ‖x‖
        = Real.pi ^ (-3 / 2 : ℝ) * ((2 * s)⁻¹ * (4 * s) ^ (-3 / 2 : ℝ)) *
            Real.exp (-y) * ‖x‖ := by ring
      _ = 2 * Real.pi ^ (-3 / 2 : ℝ) * (4 * s) ^ (-5 / 2 : ℝ) * Real.exp (-y) * ‖x‖ := by
          rw [h4s_exp]; ring
      _ = 2 * Real.pi ^ (-3 / 2 : ℝ) * (‖x‖ ^ (-4 : ℝ) * ‖x‖ ^ 5) *
            (4 * s) ^ (-5 / 2 : ℝ) * Real.exp (-y) := by rw [hx4]; ring
      _ = _ := by ring
  rw [hnorm_eq]
  have hc_nn : 0 ≤ 2 * Real.pi ^ (-3 / 2 : ℝ) * ‖x‖ ^ (-4 : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg Real.pi_pos.le _))
      (Real.rpow_nonneg (norm_nonneg x) _)
  exact (mul_le_mul_of_nonneg_left hy52 hc_nn).trans_eq (by ring)

/-! ### Multiscale shell cutoffs and backward-heat-kernel test function -/

/-- Spatial bump supported in `B(0, 3/4)` and equal to `1` on `closedBall 0 (1/4)`. -/
def shellSpatialBump : ContDiffBump (0 : Vec3) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

/-- Temporal bump supported in `(-3/4, 3/4)` and equal to `1` on `[-1/16, 1/16]`. -/
def shellTimeBump : ContDiffBump (0 : ℝ) := ⟨1 / 16, 3 / 4, by norm_num, by norm_num⟩

/-- Parabolic shell cutoff at scale `r > 0`, equal to `1` on `B(0, r/4) × [-r^2/16, r^2/16]`
and supported in `closedBall 0 (3r/4) × closedBall 0 (3r^2/4)`. -/
def shellBump (r : ℝ) (z : Spacetime3) : ℝ :=
  shellSpatialBump (r⁻¹ • z.1) * shellTimeBump ((r ^ 2)⁻¹ * z.2)

@[simp] lemma shellBump_def (r : ℝ) (z : Spacetime3) :
    shellBump r z = shellSpatialBump (r⁻¹ • z.1) * shellTimeBump ((r ^ 2)⁻¹ * z.2) := rfl

lemma contDiff_shellBump (r : ℝ) : ContDiff ℝ ∞ (shellBump r) :=
  (shellSpatialBump.contDiff.comp (contDiff_fst.const_smul r⁻¹)).mul
    (shellTimeBump.contDiff.comp (contDiff_const.mul contDiff_snd))

lemma shellBump_nonneg (r : ℝ) (z : Spacetime3) : 0 ≤ shellBump r z :=
  mul_nonneg shellSpatialBump.nonneg shellTimeBump.nonneg

lemma shellBump_le_one (r : ℝ) (z : Spacetime3) : shellBump r z ≤ 1 := by
  calc shellBump r z
      ≤ 1 * 1 := mul_le_mul shellSpatialBump.le_one shellTimeBump.le_one
          shellTimeBump.nonneg zero_le_one
    _ = 1 := one_mul 1

lemma shellBump_tsupport_subset {r : ℝ} (hr : 0 < r) :
    tsupport (shellBump r) ⊆
      closedBall (0 : Vec3) (3 / 4 * r) ×ˢ closedBall (0 : ℝ) (3 / 4 * r ^ 2) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  refine closure_minimal (fun w hw ↦ ?_) (isClosed_closedBall.prod isClosed_closedBall)
  have hx_ne : shellSpatialBump (r⁻¹ • w.1) ≠ 0 := fun h0 ↦ hw (by simp [shellBump, h0])
  have ht_ne : shellTimeBump ((r ^ 2)⁻¹ * w.2) ≠ 0 := fun h0 ↦ hw (by simp [shellBump, h0])
  have hx_lt : ‖r⁻¹ • w.1‖ < (3 / 4 : ℝ) := by
    have hm : r⁻¹ • w.1 ∈ ball (0 : Vec3) shellSpatialBump.rOut :=
      shellSpatialBump.support_eq ▸ Function.mem_support.mpr hx_ne
    simpa only [shellSpatialBump, mem_ball_zero_iff] using hm
  have ht_lt : |(r ^ 2)⁻¹ * w.2| < (3 / 4 : ℝ) := by
    have hm : (r ^ 2)⁻¹ * w.2 ∈ ball (0 : ℝ) shellTimeBump.rOut :=
      shellTimeBump.support_eq ▸ Function.mem_support.mpr ht_ne
    simpa only [shellTimeBump, mem_ball_zero_iff, Real.norm_eq_abs] using hm
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr] at hx_lt
  rw [abs_mul, abs_of_pos (inv_pos.mpr hr2), inv_mul_lt_iff₀ hr2] at ht_lt
  exact ⟨mem_closedBall_zero_iff.mpr (by linarith),
    mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; linarith)⟩

lemma shellBump_hasCompactSupport {r : ℝ} (hr : 0 < r) : HasCompactSupport (shellBump r) :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Vec3) (3 / 4 * r)).prod
      (isCompact_closedBall (0 : ℝ) (3 / 4 * r ^ 2)))
    ((subset_tsupport _).trans (shellBump_tsupport_subset hr))

lemma shellBump_eq_one_of_mem {r : ℝ} (hr : 0 < r) {z : Spacetime3}
    (hx : ‖z.1‖ ≤ r / 4) (ht : |z.2| ≤ r ^ 2 / 16) :
    shellBump r z = 1 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hx1 : shellSpatialBump (r⁻¹ • z.1) = 1 := by
    refine shellSpatialBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
    change ‖z.1‖ ≤ r * (1 / 4)
    linarith
  have ht1 : shellTimeBump ((r ^ 2)⁻¹ * z.2) = 1 := by
    refine shellTimeBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr2), inv_mul_le_iff₀ hr2]
    change |z.2| ≤ r ^ 2 * (1 / 16)
    linarith
  simp [shellBump, hx1, ht1]

lemma shellBump_le_shellBump_of_mul {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 4)
    (z : Spacetime3) :
    shellBump (θ * r) z ≤ shellBump r z := by
  by_cases hz : z ∈ tsupport (shellBump (θ * r))
  · have hsub := shellBump_tsupport_subset (mul_pos hθ0 hr) hz
    have hx := mem_closedBall_zero_iff.mp hsub.1
    have ht := mem_closedBall_zero_iff.mp hsub.2
    rw [Real.norm_eq_abs] at ht
    have hx_le : ‖z.1‖ ≤ r / 4 := by nlinarith
    have hθ2 : θ ^ 2 ≤ 1 / 16 := by nlinarith
    have ht_le : |z.2| ≤ r ^ 2 / 16 := by
      calc |z.2| ≤ 3 / 4 * (θ * r) ^ 2 := ht
        _ = 3 / 4 * θ ^ 2 * r ^ 2 := by ring
        _ ≤ 3 / 4 * (1 / 16) * r ^ 2 := by gcongr
        _ ≤ r ^ 2 / 16 := by linarith [sq_nonneg r]
    rw [shellBump_eq_one_of_mem hr hx_le ht_le]
    exact shellBump_le_one (θ * r) z
  · rw [image_eq_zero_of_notMem_tsupport hz]
    exact shellBump_nonneg r z

lemma exists_shellSpatialBump_bounds :
    ∃ K : ℝ, 0 < K ∧ (∀ x : Vec3, ‖∇ (shellSpatialBump : Vec3 → ℝ) x‖ ≤ K) ∧
      ∀ x : Vec3, |Δ (shellSpatialBump : Vec3 → ℝ) x| ≤ K := by
  have hb : ContDiff ℝ ∞ (shellSpatialBump : Vec3 → ℝ) := shellSpatialBump.contDiff
  obtain ⟨C₁, hC₁⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (shellSpatialBump.hasCompactSupport.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, hC₂⟩ :=
    ((hb.of_le (by simp)).continuous_laplacian).bounded_above_of_compact_support
      (shellSpatialBump.hasCompactSupport.mono'
        ((subset_tsupport _).trans (TauCeti.tsupport_laplacian_subset _)))
  refine ⟨max (max C₁ C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have hng : ‖∇ (shellSpatialBump : Vec3 → ℝ) x‖ =
        ‖fderiv ℝ (shellSpatialBump : Vec3 → ℝ) x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [hng]
    exact (hC₁ x).trans ((le_max_left C₁ C₂).trans (le_max_left _ 1))
  · simpa only [Real.norm_eq_abs] using
      (hC₂ x).trans ((le_max_right C₁ C₂).trans (le_max_left _ 1))

lemma exists_shellTimeBump_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, |deriv (shellTimeBump : ℝ → ℝ) s| ≤ K := by
  have hb : ContDiff ℝ ∞ (shellTimeBump : ℝ → ℝ) := shellTimeBump.contDiff
  obtain ⟨C, hC⟩ := (hb.continuous_deriv (by simp)).bounded_above_of_compact_support
    (shellTimeBump.hasCompactSupport.deriv)
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s ↦ by
    simpa only [Real.norm_eq_abs] using (hC s).trans (le_max_left _ 1)⟩

lemma shellBump_gradient_le {r : ℝ} (hr : 0 < r) (z : Spacetime3) :
    ‖∇ (fun x ↦ shellBump r (x, z.2)) z.1‖ ≤ exists_shellSpatialBump_bounds.choose * r⁻¹ := by
  have hK := exists_shellSpatialBump_bounds.choose_spec
  have hfn : (fun x ↦ shellBump r (x, z.2)) =
      fun x ↦ shellTimeBump ((r ^ 2)⁻¹ * z.2) * shellSpatialBump (r⁻¹ • x) :=
    funext fun _ ↦ mul_comm _ _
  have hd : HasFDerivAt (fun x ↦ shellBump r (x, z.2))
      (shellTimeBump ((r ^ 2)⁻¹ * z.2) •
        ((fderiv ℝ (shellSpatialBump : Vec3 → ℝ) (r⁻¹ • z.1)).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ Vec3))) z.1 := by
    rw [hfn]
    have h1 : HasFDerivAt (fun x ↦ shellSpatialBump (r⁻¹ • x))
        ((fderiv ℝ (shellSpatialBump : Vec3 → ℝ) (r⁻¹ • z.1)).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ Vec3)) z.1 :=
      (shellSpatialBump.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        (r⁻¹ • z.1)).hasFDerivAt.comp z.1 (r⁻¹ • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt
    exact h1.const_mul (shellTimeBump ((r ^ 2)⁻¹ * z.2))
  have hgr : ∇ (fun x ↦ shellBump r (x, z.2)) z.1 =
      (shellTimeBump ((r ^ 2)⁻¹ * z.2) * r⁻¹) •
        ∇ (shellSpatialBump : Vec3 → ℝ) (r⁻¹ • z.1) := by
    apply ext_inner_right ℝ; intro v
    rw [gradient, gradient, inner_smul_left, RCLike.conj_to_real, toDual_symm_apply,
      toDual_symm_apply, hd.fderiv]
    simp [mul_assoc, mul_left_comm, mul_comm]
  rw [hgr, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg shellTimeBump.nonneg,
    abs_of_pos (inv_pos.mpr hr)]
  calc shellTimeBump ((r ^ 2)⁻¹ * z.2) * r⁻¹ * ‖∇ (shellSpatialBump : Vec3 → ℝ) (r⁻¹ • z.1)‖
      ≤ 1 * r⁻¹ * exists_shellSpatialBump_bounds.choose :=
        mul_le_mul (mul_le_mul_of_nonneg_right shellTimeBump.le_one (inv_nonneg.mpr hr.le))
          (hK.2.1 _) (norm_nonneg _) (by positivity)
    _ = exists_shellSpatialBump_bounds.choose * r⁻¹ := by ring

lemma shellBump_laplacian_le {r : ℝ} (hr : 0 < r) (z : Spacetime3) :
    |Δ (fun x ↦ shellBump r (x, z.2)) z.1| ≤
      exists_shellSpatialBump_bounds.choose * (r ^ 2)⁻¹ := by
  have hK := exists_shellSpatialBump_bounds.choose_spec
  have hfn : (fun x ↦ shellBump r (x, z.2)) =
      shellTimeBump ((r ^ 2)⁻¹ * z.2) • fun x ↦ shellSpatialBump (r⁻¹ • x) :=
    funext fun _ ↦ by simp [shellBump, mul_comm, smul_eq_mul]
  have hcd : ContDiffAt ℝ 2 (fun x : Vec3 ↦ (shellSpatialBump : Vec3 → ℝ) (r⁻¹ • x)) z.1 :=
    ((shellSpatialBump.contDiff (n := 2)).comp (contDiff_id.const_smul r⁻¹)).contDiffAt
  have hlap : Δ (fun x ↦ shellBump r (x, z.2)) z.1 =
      shellTimeBump ((r ^ 2)⁻¹ * z.2) *
        ((r⁻¹) ^ 2 * Δ (shellSpatialBump : Vec3 → ℝ) (r⁻¹ • z.1)) := by
    rw [hfn, laplacian_smul _ hcd, TauCeti.laplacian_comp_smul_right]
    simp [smul_eq_mul]
  rw [hlap, abs_mul, abs_mul, abs_of_nonneg shellTimeBump.nonneg,
    abs_of_nonneg (sq_nonneg r⁻¹), inv_pow]
  calc shellTimeBump ((r ^ 2)⁻¹ * z.2) *
        ((r ^ 2)⁻¹ * |Δ (shellSpatialBump : Vec3 → ℝ) (r⁻¹ • z.1)|)
      ≤ 1 * ((r ^ 2)⁻¹ * exists_shellSpatialBump_bounds.choose) :=
        mul_le_mul shellTimeBump.le_one
          (mul_le_mul_of_nonneg_left (hK.2.2 _) (inv_nonneg.mpr (sq_pos_of_pos hr).le))
          (by positivity) zero_le_one
    _ = exists_shellSpatialBump_bounds.choose * (r ^ 2)⁻¹ := by ring

lemma shellBump_timeDeriv_le {r : ℝ} (hr : 0 < r) (z : Spacetime3) :
    |deriv (fun s ↦ shellBump r (z.1, s)) z.2| ≤
      exists_shellTimeBump_bound.choose * (r ^ 2)⁻¹ := by
  have hK := exists_shellTimeBump_bound.choose_spec
  have hdt : deriv (fun s ↦ shellBump r (z.1, s)) z.2 =
      shellSpatialBump (r⁻¹ • z.1) *
        ((r ^ 2)⁻¹ * deriv shellTimeBump ((r ^ 2)⁻¹ * z.2)) := by
    have hd1 : DifferentiableAt ℝ (shellTimeBump : ℝ → ℝ) ((r ^ 2)⁻¹ * z.2) :=
      shellTimeBump.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _
    have hd2 : DifferentiableAt ℝ (fun s : ℝ ↦ (r ^ 2)⁻¹ * s) z.2 :=
      differentiableAt_id.const_mul _
    change deriv (fun s ↦ shellSpatialBump (r⁻¹ • z.1) *
      ((shellTimeBump : ℝ → ℝ) ∘ fun s ↦ (r ^ 2)⁻¹ * s) s) z.2 = _
    rw [deriv_const_mul _ (hd1.comp z.2 hd2), deriv_comp z.2 hd1 hd2,
      deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
      mul_comm (deriv (shellTimeBump : ℝ → ℝ) _)]
  rw [hdt, abs_mul, abs_mul, abs_of_nonneg shellSpatialBump.nonneg,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr))]
  calc shellSpatialBump (r⁻¹ • z.1) * ((r ^ 2)⁻¹ * |deriv shellTimeBump ((r ^ 2)⁻¹ * z.2)|)
      ≤ 1 * ((r ^ 2)⁻¹ * exists_shellTimeBump_bound.choose) :=
        mul_le_mul shellSpatialBump.le_one
          (mul_le_mul_of_nonneg_left (hK.2 _) (inv_nonneg.mpr (sq_pos_of_pos hr).le))
          (by positivity) zero_le_one
    _ = exists_shellTimeBump_bound.choose * (r ^ 2)⁻¹ := by ring

/-- Smooth forward cutoff in time: `1` for `t ≤ t₀` and `0` for `t ≥ t₀ + r ^ 2 / 2`. -/
def etaCutoff (t₀ r t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - t₀) / (r ^ 2 / 2))

@[simp] lemma etaCutoff_def (t₀ r t : ℝ) :
    etaCutoff t₀ r t = 1 - Real.smoothTransition ((t - t₀) / (r ^ 2 / 2)) := rfl

lemma contDiff_etaCutoff (t₀ r : ℝ) : ContDiff ℝ ∞ (etaCutoff t₀ r) :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma etaCutoff_nonneg (t₀ r t : ℝ) : 0 ≤ etaCutoff t₀ r t := by
  dsimp only [etaCutoff]
  linarith [Real.smoothTransition.le_one ((t - t₀) / (r ^ 2 / 2))]

lemma etaCutoff_eq_one_of_le {t₀ r t : ℝ} (hr : 0 < r) (ht : t ≤ t₀) : etaCutoff t₀ r t = 1 := by
  have h0 : Real.smoothTransition ((t - t₀) / (r ^ 2 / 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  simp [etaCutoff, h0]

lemma etaCutoff_eq_zero_of_le {t₀ r t : ℝ} (hr : 0 < r) (ht : t₀ + r ^ 2 / 2 ≤ t) :
    etaCutoff t₀ r t = 0 := by
  have h1 : Real.smoothTransition ((t - t₀) / (r ^ 2 / 2)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  simp [etaCutoff, h1]

/-- Truncated backward heat kernel centered at `(0, t₀ + r ^ 2)`. -/
def backHeatKernel (t₀ r : ℝ) (z : Spacetime3) : ℝ :=
  if z.2 < t₀ + r ^ 2 then TauCeti.heatKernel (t₀ + r ^ 2 - z.2) z.1 else 0

@[simp] lemma backHeatKernel_def (t₀ r : ℝ) (z : Spacetime3) :
    backHeatKernel t₀ r z =
      if z.2 < t₀ + r ^ 2 then TauCeti.heatKernel (t₀ + r ^ 2 - z.2) z.1 else 0 := rfl

lemma backHeatKernel_nonneg (t₀ r : ℝ) (z : Spacetime3) : 0 ≤ backHeatKernel t₀ r z := by
  dsimp only [backHeatKernel]
  split_ifs with h
  · exact (TauCeti.heatKernel_pos (sub_pos.mpr h) z.1).le
  · exact le_rfl

/-- Admissible backward-heat-kernel cutoff `shellBump (1/2) * etaCutoff * backHeatKernel`. -/
def backHeatCutoff (t₀ r : ℝ) (z : Spacetime3) : ℝ :=
  shellBump (1 / 2) z * etaCutoff t₀ r z.2 * backHeatKernel t₀ r z

@[simp] lemma backHeatCutoff_def (t₀ r : ℝ) (z : Spacetime3) :
    backHeatCutoff t₀ r z = shellBump (1 / 2) z * etaCutoff t₀ r z.2 * backHeatKernel t₀ r z := rfl

private lemma contDiff_heatKernel_open {s₀ : ℝ} :
    ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ TauCeti.heatKernel (s₀ - z.2) z.1)
      {z : Spacetime3 | z.2 < s₀} := by
  have hfn : (fun z : Spacetime3 ↦ TauCeti.heatKernel (s₀ - z.2) z.1) =
      fun z ↦ (4 * Real.pi * (s₀ - z.2)) ^ (-3 / 2 : ℝ) *
        Real.exp (-‖z.1‖ ^ 2 / (4 * (s₀ - z.2))) :=
    funext fun z ↦ heatKernel_vec3_apply (s₀ - z.2) z.1
  rw [hfn]
  have hpos : ∀ z ∈ {z : Spacetime3 | z.2 < s₀}, 4 * Real.pi * (s₀ - z.2) ≠ 0 := fun z hz ↦
    (mul_pos (by positivity) (sub_pos.mpr hz)).ne'
  have hpos4 : ∀ z ∈ {z : Spacetime3 | z.2 < s₀}, 4 * (s₀ - z.2) ≠ 0 := fun z hz ↦
    (mul_pos (by positivity) (sub_pos.mpr hz)).ne'
  have hs_cd : ContDiff ℝ ∞ (fun z : Spacetime3 ↦ 4 * Real.pi * (s₀ - z.2)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_snd)
  have hpow : ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ (4 * Real.pi * (s₀ - z.2)) ^ (-3 / 2 : ℝ))
      {z : Spacetime3 | z.2 < s₀} :=
    hs_cd.contDiffOn.rpow contDiffOn_const fun z hz ↦ hpos z hz
  have hexp_arg : ContDiffOn ℝ ∞ (fun z : Spacetime3 ↦ -‖z.1‖ ^ 2 / (4 * (s₀ - z.2)))
      {z : Spacetime3 | z.2 < s₀} :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).neg.contDiffOn.div
      ((contDiff_const.mul (contDiff_const.sub contDiff_snd)).contDiffOn) hpos4
  exact hpow.mul hexp_arg.exp

theorem backHeatCutoff_admissible {t₀ r : ℝ} (hr : 0 < r) :
    IsLocalEnergyCutoffOn (unitBall 1) (-1) (backHeatCutoff t₀ r) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcd_prod : ContDiff ℝ ∞
      (fun z : Spacetime3 ↦ etaCutoff t₀ r z.2 * backHeatKernel t₀ r z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.2 < t₀ + 3 * r ^ 2 / 4
    · have hU_open : IsOpen {w : Spacetime3 | w.2 < t₀ + r ^ 2} :=
        isOpen_lt continuous_snd continuous_const
      have hzU : z ∈ {w : Spacetime3 | w.2 < t₀ + r ^ 2} := by
        change z.2 < t₀ + r ^ 2; linarith
      have hcdK := (contDiff_heatKernel_open (s₀ := t₀ + r ^ 2)).contDiffAt (hU_open.mem_nhds hzU)
      have hcdE : ContDiffAt ℝ ∞ (fun w : Spacetime3 ↦ etaCutoff t₀ r w.2) z :=
        ((contDiff_etaCutoff t₀ r).comp contDiff_snd).contDiffAt
      refine (hcdE.mul hcdK).congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      simp only [backHeatKernel, hw, ↓reduceIte]
    · push Not at hz
      have hU_open : IsOpen {w : Spacetime3 | t₀ + r ^ 2 / 2 < w.2} :=
        isOpen_lt continuous_const continuous_snd
      have hzU : z ∈ {w : Spacetime3 | t₀ + r ^ 2 / 2 < w.2} := by
        change t₀ + r ^ 2 / 2 < z.2; linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      rw [etaCutoff_eq_zero_of_le hr hw.le, zero_mul]
  have hsub_supp : tsupport (backHeatCutoff t₀ r) ⊆ tsupport (shellBump (1 / 2)) := by
    refine closure_minimal (fun z hz ↦ subset_tsupport _ ?_) (isClosed_tsupport _)
    intro h0
    exact hz (by simp only [backHeatCutoff, h0, zero_mul])
  have hsub_half := shellBump_tsupport_subset (by norm_num : (0 : ℝ) < 1 / 2)
  have hmul_eq : backHeatCutoff t₀ r =
      fun z ↦ shellBump (1 / 2) z * (etaCutoff t₀ r z.2 * backHeatKernel t₀ r z) :=
    funext fun z ↦ mul_assoc _ _ _
  refine isLocalEnergyCutoffOn_iff.mpr ⟨?_, ?_, ?_, fun z ↦ ?_⟩
  · rw [hmul_eq]
    exact (contDiff_shellBump (1 / 2)).mul hcd_prod
  · exact HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Vec3) (3 / 4 * (1 / 2))).prod
        (isCompact_closedBall (0 : ℝ) (3 / 4 * (1 / 2) ^ 2)))
      ((subset_tsupport _).trans (hsub_supp.trans hsub_half))
  · intro z hz
    have hx := (hsub_half (hsub_supp hz)).1
    have ht := (hsub_half (hsub_supp hz)).2
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at ht
    refine ⟨mem_unitBall_iff.mpr (by linarith), mem_Ioi.mpr (by linarith [ht.1])⟩
  · exact mul_nonneg (mul_nonneg (shellBump_nonneg _ _) (etaCutoff_nonneg _ _ _))
      (backHeatKernel_nonneg _ _ _)

/-- Backward heat equation: `∂_t (K_{s₀ - t}(x)) + Δ_x (K_{s₀ - t})(x) = 0` for `t < s₀`. -/
lemma backHeatKernel_heat_eq {s₀ t : ℝ} (ht : t < s₀) (x : Vec3) :
    deriv (fun s ↦ TauCeti.heatKernel (s₀ - s) x) t +
      Δ (fun y : Vec3 ↦ TauCeti.heatKernel (s₀ - t) y) x = 0 := by
  have hs : 0 < s₀ - t := sub_pos.mpr ht
  have hKt := TauCeti.hasDerivAt_heatKernel hs x
  have hlin : HasDerivAt (fun s : ℝ ↦ s₀ - s) (-1) t :=
    (hasDerivAt_id t).const_sub s₀
  have hcomp : HasDerivAt (fun s : ℝ ↦ TauCeti.heatKernel (s₀ - s) x)
      (-Δ (TauCeti.heatKernel (s₀ - t) : Vec3 → ℝ) x) t := by
    have h1 := HasDerivAt.comp t hKt hlin
    simpa only [Function.comp_def, mul_neg, mul_one] using h1
  rw [hcomp.deriv]
  ring

end IncompressibleNavierStokes
end
