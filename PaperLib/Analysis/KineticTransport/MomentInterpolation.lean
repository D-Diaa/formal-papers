/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Lions--Perthame Kinetic Moment Interpolation and Moment-Density Exponents

Velocity-moment interpolation inequalities on $\mathbb{R}^3$ (Lions--Perthame), Hölder bounds
coupling velocity moments with spatial density and electric fields, critical density-moment
bootstrap exponents, and non-vacuity and scaling-sharpness witnesses.

## Main declarations

- **Pointwise Lions--Perthame velocity-splitting interpolation**:
  `KineticTransport.kineticInterpConst`, `KineticTransport.homogeneousInterpConst`,
  `KineticTransport.integral_japaneseBracket_rpow_mul_le`,
  `KineticTransport.integral_norm_rpow_mul_le`.
- **Spatial $L^{(k+3)/(r+3)}$ kinetic interpolation**:
  `KineticTransport.integrableOn_moment_rpow_of_kinetic_interpolation`,
  `KineticTransport.spatial_kinetic_interpolation`,
  `KineticTransport.eLpNorm_spatial_kinetic_interpolation`,
  `KineticTransport.spatial_density_interpolation`,
  `KineticTransport.spatial_density_interpolation_two`.
- **Bootstrap exponent algebra**:
  `KineticTransport.criticalDensityExp` ($s(k) = 3(k+3)/(k+6)$),
  `KineticTransport.momentDensityExp` ($p(k) = (4k+10)/9$),
  `KineticTransport.tensorDensityExp` ($2 + 4r/9$),
  `KineticTransport.criticalDensityExp_hls_image`,
  `KineticTransport.holderConjugate_add_three_div_add_two`.
- **Hölder moment-field and space-time interpolation**:
  `KineticTransport.integral_moment_intermediate_le`,
  `KineticTransport.integral_moment_sub_two_le`,
  `KineticTransport.integral_electric_mul_moment_pred_le`,
  `KineticTransport.integral_electric_mul_moment_pred_le_of_hls`,
  `KineticTransport.integral_electric_mul_moment_source_le`,
  `KineticTransport.integral_electric_mul_moment_source_le_L2_Lm`,
  `KineticTransport.eLpNorm_field_le_L2_L6`,
  `KineticTransport.setIntegral_eLpNorm_spaceTime_interp_le`.
- **Non-vacuity and scaling-sharpness witnesses**:
  `KineticTransport.unitBall_kinetic_interpolation_witness`,
  `KineticTransport.ball_homogeneous_moment_scaling`,
  `KineticTransport.not_kinetic_interpolation_of_lt`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace KineticTransport

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "jb" => TauCeti.PDE.japaneseBracket

/-! ### 1. Pointwise Lions--Perthame velocity-splitting interpolation -/

section PointwiseInterpolation

/-- Explicit constant $C_r = 2^{r/2} \cdot \frac{4\pi}{3} + 1$ in the Lions--Perthame
velocity-moment interpolation inequality for $\langle v \rangle^r$ on $\mathbb{R}^3$. -/
def kineticInterpConst (r : ℝ) : ℝ := (2 : ℝ) ^ (r / 2) * (4 / 3 * Real.pi) + 1

/-- Definitional formula for `kineticInterpConst`. -/
@[simp, grind =]
lemma kineticInterpConst_def (r : ℝ) :
    kineticInterpConst r = (2 : ℝ) ^ (r / 2) * (4 / 3 * Real.pi) + 1 := rfl

/-- The kinetic interpolation constant $C_r$ is strictly greater than $1$. -/
lemma one_lt_kineticInterpConst (r : ℝ) : 1 < kineticInterpConst r := by
  rw [kineticInterpConst_def]
  linarith [mul_pos (Real.rpow_pos_of_pos zero_lt_two (r / 2))
    (show (0 : ℝ) < 4 / 3 * Real.pi by positivity)]

/-- The kinetic interpolation constant $C_r$ is strictly positive. -/
lemma kineticInterpConst_pos (r : ℝ) : 0 < kineticInterpConst r :=
  zero_lt_one.trans (one_lt_kineticInterpConst r)

/-- Explicit constant $\frac{4\pi}{r + 3} + 1$ in the homogeneous $\|v\|^r$ Lions--Perthame
velocity-moment interpolation inequality on $\mathbb{R}^3$. -/
def homogeneousInterpConst (r : ℝ) : ℝ := 4 * Real.pi / (r + 3) + 1

/-- Definitional formula for `homogeneousInterpConst`. -/
@[simp, grind =]
lemma homogeneousInterpConst_def (r : ℝ) :
    homogeneousInterpConst r = 4 * Real.pi / (r + 3) + 1 := rfl

/-- The homogeneous interpolation constant is strictly positive for $r > -3$. -/
lemma homogeneousInterpConst_pos {r : ℝ} (hr : -3 < r) : 0 < homogeneousInterpConst r := by
  have : 0 < r + 3 := by linarith
  rw [homogeneousInterpConst_def]; linarith [show (0 : ℝ) < 4 * Real.pi / (r + 3) by positivity]

private lemma volume_ball_fin_three_ne_top (x : ℝ³) (R : ℝ) :
    (volume : Measure ℝ³) (ball x R) ≠ ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_three x R]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

private lemma volume_real_ball_fin_three (R : ℝ) (hR : 0 ≤ R) :
    (volume : Measure ℝ³).real (ball 0 R) = 4 / 3 * Real.pi * R ^ (3 : ℕ) := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three 0 R, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal (by positivity)]; ring

private lemma volume_real_ball_fin_three_one :
    (volume : Measure ℝ³).real (ball 0 1) = 4 / 3 * Real.pi := by
  simpa using volume_real_ball_fin_three 1 zero_le_one

private lemma integrable_jb_rpow_of_le {r k : ℝ} (hrk : r ≤ k) {g : ℝ³ → ℝ}
    (hg_int : Integrable (fun v ↦ jb v ^ k * g v) volume) :
    Integrable (fun v ↦ jb v ^ r * g v) volume :=
  (show TauCeti.PDE.MemWeightedL1 k g from hg_int).mono hrk

private lemma jb_moment_nonneg {k : ℝ} {g : ℝ³ → ℝ} (hg : ∀ v, 0 ≤ g v) :
    0 ≤ ∫ v : ℝ³, jb v ^ k * g v :=
  integral_nonneg fun v ↦
    mul_nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg v) k) (hg v)

private lemma rpow_split_identities {r k F M : ℝ} (hr : 0 ≤ r) (hrk : r < k)
    (hF : 0 < F) (hM : 0 < M) :
    let R := (M / F) ^ (1 / (k + 3))
    0 < R ∧ R ^ (k + 3) = M / F ∧
    F * R ^ (r + 3) = F ^ ((k - r) / (k + 3)) * M ^ ((r + 3) / (k + 3)) ∧
    R ^ (r - k) * M = F ^ ((k - r) / (k + 3)) * M ^ ((r + 3) / (k + 3)) := by
  have hk3 : 0 < k + 3 := by linarith
  set R := (M / F) ^ (1 / (k + 3))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hM hF) _
  have hR_k3 : R ^ (k + 3) = M / F := by
    rw [← Real.rpow_mul (div_pos hM hF).le, one_div_mul_cancel hk3.ne', Real.rpow_one]
  have hR_r3 : F * R ^ (r + 3) = F ^ ((k - r) / (k + 3)) * M ^ ((r + 3) / (k + 3)) := by
    rw [← Real.rpow_mul (div_pos hM hF).le, one_div_mul_eq_div, Real.div_rpow hM.le hF.le,
      ← mul_div_assoc, mul_div_right_comm, ← Real.rpow_one_sub' hF.le]
    · congr 2; field_simp [hk3.ne']; ring
    · rw [sub_ne_zero]; intro h; linarith [(div_eq_one_iff_eq hk3.ne').mp h.symm]
  have hR_rk : R ^ (r - k) * M = F ^ ((k - r) / (k + 3)) * M ^ ((r + 3) / (k + 3)) := by
    calc R ^ (r - k) * M = F * (R ^ (r - k) * R ^ (k + 3)) := by
            rw [show M = F * R ^ (k + 3) by rw [hR_k3, mul_div_cancel₀ _ hF.ne']]; ring
      _ = F * R ^ (r + 3) := by rw [← Real.rpow_add hR_pos]; congr 2; ring
      _ = _ := hR_r3
  exact ⟨hR_pos, hR_k3, hR_r3, hR_rk⟩

private lemma tail_weight_le {r k R : ℝ} (hrk : r < k) (hR : 0 < R) {w g : ℝ³ → ℝ}
    (hw_nn : ∀ v, 0 ≤ w v) (hw_ge : ∀ v, R ≤ ‖v‖ → R ≤ w v) (hg_nn : ∀ v, 0 ≤ g v)
    {v : ℝ³} (hv : v ∈ (ball (0 : ℝ³) R)ᶜ) :
    w v ^ r * g v ≤ R ^ (r - k) * (w v ^ k * g v) := by
  have hRw : R ≤ w v := hw_ge v (by simpa [mem_compl_iff, mem_ball, dist_zero_right] using hv)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hg_nn v)
  rw [show w v ^ r = w v ^ (r - k) * w v ^ k by
    rw [← Real.rpow_add (hR.trans_le hRw), sub_add_cancel]]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR hRw (by linarith))
    (Real.rpow_nonneg (hw_nn v) k)

private lemma integral_compl_ball_rpow_le {r k R : ℝ} (hrk : r < k) (hR : 0 < R) {w g : ℝ³ → ℝ}
    (hw_nn : ∀ v, 0 ≤ w v) (hw_ge : ∀ v, R ≤ ‖v‖ → R ≤ w v) (hg_nn : ∀ v, 0 ≤ g v)
    (hint_r : IntegrableOn (fun v ↦ w v ^ r * g v) (ball 0 R)ᶜ volume)
    (hint_k : Integrable (fun v ↦ w v ^ k * g v) volume) :
    ∫ v in (ball (0 : ℝ³) R)ᶜ, w v ^ r * g v ≤ R ^ (r - k) * ∫ v : ℝ³, w v ^ k * g v :=
  ((setIntegral_mono_on hint_r (hint_k.const_mul _).integrableOn measurableSet_ball.compl
    fun _ hv ↦ tail_weight_le hrk hR hw_nn hw_ge hg_nn hv).trans_eq (integral_const_mul _ _)).trans
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_k (Eventually.of_forall fun v ↦
      mul_nonneg (Real.rpow_nonneg (hw_nn v) k) (hg_nn v))) (Real.rpow_nonneg hR.le _))

private lemma integral_rpow_eq_zero_of_moment_zero {r k : ℝ} {w g : ℝ³ → ℝ}
    (hw_nn : ∀ v, 0 ≤ w v) (hw_pos : ∀ᵐ v : ℝ³, 0 < w v) (hg_nn : ∀ v, 0 ≤ g v)
    (hg_int : Integrable (fun v ↦ w v ^ k * g v) volume) (hM0 : ∫ v : ℝ³, w v ^ k * g v = 0) :
    ∫ v : ℝ³, w v ^ r * g v = 0 := by
  have h_ae : (fun v : ℝ³ ↦ w v ^ k * g v) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun v ↦
      mul_nonneg (Real.rpow_nonneg (hw_nn v) k) (hg_nn v)) hg_int).mp hM0
  have h_ae_r : (fun v : ℝ³ ↦ w v ^ r * g v) =ᵐ[volume] fun _ ↦ 0 := by
    filter_upwards [h_ae, hw_pos] with v hv hwv
    simp [(mul_eq_zero.mp hv).resolve_left (Real.rpow_pos_of_pos hwv k).ne']
  rw [integral_congr_ae h_ae_r, integral_zero]

private lemma memLp_rpow_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {a : ℝ} (ha0 : 0 < a) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hf_int : Integrable f μ) :
    MemLp (fun x ↦ f x ^ a) (ENNReal.ofReal (1 / a)) μ := by
  have hp_pos : 0 < 1 / a := div_pos zero_lt_one ha0
  refine (integrable_norm_rpow_iff (Continuous.comp_aestronglyMeasurable
      (Real.continuous_rpow_const ha0.le) hf_int.aestronglyMeasurable)
    (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp_pos.le]
  exact hf_int.congr (hf_nn.mono fun x hx ↦ by
    dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg hx a), ← Real.rpow_mul hx,
      mul_one_div_cancel ha0.ne', Real.rpow_one])

private lemma integral_rpow_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) :
    Integrable (fun x ↦ f x ^ (1 - a) * g x ^ a) μ ∧
    ∫ x, f x ^ (1 - a) * g x ^ a ∂μ ≤ (∫ x, f x ∂μ) ^ (1 - a) * (∫ x, g x ∂μ) ^ a := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hinv : (1 / (1 - a))⁻¹ + (1 / a)⁻¹ = 1 := by rw [one_div, inv_inv, one_div, inv_inv]; ring
  have hconj : Real.HolderConjugate (1 / (1 - a)) (1 / a) :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div h1a]; linarith, hinv⟩
  have hmf := memLp_rpow_of_integrable h1a hf_nn hf_int
  have hmg := memLp_rpow_of_integrable ha0 hg_nn hg_int
  have htriple :
      ENNReal.HolderTriple (ENNReal.ofReal (1 / (1 - a))) (ENNReal.ofReal (1 / a)) 1 := ⟨by
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos (div_pos zero_lt_one h1a),
      ← ENNReal.ofReal_inv_of_pos (div_pos zero_lt_one ha0),
      ← ENNReal.ofReal_add (by positivity) (by positivity), hinv, ENNReal.ofReal_one]⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
    hmf hmg
  have hcf : (∫ x, (f x ^ (1 - a)) ^ (1 / (1 - a)) ∂μ) = ∫ x, f x ∂μ :=
    integral_congr_ae (hf_nn.mono fun x hx ↦ by
      dsimp only; rw [← Real.rpow_mul hx, mul_one_div_cancel h1a.ne', Real.rpow_one])
  have hcg : (∫ x, (g x ^ a) ^ (1 / a) ∂μ) = ∫ x, g x ∂μ :=
    integral_congr_ae (hg_nn.mono fun x hx ↦ by
      dsimp only; rw [← Real.rpow_mul hx, mul_one_div_cancel ha0.ne', Real.rpow_one])
  rw [hcf, hcg, one_div_one_div, one_div_one_div] at hhold
  exact ⟨memLp_one_iff_integrable.mp (hmf.mul hmg), hhold⟩

/-- **Pointwise Lions--Perthame velocity-splitting inequality** (Japanese bracket weight).

For $0 \le r < k$, $F > 0$, and $g : \mathbb{R}^3 \to \mathbb{R}$ with $0 \le g(v) \le F$ and
$\langle v \rangle^k g \in L^1(\mathbb{R}^3)$,
$$\int_{\mathbb{R}^3} \langle v \rangle^r g(v)\,dv
  \le C_r\, F^{\frac{k - r}{k + 3}}
    \left(\int_{\mathbb{R}^3} \langle v \rangle^k g(v)\,dv\right)^{\frac{r + 3}{k + 3}}.$$ -/
theorem integral_japaneseBracket_rpow_mul_le {r k F : ℝ} (hr : 0 ≤ r) (hrk : r < k)
    (hF : 0 < F) {g : ℝ³ → ℝ} (hg_nonneg : ∀ v, 0 ≤ g v) (hg_le : ∀ v, g v ≤ F)
    (hg_int : Integrable (fun v ↦ jb v ^ k * g v) volume) :
    ∫ v : ℝ³, jb v ^ r * g v ≤
      kineticInterpConst r * F ^ ((k - r) / (k + 3)) *
        (∫ v : ℝ³, jb v ^ k * g v) ^ ((r + 3) / (k + 3)) := by
  set M := ∫ v : ℝ³, jb v ^ k * g v
  have hint_r := integrable_jb_rpow_of_le hrk.le hg_int
  rcases (jb_moment_nonneg (k := k) hg_nonneg).eq_or_lt with hM0 | hMpos
  · rw [integral_rpow_eq_zero_of_moment_zero TauCeti.PDE.japaneseBracket_nonneg
      (Eventually.of_forall TauCeti.PDE.japaneseBracket_pos) hg_nonneg hg_int hM0.symm]
    exact mul_nonneg (mul_nonneg (kineticInterpConst_pos r).le (Real.rpow_nonneg hF.le _))
      (Real.rpow_nonneg (jb_moment_nonneg hg_nonneg) _)
  obtain ⟨hR_pos, hR_k3, hR_r3, hR_rk⟩ := rpow_split_identities hr hrk hF hMpos
  set R := (M / F) ^ (1 / (k + 3))
  by_cases hR1 : R < 1
  · have hle_M : ∫ v : ℝ³, jb v ^ r * g v ≤ M := integral_mono hint_r hg_int fun v ↦
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket v) hrk.le)
        (hg_nonneg v)
    have hM_le : M ≤ F * R ^ (r + 3) := by
      rw [show M = F * R ^ (k + 3) by rw [hR_k3, mul_div_cancel₀ _ hF.ne']]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hR_pos hR1.le (by linarith)) hF.le
    calc ∫ v : ℝ³, jb v ^ r * g v ≤ 1 * (F * R ^ (r + 3)) := by
          rw [one_mul]; exact hle_M.trans hM_le
      _ ≤ kineticInterpConst r * (F * R ^ (r + 3)) := by
          have := one_lt_kineticInterpConst r; gcongr
      _ = kineticInterpConst r * F ^ ((k - r) / (k + 3)) * M ^ ((r + 3) / (k + 3)) := by
          rw [hR_r3]; ring
  · push Not at hR1
    have hball_le : ∫ v in ball (0 : ℝ³) R, jb v ^ r * g v ≤
        (2 : ℝ) ^ (r / 2) * (4 / 3 * Real.pi) * (F * R ^ (r + 3)) := by
      refine (setIntegral_mono_on hint_r.integrableOn
        (integrableOn_const (C := (2 : ℝ) ^ (r / 2) * R ^ r * F)
          (volume_ball_fin_three_ne_top 0 R)) measurableSet_ball fun v hv ↦ ?_).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, volume_real_ball_fin_three R hR_pos.le,
          Real.rpow_add hR_pos]; norm_cast; ring)
      have hvR : ‖v‖ < R := by simpa [mem_ball, dist_zero_right] using hv
      have hjb_le : jb v ≤ Real.sqrt 2 * R := by
        rw [TauCeti.PDE.japaneseBracket_apply, ← Real.sqrt_sq hR_pos.le,
          ← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt (by
          have := sq_le_sq' (by linarith [norm_nonneg v]) hvR.le; nlinarith)
      have hjb_r : jb v ^ r ≤ (2 : ℝ) ^ (r / 2) * R ^ r :=
        (Real.rpow_le_rpow (TauCeti.PDE.japaneseBracket_nonneg v) hjb_le hr).trans_eq
          (by rw [Real.mul_rpow (Real.sqrt_nonneg 2) hR_pos.le, Real.sqrt_eq_rpow,
            ← Real.rpow_mul zero_le_two, one_div_mul_eq_div])
      exact mul_le_mul hjb_r (hg_le v) (hg_nonneg v) (by positivity)
    have hcompl_le := integral_compl_ball_rpow_le hrk hR_pos TauCeti.PDE.japaneseBracket_nonneg
      (fun v hv ↦ hv.trans (TauCeti.PDE.norm_le_japaneseBracket v)) hg_nonneg hint_r.integrableOn
      hg_int
    rw [← integral_add_compl measurableSet_ball hint_r]
    exact (add_le_add hball_le hcompl_le).trans_eq
      (by rw [hR_r3, hR_rk, kineticInterpConst_def]; ring)

/-- **Pointwise homogeneous Lions--Perthame velocity-splitting inequality** (weight $\|v\|^r$).

For $0 \le r < k$, $F > 0$, and $g : \mathbb{R}^3 \to \mathbb{R}$ with $0 \le g(v) \le F$ and
$\|v\|^k g \in L^1(\mathbb{R}^3)$,
$$\int_{\mathbb{R}^3} \|v\|^r g(v)\,dv
  \le \left(\frac{4\pi}{r + 3} + 1\right) F^{\frac{k - r}{k + 3}}
    \left(\int_{\mathbb{R}^3} \|v\|^k g(v)\,dv\right)^{\frac{r + 3}{k + 3}}.$$ -/
theorem integral_norm_rpow_mul_le {r k F : ℝ} (hr : 0 ≤ r) (hrk : r < k) (hF : 0 < F)
    {g : ℝ³ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_nonneg : ∀ v, 0 ≤ g v) (hg_le : ∀ v, g v ≤ F)
    (hg_int : Integrable (fun v ↦ ‖v‖ ^ k * g v) volume) :
    ∫ v : ℝ³, ‖v‖ ^ r * g v ≤
      homogeneousInterpConst r * F ^ ((k - r) / (k + 3)) *
        (∫ v : ℝ³, ‖v‖ ^ k * g v) ^ ((r + 3) / (k + 3)) := by
  set M := ∫ v : ℝ³, ‖v‖ ^ k * g v
  have hM_nn : 0 ≤ M :=
    integral_nonneg fun v ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg v) k) (hg_nonneg v)
  have hs_fin : -(Module.finrank ℝ ℝ³ : ℝ) < r := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  have hmeas_r : AEStronglyMeasurable (fun v : ℝ³ ↦ ‖v‖ ^ r * g v) volume :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hr).aestronglyMeasurable).mul hg_meas
  have hball_int : ∀ R : ℝ, IntegrableOn (fun v : ℝ³ ↦ ‖v‖ ^ r * g v) (ball 0 R) volume := fun R ↦
    ((TauCeti.integrableOn_norm_rpow_ball hs_fin).mul_const F).mono' hmeas_r.restrict
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg v) r) (hg_nonneg v))]
        exact mul_le_mul_of_nonneg_left (hg_le v) (Real.rpow_nonneg (norm_nonneg v) r))
  have hcompl_int : ∀ R > 0, IntegrableOn (fun v : ℝ³ ↦ ‖v‖ ^ r * g v) (ball 0 R)ᶜ volume :=
    fun R hR ↦ (hg_int.const_mul (R ^ (r - k))).integrableOn.mono' hmeas_r.restrict
      ((ae_restrict_mem measurableSet_ball.compl).mono fun v hv ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg v) r) (hg_nonneg v))]
        exact tail_weight_le hrk hR norm_nonneg (fun _ h ↦ h) hg_nonneg hv)
  have hint_r : Integrable (fun v : ℝ³ ↦ ‖v‖ ^ r * g v) volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : ℝ³) 1)]
    exact (hball_int 1).union (hcompl_int 1 zero_lt_one)
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · have hpos_ae : ∀ᵐ v : ℝ³, 0 < ‖v‖ :=
      Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ³)))
        fun _ hv ↦ norm_pos_iff.mpr hv
    rw [integral_rpow_eq_zero_of_moment_zero norm_nonneg hpos_ae hg_nonneg hg_int hM0.symm]
    exact mul_nonneg (mul_nonneg (homogeneousInterpConst_pos (by linarith)).le
      (Real.rpow_nonneg hF.le _)) (Real.rpow_nonneg hM_nn _)
  obtain ⟨hR_pos, _, hR_r3, hR_rk⟩ := rpow_split_identities hr hrk hF hMpos
  set R := (M / F) ^ (1 / (k + 3))
  have hball_le :
      ∫ v in ball (0 : ℝ³) R, ‖v‖ ^ r * g v ≤ (4 * Real.pi / (r + 3)) * (F * R ^ (r + 3)) :=
    ((setIntegral_mono_on (hball_int R)
      ((TauCeti.integrableOn_norm_rpow_ball hs_fin).mul_const F) measurableSet_ball
      fun v _ ↦ mul_le_mul_of_nonneg_left (hg_le v)
        (Real.rpow_nonneg (norm_nonneg v) r)).trans_eq (integral_mul_const F _)).trans_eq
      (by rw [TauCeti.integral_norm_rpow_ball hs_fin hR_pos.le, finrank_euclideanSpace_fin,
        volume_real_ball_fin_three_one, Nat.cast_ofNat, show (3 : ℝ) + r = r + 3 by ring]; ring)
  have hcompl_le := integral_compl_ball_rpow_le hrk hR_pos norm_nonneg (fun _ h ↦ h) hg_nonneg
    (hcompl_int R hR_pos) hg_int
  rw [← integral_add_compl measurableSet_ball hint_r]
  exact (add_le_add hball_le hcompl_le).trans_eq
    (by rw [hR_r3, hR_rk, homogeneousInterpConst_def]; ring)

end PointwiseInterpolation

/-! ### 2. Spatial $L^{(k+3)/(r+3)}$ kinetic interpolation -/

section SpatialInterpolation

private lemma spatial_moment_rpow_pointwise {O : Set ℝ³} {r k F : ℝ}
    (hr : 0 ≤ r) (hrk : r < k) (hF : 0 < F) {f : ℝ³ → ℝ³ → ℝ}
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ k * f x v) volume) {x : ℝ³} (hx : x ∈ O) :
    (∫ v : ℝ³, jb v ^ r * f x v) ^ ((k + 3) / (r + 3)) ≤
      (kineticInterpConst r * F ^ ((k - r) / (k + 3))) ^ ((k + 3) / (r + 3)) *
        (∫ v : ℝ³, jb v ^ k * f x v) := by
  have hk3 : 0 < k + 3 := by linarith
  have hr3 : 0 < r + 3 := by linarith
  refine (Real.rpow_le_rpow (jb_moment_nonneg (hf_nonneg x hx))
    (integral_japaneseBracket_rpow_mul_le hr hrk hF (hf_nonneg x hx) (hf_le x hx)
      (hf_int_v x hx)) (div_pos hk3 hr3).le).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg (kineticInterpConst_pos r).le (Real.rpow_nonneg hF.le _))
      (Real.rpow_nonneg (jb_moment_nonneg (hf_nonneg x hx)) _),
    ← Real.rpow_mul (jb_moment_nonneg (hf_nonneg x hx)),
    show (r + 3) / (k + 3) * ((k + 3) / (r + 3)) = 1 by field_simp [hk3.ne', hr3.ne'],
    Real.rpow_one]

/-- Integrability of the $L^{(k+3)/(r+3)}$ power of the $r$th velocity moment over a measurable
spatial domain $\mathcal{O} \subseteq \mathbb{R}^3$. -/
theorem integrableOn_moment_rpow_of_kinetic_interpolation {O : Set ℝ³} (hO : MeasurableSet O)
    {r k F : ℝ} (hr : 0 ≤ r) (hrk : r < k) (hF : 0 < F) {f : ℝ³ → ℝ³ → ℝ}
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ k * f x v) volume)
    (hm_r_meas : AEStronglyMeasurable (fun x ↦ ∫ v : ℝ³, jb v ^ r * f x v) (volume.restrict O))
    (hm_k_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ k * f x v) O volume) :
    IntegrableOn (fun x ↦ (∫ v : ℝ³, jb v ^ r * f x v) ^ ((k + 3) / (r + 3))) O volume :=
  (hm_k_int.const_mul
    ((kineticInterpConst r * F ^ ((k - r) / (k + 3))) ^ ((k + 3) / (r + 3)))).mono'
    (Continuous.comp_aestronglyMeasurable
      (Real.continuous_rpow_const (div_pos (by linarith) (by linarith)).le) hm_r_meas)
    ((ae_restrict_mem hO).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (jb_moment_nonneg (hf_nonneg x hx)) _)]
      exact spatial_moment_rpow_pointwise hr hrk hF hf_nonneg hf_le hf_int_v hx)

/-- **Spatial $L^{(k+3)/(r+3)}$ kinetic interpolation inequality** (Bochner integral form).

For any measurable domain $\mathcal{O} \subseteq \mathbb{R}^3$, $0 \le r < k$, $F > 0$, and
$0 \le f(x, v) \le F$ on $\mathcal{O} \times \mathbb{R}^3$ with integrable $k$th moment $M_k$,
$$\left(\int_{\mathcal{O}}
    \left(\int_{\mathbb{R}^3} \langle v \rangle^r f(x, v)\,dv\right)^{\frac{k+3}{r+3}} dx
  \right)^{\frac{r+3}{k+3}}
  \le C_r\, F^{\frac{k-r}{k+3}}
    \left(\int_{\mathcal{O}} \int_{\mathbb{R}^3} \langle v \rangle^k f(x, v)\,dv\,dx
    \right)^{\frac{r+3}{k+3}}.$$ -/
theorem spatial_kinetic_interpolation {O : Set ℝ³} (hO : MeasurableSet O)
    {r k F : ℝ} (hr : 0 ≤ r) (hrk : r < k) (hF : 0 < F) {f : ℝ³ → ℝ³ → ℝ}
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ k * f x v) volume)
    (hm_r_meas : AEStronglyMeasurable (fun x ↦ ∫ v : ℝ³, jb v ^ r * f x v) (volume.restrict O))
    (hm_k_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ k * f x v) O volume) :
    (∫ x in O, (∫ v : ℝ³, jb v ^ r * f x v) ^ ((k + 3) / (r + 3))) ^ ((r + 3) / (k + 3)) ≤
      kineticInterpConst r * F ^ ((k - r) / (k + 3)) *
        (∫ x in O, ∫ v : ℝ³, jb v ^ k * f x v) ^ ((r + 3) / (k + 3)) := by
  have hk3 : 0 < k + 3 := by linarith
  have hr3 : 0 < r + 3 := by linarith
  set p := (k + 3) / (r + 3)
  set A := kineticInterpConst r * F ^ ((k - r) / (k + 3))
  have hA_nn : 0 ≤ A := mul_nonneg (kineticInterpConst_pos r).le (Real.rpow_nonneg hF.le _)
  have hint_le : ∫ x in O, (∫ v : ℝ³, jb v ^ r * f x v) ^ p ≤
      A ^ p * ∫ x in O, ∫ v : ℝ³, jb v ^ k * f x v :=
    (setIntegral_mono_on (integrableOn_moment_rpow_of_kinetic_interpolation hO hr hrk hF
      hf_nonneg hf_le hf_int_v hm_r_meas hm_k_int) (hm_k_int.const_mul (A ^ p)) hO fun x hx ↦
      spatial_moment_rpow_pointwise hr hrk hF hf_nonneg hf_le hf_int_v hx).trans_eq
      (integral_const_mul _ _)
  refine (Real.rpow_le_rpow
    (setIntegral_nonneg hO fun x hx ↦ Real.rpow_nonneg (jb_moment_nonneg (hf_nonneg x hx)) p)
    hint_le (div_pos hr3 hk3).le).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hA_nn p)
      (setIntegral_nonneg hO fun x hx ↦ jb_moment_nonneg (hf_nonneg x hx)),
    ← Real.rpow_mul hA_nn,
    show p * ((r + 3) / (k + 3)) = 1 by dsimp [p]; field_simp [hk3.ne', hr3.ne'], Real.rpow_one]

/-- **`eLpNorm` form of spatial kinetic interpolation** on `volume.restrict O`. -/
theorem eLpNorm_spatial_kinetic_interpolation {O : Set ℝ³} (hO : MeasurableSet O)
    {r k F : ℝ} (hr : 0 ≤ r) (hrk : r < k) (hF : 0 < F) {f : ℝ³ → ℝ³ → ℝ}
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ k * f x v) volume)
    (hm_r_meas : AEStronglyMeasurable (fun x ↦ ∫ v : ℝ³, jb v ^ r * f x v) (volume.restrict O))
    (hm_k_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ k * f x v) O volume) :
    eLpNorm (fun x ↦ ∫ v : ℝ³, jb v ^ r * f x v)
        (ENNReal.ofReal ((k + 3) / (r + 3))) (volume.restrict O) ≤
      ENNReal.ofReal (kineticInterpConst r * F ^ ((k - r) / (k + 3)) *
        (∫ x in O, ∫ v : ℝ³, jb v ^ k * f x v) ^ ((r + 3) / (k + 3))) := by
  have hk3 : 0 < k + 3 := by linarith
  have hr3 : 0 < r + 3 := by linarith
  have hp_pos : 0 < (k + 3) / (r + 3) := div_pos hk3 hr3
  set p := (k + 3) / (r + 3)
  set m_r : ℝ³ → ℝ := fun x ↦ ∫ v : ℝ³, jb v ^ r * f x v
  have hmr_nn : ∀ᵐ x ∂(volume.restrict O), 0 ≤ m_r x :=
    (ae_restrict_mem hO).mono fun x hx ↦ jb_moment_nonneg (hf_nonneg x hx)
  have hnorm_eq : (fun x ↦ ‖m_r x‖ ^ p) =ᵐ[volume.restrict O] (fun x ↦ (m_r x) ^ p) :=
    hmr_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx]
  have hlint : ∫⁻ x in O, ‖m_r x‖ₑ ^ p = ENNReal.ofReal (∫ x in O, (m_r x) ^ p) := by
    rw [← integral_congr_ae hnorm_eq, ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_moment_rpow_of_kinetic_interpolation hO hr hrk hF hf_nonneg hf_le hf_int_v
        hm_r_meas hm_k_int).congr hnorm_eq.symm)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact lintegral_congr fun x ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
        Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hm_r_meas,
    ENNReal.toReal_ofReal hp_pos.le, hlint,
    ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg_of_ae (hmr_nn.mono fun _ hx ↦ Real.rpow_nonneg hx p)) (by positivity),
    show 1 / p = (r + 3) / (k + 3) by dsimp [p]; field_simp [hk3.ne', hr3.ne']]
  exact ENNReal.ofReal_le_ofReal
    (spatial_kinetic_interpolation hO hr hrk hF hf_nonneg hf_le hf_int_v hm_r_meas hm_k_int)

/-- **Density interpolation ($r = 0$)** on a measurable domain $\mathcal{O} \subseteq \mathbb{R}^3$:
$\|\rho\|_{L^{(k+3)/3}(\mathcal{O})} \le C_0 F^{k/(k+3)} M_k^{3/(k+3)}$. -/
theorem spatial_density_interpolation {O : Set ℝ³} (hO : MeasurableSet O)
    {k F : ℝ} (hk : 0 < k) (hF : 0 < F) {f : ℝ³ → ℝ³ → ℝ}
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ k * f x v) volume)
    (hρ_meas : AEStronglyMeasurable (fun x ↦ ∫ v : ℝ³, f x v) (volume.restrict O))
    (hm_k_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ k * f x v) O volume) :
    (∫ x in O, (∫ v : ℝ³, f x v) ^ ((k + 3) / 3)) ^ (3 / (k + 3)) ≤
      kineticInterpConst 0 * F ^ (k / (k + 3)) *
        (∫ x in O, ∫ v : ℝ³, jb v ^ k * f x v) ^ (3 / (k + 3)) := by
  simpa only [Real.rpow_zero, one_mul, zero_add, sub_zero] using
    spatial_kinetic_interpolation hO le_rfl hk hF hf_nonneg hf_le hf_int_v
      (by simpa only [Real.rpow_zero, one_mul] using hρ_meas) hm_k_int

/-- **Kinetic-energy density interpolation ($r = 0, k = 2$)**:
$\|\rho\|_{L^{5/3}(\mathcal{O})} \le C_0 F^{2/5} M_2^{3/5}$. -/
theorem spatial_density_interpolation_two {O : Set ℝ³} (hO : MeasurableSet O)
    {F : ℝ} (hF : 0 < F) {f : ℝ³ → ℝ³ → ℝ}
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ (2 : ℝ) * f x v) volume)
    (hρ_meas : AEStronglyMeasurable (fun x ↦ ∫ v : ℝ³, f x v) (volume.restrict O))
    (hm_2_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ (2 : ℝ) * f x v) O volume) :
    (∫ x in O, (∫ v : ℝ³, f x v) ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) ≤
      kineticInterpConst 0 * F ^ ((2 : ℝ) / 5) *
        (∫ x in O, ∫ v : ℝ³, jb v ^ (2 : ℝ) * f x v) ^ ((3 : ℝ) / 5) := by
  have h := spatial_density_interpolation hO zero_lt_two hF hf_nonneg hf_le hf_int_v
    hρ_meas hm_2_int
  norm_num at h ⊢; exact h

end SpatialInterpolation

/-! ### 3. Critical density-moment bootstrap exponents -/

section BootstrapExponents

/-- Critical spatial density integrability exponent $s(k) = \frac{3(k+3)}{k+6}$. -/
def criticalDensityExp (k : ℝ) : ℝ := 3 * (k + 3) / (k + 6)

/-- Definitional formula for `criticalDensityExp`. -/
@[simp, grind =]
lemma criticalDensityExp_def (k : ℝ) : criticalDensityExp k = 3 * (k + 3) / (k + 6) := rfl

/-- Improved space-time density exponent $p(k) = \frac{4k + 10}{9}$. -/
def momentDensityExp (k : ℝ) : ℝ := (4 * k + 10) / 9

/-- Definitional formula for `momentDensityExp`. -/
@[simp, grind =]
lemma momentDensityExp_def (k : ℝ) : momentDensityExp k = (4 * k + 10) / 9 := rfl

/-- Density integrability exponent $2 + \frac{4r}{9}$ of the weighted mass-momentum tensor. -/
def tensorDensityExp (r : ℝ) : ℝ := 2 + 4 * r / 9

/-- Definitional formula for `tensorDensityExp`. -/
@[simp, grind =]
lemma tensorDensityExp_def (r : ℝ) : tensorDensityExp r = 2 + 4 * r / 9 := rfl

/-- Bridge identity $2 + \frac{4(m - 2)}{9} = \frac{4m + 10}{9}$. -/
lemma tensorDensityExp_sub_two (m : ℝ) : tensorDensityExp (m - 2) = momentDensityExp m := by
  rw [tensorDensityExp_def, momentDensityExp_def]; ring

/-- For every $k > -3$, $s(k) > 0$. -/
lemma criticalDensityExp_pos {k : ℝ} (hk : -3 < k) : 0 < criticalDensityExp k :=
  div_pos (by linarith) (by linarith)

/-- For every $k > 0$, $1 < s(k)$. -/
lemma one_lt_criticalDensityExp {k : ℝ} (hk : 0 < k) : 1 < criticalDensityExp k := by
  rw [criticalDensityExp_def, one_lt_div (by linarith : (0 : ℝ) < k + 6)]; linarith

/-- For every $k > -6$, $s(k) < 3$. -/
lemma criticalDensityExp_lt_three {k : ℝ} (hk : -6 < k) : criticalDensityExp k < 3 := by
  rw [criticalDensityExp_def, div_lt_iff₀ (by linarith : (0 : ℝ) < k + 6)]; linarith

/-- Strict monotonicity of $s(k) = \frac{3(k+3)}{k+6}$ on $(-6, \infty)$. -/
lemma criticalDensityExp_strictMonoOn : StrictMonoOn criticalDensityExp (Ioi (-6 : ℝ)) := by
  intro a ha b hb hab
  rw [mem_Ioi] at ha hb
  rw [criticalDensityExp_def, criticalDensityExp_def, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Monotonicity of $s(k)$ for $-6 < k_1 \le k_2$. -/
lemma criticalDensityExp_mono {k₁ k₂ : ℝ} (hk₁ : -6 < k₁) (hle : k₁ ≤ k₂) :
    criticalDensityExp k₁ ≤ criticalDensityExp k₂ :=
  criticalDensityExp_strictMonoOn.monotoneOn hk₁ (lt_of_lt_of_le hk₁ hle) hle

/-- **HLS image identity**: $\frac{3 s(k)}{3 - s(k)} = k + 3$ for $k > -6$. -/
lemma criticalDensityExp_hls_image {k : ℝ} (hk : -6 < k) :
    3 * criticalDensityExp k / (3 - criticalDensityExp k) = k + 3 := by
  have hk6 : k + 6 ≠ 0 := by linarith
  have hlt : 3 - criticalDensityExp k ≠ 0 := (sub_pos.mpr (criticalDensityExp_lt_three hk)).ne'
  rw [criticalDensityExp_def] at hlt ⊢; field_simp [hk6, hlt]; ring

/-- **Hölder conjugacy (`prop:kt-bootstrap-exponents`)**: $k + 3$ and $\frac{k + 3}{k + 2}$ are
Hölder conjugate for every $k > -2$. -/
lemma holderConjugate_add_three_div_add_two {k : ℝ} (hk : -2 < k) :
    Real.HolderConjugate (k + 3) ((k + 3) / (k + 2)) := by
  rw [Real.holderConjugate_iff]; refine ⟨by linarith, ?_⟩
  have hk2 : k + 2 ≠ 0 := by linarith
  have hk3 : k + 3 ≠ 0 := by linarith
  field_simp [hk2, hk3]; ring

/-- Bootstrap benchmark value $s(3) = 2$. -/
lemma criticalDensityExp_three : criticalDensityExp 3 = 2 := by norm_num

/-- Bootstrap benchmark value $p(3) = 22/9$. -/
lemma momentDensityExp_three : momentDensityExp 3 = 22 / 9 := by norm_num

/-- Bootstrap benchmark value $s(5) = 24/11$. -/
lemma criticalDensityExp_five : criticalDensityExp 5 = 24 / 11 := by norm_num

/-- Bootstrap benchmark value $p(5) = 10/3$. -/
lemma momentDensityExp_five : momentDensityExp 5 = 10 / 3 := by norm_num

/-- Stage 1 bootstrap bound: for $-6 < k \le 3$, $s(k) \le 2$. -/
lemma criticalDensityExp_le_two {k : ℝ} (hk0 : -6 < k) (hk : k ≤ 3) :
    criticalDensityExp k ≤ 2 :=
  (criticalDensityExp_mono hk0 hk).trans_eq criticalDensityExp_three

/-- Stage 2 bootstrap gap: $s(5) = \frac{24}{11} < \frac{22}{9} = p(3)$. -/
lemma criticalDensityExp_five_lt_momentDensityExp_three :
    criticalDensityExp 5 < momentDensityExp 3 := by norm_num

/-- Stage 2 bootstrap bound: for $-6 < k \le 5$, $s(k) < p(3) = \frac{22}{9}$. -/
lemma criticalDensityExp_lt_momentDensityExp_three {k : ℝ} (hk0 : -6 < k) (hk5 : k ≤ 5) :
    criticalDensityExp k < momentDensityExp 3 :=
  (criticalDensityExp_mono hk0 hk5).trans_lt criticalDensityExp_five_lt_momentDensityExp_three

/-- Stage 3 bootstrap threshold: $p(5) = \frac{10}{3} > 3$. -/
lemma three_lt_momentDensityExp_five : 3 < momentDensityExp 5 := by norm_num

/-- Stage 3 bootstrap bound: for every $k > -6$, $s(k) < p(5) = \frac{10}{3}$. -/
lemma criticalDensityExp_lt_momentDensityExp_five {k : ℝ} (hk0 : -6 < k) :
    criticalDensityExp k < momentDensityExp 5 :=
  (criticalDensityExp_lt_three hk0).trans three_lt_momentDensityExp_five

end BootstrapExponents

/-! ### 4. Hölder moment-field estimates and space-time interpolation -/

section HolderAndSpaceTime

private lemma eLpNorm_ofReal_interp {α ε : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε} {p₁ p₂ q θ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hq : 0 < q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hinv : q⁻¹ = (1 - θ) * p₁⁻¹ + θ * p₂⁻¹) :
    eLpNorm f (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal p₁) μ ^ (1 - θ) * eLpNorm f (ENNReal.ofReal p₂) μ ^ θ := by
  refine MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ0, hθ1⟩ ?_
  rw [← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_inv_of_pos hp₁,
    ← ENNReal.ofReal_inv_of_pos hp₂, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1),
    ← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_add (by positivity) (by positivity), hinv]

private lemma vel_moment_holder_le {r k : ℝ} (hr : 0 < r) (hrk : r < k) {g : ℝ³ → ℝ}
    (hg_nn : ∀ v, 0 ≤ g v) (hg_int : Integrable (fun v ↦ jb v ^ k * g v) volume) :
    ∫ v : ℝ³, jb v ^ r * g v ≤
      (∫ v : ℝ³, g v) ^ ((k - r) / k) * (∫ v : ℝ³, jb v ^ k * g v) ^ (r / k) := by
  have hk : 0 < k := hr.trans hrk
  have ha1 : r / k < 1 := (div_lt_one hk).mpr hrk
  have hprod : ∀ v : ℝ³, jb v ^ r * g v = g v ^ (1 - r / k) * (jb v ^ k * g v) ^ (r / k) := by
    intro v
    rw [Real.mul_rpow (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg v) k) (hg_nn v),
      ← Real.rpow_mul (TauCeti.PDE.japaneseBracket_nonneg v), mul_div_cancel₀ r hk.ne',
      ← mul_assoc, mul_comm (g v ^ (1 - r / k)), mul_assoc]
    congr 1
    rcases (hg_nn v).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (sub_pos.mpr ha1).ne', zero_mul]
    · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  rw [integral_congr_ae (Eventually.of_forall hprod),
    show (k - r) / k = 1 - r / k by field_simp [hk.ne']]
  exact (integral_rpow_mul_rpow_le (div_pos hr hk) ha1 (Eventually.of_forall hg_nn)
    (Eventually.of_forall fun v ↦
      mul_nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg v) k) (hg_nn v))
    (by simpa only [Real.rpow_zero, one_mul] using integrable_jb_rpow_of_le hk.le hg_int) hg_int).2

/-- **Velocity-space Hölder moment interpolation**: for $0 \le r \le k$ with $k > 0$,
$$M_r \le M_0^{\frac{k - r}{k}} M_k^{\frac{r}{k}}.$$ -/
theorem integral_moment_intermediate_le {O : Set ℝ³} (hO : MeasurableSet O)
    {r k : ℝ} (hr : 0 ≤ r) (hrk : r ≤ k) (hk : 0 < k) {f : ℝ³ → ℝ³ → ℝ}
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ k * f x v) volume)
    (hm_r_meas : AEStronglyMeasurable (fun x ↦ ∫ v : ℝ³, jb v ^ r * f x v) (volume.restrict O))
    (hm_0_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, f x v) O volume)
    (hm_k_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ k * f x v) O volume) :
    ∫ x in O, ∫ v : ℝ³, jb v ^ r * f x v ≤
      (∫ x in O, ∫ v : ℝ³, f x v) ^ ((k - r) / k) *
        (∫ x in O, ∫ v : ℝ³, jb v ^ k * f x v) ^ (r / k) := by
  rcases hr.eq_or_lt with rfl | hr_pos; · simp [div_self hk.ne']
  rcases hrk.eq_or_lt with rfl | hrk_lt; · simp [div_self hk.ne']
  obtain ⟨hprod_int, hhold_x⟩ := integral_rpow_mul_rpow_le (div_pos hr_pos hk)
    ((div_lt_one hk).mpr hrk_lt)
    ((ae_restrict_mem hO).mono fun x hx ↦ integral_nonneg fun v ↦ hf_nonneg x hx v)
    ((ae_restrict_mem hO).mono fun x hx ↦ jb_moment_nonneg (hf_nonneg x hx)) hm_0_int hm_k_int
  rw [show 1 - r / k = (k - r) / k by field_simp [hk.ne']] at hprod_int hhold_x
  exact (setIntegral_mono_on (hprod_int.mono' hm_r_meas ((ae_restrict_mem hO).mono fun x hx ↦ by
    rw [Real.norm_of_nonneg (jb_moment_nonneg (hf_nonneg x hx))]
    exact vel_moment_holder_le hr_pos hrk_lt (hf_nonneg x hx) (hf_int_v x hx))) hprod_int hO
    fun x hx ↦ vel_moment_holder_le hr_pos hrk_lt (hf_nonneg x hx) (hf_int_v x hx)).trans hhold_x

/-- **Order-`k - 2` velocity moment interpolation**: for $k \ge 2$,
$$M_{k-2} \le M_0^{2/k} M_k^{(k-2)/k}.$$ -/
theorem integral_moment_sub_two_le {O : Set ℝ³} (hO : MeasurableSet O)
    {k : ℝ} (hk : 2 ≤ k) {f : ℝ³ → ℝ³ → ℝ}
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ k * f x v) volume)
    (hm_meas : AEStronglyMeasurable (fun x ↦ ∫ v : ℝ³, jb v ^ (k - 2) * f x v) (volume.restrict O))
    (hm_0_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, f x v) O volume)
    (hm_k_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ k * f x v) O volume) :
    ∫ x in O, ∫ v : ℝ³, jb v ^ (k - 2) * f x v ≤
      (∫ x in O, ∫ v : ℝ³, f x v) ^ (2 / k) *
        (∫ x in O, ∫ v : ℝ³, jb v ^ k * f x v) ^ ((k - 2) / k) := by
  have h := integral_moment_intermediate_le hO (r := k - 2) (by linarith) (by linarith)
    (by linarith) hf_nonneg hf_int_v hm_meas hm_0_int hm_k_int
  rwa [show k - (k - 2) = 2 by ring] at h

/-- **Electric-moment Hölder pairing (`prop:kt-bootstrap-exponents`)**: for $k \ge 1$, $F > 0$,
$0 \le f \le F$, and any field $E \in L^{k+3}(\mathcal{O})$,
$$\int_{\mathcal{O}} \|E(x)\| m_{k-1}(x)\,dx
  \le C_{k-1}\, F^{\frac{1}{k+3}} \|E\|_{L^{k+3}(\mathcal{O})}
    M_k^{\frac{k+2}{k+3}}.$$ -/
theorem integral_electric_mul_moment_pred_le {O : Set ℝ³} (hO : MeasurableSet O)
    {k F : ℝ} (hk : 1 ≤ k) (hF : 0 < F) {E : ℝ³ → ℝ³} {f : ℝ³ → ℝ³ → ℝ}
    (hE : MemLp E (ENNReal.ofReal (k + 3)) (volume.restrict O))
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ k * f x v) volume)
    (hm_meas : AEStronglyMeasurable (fun x ↦ ∫ v : ℝ³, jb v ^ (k - 1) * f x v) (volume.restrict O))
    (hm_k_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ k * f x v) O volume) :
    ∫ x in O, ‖E x‖ * (∫ v : ℝ³, jb v ^ (k - 1) * f x v) ≤
      kineticInterpConst (k - 1) * F ^ (1 / (k + 3)) *
        (∫ x in O, ‖E x‖ ^ (k + 3)) ^ (1 / (k + 3)) *
        (∫ x in O, ∫ v : ℝ³, jb v ^ k * f x v) ^ ((k + 2) / (k + 3)) := by
  have hq_pos : 0 < (k + 3) / (k + 2) := div_pos (by linarith) (by linarith)
  set m : ℝ³ → ℝ := fun x ↦ ∫ v : ℝ³, jb v ^ (k - 1) * f x v
  have hm_nn : ∀ᵐ x ∂(volume.restrict O), 0 ≤ m x :=
    (ae_restrict_mem hO).mono fun x hx ↦ jb_moment_nonneg (hf_nonneg x hx)
  have hm_mem : MemLp m (ENNReal.ofReal ((k + 3) / (k + 2))) (volume.restrict O) := by
    refine (integrable_norm_rpow_iff hm_meas (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hq_pos.le]
    have hint := integrableOn_moment_rpow_of_kinetic_interpolation hO (r := k - 1)
      (by linarith) (by linarith) hF hf_nonneg hf_le hf_int_v hm_meas hm_k_int
    rw [show (k - 1) + 3 = k + 2 by ring] at hint
    exact hint.congr (hm_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
    (holderConjugate_add_three_div_add_two (k := k) (by linarith))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hm_nn hE.norm hm_mem
  have hinterp := spatial_kinetic_interpolation hO (r := k - 1) (k := k) (by linarith)
    (by linarith) hF hf_nonneg hf_le hf_int_v hm_meas hm_k_int
  rw [show k - (k - 1) = 1 by ring, show k - 1 + 3 = k + 2 by ring] at hinterp
  rw [one_div_div] at hhold
  exact (hhold.trans (mul_le_mul_of_nonneg_left hinterp
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _))).trans_eq
    (by ring)

/-- **Electric-moment pairing with HLS field bound (`prop:kt-bootstrap-exponents`)**:
combining `integral_electric_mul_moment_pred_le` with
$\|E\|_{L^{k+3}(\mathcal{O})} \le C_{\mathrm{HLS}} \|\rho\|_{L^{s(k)}(\mathcal{O})}$. -/
theorem integral_electric_mul_moment_pred_le_of_hls {O : Set ℝ³} (hO : MeasurableSet O)
    {k F C_hls rho_s : ℝ} (hk : 1 ≤ k) (hF : 0 < F) {E : ℝ³ → ℝ³} {f : ℝ³ → ℝ³ → ℝ}
    (hE : MemLp E (ENNReal.ofReal (k + 3)) (volume.restrict O))
    (hE_hls : (∫ x in O, ‖E x‖ ^ (k + 3)) ^ (1 / (k + 3)) ≤ C_hls * rho_s)
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v) (hf_le : ∀ x ∈ O, ∀ v, f x v ≤ F)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ k * f x v) volume)
    (hm_meas : AEStronglyMeasurable (fun x ↦ ∫ v : ℝ³, jb v ^ (k - 1) * f x v) (volume.restrict O))
    (hm_k_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ k * f x v) O volume) :
    ∫ x in O, ‖E x‖ * (∫ v : ℝ³, jb v ^ (k - 1) * f x v) ≤
      kineticInterpConst (k - 1) * C_hls * F ^ (1 / (k + 3)) * rho_s *
        (∫ x in O, ∫ v : ℝ³, jb v ^ k * f x v) ^ ((k + 2) / (k + 3)) :=
  ((integral_electric_mul_moment_pred_le hO hk hF hE hf_nonneg hf_le hf_int_v hm_meas
    hm_k_int).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_hls
      (mul_nonneg (kineticInterpConst_pos _).le (Real.rpow_nonneg hF.le _)))
    (Real.rpow_nonneg (setIntegral_nonneg hO fun x hx ↦ jb_moment_nonneg (hf_nonneg x hx))
      _))).trans_eq (by ring)

/-- **Weighted electric source Hölder estimate (`prop:kt-bootstrap-exponents`)**:
for $m > 2$, velocity and spatial Hölder inequalities give
$$\int_{\mathcal{O}} \|E(x)\| m_{m-2}(x)\,dx
  \le M_m^{\frac{m-2}{m}}
    \left(\int_{\mathcal{O}} \rho(x) \|E(x)\|^{m/2}\,dx\right)^{\frac{2}{m}}.$$ -/
theorem integral_electric_mul_moment_source_le {O : Set ℝ³} (hO : MeasurableSet O)
    {m : ℝ} (hm : 2 < m) {E : ℝ³ → ℝ³} {f : ℝ³ → ℝ³ → ℝ}
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ m * f x v) volume)
    (hEm_meas : AEStronglyMeasurable
      (fun x ↦ ‖E x‖ * ∫ v : ℝ³, jb v ^ (m - 2) * f x v) (volume.restrict O))
    (hm_m_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ m * f x v) O volume)
    (hρE_int : IntegrableOn (fun x ↦ (∫ v : ℝ³, f x v) * ‖E x‖ ^ (m / 2)) O volume) :
    ∫ x in O, ‖E x‖ * (∫ v : ℝ³, jb v ^ (m - 2) * f x v) ≤
      (∫ x in O, ∫ v : ℝ³, jb v ^ m * f x v) ^ ((m - 2) / m) *
        (∫ x in O, (∫ v : ℝ³, f x v) * ‖E x‖ ^ (m / 2)) ^ (2 / m) := by
  have hm_pos : 0 < m := by linarith
  have hpt : ∀ x ∈ O, ‖E x‖ * (∫ v : ℝ³, jb v ^ (m - 2) * f x v) ≤
      (∫ v : ℝ³, jb v ^ m * f x v) ^ ((m - 2) / m) *
        ((∫ v : ℝ³, f x v) * ‖E x‖ ^ (m / 2)) ^ (2 / m) := fun x hx ↦ by
    have hvel := vel_moment_holder_le (r := m - 2) (k := m) (by linarith) (by linarith)
      (hf_nonneg x hx) (hf_int_v x hx)
    rw [show m - (m - 2) = 2 by ring] at hvel
    refine (mul_le_mul_of_nonneg_left hvel (norm_nonneg _)).trans_eq ?_
    rw [Real.mul_rpow (integral_nonneg fun v ↦ hf_nonneg x hx v)
        (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _),
      show m / 2 * (2 / m) = 1 by field_simp [hm_pos.ne'], Real.rpow_one]; ring
  obtain ⟨hprod_int, hhold_x⟩ := integral_rpow_mul_rpow_le (div_pos zero_lt_two hm_pos)
    ((div_lt_one hm_pos).mpr hm)
    ((ae_restrict_mem hO).mono fun x hx ↦ jb_moment_nonneg (hf_nonneg x hx))
    ((ae_restrict_mem hO).mono fun x hx ↦
      mul_nonneg (integral_nonneg fun v ↦ hf_nonneg x hx v) (Real.rpow_nonneg (norm_nonneg _) _))
    hm_m_int hρE_int
  rw [show 1 - 2 / m = (m - 2) / m by field_simp [hm_pos.ne']] at hprod_int hhold_x
  exact (setIntegral_mono_on (hprod_int.mono' hEm_meas ((ae_restrict_mem hO).mono fun x hx ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (jb_moment_nonneg (hf_nonneg x hx)))]
    exact hpt x hx)) hprod_int hO hpt).trans hhold_x

/-- **Weighted electric source $L^2$--$L^m$ estimate (`prop:kt-bootstrap-exponents`)**:
applying Cauchy--Schwarz to $\int_{\mathcal{O}} \rho |E|^{m/2}\,dx$ yields
$$\int_{\mathcal{O}} \|E(x)\| m_{m-2}(x)\,dx
  \le M_m^{\frac{m-2}{m}} \|\rho\|_{L^2(\mathcal{O})}^{\frac{2}{m}} \|E\|_{L^m(\mathcal{O})}$$
for every $m > 2$ with $\rho \in L^2(\mathcal{O})$ and $E \in L^m(\mathcal{O})$. -/
theorem integral_electric_mul_moment_source_le_L2_Lm {O : Set ℝ³} (hO : MeasurableSet O)
    {m : ℝ} (hm : 2 < m) {E : ℝ³ → ℝ³} {f : ℝ³ → ℝ³ → ℝ}
    (hf_nonneg : ∀ x ∈ O, ∀ v, 0 ≤ f x v)
    (hf_int_v : ∀ x ∈ O, Integrable (fun v ↦ jb v ^ m * f x v) volume)
    (hEm_meas : AEStronglyMeasurable
      (fun x ↦ ‖E x‖ * ∫ v : ℝ³, jb v ^ (m - 2) * f x v) (volume.restrict O))
    (hm_m_int : IntegrableOn (fun x ↦ ∫ v : ℝ³, jb v ^ m * f x v) O volume)
    (hρ_L2 : MemLp (fun x ↦ ∫ v : ℝ³, f x v) 2 (volume.restrict O))
    (hE_Lm : MemLp E (ENNReal.ofReal m) (volume.restrict O)) :
    ∫ x in O, ‖E x‖ * (∫ v : ℝ³, jb v ^ (m - 2) * f x v) ≤
      (∫ x in O, ∫ v : ℝ³, jb v ^ m * f x v) ^ ((m - 2) / m) *
        ((∫ x in O, (∫ v : ℝ³, f x v) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ (2 / m) *
        (∫ x in O, ‖E x‖ ^ m) ^ (1 / m) := by
  have hm_pos : 0 < m := by linarith
  set ρ : ℝ³ → ℝ := fun x ↦ ∫ v : ℝ³, f x v
  have hρ_nn : ∀ᵐ x ∂(volume.restrict O), 0 ≤ ρ x :=
    (ae_restrict_mem hO).mono fun x hx ↦ integral_nonneg fun v ↦ hf_nonneg x hx v
  have hρ2_int : IntegrableOn (fun x ↦ ρ x ^ (2 : ℝ)) O volume := by
    have h := (integrable_norm_rpow_iff hρ_L2.aestronglyMeasurable
      (by positivity) (by simp)).mpr hρ_L2
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
    exact h.congr (hρ_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
  have hEm_int : IntegrableOn (fun x ↦ ‖E x‖ ^ m) O volume := by
    have h := (integrable_norm_rpow_iff hE_Lm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hm_pos).ne' ENNReal.ofReal_ne_top).mpr hE_Lm
    rwa [ENNReal.toReal_ofReal hm_pos.le] at h
  obtain ⟨hprod_int, hcs⟩ := integral_rpow_mul_rpow_le (a := (1 : ℝ) / 2)
    (by norm_num) (by norm_num) (hρ_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hρ2_int hEm_int
  have hprod_eq : (fun x ↦ (ρ x ^ (2 : ℝ)) ^ (1 - (1 : ℝ) / 2) * (‖E x‖ ^ m) ^ ((1 : ℝ) / 2))
      =ᵐ[volume.restrict O] (fun x ↦ ρ x * ‖E x‖ ^ (m / 2)) :=
    hρ_nn.mono fun x hx ↦ by
      dsimp only
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.rpow_mul hx,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one, mul_one_div]
  rw [integral_congr_ae hprod_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcs
  have hρE_nn : 0 ≤ ∫ x in O, ρ x * ‖E x‖ ^ (m / 2) :=
    integral_nonneg_of_ae (hρ_nn.mono fun _ hx ↦ mul_nonneg hx (Real.rpow_nonneg (norm_nonneg _) _))
  refine ((integral_electric_mul_moment_source_le hO hm hf_nonneg hf_int_v hEm_meas hm_m_int
    (hprod_int.congr hprod_eq)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hρE_nn hcs (div_pos zero_lt_two hm_pos).le)
    (Real.rpow_nonneg (setIntegral_nonneg hO fun x hx ↦ jb_moment_nonneg (hf_nonneg x hx))
      _))).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (integral_nonneg_of_ae (hρ_nn.mono fun _ hx ↦
      Real.rpow_nonneg hx _)) _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    show (1 : ℝ) / 2 * (2 / m) = 1 / m by field_simp [hm_pos.ne'], mul_assoc]

/-- **$L^2$--$L^6$ field interpolation (`prop:kt-bootstrap-exponents`)**:
for any $2 \le m \le 6$, setting $\theta = \frac{3(m - 2)}{2m} \in [0, 1]$,
$$\|E\|_{L^m(\mu)} \le \|E\|_{L^2(\mu)}^{1 - \theta} \|E\|_{L^6(\mu)}^\theta.$$ -/
theorem eLpNorm_field_le_L2_L6 {α ε : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace ε] [ContinuousENorm ε] {E : α → ε} {m : ℝ}
    (hm2 : 2 ≤ m) (hm6 : m ≤ 6) :
    eLpNorm E (ENNReal.ofReal m) μ ≤
      eLpNorm E 2 μ ^ (1 - 3 * (m - 2) / (2 * m)) *
        eLpNorm E 6 μ ^ (3 * (m - 2) / (2 * m)) := by
  have hm_pos : 0 < m := by linarith
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]
  exact eLpNorm_ofReal_interp (by norm_num) (by norm_num) hm_pos
    (div_nonneg (by linarith) (by positivity))
    ((div_le_one (by positivity)).mpr (by linarith)) (by field_simp [hm_pos.ne']; ring)

/-- **Space-time $L^\infty_t L^1_x \cap L^p_{t,x} \to L^1_t L^s_x$ interpolation
(`prop:kt-bootstrap-exponents`)**.

For $1 \le s < p$, $T \ge 0$, and a measurable density $\rho(t, x)$ satisfying
$\|\rho(t)\|_{L^1(\mu)} \le M_0$ on $[0, T]$ and $\int_0^T \|\rho(t)\|_{L^p(\mu)}^p\,dt < \infty$,
$$\int_0^T \|\rho(t)\|_{L^s(\mu)}\,dt
  \le M_0^{1 - \theta}\, T^{1 - \theta/p}
    \left(\int_0^T \|\rho(t)\|_{L^p(\mu)}^p\,dt\right)^{\theta / p},
  \qquad \theta = \frac{p(s - 1)}{s(p - 1)}.$$ -/
theorem setIntegral_eLpNorm_spaceTime_interp_le {α ε : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace ε] [ContinuousENorm ε]
    {ρ : ℝ → α → ε} {s p T M₀ : ℝ}
    (hs1 : 1 ≤ s) (hsp : s < p) (hT : 0 ≤ T) (hM₀ : 0 ≤ M₀)
    (hL1 : ∀ t ∈ Icc (0 : ℝ) T, (eLpNorm (ρ t) 1 μ).toReal ≤ M₀)
    (hL1_ne_top : ∀ t ∈ Icc (0 : ℝ) T, eLpNorm (ρ t) 1 μ ≠ ⊤)
    (hLp_ne_top : ∀ t ∈ Icc (0 : ℝ) T, eLpNorm (ρ t) (ENNReal.ofReal p) μ ≠ ⊤)
    (hLs_meas : AEStronglyMeasurable (fun t ↦ (eLpNorm (ρ t) (ENNReal.ofReal s) μ).toReal)
      (volume.restrict (Icc 0 T)))
    (hLp_int : IntegrableOn (fun t ↦ (eLpNorm (ρ t) (ENNReal.ofReal p) μ).toReal ^ p)
      (Icc 0 T) volume) :
    ∫ t in Icc (0 : ℝ) T, (eLpNorm (ρ t) (ENNReal.ofReal s) μ).toReal ≤
      M₀ ^ (1 - p * (s - 1) / (s * (p - 1))) * T ^ (1 - (s - 1) / (s * (p - 1))) *
        (∫ t in Icc (0 : ℝ) T, (eLpNorm (ρ t) (ENNReal.ofReal p) μ).toReal ^ p) ^
          ((s - 1) / (s * (p - 1))) := by
  have hs_pos : 0 < s := by linarith
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  set θ := p * (s - 1) / (s * (p - 1))
  set α_exp := (s - 1) / (s * (p - 1))
  have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg hp_pos.le (sub_nonneg.mpr hs1)) (by positivity)
  have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one (by positivity)]; nlinarith
  have hα1 : α_exp < 1 := by dsimp [α_exp]; rw [div_lt_one (by positivity)]; nlinarith
  have hpt : ∀ t ∈ Icc (0 : ℝ) T, (eLpNorm (ρ t) (ENNReal.ofReal s) μ).toReal ≤
      M₀ ^ (1 - θ) * ((eLpNorm (ρ t) (ENNReal.ofReal p) μ).toReal ^ p) ^ α_exp := fun t ht ↦ by
    have hlog := eLpNorm_ofReal_interp (f := ρ t) (μ := μ) zero_lt_one hp_pos hs_pos hθ0 hθ1.le
      (by dsimp [θ]; field_simp [hs_pos.ne', hp_pos.ne', hp1_pos.ne']; ring)
    rw [ENNReal.ofReal_one] at hlog
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ1.le) (hL1_ne_top t ht))
      (ENNReal.rpow_ne_top_of_nonneg hθ0 (hLp_ne_top t ht))) hlog
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal
    refine (hreal.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (hL1 t ht) (sub_nonneg.mpr hθ1.le))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))).trans_eq ?_
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, show p * α_exp = θ by dsimp [θ, α_exp]; ring]
  have hIcc_vol : (volume : Measure ℝ).real (Icc 0 T) = T := by
    rw [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT]
  have hIcc_ne_top : (volume : Measure ℝ) (Icc 0 T) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  rcases hs1.eq_or_lt with rfl | hs1_lt
  · have hLs_int : IntegrableOn (fun t ↦ (eLpNorm (ρ t) (ENNReal.ofReal 1) μ).toReal)
        (Icc 0 T) volume :=
      (integrableOn_const (C := M₀) hIcc_ne_top).mono' hLs_meas
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; simpa [θ, α_exp] using hpt t ht)
    refine ((setIntegral_mono_on hLs_int (integrableOn_const (C := M₀) hIcc_ne_top)
      measurableSet_Icc fun t ht ↦ by simpa [θ, α_exp] using hpt t ht).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, hIcc_vol])).trans_eq (by simp [θ, α_exp, mul_comm])
  · obtain ⟨hprod_int, hhold_t⟩ := integral_rpow_mul_rpow_le
      (div_pos (sub_pos.mpr hs1_lt) (by positivity)) hα1
      (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (integrableOn_const (C := (1 : ℝ)) hIcc_ne_top) hLp_int
    have h1_val : (∫ _ in Icc (0 : ℝ) T, (1 : ℝ)) = T := by
      rw [setIntegral_const, smul_eq_mul, mul_one, hIcc_vol]
    simp only [Real.one_rpow, one_mul, h1_val] at hprod_int hhold_t
    have hLs_int : IntegrableOn (fun t ↦ (eLpNorm (ρ t) (ENNReal.ofReal s) μ).toReal)
        (Icc 0 T) volume :=
      (hprod_int.const_mul (M₀ ^ (1 - θ))).mono' hLs_meas ((ae_restrict_mem measurableSet_Icc).mono
        fun t ht ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hpt t ht)
    exact ((setIntegral_mono_on hLs_int (hprod_int.const_mul _) measurableSet_Icc hpt).trans_eq
      (integral_const_mul _ _)).trans ((mul_le_mul_of_nonneg_left hhold_t
        (Real.rpow_nonneg hM₀ _)).trans_eq (by ring))

end HolderAndSpaceTime

/-! ### 5. Non-vacuity and scaling-sharpness witnesses -/

section Witnesses

private lemma integrableOn_jb_rpow_ball (v₀ : ℝ³) (s : ℝ) :
    IntegrableOn (fun v : ℝ³ ↦ jb v ^ s) (ball v₀ 1) volume :=
  ((TauCeti.PDE.continuous_japaneseBracket_rpow s).continuousOn.integrableOn_compact
    (isCompact_closedBall v₀ 1)).mono_set ball_subset_closedBall

/-- **Non-vacuity witness for kinetic interpolation**: the indicator of the unit ball
$\mathbf{1}_{B_1(0) \times B_1(0)}$ on $\mathbb{R}^3 \times \mathbb{R}^3$ satisfies all
hypotheses of `spatial_kinetic_interpolation` with $F = 1$ and has strictly positive moments
of every order $r \ge 0$. -/
theorem unitBall_kinetic_interpolation_witness {r k : ℝ} (hr : 0 ≤ r) (hrk : r < k) :
    let O : Set ℝ³ := ball 0 1
    let f : ℝ³ → ℝ³ → ℝ := fun x v ↦
      (O.indicator (fun _ ↦ (1 : ℝ)) x) * ((ball (0 : ℝ³) 1).indicator (fun _ ↦ (1 : ℝ)) v)
    MeasurableSet O ∧ (∀ x ∈ O, ∀ v, 0 ≤ f x v) ∧ (∀ x ∈ O, ∀ v, f x v ≤ 1) ∧
    (∀ x ∈ O, Integrable (fun v ↦ jb v ^ k * f x v) volume) ∧
    (0 < ∫ x in O, (∫ v : ℝ³, jb v ^ r * f x v) ^ ((k + 3) / (r + 3))) ∧
    (0 < ∫ x in O, ∫ v : ℝ³, jb v ^ k * f x v) := by
  intro O f
  have hball_pos : 0 < (volume : Measure ℝ³).real (ball 0 1) := by
    rw [volume_real_ball_fin_three_one]; positivity
  have hfn_eq : ∀ s : ℝ, ∀ x ∈ O, (fun v : ℝ³ ↦ jb v ^ s * f x v) =
      (ball (0 : ℝ³) 1).indicator (fun v ↦ jb v ^ s) := fun s x hx ↦ by
    ext v; by_cases hv : v ∈ ball (0 : ℝ³) 1 <;> simp [f, hx, hv]
  have hball_int_pos : ∀ s : ℝ, 0 ≤ s → 0 < ∫ v in ball (0 : ℝ³) 1, jb v ^ s := fun s hs ↦
    hball_pos.trans_le <| (by rw [setIntegral_const, smul_eq_mul, mul_one] :
      (volume : Measure ℝ³).real (ball 0 1) = ∫ _ in ball (0 : ℝ³) 1, (1 : ℝ)).trans_le
      (setIntegral_mono_on (integrableOn_const (volume_ball_fin_three_ne_top 0 1))
        (integrableOn_jb_rpow_ball 0 s) measurableSet_ball
        fun v _ ↦ Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket v) hs)
  refine ⟨measurableSet_ball,
    fun x _ v ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) v),
    fun x hx v ↦ by by_cases hv : v ∈ ball (0 : ℝ³) 1 <;> simp [f, hx, hv],
    fun x hx ↦ by
      rw [hfn_eq k x hx, integrable_indicator_iff measurableSet_ball]
      exact integrableOn_jb_rpow_ball 0 k, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_ball (fun x hx ↦ by
        rw [hfn_eq r x hx, integral_indicator measurableSet_ball]),
      setIntegral_const, smul_eq_mul]
    exact mul_pos hball_pos (Real.rpow_pos_of_pos (hball_int_pos r hr) _)
  · rw [setIntegral_congr_fun measurableSet_ball (fun x hx ↦ by
        rw [hfn_eq k x hx, integral_indicator measurableSet_ball]),
      setIntegral_const, smul_eq_mul]
    exact mul_pos hball_pos (hball_int_pos k (hr.trans hrk.le))

/-- **Exact exponent saturation along expanding balls**: for $g_R = F \mathbf{1}_{B_R(0)}$ with
$F > 0$, $R > 0$, and $0 \le r < k$, the homogeneous $r$th moment equals an explicit positive
constant times $F^{(k-r)/(k+3)} M_k(g_R)^{(r+3)/(k+3)}$ independently of $F$ and $R$. -/
theorem ball_homogeneous_moment_scaling {r k F R : ℝ} (hr : 0 ≤ r) (hrk : r < k)
    (hF : 0 < F) (hR : 0 < R) :
    let g : ℝ³ → ℝ := (ball (0 : ℝ³) R).indicator (fun _ ↦ F)
    ∫ v : ℝ³, ‖v‖ ^ r * g v =
      (4 * Real.pi / (r + 3)) * ((k + 3) / (4 * Real.pi)) ^ ((r + 3) / (k + 3)) *
        F ^ ((k - r) / (k + 3)) * (∫ v : ℝ³, ‖v‖ ^ k * g v) ^ ((r + 3) / (k + 3)) := by
  intro g
  have hk3 : 0 < k + 3 := by linarith
  have heval : ∀ s : ℝ, -3 < s →
      ∫ v : ℝ³, ‖v‖ ^ s * g v = (4 * Real.pi / (s + 3)) * F * R ^ (s + 3) := fun s hs ↦ by
    have heq : (fun v : ℝ³ ↦ ‖v‖ ^ s * g v) =
        (ball (0 : ℝ³) R).indicator (fun v ↦ ‖v‖ ^ s * F) := by
      ext v; by_cases hv : v ∈ ball (0 : ℝ³) R <;> simp [g, hv]
    have hs' : -(Module.finrank ℝ ℝ³ : ℝ) < s := by
      rw [finrank_euclideanSpace_fin]; norm_num; linarith
    rw [heq, integral_indicator measurableSet_ball, integral_mul_const,
      TauCeti.integral_norm_rpow_ball hs' hR.le, finrank_euclideanSpace_fin,
      volume_real_ball_fin_three_one, Nat.cast_ofNat, show (3 : ℝ) + s = s + 3 by ring]; ring
  rw [heval r (by linarith), heval k (by linarith)]
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hcoeff : 0 < 4 * Real.pi / (k + 3) := div_pos h4pi hk3
  rw [Real.mul_rpow (mul_nonneg hcoeff.le hF.le) (Real.rpow_nonneg hR.le _),
    Real.mul_rpow hcoeff.le hF.le, ← Real.rpow_mul hR.le, mul_div_cancel₀ (r + 3) hk3.ne']
  have hinv : ((k + 3) / (4 * Real.pi)) ^ ((r + 3) / (k + 3)) *
      (4 * Real.pi / (k + 3)) ^ ((r + 3) / (k + 3)) = 1 := by
    rw [← Real.mul_rpow (div_pos hk3 h4pi).le hcoeff.le,
      show (k + 3) / (4 * Real.pi) * (4 * Real.pi / (k + 3)) = 1 by field_simp [hk3.ne', h4pi.ne'],
      Real.one_rpow]
  have hFp : F ^ ((k - r) / (k + 3)) * F ^ ((r + 3) / (k + 3)) = F := by
    rw [← Real.rpow_add hF,
      show (k - r) / (k + 3) + (r + 3) / (k + 3) = 1 by field_simp [hk3.ne']; ring, Real.rpow_one]
  calc 4 * Real.pi / (r + 3) * F * R ^ (r + 3)
      = (4 * Real.pi / (r + 3)) * (((k + 3) / (4 * Real.pi)) ^ ((r + 3) / (k + 3)) *
          (4 * Real.pi / (k + 3)) ^ ((r + 3) / (k + 3))) *
          (F ^ ((k - r) / (k + 3)) * F ^ ((r + 3) / (k + 3))) * R ^ (r + 3) := by
        rw [hinv, hFp, mul_one]
    _ = _ := by ring

/-- **Sharpness witness for $r < k$**: no uniform constant $C$ bounds the $r$th velocity moment
in terms of $M_k^{(r+3)/(k+3)}$ when $0 \le k < r$. -/
theorem not_kinetic_interpolation_of_lt {r k : ℝ} (hk : 0 ≤ k) (hkr : k < r) :
    ¬ ∃ C : ℝ, ∀ g : ℝ³ → ℝ, (∀ v, 0 ≤ g v) → (∀ v, g v ≤ 1) →
      Integrable (fun v ↦ jb v ^ k * g v) volume →
      ∫ v : ℝ³, jb v ^ r * g v ≤ C * (∫ v : ℝ³, jb v ^ k * g v) ^ ((r + 3) / (k + 3)) := by
  rintro ⟨C, hC⟩
  have hk3 : 0 < k + 3 := by linarith
  have hr3 : 0 < r + 3 := by linarith
  have hα_pos : 0 < 3 * (r - k) / (k + 3) := div_pos (by linarith) hk3
  set V := (volume : Measure ℝ³).real (ball 0 1)
  have hV_pos : 0 < V := by
    rw [show V = 4 / 3 * Real.pi from volume_real_ball_fin_three_one]; positivity
  set K_bound := max C 1 * (2 ^ k * V) ^ ((r + 3) / (k + 3)) / V
  have hK_pos : 0 < K_bound := div_pos
    (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
      (Real.rpow_pos_of_pos (by positivity) _)) hV_pos
  set R := max 3 ((K_bound + 1) ^ ((k + 3) / (3 * (r - k))))
  have hR3 : 3 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_large : K_bound < R ^ (3 * (r - k) / (k + 3)) := by
    have hle : (K_bound + 1) ^ ((k + 3) / (3 * (r - k))) ≤ R := le_max_right _ _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hle hα_pos.le
    rw [← Real.rpow_mul (by linarith),
      show (k + 3) / (3 * (r - k)) * (3 * (r - k) / (k + 3)) = 1 by
        field_simp [hk3.ne', (sub_pos.mpr hkr).ne'], Real.rpow_one] at hpow
    linarith
  let v₀ : ℝ³ := (R + 1) • EuclideanSpace.single (0 : Fin 3) 1
  have hv₀_norm : ‖v₀‖ = R + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]; simp
  let g : ℝ³ → ℝ := (ball v₀ 1).indicator (fun _ ↦ 1)
  have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) v
  have hg_le : ∀ v, g v ≤ 1 := fun v ↦ by by_cases hv : v ∈ ball v₀ 1 <;> simp [g, hv]
  have hball_eq : ∀ s : ℝ,
      (fun v : ℝ³ ↦ jb v ^ s * g v) = (ball v₀ 1).indicator (fun v ↦ jb v ^ s) :=
    fun s ↦ by ext v; by_cases hv : v ∈ ball v₀ 1 <;> simp [g, hv]
  have hint_k : Integrable (fun v ↦ jb v ^ k * g v) volume := by
    rw [hball_eq k, integrable_indicator_iff measurableSet_ball]
    exact integrableOn_jb_rpow_ball v₀ k
  have hball_vol : (volume : Measure ℝ³).real (ball v₀ 1) = V := by
    rw [measureReal_def, Measure.addHaar_ball_center volume v₀ 1]; rfl
  have hMr_ge : V * R ^ r ≤ ∫ v : ℝ³, jb v ^ r * g v := by
    rw [hball_eq r, integral_indicator measurableSet_ball]
    refine (by rw [setIntegral_const, smul_eq_mul, hball_vol] :
      V * R ^ r = ∫ _ in ball v₀ 1, R ^ r).trans_le (setIntegral_mono_on
      (integrableOn_const (volume_ball_fin_three_ne_top v₀ 1)) (integrableOn_jb_rpow_ball v₀ r)
      measurableSet_ball fun v hv ↦ ?_)
    have hdist : ‖v - v₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hv
    have htri := norm_sub_norm_le v₀ v
    rw [norm_sub_rev, hv₀_norm] at htri
    exact Real.rpow_le_rpow hR_pos.le
      ((by linarith : R ≤ ‖v‖).trans (TauCeti.PDE.norm_le_japaneseBracket v)) (hk.trans hkr.le)
  have hMk_le : ∫ v : ℝ³, jb v ^ k * g v ≤ (2 ^ k * V) * R ^ k := by
    rw [hball_eq k, integral_indicator measurableSet_ball]
    refine (setIntegral_mono_on (integrableOn_jb_rpow_ball v₀ k)
      (integrableOn_const (C := (2 * R) ^ k) (volume_ball_fin_three_ne_top v₀ 1))
      measurableSet_ball fun v hv ↦ ?_).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, hball_vol, Real.mul_rpow zero_le_two hR_pos.le]; ring)
    have hdist : ‖v - v₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hv
    have hv_le : ‖v‖ ≤ R + 2 := by
      have : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by simpa using norm_add_le (v - v₀) v₀
      linarith
    have hjb_le : jb v ≤ 2 * R := by
      rw [TauCeti.PDE.japaneseBracket_apply, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * R)]
      exact Real.sqrt_le_sqrt (by
        have := sq_le_sq' (by linarith [norm_nonneg v]) hv_le; nlinarith)
    exact Real.rpow_le_rpow (TauCeti.PDE.japaneseBracket_nonneg v) hjb_le hk
  have hC_le : C * (∫ v : ℝ³, jb v ^ k * g v) ^ ((r + 3) / (k + 3)) ≤
      V * K_bound * R ^ (k * ((r + 3) / (k + 3))) := by
    refine ((mul_le_mul_of_nonneg_right (le_max_left C 1)
      (Real.rpow_nonneg (jb_moment_nonneg hg_nn) _)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (jb_moment_nonneg hg_nn) hMk_le (div_pos hr3 hk3).le)
        (le_trans zero_le_one (le_max_right C 1)))).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR_pos.le k), ← Real.rpow_mul hR_pos.le]
    dsimp [K_bound]; field_simp [hV_pos.ne']
  have hineq := hMr_ge.trans ((hC g hg_nn hg_le hint_k).trans hC_le)
  have hR_split : R ^ r = R ^ (3 * (r - k) / (k + 3)) * R ^ (k * ((r + 3) / (k + 3))) := by
    rw [← Real.rpow_add hR_pos]; congr 1; field_simp [hk3.ne']; ring
  exact not_lt_of_ge (le_of_mul_le_mul_right
    (by rw [show V * R ^ r = R ^ (3 * (r - k) / (k + 3)) *
          (V * R ^ (k * ((r + 3) / (k + 3)))) by rw [hR_split]; ring] at hineq
        exact hineq.trans_eq (by ring))
    (mul_pos hV_pos (Real.rpow_pos_of_pos hR_pos _))) hR_large

end Witnesses

end KineticTransport
