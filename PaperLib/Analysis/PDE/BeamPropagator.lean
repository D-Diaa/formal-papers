module

public import PaperLib.Analysis.PDE.FourthOrderBeam

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Fourth-Order Pinned Beam Propagators and Duhamel Mild-Weak Theory

This module develops the cosine and sine propagator operators, contraction bounds, strong
continuity, linear evolution time differentiation, Duhamel mild integral theory, modal
weak-mild equivalence, and standing-wave energy conservation and non-vacuity witnesses for the
fourth-order pinned Euler–Bernoulli beam equation
$\partial_{tt} v + A \, \partial_\alpha^4 v = F$ on $(-1, 1)$ with values in $\mathbb{R}^d$
under standard Lean axioms.

## Main declarations

* Propagators, initial values, contraction bounds, and strong continuity:
  `PinnedBeam.beamModeCoeffCLM`, `PinnedBeam.beamCosOp`, `PinnedBeam.beamCosL2Op`,
  `PinnedBeam.beamSinVelocityOp`, `PinnedBeam.beamSinOp`,
  `PinnedBeam.beamCosOp_zero`, `PinnedBeam.beamCosL2Op_zero`, `PinnedBeam.beamSinOp_zero`,
  `PinnedBeam.beamSinVelocityOp_zero`, `PinnedBeam.opNorm_beamCosOp_le`,
  `PinnedBeam.norm_beamCosOp_le`, `PinnedBeam.opNorm_beamCosL2Op_le`,
  `PinnedBeam.norm_beamCosL2Op_le`, `PinnedBeam.opNorm_beamSinVelocityOp_le`,
  `PinnedBeam.norm_beamSinVelocityOp_le`, `PinnedBeam.opNorm_beamSinOp_le`,
  `PinnedBeam.norm_beamSinOp_le`, `PinnedBeam.continuous_beamCosOp`,
  `PinnedBeam.continuous_beamCosL2Op`, `PinnedBeam.continuous_beamSinVelocityOp`,
  `PinnedBeam.continuous_beamSinOp`, `PinnedBeam.continuous_beamCosOp_uncurry`,
  `PinnedBeam.continuous_beamCosL2Op_uncurry`,
  `PinnedBeam.continuous_beamSinVelocityOp_uncurry`,
  `PinnedBeam.continuous_beamSinOp_uncurry`.
* Linear evolution and Duhamel mild theory:
  `PinnedBeam.beamLinearSol`, `PinnedBeam.beamLinearSol_def`, `PinnedBeam.beamLinearVel`,
  `PinnedBeam.beamLinearVel_def`, `PinnedBeam.continuous_beamLinearSol`,
  `PinnedBeam.continuous_beamLinearVel`, `PinnedBeam.beamLinearSol_zero`,
  `PinnedBeam.beamLinearVel_zero`, `PinnedBeam.hasDerivAt_beamLinearSol_toL2`,
  `PinnedBeam.beamDuhamelIntegral`, `PinnedBeam.beamDuhamelIntegral_def`,
  `PinnedBeam.beamDuhamelVelIntegral`, `PinnedBeam.beamDuhamelVelIntegral_def`,
  `PinnedBeam.beamDuhamelIntegral_zero`, `PinnedBeam.beamDuhamelVelIntegral_zero`,
  `PinnedBeam.continuousOn_beamDuhamelIntegral`,
  `PinnedBeam.continuousOn_beamDuhamelVelIntegral`,
  `PinnedBeam.norm_beamDuhamelIntegral_le`, `PinnedBeam.norm_beamDuhamelVelIntegral_le`.
* Modal weak-mild equivalence and standing-wave witnesses:
  `PinnedBeam.beamMildSol`, `PinnedBeam.beamMildSol_def`, `PinnedBeam.beamMildVel`,
  `PinnedBeam.beamMildVel_def`, `PinnedBeam.beamMildSol_zero`, `PinnedBeam.beamMildVel_zero`,
  `PinnedBeam.continuousOn_beamMildSol`, `PinnedBeam.continuousOn_beamMildVel`,
  `PinnedBeam.hasDerivWithinAt_beamMildSol_toL2`,
  `PinnedBeam.hasDerivWithinAt_beamModeCoeff_beamMildSol`,
  `PinnedBeam.beamModeCoeff_beamMildSol_contDiffOn`, `PinnedBeam.beamModeCoeff_beamMildSol_ode`,
  `PinnedBeam.eq_beamMildSol_of_modal_weak`, `PinnedBeam.beamCosOp_energyMode`,
  `PinnedBeam.beamSinVelocityOp_energyMode`, `PinnedBeam.energy_conservation_beamCosOp`,
  `PinnedBeam.energy_conservation_beamLinearSol`, `PinnedBeam.standingWave_not_constant`.
-/

public section

noncomputable section

namespace PinnedBeam

open Filter InnerProductSpace _root_.MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### Section 1: Diagonal `ℓ²` Multipliers and Cosine/Sine Beam Propagators -/

section Propagators

private abbrev BeamSeq (d : ℕ) : Type :=
  lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin d)) 2

private lemma summable_beamSeq {d : ℕ} (y : BeamSeq d) :
    Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
  simpa using (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)

private lemma norm_sq_beamSeq {d : ℕ} (y : BeamSeq d) :
    ‖y‖ ^ 2 = ∑' n : ℕ, ‖y n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) y
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private def beamL2LpEquiv (d : ℕ) : BeamL2Space d ≃ₗᵢ[ℝ] BeamSeq d :=
  let toFun : BeamL2Space d →ₗ[ℝ] BeamSeq d :=
    { toFun := fun w ↦ ⟨beamModeCoeff d w, memℓp_gen (by
        simpa using summable_norm_sq_beamModeCoeff d w)⟩
      map_add' := fun w₁ w₂ ↦ by
        apply lp.ext; funext n; exact beamModeCoeff_add d w₁ w₂ n
      map_smul' := fun c w ↦ by
        apply lp.ext; funext n; exact beamModeCoeff_smul d c w n }
  let invFun : BeamSeq d → BeamL2Space d := fun y ↦
    beamL2OfModeSeq y (summable_beamSeq y)
  { toLinearEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun w ↦ by
          apply beamModeCoeff_injective d; funext n
          simp [toFun, invFun]
        right_inv := fun y ↦ by
          apply lp.ext; funext n
          simp [toFun, invFun]
        map_add' := toFun.map_add'
        map_smul' := toFun.map_smul' }
    norm_map' := fun w ↦ by
      have hsq : ‖toFun w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [norm_sq_beamSeq, ← tsum_norm_sq_beamModeCoeff d w]
        rfl
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma beamL2LpEquiv_apply (d : ℕ) (w : BeamL2Space d) (n : ℕ) :
    beamL2LpEquiv d w n = beamModeCoeff d w n := by rfl

private lemma beamModeCoeff_beamL2LpEquiv_symm (d : ℕ) (y : BeamSeq d) (n : ℕ) :
    beamModeCoeff d ((beamL2LpEquiv d).symm y) n = y n := by
  have h := congrArg (fun z : BeamSeq d ↦ z n) ((beamL2LpEquiv d).apply_symm_apply y)
  simpa only [beamL2LpEquiv_apply] using h

private lemma beamModeCoeff_lpEquiv_symm {A : ℝ} (hA : 0 < A) (d : ℕ) (y : BeamSeq d) (n : ℕ) :
    beamModeCoeff d ((PinnedBeamEnergy.lpEquiv hA d).symm y).toL2 n =
      (beamFreq A n)⁻¹ • y n := by
  have h := congrArg (fun z : BeamSeq d ↦ z n)
    ((PinnedBeamEnergy.lpEquiv hA d).apply_symm_apply y)
  simp only [PinnedBeamEnergy.lpEquiv_apply] at h
  calc beamModeCoeff d ((PinnedBeamEnergy.lpEquiv hA d).symm y).toL2 n
      = (beamFreq A n)⁻¹ • (beamFreq A n •
          beamModeCoeff d ((PinnedBeamEnergy.lpEquiv hA d).symm y).toL2 n) := by
        rw [smul_smul, inv_mul_cancel₀ (beamFreq_pos hA n).ne', one_smul]
    _ = (beamFreq A n)⁻¹ • y n := by rw [h]

private def lpDiagLM (d : ℕ) (m : ℕ → ℝ) {C : ℝ} (hm : ∀ n, |m n| ≤ C) :
    BeamSeq d →ₗ[ℝ] BeamSeq d where
  toFun y := ⟨fun n ↦ m n • y n, memℓp_gen (by
    refine ((summable_beamSeq y).mul_left (|C| ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) ((hm n).trans (le_abs_self C)) 2) (sq_nonneg _))⟩
  map_add' y₁ y₂ := by
    apply lp.ext; funext n; change m n • (y₁ n + y₂ n) = m n • y₁ n + m n • y₂ n; rw [smul_add]
  map_smul' c y := by
    apply lp.ext; funext n; change m n • (c • y n) = c • (m n • y n)
    rw [smul_smul, mul_comm, ← smul_smul]

private def lpDiagCLM (d : ℕ) (m : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ n, |m n| ≤ C) :
    BeamSeq d →L[ℝ] BeamSeq d :=
  LinearMap.mkContinuous (lpDiagLM d m hm) C fun y ↦ by
    have hsq : ‖lpDiagLM d m hm y‖ ^ 2 ≤ (C * ‖y‖) ^ 2 := by
      rw [norm_sq_beamSeq, mul_pow, norm_sq_beamSeq, ← tsum_mul_left]
      have hsum1 : Summable (fun n : ℕ ↦ ‖lpDiagLM d m hm y n‖ ^ 2) :=
        summable_beamSeq (lpDiagLM d m hm y)
      refine hsum1.tsum_le_tsum (fun n ↦ ?_) ((summable_beamSeq y).mul_left (C ^ 2))
      change ‖m n • y n‖ ^ 2 ≤ C ^ 2 * ‖y n‖ ^ 2
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm n) 2) (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hC (norm_nonneg y)) hsq

private lemma lpDiagCLM_apply (d : ℕ) (m : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ n, |m n| ≤ C) (y : BeamSeq d) (n : ℕ) :
    lpDiagCLM d m hC hm y n = m n • y n := by rfl

private lemma norm_lpDiagCLM_le (d : ℕ) (m : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ n, |m n| ≤ C) :
    ‖lpDiagCLM d m hC hm‖ ≤ C :=
  LinearMap.mkContinuous_norm_le (lpDiagLM d m hm) hC _

private lemma continuous_lpDiagCLM_apply (d : ℕ) (m : ℝ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ t n, |m t n| ≤ C) (hcont : ∀ n, Continuous (fun t ↦ m t n)) (y : BeamSeq d) :
    Continuous (fun t ↦ lpDiagCLM d (m t) hC (hm t) y) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have htsum : Tendsto (fun t ↦
      ∑' n : ℕ, ‖(m t n - m t₀ n) • y n‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑' _n : ℕ, (0 : ℝ) := tsum_zero.symm
    rw [hzero]
    refine tendsto_tsum_of_dominated_convergence
      ((summable_beamSeq y).mul_left ((2 * C) ^ 2)) (fun n ↦ ?_) ?_
    · have hc : Continuous (fun t ↦ ‖(m t n - m t₀ n) • y n‖ ^ 2) := by
        have h1 : Continuous (fun t ↦ (m t n - m t₀ n) • y n) :=
          ((hcont n).sub continuous_const).smul continuous_const
        exact (continuous_norm.comp h1).pow 2
      have h0 : ‖(m t₀ n - m t₀ n) • y n‖ ^ 2 = 0 := by simp
      simpa only [h0] using (hc.continuousAt (x := t₀)).tendsto
    · refine Eventually.of_forall fun t n ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
      have hdiff : |m t n - m t₀ n| ≤ 2 * C := by
        calc |m t n - m t₀ n|
            ≤ |m t n| + |m t₀ n| := abs_sub _ _
          _ ≤ C + C := add_le_add (hm t n) (hm t₀ n)
          _ = 2 * C := by ring
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (sq_nonneg _)
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp htsum)
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t ↦ ?_
  have hsq : ‖lpDiagCLM d (m t) hC (hm t) y - lpDiagCLM d (m t₀) hC (hm t₀) y‖ ^ 2 =
      ∑' n : ℕ, ‖(m t n - m t₀ n) • y n‖ ^ 2 := by
    rw [norm_sq_beamSeq]
    exact tsum_congr fun n ↦ by
      change ‖m t n • y n - m t₀ n • y n‖ ^ 2 = _
      rw [← sub_smul]
  rw [Function.comp_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Continuous linear map extracting the `n`-th vector Dirichlet sine coefficient on
`BeamL2Space d`. -/
def beamModeCoeffCLM (d : ℕ) (n : ℕ) : BeamL2Space d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ beamModeCoeff d w n
      map_add' := fun w₁ w₂ ↦ beamModeCoeff_add d w₁ w₂ n
      map_smul' := fun c w ↦ beamModeCoeff_smul d c w n }
    1 (fun w ↦ by simpa using norm_beamModeCoeff_le d w n)

@[simp, grind =]
theorem beamModeCoeffCLM_apply (d : ℕ) (n : ℕ) (w : BeamL2Space d) :
    beamModeCoeffCLM d n w = beamModeCoeff d w n := by rfl

/-- Cosine propagator `C(t) = cos(t L^{1/2})` on `PinnedBeamEnergy A d` for the fourth-order
pinned beam equation `∂_{tt} v + A ∂_α^4 v = 0` on `(-1, 1)` (totalized to `0` when `¬ 0 < A`). -/
def beamCosOp (A : ℝ) (d : ℕ) (t : ℝ) : PinnedBeamEnergy A d →L[ℝ] PinnedBeamEnergy A d :=
  if hA : 0 < A then
    ((PinnedBeamEnergy.lpEquiv hA d).symm.toContinuousLinearEquiv :
        BeamSeq d →L[ℝ] PinnedBeamEnergy A d).comp
      ((lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
          (fun _ ↦ Real.abs_cos_le_one _)).comp
        ((PinnedBeamEnergy.lpEquiv hA d).toContinuousLinearEquiv :
          PinnedBeamEnergy A d →L[ℝ] BeamSeq d))
  else 0

/-- Cosine propagator `C_{L²}(t) = cos(t L^{1/2})` on `BeamL2Space d`. -/
def beamCosL2Op (A : ℝ) (d : ℕ) (t : ℝ) : BeamL2Space d →L[ℝ] BeamL2Space d :=
  ((beamL2LpEquiv d).symm.toContinuousLinearEquiv : BeamSeq d →L[ℝ] BeamL2Space d).comp
    ((lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
        (fun _ ↦ Real.abs_cos_le_one _)).comp
      ((beamL2LpEquiv d).toContinuousLinearEquiv : BeamL2Space d →L[ℝ] BeamSeq d))

/-- Velocity propagator `-L^{1/2} sin(t L^{1/2}) : PinnedBeamEnergy A d →L[ℝ] BeamL2Space d`
representing `∂_t C(t)` (totalized to `0` when `¬ 0 < A`). -/
def beamSinVelocityOp (A : ℝ) (d : ℕ) (t : ℝ) : PinnedBeamEnergy A d →L[ℝ] BeamL2Space d :=
  if hA : 0 < A then
    ((beamL2LpEquiv d).symm.toContinuousLinearEquiv : BeamSeq d →L[ℝ] BeamL2Space d).comp
      ((lpDiagCLM d (fun n ↦ -Real.sin (t * beamFreq A n)) zero_le_one
          (fun _ ↦ by rw [abs_neg]; exact Real.abs_sin_le_one _)).comp
        ((PinnedBeamEnergy.lpEquiv hA d).toContinuousLinearEquiv :
          PinnedBeamEnergy A d →L[ℝ] BeamSeq d))
  else 0

/-- Sine propagator `S(t) = L^{-1/2} sin(t L^{1/2}) : BeamL2Space d →L[ℝ] PinnedBeamEnergy A d`
for `0 < A` (totalized to `0` when `¬ 0 < A`). -/
def beamSinOp (A : ℝ) (d : ℕ) (t : ℝ) : BeamL2Space d →L[ℝ] PinnedBeamEnergy A d :=
  if hA : 0 < A then
    ((PinnedBeamEnergy.lpEquiv hA d).symm.toContinuousLinearEquiv :
        BeamSeq d →L[ℝ] PinnedBeamEnergy A d).comp
      ((lpDiagCLM d (fun n ↦ Real.sin (t * beamFreq A n)) zero_le_one
          (fun _ ↦ Real.abs_sin_le_one _)).comp
        ((beamL2LpEquiv d).toContinuousLinearEquiv : BeamL2Space d →L[ℝ] BeamSeq d))
  else 0

@[simp, grind =]
theorem beamModeCoeff_beamCosOp (A : ℝ) (d : ℕ) (t : ℝ) (v : PinnedBeamEnergy A d) (n : ℕ) :
    beamModeCoeff d (beamCosOp A d t v).toL2 n =
      Real.cos (t * beamFreq A n) • beamModeCoeff d v.toL2 n := by
  rw [beamCosOp]
  split_ifs with hA
  · simp only [ContinuousLinearMap.comp_apply]
    change beamModeCoeff d ((PinnedBeamEnergy.lpEquiv hA d).symm _).toL2 n = _
    rw [beamModeCoeff_lpEquiv_symm hA, lpDiagCLM_apply]
    change (beamFreq A n)⁻¹ • (Real.cos (t * beamFreq A n) •
      (PinnedBeamEnergy.lpEquiv hA d v n)) = _
    rw [PinnedBeamEnergy.lpEquiv_apply, smul_smul, smul_smul,
      mul_assoc (beamFreq A n)⁻¹ (Real.cos (t * beamFreq A n)) (beamFreq A n),
      mul_comm (Real.cos (t * beamFreq A n)) (beamFreq A n),
      ← mul_assoc (beamFreq A n)⁻¹ (beamFreq A n) (Real.cos (t * beamFreq A n)),
      inv_mul_cancel₀ (beamFreq_pos hA n).ne', one_mul]
  · simp [v.eq_zero_of_nonpos (le_of_not_gt hA)]

@[simp, grind =]
theorem beamModeCoeff_beamCosL2Op (A : ℝ) (d : ℕ) (t : ℝ) (w : BeamL2Space d) (n : ℕ) :
    beamModeCoeff d (beamCosL2Op A d t w) n =
      Real.cos (t * beamFreq A n) • beamModeCoeff d w n := by
  rw [beamCosL2Op]
  simp only [ContinuousLinearMap.comp_apply]
  change beamModeCoeff d ((beamL2LpEquiv d).symm _) n = _
  rw [beamModeCoeff_beamL2LpEquiv_symm, lpDiagCLM_apply]
  change Real.cos (t * beamFreq A n) • (beamL2LpEquiv d w n) = _
  rw [beamL2LpEquiv_apply]

@[simp, grind =]
theorem beamModeCoeff_beamSinVelocityOp (A : ℝ) (d : ℕ) (t : ℝ)
    (v : PinnedBeamEnergy A d) (n : ℕ) :
    beamModeCoeff d (beamSinVelocityOp A d t v) n =
      (-beamFreq A n * Real.sin (t * beamFreq A n)) • beamModeCoeff d v.toL2 n := by
  rw [beamSinVelocityOp]
  split_ifs with hA
  · simp only [ContinuousLinearMap.comp_apply]
    change beamModeCoeff d ((beamL2LpEquiv d).symm _) n = _
    rw [beamModeCoeff_beamL2LpEquiv_symm, lpDiagCLM_apply]
    change (-Real.sin (t * beamFreq A n)) • (PinnedBeamEnergy.lpEquiv hA d v n) = _
    rw [PinnedBeamEnergy.lpEquiv_apply, smul_smul]
    congr 1; ring
  · simp [v.eq_zero_of_nonpos (le_of_not_gt hA)]

@[simp, grind =]
theorem beamModeCoeff_beamSinOp (A : ℝ) (d : ℕ) (t : ℝ) (w : BeamL2Space d) (n : ℕ) :
    beamModeCoeff d (beamSinOp A d t w).toL2 n =
      ((beamFreq A n)⁻¹ * Real.sin (t * beamFreq A n)) • beamModeCoeff d w n := by
  rw [beamSinOp]
  split_ifs with hA
  · simp only [ContinuousLinearMap.comp_apply]
    change beamModeCoeff d ((PinnedBeamEnergy.lpEquiv hA d).symm _).toL2 n = _
    rw [beamModeCoeff_lpEquiv_symm hA, lpDiagCLM_apply]
    change (beamFreq A n)⁻¹ • (Real.sin (t * beamFreq A n) • (beamL2LpEquiv d w n)) = _
    rw [beamL2LpEquiv_apply, smul_smul]
  · have hfreq : beamFreq A n = 0 := by
      rw [beamFreq_def, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hA), zero_mul]
    simp [hfreq]

/-! ### Section 2: Initial Values, Contraction Bounds, and Strong Continuity -/

@[simp, grind =]
theorem beamCosOp_zero (A : ℝ) (d : ℕ) (v : PinnedBeamEnergy A d) :
    beamCosOp A d 0 v = v := by
  apply PinnedBeamEnergy.ext; apply beamModeCoeff_injective d; ext n i
  simp

@[simp, grind =]
theorem beamCosL2Op_zero (A : ℝ) (d : ℕ) (w : BeamL2Space d) :
    beamCosL2Op A d 0 w = w := by
  apply beamModeCoeff_injective d; ext n i
  simp

@[simp, grind =]
theorem beamSinOp_zero (A : ℝ) (d : ℕ) (w : BeamL2Space d) :
    beamSinOp A d 0 w = 0 := by
  apply PinnedBeamEnergy.ext; apply beamModeCoeff_injective d; ext n i
  simp

@[simp, grind =]
theorem beamSinVelocityOp_zero (A : ℝ) (d : ℕ) (v : PinnedBeamEnergy A d) :
    beamSinVelocityOp A d 0 v = 0 := by
  apply beamModeCoeff_injective d; ext n i
  simp

/-- Uniform operator norm bound `‖beamCosOp A d t‖ ≤ 1`. -/
theorem opNorm_beamCosOp_le (A : ℝ) (d : ℕ) (t : ℝ) : ‖beamCosOp A d t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, beamCosOp]
  split_ifs with hA
  · simp only [ContinuousLinearMap.comp_apply]
    change ‖(PinnedBeamEnergy.lpEquiv hA d).symm
      (lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
        (fun _ ↦ Real.abs_cos_le_one _) (PinnedBeamEnergy.lpEquiv hA d v))‖ ≤ ‖v‖
    rw [LinearIsometryEquiv.norm_map]
    have h1 := (lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
      (fun _ ↦ Real.abs_cos_le_one _)).le_opNorm (PinnedBeamEnergy.lpEquiv hA d v)
    have h2 := norm_lpDiagCLM_le d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
      (fun _ ↦ Real.abs_cos_le_one _)
    calc ‖lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one _
          (PinnedBeamEnergy.lpEquiv hA d v)‖
        ≤ ‖lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
            (fun _ ↦ Real.abs_cos_le_one _)‖ * ‖PinnedBeamEnergy.lpEquiv hA d v‖ := h1
      _ ≤ 1 * ‖PinnedBeamEnergy.lpEquiv hA d v‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖v‖ := by rw [one_mul, LinearIsometryEquiv.norm_map]
  · simp [norm_nonneg]

/-- Contraction bound `‖beamCosOp A d t v‖ ≤ ‖v‖`. -/
theorem norm_beamCosOp_le (A : ℝ) (d : ℕ) (t : ℝ) (v : PinnedBeamEnergy A d) :
    ‖beamCosOp A d t v‖ ≤ ‖v‖ := by
  simpa using ((beamCosOp A d t).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (opNorm_beamCosOp_le A d t) (norm_nonneg v))

/-- Uniform operator norm bound `‖beamCosL2Op A d t‖ ≤ 1`. -/
theorem opNorm_beamCosL2Op_le (A : ℝ) (d : ℕ) (t : ℝ) : ‖beamCosL2Op A d t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul, beamCosL2Op]
  simp only [ContinuousLinearMap.comp_apply]
  change ‖(beamL2LpEquiv d).symm
    (lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
      (fun _ ↦ Real.abs_cos_le_one _) (beamL2LpEquiv d w))‖ ≤ ‖w‖
  rw [LinearIsometryEquiv.norm_map]
  have h1 := (lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
    (fun _ ↦ Real.abs_cos_le_one _)).le_opNorm (beamL2LpEquiv d w)
  have h2 := norm_lpDiagCLM_le d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
    (fun _ ↦ Real.abs_cos_le_one _)
  calc ‖lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one _ (beamL2LpEquiv d w)‖
      ≤ ‖lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
          (fun _ ↦ Real.abs_cos_le_one _)‖ * ‖beamL2LpEquiv d w‖ := h1
    _ ≤ 1 * ‖beamL2LpEquiv d w‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = ‖w‖ := by rw [one_mul, LinearIsometryEquiv.norm_map]

/-- Contraction bound `‖beamCosL2Op A d t w‖ ≤ ‖w‖`. -/
theorem norm_beamCosL2Op_le (A : ℝ) (d : ℕ) (t : ℝ) (w : BeamL2Space d) :
    ‖beamCosL2Op A d t w‖ ≤ ‖w‖ := by
  simpa using ((beamCosL2Op A d t).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (opNorm_beamCosL2Op_le A d t) (norm_nonneg w))

/-- Uniform operator norm bound `‖beamSinVelocityOp A d t‖ ≤ 1`. -/
theorem opNorm_beamSinVelocityOp_le (A : ℝ) (d : ℕ) (t : ℝ) : ‖beamSinVelocityOp A d t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, beamSinVelocityOp]
  split_ifs with hA
  · simp only [ContinuousLinearMap.comp_apply]
    change ‖(beamL2LpEquiv d).symm
      (lpDiagCLM d (fun n ↦ -Real.sin (t * beamFreq A n)) zero_le_one _
        (PinnedBeamEnergy.lpEquiv hA d v))‖ ≤ ‖v‖
    rw [LinearIsometryEquiv.norm_map]
    have h1 := (lpDiagCLM d (fun n ↦ -Real.sin (t * beamFreq A n)) zero_le_one
      (fun _ ↦ by rw [abs_neg]; exact Real.abs_sin_le_one _)).le_opNorm
        (PinnedBeamEnergy.lpEquiv hA d v)
    have h2 := norm_lpDiagCLM_le d (fun n ↦ -Real.sin (t * beamFreq A n)) zero_le_one
      (fun _ ↦ by rw [abs_neg]; exact Real.abs_sin_le_one _)
    calc ‖lpDiagCLM d (fun n ↦ -Real.sin (t * beamFreq A n)) zero_le_one _
          (PinnedBeamEnergy.lpEquiv hA d v)‖
        ≤ ‖lpDiagCLM d (fun n ↦ -Real.sin (t * beamFreq A n)) zero_le_one _‖ *
            ‖PinnedBeamEnergy.lpEquiv hA d v‖ := h1
      _ ≤ 1 * ‖PinnedBeamEnergy.lpEquiv hA d v‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖v‖ := by rw [one_mul, LinearIsometryEquiv.norm_map]
  · simp [norm_nonneg]

/-- Contraction bound `‖beamSinVelocityOp A d t v‖ ≤ ‖v‖`. -/
theorem norm_beamSinVelocityOp_le (A : ℝ) (d : ℕ) (t : ℝ) (v : PinnedBeamEnergy A d) :
    ‖beamSinVelocityOp A d t v‖ ≤ ‖v‖ := by
  simpa using ((beamSinVelocityOp A d t).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (opNorm_beamSinVelocityOp_le A d t) (norm_nonneg v))

/-- Uniform operator norm bound `‖beamSinOp A d t‖ ≤ 1`. -/
theorem opNorm_beamSinOp_le (A : ℝ) (d : ℕ) (t : ℝ) : ‖beamSinOp A d t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul, beamSinOp]
  split_ifs with hA
  · simp only [ContinuousLinearMap.comp_apply]
    change ‖(PinnedBeamEnergy.lpEquiv hA d).symm
      (lpDiagCLM d (fun n ↦ Real.sin (t * beamFreq A n)) zero_le_one
        (fun _ ↦ Real.abs_sin_le_one _) (beamL2LpEquiv d w))‖ ≤ ‖w‖
    rw [LinearIsometryEquiv.norm_map]
    have h1 := (lpDiagCLM d (fun n ↦ Real.sin (t * beamFreq A n)) zero_le_one
      (fun _ ↦ Real.abs_sin_le_one _)).le_opNorm (beamL2LpEquiv d w)
    have h2 := norm_lpDiagCLM_le d (fun n ↦ Real.sin (t * beamFreq A n)) zero_le_one
      (fun _ ↦ Real.abs_sin_le_one _)
    calc ‖lpDiagCLM d (fun n ↦ Real.sin (t * beamFreq A n)) zero_le_one _ (beamL2LpEquiv d w)‖
        ≤ ‖lpDiagCLM d (fun n ↦ Real.sin (t * beamFreq A n)) zero_le_one
            (fun _ ↦ Real.abs_sin_le_one _)‖ * ‖beamL2LpEquiv d w‖ := h1
      _ ≤ 1 * ‖beamL2LpEquiv d w‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖w‖ := by rw [one_mul, LinearIsometryEquiv.norm_map]
  · simp [norm_nonneg]

/-- Contraction bound `‖beamSinOp A d t w‖ ≤ ‖w‖`. -/
theorem norm_beamSinOp_le (A : ℝ) (d : ℕ) (t : ℝ) (w : BeamL2Space d) :
    ‖beamSinOp A d t w‖ ≤ ‖w‖ := by
  simpa using ((beamSinOp A d t).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (opNorm_beamSinOp_le A d t) (norm_nonneg w))

/-- Strong continuity of `t ↦ beamCosOp A d t v` in `PinnedBeamEnergy A d`. -/
theorem continuous_beamCosOp (A : ℝ) (d : ℕ) (v : PinnedBeamEnergy A d) :
    Continuous (fun t ↦ beamCosOp A d t v) := by
  by_cases hA : 0 < A
  · have hfn : (fun t ↦ beamCosOp A d t v) = fun t ↦ (PinnedBeamEnergy.lpEquiv hA d).symm
        (lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
          (fun _ ↦ Real.abs_cos_le_one _) (PinnedBeamEnergy.lpEquiv hA d v)) := by
      ext t; simp [beamCosOp, hA]
    rw [hfn]
    refine (PinnedBeamEnergy.lpEquiv hA d).symm.continuous.comp
      (continuous_lpDiagCLM_apply d (fun s n ↦ Real.cos (s * beamFreq A n)) zero_le_one
        (fun _ _ ↦ Real.abs_cos_le_one _) (fun n ↦ by fun_prop) _)
  · simp [beamCosOp, hA, continuous_const]

/-- Strong continuity of `t ↦ beamCosL2Op A d t w` in `BeamL2Space d`. -/
theorem continuous_beamCosL2Op (A : ℝ) (d : ℕ) (w : BeamL2Space d) :
    Continuous (fun t ↦ beamCosL2Op A d t w) := by
  have hfn : (fun t ↦ beamCosL2Op A d t w) = fun t ↦ (beamL2LpEquiv d).symm
      (lpDiagCLM d (fun n ↦ Real.cos (t * beamFreq A n)) zero_le_one
        (fun _ ↦ Real.abs_cos_le_one _) (beamL2LpEquiv d w)) := by
    ext t; simp [beamCosL2Op]
  rw [hfn]
  refine (beamL2LpEquiv d).symm.continuous.comp
    (continuous_lpDiagCLM_apply d (fun s n ↦ Real.cos (s * beamFreq A n)) zero_le_one
      (fun _ _ ↦ Real.abs_cos_le_one _) (fun n ↦ by fun_prop) _)

/-- Strong continuity of `t ↦ beamSinVelocityOp A d t v` in `BeamL2Space d`. -/
theorem continuous_beamSinVelocityOp (A : ℝ) (d : ℕ) (v : PinnedBeamEnergy A d) :
    Continuous (fun t ↦ beamSinVelocityOp A d t v) := by
  by_cases hA : 0 < A
  · have hfn : (fun t ↦ beamSinVelocityOp A d t v) = fun t ↦ (beamL2LpEquiv d).symm
        (lpDiagCLM d (fun n ↦ -Real.sin (t * beamFreq A n)) zero_le_one
          (fun _ ↦ by rw [abs_neg]; exact Real.abs_sin_le_one _)
          (PinnedBeamEnergy.lpEquiv hA d v)) := by
      ext t; simp [beamSinVelocityOp, hA]
    rw [hfn]
    refine (beamL2LpEquiv d).symm.continuous.comp
      (continuous_lpDiagCLM_apply d (fun s n ↦ -Real.sin (s * beamFreq A n)) zero_le_one
        (fun _ _ ↦ by rw [abs_neg]; exact Real.abs_sin_le_one _) (fun n ↦ by fun_prop) _)
  · simp [beamSinVelocityOp, hA, continuous_const]

/-- Strong continuity of `t ↦ beamSinOp A d t w` in `PinnedBeamEnergy A d`. -/
theorem continuous_beamSinOp (A : ℝ) (d : ℕ) (w : BeamL2Space d) :
    Continuous (fun t ↦ beamSinOp A d t w) := by
  by_cases hA : 0 < A
  · have hfn : (fun t ↦ beamSinOp A d t w) = fun t ↦ (PinnedBeamEnergy.lpEquiv hA d).symm
        (lpDiagCLM d (fun n ↦ Real.sin (t * beamFreq A n)) zero_le_one
          (fun _ ↦ Real.abs_sin_le_one _) (beamL2LpEquiv d w)) := by
      ext t; simp [beamSinOp, hA]
    rw [hfn]
    refine (PinnedBeamEnergy.lpEquiv hA d).symm.continuous.comp
      (continuous_lpDiagCLM_apply d (fun s n ↦ Real.sin (s * beamFreq A n)) zero_le_one
        (fun _ _ ↦ Real.abs_sin_le_one _) (fun n ↦ by fun_prop) _)
  · simp [beamSinOp, hA, continuous_const]

private lemma continuous_joint_of_opNorm_le_one {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ℝ → X →L[ℝ] Y) (hT : ∀ t, ‖T t‖ ≤ 1) (hcont : ∀ x, Continuous (fun t ↦ T t x)) :
    Continuous (fun p : ℝ × X ↦ T p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, x₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p : ℝ × X ↦ ‖T p.1 x₀ - T t₀ x₀‖) (𝓝 (t₀, x₀)) (𝓝 0) := by
    have h1a : Tendsto (fun t ↦ ‖T t x₀ - T t₀ x₀‖) (𝓝 t₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((hcont x₀).continuousAt (x := t₀)).tendsto
    exact h1a.comp (continuous_fst.continuousAt (x := (t₀, x₀))).tendsto
  have h2 : Tendsto (fun p : ℝ × X ↦ ‖p.2 - x₀‖) (𝓝 (t₀, x₀)) (𝓝 0) := by
    have h2a : Tendsto (fun x : X ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp continuousAt_id
    exact h2a.comp (continuous_snd.continuousAt (x := (t₀, x₀))).tendsto
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (by simpa using h2.add h1)
  have hsub : T p.1 p.2 - T t₀ x₀ = T p.1 (p.2 - x₀) + (T p.1 x₀ - T t₀ x₀) := by
    rw [map_sub]; abel
  have htri : ‖T p.1 (p.2 - x₀) + (T p.1 x₀ - T t₀ x₀)‖ ≤
      ‖T p.1 (p.2 - x₀)‖ + ‖T p.1 x₀ - T t₀ x₀‖ := norm_add_le _ _
  have hop : ‖T p.1 (p.2 - x₀)‖ ≤ ‖p.2 - x₀‖ :=
    ((T p.1).le_opNorm (p.2 - x₀)).trans
      (by simpa using mul_le_mul_of_nonneg_right (hT p.1) (norm_nonneg (p.2 - x₀)))
  rw [hsub]
  linarith

/-- Joint continuity of `(t, v) ↦ beamCosOp A d t v`. -/
theorem continuous_beamCosOp_uncurry (A : ℝ) (d : ℕ) :
    Continuous (fun p : ℝ × PinnedBeamEnergy A d ↦ beamCosOp A d p.1 p.2) :=
  continuous_joint_of_opNorm_le_one (beamCosOp A d) (opNorm_beamCosOp_le A d)
    (continuous_beamCosOp A d)

/-- Joint continuity of `(t, w) ↦ beamCosL2Op A d t w`. -/
theorem continuous_beamCosL2Op_uncurry (A : ℝ) (d : ℕ) :
    Continuous (fun p : ℝ × BeamL2Space d ↦ beamCosL2Op A d p.1 p.2) :=
  continuous_joint_of_opNorm_le_one (beamCosL2Op A d) (opNorm_beamCosL2Op_le A d)
    (continuous_beamCosL2Op A d)

/-- Joint continuity of `(t, v) ↦ beamSinVelocityOp A d t v`. -/
theorem continuous_beamSinVelocityOp_uncurry (A : ℝ) (d : ℕ) :
    Continuous (fun p : ℝ × PinnedBeamEnergy A d ↦ beamSinVelocityOp A d p.1 p.2) :=
  continuous_joint_of_opNorm_le_one (beamSinVelocityOp A d) (opNorm_beamSinVelocityOp_le A d)
    (continuous_beamSinVelocityOp A d)

/-- Joint continuity of `(t, w) ↦ beamSinOp A d t w`. -/
theorem continuous_beamSinOp_uncurry (A : ℝ) (d : ℕ) :
    Continuous (fun p : ℝ × BeamL2Space d ↦ beamSinOp A d p.1 p.2) :=
  continuous_joint_of_opNorm_le_one (beamSinOp A d) (opNorm_beamSinOp_le A d)
    (continuous_beamSinOp A d)

end Propagators

/-! ### Section 3: Linear Beam Evolution, Duhamel Mild Integrals, and Modal Weak-Mild Theory -/

section LinearAndDuhamel

/-- Homogeneous linear beam evolution `C(t) v₀ + S(t) v₁` in `PinnedBeamEnergy A d`. -/
def beamLinearSol (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) (t : ℝ) :
    PinnedBeamEnergy A d :=
  beamCosOp A d t v₀ + beamSinOp A d t v₁

/-- Unfolded formula for `beamLinearSol`. -/
theorem beamLinearSol_def (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d)
    (t : ℝ) :
    beamLinearSol A d v₀ v₁ t = beamCosOp A d t v₀ + beamSinOp A d t v₁ := by rfl

/-- Homogeneous linear beam velocity `-L^{1/2} sin(t L^{1/2}) v₀ + C_{L²}(t) v₁` in
`BeamL2Space d`. -/
def beamLinearVel (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) (t : ℝ) :
    BeamL2Space d :=
  beamSinVelocityOp A d t v₀ + beamCosL2Op A d t v₁

/-- Unfolded formula for `beamLinearVel`. -/
theorem beamLinearVel_def (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d)
    (t : ℝ) :
    beamLinearVel A d v₀ v₁ t = beamSinVelocityOp A d t v₀ + beamCosL2Op A d t v₁ := by rfl

/-- Continuity in time of `beamLinearSol A d v₀ v₁`. -/
theorem continuous_beamLinearSol (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) :
    Continuous (beamLinearSol A d v₀ v₁) :=
  (continuous_beamCosOp A d v₀).add (continuous_beamSinOp A d v₁)

/-- Continuity in time of `beamLinearVel A d v₀ v₁`. -/
theorem continuous_beamLinearVel (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) :
    Continuous (beamLinearVel A d v₀ v₁) :=
  (continuous_beamSinVelocityOp A d v₀).add (continuous_beamCosL2Op A d v₁)

@[simp, grind =]
theorem beamLinearSol_zero (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) :
    beamLinearSol A d v₀ v₁ 0 = v₀ := by
  simp [beamLinearSol]

@[simp, grind =]
theorem beamLinearVel_zero (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) :
    beamLinearVel A d v₀ v₁ 0 = v₁ := by
  simp [beamLinearVel]

private lemma hasDerivAt_beamCosOp_toL2 {A : ℝ} (_hA : 0 < A) (d : ℕ)
    (v : PinnedBeamEnergy A d) (t : ℝ) :
    HasDerivAt (fun s ↦ (beamCosOp A d s v).toL2) (beamSinVelocityOp A d t v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have htsum : Tendsto (fun h : ℝ ↦
      ∑' n : ℕ, ‖(h⁻¹ * (Real.cos ((t + h) * beamFreq A n) - Real.cos (t * beamFreq A n)) -
        (-beamFreq A n * Real.sin (t * beamFreq A n))) • beamModeCoeff d v.toL2 n‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑' _n : ℕ, (0 : ℝ) := tsum_zero.symm
    rw [hzero]
    refine tendsto_tsum_of_dominated_convergence (v.summable_energy.mul_left 4)
      (fun n ↦ ?_) ?_
    · have hderiv : HasDerivAt (fun s ↦ Real.cos (s * beamFreq A n))
          (-beamFreq A n * Real.sin (t * beamFreq A n)) t := by
        have h1 := ((hasDerivAt_id t).mul_const (beamFreq A n)).cos
        simpa [mul_comm] using h1
      have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      have h1 : Tendsto (fun h : ℝ ↦
          h⁻¹ * (Real.cos ((t + h) * beamFreq A n) - Real.cos (t * beamFreq A n)) -
            (-beamFreq A n * Real.sin (t * beamFreq A n))) (𝓝[≠] 0) (𝓝 0) := by
        have hsl' : Tendsto (fun h : ℝ ↦
            h⁻¹ * (Real.cos ((t + h) * beamFreq A n) - Real.cos (t * beamFreq A n)))
            (𝓝[≠] 0) (𝓝 (-beamFreq A n * Real.sin (t * beamFreq A n))) := by
          simpa [smul_eq_mul] using hsl
        simpa using hsl'.sub_const (-beamFreq A n * Real.sin (t * beamFreq A n))
      simpa using ((h1.smul_const (beamModeCoeff d v.toL2 n)).norm.pow 2)
    · filter_upwards [self_mem_nhdsWithin] with h hh n
      have hne0 : h ≠ 0 := by simpa [mem_compl_iff, mem_singleton_iff] using hh
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
      have hmvt : |Real.cos ((t + h) * beamFreq A n) - Real.cos (t * beamFreq A n)| ≤
          beamFreq A n * |h| := by
        have hdiff : ∀ x ∈ univ, HasDerivAt (fun s ↦ Real.cos (s * beamFreq A n))
            (-beamFreq A n * Real.sin (x * beamFreq A n)) x := fun x _ ↦ by
          simpa [mul_comm] using ((hasDerivAt_id x).mul_const (beamFreq A n)).cos
        have hbnd : ∀ x ∈ univ, ‖-beamFreq A n * Real.sin (x * beamFreq A n)‖ ≤ beamFreq A n :=
          fun x _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (beamFreq_nonneg A n)]
            exact mul_le_of_le_one_right (beamFreq_nonneg A n) (Real.abs_sin_le_one _)
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x hx ↦ (hdiff x hx).hasDerivWithinAt) hbnd convex_univ (mem_univ t)
          (mem_univ (t + h))
        simpa [Real.norm_eq_abs, add_sub_cancel_left] using hm
      have hslope : |h⁻¹ * (Real.cos ((t + h) * beamFreq A n) - Real.cos (t * beamFreq A n)) -
          (-beamFreq A n * Real.sin (t * beamFreq A n))| ≤ 2 * beamFreq A n := by
        calc |h⁻¹ * (Real.cos ((t + h) * beamFreq A n) - Real.cos (t * beamFreq A n)) -
              (-beamFreq A n * Real.sin (t * beamFreq A n))|
            ≤ |h⁻¹ * (Real.cos ((t + h) * beamFreq A n) - Real.cos (t * beamFreq A n))| +
                |-beamFreq A n * Real.sin (t * beamFreq A n)| := abs_sub _ _
          _ ≤ |h|⁻¹ * (beamFreq A n * |h|) + beamFreq A n * |Real.sin (t * beamFreq A n)| := by
              rw [abs_mul, abs_inv, abs_mul, abs_neg, abs_of_nonneg (beamFreq_nonneg A n)]
              exact add_le_add (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h)))
                le_rfl
          _ ≤ beamFreq A n + beamFreq A n * 1 := by
              have hinv : |h|⁻¹ * (beamFreq A n * |h|) = beamFreq A n := by
                rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hne0), mul_one]
              exact add_le_add hinv.le
                (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (beamFreq_nonneg A n))
          _ = 2 * beamFreq A n := by ring
      calc |h⁻¹ * (Real.cos ((t + h) * beamFreq A n) - Real.cos (t * beamFreq A n)) -
            (-beamFreq A n * Real.sin (t * beamFreq A n))| ^ 2 *
              ‖beamModeCoeff d v.toL2 n‖ ^ 2
          ≤ (2 * beamFreq A n) ^ 2 * ‖beamModeCoeff d v.toL2 n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hslope 2) (sq_nonneg _)
        _ = 4 * (beamFreq A n * ‖beamModeCoeff d v.toL2 n‖) ^ 2 := by ring
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp htsum
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  have hsq : ‖h⁻¹ • ((beamCosOp A d (t + h) v).toL2 - (beamCosOp A d t v).toL2) -
        beamSinVelocityOp A d t v‖ ^ 2 =
      ∑' n : ℕ, ‖(h⁻¹ * (Real.cos ((t + h) * beamFreq A n) - Real.cos (t * beamFreq A n)) -
        (-beamFreq A n * Real.sin (t * beamFreq A n))) • beamModeCoeff d v.toL2 n‖ ^ 2 := by
    rw [← tsum_norm_sq_beamModeCoeff]
    refine tsum_congr fun n ↦ ?_
    simp only [beamModeCoeff_sub, beamModeCoeff_smul, beamModeCoeff_beamCosOp,
      beamModeCoeff_beamSinVelocityOp]
    rw [← sub_smul, smul_smul, ← sub_smul]
  rw [Function.comp_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma hasDerivAt_beamSinOp_toL2 {A : ℝ} (hA : 0 < A) (d : ℕ)
    (w : BeamL2Space d) (t : ℝ) :
    HasDerivAt (fun s ↦ (beamSinOp A d s w).toL2) (beamCosL2Op A d t w) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have htsum : Tendsto (fun h : ℝ ↦
      ∑' n : ℕ, ‖(h⁻¹ * ((beamFreq A n)⁻¹ * Real.sin ((t + h) * beamFreq A n) -
        (beamFreq A n)⁻¹ * Real.sin (t * beamFreq A n)) -
        Real.cos (t * beamFreq A n)) • beamModeCoeff d w n‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑' _n : ℕ, (0 : ℝ) := tsum_zero.symm
    rw [hzero]
    refine tendsto_tsum_of_dominated_convergence
      ((summable_norm_sq_beamModeCoeff d w).mul_left 4) (fun n ↦ ?_) ?_
    · have hderiv : HasDerivAt (fun s ↦ (beamFreq A n)⁻¹ * Real.sin (s * beamFreq A n))
          (Real.cos (t * beamFreq A n)) t := by
        have h1 := (((hasDerivAt_id t).mul_const (beamFreq A n)).sin).const_mul (beamFreq A n)⁻¹
        refine h1.congr_deriv ?_
        simp only [id_eq, one_mul, mul_comm (Real.cos _)]
        rw [← mul_assoc, inv_mul_cancel₀ (beamFreq_pos hA n).ne', one_mul]
      have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      have h1 : Tendsto (fun h : ℝ ↦
          h⁻¹ * ((beamFreq A n)⁻¹ * Real.sin ((t + h) * beamFreq A n) -
            (beamFreq A n)⁻¹ * Real.sin (t * beamFreq A n)) -
            Real.cos (t * beamFreq A n)) (𝓝[≠] 0) (𝓝 0) := by
        have hsl' : Tendsto (fun h : ℝ ↦
            h⁻¹ * ((beamFreq A n)⁻¹ * Real.sin ((t + h) * beamFreq A n) -
              (beamFreq A n)⁻¹ * Real.sin (t * beamFreq A n)))
            (𝓝[≠] 0) (𝓝 (Real.cos (t * beamFreq A n))) := by
          simpa [smul_eq_mul] using hsl
        simpa using hsl'.sub_const (Real.cos (t * beamFreq A n))
      simpa using ((h1.smul_const (beamModeCoeff d w n)).norm.pow 2)
    · filter_upwards [self_mem_nhdsWithin] with h hh n
      have hne0 : h ≠ 0 := by simpa [mem_compl_iff, mem_singleton_iff] using hh
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
      have hmvt : |(beamFreq A n)⁻¹ * Real.sin ((t + h) * beamFreq A n) -
          (beamFreq A n)⁻¹ * Real.sin (t * beamFreq A n)| ≤ |h| := by
        have hdiff : ∀ x ∈ univ, HasDerivAt
            (fun s ↦ (beamFreq A n)⁻¹ * Real.sin (s * beamFreq A n))
            (Real.cos (x * beamFreq A n)) x := fun x _ ↦ by
          have h1 := (((hasDerivAt_id x).mul_const (beamFreq A n)).sin).const_mul
            (beamFreq A n)⁻¹
          refine h1.congr_deriv ?_
          simp only [id_eq, one_mul, mul_comm (Real.cos _)]
          rw [← mul_assoc, inv_mul_cancel₀ (beamFreq_pos hA n).ne', one_mul]
        have hbnd : ∀ x ∈ univ, ‖Real.cos (x * beamFreq A n)‖ ≤ 1 :=
          fun x _ ↦ Real.abs_cos_le_one _
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x hx ↦ (hdiff x hx).hasDerivWithinAt) hbnd convex_univ (mem_univ t)
          (mem_univ (t + h))
        simpa [Real.norm_eq_abs, add_sub_cancel_left] using hm
      have hslope : |h⁻¹ * ((beamFreq A n)⁻¹ * Real.sin ((t + h) * beamFreq A n) -
          (beamFreq A n)⁻¹ * Real.sin (t * beamFreq A n)) -
          Real.cos (t * beamFreq A n)| ≤ 2 := by
        calc |h⁻¹ * ((beamFreq A n)⁻¹ * Real.sin ((t + h) * beamFreq A n) -
              (beamFreq A n)⁻¹ * Real.sin (t * beamFreq A n)) -
              Real.cos (t * beamFreq A n)|
            ≤ |h⁻¹ * ((beamFreq A n)⁻¹ * Real.sin ((t + h) * beamFreq A n) -
                (beamFreq A n)⁻¹ * Real.sin (t * beamFreq A n))| +
                |Real.cos (t * beamFreq A n)| := abs_sub _ _
          _ ≤ |h|⁻¹ * |h| + 1 := by
              rw [abs_mul, abs_inv]
              exact add_le_add (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h)))
                (Real.abs_cos_le_one _)
          _ = 2 := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hne0)]; norm_num
      calc |h⁻¹ * ((beamFreq A n)⁻¹ * Real.sin ((t + h) * beamFreq A n) -
            (beamFreq A n)⁻¹ * Real.sin (t * beamFreq A n)) -
            Real.cos (t * beamFreq A n)| ^ 2 * ‖beamModeCoeff d w n‖ ^ 2
          ≤ (2 : ℝ) ^ 2 * ‖beamModeCoeff d w n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hslope 2) (sq_nonneg _)
        _ = 4 * ‖beamModeCoeff d w n‖ ^ 2 := by norm_num
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp htsum
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  have hsq : ‖h⁻¹ • ((beamSinOp A d (t + h) w).toL2 - (beamSinOp A d t w).toL2) -
        beamCosL2Op A d t w‖ ^ 2 =
      ∑' n : ℕ, ‖(h⁻¹ * ((beamFreq A n)⁻¹ * Real.sin ((t + h) * beamFreq A n) -
        (beamFreq A n)⁻¹ * Real.sin (t * beamFreq A n)) -
        Real.cos (t * beamFreq A n)) • beamModeCoeff d w n‖ ^ 2 := by
    rw [← tsum_norm_sq_beamModeCoeff]
    refine tsum_congr fun n ↦ ?_
    simp only [beamModeCoeff_sub, beamModeCoeff_smul, beamModeCoeff_beamSinOp,
      beamModeCoeff_beamCosL2Op]
    rw [← sub_smul, smul_smul, ← sub_smul]
  rw [Function.comp_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- `L²((-1, 1); ℝ^d)` time-differentiability of the homogeneous beam evolution
`beamLinearSol A d v₀ v₁` with derivative `beamLinearVel A d v₀ v₁` for `0 < A`. -/
theorem hasDerivAt_beamLinearSol_toL2 {A : ℝ} (hA : 0 < A) (d : ℕ)
    (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) (t : ℝ) :
    HasDerivAt (fun s ↦ (beamLinearSol A d v₀ v₁ s).toL2)
      (beamLinearVel A d v₀ v₁ t) t := by
  have hadd : (fun s ↦ (beamLinearSol A d v₀ v₁ s).toL2) =
      fun s ↦ (beamCosOp A d s v₀).toL2 + (beamSinOp A d s v₁).toL2 := by
    ext s; simp [beamLinearSol]
  rw [hadd, beamLinearVel]
  exact (hasDerivAt_beamCosOp_toL2 hA d v₀ t).add (hasDerivAt_beamSinOp_toL2 hA d v₁ t)

/-- Duhamel mild position integral `∫ τ in 0..t, S(t - τ) F(τ)` in `PinnedBeamEnergy A d`. -/
def beamDuhamelIntegral (A : ℝ) (d : ℕ) (F : ℝ → BeamL2Space d) (t : ℝ) :
    PinnedBeamEnergy A d :=
  ∫ τ in (0 : ℝ)..t, beamSinOp A d (t - τ) (F τ)

/-- Unfolded formula for `beamDuhamelIntegral`. -/
theorem beamDuhamelIntegral_def (A : ℝ) (d : ℕ) (F : ℝ → BeamL2Space d) (t : ℝ) :
    beamDuhamelIntegral A d F t = ∫ τ in (0 : ℝ)..t, beamSinOp A d (t - τ) (F τ) := by rfl

/-- Duhamel velocity integral `∫ τ in 0..t, C_{L²}(t - τ) F(τ)` in `BeamL2Space d`. -/
def beamDuhamelVelIntegral (A : ℝ) (d : ℕ) (F : ℝ → BeamL2Space d) (t : ℝ) : BeamL2Space d :=
  ∫ τ in (0 : ℝ)..t, beamCosL2Op A d (t - τ) (F τ)

/-- Unfolded formula for `beamDuhamelVelIntegral`. -/
theorem beamDuhamelVelIntegral_def (A : ℝ) (d : ℕ) (F : ℝ → BeamL2Space d) (t : ℝ) :
    beamDuhamelVelIntegral A d F t =
      ∫ τ in (0 : ℝ)..t, beamCosL2Op A d (t - τ) (F τ) := by rfl

@[simp, grind =]
theorem beamDuhamelIntegral_zero (A : ℝ) (d : ℕ) (F : ℝ → BeamL2Space d) :
    beamDuhamelIntegral A d F 0 = 0 := by
  simp [beamDuhamelIntegral]

@[simp, grind =]
theorem beamDuhamelVelIntegral_zero (A : ℝ) (d : ℕ) (F : ℝ → BeamL2Space d) :
    beamDuhamelVelIntegral A d F 0 = 0 := by
  simp [beamDuhamelVelIntegral]

/-- Continuity of `t ↦ beamDuhamelIntegral A d F t` on `[0, T]` when `F` is continuous on
`[0, T]`. -/
theorem continuousOn_beamDuhamelIntegral (A : ℝ) (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → BeamL2Space d} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (beamDuhamelIntegral A d F) (Icc 0 T) := by
  let G : ℝ → ℝ → PinnedBeamEnergy A d := fun τ t ↦ beamSinOp A d (t - τ) (F τ)
  have hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ Icc 0 T) := by
    have hcomp : Function.uncurry G =
        (fun p : ℝ × BeamL2Space d ↦ beamSinOp A d p.1 p.2) ∘
          fun q : ℝ × ℝ ↦ (q.2 - q.1, F q.1) := by
      ext ⟨τ, t⟩; rfl
    rw [hcomp]
    refine (continuous_beamSinOp_uncurry A d).comp_continuousOn ?_
    refine (continuousOn_snd.sub continuousOn_fst).prodMk ?_
    exact hF.comp continuousOn_fst fun p hp ↦ hp.1
  exact intervalIntegral.continuousOn_integral_upper_of_continuousOn hG
    ⟨le_rfl, hT⟩ continuousOn_id (mapsTo_id _)

/-- Continuity of `t ↦ beamDuhamelVelIntegral A d F t` on `[0, T]` when `F` is continuous on
`[0, T]`. -/
theorem continuousOn_beamDuhamelVelIntegral (A : ℝ) (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → BeamL2Space d} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (beamDuhamelVelIntegral A d F) (Icc 0 T) := by
  let G : ℝ → ℝ → BeamL2Space d := fun τ t ↦ beamCosL2Op A d (t - τ) (F τ)
  have hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ Icc 0 T) := by
    have hcomp : Function.uncurry G =
        (fun p : ℝ × BeamL2Space d ↦ beamCosL2Op A d p.1 p.2) ∘
          fun q : ℝ × ℝ ↦ (q.2 - q.1, F q.1) := by
      ext ⟨τ, t⟩; rfl
    rw [hcomp]
    refine (continuous_beamCosL2Op_uncurry A d).comp_continuousOn ?_
    refine (continuousOn_snd.sub continuousOn_fst).prodMk ?_
    exact hF.comp continuousOn_fst fun p hp ↦ hp.1
  exact intervalIntegral.continuousOn_integral_upper_of_continuousOn hG
    ⟨le_rfl, hT⟩ continuousOn_id (mapsTo_id _)

/-- Energy estimate `‖beamDuhamelIntegral A d F t‖ ≤ ∫ τ in 0..t, ‖F τ‖` on `[0, T]`. -/
theorem norm_beamDuhamelIntegral_le (A : ℝ) (d : ℕ) {T : ℝ} {F : ℝ → BeamL2Space d}
    (hF : ContinuousOn F (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖beamDuhamelIntegral A d F t‖ ≤ ∫ τ in (0 : ℝ)..t, ‖F τ‖ := by
  rw [beamDuhamelIntegral]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall fun τ _ ↦ norm_beamSinOp_le A d (t - τ) (F τ)) ?_
  have hc : ContinuousOn (fun τ : ℝ ↦ ‖F τ‖) (Icc 0 t) :=
    (continuous_norm.comp_continuousOn hF).mono (Icc_subset_Icc_right ht.2)
  exact hc.intervalIntegrable_of_Icc ht.1

/-- Velocity estimate `‖beamDuhamelVelIntegral A d F t‖ ≤ ∫ τ in 0..t, ‖F τ‖` on `[0, T]`. -/
theorem norm_beamDuhamelVelIntegral_le (A : ℝ) (d : ℕ) {T : ℝ} {F : ℝ → BeamL2Space d}
    (hF : ContinuousOn F (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖beamDuhamelVelIntegral A d F t‖ ≤ ∫ τ in (0 : ℝ)..t, ‖F τ‖ := by
  rw [beamDuhamelVelIntegral]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall fun τ _ ↦ norm_beamCosL2Op_le A d (t - τ) (F τ)) ?_
  have hc : ContinuousOn (fun τ : ℝ ↦ ‖F τ‖) (Icc 0 t) :=
    (continuous_norm.comp_continuousOn hF).mono (Icc_subset_Icc_right ht.2)
  exact hc.intervalIntegrable_of_Icc ht.1

private lemma hasDerivWithinAt_beamDuhamelIntegral_toL2 {A : ℝ} (hA : 0 < A) (d : ℕ)
    {T : ℝ} (hT : 0 ≤ T) {F : ℝ → BeamL2Space d} (hF : ContinuousOn F (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ (beamDuhamelIntegral A d F s).toL2)
      (beamDuhamelVelIntegral A d F t) (Icc 0 T) t := by
  let G : ℝ → ℝ → BeamL2Space d := fun τ s ↦ (beamSinOp A d (s - τ) (F τ)).toL2
  let Gt : ℝ → ℝ → BeamL2Space d := fun τ s ↦ beamCosL2Op A d (s - τ) (F τ)
  have hG_eq : ∀ s ∈ Icc 0 T, (beamDuhamelIntegral A d F s).toL2 = ∫ τ in (0 : ℝ)..s, G τ s := by
    intro s hs
    have hcont_s : ContinuousOn (fun τ ↦ beamSinOp A d (s - τ) (F τ)) (uIcc 0 s) := by
      have hsub : uIcc 0 s ⊆ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT⟩ hs
      have hcomp : (fun τ ↦ beamSinOp A d (s - τ) (F τ)) =
          (fun p : ℝ × BeamL2Space d ↦ beamSinOp A d p.1 p.2) ∘ fun τ ↦ (s - τ, F τ) := rfl
      rw [hcomp]
      exact (continuous_beamSinOp_uncurry A d).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk (hF.mono hsub))
    rw [beamDuhamelIntegral, ← PinnedBeamEnergy.toL2CLM_apply A d,
      ← (PinnedBeamEnergy.toL2CLM A d).intervalIntegral_comp_comm hcont_s.intervalIntegrable]
    exact intervalIntegral.integral_congr fun τ _ ↦ PinnedBeamEnergy.toL2CLM_apply A d _
  have hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ Icc 0 T) := by
    have hcomp : Function.uncurry G =
        (PinnedBeamEnergy.toL2CLM A d) ∘
          (fun p : ℝ × BeamL2Space d ↦ beamSinOp A d p.1 p.2) ∘
            fun q : ℝ × ℝ ↦ (q.2 - q.1, F q.1) := by
      ext ⟨τ, s⟩; simp [G]
    rw [hcomp]
    refine (PinnedBeamEnergy.toL2CLM A d).continuous.comp_continuousOn ?_
    refine (continuous_beamSinOp_uncurry A d).comp_continuousOn ?_
    exact (continuousOn_snd.sub continuousOn_fst).prodMk
      (hF.comp continuousOn_fst fun p hp ↦ hp.1)
  have hGt_cont : ContinuousOn (Function.uncurry Gt) (Icc 0 T ×ˢ Icc 0 T) := by
    have hcomp : Function.uncurry Gt =
        (fun p : ℝ × BeamL2Space d ↦ beamCosL2Op A d p.1 p.2) ∘
          fun q : ℝ × ℝ ↦ (q.2 - q.1, F q.1) := by
      ext ⟨τ, s⟩; rfl
    rw [hcomp]
    refine (continuous_beamCosL2Op_uncurry A d).comp_continuousOn ?_
    exact (continuousOn_snd.sub continuousOn_fst).prodMk
      (hF.comp continuousOn_fst fun p hp ↦ hp.1)
  have hderiv : ∀ τ ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun σ ↦ G τ σ) (Gt τ s) (Icc 0 T) s := fun τ _ s _ ↦ by
    have h1 := hasDerivAt_beamSinOp_toL2 hA d (F τ) (s - τ)
    have h2 : HasDerivAt (fun σ ↦ σ - τ) 1 s := (hasDerivAt_id s).sub_const τ
    have hcomp : HasDerivAt (fun σ ↦ (beamSinOp A d (σ - τ) (F τ)).toL2)
        (beamCosL2Op A d (s - τ) (F τ)) s := by
      simpa [Function.comp_def, one_smul] using h1.scomp s h2
    exact hcomp.hasDerivWithinAt
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_smul_of_continuousOn
    hG_cont hGt_cont hderiv ⟨le_rfl, hT⟩ ht (s := id) self_mem_nhdsWithin
    (hasDerivWithinAt_id t (Icc 0 T))
  have hG0 : G t t = 0 := by
    apply beamModeCoeff_injective d; ext n i
    simp [G]
  have hleib' : HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, G τ x)
      (beamDuhamelVelIntegral A d F t) (Icc 0 T) t := by
    refine hleib.congr_deriv ?_
    simp only [id_eq, one_smul, hG0, zero_add]
    rfl
  exact hleib'.congr hG_eq (hG_eq t ht)

/-- Duhamel mild solution `u(t) = beamLinearSol A d v₀ v₁ t + beamDuhamelIntegral A d F t`
in `PinnedBeamEnergy A d`. -/
def beamMildSol (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d)
    (F : ℝ → BeamL2Space d) (t : ℝ) : PinnedBeamEnergy A d :=
  beamLinearSol A d v₀ v₁ t + beamDuhamelIntegral A d F t

/-- Unfolded formula for `beamMildSol`. -/
theorem beamMildSol_def (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d)
    (F : ℝ → BeamL2Space d) (t : ℝ) :
    beamMildSol A d v₀ v₁ F t = beamLinearSol A d v₀ v₁ t + beamDuhamelIntegral A d F t := by rfl

/-- Duhamel mild velocity `u_t(t) = beamLinearVel A d v₀ v₁ t + beamDuhamelVelIntegral A d F t`
in `BeamL2Space d`. -/
def beamMildVel (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d)
    (F : ℝ → BeamL2Space d) (t : ℝ) : BeamL2Space d :=
  beamLinearVel A d v₀ v₁ t + beamDuhamelVelIntegral A d F t

/-- Unfolded formula for `beamMildVel`. -/
theorem beamMildVel_def (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d)
    (F : ℝ → BeamL2Space d) (t : ℝ) :
    beamMildVel A d v₀ v₁ F t =
      beamLinearVel A d v₀ v₁ t + beamDuhamelVelIntegral A d F t := by rfl

@[simp, grind =]
theorem beamMildSol_zero (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d)
    (F : ℝ → BeamL2Space d) :
    beamMildSol A d v₀ v₁ F 0 = v₀ := by
  simp [beamMildSol]

@[simp, grind =]
theorem beamMildVel_zero (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d)
    (F : ℝ → BeamL2Space d) :
    beamMildVel A d v₀ v₁ F 0 = v₁ := by
  simp [beamMildVel]

/-- Continuity of `beamMildSol A d v₀ v₁ F` on `[0, T]`. -/
theorem continuousOn_beamMildSol (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d)
    (v₁ : BeamL2Space d) {T : ℝ} (hT : 0 ≤ T) {F : ℝ → BeamL2Space d}
    (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (beamMildSol A d v₀ v₁ F) (Icc 0 T) :=
  (continuous_beamLinearSol A d v₀ v₁).continuousOn.add
    (continuousOn_beamDuhamelIntegral A d hT hF)

/-- Continuity of `beamMildVel A d v₀ v₁ F` on `[0, T]`. -/
theorem continuousOn_beamMildVel (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d)
    (v₁ : BeamL2Space d) {T : ℝ} (hT : 0 ≤ T) {F : ℝ → BeamL2Space d}
    (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (beamMildVel A d v₀ v₁ F) (Icc 0 T) :=
  (continuous_beamLinearVel A d v₀ v₁).continuousOn.add
    (continuousOn_beamDuhamelVelIntegral A d hT hF)

/-- `L²` time differentiability of the Duhamel mild solution on `[0, T]` for `0 < A`. -/
theorem hasDerivWithinAt_beamMildSol_toL2 {A : ℝ} (hA : 0 < A) (d : ℕ)
    (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → BeamL2Space d} (hF : ContinuousOn F (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ (beamMildSol A d v₀ v₁ F s).toL2)
      (beamMildVel A d v₀ v₁ F t) (Icc 0 T) t := by
  have heq : (fun s ↦ (beamMildSol A d v₀ v₁ F s).toL2) =
      fun s ↦ (beamLinearSol A d v₀ v₁ s).toL2 + (beamDuhamelIntegral A d F s).toL2 := by
    ext s; simp [beamMildSol]
  rw [heq, beamMildVel]
  exact (hasDerivAt_beamLinearSol_toL2 hA d v₀ v₁ t).hasDerivWithinAt.add
    (hasDerivWithinAt_beamDuhamelIntegral_toL2 hA d hT hF ht)

private lemma hasDerivWithinAt_beamDuhamelVelIntegral_mode {A : ℝ} (hA : 0 < A) (d : ℕ)
    {T : ℝ} (hT : 0 ≤ T) {F : ℝ → BeamL2Space d} (hF : ContinuousOn F (Icc 0 T))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ beamModeCoeff d (beamDuhamelVelIntegral A d F s) n)
      (beamModeCoeff d (F t) n -
        (beamFreq A n) ^ 2 • beamModeCoeff d (beamDuhamelIntegral A d F t).toL2 n)
      (Icc 0 T) t := by
  let G : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun τ s ↦
    Real.cos ((s - τ) * beamFreq A n) • beamModeCoeff d (F τ) n
  let Gt : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun τ s ↦
    (-beamFreq A n * Real.sin ((s - τ) * beamFreq A n)) • beamModeCoeff d (F τ) n
  have hG_eq : ∀ s ∈ Icc 0 T,
      beamModeCoeff d (beamDuhamelVelIntegral A d F s) n = ∫ τ in (0 : ℝ)..s, G τ s := by
    intro s hs
    have hcont_s : ContinuousOn (fun τ ↦ beamCosL2Op A d (s - τ) (F τ)) (uIcc 0 s) := by
      have hsub : uIcc 0 s ⊆ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT⟩ hs
      have hcomp : (fun τ ↦ beamCosL2Op A d (s - τ) (F τ)) =
          (fun p : ℝ × BeamL2Space d ↦ beamCosL2Op A d p.1 p.2) ∘ fun τ ↦ (s - τ, F τ) := rfl
      rw [hcomp]
      exact (continuous_beamCosL2Op_uncurry A d).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk (hF.mono hsub))
    rw [beamDuhamelVelIntegral, ← beamModeCoeffCLM_apply d n,
      ← (beamModeCoeffCLM d n).intervalIntegral_comp_comm hcont_s.intervalIntegrable]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [G, beamModeCoeffCLM_apply]
  have hGt_eq : ∫ τ in (0 : ℝ)..t, Gt τ t =
      -((beamFreq A n) ^ 2 • beamModeCoeff d (beamDuhamelIntegral A d F t).toL2 n) := by
    have hcont_t : ContinuousOn (fun τ ↦ beamSinOp A d (t - τ) (F τ)) (uIcc 0 t) := by
      have hsub : uIcc 0 t ⊆ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT⟩ ht
      have hcomp : (fun τ ↦ beamSinOp A d (t - τ) (F τ)) =
          (fun p : ℝ × BeamL2Space d ↦ beamSinOp A d p.1 p.2) ∘ fun τ ↦ (t - τ, F τ) := rfl
      rw [hcomp]
      exact (continuous_beamSinOp_uncurry A d).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk (hF.mono hsub))
    let c : ℝ := -(beamFreq A n ^ 2)
    let L := c • ((beamModeCoeffCLM d n).comp (PinnedBeamEnergy.toL2CLM A d))
    have hL : L (beamDuhamelIntegral A d F t) =
        -((beamFreq A n) ^ 2 • beamModeCoeff d (beamDuhamelIntegral A d F t).toL2 n) := by
      simp [L, c, neg_smul]
    rw [← hL, beamDuhamelIntegral, ← L.intervalIntegral_comp_comm hcont_t.intervalIntegrable]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [Gt, L, c, smul_apply, ContinuousLinearMap.comp_apply,
      PinnedBeamEnergy.toL2CLM_apply, beamModeCoeffCLM_apply, beamModeCoeff_beamSinOp,
      smul_smul]
    congr 1
    field_simp [(beamFreq_pos hA n).ne']
  have hF_mode : ContinuousOn (fun τ ↦ beamModeCoeff d (F τ) n) (Icc 0 T) :=
    (beamModeCoeffCLM d n).continuous.comp_continuousOn hF
  have hF_prod : ContinuousOn (fun p : ℝ × ℝ ↦ beamModeCoeff d (F p.1) n)
      (Icc 0 T ×ˢ Icc 0 T) :=
    hF_mode.comp continuousOn_fst fun p hp ↦ hp.1
  have hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ Icc 0 T) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos ((p.2 - p.1) * beamFreq A n))
        (Icc 0 T ×ˢ Icc 0 T) :=
      (Real.continuous_cos.comp
        ((continuous_snd.sub continuous_fst).mul continuous_const)).continuousOn
    exact h1.smul hF_prod
  have hGt_cont : ContinuousOn (Function.uncurry Gt) (Icc 0 T ×ˢ Icc 0 T) := by
    have h1 : ContinuousOn
        (fun p : ℝ × ℝ ↦ -beamFreq A n * Real.sin ((p.2 - p.1) * beamFreq A n))
        (Icc 0 T ×ˢ Icc 0 T) :=
      (continuous_const.mul
        (Real.continuous_sin.comp
          ((continuous_snd.sub continuous_fst).mul continuous_const))).continuousOn
    exact h1.smul hF_prod
  have hderiv : ∀ τ ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun σ ↦ G τ σ) (Gt τ s) (Icc 0 T) s := fun τ _ s _ ↦ by
    have h1 : HasDerivAt (fun σ ↦ Real.cos ((σ - τ) * beamFreq A n))
        (-beamFreq A n * Real.sin ((s - τ) * beamFreq A n)) s := by
      have hd := (((hasDerivAt_id s).sub_const τ).mul_const (beamFreq A n)).cos
      simpa [mul_comm] using hd
    exact (h1.smul_const (beamModeCoeff d (F τ) n)).hasDerivWithinAt
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_smul_of_continuousOn
    hG_cont hGt_cont hderiv ⟨le_rfl, hT⟩ ht (s := id) self_mem_nhdsWithin
    (hasDerivWithinAt_id t (Icc 0 T))
  have hG0 : G t t = beamModeCoeff d (F t) n := by simp [G]
  simp only [id_eq, one_smul, hG0] at hleib
  refine (hleib.congr hG_eq (hG_eq t ht)).congr_deriv ?_
  rw [hGt_eq, sub_eq_add_neg]

private lemma hasDerivWithinAt_beamMildVel_mode {A : ℝ} (hA : 0 < A) (d : ℕ)
    (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → BeamL2Space d} (hF : ContinuousOn F (Icc 0 T))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ beamModeCoeff d (beamMildVel A d v₀ v₁ F s) n)
      (beamModeCoeff d (F t) n -
        (beamFreq A n) ^ 2 • beamModeCoeff d (beamMildSol A d v₀ v₁ F t).toL2 n)
      (Icc 0 T) t := by
  have heq : (fun s ↦ beamModeCoeff d (beamMildVel A d v₀ v₁ F s) n) =
      fun s ↦ (beamModeCoeff d (beamSinVelocityOp A d s v₀) n +
          beamModeCoeff d (beamCosL2Op A d s v₁) n) +
        beamModeCoeff d (beamDuhamelVelIntegral A d F s) n := by
    ext s; simp [beamMildVel, beamLinearVel]
  have h1 : HasDerivAt (fun s ↦ beamModeCoeff d (beamSinVelocityOp A d s v₀) n)
      (-((beamFreq A n) ^ 2 • beamModeCoeff d (beamCosOp A d t v₀).toL2 n)) t := by
    have hsin : (fun s ↦ beamModeCoeff d (beamSinVelocityOp A d s v₀) n) =
        fun s ↦ (-beamFreq A n * Real.sin (s * beamFreq A n)) • beamModeCoeff d v₀.toL2 n := by
      ext s; simp
    rw [hsin]
    have hd := ((((hasDerivAt_id t).mul_const (beamFreq A n)).sin).const_mul
      (-beamFreq A n)).smul_const (beamModeCoeff d v₀.toL2 n)
    refine hd.congr_deriv ?_
    simp only [id_eq, one_mul, beamModeCoeff_beamCosOp, smul_smul, ← neg_smul]
    congr 1; ring
  have h2 : HasDerivAt (fun s ↦ beamModeCoeff d (beamCosL2Op A d s v₁) n)
      (-((beamFreq A n) ^ 2 • beamModeCoeff d (beamSinOp A d t v₁).toL2 n)) t := by
    have hcos : (fun s ↦ beamModeCoeff d (beamCosL2Op A d s v₁) n) =
        fun s ↦ Real.cos (s * beamFreq A n) • beamModeCoeff d v₁ n := by
      ext s; simp
    rw [hcos]
    have hd := (((hasDerivAt_id t).mul_const (beamFreq A n)).cos).smul_const
      (beamModeCoeff d v₁ n)
    refine hd.congr_deriv ?_
    simp only [id_eq, one_mul, beamModeCoeff_beamSinOp, smul_smul, ← neg_smul]
    congr 1
    field_simp [(beamFreq_pos hA n).ne']
  have hlin := (h1.add h2).hasDerivWithinAt (s := Icc 0 T)
  have hduh := hasDerivWithinAt_beamDuhamelVelIntegral_mode hA d hT hF n ht
  rw [heq]
  refine (hlin.add hduh).congr_deriv ?_
  simp only [beamMildSol, beamLinearSol, PinnedBeamEnergy.toL2_add, beamModeCoeff_add, smul_add]
  abel

/-- First modal derivative identity: `d/dt (beamModeCoeff d (beamMildSol ... s).toL2 n) =
beamModeCoeff d (beamMildVel ... t) n` within `[0, T]`. -/
theorem hasDerivWithinAt_beamModeCoeff_beamMildSol {A : ℝ} (hA : 0 < A) (d : ℕ)
    (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → BeamL2Space d} (hF : ContinuousOn F (Icc 0 T))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F s).toL2 n)
      (beamModeCoeff d (beamMildVel A d v₀ v₁ F t) n) (Icc 0 T) t := by
  have hL : HasFDerivWithinAt (beamModeCoeffCLM d n) (beamModeCoeffCLM d n) Set.univ
      ((beamMildSol A d v₀ v₁ F t).toL2) :=
    (beamModeCoeffCLM d n).hasFDerivWithinAt
  have hcomp := hL.comp_hasDerivWithinAt t
    (hasDerivWithinAt_beamMildSol_toL2 hA d v₀ v₁ hT hF ht) (mapsTo_univ _ _)
  simpa [Function.comp_def, beamModeCoeffCLM_apply] using hcomp

/-- Second-order modal regularity of `beamMildSol`: each modal projection `c_n` is `C²` on
`[0, T]` (`0 < T`). -/
theorem beamModeCoeff_beamMildSol_contDiffOn {A : ℝ} (hA : 0 < A) (d : ℕ)
    (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) {T : ℝ} (hT : 0 < T)
    {F : ℝ → BeamL2Space d} (hF : ContinuousOn F (Icc 0 T)) (n : ℕ) :
    ContDiffOn ℝ 2 (fun t ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F t).toL2 n) (Icc 0 T) := by
  have hu : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have h0 : DifferentiableOn ℝ (fun t ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F t).toL2 n)
      (Icc 0 T) := fun t ht ↦
    (hasDerivWithinAt_beamModeCoeff_beamMildSol hA d v₀ v₁ hT.le hF n ht).differentiableWithinAt
  have hd1 : EqOn (derivWithin (fun t ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F t).toL2 n)
      (Icc 0 T)) (fun t ↦ beamModeCoeff d (beamMildVel A d v₀ v₁ F t) n) (Icc 0 T) :=
    fun t ht ↦ (hasDerivWithinAt_beamModeCoeff_beamMildSol hA d v₀ v₁ hT.le hF n ht).derivWithin
      (hu t ht)
  have h1 : DifferentiableOn ℝ
      (derivWithin (fun t ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F t).toL2 n) (Icc 0 T))
      (Icc 0 T) := fun t ht ↦
    ((hasDerivWithinAt_beamMildVel_mode hA d v₀ v₁ hT.le hF n ht).congr hd1
      (hd1 ht)).differentiableWithinAt
  have hd2 : EqOn
      (derivWithin (derivWithin (fun t ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F t).toL2 n)
        (Icc 0 T)) (Icc 0 T))
      (fun t ↦ beamModeCoeff d (F t) n -
        (beamFreq A n) ^ 2 • beamModeCoeff d (beamMildSol A d v₀ v₁ F t).toL2 n) (Icc 0 T) :=
    fun t ht ↦
      ((hasDerivWithinAt_beamMildVel_mode hA d v₀ v₁ hT.le hF n ht).congr hd1
        (hd1 ht)).derivWithin (hu t ht)
  have hcont2 : ContinuousOn
      (derivWithin (derivWithin (fun t ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F t).toL2 n)
        (Icc 0 T)) (Icc 0 T)) (Icc 0 T) := by
    refine ContinuousOn.congr ?_ hd2
    have hF_mode : ContinuousOn (fun t ↦ beamModeCoeff d (F t) n) (Icc 0 T) :=
      (beamModeCoeffCLM d n).continuous.comp_continuousOn hF
    have hu_mode : ContinuousOn (fun t ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F t).toL2 n)
        (Icc 0 T) := by
      have hc := ((beamModeCoeffCLM d n).comp (PinnedBeamEnergy.toL2CLM A d)).continuous
      have hsub := hc.comp_continuousOn (continuousOn_beamMildSol A d v₀ v₁ hT.le hF)
      exact hsub.congr fun t _ ↦ by
        simp [PinnedBeamEnergy.toL2CLM_apply, beamModeCoeffCLM_apply]
    exact hF_mode.sub (hu_mode.const_smul ((beamFreq A n) ^ 2))
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞ω) + 1) from rfl, contDiffOn_succ_iff_derivWithin hu]
  refine ⟨h0, by simp, ?_⟩
  rw [show (1 : ℕ∞ω) = ((0 : ℕ∞ω) + 1) from rfl, contDiffOn_succ_iff_derivWithin hu]
  refine ⟨h1, by simp, ?_⟩
  simpa [contDiffOn_zero] using hcont2

/-- Modal second-order ODE satisfied by `beamMildSol A d v₀ v₁ F` on `[0, T]` (`0 < T`):
`c_n''(t) + ω_n^2 c_n(t) = F̂_n(t)`. -/
theorem beamModeCoeff_beamMildSol_ode {A : ℝ} (hA : 0 < A) (d : ℕ)
    (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) {T : ℝ} (hT : 0 < T)
    {F : ℝ → BeamL2Space d} (hF : ContinuousOn F (Icc 0 T)) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin 2
        (fun s ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F s).toL2 n) (Icc 0 T) t +
      (beamFreq A n) ^ 2 • beamModeCoeff d (beamMildSol A d v₀ v₁ F t).toL2 n =
      beamModeCoeff d (F t) n := by
  have hu : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hd1 : EqOn (derivWithin (fun s ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F s).toL2 n)
      (Icc 0 T)) (fun s ↦ beamModeCoeff d (beamMildVel A d v₀ v₁ F s) n) (Icc 0 T) :=
    fun s hs ↦ (hasDerivWithinAt_beamModeCoeff_beamMildSol hA d v₀ v₁ hT.le hF n hs).derivWithin
      (hu s hs)
  have hdv := (hasDerivWithinAt_beamMildVel_mode hA d v₀ v₁ hT.le hF n ht).congr hd1 (hd1 ht)
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, hdv.derivWithin (hu t ht)]
  abel

private lemma modal_homogeneous_ode_uniqueness {freq : ℝ} (hfreq : 0 < freq) {T : ℝ}
    {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt c (derivWithin c (Icc 0 T) t) (Icc 0 T) t)
    (hc2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (derivWithin c (Icc 0 T))
      (-(freq ^ 2 • c t)) (Icc 0 T) t)
    (hc0 : c 0 = 0) (hd0 : derivWithin c (Icc 0 T) 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : c t = 0 := by
  let E : ℝ → ℝ := fun s ↦
    ⟪derivWithin c (Icc 0 T) s, derivWithin c (Icc 0 T) s⟫_ℝ + freq ^ 2 * ⟪c s, c s⟫_ℝ
  have hE_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt E 0 (Icc 0 T) s := fun s hs ↦ by
    have h1 : HasDerivWithinAt
        (fun u ↦ ⟪derivWithin c (Icc 0 T) u, derivWithin c (Icc 0 T) u⟫_ℝ)
        (-(2 * (freq ^ 2 * ⟪c s, derivWithin c (Icc 0 T) s⟫_ℝ))) (Icc 0 T) s := by
      have hd := HasDerivWithinAt.inner ℝ (hc2 s hs) (hc2 s hs)
      refine hd.congr_deriv ?_
      simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm (c s)]
      ring
    have h2 : HasDerivWithinAt (fun u ↦ freq ^ 2 * ⟪c u, c u⟫_ℝ)
        (2 * (freq ^ 2 * ⟪c s, derivWithin c (Icc 0 T) s⟫_ℝ)) (Icc 0 T) s := by
      have hd := (HasDerivWithinAt.inner ℝ (hc1 s hs) (hc1 s hs)).const_mul (freq ^ 2)
      refine hd.congr_deriv ?_
      simp only [real_inner_comm (c s)]
      ring
    exact (h1.add h2).congr_deriv (by ring)
  have hconst : E t = E 0 :=
    isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hE_deriv ht ⟨le_rfl, ht.1.trans ht.2⟩
  have hE0 : E 0 = 0 := by simp [E, hc0, hd0]
  have hEt : ‖derivWithin c (Icc 0 T) t‖ ^ 2 + freq ^ 2 * ‖c t‖ ^ 2 = 0 := by
    simpa [E, real_inner_self_eq_norm_sq] using hconst.trans hE0
  have hnn1 : 0 ≤ ‖derivWithin c (Icc 0 T) t‖ ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ freq ^ 2 * ‖c t‖ ^ 2 := by positivity
  have hsq0 : freq ^ 2 * ‖c t‖ ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hsq0 with hf0 | hc_norm
  · exact absurd (sq_eq_zero_iff.mp hf0) hfreq.ne'
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hc_norm)

/-- Uniqueness of modal weak beam solutions on `[0, T]` (`0 < T`): any curve
`u : ℝ → PinnedBeamEnergy A d` whose modal projections `c_n(t) = beamModeCoeff d (u t).toL2 n`
are `C²` on `[0, T]` solving `c_n''(t) + ω_n^2 c_n(t) = F̂_n(t)` with initial data
`c_n(0) = v₀̂_n` and `c_n'(0) = v₁̂_n` coincides identically with `beamMildSol A d v₀ v₁ F`
on `[0, T]`. -/
theorem eq_beamMildSol_of_modal_weak {A : ℝ} (hA : 0 < A) (d : ℕ)
    (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) {T : ℝ} (hT : 0 < T)
    {F : ℝ → BeamL2Space d} (hF : ContinuousOn F (Icc 0 T))
    (u : ℝ → PinnedBeamEnergy A d)
    (hreg : ∀ n : ℕ, ContDiffOn ℝ 2 (fun t ↦ beamModeCoeff d (u t).toL2 n) (Icc 0 T))
    (hode : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      iteratedDerivWithin 2 (fun s ↦ beamModeCoeff d (u s).toL2 n) (Icc 0 T) t +
        (beamFreq A n) ^ 2 • beamModeCoeff d (u t).toL2 n = beamModeCoeff d (F t) n)
    (hinit0 : ∀ n : ℕ, beamModeCoeff d (u 0).toL2 n = beamModeCoeff d v₀.toL2 n)
    (hinit1 : ∀ n : ℕ,
      derivWithin (fun s ↦ beamModeCoeff d (u s).toL2 n) (Icc 0 T) 0 = beamModeCoeff d v₁ n) :
    ∀ t ∈ Icc 0 T, u t = beamMildSol A d v₀ v₁ F t := by
  intro t ht
  apply PinnedBeamEnergy.ext; apply beamModeCoeff_injective d; ext n i
  have hu : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  let cᵤ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ beamModeCoeff d (u s).toL2 n
  let cₘ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ beamModeCoeff d (beamMildSol A d v₀ v₁ F s).toL2 n
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ cᵤ s - cₘ s
  have hcᵤ_diff : DifferentiableOn ℝ cᵤ (Icc 0 T) :=
    (hreg n).differentiableOn (by norm_num)
  have hcₘ_diff : DifferentiableOn ℝ cₘ (Icc 0 T) :=
    (beamModeCoeff_beamMildSol_contDiffOn hA d v₀ v₁ hT hF n).differentiableOn (by norm_num)
  have h1u : ContDiffOn ℝ 1 (derivWithin cᵤ (Icc 0 T)) (Icc 0 T) := by
    have hr : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) cᵤ (Icc 0 T) := hreg n
    exact ((contDiffOn_succ_iff_derivWithin hu).mp hr).2.2
  have h1m : ContDiffOn ℝ 1 (derivWithin cₘ (Icc 0 T)) (Icc 0 T) := by
    have hm : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) cₘ (Icc 0 T) :=
      beamModeCoeff_beamMildSol_contDiffOn hA d v₀ v₁ hT hF n
    exact ((contDiffOn_succ_iff_derivWithin hu).mp hm).2.2
  have hw1 : ∀ s ∈ Icc 0 T, HasDerivWithinAt w (derivWithin w (Icc 0 T) s) (Icc 0 T) s :=
    fun s hs ↦ ((hcᵤ_diff s hs).sub (hcₘ_diff s hs)).hasDerivWithinAt
  have hw2 : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (derivWithin w (Icc 0 T)) (-((beamFreq A n) ^ 2 • w s)) (Icc 0 T) s := by
    intro s hs
    have hd1 : DifferentiableWithinAt ℝ (derivWithin cᵤ (Icc 0 T)) (Icc 0 T) s :=
      (h1u.differentiableOn (by norm_num)) s hs
    have hd2 : DifferentiableWithinAt ℝ (derivWithin cₘ (Icc 0 T)) (Icc 0 T) s :=
      (h1m.differentiableOn (by norm_num)) s hs
    have hsub_deriv : EqOn (derivWithin w (Icc 0 T))
        (fun τ ↦ derivWithin cᵤ (Icc 0 T) τ - derivWithin cₘ (Icc 0 T) τ) (Icc 0 T) :=
      fun τ hτ ↦ derivWithin_sub (hcᵤ_diff τ hτ) (hcₘ_diff τ hτ)
    have hdiff_sub := (hd1.hasDerivWithinAt.sub hd2.hasDerivWithinAt).congr hsub_deriv
      (hsub_deriv hs)
    refine hdiff_sub.congr_deriv ?_
    have ho1 := hode n s hs
    have ho2 := beamModeCoeff_beamMildSol_ode hA d v₀ v₁ hT hF n hs
    have hid1 : derivWithin (derivWithin cᵤ (Icc 0 T)) (Icc 0 T) s =
        iteratedDerivWithin 2 cᵤ (Icc 0 T) s := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hid2 : derivWithin (derivWithin cₘ (Icc 0 T)) (Icc 0 T) s =
        iteratedDerivWithin 2 cₘ (Icc 0 T) s := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rw [hid1, hid2]
    have hsub_ode :
        (iteratedDerivWithin 2 cᵤ (Icc 0 T) s + (beamFreq A n) ^ 2 • cᵤ s) -
        (iteratedDerivWithin 2 cₘ (Icc 0 T) s + (beamFreq A n) ^ 2 • cₘ s) = 0 := by
      rw [ho1, ho2, sub_self]
    have heq0 : (iteratedDerivWithin 2 cᵤ (Icc 0 T) s - iteratedDerivWithin 2 cₘ (Icc 0 T) s) +
        (beamFreq A n) ^ 2 • (cᵤ s - cₘ s) = 0 := by
      rw [smul_sub]
      rw [← hsub_ode]
      abel
    exact eq_neg_iff_add_eq_zero.mpr heq0
  have hw0 : w 0 = 0 := by simp [w, cᵤ, cₘ, hinit0 n]
  have hdw0 : derivWithin w (Icc 0 T) 0 = 0 := by
    have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hdw : derivWithin w (Icc 0 T) 0 =
        derivWithin cᵤ (Icc 0 T) 0 - derivWithin cₘ (Icc 0 T) 0 :=
      derivWithin_sub (hcᵤ_diff 0 h0mem) (hcₘ_diff 0 h0mem)
    rw [hdw, hinit1 n]
    have hm0 : derivWithin cₘ (Icc 0 T) 0 = beamModeCoeff d v₁ n := by
      have hdm := (hasDerivWithinAt_beamModeCoeff_beamMildSol hA d v₀ v₁ hT.le hF n
        h0mem).derivWithin (hu 0 h0mem)
      simpa [cₘ] using hdm
    rw [hm0, sub_self]
  have hwt := modal_homogeneous_ode_uniqueness (beamFreq_pos hA n) hw1 hw2 hw0 hdw0 ht
  exact congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) (sub_eq_zero.mp hwt)

/-! ### Section 4: Standing-Wave Exact Formulas and Energy Conservation Witnesses -/

/-- Exact action of `beamCosOp` on the canonical `n`-th modal basis vector `beamEnergyMode`:
`beamCosOp A d t (beamEnergyMode hA d n i) = Real.cos (t * beamFreq A n) • beamEnergyMode hA d n i`.
-/
theorem beamCosOp_energyMode {A : ℝ} (hA : 0 < A) (d : ℕ) (n : ℕ) (i : Fin d) (t : ℝ) :
    beamCosOp A d t (beamEnergyMode hA d n i) =
      Real.cos (t * beamFreq A n) • beamEnergyMode hA d n i := by
  apply PinnedBeamEnergy.ext; apply beamModeCoeff_injective d; ext m j
  rw [beamModeCoeff_beamCosOp, PinnedBeamEnergy.toL2_smul, beamModeCoeff_smul,
    beamModeCoeff_beamEnergyMode]
  split_ifs with hmn
  · subst hmn; rfl
  · simp

/-- Exact action of `beamSinVelocityOp` on `beamEnergyMode hA d n i`:
`beamSinVelocityOp A d t (beamEnergyMode hA d n i) =
(-beamFreq A n * Real.sin (t * beamFreq A n)) • (beamEnergyMode hA d n i).toL2`. -/
theorem beamSinVelocityOp_energyMode {A : ℝ} (hA : 0 < A) (d : ℕ) (n : ℕ) (i : Fin d) (t : ℝ) :
    beamSinVelocityOp A d t (beamEnergyMode hA d n i) =
      (-beamFreq A n * Real.sin (t * beamFreq A n)) • (beamEnergyMode hA d n i).toL2 := by
  apply beamModeCoeff_injective d; ext m j
  rw [beamModeCoeff_beamSinVelocityOp, beamModeCoeff_smul, beamModeCoeff_beamEnergyMode]
  split_ifs with hmn
  · subst hmn; rfl
  · simp

/-- Exact modal energy conservation for the cosine propagator:
`‖beamCosOp A d t v₀‖_V² + ‖beamSinVelocityOp A d t v₀‖_{L²}² = ‖v₀‖_V²`. -/
theorem energy_conservation_beamCosOp (A : ℝ) (d : ℕ) (v₀ : PinnedBeamEnergy A d) (t : ℝ) :
    ‖beamCosOp A d t v₀‖ ^ 2 + ‖beamSinVelocityOp A d t v₀‖ ^ 2 = ‖v₀‖ ^ 2 := by
  rw [PinnedBeamEnergy.norm_sq_eq_tsum, ← tsum_norm_sq_beamModeCoeff,
    PinnedBeamEnergy.norm_sq_eq_tsum]
  have h1 : Summable (fun n : ℕ ↦
      (beamFreq A n * ‖beamModeCoeff d (beamCosOp A d t v₀).toL2 n‖) ^ 2) :=
    (beamCosOp A d t v₀).summable_energy
  have h2 : Summable (fun n : ℕ ↦ ‖beamModeCoeff d (beamSinVelocityOp A d t v₀) n‖ ^ 2) :=
    summable_norm_sq_beamModeCoeff d _
  rw [← h1.tsum_add h2]
  refine tsum_congr fun n ↦ ?_
  rw [beamModeCoeff_beamCosOp, beamModeCoeff_beamSinVelocityOp, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hid : (beamFreq A n * (|Real.cos (t * beamFreq A n)| * ‖beamModeCoeff d v₀.toL2 n‖)) ^ 2 +
      (|-beamFreq A n * Real.sin (t * beamFreq A n)| * ‖beamModeCoeff d v₀.toL2 n‖) ^ 2 =
      (Real.cos (t * beamFreq A n) ^ 2 + Real.sin (t * beamFreq A n) ^ 2) *
        (beamFreq A n * ‖beamModeCoeff d v₀.toL2 n‖) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, neg_mul, neg_sq, mul_pow]
    ring
  rw [hid, Real.cos_sq_add_sin_sq, one_mul]

/-- Exact energy conservation for the linear beam evolution `beamLinearSol A d v₀ v₁`:
`‖beamLinearSol A d v₀ v₁ t‖_V² + ‖beamLinearVel A d v₀ v₁ t‖_{L²}² = ‖v₀‖_V² + ‖v₁‖_{L²}²`
for `0 < A`. -/
theorem energy_conservation_beamLinearSol {A : ℝ} (hA : 0 < A) (d : ℕ)
    (v₀ : PinnedBeamEnergy A d) (v₁ : BeamL2Space d) (t : ℝ) :
    ‖beamLinearSol A d v₀ v₁ t‖ ^ 2 + ‖beamLinearVel A d v₀ v₁ t‖ ^ 2 =
      ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := by
  rw [PinnedBeamEnergy.norm_sq_eq_tsum, ← tsum_norm_sq_beamModeCoeff,
    PinnedBeamEnergy.norm_sq_eq_tsum, ← tsum_norm_sq_beamModeCoeff]
  have h1 : Summable (fun n : ℕ ↦
      (beamFreq A n * ‖beamModeCoeff d (beamLinearSol A d v₀ v₁ t).toL2 n‖) ^ 2) :=
    (beamLinearSol A d v₀ v₁ t).summable_energy
  have h2 : Summable (fun n : ℕ ↦ ‖beamModeCoeff d (beamLinearVel A d v₀ v₁ t) n‖ ^ 2) :=
    summable_norm_sq_beamModeCoeff d _
  have h3 : Summable (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d v₀.toL2 n‖) ^ 2) :=
    v₀.summable_energy
  have h4 : Summable (fun n : ℕ ↦ ‖beamModeCoeff d v₁ n‖ ^ 2) :=
    summable_norm_sq_beamModeCoeff d v₁
  rw [← h1.tsum_add h2, ← h3.tsum_add h4]
  refine tsum_congr fun n ↦ ?_
  have hpos : (beamFreq A n * ‖beamModeCoeff d (beamLinearSol A d v₀ v₁ t).toL2 n‖) ^ 2 =
      ‖Real.cos (t * beamFreq A n) • (beamFreq A n • beamModeCoeff d v₀.toL2 n) +
        Real.sin (t * beamFreq A n) • beamModeCoeff d v₁ n‖ ^ 2 := by
    have hveq : beamFreq A n • beamModeCoeff d (beamLinearSol A d v₀ v₁ t).toL2 n =
        Real.cos (t * beamFreq A n) • (beamFreq A n • beamModeCoeff d v₀.toL2 n) +
          Real.sin (t * beamFreq A n) • beamModeCoeff d v₁ n := by
      simp only [beamLinearSol, PinnedBeamEnergy.toL2_add, beamModeCoeff_add,
        beamModeCoeff_beamCosOp, beamModeCoeff_beamSinOp, smul_add, smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; rw [← mul_assoc, mul_inv_cancel₀ (beamFreq_pos hA n).ne', one_mul]
    rw [← hveq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (beamFreq_nonneg A n)]
  have hvel : ‖beamModeCoeff d (beamLinearVel A d v₀ v₁ t) n‖ ^ 2 =
      ‖(-Real.sin (t * beamFreq A n)) • (beamFreq A n • beamModeCoeff d v₀.toL2 n) +
        Real.cos (t * beamFreq A n) • beamModeCoeff d v₁ n‖ ^ 2 := by
    have hveq : beamModeCoeff d (beamLinearVel A d v₀ v₁ t) n =
        (-Real.sin (t * beamFreq A n)) • (beamFreq A n • beamModeCoeff d v₀.toL2 n) +
          Real.cos (t * beamFreq A n) • beamModeCoeff d v₁ n := by
      simp only [beamLinearVel, beamModeCoeff_add, beamModeCoeff_beamSinVelocityOp,
        beamModeCoeff_beamCosL2Op, smul_smul]
      congr 1; congr 1; ring
    rw [hveq]
  rw [hpos, hvel]
  have hx : ‖Real.cos (t * beamFreq A n) • (beamFreq A n • beamModeCoeff d v₀.toL2 n) +
      Real.sin (t * beamFreq A n) • beamModeCoeff d v₁ n‖ ^ 2 +
      ‖(-Real.sin (t * beamFreq A n)) • (beamFreq A n • beamModeCoeff d v₀.toL2 n) +
        Real.cos (t * beamFreq A n) • beamModeCoeff d v₁ n‖ ^ 2 =
      ‖beamFreq A n • beamModeCoeff d v₀.toL2 n‖ ^ 2 + ‖beamModeCoeff d v₁ n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have htrig := Real.cos_sq_add_sin_sq (t * beamFreq A n)
    rw [real_inner_comm (beamModeCoeff d v₁ n) (beamModeCoeff d v₀.toL2 n)]
    linear_combination
      (beamFreq A n ^ 2 * ⟪beamModeCoeff d v₀.toL2 n, beamModeCoeff d v₀.toL2 n⟫_ℝ +
        ⟪beamModeCoeff d v₁ n, beamModeCoeff d v₁ n⟫_ℝ) * htrig
  rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (beamFreq_nonneg A n)]

/-- Non-vacuity and non-stationarity witness: for `0 < A` and `0 < d`, the ground-state
standing wave `t ↦ beamCosOp A d t (beamEnergyMode hA d 0 0)` is strictly time-dependent
(not equal to its initial value at `t = Real.pi / beamFreq A 0`, where it flips sign). -/
theorem standingWave_not_constant {A : ℝ} (hA : 0 < A) {d : ℕ} (hd : 0 < d) :
    let e₀ : PinnedBeamEnergy A d := beamEnergyMode hA d 0 ⟨0, hd⟩
    beamCosOp A d (Real.pi / beamFreq A 0) e₀ = -e₀ ∧
      beamCosOp A d (Real.pi / beamFreq A 0) e₀ ≠ e₀ := by
  intro e₀
  have hpi : beamCosOp A d (Real.pi / beamFreq A 0) e₀ = -e₀ := by
    rw [beamCosOp_energyMode, div_mul_cancel₀ _ (beamFreq_pos hA 0).ne', Real.cos_pi,
      neg_one_smul]
  refine ⟨hpi, fun heq ↦ ?_⟩
  have hneg : e₀ = -e₀ := heq.symm.trans hpi
  have he0 : e₀ = 0 := by
    have h2 : (2 : ℝ) • e₀ = 0 := by
      rw [two_smul]
      calc e₀ + e₀ = e₀ + (-e₀) := by conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel e₀
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcoeff := congrArg (fun z : PinnedBeamEnergy A d ↦ beamModeCoeff d z.toL2 0 ⟨0, hd⟩) he0
  simp [e₀, beamModeCoeff_beamEnergyMode] at hcoeff

end LinearAndDuhamel

end PinnedBeam

end
