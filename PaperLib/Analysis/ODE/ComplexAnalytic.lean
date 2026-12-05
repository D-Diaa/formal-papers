module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Analytic.ConvergenceRadius

/-!
# Complex-Analytic Autonomous ODEs, Quadratic Vector Fields, and Disk Continuation

Cauchy's method of majorants, connected-domain uniqueness, uniform-radius quadratic power series
estimates, and finite-induction disk continuation under a priori norm bounds for autonomous
holomorphic ODEs `Z'(ζ) = P(Z(ζ))` on an arbitrary complex Banach space `E`.

## Main declarations

- `ODE.cauchyMajorantRadius`: explicit Cauchy majorant existence radius `r / (2 * M + 1)`.
- `ODE.exists_holomorphic_ode_sol_of_powerSeries_bound`,
  `ODE.exists_analyticAt_complex_ode_cauchy`: quantitative and local holomorphic Cauchy existence
  on complex Banach spaces.
- `ODE.eventuallyEq_of_hasDerivAt_complex_ode`, `ODE.exists_unique_analyticAt_complex_ode_cauchy`,
  `ODE.eqOn_of_hasDerivAt_complex_ode`: local germ and connected-domain uniqueness.
- `ODE.quadField`, `ODE.quadFieldSeries`, `ODE.hasFPowerSeriesOnBall_quadField`,
  `ODE.analyticAt_quadField`, `ODE.analyticOnNhd_quadField`: continuous quadratic vector fields
  and their exact finite-support multilinear power series.
- `ODE.quadMajorantBound`, `ODE.quadStepRadius`, `ODE.exists_holomorphic_sol_quadField_step`,
  `ODE.exists_holomorphic_sol_on_ball_of_apriori`: uniform majorant radius on bounded balls and
  finite-induction disk continuation under a priori bounds.
- `ODE.complex_exp_solves_linear_ode`, `ODE.exists_holomorphic_sol_on_ball_exp_witness`,
  `ODE.complex_riccati_inv_one_sub_sol_on_unit_ball`,
  `ODE.not_exists_holomorphic_riccati_sol_on_ball_two`: active positive and sharpness witnesses.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace ODE

/-! ### 1. Cauchy Majorant Radius and Banach-Space Formal Series Machinery -/

/-- Explicit Cauchy majorant radius `r / (2 * M + 1)` when `∀ k, ‖p k‖ * r ^ k ≤ M`. -/
noncomputable def cauchyMajorantRadius (M r : ℝ) : ℝ := r / (2 * M + 1)

/-- Definitional unfolding of `cauchyMajorantRadius`. -/
theorem cauchyMajorantRadius_def (M r : ℝ) : cauchyMajorantRadius M r = r / (2 * M + 1) := rfl

@[simp, grind =] theorem cauchyMajorantRadius_zero_right (M : ℝ) : cauchyMajorantRadius M 0 = 0 :=
  by simp [cauchyMajorantRadius]

@[simp, grind =] theorem cauchyMajorantRadius_zero_left (r : ℝ) : cauchyMajorantRadius 0 r = r :=
  by simp [cauchyMajorantRadius]

/-- `cauchyMajorantRadius M r` is strictly positive whenever `0 ≤ M` and `0 < r`. -/
theorem cauchyMajorantRadius_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    0 < cauchyMajorantRadius M r := by rw [cauchyMajorantRadius_def]; positivity

/-- `cauchyMajorantRadius M r` never exceeds `r` when `0 ≤ M` and `0 ≤ r`. -/
theorem cauchyMajorantRadius_le {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) :
    cauchyMajorantRadius M r ≤ r := by
  rw [cauchyMajorantRadius_def]; exact div_le_self hr (by linarith)

/-- `cauchyMajorantRadius M r` lies strictly inside `r / (2 * M)` whenever `0 < M` and `0 < r`. -/
theorem cauchyMajorantRadius_lt_div_two_mul {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    cauchyMajorantRadius M r < r / (2 * M) := by
  rw [cauchyMajorantRadius_def]; exact div_lt_div_of_pos_left hr (by positivity) (by linarith)

section MajorantHelpers

private def vecSeries (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) : FormalMultilinearSeries 𝕜 𝕜 E :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n) (a n)

private lemma vecSeries_apply_ones (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (n : ℕ) :
    vecSeries 𝕜 a n (fun _ ↦ (1 : 𝕜)) = a n := by simp [vecSeries]

private lemma vecSeries_apply_const (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (n : ℕ) (z : 𝕜) :
    vecSeries 𝕜 a n (fun _ ↦ z) = z ^ n • a n := by simp [vecSeries]

private lemma norm_vecSeries (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (n : ℕ) :
    ‖vecSeries 𝕜 a n‖ = ‖a n‖ := by simp [vecSeries]

private lemma vecSeries_applyComposition_ones (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) {n : ℕ} (c : Composition n) :
    (vecSeries 𝕜 a).applyComposition c (fun _ ↦ (1 : 𝕜)) = fun i ↦ a (c.blocksFun i) := by
  ext i; simp [FormalMultilinearSeries.applyComposition, vecSeries]

private lemma vecSeries_comp_apply_ones {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E)
    (a : ℕ → E) (n : ℕ) : (p.comp (vecSeries 𝕜 a)) n (fun _ ↦ (1 : 𝕜)) =
      ∑ c : Composition n, p c.length (fun i ↦ a (c.blocksFun i)) := by
  simp [FormalMultilinearSeries.comp, vecSeries_applyComposition_ones]

private noncomputable def cauchyPrefix {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E) : ℕ → (ℕ → E)
  | 0 => fun _ ↦ 0
  | n + 1 => let prev := cauchyPrefix p n
    fun k ↦ if k = n + 1 then
      (((n + 1 : ℕ) : 𝕜)⁻¹) • ∑ c : Composition n, p c.length (fun i ↦ prev (c.blocksFun i))
    else prev k

private noncomputable def cauchyCoeff {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E) (n : ℕ) : E :=
  cauchyPrefix p n n

private lemma cauchyPrefix_eq_of_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E) :
    ∀ {n k : ℕ}, k ≤ n → cauchyPrefix p n k = cauchyCoeff p k
  | 0, k, hk => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | n + 1, k, hk => by
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · simp only [cauchyPrefix, hkn, ↓reduceIte]
      exact cauchyPrefix_eq_of_le p (Nat.le_of_lt_succ (lt_of_le_of_ne hk hkn))

private lemma cauchyCoeff_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E) :
    cauchyCoeff p 0 = 0 := rfl

private lemma cauchyCoeff_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E) (n : ℕ) :
    cauchyCoeff p (n + 1) = (((n + 1 : ℕ) : 𝕜)⁻¹) •
      ∑ c : Composition n, p c.length (fun i ↦ cauchyCoeff p (c.blocksFun i)) := by
  change cauchyPrefix p (n + 1) (n + 1) = _; simp only [cauchyPrefix, ↓reduceIte]
  exact congrArg _ (Finset.sum_congr rfl fun c _ ↦
    congrArg (p c.length) (funext fun i ↦ cauchyPrefix_eq_of_le p (c.blocksFun_le i)))

private lemma nat_smul_cauchyCoeff_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E)
    (n : ℕ) : (n + 1) • cauchyCoeff p (n + 1) =
      (p.comp (vecSeries 𝕜 (cauchyCoeff p))) n (fun _ ↦ (1 : 𝕜)) := by
  rw [cauchyCoeff_succ, vecSeries_comp_apply_ones, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]

private noncomputable def majorantSeries (M r : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun k ↦ M / r ^ k)

private lemma majorantSeries_apply (M r : ℝ) (k : ℕ) (v : Fin k → ℝ) :
    majorantSeries M r k v = (M / r ^ k) * ∏ i, v i := by
  simp [majorantSeries, FormalMultilinearSeries.ofScalars, List.prod_ofFn]

private lemma majorantSeries_hasFPowerSeriesOnBall {M r : ℝ} (hr : 0 < r) :
    HasFPowerSeriesOnBall (fun y : ℝ ↦ M / (1 - y / r)) (majorantSeries M r) 0 ‖r‖ₑ := by
  have h2 := (Real.one_div_sub_hasFPowerSeriesOnBall_zero hr.ne').const_smul (c := M * r)
  have hser : (M * r) • FormalMultilinearSeries.ofScalars ℝ (fun n ↦ (r ^ (n + 1))⁻¹) =
      majorantSeries M r := by
    rw [← FormalMultilinearSeries.ofScalars_smul]; congr 1; ext n
    simp only [Pi.smul_apply, smul_eq_mul, pow_succ, mul_inv, div_eq_mul_inv]; field_simp [hr.ne']
  rw [hser] at h2; refine h2.congr fun y hy ↦ ?_; simp only [Pi.smul_apply, smul_eq_mul]
  have hy' : |y| < r := by
    simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Real.norm_of_nonneg hr.le,
      Real.norm_eq_abs] using hy
  have hsub : r - y ≠ 0 := by linarith [(abs_lt.mp hy').2]
  field_simp [hr.ne', hsub]

private noncomputable def majorantSol (M r : ℝ) (t : ℝ) : ℝ :=
  r * (1 - (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))

private lemma majorantSol_zero (M r : ℝ) : majorantSol M r 0 = 0 := by simp [majorantSol]

private lemma majorantSol_lt_of_lt {M r t : ℝ} (hM : 0 < M) (hr : 0 < r)
    (ht : t < r / (2 * M)) : majorantSol M r t < r := by
  have hmul : 2 * M * t < r := (lt_div_iff₀' (by positivity : 0 < 2 * M)).mp ht
  have hinner : 0 < 1 - 2 * M * t / r := by linarith [(div_lt_one hr).mpr hmul]
  have hrpow : 0 < (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hinner _
  dsimp [majorantSol]; nlinarith

private lemma majorantSol_hasDerivAt {M r t : ℝ} (hr : 0 < r) (ht : 0 < 1 - 2 * M * t / r) :
    HasDerivAt (majorantSol M r) (M / (1 - majorantSol M r t / r)) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 - 2 * M * s / r) (-(2 * M / r)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 * M / r) * s) (2 * M / r) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * M / r)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - (2 * M / r) * s) (0 - 2 * M / r) t :=
      (hasDerivAt_const t (1 : ℝ)).sub h1
    convert h2 using 1
    · ext s; ring
    · ring
  have hrpow := hinner.rpow_const (p := (1 : ℝ) / 2) (Or.inl ht.ne')
  have hmul := ((hasDerivAt_const t (1 : ℝ)).sub hrpow).const_mul r
  have hexp : (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2 - 1) =
      ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show ((1 : ℝ) / 2 - 1 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht.le]
  have hdenom : 1 - majorantSol M r t / r = (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2) := by
    simp only [majorantSol]; field_simp [hr.ne']; ring
  have hval : r * (0 - -(2 * M / r) * ((1 : ℝ) / 2) * (1 - 2 * M * t / r) ^ ((1 : ℝ) / 2 - 1)) =
      M / (1 - majorantSol M r t / r) := by
    rw [hdenom, hexp, zero_sub, neg_mul, neg_mul, neg_neg, div_eq_mul_inv]
    calc r * (2 * M / r * ((1 : ℝ) / 2) * ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹)
        = (r * (2 * M / r) * ((1 : ℝ) / 2)) * ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹ := by ring
      _ = M * ((1 - 2 * M * t / r) ^ ((1 : ℝ) / 2))⁻¹ := by congr 1; field_simp [hr.ne']
  rw [← hval]; exact hmul

private lemma exists_hasFPowerSeriesOnBall_majorantSol {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    ∃ S : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesOnBall (majorantSol M r) S 0 (ENNReal.ofReal (r / (2 * M))) := by
  let u : ℝ →L[ℝ] ℝ := (-(2 * M / r)) • ContinuousLinearMap.id ℝ ℝ
  have hbin : HasFPowerSeriesOnBall (fun x : ℝ ↦ (1 + x) ^ ((1 : ℝ) / 2))
      (binomialSeries ℝ ((1 : ℝ) / 2)) (u 0) 1 := by
    rw [map_zero]; exact Real.one_add_rpow_hasFPowerSeriesOnBall_zero
  have hcomp := hbin.compContinuousLinearMap
  have hu_norm : ‖u‖ₑ = ENNReal.ofReal (2 * M / r) := by
    rw [← ofReal_norm]; congr 1; simp [u, norm_smul, abs_of_pos hM, abs_of_pos hr]
  have hrad_eq : (1 : ℝ≥0∞) / ‖u‖ₑ = ENNReal.ofReal (r / (2 * M)) := by
    rw [hu_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1; field_simp [hM.ne', hr.ne']
  rw [hrad_eq] at hcomp
  have hconst : HasFPowerSeriesOnBall (fun _ : ℝ ↦ (1 : ℝ))
      (constFormalMultilinearSeries ℝ ℝ (1 : ℝ)) 0 (ENNReal.ofReal (r / (2 * M))) :=
    hasFPowerSeriesOnBall_const.mono (ENNReal.ofReal_pos.mpr (by positivity)) le_top
  refine ⟨_, ((hconst.sub hcomp).const_smul (c := r)).congr fun t _ ↦ ?_⟩
  simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, u, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, majorantSol]
  congr 1; congr 1; congr 1; ring

private lemma hasFPowerSeriesOnBall_majorantSol_eq_vecSeries {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    HasFPowerSeriesOnBall (majorantSol M r)
      (vecSeries ℝ (cauchyCoeff (majorantSeries M r))) 0 (ENNReal.ofReal (r / (2 * M))) := by
  obtain ⟨q, hq_ball⟩ := exists_hasFPowerSeriesOnBall_majorantSol hM hr
  have hq : HasFPowerSeriesAt (majorantSol M r) q 0 := hq_ball.hasFPowerSeriesAt
  have hq0 : q 0 (fun _ ↦ 0) = 0 := by rw [hq.coeff_zero, majorantSol_zero]
  have hmaj : HasFPowerSeriesAt (fun y : ℝ ↦ M / (1 - y / r)) (majorantSeries M r)
      (majorantSol M r 0) := by
    rw [majorantSol_zero]
    exact (majorantSeries_hasFPowerSeriesOnBall (M := M) hr).hasFPowerSeriesAt
  have hcomp : HasFPowerSeriesAt (fun t : ℝ ↦ M / (1 - majorantSol M r t / r))
      ((majorantSeries M r).comp q) 0 := hmaj.comp hq
  have hderiv : HasFPowerSeriesAt (deriv (majorantSol M r))
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries q.derivSeries) 0 := by
    have happ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall hq_ball.fderiv
    have hfun : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ (majorantSol M r) =
        deriv (majorantSol M r) := by ext t; rfl
    rw [hfun] at happ; exact happ.hasFPowerSeriesAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (majorantSol M r) t = M / (1 - majorantSol M r t / r) := by
    have hcont : Continuous (fun t : ℝ ↦ 1 - 2 * M * t / r) := by fun_prop
    have hopen : IsOpen {t : ℝ | 0 < 1 - 2 * M * t / r} := isOpen_lt continuous_const hcont
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) ∈ {t : ℝ | 0 < 1 - 2 * M * t / r})] with t ht
    exact (majorantSol_hasDerivAt hr ht).deriv
  have hseries_eq := hderiv.eq_formalMultilinearSeries_of_eventually hcomp hev
  have hq_eq : ∀ n, q n (fun _ ↦ (1 : ℝ)) = cauchyCoeff (majorantSeries M r) n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · rw [cauchyCoeff_zero, show (fun _ : Fin 0 ↦ (1 : ℝ)) = fun _ ↦ 0 from
          funext fun i ↦ Fin.elim0 i, hq0]
      · have hstep := congrArg (fun S : FormalMultilinearSeries ℝ ℝ ℝ ↦ S m (fun _ ↦ (1 : ℝ)))
          hseries_eq
        simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousLinearMap.apply_apply] at hstep
        rw [q.derivSeries_apply_diag m 1] at hstep
        have hrhs : ((majorantSeries M r).comp q) m (fun _ ↦ (1 : ℝ)) =
            ∑ c : Composition m, majorantSeries M r c.length
              (fun i ↦ cauchyCoeff (majorantSeries M r) (c.blocksFun i)) := by
          simp only [FormalMultilinearSeries.comp, sum_apply,
            FormalMultilinearSeries.compAlongComposition_apply]
          refine Finset.sum_congr rfl fun c _ ↦ congrArg (majorantSeries M r c.length) ?_
          ext i; exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))
        rw [hrhs, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hstep
        rw [cauchyCoeff_succ, smul_eq_mul, Nat.cast_add, Nat.cast_one, ← hstep]
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
  have hq_vec : q = vecSeries ℝ (cauchyCoeff (majorantSeries M r)) := by
    ext n; rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (q n), hq_eq n]; rfl
  rwa [hq_vec] at hq_ball

private lemma cauchyCoeff_majorant_nonneg {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    ∀ n, 0 ≤ cauchyCoeff (majorantSeries M r) n := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [cauchyCoeff_zero]
    · rw [cauchyCoeff_succ, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun c _ ↦ ?_)
      rw [majorantSeries_apply]
      exact mul_nonneg (div_nonneg hM (pow_nonneg hr.le _)) (Finset.prod_nonneg fun i _ ↦
        ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i)))

private lemma norm_cauchyCoeff_le_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : FormalMultilinearSeries ℂ E E} {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hp : ∀ k, ‖p k‖ * r ^ k ≤ M) : ∀ n, ‖cauchyCoeff p n‖ ≤ cauchyCoeff (majorantSeries M r) n :=
  fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [cauchyCoeff_zero, cauchyCoeff_zero, norm_zero]
    · rw [cauchyCoeff_succ, cauchyCoeff_succ, norm_smul, norm_inv, Complex.norm_natCast,
        smul_eq_mul]
      refine mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)) (by positivity)
      rw [majorantSeries_apply]
      calc ‖p c.length (fun i ↦ cauchyCoeff p (c.blocksFun i))‖
          ≤ ‖p c.length‖ * ∏ i, ‖cauchyCoeff p (c.blocksFun i)‖ := (p c.length).le_opNorm _
        _ ≤ (M / r ^ c.length) * ∏ i, cauchyCoeff (majorantSeries M r) (c.blocksFun i) := by
          refine mul_le_mul ((le_div_iff₀ (pow_pos hr _)).2 (hp c.length)) ?_
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (div_nonneg hM (pow_nonneg hr.le _))
          gcongr with i _; exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))

private lemma exists_holomorphic_ode_sol_zero_of_powerSeries_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {P : E → E} {p : FormalMultilinearSeries ℂ E E} {r₀ : ℝ≥0∞} {M r : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hr₀ : ENNReal.ofReal r ≤ r₀)
    (hp : HasFPowerSeriesOnBall P p 0 r₀) (hbound : ∀ k, ‖p k‖ * r ^ k ≤ M) :
    ∃ Z : ℂ → E, Z 0 = 0 ∧ AnalyticOnNhd ℂ Z (Metric.ball 0 (cauchyMajorantRadius M r)) ∧
      (∀ ζ ∈ Metric.ball 0 (cauchyMajorantRadius M r), ‖Z ζ‖ < r) ∧
      ∀ ζ ∈ Metric.ball 0 (cauchyMajorantRadius M r), HasDerivAt Z (P (Z ζ)) ζ := by
  let q : FormalMultilinearSeries ℂ ℂ E := vecSeries ℂ (cauchyCoeff p)
  let bSeries : FormalMultilinearSeries ℝ ℝ ℝ := vecSeries ℝ (cauchyCoeff (majorantSeries M r))
  have hmaj_ball := hasFPowerSeriesOnBall_majorantSol_eq_vecSeries hM hr
  let ρ : ℝ := cauchyMajorantRadius M r
  have hρ_pos : 0 < ρ := cauchyMajorantRadius_pos hM.le hr
  have hρ_lt : ρ < r / (2 * M) := cauchyMajorantRadius_lt_div_two_mul hM hr
  let ρ_mid : ℝ := (ρ + r / (2 * M)) / 2
  have hρ_mid_pos : 0 < ρ_mid := by dsimp [ρ_mid]; linarith
  have hρ_lt_mid : ρ < ρ_mid := by dsimp [ρ_mid]; linarith
  have hρ_mid_lt : ρ_mid < r / (2 * M) := by dsimp [ρ_mid]; linarith
  let ρ_nn : ℝ≥0 := ⟨ρ_mid, hρ_mid_pos.le⟩
  have hρ_coe : (ρ_nn : ℝ≥0∞) = ENNReal.ofReal ρ_mid :=
    (ENNReal.ofReal_eq_coe_nnreal hρ_mid_pos.le).symm
  have hρ_nn_lt : ((1 * ρ_nn : ℝ≥0) : ℝ≥0∞) < bSeries.radius := by
    rw [one_mul, hρ_coe]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hρ_mid_lt).trans_le hmaj_ball.r_le
  have hrad_ge : (ρ_nn : ℝ≥0∞) ≤ q.radius := by
    refine FormalMultilinearSeries.le_radius_of_norm_le_mul_pow (c := 1) (r := ρ_nn)
      (p := bSeries) (q := q) (fun n ↦ ?_) hρ_nn_lt
    simp only [NNReal.coe_one, one_pow, one_mul, q, bSeries, norm_vecSeries,
      Real.norm_of_nonneg (cauchyCoeff_majorant_nonneg hM.le hr n)]
    exact norm_cauchyCoeff_le_majorant hM.le hr hbound n
  have hρ_lt_qrad : ENNReal.ofReal ρ < q.radius := by
    refine (?_ : ENNReal.ofReal ρ < (ρ_nn : ℝ≥0∞)).trans_le hrad_ge
    rw [hρ_coe]; exact (ENNReal.ofReal_lt_ofReal_iff hρ_mid_pos).mpr hρ_lt_mid
  have hq_rad_pos : 0 < q.radius := (ENNReal.ofReal_pos.mpr hρ_pos).trans hρ_lt_qrad
  have hZ_ball : HasFPowerSeriesOnBall q.sum q 0 (ENNReal.ofReal ρ) :=
    (q.hasFPowerSeriesOnBall hq_rad_pos).mono (ENNReal.ofReal_pos.mpr hρ_pos) hρ_lt_qrad.le
  have hZ0 : q.sum 0 = 0 := by
    rw [← hZ_ball.coeff_zero (fun _ ↦ (1 : ℂ)),
      show q 0 (fun _ ↦ (1 : ℂ)) = cauchyCoeff p 0 from vecSeries_apply_ones ℂ (cauchyCoeff p) 0]
    exact cauchyCoeff_zero p
  have hmem_eball : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ, ζ ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) := by
    intro ζ hζ; rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr (by simpa [Metric.mem_ball] using hζ)
  have hZ_an : AnalyticOnNhd ℂ q.sum (Metric.ball 0 ρ) := fun ζ hζ ↦
    hZ_ball.analyticAt_of_mem (hmem_eball ζ hζ)
  have hZ_norm : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ, ‖q.sum ζ‖ < r := by
    intro ζ hζ
    have hζ_lt_maj : ‖ζ‖ < r / (2 * M) :=
      (by simpa [Metric.mem_ball] using hζ : ‖ζ‖ < ρ).trans hρ_lt
    have hζ_real_eball : ‖ζ‖ ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal (r / (2 * M))) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg ζ)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hζ_lt_maj
    have hsum_maj : HasSum (fun n ↦ ‖ζ‖ ^ n * cauchyCoeff (majorantSeries M r) n)
        (majorantSol M r ‖ζ‖) := by
      simpa only [zero_add, bSeries, vecSeries_apply_const, smul_eq_mul] using
        hmaj_ball.hasSum hζ_real_eball
    have hsum_q : HasSum (fun n ↦ ζ ^ n • cauchyCoeff p n) (q.sum ζ) := by
      simpa only [zero_add, q, vecSeries_apply_const] using hZ_ball.hasSum (hmem_eball ζ hζ)
    have hterm_le : ∀ n, ‖ζ ^ n • cauchyCoeff p n‖ ≤
        ‖ζ‖ ^ n * cauchyCoeff (majorantSeries M r) n := fun n ↦ by
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_left (norm_cauchyCoeff_le_majorant hM.le hr hbound n)
        (pow_nonneg (norm_nonneg ζ) n)
    have hsumm_norm := hsum_maj.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    calc ‖q.sum ζ‖ = ‖∑' n, ζ ^ n • cauchyCoeff p n‖ := by rw [hsum_q.tsum_eq]
      _ ≤ ∑' n, ‖ζ ^ n • cauchyCoeff p n‖ := norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' n, ‖ζ‖ ^ n * cauchyCoeff (majorantSeries M r) n :=
          hsumm_norm.tsum_le_tsum hterm_le hsum_maj.summable
      _ = majorantSol M r ‖ζ‖ := hsum_maj.tsum_eq
      _ < r := majorantSol_lt_of_lt hM hr hζ_lt_maj
  have hderiv_ball : HasFPowerSeriesOnBall (deriv q.sum)
      ((ContinuousLinearMap.apply ℂ E (1 : ℂ)).compFormalMultilinearSeries q.derivSeries) 0
      (ENNReal.ofReal ρ) := by
    have happ := (ContinuousLinearMap.apply ℂ E (1 : ℂ)).comp_hasFPowerSeriesOnBall hZ_ball.fderiv
    have hfun : (ContinuousLinearMap.apply ℂ E (1 : ℂ)) ∘ fderiv ℂ q.sum = deriv q.sum := by
      ext ζ; rfl
    rwa [hfun] at happ
  have hderiv_an : AnalyticOnNhd ℂ (deriv q.sum) (Metric.ball 0 ρ) := fun ζ hζ ↦
    hderiv_ball.analyticAt_of_mem (hmem_eball ζ hζ)
  have hcomp_an : AnalyticOnNhd ℂ (fun ζ ↦ P (q.sum ζ)) (Metric.ball 0 ρ) := fun ζ hζ ↦ by
    have hmemP : q.sum ζ ∈ Metric.eball (0 : E) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (hZ_norm ζ hζ)).trans_le hr₀
    exact (hp.analyticAt_of_mem hmemP).comp (hZ_an ζ hζ)
  have hP_at : HasFPowerSeriesAt P p (q.sum 0) := by rw [hZ0]; exact hp.hasFPowerSeriesAt
  have hcomp_at : HasFPowerSeriesAt (fun ζ ↦ P (q.sum ζ)) (p.comp q) 0 :=
    hP_at.comp hZ_ball.hasFPowerSeriesAt
  have hseries_eq :
      (ContinuousLinearMap.apply ℂ E (1 : ℂ)).compFormalMultilinearSeries q.derivSeries =
        p.comp q := by
    ext n
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self
      (((ContinuousLinearMap.apply ℂ E (1 : ℂ)).compFormalMultilinearSeries q.derivSeries) n),
      ← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self ((p.comp q) n)]
    congr 1
    simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply, q.derivSeries_apply_diag n 1]
    rw [show q (n + 1) (fun _ ↦ (1 : ℂ)) = cauchyCoeff p (n + 1) from
      vecSeries_apply_ones ℂ (cauchyCoeff p) (n + 1)]
    exact congrArg (ContinuousMultilinearMap.mkPiRing ℂ (Fin n)) (nat_smul_cauchyCoeff_succ p n)
  have hev : deriv q.sum =ᶠ[𝓝 (0 : ℂ)] fun ζ ↦ P (q.sum ζ) := by
    have hd_at : HasFPowerSeriesAt (deriv q.sum) (p.comp q) 0 := by
      rw [← hseries_eq]; exact hderiv_ball.hasFPowerSeriesAt
    obtain ⟨rd, hrd⟩ := hd_at
    obtain ⟨rc, hrc⟩ := hcomp_at
    refine Filter.mem_of_superset
      (Metric.eball_mem_nhds 0 (lt_min hrd.r_pos hrc.r_pos)) fun ζ hζ ↦ ?_
    have hd_sum : HasSum (fun n ↦ (p.comp q) n (fun _ ↦ ζ)) (deriv q.sum ζ) := by
      simpa using hrd.hasSum (Metric.eball_subset_eball (min_le_left _ _) hζ)
    have hc_sum : HasSum (fun n ↦ (p.comp q) n (fun _ ↦ ζ)) (P (q.sum ζ)) := by
      simpa using hrc.hasSum (Metric.eball_subset_eball (min_le_right _ _) hζ)
    exact hd_sum.unique hc_sum
  have heqOn : EqOn (deriv q.sum) (fun ζ ↦ P (q.sum ζ)) (Metric.ball 0 ρ) :=
    hderiv_an.eqOn_of_preconnected_of_eventuallyEq hcomp_an (convex_ball 0 ρ).isPreconnected
      (Metric.mem_ball_self hρ_pos) hev
  refine ⟨q.sum, hZ0, hZ_an, hZ_norm, fun ζ hζ ↦ ?_⟩
  have hdeq : deriv q.sum ζ = P (q.sum ζ) := heqOn hζ
  rw [← hdeq]; exact (hZ_an ζ hζ).differentiableAt.hasDerivAt

end MajorantHelpers

/-! ### 2. Local Holomorphic Cauchy Existence and Connected-Domain Uniqueness -/

section LocalCauchyAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Quantitative Cauchy majorant existence for autonomous complex-analytic ODEs**: if `P : E → E`
on a complex Banach space `E` has power series `p` on `Metric.eball w₀ r₀` with
`ENNReal.ofReal r ≤ r₀` (`0 < r`) and `∀ k, ‖p k‖ * r ^ k ≤ M` (`0 < M`), then for any `z₀ : ℂ`
there exists `Z : ℂ → E` analytic on `Metric.ball z₀ (cauchyMajorantRadius M r)` with `Z z₀ = w₀`,
`Z ζ ∈ Metric.ball w₀ r`, and `HasDerivAt Z (P (Z ζ)) ζ` throughout that ball. -/
theorem exists_holomorphic_ode_sol_of_powerSeries_bound [CompleteSpace E]
    {P : E → E} {p : FormalMultilinearSeries ℂ E E} {w₀ : E} {r₀ : ℝ≥0∞} {M r : ℝ} {z₀ : ℂ}
    (hr : 0 < r) (hM : 0 < M) (hr₀ : ENNReal.ofReal r ≤ r₀) (hp : HasFPowerSeriesOnBall P p w₀ r₀)
    (hbound : ∀ k, ‖p k‖ * r ^ k ≤ M) :
    ∃ Z : ℂ → E, Z z₀ = w₀ ∧ AnalyticOnNhd ℂ Z (Metric.ball z₀ (cauchyMajorantRadius M r)) ∧
      (∀ ζ ∈ Metric.ball z₀ (cauchyMajorantRadius M r), Z ζ ∈ Metric.ball w₀ r) ∧
      ∀ ζ ∈ Metric.ball z₀ (cauchyMajorantRadius M r), HasDerivAt Z (P (Z ζ)) ζ := by
  have hp0 : HasFPowerSeriesOnBall (fun y : E ↦ P (w₀ + y)) p 0 r₀ :=
    ⟨hp.r_le, hp.r_pos, fun {y} hy ↦ by simpa only [zero_add] using hp.hasSum hy⟩
  obtain ⟨Z₀, hZ₀0, hZ₀_an, hZ₀_norm, hZ₀_ode⟩ :=
    exists_holomorphic_ode_sol_zero_of_powerSeries_bound hr hM hr₀ hp0 hbound
  let ρ : ℝ := cauchyMajorantRadius M r
  have hmem : ∀ {ζ : ℂ}, ζ ∈ Metric.ball z₀ ρ → ζ - z₀ ∈ Metric.ball (0 : ℂ) ρ := fun hζ ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hζ
  refine ⟨fun ζ ↦ w₀ + Z₀ (ζ - z₀), by simp [hZ₀0],
    fun ζ hζ ↦ analyticAt_const.add
      ((hZ₀_an (ζ - z₀) (hmem hζ)).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl),
    fun ζ hζ ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hZ₀_norm _ (hmem hζ),
    fun ζ hζ ↦ ?_⟩
  have h1 : HasDerivAt (fun s ↦ Z₀ (s - z₀)) (P (w₀ + Z₀ (ζ - z₀))) ζ := by
    simpa [Function.comp_def] using
      (hZ₀_ode (ζ - z₀) (hmem hζ)).scomp ζ ((hasDerivAt_id ζ).sub_const z₀)
  exact h1.const_add w₀

/-- **Local holomorphic Cauchy existence**: if `P : E → E` is complex-analytic at `w₀` on a complex
Banach space `E`, then for any `z₀ : ℂ` there exist `δ > 0` and `Z : ℂ → E` with `Z z₀ = w₀`,
`AnalyticOnNhd ℂ Z (Metric.ball z₀ δ)`, and `∀ ζ ∈ Metric.ball z₀ δ, HasDerivAt Z (P (Z ζ)) ζ`. -/
theorem exists_analyticAt_complex_ode_cauchy [CompleteSpace E] {P : E → E} {z₀ : ℂ} {w₀ : E}
    (hP : AnalyticAt ℂ P w₀) :
    ∃ δ > 0, ∃ Z : ℂ → E, Z z₀ = w₀ ∧ AnalyticOnNhd ℂ Z (Metric.ball z₀ δ) ∧
      ∀ ζ ∈ Metric.ball z₀ δ, HasDerivAt Z (P (Z ζ)) ζ := by
  obtain ⟨p, r₀, hp⟩ := hP
  obtain ⟨r_nn, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr_real : 0 < (r_nn : ℝ) := NNReal.coe_pos.mpr (by exact_mod_cast hr_pos)
  obtain ⟨M, hM_pos, hM_bound⟩ := p.norm_mul_pow_le_of_lt_radius (hr_lt.trans_le hp.r_le)
  have hr_le : ENNReal.ofReal (r_nn : ℝ) ≤ r₀ :=
    (ENNReal.ofReal_eq_coe_nnreal r_nn.coe_nonneg).trans_le hr_lt.le
  obtain ⟨Z, hZ0, hZ_an, -, hZ_ode⟩ := exists_holomorphic_ode_sol_of_powerSeries_bound
    (z₀ := z₀) hr_real hM_pos hr_le hp hM_bound
  exact ⟨cauchyMajorantRadius M r_nn, cauchyMajorantRadius_pos hM_pos.le hr_real, Z, hZ0, hZ_an,
    hZ_ode⟩

/-- **Local germ uniqueness**: any two local solutions of `Z'(ζ) = P(Z(ζ))` near `z₀` agreeing at
`z₀` coincide near `z₀` whenever `P` is complex-analytic at `Z₁ z₀`. -/
theorem eventuallyEq_of_hasDerivAt_complex_ode {P : E → E} {Z₁ Z₂ : ℂ → E} {z₀ : ℂ}
    (hZ₀ : Z₁ z₀ = Z₂ z₀) (hP : AnalyticAt ℂ P (Z₁ z₀))
    (hZ₁ : ∀ᶠ ζ in 𝓝 z₀, HasDerivAt Z₁ (P (Z₁ ζ)) ζ)
    (hZ₂ : ∀ᶠ ζ in 𝓝 z₀, HasDerivAt Z₂ (P (Z₂ ζ)) ζ) : Z₁ =ᶠ[𝓝 z₀] Z₂ := by
  obtain ⟨K, V, hV_mem, hlip⟩ := hP.hasStrictFDerivAt.exists_lipschitzOnWith
  have hmem₁ : ∀ᶠ ζ in 𝓝 z₀, Z₁ ζ ∈ V := hZ₁.self_of_nhds.continuousAt.eventually hV_mem
  have hmem₂ : ∀ᶠ ζ in 𝓝 z₀, Z₂ ζ ∈ V := hZ₂.self_of_nhds.continuousAt.eventually (hZ₀ ▸ hV_mem)
  obtain ⟨ε, hε_pos, hball⟩ :=
    Metric.eventually_nhds_iff.mp ((hZ₁.and hZ₂).and (hmem₁.and hmem₂))
  filter_upwards [Metric.ball_mem_nhds z₀ hε_pos] with ζ hζ
  have hζ_norm : ‖ζ - z₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
  let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * (ζ - z₀)
  have hγ_dist : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) z₀ < ε := fun t ht ↦ by
    rw [dist_eq_norm]
    simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hζ_norm)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (ζ - z₀) t := fun t ↦ by
    simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (ζ - z₀)).const_add z₀
  let v : E → E := fun x ↦ (ζ - z₀) • P x
  have hv_lip : LipschitzOnWith (‖ζ - z₀‖₊ * K) v V := fun x hx y hy ↦ by
    calc edist (v x) (v y) = ‖ζ - z₀‖ₑ * edist (P x) (P y) := by
          rw [eDist_eq_eNorm_sub, ← smul_sub, eNorm_smul, eDist_eq_eNorm_sub]
      _ ≤ ‖ζ - z₀‖ₑ * (K * edist x y) := mul_le_mul_right (hlip hx hy) _
      _ = ↑(‖ζ - z₀‖₊ * K) * edist x y := by rw [ENNReal.coe_mul, eNorm_eq_nnNorm, mul_assoc]
  have htraj : ∀ {Z : ℂ → E}, (∀ w, dist w z₀ < ε → HasDerivAt Z (P (Z w)) w) →
      ContinuousOn (fun t ↦ Z (γ t)) (Icc 0 1) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ Z (γ s)) (v (Z (γ t))) (Ici t) t := by
    intro Z hZ
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ Z (γ s)) (v (Z (γ t))) t := fun t ht ↦ by
      simpa [Function.comp_def, v] using (hZ (γ t) (hγ_dist t ht)).scomp t (hγ_deriv t)
    exact ⟨fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt,
      fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt⟩
  have h₁ := htraj fun w hw ↦ (hball hw).1.1
  have h₂ := htraj fun w hw ↦ (hball hw).1.2
  have h0 := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ ↦ v) (s := fun _ ↦ V) (K := ‖ζ - z₀‖₊ * K) (a := 0) (b := 1) (δ := 0)
    (fun _ _ ↦ hv_lip) h₁.1 h₁.2
    (fun t ht ↦ (hball (hγ_dist t (Ico_subset_Icc_self ht))).2.1) h₂.1 h₂.2
    (fun t ht ↦ (hball (hγ_dist t (Ico_subset_Icc_self ht))).2.2)
    (by simp [γ, hZ₀]) 1 ⟨zero_le_one, le_rfl⟩
  simp only [γ, Complex.ofReal_one, one_mul, add_sub_cancel, zero_mul] at h0
  exact dist_le_zero.mp h0

/-- **Local germ existence and uniqueness**: if `P : E → E` is complex-analytic at `w₀` on a complex
Banach space `E`, then `Z' = P ∘ Z`, `Z z₀ = w₀` admits a unique analytic germ at `z₀`. -/
theorem exists_unique_analyticAt_complex_ode_cauchy [CompleteSpace E] {P : E → E} {z₀ : ℂ} {w₀ : E}
    (hP : AnalyticAt ℂ P w₀) :
    ∃ Z : ℂ → E, AnalyticAt ℂ Z z₀ ∧ Z z₀ = w₀ ∧ (∀ᶠ ζ in 𝓝 z₀, HasDerivAt Z (P (Z ζ)) ζ) ∧
      ∀ Z' : ℂ → E, Z' z₀ = w₀ → (∀ᶠ ζ in 𝓝 z₀, HasDerivAt Z' (P (Z' ζ)) ζ) → Z' =ᶠ[𝓝 z₀] Z := by
  obtain ⟨δ, hδ, Z, hZz₀, hZ_an, hZ_ode⟩ := exists_analyticAt_complex_ode_cauchy (z₀ := z₀) hP
  have hball_mem : Metric.ball z₀ δ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ
  refine ⟨Z, hZ_an z₀ (Metric.mem_ball_self hδ), hZz₀,
    Filter.mem_of_superset hball_mem hZ_ode, fun Z' hZ'z₀ hZ'_ode ↦ ?_⟩
  exact eventuallyEq_of_hasDerivAt_complex_ode (hZ'z₀.trans hZz₀.symm)
    (hZ'z₀.symm ▸ hP) hZ'_ode (Filter.mem_of_superset hball_mem hZ_ode)

/-- **Connected-domain uniqueness**: if `U ⊆ ℂ` is open and preconnected, `z₀ ∈ U`, `Z₁ z₀ = Z₂ z₀`,
both `Z₁` and `Z₂` solve `Z' = P ∘ Z` on `U`, and `P` is complex-analytic along `Z₁(U)`, then
`EqOn Z₁ Z₂ U`. -/
theorem eqOn_of_hasDerivAt_complex_ode {P : E → E} {Z₁ Z₂ : ℂ → E} {U : Set ℂ} {z₀ : ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hz₀ : z₀ ∈ U) (hZ₀ : Z₁ z₀ = Z₂ z₀)
    (hZ₁ : ∀ ζ ∈ U, HasDerivAt Z₁ (P (Z₁ ζ)) ζ) (hZ₂ : ∀ ζ ∈ U, HasDerivAt Z₂ (P (Z₂ ζ)) ζ)
    (hP : ∀ ζ ∈ U, AnalyticAt ℂ P (Z₁ ζ)) : EqOn Z₁ Z₂ U := by
  let S : Set U := {x : U | Z₁ x = Z₂ x}
  have hZ₁_cont : ContinuousOn Z₁ U := fun ζ hζ ↦ (hZ₁ ζ hζ).continuousAt.continuousWithinAt
  have hZ₂_cont : ContinuousOn Z₂ U := fun ζ hζ ↦ (hZ₂ ζ hζ).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := isClosed_eq hZ₁_cont.domRestrict hZ₂_cont.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro x hx; have hU_nhds : U ∈ 𝓝 (x : ℂ) := hU_open.mem_nhds x.2
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventuallyEq_of_hasDerivAt_complex_ode
      hx (hP x x.2) (Filter.mem_of_superset hU_nhds hZ₁) (Filter.mem_of_superset hU_nhds hZ₂))
    exact Filter.mem_of_superset
      ((isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hε))
      fun y hy ↦ hball hy
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU_conn
  have huniv : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨z₀, hz₀⟩, hZ₀⟩
  intro ζ hζ; have hmem : (⟨ζ, hζ⟩ : U) ∈ S := by rw [huniv]; trivial
  exact hmem
end LocalCauchyAndUniqueness

/-! ### 3. Continuous Quadratic Vector Fields and Finite-Induction Disk Continuation -/

section QuadraticDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (c : E) (L : E →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] E)

/-- Continuous quadratic polynomial vector field `P(x) = c + L x + Q x x` on `E`. -/
def quadField (x : E) : E := c + L x + Q x x

/-- Definitional unfolding of `quadField`. -/
theorem quadField_def : quadField c L Q = fun x ↦ c + L x + Q x x := rfl

@[simp, grind =] theorem quadField_apply (x : E) : quadField c L Q x = c + L x + Q x x := rfl

/-- Explicit degree-2 formal multilinear series of `quadField c L Q` at `w₀ : E`. -/
noncomputable def quadFieldSeries (w₀ : E) : FormalMultilinearSeries ℂ E E
  | 0 => ContinuousMultilinearMap.uncurry0 ℂ E (quadField c L Q w₀)
  | 1 => (continuousMultilinearCurryFin1 ℂ E E).symm (L + Q w₀ + Q.flip w₀)
  | 2 => (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin 2 ↦ E) E).symm
      (((continuousMultilinearCurryFin1 ℂ E E).symm.toLinearIsometry.toContinuousLinearMap).comp Q)
  | _ + 3 => 0

/-- Definitional unfolding of `quadFieldSeries`. -/
theorem quadFieldSeries_def (w₀ : E) (k : ℕ) :
    quadFieldSeries c L Q w₀ k = match k with
      | 0 => ContinuousMultilinearMap.uncurry0 ℂ E (quadField c L Q w₀)
      | 1 => (continuousMultilinearCurryFin1 ℂ E E).symm (L + Q w₀ + Q.flip w₀)
      | 2 => (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin 2 ↦ E) E).symm
          (((continuousMultilinearCurryFin1 ℂ E E).symm.toLinearIsometry.toContinuousLinearMap).comp
            Q)
      | _ + 3 => 0 := rfl

@[simp, grind =] theorem quadFieldSeries_zero (w₀ : E) :
    quadFieldSeries c L Q w₀ 0 = ContinuousMultilinearMap.uncurry0 ℂ E (quadField c L Q w₀) := rfl

@[simp, grind =] theorem quadFieldSeries_one (w₀ : E) :
    quadFieldSeries c L Q w₀ 1 =
      (continuousMultilinearCurryFin1 ℂ E E).symm (L + Q w₀ + Q.flip w₀) := rfl

@[simp, grind =] theorem quadFieldSeries_two_apply (w₀ : E) (v : Fin 2 → E) :
    quadFieldSeries c L Q w₀ 2 v = Q (v 0) (v 1) := rfl

@[simp, grind =] theorem quadFieldSeries_add_three (w₀ : E) (n : ℕ) :
    quadFieldSeries c L Q w₀ (n + 3) = 0 := rfl

/-- `quadField c L Q` admits the global power series `quadFieldSeries c L Q w₀` (`r₀ = ⊤`). -/
theorem hasFPowerSeriesOnBall_quadField (w₀ : E) :
    HasFPowerSeriesOnBall (quadField c L Q) (quadFieldSeries c L Q w₀) w₀ ⊤ where
  r_le := by
    rw [(quadFieldSeries c L Q w₀).radius_eq_top_of_forall_image_add_eq_zero 3 fun _ ↦ rfl]
  r_pos := ENNReal.coe_lt_top
  hasSum := fun {y} _ ↦ by
    refine (hasSum_nat_add_iff' 3).mp ?_
    simp only [quadFieldSeries_add_three, zero_apply, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, quadFieldSeries_zero, ContinuousMultilinearMap.uncurry0_apply,
      quadFieldSeries_one, continuousMultilinearCurryFin1_symm_apply, add_apply,
      ContinuousLinearMap.flip_apply, quadFieldSeries_two_apply, quadField_apply, map_add]
    convert hasSum_zero (α := E) using 1; abel

/-- `quadField c L Q` is complex-analytic at every `w₀ : E`. -/
theorem analyticAt_quadField (w₀ : E) : AnalyticAt ℂ (quadField c L Q) w₀ :=
  (hasFPowerSeriesOnBall_quadField c L Q w₀).analyticAt

/-- `quadField c L Q` is complex-analytic on every `s : Set E`. -/
theorem analyticOnNhd_quadField (s : Set E) : AnalyticOnNhd ℂ (quadField c L Q) s :=
  fun w _ ↦ analyticAt_quadField c L Q w

/-- Uniform Cauchy majorant bound `‖c‖ + (B + 1) * ‖L‖ + (B + 1) ^ 2 * ‖Q‖ + 1` on `‖w₀‖ ≤ B`. -/
noncomputable def quadMajorantBound (B : ℝ) : ℝ := ‖c‖ + (B + 1) * ‖L‖ + (B + 1) ^ 2 * ‖Q‖ + 1

/-- Definitional unfolding of `quadMajorantBound`. -/
theorem quadMajorantBound_def (B : ℝ) :
    quadMajorantBound c L Q B = ‖c‖ + (B + 1) * ‖L‖ + (B + 1) ^ 2 * ‖Q‖ + 1 := rfl

/-- `quadMajorantBound c L Q B` is strictly positive whenever `0 ≤ B`. -/
theorem quadMajorantBound_pos {B : ℝ} (hB : 0 ≤ B) : 0 < quadMajorantBound c L Q B := by
  rw [quadMajorantBound_def]; positivity

/-- Whenever `0 ≤ B` and `‖w₀‖ ≤ B`, `‖quadFieldSeries c L Q w₀ k‖ ≤ quadMajorantBound c L Q B`. -/
theorem norm_quadFieldSeries_le_quadMajorantBound {w₀ : E} {B : ℝ} (hB : 0 ≤ B) (hw₀ : ‖w₀‖ ≤ B)
    (k : ℕ) : ‖quadFieldSeries c L Q w₀ k‖ ≤ quadMajorantBound c L Q B := by
  rw [quadMajorantBound_def]
  match k with
  | 0 =>
    rw [quadFieldSeries_zero, ← continuousMultilinearCurryFin0_symm_apply,
      LinearIsometryEquiv.norm_map, quadField_apply]
    have hL : ‖L w₀‖ ≤ ‖L‖ * B := (L.le_opNorm w₀).trans (by gcongr)
    have hQ : ‖Q w₀ w₀‖ ≤ ‖Q‖ * B ^ 2 := by
      calc ‖Q w₀ w₀‖ ≤ (‖Q‖ * ‖w₀‖) * ‖w₀‖ := ((Q w₀).le_opNorm w₀).trans
              (mul_le_mul_of_nonneg_right (Q.le_opNorm w₀) (norm_nonneg w₀))
        _ ≤ (‖Q‖ * B) * B := by gcongr
        _ = ‖Q‖ * B ^ 2 := by ring
    have htri : ‖c + L w₀ + Q w₀ w₀‖ ≤ ‖c‖ + ‖L w₀‖ + ‖Q w₀ w₀‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith [norm_nonneg L, norm_nonneg Q]
  | 1 =>
    rw [quadFieldSeries_one, LinearIsometryEquiv.norm_map]
    have hop : ‖L + Q w₀ + Q.flip w₀‖ ≤ ‖L‖ + 2 * B * ‖Q‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      simp only [add_apply, ContinuousLinearMap.flip_apply]
      have htri : ‖L y + Q w₀ y + Q y w₀‖ ≤ ‖L y‖ + ‖Q w₀ y‖ + ‖Q y w₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hQ1 : ‖Q w₀ y‖ ≤ B * ‖Q‖ * ‖y‖ := by
        calc ‖Q w₀ y‖ ≤ (‖Q‖ * ‖w₀‖) * ‖y‖ := ((Q w₀).le_opNorm y).trans
                (mul_le_mul_of_nonneg_right (Q.le_opNorm w₀) (norm_nonneg y))
          _ ≤ (‖Q‖ * B) * ‖y‖ := by gcongr
          _ = B * ‖Q‖ * ‖y‖ := by ring
      have hQ2 : ‖Q y w₀‖ ≤ B * ‖Q‖ * ‖y‖ := by
        calc ‖Q y w₀‖ ≤ (‖Q‖ * ‖y‖) * B := ((Q y).le_opNorm w₀).trans
                (mul_le_mul (Q.le_opNorm y) hw₀ (norm_nonneg w₀) (by positivity))
          _ = B * ‖Q‖ * ‖y‖ := by ring
      nlinarith [L.le_opNorm y]
    nlinarith [norm_nonneg c, norm_nonneg L, norm_nonneg Q, sq_nonneg B]
  | 2 =>
    have h2 : ‖quadFieldSeries c L Q w₀ 2‖ ≤ ‖Q‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg Q) fun v ↦ ?_
      rw [quadFieldSeries_two_apply, Fin.prod_univ_two]
      calc ‖Q (v 0) (v 1)‖ ≤ (‖Q‖ * ‖v 0‖) * ‖v 1‖ := ((Q (v 0)).le_opNorm (v 1)).trans
              (mul_le_mul_of_nonneg_right (Q.le_opNorm (v 0)) (norm_nonneg (v 1)))
        _ = ‖Q‖ * (‖v 0‖ * ‖v 1‖) := by ring
    nlinarith [norm_nonneg c, norm_nonneg L, norm_nonneg Q, sq_nonneg B]
  | n + 3 => rw [quadFieldSeries_add_three, norm_zero]; positivity

/-- Uniform local holomorphic existence radius on `‖w₀‖ ≤ B`. -/
noncomputable def quadStepRadius (B : ℝ) : ℝ := cauchyMajorantRadius (quadMajorantBound c L Q B) 1

/-- Definitional unfolding of `quadStepRadius`. -/
theorem quadStepRadius_def (B : ℝ) :
    quadStepRadius c L Q B = cauchyMajorantRadius (quadMajorantBound c L Q B) 1 := rfl

/-- `quadStepRadius c L Q B` is strictly positive whenever `0 ≤ B`. -/
theorem quadStepRadius_pos {B : ℝ} (hB : 0 ≤ B) : 0 < quadStepRadius c L Q B :=
  cauchyMajorantRadius_pos (quadMajorantBound_pos c L Q hB).le zero_lt_one

/-- **Uniform-radius local holomorphic existence for continuous quadratic vector fields** on
`Metric.ball z₀ (quadStepRadius c L Q B)` from any `‖w₀‖ ≤ B` (`0 ≤ B`). -/
theorem exists_holomorphic_sol_quadField_step [CompleteSpace E]
    {w₀ : E} {B : ℝ} (z₀ : ℂ) (hB : 0 ≤ B) (hw₀ : ‖w₀‖ ≤ B) :
    ∃ Z : ℂ → E, Z z₀ = w₀ ∧ AnalyticOnNhd ℂ Z (Metric.ball z₀ (quadStepRadius c L Q B)) ∧
      ∀ ζ ∈ Metric.ball z₀ (quadStepRadius c L Q B),
        HasDerivAt Z (quadField c L Q (Z ζ)) ζ := by
  obtain ⟨Z, hZ0, hZ_an, -, hZ_ode⟩ := exists_holomorphic_ode_sol_of_powerSeries_bound
    (z₀ := z₀) (r := 1) (M := quadMajorantBound c L Q B) zero_lt_one
    (quadMajorantBound_pos c L Q hB) le_top (hasFPowerSeriesOnBall_quadField c L Q w₀)
    (fun k ↦ by
      rw [one_pow, mul_one]; exact norm_quadFieldSeries_le_quadMajorantBound c L Q hB hw₀ k)
  exact ⟨Z, hZ0, hZ_an, hZ_ode⟩
end QuadraticDefs

section QuadraticAndContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma exists_step_extension_on_ball {P : E → E} {w₀ : E} {r δ B : ℝ}
    (hP : ∀ x : E, AnalyticAt ℂ P x) (hr : 0 < r) (hδ : 0 < δ)
    (hstep : ∀ z : ℂ, ∀ w : E, ‖w‖ ≤ B →
      ∃ W : ℂ → E, W z = w ∧ AnalyticOnNhd ℂ W (Metric.ball z δ) ∧
        ∀ ξ ∈ Metric.ball z δ, HasDerivAt W (P (W ξ)) ξ)
    {Z_r : ℂ → E} (hZ_r0 : Z_r 0 = w₀)
    (hZ_r_ode : ∀ ζ ∈ Metric.ball 0 r, HasDerivAt Z_r (P (Z_r ζ)) ζ)
    (hZ_r_bound : ∀ ζ ∈ Metric.ball 0 r, ‖Z_r ζ‖ ≤ B) :
    ∃ Z_next : ℂ → E, Z_next 0 = w₀ ∧ AnalyticOnNhd ℂ Z_next (Metric.ball 0 (r + δ / 2)) ∧
      ∀ ζ ∈ Metric.ball 0 (r + δ / 2), HasDerivAt Z_next (P (Z_next ζ)) ζ := by
  classical
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hsum_pos : 0 < r + δ / 2 := add_pos hr hhalf_pos
  have hexists_W : ∀ z : ℂ, ∃ W : ℂ → E, (z ∈ Metric.ball (0 : ℂ) r →
      W z = Z_r z ∧ AnalyticOnNhd ℂ W (Metric.ball z δ) ∧
        ∀ ξ ∈ Metric.ball z δ, HasDerivAt W (P (W ξ)) ξ) := fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) r
    · obtain ⟨W, hW1, hW2, hW3⟩ := hstep z (Z_r z) (hZ_r_bound z hz)
      exact ⟨W, fun _ ↦ ⟨hW1, hW2, hW3⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ (hz h).elim⟩
  choose W hW using hexists_W
  have hW_eq_Zr : ∀ z ∈ Metric.ball (0 : ℂ) r,
      EqOn (W z) Z_r (Metric.ball 0 r ∩ Metric.ball z δ) := fun z hz ↦
    eqOn_of_hasDerivAt_complex_ode (isOpen_ball.inter isOpen_ball)
      ((convex_ball (0 : ℂ) r).inter (convex_ball z δ)).isPreconnected
      ⟨hz, Metric.mem_ball_self hδ⟩ (hW z hz).1
      (fun ξ hξ ↦ (hW z hz).2.2 ξ hξ.2) (fun ξ hξ ↦ hZ_r_ode ξ hξ.1) (fun _ _ ↦ hP _)
  have hW_overlap : ∀ {z₁ z₂ : ℂ}, z₁ ∈ Metric.ball (0 : ℂ) r → z₂ ∈ Metric.ball (0 : ℂ) r →
      ∀ ξ ∈ Metric.ball z₁ (δ / 2) ∩ Metric.ball z₂ (δ / 2), W z₁ ξ = W z₂ ξ := by
    intro z₁ z₂ hz₁ hz₂ ξ hξ; let m : ℂ := (z₁ + z₂) / 2
    have hz₁_norm : ‖z₁‖ < r := by simpa [Metric.mem_ball] using hz₁
    have hz₂_norm : ‖z₂‖ < r := by simpa [Metric.mem_ball] using hz₂
    have hξ₁ : ‖ξ - z₁‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hξ.1
    have hξ₂ : ‖ξ - z₂‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hξ.2
    have hdiff : ‖z₁ - z₂‖ < δ := by
      calc ‖z₁ - z₂‖ = ‖(z₁ - ξ) + (ξ - z₂)‖ := by congr 1; ring
        _ ≤ ‖z₁ - ξ‖ + ‖ξ - z₂‖ := norm_add_le _ _
        _ = ‖ξ - z₁‖ + ‖ξ - z₂‖ := by rw [norm_sub_rev]
        _ < δ := by linarith
    have hm_r : m ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖(z₁ + z₂) / 2‖ = ‖z₁ + z₂‖ / 2 := by simp
        _ ≤ (‖z₁‖ + ‖z₂‖) / 2 := by gcongr; exact norm_add_le z₁ z₂
        _ < r := by linarith
    have hm_1 : m ∈ Metric.ball z₁ (δ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, show m - z₁ = (z₂ - z₁) / 2 by dsimp [m]; ring]
      simp only [norm_div, Complex.norm_ofNat, norm_sub_rev z₂ z₁]; linarith
    have hm_2 : m ∈ Metric.ball z₂ (δ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, show m - z₂ = (z₁ - z₂) / 2 by dsimp [m]; ring]
      simp only [norm_div, Complex.norm_ofNat]; linarith
    have hm_eq : W z₁ m = W z₂ m :=
      (hW_eq_Zr z₁ hz₁ ⟨hm_r, Metric.ball_subset_ball (half_le_self hδ.le) hm_1⟩).trans
        (hW_eq_Zr z₂ hz₂ ⟨hm_r, Metric.ball_subset_ball (half_le_self hδ.le) hm_2⟩).symm
    exact eqOn_of_hasDerivAt_complex_ode (isOpen_ball.inter isOpen_ball)
      ((convex_ball z₁ (δ / 2)).inter (convex_ball z₂ (δ / 2))).isPreconnected ⟨hm_1, hm_2⟩ hm_eq
      (fun w hw ↦ (hW z₁ hz₁).2.2 w (Metric.ball_subset_ball (half_le_self hδ.le) hw.1))
      (fun w hw ↦ (hW z₂ hz₂).2.2 w (Metric.ball_subset_ball (half_le_self hδ.le) hw.2))
      (fun _ _ ↦ hP _) hξ
  let zc : ℂ → ℂ := fun ζ ↦ ((r / (r + δ / 2) : ℝ) : ℂ) * ζ
  have hzc_mem : ∀ ζ ∈ Metric.ball (0 : ℂ) (r + δ / 2),
      zc ζ ∈ Metric.ball (0 : ℂ) r ∧ ζ ∈ Metric.ball (zc ζ) (δ / 2) := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ < r + δ / 2 := by simpa [Metric.mem_ball] using hζ
    have hr1 : 0 < r / (r + δ / 2) := div_pos hr hsum_pos
    have hr2 : 0 < (δ / 2) / (r + δ / 2) := div_pos hhalf_pos hsum_pos
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      simp only [zc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1.le]
      exact (mul_lt_mul_of_pos_left hζ_norm hr1).trans_eq (div_mul_cancel₀ r hsum_pos.ne')
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : ζ - zc ζ = (((δ / 2) / (r + δ / 2) : ℝ) : ℂ) * ζ := by
        dsimp [zc]
        have h1 : (1 : ℝ) - r / (r + δ / 2) = (δ / 2) / (r + δ / 2) := by
          field_simp [hsum_pos.ne']; ring
        calc ζ - ((r / (r + δ / 2) : ℝ) : ℂ) * ζ
            = (((1 : ℝ) - r / (r + δ / 2) : ℝ) : ℂ) * ζ := by push_cast; ring
          _ = (((δ / 2) / (r + δ / 2) : ℝ) : ℂ) * ζ := by rw [h1]
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr2.le]
      exact (mul_lt_mul_of_pos_left hζ_norm hr2).trans_eq (div_mul_cancel₀ (δ / 2) hsum_pos.ne')
  let Z_next : ℂ → E := fun ζ ↦ if ζ ∈ Metric.ball (0 : ℂ) (r + δ / 2) then W (zc ζ) ζ else 0
  have hZ_next_eq_W : ∀ z ∈ Metric.ball (0 : ℂ) r,
      EqOn Z_next (W z) (Metric.ball z (δ / 2)) := fun z hz ξ hξ ↦ by
    have hξ_big : ξ ∈ Metric.ball (0 : ℂ) (r + δ / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hz_n : ‖z‖ < r := by simpa [Metric.mem_ball] using hz
      have hξ_n : ‖ξ - z‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hξ
      calc ‖ξ‖ = ‖z + (ξ - z)‖ := by congr 1; abel
        _ ≤ ‖z‖ + ‖ξ - z‖ := norm_add_le _ _
        _ < r + δ / 2 := add_lt_add hz_n hξ_n
    simp only [Z_next, hξ_big, ↓reduceIte]
    exact hW_overlap (hzc_mem ξ hξ_big).1 hz ξ ⟨(hzc_mem ξ hξ_big).2, hξ⟩
  have h0_r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hZ_next0 : Z_next 0 = w₀ := by
    rw [hZ_next_eq_W 0 h0_r (Metric.mem_ball_self hhalf_pos), (hW 0 h0_r).1, hZ_r0]
  have hlocal : ∀ ζ ∈ Metric.ball (0 : ℂ) (r + δ / 2),
      AnalyticAt ℂ Z_next ζ ∧ HasDerivAt Z_next (P (Z_next ζ)) ζ := fun ζ hζ ↦ by
    obtain ⟨hzc_r, hζ_in⟩ := hzc_mem ζ hζ
    have hWz := hW (zc ζ) hzc_r
    have hζ_in_δ : ζ ∈ Metric.ball (zc ζ) δ := Metric.ball_subset_ball (half_le_self hδ.le) hζ_in
    have hev : Z_next =ᶠ[𝓝 ζ] W (zc ζ) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hζ_in) (hZ_next_eq_W (zc ζ) hzc_r)
    refine ⟨(hWz.2.1 ζ hζ_in_δ).congr hev.symm, ?_⟩
    rw [hZ_next_eq_W (zc ζ) hzc_r hζ_in]; exact (hWz.2.2 ζ hζ_in_δ).congr_of_eventuallyEq hev
  exact ⟨Z_next, hZ_next0, fun ζ hζ ↦ (hlocal ζ hζ).1, fun ζ hζ ↦ (hlocal ζ hζ).2⟩

/-- **Disk continuation theorem for quadratic Banach-space ODEs under a priori bounds**: let
`P = quadField c L Q` on a complex Banach space `E`, `0 < R_star`, and `0 ≤ B` with `‖w₀‖ ≤ B`.
Suppose every holomorphic solution `Z` on any proper concentric subdisk `Metric.ball 0 r`
(`0 < r < R_star`) satisfying `Z 0 = w₀` and `Z' = P ∘ Z` obeys `‖Z ζ‖ ≤ B` on `Metric.ball 0 r`.
Then there exists a holomorphic solution `Z` on `Metric.ball 0 R_star` satisfying `Z 0 = w₀`,
`AnalyticOnNhd ℂ Z (Metric.ball 0 R_star)`, `HasDerivAt Z (P (Z ζ)) ζ`, and `‖Z ζ‖ ≤ B` throughout
`Metric.ball 0 R_star`, unique among solutions on `Metric.ball 0 R_star`. -/
theorem exists_holomorphic_sol_on_ball_of_apriori [CompleteSpace E]
    {c : E} {L : E →L[ℂ] E} {Q : E →L[ℂ] E →L[ℂ] E} {w₀ : E} {R_star B : ℝ}
    (hR : 0 < R_star) (hB : 0 ≤ B) (hw₀ : ‖w₀‖ ≤ B)
    (hapriori : ∀ r ∈ Ioo 0 R_star, ∀ Z : ℂ → E, AnalyticOnNhd ℂ Z (Metric.ball 0 r) → Z 0 = w₀ →
      (∀ ζ ∈ Metric.ball 0 r, HasDerivAt Z (quadField c L Q (Z ζ)) ζ) →
      ∀ ζ ∈ Metric.ball 0 r, ‖Z ζ‖ ≤ B) :
    ∃ Z : ℂ → E, Z 0 = w₀ ∧ AnalyticOnNhd ℂ Z (Metric.ball 0 R_star) ∧
      (∀ ζ ∈ Metric.ball 0 R_star, HasDerivAt Z (quadField c L Q (Z ζ)) ζ) ∧
      (∀ ζ ∈ Metric.ball 0 R_star, ‖Z ζ‖ ≤ B) ∧
      ∀ Z' : ℂ → E, Z' 0 = w₀ →
        (∀ ζ ∈ Metric.ball 0 R_star, HasDerivAt Z' (quadField c L Q (Z' ζ)) ζ) →
        EqOn Z' Z (Metric.ball 0 R_star) := by
  let δ : ℝ := quadStepRadius c L Q B; have hδ : 0 < δ := quadStepRadius_pos c L Q hB
  let step : ℝ := δ / 2; have hstep_pos : 0 < step := half_pos hδ
  have hk_sol : ∀ k : ℕ, ∃ Z : ℂ → E, Z 0 = w₀ ∧
      AnalyticOnNhd ℂ Z (Metric.ball 0 (min R_star (((k : ℝ) + 1) * step))) ∧
      ∀ ζ ∈ Metric.ball 0 (min R_star (((k : ℝ) + 1) * step)),
        HasDerivAt Z (quadField c L Q (Z ζ)) ζ := fun k ↦ by
    induction k with
    | zero =>
      obtain ⟨Z₀, hZ₀0, hZ₀_an, hZ₀_ode⟩ :=
        exists_holomorphic_sol_quadField_step c L Q (0 : ℂ) hB hw₀
      have hsub : Metric.ball (0 : ℂ) (min R_star ((((0 : ℕ) : ℝ) + 1) * step)) ⊆
          Metric.ball (0 : ℂ) δ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (by dsimp [step]; linarith))
      exact ⟨Z₀, hZ₀0, hZ₀_an.mono hsub, fun ζ hζ ↦ hZ₀_ode ζ (hsub hζ)⟩
    | succ k ih =>
      obtain ⟨Z_k, hZk0, hZk_an, hZk_ode⟩ := ih
      by_cases hreach : R_star ≤ ((k : ℝ) + 1) * step
      · have heq : min R_star ((((k + 1 : ℕ) : ℝ) + 1) * step) =
            min R_star (((k : ℝ) + 1) * step) := by
          rw [min_eq_left hreach, min_eq_left]; push_cast; linarith
        rw [heq]; exact ⟨Z_k, hZk0, hZk_an, hZk_ode⟩
      · push Not at hreach; rw [min_eq_right hreach.le] at hZk_an hZk_ode
        let r_k : ℝ := ((k : ℝ) + 1) * step; have hrk_pos : 0 < r_k := by positivity
        obtain ⟨Z_next, hZn0, hZn_an, hZn_ode⟩ := exists_step_extension_on_ball
          (analyticAt_quadField c L Q) hrk_pos hδ
          (fun z w hw ↦ exists_holomorphic_sol_quadField_step c L Q z hB hw)
          hZk0 hZk_ode (hapriori r_k ⟨hrk_pos, hreach⟩ Z_k hZk_an hZk0 hZk_ode)
        have hsub : Metric.ball (0 : ℂ) (min R_star ((((k + 1 : ℕ) : ℝ) + 1) * step)) ⊆
            Metric.ball (0 : ℂ) (r_k + δ / 2) :=
          Metric.ball_subset_ball
            ((min_le_right _ _).trans (by dsimp [r_k, step]; push_cast; linarith))
        exact ⟨Z_next, hZn0, hZn_an.mono hsub, fun ζ hζ ↦ hZn_ode ζ (hsub hζ)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (R_star / step)
  have hR_le : R_star ≤ ((N : ℝ) + 1) * step := by linarith [(div_lt_iff₀ hstep_pos).mp hN]
  obtain ⟨Z, hZ0, hZ_an, hZ_ode⟩ := hk_sol N; rw [min_eq_left hR_le] at hZ_an hZ_ode
  have hZ_bound : ∀ ζ ∈ Metric.ball (0 : ℂ) R_star, ‖Z ζ‖ ≤ B := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ < R_star := by simpa [Metric.mem_ball] using hζ
    let r : ℝ := (‖ζ‖ + R_star) / 2
    have hr_mem : r ∈ Ioo 0 R_star :=
      ⟨by dsimp [r]; linarith [norm_nonneg ζ], by dsimp [r]; linarith⟩
    have hsub : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) R_star :=
      Metric.ball_subset_ball hr_mem.2.le
    exact hapriori r hr_mem Z (hZ_an.mono hsub) hZ0 (fun ξ hξ ↦ hZ_ode ξ (hsub hξ)) ζ
      (by rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith)
  exact ⟨Z, hZ0, hZ_an, hZ_ode, hZ_bound, fun Z' hZ'0 hZ'_ode ↦
    eqOn_of_hasDerivAt_complex_ode isOpen_ball (convex_ball 0 R_star).isPreconnected
      (Metric.mem_ball_self hR) (hZ'0.trans hZ0.symm) hZ'_ode hZ_ode
      (fun _ _ ↦ analyticAt_quadField c L Q _)⟩

end QuadraticAndContinuation

/-! ### 4. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive global holomorphic witness (`Z' = Z`, `Z 0 = 1`)**: `Complex.exp` is entire, solves
`Z'(ζ) = quadField 0 (.id ℂ ℂ) 0 (Z ζ)` on `ℂ` with `Complex.exp 0 = 1`, and is unique on every
open preconnected neighborhood of `0`. -/
theorem complex_exp_solves_linear_ode :
    Complex.exp 0 = 1 ∧ AnalyticOnNhd ℂ Complex.exp univ ∧
    (∀ ζ : ℂ, HasDerivAt Complex.exp (quadField 0 (.id ℂ ℂ) 0 (Complex.exp ζ)) ζ) ∧
    ∀ U : Set ℂ, IsOpen U → IsPreconnected U → (0 : ℂ) ∈ U →
      ∀ Z : ℂ → ℂ, Z 0 = 1 → (∀ ζ ∈ U, HasDerivAt Z (Z ζ) ζ) → EqOn Z Complex.exp U := by
  refine ⟨Complex.exp_zero, Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ,
    fun ζ ↦ by simpa [quadField] using Complex.hasDerivAt_exp ζ, fun U hUo hUc h0 Z hZ0 hZ ↦ ?_⟩
  exact eqOn_of_hasDerivAt_complex_ode (P := fun w : ℂ ↦ w) hUo hUc h0
    (hZ0.trans Complex.exp_zero.symm) hZ (fun ζ _ ↦ Complex.hasDerivAt_exp ζ)
    (fun _ _ ↦ analyticAt_id)

/-- **Active witness for `exists_holomorphic_sol_on_ball_of_apriori`**: for every `R_star > 0`,
`Z' = Z`, `Z 0 = 1` satisfies `exists_holomorphic_sol_on_ball_of_apriori` on `Metric.ball 0 R_star`
with `B = Real.exp R_star`, yielding a bounded holomorphic solution equal to `Complex.exp`. -/
theorem exists_holomorphic_sol_on_ball_exp_witness {R_star : ℝ} (hR : 0 < R_star) :
    ∃ Z : ℂ → ℂ, Z 0 = 1 ∧ AnalyticOnNhd ℂ Z (Metric.ball 0 R_star) ∧
      (∀ ζ ∈ Metric.ball 0 R_star, HasDerivAt Z (quadField 0 (.id ℂ ℂ) 0 (Z ζ)) ζ) ∧
      (∀ ζ ∈ Metric.ball 0 R_star, ‖Z ζ‖ ≤ Real.exp R_star) ∧
      EqOn Z Complex.exp (Metric.ball 0 R_star) := by
  have hB : 0 ≤ Real.exp R_star := (Real.exp_pos R_star).le
  have hw₀ : ‖(1 : ℂ)‖ ≤ Real.exp R_star := by rw [norm_one]; exact Real.one_le_exp hR.le
  obtain ⟨Z, hZ0, hZ_an, hZ_ode, hZ_bound, hZ_uniq⟩ :=
    exists_holomorphic_sol_on_ball_of_apriori (c := (0 : ℂ)) (L := .id ℂ ℂ)
      (Q := (0 : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)) hR hB hw₀ (fun r hr W _ hW0 hW_ode ζ hζ ↦ by
        have heq : EqOn W Complex.exp (Metric.ball 0 r) :=
          eqOn_of_hasDerivAt_complex_ode (P := quadField 0 (.id ℂ ℂ) 0) isOpen_ball
            (convex_ball 0 r).isPreconnected (Metric.mem_ball_self hr.1)
            (hW0.trans Complex.exp_zero.symm) hW_ode
            (fun ξ _ ↦ by simpa [quadField] using Complex.hasDerivAt_exp ξ)
            (fun _ _ ↦ analyticAt_quadField _ _ _ _)
        rw [heq hζ, Complex.norm_exp]
        have hre : ζ.re < R_star := (Complex.re_le_norm ζ).trans_lt
          ((by simpa [Metric.mem_ball] using hζ : ‖ζ‖ < r).trans hr.2)
        exact Real.exp_le_exp.mpr hre.le)
  exact ⟨Z, hZ0, hZ_an, hZ_ode, hZ_bound, (hZ_uniq Complex.exp Complex.exp_zero
    fun ζ _ ↦ by simpa [quadField] using Complex.hasDerivAt_exp ζ).symm⟩

/-- **Riccati unit-disk solution (`Z' = Z ^ 2`, `Z 0 = 1`)**: `Z₀ ζ = (1 - ζ)⁻¹` is analytic on
`Metric.ball (0 : ℂ) 1`, solves `Z'(ζ) = quadField 0 0 (ContinuousLinearMap.mul ℂ ℂ) (Z ζ)` on
`Metric.ball 0 1` with `Z₀ 0 = 1`, and is the unique solution on `Metric.ball 0 1`. -/
theorem complex_riccati_inv_one_sub_sol_on_unit_ball :
    let Z₀ : ℂ → ℂ := fun ζ ↦ (1 - ζ)⁻¹
    Z₀ 0 = 1 ∧ AnalyticOnNhd ℂ Z₀ (Metric.ball 0 1) ∧
    (∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt Z₀ (quadField 0 0 (ContinuousLinearMap.mul ℂ ℂ) (Z₀ ζ)) ζ) ∧
    ∀ Z : ℂ → ℂ, Z 0 = 1 → (∀ ζ ∈ Metric.ball (0 : ℂ) 1, HasDerivAt Z (Z ζ ^ 2) ζ) →
      EqOn Z Z₀ (Metric.ball 0 1) := by
  intro Z₀
  have hne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - ζ ≠ 0 := fun ζ hζ hsub ↦ by
    obtain rfl : 1 = ζ := sub_eq_zero.mp hsub; simp at hζ
  have hderiv : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, HasDerivAt Z₀ (Z₀ ζ ^ 2) ζ := fun ζ hζ ↦ by
    convert ((hasDerivAt_id' ζ).const_sub (1 : ℂ)).inv (hne ζ hζ) using 1
    dsimp [Z₀]; have hnz := hne ζ hζ; field_simp [hnz]
  have hdiff : DifferentiableOn ℂ Z₀ (Metric.ball 0 1) :=
    fun ζ hζ ↦ (hderiv ζ hζ).differentiableAt.differentiableWithinAt
  refine ⟨by simp [Z₀], hdiff.analyticOnNhd isOpen_ball,
    fun ζ hζ ↦ by simpa [quadField, sq] using hderiv ζ hζ, fun Z hZ0 hZ ↦ ?_⟩
  exact eqOn_of_hasDerivAt_complex_ode (P := fun w : ℂ ↦ w ^ 2) isOpen_ball
    (convex_ball 0 1).isPreconnected (Metric.mem_ball_self zero_lt_one)
    (hZ0.trans (by simp [Z₀])) hZ hderiv
    (fun w _ ↦ (analyticAt_quadField (0 : ℂ) 0 (ContinuousLinearMap.mul ℂ ℂ) (Z w)).congr
      (Eventually.of_forall fun z ↦ by simp [quadField]; ring))

/-- **Sharpness counterexample (`Z' = Z ^ 2`, `Z 0 = 1` cannot extend to `Metric.ball 0 2`)**:
without an a priori norm bound, the quadratic Riccati equation `Z'(ζ) = Z(ζ) ^ 2` (`Z(0) = 1`)
admits no holomorphic solution on `Metric.ball (0 : ℂ) 2`. -/
theorem not_exists_holomorphic_riccati_sol_on_ball_two :
    ¬ ∃ Z : ℂ → ℂ, Z 0 = 1 ∧ ∀ ζ ∈ Metric.ball (0 : ℂ) 2, HasDerivAt Z (Z ζ ^ 2) ζ := by
  rintro ⟨Z, hZ0, hZ⟩
  obtain ⟨-, -, -, huniq⟩ := complex_riccati_inv_one_sub_sol_on_unit_ball
  have heq : EqOn Z (fun ζ : ℂ ↦ (1 - ζ)⁻¹) (Metric.ball 0 1) :=
    huniq Z hZ0 fun ζ hζ ↦ hZ ζ (Metric.ball_subset_ball (by norm_num) hζ)
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; norm_num
  let g : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * Z (t : ℂ)
  have hg_cont : ContinuousAt g 1 :=
    (continuousAt_const.sub Complex.continuous_ofReal.continuousAt).mul
      (ContinuousAt.comp (g := Z) (f := fun t : ℝ ↦ (t : ℂ))
        (by simpa using (hZ 1 h1_mem).continuousAt) Complex.continuous_ofReal.continuousAt)
  let u : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hu_tendsto : Tendsto u atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hgu_eq_one : ∀ n : ℕ, g (u n) = 1 := fun n ↦ by
    have hlt1 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hun_pos : 0 < u n := by dsimp [u]; linarith
    have hun_lt : u n < 1 := by dsimp [u]; linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
    have hun_ball : (u n : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hun_pos.le]
      exact hun_lt
    have hne : (1 : ℂ) - (u n : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    dsimp [g]; rw [heq hun_ball, mul_inv_cancel₀ hne]
  have ht0 : Tendsto (g ∘ u) atTop (𝓝 0) := by simpa [g] using hg_cont.tendsto.comp hu_tendsto
  have ht1 : Tendsto (g ∘ u) atTop (𝓝 1) := by simp [Function.comp_def, hgu_eq_one]
  exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

end Witnesses

end ODE
