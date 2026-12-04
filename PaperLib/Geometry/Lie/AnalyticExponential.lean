module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Exponential.LocalInverse
public import TauCeti.Geometry.Lie.Exponential.Smoothness

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Analytic.ConvergenceRadius
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Geometry.Manifold.ContMDiff.Analytic

/-!
# Real-Analytic Exponential, Logarithm, and Local BCH Germ on Analytic Lie Groups

This module proves that on any finite-dimensional real-analytic boundaryless Lie group `G`
(`[FiniteDimensional ℝ E] [LieGroup I ω G] [T2Space G] [BoundarylessManifold I G]`), the
exponential map `lieExp` is globally real-analytic (`C^ω`), the local logarithm `lieLog` is
real-analytic on an open neighborhood of `1 : G`, and the representative
`(X, Y) ↦ lieLog (lieExp X * lieExp Y)` of the local Baker--Campbell--Hausdorff germ is
real-analytic at `(0, 0)` under standard Lean axioms.

The analyticity of `lieExp` at `0` is deduced from a general Banach-space theorem in `namespace ODE`
for linear-in-parameter autonomous ordinary differential equations
`u'(t) = A (x₀ + u(t)) v`, `u(0) = 0`, where `A : F → E →L[ℝ] F` is real-analytic at `x₀` on an
arbitrary real Banach space `F` and normed parameter space `E`. Exploiting homogeneity of degree `1`
in `(t, v)`, we construct the formal multilinear series `q : FormalMultilinearSeries ℝ E F` of the
time-one flow recursively via `Composition n` and `ContinuousMultilinearMap.uncurryRight`, majorize
`‖q n‖` termwise against the scalar Cauchy majorant `w'(t) = M / (1 - w(t) / r)`, and propagate the
differential equation across `(-2, 2)` by real-analytic continuation.

## Main declarations

- `ODE.exists_analyticOnNhd_linear_param_ode`: existence, real-analyticity on an open ball around
  `0 : E`, Fréchet derivative `A x₀` at `0`, scaled trajectory ODE on `(-2, 2)`, and compact
  `[0, 1]` uniqueness for `u'(t) = A(x₀ + u(t)) v` on any real Banach space `F`.
- `ODE.analyticAt_zero_of_eventually_linear_param_ode`: germ criterion certifying `AnalyticAt ℝ Ψ 0`
  and `HasFDerivAt Ψ (A x₀) 0` for any map `Ψ : E → F` realized near `0` as the time-one value of a
  `[0, 1]`-solution to `γ'(t) = A (γ t) v`, `γ 0 = x₀`.
- `LieGroup.analyticAt_mulInvariantExpChart_zero`,
  `LieGroup.contMDiffAt_mulInvariantExp_modelSpace_zero_omega`,
  `LieGroup.contMDiff_mulInvariantExp_omega`: real-analyticity of `mulInvariantExpChart` at `0` and
  global `C^ω` regularity of `mulInvariantExp`.
- `LieGroup.contMDiff_lieExp_omega`, `LieGroup.analyticAt_extChartAt_lieExp_zero`: global `C^ω`
  regularity of `lieExp` and real-analyticity of its identity-chart coordinate representation at
  `0`.
- `LieGroup.analyticAt_mulInvariantLogChart_one`,
  `LieGroup.contMDiffAt_mulInvariantLog_one_omega`,
  `LieGroup.contMDiffAt_lieLog_one_omega`,
  `LieGroup.exists_isOpen_contMDiffOn_lieLog_omega`: local `C^ω` regularity of `lieLog` at `1` and
  on an open neighborhood `U` of `1` where `lieExp (lieLog g) = g`.
- `LieGroup.analyticAt_lieLocalBCH_representative`: real-analyticity at `(0, 0)` of the local
  Baker--Campbell--Hausdorff representative `(X, Y) ↦ lieLog (lieExp X * lieExp Y)`.
- `ODE.exists_linear_param_ode_matrix_exp_witness`,
  `LieGroup.units_matrix_fin_two_analytic_lieExp_witness`,
  `LieGroup.circle_analytic_lieExp_witness`: concrete non-degenerate witnesses on `2 × 2` matrices,
  the non-abelian `4`-dimensional Lie group `(Matrix (Fin 2) (Fin 2) ℝ)ˣ`, and the curved compact
  Lie group `Circle`.
-/

public section

open Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

/-! ### 1. Linear-in-Parameter Autonomous ODEs on Banach Spaces -/

namespace ODE

section LinearParamMajorant

private def scalarVecSeries (a : ℕ → ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)

private lemma norm_scalarVecSeries (a : ℕ → ℝ) (n : ℕ) : ‖scalarVecSeries a n‖ = ‖a n‖ := by
  simp [scalarVecSeries]

private noncomputable def majorantSeries (M r : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun k ↦ M / r ^ k)

private lemma majorantSeries_apply (M r : ℝ) (k : ℕ) (v : Fin k → ℝ) :
    majorantSeries M r k v = (M / r ^ k) * ∏ i, v i := by
  simp [majorantSeries, FormalMultilinearSeries.ofScalars, List.prod_ofFn]

private lemma majorantSeries_hasFPowerSeriesOnBall {M r : ℝ} (hr : 0 < r) :
    HasFPowerSeriesOnBall (fun y : ℝ ↦ M / (1 - y / r)) (majorantSeries M r) 0 ‖r‖ₑ := by
  have h1 : HasFPowerSeriesOnBall (fun y : ℝ ↦ 1 / (r - y))
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ (r ^ (n + 1))⁻¹) 0 ‖r‖ₑ :=
    Real.one_div_sub_hasFPowerSeriesOnBall_zero hr.ne'
  have h2 := h1.const_smul (c := M * r)
  have hser : (M * r) • FormalMultilinearSeries.ofScalars ℝ (fun n ↦ (r ^ (n + 1))⁻¹) =
      majorantSeries M r := by
    rw [← FormalMultilinearSeries.ofScalars_smul]
    congr 1
    ext n
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpow : r * (r ^ (n + 1))⁻¹ = (r ^ n)⁻¹ := by
      rw [pow_succ, mul_inv, mul_comm (r ^ n)⁻¹, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    calc
      M * r * (r ^ (n + 1))⁻¹ = M * (r * (r ^ (n + 1))⁻¹) := by ring
      _ = M * (r ^ n)⁻¹ := by rw [hpow]
      _ = M / r ^ n := by rw [div_eq_mul_inv]
  rw [hser] at h2
  refine h2.congr fun y hy ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have hrne : r ≠ 0 := hr.ne'
  have hsub : r - y ≠ 0 := by
    have hy' : |y| < r := by
      simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Real.norm_of_nonneg hr.le,
        Real.norm_eq_abs] using hy
    linarith [(abs_lt.mp hy').2]
  field_simp [hrne, hsub]

private noncomputable def scalarCauchyCoeff (M r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    ((n + 1 : ℝ)⁻¹) *
      ∑ c : Composition n,
        (M / r ^ c.length) *
          ∏ i : Fin c.length,
            have : c.blocksFun i < n + 1 := Nat.lt_succ_of_le (c.blocksFun_le i)
            scalarCauchyCoeff M r (c.blocksFun i)
termination_by n => n

private lemma scalarCauchyCoeff_zero (M r : ℝ) : scalarCauchyCoeff M r 0 = 0 := by
  rw [scalarCauchyCoeff]

private lemma scalarCauchyCoeff_succ (M r : ℝ) (n : ℕ) :
    scalarCauchyCoeff M r (n + 1) =
      ((n + 1 : ℝ)⁻¹) *
        ∑ c : Composition n,
          (M / r ^ c.length) * ∏ i : Fin c.length, scalarCauchyCoeff M r (c.blocksFun i) := by
  rw [scalarCauchyCoeff]

private lemma scalarCauchyCoeff_nonneg {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    ∀ n, 0 ≤ scalarCauchyCoeff M r n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [scalarCauchyCoeff_zero]
    · rw [scalarCauchyCoeff_succ]
      refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun c _ ↦ ?_)
      refine mul_nonneg (div_nonneg hM (pow_nonneg hr.le _)) (Finset.prod_nonneg fun i _ ↦ ?_)
      exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))

private lemma radius_scalarVecSeries_pos {M r : ℝ} (hr : 0 < r) :
    0 < (scalarVecSeries (scalarCauchyCoeff M r)).radius := by
  have hP : AnalyticAt ℝ (fun y : ℝ ↦ M / (1 - y / r)) 0 :=
    (majorantSeries_hasFPowerSeriesOnBall (M := M) hr).analyticAt
  obtain ⟨δ, hδ, Z, hZ0, hZ_an, hZ_ode⟩ :=
    exists_analyticAt_autonomous_ode_cauchy (t₀ := 0) (z₀ := 0) hP
  obtain ⟨q, hq⟩ := hZ_an 0 (by simp [hδ])
  have hq0 : q 0 (fun _ ↦ 0) = 0 := by
    rw [hq.coeff_zero, hZ0]
  have hmaj : HasFPowerSeriesAt (fun y : ℝ ↦ M / (1 - y / r)) (majorantSeries M r) (Z 0) := by
    rw [hZ0]
    exact (majorantSeries_hasFPowerSeriesOnBall (M := M) hr).hasFPowerSeriesAt
  have hcomp : HasFPowerSeriesAt (fun t : ℝ ↦ M / (1 - Z t / r)) ((majorantSeries M r).comp q) 0 :=
    hmaj.comp hq
  have hderiv : HasFPowerSeriesAt (deriv Z)
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries q.derivSeries) 0 := by
    obtain ⟨ρ, hρ⟩ := hq
    have happ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall hρ.fderiv
    have hfun : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ Z = deriv Z := by
      ext t; rfl
    rw [hfun] at happ
    exact happ.hasFPowerSeriesAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv Z t = M / (1 - Z t / r) := by
    filter_upwards [Ioo_mem_nhds (by linarith : (0 : ℝ) - δ < 0) (by linarith : (0 : ℝ) < 0 + δ)]
      with t ht
    exact (hZ_ode t ht).deriv
  have hseries_eq :
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries q.derivSeries =
        (majorantSeries M r).comp q :=
    hderiv.eq_formalMultilinearSeries_of_eventually hcomp hev
  have hq_eq : ∀ n, q n (fun _ ↦ (1 : ℝ)) = scalarCauchyCoeff M r n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · rw [scalarCauchyCoeff_zero]
        have : (fun _ : Fin 0 ↦ (1 : ℝ)) = (fun _ : Fin 0 ↦ (0 : ℝ)) := by
          ext i; exact Fin.elim0 i
        rw [this, hq0]
      · have hstep :=
          congrArg (fun S : FormalMultilinearSeries ℝ ℝ ℝ ↦ S m (fun _ ↦ (1 : ℝ))) hseries_eq
        simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousLinearMap.apply_apply] at hstep
        rw [q.derivSeries_apply_diag m 1] at hstep
        have hrhs : ((majorantSeries M r).comp q) m (fun _ ↦ (1 : ℝ)) =
            ∑ c : Composition m,
              (M / r ^ c.length) *
                ∏ i : Fin c.length, scalarCauchyCoeff M r (c.blocksFun i) := by
          simp only [FormalMultilinearSeries.comp, sum_apply,
            FormalMultilinearSeries.compAlongComposition_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [majorantSeries_apply]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [FormalMultilinearSeries.applyComposition]
          exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))
        rw [hrhs, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hstep
        rw [scalarCauchyCoeff_succ, ← hstep]
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
  have hq_vec : q = scalarVecSeries (scalarCauchyCoeff M r) := by
    ext n
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (q n), hq_eq n]
    rfl
  rw [hq_vec] at hq
  obtain ⟨ρ0, hρ0⟩ := hq
  exact lt_of_lt_of_le hρ0.r_pos hρ0.r_le

/-- Structural recursion building the prefix `0..n` of the formal multilinear series on `E` for
`u'(t) = p(u(t)) v`, `u(0) = 0`, where `p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)`. -/
private noncomputable def linearParamPrefix {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) : ℕ → FormalMultilinearSeries ℝ E F
  | 0 => 0
  | n + 1 =>
    let prev := linearParamPrefix p n
    fun k ↦ if h : k = n + 1 then
      h ▸ (((n + 1 : ℝ)⁻¹) • ((p.comp prev) n).uncurryRight)
    else prev k

/-- Recursive formal multilinear series on `E` solving the homogeneous linear-in-parameter ODE
`u'(t) = p(u(t)) v`, `u(0) = 0`. -/
private noncomputable def linearParamSeries {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) : FormalMultilinearSeries ℝ E F :=
  fun n ↦ linearParamPrefix p n n

private lemma linearParamPrefix_eq_of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) :
    ∀ {n k : ℕ}, k ≤ n → linearParamPrefix p n k = linearParamSeries p k
  | 0, k, hk => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | n + 1, k, hk => by
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · simp only [linearParamPrefix, hkn, ↓reduceDIte]
      exact linearParamPrefix_eq_of_le p (Nat.le_of_lt_succ (lt_of_le_of_ne hk hkn))

private lemma comp_linearParamPrefix_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) (n : ℕ) :
    (p.comp (linearParamPrefix p n)) n = (p.comp (linearParamSeries p)) n := by
  simp only [FormalMultilinearSeries.comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ext m w
  simp only [FormalMultilinearSeries.compAlongComposition_apply]
  congr 2
  ext i
  simp only [FormalMultilinearSeries.applyComposition,
    linearParamPrefix_eq_of_le p (c.blocksFun_le i)]

private lemma linearParamSeries_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) :
    linearParamSeries p 0 = 0 := rfl

private lemma linearParamSeries_succ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) (n : ℕ) :
    linearParamSeries p (n + 1) =
      ((n + 1 : ℝ)⁻¹) • ((p.comp (linearParamSeries p)) n).uncurryRight := by
  change linearParamPrefix p (n + 1) (n + 1) = _
  simp only [linearParamPrefix, ↓reduceDIte, comp_linearParamPrefix_eq]

private lemma linearParamSeries_one_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) (m : Fin 1 → E) :
    linearParamSeries p 1 m = (p 0 0) (m 0) := by
  rw [linearParamSeries_succ p 0]
  simp only [Nat.cast_zero, zero_add, inv_one, one_smul,
    ContinuousMultilinearMap.uncurryRight_apply, FormalMultilinearSeries.comp_coeff_zero',
    Fin.last_zero]
  rfl

private lemma nat_smul_linearParamSeries_succ_diag {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)) (n : ℕ) (v : E) :
    (n + 1) • (linearParamSeries p (n + 1) (fun _ ↦ v)) =
      ((p.comp (linearParamSeries p)) n (fun _ ↦ v)) v := by
  rw [linearParamSeries_succ, smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Nat.cast_add, Nat.cast_one]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hne, one_smul, ContinuousMultilinearMap.uncurryRight_apply]
  rfl

private lemma norm_linearParamSeries_le_majorant {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)} {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hp : ∀ k, ‖p k‖ * r ^ k ≤ M) :
    ∀ n, ‖linearParamSeries p n‖ ≤ scalarCauchyCoeff M r n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [linearParamSeries_zero, scalarCauchyCoeff_zero, norm_zero]
    · rw [linearParamSeries_succ, scalarCauchyCoeff_succ, norm_smul,
        Real.norm_of_nonneg (by positivity), ContinuousMultilinearMap.uncurryRight_norm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [FormalMultilinearSeries.comp]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      have hpk : ‖p c.length‖ ≤ M / r ^ c.length :=
        (le_div_iff₀ (pow_pos hr _)).2 (hp c.length)
      calc
        ‖p.compAlongComposition (linearParamSeries p) c‖
            ≤ ‖p c.length‖ * ∏ i, ‖linearParamSeries p (c.blocksFun i)‖ :=
          p.compAlongComposition_norm (linearParamSeries p) c
        _ ≤ (M / r ^ c.length) * ∏ i, scalarCauchyCoeff M r (c.blocksFun i) := by
          refine mul_le_mul hpk ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (div_nonneg hM (pow_nonneg hr.le _))
          gcongr with i _
          exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))

private lemma radius_linearParamSeries_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : FormalMultilinearSeries ℝ F (E →L[ℝ] F)} (hp : 0 < p.radius) :
    0 < (linearParamSeries p).radius := by
  obtain ⟨r0, hr0_pos, hr0_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr_pos : 0 < (r0 : ℝ) := NNReal.coe_pos.mpr (by exact_mod_cast hr0_pos)
  obtain ⟨C, hC_pos, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr0_lt
  have hmaj_pos : 0 < (scalarVecSeries (scalarCauchyCoeff C (r0 : ℝ))).radius :=
    radius_scalarVecSeries_pos hr_pos
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hmaj_pos
  have hle : (ρ : ℝ≥0∞) ≤ (linearParamSeries p).radius := by
    refine FormalMultilinearSeries.le_radius_of_norm_le_mul_pow (c := 1) (r := ρ)
      (p := scalarVecSeries (scalarCauchyCoeff C (r0 : ℝ)))
      (q := linearParamSeries p) (fun n ↦ ?_) (by simpa using hρ_lt)
    simp only [NNReal.coe_one, one_pow, one_mul, norm_scalarVecSeries,
      Real.norm_of_nonneg (scalarCauchyCoeff_nonneg hC_pos.le hr_pos n)]
    exact norm_linearParamSeries_le_majorant hC_pos.le hr_pos hC n
  exact lt_of_lt_of_le hρ_pos hle

end LinearParamMajorant

section LinearParamFlow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Real-analytic parameter dependence for linear-in-parameter autonomous ODEs**: let `E` be a
real normed space, `F` a real Banach space, and `A : F → E →L[ℝ] F` real-analytic at `x₀ : F`.
Then there exist a radius `ρ > 0` and a map `Φ : E → F` real-analytic on `Metric.ball 0 ρ` with
`Φ 0 = x₀` and `HasFDerivAt Φ (A x₀) 0`, such that for every parameter `v ∈ Metric.ball 0 ρ`:
1. the ray trajectory `t ↦ Φ (t • v)` solves `γ'(t) = A (γ t) v` on `(-2, 2)` while staying in
   the analyticity locus of `A`, and
2. every continuous `[0, 1]`-solution `γ` of `γ'(t) = A (γ t) v` with `γ 0 = x₀` agrees with
   `t ↦ Φ (t • v)` throughout `[0, 1]`. -/
theorem exists_analyticOnNhd_linear_param_ode [CompleteSpace F] {A : F → E →L[ℝ] F} {x₀ : F}
    (hA : AnalyticAt ℝ A x₀) :
    ∃ ρ > 0, ∃ Φ : E → F,
      Φ 0 = x₀ ∧
      AnalyticOnNhd ℝ Φ (Metric.ball 0 ρ) ∧
      HasFDerivAt Φ (A x₀) 0 ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ t ∈ Ioo (-2 : ℝ) 2,
        AnalyticAt ℝ A (Φ (t • v)) ∧
        HasDerivAt (fun s : ℝ ↦ Φ (s • v)) (A (Φ (t • v)) v) t) ∧
      ∀ v ∈ Metric.ball (0 : E) ρ, ∀ γ : ℝ → F,
        γ 0 = x₀ → ContinuousOn γ (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (A (γ t) v) (Icc 0 1) t) →
        ∀ t ∈ Icc (0 : ℝ) 1, γ t = Φ (t • v) := by
  have hA0 : AnalyticAt ℝ (fun y : F ↦ A (x₀ + y)) 0 :=
    hA.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  obtain ⟨p, rA, hp_ball⟩ := hA0
  have hp_rad : 0 < p.radius := lt_of_lt_of_le hp_ball.r_pos hp_ball.r_le
  set q : FormalMultilinearSeries ℝ E F := linearParamSeries p
  have hq_rad : 0 < q.radius := radius_linearParamSeries_pos hp_rad
  have hq_ball : HasFPowerSeriesOnBall q.sum q 0 q.radius := q.hasFPowerSeriesOnBall hq_rad
  have hq_sum0 : q.sum 0 = 0 := by
    have hq0 : q 0 = 0 := linearParamSeries_zero p
    simp [← hq_ball.coeff_zero 0, hq0]
  let Φ : E → F := fun v ↦ x₀ + q.sum v
  have hΦ0 : Φ 0 = x₀ := by simp [Φ, hq_sum0]
  have hΦ_an_eball : AnalyticOnNhd ℝ Φ (Metric.eball 0 q.radius) := fun w hw ↦
    analyticAt_const.add (hq_ball.analyticAt_of_mem hw)
  have hΦ_fderiv : HasFDerivAt Φ (A x₀) 0 := by
    have hq_fderiv : HasFDerivAt q.sum (continuousMultilinearCurryFin1 ℝ E F (q 1)) 0 :=
      hq_ball.hasFPowerSeriesAt.hasFDerivAt
    have h1_eq : continuousMultilinearCurryFin1 ℝ E F (q 1) = A x₀ := by
      ext v
      have hv : q 1 (Fin.snoc 0 v) = (p 0 0) v := by
        simpa using linearParamSeries_one_apply p (Fin.snoc 0 v)
      have hp0 : p 0 0 = A x₀ := by
        simpa using hp_ball.coeff_zero 0
      rw [continuousMultilinearCurryFin1_apply, hv, hp0]
    rw [h1_eq] at hq_fderiv
    have hadd : HasFDerivAt (fun v : E ↦ x₀ + q.sum v) (0 + A x₀) 0 :=
      (hasFDerivAt_const x₀ (0 : E)).add hq_fderiv
    rwa [zero_add] at hadd
  -- Choose `ρ > 0` so `2 * ρ` lies inside `q.radius` and maps into `{x | AnalyticAt ℝ A x}`
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq_rad
  have hr₁_real : 0 < (r₁ : ℝ) := NNReal.coe_pos.mpr (by exact_mod_cast hr₁_pos)
  have hopen_an : IsOpen {x : F | AnalyticAt ℝ A x} := isOpen_analyticAt ℝ A
  have hΦ_cont0 : ContinuousAt Φ 0 :=
    (hΦ_an_eball 0 (Metric.mem_eball.mpr (by simpa using hq_rad))).continuousAt
  have hpre : Φ ⁻¹' {x : F | AnalyticAt ℝ A x} ∈ 𝓝 (0 : E) :=
    hΦ_cont0.preimage_mem_nhds (hopen_an.mem_nhds (by simpa [hΦ0] using hA))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hpre
  set ρ : ℝ := min ((r₁ : ℝ) / 2) (r₂ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr₁_real) (half_pos hr₂_pos)
  have hball_eball : ∀ w : E, ‖w‖ < 2 * ρ → w ∈ Metric.eball (0 : E) q.radius := by
    intro w hw
    rw [Metric.mem_eball, edist_zero_right]
    have hw1 : ‖w‖ < (r₁ : ℝ) := by
      have : ρ ≤ (r₁ : ℝ) / 2 := min_le_left _ _
      linarith
    exact (eNorm_lt_coe.mpr (by exact_mod_cast hw1)).trans hr₁_lt
  have hball_A : ∀ w : E, ‖w‖ < 2 * ρ → AnalyticAt ℝ A (Φ w) := by
    intro w hw
    apply hr₂_sub
    rw [Metric.mem_ball, dist_zero_right]
    have : ρ ≤ r₂ / 2 := min_le_right _ _
    linarith
  have hΦ_an_ball : AnalyticOnNhd ℝ Φ (Metric.ball 0 ρ) := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact hΦ_an_eball v (hball_eball v (by linarith))
  -- Prove the ray ODE on `Ioo (-2) 2` for every `v ∈ Metric.ball 0 ρ`
  have hray_ode : ∀ v ∈ Metric.ball (0 : E) ρ, ∀ t ∈ Ioo (-2 : ℝ) 2,
      AnalyticAt ℝ A (Φ (t • v)) ∧
      HasDerivAt (fun s : ℝ ↦ Φ (s • v)) (A (Φ (t • v)) v) t := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hnorm_tv : ∀ t ∈ Ioo (-2 : ℝ) 2, ‖t • v‖ < 2 * ρ := by
      intro t ht
      rw [norm_smul, Real.norm_eq_abs]
      have htabs : |t| < 2 := abs_lt.mpr ht
      nlinarith [norm_nonneg v, abs_nonneg t]
    let Lv : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
    have hLv_apply : ∀ s : ℝ, Lv s = s • v := fun s ↦ by simp [Lv]
    have hqv_an : AnalyticOnNhd ℝ (fun s : ℝ ↦ q.sum (s • v)) (Ioo (-2) 2) := by
      intro s hs
      have han_Lv : AnalyticAt ℝ (q.sum ∘ Lv) s :=
        (hq_ball.analyticAt_of_mem (by rw [hLv_apply]; exact hball_eball (s • v) (hnorm_tv s hs)))
          |>.compContinuousLinearMap
      exact han_Lv.congr (Filter.Eventually.of_forall fun s' ↦ by simp [hLv_apply])
    have hlhs_an : AnalyticOnNhd ℝ (deriv fun s : ℝ ↦ q.sum (s • v)) (Ioo (-2) 2) :=
      fun s hs ↦ (hqv_an s hs).deriv
    have hrhs_an : AnalyticOnNhd ℝ (fun s : ℝ ↦ A (Φ (s • v)) v) (Ioo (-2) 2) := by
      intro s hs
      have hA_sv : AnalyticAt ℝ (fun s' : ℝ ↦ A (Φ (s' • v))) s :=
        (hball_A (s • v) (hnorm_tv s hs)).comp_of_eq
          (analyticAt_const.add (hqv_an s hs)) rfl
      exact ((ContinuousLinearMap.apply ℝ F v).analyticAt (A (Φ (s • v)))).comp_of_eq hA_sv rfl
    -- Compare formal power series at `s = 0`
    let sv : FormalMultilinearSeries ℝ ℝ F := q.compContinuousLinearMap Lv
    have hsv_fps : HasFPowerSeriesAt (fun s : ℝ ↦ q.sum (s • v)) sv 0 := by
      have hq_Lv0 : HasFPowerSeriesAt q.sum q (Lv 0) := by
        rw [map_zero]
        exact hq_ball.hasFPowerSeriesAt
      simpa [Function.comp_def, hLv_apply] using hq_Lv0.compContinuousLinearMap
    have hderiv_fps : HasFPowerSeriesAt (deriv fun s : ℝ ↦ q.sum (s • v))
        ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).compFormalMultilinearSeries sv.derivSeries) 0 := by
      obtain ⟨r₀, hr₀⟩ := hsv_fps
      have happ := (ContinuousLinearMap.apply ℝ F (1 : ℝ)).comp_hasFPowerSeriesOnBall hr₀.fderiv
      have hfun : (ContinuousLinearMap.apply ℝ F (1 : ℝ)) ∘
          fderiv ℝ (fun s : ℝ ↦ q.sum (s • v)) = deriv (fun s : ℝ ↦ q.sum (s • v)) := by
        ext s; rfl
      rw [hfun] at happ
      exact happ.hasFPowerSeriesAt
    have hcomp_fps : HasFPowerSeriesAt (fun s : ℝ ↦ A (x₀ + q.sum (s • v))) (p.comp sv) 0 := by
      have hA_at0 : HasFPowerSeriesAt (fun y : F ↦ A (x₀ + y)) p
          ((fun s : ℝ ↦ q.sum (s • v)) 0) := by
        dsimp only
        rw [zero_smul, hq_sum0]
        exact hp_ball.hasFPowerSeriesAt
      exact HasFPowerSeriesAt.comp (f := fun s : ℝ ↦ q.sum (s • v)) hA_at0 hsv_fps
    have hrhs_fps : HasFPowerSeriesAt (fun s : ℝ ↦ A (Φ (s • v)) v)
        ((ContinuousLinearMap.apply ℝ F v).compFormalMultilinearSeries (p.comp sv)) 0 := by
      obtain ⟨rc, hrc⟩ := hcomp_fps
      exact ((ContinuousLinearMap.apply ℝ F v).comp_hasFPowerSeriesOnBall hrc).hasFPowerSeriesAt
    have hseries_eq :
        (ContinuousLinearMap.apply ℝ F (1 : ℝ)).compFormalMultilinearSeries sv.derivSeries =
          (ContinuousLinearMap.apply ℝ F v).compFormalMultilinearSeries (p.comp sv) := by
      ext n
      rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self
        (((ContinuousLinearMap.apply ℝ F (1 : ℝ)).compFormalMultilinearSeries sv.derivSeries) n),
        ← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self
        (((ContinuousLinearMap.apply ℝ F v).compFormalMultilinearSeries (p.comp sv)) n)]
      congr 1
      simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousLinearMap.apply_apply, sv.derivSeries_apply_diag n 1]
      have hsv_one : ∀ k, sv k (fun _ ↦ (1 : ℝ)) = q k (fun _ ↦ v) := by
        intro k
        simp [sv, FormalMultilinearSeries.compContinuousLinearMap, hLv_apply]
      rw [hsv_one (n + 1), nat_smul_linearParamSeries_succ_diag]
      congr 1
      simp only [FormalMultilinearSeries.comp, sum_apply,
        FormalMultilinearSeries.compAlongComposition_apply]
      refine Finset.sum_congr rfl fun c _ ↦
        congrArg (fun w ↦ (p c.length w) v) (funext fun i ↦ (hsv_one (c.blocksFun i)).symm)
    have hev0 : deriv (fun s : ℝ ↦ q.sum (s • v)) =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ ↦ A (Φ (s • v)) v := by
      rw [hseries_eq] at hderiv_fps
      obtain ⟨rd, hrd⟩ := hderiv_fps
      obtain ⟨rc, hrc⟩ := hrhs_fps
      refine Filter.mem_of_superset (Metric.eball_mem_nhds 0 (lt_min hrd.r_pos hrc.r_pos))
        fun s hs ↦ ?_
      have hd_sum := hrd.hasSum (Metric.eball_subset_eball (min_le_left _ _) hs)
      have hc_sum := hrc.hasSum (Metric.eball_subset_eball (min_le_right _ _) hs)
      simp only [zero_add] at hd_sum hc_sum
      exact hd_sum.unique hc_sum
    have heq_Ioo : EqOn (deriv fun s : ℝ ↦ q.sum (s • v)) (fun s : ℝ ↦ A (Φ (s • v)) v)
        (Ioo (-2) 2) :=
      hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an isPreconnected_Ioo
        (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2) hev0
    intro t ht
    refine ⟨hball_A (t • v) (hnorm_tv t ht), ?_⟩
    have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ q.sum (s • v)) t :=
      (hqv_an t ht).differentiableAt
    have hdeq : deriv (fun s : ℝ ↦ q.sum (s • v)) t = A (Φ (t • v)) v := heq_Ioo ht
    have hd : HasDerivAt (fun s : ℝ ↦ q.sum (s • v)) (A (Φ (t • v)) v) t := by
      rw [← hdeq]
      exact hdiff.hasDerivAt
    simpa [Φ] using hd.const_add x₀
  refine ⟨ρ, hρ_pos, Φ, hΦ0, hΦ_an_ball, hΦ_fderiv, hray_ode, ?_⟩
  intro v hv γ hγ0 hγ_cont hγ_ode t ht
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-2 : ℝ) 2 := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let P : F → F := fun y ↦ A y v
  have hP_an : ∀ s ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ P (Φ (s • v)) := fun s hs ↦
    ((ContinuousLinearMap.apply ℝ F v).analyticAt (A (Φ (s • v)))).comp_of_eq
      (hray_ode v hv s (hsub hs)).1 rfl
  have hΦ_cont : ContinuousOn (fun s : ℝ ↦ Φ (s • v)) (Icc 0 1) := fun s hs ↦
    (hray_ode v hv s (hsub hs)).2.continuousAt.continuousWithinAt
  have hΦ_ode : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ Φ (u • v)) (P (Φ (s • v))) (Icc 0 1) s := fun s hs ↦
    (hray_ode v hv s (hsub hs)).2.hasDerivWithinAt
  exact (eqOn_Icc_of_hasDerivWithinAt_autonomous_ode (P := P) (a := 0) (b := 1) (t₀ := 0)
    ⟨le_rfl, zero_le_one⟩ (by simp [hΦ0, hγ0]) hΦ_cont hγ_cont hΦ_ode hγ_ode hP_an ht).symm

/-- **Germ real-analyticity criterion for time-one maps of linear-in-parameter ODEs**: if
`A : F → E →L[ℝ] F` is real-analytic at `x₀` on a real Banach space `F`, and for every `v` near
`0 : E` the value `Ψ v` is the endpoint `γ 1` of a continuous curve `γ : ℝ → F` on `[0, 1]`
satisfying `γ 0 = x₀` and `γ'(t) = A (γ t) v` within `[0, 1]`, then `Ψ` is real-analytic at `0`
with Fréchet derivative `A x₀`. -/
theorem analyticAt_zero_of_eventually_linear_param_ode [CompleteSpace F] {A : F → E →L[ℝ] F}
    {x₀ : F} {Ψ : E → F} (hA : AnalyticAt ℝ A x₀)
    (hΨ : ∀ᶠ v in 𝓝 (0 : E), ∃ γ : ℝ → F, γ 0 = x₀ ∧ γ 1 = Ψ v ∧
      ContinuousOn γ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (A (γ t) v) (Icc 0 1) t) :
    AnalyticAt ℝ Ψ 0 ∧ HasFDerivAt Ψ (A x₀) 0 := by
  obtain ⟨ρ, hρ, Φ, _, hΦ_an, hΦ_fderiv, _, hΦ_uniq⟩ := exists_analyticOnNhd_linear_param_ode hA
  have hev : Φ =ᶠ[𝓝 (0 : E)] Ψ := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hρ, hΨ] with v hv ⟨γ, hγ0, hγ1, hγc, hγd⟩
    have h1 := hΦ_uniq v hv γ hγ0 hγc hγd 1 ⟨zero_le_one, le_rfl⟩
    simpa [one_smul, hγ1] using h1.symm
  exact ⟨(hΦ_an 0 (Metric.mem_ball_self hρ)).congr hev, hΦ_fderiv.congr_of_eventuallyEq hev.symm⟩

end LinearParamFlow

end ODE

/-! ### 2. Real-Analytic Exponential, Logarithm, and Local BCH Germ on Analytic Lie Groups -/

namespace LieGroup

section AnalyticLieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ω G] [T2Space G] [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- On a finite-dimensional real-analytic boundaryless Lie group, the identity-chart expression
`mulInvariantExpChart` of the tangent-space exponential is real-analytic at `0 : E`. -/
theorem analyticAt_mulInvariantExpChart_zero :
    AnalyticAt ℝ (mulInvariantExpChart (I := I) (G := G)) 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : ContMDiffMul I (ω + 1) G := by
    simpa using (inferInstance : ContMDiffMul I ω G)
  let center : E := extChartAt I (1 : G) (1 : G)
  let A : E → E →L[ℝ] E := mulInvariantCoordinateLinearMap (I := I) (G := G)
  have hA : AnalyticAt ℝ A center :=
    (contDiffAt_mulInvariantCoordinateLinearMap_one (I := I) (G := G) (n := ω)
      BoundarylessManifold.isInteriorPoint).analyticAt
  obtain ⟨α, U, δ, hU, hδ, hαlocal, hαeq⟩ :=
    exists_local_coordinate_representation_mulInvariantIntegralCurve (I := I) (G := G)
  let c : ℝ := δ / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hcδ : c < δ := by dsimp [c]; linarith
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  have he_pre : e.symm ⁻¹' U ∈ 𝓝 (0 : E) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  refine (ODE.analyticAt_zero_of_eventually_linear_param_ode (A := A) (x₀ := center)
    (Ψ := mulInvariantExpChart (I := I) (G := G)) hA ?_).1
  filter_upwards [he_pre] with v hv
  let p : E := e.symm v
  have hpU : p ∈ U := hv
  have hcp : c • p = v := by
    change e (e.symm v) = v
    exact e.apply_symm_apply v
  let γ : ℝ → E := fun t ↦ (α ((p, center), c * t)).2
  have htime : ∀ t ∈ Icc (0 : ℝ) 1, c * t ∈ Ioo (-δ) δ := fun t ht ↦
    ⟨by nlinarith [mul_nonneg hc.le ht.1], (mul_le_of_le_one_right hc.le ht.2).trans_lt hcδ⟩
  have hγ0 : γ 0 = center := by
    have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    dsimp only [γ]
    rw [mul_zero]
    exact congrArg Prod.snd (hαlocal p hpU 0 h0).2.2.1
  have hγ1 : γ 1 = mulInvariantExpChart (I := I) (G := G) v := by
    have ht1 : c * 1 ∈ Ioo (-δ) δ := htime 1 ⟨zero_le_one, le_rfl⟩
    have hint : γ 1 ∈ interior (extChartAt I (1 : G)).target :=
      (hαlocal p hpU (c * 1) ht1).2.2.2.2
    have hcurve : (extChartAt I (1 : G)).symm (γ 1) =
        mulInvariantIntegralCurve (I := I) (G := G) (p : GroupLieAlgebra I G) 1 (c * 1) :=
      hαeq p hpU ht1
    rw [mulInvariantExpChart_apply]
    calc
      γ 1 = extChartAt I (1 : G) ((extChartAt I (1 : G)).symm (γ 1)) :=
        ((extChartAt I (1 : G)).right_inv (interior_subset hint)).symm
      _ = extChartAt I (1 : G)
            (mulInvariantIntegralCurve (I := I) (G := G) (p : GroupLieAlgebra I G) 1 c) := by
        simpa only [mul_one] using congrArg (extChartAt I (1 : G)) hcurve
      _ = extChartAt I (1 : G)
            (mulInvariantExp (I := I) (G := G) ((c • p : E) : GroupLieAlgebra I G)) :=
        congrArg (extChartAt I (1 : G))
          (mulInvariantExp_smul (I := I) (G := G) (p : GroupLieAlgebra I G) c).symm
      _ = extChartAt I (1 : G) (mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) := by
        rw [hcp]
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    intro t ht
    have hinner : ContinuousAt (fun s : ℝ ↦ ((p, center), c * s)) t := by fun_prop
    exact (continuousAt_snd.comp'
      ((hαlocal p hpU (c * t) (htime t ht)).1.comp_of_eq hinner rfl)).continuousWithinAt
  have hγ_ode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (A (γ t) v) (Icc 0 1) t := by
    intro t ht
    have hloc := hαlocal p hpU (c * t) (htime t ht)
    have hcomp : HasDerivAt (fun s : ℝ ↦ α ((p, center), c * s))
        (c • ((0 : E), mulInvariantCoordinateVectorField (I := I) (G := G)
          (α ((p, center), c * t)))) t :=
      HasDerivAt.scomp t hloc.2.1 (hasDerivAt_const_mul c)
    have hsnd := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hcomp
    refine hsnd.hasDerivWithinAt.congr_deriv ?_
    have hpair : α ((p, center), c * t) = (p, γ t) := Prod.ext hloc.2.2.2.1 rfl
    simp only [ContinuousLinearMap.map_smul, ContinuousLinearMap.coe_snd', hpair]
    rw [← mulInvariantCoordinateVectorField_smul, hcp, ← mulInvariantCoordinateLinearMap_apply]
  exact ⟨γ, hγ0, hγ1, hγ_cont, hγ_ode⟩

/-- On a finite-dimensional real-analytic boundaryless Lie group, the tangent-space exponential is
`C^ω` at `0 : E`. -/
theorem contMDiffAt_mulInvariantExp_modelSpace_zero_omega :
    ContMDiffAt 𝓘(ℝ, E) I ω
      (fun v : E ↦ mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [contMDiffAt_iff_target_of_mem_source (y := (1 : G)) (by
    convert mem_chart_source H (1 : G) using 1
    exact mulInvariantExp_zero)]
  refine ⟨continuousAt_mulInvariantExp_modelSpace_zero (I := I) (G := G), ?_⟩
  have heq : (extChartAt I (1 : G) ∘
      fun v : E ↦ mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) =
      mulInvariantExpChart (I := I) (G := G) := by
    funext v
    exact (mulInvariantExpChart_apply (I := I) (G := G) v).symm
  rw [heq]
  exact (analyticAt_mulInvariantExpChart_zero (I := I) (G := G)).contDiffAt.contMDiffAt

/-- On a finite-dimensional real-analytic boundaryless Lie group, the tangent-space exponential
`v ↦ mulInvariantExp v` is globally real-analytic (`C^ω`). -/
theorem contMDiff_mulInvariantExp_omega :
    ContMDiff 𝓘(ℝ, E) I ω
      (fun v : E ↦ mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro x
  have hzero := contMDiffAt_mulInvariantExp_modelSpace_zero_omega (I := I) (G := G)
  have hnear : ∀ᶠ y in 𝓝 (0 : E),
      ContMDiffAt 𝓘(ℝ, E) I ω
        (fun v : E ↦ mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hzero
  obtain ⟨ε, hε, hεnear⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ / ε)
  have hmpos : 0 < (m : ℝ) := (div_nonneg (norm_nonneg x) hε.le).trans_lt hm
  have hm0 : m ≠ 0 := by exact_mod_cast hmpos.ne'
  have hxsmall : (m : ℝ)⁻¹ • x ∈ Metric.ball (0 : E) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hmpos]
    exact (inv_mul_lt_iff₀ hmpos).2 ((div_lt_iff₀ hε).mp hm)
  have hsmall := hεnear hxsmall
  have hscale : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ω (fun y : E ↦ (m : ℝ)⁻¹ • y) x :=
    (contDiff_const_smul (𝕜 := ℝ) (F := E) (m : ℝ)⁻¹).contDiffAt.contMDiffAt
  have hscaled : ContMDiffAt 𝓘(ℝ, E) I ω
      (fun y : E ↦ mulInvariantExp (I := I) (G := G)
        (((m : ℝ)⁻¹ • y : E) : GroupLieAlgebra I G)) x := by
    simpa only [Function.comp_def] using hsmall.comp x hscale
  have hpow : ContMDiffAt 𝓘(ℝ, E) I ω
      (fun y : E ↦ mulInvariantExp (I := I) (G := G)
        (((m : ℝ)⁻¹ • y : E) : GroupLieAlgebra I G) ^ m) x := by
    simpa only [Function.comp_def] using (contMDiff_pow m).contMDiffAt.comp x hscaled
  refine hpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  symm
  calc
    mulInvariantExp (I := I) (G := G)
          (((m : ℝ)⁻¹ • y : E) : GroupLieAlgebra I G) ^ m =
        mulInvariantExp (I := I) (G := G)
          (m • (((m : ℝ)⁻¹ • y : E) : GroupLieAlgebra I G)) :=
      (mulInvariantExp_nsmul (I := I) (G := G)
        (((m : ℝ)⁻¹ • y : E) : GroupLieAlgebra I G) m).symm
    _ = mulInvariantExp (I := I) (G := G) (y : GroupLieAlgebra I G) := by
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm0), one_smul]

/-- **Global real-analyticity of the Lie-group exponential**: on a finite-dimensional real-analytic
boundaryless Lie group, `lieExp` is globally real-analytic (`C^ω`). -/
theorem contMDiff_lieExp_omega :
    ContMDiff 𝓘(ℝ, LeftInvariantDerivation I G) I ω (lieExp (I := I) (G := G)) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  have he : ContMDiff 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, E) ω e :=
    e.toContinuousLinearEquiv.contDiff.contMDiff
  refine ((contMDiff_mulInvariantExp_omega (I := I) (G := G)).comp he).congr fun X ↦ ?_
  rw [lieExp_eq_mulInvariantExp]
  change mulInvariantExp (I := I) (G := G)
      (leftInvariantDerivationEquivGroupLieAlgebra
        BoundarylessManifold.isInteriorPoint X) =
    mulInvariantExp (I := I) (G := G) (e X : GroupLieAlgebra I G)
  rw [leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply]

/-- On a finite-dimensional real-analytic boundaryless Lie group, the identity-chart representation
`X ↦ extChartAt I 1 (lieExp X)` is real-analytic at `0 : LeftInvariantDerivation I G`. -/
theorem analyticAt_extChartAt_lieExp_zero :
    AnalyticAt ℝ (fun X : LeftInvariantDerivation I G ↦ extChartAt I (1 : G) (lieExp X)) 0 := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  have hcomp : AnalyticAt ℝ (mulInvariantExpChart (I := I) (G := G) ∘ e) 0 := by
    have he : AnalyticAt ℝ (e : LeftInvariantDerivation I G → E) 0 :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0
    exact (analyticAt_mulInvariantExpChart_zero (I := I) (G := G)).comp_of_eq he (map_zero e)
  refine hcomp.congr (Filter.Eventually.of_forall fun X ↦ ?_)
  simp only [Function.comp_apply, mulInvariantExpChart_apply, lieExp_eq_mulInvariantExp]
  congr 1
  change mulInvariantExp (I := I) (G := G) (e X : GroupLieAlgebra I G) =
    mulInvariantExp (I := I) (G := G)
      (leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint X)
  rw [← leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply]

/-- On a finite-dimensional real-analytic boundaryless Lie group, the identity-chart logarithm
`mulInvariantLogChart` is real-analytic at the identity coordinate `extChartAt I 1 1`. -/
theorem analyticAt_mulInvariantLogChart_one :
    AnalyticAt ℝ (mulInvariantLogChart (I := I) (G := G)) (extChartAt I (1 : G) (1 : G)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let f : E → E := mulInvariantExpChart (I := I) (G := G)
  let center : E := extChartAt I (1 : G) (1 : G)
  have hf_an : AnalyticAt ℝ f 0 := analyticAt_mulInvariantExpChart_zero (I := I) (G := G)
  have hf_fderiv : fderiv ℝ f 0 = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) :=
    (hasFDerivAt_mulInvariantExpChart_zero (I := I) (G := G)).fderiv
  have hstrict : HasStrictFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 :=
    hf_fderiv ▸ hf_an.hasStrictFDerivAt
  let ψ : E → E := hstrict.localInverse f (ContinuousLinearEquiv.refl ℝ E) 0
  have hψ_an : AnalyticAt ℝ ψ center := by
    have h0 : f 0 = center := mulInvariantExpChart_zero (I := I) (G := G)
    rw [← h0]
    exact hstrict.analyticAt_localInverse hf_an
  have hlog_cont : ContinuousAt (mulInvariantLogChart (I := I) (G := G)) center :=
    (contDiffAt_mulInvariantLogChart_one (I := I) (G := G)).continuousAt
  have hlog_one : mulInvariantLogChart (I := I) (G := G) center = 0 := by
    simp [center]
  have hlog_tendsto : Tendsto (mulInvariantLogChart (I := I) (G := G)) (𝓝 center) (𝓝 0) :=
    hlog_one ▸ hlog_cont.tendsto
  have hev_left : ∀ᶠ y in 𝓝 center,
      ψ (f (mulInvariantLogChart (I := I) (G := G) y)) =
        mulInvariantLogChart (I := I) (G := G) y :=
    hlog_tendsto.eventually hstrict.eventually_left_inverse
  have hev_right : ∀ᶠ y in 𝓝 center, f (mulInvariantLogChart (I := I) (G := G) y) = y :=
    eventually_mulInvariantExpChart_log (I := I) (G := G)
  refine hψ_an.congr ?_
  filter_upwards [hev_left, hev_right] with y hyl hyr
  rwa [hyr] at hyl

/-- On a finite-dimensional real-analytic boundaryless Lie group, the tangent-valued local
logarithm `mulInvariantLog` is `C^ω` at `1 : G`. -/
theorem contMDiffAt_mulInvariantLog_one_omega :
    ContMDiffAt I 𝓘(ℝ, E) ω
      (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) (1 : G) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [show (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) = fun g : G ↦
      mulInvariantLogChart (I := I) (G := G) (extChartAt I (1 : G) g) by
    funext g
    exact mulInvariantLog_eq_chart (I := I) (G := G) g]
  exact (analyticAt_mulInvariantLogChart_one (I := I) (G := G)).contDiffAt.contMDiffAt.comp
    (1 : G) (contMDiffAt_extChartAt (I := I) (x := (1 : G)))

/-- **Local `C^ω` regularity of the Lie logarithm at the identity**: on a finite-dimensional
real-analytic boundaryless Lie group, `lieLog` is `C^ω` at `1 : G`. -/
theorem contMDiffAt_lieLog_one_omega :
    ContMDiffAt I 𝓘(ℝ, LeftInvariantDerivation I G) ω (lieLog (I := I) (G := G)) (1 : G) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let L := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  have hL : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, LeftInvariantDerivation I G) ω L.symm :=
    L.toContinuousLinearEquiv.symm.contDiff.contMDiff
  rw [show lieLog (I := I) (G := G) = fun g : G ↦ L.symm (mulInvariantLog (I := I) (G := G) g) by
    funext g
    exact lieLog_eq (I := I) (G := G) g]
  exact hL.contMDiffAt.comp (1 : G) (contMDiffAt_mulInvariantLog_one_omega (I := I) (G := G))

/-- **Open-neighborhood `C^ω` regularity of the Lie logarithm**: on a finite-dimensional
real-analytic boundaryless Lie group, there exists an open neighborhood `U` of `1 : G` on which
`lieLog` is `C^ω` and satisfies `lieExp (lieLog g) = g` for every `g ∈ U`. -/
theorem exists_isOpen_contMDiffOn_lieLog_omega :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, LeftInvariantDerivation I G) ω (lieLog (I := I) (G := G)) U ∧
      ∀ g ∈ U, lieExp (lieLog (I := I) (G := G) g) = g := by
  let O₁ : Set G :=
    {g : G | ContMDiffAt I 𝓘(ℝ, LeftInvariantDerivation I G) ω (lieLog (I := I) (G := G)) g}
  have hO₁_open : IsOpen O₁ := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have h1_O₁ : (1 : G) ∈ O₁ := contMDiffAt_lieLog_one_omega (I := I) (G := G)
  obtain ⟨O₂, hO₂_sub, hO₂_open, h1_O₂⟩ :=
    mem_nhds_iff.mp (eventually_lieExp_lieLog (I := I) (G := G))
  refine ⟨O₁ ∩ O₂, hO₁_open.inter hO₂_open, ⟨h1_O₁, h1_O₂⟩,
    fun g hg ↦ hg.1.contMDiffWithinAt, fun g hg ↦ hO₂_sub hg.2⟩

/-- **Real-analyticity of the local Baker--Campbell--Hausdorff representative**: on a
finite-dimensional real-analytic boundaryless Lie group, the map
`(X, Y) ↦ lieLog (lieExp X * lieExp Y)` is real-analytic at `(0, 0)`. -/
theorem analyticAt_lieLocalBCH_representative :
    AnalyticAt ℝ
      (fun p : LeftInvariantDerivation I G × LeftInvariantDerivation I G ↦
        lieLog (I := I) (lieExp p.1 * lieExp p.2))
      (0, 0) := by
  let 𝔤 := LeftInvariantDerivation I G
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace 𝔤 := FiniteDimensional.completeSpace ℝ 𝔤
  have hexp := contMDiff_lieExp_omega (I := I) (G := G)
  have hprod : ContMDiff 𝓘(ℝ, 𝔤 × 𝔤) I ω (fun p : 𝔤 × 𝔤 ↦ lieExp p.1 * lieExp p.2) :=
    (hexp.comp contDiff_fst.contMDiff).mul (hexp.comp contDiff_snd.contMDiff)
  have hlog : ContMDiffAt I 𝓘(ℝ, 𝔤) ω (lieLog (I := I) (G := G))
      (lieExp ((0, 0) : 𝔤 × 𝔤).1 * lieExp ((0, 0) : 𝔤 × 𝔤).2) := by
    simpa using contMDiffAt_lieLog_one_omega (I := I) (G := G)
  have hcmd : ContMDiffAt 𝓘(ℝ, 𝔤 × 𝔤) 𝓘(ℝ, 𝔤) ω
      (fun p : 𝔤 × 𝔤 ↦ lieLog (I := I) (lieExp p.1 * lieExp p.2)) (0, 0) :=
    hlog.comp (0, 0) hprod.contMDiffAt
  exact TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.mp hcmd

end AnalyticLieGroup

end LieGroup

/-! ### 3. Concrete Non-Degenerate Witnesses -/

section MatrixODEWitness

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace ODE

/-- Concrete `2 × 2` matrix ODE witness: for the non-scalar operator field
`A X Y = X * Y` on `Matrix (Fin 2) (Fin 2) ℝ` centered at `1`,
`exists_analyticOnNhd_linear_param_ode` furnishes an analytic time-one flow `Φ` around `0` agreeing
on `[0, 1]` with the hyperbolic matrix exponential trajectory `t ↦ diag(e^{c t}, e^{-c t})` for
small nonzero `v = diag(c, -c)`. -/
theorem exists_linear_param_ode_matrix_exp_witness :
    ∃ ρ > 0, ∃ Φ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      Φ 0 = 1 ∧ AnalyticOnNhd ℝ Φ (Metric.ball 0 ρ) ∧
      ∃ v ∈ Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℝ) ρ, v ≠ 0 ∧ Φ v ≠ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)
  have hA : AnalyticAt ℝ A (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).analyticAt 1
  obtain ⟨ρ, hρ, Φ, hΦ0, hΦ_an, _, _, hΦ_uniq⟩ := exists_analyticOnNhd_linear_param_ode hA
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let P₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  let D : Matrix (Fin 2) (Fin 2) ℝ := P₁ - P₂
  have hD_ne : D ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [D, P₁, P₂] at h00
  have hD_norm_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD_ne
  let c : ℝ := min (ρ / (2 * ‖D‖)) 1
  have hc_pos : 0 < c := lt_min (div_pos hρ (by positivity)) zero_lt_one
  let v : Matrix (Fin 2) (Fin 2) ℝ := c • D
  have hv_ne : v ≠ 0 := smul_ne_zero hc_pos.ne' hD_ne
  have hv_mem : v ∈ Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℝ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hc_le : c ≤ ρ / (2 * ‖D‖) := min_le_left _ _
    calc
      c * ‖D‖ ≤ (ρ / (2 * ‖D‖)) * ‖D‖ := mul_le_mul_of_nonneg_right hc_le hD_norm_pos.le
      _ = ρ / 2 := by field_simp [hD_norm_pos.ne']
      _ < ρ := half_lt_self hρ
  let γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ Real.exp (c * t) • P₁ + Real.exp ((-c) * t) • P₂
  have hγ0 : γ 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [γ, P₁, P₂]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (A (γ t) v) t := by
    intro t
    have hlin1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hlin2 : HasDerivAt (fun s : ℝ ↦ (-c) * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
      simpa only [Function.comp_def, smul_eq_mul] using
        (Real.hasDerivAt_exp (c * t)).scomp t hlin1
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp ((-c) * s)) ((-c) * Real.exp ((-c) * t)) t := by
      simpa only [Function.comp_def, smul_eq_mul] using
        (Real.hasDerivAt_exp ((-c) * t)).scomp t hlin2
    have hd := (hd1.smul_const P₁).add (hd2.smul_const P₂)
    refine hd.congr_deriv ?_
    ext i j
    change ((c * Real.exp (c * t)) • P₁ + ((-c) * Real.exp ((-c) * t)) • P₂) i j =
      (γ t * v) i j
    fin_cases i <;> fin_cases j <;>
      simp [γ, v, D, P₁, P₂, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hγ_cont : ContinuousOn γ (Icc 0 1) := fun t _ ↦ (hγ_deriv t).continuousAt.continuousWithinAt
  have h1 := hΦ_uniq v hv_mem γ hγ0 hγ_cont (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt) 1
    ⟨zero_le_one, le_rfl⟩
  rw [one_smul] at h1
  have hΦv_ne : Φ v ≠ 1 := by
    rw [← h1]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [γ, P₁, P₂, mul_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, smul_eq_mul, mul_zero, add_zero,
      Matrix.one_apply_eq] at h00
    have : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc_pos
    linarith
  exact ⟨ρ, hρ, Φ, hΦ0, hΦ_an, v, hv_mem, hv_ne, hΦv_ne⟩

end ODE

end MatrixODEWitness

section LieGroupWitnesses

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace LieGroup

/-- Concrete non-abelian `4`-dimensional real-analytic Lie group witness on
`G = (Matrix (Fin 2) (Fin 2) ℝ)ˣ`: `G` is genuinely non-commutative, `lieExp` is globally `C^ω`,
`lieLog` is `C^ω` on an open identity neighborhood where `lieExp (lieLog g) = g`, and the local
Baker--Campbell--Hausdorff representative is real-analytic at `(0, 0)`. -/
theorem units_matrix_fin_two_analytic_lieExp_witness :
    (∃ g h : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, g * h ≠ h * g) ∧
    ContMDiff
      𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ω
      (lieExp (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)) ∧
    (∃ U : Set (Matrix (Fin 2) (Fin 2) ℝ)ˣ, IsOpen U ∧ (1 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) ∈ U ∧
      ContMDiffOn 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ) ω
        (lieLog (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)) U ∧
      ∀ g ∈ U,
        lieExp (lieLog (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) g) =
          g) ∧
    AnalyticAt ℝ
      (fun p : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ ×
          LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ ↦
        lieLog (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (lieExp p.1 * lieExp p.2))
      (0, 0) := by
  let E₀₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E₁₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hE₀₁_sq : E₀₁ * E₀₁ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E₀₁, Matrix.mul_apply]
  have hE₁₀_sq : E₁₀ * E₁₀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E₁₀, Matrix.mul_apply]
  let g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨1 + E₀₁, 1 - E₀₁,
    by calc
      (1 + E₀₁) * (1 - E₀₁) = 1 - E₀₁ * E₀₁ := by noncomm_ring
      _ = 1 := by rw [hE₀₁_sq, sub_zero],
    by calc
      (1 - E₀₁) * (1 + E₀₁) = 1 - E₀₁ * E₀₁ := by noncomm_ring
      _ = 1 := by rw [hE₀₁_sq, sub_zero]⟩
  let h : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨1 + E₁₀, 1 - E₁₀,
    by calc
      (1 + E₁₀) * (1 - E₁₀) = 1 - E₁₀ * E₁₀ := by noncomm_ring
      _ = 1 := by rw [hE₁₀_sq, sub_zero],
    by calc
      (1 - E₁₀) * (1 + E₁₀) = 1 - E₁₀ * E₁₀ := by noncomm_ring
      _ = 1 := by rw [hE₁₀_sq, sub_zero]⟩
  have hnoncomm : g * h ≠ h * g := by
    intro heq
    have hval : ((1 + E₀₁) * (1 + E₁₀)) 0 0 = ((1 + E₁₀) * (1 + E₀₁)) 0 0 :=
      congrFun (congrFun (congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ ↦ u.val) heq) 0) 0
    have hlhs : ((1 + E₀₁) * (1 + E₁₀)) 0 0 = 2 := by
      simp [E₀₁, E₁₀, Matrix.mul_apply]
      norm_num
    have hrhs : ((1 + E₁₀) * (1 + E₀₁)) 0 0 = 1 := by
      simp [E₀₁, E₁₀, Matrix.mul_apply]
    linarith
  exact ⟨⟨g, h, hnoncomm⟩,
    contMDiff_lieExp_omega (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
    exists_isOpen_contMDiffOn_lieLog_omega (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
    analyticAt_lieLocalBCH_representative (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)⟩

/-- Concrete curved compact `1`-dimensional real-analytic Lie group witness on `Circle`
(modeled on `𝓡 1` via stereographic charts rather than an open subset of a normed space):
`lieExp` is globally `C^ω`, `lieLog` is `C^ω` at `1 : Circle`, and the local BCH representative is
real-analytic at `(0, 0)`. -/
theorem circle_analytic_lieExp_witness :
    ContMDiff 𝓘(ℝ, LeftInvariantDerivation (𝓡 1) Circle) (𝓡 1) ω
      (lieExp (I := 𝓡 1) (G := Circle)) ∧
    ContMDiffAt (𝓡 1) 𝓘(ℝ, LeftInvariantDerivation (𝓡 1) Circle) ω
      (lieLog (I := 𝓡 1) (G := Circle)) (1 : Circle) ∧
    AnalyticAt ℝ
      (fun p : LeftInvariantDerivation (𝓡 1) Circle × LeftInvariantDerivation (𝓡 1) Circle ↦
        lieLog (I := 𝓡 1) (lieExp p.1 * lieExp p.2))
      (0, 0) :=
  ⟨contMDiff_lieExp_omega (I := 𝓡 1) (G := Circle),
   contMDiffAt_lieLog_one_omega (I := 𝓡 1) (G := Circle),
   analyticAt_lieLocalBCH_representative (I := 𝓡 1) (G := Circle)⟩

end LieGroup

end LieGroupWitnesses
