/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Nonlinear
public import TauCeti.Analysis.PDE.Yamabe.ConformalLaplacian
public import TauCeti.Analysis.PDE.Yamabe.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Ops
import PaperLib.Geometry.Riemannian.Yamabe.AubinSobolev
import PaperLib.Geometry.Riemannian.Yamabe.EllipticBootstrap
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Trudinger–Aubin Subcritical Yamabe Minimizers

On a nonempty compact smooth boundaryless Riemannian manifold `(M, g)` of dimension
`n = finrank ℝ E > 2`, let `aₙ = conformalCoefficient n = 4(n - 1)/(n - 2)` and
`pₙ = criticalExponent n = 2n/(n - 2)`. For `u ∈ H¹(M)` and subcritical exponent `2 < p < pₙ`,
this module defines:

* the **conformal energy**
  `conformalEnergy I u = aₙ D(u, u) + ∫ R_g (toLp u)² dV`,
* the **subcritical Yamabe quotient**
  `subcriticalYamabeQuotient I p u = conformalEnergy I u / (∫ |toLp u|^p dV)^{2/p}`, and
* the **subcritical Yamabe infimum**
  `subcriticalYamabeInf I M p = sInf { subcriticalYamabeQuotient I p u | toLp u ≠ 0 }`,

and establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Complete API for `conformalEnergy`, `subcriticalYamabeQuotient`, and `subcriticalYamabeInf`,
   including agreement with `TauCeti.Yamabe.yamabeQuotient` at `p = pₙ`, contraction under
   `SobolevH1.absH1`, and weak lower semicontinuity along weak-`H¹` + strong-`L²` convergence.
2. Uniform lower boundedness and the unit-`L^p`-sphere characterization
   (`integral_sq_le_of_integral_rpow_eq_one`, `bddBelow_subcriticalYamabeQuotient`,
   `subcriticalYamabeInf_eq_sInf_unit_sphere`).
3. Direct-method existence of a nonnegative normalized weak subcritical Yamabe minimizer
   `u ∈ H¹(M)` satisfying the global homogeneous bound and weak Euler–Lagrange equation
   (`exists_weak_subcritical_yamabe_minimizer`).
4. Elliptic regularity and Hopf positivity (`exists_smooth_pos_subcritical_yamabe_minimizer`):
   on connected `(M, g)`, existence of a smooth everywhere-positive normalized minimizer
   `u_p ∈ C^∞(M)` solving the classical Euler–Lagrange PDE `L_g u_p = μ_p u_p^{p-1}` everywhere.

## Main definitions

* `PaperLib.ConformalGeometry.conformalEnergy`
* `PaperLib.ConformalGeometry.subcriticalYamabeQuotient`
* `PaperLib.ConformalGeometry.subcriticalYamabeInf`

## Main results

* `PaperLib.ConformalGeometry.conformalEnergy_ofSmooth`
* `PaperLib.ConformalGeometry.conformalEnergy_ofSmooth_eq_integral_mul_conformalLaplacian`
* `PaperLib.ConformalGeometry.conformalEnergy_smul`
* `PaperLib.ConformalGeometry.conformalEnergy_absH1_le`
* `PaperLib.ConformalGeometry.conformalEnergy_le_of_tendsto_weak_and_toLp`
* `PaperLib.ConformalGeometry.subcriticalYamabeQuotient_smul`
* `PaperLib.ConformalGeometry.subcriticalYamabeQuotient_ofSmooth_critical`
* `PaperLib.ConformalGeometry.integral_sq_le_of_integral_rpow_eq_one`
* `PaperLib.ConformalGeometry.bddBelow_subcriticalYamabeQuotient`
* `PaperLib.ConformalGeometry.neg_mul_rpow_le_subcriticalYamabeInf`
* `PaperLib.ConformalGeometry.subcriticalYamabeInf_eq_sInf_unit_sphere`
* `PaperLib.ConformalGeometry.subcriticalYamabeInf_le_subcriticalYamabeQuotient`
* `PaperLib.ConformalGeometry.exists_weak_subcritical_yamabe_minimizer`
* `PaperLib.ConformalGeometry.exists_smooth_pos_subcritical_yamabe_minimizer`

## References

* N. S. Trudinger, *Remarks concerning the conformal deformation of Riemannian structures on
  compact manifolds*, Ann. Scuola Norm. Sup. Pisa (3) 22 (1968), 265–274.
* T. Aubin, *Équations différentielles non linéaires et problème de Yamabe concernant la courbure
  scalaire*, J. Math. Pures Appl. (9) 55 (1976), no. 3, 269–296.
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. (N.S.) 17 (1987),
  no. 1, 37–91. doi:10.1090/s0273-0979-1987-15514-5
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TauCeti.Yamabe TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace PaperLib.ConformalGeometry

/-! ### Section 1: Conformal Energy and Subcritical Yamabe Quotient -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The **conformal energy** `E_g(u) = aₙ D(u, u) + ∫ R_g u² dV` on `H¹(M)`. -/
def conformalEnergy (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (u : SobolevH1 I M) : ℝ :=
  conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u u +
    ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp u x) ^ 2
      ∂riemannianVolume I M

/-- The **subcritical Yamabe quotient** `Q_{g, p}(u) = E_g(u) / (∫ |u|^p dV)^{2/p}` on `H¹(M)`. -/
def subcriticalYamabeQuotient (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : ℝ) (u : SobolevH1 I M) : ℝ :=
  conformalEnergy I u /
    (∫ x, |SobolevH1.toLp u x| ^ p ∂riemannianVolume I M) ^ (2 / p)

/-- The **subcritical Yamabe infimum** `μ_p(M, g) = inf { Q_{g, p}(u) | toLp u ≠ 0 }`. -/
def subcriticalYamabeInf (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : ℝ) : ℝ :=
  sInf (subcriticalYamabeQuotient I p '' {u : SobolevH1 I M | SobolevH1.toLp u ≠ 0})

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Unfolding lemma for `conformalEnergy`. -/
theorem conformalEnergy_def (u : SobolevH1 I M) :
    conformalEnergy I u =
      conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u u +
        ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp u x) ^ 2
          ∂riemannianVolume I M := by
  rfl

/-- Unfolding lemma for `subcriticalYamabeQuotient`. -/
theorem subcriticalYamabeQuotient_def (p : ℝ) (u : SobolevH1 I M) :
    subcriticalYamabeQuotient I p u =
      conformalEnergy I u /
        (∫ x, |SobolevH1.toLp u x| ^ p ∂riemannianVolume I M) ^ (2 / p) := by
  rfl

/-- Unfolding lemma for `subcriticalYamabeInf`. -/
theorem subcriticalYamabeInf_def (p : ℝ) :
    subcriticalYamabeInf I M p =
      sInf (subcriticalYamabeQuotient I p '' {u : SobolevH1 I M | SobolevH1.toLp u ≠ 0}) := by
  rfl

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Uniform bound on `|R_g|` on a compact smooth Riemannian manifold. -/
private theorem exists_bound_abs_scalarCurvature :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ x : M, |(leviCivitaConnection I M).scalarCurvature x| ≤ R₀ := by
  have hcont : Continuous (leviCivitaConnection I M).scalarCurvature :=
    continuous_scalarCurvature (leviCivitaConnection I M)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx := hC x (mem_univ x)
  rw [Real.norm_eq_abs] at hx
  exact hx.trans (le_max_left _ _)

/-- Integrability of `R_g * f * g` for `f, g ∈ L²(M, dV)`. -/
private theorem integrable_scalarCurvature_mul (f g : Lp ℝ 2 (riemannianVolume I M)) :
    Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x * (f x * g x))
      (riemannianVolume I M) := by
  obtain ⟨R₀, _, hR₀⟩ := exists_bound_abs_scalarCurvature (I := I) (M := M)
  have hcont := continuous_scalarCurvature (leviCivitaConnection I M)
  have hfg : Integrable (fun x ↦ f x * g x) (riemannianVolume I M) :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hbdd := hfg.bdd_mul hcont.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hR₀ x)
  exact hbdd

/-- Conformal energy on a smooth function `u ∈ C^∞(M)` equals the classical integral formula. -/
theorem conformalEnergy_ofSmooth (u : C^∞⟮I, M; ℝ⟯) :
    conformalEnergy I (SobolevH1.ofSmooth u) =
      ∫ x, (conformalCoefficient (finrank ℝ E) * ‖mgradient I u x‖ ^ 2 +
        (leviCivitaConnection I M).scalarCurvature x * (u x) ^ 2) ∂riemannianVolume I M := by
  set dV := riemannianVolume I M
  have hD : SobolevH1.dirichletForm (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth u) =
      ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV := by
    rw [SobolevH1.dirichletForm_ofSmooth]; simp only [real_inner_self_eq_norm_sq]; rfl
  have hR_ae : ∫ x, (leviCivitaConnection I M).scalarCurvature x *
        (SobolevH1.toLp (SobolevH1.ofSmooth u) x) ^ 2 ∂dV =
      ∫ x, (leviCivitaConnection I M).scalarCurvature x * (u x) ^ 2 ∂dV := by
    refine integral_congr_ae ?_
    filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq u] with x hx
    rw [hx]
  have hgrad_int : Integrable (fun x ↦ conformalCoefficient (finrank ℝ E) *
      ‖mgradient I u x‖ ^ 2) dV :=
    (((continuous_norm_mgradient
      (u.contMDiff.of_le (by simp))).pow 2).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR_int : Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x * (u x) ^ 2) dV :=
    ((continuous_scalarCurvature (leviCivitaConnection I M)).mul
      ((map_continuous u).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [conformalEnergy_def, hD, hR_ae, ← integral_const_mul, integral_add hgrad_int hR_int]

/-- Integration by parts: on a closed manifold, `conformalEnergy I (ofSmooth u) = ∫ u L_g u dV`. -/
theorem conformalEnergy_ofSmooth_eq_integral_mul_conformalLaplacian [I.Boundaryless]
    (u : C^∞⟮I, M; ℝ⟯) :
    conformalEnergy I (SobolevH1.ofSmooth u) =
      ∫ x, u x * conformalLaplacian I u x ∂riemannianVolume I M := by
  rw [conformalEnergy_ofSmooth,
    integral_mul_conformalLaplacian (I := I) (u.contMDiff.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) (u.contMDiff.of_le (by simp))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [real_inner_self_eq_norm_sq]; ring

/-- Quadratic homogeneity of the conformal energy: `E_g(c • u) = c² E_g(u)`. -/
theorem conformalEnergy_smul (c : ℝ) (u : SobolevH1 I M) :
    conformalEnergy I (c • u) = c ^ 2 * conformalEnergy I u := by
  set dV := riemannianVolume I M
  have hD : SobolevH1.dirichletForm (c • u) (c • u) = c ^ 2 * SobolevH1.dirichletForm u u := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  have hR : ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (c • u) x) ^ 2 ∂dV =
      c ^ 2 * ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp u x) ^ 2 ∂dV := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (SobolevH1.toLp u)] with x hx
    rw [map_smul, hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [conformalEnergy_def, conformalEnergy_def, hD, hR]; ring

/-- Conformal energy vanishes at `0`. -/
@[simp]
theorem conformalEnergy_zero : conformalEnergy I (0 : SobolevH1 I M) = 0 := by
  have h := conformalEnergy_smul (I := I) (0 : ℝ) (0 : SobolevH1 I M)
  simpa using h

/-- Conformal energy is even: `E_g(-u) = E_g(u)`. -/
@[simp]
theorem conformalEnergy_neg (u : SobolevH1 I M) : conformalEnergy I (-u) = conformalEnergy I u := by
  simpa using conformalEnergy_smul (I := I) (-1 : ℝ) u

/-- Taking the absolute value `absH1 u` does not increase the conformal energy (`n > 2`). -/
theorem conformalEnergy_absH1_le [I.Boundaryless] (hn : 2 < finrank ℝ E) (u : SobolevH1 I M) :
    conformalEnergy I (SobolevH1.absH1 u) ≤ conformalEnergy I u := by
  set dV := riemannianVolume I M
  have ha : 0 < conformalCoefficient (finrank ℝ E) := conformalCoefficient_pos hn
  have hD := SobolevH1.dirichletForm_absH1_le u
  have hR : ∫ x, (leviCivitaConnection I M).scalarCurvature x *
        (SobolevH1.toLp (SobolevH1.absH1 u) x) ^ 2 ∂dV =
      ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp u x) ^ 2 ∂dV := by
    refine integral_congr_ae ?_
    filter_upwards [SobolevH1.toLp_absH1_ae u] with x hx
    rw [hx, sq_abs]
  rw [conformalEnergy_def, conformalEnergy_def, hR]
  linarith [mul_le_mul_of_nonneg_left hD ha.le]

/-- Strong `L²` convergence implies convergence of the weighted scalar-curvature integral
`∫ R_g (toLp (u k))² dV → ∫ R_g (toLp w)² dV`. -/
private theorem tendsto_integral_scalarCurvature_sq_of_tendsto_toLp
    {u : ℕ → SobolevH1 I M} {w : SobolevH1 I M}
    (hL2 : Tendsto (fun k ↦ SobolevH1.toLp (u k)) atTop (𝓝 (SobolevH1.toLp w))) :
    Tendsto (fun k ↦ ∫ x, (leviCivitaConnection I M).scalarCurvature x *
        (SobolevH1.toLp (u k) x) ^ 2 ∂riemannianVolume I M) atTop
      (𝓝 (∫ x, (leviCivitaConnection I M).scalarCurvature x *
        (SobolevH1.toLp w x) ^ 2 ∂riemannianVolume I M)) := by
  set dV := riemannianVolume I M
  obtain ⟨R₀, hR₀_nn, hR₀⟩ := exists_bound_abs_scalarCurvature (I := I) (M := M)
  have hdiff (k : ℕ) :
      |∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (u k) x) ^ 2 ∂dV -
        ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp w x) ^ 2 ∂dV| ≤
      R₀ * (‖SobolevH1.toLp (u k)‖ + ‖SobolevH1.toLp w‖) *
        ‖SobolevH1.toLp (u k) - SobolevH1.toLp w‖ := by
    have hi1 : Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x *
        (SobolevH1.toLp (u k) x) ^ 2) dV := by
      simpa only [sq] using
        integrable_scalarCurvature_mul (SobolevH1.toLp (u k)) (SobolevH1.toLp (u k))
    have hi2 : Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x *
        (SobolevH1.toLp w x) ^ 2) dV := by
      simpa only [sq] using integrable_scalarCurvature_mul (SobolevH1.toLp w) (SobolevH1.toLp w)
    have hprod_int : Integrable (fun x ↦ R₀ * (|SobolevH1.toLp (u k) x + SobolevH1.toLp w x| *
        |SobolevH1.toLp (u k) x - SobolevH1.toLp w x|)) dV :=
      (((Lp.memLp (SobolevH1.toLp (u k))).add (Lp.memLp (SobolevH1.toLp w))).abs.integrable_mul
        ((Lp.memLp (SobolevH1.toLp (u k))).sub (Lp.memLp (SobolevH1.toLp w))).abs).const_mul R₀
    rw [← integral_sub hi1 hi2]
    have hpt (x : M) :
        |(leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (u k) x) ^ 2 -
          (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp w x) ^ 2| ≤
        R₀ * (|SobolevH1.toLp (u k) x + SobolevH1.toLp w x| *
          |SobolevH1.toLp (u k) x - SobolevH1.toLp w x|) := by
      rw [show (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (u k) x) ^ 2 -
          (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp w x) ^ 2 =
          (leviCivitaConnection I M).scalarCurvature x *
            ((SobolevH1.toLp (u k) x + SobolevH1.toLp w x) *
              (SobolevH1.toLp (u k) x - SobolevH1.toLp w x)) by ring,
        abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hR₀ x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hcs : ∫ x, |SobolevH1.toLp (u k) x + SobolevH1.toLp w x| *
        |SobolevH1.toLp (u k) x - SobolevH1.toLp w x| ∂dV ≤
        ‖SobolevH1.toLp (u k) + SobolevH1.toLp w‖ * ‖SobolevH1.toLp (u k) - SobolevH1.toLp w‖ := by
      have hae : (fun x ↦ |SobolevH1.toLp (u k) x + SobolevH1.toLp w x| *
          |SobolevH1.toLp (u k) x - SobolevH1.toLp w x|) =ᵐ[dV]
          fun x ↦ |(SobolevH1.toLp (u k) + SobolevH1.toLp w : Lp ℝ 2 dV) x| *
            |(SobolevH1.toLp (u k) - SobolevH1.toLp w : Lp ℝ 2 dV) x| := by
        filter_upwards [Lp.coeFn_add (SobolevH1.toLp (u k)) (SobolevH1.toLp w),
          Lp.coeFn_sub (SobolevH1.toLp (u k)) (SobolevH1.toLp w)] with x hx1 hx2
        rw [hx1, hx2, Pi.add_apply, Pi.sub_apply]
      rw [integral_congr_ae hae]
      have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ abs_nonneg _)
        (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using
          (Lp.memLp (SobolevH1.toLp (u k) + SobolevH1.toLp w)).norm)
        (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using
          (Lp.memLp (SobolevH1.toLp (u k) - SobolevH1.toLp w)).norm)
      have hnorm_eq (g : Lp ℝ 2 dV) : (∫ x, |g x| ^ (2 : ℝ) ∂dV) ^ (1 / (2 : ℝ)) = ‖g‖ := by
        have hsq : ∫ x, |g x| ^ (2 : ℝ) ∂dV = ‖g‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          rw [Real.rpow_two, sq_abs, sq]
          simp only [RCLike.inner_apply, conj_trivial]
        rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm_eq, hnorm_eq] at hhold
      exact hhold
    calc |∫ x, ((leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (u k) x) ^ 2 -
            (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp w x) ^ 2) ∂dV|
        ≤ ∫ x, |(leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (u k) x) ^ 2 -
            (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp w x) ^ 2| ∂dV :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, R₀ * (|SobolevH1.toLp (u k) x + SobolevH1.toLp w x| *
            |SobolevH1.toLp (u k) x - SobolevH1.toLp w x|) ∂dV :=
          integral_mono (hi1.sub hi2).abs hprod_int hpt
      _ = R₀ * ∫ x, |SobolevH1.toLp (u k) x + SobolevH1.toLp w x| *
            |SobolevH1.toLp (u k) x - SobolevH1.toLp w x| ∂dV := integral_const_mul _ _
      _ ≤ R₀ * (‖SobolevH1.toLp (u k) + SobolevH1.toLp w‖ *
            ‖SobolevH1.toLp (u k) - SobolevH1.toLp w‖) := mul_le_mul_of_nonneg_left hcs hR₀_nn
      _ ≤ R₀ * ((‖SobolevH1.toLp (u k)‖ + ‖SobolevH1.toLp w‖) *
            ‖SobolevH1.toLp (u k) - SobolevH1.toLp w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)) hR₀_nn
      _ = R₀ * (‖SobolevH1.toLp (u k)‖ + ‖SobolevH1.toLp w‖) *
            ‖SobolevH1.toLp (u k) - SobolevH1.toLp w‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun k ↦ R₀ * (‖SobolevH1.toLp (u k)‖ + ‖SobolevH1.toLp w‖) *
      ‖SobolevH1.toLp (u k) - SobolevH1.toLp w‖) atTop
      (𝓝 (R₀ * (‖SobolevH1.toLp w‖ + ‖SobolevH1.toLp w‖) * 0)) :=
    ((hL2.norm.add tendsto_const_nhds).const_mul R₀).mul
      (tendsto_iff_norm_sub_tendsto_zero.mp hL2)
  rw [mul_zero] at hrhs
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by simpa only [Real.norm_eq_abs] using hdiff k) hrhs

/-- **Weak lower semicontinuity of `conformalEnergy`**: if `u k ⇀ w` weakly in `H¹(M)` and
`toLp (u k) → toLp w` strongly in `L²(M)` with `conformalEnergy I (u k) ≤ B`, then
`conformalEnergy I w ≤ B`. -/
theorem conformalEnergy_le_of_tendsto_weak_and_toLp (hn : 2 < finrank ℝ E)
    {u : ℕ → SobolevH1 I M} {w : SobolevH1 I M}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) w)))
    (hL2 : Tendsto (fun k ↦ SobolevH1.toLp (u k)) atTop (𝓝 (SobolevH1.toLp w)))
    {B : ℝ} (hB : ∀ k, conformalEnergy I (u k) ≤ B) :
    conformalEnergy I w ≤ B := by
  set dV := riemannianVolume I M
  have ha : 0 < conformalCoefficient (finrank ℝ E) := conformalCoefficient_pos hn
  have hRlim := tendsto_integral_scalarCurvature_sq_of_tendsto_toLp hL2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ k in atTop,
      ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp w x) ^ 2 ∂dV - ε <
        ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (u k) x) ^ 2 ∂dV :=
    hRlim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hweakN : Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M) (u (k + N))) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) w)) :=
    hweak.comp (tendsto_add_atTop_nat N)
  have hDN (k : ℕ) : SobolevH1.dirichletForm (u (k + N)) (u (k + N)) ≤
      (B - ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp w x) ^ 2 ∂dV + ε) /
        conformalCoefficient (finrank ℝ E) := by
    rw [le_div_iff₀' ha]
    have h1 := hB (k + N)
    have h2 := hN (k + N) (Nat.le_add_left N k)
    rw [conformalEnergy_def] at h1
    linarith
  have hDw := SobolevH1.dirichletForm_le_of_tendsto_weak hweakN hDN
  rw [le_div_iff₀' ha] at hDw
  rw [conformalEnergy_def]
  linarith

/-- Scale invariance of the subcritical Yamabe quotient for `p > 0` and `c ≠ 0`. -/
theorem subcriticalYamabeQuotient_smul {p c : ℝ} (hp : 0 < p) (hc : c ≠ 0) (u : SobolevH1 I M) :
    subcriticalYamabeQuotient I p (c • u) = subcriticalYamabeQuotient I p u := by
  set dV := riemannianVolume I M
  have hden : (∫ x, |SobolevH1.toLp (c • u) x| ^ p ∂dV) ^ (2 / p) =
      c ^ 2 * (∫ x, |SobolevH1.toLp u x| ^ p ∂dV) ^ (2 / p) := by
    have hint : ∫ x, |SobolevH1.toLp (c • u) x| ^ p ∂dV =
        |c| ^ p * ∫ x, |SobolevH1.toLp u x| ^ p ∂dV := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c (SobolevH1.toLp u)] with x hx
      rw [map_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hint, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne', Real.rpow_two, sq_abs]
  rw [subcriticalYamabeQuotient_def, subcriticalYamabeQuotient_def, conformalEnergy_smul, hden,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- At the critical exponent `p = pₙ`, `subcriticalYamabeQuotient` agrees with
`TauCeti.Yamabe.yamabeQuotient` on smooth functions. -/
theorem subcriticalYamabeQuotient_ofSmooth_critical (u : C^∞⟮I, M; ℝ⟯) :
    subcriticalYamabeQuotient I (criticalExponent (finrank ℝ E)) (SobolevH1.ofSmooth u) =
      yamabeQuotient I u := by
  rw [subcriticalYamabeQuotient_def, conformalEnergy_ofSmooth, yamabeQuotient_def]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq u] with x hx
  rw [hx]

/-! ### Section 2: Lower Boundedness and Unit-Sphere Characterization -/

section UnitSphere

variable [I.Boundaryless]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Hölder inequality `∫ (toLp u)² dV ≤ Vol(M)^{1 - 2/p} (∫ |toLp u|^p dV)^{2/p}` for
`2 < p ≤ pₙ`. -/
private theorem integral_sq_le_totalVolume_mul_rpow (hn : 2 < finrank ℝ E) {p : ℝ}
    (hp2 : 2 < p) (hppn : p ≤ criticalExponent (finrank ℝ E)) (u : SobolevH1 I M) :
    ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume I M ≤
      riemannianTotalVolume I M ^ (1 - 2 / p) *
        (∫ x, |SobolevH1.toLp u x| ^ p ∂riemannianVolume I M) ^ (2 / p) := by
  set dV := riemannianVolume I M
  have hp0 : 0 < p := by linarith
  have hmem : MemLp (SobolevH1.toLp u) (ENNReal.ofReal p) dV :=
    memLp_of_le_criticalExponent hn (by linarith) hppn u
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp2.le
  have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := dV)
    (f := (SobolevH1.toLp u : M → ℝ)) h2p (Lp.aestronglyMeasurable _)
  rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp0.le] at hmono
  have hexp_nn : 0 ≤ (1 / 2 : ℝ) - 1 / p := sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hp2.le)
  have hfin2 : (dV univ) ^ ((1 / 2 : ℝ) - 1 / p) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg hexp_nn (measure_ne_top dV univ)
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hmem.eLpNorm_ne_top hfin2) hmono
  rw [ENNReal.toReal_mul, ← Lp.norm_def,
    ← ofReal_riemannianTotalVolume (I := I) (M := M), ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal riemannianTotalVolume_nonneg,
    hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)] at htoReal
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htoReal 2
  have hL2 : ‖SobolevH1.toLp u‖ ^ 2 = ∫ x, (SobolevH1.toLp u x) ^ 2 ∂dV := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, sq]; rfl
  have hnn : 0 ≤ ∫ x, |SobolevH1.toLp u x| ^ p ∂dV :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrpow1 : ((∫ x, ‖SobolevH1.toLp u x‖ ^ p ∂dV) ^ p⁻¹) ^ 2 =
      (∫ x, |SobolevH1.toLp u x| ^ p ∂dV) ^ (2 / p) := by
    simp only [Real.norm_eq_abs]
    rw [← Real.rpow_natCast (_ ^ p⁻¹) 2, ← Real.rpow_mul hnn,
      show p⁻¹ * (2 : ℕ) = 2 / p by push_cast; ring]
  have hrpow2 : (riemannianTotalVolume I M ^ ((1 / 2 : ℝ) - 1 / p)) ^ 2 =
      riemannianTotalVolume I M ^ (1 - 2 / p) := by
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul riemannianTotalVolume_nonneg]
    congr 1; push_cast; ring
  rw [hL2, mul_pow, hrpow1, hrpow2, mul_comm] at hsq
  exact hsq

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- For `2 < p ≤ pₙ`, any `u ∈ H¹(M)` with `∫ |toLp u|^p dV = 1` satisfies
`∫ (toLp u)² dV ≤ Vol(M)^{1 - 2/p}`. -/
theorem integral_sq_le_of_integral_rpow_eq_one (hn : 2 < finrank ℝ E) {p : ℝ}
    (hp2 : 2 < p) (hppn : p ≤ criticalExponent (finrank ℝ E)) {u : SobolevH1 I M}
    (hu : ∫ x, |SobolevH1.toLp u x| ^ p ∂riemannianVolume I M = 1) :
    ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume I M ≤
      riemannianTotalVolume I M ^ (1 - 2 / p) := by
  have h := integral_sq_le_totalVolume_mul_rpow hn hp2 hppn u
  rwa [hu, Real.one_rpow, mul_one] at h

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- If `toLp u ≠ 0` and `2 < p ≤ pₙ`, then `0 < ∫ |toLp u|^p dV`. -/
private theorem integral_abs_rpow_pos_of_toLp_ne_zero (hn : 2 < finrank ℝ E) {p : ℝ}
    (hp2 : 2 < p) (hppn : p ≤ criticalExponent (finrank ℝ E)) {u : SobolevH1 I M}
    (hu : SobolevH1.toLp u ≠ 0) :
    0 < ∫ x, |SobolevH1.toLp u x| ^ p ∂riemannianVolume I M := by
  have hnn : 0 ≤ ∫ x, |SobolevH1.toLp u x| ^ p ∂riemannianVolume I M :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  refine lt_of_le_of_ne hnn fun h0 ↦ hu ?_
  have h := integral_sq_le_totalVolume_mul_rpow hn hp2 hppn u
  rw [← h0, Real.zero_rpow (div_pos two_pos (by linarith)).ne', mul_zero] at h
  have hL2 : ‖SobolevH1.toLp u‖ ^ 2 = ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume I M := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, sq]
  have hnorm0 : ‖SobolevH1.toLp u‖ ^ 2 ≤ 0 := by rwa [hL2]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))

/-- Uniform lower bound on `subcriticalYamabeQuotient` in terms of `sup |R_g|`. -/
theorem neg_mul_rpow_le_subcriticalYamabeQuotient (hn : 2 < finrank ℝ E) {p R₀ : ℝ}
    (hp2 : 2 < p) (hppn : p ≤ criticalExponent (finrank ℝ E)) (hR₀_nn : 0 ≤ R₀)
    (hR₀ : ∀ x : M, |(leviCivitaConnection I M).scalarCurvature x| ≤ R₀)
    {u : SobolevH1 I M} (hu : SobolevH1.toLp u ≠ 0) :
    -R₀ * riemannianTotalVolume I M ^ (1 - 2 / p) ≤ subcriticalYamabeQuotient I p u := by
  set dV := riemannianVolume I M
  have hp_pos : 0 < ∫ x, |SobolevH1.toLp u x| ^ p ∂dV :=
    integral_abs_rpow_pos_of_toLp_ne_zero hn hp2 hppn hu
  have hden_pos : 0 < (∫ x, |SobolevH1.toLp u x| ^ p ∂dV) ^ (2 / p) := Real.rpow_pos_of_pos hp_pos _
  have hD_nn : 0 ≤ conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u u :=
    mul_nonneg (conformalCoefficient_pos hn).le (SobolevH1.dirichletForm_self_nonneg u)
  have hR_int : Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x *
      (SobolevH1.toLp u x) ^ 2) dV := by
    simpa only [sq] using integrable_scalarCurvature_mul (SobolevH1.toLp u) (SobolevH1.toLp u)
  have hsq_int : Integrable (fun x ↦ (SobolevH1.toLp u x) ^ 2) dV := (Lp.memLp _).integrable_sq
  have hR_lb : -R₀ * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂dV ≤
      ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp u x) ^ 2 ∂dV := by
    rw [← integral_const_mul]
    refine integral_mono (hsq_int.const_mul _) hR_int fun x ↦ ?_
    have h1 := (abs_le.mp (hR₀ x)).1
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hhold := integral_sq_le_totalVolume_mul_rpow hn hp2 hppn u
  have hE_lb : -R₀ * riemannianTotalVolume I M ^ (1 - 2 / p) *
      (∫ x, |SobolevH1.toLp u x| ^ p ∂dV) ^ (2 / p) ≤ conformalEnergy I u := by
    rw [conformalEnergy_def]
    have hmul : -R₀ * (riemannianTotalVolume I M ^ (1 - 2 / p) *
        (∫ x, |SobolevH1.toLp u x| ^ p ∂dV) ^ (2 / p)) ≤
        -R₀ * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂dV := by
      have := mul_le_mul_of_nonneg_left hhold hR₀_nn
      linarith
    linarith
  rw [subcriticalYamabeQuotient_def, le_div_iff₀ hden_pos]
  exact hE_lb

/-- The set of subcritical Yamabe quotients over nonzero `H¹` functions is bounded below. -/
theorem bddBelow_subcriticalYamabeQuotient (hn : 2 < finrank ℝ E) {p : ℝ}
    (hp2 : 2 < p) (hppn : p ≤ criticalExponent (finrank ℝ E)) :
    BddBelow (subcriticalYamabeQuotient I p '' {u : SobolevH1 I M | SobolevH1.toLp u ≠ 0}) := by
  obtain ⟨R₀, hR₀_nn, hR₀⟩ := exists_bound_abs_scalarCurvature (I := I) (M := M)
  refine ⟨-R₀ * riemannianTotalVolume I M ^ (1 - 2 / p), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact neg_mul_rpow_le_subcriticalYamabeQuotient hn hp2 hppn hR₀_nn hR₀ hu

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] in
/-- On a nonempty compact manifold, `SobolevH1.ofSmooth (ContMDiffMap.const 1)` has nonzero
`toLp`. -/
private theorem toLp_ofSmooth_const_one_ne_zero [Nonempty M] :
    SobolevH1.toLp (SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯)) ≠ 0 := by
  intro h0
  have hL2 : ‖SobolevH1.toLp (SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯))‖ ^ 2 =
      riemannianTotalVolume I M := by
    rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_toLp_ofSmooth]
    have h1 : ∫ x, (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯) x *
        (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯) x ∂riemannianVolume I M =
        ∫ _ : M, (1 : ℝ) ∂riemannianVolume I M :=
      integral_congr_ae (.of_forall fun _ ↦ by change (1 : ℝ) * 1 = 1; ring)
    rw [h1, integral_const, smul_eq_mul, mul_one, Measure.real,
      ← ofReal_riemannianTotalVolume, ENNReal.toReal_ofReal riemannianTotalVolume_nonneg]
  rw [h0, norm_zero, zero_pow two_ne_zero] at hL2
  exact (riemannianTotalVolume_pos (I := I) (M := M)).ne hL2

/-- Uniform lower bound on `subcriticalYamabeInf` in terms of `sup |R_g|`. -/
theorem neg_mul_rpow_le_subcriticalYamabeInf [Nonempty M] (hn : 2 < finrank ℝ E) {p R₀ : ℝ}
    (hp2 : 2 < p) (hppn : p ≤ criticalExponent (finrank ℝ E)) (hR₀_nn : 0 ≤ R₀)
    (hR₀ : ∀ x : M, |(leviCivitaConnection I M).scalarCurvature x| ≤ R₀) :
    -R₀ * riemannianTotalVolume I M ^ (1 - 2 / p) ≤ subcriticalYamabeInf I M p := by
  rw [subcriticalYamabeInf_def]
  refine le_csInf ⟨_, ⟨SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ)),
    toLp_ofSmooth_const_one_ne_zero, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact neg_mul_rpow_le_subcriticalYamabeQuotient hn hp2 hppn hR₀_nn hR₀ hu

/-- `subcriticalYamabeInf I M p ≤ subcriticalYamabeQuotient I p u` for every nonzero `u ∈ H¹(M)`. -/
theorem subcriticalYamabeInf_le_subcriticalYamabeQuotient (hn : 2 < finrank ℝ E) {p : ℝ}
    (hp2 : 2 < p) (hppn : p ≤ criticalExponent (finrank ℝ E)) {u : SobolevH1 I M}
    (hu : SobolevH1.toLp u ≠ 0) :
    subcriticalYamabeInf I M p ≤ subcriticalYamabeQuotient I p u :=
  csInf_le (bddBelow_subcriticalYamabeQuotient hn hp2 hppn) ⟨u, hu, rfl⟩

/-- **Unit-sphere characterization**: the subcritical Yamabe infimum equals the infimum of the
conformal energy over the unit `L^p` sphere `{u ∈ H¹(M) | ∫ |toLp u|^p dV = 1}`. -/
theorem subcriticalYamabeInf_eq_sInf_unit_sphere (hn : 2 < finrank ℝ E) {p : ℝ}
    (hp2 : 2 < p) (hppn : p ≤ criticalExponent (finrank ℝ E)) :
    subcriticalYamabeInf I M p =
      sInf (conformalEnergy I ''
        {u : SobolevH1 I M | ∫ x, |SobolevH1.toLp u x| ^ p ∂riemannianVolume I M = 1}) := by
  set dV := riemannianVolume I M
  have hp0 : 0 < p := by linarith
  rw [subcriticalYamabeInf_def]
  congr 1
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hIp_pos : 0 < ∫ x, |SobolevH1.toLp u x| ^ p ∂dV :=
      integral_abs_rpow_pos_of_toLp_ne_zero hn hp2 hppn hu
    let c : ℝ := (∫ x, |SobolevH1.toLp u x| ^ p ∂dV) ^ (-(1 / p))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hIp_pos _
    have hnorm1 : ∫ x, |SobolevH1.toLp (c • u) x| ^ p ∂dV = 1 := by
      have hint : ∫ x, |SobolevH1.toLp (c • u) x| ^ p ∂dV =
          |c| ^ p * ∫ x, |SobolevH1.toLp u x| ^ p ∂dV := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (SobolevH1.toLp u)] with x hx
        rw [map_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      rw [hint, abs_of_pos hc_pos]; dsimp only [c]
      rw [← Real.rpow_mul hIp_pos.le, neg_mul, one_div_mul_cancel hp0.ne',
        Real.rpow_neg_one, inv_mul_cancel₀ hIp_pos.ne']
    refine ⟨c • u, hnorm1, ?_⟩
    calc conformalEnergy I (c • u)
        = conformalEnergy I (c • u) / (1 : ℝ) ^ (2 / p) := by rw [Real.one_rpow, div_one]
      _ = subcriticalYamabeQuotient I p (c • u) := by rw [subcriticalYamabeQuotient_def, hnorm1]
      _ = subcriticalYamabeQuotient I p u := subcriticalYamabeQuotient_smul hp0 hc_pos.ne' u
  · rintro ⟨w, hw, rfl⟩
    have hw' : ∫ x, |SobolevH1.toLp w x| ^ p ∂dV = 1 := hw
    have hw_ne : SobolevH1.toLp w ≠ 0 := by
      intro h0
      have hint0 : ∫ x, |SobolevH1.toLp w x| ^ p ∂dV = 0 := by
        have hae : (fun x ↦ |SobolevH1.toLp w x| ^ p) =ᵐ[dV] fun _ ↦ (0 : ℝ) := by
          filter_upwards [h0 ▸ Lp.coeFn_zero ℝ 2 dV] with x hx
          rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp0.ne']
        rw [integral_congr_ae hae, integral_zero]
      linarith
    refine ⟨w, hw_ne, ?_⟩
    rw [subcriticalYamabeQuotient_def, hw', Real.one_rpow, div_one]

end UnitSphere

/-! ### Section 3: First Variation and Direct-Method Weak Subcritical Minimizers -/

section WeakMinimizer

variable [I.Boundaryless]

/-- Derivative of `t ↦ ∫ |f + t * g|^p` at `t = 0` for `p > 2` and `f ≥ 0` a.e. -/
private theorem hasDerivAt_integral_abs_rpow_add_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp2 : 2 < p) {f g : α → ℝ}
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, |f x + t * g x| ^ p ∂μ)
      (p * ∫ x, (f x) ^ (p - 1) * g x ∂μ) 0 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq_pos : 0 < p / (p - 1) := div_pos hp0 hp1
  have htriple :
      ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 := ⟨by
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hq_pos.le) (inv_nonneg.mpr hp0.le),
      show (p / (p - 1))⁻¹ + p⁻¹ = 1 by field_simp [hp1.ne', hp0.ne']; ring, ENNReal.ofReal_one]⟩
  have hdom_mem1 : MemLp (fun x ↦ (|f x| + |g x|) ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) μ := by
    have hsum : MemLp (fun x ↦ |f x| + |g x|) (ENNReal.ofReal p) μ := hf.abs.add hg.abs
    rw [← integrable_norm_rpow_iff
      ((hsum.aestronglyMeasurable.aemeasurable.pow_const (p - 1)).aestronglyMeasurable)
      (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
    have hi := hsum.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    refine hi.congr (.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ |f x| + |g x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), Real.norm_of_nonneg hnn,
      ← Real.rpow_mul hnn, mul_div_cancel₀ _ hp1.ne']
  have hdom : Integrable (fun x ↦ p * (|f x| + |g x|) ^ (p - 1) * |g x|) μ :=
    ((hdom_mem1.integrable_mul hg.abs).const_mul p).congr (.of_forall fun x ↦ by
      simp only [Pi.abs_apply, Pi.mul_apply]; ring)
  let F (t : ℝ) (x : α) : ℝ := |f x + t * g x| ^ p
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (((hf.aestronglyMeasurable.add
      (hg.aestronglyMeasurable.const_smul t)).norm.aemeasurable.pow_const p).aestronglyMeasurable)
  have hF_int (t : ℝ) : Integrable (F t) μ := by
    have hi := (hf.add (hg.const_smul t)).integrable_norm_rpow
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    exact hi.congr (.of_forall fun x ↦ by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs])
  let F' (t : ℝ) (x : α) : ℝ := p * |f x + t * g x| ^ (p - 2) * (f x + t * g x) * g x
  have hder_ae : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    refine .of_forall fun x t _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ f x + s * g x) (g x) t := by
      simpa using ((hasDerivAt_id t).mul_const (g x)).const_add (f x)
    have hbase : HasDerivAt (fun s : ℝ ↦ (f x + s * g x) ^ 2) (2 * (f x + t * g x) * g x) t := by
      simpa [mul_assoc] using h1.fun_pow 2
    have hcomp := (Real.hasDerivAt_rpow_const (Or.inr (by linarith : 1 ≤ p / 2))).comp t hbase
    have hfn : (fun s : ℝ ↦ ((f x + s * g x) ^ 2) ^ (p / 2)) = fun s ↦ F s x :=
      funext fun s ↦ by
        dsimp only [F]; rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (sq_nonneg _)]; congr 1; ring
    change HasDerivAt (fun s ↦ ((f x + s * g x) ^ 2) ^ (p / 2)) _ t at hcomp
    rw [hfn] at hcomp
    refine hcomp.congr_deriv ?_
    dsimp only [F']
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg _),
      show (1 / 2 : ℝ) * (p - 2) = p / 2 - 1 by ring]; ring
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖F' t x‖ ≤ p * (|f x| + |g x|) ^ (p - 1) * |g x| := by
    refine .of_forall fun x t ht ↦ ?_
    have ht1 : |t| ≤ 1 := (mem_ball_zero_iff.1 ht).le.trans (by norm_num)
    have htri : |f x + t * g x| ≤ |f x| + |g x| :=
      (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (g x)])
    have hp_abs : |f x + t * g x| ^ (p - 2) * |f x + t * g x| = |f x + t * g x| ^ (p - 1) := by
      rcases eq_or_lt_of_le (abs_nonneg (f x + t * g x)) with hz | hpos
      · rw [← hz, mul_zero, Real.zero_rpow hp1.ne']
      · rw [← Real.rpow_add_one hpos.ne' (p - 2)]; congr 1; ring
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hp0.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs,
      Real.norm_eq_abs, mul_assoc p, hp_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) htri hp1.le) hp0.le) (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    rw [← show (fun x ↦ p * ‖f x‖ ^ (p - 2) * f x * g x) = F' 0 from funext fun x ↦ by
      simp only [F', zero_mul, add_zero, Real.norm_eq_abs]]
    exact (((hf.aestronglyMeasurable.norm.aemeasurable.pow_const
      (p - 2)).aestronglyMeasurable.const_mul p).mul hf.aestronglyMeasurable).mul
      hg.aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds 0 zero_lt_one) (.of_forall hF_meas) (hF_int 0)
    hF'_meas hbound hdom hder_ae).2
  have heq_int : ∫ x, F' 0 x ∂μ = p * ∫ x, (f x) ^ (p - 1) * g x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hf0.mono fun x hx ↦ ?_)
    dsimp only [F']; rw [zero_mul, add_zero, abs_of_nonneg hx]
    rcases eq_or_lt_of_le hx with hx0 | hx_pos
    · rw [← hx0, mul_zero, zero_mul, Real.zero_rpow hp1.ne', zero_mul, mul_zero]
    · rw [mul_assoc p, mul_assoc p, show (f x) ^ (p - 2) * f x = (f x) ^ (p - 1) by
        rw [← Real.rpow_add_one hx_pos.ne' (p - 2)]; congr 1; ring]
  rwa [heq_int] at hderiv

omit [I.Boundaryless] in
/-- Quadratic expansion of `∫ R_g * (u + t • φ)² dV` in `t : ℝ`. -/
private theorem integral_scalarCurvature_add_smul_sq
    (u φ : Lp ℝ 2 (riemannianVolume I M)) (t : ℝ) :
    ∫ x, (leviCivitaConnection I M).scalarCurvature x * ((u + t • φ : Lp ℝ 2 _) x) ^ 2
        ∂riemannianVolume I M =
      ∫ x, (leviCivitaConnection I M).scalarCurvature x * (u x) ^ 2 ∂riemannianVolume I M +
        2 * t * ∫ x, (leviCivitaConnection I M).scalarCurvature x * u x * φ x
          ∂riemannianVolume I M +
        t ^ 2 * ∫ x, (leviCivitaConnection I M).scalarCurvature x * (φ x) ^ 2
          ∂riemannianVolume I M := by
  let dV := riemannianVolume I M
  let R := (leviCivitaConnection I M).scalarCurvature
  have hu_int : Integrable (fun x ↦ R x * (u x) ^ 2) dV := by
    simpa only [sq] using integrable_scalarCurvature_mul u u
  have hφ_int : Integrable (fun x ↦ R x * (φ x) ^ 2) dV := by
    simpa only [sq] using integrable_scalarCurvature_mul φ φ
  have huφ_int : Integrable (fun x ↦ R x * u x * φ x) dV := by
    simpa only [mul_assoc] using integrable_scalarCurvature_mul u φ
  have hae : (fun x ↦ R x * ((u + t • φ : Lp ℝ 2 dV) x) ^ 2) =ᵐ[dV]
      fun x ↦ (R x * (u x) ^ 2 + 2 * t * (R x * u x * φ x)) + t ^ 2 * (R x * (φ x) ^ 2) := by
    filter_upwards [Lp.coeFn_add u (t • φ), Lp.coeFn_smul t φ] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hae,
    integral_add (f := fun x ↦ R x * (u x) ^ 2 + 2 * t * (R x * u x * φ x))
      (g := fun x ↦ t ^ 2 * (R x * (φ x) ^ 2))
      (hu_int.add (huφ_int.const_mul (2 * t))) (hφ_int.const_mul (t ^ 2)),
    integral_add (f := fun x ↦ R x * (u x) ^ 2) (g := fun x ↦ 2 * t * (R x * u x * φ x))
      hu_int (huφ_int.const_mul (2 * t)),
    integral_const_mul, integral_const_mul]

/-- A.e. identification of `∫ |u + t * v|^q` with `∫ |toLp (u + t • v)|^q`. -/
private theorem integral_abs_Lp_add_smul_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 2 μ) (t q : ℝ) :
    ∫ x, |u x + t * v x| ^ q ∂μ = ∫ x, |(u + t • v : Lp ℝ 2 μ) x| ^ q ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u (t • v), Lp.coeFn_smul t v] with x hx1 hx2
  rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]

/-- First-variation Euler–Lagrange equation for a nonnegative global minimizer of
`conformalEnergy I v / (∫ |toLp v|^p dV)^{2/p}` on `H¹(M)`. -/
private theorem euler_lagrange_of_subcritical_minimizer (hn : 2 < finrank ℝ E)
    {p lam : ℝ} (hp2 : 2 < p) (hppn : p ≤ criticalExponent (finrank ℝ E))
    {u₀ : SobolevH1 I M}
    (hu₀_nn : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ SobolevH1.toLp u₀ x)
    (hu₀_norm : ∫ x, |SobolevH1.toLp u₀ x| ^ p ∂riemannianVolume I M = 1)
    (hE_u₀ : conformalEnergy I u₀ = lam)
    (hmin_all : ∀ v : SobolevH1 I M,
      lam * (∫ x, |SobolevH1.toLp v x| ^ p ∂riemannianVolume I M) ^ (2 / p) ≤
        conformalEnergy I v)
    (φ : SobolevH1 I M) :
    conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u₀ φ +
        ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u₀ x *
          SobolevH1.toLp φ x ∂riemannianVolume I M =
      lam * ∫ x, (SobolevH1.toLp u₀ x) ^ (p - 1) * SobolevH1.toLp φ x
        ∂riemannianVolume I M := by
  set dV := riemannianVolume I M
  let F (t : ℝ) : ℝ := ∫ x, |SobolevH1.toLp u₀ x + t * SobolevH1.toLp φ x| ^ p ∂dV
  have hF_der : HasDerivAt F
      (p * ∫ x, (SobolevH1.toLp u₀ x) ^ (p - 1) * SobolevH1.toLp φ x ∂dV) 0 :=
    hasDerivAt_integral_abs_rpow_add_smul hp2 hu₀_nn
      (memLp_of_le_criticalExponent hn (by linarith) hppn u₀)
      (memLp_of_le_criticalExponent hn (by linarith) hppn φ)
  have hF0 : F 0 = 1 := by simpa only [F, zero_mul, add_zero] using hu₀_norm
  have hF_pow := HasDerivAt.rpow_const hF_der (p := 2 / p)
    (Or.inl (by rw [hF0]; exact one_ne_zero))
  have hE_der : HasDerivAt (fun t : ℝ ↦ conformalEnergy I (u₀ + t • φ))
      (2 * (conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u₀ φ +
        ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u₀ x *
          SobolevH1.toLp φ x ∂dV)) 0 := by
    have hpoly (t : ℝ) : conformalEnergy I (u₀ + t • φ) =
        conformalEnergy I u₀ + t * (2 * (conformalCoefficient (finrank ℝ E) *
          SobolevH1.dirichletForm u₀ φ +
          ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u₀ x *
            SobolevH1.toLp φ x ∂dV)) + t ^ 2 * conformalEnergy I φ := by
      rw [conformalEnergy_def, conformalEnergy_def, conformalEnergy_def,
        map_add SobolevH1.toLp, map_smul SobolevH1.toLp,
        integral_scalarCurvature_add_smul_sq (SobolevH1.toLp u₀) (SobolevH1.toLp φ) t]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        SobolevH1.dirichletForm_comm φ u₀]
      ring
    simp_rw [hpoly]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (2 * (conformalCoefficient (finrank ℝ E) *
      SobolevH1.dirichletForm u₀ φ +
      ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u₀ x *
        SobolevH1.toLp φ x ∂dV))).const_add (conformalEnergy I u₀)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (conformalEnergy I φ))
  have hmin0 : IsLocalMin
      (fun t : ℝ ↦ conformalEnergy I (u₀ + t • φ) - lam * (F t) ^ (2 / p)) 0 := by
    refine .of_forall fun t ↦ ?_
    change conformalEnergy I (u₀ + (0 : ℝ) • φ) - lam * (F 0) ^ (2 / p) ≤
      conformalEnergy I (u₀ + t • φ) - lam * (F t) ^ (2 / p)
    rw [zero_smul, add_zero, hE_u₀, hF0, Real.one_rpow, mul_one, sub_self, sub_nonneg]
    dsimp only [F]
    rw [integral_abs_Lp_add_smul_rpow (SobolevH1.toLp u₀) (SobolevH1.toLp φ) t p,
      ← map_smul, ← map_add]
    exact hmin_all (u₀ + t • φ)
  have hzero := hmin0.hasDerivAt_eq_zero (hE_der.sub (hF_pow.const_mul lam))
  rw [hF0, Real.one_rpow, mul_one] at hzero
  have hp_ne : p ≠ 0 := by linarith
  have hsimp : lam * ((p * ∫ x, (SobolevH1.toLp u₀ x) ^ (p - 1) * SobolevH1.toLp φ x ∂dV) *
        (2 / p)) =
      2 * (lam * ∫ x, (SobolevH1.toLp u₀ x) ^ (p - 1) * SobolevH1.toLp φ x ∂dV) := by field_simp
  rw [hsimp] at hzero; linarith

/-- **Direct-method existence of a nonnegative normalized weak subcritical Yamabe minimizer.**
On any nonempty compact smooth boundaryless Riemannian manifold `(M, g)` of dimension `n > 2`,
for every subcritical exponent `2 < p < pₙ`, there exists `u ∈ H¹(M)` with `toLp u ≥ 0` a.e.,
`toLp u ≠ 0`, `∫ |toLp u|^p dV = 1`, `conformalEnergy I u = subcriticalYamabeInf I M p`,
satisfying the global homogeneous inequality and the weak Euler–Lagrange equation. -/
theorem exists_weak_subcritical_yamabe_minimizer [Nonempty M] (hn : 2 < finrank ℝ E)
    {p : ℝ} (hp2 : 2 < p) (hppn : p < criticalExponent (finrank ℝ E)) :
    ∃ u : SobolevH1 I M,
      (∀ᵐ x ∂riemannianVolume I M, 0 ≤ SobolevH1.toLp u x) ∧
      SobolevH1.toLp u ≠ 0 ∧
      ∫ x, |SobolevH1.toLp u x| ^ p ∂riemannianVolume I M = 1 ∧
      conformalEnergy I u = subcriticalYamabeInf I M p ∧
      (∀ v : SobolevH1 I M,
        subcriticalYamabeInf I M p *
            (∫ x, |SobolevH1.toLp v x| ^ p ∂riemannianVolume I M) ^ (2 / p) ≤
          conformalEnergy I v) ∧
      (∀ φ : SobolevH1 I M,
        conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u φ +
            ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u x *
              SobolevH1.toLp φ x ∂riemannianVolume I M =
          subcriticalYamabeInf I M p *
            ∫ x, (SobolevH1.toLp u x) ^ (p - 1) * SobolevH1.toLp φ x ∂riemannianVolume I M) := by
  set dV := riemannianVolume I M
  set μ := subcriticalYamabeInf I M p
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have ha : 0 < conformalCoefficient (finrank ℝ E) := conformalCoefficient_pos hn
  let S : Set (SobolevH1 I M) := {v : SobolevH1 I M | ∫ x, |SobolevH1.toLp v x| ^ p ∂dV = 1}
  have hS_ne : (conformalEnergy I '' S).Nonempty := by
    have hu1 :
        SobolevH1.toLp (SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯)) ≠ 0 :=
      toLp_ofSmooth_const_one_ne_zero
    have hIp_pos := integral_abs_rpow_pos_of_toLp_ne_zero hn hp2 hppn.le hu1
    let c : ℝ := (∫ x, |SobolevH1.toLp
      (SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯)) x| ^ p ∂dV) ^ (-(1 / p))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hIp_pos _
    refine ⟨conformalEnergy I (c • SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ))),
      c • SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ)), ?_, rfl⟩
    change ∫ x, |SobolevH1.toLp
      (c • SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯)) x| ^ p ∂dV = 1
    have hint : ∫ x, |SobolevH1.toLp
        (c • SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯)) x| ^ p ∂dV =
        |c| ^ p * ∫ x, |SobolevH1.toLp
          (SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯)) x| ^ p ∂dV := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c (SobolevH1.toLp
        (SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ) : C^∞⟮I, M; ℝ⟯)))] with x hx
      rw [map_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hint, abs_of_pos hc_pos]; dsimp only [c]
    rw [← Real.rpow_mul hIp_pos.le, neg_mul, one_div_mul_cancel hp0.ne',
      Real.rpow_neg_one, inv_mul_cancel₀ hIp_pos.ne']
  have hμ_eq : μ = sInf (conformalEnergy I '' S) :=
    subcriticalYamabeInf_eq_sInf_unit_sphere hn hp2 hppn.le
  have hbdd_S : BddBelow (conformalEnergy I '' S) := by
    have h := bddBelow_subcriticalYamabeQuotient (I := I) (M := M) hn hp2 hppn.le
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hv_ne : SobolevH1.toLp v ≠ 0 := by
      intro h0
      have hint0 : ∫ x, |SobolevH1.toLp v x| ^ p ∂dV = 0 := by
        have hae : (fun x ↦ |SobolevH1.toLp v x| ^ p) =ᵐ[dV] fun _ ↦ (0 : ℝ) := by
          filter_upwards [h0 ▸ Lp.coeFn_zero ℝ 2 dV] with x hx
          rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp0.ne']
        rw [integral_congr_ae hae, integral_zero]
      linarith [show ∫ x, |SobolevH1.toLp v x| ^ p ∂dV = 1 from hv]
    have hq : subcriticalYamabeQuotient I p v = conformalEnergy I v := by
      rw [subcriticalYamabeQuotient_def, show ∫ x, |SobolevH1.toLp v x| ^ p ∂dV = 1 from hv,
        Real.one_rpow, div_one]
    rw [← hq]
    exact hm ⟨v, hv_ne, rfl⟩
  -- Pick a nonnegative unit-sphere minimizing sequence `(v k)`.
  have hex (k : ℕ) : ∃ v ∈ S, conformalEnergy I v < μ + 1 / (k + 1 : ℝ) := by
    obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne (b := μ + 1 / (k + 1 : ℝ))
      (by rw [← hμ_eq]; linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])
    exact ⟨v, hv, hr⟩
  choose v₀ hv₀S hv₀E using hex
  let v : ℕ → SobolevH1 I M := fun k ↦ SobolevH1.absH1 (v₀ k)
  have hv_nn (k : ℕ) : ∀ᵐ x ∂dV, 0 ≤ SobolevH1.toLp (v k) x := by
    filter_upwards [SobolevH1.toLp_absH1_ae (v₀ k)] with x hx
    rw [hx]; exact abs_nonneg _
  have hv_norm (k : ℕ) : ∫ x, |SobolevH1.toLp (v k) x| ^ p ∂dV = 1 := by
    have hcongr : ∫ x, |SobolevH1.toLp (v k) x| ^ p ∂dV =
        ∫ x, |SobolevH1.toLp (v₀ k) x| ^ p ∂dV := by
      refine integral_congr_ae ?_
      filter_upwards [SobolevH1.toLp_absH1_ae (v₀ k)] with x hx
      rw [hx, abs_abs]
    rw [hcongr]; exact hv₀S k
  have hv_E_le (k : ℕ) : conformalEnergy I (v k) < μ + 1 / (k + 1 : ℝ) :=
    (conformalEnergy_absH1_le hn (v₀ k)).trans_lt (hv₀E k)
  -- Uniform `H¹` norm bound on `(v k)`.
  obtain ⟨R₀, hR₀_nn, hR₀⟩ := exists_bound_abs_scalarCurvature (I := I) (M := M)
  set Vpow := riemannianTotalVolume I M ^ (1 - 2 / p)
  have hVpow_nn : 0 ≤ Vpow := Real.rpow_nonneg riemannianTotalVolume_nonneg _
  have hv_L2_le (k : ℕ) : ‖SobolevH1.toLp (v k)‖ ^ 2 ≤ Vpow := by
    have hL2 : ‖SobolevH1.toLp (v k)‖ ^ 2 = ∫ x, (SobolevH1.toLp (v k) x) ^ 2 ∂dV := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [RCLike.inner_apply, conj_trivial, sq]; rfl
    rw [hL2]
    exact integral_sq_le_of_integral_rpow_eq_one hn hp2 hppn.le (hv_norm k)
  let Bsq : ℝ := max (((μ + 1) + R₀ * Vpow) / conformalCoefficient (finrank ℝ E) + Vpow) 0
  have hv_bdd (k : ℕ) : ‖v k‖ ≤ Real.sqrt Bsq := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [SobolevH1.norm_sq_eq_dirichletForm_add]
    have hR_lb : -R₀ * Vpow ≤ ∫ x, (leviCivitaConnection I M).scalarCurvature x *
        (SobolevH1.toLp (v k) x) ^ 2 ∂dV := by
      have hR_int : Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x *
          (SobolevH1.toLp (v k) x) ^ 2) dV := by
        simpa only [sq] using integrable_scalarCurvature_mul (SobolevH1.toLp (v k))
          (SobolevH1.toLp (v k))
      have h1 : -R₀ * ∫ x, (SobolevH1.toLp (v k) x) ^ 2 ∂dV ≤
          ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (v k) x) ^ 2 ∂dV := by
        rw [← integral_const_mul]
        refine integral_mono ((Lp.memLp _).integrable_sq.const_mul _) hR_int fun x ↦
          mul_le_mul_of_nonneg_right (abs_le.mp (hR₀ x)).1 (sq_nonneg _)
      have h2 := integral_sq_le_of_integral_rpow_eq_one hn hp2 hppn.le (hv_norm k)
      nlinarith
    have hE_ub : conformalEnergy I (v k) ≤ μ + 1 := by
      have h1 : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith [hv_E_le k]
    have hD_ub : SobolevH1.dirichletForm (v k) (v k) ≤
        ((μ + 1) + R₀ * Vpow) / conformalCoefficient (finrank ℝ E) := by
      rw [le_div_iff₀' ha]
      rw [conformalEnergy_def] at hE_ub
      linarith
    exact (add_le_add hD_ub (hv_L2_le k)).trans (le_max_left _ _)
  -- Extract convergent subsequence via subcritical Rellich–Kondrachov compactness.
  obtain ⟨u, φ, hφ, hweak, hL2, hLp_zero, hae⟩ :=
    exists_subseq_tendsto_weak_and_Lp_of_bounded (I := I) (M := M) hn hp1 hppn hv_bdd
  -- Nonnegativity of `toLp u`.
  have hu_nn : ∀ᵐ x ∂dV, 0 ≤ SobolevH1.toLp u x := by
    have hall : ∀ᵐ x ∂dV, ∀ j, 0 ≤ SobolevH1.toLp (v (φ j)) x :=
      ae_all_iff.2 fun j ↦ hv_nn (φ j)
    filter_upwards [hae, hall] with x hx hnn
    exact ge_of_tendsto' hx hnn
  -- Unit `L^p` norm of `toLp u`.
  have hu_norm : ∫ x, |SobolevH1.toLp u x| ^ p ∂dV = 1 := by
    have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
    have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hptop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
    have heLp_eq (w : SobolevH1 I M) :
        (eLpNorm (SobolevH1.toLp w) (ENNReal.ofReal p) dV).toReal =
          (∫ x, |SobolevH1.toLp w x| ^ p ∂dV) ^ p⁻¹ := by
      have hmem := memLp_of_le_criticalExponent hn hp1 hppn.le w
      rw [hmem.eLpNorm_eq_integral_rpow_norm hp0' hptop, ENNReal.toReal_ofReal hp0.le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
      simp only [Real.norm_eq_abs]; rfl
    have hdiff_eLp (j : ℕ) :
        (eLpNorm (fun x ↦ SobolevH1.toLp (v (φ j)) x - SobolevH1.toLp u x)
          (ENNReal.ofReal p) dV).toReal =
          (∫ x, |SobolevH1.toLp (v (φ j)) x - SobolevH1.toLp u x| ^ p ∂dV) ^ p⁻¹ := by
      have hmem := (memLp_of_le_criticalExponent hn hp1 hppn.le (v (φ j))).sub
        (memLp_of_le_criticalExponent hn hp1 hppn.le u)
      have h1 := hmem.eLpNorm_eq_integral_rpow_norm hp0' hptop
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      change (eLpNorm ((SobolevH1.toLp (v (φ j)) : M → ℝ) - (SobolevH1.toLp u : M → ℝ))
        (ENNReal.ofReal p) dV).toReal = _
      rw [h1, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
      simp only [Pi.sub_apply, Real.norm_eq_abs]; rfl
    have hdiff_zero : Tendsto (fun j ↦
        (eLpNorm (fun x ↦ SobolevH1.toLp (v (φ j)) x - SobolevH1.toLp u x)
          (ENNReal.ofReal p) dV).toReal) atTop (𝓝 0) := by
      simp_rw [hdiff_eLp]
      have h := ((Real.continuous_rpow_const (inv_nonneg.mpr hp0.le)).tendsto 0).comp hLp_zero
      simpa only [Function.comp_def, Real.zero_rpow (inv_ne_zero hp0.ne')] using h
    have htri (j : ℕ) :
        |1 - (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) dV).toReal| ≤
          (eLpNorm (fun x ↦ SobolevH1.toLp (v (φ j)) x - SobolevH1.toLp u x)
            (ENNReal.ofReal p) dV).toReal := by
      have hfv : (eLpNorm (SobolevH1.toLp (v (φ j))) (ENNReal.ofReal p) dV).toReal = 1 := by
        rw [heLp_eq, hv_norm, Real.one_rpow]
      rw [← hfv]
      have hmem_v := memLp_of_le_criticalExponent hn hp1 hppn.le (v (φ j))
      have hmem_u := memLp_of_le_criticalExponent hn hp1 hppn.le u
      have hmem_sub := hmem_v.sub hmem_u
      have h1 : eLpNorm (SobolevH1.toLp (v (φ j))) (ENNReal.ofReal p) dV ≤
          eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) dV +
            eLpNorm (fun x ↦ SobolevH1.toLp (v (φ j)) x - SobolevH1.toLp u x)
              (ENNReal.ofReal p) dV := by
        conv_lhs => rw [show (SobolevH1.toLp (v (φ j)) : M → ℝ) = (SobolevH1.toLp u : M → ℝ) +
          fun x ↦ SobolevH1.toLp (v (φ j)) x - SobolevH1.toLp u x from
          funext fun _ ↦ by dsimp; ring]
        exact eLpNorm_add_le hp_ge1
      have h2 : eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) dV ≤
          eLpNorm (SobolevH1.toLp (v (φ j))) (ENNReal.ofReal p) dV +
            eLpNorm (fun x ↦ SobolevH1.toLp (v (φ j)) x - SobolevH1.toLp u x)
              (ENNReal.ofReal p) dV := by
        conv_lhs => rw [show (SobolevH1.toLp u : M → ℝ) = (SobolevH1.toLp (v (φ j)) : M → ℝ) -
          fun x ↦ SobolevH1.toLp (v (φ j)) x - SobolevH1.toLp u x from
          funext fun _ ↦ by dsimp; ring]
        exact eLpNorm_sub_le hp_ge1
      have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmem_u.eLpNorm_ne_top,
        hmem_sub.eLpNorm_ne_top⟩) h1
      have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmem_v.eLpNorm_ne_top,
        hmem_sub.eLpNorm_ne_top⟩) h2
      rw [ENNReal.toReal_add hmem_u.eLpNorm_ne_top hmem_sub.eLpNorm_ne_top] at h1r
      rw [ENNReal.toReal_add hmem_v.eLpNorm_ne_top hmem_sub.eLpNorm_ne_top] at h2r
      change _ ≤ (eLpNorm ((SobolevH1.toLp (v (φ j)) : M → ℝ) - (SobolevH1.toLp u : M → ℝ))
        (ENNReal.ofReal p) dV).toReal
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdist0 : |1 - (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) dV).toReal| = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hdiff_zero htri) (abs_nonneg _)
    have he1 : (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) dV).toReal = 1 := by
      linarith [abs_eq_zero.mp hdist0]
    rw [heLp_eq] at he1
    have hnn : 0 ≤ ∫ x, |SobolevH1.toLp u x| ^ p ∂dV :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc ∫ x, |SobolevH1.toLp u x| ^ p ∂dV
        = ((∫ x, |SobolevH1.toLp u x| ^ p ∂dV) ^ p⁻¹) ^ p := by
          rw [← Real.rpow_mul hnn, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
      _ = (1 : ℝ) ^ p := by rw [he1]
      _ = 1 := Real.one_rpow p
  -- Nonzero `toLp u`.
  have hu_ne : SobolevH1.toLp u ≠ 0 := by
    intro h0
    have hint0 : ∫ x, |SobolevH1.toLp u x| ^ p ∂dV = 0 := by
      have hae0 : (fun x ↦ |SobolevH1.toLp u x| ^ p) =ᵐ[dV] fun _ ↦ (0 : ℝ) := by
        filter_upwards [h0 ▸ Lp.coeFn_zero ℝ 2 dV] with x hx
        rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp0.ne']
      rw [integral_congr_ae hae0, integral_zero]
    linarith
  -- Conformal energy achieves `μ`.
  have hu_E_eq : conformalEnergy I u = μ := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      have hweakN : Tendsto (fun j ↦ toWeakSpace ℝ (SobolevH1 I M) (v (φ (j + N)))) atTop
          (𝓝 (toWeakSpace ℝ (SobolevH1 I M) u)) := hweak.comp (tendsto_add_atTop_nat N)
      have hL2N : Tendsto (fun j ↦ SobolevH1.toLp (v (φ (j + N)))) atTop (𝓝 (SobolevH1.toLp u)) :=
        hL2.comp (tendsto_add_atTop_nat N)
      refine conformalEnergy_le_of_tendsto_weak_and_toLp hn hweakN hL2N fun j ↦ ?_
      have hφ_ge : N ≤ φ (j + N) := (Nat.le_add_left N j).trans (hφ.id_le _)
      have hinv_lt : (1 : ℝ) / (φ (j + N) + 1 : ℝ) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (N : ℝ) < (φ (j + N) : ℝ) + 1 := by
          have : (N : ℝ) ≤ (φ (j + N) : ℝ) := Nat.cast_le.mpr hφ_ge
          linarith
        have h2 : (1 : ℝ) < ε * (N : ℝ) := by
          rw [← div_lt_iff₀' hε, one_div]; exact hN
        nlinarith
      linarith [hv_E_le (φ (j + N))]
    · rw [hμ_eq]
      exact csInf_le hbdd_S ⟨u, hu_norm, rfl⟩
  -- Global homogeneous inequality for all `v : SobolevH1 I M`.
  have hmin_all (w : SobolevH1 I M) :
      μ * (∫ x, |SobolevH1.toLp w x| ^ p ∂dV) ^ (2 / p) ≤ conformalEnergy I w := by
    by_cases hw0 : SobolevH1.toLp w = 0
    · have hw_zero : w = 0 := SobolevH1.toLp_injective (by rw [hw0, map_zero])
      subst hw_zero
      have hint0 : ∫ x, |SobolevH1.toLp (0 : SobolevH1 I M) x| ^ p ∂dV = 0 := by
        have hae0 : (fun x ↦ |SobolevH1.toLp (0 : SobolevH1 I M) x| ^ p) =ᵐ[dV]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [map_zero (SobolevH1.toLp (I := I) (M := M)) ▸ Lp.coeFn_zero ℝ 2 dV]
            with x hx
          rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp0.ne']
        rw [integral_congr_ae hae0, integral_zero]
      rw [hint0, Real.zero_rpow (div_pos two_pos hp0).ne', mul_zero, conformalEnergy_zero]
    · have hIp_pos := integral_abs_rpow_pos_of_toLp_ne_zero hn hp2 hppn.le hw0
      have hden_pos : 0 < (∫ x, |SobolevH1.toLp w x| ^ p ∂dV) ^ (2 / p) :=
        Real.rpow_pos_of_pos hIp_pos _
      have hq := subcriticalYamabeInf_le_subcriticalYamabeQuotient hn hp2 hppn.le hw0
      rw [subcriticalYamabeQuotient_def, le_div_iff₀ hden_pos] at hq
      exact hq
  -- Assemble all conclusions including Euler–Lagrange equation.
  exact ⟨u, hu_nn, hu_ne, hu_norm, hu_E_eq, hmin_all,
    euler_lagrange_of_subcritical_minimizer hn hp2 hppn.le hu_nn hu_norm hu_E_eq hmin_all⟩

/-- **Trudinger–Aubin smooth positive subcritical Yamabe minimizer.**
On a compact connected smooth boundaryless Riemannian manifold `(M, g)` of dimension `n > 2`, for
every subcritical exponent `2 < p < pₙ`, there exists a smooth everywhere-positive function
`u_p ∈ C^∞(M)` with `∫ u_p^p dV = 1`, `conformalEnergy I (ofSmooth u_p) = subcriticalYamabeInf`,
global minimizing property, and classical Euler–Lagrange equation
`L_g u_p = subcriticalYamabeInf I M p * u_p^{p - 1}` everywhere on `M`. -/
theorem exists_smooth_pos_subcritical_yamabe_minimizer [ConnectedSpace M]
    (hn : 2 < finrank ℝ E) {p : ℝ} (hp2 : 2 < p) (hppn : p < criticalExponent (finrank ℝ E)) :
    ∃ u : C^∞⟮I, M; ℝ⟯,
      (∀ x : M, 0 < u x) ∧
      ∫ x, (u x) ^ p ∂riemannianVolume I M = 1 ∧
      conformalEnergy I (SobolevH1.ofSmooth u) = subcriticalYamabeInf I M p ∧
      (∀ v : SobolevH1 I M,
        subcriticalYamabeInf I M p *
            (∫ x, |SobolevH1.toLp v x| ^ p ∂riemannianVolume I M) ^ (2 / p) ≤
          conformalEnergy I v) ∧
      (∀ x : M, conformalLaplacian I u x = subcriticalYamabeInf I M p * (u x) ^ (p - 1)) := by
  obtain ⟨u, hu_nn, hu_ne, hu_norm, hu_E, hmin_all, hPDE⟩ :=
    exists_weak_subcritical_yamabe_minimizer (I := I) (M := M) hn hp2 hppn
  have hu_ne_H1 : u ≠ 0 := fun h0 ↦ hu_ne (by rw [h0, map_zero])
  obtain ⟨C, hC_pos, hC_sob⟩ := exists_critical_sobolev_bound_sobolevH1 (I := I) (M := M) hn
  have hSob : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
      ∀ w : SobolevH1 I M,
        MemLp (SobolevH1.toLp w) (ENNReal.ofReal (criticalExponent (finrank ℝ E)))
          (riemannianVolume I M) ∧
        C₁ * (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E)
            ∂riemannianVolume I M) ^ (2 / criticalExponent (finrank ℝ E)) ≤
          SobolevH1.dirichletForm w w +
            C₂ * ∫ x, (SobolevH1.toLp w x) ^ 2 ∂riemannianVolume I M := by
    refine ⟨C⁻¹, 1, inv_pos.2 hC_pos, zero_le_one, fun w ↦ ?_⟩
    obtain ⟨hmem, hbd⟩ := hC_sob w
    refine ⟨hmem, ?_⟩
    rw [one_mul, inv_mul_le_iff₀ hC_pos]
    linarith
  obtain ⟨w, hw_eq, hw_pos, hw_pde⟩ :=
    exists_smooth_pos_of_weak_yamabe_subcritical_or_critical (I := I) (M := M) hn hp2 hppn.le
      hu_nn hu_ne_H1 hSob hPDE
  have hw_ae : (SobolevH1.toLp u : M → ℝ) =ᵐ[riemannianVolume I M] w := by
    rw [← hw_eq]
    exact SobolevH1.toLp_ofSmooth_ae_eq w
  have hw_norm : ∫ x, (w x) ^ p ∂riemannianVolume I M = 1 := by
    rw [← hu_norm]
    refine integral_congr_ae (hw_ae.symm.mono fun x hx ↦ ?_)
    dsimp only
    rw [← hx, abs_of_pos (hw_pos x)]
  refine ⟨w, hw_pos, hw_norm, ?_, hmin_all, hw_pde⟩
  rw [hw_eq]
  exact hu_E

end WeakMinimizer

/-! ### Non-degenerate Witness on the Round 3-Sphere -/

private example :
    let S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    ∃ u : C^∞⟮𝓡 3, S3; ℝ⟯,
      (∀ x : S3, 0 < u x) ∧
      ∫ x, (u x) ^ (4 : ℝ) ∂riemannianVolume (𝓡 3) S3 = 1 ∧
      ∀ x : S3, conformalLaplacian (𝓡 3) u x =
        subcriticalYamabeInf (𝓡 3) S3 4 * (u x) ^ ((4 : ℝ) - 1) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨u, hpos, hnorm, -, -, hpde⟩ :=
    exists_smooth_pos_subcritical_yamabe_minimizer (I := 𝓡 3)
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (p := 4)
      (by simp) (by norm_num) (by simp [criticalExponent_def]; norm_num)
  exact ⟨u, hpos, hnorm, hpde⟩

end PaperLib.ConformalGeometry

end
