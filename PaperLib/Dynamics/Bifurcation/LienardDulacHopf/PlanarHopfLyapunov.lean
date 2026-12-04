/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.LimitCycle.Polar
public import PaperLib.Dynamics.Flow.PlanarODE.HopfBifurcation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Dynamics.Flow.PlanarODE.BendixsonDulac
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Planar Hopf First Lyapunov Coefficient and Normal-Form Limit Cycle Theory

This module develops the planar Hopf first Lyapunov coefficient (Guckenheimer–Holmes / Kuznetsov
formula), the four-parameter planar Hopf normal-form vector field, its exact first Lyapunov
coefficient, supercritical Hopf bifurcation, limit-cycle existence and uniqueness, global forward
orbital convergence, an implicit-transversality supercritical Hopf criterion, and concrete linear
center, Van der Pol, and normal-form verifications, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.Bifurcation.firstLyapunovCoefficient`: the first Lyapunov coefficient (first
  focal value) of a planar vector field at a point in `ℝ × ℝ`.
* `PaperLib.Dynamics.Bifurcation.hopfNormalFormVectorField`: the four-parameter planar Hopf
  normal-form vector field `V_{μ,ω,ℓ₁,β}`.

## Main results

* `PaperLib.Dynamics.Bifurcation.firstLyapunovCoefficient_eq_hopfNormalNonlinear`,
  `PaperLib.Dynamics.Bifurcation.firstLyapunovCoefficient_eq_of_third_deriv_zero`,
  `PaperLib.Dynamics.Bifurcation.firstLyapunovCoefficient_eq_guckenheimerHolmes`: expressions for
  the first Lyapunov coefficient in canonical Hopf normal coordinates, for vanishing third
  derivative, and via the Guckenheimer–Holmes partial-derivative formula.
* `PaperLib.Dynamics.Bifurcation.hopfNormalFormVectorField_zero`,
  `PaperLib.Dynamics.Bifurcation.hopfNormalFormVectorField_eq_lambdaOmegaField`,
  `PaperLib.Dynamics.Bifurcation.contDiff_hopfNormalFormVectorField`,
  `PaperLib.Dynamics.Bifurcation.hasFDerivAt_hopfNormalFormVectorField`,
  `PaperLib.Dynamics.Bifurcation.firstLyapunovCoefficient_hopfNormalFormVectorField`: equilibrium,
  polar `λ–ω` identification, smoothness, Fréchet derivative, and exact identity
  `ℓ₁(V_{0,ω,ℓ₁,β}, (0, 0)) = ℓ₁`.
* `PaperLib.Dynamics.Bifurcation.isSupercriticalHopfPoint_hopfNormalFormVectorField`,
  `PaperLib.Dynamics.Bifurcation.hopfNormalFormVectorField_noPeriodicOrbit_of_nonpos`,
  `PaperLib.Dynamics.Bifurcation.exists_forwardSolution_hopfNormalFormVectorField`,
  `PaperLib.Dynamics.Bifurcation.hopfNormalFormVectorField_limitCycle_of_pos`,
  `PaperLib.Dynamics.Bifurcation.hopfNormalFormVectorField_orbitalConvergence_of_pos`,
  `PaperLib.Dynamics.Bifurcation.firstLyapunovCoefficient_supercriticalHopf`: supercritical Hopf
  bifurcation dichotomy, nonexistence of periodic orbits for `μ ≤ 0`, global forward trajectories,
  limit-cycle existence and uniqueness, and global orbital convergence for `μ > 0`.
* `PaperLib.Dynamics.Bifurcation.isSupercriticalHopfPoint_of_implicit_transversality`,
  `PaperLib.Dynamics.Bifurcation.linearCenter_firstLyapunovCoefficient_zero`: implicit-function
  transversality criterion for supercritical Hopf points and vanishing first Lyapunov coefficient of
  a linear center.

## References

* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences 42, Springer-Verlag, New York, 1983, Section 3.4,
  ISBN 0-387-90819-6.
* Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, 3rd ed., Applied Mathematical
  Sciences 112, Springer, New York, 2004, Chapter 3, doi:10.1007/978-1-4757-3978-7.

## Tags

Hopf bifurcation, first Lyapunov coefficient, Guckenheimer–Holmes formula, normal form, limit cycle
-/

public section

noncomputable section

namespace PaperLib.Dynamics.Bifurcation

open Filter Metric Set Topology
open _root_.Dynamics
open PaperLib.Dynamics

/-! ### 1. First Lyapunov coefficient and Guckenheimer–Holmes formula -/

section FirstLyapunovCoefficient

/-- The first Lyapunov coefficient (first focal value) of a planar vector field
`V : ℝ × ℝ → ℝ × ℝ` at a point `p : ℝ × ℝ`. -/
def firstLyapunovCoefficient (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  PlanarODE.firstFocalValue V p

/-- Pointwise evaluation of `PaperLib.Dynamics.Bifurcation.firstLyapunovCoefficient`. -/
@[grind =]
theorem firstLyapunovCoefficient_apply (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    firstLyapunovCoefficient V p = PlanarODE.firstFocalValue V p := by
  rfl

/-- Expression of `firstLyapunovCoefficient` via the second and third partial derivatives of the
canonical Hopf normal-form remainder `(P, Q) = PaperLib.Dynamics.PlanarODE.hopfNormalNonlinear V p`.
-/
theorem firstLyapunovCoefficient_eq_hopfNormalNonlinear {V : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ 3 V p)
    (htr : (fderiv ℝ V p (1, 0)).1 + (fderiv ℝ V p (0, 1)).2 = 0)
    (hdet : 0 < (fderiv ℝ V p (1, 0)).1 * (fderiv ℝ V p (0, 1)).2 -
      (fderiv ℝ V p (0, 1)).1 * (fderiv ℝ V p (1, 0)).2) :
    let J := fderiv ℝ V p
    let ω := Real.sqrt ((J (1, 0)).1 * (J (0, 1)).2 - (J (0, 1)).1 * (J (1, 0)).2)
    let P : ℝ × ℝ → ℝ := fun q ↦ (PlanarODE.hopfNormalNonlinear V p q).1
    let Q : ℝ × ℝ → ℝ := fun q ↦ (PlanarODE.hopfNormalNonlinear V p q).2
    let u₀ : ℝ × ℝ := (1, 0)
    let v₀ : ℝ × ℝ := (0, 1)
    let P_uu := iteratedFDeriv ℝ 2 P (0, 0) ![u₀, u₀]
    let P_uv := iteratedFDeriv ℝ 2 P (0, 0) ![u₀, v₀]
    let P_vv := iteratedFDeriv ℝ 2 P (0, 0) ![v₀, v₀]
    let Q_uu := iteratedFDeriv ℝ 2 Q (0, 0) ![u₀, u₀]
    let Q_uv := iteratedFDeriv ℝ 2 Q (0, 0) ![u₀, v₀]
    let Q_vv := iteratedFDeriv ℝ 2 Q (0, 0) ![v₀, v₀]
    let P_uuu := iteratedFDeriv ℝ 3 P (0, 0) ![u₀, u₀, u₀]
    let P_uvv := iteratedFDeriv ℝ 3 P (0, 0) ![u₀, v₀, v₀]
    let Q_uuv := iteratedFDeriv ℝ 3 Q (0, 0) ![u₀, u₀, v₀]
    let Q_vvv := iteratedFDeriv ℝ 3 Q (0, 0) ![v₀, v₀, v₀]
    firstLyapunovCoefficient V p =
      (1 / 16) * (P_uuu + P_uvv + Q_uuv + Q_vvv) +
        (1 / (16 * ω)) *
          (P_uv * (P_uu + P_vv) - Q_uv * (Q_uu + Q_vv) - P_uu * Q_uu + P_vv * Q_vv) := by
  rw [firstLyapunovCoefficient_apply]
  exact PlanarODE.firstFocalValue_eq_hopfNormalNonlinear hV htr hdet

/-- Explicit formula for `firstLyapunovCoefficient` when the third Fréchet derivative of `V`
vanishes at `p`. -/
theorem firstLyapunovCoefficient_eq_of_third_deriv_zero {V : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ 2 V p)
    (hD3 : iteratedFDeriv ℝ 3 V p = 0)
    (htr : (fderiv ℝ V p (1, 0)).1 + (fderiv ℝ V p (0, 1)).2 = 0)
    (hdet : 0 < (fderiv ℝ V p (1, 0)).1 * (fderiv ℝ V p (0, 1)).2 -
      (fderiv ℝ V p (0, 1)).1 * (fderiv ℝ V p (1, 0)).2) :
    let J := fderiv ℝ V p
    let fx := (J (1, 0)).1
    let gx := (J (1, 0)).2
    let ω := Real.sqrt (fx * (J (0, 1)).2 - (J (0, 1)).1 * gx)
    let D₂ := iteratedFDeriv ℝ 2 V p
    let f_xx := (D₂ ![(1, 0), (1, 0)]).1
    let f_xy := (D₂ ![(1, 0), (0, 1)]).1
    let f_yy := (D₂ ![(0, 1), (0, 1)]).1
    let g_xx := (D₂ ![(1, 0), (1, 0)]).2
    let g_xy := (D₂ ![(1, 0), (0, 1)]).2
    let g_yy := (D₂ ![(0, 1), (0, 1)]).2
    let s := fx ^ 2 + ω ^ 2
    firstLyapunovCoefficient V p = (1 / (16 * gx * ω ^ 4)) * (
      -s ^ 2 * g_xx * (f_xx + g_xy) +
      s * gx * (fx * (f_xx ^ 2 - f_xx * g_xy - f_xy * g_xx - g_xx * g_yy - 2 * g_xy ^ 2) +
        gx * (f_xx * f_xy - g_xy * g_yy)) +
      gx ^ 2 * (2 * fx ^ 2 * (f_xx * f_xy - g_xy * g_yy) +
        fx * gx * (f_xx * f_yy + 2 * f_xy ^ 2 + f_xy * g_yy + f_yy * g_xy - g_yy ^ 2) +
        gx ^ 2 * f_yy * (f_xy + g_yy))) := by
  rw [firstLyapunovCoefficient_apply]
  exact PlanarODE.firstFocalValue_eq_of_third_deriv_zero hV hD3 htr hdet

/-- **Guckenheimer–Holmes first Lyapunov coefficient formula:** for a `C³` planar vector field in
standard linear normal form `V (x, y) = (-ω * y + P (x, y), ω * x + Q (x, y))` with `ω > 0`,
`P (0, 0) = Q (0, 0) = 0`, and `DP (0, 0) = DQ (0, 0) = 0`, the first Lyapunov coefficient at
`(0, 0)` is given by the Guckenheimer–Holmes second- and third-derivative formula. -/
theorem firstLyapunovCoefficient_eq_guckenheimerHolmes
    {V : ℝ × ℝ → ℝ × ℝ} {P Q : ℝ × ℝ → ℝ} {ω : ℝ}
    (hω : 0 < ω)
    (hV : ∀ p, V p = (-ω * p.2 + P p, ω * p.1 + Q p))
    (hP : ContDiffAt ℝ 3 P (0, 0)) (hQ : ContDiffAt ℝ 3 Q (0, 0))
    (hP0 : P (0, 0) = 0) (hQ0 : Q (0, 0) = 0)
    (hDP : fderiv ℝ P (0, 0) = 0) (hDQ : fderiv ℝ Q (0, 0) = 0) :
    let e₁ : ℝ × ℝ := (1, 0)
    let e₂ : ℝ × ℝ := (0, 1)
    let P_xx := iteratedFDeriv ℝ 2 P (0, 0) ![e₁, e₁]
    let P_xy := iteratedFDeriv ℝ 2 P (0, 0) ![e₁, e₂]
    let P_yy := iteratedFDeriv ℝ 2 P (0, 0) ![e₂, e₂]
    let Q_xx := iteratedFDeriv ℝ 2 Q (0, 0) ![e₁, e₁]
    let Q_xy := iteratedFDeriv ℝ 2 Q (0, 0) ![e₁, e₂]
    let Q_yy := iteratedFDeriv ℝ 2 Q (0, 0) ![e₂, e₂]
    let P_xxx := iteratedFDeriv ℝ 3 P (0, 0) ![e₁, e₁, e₁]
    let P_xyy := iteratedFDeriv ℝ 3 P (0, 0) ![e₁, e₂, e₂]
    let Q_xxy := iteratedFDeriv ℝ 3 Q (0, 0) ![e₁, e₁, e₂]
    let Q_yyy := iteratedFDeriv ℝ 3 Q (0, 0) ![e₂, e₂, e₂]
    firstLyapunovCoefficient V (0, 0) =
      (1 / 16) * (P_xxx + P_xyy + Q_xxy + Q_yyy) +
        (1 / (16 * ω)) *
          (P_xy * (P_xx + P_yy) - Q_xy * (Q_xx + Q_yy) - P_xx * Q_xx + P_yy * Q_yy) := by
  intro e₁ e₂ _P_xx _P_xy _P_yy _Q_xx _Q_xy _Q_yy _P_xxx _P_xyy _Q_xxy _Q_yyy
  -- Step 1: Compute `fderiv ℝ V (0, 0)` and verify trace/determinant and `C³` hypotheses.
  have hP_fd : HasFDerivAt P (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
    hDP ▸ (hP.differentiableAt (by norm_num)).hasFDerivAt
  have hQ_fd : HasFDerivAt Q (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
    hDQ ▸ (hQ.differentiableAt (by norm_num)).hasFDerivAt
  let L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((-ω) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ω • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hV_eq : V = fun p ↦ (-ω * p.2 + P p, ω * p.1 + Q p) := funext hV
  have hV_fd : HasFDerivAt V L₀ (0, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -ω * p.2 + P p)
        ((-ω) • ContinuousLinearMap.snd ℝ ℝ ℝ + 0) (0, 0) :=
      ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul (-ω)).add hP_fd
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ ω * p.1 + Q p)
        (ω • ContinuousLinearMap.fst ℝ ℝ ℝ + 0) (0, 0) :=
      ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul ω).add hQ_fd
    rw [hV_eq]
    refine (h1.prodMk h2).congr_fderiv ?_
    ext <;> simp [L₀]
  have hJ : fderiv ℝ V (0, 0) = L₀ := hV_fd.fderiv
  have hJ10 : fderiv ℝ V (0, 0) (1, 0) = (0, ω) := by rw [hJ]; simp [L₀]
  have hJ01 : fderiv ℝ V (0, 0) (0, 1) = (-ω, 0) := by rw [hJ]; simp [L₀]
  have htr : (fderiv ℝ V (0, 0) (1, 0)).1 + (fderiv ℝ V (0, 0) (0, 1)).2 = 0 := by
    rw [hJ10, hJ01]; ring
  have hdet : 0 < (fderiv ℝ V (0, 0) (1, 0)).1 * (fderiv ℝ V (0, 0) (0, 1)).2 -
      (fderiv ℝ V (0, 0) (0, 1)).1 * (fderiv ℝ V (0, 0) (1, 0)).2 := by
    rw [hJ10, hJ01]
    nlinarith [sq_pos_of_pos hω]
  have hV_cd : ContDiffAt ℝ 3 V (0, 0) := by
    rw [hV_eq]
    exact (((contDiff_snd.const_smul (-ω)).contDiffAt).add hP).prodMk
      (((contDiff_fst.const_smul ω).contDiffAt).add hQ)
  -- Step 2: Identify the normalizing frequency `ω` and canonical remainder `(P, Q)`.
  have hω_sq : Real.sqrt ((fderiv ℝ V (0, 0) (1, 0)).1 * (fderiv ℝ V (0, 0) (0, 1)).2 -
      (fderiv ℝ V (0, 0) (0, 1)).1 * (fderiv ℝ V (0, 0) (1, 0)).2) = ω := by
    rw [hJ10, hJ01]
    have hsq : (0 : ℝ) * 0 - -ω * ω = ω ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hω.le]
  have hnl_eq (q : ℝ × ℝ) : PlanarODE.hopfNormalNonlinear V (0, 0) q = (P q, Q q) := by
    rw [PlanarODE.hopfNormalNonlinear_def]
    dsimp only
    rw [hJ10, hJ01]
    have hsqrt : Real.sqrt ((0 : ℝ) * 0 - -ω * ω) = ω := by
      have hsq : (0 : ℝ) * 0 - -ω * ω = ω ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hω.le]
    have hd : q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ) / ω, ω / ω) = q := by
      ext <;> simp [div_self hω.ne']
    have h0q : ((0 : ℝ), (0 : ℝ)) + q = q := by ext <;> simp
    have hV0 : V (0, 0) = (0, 0) := by rw [hV (0, 0)]; simp [hP0, hQ0]
    have hJq : fderiv ℝ V (0, 0) q = (-ω * q.2, ω * q.1) := by
      rw [hJ]; ext <;> simp [L₀]
    rw [hsqrt, hd, h0q, hV0, hJq, hV q]
    ext <;> simp [div_self hω.ne']
  -- Step 3: Specialize `firstLyapunovCoefficient_eq_hopfNormalNonlinear`.
  have hP_nl : (fun q ↦ (PlanarODE.hopfNormalNonlinear V (0, 0) q).1) = P :=
    funext fun q ↦ congrArg Prod.fst (hnl_eq q)
  have hQ_nl : (fun q ↦ (PlanarODE.hopfNormalNonlinear V (0, 0) q).2) = Q :=
    funext fun q ↦ congrArg Prod.snd (hnl_eq q)
  have hmain := firstLyapunovCoefficient_eq_hopfNormalNonlinear hV_cd htr hdet
  dsimp only at hmain
  rwa [hω_sq, hP_nl, hQ_nl] at hmain

private def cubicGradCLM (a b c d : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (3 * a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (b * p.1 ^ 2 + 2 * c * p.1 * p.2 + 3 * d * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ

private def cubicHessRow₁ (a b c : ℝ) (v₃ : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (6 * a * v₃.1 + 2 * b * v₃.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (2 * b * v₃.1 + 2 * c * v₃.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

private def cubicHessRow₂ (b c d : ℝ) (v₃ : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (2 * b * v₃.1 + 2 * c * v₃.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (2 * c * v₃.1 + 6 * d * v₃.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma hasFDerivAt_cubicGradCLM_apply (a b c d : ℝ) (v₃ y : ℝ × ℝ) :
    HasFDerivAt (fun x ↦ cubicGradCLM a b c d x v₃)
      (y.1 • cubicHessRow₁ a b c v₃ + y.2 • cubicHessRow₂ b c d v₃) y := by
  have hLv (x : ℝ × ℝ) : cubicGradCLM a b c d x v₃ =
      (3 * a * x.1 ^ 2 + 2 * b * x.1 * x.2 + c * x.2 ^ 2) * v₃.1 +
        (b * x.1 ^ 2 + 2 * c * x.1 * x.2 + 3 * d * x.2 ^ 2) * v₃.2 := by
    simp [cubicGradCLM]
  simp_rw [hLv]
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
    hasFDerivAt_fst
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
    hasFDerivAt_snd
  have ht1 := ((((hf1.pow 2).const_mul (3 * a)).add ((hf1.const_mul (2 * b)).mul hf2)).add
    ((hf2.pow 2).const_mul c)).mul_const v₃.1
  have ht2 := ((((hf1.pow 2).const_mul b).add ((hf1.const_mul (2 * c)).mul hf2)).add
    ((hf2.pow 2).const_mul (3 * d))).mul_const v₃.2
  refine ((ht1.add ht2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [mul_assoc])).congr_fderiv ?_
  ext <;> simp [cubicHessRow₁, cubicHessRow₂] <;> ring

/-- Computes smoothness, vanishing `0`th–`2`nd derivatives, and the exact `3`rd derivative at
`(0, 0)` of a homogeneous cubic polynomial `a x³ + b x² y + c x y² + d y³`. -/
private lemma cubic_derivs_at_zero (a b c d : ℝ) :
    let F : ℝ × ℝ → ℝ := fun p ↦
      a * p.1 ^ 3 + b * p.1 ^ 2 * p.2 + c * p.1 * p.2 ^ 2 + d * p.2 ^ 3
    (∀ n : WithTop ℕ∞, ContDiff ℝ n F) ∧
      F (0, 0) = 0 ∧
      fderiv ℝ F (0, 0) = 0 ∧
      iteratedFDeriv ℝ 2 F (0, 0) = 0 ∧
      (∀ v₁ v₂ v₃ : ℝ × ℝ,
        iteratedFDeriv ℝ 3 F (0, 0) ![v₁, v₂, v₃] =
          6 * a * v₁.1 * v₂.1 * v₃.1 +
          2 * b * (v₁.1 * v₂.1 * v₃.2 + v₁.1 * v₂.2 * v₃.1 + v₁.2 * v₂.1 * v₃.1) +
          2 * c * (v₁.1 * v₂.2 * v₃.2 + v₁.2 * v₂.1 * v₃.2 + v₁.2 * v₂.2 * v₃.1) +
          6 * d * v₁.2 * v₂.2 * v₃.2) := by
  intro F
  -- Step 1: Smoothness and first Fréchet derivative `fderiv ℝ F = cubicGradCLM a b c d`.
  have hcd (n : WithTop ℕ∞) : ContDiff ℝ n F :=
    ((((contDiff_fst.pow 3).const_smul a).add
      (((contDiff_fst.pow 2).const_smul b).mul contDiff_snd)).add
      ((contDiff_fst.const_smul c).mul (contDiff_snd.pow 2))).add
      ((contDiff_snd.pow 3).const_smul d)
  have hF_fd (p : ℝ × ℝ) : HasFDerivAt F (cubicGradCLM a b c d p) p := by
    have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst
    have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_snd
    have h1 := (hf1.pow 3).const_mul a
    have h2 := ((hf1.pow 2).const_mul b).mul hf2
    have h3 := (hf1.const_mul c).mul (hf2.pow 2)
    have h4 := (hf2.pow 3).const_mul d
    refine (((h1.add h2).add h3).add h4).congr_fderiv ?_
    ext <;> simp [cubicGradCLM] <;> ring
  have hfd : fderiv ℝ F = cubicGradCLM a b c d := funext fun p ↦ (hF_fd p).fderiv
  have hL_cd : ContDiff ℝ 3 (cubicGradCLM a b c d) := hfd ▸ (hcd 4).fderiv_right (by norm_num)
  refine ⟨hcd, by simp [F], by rw [hfd]; ext <;> simp [cubicGradCLM], ?_, fun v₁ v₂ v₃ ↦ ?_⟩
  · -- Step 2: Vanishing of `iteratedFDeriv ℝ 2 F (0, 0)`.
    refine ContinuousMultilinearMap.ext fun m ↦ ?_
    rw [iteratedFDeriv_two_apply, hfd]
    have hL_diff : DifferentiableAt ℝ (cubicGradCLM a b c d) (0, 0) :=
      (hL_cd.contDiffAt (x := (0, 0))).differentiableAt (by norm_num)
    have hcomp : HasFDerivAt (fun x ↦ cubicGradCLM a b c d x (m 1))
        ((ContinuousLinearMap.apply ℝ ℝ (m 1)).comp (fderiv ℝ (cubicGradCLM a b c d) (0, 0)))
        (0, 0) :=
      (ContinuousLinearMap.apply ℝ ℝ (m 1)).hasFDerivAt.comp (0, 0) hL_diff.hasFDerivAt
    have h0 := (hasFDerivAt_cubicGradCLM_apply a b c d (m 1) (0, 0)).fderiv
    simpa using congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T (m 0)) (hcomp.fderiv.symm.trans h0)
  · -- Step 3: Exact third derivative at `(0, 0)` from the Hessian of `cubicGradCLM`.
    have h2 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := F) (x := (0, 0)) (n := 2)
      ![v₁, v₂, v₃]
    have hinit : Fin.init ![v₁, v₂, v₃] = ![v₁, v₂] := by funext i; fin_cases i <;> rfl
    have hlast : (![v₁, v₂, v₃] : Fin 3 → ℝ × ℝ) (Fin.last 2) = v₃ := rfl
    rw [hinit, hlast, hfd] at h2
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ v₃).iteratedFDeriv_comp_left
      (hL_cd.contDiffAt (x := (0, 0))) (i := 2) (by norm_num)
    have h2_eq : iteratedFDeriv ℝ 2 (cubicGradCLM a b c d) (0, 0) ![v₁, v₂] v₃ =
        iteratedFDeriv ℝ 2 (fun x ↦ cubicGradCLM a b c d x v₃) (0, 0) ![v₁, v₂] :=
      (DFunLike.congr_fun hcomp ![v₁, v₂]).symm
    let M₁ := cubicHessRow₁ a b c v₃
    let M₂ := cubicHessRow₂ b c d v₃
    let M : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun y ↦ y.1 • M₁ + y.2 • M₂
    have hfderiv_M : fderiv ℝ (fun x ↦ cubicGradCLM a b c d x v₃) = M :=
      funext fun y ↦ (hasFDerivAt_cubicGradCLM_apply a b c d v₃ y).fderiv
    have hM_der : HasFDerivAt M
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight M₁ +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight M₂) (0, 0) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const M₁).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const M₂)
    rw [h2, h2_eq, iteratedFDeriv_two_apply, hfderiv_M, hM_der.fderiv]
    simp [M₁, M₂, cubicHessRow₁, cubicHessRow₂]
    ring

end FirstLyapunovCoefficient

/-! ### 2. Planar Hopf normal-form vector field -/

section HopfNormalForm

/-- Canonical 4-parameter planar Hopf normal-form vector field
`V_{μ,ω,ℓ₁,β} (x, y) = (μ x - ω y + (ℓ₁ x - β y)(x² + y²),
ω x + μ y + (β x + ℓ₁ y)(x² + y²))`. -/
def hopfNormalFormVectorField (μ ω ℓ₁ β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (μ * p.1 - ω * p.2 + (ℓ₁ * p.1 - β * p.2) * (p.1 ^ 2 + p.2 ^ 2),
    ω * p.1 + μ * p.2 + (β * p.1 + ℓ₁ * p.2) * (p.1 ^ 2 + p.2 ^ 2))

/-- Pointwise evaluation of `PaperLib.Dynamics.Bifurcation.hopfNormalFormVectorField`. -/
@[grind =]
theorem hopfNormalFormVectorField_apply (μ ω ℓ₁ β : ℝ) (p : ℝ × ℝ) :
    hopfNormalFormVectorField μ ω ℓ₁ β p =
      (μ * p.1 - ω * p.2 + (ℓ₁ * p.1 - β * p.2) * (p.1 ^ 2 + p.2 ^ 2),
        ω * p.1 + μ * p.2 + (β * p.1 + ℓ₁ * p.2) * (p.1 ^ 2 + p.2 ^ 2)) := by
  rfl

/-- `hopfNormalFormVectorField` vanishes at the origin `(0, 0)`. -/
@[simp]
theorem hopfNormalFormVectorField_zero (μ ω ℓ₁ β : ℝ) :
    hopfNormalFormVectorField μ ω ℓ₁ β (0, 0) = (0, 0) := by
  simp [hopfNormalFormVectorField_apply]

/-- Identification of `hopfNormalFormVectorField` as a radial-angular `λ–ω` planar vector field
`PaperLib.Dynamics.lambdaOmegaField` with `λ(r) = μ + ℓ₁ r²` and `ω_ang(r) = ω + β r²`. -/
theorem hopfNormalFormVectorField_eq_lambdaOmegaField (μ ω ℓ₁ β : ℝ) :
    hopfNormalFormVectorField μ ω ℓ₁ β =
      lambdaOmegaField (fun r ↦ μ + ℓ₁ * r ^ 2) (fun r ↦ ω + β * r ^ 2) := by
  ext p <;> simp only [hopfNormalFormVectorField_apply, lambdaOmegaField_fst,
    lambdaOmegaField_snd, Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)] <;> ring

/-- Smoothness of `hopfNormalFormVectorField` at every smoothness order. -/
@[fun_prop]
theorem contDiff_hopfNormalFormVectorField (μ ω ℓ₁ β : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (hopfNormalFormVectorField μ ω ℓ₁ β) := by
  have heq : hopfNormalFormVectorField μ ω ℓ₁ β = fun p : ℝ × ℝ ↦
      (μ * p.1 - ω * p.2 + (ℓ₁ * p.1 - β * p.2) * (p.1 ^ 2 + p.2 ^ 2),
        ω * p.1 + μ * p.2 + (β * p.1 + ℓ₁ * p.2) * (p.1 ^ 2 + p.2 ^ 2)) :=
    funext (hopfNormalFormVectorField_apply μ ω ℓ₁ β)
  rw [heq]
  have hsq : ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  exact (((contDiff_fst.const_smul μ).sub (contDiff_snd.const_smul ω)).add
      (((contDiff_fst.const_smul ℓ₁).sub (contDiff_snd.const_smul β)).mul hsq)).prodMk
    (((contDiff_fst.const_smul ω).add (contDiff_snd.const_smul μ)).add
      (((contDiff_fst.const_smul β).add (contDiff_snd.const_smul ℓ₁)).mul hsq))

/-- Explicit Fréchet derivative of `hopfNormalFormVectorField` at every point `p : ℝ × ℝ`. -/
theorem hasFDerivAt_hopfNormalFormVectorField (μ ω ℓ₁ β : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (hopfNormalFormVectorField μ ω ℓ₁ β)
      (((μ + 3 * ℓ₁ * p.1 ^ 2 - 2 * β * p.1 * p.2 + ℓ₁ * p.2 ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-ω - β * p.1 ^ 2 + 2 * ℓ₁ * p.1 * p.2 - 3 * β * p.2 ^ 2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((ω + 3 * β * p.1 ^ 2 + 2 * ℓ₁ * p.1 * p.2 + β * p.2 ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (μ + ℓ₁ * p.1 ^ 2 + 2 * β * p.1 * p.2 + 3 * ℓ₁ * p.2 ^ 2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hsq : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((hf1.pow 2).add (hf2.pow 2)).congr_fderiv ?_
    ext <;> simp
  have h1 := ((hf1.const_mul μ).sub (hf2.const_mul ω)).add
    (((hf1.const_mul ℓ₁).sub (hf2.const_mul β)).mul hsq)
  have h2 := ((hf1.const_mul ω).add (hf2.const_mul μ)).add
    (((hf1.const_mul β).add (hf2.const_mul ℓ₁)).mul hsq)
  have heq : hopfNormalFormVectorField μ ω ℓ₁ β = fun q : ℝ × ℝ ↦
      (μ * q.1 - ω * q.2 + (ℓ₁ * q.1 - β * q.2) * (q.1 ^ 2 + q.2 ^ 2),
        ω * q.1 + μ * q.2 + (β * q.1 + ℓ₁ * q.2) * (q.1 ^ 2 + q.2 ^ 2)) :=
    funext (hopfNormalFormVectorField_apply μ ω ℓ₁ β)
  rw [heq]
  refine (h1.prodMk h2).congr_fderiv ?_
  ext <;> simp <;> ring

/-- **Exact first Lyapunov coefficient of the Hopf normal form:** for any `ω > 0` and any
parameters `ℓ₁, β : ℝ`, `firstLyapunovCoefficient (hopfNormalFormVectorField 0 ω ℓ₁ β) (0, 0) = ℓ₁`.
-/
theorem firstLyapunovCoefficient_hopfNormalFormVectorField {ω : ℝ} (hω : 0 < ω) (ℓ₁ β : ℝ) :
    firstLyapunovCoefficient (hopfNormalFormVectorField 0 ω ℓ₁ β) (0, 0) = ℓ₁ := by
  let P : ℝ × ℝ → ℝ := fun p ↦
    ℓ₁ * p.1 ^ 3 + (-β) * p.1 ^ 2 * p.2 + ℓ₁ * p.1 * p.2 ^ 2 + (-β) * p.2 ^ 3
  let Q : ℝ × ℝ → ℝ := fun p ↦
    β * p.1 ^ 3 + ℓ₁ * p.1 ^ 2 * p.2 + β * p.1 * p.2 ^ 2 + ℓ₁ * p.2 ^ 3
  have hP := cubic_derivs_at_zero ℓ₁ (-β) ℓ₁ (-β)
  have hQ := cubic_derivs_at_zero β ℓ₁ β ℓ₁
  have hV_eq : ∀ p : ℝ × ℝ,
      hopfNormalFormVectorField 0 ω ℓ₁ β p = (-ω * p.2 + P p, ω * p.1 + Q p) := by
    intro p
    rw [hopfNormalFormVectorField_apply]
    ext <;> simp only [P, Q] <;> ring
  have hGH := firstLyapunovCoefficient_eq_guckenheimerHolmes hω hV_eq
    ((hP.1 3).contDiffAt) ((hQ.1 3).contDiffAt) hP.2.1 hQ.2.1 hP.2.2.1 hQ.2.2.1
  dsimp only at hGH
  rw [hGH, hP.2.2.2.1, hQ.2.2.2.1, hP.2.2.2.2, hP.2.2.2.2, hQ.2.2.2.2, hQ.2.2.2.2]
  simp only [zero_apply, add_zero, mul_zero, sub_zero, zero_mul]
  ring

end HopfNormalForm

/-! ### 3. Supercritical Hopf bifurcation, uniqueness, and global orbital convergence -/

section SupercriticalHopf

/-- When `ω > 0` and `ℓ₁ < 0`, the family `μ ↦ hopfNormalFormVectorField μ ω ℓ₁ β` undergoes a
supercritical Hopf bifurcation at `(μ₀, x₀) = (0, (0, 0))`. -/
theorem isSupercriticalHopfPoint_hopfNormalFormVectorField
    {ω ℓ₁ : ℝ} (hω : 0 < ω) (hℓ : ℓ₁ < 0) (β : ℝ) :
    PlanarODE.IsSupercriticalHopfPoint
      (fun μ ↦ hopfNormalFormVectorField μ ω ℓ₁ β) 0 (0, 0) := by
  let V := fun μ ↦ hopfNormalFormVectorField μ ω ℓ₁ β
  have hfd (μ : ℝ) : HasFDerivAt (V μ)
      ((μ • ContinuousLinearMap.fst ℝ ℝ ℝ - ω • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ω • ContinuousLinearMap.fst ℝ ℝ ℝ + μ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
    refine (hasFDerivAt_hopfNormalFormVectorField μ ω ℓ₁ β (0, 0)).congr_fderiv ?_
    ext <;> simp
  rw [PlanarODE.isSupercriticalHopfPoint_iff, PlanarODE.isHopfPoint_iff]
  refine ⟨⟨⟨Set.univ, isOpen_univ, mem_univ _, ?_⟩, ?_, ?_, ?_, fun _ ↦ (0, 0),
      differentiableAt_const _, rfl, Filter.Eventually.of_forall fun μ ↦ by simp, ?_⟩, ?_⟩
  · change ContDiffOn ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦
      hopfNormalFormVectorField q.1 ω ℓ₁ β q.2) Set.univ
    have hμ : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.1) := contDiff_fst
    have hx : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) := contDiff_fst.comp contDiff_snd
    have hy : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) := contDiff_snd.comp contDiff_snd
    have hsq : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1 ^ 2 + q.2.2 ^ 2) :=
      (hx.pow 2).add (hy.pow 2)
    have hcd : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦
        (q.1 * q.2.1 - ω * q.2.2 + (ℓ₁ * q.2.1 - β * q.2.2) * (q.2.1 ^ 2 + q.2.2 ^ 2),
         ω * q.2.1 + q.1 * q.2.2 + (β * q.2.1 + ℓ₁ * q.2.2) * (q.2.1 ^ 2 + q.2.2 ^ 2))) :=
      (((hμ.mul hx).sub (hy.const_smul ω)).add
        (((hx.const_smul ℓ₁).sub (hy.const_smul β)).mul hsq)).prodMk
      (((hx.const_smul ω).add (hμ.mul hy)).add
        (((hx.const_smul β).add (hy.const_smul ℓ₁)).mul hsq))
    have heq : (fun q : ℝ × (ℝ × ℝ) ↦ hopfNormalFormVectorField q.1 ω ℓ₁ β q.2) =
        fun q : ℝ × (ℝ × ℝ) ↦
          (q.1 * q.2.1 - ω * q.2.2 + (ℓ₁ * q.2.1 - β * q.2.2) * (q.2.1 ^ 2 + q.2.2 ^ 2),
           ω * q.2.1 + q.1 * q.2.2 + (β * q.2.1 + ℓ₁ * q.2.2) * (q.2.1 ^ 2 + q.2.2 ^ 2)) :=
      funext fun q ↦ hopfNormalFormVectorField_apply q.1 ω ℓ₁ β q.2
    rw [heq]
    exact hcd.contDiffOn
  · simp
  · rw [(hfd 0).fderiv]; simp
  · rw [(hfd 0).fderiv]
    simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply,
      smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    nlinarith [sq_pos_of_pos hω]
  · have htr_eq : (fun μ ↦ (fderiv ℝ (V μ) (0, 0) (1, 0)).1 +
        (fderiv ℝ (V μ) (0, 0) (0, 1)).2) = fun μ ↦ 2 * μ := by
      ext μ
      rw [(hfd μ).fderiv]
      simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      ring
    rw [htr_eq]
    have hd : HasDerivAt (fun μ : ℝ ↦ 2 * μ) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    rw [hd.deriv]
    norm_num
  · rw [← firstLyapunovCoefficient_apply, firstLyapunovCoefficient_hopfNormalFormVectorField hω]
    exact hℓ

private lemma fst_sq_add_snd_sq_pos {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    0 < p.1 ^ 2 + p.2 ^ 2 := by
  rcases ne_or_eq p.1 0 with h1 | h1
  · linarith [sq_pos_of_ne_zero h1, sq_nonneg p.2]
  · have h2 : p.2 ≠ 0 := fun h2 ↦ hp (Prod.ext h1 h2)
    linarith [sq_nonneg p.1, sq_pos_of_ne_zero h2]

private lemma hasDerivAt_sq_radius_hopfNormalForm {μ ω ℓ₁ β : ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (hopfNormalFormVectorField μ ω ℓ₁ β (γ t)) t) :
    HasDerivAt (fun s ↦ (γ s).1 ^ 2 + (γ s).2 ^ 2)
      (2 * (μ + ℓ₁ * ((γ t).1 ^ 2 + (γ t).2 ^ 2)) * ((γ t).1 ^ 2 + (γ t).2 ^ 2)) t := by
  rw [hopfNormalFormVectorField_eq_lambdaOmegaField] at hγ
  simpa [Real.sq_sqrt (by positivity : 0 ≤ (γ t).1 ^ 2 + (γ t).2 ^ 2)] using
    hasDerivAt_fst_sq_add_snd_sq_of_lambdaOmegaField hγ

/-- When `ω > 0`, `ℓ₁ < 0`, and `μ ≤ 0`, `hopfNormalFormVectorField μ ω ℓ₁ β` admits no
nonconstant periodic orbit in `ℝ × ℝ`. -/
theorem hopfNormalFormVectorField_noPeriodicOrbit_of_nonpos
    {ω ℓ₁ μ : ℝ} (_hω : 0 < ω) (hℓ : ℓ₁ < 0) (hμ : μ ≤ 0) (β : ℝ) :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, HasDerivAt γ (hopfNormalFormVectorField μ ω ℓ₁ β (γ t)) t) := by
  rintro ⟨γ, T, hT, hper, hnc, hγ⟩
  have hV_cd : ContDiffOn ℝ 1 (hopfNormalFormVectorField μ ω ℓ₁ β) Set.univ :=
    (contDiff_hopfNormalFormVectorField μ ω ℓ₁ β).contDiffOn
  have hV_ne : ∀ t : ℝ, hopfNormalFormVectorField μ ω ℓ₁ β (γ t) ≠ 0 :=
    PlanarODE.vecField_ne_zero_of_nonconstant_solution
      isOpen_univ hV_cd (fun _ ↦ mem_univ _) hγ hnc
  have hu_pos (t : ℝ) : 0 < (γ t).1 ^ 2 + (γ t).2 ^ 2 :=
    fst_sq_add_snd_sq_pos fun h0 ↦ hV_ne t (by rw [h0, hopfNormalFormVectorField_zero]; rfl)
  have hu_deriv (t : ℝ) :
      HasDerivAt (fun s ↦ (γ s).1 ^ 2 + (γ s).2 ^ 2)
        (2 * (μ + ℓ₁ * ((γ t).1 ^ 2 + (γ t).2 ^ 2)) * ((γ t).1 ^ 2 + (γ t).2 ^ 2)) t :=
    hasDerivAt_sq_radius_hopfNormalForm (hγ t)
  have hneg (t : ℝ) :
      2 * (μ + ℓ₁ * ((γ t).1 ^ 2 + (γ t).2 ^ 2)) * ((γ t).1 ^ 2 + (γ t).2 ^ 2) < 0 := by
    have hu : 0 < (γ t).1 ^ 2 + (γ t).2 ^ 2 := hu_pos t
    have hrad : μ + ℓ₁ * ((γ t).1 ^ 2 + (γ t).2 ^ 2) < 0 := by nlinarith
    nlinarith
  exact PlanarODE.not_periodic_of_strict_lyapunov
    (H := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) hu_deriv (Or.inr hneg) ⟨T, hT, hper⟩

/-- Explicit squared-radius Bernoulli solution obtained by time-rescaling
`PaperLib.Dynamics.stuartLandauRadius` via `s = (-ℓ₁) * t` with `γ = -μ / ℓ₁`. -/
private noncomputable def hopfBernoulliSqRadius (μ ℓ₁ u₀ t : ℝ) : ℝ :=
  stuartLandauRadius (-μ / ℓ₁) (Real.sqrt u₀) ((-ℓ₁) * t) ^ 2

private lemma hopfBernoulliDenom_pos {μ ℓ₁ u₀ t : ℝ}
    (hμ : 0 < μ) (hℓ : ℓ₁ < 0) (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    0 < 1 + ((-μ / ℓ₁ - u₀) / u₀) * Real.exp (-2 * μ * t) := by
  have hden := stuartLandauDenom_pos (div_pos_of_neg_of_neg (neg_neg_of_pos hμ) hℓ)
    (Real.sqrt_pos.mpr hu₀) (mul_nonneg (neg_nonneg.mpr hℓ.le) ht)
  have hexp : -2 * (-μ / ℓ₁) * (-ℓ₁ * t) = -2 * μ * t := by
    field_simp [hℓ.ne]
  rwa [Real.sq_sqrt hu₀.le, hexp] at hden

private lemma hopfBernoulliSqRadius_pos {μ ℓ₁ u₀ t : ℝ}
    (hμ : 0 < μ) (hℓ : ℓ₁ < 0) (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    0 < hopfBernoulliSqRadius μ ℓ₁ u₀ t :=
  sq_pos_of_pos <| stuartLandauRadius_pos (div_pos_of_neg_of_neg (neg_neg_of_pos hμ) hℓ)
    (Real.sqrt_pos.mpr hu₀) (mul_nonneg (neg_nonneg.mpr hℓ.le) ht)

private lemma hopfBernoulliSqRadius_zero {μ ℓ₁ u₀ : ℝ}
    (hμ : 0 < μ) (hℓ : ℓ₁ < 0) (hu₀ : 0 < u₀) :
    hopfBernoulliSqRadius μ ℓ₁ u₀ 0 = u₀ := by
  rw [hopfBernoulliSqRadius, mul_zero,
    stuartLandauRadius_zero (div_pos_of_neg_of_neg (neg_neg_of_pos hμ) hℓ) (Real.sqrt_pos.mpr hu₀),
    Real.sq_sqrt hu₀.le]

private lemma hasDerivAt_hopfBernoulliSqRadius {μ ℓ₁ u₀ t : ℝ}
    (hμ : 0 < μ) (hℓ : ℓ₁ < 0) (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    HasDerivAt (hopfBernoulliSqRadius μ ℓ₁ u₀)
      (2 * (μ + ℓ₁ * hopfBernoulliSqRadius μ ℓ₁ u₀ t) *
        hopfBernoulliSqRadius μ ℓ₁ u₀ t) t := by
  have hr2 : 0 < -μ / ℓ₁ := div_pos_of_neg_of_neg (neg_neg_of_pos hμ) hℓ
  have hlin : HasDerivAt (fun s : ℝ ↦ -ℓ₁ * s) (-ℓ₁) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-ℓ₁)
  have hcomp : HasDerivAt (fun s ↦ stuartLandauRadius (-μ / ℓ₁) (Real.sqrt u₀) (-ℓ₁ * s))
      (((-μ / ℓ₁ - stuartLandauRadius (-μ / ℓ₁) (Real.sqrt u₀) (-ℓ₁ * t) ^ 2) *
        stuartLandauRadius (-μ / ℓ₁) (Real.sqrt u₀) (-ℓ₁ * t)) * (-ℓ₁)) t :=
    (hasDerivAt_stuartLandauRadius hr2 (Real.sqrt_pos.mpr hu₀)
      (mul_nonneg (neg_nonneg.mpr hℓ.le) ht)).comp t hlin
  have hsq : HasDerivAt (hopfBernoulliSqRadius μ ℓ₁ u₀)
      (↑(2 : ℕ) * stuartLandauRadius (-μ / ℓ₁) (Real.sqrt u₀) (-ℓ₁ * t) ^ (2 - 1) *
        (((-μ / ℓ₁ - stuartLandauRadius (-μ / ℓ₁) (Real.sqrt u₀) (-ℓ₁ * t) ^ 2) *
          stuartLandauRadius (-μ / ℓ₁) (Real.sqrt u₀) (-ℓ₁ * t)) * (-ℓ₁))) t :=
    hcomp.pow 2
  refine hsq.congr_deriv ?_
  simp only [hopfBernoulliSqRadius, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  field_simp [hℓ.ne]
  ring

private lemma tendsto_hopfBernoulliSqRadius_atTop {μ ℓ₁ u₀ : ℝ}
    (hμ : 0 < μ) (hℓ : ℓ₁ < 0) :
    Tendsto (hopfBernoulliSqRadius μ ℓ₁ u₀) atTop (𝓝 (-μ / ℓ₁)) := by
  have hr2 : 0 < -μ / ℓ₁ := div_pos_of_neg_of_neg (neg_neg_of_pos hμ) hℓ
  have hmul : Tendsto (fun t : ℝ ↦ -ℓ₁ * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (neg_pos.mpr hℓ) tendsto_id
  have hrad := ((tendsto_stuartLandauRadius_atTop hr2 (Real.sqrt u₀)).comp hmul).pow 2
  rwa [Real.sq_sqrt hr2.le] at hrad

private lemma radial_eq_hopfBernoulliSqRadius {μ ℓ₁ : ℝ}
    (hμ : 0 < μ) (hℓ : ℓ₁ < 0)
    {u : ℝ → ℝ} (hu_nonneg : ∀ t ≥ 0, 0 ≤ u t) (hu₀ : 0 < u 0)
    (hu_deriv : ∀ t ≥ 0, HasDerivAt u (2 * (μ + ℓ₁ * u t) * u t) t) :
    ∀ t ≥ 0, u t = hopfBernoulliSqRadius μ ℓ₁ (u 0) t := by
  let v := hopfBernoulliSqRadius μ ℓ₁ (u 0)
  let h : ℝ → ℝ := fun t ↦ (u t / v t - 1) ^ 2
  have hv_pos (t : ℝ) (ht : 0 ≤ t) : 0 < v t :=
    hopfBernoulliSqRadius_pos hμ hℓ hu₀ ht
  have hv_deriv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt v (2 * (μ + ℓ₁ * v t) * v t) t :=
    hasDerivAt_hopfBernoulliSqRadius hμ hℓ hu₀ ht
  have hh_deriv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt h (4 * ℓ₁ * u t * (u t / v t - 1) ^ 2) t := by
    have hdiv : HasDerivAt (fun s ↦ u s / v s)
        ((2 * (μ + ℓ₁ * u t) * u t * v t - u t * (2 * (μ + ℓ₁ * v t) * v t)) / v t ^ 2) t :=
      (hu_deriv t ht).fun_div (hv_deriv t ht) (hv_pos t ht).ne'
    have hsq := (hdiv.sub_const 1).pow 2
    convert hsq using 1
    have hv_ne : v t ≠ 0 := (hv_pos t ht).ne'
    have hpow : (u t / v t - 1) ^ ((2 : ℕ) - 1) = u t / v t - 1 := by norm_num
    have hcast : (↑(2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hpow, hcast]
    field_simp [hv_ne]
    ring
  have hh_cont : ContinuousOn h (Ici 0) :=
    fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
  have hh_anti : AntitoneOn h (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hh_cont
      (f' := fun t ↦ 4 * ℓ₁ * u t * (u t / v t - 1) ^ 2)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hh_deriv t ht.le).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have h12 : 4 * ℓ₁ * u t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (hu_nonneg t ht.le)
      exact mul_nonpos_of_nonpos_of_nonneg h12 (sq_nonneg _)
  intro t ht
  have hle : h t ≤ h 0 := hh_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hh0 : h 0 = 0 := by
    simp [h, v, hopfBernoulliSqRadius_zero hμ hℓ hu₀, div_self hu₀.ne']
  rw [hh0] at hle
  have heq0 : (u t / v t - 1) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  have hq1 : u t / v t = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp heq0)
  calc u t = (u t / v t) * v t := (div_mul_cancel₀ _ (hv_pos t ht).ne').symm
    _ = 1 * v t := by rw [hq1]
    _ = v t := one_mul _

/-- Every point `p : ℝ × ℝ` on the circle `p.1² + p.2² = r²` (`0 < r`) has the form
`PaperLib.Dynamics.polarCoord r θ` for some angle `θ : ℝ`. -/
private lemma exists_polarCoord_eq_of_sq_add_sq {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 = r ^ 2) :
    ∃ θ : ℝ, polarCoord r θ = p := by
  let z : ℂ := ⟨p.1, p.2⟩
  have hz_norm : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (p.1 * p.1 + p.2 * p.2) = r
    have hsq : p.1 * p.1 + p.2 * p.2 = r ^ 2 := by simpa [sq] using hp
    rw [hsq, Real.sqrt_sq hr.le]
  refine ⟨Complex.arg z, ?_⟩
  ext
  · change r * Real.cos (Complex.arg z) = p.1
    rw [← hz_norm, Complex.norm_mul_cos_arg]
  · change r * Real.sin (Complex.arg z) = p.2
    rw [← hz_norm, Complex.norm_mul_sin_arg]

/-- Global forward-time existence for `hopfNormalFormVectorField`: for `μ > 0`, `ℓ₁ < 0`,
and any `x₀ ≠ (0, 0)`, there exists an explicit closed-form forward trajectory `γ` starting
at `x₀` and solving `γ'(t) = hopfNormalFormVectorField μ ω ℓ₁ β (γ t)` for all `t ≥ 0`. -/
theorem exists_forwardSolution_hopfNormalFormVectorField
    {ω ℓ₁ μ : ℝ} (hμ : 0 < μ) (hℓ : ℓ₁ < 0) (β : ℝ) {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = x₀ ∧
      ∀ t ≥ 0, HasDerivAt γ (hopfNormalFormVectorField μ ω ℓ₁ β (γ t)) t := by
  -- Step 1: Decompose `x₀` in polar coordinates and define the explicit radial-angular solution.
  have hu₀ : 0 < x₀.1 ^ 2 + x₀.2 ^ 2 := fst_sq_add_snd_sq_pos hx₀
  set u₀ := x₀.1 ^ 2 + x₀.2 ^ 2
  set r₀ := Real.sqrt u₀
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hu₀
  have hx₀_sq : x₀.1 ^ 2 + x₀.2 ^ 2 = r₀ ^ 2 := (Real.sq_sqrt hu₀.le).symm
  obtain ⟨θ₀, hθ₀⟩ := exists_polarCoord_eq_of_sq_add_sq hr₀_pos hx₀_sq
  have hr2_pos : 0 < -μ / ℓ₁ := div_pos_of_neg_of_neg (neg_neg_of_pos hμ) hℓ
  let r : ℝ → ℝ := fun t ↦ stuartLandauRadius (-μ / ℓ₁) r₀ (-ℓ₁ * t)
  set c := (-μ / ℓ₁ - u₀) / u₀
  let D : ℝ → ℝ := fun t ↦ 1 + c * Real.exp (-2 * μ * t)
  let θ : ℝ → ℝ := fun t ↦
    θ₀ + ω * t + (β * (-μ / ℓ₁) / (2 * μ)) * (2 * μ * t + Real.log (D t) - Real.log (D 0))
  let γ : ℝ → ℝ × ℝ := fun t ↦ polarCoord (r t) (θ t)
  refine ⟨γ, ?_, fun t ht ↦ ?_⟩
  · have hr0 : r 0 = r₀ := by
      simp [r, stuartLandauRadius_zero hr2_pos hr₀_pos]
    have hth0 : θ 0 = θ₀ := by simp [θ]
    simp only [γ, hr0, hth0, hθ₀]
  · -- Step 2: Differentiate the rescaled Stuart–Landau radius `r` and angular phase `θ`.
    have hr_pos : 0 < r t :=
      stuartLandauRadius_pos hr2_pos hr₀_pos (mul_nonneg (neg_nonneg.mpr hℓ.le) ht)
    have hr_sq : r t ^ 2 = (-μ / ℓ₁) / D t := by
      have hsq := sq_stuartLandauRadius hr2_pos hr₀_pos (mul_nonneg (neg_nonneg.mpr hℓ.le) ht)
      have hexp : -2 * (-μ / ℓ₁) * (-ℓ₁ * t) = -2 * μ * t := by
        field_simp [hℓ.ne]
      rwa [hx₀_sq.symm, hexp] at hsq
    have hD_pos : 0 < D t := hopfBernoulliDenom_pos hμ hℓ hu₀ ht
    have hr_deriv : HasDerivAt r ((μ + ℓ₁ * r t ^ 2) * r t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -ℓ₁ * s) (-ℓ₁) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-ℓ₁)
      have hcomp := (hasDerivAt_stuartLandauRadius hr2_pos hr₀_pos
        (mul_nonneg (neg_nonneg.mpr hℓ.le) ht)).comp t hlin
      refine hcomp.congr_deriv ?_
      change ((-μ / ℓ₁ - r t ^ 2) * r t) * (-ℓ₁) = (μ + ℓ₁ * r t ^ 2) * r t
      field_simp [hℓ.ne]
      ring
    have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * μ * s))
        (Real.exp (-2 * μ * t) * (-2 * μ)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * μ * s) (-2 * μ) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 * μ)
      exact (Real.hasDerivAt_exp (-2 * μ * t)).comp t hlin
    have hD_deriv : HasDerivAt D (c * (Real.exp (-2 * μ * t) * (-2 * μ))) t := by
      simpa only [D] using (hexp.const_mul c).const_add 1
    have hlog : HasDerivAt (fun s ↦ Real.log (D s))
        ((c * (Real.exp (-2 * μ * t) * (-2 * μ))) / D t) t :=
      hD_deriv.log hD_pos.ne'
    have hth_deriv : HasDerivAt θ (ω + β * r t ^ 2) t := by
      have hlin1 : HasDerivAt (fun s ↦ θ₀ + ω * s) ω t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ω).const_add θ₀
      have hlin2 : HasDerivAt (fun s ↦ 2 * μ * s) (2 * μ) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * μ)
      have hbr : HasDerivAt (fun s ↦ 2 * μ * s + Real.log (D s) - Real.log (D 0))
          (2 * μ + c * (Real.exp (-2 * μ * t) * (-2 * μ)) / D t) t :=
        (hlin2.add hlog).sub_const (Real.log (D 0))
      have hcomb := hlin1.add (hbr.const_mul (β * (-μ / ℓ₁) / (2 * μ)))
      refine hcomb.congr_deriv ?_
      change ω + β * (-μ / ℓ₁) / (2 * μ) *
        (2 * μ + c * (Real.exp (-2 * μ * t) * (-2 * μ)) / D t) = ω + β * r t ^ 2
      have hD_eq : 1 + c * Real.exp (-2 * μ * t) = D t := rfl
      have hD_cancel : 2 * μ + c * (Real.exp (-2 * μ * t) * (-2 * μ)) / D t = 2 * μ / D t := by
        have hnum : 2 * μ * D t + c * (Real.exp (-2 * μ * t) * (-2 * μ)) = 2 * μ := by
          rw [← hD_eq]
          ring
        rw [add_div' _ _ _ hD_pos.ne', hnum]
      rw [hD_cancel, hr_sq]
      field_simp [hμ.ne', hD_pos.ne', hℓ.ne]
    -- Step 3: Conclude via the polar-coordinate `λ–ω` ODE equivalence.
    rw [hopfNormalFormVectorField_eq_lambdaOmegaField]
    exact (hasDerivAt_polarCoord_lambdaOmegaField_iff hr_pos hr_deriv hth_deriv).mpr ⟨rfl, rfl⟩

/-- **Existence and uniqueness of the normal-form limit cycle:** for `ω > 0`, `ℓ₁ < 0`, `μ > 0`,
and `ω - β * (μ / ℓ₁) ≠ 0`, the circle of radius `rStar = √(-μ / ℓ₁)` traversed at angular speed
`ωStar = ω + β * rStar²` is a nonconstant `TStar`-periodic orbit of
`hopfNormalFormVectorField μ ω ℓ₁ β`, and every nonconstant periodic orbit `γ` in `ℝ × ℝ` has
`Set.range γ = Set.range γStar`. -/
theorem hopfNormalFormVectorField_limitCycle_of_pos
    {ω ℓ₁ μ β : ℝ} (_hω : 0 < ω) (hℓ : ℓ₁ < 0) (hμ : 0 < μ)
    (hωs : ω - β * (μ / ℓ₁) ≠ 0) :
    let rStar := Real.sqrt (-μ / ℓ₁)
    let ωStar := ω + β * rStar ^ 2
    let TStar := 2 * Real.pi / |ωStar|
    let γStar : ℝ → ℝ × ℝ := fun t ↦ (rStar * Real.cos (ωStar * t), rStar * Real.sin (ωStar * t))
    0 < TStar ∧ Function.Periodic γStar TStar ∧ (¬ ∃ c, ∀ t, γStar t = c) ∧
      (∀ t, HasDerivAt γStar (hopfNormalFormVectorField μ ω ℓ₁ β (γStar t)) t) ∧
      (∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → Function.Periodic γ T →
        (¬ ∃ c, ∀ t, γ t = c) →
        (∀ t, HasDerivAt γ (hopfNormalFormVectorField μ ω ℓ₁ β (γ t)) t) →
        Set.range γ = Set.range γStar) := by
  intro rStar ωStar TStar γStar
  -- Step 1: Verify periodicity, non-constancy, and ODE satisfaction for the circular orbit `γStar`.
  have hr2_pos : 0 < -μ / ℓ₁ := div_pos_of_neg_of_neg (neg_neg_of_pos hμ) hℓ
  have hr_pos : 0 < rStar := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : rStar ^ 2 = -μ / ℓ₁ := Real.sq_sqrt hr2_pos.le
  have hωs_eq : ωStar = ω - β * (μ / ℓ₁) := by dsimp [ωStar]; rw [hr_sq]; ring
  have hωs_ne : ωStar ≠ 0 := hωs_eq ▸ hωs
  have hT_pos : 0 < TStar := div_pos (by positivity) (abs_pos.mpr hωs_ne)
  have hγ_polar : γStar = fun t ↦ polarCoord rStar (ωStar * t + 0) := by
    ext t <;> simp only [γStar, polarCoord_fst, polarCoord_snd, add_zero]
  have hper : Function.Periodic γStar TStar := by
    rw [hγ_polar]
    exact periodic_polarCoord_mul_add rStar hωs_ne 0
  have hnc : ¬ ∃ c, ∀ t, γStar t = c := by
    rintro ⟨c, hc⟩
    have hfun : (fun t ↦ polarCoord rStar (ωStar * t + 0)) = Function.const ℝ c :=
      funext fun t ↦ (congrFun hγ_polar t).symm.trans (hc t)
    exact polarCoord_mul_add_ne_const hr_pos.ne' hωs_ne 0 c hfun
  have hsol : ∀ t, HasDerivAt γStar (hopfNormalFormVectorField μ ω ℓ₁ β (γStar t)) t := by
    have hlam : (fun r ↦ μ + ℓ₁ * r ^ 2) rStar = 0 := by
      dsimp only; rw [hr_sq, mul_div_cancel₀ (-μ) hℓ.ne]; ring
    have hic := isIntegralCurve_polarCoord_lambdaOmegaField
      (lam := fun r ↦ μ + ℓ₁ * r ^ 2) (omg := fun r ↦ ω + β * r ^ 2) hr_pos.le hlam 0
    intro t
    rw [hopfNormalFormVectorField_eq_lambdaOmegaField, hγ_polar]
    simpa [ωStar] using hic t
  refine ⟨hT_pos, hper, hnc, hsol, fun γ T hT hperγ hncγ hγ ↦ ?_⟩
  -- Step 2: Show any nonconstant periodic orbit `γ` has constant squared radius `rStar ^ 2`.
  have hV_cd : ContDiffOn ℝ 1 (hopfNormalFormVectorField μ ω ℓ₁ β) Set.univ :=
    (contDiff_hopfNormalFormVectorField μ ω ℓ₁ β).contDiffOn
  have hV_ne : ∀ t : ℝ, hopfNormalFormVectorField μ ω ℓ₁ β (γ t) ≠ 0 :=
    PlanarODE.vecField_ne_zero_of_nonconstant_solution
      isOpen_univ hV_cd (fun _ ↦ mem_univ _) hγ hncγ
  let u : ℝ → ℝ := fun t ↦ (γ t).1 ^ 2 + (γ t).2 ^ 2
  have hu_pos (t : ℝ) : 0 < u t :=
    fst_sq_add_snd_sq_pos fun h0 ↦ hV_ne t (by rw [h0, hopfNormalFormVectorField_zero]; rfl)
  have hu_deriv (t : ℝ) : HasDerivAt u (2 * (μ + ℓ₁ * u t) * u t) t :=
    hasDerivAt_sq_radius_hopfNormalForm (hγ t)
  have hu_cont : Continuous u :=
    continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
  have hu_per : Function.Periodic u T := fun t ↦ by simp [u, hperγ t]
  have hIcc_ne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT.le⟩
  obtain ⟨tmax, _, htmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hu_cont.continuousOn
  obtain ⟨tmin, _, htmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hu_cont.continuousOn
  have hper_mem (s : ℝ) : ∃ s₀ ∈ Icc 0 T, u s = u s₀ := by
    obtain ⟨s₀, hs₀, heq⟩ := hu_per.exists_mem_Ico₀ hT s
    exact ⟨s₀, Ico_subset_Icc_self hs₀, heq⟩
  have hmax_univ : IsMaxOn u Set.univ tmax := fun s _ ↦ by
    obtain ⟨s₀, hs₀, heq⟩ := hper_mem s; change u s ≤ u tmax; rw [heq]; exact htmax hs₀
  have hmin_univ : IsMinOn u Set.univ tmin := fun s _ ↦ by
    obtain ⟨s₀, hs₀, heq⟩ := hper_mem s; change u tmin ≤ u s; rw [heq]; exact htmin hs₀
  have hu_eq_of_d0 {s : ℝ} (h0 : 2 * (μ + ℓ₁ * u s) * u s = 0) : u s = -μ / ℓ₁ := by
    rcases mul_eq_zero.mp h0 with h2 | hu0
    · rcases mul_eq_zero.mp h2 with htwo | _hrad
      · norm_num at htwo
      · rw [eq_div_iff hℓ.ne]; linarith
    · exact absurd hu0 (hu_pos s).ne'
  have hu_max_eq : u tmax = -μ / ℓ₁ :=
    hu_eq_of_d0 ((hmax_univ.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero (hu_deriv tmax))
  have hu_min_eq : u tmin = -μ / ℓ₁ :=
    hu_eq_of_d0 ((hmin_univ.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hu_deriv tmin))
  have hu_const (t : ℝ) : u t = rStar ^ 2 :=
    le_antisymm (hr_sq ▸ hu_max_eq ▸ hmax_univ (mem_univ t))
      (hr_sq ▸ hu_min_eq ▸ hmin_univ (mem_univ t))
  -- Step 3: Match `γ 0` to `γStar (θ₀ / ωStar)` and apply autonomous time-shift uniqueness.
  obtain ⟨θ₀, hθ₀⟩ := exists_polarCoord_eq_of_sq_add_sq hr_pos (hu_const 0)
  have hmatch : γ 0 = γStar (θ₀ / ωStar) := by
    rw [hγ_polar]
    dsimp only
    rw [mul_div_cancel₀ _ hωs_ne, add_zero, hθ₀]
  have hshift := PlanarODE.eq_shift_of_hasDerivAt_eq
    isOpen_univ hV_cd (fun _ ↦ mem_univ _) hγ hsol hmatch
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    have h := hshift t
    simp only [add_zero] at h
    exact ⟨t + θ₀ / ωStar, h.symm⟩
  · rintro ⟨t, rfl⟩
    have h := hshift (t - θ₀ / ωStar)
    simp only [add_zero, sub_add_cancel] at h
    exact ⟨t - θ₀ / ωStar, h⟩

private lemma infDist_circle_le_abs_sqrt_sub {rStar ωStar : ℝ} (hr_pos : 0 < rStar)
    (hωs_ne : ωStar ≠ 0) (x : ℝ × ℝ) :
    Metric.infDist x
        (Set.range fun t ↦ (rStar * Real.cos (ωStar * t), rStar * Real.sin (ωStar * t))) ≤
      |Real.sqrt (x.1 ^ 2 + x.2 ^ 2) - rStar| := by
  let γStar : ℝ → ℝ × ℝ := fun t ↦ (rStar * Real.cos (ωStar * t), rStar * Real.sin (ωStar * t))
  by_cases hx0 : x = (0, 0)
  · subst hx0
    have hle := Metric.infDist_le_dist_of_mem (x := ((0 : ℝ), (0 : ℝ))) (s := Set.range γStar)
      ⟨0, rfl⟩
    have hd : dist ((0 : ℝ), (0 : ℝ)) (γStar 0) = rStar := by
      simp [γStar, Prod.dist_eq, abs_of_pos hr_pos, hr_pos.le]
    simpa [hd, abs_of_pos hr_pos] using hle
  · set r := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
    have hsq_pos : 0 < x.1 ^ 2 + x.2 ^ 2 := fst_sq_add_snd_sq_pos hx0
    have hrx_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
    have hr_sqx : r ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt hsq_pos.le
    let y : ℝ × ℝ := ((rStar / r) * x.1, (rStar / r) * x.2)
    have hy_sq : y.1 ^ 2 + y.2 ^ 2 = rStar ^ 2 := by
      have h1 : y.1 ^ 2 + y.2 ^ 2 = (rStar / r) ^ 2 * (x.1 ^ 2 + x.2 ^ 2) := by simp [y]; ring
      rw [h1, ← hr_sqx]; field_simp [hrx_pos.ne']
    obtain ⟨θ, hθ⟩ := exists_polarCoord_eq_of_sq_add_sq hr_pos hy_sq
    have hy_mem : y ∈ Set.range γStar := by
      refine ⟨θ / ωStar, ?_⟩
      dsimp only [γStar]
      rw [mul_div_cancel₀ _ hωs_ne, ← hθ]
      ext <;> simp [polarCoord_fst, polarCoord_snd]
    have hcomp_le (a : ℝ) (ha : |a| ≤ r) : |a - (rStar / r) * a| ≤ |r - rStar| := by
      have heq : a - (rStar / r) * a = ((r - rStar) / r) * a := by field_simp [hrx_pos.ne']
      rw [heq, abs_mul, abs_div, abs_of_pos hrx_pos]
      calc |r - rStar| / r * |a| ≤ |r - rStar| / r * r :=
            mul_le_mul_of_nonneg_left ha (div_nonneg (abs_nonneg _) hrx_pos.le)
        _ = |r - rStar| := div_mul_cancel₀ _ hrx_pos.ne'
    have hx1 : |x.1| ≤ r := by
      rw [← Real.sqrt_sq (abs_nonneg x.1), sq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x.2])
    have hx2 : |x.2| ≤ r := by
      rw [← Real.sqrt_sq (abs_nonneg x.2), sq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x.1])
    have hdist_le : dist x y ≤ |r - rStar| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (hcomp_le x.1 hx1) (hcomp_le x.2 hx2)
    exact (Metric.infDist_le_dist_of_mem hy_mem).trans hdist_le

/-- **Global orbital convergence to the limit cycle:** for `ω > 0`, `ℓ₁ < 0`, `μ > 0`, and
`ω - β * (μ / ℓ₁) ≠ 0`, every forward-time trajectory `γ` starting at `γ 0 ≠ (0, 0)` converges
radially to `rStar = √(-μ / ℓ₁)` and orbitally to `Set.range γStar` as `t → +∞`. -/
theorem hopfNormalFormVectorField_orbitalConvergence_of_pos
    {ω ℓ₁ μ β : ℝ} (_hω : 0 < ω) (hℓ : ℓ₁ < 0) (hμ : 0 < μ)
    (hωs : ω - β * (μ / ℓ₁) ≠ 0) :
    let rStar := Real.sqrt (-μ / ℓ₁)
    let ωStar := ω + β * rStar ^ 2
    let γStar : ℝ → ℝ × ℝ := fun t ↦ (rStar * Real.cos (ωStar * t), rStar * Real.sin (ωStar * t))
    ∀ (γ : ℝ → ℝ × ℝ), γ 0 ≠ (0, 0) →
      (∀ t ≥ 0, HasDerivAt γ (hopfNormalFormVectorField μ ω ℓ₁ β (γ t)) t) →
      Tendsto (fun t ↦ Real.sqrt ((γ t).1 ^ 2 + (γ t).2 ^ 2)) atTop (𝓝 rStar) ∧
        Tendsto (fun t ↦ (γ t).1 ^ 2 + (γ t).2 ^ 2) atTop (𝓝 (rStar ^ 2)) ∧
        Tendsto (fun t ↦ Metric.infDist (γ t) (Set.range γStar)) atTop (𝓝 0) := by
  intro rStar ωStar γStar γ hγ0 hγ
  have hr2_pos : 0 < -μ / ℓ₁ := div_pos_of_neg_of_neg (neg_neg_of_pos hμ) hℓ
  have hr_pos : 0 < rStar := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : rStar ^ 2 = -μ / ℓ₁ := Real.sq_sqrt hr2_pos.le
  have hωs_eq : ωStar = ω - β * (μ / ℓ₁) := by dsimp [ωStar]; rw [hr_sq]; ring
  have hωs_ne : ωStar ≠ 0 := hωs_eq ▸ hωs
  let u : ℝ → ℝ := fun t ↦ (γ t).1 ^ 2 + (γ t).2 ^ 2
  have hu₀ : 0 < u 0 := fst_sq_add_snd_sq_pos hγ0
  have hu_deriv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt u (2 * (μ + ℓ₁ * u t) * u t) t :=
    hasDerivAt_sq_radius_hopfNormalForm (hγ t ht)
  have hu_eq : ∀ t ≥ 0, u t = hopfBernoulliSqRadius μ ℓ₁ (u 0) t :=
    radial_eq_hopfBernoulliSqRadius hμ hℓ (fun t _ ↦ by positivity) hu₀ hu_deriv
  have hlim_u : Tendsto u atTop (𝓝 (rStar ^ 2)) := by
    rw [hr_sq]
    refine (tendsto_hopfBernoulliSqRadius_atTop (u₀ := u 0) hμ hℓ).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hu_eq t ht).symm
  have hlim_r : Tendsto (fun t ↦ Real.sqrt (u t)) atTop (𝓝 rStar) := by
    have hsqrt_sq : Real.sqrt (rStar ^ 2) = rStar := Real.sqrt_sq hr_pos.le
    have hc : Tendsto (fun t ↦ Real.sqrt (u t)) atTop (𝓝 (Real.sqrt (rStar ^ 2))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim_u
    rwa [hsqrt_sq] at hc
  have hlim_abs : Tendsto (fun t ↦ |Real.sqrt (u t) - rStar|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hlim_r.sub_const rStar).abs
  have hlim_inf : Tendsto (fun t ↦ Metric.infDist (γ t) (Set.range γStar)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_abs
      (fun _ ↦ Metric.infDist_nonneg)
      (fun t ↦ infDist_circle_le_abs_sqrt_sub hr_pos hωs_ne (γ t))
  exact ⟨hlim_r, hlim_u, hlim_inf⟩

/-- **Supercritical Hopf normal-form dichotomy and limit-cycle stability:** for `ω > 0` and
`ℓ₁ < 0`:
(a) `firstLyapunovCoefficient (hopfNormalFormVectorField 0 ω ℓ₁ β) (0, 0) = ℓ₁ < 0` and
`IsSupercriticalHopfPoint (fun μ ↦ hopfNormalFormVectorField μ ω ℓ₁ β) 0 (0, 0)`;
(b) for `μ ≤ 0`, no nonconstant periodic orbit exists in `ℝ × ℝ`;
(c) for `μ > 0` with `ω - β * (μ / ℓ₁) ≠ 0`, the circle of radius `rStar = √(-μ / ℓ₁)` is the
unique nonconstant periodic orbit in `ℝ × ℝ`, and every forward trajectory starting away from
`(0, 0)` converges orbitally to it. -/
theorem firstLyapunovCoefficient_supercriticalHopf
    {ω ℓ₁ : ℝ} (hω : 0 < ω) (hℓ : ℓ₁ < 0) (β : ℝ) :
    (firstLyapunovCoefficient (hopfNormalFormVectorField 0 ω ℓ₁ β) (0, 0) = ℓ₁ ∧
      firstLyapunovCoefficient (hopfNormalFormVectorField 0 ω ℓ₁ β) (0, 0) < 0 ∧
      PlanarODE.IsSupercriticalHopfPoint
        (fun μ ↦ hopfNormalFormVectorField μ ω ℓ₁ β) 0 (0, 0)) ∧
    (∀ μ ≤ 0, ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, HasDerivAt γ (hopfNormalFormVectorField μ ω ℓ₁ β (γ t)) t)) ∧
    (∀ μ > 0, ω - β * (μ / ℓ₁) ≠ 0 →
      let rStar := Real.sqrt (-μ / ℓ₁)
      let ωStar := ω + β * rStar ^ 2
      let TStar := 2 * Real.pi / |ωStar|
      let γStar : ℝ → ℝ × ℝ := fun t ↦ (rStar * Real.cos (ωStar * t), rStar * Real.sin (ωStar * t))
      0 < TStar ∧ Function.Periodic γStar TStar ∧ (¬ ∃ c, ∀ t, γStar t = c) ∧
        (∀ t, HasDerivAt γStar (hopfNormalFormVectorField μ ω ℓ₁ β (γStar t)) t) ∧
        (∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → Function.Periodic γ T →
          (¬ ∃ c, ∀ t, γ t = c) →
          (∀ t, HasDerivAt γ (hopfNormalFormVectorField μ ω ℓ₁ β (γ t)) t) →
          Set.range γ = Set.range γStar) ∧
        (∀ (γ : ℝ → ℝ × ℝ), γ 0 ≠ (0, 0) →
          (∀ t ≥ 0, HasDerivAt γ (hopfNormalFormVectorField μ ω ℓ₁ β (γ t)) t) →
          Tendsto (fun t ↦ Real.sqrt ((γ t).1 ^ 2 + (γ t).2 ^ 2)) atTop (𝓝 rStar) ∧
            Tendsto (fun t ↦ (γ t).1 ^ 2 + (γ t).2 ^ 2) atTop (𝓝 (rStar ^ 2)) ∧
            Tendsto (fun t ↦ Metric.infDist (γ t) (Set.range γStar)) atTop (𝓝 0))) := by
  have h1 : firstLyapunovCoefficient (hopfNormalFormVectorField 0 ω ℓ₁ β) (0, 0) = ℓ₁ :=
    firstLyapunovCoefficient_hopfNormalFormVectorField hω ℓ₁ β
  refine ⟨⟨h1, by rw [h1]; exact hℓ, isSupercriticalHopfPoint_hopfNormalFormVectorField hω hℓ β⟩,
    fun μ hμ ↦ hopfNormalFormVectorField_noPeriodicOrbit_of_nonpos hω hℓ hμ β,
    fun μ hμ hωs ↦ ?_⟩
  obtain ⟨hT, hper, hnc, hsol, huniq⟩ :=
    hopfNormalFormVectorField_limitCycle_of_pos hω hℓ hμ hωs (β := β)
  exact ⟨hT, hper, hnc, hsol, huniq,
    hopfNormalFormVectorField_orbitalConvergence_of_pos hω hℓ hμ hωs (β := β)⟩

end SupercriticalHopf

/-! ### 4. Implicit-transversality bridge, linear center, and concrete examples -/

section TransversalityAndExamples

/-- **Implicit-function supercritical Hopf criterion:** combines
`PaperLib.Dynamics.PlanarODE.isHopfPoint_of_implicit_transversality` with strict negativity of
`firstLyapunovCoefficient (V μ₀) x₀` to establish
`PaperLib.Dynamics.PlanarODE.IsSupercriticalHopfPoint`. -/
theorem isSupercriticalHopfPoint_of_implicit_transversality
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} {μ₀ : ℝ} {x₀ : ℝ × ℝ} {S : Set (ℝ × (ℝ × ℝ))}
    (hS : IsOpen S) (hmem : (μ₀, x₀) ∈ S) (hV : ContDiffOn ℝ 3 (Function.uncurry V) S)
    (hzero : V μ₀ x₀ = 0)
    (htr : (fderiv ℝ (V μ₀) x₀ (1, 0)).1 + (fderiv ℝ (V μ₀) x₀ (0, 1)).2 = 0)
    (hdet : 0 < (fderiv ℝ (V μ₀) x₀ (1, 0)).1 * (fderiv ℝ (V μ₀) x₀ (0, 1)).2 -
      (fderiv ℝ (V μ₀) x₀ (0, 1)).1 * (fderiv ℝ (V μ₀) x₀ (1, 0)).2)
    (htrans :
      let J := fderiv ℝ (V μ₀) x₀
      let fx := (J (1, 0)).1; let fy := (J (0, 1)).1
      let gx := (J (1, 0)).2; let gy := (J (0, 1)).2
      let Δ := fx * gy - fy * gx
      let vμ := deriv (fun μ ↦ V μ x₀) μ₀
      let Jinv_vμ : ℝ × ℝ := ((gy * vμ.1 - fy * vμ.2) / Δ, (-gx * vμ.1 + fx * vμ.2) / Δ)
      deriv (fun μ ↦ (fderiv ℝ (V μ) x₀ (1, 0)).1 + (fderiv ℝ (V μ) x₀ (0, 1)).2) μ₀ -
        fderiv ℝ (fun x ↦ (fderiv ℝ (V μ₀) x (1, 0)).1 + (fderiv ℝ (V μ₀) x (0, 1)).2) x₀
          Jinv_vμ ≠ 0)
    (hlyap : firstLyapunovCoefficient (V μ₀) x₀ < 0) :
    PlanarODE.IsSupercriticalHopfPoint V μ₀ x₀ := by
  rw [PlanarODE.isSupercriticalHopfPoint_iff]
  rw [firstLyapunovCoefficient_apply] at hlyap
  exact ⟨PlanarODE.isHopfPoint_of_implicit_transversality
    hS hmem hV hzero htr hdet htrans, hlyap⟩

/-- **Linear center first Lyapunov coefficient:** for any `ω > 0`, the linear harmonic oscillator
`V (x, y) = (-ω * y, ω * x)` has vanishing first Lyapunov coefficient at `(0, 0)`. -/
theorem linearCenter_firstLyapunovCoefficient_zero {ω : ℝ} (hω : 0 < ω) :
    firstLyapunovCoefficient (fun p : ℝ × ℝ ↦ (-ω * p.2, ω * p.1)) (0, 0) = 0 := by
  have hGH := firstLyapunovCoefficient_eq_guckenheimerHolmes hω
    (V := fun p : ℝ × ℝ ↦ (-ω * p.2, ω * p.1)) (P := fun _ ↦ 0) (Q := fun _ ↦ 0)
    (fun p ↦ by simp) contDiffAt_const contDiffAt_const rfl rfl (by simp) (by simp)
  dsimp only at hGH
  rw [hGH]
  simp

private lemma iteratedFDeriv_clm_eq_zero (L : (ℝ × ℝ) →L[ℝ] ℝ) {n : ℕ} (hn : 2 ≤ n) :
    iteratedFDeriv ℝ n (L : ℝ × ℝ → ℝ) (0, 0) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  ext k
  rw [iteratedFDeriv_succ_apply_right]
  have hfd_s : fderiv ℝ (L : ℝ × ℝ → ℝ) = fun _ ↦ L :=
    funext fun _ ↦ L.hasFDerivAt.fderiv
  rw [hfd_s, iteratedFDeriv_const_of_ne (by omega)]
  simp

-- Van der Pol oscillator `V (x, y) = (y - x³ / 3, -x)` has `ℓ₁ = -1/8 < 0` and supercritical Hopf
-- bifurcation at `(0, (0, 0))` for `F_μ (x, y) = (μ x + y - x³ / 3, -x)`.
example :
    let V : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2 - p.1 ^ 3 / 3, -p.1)
    let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun μ p ↦ (μ * p.1 + p.2 - p.1 ^ 3 / 3, -p.1)
    firstLyapunovCoefficient V (0, 0) = -(1 / 8 : ℝ) ∧
      firstLyapunovCoefficient V (0, 0) < 0 ∧
      PlanarODE.IsSupercriticalHopfPoint F 0 (0, 0) := by
  intro V F
  -- Step 1: Compute the Jacobian and `2`nd/`3`rd iterated Fréchet derivatives at `(0, 0)`.
  let P : ℝ × ℝ → ℝ := fun p ↦ -(1 / 3 : ℝ) * p.1 ^ 3 + 0 * p.1 ^ 2 * p.2 +
    0 * p.1 * p.2 ^ 2 + 0 * p.2 ^ 3
  have hP := cubic_derivs_at_zero (-(1 / 3 : ℝ)) 0 0 0
  have hV_eq : V = fun p : ℝ × ℝ ↦ (p.2 + P p, -p.1) := by
    ext p
    · simp only [V, P]; ring
    · simp only [V]
  have hV_cd : ContDiff ℝ 3 V := by
    rw [hV_eq]
    exact (contDiff_snd.add (hP.1 3)).prodMk contDiff_fst.neg
  have hF0 : F 0 = V := by ext p <;> simp [F, V]
  have hF_fd (μ : ℝ) : HasFDerivAt (F μ)
      ((μ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (-ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) := by
    have hf1' : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have hf2' : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    have h1 := ((hf1'.const_mul μ).add hf2').sub ((hf1'.pow 3).const_mul (1 / 3 : ℝ))
    refine ((h1.prodMk hf1'.neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by ext <;> simp [F]; ring)).congr_fderiv ?_
    ext <;> simp
  have hJ10 : fderiv ℝ V (0, 0) (1, 0) = (0, -1) := by
    rw [← hF0, (hF_fd 0).fderiv]; simp
  have hJ01 : fderiv ℝ V (0, 0) (0, 1) = (1, 0) := by
    rw [← hF0, (hF_fd 0).fderiv]; simp
  have hf1 : (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ V) =
      (ContinuousLinearMap.snd ℝ ℝ ℝ : ℝ × ℝ → ℝ) + P := by
    ext p; simp [V, P]; ring
  have hf2 : (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ V) =
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ) : ℝ × ℝ → ℝ) :=
    funext fun p ↦ by simp [V]
  have hD2_0 : iteratedFDeriv ℝ 2 V (0, 0) = 0 := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left
      (hV_cd.contDiffAt (x := (0, 0))) (i := 2) (by norm_num)
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left
      (hV_cd.contDiffAt (x := (0, 0))) (i := 2) (by norm_num)
    refine ContinuousMultilinearMap.ext fun m ↦ ?_
    have hfst2 : (iteratedFDeriv ℝ 2 V (0, 0) m).1 = 0 := by
      have hc := DFunLike.congr_fun h1 m
      change iteratedFDeriv ℝ 2 (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ V) (0, 0) m =
        (iteratedFDeriv ℝ 2 V (0, 0) m).1 at hc
      rw [← hc, hf1, iteratedFDeriv_add_apply
        (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt ((hP.1 2).contDiffAt),
        add_apply, iteratedFDeriv_clm_eq_zero _ le_rfl, hP.2.2.2.1]
      simp
    have hsnd2 : (iteratedFDeriv ℝ 2 V (0, 0) m).2 = 0 := by
      have hc := DFunLike.congr_fun h2 m
      change iteratedFDeriv ℝ 2 (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ V) (0, 0) m =
        (iteratedFDeriv ℝ 2 V (0, 0) m).2 at hc
      rw [← hc, hf2, iteratedFDeriv_clm_eq_zero (-ContinuousLinearMap.fst ℝ ℝ ℝ) le_rfl]
      rfl
    exact Prod.ext hfst2 hsnd2
  have hD3_eval (v₁ v₂ v₃ : ℝ × ℝ) :
      iteratedFDeriv ℝ 3 V (0, 0) ![v₁, v₂, v₃] = (-2 * v₁.1 * v₂.1 * v₃.1, 0) := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left
      (hV_cd.contDiffAt (x := (0, 0))) (i := 3) (by norm_num)
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left
      (hV_cd.contDiffAt (x := (0, 0))) (i := 3) (by norm_num)
    have hfst_val : (iteratedFDeriv ℝ 3 V (0, 0) ![v₁, v₂, v₃]).1 = -2 * v₁.1 * v₂.1 * v₃.1 := by
      have hc := DFunLike.congr_fun h1 ![v₁, v₂, v₃]
      change iteratedFDeriv ℝ 3 (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ V) (0, 0) ![v₁, v₂, v₃] =
        (iteratedFDeriv ℝ 3 V (0, 0) ![v₁, v₂, v₃]).1 at hc
      rw [← hc, hf1, iteratedFDeriv_add_apply
        (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt ((hP.1 3).contDiffAt),
        add_apply, iteratedFDeriv_clm_eq_zero _ (by norm_num), zero_apply, zero_add, hP.2.2.2.2]
      ring
    have hsnd_val : (iteratedFDeriv ℝ 3 V (0, 0) ![v₁, v₂, v₃]).2 = 0 := by
      have hc := DFunLike.congr_fun h2 ![v₁, v₂, v₃]
      change iteratedFDeriv ℝ 3 (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ V) (0, 0) ![v₁, v₂, v₃] =
        (iteratedFDeriv ℝ 3 V (0, 0) ![v₁, v₂, v₃]).2 at hc
      rw [← hc, hf2, iteratedFDeriv_clm_eq_zero (-ContinuousLinearMap.fst ℝ ℝ ℝ) (by norm_num)]
      rfl
    exact Prod.ext hfst_val hsnd_val
  -- Step 2: Evaluate `firstLyapunovCoefficient V (0, 0) = -1/8` and verify Hopf transversality.
  have hlyap : firstLyapunovCoefficient V (0, 0) = -(1 / 8 : ℝ) := by
    rw [firstLyapunovCoefficient_apply, PlanarODE.firstFocalValue_def]
    dsimp only
    rw [hJ10, hJ01]
    simp only [mul_zero, neg_mul, one_mul, sub_neg_eq_add, zero_add, Real.sqrt_one,
      div_one, hD2_0, zero_apply, Prod.fst_zero, Prod.snd_zero, sub_zero, add_zero, hD3_eval]
    norm_num
  have hF_cd : ContDiffOn ℝ 3 (Function.uncurry F) Set.univ := by
    have hx : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) := contDiff_fst.comp contDiff_snd
    have hcd : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦
        (q.1 * q.2.1 + q.2.2 - (1 / 3 : ℝ) • q.2.1 ^ 3, -q.2.1)) :=
      (((contDiff_fst.mul hx).add (contDiff_snd.comp contDiff_snd)).sub
        ((hx.pow 3).const_smul (1 / 3 : ℝ))).prodMk hx.neg
    have heq : Function.uncurry F = fun q : ℝ × (ℝ × ℝ) ↦
        (q.1 * q.2.1 + q.2.2 - (1 / 3 : ℝ) • q.2.1 ^ 3, -q.2.1) := by
      ext q
      · simp only [Function.uncurry, F, smul_eq_mul]; ring
      · simp only [Function.uncurry, F]
    exact heq ▸ hcd.contDiffOn
  have hF0_tr : (fderiv ℝ (F 0) (0, 0) (1, 0)).1 + (fderiv ℝ (F 0) (0, 0) (0, 1)).2 = 0 := by
    rw [(hF_fd 0).fderiv]; norm_num
  have hF0_det : 0 < (fderiv ℝ (F 0) (0, 0) (1, 0)).1 * (fderiv ℝ (F 0) (0, 0) (0, 1)).2 -
      (fderiv ℝ (F 0) (0, 0) (0, 1)).1 * (fderiv ℝ (F 0) (0, 0) (1, 0)).2 := by
    rw [(hF_fd 0).fderiv]; norm_num
  have hF_trans :
      let J := fderiv ℝ (F 0) (0, 0)
      let fx := (J (1, 0)).1; let fy := (J (0, 1)).1
      let gx := (J (1, 0)).2; let gy := (J (0, 1)).2
      let Δ := fx * gy - fy * gx
      let vμ := deriv (fun μ ↦ F μ (0, 0)) 0
      let Jinv_vμ : ℝ × ℝ := ((gy * vμ.1 - fy * vμ.2) / Δ, (-gx * vμ.1 + fx * vμ.2) / Δ)
      deriv (fun μ ↦ (fderiv ℝ (F μ) (0, 0) (1, 0)).1 +
        (fderiv ℝ (F μ) (0, 0) (0, 1)).2) 0 -
        fderiv ℝ (fun x ↦ (fderiv ℝ (F 0) x (1, 0)).1 +
          (fderiv ℝ (F 0) x (0, 1)).2) (0, 0) Jinv_vμ ≠ 0 := by
    dsimp only
    have hvμ : deriv (fun μ ↦ F μ (0, 0)) 0 = (0, 0) := by
      have h0 : (fun μ ↦ F μ (0, 0)) = fun _ ↦ (0, 0) := funext fun μ ↦ by simp [F]
      rw [h0, deriv_const]; rfl
    have htr_eq : (fun μ ↦ (fderiv ℝ (F μ) (0, 0) (1, 0)).1 +
        (fderiv ℝ (F μ) (0, 0) (0, 1)).2) = fun μ ↦ μ := by
      ext μ; rw [(hF_fd μ).fderiv]; simp
    have hJinv0 : ∀ a b c d Δ : ℝ,
        ((d * (0 : ℝ) - b * 0) / Δ, (-c * 0 + a * 0) / Δ) = (0 : ℝ × ℝ) := by
      intros; ext <;> simp
    rw [hvμ, htr_eq, deriv_id'', hJinv0, map_zero, sub_zero]
    dsimp only; norm_num
  have hsuper : PlanarODE.IsSupercriticalHopfPoint F 0 (0, 0) :=
    isSupercriticalHopfPoint_of_implicit_transversality
      isOpen_univ (mem_univ _) hF_cd (by simp [F]) hF0_tr hF0_det hF_trans
      (by rw [hF0, hlyap]; norm_num)
  exact ⟨hlyap, by rw [hlyap]; norm_num, hsuper⟩

-- Normal-form supercritical benchmark at `ω = 1`, `ℓ₁ = -1`, `β = 0` for `μ = 0` and `μ = 1`.
example :
    (firstLyapunovCoefficient (hopfNormalFormVectorField 0 1 (-1) 0) (0, 0) = -1 ∧
      PlanarODE.IsSupercriticalHopfPoint
        (fun μ ↦ hopfNormalFormVectorField μ 1 (-1) 0) 0 (0, 0)) ∧
    (¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, HasDerivAt γ (hopfNormalFormVectorField 0 1 (-1) 0 (γ t)) t)) ∧
    (let γStar : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t);
      0 < 2 * Real.pi ∧ Function.Periodic γStar (2 * Real.pi) ∧ (¬ ∃ c, ∀ t, γStar t = c) ∧
        (∀ t, HasDerivAt γStar (hopfNormalFormVectorField 1 1 (-1) 0 (γStar t)) t) ∧
        (∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T → Function.Periodic γ T →
          (¬ ∃ c, ∀ t, γ t = c) →
          (∀ t, HasDerivAt γ (hopfNormalFormVectorField 1 1 (-1) 0 (γ t)) t) →
          Set.range γ = Set.range γStar) ∧
        (∀ (γ : ℝ → ℝ × ℝ), γ 0 ≠ (0, 0) →
          (∀ t ≥ 0, HasDerivAt γ (hopfNormalFormVectorField 1 1 (-1) 0 (γ t)) t) →
          Tendsto (fun t ↦ Real.sqrt ((γ t).1 ^ 2 + (γ t).2 ^ 2)) atTop (𝓝 1) ∧
            Tendsto (fun t ↦ (γ t).1 ^ 2 + (γ t).2 ^ 2) atTop (𝓝 1) ∧
            Tendsto (fun t ↦ Metric.infDist (γ t) (Set.range γStar)) atTop (𝓝 0))) := by
  obtain ⟨⟨h1, -, hsup⟩, hno, hpos⟩ :=
    firstLyapunovCoefficient_supercriticalHopf (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 0) 0
  have h1_res := hpos 1 (by norm_num) (by norm_num)
  simp only [neg_div_neg_eq, div_one, Real.sqrt_one, one_pow, zero_mul, add_zero, one_mul,
    abs_one] at h1_res
  exact ⟨⟨h1, hsup⟩, hno 0 (le_refl 0), h1_res⟩

end TransversalityAndExamples

end PaperLib.Dynamics.Bifurcation
