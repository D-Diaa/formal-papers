module

public import PaperLib.Optimization.Control.SecondOrderLinearization
public import PaperLib.Optimization.Control.DdpConvergence

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Smoothness and Second-Order Linearization Calculus for DDP Derivatives

Regularity ($C^1$/$C^2$), mixed-partial symmetry, and exact first-order Fréchet derivative /
`HasSecondOrderLinearization` formulas for Euclidean gradients, Jacobians, Hessians, and adjoint
pullbacks on $C^3$ discrete-time state-control maps.

## Main declarations

- **Regularity of Euclidean gradients, Jacobians, and Hessians**:
  `Optimization.contDiff_euc_coord`, `Optimization.eucGrad_eq_clm_fderiv`,
  `Optimization.contDiff_eucGrad`, `Optimization.contDiff_eucHess`, `Optimization.contDiff_jacX`,
  `Optimization.contDiff_jacU`, `Optimization.contDiff_hessXX`, `Optimization.contDiff_hessXU`,
  `Optimization.contDiff_hessUU`, `Optimization.contDiff_hessXXCoord`,
  `Optimization.contDiff_hessXUCoord`, `Optimization.contDiff_hessUUCoord`.
- **Mixed-partial symmetry**: `Optimization.transpose_hessXU_eq_hessUX`.
- **Second-order linearization of gradients, adjoint pullbacks, and dynamics**:
  `Optimization.hasSecondOrderLinearization_gradX`,
  `Optimization.hasSecondOrderLinearization_gradU`,
  `Optimization.hasSecondOrderLinearization_jacX_transpose_mulVec`,
  `Optimization.hasSecondOrderLinearization_jacU_transpose_mulVec`,
  `Optimization.hasSecondOrderLinearization_f_apply`.
-/

public section

namespace Optimization

open Filter Asymptotics
open scoped Topology Matrix

attribute [scoped instance]
  Matrix.seminormedAddCommGroup Matrix.normedAddCommGroup
  Matrix.normedSpace Matrix.isBoundedSMul Matrix.normSMulClass

/-! ### $C^1$/$C^2$ regularity and mixed-partial identities for DDP derivatives -/

section Smoothness

/-- Each coordinate `(y, v) ↦ (F y v).ofLp r` of a $C^3$ map `F` into `EuclideanSpace ℝ (Fin m)`
is $C^3$ in uncurried form. -/
theorem contDiff_euc_coord {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) (r : Fin m) :
    ContDiff ℝ 3 (Function.uncurry fun y v ↦ (F y v).ofLp r) := by
  let proj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) r
  exact proj.contDiff.comp hF

/-- The Euclidean gradient `eucGrad φ z` agrees coordinatewise with the Fréchet derivative
`fderiv ℝ φ z` evaluated on standard basis vectors `EuclideanSpace.single i 1`. -/
theorem eucGrad_eq_clm_fderiv {p : ℕ} {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    (z : EuclideanSpace ℝ (Fin p)) :
    eucGrad φ z =
      WithLp.toLp 2 fun i : Fin p ↦ fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) := by
  rw [eucGrad_def]

/-- If `φ` is $C^3$, its Euclidean gradient `eucGrad φ` is $C^2$. -/
theorem contDiff_eucGrad {p : ℕ} {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hφ : ContDiff ℝ 3 φ) :
    ContDiff ℝ 2 (eucGrad φ) := by
  have heq : eucGrad φ = fun z ↦
      WithLp.toLp 2 fun i : Fin p ↦ fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) :=
    funext eucGrad_eq_clm_fderiv
  rw [heq]
  let e_inv : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.toContinuousLinearMap
  refine e_inv.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hφ.fderiv_right (m := 2) (by norm_num))

/-- If `φ` is $C^3$, its Euclidean Hessian matrix `eucHess φ` is $C^1$. -/
theorem contDiff_eucHess {p : ℕ} {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hφ : ContDiff ℝ 3 φ) :
    ContDiff ℝ 1 (eucHess φ) := by
  have heq : eucHess φ = fun x ↦ Matrix.of fun i j : Fin p ↦
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
    ext x i j; exact eucHess_apply φ x i j
  rw [heq]
  have h2 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ.fderiv_right (m := 2) (by norm_num)
  have h3 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ φ)) := h2.fderiv_right (m := 1) le_rfl
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have hi := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
    (EuclideanSpace.single i (1 : ℝ))).contDiff.comp h3
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp hi

private lemma gradX_eq_uncurry_fderiv {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    gradX g x u = WithLp.toLp 2 fun i : Fin n ↦
      fderiv ℝ (Function.uncurry g) (x, u) (EuclideanSpace.single i (1 : ℝ), 0) := by
  rw [gradX_def, eucGrad_def]
  ext i
  have h1 := ((hg.differentiable (by decide)).differentiableAt (x := (x, u))).hasFDerivAt
  have hcomp := h1.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const u x))
  have hf := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i (1 : ℝ))) hcomp.fderiv
  exact hf

private lemma gradU_eq_uncurry_fderiv {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    gradU g x u = WithLp.toLp 2 fun j : Fin s ↦
      fderiv ℝ (Function.uncurry g) (x, u) (0, EuclideanSpace.single j (1 : ℝ)) := by
  rw [gradU_def, eucGrad_def]
  ext j
  have h1 := ((hg.differentiable (by decide)).differentiableAt (x := (x, u))).hasFDerivAt
  have hcomp := h1.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u))
  have hf := congr_arg (fun L : EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j (1 : ℝ))) hcomp.fderiv
  exact hf

private lemma contDiff_gradX {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g)) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      gradX g z.1 z.2) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ gradX g z.1 z.2) =
      fun z ↦ WithLp.toLp 2 fun i : Fin n ↦
        fderiv ℝ (Function.uncurry g) z (EuclideanSpace.single i (1 : ℝ), 0) :=
    funext fun z ↦ gradX_eq_uncurry_fderiv hg z.1 z.2
  rw [heq]
  let e_inv : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  refine e_inv.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), 0)).contDiff.comp
    (hg.fderiv_right (m := 2) (by norm_num))

private lemma contDiff_gradU {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g)) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      gradU g z.1 z.2) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ gradU g z.1 z.2) =
      fun z ↦ WithLp.toLp 2 fun j : Fin s ↦
        fderiv ℝ (Function.uncurry g) z (0, EuclideanSpace.single j (1 : ℝ)) :=
    funext fun z ↦ gradU_eq_uncurry_fderiv hg z.1 z.2
  rw [heq]
  let e_inv : (Fin s → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin s) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin s ↦ ℝ)).symm.toContinuousLinearMap
  refine e_inv.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  exact (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j (1 : ℝ))).contDiff.comp
    (hg.fderiv_right (m := 2) (by norm_num))

/-- If `F` is $C^3$, its state Jacobian `jacX F` is $C^2$. -/
theorem contDiff_jacX {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      jacX F z.1 z.2) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun i ↦ ?_
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ jacX F z.1 z.2 r i) =
      fun z ↦ (gradX (fun y v ↦ (F y v).ofLp r) z.1 z.2).ofLp i :=
    funext fun z ↦ by simp [jacX_def]
  rw [heq]
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  exact proj.contDiff.comp (contDiff_gradX (contDiff_euc_coord hF r))

/-- If `F` is $C^3$, its control Jacobian `jacU F` is $C^2$. -/
theorem contDiff_jacU {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      jacU F z.1 z.2) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun j ↦ ?_
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ jacU F z.1 z.2 r j) =
      fun z ↦ (gradU (fun y v ↦ (F y v).ofLp r) z.1 z.2).ofLp j :=
    funext fun z ↦ by simp [jacU_def]
  rw [heq]
  let proj : EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin s ↦ ℝ) j
  exact proj.contDiff.comp (contDiff_gradU (contDiff_euc_coord hF r))

private lemma hessXX_apply_eq_uncurry {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (i j : Fin n) :
    hessXX g x u i j =
      fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u)
        (EuclideanSpace.single i (1 : ℝ), 0) (EuclideanSpace.single j (1 : ℝ), 0) := by
  rw [hessXX_def, eucHess_apply]
  have h1 : (fun y ↦ fderiv ℝ (fun y' ↦ g y' u) y (EuclideanSpace.single j (1 : ℝ))) =
      fun y ↦ fderiv ℝ (Function.uncurry g) (y, u) (EuclideanSpace.single j (1 : ℝ), 0) := by
    ext y
    have h := gradX_eq_uncurry_fderiv hg y u
    have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp j) h
    simpa [gradX_def, eucGrad_def] using hi
  have h2_slice : ContDiff ℝ 2 (fun y' ↦ g y' u) :=
    (hg.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hd_slice := ((h2_slice.fderiv_right (m := 1) le_rfl).differentiable
    (by decide)).differentiableAt (x := x)
  have hl_fderiv : fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g y' u) y
      (EuclideanSpace.single j (1 : ℝ))) x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (fun y' ↦ g y' u)) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x hd_slice.hasFDerivAt).fderiv
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (x, u) :=
    ((hg.fderiv_right (m := 2) (by norm_num)).differentiable (by decide)).differentiableAt
  have hr_fderiv : fderiv ℝ (fun y ↦ fderiv ℝ (Function.uncurry g) (y, u)
      (EuclideanSpace.single j (1 : ℝ), 0)) x =
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ), 0)).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u))).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0) := by
    have h1_ev : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
          fderiv ℝ (Function.uncurry g) z (EuclideanSpace.single j (1 : ℝ), 0))
        ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single j (1 : ℝ), (0 : EuclideanSpace ℝ (Fin s)))).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u))) (x, u) :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j (1 : ℝ), (0 : EuclideanSpace ℝ (Fin s)))).hasFDerivAt.comp
        (x, u) hd2.hasFDerivAt
    exact (h1_ev.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const u x))).fderiv
  have h1_congr :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ g y' u) y (EuclideanSpace.single j (1 : ℝ))) x =
      fderiv ℝ (fun y ↦ fderiv ℝ (Function.uncurry g) (y, u)
        (EuclideanSpace.single j (1 : ℝ), 0)) x := by
    congr 1
  have h1x := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i (1 : ℝ))) h1_congr
  rw [hl_fderiv, hr_fderiv] at h1x
  exact h1x

private lemma hessUU_apply_eq_uncurry {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (i j : Fin s) :
    hessUU g x u i j =
      fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u)
        (0, EuclideanSpace.single i (1 : ℝ)) (0, EuclideanSpace.single j (1 : ℝ)) := by
  rw [hessUU_def, eucHess_apply]
  have h1 : (fun v ↦ fderiv ℝ (fun v' ↦ g x v') v (EuclideanSpace.single j (1 : ℝ))) =
      fun v ↦ fderiv ℝ (Function.uncurry g) (x, v) (0, EuclideanSpace.single j (1 : ℝ)) := by
    ext v
    have h := gradU_eq_uncurry_fderiv hg x v
    have hj := congr_arg (fun w : EuclideanSpace ℝ (Fin s) ↦ w.ofLp j) h
    simpa [gradU_def, eucGrad_def] using hj
  have h2_slice : ContDiff ℝ 2 (fun v' ↦ g x v') :=
    (hg.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hd_slice := ((h2_slice.fderiv_right (m := 1) le_rfl).differentiable
    (by decide)).differentiableAt (x := u)
  have hl_fderiv : fderiv ℝ (fun v ↦ fderiv ℝ (fun v' ↦ g x v') v
      (EuclideanSpace.single j (1 : ℝ))) u =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (fun v' ↦ g x v')) u) :=
    ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp u hd_slice.hasFDerivAt).fderiv
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (x, u) :=
    ((hg.fderiv_right (m := 2) (by norm_num)).differentiable (by decide)).differentiableAt
  have hr_fderiv : fderiv ℝ (fun v ↦ fderiv ℝ (Function.uncurry g) (x, v)
      (0, EuclideanSpace.single j (1 : ℝ))) u =
      ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u))).comp
        (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin s)))) := by
    have h1_ev : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
          fderiv ℝ (Function.uncurry g) z (0, EuclideanSpace.single j (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ ℝ
          ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u))) (x, u) :=
      (ContinuousLinearMap.apply ℝ ℝ
        ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp
        (x, u) hd2.hasFDerivAt
    exact (h1_ev.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u))).fderiv
  have h1_congr :
      fderiv ℝ (fun v ↦ fderiv ℝ (fun v' ↦ g x v') v (EuclideanSpace.single j (1 : ℝ))) u =
      fderiv ℝ (fun v ↦ fderiv ℝ (Function.uncurry g) (x, v)
        (0, EuclideanSpace.single j (1 : ℝ))) u := by
    congr 1
  have h1u := congr_arg (fun L : EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i (1 : ℝ))) h1_congr
  rw [hl_fderiv, hr_fderiv] at h1u
  exact h1u

private lemma hessXU_apply_eq_uncurry {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (i : Fin n) (j : Fin s) :
    hessXU g x u i j =
      fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u)
        (0, EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ), 0) := by
  rw [hessXU_def, Matrix.of_apply]
  have h1 : (fun v ↦ (gradX g x v).ofLp i) =
      fun v ↦ fderiv ℝ (Function.uncurry g) (x, v) (EuclideanSpace.single i (1 : ℝ), 0) := by
    ext v
    exact congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) (gradX_eq_uncurry_fderiv hg x v)
  rw [h1]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (x, u) :=
    ((hg.fderiv_right (m := 2) (by norm_num)).differentiable (by decide)).differentiableAt
  have hr_fderiv := (((ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single i (1 : ℝ), 0)).hasFDerivAt.comp (x, u) hd2.hasFDerivAt).comp u
    ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u))).fderiv
  have hf := congr_arg (fun L : EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j (1 : ℝ))) hr_fderiv
  exact hf

private lemma hessUX_apply_eq_uncurry {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (j : Fin s) (i : Fin n) :
    hessUX g x u j i =
      fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, u)
        (EuclideanSpace.single i (1 : ℝ), 0) (0, EuclideanSpace.single j (1 : ℝ)) := by
  rw [hessUX_def, Matrix.of_apply]
  have h1 : (fun y ↦ (gradU g y u).ofLp j) =
      fun y ↦ fderiv ℝ (Function.uncurry g) (y, u) (0, EuclideanSpace.single j (1 : ℝ)) := by
    ext y
    exact congr_arg (fun w : EuclideanSpace ℝ (Fin s) ↦ w.ofLp j) (gradU_eq_uncurry_fderiv hg y u)
  rw [h1]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (x, u) :=
    ((hg.fderiv_right (m := 2) (by norm_num)).differentiable (by decide)).differentiableAt
  have hr_fderiv := (((ContinuousLinearMap.apply ℝ ℝ
    (0, EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp (x, u) hd2.hasFDerivAt).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const u x))).fderiv
  have hf := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i (1 : ℝ))) hr_fderiv
  exact hf

/-- For any $C^3$ scalar function `g(x, u)`, the mixed Hessian blocks satisfy
`(hessXU g x u)ᵀ = hessUX g x u` (Schwarz's theorem). -/
theorem transpose_hessXU_eq_hessUX {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    (hessXU g x u)ᵀ = hessUX g x u := by
  have hg2 : ContDiffAt ℝ 2 (Function.uncurry g) (x, u) := (hg.of_le (by norm_num)).contDiffAt
  ext j i
  simp only [Matrix.transpose_apply, hessXU_apply_eq_uncurry hg, hessUX_apply_eq_uncurry hg]
  exact hg2.isSymmSndFDerivAt (by simp)
    (0, EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ), 0)

/-- If `g` is $C^3$, its state Hessian `hessXX g` is $C^1$. -/
theorem contDiff_hessXX {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g)) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      hessXX g z.1 z.2) := by
  have h3 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (Function.uncurry g))) :=
    (hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ hessXX g z.1 z.2 i j) =
      fun z ↦ fderiv ℝ (fderiv ℝ (Function.uncurry g)) z
        (EuclideanSpace.single i (1 : ℝ), 0) (EuclideanSpace.single j (1 : ℝ), 0) :=
    funext fun z ↦ hessXX_apply_eq_uncurry hg z.1 z.2 i j
  rw [heq]
  have hi := (ContinuousLinearMap.apply ℝ
    ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s)) →L[ℝ] ℝ)
    (EuclideanSpace.single i (1 : ℝ), 0)).contDiff.comp h3
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ), 0)).contDiff.comp hi

/-- If `g` is $C^3$, its control Hessian `hessUU g` is $C^1$. -/
theorem contDiff_hessUU {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g)) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      hessUU g z.1 z.2) := by
  have h3 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (Function.uncurry g))) :=
    (hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ hessUU g z.1 z.2 i j) =
      fun z ↦ fderiv ℝ (fderiv ℝ (Function.uncurry g)) z
        (0, EuclideanSpace.single i (1 : ℝ)) (0, EuclideanSpace.single j (1 : ℝ)) :=
    funext fun z ↦ hessUU_apply_eq_uncurry hg z.1 z.2 i j
  rw [heq]
  have hi := (ContinuousLinearMap.apply ℝ
    ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s)) →L[ℝ] ℝ)
    (0, EuclideanSpace.single i (1 : ℝ))).contDiff.comp h3
  exact (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j (1 : ℝ))).contDiff.comp hi

/-- If `g` is $C^3$, its mixed state-control Hessian `hessXU g` is $C^1$. -/
theorem contDiff_hessXU {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g)) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      hessXU g z.1 z.2) := by
  have h3 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (Function.uncurry g))) :=
    (hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ hessXU g z.1 z.2 i j) =
      fun z ↦ fderiv ℝ (fderiv ℝ (Function.uncurry g)) z
        (0, EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ), 0) :=
    funext fun z ↦ hessXU_apply_eq_uncurry hg z.1 z.2 i j
  rw [heq]
  have hi := (ContinuousLinearMap.apply ℝ
    ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s)) →L[ℝ] ℝ)
    (0, EuclideanSpace.single j (1 : ℝ))).contDiff.comp h3
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), 0)).contDiff.comp hi

/-- Coordinatewise state Hessian `hessXXCoord F · · r` of a $C^3$ vector map `F` is $C^1$. -/
theorem contDiff_hessXXCoord {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) (r : Fin m) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      hessXXCoord F z.1 z.2 r) := by
  simp only [hessXXCoord_def]
  exact contDiff_hessXX (contDiff_euc_coord hF r)

/-- Coordinatewise mixed Hessian `hessXUCoord F · · r` of a $C^3$ vector map `F` is $C^1$. -/
theorem contDiff_hessXUCoord {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) (r : Fin m) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      hessXUCoord F z.1 z.2 r) := by
  simp only [hessXUCoord_def]
  exact contDiff_hessXU (contDiff_euc_coord hF r)

/-- Coordinatewise control Hessian `hessUUCoord F · · r` of a $C^3$ vector map `F` is $C^1$. -/
theorem contDiff_hessUUCoord {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) (r : Fin m) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
      hessUUCoord F z.1 z.2 r) := by
  simp only [hessUUCoord_def]
  exact contDiff_hessUU (contDiff_euc_coord hF r)

end Smoothness

/-! ### Exact first-order derivatives of `gradX`, `gradU`, `jacXᵀ *ᵥ p`, `jacUᵀ *ᵥ p` -/

section SecondOrderLinearizationIdentities

private lemma euc_eq_sum_single {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v = ∑ i : Fin p, v i • EuclideanSpace.single i (1 : ℝ) := by
  refine PiLp.ext fun j ↦ ?_
  simp [Pi.single_apply]

/-- Second-order linearization of the state gradient `(x, u) ↦ gradX g x u` at `(xHat, uHat)`
via the Hessian blocks `hessXX g xHat uHat` and `hessXU g xHat uHat`. -/
theorem hasSecondOrderLinearization_gradX {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s)) :
    HasSecondOrderLinearization
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ gradX g z.1 z.2)
      ((euclideanMatrixMulVecRightCLM (hessXX g xHat uHat)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (euclideanMatrixMulVecRightCLM (hessXU g xHat uHat)).comp
          (ContinuousLinearMap.snd ℝ _ _))
      (xHat, uHat) := by
  have hd_g : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (xHat, uHat) :=
    ((hg.fderiv_right (m := 2) (by norm_num)).differentiable (by decide)).differentiableAt
  have hcomp : ∀ i : Fin n, HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ (gradX g z.1 z.2).ofLp i)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), 0)).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (xHat, uHat))) (xHat, uHat) := by
    intro i
    have hcoord : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
        (gradX g z.1 z.2).ofLp i) =
        fun z ↦ fderiv ℝ (Function.uncurry g) z (EuclideanSpace.single i (1 : ℝ), 0) :=
      funext fun z ↦ congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i)
        (gradX_eq_uncurry_fderiv hg z.1 z.2)
    rw [hcoord]
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ), 0)).hasFDerivAt.comp (xHat, uHat) hd_g.hasFDerivAt
  let e_inv : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  have htot := e_inv.hasFDerivAt.comp (xHat, uHat) (hasFDerivAt_pi.mpr hcomp)
  have hclm :
      (euclideanMatrixMulVecRightCLM (hessXX g xHat uHat)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (euclideanMatrixMulVecRightCLM (hessXU g xHat uHat)).comp
          (ContinuousLinearMap.snd ℝ _ _) =
      e_inv.comp (ContinuousLinearMap.pi fun i : Fin n ↦
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), 0)).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (xHat, uHat))) := by
    refine ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ PiLp.ext fun i ↦ ?_
    simp only [e_inv, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      euclideanMatrixMulVecRightCLM_apply, PiLp.add_apply,
      Matrix.mulVec, dotProduct, hessXX_apply_eq_uncurry hg, hessXU_apply_eq_uncurry hg]
    have hsplit : (dx, du) =
        (∑ j : Fin n,
          dx j • (EuclideanSpace.single j (1 : ℝ), (0 : EuclideanSpace ℝ (Fin s)))) +
        (∑ j : Fin s,
          du j • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ))) := by
      ext1
      · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
        simp only [Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
        exact euc_eq_sum_single dx
      · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
        simp only [Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
        exact euc_eq_sum_single du
    have hg2 : ContDiffAt ℝ 2 (Function.uncurry g) (xHat, uHat) :=
      (hg.of_le (by norm_num)).contDiffAt
    have hL :
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
          ((ContinuousLinearMap.pi fun i : Fin n ↦
            (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), 0)).comp
              (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (xHat, uHat))) (dx, du))).ofLp i =
        (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (xHat, uHat) (dx, du))
          (EuclideanSpace.single i (1 : ℝ), 0) := rfl
    rw [hL, hsplit, map_add, map_sum, map_sum, add_apply,
      FunLike.coe_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, hg2.isSymmSndFDerivAt (by simp)
        (EuclideanSpace.single i (1 : ℝ), 0) (EuclideanSpace.single j (1 : ℝ), 0), mul_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, mul_comm]
  exact ContDiffAt.hasSecondOrderLinearization_of_hasFDerivAt
    (contDiff_gradX hg).contDiffAt (hclm ▸ htot)

/-- Second-order linearization of the control gradient `(x, u) ↦ gradU g x u` at `(xHat, uHat)`
via the Hessian blocks `hessUX g xHat uHat` and `hessUU g xHat uHat`. -/
theorem hasSecondOrderLinearization_gradU {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s)) :
    HasSecondOrderLinearization
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ gradU g z.1 z.2)
      ((euclideanMatrixMulVecRightCLM (hessUX g xHat uHat)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (euclideanMatrixMulVecRightCLM (hessUU g xHat uHat)).comp
          (ContinuousLinearMap.snd ℝ _ _))
      (xHat, uHat) := by
  have hd_g : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (xHat, uHat) :=
    ((hg.fderiv_right (m := 2) (by norm_num)).differentiable (by decide)).differentiableAt
  have hcomp : ∀ j : Fin s, HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ (gradU g z.1 z.2).ofLp j)
      ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (xHat, uHat))) (xHat, uHat) := by
    intro j
    have hcoord : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
        (gradU g z.1 z.2).ofLp j) =
        fun z ↦ fderiv ℝ (Function.uncurry g) z (0, EuclideanSpace.single j (1 : ℝ)) :=
      funext fun z ↦ congr_arg (fun w : EuclideanSpace ℝ (Fin s) ↦ w.ofLp j)
        (gradU_eq_uncurry_fderiv hg z.1 z.2)
    rw [hcoord]
    exact (ContinuousLinearMap.apply ℝ ℝ
      (0, EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp (xHat, uHat) hd_g.hasFDerivAt
  let e_inv : (Fin s → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin s) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin s ↦ ℝ)).symm.toContinuousLinearMap
  have htot := e_inv.hasFDerivAt.comp (xHat, uHat) (hasFDerivAt_pi.mpr hcomp)
  have hclm :
      (euclideanMatrixMulVecRightCLM (hessUX g xHat uHat)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (euclideanMatrixMulVecRightCLM (hessUU g xHat uHat)).comp
          (ContinuousLinearMap.snd ℝ _ _) =
      e_inv.comp (ContinuousLinearMap.pi fun j : Fin s ↦
        (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (xHat, uHat))) := by
    refine ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ PiLp.ext fun j ↦ ?_
    simp only [e_inv, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      euclideanMatrixMulVecRightCLM_apply, PiLp.add_apply,
      Matrix.mulVec, dotProduct, hessUX_apply_eq_uncurry hg, hessUU_apply_eq_uncurry hg]
    have hsplit : (dx, du) =
        (∑ i : Fin n,
          dx i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin s)))) +
        (∑ i : Fin s,
          du i • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single i (1 : ℝ))) := by
      ext1
      · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
        simp only [Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
        exact euc_eq_sum_single dx
      · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
        simp only [Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
        exact euc_eq_sum_single du
    have hg2 : ContDiffAt ℝ 2 (Function.uncurry g) (xHat, uHat) :=
      (hg.of_le (by norm_num)).contDiffAt
    have hL :
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin s ↦ ℝ)).symm.toContinuousLinearMap
          ((ContinuousLinearMap.pi fun j : Fin s ↦
            (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j (1 : ℝ))).comp
              (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (xHat, uHat))) (dx, du))).ofLp j =
        (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (xHat, uHat) (dx, du))
          (0, EuclideanSpace.single j (1 : ℝ)) := rfl
    rw [hL, hsplit, map_add, map_sum, map_sum, add_apply,
      FunLike.coe_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, mul_comm]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, hg2.isSymmSndFDerivAt (by simp)
        (0, EuclideanSpace.single j (1 : ℝ)) (0, EuclideanSpace.single i (1 : ℝ)), mul_comm]
  exact ContDiffAt.hasSecondOrderLinearization_of_hasFDerivAt
    (contDiff_gradU hg).contDiffAt (hclm ▸ htot)

/-- Second-order linearization of the state-Jacobian adjoint pullback
`w ↦ (jacX F (x w) (u w))ᵀ *ᵥ p w` at `wStar`. -/
theorem hasSecondOrderLinearization_jacX_transpose_mulVec {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E → EuclideanSpace ℝ (Fin n)} {u : E → EuclideanSpace ℝ (Fin s)}
    {p : E → EuclideanSpace ℝ (Fin m)}
    {Lx : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {Lu : E →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {Lp : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {wStar : E}
    (hx : HasSecondOrderLinearization x Lx wStar)
    (hu : HasSecondOrderLinearization u Lu wStar)
    (hp : HasSecondOrderLinearization p Lp wStar) :
    HasSecondOrderLinearization
      (fun w ↦ WithLp.toLp 2 ((jacX F (x w) (u w))ᵀ *ᵥ (p w).ofLp))
      ((euclideanMatrixMulVecRightCLM (jacX F (x wStar) (u wStar))ᵀ).comp Lp +
        ∑ r : Fin m, (p wStar r) •
          ((euclideanMatrixMulVecRightCLM (hessXXCoord F (x wStar) (u wStar) r)).comp Lx +
            (euclideanMatrixMulVecRightCLM (hessXUCoord F (x wStar) (u wStar) r)).comp Lu))
      wStar := by
  have heq : (fun w ↦ WithLp.toLp 2 ((jacX F (x w) (u w))ᵀ *ᵥ (p w).ofLp)) =
      fun w ↦ ∑ r : Fin m, (p w r) • gradX (fun y v ↦ (F y v).ofLp r) (x w) (u w) := by
    ext w i
    simp [Matrix.mulVec, dotProduct, jacX_def, Finset.sum_apply, smul_eq_mul, mul_comm]
  rw [heq]
  have hsum := HasSecondOrderLinearization.sum (s := Finset.univ) fun r _ ↦ by
    let proj_r : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) r
    have hpr : HasSecondOrderLinearization (fun w ↦ p w r) (proj_r.comp Lp) wStar :=
      ContinuousLinearMap.comp_hasSecondOrderLinearization proj_r hp
    have hgr : HasSecondOrderLinearization
        (fun w ↦ gradX (fun y v ↦ (F y v).ofLp r) (x w) (u w))
        (((euclideanMatrixMulVecRightCLM (hessXXCoord F (x wStar) (u wStar) r)).comp
            (ContinuousLinearMap.fst ℝ _ _) +
          (euclideanMatrixMulVecRightCLM (hessXUCoord F (x wStar) (u wStar) r)).comp
            (ContinuousLinearMap.snd ℝ _ _)).comp (Lx.prod Lu)) wStar := by
      have hzu : HasSecondOrderLinearization (fun w ↦ (x w, u w)) (Lx.prod Lu) wStar :=
        HasSecondOrderLinearization.prodMk hx hu
      have hgrad := hasSecondOrderLinearization_gradX (contDiff_euc_coord hF r) (x wStar) (u wStar)
      have hXX_eq : hessXX (fun y v ↦ (F y v).ofLp r) (x wStar) (u wStar) =
          hessXXCoord F (x wStar) (u wStar) r := (hessXXCoord_def F (x wStar) (u wStar) r).symm
      have hXU_eq : hessXU (fun y v ↦ (F y v).ofLp r) (x wStar) (u wStar) =
          hessXUCoord F (x wStar) (u wStar) r := (hessXUCoord_def F (x wStar) (u wStar) r).symm
      rw [hXX_eq, hXU_eq] at hgrad
      exact HasSecondOrderLinearization.comp
        (g := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
          gradX (fun y v ↦ (F y v).ofLp r) z.1 z.2)
        (h := fun w ↦ (x w, u w)) hgrad hzu
    exact hpr.smul_fun hgr
  convert hsum using 1
  refine ContinuousLinearMap.ext fun dw ↦ PiLp.ext fun i ↦ ?_
  simp [Matrix.mulVec, dotProduct, jacX_def, Finset.sum_apply, smul_eq_mul,
    euclideanMatrixMulVecRightCLM_apply, mul_comm, Finset.sum_add_distrib]

/-- Second-order linearization of the control-Jacobian adjoint pullback
`w ↦ (jacU F (x w) (u w))ᵀ *ᵥ p w` at `wStar`. -/
theorem hasSecondOrderLinearization_jacU_transpose_mulVec {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E → EuclideanSpace ℝ (Fin n)} {u : E → EuclideanSpace ℝ (Fin s)}
    {p : E → EuclideanSpace ℝ (Fin m)}
    {Lx : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {Lu : E →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {Lp : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {wStar : E}
    (hx : HasSecondOrderLinearization x Lx wStar)
    (hu : HasSecondOrderLinearization u Lu wStar)
    (hp : HasSecondOrderLinearization p Lp wStar) :
    HasSecondOrderLinearization
      (fun w ↦ WithLp.toLp 2 ((jacU F (x w) (u w))ᵀ *ᵥ (p w).ofLp))
      ((euclideanMatrixMulVecRightCLM (jacU F (x wStar) (u wStar))ᵀ).comp Lp +
        ∑ r : Fin m, (p wStar r) •
          ((euclideanMatrixMulVecRightCLM (hessXUCoord F (x wStar) (u wStar) r)ᵀ).comp Lx +
            (euclideanMatrixMulVecRightCLM (hessUUCoord F (x wStar) (u wStar) r)).comp Lu))
      wStar := by
  have heq : (fun w ↦ WithLp.toLp 2 ((jacU F (x w) (u w))ᵀ *ᵥ (p w).ofLp)) =
      fun w ↦ ∑ r : Fin m, (p w r) • gradU (fun y v ↦ (F y v).ofLp r) (x w) (u w) := by
    ext w j
    simp [Matrix.mulVec, dotProduct, jacU_def, Finset.sum_apply, smul_eq_mul, mul_comm]
  rw [heq]
  have hsum := HasSecondOrderLinearization.sum (s := Finset.univ) fun r _ ↦ by
    let proj_r : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) r
    have hpr : HasSecondOrderLinearization (fun w ↦ p w r) (proj_r.comp Lp) wStar :=
      ContinuousLinearMap.comp_hasSecondOrderLinearization proj_r hp
    have hgr : HasSecondOrderLinearization
        (fun w ↦ gradU (fun y v ↦ (F y v).ofLp r) (x w) (u w))
        (((euclideanMatrixMulVecRightCLM
            (hessUX (fun y v ↦ (F y v).ofLp r) (x wStar) (u wStar))).comp
            (ContinuousLinearMap.fst ℝ _ _) +
          (euclideanMatrixMulVecRightCLM (hessUUCoord F (x wStar) (u wStar) r)).comp
            (ContinuousLinearMap.snd ℝ _ _)).comp (Lx.prod Lu)) wStar := by
      have hzu : HasSecondOrderLinearization (fun w ↦ (x w, u w)) (Lx.prod Lu) wStar :=
        HasSecondOrderLinearization.prodMk hx hu
      have hgrad := hasSecondOrderLinearization_gradU (contDiff_euc_coord hF r) (x wStar) (u wStar)
      have hUU_eq : hessUU (fun y v ↦ (F y v).ofLp r) (x wStar) (u wStar) =
          hessUUCoord F (x wStar) (u wStar) r := (hessUUCoord_def F (x wStar) (u wStar) r).symm
      rw [hUU_eq] at hgrad
      exact HasSecondOrderLinearization.comp
        (g := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦
          gradU (fun y v ↦ (F y v).ofLp r) z.1 z.2)
        (h := fun w ↦ (x w, u w)) hgrad hzu
    have htr : hessUX (fun y v ↦ (F y v).ofLp r) (x wStar) (u wStar) =
        (hessXUCoord F (x wStar) (u wStar) r)ᵀ := by
      simp only [hessXUCoord_def]
      exact (transpose_hessXU_eq_hessUX (contDiff_euc_coord hF r) (x wStar) (u wStar)).symm
    rw [htr] at hgr
    exact hpr.smul_fun hgr
  convert hsum using 1
  refine ContinuousLinearMap.ext fun dw ↦ PiLp.ext fun j ↦ ?_
  simp [Matrix.mulVec, dotProduct, jacU_def, Finset.sum_apply, smul_eq_mul,
    euclideanMatrixMulVecRightCLM_apply, mul_comm, Finset.sum_add_distrib]

/-- Second-order linearization of `(x, u) ↦ F x u` at `(xHat, uHat)` via the state and control
Jacobian blocks `jacX F xHat uHat` and `jacU F xHat uHat`. -/
theorem hasSecondOrderLinearization_f_apply {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F))
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s)) :
    HasSecondOrderLinearization
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ↦ F z.1 z.2)
      ((euclideanMatrixMulVecRightCLM (jacX F xHat uHat)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (euclideanMatrixMulVecRightCLM (jacU F xHat uHat)).comp (ContinuousLinearMap.snd ℝ _ _))
      (xHat, uHat) := by
  have hd := ((hF.differentiable (by decide)).differentiableAt (x := (xHat, uHat))).hasFDerivAt
  have heq : fderiv ℝ (Function.uncurry F) (xHat, uHat) =
      (euclideanMatrixMulVecRightCLM (jacX F xHat uHat)).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        (euclideanMatrixMulVecRightCLM (jacU F xHat uHat)).comp
          (ContinuousLinearMap.snd ℝ _ _) := by
    refine ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ PiLp.ext fun r ↦ ?_
    have hsplit : (dx, du) =
        (∑ i : Fin n,
          dx i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin s)))) +
        (∑ j : Fin s,
          du j • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ))) := by
      ext1
      · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
        simp only [Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
        exact euc_eq_sum_single dx
      · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
        simp only [Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
        exact euc_eq_sum_single du
    have hr_eval : (fderiv ℝ (Function.uncurry F) (xHat, uHat) (dx, du)).ofLp r =
        fderiv ℝ (Function.uncurry fun y v ↦ (F y v).ofLp r) (xHat, uHat) (dx, du) := by
      let proj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) r
      have hp := (proj.hasFDerivAt.comp (xHat, uHat) hd).fderiv
      exact congr_arg (fun L ↦ L (dx, du)) hp.symm
    conv_lhs =>
      rw [hr_eval, hsplit, map_add, map_sum, map_sum]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      euclideanMatrixMulVecRightCLM_apply, PiLp.add_apply,
      Matrix.mulVec, dotProduct, jacX_def, jacU_def, Matrix.of_apply,
      gradX_eq_uncurry_fderiv (contDiff_euc_coord hF r),
      gradU_eq_uncurry_fderiv (contDiff_euc_coord hF r),
      map_smul, smul_eq_mul, mul_comm]
  exact ContDiffAt.hasSecondOrderLinearization_of_hasFDerivAt
    (hF.of_le (by norm_num)).contDiffAt (heq ▸ hd)

end SecondOrderLinearizationIdentities

end Optimization
