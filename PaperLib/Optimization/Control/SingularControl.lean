module

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Singular Control Lie Calculus, Autonomous Conservation, and Zermelo Navigation

This module develops reusable geometric and variational tools for singular optimal control,
bang-singular control-affine systems, autonomous Hamiltonian conservation, and planar Zermelo
navigation in real Hilbert and Banach spaces:

1. **Switching functions and Lie-bracket adjoint derivatives**: the switching function
   `Dynamics.switchingFun` and iterated Lie brackets `Dynamics.switchingBracket₁`,
   `Dynamics.switchingBracketQ`, `Dynamics.switchingBracketP`, the general parametric inner-product
   adjoint differentiation identity `Dynamics.hasDerivAt_inner_adjoint_param` (and its
   control-free specialization `Dynamics.hasDerivAt_inner_adjoint`), first and second switching
   derivatives `Dynamics.hasDerivAt_switchingFun` and `Dynamics.hasDerivAt_switchingBracket₁`, and
   the singular feedback law `Dynamics.singularControl_eq_of_switchingDeriv₂_eq_zero`.
2. **Bang-singular affine interval minimization**: boundary saturation criteria
   `Dynamics.isMinOn_affine_Icc_eq_left_of_pos`, `Dynamics.isMinOn_affine_Icc_eq_right_of_neg`, and
   complete three-regime characterization `Dynamics.isMinOn_affine_Icc_iff` on `Icc uMin uMax`.
3. **Autonomous Hamiltonian conservation**: derivative formulas
   `Dynamics.hasDerivAt_hamiltonian_autonomous` and
   `Dynamics.hasDerivAt_hamiltonian_autonomous_zero` along autonomous controlled trajectories,
   together with piecewise-`C¹` constancy `Dynamics.eqOn_const_of_hasDerivAt_zero_off_finset` via
   `intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset`.
4. **Planar Zermelo navigation identity**: the steering-angle rate `Dynamics.zermeloAngleRate`,
   its derivation from the planar adjoint and stationarity equations
   `Dynamics.zermelo_hasDerivAt_chi_of_adjoint`, tangent-law form
   `Dynamics.zermelo_tan_eq_of_adjoint`, and constant-heading theorem
   `Dynamics.zermelo_const_of_zero_grad` in zero-gradient drift fields.
5. **Non-vacuity and sharpness witnesses**: explicit shear-wind navigation trajectory
   `Dynamics.witness_zermelo_shear_wind` and bilinear `EuclideanSpace ℝ (Fin 2)` singular-arc
   witness and degeneracy counterexample `Dynamics.witness_singular_control_bilinear`.

## Main declarations

- `Dynamics.switchingFun`, `Dynamics.switchingBracket₁`, `Dynamics.switchingBracketQ`,
  `Dynamics.switchingBracketP`, `Dynamics.hasDerivAt_inner_adjoint_param`,
  `Dynamics.hasDerivAt_inner_adjoint`, `Dynamics.hasDerivAt_switchingFun`,
  `Dynamics.hasDerivAt_switchingBracket₁`,
  `Dynamics.singularControl_eq_of_switchingDeriv₂_eq_zero`.
- `Dynamics.isMinOn_affine_Icc_eq_left_of_pos`, `Dynamics.isMinOn_affine_Icc_eq_right_of_neg`,
  `Dynamics.isMinOn_affine_Icc_iff`.
- `Dynamics.hasDerivAt_hamiltonian_autonomous`, `Dynamics.hasDerivAt_hamiltonian_autonomous_zero`,
  `Dynamics.eqOn_const_of_hasDerivAt_zero_off_finset`,
  `Dynamics.eqOn_const_right_of_hasDerivAt_zero_off_finset`.
- `Dynamics.zermeloAngleRate`, `Dynamics.zermelo_hasDerivAt_chi_of_adjoint`,
  `Dynamics.zermelo_tan_eq_of_adjoint`, `Dynamics.zermelo_const_of_zero_grad`.
- `Dynamics.witness_zermelo_shear_wind`, `Dynamics.witness_singular_control_bilinear`.
-/

@[expose] public section

open MeasureTheory Set

namespace Dynamics

/-! ### 1. Switching function and Lie-bracket adjoint derivatives -/

section SwitchingLieCalculus

/-- The **switching function** `t ↦ ⟨λ(t), P(x(t))⟩` pairing a costate curve `lam` with a
control-input vector field `P` along a state curve `x`. -/
def switchingFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H) (x lam : ℝ → H) (t : ℝ) : ℝ :=
  inner ℝ (lam t) (P (x t))

/-- Definitional unfolding of `Dynamics.switchingFun`. -/
lemma switchingFun_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H) (x lam : ℝ → H) :
    switchingFun P x lam = fun t ↦ inner ℝ (lam t) (P (x t)) :=
  rfl

/-- Pointwise evaluation of `Dynamics.switchingFun`. -/
@[simp, grind =]
lemma switchingFun_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H) (x lam : ℝ → H) (t : ℝ) :
    switchingFun P x lam t = inner ℝ (lam t) (P (x t)) :=
  rfl

/-- The first-order switching Lie bracket `[Q(·, u), P](x)` in a real normed space. -/
noncomputable def switchingBracket₁ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H → ℝ → H) (P : H → H) (x : H) (u : ℝ) : H :=
  VectorField.lieBracket ℝ (fun z ↦ Q z u) P x

/-- Definitional unfolding of `Dynamics.switchingBracket₁`. -/
lemma switchingBracket₁_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H → ℝ → H) (P : H → H) :
    switchingBracket₁ Q P = fun x u ↦ VectorField.lieBracket ℝ (fun z ↦ Q z u) P x :=
  rfl

/-- Pointwise evaluation of `Dynamics.switchingBracket₁`. -/
@[simp, grind =]
lemma switchingBracket₁_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H → ℝ → H) (P : H → H) (x : H) (u : ℝ) :
    switchingBracket₁ Q P x u = VectorField.lieBracket ℝ (fun z ↦ Q z u) P x :=
  rfl

/-- The drift-iterated switching Lie bracket `[Q(·, u), [Q(·, u), P](·, u)](x)`. -/
noncomputable def switchingBracketQ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H → ℝ → H) (P : H → H) (x : H) (u : ℝ) : H :=
  VectorField.lieBracket ℝ (fun z ↦ Q z u) (fun z ↦ switchingBracket₁ Q P z u) x

/-- Definitional unfolding of `Dynamics.switchingBracketQ`. -/
lemma switchingBracketQ_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H → ℝ → H) (P : H → H) :
    switchingBracketQ Q P =
      fun x u ↦ VectorField.lieBracket ℝ (fun z ↦ Q z u) (fun z ↦ switchingBracket₁ Q P z u) x :=
  rfl

/-- Pointwise evaluation of `Dynamics.switchingBracketQ`. -/
@[simp, grind =]
lemma switchingBracketQ_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H → ℝ → H) (P : H → H) (x : H) (u : ℝ) :
    switchingBracketQ Q P x u =
      VectorField.lieBracket ℝ (fun z ↦ Q z u) (fun z ↦ switchingBracket₁ Q P z u) x :=
  rfl

/-- The control-iterated switching Lie bracket `[P, [Q(·, u), P](·, u)](x)`. -/
noncomputable def switchingBracketP {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H → ℝ → H) (P : H → H) (x : H) (u : ℝ) : H :=
  VectorField.lieBracket ℝ P (fun z ↦ switchingBracket₁ Q P z u) x

/-- Definitional unfolding of `Dynamics.switchingBracketP`. -/
lemma switchingBracketP_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H → ℝ → H) (P : H → H) :
    switchingBracketP Q P =
      fun x u ↦ VectorField.lieBracket ℝ P (fun z ↦ switchingBracket₁ Q P z u) x :=
  rfl

/-- Pointwise evaluation of `Dynamics.switchingBracketP`. -/
@[simp, grind =]
lemma switchingBracketP_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H → ℝ → H) (P : H → H) (x : H) (u : ℝ) :
    switchingBracketP Q P x u =
      VectorField.lieBracket ℝ P (fun z ↦ switchingBracket₁ Q P z u) x :=
  rfl

/-- **Parametric Lie-bracket adjoint differentiation identity.** Along a control-affine trajectory
`x' = Q(x, u) + π • P(x)` and adjoint equation `λ' = -D_x Q(x, u)^† λ - π • DP(x)^† λ` in a
complete real inner product space `H`, the time derivative of `t ↦ ⟨λ(t), G(x(t), u(t))⟩` equals
`⟨λ(t), [Q(·, u(t)), G(·, u(t))](x(t))⟩ + π * ⟨λ(t), [P, G(·, u(t))](x(t))⟩ +
u'(t) * ⟨λ(t), DG(0, 1)⟩`. -/
theorem hasDerivAt_inner_adjoint_param {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : H → ℝ → H} {P : H → H} {G : H → ℝ → H} {x lam : ℝ → H} {u : ℝ → ℝ}
    {t π u' : ℝ} {DG : (H × ℝ) →L[ℝ] H}
    (hx : HasDerivAt x (Q (x t) (u t) + π • P (x t)) t)
    (hlam : HasDerivAt lam
      (-((fderiv ℝ (fun z ↦ Q z (u t)) (x t)).adjoint (lam t)) -
        π • ((fderiv ℝ P (x t)).adjoint (lam t))) t)
    (hu : HasDerivAt u u' t)
    (hG : HasFDerivAt (Function.uncurry G) DG (x t, u t)) :
    HasDerivAt (fun s ↦ inner ℝ (lam s) (G (x s) (u s)))
      (inner ℝ (lam t) (VectorField.lieBracket ℝ (fun z ↦ Q z (u t)) (fun z ↦ G z (u t)) (x t)) +
        π * inner ℝ (lam t) (VectorField.lieBracket ℝ P (fun z ↦ G z (u t)) (x t)) +
        u' * inner ℝ (lam t) (DG (0, 1))) t := by
  have hGx : HasDerivAt (fun s ↦ G (x s) (u s))
      (DG (Q (x t) (u t) + π • P (x t), u')) t := by
    change HasDerivAt ((Function.uncurry G) ∘ fun s ↦ (x s, u s))
      (DG (Q (x t) (u t) + π • P (x t), u')) t
    exact hG.comp_hasDerivAt t (hx.prodMk hu)
  have hG_slice : fderiv ℝ (fun z ↦ G z (u t)) (x t) =
      DG.comp (ContinuousLinearMap.inl ℝ H ℝ) := by
    have hcomp : HasFDerivAt ((Function.uncurry G) ∘ fun z : H ↦ (z, u t))
        (DG.comp (ContinuousLinearMap.inl ℝ H ℝ)) (x t) :=
      hG.comp (x t) (hasFDerivAt_prodMk_left (x t) (u t))
    exact hcomp.fderiv
  have hDG_split : DG (Q (x t) (u t) + π • P (x t), u') =
      fderiv ℝ (fun z ↦ G z (u t)) (x t) (Q (x t) (u t)) +
        π • fderiv ℝ (fun z ↦ G z (u t)) (x t) (P (x t)) + u' • DG (0, 1) := by
    have hvec : (Q (x t) (u t) + π • P (x t), u') =
        (Q (x t) (u t), (0 : ℝ)) + π • (P (x t), (0 : ℝ)) + u' • ((0 : H), (1 : ℝ)) := by
      ext <;> simp [smul_eq_mul]
    rw [hvec, map_add, map_add, map_smul, map_smul, hG_slice]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hraw := hlam.inner ℝ hGx
  refine hraw.congr_deriv ?_
  rw [hDG_split, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_sub_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp only [VectorField.lieBracket, inner_sub_right]
  ring

/-- Control-parameter-free specialization of `Dynamics.hasDerivAt_inner_adjoint_param` for
autonomous vector fields `Q, P, G : H → H` with `G` differentiable at `x t`. -/
theorem hasDerivAt_inner_adjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q P G : H → H} {x lam : ℝ → H} {t π : ℝ}
    (hx : HasDerivAt x (Q (x t) + π • P (x t)) t)
    (hlam : HasDerivAt lam
      (-((fderiv ℝ Q (x t)).adjoint (lam t)) - π • ((fderiv ℝ P (x t)).adjoint (lam t))) t)
    (hG : DifferentiableAt ℝ G (x t)) :
    HasDerivAt (fun s ↦ inner ℝ (lam s) (G (x s)))
      (inner ℝ (lam t) (VectorField.lieBracket ℝ Q G (x t)) +
        π * inner ℝ (lam t) (VectorField.lieBracket ℝ P G (x t))) t := by
  have hG_prod : HasFDerivAt (Function.uncurry (fun z (_ : ℝ) ↦ G z))
      ((fderiv ℝ G (x t)).comp (ContinuousLinearMap.fst ℝ H ℝ)) (x t, (0 : ℝ)) :=
    hG.hasFDerivAt.comp (x t, (0 : ℝ)) hasFDerivAt_fst
  have h := hasDerivAt_inner_adjoint_param (Q := fun z _ ↦ Q z) (P := P)
    (G := fun z _ ↦ G z) (u := fun _ ↦ (0 : ℝ)) (u' := 0) hx hlam (hasDerivAt_const t 0) hG_prod
  simpa using h

/-- **First time derivative of the switching function.** Since `[P, P] = 0`, the singular control
`π` cancels identically and `(switchingFun P x lam)'(t) = ⟨λ(t), [Q(·, u(t)), P](x(t))⟩`. -/
theorem hasDerivAt_switchingFun {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : H → ℝ → H} {P : H → H} {x lam : ℝ → H} {u : ℝ → ℝ} {t π : ℝ}
    (hx : HasDerivAt x (Q (x t) (u t) + π • P (x t)) t)
    (hlam : HasDerivAt lam
      (-((fderiv ℝ (fun z ↦ Q z (u t)) (x t)).adjoint (lam t)) -
        π • ((fderiv ℝ P (x t)).adjoint (lam t))) t)
    (hP : DifferentiableAt ℝ P (x t)) :
    HasDerivAt (switchingFun P x lam) (inner ℝ (lam t) (switchingBracket₁ Q P (x t) (u t))) t := by
  have hP_prod : HasFDerivAt (Function.uncurry (fun z (_ : ℝ) ↦ P z))
      ((fderiv ℝ P (x t)).comp (ContinuousLinearMap.fst ℝ H ℝ)) (x t, u t) :=
    hP.hasFDerivAt.comp (x t, u t) hasFDerivAt_fst
  have h := hasDerivAt_inner_adjoint_param (Q := Q) (P := P) (G := fun z _ ↦ P z)
    (u := fun _ ↦ u t) (u' := 0) hx hlam (hasDerivAt_const t (u t)) hP_prod
  change HasDerivAt (fun s ↦ inner ℝ (lam s) (P (x s)))
    (inner ℝ (lam t) (VectorField.lieBracket ℝ (fun z ↦ Q z (u t)) P (x t))) t
  simpa [VectorField.lieBracket_self] using h

/-- **Second-order switching derivative identity.** Differentiating
`t ↦ ⟨λ(t), switchingBracket₁ Q P (x t) (u t)⟩` via `Dynamics.hasDerivAt_inner_adjoint_param`
yields `⟨λ(t), switchingBracketQ Q P (x t) (u t)⟩ +
π * ⟨λ(t), switchingBracketP Q P (x t) (u t)⟩ + u'(t) * ⟨λ(t), DA(0, 1)⟩`. -/
theorem hasDerivAt_switchingBracket₁ {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : H → ℝ → H} {P : H → H} {x lam : ℝ → H} {u : ℝ → ℝ}
    {t π u' : ℝ} {DA : (H × ℝ) →L[ℝ] H}
    (hx : HasDerivAt x (Q (x t) (u t) + π • P (x t)) t)
    (hlam : HasDerivAt lam
      (-((fderiv ℝ (fun z ↦ Q z (u t)) (x t)).adjoint (lam t)) -
        π • ((fderiv ℝ P (x t)).adjoint (lam t))) t)
    (hu : HasDerivAt u u' t)
    (hA : HasFDerivAt (Function.uncurry (switchingBracket₁ Q P)) DA (x t, u t)) :
    HasDerivAt (fun s ↦ inner ℝ (lam s) (switchingBracket₁ Q P (x s) (u s)))
      (inner ℝ (lam t) (switchingBracketQ Q P (x t) (u t)) +
        π * inner ℝ (lam t) (switchingBracketP Q P (x t) (u t)) +
        u' * inner ℝ (lam t) (DA (0, 1))) t :=
  hasDerivAt_inner_adjoint_param hx hlam hu hA

/-- **Singular control feedback formula.** When the second switching derivative vanishes at `t` and
the generalized Legendre–Clebsch denominator `⟨λ(t), switchingBracketP Q P (x t) (u t)⟩` is
nonzero, the singular control `π` is uniquely determined. -/
theorem singularControl_eq_of_switchingDeriv₂_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : H → ℝ → H} {P : H → H} {x lam : ℝ → H} {u : ℝ → ℝ}
    {t π u' : ℝ} {DA : (H × ℝ) →L[ℝ] H}
    (hx : HasDerivAt x (Q (x t) (u t) + π • P (x t)) t)
    (hlam : HasDerivAt lam
      (-((fderiv ℝ (fun z ↦ Q z (u t)) (x t)).adjoint (lam t)) -
        π • ((fderiv ℝ P (x t)).adjoint (lam t))) t)
    (hu : HasDerivAt u u' t)
    (hA : HasFDerivAt (Function.uncurry (switchingBracket₁ Q P)) DA (x t, u t))
    (hderiv₂ : HasDerivAt (fun s ↦ inner ℝ (lam s) (switchingBracket₁ Q P (x s) (u s))) 0 t)
    (hne : inner ℝ (lam t) (switchingBracketP Q P (x t) (u t)) ≠ 0) :
    π = -(inner ℝ (lam t) (switchingBracketQ Q P (x t) (u t)) +
        u' * inner ℝ (lam t) (DA (0, 1))) /
      inner ℝ (lam t) (switchingBracketP Q P (x t) (u t)) := by
  have h1 := hasDerivAt_switchingBracket₁ hx hlam hu hA
  have heq : inner ℝ (lam t) (switchingBracketQ Q P (x t) (u t)) +
      π * inner ℝ (lam t) (switchingBracketP Q P (x t) (u t)) +
      u' * inner ℝ (lam t) (DA (0, 1)) = 0 :=
    h1.unique hderiv₂
  exact eq_div_of_mul_eq hne (by linarith)

end SwitchingLieCalculus

/-! ### 2. Bang-singular affine interval minimization -/

section BangSingularBox

/-- Lower boundary saturation for affine minimization on `[uMin, uMax]`: if `0 < s`, then any
minimizer `u ∈ Icc uMin uMax` of `v ↦ c + s * v` satisfies `u = uMin`. -/
theorem isMinOn_affine_Icc_eq_left_of_pos {uMin uMax c s u : ℝ}
    (hu : u ∈ Icc uMin uMax) (hs : 0 < s)
    (hmin : IsMinOn (fun v ↦ c + s * v) (Icc uMin uMax) u) :
    u = uMin := by
  have hle : c + s * u ≤ c + s * uMin := hmin (left_mem_Icc.mpr (hu.1.trans hu.2))
  have hmul : s * u ≤ s * uMin := by linarith
  exact le_antisymm ((mul_le_mul_iff_right₀ hs).mp hmul) hu.1

/-- Upper boundary saturation for affine minimization on `[uMin, uMax]`: if `s < 0`, then any
minimizer `u ∈ Icc uMin uMax` of `v ↦ c + s * v` satisfies `u = uMax`. -/
theorem isMinOn_affine_Icc_eq_right_of_neg {uMin uMax c s u : ℝ}
    (hu : u ∈ Icc uMin uMax) (hs : s < 0)
    (hmin : IsMinOn (fun v ↦ c + s * v) (Icc uMin uMax) u) :
    u = uMax := by
  have hle : c + s * u ≤ c + s * uMax := hmin (right_mem_Icc.mpr (hu.1.trans hu.2))
  have hmul : -s * uMax ≤ -s * u := by linarith
  exact le_antisymm hu.2 ((mul_le_mul_iff_right₀ (neg_pos.mpr hs)).mp hmul)

/-- **Bang-singular classification on a nondegenerate box `[uMin, uMax]`.** For `u ∈ Icc uMin uMax`
with `uMin < uMax`, `u` minimizes `v ↦ c + s * v` on `Icc uMin uMax` if and only if either
`u = uMin` with `0 ≤ s`, `u = uMax` with `s ≤ 0`, or `u ∈ Ioo uMin uMax` with `s = 0`. -/
theorem isMinOn_affine_Icc_iff {uMin uMax c s u : ℝ}
    (hu : u ∈ Icc uMin uMax) (hlu : uMin < uMax) :
    IsMinOn (fun v ↦ c + s * v) (Icc uMin uMax) u ↔
      (u = uMin ∧ 0 ≤ s) ∨ (u = uMax ∧ s ≤ 0) ∨ (u ∈ Ioo uMin uMax ∧ s = 0) := by
  constructor
  · intro hmin
    have hleft : c + s * u ≤ c + s * uMin := hmin (left_mem_Icc.mpr hlu.le)
    have hright : c + s * u ≤ c + s * uMax := hmin (right_mem_Icc.mpr hlu.le)
    rcases eq_or_lt_of_le hu.1 with h_eq_min | hgt
    · left
      refine ⟨h_eq_min.symm, ?_⟩
      rw [← h_eq_min] at hright
      have hdiff : 0 ≤ s * (uMax - uMin) := by linarith
      exact nonneg_of_mul_nonneg_left hdiff (sub_pos.mpr hlu)
    · rcases eq_or_lt_of_le hu.2 with h_eq_max | hlt
      · right; left
        refine ⟨h_eq_max, ?_⟩
        rw [h_eq_max] at hleft
        have hdiff : 0 ≤ (-s) * (uMax - uMin) := by linarith
        exact neg_nonneg.mp (nonneg_of_mul_nonneg_left hdiff (sub_pos.mpr hlu))
      · right; right
        refine ⟨⟨hgt, hlt⟩, ?_⟩
        have hs_le : s ≤ 0 := by
          have hdiff : 0 ≤ (-s) * (u - uMin) := by linarith
          exact neg_nonneg.mp (nonneg_of_mul_nonneg_left hdiff (sub_pos.mpr hgt))
        have hs_ge : 0 ≤ s := by
          have hdiff : 0 ≤ s * (uMax - u) := by linarith
          exact nonneg_of_mul_nonneg_left hdiff (sub_pos.mpr hlt)
        exact le_antisymm hs_le hs_ge
  · rintro (⟨h_eq, hs⟩ | ⟨h_eq, hs⟩ | ⟨-, rfl⟩) v hv
    · change c + s * u ≤ c + s * v
      rw [h_eq]
      have hnonneg : 0 ≤ s * (v - uMin) := mul_nonneg hs (sub_nonneg.mpr hv.1)
      linarith
    · change c + s * u ≤ c + s * v
      rw [h_eq]
      have hnonneg : 0 ≤ (-s) * (uMax - v) := mul_nonneg (neg_nonneg.mpr hs) (sub_nonneg.mpr hv.2)
      linarith
    · change c + 0 * u ≤ c + 0 * v
      simp

end BangSingularBox

/-! ### 3. Autonomous Hamiltonian conservation -/

section AutonomousHamiltonian

/-- **Derivative of an autonomous Pontryagin Hamiltonian along an extremal.** If
`x'(t) = F(x(t), u(t))` and `λ'(t) = -D_x F(x(t), u(t))^† λ(t)` with `u'(t) = u'` and
`D(uncurry F)(x(t), u(t)) = DF`, then `(t ↦ ⟨λ(t), F(x(t), u(t))⟩)'(t) = u' * ⟨λ(t), DF(0, 1)⟩`.
-/
theorem hasDerivAt_hamiltonian_autonomous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ → H} {x lam : ℝ → H} {u : ℝ → ℝ} {t u' : ℝ} {DF : (H × ℝ) →L[ℝ] H}
    (hx : HasDerivAt x (F (x t) (u t)) t)
    (hlam : HasDerivAt lam (-((fderiv ℝ (fun z ↦ F z (u t)) (x t)).adjoint (lam t))) t)
    (hu : HasDerivAt u u' t)
    (hF : HasFDerivAt (Function.uncurry F) DF (x t, u t)) :
    HasDerivAt (fun s ↦ inner ℝ (lam s) (F (x s) (u s)))
      (u' * inner ℝ (lam t) (DF (0, 1))) t := by
  have hx' : HasDerivAt x (F (x t) (u t) + (0 : ℝ) • (0 : H)) t := by simpa using hx
  have hlam' : HasDerivAt lam
      (-((fderiv ℝ (fun z ↦ F z (u t)) (x t)).adjoint (lam t)) -
        (0 : ℝ) • ((fderiv ℝ (fun _ : H ↦ (0 : H)) (x t)).adjoint (lam t))) t := by
    simpa using hlam
  have h := hasDerivAt_inner_adjoint_param hx' hlam' hu hF
  simpa [VectorField.lieBracket_self] using h

/-- **Stationary autonomous Hamiltonian derivative.** When `u' * ⟨λ(t), DF(0, 1)⟩ = 0` (either on
a constant-control arc `u' = 0` or at an interior Hamiltonian stationary point `⟨λ, ∂_u F⟩ = 0`),
the autonomous Hamiltonian has zero time derivative at `t`. -/
theorem hasDerivAt_hamiltonian_autonomous_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ → H} {x lam : ℝ → H} {u : ℝ → ℝ} {t u' : ℝ} {DF : (H × ℝ) →L[ℝ] H}
    (hx : HasDerivAt x (F (x t) (u t)) t)
    (hlam : HasDerivAt lam (-((fderiv ℝ (fun z ↦ F z (u t)) (x t)).adjoint (lam t))) t)
    (hu : HasDerivAt u u' t)
    (hF : HasFDerivAt (Function.uncurry F) DF (x t, u t))
    (hzero : u' * inner ℝ (lam t) (DF (0, 1)) = 0) :
    HasDerivAt (fun s ↦ inner ℝ (lam s) (F (x s) (u s))) 0 t :=
  hzero ▸ hasDerivAt_hamiltonian_autonomous hx hlam hu hF

/-- **Piecewise-`C¹` constancy from vanishing derivative off a finite breakpoint set.** If
`f : ℝ → E` into a real Banach space is continuous on `[a, b]` and has derivative `0` at every
point of `(a, b) \ F` for a finite set `F`, then `f t = f a` for all `t ∈ [a, b]`. -/
theorem eqOn_const_of_hasDerivAt_zero_off_finset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} {F : Finset ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f 0 t) :
    ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  have hat : a ≤ t := ht.1
  have hcont_at : ContinuousOn f (uIcc a t) := by
    rw [uIcc_of_le hat]
    exact hcont.mono (Icc_subset_Icc_right ht.2)
  have hderiv_at : ∀ s ∈ Ioo (min a t) (max a t) \ (F : Set ℝ), HasDerivAt f 0 s := by
    rw [min_eq_left hat, max_eq_right hat]
    intro s hs
    exact hderiv s ⟨⟨hs.1.1, lt_of_lt_of_le hs.1.2 ht.2⟩, hs.2⟩
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (a := a) (b := t)
    hcont_at hderiv_at intervalIntegrable_const
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at hint
  exact hint

/-- Companion right-endpoint constancy under `Dynamics.eqOn_const_of_hasDerivAt_zero_off_finset`:
every `t ∈ [a, b]` satisfies `f t = f b`. -/
theorem eqOn_const_right_of_hasDerivAt_zero_off_finset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} {F : Finset ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f 0 t) :
    ∀ t ∈ Icc a b, f t = f b := by
  have hleft := eqOn_const_of_hasDerivAt_zero_off_finset hcont hderiv
  intro t ht
  have hb : f b = f a := hleft b (right_mem_Icc.mpr (ht.1.trans ht.2))
  exact (hleft t ht).trans hb.symm

end AutonomousHamiltonian

/-! ### 4. Planar Zermelo navigation identity -/

section ZermeloNavigation

/-- Zermelo's planar steering-angle rate `-w_{x,y} cos² χ + (w_{x,x} - w_{y,y}) sin χ cos χ +
w_{y,x} sin² χ` determined by the spatial Jacobian entries `(dwx_dx, dwx_dy, dwy_dx, dwy_dy)` of
the planar drift field and the heading angle `χ`. -/
noncomputable def zermeloAngleRate (dwx_dx dwx_dy dwy_dx dwy_dy χ : ℝ) : ℝ :=
  -dwx_dy * (Real.cos χ) ^ 2 + (dwx_dx - dwy_dy) * Real.sin χ * Real.cos χ +
    dwy_dx * (Real.sin χ) ^ 2

/-- Definitional unfolding of `Dynamics.zermeloAngleRate`. -/
lemma zermeloAngleRate_def (dwx_dx dwx_dy dwy_dx dwy_dy χ : ℝ) :
    zermeloAngleRate dwx_dx dwx_dy dwy_dx dwy_dy χ =
      -dwx_dy * (Real.cos χ) ^ 2 + (dwx_dx - dwy_dy) * Real.sin χ * Real.cos χ +
        dwy_dx * (Real.sin χ) ^ 2 :=
  rfl

/-- Pointwise evaluation of `Dynamics.zermeloAngleRate`. -/
@[simp, grind =]
lemma zermeloAngleRate_apply (dwx_dx dwx_dy dwy_dx dwy_dy χ : ℝ) :
    zermeloAngleRate dwx_dx dwx_dy dwy_dx dwy_dy χ =
      -dwx_dy * (Real.cos χ) ^ 2 + (dwx_dx - dwy_dy) * Real.sin χ * Real.cos χ +
        dwy_dx * (Real.sin χ) ^ 2 :=
  rfl

/-- **Planar Zermelo navigation identity.** Along a nonvanishing costate `(lam_x, lam_y)` solving
the planar adjoint ODEs and satisfying first-order control stationarity
`lam_x t * sin (χ t) = lam_y t * cos (χ t)` with zero switching-angle derivative at `t`, the
heading derivative `χ'` equals `Dynamics.zermeloAngleRate dwx_dx dwx_dy dwy_dx dwy_dy (χ t)`. -/
theorem zermelo_hasDerivAt_chi_of_adjoint
    {lam_x lam_y χ : ℝ → ℝ} {t χ' dwx_dx dwx_dy dwy_dx dwy_dy : ℝ}
    (hlam_x : HasDerivAt lam_x (-(lam_x t * dwx_dx + lam_y t * dwy_dx)) t)
    (hlam_y : HasDerivAt lam_y (-(lam_x t * dwx_dy + lam_y t * dwy_dy)) t)
    (hχ : HasDerivAt χ χ' t)
    (hswitch : HasDerivAt (fun s ↦ lam_y s * Real.cos (χ s) - lam_x s * Real.sin (χ s)) 0 t)
    (heq : lam_x t * Real.sin (χ t) = lam_y t * Real.cos (χ t))
    (hne : lam_x t ≠ 0 ∨ lam_y t ≠ 0) :
    χ' = zermeloAngleRate dwx_dx dwx_dy dwy_dx dwy_dy (χ t) := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (χ s)) (-Real.sin (χ t) * χ') t := by
    change HasDerivAt (Real.cos ∘ χ) (-Real.sin (χ t) * χ') t
    simpa [mul_comm] using (Real.hasDerivAt_cos (χ t)).comp t hχ
  have hsin : HasDerivAt (fun s ↦ Real.sin (χ s)) (Real.cos (χ t) * χ') t := by
    change HasDerivAt (Real.sin ∘ χ) (Real.cos (χ t) * χ') t
    simpa [mul_comm] using (Real.hasDerivAt_sin (χ t)).comp t hχ
  have hdiff := (hlam_y.mul hcos).sub (hlam_x.mul hsin)
  have hderiv_eq :
      (-(lam_x t * dwx_dy + lam_y t * dwy_dy)) * Real.cos (χ t) +
          lam_y t * (-Real.sin (χ t) * χ') -
        ((-(lam_x t * dwx_dx + lam_y t * dwy_dx)) * Real.sin (χ t) +
          lam_x t * (Real.cos (χ t) * χ')) = 0 :=
    hdiff.unique hswitch
  set r : ℝ := lam_x t * Real.cos (χ t) + lam_y t * Real.sin (χ t)
  have htrig := Real.cos_sq_add_sin_sq (χ t)
  have hlamx_r : lam_x t = r * Real.cos (χ t) := by
    calc
      lam_x t = lam_x t * ((Real.cos (χ t)) ^ 2 + (Real.sin (χ t)) ^ 2) := by
        rw [htrig, mul_one]
      _ = (lam_x t * Real.cos (χ t)) * Real.cos (χ t) +
          (lam_x t * Real.sin (χ t)) * Real.sin (χ t) := by ring
      _ = (lam_x t * Real.cos (χ t)) * Real.cos (χ t) +
          (lam_y t * Real.cos (χ t)) * Real.sin (χ t) := by rw [heq]
      _ = r * Real.cos (χ t) := by dsimp only [r]; ring
  have hlamy_r : lam_y t = r * Real.sin (χ t) := by
    calc
      lam_y t = lam_y t * ((Real.cos (χ t)) ^ 2 + (Real.sin (χ t)) ^ 2) := by
        rw [htrig, mul_one]
      _ = (lam_y t * Real.cos (χ t)) * Real.cos (χ t) +
          (lam_y t * Real.sin (χ t)) * Real.sin (χ t) := by ring
      _ = (lam_x t * Real.sin (χ t)) * Real.cos (χ t) +
          (lam_y t * Real.sin (χ t)) * Real.sin (χ t) := by rw [← heq]
      _ = r * Real.sin (χ t) := by dsimp only [r]; ring
  have hr0 : r ≠ 0 := by
    intro hr
    rcases hne with hx0 | hy0
    · exact hx0 (by rw [hlamx_r, hr, zero_mul])
    · exact hy0 (by rw [hlamy_r, hr, zero_mul])
  have hmul : r * χ' = r * zermeloAngleRate dwx_dx dwx_dy dwy_dx dwy_dy (χ t) := by
    have hcalc : r * χ' =
        (lam_x t * dwx_dx + lam_y t * dwy_dx) * Real.sin (χ t) -
          (lam_x t * dwx_dy + lam_y t * dwy_dy) * Real.cos (χ t) := by
      dsimp only [r]
      linarith
    rw [hcalc, hlamx_r, hlamy_r, zermeloAngleRate_apply]
    ring
  exact mul_left_cancel₀ hr0 hmul

/-- **Tangent-form Zermelo navigation law.** Away from vertical headings `cos (χ t) ≠ 0`, the
planar adjoint and stationarity hypotheses yield the Riccati-type tangent identity
`χ' * (1 + tan (χ t) ^ 2) = -dwx_dy + (dwx_dx - dwy_dy) * tan (χ t) + dwy_dx * tan (χ t) ^ 2`.
-/
theorem zermelo_tan_eq_of_adjoint
    {lam_x lam_y χ : ℝ → ℝ} {t χ' dwx_dx dwx_dy dwy_dx dwy_dy : ℝ}
    (hlam_x : HasDerivAt lam_x (-(lam_x t * dwx_dx + lam_y t * dwy_dx)) t)
    (hlam_y : HasDerivAt lam_y (-(lam_x t * dwx_dy + lam_y t * dwy_dy)) t)
    (hχ : HasDerivAt χ χ' t)
    (hswitch : HasDerivAt (fun s ↦ lam_y s * Real.cos (χ s) - lam_x s * Real.sin (χ s)) 0 t)
    (heq : lam_x t * Real.sin (χ t) = lam_y t * Real.cos (χ t))
    (hne : lam_x t ≠ 0 ∨ lam_y t ≠ 0)
    (hcos : Real.cos (χ t) ≠ 0) :
    χ' * (1 + (Real.tan (χ t)) ^ 2) =
      -dwx_dy + (dwx_dx - dwy_dy) * Real.tan (χ t) + dwy_dx * (Real.tan (χ t)) ^ 2 := by
  have hχ' := zermelo_hasDerivAt_chi_of_adjoint hlam_x hlam_y hχ hswitch heq hne
  rw [Real.tan_eq_sin_div_cos, hχ', zermeloAngleRate_apply]
  have hsq : Real.cos (χ t) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  field_simp [hcos, hsq]
  have htrig := Real.cos_sq_add_sin_sq (χ t)
  linear_combination
    (-dwx_dy * Real.cos (χ t) ^ 2 + (dwx_dx - dwy_dy) * Real.sin (χ t) * Real.cos (χ t) +
      dwy_dx * Real.sin (χ t) ^ 2) * htrig

/-- **Constant heading in spatially uniform drift fields.** If `χ` is continuous on `[a, b]` and
satisfies `HasDerivAt χ (zermeloAngleRate 0 0 0 0 (χ t)) t` on `(a, b)`, then `χ t = χ a` for all
`t ∈ [a, b]`. -/
theorem zermelo_const_of_zero_grad {χ : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn χ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt χ (zermeloAngleRate 0 0 0 0 (χ t)) t) :
    ∀ t ∈ Icc a b, χ t = χ a := by
  refine eqOn_const_of_hasDerivAt_zero_off_finset (F := ∅) hcont fun t ht ↦ ?_
  simpa [zermeloAngleRate] using hderiv t ht.1

end ZermeloNavigation

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuous Zermelo linear shear-wind witness.** For the shear drift `w_x(x, y) = y`,
`w_y(x, y) = 0` (`dwx_dx = 0, dwx_dy = 1, dwy_dx = 0, dwy_dy = 0`), the optimal heading
`χ t = Real.arctan (1 - t)` and adjoint trajectory `(lam_x t, lam_y t) = (1, 1 - t)` satisfy all
hypotheses of `Dynamics.zermelo_hasDerivAt_chi_of_adjoint` globally on `ℝ`, with
`HasDerivAt χ (-1 / 2) 0`, `zermeloAngleRate 0 1 0 0 (χ 0) = -1 / 2`, and `-1 / 2 ≠ 0`. -/
theorem witness_zermelo_shear_wind :
    let χ : ℝ → ℝ := fun t ↦ Real.arctan (1 - t)
    ∃ (lam_x lam_y : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt lam_x (-(lam_x t * 0 + lam_y t * 0)) t) ∧
      (∀ t : ℝ, HasDerivAt lam_y (-(lam_x t * 1 + lam_y t * 0)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ lam_y s * Real.cos (χ s) - lam_x s * Real.sin (χ s)) 0 t) ∧
      (∀ t : ℝ, lam_x t * Real.sin (χ t) = lam_y t * Real.cos (χ t)) ∧
      (∀ t : ℝ, lam_x t ≠ 0 ∨ lam_y t ≠ 0) ∧
      HasDerivAt χ (-1 / 2) 0 ∧
      zermeloAngleRate 0 1 0 0 (χ 0) = -1 / 2 ∧
      (-1 / 2 : ℝ) ≠ 0 := by
  let χ : ℝ → ℝ := fun t ↦ Real.arctan (1 - t)
  refine ⟨fun _ ↦ 1, fun t ↦ 1 - t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro t
    simpa using hasDerivAt_const t (1 : ℝ)
  · intro t
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact hsub.congr_deriv (by ring)
  · intro t
    have hzero : (fun s ↦ (1 - s) * Real.cos (χ s) - (1 : ℝ) * Real.sin (χ s)) = fun _ ↦ 0 := by
      ext s
      dsimp only [χ]
      rw [Real.cos_arctan, Real.sin_arctan]
      ring
    rw [hzero]
    exact hasDerivAt_const t 0
  · intro t
    dsimp only [χ]
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  · intro _
    exact Or.inl one_ne_zero
  · have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    have harctan : HasDerivAt (fun s : ℝ ↦ Real.arctan (1 - s))
        (1 / (1 + (1 - (0 : ℝ)) ^ 2) * (-1)) 0 :=
      (Real.hasDerivAt_arctan (1 - (0 : ℝ))).comp 0 hlin
    exact harctan.congr_deriv (by norm_num)
  · dsimp only [χ]
    rw [zermeloAngleRate_apply, Real.cos_arctan, Real.sin_arctan]
    norm_num

/-- **Non-vacuity and sharpness witness for singular bilinear control.** On
`EuclideanSpace ℝ (Fin 2)` with `Q z _ = WithLp.toLp 2 ![z 1 ^ 2, 0]` and
`P _ = WithLp.toLp 2 ![0, 1]`, `[Q, P](z) = !₂[-2 * z 1, 0]` is nonzero whenever `z 1 ≠ 0`,
`[[Q, P], P](z) = !₂[-2, 0]` is nonzero everywhere, `[P, P] = 0`, the singular denominator
`⟨λ, [[Q, P], P]⟩` is nonzero at `λ = !₂[1, 0]`, and at `λ = 0` the singular denominator vanishes
(sharpness of the non-degeneracy hypothesis in
`Dynamics.singularControl_eq_of_switchingDeriv₂_eq_zero`). -/
theorem witness_singular_control_bilinear :
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun z _ ↦ WithLp.toLp 2 ![z 1 ^ 2, 0]
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![0, 1]
    (∀ z : EuclideanSpace ℝ (Fin 2), VectorField.lieBracket ℝ P P z = 0) ∧
      (∀ (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ),
        switchingBracket₁ Q P z u = WithLp.toLp 2 ![-2 * z 1, 0] ∧
          switchingBracketQ Q P z u = 0 ∧
          switchingBracketP Q P z u = WithLp.toLp 2 ![-2, 0]) ∧
      (∀ (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ), z 1 ≠ 0 →
        switchingBracket₁ Q P z u ≠ 0) ∧
      (∀ (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ),
        inner ℝ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
            (switchingBracketP Q P z u) = -2 ∧
          inner ℝ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
            (switchingBracketP Q P z u) ≠ 0) ∧
      (∀ (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ),
        inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) (switchingBracketP Q P z u) = 0) := by
  intro Q P
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 1
  have hQ_eq : ∀ (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ), Q z u = (z 1 ^ 2) • e₀ := by
    intro z u
    ext i
    fin_cases i <;> simp [Q, e₀]
  have hfderiv_Q : ∀ (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ),
      fderiv ℝ (fun w ↦ Q w u) z = (2 * z 1) • (proj₁.smulRight e₀) := by
    intro z u
    have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Q w u) = fun w ↦ (proj₁ w) ^ 2 • e₀ := by
      ext w i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hQ_eq w u)
    have hpow : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (proj₁ w) ^ 2)
        ((2 * proj₁ z) • proj₁) z := by
      simpa using (proj₁.hasFDerivAt.pow 2).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_assoc])
    have hsmul := hpow.smul_const e₀
    rw [hfun, hsmul.fderiv]
    ext v i
    simp [proj₁, smul_eq_mul]
    ring
  have hfderiv_P : ∀ z : EuclideanSpace ℝ (Fin 2), fderiv ℝ P z = 0 := fun z ↦ by
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ e₁) z = 0
    simp
  have hB1 : ∀ (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ),
      switchingBracket₁ Q P z u = WithLp.toLp 2 ![-2 * z 1, 0] := by
    intro z u
    rw [switchingBracket₁_apply, VectorField.lieBracket, hfderiv_P, hfderiv_Q z u]
    simp only [zero_apply, zero_sub, smul_apply, ContinuousLinearMap.smulRight_apply]
    have hp1 : proj₁ (P z) = 1 := rfl
    rw [hp1, one_smul]
    ext i
    fin_cases i <;> simp [e₀]
  have hfderiv_B1 : ∀ (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ),
      fderiv ℝ (fun w ↦ switchingBracket₁ Q P w u) z = (-2 : ℝ) • (proj₁.smulRight e₀) := by
    intro z u
    have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ switchingBracket₁ Q P w u) =
        fun w ↦ (-2 * proj₁ w) • e₀ := by
      ext w i
      rw [hB1 w u]
      fin_cases i <;> simp [e₀, proj₁]
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (-2 * proj₁ w) • e₀)
        ((-2 : ℝ) • (proj₁.smulRight e₀)) z := by
      have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ -2 * proj₁ w)
          ((-2 : ℝ) • proj₁) z := proj₁.hasFDerivAt.const_mul (-2)
      have h2 := h1.smul_const e₀
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [smul_smul]
    rw [hfun, hlin.fderiv]
  have hBP : ∀ (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ),
      switchingBracketP Q P z u = WithLp.toLp 2 ![-2, 0] := by
    intro z u
    rw [switchingBracketP_apply, VectorField.lieBracket, hfderiv_B1, hfderiv_P]
    have hpP : proj₁ (P z) = 1 := rfl
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, hpP, one_smul, zero_apply, sub_zero]
    ext i
    fin_cases i <;> simp [e₀]
  refine ⟨fun z ↦ by simp, ?_, ?_, ?_, ?_⟩
  · intro z u
    refine ⟨hB1 z u, ?_, hBP z u⟩
    rw [switchingBracketQ_apply, VectorField.lieBracket, hfderiv_B1, hfderiv_Q z u, hB1]
    have hpQ : proj₁ (Q z u) = 0 := rfl
    have hpB : proj₁ (WithLp.toLp 2 ![-2 * z 1, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := rfl
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, hpQ, hpB, zero_smul, smul_zero,
      sub_zero]
  · intro z u hz1 h0
    rw [hB1] at h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [Matrix.cons_val_zero, PiLp.zero_apply] at hcoord
    exact hz1 (by linarith)
  · intro z u
    rw [hBP z u, EuclideanSpace.inner_eq_star_dotProduct]
    norm_num [dotProduct, Fin.sum_univ_two]
  · intro z u
    simp

end Witnesses

end Dynamics
