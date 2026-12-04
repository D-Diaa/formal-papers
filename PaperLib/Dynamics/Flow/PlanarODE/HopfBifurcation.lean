module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Dynamics.Flow.PlanarODE.BendixsonDulac
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Planar Hopf Bifurcation, First Focal Value, and Benchmark Normal Forms

This module formalizes local planar Hopf bifurcation theory on $\mathbb{R} \times \mathbb{R}$
under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.PlanarODE.hopfNormalNonlinear` (with `hopfNormalNonlinear_def` and
  `hopfNormalNonlinear_zero`): the canonical planar nonlinear remainder $(P, Q)$ in Hopf
  normal-form coordinates $z = p + u e_1 + v e_2$.
* `PaperLib.Dynamics.PlanarODE.firstFocalValue` (with `firstFocalValue_def`): the classical
  Guckenheimer–Holmes / Kuznetsov first focal value (first Lyapunov coefficient) computed from
  the second and third directional derivatives of $V$ along $e_1, e_2$.
* `PaperLib.Dynamics.PlanarODE.IsHopfPoint`,
  `PaperLib.Dynamics.PlanarODE.IsSupercriticalHopfPoint`, and
  `PaperLib.Dynamics.PlanarODE.IsVerticalHopfPoint` (with `_def` and `_iff` lemmas).

## Main results

* `PaperLib.Dynamics.PlanarODE.hopf_gx_ne_zero`, `PaperLib.Dynamics.PlanarODE.hopf_basis_fderiv`,
  and `PaperLib.Dynamics.PlanarODE.hasDerivAt_hopfCoords_iff`: reduction of $z' = V(z)$ to
  $u' = -\omega v + P(u, v)$ and $v' = \omega u + Q(u, v)$.
* `PaperLib.Dynamics.PlanarODE.firstFocalValue_eq_hopfNormalNonlinear` and
  `PaperLib.Dynamics.PlanarODE.firstFocalValue_eq_of_third_deriv_zero`: identification of the
  first focal value via normal-form partial derivatives and closed form when $D^3 V(p) = 0$.
* `PaperLib.Dynamics.PlanarODE.isHopfPoint_of_implicit_transversality`: derivation of
  `IsHopfPoint` from $C^3$ regularity, equilibrium, zero trace, positive determinant, and
  nonvanishing implicit trace derivative via
  `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`.
* Benchmark witnesses: `PaperLib.Dynamics.PlanarODE.supercriticalHopfNormalForm_firstFocalValue`,
  `PaperLib.Dynamics.PlanarODE.supercriticalHopfNormalForm_isSupercriticalHopfPoint`, and
  `PaperLib.Dynamics.PlanarODE.harmonicOscillator_linear_isVerticalHopfPoint`.

## References

* J. Guckenheimer, P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences 42, Springer, 1983,
  DOI: 10.1007/978-1-4612-1140-2.
* Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, Applied Mathematical Sciences 112,
  Springer, 2004, DOI: 10.1007/978-1-4757-3978-7.
* L. Perko, *Differential Equations and Dynamical Systems*, Texts in Applied Mathematics 7,
  Springer, 2001, DOI: 10.1007/978-1-4613-0003-8.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace PaperLib.Dynamics.PlanarODE

/-! ### 1. Hopf normal-form coordinates and the first focal value -/

section FocalValue

/-- Canonical planar nonlinear remainder $(P, Q)$ of a vector field $V \colon \mathbb{R}^2 \to
\mathbb{R}^2$ at $p$ in Hopf linear normal-form coordinates $z = p + u e_1 + v e_2$, where
$e_1 = (1, 0)$, $e_2 = (f_x / \omega, g_x / \omega)$, and
$\omega = \sqrt{f_x g_y - f_y g_x}$. -/
def hopfNormalNonlinear (V : ℝ × ℝ → ℝ × ℝ) (p q : ℝ × ℝ) : ℝ × ℝ :=
  let J := fderiv ℝ V p
  let fx := (J (1, 0)).1; let fy := (J (0, 1)).1
  let gx := (J (1, 0)).2; let gy := (J (0, 1)).2
  let ω := Real.sqrt (fx * gy - fy * gx)
  let d := q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • (fx / ω, gx / ω)
  let R := V (p + d) - V p - J d
  (R.1 - (fx / gx) * R.2, (ω / gx) * R.2)

/-- Definitional unfolding of `PaperLib.Dynamics.PlanarODE.hopfNormalNonlinear`. -/
theorem hopfNormalNonlinear_def (V : ℝ × ℝ → ℝ × ℝ) (p q : ℝ × ℝ) :
    hopfNormalNonlinear V p q =
      let J := fderiv ℝ V p
      let fx := (J (1, 0)).1; let fy := (J (0, 1)).1
      let gx := (J (1, 0)).2; let gy := (J (0, 1)).2
      let ω := Real.sqrt (fx * gy - fy * gx)
      let d := q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • (fx / ω, gx / ω)
      let R := V (p + d) - V p - J d
      (R.1 - (fx / gx) * R.2, (ω / gx) * R.2) := by rfl

/-- The canonical Hopf nonlinear remainder vanishes at the origin. -/
@[simp]
theorem hopfNormalNonlinear_zero (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    hopfNormalNonlinear V p (0, 0) = (0, 0) := by
  simp [hopfNormalNonlinear]

/-- The classical Guckenheimer–Holmes / Kuznetsov first focal value (first Lyapunov coefficient)
of a planar vector field $V$ at $p$, computed from the second and third directional derivatives of
$V$ along the Hopf basis vectors $e_1 = (1, 0)$ and $e_2 = (f_x / \omega, g_x / \omega)$. -/
def firstFocalValue (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  let J := fderiv ℝ V p
  let fx := (J (1, 0)).1; let fy := (J (0, 1)).1
  let gx := (J (1, 0)).2; let gy := (J (0, 1)).2
  let ω := Real.sqrt (fx * gy - fy * gx)
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (fx / ω, gx / ω)
  let L₁ : ℝ × ℝ → ℝ := fun w ↦ w.1 - (fx / gx) * w.2
  let L₂ : ℝ × ℝ → ℝ := fun w ↦ (ω / gx) * w.2
  let D₂ := iteratedFDeriv ℝ 2 V p
  let D₃ := iteratedFDeriv ℝ 3 V p
  let P_uu := L₁ (D₂ ![e₁, e₁]); let P_uv := L₁ (D₂ ![e₁, e₂]); let P_vv := L₁ (D₂ ![e₂, e₂])
  let Q_uu := L₂ (D₂ ![e₁, e₁]); let Q_uv := L₂ (D₂ ![e₁, e₂]); let Q_vv := L₂ (D₂ ![e₂, e₂])
  let P_uuu := L₁ (D₃ ![e₁, e₁, e₁]); let P_uvv := L₁ (D₃ ![e₁, e₂, e₂])
  let Q_uuv := L₂ (D₃ ![e₁, e₁, e₂]); let Q_vvv := L₂ (D₃ ![e₂, e₂, e₂])
  (1 / 16) * (P_uuu + P_uvv + Q_uuv + Q_vvv) +
    (1 / (16 * ω)) *
      (P_uv * (P_uu + P_vv) - Q_uv * (Q_uu + Q_vv) - P_uu * Q_uu + P_vv * Q_vv)

/-- Definitional unfolding of `PaperLib.Dynamics.PlanarODE.firstFocalValue`. -/
theorem firstFocalValue_def (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    firstFocalValue V p =
      let J := fderiv ℝ V p
      let fx := (J (1, 0)).1; let fy := (J (0, 1)).1
      let gx := (J (1, 0)).2; let gy := (J (0, 1)).2
      let ω := Real.sqrt (fx * gy - fy * gx)
      let e₁ : ℝ × ℝ := (1, 0)
      let e₂ : ℝ × ℝ := (fx / ω, gx / ω)
      let L₁ : ℝ × ℝ → ℝ := fun w ↦ w.1 - (fx / gx) * w.2
      let L₂ : ℝ × ℝ → ℝ := fun w ↦ (ω / gx) * w.2
      let D₂ := iteratedFDeriv ℝ 2 V p
      let D₃ := iteratedFDeriv ℝ 3 V p
      let P_uu := L₁ (D₂ ![e₁, e₁]); let P_uv := L₁ (D₂ ![e₁, e₂]); let P_vv := L₁ (D₂ ![e₂, e₂])
      let Q_uu := L₂ (D₂ ![e₁, e₁]); let Q_uv := L₂ (D₂ ![e₁, e₂]); let Q_vv := L₂ (D₂ ![e₂, e₂])
      let P_uuu := L₁ (D₃ ![e₁, e₁, e₁]); let P_uvv := L₁ (D₃ ![e₁, e₂, e₂])
      let Q_uuv := L₂ (D₃ ![e₁, e₁, e₂]); let Q_vvv := L₂ (D₃ ![e₂, e₂, e₂])
      (1 / 16) * (P_uuu + P_uvv + Q_uuv + Q_vvv) +
        (1 / (16 * ω)) *
          (P_uv * (P_uu + P_vv) - Q_uv * (Q_uu + Q_vv) - P_uu * Q_uu + P_vv * Q_vv) := by rfl

private lemma hopf_basis_decomp (J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (a b : ℝ) :
    J (a, b) = (a * (J (1, 0)).1 + b * (J (0, 1)).1,
      a * (J (1, 0)).2 + b * (J (0, 1)).2) := by
  have h : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  ext <;> simp

/-- Under zero trace and positive determinant at $p$, the off-diagonal entry $g_x$ is nonzero. -/
theorem hopf_gx_ne_zero {V : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (htr : (fderiv ℝ V p (1, 0)).1 + (fderiv ℝ V p (0, 1)).2 = 0)
    (hdet : 0 < (fderiv ℝ V p (1, 0)).1 * (fderiv ℝ V p (0, 1)).2 -
      (fderiv ℝ V p (0, 1)).1 * (fderiv ℝ V p (1, 0)).2) :
    (fderiv ℝ V p (1, 0)).2 ≠ 0 := by
  intro hgx
  have hgy : (fderiv ℝ V p (0, 1)).2 = -(fderiv ℝ V p (1, 0)).1 := by linarith
  rw [hgy, hgx] at hdet
  nlinarith [sq_nonneg (fderiv ℝ V p (1, 0)).1]

private noncomputable def hopfOmega (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt ((fderiv ℝ V p (1, 0)).1 * (fderiv ℝ V p (0, 1)).2 -
    (fderiv ℝ V p (0, 1)).1 * (fderiv ℝ V p (1, 0)).2)

private lemma hopf_omega_pos {V : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hdet : 0 < (fderiv ℝ V p (1, 0)).1 * (fderiv ℝ V p (0, 1)).2 -
      (fderiv ℝ V p (0, 1)).1 * (fderiv ℝ V p (1, 0)).2) :
    0 < hopfOmega V p :=
  Real.sqrt_pos.mpr hdet

/-- Under zero trace and positive determinant at $p$, the Hopf basis vectors $e_1 = (1, 0)$ and
$e_2 = (f_x / \omega, g_x / \omega)$ satisfy $J e_1 = \omega e_2$ and $J e_2 = -\omega e_1$. -/
theorem hopf_basis_fderiv {V : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (htr : (fderiv ℝ V p (1, 0)).1 + (fderiv ℝ V p (0, 1)).2 = 0)
    (hdet : 0 < (fderiv ℝ V p (1, 0)).1 * (fderiv ℝ V p (0, 1)).2 -
      (fderiv ℝ V p (0, 1)).1 * (fderiv ℝ V p (1, 0)).2) :
    let J := fderiv ℝ V p
    let fx := (J (1, 0)).1
    let gx := (J (1, 0)).2
    let ω := Real.sqrt (fx * (J (0, 1)).2 - (J (0, 1)).1 * gx)
    let e₁ : ℝ × ℝ := (1, 0)
    let e₂ : ℝ × ℝ := (fx / ω, gx / ω)
    J e₁ = ω • e₂ ∧ J e₂ = (-ω) • e₁ := by
  intro J fx gx ω e₁ e₂
  have hωpos : 0 < ω := Real.sqrt_pos.mpr hdet
  have hωne : ω ≠ 0 := hωpos.ne'
  have hωsq : ω ^ 2 = fx * (J (0, 1)).2 - (J (0, 1)).1 * gx := Real.sq_sqrt hdet.le
  have hgy : (J (0, 1)).2 = -fx := by linarith
  refine ⟨?_, ?_⟩
  · ext <;> simp [e₁, e₂, fx, gx, mul_div_cancel₀ _ hωne]
  · rw [hopf_basis_decomp J (fx / ω) (gx / ω)]
    ext
    · change fx / ω * fx + gx / ω * (J (0, 1)).1 = (-ω) * (1 : ℝ)
      have hsq' : fx * (-fx) - (J (0, 1)).1 * gx = ω ^ 2 := by rw [← hgy]; exact hωsq.symm
      field_simp [hωne]
      linarith
    · change fx / ω * gx + gx / ω * (J (0, 1)).2 = (-ω) * (0 : ℝ)
      rw [hgy]; ring

private noncomputable def hopfFwdCLM (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let J := fderiv ℝ V p
  let ω := hopfOmega V p
  (ContinuousLinearMap.fst ℝ ℝ ℝ + ((J (1, 0)).1 / ω) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (((J (1, 0)).2 / ω) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hopfFwdCLM_apply (V : ℝ × ℝ → ℝ × ℝ) (p q : ℝ × ℝ) :
    hopfFwdCLM V p q = q.1 • ((1 : ℝ), (0 : ℝ)) +
      q.2 • ((fderiv ℝ V p (1, 0)).1 / hopfOmega V p,
        (fderiv ℝ V p (1, 0)).2 / hopfOmega V p) := by
  ext <;> simp [hopfFwdCLM, mul_comm]

private noncomputable def hopfInvCLM (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let J := fderiv ℝ V p
  let gx := (J (1, 0)).2
  (ContinuousLinearMap.fst ℝ ℝ ℝ - ((J (1, 0)).1 / gx) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((hopfOmega V p / gx) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hopfInvCLM_apply (V : ℝ × ℝ → ℝ × ℝ) (p w : ℝ × ℝ) :
    hopfInvCLM V p w = (w.1 - ((fderiv ℝ V p (1, 0)).1 / (fderiv ℝ V p (1, 0)).2) * w.2,
      (hopfOmega V p / (fderiv ℝ V p (1, 0)).2) * w.2) := by
  ext <;> simp [hopfInvCLM]

private noncomputable def hopfCoordCLE (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ)
    (htr : (fderiv ℝ V p (1, 0)).1 + (fderiv ℝ V p (0, 1)).2 = 0)
    (hdet : 0 < (fderiv ℝ V p (1, 0)).1 * (fderiv ℝ V p (0, 1)).2 -
      (fderiv ℝ V p (0, 1)).1 * (fderiv ℝ V p (1, 0)).2) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let hgx : (fderiv ℝ V p (1, 0)).2 ≠ 0 := hopf_gx_ne_zero htr hdet
  let hω : hopfOmega V p ≠ 0 := (hopf_omega_pos hdet).ne'
  { toLinearEquiv :=
      { toFun := hopfFwdCLM V p
        invFun := hopfInvCLM V p
        map_add' := fun x y ↦ map_add (hopfFwdCLM V p) x y
        map_smul' := fun c x ↦ map_smul (hopfFwdCLM V p) c x
        left_inv := fun q ↦ by
          ext
          · simp only [hopfFwdCLM, hopfInvCLM]; simp
            field_simp [hgx, hω]; ring
          · simp only [hopfFwdCLM, hopfInvCLM]; simp
            field_simp [hgx, hω]
        right_inv := fun w ↦ by
          ext
          · simp only [hopfFwdCLM, hopfInvCLM]; simp
            field_simp [hgx, hω]; ring
          · simp only [hopfFwdCLM, hopfInvCLM]; simp
            field_simp [hgx, hω] }
    continuous_toFun := (hopfFwdCLM V p).continuous
    continuous_invFun := (hopfInvCLM V p).continuous }

/-- In the Hopf normal-form coordinates $z(t) = p + u(t) e_1 + v(t) e_2$ around an equilibrium
$V(p) = 0$ with zero trace and positive determinant, a trajectory solves $z' = V(z)$ if and only
if $(u, v)$ solves $u' = -\omega v + P(u, v)$ and $v' = \omega u + Q(u, v)$, where
$(P, Q) = \mathrm{hopfNormalNonlinear}\,V\,p$. -/
theorem hasDerivAt_hopfCoords_iff {V : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hp : V p = 0)
    (htr : (fderiv ℝ V p (1, 0)).1 + (fderiv ℝ V p (0, 1)).2 = 0)
    (hdet : 0 < (fderiv ℝ V p (1, 0)).1 * (fderiv ℝ V p (0, 1)).2 -
      (fderiv ℝ V p (0, 1)).1 * (fderiv ℝ V p (1, 0)).2)
    (u v : ℝ → ℝ) :
    let J := fderiv ℝ V p
    let fx := (J (1, 0)).1
    let gx := (J (1, 0)).2
    let ω := Real.sqrt (fx * (J (0, 1)).2 - (J (0, 1)).1 * gx)
    let e₁ : ℝ × ℝ := (1, 0)
    let e₂ : ℝ × ℝ := (fx / ω, gx / ω)
    let γ : ℝ → ℝ × ℝ := fun t ↦ p + u t • e₁ + v t • e₂
    (∀ t, HasDerivAt γ (V (γ t)) t) ↔
      (∀ t, HasDerivAt u (-ω * v t + (hopfNormalNonlinear V p (u t, v t)).1) t ∧
        HasDerivAt v (ω * u t + (hopfNormalNonlinear V p (u t, v t)).2) t) := by
  intro J fx gx ω e₁ e₂ γ
  let T := hopfCoordCLE V p htr hdet
  have hT_coe : (T : ℝ × ℝ → ℝ × ℝ) = hopfFwdCLM V p := rfl
  have hTsym_coe : (T.symm : ℝ × ℝ → ℝ × ℝ) = hopfInvCLM V p := rfl
  have hω_eq : hopfOmega V p = ω := rfl
  have hγ_eq (t : ℝ) : γ t = p + T (u t, v t) := by
    dsimp only [γ]; rw [hT_coe, hopfFwdCLM_apply, hω_eq]
    change p + u t • e₁ + v t • e₂ = p + (u t • e₁ + v t • e₂)
    abel
  have hT_inv_V (q : ℝ × ℝ) :
      T.symm (V (p + T q)) =
        (-ω * q.2 + (hopfNormalNonlinear V p q).1, ω * q.1 + (hopfNormalNonlinear V p q).2) := by
    obtain ⟨he₁, he₂⟩ := hopf_basis_fderiv htr hdet
    have hJ : J (T q) = (q.1 * ω) • e₂ + (q.2 * (-ω)) • e₁ := by
      rw [hT_coe, hopfFwdCLM_apply, hω_eq]
      change J (q.1 • e₁ + q.2 • e₂) = _
      rw [map_add, map_smul, map_smul, he₁, he₂, smul_smul, smul_smul]
    have hTinv_J : T.symm (J (T q)) = (-ω * q.2, ω * q.1) := by
      have hωne : ω ≠ 0 := (hopf_omega_pos hdet).ne'
      have hgx : gx ≠ 0 := hopf_gx_ne_zero htr hdet
      rw [hJ, hTsym_coe, hopfInvCLM_apply, hω_eq]
      change (((q.1 * ω) • e₂ + (q.2 * (-ω)) • e₁).1 -
          (fx / gx) * ((q.1 * ω) • e₂ + (q.2 * (-ω)) • e₁).2,
        (ω / gx) * ((q.1 * ω) • e₂ + (q.2 * (-ω)) • e₁).2) = (-ω * q.2, ω * q.1)
      dsimp only [e₁, e₂]
      clear_value fx gx ω
      ext <;> simp <;> field_simp [hωne, hgx]; ring
    have hnl : hopfNormalNonlinear V p q = T.symm (V (p + T q) - V p - J (T q)) := by
      rw [hopfNormalNonlinear_def, hTsym_coe, hopfInvCLM_apply, hT_coe, hopfFwdCLM_apply, hω_eq]
    rw [hnl, hp, sub_zero, map_sub, hTinv_J]
    ext <;> simp
  constructor
  · intro hγ t
    have hd : HasDerivAt (fun s ↦ T.symm (γ s - p)) (T.symm (V (γ t))) t :=
      T.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hγ t).sub_const p)
    have heq : (fun s ↦ T.symm (γ s - p)) = fun s ↦ (u s, v s) := by
      ext s <;> simp [hγ_eq s]
    rw [heq, hγ_eq t, hT_inv_V (u t, v t)] at hd
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd⟩
  · intro huv t
    have huv' : HasDerivAt (fun s ↦ (u s, v s))
        (-ω * v t + (hopfNormalNonlinear V p (u t, v t)).1,
          ω * u t + (hopfNormalNonlinear V p (u t, v t)).2) t :=
      (huv t).1.prodMk (huv t).2
    have hd : HasDerivAt (fun s ↦ p + T (u s, v s))
        (T (-ω * v t + (hopfNormalNonlinear V p (u t, v t)).1,
          ω * u t + (hopfNormalNonlinear V p (u t, v t)).2)) t := by
      simpa [Function.comp_def] using
        (T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t huv').const_add p
    rw [← hT_inv_V (u t, v t), T.apply_symm_apply] at hd
    have hγ_fun : γ = fun s ↦ p + T (u s, v s) := funext hγ_eq
    rwa [hγ_fun]

private lemma iteratedFDeriv_affine_eq_zero {n : ℕ} (hn : 2 ≤ n) (c : ℝ × ℝ)
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ) :
    iteratedFDeriv ℝ n (fun q : ℝ × ℝ ↦ c + L q) x = 0 := by
  have h1 : iteratedFDeriv ℝ n (fun _ : ℝ × ℝ ↦ c) x = 0 := by
    rw [iteratedFDeriv_const_of_ne (by omega) c]; rfl
  have h2 : iteratedFDeriv ℝ n (fun q : ℝ × ℝ ↦ L q) x = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine ContinuousMultilinearMap.ext fun v ↦ ?_
    rw [iteratedFDeriv_succ_apply_right]
    have hL : (fun y : ℝ × ℝ ↦ fderiv ℝ (fun q ↦ L q) y) = fun _ ↦ L :=
      funext fun y ↦ L.hasFDerivAt.fderiv
    rw [hL, iteratedFDeriv_const_of_ne (by omega) L]
    simp
  rw [show (fun q : ℝ × ℝ ↦ c + L q) = (fun _ ↦ c) + (fun q ↦ L q) from rfl,
    iteratedFDeriv_add (contDiff_const) (L.contDiff), Pi.add_apply, h1, h2, add_zero]

/-- When $V$ is $C^3$ at $p$ with zero trace and positive determinant, `firstFocalValue V p`
coincides with the classical formula computed from the second and third partial derivatives of
$(P, Q) = \mathrm{hopfNormalNonlinear}\,V\,p$ at $(0, 0)$. -/
theorem firstFocalValue_eq_hopfNormalNonlinear {V : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ 3 V p)
    (htr : (fderiv ℝ V p (1, 0)).1 + (fderiv ℝ V p (0, 1)).2 = 0)
    (hdet : 0 < (fderiv ℝ V p (1, 0)).1 * (fderiv ℝ V p (0, 1)).2 -
      (fderiv ℝ V p (0, 1)).1 * (fderiv ℝ V p (1, 0)).2) :
    let J := fderiv ℝ V p
    let ω := Real.sqrt ((J (1, 0)).1 * (J (0, 1)).2 - (J (0, 1)).1 * (J (1, 0)).2)
    let P : ℝ × ℝ → ℝ := fun q ↦ (hopfNormalNonlinear V p q).1
    let Q : ℝ × ℝ → ℝ := fun q ↦ (hopfNormalNonlinear V p q).2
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
    firstFocalValue V p =
      (1 / 16) * (P_uuu + P_uvv + Q_uuv + Q_vvv) +
        (1 / (16 * ω)) *
          (P_uv * (P_uu + P_vv) - Q_uv * (Q_uu + Q_vv) - P_uu * Q_uu + P_vv * Q_vv) := by
  intro J ω P Q u₀ v₀ P_uu P_uv P_vv Q_uu Q_uv Q_vv P_uuu P_uvv Q_uuv Q_vvv
  let T := hopfCoordCLE V p htr hdet
  have hT_coe : (T : ℝ × ℝ → ℝ × ℝ) = hopfFwdCLM V p := rfl
  have hTsym_coe : (T.symm : ℝ × ℝ → ℝ × ℝ) = hopfInvCLM V p := rfl
  have hnl_eq : hopfNormalNonlinear V p =
      (fun q ↦ T.symm (V (p + T q))) - (fun q ↦ T.symm (V p) + T.symm (J (T q))) := by
    ext1 q
    rw [Pi.sub_apply, hopfNormalNonlinear_def, hT_coe, hopfFwdCLM_apply]
    simp only [map_add, hTsym_coe, hopfInvCLM_apply]
    ext <;> simp [hopfOmega, J] <;> ring
  have hT0 : T (0, 0) = (0, 0) := T.map_zero
  have hV_shift : ContDiffAt ℝ 3 (fun x ↦ V (p + x)) (0, 0) := by
    have hp0 : p + (0, 0) = p := by ext <;> simp
    have hV0 : ContDiffAt ℝ 3 V (p + (0, 0)) := by rw [hp0]; exact hV
    exact hV0.comp (0, 0) (contDiffAt_const.add contDiffAt_id)
  have hV_comp : ContDiffAt ℝ 3 (fun q ↦ T.symm (V (p + T q))) (0, 0) := by
    have hV_T0 : ContDiffAt ℝ 3 (fun x ↦ V (p + x)) (T (0, 0)) := by rw [hT0]; exact hV_shift
    exact T.symm.contDiff.contDiffAt.comp (0, 0) (hV_T0.comp (0, 0) T.contDiff.contDiffAt)
  have haff : ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ T.symm (V p) + T.symm (J (T q))) (0, 0) :=
    (contDiffAt_const.add ((T.symm.toContinuousLinearMap.comp J).comp
      T.toContinuousLinearMap).contDiff.contDiffAt)
  have h_id_deriv {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) (m : Fin n → ℝ × ℝ) :
      iteratedFDeriv ℝ n (hopfNormalNonlinear V p) (0, 0) m =
        T.symm (iteratedFDeriv ℝ n V p (fun i ↦ T (m i))) := by
    rw [hnl_eq, iteratedFDeriv_sub_apply
      (hV_comp.of_le (by exact_mod_cast hn3)) (haff.of_le (by exact_mod_cast hn3))]
    have haff0 : iteratedFDeriv ℝ n
        (fun q : ℝ × ℝ ↦ T.symm (V p) + ((T.symm.toContinuousLinearMap.comp J).comp
          T.toContinuousLinearMap) q) (0, 0) = 0 :=
      iteratedFDeriv_affine_eq_zero hn2 _ _ _
    change (iteratedFDeriv ℝ n (fun q ↦ T.symm (V (p + T q))) (0, 0)) m -
        (iteratedFDeriv ℝ n (fun q : ℝ × ℝ ↦ T.symm (V p) +
          ((T.symm.toContinuousLinearMap.comp J).comp T.toContinuousLinearMap) q) (0, 0)) m = _
    rw [haff0, zero_apply, sub_zero]
    rw [show (fun q ↦ T.symm (V (p + T q))) = T.symm ∘ (fun x ↦ V (p + x)) ∘ T from rfl,
      ContinuousLinearEquiv.iteratedFDeriv_comp_left,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    apply congrArg T.symm
    have hr := (T : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)).iteratedFDeriv_comp_right
      (fun x ↦ V (p + x)) (0, 0) n
    rw [hr, hT0, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
    simp [iteratedFDeriv_comp_add_left]
  have hnl_cd : ContDiffAt ℝ 3 (hopfNormalNonlinear V p) (0, 0) := by
    rw [hnl_eq]; exact hV_comp.sub haff
  have hP {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) (m : Fin n → ℝ × ℝ) :
      iteratedFDeriv ℝ n P (0, 0) m =
        (T.symm (iteratedFDeriv ℝ n V p (fun i ↦ T (m i)))).1 := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left hnl_cd
      (i := n) (by exact_mod_cast hn3)
    change iteratedFDeriv ℝ n ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ hopfNormalNonlinear V p)
      (0, 0) m = _
    rw [h1, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ← h_id_deriv hn2 hn3 m]
    rfl
  have hQ {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) (m : Fin n → ℝ × ℝ) :
      iteratedFDeriv ℝ n Q (0, 0) m =
        (T.symm (iteratedFDeriv ℝ n V p (fun i ↦ T (m i)))).2 := by
    have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left hnl_cd
      (i := n) (by exact_mod_cast hn3)
    change iteratedFDeriv ℝ n ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ hopfNormalNonlinear V p)
      (0, 0) m = _
    rw [h1, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ← h_id_deriv hn2 hn3 m]
    rfl
  have hTu : T u₀ = ((1 : ℝ), (0 : ℝ)) := by
    rw [hT_coe, hopfFwdCLM_apply]; ext <;> simp [u₀]
  have hTv : T v₀ = ((J (1, 0)).1 / ω, (J (1, 0)).2 / ω) := by
    rw [hT_coe, hopfFwdCLM_apply]; ext <;> simp [v₀, ω, hopfOmega, J]
  have hL₁ (w : ℝ × ℝ) : (T.symm w).1 = w.1 - ((J (1, 0)).1 / (J (1, 0)).2) * w.2 := by
    rw [hTsym_coe, hopfInvCLM_apply]
  have hL₂ (w : ℝ × ℝ) : (T.symm w).2 = (ω / (J (1, 0)).2) * w.2 := by
    rw [hTsym_coe, hopfInvCLM_apply]; rfl
  have hPuu : P_uu =
      (T.symm (iteratedFDeriv ℝ 2 V p ![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))])).1 := by
    dsimp [P_uu]; rw [hP (by norm_num) (by norm_num)]
    congr 3; funext i; fin_cases i <;> simp [hTu]
  have hPuv : P_uv = (T.symm (iteratedFDeriv ℝ 2 V p ![((1 : ℝ), (0 : ℝ)),
      ((J (1, 0)).1 / ω, (J (1, 0)).2 / ω)])).1 := by
    dsimp [P_uv]; rw [hP (by norm_num) (by norm_num)]
    congr 3; funext i; fin_cases i <;> simp [hTu, hTv]
  have hPvv : P_vv = (T.symm (iteratedFDeriv ℝ 2 V p
      ![((J (1, 0)).1 / ω, (J (1, 0)).2 / ω), ((J (1, 0)).1 / ω, (J (1, 0)).2 / ω)])).1 := by
    dsimp [P_vv]; rw [hP (by norm_num) (by norm_num)]
    congr 3; funext i; fin_cases i <;> simp [hTv]
  have hQuu : Q_uu =
      (T.symm (iteratedFDeriv ℝ 2 V p ![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))])).2 := by
    dsimp [Q_uu]; rw [hQ (by norm_num) (by norm_num)]
    congr 3; funext i; fin_cases i <;> simp [hTu]
  have hQuv : Q_uv = (T.symm (iteratedFDeriv ℝ 2 V p ![((1 : ℝ), (0 : ℝ)),
      ((J (1, 0)).1 / ω, (J (1, 0)).2 / ω)])).2 := by
    dsimp [Q_uv]; rw [hQ (by norm_num) (by norm_num)]
    congr 3; funext i; fin_cases i <;> simp [hTu, hTv]
  have hQvv : Q_vv = (T.symm (iteratedFDeriv ℝ 2 V p
      ![((J (1, 0)).1 / ω, (J (1, 0)).2 / ω), ((J (1, 0)).1 / ω, (J (1, 0)).2 / ω)])).2 := by
    dsimp [Q_vv]; rw [hQ (by norm_num) (by norm_num)]
    congr 3; funext i; fin_cases i <;> simp [hTv]
  have hPuuu : P_uuu = (T.symm (iteratedFDeriv ℝ 3 V p
      ![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))])).1 := by
    dsimp [P_uuu]; rw [hP (by norm_num) (by norm_num)]
    congr 3; funext i; fin_cases i <;> simp [hTu]
  have hPuvv : P_uvv = (T.symm (iteratedFDeriv ℝ 3 V p
      ![((1 : ℝ), (0 : ℝ)), ((J (1, 0)).1 / ω, (J (1, 0)).2 / ω),
        ((J (1, 0)).1 / ω, (J (1, 0)).2 / ω)])).1 := by
    dsimp [P_uvv]; rw [hP (by norm_num) (by norm_num)]
    congr 3; funext i; fin_cases i <;> simp [hTu, hTv]
  have hQuuv : Q_uuv = (T.symm (iteratedFDeriv ℝ 3 V p
      ![((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)),
        ((J (1, 0)).1 / ω, (J (1, 0)).2 / ω)])).2 := by
    dsimp [Q_uuv]; rw [hQ (by norm_num) (by norm_num)]
    congr 3; funext i; fin_cases i <;> simp [hTu, hTv]
  have hQvvv : Q_vvv = (T.symm (iteratedFDeriv ℝ 3 V p
      ![((J (1, 0)).1 / ω, (J (1, 0)).2 / ω), ((J (1, 0)).1 / ω, (J (1, 0)).2 / ω),
        ((J (1, 0)).1 / ω, (J (1, 0)).2 / ω)])).2 := by
    dsimp [Q_vvv]; rw [hQ (by norm_num) (by norm_num)]
    congr 3; funext i; fin_cases i <;> simp [hTv]
  rw [firstFocalValue_def, hPuu, hPuv, hPvv, hQuu, hQuv, hQvv, hPuuu, hPuvv, hQuuv, hQvvv]
  simp_rw [hL₁, hL₂]
  rfl

/-- **First focal value for quadratic and vanishing-third-derivative systems:** when $V$ is $C^2$
at $p$ with vanishing third Fréchet derivative at $p$, zero trace $f_x + g_y = 0$, and positive
determinant $f_x g_y - f_y g_x > 0$, `firstFocalValue V p` is given explicitly in terms of
$f_x, g_x, \omega = \sqrt{f_x g_y - f_y g_x}$ and the second partial derivatives of $V_1, V_2$. -/
theorem firstFocalValue_eq_of_third_deriv_zero {V : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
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
    firstFocalValue V p = (1 / (16 * gx * ω ^ 4)) * (
      -s ^ 2 * g_xx * (f_xx + g_xy) +
      s * gx * (fx * (f_xx ^ 2 - f_xx * g_xy - f_xy * g_xx - g_xx * g_yy - 2 * g_xy ^ 2) +
        gx * (f_xx * f_xy - g_xy * g_yy)) +
      gx ^ 2 * (2 * fx ^ 2 * (f_xx * f_xy - g_xy * g_yy) +
        fx * gx * (f_xx * f_yy + 2 * f_xy ^ 2 + f_xy * g_yy + f_yy * g_xy - g_yy ^ 2) +
        gx ^ 2 * f_yy * (f_xy + g_yy))) := by
  intro J fx gx ω D₂ f_xx f_xy f_yy g_xx g_xy g_yy s
  have hgx : gx ≠ 0 := hopf_gx_ne_zero htr hdet
  have hω : ω ≠ 0 := (hopf_omega_pos hdet).ne'
  have hsymm : D₂ ![(0, 1), (1, 0)] = D₂ ![(1, 0), (0, 1)] :=
    (hV.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  have he₂ : (fx / ω, gx / ω) = (fx / ω) • ((1 : ℝ), (0 : ℝ)) +
      (gx / ω) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hupd1 (v x : ℝ × ℝ) : Function.update ![v, (0, 0)] 1 x = ![v, x] := by
    funext i; fin_cases i <;> rfl
  have h_right (v : ℝ × ℝ) : D₂ ![v, (fx / ω, gx / ω)] =
      (fx / ω) • D₂ ![v, (1, 0)] + (gx / ω) • D₂ ![v, (0, 1)] := by
    rw [he₂, ← hupd1, D₂.map_update_add, D₂.map_update_smul, D₂.map_update_smul, hupd1, hupd1]
  have hupd0 (w x : ℝ × ℝ) : Function.update ![(0, 0), w] 0 x = ![x, w] := by
    funext i; fin_cases i <;> rfl
  have h_left (w : ℝ × ℝ) : D₂ ![(fx / ω, gx / ω), w] =
      (fx / ω) • D₂ ![(1, 0), w] + (gx / ω) • D₂ ![(0, 1), w] := by
    rw [he₂, ← hupd0, D₂.map_update_add, D₂.map_update_smul, D₂.map_update_smul, hupd0, hupd0]
  have h12 : D₂ ![(1, 0), (fx / ω, gx / ω)] =
      (fx / ω) • D₂ ![(1, 0), (1, 0)] + (gx / ω) • D₂ ![(1, 0), (0, 1)] :=
    h_right (1, 0)
  have h22 : D₂ ![(fx / ω, gx / ω), (fx / ω, gx / ω)] =
      (fx / ω) ^ 2 • D₂ ![(1, 0), (1, 0)] +
      (2 * (fx / ω) * (gx / ω)) • D₂ ![(1, 0), (0, 1)] +
      (gx / ω) ^ 2 • D₂ ![(0, 1), (0, 1)] := by
    rw [h_left, h12, h_right, hsymm]
    ext <;> simp <;> ring
  let L₁ : ℝ × ℝ → ℝ := fun w ↦ w.1 - (fx / gx) * w.2
  let L₂ : ℝ × ℝ → ℝ := fun w ↦ (ω / gx) * w.2
  have hfv : firstFocalValue V p =
      (1 / (16 * ω)) *
        (L₁ (D₂ ![(1, 0), (fx / ω, gx / ω)]) *
            (L₁ (D₂ ![(1, 0), (1, 0)]) + L₁ (D₂ ![(fx / ω, gx / ω), (fx / ω, gx / ω)])) -
          L₂ (D₂ ![(1, 0), (fx / ω, gx / ω)]) *
            (L₂ (D₂ ![(1, 0), (1, 0)]) + L₂ (D₂ ![(fx / ω, gx / ω), (fx / ω, gx / ω)])) -
          L₁ (D₂ ![(1, 0), (1, 0)]) * L₂ (D₂ ![(1, 0), (1, 0)]) +
          L₁ (D₂ ![(fx / ω, gx / ω), (fx / ω, gx / ω)]) *
            L₂ (D₂ ![(fx / ω, gx / ω), (fx / ω, gx / ω)])) := by
    rw [firstFocalValue_def]
    change (1 / 16) * (L₁ (iteratedFDeriv ℝ 3 V p _) + L₁ (iteratedFDeriv ℝ 3 V p _) +
      L₂ (iteratedFDeriv ℝ 3 V p _) + L₂ (iteratedFDeriv ℝ 3 V p _)) + _ = _
    rw [hD3]
    simp only [L₁, L₂, zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, add_zero,
      zero_add]
    rfl
  rw [hfv, h12, h22]
  dsimp only [L₁, L₂, s]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  change (1 / (16 * ω)) *
      ((fx / ω * f_xx + gx / ω * f_xy - fx / gx * (fx / ω * g_xx + gx / ω * g_xy)) *
          ((f_xx - fx / gx * g_xx) +
            ((fx / ω) ^ 2 * f_xx + 2 * (fx / ω) * (gx / ω) * f_xy + (gx / ω) ^ 2 * f_yy -
              fx / gx *
                ((fx / ω) ^ 2 * g_xx + 2 * (fx / ω) * (gx / ω) * g_xy + (gx / ω) ^ 2 * g_yy))) -
        (ω / gx * (fx / ω * g_xx + gx / ω * g_xy)) *
          (ω / gx * g_xx +
            ω / gx *
              ((fx / ω) ^ 2 * g_xx + 2 * (fx / ω) * (gx / ω) * g_xy + (gx / ω) ^ 2 * g_yy)) -
        (f_xx - fx / gx * g_xx) * (ω / gx * g_xx) +
        ((fx / ω) ^ 2 * f_xx + 2 * (fx / ω) * (gx / ω) * f_xy + (gx / ω) ^ 2 * f_yy -
            fx / gx *
              ((fx / ω) ^ 2 * g_xx + 2 * (fx / ω) * (gx / ω) * g_xy + (gx / ω) ^ 2 * g_yy)) *
          (ω / gx *
            ((fx / ω) ^ 2 * g_xx + 2 * (fx / ω) * (gx / ω) * g_xy + (gx / ω) ^ 2 * g_yy))) = _
  clear_value fx gx ω f_xx f_xy f_yy g_xx g_xy g_yy
  field_simp [hgx, hω]
  ring

end FocalValue

/-! ### 2. Hopf bifurcation predicates and implicit-function transversality -/

section HopfPredicates

/-- A $1$-parameter family of planar vector fields $V(\mu, x)$ undergoes a **Hopf bifurcation
point** at $(\mu_0, x_0)$ if $V$ is $C^3$ on an open neighborhood of $(\mu_0, x_0)$,
$V(\mu_0, x_0) = 0$, the linearization $\mathrm{d}_x V(\mu_0, x_0)$ has zero trace and strictly
positive determinant (a complex conjugate pair $\pm i\omega$ with $\omega > 0$), and the
equilibrium branch $\gamma(\mu)$ satisfies the transversality condition
$\frac{d}{d\mu}\big|_{\mu=\mu_0} \mathrm{tr}\,\mathrm{d}_x V(\mu, \gamma(\mu)) \ne 0$. -/
def IsHopfPoint (V : ℝ → ℝ × ℝ → ℝ × ℝ) (μ₀ : ℝ) (x₀ : ℝ × ℝ) : Prop :=
  (∃ S, IsOpen S ∧ (μ₀, x₀) ∈ S ∧ ContDiffOn ℝ 3 (Function.uncurry V) S) ∧
    V μ₀ x₀ = 0 ∧
    (fderiv ℝ (V μ₀) x₀ (1, 0)).1 + (fderiv ℝ (V μ₀) x₀ (0, 1)).2 = 0 ∧
    0 < (fderiv ℝ (V μ₀) x₀ (1, 0)).1 * (fderiv ℝ (V μ₀) x₀ (0, 1)).2 -
      (fderiv ℝ (V μ₀) x₀ (0, 1)).1 * (fderiv ℝ (V μ₀) x₀ (1, 0)).2 ∧
    (∃ γ : ℝ → ℝ × ℝ, DifferentiableAt ℝ γ μ₀ ∧ γ μ₀ = x₀ ∧
      (∀ᶠ μ in 𝓝 μ₀, V μ (γ μ) = 0) ∧
      deriv (fun μ ↦ (fderiv ℝ (V μ) (γ μ) (1, 0)).1 +
        (fderiv ℝ (V μ) (γ μ) (0, 1)).2) μ₀ ≠ 0)

/-- Definitional unfolding of `PaperLib.Dynamics.PlanarODE.IsHopfPoint`. -/
theorem isHopfPoint_def (V : ℝ → ℝ × ℝ → ℝ × ℝ) (μ₀ : ℝ) (x₀ : ℝ × ℝ) :
    IsHopfPoint V μ₀ x₀ =
      ((∃ S, IsOpen S ∧ (μ₀, x₀) ∈ S ∧ ContDiffOn ℝ 3 (Function.uncurry V) S) ∧
        V μ₀ x₀ = 0 ∧
        (fderiv ℝ (V μ₀) x₀ (1, 0)).1 + (fderiv ℝ (V μ₀) x₀ (0, 1)).2 = 0 ∧
        0 < (fderiv ℝ (V μ₀) x₀ (1, 0)).1 * (fderiv ℝ (V μ₀) x₀ (0, 1)).2 -
          (fderiv ℝ (V μ₀) x₀ (0, 1)).1 * (fderiv ℝ (V μ₀) x₀ (1, 0)).2 ∧
        (∃ γ : ℝ → ℝ × ℝ, DifferentiableAt ℝ γ μ₀ ∧ γ μ₀ = x₀ ∧
          (∀ᶠ μ in 𝓝 μ₀, V μ (γ μ) = 0) ∧
          deriv (fun μ ↦ (fderiv ℝ (V μ) (γ μ) (1, 0)).1 +
            (fderiv ℝ (V μ) (γ μ) (0, 1)).2) μ₀ ≠ 0)) := by rfl

/-- Equivalence characterization of `PaperLib.Dynamics.PlanarODE.IsHopfPoint`. -/
@[grind =]
theorem isHopfPoint_iff {V : ℝ → ℝ × ℝ → ℝ × ℝ} {μ₀ : ℝ} {x₀ : ℝ × ℝ} :
    IsHopfPoint V μ₀ x₀ ↔
      (∃ S, IsOpen S ∧ (μ₀, x₀) ∈ S ∧ ContDiffOn ℝ 3 (Function.uncurry V) S) ∧
        V μ₀ x₀ = 0 ∧
        (fderiv ℝ (V μ₀) x₀ (1, 0)).1 + (fderiv ℝ (V μ₀) x₀ (0, 1)).2 = 0 ∧
        0 < (fderiv ℝ (V μ₀) x₀ (1, 0)).1 * (fderiv ℝ (V μ₀) x₀ (0, 1)).2 -
          (fderiv ℝ (V μ₀) x₀ (0, 1)).1 * (fderiv ℝ (V μ₀) x₀ (1, 0)).2 ∧
        (∃ γ : ℝ → ℝ × ℝ, DifferentiableAt ℝ γ μ₀ ∧ γ μ₀ = x₀ ∧
          (∀ᶠ μ in 𝓝 μ₀, V μ (γ μ) = 0) ∧
          deriv (fun μ ↦ (fderiv ℝ (V μ) (γ μ) (1, 0)).1 +
            (fderiv ℝ (V μ) (γ μ) (0, 1)).2) μ₀ ≠ 0) := by rfl

/-- A Hopf bifurcation point $(\mu_0, x_0)$ is **supercritical** if its first focal value is
strictly negative: $\ell_1(V_{\mu_0}, x_0) < 0$. -/
def IsSupercriticalHopfPoint (V : ℝ → ℝ × ℝ → ℝ × ℝ) (μ₀ : ℝ) (x₀ : ℝ × ℝ) : Prop :=
  IsHopfPoint V μ₀ x₀ ∧ firstFocalValue (V μ₀) x₀ < 0

/-- Definitional unfolding of `PaperLib.Dynamics.PlanarODE.IsSupercriticalHopfPoint`. -/
theorem isSupercriticalHopfPoint_def (V : ℝ → ℝ × ℝ → ℝ × ℝ) (μ₀ : ℝ) (x₀ : ℝ × ℝ) :
    IsSupercriticalHopfPoint V μ₀ x₀ =
      (IsHopfPoint V μ₀ x₀ ∧ firstFocalValue (V μ₀) x₀ < 0) := by rfl

/-- Equivalence characterization of `PaperLib.Dynamics.PlanarODE.IsSupercriticalHopfPoint`. -/
@[grind =]
theorem isSupercriticalHopfPoint_iff {V : ℝ → ℝ × ℝ → ℝ × ℝ} {μ₀ : ℝ} {x₀ : ℝ × ℝ} :
    IsSupercriticalHopfPoint V μ₀ x₀ ↔
      IsHopfPoint V μ₀ x₀ ∧ firstFocalValue (V μ₀) x₀ < 0 := by rfl

/-- A Hopf bifurcation point $(\mu_0, x_0)$ is **vertical** (degenerate center) if at
$\mu = \mu_0$ every point in a punctured neighborhood of $x_0$ lies on a nonconstant periodic
orbit in that neighborhood, while for nearby $\mu \ne \mu_0$ no nonconstant periodic orbit
remains in a neighborhood of $x_0$. -/
def IsVerticalHopfPoint (V : ℝ → ℝ × ℝ → ℝ × ℝ) (μ₀ : ℝ) (x₀ : ℝ × ℝ) : Prop :=
  IsHopfPoint V μ₀ x₀ ∧
    (∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ y ∈ U, y ≠ x₀ →
      ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
        (¬ ∃ c, ∀ t, γ t = c) ∧ γ 0 = y ∧ (∀ t, γ t ∈ U) ∧
        (∀ t, HasDerivAt γ (V μ₀ (γ t)) t)) ∧
    (∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∃ δ > 0, ∀ μ, |μ - μ₀| < δ → μ ≠ μ₀ →
      ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
        (¬ ∃ c, ∀ t, γ t = c) ∧ (∀ t, γ t ∈ U) ∧
        (∀ t, HasDerivAt γ (V μ (γ t)) t))

/-- Definitional unfolding of `PaperLib.Dynamics.PlanarODE.IsVerticalHopfPoint`. -/
theorem isVerticalHopfPoint_def (V : ℝ → ℝ × ℝ → ℝ × ℝ) (μ₀ : ℝ) (x₀ : ℝ × ℝ) :
    IsVerticalHopfPoint V μ₀ x₀ =
      (IsHopfPoint V μ₀ x₀ ∧
        (∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ y ∈ U, y ≠ x₀ →
          ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
            (¬ ∃ c, ∀ t, γ t = c) ∧ γ 0 = y ∧ (∀ t, γ t ∈ U) ∧
            (∀ t, HasDerivAt γ (V μ₀ (γ t)) t)) ∧
        (∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∃ δ > 0, ∀ μ, |μ - μ₀| < δ → μ ≠ μ₀ →
          ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
            (¬ ∃ c, ∀ t, γ t = c) ∧ (∀ t, γ t ∈ U) ∧
            (∀ t, HasDerivAt γ (V μ (γ t)) t))) := by rfl

/-- Equivalence characterization of `PaperLib.Dynamics.PlanarODE.IsVerticalHopfPoint`. -/
@[grind =]
theorem isVerticalHopfPoint_iff {V : ℝ → ℝ × ℝ → ℝ × ℝ} {μ₀ : ℝ} {x₀ : ℝ × ℝ} :
    IsVerticalHopfPoint V μ₀ x₀ ↔
      IsHopfPoint V μ₀ x₀ ∧
        (∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ y ∈ U, y ≠ x₀ →
          ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
            (¬ ∃ c, ∀ t, γ t = c) ∧ γ 0 = y ∧ (∀ t, γ t ∈ U) ∧
            (∀ t, HasDerivAt γ (V μ₀ (γ t)) t)) ∧
        (∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∃ δ > 0, ∀ μ, |μ - μ₀| < δ → μ ≠ μ₀ →
          ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
            (¬ ∃ c, ∀ t, γ t = c) ∧ (∀ t, γ t ∈ U) ∧
            (∀ t, HasDerivAt γ (V μ (γ t)) t)) := by rfl

/-- **Implicit-function Hopf transversality criterion:** if $V$ is $C^3$ on an open neighborhood
$S$ of $(\mu_0, x_0)$ with $V(\mu_0, x_0) = 0$, $\mathrm{tr}\,J = 0$, $\det J > 0$ (where
$J = \mathrm{d}_x V(\mu_0, x_0)$), and the implicit trace derivative
$\partial_\mu \mathrm{tr} - (\mathrm{d}_x \mathrm{tr})(J^{-1} \partial_\mu V)$ is nonzero at
$(\mu_0, x_0)$, then $(\mu_0, x_0)$ is a Hopf bifurcation point of $V$ (constructing the $C^3$
equilibrium curve via `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`). -/
theorem isHopfPoint_of_implicit_transversality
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
          Jinv_vμ ≠ 0) :
    IsHopfPoint V μ₀ x₀ := by
  let f := Function.uncurry V
  let J := fderiv ℝ (V μ₀) x₀
  let fx := (J (1, 0)).1; let fy := (J (0, 1)).1
  let gx := (J (1, 0)).2; let gy := (J (0, 1)).2
  let Δ := fx * gy - fy * gx
  have hΔ : Δ ≠ 0 := hdet.ne'
  have hfc : ContDiffAt ℝ 3 f (μ₀, x₀) := hV.contDiffAt (hS.mem_nhds hmem)
  have hJ_eq : fderiv ℝ f (μ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = J := by
    have hcomp : HasFDerivAt (fun x ↦ f (μ₀, x))
        (fderiv ℝ f (μ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) x₀ :=
      (hfc.differentiableAt (by norm_num)).hasFDerivAt.comp x₀
        ((hasFDerivAt_const μ₀ x₀).prodMk (hasFDerivAt_id x₀))
    exact hcomp.fderiv.symm
  let JinvL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (((gy / Δ) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
      ((fy / Δ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (((-gx / Δ) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((fx / Δ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hJinvL_apply (w : ℝ × ℝ) :
      JinvL w = ((gy * w.1 - fy * w.2) / Δ, (-gx * w.1 + fx * w.2) / Δ) := by
    ext <;> simp [JinvL] <;> ring
  let eJ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearEquiv :=
        { toFun := J
          invFun := JinvL
          map_add' := fun a b ↦ map_add J a b
          map_smul' := fun c a ↦ map_smul J c a
          left_inv := fun v ↦ by
            rw [hopf_basis_decomp J v.1 v.2, hJinvL_apply]
            have hΔ0 : Δ = fx * gy - fy * gx := rfl
            dsimp only [fx, fy, gx, gy] at hΔ0 ⊢
            clear_value Δ
            ext <;> field_simp [hΔ] <;> rw [hΔ0] <;> ring
          right_inv := fun w ↦ by
            rw [hJinvL_apply, hopf_basis_decomp J]
            have hΔ0 : Δ = fx * gy - fy * gx := rfl
            dsimp only [fx, fy, gx, gy] at hΔ0 ⊢
            clear_value Δ
            ext <;> field_simp [hΔ] <;> rw [hΔ0] <;> ring }
      continuous_toFun := J.continuous
      continuous_invFun := JinvL.continuous }
  have hi : (fderiv ℝ f (μ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible :=
    ⟨eJ, by rw [hJ_eq]; rfl⟩
  obtain ⟨U, hU, hμ₀U, hγ_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hV hS hmem (by norm_num) hi
  let γ : ℝ → ℝ × ℝ := hfc.implicitFunction (by norm_num) hi
  refine ⟨⟨S, hS, hmem, hV⟩, hzero, htr, hdet, γ, ?_, ?_, ?_, ?_⟩
  · exact (hγ_cd.contDiffAt (hU.mem_nhds hμ₀U)).differentiableAt (by norm_num)
  · exact hfc.implicitFunction_apply_self (by norm_num) hi
  · filter_upwards [hfc.eventually_apply_implicitFunction (by norm_num) hi] with μ hμ
    change f (μ, γ μ) = f (μ₀, x₀) at hμ
    simpa [f, hzero] using hμ
  · have hstrict := hfc.hasStrictFDerivAt_implicitFunction (by norm_num) hi
    have hγ_deriv : HasDerivAt γ
        (-((fderiv ℝ f (μ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).inverse
          (fderiv ℝ f (μ₀, x₀) ((1 : ℝ), (0 : ℝ × ℝ))))) μ₀ := by
      have h1 := hstrict.hasFDerivAt.hasDerivAt
      simpa using h1
    have hinv_eq :
        (fderiv ℝ f (μ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).inverse = JinvL := by
      have heJ : (eJ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = J := rfl
      rw [hJ_eq, ← heJ, ContinuousLinearMap.inverse_equiv]
      rfl
    have hvμ : fderiv ℝ f (μ₀, x₀) ((1 : ℝ), (0 : ℝ × ℝ)) = deriv (fun μ ↦ V μ x₀) μ₀ := by
      have hsub : HasDerivAt (fun μ : ℝ ↦ (μ, x₀)) ((1 : ℝ), (0 : ℝ × ℝ)) μ₀ :=
        (hasDerivAt_id μ₀).prodMk (hasDerivAt_const μ₀ x₀)
      have hd : HasDerivAt (fun μ ↦ f (μ, x₀))
          (fderiv ℝ f (μ₀, x₀) ((1 : ℝ), (0 : ℝ × ℝ))) μ₀ := by
        simpa [Function.comp_def] using
          (hfc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt μ₀ hsub
      exact hd.deriv.symm
    let vμ := deriv (fun μ ↦ V μ x₀) μ₀
    let Jinv_vμ : ℝ × ℝ := ((gy * vμ.1 - fy * vμ.2) / Δ, (-gx * vμ.1 + fx * vμ.2) / Δ)
    have hγ_deriv_val : HasDerivAt γ (-Jinv_vμ) μ₀ := by
      rw [hinv_eq, hvμ, hJinvL_apply] at hγ_deriv
      exact hγ_deriv
    let T : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
      (fderiv ℝ (V q.1) q.2 (1, 0)).1 + (fderiv ℝ (V q.1) q.2 (0, 1)).2
    have hT_slice : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (V q.1) q.2) (μ₀, x₀) :=
      hfc.fderiv_slice (m := 2) (by norm_num)
    have hT_cd : ContDiffAt ℝ 2 T (μ₀, x₀) := by
      have h1 : ContDiffAt ℝ 2
          (fun q : ℝ × (ℝ × ℝ) ↦ (fderiv ℝ (V q.1) q.2 (1, 0)).1) (μ₀, x₀) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp (μ₀, x₀)
          (hT_slice.clm_apply contDiffAt_const)
      have h2 : ContDiffAt ℝ 2
          (fun q : ℝ × (ℝ × ℝ) ↦ (fderiv ℝ (V q.1) q.2 (0, 1)).2) (μ₀, x₀) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp (μ₀, x₀)
          (hT_slice.clm_apply contDiffAt_const)
      exact h1.add h2
    have hT_diff : DifferentiableAt ℝ T (μ₀, x₀) := hT_cd.differentiableAt (by norm_num)
    have hT_comp : HasDerivAt (fun μ ↦ T (μ, γ μ))
        (fderiv ℝ T (μ₀, x₀) ((1 : ℝ), -Jinv_vμ)) μ₀ := by
      have hγ₀ : γ μ₀ = x₀ := hfc.implicitFunction_apply_self (by norm_num) hi
      have h1 : HasFDerivAt T (fderiv ℝ T (μ₀, x₀)) (μ₀, γ μ₀) := by
        rw [hγ₀]; exact hT_diff.hasFDerivAt
      have h2 : HasDerivAt (fun μ ↦ (μ, γ μ)) ((1 : ℝ), -Jinv_vμ) μ₀ :=
        (hasDerivAt_id μ₀).prodMk hγ_deriv_val
      exact h1.comp_hasDerivAt μ₀ h2
    have hT_mu : deriv (fun μ ↦ T (μ, x₀)) μ₀ =
        fderiv ℝ T (μ₀, x₀) ((1 : ℝ), (0 : ℝ × ℝ)) := by
      have hsub : HasDerivAt (fun μ : ℝ ↦ (μ, x₀)) ((1 : ℝ), (0 : ℝ × ℝ)) μ₀ :=
        (hasDerivAt_id μ₀).prodMk (hasDerivAt_const μ₀ x₀)
      have h1 : HasDerivAt (fun μ ↦ T (μ, x₀))
          (fderiv ℝ T (μ₀, x₀) ((1 : ℝ), (0 : ℝ × ℝ))) μ₀ := by
        simpa [Function.comp_def] using hT_diff.hasFDerivAt.comp_hasDerivAt μ₀ hsub
      exact h1.deriv
    have hT_x : fderiv ℝ (fun x ↦ T (μ₀, x)) x₀ Jinv_vμ =
        fderiv ℝ T (μ₀, x₀) ((0 : ℝ), Jinv_vμ) := by
      have h1 : HasFDerivAt (fun x ↦ T (μ₀, x))
          ((fderiv ℝ T (μ₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) x₀ :=
        hT_diff.hasFDerivAt.comp x₀ ((hasFDerivAt_const μ₀ x₀).prodMk (hasFDerivAt_id x₀))
      rw [h1.fderiv]; rfl
    have hlin : fderiv ℝ T (μ₀, x₀) ((1 : ℝ), -Jinv_vμ) =
        fderiv ℝ T (μ₀, x₀) ((1 : ℝ), (0 : ℝ × ℝ)) -
          fderiv ℝ T (μ₀, x₀) ((0 : ℝ), Jinv_vμ) := by
      have hsplit : ((1 : ℝ), -Jinv_vμ) = ((1 : ℝ), (0 : ℝ × ℝ)) - ((0 : ℝ), Jinv_vμ) := by
        ext <;> simp
      rw [hsplit, map_sub]
    rw [hT_comp.deriv, hlin, ← hT_mu, ← hT_x]
    exact htrans

end HopfPredicates

/-! ### 3. Benchmark witnesses -/

section Witnesses

private lemma contDiff_normalForm0 :
    ContDiff ℝ 4 (fun p : ℝ × ℝ ↦
      (-p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 - p.2 * (p.1 ^ 2 + p.2 ^ 2))) :=
  (contDiff_snd.neg.sub (contDiff_fst.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).prodMk
    (contDiff_fst.sub (contDiff_snd.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))

private lemma hasFDerivAt_normalForm0 (p : ℝ × ℝ) :
    HasFDerivAt
      (fun q : ℝ × ℝ ↦ (-q.2 - q.1 * (q.1 ^ 2 + q.2 ^ 2), q.1 - q.2 * (q.1 ^ 2 + q.2 ^ 2)))
      (((-3 * p.1 ^ 2 - p.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-1 - 2 * p.1 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((1 - 2 * p.1 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-p.1 ^ 2 - 3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hsq : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((hf1.pow 2).add (hf2.pow 2)).congr_fderiv ?_
    ext <;> simp
  have hmul1 := hf1.mul hsq
  have hmul2 := hf2.mul hsq
  refine (hf2.neg.sub hmul1).prodMk (hf1.sub hmul2) |>.congr_fderiv ?_
  ext <;> simp <;> ring

/-- **First focal value witness:** the supercritical Hopf normal form
$(-y - x(x^2 + y^2), x - y(x^2 + y^2))$ has first focal value $-1$ at $(0, 0)$. -/
theorem supercriticalHopfNormalForm_firstFocalValue :
    firstFocalValue (fun p : ℝ × ℝ ↦
      (-p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 - p.2 * (p.1 ^ 2 + p.2 ^ 2))) (0, 0) = -1 := by
  let V : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (-p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 - p.2 * (p.1 ^ 2 + p.2 ^ 2))
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p ↦
    (((-3 * p.1 ^ 2 - p.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-1 - 2 * p.1 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((1 - 2 * p.1 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-p.1 ^ 2 - 3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hfd : fderiv ℝ V = L := funext fun p ↦ (hasFDerivAt_normalForm0 p).fderiv
  have hJ10 : fderiv ℝ V (0, 0) (1, 0) = (0, 1) := by rw [hfd]; simp [L]
  have hJ01 : fderiv ℝ V (0, 0) (0, 1) = (-1, 0) := by rw [hfd]; simp [L]
  have hV_cd : ContDiff ℝ 4 V := contDiff_normalForm0
  have hL_cd : ContDiff ℝ 3 L := hfd ▸ hV_cd.fderiv_right (by norm_num)
  have hD2_0 : iteratedFDeriv ℝ 2 V (0, 0) = 0 := by
    have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hfst := ((((hf1.pow 2).const_mul (-3)).sub (hf2.pow 2)).smul_const
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (((hasFDerivAt_const (-1 : ℝ) (0, 0)).sub ((hf1.mul hf2).const_mul 2)).smul_const
        (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hsnd := (((hasFDerivAt_const (1 : ℝ) (0, 0)).sub ((hf1.mul hf2).const_mul 2)).smul_const
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (((hf1.pow 2).neg.sub ((hf2.pow 2).const_mul 3)).smul_const
        (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hprod := (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (G := ℝ)
      ℝ).toContinuousLinearMap.hasFDerivAt.comp (0, 0) (hfst.prodMk hsnd)
    have hL0 : HasFDerivAt L _ (0, 0) := hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦
        ContinuousLinearMap.ext fun w ↦ by ext <;> simp [L, mul_assoc])
    refine ContinuousMultilinearMap.ext fun m ↦ ?_
    rw [iteratedFDeriv_two_apply, hfd, hL0.fderiv]
    ext <;> simp
  have hD3_eval (v₁ v₂ v₃ : ℝ × ℝ) :
      iteratedFDeriv ℝ 3 V (0, 0) ![v₁, v₂, v₃] =
        (-6 * v₁.1 * v₂.1 * v₃.1 - 2 * (v₁.1 * v₂.2 + v₁.2 * v₂.1) * v₃.2 -
            2 * v₁.2 * v₂.2 * v₃.1,
          -2 * (v₁.1 * v₂.2 + v₁.2 * v₂.1) * v₃.1 - 2 * v₁.1 * v₂.1 * v₃.2 -
            6 * v₁.2 * v₂.2 * v₃.2) := by
    have h2 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := V) (x := (0, 0)) (n := 2)
      ![v₁, v₂, v₃]
    have hinit : Fin.init ![v₁, v₂, v₃] = ![v₁, v₂] := by funext i; fin_cases i <;> rfl
    rw [hinit] at h2
    have hlast : (![v₁, v₂, v₃] : Fin 3 → ℝ × ℝ) (Fin.last 2) = v₃ := rfl
    rw [hlast, hfd] at h2
    have hcomp := (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v₃).iteratedFDeriv_comp_left
      (hL_cd.contDiffAt (x := (0, 0))) (i := 2) (by norm_num)
    have h2_eq : iteratedFDeriv ℝ 2 L (0, 0) ![v₁, v₂] v₃ =
        iteratedFDeriv ℝ 2 (fun x ↦ L x v₃) (0, 0) ![v₁, v₂] := by
      have hc := DFunLike.congr_fun hcomp ![v₁, v₂]
      exact hc.symm
    let M₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((-6 * v₃.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-2 * v₃.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-2 * v₃.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-2 * v₃.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let M₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((-2 * v₃.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-2 * v₃.1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-2 * v₃.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-6 * v₃.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let M : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun y ↦ y.1 • M₁ + y.2 • M₂
    have hLv (x : ℝ × ℝ) : L x v₃ =
        ((-3 * x.1 ^ 2 - x.2 ^ 2) * v₃.1 + (-1 - 2 * x.1 * x.2) * v₃.2,
          (1 - 2 * x.1 * x.2) * v₃.1 + (-x.1 ^ 2 - 3 * x.2 ^ 2) * v₃.2) := by
      ext <;> simp [L]
    have hM_fd (y : ℝ × ℝ) : HasFDerivAt (fun x ↦ L x v₃) (M y) y := by
      simp_rw [hLv]
      have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have h1 := (((((hf1.pow 2).const_mul (-3)).sub (hf2.pow 2)).mul_const v₃.1).add
        (((hasFDerivAt_const (-1 : ℝ) y).sub ((hf1.mul hf2).const_mul 2)).mul_const v₃.2))
      have h2 := ((((hasFDerivAt_const (1 : ℝ) y).sub ((hf1.mul hf2).const_mul 2)).mul_const
        v₃.1).add ((((hf1.pow 2).neg.sub ((hf2.pow 2).const_mul 3))).mul_const v₃.2))
      refine ((h1.prodMk h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by ext <;> simp [mul_assoc])).congr_fderiv ?_
      ext <;> simp [M, M₁, M₂] <;> ring
    have hfderiv_M : fderiv ℝ (fun x ↦ L x v₃) = M := funext fun y ↦ (hM_fd y).fderiv
    have hM_der : HasFDerivAt M
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight M₁ +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight M₂) (0, 0) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const M₁).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const M₂)
    rw [h2, h2_eq, iteratedFDeriv_two_apply, hfderiv_M, hM_der.fderiv]
    ext <;> simp [M₁, M₂] <;> ring
  change firstFocalValue V (0, 0) = -1
  rw [firstFocalValue_def]
  dsimp only []
  rw [hJ10, hJ01]
  simp only [mul_zero, zero_mul, neg_mul, one_mul, sub_neg_eq_add, zero_add, Real.sqrt_one,
    div_one, hD2_0, zero_apply, Prod.fst_zero, Prod.snd_zero, sub_zero, add_zero, hD3_eval]
  norm_num

/-- **Supercritical Hopf witness:** the normal-form system
$(x', y') = (\mu x - y - x(x^2 + y^2), x + \mu y - y(x^2 + y^2))$ has a supercritical Hopf
bifurcation point at $(\mu_0, x_0) = (0, (0, 0))$ with first focal value $-1 < 0$. -/
theorem supercriticalHopfNormalForm_isSupercriticalHopfPoint :
    IsSupercriticalHopfPoint (fun (μ : ℝ) (p : ℝ × ℝ) ↦
      (μ * p.1 - p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2),
       p.1 + μ * p.2 - p.2 * (p.1 ^ 2 + p.2 ^ 2))) 0 (0, 0) := by
  let V : ℝ → ℝ × ℝ → ℝ × ℝ := fun μ p ↦
    (μ * p.1 - p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 + μ * p.2 - p.2 * (p.1 ^ 2 + p.2 ^ 2))
  have hfd (μ : ℝ) : HasFDerivAt (V μ)
      ((μ • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ + μ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
    have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h1 := ((hf1.const_mul μ).sub hf2).sub (hf1.mul ((hf1.pow 2).add (hf2.pow 2)))
    have h2 := (hf1.add (hf2.const_mul μ)).sub (hf2.mul ((hf1.pow 2).add (hf2.pow 2)))
    refine (h1.prodMk h2).congr_fderiv ?_
    ext <;> simp
  refine ⟨⟨⟨Set.univ, isOpen_univ, mem_univ _, ?_⟩, ?_, ?_, ?_, fun _ ↦ (0, 0),
      differentiableAt_const _, rfl, Filter.Eventually.of_forall fun μ ↦ by simp, ?_⟩, ?_⟩
  · have hcd : ContDiff ℝ 3 (Function.uncurry V) := by
      change ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦
        (q.1 * q.2.1 - q.2.2 - q.2.1 * (q.2.1 ^ 2 + q.2.2 ^ 2),
         q.2.1 + q.1 * q.2.2 - q.2.2 * (q.2.1 ^ 2 + q.2.2 ^ 2)))
      have hμ : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.1) := contDiff_fst
      have hx : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) := contDiff_fst.comp contDiff_snd
      have hy : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) := contDiff_snd.comp contDiff_snd
      exact ((hμ.mul hx).sub hy |>.sub (hx.mul ((hx.pow 2).add (hy.pow 2)))).prodMk
        ((hx.add (hμ.mul hy)).sub (hy.mul ((hx.pow 2).add (hy.pow 2))))
    exact hcd.contDiffOn
  · simp
  · rw [(hfd 0).fderiv]; norm_num
  · rw [(hfd 0).fderiv]; norm_num
  · have htr_eq : (fun μ ↦ (fderiv ℝ (V μ) (0, 0) (1, 0)).1 +
        (fderiv ℝ (V μ) (0, 0) (0, 1)).2) = fun μ ↦ 2 * μ := by
      ext μ; rw [(hfd μ).fderiv]; simp; ring
    rw [htr_eq]
    have hd : HasDerivAt (fun μ : ℝ ↦ 2 * μ) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    rw [hd.deriv]; norm_num
  · change firstFocalValue (V 0) (0, 0) < 0
    have hV0 : V 0 = fun p : ℝ × ℝ ↦
        (-p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 - p.2 * (p.1 ^ 2 + p.2 ^ 2)) := by
      ext p <;> simp [V]
    rw [hV0, supercriticalHopfNormalForm_firstFocalValue]
    norm_num

/-- **Vertical Hopf witness:** the linear harmonic oscillator family
$(x', y') = (\mu x - y, x + \mu y)$ has a vertical Hopf bifurcation point at
$(\mu_0, x_0) = (0, (0, 0))$: at $\mu = 0$ every $y \ne (0, 0)$ lies on a nonconstant periodic
orbit in $\mathbb{R}^2$, whereas for every $\mu \ne 0$ the divergence $2\mu$ has constant strict
sign and precludes nonconstant periodic orbits via Bendixson–Dulac. -/
theorem harmonicOscillator_linear_isVerticalHopfPoint :
    IsVerticalHopfPoint (fun (μ : ℝ) (p : ℝ × ℝ) ↦ (μ * p.1 - p.2, p.1 + μ * p.2)) 0 (0, 0) := by
  let V : ℝ → ℝ × ℝ → ℝ × ℝ := fun μ p ↦ (μ * p.1 - p.2, p.1 + μ * p.2)
  have hfd (μ : ℝ) (x : ℝ × ℝ) : HasFDerivAt (V μ)
      ((μ • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ + μ • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
    have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine ((hf1.const_mul μ).sub hf2).prodMk (hf1.add (hf2.const_mul μ)) |>.congr_fderiv ?_
    ext <;> simp
  refine ⟨⟨⟨Set.univ, isOpen_univ, mem_univ _, ?_⟩, ?_, ?_, ?_, fun _ ↦ (0, 0),
      differentiableAt_const _, rfl, Filter.Eventually.of_forall fun μ ↦ by simp, ?_⟩,
      ?_, ?_⟩
  · have hcd : ContDiff ℝ 3 (Function.uncurry V) := by
      change ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ (q.1 * q.2.1 - q.2.2, q.2.1 + q.1 * q.2.2))
      have hμ : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.1) := contDiff_fst
      have hx : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) := contDiff_fst.comp contDiff_snd
      have hy : ContDiff ℝ 3 (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) := contDiff_snd.comp contDiff_snd
      exact ((hμ.mul hx).sub hy).prodMk (hx.add (hμ.mul hy))
    exact hcd.contDiffOn
  · simp
  · rw [(hfd 0 (0, 0)).fderiv]; norm_num
  · rw [(hfd 0 (0, 0)).fderiv]; norm_num
  · have htr_eq : (fun μ ↦ (fderiv ℝ (V μ) (0, 0) (1, 0)).1 +
        (fderiv ℝ (V μ) (0, 0) (0, 1)).2) = fun μ ↦ 2 * μ := by
      ext μ; rw [(hfd μ (0, 0)).fderiv]; simp; ring
    rw [htr_eq]
    have hd : HasDerivAt (fun μ : ℝ ↦ 2 * μ) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    rw [hd.deriv]; norm_num
  · refine ⟨Set.univ, isOpen_univ, mem_univ _, fun y _ hy ↦ ?_⟩
    obtain ⟨γ, T, hT, hper, hnc, h0, hγ⟩ := harmonicOscillator_global_center.1 y hy
    refine ⟨γ, T, hT, hper, hnc, h0, fun _ ↦ mem_univ _, fun t ↦ ?_⟩
    simpa [V] using hγ t
  · refine ⟨Set.univ, isOpen_univ, mem_univ _, 1, zero_lt_one, fun μ _ hμ ↦ ?_⟩
    have hVμ : ContDiffOn ℝ 1 (V μ) Set.univ :=
      (((contDiff_fst.const_smul μ).sub contDiff_snd).prodMk
        (contDiff_fst.add (contDiff_snd.const_smul μ))).contDiffOn
    have hdiv (x : ℝ × ℝ) :
        fderiv ℝ (fun p ↦ ((1 : ℝ) • V μ p).1) x (1, 0) +
          fderiv ℝ (fun p ↦ ((1 : ℝ) • V μ p).2) x (0, 1) = 2 * μ := by
      have h1 : (fun p : ℝ × ℝ ↦ ((1 : ℝ) • V μ p).1) = fun p ↦ (V μ p).1 :=
        funext fun p ↦ by simp
      have h2 : (fun p : ℝ × ℝ ↦ ((1 : ℝ) • V μ p).2) = fun p ↦ (V μ p).2 :=
        funext fun p ↦ by simp
      rw [h1, h2]
      have hd1 : HasFDerivAt (fun p ↦ (V μ p).1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((μ • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
              (ContinuousLinearMap.fst ℝ ℝ ℝ + μ • ContinuousLinearMap.snd ℝ ℝ ℝ))) x :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x (hfd μ x)
      have hd2 : HasFDerivAt (fun p ↦ (V μ p).2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((μ • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).prod
              (ContinuousLinearMap.fst ℝ ℝ ℝ + μ • ContinuousLinearMap.snd ℝ ℝ ℝ))) x :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x (hfd μ x)
      rw [hd1.fderiv, hd2.fderiv]
      simp; ring
    rcases hμ.lt_or_gt with hlt | hgt
    · exact bendixson_dulac_no_periodicOrbit_prod_of_lt_zero isOpen_univ convex_univ hVμ
        contDiffOn_const (fun x _ ↦ by rw [hdiv x]; linarith)
    · exact bendixson_dulac_no_periodicOrbit_prod_of_pos isOpen_univ convex_univ hVμ
        contDiffOn_const (fun x _ ↦ by rw [hdiv x]; linarith)

end Witnesses

end PaperLib.Dynamics.PlanarODE
