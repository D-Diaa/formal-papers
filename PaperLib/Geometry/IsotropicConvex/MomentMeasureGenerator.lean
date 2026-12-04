module

public import PaperLib.Geometry.IsotropicConvex.MomentMeasureMap

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Moment-Measure Weighted Generator, Integration by Parts, and Chen–Klartag PDE

Coordinate-free, 100% theory (under standard Lean axioms) building on
`PaperLib.Geometry.IsotropicConvex.MomentMeasureMap`:

1. **Smooth calculus of $\nabla^2\psi$, $(\nabla^2\psi)^{-1}$, and $\log\det\nabla^2\psi$**:
   higher-derivative symmetry of $D^3\psi$ and $D^4\psi$, Fréchet derivatives of
   `potentialHessianInv` via `hasFDerivAt_ringInverse`, Jacobi's formula for $\det\nabla^2\psi$
   and $\log\det\nabla^2\psi$, and the divergence-inverse cancellation identity.
2. **Weighted Riemannian generator $\mathcal{L}_\psi$, integration by parts, and Chen–Klartag PDE**:
   `MeasureTheory.potentialGenerator`, integration by parts against compactly supported $C^2$
   observables (`MeasureTheory.integral_mul_potentialGenerator`), the logarithmic Monge–Ampère
   identity $\psi + \log\det H = V \circ \nabla\psi$
   (`MeasureTheory.log_det_potentialHessian_eq_of_momentMap`), the drift formula
   $\mathcal{L}_\psi f = \mathrm{tr}(H^{-1}\nabla^2 f) - \langle \nabla V \circ \nabla\psi,
   \nabla f\rangle$ (`MeasureTheory.potentialGenerator_eq_of_momentMap`), positive semidefinite
   operator `MeasureTheory.momentMeasureA`, curvature-drift operator `MeasureTheory.momentMeasureQ`,
   and the pointwise Chen–Klartag equation $\mathcal{L}_\psi H + H = A + Q$
   (`MeasureTheory.chenKlartagPDE`).

## Main declarations

- `MeasureTheory.hasFDerivAt_potentialHessianInv_apply`,
  `MeasureTheory.contDiff_potentialHessianInv_apply`,
  `MeasureTheory.hasFDerivAt_det_potentialHessian`,
  `MeasureTheory.hasFDerivAt_log_det_potentialHessian`,
  `MeasureTheory.contDiff_log_det_potentialHessian`.
- `MeasureTheory.potentialGenerator`, `MeasureTheory.potentialGenerator_def`,
  `MeasureTheory.potentialGenerator_zero`, `MeasureTheory.potentialGenerator_const`,
  `MeasureTheory.continuous_potentialGenerator`, `MeasureTheory.integral_mul_potentialGenerator`,
  `MeasureTheory.log_det_potentialHessian_eq_of_momentMap`,
  `MeasureTheory.potentialGenerator_eq_of_momentMap`.
- `MeasureTheory.momentMeasureA`, `MeasureTheory.momentMeasureA_def`,
  `MeasureTheory.momentMeasureA_zero`, `MeasureTheory.momentMeasureA_const`,
  `MeasureTheory.momentMeasureA_isSymmetric`, `MeasureTheory.inner_momentMeasureA_nonneg`.
- `MeasureTheory.momentMeasureQ`, `MeasureTheory.momentMeasureQ_def`,
  `MeasureTheory.momentMeasureQ_zero`, `MeasureTheory.momentMeasureQ_const`,
  `MeasureTheory.momentMeasureQ_isSymmetric`, `MeasureTheory.chenKlartagPDE`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Operator

namespace MeasureTheory

/-! ### 1. Smooth Calculus of Hessians, Inverse Hessians, and Log-Determinant -/

section HessianCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def trCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ({ toFun := fun L ↦ LinearMap.trace ℝ E L.toLinearMap
     map_add' := fun L₁ L₂ ↦ by simp
     map_smul' := fun c L ↦ by simp } : (E →L[ℝ] E) →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma trCLM_apply (L : E →L[ℝ] E) : trCLM L = LinearMap.trace ℝ E L.toLinearMap := rfl

private lemma linearMap_trace_eq_sum_inner' {ι : Type*} [Fintype ι]
    (A : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E A = ∑ i : ι, ⟪b i, A (b i)⟫ := by
  simpa using LinearMap.trace_adjoint_comp_eq_sum_inner LinearMap.id A b

private lemma clm_trace_eq_sum_inner' {ι : Type*} [Fintype ι]
    (A : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E A.toLinearMap = ∑ i : ι, ⟪b i, A (b i)⟫ :=
  linearMap_trace_eq_sum_inner' A.toLinearMap b

private lemma contDiffAt_gradient_of_succ {ψ : E → ℝ} {y : E} {k : ℕ}
    (hψ : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) ψ y) :
    ContDiffAt ℝ k (gradient ψ) y :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.contDiffAt.comp y
    (hψ.fderiv_right (by exact_mod_cast (by omega : k + 1 ≤ k + 1)))

private lemma hessCLM_contDiff_at {ψ : E → ℝ} {y : E} {k : ℕ}
    (hψ : ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) ψ y) :
    ContDiffAt ℝ k (fderiv ℝ (gradient ψ)) y :=
  (contDiffAt_gradient_of_succ hψ).fderiv_right (by exact_mod_cast (by omega : k + 1 ≤ k + 1))

private lemma hessCLM_contDiff {ψ : E → ℝ} {k : ℕ}
    (hψ : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞ω) ψ) :
    ContDiff ℝ k (fderiv ℝ (gradient ψ)) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ hessCLM_contDiff_at hψ.contDiffAt

private lemma fderiv_hessCLM_apply_symm {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ) (y w u v : E) :
    ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w u, v⟫ =
      ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w v, u⟫ ∧
    ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w u, v⟫ =
      ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y u w, v⟫ := by
  have hH1 : ContDiff ℝ 1 (fderiv ℝ (gradient ψ)) :=
    hessCLM_contDiff (k := 1) (hψ.of_le (by norm_num))
  have hd : DifferentiableAt ℝ (fderiv ℝ (gradient ψ)) y := hH1.differentiable one_ne_zero y
  have h1 : ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w u, v⟫ =
      ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w v, u⟫ := by
    have hfun : (fun z ↦ ⟪fderiv ℝ (gradient ψ) z u, v⟫) =
        fun z ↦ ⟪fderiv ℝ (gradient ψ) z v, u⟫ := funext fun z ↦ by
      rw [← potentialHessian_apply, ← potentialHessian_apply,
        potentialHessian_isSymmetric (hψ.of_le (by norm_num)) z u v, real_inner_comm]
    have hfd_eval (x x' : E) :
        fderiv ℝ (fun z ↦ ⟪fderiv ℝ (gradient ψ) z x, x'⟫) y w =
          ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w x, x'⟫ := by
      rw [fderiv_inner_apply ℝ (hd.clm_apply (differentiableAt_const x))
          (differentiableAt_const x') w,
        fderiv_fun_const, Pi.zero_apply, zero_apply, inner_zero_right, zero_add,
        TauCeti.fderiv_clm_apply_const_apply hd x w]
    have heq := congrArg (fun g : E → ℝ ↦ fderiv ℝ g y w) hfun
    rwa [hfd_eval u v, hfd_eval v u] at heq
  have h2 : ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w u, v⟫ =
      ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y u w, v⟫ :=
    congrArg (⟪·, v⟫) (((contDiff_iff_contDiffAt.mpr fun z ↦
      contDiffAt_gradient_of_succ (hψ.contDiffAt (x := z))).contDiffAt.isSymmSndFDerivAt
        (by norm_num)) w u)
  exact ⟨h1, h2⟩

private lemma potentialHessian_unit {ψ : E → ℝ} {y : E}
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) :
    ∃ u : (E →L[ℝ] E)ˣ,
      (u : E →L[ℝ] E) = fderiv ℝ (gradient ψ) y ∧
      ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = (potentialHessianInv ψ y).toContinuousLinearMap := by
  have hinj := injective_potentialHessian_of_pos hpd
  have hlr : (fderiv ℝ (gradient ψ) y) * (potentialHessianInv ψ y).toContinuousLinearMap = 1 := by
    ext v
    have h := LinearMap.congr_fun (potentialHessian_comp_potentialHessianInv hinj) v
    simpa [ContinuousLinearMap.mul_def, potentialHessian_apply] using h
  have hrl : (potentialHessianInv ψ y).toContinuousLinearMap * (fderiv ℝ (gradient ψ) y) = 1 := by
    ext v
    have h := LinearMap.congr_fun (potentialHessianInv_comp_potentialHessian hinj) v
    simpa [ContinuousLinearMap.mul_def, potentialHessian_apply] using h
  refine ⟨⟨fderiv ℝ (gradient ψ) y, (potentialHessianInv ψ y).toContinuousLinearMap, hlr, hrl⟩,
    rfl, rfl⟩

private lemma ringInverse_hessCLM_eq {ψ : E → ℝ} {y : E}
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) :
    Ring.inverse (fderiv ℝ (gradient ψ) y) =
      (potentialHessianInv ψ y).toContinuousLinearMap := by
  obtain ⟨u, hu1, hu2⟩ := potentialHessian_unit hpd
  rw [← hu1, Ring.inverse_unit, hu2]

private lemma ringInverse_hessCLM_apply_eq {ψ : E → ℝ}
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (z u : E) :
    Ring.inverse (fderiv ℝ (gradient ψ) z) u = potentialHessianInv ψ z u := by
  rw [ringInverse_hessCLM_eq (hpd z)]; rfl

private lemma hasFDerivAt_ringInverse_hessCLM {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (y : E) :
    HasFDerivAt (fun z : E ↦ Ring.inverse (fderiv ℝ (gradient ψ) z))
      ((-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (potentialHessianInv ψ y).toContinuousLinearMap
        (potentialHessianInv ψ y).toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ (gradient ψ)) y)) y := by
  obtain ⟨u, hu1, hu2⟩ := potentialHessian_unit (hpd y)
  have hH_fd : HasFDerivAt (fderiv ℝ (gradient ψ)) (fderiv ℝ (fderiv ℝ (gradient ψ)) y) y :=
    ((hessCLM_contDiff (k := 1) (hψ.of_le (by norm_num))).differentiable one_ne_zero y).hasFDerivAt
  have hinv_fd : HasFDerivAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (potentialHessianInv ψ y).toContinuousLinearMap
        (potentialHessianInv ψ y).toContinuousLinearMap) (fderiv ℝ (gradient ψ) y) := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rwa [hu1, hu2] at h
  exact hinv_fd.comp y hH_fd

private lemma contDiff_ringInverse_hessCLM {ψ : E → ℝ} {k : ℕ}
    (hψ : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞ω) ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) :
    ContDiff ℝ k (fun y : E ↦ Ring.inverse (fderiv ℝ (gradient ψ) y)) := by
  rw [contDiff_iff_contDiffAt]; intro y
  obtain ⟨u, hu1, _⟩ := potentialHessian_unit (hpd y)
  have hinv : ContDiffAt ℝ k (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (fderiv ℝ (gradient ψ) y) := by
    rw [← hu1]; exact contDiffAt_ringInverse ℝ u
  exact hinv.comp y (hessCLM_contDiff_at hψ.contDiffAt)

/-- Fréchet derivative of $z \mapsto (\nabla^2\psi(z))^{-1} v$ in direction $w$ is
$-(\nabla^2\psi(y))^{-1}\bigl(D_w(\nabla^2\psi)(y)((\nabla^2\psi(y))^{-1} v)\bigr)$. -/
theorem hasFDerivAt_potentialHessianInv_apply {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (v y : E) :
    HasFDerivAt (fun z : E ↦ potentialHessianInv ψ z v)
      (-((potentialHessianInv ψ y).toContinuousLinearMap.comp
        ((ContinuousLinearMap.apply ℝ E (potentialHessianInv ψ y v)).comp
          (fderiv ℝ (fderiv ℝ (gradient ψ)) y)))) y := by
  have hcomp := ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt).comp y
    (hasFDerivAt_ringInverse_hessCLM hψ hpd y)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    (ringInverse_hessCLM_apply_eq hpd z v).symm)).congr_fderiv ?_
  ext w; simp [ContinuousLinearMap.mul_def]

/-- Regularity transfer: if $\psi \in C^{k + 2}(E)$ with $\nabla^2\psi \succ 0$, then
$y \mapsto (\nabla^2\psi(y))^{-1} v$ is $C^k(E; E)$. -/
theorem contDiff_potentialHessianInv_apply {ψ : E → ℝ} {k : ℕ}
    (hψ : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞ω) ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (v : E) :
    ContDiff ℝ k (fun y : E ↦ potentialHessianInv ψ y v) := by
  have hfun : (fun y : E ↦ potentialHessianInv ψ y v) =
      fun y ↦ Ring.inverse (fderiv ℝ (gradient ψ) y) v :=
    funext fun y ↦ (ringInverse_hessCLM_apply_eq hpd y v).symm
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ E v).contDiff.comp (contDiff_ringInverse_hessCLM hψ hpd)

private lemma hasFDerivAt_toMatrix_potentialHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ) (b : OrthonormalBasis ι ℝ E) (y : E) :
    let toMat : (E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ :=
      ((LinearMap.toMatrix b.toBasis b.toBasis).toLinearMap.comp
        (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
    HasFDerivAt (fun z : E ↦ toMat (fderiv ℝ (gradient ψ) z))
      (toMat.comp (fderiv ℝ (fderiv ℝ (gradient ψ)) y)) y := by
  intro toMat
  have hH_fd : HasFDerivAt (fderiv ℝ (gradient ψ)) (fderiv ℝ (fderiv ℝ (gradient ψ)) y) y :=
    ((hessCLM_contDiff (k := 1) (hψ.of_le (by norm_num))).differentiable one_ne_zero y).hasFDerivAt
  exact toMat.hasFDerivAt.comp y hH_fd

/-- **Jacobi's formula for the Hessian determinant**: for $\psi \in C^3(E)$ with
$\nabla^2\psi \succ 0$, the directional derivative of $\det\nabla^2\psi$ in direction $w$ is
$(\det\nabla^2\psi(y))\,\mathrm{tr}\bigl((\nabla^2\psi(y))^{-1} D_w(\nabla^2\psi)(y)\bigr)$. -/
theorem hasFDerivAt_det_potentialHessian {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (y : E) :
    let L : E →L[ℝ] ℝ :=
      ({ toFun := fun w ↦ (potentialHessian ψ y).det *
            LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ
              (fderiv ℝ (fderiv ℝ (gradient ψ)) y w).toLinearMap)
         map_add' := fun w₁ w₂ ↦ by simp [map_add, LinearMap.comp_add, mul_add]
         map_smul' := fun c w ↦ by
           simp only [map_smul, ContinuousLinearMap.toLinearMap_smul, LinearMap.comp_smul,
             smul_eq_mul, RingHom.id_apply]; ring } : E →ₗ[ℝ] ℝ).toContinuousLinearMap
    HasFDerivAt (fun z : E ↦ (potentialHessian ψ z).det) L y := by
  intro L
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let toMat : (E →L[ℝ] E) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    ((LinearMap.toMatrix b.toBasis b.toBasis).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have hdet_eq (z : E) : (potentialHessian ψ z).det = (toMat (fderiv ℝ (gradient ψ) z)).det := by
    rw [potentialHessian_def, ← LinearMap.det_toMatrix b.toBasis]; rfl
  have hunit : IsUnit (toMat (fderiv ℝ (gradient ψ) y)).det := by
    rw [← hdet_eq y]
    exact isUnit_iff_ne_zero.mpr (potentialHessian_det_pos (hψ.of_le (by norm_num)) (hpd y)).ne'
  have hcomp :=
    (Matrix.hasFDerivAt_det hunit).comp y (hasFDerivAt_toMatrix_potentialHessian hψ b y)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall hdet_eq)).congr_fderiv ?_
  ext w
  have hinv_mat : (toMat (fderiv ℝ (gradient ψ) y))⁻¹ =
      LinearMap.toMatrix b.toBasis b.toBasis (potentialHessianInv ψ y) := by
    have hmul : LinearMap.toMatrix b.toBasis b.toBasis (potentialHessianInv ψ y) *
        toMat (fderiv ℝ (gradient ψ) y) = 1 := by
      change LinearMap.toMatrix b.toBasis b.toBasis (potentialHessianInv ψ y) *
        LinearMap.toMatrix b.toBasis b.toBasis (potentialHessian ψ y) = 1
      rw [← LinearMap.toMatrix_comp,
        potentialHessianInv_comp_potentialHessian (injective_potentialHessian_of_pos (hpd y)),
        LinearMap.toMatrix_id]
    exact Matrix.inv_eq_left_inv hmul
  change (toMat (fderiv ℝ (gradient ψ) y)).det *
      Matrix.trace ((toMat (fderiv ℝ (gradient ψ) y))⁻¹ *
        LinearMap.toMatrix b.toBasis b.toBasis
          (fderiv ℝ (fderiv ℝ (gradient ψ)) y w).toLinearMap) =
    (potentialHessian ψ y).det *
      LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ
        (fderiv ℝ (fderiv ℝ (gradient ψ)) y w).toLinearMap)
  rw [← hdet_eq y, hinv_mat, ← LinearMap.toMatrix_comp,
    ← LinearMap.trace_eq_matrix_trace ℝ b.toBasis]

/-- **Jacobi's formula for $\log\det\nabla^2\psi$**: for $\psi \in C^3(E)$ with
$\nabla^2\psi \succ 0$, $D_w(\log\det\nabla^2\psi)(y) =
\mathrm{tr}\bigl((\nabla^2\psi(y))^{-1} D_w(\nabla^2\psi)(y)\bigr)$. -/
theorem hasFDerivAt_log_det_potentialHessian {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (y : E) :
    let L : E →L[ℝ] ℝ :=
      ({ toFun := fun w ↦ LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ
             (fderiv ℝ (fderiv ℝ (gradient ψ)) y w).toLinearMap)
         map_add' := fun w₁ w₂ ↦ by simp [map_add, LinearMap.comp_add]
         map_smul' := fun c w ↦ by
           simp only [map_smul, ContinuousLinearMap.toLinearMap_smul, LinearMap.comp_smul,
             smul_eq_mul, RingHom.id_apply] } : E →ₗ[ℝ] ℝ).toContinuousLinearMap
    HasFDerivAt (fun z : E ↦ Real.log (potentialHessian ψ z).det) L y := by
  intro L
  have hdet_pos : 0 < (potentialHessian ψ y).det :=
    potentialHessian_det_pos (hψ.of_le (by norm_num)) (hpd y)
  have hlog := (hasFDerivAt_det_potentialHessian hψ hpd y).log hdet_pos.ne'
  refine hlog.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [L, hdet_pos.ne']

/-- Regularity of $y \mapsto \log\det\nabla^2\psi(y)$ for $\psi \in C^{k + 2}(E)$ with
$\nabla^2\psi \succ 0$. -/
theorem contDiff_log_det_potentialHessian {ψ : E → ℝ} {k : ℕ}
    (hψ : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞ω) ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) :
    ContDiff ℝ k (fun y : E ↦ Real.log (potentialHessian ψ y).det) := by
  have hdet_cd : ContDiff ℝ k (fun z : E ↦ (potentialHessian ψ z).det) :=
    (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := E) (r := (k : ℕ∞ω))).comp
      (hessCLM_contDiff hψ)
  exact hdet_cd.log fun z ↦ (potentialHessian_det_pos
    (hψ.of_le (by exact_mod_cast (by omega : 2 ≤ k + 2))) (hpd z)).ne'

private lemma sum_inner_fderiv_potentialHessianInv_eq_neg {ι : Type*} [Fintype ι]
    {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (b : OrthonormalBasis ι ℝ E) (u y : E) :
    ∑ a : ι, ⟪fderiv ℝ (fun z ↦ potentialHessianInv ψ z u) y (b a), b a⟫ =
      -⟪potentialHessianInv ψ y (gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y), u⟫ := by
  have hfd := hasFDerivAt_potentialHessianInv_apply hψ hpd u y
  have hfd_log := hasFDerivAt_log_det_potentialHessian hψ hpd y
  have hgrad_log (w : E) :
      ⟪gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y, w⟫ =
        LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ
          (fderiv ℝ (fderiv ℝ (gradient ψ)) y w).toLinearMap) := by
    rw [inner_gradient_left, hfd_log.fderiv]; rfl
  have hsym_Hinv := potentialHessianInv_isSymmetric (hψ.of_le (by norm_num)) y
  have hLHS :
      ∑ a : ι, ⟪fderiv ℝ (fun z ↦ potentialHessianInv ψ z u) y (b a), b a⟫ =
        -∑ a : ι, ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b a) (potentialHessianInv ψ y u),
          potentialHessianInv ψ y (b a)⟫ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hfd.fderiv]
    simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      LinearMap.coe_toContinuousLinearMap', inner_neg_left, neg_inj]
    exact hsym_Hinv _ (b a)
  rw [hLHS, neg_inj, hsym_Hinv _ u]
  set v := potentialHessianInv ψ y u
  have hv : v = ∑ c : ι, ⟪b c, v⟫ • b c := (b.sum_repr' v).symm
  calc ∑ a : ι, ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b a) v, potentialHessianInv ψ y (b a)⟫
      = ∑ a : ι, ∑ c : ι, ⟪b c, v⟫ *
          ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b a) (b c), potentialHessianInv ψ y (b a)⟫ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        conv_lhs => rw [hv, map_sum, sum_inner]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, inner_smul_left, RCLike.conj_to_real]
    _ = ∑ c : ι, ⟪b c, v⟫ * ∑ a : ι,
          ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b c) (b a), potentialHessianInv ψ y (b a)⟫ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [(fderiv_hessCLM_apply_symm hψ y (b a) (b c) (potentialHessianInv ψ y (b a))).2]
    _ = ∑ c : ι, ⟪b c, v⟫ *
          ⟪gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y, b c⟫ := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        congr 1
        rw [hgrad_log (b c), linearMap_trace_eq_sum_inner' _ b]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ← hsym_Hinv (b a) _,
          real_inner_comm]
    _ = ⟪gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y, v⟫ := by
        simpa only [real_inner_comm (b _), mul_comm] using
          b.sum_inner_mul_inner (gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y) v

end HessianCalculus

/-! ### 2. Weighted Riemannian Generator, Integration by Parts, and Chen–Klartag PDE -/

section GeneratorAndPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **weighted Riemannian generator** $\mathcal{L}_\psi$ associated with the inverse-Hessian
metric $(\nabla^2\psi)^{-1}$ under $\mathrm{d}\nu_\psi = \mathrm{e}^{-\psi}\,\mathrm{d}y$:
$$\mathcal{L}_\psi f(y) = \mathrm{tr}\bigl((\nabla^2\psi(y))^{-1} \nabla^2 f(y)\bigr) -
  \bigl\langle (\nabla^2\psi(y))^{-1}(\nabla\psi(y) + \nabla(\log\det\nabla^2\psi)(y)),
  \nabla f(y)\bigr\rangle.$$ -/
def potentialGenerator (ψ f : E → ℝ) (y : E) : ℝ :=
  LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ potentialHessian f y) -
    ⟪potentialHessianInv ψ y
      (gradient ψ y + gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y),
      gradient f y⟫

/-- Definitional unfolding of `MeasureTheory.potentialGenerator`. -/
theorem potentialGenerator_def (ψ f : E → ℝ) (y : E) :
    potentialGenerator ψ f y =
      LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ potentialHessian f y) -
        ⟪potentialHessianInv ψ y
          (gradient ψ y + gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y),
          gradient f y⟫ := rfl

@[simp, grind =]
theorem potentialGenerator_zero (ψ : E → ℝ) (y : E) :
    potentialGenerator ψ 0 y = 0 := by
  have hg : gradient (0 : E → ℝ) = 0 := by ext z; simp [gradient]
  simp [potentialGenerator_def, potentialHessian_def, hg]

/-- `potentialGenerator` vanishes on constant observables. -/
theorem potentialGenerator_const (ψ : E → ℝ) (c : ℝ) (y : E) :
    potentialGenerator ψ (fun _ ↦ c) y = 0 := by
  have hg : gradient (fun _ : E ↦ c) = 0 := by ext z; simp [gradient]
  simp [potentialGenerator_def, potentialHessian_def, hg]

/-- Trace of composition of two linear maps expressed in an orthonormal basis. -/
private lemma linearMap_trace_comp_eq_sum_inner {ι : Type*} [Fintype ι]
    (A B : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E (A ∘ₗ B) = ∑ i : ι, ∑ j : ι, ⟪b i, A (b j)⟫ * ⟪b j, B (b i)⟫ := by
  rw [linearMap_trace_eq_sum_inner' _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hB : B (b i) = ∑ j : ι, ⟪b j, B (b i)⟫ • b j := by
    simpa only [real_inner_comm] using (b.sum_repr' (B (b i))).symm
  conv_lhs => rw [LinearMap.comp_apply, hB, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_right, mul_comm]

/-- Continuity of `potentialGenerator ψ f` when $\psi \in C^3(E)$ with $\nabla^2\psi \succ 0$ and
$f \in C^2(E)$. -/
theorem continuous_potentialGenerator {ψ f : E → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (hf : ContDiff ℝ 2 f) :
    Continuous (potentialGenerator ψ f) := by
  let b := stdOrthonormalBasis ℝ E
  have hgψ : Continuous (gradient ψ) :=
    (contDiff_iff_contDiffAt.mpr fun z ↦
      contDiffAt_gradient_of_succ (k := 2) (hψ.contDiffAt (x := z))).continuous
  have hglog : Continuous (gradient (fun z ↦ Real.log (potentialHessian ψ z).det)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_log_det_potentialHessian (k := 1) hψ hpd).continuous_fderiv one_ne_zero)
  have hgf : Continuous (gradient f) :=
    (contDiff_iff_contDiffAt.mpr fun z ↦
      contDiffAt_gradient_of_succ (k := 1) (hf.contDiffAt (x := z))).continuous
  have hHf : Continuous (fderiv ℝ (gradient f)) :=
    (hessCLM_contDiff (k := 0) hf).continuous
  have hHinv (u : E) : Continuous (fun y ↦ potentialHessianInv ψ y u) :=
    (contDiff_potentialHessianInv_apply (k := 1) hψ hpd u).continuous
  have hpt (y : E) : potentialGenerator ψ f y =
      (∑ i, ∑ j, ⟪b i, potentialHessianInv ψ y (b j)⟫ * ⟪b j, potentialHessian f y (b i)⟫) -
        ⟪potentialHessianInv ψ y (gradient ψ y +
          gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y), gradient f y⟫ := by
    rw [potentialGenerator_def, linearMap_trace_comp_eq_sum_inner _ _ b]
  rw [show potentialGenerator ψ f = fun y ↦
      (∑ i, ∑ j, ⟪b i, potentialHessianInv ψ y (b j)⟫ * ⟪b j, potentialHessian f y (b i)⟫) -
        ⟪potentialHessianInv ψ y (gradient ψ y +
          gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y), gradient f y⟫ from funext hpt]
  refine (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const.inner (hHinv (b j))).mul
      (continuous_const.inner (hHf.clm_apply continuous_const))).sub ?_
  exact continuous_inner_potentialHessianInv (hψ.of_le (by norm_num)) hpd
    (hgψ.add hglog) hgf

/-- The pulled-back Hessian-of-$V$ operator
$A(y) = \nabla^2\psi(y) \circ \nabla^2 V(\nabla\psi(y)) \circ \nabla^2\psi(y)$. -/
def momentMeasureA (V ψ : E → ℝ) (y : E) : E →ₗ[ℝ] E :=
  potentialHessian ψ y ∘ₗ potentialHessian V (gradient ψ y) ∘ₗ potentialHessian ψ y

/-- Definitional unfolding of `MeasureTheory.momentMeasureA`. -/
theorem momentMeasureA_def (V ψ : E → ℝ) (y : E) :
    momentMeasureA V ψ y =
      potentialHessian ψ y ∘ₗ potentialHessian V (gradient ψ y) ∘ₗ potentialHessian ψ y := rfl

@[simp, grind =]
theorem momentMeasureA_zero (ψ : E → ℝ) (y : E) : momentMeasureA 0 ψ y = 0 := by
  have h : potentialHessian (0 : E → ℝ) (gradient ψ y) = 0 := by
    ext v; simp [potentialHessian_apply, show gradient (0 : E → ℝ) = 0 from by ext; simp [gradient]]
  simp [momentMeasureA_def, h]

/-- `momentMeasureA` vanishes for constant outer potentials $V \equiv c$. -/
theorem momentMeasureA_const (c : ℝ) (ψ : E → ℝ) (y : E) :
    momentMeasureA (fun _ ↦ c) ψ y = 0 := by
  have h : potentialHessian (fun _ : E ↦ c) (gradient ψ y) = 0 := by
    ext v
    simp [potentialHessian_apply, show gradient (fun _ : E ↦ c) = 0 from by ext; simp [gradient]]
  simp [momentMeasureA_def, h]

private lemma potentialHessian_isSymmetric_at {V : E → ℝ} {x : E} (hV : ContDiffAt ℝ 2 V x) :
    (potentialHessian V x).IsSymmetric := fun u v ↦ by
  have hfd : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hgrad : HasFDerivAt (gradient V)
      (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ V) x)) x :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt).comp x hfd.hasFDerivAt
  have hval (a b : E) : ⟪potentialHessian V x a, b⟫ = fderiv ℝ (fderiv ℝ V) x a b := by
    rw [potentialHessian_apply, hgrad.fderiv, ContinuousLinearMap.comp_apply]
    change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ V) x a), b⟫ = _
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hval u v, real_inner_comm, hval v u]
  exact hV.isSymmSndFDerivAt (by simp) u v

/-- Self-adjointness of `momentMeasureA V ψ y` when $V$ is $C^2$ at $\nabla\psi(y)$ and
$\psi \in C^2(E)$. -/
theorem momentMeasureA_isSymmetric {V ψ : E → ℝ} {y : E} (hψ : ContDiff ℝ 2 ψ)
    (hV : ContDiffAt ℝ 2 V (gradient ψ y)) :
    (momentMeasureA V ψ y).IsSymmetric := fun u v ↦ by
  have hH := potentialHessian_isSymmetric hψ y
  have hHV := potentialHessian_isSymmetric_at hV
  simp only [momentMeasureA_def, LinearMap.comp_apply]
  rw [hH, hHV, ← hH]

private lemma deriv_line_convex_nonneg {V : E → ℝ} {U : Set E} (hU_open : IsOpen U)
    (hV_conv : ConvexOn ℝ U V) {x : E} (hx : x ∈ U) (hV : ContDiffAt ℝ 2 V x)
    (hV_near : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 V z) (w : E) :
    0 ≤ ⟪potentialHessian V x w, w⟫ := by
  have hc_line : ContinuousAt (fun t : ℝ ↦ x + t • w) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have ht0 : {t : ℝ | x + t • w ∈ U} ∈ 𝓝 (0 : ℝ) :=
    hc_line.preimage_mem_nhds (by simpa using hU_open.mem_nhds hx)
  have ht_near : {t : ℝ | ContDiffAt ℝ 1 V (x + t • w)} ∈ 𝓝 (0 : ℝ) :=
    hc_line.eventually (by simpa using hV_near)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht0 ht_near)
  let S : Set ℝ := Ioo (-ε) ε
  let γ : ℝ → E := fun t ↦ x + t • w
  let g : ℝ → ℝ := V ∘ γ
  have hS_sub (t : ℝ) (ht : t ∈ S) : γ t ∈ U ∧ ContDiffAt ℝ 1 V (γ t) := by
    have hmem : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact abs_lt.mpr ht
    exact hball hmem
  have hg_conv : ConvexOn ℝ S g := by
    refine ⟨convex_Ioo _ _, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have haff : γ (a * t₁ + b * t₂) = a • γ t₁ + b • γ t₂ := by
      dsimp only [γ]
      calc x + (a * t₁ + b * t₂) • w
          = (a + b) • x + (a * t₁ + b * t₂) • w := by rw [hab, one_smul]
        _ = a • (x + t₁ • w) + b • (x + t₂ • w) := by module
    change V (γ (a * t₁ + b * t₂)) ≤ a * V (γ t₁) + b * V (γ t₂)
    rw [haff]
    exact hV_conv.2 (hS_sub t₁ ht₁).1 (hS_sub t₂ ht₂).1 ha hb hab
  have hγ_deriv (t : ℝ) : HasDerivAt γ w t := by
    simpa [γ] using (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const w)
  have hg_deriv (t : ℝ) (ht : t ∈ S) : HasDerivAt g ⟪gradient V (γ t), w⟫ t := by
    have hV_fd : HasFDerivAt V (InnerProductSpace.toDual ℝ E (gradient V (γ t))) (γ t) := by
      simpa [gradient] using ((hS_sub t ht).2.differentiableAt one_ne_zero).hasFDerivAt
    simpa [g] using hV_fd.comp_hasDerivAt t (hγ_deriv t)
  have hmono : MonotoneOn (deriv g) S :=
    hg_conv.monotoneOn_deriv fun t ht ↦ (hg_deriv t ht).differentiableAt
  have hgr1 : ContDiffAt ℝ 1 (gradient V) x := contDiffAt_gradient_of_succ hV
  have hd_eq : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ ⟪gradient V (γ t), w⟫ := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
    exact (hg_deriv t ht).deriv
  have hdg_at : HasDerivAt (fun t ↦ ⟪gradient V (γ t), w⟫) ⟪potentialHessian V x w, w⟫ 0 := by
    have hγ0 : γ 0 = x := by simp [γ]
    have hg0_at : HasFDerivAt (gradient V) (fderiv ℝ (gradient V) x) (γ 0) := by
      rw [hγ0]; exact (hgr1.differentiableAt one_ne_zero).hasFDerivAt
    have hg0 := hg0_at.comp_hasDerivAt 0 (hγ_deriv 0)
    simpa [γ, potentialHessian_apply] using hg0.inner ℝ (hasDerivAt_const (0 : ℝ) w)
  have hdg0 : HasDerivAt (deriv g) ⟪potentialHessian V x w, w⟫ 0 :=
    hdg_at.congr_of_eventuallyEq hd_eq
  have h0S : (0 : ℝ) ∈ S := ⟨neg_lt_zero.mpr hε, hε⟩
  have htend := hdg0.tendsto_slope_zero_right
  have hpos_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (deriv g (0 + t) - deriv g 0) := by
    have hmem : S ∩ Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)) self_mem_nhdsWithin
    filter_upwards [hmem] with t ⟨htS, ht_pos⟩
    rw [zero_add, smul_eq_mul, inv_mul_eq_div]
    exact div_nonneg (sub_nonneg.mpr (hmono h0S htS ht_pos.le)) ht_pos.le
  exact ge_of_tendsto htend hpos_slope

/-- Nonnegativity of $\langle A(y) u, u\rangle$ when $V$ is convex on an open set $U$ containing
$\nabla\psi(y)$ and $C^2$ on $U$. -/
theorem inner_momentMeasureA_nonneg {V ψ : E → ℝ} {U : Set E} (hU_open : IsOpen U)
    (hV_conv : ConvexOn ℝ U V) (hV_diff : ContDiffOn ℝ 2 V U)
    (hψ : ContDiff ℝ 2 ψ) {y : E} (hy : gradient ψ y ∈ U) (u : E) :
    0 ≤ ⟪momentMeasureA V ψ y u, u⟫ := by
  rw [momentMeasureA_def, LinearMap.comp_apply, LinearMap.comp_apply,
    potentialHessian_isSymmetric hψ y]
  have hV_at : ContDiffAt ℝ 2 V (gradient ψ y) := hV_diff.contDiffAt (hU_open.mem_nhds hy)
  have hV_near : ∀ᶠ z in 𝓝 (gradient ψ y), ContDiffAt ℝ 1 V z := by
    filter_upwards [hU_open.mem_nhds hy] with z hz
    exact (hV_diff.contDiffAt (hU_open.mem_nhds hz)).of_le one_le_two
  exact deriv_line_convex_nonneg hU_open hV_conv hy hV_at hV_near (potentialHessian ψ y u)

/-- The curvature-drift operator $Q(y) \colon E \to_{\mathbb{R}} E$ defined coordinate-freely via
Riesz representation by
$$\langle Q(y) u, v\rangle = \mathrm{tr}\bigl(H(y)^{-1} (D_u H(y)) H(y)^{-1} (D_v H(y))\bigr).$$ -/
def momentMeasureQ (ψ : E → ℝ) (y : E) : E →ₗ[ℝ] E :=
  let L : E → (E →ₗ[ℝ] ℝ) := fun u ↦
    { toFun := fun v ↦ LinearMap.trace ℝ E
        (potentialHessianInv ψ y ∘ₗ (fderiv ℝ (fderiv ℝ (gradient ψ)) y u).toLinearMap ∘ₗ
          potentialHessianInv ψ y ∘ₗ (fderiv ℝ (fderiv ℝ (gradient ψ)) y v).toLinearMap)
      map_add' := fun v₁ v₂ ↦ by
        simp only [map_add, ContinuousLinearMap.toLinearMap_add, LinearMap.comp_add]
      map_smul' := fun c v ↦ by
        simp only [map_smul, ContinuousLinearMap.toLinearMap_smul, LinearMap.comp_smul,
          smul_eq_mul, RingHom.id_apply] }
  { toFun := fun u ↦ (InnerProductSpace.toDual ℝ E).symm (L u).toContinuousLinearMap
    map_add' := fun u₁ u₂ ↦ by
      apply ext_inner_right ℝ; intro v
      rw [inner_add_left, ← InnerProductSpace.toDual_apply_apply,
        ← InnerProductSpace.toDual_apply_apply, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply]
      simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        map_add, ContinuousLinearMap.toLinearMap_add, LinearMap.comp_add, LinearMap.add_comp]
    map_smul' := fun c u ↦ by
      apply ext_inner_right ℝ; intro v
      rw [inner_smul_left, RCLike.conj_to_real, ← InnerProductSpace.toDual_apply_apply,
        ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply]
      simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        map_smul, ContinuousLinearMap.toLinearMap_smul, LinearMap.comp_smul,
        LinearMap.smul_comp, smul_eq_mul, RingHom.id_apply] }

/-- Definitional bilinear pairing of `MeasureTheory.momentMeasureQ`. -/
theorem momentMeasureQ_def (ψ : E → ℝ) (y u v : E) :
    ⟪momentMeasureQ ψ y u, v⟫ = LinearMap.trace ℝ E
      (potentialHessianInv ψ y ∘ₗ (fderiv ℝ (fderiv ℝ (gradient ψ)) y u).toLinearMap ∘ₗ
        potentialHessianInv ψ y ∘ₗ (fderiv ℝ (fderiv ℝ (gradient ψ)) y v).toLinearMap) := by
  change ⟪(InnerProductSpace.toDual ℝ E).symm _, v⟫ = _
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

@[simp, grind =]
theorem momentMeasureQ_zero (y : E) : momentMeasureQ (0 : E → ℝ) y = 0 := by
  ext u; apply ext_inner_right ℝ; intro v
  have hgr : gradient (0 : E → ℝ) = 0 := by ext; simp [gradient]
  simp [momentMeasureQ_def, hgr]

/-- `momentMeasureQ` vanishes for constant potentials. -/
theorem momentMeasureQ_const (c : ℝ) (y : E) : momentMeasureQ (fun _ : E ↦ c) y = 0 := by
  ext u; apply ext_inner_right ℝ; intro v
  have hgr : gradient (fun _ : E ↦ c) = 0 := by ext; simp [gradient]
  simp [momentMeasureQ_def, hgr]

/-- Self-adjointness of `momentMeasureQ ψ y`. -/
theorem momentMeasureQ_isSymmetric (ψ : E → ℝ) (y : E) :
    (momentMeasureQ ψ y).IsSymmetric := fun u v ↦ by
  rw [momentMeasureQ_def, real_inner_comm, momentMeasureQ_def]
  simpa only [LinearMap.comp_assoc] using (LinearMap.trace_comp_comm'
    (potentialHessianInv ψ y ∘ₗ (fderiv ℝ (fderiv ℝ (gradient ψ)) y u).toLinearMap)
    (potentialHessianInv ψ y ∘ₗ (fderiv ℝ (fderiv ℝ (gradient ψ)) y v).toLinearMap)).symm

section IBPAndDrift

variable [MeasurableSpace E] [BorelSpace E]

private lemma integrable_potentialMeasure_of_hasCompactSupport {ψ h : E → ℝ}
    (hψ : Continuous ψ) (hh : Continuous h) (hsupp : HasCompactSupport h) :
    Integrable h (potentialMeasure ψ) := by
  have hmeas : Measurable (fun y : E ↦ ENNReal.ofReal (Real.exp (-ψ y))) :=
    (Real.continuous_exp.comp hψ.neg).measurable.ennreal_ofReal
  have hvol : Integrable (fun y ↦ Real.exp (-ψ y) * h y) volume :=
    ((Real.continuous_exp.comp hψ.neg).mul hh).integrable_of_hasCompactSupport hsupp.mul_left
  rw [potentialMeasure_def,
    integrable_withDensity_iff hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hvol.congr (ae_of_all _ fun y ↦
    by dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm])

/-- **Integration by parts for `potentialGenerator`**: for $\psi \in C^3(E)$ with
$\nabla^2\psi \succ 0$, $f \in C^2(E)$, and $g \in C_c^2(E)$,
$$\int_E g(y)\,(\mathcal{L}_\psi f)(y)\,\mathrm{d}\nu_\psi(y)
  = -\int_E \Gamma_\psi(f, g)(y)\,\mathrm{d}\nu_\psi(y).$$ -/
theorem integral_mul_potentialGenerator {ψ f g : E → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g) :
    ∫ y, g y * potentialGenerator ψ f y ∂(potentialMeasure ψ) =
      -∫ y, potentialCarreDuChamp ψ f g y ∂(potentialMeasure ψ) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hinv_c : ContDiff ℝ 1 (fun z : E ↦ Ring.inverse (fderiv ℝ (gradient ψ) z)) :=
    contDiff_ringInverse_hessCLM (k := 1) hψ hpd
  have hgr_f : ContDiff ℝ 1 (gradient f) :=
    contDiff_iff_contDiffAt.mpr fun z ↦
      contDiffAt_gradient_of_succ (k := 1) (hf.contDiffAt (x := z))
  have hHinv_field : ContDiff ℝ 1 (fun z ↦ potentialHessianInv ψ z (gradient f z)) := by
    have heq : (fun z ↦ potentialHessianInv ψ z (gradient f z)) =
        fun z ↦ Ring.inverse (fderiv ℝ (gradient ψ) z) (gradient f z) := funext fun z ↦
      (ringInverse_hessCLM_apply_eq hpd z (gradient f z)).symm
    rw [heq]; exact hinv_c.clm_apply hgr_f
  let u : E → E := fun z ↦ potentialHessianInv ψ z (gradient f z)
  let F : E → E := fun z ↦ g z • u z
  have hF_diff : ContDiff ℝ 1 F := (hg.of_le one_le_two).smul hHinv_field
  have hF_supp : HasCompactSupport F := hg_supp.smul_right
  have hibp := integral_inner_gradient_eq_trace_potentialMeasure_of_compact
    (ψ := ψ) (F := F) hψ1 hF_diff hF_supp
  let b := stdOrthonormalBasis ℝ E
  have hu_fd (y w : E) :
      fderiv ℝ u y w = fderiv ℝ (fun z ↦ potentialHessianInv ψ z (gradient f y)) y w +
        potentialHessianInv ψ y (potentialHessian f y w) := by
    have hinv_d : DifferentiableAt ℝ (fun z : E ↦ Ring.inverse (fderiv ℝ (gradient ψ) z)) y :=
      hinv_c.differentiable one_ne_zero y
    have h1 := DFunLike.congr_fun (fderiv_clm_apply hinv_d (hgr_f.differentiable one_ne_zero y)) w
    have heq1 : (fun z ↦ Ring.inverse (fderiv ℝ (gradient ψ) z) (gradient f z)) = u :=
      funext fun z ↦ ringInverse_hessCLM_apply_eq hpd z (gradient f z)
    have heq2 : (fun z ↦ Ring.inverse (fderiv ℝ (gradient ψ) z) (gradient f y)) =
        fun z ↦ potentialHessianInv ψ z (gradient f y) :=
      funext fun z ↦ ringInverse_hessCLM_apply_eq hpd z (gradient f y)
    rw [heq1] at h1
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at h1
    rw [← TauCeti.fderiv_clm_apply_const_apply hinv_d (gradient f y) w, heq2,
      ringInverse_hessCLM_apply_eq hpd y, ← potentialHessian_apply, add_comm] at h1
    exact h1
  have hpt (y : E) : LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap - ⟪F y, gradient ψ y⟫ =
      potentialCarreDuChamp ψ f g y + g y * potentialGenerator ψ f y := by
    have hF_fd : fderiv ℝ F y = g y • fderiv ℝ u y +
        (InnerProductSpace.toDual ℝ E (gradient g y)).smulRight (u y) := by
      have hg_fd : HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradient g y)) y := by
        simpa [gradient] using ((hg.of_le one_le_two).differentiable one_ne_zero y).hasFDerivAt
      exact (hg_fd.smul ((hHinv_field.differentiable one_ne_zero y).hasFDerivAt)).fderiv
    have htrF : LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap =
        ⟪u y, gradient g y⟫ + g y * LinearMap.trace ℝ E (fderiv ℝ u y).toLinearMap := by
      rw [hF_fd, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        map_add, map_smul, smul_eq_mul, add_comm]
      congr 1
      rw [clm_trace_eq_sum_inner' _ b]
      simp_rw [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
        inner_smul_right, mul_comm ⟪gradient g y, _⟫]
      simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner (u y) (gradient g y)
    have htru : LinearMap.trace ℝ E (fderiv ℝ u y).toLinearMap =
        -⟪potentialHessianInv ψ y (gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y),
            gradient f y⟫ +
          LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ potentialHessian f y) := by
      rw [clm_trace_eq_sum_inner' _ b]
      simp_rw [hu_fd y, inner_add_right, Finset.sum_add_distrib]
      congr 1
      · simpa only [real_inner_comm (b _)] using
          sum_inner_fderiv_potentialHessianInv_eq_neg hψ hpd b (gradient f y) y
      · rw [linearMap_trace_eq_sum_inner' _ b]; rfl
    have hsym_Hinv := potentialHessianInv_isSymmetric hψ2 y
    have hFg : ⟪F y, gradient ψ y⟫ =
        g y * ⟪potentialHessianInv ψ y (gradient ψ y), gradient f y⟫ := by
      rw [show F y = g y • u y from rfl, inner_smul_left, RCLike.conj_to_real]
      congr 1; dsimp only [u]; rw [hsym_Hinv, real_inner_comm]
    rw [htrF, htru, hFg, potentialCarreDuChamp_def, potentialGenerator_def]
    simp only [map_add, inner_add_left]
    change ⟪u y, gradient g y⟫ + g y * _ - _ = _
    dsimp only [u]; ring
  have hcont_g : Continuous (fun y ↦ g y * potentialGenerator ψ f y) :=
    hg.continuous.mul (continuous_potentialGenerator hψ hpd hf)
  have hint1 : Integrable (fun y ↦ g y * potentialGenerator ψ f y) (potentialMeasure ψ) :=
    integrable_potentialMeasure_of_hasCompactSupport hψ1.continuous hcont_g hg_supp.mul_right
  have hcont_Γ : Continuous (potentialCarreDuChamp ψ f g) := by
    have hgg : Continuous (gradient g) :=
      (contDiff_iff_contDiffAt.mpr fun z ↦
        contDiffAt_gradient_of_succ (k := 1) (hg.contDiffAt (x := z))).continuous
    exact continuous_inner_potentialHessianInv hψ2 hpd hgr_f.continuous hgg
  have hsupp_Γ : HasCompactSupport (potentialCarreDuChamp ψ f g) := by
    refine HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun y hy ↦ ?_
    by_contra hny
    have hdg : fderiv ℝ g y = 0 := fderiv_of_notMem_tsupport ℝ hny
    simp [potentialCarreDuChamp_def, gradient, hdg] at hy
  have hint2 : Integrable (potentialCarreDuChamp ψ f g) (potentialMeasure ψ) :=
    integrable_potentialMeasure_of_hasCompactSupport hψ1.continuous hcont_Γ hsupp_Γ
  have hzero : ∫ y, (potentialCarreDuChamp ψ f g y + g y * potentialGenerator ψ f y)
      ∂(potentialMeasure ψ) = 0 := by
    have hgrψ : Continuous (gradient ψ) :=
      (contDiff_iff_contDiffAt.mpr fun z ↦
        contDiffAt_gradient_of_succ (k := 2) (hψ.contDiffAt (x := z))).continuous
    have hsupp_inn : HasCompactSupport (fun y ↦ ⟪F y, gradient ψ y⟫) := by
      refine HasCompactSupport.of_support_subset_isCompact hF_supp.isCompact fun y hy ↦ ?_
      by_contra hny; simp [image_eq_zero_of_notMem_tsupport hny] at hy
    have hleft : Integrable (fun y ↦ ⟪F y, gradient ψ y⟫) (potentialMeasure ψ) :=
      integrable_potentialMeasure_of_hasCompactSupport hψ1.continuous
        (hF_diff.continuous.inner hgrψ) hsupp_inn
    have hint_sub : Integrable
        (fun y ↦ LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap - ⟪F y, gradient ψ y⟫)
        (potentialMeasure ψ) :=
      (hint2.add hint1).congr (ae_of_all _ fun y ↦ (hpt y).symm)
    have hright : Integrable (fun y ↦ LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap)
        (potentialMeasure ψ) :=
      (hint_sub.add hleft).congr (ae_of_all _ fun y ↦ sub_add_cancel _ _)
    calc ∫ y, (potentialCarreDuChamp ψ f g y + g y * potentialGenerator ψ f y) ∂(potentialMeasure ψ)
        = ∫ y, (LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap - ⟪F y, gradient ψ y⟫)
            ∂(potentialMeasure ψ) := integral_congr_ae (ae_of_all _ fun y ↦ (hpt y).symm)
      _ = ∫ y, LinearMap.trace ℝ E (fderiv ℝ F y).toLinearMap ∂(potentialMeasure ψ) -
            ∫ y, ⟪F y, gradient ψ y⟫ ∂(potentialMeasure ψ) := integral_sub hright hleft
      _ = 0 := by rw [hibp, sub_self]
  rw [integral_add hint2 hint1] at hzero
  linarith

/-- **Logarithmic Monge–Ampère identity**: under the moment-map hypotheses,
$$\psi(y) + \log\det(\nabla^2\psi(y)) = V(\nabla\psi(y)) \qquad \forall y \in E.$$ -/
theorem log_det_potentialHessian_eq_of_momentMap {K : Set E} {V ψ : E → ℝ}
    (hK_open : IsOpen K) (hV_cont : ContinuousOn V K) (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) =
      (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    (y : E) :
    ψ y + Real.log (potentialHessian ψ y).det = V (gradient ψ y) := by
  have hMA := mongeAmpere_eq_of_momentMap hK_open hV_cont hψ hpd hbij hpush y
  have hdet_pos : 0 < (potentialHessian ψ y).det := potentialHessian_det_pos hψ (hpd y)
  have hlog := congrArg Real.log hMA
  rw [Real.log_exp, Real.log_mul (Real.exp_ne_zero _) hdet_pos.ne', Real.log_exp] at hlog
  linarith

private lemma grad_add_log_det_eq {K U : Set E} {V ψ : E → ℝ}
    (hK_open : IsOpen K) (hU_open : IsOpen U) (hKU : K ⊆ U)
    (hV_diff : ContDiffOn ℝ 1 V U) (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) =
      (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    (y : E) :
    gradient ψ y + gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y =
      potentialHessian ψ y (gradient V (gradient ψ y)) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hfun : (fun z ↦ ψ z + Real.log (potentialHessian ψ z).det) = fun z ↦ V (gradient ψ z) :=
    funext (log_det_potentialHessian_eq_of_momentMap hK_open (hV_diff.continuousOn.mono hKU) hψ2
      hpd hbij hpush)
  have hψ_diff : DifferentiableAt ℝ ψ y := hψ2.differentiable (by norm_num) y
  have hlog_diff : DifferentiableAt ℝ (fun z ↦ Real.log (potentialHessian ψ z).det) y :=
    (hasFDerivAt_log_det_potentialHessian hψ hpd y).differentiableAt
  have hV_at : ContDiffAt ℝ 1 V (gradient ψ y) :=
    hV_diff.contDiffAt (hU_open.mem_nhds (hKU (hbij.mapsTo (mem_univ y))))
  have hgr_diff : DifferentiableAt ℝ (gradient ψ) y :=
    (contDiffAt_gradient_of_succ (k := 2) hψ.contDiffAt).differentiableAt (by norm_num)
  have hgrad_fd : HasFDerivAt (gradient ψ) (fderiv ℝ (gradient ψ) y) y := hgr_diff.hasFDerivAt
  have hV_fd : HasFDerivAt V (InnerProductSpace.toDual ℝ E (gradient V (gradient ψ y)))
      (gradient ψ y) := by
    simpa [gradient] using (hV_at.differentiableAt one_ne_zero).hasFDerivAt
  have hψ_fd' : HasFDerivAt ψ (InnerProductSpace.toDual ℝ E (gradient ψ y)) y := by
    simpa [gradient] using hψ_diff.hasFDerivAt
  have hlog_fd' :
      HasFDerivAt (fun z ↦ Real.log (potentialHessian ψ z).det)
        (InnerProductSpace.toDual ℝ E
          (gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y)) y := by
    simpa [gradient] using hlog_diff.hasFDerivAt
  have hLHS : HasFDerivAt (fun z ↦ ψ z + Real.log (potentialHessian ψ z).det)
      (InnerProductSpace.toDual ℝ E (gradient ψ y) +
        InnerProductSpace.toDual ℝ E
          (gradient (fun z ↦ Real.log (potentialHessian ψ z).det) y)) y :=
    hψ_fd'.add hlog_fd'
  have hRHS := hV_fd.comp y hgrad_fd
  rw [hfun] at hLHS
  have huniq := hLHS.unique hRHS
  apply ext_inner_right ℝ; intro w
  have hw := DFunLike.congr_fun huniq w
  simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply] at hw
  rw [inner_add_left, hw, ← potentialHessian_apply, potentialHessian_isSymmetric hψ2 y]

/-- **Monge–Ampère drift formula for `potentialGenerator`**:
$$\mathcal{L}_\psi f(y) = \mathrm{tr}\bigl((\nabla^2\psi(y))^{-1}\nabla^2 f(y)\bigr) -
  \langle \nabla V(\nabla\psi(y)), \nabla f(y)\rangle.$$ -/
theorem potentialGenerator_eq_of_momentMap {K U : Set E} {V ψ : E → ℝ}
    (hK_open : IsOpen K) (hU_open : IsOpen U) (hKU : K ⊆ U)
    (hV_diff : ContDiffOn ℝ 1 V U) (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) =
      (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    (f : E → ℝ) (y : E) :
    potentialGenerator ψ f y =
      LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ potentialHessian f y) -
        ⟪gradient V (gradient ψ y), gradient f y⟫ := by
  rw [potentialGenerator_def, grad_add_log_det_eq hK_open hU_open hKU hV_diff hψ hpd hbij hpush y]
  have hid := LinearMap.congr_fun
    (potentialHessianInv_comp_potentialHessian (injective_potentialHessian_of_pos (hpd y)))
    (gradient V (gradient ψ y))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid
  rw [hid]

/-- **Chen–Klartag pointwise PDE ($\mathcal{L}_\psi H + H = A + Q$)**: for open $K \subseteq U$
with $V \in C^2(U)$, $\psi \in C^4(E)$, $\nabla^2\psi \succ 0$, and
$(\nabla\psi)_* \nu_\psi = \mathbf{1}_K \mathrm{e}^{-V}$, every matrix entry $H_{uv}(y) =
\langle \nabla^2\psi(y) u, v\rangle$ satisfies
$$\mathcal{L}_\psi H_{uv}(y) + H_{uv}(y) = \langle A(y) u, v\rangle + \langle Q(y) u, v\rangle.$$ -/
theorem chenKlartagPDE {K U : Set E} {V ψ : E → ℝ}
    (hK_open : IsOpen K) (hU_open : IsOpen U) (hKU : K ⊆ U)
    (hV_diff : ContDiffOn ℝ 2 V U) (hψ : ContDiff ℝ 4 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) =
      (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    (u v y : E) :
    potentialGenerator ψ (fun z ↦ ⟪potentialHessian ψ z u, v⟫) y + ⟪potentialHessian ψ y u, v⟫ =
      ⟪momentMeasureA V ψ y u, v⟫ + ⟪momentMeasureQ ψ y u, v⟫ := by
  let f : E → ℝ := fun z ↦ ⟪potentialHessian ψ z u, v⟫
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hH_c2 : ContDiff ℝ 2 (fderiv ℝ (gradient ψ)) := hessCLM_contDiff (k := 2) hψ
  have hH_fd (z : E) : DifferentiableAt ℝ (fderiv ℝ (gradient ψ)) z :=
    (hH_c2.of_le one_le_two).differentiable one_ne_zero z
  have hD2H_fd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (gradient ψ))) y :=
    (hH_c2.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero y
  have hf_fd (z w : E) :
      fderiv ℝ f z w = ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) z w u, v⟫ := by
    change fderiv ℝ (fun a ↦ ⟪fderiv ℝ (gradient ψ) a u, v⟫) z w = _
    rw [fderiv_inner_apply ℝ ((hH_fd z).clm_apply (differentiableAt_const u))
        (differentiableAt_const v) w, fderiv_fun_const, Pi.zero_apply, zero_apply,
      inner_zero_right, zero_add, TauCeti.fderiv_clm_apply_const_apply (hH_fd z) u w]
  have hgrad_f (z : E) : gradient f z = fderiv ℝ (fderiv ℝ (gradient ψ)) z u v := by
    apply ext_inner_right ℝ; intro w
    rw [inner_gradient_left, hf_fd z w]
    exact ((fderiv_hessCLM_apply_symm hψ3 z w u v).2).trans
      ((fderiv_hessCLM_apply_symm hψ3 z u w v).1)
  have hgrad_f_eq : gradient f = fun z ↦ fderiv ℝ (fderiv ℝ (gradient ψ)) z u v :=
    funext hgrad_f
  have hcomm2 (x₁ x₂ z : E) :
      fderiv ℝ (fderiv ℝ (gradient ψ)) z x₁ x₂ = fderiv ℝ (fderiv ℝ (gradient ψ)) z x₂ x₁ := by
    apply ext_inner_right ℝ; intro w
    exact (fderiv_hessCLM_apply_symm hψ3 z x₁ x₂ w).2
  have hHess_f :
      potentialHessian f y = (fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient ψ))) y u v).toLinearMap := by
    ext a
    rw [potentialHessian_apply, hgrad_f_eq, TauCeti.fderiv_clm_apply_const_apply₂ hD2H_fd u v a]
    have h4 : fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient ψ))) y a u =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient ψ))) y u a :=
      (hH_c2.contDiffAt (x := y)).isSymmSndFDerivAt (by norm_num) a u
    have h5 : fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient ψ))) y u a v =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient ψ))) y u v a := by
      have heq : (fun z ↦ fderiv ℝ (fderiv ℝ (gradient ψ)) z a v) =
          fun z ↦ fderiv ℝ (fderiv ℝ (gradient ψ)) z v a := funext (hcomm2 a v)
      rw [← TauCeti.fderiv_clm_apply_const_apply₂ hD2H_fd a v u, heq,
        TauCeti.fderiv_clm_apply_const_apply₂ hD2H_fd v a u]
    exact (congrArg (fun L : E →L[ℝ] E ↦ L v) h4).trans h5
  let gL : E → ℝ := fun z ↦
    ⟪gradient ψ z, v⟫ +
      trCLM ((Ring.inverse (fderiv ℝ (gradient ψ) z)).comp
        (fderiv ℝ (fderiv ℝ (gradient ψ)) z v))
  let gR : E → ℝ := fun z ↦ ⟪gradient V (gradient ψ z), fderiv ℝ (gradient ψ) z v⟫
  have hgL_eq_gR : gL = gR := funext fun z ↦ by
    have h1 := congrArg (⟪·, v⟫) (grad_add_log_det_eq hK_open hU_open hKU
      (hV_diff.of_le one_le_two) hψ3 hpd hbij hpush z)
    have hlog : ⟪gradient (fun w ↦ Real.log (potentialHessian ψ w).det) z, v⟫ =
        trCLM ((Ring.inverse (fderiv ℝ (gradient ψ) z)).comp
          (fderiv ℝ (fderiv ℝ (gradient ψ)) z v)) := by
      rw [inner_gradient_left, (hasFDerivAt_log_det_potentialHessian hψ3 hpd z).fderiv,
        trCLM_apply, ContinuousLinearMap.toLinearMap_comp, ringInverse_hessCLM_eq (hpd z)]
      rfl
    have hsym := potentialHessian_isSymmetric hψ2 z
    dsimp only [gL, gR]; rw [inner_add_left, hlog] at h1
    rw [h1, ← potentialHessian_apply, hsym, potentialHessian_apply]
  have hRinv_d : DifferentiableAt ℝ (fun z : E ↦ Ring.inverse (fderiv ℝ (gradient ψ) z)) y :=
    (contDiff_ringInverse_hessCLM (k := 1) hψ3 hpd).differentiable one_ne_zero y
  have hD2Hv_d : DifferentiableAt ℝ (fun z : E ↦ fderiv ℝ (fderiv ℝ (gradient ψ)) z v) y :=
    hD2H_fd.clm_apply (differentiableAt_const v)
  have hM_d : DifferentiableAt ℝ
      (fun z : E ↦ (Ring.inverse (fderiv ℝ (gradient ψ) z)).comp
        (fderiv ℝ (fderiv ℝ (gradient ψ)) z v)) y := hRinv_d.clm_comp hD2Hv_d
  have hgrψ_d : DifferentiableAt ℝ (gradient ψ) y :=
    (contDiffAt_gradient_of_succ (k := 2)
      (hψ.contDiffAt.of_le (by norm_num))).differentiableAt (by norm_num)
  have hgL_val : fderiv ℝ gL y u =
      ⟪potentialHessian ψ y u, v⟫ +
        LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ potentialHessian f y) -
        ⟪momentMeasureQ ψ y u, v⟫ := by
    have htr_fd : HasFDerivAt
        (fun z ↦ trCLM ((Ring.inverse (fderiv ℝ (gradient ψ) z)).comp
          (fderiv ℝ (fderiv ℝ (gradient ψ)) z v)))
        (trCLM.comp (fderiv ℝ (fun z ↦ (Ring.inverse (fderiv ℝ (gradient ψ) z)).comp
          (fderiv ℝ (fderiv ℝ (gradient ψ)) z v)) y)) y := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.hasFDerivAt trCLM).comp y hM_d.hasFDerivAt
    have hinn_d : DifferentiableAt ℝ (fun z ↦ ⟪gradient ψ z, v⟫) y :=
      hgrψ_d.inner ℝ (differentiableAt_const v)
    rw [(hinn_d.hasFDerivAt.fun_add htr_fd).fderiv, add_apply,
      fderiv_inner_apply ℝ hgrψ_d (differentiableAt_const v) u, fderiv_fun_const,
      Pi.zero_apply, zero_apply, inner_zero_right, zero_add, ← potentialHessian_apply,
      ContinuousLinearMap.comp_apply, fderiv_clm_comp hRinv_d hD2Hv_d, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.compL_apply, trCLM_apply, ContinuousLinearMap.toLinearMap_add, map_add]
    have hterm1 : LinearMap.trace ℝ E ((Ring.inverse (fderiv ℝ (gradient ψ) y)).comp
          (fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ (gradient ψ)) z v) y u)).toLinearMap =
        LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ potentialHessian f y) := by
      rw [TauCeti.fderiv_clm_apply_const_apply hD2H_fd v u,
        ContinuousLinearMap.toLinearMap_comp, ringInverse_hessCLM_eq (hpd y), hHess_f]; rfl
    have hterm2 : LinearMap.trace ℝ E
          ((fderiv ℝ (fun z ↦ Ring.inverse (fderiv ℝ (gradient ψ) z)) y u).comp
            (fderiv ℝ (fderiv ℝ (gradient ψ)) y v)).toLinearMap =
        -⟪momentMeasureQ ψ y u, v⟫ := by
      rw [(hasFDerivAt_ringInverse_hessCLM hψ3 hpd y).fderiv, ContinuousLinearMap.comp_apply,
        neg_apply, ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.neg_comp,
        ContinuousLinearMap.toLinearMap_neg, map_neg, momentMeasureQ_def]
      rfl
    rw [hterm1, hterm2]; ring
  have hgrV_d : DifferentiableAt ℝ (gradient V) (gradient ψ y) :=
    (contDiffAt_gradient_of_succ (hV_diff.contDiffAt
      (hU_open.mem_nhds (hKU (hbij.mapsTo (mem_univ y)))))).differentiableAt one_ne_zero
  have hgrVc_fd : HasFDerivAt (fun z ↦ gradient V (gradient ψ z))
      ((fderiv ℝ (gradient V) (gradient ψ y)).comp (fderiv ℝ (gradient ψ) y)) y := by
    simpa [Function.comp_def] using hgrV_d.hasFDerivAt.comp y hgrψ_d.hasFDerivAt
  have hgR_val : fderiv ℝ gR y u =
      ⟪momentMeasureA V ψ y u, v⟫ + ⟪gradient V (gradient ψ y), gradient f y⟫ := by
    change fderiv ℝ (fun z ↦ ⟪gradient V (gradient ψ z), fderiv ℝ (gradient ψ) z v⟫) y u = _
    rw [fderiv_inner_apply ℝ hgrVc_fd.differentiableAt
        ((hH_fd y).clm_apply (differentiableAt_const v)) u,
      hgrVc_fd.fderiv, ContinuousLinearMap.comp_apply, ← potentialHessian_apply,
      ← potentialHessian_apply, TauCeti.fderiv_clm_apply_const_apply (hH_fd y) v u,
      ← hgrad_f y, add_comm]
    congr 1
    rw [momentMeasureA_def, LinearMap.comp_apply, LinearMap.comp_apply,
      potentialHessian_isSymmetric hψ2 y]; rfl
  have heq : fderiv ℝ gL y u = fderiv ℝ gR y u := by rw [hgL_eq_gR]
  rw [hgL_val, hgR_val] at heq
  rw [potentialGenerator_eq_of_momentMap hK_open hU_open hKU (hV_diff.of_le one_le_two) hψ3 hpd
    hbij hpush f y]
  change (LinearMap.trace ℝ E (potentialHessianInv ψ y ∘ₗ potentialHessian f y) -
      ⟪gradient V (gradient ψ y), gradient f y⟫) + ⟪potentialHessian ψ y u, v⟫ = _
  linarith

end IBPAndDrift
end GeneratorAndPDE
end MeasureTheory
