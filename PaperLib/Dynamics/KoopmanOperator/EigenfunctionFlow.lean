module

public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Flow Koopman Eigenfunctions and Forced Transport Identities

This module develops continuous-time Koopman composition operators, Lie-derivative Koopman
eigenfunctions along vector fields, exponential trajectory evolution laws, algebraic and
real-power closure properties, real/imaginary block decomposition for complex eigenfunctions,
forced transport path-integral identities, and concrete examples on `Fin 1 → ℝ`:

1. **Continuous-time Koopman flow operator (`Dynamics.koopmanFlowOp`)**: composition action
   $(K^t \psi)(x) := \psi(s(t, x))$ along a flow map $s : \mathbb{R} \to E \to E$, together with
   identity at $t = 0$ (`Dynamics.koopmanFlowOp_zero`) and contravariant semigroup composition
   $K^{a+b}\psi = K^b(K^a\psi)$ (`Dynamics.koopmanFlowOp_add`).
2. **Flow Koopman eigenfunctions (`Dynamics.IsFlowKoopmanEigenfunctionOn`,
   `Dynamics.IsFlowKoopmanEigenfunction`)**: infinitesimal Lie-derivative characterization
   $L_f \varphi(x) = \lambda \cdot \varphi(x)$ on a domain $U \subseteq E$ or globally on $E$.
3. **Exponential trajectory evolution laws
   (`Dynamics.IsFlowKoopmanEigenfunctionOn.apply_traj_eq_exp`,
   `Dynamics.IsFlowKoopmanEigenfunctionOn.apply_traj_eq_cexp`)**: along differentiable trajectories
   $\dot{x}(\tau) = f(x(\tau))$ remaining in $U$ over $[t_0, t_1]$, real and complex
   eigenfunctions evolve by $\varphi(x(t_1)) = e^{\lambda (t_1 - t_0)} \varphi(x(t_0))$.
4. **Eigenfunction algebra and real-power closure
   (`Dynamics.IsFlowKoopmanEigenfunctionOn.mul`, `Dynamics.IsFlowKoopmanEigenfunctionOn.pow`,
   `Dynamics.IsFlowKoopmanEigenfunctionOn.mul_pow`, `Dynamics.IsFlowKoopmanEigenfunctionOn.rpow`,
   `Dynamics.IsFlowKoopmanEigenfunctionOn.mul_rpow`)**: products, natural powers, monomials,
   and positive-locus real powers of flow Koopman eigenfunctions remain eigenfunctions with
   linearly combined eigenvalues.
5. **Complex-conjugate real/imaginary block decomposition
   (`Dynamics.IsFlowKoopmanEigenfunctionOn.re_im_lieDeriv`,
   `Dynamics.IsFlowKoopmanEigenfunctionOn.re_im`)**: decomposing
   $L_f \varphi = (\alpha + i\beta)\varphi$ into the $2 \times 2$ real rotation-dilation system
   for $\mathrm{Re}\,\varphi$ and $\mathrm{Im}\,\varphi$.
6. **Forced transport PDE and path-integral correction
   (`Dynamics.pathIntegralCorrection`, `Dynamics.forced_transport_pathIntegral_eq`,
   `Dynamics.forced_transport_tendsto_improperIntegral`)**: variation-of-constants representation
   $\eta(x) = e^{-\lambda T}\eta(x(T)) + \int_0^T e^{-\lambda \tau} g(x(\tau))\,d\tau$ for
   solutions of $L_f \eta - \lambda \eta = -g$ and its improper-integral limit as $T \to \infty$.
7. **Concrete examples on `Fin 1 → ℝ`**: linear scaling flow
   $\dot{x}_0 = a x_0$ with coordinate eigenfunction $\varphi(x) = x_0$, monomial and real-power
   eigenfunctions, and a damped forced transport example.

## Main declarations

* `Dynamics.koopmanFlowOp`, `Dynamics.koopmanFlowOp_def`, `Dynamics.koopmanFlowOp_apply`,
  `Dynamics.koopmanFlowOp_zero`, `Dynamics.koopmanFlowOp_add`.
* `Dynamics.IsFlowKoopmanEigenfunctionOn`, `Dynamics.isFlowKoopmanEigenfunctionOn_def`,
  `Dynamics.isFlowKoopmanEigenfunctionOn_iff`, `Dynamics.IsFlowKoopmanEigenfunction`,
  `Dynamics.isFlowKoopmanEigenfunction_def`, `Dynamics.isFlowKoopmanEigenfunction_iff`.
* `Dynamics.IsFlowKoopmanEigenfunctionOn.apply_traj_eq_exp`,
  `Dynamics.IsFlowKoopmanEigenfunctionOn.apply_traj_eq_cexp`.
* `Dynamics.IsFlowKoopmanEigenfunctionOn.mul`, `Dynamics.IsFlowKoopmanEigenfunctionOn.pow`,
  `Dynamics.IsFlowKoopmanEigenfunctionOn.mul_pow`, `Dynamics.IsFlowKoopmanEigenfunctionOn.rpow`,
  `Dynamics.IsFlowKoopmanEigenfunctionOn.mul_rpow`.
* `Dynamics.IsFlowKoopmanEigenfunctionOn.re_im_lieDeriv`,
  `Dynamics.IsFlowKoopmanEigenfunctionOn.re_im`.
* `Dynamics.pathIntegralCorrection`, `Dynamics.pathIntegralCorrection_def`,
  `Dynamics.forced_transport_pathIntegral_eq`,
  `Dynamics.forced_transport_tendsto_improperIntegral`.
* `Dynamics.scalingVectorField`, `Dynamics.scalingFlow`, `Dynamics.coordZeroObs`,
  `Dynamics.isFlowKoopmanEigenfunction_coordZeroObs`,
  `Dynamics.koopmanFlowOp_scalingFlow_coordZeroObs`,
  `Dynamics.isFlowKoopmanEigenfunction_coordZeroObs_pow`,
  `Dynamics.isFlowKoopmanEigenfunctionOn_coordZeroObs_rpow`,
  `Dynamics.scalingForcedTransport_tendsto`.
-/

public section

namespace Dynamics

/-! ### 1. Continuous-Time Koopman Flow Operator -/

section KoopmanFlowOp

variable {E F : Type*}

/-- The continuous-time Koopman composition operator $(K^t \psi)(x) := \psi(s(t, x))$ along a
flow map `s : ℝ → E → E` evaluated at time `t : ℝ`, observable `ψ : E → F`, and state `x : E`. -/
@[expose] def koopmanFlowOp (s : ℝ → E → E) (t : ℝ) (ψ : E → F) (x : E) : F :=
  ψ (s t x)

/-- Definitional unfolding of `Dynamics.koopmanFlowOp`. -/
theorem koopmanFlowOp_def (s : ℝ → E → E) (t : ℝ) (ψ : E → F) (x : E) :
    koopmanFlowOp s t ψ x = ψ (s t x) := rfl

/-- Pointwise evaluation of `Dynamics.koopmanFlowOp`. -/
@[simp, grind =]
theorem koopmanFlowOp_apply (s : ℝ → E → E) (t : ℝ) (ψ : E → F) (x : E) :
    koopmanFlowOp s t ψ x = ψ (s t x) := rfl

/-- At time `t = 0`, `Dynamics.koopmanFlowOp` acts as the identity when `s 0 x = x`. -/
theorem koopmanFlowOp_zero {s : ℝ → E → E} (hs0 : ∀ x, s 0 x = x) (ψ : E → F) (x : E) :
    koopmanFlowOp s 0 ψ x = ψ x := by
  simp [hs0]

/-- Contravariant semigroup law for `Dynamics.koopmanFlowOp`: when `s (a + b) x = s a (s b x)`,
`koopmanFlowOp s (a + b) ψ x = koopmanFlowOp s b (koopmanFlowOp s a ψ) x`. -/
theorem koopmanFlowOp_add {s : ℝ → E → E} (hs_add : ∀ a b x, s (a + b) x = s a (s b x))
    (a b : ℝ) (ψ : E → F) (x : E) :
    koopmanFlowOp s (a + b) ψ x = koopmanFlowOp s b (koopmanFlowOp s a ψ) x := by
  simp [hs_add]

end KoopmanFlowOp

/-! ### 2. Infinitesimal Flow Koopman Eigenfunctions -/

section EigenfunctionDefs

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] [SMul 𝕜 𝕜]

/-- An observable `φ : E → 𝕜` satisfies the **flow Koopman eigenfunction** equation on `U : Set E`
with eigenvalue `lam : 𝕜` along a vector field `f : E → E` if
`Dynamics.lieDeriv f φ x = lam • φ x` for every `x ∈ U`.

This predicate captures the pointwise Lie-derivative eigenspace equation (in particular, `φ = 0`
satisfies it for every `lam`, and differentiability of `φ` is kept as an explicit hypothesis in
trajectory and algebraic closure lemmas because `fderiv` defaults to `0` at points of
non-differentiability). -/
@[expose] def IsFlowKoopmanEigenfunctionOn (U : Set E) (f : E → E) (φ : E → 𝕜) (lam : 𝕜) : Prop :=
  ∀ x ∈ U, Dynamics.lieDeriv f φ x = lam • φ x

/-- Definitional unfolding of `Dynamics.IsFlowKoopmanEigenfunctionOn`. -/
theorem isFlowKoopmanEigenfunctionOn_def (U : Set E) (f : E → E) (φ : E → 𝕜) (lam : 𝕜) :
    IsFlowKoopmanEigenfunctionOn U f φ lam =
      (∀ x ∈ U, Dynamics.lieDeriv f φ x = lam • φ x) := rfl

/-- Characterization of `Dynamics.IsFlowKoopmanEigenfunctionOn`. -/
theorem isFlowKoopmanEigenfunctionOn_iff (U : Set E) (f : E → E) (φ : E → 𝕜) (lam : 𝕜) :
    IsFlowKoopmanEigenfunctionOn U f φ lam ↔
      ∀ x ∈ U, Dynamics.lieDeriv f φ x = lam • φ x := Iff.rfl

/-- An observable `φ : E → 𝕜` satisfies the global **flow Koopman eigenfunction** equation along
`f : E → E` with eigenvalue `lam : 𝕜` if it is a flow Koopman eigenfunction on `Set.univ`. -/
@[expose] def IsFlowKoopmanEigenfunction (f : E → E) (φ : E → 𝕜) (lam : 𝕜) : Prop :=
  IsFlowKoopmanEigenfunctionOn Set.univ f φ lam

/-- Definitional unfolding of `Dynamics.IsFlowKoopmanEigenfunction`. -/
theorem isFlowKoopmanEigenfunction_def (f : E → E) (φ : E → 𝕜) (lam : 𝕜) :
    IsFlowKoopmanEigenfunction f φ lam = IsFlowKoopmanEigenfunctionOn Set.univ f φ lam := rfl

/-- Characterization of `Dynamics.IsFlowKoopmanEigenfunction`. -/
theorem isFlowKoopmanEigenfunction_iff (f : E → E) (φ : E → 𝕜) (lam : 𝕜) :
    IsFlowKoopmanEigenfunction f φ lam ↔ ∀ x, Dynamics.lieDeriv f φ x = lam • φ x := by
  simp [IsFlowKoopmanEigenfunction, IsFlowKoopmanEigenfunctionOn]

/-- Restricting a flow Koopman eigenfunction to a subset `V ⊆ U`. -/
theorem IsFlowKoopmanEigenfunctionOn.mono {U V : Set E} {f : E → E} {φ : E → 𝕜} {lam : 𝕜}
    (hφ : IsFlowKoopmanEigenfunctionOn U f φ lam) (hVU : V ⊆ U) :
    IsFlowKoopmanEigenfunctionOn V f φ lam :=
  fun x hx ↦ hφ x (hVU hx)

/-- A global flow Koopman eigenfunction restricts to any domain `U : Set E`. -/
theorem IsFlowKoopmanEigenfunction.isFlowKoopmanEigenfunctionOn {f : E → E} {φ : E → 𝕜} {lam : 𝕜}
    (hφ : IsFlowKoopmanEigenfunction f φ lam) (U : Set E) :
    IsFlowKoopmanEigenfunctionOn U f φ lam :=
  fun x _ ↦ hφ x (Set.mem_univ x)

end EigenfunctionDefs

/-! ### 3. Exponential Trajectory Evolution Laws -/

section TrajectoryEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along any trajectory `x : ℝ → E` of `x'(τ) = f(x(τ))` remaining in `U` on `[t₀, t₁]`, a
real-valued flow Koopman eigenfunction `φ : E → ℝ` with eigenvalue `lam : ℝ` satisfies
`φ (x t₁) = Real.exp (lam * (t₁ - t₀)) * φ (x t₀)`. -/
theorem IsFlowKoopmanEigenfunctionOn.apply_traj_eq_exp
    {U : Set E} {f : E → E} {φ : E → ℝ} {lam : ℝ}
    (hφ : IsFlowKoopmanEigenfunctionOn U f φ lam) {x : ℝ → E} {t₀ t₁ : ℝ}
    (hx : ∀ τ ∈ Set.Icc t₀ t₁, x τ ∈ U ∧ DifferentiableAt ℝ φ (x τ) ∧ HasDerivAt x (f (x τ)) τ)
    (ht : t₀ ≤ t₁) :
    φ (x t₁) = Real.exp (lam * (t₁ - t₀)) * φ (x t₀) := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-lam * (τ - t₀)) * φ (x τ)
  have hg_deriv : ∀ τ ∈ Set.Icc t₀ t₁, HasDerivAt g 0 τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * (s - t₀)) (-lam * 1) τ :=
      ((hasDerivAt_id τ).sub_const t₀).const_mul (-lam)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * (s - t₀)))
        (Real.exp (-lam * (τ - t₀)) * (-lam * 1)) τ := hlin.exp
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ (x s)) (Dynamics.lieDeriv f φ (x τ)) τ :=
      Dynamics.hasDerivAt_comp_of_hasDerivAt (hx τ hτ).2.2 (hx τ hτ).2.1
    have hmul := hexp.mul hcomp
    have hzero : Real.exp (-lam * (τ - t₀)) * (-lam * 1) * φ (x τ) +
        Real.exp (-lam * (τ - t₀)) * Dynamics.lieDeriv f φ (x τ) = 0 := by
      rw [hφ (x τ) (hx τ hτ).1, smul_eq_mul]
      ring
    rwa [hzero] at hmul
  have hg_const : g t₁ = g t₀ := by
    rcases eq_or_lt_of_le ht with rfl | ht_lt
    · rfl
    · exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc t₀ t₁)
        (fun τ hτ ↦ (hg_deriv τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ by
          rw [((hg_deriv τ hτ).hasFDerivAt.hasFDerivWithinAt).fderivWithin
            (uniqueDiffOn_Icc ht_lt τ hτ), ContinuousLinearMap.toSpanSingleton_zero])
        (Set.right_mem_Icc.mpr ht) (Set.left_mem_Icc.mpr ht)
  have hg0 : g t₀ = φ (x t₀) := by simp [g]
  have hg1 : g t₁ = Real.exp (-lam * (t₁ - t₀)) * φ (x t₁) := rfl
  have heq : Real.exp (-lam * (t₁ - t₀)) * φ (x t₁) = φ (x t₀) := by
    rw [← hg1, hg_const, hg0]
  calc
    φ (x t₁) = (Real.exp (lam * (t₁ - t₀)) * Real.exp (-lam * (t₁ - t₀))) * φ (x t₁) := by
      rw [← Real.exp_add]
      have harg : lam * (t₁ - t₀) + -lam * (t₁ - t₀) = 0 := by ring
      rw [harg, Real.exp_zero, one_mul]
    _ = Real.exp (lam * (t₁ - t₀)) * (Real.exp (-lam * (t₁ - t₀)) * φ (x t₁)) := by ring
    _ = Real.exp (lam * (t₁ - t₀)) * φ (x t₀) := by rw [heq]

/-- Along any trajectory `x : ℝ → E` of `x'(τ) = f(x(τ))` remaining in `U` on `[t₀, t₁]`, a
complex-valued flow Koopman eigenfunction `φ : E → ℂ` with eigenvalue `lam : ℂ` satisfies
`φ (x t₁) = Complex.exp (lam * ((t₁ : ℂ) - (t₀ : ℂ))) * φ (x t₀)`. -/
theorem IsFlowKoopmanEigenfunctionOn.apply_traj_eq_cexp
    {U : Set E} {f : E → E} {φ : E → ℂ} {lam : ℂ}
    (hφ : IsFlowKoopmanEigenfunctionOn U f φ lam) {x : ℝ → E} {t₀ t₁ : ℝ}
    (hx : ∀ τ ∈ Set.Icc t₀ t₁, x τ ∈ U ∧ DifferentiableAt ℝ φ (x τ) ∧ HasDerivAt x (f (x τ)) τ)
    (ht : t₀ ≤ t₁) :
    φ (x t₁) = Complex.exp (lam * ((t₁ : ℂ) - (t₀ : ℂ))) * φ (x t₀) := by
  let g : ℝ → ℂ := fun τ ↦ Complex.exp (-lam * ((τ : ℂ) - (t₀ : ℂ))) * φ (x τ)
  have hg_deriv : ∀ τ ∈ Set.Icc t₀ t₁, HasDerivAt g 0 τ := by
    intro τ hτ
    have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 τ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id τ)
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * ((s : ℂ) - (t₀ : ℂ))) (-lam * 1) τ :=
      (hofReal.sub_const (t₀ : ℂ)).const_mul (-lam)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-lam * ((s : ℂ) - (t₀ : ℂ))))
        (Complex.exp (-lam * ((τ : ℂ) - (t₀ : ℂ))) * (-lam * 1)) τ := hlin.cexp
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ (x s)) (Dynamics.lieDeriv f φ (x τ)) τ :=
      Dynamics.hasDerivAt_comp_of_hasDerivAt (hx τ hτ).2.2 (hx τ hτ).2.1
    have hmul := hexp.mul hcomp
    have hzero : Complex.exp (-lam * ((τ : ℂ) - (t₀ : ℂ))) * (-lam * 1) * φ (x τ) +
        Complex.exp (-lam * ((τ : ℂ) - (t₀ : ℂ))) * Dynamics.lieDeriv f φ (x τ) = 0 := by
      rw [hφ (x τ) (hx τ hτ).1, smul_eq_mul]
      ring
    rwa [hzero] at hmul
  have hg_const : g t₁ = g t₀ := by
    rcases eq_or_lt_of_le ht with rfl | ht_lt
    · rfl
    · exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc t₀ t₁)
        (fun τ hτ ↦ (hg_deriv τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ by
          rw [((hg_deriv τ hτ).hasFDerivAt.hasFDerivWithinAt).fderivWithin
            (uniqueDiffOn_Icc ht_lt τ hτ), ContinuousLinearMap.toSpanSingleton_zero])
        (Set.right_mem_Icc.mpr ht) (Set.left_mem_Icc.mpr ht)
  have hg0 : g t₀ = φ (x t₀) := by simp [g]
  have hg1 : g t₁ = Complex.exp (-lam * ((t₁ : ℂ) - (t₀ : ℂ))) * φ (x t₁) := rfl
  have heq : Complex.exp (-lam * ((t₁ : ℂ) - (t₀ : ℂ))) * φ (x t₁) = φ (x t₀) := by
    rw [← hg1, hg_const, hg0]
  calc
    φ (x t₁) = (Complex.exp (lam * ((t₁ : ℂ) - (t₀ : ℂ))) *
        Complex.exp (-lam * ((t₁ : ℂ) - (t₀ : ℂ)))) * φ (x t₁) := by
      rw [← Complex.exp_add]
      have harg : lam * ((t₁ : ℂ) - (t₀ : ℂ)) + -lam * ((t₁ : ℂ) - (t₀ : ℂ)) = 0 := by ring
      rw [harg, Complex.exp_zero, one_mul]
    _ = Complex.exp (lam * ((t₁ : ℂ) - (t₀ : ℂ))) *
        (Complex.exp (-lam * ((t₁ : ℂ) - (t₀ : ℂ))) * φ (x t₁)) := by ring
    _ = Complex.exp (lam * ((t₁ : ℂ) - (t₀ : ℂ))) * φ (x t₀) := by rw [heq]

end TrajectoryEvolution

/-! ### 4. Eigenfunction Algebra and Real-Power Closure -/

section EigenfunctionAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma lieDeriv_fun_mul_comm {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {V : E → E} {φ ψ : E → 𝕜} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    Dynamics.lieDeriv V (fun y ↦ φ y * ψ y) x =
      Dynamics.lieDeriv V φ x * ψ x + φ x * Dynamics.lieDeriv V ψ x := by
  simp only [Dynamics.lieDeriv_def, fderiv_fun_mul hφ hψ, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma differentiableAt_fun_pow_alg {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {φ : E → 𝕜} {x : E} (hφ : DifferentiableAt ℝ φ x) :
    ∀ k : ℕ, DifferentiableAt ℝ (fun y ↦ φ y ^ k) x
  | 0 => by
    simpa only [pow_zero] using differentiableAt_const (1 : 𝕜)
  | k + 1 => by
    have hmul : DifferentiableAt ℝ (fun y ↦ φ y ^ k * φ y) x :=
      ((differentiableAt_fun_pow_alg hφ k).hasFDerivAt.fun_mul hφ.hasFDerivAt).differentiableAt
    simpa only [pow_succ] using hmul

/-- The pointwise product of two differentiable flow Koopman eigenfunctions (over `ℝ`, `ℂ`, or
any normed commutative `ℝ`-algebra) with eigenvalues `lam₁` and `lam₂` is a flow Koopman
eigenfunction with eigenvalue `lam₁ + lam₂`. -/
theorem IsFlowKoopmanEigenfunctionOn.mul {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {U : Set E} {f : E → E} {φ₁ φ₂ : E → 𝕜} {lam₁ lam₂ : 𝕜}
    (h₁ : IsFlowKoopmanEigenfunctionOn U f φ₁ lam₁)
    (h₂ : IsFlowKoopmanEigenfunctionOn U f φ₂ lam₂)
    (hd₁ : ∀ x ∈ U, DifferentiableAt ℝ φ₁ x) (hd₂ : ∀ x ∈ U, DifferentiableAt ℝ φ₂ x) :
    IsFlowKoopmanEigenfunctionOn U f (fun x ↦ φ₁ x * φ₂ x) (lam₁ + lam₂) := by
  intro x hx
  rw [lieDeriv_fun_mul_comm (hd₁ x hx) (hd₂ x hx), h₁ x hx, h₂ x hx, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The `k`-th natural power of a differentiable flow Koopman eigenfunction (over `ℝ`, `ℂ`, or
any normed commutative `ℝ`-algebra) with eigenvalue `lam` is a flow Koopman eigenfunction with
eigenvalue `(k : 𝕜) * lam`. -/
theorem IsFlowKoopmanEigenfunctionOn.pow {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {U : Set E} {f : E → E} {φ : E → 𝕜} {lam : 𝕜}
    (hφ : IsFlowKoopmanEigenfunctionOn U f φ lam) (k : ℕ)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ φ x) :
    IsFlowKoopmanEigenfunctionOn U f (fun x ↦ φ x ^ k) ((k : 𝕜) * lam) := by
  induction k with
  | zero =>
    intro x _
    simp
  | succ m ih =>
    have hmul := ih.mul hφ (fun x hx ↦ differentiableAt_fun_pow_alg (hd x hx) m) hd
    have hfun : (fun x ↦ φ x ^ (m + 1)) = fun x ↦ φ x ^ m * φ x := by
      funext x
      exact pow_succ (φ x) m
    have heig : (((m + 1 : ℕ) : 𝕜) * lam) = (m : 𝕜) * lam + lam := by
      push_cast
      ring
    rw [hfun, heig]
    exact hmul

/-- Monomial product `fun x ↦ φ₁ x ^ k₁ * φ₂ x ^ k₂` of two differentiable flow Koopman
eigenfunctions has eigenvalue `(k₁ : 𝕜) * lam₁ + (k₂ : 𝕜) * lam₂`. -/
theorem IsFlowKoopmanEigenfunctionOn.mul_pow {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]
    {U : Set E} {f : E → E} {φ₁ φ₂ : E → 𝕜} {lam₁ lam₂ : 𝕜}
    (h₁ : IsFlowKoopmanEigenfunctionOn U f φ₁ lam₁)
    (h₂ : IsFlowKoopmanEigenfunctionOn U f φ₂ lam₂) (k₁ k₂ : ℕ)
    (hd₁ : ∀ x ∈ U, DifferentiableAt ℝ φ₁ x) (hd₂ : ∀ x ∈ U, DifferentiableAt ℝ φ₂ x) :
    IsFlowKoopmanEigenfunctionOn U f (fun x ↦ φ₁ x ^ k₁ * φ₂ x ^ k₂)
      ((k₁ : 𝕜) * lam₁ + (k₂ : 𝕜) * lam₂) :=
  (h₁.pow k₁ hd₁).mul (h₂.pow k₂ hd₂)
    (fun x hx ↦ differentiableAt_fun_pow_alg (hd₁ x hx) k₁)
    (fun x hx ↦ differentiableAt_fun_pow_alg (hd₂ x hx) k₂)

/-- Real power `fun x ↦ φ x ^ k` (`k : ℝ`) of a strictly positive real flow Koopman eigenfunction
with eigenvalue `lam` is a flow Koopman eigenfunction with eigenvalue `k * lam`. -/
theorem IsFlowKoopmanEigenfunctionOn.rpow
    {U : Set E} {f : E → E} {φ : E → ℝ} {lam : ℝ}
    (hφ : IsFlowKoopmanEigenfunctionOn U f φ lam) (k : ℝ)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ φ x) (hpos : ∀ x ∈ U, 0 < φ x) :
    IsFlowKoopmanEigenfunctionOn U f (fun x ↦ φ x ^ k) (k * lam) := by
  intro x hx
  have hrp : HasDerivAt (fun t : ℝ ↦ t ^ k) (k * φ x ^ (k - 1)) (φ x) :=
    Real.hasDerivAt_rpow_const (Or.inl (hpos x hx).ne')
  have hcomp : HasFDerivAt (fun y ↦ φ y ^ k) ((k * φ x ^ (k - 1)) • fderiv ℝ φ x) x :=
    hrp.comp_hasFDerivAt x (hd x hx).hasFDerivAt
  rw [Dynamics.lieDeriv_def, hcomp.fderiv, smul_apply, ← Dynamics.lieDeriv_def,
    hφ x hx, smul_eq_mul, smul_eq_mul]
  have hpow : φ x ^ (k - 1) * φ x = φ x ^ k := by
    rw [Real.rpow_sub_one (hpos x hx).ne', div_mul_cancel₀ _ (hpos x hx).ne']
  calc
    (k * φ x ^ (k - 1)) * (lam * φ x) = (k * lam) * (φ x ^ (k - 1) * φ x) := by ring
    _ = (k * lam) * φ x ^ k := by rw [hpow]

/-- Real-power product `fun x ↦ φ₁ x ^ k₁ * φ₂ x ^ k₂` (`k₁ k₂ : ℝ`) of two strictly positive
real flow Koopman eigenfunctions has eigenvalue `k₁ * lam₁ + k₂ * lam₂`. -/
theorem IsFlowKoopmanEigenfunctionOn.mul_rpow
    {U : Set E} {f : E → E} {φ₁ φ₂ : E → ℝ} {lam₁ lam₂ : ℝ}
    (h₁ : IsFlowKoopmanEigenfunctionOn U f φ₁ lam₁)
    (h₂ : IsFlowKoopmanEigenfunctionOn U f φ₂ lam₂) (k₁ k₂ : ℝ)
    (hd₁ : ∀ x ∈ U, DifferentiableAt ℝ φ₁ x) (hd₂ : ∀ x ∈ U, DifferentiableAt ℝ φ₂ x)
    (hpos : ∀ x ∈ U, 0 < φ₁ x ∧ 0 < φ₂ x) :
    IsFlowKoopmanEigenfunctionOn U f (fun x ↦ φ₁ x ^ k₁ * φ₂ x ^ k₂) (k₁ * lam₁ + k₂ * lam₂) := by
  refine (h₁.rpow k₁ hd₁ (fun x hx ↦ (hpos x hx).1)).mul
    (h₂.rpow k₂ hd₂ (fun x hx ↦ (hpos x hx).2)) ?_ ?_
  · intro x hx
    exact ((Real.hasDerivAt_rpow_const (Or.inl (hpos x hx).1.ne')).comp_hasFDerivAt x
      (hd₁ x hx).hasFDerivAt).differentiableAt
  · intro x hx
    exact ((Real.hasDerivAt_rpow_const (Or.inl (hpos x hx).2.ne')).comp_hasFDerivAt x
      (hd₂ x hx).hasFDerivAt).differentiableAt

end EigenfunctionAlgebra

/-! ### 5. Complex-Conjugate Real/Imaginary Block Decomposition -/

section RealImagDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise real and imaginary Lie-derivative decomposition for a complex observable `φ : E → ℂ`
satisfying `Dynamics.lieDeriv f φ x = (α + β * Complex.I) * φ x`:
`L_f (Re φ)(x) = α (Re φ)(x) - β (Im φ)(x)` and `L_f (Im φ)(x) = β (Re φ)(x) + α (Im φ)(x)`. -/
theorem IsFlowKoopmanEigenfunctionOn.re_im_lieDeriv
    {f : E → E} {φ : E → ℂ} {x : E} {α β : ℝ}
    (hφ : Dynamics.lieDeriv f φ x = ((α : ℂ) + (β : ℂ) * Complex.I) * φ x)
    (hdiff : DifferentiableAt ℝ φ x) :
    Dynamics.lieDeriv f (fun y ↦ (φ y).re) x = α * (φ x).re - β * (φ x).im ∧
      Dynamics.lieDeriv f (fun y ↦ (φ y).im) x = β * (φ x).re + α * (φ x).im := by
  have hre_fderiv : fderiv ℝ (fun y ↦ (φ y).re) x = Complex.reCLM.comp (fderiv ℝ φ x) :=
    (Complex.reCLM.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have him_fderiv : fderiv ℝ (fun y ↦ (φ y).im) x = Complex.imCLM.comp (fderiv ℝ φ x) :=
    (Complex.imCLM.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have hre : Dynamics.lieDeriv f (fun y ↦ (φ y).re) x = (Dynamics.lieDeriv f φ x).re := by
    rw [Dynamics.lieDeriv_def, hre_fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ← Dynamics.lieDeriv_def]
  have him : Dynamics.lieDeriv f (fun y ↦ (φ y).im) x = (Dynamics.lieDeriv f φ x).im := by
    rw [Dynamics.lieDeriv_def, him_fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
      ← Dynamics.lieDeriv_def]
  refine ⟨?_, ?_⟩
  · rw [hre, hφ]
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  · rw [him, hφ]
    simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring

/-- Domain-wide real and imaginary Lie-derivative block system for a complex flow Koopman
eigenfunction on `U : Set E` with eigenvalue `α + β * Complex.I`. -/
theorem IsFlowKoopmanEigenfunctionOn.re_im
    {U : Set E} {f : E → E} {φ : E → ℂ} {α β : ℝ}
    (hφ : IsFlowKoopmanEigenfunctionOn U f φ ((α : ℂ) + (β : ℂ) * Complex.I))
    (hdiff : ∀ x ∈ U, DifferentiableAt ℝ φ x) :
    ∀ x ∈ U,
      Dynamics.lieDeriv f (fun y ↦ (φ y).re) x = α * (φ x).re - β * (φ x).im ∧
        Dynamics.lieDeriv f (fun y ↦ (φ y).im) x = β * (φ x).re + α * (φ x).im :=
  fun x hx ↦ IsFlowKoopmanEigenfunctionOn.re_im_lieDeriv (hφ x hx) (hdiff x hx)

end RealImagDecomposition

/-! ### 6. Forced Transport PDE and Path-Integral Correction Identity -/

section ForcedTransportDef

variable {E : Type*}

/-- Path-integral forcing correction along a flow `s : ℝ → E → E` over `[0, T]` with decay
exponent `lam : ℝ`: $\int_0^T e^{-\lambda \tau} g(s(\tau, x))\,d\tau$. -/
@[expose] noncomputable def pathIntegralCorrection (g : E → ℝ) (s : ℝ → E → E) (lam T : ℝ) (x : E) :
    ℝ :=
  ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * g (s τ x)

/-- Definitional unfolding of `Dynamics.pathIntegralCorrection`. -/
theorem pathIntegralCorrection_def (g : E → ℝ) (s : ℝ → E → E) (lam T : ℝ) (x : E) :
    pathIntegralCorrection g s lam T x =
      ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * g (s τ x) := rfl

/-- At horizon `T = 0`, `Dynamics.pathIntegralCorrection` vanishes. -/
@[simp, grind =]
theorem pathIntegralCorrection_zero (g : E → ℝ) (s : ℝ → E → E) (lam : ℝ) (x : E) :
    pathIntegralCorrection g s lam 0 x = 0 := by
  simp [pathIntegralCorrection_def]

/-- Improper-integral convergence for the forced transport path integral as `T → +∞` whenever
the boundary term `Real.exp (-lam * T) * η (x_traj T)` decays to `0`. -/
theorem forced_transport_tendsto_improperIntegral
    {η g : E → ℝ} {lam : ℝ} {x : E} {x_traj : ℝ → E}
    (h_fin : ∀ T : ℝ, 0 ≤ T →
      η x = Real.exp (-lam * T) * η (x_traj T) +
        ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * g (x_traj τ))
    (h_decay : Filter.Tendsto (fun T ↦ Real.exp (-lam * T) * η (x_traj T))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun T ↦ ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * g (x_traj τ))
      Filter.atTop (nhds (η x)) := by
  have hev : (fun T ↦ ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * g (x_traj τ)) =ᶠ[Filter.atTop]
      fun T ↦ η x - Real.exp (-lam * T) * η (x_traj T) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    linarith [h_fin T hT]
  have hlim : Filter.Tendsto (fun T ↦ η x - Real.exp (-lam * T) * η (x_traj T))
      Filter.atTop (nhds (η x)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h_decay
  exact hlim.congr' hev.symm

end ForcedTransportDef

section ForcedTransportPDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-time path-integral representation for solutions of the forced transport equation
`L_f η - lam * η = -g` along a trajectory `x_traj` starting at `x_traj 0 = x`:
`η x = Real.exp (-lam * T) * η (x_traj T) + ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * g (x_traj τ)`.
-/
theorem forced_transport_pathIntegral_eq
    {U : Set E} {f : E → E} {η g : E → ℝ} {lam T : ℝ} {x : E} {x_traj : ℝ → E}
    (hT : 0 ≤ T) (hx0 : x_traj 0 = x)
    (hx : ∀ τ ∈ Set.Icc 0 T,
      x_traj τ ∈ U ∧ DifferentiableAt ℝ η (x_traj τ) ∧ HasDerivAt x_traj (f (x_traj τ)) τ)
    (hg_cont : ContinuousOn g U) (hx_cont : ContinuousOn (fun τ ↦ x_traj τ) (Set.Icc 0 T))
    (hpde : ∀ y ∈ U, Dynamics.lieDeriv f η y - lam * η y = -g y) :
    η x = Real.exp (-lam * T) * η (x_traj T) +
      ∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * g (x_traj τ) := by
  let F : ℝ → ℝ := fun τ ↦ Real.exp (-lam * τ) * η (x_traj τ)
  let F' : ℝ → ℝ := fun τ ↦ -(Real.exp (-lam * τ) * g (x_traj τ))
  have hF_deriv : ∀ τ ∈ Set.uIcc 0 T, HasDerivAt F (F' τ) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le hT] at hτ
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam * 1) τ :=
      (hasDerivAt_id τ).const_mul (-lam)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s))
        (Real.exp (-lam * τ) * (-lam * 1)) τ := hlin.exp
    have hcomp : HasDerivAt (fun s : ℝ ↦ η (x_traj s)) (Dynamics.lieDeriv f η (x_traj τ)) τ :=
      Dynamics.hasDerivAt_comp_of_hasDerivAt (hx τ hτ).2.2 (hx τ hτ).2.1
    have hmul := hexp.mul hcomp
    have hid : Real.exp (-lam * τ) * (-lam * 1) * η (x_traj τ) +
        Real.exp (-lam * τ) * Dynamics.lieDeriv f η (x_traj τ) = F' τ := by
      have hp := hpde (x_traj τ) (hx τ hτ).1
      calc
        Real.exp (-lam * τ) * (-lam * 1) * η (x_traj τ) +
            Real.exp (-lam * τ) * Dynamics.lieDeriv f η (x_traj τ)
          = Real.exp (-lam * τ) * (Dynamics.lieDeriv f η (x_traj τ) - lam * η (x_traj τ)) := by
            ring
        _ = Real.exp (-lam * τ) * (-g (x_traj τ)) := by rw [hp]
        _ = F' τ := by simp [F']
    rwa [hid] at hmul
  have hF'_int : IntervalIntegrable F' MeasureTheory.volume 0 T := by
    have hg_comp : ContinuousOn (fun τ ↦ g (x_traj τ)) (Set.Icc 0 T) :=
      hg_cont.comp hx_cont (fun τ hτ ↦ (hx τ hτ).1)
    have hexp_cont : ContinuousOn (fun τ : ℝ ↦ Real.exp (-lam * τ)) (Set.Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hcont : ContinuousOn F' (Set.Icc 0 T) := (hexp_cont.mul hg_comp).neg
    exact hcont.intervalIntegrable_of_Icc hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
  have hneg : ∫ τ in (0 : ℝ)..T, F' τ =
      -(∫ τ in (0 : ℝ)..T, Real.exp (-lam * τ) * g (x_traj τ)) :=
    intervalIntegral.integral_neg
  have hF0 : F 0 = η x := by simp [F, hx0]
  have hFT : F T = Real.exp (-lam * T) * η (x_traj T) := rfl
  linarith

end ForcedTransportPDE

/-! ### 7. Concrete Examples on `Fin 1 → ℝ` -/

section FinOneWitnesses

/-- Linear scaling vector field `f(x₀) = a x₀` on `Fin 1 → ℝ`. -/
@[expose] def scalingVectorField (a : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ a * x 0

/-- Exact flow map `s(t, x₀) = e^{a t} x₀` of `Dynamics.scalingVectorField` on `Fin 1 → ℝ`. -/
@[expose] noncomputable def scalingFlow (a t : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ Real.exp (a * t) * x 0

/-- First-coordinate observable `φ(x) = x₀` on `Fin 1 → ℝ`. -/
@[expose] def coordZeroObs (x : Fin 1 → ℝ) : ℝ := x 0

/-- Identity at `t = 0` for `Dynamics.scalingFlow`. -/
theorem scalingFlow_zero (a : ℝ) (x : Fin 1 → ℝ) : scalingFlow a 0 x = x := by
  funext i
  fin_cases i
  simp [scalingFlow]

/-- Group law `scalingFlow a (t₁ + t₂) x = scalingFlow a t₁ (scalingFlow a t₂ x)`. -/
theorem scalingFlow_add (a t₁ t₂ : ℝ) (x : Fin 1 → ℝ) :
    scalingFlow a (t₁ + t₂) x = scalingFlow a t₁ (scalingFlow a t₂ x) := by
  funext i
  fin_cases i
  simp [scalingFlow, mul_add, Real.exp_add, mul_assoc]

/-- Trajectory derivative `d/dt scalingFlow a t x = scalingVectorField a (scalingFlow a t x)`. -/
theorem hasDerivAt_scalingFlow (a t : ℝ) (x : Fin 1 → ℝ) :
    HasDerivAt (fun τ ↦ scalingFlow a τ x) (scalingVectorField a (scalingFlow a t x)) t := by
  have h0 : HasDerivAt (fun τ ↦ scalingFlow a τ x 0)
      (scalingVectorField a (scalingFlow a t x) 0) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ a * τ) (a * 1) t := (hasDerivAt_id t).const_mul a
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (a * τ) * x 0)
        ((Real.exp (a * t) * (a * 1)) * x 0) t := hlin.exp.mul_const (x 0)
    have hval : (Real.exp (a * t) * (a * 1)) * x 0 =
        scalingVectorField a (scalingFlow a t x) 0 := by
      simp only [scalingVectorField, scalingFlow]
      ring
    rwa [hval] at hexp
  have hfderiv : HasFDerivAt (fun τ ↦ scalingFlow a τ x)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (scalingVectorField a (scalingFlow a t x) 0)) t :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      exact h0.hasFDerivAt
  convert hfderiv.hasDerivAt using 1
  funext i
  fin_cases i
  simp

/-- `coordZeroObs` is a global flow Koopman eigenfunction of `scalingVectorField a` with
eigenvalue `a`. -/
theorem isFlowKoopmanEigenfunction_coordZeroObs (a : ℝ) :
    IsFlowKoopmanEigenfunction (scalingVectorField a) coordZeroObs a := by
  intro x _
  change Dynamics.lieDeriv (scalingVectorField a) (fun y : Fin 1 → ℝ ↦ y 0) x = a • x 0
  rw [Dynamics.lieDeriv_apply, scalingVectorField, smul_eq_mul]

/-- Koopman flow action on `coordZeroObs` along `scalingFlow a` scales by `Real.exp (a * t)`. -/
theorem koopmanFlowOp_scalingFlow_coordZeroObs (a t : ℝ) (x : Fin 1 → ℝ) :
    koopmanFlowOp (scalingFlow a) t coordZeroObs x = Real.exp (a * t) * coordZeroObs x := rfl

/-- Monomial Koopman eigenfunctions `x ↦ x 0 ^ k` of `scalingVectorField a` with eigenvalue
`(k : ℝ) * a`. -/
theorem isFlowKoopmanEigenfunction_coordZeroObs_pow (a : ℝ) (k : ℕ) :
    IsFlowKoopmanEigenfunction (scalingVectorField a) (fun x : Fin 1 → ℝ ↦ x 0 ^ k)
      ((k : ℝ) * a) := by
  have hd : ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)), DifferentiableAt ℝ coordZeroObs x := fun x _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).differentiableAt
  exact (isFlowKoopmanEigenfunction_coordZeroObs a).pow k hd

/-- Real-power Koopman eigenfunctions `x ↦ x 0 ^ k` (`k : ℝ`) on the positive half-line
`{x : Fin 1 → ℝ | 0 < x 0}` with eigenvalue `k * a`. -/
theorem isFlowKoopmanEigenfunctionOn_coordZeroObs_rpow (a k : ℝ) :
    IsFlowKoopmanEigenfunctionOn {x : Fin 1 → ℝ | 0 < x 0}
      (scalingVectorField a) (fun x : Fin 1 → ℝ ↦ x 0 ^ k) (k * a) := by
  have hd : ∀ x ∈ ({x : Fin 1 → ℝ | 0 < x 0} : Set (Fin 1 → ℝ)),
      DifferentiableAt ℝ coordZeroObs x := fun x _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).differentiableAt
  exact ((isFlowKoopmanEigenfunction_coordZeroObs a).isFlowKoopmanEigenfunctionOn _).rpow
    k hd (fun _ hx ↦ hx)

/-- For the damped scaling flow `f(x₀) = -x₀`, `λ = 1`, forcing `g(x₀) = x₀`, and solution
`η(x₀) = (1 / 2) x₀`, the improper path integral `∫₀ᵀ e^{-τ} (e^{-τ} x₀) dτ` converges to
`η(x) = (1 / 2) x₀` as `T → +∞`. -/
theorem scalingForcedTransport_tendsto (x : Fin 1 → ℝ) :
    Filter.Tendsto
      (fun T ↦ ∫ τ in (0 : ℝ)..T, Real.exp (-1 * τ) * coordZeroObs (scalingFlow (-1) τ x))
      Filter.atTop (nhds ((1 / 2 : ℝ) * coordZeroObs x)) := by
  let η : (Fin 1 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * y 0
  have hη_diff : ∀ y : Fin 1 → ℝ, DifferentiableAt ℝ η y := fun y ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
      (0 : Fin 1)).differentiableAt).const_mul (1 / 2 : ℝ)
  have h_fin : ∀ T : ℝ, 0 ≤ T →
      η x = Real.exp (-1 * T) * η (scalingFlow (-1) T x) +
        ∫ τ in (0 : ℝ)..T, Real.exp (-1 * τ) * coordZeroObs (scalingFlow (-1) τ x) := by
    intro T hT
    refine forced_transport_pathIntegral_eq (U := Set.univ) (f := scalingVectorField (-1))
      (η := η) (g := coordZeroObs) (lam := 1) (x_traj := fun τ ↦ scalingFlow (-1) τ x)
      hT (scalingFlow_zero (-1) x) ?_ ?_ ?_ ?_
    · intro τ _
      exact ⟨Set.mem_univ _, hη_diff _, hasDerivAt_scalingFlow (-1) τ x⟩
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
        (0 : Fin 1)).continuous.continuousOn
    · refine continuousOn_pi.mpr fun i ↦ ?_
      fin_cases i
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).continuousOn
    · intro y _
      have hlie : Dynamics.lieDeriv (scalingVectorField (-1)) η y = -(1 / 2 : ℝ) * y 0 := by
        change Dynamics.lieDeriv (scalingVectorField (-1))
          (fun z : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * z 0) y = -(1 / 2 : ℝ) * y 0
        rw [Dynamics.lieDeriv_fun_const_mul, Dynamics.lieDeriv_apply]
        simp only [scalingVectorField]
        ring
      simp only [η, coordZeroObs, hlie]
      ring
  have h_decay : Filter.Tendsto (fun T ↦ Real.exp (-1 * T) * η (scalingFlow (-1) T x))
      Filter.atTop (nhds 0) := by
    have heq : (fun T ↦ Real.exp (-1 * T) * η (scalingFlow (-1) T x)) =
        fun T ↦ ((1 / 2 : ℝ) * x 0) * Real.exp (-2 * T) := by
      funext T
      simp only [η, scalingFlow]
      calc
        Real.exp (-1 * T) * ((1 / 2 : ℝ) * (Real.exp (-1 * T) * x 0))
          = ((1 / 2 : ℝ) * x 0) * (Real.exp (-1 * T) * Real.exp (-1 * T)) := by ring
        _ = ((1 / 2 : ℝ) * x 0) * Real.exp (-2 * T) := by
          rw [← Real.exp_add]
          congr 2
          ring
    rw [heq]
    have hexp_lim : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-2 * T)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)))
    simpa only [mul_zero] using hexp_lim.const_mul ((1 / 2 : ℝ) * x 0)
  exact forced_transport_tendsto_improperIntegral h_fin h_decay

end FinOneWitnesses

end Dynamics
