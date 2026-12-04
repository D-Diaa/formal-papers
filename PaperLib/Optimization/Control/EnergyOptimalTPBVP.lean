module

public import PaperLib.Optimization.Control.ClohessyWiltshire
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy-Optimal Second-Order Control and Affine-Linear TPBVP Inversion

Variational, matrix-exponential, and controllability-Gramian foundations for continuous-time
minimum-energy optimal control of second-order dynamical systems and LTI two-point boundary-value
problems (TPBVPs):
1. **Second-order Hamiltonian minimization**: `Dynamics.secondOrderDynamics`,
   `Dynamics.controlEffortCost`, `Dynamics.energyControlHamiltonian`, Pontryagin equivalence on
   `WithLp 2 (E × E)`, completion of squares around $u^\star = -\lambda_v$, and polar optimality.
2. **Augmented state-costate field and Pontryagin optimality**:
   `Dynamics.energyOptimalAugmentedField`, coordinate Jacobian expansion, Hilbert-adjoint
   identification on `EuclideanSpace ℝ (Fin d)`, affine specialization, and global fixed-endpoint
   minimum-effort optimality via `Dynamics.bolzaCost_le_of_pontryagin_fixed_endpoint`.
3. **Linear TPBVP inversion, Gramian bridge, and Clohessy–Wiltshire**:
   `Dynamics.linearTPBVPInitialCostate`, `Dynamics.energyOptimalHamMatrix`, exact block exponential
   `Dynamics.exp_energyOptimalHamMatrix`, global LTI optimality
   `Dynamics.ltiEnergyOptimalTPBVP_optimal`, second-order LTI controllability, and
   Clohessy–Wiltshire controllability and TPBVP invertibility.
4. **Scaling invariance and witnesses**: uniform coordinate scaling under $\kappa \neq 0$,
   `Dynamics.witness_doubleIntegrator_tpbvp`, and `Dynamics.witness_cw_tpbvp_invertible`.
-/

@[expose] public section

open Matrix MeasureTheory Set

namespace Dynamics

/-! ### 1. Second-order dynamics, quadratic control effort, and Hamiltonian minimization -/

section HamiltonianMinimization

/-- Second-order state dynamics $\dot r = v$, $\dot v = f(r, v) + u$ on `E × E`. -/
def secondOrderDynamics {E : Type*} [Add E] (f : E → E → E) (x : E × E) (u : E) : E × E :=
  (x.2, f x.1 x.2 + u)

/-- Definitional unfolding of `Dynamics.secondOrderDynamics`. -/
theorem secondOrderDynamics_def {E : Type*} [Add E] (f : E → E → E) :
    secondOrderDynamics f = fun x u ↦ (x.2, f x.1 x.2 + u) := rfl

/-- Pointwise evaluation of `Dynamics.secondOrderDynamics`. -/
@[simp, grind =] lemma secondOrderDynamics_apply {E : Type*} [Add E] (f : E → E → E)
    (x : E × E) (u : E) : secondOrderDynamics f x u = (x.2, f x.1 x.2 + u) := rfl

/-- Quadratic control effort $\mathcal{J}(u) = \int_{t_0}^{t_f} \frac{1}{2} \|u(t)\|^2\,dt$. -/
noncomputable def controlEffortCost {E : Type*} [Norm E] (u : ℝ → E) (t₀ tf : ℝ) : ℝ :=
  ∫ t in t₀..tf, (1 / 2 : ℝ) * ‖u t‖ ^ 2

/-- Definitional unfolding of `Dynamics.controlEffortCost`. -/
theorem controlEffortCost_def {E : Type*} [Norm E] (u : ℝ → E) (t₀ tf : ℝ) :
    controlEffortCost u t₀ tf = ∫ t in t₀..tf, (1 / 2 : ℝ) * ‖u t‖ ^ 2 := rfl

/-- Pointwise evaluation of `Dynamics.controlEffortCost`. -/
@[simp, grind =] lemma controlEffortCost_apply {E : Type*} [Norm E] (u : ℝ → E) (t₀ tf : ℝ) :
    controlEffortCost u t₀ tf = ∫ t in t₀..tf, (1 / 2 : ℝ) * ‖u t‖ ^ 2 := rfl

/-- On a degenerate interval `[a, a]`, `Dynamics.controlEffortCost` vanishes. -/
lemma controlEffortCost_same {E : Type*} [Norm E] (u : ℝ → E) (a : ℝ) :
    controlEffortCost u a a = 0 := by simp [controlEffortCost_apply]

/-- Zero control incurs zero `Dynamics.controlEffortCost`. -/
lemma controlEffortCost_zero {E : Type*} [NormedAddCommGroup E] (t₀ tf : ℝ) :
    controlEffortCost (fun _ ↦ (0 : E)) t₀ tf = 0 := by simp [controlEffortCost_apply]

/-- Nonnegativity of `Dynamics.controlEffortCost` whenever `t₀ ≤ tf`. -/
theorem controlEffortCost_nonneg {E : Type*} [Norm E] (u : ℝ → E) {t₀ tf : ℝ} (ht : t₀ ≤ tf) :
    0 ≤ controlEffortCost u t₀ tf :=
  intervalIntegral.integral_nonneg ht fun t _ ↦ by positivity

/-- Scaling the control by `κ` multiplies `Dynamics.controlEffortCost` by `κ ^ 2`. -/
theorem controlEffortCost_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : ℝ) (u : ℝ → E) (t₀ tf : ℝ) :
    controlEffortCost (fun t ↦ κ • u t) t₀ tf = κ ^ 2 * controlEffortCost u t₀ tf := by
  simp only [controlEffortCost_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show (fun t ↦ (1 / 2 : ℝ) * (κ ^ 2 * ‖u t‖ ^ 2)) =
      fun t ↦ κ ^ 2 * ((1 / 2 : ℝ) * ‖u t‖ ^ 2) by funext t; ring,
    intervalIntegral.integral_const_mul]

/-- On `p → ℝ` lifted to `EuclideanSpace ℝ p`, `Dynamics.controlEffortCost` equals
$\int_{t_0}^{t_f} \frac{1}{2} (u(t) \cdot u(t))\,dt$. -/
lemma controlEffortCost_toLp_eq {p : Type*} [Fintype p] (u : ℝ → p → ℝ) (t₀ tf : ℝ) :
    controlEffortCost (fun t ↦ WithLp.toLp 2 (u t)) t₀ tf =
      ∫ t in t₀..tf, (1 / 2 : ℝ) * (u t ⬝ᵥ u t) := by
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]; simp [sq]

/-- Bridge expressing `Dynamics.controlEffortCost` as `Dynamics.bolzaCost` with zero terminal
cost. -/
lemma controlEffortCost_eq_bolzaCost {X E : Type*} [Norm E] (x : ℝ → X) (u : ℝ → E) (t₀ tf : ℝ) :
    controlEffortCost u t₀ tf =
      bolzaCost (fun _ (_ : X) (w : E) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (fun _ ↦ 0) t₀ tf x u := by
  simp [controlEffortCost_apply, bolzaCost_apply]

/-- Energy-optimal Pontryagin Hamiltonian for second-order dynamics $\dot r = v$,
$\dot v = f(r, v) + u$ and running cost $\frac{1}{2} \|u\|^2$. -/
noncomputable def energyControlHamiltonian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → E → E) (r v lamR lamV u : E) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 + inner ℝ lamR v + inner ℝ lamV (f r v + u)

/-- Definitional unfolding of `Dynamics.energyControlHamiltonian`. -/
theorem energyControlHamiltonian_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → E → E) :
    energyControlHamiltonian f = fun r v lamR lamV u ↦
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + inner ℝ lamR v + inner ℝ lamV (f r v + u) := rfl

/-- Pointwise evaluation of `Dynamics.energyControlHamiltonian`. -/
@[simp, grind =] lemma energyControlHamiltonian_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → E → E) (r v lamR lamV u : E) :
    energyControlHamiltonian f r v lamR lamV u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + inner ℝ lamR v + inner ℝ lamV (f r v + u) := rfl

/-- Exact identification between `Dynamics.energyControlHamiltonian` and
`Dynamics.pontryaginHamiltonian` on `WithLp 2 (E × E)`. -/
theorem energyControlHamiltonian_eq_pontryaginHamiltonian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → E → E) (t : ℝ) (x p : WithLp 2 (E × E)) (u : E) :
    energyControlHamiltonian f x.fst x.snd p.fst p.snd u =
      pontryaginHamiltonian
        (fun _ (z : WithLp 2 (E × E)) w ↦ WithLp.toLp 2 (secondOrderDynamics f z.ofLp w))
        (fun _ _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) t x p u := by
  rw [energyControlHamiltonian_apply, pontryaginHamiltonian_apply, WithLp.prod_inner_apply]
  simp [secondOrderDynamics_apply, add_assoc]

/-- Exact quadratic completion-of-squares gap around $u^\star = -\lambda_v$. -/
theorem energyControlHamiltonian_sub_neg_costate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → E → E) (r v lamR lamV u : E) :
    energyControlHamiltonian f r v lamR lamV u -
        energyControlHamiltonian f r v lamR lamV (-lamV) =
      (1 / 2 : ℝ) * ‖u + lamV‖ ^ 2 := by
  simp only [energyControlHamiltonian_apply, norm_neg, inner_add_right, inner_neg_right,
    real_inner_self_eq_norm_sq]
  rw [norm_add_sq_real, real_inner_comm lamV u]; ring

/-- Global pointwise lower bound: $u^\star = -\lambda_v$ minimizes
`Dynamics.energyControlHamiltonian` over $E$. -/
theorem energyControlHamiltonian_ge_neg_costate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → E → E) (r v lamR lamV u : E) :
    energyControlHamiltonian f r v lamR lamV (-lamV) ≤
      energyControlHamiltonian f r v lamR lamV u := by
  linarith [energyControlHamiltonian_sub_neg_costate f r v lamR lamV u, sq_nonneg ‖u + lamV‖]

/-- Pointwise Hamiltonian equality criterion: $H(u) = H(-\lambda_v)$ iff $u = -\lambda_v$. -/
theorem energyControlHamiltonian_eq_min_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → E → E} {r v lamR lamV u : E} :
    energyControlHamiltonian f r v lamR lamV u =
        energyControlHamiltonian f r v lamR lamV (-lamV) ↔ u = -lamV := by
  refine ⟨fun heq ↦ ?_, fun hu ↦ hu ▸ rfl⟩
  have hgap := energyControlHamiltonian_sub_neg_costate f r v lamR lamV u
  rw [heq, sub_self] at hgap
  exact eq_neg_of_add_eq_zero_left
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖u + lamV‖ ^ 2 = 0)))

/-- Unique pointwise Pontryagin characterization: $u$ minimizes
`Dynamics.energyControlHamiltonian` over $E$ iff $u = -\lambda_v$. -/
theorem energyControlHamiltonian_min_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → E → E} {r v lamR lamV u : E} :
    (∀ w : E, energyControlHamiltonian f r v lamR lamV u ≤
        energyControlHamiltonian f r v lamR lamV w) ↔ u = -lamV :=
  ⟨fun hmin ↦ energyControlHamiltonian_eq_min_iff.mp
      (le_antisymm (hmin (-lamV)) (energyControlHamiltonian_ge_neg_costate f r v lamR lamV u)),
    fun hu w ↦ hu ▸ energyControlHamiltonian_ge_neg_costate f r v lamR lamV w⟩

/-- Polar magnitude–direction optimality bound: $H(-\lambda_v) \le H(\tau \alpha)$, and for
$\lambda_v \neq 0$, $\hat{\alpha}^\star = -\|\lambda_v\|^{-1}\lambda_v$ satisfies
$\|\hat{\alpha}^\star\| = 1$ and $\|\lambda_v\| \hat{\alpha}^\star = -\lambda_v$. -/
theorem energyControlHamiltonian_polar_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → E → E) (r v lamR lamV : E) (τ : ℝ) (α : E) :
    energyControlHamiltonian f r v lamR lamV (-lamV) ≤
        energyControlHamiltonian f r v lamR lamV (τ • α) ∧
      (lamV ≠ 0 → ‖-(‖lamV‖⁻¹ • lamV)‖ = 1 ∧ ‖lamV‖ • (-(‖lamV‖⁻¹ • lamV)) = -lamV) := by
  refine ⟨energyControlHamiltonian_ge_neg_costate f r v lamR lamV (τ • α), fun hlam ↦ ?_⟩
  have hnorm : ‖lamV‖ ≠ 0 := norm_ne_zero_iff.mpr hlam
  exact ⟨by rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg lamV)),
      inv_mul_cancel₀ hnorm], by rw [smul_neg, smul_smul, mul_inv_cancel₀ hnorm, one_smul]⟩

/-- Uniqueness of the polar magnitude–direction minimizer for $\lambda_v \neq 0$, $\tau \ge 0$,
and $\|\alpha\| = 1$. -/
theorem energyControlHamiltonian_polar_min_iff_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → E → E} {r v lamR lamV α : E} {τ : ℝ}
    (hlam : lamV ≠ 0) (hτ : 0 ≤ τ) (hα : ‖α‖ = 1) :
    (∀ (τ' : ℝ) (α' : E), 0 ≤ τ' → ‖α'‖ = 1 →
        energyControlHamiltonian f r v lamR lamV (τ • α) ≤
          energyControlHamiltonian f r v lamR lamV (τ' • α')) ↔
      τ = ‖lamV‖ ∧ α = -(‖lamV‖⁻¹ • lamV) := by
  have hnorm : ‖lamV‖ ≠ 0 := norm_ne_zero_iff.mpr hlam
  let α_star : E := -(‖lamV‖⁻¹ • lamV)
  obtain ⟨hα_n, hα_m⟩ := (energyControlHamiltonian_polar_le f r v lamR lamV τ α).2 hlam
  refine ⟨fun hmin ↦ ?_, fun ⟨h1, h2⟩ τ' α' _ _ ↦ by
    rw [h1, h2, hα_m]; exact energyControlHamiltonian_ge_neg_costate f r v lamR lamV (τ' • α')⟩
  have heq : τ • α = -lamV := energyControlHamiltonian_eq_min_iff.mp (le_antisymm
    ((hmin ‖lamV‖ α_star (norm_nonneg lamV) hα_n).trans_eq (by rw [hα_m]))
    (energyControlHamiltonian_ge_neg_costate f r v lamR lamV (τ • α)))
  have hτ_eq : τ = ‖lamV‖ := by
    simpa [norm_smul, Real.norm_of_nonneg hτ, hα, norm_neg] using congrArg norm heq
  refine ⟨hτ_eq, ?_⟩
  rw [hτ_eq] at heq
  have hs := congrArg (fun x : E ↦ ‖lamV‖⁻¹ • x) heq
  rwa [smul_smul, inv_mul_cancel₀ hnorm, one_smul, smul_neg] at hs

end HamiltonianMinimization

/-! ### 2. Augmented state-costate Hamiltonian system and Pontryagin optimality -/

section AugmentedFieldAndOptimality

/-- The $4d$-dimensional augmented state–costate vector field on `Fin d → ℝ`:
$(\dot r, \dot v, \dot\lambda_r, \dot\lambda_v) =
(v,\, f(r, v) - \lambda_v,\, -[\partial_r f]^\top \lambda_v,\,
-\lambda_r - [\partial_v f]^\top \lambda_v)$. -/
noncomputable def energyOptimalAugmentedField {d : ℕ}
    (f : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (r v lamR lamV : Fin d → ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) :=
  (v, f r v - lamV,
   -((LinearMap.toMatrix' (fderiv ℝ (fun y ↦ f y v) r).toLinearMap)ᵀ *ᵥ lamV),
   -lamR - (LinearMap.toMatrix' (fderiv ℝ (fun w ↦ f r w) v).toLinearMap)ᵀ *ᵥ lamV)

/-- Definitional unfolding of `Dynamics.energyOptimalAugmentedField`. -/
theorem energyOptimalAugmentedField_def {d : ℕ}
    (f : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) :
    energyOptimalAugmentedField f = fun r v lamR lamV ↦
      (v, f r v - lamV,
       -((LinearMap.toMatrix' (fderiv ℝ (fun y ↦ f y v) r).toLinearMap)ᵀ *ᵥ lamV),
       -lamR - (LinearMap.toMatrix' (fderiv ℝ (fun w ↦ f r w) v).toLinearMap)ᵀ *ᵥ lamV) := rfl

/-- Pointwise evaluation of `Dynamics.energyOptimalAugmentedField`. -/
@[simp, grind =] lemma energyOptimalAugmentedField_apply {d : ℕ}
    (f : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (r v lamR lamV : Fin d → ℝ) :
    energyOptimalAugmentedField f r v lamR lamV =
      (v, f r v - lamV,
       -((LinearMap.toMatrix' (fderiv ℝ (fun y ↦ f y v) r).toLinearMap)ᵀ *ᵥ lamV),
       -lamR - (LinearMap.toMatrix' (fderiv ℝ (fun w ↦ f r w) v).toLinearMap)ᵀ *ᵥ lamV) := rfl

/-- Coordinatewise partial-derivative expansion of `Dynamics.energyOptimalAugmentedField`. -/
theorem energyOptimalAugmentedField_coord {d : ℕ}
    (f : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (r v lamR lamV : Fin d → ℝ) (j : Fin d) :
    (energyOptimalAugmentedField f r v lamR lamV).1 j = v j ∧
      (energyOptimalAugmentedField f r v lamR lamV).2.1 j = f r v j - lamV j ∧
      (energyOptimalAugmentedField f r v lamR lamV).2.2.1 j =
        -(∑ i : Fin d, fderiv ℝ (fun y ↦ f y v) r (Pi.single j 1) i * lamV i) ∧
      (energyOptimalAugmentedField f r v lamR lamV).2.2.2 j =
        -lamR j - ∑ i : Fin d, fderiv ℝ (fun w ↦ f r w) v (Pi.single j 1) i * lamV i := by
  simp [energyOptimalAugmentedField_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Adjoint identification on `EuclideanSpace ℝ (Fin d)`. -/
theorem energyOptimalAugmentedField_adjoint_eq {d : ℕ}
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (lamV : Fin d → ℝ) :
    let L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
        (L.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)
        |>.toContinuousLinearMap
    WithLp.toLp 2 ((LinearMap.toMatrix' L.toLinearMap)ᵀ *ᵥ lamV) =
      L₂.adjoint (WithLp.toLp 2 lamV) := by
  intro L₂; refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change x.ofLp ⬝ᵥ ((LinearMap.toMatrix' L.toLinearMap)ᵀ *ᵥ lamV) = (L x.ofLp) ⬝ᵥ lamV
  rw [dotProduct_mulVec, vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl

/-- Specialization of `Dynamics.energyOptimalAugmentedField` to an affine drift
`f r v = A₀ *ᵥ r + A₁ *ᵥ v + c`. -/
theorem energyOptimalAugmentedField_affine {d : ℕ} (A₀ A₁ : Matrix (Fin d) (Fin d) ℝ)
    (c r v lamR lamV : Fin d → ℝ) :
    energyOptimalAugmentedField (fun y w ↦ A₀ *ᵥ y + A₁ *ᵥ w + c) r v lamR lamV =
      (v, A₀ *ᵥ r + A₁ *ᵥ v + c - lamV, -(A₀ᵀ *ᵥ lamV), -lamR - A₁ᵀ *ᵥ lamV) := by
  have hf_r : fderiv ℝ (fun y ↦ A₀ *ᵥ y + A₁ *ᵥ v + c) r = A₀.mulVecLin.toContinuousLinearMap := by
    rw [show (fun y ↦ A₀ *ᵥ y + A₁ *ᵥ v + c) =
      fun y ↦ A₀.mulVecLin.toContinuousLinearMap y + (A₁ *ᵥ v + c) by funext y; simp [add_assoc]]
    exact (A₀.mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const _).fderiv
  have hf_v : fderiv ℝ (fun w ↦ A₀ *ᵥ r + A₁ *ᵥ w + c) v = A₁.mulVecLin.toContinuousLinearMap := by
    rw [show (fun w ↦ A₀ *ᵥ r + A₁ *ᵥ w + c) =
      fun w ↦ A₁.mulVecLin.toContinuousLinearMap w + (A₀ *ᵥ r + c) by
        funext w; change A₀ *ᵥ r + A₁ *ᵥ w + c = A₁ *ᵥ w + (A₀ *ᵥ r + c); abel]
    exact (A₁.mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const _).fderiv
  have hM : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      LinearMap.toMatrix' M.mulVecLin.toContinuousLinearMap.toLinearMap = M := fun M ↦ by
    ext i j; simp
  rw [energyOptimalAugmentedField_apply, hf_r, hf_v]
  change (v, A₀ *ᵥ r + A₁ *ᵥ v + c - lamV,
      -((LinearMap.toMatrix' A₀.mulVecLin.toContinuousLinearMap.toLinearMap)ᵀ *ᵥ lamV),
      -lamR - (LinearMap.toMatrix' A₁.mulVecLin.toContinuousLinearMap.toLinearMap)ᵀ *ᵥ lamV) = _
  rw [hM A₀, hM A₁]

/-- **Fixed-endpoint Pontryagin global optimality for second-order energy-optimal control** on a
complete real Hilbert space `E`. -/
theorem controlEffortCost_le_of_pontryagin_secondOrder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → E → E} {Ω : Set E} {a b : ℝ}
    (hab : a ≤ b) {r₀ v₀ rf vf : E} {x_star : ℝ → WithLp 2 (E × E)} {u_star : ℝ → E}
    (hadm_star : IsPiecewiseAdmissibleProcess
      (fun _ x w ↦ WithLp.toLp 2 (secondOrderDynamics f x.ofLp w))
      (fun _ _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) Ω a b (WithLp.toLp 2 (r₀, v₀)) x_star u_star)
    (hterm_star : x_star b = WithLp.toLp 2 (rf, vf))
    {lamR lamV dlamR dlamV : ℝ → E} {F_p : Finset ℝ}
    (hlamR_cont : ContinuousOn lamR (Icc a b)) (hlamV_cont : ContinuousOn lamV (Icc a b))
    (hdlamR_int : IntervalIntegrable dlamR volume a b)
    (hdlamV_int : IntervalIntegrable dlamV volume a b)
    (hlamR_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt lamR (dlamR t) t)
    (hlamV_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt lamV (dlamV t) t)
    (hu_star : ∀ t ∈ Ioo a b, u_star t = -lamV t)
    (hadj : ∀ t ∈ Ioo a b, ∀ y₁ y₂ : E,
      -(inner ℝ (dlamR t) (y₁ - (x_star t).fst) + inner ℝ (dlamV t) (y₂ - (x_star t).snd)) ≤
        inner ℝ (lamR t) (y₂ - (x_star t).snd) +
          inner ℝ (lamV t) (f y₁ y₂ - f (x_star t).fst (x_star t).snd))
    {x : ℝ → WithLp 2 (E × E)} {u : ℝ → E}
    (hadm : IsPiecewiseAdmissibleProcess
      (fun _ x w ↦ WithLp.toLp 2 (secondOrderDynamics f x.ofLp w))
      (fun _ _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) Ω a b (WithLp.toLp 2 (r₀, v₀)) x u)
    (hterm : x b = WithLp.toLp 2 (rf, vf)) :
    controlEffortCost u_star a b ≤ controlEffortCost u a b := by
  let p : ℝ → WithLp 2 (E × E) := fun t ↦ WithLp.toLp 2 (lamR t, lamV t)
  let p' : ℝ → WithLp 2 (E × E) := fun t ↦ WithLp.toLp 2 (dlamR t, dlamV t)
  let e : (E × E) →L[ℝ] WithLp 2 (E × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap
  have hp_cont : ContinuousOn p (Icc a b) :=
    e.continuous.comp_continuousOn (hlamR_cont.prodMk hlamV_cont)
  have hp'_int : IntervalIntegrable p' volume a b := by
    let L₁ : E →L[ℝ] WithLp 2 (E × E) := e.comp ((ContinuousLinearMap.id ℝ E).prod 0)
    let L₂ : E →L[ℝ] WithLp 2 (E × E) := e.comp ((0 : E →L[ℝ] E).prod (.id ℝ E))
    rw [show p' = fun t ↦ L₁ (dlamR t) + L₂ (dlamV t) by
      funext t; apply WithLp.ofLp_injective 2; ext <;> simp [p', L₁, L₂, e]]
    exact ⟨(L₁.integrable_comp hdlamR_int.1).add (L₂.integrable_comp hdlamV_int.1),
      (L₁.integrable_comp hdlamR_int.2).add (L₂.integrable_comp hdlamV_int.2)⟩
  have hbolza := bolzaCost_le_of_pontryagin_fixed_endpoint (Φ := fun _ ↦ (0 : ℝ))
    hab hadm_star hterm_star hp_cont hp'_int
    (fun t ht ↦ e.hasFDerivAt.comp_hasDerivAt t ((hlamR_deriv t ht).prodMk (hlamV_deriv t ht)))
    (fun t ht w _ ↦ by
      rw [← energyControlHamiltonian_eq_pontryaginHamiltonian f t (x_star t) (p t) (u_star t),
        ← energyControlHamiltonian_eq_pontryaginHamiltonian f t (x_star t) (p t) w, hu_star t ht]
      exact energyControlHamiltonian_ge_neg_costate f _ _ _ _ _)
    (fun t ht y w _ ↦ by
      simp only [pontryaginHamiltonian_apply, p, p', WithLp.prod_inner_apply, WithLp.sub_fst,
        WithLp.sub_snd, secondOrderDynamics_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
      rw [inner_add_right, inner_add_right, inner_sub_right, inner_sub_right]
      have hhadj := hadj t ht y.fst y.snd
      rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right] at hhadj
      linarith [hhadj])
    hadm hterm
  rwa [← controlEffortCost_eq_bolzaCost x_star u_star, ← controlEffortCost_eq_bolzaCost x u]
    at hbolza

private lemma hasDerivAt_quadruple {d : ℕ} {f₁ f₂ f₃ f₄ : ℝ → Fin d → ℝ}
    {d₁ d₂ d₃ d₄ : Fin d → ℝ} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (f₁ s, f₂ s, f₃ s, f₄ s)) (d₁, d₂, d₃, d₄) t) :
    HasDerivAt f₁ d₁ t ∧ HasDerivAt f₂ d₂ t ∧ HasDerivAt f₃ d₃ t ∧ HasDerivAt f₄ d₄ t := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ)
  refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_,
    hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_⟩
  · simpa [p, Function.comp_def] using
      ((p i).comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) _)).hasFDerivAt.comp_hasDerivAt t h
  · simpa [p, Function.comp_def] using ((p i).comp ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) _).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) _))).hasFDerivAt.comp_hasDerivAt t h
  · simpa [p, Function.comp_def] using
      ((p i).comp ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) ((Fin d → ℝ) × (Fin d → ℝ))).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℝ) _)))).hasFDerivAt.comp_hasDerivAt t h
  · simpa [p, Function.comp_def] using
      ((p i).comp ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) ((Fin d → ℝ) × (Fin d → ℝ))).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℝ) _)))).hasFDerivAt.comp_hasDerivAt t h

/-- **Affine second-order global minimum-effort theorem**: any continuous solution
`(r_star, v_star, lamR, lamV)` of `Dynamics.energyOptimalAugmentedField` for
`f r v = A₀ *ᵥ r + A₁ *ᵥ v + c` on `(a, b)` globally minimizes `Dynamics.controlEffortCost`
via `u_star t = -lamV t`. -/
theorem controlEffortCost_le_of_energyOptimal_affine {d : ℕ}
    (A₀ A₁ : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    {a b : ℝ} (hab : a ≤ b) {r₀ v₀ rf vf : Fin d → ℝ}
    {r_star v_star lamR lamV : ℝ → Fin d → ℝ}
    (hr_init : r_star a = r₀) (hv_init : v_star a = v₀)
    (hr_term : r_star b = rf) (hv_term : v_star b = vf)
    (hr_cont : ContinuousOn r_star (Icc a b)) (hv_cont : ContinuousOn v_star (Icc a b))
    (hlamR_cont : ContinuousOn lamR (Icc a b)) (hlamV_cont : ContinuousOn lamV (Icc a b))
    (hsol : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ (r_star s, v_star s, lamR s, lamV s))
        (energyOptimalAugmentedField (fun y w ↦ A₀ *ᵥ y + A₁ *ᵥ w + c)
          (r_star t) (v_star t) (lamR t) (lamV t)) t)
    {x : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hadm : IsPiecewiseAdmissibleProcess
      (fun _ z w ↦ WithLp.toLp 2 (secondOrderDynamics
        (fun y₁ y₂ : EuclideanSpace ℝ (Fin d) ↦
          WithLp.toLp 2 (A₀ *ᵥ y₁.ofLp + A₁ *ᵥ y₂.ofLp + c)) z.ofLp w))
      (fun _ _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) Set.univ a b
      (WithLp.toLp 2 (WithLp.toLp 2 r₀, WithLp.toLp 2 v₀)) x u)
    (hterm : x b = WithLp.toLp 2 (WithLp.toLp 2 rf, WithLp.toLp 2 vf)) :
    controlEffortCost (fun t ↦ WithLp.toLp 2 (-lamV t)) a b ≤ controlEffortCost u a b := by
  let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y₁ y₂ ↦ WithLp.toLp 2 (A₀ *ᵥ y₁.ofLp + A₁ *ᵥ y₂.ofLp + c)
  let e : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toContinuousLinearMap
  let eProd : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let x_star : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ WithLp.toLp 2 (WithLp.toLp 2 (r_star t), WithLp.toLp 2 (v_star t))
  let u_star : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 (-lamV t)
  have hd : ∀ t ∈ Ioo a b, HasDerivAt r_star (v_star t) t ∧
      HasDerivAt v_star (A₀ *ᵥ r_star t + A₁ *ᵥ v_star t + c - lamV t) t ∧
      HasDerivAt lamR (-(A₀ᵀ *ᵥ lamV t)) t ∧
      HasDerivAt lamV (-lamR t - A₁ᵀ *ᵥ lamV t) t := fun t ht ↦ by
    have h := hsol t ht; rw [energyOptimalAugmentedField_affine] at h; exact hasDerivAt_quadruple h
  have hadm_star : IsPiecewiseAdmissibleProcess
      (fun _ z w ↦ WithLp.toLp 2 (secondOrderDynamics fE z.ofLp w))
      (fun _ _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) Set.univ a b
      (WithLp.toLp 2 (WithLp.toLp 2 r₀, WithLp.toLp 2 v₀)) x_star u_star := by
    refine isPiecewiseAdmissibleProcess_iff.mpr ⟨by simp [x_star, hr_init, hv_init],
      eProd.continuous.comp_continuousOn ((e.continuous.comp_continuousOn hr_cont).prodMk
        (e.continuous.comp_continuousOn hv_cont)), fun _ _ ↦ Set.mem_univ _,
      (eProd.continuous.comp_continuousOn ((e.continuous.comp_continuousOn hv_cont).prodMk
        (e.continuous.comp_continuousOn
          ((((A₀.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hr_cont).add
            (A₁.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hv_cont)).add
            continuousOn_const).add hlamV_cont.neg)))).intervalIntegrable_of_Icc hab,
      (continuousOn_const.mul
        ((e.continuous.comp_continuousOn hlamV_cont.neg).norm.pow 2)).intervalIntegrable_of_Icc hab,
      ∅, fun t ht ↦ (eProd.hasFDerivAt.comp_hasDerivAt t ((e.hasFDerivAt.comp_hasDerivAt t
        (hd t ht.1).1).prodMk (e.hasFDerivAt.comp_hasDerivAt t (hd t ht.1).2.1))).congr_deriv ?_⟩
    apply WithLp.ofLp_injective 2; ext <;> simp [e, eProd, fE, x_star, u_star, sub_eq_add_neg]
  have hdlamR_cont : ContinuousOn (fun t ↦ e (-(A₀ᵀ *ᵥ lamV t))) (Icc a b) :=
    e.continuous.comp_continuousOn
      (A₀ᵀ.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hlamV_cont).neg
  have hdlamV_cont : ContinuousOn (fun t ↦ e (-lamR t - A₁ᵀ *ᵥ lamV t)) (Icc a b) :=
    e.continuous.comp_continuousOn (hlamR_cont.neg.sub
      (A₁ᵀ.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hlamV_cont))
  refine controlEffortCost_le_of_pontryagin_secondOrder hab hadm_star
    (by simp [x_star, hr_term, hv_term])
    (e.continuous.comp_continuousOn hlamR_cont) (e.continuous.comp_continuousOn hlamV_cont)
    (hdlamR_cont.intervalIntegrable_of_Icc hab) (hdlamV_cont.intervalIntegrable_of_Icc hab)
    (F_p := ∅) (fun t ht ↦ e.hasFDerivAt.comp_hasDerivAt t (hd t ht.1).2.2.1)
    (fun t ht ↦ e.hasFDerivAt.comp_hasDerivAt t (hd t ht.1).2.2.2)
    (fun _ _ ↦ rfl) (fun t _ y₁ y₂ ↦ ?_) hadm hterm
  simp only [Function.comp_apply, e, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_sub]
  change -((y₁.ofLp - (x_star t).fst.ofLp) ⬝ᵥ (-(A₀ᵀ *ᵥ lamV t)) +
      (y₂.ofLp - (x_star t).snd.ofLp) ⬝ᵥ (-lamR t - A₁ᵀ *ᵥ lamV t)) ≤
    (y₂.ofLp - (x_star t).snd.ofLp) ⬝ᵥ lamR t +
      (fE y₁ y₂ - fE (x_star t).fst (x_star t).snd).ofLp ⬝ᵥ lamV t
  have hfdiff : (fE y₁ y₂ - fE (x_star t).fst (x_star t).snd).ofLp =
      A₀ *ᵥ (y₁.ofLp - (x_star t).fst.ofLp) + A₁ *ᵥ (y₂.ofLp - (x_star t).snd.ofLp) := by
    ext i; simp [fE, mulVec_sub]; ring
  rw [hfdiff, add_dotProduct, dotProduct_neg, dotProduct_sub, dotProduct_neg,
    dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  simp only [dotProduct_comm (lamV t)]; linarith

end AugmentedFieldAndOptimality

/-! ### 3. Block-matrix linear TPBVP inversion and controllability-Gramian bridge -/

section LinearTPBVPInversion
open scoped Matrix.Norms.L2Operator

/-- Closed-form initial costate $\lambda_0 = \Phi_{12}^{-1}(x_f - \Phi_{11} x_0)$ to a
block-partitioned linear TPBVP. -/
noncomputable def linearTPBVPInitialCostate {m : Type*} [Fintype m] [DecidableEq m]
    (Φ₁₁ Φ₁₂ : Matrix m m ℝ) (x₀ xf : m → ℝ) : m → ℝ := Φ₁₂⁻¹ *ᵥ (xf - Φ₁₁ *ᵥ x₀)

/-- Definitional unfolding of `Dynamics.linearTPBVPInitialCostate`. -/
theorem linearTPBVPInitialCostate_def {m : Type*} [Fintype m] [DecidableEq m]
    (Φ₁₁ Φ₁₂ : Matrix m m ℝ) :
    linearTPBVPInitialCostate Φ₁₁ Φ₁₂ = fun x₀ xf ↦ Φ₁₂⁻¹ *ᵥ (xf - Φ₁₁ *ᵥ x₀) := rfl

/-- Pointwise evaluation of `Dynamics.linearTPBVPInitialCostate`. -/
@[simp, grind =] lemma linearTPBVPInitialCostate_apply {m : Type*} [Fintype m] [DecidableEq m]
    (Φ₁₁ Φ₁₂ : Matrix m m ℝ) (x₀ xf : m → ℝ) :
    linearTPBVPInitialCostate Φ₁₁ Φ₁₂ x₀ xf = Φ₁₂⁻¹ *ᵥ (xf - Φ₁₁ *ᵥ x₀) := rfl

/-- Whenever `IsUnit Φ₁₂`, `Dynamics.linearTPBVPInitialCostate` solves
$\Phi_{11} x_0 + \Phi_{12} \lambda_0 = x_f$. -/
theorem linearTPBVP_solves_boundary {m : Type*} [Fintype m] [DecidableEq m]
    {Φ₁₁ Φ₁₂ : Matrix m m ℝ} (hΦ₁₂ : IsUnit Φ₁₂) (x₀ xf : m → ℝ) :
    Φ₁₁ *ᵥ x₀ + Φ₁₂ *ᵥ linearTPBVPInitialCostate Φ₁₁ Φ₁₂ x₀ xf = xf := by
  have hdet : IsUnit Φ₁₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ₁₂
  rw [linearTPBVPInitialCostate_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec, add_sub_cancel]

/-- Uniqueness equivalence for the linear TPBVP boundary condition when `IsUnit Φ₁₂`. -/
theorem linearTPBVP_boundary_eq_iff {m : Type*} [Fintype m] [DecidableEq m]
    {Φ₁₁ Φ₁₂ : Matrix m m ℝ} (hΦ₁₂ : IsUnit Φ₁₂) (x₀ xf lam₀ : m → ℝ) :
    Φ₁₁ *ᵥ x₀ + Φ₁₂ *ᵥ lam₀ = xf ↔ lam₀ = linearTPBVPInitialCostate Φ₁₁ Φ₁₂ x₀ xf := by
  have hdet : IsUnit Φ₁₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ₁₂
  refine ⟨fun heq ↦ ?_, fun hlam ↦ hlam ▸ linearTPBVP_solves_boundary hΦ₁₂ x₀ xf⟩
  have hmul := congrArg (fun v ↦ Φ₁₂⁻¹ *ᵥ v) (eq_sub_of_add_eq' heq)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul

/-- Existence and uniqueness of the TPBVP initial costate for any block-partitioned augmented
linear ODE generator `M` when `IsUnit (exp ((tf - t₀) • M)).toBlocks₁₂`. -/
theorem existsUnique_costate_of_isUnit_block₁₂ {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix (m ⊕ m) (m ⊕ m) ℝ) {t₀ tf : ℝ}
    (hΦ₁₂ : IsUnit (NormedSpace.exp ((tf - t₀) • M)).toBlocks₁₂) (x₀ xf : m → ℝ) :
    (∃! lam₀ : m → ℝ,
        (NormedSpace.exp ((tf - t₀) • M) *ᵥ Sum.elim x₀ lam₀) ∘ Sum.inl = xf) ∧
      ∀ (_ : t₀ ≤ tf) (z : ℝ → (m ⊕ m → ℝ)),
        ContinuousOn z (Icc t₀ tf) → (∀ t ∈ Ioo t₀ tf, HasDerivAt z (M *ᵥ z t) t) →
        z t₀ ∘ Sum.inl = x₀ →
        (z tf ∘ Sum.inl = xf ↔
          z t₀ ∘ Sum.inr = linearTPBVPInitialCostate
            (NormedSpace.exp ((tf - t₀) • M)).toBlocks₁₁
            (NormedSpace.exp ((tf - t₀) • M)).toBlocks₁₂ x₀ xf) := by
  set Φ := NormedSpace.exp ((tf - t₀) • M)
  have heq_block : ∀ lam₀ : m → ℝ,
      (Φ *ᵥ Sum.elim x₀ lam₀) ∘ Sum.inl = Φ.toBlocks₁₁ *ᵥ x₀ + Φ.toBlocks₁₂ *ᵥ lam₀ := fun lam₀ ↦ by
    nth_rw 1 [← Matrix.fromBlocks_toBlocks Φ]; rw [Matrix.fromBlocks_mulVec]; ext i; simp
  refine ⟨⟨linearTPBVPInitialCostate Φ.toBlocks₁₁ Φ.toBlocks₁₂ x₀ xf, ?_, ?_⟩, ?_⟩
  · change (Φ *ᵥ Sum.elim x₀ (linearTPBVPInitialCostate Φ.toBlocks₁₁ Φ.toBlocks₁₂ x₀ xf)) ∘
      Sum.inl = xf
    rw [heq_block]; exact linearTPBVP_solves_boundary hΦ₁₂ x₀ xf
  · intro lam₀ hlam₀; rw [heq_block] at hlam₀
    exact (linearTPBVP_boundary_eq_iff hΦ₁₂ x₀ xf lam₀).mp hlam₀
  · intro ht z hz_cont hz_deriv hx₀
    have hflow := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero ht hz_cont hz_deriv tf
      (Set.right_mem_Icc.mpr ht)
    rw [hflow, show z t₀ = Sum.elim x₀ (z t₀ ∘ Sum.inr) by
      ext (i | i)
      · exact congrFun hx₀ i
      · rfl, heq_block]
    exact linearTPBVP_boundary_eq_iff hΦ₁₂ x₀ xf (z t₀ ∘ Sum.inr)

/-- Energy-optimal augmented Hamiltonian matrix $\mathcal{M}(A, B) =
\begin{bmatrix} A & -B B^\top \\ 0 & -A^\top \end{bmatrix}$ on `n ⊕ n`. -/
def energyOptimalHamMatrix {n p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks A (-(B * Bᵀ)) 0 (-Aᵀ)

/-- Definitional unfolding of `Dynamics.energyOptimalHamMatrix`. -/
theorem energyOptimalHamMatrix_def {n p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) :
    energyOptimalHamMatrix A B = Matrix.fromBlocks A (-(B * Bᵀ)) 0 (-Aᵀ) := rfl

/-- Entrywise evaluation of `Dynamics.energyOptimalHamMatrix`. -/
@[simp, grind =] lemma energyOptimalHamMatrix_apply {n p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (i j : n ⊕ n) :
    energyOptimalHamMatrix A B i j = Matrix.fromBlocks A (-(B * Bᵀ)) 0 (-Aᵀ) i j := rfl

@[simp] lemma toBlocks₁₁_energyOptimalHamMatrix {n p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) :
    (energyOptimalHamMatrix A B).toBlocks₁₁ = A := rfl

@[simp] lemma toBlocks₁₂_energyOptimalHamMatrix {n p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) :
    (energyOptimalHamMatrix A B).toBlocks₁₂ = -(B * Bᵀ) := rfl

@[simp] lemma toBlocks₂₁_energyOptimalHamMatrix {n p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) :
    (energyOptimalHamMatrix A B).toBlocks₂₁ = 0 := rfl

@[simp] lemma toBlocks₂₂_energyOptimalHamMatrix {n p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) :
    (energyOptimalHamMatrix A B).toBlocks₂₂ = -Aᵀ := rfl

private lemma hasDerivAt_mulVec_of_hasDerivAt {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ} {v : ℝ → (n → ℝ)} {v' : n → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  rw [hasDerivAt_pi]; intro i
  exact (HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).mul (hasDerivAt_pi.mp hv j)).congr_deriv
    (by simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib])

private lemma hasDerivAt_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t := by
  have : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const A t

private lemma continuous_exp_neg_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
  continuous_iff_continuousAt.mpr fun s ↦
    ((hasDerivAt_exp_smul A (-s)).scomp s (hasDerivAt_neg s)).continuousAt

/-- **Exact block exponential of `Dynamics.energyOptimalHamMatrix`**: for every $t \in \mathbb{R}$,
$\exp(t\,\mathcal{M}(A, B)) = \begin{bmatrix} e^{t A} & -e^{t A} W_c^1(A, B; 0, t) \\
0 & e^{-t A^\top} \end{bmatrix}$. -/
theorem exp_energyOptimalHamMatrix {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (t : ℝ) :
    NormedSpace.exp (t • energyOptimalHamMatrix A B) =
      Matrix.fromBlocks (NormedSpace.exp (t • A))
        (-(NormedSpace.exp (t • A) *
          Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 t))
        0 (NormedSpace.exp ((-t) • Aᵀ)) := by
  have hcol : ∀ v₀ : n ⊕ n → ℝ,
      NormedSpace.exp (t • energyOptimalHamMatrix A B) *ᵥ v₀ =
        Matrix.fromBlocks (NormedSpace.exp (t • A))
          (-(NormedSpace.exp (t • A) *
            Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 t))
          0 (NormedSpace.exp ((-t) • Aᵀ)) *ᵥ v₀ := fun v₀ ↦ by
    let x₀ : n → ℝ := v₀ ∘ Sum.inl; let lam₀ : n → ℝ := v₀ ∘ Sum.inr
    let z : ℝ → (n ⊕ n → ℝ) := fun s ↦ NormedSpace.exp (s • energyOptimalHamMatrix A B) *ᵥ v₀
    let x : ℝ → (n → ℝ) := fun s ↦ z s ∘ Sum.inl; let lam : ℝ → (n → ℝ) := fun s ↦ z s ∘ Sum.inr
    have hz_deriv : ∀ s : ℝ, HasDerivAt z (energyOptimalHamMatrix A B *ᵥ z s) s := fun s ↦ by
      simpa only [z, Matrix.mulVec_mulVec] using
        Matrix.hasDerivAt_exp_smul_mulVec (energyOptimalHamMatrix A B) v₀ s
    have hlam_deriv : ∀ s : ℝ, HasDerivAt lam ((-Aᵀ) *ᵥ lam s) s := fun s ↦
      (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mp (hz_deriv s) (Sum.inr i)).congr_deriv (by
        change (energyOptimalHamMatrix A B *ᵥ z s) ∘ Sum.inr = _
        rw [show z s = Sum.elim (x s) (lam s) by ext (i | i) <;> rfl, energyOptimalHamMatrix_def,
          Matrix.fromBlocks_mulVec]; ext i; simp [lam])
    have hlam_eq : ∀ s : ℝ, lam s = NormedSpace.exp ((-s) • Aᵀ) *ᵥ lam₀ := fun s ↦ by
      let g : ℝ → (n → ℝ) := fun τ ↦ NormedSpace.exp (τ • Aᵀ) *ᵥ lam τ
      have hg_deriv : ∀ τ : ℝ, HasDerivAt g 0 τ := fun τ ↦
        (hasDerivAt_mulVec_of_hasDerivAt (hasDerivAt_exp_smul Aᵀ τ)
          (hlam_deriv τ)).congr_deriv (by
          rw [Matrix.mulVec_mulVec, Matrix.mul_neg, Matrix.neg_mulVec, add_neg_cancel])
      have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hg_deriv τ).differentiableAt)
        (fun τ ↦ (hg_deriv τ).deriv) s 0
      rw [show g 0 = lam₀ by simp [g, lam, z, lam₀]] at hconst
      calc lam s = (NormedSpace.exp ((-s) • Aᵀ) * NormedSpace.exp (s • Aᵀ)) *ᵥ lam s := by
              rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Aᵀ).smul_left (-s)).smul_right s),
                ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
        _ = NormedSpace.exp ((-s) • Aᵀ) *ᵥ g s := by rw [Matrix.mulVec_mulVec]
        _ = NormedSpace.exp ((-s) • Aᵀ) *ᵥ lam₀ := by rw [hconst]
    have hx_deriv : ∀ s : ℝ, HasDerivAt x (A *ᵥ x s - (B * Bᵀ) *ᵥ lam s) s := fun s ↦
      (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mp (hz_deriv s) (Sum.inl i)).congr_deriv (by
        change (energyOptimalHamMatrix A B *ᵥ z s) ∘ Sum.inl = _
        rw [show z s = Sum.elim (x s) (lam s) by ext (i | i) <;> rfl, energyOptimalHamMatrix_def,
          Matrix.fromBlocks_mulVec]; ext i; simp [x, lam, Matrix.neg_mulVec, sub_eq_add_neg])
    let y : ℝ → (n → ℝ) := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ x s
    have hy_deriv : ∀ s : ℝ, HasDerivAt y
        (-((NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) *ᵥ lam₀)) s :=
      fun s ↦ by
        have hcomp : HasDerivAt (fun r ↦ NormedSpace.exp ((-r) • A))
            (-(NormedSpace.exp ((-s) • A) * A)) s := by
          simpa [Function.comp_def, neg_smul, neg_one_smul] using
            (hasDerivAt_exp_smul A (-s)).scomp s (hasDerivAt_neg s)
        refine (hasDerivAt_mulVec_of_hasDerivAt hcomp (hx_deriv s)).congr_deriv ?_
        rw [Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          hlam_eq s, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc]
        simp [sub_eq_add_neg, Matrix.mul_assoc]
    have hcontM : Continuous fun s : ℝ ↦
        NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ) := by
      have hmul : Continuous fun s : ℝ ↦
          NormedSpace.exp ((-s) • A) * (B * Bᵀ) * NormedSpace.exp ((-s) • Aᵀ) :=
        ((continuous_exp_neg_smul A).mul continuous_const).mul (continuous_exp_neg_smul Aᵀ)
      simpa only [Matrix.mul_assoc] using hmul
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hy_deriv s)
      ((continuous_pi fun i ↦ by
        change Continuous fun s : ℝ ↦ ∑ j : n,
          (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) i j * lam₀ j
        fun_prop).neg.intervalIntegrable 0 t)
    have hcomm : (∫ s in (0 : ℝ)..t,
        -((NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) *ᵥ lam₀)) =
        -(Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 t *ᵥ lam₀) := by
      let ev : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
        ({ toFun := fun M ↦ M *ᵥ lam₀, map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ lam₀
           map_smul' := fun c M ↦ Matrix.smul_mulVec c M lam₀ } :
          Matrix n n ℝ →ₗ[ℝ] (n → ℝ)).toContinuousLinearMap
      rw [intervalIntegral.integral_neg, Matrix.weightedControllabilityGramian_def]
      congr 1; simpa [ev, one_smul] using
        ev.intervalIntegral_comp_comm (hcontM.intervalIntegrable (μ := volume) 0 t)
    rw [show y 0 = x₀ by simp [y, x, z, x₀], hcomm] at hftc
    have hy_t : y t = x₀ - Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 t *ᵥ lam₀ :=
      (sub_eq_iff_eq_add.mp hftc.symm).trans (by abel)
    have hx_t : x t = NormedSpace.exp (t • A) *ᵥ x₀ -
        (NormedSpace.exp (t • A) *
          Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 t) *ᵥ lam₀ := by
      calc x t = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) *ᵥ x t := by
              rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
                ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
        _ = NormedSpace.exp (t • A) *ᵥ y t := by rw [Matrix.mulVec_mulVec]
        _ = _ := by rw [hy_t, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [Matrix.fromBlocks_mulVec]; ext (i | i)
    · change x t i = _; rw [hx_t]; simp [x₀, lam₀, Matrix.neg_mulVec, sub_eq_add_neg]
    · change lam t i = _; rw [hlam_eq t]; simp [lam₀]
  ext i j; simpa only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply] using
    congrFun (hcol (Pi.single j 1)) i

/-- Under Kalman controllability of `(A, B)` and `0 < tf`, $\Phi_{12}(t_f)$ of
$\exp(t_f \mathcal{M}(A, B))$ is unconditionally invertible (`IsUnit`). -/
theorem isUnit_exp_energyOptimalHamMatrix_toBlocks₁₂_of_isControllable {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] {A : Matrix n n ℝ} {B : Matrix n p ℝ}
    (hctrl : Matrix.IsControllable A B) {tf : ℝ} (htf : 0 < tf) :
    IsUnit (NormedSpace.exp (tf • energyOptimalHamMatrix A B)).toBlocks₁₂ := by
  rw [exp_energyOptimalHamMatrix, Matrix.toBlocks_fromBlocks₁₂]
  have hpos : ∃ s₀ ∈ Ioo (0 : ℝ) tf, (0 : ℝ) < 1 :=
    ⟨tf / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩
  exact ((Matrix.isUnit_exp (tf • A)).mul
    (Matrix.isUnit_weightedControllabilityGramian_of_isControllable hctrl htf
      continuousOn_const (fun _ _ ↦ zero_le_one) hpos)).neg

/-- **LTI energy-optimal TPBVP solution and global optimality theorem**: for any controllable
pair `(A, B)`, `0 < tf`, and `x₀, xf : n → ℝ`, `linearTPBVPInitialCostate` yields an exact
optimal trajectory `(x_star, lam_star)` globally minimizing `Dynamics.controlEffortCost`. -/
theorem ltiEnergyOptimalTPBVP_optimal {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} (hctrl : Matrix.IsControllable A B)
    {tf : ℝ} (htf : 0 < tf) (x₀ xf : n → ℝ) :
    let Φ := NormedSpace.exp (tf • energyOptimalHamMatrix A B)
    let lam₀ := linearTPBVPInitialCostate Φ.toBlocks₁₁ Φ.toBlocks₁₂ x₀ xf
    let z : ℝ → (n ⊕ n → ℝ) :=
      fun t ↦ NormedSpace.exp (t • energyOptimalHamMatrix A B) *ᵥ Sum.elim x₀ lam₀
    let x_star : ℝ → (n → ℝ) := fun t ↦ z t ∘ Sum.inl
    let lam_star : ℝ → (n → ℝ) := fun t ↦ z t ∘ Sum.inr
    let u_star : ℝ → (p → ℝ) := fun t ↦ -(Bᵀ *ᵥ lam_star t)
    IsUnit Φ.toBlocks₁₂ ∧ x_star 0 = x₀ ∧ x_star tf = xf ∧
      (∀ t : ℝ, HasDerivAt x_star (A *ᵥ x_star t + B *ᵥ u_star t) t) ∧
      (∀ t : ℝ, lam_star t = NormedSpace.exp ((-t) • Aᵀ) *ᵥ lam₀) ∧
      controlEffortCost (fun t ↦ WithLp.toLp 2 (u_star t)) 0 tf =
        (1 / 2 : ℝ) *
          (lam₀ ⬝ᵥ (Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 tf *ᵥ lam₀)) ∧
      (∀ {x : ℝ → EuclideanSpace ℝ n} {u : ℝ → EuclideanSpace ℝ p},
        IsPiecewiseAdmissibleProcess
          (fun _ y w ↦ WithLp.toLp 2 (A *ᵥ y.ofLp + B *ᵥ w.ofLp))
          (fun _ _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) Set.univ 0 tf (WithLp.toLp 2 x₀) x u →
        x tf = WithLp.toLp 2 xf →
        controlEffortCost (fun t ↦ WithLp.toLp 2 (u_star t)) 0 tf ≤ controlEffortCost u 0 tf) := by
  intro Φ lam₀ z x_star lam_star u_star
  have hunit := isUnit_exp_energyOptimalHamMatrix_toBlocks₁₂_of_isControllable hctrl htf
  have hx0 : x_star 0 = x₀ := by ext i; simp [x_star, z]
  have hxf : x_star tf = xf := by
    have hb := linearTPBVP_solves_boundary (Φ₁₁ := Φ.toBlocks₁₁) (Φ₁₂ := Φ.toBlocks₁₂) hunit x₀ xf
    change (Φ *ᵥ Sum.elim x₀ lam₀) ∘ Sum.inl = xf
    nth_rw 1 [← Matrix.fromBlocks_toBlocks Φ]; rw [Matrix.fromBlocks_mulVec]
    ext i; exact congrFun hb i
  have hlam : ∀ t : ℝ, lam_star t = NormedSpace.exp ((-t) • Aᵀ) *ᵥ lam₀ := fun t ↦ by
    have hmul : z t = _ :=
      congrArg (fun M ↦ M *ᵥ Sum.elim x₀ lam₀) (exp_energyOptimalHamMatrix A B t)
    change z t ∘ Sum.inr = _; rw [hmul, Matrix.fromBlocks_mulVec]; ext i; simp
  have hx_deriv : ∀ t : ℝ, HasDerivAt x_star (A *ᵥ x_star t + B *ᵥ u_star t) t := fun t ↦ by
    have hz := Matrix.hasDerivAt_exp_smul_mulVec (energyOptimalHamMatrix A B) (Sum.elim x₀ lam₀) t
    refine (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mp hz (Sum.inl i)).congr_deriv ?_
    change ((energyOptimalHamMatrix A B * NormedSpace.exp (t • energyOptimalHamMatrix A B)) *ᵥ
      Sum.elim x₀ lam₀) ∘ Sum.inl = _
    rw [← Matrix.mulVec_mulVec]
    change (energyOptimalHamMatrix A B *ᵥ z t) ∘ Sum.inl = _
    rw [show z t = Sum.elim (x_star t) (lam_star t) by ext (i | i) <;> rfl,
      energyOptimalHamMatrix_def, Matrix.fromBlocks_mulVec]
    ext i; simp [x_star, u_star, lam_star, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec]
  have hcost : controlEffortCost (fun t ↦ WithLp.toLp 2 (u_star t)) 0 tf =
      (1 / 2 : ℝ) *
        (lam₀ ⬝ᵥ (Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 tf *ᵥ lam₀)) := by
    rw [controlEffortCost_toLp_eq, show (fun t ↦ (1 / 2 : ℝ) * (u_star t ⬝ᵥ u_star t)) =
      fun t ↦ (1 / 2 : ℝ) * ((1 : ℝ) * ((Bᵀ *ᵥ (NormedSpace.exp ((-t) • Aᵀ) *ᵥ lam₀)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp ((-t) • Aᵀ) *ᵥ lam₀)))) by funext t; simp [u_star, hlam t],
      intervalIntegral.integral_const_mul,
      ← Matrix.dotProduct_weightedControllabilityGramian_mulVec A B htf.le continuousOn_const lam₀]
  refine ⟨hunit, hx0, hxf, hx_deriv, hlam, hcost, fun {x u} hadm hterm ↦ ?_⟩
  let eN : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
    (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap.toContinuousLinearMap
  let eP : (p → ℝ) →L[ℝ] EuclideanSpace ℝ p :=
    (WithLp.linearEquiv 2 ℝ (p → ℝ)).symm.toLinearMap.toContinuousLinearMap
  let xE : ℝ → EuclideanSpace ℝ n := fun t ↦ WithLp.toLp 2 (x_star t)
  let uE : ℝ → EuclideanSpace ℝ p := fun t ↦ WithLp.toLp 2 (u_star t)
  let pE : ℝ → EuclideanSpace ℝ n := fun t ↦ WithLp.toLp 2 (lam_star t)
  let p'E : ℝ → EuclideanSpace ℝ n := fun t ↦ WithLp.toLp 2 (-(Aᵀ *ᵥ lam_star t))
  have hp_deriv : ∀ t : ℝ, HasDerivAt lam_star (-(Aᵀ *ᵥ lam_star t)) t := fun t ↦ by
    have hcomp := (Matrix.hasDerivAt_exp_smul_mulVec Aᵀ lam₀ (-t)).scomp t (hasDerivAt_neg t)
    rw [show (fun s ↦ NormedSpace.exp (s • Aᵀ) *ᵥ lam₀) ∘ Neg.neg = lam_star from
      funext fun s ↦ by simpa [Function.comp_def] using (hlam s).symm] at hcomp
    refine hcomp.congr_deriv ?_
    change (-1 : ℝ) • ((Aᵀ * NormedSpace.exp ((-t) • Aᵀ)) *ᵥ lam₀) = _
    rw [neg_one_smul, ← Matrix.mulVec_mulVec, ← hlam t]
  have hx_cont : Continuous x_star :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hlam_cont : Continuous lam_star :=
    continuous_iff_continuousAt.mpr fun t ↦ (hp_deriv t).continuousAt
  have hu_cont : Continuous u_star :=
    (Bᵀ.mulVecLin.toContinuousLinearMap.continuous.comp hlam_cont).neg
  have hadm_star : IsPiecewiseAdmissibleProcess
      (fun _ y w ↦ WithLp.toLp 2 (A *ᵥ y.ofLp + B *ᵥ w.ofLp))
      (fun _ _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) Set.univ 0 tf (WithLp.toLp 2 x₀) xE uE :=
    isPiecewiseAdmissibleProcess_iff.mpr ⟨by simp [xE, hx0],
      (eN.continuous.comp hx_cont).continuousOn, fun _ _ ↦ Set.mem_univ _,
      (eN.continuous.comp ((A.mulVecLin.toContinuousLinearMap.continuous.comp hx_cont).add
        (B.mulVecLin.toContinuousLinearMap.continuous.comp hu_cont))).intervalIntegrable 0 tf,
      (continuous_const.mul ((eP.continuous.comp hu_cont).norm.pow 2)).intervalIntegrable 0 tf,
      ∅, fun t _ ↦ (eN.hasFDerivAt.comp_hasDerivAt t (hx_deriv t)).congr_deriv
        (by simp [eN, xE, uE])⟩
  have hpE_cont : ContinuousOn pE (Icc 0 tf) :=
    eN.continuous.comp_continuousOn hlam_cont.continuousOn
  have hp'E_int : IntervalIntegrable p'E volume 0 tf :=
    (eN.continuous.comp
      (Aᵀ.mulVecLin.toContinuousLinearMap.continuous.comp hlam_cont).neg).intervalIntegrable 0 tf
  have hbolza := bolzaCost_le_of_pontryagin_fixed_endpoint (Φ := fun _ ↦ (0 : ℝ))
    htf.le hadm_star (by simp [xE, hxf]) hpE_cont hp'E_int
    (F_p := ∅) (fun t _ ↦ eN.hasFDerivAt.comp_hasDerivAt t (hp_deriv t))
    (fun t _ w _ ↦ by
      simp only [pontryaginHamiltonian_apply, xE, uE]
      have hdot : ∀ v : p → ℝ, inner ℝ (pE t) (WithLp.toLp 2 (A *ᵥ x_star t + B *ᵥ v)) =
          lam_star t ⬝ᵥ (A *ᵥ x_star t) + (Bᵀ *ᵥ lam_star t) ⬝ᵥ v := fun v ↦ by
        simp only [pE, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [add_dotProduct, dotProduct_comm _ (lam_star t), dotProduct_comm (B *ᵥ v) (lam_star t)]
        congr 1; rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
      change (1 / 2 : ℝ) * ‖WithLp.toLp 2 (u_star t)‖ ^ 2 +
          inner ℝ (pE t) (WithLp.toLp 2 (A *ᵥ x_star t + B *ᵥ u_star t)) ≤
        (1 / 2 : ℝ) * ‖w‖ ^ 2 + inner ℝ (pE t) (WithLp.toLp 2 (A *ᵥ x_star t + B *ᵥ w.ofLp))
      rw [hdot w.ofLp, hdot (u_star t), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]; simp only [sq]
      change (1 / 2 : ℝ) * (u_star t ⬝ᵥ u_star t) +
          (lam_star t ⬝ᵥ (A *ᵥ x_star t) + (Bᵀ *ᵥ lam_star t) ⬝ᵥ u_star t) ≤
        (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ w.ofLp) +
          (lam_star t ⬝ᵥ (A *ᵥ x_star t) + (Bᵀ *ᵥ lam_star t) ⬝ᵥ w.ofLp)
      have hsq : 0 ≤ (w.ofLp - u_star t) ⬝ᵥ (w.ofLp - u_star t) := by
        rw [dotProduct]
        exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((w.ofLp - u_star t) i)
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm w.ofLp (u_star t)] at hsq
      have hu_eq : Bᵀ *ᵥ lam_star t = -u_star t := by simp [u_star]
      have h1 : (Bᵀ *ᵥ lam_star t) ⬝ᵥ w.ofLp = -(u_star t ⬝ᵥ w.ofLp) := by
        rw [hu_eq, neg_dotProduct]
      have h2 : (Bᵀ *ᵥ lam_star t) ⬝ᵥ u_star t = -(u_star t ⬝ᵥ u_star t) := by
        rw [hu_eq, neg_dotProduct]
      rw [h1, h2]; linarith)
    (fun t _ y w _ ↦ by
      simp only [pontryaginHamiltonian_apply, xE]
      have hid1 : -inner ℝ (p'E t) (y - WithLp.toLp 2 (x_star t)) =
          (y.ofLp - x_star t) ⬝ᵥ (Aᵀ *ᵥ lam_star t) := by
        simp only [p'E, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_sub,
          dotProduct_neg]; ring
      have hid2 : (1 / 2 : ℝ) * ‖w‖ ^ 2 +
            inner ℝ (pE t) (WithLp.toLp 2 (A *ᵥ y.ofLp + B *ᵥ w.ofLp)) -
          ((1 / 2 : ℝ) * ‖w‖ ^ 2 +
            inner ℝ (pE t) (WithLp.toLp 2 (A *ᵥ x_star t + B *ᵥ w.ofLp))) =
          (y.ofLp - x_star t) ⬝ᵥ (Aᵀ *ᵥ lam_star t) := by
        simp only [pE, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [add_sub_add_left_eq_sub, ← sub_dotProduct, add_sub_add_right_eq_sub, ← mulVec_sub,
          dotProduct_comm _ (lam_star t), dotProduct_mulVec, ← Matrix.mulVec_transpose,
          dotProduct_comm]
      linarith [hid1, hid2])
    hadm hterm
  rwa [← controlEffortCost_eq_bolzaCost xE uE, ← controlEffortCost_eq_bolzaCost x u] at hbolza

end LinearTPBVPInversion

/-! ### 4. Second-order LTI controllability and Clohessy–Wiltshire bridge -/

section SecondOrderControllabilityAndCW

/-- Block second-order LTI state matrix $\begin{bmatrix} 0 & I \\ A_0 & A_1 \end{bmatrix}$ on
`d ⊕ d`. -/
def secondOrderSystemMatrix {d : Type*} [DecidableEq d] (A₀ A₁ : Matrix d d ℝ) :
    Matrix (d ⊕ d) (d ⊕ d) ℝ := Matrix.fromBlocks 0 1 A₀ A₁

/-- Definitional unfolding of `Dynamics.secondOrderSystemMatrix`. -/
theorem secondOrderSystemMatrix_def {d : Type*} [DecidableEq d] (A₀ A₁ : Matrix d d ℝ) :
    secondOrderSystemMatrix A₀ A₁ = Matrix.fromBlocks 0 1 A₀ A₁ := rfl

/-- Entrywise evaluation of `Dynamics.secondOrderSystemMatrix`. -/
@[simp, grind =] lemma secondOrderSystemMatrix_apply {d : Type*} [DecidableEq d]
    (A₀ A₁ : Matrix d d ℝ) (i j : d ⊕ d) :
    secondOrderSystemMatrix A₀ A₁ i j = Matrix.fromBlocks 0 1 A₀ A₁ i j := rfl

/-- Block second-order LTI input matrix $\begin{bmatrix} 0 \\ I \end{bmatrix}$ on `(d ⊕ d) × d`.
-/
def secondOrderInputMatrix {d : Type*} [DecidableEq d] : Matrix (d ⊕ d) d ℝ :=
  Matrix.of fun i j ↦ match i with | Sum.inl _ => 0 | Sum.inr i' => (1 : Matrix d d ℝ) i' j

/-- Definitional unfolding of `Dynamics.secondOrderInputMatrix`. -/
theorem secondOrderInputMatrix_def {d : Type*} [DecidableEq d] :
    secondOrderInputMatrix (d := d) =
      Matrix.of fun i j ↦ match i with | Sum.inl _ => 0 | Sum.inr i' => (1 : Matrix d d ℝ) i' j :=
  rfl

/-- Entrywise evaluation of `Dynamics.secondOrderInputMatrix`. -/
@[simp, grind =] lemma secondOrderInputMatrix_apply {d : Type*} [DecidableEq d]
    (i : d ⊕ d) (j : d) :
    secondOrderInputMatrix i j =
      match i with | Sum.inl _ => 0 | Sum.inr i' => (1 : Matrix d d ℝ) i' j := rfl

@[simp] lemma secondOrderInputMatrix_mulVec {d : Type*} [Fintype d] [DecidableEq d] (u : d → ℝ) :
    secondOrderInputMatrix *ᵥ u = Sum.elim (0 : d → ℝ) u := by
  ext (i | i) <;> simp [Matrix.mulVec, dotProduct, secondOrderInputMatrix_apply, Matrix.one_apply]

/-- **Unconditional controllability of second-order LTI systems**: for EVERY `A₀, A₁`,
`(secondOrderSystemMatrix A₀ A₁, secondOrderInputMatrix)` is Kalman controllable. -/
theorem isControllable_secondOrderSystemMatrix {d : Type*} [Fintype d] [DecidableEq d]
    (A₀ A₁ : Matrix d d ℝ) :
    Matrix.IsControllable (secondOrderSystemMatrix A₀ A₁) secondOrderInputMatrix := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  let r : d → ℝ := x ∘ Sum.inl; let v : d → ℝ := x ∘ Sum.inr
  have h0 := Matrix.pow_mul_mulVec_mem_reachableSubmodule
    (secondOrderSystemMatrix A₀ A₁) secondOrderInputMatrix 0 (v - A₁ *ᵥ r)
  have h1 := Matrix.pow_mul_mulVec_mem_reachableSubmodule
    (secondOrderSystemMatrix A₀ A₁) secondOrderInputMatrix 1 r
  rw [show x = (secondOrderSystemMatrix A₀ A₁ ^ 1 * secondOrderInputMatrix) *ᵥ r +
      (secondOrderSystemMatrix A₀ A₁ ^ 0 * secondOrderInputMatrix) *ᵥ (v - A₁ *ᵥ r) by
    rw [pow_zero, pow_one, Matrix.one_mul, ← Matrix.mulVec_mulVec, secondOrderInputMatrix_mulVec,
      secondOrderInputMatrix_mulVec, secondOrderSystemMatrix_def, Matrix.fromBlocks_mulVec]
    ext (i | i) <;> simp [r, v]]
  exact add_mem h1 h0

/-- Unconditional TPBVP block invertibility for every second-order LTI system and `0 < tf`. -/
theorem isUnit_secondOrder_energyOptimal_block₁₂ {d : Type*} [Fintype d] [DecidableEq d]
    (A₀ A₁ : Matrix d d ℝ) {tf : ℝ} (htf : 0 < tf) :
    IsUnit (NormedSpace.exp (tf •
      energyOptimalHamMatrix (secondOrderSystemMatrix A₀ A₁) secondOrderInputMatrix)).toBlocks₁₂ :=
  isUnit_exp_energyOptimalHamMatrix_toBlocks₁₂_of_isControllable
    (isControllable_secondOrderSystemMatrix A₀ A₁) htf

/-- Compatibility between `Dynamics.energyOptimalHamMatrix` for a second-order LTI system and
`Dynamics.energyOptimalAugmentedField`. -/
theorem secondOrderHamMatrix_compatible_augmentedField {d : ℕ}
    (A₀ A₁ : Matrix (Fin d) (Fin d) ℝ) (r v lamR lamV : Fin d → ℝ) :
    let w := energyOptimalHamMatrix (secondOrderSystemMatrix A₀ A₁) secondOrderInputMatrix *ᵥ
      Sum.elim (Sum.elim r v) (Sum.elim lamR lamV)
    (w ∘ Sum.inl ∘ Sum.inl, w ∘ Sum.inl ∘ Sum.inr, w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr) =
      energyOptimalAugmentedField (fun y z ↦ A₀ *ᵥ y + A₁ *ᵥ z) r v lamR lamV := by
  intro w
  have hBBT : (secondOrderInputMatrix (d := Fin d)) * (secondOrderInputMatrix (d := Fin d))ᵀ =
      Matrix.fromBlocks 0 0 0 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, secondOrderInputMatrix_apply, Matrix.one_apply]
  rw [show energyOptimalAugmentedField (fun y z ↦ A₀ *ᵥ y + A₁ *ᵥ z) r v lamR lamV =
      (v, A₀ *ᵥ r + A₁ *ᵥ v - lamV, -(A₀ᵀ *ᵥ lamV), -lamR - A₁ᵀ *ᵥ lamV) by
    simpa using energyOptimalAugmentedField_affine A₀ A₁ 0 r v lamR lamV]
  have hw₁ : w ∘ Sum.inl = Sum.elim v (A₀ *ᵥ r + A₁ *ᵥ v - lamV) := by
    change ((energyOptimalHamMatrix (secondOrderSystemMatrix A₀ A₁) secondOrderInputMatrix) *ᵥ
      Sum.elim (Sum.elim r v) (Sum.elim lamR lamV)) ∘ Sum.inl = _
    rw [energyOptimalHamMatrix_def, hBBT, Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    change (secondOrderSystemMatrix A₀ A₁ *ᵥ Sum.elim r v +
        (-Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ Sum.elim lamR lamV) = _
    rw [secondOrderSystemMatrix_def, Matrix.fromBlocks_neg, Matrix.fromBlocks_mulVec,
      Matrix.fromBlocks_mulVec]; ext (i | i) <;> simp [Matrix.neg_mulVec, sub_eq_add_neg]
  have hw₂ : w ∘ Sum.inr = Sum.elim (-(A₀ᵀ *ᵥ lamV)) (-lamR - A₁ᵀ *ᵥ lamV) := by
    change ((energyOptimalHamMatrix (secondOrderSystemMatrix A₀ A₁) secondOrderInputMatrix) *ᵥ
      Sum.elim (Sum.elim r v) (Sum.elim lamR lamV)) ∘ Sum.inr = _
    rw [energyOptimalHamMatrix_def, hBBT, Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    change (0 *ᵥ Sum.elim r v + (-(secondOrderSystemMatrix A₀ A₁)ᵀ) *ᵥ Sum.elim lamR lamV) = _
    rw [secondOrderSystemMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_mulVec]; ext (i | i) <;> simp [Matrix.neg_mulVec, sub_eq_add_neg, add_comm]
  ext i <;> [exact congrFun hw₁ (Sum.inl i); exact congrFun hw₁ (Sum.inr i);
    exact congrFun hw₂ (Sum.inl i); exact congrFun hw₂ (Sum.inr i)]

private theorem isControllable_reindex_smul {n n' m : Type*} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : Matrix.IsControllable A B) (e : n ≃ n') {c : ℝ} (hc : c ≠ 0) :
    Matrix.IsControllable (Matrix.reindex e e A) (c • Matrix.reindex e (Equiv.refl m) B) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff'] at hctrl ⊢; intro y
  let S := Matrix.reachableSubmodule (Matrix.reindex e e A) (c • Matrix.reindex e (Equiv.refl m) B)
  have hmem : ∀ z ∈ Matrix.reachableSubmodule A B, (c • (z ∘ e.symm)) ∈ S := by
    intro z hz; rw [Matrix.reachableSubmodule_def] at hz
    refine Submodule.iSup_induction (motive := fun z ↦ (c • (z ∘ e.symm)) ∈ S) _ hz
      (fun k w hw ↦ ?_) (by simp) (fun _ _ hx hy' ↦ by
        convert add_mem hx hy' using 1; ext i; simp [Function.comp_apply, mul_add])
    rcases hw with ⟨u, rfl⟩
    have heq : c • ((A ^ k * B).mulVecLin u ∘ e.symm) =
        ((Matrix.reindex e e A) ^ k * (c • Matrix.reindex e (Equiv.refl m) B)) *ᵥ u := by
      have hpow : (Matrix.reindex e e A) ^ k = Matrix.reindex e e (A ^ k) :=
        (map_pow (Matrix.reindexAlgEquiv ℝ ℝ e) A k).symm
      rw [hpow, Matrix.mul_smul, Matrix.smul_mulVec]; congr 1; ext i'
      simp only [Matrix.mulVecLin_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.reindex_apply, Equiv.refl_symm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦
        (Equiv.sum_comp e.symm fun a ↦ (A ^ k) (e.symm i') a * B a j * u j).symm
    rw [heq]; exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ k u
  convert hmem _ (hctrl (c⁻¹ • (y ∘ e))) using 1; ext i'; simp [hc]

/-- Clohessy–Wiltshire $3 \times 3$ gravitational stiffness matrix
$\mathrm{diag}(3\gamma^2, 0, -\gamma^2)$. -/
def cwStiffnessMatrix (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![3 * γ ^ 2, 0, -(γ ^ 2)]

/-- Definitional unfolding of `Dynamics.cwStiffnessMatrix`. -/
theorem cwStiffnessMatrix_def (γ : ℝ) :
    cwStiffnessMatrix γ = Matrix.diagonal ![3 * γ ^ 2, 0, -(γ ^ 2)] := rfl

/-- Entrywise evaluation of `Dynamics.cwStiffnessMatrix`. -/
@[simp, grind =] lemma cwStiffnessMatrix_apply (γ : ℝ) (i j : Fin 3) :
    cwStiffnessMatrix γ i j = Matrix.diagonal ![3 * γ ^ 2, 0, -(γ ^ 2)] i j := rfl

/-- Clohessy–Wiltshire $3 \times 3$ Coriolis coupling matrix. -/
def cwCoriolisMatrix (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 2 * γ, 0], ![-(2 * γ), 0, 0], ![0, 0, 0]]

/-- Definitional unfolding of `Dynamics.cwCoriolisMatrix`. -/
theorem cwCoriolisMatrix_def (γ : ℝ) :
    cwCoriolisMatrix γ = ![![0, 2 * γ, 0], ![-(2 * γ), 0, 0], ![0, 0, 0]] := rfl

/-- Entrywise evaluation of `Dynamics.cwCoriolisMatrix`. -/
@[simp, grind =] lemma cwCoriolisMatrix_apply (γ : ℝ) (i j : Fin 3) :
    cwCoriolisMatrix γ i j = ![![0, 2 * γ, 0], ![-(2 * γ), 0, 0], ![0, 0, 0]] i j := rfl

private lemma finSumFinEquiv_symm_eq (k : Fin 6) :
    finSumFinEquiv.symm k =
      ((if h : k.1 < 3 then Sum.inl ⟨k.1, h⟩ else
        Sum.inr ⟨k.1 - 3, by have := k.2; omega⟩) : Fin 3 ⊕ Fin 3) := by
  fin_cases k <;> rfl

/-- Identification of `Dynamics.cwGenerator γ` with the reindexed second-order LTI system matrix
`Dynamics.secondOrderSystemMatrix (cwStiffnessMatrix γ) (cwCoriolisMatrix γ)`. -/
theorem cwGenerator_eq_reindex_secondOrderSystemMatrix (γ : ℝ) :
    cwGenerator γ = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (secondOrderSystemMatrix (cwStiffnessMatrix γ) (cwCoriolisMatrix γ)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cwGenerator_apply, Matrix.reindex_apply, secondOrderSystemMatrix_apply,
      finSumFinEquiv_symm_eq]

/-- Identification of `Dynamics.cwThrustInputMat m_s` with the scaled reindexed second-order
input matrix. -/
theorem cwThrustInputMat_eq_smul_reindex (m_s : ℝ) :
    cwThrustInputMat m_s =
      m_s⁻¹ • Matrix.reindex finSumFinEquiv (Equiv.refl (Fin 3)) secondOrderInputMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cwThrustInputMat_apply, Matrix.reindex_apply, secondOrderInputMatrix_apply,
      finSumFinEquiv_symm_eq]

/-- **Unconditional controllability of Clohessy–Wiltshire dynamics** for every
$\gamma \in \mathbb{R}$ and nonzero spacecraft mass $m_s \neq 0$. -/
theorem isControllable_cwGenerator (γ : ℝ) {m_s : ℝ} (hm : m_s ≠ 0) :
    Matrix.IsControllable (cwGenerator γ) (cwThrustInputMat m_s) := by
  rw [cwGenerator_eq_reindex_secondOrderSystemMatrix, cwThrustInputMat_eq_smul_reindex]
  exact isControllable_reindex_smul
    (isControllable_secondOrderSystemMatrix (cwStiffnessMatrix γ) (cwCoriolisMatrix γ))
    finSumFinEquiv (inv_ne_zero hm)

/-- Invertibility of $\Phi_{12}(t_f)$ of
$\exp(t_f \mathcal{M}(A_{\mathrm{CW}}(\gamma), B_{\mathrm{in}}(m_s)))$ for all
$\gamma \in \mathbb{R}$, $m_s \neq 0$, and $t_f > 0$. -/
theorem isUnit_cwEnergyOptimal_block₁₂ (γ : ℝ) {m_s tf : ℝ} (hm : m_s ≠ 0) (htf : 0 < tf) :
    IsUnit (NormedSpace.exp (tf •
      energyOptimalHamMatrix (cwGenerator γ) (cwThrustInputMat m_s))).toBlocks₁₂ :=
  isUnit_exp_energyOptimalHamMatrix_toBlocks₁₂_of_isControllable
    (isControllable_cwGenerator γ hm) htf

end SecondOrderControllabilityAndCW

/-! ### 5. Coordinate scaling invariance of optimal costates -/

section ScalingInvariance

/-- Uniform scaling `κ` scales `Dynamics.energyControlHamiltonian` by `κ ^ 2`. -/
theorem energyControlHamiltonian_smul_state_costate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → E → E) {κ : ℝ} (hκ : κ ≠ 0) (r v lamR lamV u : E) :
    energyControlHamiltonian (fun y w ↦ κ • f (κ⁻¹ • y) (κ⁻¹ • w))
        (κ • r) (κ • v) (κ • lamR) (κ • lamV) (κ • u) =
      κ ^ 2 * energyControlHamiltonian f r v lamR lamV u := by
  simp only [energyControlHamiltonian_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_smul_smul₀ hκ, ← smul_add, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

/-- Uniform coordinate scaling invariance of `Dynamics.energyOptimalAugmentedField`. -/
theorem energyOptimalAugmentedField_smul_scaling {d : ℕ}
    (f : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) {κ : ℝ} (hκ : κ ≠ 0)
    {r v : Fin d → ℝ} (hr : DifferentiableAt ℝ (fun y ↦ f y v) r)
    (hv : DifferentiableAt ℝ (fun w ↦ f r w) v) (lamR lamV : Fin d → ℝ) :
    let F := energyOptimalAugmentedField f r v lamR lamV
    energyOptimalAugmentedField (fun y w ↦ κ • f (κ⁻¹ • y) (κ⁻¹ • w))
        (κ • r) (κ • v) (κ • lamR) (κ • lamV) =
      (κ • F.1, κ • F.2.1, κ • F.2.2.1, κ • F.2.2.2) := by
  intro F
  have hinv : ∀ z : Fin d → ℝ, HasFDerivAt (fun y : Fin d → ℝ ↦ κ⁻¹ • y)
      (κ⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ)) (κ • z) := fun z ↦
    ((ContinuousLinearMap.id ℝ (Fin d → ℝ)).hasFDerivAt.const_smul κ⁻¹).congr_fderiv rfl
  have hfd_r : fderiv ℝ (fun y ↦ κ • f (κ⁻¹ • y) (κ⁻¹ • (κ • v))) (κ • r) =
      fderiv ℝ (fun y ↦ f y v) r := by
    rw [show (fun y ↦ κ • f (κ⁻¹ • y) (κ⁻¹ • (κ • v))) = fun y ↦ κ • f (κ⁻¹ • y) v by
      funext y; rw [inv_smul_smul₀ hκ]]
    have hr_at : HasFDerivAt (fun y ↦ f y v) (fderiv ℝ (fun y ↦ f y v) r) (κ⁻¹ • (κ • r)) := by
      rw [inv_smul_smul₀ hκ]; exact hr.hasFDerivAt
    refine ((hr_at.comp (κ • r) (hinv r)).const_smul κ).fderiv.trans ?_; ext x i; simp [hκ]
  have hfd_v : fderiv ℝ (fun w ↦ κ • f (κ⁻¹ • (κ • r)) (κ⁻¹ • w)) (κ • v) =
      fderiv ℝ (fun w ↦ f r w) v := by
    rw [show (fun w ↦ κ • f (κ⁻¹ • (κ • r)) (κ⁻¹ • w)) = fun w ↦ κ • f r (κ⁻¹ • w) by
      funext w; rw [inv_smul_smul₀ hκ]]
    have hv_at : HasFDerivAt (fun w ↦ f r w) (fderiv ℝ (fun w ↦ f r w) v) (κ⁻¹ • (κ • v)) := by
      rw [inv_smul_smul₀ hκ]; exact hv.hasFDerivAt
    refine ((hv_at.comp (κ • v) (hinv v)).const_smul κ).fderiv.trans ?_; ext x i; simp [hκ]
  conv_lhs => rw [energyOptimalAugmentedField_apply, hfd_r, hfd_v]
  simp only [inv_smul_smul₀ hκ, F, energyOptimalAugmentedField_apply]
  refine Prod.ext rfl (Prod.ext (by simp [smul_sub]) (Prod.ext ?_ ?_))
  · simp [Matrix.mulVec_smul, smul_neg]
  · simp [Matrix.mulVec_smul, smul_sub, smul_neg]

/-- Linearity of `Dynamics.linearTPBVPInitialCostate` under uniform state scaling. -/
theorem linearTPBVPInitialCostate_smul {m : Type*} [Fintype m] [DecidableEq m]
    (Φ₁₁ Φ₁₂ : Matrix m m ℝ) (κ : ℝ) (x₀ xf : m → ℝ) :
    linearTPBVPInitialCostate Φ₁₁ Φ₁₂ (κ • x₀) (κ • xf) =
      κ • linearTPBVPInitialCostate Φ₁₁ Φ₁₂ x₀ xf := by
  simp [linearTPBVPInitialCostate_apply, Matrix.mulVec_smul, ← smul_sub]

/-- Unscaled costate recovery: for `κ ≠ 0`, multiplying the scaled TPBVP initial costate by
`κ⁻¹` recovers `linearTPBVPInitialCostate Φ₁₁ Φ₁₂ x₀ xf`. -/
theorem linearTPBVPInitialCostate_inv_smul {m : Type*} [Fintype m] [DecidableEq m]
    (Φ₁₁ Φ₁₂ : Matrix m m ℝ) {κ : ℝ} (hκ : κ ≠ 0) (x₀ xf : m → ℝ) :
    κ⁻¹ • linearTPBVPInitialCostate Φ₁₁ Φ₁₂ (κ • x₀) (κ • xf) =
      linearTPBVPInitialCostate Φ₁₁ Φ₁₂ x₀ xf := by
  rw [linearTPBVPInitialCostate_smul, inv_smul_smul₀ hκ]

end ScalingInvariance

/-! ### 6. Concrete 1D double-integrator and Clohessy–Wiltshire TPBVP witnesses -/

section Witnesses

private lemma exp_smul_of_pow_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℝ} {k : ℕ} (hk : N ^ k = 0) (s : ℝ) :
    NormedSpace.exp (s • N) = ∑ j ∈ Finset.range k, (Nat.factorial j : ℝ)⁻¹ • (s • N) ^ j := by
  open scoped Matrix.Norms.L2Operator in
  have hvan : ∀ m : ℕ, m ∉ Finset.range k → (Nat.factorial m : ℝ)⁻¹ • (s • N) ^ m = 0 :=
    fun m hm ↦ by
      rw [smul_pow, ← Nat.sub_add_cancel (not_lt.mp (Finset.mem_range.not.mp hm)), pow_add N, hk,
        mul_zero, smul_zero, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact tsum_eq_sum fun m hm ↦ by simpa [NormedSpace.expSeries_apply_eq] using hvan m hm

/-- Closed-form nilpotent exponential and exact minimum-energy TPBVP witness for the 1D double
integrator ($d = 1$, $A_0 = 0$, $A_1 = 0$) on $[0, 1]$ with $x_0 = (0, 0)$ and $x_f = (1, 0)$. -/
theorem witness_doubleIntegrator_tpbvp :
    (∀ tf : ℝ, 0 < tf →
      let A := secondOrderSystemMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
      let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := secondOrderInputMatrix
      let Φ := NormedSpace.exp (tf • energyOptimalHamMatrix A B)
      IsUnit Φ.toBlocks₁₂ ∧ Φ.toBlocks₁₂.det = tf ^ 4 / 12 ∧
        Φ.toBlocks₁₂ (Sum.inl 0) (Sum.inl 0) = tf ^ 3 / 6 ∧
        Φ.toBlocks₁₂ (Sum.inl 0) (Sum.inr 0) = -(tf ^ 2 / 2) ∧
        Φ.toBlocks₁₂ (Sum.inr 0) (Sum.inl 0) = tf ^ 2 / 2 ∧
        Φ.toBlocks₁₂ (Sum.inr 0) (Sum.inr 0) = -tf) ∧
    (let A := secondOrderSystemMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
     let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := secondOrderInputMatrix
     let Φ := NormedSpace.exp ((1 : ℝ) • energyOptimalHamMatrix A B)
     let x₀ : Fin 1 ⊕ Fin 1 → ℝ := 0
     let xf : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![0]
     let lam₀ := linearTPBVPInitialCostate Φ.toBlocks₁₁ Φ.toBlocks₁₂ x₀ xf
     let u_star : ℝ → Fin 1 → ℝ := fun t ↦ -(Bᵀ *ᵥ (NormedSpace.exp ((-t) • Aᵀ) *ᵥ lam₀))
     lam₀ = Sum.elim ![-12] ![-6] ∧ (∀ t : ℝ, u_star t = fun _ ↦ 6 - 12 * t) ∧
       controlEffortCost (fun t ↦ WithLp.toLp 2 (u_star t)) 0 1 = 6 ∧
       (∀ {x : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} {u : ℝ → EuclideanSpace ℝ (Fin 1)},
         IsPiecewiseAdmissibleProcess (fun _ y w ↦ WithLp.toLp 2 (A *ᵥ y.ofLp + B *ᵥ w.ofLp))
           (fun _ _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) Set.univ 0 1 (WithLp.toLp 2 x₀) x u →
         x 1 = WithLp.toLp 2 xf → 6 ≤ controlEffortCost u 0 1)) := by
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    secondOrderSystemMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
  let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := secondOrderInputMatrix
  have hA2 : A ^ 2 = 0 := by
    rw [pow_two]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, secondOrderSystemMatrix_apply]
  have hAT2 : Aᵀ ^ 2 = 0 := by rw [← Matrix.transpose_pow, hA2, Matrix.transpose_zero]
  have hM2 : (energyOptimalHamMatrix A B) ^ 2 =
      Matrix.fromBlocks 0 (Matrix.fromBlocks 0 (-1) 1 0) 0 0 := by
    rw [pow_two]; ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, energyOptimalHamMatrix_apply, A, B, secondOrderSystemMatrix_apply,
        secondOrderInputMatrix_apply]
  have hM3 : (energyOptimalHamMatrix A B) ^ 3 =
      Matrix.fromBlocks 0 (Matrix.fromBlocks 1 0 0 0) 0 0 := by
    rw [pow_succ', hM2]; ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> fin_cases i <;>
      fin_cases j <;> simp [Matrix.mul_apply, energyOptimalHamMatrix_apply, A, B,
        secondOrderSystemMatrix_apply, secondOrderInputMatrix_apply]
  have hM4 : (energyOptimalHamMatrix A B) ^ 4 = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hM2, pow_two, Matrix.fromBlocks_multiply]; simp
  have hexpM : ∀ tf : ℝ,
      (NormedSpace.exp (tf • energyOptimalHamMatrix A B)).toBlocks₁₂ =
        Matrix.fromBlocks ((tf ^ 3 / 6) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((-(tf ^ 2 / 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((tf ^ 2 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((-tf) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := fun tf ↦ by
    rw [exp_smul_of_pow_eq_zero hM4 tf]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    · change (∑ k ∈ Finset.range 4,
          (Nat.factorial k : ℝ)⁻¹ • (tf • energyOptimalHamMatrix A B) ^ k)
          (Sum.inl _) (Sum.inr _) = _
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_zero, pow_one, smul_pow,
        hM2, hM3, energyOptimalHamMatrix_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        inv_one, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, B, secondOrderInputMatrix_apply,
        Matrix.transpose_apply]
      norm_num [show Nat.factorial 3 = 6 by decide]; first | done | ring
  have hpart1 : ∀ tf : ℝ, 0 < tf →
      let Φ := NormedSpace.exp (tf • energyOptimalHamMatrix A B)
      IsUnit Φ.toBlocks₁₂ ∧ Φ.toBlocks₁₂.det = tf ^ 4 / 12 ∧
        Φ.toBlocks₁₂ (Sum.inl 0) (Sum.inl 0) = tf ^ 3 / 6 ∧
        Φ.toBlocks₁₂ (Sum.inl 0) (Sum.inr 0) = -(tf ^ 2 / 2) ∧
        Φ.toBlocks₁₂ (Sum.inr 0) (Sum.inl 0) = tf ^ 2 / 2 ∧
        Φ.toBlocks₁₂ (Sum.inr 0) (Sum.inr 0) = -tf := fun tf htf ↦ by
    have hblk := hexpM tf
    have hs0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := rfl
    have hs1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := rfl
    have hdet :
        (NormedSpace.exp (tf • energyOptimalHamMatrix A B)).toBlocks₁₂.det = tf ^ 4 / 12 := by
      rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 1) (n := 1)).symm _,
        Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, hs0, hs1, hblk]; simp; ring
    refine ⟨isUnit_secondOrder_energyOptimal_block₁₂ _ _ htf, hdet, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hblk]; simp
  refine ⟨hpart1, ?_⟩
  intro A' B' Φ x₀ xf lam₀ u_star
  have hunit := (hpart1 1 zero_lt_one).1; have hblk1 := hexpM 1
  have hlam₀_eq : lam₀ = Sum.elim ![-12] ![-6] := by
    symm; rw [← linearTPBVP_boundary_eq_iff hunit x₀ xf]
    ext (i | i) <;> fin_cases i <;>
    · simp only [x₀, xf, Matrix.mulVec_zero, zero_add, hblk1, Matrix.fromBlocks_mulVec]
      simp [Matrix.mulVec, dotProduct]; norm_num
  have hu_eq : ∀ t : ℝ, u_star t = fun _ ↦ 6 - 12 * t := fun t ↦ by
    ext j; fin_cases j
    have hexpAT : NormedSpace.exp ((-t) • A'ᵀ) = 1 + (-t) • A'ᵀ := by
      change NormedSpace.exp ((-t) • Aᵀ) = 1 + (-t) • Aᵀ
      rw [exp_smul_of_pow_eq_zero hAT2 (-t), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty]; simp
    simp only [u_star, hlam₀_eq, hexpAT, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hmul : A'ᵀ *ᵥ Sum.elim ![-12] ![-6] = Sum.elim ![0] ![-12] := by
      ext (i | i) <;> fin_cases i <;>
        simp [A', secondOrderSystemMatrix_apply, Matrix.mulVec, dotProduct]
    rw [hmul]; simp [B', Matrix.mulVec, dotProduct, secondOrderInputMatrix_apply]; ring
  have hcost : controlEffortCost (fun t ↦ WithLp.toLp 2 (u_star t)) 0 1 = 6 := by
    rw [controlEffortCost_toLp_eq, show (fun t ↦ (1 / 2 : ℝ) * (u_star t ⬝ᵥ u_star t)) =
      fun t ↦ (1 / 2 : ℝ) * (6 - 12 * t) ^ 2 by funext t; rw [hu_eq t]; simp [dotProduct, sq]]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ 18 * s - 36 * s ^ 2 + 24 * s ^ 3)
          ((1 / 2 : ℝ) * (6 - 12 * t) ^ 2) t := fun t _ ↦
      (((hasDerivAt_id t).const_mul (18 : ℝ)).sub
        ((hasDerivAt_pow 2 t).const_mul (36 : ℝ))).add
        ((hasDerivAt_pow 3 t).const_mul (24 : ℝ)) |>.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * (6 - 12 * t) ^ 2) volume 0 1 :=
      (continuous_const.mul ((continuous_const.sub
        (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num
  refine ⟨hlam₀_eq, hu_eq, hcost, fun {x u} hadm hterm ↦ ?_⟩
  have hfull := ltiEnergyOptimalTPBVP_optimal (isControllable_secondOrderSystemMatrix
    (0 : Matrix (Fin 1) (Fin 1) ℝ) 0) zero_lt_one x₀ xf
  have hcost_le := hfull.2.2.2.2.2.2 hadm hterm
  have heq_u : (fun t ↦ WithLp.toLp 2 (-(B'ᵀ *ᵥ
      (NormedSpace.exp (t • energyOptimalHamMatrix A' B') *ᵥ Sum.elim x₀ lam₀) ∘ Sum.inr))) =
      fun t ↦ WithLp.toLp 2 (u_star t) :=
    funext fun t ↦ congrArg (fun v ↦ WithLp.toLp 2 (-(B'ᵀ *ᵥ v))) (hfull.2.2.2.2.1 t)
  rw [heq_u, hcost] at hcost_le; exact hcost_le

/-- Concrete non-vacuity witness for Clohessy–Wiltshire energy-optimal TPBVP invertibility at
$\gamma = 1$, $m_s = 1$, and $t_f = 1$. -/
theorem witness_cw_tpbvp_invertible :
    Matrix.IsControllable (cwGenerator 1) (cwThrustInputMat 1) ∧
      IsUnit (NormedSpace.exp ((1 : ℝ) •
        energyOptimalHamMatrix (cwGenerator 1) (cwThrustInputMat 1))).toBlocks₁₂ :=
  ⟨isControllable_cwGenerator 1 one_ne_zero,
    isUnit_cwEnergyOptimal_block₁₂ 1 one_ne_zero zero_lt_one⟩

end Witnesses

end Dynamics
