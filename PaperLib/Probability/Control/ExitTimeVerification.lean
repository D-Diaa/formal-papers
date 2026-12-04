module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Controlled Elliptic Diffusions, Temporal-Difference Identities, and Exit-Time HJB Verification

Continuous-time discounted exit-time stochastic control on Euclidean domains
`D ⊆ EuclideanSpace ℝ (Fin d)`: controlled second-order discounted elliptic operators and
Hamiltonians, first exit times and expected discounted exit costs with exit transversality, the
curved directional second-derivative trace formula, dissipative `L²` uniqueness under strong
negative monotonicity, pathwise and expected stopped temporal-difference identities, the exit-time
Feynman–Kac representation, classical HJB verification with reverse-engineered shifted costs, and
the open-disk quadratic realization on `Metric.ball 0 2 ⊂ ℝ²`.

## Main declarations

* Controlled elliptic operators & Hamiltonians: `hessianMatrix`, `homEllipticOp`,
  `unDiscountedHamiltonian`, `ellipticHamiltonian`, `policyHomEllipticOp`, `policyEllipticOp`.
* Exit times, payoffs & transversality: `firstExitTime`, `exitInterval`,
  `expectedDiscountedExitCost`, `SatisfiesExitTransversality`,
  `satisfiesExitTransversality_of_abs_le`.
* Curved trace formula & dissipative `L²` uniqueness: `curvedEval`, `sum_deriv_deriv_curvedEval`,
  `IsStronglyNegMonotoneOn`, `isStronglyNegMonotoneOn_policyEllipticOp_of_dissipative`,
  `ae_eq_of_isStronglyNegMonotoneOn`.
* Stopped TD identities & Feynman–Kac: `stoppedTime`, `stoppedDiscountedValue`,
  `stoppedGeneratorDrift`, `stoppedDispersionIntegrand`, `HasStoppedItoDynkinExpansion`,
  `td_residual_eq_intervalIntegral_ellipticHamiltonian`, `expected_td_residual_eq`,
  `feynmanKac_exitTime`.
* Classical HJB verification, shifted cost & open-disk realization: `IsClassicalExitHJBSolution`,
  `IsAdmissibleExitDiffusion`, `eq_sInf_expectedDiscountedExitCost_of_isClassicalExitHJBSolution`,
  `shiftedExitCost`, `isClassicalExitHJBSolution_shiftedExitCost`,
  `openDiskValue_zero_eq_expectedDiscountedExitCost`.
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter InnerProductSpace MeasureTheory Topology
open scoped ENNReal Gradient Matrix RealInnerProductSpace

/-! ### Controlled discounted elliptic operators and Hamiltonians -/

section Hessian

variable {d d' : ℕ}

/-- Coordinate Hessian matrix `(∇² Q(x))ᵢⱼ = D²Q(x)(eᵢ, eⱼ)` of `Q : ℝᵈ → ℝ` at `x`. -/
def hessianMatrix (Q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ Q) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

@[simp, grind =] theorem hessianMatrix_apply (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : hessianMatrix Q x i j =
      fderiv ℝ (fderiv ℝ Q) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [hessianMatrix, Matrix.of_apply]

/-- Bridge between coordinate `hessianMatrix` entries and `TauCeti.hessianOperator`. -/
theorem hessianMatrix_eq_inner_hessianOperator (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : hessianMatrix Q x i j =
      ⟪TauCeti.hessianOperator Q x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
  rw [hessianMatrix_apply, TauCeti.inner_hessianOperator_left]

/-- Symmetry of `hessianMatrix Q x` at a `C²` point `x`. -/
theorem hessianMatrix_transpose {Q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hQ : ContDiffAt ℝ 2 Q x) : (hessianMatrix Q x)ᵀ = hessianMatrix Q x := by
  ext i j; rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply]
  exact (hQ.isSymmSndFDerivAt (by simp)).eq _ _

@[simp] theorem hessianMatrix_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  ext i j
  rw [hessianMatrix_apply, show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ 0 from
    funext fun _ ↦ fderiv_const_apply c, fderiv_const_apply]; simp

@[simp] theorem hessianMatrix_zero (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := hessianMatrix_const 0 x

@[simp] theorem hessianMatrix_neg (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hessianMatrix (-Q) x = -hessianMatrix Q x := by
  ext i j
  rw [hessianMatrix_apply, Matrix.neg_apply, hessianMatrix_apply,
    show fderiv ℝ (-Q) = -fderiv ℝ Q from funext fun _ ↦ fderiv_neg, fderiv_neg]; simp

@[simp] theorem hessianMatrix_smul (r : ℝ) (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hessianMatrix (r • Q) x = r • hessianMatrix Q x := by
  ext i j
  rw [hessianMatrix_apply, Matrix.smul_apply, hessianMatrix_apply,
    TauCeti.fderiv_fderiv_const_smul]; simp

/-- Additivity of `hessianMatrix` at points where both functions are `C²`. -/
theorem hessianMatrix_add {Q₁ Q₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : ContDiffAt ℝ 2 Q₁ x) (h₂ : ContDiffAt ℝ 2 Q₂ x) :
    hessianMatrix (Q₁ + Q₂) x = hessianMatrix Q₁ x + hessianMatrix Q₂ x := by
  ext i j
  have h2 : fderiv ℝ (fderiv ℝ (Q₁ + Q₂)) x =
      fderiv ℝ (fderiv ℝ Q₁) x + fderiv ℝ (fderiv ℝ Q₂) x := by
    ext v₁ v₂
    simpa [iteratedFDeriv_two_apply] using congrArg (· ![v₁, v₂]) (iteratedFDeriv_add_apply h₁ h₂)
  rw [hessianMatrix_apply, Matrix.add_apply, hessianMatrix_apply, hessianMatrix_apply, h2]; simp

/-- Subtractivity of `hessianMatrix` at points where both functions are `C²`. -/
theorem hessianMatrix_sub {Q₁ Q₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : ContDiffAt ℝ 2 Q₁ x) (h₂ : ContDiffAt ℝ 2 Q₂ x) :
    hessianMatrix (Q₁ - Q₂) x = hessianMatrix Q₁ x - hessianMatrix Q₂ x := by
  have hneg : ContDiffAt ℝ 2 (-Q₂) x := h₂.neg
  rw [sub_eq_add_neg, hessianMatrix_add h₁ hneg, hessianMatrix_neg, ← sub_eq_add_neg]

/-- Unconditional coordinate expansion of `tr((M Mᵀ) H)` using symmetry of `M Mᵀ`. -/
theorem trace_mul_transpose_mul_eq_sum (M : Matrix (Fin d) (Fin d') ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace ((M * Mᵀ) * H) = ∑ i, ∑ j, (M * Mᵀ) i j * H i j := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.transpose_apply, mul_comm]

end Hessian

section EllipticOperators

variable {d d' : ℕ} {A : Type*}
variable (b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
variable (Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ)

section HomOp
variable (γ : ℝ) (a : A)

/-- Homogeneous controlled discounted elliptic operator
`(ℒ₀ᵃ Q)(x) = ⟪b(x, a), ∇ Q(x)⟫_ℝ + (1 / 2) tr(Φ(x, a) Φ(x, a)ᵀ ∇² Q(x)) - γ Q(x)`. -/
def homEllipticOp (Q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪b x a, gradient Q x⟫_ℝ +
    (1 / 2 : ℝ) * Matrix.trace ((Φ x a * (Φ x a)ᵀ) * hessianMatrix Q x) - γ * Q x

theorem homEllipticOp_def (Q : EuclideanSpace ℝ (Fin d) → ℝ) : homEllipticOp b Φ γ a Q = fun x ↦
    ⟪b x a, gradient Q x⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace ((Φ x a * (Φ x a)ᵀ) * hessianMatrix Q x) - γ * Q x := by
  ext x; rw [homEllipticOp]

@[simp, grind =] theorem homEllipticOp_apply (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : homEllipticOp b Φ γ a Q x = ⟪b x a, gradient Q x⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace ((Φ x a * (Φ x a)ᵀ) * hessianMatrix Q x) - γ * Q x := by
  rw [homEllipticOp]

/-- Non-divergence coordinate-sum form of `homEllipticOp`, matching second-order non-divergence
operators with principal matrix `(1 / 2) (Φ Φᵀ)`, drift `b`, and potential `-γ`. -/
theorem homEllipticOp_eq_nonDivergence_sum (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : homEllipticOp b Φ γ a Q x =
      ∑ i, ∑ j, ((1 / 2 : ℝ) * (Φ x a * (Φ x a)ᵀ) i j) *
          fderiv ℝ (fderiv ℝ Q) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ Q x (b x a) + (-γ) * Q x := by
  rw [homEllipticOp_apply, inner_gradient_right, conj_trivial, trace_mul_transpose_mul_eq_sum,
    Finset.mul_sum]
  have hsum : ∑ i, (1 / 2 : ℝ) * ∑ j, (Φ x a * (Φ x a)ᵀ) i j * hessianMatrix Q x i j =
      ∑ i, ∑ j, ((1 / 2 : ℝ) * (Φ x a * (Φ x a)ᵀ) i j) *
        fderiv ℝ (fderiv ℝ Q) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hessianMatrix_apply, mul_assoc]
  rw [hsum]; ring

theorem homEllipticOp_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    homEllipticOp b Φ γ a (fun _ ↦ c) x = -γ * c := by
  rw [homEllipticOp_apply, gradient, show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 from
    fderiv_const_apply c, map_zero, hessianMatrix_const]; simp

theorem homEllipticOp_zero (x : EuclideanSpace ℝ (Fin d)) :
    homEllipticOp b Φ γ a 0 x = 0 := (homEllipticOp_const b Φ γ a 0 x).trans (mul_zero _)

theorem homEllipticOp_neg (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : homEllipticOp b Φ γ a (-Q) x = -homEllipticOp b Φ γ a Q x := by
  rw [homEllipticOp_apply, homEllipticOp_apply, TauCeti.gradient_neg, hessianMatrix_neg,
    inner_neg_right, Matrix.mul_neg, Matrix.trace_neg, Pi.neg_apply]; ring

theorem homEllipticOp_smul (r : ℝ) (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    homEllipticOp b Φ γ a (r • Q) x = r * homEllipticOp b Φ γ a Q x := by
  rw [homEllipticOp_apply, homEllipticOp_apply, TauCeti.gradient_const_smul, conj_trivial,
    hessianMatrix_smul, real_inner_smul_right, Matrix.mul_smul, Matrix.trace_smul,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Pointwise additivity of `homEllipticOp` at points where both functions are `C²`. -/
theorem homEllipticOp_add {Q₁ Q₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : ContDiffAt ℝ 2 Q₁ x) (h₂ : ContDiffAt ℝ 2 Q₂ x) :
    homEllipticOp b Φ γ a (Q₁ + Q₂) x =
      homEllipticOp b Φ γ a Q₁ x + homEllipticOp b Φ γ a Q₂ x := by
  rw [homEllipticOp_apply, homEllipticOp_apply, homEllipticOp_apply,
    TauCeti.gradient_add (h₁.differentiableAt two_ne_zero) (h₂.differentiableAt two_ne_zero),
    hessianMatrix_add h₁ h₂, inner_add_right, Matrix.mul_add, Matrix.trace_add, Pi.add_apply]; ring

/-- Pointwise subtractivity of `homEllipticOp` at points where both functions are `C²`. -/
theorem homEllipticOp_sub {Q₁ Q₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : ContDiffAt ℝ 2 Q₁ x) (h₂ : ContDiffAt ℝ 2 Q₂ x) :
    homEllipticOp b Φ γ a (Q₁ - Q₂) x =
      homEllipticOp b Φ γ a Q₁ x - homEllipticOp b Φ γ a Q₂ x := by
  have hneg : ContDiffAt ℝ 2 (-Q₂) x := h₂.neg
  rw [sub_eq_add_neg, homEllipticOp_add b Φ γ a h₁ hneg, homEllipticOp_neg, ← sub_eq_add_neg]

end HomOp

variable (f : EuclideanSpace ℝ (Fin d) → A → ℝ)

/-- Undiscounted Hamiltonian
`H₀(x, a, Q) = f(x, a) + ⟪b(x, a), ∇ Q(x)⟫_ℝ + (1 / 2) tr(Φ(x, a) Φ(x, a)ᵀ ∇² Q(x))`. -/
def unDiscountedHamiltonian (x : EuclideanSpace ℝ (Fin d)) (a : A)
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  f x a + ⟪b x a, gradient Q x⟫_ℝ +
    (1 / 2 : ℝ) * Matrix.trace ((Φ x a * (Φ x a)ᵀ) * hessianMatrix Q x)

theorem unDiscountedHamiltonian_def : unDiscountedHamiltonian b Φ f = fun x a Q ↦
    f x a + ⟪b x a, gradient Q x⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace ((Φ x a * (Φ x a)ᵀ) * hessianMatrix Q x) := by
  ext x a Q; rw [unDiscountedHamiltonian]

@[simp, grind =] theorem unDiscountedHamiltonian_apply (x : EuclideanSpace ℝ (Fin d)) (a : A)
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) : unDiscountedHamiltonian b Φ f x a Q = f x a +
      ⟪b x a, gradient Q x⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace ((Φ x a * (Φ x a)ᵀ) * hessianMatrix Q x) := by
  rw [unDiscountedHamiltonian]

/-- Discounted elliptic Hamiltonian `H(x, a, Q) = f(x, a) + (ℒ₀ᵃ Q)(x)`. -/
def ellipticHamiltonian (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := f x a + homEllipticOp b Φ γ a Q x

theorem ellipticHamiltonian_def (γ : ℝ) : ellipticHamiltonian b Φ f γ = fun x a Q ↦
    f x a + homEllipticOp b Φ γ a Q x := by ext x a Q; rw [ellipticHamiltonian]

@[simp, grind =] theorem ellipticHamiltonian_apply (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) :
    ellipticHamiltonian b Φ f γ x a Q = f x a + homEllipticOp b Φ γ a Q x := by
  rw [ellipticHamiltonian]

theorem ellipticHamiltonian_eq_unDiscounted_sub (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) :
    ellipticHamiltonian b Φ f γ x a Q = unDiscountedHamiltonian b Φ f x a Q - γ * Q x := by
  rw [ellipticHamiltonian_apply, homEllipticOp_apply, unDiscountedHamiltonian_apply]; ring

/-- Difference of Hamiltonians cancels the running cost `f` at `C²` points. -/
theorem ellipticHamiltonian_sub (γ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (a : A)
    {Q₁ Q₂ : EuclideanSpace ℝ (Fin d) → ℝ} (h₁ : ContDiffAt ℝ 2 Q₁ x) (h₂ : ContDiffAt ℝ 2 Q₂ x) :
    ellipticHamiltonian b Φ f γ x a Q₁ - ellipticHamiltonian b Φ f γ x a Q₂ =
      homEllipticOp b Φ γ a (Q₁ - Q₂) x := by
  rw [ellipticHamiltonian_apply, ellipticHamiltonian_apply, homEllipticOp_sub b Φ γ a h₁ h₂]; ring

section PolicyOp
variable (γ : ℝ) (u : EuclideanSpace ℝ (Fin d) → A)

/-- Policy-evaluated homogeneous discounted elliptic operator `(ℒ₀ᵘ Q)(x) = (ℒ₀^{u(x)} Q)(x)`. -/
def policyHomEllipticOp (Q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  homEllipticOp b Φ γ (u x) Q x

theorem policyHomEllipticOp_def (Q : EuclideanSpace ℝ (Fin d) → ℝ) :
    policyHomEllipticOp b Φ γ u Q = fun x ↦ homEllipticOp b Φ γ (u x) Q x := by
  ext x; rw [policyHomEllipticOp]

@[simp, grind =] theorem policyHomEllipticOp_apply (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    policyHomEllipticOp b Φ γ u Q x = homEllipticOp b Φ γ (u x) Q x := by rw [policyHomEllipticOp]

/-- Policy-evaluated elliptic operator `(ℒᵘ Q)(x) = H(x, u(x), Q)`. -/
def policyEllipticOp (Q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ellipticHamiltonian b Φ f γ x (u x) Q

theorem policyEllipticOp_def (Q : EuclideanSpace ℝ (Fin d) → ℝ) :
    policyEllipticOp b Φ f γ u Q = fun x ↦ ellipticHamiltonian b Φ f γ x (u x) Q := by
  ext x; rw [policyEllipticOp]

@[simp, grind =] theorem policyEllipticOp_apply (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    policyEllipticOp b Φ f γ u Q x = ellipticHamiltonian b Φ f γ x (u x) Q := by
  rw [policyEllipticOp]

theorem policyEllipticOp_eq_unDiscounted_sub (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    policyEllipticOp b Φ f γ u Q x = unDiscountedHamiltonian b Φ f x (u x) Q - γ * Q x := by
  rw [policyEllipticOp_apply, ellipticHamiltonian_eq_unDiscounted_sub]

/-- Difference of policy elliptic operators equals the homogeneous operator on the difference. -/
theorem policyEllipticOp_sub {Q₁ Q₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : ContDiffAt ℝ 2 Q₁ x) (h₂ : ContDiffAt ℝ 2 Q₂ x) :
    policyEllipticOp b Φ f γ u Q₁ x - policyEllipticOp b Φ f γ u Q₂ x =
      policyHomEllipticOp b Φ γ u (Q₁ - Q₂) x := by
  rw [policyEllipticOp_apply, policyEllipticOp_apply, policyHomEllipticOp_apply,
    ellipticHamiltonian_sub b Φ f γ (u x) h₁ h₂]

end PolicyOp

end EllipticOperators

/-! ### First exit time, expected discounted exit cost, and exit transversality -/

section ExitTimePayoff

variable {E A Ω : Type*}

/-- First exit time `τ_D(ω) = inf {t ≥ 0 | X_t(ω) ∉ D} ∈ [0, ∞]` of `X` from `D`. -/
def firstExitTime (D : Set E) (X : ℝ → Ω → E) (ω : Ω) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ X t ω ∉ D})

@[simp, grind =] theorem firstExitTime_apply (D : Set E) (X : ℝ → Ω → E) (ω : Ω) :
    firstExitTime D X ω = sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ X t ω ∉ D}) := by
  rw [firstExitTime]

theorem firstExitTime_le_of_notMem {D : Set E} {X : ℝ → Ω → E} {ω : Ω} {t : ℝ}
    (ht : 0 ≤ t) (hnot : X t ω ∉ D) : firstExitTime D X ω ≤ ENNReal.ofReal t :=
  sInf_le ⟨t, ⟨ht, hnot⟩, rfl⟩

theorem mem_of_lt_firstExitTime {D : Set E} {X : ℝ → Ω → E} {ω : Ω} {t : ℝ}
    (ht : 0 ≤ t) (hlt : ENNReal.ofReal t < firstExitTime D X ω) : X t ω ∈ D := by
  by_contra hnot; exact not_le_of_gt hlt (firstExitTime_le_of_notMem ht hnot)

/-- If a nonnegative trajectory remains in `D` exactly for `t < t₀`, its first exit time is `t₀`. -/
theorem firstExitTime_eq_of_iff {D : Set E} {X : ℝ → Ω → E} {ω : Ω} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hiff : ∀ t : ℝ, 0 ≤ t → (X t ω ∈ D ↔ t < t₀)) :
    firstExitTime D X ω = ENNReal.ofReal t₀ := by
  refine le_antisymm (firstExitTime_le_of_notMem ht₀ (by rw [hiff t₀ ht₀]; exact lt_irrefl t₀))
    (le_sInf fun _ ⟨t, ⟨ht, hnot⟩, h⟩ ↦ h ▸ ENNReal.ofReal_le_ofReal (by
      by_contra hlt; exact hnot ((hiff t ht).2 (not_le.1 hlt))))

/-- Active pre-exit interval `I_τ(ω) = {s ≥ 0 | s < τ(ω)}`. -/
def exitInterval (τ : Ω → ℝ≥0∞) (ω : Ω) : Set ℝ := {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < τ ω}

@[simp, grind =] theorem mem_exitInterval_iff (τ : Ω → ℝ≥0∞) (ω : Ω) (s : ℝ) :
    s ∈ exitInterval τ ω ↔ 0 ≤ s ∧ ENNReal.ofReal s < τ ω := by rw [exitInterval, Set.mem_ofPred_eq]

theorem exitInterval_eq_Ico {τ : Ω → ℝ≥0∞} {ω : Ω} (hfin : τ ω ≠ ⊤) :
    exitInterval τ ω = Set.Ico 0 (τ ω).toReal := by
  ext s; rw [mem_exitInterval_iff, Set.mem_Ico]
  exact ⟨fun ⟨hs, h⟩ ↦ ⟨hs, (ENNReal.ofReal_lt_iff_lt_toReal hs hfin).1 h⟩,
    fun ⟨hs, h⟩ ↦ ⟨hs, (ENNReal.ofReal_lt_iff_lt_toReal hs hfin).2 h⟩⟩

theorem exitInterval_eq_Ici {τ : Ω → ℝ≥0∞} {ω : Ω} (htop : τ ω = ⊤) :
    exitInterval τ ω = Set.Ici 0 := by
  ext s; rw [mem_exitInterval_iff, Set.mem_Ici, htop]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ENNReal.ofReal_lt_top⟩⟩

theorem measurableSet_exitInterval (τ : Ω → ℝ≥0∞) (ω : Ω) : MeasurableSet (exitInterval τ ω) := by
  by_cases hfin : τ ω = ⊤
  · rw [exitInterval_eq_Ici hfin]; exact measurableSet_Ici
  · rw [exitInterval_eq_Ico hfin]; exact measurableSet_Ico

/-- Expected discounted exit cost `J_P(X, α, τ)` combining running cost on `exitInterval τ ω`
and terminal exit cost `g(X_τ)` on `{τ < ∞}`. -/
def expectedDiscountedExitCost [MeasurableSpace Ω] (P : Measure Ω) (f : E → A → ℝ) (g : E → ℝ)
    (γ : ℝ) (X : ℝ → Ω → E) (α : ℝ → Ω → A) (τ : Ω → ℝ≥0∞) : ℝ :=
  ∫ ω, ((∫ s in exitInterval τ ω, Real.exp (-γ * s) * f (X s ω) (α s ω)) +
    if τ ω ≠ ⊤ then Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) ∂P

theorem expectedDiscountedExitCost_def [MeasurableSpace Ω] (P : Measure Ω) (f : E → A → ℝ)
    (g : E → ℝ) (γ : ℝ) (X : ℝ → Ω → E) (α : ℝ → Ω → A) (τ : Ω → ℝ≥0∞) :
    expectedDiscountedExitCost P f g γ X α τ =
      ∫ ω, ((∫ s in exitInterval τ ω, Real.exp (-γ * s) * f (X s ω) (α s ω)) +
        if τ ω ≠ ⊤ then Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) ∂P := by
  rw [expectedDiscountedExitCost]

/-- Exit transversality: expected discounted value on `{max T 0 < τ}` vanishes as `T → ∞`. -/
def SatisfiesExitTransversality [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ) (Q : E → ℝ)
    (X : ℝ → Ω → E) (τ : Ω → ℝ≥0∞) : Prop :=
  Tendsto (fun T : ℝ ↦
      ∫ ω, (if ENNReal.ofReal (max T 0) < τ ω then Real.exp (-γ * T) * Q (X T ω) else 0) ∂P)
    atTop (𝓝 0)

@[simp, grind =] theorem satisfiesExitTransversality_iff [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} {Q : E → ℝ} {X : ℝ → Ω → E} {τ : Ω → ℝ≥0∞} :
    SatisfiesExitTransversality P γ Q X τ ↔ Tendsto (fun T : ℝ ↦
        ∫ ω, (if ENNReal.ofReal (max T 0) < τ ω then Real.exp (-γ * T) * Q (X T ω) else 0) ∂P)
      atTop (𝓝 0) := by rw [SatisfiesExitTransversality]

/-- Sufficient condition for exit transversality: `γ > 0`, finite `P`, and `|Q| ≤ M` on a set `S`
(e.g. `closure D`) containing `X_T` almost surely on `{max T 0 < τ}`. -/
theorem satisfiesExitTransversality_of_abs_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {γ M : ℝ} {S : Set E} {Q : E → ℝ} {X : ℝ → Ω → E} {τ : Ω → ℝ≥0∞}
    (hγ : 0 < γ) (hM : 0 ≤ M) (hbdd : ∀ x ∈ S, |Q x| ≤ M)
    (hmem : ∀ T : ℝ, 0 ≤ T → ∀ᵐ ω ∂P, ENNReal.ofReal (max T 0) < τ ω → X T ω ∈ S) :
    SatisfiesExitTransversality P γ Q X τ := by
  rw [satisfiesExitTransversality_iff]
  have hlim : Tendsto (fun T : ℝ ↦ M * Real.exp (-γ * T) * P.real Set.univ) atTop (𝓝 0) := by
    have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-γ * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hγ) tendsto_id)
    simpa using (hexp.const_mul M).mul_const (P.real Set.univ)
  refine squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ ?_) hlim
  set F : Ω → ℝ := fun ω ↦
    if ENNReal.ofReal (max T 0) < τ ω then Real.exp (-γ * T) * Q (X T ω) else 0
  by_cases hInt : Integrable F P
  · calc ‖∫ ω, F ω ∂P‖ ≤ ∫ ω, ‖F ω‖ ∂P := norm_integral_le_integral_norm F
      _ ≤ ∫ _ω, M * Real.exp (-γ * T) ∂P :=
        integral_mono_ae hInt.norm (integrable_const _) (hmem T hT |>.mono fun ω hω ↦ by
          dsimp only [F]; split_ifs with hlt
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hbdd _ (hω hlt)) (Real.exp_nonneg _)
          · rw [norm_zero]; exact mul_nonneg hM (Real.exp_nonneg _))
      _ = M * Real.exp (-γ * T) * P.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  · rw [integral_undef hInt, norm_zero]; positivity

/-- Positive witness for `SatisfiesExitTransversality` on the nontrivial carrier `Bool`. -/
theorem exists_nontrivial_satisfiesExitTransversality :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (γ : ℝ)
      (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (X : ℝ → Bool → EuclideanSpace ℝ (Fin 2))
      (τ : Bool → ℝ≥0∞), SatisfiesExitTransversality P γ Q X τ :=
  ⟨Measure.dirac true, inferInstance, 1, fun _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ ⊤,
    satisfiesExitTransversality_of_abs_le (S := Set.univ) (M := 1) zero_lt_one zero_le_one
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ Eventually.of_forall fun _ _ ↦ trivial)⟩

/-- Negative witness for `SatisfiesExitTransversality` when `γ = 0`, `Q ≡ 1`, `τ ≡ ⊤`. -/
theorem exists_not_satisfiesExitTransversality :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (γ : ℝ)
      (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (X : ℝ → Bool → EuclideanSpace ℝ (Fin 2))
      (τ : Bool → ℝ≥0∞), ¬ SatisfiesExitTransversality P γ Q X τ := by
  refine ⟨Measure.dirac true, inferInstance, 0, fun _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ ⊤, fun h ↦ ?_⟩
  rw [satisfiesExitTransversality_iff, show (fun T : ℝ ↦
      ∫ ω, (if ENNReal.ofReal (max T 0) < (⊤ : ℝ≥0∞) then Real.exp (-0 * T) * (1 : ℝ) else 0)
        ∂Measure.dirac true) = fun _ ↦ 1 by ext T; simp [ENNReal.ofReal_lt_top]] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end ExitTimePayoff

/-! ### Curved directional second-derivative formula and strong negative monotonicity -/

section TraceFormulaAndMonotonicity

variable {d d' : ℕ} {A E : Type*}

/-- Curved probe `ψ_j(h) = Q(x + (h² / (2 d')) v + (h / √2) M_{·, j})` along drift `v` and the
`j`-th column of `M`. -/
def curvedEval (Q : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d))
    (M : Matrix (Fin d) (Fin d') ℝ) (j : Fin d') (h : ℝ) : ℝ :=
  Q (x + (h ^ 2 / (2 * (d' : ℝ))) • v + (h / Real.sqrt 2) • WithLp.toLp 2 (fun i ↦ M i j))

@[simp, grind =] theorem curvedEval_apply (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d') ℝ) (j : Fin d') (h : ℝ) :
    curvedEval Q x v M j h = Q (x + (h ^ 2 / (2 * (d' : ℝ))) • v +
      (h / Real.sqrt 2) • WithLp.toLp 2 (fun i ↦ M i j)) := by rw [curvedEval]

private lemma contDiff_curvedPath (x v w : EuclideanSpace ℝ (Fin d)) (c₁ c₂ : ℝ) :
    ContDiff ℝ 2 (fun h : ℝ ↦ x + (h ^ 2 * c₁) • v + (h * c₂) • w) :=
  (contDiff_const.add (((contDiff_id.pow 2).mul contDiff_const).smul contDiff_const)).add
    ((contDiff_id.mul contDiff_const).smul contDiff_const)

private lemma hasDerivAt_curvedPath (x v w : EuclideanSpace ℝ (Fin d)) (c₁ c₂ h : ℝ) :
    HasDerivAt (fun t : ℝ ↦ x + (t ^ 2 * c₁) • v + (t * c₂) • w)
      ((2 * h * c₁) • v + c₂ • w) h := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c₁) (2 * h * c₁) h := by
    simpa [mul_assoc] using (hasDerivAt_pow 2 h).mul_const c₁
  have h2 : HasDerivAt (fun t : ℝ ↦ t * c₂) c₂ h := by simpa using (hasDerivAt_id h).mul_const c₂
  exact (by simpa using (h1.smul_const v).const_add x : HasDerivAt _ _ h).fun_add (h2.smul_const w)

/-- At a `C²` point `x`, the first derivative of `curvedEval Q x v M j` is differentiable at `0`. -/
theorem differentiableAt_deriv_curvedEval {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hQ : ContDiffAt ℝ 2 Q x)
    (v : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d') ℝ) (j : Fin d') :
    DifferentiableAt ℝ (deriv (curvedEval Q x v M j)) 0 := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ M i j)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun h ↦ x + (h ^ 2 * (1 / (2 * (d' : ℝ)))) • v + (h * (1 / Real.sqrt 2)) • w
  have hEq : curvedEval Q x v M j = Q ∘ γ := by ext h; simp [curvedEval_apply, γ, w, div_eq_mul_inv]
  have hγ0 : γ 0 = x := by simp [γ]
  rw [hEq]
  exact (((hγ0.symm ▸ hQ : ContDiffAt ℝ 2 Q (γ 0)).comp 0
    (contDiff_curvedPath x v w _ _).contDiffAt).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero

/-- Exact second derivative of a single curved probe `curvedEval Q x v M j` at `0`. -/
theorem deriv_deriv_curvedEval (hd' : 0 < d') {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hQ : ContDiffAt ℝ 2 Q x)
    (v : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d') ℝ) (j : Fin d') :
    deriv (deriv (curvedEval Q x v M j)) 0 =
      (1 / (d' : ℝ)) * ⟪v, gradient Q x⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k, ∑ l, M k j * M l j * hessianMatrix Q x k l := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ M i j)
  let c₁ : ℝ := 1 / (2 * (d' : ℝ)); let c₂ : ℝ := 1 / Real.sqrt 2
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun h ↦ x + (h ^ 2 * c₁) • v + (h * c₂) • w
  have hEq : curvedEval Q x v M j = Q ∘ γ := by
    ext h; simp [curvedEval_apply, γ, w, c₁, c₂, div_eq_mul_inv]
  have hγ0 : γ 0 = x := by simp [γ]
  have hderiv_γ : deriv γ = fun h ↦ (2 * h * c₁) • v + c₂ • w :=
    funext fun h ↦ (hasDerivAt_curvedPath x v w c₁ c₂ h).deriv
  have hderiv2_γ0 : iteratedDeriv 2 γ 0 = (2 * c₁) • v := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_γ]
    have hsc : HasDerivAt (fun h : ℝ ↦ 2 * h * c₁) (2 * c₁) 0 := by
      simpa [mul_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c₁
    exact ((hsc.smul_const v).add_const (c₂ • w)).deriv
  rw [show deriv (deriv (curvedEval Q x v M j)) 0 = iteratedDeriv 2 (Q ∘ γ) 0 by
    rw [hEq, iteratedDeriv_succ, iteratedDeriv_one],
    TauCeti.iteratedDeriv_two_comp (γ := γ) (hγ0.symm ▸ hQ)
      (contDiff_curvedPath x v w c₁ c₂).contDiffAt, hγ0,
    show deriv γ 0 = c₂ • w by rw [hderiv_γ]; simp, hderiv2_γ0]
  have h1 : fderiv ℝ Q x ((2 * c₁) • v) = (1 / (d' : ℝ)) * ⟪v, gradient Q x⟫_ℝ := by
    have hd'_ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd'.ne'
    rw [map_smul, smul_eq_mul, inner_gradient_right, conj_trivial]; dsimp only [c₁]; field_simp
  have h2 : fderiv ℝ (fderiv ℝ Q) x (c₂ • w) (c₂ • w) =
      (1 / 2 : ℝ) * ∑ k, ∑ l, M k j * M l j * hessianMatrix Q x k l := by
    have hc2 : c₂ * c₂ = 1 / 2 := by
      dsimp only [c₂]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc2]
    congr 1
    conv_lhs => rw [show w = ∑ k : Fin d, M k j • EuclideanSpace.single k (1 : ℝ) by
      ext k; simp [w, Pi.single_apply]]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [hessianMatrix_apply, (hQ.isSymmSndFDerivAt (by simp)).eq]; ring
  rw [h1, h2, add_comm]

/-- Curved directional second-derivative trace formula: summing `ψ_j''(0)` over `j : Fin d'`
recovers `⟪v, ∇ Q(x)⟫_ℝ + (1 / 2) tr(M Mᵀ ∇² Q(x))`. -/
theorem sum_deriv_deriv_curvedEval (hd' : 0 < d') {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hQ : ContDiffAt ℝ 2 Q x)
    (v : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d') ℝ) :
    ∑ j : Fin d', deriv (deriv (curvedEval Q x v M j)) 0 =
      ⟪v, gradient Q x⟫_ℝ + (1 / 2 : ℝ) * Matrix.trace ((M * Mᵀ) * hessianMatrix Q x) := by
  have hd'_ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd'.ne'
  simp_rw [deriv_deriv_curvedEval hd' hQ v M]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_one_div_cancel hd'_ne, one_mul, ← Finset.mul_sum,
    trace_mul_transpose_mul_eq_sum]
  congr 2; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_comm.trans <| Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [← Finset.sum_mul, Matrix.mul_apply]; simp [Matrix.transpose_apply]

/-- Curved directional second-derivative representation of `ellipticHamiltonian`. -/
theorem ellipticHamiltonian_eq_sum_deriv_deriv_curvedEval (hd' : 0 < d')
    (b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ)
    (f : EuclideanSpace ℝ (Fin d) → A → ℝ) (γ : ℝ) {x : EuclideanSpace ℝ (Fin d)} (a : A)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : ContDiffAt ℝ 2 Q x) :
    ellipticHamiltonian b Φ f γ x a Q =
      f x a - γ * Q x + ∑ j : Fin d', deriv (deriv (curvedEval Q x (b x a) (Φ x a) j)) 0 := by
  rw [sum_deriv_deriv_curvedEval hd' hQ (b x a) (Φ x a), ellipticHamiltonian_apply,
    homEllipticOp_apply]; ring

/-- Curved directional second-derivative representation of `policyEllipticOp`. -/
theorem policyEllipticOp_eq_sum_deriv_deriv_curvedEval (hd' : 0 < d')
    (b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ)
    (f : EuclideanSpace ℝ (Fin d) → A → ℝ) (γ : ℝ) (u : EuclideanSpace ℝ (Fin d) → A)
    {x : EuclideanSpace ℝ (Fin d)} {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : ContDiffAt ℝ 2 Q x) :
    policyEllipticOp b Φ f γ u Q x = f x (u x) - γ * Q x +
      ∑ j : Fin d', deriv (deriv (curvedEval Q x (b x (u x)) (Φ x (u x)) j)) 0 := by
  rw [policyEllipticOp_apply, ellipticHamiltonian_eq_sum_deriv_deriv_curvedEval hd' b Φ f γ _ hQ]

/-- Strong negative monotonicity of an operator `L` with modulus `k` on `(D, μ, F)`. -/
def IsStronglyNegMonotoneOn [MeasurableSpace E] (μ : Measure E) (D : Set E)
    (F : Set (E → ℝ)) (k : ℝ) (L : (E → ℝ) → E → ℝ) : Prop :=
  ∀ Q₁ ∈ F, ∀ Q₂ ∈ F,
    ∫ x in D, (Q₁ x - Q₂ x) * (L Q₁ x - L Q₂ x) ∂μ ≤ -k * ∫ x in D, (Q₁ x - Q₂ x) ^ 2 ∂μ

@[simp, grind =] theorem isStronglyNegMonotoneOn_iff [MeasurableSpace E] {μ : Measure E} {D : Set E}
    {F : Set (E → ℝ)} {k : ℝ} {L : (E → ℝ) → E → ℝ} :
    IsStronglyNegMonotoneOn μ D F k L ↔ ∀ Q₁ ∈ F, ∀ Q₂ ∈ F,
      ∫ x in D, (Q₁ x - Q₂ x) * (L Q₁ x - L Q₂ x) ∂μ ≤ -k * ∫ x in D, (Q₁ x - Q₂ x) ^ 2 ∂μ := by
  rw [IsStronglyNegMonotoneOn]

/-- Dissipative discount shift: if `policyHomEllipticOp b Φ 0 u` is `c`-strongly negatively
monotone on `(D, μ, F)` over `C²` functions on measurable `D`, then `policyEllipticOp b Φ f γ u`
is `(c + γ)`-strongly negatively monotone on `(D, μ, F)` regardless of `f`. -/
theorem isStronglyNegMonotoneOn_policyEllipticOp_of_dissipative
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {D : Set (EuclideanSpace ℝ (Fin d))}
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {c γ : ℝ}
    (b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ)
    (f : EuclideanSpace ℝ (Fin d) → A → ℝ) (u : EuclideanSpace ℝ (Fin d) → A)
    (hD : MeasurableSet D) (hC2 : ∀ Q ∈ F, ∀ x ∈ D, ContDiffAt ℝ 2 Q x)
    (hdiss : IsStronglyNegMonotoneOn μ D F c (policyHomEllipticOp b Φ 0 u))
    (hIntL : ∀ Q₁ ∈ F, ∀ Q₂ ∈ F, IntegrableOn (fun x ↦ (Q₁ x - Q₂ x) *
      (policyHomEllipticOp b Φ 0 u Q₁ x - policyHomEllipticOp b Φ 0 u Q₂ x)) D μ)
    (hIntSq : ∀ Q₁ ∈ F, ∀ Q₂ ∈ F, IntegrableOn (fun x ↦ (Q₁ x - Q₂ x) ^ 2) D μ) :
    IsStronglyNegMonotoneOn μ D F (c + γ) (policyEllipticOp b Φ f γ u) := by
  rw [isStronglyNegMonotoneOn_iff]; intro Q₁ h₁ Q₂ h₂
  have hsplit : ∀ x ∈ D,
      (Q₁ x - Q₂ x) * (policyEllipticOp b Φ f γ u Q₁ x - policyEllipticOp b Φ f γ u Q₂ x) =
        (Q₁ x - Q₂ x) * (policyHomEllipticOp b Φ 0 u Q₁ x - policyHomEllipticOp b Φ 0 u Q₂ x) -
          γ * (Q₁ x - Q₂ x) ^ 2 := fun x hx ↦ by
    have h1x := hC2 Q₁ h₁ x hx; have h2x := hC2 Q₂ h₂ x hx
    rw [policyEllipticOp_sub b Φ f γ u h1x h2x, policyHomEllipticOp_apply, homEllipticOp_apply,
      policyHomEllipticOp_apply, policyHomEllipticOp_apply,
      ← homEllipticOp_sub b Φ 0 (u x) h1x h2x, homEllipticOp_apply]
    simp only [Pi.sub_apply, zero_mul, sub_zero]; ring
  rw [setIntegral_congr_fun hD hsplit,
    integral_sub (hIntL Q₁ h₁ Q₂ h₂) ((hIntSq Q₁ h₁ Q₂ h₂).const_mul γ), integral_const_mul]
  linarith [hdiss Q₁ h₁ Q₂ h₂]

/-- `L²(μ|_D)` almost-everywhere uniqueness for strongly negatively monotone operators (`k > 0`). -/
theorem ae_eq_of_isStronglyNegMonotoneOn [MeasurableSpace E] {μ : Measure E} {D : Set E}
    {F : Set (E → ℝ)} {k : ℝ} {L : (E → ℝ) → E → ℝ}
    (hmono : IsStronglyNegMonotoneOn μ D F k L) (hk : 0 < k)
    {Q₁ Q₂ : E → ℝ} (h₁ : Q₁ ∈ F) (h₂ : Q₂ ∈ F)
    (hIntSq : IntegrableOn (fun x ↦ (Q₁ x - Q₂ x) ^ 2) D μ)
    (heq : L Q₁ =ᵐ[μ.restrict D] L Q₂) : Q₁ =ᵐ[μ.restrict D] Q₂ := by
  have hzero_lhs : ∫ x in D, (Q₁ x - Q₂ x) * (L Q₁ x - L Q₂ x) ∂μ = 0 := by
    rw [integral_congr_ae (heq.mono fun x hx ↦ show _ = (0 : ℝ) by simp [hx]), integral_zero]
  have hle : 0 ≤ -k * ∫ x in D, (Q₁ x - Q₂ x) ^ 2 ∂μ := by simpa [hzero_lhs] using hmono Q₁ h₁ Q₂ h₂
  have hnonneg : 0 ≤ ∫ x in D, (Q₁ x - Q₂ x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hIntSq).1
    (by nlinarith)).mono fun _ hx ↦ sub_eq_zero.1 (sq_eq_zero_iff.1 hx)

/-- Positive witness for `IsStronglyNegMonotoneOn` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_isStronglyNegMonotoneOn :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (D : Set (EuclideanSpace ℝ (Fin 2)))
      (F : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) (k : ℝ)
      (L : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < k ∧ IsStronglyNegMonotoneOn μ D F k L :=
  ⟨Measure.dirac 0, Set.univ, Set.univ, 1, fun Q x ↦ -Q x, zero_lt_one, fun Q₁ _ Q₂ _ ↦ by
    simp only [Measure.restrict_univ, integral_dirac, neg_one_mul]
    linarith [sq_nonneg (Q₁ 0 - Q₂ 0)]⟩

/-- Negative witness for `IsStronglyNegMonotoneOn` when `L = id` and `k = 1`. -/
theorem exists_not_isStronglyNegMonotoneOn :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (D : Set (EuclideanSpace ℝ (Fin 2)))
      (F : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) (k : ℝ)
      (L : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < k ∧ ¬ IsStronglyNegMonotoneOn μ D F k L :=
  ⟨Measure.dirac 0, Set.univ, Set.univ, 1, fun Q ↦ Q, zero_lt_one, fun h ↦ by
    have h1 := h (fun _ ↦ 1) trivial (fun _ ↦ 0) trivial
    simp only [Measure.restrict_univ, integral_dirac, sub_zero, mul_one, one_pow] at h1
    norm_num at h1⟩

end TraceFormulaAndMonotonicity

/-! ### Stopped temporal-difference identities and exit-time Feynman–Kac formula -/

section StoppedProcesses

variable {d d' : ℕ} {A E Ω : Type*}

/-- Stopped time `max t 0 ∧ τ(ω) ∈ [0, ∞)` computed in `ℝ≥0∞` before `toReal` so that
`τ(ω) = ⊤` yields `max t 0` rather than `0`. -/
def stoppedTime (τ : Ω → ℝ≥0∞) (t : ℝ) (ω : Ω) : ℝ := (min (ENNReal.ofReal t) (τ ω)).toReal

@[simp, grind =] theorem stoppedTime_apply (τ : Ω → ℝ≥0∞) (t : ℝ) (ω : Ω) :
    stoppedTime τ t ω = (min (ENNReal.ofReal t) (τ ω)).toReal := by rw [stoppedTime]

theorem stoppedTime_zero (τ : Ω → ℝ≥0∞) (ω : Ω) : stoppedTime τ 0 ω = 0 := by
  simp [stoppedTime_apply]

theorem stoppedTime_nonneg (τ : Ω → ℝ≥0∞) (t : ℝ) (ω : Ω) : 0 ≤ stoppedTime τ t ω :=
  ENNReal.toReal_nonneg

theorem stoppedTime_le_of_nonneg {τ : Ω → ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    stoppedTime τ t ω ≤ t :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq (ENNReal.toReal_ofReal ht)

theorem stoppedTime_mono {τ : Ω → ℝ≥0∞} {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (ω : Ω) :
    stoppedTime τ t₁ ω ≤ stoppedTime τ t₂ ω :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
    (min_le_min_right (τ ω) (ENNReal.ofReal_le_ofReal h))

theorem stoppedTime_eq_of_le {τ : Ω → ℝ≥0∞} {t : ℝ} {ω : Ω} (h : τ ω ≤ ENNReal.ofReal t) :
    stoppedTime τ t ω = (τ ω).toReal := by rw [stoppedTime_apply, min_eq_right h]

theorem stoppedTime_eq_of_lt {τ : Ω → ℝ≥0∞} {t : ℝ} {ω : Ω}
    (ht : 0 ≤ t) (h : ENNReal.ofReal t < τ ω) : stoppedTime τ t ω = t := by
  rw [stoppedTime_apply, min_eq_left h.le, ENNReal.toReal_ofReal ht]

theorem lt_stoppedTime_iff {τ : Ω → ℝ≥0∞} {t s : ℝ} {ω : Ω} (hs : 0 ≤ s) :
    s < stoppedTime τ t ω ↔ s < t ∧ ENNReal.ofReal s < τ ω := by
  have hne : min (ENNReal.ofReal t) (τ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  rw [stoppedTime_apply, ← ENNReal.ofReal_lt_iff_lt_toReal hs hne, lt_min_iff,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs]

/-- Stopped discounted value process `Z_t(ω) = e^{-γ (t⁺ ∧ τ(ω))} Q(X_{t⁺ ∧ τ(ω)}(ω))`. -/
def stoppedDiscountedValue (γ : ℝ) (Q : E → ℝ) (X : ℝ → Ω → E) (τ : Ω → ℝ≥0∞)
    (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-γ * stoppedTime τ t ω) * Q (X (stoppedTime τ t ω) ω)

@[simp, grind =] theorem stoppedDiscountedValue_apply (γ : ℝ) (Q : E → ℝ) (X : ℝ → Ω → E)
    (τ : Ω → ℝ≥0∞) (t : ℝ) (ω : Ω) : stoppedDiscountedValue γ Q X τ t ω =
      Real.exp (-γ * stoppedTime τ t ω) * Q (X (stoppedTime τ t ω) ω) := by
  rw [stoppedDiscountedValue]

theorem stoppedDiscountedValue_zero (γ : ℝ) (Q : E → ℝ) (X : ℝ → Ω → E) (τ : Ω → ℝ≥0∞)
    (ω : Ω) : stoppedDiscountedValue γ Q X τ 0 ω = Q (X 0 ω) := by
  simp [stoppedDiscountedValue_apply]

/-- Splitting `Z_T` into the exited event `{τ ≤ T}` and the surviving event `{T < τ}`. -/
theorem stoppedDiscountedValue_eq_ite_add_ite (γ : ℝ) (Q : E → ℝ) (X : ℝ → Ω → E) (τ : Ω → ℝ≥0∞)
    {T : ℝ} (hT : 0 ≤ T) (ω : Ω) : stoppedDiscountedValue γ Q X τ T ω =
      (if τ ω ≤ ENNReal.ofReal T then
          Real.exp (-γ * (τ ω).toReal) * Q (X (τ ω).toReal ω) else 0) +
        (if ENNReal.ofReal (max T 0) < τ ω then Real.exp (-γ * T) * Q (X T ω) else 0) := by
  rw [max_eq_left hT, stoppedDiscountedValue_apply]; by_cases hle : τ ω ≤ ENNReal.ofReal T
  · rw [stoppedTime_eq_of_le hle]; simp [hle, not_lt.2 hle]
  · rw [stoppedTime_eq_of_lt hT (not_le.1 hle)]; simp [hle, not_le.1 hle]

variable (b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
variable (Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ)
variable (γ : ℝ) (Q : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
variable (α : ℝ → Ω → A) (τ : Ω → ℝ≥0∞)

/-- Stopped generator drift integrand `μ_s(ω) = 1_{s⁺ < τ(ω)} e^{-γ s} (ℒ₀^{α_s} Q)(X_s)`. -/
def stoppedGeneratorDrift (s : ℝ) (ω : Ω) : ℝ :=
  if ENNReal.ofReal (max s 0) < τ ω then
    Real.exp (-γ * s) * homEllipticOp b Φ γ (α s ω) Q (X s ω)
  else 0

@[simp, grind =] theorem stoppedGeneratorDrift_apply (s : ℝ) (ω : Ω) :
    stoppedGeneratorDrift b Φ γ Q X α τ s ω = if ENNReal.ofReal (max s 0) < τ ω then
      Real.exp (-γ * s) * homEllipticOp b Φ γ (α s ω) Q (X s ω) else 0 := by
  rw [stoppedGeneratorDrift]

/-- Stopped dispersion integrand
`ν_s(ω)_k = 1_{s⁺ < τ(ω)} e^{-γ s} ∑ᵢ ∂ᵢ Q(X_s(ω)) Φ_{ik}(X_s(ω), α_s(ω))`. -/
def stoppedDispersionIntegrand (s : ℝ) (ω : Ω) : Fin d' → ℝ := fun k ↦
  if ENNReal.ofReal (max s 0) < τ ω then
    Real.exp (-γ * s) * ∑ i : Fin d, gradient Q (X s ω) i * Φ (X s ω) (α s ω) i k
  else 0

@[simp, grind =] theorem stoppedDispersionIntegrand_apply (s : ℝ) (ω : Ω) (k : Fin d') :
    stoppedDispersionIntegrand Φ γ Q X α τ s ω k = if ENNReal.ofReal (max s 0) < τ ω then
      Real.exp (-γ * s) * ∑ i : Fin d, gradient Q (X s ω) i * Φ (X s ω) (α s ω) i k else 0 := by
  rw [stoppedDispersionIntegrand]

/-- Stopped Itô–Dynkin expansion `Z_t = Z_0 + ∫₀ᵗ μ_s ds + I(ν)_t` on `[0, T₀]`. -/
def HasStoppedItoDynkinExpansion (I : (ℝ → Ω → Fin d' → ℝ) → ℝ → Ω → ℝ) (T₀ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T₀, ∀ ω : Ω, stoppedDiscountedValue γ Q X τ t ω =
    stoppedDiscountedValue γ Q X τ 0 ω +
      (∫ s in (0 : ℝ)..t, stoppedGeneratorDrift b Φ γ Q X α τ s ω) +
      I (stoppedDispersionIntegrand Φ γ Q X α τ) t ω

@[simp, grind =] theorem hasStoppedItoDynkinExpansion_iff
    {I : (ℝ → Ω → Fin d' → ℝ) → ℝ → Ω → ℝ} {T₀ : ℝ} :
    HasStoppedItoDynkinExpansion b Φ γ Q X α τ I T₀ ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T₀, ∀ ω : Ω, stoppedDiscountedValue γ Q X τ t ω =
        stoppedDiscountedValue γ Q X τ 0 ω +
          (∫ s in (0 : ℝ)..t, stoppedGeneratorDrift b Φ γ Q X α τ s ω) +
          I (stoppedDispersionIntegrand Φ γ Q X α τ) t ω := by rw [HasStoppedItoDynkinExpansion]

private lemma ae_ne_real (c : ℝ) : ∀ᵐ s : ℝ ∂volume, s ≠ c := by
  rw [ae_iff]; simp [measure_singleton]

private lemma ae_mem_exitInterval_of_Ioc {τ : Ω → ℝ≥0∞} {T : ℝ} {ω : Ω} :
    ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioc 0 (stoppedTime τ T ω)), s ∈ exitInterval τ ω := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (ae_ne_real (stoppedTime τ T ω))] with s hs hneq
  exact ⟨hs.1.le, ((lt_stoppedTime_iff hs.1.le).1 (lt_of_le_of_ne hs.2 hneq)).2⟩

end StoppedProcesses

section TemporalDifferenceAndFeynmanKac

variable {d d' : ℕ} {A Ω : Type*}
variable {b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
variable {Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ}
variable {f : EuclideanSpace ℝ (Fin d) → A → ℝ} {γ : ℝ}
variable {Q : EuclideanSpace ℝ (Fin d) → ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {α : ℝ → Ω → A} {τ : Ω → ℝ≥0∞} {I : (ℝ → Ω → Fin d' → ℝ) → ℝ → Ω → ℝ} {T₀ : ℝ}

private lemma mem_Ioc_stoppedTime_iff {t s : ℝ} {ω : Ω} (ht : 0 ≤ t)
    (hs : s ≠ stoppedTime τ t ω) :
    s ∈ Set.Ioc 0 (stoppedTime τ t ω) ↔ s ∈ Set.Ioc 0 t ∧ ENNReal.ofReal s < τ ω := by
  refine ⟨fun h ↦ ⟨⟨h.1, h.2.trans (stoppedTime_le_of_nonneg ht ω)⟩,
    ((lt_stoppedTime_iff h.1.le).1 (lt_of_le_of_ne h.2 hs)).2⟩, fun ⟨⟨hs0, hst⟩, hτ⟩ ↦ ⟨hs0, ?_⟩⟩
  by_cases hlt : s < t
  · exact ((lt_stoppedTime_iff hs0.le).2 ⟨hlt, hτ⟩).le
  · have heq : s = t := le_antisymm hst (not_lt.1 hlt)
    rw [heq] at hτ ⊢; rw [stoppedTime_eq_of_lt ht hτ]

private lemma indicator_stoppedGeneratorDrift_ae_eq {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    (Set.Ioc 0 t).indicator (fun s ↦ stoppedGeneratorDrift b Φ γ Q X α τ s ω) =ᵐ[volume]
      (Set.Ioc 0 (stoppedTime τ t ω)).indicator
        (fun s ↦ Real.exp (-γ * s) * homEllipticOp b Φ γ (α s ω) Q (X s ω)) := by
  filter_upwards [ae_ne_real (stoppedTime τ t ω)] with s hs
  by_cases h : s ∈ Set.Ioc 0 (stoppedTime τ t ω)
  · have ⟨h1, hτ⟩ := (mem_Ioc_stoppedTime_iff ht hs).1 h
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h, stoppedGeneratorDrift_apply,
      max_eq_left h1.1.le]; simp only [hτ, ↓reduceIte]
  · rw [Set.indicator_of_notMem h]
    by_cases h1 : s ∈ Set.Ioc 0 t
    · have hnot : ¬ ENNReal.ofReal s < τ ω := fun hτ ↦
        h ((mem_Ioc_stoppedTime_iff ht hs).2 ⟨h1, hτ⟩)
      rw [Set.indicator_of_mem h1, stoppedGeneratorDrift_apply, max_eq_left h1.1.le]
      simp only [hnot, ↓reduceIte]
    · rw [Set.indicator_of_notMem h1]

/-- Truncating the stopped generator drift integral from `[0, t]` to `[0, t ∧ τ]` holds
unconditionally for `0 ≤ t`. -/
theorem intervalIntegral_stoppedGeneratorDrift_eq {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    (∫ s in (0 : ℝ)..t, stoppedGeneratorDrift b Φ γ Q X α τ s ω) =
      ∫ s in (0 : ℝ)..stoppedTime τ t ω,
        Real.exp (-γ * s) * homEllipticOp b Φ γ (α s ω) Q (X s ω) := by
  rw [intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le (stoppedTime_nonneg τ t ω),
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  exact integral_congr_ae (indicator_stoppedGeneratorDrift_ae_eq ht ω)

private lemma intervalIntegrable_homEllipticOp_of_drift {t : ℝ} (ht : 0 ≤ t) {ω : Ω}
    (hdrift : IntervalIntegrable (fun s ↦ stoppedGeneratorDrift b Φ γ Q X α τ s ω) volume 0 t) :
    IntervalIntegrable (fun s ↦ Real.exp (-γ * s) * homEllipticOp b Φ γ (α s ω) Q (X s ω))
      volume 0 (stoppedTime τ t ω) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,
    ← integrable_indicator_iff measurableSet_Ioc] at hdrift
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (stoppedTime_nonneg τ t ω),
    ← integrable_indicator_iff measurableSet_Ioc]
  exact hdrift.congr (indicator_stoppedGeneratorDrift_ae_eq ht ω)

/-- Pathwise stopped discounted temporal-difference identity on `[t₁, t₂] ⊆ [0, T₀]`. -/
theorem td_residual_eq_intervalIntegral_ellipticHamiltonian
    (hexp : HasStoppedItoDynkinExpansion b Φ γ Q X α τ I T₀)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T₀) {ω : Ω}
    (hdrift : IntervalIntegrable (fun s ↦ stoppedGeneratorDrift b Φ γ Q X α τ s ω) volume 0 t₂)
    (hcost : IntervalIntegrable (fun s ↦ Real.exp (-γ * s) * f (X s ω) (α s ω))
      volume (stoppedTime τ t₁ ω) (stoppedTime τ t₂ ω)) :
    stoppedDiscountedValue γ Q X τ t₂ ω - stoppedDiscountedValue γ Q X τ t₁ ω +
        (∫ s in stoppedTime τ t₁ ω..stoppedTime τ t₂ ω,
          Real.exp (-γ * s) * f (X s ω) (α s ω)) -
        (I (stoppedDispersionIntegrand Φ γ Q X α τ) t₂ ω -
          I (stoppedDispersionIntegrand Φ γ Q X α τ) t₁ ω) =
      ∫ s in stoppedTime τ t₁ ω..stoppedTime τ t₂ ω,
        Real.exp (-γ * s) * ellipticHamiltonian b Φ f γ (X s ω) (α s ω) Q := by
  have ht₂0 : 0 ≤ t₂ := ht₁.trans ht₁₂
  have hZ1 := hexp t₁ ⟨ht₁, ht₁₂.trans ht₂⟩ ω; have hZ2 := hexp t₂ ⟨ht₂0, ht₂⟩ ω
  rw [intervalIntegral_stoppedGeneratorDrift_eq ht₁ ω] at hZ1
  rw [intervalIntegral_stoppedGeneratorDrift_eq ht₂0 ω] at hZ2
  have hgInt := intervalIntegrable_homEllipticOp_of_drift ht₂0 hdrift
  have hu := Set.mem_uIcc.2 (Or.inl ⟨stoppedTime_nonneg τ t₁ ω, stoppedTime_mono ht₁₂ ω⟩)
  have hgInt12 := hgInt.mono_set (Set.uIcc_subset_uIcc_right hu)
  have hdiff := intervalIntegral.integral_add_adjacent_intervals
    (hgInt.mono_set (Set.uIcc_subset_uIcc_left hu)) hgInt12
  have hcombine : (∫ s in stoppedTime τ t₁ ω..stoppedTime τ t₂ ω,
      Real.exp (-γ * s) * homEllipticOp b Φ γ (α s ω) Q (X s ω)) +
      (∫ s in stoppedTime τ t₁ ω..stoppedTime τ t₂ ω, Real.exp (-γ * s) * f (X s ω) (α s ω)) =
      ∫ s in stoppedTime τ t₁ ω..stoppedTime τ t₂ ω,
        Real.exp (-γ * s) * ellipticHamiltonian b Φ f γ (X s ω) (α s ω) Q := by
    rw [← intervalIntegral.integral_add hgInt12 hcost]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [ellipticHamiltonian_apply]; ring
  linarith

/-- Expected stopped discounted temporal-difference identity eliminating a zero-mean martingale
increment `I(ν)_{t₂} - I(ν)_{t₁}`. -/
theorem expected_td_residual_eq [MeasurableSpace Ω] {P : Measure Ω}
    (hexp : HasStoppedItoDynkinExpansion b Φ γ Q X α τ I T₀)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T₀)
    (hdrift : ∀ᵐ ω ∂P,
      IntervalIntegrable (fun s ↦ stoppedGeneratorDrift b Φ γ Q X α τ s ω) volume 0 t₂)
    (hcost_path : ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ Real.exp (-γ * s) * f (X s ω) (α s ω))
      volume (stoppedTime τ t₁ ω) (stoppedTime τ t₂ ω))
    (hZ₁ : Integrable (fun ω ↦ stoppedDiscountedValue γ Q X τ t₁ ω) P)
    (hZ₂ : Integrable (fun ω ↦ stoppedDiscountedValue γ Q X τ t₂ ω) P)
    (hcost : Integrable (fun ω ↦
      ∫ s in stoppedTime τ t₁ ω..stoppedTime τ t₂ ω, Real.exp (-γ * s) * f (X s ω) (α s ω)) P)
    (hI₁ : Integrable (fun ω ↦ I (stoppedDispersionIntegrand Φ γ Q X α τ) t₁ ω) P)
    (hI₂ : Integrable (fun ω ↦ I (stoppedDispersionIntegrand Φ γ Q X α τ) t₂ ω) P)
    (hImart : ∫ ω, (I (stoppedDispersionIntegrand Φ γ Q X α τ) t₂ ω -
      I (stoppedDispersionIntegrand Φ γ Q X α τ) t₁ ω) ∂P = 0) :
    (∫ ω, stoppedDiscountedValue γ Q X τ t₂ ω ∂P) -
        (∫ ω, stoppedDiscountedValue γ Q X τ t₁ ω ∂P) +
        (∫ ω, (∫ s in stoppedTime τ t₁ ω..stoppedTime τ t₂ ω,
          Real.exp (-γ * s) * f (X s ω) (α s ω)) ∂P) =
      ∫ ω, (∫ s in stoppedTime τ t₁ ω..stoppedTime τ t₂ ω,
        Real.exp (-γ * s) * ellipticHamiltonian b Φ f γ (X s ω) (α s ω) Q) ∂P := by
  have hae := hdrift.and hcost_path |>.mono fun ω ⟨hd, hc⟩ ↦
    td_residual_eq_intervalIntegral_ellipticHamiltonian hexp ht₁ ht₁₂ ht₂ hd hc
  rw [← integral_congr_ae hae]
  have h1 := integral_sub ((hZ₂.sub hZ₁).add hcost) (hI₂.sub hI₁)
  have h2 := integral_add (hZ₂.sub hZ₁) hcost
  have h3 := integral_sub hZ₂ hZ₁
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 h3
  rw [h1, hImart, sub_zero, h2, h3]

private lemma expected_stoppedValue_add_cost_sub_eq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    (hX0 : X 0 =ᵐ[P] fun _ ↦ x₀)
    (hcost_intOn : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ Real.exp (-γ * s) * f (X s ω) (α s ω)) (exitInterval τ ω) volume)
    (hZ_int : Integrable (fun ω ↦ stoppedDiscountedValue γ Q X τ T ω) P)
    (hcost_int : Integrable (fun ω ↦
      ∫ s in (0 : ℝ)..stoppedTime τ T ω, Real.exp (-γ * s) * f (X s ω) (α s ω)) P)
    (hexp : HasStoppedItoDynkinExpansion b Φ γ Q X α τ I T)
    (hI_int : Integrable (fun ω ↦ I (stoppedDispersionIntegrand Φ γ Q X α τ) T ω) P)
    (hI_zero : ∫ ω, I (stoppedDispersionIntegrand Φ γ Q X α τ) T ω ∂P = 0)
    (hdrift : ∀ᵐ ω ∂P,
      IntervalIntegrable (fun s ↦ stoppedGeneratorDrift b Φ γ Q X α τ s ω) volume 0 T) :
    (∫ ω, stoppedDiscountedValue γ Q X τ T ω ∂P) +
        (∫ ω, (∫ s in (0 : ℝ)..stoppedTime τ T ω, Real.exp (-γ * s) * f (X s ω) (α s ω)) ∂P) -
        Q x₀ =
      ∫ ω, (∫ s in (0 : ℝ)..stoppedTime τ T ω,
        Real.exp (-γ * s) * ellipticHamiltonian b Φ f γ (X s ω) (α s ω) Q) ∂P := by
  have hI0 : ∀ ω, I (stoppedDispersionIntegrand Φ γ Q X α τ) 0 ω = 0 := fun ω ↦ by
    have h0 := hexp 0 ⟨le_rfl, hT⟩ ω; simp only [intervalIntegral.integral_same, add_zero] at h0
    linarith
  have hZ0_eq : (fun ω ↦ stoppedDiscountedValue γ Q X τ 0 ω) =ᵐ[P] fun _ ↦ Q x₀ :=
    hX0.mono fun ω hω ↦ by simp [hω]
  have hcost_path : ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ Real.exp (-γ * s) * f (X s ω) (α s ω))
      volume (stoppedTime τ 0 ω) (stoppedTime τ T ω) := hcost_intOn.mono fun ω hω ↦ by
    rw [stoppedTime_zero, intervalIntegrable_iff_integrableOn_Ioo_of_le (stoppedTime_nonneg τ T ω)]
    exact hω.mono_set fun s hs ↦ ⟨hs.1.le, ((lt_stoppedTime_iff hs.1.le).1 hs.2).2⟩
  have htd := expected_td_residual_eq hexp le_rfl hT le_rfl hdrift hcost_path
    ((integrable_const (Q x₀)).congr hZ0_eq.symm) hZ_int
    (by simpa [stoppedTime_zero] using hcost_int) (by simp [hI0]) hI_int
    (by simpa [hI0] using hI_zero)
  have hZ0_val : ∫ ω, stoppedDiscountedValue γ Q X τ 0 ω ∂P = Q x₀ := by
    rw [integral_congr_ae hZ0_eq, integral_const, probReal_univ, one_smul]
  simp only [stoppedTime_zero] at htd; linarith

end TemporalDifferenceAndFeynmanKac

section HorizonLimit

variable {E A Ω : Type*}

private lemma intervalIntegral_eq_setIntegral_exitInterval_trunc
    {f : E → A → ℝ} {γ : ℝ} {X : ℝ → Ω → E} {α : ℝ → Ω → A} {τ : Ω → ℝ≥0∞}
    {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    (∫ s in (0 : ℝ)..stoppedTime τ T ω, Real.exp (-γ * s) * f (X s ω) (α s ω)) =
      ∫ s in exitInterval τ ω,
        (Set.Iic T).indicator (fun s ↦ Real.exp (-γ * s) * f (X s ω) (α s ω)) s := by
  rw [intervalIntegral.integral_of_le (stoppedTime_nonneg τ T ω),
    ← integral_indicator measurableSet_Ioc, ← integral_indicator (measurableSet_exitInterval τ ω)]
  refine integral_congr_ae ?_
  filter_upwards [(ae_ne_real 0).and (ae_ne_real (stoppedTime τ T ω))] with s ⟨hs0, hsT⟩
  by_cases hmem : s ∈ Set.Ioc 0 (stoppedTime τ T ω)
  · have hparts := (lt_stoppedTime_iff hmem.1.le).1 (lt_of_le_of_ne hmem.2 hsT)
    rw [Set.indicator_of_mem hmem,
      Set.indicator_of_mem (show s ∈ exitInterval τ ω from ⟨hmem.1.le, hparts.2⟩),
      Set.indicator_of_mem (show s ∈ Set.Iic T from hparts.1.le)]
  · rw [Set.indicator_of_notMem hmem]
    by_cases hexit : s ∈ exitInterval τ ω
    · have hnotle : s ∉ Set.Iic T := fun hsle ↦ hmem <| by
        have hspos : 0 < s := lt_of_le_of_ne hexit.1 (Ne.symm hs0)
        by_cases hst : s < T
        · exact ⟨hspos, ((lt_stoppedTime_iff hexit.1).2 ⟨hst, hexit.2⟩).le⟩
        · have heq : s = T := le_antisymm hsle (not_lt.1 hst)
          rw [heq] at hexit ⊢; rw [stoppedTime_eq_of_lt hT hexit.2]; exact ⟨heq ▸ hspos, le_rfl⟩
      rw [Set.indicator_of_mem hexit, Set.indicator_of_notMem hnotle]
    · rw [Set.indicator_of_notMem hexit]

/-- Horizon limit theorem: under boundary matching `Q = g` on `frontier D`, exit transversality,
and `L¹(P)` dominations, the expected stopped value plus running cost up to `T ∧ τ` converges to
`expectedDiscountedExitCost P f g γ X α τ` as `T → ∞`. -/
theorem tendsto_expected_stoppedValue_add_cost [TopologicalSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {D : Set E} {f : E → A → ℝ} {g : E → ℝ} {γ : ℝ} {Q : E → ℝ}
    {X : ℝ → Ω → E} {α : ℝ → Ω → A} {τ : Ω → ℝ≥0∞}
    (hbdy : ∀ x ∈ frontier D, Q x = g x)
    (hexit_bdy : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → X (τ ω).toReal ω ∈ frontier D)
    (htrans : SatisfiesExitTransversality P γ Q X τ)
    (hcost_intOn : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ Real.exp (-γ * s) * f (X s ω) (α s ω)) (exitInterval τ ω) volume)
    (hcost_dom : Integrable
      (fun ω ↦ ∫ s in exitInterval τ ω, ‖Real.exp (-γ * s) * f (X s ω) (α s ω)‖) P)
    (hterm_int : Integrable
      (fun ω ↦ if τ ω ≠ ⊤ then Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) P)
    (hZ_int : ∀ T : ℝ, 0 ≤ T → Integrable (fun ω ↦ stoppedDiscountedValue γ Q X τ T ω) P)
    (hcost_int : ∀ T : ℝ, 0 ≤ T → Integrable (fun ω ↦
      ∫ s in (0 : ℝ)..stoppedTime τ T ω, Real.exp (-γ * s) * f (X s ω) (α s ω)) P)
    (hterm_meas : ∀ T : ℝ, 0 ≤ T →
      AEStronglyMeasurable (fun ω ↦ if τ ω ≤ ENNReal.ofReal T then
        Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) P) :
    Tendsto (fun T : ℝ ↦ (∫ ω, stoppedDiscountedValue γ Q X τ T ω ∂P) +
        (∫ ω, (∫ s in (0 : ℝ)..stoppedTime τ T ω, Real.exp (-γ * s) * f (X s ω) (α s ω)) ∂P))
      atTop (𝓝 (expectedDiscountedExitCost P f g γ X α τ)) := by
  set A_T : ℝ → Ω → ℝ := fun T ω ↦
    if τ ω ≤ ENNReal.ofReal T then Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0
  set A_inf : Ω → ℝ := fun ω ↦
    if τ ω ≠ ⊤ then Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0
  set B_T : ℝ → Ω → ℝ := fun T ω ↦
    ∫ s in (0 : ℝ)..stoppedTime τ T ω, Real.exp (-γ * s) * f (X s ω) (α s ω)
  set B_inf : Ω → ℝ := fun ω ↦ ∫ s in exitInterval τ ω, Real.exp (-γ * s) * f (X s ω) (α s ω)
  set C_T : ℝ → Ω → ℝ := fun T ω ↦
    if ENNReal.ofReal (max T 0) < τ ω then Real.exp (-γ * T) * Q (X T ω) else 0
  have hA_bound : ∀ T ω, ‖A_T T ω‖ ≤ ‖A_inf ω‖ := fun T ω ↦ by
    dsimp only [A_T, A_inf]; split_ifs with hle hne
    · exact le_rfl
    · exact (hne (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).elim
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  have hA_lim : Tendsto (fun T : ℝ ↦ ∫ ω, A_T T ω ∂P) atTop (𝓝 (∫ ω, A_inf ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖A_inf ω‖)
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ hterm_meas T hT)
      (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ hA_bound T ω)
      hterm_int.norm (Eventually.of_forall fun ω ↦ ?_)
    by_cases htop : τ ω = ⊤
    · exact (show (fun T : ℝ ↦ A_T T ω) = fun _ ↦ A_inf ω by ext T; simp [A_T, A_inf, htop]) ▸
        tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (τ ω).toReal).mono fun T hT ↦ ?_)
      have hle : τ ω ≤ ENNReal.ofReal T :=
        (ENNReal.ofReal_toReal htop).symm ▸ ENNReal.ofReal_le_ofReal hT
      simp [A_T, A_inf, hle, htop]
  have hB_pt : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦ B_T T ω) atTop (𝓝 (B_inf ω)) :=
    hcost_intOn.mono fun ω hω ↦ Tendsto.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
        (intervalIntegral_eq_setIntegral_exitInterval_trunc hT ω).symm)
      (tendsto_integral_filter_of_dominated_convergence
        (fun s ↦ ‖Real.exp (-γ * s) * f (X s ω) (α s ω)‖)
        (Eventually.of_forall fun _ ↦ hω.aestronglyMeasurable.indicator measurableSet_Iic)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
        hω.norm (Eventually.of_forall fun s ↦ tendsto_const_nhds.congr'
          ((eventually_ge_atTop s).mono fun T hT ↦ by
            dsimp only; rw [Set.indicator_of_mem (show s ∈ Set.Iic T from hT)])))
  have hB_lim : Tendsto (fun T : ℝ ↦ ∫ ω, B_T T ω ∂P) atTop (𝓝 (∫ ω, B_inf ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ ∫ s in exitInterval τ ω, ‖Real.exp (-γ * s) * f (X s ω) (α s ω)‖)
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ (hcost_int T hT).aestronglyMeasurable)
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ hcost_intOn.mono fun ω hω ↦ ?_)
      hcost_dom hB_pt
    dsimp only [B_T]; rw [intervalIntegral_eq_setIntegral_exitInterval_trunc hT ω]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (hω.indicator measurableSet_Iic).norm hω.norm
      (Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _))
  have hB_inf_int : Integrable B_inf P := hcost_dom.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ ↦ (hcost_int n (Nat.cast_nonneg n)).aestronglyMeasurable)
      (hB_pt.mono fun _ hω ↦ hω.comp tendsto_natCast_atTop_atTop))
    (hcost_intOn.mono fun _ _ ↦ norm_integral_le_integral_norm _)
  have hsum_lim : Tendsto (fun T : ℝ ↦ (∫ ω, A_T T ω ∂P) + (∫ ω, C_T T ω ∂P) + (∫ ω, B_T T ω ∂P))
      atTop (𝓝 (expectedDiscountedExitCost P f g γ X α τ)) := by
    rw [show expectedDiscountedExitCost P f g γ X α τ =
        (∫ ω, A_inf ω ∂P) + 0 + (∫ ω, B_inf ω ∂P) by
      rw [add_zero, add_comm, ← integral_add hB_inf_int hterm_int, expectedDiscountedExitCost_def]]
    exact (hA_lim.add htrans).add hB_lim
  refine hsum_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  have hA_int : Integrable (A_T T) P :=
    hterm_int.norm.mono' (hterm_meas T hT) (Eventually.of_forall fun ω ↦ hA_bound T ω)
  have hZ_split : (fun ω ↦ stoppedDiscountedValue γ Q X τ T ω) =ᵐ[P] fun ω ↦ A_T T ω + C_T T ω :=
    hexit_bdy.mono fun ω hω ↦ by
      dsimp only; rw [stoppedDiscountedValue_eq_ite_add_ite γ Q X τ hT ω]; congr 1
      dsimp only [A_T]; split_ifs with hle
      · rw [hbdy _ (hω (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle))]
      · rfl
  have hC_int : Integrable (C_T T) P := ((hZ_int T hT).sub hA_int).congr
    (hZ_split.mono fun _ h ↦ by dsimp only [Pi.sub_apply]; linarith)
  dsimp only; rw [integral_congr_ae hZ_split, integral_add hA_int hC_int]

end HorizonLimit

/-! ### Exit-time Feynman–Kac, classical HJB verification, and shifted cost -/

section HJBDefs

variable {d d' : ℕ} {A Ω : Type*}
variable (b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
variable (Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ)
variable (f : EuclideanSpace ℝ (Fin d) → A → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
variable (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
variable (Q : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → A)

/-- Classical exit-time HJB solution `(Q, u)` on domain `D` with feasible action set `U`. -/
def IsClassicalExitHJBSolution : Prop :=
  (∀ x ∈ frontier D, Q x = g x) ∧
  (∀ x ∈ D, ∀ a ∈ U, 0 ≤ ellipticHamiltonian b Φ f γ x a Q) ∧
  (∀ x ∈ D, u x ∈ U ∧ policyEllipticOp b Φ f γ u Q x = 0)

@[simp, grind =] theorem isClassicalExitHJBSolution_iff :
    IsClassicalExitHJBSolution b Φ f g γ D U Q u ↔
      (∀ x ∈ frontier D, Q x = g x) ∧
      (∀ x ∈ D, ∀ a ∈ U, 0 ≤ ellipticHamiltonian b Φ f γ x a Q) ∧
      (∀ x ∈ D, u x ∈ U ∧ policyEllipticOp b Φ f γ u Q x = 0) := by rw [IsClassicalExitHJBSolution]

/-- Admissibility predicate for a controlled exit diffusion `(X, α, τ)` from `x₀`. -/
def IsAdmissibleExitDiffusion [MeasurableSpace Ω] (P : Measure Ω)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A) (τ : Ω → ℝ≥0∞) : Prop :=
  (X 0 =ᵐ[P] fun _ ↦ x₀) ∧
  (∀ᵐ ω ∂P, ∀ s ∈ exitInterval τ ω, X s ω ∈ D ∧ α s ω ∈ U) ∧
  (∀ᵐ ω ∂P, τ ω ≠ ⊤ → X (τ ω).toReal ω ∈ frontier D) ∧
  SatisfiesExitTransversality P γ Q X τ ∧
  (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ Real.exp (-γ * s) * f (X s ω) (α s ω))
    (exitInterval τ ω) volume) ∧
  Integrable (fun ω ↦ ∫ s in exitInterval τ ω, ‖Real.exp (-γ * s) * f (X s ω) (α s ω)‖) P ∧
  Integrable (fun ω ↦
    if τ ω ≠ ⊤ then Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) P ∧
  (∀ T : ℝ, 0 ≤ T →
    Integrable (fun ω ↦ stoppedDiscountedValue γ Q X τ T ω) P ∧
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..stoppedTime τ T ω,
      Real.exp (-γ * s) * f (X s ω) (α s ω)) P ∧
    AEStronglyMeasurable (fun ω ↦ if τ ω ≤ ENNReal.ofReal T then
      Real.exp (-γ * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) P) ∧
  (∀ T : ℝ, 0 ≤ T →
    ∃ I : (ℝ → Ω → Fin d' → ℝ) → ℝ → Ω → ℝ,
      HasStoppedItoDynkinExpansion b Φ γ Q X α τ I T ∧
      Integrable (fun ω ↦ I (stoppedDispersionIntegrand Φ γ Q X α τ) T ω) P ∧
      ∫ ω, I (stoppedDispersionIntegrand Φ γ Q X α τ) T ω ∂P = 0 ∧
      ∀ᵐ ω ∂P, IntervalIntegrable
        (fun s ↦ stoppedGeneratorDrift b Φ γ Q X α τ s ω) volume 0 T)

/-- Reverse-engineered shifted running cost `f̃(x, a) = f₀(x, a) - H_{f₀}(x, u*(x), V*)`. -/
def shiftedExitCost (x : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  f x a - ellipticHamiltonian b Φ f γ x (u x) Q

@[simp, grind =] theorem shiftedExitCost_apply (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    shiftedExitCost b Φ f γ Q u x a = f x a - ellipticHamiltonian b Φ f γ x (u x) Q := by
  rw [shiftedExitCost]

end HJBDefs

section HJBTheorems

variable {d d' : ℕ} {A Ω : Type*}
variable {b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
variable {Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ}
variable {f : EuclideanSpace ℝ (Fin d) → A → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}
variable {D : Set (EuclideanSpace ℝ (Fin d))} {U : Set A}
variable {Q : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → A}

/-- Exit-time Feynman–Kac formula: if `ℒᵘ Q = 0` on `D` and `Q = g` on `∂D`, then under stopped
Itô–Dynkin expansion, exit transversality, and `L¹(P)` dominations,
`Q(x₀) = expectedDiscountedExitCost P f g γ X (u ∘ X) (firstExitTime D X)`. -/
theorem feynmanKac_exitTime [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : EuclideanSpace ℝ (Fin d)} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX0 : X 0 =ᵐ[P] fun _ ↦ x₀) (hpde : ∀ x ∈ D, policyEllipticOp b Φ f γ u Q x = 0)
    (hbdy : ∀ x ∈ frontier D, Q x = g x)
    (hexit_bdy : ∀ᵐ ω ∂P, firstExitTime D X ω ≠ ⊤ → X (firstExitTime D X ω).toReal ω ∈ frontier D)
    (htrans : SatisfiesExitTransversality P γ Q X (firstExitTime D X))
    (hcost_intOn : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ Real.exp (-γ * s) * f (X s ω) (u (X s ω)))
      (exitInterval (firstExitTime D X) ω) volume)
    (hcost_dom : Integrable (fun ω ↦ ∫ s in exitInterval (firstExitTime D X) ω,
      ‖Real.exp (-γ * s) * f (X s ω) (u (X s ω))‖) P)
    (hterm_int : Integrable (fun ω ↦ if firstExitTime D X ω ≠ ⊤ then
      Real.exp (-γ * (firstExitTime D X ω).toReal) * g (X (firstExitTime D X ω).toReal ω)
      else 0) P)
    (hZ_int : ∀ T : ℝ, 0 ≤ T →
      Integrable (fun ω ↦ stoppedDiscountedValue γ Q X (firstExitTime D X) T ω) P)
    (hcost_int : ∀ T : ℝ, 0 ≤ T → Integrable (fun ω ↦
      ∫ s in (0 : ℝ)..stoppedTime (firstExitTime D X) T ω,
        Real.exp (-γ * s) * f (X s ω) (u (X s ω))) P)
    (hterm_meas : ∀ T : ℝ, 0 ≤ T → AEStronglyMeasurable (fun ω ↦
      if firstExitTime D X ω ≤ ENNReal.ofReal T then
        Real.exp (-γ * (firstExitTime D X ω).toReal) * g (X (firstExitTime D X ω).toReal ω)
      else 0) P)
    (hito : ∀ T : ℝ, 0 ≤ T → ∃ I : (ℝ → Ω → Fin d' → ℝ) → ℝ → Ω → ℝ,
      HasStoppedItoDynkinExpansion b Φ γ Q X (fun s ω ↦ u (X s ω)) (firstExitTime D X) I T ∧
      Integrable (fun ω ↦ I (stoppedDispersionIntegrand Φ γ Q X
        (fun s ω ↦ u (X s ω)) (firstExitTime D X)) T ω) P ∧
      ∫ ω, I (stoppedDispersionIntegrand Φ γ Q X
        (fun s ω ↦ u (X s ω)) (firstExitTime D X)) T ω ∂P = 0 ∧
      ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ stoppedGeneratorDrift b Φ γ Q X
        (fun s ω ↦ u (X s ω)) (firstExitTime D X) s ω) volume 0 T) :
    Q x₀ = expectedDiscountedExitCost P f g γ X (fun s ω ↦ u (X s ω)) (firstExitTime D X) := by
  set τ : Ω → ℝ≥0∞ := firstExitTime D X
  refine tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ ?_))
    (tendsto_expected_stoppedValue_add_cost hbdy hexit_bdy htrans hcost_intOn hcost_dom
      hterm_int hZ_int hcost_int hterm_meas)
  obtain ⟨I, hexp, hI_int, hI_zero, hdrift⟩ := hito T hT
  have hsub := expected_stoppedValue_add_cost_sub_eq hT hX0 hcost_intOn (hZ_int T hT)
    (hcost_int T hT) hexp hI_int hI_zero hdrift
  have hpoint : ∀ ω : Ω, (∫ s in (0 : ℝ)..stoppedTime τ T ω,
      Real.exp (-γ * s) * ellipticHamiltonian b Φ f γ (X s ω) (u (X s ω)) Q) = 0 := fun ω ↦ by
    rw [intervalIntegral.integral_of_le (stoppedTime_nonneg τ T ω)]
    exact (integral_congr_ae (ae_mem_exitInterval_of_Ioc.mono fun s hs ↦ by
      rw [show ellipticHamiltonian b Φ f γ (X s ω) (u (X s ω)) Q = 0 by
        simpa [policyEllipticOp_apply] using hpde (X s ω) (mem_of_lt_firstExitTime hs.1 hs.2),
        mul_zero])).trans (integral_zero _ _)
  simp_rw [hpoint] at hsub; rw [integral_zero] at hsub; linarith

/-- Classical HJB verification lower bound: any classical HJB solution `Q` satisfies
`Q(x₀) ≤ expectedDiscountedExitCost P f g γ X α τ` for every admissible exit diffusion. -/
theorem le_expectedDiscountedExitCost_of_isClassicalExitHJBSolution
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x₀ : EuclideanSpace ℝ (Fin d)}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ → Ω → A} {τ : Ω → ℝ≥0∞}
    (hhjb : IsClassicalExitHJBSolution b Φ f g γ D U Q u)
    (hadm : IsAdmissibleExitDiffusion b Φ f g γ D U Q P x₀ X α τ) :
    Q x₀ ≤ expectedDiscountedExitCost P f g γ X α τ := by
  obtain ⟨hbdy, hHnonneg, _⟩ := hhjb
  obtain ⟨hX0, hDU, hexit_bdy, htrans, hcost_intOn, hcost_dom, hterm_int, hT_int, hito⟩ := hadm
  refine ge_of_tendsto (tendsto_expected_stoppedValue_add_cost hbdy hexit_bdy htrans hcost_intOn
    hcost_dom hterm_int (fun T hT ↦ (hT_int T hT).1) (fun T hT ↦ (hT_int T hT).2.1)
    (fun T hT ↦ (hT_int T hT).2.2)) ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  obtain ⟨I, hexp, hI_int, hI_zero, hdrift⟩ := hito T hT
  have hsub := expected_stoppedValue_add_cost_sub_eq hT hX0 hcost_intOn (hT_int T hT).1
    (hT_int T hT).2.1 hexp hI_int hI_zero hdrift
  have hrhs_nonneg : 0 ≤ ∫ ω, (∫ s in (0 : ℝ)..stoppedTime τ T ω,
      Real.exp (-γ * s) * ellipticHamiltonian b Φ f γ (X s ω) (α s ω) Q) ∂P :=
    integral_nonneg_of_ae (hDU.mono fun ω hω ↦ by
      dsimp only; rw [intervalIntegral.integral_of_le (stoppedTime_nonneg τ T ω)]
      exact integral_nonneg_of_ae (ae_mem_exitInterval_of_Ioc.mono fun s hs ↦
        mul_nonneg (Real.exp_nonneg _) (hHnonneg _ (hω s hs).1 _ (hω s hs).2)))
  linarith

/-- Classical HJB verification equality at the optimal feedback diffusion `(X*, u* ∘ X*, τ_D)`. -/
theorem eq_expectedDiscountedExitCost_of_isClassicalExitHJBSolution
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : EuclideanSpace ℝ (Fin d)} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hhjb : IsClassicalExitHJBSolution b Φ f g γ D U Q u)
    (hadm : IsAdmissibleExitDiffusion b Φ f g γ D U Q P x₀ X
      (fun s ω ↦ u (X s ω)) (firstExitTime D X)) :
    Q x₀ = expectedDiscountedExitCost P f g γ X (fun s ω ↦ u (X s ω)) (firstExitTime D X) := by
  obtain ⟨hbdy, _, hu⟩ := hhjb
  obtain ⟨hX0, _, hexit_bdy, htrans, hcost_intOn, hcost_dom, hterm_int, hT_int, hito⟩ := hadm
  exact feynmanKac_exitTime hX0 (fun x hx ↦ (hu x hx).2) hbdy hexit_bdy htrans hcost_intOn
    hcost_dom hterm_int (fun T hT ↦ (hT_int T hT).1) (fun T hT ↦ (hT_int T hT).2.1)
    (fun T hT ↦ (hT_int T hT).2.2) hito

/-- Classical HJB optimality: `Q(x₀)` equals the infimum of `expectedDiscountedExitCost` over all
admissible exit diffusions starting at `x₀`, attained by `(X*, u* ∘ X*, τ_D)`. -/
theorem eq_sInf_expectedDiscountedExitCost_of_isClassicalExitHJBSolution
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : EuclideanSpace ℝ (Fin d)} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hhjb : IsClassicalExitHJBSolution b Φ f g γ D U Q u)
    (hadm : IsAdmissibleExitDiffusion b Φ f g γ D U Q P x₀ X
      (fun s ω ↦ u (X s ω)) (firstExitTime D X)) :
    Q x₀ = sInf {J : ℝ | ∃ (X' : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α' : ℝ → Ω → A)
      (τ' : Ω → ℝ≥0∞), IsAdmissibleExitDiffusion b Φ f g γ D U Q P x₀ X' α' τ' ∧
        J = expectedDiscountedExitCost P f g γ X' α' τ'} := by
  let S := {J : ℝ | ∃ (X' : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α' : ℝ → Ω → A) (τ' : Ω → ℝ≥0∞),
    IsAdmissibleExitDiffusion b Φ f g γ D U Q P x₀ X' α' τ' ∧
      J = expectedDiscountedExitCost P f g γ X' α' τ'}
  have hmem : Q x₀ ∈ S := ⟨X, fun s ω ↦ u (X s ω), firstExitTime D X, hadm,
    eq_expectedDiscountedExitCost_of_isClassicalExitHJBSolution hhjb hadm⟩
  have hlb : ∀ J ∈ S, Q x₀ ≤ J := fun _ ⟨_, _, _, hadm', h⟩ ↦
    h ▸ le_expectedDiscountedExitCost_of_isClassicalExitHJBSolution hhjb hadm'
  exact le_antisymm (le_csInf ⟨Q x₀, hmem⟩ hlb) (csInf_le ⟨Q x₀, hlb⟩ hmem)

/-- Reverse-engineered cost theorem: if `Q` matches `g` on `∂D` and `u(x)` minimizes
`H_f(x, ·, Q)` over `U` on `D`, then `(Q, u)` is a classical HJB solution for
`shiftedExitCost b Φ f γ Q u`. -/
theorem isClassicalExitHJBSolution_shiftedExitCost
    (hbdy : ∀ x ∈ frontier D, Q x = g x) (hu_mem : ∀ x ∈ D, u x ∈ U)
    (hmin : ∀ x ∈ D, ∀ a ∈ U,
      ellipticHamiltonian b Φ f γ x (u x) Q ≤ ellipticHamiltonian b Φ f γ x a Q) :
    IsClassicalExitHJBSolution b Φ (shiftedExitCost b Φ f γ Q u) g γ D U Q u :=
  ⟨hbdy, fun x hx a ha ↦ by
    have hle := hmin x hx a ha
    simp only [ellipticHamiltonian_apply, shiftedExitCost_apply] at hle ⊢; linarith,
    fun x hx ↦ ⟨hu_mem x hx, by
      simp only [policyEllipticOp_apply, ellipticHamiltonian_apply, shiftedExitCost_apply]; ring⟩⟩

/-- The infimum over `U` of the shifted-cost Hamiltonian vanishes identically on `D`. -/
theorem sInf_ellipticHamiltonian_shiftedExitCost_eq_zero
    (hu_mem : ∀ x ∈ D, u x ∈ U)
    (hmin : ∀ x ∈ D, ∀ a ∈ U,
      ellipticHamiltonian b Φ f γ x (u x) Q ≤ ellipticHamiltonian b Φ f γ x a Q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    sInf ((fun a ↦ ellipticHamiltonian b Φ (shiftedExitCost b Φ f γ Q u) γ x a Q) '' U) = 0 := by
  let S := (fun a ↦ ellipticHamiltonian b Φ (shiftedExitCost b Φ f γ Q u) γ x a Q) '' U
  have hmem0 : (0 : ℝ) ∈ S :=
    ⟨u x, hu_mem x hx, by simp only [ellipticHamiltonian_apply, shiftedExitCost_apply]; ring⟩
  have hlb : ∀ y ∈ S, 0 ≤ y := fun _ ⟨a, ha, h⟩ ↦ by
    have hle := hmin x hx a ha
    rw [← h]; simp only [ellipticHamiltonian_apply, shiftedExitCost_apply] at hle ⊢; linarith
  exact le_antisymm (csInf_le ⟨0, hlb⟩ hmem0) (le_csInf ⟨0, hmem0⟩ hlb)

end HJBTheorems

/-! ### Open-disk quadratic realization on `Metric.ball 0 2 ⊂ ℝ²` -/

section OpenDiskRealization

/-- Drift `b(x, a) = (a, 0)` for the open-disk quadratic realization on `ℝ²`. -/
def openDiskDrift (_x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single 0 1

/-- Dispersion `Φ(x, a) = E₂,₂` (unit entry at `(1, 1)`) for the open-disk realization on `ℝ²`. -/
def openDiskDispersion (_x : EuclideanSpace ℝ (Fin 2)) (_a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Running cost `f(x, a) = a² + 2 a x₀ + 5 - ‖x‖²` for the open-disk quadratic realization. -/
def openDiskCost (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) : ℝ := a ^ 2 + 2 * a * x 0 + 5 - ‖x‖ ^ 2

/-- Quadratic value function `Q₀(x) = 4 - ‖x‖²` on `ℝ²`. -/
def openDiskValue (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 4 - ‖x‖ ^ 2

/-- Antipodal exit trajectory `X_t(ε) = (√(max t 0) · ε, 0)` indexed by `ε : Bool`. -/
def openDiskTrajectory (t : ℝ) (ε : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (max t 0) * if ε then (1 : ℝ) else -1) • EuclideanSpace.single 0 1

/-- Fair Rademacher probability measure `(1 / 2) δ_true + (1 / 2) δ_false` on `Bool`. -/
def rademacherProbMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureRademacher : IsProbabilityMeasure rademacherProbMeasure where
  measure_univ := by simp [rademacherProbMeasure, ENNReal.inv_two_add_inv_two]

@[simp, grind =] theorem openDiskValue_apply (x : EuclideanSpace ℝ (Fin 2)) :
    openDiskValue x = 4 - ‖x‖ ^ 2 := by rw [openDiskValue]

@[simp, grind =] theorem openDiskCost_apply (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    openDiskCost x a = a ^ 2 + 2 * a * x 0 + 5 - ‖x‖ ^ 2 := by rw [openDiskCost]

@[simp, grind =] theorem openDiskDrift_apply (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    openDiskDrift x a = a • EuclideanSpace.single 0 1 := by rw [openDiskDrift]

@[simp, grind =] theorem openDiskTrajectory_apply (t : ℝ) (ε : Bool) : openDiskTrajectory t ε =
    (Real.sqrt (max t 0) * if ε then (1 : ℝ) else -1) • EuclideanSpace.single 0 1 := by
  rw [openDiskTrajectory]

private lemma gradient_openDiskValue (x : EuclideanSpace ℝ (Fin 2)) :
    gradient openDiskValue x = (-2 : ℝ) • x := by
  rw [show openDiskValue = fun y : EuclideanSpace ℝ (Fin 2) ↦ (-2 / 2 : ℝ) * ‖y‖ ^ 2 + 4 by
    ext y; rw [openDiskValue_apply]; ring, TauCeti.gradient_mul_norm_sq_add]

private lemma hessianMatrix_openDiskValue (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix openDiskValue x = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hfgrad : fderiv ℝ (gradient openDiskValue) x =
      (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [show gradient openDiskValue = fun y ↦ (-2 : ℝ) • y from funext gradient_openDiskValue]
    exact ((hasFDerivAt_id x).const_smul (-2 : ℝ)).fderiv
  ext i j
  rw [hessianMatrix_eq_inner_hessianOperator, ← TauCeti.fderiv_gradient, hfgrad]
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
    PiLp.single_apply]

/-- Exact Hamiltonian evaluation `H(x, a, Q₀) = a²` for the open-disk quadratic realization. -/
theorem ellipticHamiltonian_openDisk (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    ellipticHamiltonian openDiskDrift openDiskDispersion openDiskCost 1 x a openDiskValue =
      a ^ 2 := by
  rw [ellipticHamiltonian_apply, homEllipticOp_apply, openDiskCost_apply, openDiskDrift_apply,
    openDiskValue_apply, gradient_openDiskValue, hessianMatrix_openDiskValue]
  have hinner : ⟪a • EuclideanSpace.single 0 (1 : ℝ), (-2 : ℝ) • x⟫_ℝ = -2 * a * x 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
      conj_trivial]; ring
  have htrace : Matrix.trace ((openDiskDispersion x a * (openDiskDispersion x a)ᵀ) *
      ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = -2 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Matrix.trace,
      Fin.sum_univ_two]; simp [Matrix.diag_apply, Matrix.mul_apply, openDiskDispersion]
  rw [hinner, htrace]; ring

/-- `(Q₀, 0)` is a classical exit-time HJB solution on `(Metric.ball 0 2, Set.univ)`. -/
theorem isClassicalExitHJBSolution_openDisk :
    IsClassicalExitHJBSolution openDiskDrift openDiskDispersion openDiskCost 0 1
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) Set.univ openDiskValue (fun _ ↦ 0) :=
  ⟨fun x hx ↦ by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num), Metric.mem_sphere,
      dist_zero_right] at hx; rw [openDiskValue_apply, hx]; norm_num,
    fun _ _ a _ ↦ by rw [ellipticHamiltonian_openDisk]; exact sq_nonneg a,
    fun _ _ ↦ ⟨trivial, by rw [policyEllipticOp_apply, ellipticHamiltonian_openDisk]; norm_num⟩⟩

/-- Non-tautology witness: the constant feedback `u ≡ 1` fails `IsClassicalExitHJBSolution`. -/
theorem not_isClassicalExitHJBSolution_openDisk_one :
    ¬ IsClassicalExitHJBSolution openDiskDrift openDiskDispersion openDiskCost 0 1
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) Set.univ openDiskValue (fun _ ↦ 1) := by
  intro h; have hzero := (h.2.2 0 (by simp)).2
  rw [policyEllipticOp_apply, ellipticHamiltonian_openDisk] at hzero; norm_num at hzero

private lemma norm_sq_openDiskTrajectory (t : ℝ) (ε : Bool) :
    ‖openDiskTrajectory t ε‖ ^ 2 = max t 0 := by
  rw [openDiskTrajectory_apply, norm_smul, EuclideanSpace.orthonormal_single.1 0, mul_one,
    Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, Real.sq_sqrt (le_max_right t 0)]
  cases ε <;> norm_num

private lemma homEllipticOp_openDiskTrajectory (s : ℝ) (ε : Bool) :
    homEllipticOp openDiskDrift openDiskDispersion 1 0 openDiskValue (openDiskTrajectory s ε) =
      max s 0 - 5 := by
  have hH := ellipticHamiltonian_openDisk (openDiskTrajectory s ε) 0
  rw [ellipticHamiltonian_apply, openDiskCost_apply, norm_sq_openDiskTrajectory] at hH; linarith

/-- Along `openDiskTrajectory`, the first exit time from `Metric.ball 0 2` is identically `4`. -/
theorem firstExitTime_openDiskTrajectory (ε : Bool) :
    firstExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) openDiskTrajectory ε =
      ENNReal.ofReal 4 := by
  refine firstExitTime_eq_of_iff (by norm_num) fun t ht ↦ ?_
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖openDiskTrajectory t ε‖ ^ 2 = t := by rw [norm_sq_openDiskTrajectory, max_eq_left ht]
  exact ⟨fun hlt ↦ by linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num : 2 ≠ 0)],
    fun hlt ↦ by nlinarith [norm_nonneg (openDiskTrajectory t ε)]⟩

private lemma integral_exp_sub_five (u : ℝ) :
    (∫ s in (0 : ℝ)..u, Real.exp (-s) * (s - 5)) = Real.exp (-u) * (4 - u) - 4 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun r : ℝ ↦ Real.exp (-r) * (4 - r)) (Real.exp (-s) * (s - 5)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    convert h1.fun_mul (by simpa using (hasDerivAt_const s (4 : ℝ)).fun_sub (hasDerivAt_id s))
      using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_exp.comp continuous_neg).mul
      (continuous_id.sub continuous_const)).intervalIntegrable _ _)]; norm_num

/-- The antipodal feedback diffusion `(openDiskTrajectory, 0, firstExitTime (ball 0 2) ...)` is
admissible for the open-disk quadratic HJB problem under `rademacherProbMeasure`. -/
theorem isAdmissibleExitDiffusion_openDisk :
    IsAdmissibleExitDiffusion openDiskDrift openDiskDispersion openDiskCost 0 1
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) Set.univ openDiskValue rademacherProbMeasure
      0 openDiskTrajectory (fun _ _ ↦ 0)
      (firstExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) openDiskTrajectory) := by
  set τ : Bool → ℝ≥0∞ :=
    firstExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) openDiskTrajectory
  have hτ : ∀ ε : Bool, τ ε = ENNReal.ofReal 4 := firstExitTime_openDiskTrajectory
  refine ⟨Eventually.of_forall fun ε ↦ by simp [openDiskTrajectory_apply],
    Eventually.of_forall fun ε s hs ↦ ⟨mem_of_lt_firstExitTime hs.1 hs.2, trivial⟩,
    Eventually.of_forall fun ε _ ↦ ?_, ?_, Eventually.of_forall fun ε ↦ ?_,
    Integrable.of_finite, Integrable.of_finite,
    fun _ _ ↦ ⟨Integrable.of_finite, Integrable.of_finite,
      Measurable.aestronglyMeasurable (measurable_of_countable _)⟩, fun T hT ↦ ?_⟩
  · rw [hτ ε, ENNReal.toReal_ofReal (by norm_num),
      frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num), Metric.mem_sphere,
      dist_zero_right]
    nlinarith [norm_nonneg (openDiskTrajectory 4 ε),
      show ‖openDiskTrajectory 4 ε‖ ^ 2 = 4 by rw [norm_sq_openDiskTrajectory]; norm_num]
  · rw [satisfiesExitTransversality_iff]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (4 : ℝ)).mono fun T hT ↦ ?_)
    have hnot : ∀ ε : Bool, ¬ ENNReal.ofReal (max T 0) < τ ε := fun ε ↦ by
      rw [hτ ε, max_eq_left (by linarith)]; exact not_lt.2 (ENNReal.ofReal_le_ofReal hT)
    dsimp only; simp_rw [hnot]; simp
  · rw [exitInterval_eq_Ico (by rw [hτ]; exact ENNReal.ofReal_ne_top), hτ ε,
      ENNReal.toReal_ofReal (by norm_num),
      show (fun s : ℝ ↦ Real.exp (-1 * s) * openDiskCost (openDiskTrajectory s ε) 0) =
        fun s ↦ Real.exp (-1 * s) * (5 - max s 0) by
        ext s; rw [openDiskCost_apply, norm_sq_openDiskTrajectory]; ring]
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub (continuous_id.max continuous_const))).continuousOn.integrableOn_Icc)
      |>.mono_set Set.Ico_subset_Icc_self
  · refine ⟨fun _ _ _ ↦ 0, fun t ht ε ↦ ?_, Integrable.of_finite, by simp,
      Eventually.of_forall fun ε ↦ ?_⟩
    · rw [intervalIntegral_stoppedGeneratorDrift_eq ht.1 ε]
      have hu0 : 0 ≤ stoppedTime τ t ε := stoppedTime_nonneg τ t ε
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.exp (-s) * (s - 5)) fun s hs ↦ by
          rw [Set.uIcc_of_le hu0] at hs
          rw [homEllipticOp_openDiskTrajectory, max_eq_left hs.1, neg_one_mul],
        integral_exp_sub_five, stoppedDiscountedValue_apply, stoppedDiscountedValue_zero,
        openDiskValue_apply, openDiskValue_apply, norm_sq_openDiskTrajectory,
        norm_sq_openDiskTrajectory, max_eq_left hu0]
      simp only [max_self, sub_zero, neg_one_mul, add_zero]; ring
    · have hI : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-1 * s) *
          homEllipticOp openDiskDrift openDiskDispersion 1 0 openDiskValue (openDiskTrajectory s ε))
          volume 0 (stoppedTime τ T ε) := by
        simp_rw [homEllipticOp_openDiskTrajectory]
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((continuous_id.max continuous_const).sub continuous_const)).intervalIntegrable _ _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (stoppedTime_nonneg τ T ε),
        ← integrable_indicator_iff measurableSet_Ioc] at hI
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT,
        ← integrable_indicator_iff measurableSet_Ioc]
      exact hI.congr (indicator_stoppedGeneratorDrift_ae_eq (b := openDiskDrift)
        (Φ := openDiskDispersion) (γ := 1) (Q := openDiskValue) (X := openDiskTrajectory)
        (α := fun _ _ ↦ 0) (τ := τ) hT ε).symm

/-- The open-disk quadratic HJB solution attains optimal expected discounted exit cost `Q₀(0) = 4`
along the antipodal exit trajectory under `rademacherProbMeasure`. -/
theorem openDiskValue_zero_eq_expectedDiscountedExitCost :
    openDiskValue 0 = 4 ∧ openDiskValue 0 = expectedDiscountedExitCost rademacherProbMeasure
      openDiskCost 0 1 openDiskTrajectory (fun _ _ ↦ 0)
      (firstExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) openDiskTrajectory) :=
  ⟨by simp [openDiskValue_apply], eq_expectedDiscountedExitCost_of_isClassicalExitHJBSolution
    isClassicalExitHJBSolution_openDisk isAdmissibleExitDiffusion_openDisk⟩

end OpenDiskRealization

end ProbabilityTheory

end
