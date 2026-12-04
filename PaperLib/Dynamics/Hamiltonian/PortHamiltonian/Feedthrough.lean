module

public import PaperLib.Dynamics.Hamiltonian.PortHamiltonian.EuclidCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.Gradient

/-!
# State-Dependent Port-Hamiltonian Systems with Feedthrough and Willems Passivity

This module develops the continuous-time state-dependent port-Hamiltonian framework with direct
port feedthrough on finite-dimensional real Euclidean spaces `EuclideanSpace ℝ n` under standard
Lean axioms:

1. **Structural regularity and passivity conditions (`IsStateDepPortHamiltonian`)**:
   requires the storage Hamiltonian `H : EuclideanSpace ℝ n → ℝ` to be `C¹` and pointwise
   nonnegative, the interconnection matrix `J(x)` to be skew-symmetric, the dissipation matrix
   `R(x)` to be symmetric positive semidefinite, and the symmetric part `D + Dᵀ` of the
   feedthrough matrix `D` to be positive semidefinite, together with closure under
   structure-preserving block interconnection (`IsStateDepPortHamiltonian.interconnect`).
2. **State dynamics, collocated port outputs, and trajectories**:
   defines the perturbed state drift `phStateDrift`, the collocated port output `phPortOutput`,
   the affine offset port output `phOffsetPortOutput`, and the ODE trajectory predicate
   `IsPHTrajectoryOn`.
3. **Instantaneous power balance and integral Willems passivity**:
   proves directional and time derivatives of `H` along perturbed and unperturbed trajectories,
   pointwise power-balance identities (`ph_power_balance_unperturbed`, `ph_power_balance_offset`,
   `ph_power_balance_offset_expanded`), instantaneous dissipation bounds
   `deriv (H ∘ x) t ≤ ⟪y(t), u(t)⟫_ℝ` and their shifted counterparts, the exact integral
   energy-dissipation balance on `[t₀, t₁]`, integral Willems passivity inequalities
   `H(x(t₁)) - H(x(t₀)) ≤ ∫ t in t₀..t₁, ⟪y(t), u(t)⟫_ℝ`, available-storage lower bounds,
   zero-input energy decay, `Fin k` / `Fin l` specializations, and non-degenerate positive and
   negative witness theorems.
-/

public section

open InnerProductSpace Matrix MeasureTheory intervalIntegral
open scoped Gradient

namespace PaperLib.Dynamics

section StateDepPortHamiltonianDefs
variable {n m : Type*} [Fintype n]

/-- Structural conditions for a state-dependent feedthrough port-Hamiltonian representation:
`H` is `C¹` and nonnegative, `J(x)` is skew-symmetric, `R(x)` is symmetric positive semidefinite,
and `D + Dᵀ` is positive semidefinite. -/
def IsStateDepPortHamiltonian (J R : EuclideanSpace ℝ n → Matrix n n ℝ) (D : Matrix m m ℝ)
    (H : EuclideanSpace ℝ n → ℝ) : Prop :=
  ContDiff ℝ 1 H ∧ (∀ x, 0 ≤ H x) ∧ (∀ x, (J x)ᵀ = -J x) ∧
    (∀ x, (R x).PosSemidef) ∧ (D + Dᵀ).PosSemidef

/-- Definitional unfolding of `IsStateDepPortHamiltonian`. -/
theorem isStateDepPortHamiltonian_def (J R : EuclideanSpace ℝ n → Matrix n n ℝ)
    (D : Matrix m m ℝ) (H : EuclideanSpace ℝ n → ℝ) :
    IsStateDepPortHamiltonian J R D H =
      (ContDiff ℝ 1 H ∧ (∀ x, 0 ≤ H x) ∧ (∀ x, (J x)ᵀ = -J x) ∧
        (∀ x, (R x).PosSemidef) ∧ (D + Dᵀ).PosSemidef) := by rfl

/-- Equivalence characterization of `IsStateDepPortHamiltonian`. -/
theorem isStateDepPortHamiltonian_iff
    {J R : EuclideanSpace ℝ n → Matrix n n ℝ} {D : Matrix m m ℝ} {H : EuclideanSpace ℝ n → ℝ} :
    IsStateDepPortHamiltonian J R D H ↔
      ContDiff ℝ 1 H ∧ (∀ x, 0 ≤ H x) ∧ (∀ x, (J x)ᵀ = -J x) ∧
        (∀ x, (R x).PosSemidef) ∧ (D + Dᵀ).PosSemidef := by rfl

namespace IsStateDepPortHamiltonian
section Projections
variable {J R : EuclideanSpace ℝ n → Matrix n n ℝ} {D : Matrix m m ℝ} {H : EuclideanSpace ℝ n → ℝ}

/-- Continuous differentiability (`C¹`) of `H`. -/
theorem contDiff (h : IsStateDepPortHamiltonian J R D H) : ContDiff ℝ 1 H := h.1

/-- Pointwise nonnegativity of `H`. -/
theorem hamiltonian_nonneg (h : IsStateDepPortHamiltonian J R D H) (x : EuclideanSpace ℝ n) :
    0 ≤ H x := h.2.1 x

/-- Skew-symmetry `(J x)ᵀ = -J x` of the interconnection matrix. -/
theorem skewSymm (h : IsStateDepPortHamiltonian J R D H) (x : EuclideanSpace ℝ n) :
    (J x)ᵀ = -J x := h.2.2.1 x

/-- Positive semidefiniteness of `R x`. -/
theorem posSemidef_R (h : IsStateDepPortHamiltonian J R D H) (x : EuclideanSpace ℝ n) :
    (R x).PosSemidef := h.2.2.2.1 x

/-- Symmetry `(R x)ᵀ = R x` of the real positive semidefinite damping matrix `R x`. -/
theorem symm_R (h : IsStateDepPortHamiltonian J R D H) (x : EuclideanSpace ℝ n) : (R x)ᵀ = R x := by
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    (h.posSemidef_R x).isHermitian

/-- Positive semidefiniteness of `D + Dᵀ`. -/
theorem posSemidef_feedthrough (h : IsStateDepPortHamiltonian J R D H) :
    (D + Dᵀ).PosSemidef := h.2.2.2.2

/-- Differentiability of `H` across the state space. -/
theorem differentiable (h : IsStateDepPortHamiltonian J R D H) :
    Differentiable ℝ H := h.contDiff.differentiable one_ne_zero

/-- Continuity of the Riesz gradient `∇ H` across the state space. -/
theorem continuous_gradient (h : IsStateDepPortHamiltonian J R D H) :
    Continuous (∇ H) := h.contDiff.continuous_gradient one_ne_zero

end Projections

omit [Fintype n] in
/-- Structure-preserving interconnection of two state-dependent port-Hamiltonian systems on
`EuclideanSpace ℝ (n₁ ⊕ n₂)` with coupling `K` and feedthrough `D`. -/
theorem interconnect {n₁ n₂ m₁ m₂ : Type*} [Fintype n₁] [Fintype n₂]
    {J₁ R₁ : EuclideanSpace ℝ n₁ → Matrix n₁ n₁ ℝ} {D₁ : Matrix m₁ m₁ ℝ}
    {H₁ : EuclideanSpace ℝ n₁ → ℝ}
    {J₂ R₂ : EuclideanSpace ℝ n₂ → Matrix n₂ n₂ ℝ} {D₂ : Matrix m₂ m₂ ℝ}
    {H₂ : EuclideanSpace ℝ n₂ → ℝ}
    (K : EuclideanSpace ℝ (n₁ ⊕ n₂) → Matrix n₁ n₂ ℝ)
    {D : Matrix m m ℝ} (hD : (D + Dᵀ).PosSemidef)
    (h₁ : IsStateDepPortHamiltonian J₁ R₁ D₁ H₁) (h₂ : IsStateDepPortHamiltonian J₂ R₂ D₂ H₂) :
    IsStateDepPortHamiltonian
      (fun x ↦ Matrix.fromBlocks (J₁ (euclidSumFst x)) (K x) (-(K x)ᵀ) (J₂ (euclidSumSnd x)))
      (fun x ↦ Matrix.fromBlocks (R₁ (euclidSumFst x)) 0 0 (R₂ (euclidSumSnd x))) D
      (fun x ↦ H₁ (euclidSumFst x) + H₂ (euclidSumSnd x)) :=
  ⟨contDiff_add_sum h₁.contDiff h₂.contDiff,
    fun x ↦ add_nonneg (h₁.hamiltonian_nonneg (euclidSumFst x))
      (h₂.hamiltonian_nonneg (euclidSumSnd x)),
    fun x ↦ skewSymm_fromBlocks (K x) (h₁.skewSymm (euclidSumFst x))
      (h₂.skewSymm (euclidSumSnd x)),
    fun x ↦ posSemidef_fromBlocks_zero (h₁.posSemidef_R (euclidSumFst x))
      (h₂.posSemidef_R (euclidSumSnd x)), hD⟩

end IsStateDepPortHamiltonian
end StateDepPortHamiltonianDefs

section StateDepPortHamiltonian
variable {n m : Type*} [Fintype n] [Fintype m]

/-- State drift `(J(x) - R(x)) ∇H(x) + B u + d` of a state-dependent port-Hamiltonian system. -/
noncomputable def phStateDrift (J R : EuclideanSpace ℝ n → Matrix n n ℝ) (B : Matrix n m ℝ)
    (H : EuclideanSpace ℝ n → ℝ) (d : EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  euclidMulVec (J x - R x) (∇ H x) + euclidMulVec B u + d

/-- Definitional unfolding of `phStateDrift`. -/
theorem phStateDrift_def (J R : EuclideanSpace ℝ n → Matrix n n ℝ) (B : Matrix n m ℝ)
    (H : EuclideanSpace ℝ n → ℝ) (d : EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    phStateDrift J R B H d x u = euclidMulVec (J x - R x) (∇ H x) + euclidMulVec B u + d := by rfl

/-- Unperturbed state drift (`d = 0`). -/
@[simp] theorem phStateDrift_zero_disturbance (J R : EuclideanSpace ℝ n → Matrix n n ℝ)
    (B : Matrix n m ℝ) (H : EuclideanSpace ℝ n → ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    phStateDrift J R B H 0 x u = euclidMulVec (J x - R x) (∇ H x) + euclidMulVec B u := by
  rw [phStateDrift_def, add_zero]

/-- Collocated port output `y = Bᵀ ∇H(x) + D u` with feedthrough matrix `D`. -/
noncomputable def phPortOutput (B : Matrix n m ℝ) (D : Matrix m m ℝ) (H : EuclideanSpace ℝ n → ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  euclidMulVec Bᵀ (∇ H x) + euclidMulVec D u

/-- Definitional unfolding of `phPortOutput`. -/
theorem phPortOutput_def (B : Matrix n m ℝ) (D : Matrix m m ℝ) (H : EuclideanSpace ℝ n → ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    phPortOutput B D H x u = euclidMulVec Bᵀ (∇ H x) + euclidMulVec D u := by rfl

/-- Port output with zero feedthrough (`D = 0`). -/
@[simp] theorem phPortOutput_zero_feedthrough (B : Matrix n m ℝ) (H : EuclideanSpace ℝ n → ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    phPortOutput B 0 H x u = euclidMulVec Bᵀ (∇ H x) := by
  rw [phPortOutput_def, euclidMulVec_zero_left, add_zero]

/-- Affine port output `y = Bᵀ ∇H(x) + D u + d₂` incorporating a constant output offset `d₂`. -/
noncomputable def phOffsetPortOutput (B : Matrix n m ℝ) (D : Matrix m m ℝ)
    (H : EuclideanSpace ℝ n → ℝ) (d₂ : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  phPortOutput B D H x u + d₂

/-- Definitional unfolding of `phOffsetPortOutput`. -/
theorem phOffsetPortOutput_def (B : Matrix n m ℝ) (D : Matrix m m ℝ) (H : EuclideanSpace ℝ n → ℝ)
    (d₂ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    phOffsetPortOutput B D H d₂ x u = phPortOutput B D H x u + d₂ := by rfl

/-- Offset port output with `d₂ = 0` reduces to `phPortOutput`. -/
@[simp] theorem phOffsetPortOutput_zero (B : Matrix n m ℝ) (D : Matrix m m ℝ)
    (H : EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    phOffsetPortOutput B D H 0 x u = phPortOutput B D H x u := by
  rw [phOffsetPortOutput_def, add_zero]

/-- Predicate that `x : ℝ → EuclideanSpace ℝ n` solves the port-Hamiltonian ODE on `s`. -/
def IsPHTrajectoryOn (J R : EuclideanSpace ℝ n → Matrix n n ℝ) (B : Matrix n m ℝ)
    (H : EuclideanSpace ℝ n → ℝ) (d : EuclideanSpace ℝ n)
    (x : ℝ → EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (phStateDrift J R B H d (x t) (u t)) t

/-- Definitional unfolding of `IsPHTrajectoryOn`. -/
theorem isPHTrajectoryOn_def (J R : EuclideanSpace ℝ n → Matrix n n ℝ) (B : Matrix n m ℝ)
    (H : EuclideanSpace ℝ n → ℝ) (d : EuclideanSpace ℝ n)
    (x : ℝ → EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m) (s : Set ℝ) :
    IsPHTrajectoryOn J R B H d x u s =
      ∀ t ∈ s, HasDerivAt x (phStateDrift J R B H d (x t) (u t)) t := by rfl

section Passivity
variable {J R : EuclideanSpace ℝ n → Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix m m ℝ}
  {H : EuclideanSpace ℝ n → ℝ} {d : EuclideanSpace ℝ n}
  {x : ℝ → EuclideanSpace ℝ n} {u : ℝ → EuclideanSpace ℝ m}

/-- Equivalence characterization of `IsPHTrajectoryOn`. -/
theorem isPHTrajectoryOn_iff {s : Set ℝ} :
    IsPHTrajectoryOn J R B H d x u s ↔
      ∀ t ∈ s, HasDerivAt x (phStateDrift J R B H d (x t) (u t)) t := by rfl

/-- Monotonicity of `IsPHTrajectoryOn` under shrinking `s`. -/
theorem IsPHTrajectoryOn.mono {s s' : Set ℝ}
    (htraj : IsPHTrajectoryOn J R B H d x u s) (hsub : s' ⊆ s) :
    IsPHTrajectoryOn J R B H d x u s' := fun t ht ↦ htraj t (hsub ht)

/-- Any trajectory satisfying `IsPHTrajectoryOn` on `s` is continuous on `s`. -/
theorem IsPHTrajectoryOn.continuousOn {s : Set ℝ}
    (htraj : IsPHTrajectoryOn J R B H d x u s) : ContinuousOn x s :=
  fun t ht ↦ (htraj t ht).continuousAt.continuousWithinAt

/-- Directional derivative of `H` along `phStateDrift` when `J(x₀)` is skew-symmetric. -/
theorem inner_gradH_phStateDrift (B : Matrix n m ℝ) (H : EuclideanSpace ℝ n → ℝ)
    (d : EuclideanSpace ℝ n) (x₀ : EuclideanSpace ℝ n) (u₀ : EuclideanSpace ℝ m)
    (hJ : (J x₀)ᵀ = -J x₀) :
    ⟪∇ H x₀, phStateDrift J R B H d x₀ u₀⟫_ℝ =
      -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪∇ H x₀, euclidMulVec B u₀⟫_ℝ +
        ⟪∇ H x₀, d⟫_ℝ := by
  rw [phStateDrift_def, euclidMulVec_sub_left, inner_add_right, inner_add_right, inner_sub_right,
    inner_euclidMulVec_skewSymm_self hJ, zero_sub]

/-- Time derivative of the Hamiltonian `H` along a perturbed trajectory (`d` arbitrary). -/
theorem hasDerivAt_hamiltonian_perturbed {s : Set ℝ}
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H d x u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ H (x τ))
      (-⟪∇ H (x t), euclidMulVec (R (x t)) (∇ H (x t))⟫_ℝ +
        ⟪∇ H (x t), euclidMulVec B (u t)⟫_ℝ + ⟪∇ H (x t), d⟫_ℝ) t := by
  have hgrad : HasFDerivAt H (toDual ℝ (EuclideanSpace ℝ n) (∇ H (x t))) (x t) :=
    (hPH.differentiable (x t)).hasGradientAt.hasFDerivAt
  have hcomp : HasDerivAt (fun τ ↦ H (x τ))
      (toDual ℝ (EuclideanSpace ℝ n) (∇ H (x t)) (phStateDrift J R B H d (x t) (u t))) t :=
    hgrad.comp_hasDerivAt t (htraj t ht)
  rwa [toDual_apply_apply,
    inner_gradH_phStateDrift B H d (x t) (u t) (hPH.skewSymm (x t))] at hcomp

/-- Time derivative of the Hamiltonian `H` along an unperturbed trajectory (`d = 0`). -/
theorem hasDerivAt_hamiltonian_unperturbed {s : Set ℝ}
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ H (x τ))
      (-⟪∇ H (x t), euclidMulVec (R (x t)) (∇ H (x t))⟫_ℝ +
        ⟪∇ H (x t), euclidMulVec B (u t)⟫_ℝ) t := by
  simpa only [inner_zero_right, add_zero] using hasDerivAt_hamiltonian_perturbed hPH htraj ht

/-- Unperturbed pointwise power-balance identity expressing $\langle \nabla H(x_0), B u_0\rangle$
via $y = B^\top \nabla H(x_0) + D u_0$ and $\frac{1}{2}\langle u_0, (D + D^\top) u_0\rangle$. -/
theorem ph_power_balance_unperturbed (R : EuclideanSpace ℝ n → Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix m m ℝ) (H : EuclideanSpace ℝ n → ℝ)
    (x₀ : EuclideanSpace ℝ n) (u₀ : EuclideanSpace ℝ m) :
    -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪∇ H x₀, euclidMulVec B u₀⟫_ℝ =
      -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪phPortOutput B D H x₀ u₀, u₀⟫_ℝ -
        (1 / 2 : ℝ) * ⟪u₀, euclidMulVec (D + Dᵀ) u₀⟫_ℝ := by
  rw [phPortOutput_def, inner_add_left, ← inner_euclidMulVec_right B (∇ H x₀) u₀,
    inner_euclidMulVec_symmPart D u₀]; ring

/-- Perturbed pointwise power-balance identity with state disturbance `d` and output offset `d₂`. -/
theorem ph_power_balance_offset (R : EuclideanSpace ℝ n → Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix m m ℝ) (H : EuclideanSpace ℝ n → ℝ)
    (d : EuclideanSpace ℝ n) (d₂ : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) (u₀ : EuclideanSpace ℝ m) :
    -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪∇ H x₀, euclidMulVec B u₀⟫_ℝ + ⟪∇ H x₀, d⟫_ℝ =
      -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪phOffsetPortOutput B D H d₂ x₀ u₀ - d₂, u₀⟫_ℝ -
        (1 / 2 : ℝ) * ⟪u₀, euclidMulVec (D + Dᵀ) u₀⟫_ℝ + ⟪∇ H x₀, d⟫_ℝ := by
  rw [phOffsetPortOutput_def, add_sub_cancel_right, ← ph_power_balance_unperturbed R B D H x₀ u₀]

/-- Expanded form of `ph_power_balance_offset` separating `⟪d₂, u₀⟫_ℝ`. -/
theorem ph_power_balance_offset_expanded (R : EuclideanSpace ℝ n → Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix m m ℝ) (H : EuclideanSpace ℝ n → ℝ)
    (d : EuclideanSpace ℝ n) (d₂ : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) (u₀ : EuclideanSpace ℝ m) :
    -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪∇ H x₀, euclidMulVec B u₀⟫_ℝ + ⟪∇ H x₀, d⟫_ℝ =
      -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪phOffsetPortOutput B D H d₂ x₀ u₀, u₀⟫_ℝ -
        ⟪d₂, u₀⟫_ℝ - (1 / 2 : ℝ) * ⟪u₀, euclidMulVec (D + Dᵀ) u₀⟫_ℝ + ⟪∇ H x₀, d⟫_ℝ := by
  rw [ph_power_balance_offset R B D H d d₂ x₀ u₀, inner_sub_left]; ring

/-- Time derivative of `H` along an unperturbed trajectory written in terms of port supply and
state/feedthrough dissipation. -/
theorem hasDerivAt_hamiltonian_power_balance_unperturbed {s : Set ℝ}
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ H (x τ))
      (-⟪∇ H (x t), euclidMulVec (R (x t)) (∇ H (x t))⟫_ℝ +
        ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ -
        (1 / 2 : ℝ) * ⟪u t, euclidMulVec (D + Dᵀ) (u t)⟫_ℝ) t := by
  rw [← ph_power_balance_unperturbed R B D H (x t) (u t)]
  exact hasDerivAt_hamiltonian_unperturbed hPH htraj ht

/-- Algebraic passivity rate bound `-⟪∇H, R ∇H⟫ + ⟪∇H, B u⟫ ≤ ⟪y, u⟫`. -/
theorem ph_rate_le_supply_unperturbed (B : Matrix n m ℝ)
    (hPH : IsStateDepPortHamiltonian J R D H) (x₀ : EuclideanSpace ℝ n) (u₀ : EuclideanSpace ℝ m) :
    -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪∇ H x₀, euclidMulVec B u₀⟫_ℝ ≤
      ⟪phPortOutput B D H x₀ u₀, u₀⟫_ℝ := by
  rw [ph_power_balance_unperturbed R B D H x₀ u₀]
  have hR := inner_euclidMulVec_posSemidef_nonneg (hPH.posSemidef_R x₀) (∇ H x₀)
  have hD := inner_euclidMulVec_posSemidef_nonneg hPH.posSemidef_feedthrough u₀
  linarith

private theorem ph_rate_le_shifted_supply (B : Matrix n m ℝ) (d : EuclideanSpace ℝ n)
    (d₂ : EuclideanSpace ℝ m) (hPH : IsStateDepPortHamiltonian J R D H)
    (x₀ : EuclideanSpace ℝ n) (u₀ : EuclideanSpace ℝ m) :
    -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪∇ H x₀, euclidMulVec B u₀⟫_ℝ + ⟪∇ H x₀, d⟫_ℝ ≤
      ⟪phOffsetPortOutput B D H d₂ x₀ u₀ - d₂, u₀⟫_ℝ + ⟪∇ H x₀, d⟫_ℝ := by
  rw [ph_power_balance_offset R B D H d d₂ x₀ u₀]
  have hR := inner_euclidMulVec_posSemidef_nonneg (hPH.posSemidef_R x₀) (∇ H x₀)
  have hD := inner_euclidMulVec_posSemidef_nonneg hPH.posSemidef_feedthrough u₀
  linarith

/-- Instantaneous differential dissipation inequality $\dot{H}(t) \le y(t)^\top u(t)$ (`d = 0`). -/
theorem deriv_hamiltonian_le_supply_unperturbed {s : Set ℝ}
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u s) {t : ℝ} (ht : t ∈ s) :
    deriv (fun τ ↦ H (x τ)) t ≤ ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ := by
  rw [(hasDerivAt_hamiltonian_unperturbed hPH htraj ht).deriv]
  exact ph_rate_le_supply_unperturbed B hPH (x t) (u t)

/-- Instantaneous differential dissipation inequality with state disturbance `d` and output
offset `d₂`. -/
theorem deriv_hamiltonian_le_shifted_supply {s : Set ℝ} (d₂ : EuclideanSpace ℝ m)
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H d x u s) {t : ℝ} (ht : t ∈ s) :
    deriv (fun τ ↦ H (x τ)) t ≤
      ⟪phOffsetPortOutput B D H d₂ (x t) (u t) - d₂, u t⟫_ℝ + ⟪∇ H (x t), d⟫_ℝ := by
  rw [(hasDerivAt_hamiltonian_perturbed hPH htraj ht).deriv]
  exact ph_rate_le_shifted_supply B d d₂ hPH (x t) (u t)

/-- Exact integral energy-dissipation balance on `[t₀, t₁]` (`d = 0`). -/
theorem hamiltonian_sub_eq_integral_supply_sub_dissipation {t₀ t₁ : ℝ}
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u (Set.uIcc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ) volume t₀ t₁)
    (hdissR : IntervalIntegrable
      (fun t ↦ ⟪∇ H (x t), euclidMulVec (R (x t)) (∇ H (x t))⟫_ℝ) volume t₀ t₁)
    (hdissD : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * ⟪u t, euclidMulVec (D + Dᵀ) (u t)⟫_ℝ) volume t₀ t₁) :
    H (x t₁) - H (x t₀) =
      (∫ t in t₀..t₁, ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ) -
        (∫ t in t₀..t₁, ⟪∇ H (x t), euclidMulVec (R (x t)) (∇ H (x t))⟫_ℝ) -
        ∫ t in t₀..t₁, (1 / 2 : ℝ) * ⟪u t, euclidMulVec (D + Dᵀ) (u t)⟫_ℝ := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt (fun τ ↦ H (x τ))
      ((⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ -
        ⟪∇ H (x t), euclidMulVec (R (x t)) (∇ H (x t))⟫_ℝ) -
        (1 / 2 : ℝ) * ⟪u t, euclidMulVec (D + Dᵀ) (u t)⟫_ℝ) t := fun t ht ↦ by
    convert hasDerivAt_hamiltonian_power_balance_unperturbed hPH htraj ht using 1; ring
  rw [← integral_sub hsup hdissR, ← integral_sub (hsup.sub hdissR) hdissD]
  exact (integral_eq_sub_of_hasDerivAt hderiv ((hsup.sub hdissR).sub hdissD)).symm

/-- Integral Willems passivity inequality on `[t₀, t₁]` (`t₀ ≤ t₁`, `d = 0`). -/
theorem hamiltonian_sub_le_integral_supply {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u (Set.Icc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ) volume t₀ t₁) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ := by
  have hcontH : ContinuousOn (fun t ↦ H (x t)) (Set.Icc t₀ t₁) :=
    hPH.contDiff.continuous.comp_continuousOn htraj.continuousOn
  have hsupIcc : IntegrableOn (fun t ↦ ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ) (Set.Icc t₀ t₁) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht eNorm_ne_top).mp hsup
  exact sub_le_integral_of_hasDeriv_right_of_le ht hcontH
    (fun t ht' ↦ (hasDerivAt_hamiltonian_unperturbed hPH htraj
      (Set.Ioo_subset_Icc_self ht')).hasDerivWithinAt)
    hsupIcc (fun t _ ↦ ph_rate_le_supply_unperturbed B hPH (x t) (u t))

/-- Integral Willems passivity inequality on `[t₀, t₁]` (`t₀ ≤ t₁`, `d = 0`) for continuous `u`. -/
theorem hamiltonian_sub_le_integral_supply_of_continuous {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u (Set.Icc t₀ t₁))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ := by
  have hgrad : ContinuousOn (fun t ↦ ∇ H (x t)) (Set.Icc t₀ t₁) :=
    hPH.continuous_gradient.comp_continuousOn htraj.continuousOn
  have hy : ContinuousOn (fun t ↦ phPortOutput B D H (x t) (u t)) (Set.Icc t₀ t₁) :=
    ((continuous_euclidMulVec Bᵀ).comp_continuousOn hgrad).add
      ((continuous_euclidMulVec D).comp_continuousOn hu)
  exact hamiltonian_sub_le_integral_supply ht hPH htraj
    ((hy.inner hu).intervalIntegrable_of_Icc ht)

/-- Integral shifted passivity inequality on `[t₀, t₁]` (`t₀ ≤ t₁`) with disturbance `d` and
output offset `d₂`. -/
theorem hamiltonian_sub_le_integral_shifted_supply {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (d₂ : EuclideanSpace ℝ m) (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H d x u (Set.Icc t₀ t₁))
    (hsup : IntervalIntegrable
      (fun t ↦ ⟪phOffsetPortOutput B D H d₂ (x t) (u t) - d₂, u t⟫_ℝ + ⟪∇ H (x t), d⟫_ℝ)
      volume t₀ t₁) :
    H (x t₁) - H (x t₀) ≤
      ∫ t in t₀..t₁, ⟪phOffsetPortOutput B D H d₂ (x t) (u t) - d₂, u t⟫_ℝ + ⟪∇ H (x t), d⟫_ℝ := by
  have hcontH : ContinuousOn (fun t ↦ H (x t)) (Set.Icc t₀ t₁) :=
    hPH.contDiff.continuous.comp_continuousOn htraj.continuousOn
  have hsupIcc : IntegrableOn
      (fun t ↦ ⟪phOffsetPortOutput B D H d₂ (x t) (u t) - d₂, u t⟫_ℝ + ⟪∇ H (x t), d⟫_ℝ)
      (Set.Icc t₀ t₁) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht eNorm_ne_top).mp hsup
  exact sub_le_integral_of_hasDeriv_right_of_le ht hcontH
    (fun t ht' ↦ (hasDerivAt_hamiltonian_perturbed hPH htraj
      (Set.Ioo_subset_Icc_self ht')).hasDerivWithinAt)
    hsupIcc (fun t _ ↦ ph_rate_le_shifted_supply B d d₂ hPH (x t) (u t))

/-- Integral shifted passivity inequality on `[t₀, t₁]` (`t₀ ≤ t₁`) for continuous input `u`. -/
theorem hamiltonian_sub_le_integral_shifted_supply_of_continuous {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (d₂ : EuclideanSpace ℝ m) (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H d x u (Set.Icc t₀ t₁))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) :
    H (x t₁) - H (x t₀) ≤
      ∫ t in t₀..t₁, ⟪phOffsetPortOutput B D H d₂ (x t) (u t) - d₂, u t⟫_ℝ + ⟪∇ H (x t), d⟫_ℝ := by
  have hgrad : ContinuousOn (fun t ↦ ∇ H (x t)) (Set.Icc t₀ t₁) :=
    hPH.continuous_gradient.comp_continuousOn htraj.continuousOn
  have hy : ContinuousOn (fun t ↦ phOffsetPortOutput B D H d₂ (x t) (u t) -
    d₂) (Set.Icc t₀ t₁) := by
    have heq : (fun t ↦ phOffsetPortOutput B D H d₂ (x t) (u t) - d₂) =
        (fun t ↦ phPortOutput B D H (x t) (u t)) := by
      ext t; rw [phOffsetPortOutput_def, add_sub_cancel_right]
    rw [heq]
    exact ((continuous_euclidMulVec Bᵀ).comp_continuousOn hgrad).add
      ((continuous_euclidMulVec D).comp_continuousOn hu)
  exact hamiltonian_sub_le_integral_shifted_supply ht d₂ hPH htraj
    (((hy.inner hu).add (hgrad.inner continuousOn_const)).intervalIntegrable_of_Icc ht)

/-- Available-storage lower bound `-H(x(t₀)) ≤ ∫ t in t₀..t₁, ⟪y(t), u(t)⟫_ℝ` (`d = 0`). -/
theorem neg_hamiltonian_le_integral_supply {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u (Set.Icc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ) volume t₀ t₁) :
    -H (x t₀) ≤ ∫ t in t₀..t₁, ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ := by
  linarith [hamiltonian_sub_le_integral_supply ht hPH htraj hsup, hPH.hamiltonian_nonneg (x t₁)]

/-- Available-storage lower bound for continuous port input `u`. -/
theorem neg_hamiltonian_le_integral_supply_of_continuous {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u (Set.Icc t₀ t₁))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) :
    -H (x t₀) ≤ ∫ t in t₀..t₁, ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ := by
  linarith [hamiltonian_sub_le_integral_supply_of_continuous ht hPH htraj hu,
    hPH.hamiltonian_nonneg (x t₁)]

/-- Zero-input Lyapunov energy decay: when `u(t) = 0` on `[t₀, t₁]` and `d = 0`,
`H(x(t₁)) ≤ H(x(t₀))`. -/
theorem hamiltonian_le_of_zero_input {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u (Set.Icc t₀ t₁))
    (hu : ∀ t ∈ Set.Icc t₀ t₁, u t = 0) : H (x t₁) ≤ H (x t₀) := by
  have hsup0 : ∀ t ∈ Set.uIcc t₀ t₁, ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ = 0 := by
    intro t ht'; rw [Set.uIcc_of_le ht] at ht'; rw [hu t ht', inner_zero_right]
  have hsup : IntervalIntegrable
      (fun t ↦ ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ) volume t₀ t₁ :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht' ↦
      (hsup0 t (Set.uIoc_subset_uIcc ht')).symm
  have hint0 : ∫ t in t₀..t₁, ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ = 0 := by
    rw [integral_congr fun t ht' ↦ hsup0 t ht', intervalIntegral.integral_zero]
  linarith [hamiltonian_sub_le_integral_supply ht hPH htraj hsup]

end Passivity
end StateDepPortHamiltonian

section FinPortHamiltonian
variable {k l : ℕ}
  {J R : EuclideanSpace ℝ (Fin k) → Matrix (Fin k) (Fin k) ℝ}
  {B : Matrix (Fin k) (Fin l) ℝ} {D : Matrix (Fin l) (Fin l) ℝ}
  {H : EuclideanSpace ℝ (Fin k) → ℝ}
  {x : ℝ → EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin l)}

/-- `Fin k` / `Fin l` specialization of `hasDerivAt_hamiltonian_unperturbed`. -/
theorem hasDerivAt_hamiltonian_unperturbed_fin {s : Set ℝ}
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ H (x τ))
      (-⟪∇ H (x t), euclidMulVec (R (x t)) (∇ H (x t))⟫_ℝ +
        ⟪∇ H (x t), euclidMulVec B (u t)⟫_ℝ) t :=
  hasDerivAt_hamiltonian_unperturbed hPH htraj ht

/-- `Fin k` / `Fin l` specialization of `ph_power_balance_unperturbed`. -/
theorem ph_power_balance_unperturbed_fin
    (R : EuclideanSpace ℝ (Fin k) → Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin l) ℝ) (D : Matrix (Fin l) (Fin l) ℝ)
    (H : EuclideanSpace ℝ (Fin k) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin k)) (u₀ : EuclideanSpace ℝ (Fin l)) :
    -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪∇ H x₀, euclidMulVec B u₀⟫_ℝ =
      -⟪∇ H x₀, euclidMulVec (R x₀) (∇ H x₀)⟫_ℝ + ⟪phPortOutput B D H x₀ u₀, u₀⟫_ℝ -
        (1 / 2 : ℝ) * ⟪u₀, euclidMulVec (D + Dᵀ) u₀⟫_ℝ :=
  ph_power_balance_unperturbed R B D H x₀ u₀

/-- `Fin k` / `Fin l` specialization of `deriv_hamiltonian_le_supply_unperturbed`. -/
theorem deriv_hamiltonian_le_supply_unperturbed_fin {s : Set ℝ}
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u s) {t : ℝ} (ht : t ∈ s) :
    deriv (fun τ ↦ H (x τ)) t ≤ ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ :=
  deriv_hamiltonian_le_supply_unperturbed hPH htraj ht

/-- `Fin k` / `Fin l` specialization of `hamiltonian_sub_le_integral_supply`. -/
theorem hamiltonian_sub_le_integral_supply_fin {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u (Set.Icc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ) volume t₀ t₁) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ :=
  hamiltonian_sub_le_integral_supply ht hPH htraj hsup

/-- `Fin k` / `Fin l` specialization of `hamiltonian_sub_le_integral_supply_of_continuous`. -/
theorem hamiltonian_sub_le_integral_supply_of_continuous_fin {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u (Set.Icc t₀ t₁))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ :=
  hamiltonian_sub_le_integral_supply_of_continuous ht hPH htraj hu

/-- `Fin k` / `Fin l` specialization of `neg_hamiltonian_le_integral_supply_of_continuous`. -/
theorem neg_hamiltonian_le_integral_supply_of_continuous_fin {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsStateDepPortHamiltonian J R D H)
    (htraj : IsPHTrajectoryOn J R B H 0 x u (Set.Icc t₀ t₁))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) :
    -H (x t₀) ≤ ∫ t in t₀..t₁, ⟪phPortOutput B D H (x t) (u t), u t⟫_ℝ :=
  neg_hamiltonian_le_integral_supply_of_continuous ht hPH htraj hu

end FinPortHamiltonian

section Witnesses

/-- Non-degenerate `2 × 2` joint witness for `IsStateDepPortHamiltonian` and `IsPHTrajectoryOn`
with nonzero skew-symmetric `J`, unit damping `R = I₂`, unit input `B = I₂`, unit feedthrough
`D = I₂`, unit quadratic energy `H(x) = (1 / 2) ‖x‖²`, and non-constant trajectory
`x(t) = (t, 0)` driven by `u(t) = (1 + t, t)`. -/
example :
    let J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; -1, 0]
    let R : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := weightedQuadraticHamiltonian (fun _ : Fin 2 ↦ (1 : ℝ))
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ euclidPair t 0
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ euclidPair (1 + t) t
    IsStateDepPortHamiltonian J R D H ∧ IsPHTrajectoryOn J R B H 0 x u Set.univ := by
  dsimp only
  refine ⟨⟨contDiff_weightedQuadraticHamiltonian _,
    fun x ↦ weightedQuadraticHamiltonian_nonneg (fun _ ↦ zero_le_one) x,
    fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp,
    fun _ ↦ Matrix.PosSemidef.one, ?_⟩, fun t _ ↦ ?_⟩
  · have hD : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
        Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hD]
    exact posSemidef_diagonal_of_nonneg fun _ ↦ by norm_num
  · have hderiv : HasDerivAt (fun τ ↦ euclidPair τ 0) (euclidPair 1 0) t :=
      hasDerivAt_euclidPair_iff.mpr ⟨hasDerivAt_id t, hasDerivAt_const t 0⟩
    have hdrift : phStateDrift (fun _ ↦ !![(0 : ℝ), 1; -1, 0]) (fun _ ↦ 1) 1
        (weightedQuadraticHamiltonian (fun _ : Fin 2 ↦ (1 : ℝ))) 0
        (euclidPair t 0) (euclidPair (1 + t) t) = euclidPair 1 0 := by
      ext i
      rw [phStateDrift_zero_disturbance, gradient_weightedQuadraticHamiltonian]
      fin_cases i <;>
        simp [euclidMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simpa only [hdrift] using hderiv

/-- Negative sharpness witness: negative damping `R = -I₁` violates
`IsStateDepPortHamiltonian`. -/
theorem not_isStateDepPortHamiltonian_neg_damping :
    ¬IsStateDepPortHamiltonian
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ))
      (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (weightedQuadraticHamiltonian (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  intro hPH
  have hnonneg :
      0 ≤ ⟪euclidSingleton 1,
        euclidMulVec (-1 : Matrix (Fin 1) (Fin 1) ℝ) (euclidSingleton 1)⟫_ℝ :=
    inner_euclidMulVec_posSemidef_nonneg (hPH.posSemidef_R 0) (euclidSingleton 1)
  simp only [euclidMulVec_neg_left, euclidMulVec_one, inner_neg_right, inner_euclidSingleton]
    at hnonneg
  linarith

end Witnesses

end PaperLib.Dynamics

end
