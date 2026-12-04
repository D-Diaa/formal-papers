module

public import PaperLib.Dynamics.Hamiltonian.PortHamiltonian.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Port-Hamiltonian Block Algebra, Environment Restriction, and Willems Passivity

In Lean under standard Lean axioms, algebraic properties of extended state–port interconnection
matrices, separable Hamiltonian embedding with linear port potentials, lossless power conservation,
dissipative Willems passivity inequalities, and concrete harmonic-oscillator witnesses on
$\mathbb{R}^n \times \mathbb{R}^m$.

## Main declarations

- **Extended & interface matrix algebra**:
  `PaperLib.Dynamics.extendedPortMatrix_transpose_eq_neg_iff`,
  `PaperLib.Dynamics.extendedPortMatrix_transpose_of_skew`,
  `PaperLib.Dynamics.interfacePortMatrix_transpose`,
  `PaperLib.Dynamics.dotProduct_extendedPortMatrix_self`,
  `PaperLib.Dynamics.extendedPortMatrix_mulVec_elim`,
  `PaperLib.Dynamics.dotProduct_interfacePortMatrix_mulVec_elim`,
  `PaperLib.Dynamics.isPoissonOperatorField_const_extendedPortMatrix`,
  `PaperLib.Dynamics.isPoissonOperatorField_const_interfacePortMatrix`.
- **Environment embedding & linear restriction**:
  `PaperLib.Dynamics.differentiable_linearPortPotential`,
  `PaperLib.Dynamics.grad_linearPortPotential`,
  `PaperLib.Dynamics.grad_separableObservable_fst`,
  `PaperLib.Dynamics.grad_separableObservable_snd`,
  `PaperLib.Dynamics.extendedPortLinearMap_grad_separable_linear`,
  `PaperLib.Dynamics.portBundleLinearMap_grad`,
  `PaperLib.Dynamics.hasDerivAt_separableObservable_linearPortPotential_eq_zero`.
- **Lossless power balance & dissipative passivity**:
  `PaperLib.Dynamics.dotProduct_grad_losslessPortDrift`,
  `PaperLib.Dynamics.hasDerivAt_comp_losslessPortDrift`,
  `PaperLib.Dynamics.PortHamiltonian.hasDerivAt_energy_balance`,
  `PaperLib.Dynamics.dotProduct_grad_portHamiltonianDrift`,
  `PaperLib.Dynamics.dotProduct_grad_portHamiltonianDrift_le`,
  `PaperLib.Dynamics.DissipativePortHamiltonian.dotProduct_mulVec_R_comm`,
  `PaperLib.Dynamics.DissipativePortHamiltonian.hasDerivAt_energy_dissipation`,
  `PaperLib.Dynamics.DissipativePortHamiltonian.deriv_le_supply_of_hasDerivAt`.
- **Concrete witnesses & hypothesis sharpness**:
  `PaperLib.Dynamics.harmonicPortHamiltonian`,
  `PaperLib.Dynamics.grad_harmonicPortHamiltonian_H`,
  `PaperLib.Dynamics.harmonicPortHamiltonian_output_e1`,
  `PaperLib.Dynamics.harmonicPortHamiltonian_output_e1_ne_zero`,
  `PaperLib.Dynamics.exists_harmonicPortHamiltonian_output_ne_zero`,
  `PaperLib.Dynamics.dampedHarmonicPortHamiltonian`,
  `PaperLib.Dynamics.dotProduct_grad_dampedHarmonicPortHamiltonian_drift_zero`,
  `PaperLib.Dynamics.dotProduct_grad_dampedHarmonicPortHamiltonian_drift_lt_zero`,
  `PaperLib.Dynamics.dotProduct_grad_portHamiltonianDrift_neg_damping_e0`,
  `PaperLib.Dynamics.exists_dotProduct_grad_portHamiltonianDrift_pos_of_neg_damping`.
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix

/-! ### Extended port block-matrix algebra and constant Poisson embeddings -/

section ExtendedMatrixAlgebra

variable {n m : ℕ}

/-- The extended port matrix $\begin{pmatrix} J & g \\ -g^\top & 0 \end{pmatrix}$ is skew-symmetric
if and only if its internal interconnection block `J` is skew-symmetric. -/
theorem extendedPortMatrix_transpose_eq_neg_iff
    (J : Matrix (Fin n) (Fin n) ℝ) (g : Matrix (Fin n) (Fin m) ℝ) :
    (extendedPortMatrix J g).transpose = -extendedPortMatrix J g ↔ J.transpose = -J := by
  constructor
  · intro h
    ext i j
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, extendedPortMatrix_inl_inl] using
      congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  · intro hJ
    ext (i | k) (j | l)
    · simpa only [Matrix.transpose_apply, Matrix.neg_apply, extendedPortMatrix_inl_inl] using
        congrFun (congrFun hJ i) j
    · simp only [Matrix.transpose_apply, Matrix.neg_apply, extendedPortMatrix_inr_inl,
        extendedPortMatrix_inl_inr]
    · simp only [Matrix.transpose_apply, Matrix.neg_apply, extendedPortMatrix_inl_inr,
        extendedPortMatrix_inr_inl, neg_neg]
    · simp only [Matrix.transpose_apply, Matrix.neg_apply, extendedPortMatrix_inr_inr, neg_zero]

/-- Skew-symmetry of `PaperLib.Dynamics.extendedPortMatrix` when `J` is skew-symmetric. -/
theorem extendedPortMatrix_transpose_of_skew {J : Matrix (Fin n) (Fin n) ℝ}
    {g : Matrix (Fin n) (Fin m) ℝ} (hJ : J.transpose = -J) :
    (extendedPortMatrix J g).transpose = -extendedPortMatrix J g :=
  (extendedPortMatrix_transpose_eq_neg_iff J g).mpr hJ

/-- Every pure port-interface matrix `PaperLib.Dynamics.interfacePortMatrix g` is
skew-symmetric. -/
theorem interfacePortMatrix_transpose (g : Matrix (Fin n) (Fin m) ℝ) :
    (interfacePortMatrix g).transpose = -interfacePortMatrix g := by
  rw [interfacePortMatrix_def]
  exact extendedPortMatrix_transpose_of_skew (by simp)

/-- Alternating property of `PaperLib.Dynamics.extendedPortMatrix`: for skew-symmetric `J`, every
joint state–port covector `Sum.elim α u` is orthogonal to its image under
`extendedPortMatrix J g`. -/
theorem dotProduct_extendedPortMatrix_self {J : Matrix (Fin n) (Fin n) ℝ}
    {g : Matrix (Fin n) (Fin m) ℝ} (hJ : J.transpose = -J)
    (α : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct (Sum.elim α u) ((extendedPortMatrix J g).mulVec (Sum.elim α u)) = 0 :=
  dotProduct_mulVec_self_of_transpose_eq_neg (extendedPortMatrix_transpose_of_skew hJ)
    (Sum.elim α u)

private lemma extendedPortMatrix_mulVec_sumElim
    (J : Matrix (Fin n) (Fin n) ℝ) (g : Matrix (Fin n) (Fin m) ℝ)
    (α : Fin n → ℝ) (u : Fin m → ℝ) :
    (extendedPortMatrix J g).mulVec (Sum.elim α u) =
      Sum.elim (J.mulVec α + g.mulVec u) (-g.transpose.mulVec α) := by
  ext (i | k)
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, extendedPortMatrix_inl_inl,
      extendedPortMatrix_inl_inr, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, extendedPortMatrix_inr_inl,
      extendedPortMatrix_inr_inr, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
      add_zero, Pi.neg_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib]

/-- Block action of `extendedPortMatrix (J x) (g x)` on `Sum.elim (grad H x) u` yields the lossless
port drift in the state component and minus the collocated port output in the port component. -/
theorem extendedPortMatrix_mulVec_elim
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (extendedPortMatrix (J x) (g x)).mulVec (Sum.elim (grad H x) u) =
      Sum.elim (losslessPortDrift J g H x u) (-portOutput g H x) := by
  rw [extendedPortMatrix_mulVec_sumElim, ← losslessPortDrift_def, ← portOutput_def]

/-- Antisymmetric port-interface pairing identity:
`(Sum.elim α τ) ⬝ᵥ (interfacePortMatrix g *ᵥ Sum.elim β u) = (gᵀ *ᵥ α) ⬝ᵥ u - τ ⬝ᵥ (gᵀ *ᵥ β)`. -/
theorem dotProduct_interfacePortMatrix_mulVec_elim
    (g : Matrix (Fin n) (Fin m) ℝ) (α β : Fin n → ℝ) (τ u : Fin m → ℝ) :
    dotProduct (Sum.elim α τ) ((interfacePortMatrix g).mulVec (Sum.elim β u)) =
      dotProduct (g.transpose.mulVec α) u - dotProduct τ (g.transpose.mulVec β) := by
  rw [interfacePortMatrix_def, extendedPortMatrix_mulVec_sumElim, Matrix.zero_mulVec, zero_add]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    mul_neg, Finset.sum_neg_distrib]
  have hα : (∑ i : Fin n, α i * g.mulVec u i) = dotProduct (g.transpose.mulVec α) u := by
    change dotProduct α (g.mulVec u) = dotProduct (g.transpose.mulVec α) u
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hα]
  rfl

/-- Reindexed along `finSumFinEquiv`, any constant `PaperLib.Dynamics.extendedPortMatrix J g` with
skew-symmetric `J` defines a genuine `PaperLib.Dynamics.IsPoissonOperatorField` on
`Fin (n + m) → ℝ`. -/
theorem isPoissonOperatorField_const_extendedPortMatrix
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.transpose = -J) (g : Matrix (Fin n) (Fin m) ℝ) :
    IsPoissonOperatorField (fun _ : Fin (n + m) → ℝ ↦
      Matrix.reindex finSumFinEquiv finSumFinEquiv (extendedPortMatrix J g)) := by
  refine isPoissonOperatorField_const_of_transpose_eq_neg ?_
  ext p q
  simpa only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.neg_apply] using
    congrFun (congrFun (extendedPortMatrix_transpose_of_skew (g := g) hJ)
      (finSumFinEquiv.symm p)) (finSumFinEquiv.symm q)

/-- Reindexed along `finSumFinEquiv`, any constant pure port-interface matrix
`PaperLib.Dynamics.interfacePortMatrix g` defines a `PaperLib.Dynamics.IsPoissonOperatorField` on
`Fin (n + m) → ℝ`. -/
theorem isPoissonOperatorField_const_interfacePortMatrix (g : Matrix (Fin n) (Fin m) ℝ) :
    IsPoissonOperatorField (fun _ : Fin (n + m) → ℝ ↦
      Matrix.reindex finSumFinEquiv finSumFinEquiv (interfacePortMatrix g)) := by
  rw [interfacePortMatrix_def]
  exact isPoissonOperatorField_const_extendedPortMatrix (by simp) g

end ExtendedMatrixAlgebra

/-! ### Lossless power balance, environment embedding, and dissipative passivity -/

section PassivityAndEnvironment

variable {n m : ℕ}

private lemma hasDerivAt_comp_eq_dotProduct_grad {d : ℕ} {H : (Fin d → ℝ) → ℝ}
    {x : ℝ → Fin d → ℝ} {v : Fin d → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ H (x t)) (hx : HasDerivAt x v t) :
    HasDerivAt (H ∘ x) (dotProduct (grad H (x t)) v) t := by
  rw [← fderiv_apply_eq_dotProduct_grad H (x t) v]
  exact hH.hasFDerivAt.comp_hasDerivAt t hx

/-- Every linear port potential `ξ ↦ u ⬝ᵥ ξ` is everywhere differentiable over `ℝ`. -/
theorem differentiable_linearPortPotential (u : Fin m → ℝ) :
    Differentiable ℝ (linearPortPotential u) := fun ξ ↦ by
  have hfn : linearPortPotential u = fun η : Fin m → ℝ ↦ ∑ j : Fin m, u j * η j := by
    ext η; simp only [linearPortPotential_apply, dotProduct]
  rw [hfn]
  exact DifferentiableAt.fun_sum fun j _ ↦
    (hasFDerivAt_apply (𝕜 := ℝ) j ξ).differentiableAt.const_mul (u j)

/-- The coordinate gradient of the linear port potential `linearPortPotential u` equals `u`. -/
@[simp, grind =] theorem grad_linearPortPotential (u ξ : Fin m → ℝ) :
    grad (linearPortPotential u) ξ = u := by
  have hfn : linearPortPotential u = fun η : Fin m → ℝ ↦ ∑ j : Fin m, u j * η j := by
    ext η; simp only [linearPortPotential_apply, dotProduct]
  ext k
  rw [grad_apply, hfn, partialDeriv_finset_sum Finset.univ k
    (fun j _ ↦ (hasFDerivAt_apply (𝕜 := ℝ) j ξ).differentiableAt.const_mul (u j))]
  simp only [partialDeriv_const_mul]
  rw [Finset.sum_eq_single k]
  · rw [partialDeriv_coord_self, mul_one]
  · intro j _ hjk
    rw [partialDeriv_coord_of_ne hjk.symm, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Partial gradient of `separableObservable F Fc` with respect to the state variable `x` equals
`grad F x` unconditionally (without differentiability hypotheses on `F` or `Fc`). -/
theorem grad_separableObservable_fst
    (F : (Fin n → ℝ) → ℝ) (Fc : (Fin m → ℝ) → ℝ) (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    grad (fun y ↦ separableObservable F Fc (y, ξ)) x = grad F x := by
  have hfn : (fun y ↦ separableObservable F Fc (y, ξ)) = fun y ↦ F y + Fc ξ :=
    funext fun y ↦ separableObservable_apply F Fc (y, ξ)
  ext i
  rw [grad_apply, grad_apply, partialDeriv_apply, partialDeriv_apply, hfn,
    fderiv_add_const (Fc ξ)]

/-- Partial gradient of `separableObservable F Fc` with respect to the environment variable `ξ`
equals `grad Fc ξ` unconditionally (without differentiability hypotheses on `F` or `Fc`). -/
theorem grad_separableObservable_snd
    (F : (Fin n → ℝ) → ℝ) (Fc : (Fin m → ℝ) → ℝ) (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    grad (fun η ↦ separableObservable F Fc (x, η)) ξ = grad Fc ξ := by
  have hfn : (fun η ↦ separableObservable F Fc (x, η)) = fun η ↦ F x + Fc η :=
    funext fun η ↦ separableObservable_apply F Fc (x, η)
  ext k
  rw [grad_apply, grad_apply, partialDeriv_apply, partialDeriv_apply, hfn,
    fderiv_const_add (F x)]

/-- Evaluating `PaperLib.Dynamics.extendedPortLinearMap` on the partial gradients of the separable
total Hamiltonian `H(x) + u ⬝ᵥ ξ` recovers `(losslessPortDrift J g H x u, -portOutput g H x)`. -/
theorem extendedPortLinearMap_grad_separable_linear
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (u ξ : Fin m → ℝ) :
    extendedPortLinearMap (J x) (g x)
      (grad (fun y ↦ separableObservable H (linearPortPotential u) (y, ξ)) x,
        grad (fun η ↦ separableObservable H (linearPortPotential u) (x, η)) ξ) =
      (losslessPortDrift J g H x u, -portOutput g H x) := by
  rw [grad_separableObservable_fst, grad_separableObservable_snd, grad_linearPortPotential,
    extendedPortLinearMap_apply, ← losslessPortDrift_def, ← portOutput_def]

/-- Evaluating `PaperLib.Dynamics.portBundleLinearMap` on `(grad H x, u)` yields the pair
`(losslessPortDrift J g H x u, portOutput g H x)` of state velocity and collocated port output. -/
theorem portBundleLinearMap_grad
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    portBundleLinearMap (J x) (g x) (grad H x, u) =
      (losslessPortDrift J g H x u, portOutput g H x) := by
  rw [portBundleLinearMap_apply, ← losslessPortDrift_def, ← portOutput_def]

/-- Pointwise lossless power-balance identity: for skew-symmetric `J x`, the directional derivative
`∇H(x) ⬝ᵥ losslessPortDrift J g H x u` equals the port supply rate `portOutput g H x ⬝ᵥ u`. -/
theorem dotProduct_grad_losslessPortDrift
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hJ : (J x).transpose = -J x) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (u : Fin m → ℝ) :
    dotProduct (grad H x) (losslessPortDrift J g H x u) = dotProduct (portOutput g H x) u := by
  rw [losslessPortDrift_def, portOutput_def, dotProduct_add,
    dotProduct_mulVec_self_of_transpose_eq_neg hJ (grad H x), zero_add,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Trajectory energy-balance identity for a lossless port-Hamiltonian drift: along a curve `x`
solving `x'(t) = losslessPortDrift J g H (x t) (u t)` with skew-symmetric `J (x t)` and
differentiable `H` at `x t`, `(d/dt)(H ∘ x)(t) = portOutput g H (x t) ⬝ᵥ u(t)`. -/
theorem hasDerivAt_comp_losslessPortDrift
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {H : (Fin n → ℝ) → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hJ : (J (x t)).transpose = -J (x t)) (hH : DifferentiableAt ℝ H (x t))
    (hx : HasDerivAt x (losslessPortDrift J g H (x t) (u t)) t) :
    HasDerivAt (H ∘ x) (dotProduct (portOutput g H (x t)) (u t)) t := by
  rw [← dotProduct_grad_losslessPortDrift hJ g H (u t)]
  exact hasDerivAt_comp_eq_dotProduct_grad hH hx

/-- Conservation of total separable energy `H(x(s)) + u ⬝ᵥ ξ(s)` along a joint state–environment
trajectory solving `x'(t) = losslessPortDrift J g H (x t) u` and `ξ'(t) = -portOutput g H (x t)`
under pointwise skew-symmetry `(J (x t)).transpose = -J (x t)`. -/
theorem hasDerivAt_separableObservable_linearPortPotential_eq_zero
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) {H : (Fin n → ℝ) → ℝ}
    {x : ℝ → Fin n → ℝ} {ξ : ℝ → Fin m → ℝ} {u : Fin m → ℝ} {t : ℝ}
    (hJ : (J (x t)).transpose = -J (x t)) (hH : DifferentiableAt ℝ H (x t))
    (hx : HasDerivAt x (losslessPortDrift J g H (x t) u) t)
    (hξ : HasDerivAt ξ (-portOutput g H (x t)) t) :
    HasDerivAt (fun s ↦ separableObservable H (linearPortPotential u) (x s, ξ s)) 0 t := by
  have h1 : HasDerivAt (fun s ↦ H (x s)) (dotProduct (portOutput g H (x t)) u) t :=
    hasDerivAt_comp_losslessPortDrift (u := fun _ ↦ u) hJ hH hx
  have h2 : HasDerivAt (fun s ↦ linearPortPotential u (ξ s))
      (dotProduct u (-portOutput g H (x t))) t := by
    simpa only [Function.comp_def, grad_linearPortPotential] using
      hasDerivAt_comp_eq_dotProduct_grad (differentiable_linearPortPotential u (ξ t)) hξ
  have hsum : dotProduct (portOutput g H (x t)) u + dotProduct u (-portOutput g H (x t)) = 0 := by
    rw [dotProduct_neg, dotProduct_comm u (portOutput g H (x t)), add_neg_cancel]
  have hfn : (fun s ↦ separableObservable H (linearPortPotential u) (x s, ξ s)) =
      fun s ↦ H (x s) + linearPortPotential u (ξ s) :=
    funext fun s ↦ separableObservable_apply H (linearPortPotential u) (x s, ξ s)
  rw [hfn, ← hsum]
  exact h1.add h2

/-- Trajectory energy balance for a bundled lossless `PaperLib.Dynamics.PortHamiltonian` structure
`P`: along any curve solving `x'(t) = P.drift (x t) (u t)`, `(d/dt)(P.H ∘ x)(t)` equals the
instantaneous port supply rate `P.output (x t) ⬝ᵥ u(t)`. -/
theorem PortHamiltonian.hasDerivAt_energy_balance (P : PortHamiltonian n m)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    HasDerivAt (P.H ∘ x) (dotProduct (P.output (x t)) (u t)) t := by
  rw [PortHamiltonian.output_apply]
  rw [PortHamiltonian.drift_apply] at hx
  exact hasDerivAt_comp_losslessPortDrift
    ((isSkewSymmetricOperatorField_iff P.J).mp P.skew_J (x t))
    ((P.smooth_H.differentiable (by simp)) (x t)) hx

/-- Pointwise dissipative power-balance identity: for skew-symmetric `J x`,
`∇H(x) ⬝ᵥ portHamiltonianDrift J R g H x u` equals the port supply rate `portOutput g H x ⬝ᵥ u`
minus the quadratic resistive dissipation `∇H(x) ⬝ᵥ (R(x) *ᵥ ∇H(x))`. -/
theorem dotProduct_grad_portHamiltonianDrift
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (R : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ}
    (hJ : (J x).transpose = -J x) (u : Fin m → ℝ) :
    dotProduct (grad H x) (portHamiltonianDrift J R g H x u) =
      dotProduct (portOutput g H x) u -
        dotProduct (grad H x) ((R x).mulVec (grad H x)) := by
  have hg : dotProduct (grad H x) ((g x).mulVec u) = dotProduct (portOutput g H x) u := by
    rw [portOutput_def, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [portHamiltonianDrift_def, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_mulVec_self_of_transpose_eq_neg hJ (grad H x), zero_sub, hg]
  ring

/-- Pointwise Willems passivity inequality: when `J x` is skew-symmetric and
`0 ≤ ∇H(x) ⬝ᵥ (R(x) *ᵥ ∇H(x))`, the directional energy rate is bounded above by
`portOutput g H x ⬝ᵥ u`. -/
theorem dotProduct_grad_portHamiltonianDrift_le
    {J R : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ}
    (hJ : (J x).transpose = -J x)
    (hR : 0 ≤ dotProduct (grad H x) ((R x).mulVec (grad H x))) (u : Fin m → ℝ) :
    dotProduct (grad H x) (portHamiltonianDrift J R g H x u) ≤
      dotProduct (portOutput g H x) u := by
  rw [dotProduct_grad_portHamiltonianDrift R g H hJ u]
  linarith

/-- Symmetry of the resistive bilinear pairing `v ⬝ᵥ (P.R x *ᵥ w)` on a
`PaperLib.Dynamics.DissipativePortHamiltonian` structure `P`. -/
theorem DissipativePortHamiltonian.dotProduct_mulVec_R_comm
    (P : DissipativePortHamiltonian n m) (x v w : Fin n → ℝ) :
    dotProduct v ((P.R x).mulVec w) = dotProduct w ((P.R x).mulVec v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, P.symm_R x, dotProduct_comm]

/-- Exact trajectory energy-dissipation identity for a
`PaperLib.Dynamics.DissipativePortHamiltonian` structure `P` along a curve solving
`x'(t) = P.drift (x t) (u t)`. -/
theorem DissipativePortHamiltonian.hasDerivAt_energy_dissipation
    (P : DissipativePortHamiltonian n m) {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    HasDerivAt (P.H ∘ x)
      (dotProduct (P.output (x t)) (u t) -
        dotProduct (grad P.H (x t)) ((P.R (x t)).mulVec (grad P.H (x t)))) t := by
  rw [PortHamiltonian.output_apply,
    ← dotProduct_grad_portHamiltonianDrift P.R P.g P.H
      ((isSkewSymmetricOperatorField_iff P.J).mp P.skew_J (x t)) (u t)]
  rw [DissipativePortHamiltonian.drift_apply] at hx
  exact hasDerivAt_comp_eq_dotProduct_grad
    ((P.smooth_H.differentiable (by simp)) (x t)) hx

/-- Differential Willems passivity inequality for a `PaperLib.Dynamics.DissipativePortHamiltonian`
structure `P`: along any curve solving `x'(t) = P.drift (x t) (u t)`, `deriv (P.H ∘ x) t` never
exceeds the instantaneous port supply rate `P.output (x t) ⬝ᵥ u(t)`. -/
theorem DissipativePortHamiltonian.deriv_le_supply_of_hasDerivAt
    (P : DissipativePortHamiltonian n m) {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.drift (x t) (u t)) t) :
    deriv (P.H ∘ x) t ≤ dotProduct (P.output (x t)) (u t) := by
  rw [(P.hasDerivAt_energy_dissipation hx).deriv]
  have hpsd := P.psd_R (x t) (grad P.H (x t))
  linarith

end PassivityAndEnvironment

/-! ### Concrete harmonic-oscillator witnesses and hypothesis sharpness -/

section Witnesses

/-- Canonical $2$-dimensional lossless harmonic-oscillator `PaperLib.Dynamics.PortHamiltonian`
witness on state space `Fin 2 → ℝ` with scalar port space `Fin 1 → ℝ`, quadratic Hamiltonian
$H(x) = \frac{1}{2}(x_0^2 + x_1^2)$, symplectic interconnection `stdSymplecticMatrix2D`, and
force-input coupling on coordinate `1`. -/
@[expose] noncomputable def harmonicPortHamiltonian : PortHamiltonian 2 1 where
  H x := (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
  J _ := stdSymplecticMatrix2D
  g _ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  smooth_H := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ ↦ x 0) :=
      contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ ↦ x 1) :=
      contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
    exact contDiff_const.mul ((h0.pow 2).add (h1.pow 2))
  skew_J := isSkewSymmetricOperatorField_const_stdSymplecticMatrix2D

@[simp, grind =] theorem harmonicPortHamiltonian_H (x : Fin 2 → ℝ) :
    harmonicPortHamiltonian.H x = (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := rfl

@[simp, grind =] theorem harmonicPortHamiltonian_J (x : Fin 2 → ℝ) :
    harmonicPortHamiltonian.J x = stdSymplecticMatrix2D := rfl

@[simp, grind =] theorem harmonicPortHamiltonian_g_apply (x : Fin 2 → ℝ) (i : Fin 2)
    (k : Fin 1) : harmonicPortHamiltonian.g x i k = if i = 1 then 1 else 0 := rfl

/-- The coordinate gradient of `harmonicPortHamiltonian.H` is the identity `x ↦ x`. -/
@[simp, grind =] theorem grad_harmonicPortHamiltonian_H (x : Fin 2 → ℝ) :
    grad harmonicPortHamiltonian.H x = x := by
  have hfn : harmonicPortHamiltonian.H =
      fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (y 0 * y 0 + y 1 * y 1) := by
    ext y; rw [harmonicPortHamiltonian_H, sq, sq]
  have h0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) 0 x).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x :=
    (hasFDerivAt_apply (𝕜 := ℝ) 1 x).differentiableAt
  ext i
  rw [grad_apply, hfn, partialDeriv_const_mul,
    partialDeriv_add i (h0.fun_mul h0) (h1.fun_mul h1),
    partialDeriv_mul i h0 h0, partialDeriv_mul i h1 h1]
  by_cases hi : i = 0
  · subst hi
    rw [partialDeriv_coord_self 0 x,
      partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1) x]
    ring
  · have hi1 : i = 1 := by
      fin_cases i
      · exact absurd rfl hi
      · rfl
    subst hi1
    rw [partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0) x,
      partialDeriv_coord_self 1 x]
    ring

/-- Explicit evaluation of the harmonic-oscillator port output at $e_1 = (0, 1)$:
`harmonicPortHamiltonian.output (Pi.single 1 1) = fun _ ↦ 1`. -/
theorem harmonicPortHamiltonian_output_e1 :
    harmonicPortHamiltonian.output (Pi.single 1 1) = (fun _ ↦ 1) := by
  ext k
  rw [PortHamiltonian.output_apply, portOutput_apply, grad_harmonicPortHamiltonian_H]
  simp [Matrix.mulVec, dotProduct]

/-- The harmonic-oscillator port output at $e_1 = (0, 1)$ does not vanish. -/
theorem harmonicPortHamiltonian_output_e1_ne_zero :
    harmonicPortHamiltonian.output (Pi.single 1 1) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  rw [harmonicPortHamiltonian_output_e1] at h0
  exact one_ne_zero h0

/-- Non-vacuity witness: the collocated port output of `PaperLib.Dynamics.harmonicPortHamiltonian`
does not vanish identically (`output (0, 1) ≠ 0`). -/
theorem exists_harmonicPortHamiltonian_output_ne_zero :
    ∃ x : Fin 2 → ℝ, harmonicPortHamiltonian.output x ≠ 0 :=
  ⟨Pi.single 1 1, harmonicPortHamiltonian_output_e1_ne_zero⟩

/-- Damped $2$-dimensional harmonic-oscillator `PaperLib.Dynamics.DissipativePortHamiltonian`
witness with isotropic damping coefficient `r ≥ 0` (`R(x) = r • 1`). -/
@[expose] noncomputable def dampedHarmonicPortHamiltonian (r : ℝ) (hr : 0 ≤ r) :
    DissipativePortHamiltonian 2 1 where
  toPortHamiltonian := harmonicPortHamiltonian
  R _ := r • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  symm_R _ := by simp only [Matrix.transpose_smul, Matrix.transpose_one]
  psd_R _ v := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct,
      Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

@[simp, grind =] theorem dampedHarmonicPortHamiltonian_toPortHamiltonian (r : ℝ) (hr : 0 ≤ r) :
    (dampedHarmonicPortHamiltonian r hr).toPortHamiltonian = harmonicPortHamiltonian := rfl

@[simp, grind =] theorem dampedHarmonicPortHamiltonian_R (r : ℝ) (hr : 0 ≤ r) (x : Fin 2 → ℝ) :
    (dampedHarmonicPortHamiltonian r hr).R x = r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Exact unforced energy-dissipation rate of `PaperLib.Dynamics.dampedHarmonicPortHamiltonian`:
for every damping `0 ≤ r` and state `x : Fin 2 → ℝ`,
`∇H(x) ⬝ᵥ drift x 0 = -r * (x 0 ^ 2 + x 1 ^ 2)`. -/
theorem dotProduct_grad_dampedHarmonicPortHamiltonian_drift_zero {r : ℝ} (hr : 0 ≤ r)
    (x : Fin 2 → ℝ) :
    dotProduct (grad (dampedHarmonicPortHamiltonian r hr).H x)
      ((dampedHarmonicPortHamiltonian r hr).drift x 0) = -r * (x 0 ^ 2 + x 1 ^ 2) := by
  let P := dampedHarmonicPortHamiltonian r hr
  rw [DissipativePortHamiltonian.drift_apply,
    dotProduct_grad_portHamiltonianDrift P.R P.g P.H
      ((isSkewSymmetricOperatorField_iff P.J).mp P.skew_J x) 0,
    dotProduct_zero, zero_sub]
  simp only [P, dampedHarmonicPortHamiltonian_toPortHamiltonian, dampedHarmonicPortHamiltonian_R,
    grad_harmonicPortHamiltonian_H, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

/-- Strict unforced energy decay of `PaperLib.Dynamics.dampedHarmonicPortHamiltonian`: for strictly
positive damping `0 < r` and any nonzero state `x ≠ 0`, the directional energy rate at zero port
input `u = 0` is strictly negative. -/
theorem dotProduct_grad_dampedHarmonicPortHamiltonian_drift_lt_zero {r : ℝ} (hr : 0 < r)
    {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    dotProduct (grad (dampedHarmonicPortHamiltonian r hr.le).H x)
      ((dampedHarmonicPortHamiltonian r hr.le).drift x 0) < 0 := by
  rw [dotProduct_grad_dampedHarmonicPortHamiltonian_drift_zero hr.le x]
  have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx
    ext i
    fin_cases i <;> assumption
  nlinarith

/-- Explicit sharpness evaluation for `psd_R`: at `x = e_0 = (1, 0)` and negative damping
`R = fun _ ↦ -1`, the unforced energy rate equals `1` (strictly exceeding `y ⬝ᵥ 0 = 0`). -/
theorem dotProduct_grad_portHamiltonianDrift_neg_damping_e0 :
    dotProduct (grad harmonicPortHamiltonian.H (Pi.single 0 1))
      (portHamiltonianDrift harmonicPortHamiltonian.J
        (fun _ ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ))
        harmonicPortHamiltonian.g harmonicPortHamiltonian.H (Pi.single 0 1) 0) = 1 := by
  rw [dotProduct_grad_portHamiltonianDrift _ _ _
    ((isSkewSymmetricOperatorField_iff harmonicPortHamiltonian.J).mp
      harmonicPortHamiltonian.skew_J (Pi.single 0 1)) 0,
    dotProduct_zero, zero_sub, grad_harmonicPortHamiltonian_H, Matrix.neg_mulVec,
    Matrix.one_mulVec, dotProduct_neg, neg_neg, dotProduct_single, Pi.single_eq_same, mul_one]

/-- Sharpness witness for `psd_R`: replacing positive-semidefinite dissipation by negative damping
`R = fun _ ↦ -1` on `harmonicPortHamiltonian` produces a strictly positive unforced energy rate at
`u = 0`, violating Willems passivity. -/
theorem exists_dotProduct_grad_portHamiltonianDrift_pos_of_neg_damping :
    ∃ x : Fin 2 → ℝ,
      dotProduct (portOutput harmonicPortHamiltonian.g harmonicPortHamiltonian.H x) 0 <
        dotProduct (grad harmonicPortHamiltonian.H x)
          (portHamiltonianDrift harmonicPortHamiltonian.J
            (fun _ ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ))
            harmonicPortHamiltonian.g harmonicPortHamiltonian.H x 0) := by
  refine ⟨Pi.single 0 1, ?_⟩
  rw [dotProduct_grad_portHamiltonianDrift_neg_damping_e0, dotProduct_zero]
  exact zero_lt_one

end Witnesses

end PaperLib.Dynamics
