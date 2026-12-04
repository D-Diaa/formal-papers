module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin

/-!
# Affine Coercive Parametrized Variational Problems and Residual Error Bounds

This module develops the Hilbert-space foundation for reduced basis and parametrized Galerkin
methods applied to coercive variational problems with affine parameter dependence. It formalizes
primal and dual residuals in the continuous dual space, affine-separable bilinear and linear
decompositions with operator-norm bounds, the min-theta coercivity lower bound for positively
weighted affine forms, and residual-based a posteriori error bounds for primal and exact or
perturbed dual Galerkin approximations.

## Main declarations

* `ReducedBasis.primalResidual`, `ReducedBasis.primalResidual_def`,
  `ReducedBasis.primalResidual_apply`, `ReducedBasis.primalResidual_eq_zero_iff`,
  `ReducedBasis.primalResidual_solutionOfFunctional`,
  `ReducedBasis.primalResidual_galerkinSolution_apply`,
  `ReducedBasis.primalResidual_sub_solutionOfFunctional`,
  `ReducedBasis.primalResidual_sub_galerkinSolution`: primal residual functional and its
  identities on Lax–Milgram and Galerkin solutions.
* `ReducedBasis.dualResidual`, `ReducedBasis.dualResidual_def`,
  `ReducedBasis.dualResidual_apply`, `ReducedBasis.dualResidual_eq_zero_iff`,
  `ReducedBasis.dualResidual_eq_add_sub`, `ReducedBasis.dualResidual_solutionOfFunctional`,
  `ReducedBasis.dualResidual_galerkinSolution_apply`,
  `ReducedBasis.dualResidual_sub_solutionOfFunctional`,
  `ReducedBasis.dualResidual_sub_galerkinSolution`: dual (adjoint) residual functional and its
  identities on adjoint Lax–Milgram and Galerkin solutions.
* `ReducedBasis.IsAffineSeparableBilin`, `ReducedBasis.isAffineSeparableBilin_def`,
  `ReducedBasis.IsAffineSeparableBilin.eq_sum`, `ReducedBasis.IsAffineSeparableBilin.norm_le`:
  affine parameter separability for continuous bilinear forms and operator-norm upper bound.
* `ReducedBasis.IsAffineSeparableLinear`, `ReducedBasis.isAffineSeparableLinear_def`,
  `ReducedBasis.IsAffineSeparableLinear.eq_sum`, `ReducedBasis.IsAffineSeparableLinear.norm_le`,
  `ReducedBasis.primalResidual_affine_decomp`, `ReducedBasis.dualResidual_affine_decomp`:
  affine parameter separability for continuous linear functionals and affine residual expansions.
* `ReducedBasis.minThetaLowerBound`, `ReducedBasis.minThetaLowerBound_def`,
  `ReducedBasis.minThetaLowerBound_pos`, `ReducedBasis.coercive_of_minThetaLowerBound`,
  `ReducedBasis.isCoercive_of_minThetaLowerBound`: min-theta coercivity lower bound and
  positivity for parameter-separable bilinear forms.
* `ReducedBasis.norm_sub_le_of_coercive_residual`,
  `ReducedBasis.norm_solutionOfFunctional_sub_le`,
  `ReducedBasis.norm_sub_le_of_coercive_dual_residual`,
  `ReducedBasis.norm_sub_le_of_coercive_dual_perturbed_residual`: residual-based a posteriori
  error bounds for primal, full-space, exact-dual, and perturbed-dual coercive problems.
-/

public section

noncomputable section

namespace ReducedBasis

section Residuals

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The primal residual functional `v ↦ l v - a u v` in `StrongDual ℝ V` measuring the
variational defect of `u : V` with respect to `a` and right-hand side `l`. -/
def primalResidual (a : V →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : V) : StrongDual ℝ V :=
  l - a u

/-- Definitional unfolding of `ReducedBasis.primalResidual`. -/
theorem primalResidual_def (a : V →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : V) :
    primalResidual a l u = l - a u := by
  rfl

/-- Pointwise evaluation formula for `ReducedBasis.primalResidual`. -/
@[simp, grind =]
theorem primalResidual_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u v : V) :
    primalResidual a l u v = l v - a u v := by
  rfl

/-- Characterization of a vanishing primal residual: `primalResidual a l u = 0` if and only if
`a u v = l v` for every test vector `v : V`. -/
theorem primalResidual_eq_zero_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : V) :
    primalResidual a l u = 0 ↔ ∀ v : V, a u v = l v := by
  constructor
  · intro h v
    have hv : l v - a u v = 0 := by
      simpa only [primalResidual_apply, zero_apply] using DFunLike.congr_fun h v
    linarith
  · intro h
    ext v
    simp only [primalResidual_apply, zero_apply, h v, sub_self]

/-- The dual (adjoint) residual functional `q ↦ rhs q - a q p` in `StrongDual ℝ V` measuring the
adjoint variational defect of `p : V` with respect to `a.flip` and `rhs`. -/
def dualResidual (a : V →L[ℝ] V →L[ℝ] ℝ) (rhs : StrongDual ℝ V) (p : V) : StrongDual ℝ V :=
  rhs - a.flip p

/-- Definitional unfolding of `ReducedBasis.dualResidual`. -/
theorem dualResidual_def (a : V →L[ℝ] V →L[ℝ] ℝ) (rhs : StrongDual ℝ V) (p : V) :
    dualResidual a rhs p = rhs - a.flip p := by
  rfl

/-- Pointwise evaluation formula for `ReducedBasis.dualResidual`. -/
@[simp, grind =]
theorem dualResidual_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (rhs : StrongDual ℝ V) (p q : V) :
    dualResidual a rhs p q = rhs q - a q p := by
  rfl

/-- Characterization of a vanishing dual residual: `dualResidual a rhs p = 0` if and only if
`a q p = rhs q` for every test vector `q : V`. -/
theorem dualResidual_eq_zero_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (rhs : StrongDual ℝ V) (p : V) :
    dualResidual a rhs p = 0 ↔ ∀ q : V, a q p = rhs q := by
  constructor
  · intro h q
    have hq : rhs q - a q p = 0 := by
      simpa only [dualResidual_apply, zero_apply] using DFunLike.congr_fun h q
    linarith
  · intro h
    ext q
    simp only [dualResidual_apply, zero_apply, h q, sub_self]

/-- Perturbation identity decomposing the dual residual for `rhs_exact` into the dual residual
for an approximate functional `rhs_approx` plus `rhs_exact - rhs_approx`. -/
theorem dualResidual_eq_add_sub (a : V →L[ℝ] V →L[ℝ] ℝ)
    (rhs_exact rhs_approx : StrongDual ℝ V) (p : V) :
    dualResidual a rhs_exact p = dualResidual a rhs_approx p + (rhs_exact - rhs_approx) := by
  ext q
  simp only [dualResidual_apply, add_apply, sub_apply]
  ring

end Residuals

section HilbertResiduals

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The primal residual vanishes identically on the full-space Lax–Milgram solution. -/
theorem primalResidual_solutionOfFunctional [CompleteSpace V] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) (l : StrongDual ℝ V) :
    primalResidual a l (h_a.solutionOfFunctional l) = 0 := by
  rw [primalResidual_eq_zero_iff]
  exact h_a.apply_solutionOfFunctional_eq l

/-- The primal residual of the Galerkin solution on a complete subspace `W` vanishes on every
test vector `v ∈ W`. -/
theorem primalResidual_galerkinSolution_apply {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W : Submodule ℝ V) [CompleteSpace W] (l : StrongDual ℝ V) {v : V} (hv : v ∈ W) :
    primalResidual a l (h_a.galerkinSolution W l) v = 0 := by
  rw [primalResidual_apply, h_a.apply_galerkinSolution_eq W l hv, sub_self]

/-- Error-residual identity on the full space: the primal residual at `u` equals the bilinear
form applied to the error `h_a.solutionOfFunctional l - u`. -/
theorem primalResidual_sub_solutionOfFunctional [CompleteSpace V] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) (l : StrongDual ℝ V) (u v : V) :
    primalResidual a l u v = a (h_a.solutionOfFunctional l - u) v := by
  rw [primalResidual_apply, map_sub, sub_apply, h_a.apply_solutionOfFunctional_eq]

/-- Error-residual identity on a complete subspace `W`: for any `v ∈ W`, the primal residual at
`u` equals `a ((h_a.galerkinSolution W l : V) - u) v`. -/
theorem primalResidual_sub_galerkinSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W : Submodule ℝ V) [CompleteSpace W] (l : StrongDual ℝ V) (u : V) {v : V} (hv : v ∈ W) :
    primalResidual a l u v = a ((h_a.galerkinSolution W l : V) - u) v := by
  rw [primalResidual_apply, map_sub, sub_apply, h_a.apply_galerkinSolution_eq W l hv]

/-- The dual residual vanishes identically on the full-space adjoint Lax–Milgram solution. -/
theorem dualResidual_solutionOfFunctional [CompleteSpace V] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) (rhs : StrongDual ℝ V) :
    dualResidual a rhs (h_a.flip.solutionOfFunctional rhs) = 0 := by
  rw [dualResidual_eq_zero_iff]
  intro q
  simpa only [ContinuousLinearMap.flip_apply] using h_a.flip.apply_solutionOfFunctional_eq rhs q

/-- The dual residual of the adjoint Galerkin solution on a complete subspace `W` vanishes on
every test vector `q ∈ W`. -/
theorem dualResidual_galerkinSolution_apply {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W : Submodule ℝ V) [CompleteSpace W] (rhs : StrongDual ℝ V) {q : V} (hq : q ∈ W) :
    dualResidual a rhs (h_a.flip.galerkinSolution W rhs) q = 0 := by
  have hsol : a q (h_a.flip.galerkinSolution W rhs) = rhs q := by
    simpa only [ContinuousLinearMap.flip_apply] using h_a.flip.apply_galerkinSolution_eq W rhs hq
  rw [dualResidual_apply, hsol, sub_self]

/-- Dual error-residual identity on the full space: for any `p, q : V`, the dual residual at `p`
equals `a q (h_a.flip.solutionOfFunctional rhs - p)`. -/
theorem dualResidual_sub_solutionOfFunctional [CompleteSpace V] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) (rhs : StrongDual ℝ V) (p q : V) :
    dualResidual a rhs p q = a q (h_a.flip.solutionOfFunctional rhs - p) := by
  have hsol : a q (h_a.flip.solutionOfFunctional rhs) = rhs q := by
    simpa only [ContinuousLinearMap.flip_apply] using h_a.flip.apply_solutionOfFunctional_eq rhs q
  rw [dualResidual_apply, map_sub, hsol]

/-- Dual error-residual identity on a complete subspace `W`: for any `q ∈ W`, the dual residual
at `p` equals `a q ((h_a.flip.galerkinSolution W rhs : V) - p)`. -/
theorem dualResidual_sub_galerkinSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W : Submodule ℝ V) [CompleteSpace W] (rhs : StrongDual ℝ V) (p : V) {q : V} (hq : q ∈ W) :
    dualResidual a rhs p q = a q ((h_a.flip.galerkinSolution W rhs : V) - p) := by
  have hsol : a q (h_a.flip.galerkinSolution W rhs) = rhs q := by
    simpa only [ContinuousLinearMap.flip_apply] using h_a.flip.apply_galerkinSolution_eq W rhs hq
  rw [dualResidual_apply, map_sub, hsol]

end HilbertResiduals

section AffineSeparability

variable {P V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A parametrized family of continuous bilinear forms `a : P → V →L[ℝ] V →L[ℝ] ℝ` is
affine-separable with scalar weights `θ` and parameter-independent component forms `a₀` when
`a μ u v = ∑ i, θ i μ * a₀ i u v` for all `μ`, `u`, and `v`. -/
def IsAffineSeparableBilin {ι : Type*} [Fintype ι]
    (a : P → V →L[ℝ] V →L[ℝ] ℝ) (θ : ι → P → ℝ) (a₀ : ι → V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ (μ : P) (u v : V), a μ u v = ∑ i, θ i μ * a₀ i u v

/-- Definitional characterization of `ReducedBasis.IsAffineSeparableBilin`. -/
theorem isAffineSeparableBilin_def {ι : Type*} [Fintype ι]
    (a : P → V →L[ℝ] V →L[ℝ] ℝ) (θ : ι → P → ℝ) (a₀ : ι → V →L[ℝ] V →L[ℝ] ℝ) :
    IsAffineSeparableBilin a θ a₀ ↔ ∀ (μ : P) (u v : V), a μ u v = ∑ i, θ i μ * a₀ i u v := by
  rfl

/-- Operator-level affine expansion `a μ = ∑ i, θ i μ • a₀ i` of an affine-separable bilinear
family. -/
theorem IsAffineSeparableBilin.eq_sum {ι : Type*} [Fintype ι]
    {a : P → V →L[ℝ] V →L[ℝ] ℝ} {θ : ι → P → ℝ} {a₀ : ι → V →L[ℝ] V →L[ℝ] ℝ}
    (ha : IsAffineSeparableBilin a θ a₀) (μ : P) :
    a μ = ∑ i, θ i μ • a₀ i := by
  ext u v
  rw [ha μ u v]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]

/-- Triangle-inequality operator-norm bound for an affine-separable bilinear form:
`‖a μ‖ ≤ ∑ i, |θ i μ| * ‖a₀ i‖`. -/
theorem IsAffineSeparableBilin.norm_le {ι : Type*} [Fintype ι]
    {a : P → V →L[ℝ] V →L[ℝ] ℝ} {θ : ι → P → ℝ} {a₀ : ι → V →L[ℝ] V →L[ℝ] ℝ}
    (ha : IsAffineSeparableBilin a θ a₀) (μ : P) :
    ‖a μ‖ ≤ ∑ i, |θ i μ| * ‖a₀ i‖ := by
  rw [ha.eq_sum μ]
  calc
    ‖∑ i, θ i μ • a₀ i‖ ≤ ∑ i, ‖θ i μ • a₀ i‖ := norm_sum_le _ _
    _ = ∑ i, |θ i μ| * ‖a₀ i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]

/-- A parametrized family of continuous linear functionals `l : P → StrongDual ℝ V` is
affine-separable with scalar weights `θ` and parameter-independent component functionals `l₀`
when `l μ v = ∑ i, θ i μ * l₀ i v` for all `μ` and `v`. -/
def IsAffineSeparableLinear {ι : Type*} [Fintype ι]
    (l : P → StrongDual ℝ V) (θ : ι → P → ℝ) (l₀ : ι → StrongDual ℝ V) : Prop :=
  ∀ (μ : P) (v : V), l μ v = ∑ i, θ i μ * l₀ i v

/-- Definitional characterization of `ReducedBasis.IsAffineSeparableLinear`. -/
theorem isAffineSeparableLinear_def {ι : Type*} [Fintype ι]
    (l : P → StrongDual ℝ V) (θ : ι → P → ℝ) (l₀ : ι → StrongDual ℝ V) :
    IsAffineSeparableLinear l θ l₀ ↔ ∀ (μ : P) (v : V), l μ v = ∑ i, θ i μ * l₀ i v := by
  rfl

/-- Functional-level affine expansion `l μ = ∑ i, θ i μ • l₀ i` of an affine-separable linear
functional family. -/
theorem IsAffineSeparableLinear.eq_sum {ι : Type*} [Fintype ι]
    {l : P → StrongDual ℝ V} {θ : ι → P → ℝ} {l₀ : ι → StrongDual ℝ V}
    (hl : IsAffineSeparableLinear l θ l₀) (μ : P) :
    l μ = ∑ i, θ i μ • l₀ i := by
  ext v
  rw [hl μ v]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]

/-- Triangle-inequality dual-norm bound for an affine-separable linear functional:
`‖l μ‖ ≤ ∑ i, |θ i μ| * ‖l₀ i‖`. -/
theorem IsAffineSeparableLinear.norm_le {ι : Type*} [Fintype ι]
    {l : P → StrongDual ℝ V} {θ : ι → P → ℝ} {l₀ : ι → StrongDual ℝ V}
    (hl : IsAffineSeparableLinear l θ l₀) (μ : P) :
    ‖l μ‖ ≤ ∑ i, |θ i μ| * ‖l₀ i‖ := by
  rw [hl.eq_sum μ]
  calc
    ‖∑ i, θ i μ • l₀ i‖ ≤ ∑ i, ‖θ i μ • l₀ i‖ := norm_sum_le _ _
    _ = ∑ i, |θ i μ| * ‖l₀ i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]

/-- Affine decomposition of the primal residual for affine-separable `a` and `l`. -/
theorem primalResidual_affine_decomp {ι_a ι_l : Type*} [Fintype ι_a] [Fintype ι_l]
    {a : P → V →L[ℝ] V →L[ℝ] ℝ} {θ_a : ι_a → P → ℝ} {a₀ : ι_a → V →L[ℝ] V →L[ℝ] ℝ}
    {l : P → StrongDual ℝ V} {θ_l : ι_l → P → ℝ} {l₀ : ι_l → StrongDual ℝ V}
    (ha : IsAffineSeparableBilin a θ_a a₀) (hl : IsAffineSeparableLinear l θ_l l₀)
    (μ : P) (u v : V) :
    primalResidual (a μ) (l μ) u v =
      (∑ j, θ_l j μ * l₀ j v) - ∑ i, θ_a i μ * a₀ i u v := by
  rw [primalResidual_apply, hl μ v, ha μ u v]

/-- Affine decomposition of the dual residual for affine-separable `a` and dual right-hand
side `rhs`. -/
theorem dualResidual_affine_decomp {ι_a ι_r : Type*} [Fintype ι_a] [Fintype ι_r]
    {a : P → V →L[ℝ] V →L[ℝ] ℝ} {θ_a : ι_a → P → ℝ} {a₀ : ι_a → V →L[ℝ] V →L[ℝ] ℝ}
    {rhs : P → StrongDual ℝ V} {θ_r : ι_r → P → ℝ} {rhs₀ : ι_r → StrongDual ℝ V}
    (ha : IsAffineSeparableBilin a θ_a a₀) (hr : IsAffineSeparableLinear rhs θ_r rhs₀)
    (μ : P) (p q : V) :
    dualResidual (a μ) (rhs μ) p q =
      (∑ j, θ_r j μ * rhs₀ j q) - ∑ i, θ_a i μ * a₀ i q p := by
  rw [dualResidual_apply, hr μ q, ha μ q p]

end AffineSeparability

section MinTheta

variable {P V : Type*}

/-- The min-theta coercivity lower bound `α₀ * min_{i} (θ i μ / θ i μ₀)` associated with a
reference parameter `μ₀`, reference coercivity constant `α₀`, and affine weights `θ`. -/
def minThetaLowerBound {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ : ι → P → ℝ) (μ₀ : P) (α₀ : ℝ) (μ : P) : ℝ :=
  α₀ * Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ θ i μ / θ i μ₀)

/-- Definitional unfolding of `ReducedBasis.minThetaLowerBound`. -/
theorem minThetaLowerBound_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ : ι → P → ℝ) (μ₀ : P) (α₀ : ℝ) (μ : P) :
    minThetaLowerBound θ μ₀ α₀ μ =
      α₀ * Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ θ i μ / θ i μ₀) := by
  rfl

/-- Strict positivity of `ReducedBasis.minThetaLowerBound` when `α₀ > 0` and all affine weights
at `μ₀` and `μ` are strictly positive. -/
theorem minThetaLowerBound_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → P → ℝ} {μ₀ : P} {α₀ : ℝ} {μ : P}
    (hα₀ : 0 < α₀) (hθ₀ : ∀ i, 0 < θ i μ₀) (hθ : ∀ i, 0 < θ i μ) :
    0 < minThetaLowerBound θ μ₀ α₀ μ := by
  rw [minThetaLowerBound_def]
  refine mul_pos hα₀ ?_
  rw [Finset.lt_inf'_iff]
  intro i _
  exact div_pos (hθ i) (hθ₀ i)

/-- **Min-theta coercivity lower bound**: for a positively weighted affine-separable bilinear
form whose component forms are nonnegative on the diagonal, coercivity with constant `α₀ > 0` at
`μ₀` implies coercivity at `μ` with constant `minThetaLowerBound θ μ₀ α₀ μ`. -/
theorem coercive_of_minThetaLowerBound [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : P → V →L[ℝ] V →L[ℝ] ℝ} {θ : ι → P → ℝ} {a₀ : ι → V →L[ℝ] V →L[ℝ] ℝ}
    {μ₀ : P} {α₀ : ℝ} {μ : P}
    (ha : IsAffineSeparableBilin a θ a₀)
    (hα₀ : 0 < α₀)
    (hcoer₀ : ∀ v : V, α₀ * ‖v‖ ^ 2 ≤ a μ₀ v v)
    (hθ₀ : ∀ i, 0 < θ i μ₀)
    (hθ : ∀ i, 0 < θ i μ)
    (ha₀ : ∀ i (v : V), 0 ≤ a₀ i v v) :
    ∀ v : V, minThetaLowerBound θ μ₀ α₀ μ * ‖v‖ ^ 2 ≤ a μ v v := by
  let m : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ θ i μ / θ i μ₀)
  have hlb_pos : 0 < α₀ * m := by
    simpa only [minThetaLowerBound_def] using minThetaLowerBound_pos hα₀ hθ₀ hθ
  have hm_pos : 0 < m := pos_of_mul_pos_right hlb_pos hα₀.le
  have hm_le : ∀ i : ι, m * θ i μ₀ ≤ θ i μ := fun i ↦
    (le_div_iff₀ (hθ₀ i)).mp (Finset.inf'_le (fun j ↦ θ j μ / θ j μ₀) (Finset.mem_univ i))
  intro v
  rw [minThetaLowerBound_def]
  calc
    α₀ * m * ‖v‖ ^ 2 = m * (α₀ * ‖v‖ ^ 2) := by ring
    _ ≤ m * a μ₀ v v := mul_le_mul_of_nonneg_left (hcoer₀ v) hm_pos.le
    _ = m * ∑ i, θ i μ₀ * a₀ i v v := by rw [ha μ₀ v v]
    _ = ∑ i, m * θ i μ₀ * a₀ i v v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i, θ i μ * a₀ i v v :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm_le i) (ha₀ i v)
    _ = a μ v v := (ha μ v v).symm

/-- Coercivity (`IsCoercive (a μ)`) deduced from `ReducedBasis.coercive_of_minThetaLowerBound`. -/
theorem isCoercive_of_minThetaLowerBound [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : P → V →L[ℝ] V →L[ℝ] ℝ} {θ : ι → P → ℝ} {a₀ : ι → V →L[ℝ] V →L[ℝ] ℝ}
    {μ₀ : P} {α₀ : ℝ} {μ : P}
    (ha : IsAffineSeparableBilin a θ a₀)
    (hα₀ : 0 < α₀)
    (hcoer₀ : ∀ v : V, α₀ * ‖v‖ ^ 2 ≤ a μ₀ v v)
    (hθ₀ : ∀ i, 0 < θ i μ₀)
    (hθ : ∀ i, 0 < θ i μ)
    (ha₀ : ∀ i (v : V), 0 ≤ a₀ i v v) :
    IsCoercive (a μ) := by
  refine ⟨minThetaLowerBound θ μ₀ α₀ μ, minThetaLowerBound_pos hα₀ hθ₀ hθ, fun v ↦ ?_⟩
  have h := coercive_of_minThetaLowerBound ha hα₀ hcoer₀ hθ₀ hθ ha₀ v
  simpa only [mul_assoc, sq] using h

end MinTheta

section APosterioriBounds

variable {V : Type*}

/-- **Subspace primal a posteriori error bound**: if `a` is coercive on `W` with constant `α > 0`
and `u_h ∈ W` satisfies the discrete variational equation on `W`, then for every `u ∈ W`,
`‖u_h - u‖ ≤ ‖(primalResidual a l u).comp W.subtypeL‖ / α`. -/
theorem norm_sub_le_of_coercive_residual [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {l : StrongDual ℝ V}
    {W : Submodule ℝ V} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ W, α * ‖w‖ ^ 2 ≤ a w w)
    {u_h u : V} (hu_h : u_h ∈ W) (hu : u ∈ W)
    (hsol : ∀ v ∈ W, a u_h v = l v) :
    ‖u_h - u‖ ≤ ‖(primalResidual a l u).comp W.subtypeL‖ / α := by
  set e : V := u_h - u
  have heW : e ∈ W := W.sub_mem hu_h hu
  rcases eq_or_lt_of_le (norm_nonneg e) with he0 | he_pos
  · rw [← he0]
    positivity
  · have h1 : α * ‖e‖ ^ 2 ≤ a e e := hcoer e heW
    have h2 : a e e = ((primalResidual a l u).comp W.subtypeL) ⟨e, heW⟩ := by
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, primalResidual_apply]
      rw [show a e e = a u_h e - a u e by rw [show a e = a u_h - a u from map_sub a u_h u,
        sub_apply], hsol e heW]
    have h3 : ((primalResidual a l u).comp W.subtypeL) ⟨e, heW⟩ ≤
        ‖(primalResidual a l u).comp W.subtypeL‖ * ‖e‖ := by
      have hle := ((primalResidual a l u).comp W.subtypeL).le_opNorm ⟨e, heW⟩
      rw [Real.norm_eq_abs] at hle
      exact (le_abs_self _).trans hle
    have h4 : α * ‖e‖ * ‖e‖ ≤ ‖(primalResidual a l u).comp W.subtypeL‖ * ‖e‖ := by
      calc
        α * ‖e‖ * ‖e‖ = α * ‖e‖ ^ 2 := by ring
        _ ≤ a e e := h1
        _ = ((primalResidual a l u).comp W.subtypeL) ⟨e, heW⟩ := h2
        _ ≤ ‖(primalResidual a l u).comp W.subtypeL‖ * ‖e‖ := h3
    rw [le_div_iff₀ hα, mul_comm]
    exact le_of_mul_le_mul_right h4 he_pos

/-- **Full-space primal a posteriori error bound**: for a coercive bilinear form `a` with
coercivity constant `α > 0`, the distance from any `u : V` to `h_a.solutionOfFunctional l` is
bounded by `‖primalResidual a l u‖ / α`. -/
theorem norm_solutionOfFunctional_sub_le
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (l : StrongDual ℝ V) (u : V) :
    ‖h_a.solutionOfFunctional l - u‖ ≤ ‖primalResidual a l u‖ / α := by
  have heq : h_a.solutionOfFunctional l - u =
      h_a.solutionOfFunctional (primalResidual a l u) :=
    h_a.eq_solutionOfFunctional fun v ↦ (primalResidual_sub_solutionOfFunctional h_a l u v).symm
  rw [heq]
  exact h_a.norm_solutionOfFunctional_le hα hcoer (primalResidual a l u)

/-- **Subspace dual a posteriori error bound** (exact right-hand side): if `a` is coercive on `W`
with constant `α > 0` and `p_h ∈ W` satisfies `a q p_h = rhs q` for all `q ∈ W`, then for every
`p ∈ W`, `‖p_h - p‖ ≤ ‖(dualResidual a rhs p).comp W.subtypeL‖ / α`. -/
theorem norm_sub_le_of_coercive_dual_residual [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {rhs : StrongDual ℝ V}
    {W : Submodule ℝ V} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ W, α * ‖w‖ ^ 2 ≤ a w w)
    {p_h p : V} (hp_h : p_h ∈ W) (hp : p ∈ W)
    (hsol : ∀ q ∈ W, a q p_h = rhs q) :
    ‖p_h - p‖ ≤ ‖(dualResidual a rhs p).comp W.subtypeL‖ / α := by
  exact norm_sub_le_of_coercive_residual (a := a.flip) (l := rhs) hα
    (fun w hw ↦ by simpa only [ContinuousLinearMap.flip_apply] using hcoer w hw)
    hp_h hp (fun q hq ↦ by simpa only [ContinuousLinearMap.flip_apply] using hsol q hq)

/-- **Subspace dual a posteriori error bound with perturbed right-hand side**: if `p_h ∈ W`
solves `a q p_h = rhs_exact q` on `W` while the dual residual is evaluated against an approximate
right-hand side `rhs_approx`, then
`‖p_h - p‖ ≤ (‖(dualResidual a rhs_approx p).comp W.subtypeL‖ +
  ‖(rhs_exact - rhs_approx).comp W.subtypeL‖) / α`. -/
theorem norm_sub_le_of_coercive_dual_perturbed_residual
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {rhs_exact rhs_approx : StrongDual ℝ V}
    {W : Submodule ℝ V} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ W, α * ‖w‖ ^ 2 ≤ a w w)
    {p_h p : V} (hp_h : p_h ∈ W) (hp : p ∈ W)
    (hsol : ∀ q ∈ W, a q p_h = rhs_exact q) :
    ‖p_h - p‖ ≤
      (‖(dualResidual a rhs_approx p).comp W.subtypeL‖ +
        ‖(rhs_exact - rhs_approx).comp W.subtypeL‖) / α := by
  have hbase : ‖p_h - p‖ ≤ ‖(dualResidual a rhs_exact p).comp W.subtypeL‖ / α :=
    norm_sub_le_of_coercive_dual_residual hα hcoer hp_h hp hsol
  have htri :
      ‖(dualResidual a rhs_exact p).comp W.subtypeL‖ ≤
        ‖(dualResidual a rhs_approx p).comp W.subtypeL‖ +
          ‖(rhs_exact - rhs_approx).comp W.subtypeL‖ := by
    rw [dualResidual_eq_add_sub a rhs_exact rhs_approx p, ContinuousLinearMap.add_comp]
    exact norm_add_le _ _
  exact hbase.trans (div_le_div_of_nonneg_right htri hα.le)

end APosterioriBounds

end ReducedBasis
