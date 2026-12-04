module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.NumericalAnalysis.FiniteElement.CoupledGalerkin

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Linear Biot Poroelasticity, Continuum Weak Identities, and Monolithic Time Stepping

Mathematical theory for linear Biot poroelasticity on finite-dimensional Euclidean
domains and abstract real Hilbert spaces:

1. **Isotropic linear elasticity and Biot constitutive laws**: Lamé shear modulus `shearModulus`,
   Lamé first parameter `lameFirstParam`, Skempton storativity `skemptonStorativity`, hydraulic
   mobility `hydraulicMobility`, linear Hooke stress `hookeStress`, Biot effective total stress
   `biotStress`, symmetry, linearity, trace, engineering-constant representation, and Frobenius
   strain-energy identity.
2. **Continuum Biot poroelastic differential operators and weak integration by parts**:
   `hookeStressField`, `biotStressField`, and `darcyVelocity` on `EuclideanSpace ℝ (Fin d)`
   built on `PaperLib.Analysis.PDE` operators, pointwise divergence/Darcy-Laplacian identities,
   and De Giorgi–Gauss–Green weak identities on bounded sets of locally finite perimeter
   (pressure–divergence skew duality, symmetric stress–strain integration by parts, and Darcy
   diffusion Green identity).
3. **Monolithic coupled Biot variational formulation, time stepping, and Rodrigo stabilization**:
   first- and second-order backward difference quotients `backwardDiff1` and `backwardDiff2`,
   the antisymmetric coupled block monolithic form `biotMonolithicBilin` built via
   `ContinuousLinearMap.coupledBlockForm`, the Biot energy quadratic functional `biotEnergyNormSq`,
   exact diagonal cancellation, energy lower bounds, coercivity, Lax–Milgram unique solvability
   and stability estimates, split-row backward-Euler variational equivalence, and Rodrigo
   pressure-Laplacian stabilization `biotStabilizedMonolithicBilin` with coercivity at vanishing
   storativity/permeability and quantitative perturbation error bounds.
4. **Nontrivial `[Nontrivial]` witnesses**: concrete `EuclideanSpace ℝ (Fin 2)` and
   `EuclideanSpace ℝ (Fin 3)` pure-shear stress computations, coercive Biot monolithic form
   solvability, and unstabilized degeneracy versus Rodrigo stabilization coercivity.

## Main declarations

- `Elasticity.shearModulus`, `Elasticity.lameFirstParam`, `Elasticity.skemptonStorativity`,
  `Elasticity.hydraulicMobility`, `Elasticity.shearModulus_pos`, `Elasticity.lameFirstParam_pos`,
  `Elasticity.lameFirstParam_nonneg`, `Elasticity.skemptonStorativity_pos`,
  `Elasticity.hydraulicMobility_pos`, `Elasticity.two_mul_shearModulus_eq`.
- `Elasticity.hookeStress`, `Elasticity.biotStress`, `Elasticity.hookeStress_engineering`,
  `Elasticity.isSymm_hookeStress`, `Elasticity.isSymm_biotStress`,
  `Elasticity.frobenius_inner_hookeStress_self`, `Elasticity.frobenius_inner_biotStress_self`.
- `Elasticity.hookeStressField`, `Elasticity.biotStressField`, `Elasticity.darcyVelocity`,
  `Elasticity.divMatrix_biotStressField`, `Elasticity.spatialDiv_darcyVelocity`,
  `Elasticity.darcyVelocity_add_const`, `Elasticity.darcyVelocity_smul`.
- `Elasticity.integral_inner_spatialGrad_add_mul_spatialDiv`,
  `Elasticity.integral_inner_spatialGrad_eq_neg_integral_mul_spatialDiv`,
  `Elasticity.neg_integral_inner_divMatrix_eq_integral_inner_symmGrad`,
  `Elasticity.neg_integral_inner_divMatrix_eq_integral_inner_symmGrad_of_zero_bdy`,
  `Elasticity.integral_mul_spatialDiv_darcyVelocity_eq_zero_bdy`.
- `Elasticity.backwardDiff1`, `Elasticity.backwardDiff2`,
  `Elasticity.biotMonolithicBilin`, `Elasticity.biotEnergyNormSq`,
  `Elasticity.biotMonolithicBilin_self`,
  `Elasticity.biotEnergyNormSq_le_biotMonolithicBilin_self`,
  `Elasticity.isCoercive_biotMonolithicBilin`,
  `Elasticity.existsUnique_biotMonolithicBilin`,
  `Elasticity.norm_solution_biotMonolithicBilin_le`,
  `Elasticity.forall_biotMonolithicBilin_eq_iff`,
  `Elasticity.forall_biotMonolithicBilin_backwardEuler_iff`.
- `Elasticity.biotStabilizedMonolithicBilin`,
  `Elasticity.isCoercive_biotStabilizedMonolithicBilin`,
  `Elasticity.isCoercive_biotStabilizedMonolithicBilin_of_degenerate`,
  `Elasticity.existsUnique_biotStabilizedMonolithicBilin`,
  `Elasticity.norm_sub_biotStabilizedMonolithicBilin_le`.
- `Elasticity.hookeStress_pureShear_fin_two`, `Elasticity.hookeStress_pureShear_fin_three`,
  `Elasticity.biotMonolithicWitness_fin_two_solvable`,
  `Elasticity.biotStabilizedWitness_fin_two_coercive_vs_degenerate`,
  `Elasticity.biotStabilizedWitness_fin_three_coercive_vs_degenerate`.
-/

@[expose] public section

noncomputable section

namespace Elasticity

open ContinuousLinearMap InnerProductSpace Laplacian Matrix MeasureTheory PaperLib.Analysis.PDE
  Set TauCeti
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

private lemma frobenius_inner_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ⟪(1 : Matrix ι ι ℝ), A⟫_ℝ = A.trace := by
  rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma frobenius_inner_smul_left_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_smul_left, RCLike.conj_to_real]

/-! ### 1. Isotropic Linear Elasticity and Biot Poroelastic Constitutive Relations -/

section ConstitutiveParameters

/-- Lamé shear modulus $\mu_s = E / (2 (1 + \nu))$ from Young's modulus $E$ and Poisson's ratio
$\nu$. -/
def shearModulus (E ν : ℝ) : ℝ := E / (2 * (1 + ν))

/-- Definitional unfolding of `Elasticity.shearModulus`. -/
theorem shearModulus_def (E ν : ℝ) : shearModulus E ν = E / (2 * (1 + ν)) := rfl

/-- Lamé first parameter $\lambda = E \nu / ((1 + \nu) (1 - 2 \nu))$ from Young's modulus $E$ and
Poisson's ratio $\nu$. -/
def lameFirstParam (E ν : ℝ) : ℝ := E * ν / ((1 + ν) * (1 - 2 * ν))

/-- Definitional unfolding of `Elasticity.lameFirstParam`. -/
theorem lameFirstParam_def (E ν : ℝ) :
    lameFirstParam E ν = E * ν / ((1 + ν) * (1 - 2 * ν)) := rfl

/-- Constrained specific storage coefficient (Skempton storativity)
$S_\varepsilon = 3 \alpha (1 - \alpha B) (1 - 2 \nu) / (B E)$ in terms of Young's modulus $E$,
Poisson's ratio $\nu$, Biot–Willis coefficient $\alpha$, and Skempton coefficient $B$. -/
def skemptonStorativity (E ν α B : ℝ) : ℝ :=
  3 * α * (1 - α * B) * (1 - 2 * ν) / (B * E)

/-- Definitional unfolding of `Elasticity.skemptonStorativity`. -/
theorem skemptonStorativity_def (E ν α B : ℝ) :
    skemptonStorativity E ν α B = 3 * α * (1 - α * B) * (1 - 2 * ν) / (B * E) := rfl

/-- Darcy hydraulic mobility $\kappa / \mu_f$ from intrinsic permeability $\kappa$ and dynamic
fluid viscosity $\mu_f$. -/
def hydraulicMobility (κ μf : ℝ) : ℝ := κ / μf

/-- Definitional unfolding of `Elasticity.hydraulicMobility`. -/
theorem hydraulicMobility_def (κ μf : ℝ) : hydraulicMobility κ μf = κ / μf := rfl

@[simp, grind =]
theorem shearModulus_zero_left (ν : ℝ) : shearModulus 0 ν = 0 := by
  rw [shearModulus_def, zero_div]

@[simp, grind =]
theorem lameFirstParam_zero_left (ν : ℝ) : lameFirstParam 0 ν = 0 := by
  rw [lameFirstParam_def, zero_mul, zero_div]

@[simp, grind =]
theorem lameFirstParam_zero_right (E : ℝ) : lameFirstParam E 0 = 0 := by
  rw [lameFirstParam_def, mul_zero, zero_div]

@[simp, grind =]
theorem hydraulicMobility_zero_left (μf : ℝ) : hydraulicMobility 0 μf = 0 := by
  rw [hydraulicMobility_def, zero_div]

/-- Positivity of `shearModulus E ν` for $E > 0$ and $\nu > -1$. -/
theorem shearModulus_pos {E ν : ℝ} (hE : 0 < E) (hν : -1 < ν) : 0 < shearModulus E ν := by
  rw [shearModulus_def]
  exact div_pos hE (by linarith)

/-- Exact identity $2 \mu_s = E / (1 + \nu)$. -/
theorem two_mul_shearModulus_eq (E ν : ℝ) : 2 * shearModulus E ν = E / (1 + ν) := by
  rw [shearModulus_def, mul_div_assoc', mul_div_mul_left E (1 + ν) two_ne_zero]

/-- Positivity of `lameFirstParam E ν` for $E > 0$ and $0 < \nu < 1/2$. -/
theorem lameFirstParam_pos {E ν : ℝ} (hE : 0 < E) (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2) :
    0 < lameFirstParam E ν := by
  rw [lameFirstParam_def]
  exact div_pos (mul_pos hE hν₀) (mul_pos (by linarith) (by linarith))

/-- Nonnegativity of `lameFirstParam E ν` for $E \ge 0$ and $0 \le \nu < 1/2$. -/
theorem lameFirstParam_nonneg {E ν : ℝ} (hE : 0 ≤ E) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1 / 2) :
    0 ≤ lameFirstParam E ν := by
  rw [lameFirstParam_def]
  exact div_nonneg (mul_nonneg hE hν₀) (mul_pos (by linarith) (by linarith)).le

/-- Positivity of `skemptonStorativity E ν α B` when $E > 0$, $\nu < 1/2$, $\alpha > 0$, $B > 0$,
and $\alpha B < 1$. -/
theorem skemptonStorativity_pos {E ν α B : ℝ} (hE : 0 < E) (hν : ν < 1 / 2) (hα : 0 < α)
    (hB : 0 < B) (hαB : α * B < 1) : 0 < skemptonStorativity E ν α B := by
  rw [skemptonStorativity_def]
  have hnum : 0 < 3 * α * (1 - α * B) * (1 - 2 * ν) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  exact div_pos hnum (mul_pos hB hE)

/-- Nonnegativity of `skemptonStorativity E ν α B` when $E > 0$, $\nu \le 1/2$, $\alpha \ge 0$,
$B > 0$, and $\alpha B \le 1$. -/
theorem skemptonStorativity_nonneg {E ν α B : ℝ} (hE : 0 < E) (hν : ν ≤ 1 / 2) (hα : 0 ≤ α)
    (hB : 0 < B) (hαB : α * B ≤ 1) : 0 ≤ skemptonStorativity E ν α B := by
  rw [skemptonStorativity_def]
  have hnum : 0 ≤ 3 * α * (1 - α * B) * (1 - 2 * ν) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  exact div_nonneg hnum (mul_pos hB hE).le

/-- Positivity of `hydraulicMobility κ μf` for $\kappa > 0$ and $\mu_f > 0$. -/
theorem hydraulicMobility_pos {κ μf : ℝ} (hκ : 0 < κ) (hμf : 0 < μf) :
    0 < hydraulicMobility κ μf :=
  div_pos hκ hμf

/-- Nonnegativity of `hydraulicMobility κ μf` for $\kappa \ge 0$ and $\mu_f > 0$. -/
theorem hydraulicMobility_nonneg {κ μf : ℝ} (hκ : 0 ≤ κ) (hμf : 0 < μf) :
    0 ≤ hydraulicMobility κ μf :=
  div_nonneg hκ hμf.le

end ConstitutiveParameters

section StressConstitutive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isotropic linear elastic Hooke stress tensor
$\sigma_{\mathrm{el}}(\varepsilon) = 2 \mu_s \varepsilon + \lambda (\mathrm{tr}\,\varepsilon) I$.
-/
def hookeStress (lam μs : ℝ) (ε : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 * μs) • ε + (lam * ε.trace) • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `Elasticity.hookeStress`. -/
theorem hookeStress_def (lam μs : ℝ) (ε : Matrix ι ι ℝ) :
    hookeStress lam μs ε = (2 * μs) • ε + (lam * ε.trace) • (1 : Matrix ι ι ℝ) := rfl

@[simp, grind =]
theorem hookeStress_apply (lam μs : ℝ) (ε : Matrix ι ι ℝ) (i j : ι) :
    hookeStress lam μs ε i j =
      (2 * μs) * ε i j + (lam * ε.trace) * (1 : Matrix ι ι ℝ) i j := rfl

@[simp, grind =]
theorem hookeStress_zero (lam μs : ℝ) : hookeStress lam μs (0 : Matrix ι ι ℝ) = 0 := by
  ext i j; simp

theorem hookeStress_add (lam μs : ℝ) (ε₁ ε₂ : Matrix ι ι ℝ) :
    hookeStress lam μs (ε₁ + ε₂) = hookeStress lam μs ε₁ + hookeStress lam μs ε₂ := by
  ext i j; simp only [hookeStress_apply, Matrix.add_apply, trace_add]; ring

theorem hookeStress_sub (lam μs : ℝ) (ε₁ ε₂ : Matrix ι ι ℝ) :
    hookeStress lam μs (ε₁ - ε₂) = hookeStress lam μs ε₁ - hookeStress lam μs ε₂ := by
  ext i j; simp only [hookeStress_apply, Matrix.sub_apply, trace_sub]; ring

theorem hookeStress_smul (lam μs c : ℝ) (ε : Matrix ι ι ℝ) :
    hookeStress lam μs (c • ε) = c • hookeStress lam μs ε := by
  ext i j; simp only [hookeStress_apply, Matrix.smul_apply, trace_smul, smul_eq_mul]; ring

theorem hookeStress_transpose (lam μs : ℝ) (ε : Matrix ι ι ℝ) :
    hookeStress lam μs εᵀ = (hookeStress lam μs ε)ᵀ := by
  ext i j
  simp only [hookeStress_apply, transpose_apply, trace_transpose, Matrix.one_apply]
  by_cases h : j = i
  · subst h; ring
  · simp [h, Ne.symm h]

/-- Hooke's law preserves matrix symmetry. -/
theorem isSymm_hookeStress {lam μs : ℝ} {ε : Matrix ι ι ℝ} (hε : ε.IsSymm) :
    (hookeStress lam μs ε).IsSymm := by
  rw [IsSymm, ← hookeStress_transpose, hε.eq]

/-- Trace of the isotropic Hooke stress tensor:
$\mathrm{tr}(\sigma_{\mathrm{el}}(\varepsilon)) = (2 \mu_s + d \lambda) \mathrm{tr}(\varepsilon)$.
-/
@[simp, grind =]
theorem trace_hookeStress (lam μs : ℝ) (ε : Matrix ι ι ℝ) :
    (hookeStress lam μs ε).trace = (2 * μs + (Fintype.card ι : ℝ) * lam) * ε.trace := by
  rw [hookeStress_def, trace_add, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul]
  ring

/-- Engineering-constant form of Hooke's law in terms of Young's modulus $E$ and Poisson's ratio
$\nu$. -/
theorem hookeStress_engineering (E ν : ℝ) (ε : Matrix ι ι ℝ) :
    hookeStress (lameFirstParam E ν) (shearModulus E ν) ε =
      (E / (1 + ν)) • ε +
        (E * ν / ((1 + ν) * (1 - 2 * ν)) * ε.trace) • (1 : Matrix ι ι ℝ) := by
  rw [hookeStress_def, two_mul_shearModulus_eq, lameFirstParam_def]

/-- Frobenius elastic strain-energy identity:
$\langle \sigma_{\mathrm{el}}(\varepsilon), \varepsilon \rangle_{\mathrm{F}} =
2 \mu_s \|\varepsilon\|_{\mathrm{F}}^2 + \lambda (\mathrm{tr}\, \varepsilon)^2$. -/
theorem frobenius_inner_hookeStress_self (lam μs : ℝ) (ε : Matrix ι ι ℝ) :
    ⟪hookeStress lam μs ε, ε⟫_ℝ = 2 * μs * ‖ε‖ ^ 2 + lam * ε.trace ^ 2 := by
  rw [hookeStress_def, inner_add_left, frobenius_inner_smul_left_real,
    frobenius_inner_smul_left_real, real_inner_self_eq_norm_sq, frobenius_inner_one_left]
  ring

/-- Nonnegativity of the elastic strain energy for $\mu_s \ge 0$ and $\lambda \ge 0$. -/
theorem frobenius_inner_hookeStress_self_nonneg {lam μs : ℝ} (hlam : 0 ≤ lam) (hμs : 0 ≤ μs)
    (ε : Matrix ι ι ℝ) : 0 ≤ ⟪hookeStress lam μs ε, ε⟫_ℝ := by
  rw [frobenius_inner_hookeStress_self]
  positivity

/-- Biot total stress tensor combining linear elastic Hooke stress and pore-pressure coupling:
$\sigma(\varepsilon, p) = \sigma_{\mathrm{el}}(\varepsilon) - \alpha p I$. -/
def biotStress (lam μs α : ℝ) (ε : Matrix ι ι ℝ) (p : ℝ) : Matrix ι ι ℝ :=
  hookeStress lam μs ε - (α * p) • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `Elasticity.biotStress`. -/
theorem biotStress_def (lam μs α : ℝ) (ε : Matrix ι ι ℝ) (p : ℝ) :
    biotStress lam μs α ε p = hookeStress lam μs ε - (α * p) • (1 : Matrix ι ι ℝ) := rfl

@[simp, grind =]
theorem biotStress_apply (lam μs α : ℝ) (ε : Matrix ι ι ℝ) (p : ℝ) (i j : ι) :
    biotStress lam μs α ε p i j =
      hookeStress lam μs ε i j - (α * p) * (1 : Matrix ι ι ℝ) i j := rfl

@[simp, grind =]
theorem biotStress_zero_pressure (lam μs α : ℝ) (ε : Matrix ι ι ℝ) :
    biotStress lam μs α ε 0 = hookeStress lam μs ε := by
  rw [biotStress_def, mul_zero, zero_smul, sub_zero]

theorem biotStress_zero (lam μs α : ℝ) : biotStress lam μs α (0 : Matrix ι ι ℝ) 0 = 0 := by
  simp [biotStress_def]

theorem biotStress_add (lam μs α : ℝ) (ε₁ ε₂ : Matrix ι ι ℝ) (p₁ p₂ : ℝ) :
    biotStress lam μs α (ε₁ + ε₂) (p₁ + p₂) =
      biotStress lam μs α ε₁ p₁ + biotStress lam μs α ε₂ p₂ := by
  ext i j; simp only [biotStress_apply, hookeStress_add, Matrix.add_apply]; ring

theorem biotStress_smul (lam μs α c : ℝ) (ε : Matrix ι ι ℝ) (p : ℝ) :
    biotStress lam μs α (c • ε) (c * p) = c • biotStress lam μs α ε p := by
  ext i j
  simp only [biotStress_apply, hookeStress_smul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Biot total stress is symmetric whenever the strain tensor $\varepsilon$ is symmetric. -/
theorem isSymm_biotStress {lam μs α : ℝ} {ε : Matrix ι ι ℝ} (hε : ε.IsSymm) (p : ℝ) :
    (biotStress lam μs α ε p).IsSymm := by
  rw [biotStress_def]
  exact (isSymm_hookeStress hε).sub (isSymm_one.smul (α * p))

/-- Trace of the Biot total stress tensor. -/
@[simp, grind =]
theorem trace_biotStress (lam μs α : ℝ) (ε : Matrix ι ι ℝ) (p : ℝ) :
    (biotStress lam μs α ε p).trace =
      (2 * μs + (Fintype.card ι : ℝ) * lam) * ε.trace - (Fintype.card ι : ℝ) * (α * p) := by
  rw [biotStress_def, trace_sub, trace_hookeStress, trace_smul, trace_one, smul_eq_mul]
  ring

/-- Frobenius pairing of Biot total stress with strain $\varepsilon$:
$\langle \sigma(\varepsilon, p), \varepsilon \rangle_{\mathrm{F}} =
2 \mu_s \|\varepsilon\|_{\mathrm{F}}^2 + \lambda (\mathrm{tr}\, \varepsilon)^2
- \alpha p\, \mathrm{tr}(\varepsilon)$. -/
theorem frobenius_inner_biotStress_self (lam μs α : ℝ) (ε : Matrix ι ι ℝ) (p : ℝ) :
    ⟪biotStress lam μs α ε p, ε⟫_ℝ =
      2 * μs * ‖ε‖ ^ 2 + lam * ε.trace ^ 2 - α * p * ε.trace := by
  rw [biotStress_def, inner_sub_left, frobenius_inner_hookeStress_self,
    frobenius_inner_smul_left_real, frobenius_inner_one_left]

end StressConstitutive

/-! ### 2. Continuum Biot Operators and De Giorgi–Gauss–Green Weak Identities -/

section ContinuumOperators

variable {d : ℕ}

/-- Spatial Hooke elastic stress field $\sigma_{\mathrm{el}}(u)(x) =
\sigma_{\mathrm{el}}(\varepsilon(u)(x))$ for a displacement field $u$ on $\mathbb{R}^d$. -/
def hookeStressField (lam μs : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  hookeStress lam μs (symmGrad u x)

/-- Definitional unfolding of `Elasticity.hookeStressField`. -/
theorem hookeStressField_def (lam μs : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    hookeStressField lam μs u x = hookeStress lam μs (symmGrad u x) := rfl

@[simp, grind =]
theorem hookeStressField_apply (lam μs : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hookeStressField lam μs u x i j =
      (2 * μs) * symmGrad u x i j +
        (lam * spatialDiv u x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rw [hookeStressField_def, hookeStress_apply, trace_symmGrad]

/-- `hookeStressField lam μs u x` is always symmetric. -/
theorem isSymm_hookeStressField (lam μs : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (hookeStressField lam μs u x).IsSymm :=
  isSymm_hookeStress (isSymm_symmGrad u x)

/-- Spatial Biot total stress field
$\sigma(u, p)(x) = \sigma_{\mathrm{el}}(\varepsilon(u)(x)) - \alpha p(x) I$. -/
def biotStressField (lam μs α : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  biotStress lam μs α (symmGrad u x) (p x)

/-- Definitional unfolding of `Elasticity.biotStressField`. -/
theorem biotStressField_def (lam μs α : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    biotStressField lam μs α u p x = biotStress lam μs α (symmGrad u x) (p x) := rfl

@[simp, grind =]
theorem biotStressField_apply (lam μs α : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    biotStressField lam μs α u p x i j =
      hookeStressField lam μs u x i j - (α * p x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl

/-- `biotStressField lam μs α u p x` is always symmetric. -/
theorem isSymm_biotStressField (lam μs α : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (biotStressField lam μs α u p x).IsSymm :=
  isSymm_biotStress (isSymm_symmGrad u x) (p x)

/-- Darcy seepage velocity field $q(p)(x) = -(\kappa / \mu_f) \nabla p(x)$. -/
def darcyVelocity (κ μf : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(hydraulicMobility κ μf) • spatialGrad p x

/-- Definitional unfolding of `Elasticity.darcyVelocity`. -/
theorem darcyVelocity_def (κ μf : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    darcyVelocity κ μf p x = -(hydraulicMobility κ μf) • spatialGrad p x := rfl

@[simp, grind =]
theorem darcyVelocity_apply (κ μf : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    darcyVelocity κ μf p x i = -(hydraulicMobility κ μf) * partialDeriv i p x := rfl

/-- Adding a constant hydrostatic pressure shift does not change the Darcy velocity. -/
theorem darcyVelocity_add_const (κ μf c : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x) :
    darcyVelocity κ μf (fun y ↦ p y + c) x = darcyVelocity κ μf p x := by
  ext i
  rw [darcyVelocity_apply, darcyVelocity_apply,
    partialDeriv_add i hp (differentiableAt_const c), partialDeriv_const, add_zero]

/-- Scaling the pressure field scales the Darcy velocity linearly. -/
theorem darcyVelocity_smul (κ μf c : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x) :
    darcyVelocity κ μf (fun y ↦ c * p y) x = c • darcyVelocity κ μf p x := by
  ext i
  rw [darcyVelocity_apply, PiLp.smul_apply, darcyVelocity_apply, smul_eq_mul]
  have hsmul : (fun y ↦ c * p y) = fun y ↦ c • p y := rfl
  rw [hsmul, partialDeriv_const_smul i c hp, smul_eq_mul]
  ring

/-- Pointwise divergence of the Biot total stress field:
$\nabla \cdot \sigma(u, p) = \nabla \cdot \sigma_{\mathrm{el}}(u) - \alpha \nabla p$. -/
theorem divMatrix_biotStressField (lam μs α : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ hookeStressField lam μs u y i j) x)
    (hp : DifferentiableAt ℝ p x) :
    divMatrix (biotStressField lam μs α u p) x =
      divMatrix (hookeStressField lam μs u) x - α • spatialGrad p x := by
  ext i
  rw [divMatrix_apply, PiLp.sub_apply, divMatrix_apply, PiLp.smul_apply, spatialGrad_apply,
    smul_eq_mul]
  have hterm : ∀ j : Fin d,
      partialDeriv j (fun y ↦ biotStressField lam μs α u p y i j) x =
        partialDeriv j (fun y ↦ hookeStressField lam μs u y i j) x -
          if j = i then α * partialDeriv i p x else 0 := by
    intro j
    have hfun : (fun y ↦ biotStressField lam μs α u p y i j) =
        fun y ↦ hookeStressField lam μs u y i j -
          (α * (1 : Matrix (Fin d) (Fin d) ℝ) i j) • p y := by
      funext y; simp only [biotStressField_apply, smul_eq_mul]; ring
    have hconst : DifferentiableAt ℝ
        (fun y ↦ (α * (1 : Matrix (Fin d) (Fin d) ℝ) i j) • p y) x :=
      hp.const_smul (α * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    rw [hfun, partialDeriv_sub j (hu i j) hconst, partialDeriv_const_smul j _ hp, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Ne.symm hji, hji]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Pointwise divergence of the Darcy velocity equals $-(\kappa / \mu_f) \Delta p$ for $C^2$
pressure fields. -/
theorem spatialDiv_darcyVelocity (κ μf : ℝ) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : ContDiffAt ℝ 2 p x) :
    spatialDiv (darcyVelocity κ μf p) x = -(hydraulicMobility κ μf) * Δ p x := by
  have hgrad_diff : ∀ i : Fin d, DifferentiableAt ℝ (partialDeriv i p) x := fun i ↦
    (ContDiffAt.partialDeriv hp (m := 1) (by norm_num) i).differentiableAt (by norm_num)
  rw [spatialDiv_apply, ← spatialDiv_spatialGrad hp, spatialDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ darcyVelocity κ μf p y i) =
      fun y ↦ (-(hydraulicMobility κ μf)) • partialDeriv i p y := by
    funext y; simp only [darcyVelocity_apply, smul_eq_mul]
  rw [hfun, partialDeriv_const_smul i _ (hgrad_diff i), smul_eq_mul]
  rfl

end ContinuumOperators

section DeGiorgiWeakBiot

variable {d : ℕ}

private lemma contDiffOn_spatialGrad_of_contDiffOn {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hm : m + 1 ≤ n) :
    ContDiffOn ℝ m (spatialGrad f) U := by
  have hEq : spatialGrad f =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
        fderiv ℝ f := funext fun y ↦ spatialGrad_eq_gradient f y
  rw [hEq]
  intro x hx
  have hf' : ContDiffAt ℝ m (fderiv ℝ f) x := (hf.contDiffAt (hU.mem_nhds hx)).fderiv_right hm
  exact (((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.contDiff).contDiffAt.comp x
      hf').contDiffWithinAt

private lemma integrableOn_of_continuousOn_closure {F : Type*} [NormedAddCommGroup F]
    {s U : Set (EuclideanSpace ℝ (Fin d))} (hs_bdd : Bornology.IsBounded s) (hsub : closure s ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContinuousOn f U) :
    IntegrableOn f s volume :=
  ((hf.mono hsub).integrableOn_compact hs_bdd.isCompact_closure).mono_set subset_closure

private lemma nullMeasurableSet_of_perimeter {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) : NullMeasurableSet s volume := by
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    hs.nullMeasurableSet_restrict

/-- **Pressure–divergence skew-duality identity on bounded sets of locally finite perimeter**:
$$\int_\Omega \langle \nabla p, v \rangle + \int_\Omega p\, \mathrm{div}\, v
  = \int_{\partial^* \Omega} p \langle v, \nu_\Omega \rangle \, \mathrm{d}\mathcal{H}^{d-1}.$$ -/
theorem integral_inner_spatialGrad_add_mul_spatialDiv
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffOn ℝ 1 p U) (hv : ContDiffOn ℝ 1 v U) :
    (∫ x in Ω, ⟪spatialGrad p x, v x⟫_ℝ) + (∫ x in Ω, p x * spatialDiv v x) =
      ∫ y in reducedBoundary volume ⊤ Ω,
        p y * ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] := by
  have hsm := nullMeasurableSet_of_perimeter hΩ
  have hgrad_cont : ContinuousOn (spatialGrad p) U :=
    (contDiffOn_spatialGrad_of_contDiffOn (m := 0) hp hU (by norm_num)).continuousOn
  have hdiv_cont : ContinuousOn (spatialDiv v) U :=
    (ContDiffOn.sum fun i _ ↦
      ContDiffOn.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hv
        (mapsTo_univ _ _)) hU (m := 0) (by norm_num) i).continuousOn
  have hint1 : IntegrableOn (fun x ↦ ⟪spatialGrad p x, v x⟫_ℝ) Ω volume :=
    integrableOn_of_continuousOn_closure hΩ_bdd hsub (hgrad_cont.inner hv.continuousOn)
  have hint2 : IntegrableOn (fun x ↦ p x * spatialDiv v x) Ω volume :=
    integrableOn_of_continuousOn_closure hΩ_bdd hsub (hp.continuousOn.mul hdiv_cont)
  have hGG := integral_spatialDiv_eq_integral_inner_outerNormal hΩ hΩ_bdd hU hsub
    (φ := fun y ↦ p y • v y) (hp.smul hv)
  have hpt : ∫ x in Ω, spatialDiv (fun y ↦ p y • v y) x =
      ∫ x in Ω, (⟪spatialGrad p x, v x⟫_ℝ + p x * spatialDiv v x) := by
    refine setIntegral_congr_ae₀ hsm ?_
    filter_upwards with x hx
    have hxU : x ∈ U := hsub (subset_closure hx)
    exact spatialDiv_smul ((hp.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      ((hv.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
  rw [← integral_add hint1 hint2, ← hpt, hGG]
  exact setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y _ ↦
    real_inner_smul_left _ _ _

/-- Homogeneous boundary specialization of pressure–divergence skew duality: if $p \cdot v = 0$ on
the reduced boundary $\partial^* \Omega$, then
$\int_\Omega \langle \nabla p, v \rangle = -\int_\Omega p\, \mathrm{div}\, v$. -/
theorem integral_inner_spatialGrad_eq_neg_integral_mul_spatialDiv
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffOn ℝ 1 p U) (hv : ContDiffOn ℝ 1 v U)
    (hbdy : ∀ y ∈ reducedBoundary volume ⊤ Ω, p y • v y = 0) :
    ∫ x in Ω, ⟪spatialGrad p x, v x⟫_ℝ = -∫ x in Ω, p x * spatialDiv v x := by
  have h := integral_inner_spatialGrad_add_mul_spatialDiv hΩ hΩ_bdd hU hsub hp hv
  have hzero : ∫ y in reducedBoundary volume ⊤ Ω,
      p y * ⟪v y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      rw [← real_inner_smul_left, hbdy y hy, inner_zero_left]
  linarith

/-- Pointwise divergence identity for a globally symmetric matrix field $\sigma$ contracted with a
vector field $v$:
$\mathrm{div}(\sigma v) = \langle \mathrm{div}\,\sigma, v \rangle +
\langle \sigma, \varepsilon(v) \rangle_{\mathrm{F}}$. -/
theorem spatialDiv_apply_toEuclideanLin
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hσ_symm : ∀ y, (σ y).IsSymm)
    (hσ_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hv_diff : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ (σ y).toEuclideanLin (v y)) x =
      ⟪divMatrix σ x, v x⟫_ℝ + ⟪σ x, symmGrad v x⟫_ℝ := by
  have hvi : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ v y i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv_diff
  rw [spatialDiv_apply, EuclideanSpace.inner_eq_star_dotProduct,
    frobenius_real_inner_eq_sum_mul]
  simp only [star_trivial, dotProduct, divMatrix_apply, symmGrad_apply]
  have hcoord : ∀ j : Fin d,
      partialDeriv j (fun y ↦ (σ y).toEuclideanLin (v y) j) x =
        ∑ i : Fin d, (partialDeriv j (fun y ↦ σ y j i) x * v x i +
          σ x j i * partialDeriv j (fun y ↦ v y i) x) := by
    intro j
    have hfun : (fun y ↦ (σ y).toEuclideanLin (v y) j) =
        fun y ↦ ∑ i : Fin d, σ y j i * v y i := by
      funext y
      change ((σ y).mulVec (v y)) j = ∑ i : Fin d, σ y j i * v y i
      simp [Matrix.mulVec, dotProduct]
    have hmul_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ σ y j i * v y i) x := fun i ↦
      (hσ_diff j i).mul (hvi i)
    rw [hfun, partialDeriv_sum Finset.univ j fun i _ ↦ hmul_diff i]
    refine Finset.sum_congr rfl fun i _ ↦ partialDeriv_fun_mul j (hσ_diff j i) (hvi i)
  simp_rw [hcoord, Finset.sum_add_distrib]
  have hterm1 : ∑ j : Fin d, ∑ i : Fin d, partialDeriv j (fun y ↦ σ y j i) x * v x i =
      ∑ i : Fin d, v x i * ∑ j : Fin d, partialDeriv j (fun y ↦ σ y i j) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hEq : (fun y ↦ σ y j i) = fun y ↦ σ y i j := funext fun y ↦ (hσ_symm y).apply i j
    rw [hEq, mul_comm]
  have hterm2 : ∑ j : Fin d, ∑ i : Fin d, σ x j i * partialDeriv j (fun y ↦ v y i) x =
      ∑ i : Fin d, ∑ j : Fin d, σ x i j *
        ((1 / 2 : ℝ) * (partialDeriv j (fun y ↦ v y i) x + partialDeriv i (fun y ↦ v y j) x)) := by
    have hA : ∑ j : Fin d, ∑ i : Fin d, σ x j i * partialDeriv j (fun y ↦ v y i) x =
        ∑ i : Fin d, ∑ j : Fin d, σ x i j * partialDeriv j (fun y ↦ v y i) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hσ_symm x).apply i j]
    have hB : ∑ i : Fin d, ∑ j : Fin d, σ x i j * partialDeriv j (fun y ↦ v y i) x =
        ∑ i : Fin d, ∑ j : Fin d, σ x i j * partialDeriv i (fun y ↦ v y j) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hσ_symm x).apply i j]
    have hhalf :
        ∑ i : Fin d, ∑ j : Fin d, σ x i j *
          ((1 / 2 : ℝ) * (partialDeriv j (fun y ↦ v y i) x + partialDeriv i (fun y ↦ v y j) x)) =
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, σ x i j * partialDeriv j (fun y ↦ v y i) x +
          ∑ i : Fin d, ∑ j : Fin d, σ x i j * partialDeriv i (fun y ↦ v y j) x) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hhalf, ← hB, ← hA]; ring
  rw [hterm1, hterm2]

/-- **Solid-stress integration by parts on bounded sets of locally finite perimeter**: for a $C^1$
symmetric matrix field $\sigma$ and a $C^1$ test displacement $v$ on an open neighborhood $U$ of
$\overline{\Omega}$,
$$-\int_\Omega \langle \mathrm{div}\,\sigma, v \rangle
  = \int_\Omega \langle \sigma, \varepsilon(v) \rangle_{\mathrm{F}}
  - \int_{\partial^* \Omega} \langle \sigma \nu_\Omega, v \rangle
    \, \mathrm{d}\mathcal{H}^{d-1}.$$ -/
theorem neg_integral_inner_divMatrix_eq_integral_inner_symmGrad
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContDiffOn ℝ 1 σ U) (hv : ContDiffOn ℝ 1 v U)
    (hσ_symm : ∀ y ∈ U, (σ y).IsSymm) :
    -(∫ x in Ω, ⟪divMatrix σ x, v x⟫_ℝ) =
      (∫ x in Ω, ⟪σ x, symmGrad v x⟫_ℝ) -
        ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1] := by
  have hsm := nullMeasurableSet_of_perimeter hΩ
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (σ y).toEuclideanLin (v y)
  have hφ_cd : ContDiffOn ℝ 1 φ U := by
    let B : Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap
          map_add' := fun M N ↦ by
            ext w i
            change ((M + N).mulVec w) i = (M.mulVec w) i + (N.mulVec w) i
            rw [Matrix.add_mulVec, Pi.add_apply]
          map_smul' := fun c M ↦ by
            ext w i
            change ((c • M).mulVec w) i = c * (M.mulVec w) i
            rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] }
    exact (B.isBoundedBilinearMap.contDiff.contDiffOn).comp (hσ.prodMk hv) (mapsTo_univ _ _)
  have hσij_cd : ∀ i j : Fin d, ContDiffOn ℝ 1 (fun y ↦ σ y i j) U := fun i j ↦ by
    let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    exact ev.contDiff.contDiffOn.comp hσ (mapsTo_univ _ _)
  have hdivσ_cont : ContinuousOn (divMatrix σ) U := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ (ContDiffOn.sum fun j _ ↦
      ContDiffOn.partialDeriv (hσij_cd i j) hU (m := 0) (by norm_num) j).continuousOn
  have hsymm_cont : ContinuousOn (symmGrad v) U := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have h1 := (ContDiffOn.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp
      hv (mapsTo_univ _ _)) hU (m := 0) (by norm_num) j).continuousOn
    have h2 := (ContDiffOn.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp
      hv (mapsTo_univ _ _)) hU (m := 0) (by norm_num) i).continuousOn
    have hEq : (fun y ↦ symmGrad v y i j) =
        fun y ↦ (1 / 2 : ℝ) * (partialDeriv j (fun z ↦ v z i) y +
          partialDeriv i (fun z ↦ v z j) y) := funext fun y ↦ symmGrad_apply v y i j
    rw [hEq]
    exact continuousOn_const.mul (h1.add h2)
  have hint1 : IntegrableOn (fun x ↦ ⟪divMatrix σ x, v x⟫_ℝ) Ω volume :=
    integrableOn_of_continuousOn_closure hΩ_bdd hsub (hdivσ_cont.inner hv.continuousOn)
  have hint2 : IntegrableOn (fun x ↦ ⟪σ x, symmGrad v x⟫_ℝ) Ω volume :=
    integrableOn_of_continuousOn_closure hΩ_bdd hsub (hσ.continuousOn.inner hsymm_cont)
  have hGG := integral_spatialDiv_eq_integral_inner_outerNormal hΩ hΩ_bdd hU hsub hφ_cd
  have hpt : ∫ x in Ω, spatialDiv φ x =
      ∫ x in Ω, (⟪divMatrix σ x, v x⟫_ℝ + ⟪σ x, symmGrad v x⟫_ℝ) := by
    refine setIntegral_congr_ae₀ hsm ?_
    filter_upwards with x hx
    have hxU : x ∈ U := hsub (subset_closure hx)
    have hσ_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ σ y i j) x := fun i j ↦
      ((hσij_cd i j).contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hv_diff : DifferentiableAt ℝ v x :=
      (hv.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    let σ' : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun y ↦ Matrix.infinitesimalStrain (σ y)
    have hσ'_eq : σ' =ᶠ[𝓝 x] σ := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact Matrix.infinitesimalStrain_eq_self_of_isSymm (hσ_symm y hy)
    have hφ_eq : (fun y ↦ (σ' y).toEuclideanLin (v y)) =ᶠ[𝓝 x] φ :=
      hσ'_eq.mono fun y hy ↦ by simp only [φ, hy]
    have hdiv_eq : spatialDiv φ x = spatialDiv (fun y ↦ (σ' y).toEuclideanLin (v y)) x := by
      rw [spatialDiv_apply, spatialDiv_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (partialDeriv_congr_nhds j (hφ_eq.mono fun y hy ↦ congrArg (fun w ↦ w j) hy)).symm
    have hdivσ_eq : divMatrix σ' x = divMatrix σ x := by
      ext i; rw [divMatrix_apply, divMatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact partialDeriv_congr_nhds j (hσ'_eq.mono fun y hy ↦ congrArg (fun M ↦ M i j) hy)
    have hσ'_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ σ' y i j) x := fun i j ↦
      (hσ_diff i j).congr_of_eventuallyEq (hσ'_eq.mono fun y hy ↦ congrArg (fun M ↦ M i j) hy)
    rw [hdiv_eq, spatialDiv_apply_toEuclideanLin (fun y ↦ Matrix.isSymm_infinitesimalStrain (σ y))
      hσ'_diff hv_diff, hdivσ_eq, Matrix.infinitesimalStrain_eq_self_of_isSymm (hσ_symm x hxU)]
  have hbdy_eq :
      (∫ y in reducedBoundary volume ⊤ Ω, ⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1]) =
        ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1] := by
    refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
    have hyU : y ∈ U := hsub (reducedBoundary_subset_frontier hy).1
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, φ]
    change (outerNormal volume ⊤ Ω y).ofLp ⬝ᵥ (σ y).mulVec (v y).ofLp =
      (v y).ofLp ⬝ᵥ (σ y).mulVec (outerNormal volume ⊤ Ω y).ofLp
    rw [dotProduct_mulVec, ← mulVec_transpose, (hσ_symm y hyU).eq, dotProduct_comm]
  rw [hpt, integral_add hint1 hint2, hbdy_eq] at hGG
  linarith

/-- Homogeneous boundary specialization of solid-stress integration by parts: when $v = 0$ on
$\partial^* \Omega$,
$-\int_\Omega \langle \mathrm{div}\,\sigma, v \rangle =
\int_\Omega \langle \sigma, \varepsilon(v) \rangle_{\mathrm{F}}$. -/
theorem neg_integral_inner_divMatrix_eq_integral_inner_symmGrad_of_zero_bdy
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContDiffOn ℝ 1 σ U) (hv : ContDiffOn ℝ 1 v U)
    (hσ_symm : ∀ y ∈ U, (σ y).IsSymm)
    (hbdy : ∀ y ∈ reducedBoundary volume ⊤ Ω, v y = 0) :
    -(∫ x in Ω, ⟪divMatrix σ x, v x⟫_ℝ) = ∫ x in Ω, ⟪σ x, symmGrad v x⟫_ℝ := by
  have h := neg_integral_inner_divMatrix_eq_integral_inner_symmGrad hΩ hΩ_bdd hU hsub hσ hv hσ_symm
  have hzero : ∫ y in reducedBoundary volume ⊤ Ω,
      ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hbdy y hy, inner_zero_right]
  linarith

/-- **Darcy diffusion Green identity** with vanishing pressure test function $q = 0$ on
$\partial^* \Omega$:
$$\int_\Omega q\, \mathrm{div}\bigl(-\tfrac{\kappa}{\mu_f} \nabla p\bigr)
  = \frac{\kappa}{\mu_f} \int_\Omega \langle \nabla q, \nabla p \rangle.$$ -/
theorem integral_mul_spatialDiv_darcyVelocity_eq_zero_bdy
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    (κ μf : ℝ) {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiffOn ℝ 2 p U) (hq : ContDiffOn ℝ 1 q U)
    (hbdy : ∀ y ∈ reducedBoundary volume ⊤ Ω, q y = 0) :
    ∫ x in Ω, q x * spatialDiv (darcyVelocity κ μf p) x =
      hydraulicMobility κ μf * ∫ x in Ω, ⟪spatialGrad q x, spatialGrad p x⟫_ℝ := by
  have hsm := nullMeasurableSet_of_perimeter hΩ
  have hG := green_first_identity hΩ hΩ_bdd hU hsub hq hp
  have hzero : ∫ y in reducedBoundary volume ⊤ Ω,
      q y * ⟪spatialGrad p y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hbdy y hy, zero_mul]
  have hLap : ∫ x in Ω, q x * Δ p x = -(∫ x in Ω, ⟪spatialGrad q x, spatialGrad p x⟫_ℝ) := by
    linarith
  have hpt : ∫ x in Ω, q x * spatialDiv (darcyVelocity κ μf p) x =
      ∫ x in Ω, (-(hydraulicMobility κ μf)) * (q x * Δ p x) := by
    refine setIntegral_congr_ae₀ hsm ?_
    filter_upwards with x hx
    rw [spatialDiv_darcyVelocity κ μf (hp.contDiffAt (hU.mem_nhds (hsub (subset_closure hx))))]
    ring
  rw [hpt, integral_const_mul, hLap]
  ring

end DeGiorgiWeakBiot

/-! ### 3. Monolithic Biot Variational Formulation, Time Stepping, and Rodrigo Stabilization -/

section BackwardDifferences

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-order backward difference quotient $D_\tau^1(u^1, u^0) = \tau^{-1}(u^1 - u^0)$. -/
def backwardDiff1 (τ : ℝ) (u1 u0 : E) : E := τ⁻¹ • (u1 - u0)

/-- Definitional unfolding of `Elasticity.backwardDiff1`. -/
theorem backwardDiff1_def (τ : ℝ) (u1 u0 : E) : backwardDiff1 τ u1 u0 = τ⁻¹ • (u1 - u0) := rfl

@[simp, grind =]
theorem backwardDiff1_self (τ : ℝ) (u : E) : backwardDiff1 τ u u = 0 := by
  rw [backwardDiff1_def, sub_self, smul_zero]

theorem backwardDiff1_add (τ : ℝ) (u1 u0 v1 v0 : E) :
    backwardDiff1 τ (u1 + v1) (u0 + v0) = backwardDiff1 τ u1 u0 + backwardDiff1 τ v1 v0 := by
  rw [backwardDiff1_def, backwardDiff1_def, backwardDiff1_def, add_sub_add_comm, smul_add]

theorem backwardDiff1_smul (τ c : ℝ) (u1 u0 : E) :
    backwardDiff1 τ (c • u1) (c • u0) = c • backwardDiff1 τ u1 u0 := by
  rw [backwardDiff1_def, backwardDiff1_def, ← smul_sub, smul_comm]

theorem smul_backwardDiff1 {τ : ℝ} (hτ : τ ≠ 0) (u1 u0 : E) :
    τ • backwardDiff1 τ u1 u0 = u1 - u0 := by
  rw [backwardDiff1_def, smul_smul, mul_inv_cancel₀ hτ, one_smul]

/-- Second-order backward difference quotient
$D_\tau^2(u^1, u^0, u^{-1}) = \tau^{-2}(u^1 - 2 u^0 + u^{-1})$. -/
def backwardDiff2 (τ : ℝ) (u1 u0 uPrev : E) : E :=
  (τ ^ 2)⁻¹ • (u1 - (2 : ℝ) • u0 + uPrev)

/-- Definitional unfolding of `Elasticity.backwardDiff2`. -/
theorem backwardDiff2_def (τ : ℝ) (u1 u0 uPrev : E) :
    backwardDiff2 τ u1 u0 uPrev = (τ ^ 2)⁻¹ • (u1 - (2 : ℝ) • u0 + uPrev) := rfl

@[simp, grind =]
theorem backwardDiff2_self (τ : ℝ) (u : E) : backwardDiff2 τ u u u = 0 := by
  rw [backwardDiff2_def]
  have h0 : u - (2 : ℝ) • u + u = 0 := by rw [two_smul]; abel
  rw [h0, smul_zero]

/-- Iterated first-order backward difference identity:
$D_\tau^1(D_\tau^1(u^1, u^0), D_\tau^1(u^0, u^{-1})) = D_\tau^2(u^1, u^0, u^{-1})$. -/
theorem backwardDiff1_backwardDiff1_eq_backwardDiff2 (τ : ℝ) (u1 u0 uPrev : E) :
    backwardDiff1 τ (backwardDiff1 τ u1 u0) (backwardDiff1 τ u0 uPrev) =
      backwardDiff2 τ u1 u0 uPrev := by
  rw [backwardDiff1_def, backwardDiff1_def, backwardDiff1_def, backwardDiff2_def, ← smul_sub,
    smul_smul, ← mul_inv, ← sq]
  congr 1
  rw [two_smul]
  abel

theorem sq_smul_backwardDiff2 {τ : ℝ} (hτ : τ ≠ 0) (u1 u0 uPrev : E) :
    (τ ^ 2) • backwardDiff2 τ u1 u0 uPrev = u1 - (2 : ℝ) • u0 + uPrev := by
  rw [backwardDiff2_def, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hτ), one_smul]

end BackwardDifferences

section MonolithicVariational

variable {U Q : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Monolithic Biot coupled bilinear form on `WithLp 2 (U × Q)`:
$$A((u, p), (v, q)) = \frac{\rho}{\tau^2} m_U(u, v) + a_E(u, v) - \alpha b(v, p)
  + \alpha b(u, q) + S_\varepsilon m_P(p, q) + \tau a_D(p, q),$$
built directly on `ContinuousLinearMap.coupledBlockForm`. -/
def biotMonolithicBilin (mU aE : U →L[ℝ] U →L[ℝ] ℝ) (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ)
    (b : U →L[ℝ] Q →L[ℝ] ℝ) (ρ α S_ε τ : ℝ) :
    WithLp 2 (U × Q) →L[ℝ] WithLp 2 (U × Q) →L[ℝ] ℝ :=
  coupledBlockForm ((ρ / τ ^ 2) • mU + aE) (α • b) (S_ε • mP + τ • aD)

/-- Definitional unfolding of `Elasticity.biotMonolithicBilin`. -/
theorem biotMonolithicBilin_def (mU aE : U →L[ℝ] U →L[ℝ] ℝ) (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ)
    (b : U →L[ℝ] Q →L[ℝ] ℝ) (ρ α S_ε τ : ℝ) :
    biotMonolithicBilin mU aE mP aD b ρ α S_ε τ =
      coupledBlockForm ((ρ / τ ^ 2) • mU + aE) (α • b) (S_ε • mP + τ • aD) := rfl

@[simp, grind =]
theorem biotMonolithicBilin_apply (mU aE : U →L[ℝ] U →L[ℝ] ℝ) (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ)
    (b : U →L[ℝ] Q →L[ℝ] ℝ) (ρ α S_ε τ : ℝ) (x y : WithLp 2 (U × Q)) :
    biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x y =
      (ρ / τ ^ 2) * mU x.fst y.fst + aE x.fst y.fst - α * b y.fst x.snd + α * b x.fst y.snd +
        S_ε * mP x.snd y.snd + τ * aD x.snd y.snd := by
  rw [biotMonolithicBilin_def, coupledBlockForm_apply]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Exact diagonal cancellation of the antisymmetric Biot coupling $\pm \alpha b$:
$$A((u, p), (u, p)) = \frac{\rho}{\tau^2} m_U(u, u) + a_E(u, u) + S_\varepsilon m_P(p, p)
  + \tau a_D(p, p).$$ -/
@[simp high, grind =]
theorem biotMonolithicBilin_self (mU aE : U →L[ℝ] U →L[ℝ] ℝ) (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ)
    (b : U →L[ℝ] Q →L[ℝ] ℝ) (ρ α S_ε τ : ℝ) (x : WithLp 2 (U × Q)) :
    biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x x =
      (ρ / τ ^ 2) * mU x.fst x.fst + aE x.fst x.fst +
        S_ε * mP x.snd x.snd + τ * aD x.snd x.snd := by
  rw [biotMonolithicBilin_def, coupledBlockForm_self]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Discrete Biot energy squared norm functional on `WithLp 2 (U × Q)`:
$$\|(u, p)\|_{\mathrm{Biot}}^2 = \frac{\rho}{2 \tau^2} m_U(u, u) + a_{\mathrm{strain}}(u, u)
  + S_\varepsilon m_P(p, p) + \tau a_D(p, p).$$ -/
def biotEnergyNormSq (mU aStrain : U →L[ℝ] U →L[ℝ] ℝ) (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ)
    (ρ S_ε τ : ℝ) (x : WithLp 2 (U × Q)) : ℝ :=
  (ρ / (2 * τ ^ 2)) * mU x.fst x.fst + aStrain x.fst x.fst +
    S_ε * mP x.snd x.snd + τ * aD x.snd x.snd

/-- Definitional unfolding of `Elasticity.biotEnergyNormSq`. -/
theorem biotEnergyNormSq_def (mU aStrain : U →L[ℝ] U →L[ℝ] ℝ) (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ)
    (ρ S_ε τ : ℝ) (x : WithLp 2 (U × Q)) :
    biotEnergyNormSq mU aStrain mP aD ρ S_ε τ x =
      (ρ / (2 * τ ^ 2)) * mU x.fst x.fst + aStrain x.fst x.fst +
        S_ε * mP x.snd x.snd + τ * aD x.snd x.snd := rfl

@[simp, grind =]
theorem biotEnergyNormSq_zero (mU aStrain : U →L[ℝ] U →L[ℝ] ℝ) (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ)
    (ρ S_ε τ : ℝ) : biotEnergyNormSq mU aStrain mP aD ρ S_ε τ 0 = 0 := by
  simp [biotEnergyNormSq_def]

/-- Lower bound of the diagonal Biot monolithic form by the Biot energy functional when the
elasticity form decomposes as $a_E = 2 \mu_s a_{\mathrm{strain}} + \lambda a_{\mathrm{div}}$ with
nonnegative $\rho, \lambda, m_U, a_{\mathrm{div}}$. -/
theorem biotEnergyNormSq_le_biotMonolithicBilin_self (mU aStrain aDiv : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) {ρ lam μs α S_ε τ : ℝ}
    (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam) (hmU : ∀ u : U, 0 ≤ mU u u) (haDiv : ∀ u : U, 0 ≤ aDiv u u)
    (x : WithLp 2 (U × Q)) :
    biotEnergyNormSq mU ((2 * μs) • aStrain) mP aD ρ S_ε τ x ≤
      biotMonolithicBilin mU ((2 * μs) • aStrain + lam • aDiv) mP aD b ρ α S_ε τ x x := by
  rw [biotEnergyNormSq_def, biotMonolithicBilin_self]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hmass : 0 ≤ (ρ / (2 * τ ^ 2)) * mU x.fst x.fst :=
    mul_nonneg (div_nonneg hρ (by positivity)) (hmU x.fst)
  have hdiv : 0 ≤ lam * aDiv x.fst x.fst := mul_nonneg hlam (haDiv x.fst)
  have hsplit : (ρ / τ ^ 2) * mU x.fst x.fst =
      (ρ / (2 * τ ^ 2)) * mU x.fst x.fst + (ρ / (2 * τ ^ 2)) * mU x.fst x.fst := by ring
  linarith

/-- Explicit coercivity lower bound for `biotMonolithicBilin` with constant
$\min(c_e, \tau c_d)$. -/
theorem min_mul_norm_sq_le_biotMonolithicBilin_self (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) {ρ α S_ε τ cE cD : ℝ}
    (hρ : 0 ≤ ρ) (hS : 0 ≤ S_ε) (hτ : 0 < τ)
    (hmU : ∀ u : U, 0 ≤ mU u u) (hmP : ∀ p : Q, 0 ≤ mP p p)
    (haE : ∀ u : U, cE * ‖u‖ ^ 2 ≤ aE u u) (haD : ∀ p : Q, cD * ‖p‖ ^ 2 ≤ aD p p)
    (x : WithLp 2 (U × Q)) :
    min cE (τ * cD) * ‖x‖ ^ 2 ≤ biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x x := by
  rw [biotMonolithicBilin_self, WithLp.prod_norm_sq_eq_of_L2]
  have hmU_nn : 0 ≤ (ρ / τ ^ 2) * mU x.fst x.fst :=
    mul_nonneg (div_nonneg hρ (sq_nonneg τ)) (hmU x.fst)
  have hmP_nn : 0 ≤ S_ε * mP x.snd x.snd := mul_nonneg hS (hmP x.snd)
  have h1 : min cE (τ * cD) * ‖x.fst‖ ^ 2 ≤ aE x.fst x.fst :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (haE x.fst)
  have h2 : min cE (τ * cD) * ‖x.snd‖ ^ 2 ≤ τ * aD x.snd x.snd :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (haD x.snd) hτ.le
  linarith

/-- Coercivity of `biotMonolithicBilin` whenever `aE` and `aD` are coercive, `mU` and `mP` are
positive semidefinite, $\rho \ge 0$, $S_\varepsilon \ge 0$, and $\tau > 0$. -/
theorem isCoercive_biotMonolithicBilin (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) {ρ α S_ε τ cE cD : ℝ}
    (hρ : 0 ≤ ρ) (hS : 0 ≤ S_ε) (hτ : 0 < τ) (hcE : 0 < cE) (hcD : 0 < cD)
    (hmU : ∀ u : U, 0 ≤ mU u u) (hmP : ∀ p : Q, 0 ≤ mP p p)
    (haE : ∀ u : U, cE * ‖u‖ ^ 2 ≤ aE u u) (haD : ∀ p : Q, cD * ‖p‖ ^ 2 ≤ aD p p) :
    IsCoercive (biotMonolithicBilin mU aE mP aD b ρ α S_ε τ) :=
  ⟨min cE (τ * cD), lt_min hcE (mul_pos hτ hcD), fun x ↦ by
    simpa only [mul_assoc, sq] using
      min_mul_norm_sq_le_biotMonolithicBilin_self mU aE mP aD b hρ hS hτ hmU hmP haE haD x⟩

/-- Split-row variational equivalence for `biotMonolithicBilin` via
`ContinuousLinearMap.forall_coupledBlockForm_eq_iff`. -/
theorem forall_biotMonolithicBilin_eq_iff (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (ρ α S_ε τ : ℝ)
    (ℓU : StrongDual ℝ U) (ℓQ : StrongDual ℝ Q) (x : WithLp 2 (U × Q)) :
    (∀ y : WithLp 2 (U × Q),
        biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x y = ℓU y.fst + ℓQ y.snd) ↔
      (∀ v : U, (ρ / τ ^ 2) * mU x.fst v + aE x.fst v - α * b v x.snd = ℓU v) ∧
        (∀ q : Q, α * b x.fst q + S_ε * mP x.snd q + τ * aD x.snd q = ℓQ q) := by
  rw [biotMonolithicBilin_def, forall_coupledBlockForm_eq_iff]
  simp only [add_apply, smul_apply, smul_eq_mul, add_assoc]

/-- Backward-Euler monolithic time-stepping equivalence: the time-discrete Biot step with
second-order solid inertia $D_\tau^2(u^{n+1}, u^n, u^{n-1})$ and first-order fluid storage
$D_\tau^1(p^{n+1}, p^n)$ is equivalent to the monolithic variational problem with shifted RHS. -/
theorem forall_biotMonolithicBilin_backwardEuler_iff (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) {ρ α S_ε τ : ℝ} (hτ : τ ≠ 0)
    (u0 uPrev : U) (p0 : Q) (fU : StrongDual ℝ U) (gQ : StrongDual ℝ Q) (x : WithLp 2 (U × Q)) :
    (∀ y : WithLp 2 (U × Q),
        biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x y =
          (fU y.fst + (ρ / τ ^ 2) * mU ((2 : ℝ) • u0 - uPrev) y.fst) +
            (τ * gQ y.snd + α * b u0 y.snd + S_ε * mP p0 y.snd)) ↔
      (∀ v : U, ρ * mU (backwardDiff2 τ x.fst u0 uPrev) v + aE x.fst v - α * b v x.snd = fU v) ∧
        (∀ q : Q, α * b (backwardDiff1 τ x.fst u0) q +
          S_ε * mP (backwardDiff1 τ x.snd p0) q + aD x.snd q = gQ q) := by
  let ℓU : StrongDual ℝ U := fU + (ρ / τ ^ 2) • mU ((2 : ℝ) • u0 - uPrev)
  let ℓQ : StrongDual ℝ Q := τ • gQ + α • b u0 + S_ε • mP p0
  have hrew : (∀ y : WithLp 2 (U × Q),
        biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x y =
          (fU y.fst + (ρ / τ ^ 2) * mU ((2 : ℝ) • u0 - uPrev) y.fst) +
            (τ * gQ y.snd + α * b u0 y.snd + S_ε * mP p0 y.snd)) ↔
      (∀ y : WithLp 2 (U × Q),
        biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x y = ℓU y.fst + ℓQ y.snd) := by
    simp [ℓU, ℓQ]
  rw [hrew, forall_biotMonolithicBilin_eq_iff]
  refine and_congr (forall_congr' fun v ↦ ?_) (forall_congr' fun q ↦ ?_)
  · simp only [ℓU, add_apply, sub_apply, smul_apply, smul_eq_mul, backwardDiff2_def, map_smul,
      map_add, map_sub]
    constructor <;> intro h <;> field_simp [hτ] at h ⊢ <;> linarith
  · simp only [ℓQ, add_apply, sub_apply, smul_apply, smul_eq_mul, backwardDiff1_def, map_smul,
      map_sub]
    constructor <;> intro h <;> field_simp [hτ] at h ⊢ <;> linarith

/-- **Stability bound for a solution of the monolithic Biot system**: if $x$ solves
$A(x, y) = \ell(y)$ for all $y$ and $A$ has coercivity constant $c > 0$, then
$\|x\| \le c^{-1} \|\ell\|$. -/
theorem norm_solution_biotMonolithicBilin_le (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) {ρ α S_ε τ c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x : WithLp 2 (U × Q),
      c * ‖x‖ ^ 2 ≤ biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x x)
    {ℓ : StrongDual ℝ (WithLp 2 (U × Q))} {x : WithLp 2 (U × Q)}
    (hx : ∀ y : WithLp 2 (U × Q), biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x y = ℓ y) :
    ‖x‖ ≤ c⁻¹ * ‖ℓ‖ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg ℓ)
  · have hbound : c * ‖x‖ * ‖x‖ ≤ ‖ℓ‖ * ‖x‖ := calc
      c * ‖x‖ * ‖x‖ = c * ‖x‖ ^ 2 := by ring
      _ ≤ biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x x := hcoer x
      _ = ℓ x := hx x
      _ ≤ ‖ℓ x‖ := Real.le_norm_self _
      _ ≤ ‖ℓ‖ * ‖x‖ := ℓ.le_opNorm x
    have hcx : c * ‖x‖ ≤ ‖ℓ‖ := le_of_mul_le_mul_right hbound hpos
    exact (le_inv_mul_iff₀ hc).mpr hcx

/-- **Lax–Milgram unique solvability of the monolithic Biot variational problem** on complete real
Hilbert spaces `U` and `Q`. -/
theorem existsUnique_biotMonolithicBilin [CompleteSpace U] [CompleteSpace Q]
    (mU aE : U →L[ℝ] U →L[ℝ] ℝ) (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ)
    {ρ α S_ε τ cE cD : ℝ} (hρ : 0 ≤ ρ) (hS : 0 ≤ S_ε) (hτ : 0 < τ) (hcE : 0 < cE) (hcD : 0 < cD)
    (hmU : ∀ u : U, 0 ≤ mU u u) (hmP : ∀ p : Q, 0 ≤ mP p p)
    (haE : ∀ u : U, cE * ‖u‖ ^ 2 ≤ aE u u) (haD : ∀ p : Q, cD * ‖p‖ ^ 2 ≤ aD p p)
    (ℓ : StrongDual ℝ (WithLp 2 (U × Q))) :
    ∃! x : WithLp 2 (U × Q),
      ∀ y : WithLp 2 (U × Q), biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x y = ℓ y :=
  (isCoercive_biotMonolithicBilin mU aE mP aD b hρ hS hτ hcE hcD hmU hmP haE
    haD).existsUnique_forall_eq ℓ

/-! #### Rodrigo Pressure-Laplacian Stabilization -/

/-- Rodrigo-stabilized monolithic Biot bilinear form obtained by adding the pressure stabilization
term $\beta_{\mathrm{stab}} a_{\mathrm{stab}}(p, q)$ to the fluid block of
`biotMonolithicBilin`. -/
def biotStabilizedMonolithicBilin (mU aE : U →L[ℝ] U →L[ℝ] ℝ) (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ)
    (b : U →L[ℝ] Q →L[ℝ] ℝ) (ρ α S_ε τ βStab : ℝ) (aStab : Q →L[ℝ] Q →L[ℝ] ℝ) :
    WithLp 2 (U × Q) →L[ℝ] WithLp 2 (U × Q) →L[ℝ] ℝ :=
  coupledBlockForm ((ρ / τ ^ 2) • mU + aE) (α • b) (S_ε • mP + τ • aD + βStab • aStab)

/-- Definitional unfolding of `Elasticity.biotStabilizedMonolithicBilin`. -/
theorem biotStabilizedMonolithicBilin_def (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (ρ α S_ε τ βStab : ℝ)
    (aStab : Q →L[ℝ] Q →L[ℝ] ℝ) :
    biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab =
      coupledBlockForm ((ρ / τ ^ 2) • mU + aE) (α • b) (S_ε • mP + τ • aD + βStab • aStab) := rfl

@[simp, grind =]
theorem biotStabilizedMonolithicBilin_apply (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (ρ α S_ε τ βStab : ℝ)
    (aStab : Q →L[ℝ] Q →L[ℝ] ℝ) (x y : WithLp 2 (U × Q)) :
    biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab x y =
      biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x y + βStab * aStab x.snd y.snd := by
  rw [biotStabilizedMonolithicBilin_def, coupledBlockForm_apply, biotMonolithicBilin_apply]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

@[simp high, grind =]
theorem biotStabilizedMonolithicBilin_self (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (ρ α S_ε τ βStab : ℝ)
    (aStab : Q →L[ℝ] Q →L[ℝ] ℝ) (x : WithLp 2 (U × Q)) :
    biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab x x =
      biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x x + βStab * aStab x.snd x.snd := by
  rw [biotStabilizedMonolithicBilin_apply]

@[simp, grind =]
theorem biotStabilizedMonolithicBilin_zero_beta (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (ρ α S_ε τ : ℝ)
    (aStab : Q →L[ℝ] Q →L[ℝ] ℝ) :
    biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ 0 aStab =
      biotMonolithicBilin mU aE mP aD b ρ α S_ε τ := by
  ext x y; simp

/-- Explicit coercivity lower bound for the Rodrigo-stabilized monolithic Biot form, valid even in
the incompressible impermeable limit $S_\varepsilon = 0$ and $a_D = 0$. -/
theorem min_mul_norm_sq_le_biotStabilizedMonolithicBilin_self (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (aStab : Q →L[ℝ] Q →L[ℝ] ℝ)
    {ρ α S_ε τ βStab cE cStab : ℝ} (hρ : 0 ≤ ρ) (hS : 0 ≤ S_ε) (hτ : 0 ≤ τ) (hβ : 0 < βStab)
    (hmU : ∀ u : U, 0 ≤ mU u u) (hmP : ∀ p : Q, 0 ≤ mP p p) (haD : ∀ p : Q, 0 ≤ aD p p)
    (haE : ∀ u : U, cE * ‖u‖ ^ 2 ≤ aE u u) (haStab : ∀ p : Q, cStab * ‖p‖ ^ 2 ≤ aStab p p)
    (x : WithLp 2 (U × Q)) :
    min cE (βStab * cStab) * ‖x‖ ^ 2 ≤
      biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab x x := by
  rw [biotStabilizedMonolithicBilin_self, biotMonolithicBilin_self, WithLp.prod_norm_sq_eq_of_L2]
  have hmU_nn : 0 ≤ (ρ / τ ^ 2) * mU x.fst x.fst :=
    mul_nonneg (div_nonneg hρ (sq_nonneg τ)) (hmU x.fst)
  have hmP_nn : 0 ≤ S_ε * mP x.snd x.snd := mul_nonneg hS (hmP x.snd)
  have haD_nn : 0 ≤ τ * aD x.snd x.snd := mul_nonneg hτ (haD x.snd)
  have h1 : min cE (βStab * cStab) * ‖x.fst‖ ^ 2 ≤ aE x.fst x.fst :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (haE x.fst)
  have h2 : min cE (βStab * cStab) * ‖x.snd‖ ^ 2 ≤ βStab * aStab x.snd x.snd :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (haStab x.snd) hβ.le
  linarith

/-- Coercivity of the Rodrigo-stabilized monolithic Biot form for any nonnegative
$\rho, S_\varepsilon, \tau$ and positive stabilization parameter $\beta_{\mathrm{stab}} > 0$ with
coercive $a_E$ and $a_{\mathrm{stab}}$. -/
theorem isCoercive_biotStabilizedMonolithicBilin (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (aStab : Q →L[ℝ] Q →L[ℝ] ℝ)
    {ρ α S_ε τ βStab cE cStab : ℝ} (hρ : 0 ≤ ρ) (hS : 0 ≤ S_ε) (hτ : 0 ≤ τ)
    (hβ : 0 < βStab) (hcE : 0 < cE) (hcStab : 0 < cStab)
    (hmU : ∀ u : U, 0 ≤ mU u u) (hmP : ∀ p : Q, 0 ≤ mP p p) (haD : ∀ p : Q, 0 ≤ aD p p)
    (haE : ∀ u : U, cE * ‖u‖ ^ 2 ≤ aE u u) (haStab : ∀ p : Q, cStab * ‖p‖ ^ 2 ≤ aStab p p) :
    IsCoercive (biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab) :=
  ⟨min cE (βStab * cStab), lt_min hcE (mul_pos hβ hcStab), fun x ↦ by
    simpa only [mul_assoc, sq] using
      min_mul_norm_sq_le_biotStabilizedMonolithicBilin_self mU aE mP aD b aStab
        hρ hS hτ hβ hmU hmP haD haE haStab x⟩

/-- Coercivity of the Rodrigo-stabilized monolithic Biot form in the degenerate impermeable and
incompressible limit $S_\varepsilon = 0$ and $a_D = 0$. -/
theorem isCoercive_biotStabilizedMonolithicBilin_of_degenerate (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (aStab : Q →L[ℝ] Q →L[ℝ] ℝ)
    {ρ α τ βStab cE cStab : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < βStab)
    (hcE : 0 < cE) (hcStab : 0 < cStab) (hmU : ∀ u : U, 0 ≤ mU u u)
    (haE : ∀ u : U, cE * ‖u‖ ^ 2 ≤ aE u u) (haStab : ∀ p : Q, cStab * ‖p‖ ^ 2 ≤ aStab p p) :
    IsCoercive (biotStabilizedMonolithicBilin mU aE mP 0 b ρ α 0 τ βStab aStab) := by
  refine ⟨min cE (βStab * cStab), lt_min hcE (mul_pos hβ hcStab), fun x ↦ ?_⟩
  rw [biotStabilizedMonolithicBilin_self, biotMonolithicBilin_self]
  simp only [zero_mul, zero_apply, add_zero, mul_zero]
  have hnorm : min cE (βStab * cStab) * ‖x‖ * ‖x‖ =
      min cE (βStab * cStab) * ‖x.fst‖ ^ 2 + min cE (βStab * cStab) * ‖x.snd‖ ^ 2 := by
    rw [mul_assoc, ← sq, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  have hmU_nn : 0 ≤ (ρ / τ ^ 2) * mU x.fst x.fst :=
    mul_nonneg (div_nonneg hρ (sq_nonneg τ)) (hmU x.fst)
  have h1 : min cE (βStab * cStab) * ‖x.fst‖ ^ 2 ≤ aE x.fst x.fst :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (haE x.fst)
  have h2 : min cE (βStab * cStab) * ‖x.snd‖ ^ 2 ≤ βStab * aStab x.snd x.snd :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (haStab x.snd) hβ.le
  linarith

/-- Lax–Milgram unique solvability of the Rodrigo-stabilized monolithic Biot problem on complete
real Hilbert spaces `U` and `Q`. -/
theorem existsUnique_biotStabilizedMonolithicBilin [CompleteSpace U] [CompleteSpace Q]
    (mU aE : U →L[ℝ] U →L[ℝ] ℝ) (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ)
    (aStab : Q →L[ℝ] Q →L[ℝ] ℝ) {ρ α S_ε τ βStab cE cStab : ℝ}
    (hρ : 0 ≤ ρ) (hS : 0 ≤ S_ε) (hτ : 0 ≤ τ) (hβ : 0 < βStab)
    (hcE : 0 < cE) (hcStab : 0 < cStab)
    (hmU : ∀ u : U, 0 ≤ mU u u) (hmP : ∀ p : Q, 0 ≤ mP p p) (haD : ∀ p : Q, 0 ≤ aD p p)
    (haE : ∀ u : U, cE * ‖u‖ ^ 2 ≤ aE u u) (haStab : ∀ p : Q, cStab * ‖p‖ ^ 2 ≤ aStab p p)
    (ℓ : StrongDual ℝ (WithLp 2 (U × Q))) :
    ∃! x : WithLp 2 (U × Q), ∀ y : WithLp 2 (U × Q),
      biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab x y = ℓ y :=
  (isCoercive_biotStabilizedMonolithicBilin mU aE mP aD b aStab hρ hS hτ hβ hcE hcStab
    hmU hmP haD haE haStab).existsUnique_forall_eq ℓ

/-- **Quantitative Rodrigo stabilization perturbation bound**: if $x_\beta$ solves the stabilized
problem with $\beta_{\mathrm{stab}} \ge 0$ and $x_0$ solves the unstabilized problem with the same
forcing $\ell$, and the stabilized form is coercive with constant $c > 0$, then
$$\|x_\beta - x_0\| \le \frac{\beta_{\mathrm{stab}}}{c} \|a_{\mathrm{stab}}\| \|x_0\|.$$ -/
theorem norm_sub_biotStabilizedMonolithicBilin_le (mU aE : U →L[ℝ] U →L[ℝ] ℝ)
    (mP aD : Q →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (aStab : Q →L[ℝ] Q →L[ℝ] ℝ)
    {ρ α S_ε τ βStab c : ℝ} (hβ : 0 ≤ βStab) (hc : 0 < c)
    (hcoer : ∀ w : WithLp 2 (U × Q),
      c * ‖w‖ ^ 2 ≤ biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab w w)
    {ℓ : StrongDual ℝ (WithLp 2 (U × Q))} {xβ x₀ : WithLp 2 (U × Q)}
    (hxβ : ∀ y : WithLp 2 (U × Q),
      biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab xβ y = ℓ y)
    (hx₀ : ∀ y : WithLp 2 (U × Q),
      biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x₀ y = ℓ y) :
    ‖xβ - x₀‖ ≤ (βStab / c) * ‖aStab‖ * ‖x₀‖ := by
  let e : WithLp 2 (U × Q) := xβ - x₀
  rcases eq_or_lt_of_le (norm_nonneg e) with h0 | hpos
  · rw [← h0]; positivity
  · have herr :
        biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab e e =
          -(βStab * aStab x₀.snd e.snd) := by
      let Aβ := biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab
      calc Aβ e e = Aβ (xβ - x₀) e := rfl
        _ = (Aβ xβ - Aβ x₀) e := by rw [Aβ.map_sub xβ x₀]
        _ = Aβ xβ e - Aβ x₀ e := rfl
        _ = ℓ e - (biotMonolithicBilin mU aE mP aD b ρ α S_ε τ x₀ e +
              βStab * aStab x₀.snd e.snd) := by
          rw [hxβ e, biotStabilizedMonolithicBilin_apply]
        _ = -(βStab * aStab x₀.snd e.snd) := by rw [hx₀ e]; ring
    have he_snd : ‖e.snd‖ ≤ ‖e‖ := by
      have hsq : ‖e.snd‖ ^ 2 ≤ ‖e‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖e.fst‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hx0_snd : ‖x₀.snd‖ ≤ ‖x₀‖ := by
      have hsq : ‖x₀.snd‖ ^ 2 ≤ ‖x₀‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖x₀.fst‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hbound : c * ‖e‖ * ‖e‖ ≤ (βStab * ‖aStab‖ * ‖x₀‖) * ‖e‖ := calc
      c * ‖e‖ * ‖e‖ = c * ‖e‖ ^ 2 := by ring
      _ ≤ biotStabilizedMonolithicBilin mU aE mP aD b ρ α S_ε τ βStab aStab e e := hcoer e
      _ = -(βStab * aStab x₀.snd e.snd) := herr
      _ ≤ |-(βStab * aStab x₀.snd e.snd)| := le_abs_self _
      _ = βStab * |aStab x₀.snd e.snd| := by
        rw [abs_neg, abs_mul, abs_of_nonneg hβ]
      _ ≤ βStab * (‖aStab‖ * ‖x₀.snd‖ * ‖e.snd‖) :=
        mul_le_mul_of_nonneg_left (aStab.le_opNorm₂ x₀.snd e.snd) hβ
      _ ≤ βStab * (‖aStab‖ * ‖x₀‖ * ‖e‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hβ
        exact mul_le_mul (mul_le_mul_of_nonneg_left hx0_snd (norm_nonneg _)) he_snd
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (βStab * ‖aStab‖ * ‖x₀‖) * ‖e‖ := by ring
    have hce : c * ‖e‖ ≤ βStab * ‖aStab‖ * ‖x₀‖ := le_of_mul_le_mul_right hbound hpos
    calc ‖e‖ = c⁻¹ * (c * ‖e‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * (βStab * ‖aStab‖ * ‖x₀‖) := mul_le_mul_of_nonneg_left hce (inv_nonneg.mpr hc.le)
      _ = (βStab / c) * ‖aStab‖ * ‖x₀‖ := by ring

end MonolithicVariational

/-! ### 4. Nontrivial `Fin 2` and `Fin 3` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` pure-shear strain witness: for
$\varepsilon = e_0 \otimes e_1 + e_1 \otimes e_0$, $\mathrm{tr}(\varepsilon) = 0$,
$\sigma_{\mathrm{el}}(\varepsilon) = 2 \mu_s \varepsilon$, and
$\langle \sigma_{\mathrm{el}}(\varepsilon), \varepsilon \rangle_{\mathrm{F}} = 4 \mu_s$. -/
theorem hookeStress_pureShear_fin_two (lam μs : ℝ) :
    let ε : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    ε.IsSymm ∧ ε.trace = 0 ∧ hookeStress lam μs ε = (2 * μs) • ε ∧
      ⟪hookeStress lam μs ε, ε⟫_ℝ = 4 * μs := by
  intro ε
  have hsym : ε.IsSymm := by
    ext i j; simp only [transpose_apply, ε, Matrix.of_apply, eq_comm]
  have htr : ε.trace = 0 := by simp [Matrix.trace, ε]
  have hstress : hookeStress lam μs ε = (2 * μs) • ε := by
    rw [hookeStress_def, htr, mul_zero, zero_smul, add_zero]
  have hnorm : ‖ε‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two, ε]
    norm_num
  refine ⟨hsym, htr, hstress, ?_⟩
  rw [frobenius_inner_hookeStress_self, hnorm, htr]
  ring

/-- Concrete `Fin 3` pure-shear strain witness on $M_{3 \times 3}(\mathbb{R})$: for
$\varepsilon = e_0 \otimes e_1 + e_1 \otimes e_0$, $\mathrm{tr}(\varepsilon) = 0$,
$\sigma_{\mathrm{el}}(\varepsilon) = 2 \mu_s \varepsilon$, and
$\langle \sigma_{\mathrm{el}}(\varepsilon), \varepsilon \rangle_{\mathrm{F}} = 4 \mu_s$. -/
theorem hookeStress_pureShear_fin_three (lam μs : ℝ) :
    let ε : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    ε.IsSymm ∧ ε.trace = 0 ∧ hookeStress lam μs ε = (2 * μs) • ε ∧
      ⟪hookeStress lam μs ε, ε⟫_ℝ = 4 * μs := by
  intro ε
  have hsym : ε.IsSymm := by
    ext i j
    simp only [transpose_apply, ε, Matrix.of_apply, or_comm, and_comm]
  have htr : ε.trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp [ε]
  have hstress : hookeStress lam μs ε = (2 * μs) • ε := by
    rw [hookeStress_def, htr, mul_zero, zero_smul, add_zero]
  have hnorm : ‖ε‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_three, ε]
    norm_num
  refine ⟨hsym, htr, hstress, ?_⟩
  rw [frobenius_inner_hookeStress_self, hnorm, htr]
  ring

/-- Positive nontrivial witness on `EuclideanSpace ℝ (Fin 2)`: the monolithic Biot form with
unit inner-product mass/stiffness/Darcy blocks and nonzero coupling is coercive and uniquely
solvable for every forcing functional. -/
theorem biotMonolithicWitness_fin_two_solvable :
    let b : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    let A := biotMonolithicBilin (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) b 1 1 1 1
    IsCoercive A ∧ ∀ ℓ : StrongDual ℝ
      (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
        ∃! x, ∀ y, A x y = ℓ y := by
  intro b A
  have hcoer : IsCoercive A :=
    isCoercive_biotMonolithicBilin (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) b
      zero_le_one zero_le_one zero_lt_one zero_lt_one zero_lt_one
      (fun u ↦ by rw [innerSL_apply_apply]; exact real_inner_self_nonneg)
      (fun p ↦ by rw [innerSL_apply_apply]; exact real_inner_self_nonneg)
      (fun u ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul])
      (fun p ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul])
  exact ⟨hcoer, fun ℓ ↦ hcoer.existsUnique_forall_eq ℓ⟩

/-- Contrast witness on `EuclideanSpace ℝ (Fin 2)` separating unstabilized degeneracy at
$S_\varepsilon = 0, a_D = 0$ (not coercive) from Rodrigo stabilization $\beta_{\mathrm{stab}} > 0$
(coercive). -/
theorem biotStabilizedWitness_fin_two_coercive_vs_degenerate :
    let b : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    ¬ IsCoercive (biotMonolithicBilin (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) 0 b 1 1 0 1) ∧
      IsCoercive (biotStabilizedMonolithicBilin (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) 0 b
        1 1 0 1 1 (innerSL ℝ)) := by
  intro b
  refine ⟨fun hcoer ↦ ?_, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 (0, e₀)
    have hx_ne : x ≠ 0 := by
      intro h
      have h0 : e₀ 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
        congrArg (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
          w.snd 0) h
      simp [e₀] at h0
    have hpos := hcoer.apply_self_pos hx_ne
    have hzero : biotMonolithicBilin (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) 0 b 1 1 0 1 x x = 0 := by
      simp [x]
    linarith
  · exact isCoercive_biotStabilizedMonolithicBilin (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) 0 b
      (innerSL ℝ) zero_le_one le_rfl zero_le_one zero_lt_one zero_lt_one zero_lt_one
      (fun u ↦ by rw [innerSL_apply_apply]; exact real_inner_self_nonneg)
      (fun p ↦ by rw [innerSL_apply_apply]; exact real_inner_self_nonneg)
      (fun _ ↦ by simp)
      (fun u ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul])
      (fun p ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul])

/-- Contrast witness on `EuclideanSpace ℝ (Fin 3)` separating unstabilized degeneracy at
$S_\varepsilon = 0, a_D = 0$ from Rodrigo stabilization coercivity. -/
theorem biotStabilizedWitness_fin_three_coercive_vs_degenerate :
    let b : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
    ¬ IsCoercive (biotMonolithicBilin (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) 0 b 1 1 0 1) ∧
      IsCoercive (biotStabilizedMonolithicBilin (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) 0 b
        1 1 0 1 1 (innerSL ℝ)) := by
  intro b
  refine ⟨fun hcoer ↦ ?_, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let x : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
      WithLp.toLp 2 (0, e₀)
    have hx_ne : x ≠ 0 := by
      intro h
      have h0 : e₀ 0 = (0 : EuclideanSpace ℝ (Fin 3)) 0 :=
        congrArg (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
          w.snd 0) h
      simp [e₀] at h0
    have hpos := hcoer.apply_self_pos hx_ne
    have hzero : biotMonolithicBilin (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) 0 b 1 1 0 1 x x = 0 := by
      simp [x]
    linarith
  · exact isCoercive_biotStabilizedMonolithicBilin (innerSL ℝ) (innerSL ℝ) (innerSL ℝ) 0 b
      (innerSL ℝ) zero_le_one le_rfl zero_le_one zero_lt_one zero_lt_one zero_lt_one
      (fun u ↦ by rw [innerSL_apply_apply]; exact real_inner_self_nonneg)
      (fun p ↦ by rw [innerSL_apply_apply]; exact real_inner_self_nonneg)
      (fun _ ↦ by simp)
      (fun u ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul])
      (fun p ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul])

end Witnesses

end Elasticity

end
