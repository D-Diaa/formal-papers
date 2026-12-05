module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# 2D Anisotropic Fokker–Planck Velocity, Entropy Balance, and Fisher Information

Coordinate-level and time-derivative entropy balance for two-dimensional anisotropic
Fokker–Planck equations with canonical Hamiltonian drift, reusing `Dynamics.partialDeriv`,
`Dynamics.grad`, `Dynamics.divergence`, and `Dynamics.IsInvariantMeasureDensity` from
`PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic` together with
`PaperLib.InformationTheory.densityDiffEntropy` and `PaperLib.InformationTheory.ensembleAvg` from
`PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic`.

## Main definitions

- `PaperLib.InformationTheory.canonicalHamiltonianDrift`.
- `PaperLib.InformationTheory.fokkerPlanckVelocity`,
  `PaperLib.InformationTheory.fokkerPlanckOperator`.
- `PaperLib.InformationTheory.fokkerPlanckEntropyProduction`,
  `PaperLib.InformationTheory.fokkerPlanckBoundaryFlux`,
  `PaperLib.InformationTheory.fokkerPlanckFisherProduction`.
- `PaperLib.InformationTheory.gaussianDensity2D`.

## Main results

- **Logarithmic calculus (`Fin n → ℝ`)**: `partialDeriv_log_eq_div`, `mul_partialDeriv_log_eq`,
  `differentiableAt_partialDeriv_log`, `partialDeriv_second_log_eq`,
  `neg_mul_partialDeriv_second_log_eq`, `partialDeriv_mul_log`, `grad_mul_log`,
  `divergence_smul_mul_log_add_one`.
- **Canonical 2D Hamiltonian drift**: `canonicalHamiltonianDrift_eq_noncanonicalHamiltonianVec`,
  `differentiableAt_canonicalHamiltonianDrift`, `differentiable_canonicalHamiltonianDrift`,
  `divergence_canonicalHamiltonianDrift_eq_zero`,
  `dotProduct_grad_canonicalHamiltonianDrift_eq_zero`,
  `isInvariantMeasureDensity_one_canonicalHamiltonianDrift`.
- **Fokker–Planck velocity & operator**: `differentiableAt_fokkerPlanckVelocity`,
  `neg_divergence_fokkerPlanckVelocity_mul_eq`, `fokkerPlanckOperator_canonicalHamiltonianDrift`,
  `divergence_fokkerPlanckVelocity_eq`, `divergence_fokkerPlanckVelocity_canonicalHamiltonianDrift`.
- **Entropy production, boundary flux & Fisher information**:
  `fokkerPlanckFisherProduction_nonneg`, `fokkerPlanck_entropy_rate_integrand_eq`,
  `fokkerPlanckOperator_entropy_rate_integrand_eq`, `integral_fokkerPlanck_entropy_rate_eq_sub`,
  `integral_fokkerPlanckOperator_entropy_rate_eq_sub`,
  `fokkerPlanckEntropyProduction_eq_neg_half_sum`,
  `fokkerPlanckEntropyProduction_canonicalHamiltonianDrift`,
  `fokkerPlanckEntropyProduction_eq_fisher_sub_laplacian`,
  `fokkerPlanckEntropyProduction_eq_fisher_of_zero_boundary`,
  `fokkerPlanckEntropyProduction_nonneg_of_zero_boundary`.
- **Time-derivative `HasDerivAt` balance**: `hasDerivAt_neg_mul_log`,
  `hasDerivAt_densityDiffEntropy_eq_integral`, `hasDerivAt_densityDiffEntropy_fokkerPlanck`,
  `hasDerivAt_densityDiffEntropy_fokkerPlanckOperator`.
- **Concrete 2D Gaussian computations**: `partialDeriv_gaussianDensity2D`,
  `partialDeriv_second_log_gaussianDensity2D`, `divergence_fokkerPlanckVelocity_gaussianDensity2D`,
  `fokkerPlanckEntropyProduction_gaussianDensity2D`,
  `fokkerPlanckFisherProduction_gaussianDensity2D_pos`,
  `fokkerPlanckEntropyProduction_gaussianDensity2D_pos`.

## References

- R. Jordan, D. S. Kinderlehrer, and F. Otto, *The Variational Formulation of the Fokker–Planck
  Equation*, SIAM J. Math. Anal. 29 (1998), 1–17. `doi:10.1137/s0036141096303359`
- A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and Shannon*,
  Information and Control 2 (1959), 101–112. `doi:10.1016/s0019-9958(59)90348-1`
- L. C. Evans, *Partial Differential Equations*, American Mathematical Society, 2010.
  `doi:10.1090/gsm/019`
- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2013. `doi:10.1007/978-3-319-00227-9`
- C. Villani, *Optimal Transport*, Springer, 2008. `doi:10.1007/978-3-540-71050-9`
-/

public section

open Filter MeasureTheory Real Set
open PaperLib
open PaperLib.Dynamics (partialDeriv grad divergence IsInvariantMeasureDensity
  noncanonicalHamiltonianVec
  stdSymplecticMatrix2D)
open scoped Topology

namespace PaperLib.InformationTheory

/-! ### 1. Logarithmic coordinate calculus on `Fin n → ℝ` -/

section LogPartialDeriv
variable {n : ℕ}

/-- Logarithmic coordinate derivative: $\partial_i (\log P)(x) = \partial_i P(x) / P(x)$. -/
theorem partialDeriv_log_eq_div {P : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (i : Fin n)
    (hP : DifferentiableAt ℝ P x) (hP0 : P x ≠ 0) :
    partialDeriv i (fun y ↦ log (P y)) x = partialDeriv i P x / P x := by
  have hlog : DifferentiableAt ℝ log (P x) := (hasDerivAt_log hP0).differentiableAt
  have hchain := Dynamics.partialDeriv_comp_real i hlog hP
  change partialDeriv i (fun y ↦ log (P y)) x = deriv log (P x) * partialDeriv i P x at hchain
  rw [hchain, (hasDerivAt_log hP0).deriv, div_eq_inv_mul]

/-- Clearing the denominator: $P(x)\,\partial_i (\log P)(x) = \partial_i P(x)$. -/
theorem mul_partialDeriv_log_eq {P : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (i : Fin n)
    (hP : DifferentiableAt ℝ P x) (hP0 : P x ≠ 0) :
    P x * partialDeriv i (fun y ↦ log (P y)) x = partialDeriv i P x := by
  rw [partialDeriv_log_eq_div i hP hP0, mul_div_cancel₀ _ hP0]

/-- Local differentiability of $\partial_i (\log P)$ at `x`. -/
theorem differentiableAt_partialDeriv_log {P : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (i : Fin n)
    (hP_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ P y) (hP_ne : ∀ᶠ y in 𝓝 x, P y ≠ 0)
    (hPd : DifferentiableAt ℝ (partialDeriv i P) x) :
    DifferentiableAt ℝ (partialDeriv i (fun y ↦ log (P y))) x := by
  have hdiv : DifferentiableAt ℝ (fun y ↦ partialDeriv i P y * (P y)⁻¹) x :=
    hPd.fun_mul (hP_diff.self_of_nhds.inv hP_ne.self_of_nhds)
  have heq : partialDeriv i (fun y ↦ log (P y)) =ᶠ[𝓝 x] fun y ↦ partialDeriv i P y * (P y)⁻¹ := by
    filter_upwards [hP_diff, hP_ne] with y hy_diff hy_ne
    rw [partialDeriv_log_eq_div i hy_diff hy_ne, div_eq_mul_inv]
  exact hdiv.congr_of_eventuallyEq heq

/-- Second logarithmic derivative:
$\partial_i^2 (\log P)(x) = \partial_i^2 P(x) / P(x) - (\partial_i P(x) / P(x))^2$. -/
theorem partialDeriv_second_log_eq {P : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (i : Fin n)
    (hP_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ P y) (hP_ne : ∀ᶠ y in 𝓝 x, P y ≠ 0)
    (hPd : DifferentiableAt ℝ (partialDeriv i P) x) :
    partialDeriv i (partialDeriv i (fun y ↦ log (P y))) x =
      partialDeriv i (partialDeriv i P) x / P x - (partialDeriv i P x / P x) ^ 2 := by
  have heq : partialDeriv i (fun y ↦ log (P y)) =ᶠ[𝓝 x] fun y ↦ partialDeriv i P y / P y := by
    filter_upwards [hP_diff, hP_ne] with y hy_diff hy_ne
    exact partialDeriv_log_eq_div i hy_diff hy_ne
  have hP0 : P x ≠ 0 := hP_ne.self_of_nhds
  rw [Dynamics.partialDeriv_congr_eventuallyEq i heq,
    Dynamics.partialDeriv_div i hPd hP_diff.self_of_nhds hP0]
  field_simp [hP0]

/-- Pointwise Fisher-information identity:
$-P(x)\,\partial_i^2 (\log P)(x) = (\partial_i P(x))^2 / P(x) - \partial_i^2 P(x)$. -/
theorem neg_mul_partialDeriv_second_log_eq {P : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (i : Fin n)
    (hP_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ P y) (hP_ne : ∀ᶠ y in 𝓝 x, P y ≠ 0)
    (hPd : DifferentiableAt ℝ (partialDeriv i P) x) :
    -P x * partialDeriv i (partialDeriv i (fun y ↦ log (P y))) x =
      (partialDeriv i P x) ^ 2 / P x - partialDeriv i (partialDeriv i P) x := by
  have hP0 : P x ≠ 0 := hP_ne.self_of_nhds
  rw [partialDeriv_second_log_eq i hP_diff hP_ne hPd]; field_simp [hP0]; ring

/-- Product derivative: $\partial_i (P \log P)(x) = \partial_i P(x)\,(\log P(x) + 1)$. -/
theorem partialDeriv_mul_log {P : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (i : Fin n)
    (hP : DifferentiableAt ℝ P x) (hP0 : P x ≠ 0) :
    partialDeriv i (fun y ↦ P y * log (P y)) x = partialDeriv i P x * (log (P x) + 1) := by
  have hlog : DifferentiableAt ℝ (fun y ↦ log (P y)) x :=
    ((hasDerivAt_log hP0).differentiableAt).comp x hP
  rw [Dynamics.partialDeriv_mul i hP hlog, mul_partialDeriv_log_eq i hP hP0]; ring

/-- Coordinate gradient of $P \log P$: $\nabla (P \log P)(x) = (\log P(x) + 1) \nabla P(x)$. -/
theorem grad_mul_log {P : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hP : DifferentiableAt ℝ P x) (hP0 : P x ≠ 0) :
    grad (fun y ↦ P y * log (P y)) x = (log (P x) + 1) • grad P x := by
  ext i
  rw [Dynamics.grad_apply, Pi.smul_apply, smul_eq_mul, Dynamics.grad_apply,
    partialDeriv_mul_log i hP hP0]; ring

/-- General $n$-dimensional pointwise entropy-rate divergence identity:
$\nabla \cdot (P Z)\,(\log P + 1) = P (\nabla \cdot Z) + \nabla \cdot ((P \log P) Z)$. -/
theorem divergence_smul_mul_log_add_one {P : (Fin n → ℝ) → ℝ} {Z : (Fin n → ℝ) → Fin n → ℝ}
    {x : Fin n → ℝ} (hP : DifferentiableAt ℝ P x) (hP0 : P x ≠ 0) (hZ : DifferentiableAt ℝ Z x) :
    divergence (fun y ↦ P y • Z y) x * (log (P x) + 1) =
      P x * divergence Z x + divergence (fun y ↦ (P y * log (P y)) • Z y) x := by
  have hPlog : DifferentiableAt ℝ (fun y ↦ P y * log (P y)) x :=
    hP.fun_mul (((hasDerivAt_log hP0).differentiableAt).comp x hP)
  rw [Dynamics.divergence_smul hP hZ, Dynamics.divergence_smul hPlog hZ, grad_mul_log hP hP0,
    smul_dotProduct, smul_eq_mul]; ring
end LogPartialDeriv

/-! ### 2. Canonical 2D Hamiltonian drift on `Fin 2 → ℝ` -/

section CanonicalHamiltonianDrift

/-- Canonical 2D Hamiltonian drift $u_H(q) = (-\partial_1 H(q), \partial_0 H(q))$. -/
noncomputable def canonicalHamiltonianDrift (H : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-partialDeriv 1 H q, partialDeriv 0 H q]

/-- Definitional unfolding of `canonicalHamiltonianDrift`. -/
theorem canonicalHamiltonianDrift_def (H : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    canonicalHamiltonianDrift H q = ![-partialDeriv 1 H q, partialDeriv 0 H q] := by rfl

@[simp, grind =] theorem canonicalHamiltonianDrift_zero (H : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    canonicalHamiltonianDrift H q 0 = -partialDeriv 1 H q := by rfl

@[simp, grind =] theorem canonicalHamiltonianDrift_one (H : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    canonicalHamiltonianDrift H q 1 = partialDeriv 0 H q := by rfl

/-- `canonicalHamiltonianDrift H` coincides with `noncanonicalHamiltonianVec` for
`stdSymplecticMatrix2D`. -/
theorem canonicalHamiltonianDrift_eq_noncanonicalHamiltonianVec (H : (Fin 2 → ℝ) → ℝ)
    (q : Fin 2 → ℝ) :
    canonicalHamiltonianDrift H q =
      noncanonicalHamiltonianVec (fun _ ↦ stdSymplecticMatrix2D) H q := by
  ext i
  fin_cases i <;> simp [Dynamics.noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct,
    Dynamics.stdSymplecticMatrix2D_apply, Dynamics.grad_apply]

/-- The canonical Hamiltonian drift of a `C^2` Hamiltonian `H` is differentiable at `q`. -/
theorem differentiableAt_canonicalHamiltonianDrift {H : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ}
    (hH : ContDiffAt ℝ 2 H q) : DifferentiableAt ℝ (canonicalHamiltonianDrift H) q := by
  rw [differentiableAt_pi]; intro i
  match i with
  | 0 =>
    change DifferentiableAt ℝ (fun y ↦ -partialDeriv 1 H y) q
    exact (Dynamics.differentiableAt_partialDeriv hH 1).neg
  | 1 => exact Dynamics.differentiableAt_partialDeriv hH 0

/-- Global differentiability of `canonicalHamiltonianDrift H` for `ContDiff ℝ 2 H`. -/
theorem differentiable_canonicalHamiltonianDrift {H : (Fin 2 → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) :
    Differentiable ℝ (canonicalHamiltonianDrift H) :=
  fun q ↦ differentiableAt_canonicalHamiltonianDrift (hH.contDiffAt (x := q))

/-- Liouville divergence-free theorem for the canonical 2D Hamiltonian drift via
Clairaut–Schwarz symmetry (`Dynamics.partialDeriv_comm`). -/
theorem divergence_canonicalHamiltonianDrift_eq_zero {H : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ}
    (hH : ContDiffAt ℝ 2 H q) : divergence (canonicalHamiltonianDrift H) q = 0 := by
  rw [Dynamics.divergence_def, Fin.sum_univ_two]
  simp only [canonicalHamiltonianDrift_zero, canonicalHamiltonianDrift_one]
  rw [Dynamics.partialDeriv_neg, Dynamics.partialDeriv_comm hH 0 1, neg_add_cancel]

/-- Energy conservation (orthogonality): $\nabla H(q) \cdot u_H(q) = 0$ unconditionally. -/
theorem dotProduct_grad_canonicalHamiltonianDrift_eq_zero (H : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    dotProduct (grad H q) (canonicalHamiltonianDrift H q) = 0 := by
  rw [dotProduct, Fin.sum_univ_two]
  simp only [Dynamics.grad_apply, canonicalHamiltonianDrift_zero, canonicalHamiltonianDrift_one]
  ring

/-- Unit density `1` is an invariant measure density for `canonicalHamiltonianDrift H` ($C^2$). -/
theorem isInvariantMeasureDensity_one_canonicalHamiltonianDrift {H : (Fin 2 → ℝ) → ℝ}
    (hH : ContDiff ℝ 2 H) :
    IsInvariantMeasureDensity (canonicalHamiltonianDrift H) (fun _ ↦ 1) := by
  rw [Dynamics.isInvariantMeasureDensity_iff]; intro q
  have h1 : (fun y : Fin 2 → ℝ ↦ (1 : ℝ) • canonicalHamiltonianDrift H y) =
      canonicalHamiltonianDrift H := funext fun _ ↦ one_smul ℝ _
  rw [h1]; exact divergence_canonicalHamiltonianDrift_eq_zero (hH.contDiffAt (x := q))
end CanonicalHamiltonianDrift

/-! ### 3. 2D anisotropic Fokker–Planck velocity and operator -/

section FokkerPlanckOperator

/-- 2D anisotropic Fokker–Planck velocity field
$Z(q) = (u_0 - \frac{1}{2} D_0 \partial_0 \log P,\; u_1 - \frac{1}{2} D_1 \partial_1 \log P)$. -/
noncomputable def fokkerPlanckVelocity (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ)
    (P : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u q 0 - (1 / 2 : ℝ) * D0 * partialDeriv 0 (fun y ↦ log (P y)) q,
    u q 1 - (1 / 2 : ℝ) * D1 * partialDeriv 1 (fun y ↦ log (P y)) q]

/-- Definitional unfolding of `fokkerPlanckVelocity`. -/
theorem fokkerPlanckVelocity_def (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ)
    (P : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    fokkerPlanckVelocity u D0 D1 P q =
      ![u q 0 - (1 / 2 : ℝ) * D0 * partialDeriv 0 (fun y ↦ log (P y)) q,
        u q 1 - (1 / 2 : ℝ) * D1 * partialDeriv 1 (fun y ↦ log (P y)) q] := by rfl

@[simp, grind =] theorem fokkerPlanckVelocity_zero (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ)
    (P : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    fokkerPlanckVelocity u D0 D1 P q 0 =
      u q 0 - (1 / 2 : ℝ) * D0 * partialDeriv 0 (fun y ↦ log (P y)) q := by rfl

@[simp, grind =] theorem fokkerPlanckVelocity_one (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ)
    (P : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    fokkerPlanckVelocity u D0 D1 P q 1 =
      u q 1 - (1 / 2 : ℝ) * D1 * partialDeriv 1 (fun y ↦ log (P y)) q := by rfl

/-- Differentiability of `fokkerPlanckVelocity u D0 D1 P` at `q`. -/
theorem differentiableAt_fokkerPlanckVelocity {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ}
    {P : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ} (hu : DifferentiableAt ℝ u q)
    (hP_diff : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y) (hP_ne : ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : DifferentiableAt ℝ (partialDeriv 1 P) q) :
    DifferentiableAt ℝ (fokkerPlanckVelocity u D0 D1 P) q := by
  rw [differentiableAt_pi]; intro i
  match i with
  | 0 =>
    change DifferentiableAt ℝ
      (fun y ↦ u y 0 - (1 / 2 : ℝ) * D0 * partialDeriv 0 (fun z ↦ log (P z)) y) q
    exact (differentiableAt_pi.mp hu 0).fun_sub
      ((differentiableAt_partialDeriv_log 0 hP_diff hP_ne hPd0).const_mul ((1 / 2 : ℝ) * D0))
  | 1 =>
    change DifferentiableAt ℝ
      (fun y ↦ u y 1 - (1 / 2 : ℝ) * D1 * partialDeriv 1 (fun z ↦ log (P z)) y) q
    exact (differentiableAt_pi.mp hu 1).fun_sub
      ((differentiableAt_partialDeriv_log 1 hP_diff hP_ne hPd1).const_mul ((1 / 2 : ℝ) * D1))

/-- 2D anisotropic Fokker–Planck operator:
$\mathcal{L} P = -\nabla \cdot (P u) + \frac{1}{2} D_0 \partial_0^2 P +
\frac{1}{2} D_1 \partial_1^2 P$. -/
noncomputable def fokkerPlanckOperator (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ)
    (P : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  -divergence (fun y ↦ P y • u y) q +
    (1 / 2 : ℝ) * D0 * partialDeriv 0 (partialDeriv 0 P) q +
    (1 / 2 : ℝ) * D1 * partialDeriv 1 (partialDeriv 1 P) q

/-- Definitional unfolding of `fokkerPlanckOperator`. -/
theorem fokkerPlanckOperator_def (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ)
    (P : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) :
    fokkerPlanckOperator u D0 D1 P q =
      -divergence (fun y ↦ P y • u y) q +
        (1 / 2 : ℝ) * D0 * partialDeriv 0 (partialDeriv 0 P) q +
        (1 / 2 : ℝ) * D1 * partialDeriv 1 (partialDeriv 1 P) q := by rfl

private lemma fokkerPlanckVelocity_smul_eq_eventually {u : (Fin 2 → ℝ) → Fin 2 → ℝ} (D0 D1 : ℝ)
    {P : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ}
    (hP_diff : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y) (hP_ne : ∀ᶠ y in 𝓝 q, P y ≠ 0) :
    (fun y ↦ P y • fokkerPlanckVelocity u D0 D1 P y) =ᶠ[𝓝 q]
      fun y ↦ ![P y * u y 0 - (1 / 2 : ℝ) * D0 * partialDeriv 0 P y,
                P y * u y 1 - (1 / 2 : ℝ) * D1 * partialDeriv 1 P y] := by
  filter_upwards [hP_diff, hP_ne] with y hy_diff hy_ne
  ext i
  match i with
  | 0 =>
    simp only [Pi.smul_apply, smul_eq_mul, fokkerPlanckVelocity_zero, Matrix.cons_val_zero]
    rw [mul_sub, show P y * ((1 / 2 : ℝ) * D0 * partialDeriv 0 (fun z ↦ log (P z)) y) =
      (1 / 2 : ℝ) * D0 * (P y * partialDeriv 0 (fun z ↦ log (P z)) y) by ring,
      mul_partialDeriv_log_eq 0 hy_diff hy_ne]
  | 1 =>
    simp only [Pi.smul_apply, smul_eq_mul, fokkerPlanckVelocity_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [mul_sub, show P y * ((1 / 2 : ℝ) * D1 * partialDeriv 1 (fun z ↦ log (P z)) y) =
      (1 / 2 : ℝ) * D1 * (P y * partialDeriv 1 (fun z ↦ log (P z)) y) by ring,
      mul_partialDeriv_log_eq 1 hy_diff hy_ne]

/-- Divergence form of the 2D anisotropic Fokker–Planck PDE:
$-\nabla \cdot (P Z) = \mathcal{L} P$. -/
theorem neg_divergence_fokkerPlanckVelocity_mul_eq {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ}
    {P : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ}
    (hP_diff : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y) (hP_ne : ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hu : DifferentiableAt ℝ u q)
    (hPd0 : DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : DifferentiableAt ℝ (partialDeriv 1 P) q) :
    -divergence (fun y ↦ P y • fokkerPlanckVelocity u D0 D1 P y) q =
      fokkerPlanckOperator u D0 D1 P q := by
  have heq := fokkerPlanckVelocity_smul_eq_eventually (u := u) D0 D1 hP_diff hP_ne
  have hPq : DifferentiableAt ℝ P q := hP_diff.self_of_nhds
  rw [Dynamics.divergence_congr_eventuallyEq heq, Dynamics.divergence_def, Fin.sum_univ_two,
    fokkerPlanckOperator_def, Dynamics.divergence_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  rw [Dynamics.partialDeriv_sub 0 (hPq.fun_mul (differentiableAt_pi.mp hu 0)) (hPd0.const_mul _),
    Dynamics.partialDeriv_sub 1 (hPq.fun_mul (differentiableAt_pi.mp hu 1)) (hPd1.const_mul _),
    Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_const_mul]; ring

/-- Expansion of `fokkerPlanckOperator` for a canonical 2D Hamiltonian drift ($C^2$). -/
theorem fokkerPlanckOperator_canonicalHamiltonianDrift {H : (Fin 2 → ℝ) → ℝ} {D0 D1 : ℝ}
    {P : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ} (hH : ContDiffAt ℝ 2 H q) (hP : DifferentiableAt ℝ P q) :
    fokkerPlanckOperator (canonicalHamiltonianDrift H) D0 D1 P q =
      partialDeriv 1 H q * partialDeriv 0 P q - partialDeriv 0 H q * partialDeriv 1 P q +
        (1 / 2 : ℝ) * D0 * partialDeriv 0 (partialDeriv 0 P) q +
        (1 / 2 : ℝ) * D1 * partialDeriv 1 (partialDeriv 1 P) q := by
  rw [fokkerPlanckOperator_def,
    Dynamics.divergence_smul hP (differentiableAt_canonicalHamiltonianDrift hH),
    divergence_canonicalHamiltonianDrift_eq_zero hH, mul_zero, add_zero,
    dotProduct, Fin.sum_univ_two]
  simp only [Dynamics.grad_apply, canonicalHamiltonianDrift_zero, canonicalHamiltonianDrift_one]
  ring

/-- Pointwise divergence of the Fokker–Planck velocity field:
$\nabla \cdot Z = \nabla \cdot u - \frac{1}{2} D_0 \partial_0^2 \log P -
\frac{1}{2} D_1 \partial_1^2 \log P$. -/
theorem divergence_fokkerPlanckVelocity_eq {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ}
    {P : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ} (hu : DifferentiableAt ℝ u q)
    (hP_diff : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y) (hP_ne : ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : DifferentiableAt ℝ (partialDeriv 1 P) q) :
    divergence (fokkerPlanckVelocity u D0 D1 P) q = divergence u q -
      (1 / 2 : ℝ) * D0 * partialDeriv 0 (partialDeriv 0 (fun y ↦ log (P y))) q -
      (1 / 2 : ℝ) * D1 * partialDeriv 1 (partialDeriv 1 (fun y ↦ log (P y))) q := by
  have hd0 := differentiableAt_partialDeriv_log 0 hP_diff hP_ne hPd0
  have hd1 := differentiableAt_partialDeriv_log 1 hP_diff hP_ne hPd1
  rw [Dynamics.divergence_def, Fin.sum_univ_two, Dynamics.divergence_def, Fin.sum_univ_two]
  simp only [fokkerPlanckVelocity_zero, fokkerPlanckVelocity_one]
  rw [Dynamics.partialDeriv_sub 0 (differentiableAt_pi.mp hu 0) (hd0.const_mul _),
    Dynamics.partialDeriv_sub 1 (differentiableAt_pi.mp hu 1) (hd1.const_mul _),
    Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_const_mul]; ring

/-- Pointwise divergence of `fokkerPlanckVelocity` for a canonical 2D Hamiltonian drift ($C^2$). -/
theorem divergence_fokkerPlanckVelocity_canonicalHamiltonianDrift {H : (Fin 2 → ℝ) → ℝ}
    {D0 D1 : ℝ} {P : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ} (hH : ContDiffAt ℝ 2 H q)
    (hP_diff : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y) (hP_ne : ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : DifferentiableAt ℝ (partialDeriv 1 P) q) :
    divergence (fokkerPlanckVelocity (canonicalHamiltonianDrift H) D0 D1 P) q =
      -(1 / 2 : ℝ) * D0 * partialDeriv 0 (partialDeriv 0 (fun y ↦ log (P y))) q -
      (1 / 2 : ℝ) * D1 * partialDeriv 1 (partialDeriv 1 (fun y ↦ log (P y))) q := by
  rw [divergence_fokkerPlanckVelocity_eq (differentiableAt_canonicalHamiltonianDrift hH)
      hP_diff hP_ne hPd0 hPd1,
    divergence_canonicalHamiltonianDrift_eq_zero hH]; ring
end FokkerPlanckOperator

/-! ### 4. Entropy production rate, boundary flux, Fisher information, and exact identities -/

section EntropyProduction

/-- Fokker–Planck entropy production rate $\sigma = \langle \nabla \cdot Z \rangle$. -/
noncomputable def fokkerPlanckEntropyProduction (μ : Measure (Fin 2 → ℝ))
    (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ) (P : (Fin 2 → ℝ) → ℝ) : ℝ :=
  ensembleAvg μ P (divergence (fokkerPlanckVelocity u D0 D1 P))

/-- Definitional unfolding of `fokkerPlanckEntropyProduction`. -/
theorem fokkerPlanckEntropyProduction_def (μ : Measure (Fin 2 → ℝ))
    (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ) (P : (Fin 2 → ℝ) → ℝ) :
    fokkerPlanckEntropyProduction μ u D0 D1 P =
      ensembleAvg μ P (divergence (fokkerPlanckVelocity u D0 D1 P)) := by rfl

@[simp, grind =] theorem fokkerPlanckEntropyProduction_zero_measure
    (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ) (P : (Fin 2 → ℝ) → ℝ) :
    fokkerPlanckEntropyProduction (0 : Measure (Fin 2 → ℝ)) u D0 D1 P = 0 := by
  simp [fokkerPlanckEntropyProduction_def, ensembleAvg_def]

@[simp, grind =] theorem fokkerPlanckEntropyProduction_zero_density
    (μ : Measure (Fin 2 → ℝ)) (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ) :
    fokkerPlanckEntropyProduction μ u D0 D1 0 = 0 := by
  simp [fokkerPlanckEntropyProduction_def]

/-- Outward entropy boundary flux $L = -\int \nabla \cdot ((P \log P) Z)\, d\mu$. -/
noncomputable def fokkerPlanckBoundaryFlux (μ : Measure (Fin 2 → ℝ))
    (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ) (P : (Fin 2 → ℝ) → ℝ) : ℝ :=
  -∫ q, divergence (fun y ↦ (P y * log (P y)) • fokkerPlanckVelocity u D0 D1 P y) q ∂μ

/-- Definitional unfolding of `fokkerPlanckBoundaryFlux`. -/
theorem fokkerPlanckBoundaryFlux_def (μ : Measure (Fin 2 → ℝ))
    (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ) (P : (Fin 2 → ℝ) → ℝ) :
    fokkerPlanckBoundaryFlux μ u D0 D1 P =
      -∫ q, divergence (fun y ↦ (P y * log (P y)) • fokkerPlanckVelocity u D0 D1 P y) q ∂μ := by rfl

@[simp, grind =] theorem fokkerPlanckBoundaryFlux_zero_measure
    (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ) (P : (Fin 2 → ℝ) → ℝ) :
    fokkerPlanckBoundaryFlux (0 : Measure (Fin 2 → ℝ)) u D0 D1 P = 0 := by
  simp [fokkerPlanckBoundaryFlux_def]

@[simp, grind =] theorem fokkerPlanckBoundaryFlux_zero_density
    (μ : Measure (Fin 2 → ℝ)) (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (D0 D1 : ℝ) :
    fokkerPlanckBoundaryFlux μ u D0 D1 0 = 0 := by
  simp [fokkerPlanckBoundaryFlux_def]

/-- Anisotropic Fisher-information production functional
$\frac{1}{2} D_0 \int (\partial_0 P)^2 / P\,d\mu +
\frac{1}{2} D_1 \int (\partial_1 P)^2 / P\,d\mu$. -/
noncomputable def fokkerPlanckFisherProduction (μ : Measure (Fin 2 → ℝ))
    (D0 D1 : ℝ) (P : (Fin 2 → ℝ) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * D0 * ∫ q, (partialDeriv 0 P q) ^ 2 / P q ∂μ +
    (1 / 2 : ℝ) * D1 * ∫ q, (partialDeriv 1 P q) ^ 2 / P q ∂μ

/-- Definitional unfolding of `fokkerPlanckFisherProduction`. -/
theorem fokkerPlanckFisherProduction_def (μ : Measure (Fin 2 → ℝ))
    (D0 D1 : ℝ) (P : (Fin 2 → ℝ) → ℝ) :
    fokkerPlanckFisherProduction μ D0 D1 P =
      (1 / 2 : ℝ) * D0 * ∫ q, (partialDeriv 0 P q) ^ 2 / P q ∂μ +
        (1 / 2 : ℝ) * D1 * ∫ q, (partialDeriv 1 P q) ^ 2 / P q ∂μ := by rfl

@[simp, grind =] theorem fokkerPlanckFisherProduction_zero_measure
    (D0 D1 : ℝ) (P : (Fin 2 → ℝ) → ℝ) :
    fokkerPlanckFisherProduction (0 : Measure (Fin 2 → ℝ)) D0 D1 P = 0 := by
  simp [fokkerPlanckFisherProduction_def]

@[simp, grind =] theorem fokkerPlanckFisherProduction_zero_diff
    (μ : Measure (Fin 2 → ℝ)) (P : (Fin 2 → ℝ) → ℝ) :
    fokkerPlanckFisherProduction μ 0 0 P = 0 := by
  simp [fokkerPlanckFisherProduction_def]

/-- Nonnegativity of `fokkerPlanckFisherProduction` for `D0, D1 ≥ 0` and `0 ≤ᵐ[μ] P`. -/
theorem fokkerPlanckFisherProduction_nonneg {μ : Measure (Fin 2 → ℝ)} {D0 D1 : ℝ}
    {P : (Fin 2 → ℝ) → ℝ} (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (hP : 0 ≤ᵐ[μ] P) :
    0 ≤ fokkerPlanckFisherProduction μ D0 D1 P := by
  rw [fokkerPlanckFisherProduction_def]
  have hi0 : 0 ≤ ∫ q, (partialDeriv 0 P q) ^ 2 / P q ∂μ :=
    integral_nonneg_of_ae (hP.mono fun _ hPq ↦ div_nonneg (sq_nonneg _) hPq)
  have hi1 : 0 ≤ ∫ q, (partialDeriv 1 P q) ^ 2 / P q ∂μ :=
    integral_nonneg_of_ae (hP.mono fun _ hPq ↦ div_nonneg (sq_nonneg _) hPq)
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD0) hi0)
    (mul_nonneg (mul_nonneg (by norm_num) hD1) hi1)

/-- Pointwise Fokker–Planck entropy-rate integrand identity (divergence form). -/
theorem fokkerPlanck_entropy_rate_integrand_eq {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ}
    {P : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ} (hu : DifferentiableAt ℝ u q)
    (hP_diff : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y) (hP_ne : ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : DifferentiableAt ℝ (partialDeriv 1 P) q) :
    -((-divergence (fun y ↦ P y • fokkerPlanckVelocity u D0 D1 P y) q) * (log (P q) + 1)) =
      P q * divergence (fokkerPlanckVelocity u D0 D1 P) q +
        divergence (fun y ↦ (P y * log (P y)) • fokkerPlanckVelocity u D0 D1 P y) q := by
  rw [neg_mul, neg_neg]
  exact divergence_smul_mul_log_add_one hP_diff.self_of_nhds hP_ne.self_of_nhds
    (differentiableAt_fokkerPlanckVelocity hu hP_diff hP_ne hPd0 hPd1)

/-- Pointwise Fokker–Planck entropy-rate integrand identity (operator form). -/
theorem fokkerPlanckOperator_entropy_rate_integrand_eq {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ}
    {P : (Fin 2 → ℝ) → ℝ} {q : Fin 2 → ℝ} (hu : DifferentiableAt ℝ u q)
    (hP_diff : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y) (hP_ne : ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : DifferentiableAt ℝ (partialDeriv 1 P) q) :
    -(fokkerPlanckOperator u D0 D1 P q * (log (P q) + 1)) =
      P q * divergence (fokkerPlanckVelocity u D0 D1 P) q +
        divergence (fun y ↦ (P y * log (P y)) • fokkerPlanckVelocity u D0 D1 P y) q := by
  rw [← neg_divergence_fokkerPlanckVelocity_mul_eq hP_diff hP_ne hu hPd0 hPd1]
  exact fokkerPlanck_entropy_rate_integrand_eq hu hP_diff hP_ne hPd0 hPd1

/-- Integrated Fokker–Planck entropy-rate decomposition (divergence form):
$\int -(-\nabla \cdot (P Z))(\log P + 1)\,d\mu = \sigma - L$. -/
theorem integral_fokkerPlanck_entropy_rate_eq_sub {μ : Measure (Fin 2 → ℝ)}
    {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ} {P : (Fin 2 → ℝ) → ℝ}
    (hu : ∀ᵐ q ∂μ, DifferentiableAt ℝ u q)
    (hP_diff : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y)
    (hP_ne : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 1 P) q)
    (hσ_int : Integrable (fun q ↦ P q * divergence (fokkerPlanckVelocity u D0 D1 P) q) μ)
    (hL_int : Integrable (fun q ↦ divergence
      (fun y ↦ (P y * log (P y)) • fokkerPlanckVelocity u D0 D1 P y) q) μ) :
    ∫ q, -((-divergence (fun y ↦ P y • fokkerPlanckVelocity u D0 D1 P y) q) * (log (P q) + 1)) ∂μ =
      fokkerPlanckEntropyProduction μ u D0 D1 P - fokkerPlanckBoundaryFlux μ u D0 D1 P := by
  have hae : (fun q ↦
      -((-divergence (fun y ↦ P y • fokkerPlanckVelocity u D0 D1 P y) q) * (log (P q) + 1))) =ᵐ[μ]
      fun q ↦ P q * divergence (fokkerPlanckVelocity u D0 D1 P) q +
        divergence (fun y ↦ (P y * log (P y)) • fokkerPlanckVelocity u D0 D1 P y) q := by
    filter_upwards [hu, hP_diff, hP_ne, hPd0, hPd1] with q huq hPd hPn h0 h1
    exact fokkerPlanck_entropy_rate_integrand_eq huq hPd hPn h0 h1
  rw [integral_congr_ae hae, integral_add hσ_int hL_int, fokkerPlanckEntropyProduction_def,
    ensembleAvg_def, fokkerPlanckBoundaryFlux_def, sub_neg_eq_add]

/-- Integrated Fokker–Planck entropy-rate decomposition (operator form):
$\int -(\mathcal{L} P)(\log P + 1)\,d\mu = \sigma - L$. -/
theorem integral_fokkerPlanckOperator_entropy_rate_eq_sub {μ : Measure (Fin 2 → ℝ)}
    {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ} {P : (Fin 2 → ℝ) → ℝ}
    (hu : ∀ᵐ q ∂μ, DifferentiableAt ℝ u q)
    (hP_diff : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y)
    (hP_ne : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 1 P) q)
    (hσ_int : Integrable (fun q ↦ P q * divergence (fokkerPlanckVelocity u D0 D1 P) q) μ)
    (hL_int : Integrable (fun q ↦ divergence
      (fun y ↦ (P y * log (P y)) • fokkerPlanckVelocity u D0 D1 P y) q) μ) :
    ∫ q, -(fokkerPlanckOperator u D0 D1 P q * (log (P q) + 1)) ∂μ =
      fokkerPlanckEntropyProduction μ u D0 D1 P - fokkerPlanckBoundaryFlux μ u D0 D1 P := by
  have hae : (fun q ↦ -(fokkerPlanckOperator u D0 D1 P q * (log (P q) + 1))) =ᵐ[μ]
      fun q ↦ -((-divergence (fun y ↦ P y • fokkerPlanckVelocity u D0 D1 P y) q) *
        (log (P q) + 1)) := by
    filter_upwards [hu, hP_diff, hP_ne, hPd0, hPd1] with q huq hPd hPn h0 h1
    rw [neg_divergence_fokkerPlanckVelocity_mul_eq hPd hPn huq h0 h1]
  rw [integral_congr_ae hae]
  exact integral_fokkerPlanck_entropy_rate_eq_sub hu hP_diff hP_ne hPd0 hPd1 hσ_int hL_int

/-- Explicit formula for the entropy production rate under a divergence-free drift:
$\sigma = -\frac{1}{2} D_0 \langle \partial_0^2 \log P \rangle -
\frac{1}{2} D_1 \langle \partial_1^2 \log P \rangle$. -/
theorem fokkerPlanckEntropyProduction_eq_neg_half_sum {μ : Measure (Fin 2 → ℝ)}
    {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ} {P : (Fin 2 → ℝ) → ℝ}
    (hdiv : ∀ᵐ q ∂μ, divergence u q = 0) (hu : ∀ᵐ q ∂μ, DifferentiableAt ℝ u q)
    (hP_diff : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y)
    (hP_ne : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 1 P) q)
    (hint0 : Integrable (fun q ↦ P q * partialDeriv 0 (partialDeriv 0 (fun y ↦ log (P y))) q) μ)
    (hint1 : Integrable (fun q ↦ P q * partialDeriv 1 (partialDeriv 1 (fun y ↦ log (P y))) q) μ) :
    fokkerPlanckEntropyProduction μ u D0 D1 P =
      -(1 / 2 : ℝ) * D0 * ensembleAvg μ P (partialDeriv 0 (partialDeriv 0 (fun y ↦ log (P y)))) -
        (1 / 2 : ℝ) * D1 *
          ensembleAvg μ P (partialDeriv 1 (partialDeriv 1 (fun y ↦ log (P y)))) := by
  have hae : (fun q ↦ P q * divergence (fokkerPlanckVelocity u D0 D1 P) q) =ᵐ[μ]
      fun q ↦ -(1 / 2 : ℝ) * D0 * (P q * partialDeriv 0 (partialDeriv 0 (fun y ↦ log (P y))) q) -
        (1 / 2 : ℝ) * D1 * (P q * partialDeriv 1 (partialDeriv 1 (fun y ↦ log (P y))) q) := by
    filter_upwards [hdiv, hu, hP_diff, hP_ne, hPd0, hPd1] with q hdivq huq hPd hPn h0 h1
    rw [divergence_fokkerPlanckVelocity_eq huq hPd hPn h0 h1, hdivq]; ring
  rw [fokkerPlanckEntropyProduction_def, ensembleAvg_def, integral_congr_ae hae,
    integral_sub (hint0.const_mul _) (hint1.const_mul _),
    integral_const_mul, integral_const_mul, ensembleAvg_def, ensembleAvg_def]

/-- Explicit entropy production rate for a canonical 2D Hamiltonian drift (`ContDiff ℝ 2 H`). -/
theorem fokkerPlanckEntropyProduction_canonicalHamiltonianDrift {μ : Measure (Fin 2 → ℝ)}
    {H : (Fin 2 → ℝ) → ℝ} {D0 D1 : ℝ} {P : (Fin 2 → ℝ) → ℝ} (hH : ContDiff ℝ 2 H)
    (hP_diff : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y)
    (hP_ne : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 1 P) q)
    (hint0 : Integrable (fun q ↦ P q * partialDeriv 0 (partialDeriv 0 (fun y ↦ log (P y))) q) μ)
    (hint1 : Integrable (fun q ↦ P q * partialDeriv 1 (partialDeriv 1 (fun y ↦ log (P y))) q) μ) :
    fokkerPlanckEntropyProduction μ (canonicalHamiltonianDrift H) D0 D1 P =
      -(1 / 2 : ℝ) * D0 * ensembleAvg μ P (partialDeriv 0 (partialDeriv 0 (fun y ↦ log (P y)))) -
        (1 / 2 : ℝ) * D1 * ensembleAvg μ P (partialDeriv 1 (partialDeriv 1 (fun y ↦ log (P y)))) :=
  fokkerPlanckEntropyProduction_eq_neg_half_sum
    (ae_of_all _ fun q ↦ divergence_canonicalHamiltonianDrift_eq_zero (hH.contDiffAt (x := q)))
    (ae_of_all _ fun q ↦ differentiableAt_canonicalHamiltonianDrift (hH.contDiffAt (x := q)))
    hP_diff hP_ne hPd0 hPd1 hint0 hint1

/-- Exact Fisher-information decomposition for a divergence-free drift:
$\sigma = \sigma_{\mathrm{Fisher}} - \frac{1}{2} D_0 \int \partial_0^2 P -
\frac{1}{2} D_1 \int \partial_1^2 P$. -/
theorem fokkerPlanckEntropyProduction_eq_fisher_sub_laplacian {μ : Measure (Fin 2 → ℝ)}
    {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ} {P : (Fin 2 → ℝ) → ℝ}
    (hdiv : ∀ᵐ q ∂μ, divergence u q = 0) (hu : ∀ᵐ q ∂μ, DifferentiableAt ℝ u q)
    (hP_diff : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y)
    (hP_ne : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 1 P) q)
    (hfish0 : Integrable (fun q ↦ (partialDeriv 0 P q) ^ 2 / P q) μ)
    (hfish1 : Integrable (fun q ↦ (partialDeriv 1 P q) ^ 2 / P q) μ)
    (hlap0 : Integrable (fun q ↦ partialDeriv 0 (partialDeriv 0 P) q) μ)
    (hlap1 : Integrable (fun q ↦ partialDeriv 1 (partialDeriv 1 P) q) μ) :
    fokkerPlanckEntropyProduction μ u D0 D1 P =
      fokkerPlanckFisherProduction μ D0 D1 P -
        (1 / 2 : ℝ) * D0 * ∫ q, partialDeriv 0 (partialDeriv 0 P) q ∂μ -
        (1 / 2 : ℝ) * D1 * ∫ q, partialDeriv 1 (partialDeriv 1 P) q ∂μ := by
  have hae_main : (fun q ↦ P q * divergence (fokkerPlanckVelocity u D0 D1 P) q) =ᵐ[μ]
      fun q ↦ (1 / 2 : ℝ) * D0 * ((partialDeriv 0 P q) ^ 2 / P q -
          partialDeriv 0 (partialDeriv 0 P) q) +
        (1 / 2 : ℝ) * D1 * ((partialDeriv 1 P q) ^ 2 / P q -
          partialDeriv 1 (partialDeriv 1 P) q) := by
    filter_upwards [hdiv, hu, hP_diff, hP_ne, hPd0, hPd1] with q hdivq huq hPd hPn h0 h1
    have he0 := neg_mul_partialDeriv_second_log_eq 0 hPd hPn h0
    have he1 := neg_mul_partialDeriv_second_log_eq 1 hPd hPn h1
    rw [divergence_fokkerPlanckVelocity_eq huq hPd hPn h0 h1, hdivq]
    calc P q * (0 - (1 / 2 : ℝ) * D0 * partialDeriv 0 (partialDeriv 0 (fun y ↦ log (P y))) q -
            (1 / 2 : ℝ) * D1 * partialDeriv 1 (partialDeriv 1 (fun y ↦ log (P y))) q)
        = (1 / 2 : ℝ) * D0 * (-P q * partialDeriv 0 (partialDeriv 0 (fun y ↦ log (P y))) q) +
          (1 / 2 : ℝ) * D1 * (-P q * partialDeriv 1 (partialDeriv 1 (fun y ↦ log (P y))) q) := by
          ring
      _ = _ := by rw [he0, he1]
  have hsub0 : Integrable (fun q ↦ (partialDeriv 0 P q) ^ 2 / P q -
      partialDeriv 0 (partialDeriv 0 P) q) μ := hfish0.sub hlap0
  have hsub1 : Integrable (fun q ↦ (partialDeriv 1 P q) ^ 2 / P q -
      partialDeriv 1 (partialDeriv 1 P) q) μ := hfish1.sub hlap1
  rw [fokkerPlanckEntropyProduction_def, ensembleAvg_def, integral_congr_ae hae_main,
    integral_add (hsub0.const_mul ((1 / 2 : ℝ) * D0)) (hsub1.const_mul ((1 / 2 : ℝ) * D1)),
    integral_const_mul, integral_const_mul, integral_sub hfish0 hlap0, integral_sub hfish1 hlap1,
    fokkerPlanckFisherProduction_def]; ring

/-- Under vanishing boundary integrals ($\int \partial_0^2 P = \int \partial_1^2 P = 0$),
entropy production equals anisotropic Fisher information. -/
theorem fokkerPlanckEntropyProduction_eq_fisher_of_zero_boundary {μ : Measure (Fin 2 → ℝ)}
    {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ} {P : (Fin 2 → ℝ) → ℝ}
    (hdiv : ∀ᵐ q ∂μ, divergence u q = 0) (hu : ∀ᵐ q ∂μ, DifferentiableAt ℝ u q)
    (hP_diff : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y)
    (hP_ne : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 1 P) q)
    (hfish0 : Integrable (fun q ↦ (partialDeriv 0 P q) ^ 2 / P q) μ)
    (hfish1 : Integrable (fun q ↦ (partialDeriv 1 P q) ^ 2 / P q) μ)
    (hlap0 : Integrable (fun q ↦ partialDeriv 0 (partialDeriv 0 P) q) μ)
    (hlap1 : Integrable (fun q ↦ partialDeriv 1 (partialDeriv 1 P) q) μ)
    (hb0 : ∫ q, partialDeriv 0 (partialDeriv 0 P) q ∂μ = 0)
    (hb1 : ∫ q, partialDeriv 1 (partialDeriv 1 P) q ∂μ = 0) :
    fokkerPlanckEntropyProduction μ u D0 D1 P = fokkerPlanckFisherProduction μ D0 D1 P := by
  rw [fokkerPlanckEntropyProduction_eq_fisher_sub_laplacian hdiv hu hP_diff hP_ne hPd0 hPd1
    hfish0 hfish1 hlap0 hlap1, hb0, hb1]; ring

/-- Second-law nonnegativity ($\sigma \ge 0$) under divergence-free drift, nonnegative diffusion
coefficients, `0 ≤ᵐ[μ] P`, and vanishing boundary integrals. -/
theorem fokkerPlanckEntropyProduction_nonneg_of_zero_boundary {μ : Measure (Fin 2 → ℝ)}
    {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ} {P : (Fin 2 → ℝ) → ℝ}
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (hP : 0 ≤ᵐ[μ] P)
    (hdiv : ∀ᵐ q ∂μ, divergence u q = 0) (hu : ∀ᵐ q ∂μ, DifferentiableAt ℝ u q)
    (hP_diff : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ P y)
    (hP_ne : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, P y ≠ 0)
    (hPd0 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 0 P) q)
    (hPd1 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 1 P) q)
    (hfish0 : Integrable (fun q ↦ (partialDeriv 0 P q) ^ 2 / P q) μ)
    (hfish1 : Integrable (fun q ↦ (partialDeriv 1 P q) ^ 2 / P q) μ)
    (hlap0 : Integrable (fun q ↦ partialDeriv 0 (partialDeriv 0 P) q) μ)
    (hlap1 : Integrable (fun q ↦ partialDeriv 1 (partialDeriv 1 P) q) μ)
    (hb0 : ∫ q, partialDeriv 0 (partialDeriv 0 P) q ∂μ = 0)
    (hb1 : ∫ q, partialDeriv 1 (partialDeriv 1 P) q ∂μ = 0) :
    0 ≤ fokkerPlanckEntropyProduction μ u D0 D1 P := by
  rw [fokkerPlanckEntropyProduction_eq_fisher_of_zero_boundary hdiv hu hP_diff hP_ne hPd0 hPd1
    hfish0 hfish1 hlap0 hlap1 hb0 hb1]
  exact fokkerPlanckFisherProduction_nonneg hD0 hD1 hP
end EntropyProduction

/-! ### 5. Genuine time-derivative `HasDerivAt` entropy balance -/

section TimeDerivative

/-- Scalar chain rule for $s \mapsto -f(s) \log f(s)$ when `HasDerivAt f f' t` and `f t ≠ 0`. -/
theorem hasDerivAt_neg_mul_log {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (hf0 : f t ≠ 0) :
    HasDerivAt (fun s ↦ -(f s * log (f s))) (-(f' * (log (f t) + 1))) t := by
  have hmul := hf.mul (hf.log hf0)
  have hsimp : f' * log (f t) + f t * (f' / f t) = f' * (log (f t) + 1) := by
    rw [mul_div_cancel₀ _ hf0]; ring
  rw [hsimp] at hmul; exact hmul.neg

/-- Differentiating `densityDiffEntropy μ (P s)` under the integral sign on any measurable space
`α` via dominated convergence (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem hasDerivAt_densityDiffEntropy_eq_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {P P' : ℝ → α → ℝ} {bound : α → ℝ} {t₀ ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (fun x ↦ P s x * log (P s x)) μ)
    (hint : Integrable (fun x ↦ P t₀ x * log (P t₀ x)) μ)
    (hmeas' : AEStronglyMeasurable (fun x ↦ P' t₀ x * (log (P t₀ x) + 1)) μ)
    (h_ne : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t₀ ε, P s x ≠ 0)
    (h_diff : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t₀ ε, HasDerivAt (fun r ↦ P r x) (P' s x) s)
    (h_bound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t₀ ε, ‖P' s x * (log (P s x) + 1)‖ ≤ bound x)
    (h_bound_int : Integrable bound μ) :
    HasDerivAt (fun s ↦ densityDiffEntropy μ (P s))
      (-∫ x, P' t₀ x * (log (P t₀ x) + 1) ∂μ) t₀ := by
  have hderiv : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t₀ ε,
      HasDerivAt (fun r ↦ P r x * log (P r x)) (P' s x * (log (P s x) + 1)) s := by
    filter_upwards [h_ne, h_diff] with x hne hd s hs
    have hmul := (hd s hs).mul ((hd s hs).log (hne s hs))
    have hsimp : P' s x * log (P s x) + P s x * (P' s x / P s x) =
        P' s x * (log (P s x) + 1) := by rw [mul_div_cancel₀ _ (hne s hs)]; ring
    rwa [hsimp] at hmul
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ hε) hmeas hint hmeas' h_bound h_bound_int hderiv
  have hfun : (fun s ↦ densityDiffEntropy μ (P s)) = fun s ↦ -∫ x, P s x * log (P s x) ∂μ :=
    funext fun s ↦ densityDiffEntropy_def μ (P s)
  rw [hfun]; exact hres.2.neg

/-- Time-derivative entropy balance under the divergence-form Fokker–Planck PDE at `t₀`:
$\frac{d}{dt} \Sigma(P_t)\big|_{t=t_0} = \sigma - L$. -/
theorem hasDerivAt_densityDiffEntropy_fokkerPlanck {μ : Measure (Fin 2 → ℝ)}
    {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ}
    {P P' : ℝ → (Fin 2 → ℝ) → ℝ} {bound : (Fin 2 → ℝ) → ℝ} {t₀ ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (fun q ↦ P s q * log (P s q)) μ)
    (hint : Integrable (fun q ↦ P t₀ q * log (P t₀ q)) μ)
    (hmeas' : AEStronglyMeasurable (fun q ↦ P' t₀ q * (log (P t₀ q) + 1)) μ)
    (h_ne : ∀ᵐ q ∂μ, ∀ s ∈ Metric.ball t₀ ε, P s q ≠ 0)
    (h_diff : ∀ᵐ q ∂μ, ∀ s ∈ Metric.ball t₀ ε, HasDerivAt (fun r ↦ P r q) (P' s q) s)
    (h_bound : ∀ᵐ q ∂μ, ∀ s ∈ Metric.ball t₀ ε, ‖P' s q * (log (P s q) + 1)‖ ≤ bound q)
    (h_bound_int : Integrable bound μ)
    (hpde : ∀ᵐ q ∂μ, P' t₀ q =
      -divergence (fun y ↦ P t₀ y • fokkerPlanckVelocity u D0 D1 (P t₀) y) q)
    (hu : ∀ᵐ q ∂μ, DifferentiableAt ℝ u q)
    (hP_diff : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ (P t₀) y)
    (hP_ne : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, P t₀ y ≠ 0)
    (hPd0 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 0 (P t₀)) q)
    (hPd1 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 1 (P t₀)) q)
    (hσ_int : Integrable
      (fun q ↦ P t₀ q * divergence (fokkerPlanckVelocity u D0 D1 (P t₀)) q) μ)
    (hL_int : Integrable (fun q ↦ divergence
      (fun y ↦ (P t₀ y * log (P t₀ y)) • fokkerPlanckVelocity u D0 D1 (P t₀) y) q) μ) :
    HasDerivAt (fun s ↦ densityDiffEntropy μ (P s))
      (fokkerPlanckEntropyProduction μ u D0 D1 (P t₀) -
        fokkerPlanckBoundaryFlux μ u D0 D1 (P t₀)) t₀ := by
  have hd := hasDerivAt_densityDiffEntropy_eq_integral hε hmeas hint hmeas' h_ne h_diff
    h_bound h_bound_int
  have hval : -∫ q, P' t₀ q * (log (P t₀ q) + 1) ∂μ =
      fokkerPlanckEntropyProduction μ u D0 D1 (P t₀) -
        fokkerPlanckBoundaryFlux μ u D0 D1 (P t₀) := by
    rw [← integral_neg]
    have hcongr : (fun q ↦ -(P' t₀ q * (log (P t₀ q) + 1))) =ᵐ[μ]
        fun q ↦ -((-divergence (fun y ↦ P t₀ y • fokkerPlanckVelocity u D0 D1 (P t₀) y) q) *
          (log (P t₀ q) + 1)) := hpde.mono fun _ hq ↦ by dsimp only; rw [hq]
    rw [integral_congr_ae hcongr]
    exact integral_fokkerPlanck_entropy_rate_eq_sub hu hP_diff hP_ne hPd0 hPd1 hσ_int hL_int
  rwa [hval] at hd

/-- Time-derivative entropy balance under the operator-form Fokker–Planck PDE at `t₀`. -/
theorem hasDerivAt_densityDiffEntropy_fokkerPlanckOperator {μ : Measure (Fin 2 → ℝ)}
    {u : (Fin 2 → ℝ) → Fin 2 → ℝ} {D0 D1 : ℝ}
    {P P' : ℝ → (Fin 2 → ℝ) → ℝ} {bound : (Fin 2 → ℝ) → ℝ} {t₀ ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (fun q ↦ P s q * log (P s q)) μ)
    (hint : Integrable (fun q ↦ P t₀ q * log (P t₀ q)) μ)
    (hmeas' : AEStronglyMeasurable (fun q ↦ P' t₀ q * (log (P t₀ q) + 1)) μ)
    (h_ne : ∀ᵐ q ∂μ, ∀ s ∈ Metric.ball t₀ ε, P s q ≠ 0)
    (h_diff : ∀ᵐ q ∂μ, ∀ s ∈ Metric.ball t₀ ε, HasDerivAt (fun r ↦ P r q) (P' s q) s)
    (h_bound : ∀ᵐ q ∂μ, ∀ s ∈ Metric.ball t₀ ε, ‖P' s q * (log (P s q) + 1)‖ ≤ bound q)
    (h_bound_int : Integrable bound μ)
    (hpde : ∀ᵐ q ∂μ, P' t₀ q = fokkerPlanckOperator u D0 D1 (P t₀) q)
    (hu : ∀ᵐ q ∂μ, DifferentiableAt ℝ u q)
    (hP_diff : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ (P t₀) y)
    (hP_ne : ∀ᵐ q ∂μ, ∀ᶠ y in 𝓝 q, P t₀ y ≠ 0)
    (hPd0 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 0 (P t₀)) q)
    (hPd1 : ∀ᵐ q ∂μ, DifferentiableAt ℝ (partialDeriv 1 (P t₀)) q)
    (hσ_int : Integrable
      (fun q ↦ P t₀ q * divergence (fokkerPlanckVelocity u D0 D1 (P t₀)) q) μ)
    (hL_int : Integrable (fun q ↦ divergence
      (fun y ↦ (P t₀ y * log (P t₀ y)) • fokkerPlanckVelocity u D0 D1 (P t₀) y) q) μ) :
    HasDerivAt (fun s ↦ densityDiffEntropy μ (P s))
      (fokkerPlanckEntropyProduction μ u D0 D1 (P t₀) -
        fokkerPlanckBoundaryFlux μ u D0 D1 (P t₀)) t₀ := by
  have hpde_div : ∀ᵐ q ∂μ, P' t₀ q =
      -divergence (fun y ↦ P t₀ y • fokkerPlanckVelocity u D0 D1 (P t₀) y) q := by
    filter_upwards [hpde, hu, hP_diff, hP_ne, hPd0, hPd1] with q hq huq hPd hPn h0 h1
    rw [hq, neg_divergence_fokkerPlanckVelocity_mul_eq hPd hPn huq h0 h1]
  exact hasDerivAt_densityDiffEntropy_fokkerPlanck hε hmeas hint hmeas' h_ne h_diff h_bound
    h_bound_int hpde_div hu hP_diff hP_ne hPd0 hPd1 hσ_int hL_int
end TimeDerivative

/-! ### 6. Concrete 2D Gaussian witness and non-vacuity -/

section GaussianWitness

/-- Standard unnormalized 2D Gaussian density $P(q) = \exp(-(q_0^2 + q_1^2)/2)$. -/
noncomputable def gaussianDensity2D (q : Fin 2 → ℝ) : ℝ := exp (-(q 0 ^ 2 + q 1 ^ 2) / 2)

/-- Definitional unfolding of `gaussianDensity2D`. -/
theorem gaussianDensity2D_def (q : Fin 2 → ℝ) :
    gaussianDensity2D q = exp (-(q 0 ^ 2 + q 1 ^ 2) / 2) := by rfl

/-- `gaussianDensity2D` is strictly positive everywhere on `Fin 2 → ℝ`. -/
theorem gaussianDensity2D_pos (q : Fin 2 → ℝ) : 0 < gaussianDensity2D q := exp_pos _

@[simp, grind =] theorem log_gaussianDensity2D (q : Fin 2 → ℝ) :
    log (gaussianDensity2D q) = -(q 0 ^ 2 + q 1 ^ 2) / 2 := log_exp _

/-- `gaussianDensity2D` is `C^2` on `Fin 2 → ℝ`. -/
theorem contDiff_gaussianDensity2D : ContDiff ℝ 2 gaussianDensity2D :=
  ((((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)).neg.div_const 2).exp

private lemma partialDeriv_neg_half_norm_sq (i : Fin 2) (q : Fin 2 → ℝ) :
    partialDeriv i (fun y : Fin 2 → ℝ ↦ -(y 0 ^ 2 + y 1 ^ 2) / 2) q = -q i := by
  have h0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) q :=
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) q).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) q :=
    (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) q).differentiableAt
  have hfun : (fun y : Fin 2 → ℝ ↦ -(y 0 ^ 2 + y 1 ^ 2) / 2) =
      fun y ↦ (-1 / 2 : ℝ) * (y 0 * y 0 + y 1 * y 1) := funext fun _ ↦ by ring
  rw [hfun, Dynamics.partialDeriv_const_mul,
    Dynamics.partialDeriv_add i (h0.fun_mul h0) (h1.fun_mul h1),
    Dynamics.partialDeriv_mul i h0 h0, Dynamics.partialDeriv_mul i h1 h1]
  match i with
  | 0 =>
    rw [Dynamics.partialDeriv_coord_self 0 q,
      Dynamics.partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1) q]; ring
  | 1 =>
    rw [Dynamics.partialDeriv_coord_self 1 q,
      Dynamics.partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0) q]; ring

/-- First partial derivative $\partial_i P(q) = -q_i P(q)$ of `gaussianDensity2D`. -/
theorem partialDeriv_gaussianDensity2D (i : Fin 2) (q : Fin 2 → ℝ) :
    partialDeriv i gaussianDensity2D q = -q i * gaussianDensity2D q := by
  have hP := contDiff_gaussianDensity2D.differentiable (by norm_num) q
  have hlog : (fun y ↦ log (gaussianDensity2D y)) = fun y ↦ -(y 0 ^ 2 + y 1 ^ 2) / 2 :=
    funext log_gaussianDensity2D
  rw [← mul_partialDeriv_log_eq i hP (gaussianDensity2D_pos q).ne', hlog,
    partialDeriv_neg_half_norm_sq]; ring

/-- Second logarithmic partial derivative $\partial_i^2 (\log P)(q) = -1$ of
`gaussianDensity2D`. -/
theorem partialDeriv_second_log_gaussianDensity2D (i : Fin 2) (q : Fin 2 → ℝ) :
    partialDeriv i (partialDeriv i (fun y ↦ log (gaussianDensity2D y))) q = -1 := by
  have hlog : (fun y ↦ log (gaussianDensity2D y)) = fun y ↦ -(y 0 ^ 2 + y 1 ^ 2) / 2 :=
    funext log_gaussianDensity2D
  have h1 : partialDeriv i (fun y : Fin 2 → ℝ ↦ -(y 0 ^ 2 + y 1 ^ 2) / 2) = fun y ↦ -y i :=
    funext (partialDeriv_neg_half_norm_sq i)
  rw [hlog, h1, Dynamics.partialDeriv_neg, Dynamics.partialDeriv_coord_self]

/-- For `gaussianDensity2D` under any `C^2` canonical Hamiltonian drift, the Fokker–Planck velocity
has constant divergence $(D_0 + D_1) / 2$ everywhere on `Fin 2 → ℝ`. -/
theorem divergence_fokkerPlanckVelocity_gaussianDensity2D {H : (Fin 2 → ℝ) → ℝ}
    (hH : ContDiff ℝ 2 H) (D0 D1 : ℝ) (q : Fin 2 → ℝ) :
    divergence (fokkerPlanckVelocity (canonicalHamiltonianDrift H) D0 D1 gaussianDensity2D) q =
      (1 / 2 : ℝ) * (D0 + D1) := by
  rw [divergence_fokkerPlanckVelocity_canonicalHamiltonianDrift (hH.contDiffAt (x := q))
      (Eventually.of_forall fun y ↦ contDiff_gaussianDensity2D.differentiable (by norm_num) y)
      (Eventually.of_forall fun y ↦ (gaussianDensity2D_pos y).ne')
      (Dynamics.differentiableAt_partialDeriv contDiff_gaussianDensity2D.contDiffAt 0)
      (Dynamics.differentiableAt_partialDeriv contDiff_gaussianDensity2D.contDiffAt 1),
    partialDeriv_second_log_gaussianDensity2D 0,
    partialDeriv_second_log_gaussianDensity2D 1]; ring

/-- For any measure `μ` and `C^2` Hamiltonian `H`, the entropy production rate of
`gaussianDensity2D` equals $\frac{1}{2}(D_0 + D_1) \int P\, d\mu$. -/
theorem fokkerPlanckEntropyProduction_gaussianDensity2D (μ : Measure (Fin 2 → ℝ))
    {H : (Fin 2 → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) (D0 D1 : ℝ) :
    fokkerPlanckEntropyProduction μ (canonicalHamiltonianDrift H) D0 D1 gaussianDensity2D =
      (1 / 2 : ℝ) * (D0 + D1) * ∫ q, gaussianDensity2D q ∂μ := by
  rw [fokkerPlanckEntropyProduction_def, ensembleAvg_def]
  have hfun : (fun q ↦ gaussianDensity2D q * divergence
        (fokkerPlanckVelocity (canonicalHamiltonianDrift H) D0 D1 gaussianDensity2D) q) =
      fun q ↦ gaussianDensity2D q * ((1 / 2 : ℝ) * (D0 + D1)) :=
    funext fun q ↦ by rw [divergence_fokkerPlanckVelocity_gaussianDensity2D hH D0 D1 q]
  rw [hfun, integral_mul_const, mul_comm]

private lemma volume_unitBox12 :
    (volume : Measure (Fin 2 → ℝ)) (Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2)) = 1 := by
  rw [Real.volume_Icc_pi, Fin.prod_univ_two]; norm_num

private lemma integral_ge_on_unitBox12 {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) {c : ℝ}
    (hc : ∀ q ∈ Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2), c ≤ f q) :
    c ≤ ∫ q, f q ∂volume.restrict (Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2)) := by
  let S : Set (Fin 2 → ℝ) := Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2)
  have hcomp : IsCompact S := by
    have hS : S = Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (1 : ℝ) 2 := by
      ext q; simp [S, Pi.le_def]
    rw [hS]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp [S, volume_unitBox12]⟩
  have hreal : (volume.restrict S).real Set.univ = 1 := by
    rw [Measure.real, Measure.restrict_apply_univ, volume_unitBox12]; simp
  calc c = ∫ _ : Fin 2 → ℝ, c ∂volume.restrict S := by
        rw [integral_const, smul_eq_mul, hreal, one_mul]
    _ ≤ ∫ q, f q ∂volume.restrict S := by
        refine integral_mono_ae (integrable_const _) (hf.continuousOn.integrableOn_compact hcomp) ?_
        change ∀ᵐ q ∂volume.restrict S, c ≤ f q
        rw [ae_restrict_iff' measurableSet_Icc]; exact ae_of_all _ hc

private lemma exp_neg_four_le_gaussianDensity2D {q : Fin 2 → ℝ}
    (hq : q ∈ Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2)) :
    exp (-4) ≤ gaussianDensity2D q := by
  rw [gaussianDensity2D_def]
  exact exp_le_exp.mpr (by nlinarith [hq.1 0, hq.2 0, hq.1 1, hq.2 1])

/-- Strict positivity of `fokkerPlanckFisherProduction` for `gaussianDensity2D` on `[1, 2] × [1, 2]`
whenever `0 ≤ D0`, `0 ≤ D1`, and `0 < D0 + D1`. -/
theorem fokkerPlanckFisherProduction_gaussianDensity2D_pos {D0 D1 : ℝ}
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (hD : 0 < D0 + D1) :
    0 < fokkerPlanckFisherProduction
      (volume.restrict (Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2)))
      D0 D1 gaussianDensity2D := by
  have hrew : ∀ i : Fin 2,
      (fun q ↦ (partialDeriv i gaussianDensity2D q) ^ 2 / gaussianDensity2D q) =
        fun q ↦ q i ^ 2 * gaussianDensity2D q := fun i ↦ funext fun q ↦ by
    rw [partialDeriv_gaussianDensity2D i]
    have hp : gaussianDensity2D q ≠ 0 := (gaussianDensity2D_pos q).ne'
    field_simp [hp]
  have hlb : ∀ i : Fin 2, exp (-4) ≤ ∫ q, q i ^ 2 * gaussianDensity2D q
      ∂volume.restrict (Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2)) := fun i ↦ by
    have hcont : Continuous (fun q : Fin 2 → ℝ ↦ q i ^ 2 * gaussianDensity2D q) :=
      ((continuous_apply i).pow 2).mul contDiff_gaussianDensity2D.continuous
    exact integral_ge_on_unitBox12 hcont fun q hq ↦ by
      have hsq : 1 ≤ q i ^ 2 := by nlinarith [hq.1 i]
      nlinarith [exp_neg_four_le_gaussianDensity2D hq, (exp_pos (-4)).le]
  rw [fokkerPlanckFisherProduction_def, hrew 0, hrew 1]
  let μ : Measure (Fin 2 → ℝ) :=
    volume.restrict (Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2))
  have hmin : exp (-4) * ((1 / 2 : ℝ) * (D0 + D1)) ≤
      (1 / 2 : ℝ) * D0 * ∫ q, q 0 ^ 2 * gaussianDensity2D q ∂μ +
        (1 / 2 : ℝ) * D1 * ∫ q, q 1 ^ 2 * gaussianDensity2D q ∂μ := by
    nlinarith [hlb 0, hlb 1, hD0, hD1]
  exact lt_of_lt_of_le (mul_pos (exp_pos _) (mul_pos (by norm_num) hD)) hmin

/-- Strict positivity of `fokkerPlanckEntropyProduction` for `gaussianDensity2D` on
`[1, 2] × [1, 2]` under any `C^2` canonical Hamiltonian drift whenever `0 < D0 + D1`. -/
theorem fokkerPlanckEntropyProduction_gaussianDensity2D_pos {H : (Fin 2 → ℝ) → ℝ}
    (hH : ContDiff ℝ 2 H) {D0 D1 : ℝ} (hD : 0 < D0 + D1) :
    0 < fokkerPlanckEntropyProduction
      (volume.restrict (Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2)))
      (canonicalHamiltonianDrift H) D0 D1 gaussianDensity2D := by
  rw [fokkerPlanckEntropyProduction_gaussianDensity2D _ hH D0 D1]
  have hlb := integral_ge_on_unitBox12 contDiff_gaussianDensity2D.continuous
    fun _ hq ↦ exp_neg_four_le_gaussianDensity2D hq
  exact mul_pos (mul_pos (by norm_num) hD) (lt_of_lt_of_le (exp_pos _) hlb)

/-- Combined non-vacuity witness: on `μ = volume.restrict ([1, 2] × [1, 2])` with harmonic
oscillator Hamiltonian $H(q) = (q_0^2 + q_1^2)/2$, isotropic diffusion $D_0 = D_1 = 1$, and
`gaussianDensity2D`, the Hamiltonian drift has unit invariant density, and both
`fokkerPlanckEntropyProduction` and `fokkerPlanckFisherProduction` are strictly positive. -/
private theorem fokkerPlanck_gaussian_witness :
    let H : (Fin 2 → ℝ) → ℝ := fun q ↦ (q 0 ^ 2 + q 1 ^ 2) / 2
    let μ : Measure (Fin 2 → ℝ) :=
      volume.restrict (Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 2))
    IsInvariantMeasureDensity (canonicalHamiltonianDrift H) (fun _ ↦ 1) ∧
      0 < fokkerPlanckEntropyProduction μ (canonicalHamiltonianDrift H) 1 1 gaussianDensity2D ∧
      0 < fokkerPlanckFisherProduction μ 1 1 gaussianDensity2D := by
  intro H μ
  have hH : ContDiff ℝ 2 H :=
    (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)).div_const 2
  exact ⟨isInvariantMeasureDensity_one_canonicalHamiltonianDrift hH,
    fokkerPlanckEntropyProduction_gaussianDensity2D_pos hH (by norm_num),
    fokkerPlanckFisherProduction_gaussianDensity2D_pos (by norm_num) (by norm_num) (by norm_num)⟩
end GaussianWitness

end PaperLib.InformationTheory
