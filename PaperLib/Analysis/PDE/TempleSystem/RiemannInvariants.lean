module

public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic
public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Riemann Invariant Charts, Diagonalization, Affine Flux Equivalence, and the Leroux System

This module develops the coordinate-chart calculus of Riemann invariants for one-dimensional
conservation systems $\partial_t u + \partial_x f(u) = 0$ on $\mathbb{R}^n$, establishing the
right-eigenpair identity for coordinate partial vectors, forward and two-way diagonalization to
decoupled characteristic transport $\partial_t z_k + \lambda_k(z)\,\partial_x z_k = 0$, $2 \times 2$
strict hyperbolicity from coordinate-frame invertibility, invariance of both classical and
distributional weak conservation laws under invertible affine state-and-flux transformations, and
the polynomial Riemann invariant structure of the $2 \times 2$ Leroux system
$f_{\mathrm{L}}(\rho, v) = (\rho v, \rho + v^2)$.

## Main declarations

- **Diagonal transport and Riemann invariant charts**:
  `IsDiagonalTransportSolution`, `isDiagonalTransportSolution_iff_quasilinear`,
  `chartCoordPartial`, `chartDualLeftFrame`, `IsRiemannChart`,
  `IsRiemannChart.isRightEigenpair`,
  `IsRiemannChart.satisfiesFluxConservationSystem_of_diagonalTransport`,
  `IsRiemannChart.satisfiesFluxConservationSystem_iff_diagonalTransport`,
  `IsRiemannChart.isLeftEigenpair_chartDualLeftFrame`,
  `IsRiemannChart.isStrictlyHyperbolicAt`,
  `IsRiemannChart.isStrictlyHyperbolicAt_two`.
- **Invertible affine state-and-flux equivalences**:
  `IsAffineFluxEquiv`, `IsAffineFluxEquiv.symm`,
  `IsAffineFluxEquiv.satisfiesFluxConservationSystem_iff`,
  `IsAffineFluxEquiv.isWeakConservationSolutionOn_iff`,
  `IsAffineFluxEquiv.isWeakConservationSolutionOn_conj_iff`.
- **Leroux $2 \times 2$ conservation flux and witnesses**:
  `lerouxFlux`, `contDiff_lerouxFlux`, `differentiable_lerouxFlux`,
  `jacobianMatrix_lerouxFlux_zero_zero`, `jacobianMatrix_lerouxFlux_zero_one`,
  `jacobianMatrix_lerouxFlux_one_zero`, `jacobianMatrix_lerouxFlux_one_one`,
  `lerouxChart`, `lerouxCharSpeed`, `isRiemannChart_lerouxFlux`,
  `isStrictlyHyperbolicAt_lerouxFlux`, `exists_isDiagonalTransportSolution`,
  `exists_not_isDiagonalTransportSolution`, `exists_isRiemannChart`, `exists_not_isRiemannChart`,
  `exists_isAffineFluxEquiv_lerouxFlux`, `exists_not_isAffineFluxEquiv`.
-/

public section

open Set Filter Topology MeasureTheory PaperLib.Analysis.PDE.HyperbolicGTV
open scoped ContDiff

namespace ConservationLaw

/-! ### Section 1: Diagonal Transport Systems and Riemann Invariant Charts -/

section RiemannCharts

variable {n : ℕ}

/-- Classical solution predicate for the decoupled $n$-component diagonal transport system
$\partial_t z_k + \lambda_k(z)\,\partial_x z_k = 0$ on $\Omega \subseteq \mathbb{R}^2$, pairing
coordinatewise `DifferentiableAt` in time and space with the scalar transport identity at every
point of $\Omega$. -/
def IsDiagonalTransportSolution (lam : (Fin n → ℝ) → Fin n → ℝ)
    (z : ℝ → ℝ → Fin n → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, ∀ k : Fin n,
    DifferentiableAt ℝ (fun t ↦ z t p.2 k) p.1 ∧
    DifferentiableAt ℝ (fun x ↦ z p.1 x k) p.2 ∧
    deriv (fun t ↦ z t p.2 k) p.1 + lam (z p.1 p.2) k * deriv (fun x ↦ z p.1 x k) p.2 = 0

lemma isDiagonalTransportSolution_def (lam : (Fin n → ℝ) → Fin n → ℝ)
    (z : ℝ → ℝ → Fin n → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsDiagonalTransportSolution lam z Ω ↔ ∀ p ∈ Ω, ∀ k : Fin n,
      DifferentiableAt ℝ (fun t ↦ z t p.2 k) p.1 ∧ DifferentiableAt ℝ (fun x ↦ z p.1 x k) p.2 ∧
      deriv (fun t ↦ z t p.2 k) p.1 + lam (z p.1 p.2) k * deriv (fun x ↦ z p.1 x k) p.2 = 0 :=
  by rfl

@[simp, grind =] lemma isDiagonalTransportSolution_iff {lam : (Fin n → ℝ) → Fin n → ℝ}
    {z : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsDiagonalTransportSolution lam z Ω ↔ ∀ p ∈ Ω, ∀ k : Fin n,
      DifferentiableAt ℝ (fun t ↦ z t p.2 k) p.1 ∧ DifferentiableAt ℝ (fun x ↦ z p.1 x k) p.2 ∧
      deriv (fun t ↦ z t p.2 k) p.1 + lam (z p.1 p.2) k * deriv (fun x ↦ z p.1 x k) p.2 = 0 :=
  by rfl

/-- Temporal coordinate differentiability extracted from `IsDiagonalTransportSolution`. -/
lemma IsDiagonalTransportSolution.differentiableAt_time {lam : (Fin n → ℝ) → Fin n → ℝ}
    {z : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsDiagonalTransportSolution lam z Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (k : Fin n) :
    DifferentiableAt ℝ (fun t ↦ z t p.2 k) p.1 := (h p hp k).1

/-- Spatial coordinate differentiability extracted from `IsDiagonalTransportSolution`. -/
lemma IsDiagonalTransportSolution.differentiableAt_space {lam : (Fin n → ℝ) → Fin n → ℝ}
    {z : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsDiagonalTransportSolution lam z Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (k : Fin n) :
    DifferentiableAt ℝ (fun x ↦ z p.1 x k) p.2 := (h p hp k).2.1

/-- Pointwise transport equation $\partial_t z_k + \lambda_k(z)\,\partial_x z_k = 0$ extracted from
`IsDiagonalTransportSolution`. -/
lemma IsDiagonalTransportSolution.transport_eq {lam : (Fin n → ℝ) → Fin n → ℝ}
    {z : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsDiagonalTransportSolution lam z Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (k : Fin n) :
    deriv (fun t ↦ z t p.2 k) p.1 + lam (z p.1 p.2) k * deriv (fun x ↦ z p.1 x k) p.2 = 0 :=
  (h p hp k).2.2

/-- `IsDiagonalTransportSolution` coincides with `SatisfiesQuasilinearSystem` for the diagonal
matrix field $w \mapsto \mathrm{diag}(\lambda(w))$. -/
theorem isDiagonalTransportSolution_iff_quasilinear {lam : (Fin n → ℝ) → Fin n → ℝ}
    {z : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsDiagonalTransportSolution lam z Ω ↔
      SatisfiesQuasilinearSystem (fun w ↦ Matrix.diagonal (lam w)) z Ω := by
  rw [isDiagonalTransportSolution_iff, satisfiesQuasilinearSystem_iff]
  simp [Matrix.mulVec_diagonal]

/-- The $k$-th coordinate partial derivative vector $\partial_{w_k} \Phi(w) \in \mathbb{R}^n$ of a
state-space chart $\Phi : \mathbb{R}^n \to \mathbb{R}^n$, defined componentwise along the affine
coordinate line $s \mapsto \mathrm{update}(w, k, s)$ at $s = w_k$. -/
noncomputable def chartCoordPartial (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (w : Fin n → ℝ) (k : Fin n) : Fin n → ℝ :=
  fun i ↦ deriv (fun s ↦ Φ (Function.update w k s) i) (w k)

lemma chartCoordPartial_def (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (w : Fin n → ℝ) (k : Fin n) :
    chartCoordPartial Φ w k = fun i ↦ deriv (fun s ↦ Φ (Function.update w k s) i) (w k) := by rfl

@[simp, grind =] lemma chartCoordPartial_apply (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (w : Fin n → ℝ) (k i : Fin n) :
    chartCoordPartial Φ w k i = deriv (fun s ↦ Φ (Function.update w k s) i) (w k) := by rfl

/-- Normalized dual left eigenframe at $w \in \mathbb{R}^n$ associated with a chart $\Phi$, given
by the rows of the inverse column-partial matrix
`(Matrix.of fun i k ↦ chartCoordPartial Φ w k i)⁻¹`. -/
noncomputable def chartDualLeftFrame (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (w : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun k j ↦ (Matrix.of fun i m ↦ chartCoordPartial Φ w m i)⁻¹ k j

lemma chartDualLeftFrame_def (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (w : Fin n → ℝ) :
    chartDualLeftFrame Φ w = fun k j ↦ (Matrix.of fun i m ↦ chartCoordPartial Φ w m i)⁻¹ k j :=
  by rfl

@[simp, grind =] lemma chartDualLeftFrame_apply (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (w : Fin n → ℝ) (k j : Fin n) :
    chartDualLeftFrame Φ w k j = (Matrix.of fun i m ↦ chartCoordPartial Φ w m i)⁻¹ k j := by rfl

private lemma hasDerivAt_update (w : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun s ↦ Function.update w k s) (Pi.single k (1 : ℝ)) (w k) := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hjk : j = k
  · subst hjk
    have hid : (fun s : ℝ ↦ Function.update w j s j) = fun s ↦ s :=
      funext fun s ↦ Function.update_self j s w
    rw [hid, Pi.single_eq_same]
    exact hasDerivAt_id' (w j)
  · have hconst : (fun s : ℝ ↦ Function.update w k s j) = fun _ ↦ w j :=
      funext fun s ↦ Function.update_of_ne hjk s w
    rw [hconst, Pi.single_eq_of_ne hjk]
    exact hasDerivAt_const (w k) (w j)

private lemma differentiableAt_proj_comp {g : (Fin n → ℝ) → (Fin n → ℝ)} {u : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g u) (i : Fin n) :
    DifferentiableAt ℝ (fun v ↦ g v i) u := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.proj (R := ℝ) i).differentiableAt.comp u hg

/-- When $\Phi$ is Fréchet differentiable at $w$, the $i$-th component of `chartCoordPartial Φ w k`
equals the $(i, k)$ entry of `jacobianMatrix Φ w`. -/
lemma chartCoordPartial_eq_jacobianMatrix {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {w : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ w) (k i : Fin n) :
    chartCoordPartial Φ w k i = jacobianMatrix Φ w i k := by
  have hΦi : HasFDerivAt (fun v ↦ Φ v i) (fderiv ℝ (fun v ↦ Φ v i) w)
      (Function.update w k (w k)) := by
    simpa [Function.update_eq_self] using (differentiableAt_proj_comp hΦ i).hasFDerivAt
  rw [chartCoordPartial_apply, jacobianMatrix_apply]
  exact (hΦi.comp_hasDerivAt (w k) (hasDerivAt_update w k)).deriv

/-- When $\Phi$ is Fréchet differentiable at $w$, the column-partial matrix of `chartCoordPartial`
coincides with `jacobianMatrix Φ w`. -/
lemma matrix_chartCoordPartial_eq_jacobianMatrix {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {w : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ w) :
    (Matrix.of fun i k ↦ chartCoordPartial Φ w k i) = jacobianMatrix Φ w := by
  ext i k
  exact chartCoordPartial_eq_jacobianMatrix hΦ k i

private lemma hasDerivAt_chart_update {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {w : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ w) (k : Fin n) :
    HasDerivAt (fun s ↦ Φ (Function.update w k s)) (chartCoordPartial Φ w k) (w k) := by
  rw [hasDerivAt_pi]
  intro i
  have hΦi : HasFDerivAt (fun v ↦ Φ v i) (fderiv ℝ (fun v ↦ Φ v i) w)
      (Function.update w k (w k)) := by
    simpa [Function.update_eq_self] using (differentiableAt_proj_comp hΦ i).hasFDerivAt
  rw [chartCoordPartial_eq_jacobianMatrix hΦ k i, jacobianMatrix_apply]
  exact hΦi.comp_hasDerivAt (w k) (hasDerivAt_update w k)

/-- Riemann invariant chart predicate on a coordinate domain $U_w \subseteq \mathbb{R}^n$: at every
$w \in U_w$, $\Phi$ is Fréchet differentiable at $w$, $f$ is Fréchet differentiable at $\Phi(w)$,
and $\partial_{w_k}(f \circ \Phi)(w) = \lambda_k(w)\,\partial_{w_k}\Phi(w)$ holds componentwise for
every coordinate family $k$. -/
def IsRiemannChart (f Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (lam : (Fin n → ℝ) → Fin n → ℝ) (Uw : Set (Fin n → ℝ)) : Prop :=
  ∀ w ∈ Uw, DifferentiableAt ℝ Φ w ∧ DifferentiableAt ℝ f (Φ w) ∧
    ∀ k : Fin n, ∀ i : Fin n,
      deriv (fun s ↦ f (Φ (Function.update w k s)) i) (w k) =
        lam w k * chartCoordPartial Φ w k i

lemma isRiemannChart_def (f Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (lam : (Fin n → ℝ) → Fin n → ℝ) (Uw : Set (Fin n → ℝ)) :
    IsRiemannChart f Φ lam Uw ↔ ∀ w ∈ Uw, DifferentiableAt ℝ Φ w ∧ DifferentiableAt ℝ f (Φ w) ∧
      ∀ k i : Fin n, deriv (fun s ↦ f (Φ (Function.update w k s)) i) (w k) =
        lam w k * chartCoordPartial Φ w k i := by rfl

@[simp, grind =] lemma isRiemannChart_iff {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw : Set (Fin n → ℝ)} :
    IsRiemannChart f Φ lam Uw ↔ ∀ w ∈ Uw, DifferentiableAt ℝ Φ w ∧ DifferentiableAt ℝ f (Φ w) ∧
      ∀ k i : Fin n, deriv (fun s ↦ f (Φ (Function.update w k s)) i) (w k) =
        lam w k * chartCoordPartial Φ w k i := by rfl

/-- Chart differentiability at $w \in U_w$ extracted from `IsRiemannChart`. -/
lemma IsRiemannChart.differentiableAt_chart {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw : Set (Fin n → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) {w : Fin n → ℝ} (hw : w ∈ Uw) :
    DifferentiableAt ℝ Φ w := (h w hw).1

/-- Flux differentiability at $\Phi(w)$ ($w \in U_w$) extracted from `IsRiemannChart`. -/
lemma IsRiemannChart.differentiableAt_flux {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw : Set (Fin n → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) {w : Fin n → ℝ} (hw : w ∈ Uw) :
    DifferentiableAt ℝ f (Φ w) := (h w hw).2.1

/-- Coordinate-line characteristic identity $\partial_{w_k}(f \circ \Phi)_i(w) =
\lambda_k(w)\,(\partial_{w_k}\Phi(w))_i$ extracted from `IsRiemannChart`. -/
lemma IsRiemannChart.deriv_flux_comp_eq {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw : Set (Fin n → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) {w : Fin n → ℝ} (hw : w ∈ Uw) (k i : Fin n) :
    deriv (fun s ↦ f (Φ (Function.update w k s)) i) (w k) =
      lam w k * chartCoordPartial Φ w k i := (h w hw).2.2 k i

/-- Subset monotonicity of `IsRiemannChart` with respect to the coordinate domain $U_w$. -/
lemma IsRiemannChart.mono {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw Uw' : Set (Fin n → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) (hsub : Uw' ⊆ Uw) :
    IsRiemannChart f Φ lam Uw' :=
  fun w hw ↦ h w (hsub hw)

private lemma IsRiemannChart.jacobianMatrix_mulVec_chartCoordPartial
    {f Φ : (Fin n → ℝ) → (Fin n → ℝ)} {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw : Set (Fin n → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) {w : Fin n → ℝ} (hw : w ∈ Uw) (k : Fin n) :
    (jacobianMatrix f (Φ w)).mulVec (chartCoordPartial Φ w k) =
      lam w k • chartCoordPartial Φ w k := by
  ext i
  have hfi : HasFDerivAt (fun u ↦ f u i) (fderiv ℝ (fun u ↦ f u i) (Φ w))
      (Φ (Function.update w k (w k))) := by
    simpa [Function.update_eq_self] using
      (differentiableAt_proj_comp (h.differentiableAt_flux hw) i).hasFDerivAt
  have hd : HasDerivAt (fun s ↦ f (Φ (Function.update w k s)) i)
      ((jacobianMatrix f (Φ w)).mulVec (chartCoordPartial Φ w k) i) (w k) := by
    rw [jacobianMatrix_mulVec_eq_fderiv]
    exact hfi.comp_hasDerivAt (w k) (hasDerivAt_chart_update (h.differentiableAt_chart hw) k)
  rw [← hd.deriv, h.deriv_flux_comp_eq hw k i, Pi.smul_apply, smul_eq_mul]

/-- Every non-zero coordinate partial vector $\partial_{w_k}\Phi(w) \neq 0$ of a Riemann invariant
chart at $w \in U_w$ forms a right eigenpair with speed $\lambda_k(w)$ for the flux Jacobian
$Df(\Phi(w))$. -/
theorem IsRiemannChart.isRightEigenpair {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw : Set (Fin n → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) {w : Fin n → ℝ} (hw : w ∈ Uw) (k : Fin n)
    (hne : chartCoordPartial Φ w k ≠ 0) :
    IsRightEigenpair (jacobianMatrix f (Φ w)) (lam w k) (chartCoordPartial Φ w k) :=
  isRightEigenpair_iff.mpr ⟨hne, h.jacobianMatrix_mulVec_chartCoordPartial hw k⟩

private lemma jacobianMatrix_mul_chartMatrix {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw : Set (Fin n → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) {w : Fin n → ℝ} (hw : w ∈ Uw) :
    jacobianMatrix f (Φ w) * (Matrix.of fun i k ↦ chartCoordPartial Φ w k i) =
      (Matrix.of fun i k ↦ chartCoordPartial Φ w k i) * Matrix.diagonal (lam w) := by
  ext i k
  have hr := congrFun (h.jacobianMatrix_mulVec_chartCoordPartial hw k) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hr

private lemma hasDerivAt_chart_comp_curve {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {γ : ℝ → Fin n → ℝ} {τ : ℝ} (hΦ : DifferentiableAt ℝ Φ (γ τ))
    (hγ : ∀ k : Fin n, DifferentiableAt ℝ (fun s ↦ γ s k) τ) :
    HasDerivAt (fun s ↦ Φ (γ s))
      ((Matrix.of fun i k ↦ chartCoordPartial Φ (γ τ) k i).mulVec
        (fun k ↦ deriv (fun s ↦ γ s k) τ)) τ := by
  rw [hasDerivAt_pi]
  intro i
  have hdγ : HasDerivAt γ (fun k ↦ deriv (fun s ↦ γ s k) τ) τ :=
    hasDerivAt_pi.mpr fun k ↦ (hγ k).hasDerivAt
  have hd := (differentiableAt_proj_comp hΦ i).hasFDerivAt.comp_hasDerivAt τ hdγ
  rwa [← jacobianMatrix_mulVec_eq_fderiv, ← matrix_chartCoordPartial_eq_jacobianMatrix hΦ] at hd

private lemma hasDerivAt_flux_chart_comp_curve {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw : Set (Fin n → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) {γ : ℝ → Fin n → ℝ} {τ : ℝ} (hw : γ τ ∈ Uw)
    (hγ : ∀ k : Fin n, DifferentiableAt ℝ (fun s ↦ γ s k) τ) (i : Fin n) :
    HasDerivAt (fun s ↦ f (Φ (γ s)) i)
      ((Matrix.of fun j k ↦ chartCoordPartial Φ (γ τ) k j).mulVec
        (fun k ↦ lam (γ τ) k * deriv (fun s ↦ γ s k) τ) i) τ := by
  have hdΦ := hasDerivAt_chart_comp_curve (h.differentiableAt_chart hw) hγ
  have hdf :=
    (differentiableAt_proj_comp (h.differentiableAt_flux hw) i).hasFDerivAt.comp_hasDerivAt τ hdΦ
  have hdiag_vec : (Matrix.diagonal (lam (γ τ))).mulVec (fun k ↦ deriv (fun s ↦ γ s k) τ) =
      fun k ↦ lam (γ τ) k * deriv (fun s ↦ γ s k) τ :=
    funext fun k ↦ Matrix.mulVec_diagonal _ _ k
  rw [← jacobianMatrix_mulVec_eq_fderiv, Matrix.mulVec_mulVec,
    jacobianMatrix_mul_chartMatrix h hw, ← Matrix.mulVec_mulVec, hdiag_vec,
    Function.comp_def] at hdf
  exact hdf

/-- Forward Riemann-invariant pushforward: if $z$ takes values in $U_w$ on $\Omega$ and solves the
diagonal transport system $\partial_t z_k + \lambda_k(z)\,\partial_x z_k = 0$ on $\Omega$, then
$(t, x) \mapsto \Phi(z(t, x))$ solves the classical flux conservation system
$\partial_t u + \partial_x f(u) = 0$ on $\Omega$ without requiring invertibility of $D\Phi$. -/
theorem IsRiemannChart.satisfiesFluxConservationSystem_of_diagonalTransport
    {f Φ : (Fin n → ℝ) → (Fin n → ℝ)} {lam : (Fin n → ℝ) → Fin n → ℝ}
    {Uw : Set (Fin n → ℝ)} (h : IsRiemannChart f Φ lam Uw)
    {z : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)}
    (hzUw : ∀ p ∈ Ω, z p.1 p.2 ∈ Uw)
    (hdiag : IsDiagonalTransportSolution lam z Ω) :
    SatisfiesFluxConservationSystem f (fun t x ↦ Φ (z t x)) Ω := by
  rw [satisfiesFluxConservationSystem_iff]
  intro p hp i
  have hw := hzUw p hp
  have hdt := (hasDerivAt_pi.mp (hasDerivAt_chart_comp_curve (γ := fun t ↦ z t p.2) (τ := p.1)
    (h.differentiableAt_chart hw) (fun k ↦ hdiag.differentiableAt_time hp k))) i
  have hdx := hasDerivAt_flux_chart_comp_curve (γ := fun x ↦ z p.1 x) (τ := p.2) h hw
    (fun k ↦ hdiag.differentiableAt_space hp k) i
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  let R := Matrix.of fun j k ↦ chartCoordPartial Φ (z p.1 p.2) k j
  have hadd : R.mulVec (fun k ↦ deriv (fun t ↦ z t p.2 k) p.1) i +
      R.mulVec (fun k ↦ lam (z p.1 p.2) k * deriv (fun x ↦ z p.1 x k) p.2) i =
      R.mulVec (fun k ↦ deriv (fun t ↦ z t p.2 k) p.1 +
        lam (z p.1 p.2) k * deriv (fun x ↦ z p.1 x k) p.2) i := by
    have hm := congrFun (Matrix.mulVec_add R
      (fun k ↦ deriv (fun t ↦ z t p.2 k) p.1)
      (fun k ↦ lam (z p.1 p.2) k * deriv (fun x ↦ z p.1 x k) p.2)) i
    exact hm.symm
  rw [hadd, show (fun k ↦ deriv (fun t ↦ z t p.2 k) p.1 +
      lam (z p.1 p.2) k * deriv (fun x ↦ z p.1 x k) p.2) = 0 from
      funext (hdiag.transport_eq hp), Matrix.mulVec_zero, Pi.zero_apply]

/-- Two-way diagonalization equivalence: when $z$ takes values in $U_w$ on $\Omega$, has temporal
and spatial coordinate derivatives on $\Omega$, and the column-partial matrix $R_\Phi(z(p))$ has
unit determinant at every $p \in \Omega$, the composite state field $(t, x) \mapsto \Phi(z(t, x))$
satisfies $\partial_t u + \partial_x f(u) = 0$ on $\Omega$ if and only if $z$ satisfies
$\partial_t z_k + \lambda_k(z)\,\partial_x z_k = 0$ on $\Omega$. -/
theorem IsRiemannChart.satisfiesFluxConservationSystem_iff_diagonalTransport
    {f Φ : (Fin n → ℝ) → (Fin n → ℝ)} {lam : (Fin n → ℝ) → Fin n → ℝ}
    {Uw : Set (Fin n → ℝ)} (h : IsRiemannChart f Φ lam Uw)
    {z : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)}
    (hzUw : ∀ p ∈ Ω, z p.1 p.2 ∈ Uw)
    (hzt : ∀ p ∈ Ω, ∀ k : Fin n, DifferentiableAt ℝ (fun t ↦ z t p.2 k) p.1)
    (hzx : ∀ p ∈ Ω, ∀ k : Fin n, DifferentiableAt ℝ (fun x ↦ z p.1 x k) p.2)
    (hdet : ∀ p ∈ Ω,
      IsUnit (Matrix.of fun i k ↦ chartCoordPartial Φ (z p.1 p.2) k i).det) :
    SatisfiesFluxConservationSystem f (fun t x ↦ Φ (z t x)) Ω ↔
      IsDiagonalTransportSolution lam z Ω := by
  refine ⟨fun hcons ↦ ?_, h.satisfiesFluxConservationSystem_of_diagonalTransport hzUw⟩
  rw [isDiagonalTransportSolution_iff]
  intro p hp k
  refine ⟨hzt p hp k, hzx p hp k, ?_⟩
  have hw := hzUw p hp
  let R := Matrix.of fun j m ↦ chartCoordPartial Φ (z p.1 p.2) m j
  let res : Fin n → ℝ := fun m ↦
    deriv (fun t ↦ z t p.2 m) p.1 + lam (z p.1 p.2) m * deriv (fun x ↦ z p.1 x m) p.2
  have hmul_zero : R.mulVec res = 0 := by
    ext i
    have hdt := (hasDerivAt_pi.mp (hasDerivAt_chart_comp_curve (γ := fun t ↦ z t p.2) (τ := p.1)
      (h.differentiableAt_chart hw) (hzt p hp))) i
    have hdx := hasDerivAt_flux_chart_comp_curve (γ := fun x ↦ z p.1 x) (τ := p.2) h hw
      (hzx p hp) i
    have heq := ((satisfiesFluxConservationSystem_iff.mp hcons) p hp i).2.2
    rw [hdt.deriv, hdx.deriv] at heq
    have hadd := congrFun (Matrix.mulVec_add R
      (fun m ↦ deriv (fun t ↦ z t p.2 m) p.1)
      (fun m ↦ lam (z p.1 p.2) m * deriv (fun x ↦ z p.1 x m) p.2)) i
    change R.mulVec res i = 0
    rw [show res = (fun m ↦ deriv (fun t ↦ z t p.2 m) p.1) +
      (fun m ↦ lam (z p.1 p.2) m * deriv (fun x ↦ z p.1 x m) p.2) from rfl, hadd, Pi.add_apply]
    exact heq
  have hres : res = 0 := by
    calc res = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec res := (Matrix.one_mulVec res).symm
      _ = (R⁻¹ * R).mulVec res := by rw [R.nonsing_inv_mul (hdet p hp)]
      _ = R⁻¹.mulVec (R.mulVec res) := (Matrix.mulVec_mulVec res R⁻¹ R).symm
      _ = 0 := by rw [hmul_zero, Matrix.mulVec_zero]
  exact congrFun hres k

/-- Biorthogonality $\langle l_{\Phi, k}(w), \partial_{w_j}\Phi(w) \rangle = \delta_{kj}$ between
`chartDualLeftFrame` and `chartCoordPartial` whenever $\det R_\Phi(w) \neq 0$. -/
theorem chartDualLeftFrame_dotProduct_chartCoordPartial {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {w : Fin n → ℝ} (hdet : (Matrix.of fun i k ↦ chartCoordPartial Φ w k i).det ≠ 0)
    (k j : Fin n) :
    chartDualLeftFrame Φ w k ⬝ᵥ chartCoordPartial Φ w j = if k = j then 1 else 0 := by
  let R := Matrix.of fun i m ↦ chartCoordPartial Φ w m i
  have hinv : R⁻¹ * R = 1 := R.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet)
  have hentry := congrFun (congrFun hinv k) j
  simpa [R, chartDualLeftFrame, dotProduct, Matrix.mul_apply, Matrix.one_apply] using hentry

/-- Every row of the inverse column-partial matrix `chartDualLeftFrame Φ w` is a left eigenvector of
$Df(\Phi(w))$ with eigenvalue $\lambda_k(w)$ whenever $w \in U_w$ and $\det R_\Phi(w) \neq 0$. -/
theorem IsRiemannChart.isLeftEigenpair_chartDualLeftFrame {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw : Set (Fin n → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) {w : Fin n → ℝ} (hw : w ∈ Uw)
    (hdet : (Matrix.of fun i k ↦ chartCoordPartial Φ w k i).det ≠ 0) (k : Fin n) :
    IsLeftEigenpair (jacobianMatrix f (Φ w)) (lam w k) (chartDualLeftFrame Φ w k) := by
  rw [isLeftEigenpair_iff]
  refine ⟨fun hk0 ↦ ?_, ?_⟩
  · have hdot := chartDualLeftFrame_dotProduct_chartCoordPartial hdet k k
    simp [hk0] at hdot
  let A := jacobianMatrix f (Φ w)
  let R := Matrix.of fun i m ↦ chartCoordPartial Φ w m i
  let D := Matrix.diagonal (lam w)
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr hdet
  have hAR : A * R = R * D := jacobianMatrix_mul_chartMatrix h hw
  have hLA : R⁻¹ * A = D * R⁻¹ := by
    calc R⁻¹ * A = R⁻¹ * (A * (R * R⁻¹)) := by rw [R.mul_nonsing_inv hu, Matrix.mul_one]
      _ = R⁻¹ * ((A * R) * R⁻¹) := by rw [Matrix.mul_assoc A R R⁻¹]
      _ = (R⁻¹ * R) * D * R⁻¹ := by rw [hAR]; simp [Matrix.mul_assoc]
      _ = D * R⁻¹ := by rw [R.nonsing_inv_mul hu, Matrix.one_mul]
  ext j
  have hentry := congrFun (congrFun hLA k) j
  simpa [A, R, D, chartDualLeftFrame, Matrix.vecMul, dotProduct, Matrix.mul_apply,
    Matrix.diagonal_apply] using hentry

/-- Strict hyperbolicity of $Df(\Phi(w))$ at $w \in U_w$ for any dimension $n$ when $\lambda(w)$ is
strictly increasing and $\det R_\Phi(w) \neq 0$. -/
theorem IsRiemannChart.isStrictlyHyperbolicAt {f Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Uw : Set (Fin n → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) {w : Fin n → ℝ} (hw : w ∈ Uw)
    (hmono : StrictMono (lam w))
    (hdet : (Matrix.of fun i k ↦ chartCoordPartial Φ w k i).det ≠ 0) :
    IsStrictlyHyperbolicAt (jacobianMatrix f (Φ w)) (lam w)
      (chartDualLeftFrame Φ w) (chartCoordPartial Φ w) := by
  rw [isStrictlyHyperbolicAt_iff]
  refine ⟨hmono, h.isLeftEigenpair_chartDualLeftFrame hw hdet, fun k ↦ ?_, fun i ↦ ?_⟩
  · refine h.isRightEigenpair hw k fun hk0 ↦ ?_
    have hdot := chartDualLeftFrame_dotProduct_chartCoordPartial hdet k k
    simp [hk0] at hdot
  · simpa using chartDualLeftFrame_dotProduct_chartCoordPartial hdet i i

/-- Pointwise $2 \times 2$ strict hyperbolicity of $Df(\Phi(w))$ from ordered Riemann speeds
$\lambda_0(w) < \lambda_1(w)$ and non-vanishing coordinate-chart Jacobian determinant
$\det R_\Phi(w) \neq 0$. -/
theorem IsRiemannChart.isStrictlyHyperbolicAt_two {f Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {lam : (Fin 2 → ℝ) → Fin 2 → ℝ} {Uw : Set (Fin 2 → ℝ)}
    (h : IsRiemannChart f Φ lam Uw) {w : Fin 2 → ℝ} (hw : w ∈ Uw)
    (hlt : lam w 0 < lam w 1)
    (hdet : (Matrix.of fun i k : Fin 2 ↦ chartCoordPartial Φ w k i).det ≠ 0) :
    IsStrictlyHyperbolicAt (jacobianMatrix f (Φ w)) (lam w)
      (chartDualLeftFrame Φ w) (chartCoordPartial Φ w) := by
  refine h.isStrictlyHyperbolicAt hw (fun i j hij ↦ ?_) hdet
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact hlt
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

end RiemannCharts

/-! ### Section 2: Invertible Affine State-and-Flux Equivalences -/

section AffineFluxEquiv

variable {n : ℕ}

/-- Invertible affine state-and-flux equivalence between conservation fluxes
$f, g : \mathbb{R}^n \to \mathbb{R}^n$: $\det B$ is a unit and $B f(u) = g(B u + c) + d$ holds for
every state $u \in \mathbb{R}^n$. -/
def IsAffineFluxEquiv (f g : (Fin n → ℝ) → (Fin n → ℝ))
    (B : Matrix (Fin n) (Fin n) ℝ) (c d : Fin n → ℝ) : Prop :=
  IsUnit B.det ∧ ∀ u : Fin n → ℝ, B.mulVec (f u) = g (B.mulVec u + c) + d

lemma isAffineFluxEquiv_def (f g : (Fin n → ℝ) → (Fin n → ℝ))
    (B : Matrix (Fin n) (Fin n) ℝ) (c d : Fin n → ℝ) :
    IsAffineFluxEquiv f g B c d ↔
      IsUnit B.det ∧ ∀ u : Fin n → ℝ, B.mulVec (f u) = g (B.mulVec u + c) + d := by rfl

@[simp, grind =]
lemma isAffineFluxEquiv_iff {f g : (Fin n → ℝ) → (Fin n → ℝ)}
    {B : Matrix (Fin n) (Fin n) ℝ} {c d : Fin n → ℝ} :
    IsAffineFluxEquiv f g B c d ↔
      IsUnit B.det ∧ ∀ u : Fin n → ℝ, B.mulVec (f u) = g (B.mulVec u + c) + d := by rfl

/-- Invertibility of $B$ (`IsUnit B.det`) extracted from `IsAffineFluxEquiv`. -/
lemma IsAffineFluxEquiv.isUnit_det {f g : (Fin n → ℝ) → (Fin n → ℝ)}
    {B : Matrix (Fin n) (Fin n) ℝ} {c d : Fin n → ℝ} (h : IsAffineFluxEquiv f g B c d) :
    IsUnit B.det := h.1

/-- Affine flux relation $B f(u) = g(B u + c) + d$ extracted from `IsAffineFluxEquiv`. -/
lemma IsAffineFluxEquiv.mulVec_flux_eq {f g : (Fin n → ℝ) → (Fin n → ℝ)}
    {B : Matrix (Fin n) (Fin n) ℝ} {c d : Fin n → ℝ} (h : IsAffineFluxEquiv f g B c d)
    (u : Fin n → ℝ) : B.mulVec (f u) = g (B.mulVec u + c) + d := h.2 u

/-- Rearranged flux evaluation $g(B u + c) = B f(u) - d$ under `IsAffineFluxEquiv`. -/
lemma IsAffineFluxEquiv.flux_apply_eq {f g : (Fin n → ℝ) → (Fin n → ℝ)}
    {B : Matrix (Fin n) (Fin n) ℝ} {c d : Fin n → ℝ} (h : IsAffineFluxEquiv f g B c d)
    (u : Fin n → ℝ) : g (B.mulVec u + c) = B.mulVec (f u) - d :=
  eq_sub_of_add_eq (h.mulVec_flux_eq u).symm

/-- Reflexivity of `IsAffineFluxEquiv` via $(I_n, 0, 0)$. -/
theorem IsAffineFluxEquiv.refl (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsAffineFluxEquiv f f 1 0 0 :=
  ⟨by simp, fun u ↦ by simp⟩

/-- Symmetry of `IsAffineFluxEquiv`: if $(B, c, d)$ transforms $f$ to $g$, then
$(B^{-1}, -B^{-1} c, -B^{-1} d)$ transforms $g$ back to $f$. -/
theorem IsAffineFluxEquiv.symm {f g : (Fin n → ℝ) → (Fin n → ℝ)}
    {B : Matrix (Fin n) (Fin n) ℝ} {c d : Fin n → ℝ} (h : IsAffineFluxEquiv f g B c d) :
    IsAffineFluxEquiv g f B⁻¹ (-B⁻¹.mulVec c) (-B⁻¹.mulVec d) := by
  have hBB : B * B⁻¹ = 1 := B.mul_nonsing_inv h.isUnit_det
  have hB'B : B⁻¹ * B = 1 := B.nonsing_inv_mul h.isUnit_det
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [isUnit_iff_ne_zero]
    intro h0
    have h1 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = (B * B⁻¹).det := by rw [hBB, Matrix.det_one]
        _ = B.det * B⁻¹.det := Matrix.det_mul B B⁻¹
        _ = 0 := by rw [h0, mul_zero]
    exact one_ne_zero h1
  · let u := B⁻¹.mulVec v + -B⁻¹.mulVec c
    have hBu : B.mulVec u + c = v := by
      calc B.mulVec (B⁻¹.mulVec v + -B⁻¹.mulVec c) + c
          = B.mulVec (B⁻¹.mulVec (v - c)) + c := by
              rw [← Matrix.mulVec_neg, ← Matrix.mulVec_add, ← sub_eq_add_neg]
        _ = (B * B⁻¹).mulVec (v - c) + c := by rw [Matrix.mulVec_mulVec]
        _ = v := by rw [hBB, Matrix.one_mulVec, sub_add_cancel]
    have hfu : f u = B⁻¹.mulVec (g v + d) := by
      calc f u = (B⁻¹ * B).mulVec (f u) := by rw [hB'B, Matrix.one_mulVec]
        _ = B⁻¹.mulVec (B.mulVec (f u)) := (Matrix.mulVec_mulVec (f u) B⁻¹ B).symm
        _ = B⁻¹.mulVec (g v + d) := by rw [h.mulVec_flux_eq u, hBu]
    rw [hfu, Matrix.mulVec_add]
    abel

private lemma IsAffineFluxEquiv.satisfiesFluxConservationSystem_fwd
    {f g : (Fin n → ℝ) → (Fin n → ℝ)} {B : Matrix (Fin n) (Fin n) ℝ} {c d : Fin n → ℝ}
    (h : IsAffineFluxEquiv f g B c d) {u : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)}
    (hu : SatisfiesFluxConservationSystem f u Ω) :
    SatisfiesFluxConservationSystem g (fun t x ↦ B.mulVec (u t x) + c) Ω := by
  rw [satisfiesFluxConservationSystem_iff] at hu ⊢
  intro p hp i
  have hdt : HasDerivAt (fun t ↦ (B.mulVec (u t p.2) + c) i)
      (∑ j : Fin n, B i j * deriv (fun t ↦ u t p.2 j) p.1) p.1 := by
    have hsum : HasDerivAt (fun t ↦ ∑ j : Fin n, B i j * u t p.2 j)
        (∑ j : Fin n, B i j * deriv (fun t ↦ u t p.2 j) p.1) p.1 :=
      HasDerivAt.fun_sum fun j _ ↦ ((hu p hp j).1.hasDerivAt.const_mul (B i j))
    simpa [Matrix.mulVec, dotProduct, Pi.add_apply] using hsum.add_const (c i)
  have hdx : HasDerivAt (fun x ↦ g (B.mulVec (u p.1 x) + c) i)
      (∑ j : Fin n, B i j * deriv (fun x ↦ f (u p.1 x) j) p.2) p.2 := by
    have hsum : HasDerivAt (fun x ↦ ∑ j : Fin n, B i j * f (u p.1 x) j)
        (∑ j : Fin n, B i j * deriv (fun x ↦ f (u p.1 x) j) p.2) p.2 :=
      HasDerivAt.fun_sum fun j _ ↦ ((hu p hp j).2.1.hasDerivAt.const_mul (B i j))
    have hsub := hsum.sub_const (d i)
    refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa [Matrix.mulVec, dotProduct, Pi.sub_apply] using congrFun (h.flux_apply_eq (u p.1 x)) i
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← mul_add, (hu p hp j).2.2, mul_zero]

/-- Exact equivalence of classical flux conservation solutions under an invertible affine
state-and-flux transformation $(B, c, d)$, proved directly by linearity without any auxiliary
differentiability assumptions on $f$ or $g$. -/
theorem IsAffineFluxEquiv.satisfiesFluxConservationSystem_iff
    {f g : (Fin n → ℝ) → (Fin n → ℝ)} {B : Matrix (Fin n) (Fin n) ℝ} {c d : Fin n → ℝ}
    (h : IsAffineFluxEquiv f g B c d) {u : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)} :
    SatisfiesFluxConservationSystem f u Ω ↔
      SatisfiesFluxConservationSystem g (fun t x ↦ B.mulVec (u t x) + c) Ω := by
  refine ⟨h.satisfiesFluxConservationSystem_fwd, fun hg ↦ ?_⟩
  have hback := h.symm.satisfiesFluxConservationSystem_fwd hg
  have hB'B : B⁻¹ * B = 1 := B.nonsing_inv_mul h.isUnit_det
  have hid : (fun t x ↦ B⁻¹.mulVec (B.mulVec (u t x) + c) + -B⁻¹.mulVec c) = u := by
    ext t x i
    have hv : B⁻¹.mulVec (B.mulVec (u t x) + c) + -B⁻¹.mulVec c = u t x := by
      rw [Matrix.mulVec_add, add_assoc, add_neg_cancel, add_zero, Matrix.mulVec_mulVec, hB'B,
        Matrix.one_mulVec]
    exact congrFun hv i
  rwa [hid] at hback

private noncomputable def euclideanMatrixCLM (B : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n,
    (∑ j : Fin n, B i j • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single i (1 : ℝ))

private lemma euclideanMatrixCLM_apply (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanMatrixCLM B x =
      (WithLp.equiv 2 (Fin n → ℝ)).symm (B.mulVec (WithLp.equiv 2 (Fin n → ℝ) x)) := by
  ext k
  simp [euclideanMatrixCLM, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]

private lemma integrableOn_deriv_smul_of_locallyIntegrableOn
    {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} (hφ : IsSmoothCompactTestOn D φ)
    {ψ : ℝ × ℝ → ℝ} (hψc : Continuous ψ)
    (hψ0 : ∀ p ∉ tsupport φ, ψ p = 0)
    {v : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} (hv : LocallyIntegrableOn v D volume) :
    IntegrableOn (fun p ↦ ψ p • v p) D volume := by
  have hψs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hφ.hasCompactSupport.isCompact
      fun p hp ↦ Classical.byContradiction fun hnp ↦ hp (hψ0 p hnp)
  obtain ⟨M, hM⟩ := hψs.exists_bound_of_continuous hψc
  have hvK : IntegrableOn v (tsupport φ) volume :=
    hv.integrableOn_compact_subset hφ.tsupport_subset hφ.hasCompactSupport.isCompact
  have hdom : IntegrableOn
      (Set.indicator (tsupport φ) (fun p ↦ max M 0 * ‖v p‖)) D volume :=
    ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr
      (hvK.norm.const_mul (max M 0))).integrableOn
  refine Integrable.mono' hdom
    ((hψc.aestronglyMeasurable.restrict).smul hv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ tsupport φ
  · rw [Set.indicator_of_mem hp, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM p).trans (le_max_left M 0)) (norm_nonneg (v p))
  · simp [Set.indicator_of_notMem hp, hψ0 p hp]

private lemma IsAffineFluxEquiv.isWeakConservationSolutionOn_fwd
    {f g : (Fin n → ℝ) → (Fin n → ℝ)} {B : Matrix (Fin n) (Fin n) ℝ} {c d : Fin n → ℝ}
    (h : IsAffineFluxEquiv f g B c d) {D : Set (ℝ × ℝ)}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ x, WithLp.equiv 2 (Fin n → ℝ) (F x) = f (WithLp.equiv 2 (Fin n → ℝ) x))
    (hG : ∀ x, WithLp.equiv 2 (Fin n → ℝ) (G x) = g (WithLp.equiv 2 (Fin n → ℝ) x))
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : MeasureTheory.IsWeakConservationSolutionOn D F u) :
    MeasureTheory.IsWeakConservationSolutionOn D G
      (fun p ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm
        (B.mulVec (WithLp.equiv 2 (Fin n → ℝ) (u p)) + c)) := by
  let L := euclideanMatrixCLM B
  let cE : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm c
  let dE : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm d
  let uTilde : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦
    (WithLp.equiv 2 (Fin n → ℝ)).symm (B.mulVec (WithLp.equiv 2 (Fin n → ℝ) (u p)) + c)
  have huTilde_eq : ∀ p, uTilde p = L (u p) + cE := fun p ↦ by
    ext k; simp [uTilde, L, cE, euclideanMatrixCLM_apply]
  have hGuTilde_eq : ∀ p, G (uTilde p) = L (F (u p)) - dE := fun p ↦ by
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    rw [hG (uTilde p)]; ext k
    simp only [uTilde, Equiv.apply_symm_apply]
    rw [congrFun (h.flux_apply_eq (WithLp.equiv 2 (Fin n → ℝ) (u p))) k, ← hF (u p)]
    simp [L, dE, euclideanMatrixCLM_apply]
  have hloc_u : LocallyIntegrableOn uTilde D volume :=
    ((L.locallyIntegrableOn_comp hu.locallyIntegrableOn_state).add
      (locallyIntegrableOn_const cE)).congr (Filter.Eventually.of_forall fun p ↦
        (huTilde_eq p).symm)
  have hloc_G : LocallyIntegrableOn (G ∘ uTilde) D volume :=
    ((L.locallyIntegrableOn_comp hu.locallyIntegrableOn_flux).sub
      (locallyIntegrableOn_const dE)).congr (Filter.Eventually.of_forall fun p ↦
        (hGuTilde_eq p).symm)
  rw [MeasureTheory.isWeakConservationSolutionOn_iff]
  refine ⟨hloc_u, hloc_G, fun φ hφ ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hdt_eq := MeasureTheory.deriv_fst_eq_fderiv hφ1
  have hdt_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1) := by
    simp_rw [hdt_eq]; fun_prop
  have hdt_zero : ∀ p ∉ tsupport φ, deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := fun p hp ↦ by
    rw [hdt_eq p, MeasureTheory.fderiv_eq_zero_of_notMem_tsupport hp, zero_apply]
  have hdx_eq : ∀ p : ℝ × ℝ, deriv (fun x ↦ φ (p.1, x)) p.2 = fderiv ℝ φ p (0, 1) := fun p ↦
    ((hφ1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  have hdx_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) := by
    simp_rw [hdx_eq]; fun_prop
  have hdx_zero : ∀ p ∉ tsupport φ, deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := fun p hp ↦ by
    rw [hdx_eq p, MeasureTheory.fderiv_eq_zero_of_notMem_tsupport hp, zero_apply]
  have hint_uF : IntegrableOn (fun p ↦ deriv (fun t ↦ φ (t, p.2)) p.1 • u p +
      deriv (fun x ↦ φ (p.1, x)) p.2 • F (u p)) D volume :=
    (integrableOn_deriv_smul_of_locallyIntegrableOn hφ hdt_cont hdt_zero
      hu.locallyIntegrableOn_state).add
      (integrableOn_deriv_smul_of_locallyIntegrableOn hφ hdx_cont hdx_zero
        hu.locallyIntegrableOn_flux)
  have hint_c : IntegrableOn (fun p ↦ deriv (fun t ↦ φ (t, p.2)) p.1 • cE) D volume :=
    (MeasureTheory.integrable_deriv_t_smoothCompactTest hφ).integrableOn.smul_const cE
  have hint_d : IntegrableOn (fun p ↦ deriv (fun x ↦ φ (p.1, x)) p.2 • dE) D volume :=
    (MeasureTheory.integrable_deriv_x_smoothCompactTest hφ).integrableOn.smul_const dE
  have hint_cd : IntegrableOn (fun p ↦ deriv (fun t ↦ φ (t, p.2)) p.1 • cE -
      deriv (fun x ↦ φ (p.1, x)) p.2 • dE) D volume := hint_c.sub hint_d
  have hfun : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ φ (t, p.2)) p.1 • uTilde p +
      deriv (fun x ↦ φ (p.1, x)) p.2 • G (uTilde p)) =
      fun p : ℝ × ℝ ↦ L (deriv (fun t ↦ φ (t, p.2)) p.1 • u p +
        deriv (fun x ↦ φ (p.1, x)) p.2 • F (u p)) +
        (deriv (fun t ↦ φ (t, p.2)) p.1 • cE - deriv (fun x ↦ φ (p.1, x)) p.2 • dE) :=
    funext fun p ↦ by
      rw [hGuTilde_eq p, huTilde_eq p, smul_add, smul_sub, map_add, map_smul, map_smul]; abel
  change ∫ p in D, (deriv (fun t ↦ φ (t, p.2)) p.1 • uTilde p +
    deriv (fun x ↦ φ (p.1, x)) p.2 • G (uTilde p)) = 0
  rw [hfun, integral_add (L.integrable_comp hint_uF) hint_cd,
    ContinuousLinearMap.integral_comp_comm L hint_uF, hu.weak_eq hφ, map_zero, zero_add,
    integral_sub hint_c hint_d, integral_smul_const, integral_smul_const,
    MeasureTheory.integral_deriv_t_smoothCompactTest_eq_zero hφ,
    MeasureTheory.integral_deriv_x_smoothCompactTest_eq_zero hφ, zero_smul, zero_smul, sub_self]

/-- Euclidean distributional weak-solution equivalence under an invertible affine state-and-flux
transformation $(B, c, d)$, for Euclidean fluxes $F, G$ intertwined with $f, g$ via
`WithLp.equiv 2 (Fin n → ℝ)`. -/
theorem IsAffineFluxEquiv.isWeakConservationSolutionOn_iff
    {f g : (Fin n → ℝ) → (Fin n → ℝ)} {B : Matrix (Fin n) (Fin n) ℝ} {c d : Fin n → ℝ}
    (h : IsAffineFluxEquiv f g B c d) {D : Set (ℝ × ℝ)}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ x, WithLp.equiv 2 (Fin n → ℝ) (F x) = f (WithLp.equiv 2 (Fin n → ℝ) x))
    (hG : ∀ x, WithLp.equiv 2 (Fin n → ℝ) (G x) = g (WithLp.equiv 2 (Fin n → ℝ) x))
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} :
    MeasureTheory.IsWeakConservationSolutionOn D F u ↔
      MeasureTheory.IsWeakConservationSolutionOn D G
        (fun p ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm
          (B.mulVec (WithLp.equiv 2 (Fin n → ℝ) (u p)) + c)) := by
  refine ⟨h.isWeakConservationSolutionOn_fwd hF hG, fun hg ↦ ?_⟩
  have hback := h.symm.isWeakConservationSolutionOn_fwd hG hF hg
  have hB'B : B⁻¹ * B = 1 := B.nonsing_inv_mul h.isUnit_det
  have hid : (fun p ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm
      (B⁻¹.mulVec (WithLp.equiv 2 (Fin n → ℝ)
        ((WithLp.equiv 2 (Fin n → ℝ)).symm
          (B.mulVec (WithLp.equiv 2 (Fin n → ℝ) (u p)) + c))) + -B⁻¹.mulVec c)) = u := by
    ext p i
    simp only [Equiv.apply_symm_apply]
    have hv : B⁻¹.mulVec (B.mulVec (WithLp.equiv 2 (Fin n → ℝ) (u p)) + c) +
        -B⁻¹.mulVec c = WithLp.equiv 2 (Fin n → ℝ) (u p) := by
      rw [Matrix.mulVec_add, add_assoc, add_neg_cancel, add_zero, Matrix.mulVec_mulVec, hB'B,
        Matrix.one_mulVec]
    exact congrFun hv i
  rwa [hid] at hback

/-- Direct Euclidean weak-solution equivalence when the Euclidean fluxes are defined explicitly by
conjugating $f$ and $g$ through `WithLp.equiv 2 (Fin n → ℝ)`. -/
theorem IsAffineFluxEquiv.isWeakConservationSolutionOn_conj_iff
    {f g : (Fin n → ℝ) → (Fin n → ℝ)} {B : Matrix (Fin n) (Fin n) ℝ} {c d : Fin n → ℝ}
    (h : IsAffineFluxEquiv f g B c d) {D : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} :
    MeasureTheory.IsWeakConservationSolutionOn D
      (fun x ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (f (WithLp.equiv 2 (Fin n → ℝ) x))) u ↔
      MeasureTheory.IsWeakConservationSolutionOn D
        (fun x ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (g (WithLp.equiv 2 (Fin n → ℝ) x)))
        (fun p ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm
          (B.mulVec (WithLp.equiv 2 (Fin n → ℝ) (u p)) + c)) :=
  h.isWeakConservationSolutionOn_iff (fun _ ↦ rfl) (fun _ ↦ rfl)

end AffineFluxEquiv

/-! ### Section 3: The Classical Leroux $2 \times 2$ Flux, Riemann Chart, and Witnesses -/

section LerouxAndWitnesses

/-- The classical $2 \times 2$ Leroux conservation flux $f_{\mathrm{L}}(\rho, v) =
(\rho v, \rho + v^2)$ on `Fin 2 → ℝ`. -/
def lerouxFlux (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![u 0 * u 1, u 0 + u 1 ^ 2]

lemma lerouxFlux_def : lerouxFlux = fun u : Fin 2 → ℝ ↦ ![u 0 * u 1, u 0 + u 1 ^ 2] := by rfl

@[simp, grind =] lemma lerouxFlux_apply_zero (u : Fin 2 → ℝ) : lerouxFlux u 0 = u 0 * u 1 := by rfl

@[simp, grind =] lemma lerouxFlux_apply_one (u : Fin 2 → ℝ) : lerouxFlux u 1 = u 0 + u 1 ^ 2 :=
  by rfl

private lemma contDiff_coord_fin2 (k : Fin 2) : ContDiff ℝ ⊤ (fun u : Fin 2 → ℝ ↦ u k) :=
  (ContinuousLinearMap.proj (R := ℝ) k : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff

/-- Smoothness (`ContDiff ℝ ⊤`) of the polynomial Leroux flux `lerouxFlux`. -/
theorem contDiff_lerouxFlux : ContDiff ℝ ⊤ lerouxFlux := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact (contDiff_coord_fin2 0).mul (contDiff_coord_fin2 1)
  · exact (contDiff_coord_fin2 0).add ((contDiff_coord_fin2 1).pow 2)

/-- Global Fréchet differentiability of `lerouxFlux`. -/
theorem differentiable_lerouxFlux : Differentiable ℝ lerouxFlux :=
  contDiff_lerouxFlux.differentiable (by simp)

private lemma hasFDerivAt_proj_fin2 (k : Fin 2) (u : Fin 2 → ℝ) :
    HasFDerivAt (fun v : Fin 2 → ℝ ↦ v k)
      (ContinuousLinearMap.proj (R := ℝ) k : (Fin 2 → ℝ) →L[ℝ] ℝ) u :=
  (ContinuousLinearMap.proj (R := ℝ) k : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt

/-- Top-left Jacobian entry $(Df_{\mathrm{L}}(u))_{0, 0} = u_1$. -/
@[grind =] theorem jacobianMatrix_lerouxFlux_zero_zero (u : Fin 2 → ℝ) :
    jacobianMatrix lerouxFlux u 0 0 = u 1 := by
  have hd := (hasFDerivAt_proj_fin2 0 u).fun_mul (hasFDerivAt_proj_fin2 1 u)
  simpa [jacobianMatrix_apply] using
    congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 0 1)) hd.fderiv

/-- Top-right Jacobian entry $(Df_{\mathrm{L}}(u))_{0, 1} = u_0$. -/
@[grind =] theorem jacobianMatrix_lerouxFlux_zero_one (u : Fin 2 → ℝ) :
    jacobianMatrix lerouxFlux u 0 1 = u 0 := by
  have hd := (hasFDerivAt_proj_fin2 0 u).fun_mul (hasFDerivAt_proj_fin2 1 u)
  simpa [jacobianMatrix_apply] using
    congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 1 1)) hd.fderiv

/-- Bottom-left Jacobian entry $(Df_{\mathrm{L}}(u))_{1, 0} = 1$. -/
@[grind =] theorem jacobianMatrix_lerouxFlux_one_zero (u : Fin 2 → ℝ) :
    jacobianMatrix lerouxFlux u 1 0 = 1 := by
  have hsq : (fun v : Fin 2 → ℝ ↦ lerouxFlux v 1) = fun v ↦ v 0 + v 1 * v 1 :=
    funext fun v ↦ by simp [sq]
  have hd := (hasFDerivAt_proj_fin2 0 u).fun_add
    ((hasFDerivAt_proj_fin2 1 u).fun_mul (hasFDerivAt_proj_fin2 1 u))
  rw [jacobianMatrix_apply, hsq]
  simpa using congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 0 1)) hd.fderiv

/-- Bottom-right Jacobian entry $(Df_{\mathrm{L}}(u))_{1, 1} = 2 u_1$. -/
@[grind =] theorem jacobianMatrix_lerouxFlux_one_one (u : Fin 2 → ℝ) :
    jacobianMatrix lerouxFlux u 1 1 = 2 * u 1 := by
  have hsq : (fun v : Fin 2 → ℝ ↦ lerouxFlux v 1) = fun v ↦ v 0 + v 1 * v 1 :=
    funext fun v ↦ by simp [sq]
  have hd := (hasFDerivAt_proj_fin2 0 u).fun_add
    ((hasFDerivAt_proj_fin2 1 u).fun_mul (hasFDerivAt_proj_fin2 1 u))
  rw [jacobianMatrix_apply, hsq]
  simpa [two_mul] using congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 1 1)) hd.fderiv

/-- Polynomial Riemann invariant parameterization $\Phi_{\mathrm{L}}(w_0, w_1) =
(-w_0 w_1, w_0 + w_1)$ for the Leroux conservation system. -/
def lerouxChart (w : Fin 2 → ℝ) : Fin 2 → ℝ := ![-w 0 * w 1, w 0 + w 1]

lemma lerouxChart_def : lerouxChart = fun w : Fin 2 → ℝ ↦ ![-w 0 * w 1, w 0 + w 1] := by rfl

@[simp, grind =] lemma lerouxChart_apply_zero (w : Fin 2 → ℝ) : lerouxChart w 0 = -w 0 * w 1 :=
  by rfl

@[simp, grind =] lemma lerouxChart_apply_one (w : Fin 2 → ℝ) : lerouxChart w 1 = w 0 + w 1 := by rfl

/-- Characteristic speed map $\lambda_{\mathrm{L}}(w_0, w_1) = (2 w_0 + w_1, w_0 + 2 w_1)$
associated with `lerouxChart`. -/
def lerouxCharSpeed (w : Fin 2 → ℝ) : Fin 2 → ℝ := ![2 * w 0 + w 1, w 0 + 2 * w 1]

lemma lerouxCharSpeed_def :
    lerouxCharSpeed = fun w : Fin 2 → ℝ ↦ ![2 * w 0 + w 1, w 0 + 2 * w 1] := by rfl

@[simp, grind =] lemma lerouxCharSpeed_apply_zero (w : Fin 2 → ℝ) :
    lerouxCharSpeed w 0 = 2 * w 0 + w 1 := by rfl

@[simp, grind =] lemma lerouxCharSpeed_apply_one (w : Fin 2 → ℝ) :
    lerouxCharSpeed w 1 = w 0 + 2 * w 1 := by rfl

private lemma differentiable_lerouxChart : Differentiable ℝ lerouxChart := by
  have hcd : ContDiff ℝ ⊤ lerouxChart := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact (contDiff_coord_fin2 0).neg.mul (contDiff_coord_fin2 1)
    · exact (contDiff_coord_fin2 0).add (contDiff_coord_fin2 1)
  exact hcd.differentiable (by simp)

/-- Explicit evaluation of the first coordinate partial $\partial_{w_0}\Phi_{\mathrm{L}}(w) =
(-w_1, 1)$. -/
theorem chartCoordPartial_lerouxChart_zero (w : Fin 2 → ℝ) :
    chartCoordPartial lerouxChart w 0 = ![-w 1, 1] := by
  ext i; fin_cases i <;> simp [chartCoordPartial_apply]

/-- Explicit evaluation of the second coordinate partial $\partial_{w_1}\Phi_{\mathrm{L}}(w) =
(-w_0, 1)$. -/
theorem chartCoordPartial_lerouxChart_one (w : Fin 2 → ℝ) :
    chartCoordPartial lerouxChart w 1 = ![-w 0, 1] := by
  ext i; fin_cases i <;> simp [chartCoordPartial_apply]

/-- Determinant $\det R_{\Phi_{\mathrm{L}}}(w) = w_0 - w_1$ of the Leroux Riemann chart partials. -/
theorem det_chartCoordPartial_lerouxChart (w : Fin 2 → ℝ) :
    (Matrix.of fun i k : Fin 2 ↦ chartCoordPartial lerouxChart w k i).det = w 0 - w 1 := by
  rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]
  rw [congrFun (chartCoordPartial_lerouxChart_zero w) 0,
    congrFun (chartCoordPartial_lerouxChart_zero w) 1,
    congrFun (chartCoordPartial_lerouxChart_one w) 0,
    congrFun (chartCoordPartial_lerouxChart_one w) 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- `(lerouxFlux, lerouxChart, lerouxCharSpeed)` is a global Riemann invariant chart on
`Fin 2 → ℝ`. -/
theorem isRiemannChart_lerouxFlux :
    IsRiemannChart lerouxFlux lerouxChart lerouxCharSpeed univ := by
  rw [isRiemannChart_iff]; intro w _
  refine ⟨differentiable_lerouxChart w, differentiable_lerouxFlux (lerouxChart w), fun k i ↦ ?_⟩
  fin_cases k <;> fin_cases i
  · have h1 : HasDerivAt (fun s : ℝ ↦ -s * w 1) (-w 1) (w 0) := by
      simpa using (hasDerivAt_id (w 0)).fun_neg.mul_const (w 1)
    have h2 : HasDerivAt (fun s : ℝ ↦ s + w 1) 1 (w 0) := by
      simpa using (hasDerivAt_id (w 0)).add_const (w 1)
    have hd := (h1.fun_mul h2).congr_deriv (show (-w 1) * (w 0 + w 1) + (-w 0 * w 1) * 1 =
      (2 * w 0 + w 1) * (-w 1) by ring)
    simpa [congrFun (chartCoordPartial_lerouxChart_zero w) 0] using hd.deriv
  · have h1 : HasDerivAt (fun s : ℝ ↦ -s * w 1) (-w 1) (w 0) := by
      simpa using (hasDerivAt_id (w 0)).fun_neg.mul_const (w 1)
    have h2 : HasDerivAt (fun s : ℝ ↦ (s + w 1) ^ 2) (2 * (w 0 + w 1)) (w 0) := by
      simpa using ((hasDerivAt_id (w 0)).add_const (w 1)).fun_pow 2
    have hd := (h1.fun_add h2).congr_deriv (show -w 1 + 2 * (w 0 + w 1) = (2 * w 0 + w 1) * 1 by
      ring)
    simpa [congrFun (chartCoordPartial_lerouxChart_zero w) 1] using hd.deriv
  · have h1 : HasDerivAt (fun s : ℝ ↦ -w 0 * s) (-w 0) (w 1) := by
      simpa using (hasDerivAt_id (w 1)).const_mul (-w 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ w 0 + s) 1 (w 1) := by
      simpa using (hasDerivAt_id (w 1)).const_add (w 0)
    have hd := (h1.fun_mul h2).congr_deriv (show (-w 0) * (w 0 + w 1) + (-w 0 * w 1) * 1 =
      (w 0 + 2 * w 1) * (-w 0) by ring)
    simpa [congrFun (chartCoordPartial_lerouxChart_one w) 0] using hd.deriv
  · have h1 : HasDerivAt (fun s : ℝ ↦ -w 0 * s) (-w 0) (w 1) := by
      simpa using (hasDerivAt_id (w 1)).const_mul (-w 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ (w 0 + s) ^ 2) (2 * (w 0 + w 1)) (w 1) := by
      simpa using ((hasDerivAt_id (w 1)).const_add (w 0)).fun_pow 2
    have hd := (h1.fun_add h2).congr_deriv (show -w 0 + 2 * (w 0 + w 1) = (w 0 + 2 * w 1) * 1 by
      ring)
    simpa [congrFun (chartCoordPartial_lerouxChart_one w) 1] using hd.deriv

/-- Strict hyperbolicity of `lerouxFlux` at $\Phi_{\mathrm{L}}(w)$ for every $w \in \mathbb{R}^2$
satisfying $w_0 < w_1$ (in particular throughout the positive-density cone $w_0 < 0 < w_1$). -/
theorem isStrictlyHyperbolicAt_lerouxFlux {w : Fin 2 → ℝ} (hw : w 0 < w 1) :
    IsStrictlyHyperbolicAt (jacobianMatrix lerouxFlux (lerouxChart w)) (lerouxCharSpeed w)
      (chartDualLeftFrame lerouxChart w) (chartCoordPartial lerouxChart w) :=
  isRiemannChart_lerouxFlux.isStrictlyHyperbolicAt_two (mem_univ w)
    (by simp only [lerouxCharSpeed_apply_zero, lerouxCharSpeed_apply_one]; linarith)
    (by rw [det_chartCoordPartial_lerouxChart]; linarith)

/-- Positive non-constant witness for `IsDiagonalTransportSolution` on `Fin 2 → ℝ`. -/
theorem exists_isDiagonalTransportSolution :
    ∃ (lam : (Fin 2 → ℝ) → Fin 2 → ℝ) (z : ℝ → ℝ → Fin 2 → ℝ),
      z 0 0 ≠ z 0 1 ∧ IsDiagonalTransportSolution lam z univ := by
  refine ⟨fun _ ↦ ![-1, 2], fun t x ↦ ![x + t, x - 2 * t], fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0, ?_⟩
  rw [isDiagonalTransportSolution_iff]; intro p _ k; fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    have ht : HasDerivAt (fun t : ℝ ↦ p.2 + t) 1 p.1 := by
      simpa using (hasDerivAt_id p.1).const_add p.2
    have hx : HasDerivAt (fun x : ℝ ↦ x + p.1) 1 p.2 := by
      simpa using (hasDerivAt_id p.2).add_const p.1
    exact ⟨ht.differentiableAt, hx.differentiableAt, by rw [ht.deriv, hx.deriv]; norm_num⟩
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    have ht : HasDerivAt (fun t : ℝ ↦ p.2 - 2 * t) (-2) p.1 := by
      simpa using (hasDerivAt_const p.1 p.2).fun_sub ((hasDerivAt_id p.1).const_mul 2)
    have hx : HasDerivAt (fun x : ℝ ↦ x - 2 * p.1) 1 p.2 := by
      simpa using (hasDerivAt_id p.2).sub_const (2 * p.1)
    exact ⟨ht.differentiableAt, hx.differentiableAt, by rw [ht.deriv, hx.deriv]; norm_num⟩

/-- Non-tautology witness for `IsDiagonalTransportSolution` on `Fin 2 → ℝ`. -/
theorem exists_not_isDiagonalTransportSolution :
    ∃ (lam : (Fin 2 → ℝ) → Fin 2 → ℝ) (z : ℝ → ℝ → Fin 2 → ℝ),
      ¬ IsDiagonalTransportSolution lam z univ := by
  refine ⟨lerouxCharSpeed, fun t _ _ ↦ t, fun h ↦ ?_⟩
  have heq := h.transport_eq (p := (0, 0)) (mem_univ _) 0
  rw [(hasDerivAt_id' (0 : ℝ)).deriv, deriv_const (0 : ℝ) (0 : ℝ)] at heq; norm_num at heq

/-- Non-degenerate nonlinear $2 \times 2$ witness for `IsRiemannChart` on the positive-density cone
$\{w \in \mathbb{R}^2 : w_0 < 0 < w_1\}$ of the Leroux system. -/
theorem exists_isRiemannChart :
    ∃ (f Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (lam : (Fin 2 → ℝ) → Fin 2 → ℝ) (w : Fin 2 → ℝ),
      IsRiemannChart f Φ lam {w | w 0 < 0 ∧ 0 < w 1} ∧
      w ∈ {w : Fin 2 → ℝ | w 0 < 0 ∧ 0 < w 1} ∧ lam w 0 < lam w 1 ∧
      (Matrix.of fun i k : Fin 2 ↦ chartCoordPartial Φ w k i).det ≠ 0 := by
  refine ⟨lerouxFlux, lerouxChart, lerouxCharSpeed, ![-1, 1],
    isRiemannChart_lerouxFlux.mono (subset_univ _), by simp, ?_, ?_⟩
  · simp only [lerouxCharSpeed_apply_zero, lerouxCharSpeed_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  · rw [det_chartCoordPartial_lerouxChart]; norm_num

/-- Non-tautology witness for `IsRiemannChart` on `Fin 2 → ℝ`: replacing the Leroux characteristic
speeds by zero breaks the coordinate-line eigenpair relation at $w = (-1, 1)$. -/
theorem exists_not_isRiemannChart :
    ∃ (f Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (lam : (Fin 2 → ℝ) → Fin 2 → ℝ),
      ¬ IsRiemannChart f Φ lam {w | w 0 < 0 ∧ 0 < w 1} := by
  refine ⟨lerouxFlux, lerouxChart, fun _ ↦ 0, fun h ↦ ?_⟩
  let w : Fin 2 → ℝ := ![-1, 1]
  have heq := h.deriv_flux_comp_eq (show w ∈ {v : Fin 2 → ℝ | v 0 < 0 ∧ 0 < v 1} by simp [w]) 0 1
  rw [isRiemannChart_lerouxFlux.deriv_flux_comp_eq (w := w) (mem_univ w) 0 1,
    congrFun (chartCoordPartial_lerouxChart_zero w) 1] at heq
  simp only [lerouxCharSpeed_apply_zero, w, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply] at heq; norm_num at heq

/-- Non-trivial invertible affine state-and-flux equivalence witness transforming the coupled
symmetric two-species exclusion hydrodynamic flux
$J(u_0, u_1) = \bigl(-\tfrac{1}{2} u_0 (1 - u_0 + u_1),\, \tfrac{1}{2} u_1 (1 + u_0 - u_1)\bigr)$
into `lerouxFlux`. -/
theorem exists_isAffineFluxEquiv_lerouxFlux :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Matrix (Fin 2) (Fin 2) ℝ) (c d : Fin 2 → ℝ),
      B ≠ 1 ∧ c ≠ 0 ∧ d ≠ 0 ∧ IsAffineFluxEquiv f lerouxFlux B c d := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦
    ![-(1 / 2 : ℝ) * u 0 * (1 - u 0 + u 1), (1 / 2 : ℝ) * u 1 * (1 + u 0 - u 1)]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then -(1 / 4 : ℝ) else if j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  let c : Fin 2 → ℝ := ![(1 / 4 : ℝ), 0]; let d : Fin 2 → ℝ := ![0, -(1 / 4 : ℝ)]
  refine ⟨f, B, c, d, fun h1 ↦ ?_, fun hc ↦ by have h0 := congrFun hc 0; norm_num [c] at h0,
    fun hd ↦ by have h1 := congrFun hd 1; norm_num [d] at h1, ?_⟩
  · have h00 := congrFun (congrFun h1 0) 0
    simp only [B, Matrix.of_apply, ↓reduceIte, Matrix.one_apply_eq] at h00; norm_num at h00
  · rw [isAffineFluxEquiv_iff]
    refine ⟨by rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; norm_num [B], fun u ↦ ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, lerouxFlux_apply_zero, f, B, c, d,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, one_ne_zero, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, lerouxFlux_apply_one, f, B, c, d,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, one_ne_zero, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Non-tautology witness for `IsAffineFluxEquiv` on `Fin 2 → ℝ`: `lerouxFlux` is not affinely
equivalent to the zero flux via $(I_2, 0, 0)$. -/
theorem exists_not_isAffineFluxEquiv :
    ∃ (f g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : Matrix (Fin 2) (Fin 2) ℝ) (c d : Fin 2 → ℝ),
      IsUnit B.det ∧ ¬ IsAffineFluxEquiv f g B c d := by
  refine ⟨lerouxFlux, 0, 1, 0, 0, by simp, fun h ↦ ?_⟩
  have heq := congrFun (h.mulVec_flux_eq ![0, 1]) 1; simp at heq

end LerouxAndWitnesses

end ConservationLaw
