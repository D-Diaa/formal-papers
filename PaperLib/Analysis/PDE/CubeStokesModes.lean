module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.RectangleSpectrum

import PaperLib.Analysis.PDE.BoxSineBasis
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Explicit Falocchi–Gazzola Eigenmodes of the Cube Stokes–Navier Problem

This module formalizes the cube domain $\Omega = (0, \pi)^3 \subset \mathbb{R}^3$, the homogeneous
frictionless Navier slip boundary condition on all six open faces of $\Omega$, classical
zero-pressure Stokes–Navier eigenpairs, the five explicit $L^2(\Omega; \mathbb{R}^3)$-normalized
trigonometric eigenmode families $X_{0,n,p}$, $Y_{m,0,p}$, $Z_{m,n,0}$, $V_{m,n,p}$, and
$W_{m,n,p}$ of Falocchi and Gazzola (*Calc. Var.* **62**, 215 (2023)), their pointwise smoothness,
squared Euclidean norms, Helmholtz and divergence-free identities, nonconstant-coefficient mode
decompositions, and the unified countable mode index `CubeStokesMode` with finite spectral sublevel
sets.

## Main definitions

- `PaperLib.PDE.piCube`, `PaperLib.PDE.piCubeOpens`, `PaperLib.PDE.closedPiCube`: the open cube
  $(0, \pi)^3$, its open-set bundle, and its compact closure $[0, \pi]^3$.
- `PaperLib.PDE.SatisfiesCubeNavierBoundary`, `PaperLib.PDE.IsClassicalCubeNavierStokesEigenpair`:
  the six-face Navier slip boundary condition and classical zero-pressure Stokes–Navier eigenpairs.
- `PaperLib.PDE.cubeStokesX`, `PaperLib.PDE.cubeStokesY`, `PaperLib.PDE.cubeStokesZ`,
  `PaperLib.PDE.cubeStokesV`, `PaperLib.PDE.cubeStokesW`: the five normalized Falocchi–Gazzola mode
  families on $\mathbb{R}^3$.
- `PaperLib.PDE.CubeStokesMode`, `PaperLib.PDE.CubeStokesMode.eval`,
  `PaperLib.PDE.CubeStokesMode.eigenvalue`: unified countable mode index and associated vector
  fields and eigenvalues.

## Main results

- `PaperLib.PDE.closure_piCube_eq_closedPiCube`, `PaperLib.PDE.isCompact_closedPiCube`,
  `PaperLib.PDE.volume_piCube`: closure, compactness, and Lebesgue volume $\pi^3$ of $(0, \pi)^3$.
- `PaperLib.PDE.not_isClassicalCubeNavierStokesEigenpair_id`: non-solenoidal negative witness.
- `PaperLib.PDE.norm_cubeStokesX_sq`, `PaperLib.PDE.contDiff_cubeStokesX`,
  `PaperLib.PDE.neg_laplacian_cubeStokesX`, `PaperLib.PDE.spatialDiv_cubeStokesX`,
  `PaperLib.PDE.satisfiesCubeNavierBoundary_cubeStokesX`,
  `PaperLib.PDE.isClassicalCubeNavierStokesEigenpair_cubeStokesX` (and their analogues for `Y`,
  `Z`, `V`, `W`): pointwise squared Euclidean norms, global $C^\infty$ smoothness, pointwise
  $-\Delta \varphi = \lambda \varphi$ and $\mathrm{div}\,\varphi = 0$, Navier slip boundary
  satisfaction, interior non-vanishing, and classical eigenpair theorems.
- `PaperLib.PDE.cubeStokesV_eq_sqrt_two_cos_smul_cubeStokesX`,
  `PaperLib.PDE.cubeStokesW_eq_sub_smul_cubeStokesZ_cubeStokesY`: nonconstant-coefficient
  identities expressing $V_{m,n,p}$ via $X_{0,n,p}$ and $W_{m,n,p}$ via $Z_{m,n,0}$ and $Y_{m,0,p}$.
- `PaperLib.PDE.instInfiniteCubeStokesMode`, `PaperLib.PDE.CubeStokesMode.two_le_eigenvalue`,
  `PaperLib.PDE.CubeStokesMode.isClassicalCubeNavierStokesEigenpair_eval`,
  `PaperLib.PDE.CubeStokesMode.finite_setOf_eigenvalue_le`: countability, eigenvalue lower bound
  $2 \le \lambda_k$, classical eigenpairs, and finite spectral sublevel sets.

## References

- C. Falocchi and F. Gazzola, *The Stokes eigenvalue problem on a cube under Navier boundary
  conditions*, Calc. Var. Partial Differential Equations **62** (2023), Art. 215.
- P. Constantin and C. Foiaş, *Navier-Stokes Equations*, University of Chicago Press, 1988,
  DOI `10.7208/chicago/9780226764320.001.0001`.
- G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*,
  Springer, 2011, DOI `10.1007/978-0-387-09620-9`.
- J. P. Kelliher, *Navier-Stokes equations with Navier boundary conditions for a bounded domain
  in the plane*, SIAM J. Math. Anal. **38** (2006), 210–232, DOI `10.1137/040612336`.
- C. Amrouche and A. Rejaiba, *$L^p$-theory for Stokes and Navier-Stokes equations with Navier
  boundary condition*, J. Differential Equations **256** (2014), 1515–1547,
  DOI `10.1016/j.jde.2013.11.005`.
- D. Iftimie, G. Raugel, and G. R. Sell, *Navier-Stokes equations in thin 3D domains with Navier
  boundary conditions*, Indiana Univ. Math. J. **56** (2007), 1083–1156,
  DOI `10.1512/iumj.2007.56.2834`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Bornology Filter Laplacian _root_.MeasureTheory Metric PaperLib.Analysis.PDE Set TauCeti.PDE
  TopologicalSpace
open scoped ContDiff ENNReal Topology

/-! ### The Cube Domain $(0, \pi)^3$ and Its Compact Closure $[0, \pi]^3$ -/

section Domain

/-- The open cube $(0, \pi)^3$ in `EuclideanSpace ℝ (Fin 3)`. -/
def piCube : Set (EuclideanSpace ℝ (Fin 3)) := openBox 0 (fun _ : Fin 3 ↦ Real.pi)

theorem piCube_def :
    piCube = (openBox 0 (fun _ : Fin 3 ↦ Real.pi) : Set (EuclideanSpace ℝ (Fin 3))) := by rfl

@[grind =]
theorem mem_piCube_iff (ξ : EuclideanSpace ℝ (Fin 3)) :
    ξ ∈ piCube ↔ ∀ i : Fin 3, 0 < ξ i ∧ ξ i < Real.pi := by simp [piCube_def]

/-- The open cube `piCube` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_piCube : IsOpen piCube := (openBox 0 (fun _ : Fin 3 ↦ Real.pi)).isOpen

/-- The open cube $(0, \pi)^3$ bundled as a `TopologicalSpace.Opens` in
`EuclideanSpace ℝ (Fin 3)`. -/
def piCubeOpens : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨piCube, isOpen_piCube⟩

theorem piCubeOpens_def : piCubeOpens = ⟨piCube, isOpen_piCube⟩ := by rfl

@[simp, grind =]
theorem coe_piCubeOpens : (piCubeOpens : Set (EuclideanSpace ℝ (Fin 3))) = piCube := by rfl

@[grind =]
theorem mem_piCubeOpens_iff (ξ : EuclideanSpace ℝ (Fin 3)) :
    ξ ∈ piCubeOpens ↔ ∀ i : Fin 3, 0 < ξ i ∧ ξ i < Real.pi := mem_piCube_iff ξ

/-- The closed cube $[0, \pi]^3$ in `EuclideanSpace ℝ (Fin 3)`. -/
def closedPiCube : Set (EuclideanSpace ℝ (Fin 3)) := {ξ | ∀ i : Fin 3, ξ i ∈ Set.Icc 0 Real.pi}

theorem closedPiCube_def : closedPiCube = {ξ | ∀ i : Fin 3, ξ i ∈ Set.Icc 0 Real.pi} := by rfl

@[grind =]
theorem mem_closedPiCube_iff (ξ : EuclideanSpace ℝ (Fin 3)) :
    ξ ∈ closedPiCube ↔ ∀ i : Fin 3, 0 ≤ ξ i ∧ ξ i ≤ Real.pi := by simp [closedPiCube_def]

/-- The open cube $(0, \pi)^3$ is contained in $[0, \pi]^3$. -/
theorem piCube_subset_closedPiCube : piCube ⊆ closedPiCube :=
  fun _ hξ ↦ (mem_closedPiCube_iff _).2 fun i ↦
    ⟨((mem_piCube_iff _).1 hξ i).1.le, ((mem_piCube_iff _).1 hξ i).2.le⟩

/-- The closed cube $[0, \pi]^3$ is a closed subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_closedPiCube : IsClosed closedPiCube := by
  rw [show closedPiCube =
      ⋂ i : Fin 3, {ξ : EuclideanSpace ℝ (Fin 3) | 0 ≤ ξ i ∧ ξ i ≤ Real.pi} by
    ext ξ; simp [mem_closedPiCube_iff]]
  exact isClosed_iInter fun i ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)

/-- The topological closure of $(0, \pi)^3$ equals $[0, \pi]^3$. -/
theorem closure_piCube_eq_closedPiCube : closure piCube = closedPiCube := by
  refine Subset.antisymm (closure_minimal piCube_subset_closedPiCube isClosed_closedPiCube)
    fun ξ hξ ↦ ?_
  let c : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun _ ↦ Real.pi / 2
  let seq : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) • ξ + ((n : ℝ) + 2)⁻¹ • c
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq : Tendsto seq atTop (𝓝 ξ) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ)).sub hinv).smul_const ξ).add
      (hinv.smul_const c))
  refine mem_closure_of_tendsto hseq (Eventually.of_forall fun n ↦ (mem_piCube_iff _).2 fun i ↦ ?_)
  have hξi := (mem_closedPiCube_iff ξ).1 hξ i
  have ht_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.2 (by positivity)
  have ht_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  change 0 < (1 - ((n : ℝ) + 2)⁻¹) * ξ i + ((n : ℝ) + 2)⁻¹ * (Real.pi / 2) ∧
    (1 - ((n : ℝ) + 2)⁻¹) * ξ i + ((n : ℝ) + 2)⁻¹ * (Real.pi / 2) < Real.pi
  exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- The closed cube $[0, \pi]^3$ is compact. -/
theorem isCompact_closedPiCube : IsCompact closedPiCube := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closedPiCube ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨3 * Real.pi, fun ξ hξ ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hle : ∀ i : Fin 3, ‖ξ i‖ ^ 2 ≤ Real.pi ^ 2 := fun i ↦ by
    have hi := (mem_closedPiCube_iff ξ).1 hξ i
    rw [Real.norm_eq_abs, sq_abs]; nlinarith
  calc ∑ i : Fin 3, ‖ξ i‖ ^ 2 ≤ ∑ _ : Fin 3, Real.pi ^ 2 := Finset.sum_le_sum fun i _ ↦ hle i
    _ = 3 * Real.pi ^ 2 := by simp
    _ ≤ (3 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]

/-- The open cube $(0, \pi)^3$ is nonempty. -/
theorem piCube_nonempty : piCube.Nonempty :=
  ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm fun _ ↦ Real.pi / 2,
    (mem_piCube_iff _).2 fun _ ↦ ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩⟩

/-- The closed cube $[0, \pi]^3$ is nonempty. -/
theorem closedPiCube_nonempty : closedPiCube.Nonempty :=
  piCube_nonempty.mono piCube_subset_closedPiCube

/-- The three-dimensional Lebesgue measure of $(0, \pi)^3$ equals $\pi^3$. -/
theorem volume_piCube : volume piCube = ENNReal.ofReal (Real.pi ^ 3) := by
  rw [piCube_def]
  simpa [Fin.prod_univ_three, pow_three] using
    volume_openBox (a := (0 : Fin 3 → ℝ)) (b := fun _ ↦ Real.pi) fun _ ↦ Real.pi_pos.le

end Domain

/-! ### Navier Slip Boundary Conditions and Classical Stokes–Navier Eigenpairs -/

section BoundaryAndEigenpairs

/-- Homogeneous frictionless Navier slip boundary conditions on all six open faces of
$\Omega = (0, \pi)^3$: the normal velocity component and the normal partial derivatives of both
tangential velocity components vanish on each open face. -/
def SatisfiesCubeNavierBoundary
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ ξ : EuclideanSpace ℝ (Fin 3),
      (ξ 0 = 0 ∨ ξ 0 = Real.pi) ∧ ξ 1 ∈ Set.Ioo 0 Real.pi ∧ ξ 2 ∈ Set.Ioo 0 Real.pi →
      φ ξ 0 = 0 ∧ partialDeriv 0 (fun η ↦ φ η 1) ξ = 0 ∧ partialDeriv 0 (fun η ↦ φ η 2) ξ = 0) ∧
  (∀ ξ : EuclideanSpace ℝ (Fin 3),
      ξ 0 ∈ Set.Ioo 0 Real.pi ∧ (ξ 1 = 0 ∨ ξ 1 = Real.pi) ∧ ξ 2 ∈ Set.Ioo 0 Real.pi →
      φ ξ 1 = 0 ∧ partialDeriv 1 (fun η ↦ φ η 0) ξ = 0 ∧ partialDeriv 1 (fun η ↦ φ η 2) ξ = 0) ∧
  (∀ ξ : EuclideanSpace ℝ (Fin 3),
      ξ 0 ∈ Set.Ioo 0 Real.pi ∧ ξ 1 ∈ Set.Ioo 0 Real.pi ∧ (ξ 2 = 0 ∨ ξ 2 = Real.pi) →
      φ ξ 2 = 0 ∧ partialDeriv 2 (fun η ↦ φ η 0) ξ = 0 ∧ partialDeriv 2 (fun η ↦ φ η 1) ξ = 0)

theorem satisfiesCubeNavierBoundary_def
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesCubeNavierBoundary φ =
      ((∀ ξ : EuclideanSpace ℝ (Fin 3),
          (ξ 0 = 0 ∨ ξ 0 = Real.pi) ∧ ξ 1 ∈ Set.Ioo 0 Real.pi ∧ ξ 2 ∈ Set.Ioo 0 Real.pi →
          φ ξ 0 = 0 ∧ partialDeriv 0 (fun η ↦ φ η 1) ξ = 0 ∧
            partialDeriv 0 (fun η ↦ φ η 2) ξ = 0) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 3),
          ξ 0 ∈ Set.Ioo 0 Real.pi ∧ (ξ 1 = 0 ∨ ξ 1 = Real.pi) ∧ ξ 2 ∈ Set.Ioo 0 Real.pi →
          φ ξ 1 = 0 ∧ partialDeriv 1 (fun η ↦ φ η 0) ξ = 0 ∧
            partialDeriv 1 (fun η ↦ φ η 2) ξ = 0) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 3),
          ξ 0 ∈ Set.Ioo 0 Real.pi ∧ ξ 1 ∈ Set.Ioo 0 Real.pi ∧ (ξ 2 = 0 ∨ ξ 2 = Real.pi) →
          φ ξ 2 = 0 ∧ partialDeriv 2 (fun η ↦ φ η 0) ξ = 0 ∧
            partialDeriv 2 (fun η ↦ φ η 1) ξ = 0)) := by rfl

@[grind =]
theorem satisfiesCubeNavierBoundary_iff
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    SatisfiesCubeNavierBoundary φ ↔
      (∀ ξ : EuclideanSpace ℝ (Fin 3),
          (ξ 0 = 0 ∨ ξ 0 = Real.pi) ∧ ξ 1 ∈ Set.Ioo 0 Real.pi ∧ ξ 2 ∈ Set.Ioo 0 Real.pi →
          φ ξ 0 = 0 ∧ partialDeriv 0 (fun η ↦ φ η 1) ξ = 0 ∧
            partialDeriv 0 (fun η ↦ φ η 2) ξ = 0) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 3),
          ξ 0 ∈ Set.Ioo 0 Real.pi ∧ (ξ 1 = 0 ∨ ξ 1 = Real.pi) ∧ ξ 2 ∈ Set.Ioo 0 Real.pi →
          φ ξ 1 = 0 ∧ partialDeriv 1 (fun η ↦ φ η 0) ξ = 0 ∧
            partialDeriv 1 (fun η ↦ φ η 2) ξ = 0) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 3),
          ξ 0 ∈ Set.Ioo 0 Real.pi ∧ ξ 1 ∈ Set.Ioo 0 Real.pi ∧ (ξ 2 = 0 ∨ ξ 2 = Real.pi) →
          φ ξ 2 = 0 ∧ partialDeriv 2 (fun η ↦ φ η 0) ξ = 0 ∧
            partialDeriv 2 (fun η ↦ φ η 1) ξ = 0) := Iff.rfl

@[simp]
theorem satisfiesCubeNavierBoundary_zero :
    SatisfiesCubeNavierBoundary (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun _ _ ↦ ⟨rfl, partialDeriv_const _ _ _, partialDeriv_const _ _ _⟩,
   fun _ _ ↦ ⟨rfl, partialDeriv_const _ _ _, partialDeriv_const _ _ _⟩,
   fun _ _ ↦ ⟨rfl, partialDeriv_const _ _ _, partialDeriv_const _ _ _⟩⟩

private lemma partialDeriv_smul_coord (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv i (fun η ↦ (c • φ) η j) ξ = c * partialDeriv i (fun η ↦ φ η j) ξ := by
  obtain rfl | hc := eq_or_ne c 0
  · simp [partialDeriv_apply]
  · have : Invertible c := invertibleOfNonzero hc
    change fderiv ℝ (c • fun η ↦ φ η j) ξ (EuclideanSpace.single i 1) = _
    rw [fderiv_const_smul_of_invertible c]; rfl

/-- `SatisfiesCubeNavierBoundary` is closed under real scalar multiplication. -/
theorem SatisfiesCubeNavierBoundary.const_smul (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : SatisfiesCubeNavierBoundary φ) : SatisfiesCubeNavierBoundary (c • φ) := by
  rcases hφ with ⟨h0, h1, h2⟩
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rcases h0 ξ hξ with ⟨ha, hb, hc⟩
    exact ⟨by simp [ha], by rw [partialDeriv_smul_coord, hb, mul_zero],
      by rw [partialDeriv_smul_coord, hc, mul_zero]⟩
  · rcases h1 ξ hξ with ⟨ha, hb, hc⟩
    exact ⟨by simp [ha], by rw [partialDeriv_smul_coord, hb, mul_zero],
      by rw [partialDeriv_smul_coord, hc, mul_zero]⟩
  · rcases h2 ξ hξ with ⟨ha, hb, hc⟩
    exact ⟨by simp [ha], by rw [partialDeriv_smul_coord, hb, mul_zero],
      by rw [partialDeriv_smul_coord, hc, mul_zero]⟩

/-- `SatisfiesCubeNavierBoundary` is closed under negation. -/
theorem SatisfiesCubeNavierBoundary.neg
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : SatisfiesCubeNavierBoundary φ) : SatisfiesCubeNavierBoundary (-φ) := by
  simpa using hφ.const_smul (-1 : ℝ)

/-- `SatisfiesCubeNavierBoundary` is closed under pointwise addition of differentiable vector
fields. -/
theorem SatisfiesCubeNavierBoundary.add
    {φ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hbφ : SatisfiesCubeNavierBoundary φ) (hbψ : SatisfiesCubeNavierBoundary ψ) :
    SatisfiesCubeNavierBoundary (φ + ψ) := by
  have hdφ : ∀ j ξ, DifferentiableAt ℝ (fun η ↦ φ η j) ξ := fun j ξ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp ξ (hφ ξ)
  have hdψ : ∀ j ξ, DifferentiableAt ℝ (fun η ↦ ψ η j) ξ := fun j ξ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp ξ (hψ ξ)
  rcases hbφ with ⟨hφ0, hφ1, hφ2⟩; rcases hbψ with ⟨hψ0, hψ1, hψ2⟩
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rcases hφ0 ξ hξ with ⟨a1, b1, c1⟩; rcases hψ0 ξ hξ with ⟨a2, b2, c2⟩
    exact ⟨by simp [a1, a2], by simpa [b1, b2] using partialDeriv_add 0 (hdφ 1 ξ) (hdψ 1 ξ),
      by simpa [c1, c2] using partialDeriv_add 0 (hdφ 2 ξ) (hdψ 2 ξ)⟩
  · rcases hφ1 ξ hξ with ⟨a1, b1, c1⟩; rcases hψ1 ξ hξ with ⟨a2, b2, c2⟩
    exact ⟨by simp [a1, a2], by simpa [b1, b2] using partialDeriv_add 1 (hdφ 0 ξ) (hdψ 0 ξ),
      by simpa [c1, c2] using partialDeriv_add 1 (hdφ 2 ξ) (hdψ 2 ξ)⟩
  · rcases hφ2 ξ hξ with ⟨a1, b1, c1⟩; rcases hψ2 ξ hξ with ⟨a2, b2, c2⟩
    exact ⟨by simp [a1, a2], by simpa [b1, b2] using partialDeriv_add 2 (hdφ 0 ξ) (hdψ 0 ξ),
      by simpa [c1, c2] using partialDeriv_add 2 (hdφ 1 ξ) (hdψ 1 ξ)⟩

/-- `SatisfiesCubeNavierBoundary` is closed under pointwise subtraction of differentiable vector
fields. -/
theorem SatisfiesCubeNavierBoundary.sub
    {φ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hbφ : SatisfiesCubeNavierBoundary φ) (hbψ : SatisfiesCubeNavierBoundary ψ) :
    SatisfiesCubeNavierBoundary (φ - ψ) := by
  rw [sub_eq_add_neg]; exact hbφ.add hφ hψ.neg hbψ.neg

/-- Classical zero-pressure eigenpair $(\varphi, \lambda)$ of the Stokes eigenvalue problem on
$\Omega = (0, \pi)^3$ under Navier slip boundary conditions. -/
def IsClassicalCubeNavierStokesEigenpair
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∃ ξ ∈ piCube, φ ξ ≠ 0) ∧
    (∀ ξ ∈ piCube, -Laplacian.laplacian φ ξ = lam • φ ξ) ∧
    (∀ ξ ∈ piCube, spatialDiv φ ξ = 0) ∧ SatisfiesCubeNavierBoundary φ

theorem isClassicalCubeNavierStokesEigenpair_def
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    IsClassicalCubeNavierStokesEigenpair φ lam =
      (ContDiff ℝ 2 φ ∧ (∃ ξ ∈ piCube, φ ξ ≠ 0) ∧
        (∀ ξ ∈ piCube, -Laplacian.laplacian φ ξ = lam • φ ξ) ∧
        (∀ ξ ∈ piCube, spatialDiv φ ξ = 0) ∧ SatisfiesCubeNavierBoundary φ) := by rfl

@[grind =]
theorem isClassicalCubeNavierStokesEigenpair_iff
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {lam : ℝ} :
    IsClassicalCubeNavierStokesEigenpair φ lam ↔
      ContDiff ℝ 2 φ ∧ (∃ ξ ∈ piCube, φ ξ ≠ 0) ∧
        (∀ ξ ∈ piCube, -Laplacian.laplacian φ ξ = lam • φ ξ) ∧
        (∀ ξ ∈ piCube, spatialDiv φ ξ = 0) ∧ SatisfiesCubeNavierBoundary φ := Iff.rfl

/-- Negative benchmark: the radial identity field $\xi \mapsto \xi$ is not a classical
Stokes–Navier eigenpair on $(0, \pi)^3$ for any $\lambda \in \mathbb{R}$. -/
theorem not_isClassicalCubeNavierStokesEigenpair_id (lam : ℝ) :
    ¬ IsClassicalCubeNavierStokesEigenpair id lam := by
  intro h
  obtain ⟨ξ₀, hξ₀⟩ := piCube_nonempty
  have hdiv0 : spatialDiv id ξ₀ = 0 := h.2.2.2.1 ξ₀ hξ₀
  have hdiv3 : spatialDiv id ξ₀ = 3 := by
    rw [spatialDiv_apply]
    have hcoord : ∀ i : Fin 3,
        partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) ξ₀ = 1 := fun i ↦ by
      simpa using partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) i) i ξ₀
    simp [hcoord]
  linarith

end BoundaryAndEigenpairs

/-! ### Private Separable Trigonometric Modal Calculus on $\mathbb{R}^3$ -/

section ModalAnsatz

private def sepProd (f₀ f₁ f₂ : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f₀ (ξ 0) * f₁ (ξ 1) * f₂ (ξ 2)

private def modalField (m n p : ℕ) (a₀ a₁ a₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![sepProd (fun t ↦ a₀ * Real.sin ((m : ℝ) * t))
        (fun t ↦ Real.cos ((n : ℝ) * t)) (fun t ↦ Real.cos ((p : ℝ) * t)) ξ,
      sepProd (fun t ↦ a₁ * Real.cos ((m : ℝ) * t))
        (fun t ↦ Real.sin ((n : ℝ) * t)) (fun t ↦ Real.cos ((p : ℝ) * t)) ξ,
      sepProd (fun t ↦ a₂ * Real.cos ((m : ℝ) * t))
        (fun t ↦ Real.cos ((n : ℝ) * t)) (fun t ↦ Real.sin ((p : ℝ) * t)) ξ]

private lemma partialDeriv_coordFun {g : ℝ → ℝ} {g' : ℝ} {ξ : EuclideanSpace ℝ (Fin 3)}
    (i j : Fin 3) (hg : HasDerivAt g g' (ξ i)) :
    partialDeriv j (fun η : EuclideanSpace ℝ (Fin 3) ↦ g (η i)) ξ =
      if j = i then g' else 0 := by
  have hcomp : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 3) ↦ g (η i))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) i) ξ :=
    hg.comp_hasFDerivAt ξ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  rw [partialDeriv_apply, hcomp.fderiv]
  change g' * ((EuclideanSpace.single j (1 : ℝ)) i) = if j = i then g' else 0
  rw [PiLp.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, Ne.symm hji]

private lemma hasDerivAt_sin_nat (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin ((k : ℝ) * s)) ((k : ℝ) * Real.cos ((k : ℝ) * t)) t :=
  ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t
    ((hasDerivAt_id t).const_mul (k : ℝ))).congr_deriv (by ring)

private lemma hasDerivAt_cos_nat (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos ((k : ℝ) * s)) (-(k : ℝ) * Real.sin ((k : ℝ) * t)) t :=
  ((Real.hasDerivAt_cos ((k : ℝ) * t)).comp t
    ((hasDerivAt_id t).const_mul (k : ℝ))).congr_deriv (by ring)

private lemma hasDerivAt_mul_sin_nat (a : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ a * Real.sin ((k : ℝ) * s)) (a * (k : ℝ) * Real.cos ((k : ℝ) * t)) t :=
  ((hasDerivAt_sin_nat k t).const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_mul_cos_nat (a : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ a * Real.cos ((k : ℝ) * s)) (-a * (k : ℝ) * Real.sin ((k : ℝ) * t)) t :=
  ((hasDerivAt_cos_nat k t).const_mul a).congr_deriv (by ring)

private lemma partialDeriv_sepProd {f₀ f₁ f₂ f₀' f₁' f₂' : ℝ → ℝ}
    (hf₀ : ∀ t, HasDerivAt f₀ (f₀' t) t) (hf₁ : ∀ t, HasDerivAt f₁ (f₁' t) t)
    (hf₂ : ∀ t, HasDerivAt f₂ (f₂' t) t) (j : Fin 3) :
    partialDeriv j (sepProd f₀ f₁ f₂) =
      match j with
      | 0 => sepProd f₀' f₁ f₂
      | 1 => sepProd f₀ f₁' f₂
      | 2 => sepProd f₀ f₁ f₂' := by
  ext ξ
  have hd0 : DifferentiableAt ℝ (fun η : EuclideanSpace ℝ (Fin 3) ↦ f₀ (η 0)) ξ :=
    ((hf₀ (ξ 0)).comp_hasFDerivAt ξ (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun η : EuclideanSpace ℝ (Fin 3) ↦ f₁ (η 1)) ξ :=
    ((hf₁ (ξ 1)).comp_hasFDerivAt ξ (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun η : EuclideanSpace ℝ (Fin 3) ↦ f₂ (η 2)) ξ :=
    ((hf₂ (ξ 2)).comp_hasFDerivAt ξ (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt).differentiableAt
  change partialDeriv j (fun η : EuclideanSpace ℝ (Fin 3) ↦ (f₀ (η 0) * f₁ (η 1)) * f₂ (η 2)) ξ = _
  rw [partialDeriv_fun_mul j (hd0.fun_mul hd1) hd2, partialDeriv_fun_mul j hd0 hd1,
    partialDeriv_coordFun 0 j (hf₀ (ξ 0)), partialDeriv_coordFun 1 j (hf₁ (ξ 1)),
    partialDeriv_coordFun 2 j (hf₂ (ξ 2))]
  fin_cases j <;> simp [sepProd]

private lemma sum_partialDeriv_sq_sepProd {f₀ f₁ f₂ f₀' f₁' f₂' : ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (hf₀ : ∀ t, HasDerivAt f₀ (f₀' t) t) (hf₁ : ∀ t, HasDerivAt f₁ (f₁' t) t)
    (hf₂ : ∀ t, HasDerivAt f₂ (f₂' t) t)
    (hf₀' : ∀ t, HasDerivAt f₀' (-c₀ * f₀ t) t)
    (hf₁' : ∀ t, HasDerivAt f₁' (-c₁ * f₁ t) t)
    (hf₂' : ∀ t, HasDerivAt f₂' (-c₂ * f₂ t) t) (ξ : EuclideanSpace ℝ (Fin 3)) :
    -(∑ j : Fin 3, partialDeriv j (partialDeriv j (sepProd f₀ f₁ f₂)) ξ) =
      (c₀ + c₁ + c₂) * sepProd f₀ f₁ f₂ ξ := by
  rw [Fin.sum_univ_three,
    partialDeriv_sepProd hf₀ hf₁ hf₂ 0, partialDeriv_sepProd hf₀' hf₁ hf₂ 0,
    partialDeriv_sepProd hf₀ hf₁ hf₂ 1, partialDeriv_sepProd hf₀ hf₁' hf₂ 1,
    partialDeriv_sepProd hf₀ hf₁ hf₂ 2, partialDeriv_sepProd hf₀ hf₁ hf₂' 2]
  simp only [sepProd]; ring

private lemma modalField_comp0 (m n p : ℕ) (a₀ a₁ a₂ : ℝ) :
    (fun η ↦ modalField m n p a₀ a₁ a₂ η 0) =
      sepProd (fun t ↦ a₀ * Real.sin ((m : ℝ) * t))
        (fun t ↦ Real.cos ((n : ℝ) * t)) (fun t ↦ Real.cos ((p : ℝ) * t)) := by rfl

private lemma modalField_comp1 (m n p : ℕ) (a₀ a₁ a₂ : ℝ) :
    (fun η ↦ modalField m n p a₀ a₁ a₂ η 1) =
      sepProd (fun t ↦ a₁ * Real.cos ((m : ℝ) * t))
        (fun t ↦ Real.sin ((n : ℝ) * t)) (fun t ↦ Real.cos ((p : ℝ) * t)) := by rfl

private lemma modalField_comp2 (m n p : ℕ) (a₀ a₁ a₂ : ℝ) :
    (fun η ↦ modalField m n p a₀ a₁ a₂ η 2) =
      sepProd (fun t ↦ a₂ * Real.cos ((m : ℝ) * t))
        (fun t ↦ Real.cos ((n : ℝ) * t)) (fun t ↦ Real.sin ((p : ℝ) * t)) := by rfl

private lemma contDiff_modalField (m n p : ℕ) (a₀ a₁ a₂ : ℝ) :
    ContDiff ℝ ∞ (modalField m n p a₀ a₁ a₂) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ ∞ (fun η ↦ modalField m n p a₀ a₁ a₂ η 0)
    rw [modalField_comp0]; unfold sepProd; fun_prop
  · change ContDiff ℝ ∞ (fun η ↦ modalField m n p a₀ a₁ a₂ η 1)
    rw [modalField_comp1]; unfold sepProd; fun_prop
  · change ContDiff ℝ ∞ (fun η ↦ modalField m n p a₀ a₁ a₂ η 2)
    rw [modalField_comp2]; unfold sepProd; fun_prop

private lemma neg_laplacian_modalField (m n p : ℕ) (a₀ a₁ a₂ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    -Laplacian.laplacian (modalField m n p a₀ a₁ a₂) ξ =
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) • modalField m n p a₀ a₁ a₂ ξ := by
  have hcd : ContDiffAt ℝ 2 (modalField m n p a₀ a₁ a₂) ξ :=
    ((contDiff_modalField m n p a₀ a₁ a₂).of_le (by simp)).contDiffAt
  have hcd_comp : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun η ↦ modalField m n p a₀ a₁ a₂ η i) ξ := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp ξ hcd
  have hddsin : ∀ (a : ℝ) (k : ℕ) (t : ℝ),
      HasDerivAt (fun s ↦ a * (k : ℝ) * Real.cos ((k : ℝ) * s))
        (-((k : ℝ) ^ 2) * (a * Real.sin ((k : ℝ) * t))) t :=
    fun a k t ↦ (hasDerivAt_mul_cos_nat (a * (k : ℝ)) k t).congr_deriv (by ring)
  have hddcos : ∀ (a : ℝ) (k : ℕ) (t : ℝ),
      HasDerivAt (fun s ↦ -a * (k : ℝ) * Real.sin ((k : ℝ) * s))
        (-((k : ℝ) ^ 2) * (a * Real.cos ((k : ℝ) * t))) t :=
    fun a k t ↦ (hasDerivAt_mul_sin_nat (-a * (k : ℝ)) k t).congr_deriv (by ring)
  have hcos1 : ∀ (k : ℕ) (t : ℝ),
      HasDerivAt (fun s ↦ -(k : ℝ) * Real.sin ((k : ℝ) * s))
        (-((k : ℝ) ^ 2) * Real.cos ((k : ℝ) * t)) t :=
    fun k t ↦ (hasDerivAt_mul_sin_nat (-(k : ℝ)) k t).congr_deriv (by ring)
  have hsin1 : ∀ (k : ℕ) (t : ℝ),
      HasDerivAt (fun s ↦ (k : ℝ) * Real.cos ((k : ℝ) * s))
        (-((k : ℝ) ^ 2) * Real.sin ((k : ℝ) * t)) t :=
    fun k t ↦ (hasDerivAt_mul_cos_nat (k : ℝ) k t).congr_deriv (by ring)
  ext i
  rw [PiLp.neg_apply, laplacian_vec_apply hcd i,
    laplacian_eq_sum_partialDeriv_of_contDiffAt (hcd_comp i), PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · exact sum_partialDeriv_sq_sepProd (hasDerivAt_mul_sin_nat a₀ m) (hasDerivAt_cos_nat n)
      (hasDerivAt_cos_nat p) (hddsin a₀ m) (hcos1 n) (hcos1 p) ξ
  · exact sum_partialDeriv_sq_sepProd (hasDerivAt_mul_cos_nat a₁ m) (hasDerivAt_sin_nat n)
      (hasDerivAt_cos_nat p) (hddcos a₁ m) (hsin1 n) (hcos1 p) ξ
  · exact sum_partialDeriv_sq_sepProd (hasDerivAt_mul_cos_nat a₂ m) (hasDerivAt_cos_nat n)
      (hasDerivAt_sin_nat p) (hddcos a₂ m) (hcos1 n) (hsin1 p) ξ

private lemma spatialDiv_modalField {m n p : ℕ} {a₀ a₁ a₂ : ℝ}
    (hdiv : (m : ℝ) * a₀ + (n : ℝ) * a₁ + (p : ℝ) * a₂ = 0)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (modalField m n p a₀ a₁ a₂) ξ = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_three, modalField_comp0, modalField_comp1, modalField_comp2,
    partialDeriv_sepProd (hasDerivAt_mul_sin_nat a₀ m) (hasDerivAt_cos_nat n)
      (hasDerivAt_cos_nat p) 0,
    partialDeriv_sepProd (hasDerivAt_mul_cos_nat a₁ m) (hasDerivAt_sin_nat n)
      (hasDerivAt_cos_nat p) 1,
    partialDeriv_sepProd (hasDerivAt_mul_cos_nat a₂ m) (hasDerivAt_cos_nat n)
      (hasDerivAt_sin_nat p) 2]
  simp only [sepProd]
  linear_combination Real.cos ((m : ℝ) * ξ 0) * Real.cos ((n : ℝ) * ξ 1) *
    Real.cos ((p : ℝ) * ξ 2) * hdiv

private lemma sin_nat_mul_eq_zero_of_zero_or_pi (k : ℕ) {t : ℝ}
    (ht : t = 0 ∨ t = Real.pi) : Real.sin ((k : ℝ) * t) = 0 := by
  rcases ht with rfl | rfl
  · simp
  · exact Real.sin_nat_mul_pi k

private lemma satisfiesCubeNavierBoundary_modalField (m n p : ℕ) (a₀ a₁ a₂ : ℝ) :
    SatisfiesCubeNavierBoundary (modalField m n p a₀ a₁ a₂) := by
  refine ⟨fun ξ ⟨h0, _, _⟩ ↦ ?_, fun ξ ⟨_, h1, _⟩ ↦ ?_, fun ξ ⟨_, _, h2⟩ ↦ ?_⟩
  · have hs := sin_nat_mul_eq_zero_of_zero_or_pi m h0
    exact ⟨by simp [modalField, sepProd, hs],
      by rw [modalField_comp1, partialDeriv_sepProd (hasDerivAt_mul_cos_nat a₁ m)
           (hasDerivAt_sin_nat n) (hasDerivAt_cos_nat p) 0]; simp [sepProd, hs],
      by rw [modalField_comp2, partialDeriv_sepProd (hasDerivAt_mul_cos_nat a₂ m)
           (hasDerivAt_cos_nat n) (hasDerivAt_sin_nat p) 0]; simp [sepProd, hs]⟩
  · have hs := sin_nat_mul_eq_zero_of_zero_or_pi n h1
    exact ⟨by simp [modalField, sepProd, hs],
      by rw [modalField_comp0, partialDeriv_sepProd (hasDerivAt_mul_sin_nat a₀ m)
           (hasDerivAt_cos_nat n) (hasDerivAt_cos_nat p) 1]; simp [sepProd, hs],
      by rw [modalField_comp2, partialDeriv_sepProd (hasDerivAt_mul_cos_nat a₂ m)
           (hasDerivAt_cos_nat n) (hasDerivAt_sin_nat p) 1]; simp [sepProd, hs]⟩
  · have hs := sin_nat_mul_eq_zero_of_zero_or_pi p h2
    exact ⟨by simp [modalField, sepProd, hs],
      by rw [modalField_comp0, partialDeriv_sepProd (hasDerivAt_mul_sin_nat a₀ m)
           (hasDerivAt_cos_nat n) (hasDerivAt_cos_nat p) 2]; simp [sepProd, hs],
      by rw [modalField_comp1, partialDeriv_sepProd (hasDerivAt_mul_cos_nat a₁ m)
           (hasDerivAt_sin_nat n) (hasDerivAt_cos_nat p) 2]; simp [sepProd, hs]⟩

private lemma pi_div_nat_mem_Ioo {k c : ℕ} (hk : 0 < k) (hc : 2 ≤ c) :
    0 < Real.pi / ((c : ℝ) * (k : ℝ)) ∧ Real.pi / ((c : ℝ) * (k : ℝ)) < Real.pi := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc' : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  exact ⟨div_pos Real.pi_pos (by positivity), div_lt_self Real.pi_pos (by nlinarith)⟩

private lemma sin_mul_pi_div_two {k : ℕ} (hk : 0 < k) :
    Real.sin ((k : ℝ) * (Real.pi / (2 * (k : ℝ)))) = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [show (k : ℝ) * (Real.pi / (2 * (k : ℝ))) = Real.pi / 2 by field_simp [hk0],
    Real.sin_pi_div_two]

private lemma cos_mul_pi_div_four_pos {k : ℕ} (hk : 0 < k) :
    0 < Real.cos ((k : ℝ) * (Real.pi / (4 * (k : ℝ)))) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [show (k : ℝ) * (Real.pi / (4 * (k : ℝ))) = Real.pi / 4 by field_simp [hk0],
    Real.cos_pi_div_four]; positivity

end ModalAnsatz

/-! ### The Five Explicit Falocchi–Gazzola Mode Families -/

section ExplicitModes

/-- First planar Falocchi–Gazzola Stokes–Navier mode family $X_{0,n,p}$ on $\mathbb{R}^3$. -/
def cubeStokesX (n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 / Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2))) •
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![0, (p : ℝ) * Real.sin ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2),
        -(n : ℝ) * Real.cos ((n : ℝ) * ξ 1) * Real.sin ((p : ℝ) * ξ 2)]

theorem cubeStokesX_def (n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesX n p ξ = (2 / Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2))) •
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![0, (p : ℝ) * Real.sin ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2),
          -(n : ℝ) * Real.cos ((n : ℝ) * ξ 1) * Real.sin ((p : ℝ) * ξ 2)] := by rfl

@[simp, grind =]
theorem cubeStokesX_apply_zero (n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesX n p ξ 0 = 0 := by simp [cubeStokesX_def]

@[simp, grind =]
theorem cubeStokesX_apply_one (n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesX n p ξ 1 = 2 / Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
      ((p : ℝ) * Real.sin ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2)) := by simp [cubeStokesX_def]

@[simp, grind =]
theorem cubeStokesX_apply_two (n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesX n p ξ 2 = 2 / Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
      (-(n : ℝ) * Real.cos ((n : ℝ) * ξ 1) * Real.sin ((p : ℝ) * ξ 2)) := by simp [cubeStokesX_def]

/-- Second planar Falocchi–Gazzola Stokes–Navier mode family $Y_{m,0,p}$ on $\mathbb{R}^3$. -/
def cubeStokesY (m p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (p : ℝ) ^ 2))) •
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![-(p : ℝ) * Real.sin ((m : ℝ) * ξ 0) * Real.cos ((p : ℝ) * ξ 2), 0,
        (m : ℝ) * Real.cos ((m : ℝ) * ξ 0) * Real.sin ((p : ℝ) * ξ 2)]

theorem cubeStokesY_def (m p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesY m p ξ = (2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (p : ℝ) ^ 2))) •
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![-(p : ℝ) * Real.sin ((m : ℝ) * ξ 0) * Real.cos ((p : ℝ) * ξ 2), 0,
          (m : ℝ) * Real.cos ((m : ℝ) * ξ 0) * Real.sin ((p : ℝ) * ξ 2)] := by rfl

@[simp, grind =]
theorem cubeStokesY_apply_zero (m p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesY m p ξ 0 = 2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
      (-(p : ℝ) * Real.sin ((m : ℝ) * ξ 0) * Real.cos ((p : ℝ) * ξ 2)) := by simp [cubeStokesY_def]

@[simp, grind =]
theorem cubeStokesY_apply_one (m p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesY m p ξ 1 = 0 := by simp [cubeStokesY_def]

@[simp, grind =]
theorem cubeStokesY_apply_two (m p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesY m p ξ 2 = 2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
      ((m : ℝ) * Real.cos ((m : ℝ) * ξ 0) * Real.sin ((p : ℝ) * ξ 2)) := by simp [cubeStokesY_def]

/-- Third planar Falocchi–Gazzola Stokes–Navier mode family $Z_{m,n,0}$ on $\mathbb{R}^3$. -/
def cubeStokesZ (m n : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) •
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![(n : ℝ) * Real.sin ((m : ℝ) * ξ 0) * Real.cos ((n : ℝ) * ξ 1),
        -(m : ℝ) * Real.cos ((m : ℝ) * ξ 0) * Real.sin ((n : ℝ) * ξ 1), 0]

theorem cubeStokesZ_def (m n : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesZ m n ξ = (2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))) •
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![(n : ℝ) * Real.sin ((m : ℝ) * ξ 0) * Real.cos ((n : ℝ) * ξ 1),
          -(m : ℝ) * Real.cos ((m : ℝ) * ξ 0) * Real.sin ((n : ℝ) * ξ 1), 0] := by rfl

@[simp, grind =]
theorem cubeStokesZ_apply_zero (m n : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesZ m n ξ 0 = 2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
      ((n : ℝ) * Real.sin ((m : ℝ) * ξ 0) * Real.cos ((n : ℝ) * ξ 1)) := by simp [cubeStokesZ_def]

@[simp, grind =]
theorem cubeStokesZ_apply_one (m n : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesZ m n ξ 1 = 2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
      (-(m : ℝ) * Real.cos ((m : ℝ) * ξ 0) * Real.sin ((n : ℝ) * ξ 1)) := by simp [cubeStokesZ_def]

@[simp, grind =]
theorem cubeStokesZ_apply_two (m n : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesZ m n ξ 2 = 0 := by simp [cubeStokesZ_def]

/-- First three-dimensional Falocchi–Gazzola Stokes–Navier mode family $V_{m,n,p}$ on
$\mathbb{R}^3$. -/
def cubeStokesV (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 * Real.sqrt 2 * Real.cos ((m : ℝ) * ξ 0) /
      Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2))) •
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![0, (p : ℝ) * Real.sin ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2),
        -(n : ℝ) * Real.cos ((n : ℝ) * ξ 1) * Real.sin ((p : ℝ) * ξ 2)]

theorem cubeStokesV_def (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesV m n p ξ =
      (2 * Real.sqrt 2 * Real.cos ((m : ℝ) * ξ 0) /
          Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2))) •
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![0, (p : ℝ) * Real.sin ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2),
            -(n : ℝ) * Real.cos ((n : ℝ) * ξ 1) * Real.sin ((p : ℝ) * ξ 2)] := by rfl

@[simp, grind =]
theorem cubeStokesV_apply_zero (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesV m n p ξ 0 = 0 := by simp [cubeStokesV_def]

@[simp, grind =]
theorem cubeStokesV_apply_one (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesV m n p ξ 1 = 2 * Real.sqrt 2 * Real.cos ((m : ℝ) * ξ 0) /
      Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
      ((p : ℝ) * Real.sin ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2)) := by simp [cubeStokesV_def]

@[simp, grind =]
theorem cubeStokesV_apply_two (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesV m n p ξ 2 = 2 * Real.sqrt 2 * Real.cos ((m : ℝ) * ξ 0) /
      Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
      (-(n : ℝ) * Real.cos ((n : ℝ) * ξ 1) * Real.sin ((p : ℝ) * ξ 2)) := by simp [cubeStokesV_def]

/-- Second three-dimensional Falocchi–Gazzola Stokes–Navier mode family $W_{m,n,p}$ on
$\mathbb{R}^3$. -/
def cubeStokesW (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 * Real.sqrt 2 /
      Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
        ((n : ℝ) ^ 2 + (p : ℝ) ^ 2))) •
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![((n : ℝ) ^ 2 + (p : ℝ) ^ 2) * Real.sin ((m : ℝ) * ξ 0) *
          Real.cos ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2),
        -(m : ℝ) * (n : ℝ) * Real.cos ((m : ℝ) * ξ 0) *
          Real.sin ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2),
        -(m : ℝ) * (p : ℝ) * Real.cos ((m : ℝ) * ξ 0) *
          Real.cos ((n : ℝ) * ξ 1) * Real.sin ((p : ℝ) * ξ 2)]

theorem cubeStokesW_def (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesW m n p ξ =
      (2 * Real.sqrt 2 /
          Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
            ((n : ℝ) ^ 2 + (p : ℝ) ^ 2))) •
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![((n : ℝ) ^ 2 + (p : ℝ) ^ 2) * Real.sin ((m : ℝ) * ξ 0) *
              Real.cos ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2),
            -(m : ℝ) * (n : ℝ) * Real.cos ((m : ℝ) * ξ 0) *
              Real.sin ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2),
            -(m : ℝ) * (p : ℝ) * Real.cos ((m : ℝ) * ξ 0) *
              Real.cos ((n : ℝ) * ξ 1) * Real.sin ((p : ℝ) * ξ 2)] := by rfl

@[simp, grind =]
theorem cubeStokesW_apply_zero (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesW m n p ξ 0 =
      2 * Real.sqrt 2 /
        Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
        (((n : ℝ) ^ 2 + (p : ℝ) ^ 2) * Real.sin ((m : ℝ) * ξ 0) *
          Real.cos ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2)) := by simp [cubeStokesW_def]

@[simp, grind =]
theorem cubeStokesW_apply_one (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesW m n p ξ 1 =
      2 * Real.sqrt 2 /
        Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
        (-(m : ℝ) * (n : ℝ) * Real.cos ((m : ℝ) * ξ 0) *
          Real.sin ((n : ℝ) * ξ 1) * Real.cos ((p : ℝ) * ξ 2)) := by simp [cubeStokesW_def]

@[simp, grind =]
theorem cubeStokesW_apply_two (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesW m n p ξ 2 =
      2 * Real.sqrt 2 /
        Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
        (-(m : ℝ) * (p : ℝ) * Real.cos ((m : ℝ) * ξ 0) *
          Real.cos ((n : ℝ) * ξ 1) * Real.sin ((p : ℝ) * ξ 2)) := by simp [cubeStokesW_def]

/-! ### Pointwise Squared Euclidean Norms and Algebraic Mode Decompositions -/

private lemma norm_smul_vec3_sq (c u₀ u₁ u₂ : ℝ) :
    ‖c • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![u₀, u₁, u₂])‖ ^ 2 =
      c ^ 2 * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
  change c ^ 2 * ((![u₀, u₁, u₂] : Fin 3 → ℝ) 0 ^ 2 + (![u₀, u₁, u₂] : Fin 3 → ℝ) 1 ^ 2 +
    (![u₀, u₁, u₂] : Fin 3 → ℝ) 2 ^ 2) = _
  simp [add_assoc]

/-- Pointwise squared Euclidean norm of $X_{0,n,p}(\xi)$. -/
theorem norm_cubeStokesX_sq (n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖cubeStokesX n p ξ‖ ^ 2 =
      4 / (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
        ((p : ℝ) ^ 2 * Real.sin ((n : ℝ) * ξ 1) ^ 2 * Real.cos ((p : ℝ) * ξ 2) ^ 2 +
          (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * ξ 1) ^ 2 * Real.sin ((p : ℝ) * ξ 2) ^ 2) := by
  rw [cubeStokesX_def, norm_smul_vec3_sq, div_pow, Real.sq_sqrt (by positivity)]; ring

/-- Pointwise squared Euclidean norm of $Y_{m,0,p}(\xi)$. -/
theorem norm_cubeStokesY_sq (m p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖cubeStokesY m p ξ‖ ^ 2 =
      4 / (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
        ((p : ℝ) ^ 2 * Real.sin ((m : ℝ) * ξ 0) ^ 2 * Real.cos ((p : ℝ) * ξ 2) ^ 2 +
          (m : ℝ) ^ 2 * Real.cos ((m : ℝ) * ξ 0) ^ 2 * Real.sin ((p : ℝ) * ξ 2) ^ 2) := by
  rw [cubeStokesY_def, norm_smul_vec3_sq, div_pow, Real.sq_sqrt (by positivity)]; ring

/-- Pointwise squared Euclidean norm of $Z_{m,n,0}(\xi)$. -/
theorem norm_cubeStokesZ_sq (m n : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖cubeStokesZ m n ξ‖ ^ 2 =
      4 / (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
        ((n : ℝ) ^ 2 * Real.sin ((m : ℝ) * ξ 0) ^ 2 * Real.cos ((n : ℝ) * ξ 1) ^ 2 +
          (m : ℝ) ^ 2 * Real.cos ((m : ℝ) * ξ 0) ^ 2 * Real.sin ((n : ℝ) * ξ 1) ^ 2) := by
  rw [cubeStokesZ_def, norm_smul_vec3_sq, div_pow, Real.sq_sqrt (by positivity)]; ring

/-- Nonconstant-coefficient relation $V_{m,n,p}(\xi) = \sqrt{2}\cos(mx)\,X_{0,n,p}(\xi)$ for all
$\xi \in \mathbb{R}^3$. -/
theorem cubeStokesV_eq_sqrt_two_cos_smul_cubeStokesX (m n p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesV m n p ξ = (Real.sqrt 2 * Real.cos ((m : ℝ) * ξ 0)) • cubeStokesX n p ξ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Pointwise squared Euclidean norm of $V_{m,n,p}(\xi)$. -/
theorem norm_cubeStokesV_sq (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖cubeStokesV m n p ξ‖ ^ 2 =
      8 * Real.cos ((m : ℝ) * ξ 0) ^ 2 / (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
        ((p : ℝ) ^ 2 * Real.sin ((n : ℝ) * ξ 1) ^ 2 * Real.cos ((p : ℝ) * ξ 2) ^ 2 +
          (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * ξ 1) ^ 2 * Real.sin ((p : ℝ) * ξ 2) ^ 2) := by
  rw [cubeStokesV_eq_sqrt_two_cos_smul_cubeStokesX, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_pow, Real.sq_sqrt zero_le_two, norm_cubeStokesX_sq]; ring

/-- Pointwise squared Euclidean norm of $W_{m,n,p}(\xi)$. -/
theorem norm_cubeStokesW_sq (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖cubeStokesW m n p ξ‖ ^ 2 =
      8 / (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
        (((n : ℝ) ^ 2 + (p : ℝ) ^ 2) ^ 2 * Real.sin ((m : ℝ) * ξ 0) ^ 2 *
            Real.cos ((n : ℝ) * ξ 1) ^ 2 * Real.cos ((p : ℝ) * ξ 2) ^ 2 +
          (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.cos ((m : ℝ) * ξ 0) ^ 2 *
            Real.sin ((n : ℝ) * ξ 1) ^ 2 * Real.cos ((p : ℝ) * ξ 2) ^ 2 +
          (m : ℝ) ^ 2 * (p : ℝ) ^ 2 * Real.cos ((m : ℝ) * ξ 0) ^ 2 *
            Real.cos ((n : ℝ) * ξ 1) ^ 2 * Real.sin ((p : ℝ) * ξ 2) ^ 2) := by
  have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [cubeStokesW_def, norm_smul_vec3_sq, div_pow, h2, Real.sq_sqrt (by positivity)]; ring

/-- Nonconstant-coefficient decomposition expressing $W_{m,n,p}(\xi)$ in terms of
$\cos(pz)\,Z_{m,n,0}(\xi)$ and $\cos(ny)\,Y_{m,0,p}(\xi)$ for all $\xi \in \mathbb{R}^3$. -/
theorem cubeStokesW_eq_sub_smul_cubeStokesZ_cubeStokesY (m n p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    cubeStokesW m n p ξ =
      ((n : ℝ) * Real.sqrt 2 * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) /
          Real.sqrt (((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
            ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
          Real.cos ((p : ℝ) * ξ 2)) • cubeStokesZ m n ξ -
        ((p : ℝ) * Real.sqrt 2 * Real.sqrt ((m : ℝ) ^ 2 + (p : ℝ) ^ 2) /
          Real.sqrt (((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
            ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
          Real.cos ((n : ℝ) * ξ 1)) • cubeStokesY m p ξ := by
  by_cases hm : m = 0
  · subst hm; ext i; fin_cases i <;> simp
  · by_cases hnp : n = 0 ∧ p = 0
    · rcases hnp with ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp
    · have : (0 : ℝ) < (m : ℝ) ^ 2 :=
        sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
      have hnp_pos : (0 : ℝ) < (n : ℝ) ^ 2 + (p : ℝ) ^ 2 := by
        rcases not_and_or.1 hnp with hn | hp
        · have : (0 : ℝ) < (n : ℝ) ^ 2 :=
            sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
          positivity
        · have : (0 : ℝ) < (p : ℝ) ^ 2 :=
            sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
          positivity
      have hmn_ne : Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.2 (by positivity)).ne'
      have hmp_ne : Real.sqrt ((m : ℝ) ^ 2 + (p : ℝ) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.2 (by positivity)).ne'
      have hpi_ne : Real.sqrt (Real.pi ^ 3) ≠ 0 := (Real.sqrt_pos.2 (pow_pos Real.pi_pos 3)).ne'
      have hD_ne : Real.sqrt (((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have hsplitW : Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) =
          Real.sqrt (Real.pi ^ 3) * Real.sqrt (((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
            ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) := by rw [mul_assoc, Real.sqrt_mul (by positivity)]
      have hsplitZ : Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) =
          Real.sqrt (Real.pi ^ 3) * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) :=
        Real.sqrt_mul (by positivity) _
      have hsplitY : Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (p : ℝ) ^ 2)) =
          Real.sqrt (Real.pi ^ 3) * Real.sqrt ((m : ℝ) ^ 2 + (p : ℝ) ^ 2) :=
        Real.sqrt_mul (by positivity) _
      ext i; fin_cases i
      · change cubeStokesW m n p ξ 0 = _ * cubeStokesZ m n ξ 0 - _ * cubeStokesY m p ξ 0
        rw [cubeStokesW_apply_zero, cubeStokesZ_apply_zero, cubeStokesY_apply_zero,
          hsplitW, hsplitZ, hsplitY]
        field_simp [hmn_ne, hmp_ne, hpi_ne, hD_ne]; ring
      · change cubeStokesW m n p ξ 1 = _ * cubeStokesZ m n ξ 1 - _ * cubeStokesY m p ξ 1
        rw [cubeStokesW_apply_one, cubeStokesZ_apply_one, cubeStokesY_apply_one,
          hsplitW, hsplitZ, mul_zero, sub_zero]
        field_simp [hmn_ne, hpi_ne, hD_ne]
      · change cubeStokesW m n p ξ 2 = _ * cubeStokesZ m n ξ 2 - _ * cubeStokesY m p ξ 2
        rw [cubeStokesW_apply_two, cubeStokesZ_apply_two, cubeStokesY_apply_two,
          hsplitW, hsplitY, mul_zero, zero_sub]
        field_simp [hmp_ne, hpi_ne, hD_ne]

/-! ### Smoothness, Helmholtz Equations, Incompressibility, Boundary, and Eigenpair Proofs -/

private lemma cubeStokesX_eq_modalField (n p : ℕ) :
    cubeStokesX n p = modalField 0 n p 0
      (2 / Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) * (p : ℝ))
      (-(2 / Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) * (n : ℝ))) := by
  ext ξ i; fin_cases i <;> simp [modalField, sepProd] <;> ring

private lemma cubeStokesY_eq_modalField (m p : ℕ) :
    cubeStokesY m p = modalField m 0 p
      (-(2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (p : ℝ) ^ 2)) * (p : ℝ))) 0
      (2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (p : ℝ) ^ 2)) * (m : ℝ)) := by
  ext ξ i; fin_cases i <;> simp [modalField, sepProd] <;> ring

private lemma cubeStokesZ_eq_modalField (m n : ℕ) :
    cubeStokesZ m n = modalField m n 0
      (2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) * (n : ℝ))
      (-(2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) * (m : ℝ))) 0 := by
  ext ξ i; fin_cases i <;> simp [modalField, sepProd] <;> ring

private lemma cubeStokesV_eq_modalField (m n p : ℕ) :
    cubeStokesV m n p = modalField m n p 0
      (2 * Real.sqrt 2 / Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) * (p : ℝ))
      (-(2 * Real.sqrt 2 / Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) * (n : ℝ))) := by
  ext ξ i; fin_cases i <;> simp [modalField, sepProd] <;> ring

private lemma cubeStokesW_eq_modalField (m n p : ℕ) :
    cubeStokesW m n p = modalField m n p
      (2 * Real.sqrt 2 /
        Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2))
      (-(2 * Real.sqrt 2 /
        Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) * (m : ℝ) * (n : ℝ)))
      (-(2 * Real.sqrt 2 /
        Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) * (m : ℝ) * (p : ℝ))) := by
  ext ξ i; fin_cases i <;> simp [modalField, sepProd] <;> ring

/-- Every mode $X_{0,n,p}$ is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_cubeStokesX (n p : ℕ) : ContDiff ℝ ∞ (cubeStokesX n p) := by
  rw [cubeStokesX_eq_modalField]; exact contDiff_modalField _ _ _ _ _ _

/-- Every mode $Y_{m,0,p}$ is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_cubeStokesY (m p : ℕ) : ContDiff ℝ ∞ (cubeStokesY m p) := by
  rw [cubeStokesY_eq_modalField]; exact contDiff_modalField _ _ _ _ _ _

/-- Every mode $Z_{m,n,0}$ is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_cubeStokesZ (m n : ℕ) : ContDiff ℝ ∞ (cubeStokesZ m n) := by
  rw [cubeStokesZ_eq_modalField]; exact contDiff_modalField _ _ _ _ _ _

/-- Every mode $V_{m,n,p}$ is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_cubeStokesV (m n p : ℕ) : ContDiff ℝ ∞ (cubeStokesV m n p) := by
  rw [cubeStokesV_eq_modalField]; exact contDiff_modalField _ _ _ _ _ _

/-- Every mode $W_{m,n,p}$ is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_cubeStokesW (m n p : ℕ) : ContDiff ℝ ∞ (cubeStokesW m n p) := by
  rw [cubeStokesW_eq_modalField]; exact contDiff_modalField _ _ _ _ _ _

/-- Pointwise Helmholtz identity $-\Delta X_{0,n,p}(\xi) = (n^2 + p^2) X_{0,n,p}(\xi)$ on
$\mathbb{R}^3$. -/
theorem neg_laplacian_cubeStokesX (n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    -Laplacian.laplacian (cubeStokesX n p) ξ =
      ((n : ℝ) ^ 2 + (p : ℝ) ^ 2) • cubeStokesX n p ξ := by
  rw [cubeStokesX_eq_modalField, neg_laplacian_modalField]; simp

/-- Pointwise Helmholtz identity $-\Delta Y_{m,0,p}(\xi) = (m^2 + p^2) Y_{m,0,p}(\xi)$ on
$\mathbb{R}^3$. -/
theorem neg_laplacian_cubeStokesY (m p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    -Laplacian.laplacian (cubeStokesY m p) ξ =
      ((m : ℝ) ^ 2 + (p : ℝ) ^ 2) • cubeStokesY m p ξ := by
  rw [cubeStokesY_eq_modalField, neg_laplacian_modalField]; simp

/-- Pointwise Helmholtz identity $-\Delta Z_{m,n,0}(\xi) = (m^2 + n^2) Z_{m,n,0}(\xi)$ on
$\mathbb{R}^3$. -/
theorem neg_laplacian_cubeStokesZ (m n : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    -Laplacian.laplacian (cubeStokesZ m n) ξ =
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) • cubeStokesZ m n ξ := by
  rw [cubeStokesZ_eq_modalField, neg_laplacian_modalField]; simp

/-- Pointwise Helmholtz identity $-\Delta V_{m,n,p}(\xi) = (m^2 + n^2 + p^2) V_{m,n,p}(\xi)$ on
$\mathbb{R}^3$. -/
theorem neg_laplacian_cubeStokesV (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    -Laplacian.laplacian (cubeStokesV m n p) ξ =
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) • cubeStokesV m n p ξ := by
  rw [cubeStokesV_eq_modalField, neg_laplacian_modalField]

/-- Pointwise Helmholtz identity $-\Delta W_{m,n,p}(\xi) = (m^2 + n^2 + p^2) W_{m,n,p}(\xi)$ on
$\mathbb{R}^3$. -/
theorem neg_laplacian_cubeStokesW (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    -Laplacian.laplacian (cubeStokesW m n p) ξ =
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) • cubeStokesW m n p ξ := by
  rw [cubeStokesW_eq_modalField, neg_laplacian_modalField]

/-- Pointwise incompressibility $\mathrm{div}\,X_{0,n,p}(\xi) = 0$ on $\mathbb{R}^3$. -/
theorem spatialDiv_cubeStokesX (n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (cubeStokesX n p) ξ = 0 := by
  rw [cubeStokesX_eq_modalField]; exact spatialDiv_modalField (by ring) ξ

/-- Pointwise incompressibility $\mathrm{div}\,Y_{m,0,p}(\xi) = 0$ on $\mathbb{R}^3$. -/
theorem spatialDiv_cubeStokesY (m p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (cubeStokesY m p) ξ = 0 := by
  rw [cubeStokesY_eq_modalField]; exact spatialDiv_modalField (by ring) ξ

/-- Pointwise incompressibility $\mathrm{div}\,Z_{m,n,0}(\xi) = 0$ on $\mathbb{R}^3$. -/
theorem spatialDiv_cubeStokesZ (m n : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (cubeStokesZ m n) ξ = 0 := by
  rw [cubeStokesZ_eq_modalField]; exact spatialDiv_modalField (by ring) ξ

/-- Pointwise incompressibility $\mathrm{div}\,V_{m,n,p}(\xi) = 0$ on $\mathbb{R}^3$. -/
theorem spatialDiv_cubeStokesV (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (cubeStokesV m n p) ξ = 0 := by
  rw [cubeStokesV_eq_modalField]; exact spatialDiv_modalField (by ring) ξ

/-- Pointwise incompressibility $\mathrm{div}\,W_{m,n,p}(\xi) = 0$ on $\mathbb{R}^3$. -/
theorem spatialDiv_cubeStokesW (m n p : ℕ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (cubeStokesW m n p) ξ = 0 := by
  rw [cubeStokesW_eq_modalField]; exact spatialDiv_modalField (by ring) ξ

/-- Every mode $X_{0,n,p}$ satisfies the Navier slip boundary conditions on $(0, \pi)^3$. -/
theorem satisfiesCubeNavierBoundary_cubeStokesX (n p : ℕ) :
    SatisfiesCubeNavierBoundary (cubeStokesX n p) := by
  rw [cubeStokesX_eq_modalField]; exact satisfiesCubeNavierBoundary_modalField _ _ _ _ _ _

/-- Every mode $Y_{m,0,p}$ satisfies the Navier slip boundary conditions on $(0, \pi)^3$. -/
theorem satisfiesCubeNavierBoundary_cubeStokesY (m p : ℕ) :
    SatisfiesCubeNavierBoundary (cubeStokesY m p) := by
  rw [cubeStokesY_eq_modalField]; exact satisfiesCubeNavierBoundary_modalField _ _ _ _ _ _

/-- Every mode $Z_{m,n,0}$ satisfies the Navier slip boundary conditions on $(0, \pi)^3$. -/
theorem satisfiesCubeNavierBoundary_cubeStokesZ (m n : ℕ) :
    SatisfiesCubeNavierBoundary (cubeStokesZ m n) := by
  rw [cubeStokesZ_eq_modalField]; exact satisfiesCubeNavierBoundary_modalField _ _ _ _ _ _

/-- Every mode $V_{m,n,p}$ satisfies the Navier slip boundary conditions on $(0, \pi)^3$. -/
theorem satisfiesCubeNavierBoundary_cubeStokesV (m n p : ℕ) :
    SatisfiesCubeNavierBoundary (cubeStokesV m n p) := by
  rw [cubeStokesV_eq_modalField]; exact satisfiesCubeNavierBoundary_modalField _ _ _ _ _ _

/-- Every mode $W_{m,n,p}$ satisfies the Navier slip boundary conditions on $(0, \pi)^3$. -/
theorem satisfiesCubeNavierBoundary_cubeStokesW (m n p : ℕ) :
    SatisfiesCubeNavierBoundary (cubeStokesW m n p) := by
  rw [cubeStokesW_eq_modalField]; exact satisfiesCubeNavierBoundary_modalField _ _ _ _ _ _

private lemma piCube_vec3 {t₀ t₁ t₂ : ℝ}
    (h₀ : 0 < t₀ ∧ t₀ < Real.pi) (h₁ : 0 < t₁ ∧ t₁ < Real.pi) (h₂ : 0 < t₂ ∧ t₂ < Real.pi) :
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![t₀, t₁, t₂] : EuclideanSpace ℝ (Fin 3)) ∈ piCube :=
  (mem_piCube_iff _).2 fun i ↦ by fin_cases i <;> assumption

private lemma pi_div_two_mem_Ioo : 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi :=
  ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

/-- Interior non-vanishing of $X_{0,n,p}$ on $(0, \pi)^3$ when $n, p \ge 1$. -/
theorem exists_mem_piCube_cubeStokesX_ne_zero {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    ∃ ξ ∈ piCube, cubeStokesX n p ξ ≠ 0 := by
  refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.pi / 2, Real.pi / (2 * (n : ℝ)), Real.pi / (4 * (p : ℝ))],
    piCube_vec3 pi_div_two_mem_Ioo (pi_div_nat_mem_Ioo hn (by norm_num))
      (pi_div_nat_mem_Ioo hp (by norm_num)), fun h0 ↦ ?_⟩
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
  simp only [PiLp.zero_apply, cubeStokesX_apply_one] at hc1; dsimp at hc1
  rw [sin_mul_pi_div_two hn, mul_one] at hc1
  have hcos := cos_mul_pi_div_four_pos hp
  linarith [show 0 < 2 / Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
    ((p : ℝ) * Real.cos ((p : ℝ) * (Real.pi / (4 * (p : ℝ))))) by positivity]

/-- Interior non-vanishing of $Y_{m,0,p}$ on $(0, \pi)^3$ when $m, p \ge 1$. -/
theorem exists_mem_piCube_cubeStokesY_ne_zero {m p : ℕ} (hm : 0 < m) (hp : 0 < p) :
    ∃ ξ ∈ piCube, cubeStokesY m p ξ ≠ 0 := by
  refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.pi / (2 * (m : ℝ)), Real.pi / 2, Real.pi / (4 * (p : ℝ))],
    piCube_vec3 (pi_div_nat_mem_Ioo hm (by norm_num)) pi_div_two_mem_Ioo
      (pi_div_nat_mem_Ioo hp (by norm_num)), fun h0 ↦ ?_⟩
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ -(v 0)) h0
  simp only [PiLp.zero_apply, neg_zero, cubeStokesY_apply_zero] at hc0; dsimp at hc0
  rw [sin_mul_pi_div_two hm, mul_one] at hc0
  have hcos := cos_mul_pi_div_four_pos hp
  linarith [show 0 < 2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
    ((p : ℝ) * Real.cos ((p : ℝ) * (Real.pi / (4 * (p : ℝ))))) by positivity]

/-- Interior non-vanishing of $Z_{m,n,0}$ on $(0, \pi)^3$ when $m, n \ge 1$. -/
theorem exists_mem_piCube_cubeStokesZ_ne_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ ξ ∈ piCube, cubeStokesZ m n ξ ≠ 0 := by
  refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.pi / (2 * (m : ℝ)), Real.pi / (4 * (n : ℝ)), Real.pi / 2],
    piCube_vec3 (pi_div_nat_mem_Ioo hm (by norm_num)) (pi_div_nat_mem_Ioo hn (by norm_num))
      pi_div_two_mem_Ioo, fun h0 ↦ ?_⟩
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
  simp only [PiLp.zero_apply, cubeStokesZ_apply_zero] at hc0; dsimp at hc0
  rw [sin_mul_pi_div_two hm, mul_one] at hc0
  have hcos := cos_mul_pi_div_four_pos hn
  linarith [show 0 < 2 / Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
    ((n : ℝ) * Real.cos ((n : ℝ) * (Real.pi / (4 * (n : ℝ))))) by positivity]

/-- Interior non-vanishing of $V_{m,n,p}$ on $(0, \pi)^3$ when $m, n, p \ge 1$. -/
theorem exists_mem_piCube_cubeStokesV_ne_zero {m n p : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    ∃ ξ ∈ piCube, cubeStokesV m n p ξ ≠ 0 := by
  refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.pi / (4 * (m : ℝ)), Real.pi / (2 * (n : ℝ)), Real.pi / (4 * (p : ℝ))],
    piCube_vec3 (pi_div_nat_mem_Ioo hm (by norm_num)) (pi_div_nat_mem_Ioo hn (by norm_num))
      (pi_div_nat_mem_Ioo hp (by norm_num)), fun h0 ↦ ?_⟩
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
  simp only [PiLp.zero_apply, cubeStokesV_apply_one] at hc1; dsimp at hc1
  rw [sin_mul_pi_div_two hn, mul_one] at hc1
  have hcos0 := cos_mul_pi_div_four_pos hm
  have hcos2 := cos_mul_pi_div_four_pos hp
  linarith [show 0 < 2 * Real.sqrt 2 * Real.cos ((m : ℝ) * (Real.pi / (4 * (m : ℝ)))) /
    Real.sqrt (Real.pi ^ 3 * ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
    ((p : ℝ) * Real.cos ((p : ℝ) * (Real.pi / (4 * (p : ℝ))))) by positivity]

/-- Interior non-vanishing of $W_{m,n,p}$ on $(0, \pi)^3$ when $m, n, p \ge 1$. -/
theorem exists_mem_piCube_cubeStokesW_ne_zero {m n p : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    ∃ ξ ∈ piCube, cubeStokesW m n p ξ ≠ 0 := by
  refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.pi / (2 * (m : ℝ)), Real.pi / (4 * (n : ℝ)), Real.pi / (4 * (p : ℝ))],
    piCube_vec3 (pi_div_nat_mem_Ioo hm (by norm_num)) (pi_div_nat_mem_Ioo hn (by norm_num))
      (pi_div_nat_mem_Ioo hp (by norm_num)), fun h0 ↦ ?_⟩
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
  simp only [PiLp.zero_apply, cubeStokesW_apply_zero] at hc0; dsimp at hc0
  rw [sin_mul_pi_div_two hm, mul_one] at hc0
  have hcos1 := cos_mul_pi_div_four_pos hn
  have hcos2 := cos_mul_pi_div_four_pos hp
  linarith [show 0 < 2 * Real.sqrt 2 /
    Real.sqrt (Real.pi ^ 3 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) *
      ((n : ℝ) ^ 2 + (p : ℝ) ^ 2)) *
    (((n : ℝ) ^ 2 + (p : ℝ) ^ 2) * Real.cos ((n : ℝ) * (Real.pi / (4 * (n : ℝ)))) *
      Real.cos ((p : ℝ) * (Real.pi / (4 * (p : ℝ))))) by positivity]

/-- For $n, p \ge 1$, $(X_{0,n,p}, n^2 + p^2)$ is a classical Stokes–Navier eigenpair on
$(0, \pi)^3$. -/
theorem isClassicalCubeNavierStokesEigenpair_cubeStokesX {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    IsClassicalCubeNavierStokesEigenpair (cubeStokesX n p) ((n : ℝ) ^ 2 + (p : ℝ) ^ 2) :=
  ⟨(contDiff_cubeStokesX n p).of_le (by simp), exists_mem_piCube_cubeStokesX_ne_zero hn hp,
   fun ξ _ ↦ neg_laplacian_cubeStokesX n p ξ, fun ξ _ ↦ spatialDiv_cubeStokesX n p ξ,
   satisfiesCubeNavierBoundary_cubeStokesX n p⟩

/-- For $m, p \ge 1$, $(Y_{m,0,p}, m^2 + p^2)$ is a classical Stokes–Navier eigenpair on
$(0, \pi)^3$. -/
theorem isClassicalCubeNavierStokesEigenpair_cubeStokesY {m p : ℕ} (hm : 0 < m) (hp : 0 < p) :
    IsClassicalCubeNavierStokesEigenpair (cubeStokesY m p) ((m : ℝ) ^ 2 + (p : ℝ) ^ 2) :=
  ⟨(contDiff_cubeStokesY m p).of_le (by simp), exists_mem_piCube_cubeStokesY_ne_zero hm hp,
   fun ξ _ ↦ neg_laplacian_cubeStokesY m p ξ, fun ξ _ ↦ spatialDiv_cubeStokesY m p ξ,
   satisfiesCubeNavierBoundary_cubeStokesY m p⟩

/-- For $m, n \ge 1$, $(Z_{m,n,0}, m^2 + n^2)$ is a classical Stokes–Navier eigenpair on
$(0, \pi)^3$. -/
theorem isClassicalCubeNavierStokesEigenpair_cubeStokesZ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsClassicalCubeNavierStokesEigenpair (cubeStokesZ m n) ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) :=
  ⟨(contDiff_cubeStokesZ m n).of_le (by simp), exists_mem_piCube_cubeStokesZ_ne_zero hm hn,
   fun ξ _ ↦ neg_laplacian_cubeStokesZ m n ξ, fun ξ _ ↦ spatialDiv_cubeStokesZ m n ξ,
   satisfiesCubeNavierBoundary_cubeStokesZ m n⟩

/-- For $m, n, p \ge 1$, $(V_{m,n,p}, m^2 + n^2 + p^2)$ is a classical Stokes–Navier eigenpair on
$(0, \pi)^3$. -/
theorem isClassicalCubeNavierStokesEigenpair_cubeStokesV {m n p : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    IsClassicalCubeNavierStokesEigenpair (cubeStokesV m n p)
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) :=
  ⟨(contDiff_cubeStokesV m n p).of_le (by simp), exists_mem_piCube_cubeStokesV_ne_zero hm hn hp,
   fun ξ _ ↦ neg_laplacian_cubeStokesV m n p ξ, fun ξ _ ↦ spatialDiv_cubeStokesV m n p ξ,
   satisfiesCubeNavierBoundary_cubeStokesV m n p⟩

/-- For $m, n, p \ge 1$, $(W_{m,n,p}, m^2 + n^2 + p^2)$ is a classical Stokes–Navier eigenpair on
$(0, \pi)^3$. -/
theorem isClassicalCubeNavierStokesEigenpair_cubeStokesW {m n p : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    IsClassicalCubeNavierStokesEigenpair (cubeStokesW m n p)
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (p : ℝ) ^ 2) :=
  ⟨(contDiff_cubeStokesW m n p).of_le (by simp), exists_mem_piCube_cubeStokesW_ne_zero hm hn hp,
   fun ξ _ ↦ neg_laplacian_cubeStokesW m n p ξ, fun ξ _ ↦ spatialDiv_cubeStokesW m n p ξ,
   satisfiesCubeNavierBoundary_cubeStokesW m n p⟩

end ExplicitModes

/-! ### Unified Countable Mode Index `CubeStokesMode` -/

/-- Unified countable mode index for the five positive-frequency Falocchi–Gazzola Stokes–Navier
mode families on $(0, \pi)^3$, where `m, n, p : ℕ` encode positive frequencies `m + 1, n + 1,
p + 1 ≥ 1`. -/
inductive CubeStokesMode : Type
  /-- Planar mode index $(n + 1, p + 1)$ for $X_{0, n+1, p+1}$. -/
  | modeX (n p : ℕ)
  /-- Planar mode index $(m + 1, p + 1)$ for $Y_{m+1, 0, p+1}$. -/
  | modeY (m p : ℕ)
  /-- Planar mode index $(m + 1, n + 1)$ for $Z_{m+1, n+1, 0}$. -/
  | modeZ (m n : ℕ)
  /-- Three-dimensional mode index $(m + 1, n + 1, p + 1)$ for $V_{m+1, n+1, p+1}$. -/
  | modeV (m n p : ℕ)
  /-- Three-dimensional mode index $(m + 1, n + 1, p + 1)$ for $W_{m+1, n+1, p+1}$. -/
  | modeW (m n p : ℕ)
  deriving DecidableEq

/-- The mode index `CubeStokesMode` is countably infinite. -/
instance instInfiniteCubeStokesMode : Infinite CubeStokesMode :=
  Infinite.of_injective (fun n : ℕ ↦ CubeStokesMode.modeX n 0) fun _ _ h ↦ by injection h

namespace CubeStokesMode

/-- Pointwise vector-field evaluation $\Phi_k : \mathbb{R}^3 \to \mathbb{R}^3$ associated with a
mode index $k \in \mathrm{CubeStokesMode}$. -/
def eval : CubeStokesMode → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | modeX n p => cubeStokesX (n + 1) (p + 1)
  | modeY m p => cubeStokesY (m + 1) (p + 1)
  | modeZ m n => cubeStokesZ (m + 1) (n + 1)
  | modeV m n p => cubeStokesV (m + 1) (n + 1) (p + 1)
  | modeW m n p => cubeStokesW (m + 1) (n + 1) (p + 1)

theorem eval_def (k : CubeStokesMode) :
    k.eval = match k with
      | modeX n p => cubeStokesX (n + 1) (p + 1)
      | modeY m p => cubeStokesY (m + 1) (p + 1)
      | modeZ m n => cubeStokesZ (m + 1) (n + 1)
      | modeV m n p => cubeStokesV (m + 1) (n + 1) (p + 1)
      | modeW m n p => cubeStokesW (m + 1) (n + 1) (p + 1) := by rfl

@[simp, grind =]
theorem eval_modeX (n p : ℕ) : (modeX n p).eval = cubeStokesX (n + 1) (p + 1) := by rfl

@[simp, grind =]
theorem eval_modeY (m p : ℕ) : (modeY m p).eval = cubeStokesY (m + 1) (p + 1) := by rfl

@[simp, grind =]
theorem eval_modeZ (m n : ℕ) : (modeZ m n).eval = cubeStokesZ (m + 1) (n + 1) := by rfl

@[simp, grind =]
theorem eval_modeV (m n p : ℕ) : (modeV m n p).eval = cubeStokesV (m + 1) (n + 1) (p + 1) := by rfl

@[simp, grind =]
theorem eval_modeW (m n p : ℕ) : (modeW m n p).eval = cubeStokesW (m + 1) (n + 1) (p + 1) := by rfl

/-- Stokes–Navier eigenvalue $\Lambda_k \ge 2$ associated with $k \in \mathrm{CubeStokesMode}$. -/
def eigenvalue : CubeStokesMode → ℝ
  | modeX n p => ((n + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2
  | modeY m p => ((m + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2
  | modeZ m n => ((m + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2
  | modeV m n p => ((m + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2
  | modeW m n p => ((m + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2

theorem eigenvalue_def (k : CubeStokesMode) :
    k.eigenvalue = match k with
      | modeX n p => ((n + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2
      | modeY m p => ((m + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2
      | modeZ m n => ((m + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2
      | modeV m n p => ((m + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2
      | modeW m n p => ((m + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2 := by
  rfl

@[simp, grind =]
theorem eigenvalue_modeX (n p : ℕ) :
    (modeX n p).eigenvalue = ((n + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem eigenvalue_modeY (m p : ℕ) :
    (modeY m p).eigenvalue = ((m + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem eigenvalue_modeZ (m n : ℕ) :
    (modeZ m n).eigenvalue = ((m + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem eigenvalue_modeV (m n p : ℕ) :
    (modeV m n p).eigenvalue =
      ((m + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem eigenvalue_modeW (m n p : ℕ) :
    (modeW m n p).eigenvalue =
      ((m + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 + ((p + 1 : ℕ) : ℝ) ^ 2 := by rfl

private lemma one_le_succ_sq (a : ℕ) : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
  nlinarith

private lemma natCast_le_succ_sq (a : ℕ) : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ 2 := by
  push_cast; nlinarith

/-- Every mode eigenvalue satisfies $2 \le \Lambda_k$ (in fact $3 \le \Lambda_k$ on `modeV` and
`modeW`). -/
theorem two_le_eigenvalue (k : CubeStokesMode) : 2 ≤ k.eigenvalue := by
  cases k with
  | modeX n p => rw [eigenvalue_modeX]; linarith [one_le_succ_sq n, one_le_succ_sq p]
  | modeY m p => rw [eigenvalue_modeY]; linarith [one_le_succ_sq m, one_le_succ_sq p]
  | modeZ m n => rw [eigenvalue_modeZ]; linarith [one_le_succ_sq m, one_le_succ_sq n]
  | modeV m n p =>
      rw [eigenvalue_modeV]; linarith [one_le_succ_sq m, one_le_succ_sq n, one_le_succ_sq p]
  | modeW m n p =>
      rw [eigenvalue_modeW]; linarith [one_le_succ_sq m, one_le_succ_sq n, one_le_succ_sq p]

/-- Every mode eigenvalue is strictly positive. -/
theorem eigenvalue_pos (k : CubeStokesMode) : 0 < k.eigenvalue :=
  lt_of_lt_of_le two_pos (two_le_eigenvalue k)

/-- Every indexed mode `k.eval` is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_eval (k : CubeStokesMode) : ContDiff ℝ ∞ k.eval := by
  cases k with
  | modeX n p => exact contDiff_cubeStokesX _ _
  | modeY m p => exact contDiff_cubeStokesY _ _
  | modeZ m n => exact contDiff_cubeStokesZ _ _
  | modeV m n p => exact contDiff_cubeStokesV _ _ _
  | modeW m n p => exact contDiff_cubeStokesW _ _ _

/-- Pointwise Helmholtz identity $-\Delta(k.\mathrm{eval})(\xi) = k.\mathrm{eigenvalue} \cdot
k.\mathrm{eval}(\xi)$ on $\mathbb{R}^3$. -/
theorem neg_laplacian_eval (k : CubeStokesMode) (ξ : EuclideanSpace ℝ (Fin 3)) :
    -Laplacian.laplacian k.eval ξ = k.eigenvalue • k.eval ξ := by
  cases k with
  | modeX n p => exact neg_laplacian_cubeStokesX _ _ ξ
  | modeY m p => exact neg_laplacian_cubeStokesY _ _ ξ
  | modeZ m n => exact neg_laplacian_cubeStokesZ _ _ ξ
  | modeV m n p => exact neg_laplacian_cubeStokesV _ _ _ ξ
  | modeW m n p => exact neg_laplacian_cubeStokesW _ _ _ ξ

/-- Pointwise divergence-freeness $\mathrm{div}(k.\mathrm{eval})(\xi) = 0$ on $\mathbb{R}^3$. -/
theorem spatialDiv_eval (k : CubeStokesMode) (ξ : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv k.eval ξ = 0 := by
  cases k with
  | modeX n p => exact spatialDiv_cubeStokesX _ _ ξ
  | modeY m p => exact spatialDiv_cubeStokesY _ _ ξ
  | modeZ m n => exact spatialDiv_cubeStokesZ _ _ ξ
  | modeV m n p => exact spatialDiv_cubeStokesV _ _ _ ξ
  | modeW m n p => exact spatialDiv_cubeStokesW _ _ _ ξ

/-- Every indexed mode `k.eval` satisfies the Navier slip boundary conditions on $(0, \pi)^3$. -/
theorem satisfiesCubeNavierBoundary_eval (k : CubeStokesMode) :
    SatisfiesCubeNavierBoundary k.eval := by
  cases k with
  | modeX n p => exact satisfiesCubeNavierBoundary_cubeStokesX _ _
  | modeY m p => exact satisfiesCubeNavierBoundary_cubeStokesY _ _
  | modeZ m n => exact satisfiesCubeNavierBoundary_cubeStokesZ _ _
  | modeV m n p => exact satisfiesCubeNavierBoundary_cubeStokesV _ _ _
  | modeW m n p => exact satisfiesCubeNavierBoundary_cubeStokesW _ _ _

/-- Every indexed pair `(k.eval, k.eigenvalue)` is a classical Stokes–Navier eigenpair on
$(0, \pi)^3$. -/
theorem isClassicalCubeNavierStokesEigenpair_eval (k : CubeStokesMode) :
    IsClassicalCubeNavierStokesEigenpair k.eval k.eigenvalue := by
  cases k with
  | modeX n p =>
      exact isClassicalCubeNavierStokesEigenpair_cubeStokesX (Nat.succ_pos n) (Nat.succ_pos p)
  | modeY m p =>
      exact isClassicalCubeNavierStokesEigenpair_cubeStokesY (Nat.succ_pos m) (Nat.succ_pos p)
  | modeZ m n =>
      exact isClassicalCubeNavierStokesEigenpair_cubeStokesZ (Nat.succ_pos m) (Nat.succ_pos n)
  | modeV m n p =>
      exact isClassicalCubeNavierStokesEigenpair_cubeStokesV
        (Nat.succ_pos m) (Nat.succ_pos n) (Nat.succ_pos p)
  | modeW m n p =>
      exact isClassicalCubeNavierStokesEigenpair_cubeStokesW
        (Nat.succ_pos m) (Nat.succ_pos n) (Nat.succ_pos p)

/-- For every real threshold $R \in \mathbb{R}$, only finitely many modes
$k \in \mathrm{CubeStokesMode}$ satisfy $k.\mathrm{eigenvalue} \le R$. -/
theorem finite_setOf_eigenvalue_le (R : ℝ) :
    {k : CubeStokesMode | k.eigenvalue ≤ R}.Finite := by
  classical
  let M : ℕ := Nat.floor (max R 0)
  let S2 : Finset (ℕ × ℕ) := Finset.Iic M ×ˢ Finset.Iic M
  let S3 : Finset (ℕ × ℕ × ℕ) := Finset.Iic M ×ˢ Finset.Iic M ×ˢ Finset.Iic M
  let F : Finset CubeStokesMode :=
    S2.image (fun q ↦ modeX q.1 q.2) ∪ S2.image (fun q ↦ modeY q.1 q.2) ∪
      S2.image (fun q ↦ modeZ q.1 q.2) ∪ S3.image (fun q ↦ modeV q.1 q.2.1 q.2.2) ∪
      S3.image (fun q ↦ modeW q.1 q.2.1 q.2.2)
  have hle_M : ∀ {a : ℕ}, ((a + 1 : ℕ) : ℝ) ^ 2 ≤ R → a ∈ Finset.Iic M := fun {a} ha ↦
    Finset.mem_Iic.2 (Nat.le_floor ((natCast_le_succ_sq a).trans (ha.trans (le_max_left R 0))))
  refine F.finite_toSet.subset fun k (hk : k.eigenvalue ≤ R) ↦ ?_
  rw [Finset.mem_coe]
  cases k with
  | modeX n p =>
      rw [eigenvalue_modeX] at hk
      simp only [F, Finset.mem_union]; left; left; left; left
      exact Finset.mem_image.2 ⟨(n, p), Finset.mem_product.2
        ⟨hle_M (by linarith [sq_nonneg ((p + 1 : ℕ) : ℝ)]),
         hle_M (by linarith [sq_nonneg ((n + 1 : ℕ) : ℝ)])⟩, rfl⟩
  | modeY m p =>
      rw [eigenvalue_modeY] at hk
      simp only [F, Finset.mem_union]; left; left; left; right
      exact Finset.mem_image.2 ⟨(m, p), Finset.mem_product.2
        ⟨hle_M (by linarith [sq_nonneg ((p + 1 : ℕ) : ℝ)]),
         hle_M (by linarith [sq_nonneg ((m + 1 : ℕ) : ℝ)])⟩, rfl⟩
  | modeZ m n =>
      rw [eigenvalue_modeZ] at hk
      simp only [F, Finset.mem_union]; left; left; right
      exact Finset.mem_image.2 ⟨(m, n), Finset.mem_product.2
        ⟨hle_M (by linarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]),
         hle_M (by linarith [sq_nonneg ((m + 1 : ℕ) : ℝ)])⟩, rfl⟩
  | modeV m n p =>
      rw [eigenvalue_modeV] at hk
      simp only [F, Finset.mem_union]; left; right
      exact Finset.mem_image.2 ⟨(m, n, p), Finset.mem_product.2
        ⟨hle_M (by linarith [sq_nonneg ((n + 1 : ℕ) : ℝ), sq_nonneg ((p + 1 : ℕ) : ℝ)]),
         Finset.mem_product.2
           ⟨hle_M (by linarith [sq_nonneg ((m + 1 : ℕ) : ℝ), sq_nonneg ((p + 1 : ℕ) : ℝ)]),
            hle_M (by linarith [sq_nonneg ((m + 1 : ℕ) : ℝ), sq_nonneg ((n + 1 : ℕ) : ℝ)])⟩⟩, rfl⟩
  | modeW m n p =>
      rw [eigenvalue_modeW] at hk
      simp only [F, Finset.mem_union]; right
      exact Finset.mem_image.2 ⟨(m, n, p), Finset.mem_product.2
        ⟨hle_M (by linarith [sq_nonneg ((n + 1 : ℕ) : ℝ), sq_nonneg ((p + 1 : ℕ) : ℝ)]),
         Finset.mem_product.2
           ⟨hle_M (by linarith [sq_nonneg ((m + 1 : ℕ) : ℝ), sq_nonneg ((p + 1 : ℕ) : ℝ)]),
            hle_M (by linarith [sq_nonneg ((m + 1 : ℕ) : ℝ), sq_nonneg ((n + 1 : ℕ) : ℝ)])⟩⟩, rfl⟩

end CubeStokesMode

end PaperLib.PDE

end
