module

public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import PaperLib.Optimization.Control.ApproximateControllability.Abstract

import PaperLib.Analysis.Analytic.ExponentialDirichlet
import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.Analysis.PDE.EllipticAnalytic.MorreyNirenberg

/-!
# Approximate Controllability of the Dirichlet Heat Equation

This module applies abstract Hilbert-space observability duality and exponential Dirichlet series
uniqueness to establish approximate controllability of the homogeneous Dirichlet heat equation
$$z_t = \Delta z + B u \quad \text{in } \Omega \times (0, T), \qquad z = 0 \quad \text{on }
\partial \Omega \times (0, T),$$
driven by `TauCeti.PDE.dirichletSemigroupL2 Ω` on $L^2(\Omega)$ with either locally distributed
controls $B = \mathbf{1}_\omega \cdot$ or lumped scalar controls $B c = c \mathbf{1}_\omega$.

## Main definitions

* `PaperLib.Optimization.Control.ApproximateControllability.dirichletLaplacianEigenspace`:
  weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenspace of $-\Delta$ at eigenvalue $\kappa$.
* `PaperLib.Optimization.Control.ApproximateControllability.IsSimpleDirichletSpectrum`:
  spectral simplicity predicate requiring every eigenspace to lie in a 1-dimensional span.
* `PaperLib.Optimization.Control.ApproximateControllability.indicatorMulL2`:
  distributed indicator multiplication operator $f \mapsto \mathbf{1}_\omega f$ on $L^2(\Omega)$.
* `PaperLib.Optimization.Control.ApproximateControllability.indicatorL2`,
  `PaperLib.Optimization.Control.ApproximateControllability.lumpedControlOp`:
  indicator element $\mathbf{1}_\omega \in L^2(\Omega)$ and lumped scalar control operator
  $r \mapsto r \cdot \mathbf{1}_\omega$.

## Main results

* `mem_dirichletLaplacianEigenspace_iff`, `isSimpleDirichletSpectrum_def`,
  `isSimpleDirichletSpectrum_iff`, `isSimpleDirichletSpectrum_iff_strictMono`,
  `exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_strictMono`:
  membership, simplicity characterization via strict eigenvalue monotonicity, and existence of a
  strictly monotone orthonormal Dirichlet eigenbasis.
* `indicatorMulL2_def`, `coeFn_indicatorMulL2`, `norm_indicatorMulL2_le`,
  `isSelfAdjoint_indicatorMulL2`, `adjoint_indicatorMulL2`, `indicatorL2_def`,
  `coeFn_indicatorL2`, `inner_indicatorL2_eq_setIntegral`,
  `inner_indicatorL2_eq_setIntegral_of_subset`, `lumpedControlOp_def`, `lumpedControlOp_apply`,
  `adjoint_lumpedControlOp_apply`, `adjoint_lumpedControlOp_apply_eq_setIntegral`:
  a.e. representatives, contraction/self-adjointness properties, and Hilbert-space adjoint
  formulas for distributed and lumped control operators.
* `measure_pos_of_nonempty_isOpen`,
  `indicatorMulL2_ne_zero_of_mem_dirichletLaplacianEigenspace`,
  `indicatorMulL2_ne_zero_of_mem_dirichletLaplacianEigenspace_of_isOpen`:
  unique continuation for nonzero weak Dirichlet eigenfunctions on connected domains.
* `isSelfAdjoint_dirichletSemigroupL2`, `dirichletSemigroupL2_hilbertAdjoint`,
  `isApproximatelyControllable_dirichletSemigroupL2_distributed`,
  `isApproximatelyControllable_dirichletSemigroupL2_distributed_of_isOpen`,
  `isApproximatelyControllable_dirichletSemigroupL2_lumped_iff`,
  `mem_unobservableSubspace_dirichletSemigroupL2_lumped_iff`,
  `unobservableSubspaceOn_dirichletSemigroupL2_lumped_le`,
  `isApproximatelyControllable_dirichletSemigroupL2_lumped_orthogonal`,
  `isApproximatelyControllable_dirichletSemigroupL2_lumped_iff_eigenspace`,
  `unobservableSubspaceOn_dirichletSemigroupL2_lumped_le_of_isSimple`,
  `isApproximatelyControllable_dirichletSemigroupL2_lumped_orthogonal_of_isSimple`:
  self-adjointness of the Dirichlet heat semigroup, distributed approximate controllability, and
  modal / eigenspace / orthogonal-complement criteria for lumped controls.

All public declarations live in namespace
`PaperLib.Optimization.Control.ApproximateControllability`.

## References

* M. Tucsnak and G. Weiss, *Observation and Control for Operator Semigroups*, Birkhäuser, 2009.
  doi:10.1007/978-3-7643-8994-9.
* R. F. Curtain and H. Zwart, *An Introduction to Infinite-Dimensional Linear Systems Theory*,
  Springer, 1995. doi:10.1007/978-1-4612-4224-6.
* J.-L. Lions, *Exact Controllability, Stabilization and Perturbations for Distributed Systems*,
  SIAM Review 30(1) (1988), 1–68. doi:10.1137/1030001.
* H. O. Fattorini, *Boundary Control Systems*, SIAM Journal on Control 6(3) (1968), 349–385.
  doi:10.1137/0306025.
* R. Triggiani, *Controllability and Observability in Banach Space with Bounded Operators*,
  SIAM Journal on Control 13(2) (1975), 462–491. doi:10.1137/0313028.

## Tags

approximate controllability, Dirichlet heat equation, Dirichlet Laplacian, unique continuation,
exponential Dirichlet series, observability duality
-/

public section

noncomputable section

namespace PaperLib.Optimization.Control.ApproximateControllability

open Bornology ContinuousLinearMap Filter _root_.MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal _root_.Real

/-! ### Dirichlet Laplacian eigenspaces and simplicity of the spectrum -/

section EigenspaceAndSimplicity

section EigenspacePrivate

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (κ : ℝ)

private lemma dirichletLaplacianEigenspace_zero_mem :
    ∃ u : W1p0 volume Ω 2, W1p.value (u : W1p volume Ω 2) = 0 ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          κ * ⟪(0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
            W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  refine ⟨0, by rw [← W1p0.valueL_apply, map_zero], fun v ↦ ?_⟩
  rw [Submodule.coe_zero, energyFormH1_zero_left, inner_zero_left, mul_zero]

private lemma dirichletLaplacianEigenspace_add_mem
    {f₁ f₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf₁ : ∃ u : W1p0 volume Ω 2, W1p.value (u : W1p volume Ω 2) = f₁ ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          κ * ⟪f₁, W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (hf₂ : ∃ u : W1p0 volume Ω 2, W1p.value (u : W1p volume Ω 2) = f₂ ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          κ * ⟪f₂, W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ u : W1p0 volume Ω 2, W1p.value (u : W1p volume Ω 2) = f₁ + f₂ ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          κ * ⟪f₁ + f₂, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  rcases hf₁ with ⟨u₁, hu₁_val, hu₁_eig⟩
  rcases hf₂ with ⟨u₂, hu₂_val, hu₂_eig⟩
  refine ⟨u₁ + u₂, ?_, fun v ↦ ?_⟩
  · rw [← W1p0.valueL_apply, map_add, W1p0.valueL_apply, W1p0.valueL_apply, hu₁_val, hu₂_val]
  have hcoeff : MemLp
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        energyIntegrand ((fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x)
          ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
          ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x))
      ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa only [Pi.zero_apply] using
      memLp_top_const (energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) 0 0)
  have hadd := energyFormH1_add_left hcoeff (u₁ : W1p volume Ω 2)
    (v : W1p volume Ω 2) (u₂ : W1p volume Ω 2)
  rw [Submodule.coe_add, hadd, hu₁_eig v, hu₂_eig v, inner_add_left, mul_add]

private lemma dirichletLaplacianEigenspace_smul_mem (c : ℝ)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : ∃ u : W1p0 volume Ω 2, W1p.value (u : W1p volume Ω 2) = f ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          κ * ⟪f, W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    ∃ u : W1p0 volume Ω 2, W1p.value (u : W1p volume Ω 2) = c • f ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          κ * ⟪c • f, W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
  rcases hf with ⟨u, hu_val, hu_eig⟩
  let cu : W1p0 volume Ω 2 :=
    ⟨c • (u : W1p volume Ω 2), (w1p0Submodule volume Ω 2).toSubmodule.smul_mem c u.2⟩
  refine ⟨cu, ?_, fun v ↦ ?_⟩
  · change W1p.value (c • (u : W1p volume Ω 2)) = c • f
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, hu_val]
  · have hsm := energyFormH1_smul_left (mu := volume) (Omega := Ω) (fun _ ↦ 1) 0 0 c
      (u : W1p volume Ω 2) (v : W1p volume Ω 2)
    change energyFormH1 (fun _ ↦ 1) 0 0 (c • (u : W1p volume Ω 2)) (v : W1p volume Ω 2) = _
    rw [hsm, hu_eig v, real_inner_smul_left]; ring

end EigenspacePrivate

/-- The weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenspace for $-\Delta$ at eigenvalue $\kappa$,
consisting of all $f \in L^2(\Omega)$ admitting $u \in W^{1,2}_0(\Omega)$ with value $f$ and
$\int_\Omega \nabla u \cdot \nabla v = \kappa \langle f, v \rangle_{L^2(\Omega)}$ for all
$v \in W^{1,2}_0(\Omega)$. -/
def dirichletLaplacianEigenspace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (κ : ℝ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  carrier := {f | ∃ u : W1p0 volume Ω 2, W1p.value (u : W1p volume Ω 2) = f ∧
    ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ * ⟪f, W1p.value (v : W1p volume Ω 2)⟫_ℝ}
  zero_mem' := by exact dirichletLaplacianEigenspace_zero_mem Ω κ
  add_mem' := by exact fun hf₁ hf₂ ↦ dirichletLaplacianEigenspace_add_mem Ω κ hf₁ hf₂
  smul_mem' := by exact fun c _ hf ↦ dirichletLaplacianEigenspace_smul_mem Ω κ c hf

/-- Membership characterization for `dirichletLaplacianEigenspace`. -/
@[grind =]
theorem mem_dirichletLaplacianEigenspace_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    f ∈ dirichletLaplacianEigenspace Ω κ ↔
      ∃ u : W1p0 volume Ω 2, W1p.value (u : W1p volume Ω 2) = f ∧
        ∀ v : W1p0 volume Ω 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
            κ * ⟪f, W1p.value (v : W1p volume Ω 2)⟫_ℝ := Iff.rfl

/-- Simplicity of the Dirichlet Laplacian spectrum on $\Omega$: every eigenspace
`dirichletLaplacianEigenspace Ω κ` is contained in the one-dimensional span of some vector. -/
def IsSimpleDirichletSpectrum {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ κ : ℝ, ∃ e : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    dirichletLaplacianEigenspace Ω κ ≤ Submodule.span ℝ {e}

/-- Equational unfolding of `IsSimpleDirichletSpectrum`. -/
theorem isSimpleDirichletSpectrum_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsSimpleDirichletSpectrum Ω =
      (∀ κ : ℝ, ∃ e : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        dirichletLaplacianEigenspace Ω κ ≤ Submodule.span ℝ {e}) := by rfl

/-- Logical characterization of `IsSimpleDirichletSpectrum`. -/
@[grind =]
theorem isSimpleDirichletSpectrum_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    IsSimpleDirichletSpectrum Ω ↔
      ∀ κ : ℝ, ∃ e : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        dirichletLaplacianEigenspace Ω κ ≤ Submodule.span ℝ {e} := Iff.rfl

section BasisHelpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
  {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}

private lemma sub_mul_inner_basis_eq_zero
    (hu_val : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {lam : ℝ} {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : f ∈ dirichletLaplacianEigenspace Ω lam) (k : ℕ) :
    (κ k - lam) * ⟪basis k, f⟫_ℝ = 0 := by
  obtain ⟨w, hw_val, hw_eig⟩ := (mem_dirichletLaplacianEigenspace_iff).mp hf
  have hsymm := energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := Ω) (c := 0)
    (ae_of_all _ fun _ ↦ Matrix.isSymm_one) (u k : W1p volume Ω 2) (w : W1p volume Ω 2)
  have h1 := hu_eig k w
  have h2 := hw_eig (u k)
  rw [hu_val k] at h1 h2
  rw [hw_val] at h1
  rw [h1, h2] at hsymm
  have hin : ⟪basis k, f⟫_ℝ = ⟪f, basis k⟫_ℝ := real_inner_comm _ _
  rw [hin] at hsymm
  rw [hin]
  nlinarith [hsymm]

private lemma eq_smul_basis_of_mem_dirichletLaplacianEigenspace (hstrict : StrictMono κ)
    (hu_val : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {k₀ : ℕ} {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : f ∈ dirichletLaplacianEigenspace Ω (κ k₀)) :
    f = ⟪basis k₀, f⟫_ℝ • basis k₀ := by
  symm
  apply sub_eq_zero.mp
  apply basis.repr.injective
  rw [map_zero]
  ext k
  rw [lp.coeFn_zero, Pi.zero_apply, basis.repr_apply_apply, inner_sub_right,
    real_inner_smul_right]
  by_cases hk : k = k₀
  · subst hk
    rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 k, one_pow, mul_one, sub_self]
  · have hne : κ k - κ k₀ ≠ 0 := sub_ne_zero.mpr (hstrict.injective.ne hk)
    have hfk : ⟪basis k, f⟫_ℝ = 0 :=
      (mul_eq_zero.mp (sub_mul_inner_basis_eq_zero hu_val hu_eig hf k)).resolve_left hne
    rw [basis.orthonormal.2 hk, hfk, mul_zero, sub_zero]

end BasisHelpers

/-- Given any monotone orthonormal Dirichlet eigenbasis `(basis, κ, u)` of $-\Delta$ on $\Omega$,
`IsSimpleDirichletSpectrum Ω` holds if and only if the eigenvalue sequence `κ` is strictly
increasing. -/
theorem isSimpleDirichletSpectrum_iff_strictMono {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hmono : Monotone κ)
    (hu_val : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) :
    IsSimpleDirichletSpectrum Ω ↔ StrictMono κ := by
  have hmem : ∀ k : ℕ, basis k ∈ dirichletLaplacianEigenspace Ω (κ k) := fun k ↦
    ⟨u k, hu_val k, fun v ↦ by rw [← hu_val k, hu_eig k v]⟩
  constructor
  · intro hsimple
    refine hmono.strictMono_iff_injective.mpr fun i j hij ↦ ?_
    by_contra hne
    obtain ⟨e, he⟩ := hsimple (κ i)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (he (hmem i))
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (he (hij ▸ hmem j))
    have horth : ⟪basis i, basis j⟫_ℝ = 0 := basis.orthonormal.2 hne
    rw [← ha, ← hb, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      at horth
    rcases mul_eq_zero.mp horth with ha0 | hbe0
    · have h1 := basis.orthonormal.1 i; rw [← ha, ha0, zero_smul, norm_zero] at h1
      exact zero_ne_one h1
    · rcases mul_eq_zero.mp hbe0 with hb0 | he0
      · have h1 := basis.orthonormal.1 j; rw [← hb, hb0, zero_smul, norm_zero] at h1
        exact zero_ne_one h1
      · have he0' : e = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp he0)
        have h1 := basis.orthonormal.1 i; rw [← ha, he0', smul_zero, norm_zero] at h1
        exact zero_ne_one h1
  · intro hstrict lam
    by_cases hhit : ∃ k₀ : ℕ, κ k₀ = lam
    · obtain ⟨k₀, rfl⟩ := hhit
      exact ⟨basis k₀, fun f hf ↦ Submodule.mem_span_singleton.mpr
        ⟨⟪basis k₀, f⟫_ℝ, (eq_smul_basis_of_mem_dirichletLaplacianEigenspace hstrict hu_val hu_eig
          hf).symm⟩⟩
    · refine ⟨0, fun f hf ↦ Submodule.mem_span_singleton.mpr ⟨0, ?_⟩⟩
      rw [zero_smul]; symm; apply basis.repr.injective; rw [map_zero]; ext k
      rw [lp.coeFn_zero, Pi.zero_apply, basis.repr_apply_apply]
      exact (mul_eq_zero.mp (sub_mul_inner_basis_eq_zero hu_val hu_eig hf k)).resolve_left
        (sub_ne_zero.mpr fun h ↦ hhit ⟨k, h⟩)

/-- On a nonempty bounded open domain $\Omega \subset \mathbb{R}^{n+1}$ with simple Dirichlet
spectrum, there exists an orthonormal Dirichlet eigenbasis with strictly increasing eigenvalues
diverging to $+\infty$. -/
theorem exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_strictMono {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hsimple : IsSimpleDirichletSpectrum Ω) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume Ω 2),
      0 < κ 0 ∧ StrictMono κ ∧ Tendsto κ atTop atTop ∧
      (∀ k, W1p.value (u k : W1p volume Ω 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Ω 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
          κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ) := by
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone hΩ
    hΩ_ne).elim fun basis h ↦ h.elim fun κ h ↦ h.elim fun u h ↦ ?_
  exact ⟨basis, κ, u, h.1, (isSimpleDirichletSpectrum_iff_strictMono h.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1).mp hsimple, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end EigenspaceAndSimplicity

/-! ### Distributed and lumped control operators on $L^2(\Omega)$ -/

section ControlOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (Ω : Opens E)

section DistributedControlOp

private lemma norm_indicator_toLp_le (ω : Set E)
    (hω : NullMeasurableSet ω (volume.restrict (Ω : Set E)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ‖((Lp.memLp f).indicator hω).toLp (ω.indicator f)‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le (⇑f) hω)

/-- The distributed indicator multiplication operator `f ↦ 1_ω · f` on `L²(Ω)` for a
null-measurable control region `ω`. -/
def indicatorMulL2 (ω : Set E) (hω : NullMeasurableSet ω (volume.restrict (Ω : Set E))) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hω).toLp (ω.indicator f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).indicator hω).coeFn_toLp,
          ((Lp.memLp f).indicator hω).coeFn_toLp, ((Lp.memLp g).indicator hω).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).indicator hω).toLp (ω.indicator f))
            (((Lp.memLp g).indicator hω).toLp (ω.indicator g))] with x hfg hf hg hadd1 hadd2
        rw [hfg, hadd2, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ ω
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          exact hadd1
        · simp [hx]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).indicator hω).coeFn_toLp,
          ((Lp.memLp f).indicator hω).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hω).toLp (ω.indicator f))]
          with x hcf hf hsm1 hsm2
        rw [RingHom.id_apply, hcf, hsm2, Pi.smul_apply, smul_eq_mul, hf]
        by_cases hx : x ∈ ω
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact hsm1
        · simp [hx] }
    1
    (fun f ↦ by
      change ‖((Lp.memLp f).indicator hω).toLp (ω.indicator f)‖ ≤ 1 * ‖f‖
      rw [one_mul]; exact norm_indicator_toLp_le Ω ω hω f)

/-- Definitional expansion of `indicatorMulL2`. -/
theorem indicatorMulL2_def (ω : Set E) (hω : NullMeasurableSet ω (volume.restrict (Ω : Set E)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    indicatorMulL2 Ω ω hω f = ((Lp.memLp f).indicator hω).toLp (ω.indicator f) := by rfl

/-- Almost-everywhere representative of `indicatorMulL2 Ω ω hω f` on `Ω`. -/
theorem coeFn_indicatorMulL2 (ω : Set E) (hω : NullMeasurableSet ω (volume.restrict (Ω : Set E)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⇑(indicatorMulL2 Ω ω hω f) =ᵐ[volume.restrict (Ω : Set E)] ω.indicator f :=
  ((Lp.memLp f).indicator hω).coeFn_toLp

/-- Contraction bound `‖indicatorMulL2 Ω ω hω f‖ ≤ ‖f‖`. -/
theorem norm_indicatorMulL2_le (ω : Set E) (hω : NullMeasurableSet ω (volume.restrict (Ω : Set E)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ‖indicatorMulL2 Ω ω hω f‖ ≤ ‖f‖ :=
  norm_indicator_toLp_le Ω ω hω f

/-- Self-adjointness of `indicatorMulL2 Ω ω hω` on `L²(Ω)`. -/
theorem isSelfAdjoint_indicatorMulL2 (ω : Set E)
    (hω : NullMeasurableSet ω (volume.restrict (Ω : Set E))) :
    IsSelfAdjoint (indicatorMulL2 Ω ω hω) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_
  change ⟪indicatorMulL2 Ω ω hω f, g⟫_ℝ = ⟪f, indicatorMulL2 Ω ω hω g⟫_ℝ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorMulL2 Ω ω hω f, coeFn_indicatorMulL2 Ω ω hω g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  by_cases hx : x ∈ ω <;> simp [hx]

/-- The Hilbert-space adjoint of `indicatorMulL2 Ω ω hω` equals itself. -/
@[simp, grind =]
theorem adjoint_indicatorMulL2 (ω : Set E)
    (hω : NullMeasurableSet ω (volume.restrict (Ω : Set E))) :
    adjoint (indicatorMulL2 Ω ω hω) = indicatorMulL2 Ω ω hω :=
  (isSelfAdjoint_indicatorMulL2 Ω ω hω).adjoint_eq

private lemma inner_indicatorMulL2_left_self (ω : Set E)
    (hω : NullMeasurableSet ω (volume.restrict (Ω : Set E)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⟪indicatorMulL2 Ω ω hω f, f⟫_ℝ = ‖indicatorMulL2 Ω ω hω f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorMulL2 Ω ω hω f] with x hx
  rw [hx, RCLike.inner_apply, RCLike.inner_apply]
  simp only [starRingEnd_apply, star_trivial]
  by_cases hxω : x ∈ ω <;> simp [hxω]

end DistributedControlOp

section LumpedControlOp

variable (hΩ : IsBounded (Ω : Set E))

/-- The indicator function `1_ω` as an element of `L²(Ω)` for a bounded open set `Ω` and a
measurable set `ω`. -/
def indicatorL2 (ω : Set E) (hω : MeasurableSet ω) : Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  MeasureTheory.indicatorConstLp 2 hω
    ((measure_mono (Set.subset_univ ω)).trans_lt
      (by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top)).ne (1 : ℝ)

/-- Definitional expansion of `indicatorL2` via `MeasureTheory.indicatorConstLp`. -/
theorem indicatorL2_def (ω : Set E) (hω : MeasurableSet ω) :
    indicatorL2 Ω hΩ ω hω =
      MeasureTheory.indicatorConstLp 2 hω
        ((measure_mono (Set.subset_univ ω)).trans_lt
          (by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top)).ne (1 : ℝ) := by rfl

/-- Almost-everywhere representative of `indicatorL2 Ω hΩ ω hω` on `Ω`. -/
theorem coeFn_indicatorL2 (ω : Set E) (hω : MeasurableSet ω) :
    ⇑(indicatorL2 Ω hΩ ω hω) =ᵐ[volume.restrict (Ω : Set E)] ω.indicator (fun _ ↦ 1) :=
  MeasureTheory.indicatorConstLp_coeFn

/-- Inner product with `indicatorL2 Ω hΩ ω hω` in `L²(Ω)` equals the set integral over `ω ∩ Ω`. -/
theorem inner_indicatorL2_eq_setIntegral (ω : Set E) (hω : MeasurableSet ω)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⟪indicatorL2 Ω hΩ ω hω, f⟫_ℝ = ∫ x in ω ∩ (Ω : Set E), f x := by
  rw [indicatorL2_def, L2.inner_indicatorConstLp_one hω _ f, Measure.restrict_restrict hω]

/-- When `ω ⊆ Ω`, the inner product with `indicatorL2 Ω hΩ ω hω` in `L²(Ω)` equals `∫ x in ω, f x`.
-/
theorem inner_indicatorL2_eq_setIntegral_of_subset {ω : Set E} (hω : MeasurableSet ω)
    (hωΩ : ω ⊆ (Ω : Set E)) (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ⟪indicatorL2 Ω hΩ ω hω, f⟫_ℝ = ∫ x in ω, f x := by
  rw [inner_indicatorL2_eq_setIntegral, Set.inter_eq_left.mpr hωΩ]

/-- The lumped scalar control operator `r ↦ r • 1_ω` from `ℝ` to `L²(Ω)` for a bounded open set
`Ω` and measurable control region `ω`. -/
def lumpedControlOp (ω : Set E) (hω : MeasurableSet ω) :
    ℝ →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (indicatorL2 Ω hΩ ω hω)

/-- Definitional expansion of `lumpedControlOp`. -/
theorem lumpedControlOp_def (ω : Set E) (hω : MeasurableSet ω) :
    lumpedControlOp Ω hΩ ω hω =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (indicatorL2 Ω hΩ ω hω) := by rfl

/-- Evaluation of `lumpedControlOp` at a scalar control `r : ℝ`. -/
@[simp, grind =]
theorem lumpedControlOp_apply (ω : Set E) (hω : MeasurableSet ω) (r : ℝ) :
    lumpedControlOp Ω hΩ ω hω r = r • indicatorL2 Ω hΩ ω hω := by rfl

/-- Evaluation of the Hilbert-space adjoint of `lumpedControlOp` at `f ∈ L²(Ω)`. -/
@[simp, grind =]
theorem adjoint_lumpedControlOp_apply (ω : Set E) (hω : MeasurableSet ω)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    adjoint (lumpedControlOp Ω hΩ ω hω) f = ⟪indicatorL2 Ω hΩ ω hω, f⟫_ℝ := by
  have h1 : ⟪(1 : ℝ), adjoint (lumpedControlOp Ω hΩ ω hω) f⟫_ℝ =
      adjoint (lumpedControlOp Ω hΩ ω hω) f := by simp [RCLike.inner_apply]
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, lumpedControlOp_apply, one_smul]

/-- Integral formula for the Hilbert-space adjoint of `lumpedControlOp` when `ω ⊆ Ω`. -/
theorem adjoint_lumpedControlOp_apply_eq_setIntegral {ω : Set E} (hω : MeasurableSet ω)
    (hωΩ : ω ⊆ (Ω : Set E)) (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    adjoint (lumpedControlOp Ω hΩ ω hω) f = ∫ x in ω, f x := by
  rw [adjoint_lumpedControlOp_apply, inner_indicatorL2_eq_setIntegral_of_subset Ω hΩ hω hωΩ f]

end LumpedControlOp

end ControlOperators

/-! ### Unique continuation for Dirichlet Laplacian eigenfunctions -/

section UniqueContinuation

/-- Every nonempty open subset of a finite-dimensional real inner product space has strictly
positive Lebesgue measure. -/
theorem measure_pos_of_nonempty_isOpen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ω : Set E} (hω_open : IsOpen ω) (hω_ne : ω.Nonempty) :
    0 < volume ω :=
  hω_open.measure_pos volume hω_ne

private lemma energyFormH1_one_zero_neg_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (κ : ℝ) (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 (fun _ ↦ -κ) u v =
      energyFormH1 (fun _ ↦ 1) 0 0 u v - κ * ⟪W1p.value u, W1p.value v⟫_ℝ := by
  have hcoeff : MemLp (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      energyIntegrand ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
        ((fun _ ↦ (0 : ℝ)) x))
      ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    memLp_top_const (energyIntegrand (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0)
  have hsub := energyFormH1_mass_sub_const hcoeff κ u v
  rw [show (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (0 : ℝ) - κ) = fun _ ↦ -κ from
    funext fun _ ↦ zero_sub κ] at hsub
  exact hsub

private lemma weak_shifted_helmholtz_of_mem_eigenspace {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {κ : ℝ}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : W1p0 volume Ω 2} (hu_val : W1p.value (u : W1p volume Ω 2) = f)
    (hu_eig : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ * ⟪f, W1p.value (v : W1p volume Ω 2)⟫_ℝ) (v : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 (fun _ ↦ -κ)
        (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      ∫ x in Ω, (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x *
        W1p.value (v : W1p volume Ω 2) x := by
  calc
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 (fun _ ↦ -κ)
        (u : W1p volume Ω 2) (v : W1p volume Ω 2)
      = energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) -
          κ * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ :=
        energyFormH1_one_zero_neg_eq κ (u : W1p volume Ω 2) (v : W1p volume Ω 2)
    _ = 0 := by rw [hu_eig v, hu_val, sub_self]
    _ = ∫ x in Ω, (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x *
          W1p.value (v : W1p volume Ω 2) x := by
        rw [show (fun x ↦ (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x *
            W1p.value (v : W1p volume Ω 2) x) = 0 from funext fun _ ↦ by simp]
        exact (MeasureTheory.integral_zero _ _).symm

/-- **Unique continuation for weak Dirichlet Laplacian eigenfunctions.** On a connected open domain
$\Omega \subseteq \mathbb{R}^{n+1}$, no nonzero weak eigenfunction in
`dirichletLaplacianEigenspace Ω κ` can vanish a.e. on a measurable subset $\omega \subseteq \Omega$
of positive Lebesgue measure. -/
theorem indicatorMulL2_ne_zero_of_mem_dirichletLaplacianEigenspace {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hω : MeasurableSet ω)
    (hωΩ : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hω_pos : 0 < volume ω)
    {κ : ℝ} {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hf_mem : f ∈ dirichletLaplacianEigenspace Ω κ) (hf_ne : f ≠ 0) :
    indicatorMulL2 Ω ω hω.nullMeasurableSet f ≠ 0 := by
  obtain ⟨u, hu_val, hu_eig⟩ := (mem_dirichletLaplacianEigenspace_iff).mp hf_mem
  obtain ⟨g, hg_an, hug, _⟩ := exists_analyticOnNhd_ae_eq_of_forall_energyFormH1
    (W := fun _ ↦ -κ) (F := 0) (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_const)
    (weak_shifted_helmholtz_of_mem_eigenspace hu_val hu_eig)
  rw [hu_val] at hug
  have hg_ne : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), g x ≠ 0 := by
    by_contra hzero; push Not at hzero; apply hf_ne; apply Lp.ext
    filter_upwards [hug, ae_restrict_mem Ω.isOpen.measurableSet,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      with x hx hxΩ hz
    rw [hx, hzero x hxΩ, hz, Pi.zero_apply]
  intro hind
  have hae_ind : ω.indicator (⇑f) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
    filter_upwards [coeFn_indicatorMulL2 Ω ω hω.nullMeasurableSet f,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      with x h1 h2
    rw [← h1, hind, h2]
  have hne_null : volume {x ∈ ω | g x ≠ 0} = 0 := by
    rw [show {x ∈ ω | g x ≠ 0} = {x | ¬(x ∈ ω → g x = 0)} from by ext x; simp [not_imp],
      ← ae_iff]
    have hae_restrict : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))),
        x ∈ ω → g x = 0 := by
      filter_upwards [hug, hae_ind] with x hxg hxi hxω
      rw [← hxg, ← Set.indicator_of_mem hxω (⇑f), hxi]; rfl
    rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hae_restrict
    exact hae_restrict.mono fun x hx hxω ↦ hx (hωΩ hxω) hxω
  have heq_null : volume {x ∈ ω | g x = 0} = 0 := measure_mono_null
    (show {x ∈ ω | g x = 0} ⊆ {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) | g x = 0} from
      fun _ hx ↦ ⟨hωΩ hx.1, hx.2⟩) (hg_an.measure_setOf_eq_zero hconn hg_ne)
  exact hω_pos.ne' (measure_mono_null (fun x hx ↦ by
    by_cases hgx : g x = 0 <;> [exact Set.mem_union_left _ ⟨hx, hgx⟩;
      exact Set.mem_union_right _ ⟨hx, hgx⟩]) (measure_union_null heq_null hne_null))

/-- Open-subdomain specialization of
`indicatorMulL2_ne_zero_of_mem_dirichletLaplacianEigenspace`: for any nonempty open subset
`ω ≤ Ω` of a connected open domain `Ω`, no nonzero weak Dirichlet eigenfunction vanishes a.e. on
`ω`. -/
theorem indicatorMulL2_ne_zero_of_mem_dirichletLaplacianEigenspace_of_isOpen {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hωΩ : ω ≤ Ω)
    (hω_ne : (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    {κ : ℝ} {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hf_mem : f ∈ dirichletLaplacianEigenspace Ω κ) (hf_ne : f ≠ 0) :
    indicatorMulL2 Ω ω ω.isOpen.measurableSet.nullMeasurableSet f ≠ 0 :=
  indicatorMulL2_ne_zero_of_mem_dirichletLaplacianEigenspace hconn ω.isOpen.measurableSet hωΩ
    (measure_pos_of_nonempty_isOpen ω.isOpen hω_ne) hf_mem hf_ne

end UniqueContinuation

/-! ### Approximate controllability of the Dirichlet heat equation -/

section HeatEquationControllability

/-- Each operator `(dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup t` is self-adjoint on
`L²(Ω)`. -/
theorem isSelfAdjoint_dirichletSemigroupL2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) (t : ℝ≥0) :
    IsSelfAdjoint ((dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup t) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦
    dirichletSemigroupL2_symm Ω t f g

/-- The Hilbert-space adjoint semigroup of `(dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup`
coincides with itself. -/
@[simp, grind =]
theorem dirichletSemigroupL2_hilbertAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) :
    (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.hilbertAdjoint =
      (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup := by
  ext t
  rw [StronglyContinuousSemigroup.hilbertAdjoint_apply,
    (isSelfAdjoint_dirichletSemigroupL2 Ω t).adjoint_eq]

private lemma dirichletSemigroupL2_hilbertAdjoint_realOperator_apply {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω : Opens E) (t : ℝ)
    (y : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.hilbertAdjoint.realOperator t y =
      (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t y :=
  congrArg (fun S : StronglyContinuousSemigroup (Lp ℝ 2 (volume.restrict (Ω : Set E))) ↦
    S.realOperator t y) (dirichletSemigroupL2_hilbertAdjoint Ω)

private lemma summable_abs_inner_mul_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ℕ ℝ H) (x y : H) :
    Summable fun j : ℕ ↦ |⟪x, basis j⟫_ℝ * ⟪basis j, y⟫_ℝ| := by
  have hx : Summable fun j : ℕ ↦ ⟪x, basis j⟫_ℝ ^ 2 :=
    (basis.summable_inner_mul_inner x x).congr fun j ↦ by
      rw [real_inner_comm (basis j) x, sq]
  have hy : Summable fun j : ℕ ↦ ⟪basis j, y⟫_ℝ ^ 2 :=
    (basis.summable_inner_mul_inner y y).congr fun j ↦ by
      rw [real_inner_comm y (basis j), sq]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
    ((hx.add hy).div_const 2)
  rw [abs_mul]
  nlinarith [sq_nonneg (|⟪x, basis j⟫_ℝ| - |⟪basis j, y⟫_ℝ|), sq_abs ⟪x, basis j⟫_ℝ,
    sq_abs ⟪basis j, y⟫_ℝ]

section SemigroupBasisHelpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
  {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}

private lemma inner_dirichletSemigroupL2_realOperator_eq_expDirichletSeries
    (hmono : Monotone κ)
    (hu_val : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    (z y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) {t : ℝ}
    (ht : 0 ≤ t) :
    ⟪z, (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t y⟫_ℝ =
      PaperLib.Real.expDirichletSeries (fun k ↦ ⟪z, basis k⟫_ℝ * ⟪basis k, y⟫_ℝ) κ t := by
  classical
  have hmod : (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t y =
      modalParabolicSemigroup basis κ t y := by
    nth_rw 1 [← Real.coe_toNNReal t ht]
    rw [StronglyContinuousSemigroup.realOperator_coe,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    have heig' : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
        ⟪W1p.gradient (u k : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
          κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ :=
      fun k v ↦ by rw [← energyFormH1_one_zero_zero_eq_inner, hu_eig k v]
    have hsemi := dirichletSemigroupL2_eq_modalParabolicSemigroup Ω hmono hu_val heig' t.toNNReal
    change (dirichletSemigroupL2 Ω).toFun t.toNNReal y = modalParabolicSemigroup basis κ t y
    rw [hsemi, Real.coe_toNNReal t ht]
  rw [hmod]
  have hsum := (innerSL ℝ z).hasSum (hasSum_modalParabolicSemigroup basis hmono ht y)
  have hsum' : HasSum
      (fun k : ℕ ↦ (⟪z, basis k⟫_ℝ * ⟪basis k, y⟫_ℝ) * Real.exp (-κ k * t))
      ⟪z, modalParabolicSemigroup basis κ t y⟫_ℝ := by
    refine hsum.congr_fun fun k ↦ ?_
    simp only [innerSL_apply_apply, real_inner_smul_right]
    rw [show -t * κ k = -κ k * t by ring]
    ring
  rw [PaperLib.Real.expDirichletSeries_def, hsum'.tsum_eq]

private lemma inner_basis_eq_zero_of_expDirichletSeries_eq_zero
    (hstrict : StrictMono κ)
    (hu_val : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {z y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} {T : ℝ}
    (hT : 0 < T)
    (hzero : ∀ t ∈ Icc 0 T,
      ⟪z, (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t y⟫_ℝ = 0) :
    ∀ k : ℕ, ⟪z, basis k⟫_ℝ * ⟪basis k, y⟫_ℝ = 0 := by
  refine PaperLib.Real.eq_zero_of_expDirichletSeries_eq_zero_on_Icc (k := 0) hstrict le_rfl ?_ hT
    fun t ht ↦ ?_
  · refine (summable_abs_inner_mul_inner basis z y).congr fun j ↦ ?_
    rw [Real.rpow_zero, div_one]
  · rw [← inner_dirichletSemigroupL2_realOperator_eq_expDirichletSeries hstrict.monotone hu_val
      hu_eig z y ht.1]
    exact hzero t ht

private lemma dirichletSemigroupL2_realOperator_basis
    (hu_val : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t (basis k) =
      Real.exp (-t * κ k) • basis k := by
  classical
  nth_rw 1 [← Real.coe_toNNReal t ht]
  rw [StronglyContinuousSemigroup.realOperator_coe,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  have heig' : ∀ (j : ℕ) (v : W1p0 volume Ω 2),
      ⟪W1p.gradient (u j : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
        κ j * ⟪W1p.value (u j : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ :=
    fun j v ↦ by rw [← energyFormH1_one_zero_zero_eq_inner, hu_eig j v]
  rw [dirichletSemigroupL2_basis Ω t.toNNReal hu_val heig' k, Real.coe_toNNReal t ht]

end SemigroupBasisHelpers

private lemma isApproximatelyControllable_dirichletSemigroupL2_iff_observability
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (Ω : Opens E)
    (B : U →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))) {T : ℝ} (hT : 0 < T) :
    IsApproximatelyControllable
        (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup B T ↔
      ∀ y : Lp ℝ 2 (volume.restrict (Ω : Set E)),
        (∀ t ∈ Icc 0 T,
          adjoint B ((dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t y) =
            0) →
        y = 0 := by
  rw [isApproximatelyControllable_iff_observability hT,
    dirichletSemigroupL2_hilbertAdjoint Ω]

private lemma hilbertBasis_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) (k : ℕ) : basis k ≠ 0 := fun h0 ↦ by
  have h1 := basis.orthonormal.1 k; rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- **Approximate controllability of the Dirichlet heat equation with distributed control.** On a
bounded nonempty connected open domain $\Omega \subset \mathbb{R}^{n+1}$ with simple Dirichlet
spectrum, the Dirichlet heat equation with distributed control $B u = \mathbf{1}_\omega u$ on any
measurable $\omega \subseteq \Omega$ of positive Lebesgue measure is approximately controllable on
$[0, T]$ for every $T > 0$. -/
theorem isApproximatelyControllable_dirichletSemigroupL2_distributed {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hsimple : IsSimpleDirichletSpectrum Ω)
    {ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hω : MeasurableSet ω)
    (hωΩ : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hω_pos : 0 < volume ω)
    {T : ℝ} (hT : 0 < T) :
    IsApproximatelyControllable
      (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
      (indicatorMulL2 Ω ω hω.nullMeasurableSet) T := by
  obtain ⟨basis, κ, u, _, hstrict, _, hu_val, hu_eig⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_strictMono hΩ hΩ_ne hsimple
  rw [isApproximatelyControllable_dirichletSemigroupL2_iff_observability Ω _ hT]
  intro y hy
  have hy' : ∀ z : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      ∀ t ∈ Icc 0 T, ⟪indicatorMulL2 Ω ω hω.nullMeasurableSet z,
        (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t y⟫_ℝ = 0 := by
    intro z t ht
    have h0 := hy t ht; have hB_adj := adjoint_indicatorMulL2 Ω ω hω.nullMeasurableSet
    rw [hB_adj] at h0; rw [← hB_adj, adjoint_inner_left, h0, inner_zero_right]
  apply basis.repr.injective; rw [map_zero]; ext k
  rw [lp.coeFn_zero, Pi.zero_apply, basis.repr_apply_apply]
  have hprod0 := inner_basis_eq_zero_of_expDirichletSeries_eq_zero hstrict hu_val hu_eig hT
    (hy' (basis k)) k
  rw [inner_indicatorMulL2_left_self] at hprod0
  have hmem : basis k ∈ dirichletLaplacianEigenspace Ω (κ k) :=
    ⟨u k, hu_val k, fun v ↦ by rw [← hu_val k, hu_eig k v]⟩
  have hne_ind := indicatorMulL2_ne_zero_of_mem_dirichletLaplacianEigenspace hconn hω hωΩ hω_pos
    hmem (hilbertBasis_ne_zero basis k)
  exact (mul_eq_zero.mp hprod0).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne_ind))

/-- Corollary of `isApproximatelyControllable_dirichletSemigroupL2_distributed` for any nonempty
open control region `ω ≤ Ω`. -/
theorem isApproximatelyControllable_dirichletSemigroupL2_distributed_of_isOpen {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hsimple : IsSimpleDirichletSpectrum Ω)
    {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hωΩ : ω ≤ Ω)
    (hω_ne : (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    {T : ℝ} (hT : 0 < T) :
    IsApproximatelyControllable
      (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
      (indicatorMulL2 Ω ω ω.isOpen.measurableSet.nullMeasurableSet) T :=
  isApproximatelyControllable_dirichletSemigroupL2_distributed hΩ hΩ_ne hconn hsimple
    ω.isOpen.measurableSet hωΩ (measure_pos_of_nonempty_isOpen ω.isOpen hω_ne) hT

section LumpedEigenbasis

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  {basis : HilbertBasis ℕ ℝ
    (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))}
  {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
  {ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hω : MeasurableSet ω)
  (hstrict : StrictMono κ) (hu_val : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k)
  (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
    energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
      κ k * ⟪W1p.value (u k : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ)
  (hωΩ : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
include hstrict hu_val hu_eig hωΩ

/-- **Approximate controllability of the Dirichlet heat equation with lumped control (eigenbasis
form).** Given a strictly monotone orthonormal Dirichlet eigenbasis `(basis, κ, u)` on a bounded
open domain $\Omega \subset \mathbb{R}^{n+1}$, a measurable subset $\omega \subseteq \Omega$, and
$T > 0$, the lumped control system `(dirichletSemigroupL2 Ω, lumpedControlOp Ω hΩ ω hω)` is
approximately controllable on $[0, T]$ if and only if $\int_\omega e_k(x)\,dx \ne 0$ for every
$k \in \mathbb{N}$. -/
theorem isApproximatelyControllable_dirichletSemigroupL2_lumped_iff {T : ℝ} (hT : 0 < T) :
    IsApproximatelyControllable
      (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup (lumpedControlOp Ω hΩ ω hω) T ↔
      ∀ k : ℕ, ∫ x in ω, basis k x ≠ 0 := by
  let S := (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
  rw [isApproximatelyControllable_dirichletSemigroupL2_iff_observability Ω _ hT]
  constructor
  · intro hobs k hk0
    have hbas0 : basis k = 0 := hobs (basis k) fun t ht ↦ by
      rw [dirichletSemigroupL2_realOperator_basis hu_val hu_eig ht.1 k, map_smul,
        adjoint_lumpedControlOp_apply_eq_setIntegral Ω hΩ hω hωΩ, hk0, smul_zero]
    exact hilbertBasis_ne_zero basis k hbas0
  · intro hne y hy
    have hy' : ∀ t ∈ Icc 0 T, ⟪indicatorL2 Ω hΩ ω hω, S.realOperator t y⟫_ℝ = 0 :=
      fun t ht ↦ by have h0 := hy t ht; rwa [adjoint_lumpedControlOp_apply Ω hΩ ω hω] at h0
    apply basis.repr.injective; rw [map_zero]; ext k
    rw [lp.coeFn_zero, Pi.zero_apply, basis.repr_apply_apply]
    have hprod0 := inner_basis_eq_zero_of_expDirichletSeries_eq_zero hstrict hu_val hu_eig hT hy' k
    rw [inner_indicatorL2_eq_setIntegral_of_subset Ω hΩ hω hωΩ] at hprod0
    exact (mul_eq_zero.mp hprod0).resolve_left (hne k)

private lemma mem_unobservableSubspace_dirichletSemigroupL2_lumped_mp
    {y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hy : y ∈ unobservableSubspace
      (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup (lumpedControlOp Ω hΩ ω hω)) :
    ∀ k : ℕ, ∫ x in ω, basis k x ≠ 0 → ⟪basis k, y⟫_ℝ = 0 := by
  intro k hk_ne; rw [mem_unobservableSubspace_iff] at hy
  have hy01 : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪indicatorL2 Ω hΩ ω hω,
        (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t y⟫_ℝ = 0 :=
    fun t ht ↦ by
      have h0 := hy t ht.1
      rwa [dirichletSemigroupL2_hilbertAdjoint_realOperator_apply Ω t y,
        adjoint_lumpedControlOp_apply Ω hΩ ω hω] at h0
  have hprod0 := inner_basis_eq_zero_of_expDirichletSeries_eq_zero hstrict hu_val hu_eig
    zero_lt_one hy01 k
  rw [inner_indicatorL2_eq_setIntegral_of_subset Ω hΩ hω hωΩ] at hprod0
  exact (mul_eq_zero.mp hprod0).resolve_left hk_ne

private lemma mem_unobservableSubspace_dirichletSemigroupL2_lumped_mpr
    {y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hmode : ∀ k : ℕ, ∫ x in ω, basis k x ≠ 0 → ⟪basis k, y⟫_ℝ = 0) :
    y ∈ unobservableSubspace
      (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup (lumpedControlOp Ω hΩ ω hω) := by
  rw [mem_unobservableSubspace_iff]; intro t ht
  rw [dirichletSemigroupL2_hilbertAdjoint_realOperator_apply Ω t y,
    adjoint_lumpedControlOp_apply Ω hΩ ω hω,
    inner_dirichletSemigroupL2_realOperator_eq_expDirichletSeries hstrict.monotone hu_val hu_eig
      (indicatorL2 Ω hΩ ω hω) y ht, PaperLib.Real.expDirichletSeries_def]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  rw [inner_indicatorL2_eq_setIntegral_of_subset Ω hΩ hω hωΩ]
  by_cases hk : ∫ x in ω, basis k x = 0
  · simp [hk]
  · simp [hmode k hk]

/-- Modal characterization of the global unobservable subspace for lumped scalar control of the
Dirichlet heat equation: `y` is unobservable iff `⟪basis k, y⟫_ℝ = 0` for every mode `k` with
`∫ x in ω, basis k x ≠ 0`. -/
theorem mem_unobservableSubspace_dirichletSemigroupL2_lumped_iff
    {y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))} :
    y ∈ unobservableSubspace
        (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup (lumpedControlOp Ω hΩ ω hω) ↔
      ∀ k : ℕ, ∫ x in ω, basis k x ≠ 0 → ⟪basis k, y⟫_ℝ = 0 :=
  ⟨mem_unobservableSubspace_dirichletSemigroupL2_lumped_mp hΩ hω hstrict hu_val hu_eig hωΩ,
   mem_unobservableSubspace_dirichletSemigroupL2_lumped_mpr hΩ hω hstrict hu_val hu_eig hωΩ⟩

/-- For any `0 < T`, finite-horizon unobservability on `[0, T]` for lumped control of the
Dirichlet heat equation forces global unobservability for all `t ≥ 0`. -/
theorem unobservableSubspaceOn_dirichletSemigroupL2_lumped_le {T : ℝ} (hT : 0 < T) :
    unobservableSubspaceOn
        (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup (lumpedControlOp Ω hΩ ω hω) T ≤
      unobservableSubspace
        (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup (lumpedControlOp Ω hΩ ω hω) := by
  intro y hy; rw [mem_unobservableSubspaceOn_iff] at hy
  rw [mem_unobservableSubspace_dirichletSemigroupL2_lumped_iff hΩ hω hstrict hu_val hu_eig hωΩ]
  intro k hk_ne
  have hyT : ∀ t ∈ Icc 0 T,
      ⟪indicatorL2 Ω hΩ ω hω,
        (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t y⟫_ℝ = 0 :=
    fun t ht ↦ by
      have h0 := hy t ht
      rwa [dirichletSemigroupL2_hilbertAdjoint_realOperator_apply Ω t y,
        adjoint_lumpedControlOp_apply Ω hΩ ω hω] at h0
  have hprod0 := inner_basis_eq_zero_of_expDirichletSeries_eq_zero hstrict hu_val hu_eig hT hyT k
  rw [inner_indicatorL2_eq_setIntegral_of_subset Ω hΩ hω hωΩ] at hprod0
  exact (mul_eq_zero.mp hprod0).resolve_left hk_ne

/-- **Approximate controllability on the orthogonal complement of the unobservable subspace for
lumped control (eigenbasis form).** For any $T > 0$, the restricted system on
`(unobservableSubspace S B)ᗮ` is approximately controllable on `[0, T]`. -/
theorem isApproximatelyControllable_dirichletSemigroupL2_lumped_orthogonal {T : ℝ} (hT : 0 < T) :
    let S := (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
    let B := lumpedControlOp Ω hΩ ω hω
    IsApproximatelyControllable
      (restrictSemigroup
        (Submodule.isClosed_orthogonal (unobservableSubspace S B))
        (fun t _ hx ↦ S.realOperator_coe t ▸
          realOperator_mem_orthogonal_unobservableSubspace S B t hx))
      (restrictControlOp
        (range_le_orthogonal_unobservableSubspace S B)) T :=
  isApproximatelyControllable_orthogonal_unobservableSubspace hT
    (unobservableSubspaceOn_dirichletSemigroupL2_lumped_le hΩ hω hstrict hu_val hu_eig hωΩ hT)

end LumpedEigenbasis

section LumpedSimple

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  {ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hω : MeasurableSet ω)

/-- **Approximate controllability of the Dirichlet heat equation with lumped control (eigenspace
form).** On a bounded nonempty open domain $\Omega \subset \mathbb{R}^{n+1}$ with simple Dirichlet
spectrum, the lumped control system `(dirichletSemigroupL2 Ω, lumpedControlOp Ω hΩ ω hω)` is
approximately controllable on $[0, T]$ ($T > 0$) if and only if every nonzero Dirichlet
eigenfunction $f \in \mathrm{eig}(\Delta_D, \kappa)$ satisfies $\int_\omega f(x)\,dx \ne 0$. -/
theorem isApproximatelyControllable_dirichletSemigroupL2_lumped_iff_eigenspace
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hsimple : IsSimpleDirichletSpectrum Ω)
    (hωΩ : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) {T : ℝ} (hT : 0 < T) :
    IsApproximatelyControllable
      (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup (lumpedControlOp Ω hΩ ω hω) T ↔
      ∀ (κ : ℝ) (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))),
        f ∈ dirichletLaplacianEigenspace Ω κ → f ≠ 0 → ∫ x in ω, f x ≠ 0 := by
  obtain ⟨basis, κ, u, _, hstrict, _, hu_val, hu_eig⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_strictMono hΩ hΩ_ne hsimple
  rw [isApproximatelyControllable_dirichletSemigroupL2_lumped_iff hΩ hω hstrict hu_val hu_eig
    hωΩ hT]
  constructor
  · intro hne lam f hf hne_f
    have hnot : ∃ k₀ : ℕ, κ k₀ = lam := by
      by_contra hmiss; apply hne_f; apply basis.repr.injective; rw [map_zero]; ext k
      rw [lp.coeFn_zero, Pi.zero_apply, basis.repr_apply_apply]
      exact (mul_eq_zero.mp (sub_mul_inner_basis_eq_zero hu_val hu_eig hf k)).resolve_left
        (sub_ne_zero.mpr fun h ↦ hmiss ⟨k, h⟩)
    obtain ⟨k₀, rfl⟩ := hnot
    have hf_eq := eq_smul_basis_of_mem_dirichletLaplacianEigenspace hstrict hu_val hu_eig hf
    have hc_ne : ⟪basis k₀, f⟫_ℝ ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_smul] at hf_eq; exact hne_f hf_eq
    have hint_eq : ∫ x in ω, f x = ⟪basis k₀, f⟫_ℝ * ∫ x in ω, basis k₀ x := by
      rw [← inner_indicatorL2_eq_setIntegral_of_subset Ω hΩ hω hωΩ,
        ← inner_indicatorL2_eq_setIntegral_of_subset Ω hΩ hω hωΩ]
      nth_rw 1 [hf_eq]; rw [real_inner_smul_right]
    rw [hint_eq]; exact mul_ne_zero hc_ne (hne k₀)
  · intro hint k
    have hmem : basis k ∈ dirichletLaplacianEigenspace Ω (κ k) :=
      ⟨u k, hu_val k, fun v ↦ by rw [← hu_val k, hu_eig k v]⟩
    exact hint (κ k) (basis k) hmem (hilbertBasis_ne_zero basis k)

/-- Eigenbasis-free version of `unobservableSubspaceOn_dirichletSemigroupL2_lumped_le` assuming
`IsSimpleDirichletSpectrum Ω`. -/
theorem unobservableSubspaceOn_dirichletSemigroupL2_lumped_le_of_isSimple
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hsimple : IsSimpleDirichletSpectrum Ω)
    (hωΩ : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) {T : ℝ} (hT : 0 < T) :
    unobservableSubspaceOn
        (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup (lumpedControlOp Ω hΩ ω hω) T ≤
      unobservableSubspace
        (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup (lumpedControlOp Ω hΩ ω hω) := by
  obtain ⟨basis, κ, u, _, hstrict, _, hu_val, hu_eig⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_strictMono hΩ hΩ_ne hsimple
  exact unobservableSubspaceOn_dirichletSemigroupL2_lumped_le hΩ hω hstrict hu_val hu_eig hωΩ hT

/-- Eigenbasis-free version of `isApproximatelyControllable_dirichletSemigroupL2_lumped_orthogonal`
assuming `IsSimpleDirichletSpectrum Ω`. -/
theorem isApproximatelyControllable_dirichletSemigroupL2_lumped_orthogonal_of_isSimple
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hsimple : IsSimpleDirichletSpectrum Ω)
    (hωΩ : ω ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) {T : ℝ} (hT : 0 < T) :
    let S := (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
    let B := lumpedControlOp Ω hΩ ω hω
    IsApproximatelyControllable
      (restrictSemigroup
        (Submodule.isClosed_orthogonal (unobservableSubspace S B))
        (fun t _ hx ↦ S.realOperator_coe t ▸
          realOperator_mem_orthogonal_unobservableSubspace S B t hx))
      (restrictControlOp
        (range_le_orthogonal_unobservableSubspace S B)) T :=
  isApproximatelyControllable_orthogonal_unobservableSubspace hT
    (unobservableSubspaceOn_dirichletSemigroupL2_lumped_le_of_isSimple hΩ hω hΩ_ne hsimple hωΩ hT)

end LumpedSimple

end HeatEquationControllability

end PaperLib.Optimization.Control.ApproximateControllability

end
