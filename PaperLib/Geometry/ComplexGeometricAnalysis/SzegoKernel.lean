module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Hilbert-Space Cochain Gaffney–Kohn Laplacians, Szegő Projections, and Rossi's Example

For complex inner product spaces `H₀`, `H₁`, `H₂` with `H₁` complete and partially defined linear
operators `S₀ : H₁ →ₗ.[ℂ] H₀` and `d₁ : H₁ →ₗ.[ℂ] H₂`, this module develops the Gaffney–Kohn–Hodge
calculus on `S₀.adjointComp + d₁.adjointComp`, Toeplitz compressions, local Heisenberg–Szegő phase
coercivity, and Rossi's non-closed-range counterexample:

1. **Cochain Gaffney Laplacian and Szegő Projection**: `LinearPMap.gaffneyLaplacian`,
   `LinearPMap.harmonicSubspace`, `LinearPMap.szegoProjection`, `LinearPMap.toeplitzCompression`,
   and `LinearPMap.IsGreenNeumannOperator`.
2. **Dirichlet Form Identity and Closed Harmonic Kernel**: sesquilinear and quadratic Dirichlet
   identities, formal symmetry, `(gaffneyLaplacian S₀ d₁).ker = S₀.ker ⊓ d₁.ker`, closedness of
   `(gaffneyLaplacian S₀ d₁).ker`, `harmonicSubspace S₀ d₁ = (gaffneyLaplacian S₀ d₁).ker`, and
   `szegoProjection S₀ d₁ (gaffneyLaplacian S₀ d₁ u) = 0`.
3. **Green–Neumann Uniqueness, Hodge Decomposition, Self-Adjointness, and Equivariance**:
   uniqueness `N₁ = N₂`, orthogonal Hodge decomposition `u = Π_𝓗 u + □ (N u)`, two-sided harmonic
   annihilation, left-inverse identity `N (□ w) = w - Π_𝓗 w`, self-adjointness `N.adjoint = N`,
   and commutation with unitary equivalences preserving `harmonicSubspace` and intertwining `□`.
4. **Local Heisenberg–Szegő Phase and Rossi's Counterexample**: imaginary-part formula, positivity,
   and diagonal characterization `heisenbergSzegoPhase μ p q = 0 ↔ p = q` for `μ > 0`; Rossi's
   self-adjoint diagonal operator `LinearPMap.rossiDiagOp` on `ℓ^2(ℕ, ℂ)` with closed
   kernel `ℂ • e₀`, non-closed range, `(0, 1, 1/2, …) ∈ ker(A²)ᗮ \ range(A²)`, and non-existence
   of any bounded Green–Neumann operator, alongside a nontrivial positive Green–Neumann witness on
   `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `LinearPMap.gaffneyLaplacian`, `LinearPMap.harmonicSubspace`, `LinearPMap.szegoProjection`,
  `LinearPMap.toeplitzCompression`, `LinearPMap.IsGreenNeumannOperator`
- `LinearPMap.inner_gaffneyLaplacian`, `LinearPMap.inner_gaffneyLaplacian_self`,
  `LinearPMap.gaffneyLaplacian_ker_eq_inf`, `LinearPMap.isClosed_gaffneyLaplacian_ker`,
  `LinearPMap.harmonicSubspace_eq_ker`, `LinearPMap.szegoProjection_gaffneyLaplacian_eq_zero`
- `LinearPMap.IsGreenNeumannOperator.unique`, `LinearPMap.unitary_comm_szegoProjection`,
  `LinearPMap.IsGreenNeumannOperator.hodge_decomposition`,
  `LinearPMap.IsGreenNeumannOperator.szegoProjection_comp`,
  `LinearPMap.IsGreenNeumannOperator.comp_szegoProjection`,
  `LinearPMap.IsGreenNeumannOperator.apply_gaffneyLaplacian`,
  `LinearPMap.IsGreenNeumannOperator.adjoint_eq_self`,
  `LinearPMap.IsGreenNeumannOperator.unitary_comm`,
  `LinearPMap.IsGreenNeumannOperator.unitary_comm_of_intertwines`
- `Complex.heisenbergSzegoPhase`, `Complex.im_heisenbergSzegoPhase`,
  `Complex.im_heisenbergSzegoPhase_nonneg`, `Complex.heisenbergSzegoPhase_eq_zero_iff`
- `LinearPMap.rossiDiagOp`, `LinearPMap.isSelfAdjoint_rossiDiagOp`, `LinearPMap.ker_rossiDiagOp`,
  `LinearPMap.not_isClosed_range_rossiDiagOp`, `LinearPMap.rossiHarmonicSeq`,
  `LinearPMap.not_exists_isGreenNeumannOperator_rossiDiagOp`, `LinearPMap.euclidTwoSndProj`,
  `LinearPMap.isGreenNeumannOperator_euclidTwoSndProj`
-/

public section
noncomputable section
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace LinearPMap lp

namespace LinearPMap
section GaffneyAndSzegoDefs

variable {H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The two-step Hilbert-space Gaffney–Kohn Laplacian `□ := S₀† S₀ + d₁† d₁` of partially defined
linear operators `S₀ : H₁ →ₗ.[ℂ] H₀` and `d₁ : H₁ →ₗ.[ℂ] H₂`, defined on
`S₀.adjointComp.domain ⊓ d₁.adjointComp.domain`. -/
def gaffneyLaplacian (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) : H₁ →ₗ.[ℂ] H₁ :=
  S₀.adjointComp + d₁.adjointComp

/-- Definitional unfolding of `gaffneyLaplacian`. -/
theorem gaffneyLaplacian_def (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    gaffneyLaplacian S₀ d₁ = S₀.adjointComp + d₁.adjointComp := by rfl

/-- Domain membership characterization for `gaffneyLaplacian S₀ d₁`. -/
@[simp, grind =] theorem mem_gaffneyLaplacian_domain (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂)
    (u : H₁) : u ∈ (gaffneyLaplacian S₀ d₁).domain ↔
      u ∈ S₀.adjointComp.domain ∧ u ∈ d₁.adjointComp.domain := by rw [gaffneyLaplacian_def]; rfl

/-- Pointwise evaluation formula for `gaffneyLaplacian S₀ d₁`. -/
@[simp, grind =] theorem gaffneyLaplacian_apply (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂)
    (u : (gaffneyLaplacian S₀ d₁).domain) : gaffneyLaplacian S₀ d₁ u =
      S₀.adjointComp ⟨u, ((mem_gaffneyLaplacian_domain S₀ d₁ u).mp u.2).1⟩ +
        d₁.adjointComp ⟨u, ((mem_gaffneyLaplacian_domain S₀ d₁ u).mp u.2).2⟩ := by rfl

/-- Every vector in `(gaffneyLaplacian S₀ d₁).domain` belongs to `S₀.domain`. -/
theorem gaffneyLaplacian_domain_le_left (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    (gaffneyLaplacian S₀ d₁).domain ≤ S₀.domain :=
  fun _ hu ↦ S₀.adjointComp_domain_le ((mem_gaffneyLaplacian_domain S₀ d₁ _).mp hu).1

/-- Every vector in `(gaffneyLaplacian S₀ d₁).domain` belongs to `d₁.domain`. -/
theorem gaffneyLaplacian_domain_le_right (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    (gaffneyLaplacian S₀ d₁).domain ≤ d₁.domain :=
  fun _ hu ↦ d₁.adjointComp_domain_le ((mem_gaffneyLaplacian_domain S₀ d₁ _).mp hu).2

/-- The closed harmonic subspace `𝓗 := closure (ker □)` of `gaffneyLaplacian S₀ d₁` in `H₁`. -/
def harmonicSubspace (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) : Submodule ℂ H₁ :=
  (gaffneyLaplacian S₀ d₁).ker.topologicalClosure

/-- Definitional unfolding of `harmonicSubspace`. -/
theorem harmonicSubspace_def (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    harmonicSubspace S₀ d₁ = (gaffneyLaplacian S₀ d₁).ker.topologicalClosure := by rfl

/-- Membership characterization for `harmonicSubspace S₀ d₁`. -/
@[simp, grind =] theorem mem_harmonicSubspace_iff (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (u : H₁) :
    u ∈ harmonicSubspace S₀ d₁ ↔ u ∈ (gaffneyLaplacian S₀ d₁).ker.topologicalClosure := by
  rw [harmonicSubspace_def]

/-- The harmonic subspace `harmonicSubspace S₀ d₁` is topologically closed in `H₁`. -/
theorem isClosed_harmonicSubspace (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    _root_.IsClosed (harmonicSubspace S₀ d₁ : Set H₁) := by
  rw [harmonicSubspace_def]; exact (gaffneyLaplacian S₀ d₁).ker.isClosed_topologicalClosure

/-- As a closed subspace of the complete space `H₁`, `harmonicSubspace S₀ d₁` is complete. -/
instance instCompleteSpaceHarmonicSubspace (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    CompleteSpace (harmonicSubspace S₀ d₁) :=
  (isClosed_harmonicSubspace S₀ d₁).completeSpace_coe

/-- The orthogonal harmonic (Szegő) projection `Π_𝓗 : H₁ →L[ℂ] H₁` onto `harmonicSubspace S₀ d₁`. -/
def szegoProjection (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) : H₁ →L[ℂ] H₁ :=
  (harmonicSubspace S₀ d₁).starProjection

/-- Definitional unfolding of `szegoProjection`. -/
theorem szegoProjection_def (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    szegoProjection S₀ d₁ = (harmonicSubspace S₀ d₁).starProjection := by rfl

/-- The Szegő projection maps every vector into `harmonicSubspace S₀ d₁`. -/
theorem szegoProjection_apply_mem (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (u : H₁) :
    szegoProjection S₀ d₁ u ∈ harmonicSubspace S₀ d₁ := by
  rw [szegoProjection_def]; exact Submodule.starProjection_apply_mem (harmonicSubspace S₀ d₁) u

/-- Operator idempotence `Π_𝓗 ∘ Π_𝓗 = Π_𝓗` of `szegoProjection S₀ d₁`. -/
@[simp, grind =] theorem szegoProjection_comp_self (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    (szegoProjection S₀ d₁).comp (szegoProjection S₀ d₁) = szegoProjection S₀ d₁ := by
  rw [szegoProjection_def]; exact (harmonicSubspace S₀ d₁).isIdempotentElem_starProjection

/-- Pointwise idempotence `Π_𝓗 (Π_𝓗 u) = Π_𝓗 u` of `szegoProjection S₀ d₁`. -/
@[simp, grind =] theorem szegoProjection_idem (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (u : H₁) :
    szegoProjection S₀ d₁ (szegoProjection S₀ d₁ u) = szegoProjection S₀ d₁ u :=
  DFunLike.congr_fun (szegoProjection_comp_self S₀ d₁) u

/-- The Szegő projection `szegoProjection S₀ d₁` is self-adjoint. -/
@[simp, grind =] theorem adjoint_szegoProjection (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    (szegoProjection S₀ d₁).adjoint = szegoProjection S₀ d₁ := by
  rw [szegoProjection_def]
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, Submodule.inner_starProjection_left_eq_right]

/-- Fixed-point characterization of `szegoProjection S₀ d₁`: `Π_𝓗 u = u ↔ u ∈ 𝓗`. -/
@[simp] theorem szegoProjection_eq_self_iff (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (u : H₁) :
    szegoProjection S₀ d₁ u = u ↔ u ∈ harmonicSubspace S₀ d₁ := by
  rw [szegoProjection_def]; exact Submodule.starProjection_eq_self_iff

/-- Kernel characterization of `szegoProjection S₀ d₁`: `Π_𝓗 u = 0 ↔ u ∈ 𝓗ᗮ`. -/
@[simp, grind =] theorem szegoProjection_eq_zero_iff (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂)
    (u : H₁) : szegoProjection S₀ d₁ u = 0 ↔ u ∈ (harmonicSubspace S₀ d₁)ᗮ := by
  rw [szegoProjection_def]; exact Submodule.starProjection_apply_eq_zero_iff _

/-- Every residual `u - szegoProjection S₀ d₁ u` is orthogonal to `harmonicSubspace S₀ d₁`. -/
theorem sub_szegoProjection_mem_orthogonal (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (u : H₁) :
    u - szegoProjection S₀ d₁ u ∈ (harmonicSubspace S₀ d₁)ᗮ := by
  rw [szegoProjection_def]; exact Submodule.sub_starProjection_mem_orthogonal u

/-- The Toeplitz compression `T_P := Π_𝓗 ∘ P ∘ Π_𝓗` of a bounded operator `P : H₁ →L[ℂ] H₁` by
the Szegő projection `szegoProjection S₀ d₁`. -/
def toeplitzCompression (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂)
    (P : H₁ →L[ℂ] H₁) : H₁ →L[ℂ] H₁ :=
  (szegoProjection S₀ d₁).comp (P.comp (szegoProjection S₀ d₁))

/-- Definitional unfolding of `toeplitzCompression`. -/
theorem toeplitzCompression_def (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (P : H₁ →L[ℂ] H₁) :
    toeplitzCompression S₀ d₁ P =
      (szegoProjection S₀ d₁).comp (P.comp (szegoProjection S₀ d₁)) := by rfl

/-- Pointwise evaluation formula for `toeplitzCompression S₀ d₁ P`. -/
@[simp, grind =] theorem toeplitzCompression_apply (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂)
    (P : H₁ →L[ℂ] H₁) (u : H₁) :
    toeplitzCompression S₀ d₁ P u = szegoProjection S₀ d₁ (P (szegoProjection S₀ d₁ u)) := by
  rw [toeplitzCompression_def]; rfl

/-- Toeplitz compression of the zero operator vanishes. -/
@[simp, grind =] theorem toeplitzCompression_zero (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    toeplitzCompression S₀ d₁ 0 = 0 := by ext u; simp

/-- Toeplitz compression of the identity operator equals `szegoProjection S₀ d₁`. -/
@[simp, grind =] theorem toeplitzCompression_id (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) :
    toeplitzCompression S₀ d₁ (ContinuousLinearMap.id ℂ H₁) = szegoProjection S₀ d₁ := by
  ext u; simp

/-- Toeplitz compression of `szegoProjection S₀ d₁` equals `szegoProjection S₀ d₁`. -/
@[simp, grind =] theorem toeplitzCompression_szegoProjection (S₀ : H₁ →ₗ.[ℂ] H₀)
    (d₁ : H₁ →ₗ.[ℂ] H₂) :
    toeplitzCompression S₀ d₁ (szegoProjection S₀ d₁) = szegoProjection S₀ d₁ := by ext u; simp

/-- Left composition with `szegoProjection S₀ d₁` leaves `toeplitzCompression S₀ d₁ P` invariant. -/
@[simp, grind =] theorem szegoProjection_comp_toeplitzCompression (S₀ : H₁ →ₗ.[ℂ] H₀)
    (d₁ : H₁ →ₗ.[ℂ] H₂) (P : H₁ →L[ℂ] H₁) :
    (szegoProjection S₀ d₁).comp (toeplitzCompression S₀ d₁ P) = toeplitzCompression S₀ d₁ P := by
  ext u; simp

/-- Right composition with `szegoProjection S₀ d₁` leaves `toeplitzCompression S₀ d₁ P`
invariant. -/
@[simp, grind =] theorem toeplitzCompression_comp_szegoProjection (S₀ : H₁ →ₗ.[ℂ] H₀)
    (d₁ : H₁ →ₗ.[ℂ] H₂) (P : H₁ →L[ℂ] H₁) :
    (toeplitzCompression S₀ d₁ P).comp (szegoProjection S₀ d₁) = toeplitzCompression S₀ d₁ P := by
  ext u; simp

/-- Adjoint equivariance of Toeplitz compression: `(T_P)† = T_{P†}`. -/
@[simp, grind =] theorem adjoint_toeplitzCompression (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂)
    (P : H₁ →L[ℂ] H₁) :
    (toeplitzCompression S₀ d₁ P).adjoint = toeplitzCompression S₀ d₁ P.adjoint := by
  rw [toeplitzCompression_def, toeplitzCompression_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_szegoProjection, ContinuousLinearMap.comp_assoc]

/-- A bounded operator `N : H₁ →L[ℂ] H₁` is a Green–Neumann operator for `(S₀, d₁)` if for every
`u : H₁`, `N u` lies in `(harmonicSubspace S₀ d₁)ᗮ ∩ (gaffneyLaplacian S₀ d₁).domain` and solves
`gaffneyLaplacian S₀ d₁ ⟨N u, _⟩ = u - szegoProjection S₀ d₁ u`. -/
def IsGreenNeumannOperator (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (N : H₁ →L[ℂ] H₁) : Prop :=
  ∀ u : H₁, N u ∈ (harmonicSubspace S₀ d₁)ᗮ ∧
    ∃ hNu : N u ∈ (gaffneyLaplacian S₀ d₁).domain,
      gaffneyLaplacian S₀ d₁ ⟨N u, hNu⟩ = u - szegoProjection S₀ d₁ u

/-- Definitional unfolding of `IsGreenNeumannOperator`. -/
theorem isGreenNeumannOperator_def (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂) (N : H₁ →L[ℂ] H₁) :
    IsGreenNeumannOperator S₀ d₁ N =
      ∀ u : H₁, N u ∈ (harmonicSubspace S₀ d₁)ᗮ ∧
        ∃ hNu : N u ∈ (gaffneyLaplacian S₀ d₁).domain,
          gaffneyLaplacian S₀ d₁ ⟨N u, hNu⟩ = u - szegoProjection S₀ d₁ u := by rfl

/-- Equivalence characterization of `IsGreenNeumannOperator`. -/
@[simp, grind =] theorem isGreenNeumannOperator_iff (S₀ : H₁ →ₗ.[ℂ] H₀) (d₁ : H₁ →ₗ.[ℂ] H₂)
    (N : H₁ →L[ℂ] H₁) :
    IsGreenNeumannOperator S₀ d₁ N ↔
      ∀ u : H₁, N u ∈ (harmonicSubspace S₀ d₁)ᗮ ∧
        ∃ hNu : N u ∈ (gaffneyLaplacian S₀ d₁).domain,
          gaffneyLaplacian S₀ d₁ ⟨N u, hNu⟩ = u - szegoProjection S₀ d₁ u := by
  rw [isGreenNeumannOperator_def]

end GaffneyAndSzegoDefs
section DirichletFormAndKernel

variable {H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {S₀ : H₁ →ₗ.[ℂ] H₀} {d₁ : H₁ →ₗ.[ℂ] H₂}

/-- Sesquilinear Gaffney Dirichlet identity: when `S₀` and `d₁` have dense domains,
`⟪□ u, v⟫ = ⟪S₀ u, S₀ v⟫ + ⟪d₁ u, d₁ v⟫` for all `u, v ∈ Dom(□)`. -/
theorem inner_gaffneyLaplacian (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) (u v : (gaffneyLaplacian S₀ d₁).domain) :
    ⟪gaffneyLaplacian S₀ d₁ u, (v : H₁)⟫_ℂ =
      ⟪S₀ ⟨u, gaffneyLaplacian_domain_le_left S₀ d₁ u.2⟩,
        S₀ ⟨v, gaffneyLaplacian_domain_le_left S₀ d₁ v.2⟩⟫_ℂ +
      ⟪d₁ ⟨u, gaffneyLaplacian_domain_le_right S₀ d₁ u.2⟩,
        d₁ ⟨v, gaffneyLaplacian_domain_le_right S₀ d₁ v.2⟩⟫_ℂ := by
  rw [gaffneyLaplacian_apply, inner_add_left,
    S₀.inner_adjointComp hd₀ ⟨u, ((mem_gaffneyLaplacian_domain S₀ d₁ u).mp u.2).1⟩
      (gaffneyLaplacian_domain_le_left S₀ d₁ v.2),
    d₁.inner_adjointComp hd₁ ⟨u, ((mem_gaffneyLaplacian_domain S₀ d₁ u).mp u.2).2⟩
      (gaffneyLaplacian_domain_le_right S₀ d₁ v.2)]

/-- Formal symmetry `⟪□ u, v⟫ = ⟪u, □ v⟫` of `gaffneyLaplacian S₀ d₁` when `S₀` and `d₁` have
dense domains. -/
theorem inner_gaffneyLaplacian_symm (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) (u v : (gaffneyLaplacian S₀ d₁).domain) :
    ⟪gaffneyLaplacian S₀ d₁ u, (v : H₁)⟫_ℂ = ⟪(u : H₁), gaffneyLaplacian S₀ d₁ v⟫_ℂ := by
  rw [inner_gaffneyLaplacian hd₀ hd₁ u v, ← inner_conj_symm (u : H₁),
    inner_gaffneyLaplacian hd₀ hd₁ v u, RingHom.map_add, inner_conj_symm, inner_conj_symm]

/-- Quadratic Gaffney Dirichlet identity `⟪□ u, u⟫ = ‖S₀ u‖² + ‖d₁ u‖²` when `S₀` and `d₁` have
dense domains. -/
theorem inner_gaffneyLaplacian_self (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) (u : (gaffneyLaplacian S₀ d₁).domain) :
    ⟪gaffneyLaplacian S₀ d₁ u, (u : H₁)⟫_ℂ =
      ((‖S₀ ⟨u, gaffneyLaplacian_domain_le_left S₀ d₁ u.2⟩‖ ^ 2 +
        ‖d₁ ⟨u, gaffneyLaplacian_domain_le_right S₀ d₁ u.2⟩‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_gaffneyLaplacian hd₀ hd₁ u u, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- Harmonic kernel intersection identity `ker(□) = ker(S₀) ⊓ ker(d₁)` when `S₀` and `d₁` have
dense domains. -/
theorem gaffneyLaplacian_ker_eq_inf (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) :
    (gaffneyLaplacian S₀ d₁).ker = S₀.ker ⊓ d₁.ker := by
  ext u
  rw [mem_ker_iff, Submodule.mem_inf, mem_ker_iff, mem_ker_iff]
  constructor
  · rintro ⟨w, rfl, hw0⟩
    have hself := inner_gaffneyLaplacian_self hd₀ hd₁ w
    rw [hw0, inner_zero_left, eq_comm, Complex.ofReal_eq_zero] at hself
    have hn₀ : 0 ≤ ‖S₀ ⟨w, gaffneyLaplacian_domain_le_left S₀ d₁ w.2⟩‖ ^ 2 := sq_nonneg _
    have hn₁ : 0 ≤ ‖d₁ ⟨w, gaffneyLaplacian_domain_le_right S₀ d₁ w.2⟩‖ ^ 2 := sq_nonneg _
    exact ⟨⟨⟨w, gaffneyLaplacian_domain_le_left S₀ d₁ w.2⟩, rfl,
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩,
      ⟨⟨w, gaffneyLaplacian_domain_le_right S₀ d₁ w.2⟩, rfl,
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩⟩
  · rintro ⟨⟨w₀, rfl, hw₀⟩, ⟨w₁, hw₁eq, hw₁⟩⟩
    have hdom₀ : (w₀ : H₁) ∈ S₀.adjointComp.domain :=
      S₀.mem_adjointComp_domain.mpr ⟨w₀.2, hw₀ ▸ S₀†.domain.zero_mem⟩
    have hmem₁ : (w₀ : H₁) ∈ d₁.domain := hw₁eq.symm ▸ w₁.2
    have hval₁ : d₁ ⟨w₀, hmem₁⟩ = 0 := (congrArg d₁ (Subtype.ext hw₁eq)).trans hw₁
    have hdom₁ : (w₀ : H₁) ∈ d₁.adjointComp.domain :=
      d₁.mem_adjointComp_domain.mpr ⟨hmem₁, hval₁ ▸ d₁†.domain.zero_mem⟩
    refine ⟨⟨w₀, (mem_gaffneyLaplacian_domain S₀ d₁ w₀).mpr ⟨hdom₀, hdom₁⟩⟩, rfl, ?_⟩
    rw [gaffneyLaplacian_apply, S₀.adjointComp_apply, d₁.adjointComp_apply,
      (Subtype.ext hw₀ : (⟨S₀ ⟨w₀, S₀.adjointComp_domain_le hdom₀⟩, _⟩ : S₀†.domain) = 0),
      (Subtype.ext hval₁ : (⟨d₁ ⟨w₀, d₁.adjointComp_domain_le hdom₁⟩, _⟩ : d₁†.domain) = 0),
      LinearPMap.map_zero, LinearPMap.map_zero, add_zero]

/-- Pointwise harmonic kernel characterization: `u ∈ ker(□)` iff `u ∈ Dom(S₀)`, `u ∈ Dom(d₁)`,
`S₀ u = 0`, and `d₁ u = 0`. -/
theorem mem_gaffneyLaplacian_ker_iff (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) (u : H₁) :
    u ∈ (gaffneyLaplacian S₀ d₁).ker ↔
      ∃ (h₀ : u ∈ S₀.domain) (h₁ : u ∈ d₁.domain), S₀ ⟨u, h₀⟩ = 0 ∧ d₁ ⟨u, h₁⟩ = 0 := by
  rw [gaffneyLaplacian_ker_eq_inf hd₀ hd₁, Submodule.mem_inf, mem_ker_iff, mem_ker_iff]
  refine ⟨fun ⟨⟨w₀, hw₀, hz₀⟩, ⟨w₁, hw₁, hz₁⟩⟩ ↦ ?_,
    fun ⟨h₀, h₁, hz₀, hz₁⟩ ↦ ⟨⟨⟨u, h₀⟩, rfl, hz₀⟩, ⟨⟨u, h₁⟩, rfl, hz₁⟩⟩⟩
  subst hw₀
  exact ⟨w₀.2, hw₁.symm ▸ w₁.2, hz₀, (congrArg d₁ (Subtype.ext hw₁)).trans hz₁⟩

private lemma isClosed_ker_of_isClosed {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {T : E →ₗ.[ℂ] F} (hT : T.IsClosed) : _root_.IsClosed (T.ker : Set E) := by
  have heq : (T.ker : Set E) = (fun x : E ↦ (x, (0 : F))) ⁻¹' (T.graph : Set (E × F)) := by
    ext x; simp only [Set.mem_preimage, SetLike.mem_coe, mem_ker_iff, mem_graph_iff]
    exact ⟨fun ⟨y, hy₁, hy₂⟩ ↦ ⟨y, hy₁.symm, hy₂⟩, fun ⟨y, hy₁, hy₂⟩ ↦ ⟨y, hy₁.symm, hy₂⟩⟩
  rw [heq]; exact hT.preimage (continuous_id.prodMk continuous_const)

/-- When `S₀` and `d₁` are closed and densely defined, `(gaffneyLaplacian S₀ d₁).ker` is closed
in `H₁`. -/
theorem isClosed_gaffneyLaplacian_ker (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) (hc₀ : S₀.IsClosed) (hc₁ : d₁.IsClosed) :
    _root_.IsClosed ((gaffneyLaplacian S₀ d₁).ker : Set H₁) := by
  rw [gaffneyLaplacian_ker_eq_inf hd₀ hd₁]
  exact (isClosed_ker_of_isClosed hc₀).inter (isClosed_ker_of_isClosed hc₁)

/-- When `S₀` and `d₁` are closed and densely defined, `harmonicSubspace S₀ d₁` coincides with
`(gaffneyLaplacian S₀ d₁).ker`. -/
theorem harmonicSubspace_eq_ker (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) (hc₀ : S₀.IsClosed) (hc₁ : d₁.IsClosed) :
    harmonicSubspace S₀ d₁ = (gaffneyLaplacian S₀ d₁).ker := by
  rw [harmonicSubspace_def]
  exact (isClosed_gaffneyLaplacian_ker hd₀ hd₁ hc₀ hc₁).submodule_topologicalClosure_eq

/-- When `S₀` and `d₁` are closed and densely defined, every Szegő projection value lies in
`(gaffneyLaplacian S₀ d₁).ker`. -/
theorem szegoProjection_mem_ker (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) (hc₀ : S₀.IsClosed) (hc₁ : d₁.IsClosed) (u : H₁) :
    szegoProjection S₀ d₁ u ∈ (gaffneyLaplacian S₀ d₁).ker := by
  rw [← harmonicSubspace_eq_ker hd₀ hd₁ hc₀ hc₁]; exact szegoProjection_apply_mem S₀ d₁ u

/-- Every vector in the range of `gaffneyLaplacian S₀ d₁` is orthogonal to
`harmonicSubspace S₀ d₁` when `S₀` and `d₁` have dense domains. -/
theorem gaffneyLaplacian_mem_harmonicSubspace_orthogonal (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) (u : (gaffneyLaplacian S₀ d₁).domain) :
    gaffneyLaplacian S₀ d₁ u ∈ (harmonicSubspace S₀ d₁)ᗮ := by
  have hclosure : (harmonicSubspace S₀ d₁)ᗮ = (gaffneyLaplacian S₀ d₁).kerᗮ := by
    rw [harmonicSubspace_def, ← Submodule.orthogonal_orthogonal_eq_closure,
      Submodule.triorthogonal_eq_orthogonal]
  rw [hclosure, Submodule.mem_orthogonal]
  intro k hk
  rcases mem_ker_iff.mp hk with ⟨v, rfl, hv0⟩
  rw [← inner_gaffneyLaplacian_symm hd₀ hd₁ v u, hv0, inner_zero_left]

/-- Exact annihilation `Π_𝓗 (□ u) = 0` for all `u ∈ Dom(□)` when `S₀` and `d₁` have dense
domains. -/
theorem szegoProjection_gaffneyLaplacian_eq_zero (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) (u : (gaffneyLaplacian S₀ d₁).domain) :
    szegoProjection S₀ d₁ (gaffneyLaplacian S₀ d₁ u) = 0 :=
  (szegoProjection_eq_zero_iff S₀ d₁ _).mpr
    (gaffneyLaplacian_mem_harmonicSubspace_orthogonal hd₀ hd₁ u)

end DirichletFormAndKernel
section GreenNeumannAndEquivariance

variable {H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {S₀ : H₁ →ₗ.[ℂ] H₀} {d₁ : H₁ →ₗ.[ℂ] H₂}

private lemma eq_zero_of_mem_ker_of_mem_harmonicSubspace_orthogonal {x : H₁}
    (hker : x ∈ (gaffneyLaplacian S₀ d₁).ker) (horth : x ∈ (harmonicSubspace S₀ d₁)ᗮ) : x = 0 := by
  have hmem : x ∈ harmonicSubspace S₀ d₁ ⊓ (harmonicSubspace S₀ d₁)ᗮ :=
    ⟨(mem_harmonicSubspace_iff S₀ d₁ x).mpr
      ((gaffneyLaplacian S₀ d₁).ker.le_topologicalClosure hker), horth⟩
  rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem

/-- Every vector `N u` in the image of a Green–Neumann operator is orthogonal to
`harmonicSubspace S₀ d₁`. -/
theorem IsGreenNeumannOperator.apply_mem_orthogonal {N : H₁ →L[ℂ] H₁}
    (hN : IsGreenNeumannOperator S₀ d₁ N) (u : H₁) : N u ∈ (harmonicSubspace S₀ d₁)ᗮ :=
  ((isGreenNeumannOperator_iff S₀ d₁ N).mp hN u).1

/-- Every vector `N u` in the image of a Green–Neumann operator belongs to
`(gaffneyLaplacian S₀ d₁).domain`. -/
theorem IsGreenNeumannOperator.apply_mem_domain {N : H₁ →L[ℂ] H₁}
    (hN : IsGreenNeumannOperator S₀ d₁ N) (u : H₁) : N u ∈ (gaffneyLaplacian S₀ d₁).domain :=
  ((isGreenNeumannOperator_iff S₀ d₁ N).mp hN u).2.choose

/-- Applying `gaffneyLaplacian S₀ d₁` to `N u` produces `u - szegoProjection S₀ d₁ u`. -/
theorem IsGreenNeumannOperator.gaffneyLaplacian_apply {N : H₁ →L[ℂ] H₁}
    (hN : IsGreenNeumannOperator S₀ d₁ N) (u : H₁) :
    gaffneyLaplacian S₀ d₁ ⟨N u, hN.apply_mem_domain u⟩ = u - szegoProjection S₀ d₁ u :=
  ((isGreenNeumannOperator_iff S₀ d₁ N).mp hN u).2.choose_spec

/-- Uniqueness of the bounded Green–Neumann operator for `(S₀, d₁)`. -/
theorem IsGreenNeumannOperator.unique {N₁ N₂ : H₁ →L[ℂ] H₁}
    (h₁ : IsGreenNeumannOperator S₀ d₁ N₁) (h₂ : IsGreenNeumannOperator S₀ d₁ N₂) : N₁ = N₂ := by
  ext u
  have hker : N₁ u - N₂ u ∈ (gaffneyLaplacian S₀ d₁).ker := by
    refine mem_ker_iff.mpr ⟨⟨N₁ u, h₁.apply_mem_domain u⟩ - ⟨N₂ u, h₂.apply_mem_domain u⟩,
      rfl, ?_⟩
    rw [LinearPMap.map_sub, h₁.gaffneyLaplacian_apply u, h₂.gaffneyLaplacian_apply u, sub_self]
  exact sub_eq_zero.mp <| eq_zero_of_mem_ker_of_mem_harmonicSubspace_orthogonal hker
    (Submodule.sub_mem _ (h₁.apply_mem_orthogonal u) (h₂.apply_mem_orthogonal u))

/-- Orthogonal Hodge decomposition `u = Π_𝓗 u + □ (N u)` induced by a Green–Neumann operator `N`. -/
theorem IsGreenNeumannOperator.hodge_decomposition {N : H₁ →L[ℂ] H₁}
    (hN : IsGreenNeumannOperator S₀ d₁ N) (u : H₁) :
    u = szegoProjection S₀ d₁ u + gaffneyLaplacian S₀ d₁ ⟨N u, hN.apply_mem_domain u⟩ := by
  rw [hN.gaffneyLaplacian_apply u, add_sub_cancel]

/-- Orthogonality `⟪Π_𝓗 u, □ (N u)⟫ = 0` of the two summands in the Hodge decomposition. -/
theorem IsGreenNeumannOperator.inner_szegoProjection_gaffneyLaplacian {N : H₁ →L[ℂ] H₁}
    (hN : IsGreenNeumannOperator S₀ d₁ N) (u : H₁) :
    ⟪szegoProjection S₀ d₁ u, gaffneyLaplacian S₀ d₁ ⟨N u, hN.apply_mem_domain u⟩⟫_ℂ = 0 := by
  rw [hN.gaffneyLaplacian_apply u]
  exact (Submodule.mem_orthogonal _ _).mp (sub_szegoProjection_mem_orthogonal S₀ d₁ u) _
    (szegoProjection_apply_mem S₀ d₁ u)

/-- Left harmonic annihilation `Π_𝓗 ∘ N = 0` for a Green–Neumann operator `N`. -/
theorem IsGreenNeumannOperator.szegoProjection_comp {N : H₁ →L[ℂ] H₁}
    (hN : IsGreenNeumannOperator S₀ d₁ N) : (szegoProjection S₀ d₁).comp N = 0 := by
  ext u; exact (szegoProjection_eq_zero_iff S₀ d₁ (N u)).mpr (hN.apply_mem_orthogonal u)

/-- Right harmonic annihilation `N ∘ Π_𝓗 = 0` for a Green–Neumann operator `N`. -/
theorem IsGreenNeumannOperator.comp_szegoProjection {N : H₁ →L[ℂ] H₁}
    (hN : IsGreenNeumannOperator S₀ d₁ N) : N.comp (szegoProjection S₀ d₁) = 0 := by
  ext u
  have hker : N (szegoProjection S₀ d₁ u) ∈ (gaffneyLaplacian S₀ d₁).ker := by
    refine mem_ker_iff.mpr ⟨⟨N (szegoProjection S₀ d₁ u), hN.apply_mem_domain _⟩, rfl, ?_⟩
    rw [hN.gaffneyLaplacian_apply, szegoProjection_idem, sub_self]
  exact eq_zero_of_mem_ker_of_mem_harmonicSubspace_orthogonal hker (hN.apply_mem_orthogonal _)

/-- Left-inverse identity `N (□ w) = w - Π_𝓗 w` for all `w ∈ Dom(□)` when `S₀` and `d₁` are
closed and densely defined. -/
theorem IsGreenNeumannOperator.apply_gaffneyLaplacian (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) (hc₀ : S₀.IsClosed) (hc₁ : d₁.IsClosed)
    {N : H₁ →L[ℂ] H₁} (hN : IsGreenNeumannOperator S₀ d₁ N)
    (w : (gaffneyLaplacian S₀ d₁).domain) :
    N (gaffneyLaplacian S₀ d₁ w) = (w : H₁) - szegoProjection S₀ d₁ w := by
  let v : H₁ := (w : H₁) - szegoProjection S₀ d₁ w
  have hv_orth : v ∈ (harmonicSubspace S₀ d₁)ᗮ := sub_szegoProjection_mem_orthogonal S₀ d₁ w
  rcases mem_ker_iff.mp (szegoProjection_mem_ker hd₀ hd₁ hc₀ hc₁ w) with ⟨z, hz_eq, hz_val⟩
  have hv_dom : v ∈ (gaffneyLaplacian S₀ d₁).domain := by
    change (w : H₁) - szegoProjection S₀ d₁ w ∈ (gaffneyLaplacian S₀ d₁).domain
    rw [hz_eq]; exact (gaffneyLaplacian S₀ d₁).domain.sub_mem w.2 z.2
  have hv_apply : gaffneyLaplacian S₀ d₁ ⟨v, hv_dom⟩ = gaffneyLaplacian S₀ d₁ w := by
    have hsub : (⟨v, hv_dom⟩ : (gaffneyLaplacian S₀ d₁).domain) = w - z :=
      Subtype.ext (by simp [v, hz_eq])
    rw [hsub, LinearPMap.map_sub, hz_val, sub_zero]
  have hNw_apply : gaffneyLaplacian S₀ d₁
      ⟨N (gaffneyLaplacian S₀ d₁ w), hN.apply_mem_domain _⟩ = gaffneyLaplacian S₀ d₁ w := by
    rw [hN.gaffneyLaplacian_apply, szegoProjection_gaffneyLaplacian_eq_zero hd₀ hd₁ w, sub_zero]
  have hdiff_ker : N (gaffneyLaplacian S₀ d₁ w) - v ∈ (gaffneyLaplacian S₀ d₁).ker := by
    refine mem_ker_iff.mpr
      ⟨⟨N (gaffneyLaplacian S₀ d₁ w), hN.apply_mem_domain _⟩ - ⟨v, hv_dom⟩, rfl, ?_⟩
    rw [LinearPMap.map_sub, hNw_apply, hv_apply, sub_self]
  exact sub_eq_zero.mp <| eq_zero_of_mem_ker_of_mem_harmonicSubspace_orthogonal hdiff_ker
    (Submodule.sub_mem _ (hN.apply_mem_orthogonal _) hv_orth)

/-- Self-adjointness `N.adjoint = N` of a bounded Green–Neumann operator when `S₀` and `d₁` have
dense domains. -/
theorem IsGreenNeumannOperator.adjoint_eq_self (hd₀ : Dense (S₀.domain : Set H₁))
    (hd₁ : Dense (d₁.domain : Set H₁)) {N : H₁ →L[ℂ] H₁} (hN : IsGreenNeumannOperator S₀ d₁ N) :
    N.adjoint = N := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have horth_vu : ⟪N v, szegoProjection S₀ d₁ u⟫_ℂ = 0 := by
    rw [← inner_conj_symm,
      (Submodule.mem_orthogonal _ _).mp (hN.apply_mem_orthogonal v) _
        (szegoProjection_apply_mem S₀ d₁ u), RingHom.map_zero]
  have horth_uv : ⟪szegoProjection S₀ d₁ v, N u⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (hN.apply_mem_orthogonal u) _
      (szegoProjection_apply_mem S₀ d₁ v)
  calc
    ⟪N v, u⟫_ℂ = ⟪N v, szegoProjection S₀ d₁ u +
        gaffneyLaplacian S₀ d₁ ⟨N u, hN.apply_mem_domain u⟩⟫_ℂ := by
      conv_lhs => rw [hN.hodge_decomposition u]
    _ = ⟪(⟨N v, hN.apply_mem_domain v⟩ : (gaffneyLaplacian S₀ d₁).domain).1,
          gaffneyLaplacian S₀ d₁ ⟨N u, hN.apply_mem_domain u⟩⟫_ℂ := by
      rw [inner_add_right, horth_vu, zero_add]
    _ = ⟪gaffneyLaplacian S₀ d₁ ⟨N v, hN.apply_mem_domain v⟩, N u⟫_ℂ :=
      (inner_gaffneyLaplacian_symm hd₀ hd₁ _ _).symm
    _ = ⟪szegoProjection S₀ d₁ v +
          gaffneyLaplacian S₀ d₁ ⟨N v, hN.apply_mem_domain v⟩, N u⟫_ℂ := by
      rw [inner_add_left, horth_uv, zero_add]
    _ = ⟪v, N u⟫_ℂ := by conv_rhs => rw [hN.hodge_decomposition v]

/-- When a Green–Neumann operator exists and `S₀`, `d₁` have dense domains, the range of
`gaffneyLaplacian S₀ d₁` equals `(harmonicSubspace S₀ d₁)ᗮ`. -/
theorem IsGreenNeumannOperator.range_gaffneyLaplacian_eq_orthogonal
    (hd₀ : Dense (S₀.domain : Set H₁)) (hd₁ : Dense (d₁.domain : Set H₁))
    {N : H₁ →L[ℂ] H₁} (hN : IsGreenNeumannOperator S₀ d₁ N) :
    LinearMap.range (gaffneyLaplacian S₀ d₁).toFun = (harmonicSubspace S₀ d₁)ᗮ := by
  ext u
  refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ gaffneyLaplacian_mem_harmonicSubspace_orthogonal hd₀ hd₁ w,
    fun hu ↦ ⟨⟨N u, hN.apply_mem_domain u⟩, ?_⟩⟩
  change gaffneyLaplacian S₀ d₁ ⟨N u, hN.apply_mem_domain u⟩ = u
  rw [hN.gaffneyLaplacian_apply u, (szegoProjection_eq_zero_iff S₀ d₁ u).mpr hu, sub_zero]

/-- Any unitary equivalence `U : H₁ ≃ₗᵢ[ℂ] H₁` mapping `harmonicSubspace S₀ d₁` onto itself
commutes with `szegoProjection S₀ d₁`. -/
theorem unitary_comm_szegoProjection (U : H₁ ≃ₗᵢ[ℂ] H₁)
    (hU : (harmonicSubspace S₀ d₁).map U.toLinearIsometry.toLinearMap = harmonicSubspace S₀ d₁) :
    U.toLinearIsometry.toContinuousLinearMap ∘L szegoProjection S₀ d₁ =
      szegoProjection S₀ d₁ ∘L U.toLinearIsometry.toContinuousLinearMap := by
  have hmem_iff : ∀ x : H₁, U x ∈ harmonicSubspace S₀ d₁ ↔ x ∈ harmonicSubspace S₀ d₁ := by
    intro x; refine ⟨fun hx ↦ ?_, fun hx ↦ hU ▸ Submodule.mem_map_of_mem hx⟩
    rw [← hU] at hx; rcases hx with ⟨y, hy, hyx⟩; exact U.injective hyx ▸ hy
  ext u
  have hSu : szegoProjection S₀ d₁ (U (szegoProjection S₀ d₁ u)) =
      U (szegoProjection S₀ d₁ u) :=
    (szegoProjection_eq_self_iff S₀ d₁ _).mpr ((hmem_iff _).mpr (szegoProjection_apply_mem S₀ d₁ u))
  have hUv_orth : U (u - szegoProjection S₀ d₁ u) ∈ (harmonicSubspace S₀ d₁)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro k hk
    have hk' : U.symm k ∈ harmonicSubspace S₀ d₁ := by
      rw [← hmem_iff, U.apply_symm_apply]; exact hk
    rw [← U.apply_symm_apply k, U.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp (sub_szegoProjection_mem_orthogonal S₀ d₁ u) _ hk'
  have hdecomp : U u = U (szegoProjection S₀ d₁ u) + U (u - szegoProjection S₀ d₁ u) := by
    rw [← U.map_add, add_sub_cancel]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [hdecomp, ContinuousLinearMap.map_add, hSu, (szegoProjection_eq_zero_iff S₀ d₁ _).mpr hUv_orth,
    add_zero]

/-- Any unitary equivalence `U : H₁ ≃ₗᵢ[ℂ] H₁` preserving `harmonicSubspace S₀ d₁` and
intertwining `gaffneyLaplacian S₀ d₁` commutes with the Green–Neumann operator `N`. -/
theorem IsGreenNeumannOperator.unitary_comm {N : H₁ →L[ℂ] H₁}
    (hN : IsGreenNeumannOperator S₀ d₁ N) (U : H₁ ≃ₗᵢ[ℂ] H₁)
    (hU : (harmonicSubspace S₀ d₁).map U.toLinearIsometry.toLinearMap = harmonicSubspace S₀ d₁)
    (hdom : ∀ w : (gaffneyLaplacian S₀ d₁).domain, U w ∈ (gaffneyLaplacian S₀ d₁).domain)
    (hinter : ∀ w : (gaffneyLaplacian S₀ d₁).domain,
      gaffneyLaplacian S₀ d₁ ⟨U w, hdom w⟩ = U (gaffneyLaplacian S₀ d₁ w)) :
    U.toLinearIsometry.toContinuousLinearMap ∘L N =
      N ∘L U.toLinearIsometry.toContinuousLinearMap := by
  let UCLM : H₁ →L[ℂ] H₁ := U.toLinearIsometry.toContinuousLinearMap
  let N' : H₁ →L[ℂ] H₁ := UCLM ∘L N ∘L U.symm.toLinearIsometry.toContinuousLinearMap
  have hcommS := unitary_comm_szegoProjection (S₀ := S₀) (d₁ := d₁) U hU
  have hN' : IsGreenNeumannOperator S₀ d₁ N' := by
    rw [isGreenNeumannOperator_iff]; intro u
    have horth : N' u ∈ (harmonicSubspace S₀ d₁)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro k hk
      have hk_symm : U.symm k ∈ harmonicSubspace S₀ d₁ := by
        rw [← hU] at hk; rcases hk with ⟨y, hy, rfl⟩; simpa using hy
      change ⟪k, U (N (U.symm u))⟫_ℂ = 0
      rw [← U.apply_symm_apply k, U.inner_map_map]
      exact (Submodule.mem_orthogonal _ _).mp (hN.apply_mem_orthogonal _) _ hk_symm
    refine ⟨horth, hdom ⟨N (U.symm u), hN.apply_mem_domain (U.symm u)⟩, ?_⟩
    have hSu : U (szegoProjection S₀ d₁ (U.symm u)) = szegoProjection S₀ d₁ u := by
      simpa [UCLM, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hcommS (U.symm u)
    calc
      gaffneyLaplacian S₀ d₁ ⟨N' u, hdom ⟨N (U.symm u), hN.apply_mem_domain (U.symm u)⟩⟩
          = U (gaffneyLaplacian S₀ d₁ ⟨N (U.symm u), hN.apply_mem_domain (U.symm u)⟩) :=
            hinter ⟨N (U.symm u), hN.apply_mem_domain (U.symm u)⟩
      _ = U (U.symm u - szegoProjection S₀ d₁ (U.symm u)) := by rw [hN.gaffneyLaplacian_apply]
      _ = u - szegoProjection S₀ d₁ u := by rw [U.map_sub, U.apply_symm_apply, hSu]
  ext u
  simpa [N', UCLM, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hN'.unique hN) (U u)

/-- `LinearPMap.Intertwines` formulation of unitary equivariance for `IsGreenNeumannOperator`. -/
theorem IsGreenNeumannOperator.unitary_comm_of_intertwines {N : H₁ →L[ℂ] H₁}
    (hN : IsGreenNeumannOperator S₀ d₁ N) (U : H₁ ≃ₗᵢ[ℂ] H₁)
    (hU : (harmonicSubspace S₀ d₁).map U.toLinearIsometry.toLinearMap = harmonicSubspace S₀ d₁)
    (hinter : (gaffneyLaplacian S₀ d₁).Intertwines (gaffneyLaplacian S₀ d₁)
      U.toLinearIsometry.toContinuousLinearMap) :
    U.toLinearIsometry.toContinuousLinearMap ∘L N =
      N ∘L U.toLinearIsometry.toContinuousLinearMap :=
  hN.unitary_comm U hU hinter.mem_domain fun w ↦ (hinter.apply_eq w).symm

end GreenNeumannAndEquivariance
end LinearPMap

namespace Complex
section HeisenbergSzegoPhase

/-- Local Heisenberg–Szegő complex phase `Φ_μ((z, t), (w, s))` on `(ℂⁿ × ℝ) × (ℂⁿ × ℝ)`:
`(s - t) + (i / 2) * ∑ j, μ j * ‖z j - w j‖² + ∑ j, μ j * Im(z j * conj (w j))`. -/
def heisenbergSzegoPhase {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) : ℂ :=
  ((q.2 - p.2 : ℝ) : ℂ) + (Complex.I / 2) * ((∑ j : Fin n, μ j * ‖p.1 j - q.1 j‖ ^ 2 : ℝ) : ℂ) +
    ((∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im : ℝ) : ℂ)

/-- Definitional unfolding of `Complex.heisenbergSzegoPhase`. -/
theorem heisenbergSzegoPhase_def {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    heisenbergSzegoPhase μ p q =
      ((q.2 - p.2 : ℝ) : ℂ) +
        (Complex.I / 2) * ((∑ j : Fin n, μ j * ‖p.1 j - q.1 j‖ ^ 2 : ℝ) : ℂ) +
        ((∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im : ℝ) : ℂ) := by rfl

private lemma heisenbergSzegoPhase_eq_re_add_im {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    heisenbergSzegoPhase μ p q =
      ((q.2 - p.2 + ∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im : ℝ) : ℂ) +
        (((1 / 2 : ℝ) * ∑ j : Fin n, μ j * ‖p.1 j - q.1 j‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
  rw [heisenbergSzegoPhase_def]; push_cast; ring

/-- Imaginary part of `Complex.heisenbergSzegoPhase μ p q`. -/
@[simp, grind =] theorem im_heisenbergSzegoPhase {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    (heisenbergSzegoPhase μ p q).im = (1 / 2) * ∑ j : Fin n, μ j * ‖p.1 j - q.1 j‖ ^ 2 := by
  rw [heisenbergSzegoPhase_eq_re_add_im, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]

/-- Real part of `Complex.heisenbergSzegoPhase μ p q`. -/
@[simp, grind =] theorem re_heisenbergSzegoPhase {n : ℕ} (μ : Fin n → ℝ) (p q : (Fin n → ℂ) × ℝ) :
    (heisenbergSzegoPhase μ p q).re =
      q.2 - p.2 + ∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im := by
  rw [heisenbergSzegoPhase_eq_re_add_im, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]

/-- `Complex.heisenbergSzegoPhase` vanishes on the diagonal `p = q`. -/
@[simp, grind =] theorem heisenbergSzegoPhase_self {n : ℕ} (μ : Fin n → ℝ) (p : (Fin n → ℂ) × ℝ) :
    heisenbergSzegoPhase μ p p = 0 := by apply Complex.ext <;> simp [mul_conj]

/-- When all Levi eigenvalues satisfy `0 < μ j`, `(heisenbergSzegoPhase μ p q).im` is
nonnegative. -/
theorem im_heisenbergSzegoPhase_nonneg {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 < μ j)
    (p q : (Fin n → ℂ) × ℝ) : 0 ≤ (heisenbergSzegoPhase μ p q).im := by
  rw [im_heisenbergSzegoPhase]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ j).le (sq_nonneg _))

/-- For strictly positive Levi eigenvalues `0 < μ j`, `heisenbergSzegoPhase μ p q = 0` holds if
and only if `p = q`. -/
theorem heisenbergSzegoPhase_eq_zero_iff {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ j : Fin n, 0 < μ j)
    (p q : (Fin n → ℂ) × ℝ) : heisenbergSzegoPhase μ p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun hpq ↦ hpq ▸ heisenbergSzegoPhase_self μ p⟩
  have him : (1 / 2 : ℝ) * ∑ j : Fin n, μ j * ‖p.1 j - q.1 j‖ ^ 2 = 0 := by
    simpa using congrArg Complex.im h0
  have hsum : ∑ j : Fin n, μ j * ‖p.1 j - q.1 j‖ ^ 2 = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hμ j).le (sq_nonneg ‖p.1 j - q.1 j‖)).mp hsum
  have hp1 : p.1 = q.1 := funext fun j ↦ sub_eq_zero.mp <| norm_eq_zero.mp <| by
    rcases mul_eq_zero.mp (hall j (Finset.mem_univ j)) with hμ0 | hsq
    · exact False.elim ((hμ j).ne' hμ0)
    · exact sq_eq_zero_iff.mp hsq
  have hre : q.2 - p.2 + ∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im = 0 := by
    simpa using congrArg Complex.re h0
  have hsum_im : ∑ j : Fin n, μ j * (p.1 j * conj (q.1 j)).im = 0 := by rw [hp1]; simp [mul_conj]
  exact Prod.ext hp1 (by linarith)

/-- Off-diagonal nonvanishing witness for `heisenbergSzegoPhase` on `(Fin 1 → ℂ) × ℝ`. -/
theorem exists_heisenbergSzegoPhase_ne_zero :
    Nontrivial ((Fin 1 → ℂ) × ℝ) ∧ ∃ (μ : Fin 1 → ℝ) (p q : (Fin 1 → ℂ) × ℝ),
      (∀ j, 0 < μ j) ∧ p ≠ q ∧ 0 < (heisenbergSzegoPhase μ p q).im ∧
        heisenbergSzegoPhase μ p q ≠ 0 := by
  have hne : ((fun _ : Fin 1 ↦ (1 : ℂ), (0 : ℝ)) : (Fin 1 → ℂ) × ℝ) ≠ (0, 0) := fun h ↦ by
    have h1 := congr_fun (congrArg Prod.fst h) 0; norm_num at h1
  refine ⟨inferInstance, fun _ ↦ 1, (fun _ ↦ 1, 0), (0, 0), fun _ ↦ one_pos, hne, ?_, ?_⟩
  · rw [im_heisenbergSzegoPhase]; simp
  · rwa [ne_eq, heisenbergSzegoPhase_eq_zero_iff (fun _ ↦ one_pos)]

end HeisenbergSzegoPhase
end Complex

namespace LinearPMap
section BoundedGaffneyHelper

private lemma isClosed_toPMap_top {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) : (T.toLinearMap.toPMap ⊤).IsClosed := by
  have heq : ((T.toLinearMap.toPMap ⊤).graph : Set (E × F)) = {p | p.2 = T p.1} := by
    ext ⟨x, y⟩; simp [mem_graph_iff, eq_comm]
  rw [LinearPMap.IsClosed, heq]; exact isClosed_eq continuous_snd (T.continuous.comp continuous_fst)

private lemma gaffneyLaplacian_zero_toPMap_top_domain {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hsym : ∀ x y : E, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) :
    (gaffneyLaplacian (0 : E →ₗ.[ℂ] E) (T.toLinearMap.toPMap ⊤)).domain = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [mem_gaffneyLaplacian_domain]
  refine ⟨(0 : E →ₗ.[ℂ] E).mem_adjointComp_domain.mpr ⟨Submodule.mem_top, by simp⟩,
    (T.toLinearMap.toPMap ⊤).mem_adjointComp_domain.mpr ⟨Submodule.mem_top, ?_⟩⟩
  exact mem_adjoint_domain_of_exists _ ⟨T (T x), fun y ↦ hsym (T x) y.1⟩

private lemma gaffneyLaplacian_zero_toPMap_top_apply {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hsym : ∀ x y : E, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (x : (gaffneyLaplacian (0 : E →ₗ.[ℂ] E) (T.toLinearMap.toPMap ⊤)).domain) :
    gaffneyLaplacian (0 : E →ₗ.[ℂ] E) (T.toLinearMap.toPMap ⊤) x = T (T x) := by
  let Box := gaffneyLaplacian (0 : E →ₗ.[ℂ] E) (T.toLinearMap.toPMap ⊤)
  refine ext_inner_right ℂ fun y ↦ ?_
  have hy : y ∈ Box.domain :=
    (gaffneyLaplacian_zero_toPMap_top_domain hsym).symm ▸ Submodule.mem_top
  calc
    ⟪Box x, y⟫_ℂ = ⟪Box x, ((⟨y, hy⟩ : Box.domain) : E)⟫_ℂ := rfl
    _ = ⟪(0 : E), 0⟫_ℂ + ⟪T x, T y⟫_ℂ := inner_gaffneyLaplacian dense_univ dense_univ x ⟨y, hy⟩
    _ = ⟪T (T x), y⟫_ℂ := by rw [inner_zero_left, zero_add, ← hsym (T x) y]

end BoundedGaffneyHelper
section RossiCounterexampleAndWitnesses

/-- The complex sequence space `ℓ^2(ℕ, ℂ)` is nontrivial. -/
theorem nontrivial_lp_two_nat_complex : Nontrivial (ℓ^2(ℕ, ℂ)) :=
  ⟨0, lp.single 2 0 (1 : ℂ), fun h ↦ by
    have h0 := congrArg (fun x : ℓ^2(ℕ, ℂ) ↦ x 0) h; simp at h0⟩

private lemma norm_one_div_succ_nat_cast (k : ℕ) :
    ‖(1 : ℂ) / ((k : ℂ) + 1)‖ = 1 / ((k + 1 : ℕ) : ℝ) := by
  have heq : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
  rw [heq, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Bounded multiplier sequence `(0, 1, 1/2, 1/3, …)` in `ℓ^∞(ℕ, ℂ)` defining Rossi's diagonal
operator. -/
def rossiDiagSeq : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ match n with | 0 => 0 | k + 1 => 1 / ((k : ℂ) + 1), by
    refine memℓp_infty ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp
    | succ k =>
      dsimp only; rw [norm_one_div_succ_nat_cast]
      exact div_le_one_of_le₀ (by norm_cast; omega) (by positivity)⟩

/-- Zero-th entry of `rossiDiagSeq`. -/
@[simp, grind =] theorem rossiDiagSeq_zero : rossiDiagSeq 0 = 0 := by rfl

/-- `(k + 1)`-th entry of `rossiDiagSeq`. -/
@[simp, grind =] theorem rossiDiagSeq_succ (k : ℕ) : rossiDiagSeq (k + 1) = 1 / ((k : ℂ) + 1) := by
  rfl

/-- Rossi's bounded diagonal operator `A : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` given by `(A x) 0 = 0` and
`(A x) (k + 1) = x (k + 1) / (k + 1)`. -/
def rossiDiagOp : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
  lp.diagonalCLM rossiDiagSeq

/-- Definitional unfolding of `rossiDiagOp`. -/
theorem rossiDiagOp_def : rossiDiagOp = lp.diagonalCLM rossiDiagSeq := by rfl

/-- Zero-th coordinate of `rossiDiagOp x`. -/
@[simp, grind =] theorem rossiDiagOp_apply_zero (x : ℓ^2(ℕ, ℂ)) :
    rossiDiagOp x 0 = 0 := by
  rw [rossiDiagOp_def, lp.diagonalCLM_apply, rossiDiagSeq_zero, zero_mul]

/-- `(k + 1)`-th coordinate of `rossiDiagOp x`. -/
@[simp, grind =] theorem rossiDiagOp_apply_succ (x : ℓ^2(ℕ, ℂ)) (k : ℕ) :
    rossiDiagOp x (k + 1) = x (k + 1) / ((k : ℂ) + 1) := by
  rw [rossiDiagOp_def, lp.diagonalCLM_apply, rossiDiagSeq_succ, one_div_mul_eq_div]

/-- Rossi's diagonal operator `rossiDiagOp` is self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_rossiDiagOp : _root_.IsSelfAdjoint rossiDiagOp := by
  rw [rossiDiagOp_def, lp.isSelfAdjoint_diagonalCLM_iff]
  rintro (_ | k) <;> simp

/-- The Hilbert-space adjoint of `rossiDiagOp` equals `rossiDiagOp`. -/
@[simp, grind =] theorem adjoint_rossiDiagOp : rossiDiagOp.adjoint = rossiDiagOp :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp isSelfAdjoint_rossiDiagOp

private lemma inner_rossiDiagOp_symm (x y : ℓ^2(ℕ, ℂ)) :
    ⟪rossiDiagOp x, y⟫_ℂ = ⟪x, rossiDiagOp y⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isSelfAdjoint_rossiDiagOp) x y

/-- The kernel of `rossiDiagOp` is the closed one-dimensional span `ℂ • e₀`. -/
theorem ker_rossiDiagOp :
    LinearMap.ker rossiDiagOp.toLinearMap =
      Submodule.span ℂ ({lp.single 2 0 (1 : ℂ)} : Set (ℓ^2(ℕ, ℂ))) := by
  ext x; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · ext (_ | k)
    · simp [lp.single_apply]
    · have hk := congrArg (fun z : ℓ^2(ℕ, ℂ) ↦ z (k + 1)) hx
      simp only [ContinuousLinearMap.coe_coe, rossiDiagOp_apply_succ, lp.coeFn_zero,
        Pi.zero_apply, div_eq_zero_iff] at hk
      have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      simpa [lp.single_apply, hne, eq_comm] using hk
  · subst hc; ext (_ | k) <;> simp [lp.single_apply]

/-- Square-summable sequence `rossiHarmonicSeq = (0, 1, 1/2, 1/3, …)` in `ℓ²(ℕ, ℂ)` witnessing
the failure of closed range for `rossiDiagOp` and `rossiDiagOp ∘L rossiDiagOp`. -/
def rossiHarmonicSeq : ℓ^2(ℕ, ℂ) :=
  ⟨fun n ↦ match n with | 0 => 0 | k + 1 => 1 / ((k : ℂ) + 1), by
    apply memℓp_gen
    have hshift : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℕ)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
    rw [← summable_nat_add_iff 1]
    refine hshift.congr fun k ↦ ?_
    have hp : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    dsimp only; rw [hp, Real.rpow_natCast, norm_one_div_succ_nat_cast, one_div_pow]⟩

/-- Zero-th entry of `rossiHarmonicSeq`. -/
@[simp, grind =] theorem rossiHarmonicSeq_zero : rossiHarmonicSeq 0 = 0 := by rfl

/-- `(k + 1)`-th entry of `rossiHarmonicSeq`. -/
@[simp, grind =] theorem rossiHarmonicSeq_succ (k : ℕ) :
    rossiHarmonicSeq (k + 1) = 1 / ((k : ℂ) + 1) := by rfl

private lemma inner_rossiHarmonicSeq_eq_zero_of_succ_eq_zero {z : ℓ^2(ℕ, ℂ)}
    (hz : ∀ k : ℕ, z (k + 1) = 0) : ⟪z, rossiHarmonicSeq⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  convert tsum_zero with (_ | k)
  · simp
  · simp [hz k]

private lemma not_mem_lp_two_of_EventuallyGeOne {w : ℓ^2(ℕ, ℂ)}
    (hw : ∀ k : ℕ, 1 ≤ ‖w (k + 1)‖) : False := by
  have htend := (w.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).tendsto_atTop_zero
  rcases Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num) with ⟨M, hM⟩
  specialize hM (M + 1) (Nat.le_succ M)
  rw [Real.dist_eq, sub_zero] at hM
  have hge : (1 : ℝ) ≤ ‖w (M + 1)‖ ^ (2 : ℝ≥0∞).toReal :=
    Real.one_le_rpow (hw M) (by positivity)
  linarith [le_abs_self (‖w (M + 1)‖ ^ (2 : ℝ≥0∞).toReal)]

/-- The range of `rossiDiagOp` is not closed in `ℓ²(ℕ, ℂ)`. -/
theorem not_isClosed_range_rossiDiagOp : ¬ _root_.IsClosed (Set.range rossiDiagOp) := by
  intro hClosed
  let R : Submodule ℂ (ℓ^2(ℕ, ℂ)) := LinearMap.range rossiDiagOp.toLinearMap
  have hR_closed : _root_.IsClosed (R : Set (ℓ^2(ℕ, ℂ))) := hClosed
  have hv_orth : rossiHarmonicSeq ∈ Rᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    refine inner_rossiHarmonicSeq_eq_zero_of_succ_eq_zero fun k ↦ ?_
    have hmem : lp.single 2 (k + 1) (1 : ℂ) ∈ R := by
      refine ⟨((k : ℂ) + 1) • lp.single 2 (k + 1) (1 : ℂ), ?_⟩
      ext (_ | m)
      · simp [lp.single_apply]
      · by_cases hmk : m = k
        · subst hmk
          have hne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          simp [lp.single_apply, mul_inv_cancel₀ hne]
        · simp [lp.single_apply, Pi.single_eq_of_ne (by omega : m + 1 ≠ k + 1)]
    have hinner := (Submodule.mem_orthogonal R z).mp hz _ hmem
    rw [lp.inner_eq_tsum, tsum_eq_single (k + 1)
      (fun n hn ↦ by simp [lp.single_apply, hn])] at hinner
    simpa [lp.single_apply] using hinner
  rw [Submodule.orthogonal_orthogonal_eq_closure, hR_closed.submodule_topologicalClosure_eq]
    at hv_orth
  rcases hv_orth with ⟨w, hw⟩
  refine not_mem_lp_two_of_EventuallyGeOne (w := w) fun k ↦ ?_
  have hk := congrArg (fun z : ℓ^2(ℕ, ℂ) ↦ z (k + 1)) hw
  simp only [ContinuousLinearMap.coe_coe, rossiDiagOp_apply_succ, rossiHarmonicSeq_succ] at hk
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [(div_left_inj₀ hne).mp hk, norm_one]

/-- The sequence `rossiHarmonicSeq` lies in `(ker (rossiDiagOp ∘L rossiDiagOp))ᗮ` yet outside
`Set.range (rossiDiagOp ∘L rossiDiagOp)`. -/
theorem rossiHarmonicSeq_mem_orthogonal_and_not_mem_range_sq :
    rossiHarmonicSeq ∈ (LinearMap.ker (rossiDiagOp.comp rossiDiagOp).toLinearMap)ᗮ ∧
      rossiHarmonicSeq ∉ Set.range (rossiDiagOp.comp rossiDiagOp) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.mem_orthogonal]; intro k hk; rw [LinearMap.mem_ker] at hk
    refine inner_rossiHarmonicSeq_eq_zero_of_succ_eq_zero fun m ↦ ?_
    have hm := congrArg (fun z : ℓ^2(ℕ, ℂ) ↦ z (m + 1)) hk
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      rossiDiagOp_apply_succ, lp.coeFn_zero, Pi.zero_apply, div_eq_zero_iff] at hm
    have hne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simpa [hne] using hm
  · rintro ⟨w, hw⟩
    refine not_mem_lp_two_of_EventuallyGeOne (w := w) fun k ↦ ?_
    have hk := congrArg (fun z : ℓ^2(ℕ, ℂ) ↦ z (k + 1)) hw
    simp only [ContinuousLinearMap.comp_apply, rossiDiagOp_apply_succ, rossiHarmonicSeq_succ] at hk
    have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hwk : w (k + 1) = (k : ℂ) + 1 := by field_simp [hne] at hk; exact hk
    have heq : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hwk, heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

/-- Rossi's non-existence theorem: for `S₀ = 0` and `d₁ = rossiDiagOp.toLinearMap.toPMap ⊤` on
`ℓ²(ℕ, ℂ)`, no bounded Green–Neumann operator exists. -/
theorem not_exists_isGreenNeumannOperator_rossiDiagOp :
    ¬ ∃ N : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      IsGreenNeumannOperator
        (0 : ℓ^2(ℕ, ℂ) →ₗ.[ℂ] ℓ^2(ℕ, ℂ))
        (rossiDiagOp.toLinearMap.toPMap ⊤) N := by
  rintro ⟨N, hN⟩
  let S₀ : ℓ^2(ℕ, ℂ) →ₗ.[ℂ] ℓ^2(ℕ, ℂ) := 0
  let d₁ : ℓ^2(ℕ, ℂ) →ₗ.[ℂ] ℓ^2(ℕ, ℂ) := rossiDiagOp.toLinearMap.toPMap ⊤
  have hharm : harmonicSubspace S₀ d₁ = (gaffneyLaplacian S₀ d₁).ker :=
    harmonicSubspace_eq_ker dense_univ dense_univ
      (isClosed_toPMap_top (0 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)))
      (isClosed_toPMap_top rossiDiagOp)
  have hBox_apply : ∀ w : (gaffneyLaplacian S₀ d₁).domain,
      gaffneyLaplacian S₀ d₁ w = rossiDiagOp (rossiDiagOp w) :=
    gaffneyLaplacian_zero_toPMap_top_apply inner_rossiDiagOp_symm
  have hker_eq : (gaffneyLaplacian S₀ d₁).ker =
      LinearMap.ker (rossiDiagOp.comp rossiDiagOp).toLinearMap := by
    ext x; rw [mem_ker_iff, LinearMap.mem_ker]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨w, rfl, hw0⟩
      change rossiDiagOp (rossiDiagOp w) = 0; rwa [← hBox_apply w]
    · have hx_dom : x ∈ (gaffneyLaplacian S₀ d₁).domain :=
        (gaffneyLaplacian_zero_toPMap_top_domain inner_rossiDiagOp_symm).symm ▸ Submodule.mem_top
      exact ⟨⟨x, hx_dom⟩, rfl, (hBox_apply ⟨x, hx_dom⟩).trans hx⟩
  obtain ⟨hmem_orth, hnot_range⟩ := rossiHarmonicSeq_mem_orthogonal_and_not_mem_range_sq
  have hmem_harm_orth : rossiHarmonicSeq ∈ (harmonicSubspace S₀ d₁)ᗮ := by rwa [hharm, hker_eq]
  rcases (hN.range_gaffneyLaplacian_eq_orthogonal dense_univ dense_univ).symm ▸ hmem_harm_orth
    with ⟨w, hw⟩
  exact hnot_range ⟨w.1, (hBox_apply w).symm.trans hw⟩

/-- Continuous linear projection onto the first coordinate of `EuclideanSpace ℂ (Fin 2)`. -/
def euclidTwoFstProj : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 (1 : ℂ))

/-- Definitional unfolding of `euclidTwoFstProj`. -/
theorem euclidTwoFstProj_def :
    euclidTwoFstProj = (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 (1 : ℂ)) := by rfl

/-- Coordinate evaluation of `euclidTwoFstProj`. -/
@[simp, grind =] theorem euclidTwoFstProj_ofLp (u : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (euclidTwoFstProj u).ofLp i = if i = 0 then u.ofLp 0 else 0 := by
  rw [euclidTwoFstProj_def]; fin_cases i <;> simp

/-- Continuous linear projection onto the second coordinate of `EuclideanSpace ℂ (Fin 2)`. -/
def euclidTwoSndProj : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 (1 : ℂ))

/-- Definitional unfolding of `euclidTwoSndProj`. -/
theorem euclidTwoSndProj_def :
    euclidTwoSndProj = (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 (1 : ℂ)) := by rfl

/-- Coordinate evaluation of `euclidTwoSndProj`. -/
@[simp, grind =] theorem euclidTwoSndProj_ofLp (u : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (euclidTwoSndProj u).ofLp i = if i = 1 then u.ofLp 1 else 0 := by
  rw [euclidTwoSndProj_def]; fin_cases i <;> simp

private lemma inner_euclidTwoSndProj_symm (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪euclidTwoSndProj x, y⟫_ℂ = ⟪x, euclidTwoSndProj y⟫_ℂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

/-- Positive `[Nontrivial]` Green–Neumann witness on `EuclideanSpace ℂ (Fin 2)`: for `S₀ = 0`
and `d₁ = euclidTwoSndProj.toLinearMap.toPMap ⊤`, `euclidTwoSndProj` is the unique bounded
Green–Neumann operator. -/
theorem isGreenNeumannOperator_euclidTwoSndProj :
    IsGreenNeumannOperator
      (0 : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (euclidTwoSndProj.toLinearMap.toPMap ⊤) euclidTwoSndProj := by
  let E := EuclideanSpace ℂ (Fin 2)
  let S₀ : E →ₗ.[ℂ] E := 0
  let d₁ : E →ₗ.[ℂ] E := euclidTwoSndProj.toLinearMap.toPMap ⊤
  have hBox_dom : (gaffneyLaplacian S₀ d₁).domain = ⊤ :=
    gaffneyLaplacian_zero_toPMap_top_domain inner_euclidTwoSndProj_symm
  have hBox_apply : ∀ x : (gaffneyLaplacian S₀ d₁).domain,
      gaffneyLaplacian S₀ d₁ x = euclidTwoSndProj x := fun x ↦ by
    rw [gaffneyLaplacian_zero_toPMap_top_apply inner_euclidTwoSndProj_symm x]
    ext i; fin_cases i <;> simp
  have hharm : harmonicSubspace S₀ d₁ = (gaffneyLaplacian S₀ d₁).ker :=
    harmonicSubspace_eq_ker dense_univ dense_univ (isClosed_toPMap_top (0 : E →L[ℂ] E))
      (isClosed_toPMap_top euclidTwoSndProj)
  have hmem_ker : ∀ v : E, v ∈ (gaffneyLaplacian S₀ d₁).ker ↔ v.ofLp 1 = 0 := fun v ↦ by
    rw [mem_ker_iff]; refine ⟨?_, fun hv1 ↦ ?_⟩
    · rintro ⟨w, rfl, hw0⟩
      simpa using congrArg (fun z : E ↦ z.ofLp 1) ((hBox_apply w).symm.trans hw0)
    · refine ⟨⟨v, hBox_dom.symm ▸ Submodule.mem_top⟩, rfl, ?_⟩
      rw [hBox_apply]; ext i; fin_cases i <;> simp [hv1]
  have horth : ∀ u : E, euclidTwoSndProj u ∈ (harmonicSubspace S₀ d₁)ᗮ := fun u ↦ by
    rw [hharm, Submodule.mem_orthogonal]; intro k hk
    simp [EuclideanSpace.inner_eq_star_dotProduct, (hmem_ker k).mp hk]
  have hszego : ∀ u : E, szegoProjection S₀ d₁ u = euclidTwoFstProj u := fun u ↦ by
    have hdecomp : u = euclidTwoFstProj u + euclidTwoSndProj u := by ext i; fin_cases i <;> simp
    have hfst_mem : euclidTwoFstProj u ∈ harmonicSubspace S₀ d₁ := by rw [hharm, hmem_ker]; simp
    conv_lhs => rw [hdecomp]
    rw [ContinuousLinearMap.map_add, (szegoProjection_eq_self_iff S₀ d₁ _).mpr hfst_mem,
      (szegoProjection_eq_zero_iff S₀ d₁ _).mpr (horth u), add_zero]
  rw [isGreenNeumannOperator_iff]; intro u
  refine ⟨horth u, hBox_dom.symm ▸ Submodule.mem_top, ?_⟩
  rw [hBox_apply, hszego u]; ext i; fin_cases i <;> simp

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℂ (Fin 2)`: the zero operator is not a
Green–Neumann operator for `S₀ = 0` and `d₁ = euclidTwoSndProj.toLinearMap.toPMap ⊤`. -/
theorem not_isGreenNeumannOperator_euclidTwo_zero :
    ¬ IsGreenNeumannOperator
      (0 : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (euclidTwoSndProj.toLinearMap.toPMap ⊤) 0 := by
  intro h0
  have heq := isGreenNeumannOperator_euclidTwoSndProj.unique h0
  have h1 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (f (EuclideanSpace.single 1 (1 : ℂ))).ofLp 1) heq
  simp at h1

end RossiCounterexampleAndWitnesses
end LinearPMap
