module

public import PaperLib.Geometry.DiscreteDifferential.DiscreteExterior.CircumcentricDual
public import PaperLib.Geometry.DiscreteDifferential.DiscreteExterior.CochainOperators
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Simplicial Cochain Complexes, Discrete Hodge Decomposition, and Cotangent Laplacians

This module formalizes finite-dimensional Hodge--de Rham theory and the Pinkall--Polthier
cotangent-weight Dirichlet energy identity on simplicial meshes (`AbstractSimplicialComplex`):

1. **Discrete exterior cochain complex (`DiscreteExteriorComplex`) and discrete Stokes duality**:
   bundles an oriented simplicial complex `K : AbstractSimplicialComplex ι` with positive
   primal/dual Hodge cell volumes `vol : PaperLib.AbstractSimplicialComplex.HodgeVolumes K`, the
   categorical cochain complex `DiscreteExteriorComplex.toCochainComplex` in
   `CochainComplex (ModuleCat ℝ) ℕ`, the discrete exterior derivative `d_k`, codifferential
   `δ_{k+1}`, discrete Hodge Laplacian `discreteHodgeLaplacian`, and `discreteStokes_coboundary`
   combining chain--cochain Stokes duality with Hodge `L²` adjointness
   `⟨d_k α, β⟩_{⋆_{k+1}} = ⟨α, δ_{k+1} β⟩_{⋆_k}`.
2. **Finite-dimensional discrete Hodge--Helmholtz orthogonal decomposition and cohomology**:
   equips `PaperLib.AbstractSimplicialComplex.SimplicialCochain K ℝ k` with the positive-definite
   `InnerProductSpace ℝ` structure induced by `vol.hodgeInner k` (`HodgeCochainSpace`),
   characterizes harmonic `k`-cochains `ℋ^k(K) = ker Δ_k = ker d_k ⊓ ker δ_k`, proves pairwise
   orthogonality of harmonic, exact (`im d_{k-1}`), and coexact (`im δ_{k+1}`) subspaces,
   establishes the orthogonal direct sum decomposition
   `C^k(K; ℝ) = ℋ^k(K) ⊕ im d_{k-1} ⊕ im δ_{k+1}` together with unique orthogonal projections, and
   constructs the canonical linear isomorphism `harmonicLinearEquivHomology` from harmonic
   `k`-cochains onto simplicial cohomology `(C.toCochainComplex).homology k`.
3. **Pinkall--Polthier cotangent-weight Dirichlet energy and
   `discreteHodge_orthogonalDecomp_cotangent`**:
   for an affinely independent Euclidean triangulation `(K, emb)` with non-obtuse triangles
   `t : K.RealizationCell 2`, defines `cotangentHodgeVolumes` from circumcentric kite areas
   `A_{t, v}` and circumcentric dual half-edge lengths `h_{t, e} = (1 / 2) |e| cot(γ_{t, e})`,
   proves dual vertex mass conservation `∑_v |⋆v| = ∑_t Area(t)` and the cotangent edge conductance
   `w_{uw} = (1 / 2) ∑_{t = [u, w, v]} cot(∠ emb u, emb v, emb w)`, and establishes the
   Pinkall--Polthier cotangent Dirichlet energy identity
   `(1 / 2) ∑_t ∑_{{u,w} ⊂ t} cot(γ_{t,{u,w}}) (f u - f w)^2 = ⟪d₀ f, d₀ f⟫₁`,
   and combines this with the discrete Hodge--Helmholtz decomposition in
   `discreteHodge_orthogonalDecomp_cotangent`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace EuclideanGeometry
  PaperLib.AbstractSimplicialComplex

namespace PaperLib.Geometry.PoissonDiscreteDiff

/-! ### 1. Discrete exterior complex, Stokes pairing, and Hodge inner-product space -/

section DiscreteExteriorCore

/-- A finite-dimensional discrete exterior calculus (DEC) cochain complex: an abstract simplicial
complex `K` on a finite linearly ordered vertex type `ι`, paired with strictly positive primal and
dual cell volumes `vol : PaperLib.AbstractSimplicialComplex.HodgeVolumes K`. -/
structure DiscreteExteriorComplex (ι : Type*) [Fintype ι] [LinearOrder ι] where
  /-- Underlying abstract simplicial complex. -/
  complex : AbstractSimplicialComplex ι
  /-- Primal and dual cell volumes for every degree `k`. -/
  volumes : PaperLib.AbstractSimplicialComplex.HodgeVolumes complex
  /-- Strict positivity of both primal and dual cell volumes in all degrees. -/
  volumes_pos : volumes.IsPositive

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace DiscreteExteriorComplex

/-- Admissibility of `C.volumes`, derived immediately from `C.volumes_pos`. -/
theorem volumes_admissible (C : DiscreteExteriorComplex ι) : C.volumes.IsAdmissible :=
  C.volumes_pos.isAdmissible

/-- Degree-`k` real simplicial cochain space `C^k(K; ℝ)`. -/
abbrev Cochain (C : DiscreteExteriorComplex ι) (k : ℕ) : Type _ :=
  PaperLib.AbstractSimplicialComplex.SimplicialCochain C.complex ℝ k

/-- Discrete exterior derivative `d_k : C^k(K; ℝ) →ₗ[ℝ] C^{k+1}(K; ℝ)`. -/
@[expose] def extDeriv (C : DiscreteExteriorComplex ι) (k : ℕ) :
    C.Cochain k →ₗ[ℝ] C.Cochain (k + 1) :=
  PaperLib.AbstractSimplicialComplex.extDeriv C.complex ℝ k

@[simp, grind =]
theorem extDeriv_apply (C : DiscreteExteriorComplex ι) (k : ℕ) (α : C.Cochain k)
    (σ : C.complex.RealizationCell (k + 1)) :
    C.extDeriv k α σ = ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * α (σ.face j) :=
  PaperLib.AbstractSimplicialComplex.extDeriv_apply C.complex ℝ k α σ

/-- Discrete codifferential `δ_{k+1} = ⋆_k⁻¹ ∘ d_kᵀ ∘ ⋆_{k+1} : C^{k+1}(K; ℝ) →ₗ[ℝ] C^k(K; ℝ)`. -/
@[expose] noncomputable def codiff (C : DiscreteExteriorComplex ι) (k : ℕ) :
    C.Cochain (k + 1) →ₗ[ℝ] C.Cochain k :=
  C.volumes.codiff k

/-- Categorical `ℕ`-graded cochain complex `0 → C⁰(K; ℝ) → C¹(K; ℝ) → ...` in `ModuleCat ℝ`. -/
@[expose] noncomputable def toCochainComplex (C : DiscreteExteriorComplex ι) :
    CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of ℝ (C.Cochain k))
    (fun k ↦ ModuleCat.ofHom (C.extDeriv k))
    (fun k ↦ by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun α ↦ ?_
      exact PaperLib.AbstractSimplicialComplex.extDeriv_extDeriv_apply C.complex ℝ k α)

/-- Degree-`k` simplicial cohomology `H^k(K; ℝ)` of the discrete exterior complex `C`. -/
@[expose] noncomputable def cohomology (C : DiscreteExteriorComplex ι) (k : ℕ) : ModuleCat ℝ :=
  C.toCochainComplex.homology k

end DiscreteExteriorComplex

/-- Type synonym for `PaperLib.AbstractSimplicialComplex.SimplicialCochain C.complex ℝ k` equipped
with the weighted Hodge `L²` inner product `C.volumes.hodgeInner k`. -/
structure HodgeCochainSpace (C : DiscreteExteriorComplex ι) (k : ℕ) where
  /-- Underlying `k`-cochain `K.RealizationCell k → ℝ`. -/
  toCochain : PaperLib.AbstractSimplicialComplex.SimplicialCochain C.complex ℝ k

namespace HodgeCochainSpace

variable {C : DiscreteExteriorComplex ι} {k : ℕ}

@[ext]
theorem ext {α β : HodgeCochainSpace C k} (h : α.toCochain = β.toCochain) : α = β := by
  cases α; cases β; cases h; rfl

theorem toCochain_injective :
    Function.Injective (HodgeCochainSpace.toCochain (C := C) (k := k)) :=
  fun _ _ h ↦ HodgeCochainSpace.ext h

instance instZero : Zero (HodgeCochainSpace C k) := ⟨⟨0⟩⟩

instance instAdd : Add (HodgeCochainSpace C k) := ⟨fun α β ↦ ⟨α.toCochain + β.toCochain⟩⟩

instance instNeg : Neg (HodgeCochainSpace C k) := ⟨fun α ↦ ⟨-α.toCochain⟩⟩

instance instSub : Sub (HodgeCochainSpace C k) := ⟨fun α β ↦ ⟨α.toCochain - β.toCochain⟩⟩

instance instSMul {M : Type*} [SMul M (C.Cochain k)] : SMul M (HodgeCochainSpace C k) :=
  ⟨fun r α ↦ ⟨r • α.toCochain⟩⟩

instance instAddCommGroup : AddCommGroup (HodgeCochainSpace C k) :=
  toCochain_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (HodgeCochainSpace C k) :=
  Function.Injective.module ℝ ⟨⟨toCochain, rfl⟩, fun _ _ ↦ rfl⟩
    toCochain_injective (fun _ _ ↦ rfl)

theorem hodgeInner_smul_left (r : ℝ) (α β : C.Cochain k) :
    C.volumes.hodgeInner k (r • α) β = r * C.volumes.hodgeInner k α β := by
  simp only [PaperLib.AbstractSimplicialComplex.HodgeVolumes.hodgeInner_def, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

private theorem hodgeInner_eq_zero_iff (α : C.Cochain k) :
    C.volumes.hodgeInner k α α = 0 ↔ α = 0 := by
  simp only [PaperLib.AbstractSimplicialComplex.HodgeVolumes.hodgeInner_def]
  have hnonneg : ∀ σ ∈ (Finset.univ : Finset (C.complex.RealizationCell k)),
      0 ≤ C.volumes.hodgeRatio k σ * α σ * α σ := fun σ _ ↦ by
    have hw : 0 ≤ C.volumes.hodgeRatio k σ :=
      (C.volumes_pos.hodgeRatio_pos k σ).le
    calc 0 ≤ C.volumes.hodgeRatio k σ * (α σ) ^ 2 := mul_nonneg hw (sq_nonneg _)
      _ = C.volumes.hodgeRatio k σ * α σ * α σ := by ring
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun h ↦ funext fun σ ↦ ?_, fun h σ _ ↦ by simp [h]⟩
  have hσ := h σ (Finset.mem_univ σ)
  have hw_pos : 0 < C.volumes.hodgeRatio k σ :=
    C.volumes_pos.hodgeRatio_pos k σ
  have hmul : C.volumes.hodgeRatio k σ * (α σ * α σ) = 0 := by
    simpa [mul_assoc] using hσ
  have haa : α σ * α σ = 0 := (mul_eq_zero.mp hmul).resolve_left hw_pos.ne'
  exact mul_self_eq_zero.mp haa

/-- Inner product core inducing the weighted Hodge `L²` inner product on `HodgeCochainSpace C k`. -/
@[expose, instance_reducible]
noncomputable def innerCore (C : DiscreteExteriorComplex ι) (k : ℕ) :
    InnerProductSpace.Core ℝ (HodgeCochainSpace C k) where
  inner α β := C.volumes.hodgeInner k α.toCochain β.toCochain
  conj_inner_symm α β := by
    simp only [starRingEnd_apply, star_trivial]
    exact C.volumes.hodgeInner_comm k β.toCochain α.toCochain
  re_inner_nonneg α := by
    simp only [RCLike.re_to_real]
    exact C.volumes_admissible.hodgeInner_self_nonneg k α.toCochain
  add_left α₁ α₂ β := C.volumes.hodgeInner_add_left k _ _ _
  smul_left α β r := hodgeInner_smul_left r α.toCochain β.toCochain
  definite α hα := by
    ext σ
    exact congrFun ((hodgeInner_eq_zero_iff α.toCochain).mp hα) σ

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (HodgeCochainSpace C k) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (HodgeCochainSpace C k) _ _ _ (innerCore C k)

noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (HodgeCochainSpace C k) :=
  @InnerProductSpace.ofCore ℝ (HodgeCochainSpace C k) _ _ _ (innerCore C k).toCore

@[simp]
theorem toCochain_zero : (0 : HodgeCochainSpace C k).toCochain = 0 :=
  rfl

@[simp]
theorem toCochain_add (α β : HodgeCochainSpace C k) :
    (α + β).toCochain = α.toCochain + β.toCochain :=
  rfl

@[simp]
theorem toCochain_neg (α : HodgeCochainSpace C k) :
    (-α).toCochain = -α.toCochain :=
  rfl

@[simp]
theorem toCochain_sub (α β : HodgeCochainSpace C k) :
    (α - β).toCochain = α.toCochain - β.toCochain :=
  rfl

@[simp]
theorem toCochain_smul (r : ℝ) (α : HodgeCochainSpace C k) :
    (r • α).toCochain = r • α.toCochain :=
  rfl

/-- Canonical `ℝ`-linear equivalence between `HodgeCochainSpace C k` and `C.Cochain k`. -/
@[expose] def linearEquiv (C : DiscreteExteriorComplex ι) (k : ℕ) :
    HodgeCochainSpace C k ≃ₗ[ℝ] C.Cochain k where
  toFun := HodgeCochainSpace.toCochain
  invFun := HodgeCochainSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (HodgeCochainSpace C k) :=
  (linearEquiv C k).symm.finiteDimensional

theorem inner_def (α β : HodgeCochainSpace C k) :
    ⟪α, β⟫_ℝ = C.volumes.hodgeInner k α.toCochain β.toCochain :=
  rfl

/-- Discrete exterior derivative `d_k` lifted to `HodgeCochainSpace`. -/
@[expose] def dOp (C : DiscreteExteriorComplex ι) (k : ℕ) :
    HodgeCochainSpace C k →ₗ[ℝ] HodgeCochainSpace C (k + 1) where
  toFun α := ⟨C.extDeriv k α.toCochain⟩
  map_add' α β := by apply HodgeCochainSpace.ext; simp [map_add]
  map_smul' r α := by apply HodgeCochainSpace.ext; simp [map_smul]

/-- Discrete codifferential `δ_{k+1}` lifted to `HodgeCochainSpace`. -/
@[expose] noncomputable def deltaOp (C : DiscreteExteriorComplex ι) (k : ℕ) :
    HodgeCochainSpace C (k + 1) →ₗ[ℝ] HodgeCochainSpace C k where
  toFun α := ⟨C.codiff k α.toCochain⟩
  map_add' α β := by apply HodgeCochainSpace.ext; simp [map_add]
  map_smul' r α := by apply HodgeCochainSpace.ext; simp [map_smul]

@[simp]
theorem toCochain_dOp (C : DiscreteExteriorComplex ι) (k : ℕ) (α : HodgeCochainSpace C k) :
    (dOp C k α).toCochain = C.extDeriv k α.toCochain :=
  rfl

@[simp]
theorem toCochain_deltaOp (C : DiscreteExteriorComplex ι) (k : ℕ)
    (α : HodgeCochainSpace C (k + 1)) :
    (deltaOp C k α).toCochain = C.codiff k α.toCochain :=
  rfl

theorem dOp_comp_dOp (C : DiscreteExteriorComplex ι) (k : ℕ) :
    (dOp C (k + 1)).comp (dOp C k) = 0 := by
  ext α σ
  exact congrFun
    (PaperLib.AbstractSimplicialComplex.extDeriv_extDeriv_apply C.complex ℝ k α.toCochain) σ

theorem deltaOp_comp_deltaOp (C : DiscreteExteriorComplex ι) (k : ℕ) :
    (deltaOp C k).comp (deltaOp C (k + 1)) = 0 := by
  ext α σ
  have h := LinearMap.congr_fun
    (C.volumes.codiff_comp_codiff (fun τ ↦ ⟨C.volumes_pos.primalVol_pos (k + 1) τ,
      C.volumes_pos.dualVol_pos (k + 1) τ⟩)) α.toCochain
  exact congrFun h σ

end HodgeCochainSpace

/-- **Discrete Stokes & Hodge Adjointness Theorem**:
1. For any ordered `(k+1)`-chain `c` and `k`-cochain `α`,
   `∑_τ c_τ (d_k α)(τ) = ∑_σ (∂_{k+1} c)_σ α(σ)`.
2. For any `α ∈ C^k(K; ℝ)` and `β ∈ C^{k+1}(K; ℝ)`, `d_k` and `δ_{k+1}` are exact adjoints
   under the discrete Hodge inner product:
   `⟪d_k α, β⟫_ℝ = ⟪α, δ_{k+1} β⟫_ℝ` (hence `LinearMap.adjoint (dOp C k) = deltaOp C k`). -/
theorem discreteStokes_coboundary (C : DiscreteExteriorComplex ι) (k : ℕ) :
    (∀ (α : C.Cochain k) (c : TauCeti.OrderedSimplicialChain C.complex ℝ (k + 1)),
      c.sum (fun σ r ↦ r * C.extDeriv k α σ) =
        (TauCeti.OrderedSimplicialChain.boundary ℝ k c).sum (fun τ r ↦ r * α τ)) ∧
    (∀ (α : HodgeCochainSpace C k) (β : HodgeCochainSpace C (k + 1)),
      ⟪HodgeCochainSpace.dOp C k α, β⟫_ℝ = ⟪α, HodgeCochainSpace.deltaOp C k β⟫_ℝ) ∧
    (LinearMap.adjoint (HodgeCochainSpace.dOp C k) = HodgeCochainSpace.deltaOp C k) := by
  have hadj : ∀ (α : HodgeCochainSpace C k) (β : HodgeCochainSpace C (k + 1)),
      ⟪HodgeCochainSpace.dOp C k α, β⟫_ℝ = ⟪α, HodgeCochainSpace.deltaOp C k β⟫_ℝ := fun α β ↦ by
    rw [HodgeCochainSpace.inner_def, HodgeCochainSpace.inner_def]
    exact C.volumes.hodgeInner_extDeriv_eq_codiff
      (fun σ ↦ ⟨C.volumes_pos.primalVol_pos k σ, C.volumes_pos.dualVol_pos k σ⟩)
      α.toCochain β.toCochain
  refine ⟨fun α c ↦
    PaperLib.AbstractSimplicialComplex.sum_mul_extDeriv_eq_sum_boundary C.complex ℝ k α c,
    hadj, ?_⟩
  rw [eq_comm, LinearMap.eq_adjoint_iff]
  intro α β
  calc ⟪HodgeCochainSpace.deltaOp C k α, β⟫_ℝ
      = ⟪β, HodgeCochainSpace.deltaOp C k α⟫_ℝ := real_inner_comm _ _
    _ = ⟪HodgeCochainSpace.dOp C k β, α⟫_ℝ := (hadj β α).symm
    _ = ⟪α, HodgeCochainSpace.dOp C k β⟫_ℝ := real_inner_comm _ _

end DiscreteExteriorCore

/-! ### 2. Discrete Hodge Laplacian, orthogonal Hodge decomposition, and cohomology -/

section HodgeDecomposition

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Incoming exterior derivative `d_{k-1} : C^{k-1}(K; ℝ) →ₗ[ℝ] C^k(K; ℝ)` (zero in degree `0`). -/
@[expose] noncomputable def incomingExtDeriv (C : DiscreteExteriorComplex ι) :
    (k : ℕ) → HodgeCochainSpace C (k - 1) →ₗ[ℝ] HodgeCochainSpace C k
  | 0 => 0
  | k + 1 => HodgeCochainSpace.dOp C k

/-- Incoming codifferential `δ_k : C^k(K; ℝ) →ₗ[ℝ] C^{k-1}(K; ℝ)` (zero in degree `0`). -/
@[expose] noncomputable def incomingCodiff (C : DiscreteExteriorComplex ι) :
    (k : ℕ) → HodgeCochainSpace C k →ₗ[ℝ] HodgeCochainSpace C (k - 1)
  | 0 => 0
  | k + 1 => HodgeCochainSpace.deltaOp C k

@[simp]
theorem incomingExtDeriv_zero (C : DiscreteExteriorComplex ι) :
    incomingExtDeriv C 0 = 0 :=
  rfl

@[simp]
theorem incomingExtDeriv_succ (C : DiscreteExteriorComplex ι) (k : ℕ) :
    incomingExtDeriv C (k + 1) = HodgeCochainSpace.dOp C k :=
  rfl

@[simp]
theorem incomingCodiff_zero (C : DiscreteExteriorComplex ι) :
    incomingCodiff C 0 = 0 :=
  rfl

@[simp]
theorem incomingCodiff_succ (C : DiscreteExteriorComplex ι) (k : ℕ) :
    incomingCodiff C (k + 1) = HodgeCochainSpace.deltaOp C k :=
  rfl

theorem adjoint_incomingExtDeriv (C : DiscreteExteriorComplex ι) (k : ℕ) :
    LinearMap.adjoint (incomingExtDeriv C k) = incomingCodiff C k := by
  cases k with
  | zero =>
    rw [eq_comm, LinearMap.eq_adjoint_iff]
    intro x y
    simp
  | succ k => exact (discreteStokes_coboundary C k).2.2

theorem dOp_comp_incomingExtDeriv (C : DiscreteExteriorComplex ι) (k : ℕ) :
    (HodgeCochainSpace.dOp C k).comp (incomingExtDeriv C k) = 0 := by
  cases k with
  | zero => simp
  | succ k => exact HodgeCochainSpace.dOp_comp_dOp C k

theorem incomingCodiff_comp_deltaOp (C : DiscreteExteriorComplex ι) (k : ℕ) :
    (incomingCodiff C k).comp (HodgeCochainSpace.deltaOp C k) = 0 := by
  cases k with
  | zero => simp
  | succ k => exact HodgeCochainSpace.deltaOp_comp_deltaOp C k

/-- **Discrete Hodge--de Rham Laplacian** `Δ_k : HodgeCochainSpace C k →ₗ[ℝ] HodgeCochainSpace C k`:
`Δ₀ = δ₁ ∘ d₀` in degree `0`, and
`Δ_{k+1} = δ_{k+2} ∘ d_{k+1} + d_k ∘ δ_{k+1}` in degree `k + 1`. -/
@[expose] noncomputable def discreteHodgeLaplacian (C : DiscreteExteriorComplex ι) (k : ℕ) :
    HodgeCochainSpace C k →ₗ[ℝ] HodgeCochainSpace C k :=
  (HodgeCochainSpace.deltaOp C k).comp (HodgeCochainSpace.dOp C k) +
    (incomingExtDeriv C k).comp (incomingCodiff C k)

theorem discreteHodgeLaplacian_zero (C : DiscreteExteriorComplex ι) :
    discreteHodgeLaplacian C 0 =
      (HodgeCochainSpace.deltaOp C 0).comp (HodgeCochainSpace.dOp C 0) := by
  simp [discreteHodgeLaplacian]

theorem discreteHodgeLaplacian_succ (C : DiscreteExteriorComplex ι) (k : ℕ) :
    discreteHodgeLaplacian C (k + 1) =
      (HodgeCochainSpace.deltaOp C (k + 1)).comp (HodgeCochainSpace.dOp C (k + 1)) +
        (HodgeCochainSpace.dOp C k).comp (HodgeCochainSpace.deltaOp C k) :=
  rfl

@[simp]
theorem toCochain_discreteHodgeLaplacian (C : DiscreteExteriorComplex ι) (k : ℕ)
    (α : HodgeCochainSpace C k) :
    (discreteHodgeLaplacian C k α).toCochain = C.volumes.decHodgeLaplacian k α.toCochain := by
  cases k with
  | zero =>
    rw [discreteHodgeLaplacian_zero]
    exact (LinearMap.congr_fun C.volumes.decHodgeLaplacian_zero α.toCochain).symm
  | succ k =>
    rw [discreteHodgeLaplacian_succ]
    exact (LinearMap.congr_fun (C.volumes.decHodgeLaplacian_succ k) α.toCochain).symm

/-- Energy identity for the discrete Hodge Laplacian:
`⟪α, Δ_k α⟫_ℝ = ⟪d_k α, d_k α⟫_ℝ + ⟪incomingCodiff C k α, incomingCodiff C k α⟫_ℝ`. -/
theorem inner_self_discreteHodgeLaplacian (C : DiscreteExteriorComplex ι) (k : ℕ)
    (α : HodgeCochainSpace C k) :
    ⟪α, discreteHodgeLaplacian C k α⟫_ℝ =
      ⟪HodgeCochainSpace.dOp C k α, HodgeCochainSpace.dOp C k α⟫_ℝ +
        ⟪incomingCodiff C k α, incomingCodiff C k α⟫_ℝ := by
  rw [discreteHodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    inner_add_right, ← (discreteStokes_coboundary C k).2.1 α (HodgeCochainSpace.dOp C k α)]
  congr 1
  cases k with
  | zero => simp
  | succ k =>
    rw [real_inner_comm]
    exact (discreteStokes_coboundary C k).2.1 (HodgeCochainSpace.deltaOp C k α) α

/-- Subspace of discrete harmonic `k`-cochains `ℋ^k(C) = ker Δ_k`. -/
@[expose] noncomputable def harmonicCochains (C : DiscreteExteriorComplex ι) (k : ℕ) :
    Submodule ℝ (HodgeCochainSpace C k) :=
  LinearMap.ker (discreteHodgeLaplacian C k)

/-- Subspace of exact `k`-cochains `im(incomingExtDeriv C k)`. -/
@[expose] noncomputable def exactCochains (C : DiscreteExteriorComplex ι) (k : ℕ) :
    Submodule ℝ (HodgeCochainSpace C k) :=
  LinearMap.range (incomingExtDeriv C k)

/-- Subspace of coexact `k`-cochains `im(δ_{k+1})`. -/
@[expose] noncomputable def coexactCochains (C : DiscreteExteriorComplex ι) (k : ℕ) :
    Submodule ℝ (HodgeCochainSpace C k) :=
  LinearMap.range (HodgeCochainSpace.deltaOp C k)

/-- A `k`-cochain is harmonic (`Δ_k α = 0`) if and only if it is both closed (`d_k α = 0`) and
coclosed (`incomingCodiff C k α = 0`). -/
theorem mem_harmonicCochains_iff_closed_and_coclosed (C : DiscreteExteriorComplex ι) (k : ℕ)
    (α : HodgeCochainSpace C k) :
    α ∈ harmonicCochains C k ↔
      HodgeCochainSpace.dOp C k α = 0 ∧ incomingCodiff C k α = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hδ⟩ ↦ ?_⟩
  · rw [harmonicCochains, LinearMap.mem_ker] at h
    have hinner := inner_self_discreteHodgeLaplacian C k α
    rw [h, inner_zero_right] at hinner
    have hd_nonneg : 0 ≤ ⟪HodgeCochainSpace.dOp C k α, HodgeCochainSpace.dOp C k α⟫_ℝ :=
      real_inner_self_nonneg
    have hδ_nonneg : 0 ≤ ⟪incomingCodiff C k α, incomingCodiff C k α⟫_ℝ :=
      real_inner_self_nonneg
    have hd0 : ⟪HodgeCochainSpace.dOp C k α, HodgeCochainSpace.dOp C k α⟫_ℝ = 0 := by linarith
    have hδ0 : ⟪incomingCodiff C k α, incomingCodiff C k α⟫_ℝ = 0 := by linarith
    exact ⟨inner_self_eq_zero.mp hd0, inner_self_eq_zero.mp hδ0⟩
  · rw [harmonicCochains, LinearMap.mem_ker, discreteHodgeLaplacian, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, hd, hδ, map_zero, map_zero, add_zero]

theorem harmonicCochains_eq_ker_inf_ker (C : DiscreteExteriorComplex ι) (k : ℕ) :
    harmonicCochains C k =
      LinearMap.ker (HodgeCochainSpace.dOp C k) ⊓ LinearMap.ker (incomingCodiff C k) := by
  ext α
  simp [mem_harmonicCochains_iff_closed_and_coclosed]

theorem ker_dOp_eq_orthogonal_coexact (C : DiscreteExteriorComplex ι) (k : ℕ) :
    LinearMap.ker (HodgeCochainSpace.dOp C k) = (coexactCochains C k)ᗮ := by
  ext α
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
  refine ⟨fun hα β hβ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨γ, rfl⟩ := hβ
    rw [real_inner_comm, ← (discreteStokes_coboundary C k).2.1 α γ, hα, inner_zero_left]
  · rw [← inner_self_eq_zero (𝕜 := ℝ),
      (discreteStokes_coboundary C k).2.1 α (HodgeCochainSpace.dOp C k α), real_inner_comm]
    exact h _ ⟨HodgeCochainSpace.dOp C k α, rfl⟩

theorem ker_incomingCodiff_eq_orthogonal_exact (C : DiscreteExteriorComplex ι) (k : ℕ) :
    LinearMap.ker (incomingCodiff C k) = (exactCochains C k)ᗮ := by
  cases k with
  | zero =>
    ext α
    simp [exactCochains]
  | succ k =>
    ext α
    rw [incomingCodiff_succ, LinearMap.mem_ker, Submodule.mem_orthogonal]
    refine ⟨fun hα β hβ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨γ, rfl⟩ := hβ
      change ⟪(HodgeCochainSpace.dOp C k) γ, α⟫_ℝ = 0
      rw [(discreteStokes_coboundary C k).2.1 γ α, hα, inner_zero_right]
    · rw [← inner_self_eq_zero (𝕜 := ℝ), ← (discreteStokes_coboundary C k).2.1
        (HodgeCochainSpace.deltaOp C k α) α]
      exact h _ ⟨HodgeCochainSpace.deltaOp C k α, rfl⟩

theorem orthogonal_exact_coexact (C : DiscreteExteriorComplex ι) (k : ℕ) :
    ∀ α ∈ exactCochains C k, ∀ β ∈ coexactCochains C k, ⟪α, β⟫_ℝ = 0 := by
  intro α hα β hβ
  obtain ⟨γ₁, rfl⟩ := hα
  obtain ⟨γ₂, rfl⟩ := hβ
  rw [← (discreteStokes_coboundary C k).2.1]
  have hcomp : HodgeCochainSpace.dOp C k (incomingExtDeriv C k γ₁) = 0 :=
    LinearMap.congr_fun (dOp_comp_incomingExtDeriv C k) γ₁
  rw [hcomp, inner_zero_left]

theorem orthogonal_harmonic_exact (C : DiscreteExteriorComplex ι) (k : ℕ) :
    ∀ α ∈ harmonicCochains C k, ∀ β ∈ exactCochains C k, ⟪α, β⟫_ℝ = 0 := by
  intro α hα β hβ
  have hδ : α ∈ LinearMap.ker (incomingCodiff C k) :=
    ((mem_harmonicCochains_iff_closed_and_coclosed C k α).mp hα).2
  rw [ker_incomingCodiff_eq_orthogonal_exact, Submodule.mem_orthogonal] at hδ
  rw [real_inner_comm]
  exact hδ β hβ

theorem orthogonal_harmonic_coexact (C : DiscreteExteriorComplex ι) (k : ℕ) :
    ∀ α ∈ harmonicCochains C k, ∀ β ∈ coexactCochains C k, ⟪α, β⟫_ℝ = 0 := by
  intro α hα β hβ
  have hd : α ∈ LinearMap.ker (HodgeCochainSpace.dOp C k) :=
    ((mem_harmonicCochains_iff_closed_and_coclosed C k α).mp hα).1
  rw [ker_dOp_eq_orthogonal_coexact, Submodule.mem_orthogonal] at hd
  rw [real_inner_comm]
  exact hd β hβ

theorem ker_dOp_eq_harmonic_sup_exact (C : DiscreteExteriorComplex ι) (k : ℕ) :
    LinearMap.ker (HodgeCochainSpace.dOp C k) = harmonicCochains C k ⊔ exactCochains C k := by
  have hle : exactCochains C k ≤ LinearMap.ker (HodgeCochainSpace.dOp C k) := by
    rintro _ ⟨γ, rfl⟩
    exact LinearMap.congr_fun (dOp_comp_incomingExtDeriv C k) γ
  have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
  have horth : (exactCochains C k)ᗮ ⊓ LinearMap.ker (HodgeCochainSpace.dOp C k) =
      harmonicCochains C k := by
    rw [← ker_incomingCodiff_eq_orthogonal_exact, harmonicCochains_eq_ker_inf_ker, inf_comm]
  rw [horth, sup_comm] at hsup
  exact hsup.symm

theorem inf_harmonic_exact_eq_bot (C : DiscreteExteriorComplex ι) (k : ℕ) :
    harmonicCochains C k ⊓ exactCochains C k = ⊥ := by
  rw [eq_bot_iff]
  intro α ⟨hh, he⟩
  have h0 : ⟪α, α⟫_ℝ = 0 := orthogonal_harmonic_exact C k α hh α he
  exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp h0)

/-- **Finite-Dimensional Discrete Hodge--Helmholtz Orthogonal Decomposition Theorem**:
On `HodgeCochainSpace C k`:
1. The harmonic, exact, and coexact subspaces `ℋ^k`, `im d_{k-1}`, `im δ_{k+1}` are pairwise
   orthogonal and sum to `⊤`: `ℋ^k ⊔ im d_{k-1} ⊔ im δ_{k+1} = ⊤`.
2. Their pairwise intersections vanish (`Disjoint ℋ^k (im d_{k-1} ⊔ im δ_{k+1})` and
   `Disjoint (im d_{k-1}) (im δ_{k+1})`).
3. Every `k`-cochain `α` admits a unique decomposition `α = α_harm + α_exact + α_coexact` with
   `α_harm ∈ ℋ^k`, `α_exact ∈ im d_{k-1}`, `α_coexact ∈ im δ_{k+1}`. -/
theorem discreteHodge_orthogonalDecomp (C : DiscreteExteriorComplex ι) (k : ℕ) :
    (harmonicCochains C k ⊔ exactCochains C k ⊔ coexactCochains C k = ⊤) ∧
    (Disjoint (harmonicCochains C k) (exactCochains C k ⊔ coexactCochains C k)) ∧
    (Disjoint (exactCochains C k) (coexactCochains C k)) ∧
    (∀ α : HodgeCochainSpace C k,
      ∃! t : harmonicCochains C k × exactCochains C k × coexactCochains C k,
        α = t.1.1 + t.2.1.1 + t.2.2.1) := by
  have hsup : harmonicCochains C k ⊔ exactCochains C k ⊔ coexactCochains C k = ⊤ := by
    rw [← ker_dOp_eq_harmonic_sup_exact, ker_dOp_eq_orthogonal_coexact, sup_comm]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hdisj_he_c : Disjoint (harmonicCochains C k ⊔ exactCochains C k) (coexactCochains C k) := by
    rw [← ker_dOp_eq_harmonic_sup_exact, ker_dOp_eq_orthogonal_coexact]
    exact (Submodule.isCompl_orthogonal (coexactCochains C k)).symm.disjoint
  have hdisj_ec : Disjoint (exactCochains C k) (coexactCochains C k) := by
    rw [disjoint_iff, eq_bot_iff]
    intro α ⟨he, hc⟩
    exact (Submodule.mem_bot ℝ).mpr
      (inner_self_eq_zero.mp (orthogonal_exact_coexact C k α he α hc))
  have hdisj_h_ec :
      Disjoint (harmonicCochains C k) (exactCochains C k ⊔ coexactCochains C k) := by
    rw [disjoint_iff, eq_bot_iff]
    intro α ⟨hh, hec⟩
    have hmem : α ∈ exactCochains C k ⊔ coexactCochains C k := hec
    obtain ⟨β, hβ, γ, hγ, rfl⟩ := Submodule.mem_sup.mp hmem
    have h1 : ⟪β + γ, β⟫_ℝ = 0 := orthogonal_harmonic_exact C k (β + γ) hh β hβ
    have h2 : ⟪β + γ, γ⟫_ℝ = 0 := orthogonal_harmonic_coexact C k (β + γ) hh γ hγ
    have h0 : ⟪β + γ, β + γ⟫_ℝ = 0 := by
      rw [inner_add_right, h1, h2, add_zero]
    exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp h0)
  refine ⟨hsup, hdisj_h_ec, hdisj_ec, fun α ↦ ?_⟩
  have hmem1 : α ∈ (harmonicCochains C k ⊔ exactCochains C k) ⊔ coexactCochains C k := by
    rw [hsup]; exact Submodule.mem_top
  obtain ⟨uv, huv, w, hw, rfl⟩ := Submodule.mem_sup.mp hmem1
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp huv
  refine ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩, rfl, ?_⟩
  rintro ⟨⟨u', hu'⟩, ⟨v', hv'⟩, ⟨w', hw'⟩⟩ heq
  have hdiff1 : (u + v) - (u' + v') = w' - w := by
    calc (u + v) - (u' + v')
        = (u + v + w) - (u' + v' + w') + (w' - w) := by abel
      _ = w' - w := by rw [heq, sub_self, zero_add]
  have hw_bot : w' - w ∈ (harmonicCochains C k ⊔ exactCochains C k) ⊓ coexactCochains C k := by
    refine ⟨?_, Submodule.sub_mem _ hw' hw⟩
    rw [← hdiff1]
    exact Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hv))
      (Submodule.add_mem _ (Submodule.mem_sup_left hu') (Submodule.mem_sup_right hv'))
  rw [hdisj_he_c.eq_bot, Submodule.mem_bot] at hw_bot
  have hw_eq : w' = w := sub_eq_zero.mp hw_bot
  subst hw_eq
  have huv_eq : u + v = u' + v' := add_right_cancel heq
  have huv_bot : u - u' ∈ harmonicCochains C k ⊓ exactCochains C k := by
    refine ⟨Submodule.sub_mem _ hu hu', ?_⟩
    have hvv : u - u' = v' - v := by
      apply sub_eq_of_eq_add
      calc u = (u + v) - v := (add_sub_cancel_right u v).symm
        _ = (u' + v') - v := by rw [huv_eq]
        _ = v' - v + u' := by abel
    rw [hvv]
    exact Submodule.sub_mem _ hv' hv
  rw [inf_harmonic_exact_eq_bot, Submodule.mem_bot] at huv_bot
  have hu_eq : u' = u := (sub_eq_zero.mp huv_bot).symm
  subst hu_eq
  have hv_eq : v' = v := (add_left_cancel huv_eq).symm
  subst hv_eq
  rfl

/-- **Simplicial Hodge Representation Isomorphism**: in every degree `k : ℕ`, the space of
harmonic `k`-cochains `harmonicCochains C k` is canonically `ℝ`-linearly isomorphic to the
degree-`k` simplicial cohomology `(C.cohomology k : Type _)`. -/
noncomputable def harmonicLinearEquivHomology
    (C : DiscreteExteriorComplex ι) (k : ℕ) :
    harmonicCochains C k ≃ₗ[ℝ] C.cohomology k := by
  classical
  let K := LinearMap.ker (HodgeCochainSpace.dOp C k)
  let Hsub : Submodule ℝ K := (harmonicCochains C k).submoduleOf K
  let Esub : Submodule ℝ K := (exactCochains C k).submoduleOf K
  have hHle : harmonicCochains C k ≤ K := fun α hα ↦
    ((mem_harmonicCochains_iff_closed_and_coclosed C k α).mp hα).1
  have hcompl : IsCompl Esub Hsub := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨α, hα⟩ ⟨hE, hH⟩
      have h0 : α ∈ harmonicCochains C k ⊓ exactCochains C k := ⟨hH, hE⟩
      rw [inf_harmonic_exact_eq_bot, Submodule.mem_bot] at h0
      exact (Submodule.mem_bot ℝ).mpr (Subtype.ext h0)
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨α, hα⟩ _
      have hα' : α ∈ harmonicCochains C k ⊔ exactCochains C k := by
        rw [← ker_dOp_eq_harmonic_sup_exact]; exact hα
      obtain ⟨h, hh, e, he, hsum⟩ := Submodule.mem_sup.mp hα'
      have heK : e ∈ K := by
        obtain ⟨γ, rfl⟩ := he
        exact LinearMap.congr_fun (dOp_comp_incomingExtDeriv C k) γ
      have hsum' : (⟨e, heK⟩ : K) + ⟨h, hHle hh⟩ = ⟨α, hα⟩ :=
        Subtype.ext (by change e + h = α; rw [add_comm]; exact hsum)
      rw [← hsum']
      exact Submodule.add_mem _ (Submodule.mem_sup_left he) (Submodule.mem_sup_right hh)
  let e_Hsub : harmonicCochains C k ≃ₗ[ℝ] Hsub :=
    { toFun := fun ⟨α, hα⟩ ↦ ⟨⟨α, hHle hα⟩, hα⟩
      invFun := fun ⟨⟨α, _⟩, hα⟩ ↦ ⟨α, hα⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e_harm : harmonicCochains C k ≃ₗ[ℝ] (K ⧸ Esub) :=
    e_Hsub.trans (Submodule.quotientEquivOfIsCompl Esub Hsub hcompl).symm
  let homologyOfShortComplexIso :
      ∀ {X₁ X₂ X₃ : Type _} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
        [Module ℝ X₁] [Module ℝ X₂] [Module ℝ X₃]
        (f : X₁ →ₗ[ℝ] X₂) (g : X₂ →ₗ[ℝ] X₃) (hfg : g.comp f = 0),
        (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ≃ₗ[ℝ]
          (CategoryTheory.ShortComplex.moduleCatMk f g hfg).homology := by
    intro X₁ X₂ X₃ _ _ _ _ _ _ f g hfg
    let S := CategoryTheory.ShortComplex.moduleCatMk f g hfg
    have hsub : (LinearMap.range f).submoduleOf (LinearMap.ker g) =
        LinearMap.range S.moduleCatToCycles := by
      ext ⟨x, hx⟩
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩⟩
    have eQ : (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ≃ₗ[ℝ]
        (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
      Submodule.Quotient.equiv _ _ (LinearEquiv.refl ℝ (LinearMap.ker g)) (by
        change Submodule.map (LinearMap.id : LinearMap.ker g →ₗ[ℝ] LinearMap.ker g) _ = _
        rw [Submodule.map_id]; exact hsub)
    exact eQ.trans S.moduleCatHomologyIso.symm.toLinearEquiv
  cases k with
  | zero =>
    let sc0 :
        C.toCochainComplex.sc' 0 0 1 ≅
          CategoryTheory.ShortComplex.moduleCatMk
            (0 : HodgeCochainSpace C 0 →ₗ[ℝ] HodgeCochainSpace C 0)
            (HodgeCochainSpace.dOp C 0)
            (LinearMap.ext fun _ ↦ map_zero (HodgeCochainSpace.dOp C 0)) := by
      refine CategoryTheory.ShortComplex.isoMk
        (HodgeCochainSpace.linearEquiv C 0).symm.toModuleIso
        (HodgeCochainSpace.linearEquiv C 0).symm.toModuleIso
        (HodgeCochainSpace.linearEquiv C 1).symm.toModuleIso ?_ ?_
      · apply ModuleCat.hom_ext
        ext α
        apply HodgeCochainSpace.ext
        ext σ
        have hd0 : C.toCochainComplex.d 0 0 = 0 := C.toCochainComplex.shape 0 0 (by simp)
        have hf : (C.toCochainComplex.sc' 0 0 1).f = C.toCochainComplex.d 0 0 := rfl
        have hlhs : ((HodgeCochainSpace.linearEquiv C 0).symm (0 : C.Cochain 0)).toCochain σ = 0 :=
          rfl
        have hrhs : ((C.toCochainComplex.sc' 0 0 1).f.hom α) σ = 0 := by
          rw [hf, hd0]; rfl
        exact hlhs.trans hrhs.symm
      · apply ModuleCat.hom_ext
        ext α
        apply HodgeCochainSpace.ext
        ext σ
        have hd := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (CochainComplex.of_d (fun m ↦ ModuleCat.of ℝ (C.Cochain m))
            (fun m ↦ ModuleCat.ofHom (C.extDeriv m)) 0)) α
        exact congrFun hd.symm σ
    have h0 : (K ⧸ Esub) ≃ₗ[ℝ]
        (LinearMap.ker (HodgeCochainSpace.dOp C 0) ⧸
          (LinearMap.range (0 : HodgeCochainSpace C 0 →ₗ[ℝ] HodgeCochainSpace C 0)).submoduleOf
            (LinearMap.ker (HodgeCochainSpace.dOp C 0))) := by
      refine Submodule.Quotient.equiv _ _ (LinearEquiv.refl ℝ K) ?_
      change Submodule.map (LinearMap.id : K →ₗ[ℝ] K) Esub = _
      rw [Submodule.map_id]; ext ⟨x, hx⟩; simp [Esub, exactCochains, Submodule.submoduleOf]
    exact e_harm.trans (h0.trans ((homologyOfShortComplexIso
      (0 : HodgeCochainSpace C 0 →ₗ[ℝ] HodgeCochainSpace C 0)
      (HodgeCochainSpace.dOp C 0)
      (LinearMap.ext fun _ ↦ map_zero (HodgeCochainSpace.dOp C 0))).trans
      ((CategoryTheory.ShortComplex.homologyMapIso sc0).symm.toLinearEquiv.trans
        (C.toCochainComplex.homologyIsoSc' 0 0 1 (by simp) (by simp)).symm.toLinearEquiv)))
  | succ n =>
    let scS :
        C.toCochainComplex.sc' n (n + 1) (n + 2) ≅
          CategoryTheory.ShortComplex.moduleCatMk
            (HodgeCochainSpace.dOp C n) (HodgeCochainSpace.dOp C (n + 1))
            (HodgeCochainSpace.dOp_comp_dOp C n) := by
      refine CategoryTheory.ShortComplex.isoMk
        (HodgeCochainSpace.linearEquiv C n).symm.toModuleIso
        (HodgeCochainSpace.linearEquiv C (n + 1)).symm.toModuleIso
        (HodgeCochainSpace.linearEquiv C (n + 2)).symm.toModuleIso ?_ ?_
      · apply ModuleCat.hom_ext
        ext α
        apply HodgeCochainSpace.ext
        ext σ
        have hd := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (CochainComplex.of_d (fun m ↦ ModuleCat.of ℝ (C.Cochain m))
            (fun m ↦ ModuleCat.ofHom (C.extDeriv m)) n)) α
        exact congrFun hd.symm σ
      · apply ModuleCat.hom_ext
        ext α
        apply HodgeCochainSpace.ext
        ext σ
        have hd := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (CochainComplex.of_d (fun m ↦ ModuleCat.of ℝ (C.Cochain m))
            (fun m ↦ ModuleCat.ofHom (C.extDeriv m)) (n + 1))) α
        exact congrFun hd.symm σ
    exact e_harm.trans ((homologyOfShortComplexIso
      (HodgeCochainSpace.dOp C n) (HodgeCochainSpace.dOp C (n + 1))
      (HodgeCochainSpace.dOp_comp_dOp C n)).trans
      ((CategoryTheory.ShortComplex.homologyMapIso scS).symm.toLinearEquiv.trans
        (C.toCochainComplex.homologyIsoSc' n (n + 1) (n + 2)
          (by simp) (by simp)).symm.toLinearEquiv))

end HodgeDecomposition

/-! ### 3. Pinkall--Polthier cotangent-weight Dirichlet energy and Hodge decomposition -/

section CotangentLaplacian

/-- Given a finite `2`-simplex cell `t : K.RealizationCell 2` and an embedding `emb : ι → P`
whose image on `t` is affinely independent, construct the Euclidean `Affine.Triangle ℝ P`
whose `j`-th vertex (`j : Fin 3`) is `emb (t.vertexEmbedding j)`. -/
@[expose] def triangleOfCell {ι P : Type*} [LinearOrder ι] [NormedAddCommGroup P]
  [InnerProductSpace ℝ P]
    (K : AbstractSimplicialComplex ι)
    (emb : ι → P) (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (t : K.RealizationCell 2) : Affine.Triangle ℝ P :=
  ⟨fun j ↦ emb (t.vertexEmbedding j), hInd t⟩

@[simp]
theorem triangleOfCell_points {ι P : Type*} [LinearOrder ι] [NormedAddCommGroup P]
    [InnerProductSpace ℝ P]
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (t : K.RealizationCell 2) (j : Fin 3) :
    (triangleOfCell K emb hInd t).points j = emb (t.vertexEmbedding j) :=
  rfl

/-- Local index of a vertex `v : ι` inside a `2`-cell `t : K.RealizationCell 2` when `v ∈ t.1.1`. -/
@[expose] noncomputable def localVertexIdx {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (t : K.RealizationCell 2) {v : ι} (hv : v ∈ t.1.1) :
    Fin 3 := by
  classical
  have hmem : v ∈ Set.range t.vertexEmbedding := by
    have himg : Finset.image t.vertexEmbedding Finset.univ = t.1.1 := t.image_vertexEmbedding
    rw [← himg, Finset.mem_image] at hv
    obtain ⟨j, _, rfl⟩ := hv
    exact Set.mem_range_self j
  exact Classical.choose hmem

theorem vertexEmbedding_localVertexIdx {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (t : K.RealizationCell 2) {v : ι} (hv : v ∈ t.1.1) :
    t.vertexEmbedding (localVertexIdx t hv) = v := by
  classical
  have hmem : v ∈ Set.range t.vertexEmbedding := by
    have himg : Finset.image t.vertexEmbedding Finset.univ = t.1.1 := t.image_vertexEmbedding
    rw [← himg, Finset.mem_image] at hv
    obtain ⟨j, _, rfl⟩ := hv
    exact Set.mem_range_self j
  exact Classical.choose_spec hmem

/-- The unique opposite vertex index `k : Fin 3` in a `2`-cell `t` complementary to two
distinct vertices `u, w ∈ t`. -/
@[expose] noncomputable def oppositeVertexIdx {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (t : K.RealizationCell 2)
    {u w : ι} (hu : u ∈ t.1.1) (hw : w ∈ t.1.1) : Fin 3 :=
  0 - localVertexIdx t hu - localVertexIdx t hw

theorem fin_three_ne_of_sub {i j : Fin 3} (hij : i ≠ j) :
    i ≠ (0 - i - j : Fin 3) ∧ j ≠ (0 - i - j : Fin 3) := by
  revert i j hij
  decide

/-- **Circumcentric / Cotangent Hodge Volume Assignment** on an embedded `2`-dimensional
simplicial triangulation `(K, emb)`:
- Degree `0`: unit primal vertex weight `1`, dual cell area `|⋆v| = ∑_{t ∋ v} A_{t, v}` equal to
  the sum of incident circumcentric kite areas (`circumcentricKiteArea`),
- Degree `1`: primal edge length `|e| = dist (emb e₀) (emb e₁)`, dual edge length
  `|⋆e| = ∑_{t ⊇ e} h_{t, e}` equal to the sum of circumcentric dual half-edge lengths
  (`circumcentricDualHalfEdge`) over triangles `t` containing `e`,
- Degree `2`: primal triangle area `|t| = Area(triangleOfCell t)`, dual point weight `1`,
- Degree `k ≥ 3`: unit primal and dual weights `1`. -/
@[expose] noncomputable def cotangentHodgeVolumes {ι P : Type*} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j))) :
    PaperLib.AbstractSimplicialComplex.HodgeVolumes K where
  primalVol
    | 0, _ => 1
    | 1, e => dist (emb (e.vertexEmbedding 0)) (emb (e.vertexEmbedding 1))
    | 2, t => (triangleOfCell K emb hInd t).volume
    | _ + 3, _ => 1
  dualVol
    | 0, cv => by
      classical
      exact ∑ t : K.RealizationCell 2,
        if h : cv.vertexEmbedding 0 ∈ t.1.1 then
          PaperLib.Affine.Simplex.circumcentricKiteArea (triangleOfCell K emb hInd t)
            (localVertexIdx t h)
        else 0
    | 1, e => by
      classical
      exact ∑ t : K.RealizationCell 2,
        if h : e.vertexEmbedding 0 ∈ t.1.1 ∧ e.vertexEmbedding 1 ∈ t.1.1 then
          PaperLib.Affine.Simplex.circumcentricDualHalfEdge (triangleOfCell K emb hInd t)
            (localVertexIdx t h.1) (localVertexIdx t h.2)
        else 0
    | 2, _ => 1
    | _ + 3, _ => 1

/-- Under `cotangentHodgeVolumes`, every `0`-simplex has unit primal weight `1`. -/
theorem cotangentHodgeVolumes_primalVol_zero {ι P : Type*} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (v : ι) :
    (cotangentHodgeVolumes K emb hInd).primalVol 0
      (AbstractSimplicialComplex.RealizationCell.vertex K v) = 1 :=
  rfl

/-- **Dual Vertex Area Conservation**: for any non-obtuse triangulated surface `(K, emb)`, the sum
of all circumcentric vertex dual areas `∑_v |⋆v|` equals the total triangle mesh area
`∑_t Area(t)`. -/
theorem sum_cotangentHodgeVolumes_dualVol_zero {ι P : Type*} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      PaperLib.Affine.Simplex.IsNonObtuseTriangle (triangleOfCell K emb hInd t)) :
    ∑ v : ι, (cotangentHodgeVolumes K emb hInd).dualVol 0
        (AbstractSimplicialComplex.RealizationCell.vertex K v) =
      ∑ t : K.RealizationCell 2, (triangleOfCell K emb hInd t).volume := by
  classical
  simp only [cotangentHodgeVolumes]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hv0 : ∀ v : ι,
      (AbstractSimplicialComplex.RealizationCell.vertex K v).vertexEmbedding 0 = v := fun v ↦
    AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex v 0
  have hterm : ∀ v : ι,
      (if h : (AbstractSimplicialComplex.RealizationCell.vertex K v).vertexEmbedding 0 ∈ t.1.1
        then PaperLib.Affine.Simplex.circumcentricKiteArea (triangleOfCell K emb hInd t)
          (localVertexIdx t h) else 0) =
      if h : v ∈ t.1.1 then
        PaperLib.Affine.Simplex.circumcentricKiteArea (triangleOfCell K emb hInd t)
          (localVertexIdx t h) else 0 := by
    intro v
    by_cases hv : v ∈ t.1.1
    · have hv' :
          (AbstractSimplicialComplex.RealizationCell.vertex K v).vertexEmbedding 0 ∈ t.1.1 := by
        rw [hv0 v]; exact hv
      rw [dite_eq_left hv', dite_eq_left hv]
      congr 1
      exact t.vertexEmbedding.injective
        (by rw [vertexEmbedding_localVertexIdx, vertexEmbedding_localVertexIdx, hv0 v])
    · have hv' :
          ¬ (AbstractSimplicialComplex.RealizationCell.vertex K v).vertexEmbedding 0 ∈ t.1.1 := by
        rw [hv0 v]; exact hv
      rw [dite_eq_right hv', dite_eq_right hv]
  have h2 : (∑ v : ι,
      if h : (AbstractSimplicialComplex.RealizationCell.vertex K v).vertexEmbedding 0 ∈ t.1.1
        then PaperLib.Affine.Simplex.circumcentricKiteArea (triangleOfCell K emb hInd t)
          (localVertexIdx t h) else 0) =
      ∑ v : {v : ι // v ∈ t.1.1},
        PaperLib.Affine.Simplex.circumcentricKiteArea (triangleOfCell K emb hInd t)
          (localVertexIdx t v.2) := by
    simp_rw [hterm]
    have hsub : (∑ v ∈ t.1.1,
          if h : v ∈ t.1.1 then
            PaperLib.Affine.Simplex.circumcentricKiteArea (triangleOfCell K emb hInd t)
              (localVertexIdx t h) else 0) =
        ∑ v : ι, if h : v ∈ t.1.1 then
          PaperLib.Affine.Simplex.circumcentricKiteArea (triangleOfCell K emb hInd t)
            (localVertexIdx t h) else 0 :=
      Finset.sum_subset (Finset.subset_univ t.1.1) fun v _ hv ↦ dite_eq_right hv
    rw [← hsub, ← Finset.sum_coe_sort t.1.1]
    exact Finset.sum_congr rfl fun ⟨v, hv⟩ _ ↦ dite_eq_left hv
  have hbij : (∑ v : ι,
      if h : (AbstractSimplicialComplex.RealizationCell.vertex K v).vertexEmbedding 0 ∈ t.1.1
        then PaperLib.Affine.Simplex.circumcentricKiteArea (triangleOfCell K emb hInd t)
          (localVertexIdx t h) else 0) =
      ∑ j : Fin 3, PaperLib.Affine.Simplex.circumcentricKiteArea
        (triangleOfCell K emb hInd t) j := by
    rw [h2]
    refine Fintype.sum_bijective
      (fun v : {v : ι // v ∈ t.1.1} ↦ localVertexIdx t v.2) ?_ _ _ (fun _ ↦ rfl)
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v₁ v₂ heq ↦ Subtype.ext ?_, by simp [Fintype.card_coe, t.2]⟩
    have heq' : localVertexIdx t v₁.2 = localVertexIdx t v₂.2 := heq
    calc v₁.1 = t.vertexEmbedding (localVertexIdx t v₁.2) :=
          (vertexEmbedding_localVertexIdx t v₁.2).symm
      _ = t.vertexEmbedding (localVertexIdx t v₂.2) := by rw [heq']
      _ = v₂.1 := vertexEmbedding_localVertexIdx t v₂.2
  rw [hbij, PaperLib.Affine.Simplex.sum_circumcentricKiteArea_eq_volume (hNonObtuse t)]

/-- **Cotangent Edge-Weight Formula**: on a non-obtuse triangulated surface `(K, emb)` with distinct
embedded edge endpoints, for any adjacent edge `{u, w}`, the DEC edge conductance
`w_{uw} = |⋆e| / |e|` equals half the sum of cotangents of angles opposite `{u, w}` in all
incident triangles:
`w_{uw} = (1 / 2) ∑_{t ⊇ {u, w}} cot(∠ (emb u) (emb v_opp) (emb w))`. -/
theorem cotangentHodgeVolumes_edgeConductance_eq_half_sum_cot {ι P : Type*}
    [Fintype ι] [LinearOrder ι] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      PaperLib.Affine.Simplex.IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    {u w : ι} (hadj : K.oneSkeleton.Adj u w) :
    (cotangentHodgeVolumes K emb hInd).edgeConductance u w =
      (1 / 2) * ∑ t : K.RealizationCell 2,
        if h : u ∈ t.1.1 ∧ w ∈ t.1.1 then
          Real.cot (∠ (emb u)
            ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
            (emb w))
        else 0 := by
  classical
  set e := PaperLib.AbstractSimplicialComplex.HodgeVolumes.edgeCellOfAdj hadj
  rw [(cotangentHodgeVolumes K emb hInd).edgeConductance_of_adj hadj,
    PaperLib.AbstractSimplicialComplex.HodgeVolumes.hodgeRatio_apply]
  have hab_set : ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Set ι) = {u, w} := by
    have h1 : ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Set ι) = (e.1.1 : Set ι) := by
      rw [← e.image_vertexEmbedding]
      ext x
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩],
        fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩
    exact h1.trans (PaperLib.AbstractSimplicialComplex.HodgeVolumes.coe_edgeCellOfAdj hadj)
  have hab_cases :
      (e.vertexEmbedding 0 = u ∧ e.vertexEmbedding 1 = w) ∨
      (e.vertexEmbedding 0 = w ∧ e.vertexEmbedding 1 = u) := by
    have ha_mem : e.vertexEmbedding 0 ∈ ({u, w} : Set ι) := hab_set ▸ Set.mem_insert _ _
    have hb_mem : e.vertexEmbedding 1 ∈ ({u, w} : Set ι) :=
      hab_set ▸ Set.mem_insert_of_mem _ rfl
    have hab_ne : e.vertexEmbedding 0 ≠ e.vertexEmbedding 1 :=
      e.vertexEmbedding.injective.ne (by decide)
    rcases Set.mem_insert_iff.mp ha_mem with haw | haw <;>
      rcases Set.mem_insert_iff.mp hb_mem with hbw | hbw
    · exact absurd (haw.trans hbw.symm) hab_ne
    · exact Or.inl ⟨haw, Set.mem_singleton_iff.mp hbw⟩
    · exact Or.inr ⟨Set.mem_singleton_iff.mp haw, hbw⟩
    · exact absurd ((Set.mem_singleton_iff.mp haw).trans (Set.mem_singleton_iff.mp hbw).symm)
        hab_ne
  have hab_dist : dist (emb (e.vertexEmbedding 0)) (emb (e.vertexEmbedding 1)) =
      dist (emb u) (emb w) := by
    rcases hab_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, dist_comm]
  have hdual_eq : (cotangentHodgeVolumes K emb hInd).dualVol 1 e =
      ∑ t : K.RealizationCell 2,
        if h : u ∈ t.1.1 ∧ w ∈ t.1.1 then
          PaperLib.Affine.Simplex.circumcentricDualHalfEdge (triangleOfCell K emb hInd t)
            (localVertexIdx t h.1) (localVertexIdx t h.2)
        else 0 := by
    simp only [cotangentHodgeVolumes]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases hab_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hiff : (e.vertexEmbedding 0 ∈ t.1.1 ∧ e.vertexEmbedding 1 ∈ t.1.1) ↔
          (u ∈ t.1.1 ∧ w ∈ t.1.1) := by rw [h0, h1]
      by_cases h1' : e.vertexEmbedding 0 ∈ t.1.1 ∧ e.vertexEmbedding 1 ∈ t.1.1
      · have h2' : u ∈ t.1.1 ∧ w ∈ t.1.1 := hiff.mp h1'
        rw [dite_eq_left h1', dite_eq_left h2']
        congr 1
        · exact t.vertexEmbedding.injective
            (by rw [vertexEmbedding_localVertexIdx, vertexEmbedding_localVertexIdx, h0])
        · exact t.vertexEmbedding.injective
            (by rw [vertexEmbedding_localVertexIdx, vertexEmbedding_localVertexIdx, h1])
      · have h2' : ¬ (u ∈ t.1.1 ∧ w ∈ t.1.1) := fun h ↦ h1' (hiff.mpr h)
        rw [dite_eq_right h1', dite_eq_right h2']
    · have hiff : (e.vertexEmbedding 0 ∈ t.1.1 ∧ e.vertexEmbedding 1 ∈ t.1.1) ↔
          (u ∈ t.1.1 ∧ w ∈ t.1.1) := by rw [h0, h1, and_comm]
      by_cases h1' : e.vertexEmbedding 0 ∈ t.1.1 ∧ e.vertexEmbedding 1 ∈ t.1.1
      · have h2' : u ∈ t.1.1 ∧ w ∈ t.1.1 := hiff.mp h1'
        rw [dite_eq_left h1', dite_eq_left h2']
        have he1 : localVertexIdx t h1'.1 = localVertexIdx t h2'.2 :=
          t.vertexEmbedding.injective
            (by rw [vertexEmbedding_localVertexIdx, vertexEmbedding_localVertexIdx, h0])
        have he2 : localVertexIdx t h1'.2 = localVertexIdx t h2'.1 :=
          t.vertexEmbedding.injective
            (by rw [vertexEmbedding_localVertexIdx, vertexEmbedding_localVertexIdx, h1])
        rw [he1, he2]
        exact PaperLib.Affine.Simplex.circumcentricDualHalfEdge_comm
          (triangleOfCell K emb hInd t) _ _
      · have h2' : ¬ (u ∈ t.1.1 ∧ w ∈ t.1.1) := fun h ↦ h1' (hiff.mpr h)
        rw [dite_eq_right h1', dite_eq_right h2']
  have hprimal_eq : (cotangentHodgeVolumes K emb hInd).primalVol 1 e = dist (emb u) (emb w) :=
    hab_dist
  rw [hprimal_eq, hdual_eq, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : u ∈ t.1.1 ∧ w ∈ t.1.1
  · rw [dite_eq_left h, dite_eq_left h]
    have hij : localVertexIdx t h.1 ≠ localVertexIdx t h.2 := fun hij' ↦ hadj.ne
      ((vertexEmbedding_localVertexIdx t h.1).symm.trans
        ((congrArg t.vertexEmbedding hij').trans (vertexEmbedding_localVertexIdx t h.2)))
    obtain ⟨hik, hjk⟩ := fin_three_ne_of_sub hij
    have hcot := PaperLib.Affine.Simplex.circumcentricDualHalfEdge_eq_half_dist_mul_cot
      (hNonObtuse t) hij hik hjk
    have hpi : (triangleOfCell K emb hInd t).points (localVertexIdx t h.1) = emb u := by
      simp [vertexEmbedding_localVertexIdx t h.1]
    have hpj : (triangleOfCell K emb hInd t).points (localVertexIdx t h.2) = emb w := by
      simp [vertexEmbedding_localVertexIdx t h.2]
    rw [hcot, hpi, hpj]
    have hdist_pos : 0 < dist (emb u) (emb w) := dist_pos.mpr fun hbot ↦
      hij ((hInd t).injective ((triangleOfCell_points K emb hInd t (localVertexIdx t h.1)).trans
        ((hpi.trans (hbot.trans hpj.symm)).trans
          (triangleOfCell_points K emb hInd t (localVertexIdx t h.2)).symm)))
    field_simp [hdist_pos.ne']
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    simp

/-- **Pinkall--Polthier Cotangent Dirichlet Energy Identity**: for any non-obtuse embedded
triangulated surface `(K, emb)` with positive dual vertex areas and any vertex scalar field
`f : ι → ℝ`, the DEC Dirichlet quadratic form equals the triangle-by-triangle Pinkall--Polthier
cotangent Dirichlet energy. -/
theorem pinkallPolthier_cotangent_dirichletEnergy {ι P : Type*}
    [Fintype ι] [LinearOrder ι] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      PaperLib.Affine.Simplex.IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hDualPos : ∀ v : ι, 0 < (cotangentHodgeVolumes K emb hInd).dualVol 0
      (AbstractSimplicialComplex.RealizationCell.vertex K v))
    (f : ι → ℝ) :
    ∑ v : ι, (cotangentHodgeVolumes K emb hInd).dualVol 0
        (AbstractSimplicialComplex.RealizationCell.vertex K v) *
        f v * (- (cotangentHodgeVolumes K emb hInd).decScalarLaplacian f v) =
      (1 / 2) * ∑ t : K.RealizationCell 2,
        ∑ i : Fin 3, ∑ j : Fin 3,
          if i ≠ j then
            (1 / 2) * Real.cot (∠ (emb (t.vertexEmbedding i))
              (emb (t.vertexEmbedding (0 - i - j))) (emb (t.vertexEmbedding j))) *
              (f (t.vertexEmbedding j) - f (t.vertexEmbedding i)) ^ 2
          else 0 := by
  classical
  set vol := cotangentHodgeVolumes K emb hInd
  rw [vol.sum_dualVol_mul_neg_decScalarLaplacian
    (cotangentHodgeVolumes_primalVol_zero K emb hInd) hDualPos f]
  congr 1
  have hzero_nonadj : ∀ u w : ι, u ≠ w → ¬ K.oneSkeleton.Adj u w →
      ∀ t : K.RealizationCell 2, ¬ (u ∈ t.1.1 ∧ w ∈ t.1.1) := by
    intro u w huw hna t ⟨hu, hw⟩
    exact hna ⟨huw, insert u {w}, K.isRelLowerSet_faces.mem_of_le t.1.2 (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · rcases Finset.mem_singleton.mp hx' with rfl; exact hw)
      (Finset.insert_nonempty u {w}), by simp⟩
  have hcond : ∀ u w : ι, vol.edgeConductance u w * (f w - f u) ^ 2 =
      ((1 / 2) * ∑ t : K.RealizationCell 2,
        if h : u ∈ t.1.1 ∧ w ∈ t.1.1 then
          Real.cot (∠ (emb u)
            ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
            (emb w))
        else 0) * (f w - f u) ^ 2 := by
    intro u w
    by_cases huw : u = w
    · subst huw; simp
    · congr 1
      by_cases hadj : K.oneSkeleton.Adj u w
      · exact cotangentHodgeVolumes_edgeConductance_eq_half_sum_cot K emb hInd hNonObtuse hadj
      · rw [vol.edgeConductance_eq_zero_of_not_adj hadj]
        symm
        rw [mul_eq_zero]
        right
        exact Finset.sum_eq_zero fun t _ ↦ dite_eq_right (hzero_nonadj u w huw hadj t)
  simp_rw [hcond]
  have hlhs_eq :
      (∑ u : ι, ∑ w : ι, ((1 / 2) * ∑ t : K.RealizationCell 2,
        if h : u ∈ t.1.1 ∧ w ∈ t.1.1 then
          Real.cot (∠ (emb u)
            ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
            (emb w))
        else 0) * (f w - f u) ^ 2) =
      ∑ t : K.RealizationCell 2, ∑ u : ι, ∑ w : ι,
        if h : u ∈ t.1.1 ∧ w ∈ t.1.1 then
          (1 / 2) * Real.cot (∠ (emb u)
            ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
            (emb w)) * (f w - f u) ^ 2
        else 0 := by
    have hsw1 : ∀ u w : ι,
        ((1 / 2) * ∑ t : K.RealizationCell 2,
          if h : u ∈ t.1.1 ∧ w ∈ t.1.1 then
            Real.cot (∠ (emb u)
              ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
              (emb w))
          else 0) * (f w - f u) ^ 2 =
        ∑ t : K.RealizationCell 2,
          (if h : u ∈ t.1.1 ∧ w ∈ t.1.1 then
            Real.cot (∠ (emb u)
              ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
              (emb w))
          else 0) * ((1 / 2) * (f w - f u) ^ 2) := fun u w ↦ by
      rw [mul_comm (1 / 2 : ℝ) _, mul_assoc, Finset.sum_mul]
    simp_rw [hsw1]
    have hsw2 : ∀ u : ι,
        (∑ w : ι, ∑ t : K.RealizationCell 2,
          (if h : u ∈ t.1.1 ∧ w ∈ t.1.1 then
            Real.cot (∠ (emb u)
              ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
              (emb w))
          else 0) * ((1 / 2) * (f w - f u) ^ 2)) =
        ∑ t : K.RealizationCell 2, ∑ w : ι,
          (if h : u ∈ t.1.1 ∧ w ∈ t.1.1 then
            Real.cot (∠ (emb u)
              ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
              (emb w))
          else 0) * ((1 / 2) * (f w - f u) ^ 2) := fun u ↦ Finset.sum_comm
    simp_rw [hsw2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> ring
  rw [hlhs_eq]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hpair_bij :
      (∑ u : ι, ∑ w : ι,
        if h : u ∈ t.1.1 ∧ w ∈ t.1.1 then
          (1 / 2) * Real.cot (∠ (emb u)
            ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
            (emb w)) * (f w - f u) ^ 2
        else 0) =
      ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin 3))).filter
          (fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2),
        (1 / 2) * Real.cot (∠ (emb (t.vertexEmbedding p.1))
          (emb (t.vertexEmbedding (0 - p.1 - p.2))) (emb (t.vertexEmbedding p.2))) *
          (f (t.vertexEmbedding p.2) - f (t.vertexEmbedding p.1)) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    have hsplit :
        (∑ p : ι × ι,
          if h : p.1 ∈ t.1.1 ∧ p.2 ∈ t.1.1 then
            (1 / 2) * Real.cot (∠ (emb p.1)
              ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
              (emb p.2)) * (f p.2 - f p.1) ^ 2
          else 0) =
        ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset ι)).filter
            (fun p : ι × ι ↦ (p.1 ∈ t.1.1 ∧ p.2 ∈ t.1.1) ∧ p.1 ≠ p.2),
          if h : p.1 ∈ t.1.1 ∧ p.2 ∈ t.1.1 then
            (1 / 2) * Real.cot (∠ (emb p.1)
              ((triangleOfCell K emb hInd t).points (oppositeVertexIdx t h.1 h.2))
              (emb p.2)) * (f p.2 - f p.1) ^ 2
          else 0 := by
      rw [← Finset.univ_product_univ]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp_mem hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have hnot : ¬ ((p.1 ∈ t.1.1 ∧ p.2 ∈ t.1.1) ∧ p.1 ≠ p.2) := fun h ↦ hp ⟨hp_mem, h⟩
      by_cases h1 : p.1 ∈ t.1.1 ∧ p.2 ∈ t.1.1
      · have h2 : p.1 = p.2 := by by_contra hne; exact hnot ⟨h1, hne⟩
        rw [dite_eq_left h1]
        simp [h2]
      · exact dite_eq_right h1
    rw [hsplit]
    refine Finset.sum_bij
      (fun p hp ↦
        (localVertexIdx t (Finset.mem_filter.mp hp).2.1.1,
         localVertexIdx t (Finset.mem_filter.mp hp).2.1.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have hp_mem := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun heq ↦ hp_mem.2 ?_⟩
      change localVertexIdx t hp_mem.1.1 = localVertexIdx t hp_mem.1.2 at heq
      calc p.1 = t.vertexEmbedding (localVertexIdx t hp_mem.1.1) :=
            (vertexEmbedding_localVertexIdx t hp_mem.1.1).symm
        _ = t.vertexEmbedding (localVertexIdx t hp_mem.1.2) := congrArg t.vertexEmbedding heq
        _ = p.2 := vertexEmbedding_localVertexIdx t hp_mem.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      exact Prod.ext
        ((vertexEmbedding_localVertexIdx t h1.1).symm.trans
          ((congrArg t.vertexEmbedding (Prod.ext_iff.mp heq).1).trans
            (vertexEmbedding_localVertexIdx t h2.1)))
        ((vertexEmbedding_localVertexIdx t h1.2).symm.trans
          ((congrArg t.vertexEmbedding (Prod.ext_iff.mp heq).2).trans
            (vertexEmbedding_localVertexIdx t h2.2)))
    · intro q hq
      have hq_ne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have h1 : t.vertexEmbedding q.1 ∈ t.1.1 := t.vertexEmbedding_mem q.1
      have h2 : t.vertexEmbedding q.2 ∈ t.1.1 := t.vertexEmbedding_mem q.2
      refine ⟨(t.vertexEmbedding q.1, t.vertexEmbedding q.2),
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ⟨h1, h2⟩,
            t.vertexEmbedding.injective.ne hq_ne⟩,
        Prod.ext (t.vertexEmbedding.injective (vertexEmbedding_localVertexIdx t h1))
          (t.vertexEmbedding.injective (vertexEmbedding_localVertexIdx t h2))⟩
    · intro p hp
      have hp_mem := (Finset.mem_filter.mp hp).2.1
      rw [dite_eq_left hp_mem]
      dsimp only [oppositeVertexIdx]
      rw [triangleOfCell_points, vertexEmbedding_localVertexIdx t hp_mem.1,
        vertexEmbedding_localVertexIdx t hp_mem.2]
  rw [hpair_bij, Finset.sum_filter, Finset.sum_product]

/-- **Combined Cotangent DEC Hodge Decomposition & Dirichlet Energy Theorem**: on any non-obtuse
embedded triangulated surface `(K, emb)` whose circumcentric dual vertex areas and dual edge lengths
are strictly positive (`vol.IsPositive`), `⟨K, cotangentHodgeVolumes K emb hInd, hPos⟩` forms a
`DiscreteExteriorComplex` satisfying both:
1. Full discrete Hodge--Helmholtz orthogonal decomposition `ℋ^k ⊕ im d_{k-1} ⊕ im δ_{k+1} = C^k`
   and harmonic cohomology isomorphism `ℋ^k ≃ₗ[ℝ] H^k(K; ℝ)` in every degree `k`, and
2. The Pinkall--Polthier cotangent-weight Dirichlet energy identity for `d₀`. -/
theorem discreteHodge_orthogonalDecomp_cotangent {ι P : Type*}
    [Fintype ι] [LinearOrder ι] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (K : AbstractSimplicialComplex ι) (emb : ι → P)
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)))
    (hNonObtuse : ∀ t : K.RealizationCell 2,
      PaperLib.Affine.Simplex.IsNonObtuseTriangle (triangleOfCell K emb hInd t))
    (hPos : (cotangentHodgeVolumes K emb hInd).IsPositive) :
    let C : DiscreteExteriorComplex ι :=
      ⟨K, cotangentHodgeVolumes K emb hInd, hPos⟩
    (∀ k : ℕ,
      (harmonicCochains C k ⊔ exactCochains C k ⊔ coexactCochains C k = ⊤) ∧
      Nonempty (harmonicCochains C k ≃ₗ[ℝ] C.cohomology k)) ∧
    (∀ f : ι → ℝ,
      ∑ v : ι, C.volumes.dualVol 0 (AbstractSimplicialComplex.RealizationCell.vertex K v) *
          f v * (- C.volumes.decScalarLaplacian f v) =
        (1 / 2) * ∑ t : K.RealizationCell 2,
          ∑ i : Fin 3, ∑ j : Fin 3,
            if i ≠ j then
              (1 / 2) * Real.cot (∠ (emb (t.vertexEmbedding i))
                (emb (t.vertexEmbedding (0 - i - j))) (emb (t.vertexEmbedding j))) *
                (f (t.vertexEmbedding j) - f (t.vertexEmbedding i)) ^ 2
            else 0) := by
  intro C
  refine ⟨fun k ↦ ⟨(discreteHodge_orthogonalDecomp C k).1, ⟨harmonicLinearEquivHomology C k⟩⟩,
    fun f ↦ ?_⟩
  exact pinkallPolthier_cotangent_dirichletEnergy K emb hInd hNonObtuse
    (fun v ↦ hPos.dualVol_pos 0 (AbstractSimplicialComplex.RealizationCell.vertex K v)) f

end CotangentLaplacian

/-! ### 4. Concrete positive and negative cotangent DEC witnesses -/

section CotangentWitnesses

private theorem equilateralTriangle_reindex_isNonObtuse (e : Fin 3 ≃ Fin 3) :
    PaperLib.Affine.Simplex.IsNonObtuseTriangle
      (PaperLib.EuclideanGeometry.equilateralTriangle2D.reindex e) := by
  rw [PaperLib.Affine.Simplex.isNonObtuseTriangle_reindex]
  exact PaperLib.EuclideanGeometry.equilateralTriangle2D_isAcuteTriangle.isNonObtuseTriangle

private noncomputable def cellEquivFin3 {K : AbstractSimplicialComplex (Fin 3)}
    (t : K.RealizationCell 2) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective t.vertexEmbedding
    ((Fintype.bijective_iff_injective_and_card t.vertexEmbedding).mpr
      ⟨t.vertexEmbedding.injective, by simp⟩)

private theorem triangleOfCell_equilateral_reindex {K : AbstractSimplicialComplex (Fin 3)}
    (hInd : ∀ t : K.RealizationCell 2,
      AffineIndependent ℝ (fun j : Fin 3 ↦
        PaperLib.EuclideanGeometry.equilateralTriangle2D.points (t.vertexEmbedding j)))
    (t : K.RealizationCell 2) :
    triangleOfCell K PaperLib.EuclideanGeometry.equilateralTriangle2D.points hInd t =
      PaperLib.EuclideanGeometry.equilateralTriangle2D.reindex (cellEquivFin3 t).symm := by
  ext j
  simp [triangleOfCell, cellEquivFin3]

/-- **Positive Witness (Equilateral Triangle Cotangent DEC Complex)**:
On the `2`-simplex `⊤ : AbstractSimplicialComplex (Fin 3)` embedded onto the equilateral triangle
`PaperLib.EuclideanGeometry.equilateralTriangle2D` in `EuclideanSpace ℝ (Fin 2)`:
1. The triangle is non-obtuse (every angle equals `π / 3`),
2. All circumcentric dual vertex areas and dual edge lengths are strictly positive
   (`(cotangentHodgeVolumes ...).IsPositive`). -/
private theorem equilateralMesh_cotangent_witness :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤
    let emb : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      PaperLib.EuclideanGeometry.equilateralTriangle2D.points
    have hInd : ∀ t : K.RealizationCell 2,
        AffineIndependent ℝ (fun j : Fin 3 ↦ emb (t.vertexEmbedding j)) := by
      intro t
      exact PaperLib.EuclideanGeometry.equilateralTriangle2D.independent.comp_embedding
        ⟨t.vertexEmbedding, t.vertexEmbedding.injective⟩
    (∀ t : K.RealizationCell 2,
      PaperLib.Affine.Simplex.IsNonObtuseTriangle (triangleOfCell K emb hInd t)) ∧
    (cotangentHodgeVolumes K emb hInd).IsPositive := by
  intro K emb hInd
  have hNonObtuse : ∀ t : K.RealizationCell 2,
      PaperLib.Affine.Simplex.IsNonObtuseTriangle (triangleOfCell K emb hInd t) := by
    intro t
    rw [triangleOfCell_equilateral_reindex hInd t]
    exact equilateralTriangle_reindex_isNonObtuse (cellEquivFin3 t).symm
  let ht0 : K.RealizationCell 2 :=
    ⟨⟨Finset.univ, by change Finset.Nonempty (Finset.univ : Finset (Fin 3)); simp⟩, by simp⟩
  let e : Fin 3 ≃ Fin 3 := (cellEquivFin3 ht0).symm
  have hreindex : triangleOfCell K emb hInd ht0 =
      PaperLib.EuclideanGeometry.equilateralTriangle2D.reindex e :=
    triangleOfCell_equilateral_reindex hInd ht0
  have hhalf_pos : ∀ i j : Fin 3, i ≠ j →
      0 < PaperLib.Affine.Simplex.circumcentricDualHalfEdge
        (triangleOfCell K emb hInd ht0) i j := by
    intro i j hij
    rw [hreindex, PaperLib.Affine.Simplex.circumcentricDualHalfEdge_reindex,
      PaperLib.EuclideanGeometry.equilateralTriangle2D_circumcentricDualHalfEdge
        (e.symm.injective.ne hij)]
    positivity
  refine ⟨hNonObtuse,
    PaperLib.AbstractSimplicialComplex.HodgeVolumes.isPositive_iff.mpr fun k σ ↦ ?_⟩
  rcases k with _ | _ | _ | k
  · refine ⟨by simp [cotangentHodgeVolumes], ?_⟩
    simp only [cotangentHodgeVolumes]
    have hmem0 : σ.vertexEmbedding 0 ∈ ht0.1.1 := Finset.mem_univ _
    have hnonneg : ∀ t ∈ (Finset.univ : Finset (K.RealizationCell 2)),
        0 ≤ (if h : σ.vertexEmbedding 0 ∈ t.1.1 then
          PaperLib.Affine.Simplex.circumcentricKiteArea (triangleOfCell K emb hInd t)
            (localVertexIdx t h)
        else 0) := fun t _ ↦ by
      split_ifs with h
      · exact PaperLib.Affine.Simplex.circumcentricKiteArea_nonneg _ _
      · exact le_rfl
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg (Finset.mem_univ ht0))
    rw [dite_eq_left hmem0]
    have hne1 : localVertexIdx ht0 hmem0 ≠ localVertexIdx ht0 hmem0 + 1 := by
      intro h; have := congrArg (· - localVertexIdx ht0 hmem0) h; simp at this
    have hne2 : localVertexIdx ht0 hmem0 ≠ localVertexIdx ht0 hmem0 + 2 := by
      intro h; have := congrArg (· - localVertexIdx ht0 hmem0) h; simp at this
    have hd01 : 0 < dist ((triangleOfCell K emb hInd ht0).points (localVertexIdx ht0 hmem0))
        ((triangleOfCell K emb hInd ht0).points (localVertexIdx ht0 hmem0 + 1)) :=
      dist_pos.mpr ((hInd ht0).injective.ne hne1)
    have hd02 : 0 < dist ((triangleOfCell K emb hInd ht0).points (localVertexIdx ht0 hmem0))
        ((triangleOfCell K emb hInd ht0).points (localVertexIdx ht0 hmem0 + 2)) :=
      dist_pos.mpr ((hInd ht0).injective.ne hne2)
    have hh1 : 0 < PaperLib.Affine.Simplex.circumcentricDualHalfEdge
        (triangleOfCell K emb hInd ht0) (localVertexIdx ht0 hmem0) (localVertexIdx ht0 hmem0 + 1) :=
      hhalf_pos _ _ hne1
    have hh2 : 0 < PaperLib.Affine.Simplex.circumcentricDualHalfEdge
        (triangleOfCell K emb hInd ht0) (localVertexIdx ht0 hmem0) (localVertexIdx ht0 hmem0 + 2) :=
      hhalf_pos _ _ hne2
    rw [PaperLib.Affine.Simplex.circumcentricKiteArea_def]
    positivity
  · constructor
    · simp only [cotangentHodgeVolumes]
      exact dist_pos.mpr
        (PaperLib.EuclideanGeometry.equilateralTriangle2D.independent.injective.ne
          (σ.vertexEmbedding.injective.ne (by decide)))
    · simp only [cotangentHodgeVolumes]
      have hmem0 : σ.vertexEmbedding 0 ∈ ht0.1.1 ∧ σ.vertexEmbedding 1 ∈ ht0.1.1 :=
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      have hnonneg : ∀ t ∈ (Finset.univ : Finset (K.RealizationCell 2)),
          0 ≤ (if h : σ.vertexEmbedding 0 ∈ t.1.1 ∧ σ.vertexEmbedding 1 ∈ t.1.1 then
            PaperLib.Affine.Simplex.circumcentricDualHalfEdge (triangleOfCell K emb hInd t)
              (localVertexIdx t h.1) (localVertexIdx t h.2)
          else 0) := fun t _ ↦ by
        split_ifs with h
        · exact PaperLib.Affine.Simplex.circumcentricDualHalfEdge_nonneg _ _ _
        · exact le_rfl
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg (Finset.mem_univ ht0))
      rw [dite_eq_left hmem0]
      have hij : localVertexIdx ht0 hmem0.1 ≠ localVertexIdx ht0 hmem0.2 := fun hij' ↦
        σ.vertexEmbedding.injective.ne (by decide)
          ((vertexEmbedding_localVertexIdx ht0 hmem0.1).symm.trans
            ((congrArg ht0.vertexEmbedding hij').trans
              (vertexEmbedding_localVertexIdx ht0 hmem0.2)))
      exact hhalf_pos _ _ hij
  · refine ⟨?_, by simp [cotangentHodgeVolumes]⟩
    simp only [cotangentHodgeVolumes]
    rw [triangleOfCell_equilateral_reindex hInd σ, Affine.Simplex.volume_reindex]
    exact PaperLib.EuclideanGeometry.equilateralTriangle2D.volume_pos
  · exact ⟨by norm_num [cotangentHodgeVolumes], by norm_num [cotangentHodgeVolumes]⟩

/-- **Negative Witness (Obtuse Triangle Negative Cotangent Weight)**:
There exists an obtuse Euclidean triangle `t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`
(explicitly with vertices `(0, 0)`, `(2, 0)`, `(1, 1 / 3)`) that fails `IsNonObtuseTriangle` and has
strictly negative cotangent weight `Real.cot (∠ (t.points 0) (t.points 2) (t.points 1)) < 0` at its
obtuse apex vertex `2`. -/
private theorem exists_obtuse_negative_cotangent_witness :
    ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      ¬ PaperLib.Affine.Simplex.IsNonObtuseTriangle t ∧
        Real.cot (∠ (t.points 0) (t.points 2) (t.points 1)) < 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 3]
  have hind : AffineIndependent ℝ ![p₀, p₁, p₂] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0,
      Fintype.linearIndependent_iff]
    intro g hg i
    have huniv :
        (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have hg0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have hg1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p₀, p₁, p₂] at hg0 hg1
    have hg2_zero : g ⟨2, by decide⟩ = 0 := by linarith
    have hg1_zero : g ⟨1, by decide⟩ = 0 := by linarith
    rcases i with ⟨x, hx⟩
    fin_cases x
    · contradiction
    · exact hg1_zero
    · exact hg2_zero
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![p₀, p₁, p₂], hind⟩
  have hdist_lp : ∀ x₁ y₁ x₂ y₂ : ℝ,
      dist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) =
        √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := fun x₁ y₁ x₂ y₂ ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq]
  have h01 : dist (t.points 0) (t.points 1) = 2 := by
    change dist p₀ p₁ = 2
    rw [hdist_lp, show ((0 : ℝ) - 2) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have h02 : dist (t.points 0) (t.points 2) = √(10 / 9) := by
    change dist p₀ p₂ = √(10 / 9); rw [hdist_lp]; norm_num
  have h12 : dist (t.points 1) (t.points 2) = √(10 / 9) := by
    change dist p₁ p₂ = √(10 / 9); rw [hdist_lp]; norm_num
  have hlaw := EuclideanGeometry.law_cos (t.points 0) (t.points 2) (t.points 1)
  rw [h01, h02, h12] at hlaw
  have hsqrt : √(10 / 9) * √(10 / 9) = 10 / 9 := Real.mul_self_sqrt (by norm_num)
  have hcos_neg : Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) < 0 := by nlinarith
  have hgt_pi_div_two : Real.pi / 2 < ∠ (t.points 0) (t.points 2) (t.points 1) := by
    rw [← Real.cos_pi_div_two] at hcos_neg
    by_contra hle; push Not at hle
    have hmono := Real.strictAntiOn_cos.antitoneOn
      ⟨EuclideanGeometry.angle_nonneg _ _ _, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
    linarith
  have hnot : ¬ PaperLib.Affine.Simplex.IsNonObtuseTriangle t := fun hno ↦
    not_le_of_gt hgt_pi_div_two ((PaperLib.Affine.Simplex.isNonObtuseTriangle_iff t).mp hno 0 1 2
      (by decide) (by decide) (by decide))
  have hsin_pos : 0 < Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)) :=
    EuclideanGeometry.sin_pos_of_not_collinear
      ((affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)).mp t.independent)
  refine ⟨t, hnot, ?_⟩
  rw [Real.cot_eq_cos_div_sin]
  exact div_neg_of_neg_of_pos hcos_neg hsin_pos

end CotangentWitnesses

end PaperLib.Geometry.PoissonDiscreteDiff
