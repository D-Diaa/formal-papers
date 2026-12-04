module

public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import PaperLib.LinearAlgebra.QuantumInformation.PiTensorInner
public import PaperLib.LinearAlgebra.TensorProduct.Decomposable

/-!
# Bipartite and Multipartite Tensor Separability and Entanglement

This module develops bipartite, full, and subset-bipartition separability and entanglement on
binary tensor products `H₁ ⊗[𝕜] H₂` and finite indexed tensor products `⨂[𝕜] i : ι, H i` under
standard Lean axioms:

1. **Algebraic bipartite and full separability**:
   Defines `QuantumInformation.IsBipartiteSeparable`, `QuantumInformation.IsBipartiteEntangled`,
   and `QuantumInformation.IsSeparable` (via `PiTensorProduct.segreCone`) over general commutative
   semirings, together with `_def` and `_iff` characterizations, closure under zero, pure tensors,
   scalar multiplication, and factorwise linear maps, and invariance under local linear
   equivalences, tensor-factor swaps, and index reindexings.
2. **Hilbert-space entanglement, bipartition hierarchy, and Bell criterion**:
   Over `𝕜 = ℝ` or `𝕜 = ℂ`, establishes invariance under local linear isometric equivalences,
   defines `QuantumInformation.IsBipartitionSeparable` and
   `QuantumInformation.IsMultipartiteEntangled`, proves the bipartition hierarchy
   `QuantumInformation.IsBipartitionSeparable.of_isSeparable` and
   `QuantumInformation.IsMultipartiteEntangled.not_isSeparable`, proves the binary equivalence
   `QuantumInformation.isMultipartiteEntangled_finTwo_iff`, derives the orthonormal rank-two Bell
   criterion `QuantumInformation.isBipartiteEntangled_tmul_add_tmul`, and exhibits concrete
   separable and entangled witnesses on two-qubit complex Euclidean spaces.

## Main declarations

- `QuantumInformation.IsBipartiteSeparable`, `QuantumInformation.IsBipartiteEntangled`,
  `QuantumInformation.IsSeparable`, `QuantumInformation.IsBipartitionSeparable`,
  `QuantumInformation.IsMultipartiteEntangled`:
  bipartite, full, and subset-bipartition separability and entanglement predicates.
- `QuantumInformation.IsBipartitionSeparable.of_isSeparable`,
  `QuantumInformation.IsMultipartiteEntangled.not_isSeparable`,
  `QuantumInformation.isMultipartiteEntangled_finTwo_iff`:
  bipartition hierarchy and `Fin 2` bipartite/multipartite entanglement equivalence.
- `QuantumInformation.isBipartiteEntangled_tmul_add_tmul`,
  `QuantumInformation.exists_isBipartiteEntangled_euclideanSpace_fin_two`,
  `QuantumInformation.exists_isMultipartiteEntangled_pi_euclideanSpace_fin_two`:
  orthonormal rank-two Bell criterion and two-qubit witnesses.
-/

public section

open scoped TensorProduct InnerProductSpace PiTensorProduct

namespace QuantumInformation

/-! ### Algebraic separability and entanglement definitions and APIs -/

section AlgebraicSeparability

variable {𝕜 : Type*} [CommSemiring 𝕜]
  {H₁ H₂ H₁' H₂' : Type*}
  [AddCommMonoid H₁] [AddCommMonoid H₂] [AddCommMonoid H₁'] [AddCommMonoid H₂']
  [Module 𝕜 H₁] [Module 𝕜 H₂] [Module 𝕜 H₁'] [Module 𝕜 H₂']

/-- A binary tensor `ψ : H₁ ⊗[𝕜] H₂` is bipartite separable if it is decomposable
(`TensorProduct.IsDecomposable 𝕜 ψ`). -/
def IsBipartiteSeparable (ψ : H₁ ⊗[𝕜] H₂) : Prop :=
  TensorProduct.IsDecomposable 𝕜 ψ

/-- Definitional unfolding of `QuantumInformation.IsBipartiteSeparable`. -/
theorem isBipartiteSeparable_def (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable ψ = TensorProduct.IsDecomposable 𝕜 ψ := by
  rfl

/-- Characterization of `QuantumInformation.IsBipartiteSeparable` in terms of
`TensorProduct.IsDecomposable`. -/
theorem isBipartiteSeparable_iff_isDecomposable (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable ψ ↔ TensorProduct.IsDecomposable 𝕜 ψ := by
  rfl

/-- Existential characterization of `QuantumInformation.IsBipartiteSeparable`: `ψ = x ⊗ₜ[𝕜] y`
for some `x : H₁` and `y : H₂`. -/
theorem isBipartiteSeparable_iff (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable ψ ↔ ∃ x : H₁, ∃ y : H₂, x ⊗ₜ[𝕜] y = ψ := by
  exact TensorProduct.isDecomposable_iff

/-- The zero tensor `0 : H₁ ⊗[𝕜] H₂` is bipartite separable. -/
@[simp]
theorem isBipartiteSeparable_zero :
    IsBipartiteSeparable (0 : H₁ ⊗[𝕜] H₂) := by
  exact TensorProduct.IsDecomposable.zero

/-- Every pure tensor `x ⊗ₜ[𝕜] y` is bipartite separable. -/
@[simp]
theorem isBipartiteSeparable_tmul (x : H₁) (y : H₂) :
    IsBipartiteSeparable (x ⊗ₜ[𝕜] y) := by
  exact TensorProduct.IsDecomposable.tmul x y

/-- Scalar multiples of bipartite separable tensors are bipartite separable. -/
theorem IsBipartiteSeparable.smul (c : 𝕜) {ψ : H₁ ⊗[𝕜] H₂} (hψ : IsBipartiteSeparable ψ) :
    IsBipartiteSeparable (c • ψ) := by
  exact TensorProduct.IsDecomposable.smul c hψ

/-- `TensorProduct.map f g` preserves bipartite separability. -/
theorem IsBipartiteSeparable.map (f : H₁ →ₗ[𝕜] H₁') (g : H₂ →ₗ[𝕜] H₂')
    {ψ : H₁ ⊗[𝕜] H₂} (hψ : IsBipartiteSeparable ψ) :
    IsBipartiteSeparable (TensorProduct.map f g ψ) := by
  exact TensorProduct.IsDecomposable.map f g hψ

/-- `TensorProduct.congr` preserves and reflects `QuantumInformation.IsBipartiteSeparable`. -/
@[simp, grind =]
theorem isBipartiteSeparable_congr_iff (e₁ : H₁ ≃ₗ[𝕜] H₁') (e₂ : H₂ ≃ₗ[𝕜] H₂')
    (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable (TensorProduct.congr e₁ e₂ ψ) ↔ IsBipartiteSeparable ψ := by
  exact TensorProduct.isDecomposable_congr_iff e₁ e₂ ψ

/-- `TensorProduct.comm` preserves and reflects `QuantumInformation.IsBipartiteSeparable`. -/
@[simp, grind =]
theorem isBipartiteSeparable_comm_iff (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable (TensorProduct.comm 𝕜 H₁ H₂ ψ) ↔ IsBipartiteSeparable ψ := by
  exact TensorProduct.isDecomposable_comm_iff ψ

/-- Scaling by a unit scalar preserves and reflects `QuantumInformation.IsBipartiteSeparable`. -/
theorem isBipartiteSeparable_smul_iff {c : 𝕜} (hc : IsUnit c) (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable (c • ψ) ↔ IsBipartiteSeparable ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul c⟩
  obtain ⟨u, rfl⟩ := hc
  have hinv := h.smul ((u⁻¹ : 𝕜ˣ) : 𝕜)
  rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hinv

/-- A binary tensor `ψ : H₁ ⊗[𝕜] H₂` is bipartite entangled if it is nonzero and not bipartite
separable. -/
def IsBipartiteEntangled (ψ : H₁ ⊗[𝕜] H₂) : Prop :=
  ψ ≠ 0 ∧ ¬ IsBipartiteSeparable ψ

/-- Definitional unfolding of `QuantumInformation.IsBipartiteEntangled`. -/
theorem isBipartiteEntangled_def (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteEntangled ψ = (ψ ≠ 0 ∧ ¬ IsBipartiteSeparable ψ) := by
  rfl

/-- Unfolding characterization of `QuantumInformation.IsBipartiteEntangled`. -/
theorem isBipartiteEntangled_iff (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteEntangled ψ ↔ ψ ≠ 0 ∧ ¬ IsBipartiteSeparable ψ := by
  rfl

/-- A bipartite entangled vector is nonzero. -/
theorem IsBipartiteEntangled.ne_zero {ψ : H₁ ⊗[𝕜] H₂} (hψ : IsBipartiteEntangled ψ) :
    ψ ≠ 0 := by
  exact hψ.1

/-- A bipartite entangled vector is not bipartite separable. -/
theorem IsBipartiteEntangled.not_isBipartiteSeparable {ψ : H₁ ⊗[𝕜] H₂}
    (hψ : IsBipartiteEntangled ψ) :
    ¬ IsBipartiteSeparable ψ := by
  exact hψ.2

/-- The zero tensor `0 : H₁ ⊗[𝕜] H₂` is not bipartite entangled. -/
@[simp]
theorem not_isBipartiteEntangled_zero :
    ¬ IsBipartiteEntangled (0 : H₁ ⊗[𝕜] H₂) :=
  fun h ↦ h.ne_zero rfl

/-- No pure tensor `x ⊗ₜ[𝕜] y` is bipartite entangled. -/
@[simp]
theorem not_isBipartiteEntangled_tmul (x : H₁) (y : H₂) :
    ¬ IsBipartiteEntangled (x ⊗ₜ[𝕜] y) :=
  fun h ↦ h.not_isBipartiteSeparable (isBipartiteSeparable_tmul x y)

/-- `TensorProduct.congr` preserves and reflects `QuantumInformation.IsBipartiteEntangled`. -/
@[simp, grind =]
theorem isBipartiteEntangled_congr_iff (e₁ : H₁ ≃ₗ[𝕜] H₁') (e₂ : H₂ ≃ₗ[𝕜] H₂')
    (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteEntangled (TensorProduct.congr e₁ e₂ ψ) ↔ IsBipartiteEntangled ψ := by
  simp only [isBipartiteEntangled_iff, LinearEquiv.map_ne_zero_iff,
    isBipartiteSeparable_congr_iff]

/-- `TensorProduct.comm` preserves and reflects `QuantumInformation.IsBipartiteEntangled`. -/
@[simp, grind =]
theorem isBipartiteEntangled_comm_iff (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteEntangled (TensorProduct.comm 𝕜 H₁ H₂ ψ) ↔ IsBipartiteEntangled ψ := by
  simp only [isBipartiteEntangled_iff, LinearEquiv.map_ne_zero_iff,
    isBipartiteSeparable_comm_iff]

/-- If `TensorProduct.map f g ψ` is bipartite entangled, then `ψ` is bipartite entangled. -/
theorem IsBipartiteEntangled.of_map (f : H₁ →ₗ[𝕜] H₁') (g : H₂ →ₗ[𝕜] H₂')
    {ψ : H₁ ⊗[𝕜] H₂} (hψ : IsBipartiteEntangled (TensorProduct.map f g ψ)) :
    IsBipartiteEntangled ψ := by
  refine ⟨fun h0 ↦ hψ.ne_zero (by rw [h0, map_zero]), fun hsep ↦ ?_⟩
  exact hψ.not_isBipartiteSeparable (hsep.map f g)

/-- An element `ψ : ⨂[𝕜] i : ι, H i` of an indexed tensor product is fully separable if it
belongs to the Segre cone `PiTensorProduct.segreCone 𝕜 H` of pure tensors. -/
def IsSeparable {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)] (ψ : ⨂[𝕜] i : ι, H i) : Prop :=
  ψ ∈ PiTensorProduct.segreCone 𝕜 H

/-- Definitional unfolding of `QuantumInformation.IsSeparable`. -/
theorem isSeparable_def {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)] (ψ : ⨂[𝕜] i : ι, H i) :
    IsSeparable ψ = (ψ ∈ PiTensorProduct.segreCone 𝕜 H) := by
  rfl

/-- Equivalence between `QuantumInformation.IsSeparable` and membership in
`PiTensorProduct.segreCone 𝕜 H`. -/
theorem isSeparable_iff_mem_segreCone {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)] (ψ : ⨂[𝕜] i : ι, H i) :
    IsSeparable ψ ↔ ψ ∈ PiTensorProduct.segreCone 𝕜 H := by
  rfl

/-- Unfolding characterization of `QuantumInformation.IsSeparable`. -/
theorem isSeparable_iff {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)] (ψ : ⨂[𝕜] i : ι, H i) :
    IsSeparable ψ ↔ ∃ v : ∀ i, H i, (⨂ₜ[𝕜] i, v i) = ψ :=
  PiTensorProduct.mem_segreCone_iff

/-- Every pure tensor `⨂ₜ[𝕜] i, v i` is separable. -/
@[simp]
theorem isSeparable_tprod {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)] (v : ∀ i, H i) :
    IsSeparable (⨂ₜ[𝕜] i, v i) := by
  exact ⟨v, rfl⟩

/-- Over any nonempty index type `ι`, `0 : ⨂[𝕜] i : ι, H i` is separable. -/
@[simp]
theorem isSeparable_zero {ι : Type*} [Nonempty ι] {H : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)] :
    IsSeparable (0 : ⨂[𝕜] i : ι, H i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨fun _ ↦ 0, (PiTensorProduct.tprod 𝕜 (s := H)).map_coord_zero i₀ rfl⟩

/-- Over any nonempty index type `ι`, scalar multiples of separable tensors are separable. -/
theorem IsSeparable.smul {ι : Type*} [Nonempty ι] {H : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)]
    (c : 𝕜) {ψ : ⨂[𝕜] i : ι, H i} (hψ : IsSeparable ψ) :
    IsSeparable (c • ψ) := by
  classical
  rcases hψ with ⟨v, rfl⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨Function.update v i₀ (c • v i₀), ?_⟩
  rw [MultilinearMap.map_update_smul, Function.update_eq_self, RingHom.id_apply]

/-- Factorwise linear maps `PiTensorProduct.map f` preserve `QuantumInformation.IsSeparable`. -/
theorem IsSeparable.map {ι : Type*} {H H' : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)]
    [∀ i, AddCommMonoid (H' i)] [∀ i, Module 𝕜 (H' i)]
    (f : ∀ i, H i →ₗ[𝕜] H' i) {ψ : ⨂[𝕜] i : ι, H i} (hψ : IsSeparable ψ) :
    IsSeparable (PiTensorProduct.map f ψ) := by
  rcases hψ with ⟨v, rfl⟩
  exact ⟨fun i ↦ f i (v i), (PiTensorProduct.map_tprod f v).symm⟩

/-- `PiTensorProduct.congr` preserves and reflects `QuantumInformation.IsSeparable`. -/
@[simp, grind =]
theorem isSeparable_congr_iff {ι : Type*} {H H' : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)]
    [∀ i, AddCommMonoid (H' i)] [∀ i, Module 𝕜 (H' i)]
    (e : ∀ i, H i ≃ₗ[𝕜] H' i) (ψ : ⨂[𝕜] i : ι, H i) :
    IsSeparable (PiTensorProduct.congr e ψ) ↔ IsSeparable ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map fun i ↦ (e i).toLinearMap⟩
  rcases h with ⟨w, hw⟩
  refine ⟨fun i ↦ (e i).symm (w i), ?_⟩
  apply (PiTensorProduct.congr e).injective
  rw [← hw, PiTensorProduct.congr_tprod]
  simp

/-- `PiTensorProduct.reindex` preserves and reflects `QuantumInformation.IsSeparable`. -/
@[simp, grind =]
theorem isSeparable_reindex_iff {ι ι₂ : Type*} {H : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)]
    (e : ι ≃ ι₂) (ψ : ⨂[𝕜] i : ι, H i) :
    IsSeparable (PiTensorProduct.reindex 𝕜 H e ψ) ↔ IsSeparable ψ := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun i ↦ cast (congrArg H (e.symm_apply_apply i)) (w (e i)), ?_⟩
    apply (PiTensorProduct.reindex 𝕜 H e).injective
    rw [← hw, PiTensorProduct.reindex_tprod]
    congr 1
    ext j
    have hcast : ∀ (a b : ι₂) (hab : a = b),
        cast (congrArg H (congrArg e.symm hab)) (w a) = w b := by
      rintro a _ rfl
      rfl
    exact hcast (e (e.symm j)) j (e.apply_symm_apply j)
  · rintro ⟨v, rfl⟩
    exact ⟨fun j ↦ v (e.symm j), (PiTensorProduct.reindex_tprod e v).symm⟩

end AlgebraicSeparability

/-! ### Hilbert-space entanglement, bipartition hierarchy, and Bell criterion -/

section HilbertEntanglement

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Scaling by a nonzero scalar preserves and reflects `QuantumInformation.IsBipartiteSeparable`.
-/
theorem isBipartiteSeparable_smul_iff₀ {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    {c : 𝕜} (hc : c ≠ 0) (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable (c • ψ) ↔ IsBipartiteSeparable ψ :=
  isBipartiteSeparable_smul_iff hc.isUnit ψ

/-- Scaling by a nonzero scalar preserves `QuantumInformation.IsBipartiteEntangled`. -/
theorem IsBipartiteEntangled.smul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    {c : 𝕜} (hc : c ≠ 0) {ψ : H₁ ⊗[𝕜] H₂} (hψ : IsBipartiteEntangled ψ) :
    IsBipartiteEntangled (c • ψ) :=
  ⟨smul_ne_zero hc hψ.ne_zero, fun h ↦
    hψ.not_isBipartiteSeparable ((isBipartiteSeparable_smul_iff₀ hc ψ).mp h)⟩

/-- `TensorProduct.mapIsometry` preserves bipartite separability. -/
theorem IsBipartiteSeparable.mapIsometry {H₁ H₂ H₁' H₂' : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    [NormedAddCommGroup H₁'] [InnerProductSpace 𝕜 H₁']
    [NormedAddCommGroup H₂'] [InnerProductSpace 𝕜 H₂']
    (f : H₁ →ₗᵢ[𝕜] H₁') (g : H₂ →ₗᵢ[𝕜] H₂') {ψ : H₁ ⊗[𝕜] H₂} (hψ : IsBipartiteSeparable ψ) :
    IsBipartiteSeparable (TensorProduct.mapIsometry f g ψ) :=
  hψ.map f.toLinearMap g.toLinearMap

/-- `TensorProduct.congrIsometry` preserves and reflects
`QuantumInformation.IsBipartiteSeparable`. -/
@[grind =]
theorem isBipartiteSeparable_congrIsometry_iff {H₁ H₂ H₁' H₂' : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    [NormedAddCommGroup H₁'] [InnerProductSpace 𝕜 H₁']
    [NormedAddCommGroup H₂'] [InnerProductSpace 𝕜 H₂']
    (e₁ : H₁ ≃ₗᵢ[𝕜] H₁') (e₂ : H₂ ≃ₗᵢ[𝕜] H₂') (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable (TensorProduct.congrIsometry e₁ e₂ ψ) ↔ IsBipartiteSeparable ψ :=
  isBipartiteSeparable_congr_iff e₁.toLinearEquiv e₂.toLinearEquiv ψ

/-- `TensorProduct.commIsometry` preserves and reflects
`QuantumInformation.IsBipartiteSeparable`. -/
@[grind =]
theorem isBipartiteSeparable_commIsometry_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteSeparable (TensorProduct.commIsometry 𝕜 H₁ H₂ ψ) ↔ IsBipartiteSeparable ψ :=
  isBipartiteSeparable_comm_iff ψ

/-- `TensorProduct.congrIsometry` preserves and reflects
`QuantumInformation.IsBipartiteEntangled`. -/
@[grind =]
theorem isBipartiteEntangled_congrIsometry_iff {H₁ H₂ H₁' H₂' : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    [NormedAddCommGroup H₁'] [InnerProductSpace 𝕜 H₁']
    [NormedAddCommGroup H₂'] [InnerProductSpace 𝕜 H₂']
    (e₁ : H₁ ≃ₗᵢ[𝕜] H₁') (e₂ : H₂ ≃ₗᵢ[𝕜] H₂') (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteEntangled (TensorProduct.congrIsometry e₁ e₂ ψ) ↔ IsBipartiteEntangled ψ :=
  isBipartiteEntangled_congr_iff e₁.toLinearEquiv e₂.toLinearEquiv ψ

/-- `TensorProduct.commIsometry` preserves and reflects
`QuantumInformation.IsBipartiteEntangled`. -/
@[grind =]
theorem isBipartiteEntangled_commIsometry_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (ψ : H₁ ⊗[𝕜] H₂) :
    IsBipartiteEntangled (TensorProduct.commIsometry 𝕜 H₁ H₂ ψ) ↔ IsBipartiteEntangled ψ :=
  isBipartiteEntangled_comm_iff ψ

/-- Across `PiTensorProduct.finTwoIsometry`, `IsBipartiteSeparable` coincides with `IsSeparable`.
-/
@[simp, grind =]
theorem isSeparable_finTwoIsometry_iff {H : Fin 2 → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    (ψ : ⨂[𝕜] i : Fin 2, H i) :
    IsBipartiteSeparable (PiTensorProduct.finTwoIsometry 𝕜 H ψ) ↔ IsSeparable ψ := by
  rw [isBipartiteSeparable_iff, isSeparable_iff]
  constructor
  · rintro ⟨x₀, x₁, hx⟩
    refine ⟨Fin.cases x₀ (Fin.cases x₁ finZeroElim), ?_⟩
    rw [← PiTensorProduct.finTwoIsometry_symm_tmul,
      (PiTensorProduct.finTwoIsometry 𝕜 H).symm_apply_eq]
    exact hx
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, (PiTensorProduct.finTwoIsometry_tprod v).symm⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

/-- A state `ψ : ⨂[𝕜] i : ι, H i` is bipartition-separable across `s : Finset ι` if its
unfolding `bipartitionEquivIsometry 𝕜 H s ψ` is bipartite separable. -/
def IsBipartitionSeparable (s : Finset ι) (ψ : ⨂[𝕜] i : ι, H i) : Prop :=
  IsBipartiteSeparable (bipartitionEquivIsometry 𝕜 H s ψ)

/-- Definitional unfolding of `QuantumInformation.IsBipartitionSeparable`. -/
theorem isBipartitionSeparable_def (s : Finset ι) (ψ : ⨂[𝕜] i : ι, H i) :
    IsBipartitionSeparable s ψ = IsBipartiteSeparable (bipartitionEquivIsometry 𝕜 H s ψ) := by
  rfl

/-- Unfolding characterization of `QuantumInformation.IsBipartitionSeparable`. -/
theorem isBipartitionSeparable_iff (s : Finset ι) (ψ : ⨂[𝕜] i : ι, H i) :
    IsBipartitionSeparable s ψ ↔ IsBipartiteSeparable (bipartitionEquivIsometry 𝕜 H s ψ) := by
  rfl

/-- Existential characterization of `QuantumInformation.IsBipartitionSeparable`. -/
theorem isBipartitionSeparable_iff_exists (s : Finset ι) (ψ : ⨂[𝕜] i : ι, H i) :
    IsBipartitionSeparable s ψ ↔
      ∃ (a : ⨂[𝕜] i : s, H i) (b : ⨂[𝕜] j : {j // j ∉ s}, H j),
        (bipartitionEquivIsometry 𝕜 H s).symm (a ⊗ₜ[𝕜] b) = ψ := by
  rw [isBipartitionSeparable_iff, isBipartiteSeparable_iff]
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨a, b, (bipartitionEquivIsometry 𝕜 H s).symm_apply_eq.mpr hab⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, ((bipartitionEquivIsometry 𝕜 H s).apply_symm_apply _).symm⟩

/-- The zero state `0 : ⨂[𝕜] i : ι, H i` is bipartition-separable across every `s : Finset ι`. -/
@[simp]
theorem isBipartitionSeparable_zero (s : Finset ι) :
    IsBipartitionSeparable s (0 : ⨂[𝕜] i : ι, H i) := by
  rw [isBipartitionSeparable_iff, map_zero]
  exact isBipartiteSeparable_zero

/-- Every pure tensor `⨂ₜ[𝕜] i, v i` is bipartition-separable across every `s : Finset ι`. -/
@[simp]
theorem isBipartitionSeparable_tprod (s : Finset ι) (v : ∀ i, H i) :
    IsBipartitionSeparable s (⨂ₜ[𝕜] i, v i) := by
  rw [isBipartitionSeparable_iff, bipartitionEquivIsometry_tprod]
  exact isBipartiteSeparable_tmul _ _

/-- Every fully separable state is bipartition-separable across every subset `s : Finset ι`. -/
theorem IsBipartitionSeparable.of_isSeparable {s : Finset ι} {ψ : ⨂[𝕜] i : ι, H i}
    (hψ : IsSeparable ψ) :
    IsBipartitionSeparable s ψ := by
  rcases hψ with ⟨v, rfl⟩
  exact isBipartitionSeparable_tprod s v

/-- Scalar multiples of bipartition-separable states are bipartition-separable. -/
theorem IsBipartitionSeparable.smul (s : Finset ι) (c : 𝕜) {ψ : ⨂[𝕜] i : ι, H i}
    (hψ : IsBipartitionSeparable s ψ) :
    IsBipartitionSeparable s (c • ψ) := by
  rw [isBipartitionSeparable_iff, map_smul]
  exact IsBipartiteSeparable.smul c hψ

/-- A state `ψ : ⨂[𝕜] i : ι, H i` is multipartite entangled if the system has at least two
subsystems (`1 < Fintype.card ι`), `ψ ≠ 0`, and `ψ` fails to be bipartition-separable across
every nontrivial proper subset `s : Finset ι`. -/
def IsMultipartiteEntangled (ψ : ⨂[𝕜] i : ι, H i) : Prop :=
  1 < Fintype.card ι ∧ ψ ≠ 0 ∧
    ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ¬ IsBipartitionSeparable s ψ

/-- Definitional unfolding of `QuantumInformation.IsMultipartiteEntangled`. -/
theorem isMultipartiteEntangled_def (ψ : ⨂[𝕜] i : ι, H i) :
    IsMultipartiteEntangled ψ =
      (1 < Fintype.card ι ∧ ψ ≠ 0 ∧
        ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ¬ IsBipartitionSeparable s ψ) := by
  rfl

/-- Unfolding characterization of `QuantumInformation.IsMultipartiteEntangled`. -/
theorem isMultipartiteEntangled_iff (ψ : ⨂[𝕜] i : ι, H i) :
    IsMultipartiteEntangled ψ ↔
      1 < Fintype.card ι ∧ ψ ≠ 0 ∧
        ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ¬ IsBipartitionSeparable s ψ := by
  rfl

/-- A multipartite entangled state requires strictly more than one subsystem. -/
theorem IsMultipartiteEntangled.one_lt_card {ψ : ⨂[𝕜] i : ι, H i}
    (hψ : IsMultipartiteEntangled ψ) : 1 < Fintype.card ι :=
  hψ.1

/-- The index type of a multipartite entangled state is nontrivial. -/
theorem IsMultipartiteEntangled.nontrivial {ψ : ⨂[𝕜] i : ι, H i}
    (hψ : IsMultipartiteEntangled ψ) : Nontrivial ι :=
  Fintype.one_lt_card_iff_nontrivial.mp hψ.1

/-- A multipartite entangled state is nonzero. -/
theorem IsMultipartiteEntangled.ne_zero {ψ : ⨂[𝕜] i : ι, H i} (hψ : IsMultipartiteEntangled ψ) :
    ψ ≠ 0 := by
  exact hψ.2.1

/-- A multipartite entangled state is not bipartition-separable across any nonempty proper subset
`s : Finset ι`. -/
theorem IsMultipartiteEntangled.not_isBipartitionSeparable {ψ : ⨂[𝕜] i : ι, H i}
    (hψ : IsMultipartiteEntangled ψ) {s : Finset ι} (hs₁ : s.Nonempty) (hs₂ : s ≠ Finset.univ) :
    ¬ IsBipartitionSeparable s ψ := by
  exact hψ.2.2 s hs₁ hs₂

/-- When `Fintype.card ι ≤ 1`, no state `ψ : ⨂[𝕜] i : ι, H i` is multipartite entangled. -/
theorem not_isMultipartiteEntangled_of_card_le_one (hcard : Fintype.card ι ≤ 1)
    (ψ : ⨂[𝕜] i : ι, H i) : ¬ IsMultipartiteEntangled ψ :=
  fun h ↦ by have := h.one_lt_card; omega

/-- The zero state `0 : ⨂[𝕜] i : ι, H i` is not multipartite entangled. -/
@[simp]
theorem not_isMultipartiteEntangled_zero :
    ¬ IsMultipartiteEntangled (0 : ⨂[𝕜] i : ι, H i) :=
  fun h ↦ h.ne_zero rfl

/-- No multipartite entangled state can be fully separable. -/
theorem IsMultipartiteEntangled.not_isSeparable {ψ : ⨂[𝕜] i : ι, H i}
    (hψ : IsMultipartiteEntangled ψ) :
    ¬ IsSeparable ψ := by
  intro hsep
  have hnontriv : Nontrivial ι := hψ.nontrivial
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  have hs₁ : ({i₀} : Finset ι).Nonempty := Finset.singleton_nonempty i₀
  have hs₂ : ({i₀} : Finset ι) ≠ Finset.univ := by
    intro huniv
    have hmem : i₁ ∈ ({i₀} : Finset ι) := huniv ▸ Finset.mem_univ i₁
    exact hne.symm (Finset.mem_singleton.mp hmem)
  exact hψ.not_isBipartitionSeparable hs₁ hs₂ (IsBipartitionSeparable.of_isSeparable hsep)

/-- No pure tensor `⨂ₜ[𝕜] i, v i` is multipartite entangled. -/
theorem not_isMultipartiteEntangled_tprod (v : ∀ i, H i) :
    ¬ IsMultipartiteEntangled (⨂ₜ[𝕜] i, v i) :=
  fun h ↦ h.not_isSeparable (isSeparable_tprod v)

/-- For `ι = Fin 2`, multipartite entanglement of `ψ : ⨂[𝕜] i : Fin 2, H i` is equivalent to
bipartite entanglement of `PiTensorProduct.finTwoIsometry 𝕜 H ψ : H 0 ⊗[𝕜] H 1`. -/
theorem isMultipartiteEntangled_finTwo_iff {H : Fin 2 → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    (ψ : ⨂[𝕜] i : Fin 2, H i) :
    IsMultipartiteEntangled ψ ↔ IsBipartiteEntangled (PiTensorProduct.finTwoIsometry 𝕜 H ψ) := by
  have hsep0 : IsBipartitionSeparable ({0} : Finset (Fin 2)) ψ ↔
      IsBipartiteSeparable (PiTensorProduct.finTwoIsometry 𝕜 H ψ) := by
    let i₀ : ({0} : Finset (Fin 2)) := ⟨0, Finset.mem_singleton_self 0⟩
    let j₁ : {j : Fin 2 // j ∉ ({0} : Finset (Fin 2))} := ⟨1, by decide⟩
    let _ : Subsingleton ({0} : Finset (Fin 2)) :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by simp only [Finset.mem_singleton] at ha hb; subst ha hb; rfl⟩
    let _ : Subsingleton {j : Fin 2 // j ∉ ({0} : Finset (Fin 2))} :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by revert a b ha hb; decide⟩
    let Φ₀ := TensorProduct.congr
      (PiTensorProduct.subsingletonEquiv (R := 𝕜) (s := fun i : ({0} : Finset (Fin 2)) ↦ H i) i₀)
      (PiTensorProduct.subsingletonEquiv (R := 𝕜)
        (s := fun j : {j : Fin 2 // j ∉ ({0} : Finset (Fin 2))} ↦ H j) j₁)
    have hΦ₀ : Φ₀ (bipartitionEquivIsometry 𝕜 H ({0} : Finset (Fin 2)) ψ) =
        PiTensorProduct.finTwoIsometry 𝕜 H ψ := by
      have Hmap : Φ₀.toLinearMap ∘ₗ
            (bipartitionEquivIsometry 𝕜 H ({0} : Finset (Fin 2))).toLinearMap =
          (PiTensorProduct.finTwoIsometry 𝕜 H).toLinearMap := by
        refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
        simp [Φ₀, i₀, j₁]
      exact LinearMap.congr_fun Hmap ψ
    rw [isBipartitionSeparable_iff, ← hΦ₀, isBipartiteSeparable_congr_iff]
  have hsep1 : IsBipartitionSeparable ({1} : Finset (Fin 2)) ψ ↔
      IsBipartiteSeparable (PiTensorProduct.finTwoIsometry 𝕜 H ψ) := by
    let i₁ : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
    let j₀ : {j : Fin 2 // j ∉ ({1} : Finset (Fin 2))} := ⟨0, by decide⟩
    let _ : Subsingleton ({1} : Finset (Fin 2)) :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by simp only [Finset.mem_singleton] at ha hb; subst ha hb; rfl⟩
    let _ : Subsingleton {j : Fin 2 // j ∉ ({1} : Finset (Fin 2))} :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by revert a b ha hb; decide⟩
    let Φ₁ := (TensorProduct.congr
      (PiTensorProduct.subsingletonEquiv (R := 𝕜) (s := fun i : ({1} : Finset (Fin 2)) ↦ H i) i₁)
      (PiTensorProduct.subsingletonEquiv (R := 𝕜)
        (s := fun j : {j : Fin 2 // j ∉ ({1} : Finset (Fin 2))} ↦ H j) j₀)).trans
      (TensorProduct.comm 𝕜 (H 1) (H 0))
    have hΦ₁ : Φ₁ (bipartitionEquivIsometry 𝕜 H ({1} : Finset (Fin 2)) ψ) =
        PiTensorProduct.finTwoIsometry 𝕜 H ψ := by
      have Hmap : Φ₁.toLinearMap ∘ₗ
            (bipartitionEquivIsometry 𝕜 H ({1} : Finset (Fin 2))).toLinearMap =
          (PiTensorProduct.finTwoIsometry 𝕜 H).toLinearMap := by
        refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
        simp [Φ₁, i₁, j₀]
      exact LinearMap.congr_fun Hmap ψ
    rw [isBipartitionSeparable_iff, ← hΦ₁, LinearEquiv.trans_apply,
      isBipartiteSeparable_comm_iff, isBipartiteSeparable_congr_iff]
  have hne : ψ ≠ 0 ↔ PiTensorProduct.finTwoIsometry 𝕜 H ψ ≠ 0 := by
    constructor
    · intro h h0
      apply h
      apply (PiTensorProduct.finTwoIsometry 𝕜 H).injective
      rw [h0, map_zero]
    · intro h h0
      apply h
      rw [h0, map_zero]
  have hcard : 1 < Fintype.card (Fin 2) := by decide
  rw [isMultipartiteEntangled_iff, isBipartiteEntangled_iff, and_iff_right hcard, hne]
  refine and_congr Iff.rfl ⟨fun hall hsep ↦ hall {0} (Finset.singleton_nonempty 0)
    (by decide) (hsep0.mpr hsep), fun hnsep s hs₁ hs₂ ↦ ?_⟩
  have hcases : s = {0} ∨ s = {1} := by
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · exfalso; apply hs₂; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; ext i; fin_cases i <;> simp [h0, h1]
    · exfalso; obtain ⟨i, hi⟩ := hs₁; fin_cases i <;> simp_all
  rcases hcases with rfl | rfl
  · exact fun h ↦ hnsep (hsep0.mp h)
  · exact fun h ↦ hnsep (hsep1.mp h)

/-- Orthonormal rank-two Bell criterion: for any orthonormal pairs `e : Fin 2 → H₁` and
`f : Fin 2 → H₂`, the sum `e 0 ⊗ₜ[𝕜] f 0 + e 1 ⊗ₜ[𝕜] f 1` is bipartite entangled. -/
theorem isBipartiteEntangled_tmul_add_tmul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    {e : Fin 2 → H₁} {f : Fin 2 → H₂}
    (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f) :
    IsBipartiteEntangled (e 0 ⊗ₜ[𝕜] f 0 + e 1 ⊗ₜ[𝕜] f 1) := by
  have he' := orthonormal_iff_ite.mp he
  have hf' := orthonormal_iff_ite.mp hf
  have he00 : ⟪e 0, e 0⟫_𝕜 = 1 := by simpa using he' 0 0
  have he11 : ⟪e 1, e 1⟫_𝕜 = 1 := by simpa using he' 1 1
  have he01 : ⟪e 0, e 1⟫_𝕜 = 0 := by simpa using he' 0 1
  have he10 : ⟪e 1, e 0⟫_𝕜 = 0 := by simpa using he' 1 0
  have hf00 : ⟪f 0, f 0⟫_𝕜 = 1 := by simpa using hf' 0 0
  have hf11 : ⟪f 1, f 1⟫_𝕜 = 1 := by simpa using hf' 1 1
  have hf01 : ⟪f 0, f 1⟫_𝕜 = 0 := by simpa using hf' 0 1
  have hf10 : ⟪f 1, f 0⟫_𝕜 = 0 := by simpa using hf' 1 0
  refine ⟨?_, ?_⟩
  · intro h0
    have hinner : ⟪e 0 ⊗ₜ[𝕜] f 0, e 0 ⊗ₜ[𝕜] f 0 + e 1 ⊗ₜ[𝕜] f 1⟫_𝕜 = 0 := by
      rw [h0, inner_zero_right]
    simp only [inner_add_right, TensorProduct.inner_tmul, he00, hf00, he01, hf01,
      mul_one, mul_zero, add_zero] at hinner
    exact one_ne_zero hinner
  · rw [isBipartiteSeparable_iff]
    rintro ⟨x, y, hxy⟩
    have h00 := congrArg (fun z ↦ ⟪e 0 ⊗ₜ[𝕜] f 0, z⟫_𝕜) hxy
    have h11 := congrArg (fun z ↦ ⟪e 1 ⊗ₜ[𝕜] f 1, z⟫_𝕜) hxy
    have h01 := congrArg (fun z ↦ ⟪e 0 ⊗ₜ[𝕜] f 1, z⟫_𝕜) hxy
    simp only [inner_add_right, TensorProduct.inner_tmul, he00, he11, he01, he10,
      hf00, hf11, hf01, hf10, mul_one, mul_zero, add_zero, zero_add] at h00 h11 h01
    have hmul : (⟪e 0, x⟫_𝕜 * ⟪f 0, y⟫_𝕜) * (⟪e 1, x⟫_𝕜 * ⟪f 1, y⟫_𝕜) = 1 := by
      rw [h00, h11, mul_one]
    have hswap : (⟪e 0, x⟫_𝕜 * ⟪f 0, y⟫_𝕜) * (⟪e 1, x⟫_𝕜 * ⟪f 1, y⟫_𝕜) =
        (⟪e 0, x⟫_𝕜 * ⟪f 1, y⟫_𝕜) * (⟪e 1, x⟫_𝕜 * ⟪f 0, y⟫_𝕜) := by
      ring
    rw [hswap, h01, zero_mul] at hmul
    exact zero_ne_one hmul

end HilbertEntanglement

/-! ### Concrete bipartite and multipartite witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private lemma orthonormal_euclideanSpace_fin_two :
    Orthonormal ℂ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℂ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [PiLp.inner_apply]

/-- Positive non-vacuity witness for bipartite separability on
`EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_ne_zero_and_isBipartiteSeparable_euclideanSpace_fin_two :
    ∃ ψ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2),
      ψ ≠ 0 ∧ IsBipartiteSeparable ψ := by
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  refine ⟨e₀ ⊗ₜ[ℂ] e₀, ?_, isBipartiteSeparable_tmul e₀ e₀⟩
  intro h0
  have hn := congrArg norm h0
  simp [e₀] at hn

/-- Positive witness for bipartite entanglement (and negative witness for bipartite separability)
on `EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_isBipartiteEntangled_euclideanSpace_fin_two :
    ∃ ψ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2),
      IsBipartiteEntangled ψ :=
  ⟨_, isBipartiteEntangled_tmul_add_tmul
    orthonormal_euclideanSpace_fin_two orthonormal_euclideanSpace_fin_two⟩

/-- Positive witness for full separability (and negative witness for multipartite entanglement) on
`⨂[ℂ] _ : Fin 2, EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_ne_zero_and_isSeparable_pi_euclideanSpace_fin_two :
    ∃ ψ : ⨂[ℂ] _ : Fin 2, EuclideanSpace ℂ (Fin 2),
      ψ ≠ 0 ∧ IsSeparable ψ ∧ ¬ IsMultipartiteEntangled ψ := by
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  refine ⟨⨂ₜ[ℂ] _ : Fin 2, e₀, ?_, isSeparable_tprod _, not_isMultipartiteEntangled_tprod _⟩
  intro h0
  have hn := congrArg norm h0
  simp [e₀] at hn

/-- Positive witness for multipartite entanglement (and negative witness for full separability and
bipartition separability) on `⨂[ℂ] _ : Fin 2, EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_isMultipartiteEntangled_pi_euclideanSpace_fin_two :
    ∃ ψ : ⨂[ℂ] _ : Fin 2, EuclideanSpace ℂ (Fin 2),
      IsMultipartiteEntangled ψ ∧ ¬ IsSeparable ψ := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
  let ψ : ⨂[ℂ] _ : Fin 2, EuclideanSpace ℂ (Fin 2) :=
    (PiTensorProduct.finTwoIsometry ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 2))).symm
      (e 0 ⊗ₜ[ℂ] e 0 + e 1 ⊗ₜ[ℂ] e 1)
  have hent : IsMultipartiteEntangled ψ := by
    rw [isMultipartiteEntangled_finTwo_iff, LinearIsometryEquiv.apply_symm_apply]
    exact isBipartiteEntangled_tmul_add_tmul
      orthonormal_euclideanSpace_fin_two orthonormal_euclideanSpace_fin_two
  exact ⟨ψ, hent, hent.not_isSeparable⟩

/-- Negative witness on single-particle space `⨂[ℂ] _ : Fin 1, EuclideanSpace ℂ (Fin 2)`:
no state in a single-factor tensor product is multipartite entangled. -/
theorem not_isMultipartiteEntangled_fin_one
    (ψ : ⨂[ℂ] _ : Fin 1, EuclideanSpace ℂ (Fin 2)) :
    ¬ IsMultipartiteEntangled ψ :=
  not_isMultipartiteEntangled_of_card_le_one (by decide) ψ

end Witnesses

end QuantumInformation

end
