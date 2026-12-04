module

public import PaperLib.LinearAlgebra.QuantumInformation.TensorEntanglement
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Segre-Avoiding Subspaces and Entangled Orthonormal Bases

This module develops the theory of completely entangled (Segre-avoiding) linear subspaces in
bipartite and multipartite tensor spaces under standard Lean axioms:

1. **Segre cones and Segre-avoiding subspaces**:
   Defines `QuantumInformation.bipartiteSegreCone`, `QuantumInformation.IsSegreAvoiding`,
   `QuantumInformation.bipartitionSegreCone`, and
   `QuantumInformation.IsMultipartiteSegreAvoiding`, together with `_def`, `_iff`, and
   set-intersection characterizations.
2. **Orthonormal bases of entangled vectors**:
   Proves `QuantumInformation.IsSegreAvoiding.isBipartiteEntangled_of_ne_zero`,
   `QuantumInformation.IsSegreAvoiding.exists_orthonormalBasis_isBipartiteEntangled`,
   `QuantumInformation.IsMultipartiteSegreAvoiding.isMultipartiteEntangled_of_ne_zero`, and
   `QuantumInformation.IsMultipartiteSegreAvoiding`
   `.exists_orthonormalBasis_isMultipartiteEntangled`:
   every nonzero vector in a Segre-avoiding subspace is entangled, and every finite-dimensional
   Segre-avoiding subspace admits an orthonormal basis consisting exclusively of unit-norm
   entangled vectors.
3. **Explicit `(d₁ - 1)(d₂ - 1)`-dimensional anti-diagonal zero-sum Segre-avoiding subspaces**:
   Constructs `QuantumInformation.antiDiagonalSliceMap` and
   `QuantumInformation.antiDiagonalZeroSumSubspace` in `H₁ ⊗[ℂ] H₂`, proves Segre avoidance via
   polynomial multiplication in `ℂ[X]`
   (`QuantumInformation.isSegreAvoiding_antiDiagonalZeroSumSubspace`), establishes the exact
   dimension formula `(d₁ - 1) * (d₂ - 1)`
   (`QuantumInformation.finrank_antiDiagonalZeroSumSubspace`), and exhibits concrete Segre-avoiding
   subspace witnesses on two-qubit and two-qutrit complex Euclidean spaces.

## Main declarations

- `QuantumInformation.bipartiteSegreCone`, `QuantumInformation.IsSegreAvoiding`,
  `QuantumInformation.bipartitionSegreCone`,
  `QuantumInformation.IsMultipartiteSegreAvoiding`:
  bipartite and bipartition Segre cones and Segre-avoiding subspace predicates.
- `QuantumInformation.IsSegreAvoiding.exists_orthonormalBasis_isBipartiteEntangled`,
  `QuantumInformation.IsMultipartiteSegreAvoiding.exists_orthonormalBasis_isMultipartiteEntangled`:
  existence of entangled orthonormal bases in finite-dimensional Segre-avoiding subspaces.
- `QuantumInformation.antiDiagonalSliceMap`, `QuantumInformation.antiDiagonalZeroSumSubspace`,
  `QuantumInformation.isSegreAvoiding_antiDiagonalZeroSumSubspace`,
  `QuantumInformation.finrank_antiDiagonalZeroSumSubspace`,
  `QuantumInformation.exists_orthonormalBasis_antiDiagonalZeroSumSubspace`:
  explicit `(d₁ - 1)(d₂ - 1)`-dimensional Segre-avoiding subspace and its entangled orthonormal
  basis.
-/

public section

open scoped TensorProduct InnerProductSpace PiTensorProduct

namespace QuantumInformation

/-! ### Segre cones and Segre-avoiding subspaces -/

section SegreCone

variable (𝕜 H₁ H₂ : Type*) [CommSemiring 𝕜]
  [AddCommMonoid H₁] [AddCommMonoid H₂] [Module 𝕜 H₁] [Module 𝕜 H₂]

/-- The bipartite Segre cone `{ψ : H₁ ⊗[𝕜] H₂ | IsBipartiteSeparable ψ}` of decomposable tensors
in `H₁ ⊗[𝕜] H₂`. -/
def bipartiteSegreCone : Set (H₁ ⊗[𝕜] H₂) :=
  {ψ | IsBipartiteSeparable ψ}

/-- Definitional unfolding of `QuantumInformation.bipartiteSegreCone`. -/
theorem bipartiteSegreCone_def :
    bipartiteSegreCone 𝕜 H₁ H₂ = {ψ | IsBipartiteSeparable ψ} := by
  rfl

/-- Membership characterization of `QuantumInformation.bipartiteSegreCone`. -/
@[simp, grind =]
theorem mem_bipartiteSegreCone_iff (ψ : H₁ ⊗[𝕜] H₂) :
    ψ ∈ bipartiteSegreCone 𝕜 H₁ H₂ ↔ IsBipartiteSeparable ψ := by
  rfl

variable {𝕜 H₁ H₂}

/-- A `𝕜`-linear subspace `V : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)` avoids the Segre variety if its
intersection with the Segre cone is `{0}`, i.e., every separable vector in `V` is zero. -/
def IsSegreAvoiding (V : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)) : Prop :=
  ∀ ψ ∈ V, IsBipartiteSeparable ψ → ψ = 0

/-- Definitional unfolding of `QuantumInformation.IsSegreAvoiding`. -/
theorem isSegreAvoiding_def (V : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)) :
    IsSegreAvoiding V = (∀ ψ ∈ V, IsBipartiteSeparable ψ → ψ = 0) := by
  rfl

/-- Unfolding characterization of `QuantumInformation.IsSegreAvoiding`. -/
theorem isSegreAvoiding_iff (V : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)) :
    IsSegreAvoiding V ↔ ∀ ψ ∈ V, IsBipartiteSeparable ψ → ψ = 0 := by
  rfl

/-- Set-intersection characterization `V ∩ Σ(H₁, H₂) = {0}` of
`QuantumInformation.IsSegreAvoiding`. -/
theorem isSegreAvoiding_iff_inter_eq_singleton (V : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)) :
    IsSegreAvoiding V ↔ (V : Set (H₁ ⊗[𝕜] H₂)) ∩ bipartiteSegreCone 𝕜 H₁ H₂ = {0} := by
  rw [isSegreAvoiding_iff, Set.eq_singleton_iff_unique_mem]
  refine ⟨fun h ↦ ⟨⟨V.zero_mem, isBipartiteSeparable_zero⟩, fun ψ hψ ↦ h ψ hψ.1 hψ.2⟩,
    fun h ψ hψV hψsep ↦ h.2 ψ ⟨hψV, hψsep⟩⟩

/-- The trivial subspace `⊥ : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)` is Segre-avoiding. -/
@[simp]
theorem isSegreAvoiding_bot :
    IsSegreAvoiding (⊥ : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)) := by
  intro ψ hψ _
  exact (Submodule.mem_bot 𝕜).mp hψ

end SegreCone

section MultipartiteSegreCone

variable (𝕜 : Type*) {ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

/-- The `s`-bipartition Segre cone `{ψ : ⨂[𝕜] i, H i | IsBipartitionSeparable s ψ}`. -/
def bipartitionSegreCone (s : Finset ι) : Set (⨂[𝕜] i, H i) :=
  {ψ | IsBipartitionSeparable s ψ}

/-- Definitional unfolding of `QuantumInformation.bipartitionSegreCone`. -/
theorem bipartitionSegreCone_def (s : Finset ι) :
    bipartitionSegreCone 𝕜 H s = {ψ | IsBipartitionSeparable s ψ} := by
  rfl

/-- Membership characterization of `QuantumInformation.bipartitionSegreCone`. -/
@[simp, grind =]
theorem mem_bipartitionSegreCone_iff (s : Finset ι) (ψ : ⨂[𝕜] i, H i) :
    ψ ∈ bipartitionSegreCone 𝕜 H s ↔ IsBipartitionSeparable s ψ := by
  rfl

variable {𝕜 H}

/-- A `𝕜`-linear subspace `V : Submodule 𝕜 (⨂[𝕜] i, H i)` is multipartite Segre-avoiding if the
composite system has at least two subsystems (`1 < Fintype.card ι`) and `V ∩ Σ_s = {0}` for
every nonempty proper subset `s : Finset ι`. -/
def IsMultipartiteSegreAvoiding (V : Submodule 𝕜 (⨂[𝕜] i, H i)) : Prop :=
  1 < Fintype.card ι ∧
    ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∀ ψ ∈ V, IsBipartitionSeparable s ψ → ψ = 0

/-- Definitional unfolding of `QuantumInformation.IsMultipartiteSegreAvoiding`. -/
theorem isMultipartiteSegreAvoiding_def (V : Submodule 𝕜 (⨂[𝕜] i, H i)) :
    IsMultipartiteSegreAvoiding V =
      (1 < Fintype.card ι ∧
        ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
          ∀ ψ ∈ V, IsBipartitionSeparable s ψ → ψ = 0) := by
  rfl

/-- Unfolding characterization of `QuantumInformation.IsMultipartiteSegreAvoiding`. -/
theorem isMultipartiteSegreAvoiding_iff (V : Submodule 𝕜 (⨂[𝕜] i, H i)) :
    IsMultipartiteSegreAvoiding V ↔
      1 < Fintype.card ι ∧
        ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
          ∀ ψ ∈ V, IsBipartitionSeparable s ψ → ψ = 0 := by
  rfl

/-- Set-intersection characterization of `QuantumInformation.IsMultipartiteSegreAvoiding`. -/
theorem isMultipartiteSegreAvoiding_iff_inter_eq_singleton (V : Submodule 𝕜 (⨂[𝕜] i, H i)) :
    IsMultipartiteSegreAvoiding V ↔
      1 < Fintype.card ι ∧
        ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
          (V : Set (⨂[𝕜] i, H i)) ∩ bipartitionSegreCone 𝕜 H s = {0} := by
  rw [isMultipartiteSegreAvoiding_iff]
  refine and_congr Iff.rfl (forall₃_congr fun s _ _ ↦ ?_)
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨fun h ↦ ⟨⟨V.zero_mem, isBipartitionSeparable_zero s⟩, fun ψ hψ ↦ h ψ hψ.1 hψ.2⟩,
    fun h ψ hψV hψsep ↦ h.2 ψ ⟨hψV, hψsep⟩⟩

/-- A multipartite Segre-avoiding subspace requires strictly more than one subsystem. -/
theorem IsMultipartiteSegreAvoiding.one_lt_card {V : Submodule 𝕜 (⨂[𝕜] i, H i)}
    (hV : IsMultipartiteSegreAvoiding V) : 1 < Fintype.card ι :=
  hV.1

/-- The index type of a multipartite Segre-avoiding subspace is nontrivial. -/
theorem IsMultipartiteSegreAvoiding.nontrivial {V : Submodule 𝕜 (⨂[𝕜] i, H i)}
    (hV : IsMultipartiteSegreAvoiding V) : Nontrivial ι :=
  Fintype.one_lt_card_iff_nontrivial.mp hV.1

/-- When `Fintype.card ι ≤ 1`, no subspace `V : Submodule 𝕜 (⨂[𝕜] i, H i)` is multipartite
Segre-avoiding. -/
theorem not_isMultipartiteSegreAvoiding_of_card_le_one (hcard : Fintype.card ι ≤ 1)
    (V : Submodule 𝕜 (⨂[𝕜] i, H i)) : ¬ IsMultipartiteSegreAvoiding V :=
  fun h ↦ by have := h.one_lt_card; omega

/-- When `1 < Fintype.card ι`, the trivial subspace `⊥ : Submodule 𝕜 (⨂[𝕜] i, H i)` avoids all
nontrivial bipartition Segre cones. -/
theorem isMultipartiteSegreAvoiding_bot (hcard : 1 < Fintype.card ι) :
    IsMultipartiteSegreAvoiding (⊥ : Submodule 𝕜 (⨂[𝕜] i, H i)) := by
  refine ⟨hcard, fun _ _ _ ψ hψ _ ↦ ?_⟩
  exact (Submodule.mem_bot 𝕜).mp hψ

end MultipartiteSegreCone

/-! ### Entangled orthonormal bases in Segre-avoiding subspaces -/

section EntangledOrthonormalBasis

/-- Every nonzero vector in a Segre-avoiding subspace `V : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)` is
bipartite entangled. -/
theorem IsSegreAvoiding.isBipartiteEntangled_of_ne_zero {𝕜 H₁ H₂ : Type*} [CommSemiring 𝕜]
    [AddCommMonoid H₁] [AddCommMonoid H₂] [Module 𝕜 H₁] [Module 𝕜 H₂]
    {V : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)} (hV : IsSegreAvoiding V)
    {ψ : H₁ ⊗[𝕜] H₂} (hψ : ψ ∈ V) (hne : ψ ≠ 0) :
    IsBipartiteEntangled ψ := by
  exact (isBipartiteEntangled_iff ψ).mpr ⟨hne, fun hsep ↦ hne (hV ψ hψ hsep)⟩

/-- Every finite-dimensional Segre-avoiding subspace `V : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)` admits an
orthonormal basis consisting exclusively of unit-norm bipartite entangled vectors. -/
theorem IsSegreAvoiding.exists_orthonormalBasis_isBipartiteEntangled {𝕜 H₁ H₂ : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    {V : Submodule 𝕜 (H₁ ⊗[𝕜] H₂)} [FiniteDimensional 𝕜 ↥V] (hV : IsSegreAvoiding V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
      ∀ k, IsBipartiteEntangled (b k : H₁ ⊗[𝕜] H₂) := by
  refine ⟨stdOrthonormalBasis 𝕜 ↥V, fun k ↦
    hV.isBipartiteEntangled_of_ne_zero (stdOrthonormalBasis 𝕜 ↥V k).2 ?_⟩
  intro h0
  have hn := congrArg norm h0
  have hk : ‖stdOrthonormalBasis 𝕜 ↥V k‖ = 1 := (stdOrthonormalBasis 𝕜 ↥V).norm_eq_one k
  change ‖(stdOrthonormalBasis 𝕜 ↥V k : H₁ ⊗[𝕜] H₂)‖ = 1 at hk
  rw [hn, norm_zero] at hk
  exact zero_ne_one hk

/-- Every nonzero vector in a multipartite Segre-avoiding subspace `V : Submodule 𝕜 (⨂[𝕜] i, H i)`
is multipartite entangled. -/
theorem IsMultipartiteSegreAvoiding.isMultipartiteEntangled_of_ne_zero {𝕜 ι : Type*}
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    {V : Submodule 𝕜 (⨂[𝕜] i, H i)} (hV : IsMultipartiteSegreAvoiding V)
    {ψ : ⨂[𝕜] i, H i} (hψ : ψ ∈ V) (hne : ψ ≠ 0) :
    IsMultipartiteEntangled ψ := by
  exact (isMultipartiteEntangled_iff ψ).mpr
    ⟨hV.1, hne, fun s hs₁ hs₂ hsep ↦ hne (hV.2 s hs₁ hs₂ ψ hψ hsep)⟩

/-- Every finite-dimensional multipartite Segre-avoiding subspace admits an orthonormal basis
consisting exclusively of unit-norm multipartite entangled vectors. -/
theorem IsMultipartiteSegreAvoiding.exists_orthonormalBasis_isMultipartiteEntangled {𝕜 ι : Type*}
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    {V : Submodule 𝕜 (⨂[𝕜] i, H i)} [FiniteDimensional 𝕜 ↥V]
    (hV : IsMultipartiteSegreAvoiding V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
      ∀ k, IsMultipartiteEntangled (b k : ⨂[𝕜] i, H i) := by
  refine ⟨stdOrthonormalBasis 𝕜 ↥V,
    fun k ↦ hV.isMultipartiteEntangled_of_ne_zero (stdOrthonormalBasis 𝕜 ↥V k).2 ?_⟩
  intro h0
  have hn := congrArg norm h0
  have hk : ‖stdOrthonormalBasis 𝕜 ↥V k‖ = 1 := (stdOrthonormalBasis 𝕜 ↥V).norm_eq_one k
  change ‖(stdOrthonormalBasis 𝕜 ↥V k : ⨂[𝕜] i, H i)‖ = 1 at hk
  rw [hn, norm_zero] at hk
  exact zero_ne_one hk

end EntangledOrthonormalBasis

/-! ### Explicit `(d₁ - 1)(d₂ - 1)`-dimensional anti-diagonal zero-sum Segre-avoiding subspaces -/

section AntiDiagonalConstruction

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The linear map summing coordinates along anti-diagonals `r + s = c` in the product
orthonormal basis `b₁.tensorProduct b₂`. -/
noncomputable def antiDiagonalSliceMap {d₁ d₂ : ℕ}
    (b₁ : OrthonormalBasis (Fin d₁) ℂ H₁) (b₂ : OrthonormalBasis (Fin d₂) ℂ H₂) :
    (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (Fin (d₁ + d₂ - 1) → ℂ) where
  toFun ψ c :=
    ∑ p : Fin d₁ × Fin d₂,
      if p.1.1 + p.2.1 = c.1 then (b₁.tensorProduct b₂).repr ψ p else 0
  map_add' ψ₁ ψ₂ := by
    ext c
    simp only [map_add, PiLp.add_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  map_smul' a ψ := by
    ext c
    simp only [map_smul, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp

/-- Evaluation of `QuantumInformation.antiDiagonalSliceMap`. -/
@[simp, grind =]
theorem antiDiagonalSliceMap_apply {d₁ d₂ : ℕ}
    (b₁ : OrthonormalBasis (Fin d₁) ℂ H₁) (b₂ : OrthonormalBasis (Fin d₂) ℂ H₂)
    (ψ : H₁ ⊗[ℂ] H₂) (c : Fin (d₁ + d₂ - 1)) :
    antiDiagonalSliceMap b₁ b₂ ψ c =
      ∑ p : Fin d₁ × Fin d₂,
        if p.1.1 + p.2.1 = c.1 then (b₁.tensorProduct b₂).repr ψ p else 0 := by
  rfl

/-- Explicit anti-diagonal zero-sum subspace in `H₁ ⊗[ℂ] H₂`: the kernel of
`QuantumInformation.antiDiagonalSliceMap b₁ b₂`. -/
noncomputable def antiDiagonalZeroSumSubspace {d₁ d₂ : ℕ}
    (b₁ : OrthonormalBasis (Fin d₁) ℂ H₁) (b₂ : OrthonormalBasis (Fin d₂) ℂ H₂) :
    Submodule ℂ (H₁ ⊗[ℂ] H₂) :=
  LinearMap.ker (antiDiagonalSliceMap b₁ b₂)

/-- Definitional unfolding of `QuantumInformation.antiDiagonalZeroSumSubspace`. -/
theorem antiDiagonalZeroSumSubspace_def {d₁ d₂ : ℕ}
    (b₁ : OrthonormalBasis (Fin d₁) ℂ H₁) (b₂ : OrthonormalBasis (Fin d₂) ℂ H₂) :
    antiDiagonalZeroSumSubspace b₁ b₂ = LinearMap.ker (antiDiagonalSliceMap b₁ b₂) := by
  rfl

/-- Membership characterization of `QuantumInformation.antiDiagonalZeroSumSubspace`. -/
@[simp, grind =]
theorem mem_antiDiagonalZeroSumSubspace_iff {d₁ d₂ : ℕ}
    (b₁ : OrthonormalBasis (Fin d₁) ℂ H₁) (b₂ : OrthonormalBasis (Fin d₂) ℂ H₂)
    (ψ : H₁ ⊗[ℂ] H₂) :
    ψ ∈ antiDiagonalZeroSumSubspace b₁ b₂ ↔
      ∀ c : Fin (d₁ + d₂ - 1),
        (∑ p : Fin d₁ × Fin d₂,
          if p.1.1 + p.2.1 = c.1 then (b₁.tensorProduct b₂).repr ψ p else 0) = 0 := by
  rw [antiDiagonalZeroSumSubspace_def, LinearMap.mem_ker, funext_iff]
  rfl

/-- The anti-diagonal zero-sum subspace `QuantumInformation.antiDiagonalZeroSumSubspace b₁ b₂` is
Segre-avoiding for all `d₁, d₂ : ℕ`. -/
theorem isSegreAvoiding_antiDiagonalZeroSumSubspace {d₁ d₂ : ℕ}
    (b₁ : OrthonormalBasis (Fin d₁) ℂ H₁) (b₂ : OrthonormalBasis (Fin d₂) ℂ H₂) :
    IsSegreAvoiding (antiDiagonalZeroSumSubspace b₁ b₂) := by
  classical
  intro ψ hψV hψsep
  rw [mem_antiDiagonalZeroSumSubspace_iff] at hψV
  rw [isBipartiteSeparable_iff] at hψsep
  rcases hψsep with ⟨x, y, rfl⟩
  let u : Fin d₁ → ℂ := fun r ↦ b₁.repr x r
  let v : Fin d₂ → ℂ := fun s ↦ b₂.repr y s
  let P : Polynomial ℂ := ∑ r : Fin d₁, Polynomial.C (u r) * Polynomial.X ^ (r : ℕ)
  let Q : Polynomial ℂ := ∑ s : Fin d₂, Polynomial.C (v s) * Polynomial.X ^ (s : ℕ)
  have hmul : P * Q = ∑ p : Fin d₁ × Fin d₂,
      Polynomial.C (u p.1 * v p.2) * Polynomial.X ^ (p.1.1 + p.2.1) := by
    simp only [P, Q, Finset.sum_mul, Finset.mul_sum]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc, mul_left_comm (Polynomial.X ^ r.1), ← mul_assoc, ← Polynomial.C_mul, ← pow_add]
  have hPQ : P * Q = 0 := by
    ext k
    rw [Polynomial.coeff_zero, hmul, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hk : k < d₁ + d₂ - 1
    · have hslice := hψV ⟨k, hk⟩
      simpa only [OrthonormalBasis.tensorProduct_repr_tmul_apply', u, v, mul_comm, eq_comm]
        using hslice
    · refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : p.1.1 + p.2.1 ≠ k := by omega
      simp [hne.symm]
  rcases mul_eq_zero.mp hPQ with hP0 | hQ0
  · have hx0 : x = 0 := by
      apply b₁.repr.injective
      ext r
      have hc := congrArg (fun f : Polynomial ℂ ↦ f.coeff r.1) hP0
      rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Fin.val_inj] at hc
      rw [Finset.sum_ite_eq] at hc
      simpa [u] using hc
    rw [hx0, TensorProduct.zero_tmul]
  · have hy0 : y = 0 := by
      apply b₂.repr.injective
      ext s
      have hc := congrArg (fun f : Polynomial ℂ ↦ f.coeff s.1) hQ0
      rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Fin.val_inj] at hc
      rw [Finset.sum_ite_eq] at hc
      simpa [v] using hc
    rw [hy0, TensorProduct.tmul_zero]

/-- Surjectivity of `QuantumInformation.antiDiagonalSliceMap b₁ b₂` whenever `1 ≤ d₁` and `1 ≤ d₂`.
-/
theorem surjective_antiDiagonalSliceMap {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (b₁ : OrthonormalBasis (Fin d₁) ℂ H₁) (b₂ : OrthonormalBasis (Fin d₂) ℂ H₂) :
    Function.Surjective (antiDiagonalSliceMap b₁ b₂) := by
  classical
  intro w
  let r₀ : Fin (d₁ + d₂ - 1) → Fin d₁ := fun c ↦
    if h : c.1 < d₁ then ⟨c.1, h⟩ else ⟨d₁ - 1, Nat.sub_lt hd₁ zero_lt_one⟩
  let s₀ : Fin (d₁ + d₂ - 1) → Fin d₂ := fun c ↦
    if h : c.1 < d₁ then ⟨0, hd₂⟩ else ⟨c.1 - (d₁ - 1), by omega⟩
  have hrs_sum : ∀ c : Fin (d₁ + d₂ - 1), (r₀ c).1 + (s₀ c).1 = c.1 := by
    intro c
    by_cases h : c.1 < d₁
    · simp [r₀, s₀, h]
    · simp only [r₀, s₀, h, ↓reduceDIte]
      omega
  have hrs_inj : Function.Injective (fun c ↦ (r₀ c, s₀ c)) := by
    intro c₁ c₂ h
    have h1 := congrArg (fun p : Fin d₁ × Fin d₂ ↦ p.1.1 + p.2.1) h
    rw [hrs_sum c₁, hrs_sum c₂] at h1
    exact Fin.ext h1
  let B := b₁.tensorProduct b₂
  refine ⟨∑ c' : Fin (d₁ + d₂ - 1), w c' • B (r₀ c', s₀ c'), ?_⟩
  ext c
  rw [antiDiagonalSliceMap_apply]
  have hcoord : ∀ p : Fin d₁ × Fin d₂,
      B.repr (∑ c' : Fin (d₁ + d₂ - 1), w c' • B (r₀ c', s₀ c')) p =
        ∑ c' : Fin (d₁ + d₂ - 1), w c' * if (r₀ c', s₀ c') = p then 1 else 0 := by
    intro p
    rw [OrthonormalBasis.repr_apply_apply, inner_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [inner_smul_right, B.inner_eq_ite]
    by_cases h : p = (r₀ c', s₀ c')
    · subst h; simp
    · have h' : (r₀ c', s₀ c') ≠ p := Ne.symm h
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h),
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h')]
  have hterm : ∀ p : Fin d₁ × Fin d₂,
      (if p.1.1 + p.2.1 = c.1 then
          (b₁.tensorProduct b₂).repr (∑ c' : Fin (d₁ + d₂ - 1), w c' • B (r₀ c', s₀ c')) p
        else 0) =
        if p = (r₀ c, s₀ c) then w c else 0 := by
    intro p
    change (if p.1.1 + p.2.1 = c.1 then
        B.repr (∑ c' : Fin (d₁ + d₂ - 1), w c' • B (r₀ c', s₀ c')) p
      else 0) = if p = (r₀ c, s₀ c) then w c else 0
    rw [hcoord p]
    by_cases hp : p = (r₀ c, s₀ c)
    · subst hp
      simp only [hrs_sum c, ↓reduceIte]
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'
        have hne : (r₀ c', s₀ c') ≠ (r₀ c, s₀ c) := fun h ↦ hc' (hrs_inj h)
        simp [hne]
      · simp
    · simp only [hp, ↓reduceIte]
      split_ifs with hsum
      · refine Finset.sum_eq_zero fun c' _ ↦ ?_
        split_ifs with heq
        · exfalso
          apply hp
          have hc' : c' = c := Fin.ext (by rw [← hrs_sum c']; subst heq; exact hsum)
          rw [← heq, hc']
        · ring
      · rfl
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
  simp

/-- Dimension formula `Module.finrank ℂ (antiDiagonalZeroSumSubspace b₁ b₂) = (d₁ - 1) * (d₂ - 1)`
whenever `1 ≤ d₁` and `1 ≤ d₂`. -/
theorem finrank_antiDiagonalZeroSumSubspace {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (b₁ : OrthonormalBasis (Fin d₁) ℂ H₁) (b₂ : OrthonormalBasis (Fin d₂) ℂ H₂) :
    Module.finrank ℂ (antiDiagonalZeroSumSubspace b₁ b₂) = (d₁ - 1) * (d₂ - 1) := by
  have : Module.Finite ℂ H₁ := Module.Finite.of_basis b₁.toBasis
  have : Module.Finite ℂ H₂ := Module.Finite.of_basis b₂.toBasis
  have hrk := LinearMap.finrank_range_add_finrank_ker (antiDiagonalSliceMap b₁ b₂)
  have hrange : Module.finrank ℂ (LinearMap.range (antiDiagonalSliceMap b₁ b₂)) = d₁ + d₂ - 1 := by
    rw [LinearMap.range_eq_top.mpr (surjective_antiDiagonalSliceMap hd₁ hd₂ b₁ b₂), finrank_top,
      Module.finrank_pi, Fintype.card_fin]
  have htot : Module.finrank ℂ (H₁ ⊗[ℂ] H₂) = d₁ * d₂ := by
    rw [Module.finrank_eq_card_basis (b₁.tensorProduct b₂).toBasis, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  rw [← antiDiagonalZeroSumSubspace_def, hrange, htot] at hrk
  have h12 : 1 ≤ d₁ + d₂ := by omega
  zify [h12, hd₁, hd₂] at hrk ⊢
  linarith

/-- Whenever `2 ≤ d₁` and `2 ≤ d₂`, `QuantumInformation.antiDiagonalZeroSumSubspace b₁ b₂` has
positive dimension `(d₁ - 1) * (d₂ - 1)` and admits an orthonormal basis consisting exclusively of
bipartite entangled unit vectors. -/
theorem exists_orthonormalBasis_antiDiagonalZeroSumSubspace {d₁ d₂ : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (b₁ : OrthonormalBasis (Fin d₁) ℂ H₁) (b₂ : OrthonormalBasis (Fin d₂) ℂ H₂) :
    ∃ b : OrthonormalBasis (Fin ((d₁ - 1) * (d₂ - 1))) ℂ
        (antiDiagonalZeroSumSubspace b₁ b₂),
      ∀ k, IsBipartiteEntangled (b k : H₁ ⊗[ℂ] H₂) := by
  have : Module.Finite ℂ H₁ := Module.Finite.of_basis b₁.toBasis
  have : Module.Finite ℂ H₂ := Module.Finite.of_basis b₂.toBasis
  obtain ⟨b, hb⟩ :=
    (isSegreAvoiding_antiDiagonalZeroSumSubspace b₁ b₂).exists_orthonormalBasis_isBipartiteEntangled
  have hdim : Module.finrank ℂ (antiDiagonalZeroSumSubspace b₁ b₂) = (d₁ - 1) * (d₂ - 1) :=
    finrank_antiDiagonalZeroSumSubspace (by omega) (by omega) b₁ b₂
  refine ⟨b.reindex (finCongr hdim), fun k ↦ ?_⟩
  simpa using hb ((finCongr hdim).symm k)

end AntiDiagonalConstruction

/-! ### Concrete Segre-avoiding subspace witnesses on `ℂ² ⊗ ℂ²` and `ℂ³ ⊗ ℂ³` -/

section SubspaceWitnesses

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)`: the explicit
anti-diagonal zero-sum subspace has dimension `1`, is Segre-avoiding, and admits a unit-norm
bipartite entangled orthonormal basis. -/
theorem exists_segreAvoiding_subspace_fin_two :
    ∃ (V : Submodule ℂ (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))),
      IsSegreAvoiding V ∧ Module.finrank ℂ V = 1 ∧
        ∃ b : OrthonormalBasis (Fin 1) ℂ V, ∀ k,
          IsBipartiteEntangled
            (b k : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  let b2 := EuclideanSpace.basisFun (Fin 2) ℂ
  let V := antiDiagonalZeroSumSubspace b2 b2
  obtain ⟨b, hb⟩ :=
    exists_orthonormalBasis_antiDiagonalZeroSumSubspace (by decide) (by decide) b2 b2
  exact ⟨V, isSegreAvoiding_antiDiagonalZeroSumSubspace b2 b2,
    finrank_antiDiagonalZeroSumSubspace (by decide) (by decide) b2 b2, b, hb⟩

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 3) ⊗[ℂ] EuclideanSpace ℂ (Fin 3)`: the explicit
anti-diagonal zero-sum subspace has dimension `4`, is Segre-avoiding, and admits an orthonormal
basis of `4` unit-norm bipartite entangled vectors. -/
theorem exists_segreAvoiding_subspace_fin_three :
    ∃ (V : Submodule ℂ (EuclideanSpace ℂ (Fin 3) ⊗[ℂ] EuclideanSpace ℂ (Fin 3))),
      IsSegreAvoiding V ∧ Module.finrank ℂ V = 4 ∧
        ∃ b : OrthonormalBasis (Fin 4) ℂ V, ∀ k,
          IsBipartiteEntangled
            (b k : EuclideanSpace ℂ (Fin 3) ⊗[ℂ] EuclideanSpace ℂ (Fin 3)) := by
  let b3 := EuclideanSpace.basisFun (Fin 3) ℂ
  let V := antiDiagonalZeroSumSubspace b3 b3
  obtain ⟨b, hb⟩ :=
    exists_orthonormalBasis_antiDiagonalZeroSumSubspace (by decide) (by decide) b3 b3
  exact ⟨V, isSegreAvoiding_antiDiagonalZeroSumSubspace b3 b3,
    finrank_antiDiagonalZeroSumSubspace (by decide) (by decide) b3 b3, b, hb⟩

/-- Negative witness on single-particle space `⨂[ℂ] _ : Fin 1, EuclideanSpace ℂ (Fin 2)`:
the full subspace is not multipartite Segre-avoiding. -/
theorem not_isMultipartiteSegreAvoiding_top_fin_one :
    ¬ IsMultipartiteSegreAvoiding
      (⊤ : Submodule ℂ (⨂[ℂ] _ : Fin 1, EuclideanSpace ℂ (Fin 2))) :=
  not_isMultipartiteSegreAvoiding_of_card_le_one (by decide) _

end SubspaceWitnesses

end QuantumInformation

end
