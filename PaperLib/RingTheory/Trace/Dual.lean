module

public import Mathlib.RingTheory.Discriminant
public import TauCeti.RingTheory.Trace.Dual

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.RingTheory.Trace.EmbeddingsMatrix

/-!
# Trace Post-Composition Duality and Field Embeddings Matrices

Let `L / K` be a finite separable field extension and let `V` be a (not necessarily
finite-dimensional) `L`-module equipped with a compatible `K`-module structure via
`IsScalarTower K L V`. In Layer 2 (`TauCeti.RingTheory.Trace.Dual`), post-composition with the
field trace `Algebra.trace K L : L →ₗ[K] K` defines a `K`-linear equivalence
`Module.Dual.traceCompEquiv K L V : Module.Dual L V ≃ₗ[K] Module.Dual K V`. Likewise, for a
finite-dimensional commutative algebra `K` over a field `F` and an extension field `Ω / F`
admitting `[K : F]` distinct `F`-algebra homomorphisms `K →ₐ[F] Ω`, Layer 2
(`TauCeti.RingTheory.Trace.EmbeddingsMatrix`) characterizes `Ω`-linear independence of the rows of
`Algebra.embeddingsMatrix F Ω α` by `F`-linear independence of `α : ι → K`.

This module completes the functorial, annihilator, column-rank, invertibility, and trace-dual
biorthogonality theory of these two constructions:

1. **Contravariant naturality, self-specialization, tower coherence, and annihilators**:
   * Contravariant naturality of `Module.Dual.traceCompEquiv` and its inverse along any `L`-linear
     map `f : V →ₗ[L] W`, together with identification of `(traceCompEquiv K L L).symm μ 1` with
     `((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).symm μ`.
   * Coherent composition of `Module.Dual.traceCompEquiv` along any scalar tower `K → L → M` of
     finite separable field extensions acting on an `M`-module `V`.
   * Subspace annihilator invariance (`Module.Dual.mem_dualAnnihilator_traceCompEquiv_iff`), the
     induced `K`-linear equivalence `Module.Dual.traceCompAnnihilatorEquiv` between
     `U.dualAnnihilator` and `(U.restrictScalars K).dualAnnihilator`, characterization of
     `LinearMap.ker φ` as the unique largest `L`-submodule inside
     `LinearMap.ker (traceCompEquiv K L V φ)`, and strict kernel inclusion when `φ ≠ 0` and
     `2 ≤ Module.finrank K L`.
2. **Column duality, square invertibility, and trace-dual biorthogonality of embeddings matrices**:
   * Column duality (`Algebra.linearIndependent_embeddingsMatrix_col_iff`) for finite `ι`,
     identifying `Ω`-linear independence of the columns of `Algebra.embeddingsMatrix F Ω α` with
     `Submodule.span F (Set.range α) = ⊤`, together with `F`-algebra homomorphism extensionality on
     spanning families and nontrivial annihilating `Ω`-linear combinations of embeddings on proper
     `F`-subspaces.
   * Five-way equivalence (`Algebra.embeddingsMatrixReindex_det_ne_zero_tfae`) for the square
     reindexed matrix `Algebra.embeddingsMatrixReindex F Ω α e` between nonvanishing determinant,
     invertibility, `F`-linear independence, spanning, and forming an `F`-basis of `K`.
   * Trace-dual biorthogonality (`Algebra.embeddingsMatrix_mul_transpose_traceDual`,
     `Algebra.transpose_traceDual_mul_embeddingsMatrix`) over an algebraically closed extension
     field `Ω / F`, pointwise character-sum orthogonality relations, and discriminant inversion
     `Algebra.discr F b * Algebra.discr F b.traceDual = 1`.
   * Non-vacuity witness over `ℚ` (`Algebra.rat_quadratic_traceDual_and_embeddings_witness`) on the
     Gaussian rational quadratic extension `ℚ[X] / (X² + 1)`, exhibiting strict kernel inclusion for
     `traceCompEquiv`, an invertible basis embeddings matrix, a singular non-basis embeddings
     matrix, and discriminant inversion.

## Main declarations

* `Module.Dual.traceCompEquiv_comp`, `Module.Dual.traceCompEquiv_dualMap`,
  `Module.Dual.traceCompEquiv_symm_comp`, `Module.Dual.traceCompEquiv_symm_dualMap`:
  contravariant naturality of `Module.Dual.traceCompEquiv` and its inverse.
* `Module.Dual.traceCompEquiv_symm_self_apply`,
  `Module.Dual.traceForm_traceCompEquiv_symm_self_one`,
  `Module.Dual.traceCompEquiv_symm_self_one_eq_toDual_symm`: self-specialization `V = L` relating
  `(traceCompEquiv K L L).symm` to `Algebra.traceForm K L`.
* `Module.Dual.traceCompEquiv_trans`, `Module.Dual.traceCompEquiv_traceCompEquiv_apply`,
  `Module.Dual.traceCompEquiv_symm_traceCompEquiv_symm_apply`: coherence along finite separable
  field towers `K → L → M`.
* `Module.Dual.mem_dualAnnihilator_traceCompEquiv_iff`, `Module.Dual.traceCompAnnihilatorEquiv`,
  `Module.Dual.le_ker_iff_le_ker_traceCompEquiv`,
  `Module.Dual.ker_lt_ker_traceCompEquiv_of_two_le_finrank`: annihilator isomorphism and maximal
  `L`-subspace / strict kernel inclusion properties.
* `Algebra.linearIndependent_embeddingsMatrix_col_iff`, `Algebra.algHom_ext_of_span_eq_top`,
  `Algebra.exists_nontrivial_algHom_comb_eq_zero_of_ne_top`: column-rank duality for
  `Algebra.embeddingsMatrix`.
* `Algebra.embeddingsMatrixReindex_det_ne_zero_tfae`,
  `Algebra.det_embeddingsMatrixReindex_ne_zero_iff_linearIndependent`,
  `Algebra.isUnit_embeddingsMatrixReindex_iff_span_eq_top`: five-way invertibility equivalence for
  `Algebra.embeddingsMatrixReindex`.
* `Algebra.embeddingsMatrix_mul_transpose_traceDual`,
  `Algebra.transpose_traceDual_mul_embeddingsMatrix`,
  `Algebra.sum_algHom_mul_traceDual`, `Algebra.sum_traceDual_mul_algHom`,
  `Algebra.discr_mul_discr_traceDual`, `Algebra.discr_traceDual`: trace-dual biorthogonality of
  embeddings matrices and discriminant inversion.
-/

public section

open Module Matrix
open scoped Matrix

namespace Module.Dual

/-! ### Contravariant naturality and self-specialization of trace post-composition -/

section Functoriality

variable {K L V W : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]
  [AddCommMonoid V] [Module L V] [Module K V] [IsScalarTower K L V]
  [AddCommMonoid W] [Module L W] [Module K W] [IsScalarTower K L W]

/-- Pre-composing an `L`-linear form with an `L`-linear map `f : V →ₗ[L] W` intertwines
`Module.Dual.traceCompEquiv` with pre-composition by `f.restrictScalars K`. -/
theorem traceCompEquiv_comp (f : V →ₗ[L] W) (ψ : Module.Dual L W) :
    traceCompEquiv K L V (ψ ∘ₗ f) =
      traceCompEquiv K L W ψ ∘ₗ f.restrictScalars K := by
  ext v
  simp

/-- Contravariant naturality of `Module.Dual.traceCompEquiv` with respect to `LinearMap.dualMap`. -/
theorem traceCompEquiv_dualMap (f : V →ₗ[L] W) (ψ : Module.Dual L W) :
    traceCompEquiv K L V (f.dualMap ψ) =
      (f.restrictScalars K).dualMap (traceCompEquiv K L W ψ) :=
  traceCompEquiv_comp f ψ

/-- Inverse contravariant naturality of `Module.Dual.traceCompEquiv` under pre-composition by
`f.restrictScalars K`. -/
theorem traceCompEquiv_symm_comp (f : V →ₗ[L] W) (ν : Module.Dual K W) :
    (traceCompEquiv K L V).symm (ν ∘ₗ f.restrictScalars K) =
      (traceCompEquiv K L W).symm ν ∘ₗ f := by
  apply (traceCompEquiv K L V).injective
  rw [LinearEquiv.apply_symm_apply, traceCompEquiv_comp, LinearEquiv.apply_symm_apply]

/-- Inverse contravariant naturality of `Module.Dual.traceCompEquiv` in `LinearMap.dualMap` form. -/
theorem traceCompEquiv_symm_dualMap (f : V →ₗ[L] W) (ν : Module.Dual K W) :
    (traceCompEquiv K L V).symm ((f.restrictScalars K).dualMap ν) =
      f.dualMap ((traceCompEquiv K L W).symm ν) :=
  traceCompEquiv_symm_comp f ν

end Functoriality

section SelfSpecialization

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]

/-- On `V = L`, the `L`-linear functional `(traceCompEquiv K L L).symm μ` is multiplication by its
value at `1`. -/
theorem traceCompEquiv_symm_self_apply (μ : Module.Dual K L) (b : L) :
    (traceCompEquiv K L L).symm μ b = b * (traceCompEquiv K L L).symm μ 1 := by
  simpa using ((traceCompEquiv K L L).symm μ).map_smul b 1

/-- Pairing `(traceCompEquiv K L L).symm μ 1` against `b : L` under `Algebra.traceForm K L`
recovers `μ b`. -/
@[grind =]
theorem traceForm_traceCompEquiv_symm_self_one (μ : Module.Dual K L) (b : L) :
    Algebra.traceForm K L ((traceCompEquiv K L L).symm μ 1) b = μ b := by
  rw [Algebra.traceForm_apply, mul_comm, ← traceCompEquiv_symm_self_apply,
    trace_traceCompEquiv_symm_apply]

/-- Evaluating `(traceCompEquiv K L L).symm μ` at `1` agrees with the inverse of the nondegenerate
trace-form duality map `(Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)`. -/
theorem traceCompEquiv_symm_self_one_eq_toDual_symm (μ : Module.Dual K L) :
    (traceCompEquiv K L L).symm μ 1 =
      ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).symm μ := by
  apply ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).injective
  ext b
  rw [LinearEquiv.apply_symm_apply]
  exact traceForm_traceCompEquiv_symm_self_one μ b

end SelfSpecialization

/-! ### Scalar-tower coherence -/

section Tower

variable (K L M V : Type*) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [FiniteDimensional L M] [Algebra.IsSeparable L M]
  [AddCommMonoid V] [Module K V] [Module L V] [Module M V]
  [IsScalarTower K L V] [IsScalarTower L M V] [IsScalarTower K M V]

/-- Along a tower `K → L → M` of finite separable field extensions and any `M`-module `V`, the
trace post-composition equivalences `traceCompEquiv L M V` and `traceCompEquiv K L V` compose to
`traceCompEquiv K M V`. -/
theorem traceCompEquiv_trans :
    have : FiniteDimensional K M := Module.Finite.trans L M
    have := Algebra.IsSeparable.trans K L M
    ((traceCompEquiv L M V).restrictScalars K).trans (traceCompEquiv K L V) =
      traceCompEquiv K M V := by
  have : FiniteDimensional K M := Module.Finite.trans L M
  have := Algebra.IsSeparable.trans K L M
  ext χ v
  simp

variable {K L M V}

/-- Applying `traceCompEquiv K L V` after `traceCompEquiv L M V` equals `traceCompEquiv K M V`. -/
@[simp]
theorem traceCompEquiv_traceCompEquiv_apply (χ : Module.Dual M V) :
    have : FiniteDimensional K M := Module.Finite.trans L M
    have := Algebra.IsSeparable.trans K L M
    traceCompEquiv K L V (traceCompEquiv L M V χ) = traceCompEquiv K M V χ := by
  have : FiniteDimensional K M := Module.Finite.trans L M
  have := Algebra.IsSeparable.trans K L M
  simpa using LinearEquiv.congr_fun (traceCompEquiv_trans K L M V) χ

/-- Applying `(traceCompEquiv L M V).symm` after `(traceCompEquiv K L V).symm` equals
`(traceCompEquiv K M V).symm`. -/
@[simp]
theorem traceCompEquiv_symm_traceCompEquiv_symm_apply (μ : Module.Dual K V) :
    have : FiniteDimensional K M := Module.Finite.trans L M
    have := Algebra.IsSeparable.trans K L M
    (traceCompEquiv L M V).symm ((traceCompEquiv K L V).symm μ) =
      (traceCompEquiv K M V).symm μ := by
  have : FiniteDimensional K M := Module.Finite.trans L M
  have := Algebra.IsSeparable.trans K L M
  simpa using LinearEquiv.congr_fun (congrArg LinearEquiv.symm (traceCompEquiv_trans K L M V)) μ

end Tower

/-! ### Subspace annihilator invariance and maximal subspace in the trace kernel -/

section Annihilator

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [AddCommMonoid V] [Module L V] [Module K V] [IsScalarTower K L V]

/-- For an `L`-submodule `U` of `V`, `traceCompEquiv K L V φ` annihilates `U.restrictScalars K` if
and only if `φ` annihilates `U`. -/
@[grind =]
theorem mem_dualAnnihilator_traceCompEquiv_iff (U : Submodule L V) (φ : Module.Dual L V) :
    traceCompEquiv K L V φ ∈ (U.restrictScalars K).dualAnnihilator ↔
      φ ∈ U.dualAnnihilator := by
  simp only [Submodule.mem_dualAnnihilator, Submodule.restrictScalars_mem, traceCompEquiv_apply]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ by simp [h v hv]⟩
  rw [apply_eq_zero_iff_forall_trace_eq_zero (K := K)]
  intro b
  exact h (b • v) (U.smul_mem b hv)

variable (K) in
/-- `Module.Dual.traceCompEquiv` restricts for any `L`-submodule `U` of `V` to a `K`-linear
equivalence between the `L`-dual annihilator `U.dualAnnihilator` and the `K`-dual annihilator
`(U.restrictScalars K).dualAnnihilator`. -/
noncomputable def traceCompAnnihilatorEquiv (U : Submodule L V) :
    U.dualAnnihilator ≃ₗ[K] (U.restrictScalars K).dualAnnihilator where
  toFun φ := ⟨traceCompEquiv K L V φ.1, (mem_dualAnnihilator_traceCompEquiv_iff U φ.1).mpr φ.2⟩
  map_add' φ ψ := by ext; simp
  map_smul' c φ := by ext; simp
  invFun μ := ⟨(traceCompEquiv K L V).symm μ.1, by
    rw [← mem_dualAnnihilator_traceCompEquiv_iff (K := K), LinearEquiv.apply_symm_apply]
    exact μ.2⟩
  left_inv φ := by ext; simp
  right_inv μ := by ext; simp

/-- Explicit characterization of `Module.Dual.traceCompAnnihilatorEquiv` on underlying linear
forms. -/
theorem traceCompAnnihilatorEquiv_def (U : Submodule L V) (φ : U.dualAnnihilator) :
    traceCompAnnihilatorEquiv K U φ =
      ⟨traceCompEquiv K L V φ.1, (mem_dualAnnihilator_traceCompEquiv_iff U φ.1).mpr φ.2⟩ :=
  (rfl)

/-- Coercing `Module.Dual.traceCompAnnihilatorEquiv K U φ` to `Module.Dual K V` yields
`traceCompEquiv K L V φ.1`. -/
@[simp, grind =]
theorem traceCompAnnihilatorEquiv_apply_coe (U : Submodule L V) (φ : U.dualAnnihilator) :
    (traceCompAnnihilatorEquiv K U φ : Module.Dual K V) = traceCompEquiv K L V φ.1 :=
  (rfl)

/-- Coercing `(Module.Dual.traceCompAnnihilatorEquiv K U).symm μ` to `Module.Dual L V` yields
`(traceCompEquiv K L V).symm μ.1`. -/
@[simp, grind =]
theorem traceCompAnnihilatorEquiv_symm_apply_coe (U : Submodule L V)
    (μ : (U.restrictScalars K).dualAnnihilator) :
    ((traceCompAnnihilatorEquiv K U).symm μ : Module.Dual L V) =
      (traceCompEquiv K L V).symm μ.1 :=
  (rfl)

/-- Every `L`-submodule `U` of `V` contained in `LinearMap.ker (traceCompEquiv K L V φ)` is
contained in `LinearMap.ker φ`, making `LinearMap.ker φ` the unique largest `L`-submodule inside
the trace-composed kernel. -/
theorem le_ker_iff_le_ker_traceCompEquiv (U : Submodule L V) (φ : Module.Dual L V) :
    U.restrictScalars K ≤ LinearMap.ker (traceCompEquiv K L V φ) ↔
      U ≤ LinearMap.ker φ := by
  simpa only [Submodule.mem_dualAnnihilator, IsConcreteLE.le_iff, LinearMap.mem_ker] using
    mem_dualAnnihilator_traceCompEquiv_iff (K := K) U φ

/-- An `L`-linear form `φ` vanishes if and only if its trace post-composition
`traceCompEquiv K L V φ` vanishes. -/
theorem traceCompEquiv_eq_zero_iff (φ : Module.Dual L V) :
    traceCompEquiv K L V φ = 0 ↔ φ = 0 :=
  LinearEquiv.map_eq_zero_iff (traceCompEquiv K L V)

end Annihilator

section AnnihilatorGroup

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]

/-- When `φ : Module.Dual L V` is nonzero and `2 ≤ Module.finrank K L`, the `K`-restricted kernel
`(LinearMap.ker φ).restrictScalars K` is strictly contained in
`LinearMap.ker (traceCompEquiv K L V φ)`. -/
theorem ker_lt_ker_traceCompEquiv_of_two_le_finrank
    {φ : Module.Dual L V} (hφ : φ ≠ 0) (hd : 2 ≤ Module.finrank K L) :
    (LinearMap.ker φ).restrictScalars K < LinearMap.ker (traceCompEquiv K L V φ) := by
  refine lt_of_le_of_ne ((le_ker_iff_le_ker_traceCompEquiv (LinearMap.ker φ) φ).mpr le_rfl) ?_
  intro heq
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range φ)).resolve_left ?_
    rwa [LinearMap.range_eq_bot]
  have hker : LinearMap.ker (Algebra.trace K L) ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (Algebra.trace K L) := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank K L ≤ Module.finrank K K :=
      LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨v, hv⟩ := hsurj c
  have hv_ker : v ∈ LinearMap.ker (traceCompEquiv K L V φ) := by
    rw [LinearMap.mem_ker, traceCompEquiv_apply, hv]
    exact hc_mem
  rw [← heq, Submodule.restrictScalars_mem, LinearMap.mem_ker, hv] at hv_ker
  exact hc_ne hv_ker

end AnnihilatorGroup

end Module.Dual

namespace Algebra

/-! ### Column duality and square invertibility of embeddings matrices -/

section SpanExt

variable {F K Ω ι : Type*} [Field F] [CommRing K] [Algebra F K] [Field Ω] [Algebra F Ω]

/-- Two `F`-algebra homomorphisms `K →ₐ[F] Ω` agreeing on an `F`-spanning family `α : ι → K` are
equal. -/
theorem algHom_ext_of_span_eq_top {α : ι → K}
    (htop : Submodule.span F (Set.range α) = ⊤) {σ τ : K →ₐ[F] Ω}
    (h : ∀ i, σ (α i) = τ (α i)) : σ = τ := by
  suffices σ.toLinearMap = τ.toLinearMap from AlgHom.toLinearMap_injective this
  refine LinearMap.ext_on htop ?_
  rintro _ ⟨i, rfl⟩
  exact h i

end SpanExt

section EmbeddingsMatrix

variable {F K Ω ι : Type*} [Field F] [CommRing K] [Algebra F K] [Field Ω] [Algebra F Ω]
  [FiniteDimensional F K]

/-- When `K` admits `Module.finrank F K` distinct `F`-algebra homomorphisms into a field `Ω`,
every proper `F`-subspace `W ≠ ⊤` of `K` is annihilated by a nonzero `Ω`-linear combination of
`F`-algebra homomorphisms `K →ₐ[F] Ω`. -/
theorem exists_nontrivial_algHom_comb_eq_zero_of_ne_top
    (hcard : Nat.card (K →ₐ[F] Ω) = Module.finrank F K)
    {W : Submodule F K} (hW : W ≠ ⊤) :
    ∃ c : (K →ₐ[F] Ω) →₀ Ω, c ≠ 0 ∧ ∀ x ∈ W, (∑ σ ∈ c.support, c σ • σ x) = 0 := by
  classical
  have := Fintype.ofFinite (K →ₐ[F] Ω)
  have hspan : Submodule.span Ω
      (Set.range (AlgHom.toLinearMap : (K →ₐ[F] Ω) → K →ₗ[F] Ω)) = ⊤ :=
    (linearIndependent_algHom_toLinearMap F K Ω).span_eq_top_of_card_eq_finrank' <| by
      rw [Module.finrank_linearMap_self, ← hcard, Nat.card_eq_fintype_card]
  let B : Basis (K →ₐ[F] Ω) Ω (K →ₗ[F] Ω) :=
    Basis.mk (linearIndependent_algHom_toLinearMap F K Ω) hspan.ge
  obtain ⟨v, _, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hW)
  obtain ⟨ψ, hψv, hψW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let φ : K →ₗ[F] Ω := (Algebra.linearMap F Ω).comp ψ
  have hφne : φ ≠ 0 := by
    intro h0
    have hv0 : φ v = 0 := by simp [h0]
    simp [φ, hψv] at hv0
  refine ⟨B.repr φ, B.repr.map_ne_zero_iff.mpr hφne, fun x hx ↦ ?_⟩
  have hsum : (∑ σ ∈ (B.repr φ).support, B.repr φ σ • σ.toLinearMap) = φ := by
    simpa [B, Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr φ
  have hx0 : φ x = 0 := by
    have hψx : ψ x = 0 := by
      have : ψ x ∈ Submodule.map ψ W := Submodule.mem_map_of_mem hx
      rwa [hψW, Submodule.mem_bot] at this
    simp [φ, hψx]
  simpa [LinearMap.sum_apply] using
    (congrArg (fun f : K →ₗ[F] Ω ↦ f x) hsum).trans hx0

/-- Dual to `Algebra.linearIndependent_embeddingsMatrix_row_iff`: when `K` admits
`Module.finrank F K` distinct `F`-algebra homomorphisms into `Ω` and `ι` is finite, the columns of
`Algebra.embeddingsMatrix F Ω α` are `Ω`-linearly independent if and only if `α` spans `K` over
`F`. -/
theorem linearIndependent_embeddingsMatrix_col_iff [Finite ι]
    (hcard : Nat.card (K →ₐ[F] Ω) = Module.finrank F K) {α : ι → K} :
    LinearIndependent Ω (embeddingsMatrix F Ω α).col ↔
      Submodule.span F (Set.range α) = ⊤ := by
  classical
  have := Fintype.ofFinite (K →ₐ[F] Ω)
  have := Fintype.ofFinite ι
  constructor
  · intro hcol
    by_contra hne
    obtain ⟨c, hc_ne, hcW⟩ := exists_nontrivial_algHom_comb_eq_zero_of_ne_top hcard hne
    have hrel : ∑ σ : K →ₐ[F] Ω, c σ • (embeddingsMatrix F Ω α).col σ = 0 := by
      ext i
      have hi : ∑ σ ∈ c.support, c σ • σ (α i) = 0 :=
        hcW (α i) (Submodule.subset_span (Set.mem_range_self i))
      have hsupp : (∑ σ : K →ₐ[F] Ω, c σ • σ (α i)) = ∑ σ ∈ c.support, c σ • σ (α i) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_).symm
        rw [Finsupp.notMem_support_iff.mp hσ, zero_smul]
      rw [Finset.sum_apply]
      simpa only [Pi.smul_apply, Matrix.col_apply, embeddingsMatrix_apply, Pi.zero_apply] using
        hsupp.trans hi
    refine hc_ne (Finsupp.ext fun σ ↦ ?_)
    exact Fintype.linearIndependent_iff.mp hcol c hrel σ
  · intro htop
    rw [Fintype.linearIndependent_iff]
    intro c hc σ
    let φ : K →ₗ[F] Ω := ∑ τ : K →ₐ[F] Ω, c τ • τ.toLinearMap
    have hφ0 : φ = 0 := by
      refine LinearMap.ext_on htop ?_
      rintro _ ⟨i, rfl⟩
      simpa [φ, LinearMap.sum_apply, Matrix.col, embeddingsMatrix_apply] using congr_fun hc i
    exact Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap F K Ω) c hφ0 σ

/-- Five-way equivalence for the square reindexed embeddings matrix
`Algebra.embeddingsMatrixReindex F Ω α e` when `Nat.card (K →ₐ[F] Ω) = Module.finrank F K`:
nonvanishing determinant, matrix invertibility, `F`-linear independence of `α`, `F`-spanning of
`K` by `α`, and `α` forming an `F`-basis of `K` are all equivalent. -/
theorem embeddingsMatrixReindex_det_ne_zero_tfae [Fintype ι] [DecidableEq ι]
    (hcard : Nat.card (K →ₐ[F] Ω) = Module.finrank F K)
    (α : ι → K) (e : ι ≃ (K →ₐ[F] Ω)) :
    [(embeddingsMatrixReindex F Ω α e).det ≠ 0,
      IsUnit (embeddingsMatrixReindex F Ω α e),
      LinearIndependent F α,
      Submodule.span F (Set.range α) = ⊤,
      ∃ b : Basis ι F K, ⇑b = α].TFAE := by
  classical
  have := Fintype.ofEquiv ι e
  have hfin : Fintype.card ι = Module.finrank F K := by
    rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_congr e]
  tfae_have 1 ↔ 2 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  tfae_have 2 ↔ 3 := by
    rw [← Matrix.linearIndependent_row_iff_isUnit,
      ← linearIndependent_embeddingsMatrix_row_iff hcard]
    have hrow : (embeddingsMatrixReindex F Ω α e).row =
        fun i ↦ LinearEquiv.piCongrLeft' Ω (fun _ ↦ Ω) e.symm
          ((embeddingsMatrix F Ω α).row i) := by
      ext i j
      simp [embeddingsMatrixReindex, Matrix.row]
    rw [hrow]
    exact LinearMap.linearIndependent_iff
      (LinearEquiv.piCongrLeft' Ω (fun _ ↦ Ω) e.symm).toLinearMap
      (LinearEquiv.ker _)
  tfae_have 2 ↔ 4 := by
    rw [← Matrix.linearIndependent_col_iff_isUnit,
      ← linearIndependent_embeddingsMatrix_col_iff hcard]
    have hcol : (embeddingsMatrixReindex F Ω α e).col =
        fun j ↦ (embeddingsMatrix F Ω α).col (e j) := by
      ext j i
      simp [embeddingsMatrixReindex, Matrix.col]
    rw [hcol]
    exact linearIndependent_equiv e
  tfae_have 3 → 5 := fun hli ↦ by
    have hsp : Submodule.span F (Set.range α) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank' hfin
    exact ⟨Basis.mk hli hsp.ge, Basis.coe_mk hli hsp.ge⟩
  tfae_have 5 → 3 := by
    rintro ⟨b, rfl⟩
    exact b.linearIndependent
  tfae_finish

/-- The square reindexed embeddings matrix `Algebra.embeddingsMatrixReindex F Ω α e` has nonzero
determinant if and only if `α` is `F`-linearly independent. -/
theorem det_embeddingsMatrixReindex_ne_zero_iff_linearIndependent [Fintype ι] [DecidableEq ι]
    (hcard : Nat.card (K →ₐ[F] Ω) = Module.finrank F K)
    {α : ι → K} (e : ι ≃ (K →ₐ[F] Ω)) :
    (embeddingsMatrixReindex F Ω α e).det ≠ 0 ↔ LinearIndependent F α :=
  (embeddingsMatrixReindex_det_ne_zero_tfae hcard α e).out 1 3

/-- The square reindexed embeddings matrix `Algebra.embeddingsMatrixReindex F Ω α e` is invertible
if and only if `α` spans `K` over `F`. -/
theorem isUnit_embeddingsMatrixReindex_iff_span_eq_top [Fintype ι] [DecidableEq ι]
    (hcard : Nat.card (K →ₐ[F] Ω) = Module.finrank F K)
    {α : ι → K} (e : ι ≃ (K →ₐ[F] Ω)) :
    IsUnit (embeddingsMatrixReindex F Ω α e) ↔ Submodule.span F (Set.range α) = ⊤ :=
  (embeddingsMatrixReindex_det_ne_zero_tfae hcard α e).out 2 4

end EmbeddingsMatrix

/-! ### Trace-dual biorthogonality of embeddings matrices and discriminant inversion -/

section TraceDualEmbeddings

variable {F L Ω ι : Type*} [Field F] [Field L] [Algebra F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [DecidableEq ι]

/-- Over an algebraically closed field `Ω / F`, the embeddings matrix of any finite `F`-basis `b`
of a finite separable extension `L / F` is right-orthogonal to the transposed embeddings matrix of
its trace-dual basis `b.traceDual`. -/
@[simp]
theorem embeddingsMatrix_mul_transpose_traceDual [Finite ι] (b : Basis ι F L) :
    embeddingsMatrix F Ω b * (embeddingsMatrix F Ω b.traceDual)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, embeddingsMatrix_apply,
    ← map_mul, ← trace_eq_sum_embeddings, Basis.trace_mul_traceDual,
    Matrix.one_apply]
  split_ifs <;> simp

private theorem embeddingsMatrixReindex_mul_transpose_traceDual [Fintype ι]
    (b : Basis ι F L) (e : ι ≃ (L →ₐ[F] Ω)) :
    embeddingsMatrixReindex F Ω b e * (embeddingsMatrixReindex F Ω b.traceDual e)ᵀ = 1 := by
  ext i j
  have hij := congr_fun (congr_fun (embeddingsMatrix_mul_transpose_traceDual (Ω := Ω) b) i) j
  rw [Matrix.mul_apply, ← Equiv.sum_comp e] at hij
  simpa [Matrix.mul_apply, embeddingsMatrixReindex] using hij

/-- Over an algebraically closed field `Ω / F`, the transposed embeddings matrix of `b.traceDual`
is a left inverse to the embeddings matrix of `b`, yielding the dual orthogonality relation indexed
by `L →ₐ[F] Ω` (with entries `1` on the diagonal and `0` off the diagonal). -/
@[simp]
theorem transpose_traceDual_mul_embeddingsMatrix [Fintype ι] [DecidableEq (L →ₐ[F] Ω)]
    (b : Basis ι F L) :
    (embeddingsMatrix F Ω b.traceDual)ᵀ * embeddingsMatrix F Ω b = 1 := by
  have hcard : Fintype.card ι = Fintype.card (L →ₐ[F] Ω) := by
    rw [AlgHom.card F L Ω, Module.finrank_eq_card_basis b]
  let e : ι ≃ (L →ₐ[F] Ω) := Fintype.equivOfCardEq hcard
  have hmul : (embeddingsMatrixReindex F Ω b.traceDual e)ᵀ * embeddingsMatrixReindex F Ω b e = 1 :=
    mul_eq_one_comm.mp (embeddingsMatrixReindex_mul_transpose_traceDual b e)
  ext σ τ
  have hστ := congr_fun (congr_fun hmul (e.symm σ)) (e.symm τ)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, embeddingsMatrixReindex,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
    Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq] using hστ

/-- Pointwise sum over all `F`-embeddings `σ : L →ₐ[F] Ω` of `σ (b i) * σ (b.traceDual j)`. -/
theorem sum_algHom_mul_traceDual [Finite ι] (b : Basis ι F L) (i j : ι) :
    ∑ σ : L →ₐ[F] Ω, σ (b i) * σ (b.traceDual j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun (embeddingsMatrix_mul_transpose_traceDual (Ω := Ω) b) i) j

/-- Pointwise dual character orthogonality sum `∑ i, σ (b.traceDual i) * τ (b i)` for
`F`-embeddings `σ, τ : L →ₐ[F] Ω` into an algebraically closed field `Ω`. -/
theorem sum_traceDual_mul_algHom [Fintype ι] [DecidableEq (L →ₐ[F] Ω)] (b : Basis ι F L)
    (σ τ : L →ₐ[F] Ω) :
    ∑ i : ι, σ (b.traceDual i) * τ (b i) = if σ = τ then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun (transpose_traceDual_mul_embeddingsMatrix (Ω := Ω) b) σ) τ

end TraceDualEmbeddings

section DiscrTraceDual

variable {F L ι : Type*} [Field F] [Field L] [Algebra F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Fintype ι] [DecidableEq ι]

/-- The discriminant of a basis `b` of a finite separable field extension `L / F` and the
discriminant of its trace-dual basis `b.traceDual` multiply to `1`. -/
@[grind =]
theorem discr_mul_discr_traceDual (b : Basis ι F L) :
    discr F b * discr F b.traceDual = 1 := by
  classical
  let E := AlgebraicClosure F
  have hcard : Fintype.card ι = Fintype.card (L →ₐ[F] E) := by
    rw [AlgHom.card F L E, Module.finrank_eq_card_basis b]
  let e : ι ≃ (L →ₐ[F] E) := Fintype.equivOfCardEq hcard
  have hdet : (embeddingsMatrixReindex F E b e).det *
      (embeddingsMatrixReindex F E b.traceDual e).det = 1 := by
    have hmul := congrArg Matrix.det (embeddingsMatrixReindex_mul_transpose_traceDual b e)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hmul
  apply (algebraMap F E).injective
  rw [map_mul, map_one, discr_eq_det_embeddingsMatrixReindex_pow_two F E b e,
    discr_eq_det_embeddingsMatrixReindex_pow_two F E b.traceDual e, ← mul_pow, hdet, one_pow]

/-- The discriminant of the trace-dual basis `b.traceDual` is the inverse of `Algebra.discr F b`. -/
@[simp]
theorem discr_traceDual (b : Basis ι F L) :
    discr F b.traceDual = (discr F b)⁻¹ :=
  eq_inv_of_mul_eq_one_right (discr_mul_discr_traceDual b)

end DiscrTraceDual

/-! ### Domain-authentic non-vacuity witness over `ℚ` -/

section Witness

open Polynomial

/-- Non-vacuity witness over `ℚ` on the Gaussian rational extension `L = ℚ[X] / (X² + 1)` of degree
`2`, simultaneously exhibiting:
* a nonzero `L`-linear form `φ` whose `ℚ`-restricted kernel is strictly contained in
  `LinearMap.ker (Module.Dual.traceCompEquiv ℚ L L φ)`,
* an invertible reindexed embeddings matrix on a `ℚ`-basis `b : Basis (Fin 2) ℚ L` together with
  `Algebra.discr ℚ b * Algebra.discr ℚ b.traceDual = 1`, and
* a singular non-basis tuple `β : Fin 2 → L` (`![1, 2]`) whose reindexed embeddings matrix is
  non-invertible with determinant `0`. -/
theorem rat_quadratic_traceDual_and_embeddings_witness :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : Algebra.IsSeparable ℚ L)
      (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ Ω) (_ : IsAlgClosed Ω)
      (e : Fin 2 ≃ (L →ₐ[ℚ] Ω)) (b : Basis (Fin 2) ℚ L) (β : Fin 2 → L)
      (φ : Module.Dual L L),
      φ ≠ 0 ∧
      Module.finrank ℚ L = 2 ∧
      (LinearMap.ker φ).restrictScalars ℚ <
        LinearMap.ker (Module.Dual.traceCompEquiv ℚ L L φ) ∧
      IsUnit (embeddingsMatrixReindex ℚ Ω b e) ∧
      (embeddingsMatrixReindex ℚ Ω b e).det ≠ 0 ∧
      ¬ IsUnit (embeddingsMatrixReindex ℚ Ω β e) ∧
      (embeddingsMatrixReindex ℚ Ω β e).det = 0 ∧
      discr ℚ b * discr ℚ b.traceDual = 1 := by
  classical
  have hpdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hp0 : (X ^ 2 + 1 : ℚ[X]) ≠ 0 := fun h ↦ by
    have := congrArg natDegree h
    simp [hpdeg] at this
  have hp_irr : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun r hr ↦ ?_
    rw [mem_roots hp0, IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hr
    linarith [sq_nonneg r]
  let p : ℚ[X] := X ^ 2 + 1
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  let L := AdjoinRoot p
  let Ω := AlgebraicClosure ℚ
  let pb := AdjoinRoot.powerBasis hp0
  have : FiniteDimensional ℚ L := pb.finite
  have hdim : pb.dim = 2 := hpdeg
  have hfin : Module.finrank ℚ L = 2 := pb.finrank.trans hdim
  have hcard : Nat.card (L →ₐ[ℚ] Ω) = Module.finrank ℚ L := by
    rw [Nat.card_eq_fintype_card, AlgHom.card ℚ L Ω]
  let e : Fin 2 ≃ (L →ₐ[ℚ] Ω) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card ℚ L Ω, hfin])
  let b : Basis (Fin 2) ℚ L := pb.basis.reindex (finCongr hdim)
  let β : Fin 2 → L := ![1, 2]
  have hβ_not_li : ¬ LinearIndependent ℚ β := by
    intro hli
    have hrel : (2 : ℚ) • β 0 + (-1 : ℚ) • β 1 = 0 := by
      simp [β, Algebra.smul_def]
    have h0 := Fintype.linearIndependent_iff.mp hli ![2, -1]
      (by simpa [Fin.sum_univ_two] using hrel) 0
    norm_num at h0
  have hφ : (LinearMap.id : Module.Dual L L) ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (1 : L)
    simp at this
  have hb_det : (embeddingsMatrixReindex ℚ Ω b e).det ≠ 0 :=
    (det_embeddingsMatrixReindex_ne_zero_iff_linearIndependent hcard e).mpr b.linearIndependent
  have hβ_det : (embeddingsMatrixReindex ℚ Ω β e).det = 0 := by
    by_contra hne
    exact hβ_not_li ((det_embeddingsMatrixReindex_ne_zero_iff_linearIndependent hcard e).mp hne)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    Ω, inferInstance, inferInstance, inferInstance, e, b, β, LinearMap.id,
    hφ, hfin,
    Module.Dual.ker_lt_ker_traceCompEquiv_of_two_le_finrank hφ (by omega),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hb_det),
    hb_det,
    fun hu ↦ isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu) hβ_det,
    hβ_det,
    discr_mul_discr_traceDual b⟩

end Witness

end Algebra
