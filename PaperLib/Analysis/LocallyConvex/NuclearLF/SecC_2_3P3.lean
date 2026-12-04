/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P3.InductiveTensor
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P3.Monoidal
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P3.NuclearExactness
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P3.Permanence
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P3.StrictLF
public import Mathlib.Data.DFinsupp.Module

/-!
# Topological Tensor Products: Inductive Tensor Products and Nuclear Fréchet × Strict LF Exactness

This module completes Section C.2.3 (part 3/3, Subsection C.2.3.4), re-exporting the theory of
locally convex inductive tensor products (`LocallyConvex.InductiveTensorProduct` and its separated
uniform completion `LocallyConvex.CompletedInductiveTensorProduct`), Fréchet coincidence with the
projective tensor product, product and inductive-limit permanence, strict LF-space completeness and
kernel limit-subspace theory, and proving the strict LF permanence and short-exactness theorems for
completed inductive tensor products of nuclear Fréchet spaces with strict LF-spaces:

1. **Strict LF presentation of `E ⊗̂_ι F` for nuclear Fréchet `E` and strict LF
   `F = varinjlim F_k`**: each layer `E ⊗̂_ι F_k` is a Fréchet space canonically isomorphic to
   `E ⊗̂_π F_k`, each bonding map `id ⊗̂ u_k : E ⊗̂_ι F_k →L[𝕜] E ⊗̂_ι F_{k+1}` and each canonical
   inclusion `id ⊗̂ β_k : E ⊗̂_ι F_k →L[𝕜] E ⊗̂_ι F` is an injective topological homomorphism, the
   layer images cover `E ⊗̂_ι F` (`⋃_k range (id ⊗̂ β_k) = univ`), and the completed inductive
   tensor topology on `E ⊗̂_ι F` coincides with the strict locally convex inductive limit topology
   of `{E ⊗̂_ι F_k}_{k≥0}` (together with the symmetric presentation of `F ⊗̂_ι E`).
2. **Topological short exactness for a closed submodule of a nuclear Fréchet space tensored with a
   strict LF-space**: for a closed submodule `E₁ ≤ E₂` of a nuclear Fréchet space `E₂` and a strict
   LF-space `F = varinjlim F_k` of Fréchet spaces, the sequence
   `0 → E₁ ⊗̂_ι F → E₂ ⊗̂_ι F → (E₂ ⧸ E₁) ⊗̂_ι F → 0` is topologically exact (`j` is an injective
   topological homomorphism with closed range `LinearMap.range j = LinearMap.ker q`, and `q` is a
   surjective open topological quotient map), together with the symmetric left-factor sequence
   `0 → F ⊗̂_ι E₁ → F ⊗̂_ι E₂ → F ⊗̂_ι (E₂ ⧸ E₁) → 0`.
3. **Intended-domain non-vacuity**: concrete verification on the nuclear Fréchet Schwartz space
   `𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)` with the nontrivial proper closed ground-mode hyperplane
   `E₁ = ker (hermiteCoeffCLM (d + 1) 0)` and the infinite-dimensional countable strict LF sequence
   space `Π₀ n : ℕ, ℂ = varinjlim_{k} (Fin k → ℂ)`.

## Main declarations (in `LocallyConvex`)

- `CompletedInductiveTensorProduct.strictLF_right_of_nuclear_frechet`: strict LF inductive limit
  presentation, layerwise topological embeddings, and exhaustive union for `E ⊗̂_ι F_lim`.
- `CompletedInductiveTensorProduct.strictLF_left_of_nuclear_frechet`: symmetric strict LF inductive
  limit presentation for `F_lim ⊗̂_ι E`.
- `CompletedInductiveTensorProduct.exact_of_closed_submodule_nuclear_frechet_strictLF`: topological
  short exactness of `0 → E₁ ⊗̂_ι F_lim → E₂ ⊗̂_ι F_lim → (E₂ ⧸ E₁) ⊗̂_ι F_lim → 0`.
- `CompletedInductiveTensorProduct.exact_of_closed_submodule_nuclear_frechet_strictLF_left`:
  symmetric topological short exactness of
  `0 → F_lim ⊗̂_ι E₁ → F_lim ⊗̂_ι E₂ → F_lim ⊗̂_ι (E₂ ⧸ E₁) → 0`.
- `CompletedInductiveTensorProduct.schwartz_dfinsupp_exact_nonvacuity`: joint non-vacuity witness
  on `𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)` and `Π₀ _ : ℕ, ℂ`.

## Source correspondence

- Coordinated GRH prerequisite Section C.2.3 (part 3/3, Subsection C.2.3.4):
  - Inductive tensor products, Hausdorffness, and Fréchet coincidence
    (`SecC_2_3P3.InductiveTensor`).
  - Product, inductive-limit, quotient, and monoidal permanence
    (`SecC_2_3P3.Permanence`, `SecC_2_3P3.Monoidal`).
  - Strict LF completeness and kernel limit-subspace theorem (`SecC_2_3P3.StrictLF`).
  - Nuclear Fréchet × Fréchet and Nuclear Fréchet × Strict LF exactness
    (`SecC_2_3P3.NuclearExactness` and this module).
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped BigOperators ComplexOrder NNReal Pointwise SchwartzMap TensorProduct Uniformity

namespace LocallyConvex

namespace CompletedInductiveTensorProduct

section StrictLFPermanence

private def bareRealLinearMap {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A → B) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) : A →ₗ[ℝ] B :=
  { toFun := f, map_add' := hadd, map_smul' := hsmul }

private lemma continuous_final_of_idx {ι : Type*} {A : ι → Type*} {B : Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)] [∀ i, TopologicalSpace (A i)]
    [AddCommGroup B] [Module ℝ B]
    (f : ∀ i, A i →ₗ[ℝ] B) (i : ι) :
    @Continuous (A i) B _ (TauCeti.finalLocallyConvexTopology f) (fun x ↦ f i x) :=
  let _ : TopologicalSpace B := TauCeti.finalLocallyConvexTopology f
  TauCeti.FinalLocallyConvexTopology.continuous f i

private lemma continuous_final_to_final_map {ι κ : Type*} {A : ι → Type*} {C : κ → Type*}
    {B D : Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ j, AddCommGroup (C j)] [∀ j, Module ℝ (C j)] [∀ j, TopologicalSpace (C j)]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup D] [Module ℝ D]
    (f : ∀ i, A i →ₗ[ℝ] B) (h : ∀ j, C j →ₗ[ℝ] D) (g : B →ₗ[ℝ] D)
    (hg : ∀ i, @Continuous (A i) D _ (TauCeti.finalLocallyConvexTopology h)
      (fun x ↦ g (f i x))) :
    @Continuous B D (TauCeti.finalLocallyConvexTopology f)
      (TauCeti.finalLocallyConvexTopology h) (fun x ↦ g x) :=
  let _ : TopologicalSpace D := TauCeti.finalLocallyConvexTopology h
  (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp f g).mpr hg

private lemma continuous_comp_explicit {X Y Z : Type*}
    (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (tZ : TopologicalSpace Z)
    {g : Y → Z} {f : X → Y}
    (hg : @Continuous Y Z tY tZ g) (hf : @Continuous X Y tX tY f) :
    @Continuous X Z tX tZ (g ∘ f) := by
  let _ := tX; let _ := tY; let _ := tZ; exact hg.comp hf

private lemma top_le_of_left_inv {X Y : Type*}
    (tX₁ tX₂ : TopologicalSpace X) (tY : TopologicalSpace Y)
    {f : X → Y} {g : Y → X} (hinv : ∀ x, g (f x) = x)
    (hf : @Continuous X Y tX₁ tY f) (hg : @Continuous Y X tY tX₂ g) :
    tX₁ ≤ tX₂ := by
  have hid : (id : X → X) = g ∘ f := funext fun x ↦ (hinv x).symm
  have hcont : @Continuous X X tX₁ tX₂ id := by
    rw [hid]; exact continuous_comp_explicit tX₁ tY tX₂ hg hf
  exact (@continuous_id_iff_le X tX₁ tX₂).mp hcont

private lemma isInjectiveTopologicalHomomorphism_of_top_eq {R A B : Type*} [SeminormedRing R]
    [AddCommGroup A] [Module R A] [tA : TopologicalSpace A]
    [AddCommGroup B] [Module R B] {tB₁ tB₂ : TopologicalSpace B}
    (ht : tB₁ = tB₂) {f : A →ₗ[R] B}
    (hcont : @Continuous A B tA tB₂ f) (hemb : @Topology.IsEmbedding A B tA tB₂ f) :
    @Continuous A B tA tB₁ f ∧ @Topology.IsEmbedding A B tA tB₁ f := by
  subst ht; exact ⟨hcont, hemb⟩

/-- In a countable directed inductive system `(X k, u k)` whose maps `α k : X k →ₗ[𝕜] M` are
compatible with `u k`, every element of the span of `⋃ k, Set.range (α k)` already lies in a single
layer `Set.range (α k)`. -/
private lemma exists_layer_of_mem_span_directed {𝕜 : Type*} [Semiring 𝕜]
    {X : ℕ → Type*} [∀ k, AddCommMonoid (X k)] [∀ k, Module 𝕜 (X k)]
    [∀ k, TopologicalSpace (X k)]
    {M : Type*} [AddCommMonoid M] [Module 𝕜 M]
    (u : ∀ k, X k →L[𝕜] X (k + 1)) (α : ∀ k, X k →ₗ[𝕜] M)
    (hcompat : ∀ k, (α (k + 1)).comp (u k).toLinearMap = α k)
    {m : M} (hm : m ∈ Submodule.span 𝕜 (⋃ k, Set.range (α k))) :
    ∃ k w, α k w = m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨k, w, rfl⟩
    exact ⟨k, w, rfl⟩
  · exact ⟨0, 0, map_zero _⟩
  · rintro x₁ x₂ _ _ ⟨k₁, w₁, rfl⟩ ⟨k₂, w₂, rfl⟩
    refine ⟨max k₁ k₂,
      StrictLF.trans u (le_max_left k₁ k₂) w₁ + StrictLF.trans u (le_max_right k₁ k₂) w₂, ?_⟩
    rw [map_add, StrictLF.comp_trans u α hcompat, StrictLF.comp_trans u α hcompat]
  · rintro c x₁ _ ⟨k₁, w₁, rfl⟩
    exact ⟨k₁, c • w₁, map_smul (α k₁) c w₁⟩

private lemma exact_conj_of_cle_top
    {𝕜 A A' B B' C C' : Type*} [SeminormedRing 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup A'] [Module 𝕜 A'] [TopologicalSpace A']
    [AddCommGroup B] [Module 𝕜 B] [TopologicalSpace B]
    [AddCommGroup B'] [Module 𝕜 B'] [TopologicalSpace B']
    [AddCommGroup C] [Module 𝕜 C] [TopologicalSpace C]
    [AddCommGroup C'] [Module 𝕜 C'] [TopologicalSpace C']
    (e₁ : A ≃L[𝕜] A') (e₂ : B ≃L[𝕜] B') (e₃ : C ≃L[𝕜] C')
    {j : A →L[𝕜] B} {j' : A' →L[𝕜] B'} {q : B →L[𝕜] C} {q' : B' →L[𝕜] C'}
    (hj_eq : j = e₂.symm.toContinuousLinearMap.comp (j'.comp e₁.toContinuousLinearMap))
    (hq_eq : q = e₃.symm.toContinuousLinearMap.comp (q'.comp e₂.toContinuousLinearMap))
    (hj' : LinearMap.IsInjectiveTopologicalHomomorphism j'.toLinearMap)
    (hclosed' : IsClosed (Set.range j')) (hsurj' : Function.Surjective q')
    (hquot' : Topology.IsQuotientMap q') (hopen' : IsOpenMap q')
    (hexact' : LinearMap.range j'.toLinearMap = LinearMap.ker q'.toLinearMap) :
    LinearMap.IsInjectiveTopologicalHomomorphism j.toLinearMap ∧
      IsClosed (Set.range j) ∧ Function.Surjective q ∧
      Topology.IsQuotientMap q ∧ IsOpenMap q ∧
      LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hj_eq]
    exact LinearMap.IsInjectiveTopologicalHomomorphism.comp
      ⟨e₂.symm.continuous, e₂.symm.toHomeomorph.isEmbedding⟩
      (hj'.comp ⟨e₁.continuous, e₁.toHomeomorph.isEmbedding⟩)
  · have hrange : Set.range j = e₂.symm '' Set.range j' := by
      rw [hj_eq]; change Set.range (e₂.symm ∘ j' ∘ e₁) = e₂.symm '' Set.range j'
      rw [Set.range_comp, Set.range_comp, e₁.surjective.range_eq, Set.image_univ]
    exact hrange ▸ e₂.symm.toHomeomorph.isClosedMap _ hclosed'
  · rw [hq_eq]; exact e₃.symm.surjective.comp (hsurj'.comp e₂.surjective)
  · rw [hq_eq]
    exact e₃.symm.toHomeomorph.isQuotientMap.comp (hquot'.comp e₂.toHomeomorph.isQuotientMap)
  · rw [hq_eq]
    exact e₃.symm.toHomeomorph.isOpenMap.comp (hopen'.comp e₂.toHomeomorph.isOpenMap)
  · ext u; constructor
    · rintro ⟨a, rfl⟩
      rw [LinearMap.mem_ker]; change q (j a) = 0; rw [hj_eq, hq_eq]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
      rw [show q' (j' (e₁ a)) = 0 from show j' (e₁ a) ∈ LinearMap.ker q'.toLinearMap from
        hexact' ▸ ⟨e₁ a, rfl⟩, map_zero]
    · intro hu
      have hq0 : q u = 0 := hu; rw [hq_eq] at hq0
      have hq'0 : q' (e₂ u) = 0 := e₃.symm.injective (hq0.trans (map_zero e₃.symm).symm)
      obtain ⟨a', ha'⟩ : e₂ u ∈ LinearMap.range j'.toLinearMap := hexact'.symm ▸ hq'0
      refine ⟨e₁.symm a', ?_⟩
      change j (e₁.symm a') = u; rw [hj_eq]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
      exact e₂.injective (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact ha')

/-- **Strict LF permanence of `CompletedInductiveTensorProduct` (right strict LF factor)**:
let `E` be a nuclear Fréchet space and `F_lim = varinjlim F_k` a strict LF-space of Fréchet spaces
with bonding embeddings `uF k : F_k →L[𝕜] F_{k+1}` and compatible injective layer maps
`β k : F_k →ₗ[𝕜] F_lim` covering `F_lim`. Then:
1. Each bonding map `map (id 𝕜 E) (uF k)` is an injective topological homomorphism between the
   Fréchet spaces `E ⊗̂_ι F_k` and `E ⊗̂_ι F_{k+1}`.
2. The layer images cover `E ⊗̂_ι F_lim`: every `w : E ⊗̂_ι F_lim` lies in the range of
   `map (id 𝕜 E) (βL k)` for some `k : ℕ`.
3. The topology of `E ⊗̂_ι F_lim` equals the final locally convex topology generated by the maps
   `map (id 𝕜 E) (βL k)` (so `E ⊗̂_ι F_lim` is itself a strict LF-space of the Fréchet layers
   `E ⊗̂_ι F_k`).
4. Each layer map `map (id 𝕜 E) (βL k) : E ⊗̂_ι F_k →L[𝕜] E ⊗̂_ι F_lim` is an injective topological
   homomorphism. -/
theorem strictLF_right_of_nuclear_frechet
    {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [hE : IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    {F : ℕ → Type*} [∀ k, AddCommGroup (F k)] [∀ k, Module 𝕜 (F k)]
    [∀ k, Module ℝ (F k)] [∀ k, IsScalarTower ℝ 𝕜 (F k)]
    [∀ k, UniformSpace (F k)] [hF : ∀ k, IsFrechetSpace 𝕜 (F k)]
    {F_lim : Type*} [AddCommGroup F_lim] [Module 𝕜 F_lim] [Module ℝ F_lim]
    [IsScalarTower ℝ 𝕜 F_lim]
    (uF : ∀ k, F k →L[𝕜] F (k + 1)) (β : ∀ k, F k →ₗ[𝕜] F_lim)
    (hcompatF : ∀ k, (β (k + 1)).comp (uF k).toLinearMap = β k)
    (hcoverF : ∀ y : F_lim, ∃ k z, β k z = y)
    (hinjF : ∀ k, Function.Injective (β k))
    (hstrictF : ∀ k, Topology.IsInducing (uF k)) :
    have := hE.isUniformAddGroup
    have := fun k ↦ (hF k).isUniformAddGroup
    let _ : TopologicalSpace F_lim :=
      TauCeti.finalLocallyConvexTopology fun k ↦ (β k).restrictScalars ℝ
    let βL : ∀ k, F k →L[𝕜] F_lim := fun k ↦
      ⟨β k, TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (β j).restrictScalars ℝ) k⟩
    let uEF : ∀ k, CompletedInductiveTensorProduct 𝕜 E (F k) →L[𝕜]
        CompletedInductiveTensorProduct 𝕜 E (F (k + 1)) :=
      fun k ↦ map (ContinuousLinearMap.id 𝕜 E) (uF k)
    let φ : ∀ k, CompletedInductiveTensorProduct 𝕜 E (F k) →L[𝕜]
        CompletedInductiveTensorProduct 𝕜 E F_lim :=
      fun k ↦ map (ContinuousLinearMap.id 𝕜 E) (βL k)
    (∀ k, LinearMap.IsInjectiveTopologicalHomomorphism (uEF k).toLinearMap) ∧
      (∀ w : CompletedInductiveTensorProduct 𝕜 E F_lim, ∃ k z, φ k z = w) ∧
      ((inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 E F_lim)) =
        TauCeti.finalLocallyConvexTopology fun k ↦ (φ k).toLinearMap.restrictScalars ℝ) ∧
      (∀ k, LinearMap.IsInjectiveTopologicalHomomorphism (φ k).toLinearMap) := by
  have := hE.isUniformAddGroup
  have _ : ContinuousSMul 𝕜 E := PolynormableSpace.continuousSMul 𝕜 E
  have _ : LocallyConvexSpace ℝ E := hE.locallyConvexSpace
  have hF_ug : ∀ k, IsUniformAddGroup (F k) := fun k ↦ (hF k).isUniformAddGroup
  have hF_t2 : ∀ k, T2Space (F k) := fun k ↦ (hF k).t2Space
  have hF_smul : ∀ k, ContinuousSMul 𝕜 (F k) := fun k ↦ PolynormableSpace.continuousSMul 𝕜 (F k)
  have hF_lc : ∀ k, LocallyConvexSpace ℝ (F k) := fun k ↦ (hF k).locallyConvexSpace
  let tF_lim : TopologicalSpace F_lim :=
    TauCeti.finalLocallyConvexTopology fun k ↦ (β k).restrictScalars ℝ
  let _ : TopologicalSpace F_lim := tF_lim
  have _ : ContinuousSMul 𝕜 F_lim := TauCeti.FinalLocallyConvexTopology.continuousSMul β
  have _ : PolynormableSpace 𝕜 F_lim := TauCeti.FinalLocallyConvexTopology.polynormableSpace β
  let βL : ∀ k, F k →L[𝕜] F_lim := fun k ↦
    ⟨β k, TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (β j).restrictScalars ℝ) k⟩
  let uEF : ∀ k, CompletedInductiveTensorProduct 𝕜 E (F k) →L[𝕜]
      CompletedInductiveTensorProduct 𝕜 E (F (k + 1)) :=
    fun k ↦ map (ContinuousLinearMap.id 𝕜 E) (uF k)
  let φ : ∀ k, CompletedInductiveTensorProduct 𝕜 E (F k) →L[𝕜]
      CompletedInductiveTensorProduct 𝕜 E F_lim :=
    fun k ↦ map (ContinuousLinearMap.id 𝕜 E) (βL k)
  have huEF : ∀ k, LinearMap.IsInjectiveTopologicalHomomorphism (uEF k).toLinearMap := fun k ↦
    isInjectiveTopologicalHomomorphism_map_id_left_frechet
      ⟨(uF k).continuous, (hstrictF k).isEmbedding⟩
  have hEF_fr : ∀ k, IsFrechetSpace 𝕜 (CompletedInductiveTensorProduct 𝕜 E (F k)) := fun _ ↦
    IsFrechetSpace.completedInductiveTensorProduct
  have hEF_ug : ∀ k, IsUniformAddGroup (CompletedInductiveTensorProduct 𝕜 E (F k)) := fun k ↦
    (hEF_fr k).isUniformAddGroup
  have hEF_smul : ∀ k, ContinuousSMul 𝕜 (CompletedInductiveTensorProduct 𝕜 E (F k)) := fun k ↦
    PolynormableSpace.continuousSMul 𝕜 (CompletedInductiveTensorProduct 𝕜 E (F k))
  have hEF_lc : ∀ k, LocallyConvexSpace ℝ (CompletedInductiveTensorProduct 𝕜 E (F k)) := fun k ↦
    (hEF_fr k).locallyConvexSpace
  have hEF_comp : ∀ k, CompleteSpace (CompletedInductiveTensorProduct 𝕜 E (F k)) := fun k ↦
    (hEF_fr k).completeSpace
  have hφ_compat_clm : ∀ k, (φ (k + 1)).comp (uEF k) = φ k := fun k ↦ by
    dsimp only [φ, uEF]
    rw [← map_comp, ContinuousLinearMap.id_comp]
    have hβ_eq : (βL (k + 1)).comp (uF k) = βL k := by
      ext y; exact LinearMap.congr_fun (hcompatF k) y
    rw [hβ_eq]
  have hβ_hom : ∀ k, LinearMap.IsInjectiveTopologicalHomomorphism (β k) := fun k ↦
    StrictLF.isInjectiveTopologicalHomomorphism uF β hcompatF hcoverF hinjF hstrictF k
  have hφ_inj : ∀ k, Function.Injective (φ k) := fun k ↦ by
    let _ : UniformSpace F_lim := IsTopologicalAddGroup.rightUniformSpace F_lim
    have _ : IsUniformAddGroup F_lim := isUniformAddGroup_of_addCommGroup
    have hproj_hom : LinearMap.IsInjectiveTopologicalHomomorphism
        (CompletedProjectiveTensor.map (ContinuousLinearMap.id 𝕜 E) (βL k)).toLinearMap :=
      CompletedProjectiveTensor.isInjectiveTopologicalHomomorphism_map_id_left (hβ_hom k)
    intro z₁ z₂ hz
    have hproj_eq : CompletedProjectiveTensor.map (ContinuousLinearMap.id 𝕜 E) (βL k)
        (toProjectiveCLE z₁) =
        CompletedProjectiveTensor.map (ContinuousLinearMap.id 𝕜 E) (βL k)
          (toProjectiveCLE z₂) := by
      rw [toProjectiveCLE_apply, toProjectiveCLE_apply]
      change ((CompletedProjectiveTensor.map (ContinuousLinearMap.id 𝕜 E) (βL k)).comp
        toProjective) z₁ =
        ((CompletedProjectiveTensor.map (ContinuousLinearMap.id 𝕜 E) (βL k)).comp
          toProjective) z₂
      rw [← toProjective_comp_map]
      exact congr_arg toProjective hz
    exact toProjectiveCLE.injective (hproj_hom.injective hproj_eq)
  have hspanF : Submodule.span 𝕜 (⋃ k, Set.range (β k)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨k, z, rfl⟩ := hcoverF y
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, ⟨z, rfl⟩⟩)
  let M : Submodule 𝕜 (CompletedInductiveTensorProduct 𝕜 E F_lim) :=
    Submodule.span 𝕜 (⋃ k : ℕ, Set.range (φ k))
  let φM : ∀ k : ℕ, CompletedInductiveTensorProduct 𝕜 E (F k) →ₗ[𝕜] M := fun k ↦
    (φ k).toLinearMap.codRestrict M fun w ↦
      Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, ⟨w, rfl⟩⟩)
  have hφM_compat : ∀ k, (φM (k + 1)).comp (uEF k).toLinearMap = φM k := fun k ↦ by
    ext w
    change φ (k + 1) (uEF k w) = φ k w
    exact DFunLike.congr_fun (hφ_compat_clm k) w
  have hφM_cover : ∀ m : M, ∃ k z, φM k z = m := fun ⟨m, hm⟩ ↦ by
    obtain ⟨k, z, rfl⟩ := exists_layer_of_mem_span_directed uEF (fun j ↦ (φ j).toLinearMap)
      (fun j ↦ congr_arg ContinuousLinearMap.toLinearMap (hφ_compat_clm j)) hm
    exact ⟨k, z, Subtype.ext rfl⟩
  have hφM_inj : ∀ k, Function.Injective (φM k) := fun k z₁ z₂ hz ↦
    hφ_inj k (congr_arg Subtype.val hz)
  have hM_sub_eq : (inferInstance : TopologicalSpace M) =
      TauCeti.finalLocallyConvexTopology (fun k : ℕ ↦ (φM k).restrictScalars ℝ) :=
    span_range_topology_eq_finalLocallyConvexTopology_right β hspanF
  have hM_comp_fin : @CompleteSpace M
      (@IsTopologicalAddGroup.rightUniformSpace M _
        (TauCeti.finalLocallyConvexTopology fun k : ℕ ↦ (φM k).restrictScalars ℝ)
        inferInstance) :=
    StrictLF.completeSpace uEF φM hφM_compat hφM_cover hφM_inj fun k ↦
      (huEF k).isEmbedding.isInducing
  have hM_comp : CompleteSpace M := by
    have _ : IsUniformAddGroup M := M.toAddSubgroup.isUniformAddGroup
    have hcomp' : @CompleteSpace M (IsTopologicalAddGroup.rightUniformSpace M) := by
      convert hM_comp_fin using 2
    exact (IsUniformAddGroup.rightUniformSpace_eq (G := M)).symm ▸ hcomp'
  have hM_closed : IsClosed (M : Set (CompletedInductiveTensorProduct 𝕜 E F_lim)) :=
    (completeSpace_coe_iff_isComplete.mp hM_comp).isClosed
  have hM_top : M = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro u
    induction u using UniformSpace.Completion.induction_on with
    | hp => exact hM_closed
    | ih z =>
      rcases z with ⟨w⟩
      induction w with
      | tmul x y =>
        obtain ⟨k, y₀, rfl⟩ := hcoverF y
        have htmul : φ k (tmul 𝕜 E (F k) x y₀) = tmul 𝕜 E F_lim x (β k y₀) :=
          map_tmul (ContinuousLinearMap.id 𝕜 E) (βL k) x y₀
        change tmul 𝕜 E F_lim x (β k y₀) ∈ M
        rw [← htmul]
        exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, ⟨_, rfl⟩⟩)
      | add w₁ w₂ hw₁ hw₂ =>
        change ((InductiveTensorProduct.mk w₁ + InductiveTensorProduct.mk w₂ :
            InductiveTensorProduct 𝕜 E F_lim) :
          CompletedInductiveTensorProduct 𝕜 E F_lim) ∈ M
        rw [UniformSpace.Completion.coe_add]; exact M.add_mem hw₁ hw₂
  have hcoverEF : ∀ w : CompletedInductiveTensorProduct 𝕜 E F_lim, ∃ k z, φ k z = w := fun w ↦ by
    have hw : w ∈ M := by rw [hM_top]; trivial
    obtain ⟨k, z, hz⟩ := hφM_cover ⟨w, hw⟩
    exact ⟨k, z, congr_arg Subtype.val hz⟩
  have htop_eq : (inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 E F_lim)) =
      TauCeti.finalLocallyConvexTopology (fun k ↦ (φ k).toLinearMap.restrictScalars ℝ) := by
    let e : M ≃ₗ[𝕜] CompletedInductiveTensorProduct 𝕜 E F_lim := LinearEquiv.ofTop M hM_top
    have _ : ContinuousSMul 𝕜 (CompletedInductiveTensorProduct 𝕜 E F_lim) :=
      PolynormableSpace.continuousSMul 𝕜 _
    have _ : ContinuousSMul ℝ (CompletedInductiveTensorProduct 𝕜 E F_lim) :=
      IsScalarTower.continuousSMul 𝕜
    have hle₁ : TauCeti.finalLocallyConvexTopology
          (fun k : ℕ ↦ (φ k).toLinearMap.restrictScalars ℝ) ≤
        (inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 E F_lim)) :=
      (TauCeti.FinalLocallyConvexTopology.le_iff _ _).mpr fun k ↦ (φ k).continuous
    have hle₂ : (inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 E F_lim)) ≤
        TauCeti.finalLocallyConvexTopology (fun k : ℕ ↦ (φ k).toLinearMap.restrictScalars ℝ) := by
      let tAmb : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 E F_lim) := inferInstance
      let tSub : TopologicalSpace M := inferInstance
      have hcont_symm :
          @Continuous (CompletedInductiveTensorProduct 𝕜 E F_lim) M tAmb tSub e.symm := by
        have hind : @Topology.IsInducing M (CompletedInductiveTensorProduct 𝕜 E F_lim) tSub tAmb
            Subtype.val := Topology.IsInducing.subtypeVal
        rw [hind.continuous_iff]
        have hid : (Subtype.val ∘ (e.symm : CompletedInductiveTensorProduct 𝕜 E F_lim → M)) = id :=
          funext e.apply_symm_apply
        rw [hid]; exact continuous_id
      let φB : ∀ k : ℕ, CompletedInductiveTensorProduct 𝕜 E (F k) →ₗ[ℝ]
          CompletedInductiveTensorProduct 𝕜 E F_lim :=
        fun k ↦ bareRealLinearMap (fun w ↦ φ k w) (map_add (φ k))
          (map_smul ((φ k).toLinearMap.restrictScalars ℝ))
      have hφB_eq : φB = fun k : ℕ ↦ (φ k).toLinearMap.restrictScalars ℝ :=
        funext fun k ↦ LinearMap.ext fun _ ↦ rfl
      let tFinAmb : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 E F_lim) :=
        TauCeti.finalLocallyConvexTopology φB
      have hcont_e : @Continuous M (CompletedInductiveTensorProduct 𝕜 E F_lim)
          (TauCeti.finalLocallyConvexTopology fun k : ℕ ↦ (φM k).restrictScalars ℝ) tFinAmb
          (fun m ↦ (m : CompletedInductiveTensorProduct 𝕜 E F_lim)) :=
        continuous_final_to_final_map
          (fun k : ℕ ↦ (φM k).restrictScalars ℝ) φB (e.toLinearMap.restrictScalars ℝ)
          fun k ↦ continuous_final_of_idx φB k
      have hcont_e_sub : @Continuous M (CompletedInductiveTensorProduct 𝕜 E F_lim) tSub tFinAmb
          (fun m ↦ (m : CompletedInductiveTensorProduct 𝕜 E F_lim)) := by
        change @Continuous M (CompletedInductiveTensorProduct 𝕜 E F_lim)
          (inferInstance : TopologicalSpace M) tFinAmb
          (fun m ↦ (m : CompletedInductiveTensorProduct 𝕜 E F_lim))
        rw [hM_sub_eq]; exact hcont_e
      have hcont_id : @Continuous (CompletedInductiveTensorProduct 𝕜 E F_lim)
          (CompletedInductiveTensorProduct 𝕜 E F_lim) tAmb tFinAmb id := by
        rw [show (id : CompletedInductiveTensorProduct 𝕜 E F_lim → _) =
            (fun m : M ↦ (m : CompletedInductiveTensorProduct 𝕜 E F_lim)) ∘ e.symm from
          (funext e.apply_symm_apply).symm]
        exact continuous_comp_explicit tAmb tSub tFinAmb hcont_e_sub hcont_symm
      have hle_B : tAmb ≤ tFinAmb := (@continuous_id_iff_le _ tAmb tFinAmb).mp hcont_id
      simpa only [tAmb, tFinAmb, hφB_eq] using hle_B
    exact le_antisymm hle₂ hle₁
  have hφ_hom : ∀ k, LinearMap.IsInjectiveTopologicalHomomorphism (φ k).toLinearMap := fun k ↦ by
    have hhom_fin := StrictLF.isInjectiveTopologicalHomomorphism uEF
      (fun j ↦ (φ j).toLinearMap)
      (fun j ↦ congr_arg ContinuousLinearMap.toLinearMap (hφ_compat_clm j))
      hcoverEF hφ_inj (fun j ↦ (huEF j).isEmbedding.isInducing) k
    exact isInjectiveTopologicalHomomorphism_of_top_eq htop_eq hhom_fin.1 hhom_fin.2
  exact ⟨huEF, hcoverEF, htop_eq, hφ_hom⟩

/-- **Symmetric strict LF permanence of `CompletedInductiveTensorProduct` (left strict LF factor)**:
for a strict LF-space `F_lim = varinjlim F_k` of Fréchet spaces and a nuclear Fréchet space `E`,
the completed inductive tensor product `F_lim ⊗̂_ι E` is the strict locally convex inductive limit
of the Fréchet spaces `F_k ⊗̂_ι E`, with layerwise topological embeddings and exhaustive union. -/
theorem strictLF_left_of_nuclear_frechet
    {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [hE : IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    {F : ℕ → Type*} [∀ k, AddCommGroup (F k)] [∀ k, Module 𝕜 (F k)]
    [∀ k, Module ℝ (F k)] [∀ k, IsScalarTower ℝ 𝕜 (F k)]
    [∀ k, UniformSpace (F k)] [hF : ∀ k, IsFrechetSpace 𝕜 (F k)]
    {F_lim : Type*} [AddCommGroup F_lim] [Module 𝕜 F_lim] [Module ℝ F_lim]
    [IsScalarTower ℝ 𝕜 F_lim]
    (uF : ∀ k, F k →L[𝕜] F (k + 1)) (β : ∀ k, F k →ₗ[𝕜] F_lim)
    (hcompatF : ∀ k, (β (k + 1)).comp (uF k).toLinearMap = β k)
    (hcoverF : ∀ y : F_lim, ∃ k z, β k z = y)
    (hinjF : ∀ k, Function.Injective (β k))
    (hstrictF : ∀ k, Topology.IsInducing (uF k)) :
    have := hE.isUniformAddGroup
    have := fun k ↦ (hF k).isUniformAddGroup
    let _ : TopologicalSpace F_lim :=
      TauCeti.finalLocallyConvexTopology fun k ↦ (β k).restrictScalars ℝ
    let βL : ∀ k, F k →L[𝕜] F_lim := fun k ↦
      ⟨β k, TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (β j).restrictScalars ℝ) k⟩
    let uFE : ∀ k, CompletedInductiveTensorProduct 𝕜 (F k) E →L[𝕜]
        CompletedInductiveTensorProduct 𝕜 (F (k + 1)) E :=
      fun k ↦ map (uF k) (ContinuousLinearMap.id 𝕜 E)
    let ψ : ∀ k, CompletedInductiveTensorProduct 𝕜 (F k) E →L[𝕜]
        CompletedInductiveTensorProduct 𝕜 F_lim E :=
      fun k ↦ map (βL k) (ContinuousLinearMap.id 𝕜 E)
    (∀ k, LinearMap.IsInjectiveTopologicalHomomorphism (uFE k).toLinearMap) ∧
      (∀ w : CompletedInductiveTensorProduct 𝕜 F_lim E, ∃ k z, ψ k z = w) ∧
      ((inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 F_lim E)) =
        TauCeti.finalLocallyConvexTopology fun k ↦ (ψ k).toLinearMap.restrictScalars ℝ) ∧
      (∀ k, LinearMap.IsInjectiveTopologicalHomomorphism (ψ k).toLinearMap) := by
  have := hE.isUniformAddGroup
  have _ : ContinuousSMul 𝕜 E := PolynormableSpace.continuousSMul 𝕜 E
  have hF_ug : ∀ k, IsUniformAddGroup (F k) := fun k ↦ (hF k).isUniformAddGroup
  have hF_smul : ∀ k, ContinuousSMul 𝕜 (F k) := fun k ↦ PolynormableSpace.continuousSMul 𝕜 (F k)
  let _ : TopologicalSpace F_lim :=
    TauCeti.finalLocallyConvexTopology fun k ↦ (β k).restrictScalars ℝ
  have _ : ContinuousSMul 𝕜 F_lim := TauCeti.FinalLocallyConvexTopology.continuousSMul β
  let βL : ∀ k, F k →L[𝕜] F_lim := fun k ↦
    ⟨β k, TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (β j).restrictScalars ℝ) k⟩
  let uEF : ∀ k, CompletedInductiveTensorProduct 𝕜 E (F k) →L[𝕜]
      CompletedInductiveTensorProduct 𝕜 E (F (k + 1)) :=
    fun k ↦ map (ContinuousLinearMap.id 𝕜 E) (uF k)
  let φ : ∀ k, CompletedInductiveTensorProduct 𝕜 E (F k) →L[𝕜]
      CompletedInductiveTensorProduct 𝕜 E F_lim :=
    fun k ↦ map (ContinuousLinearMap.id 𝕜 E) (βL k)
  let uFE : ∀ k, CompletedInductiveTensorProduct 𝕜 (F k) E →L[𝕜]
      CompletedInductiveTensorProduct 𝕜 (F (k + 1)) E :=
    fun k ↦ map (uF k) (ContinuousLinearMap.id 𝕜 E)
  let ψ : ∀ k, CompletedInductiveTensorProduct 𝕜 (F k) E →L[𝕜]
      CompletedInductiveTensorProduct 𝕜 F_lim E :=
    fun k ↦ map (βL k) (ContinuousLinearMap.id 𝕜 E)
  obtain ⟨huEF, hcoverEF, htopEF, hφ_hom⟩ :=
    strictLF_right_of_nuclear_frechet uF β hcompatF hcoverF hinjF hstrictF (E := E)
  have huFE : ∀ k, LinearMap.IsInjectiveTopologicalHomomorphism (uFE k).toLinearMap := fun k ↦ by
    have heq : uFE k = (commCLE 𝕜 E (F (k + 1))).toContinuousLinearMap.comp
        ((uEF k).comp (commCLE 𝕜 (F k) E).toContinuousLinearMap) :=
      continuousLinearMap_ext fun _ _ ↦ by
        simp only [uFE, uEF, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          map_tmul, commCLE_tmul, ContinuousLinearMap.id_apply]
    rw [heq]
    exact LinearMap.IsInjectiveTopologicalHomomorphism.comp
      ⟨(commCLE 𝕜 E (F (k + 1))).continuous, (commCLE 𝕜 E (F (k + 1))).toHomeomorph.isEmbedding⟩
      ((huEF k).comp ⟨(commCLE 𝕜 (F k) E).continuous, (commCLE 𝕜 (F k) E).toHomeomorph.isEmbedding⟩)
  have hψ_eq : ∀ k, ψ k = (commCLE 𝕜 E F_lim).toContinuousLinearMap.comp
      ((φ k).comp (commCLE 𝕜 (F k) E).toContinuousLinearMap) := fun k ↦
    continuousLinearMap_ext fun _ _ ↦ by
      simp only [ψ, φ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        map_tmul, commCLE_tmul, ContinuousLinearMap.id_apply]
  have hcoverFE : ∀ w : CompletedInductiveTensorProduct 𝕜 F_lim E, ∃ k z, ψ k z = w := fun w ↦ by
    obtain ⟨k, z₀, hz₀⟩ := hcoverEF (commCLE 𝕜 F_lim E w)
    refine ⟨k, commCLE 𝕜 E (F k) z₀, ?_⟩
    rw [hψ_eq k]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have h1 : commCLE 𝕜 (F k) E (commCLE 𝕜 E (F k) z₀) = z₀ := by
      rw [← commCLE_symm_eq]; exact (commCLE 𝕜 E (F k)).symm_apply_apply z₀
    rw [h1, hz₀, ← commCLE_symm_eq]
    exact (commCLE 𝕜 F_lim E).symm_apply_apply w
  have hψ_hom : ∀ k, LinearMap.IsInjectiveTopologicalHomomorphism (ψ k).toLinearMap := fun k ↦ by
    rw [hψ_eq k]
    exact LinearMap.IsInjectiveTopologicalHomomorphism.comp
      ⟨(commCLE 𝕜 E F_lim).continuous, (commCLE 𝕜 E F_lim).toHomeomorph.isEmbedding⟩
      ((hφ_hom k).comp
        ⟨(commCLE 𝕜 (F k) E).continuous, (commCLE 𝕜 (F k) E).toHomeomorph.isEmbedding⟩)
  have htopFE : (inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 F_lim E)) =
      TauCeti.finalLocallyConvexTopology fun k ↦ (ψ k).toLinearMap.restrictScalars ℝ := by
    have _ : ContinuousSMul 𝕜 (CompletedInductiveTensorProduct 𝕜 F_lim E) :=
      PolynormableSpace.continuousSMul 𝕜 _
    have _ : ContinuousSMul ℝ (CompletedInductiveTensorProduct 𝕜 F_lim E) :=
      IsScalarTower.continuousSMul 𝕜
    refine le_antisymm ?_
      ((TauCeti.FinalLocallyConvexTopology.le_iff _ _).mpr fun k ↦ (ψ k).continuous)
    let ψB : ∀ k : ℕ, CompletedInductiveTensorProduct 𝕜 (F k) E →ₗ[ℝ]
        CompletedInductiveTensorProduct 𝕜 F_lim E :=
      fun k ↦ bareRealLinearMap (fun w ↦ ψ k w) (map_add (ψ k))
        (map_smul ((ψ k).toLinearMap.restrictScalars ℝ))
    have hψB_eq : ψB = fun k : ℕ ↦ (ψ k).toLinearMap.restrictScalars ℝ :=
      funext fun k ↦ LinearMap.ext fun _ ↦ rfl
    let φR : ∀ k : ℕ, CompletedInductiveTensorProduct 𝕜 E (F k) →ₗ[ℝ]
        CompletedInductiveTensorProduct 𝕜 E F_lim :=
      fun k ↦ (φ k).toLinearMap.restrictScalars ℝ
    obtain ⟨cEF_fn, hcEF_eq, hcont_c⟩ : ∃ cEF_fn : CompletedInductiveTensorProduct 𝕜 E F_lim →
        CompletedInductiveTensorProduct 𝕜 F_lim E,
        (∀ u, cEF_fn u = commCLE 𝕜 E F_lim u) ∧
          @Continuous (CompletedInductiveTensorProduct 𝕜 E F_lim)
            (CompletedInductiveTensorProduct 𝕜 F_lim E) (TauCeti.finalLocallyConvexTopology φR)
            (TauCeti.finalLocallyConvexTopology ψB) cEF_fn := by
      let cEF_B : CompletedInductiveTensorProduct 𝕜 E F_lim →ₗ[ℝ]
          CompletedInductiveTensorProduct 𝕜 F_lim E :=
        bareRealLinearMap (fun u ↦ commCLE 𝕜 E F_lim u) (map_add (commCLE 𝕜 E F_lim))
          (map_smul ((commCLE 𝕜 E F_lim).toLinearMap.restrictScalars ℝ))
      refine ⟨fun u ↦ cEF_B u, fun _ ↦ rfl, continuous_final_to_final_map φR ψB cEF_B fun k ↦ ?_⟩
      have heq : (fun z ↦ cEF_B (φR k z)) =
          (fun z' ↦ ψB k z') ∘ (fun z ↦ commCLE 𝕜 E (F k) z) := funext fun z ↦
        DFunLike.congr_fun (commCLE_comp_map (ContinuousLinearMap.id 𝕜 E) (βL k)) z
      change @Continuous _ _ _ (TauCeti.finalLocallyConvexTopology ψB) (fun z ↦ cEF_B (φR k z))
      rw [heq]
      exact continuous_comp_explicit _ _ (TauCeti.finalLocallyConvexTopology ψB)
        (continuous_final_of_idx ψB k) (commCLE 𝕜 E (F k)).continuous
    have hcont_c_amb : @Continuous (CompletedInductiveTensorProduct 𝕜 E F_lim)
        (CompletedInductiveTensorProduct 𝕜 F_lim E) inferInstance
        (TauCeti.finalLocallyConvexTopology ψB) cEF_fn := by
      rw [htopEF]; exact hcont_c
    have hle_B : (inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 F_lim E)) ≤
        TauCeti.finalLocallyConvexTopology ψB :=
      top_le_of_left_inv inferInstance (TauCeti.finalLocallyConvexTopology ψB) inferInstance
        (f := fun w ↦ commCLE 𝕜 F_lim E w) (g := cEF_fn)
        (fun w ↦ by
          rw [hcEF_eq, ← commCLE_symm_eq]
          exact (commCLE 𝕜 F_lim E).symm_apply_apply w)
        (commCLE 𝕜 F_lim E).continuous hcont_c_amb
    simpa only [hψB_eq] using hle_B
  exact ⟨huFE, hcoverFE, htopFE, hψ_hom⟩

end StrictLFPermanence

section NuclearFrechetStrictLFExactness

private lemma isInjectiveTopologicalHomomorphism_of_top_eq₂ {R A B : Type*} [SeminormedRing R]
    [AddCommGroup A] [Module R A] {tA₁ tA₂ : TopologicalSpace A}
    [AddCommGroup B] [Module R B] {tB₁ tB₂ : TopologicalSpace B}
    (htA : tA₁ = tA₂) (htB : tB₁ = tB₂) {f : A →ₗ[R] B}
    (hcont : @Continuous A B tA₂ tB₂ f) (hemb : @Topology.IsEmbedding A B tA₂ tB₂ f) :
    @Continuous A B tA₁ tB₁ f ∧ @Topology.IsEmbedding A B tA₁ tB₁ f := by
  subst htA; subst htB; exact ⟨hcont, hemb⟩

/-- **Short exactness of `CompletedInductiveTensorProduct` for a closed submodule of a nuclear
Fréchet space and a strict LF-space**:
let `E₁ ≤ E₂` be a closed submodule of a nuclear Fréchet space `E₂`, and let
`F_lim = varinjlim F_k` be a strict LF-space of Fréchet spaces. Then the sequence
`0 → E₁ ⊗̂_ι F_lim → E₂ ⊗̂_ι F_lim → (E₂ ⧸ E₁) ⊗̂_ι F_lim → 0` is topologically exact:
- `j := map E₁.subtypeL (id 𝕜 F_lim)` is an injective topological homomorphism with closed range,
- `q := map ⟨E₁.mkQ, E₁.continuous_mkQ⟩ (id 𝕜 F_lim)` is a surjective open topological quotient map,
- `LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap`. -/
theorem exact_of_closed_submodule_nuclear_frechet_strictLF
    {𝕜 E₂ : Type*} [RCLike 𝕜]
    [AddCommGroup E₂] [Module 𝕜 E₂] [Module ℝ E₂] [IsScalarTower ℝ 𝕜 E₂]
    [UniformSpace E₂] [hE₂ : IsFrechetSpace 𝕜 E₂] [IsNuclearSpace 𝕜 E₂]
    {F : ℕ → Type*} [∀ k, AddCommGroup (F k)] [∀ k, Module 𝕜 (F k)]
    [∀ k, Module ℝ (F k)] [∀ k, IsScalarTower ℝ 𝕜 (F k)]
    [∀ k, UniformSpace (F k)] [hF : ∀ k, IsFrechetSpace 𝕜 (F k)]
    {F_lim : Type*} [AddCommGroup F_lim] [Module 𝕜 F_lim] [Module ℝ F_lim]
    [IsScalarTower ℝ 𝕜 F_lim]
    (E₁ : Submodule 𝕜 E₂) (hE₁ : IsClosed (E₁ : Set E₂))
    (uF : ∀ k, F k →L[𝕜] F (k + 1)) (β : ∀ k, F k →ₗ[𝕜] F_lim)
    (hcompatF : ∀ k, (β (k + 1)).comp (uF k).toLinearMap = β k)
    (hcoverF : ∀ y : F_lim, ∃ k z, β k z = y)
    (hinjF : ∀ k, Function.Injective (β k))
    (hstrictF : ∀ k, Topology.IsInducing (uF k)) :
    have := hE₂.isUniformAddGroup
    let _ : TopologicalSpace F_lim :=
      TauCeti.finalLocallyConvexTopology fun k ↦ (β k).restrictScalars ℝ
    let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
    let j := map E₁.subtypeL (ContinuousLinearMap.id 𝕜 F_lim)
    let q := map qE (ContinuousLinearMap.id 𝕜 F_lim)
    LinearMap.IsInjectiveTopologicalHomomorphism j.toLinearMap ∧
      IsClosed (Set.range j) ∧ Function.Surjective q ∧
      Topology.IsQuotientMap q ∧ IsOpenMap q ∧
      LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
  have := hE₂.isUniformAddGroup
  have _ : ContinuousSMul 𝕜 E₂ := PolynormableSpace.continuousSMul 𝕜 E₂
  have _ : ContinuousSMul ℝ E₂ := IsScalarTower.continuousSMul 𝕜
  have hF_ug : ∀ k, IsUniformAddGroup (F k) := fun k ↦ (hF k).isUniformAddGroup
  have hF_smul : ∀ k, ContinuousSMul 𝕜 (F k) := fun k ↦ PolynormableSpace.continuousSMul 𝕜 (F k)
  have _ : IsFrechetSpace 𝕜 E₁ := hE₂.submodule_of_isClosed hE₁
  have _ : IsNuclearSpace 𝕜 E₁ := IsNuclearSpace.submodule E₁
  let _ : Module ℝ E₁ := Submodule.module' E₁
  have _ : IsScalarTower ℝ 𝕜 E₁ := Submodule.isScalarTower E₁
  let _ : UniformSpace (E₂ ⧸ E₁) := IsTopologicalAddGroup.rightUniformSpace (E₂ ⧸ E₁)
  have _ : IsUniformAddGroup (E₂ ⧸ E₁) := isUniformAddGroup_of_addCommGroup
  have _ : IsFrechetSpace 𝕜 (E₂ ⧸ E₁) := IsFrechetSpace.quotient E₁ hE₁
  have _ : IsNuclearSpace 𝕜 (E₂ ⧸ E₁) := IsNuclearSpace.quotient E₁
  have _ : IsScalarTower ℝ 𝕜 (E₂ ⧸ E₁) :=
    ⟨fun r c x ↦ Quotient.inductionOn' x fun y ↦ congr_arg E₁.mkQ (smul_assoc r c y)⟩
  let _ : TopologicalSpace F_lim :=
    TauCeti.finalLocallyConvexTopology fun k ↦ (β k).restrictScalars ℝ
  have _ : ContinuousSMul 𝕜 F_lim := TauCeti.FinalLocallyConvexTopology.continuousSMul β
  let βL : ∀ k, F k →L[𝕜] F_lim := fun k ↦
    ⟨β k, TauCeti.FinalLocallyConvexTopology.continuous (fun i ↦ (β i).restrictScalars ℝ) k⟩
  let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
  let j := map E₁.subtypeL (ContinuousLinearMap.id 𝕜 F_lim)
  let q := map qE (ContinuousLinearMap.id 𝕜 F_lim)
  -- Strict LF presentations of all three completed inductive tensor spaces:
  obtain ⟨huW, hcoverW, htopW, hαW_hom⟩ :=
    strictLF_right_of_nuclear_frechet (E := E₁) uF β hcompatF hcoverF hinjF hstrictF
  obtain ⟨huX, hcoverX, htopX, hαX_hom⟩ :=
    strictLF_right_of_nuclear_frechet (E := E₂) uF β hcompatF hcoverF hinjF hstrictF
  obtain ⟨huY, hcoverY, htopY, hαY_hom⟩ :=
    strictLF_right_of_nuclear_frechet (E := E₂ ⧸ E₁) uF β hcompatF hcoverF hinjF hstrictF
  let W : ℕ → Type _ := fun k ↦ CompletedInductiveTensorProduct 𝕜 E₁ (F k)
  let X : ℕ → Type _ := fun k ↦ CompletedInductiveTensorProduct 𝕜 E₂ (F k)
  let Y : ℕ → Type _ := fun k ↦ CompletedInductiveTensorProduct 𝕜 (E₂ ⧸ E₁) (F k)
  have _ : ∀ k, IsFrechetSpace 𝕜 (W k) := fun _ ↦ IsFrechetSpace.completedInductiveTensorProduct
  have _ : ∀ k, IsFrechetSpace 𝕜 (X k) := fun _ ↦ IsFrechetSpace.completedInductiveTensorProduct
  have _ : ∀ k, IsFrechetSpace 𝕜 (Y k) := fun _ ↦ IsFrechetSpace.completedInductiveTensorProduct
  have _ : ∀ k, ContinuousSMul 𝕜 (X k) := fun k ↦ PolynormableSpace.continuousSMul 𝕜 (X k)
  have _ : ∀ k, ContinuousSMul 𝕜 (Y k) := fun k ↦ PolynormableSpace.continuousSMul 𝕜 (Y k)
  let uX : ∀ k, X k →L[𝕜] X (k + 1) := fun k ↦ map (ContinuousLinearMap.id 𝕜 E₂) (uF k)
  let uY : ∀ k, Y k →L[𝕜] Y (k + 1) := fun k ↦ map (ContinuousLinearMap.id 𝕜 (E₂ ⧸ E₁)) (uF k)
  let αW : ∀ k, W k →ₗ[𝕜] CompletedInductiveTensorProduct 𝕜 E₁ F_lim :=
    fun k ↦ (map (ContinuousLinearMap.id 𝕜 E₁) (βL k)).toLinearMap
  let αX : ∀ k, X k →ₗ[𝕜] CompletedInductiveTensorProduct 𝕜 E₂ F_lim :=
    fun k ↦ (map (ContinuousLinearMap.id 𝕜 E₂) (βL k)).toLinearMap
  let αY : ∀ k, Y k →ₗ[𝕜] CompletedInductiveTensorProduct 𝕜 (E₂ ⧸ E₁) F_lim :=
    fun k ↦ (map (ContinuousLinearMap.id 𝕜 (E₂ ⧸ E₁)) (βL k)).toLinearMap
  let jLayer : ∀ k, W k →L[𝕜] X k := fun k ↦ map E₁.subtypeL (ContinuousLinearMap.id 𝕜 (F k))
  let qLayer : ∀ k, X k →L[𝕜] Y k := fun k ↦ map qE (ContinuousLinearMap.id 𝕜 (F k))
  have hlayer_exact := fun k ↦ exact_of_closed_submodule_frechet (F := F k) E₁ hE₁
  have hβ_comp : ∀ k, (βL (k + 1)).comp (uF k) = βL k := fun k ↦ by
    ext y; exact LinearMap.congr_fun (hcompatF k) y
  have hcompatX : ∀ k, (αX (k + 1)).comp (uX k).toLinearMap = αX k := fun k ↦
    congr_arg ContinuousLinearMap.toLinearMap (by
      change (map (ContinuousLinearMap.id 𝕜 E₂) (βL (k + 1))).comp
          (map (ContinuousLinearMap.id 𝕜 E₂) (uF k)) =
        map (ContinuousLinearMap.id 𝕜 E₂) (βL k)
      rw [← map_comp, ContinuousLinearMap.id_comp, hβ_comp k])
  have hcompatY : ∀ k, (αY (k + 1)).comp (uY k).toLinearMap = αY k := fun k ↦
    congr_arg ContinuousLinearMap.toLinearMap (by
      change (map (ContinuousLinearMap.id 𝕜 (E₂ ⧸ E₁)) (βL (k + 1))).comp
          (map (ContinuousLinearMap.id 𝕜 (E₂ ⧸ E₁)) (uF k)) =
        map (ContinuousLinearMap.id 𝕜 (E₂ ⧸ E₁)) (βL k)
      rw [← map_comp, ContinuousLinearMap.id_comp, hβ_comp k])
  have hj_compat : ∀ k, j.toLinearMap.comp (αW k) = (αX k).comp (jLayer k).toLinearMap := fun k ↦
    congr_arg ContinuousLinearMap.toLinearMap (by
      change (map E₁.subtypeL (ContinuousLinearMap.id 𝕜 F_lim)).comp
          (map (ContinuousLinearMap.id 𝕜 E₁) (βL k)) =
        (map (ContinuousLinearMap.id 𝕜 E₂) (βL k)).comp
          (map E₁.subtypeL (ContinuousLinearMap.id 𝕜 (F k)))
      rw [← map_comp, ← map_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp])
  have hq_compat : ∀ k, q.toLinearMap.comp (αX k) = (αY k).comp (qLayer k).toLinearMap := fun k ↦
    congr_arg ContinuousLinearMap.toLinearMap (by
      change (map qE (ContinuousLinearMap.id 𝕜 F_lim)).comp
          (map (ContinuousLinearMap.id 𝕜 E₂) (βL k)) =
        (map (ContinuousLinearMap.id 𝕜 (E₂ ⧸ E₁)) (βL k)).comp
          (map qE (ContinuousLinearMap.id 𝕜 (F k)))
      rw [← map_comp, ← map_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp])
  have hspanY : Submodule.span 𝕜 (⋃ k, Set.range (αY k)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨k, z, rfl⟩ := hcoverY y
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, ⟨z, rfl⟩⟩)
  -- Quotient map permanence on `q` via final locally convex topologies:
  have hq_fin := TauCeti.FinalLocallyConvexTopology.isQuotientMap_of_compatible
    αX αY qLayer (fun k ↦ (hlayer_exact k).2.2.2.1) q.toLinearMap hq_compat hspanY
  have hsurj : Function.Surjective q := hq_fin.2.1
  have hquot : Topology.IsQuotientMap q := by
    have hq' : @Topology.IsQuotientMap _ _
        (TauCeti.finalLocallyConvexTopology fun k ↦ (αX k).restrictScalars ℝ)
        (TauCeti.finalLocallyConvexTopology fun k ↦ (αY k).restrictScalars ℝ) q.toLinearMap :=
      hq_fin.2.2.1
    change @Topology.IsQuotientMap _ _
      (inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 E₂ F_lim))
      (inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 (E₂ ⧸ E₁) F_lim))
      q.toLinearMap
    rw [htopX, htopY]; exact hq'
  have hopen : IsOpenMap q := by
    have ho' : @IsOpenMap _ _
        (TauCeti.finalLocallyConvexTopology fun k ↦ (αX k).restrictScalars ℝ)
        (TauCeti.finalLocallyConvexTopology fun k ↦ (αY k).restrictScalars ℝ) q.toLinearMap :=
      hq_fin.2.2.2
    change @IsOpenMap _ _
      (inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 E₂ F_lim))
      (inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 (E₂ ⧸ E₁) F_lim))
      q.toLinearMap
    rw [htopX, htopY]; exact ho'
  -- Embedding and closed-range exactness on `j` via StrictLF kernel limit-subspace theorem:
  have hj_fin := StrictLF.isInjectiveTopologicalHomomorphism_of_ker_exact
    uX uY αW αX αY jLayer qLayer j.toLinearMap q.toLinearMap
    hcoverW hcompatX hcoverX (fun k ↦ (hαX_hom k).injective)
    hcompatY hcoverY (fun k ↦ (hαY_hom k).injective) (fun k ↦ (huY k).isEmbedding.isInducing)
    hj_compat hq_compat (fun k ↦ (hlayer_exact k).1) (fun k ↦ (hlayer_exact k).2.2.1)
    (fun k ↦ (hlayer_exact k).2.2.2.2.2)
  have hj_hom : LinearMap.IsInjectiveTopologicalHomomorphism j.toLinearMap :=
    isInjectiveTopologicalHomomorphism_of_top_eq₂ htopW htopX hj_fin.1.1 hj_fin.1.2
  have hclosed : IsClosed (Set.range j) := by
    have hc' := hj_fin.2.2
    change @IsClosed (CompletedInductiveTensorProduct 𝕜 E₂ F_lim)
      (inferInstance : TopologicalSpace (CompletedInductiveTensorProduct 𝕜 E₂ F_lim))
      (Set.range j.toLinearMap)
    rw [htopX]; exact hc'
  exact ⟨hj_hom, hclosed, hsurj, hquot, hopen, hj_fin.2.1⟩

/-- **Symmetric short exactness of `CompletedInductiveTensorProduct` (left strict LF factor)**:
for a closed submodule `E₁ ≤ E₂` of a nuclear Fréchet space `E₂` and a strict LF-space
`F_lim = varinjlim F_k` of Fréchet spaces, the sequence
`0 → F_lim ⊗̂_ι E₁ → F_lim ⊗̂_ι E₂ → F_lim ⊗̂_ι (E₂ ⧸ E₁) → 0` is topologically exact. -/
theorem exact_of_closed_submodule_nuclear_frechet_strictLF_left
    {𝕜 E₂ : Type*} [RCLike 𝕜]
    [AddCommGroup E₂] [Module 𝕜 E₂] [Module ℝ E₂] [IsScalarTower ℝ 𝕜 E₂]
    [UniformSpace E₂] [hE₂ : IsFrechetSpace 𝕜 E₂] [IsNuclearSpace 𝕜 E₂]
    {F : ℕ → Type*} [∀ k, AddCommGroup (F k)] [∀ k, Module 𝕜 (F k)]
    [∀ k, Module ℝ (F k)] [∀ k, IsScalarTower ℝ 𝕜 (F k)]
    [∀ k, UniformSpace (F k)] [hF : ∀ k, IsFrechetSpace 𝕜 (F k)]
    {F_lim : Type*} [AddCommGroup F_lim] [Module 𝕜 F_lim] [Module ℝ F_lim]
    [IsScalarTower ℝ 𝕜 F_lim]
    (E₁ : Submodule 𝕜 E₂) (hE₁ : IsClosed (E₁ : Set E₂))
    (uF : ∀ k, F k →L[𝕜] F (k + 1)) (β : ∀ k, F k →ₗ[𝕜] F_lim)
    (hcompatF : ∀ k, (β (k + 1)).comp (uF k).toLinearMap = β k)
    (hcoverF : ∀ y : F_lim, ∃ k z, β k z = y)
    (hinjF : ∀ k, Function.Injective (β k))
    (hstrictF : ∀ k, Topology.IsInducing (uF k)) :
    have := hE₂.isUniformAddGroup
    let _ : TopologicalSpace F_lim :=
      TauCeti.finalLocallyConvexTopology fun k ↦ (β k).restrictScalars ℝ
    let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
    let j := map (ContinuousLinearMap.id 𝕜 F_lim) E₁.subtypeL
    let q := map (ContinuousLinearMap.id 𝕜 F_lim) qE
    LinearMap.IsInjectiveTopologicalHomomorphism j.toLinearMap ∧
      IsClosed (Set.range j) ∧ Function.Surjective q ∧
      Topology.IsQuotientMap q ∧ IsOpenMap q ∧
      LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
  have := hE₂.isUniformAddGroup
  let _ : TopologicalSpace F_lim :=
    TauCeti.finalLocallyConvexTopology fun k ↦ (β k).restrictScalars ℝ
  have _ : ContinuousSMul 𝕜 F_lim := TauCeti.FinalLocallyConvexTopology.continuousSMul β
  let _ : UniformSpace (E₂ ⧸ E₁) := IsTopologicalAddGroup.rightUniformSpace (E₂ ⧸ E₁)
  have _ : IsUniformAddGroup (E₂ ⧸ E₁) := isUniformAddGroup_of_addCommGroup
  let qE : E₂ →L[𝕜] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
  obtain ⟨hj', hclosed', hsurj', hquot', hopen', hexact'⟩ :=
    exact_of_closed_submodule_nuclear_frechet_strictLF E₁ hE₁ uF β
      hcompatF hcoverF hinjF hstrictF
  exact exact_conj_of_cle_top (commCLE 𝕜 F_lim E₁) (commCLE 𝕜 F_lim E₂) (commCLE 𝕜 F_lim (E₂ ⧸ E₁))
    (continuousLinearMap_ext fun _ _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, commCLE_symm_eq,
        map_tmul, commCLE_tmul, ContinuousLinearMap.id_apply])
    (continuousLinearMap_ext fun _ _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, commCLE_symm_eq,
        map_tmul, commCLE_tmul, ContinuousLinearMap.id_apply])
    hj' hclosed' hsurj' hquot' hopen' hexact'

end NuclearFrechetStrictLFExactness

section IntendedDomainNonvacuity

/-- Bonding continuous linear map `(Fin k → ℂ) →L[ℂ] (Fin (k + 1) → ℂ)` extending by zero at the
last coordinate. -/
noncomputable def finExtendZeroCLM (k : ℕ) : (Fin k → ℂ) →L[ℂ] (Fin (k + 1) → ℂ) :=
  { toFun v i := if h : (i : ℕ) < k then v ⟨i, h⟩ else 0
    map_add' u v := funext fun i ↦ by
      by_cases h : (i : ℕ) < k <;> simp [h]
    map_smul' c v := funext fun i ↦ by
      dsimp only [RingHom.id_apply]
      by_cases h : (i : ℕ) < k <;> simp [h]
    cont := continuous_pi fun i ↦ by
      by_cases h : (i : ℕ) < k
      · simpa [h] using continuous_apply (⟨i, h⟩ : Fin k)
      · simpa [h] using continuous_const }

/-- Canonical linear inclusion `(Fin k → ℂ) →ₗ[ℂ] (Π₀ _ : ℕ, ℂ)` into finitely supported complex
sequences. -/
noncomputable def finToDFinsuppLM (k : ℕ) : (Fin k → ℂ) →ₗ[ℂ] (Π₀ _ : ℕ, ℂ) :=
  { toFun v := DFinsupp.mk (β := fun _ : ℕ ↦ ℂ) (Finset.range k) fun n ↦
      if h : n.1 < k then v ⟨n.1, h⟩ else 0
    map_add' u v := DFinsupp.ext fun n ↦ by
      simp only [DFinsupp.add_apply, DFinsupp.mk_apply]
      by_cases h₁ : n ∈ Finset.range k <;> by_cases h₂ : n < k <;> simp [h₁, h₂]
    map_smul' c v := DFinsupp.ext fun n ↦ by
      simp only [DFinsupp.smul_apply, DFinsupp.mk_apply, RingHom.id_apply]
      by_cases h₁ : n ∈ Finset.range k <;> by_cases h₂ : n < k <;> simp [h₁, h₂] }

private lemma finToDFinsuppLM_apply (k : ℕ) (v : Fin k → ℂ) (n : ℕ) :
    finToDFinsuppLM k v n = if h : n < k then v ⟨n, h⟩ else 0 := by
  change (DFinsupp.mk (β := fun _ : ℕ ↦ ℂ) (Finset.range k)
    fun m ↦ if h : m.1 < k then v ⟨m.1, h⟩ else 0) n = _
  rw [DFinsupp.mk_apply]
  by_cases hn : n < k
  · have hmem : n ∈ Finset.range k := Finset.mem_range.mpr hn
    simp [hmem, hn]
  · have hmem : n ∉ Finset.range k := by simpa [Finset.mem_range] using hn
    simp [hmem, hn]

private lemma finToDFinsuppLM_compat (k : ℕ) :
    (finToDFinsuppLM (k + 1)).comp (finExtendZeroCLM k).toLinearMap = finToDFinsuppLM k :=
  LinearMap.ext fun v ↦ DFinsupp.ext fun n ↦ by
    have hL : finToDFinsuppLM (k + 1) (finExtendZeroCLM k v) n =
        if h : n < k + 1 then (if h' : n < k then v ⟨n, h'⟩ else 0) else 0 := by
      rw [finToDFinsuppLM_apply]
      rfl
    change finToDFinsuppLM (k + 1) (finExtendZeroCLM k v) n = finToDFinsuppLM k v n
    rw [hL, finToDFinsuppLM_apply]
    by_cases hn : n < k
    · have hn1 : n < k + 1 := Nat.lt_succ_of_lt hn
      simp [hn, hn1]
    · by_cases hn1 : n < k + 1 <;> simp [hn, hn1]

private lemma finToDFinsuppLM_cover (y : Π₀ _ : ℕ, ℂ) :
    ∃ k z, finToDFinsuppLM k z = y := by
  classical
  let s := y.support
  let k : ℕ := if hs : s.Nonempty then s.max' hs + 1 else 0
  refine ⟨k, fun i ↦ y i.1, DFinsupp.ext fun n ↦ ?_⟩
  rw [finToDFinsuppLM_apply]
  by_cases hn : n < k
  · simp [hn]
  · simp only [hn, ↓reduceDIte]
    symm
    by_contra hny
    have hmem : n ∈ s := DFinsupp.mem_support_toFun y n |>.mpr hny
    have hs : s.Nonempty := ⟨n, hmem⟩
    have hle : n ≤ s.max' hs := Finset.le_max' s n hmem
    have hlt : n < k := by
      dsimp only [k]
      simp only [hs, ↓reduceDIte]
      omega
    exact hn hlt

private lemma finToDFinsuppLM_injective (k : ℕ) : Function.Injective (finToDFinsuppLM k) := by
  intro u v huv
  ext ⟨n, hn⟩
  have h := DFunLike.congr_fun huv n
  simpa [finToDFinsuppLM_apply, hn] using h

private lemma finExtendZeroCLM_isInducing (k : ℕ) :
    Topology.IsInducing (finExtendZeroCLM k) := by
  let r : (Fin (k + 1) → ℂ) →L[ℂ] (Fin k → ℂ) :=
    { toFun w i := w (Fin.castSucc i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_pi fun i ↦ continuous_apply (Fin.castSucc i) }
  have hcomp : r ∘ finExtendZeroCLM k = id := funext fun v ↦ funext fun i ↦ by
    change (if h : (i : ℕ) < k then v ⟨i, h⟩ else 0) = v i
    simp [i.isLt]
  exact Topology.IsInducing.of_comp (finExtendZeroCLM k).continuous r.continuous
    (by rw [hcomp]; exact Topology.IsInducing.id)

/-- **Intended-domain non-vacuity witness**: for any dimension `d + 1`, the nuclear Fréchet Schwartz
space `E₂ = 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)` with its nontrivial proper closed submodule
`E₁ = ker (hermiteCoeffCLM (d + 1) 0)` and the infinite-dimensional countable strict LF sequence
space `F_lim = Π₀ _ : ℕ, ℂ = varinjlim_k (Fin k → ℂ)` jointly satisfy every hypothesis of
`exact_of_closed_submodule_nuclear_frechet_strictLF`, yielding a genuine non-degenerate topological
short exact sequence `0 → E₁ ⊗̂_ι F_lim → E₂ ⊗̂_ι F_lim → (E₂ ⧸ E₁) ⊗̂_ι F_lim → 0` in which both
`E₁ ⊗̂_ι F_lim` and `(E₂ ⧸ E₁) ⊗̂_ι F_lim` are nontrivial. -/
theorem schwartz_dfinsupp_exact_nonvacuity (d : ℕ) :
    let E₂ := 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)
    let c0 : E₂ →L[ℂ] ℂ := SchwartzMap.hermiteCoeffCLM (d + 1) 0
    let E₁ : Submodule ℂ E₂ := LinearMap.ker c0.toLinearMap
    let _ : TopologicalSpace (Π₀ _ : ℕ, ℂ) :=
      TauCeti.finalLocallyConvexTopology fun k ↦ (finToDFinsuppLM k).restrictScalars ℝ
    let qE : E₂ →L[ℂ] (E₂ ⧸ E₁) := ⟨E₁.mkQ, E₁.continuous_mkQ⟩
    let j := map E₁.subtypeL (ContinuousLinearMap.id ℂ (Π₀ _ : ℕ, ℂ))
    let q := map qE (ContinuousLinearMap.id ℂ (Π₀ _ : ℕ, ℂ))
    Nontrivial E₁ ∧ E₁ ≠ ⊤ ∧
      Nontrivial (CompletedInductiveTensorProduct ℂ E₁ (Π₀ _ : ℕ, ℂ)) ∧
      Nontrivial (CompletedInductiveTensorProduct ℂ (E₂ ⧸ E₁) (Π₀ _ : ℕ, ℂ)) ∧
      LinearMap.IsInjectiveTopologicalHomomorphism j.toLinearMap ∧
      IsClosed (Set.range j) ∧ Function.Surjective q ∧
      Topology.IsQuotientMap q ∧ IsOpenMap q ∧
      LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
  let E₂ := 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)
  have _ : IsFrechetSpace ℂ E₂ := SchwartzMap.isFrechetSpace
  have _ : IsNuclearSpace ℂ E₂ := SchwartzMap.isNuclearSpace (d + 1)
  have _ : ∀ k : ℕ, IsFrechetSpace ℂ (Fin k → ℂ) := fun _ ↦ IsFrechetSpace.of_normed
  let c0 : E₂ →L[ℂ] ℂ := SchwartzMap.hermiteCoeffCLM (d + 1) 0
  let E₁ : Submodule ℂ E₂ := LinearMap.ker c0.toLinearMap
  have hE₁_closed : IsClosed (E₁ : Set E₂) := isClosed_singleton.preimage c0.continuous
  let _ : TopologicalSpace (Π₀ _ : ℕ, ℂ) :=
    TauCeti.finalLocallyConvexTopology fun k ↦ (finToDFinsuppLM k).restrictScalars ℝ
  have _ : ContinuousSMul ℂ (Π₀ _ : ℕ, ℂ) :=
    TauCeti.FinalLocallyConvexTopology.continuousSMul finToDFinsuppLM
  -- Nonzero witness `f₁ ∈ E₁`: first excited Hermite mode `α₁ = Pi.single 0 1`.
  let α₁ : Fin (d + 1) → ℕ := Pi.single 0 1
  let f₁ : E₂ := SchwartzMap.hermitePiSchwartz (d + 1) α₁
  have hα₁_ne : (0 : Fin (d + 1) → ℕ) ≠ α₁ := fun h ↦ by
    have h0 := congr_fun h 0
    simp [α₁] at h0
  have hf₁_mem : f₁ ∈ E₁ := by
    change SchwartzMap.hermiteCoeffCLM (d + 1) 0 (SchwartzMap.hermitePiSchwartz (d + 1) α₁) = 0
    rw [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
    simp [hα₁_ne]
  have hc1_f₁ : SchwartzMap.hermiteCoeffCLM (d + 1) α₁ f₁ = 1 := by
    change SchwartzMap.hermiteCoeffCLM (d + 1) α₁ (SchwartzMap.hermitePiSchwartz (d + 1) α₁) = 1
    rw [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
    simp
  have hf₁_ne : (⟨f₁, hf₁_mem⟩ : E₁) ≠ 0 := fun h ↦ by
    have hval : f₁ = 0 := congr_arg Subtype.val h
    have h0 : SchwartzMap.hermiteCoeffCLM (d + 1) α₁ f₁ = 0 := by rw [hval, map_zero]
    exact one_ne_zero (hc1_f₁.symm.trans h0)
  have hE₁_nontriv : Nontrivial E₁ := ⟨⟨⟨f₁, hf₁_mem⟩, 0, hf₁_ne⟩⟩
  -- Witness `f₀ ∉ E₁`: ground-state Hermite mode `0`.
  let f₀ : E₂ := SchwartzMap.hermitePiSchwartz (d + 1) 0
  have hc0_f₀ : c0 f₀ = 1 := by
    change SchwartzMap.hermiteCoeffCLM (d + 1) 0 (SchwartzMap.hermitePiSchwartz (d + 1) 0) = 1
    rw [SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]
    simp
  have hf₀_notMem : f₀ ∉ E₁ := fun h ↦ one_ne_zero (hc0_f₀.symm.trans h)
  have hE₁_ne_top : E₁ ≠ ⊤ := fun htop ↦ hf₀_notMem (by rw [htop]; trivial)
  -- Continuous evaluation at index `0` on `Π₀ _ : ℕ, ℂ`.
  let evSeqLM : (Π₀ _ : ℕ, ℂ) →ₗ[ℂ] ℂ := DFinsupp.lapply 0
  have hevSeq_cont : Continuous evSeqLM := by
    change Continuous (evSeqLM.restrictScalars ℝ)
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro k
    have hcomp : (evSeqLM.restrictScalars ℝ ∘ (finToDFinsuppLM k).restrictScalars ℝ) =
        fun v : Fin k → ℂ ↦ if h : 0 < k then v ⟨0, h⟩ else 0 := by
      ext v; exact finToDFinsuppLM_apply k v 0
    change Continuous (evSeqLM.restrictScalars ℝ ∘ (finToDFinsuppLM k).restrictScalars ℝ)
    rw [hcomp]
    by_cases hk : 0 < k
    · simpa [hk] using continuous_apply (⟨0, hk⟩ : Fin k)
    · simpa [hk] using continuous_const
  let evSeq : (Π₀ _ : ℕ, ℂ) →L[ℂ] ℂ := ⟨evSeqLM, hevSeq_cont⟩
  let e₀ : Π₀ _ : ℕ, ℂ := DFinsupp.single 0 (1 : ℂ)
  have hevSeq_e₀ : evSeq e₀ = 1 := by simp [evSeq, evSeqLM, e₀]
  -- Nontriviality of `E₁ ⊗̂_ι F_lim` via `(hermiteCoeffCLM α₁ ∘ subtypeL) ⊗ evSeq`.
  have hnontriv_W : Nontrivial (CompletedInductiveTensorProduct ℂ E₁ (Π₀ _ : ℕ, ℂ)) := by
    let φ₁ : E₁ →L[ℂ] ℂ := (SchwartzMap.hermiteCoeffCLM (d + 1) α₁).comp E₁.subtypeL
    let B₁ : E₁ →ₗ[ℂ] (Π₀ _ : ℕ, ℂ) →ₗ[ℂ] ℂ :=
      { toFun x :=
          { toFun y := φ₁ x * evSeq y
            map_add' y₁ y₂ := by rw [map_add, mul_add]
            map_smul' r y := by simp [mul_left_comm] }
        map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [add_mul]
        map_smul' r x := LinearMap.ext fun y ↦ by simp [mul_assoc] }
    let L₁ := lift B₁ (fun y ↦ φ₁.continuous.mul continuous_const)
      (fun x ↦ continuous_const.mul evSeq.continuous)
    have hval : L₁ (tmul ℂ E₁ (Π₀ _ : ℕ, ℂ) ⟨f₁, hf₁_mem⟩ e₀) = 1 := by
      rw [lift_tmul]
      change φ₁ ⟨f₁, hf₁_mem⟩ * evSeq e₀ = 1
      simp [φ₁, hc1_f₁, hevSeq_e₀]
    refine ⟨⟨tmul ℂ E₁ (Π₀ _ : ℕ, ℂ) ⟨f₁, hf₁_mem⟩ e₀, 0, fun h0 ↦ ?_⟩⟩
    have : (1 : ℂ) = 0 := by rw [← hval, h0, map_zero]
    exact one_ne_zero this
  -- Nontriviality of `(E₂ ⧸ E₁) ⊗̂_ι F_lim` via `liftQ c0 ⊗ evSeq`.
  have hnontriv_Y : Nontrivial (CompletedInductiveTensorProduct ℂ (E₂ ⧸ E₁) (Π₀ _ : ℕ, ℂ)) := by
    let _ : UniformSpace (E₂ ⧸ E₁) := IsTopologicalAddGroup.rightUniformSpace (E₂ ⧸ E₁)
    have _ : IsUniformAddGroup (E₂ ⧸ E₁) := isUniformAddGroup_of_addCommGroup
    let c0Q_lm : (E₂ ⧸ E₁) →ₗ[ℂ] ℂ := E₁.liftQ c0.toLinearMap le_rfl
    have hc0Q_cont : Continuous c0Q_lm := E₁.isQuotientMap_mkQ.continuous_iff.mpr c0.continuous
    let c0Q : (E₂ ⧸ E₁) →L[ℂ] ℂ := ⟨c0Q_lm, hc0Q_cont⟩
    let B₂ : (E₂ ⧸ E₁) →ₗ[ℂ] (Π₀ _ : ℕ, ℂ) →ₗ[ℂ] ℂ :=
      { toFun x :=
          { toFun y := c0Q x * evSeq y
            map_add' y₁ y₂ := by rw [map_add, mul_add]
            map_smul' r y := by simp [mul_left_comm] }
        map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [add_mul]
        map_smul' r x := LinearMap.ext fun y ↦ by simp [mul_assoc] }
    let L₂ := lift B₂ (fun y ↦ c0Q.continuous.mul continuous_const)
      (fun x ↦ continuous_const.mul evSeq.continuous)
    have hval : L₂ (tmul ℂ (E₂ ⧸ E₁) (Π₀ _ : ℕ, ℂ) (E₁.mkQ f₀) e₀) = 1 := by
      rw [lift_tmul]
      change c0Q (E₁.mkQ f₀) * evSeq e₀ = 1
      have hc0Q_f₀ : c0Q (E₁.mkQ f₀) = c0 f₀ := rfl
      rw [hc0Q_f₀, hc0_f₀, hevSeq_e₀, mul_one]
    refine ⟨⟨tmul ℂ (E₂ ⧸ E₁) (Π₀ _ : ℕ, ℂ) (E₁.mkQ f₀) e₀, 0, fun h0 ↦ ?_⟩⟩
    have : (1 : ℂ) = 0 := by rw [← hval, h0, map_zero]
    exact one_ne_zero this
  obtain ⟨hj_hom, hclosed, hsurj, hquot, hopen, hexact⟩ :=
    exact_of_closed_submodule_nuclear_frechet_strictLF E₁ hE₁_closed
      finExtendZeroCLM finToDFinsuppLM finToDFinsuppLM_compat finToDFinsuppLM_cover
      finToDFinsuppLM_injective finExtendZeroCLM_isInducing
  exact ⟨hE₁_nontriv, hE₁_ne_top, hnontriv_W, hnontriv_Y,
    hj_hom, hclosed, hsurj, hquot, hopen, hexact⟩

end IntendedDomainNonvacuity

end CompletedInductiveTensorProduct

end LocallyConvex
