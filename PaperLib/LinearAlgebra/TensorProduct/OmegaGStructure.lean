module

public import PaperLib.LinearAlgebra.TensorProduct.OmegaGDecomp
public import PaperLib.LinearAlgebra.TensorProduct.BorderRank
public import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Structure Tensor Representation, Diagonal Matrix Correspondence, and Cyclic PSD Border Rank

This module develops the structure tensor `Matrix.structureTensor` of a finite weighted
simplicial complex `Ω`, establishes structure-tensor representations for unconstrained and PSD
`(Ω, G)` tensor decompositions, proves the diagonal matrix correspondence `Matrix.diagTensorMatrix`
identifying unconstrained, nonnegative, and PSD `(Ω, G)` tensor decompositions (and ranks) with
matrix, separable, and purification `(Ω, G)` decompositions (and ranks), states the open
conjecture `Matrix.CyclicPSDBorderRankGapConjecture`, and provides concrete sanity and sharpness
witnesses inside `namespace Matrix`.

## Main declarations

* `Matrix.structureTensor`: the `0`/`1`-valued structure tensor
  `(∀ i : V, Ω.IncidentCopy i → Fin r) → R` of `Ω` at bond dimension `r`.
* `Matrix.restrict_injective`, `Matrix.structureTensor_eq_ite`,
  `Matrix.hasOmegaTensorDecomp_structureTensor`: injectivity of global-to-local restriction when
  `Nonempty V`, the indicator characterization of `structureTensor`, and the canonical
  `HasOmegaTensorDecomp` witness for `structureTensor`.
* `Matrix.hasOmegaGDecomp_iff_exists_piMulVec`,
  `Matrix.hasPSDOmegaGDecomp_iff_exists_structureTensor`: structure-tensor representations for
  `HasOmegaGDecomp` and `HasPSDOmegaGDecomp`.
* `Matrix.diagTensorMatrix`, `Matrix.posSemidef_diagTensorMatrix_iff`: embedding of tensors as
  diagonal matrices and its PSD characterization over `[RCLike 𝕜]`.
* `Matrix.hasOmegaGDecomp_iff_hasMatOmegaGDecomp_diag`, `Matrix.eOmegaGRank_diagTensorMatrix`,
  `Matrix.hasNonnegOmegaGDecomp_iff_hasSepOmegaGDecomp_diag`,
  `Matrix.eNonnegOmegaGRank_diagTensorMatrix`,
  `Matrix.hasPuriOmegaGDecomp_diag_imp_hasPSDOmegaGDecomp`,
  `Matrix.hasPSDOmegaGDecomp_iff_hasPuriOmegaGDecomp_diag`,
  `Matrix.ePSDOmegaGRank_diagTensorMatrix`: diagonal matrix equivalences and rank identities.
* `Matrix.CyclicPSDBorderRankGapConjecture`: open border-rank gap conjecture for PSD
  `(cycleWSC n, PUnit)` decompositions.
* Concrete evaluation, cyclic rank, border-rank, negativity, and non-external sharpness witnesses.
-/

public section

namespace Matrix

open AlgebraicTopology
open scoped ComplexOrder MatrixOrder

/-! ### 1. Structure Tensor and Representation Theorems -/

section StructureTensor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The structure tensor of a weighted simplicial complex `Ω` at local bond dimension `r` over
`R`, assigning `1` to compatible tuples of local incident assignments `(β i)` that glue to a
global facet-copy assignment `α : Ω.FacetCopy → Fin r`, and `0` otherwise (when `V` is nonempty).
-/
noncomputable def structureTensor (Ω : WeightedSimplicialComplex V) (r : ℕ) (R : Type*)
    [CommSemiring R] : (∀ i : V, Ω.IncidentCopy i → Fin r) → R :=
  fun β ↦ ∑ α : Ω.FacetCopy → Fin r, ∏ i : V, if β i = Ω.restrict i α then 1 else 0

/-- Definitional equation for `Matrix.structureTensor`. -/
theorem structureTensor_def (Ω : WeightedSimplicialComplex V) (r : ℕ) (R : Type*)
    [CommSemiring R] :
    structureTensor Ω r R = fun β ↦
      ∑ α : Ω.FacetCopy → Fin r, ∏ i : V, if β i = Ω.restrict i α then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `Matrix.structureTensor`. -/
@[simp, grind =]
theorem structureTensor_apply (Ω : WeightedSimplicialComplex V) (r : ℕ) (R : Type*)
    [CommSemiring R] (β : ∀ i : V, Ω.IncidentCopy i → Fin r) :
    structureTensor Ω r R β =
      ∑ α : Ω.FacetCopy → Fin r, ∏ i : V, if β i = Ω.restrict i α then 1 else 0 := by
  rfl

/-- When `V` is nonempty, the global-to-local restriction map `α ↦ (fun i ↦ Ω.restrict i α)`
is injective because every facet contains at least one vertex. -/
theorem restrict_injective [Nonempty V] (Ω : WeightedSimplicialComplex V) (r : ℕ) :
    Function.Injective (fun (α : Ω.FacetCopy → Fin r) i ↦ Ω.restrict i α) := by
  intro α₁ α₂ h
  funext x
  obtain ⟨i, hi⟩ := Ω.nonempty_of_mem_facets x.1.2
  have hi' := congr_fun (congr_fun h i) ⟨x, hi⟩
  exact (Ω.restrict_apply i α₁ ⟨x, hi⟩).symm.trans
    (hi'.trans (Ω.restrict_apply i α₂ ⟨x, hi⟩))

/-- When `V` is nonempty, `structureTensor Ω r R β` is the `0`/`1` indicator of whether `β`
arises as the restriction of a global facet-copy assignment `α : Ω.FacetCopy → Fin r`. -/
theorem structureTensor_eq_ite [Nonempty V] (Ω : WeightedSimplicialComplex V) (r : ℕ) (R : Type*)
    [CommSemiring R] (β : ∀ i : V, Ω.IncidentCopy i → Fin r) :
    structureTensor Ω r R β =
      if ∃ α : Ω.FacetCopy → Fin r, ∀ i, β i = Ω.restrict i α then (1 : R) else 0 := by
  rw [structureTensor_apply]
  have hterm : ∀ α : Ω.FacetCopy → Fin r,
      (∏ i : V, if β i = Ω.restrict i α then (1 : R) else 0) =
        if ∀ i, β i = Ω.restrict i α then 1 else 0 := by
    intro α
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun hne ↦ absurd (h i) hne
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi)
  simp_rw [hterm]
  split_ifs with hex
  · obtain ⟨α₀, hα₀⟩ := hex
    rw [Finset.sum_eq_single α₀]
    · exact ite_eq_left_iff.mpr fun hne ↦ absurd hα₀ hne
    · intro α _ hne
      refine ite_eq_right_iff.mpr fun hα ↦ absurd (restrict_injective Ω r ?_) hne
      funext i x
      exact (congr_fun (hα i) x).symm.trans (congr_fun (hα₀ i) x)
    · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
  · exact Finset.sum_eq_zero fun α _ ↦
      ite_eq_right_iff.mpr fun hα ↦ absurd ⟨α, hα⟩ hex

/-- The structure tensor `structureTensor Ω r R` canonically admits an `Ω`-tensor decomposition
of rank `r` (for arbitrary `V`, via indicator local factors). -/
theorem hasOmegaTensorDecomp_structureTensor (Ω : WeightedSimplicialComplex V) (r : ℕ)
    (R : Type*) [CommSemiring R] :
    HasOmegaTensorDecomp Ω (structureTensor Ω r R) r := by
  refine (hasOmegaTensorDecomp_iff _ _ _).mpr
    ⟨fun _ β' β ↦ if β = β' then (1 : R) else 0, funext fun β ↦ ?_⟩
  rw [structureTensor_apply]

/-- When `V` is nonempty, an equivariant `(Ω, G)` tensor decomposition of rank `r` is equivalent
to factoring `T` through `structureTensor Ω r R` via equivariant local factor matrices `W i`. -/
theorem hasOmegaGDecomp_iff_exists_piMulVec [Nonempty V] {G : Type*} [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (T : (V → ι) → R) (r : ℕ) :
    HasOmegaGDecomp A T r ↔
      ∃ W : ∀ i : V, Matrix ι (Ω.IncidentCopy i → Fin r) R,
        (∀ g i j β, W (A.actV g i) j (A.actIncidentFun g β) = W i j β) ∧
          ∀ j, T j = ∑ β : (∀ i : V, Ω.IncidentCopy i → Fin r),
            (∏ i : V, W i (j i) (β i)) * structureTensor Ω r R β := by
  rw [hasOmegaGDecomp_iff]
  let emb : (Ω.FacetCopy → Fin r) ↪ (∀ i : V, Ω.IncidentCopy i → Fin r) :=
    ⟨fun α i ↦ Ω.restrict i α, restrict_injective Ω r⟩
  have hsum : ∀ (W : ∀ i : V, Matrix ι (Ω.IncidentCopy i → Fin r) R) (j : V → ι),
      (∑ β : (∀ i : V, Ω.IncidentCopy i → Fin r),
          (∏ i : V, W i (j i) (β i)) * structureTensor Ω r R β) =
        ∑ α : Ω.FacetCopy → Fin r, ∏ i : V, W i (j i) (Ω.restrict i α) := by
    intro W j
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hst : structureTensor Ω r R (emb α) = 1 := by
        rw [structureTensor_eq_ite]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨α, fun _ ↦ rfl⟩ hnot
      change (∏ i, W i (j i) (emb α i)) * structureTensor Ω r R (emb α) = _
      rw [hst, mul_one]
      rfl
    · intro β _ hnot
      have hst : structureTensor Ω r R β = 0 := by
        rw [structureTensor_eq_ite]
        refine ite_eq_right_iff.mpr fun hex ↦ ?_
        exfalso
        obtain ⟨α, hα⟩ := hex
        exact hnot (Finset.mem_map.mpr ⟨α, Finset.mem_univ α, funext fun i ↦ (hα i).symm⟩)
      rw [hst, mul_zero]
  constructor
  · rintro ⟨v, heq, rfl⟩
    refine ⟨fun i ↦ Matrix.of fun k β ↦ v i β k, fun g i k β ↦ ?_, fun j ↦ ?_⟩
    · exact congr_fun (heq g i β) k
    · exact (hsum (fun i ↦ Matrix.of fun k β ↦ v i β k) j).symm
  · rintro ⟨W, heq, hT⟩
    refine ⟨fun i β k ↦ W i k β, fun g i β ↦ funext fun k ↦ heq g i k β, funext fun j ↦ ?_⟩
    rw [hT j, hsum W j]

/-- When `V` is nonempty, a PSD `(Ω, G)` tensor decomposition of rank `r` is equivalent to the
bilinear structure-tensor contraction against equivariant local PSD matrix families `E i j`. -/
theorem hasPSDOmegaGDecomp_iff_exists_structureTensor [Nonempty V] {G : Type*} [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (T : (V → ι) → 𝕜) (r : ℕ) :
    HasPSDOmegaGDecomp A T r ↔
      ∃ E : ∀ i : V, ι → Matrix (Ω.IncidentCopy i → Fin r) (Ω.IncidentCopy i → Fin r) 𝕜,
        (∀ i j, (E i j).PosSemidef) ∧
        (∀ g i j β β',
          E (A.actV g i) j (A.actIncidentFun g β) (A.actIncidentFun g β') = E i j β β') ∧
        ∀ j, T j = ∑ β : (∀ i : V, Ω.IncidentCopy i → Fin r),
          ∑ β' : (∀ i : V, Ω.IncidentCopy i → Fin r),
            star (structureTensor Ω r 𝕜 β) * (∏ i : V, E i (j i) (β i) (β' i)) *
              structureTensor Ω r 𝕜 β' := by
  rw [hasPSDOmegaGDecomp_iff]
  let emb : (Ω.FacetCopy → Fin r) ↪ (∀ i : V, Ω.IncidentCopy i → Fin r) :=
    ⟨fun α i ↦ Ω.restrict i α, restrict_injective Ω r⟩
  have hst_one : ∀ α : Ω.FacetCopy → Fin r, structureTensor Ω r 𝕜 (emb α) = 1 := fun α ↦ by
    rw [structureTensor_eq_ite]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨α, fun _ ↦ rfl⟩ hnot
  have hst_zero : ∀ β : (∀ i : V, Ω.IncidentCopy i → Fin r),
      β ∉ Finset.univ.map emb → structureTensor Ω r 𝕜 β = 0 := fun β hnot ↦ by
    rw [structureTensor_eq_ite]
    refine ite_eq_right_iff.mpr fun hex ↦ ?_
    exfalso
    obtain ⟨α, hα⟩ := hex
    exact hnot (Finset.mem_map.mpr ⟨α, Finset.mem_univ α, funext fun i ↦ (hα i).symm⟩)
  have hdbl :
      ∀ (E : ∀ i : V, ι → Matrix (Ω.IncidentCopy i → Fin r) (Ω.IncidentCopy i → Fin r) 𝕜)
        (j : V → ι),
        (∑ β, ∑ β', star (structureTensor Ω r 𝕜 β) *
            (∏ i : V, E i (j i) (β i) (β' i)) * structureTensor Ω r 𝕜 β') =
          ∑ α₁ : Ω.FacetCopy → Fin r, ∑ α₂ : Ω.FacetCopy → Fin r,
            ∏ i : V, E i (j i) (Ω.restrict i α₁) (Ω.restrict i α₂) := by
    intro E j
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
        rw [hst_one α₁, hst_one α₂, star_one, one_mul, mul_one]
        rfl
      · intro β' _ hnot'
        rw [hst_zero β' hnot', mul_zero]
    · intro β _ hnot
      exact Finset.sum_eq_zero fun β' _ ↦ by rw [hst_zero β hnot, star_zero, zero_mul, zero_mul]
  constructor <;> rintro ⟨E, hpsd, heq, hT⟩ <;> refine ⟨E, hpsd, heq, fun j ↦ ?_⟩
  · rw [hT j, hdbl E j]
  · rw [hT j, ← hdbl E j]

end StructureTensor

/-! ### 2. Diagonal Matrix Correspondence -/

section DiagMatrix

/-- Embedding of a coordinate array `T : α → R` as an `α × α` diagonal matrix. -/
def diagTensorMatrix {α R : Type*} [Zero R] [DecidableEq α] (T : α → R) : Matrix α α R :=
  Matrix.diagonal T

/-- Definitional equation for `Matrix.diagTensorMatrix`. -/
theorem diagTensorMatrix_def {α R : Type*} [Zero R] [DecidableEq α] (T : α → R) :
    diagTensorMatrix T = Matrix.diagonal T := by rfl

/-- Entrywise evaluation of `Matrix.diagTensorMatrix`. -/
@[simp, grind =]
theorem diagTensorMatrix_apply {α R : Type*} [Zero R] [DecidableEq α] (T : α → R) (i j : α) :
    diagTensorMatrix T i j = if i = j then T i else 0 := by
  simp [diagTensorMatrix, Matrix.diagonal_apply]

/-- Over `[RCLike 𝕜]`, `diagTensorMatrix T` is positive semidefinite iff `T` is entrywise
nonnegative (with respect to `ComplexOrder`). -/
theorem posSemidef_diagTensorMatrix_iff {α 𝕜 : Type*} [RCLike 𝕜] [Finite α] [DecidableEq α]
    (T : α → 𝕜) : (diagTensorMatrix T).PosSemidef ↔ ∀ j : α, 0 ≤ T j := by
  have := Fintype.ofFinite α
  rw [diagTensorMatrix_def, Matrix.posSemidef_diagonal_iff]

private lemma piKronecker_diagonal_eq_diag {V ι R : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {r : ℕ} [DecidableEq ι] [CommSemiring R]
    (v : ∀ i : V, (Ω.IncidentCopy i → Fin r) → (ι → R)) (T : (V → ι) → R)
    (hT : T = fun j ↦ ∑ α : Ω.FacetCopy → Fin r, ∏ i : V, v i (Ω.restrict i α) (j i)) :
    diagTensorMatrix T =
      ∑ α : Ω.FacetCopy → Fin r,
        Matrix.piKronecker (fun i ↦ Matrix.diagonal (v i (Ω.restrict i α))) := by
  ext σ τ
  rw [diagTensorMatrix_apply, Matrix.sum_apply]
  simp only [piKronecker_apply, Matrix.diagonal_apply]
  by_cases hst : σ = τ
  · subst hst
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, congr_fun hT σ]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.prod_congr rfl fun i _ ↦
      (ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne).symm
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hst]
    have hne : ∃ i : V, σ i ≠ τ i := by
      by_contra hall
      push Not at hall
      exact hst (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    symm
    refine Finset.sum_eq_zero fun α _ ↦ Finset.prod_eq_zero (Finset.mem_univ i₀)
      (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi₀)

/-- Unconstrained `(Ω, G)` tensor decompositions of `T` coincide with matrix `(Ω, G)`
decompositions of `diagTensorMatrix T`. -/
theorem hasOmegaGDecomp_iff_hasMatOmegaGDecomp_diag {V G : Type*} [Fintype V] [DecidableEq V]
    [Group G] {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {ι R : Type*} [DecidableEq ι]
    [CommSemiring R] (T : (V → ι) → R) (r : ℕ) :
    HasOmegaGDecomp A T r ↔ HasMatOmegaGDecomp A (diagTensorMatrix T) r := by
  rw [hasOmegaGDecomp_iff, hasMatOmegaGDecomp_iff]
  constructor
  · rintro ⟨v, heq, hT⟩
    refine ⟨fun i β ↦ Matrix.diagonal (v i β), fun g i β ↦ ?_, ?_⟩
    · dsimp only; rw [heq g i β]
    · exact piKronecker_diagonal_eq_diag v T hT
  · rintro ⟨M, heq, hρ⟩
    refine ⟨fun i β k ↦ M i β k k, fun g i β ↦ funext fun k ↦ ?_, funext fun j ↦ ?_⟩
    · exact congr_fun₂ (heq g i β) k k
    · have hj := congr_fun₂ hρ j j
      rw [diagTensorMatrix_apply, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
        Matrix.sum_apply] at hj
      simpa [piKronecker_apply] using hj

/-- Equality of `eOmegaGRank` and `eMatOmegaGRank` under `diagTensorMatrix`. -/
theorem eOmegaGRank_diagTensorMatrix {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {ι R : Type*} [DecidableEq ι]
    [CommSemiring R] (T : (V → ι) → R) :
    eOmegaGRank A T = eMatOmegaGRank A (diagTensorMatrix T) := by
  simp only [eOmegaGRank_def, eMatOmegaGRank_def, hasOmegaGDecomp_iff_hasMatOmegaGDecomp_diag]

/-- Nonnegative `(Ω, G)` tensor decompositions of `T` coincide with separable `(Ω, G)`
decompositions of `diagTensorMatrix T` over `[RCLike 𝕜]` (with `ComplexOrder`). -/
theorem hasNonnegOmegaGDecomp_iff_hasSepOmegaGDecomp_diag {V G : Type*} [Fintype V] [DecidableEq V]
    [Group G] {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {ι 𝕜 : Type*} [DecidableEq ι]
    [RCLike 𝕜] (T : (V → ι) → 𝕜) (r : ℕ) :
    HasNonnegOmegaGDecomp A T r ↔ HasSepOmegaGDecomp A (diagTensorMatrix T) r := by
  rw [hasNonnegOmegaGDecomp_iff, hasSepOmegaGDecomp_iff]
  constructor
  · rintro ⟨v, heq, hnn, hT⟩
    refine ⟨fun i β ↦ Matrix.diagonal (v i β), fun g i β ↦ ?_, fun i β ↦ ?_, ?_⟩
    · dsimp only; rw [heq g i β]
    · exact Matrix.posSemidef_diagonal_iff.mpr (hnn i β)
    · exact piKronecker_diagonal_eq_diag v T hT
  · rintro ⟨M, heq, hpsd, hρ⟩
    refine ⟨fun i β k ↦ M i β k k, fun g i β ↦ funext fun k ↦ ?_, fun i β k ↦ ?_,
      funext fun j ↦ ?_⟩
    · exact congr_fun₂ (heq g i β) k k
    · exact (hpsd i β).diag_nonneg
    · have hj := congr_fun₂ hρ j j
      rw [diagTensorMatrix_apply, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
        Matrix.sum_apply] at hj
      simpa [piKronecker_apply] using hj

/-- Equality of `eNonnegOmegaGRank` and `eSepOmegaGRank` under `diagTensorMatrix`. -/
theorem eNonnegOmegaGRank_diagTensorMatrix {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {ι 𝕜 : Type*} [DecidableEq ι]
    [RCLike 𝕜] (T : (V → ι) → 𝕜) :
    eNonnegOmegaGRank A T = eSepOmegaGRank A (diagTensorMatrix T) := by
  simp only [eNonnegOmegaGRank_def, eSepOmegaGRank_def,
    hasNonnegOmegaGDecomp_iff_hasSepOmegaGDecomp_diag]

/-- Unconditionally (without requiring `A.IsExternal`), any purification `(Ω, G)` decomposition
of `diagTensorMatrix T` induces a PSD `(Ω, G)` decomposition of `T` of the same rank. -/
theorem hasPuriOmegaGDecomp_diag_imp_hasPSDOmegaGDecomp {V G : Type*} [Fintype V] [DecidableEq V]
    [Group G] {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {ι 𝕜 : Type*} [DecidableEq ι]
    [RCLike 𝕜] {T : (V → ι) → 𝕜} {r : ℕ} (h : HasPuriOmegaGDecomp A (diagTensorMatrix T) r) :
    HasPSDOmegaGDecomp A T r := by
  rcases (hasPuriOmegaGDecomp_iff _ _ _).mp h with ⟨d', Lfac, heq, hρ⟩
  let C : ∀ i : V, ι → Matrix (Ω.IncidentCopy i → Fin r) (Fin d') 𝕜 :=
    fun i k ↦ Matrix.of fun β c ↦ Lfac i β k c
  refine (hasPSDOmegaGDecomp_iff _ _ _).mpr
    ⟨fun i k ↦ C i k * (C i k)ᴴ, fun i k ↦ Matrix.posSemidef_self_mul_conjTranspose _,
      fun g i k β β' ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, C, Matrix.of_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [heq g i β, heq g i β']
  · have hj := congr_fun₂ hρ j j
    rw [diagTensorMatrix_apply, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
      Matrix.mul_apply] at hj
    rw [hj]
    simp only [Matrix.sum_apply, Matrix.conjTranspose_apply, Matrix.piIsometry_apply]
    have hprod : ∀ τ : V → Fin d',
        (∑ α₁ : Ω.FacetCopy → Fin r, ∏ i, Lfac i (Ω.restrict i α₁) (j i) (τ i)) *
          star (∑ α₂ : Ω.FacetCopy → Fin r, ∏ i, Lfac i (Ω.restrict i α₂) (j i) (τ i)) =
        ∑ α₁ : Ω.FacetCopy → Fin r, ∑ α₂ : Ω.FacetCopy → Fin r,
          ∏ i : V, Lfac i (Ω.restrict i α₁) (j i) (τ i) *
            star (Lfac i (Ω.restrict i α₂) (j i) (τ i)) := by
      intro τ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    have hswap :
        (∑ τ : V → Fin d',
            (∑ α₁ : Ω.FacetCopy → Fin r, ∏ i, Lfac i (Ω.restrict i α₁) (j i) (τ i)) *
            star (∑ α₂ : Ω.FacetCopy → Fin r, ∏ i, Lfac i (Ω.restrict i α₂) (j i) (τ i))) =
          ∑ α₁ : Ω.FacetCopy → Fin r, ∑ α₂ : Ω.FacetCopy → Fin r,
            ∑ τ : V → Fin d',
              ∏ i : V, Lfac i (Ω.restrict i α₁) (j i) (τ i) *
                star (Lfac i (Ω.restrict i α₂) (j i) (τ i)) := by
      simp_rw [hprod]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦ ?_
    rw [← Fintype.prod_sum (fun (i : V) (c : Fin d') ↦
      Lfac i (Ω.restrict i α₁) (j i) c * star (Lfac i (Ω.restrict i α₂) (j i) c))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [C, Matrix.mul_apply, Matrix.conjTranspose_apply]

private def orbitSetoid {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) : Setoid V where
  r i j := ∃ g : G, A.actV g i = j
  iseqv :=
    ⟨fun i ↦ ⟨1, A.actV_one i⟩,
     fun ⟨g, h⟩ ↦ ⟨g⁻¹, by rw [← h, A.actV_inv_actV]⟩,
     fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₂ * g₁, by rw [A.actV_mul, h₁, h₂]⟩⟩

private lemma orbit_quotient_eq_of_actV {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) (g : G) (i : V) :
    (Quotient.mk (orbitSetoid A) (A.actV g i)) = Quotient.mk (orbitSetoid A) i :=
  Quotient.sound ⟨g⁻¹, A.actV_inv_actV g i⟩

private lemma exists_actV_rep {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) (i : V) :
    ∃ g : G, A.actV g (Quotient.out (Quotient.mk (orbitSetoid A) i)) = i :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orbitSetoid A) i))

private lemma transportIncident_mem {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {g : G} {u v : V}
    (hguv : A.actV g u = v) {x : Ω.IncidentCopy u} : v ∈ (A.actF g x.1).1.1 := by
  simpa [← hguv] using (A.actIncident g x).2

private lemma congr_orbit_fun {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {Q : Type*} (rep : Q → V) {r : ℕ} {Z : Type*}
    (Φ : ∀ q : Q, (Ω.IncidentCopy (rep q) → Fin r) → Z) {q₁ q₂ : Q} (hq : q₁ = q₂)
    {f₁ : Ω.IncidentCopy (rep q₁) → Fin r} {f₂ : Ω.IncidentCopy (rep q₂) → Fin r}
    (hf : ∀ (x₁ : Ω.IncidentCopy (rep q₁)) (x₂ : Ω.IncidentCopy (rep q₂)),
      x₁.1 = x₂.1 → f₁ x₁ = f₂ x₂) :
    Φ q₁ f₁ = Φ q₂ f₂ := by
  subst hq
  congr 1
  funext x
  exact hf x x rfl

private lemma congr_orbit_pair {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {r : ℕ} {Z : Type*}
    (Φ : ∀ v : V, (Ω.IncidentCopy v → Fin r) → (Ω.IncidentCopy v → Fin r) → Z)
    {v₁ v₂ : V} (hv : v₁ = v₂) {f₁ g₁ : Ω.IncidentCopy v₁ → Fin r}
    {f₂ g₂ : Ω.IncidentCopy v₂ → Fin r}
    (hf : ∀ (x₁ : Ω.IncidentCopy v₁) (x₂ : Ω.IncidentCopy v₂), x₁.1 = x₂.1 → f₁ x₁ = f₂ x₂)
    (hg : ∀ (x₁ : Ω.IncidentCopy v₁) (x₂ : Ω.IncidentCopy v₂), x₁.1 = x₂.1 → g₁ x₁ = g₂ x₂) :
    Φ v₁ f₁ g₁ = Φ v₂ f₂ g₂ := by
  subst hv
  congr 1
  · funext x; exact hf x x rfl
  · funext x; exact hg x x rfl

/-- Under an external group action `hExt : A.IsExternal` and finite local dimension `[Finite ι]`,
PSD `(Ω, G)` tensor decompositions of `T` coincide with purification `(Ω, G)` decompositions of
`diagTensorMatrix T` of the same rank. -/
theorem hasPSDOmegaGDecomp_iff_hasPuriOmegaGDecomp_diag {V G : Type*} [Fintype V] [DecidableEq V]
    [Group G] {Ω : WeightedSimplicialComplex V} {A : WSCAction G Ω} (hExt : A.IsExternal)
    {ι 𝕜 : Type*} [Finite ι] [DecidableEq ι] [RCLike 𝕜] (T : (V → ι) → 𝕜) (r : ℕ) :
    HasPSDOmegaGDecomp A T r ↔ HasPuriOmegaGDecomp A (diagTensorMatrix T) r := by
  classical
  refine ⟨fun h ↦ ?_, hasPuriOmegaGDecomp_diag_imp_hasPSDOmegaGDecomp A⟩
  have := Fintype.ofFinite ι
  rcases (hasPSDOmegaGDecomp_iff _ _ _).mp h with ⟨E, hpsd, heq, hT⟩
  let S := orbitSetoid A
  let rep : Quotient S → V := Quotient.out
  let m : ℕ := (Finset.univ : Finset V).sup fun i ↦ r ^ Fintype.card (Ω.IncidentCopy i)
  let d' : ℕ := Fintype.card ι * m
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eQ (q : Quotient S) : (Ω.IncidentCopy (rep q) → Fin r) ≃
      Fin (Fintype.card (Ω.IncidentCopy (rep q) → Fin r)) :=
    Fintype.equivFin _
  have hcard_le (q : Quotient S) :
      Fintype.card (Ω.IncidentCopy (rep q) → Fin r) ≤ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
    dsimp only [m]
    exact Finset.le_sup (f := fun i ↦ r ^ Fintype.card (Ω.IncidentCopy i))
      (Finset.mem_univ (rep q))
  let C (q : Quotient S) (k : ι) :
      Matrix (Ω.IncidentCopy (rep q) → Fin r) (Ω.IncidentCopy (rep q) → Fin r) 𝕜 :=
    (Classical.choose (posSemidef_iff_eq_conjTranspose_mul_self.mp (hpsd (rep q) k)))ᴴ
  have hC_spec (q : Quotient S) (k : ι) : C q k * (C q k)ᴴ = E (rep q) k := by
    let B := Classical.choose (posSemidef_iff_eq_conjTranspose_mul_self.mp (hpsd (rep q) k))
    have hB : E (rep q) k = Bᴴ * B :=
      Classical.choose_spec (posSemidef_iff_eq_conjTranspose_mul_self.mp (hpsd (rep q) k))
    change Bᴴ * (Bᴴ)ᴴ = E (rep q) k
    rw [Matrix.conjTranspose_conjTranspose, hB]
  let Lrep (q : Quotient S) (γ : Ω.IncidentCopy (rep q) → Fin r) : Matrix ι (Fin d') 𝕜 :=
    Matrix.of fun k₀ t ↦
      let p := finProdFinEquiv.symm t
      let k := eι.symm p.1
      if k₀ = k then
        if hμ : p.2.1 < Fintype.card (Ω.IncidentCopy (rep q) → Fin r) then
          C q k γ ((eQ q).symm ⟨p.2.1, hμ⟩)
        else 0
      else 0
  have hLrep_mul (q : Quotient S) (γ₁ γ₂ : Ω.IncidentCopy (rep q) → Fin r) (k₁ k₂ : ι) :
      (Lrep q γ₁ * (Lrep q γ₂)ᴴ) k₁ k₂ = if k₁ = k₂ then E (rep q) k₁ γ₁ γ₂ else 0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    let eFull : ι × Fin m ≃ Fin d' := (eι.prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv
    rw [← Equiv.sum_comp eFull]
    have hterm : ∀ (k : ι) (μ : Fin m),
        Lrep q γ₁ k₁ (eFull (k, μ)) * star (Lrep q γ₂ k₂ (eFull (k, μ))) =
          (if k₁ = k then
            if hμ : μ.1 < Fintype.card (Ω.IncidentCopy (rep q) → Fin r) then
              C q k γ₁ ((eQ q).symm ⟨μ.1, hμ⟩) else 0 else 0) *
          star (if k₂ = k then
            if hμ : μ.1 < Fintype.card (Ω.IncidentCopy (rep q) → Fin r) then
              C q k γ₂ ((eQ q).symm ⟨μ.1, hμ⟩) else 0 else 0) := by
      intro k μ
      have hp : finProdFinEquiv.symm (eFull (k, μ)) = (eι k, μ) := by simp [eFull]
      dsimp only [Lrep, Matrix.of_apply]
      rw [hp]
      simp only [Equiv.symm_apply_apply]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, Finset.sum_eq_single k₁]
      · have hc : Fintype.card (Ω.IncidentCopy (rep q) → Fin r) ≤ m := hcard_le q
        let emb : Fin (Fintype.card (Ω.IncidentCopy (rep q) → Fin r)) ↪ Fin m :=
          ⟨Fin.castLE hc, Fin.castLE_injective hc⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
        · rw [Finset.sum_map]
          trans ∑ μ : Fin (Fintype.card (Ω.IncidentCopy (rep q) → Fin r)),
              C q k₁ γ₁ ((eQ q).symm μ) * star (C q k₁ γ₂ ((eQ q).symm μ))
          · refine Finset.sum_congr rfl fun μ _ ↦ ?_
            have hμ : (emb μ).1 < Fintype.card (Ω.IncidentCopy (rep q) → Fin r) := μ.isLt
            congr 1
            · split_ifs with h1
              · rfl
              · exact absurd rfl h1
            · congr 1
              split_ifs with h1
              · rfl
              · exact absurd rfl h1
          · trans ∑ γ : Ω.IncidentCopy (rep q) → Fin r, C q k₁ γ₁ γ * star (C q k₁ γ₂ γ)
            · exact Equiv.sum_comp (eQ q).symm (fun γ ↦ C q k₁ γ₁ γ * star (C q k₁ γ₂ γ))
            · rw [← hC_spec q k₁, Matrix.mul_apply]
              simp [Matrix.conjTranspose_apply]
        · intro μ _ hnot
          have hge : ¬ μ.1 < Fintype.card (Ω.IncidentCopy (rep q) → Fin r) := fun hlt ↦
            hnot (Finset.mem_map.mpr ⟨⟨μ.1, hlt⟩, Finset.mem_univ _, rfl⟩)
          have hzero : (if k₁ = k₁ then
              if hμ : μ.1 < Fintype.card (Ω.IncidentCopy (rep q) → Fin r) then
                C q k₁ γ₁ ((eQ q).symm ⟨μ.1, hμ⟩) else 0 else 0) = 0 := by
            split_ifs <;> rfl
          rw [hzero, zero_mul]
      · intro k _ hne
        exact Finset.sum_eq_zero fun μ _ ↦ by
          rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne.symm, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ k₁) hnot
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hk]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
      by_cases h1 : k₁ = k
      · subst h1
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (Ne.symm hk), star_zero, mul_zero]
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h1, zero_mul]
  let g₀ (i : V) : G := Classical.choose (exists_actV_rep A i)
  have hg₀ (i : V) : A.actV (g₀ i) (rep (Quotient.mk S i)) = i :=
    Classical.choose_spec (exists_actV_rep A i)
  let transport (i : V) (β : Ω.IncidentCopy i → Fin r) :
      Ω.IncidentCopy (rep (Quotient.mk S i)) → Fin r :=
    fun x ↦ β ⟨A.actF (g₀ i) x.1, transportIncident_mem A (hg₀ i)⟩
  let Lfac (i : V) (β : Ω.IncidentCopy i → Fin r) : Matrix ι (Fin d') 𝕜 :=
    Lrep (Quotient.mk S i) (transport i β)
  refine (hasPuriOmegaGDecomp_iff _ _ _).mpr ⟨d', Lfac, fun g i β ↦ ?_, ?_⟩
  · have hq : Quotient.mk S (A.actV g i) = Quotient.mk S i := orbit_quotient_eq_of_actV A g i
    refine congr_orbit_fun rep Lrep hq fun x₁ x₂ hx ↦ ?_
    dsimp only [transport]
    trans β ((A.actIncident g).symm
        ⟨A.actF (g₀ (A.actV g i)) x₁.1, transportIncident_mem A (hg₀ (A.actV g i))⟩)
    · exact WSCAction.actIncidentFun_apply A g β _
    refine congrArg β (Subtype.ext ?_)
    let u := rep (Quotient.mk S i)
    let k : G := (g₀ i)⁻¹ * (g⁻¹ * g₀ (A.actV g i))
    have hk_act : A.actV k u = u := by
      have hi'_act : A.actV (g₀ (A.actV g i)) u = A.actV g i := by
        have hx' := hg₀ (A.actV g i)
        have hrep : rep (Quotient.mk S (A.actV g i)) = u := congrArg rep hq
        rwa [hrep] at hx'
      calc A.actV k u
          = A.actV (g₀ i)⁻¹ (A.actV g⁻¹ (A.actV (g₀ (A.actV g i)) u)) := by
              simp [k, A.actV_mul]
        _ = A.actV (g₀ i)⁻¹ (A.actV g⁻¹ (A.actV g i)) := by rw [hi'_act]
        _ = A.actV (g₀ i)⁻¹ (A.actV (g₀ i) u) := by rw [A.actV_inv_actV, hg₀ i]
        _ = u := A.actV_inv_actV (g₀ i) u
    have hk_fix : A.actF k x₂.1 = x₂.1 := (A.isExternal_iff.mp hExt) k u hk_act x₂
    calc ((A.actIncident g).symm
            ⟨A.actF (g₀ (A.actV g i)) x₁.1, transportIncident_mem A (hg₀ (A.actV g i))⟩).1
        = A.actF g⁻¹ (A.actF (g₀ (A.actV g i)) x₁.1) :=
            WSCAction.actIncident_symm_apply_val A g _
      _ = A.actF (g⁻¹ * g₀ (A.actV g i)) x₂.1 := by rw [← hx, A.actF_mul]
      _ = A.actF (g₀ i * k) x₂.1 := by simp [k]
      _ = A.actF (g₀ i) (A.actF k x₂.1) := A.actF_mul (g₀ i) k x₂.1
      _ = A.actF (g₀ i) x₂.1 := by rw [hk_fix]
  · have htransport_E : ∀ (i : V) (k : ι) (β₁ β₂ : Ω.IncidentCopy i → Fin r),
        E (rep (Quotient.mk S i)) k (transport i β₁) (transport i β₂) = E i k β₁ β₂ := by
      intro i k β₁ β₂
      have hact_inv : A.actV (g₀ i)⁻¹ i = rep (Quotient.mk S i) := by
        calc A.actV (g₀ i)⁻¹ i
            = A.actV (g₀ i)⁻¹ (A.actV (g₀ i) (rep (Quotient.mk S i))) := by rw [hg₀ i]
          _ = rep (Quotient.mk S i) := A.actV_inv_actV (g₀ i) _
      have heq_i := heq (g₀ i)⁻¹ i k β₁ β₂
      rw [← heq_i]
      refine congr_orbit_pair (fun v γ₁ γ₂ ↦ E v k γ₁ γ₂) hact_inv.symm ?_ ?_
      · intro x₁ x₂ hx
        rw [WSCAction.actIncidentFun_apply]
        refine congrArg β₁ (Subtype.ext ?_)
        rw [WSCAction.actIncident_symm_apply_val, inv_inv]
        change A.actF (g₀ i) x₁.1 = A.actF (g₀ i) x₂.1
        rw [hx]
      · intro x₁ x₂ hx
        rw [WSCAction.actIncidentFun_apply]
        refine congrArg β₂ (Subtype.ext ?_)
        rw [WSCAction.actIncident_symm_apply_val, inv_inv]
        change A.actF (g₀ i) x₁.1 = A.actF (g₀ i) x₂.1
        rw [hx]
    ext σ τ
    rw [diagTensorMatrix_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.piIsometry_apply]
    have hprod : ∀ μ : V → Fin d',
        (∑ α₁ : Ω.FacetCopy → Fin r, ∏ i, Lfac i (Ω.restrict i α₁) (σ i) (μ i)) *
          star (∑ α₂ : Ω.FacetCopy → Fin r, ∏ i, Lfac i (Ω.restrict i α₂) (τ i) (μ i)) =
        ∑ α₁ : Ω.FacetCopy → Fin r, ∑ α₂ : Ω.FacetCopy → Fin r,
          ∏ i : V, Lfac i (Ω.restrict i α₁) (σ i) (μ i) *
            star (Lfac i (Ω.restrict i α₂) (τ i) (μ i)) := by
      intro μ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    have hswap :
        (∑ μ : V → Fin d',
            (∑ α₁ : Ω.FacetCopy → Fin r, ∏ i, Lfac i (Ω.restrict i α₁) (σ i) (μ i)) *
            star (∑ α₂ : Ω.FacetCopy → Fin r, ∏ i, Lfac i (Ω.restrict i α₂) (τ i) (μ i))) =
          ∑ α₁ : Ω.FacetCopy → Fin r, ∑ α₂ : Ω.FacetCopy → Fin r,
            ∑ μ : V → Fin d',
              ∏ i : V, Lfac i (Ω.restrict i α₁) (σ i) (μ i) *
                star (Lfac i (Ω.restrict i α₂) (τ i) (μ i)) := by
      simp_rw [hprod]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_comm
    rw [hswap]
    have hprod_eq : ∀ (α₁ α₂ : Ω.FacetCopy → Fin r),
        (∑ μ : V → Fin d', ∏ i : V, Lfac i (Ω.restrict i α₁) (σ i) (μ i) *
            star (Lfac i (Ω.restrict i α₂) (τ i) (μ i))) =
          ∏ i : V, if σ i = τ i then E i (σ i) (Ω.restrict i α₁) (Ω.restrict i α₂) else 0 := by
      intro α₁ α₂
      rw [← Fintype.prod_sum (fun (i : V) (c : Fin d') ↦
        Lfac i (Ω.restrict i α₁) (σ i) c * star (Lfac i (Ω.restrict i α₂) (τ i) c))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change (Lfac i (Ω.restrict i α₁) * (Lfac i (Ω.restrict i α₂))ᴴ) (σ i) (τ i) = _
      dsimp only [Lfac]
      rw [hLrep_mul (Quotient.mk S i) (transport i (Ω.restrict i α₁))
        (transport i (Ω.restrict i α₂)) (σ i) (τ i)]
      split_ifs with hst
      · exact htransport_E i (σ i) (Ω.restrict i α₁) (Ω.restrict i α₂)
      · rfl
    simp_rw [hprod_eq]
    by_cases hst : σ = τ
    · subst hst
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, hT σ]
      refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦ ?_
      exact Finset.prod_congr rfl fun i _ ↦
        (ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne).symm
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hst]
      have hne : ∃ i : V, σ i ≠ τ i := by
        by_contra hall
        push Not at hall
        exact hst (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      symm
      refine Finset.sum_eq_zero fun α₁ _ ↦ Finset.sum_eq_zero fun α₂ _ ↦
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi₀)

/-- Equality of `ePSDOmegaGRank` and `ePuriOmegaGRank` under `diagTensorMatrix` for an
external group action and finite local dimension. -/
theorem ePSDOmegaGRank_diagTensorMatrix {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} {A : WSCAction G Ω} (hExt : A.IsExternal) {ι 𝕜 : Type*}
    [Finite ι] [DecidableEq ι] [RCLike 𝕜] (T : (V → ι) → 𝕜) :
    ePSDOmegaGRank A T = ePuriOmegaGRank A (diagTensorMatrix T) := by
  simp only [ePSDOmegaGRank_def, ePuriOmegaGRank_def,
    hasPSDOmegaGDecomp_iff_hasPuriOmegaGDecomp_diag hExt]

end DiagMatrix

/-! ### 3. Open Conjecture: Cyclic PSD Border Rank Gap -/

section Conjecture

/-- Open conjecture asserting the existence of a cycle length `n`, local dimension `d`, and
entrywise nonnegative complex tensor `T : (Fin n → Fin d) → ℂ` whose border PSD
`(cycleWSC n, PUnit)` rank is strictly smaller than its exact PSD `(cycleWSC n, PUnit)` rank. -/
def CyclicPSDBorderRankGapConjecture : Prop :=
  ∃ (n d : ℕ) (T : (Fin n → Fin d) → ℂ), (∀ j, 0 ≤ T j) ∧
    eBorderRank dist (ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n))) T <
      ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)) T

/-- Definitional characterization of `Matrix.CyclicPSDBorderRankGapConjecture`. -/
theorem cyclicPSDBorderRankGapConjecture_def :
    CyclicPSDBorderRankGapConjecture ↔
      ∃ (n d : ℕ) (T : (Fin n → Fin d) → ℂ), (∀ j, 0 ≤ T j) ∧
        eBorderRank dist (ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n))) T <
          ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)) T := by
  rfl

/-- Characterization of `Matrix.CyclicPSDBorderRankGapConjecture`. -/
@[simp, grind =]
theorem cyclicPSDBorderRankGapConjecture_iff :
    CyclicPSDBorderRankGapConjecture ↔
      ∃ (n d : ℕ) (T : (Fin n → Fin d) → ℂ), (∀ j, 0 ≤ T j) ∧
        eBorderRank dist (ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n))) T <
          ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)) T := by
  rfl

end Conjecture

/-! ### 4. Concrete Evaluation, Cyclic Rank, Border-Rank, and Sharpness Witnesses -/

section Witnesses

/-- On the full simplex `fullSimplexWSC V` with `Nonempty V`, `structureTensor` evaluates to `1`
on constant-color local assignments and `0` otherwise. -/
theorem structureTensor_fullSimplexWSC_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (r : ℕ) (R : Type*) [CommSemiring R]
    (β : ∀ i : V, (fullSimplexWSC V).IncidentCopy i → Fin r) :
    structureTensor (fullSimplexWSC V) r R β =
      if ∃ c : Fin r, ∀ i : V, β i = fun _ ↦ c then (1 : R) else 0 := by
  rw [structureTensor_eq_ite]
  have heqv : (∃ α : (fullSimplexWSC V).FacetCopy → Fin r,
        ∀ i, β i = (fullSimplexWSC V).restrict i α) ↔
      ∃ c : Fin r, ∀ i : V, β i = fun _ ↦ c := by
    constructor
    · rintro ⟨α, hα⟩
      refine ⟨α default, fun i ↦ (hα i).trans (funext fun x ↦ ?_)⟩
      rw [WeightedSimplicialComplex.restrict_apply, Unique.eq_default x.1]
    · rintro ⟨c, hc⟩
      refine ⟨fun _ ↦ c, fun i ↦ (hc i).trans (funext fun x ↦ ?_)⟩
      rw [WeightedSimplicialComplex.restrict_apply]
  by_cases h : ∃ α : (fullSimplexWSC V).FacetCopy → Fin r,
      ∀ i, β i = (fullSimplexWSC V).restrict i α
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
    symm
    exact ite_eq_left_iff.mpr fun hne ↦ absurd (heqv.mp h) hne
  · rw [ite_eq_right_iff.mpr fun hpos ↦ absurd hpos h]
    symm
    exact ite_eq_right_iff.mpr fun hpos ↦ absurd (heqv.mpr hpos) h

/-- For `n > 0` and `d > 0`, the constant-`1` complex tensor `T` on `Fin n → Fin d` is entrywise
nonnegative, gives a PSD diagonal matrix `diagTensorMatrix T`, has both `ePSDOmegaGRank` and
`ePuriOmegaGRank` equal to `1` under `cyclicWSCAction n`, and has border PSD `(cycleWSC n, PUnit)`
rank equal to its exact PSD rank `1`. -/
theorem ePSDOmegaGRank_const_one_cycleWSC {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    let T : (Fin n → Fin d) → ℂ := fun _ ↦ 1
    (∀ j, 0 ≤ T j) ∧
    (diagTensorMatrix T).PosSemidef ∧
    ePSDOmegaGRank (cyclicWSCAction n) T = 1 ∧
    ePuriOmegaGRank (cyclicWSCAction n) (diagTensorMatrix T) = 1 ∧
    ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)) T = 1 ∧
    eBorderRank dist (ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n))) T = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let T : (Fin n → Fin d) → ℂ := fun _ ↦ 1
  have hnn : ∀ j, 0 ≤ T j := fun _ ↦ zero_le_one
  have hdiag_psd : (diagTensorMatrix T).PosSemidef :=
    (posSemidef_diagTensorMatrix_iff T).mpr hnn
  have hTne : T ≠ 0 := fun h ↦ by simpa [T] using congr_fun h (fun _ ↦ ⟨0, hd⟩)
  have hones_psd : ∀ i : Fin n,
      (Matrix.of fun _ _ : (cycleWSC n).IncidentCopy i → Fin 1 ↦ (1 : ℂ)).PosSemidef := by
    intro i
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext x y; simp) fun z ↦ ?_
    have hsq : star z ⬝ᵥ
          ((Matrix.of fun _ _ : (cycleWSC n).IncidentCopy i → Fin 1 ↦ (1 : ℂ)) *ᵥ z) =
        star (∑ k, z k) * (∑ k, z k) := by
      simp [dotProduct, mulVec, ← Finset.sum_mul]
    rw [hsq]; exact star_mul_self_nonneg _
  have hcyc_psd : HasPSDOmegaGDecomp (cyclicWSCAction n) T 1 :=
    (hasPSDOmegaGDecomp_iff _ _ _).mpr
      ⟨fun _ _ ↦ Matrix.of fun _ _ ↦ 1, fun i _ ↦ hones_psd i,
        fun _ _ _ _ _ ↦ rfl, fun j ↦ by simp [T]⟩
  have hcyc_rank : ePSDOmegaGRank (cyclicWSCAction n) T = 1 := by
    refine le_antisymm ((ePSDOmegaGRank_le_iff (cyclicWSCAction n) T 1).mpr hcyc_psd) ?_
    by_contra hlt
    have hle0 : ePSDOmegaGRank (cyclicWSCAction n) T ≤ (0 : ℕ∞) :=
      Order.le_of_lt_add_one (by simpa using not_le.mp hlt)
    exact hTne ((ePSDOmegaGRank_eq_zero_iff (cyclicWSCAction n) T).mp (le_zero_iff.mp hle0))
  have hpuri_rank : ePuriOmegaGRank (cyclicWSCAction n) (diagTensorMatrix T) = 1 := by
    rw [← ePSDOmegaGRank_diagTensorMatrix (isExternal_cyclicWSCAction n) T, hcyc_rank]
  have htriv_psd : HasPSDOmegaGDecomp (trivialWSCAction PUnit.{1} (cycleWSC n)) T 1 :=
    (hasPSDOmegaGDecomp_iff _ _ _).mpr
      ⟨fun _ _ ↦ Matrix.of fun _ _ ↦ 1, fun i _ ↦ hones_psd i,
        fun _ _ _ _ _ ↦ rfl, fun j ↦ by simp [T]⟩
  have htriv_rank : ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)) T = 1 := by
    refine le_antisymm
      ((ePSDOmegaGRank_le_iff (trivialWSCAction PUnit.{1} (cycleWSC n)) T 1).mpr htriv_psd) ?_
    by_contra hlt
    have hle0 : ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)) T ≤ (0 : ℕ∞) :=
      Order.le_of_lt_add_one (by simpa using not_le.mp hlt)
    exact hTne
      ((ePSDOmegaGRank_eq_zero_iff (trivialWSCAction PUnit.{1} (cycleWSC n)) T).mp
        (le_zero_iff.mp hle0))
  have hborder_rank :
      eBorderRank dist (ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n))) T = 1 := by
    refine le_antisymm
      ((eBorderRank_le_eRank dist _ (dist_self T)).trans htriv_rank.le) ?_
    refine le_trans ?_
      (eApproxRank_le_eBorderRank dist (ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)))
        (by norm_num : (0 : ℝ) < 1 / 2) T)
    rw [eApproxRank_def]
    refine le_iInf₂ fun y hy ↦ ?_
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hdist := (dist_le_pi_dist y T (fun _ ↦ ⟨0, hd⟩)).trans_lt hy
      rw [hy0] at hdist
      simp only [Pi.zero_apply, T, dist_zero_left, norm_one] at hdist
      norm_num at hdist
    by_contra hlt
    have hle0 : ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)) y ≤ (0 : ℕ∞) :=
      Order.le_of_lt_add_one (by simpa using not_le.mp hlt)
    exact hy_ne
      ((ePSDOmegaGRank_eq_zero_iff (trivialWSCAction PUnit.{1} (cycleWSC n)) y).mp
        (le_zero_iff.mp hle0))
  exact ⟨hnn, hdiag_psd, hcyc_rank, hpuri_rank, htriv_rank, hborder_rank⟩

/-- For `n > 0`, the zero complex tensor on `Fin n → Fin d` has border PSD `(cycleWSC n, PUnit)`
rank equal to `0`. -/
theorem eBorderRank_ePSDOmegaGRank_cycleWSC_zero {n d : ℕ} (hn : 0 < n) :
    eBorderRank dist (ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)))
      (0 : (Fin n → Fin d) → ℂ) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_zero_iff.mp ?_
  calc eBorderRank dist (ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)))
        (0 : (Fin n → Fin d) → ℂ)
      ≤ ePSDOmegaGRank (trivialWSCAction PUnit.{1} (cycleWSC n)) (0 : (Fin n → Fin d) → ℂ) :=
          eBorderRank_le_eRank dist _ (dist_self _)
    _ = 0 := ePSDOmegaGRank_zero _

/-- Negative witness on `cycleWSC 3`: the constant-`-1` complex tensor yields a non-PSD diagonal
matrix and has `⊤` rank in `ePSDOmegaGRank`, `eSepOmegaGRank`, and `ePuriOmegaGRank`. -/
theorem exists_not_posSemidef_diagTensorMatrix_cycleWSC :
    ∃ T : (Fin 3 → Fin 2) → ℂ,
      ¬ (diagTensorMatrix T).PosSemidef ∧
      ePSDOmegaGRank (cyclicWSCAction 3) T = ⊤ ∧
      eSepOmegaGRank (cyclicWSCAction 3) (diagTensorMatrix T) = ⊤ ∧
      ePuriOmegaGRank (cyclicWSCAction 3) (diagTensorMatrix T) = ⊤ := by
  let T : (Fin 3 → Fin 2) → ℂ := fun _ ↦ -1
  have hnot_nn : ¬ ∀ j, 0 ≤ T j := fun h ↦ by
    have h0 := h (fun _ ↦ 0)
    simp only [T, Complex.nonneg_iff, Complex.neg_re, Complex.one_re] at h0
    linarith [h0.1]
  have hnot_psd : ¬ (diagTensorMatrix T).PosSemidef :=
    fun h ↦ hnot_nn ((posSemidef_diagTensorMatrix_iff T).mp h)
  have hpsd_top : ePSDOmegaGRank (cyclicWSCAction 3) T = ⊤ := by
    by_contra hne
    exact hnot_nn fun j ↦ nonneg_of_ePSDOmegaGRank_ne_top hne j
  have hsep_top : eSepOmegaGRank (cyclicWSCAction 3) (diagTensorMatrix T) = ⊤ := by
    by_contra hne
    exact hnot_psd (posSemidef_of_eSepOmegaGRank_ne_top hne)
  have hpuri_top : ePuriOmegaGRank (cyclicWSCAction 3) (diagTensorMatrix T) = ⊤ := by
    rw [← ePSDOmegaGRank_diagTensorMatrix (isExternal_cyclicWSCAction 3) T, hpsd_top]
  exact ⟨T, hnot_psd, hpsd_top, hsep_top, hpuri_top⟩

private def twoCopyEdgeWSC : WeightedSimplicialComplex (Fin 2) where
  weight S := if S = {0, 1} then 2 else 1
  div_of_subset {S₁ S₂} hsub := by
    by_cases h₂ : S₂ = {0, 1}
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h₂ hne]
      split_ifs <;> simp
    · have h₁ : S₁ ≠ {0, 1} := by
        intro h1
        apply h₂
        exact Finset.Subset.antisymm (fun x _ ↦ by fin_cases x <;> simp) (h1 ▸ hsub)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h₁,
        ite_eq_right_iff.mpr fun h ↦ absurd h h₂]
  singleton_pos i := by
    have hne : ({i} : Finset (Fin 2)) ≠ {0, 1} := fun h ↦ by
      have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair (by decide)] at hc
      omega
    simp [hne]

private lemma twoCopyEdgeWSC_weight_le (S : Finset (Fin 2)) : twoCopyEdgeWSC.weight S ≤ 2 := by
  dsimp [twoCopyEdgeWSC]
  split_ifs <;> omega

private lemma twoCopyEdgeWSC_pair_facet :
    ({0, 1} : Finset (Fin 2)) ∈ twoCopyEdgeWSC.facets := by
  refine (WeightedSimplicialComplex.mem_facets_iff _).mpr ?_
  rw [WeightedSimplicialComplex.isFacet_iff]
  refine ⟨by simp [WeightedSimplicialComplex.isSimplex_iff, twoCopyEdgeWSC], fun S _ hsub ↦ ?_⟩
  exact Finset.Subset.antisymm (fun x _ ↦ by fin_cases x <;> simp) hsub

private lemma twoCopyEdgeWSC_facet_eq {F : Finset (Fin 2)} (hF : F ∈ twoCopyEdgeWSC.facets) :
    F = {0, 1} := by
  rw [WeightedSimplicialComplex.mem_facets_iff, WeightedSimplicialComplex.isFacet_iff] at hF
  exact (hF.2 {0, 1} (by simp [WeightedSimplicialComplex.isSimplex_iff, twoCopyEdgeWSC])
    (fun x _ ↦ by fin_cases x <;> simp)).symm

private lemma twoCopyEdgeWSC_weight_facet (x : twoCopyEdgeWSC.FacetCopy) :
    twoCopyEdgeWSC.weight x.1.1 = 2 := by
  rw [twoCopyEdgeWSC_facet_eq x.1.2]
  simp [twoCopyEdgeWSC]

private def swapCopyAction : WSCAction (Multiplicative (ZMod 2)) twoCopyEdgeWSC where
  actV _ i := i
  actV_one _ := rfl
  actV_mul _ _ _ := rfl
  actF g x :=
    ⟨x.1, ⟨(x.2.1 + g.toAdd.val) % 2,
      lt_of_lt_of_eq (Nat.mod_lt _ (by decide)) (twoCopyEdgeWSC_weight_facet x).symm⟩⟩
  actF_one x := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext
    change (x.2.1 + (0 : ZMod 2).val) % 2 = x.2.1
    simp only [ZMod.val_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_eq x.2.isLt (twoCopyEdgeWSC_weight_facet x))
  actF_mul g h x := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext
    change (x.2.1 + (g.toAdd + h.toAdd).val) % 2 = ((x.2.1 + h.toAdd.val) % 2 + g.toAdd.val) % 2
    rw [ZMod.val_add, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_comm g.toAdd.val, Nat.add_assoc]
  weight_actV _ S := by simp
  collapse_actF _ x := by simp

private noncomputable def fourOrthoBasis (k : Fin 4) (u : Fin 2 → Fin 2) : ℝ :=
  match k with
  | 0 => if u 0 = 0 ∧ u 1 = 0 then 1 else 0
  | 1 => if u 0 = 1 ∧ u 1 = 1 then 1 else 0
  | 2 => if u 0 ≠ u 1 then 1 / Real.sqrt 2 else 0
  | 3 => if u 0 = 0 ∧ u 1 = 1 then 1 / Real.sqrt 2
         else if u 0 = 1 ∧ u 1 = 0 then -(1 / Real.sqrt 2) else 0

private lemma fourOrthoBasis_sum (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ u : Fin 2 → Fin 2, f u) =
      f (fun _ ↦ 0) + f (fun _ ↦ 1) + f ![0, 1] + f ![1, 0] := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun u ↦ (u 0, u 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun u ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have h00 : e.symm (0, 0) = (fun _ ↦ 0) := by ext i; fin_cases i <;> rfl
  have h01 : e.symm (0, 1) = ![0, 1] := rfl
  have h10 : e.symm (1, 0) = ![1, 0] := rfl
  have h11 : e.symm (1, 1) = (fun _ ↦ 1) := by ext i; fin_cases i <;> rfl
  rw [h00, h01, h10, h11]
  ring

private lemma fourOrthoBasis_ortho (k₁ k₂ : Fin 4) :
    (∑ u : Fin 2 → Fin 2, fourOrthoBasis k₁ u * fourOrthoBasis k₂ u) =
      if k₁ = k₂ then 1 else 0 := by
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  rw [fourOrthoBasis_sum]
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp [fourOrthoBasis, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    linarith [hsq2]

private lemma fourOrthoBasis_swap (k : Fin 4) (u : Fin 2 → Fin 2) :
    (if k = 3 then -1 else 1 : ℝ) * fourOrthoBasis k u =
      fourOrthoBasis k (fun a ↦ u (1 - a)) := by
  fin_cases k
  · rw [ite_eq_right_iff.mpr (by decide), one_mul]
    dsimp only [fourOrthoBasis]; congr 1
    exact propext ⟨fun ⟨h0, h1⟩ ↦ ⟨h1, h0⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0⟩⟩
  · rw [ite_eq_right_iff.mpr (by decide), one_mul]
    dsimp only [fourOrthoBasis]; congr 1
    exact propext ⟨fun ⟨h0, h1⟩ ↦ ⟨h1, h0⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0⟩⟩
  · rw [ite_eq_right_iff.mpr (by decide), one_mul]
    dsimp only [fourOrthoBasis]; congr 1
    exact propext ne_comm
  · simp [fourOrthoBasis]
    by_cases h01 : u 0 = 0 ∧ u 1 = 1
    · simp [h01]
    · by_cases h10 : u 0 = 1 ∧ u 1 = 0
      · simp [h10]
      · have ha : ¬ (u 1 = 0 ∧ u 0 = 1) := fun h ↦ h10 ⟨h.2, h.1⟩
        have hb : ¬ (u 1 = 1 ∧ u 0 = 0) := fun h ↦ h01 ⟨h.2, h.1⟩
        simp [h01, h10, ha, hb]

/-- Sharpness witness for `A.IsExternal`: there exist a complex `Ω`, a non-external group action
`A`, a tensor `T : (Fin 2 → Fin 4) → ℝ`, and a rank `r = 2` such that `HasPSDOmegaGDecomp A T 2`
holds while `HasPuriOmegaGDecomp A (diagTensorMatrix T) 2` fails. -/
theorem exists_hasPSDOmegaGDecomp_not_hasPuriOmegaGDecomp_diag :
    ∃ (Ω : WeightedSimplicialComplex (Fin 2)) (A : WSCAction (Multiplicative (ZMod 2)) Ω)
      (T : (Fin 2 → Fin 4) → ℝ),
      ¬ A.IsExternal ∧ HasPSDOmegaGDecomp A T 2 ∧
        ¬ HasPuriOmegaGDecomp A (diagTensorMatrix T) 2 := by
  classical
  have hwt_pair : twoCopyEdgeWSC.weight {0, 1} = 2 := by simp [twoCopyEdgeWSC]
  have hnot_ext : ¬ swapCopyAction.IsExternal := by
    intro hExt
    rw [WSCAction.isExternal_iff] at hExt
    let x0 : twoCopyEdgeWSC.IncidentCopy 0 :=
      ⟨⟨⟨{0, 1}, twoCopyEdgeWSC_pair_facet⟩, ⟨0, by rw [hwt_pair]; omega⟩⟩, by simp⟩
    let g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    have hact := hExt g1 0 rfl x0
    have hv := congrArg (fun z : twoCopyEdgeWSC.FacetCopy ↦ z.2.1) hact
    dsimp only [swapCopyAction, g1, x0] at hv
    exact absurd hv (by decide)
  let eF : twoCopyEdgeWSC.FacetCopy ≃ Fin 2 :=
    { toFun := fun x ↦ ⟨x.2.1, lt_of_lt_of_eq x.2.isLt (twoCopyEdgeWSC_weight_facet x)⟩
      invFun := fun k ↦
        ⟨⟨{0, 1}, twoCopyEdgeWSC_pair_facet⟩, ⟨k.1, by rw [hwt_pair]; exact k.isLt⟩⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟨F, hF⟩, ⟨k, hk⟩⟩
        have hF' := twoCopyEdgeWSC_facet_eq hF
        subst hF'
        rfl
      right_inv := fun k ↦ by ext; rfl }
  let eI (i : Fin 2) : twoCopyEdgeWSC.IncidentCopy i ≃ Fin 2 :=
    { toFun := fun x ↦ eF x.1
      invFun := fun k ↦ ⟨eF.symm k, by
        change i ∈ ({0, 1} : Finset (Fin 2))
        fin_cases i <;> simp⟩
      left_inv := fun x ↦ Subtype.ext (eF.left_inv x.1)
      right_inv := fun k ↦ eF.right_inv k }
  let T : (Fin 2 → Fin 4) → ℝ := fun j ↦ if j 0 = j 1 then 1 else 0
  let E (i : Fin 2) (k : Fin 4) :
      Matrix (twoCopyEdgeWSC.IncidentCopy i → Fin 2)
        (twoCopyEdgeWSC.IncidentCopy i → Fin 2) ℝ :=
    Matrix.vecMulVec (fun β ↦ fourOrthoBasis k (β ∘ (eI i).symm))
      (fun β ↦ fourOrthoBasis k (β ∘ (eI i).symm))
  have hpsd_E : ∀ i k, (E i k).PosSemidef := fun i k ↦ by
    let w : Matrix Unit (twoCopyEdgeWSC.IncidentCopy i → Fin 2) ℝ :=
      Matrix.of fun _ β ↦ fourOrthoBasis k (β ∘ (eI i).symm)
    have hEq : E i k = wᴴ * w := by
      ext β₁ β₂
      rw [Matrix.mul_apply, Fintype.sum_unique]
      dsimp only [E, w]
      rw [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply,
        star_trivial]
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self w
  have heq_E : ∀ (g : Multiplicative (ZMod 2)) (i : Fin 2) (k : Fin 4) β β',
      E (swapCopyAction.actV g i) k (swapCopyAction.actIncidentFun g β)
        (swapCopyAction.actIncidentFun g β') = E i k β β' := by
    intro g i k β β'
    have hlt : g.toAdd.val < 2 := ZMod.val_lt g.toAdd
    have hg01 : g.toAdd.val = 0 ∨ g.toAdd.val = 1 := by omega
    have hact_comp : ∀ (γ : twoCopyEdgeWSC.IncidentCopy i → Fin 2),
        (fun a : Fin 2 ↦ (swapCopyAction.actIncidentFun g γ) ((eI i).symm a)) =
          if g.toAdd.val = 0 then (fun a ↦ γ ((eI i).symm a))
          else (fun a ↦ γ ((eI i).symm (1 - a))) := by
      intro γ
      funext a
      let y : twoCopyEdgeWSC.IncidentCopy (swapCopyAction.actV g i) :=
        ⟨((eI i).symm a).1, ((eI i).symm a).2⟩
      have hev : (swapCopyAction.actIncidentFun g γ) ((eI i).symm a) =
          γ ((swapCopyAction.actIncident g).symm y) :=
        WSCAction.actIncidentFun_apply swapCopyAction g γ y
      rw [hev]
      rcases hg01 with hg0 | hg1
      · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hg0 hne]
        refine congrArg γ (Subtype.ext ?_)
        refine (WSCAction.actIncident_symm_apply_val swapCopyAction g y).trans ?_
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        have hg0' : (-g.toAdd).val = 0 := by
          have : g.toAdd = 0 := ZMod.val_injective 2 (by simpa using hg0)
          rw [this]; decide
        change (a.1 + (-g.toAdd).val) % 2 = a.1
        rw [hg0', Nat.add_zero]
        exact Nat.mod_eq_of_lt a.isLt
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (by omega)]
        refine congrArg γ (Subtype.ext ?_)
        refine (WSCAction.actIncident_symm_apply_val swapCopyAction g y).trans ?_
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        have hneg : (-g.toAdd).val = 1 := by
          have : g.toAdd = 1 := ZMod.val_injective 2 hg1
          rw [this]; decide
        change (a.1 + (-g.toAdd).val) % 2 = (1 - a).1
        rw [hneg]
        fin_cases a <;> decide
    have hsign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ γ : twoCopyEdgeWSC.IncidentCopy i → Fin 2,
          fourOrthoBasis k ((swapCopyAction.actIncidentFun g γ) ∘ (eI i).symm) =
            s * fourOrthoBasis k (γ ∘ (eI i).symm) := by
      rcases hg01 with hg0 | hg1
      · refine ⟨1, Or.inl rfl, fun γ ↦ ?_⟩
        rw [one_mul]; congr 1
        have h0 := hact_comp γ
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd hg0 hne] at h0
        exact h0
      · refine ⟨if k = 3 then -1 else 1, by split_ifs <;> simp, fun γ ↦ ?_⟩
        change fourOrthoBasis k (fun a ↦ swapCopyAction.actIncidentFun g γ ((eI i).symm a)) = _
        have h1 := hact_comp γ
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (by omega)] at h1
        rw [h1]
        exact (fourOrthoBasis_swap k (γ ∘ (eI i).symm)).symm
    obtain ⟨s, hs, hsign_eq⟩ := hsign
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    let β₁ : twoCopyEdgeWSC.IncidentCopy i → Fin 2 := swapCopyAction.actIncidentFun g β
    let β₂ : twoCopyEdgeWSC.IncidentCopy i → Fin 2 := swapCopyAction.actIncidentFun g β'
    have hL1 : fourOrthoBasis k (β₁ ∘ (eI i).symm) = s * fourOrthoBasis k (β ∘ (eI i).symm) :=
      hsign_eq β
    have hL2 : fourOrthoBasis k (β₂ ∘ (eI i).symm) = s * fourOrthoBasis k (β' ∘ (eI i).symm) :=
      hsign_eq β'
    calc E (swapCopyAction.actV g i) k (swapCopyAction.actIncidentFun g β)
            (swapCopyAction.actIncidentFun g β')
        = E i k β₁ β₂ := rfl
      _ = fourOrthoBasis k (β₁ ∘ (eI i).symm) * fourOrthoBasis k (β₂ ∘ (eI i).symm) := by
            dsimp only [E]; rw [Matrix.vecMulVec_apply]
      _ = (s * fourOrthoBasis k (β ∘ (eI i).symm)) *
            (s * fourOrthoBasis k (β' ∘ (eI i).symm)) := by rw [hL1, hL2]
      _ = (s * s) * (fourOrthoBasis k (β ∘ (eI i).symm) *
            fourOrthoBasis k (β' ∘ (eI i).symm)) := by ring
      _ = fourOrthoBasis k (β ∘ (eI i).symm) *
            fourOrthoBasis k (β' ∘ (eI i).symm) := by rw [hs2, one_mul]
      _ = E i k β β' := by dsimp only [E]; rw [Matrix.vecMulVec_apply]
  have hpsd_T : HasPSDOmegaGDecomp swapCopyAction T 2 := by
    refine (hasPSDOmegaGDecomp_iff _ _ _).mpr ⟨E, hpsd_E, heq_E, fun j ↦ ?_⟩
    let heqv_F : (twoCopyEdgeWSC.FacetCopy → Fin 2) ≃ (Fin 2 → Fin 2) :=
      Equiv.piCongrLeft' (fun _ ↦ Fin 2) eF
    have hcomp : ∀ u : Fin 2 → Fin 2, (heqv_F.symm u) ∘ eF.symm = u := fun u ↦ by
      ext a
      simp [heqv_F]
    have hres : ∀ (i : Fin 2) (α : twoCopyEdgeWSC.FacetCopy → Fin 2),
        (twoCopyEdgeWSC.restrict i α) ∘ (eI i).symm = α ∘ eF.symm := fun i α ↦ by
      ext a
      rw [Function.comp_apply, WeightedSimplicialComplex.restrict_apply]
      rfl
    have hsum_eq :
        (∑ α₁ : twoCopyEdgeWSC.FacetCopy → Fin 2, ∑ α₂ : twoCopyEdgeWSC.FacetCopy → Fin 2,
            ∏ i : Fin 2, E i (j i) (twoCopyEdgeWSC.restrict i α₁)
              (twoCopyEdgeWSC.restrict i α₂)) =
          (∑ u : Fin 2 → Fin 2, fourOrthoBasis (j 0) u * fourOrthoBasis (j 1) u) *
            (∑ u : Fin 2 → Fin 2, fourOrthoBasis (j 0) u * fourOrthoBasis (j 1) u) := by
      simp only [E, Matrix.vecMulVec_apply, hres]
      rw [← Equiv.sum_comp heqv_F.symm]
      simp_rw [← Equiv.sum_comp heqv_F.symm, hcomp, Fin.prod_univ_two,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
      change fourOrthoBasis (j 0) u₁ * fourOrthoBasis (j 0) u₂ *
          (fourOrthoBasis (j 1) u₁ * fourOrthoBasis (j 1) u₂) = _
      ring
    rw [hsum_eq, fourOrthoBasis_ortho (j 0) (j 1)]
    dsimp [T]
    split_ifs <;> norm_num
  have hnot_puri : ¬ HasPuriOmegaGDecomp swapCopyAction (diagTensorMatrix T) 2 := by
    rintro h
    rcases (hasPuriOmegaGDecomp_iff _ _ _).mp h with ⟨d', Lfac, heq, hρ⟩
    let α₀₀ : twoCopyEdgeWSC.FacetCopy → Fin 2 := fun _ ↦ 0
    let α₁₁ : twoCopyEdgeWSC.FacetCopy → Fin 2 := fun _ ↦ 1
    let α₀₁ : twoCopyEdgeWSC.FacetCopy → Fin 2 := fun x ↦ if (eF x).1 = 0 then 0 else 1
    let α₁₀ : twoCopyEdgeWSC.FacetCopy → Fin 2 := fun x ↦ if (eF x).1 = 0 then 1 else 0
    have hswap01 : ∀ i : Fin 2,
        swapCopyAction.actIncidentFun (Multiplicative.ofAdd (1 : ZMod 2))
          (twoCopyEdgeWSC.restrict i α₀₁) = twoCopyEdgeWSC.restrict i α₁₀ := by
      intro i
      funext y
      have h1 := WSCAction.actIncidentFun_apply swapCopyAction (Multiplicative.ofAdd (1 : ZMod 2))
        (twoCopyEdgeWSC.restrict i α₀₁) y
      have h2 := twoCopyEdgeWSC.restrict_apply i α₀₁
        ((swapCopyAction.actIncident (Multiplicative.ofAdd (1 : ZMod 2))).symm y)
      have h3 := twoCopyEdgeWSC.restrict_apply i α₁₀ y
      refine h1.trans (h2.trans (Eq.trans ?_ h3.symm))
      have h4 := congrArg (fun z : twoCopyEdgeWSC.FacetCopy ↦ z.2.1)
        (WSCAction.actIncident_symm_apply_val swapCopyAction (Multiplicative.ofAdd (1 : ZMod 2)) y)
      dsimp only [α₀₁, α₁₀, eF, Equiv.coe_fn_mk]
      change (if (((swapCopyAction.actIncident (Multiplicative.ofAdd 1)).symm y).1.2.1) = 0 then
          (0 : Fin 2) else 1) = if y.1.2.1 = 0 then 1 else 0
      rw [h4]
      have hneg : (-(1 : ZMod 2)).val = 1 := by decide
      change (if (y.1.2.1 + (-(1 : ZMod 2)).val) % 2 = 0 then (0 : Fin 2) else 1) =
        if y.1.2.1 = 0 then 1 else 0
      rw [hneg]
      have hy2 : y.1.2.1 < 2 := lt_of_lt_of_eq y.1.2.isLt (twoCopyEdgeWSC_weight_facet y.1)
      have hlt2 : y.1.2.1 = 0 ∨ y.1.2.1 = 1 := by omega
      rcases hlt2 with hy0 | hy1
      · simp [hy0]
      · simp [hy1]
    have hLfac_01 : ∀ i : Fin 2,
        Lfac i (twoCopyEdgeWSC.restrict i α₁₀) = Lfac i (twoCopyEdgeWSC.restrict i α₀₁) := by
      intro i
      rw [← hswap01 i]
      exact heq (Multiplicative.ofAdd 1) i (twoCopyEdgeWSC.restrict i α₀₁)
    have hpart :
        (∑ α : twoCopyEdgeWSC.FacetCopy → Fin 2,
            Matrix.piIsometry (fun i ↦ Lfac i (twoCopyEdgeWSC.restrict i α))) =
          Matrix.piIsometry (fun i ↦ Lfac i (twoCopyEdgeWSC.restrict i α₀₀)) +
            Matrix.piIsometry (fun i ↦ Lfac i (twoCopyEdgeWSC.restrict i α₁₁)) +
            (2 : ℝ) • Matrix.piIsometry (fun i ↦ Lfac i (twoCopyEdgeWSC.restrict i α₀₁)) := by
      have heq_on : ∀ α₁ α₂ : twoCopyEdgeWSC.FacetCopy → Fin 2,
          α₁ (eF.symm 0) = α₂ (eF.symm 0) → α₁ (eF.symm 1) = α₂ (eF.symm 1) → α₁ = α₂ := by
        intro α₁ α₂ h0 h1
        funext x
        have hx : x = eF.symm (eF x) := (eF.left_inv x).symm
        rw [hx]
        have hfx : eF x = 0 ∨ eF x = 1 := by omega
        rcases hfx with hf | hf <;> rw [hf] <;> assumption
      have hlist : (Finset.univ : Finset (twoCopyEdgeWSC.FacetCopy → Fin 2)) =
          {α₀₀, α₁₁, α₀₁, α₁₀} := by
        ext α
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have h0 : α (eF.symm 0) = 0 ∨ α (eF.symm 0) = 1 := by omega
        have h1 : α (eF.symm 1) = 0 ∨ α (eF.symm 1) = 1 := by omega
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exact Or.inl (heq_on α α₀₀ h0 h1)
        · exact Or.inr (Or.inr (Or.inl (heq_on α α₀₁ (by simpa [α₀₁] using h0)
            (by simpa [α₀₁] using h1))))
        · exact Or.inr (Or.inr (Or.inr (heq_on α α₁₀ (by simpa [α₁₀] using h0)
            (by simpa [α₁₀] using h1))))
        · exact Or.inr (Or.inl (heq_on α α₁₁ h0 h1))
      have hne01 : α₀₀ ≠ α₁₁ := fun h ↦ by
        have := congr_fun h (eF.symm 0); simp [α₀₀, α₁₁] at this
      have hne02 : α₀₀ ≠ α₀₁ := fun h ↦ by
        have := congr_fun h (eF.symm 1); simp [α₀₀, α₀₁] at this
      have hne03 : α₀₀ ≠ α₁₀ := fun h ↦ by
        have := congr_fun h (eF.symm 0); simp [α₀₀, α₁₀] at this
      have hne12 : α₁₁ ≠ α₀₁ := fun h ↦ by
        have := congr_fun h (eF.symm 0); simp [α₁₁, α₀₁] at this
      have hne13 : α₁₁ ≠ α₁₀ := fun h ↦ by
        have := congr_fun h (eF.symm 1); simp [α₁₁, α₁₀] at this
      have hne23 : α₀₁ ≠ α₁₀ := fun h ↦ by
        have := congr_fun h (eF.symm 0); simp [α₀₁, α₁₀] at this
      rw [hlist, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · have hpi : Matrix.piIsometry (fun i ↦ Lfac i (twoCopyEdgeWSC.restrict i α₁₀)) =
            Matrix.piIsometry (fun i ↦ Lfac i (twoCopyEdgeWSC.restrict i α₀₁)) := by
          congr 1; funext i; exact hLfac_01 i
        rw [hpi, two_smul ℝ]; abel
      · simp [hne23]
      · simp [hne12, hne13]
      · simp [hne01, hne02, hne03]
    let L := ∑ α : twoCopyEdgeWSC.FacetCopy → Fin 2,
      Matrix.piIsometry (fun i ↦ Lfac i (twoCopyEdgeWSC.restrict i α))
    have hL_row_norm : ∀ k₀ k₁ : Fin 4,
        (∑ τ : Fin 2 → Fin d', L ![k₀, k₁] τ * L ![k₀, k₁] τ) =
          if k₀ = k₁ then 1 else 0 := by
      intro k₀ k₁
      have hjj := congr_fun₂ hρ ![k₀, k₁] ![k₀, k₁]
      rw [diagTensorMatrix_apply, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hjj
      change T ![k₀, k₁] = (L * Lᴴ) ![k₀, k₁] ![k₀, k₁] at hjj
      rw [Matrix.mul_apply] at hjj
      simp only [Matrix.conjTranspose_apply, star_trivial] at hjj
      rw [← hjj]
      dsimp [T]
      by_cases hkk : k₀ = k₁ <;> simp [hkk]
    have hL_zero_off : ∀ k₀ k₁ : Fin 4, k₀ ≠ k₁ → ∀ τ : Fin 2 → Fin d', L ![k₀, k₁] τ = 0 := by
      intro k₀ k₁ hne τ
      have hsum0 := hL_row_norm k₀ k₁
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne] at hsum0
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun t _ ↦ mul_self_nonneg (L ![k₀, k₁] t))).mp hsum0 τ (Finset.mem_univ τ)
      exact mul_self_eq_zero.mp hsq0
    have hL_nz_diag : ∀ k : Fin 4, ∃ c₀ c₁ : Fin d', L ![k, k] ![c₀, c₁] ≠ 0 := by
      intro k
      have hsum1 := hL_row_norm k k
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hsum1
      by_contra hall
      push Not at hall
      have h0 : (∑ τ : Fin 2 → Fin d', L ![k, k] τ * L ![k, k] τ) = 0 :=
        Finset.sum_eq_zero fun τ _ ↦ by
          have : τ = ![τ 0, τ 1] := by ext i; fin_cases i <;> rfl
          rw [this, hall (τ 0) (τ 1), zero_mul]
      linarith
    choose c₀ c₁ hc_nz using hL_nz_diag
    let αs : Fin 3 → (twoCopyEdgeWSC.FacetCopy → Fin 2) := ![α₀₀, α₁₁, α₀₁]
    let w : Fin 3 → ℝ := ![1, 1, 2]
    let U : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun k x ↦ w x * Lfac 0 (twoCopyEdgeWSC.restrict 0 (αs x)) k (c₀ k)
    let Vm : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of fun x k ↦ Lfac 1 (twoCopyEdgeWSC.restrict 1 (αs x)) k (c₁ k)
    have hUV : U * Vm = Matrix.diagonal (fun k ↦ L ![k, k] ![c₀ k, c₁ k]) := by
      ext k₀ k₁
      rw [Matrix.diagonal_apply, Matrix.mul_apply]
      have hLentry : ∀ j₀ j₁ : Fin 4, L ![j₀, j₁] ![c₀ j₀, c₁ j₁] =
          ∑ x : Fin 3, U j₀ x * Vm x j₁ := by
        intro j₀ j₁
        dsimp [L]
        rw [hpart]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.piIsometry_apply, Fin.prod_univ_two,
          Fin.sum_univ_three, U, Vm, Matrix.of_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hw0 : w 0 = 1 := rfl
        have hw1 : w 1 = 1 := rfl
        have hw2 : w 2 = 2 := rfl
        have hα0 : αs 0 = α₀₀ := rfl
        have hα1 : αs 1 = α₁₁ := rfl
        have hα2 : αs 2 = α₀₁ := rfl
        rw [hw0, hw1, hw2, hα0, hα1, hα2]
        ring
      rw [← hLentry k₀ k₁]
      by_cases hkk : k₀ = k₁
      · subst hkk; simp
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hkk]
        exact hL_zero_off k₀ k₁ hkk ![c₀ k₀, c₁ k₁]
    have hrank4 : (Matrix.diagonal (fun k : Fin 4 ↦ L ![k, k] ![c₀ k, c₁ k])).rank = 4 := by
      let D := Matrix.diagonal (fun k : Fin 4 ↦ L ![k, k] ![c₀ k, c₁ k])
      let Dinv := Matrix.diagonal (fun k : Fin 4 ↦ (L ![k, k] ![c₀ k, c₁ k])⁻¹)
      have hmul : D * Dinv = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        ext a b
        rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp [mul_inv_cancel₀ (hc_nz a)]
        · simp [hab]
      have hle := Matrix.rank_mul_le_left D Dinv
      rw [hmul, Matrix.rank_one, Fintype.card_fin] at hle
      exact le_antisymm (Matrix.rank_le_card_height D |>.trans (by simp)) hle
    have hrank_le3 : (U * Vm).rank ≤ 3 :=
      (Matrix.rank_mul_le_left U Vm).trans (Matrix.rank_le_card_width U |>.trans (by simp))
    rw [hUV, hrank4] at hrank_le3
    omega
  exact ⟨twoCopyEdgeWSC, swapCopyAction, T, hnot_ext, hpsd_T, hnot_puri⟩

end Witnesses

end Matrix
