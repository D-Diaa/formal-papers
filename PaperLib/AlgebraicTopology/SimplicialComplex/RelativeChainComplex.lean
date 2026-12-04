module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Homology.ModuleCat.Finrank
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Relative Ordered Simplicial Chain Complexes

For a pair `(L, J)` of abstract simplicial precomplexes (`PreAbstractSimplicialComplex ι`) on a
linearly ordered vertex type `ι` and an associative unital ring `R`, this module constructs the
relative ordered simplicial chain complex `C_*(L, J; R)` together with functoriality under
simplicial pair maps and the canonical comparison isomorphism with
`TauCeti.orderedSimplicialChainComplex` when `L` comes from an `AbstractSimplicialComplex` and
`J = ⊥`:

1. **Relative cells and vertex-tuple chains**: `PreAbstractSimplicialComplex.RelSimplex L J k`
   bundles `k`-dimensional faces in `L \ J`, `PreAbstractSimplicialComplex.RelOrderedChain L J R k`
   forms their free `R`-module, and `PreAbstractSimplicialComplex.tupleRelChain L J R` assigns to
   any `(k + 1)`-tuple of vertices the signed relative basis chain determined by the `0`/`1`
   incidence determinant (vanishing on tuples with repeated vertices or spanning faces in `J` or
   outside `L`).
2. **Alternating relative boundary and chain complex**: `PreAbstractSimplicialComplex.relBoundary`
   satisfies `∂_k ∘ ∂_{k + 1} = 0` and assembles into
   `PreAbstractSimplicialComplex.relOrderedChainComplex L J R`.
3. **Induced chain and homology maps**: Any vertex map carrying faces of `L` into `L'` and faces of
   `J` into `J'` induces `PreAbstractSimplicialComplex.relOrderedChainComplexMap` and, on
   endomorphisms, `PreAbstractSimplicialComplex.relHomologyMap`, depending only on the action of
   the vertex map on `{v : ι | ({v} : Finset ι) ∈ L}`.
4. **Comparison at `J = ⊥`, finiteness, and dimension vanishing**: For an
   `AbstractSimplicialComplex`, `AbstractSimplicialComplex.relOrderedChainComplexBotIso` identifies
   `C_*(K, ⊥; R)` naturally with `TauCeti.orderedSimplicialChainComplex K R`. When `L.faces.Finite`,
   relative chain and homology spaces over any division ring are finite-dimensional, and homology
   vanishes in degrees strictly above `L.dimension`.

## Main declarations

- `PreAbstractSimplicialComplex.RelSimplex`, `PreAbstractSimplicialComplex.RelOrderedChain`,
  `PreAbstractSimplicialComplex.tupleRelChain`
- `PreAbstractSimplicialComplex.relBoundary`,
  `PreAbstractSimplicialComplex.relOrderedChainComplex`
- `PreAbstractSimplicialComplex.relChainMap`,
  `PreAbstractSimplicialComplex.relOrderedChainComplexMap`,
  `PreAbstractSimplicialComplex.relHomologyMap`
- `AbstractSimplicialComplex.relSimplexBotEquivRealizationCell`,
  `AbstractSimplicialComplex.relOrderedChainComplexBotIso`,
  `AbstractSimplicialComplex.relOrderedChainComplexBotIso_naturality`,
  `AbstractSimplicialComplex.trace_orderedSimplicialChainComplexMap_eq_relHomologyMap`
- `PreAbstractSimplicialComplex.finiteDimensional_relHomology`,
  `PreAbstractSimplicialComplex.subsingleton_relHomology_of_dimension_lt`,
  `PreAbstractSimplicialComplex.subsingleton_relHomology_of_le`
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe u v

namespace PreAbstractSimplicialComplex

section RelSimplices

variable {ι : Type u} [LinearOrder ι]

/-- A `k`-dimensional relative simplex of a pair `(L, J)` of abstract simplicial precomplexes: a
face `σ ∈ L` not belonging to `J` with `σ.card = k + 1`. -/
abbrev RelSimplex (L J : PreAbstractSimplicialComplex ι) (k : ℕ) : Type u :=
  {σ : Finset ι // (σ ∈ L ∧ σ ∉ J) ∧ σ.card = k + 1}

omit [LinearOrder ι] in
/-- Two relative `k`-simplices with the same underlying finite vertex set are equal. -/
@[ext]
theorem RelSimplex.ext {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    {σ τ : RelSimplex L J k} (h : σ.1 = τ.1) : σ = τ :=
  Subtype.ext h

/-- The strictly increasing vertex enumeration `Fin (k + 1) ↪ ι` of a relative `k`-simplex. -/
def RelSimplex.vertexEmbedding {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J k) : Fin (k + 1) ↪ ι :=
  (σ.1.orderEmbOfFin σ.2.2).toEmbedding

/-- Explicit unfolding of `RelSimplex.vertexEmbedding`. -/
theorem RelSimplex.vertexEmbedding_def {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J k) :
    σ.vertexEmbedding = (σ.1.orderEmbOfFin σ.2.2).toEmbedding := by
  rfl

/-- The increasing enumeration of a relative simplex is strictly monotone. -/
theorem RelSimplex.strictMono_vertexEmbedding {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J k) : StrictMono σ.vertexEmbedding :=
  (σ.1.orderEmbOfFin σ.2.2).strictMono

/-- Every enumerated vertex of a relative simplex belongs to its underlying face. -/
@[simp]
theorem RelSimplex.vertexEmbedding_mem {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J k) (i : Fin (k + 1)) : σ.vertexEmbedding i ∈ σ.1 :=
  Finset.orderEmbOfFin_mem σ.1 σ.2.2 i

/-- Every enumerated vertex of a relative simplex of `(L, J)` spans a singleton face of `L`. -/
theorem RelSimplex.singleton_vertexEmbedding_mem {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J k) (i : Fin (k + 1)) :
    ({σ.vertexEmbedding i} : Finset ι) ∈ L :=
  L.singleton_mem_of_mem σ.2.1.1 (σ.vertexEmbedding_mem i)

/-- The image of `Finset.univ` under `vertexEmbedding` is the underlying face. -/
@[simp]
theorem RelSimplex.image_vertexEmbedding {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J k) : Finset.univ.image σ.vertexEmbedding = σ.1 :=
  Finset.image_orderEmbOfFin_univ σ.1 σ.2.2

/-- Any injective vertex tuple whose image lies in `L \ J` is a permutation of the increasing
enumeration of a relative simplex of `(L, J)`. -/
theorem RelSimplex.exists_eq_vertexEmbedding_comp {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    {v : Fin (k + 1) → ι} (hv : Function.Injective v)
    (hL : Finset.univ.image v ∈ L) (hJ : Finset.univ.image v ∉ J) :
    ∃ (σ : RelSimplex L J k) (π : Equiv.Perm (Fin (k + 1))),
      v = σ.vertexEmbedding ∘ π := by
  let σ : RelSimplex L J k :=
    ⟨Finset.univ.image v, ⟨hL, hJ⟩, by simp [Finset.card_image_of_injective _ hv]⟩
  have hsort : v ∘ Tuple.sort v = σ.vertexEmbedding := by
    refine Finset.orderEmbOfFin_unique σ.2.2 (fun i ↦ ?_) ?_
    · exact Finset.mem_image_of_mem v (Finset.mem_univ (Tuple.sort v i))
    · have hmono : Monotone (v ∘ Tuple.sort v) := Tuple.monotone_sort v
      have hinj : Function.Injective (v ∘ Tuple.sort v) := hv.comp (Tuple.sort v).injective
      exact hmono.strictMono_of_injective hinj
  refine ⟨σ, (Tuple.sort v).symm, ?_⟩
  rw [← hsort]
  ext i
  simp

/-- The codimension-one face finset obtained by deleting the `j`-th enumerated vertex of `σ`. -/
def RelSimplex.faceSet {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J (k + 1)) (j : Fin (k + 2)) : Finset ι :=
  σ.1.erase (σ.vertexEmbedding j)

/-- Explicit unfolding of `RelSimplex.faceSet`. -/
theorem RelSimplex.faceSet_def {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J (k + 1)) (j : Fin (k + 2)) :
    σ.faceSet j = σ.1.erase (σ.vertexEmbedding j) := by
  rfl

/-- Every deleted-vertex face of `σ ∈ L` belongs to `L`. -/
theorem RelSimplex.faceSet_mem_left {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J (k + 1)) (j : Fin (k + 2)) : σ.faceSet j ∈ L := by
  have hcard : (σ.faceSet j).card = k + 1 := by
    rw [RelSimplex.faceSet_def, Finset.card_erase_of_mem (σ.vertexEmbedding_mem j), σ.2.2]
    omega
  exact (L.isRelLowerSet_faces σ.2.1.1).2 (Finset.erase_subset _ _)
    (Finset.card_pos.mp (by omega))

/-- Every deleted-vertex face of a relative `(k + 1)`-simplex has cardinality `k + 1`. -/
theorem RelSimplex.faceSet_card {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J (k + 1)) (j : Fin (k + 2)) : (σ.faceSet j).card = k + 1 := by
  rw [RelSimplex.faceSet_def, Finset.card_erase_of_mem (σ.vertexEmbedding_mem j), σ.2.2]
  omega

/-- Deleting distinct enumerated vertices yields distinct faces. -/
theorem RelSimplex.faceSet_injective {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J (k + 1)) : Function.Injective σ.faceSet := by
  intro i j hij
  exact σ.vertexEmbedding.injective
    ((Finset.erase_inj σ.1 (σ.vertexEmbedding_mem i)).mp hij)

end RelSimplices

section RelativeChains

variable {ι : Type u} [LinearOrder ι]

/-- Ordered relative simplicial `k`-chains of `(L, J)` with coefficients in `R`: finitely supported
formal `R`-linear combinations of `k`-simplices in `L \ J`. -/
abbrev RelOrderedChain (L J : PreAbstractSimplicialComplex ι) (R : Type v) [Semiring R]
    (k : ℕ) : Type (max u v) :=
  RelSimplex L J k →₀ R

private def relIncidence {L J : PreAbstractSimplicialComplex ι} {m k : ℕ}
    (v : Fin m → ι) (τ : RelSimplex L J k) : Matrix (Fin m) (Fin (k + 1)) ℤ :=
  Matrix.of fun i p ↦ if v i = τ.vertexEmbedding p then 1 else 0

private lemma relIncidence_comp_perm {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (v : Fin (k + 1) → ι) (π : Equiv.Perm (Fin (k + 1))) (τ : RelSimplex L J k) :
    relIncidence (v ∘ π) τ = (relIncidence v τ).submatrix π id := by
  ext i p
  simp [relIncidence]

private lemma injective_of_det_relIncidence_ne_zero {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    {v : Fin (k + 1) → ι} {τ : RelSimplex L J k} (h : (relIncidence v τ).det ≠ 0) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  exact h (Matrix.det_zero_of_row_eq hne (funext fun p ↦ by simp [relIncidence, hij]))

private lemma image_eq_of_det_relIncidence_ne_zero {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    {v : Fin (k + 1) → ι} {τ : RelSimplex L J k} (h : (relIncidence v τ).det ≠ 0) :
    Finset.univ.image v = τ.1 := by
  have hmem : ∀ i, v i ∈ τ.1 := fun i ↦ by
    by_contra hi
    refine h (Matrix.det_eq_zero_of_row_eq_zero i fun p ↦ ?_)
    have hp : v i ≠ τ.vertexEmbedding p := fun hp ↦ hi (hp ▸ τ.vertexEmbedding_mem p)
    simp [relIncidence, hp]
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i
  · rw [τ.2.2, Finset.card_image_of_injective _ (injective_of_det_relIncidence_ne_zero h),
      Finset.card_univ, Fintype.card_fin]

private lemma det_relIncidence_vertexEmbedding {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ τ : RelSimplex L J k) :
    (relIncidence σ.vertexEmbedding τ).det = if σ = τ then 1 else 0 := by
  split_ifs with hστ
  · subst hστ
    have h1 : relIncidence σ.vertexEmbedding σ = 1 := by
      ext i p
      simp [relIncidence, Matrix.one_apply, σ.vertexEmbedding.injective.eq_iff]
    rw [h1, Matrix.det_one]
  · by_contra h
    exact hστ (RelSimplex.ext ((σ.image_vertexEmbedding).symm.trans
      (image_eq_of_det_relIncidence_ne_zero h)))

variable (R : Type v) [Ring R]

/-- The ordered relative chain in `C_k(L, J; R)` associated to a vertex tuple
`v : Fin (k + 1) → ι`. It vanishes when `v` repeats a vertex or spans a face in `J` or outside
`L`, and otherwise equals the spanned relative simplex scaled by the sign of the sorting
permutation. -/
def tupleRelChain (L J : PreAbstractSimplicialComplex ι) {k : ℕ} (v : Fin (k + 1) → ι) :
    RelOrderedChain L J R k :=
  ofSupportFinite (fun τ ↦ ((relIncidence v τ).det : R)) <| by
    refine Set.Subsingleton.finite fun σ hσ τ hτ ↦ RelSimplex.ext ?_
    have hσ' : (relIncidence v σ).det ≠ 0 := fun h ↦ hσ (by simp [h])
    have hτ' : (relIncidence v τ).det ≠ 0 := fun h ↦ hτ (by simp [h])
    exact (image_eq_of_det_relIncidence_ne_zero hσ').symm.trans
      (image_eq_of_det_relIncidence_ne_zero hτ')

variable {R}

private lemma tupleRelChain_apply (L J : PreAbstractSimplicialComplex ι) {k : ℕ}
    (v : Fin (k + 1) → ι) (τ : RelSimplex L J k) :
    tupleRelChain R L J v τ = ((relIncidence v τ).det : R) :=
  congrFun ofSupportFinite_coe τ

/-- The relative chain of the increasing vertex enumeration of a simplex `σ` is `single σ 1`. -/
@[simp]
theorem tupleRelChain_vertexEmbedding {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J k) :
    tupleRelChain R L J σ.vertexEmbedding = single σ 1 := by
  ext τ
  rw [tupleRelChain_apply, det_relIncidence_vertexEmbedding, single_apply]
  split_ifs <;> simp

/-- Permuting a vertex tuple scales its relative chain by the sign of the permutation. -/
theorem tupleRelChain_comp_perm (L J : PreAbstractSimplicialComplex ι) {k : ℕ}
    (v : Fin (k + 1) → ι) (π : Equiv.Perm (Fin (k + 1))) :
    tupleRelChain R L J (v ∘ π) = Equiv.Perm.sign π • tupleRelChain R L J v := by
  ext τ
  simp [tupleRelChain_apply, relIncidence_comp_perm, Matrix.det_permute, Units.smul_def]

/-- The relative chain of a non-injective vertex tuple vanishes. -/
@[simp]
theorem tupleRelChain_eq_zero_of_not_injective (L J : PreAbstractSimplicialComplex ι) {k : ℕ}
    {v : Fin (k + 1) → ι} (hv : ¬ Function.Injective v) :
    tupleRelChain R L J v = 0 := by
  ext τ
  rw [tupleRelChain_apply, Finsupp.zero_apply]
  by_contra h
  exact hv (injective_of_det_relIncidence_ne_zero fun h' ↦ h (by rw [h', Int.cast_zero]))

/-- The relative chain of a vertex tuple whose image lies in `J` vanishes. -/
@[simp]
theorem tupleRelChain_eq_zero_of_image_mem (L J : PreAbstractSimplicialComplex ι) {k : ℕ}
    {v : Fin (k + 1) → ι} (hv : Finset.univ.image v ∈ J) :
    tupleRelChain R L J v = 0 := by
  ext τ
  rw [tupleRelChain_apply, Finsupp.zero_apply]
  by_contra h
  have himg := image_eq_of_det_relIncidence_ne_zero fun h' ↦ h (by rw [h', Int.cast_zero])
  exact τ.2.1.2 (himg ▸ hv)

/-- The relative chain of a vertex tuple whose image does not lie in `L` vanishes. -/
@[simp]
theorem tupleRelChain_eq_zero_of_image_notMem (L J : PreAbstractSimplicialComplex ι) {k : ℕ}
    {v : Fin (k + 1) → ι} (hv : Finset.univ.image v ∉ L) :
    tupleRelChain R L J v = 0 := by
  ext τ
  rw [tupleRelChain_apply, Finsupp.zero_apply]
  by_contra h
  have himg := image_eq_of_det_relIncidence_ne_zero fun h' ↦ h (by rw [h', Int.cast_zero])
  exact hv (himg ▸ τ.2.1.1)

variable (R) in
/-- Alternating boundary of a single relative `(k + 1)`-simplex `σ` in `C_k(L, J; R)`:
codimension-one faces landing in `J` vanish automatically via `tupleRelChain`. -/
def relBoundaryCell {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J (k + 1)) : RelOrderedChain L J R k :=
  ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) • tupleRelChain R L J (σ.vertexEmbedding ∘ j.succAbove)

/-- Explicit formula for `relBoundaryCell`. -/
theorem relBoundaryCell_def {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J (k + 1)) :
    relBoundaryCell R σ =
      ∑ j : Fin (k + 2),
        (-1 : R) ^ (j : ℕ) • tupleRelChain R L J (σ.vertexEmbedding ∘ j.succAbove) := by
  rfl

private lemma image_vertexEmbedding_comp_succAbove {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (σ : RelSimplex L J (k + 1)) (j : Fin (k + 2)) :
    Finset.univ.image (σ.vertexEmbedding ∘ j.succAbove) = σ.faceSet j := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and,
    RelSimplex.faceSet_def, Finset.mem_erase]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨fun h ↦ j.succAbove_ne i (σ.vertexEmbedding.injective h),
      σ.vertexEmbedding_mem (j.succAbove i)⟩
  · rintro ⟨hne, hx⟩
    have hx' : x ∈ Finset.univ.image σ.vertexEmbedding := by
      simpa only [RelSimplex.image_vertexEmbedding] using hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
    have hij : i ≠ j := fun h ↦ hne (congrArg σ.vertexEmbedding h)
    obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq (x := i) (y := j) hij
    exact ⟨p, congrArg σ.vertexEmbedding hp⟩

private def relBoundaryIncidence {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (v : Fin (k + 2) → ι) (τ : RelSimplex L J k) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
  Matrix.of fun i ↦ (Fin.cons 1 fun p ↦ relIncidence v τ i p : Fin (k + 2) → ℤ)

private lemma det_relBoundaryIncidence {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (v : Fin (k + 2) → ι) (τ : RelSimplex L J k) :
    (relBoundaryIncidence v τ).det =
      ∑ j : Fin (k + 2), (-1) ^ (j : ℕ) * (relIncidence (v ∘ j.succAbove) τ).det := by
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (relBoundaryIncidence v τ).submatrix j.succAbove Fin.succ =
      relIncidence (v ∘ j.succAbove) τ := by
    ext a p
    simp [relBoundaryIncidence, relIncidence]
  rw [h]
  simp [relBoundaryIncidence]

private lemma det_relBoundaryIncidence_comp_perm {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    (v : Fin (k + 2) → ι) (π : Equiv.Perm (Fin (k + 2))) (τ : RelSimplex L J k) :
    (relBoundaryIncidence (v ∘ π) τ).det =
      Equiv.Perm.sign π * (relBoundaryIncidence v τ).det := by
  have h : relBoundaryIncidence (v ∘ π) τ = (relBoundaryIncidence v τ).submatrix π id := by
    ext i p
    simp [relBoundaryIncidence, relIncidence]
  rw [h, Matrix.det_permute, Int.cast_id]

private lemma det_relBoundaryIncidence_of_not_injective {L J : PreAbstractSimplicialComplex ι}
    {k : ℕ} {v : Fin (k + 2) → ι} (hv : ¬ Function.Injective v) (τ : RelSimplex L J k) :
    (relBoundaryIncidence v τ).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, v i = v j ∧ i ≠ j := by
    simpa [Function.Injective] using hv
  exact Matrix.det_zero_of_row_eq hne
    (funext fun p ↦ by simp [relBoundaryIncidence, relIncidence, hij])

private lemma sum_tupleRelChain_comp_succAbove_apply (L J : PreAbstractSimplicialComplex ι) {k : ℕ}
    (v : Fin (k + 2) → ι) (τ : RelSimplex L J k) :
    (∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) • tupleRelChain R L J (v ∘ j.succAbove)) τ =
      ((relBoundaryIncidence v τ).det : R) := by
  simp [det_relBoundaryIncidence, Finset.sum_apply', tupleRelChain_apply]

variable (R) in
/-- Ordered relative boundary operator `C_{k + 1}(L, J; R) →ₗ[R] C_k(L, J; R)`. -/
def relBoundary (L J : PreAbstractSimplicialComplex ι) (k : ℕ) :
    RelOrderedChain L J R (k + 1) →ₗ[R] RelOrderedChain L J R k :=
  linearCombination R (relBoundaryCell R)

/-- Explicit unfolding of `relBoundary`. -/
theorem relBoundary_def (L J : PreAbstractSimplicialComplex ι) (k : ℕ) :
    relBoundary R L J k = linearCombination R (relBoundaryCell R) := by
  rfl

/-- Evaluation of `relBoundary` on a basis chain `single σ a`. -/
@[simp]
theorem relBoundary_single {L J : PreAbstractSimplicialComplex ι} (k : ℕ)
    (σ : RelSimplex L J (k + 1)) (a : R) :
    relBoundary R L J k (single σ a) = a • relBoundaryCell R σ := by
  rw [relBoundary_def, linearCombination_single]

/-- The relative boundary of the chain of a vertex tuple spanning a face in `L` equals the
alternating sum of the relative chains of its deleted-entry tuples. -/
theorem relBoundary_tupleRelChain {L J : PreAbstractSimplicialComplex ι} {k : ℕ}
    {v : Fin (k + 2) → ι} (hvL : Finset.univ.image v ∈ L) :
    relBoundary R L J k (tupleRelChain R L J v) =
      ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) • tupleRelChain R L J (v ∘ j.succAbove) := by
  by_cases hinj : Function.Injective v
  · by_cases hvJ : Finset.univ.image v ∈ J
    · rw [tupleRelChain_eq_zero_of_image_mem L J hvJ, map_zero]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjJ : Finset.univ.image (v ∘ j.succAbove) ∈ J := by
        refine (J.isRelLowerSet_faces hvJ).2 ?_ ?_
        · intro x hx
          obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image_of_mem v (Finset.mem_univ (j.succAbove p))
        · exact ⟨v (j.succAbove 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      rw [tupleRelChain_eq_zero_of_image_mem L J hjJ, smul_zero]
    · obtain ⟨σ, π, rfl⟩ := RelSimplex.exists_eq_vertexEmbedding_comp hinj hvL hvJ
      have hσ : relBoundary R L J k (single σ 1) = ∑ j : Fin (k + 2),
          (-1 : R) ^ (j : ℕ) • tupleRelChain R L J (σ.vertexEmbedding ∘ j.succAbove) := by
        rw [relBoundary_single, one_smul, relBoundaryCell_def]
      ext τ
      rw [tupleRelChain_comp_perm, tupleRelChain_vertexEmbedding, Units.smul_def, map_zsmul, hσ,
        Finsupp.smul_apply, sum_tupleRelChain_comp_succAbove_apply,
        sum_tupleRelChain_comp_succAbove_apply, det_relBoundaryIncidence_comp_perm]
      simp
  · rw [tupleRelChain_eq_zero_of_not_injective L J hinj, map_zero]
    ext τ
    simp [sum_tupleRelChain_comp_succAbove_apply, det_relBoundaryIncidence_of_not_injective hinj]

variable (R) in
/-- Square-zero identity `∂_k ∘ ∂_{k + 1} = 0` on `RelOrderedChain L J R`. -/
theorem relBoundary_comp_relBoundary (L J : PreAbstractSimplicialComplex ι) (k : ℕ) :
    relBoundary R L J k ∘ₗ relBoundary R L J (k + 1) = 0 := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearMap.zero_apply,
    relBoundary_single, one_smul, relBoundaryCell_def, map_sum]
  have hsmul : ∀ (j : Fin (k + 3)) (c : RelOrderedChain L J R (k + 1)),
      relBoundary R L J k ((-1 : R) ^ (j : ℕ) • c) =
        (-1 : R) ^ (j : ℕ) • relBoundary R L J k c :=
    fun j c ↦ map_smul (relBoundary R L J k) ((-1 : R) ^ (j : ℕ)) c
  simp_rw [hsmul]
  have hmem : ∀ j : Fin (k + 3),
      Finset.univ.image (σ.vertexEmbedding ∘ j.succAbove) ∈ L := fun j ↦ by
    rw [image_vertexEmbedding_comp_succAbove]
    exact σ.faceSet_mem_left j
  have hstep : ∀ j : Fin (k + 3),
      relBoundary R L J k (tupleRelChain R L J (σ.vertexEmbedding ∘ j.succAbove)) =
        ∑ p : Fin (k + 2),
          (-1 : R) ^ (p : ℕ) •
            tupleRelChain R L J ((σ.vertexEmbedding ∘ j.succAbove) ∘ p.succAbove) :=
    fun j ↦ relBoundary_tupleRelChain (hmem j)
  simp_rw [hstep, Finset.smul_sum]
  have hident := TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ tupleRelChain R L J ((σ.vertexEmbedding ∘ i.succAbove) ∘ j.succAbove))
    fun i j hij ↦ by
      congr 1
      ext p
      have hfin := Fin.succAbove_succAbove_succAbove_predAbove i.castSucc j p
      rw [Fin.succAbove_castSucc_of_le i j hij, Fin.predAbove_castSucc_of_le j i hij] at hfin
      exact congrArg σ.vertexEmbedding hfin
  simp_rw [← Int.cast_smul_eq_zsmul R] at hident
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.smul_sum] using hident

variable (R) in
/-- The relative ordered simplicial chain complex `C_*(L, J; R)` as an `ℕ`-indexed chain complex
in `ModuleCat.{max u v} R`. -/
def relOrderedChainComplex (L J : PreAbstractSimplicialComplex ι) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of R (RelOrderedChain L J R k))
    (fun k ↦ ModuleCat.ofHom (relBoundary R L J k)) fun k ↦ by
      rw [← ModuleCat.ofHom_comp, relBoundary_comp_relBoundary]
      rfl

variable (R) in
/-- Degree-`k` object of `relOrderedChainComplex R L J`. -/
@[simp]
theorem relOrderedChainComplex_X (L J : PreAbstractSimplicialComplex ι) (k : ℕ) :
    (relOrderedChainComplex R L J).X k = ModuleCat.of R (RelOrderedChain L J R k) := by
  rfl

variable (R) in
/-- Differential `(k + 1) → k` of `relOrderedChainComplex R L J`. -/
@[simp]
theorem relOrderedChainComplex_d (L J : PreAbstractSimplicialComplex ι) (k : ℕ) :
    (relOrderedChainComplex R L J).d (k + 1) k =
      eqToHom (relOrderedChainComplex_X R L J (k + 1)) ≫
        ModuleCat.ofHom (relBoundary R L J k) ≫
          eqToHom (relOrderedChainComplex_X R L J k).symm := by
  simp only [relOrderedChainComplex, ChainComplex.of_d]
  rfl

end RelativeChains

section InducedMaps

variable {ι κ τ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
variable (R : Type v) [Ring R]

/-- Induced `R`-linear map on relative `k`-chains `C_k(L, J; R) →ₗ[R] C_k(L', J'; R)` associated to
a vertex map `g : ι → κ`. -/
def relChainMap (L J : PreAbstractSimplicialComplex ι) (L' J' : PreAbstractSimplicialComplex κ)
    (g : ι → κ) (k : ℕ) :
    RelOrderedChain L J R k →ₗ[R] RelOrderedChain L' J' R k :=
  linearCombination R fun σ ↦ tupleRelChain R L' J' (g ∘ σ.vertexEmbedding)

variable {R}

/-- Explicit unfolding of `relChainMap`. -/
theorem relChainMap_def (L J : PreAbstractSimplicialComplex ι)
    (L' J' : PreAbstractSimplicialComplex κ) (g : ι → κ) (k : ℕ) :
    relChainMap R L J L' J' g k =
      linearCombination R fun σ ↦ tupleRelChain R L' J' (g ∘ σ.vertexEmbedding) := by
  rfl

/-- Action of `relChainMap` on a basis chain `single σ a`. -/
@[simp]
theorem relChainMap_single (L J : PreAbstractSimplicialComplex ι)
    (L' J' : PreAbstractSimplicialComplex κ) (g : ι → κ) (k : ℕ)
    (σ : RelSimplex L J k) (a : R) :
    relChainMap R L J L' J' g k (single σ a) =
      a • tupleRelChain R L' J' (g ∘ σ.vertexEmbedding) :=
  linearCombination_single R a σ

/-- Two vertex maps agreeing on all vertices `{v | ({v} : Finset ι) ∈ L}` of `L` induce the exact
same `relChainMap`. -/
theorem relChainMap_congr_eqOn {L J : PreAbstractSimplicialComplex ι}
    {L' J' : PreAbstractSimplicialComplex κ} {g₁ g₂ : ι → κ}
    (h : Set.EqOn g₁ g₂ {v : ι | ({v} : Finset ι) ∈ L}) (k : ℕ) :
    relChainMap R L J L' J' g₁ k = relChainMap R L J L' J' g₂ k := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, relChainMap_single, one_smul]
  congr 1
  ext i
  exact h (σ.singleton_vertexEmbedding_mem i)

/-- Action of `relChainMap` on a vertex-tuple chain `tupleRelChain R L J v` when `g` maps faces of
`J` into `J'`. -/
@[simp]
theorem relChainMap_tupleRelChain {L J : PreAbstractSimplicialComplex ι}
    {L' J' : PreAbstractSimplicialComplex κ} {g : ι → κ}
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J')
    {k : ℕ} {v : Fin (k + 1) → ι} (hvL : Finset.univ.image v ∈ L) :
    relChainMap R L J L' J' g k (tupleRelChain R L J v) = tupleRelChain R L' J' (g ∘ v) := by
  by_cases hinj : Function.Injective v
  · by_cases hvJ : Finset.univ.image v ∈ J
    · rw [tupleRelChain_eq_zero_of_image_mem L J hvJ, map_zero,
        tupleRelChain_eq_zero_of_image_mem L' J']
      rw [← Finset.image_image]
      exact hgJ hvJ
    · obtain ⟨σ, π, rfl⟩ := RelSimplex.exists_eq_vertexEmbedding_comp hinj hvL hvJ
      rw [tupleRelChain_comp_perm, tupleRelChain_vertexEmbedding, Units.smul_def, map_zsmul,
        relChainMap_single, one_smul, ← Function.comp_assoc, tupleRelChain_comp_perm,
        Units.smul_def]
  · rw [tupleRelChain_eq_zero_of_not_injective L J hinj, map_zero,
      tupleRelChain_eq_zero_of_not_injective L' J' fun h ↦ hinj h.of_comp]

variable (R) in
/-- Action of `relChainMap` on the identity vertex map is `LinearMap.id`. -/
@[simp]
theorem relChainMap_id (L J : PreAbstractSimplicialComplex ι) (k : ℕ) :
    relChainMap R L J L J _root_.id k = LinearMap.id := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp

/-- Functoriality of `relChainMap` under composition of simplicial pair maps. -/
theorem relChainMap_comp {L₁ J₁ : PreAbstractSimplicialComplex ι}
    {L₂ J₂ : PreAbstractSimplicialComplex κ} {L₃ J₃ : PreAbstractSimplicialComplex τ}
    {g₁ : ι → κ} {g₂ : κ → τ}
    (hg₁L : ∀ ⦃σ : Finset ι⦄, σ ∈ L₁ → σ.image g₁ ∈ L₂)
    (hg₂J : ∀ ⦃σ : Finset κ⦄, σ ∈ J₂ → σ.image g₂ ∈ J₃) (k : ℕ) :
    relChainMap R L₁ J₁ L₃ J₃ (g₂ ∘ g₁) k =
      relChainMap R L₂ J₂ L₃ J₃ g₂ k ∘ₗ relChainMap R L₁ J₁ L₂ J₂ g₁ k := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  have hσ : Finset.univ.image σ.vertexEmbedding ∈ L₁ :=
    σ.image_vertexEmbedding ▸ σ.2.1.1
  have himg : Finset.univ.image (g₁ ∘ σ.vertexEmbedding) ∈ L₂ := by
    rw [← Finset.image_image]
    exact hg₁L hσ
  simp only [LinearMap.comp_apply, lsingle_apply, relChainMap_single, one_smul,
    relChainMap_tupleRelChain hg₂J himg, Function.comp_assoc]

/-- Commutativity of `relChainMap` with the relative boundary operator. -/
theorem relBoundary_comp_relChainMap {L J : PreAbstractSimplicialComplex ι}
    {L' J' : PreAbstractSimplicialComplex κ} {g : ι → κ}
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L')
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J') (k : ℕ) :
    relBoundary R L' J' k ∘ₗ relChainMap R L J L' J' g (k + 1) =
      relChainMap R L J L' J' g k ∘ₗ relBoundary R L J k := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  have hσ : Finset.univ.image σ.vertexEmbedding ∈ L :=
    σ.image_vertexEmbedding ▸ σ.2.1.1
  have himg : Finset.univ.image (g ∘ σ.vertexEmbedding) ∈ L' := by
    rw [← Finset.image_image]
    exact hgL hσ
  have hsub : ∀ j : Fin (k + 2),
      Finset.univ.image (σ.vertexEmbedding ∘ j.succAbove) ∈ L := fun j ↦ by
    rw [← Finset.image_image]
    refine (L.isRelLowerSet_faces hσ).2 (Finset.image_subset_image fun _ _ ↦ Finset.mem_univ _) ?_
    exact ⟨σ.vertexEmbedding (j.succAbove 0),
      Finset.mem_image_of_mem σ.vertexEmbedding
        (Finset.mem_image_of_mem j.succAbove (Finset.mem_univ 0))⟩
  have hsmul : ∀ (j : Fin (k + 2)) (c : RelOrderedChain L J R k),
      relChainMap R L J L' J' g k ((-1 : R) ^ (j : ℕ) • c) =
        (-1 : R) ^ (j : ℕ) • relChainMap R L J L' J' g k c :=
    fun j c ↦ map_smul (relChainMap R L J L' J' g k) ((-1 : R) ^ (j : ℕ)) c
  simp only [LinearMap.comp_apply, lsingle_apply, relChainMap_single, one_smul,
    relBoundary_tupleRelChain himg, relBoundary_single, relBoundaryCell_def, map_sum,
    Function.comp_assoc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul, relChainMap_tupleRelChain hgJ (hsub j)]

variable (R) in
/-- Chain map `relOrderedChainComplex R L J ⟶ relOrderedChainComplex R L' J'` induced by a vertex
map carrying `L` into `L'` and `J` into `J'`. -/
def relOrderedChainComplexMap {L J : PreAbstractSimplicialComplex ι}
    {L' J' : PreAbstractSimplicialComplex κ} (g : ι → κ)
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L')
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J') :
    relOrderedChainComplex R L J ⟶ relOrderedChainComplex R L' J' where
  f k := eqToHom (relOrderedChainComplex_X R L J k) ≫
    ModuleCat.ofHom (relChainMap R L J L' J' g k) ≫
      eqToHom (relOrderedChainComplex_X R L' J' k).symm
  comm' i j h := by
    subst i
    simp only [relOrderedChainComplex_d, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    congr 1
    simp only [← Category.assoc]
    congr 1
    exact ModuleCat.hom_ext (relBoundary_comp_relChainMap hgL hgJ j)

variable (R) in
/-- Degree-`k` component of `relOrderedChainComplexMap`. -/
@[simp]
theorem relOrderedChainComplexMap_f {L J : PreAbstractSimplicialComplex ι}
    {L' J' : PreAbstractSimplicialComplex κ} (g : ι → κ)
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L')
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J') (k : ℕ) :
    (relOrderedChainComplexMap R g hgL hgJ).f k =
      eqToHom (relOrderedChainComplex_X R L J k) ≫
        ModuleCat.ofHom (relChainMap R L J L' J' g k) ≫
          eqToHom (relOrderedChainComplex_X R L' J' k).symm := by
  rfl

/-- Two vertex maps agreeing on `{v | ({v} : Finset ι) ∈ L}` induce the same
`relOrderedChainComplexMap`. -/
theorem relOrderedChainComplexMap_congr_eqOn {L J : PreAbstractSimplicialComplex ι}
    {L' J' : PreAbstractSimplicialComplex κ} {g₁ g₂ : ι → κ}
    (h : Set.EqOn g₁ g₂ {v : ι | ({v} : Finset ι) ∈ L})
    (hg₁L : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g₁ ∈ L')
    (hg₁J : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g₁ ∈ J')
    (hg₂L : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g₂ ∈ L')
    (hg₂J : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g₂ ∈ J') :
    relOrderedChainComplexMap R g₁ hg₁L hg₁J = relOrderedChainComplexMap R g₂ hg₂L hg₂J := by
  ext k : 1
  simp only [relOrderedChainComplexMap_f, relChainMap_congr_eqOn (R := R) h k]

variable (R) in
/-- The identity vertex map induces the identity chain map on `relOrderedChainComplex R L J`. -/
@[simp]
theorem relOrderedChainComplexMap_id (L J : PreAbstractSimplicialComplex ι) :
    relOrderedChainComplexMap (L := L) (J := J) (L' := L) (J' := J) R _root_.id
      (fun _ h ↦ by simpa using h) (fun _ h ↦ by simpa using h) = 𝟙 _ := by
  ext k : 1
  simp only [relOrderedChainComplexMap_f, relChainMap_id, ModuleCat.ofHom_id, Category.id_comp,
    eqToHom_trans, eqToHom_refl, HomologicalComplex.id_f]

/-- Composition of pair maps induces composition of relative chain maps. -/
theorem relOrderedChainComplexMap_comp {L₁ J₁ : PreAbstractSimplicialComplex ι}
    {L₂ J₂ : PreAbstractSimplicialComplex κ} {L₃ J₃ : PreAbstractSimplicialComplex τ}
    {g₁ : ι → κ} {g₂ : κ → τ}
    (hg₁L : ∀ ⦃σ : Finset ι⦄, σ ∈ L₁ → σ.image g₁ ∈ L₂)
    (hg₁J : ∀ ⦃σ : Finset ι⦄, σ ∈ J₁ → σ.image g₁ ∈ J₂)
    (hg₂L : ∀ ⦃σ : Finset κ⦄, σ ∈ L₂ → σ.image g₂ ∈ L₃)
    (hg₂J : ∀ ⦃σ : Finset κ⦄, σ ∈ J₂ → σ.image g₂ ∈ J₃) :
    relOrderedChainComplexMap R (g₂ ∘ g₁)
        (fun _ h ↦ by simpa only [Finset.image_image] using hg₂L (hg₁L h))
        (fun _ h ↦ by simpa only [Finset.image_image] using hg₂J (hg₁J h)) =
      relOrderedChainComplexMap R g₁ hg₁L hg₁J ≫ relOrderedChainComplexMap R g₂ hg₂L hg₂J := by
  ext k : 1
  simp only [relOrderedChainComplexMap_f, HomologicalComplex.comp_f, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  rw [← Category.assoc, cancel_mono, ← ModuleCat.ofHom_comp]
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_ofHom]
  exact relChainMap_comp hg₁L hg₂J k

variable (R) in
/-- Endomorphism on `H_k(L, J; R)` induced by a vertex map `g` preserving `L` and `J`. -/
def relHomologyMap {L J : PreAbstractSimplicialComplex ι} (g : ι → ι)
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L)
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J) (k : ℕ) :
    Module.End R ((relOrderedChainComplex R L J).homology k) :=
  (HomologicalComplex.homologyMap (relOrderedChainComplexMap R g hgL hgJ) k).hom

variable (R) in
/-- Explicit unfolding of `relHomologyMap`. -/
theorem relHomologyMap_def {L J : PreAbstractSimplicialComplex ι} (g : ι → ι)
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L)
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J) (k : ℕ) :
    relHomologyMap R g hgL hgJ k =
      (HomologicalComplex.homologyMap (relOrderedChainComplexMap R g hgL hgJ) k).hom := by
  rfl

/-- Two vertex maps agreeing on `{v | ({v} : Finset ι) ∈ L}` induce the same `relHomologyMap`. -/
theorem relHomologyMap_congr_eqOn {L J : PreAbstractSimplicialComplex ι}
    {g₁ g₂ : ι → ι} (h : Set.EqOn g₁ g₂ {v : ι | ({v} : Finset ι) ∈ L})
    (hg₁L : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g₁ ∈ L)
    (hg₁J : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g₁ ∈ J)
    (hg₂L : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g₂ ∈ L)
    (hg₂J : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g₂ ∈ J) (k : ℕ) :
    relHomologyMap R g₁ hg₁L hg₁J k = relHomologyMap R g₂ hg₂L hg₂J k := by
  rw [relHomologyMap_def, relHomologyMap_def,
    relOrderedChainComplexMap_congr_eqOn h hg₁L hg₁J hg₂L hg₂J]

variable (R) in
/-- The identity vertex map induces the identity endomorphism on `H_k(L, J; R)`. -/
@[simp]
theorem relHomologyMap_id (L J : PreAbstractSimplicialComplex ι) (k : ℕ) :
    relHomologyMap (L := L) (J := J) R _root_.id
      (fun _ h ↦ by simpa using h) (fun _ h ↦ by simpa using h) k = 1 := by
  rw [relHomologyMap_def, relOrderedChainComplexMap_id, HomologicalComplex.homologyMap_id,
    ModuleCat.hom_id, Module.End.one_eq_id]

private lemma image_iterate_mem_aux {g : ι → ι}
    {C : PreAbstractSimplicialComplex ι} (hg : ∀ ⦃σ : Finset ι⦄, σ ∈ C → σ.image g ∈ C) :
    ∀ (m : ℕ) ⦃σ : Finset ι⦄, σ ∈ C → σ.image (g^[m]) ∈ C
  | 0, _, hσ => by simpa using hσ
  | m + 1, σ, hσ => by
    have hstep : g^[m + 1] = g ∘ g^[m] := Function.iterate_succ' g m
    rw [hstep, ← Finset.image_image]
    exact hg (image_iterate_mem_aux hg m hσ)

variable (R) in
/-- Iterating a pair endomorphism corresponds to taking powers of `relHomologyMap`. -/
theorem relHomologyMap_iterate {L J : PreAbstractSimplicialComplex ι} (g : ι → ι)
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L)
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J) (l k : ℕ)
    (hglL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image (g^[l]) ∈ L)
    (hglJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image (g^[l]) ∈ J) :
    relHomologyMap R (g^[l]) hglL hglJ k = (relHomologyMap R g hgL hgJ k) ^ l := by
  induction l with
  | zero =>
    change relHomologyMap (L := L) (J := J) R _root_.id _ _ k = 1
    simp [relHomologyMap_id]
  | succ l ih =>
    have hprevL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image (g^[l]) ∈ L := image_iterate_mem_aux hgL l
    have hprevJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image (g^[l]) ∈ J := image_iterate_mem_aux hgJ l
    have hcomp : relOrderedChainComplexMap R (g^[l + 1]) hglL hglJ =
        relOrderedChainComplexMap R (g^[l]) hprevL hprevJ ≫
          relOrderedChainComplexMap R g hgL hgJ := by
      have hc := relOrderedChainComplexMap_comp (R := R) hprevL hprevJ hgL hgJ
      convert hc using 2
      exact Function.iterate_succ' g l
    rw [relHomologyMap_def, hcomp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
      pow_succ', ← ih hprevL hprevJ, relHomologyMap_def]
    rfl

variable (R) in
/-- Vertex-set stabilization passes to `relHomologyMap`: if `g^[N + 1]` and `g^[N]` agree on
`{v | ({v} : Finset ι) ∈ L}`, then
`(relHomologyMap R g hgL hgJ k) ^ (N + 1) = (relHomologyMap R g hgL hgJ k) ^ N`. -/
theorem relHomologyMap_pow_succ_eq_of_eqOn_vertices {L J : PreAbstractSimplicialComplex ι}
    {g : ι → ι}
    (hgL : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image g ∈ L)
    (hgJ : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image g ∈ J)
    {N : ℕ} (hstab : Set.EqOn (g^[N + 1]) (g^[N]) {v : ι | ({v} : Finset ι) ∈ L}) (k : ℕ) :
    (relHomologyMap R g hgL hgJ k) ^ (N + 1) = (relHomologyMap R g hgL hgJ k) ^ N := by
  have hL1 : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image (g^[N + 1]) ∈ L :=
    image_iterate_mem_aux hgL (N + 1)
  have hJ1 : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image (g^[N + 1]) ∈ J :=
    image_iterate_mem_aux hgJ (N + 1)
  have hL0 : ∀ ⦃σ : Finset ι⦄, σ ∈ L → σ.image (g^[N]) ∈ L := image_iterate_mem_aux hgL N
  have hJ0 : ∀ ⦃σ : Finset ι⦄, σ ∈ J → σ.image (g^[N]) ∈ J := image_iterate_mem_aux hgJ N
  rw [← relHomologyMap_iterate R g hgL hgJ (N + 1) k hL1 hJ1,
    ← relHomologyMap_iterate R g hgL hgJ N k hL0 hJ0]
  exact relHomologyMap_congr_eqOn hstab hL1 hJ1 hL0 hJ0 k

end InducedMaps

section FinitenessAndDimension

variable {ι : Type u} [LinearOrder ι]

omit [LinearOrder ι] in
/-- If `L` has finitely many faces, `RelSimplex L J k` is finite in every degree `k`. -/
theorem finite_relSimplex_of_finite {L J : PreAbstractSimplicialComplex ι} (hL : L.faces.Finite)
    (k : ℕ) : Finite (RelSimplex L J k) := by
  have : Finite L.faces := hL.to_subtype
  refine Finite.of_injective (fun σ : RelSimplex L J k ↦ (⟨σ.1, σ.2.1.1⟩ : L.faces))
    fun σ τ h ↦ RelSimplex.ext (congrArg (fun x : L.faces ↦ x.1) h)

omit [LinearOrder ι] in
/-- If `L` has finitely many faces, `RelOrderedChain L J 𝔽 k` is finite-dimensional over any
division ring `𝔽`. -/
theorem finiteDimensional_relOrderedChain (𝔽 : Type v) [DivisionRing 𝔽]
    {L J : PreAbstractSimplicialComplex ι} (hL : L.faces.Finite) (k : ℕ) :
    FiniteDimensional 𝔽 (RelOrderedChain L J 𝔽 k) := by
  have : Finite (RelSimplex L J k) := finite_relSimplex_of_finite hL k
  infer_instance

/-- If `L` has finitely many faces, `H_k(L, J; 𝔽)` is finite-dimensional over any field `𝔽`. -/
theorem finiteDimensional_relHomology (𝔽 : Type v) [Field 𝔽]
    {L J : PreAbstractSimplicialComplex ι} (hL : L.faces.Finite) (k : ℕ) :
    FiniteDimensional 𝔽 ((relOrderedChainComplex 𝔽 L J).homology k) := by
  have : FiniteDimensional 𝔽 ((relOrderedChainComplex 𝔽 L J).X k) :=
    finiteDimensional_relOrderedChain 𝔽 hL k
  let S := (relOrderedChainComplex 𝔽 L J).sc k
  have : FiniteDimensional 𝔽 S.X₂ :=
    ‹FiniteDimensional 𝔽 ((relOrderedChainComplex 𝔽 L J).X k)›
  have : FiniteDimensional 𝔽 S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (FiniteDimensional 𝔽
      (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles))
  exact FiniteDimensional.of_injective S.moduleCatHomologyIso.toLinearEquiv.toLinearMap
    S.moduleCatHomologyIso.toLinearEquiv.injective

omit [LinearOrder ι] in
/-- If `L.dimension ≤ (n : WithBot ℕ∞)`, `RelSimplex L J k` is empty for `n < k`. -/
theorem isEmpty_relSimplex_of_dimension_lt {L J : PreAbstractSimplicialComplex ι} {n k : ℕ}
    (hdim : L.dimension ≤ (n : WithBot ℕ∞)) (hk : n < k) : IsEmpty (RelSimplex L J k) := by
  refine ⟨fun σ ↦ ?_⟩
  have hle : ((σ.1.card - 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
    (PreAbstractSimplicialComplex.le_dimension σ.2.1.1).trans hdim
  have hnat : σ.1.card - 1 ≤ n := by exact_mod_cast hle
  omega

/-- If `L.dimension ≤ (n : WithBot ℕ∞)`, `H_k(L, J; R)` is a subsingleton for `n < k`. -/
theorem subsingleton_relHomology_of_dimension_lt (R : Type v) [Ring R]
    {L J : PreAbstractSimplicialComplex ι} {n k : ℕ}
    (hdim : L.dimension ≤ (n : WithBot ℕ∞)) (hk : n < k) :
    Subsingleton ((relOrderedChainComplex R L J).homology k) := by
  have : IsEmpty (RelSimplex L J k) := isEmpty_relSimplex_of_dimension_lt hdim hk
  let S := (relOrderedChainComplex R L J).sc k
  have : Subsingleton S.X₂ :=
    inferInstanceAs (Subsingleton (RelOrderedChain L J R k))
  have : Subsingleton S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (Subsingleton (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles))
  exact S.moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton

/-- Whenever `L ≤ J`, `RelSimplex L J k` is empty and `H_k(L, J; R)` is a subsingleton. -/
theorem subsingleton_relHomology_of_le (R : Type v) [Ring R]
    {L J : PreAbstractSimplicialComplex ι} (hLJ : L ≤ J) (k : ℕ) :
    Subsingleton ((relOrderedChainComplex R L J).homology k) := by
  have : IsEmpty (RelSimplex L J k) := ⟨fun σ ↦ σ.2.1.2 (hLJ σ.2.1.1)⟩
  let S := (relOrderedChainComplex R L J).sc k
  have : Subsingleton S.X₂ :=
    inferInstanceAs (Subsingleton (RelOrderedChain L J R k))
  have : Subsingleton S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (Subsingleton (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles))
  exact S.moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton

end FinitenessAndDimension

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]

omit [LinearOrder ι] in
/-- Canonical bijection between relative `n`-simplices of `(K.toPreAbstractSimplicialComplex, ⊥)`
and `n`-dimensional cells `K.RealizationCell n` of an abstract simplicial complex `K`. -/
def relSimplexBotEquivRealizationCell (K : AbstractSimplicialComplex ι) (n : ℕ) :
    K.toPreAbstractSimplicialComplex.RelSimplex ⊥ n ≃ K.RealizationCell n where
  toFun σ := ⟨⟨σ.1, σ.2.1.1⟩, σ.2.2⟩
  invFun c := ⟨c.1.1, ⟨c.1.2, fun h ↦ False.elim h⟩, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `relSimplexBotEquivRealizationCell` preserves the underlying increasing vertex enumeration
function `Fin (n + 1) → ι`. -/
theorem coe_vertexEmbedding_relSimplexBotEquiv (K : AbstractSimplicialComplex ι) {n : ℕ}
    (σ : K.toPreAbstractSimplicialComplex.RelSimplex ⊥ n) :
    ⇑(relSimplexBotEquivRealizationCell K n σ).vertexEmbedding = ⇑σ.vertexEmbedding := by
  refine Finset.orderEmbOfFin_unique σ.2.2 ?_
    (relSimplexBotEquivRealizationCell K n σ).strictMono_vertexEmbedding
  intro i
  exact (relSimplexBotEquivRealizationCell K n σ).vertexEmbedding_mem i

/-- `relSimplexBotEquivRealizationCell` preserves increasing vertex embeddings
`Fin (n + 1) ↪ ι`. -/
@[simp]
theorem vertexEmbedding_relSimplexBotEquiv (K : AbstractSimplicialComplex ι) {n : ℕ}
    (σ : K.toPreAbstractSimplicialComplex.RelSimplex ⊥ n) :
    (relSimplexBotEquivRealizationCell K n σ).vertexEmbedding = σ.vertexEmbedding :=
  DFunLike.ext' (coe_vertexEmbedding_relSimplexBotEquiv K σ)

private def relChainBotLinearEquiv (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (n : ℕ) :
    K.toPreAbstractSimplicialComplex.RelOrderedChain ⊥ R n ≃ₗ[R]
      TauCeti.OrderedSimplicialChain K R n :=
  Finsupp.domLCongr (relSimplexBotEquivRealizationCell K n)

private lemma relChainBotLinearEquiv_tupleRelChain (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] {n : ℕ} (v : Fin (n + 1) → ι) :
    relChainBotLinearEquiv K R n
        (PreAbstractSimplicialComplex.tupleRelChain R K.toPreAbstractSimplicialComplex ⊥ v) =
      TauCeti.OrderedSimplicialChain.tupleChain (K := K) R v := by
  by_cases hinj : Function.Injective v
  · by_cases hvK : Finset.univ.image v ∈ K.toPreAbstractSimplicialComplex
    · obtain ⟨σ, π, rfl⟩ := PreAbstractSimplicialComplex.RelSimplex.exists_eq_vertexEmbedding_comp
        (L := K.toPreAbstractSimplicialComplex) (J := ⊥) hinj hvK (fun h ↦ False.elim h)
      rw [PreAbstractSimplicialComplex.tupleRelChain_comp_perm,
        PreAbstractSimplicialComplex.tupleRelChain_vertexEmbedding, Units.smul_def, map_zsmul]
      have hsingle : relChainBotLinearEquiv K R n (single σ 1) =
          single (relSimplexBotEquivRealizationCell K n σ) 1 := by
        simp [relChainBotLinearEquiv]
      rw [hsingle, ← coe_vertexEmbedding_relSimplexBotEquiv K σ,
        TauCeti.OrderedSimplicialChain.tupleChain_comp_perm,
        TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding, Units.smul_def]
    · rw [PreAbstractSimplicialComplex.tupleRelChain_eq_zero_of_image_notMem _ _ hvK, map_zero,
        TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem hvK]
  · rw [PreAbstractSimplicialComplex.tupleRelChain_eq_zero_of_not_injective _ _ hinj, map_zero,
      TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]

private lemma relChainBotLinearEquiv_comm_boundary (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    TauCeti.OrderedSimplicialChain.boundary (K := K) R n ∘ₗ
        (relChainBotLinearEquiv K R (n + 1)).toLinearMap =
      (relChainBotLinearEquiv K R n).toLinearMap ∘ₗ
        PreAbstractSimplicialComplex.relBoundary R K.toPreAbstractSimplicialComplex ⊥ n := by
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  have hsingle : relChainBotLinearEquiv K R (n + 1) (single σ 1) =
      single (relSimplexBotEquivRealizationCell K (n + 1) σ) 1 := by
    simp [relChainBotLinearEquiv]
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearEquiv.coe_coe,
    hsingle, PreAbstractSimplicialComplex.relBoundary_single, one_smul,
    PreAbstractSimplicialComplex.relBoundaryCell_def, map_sum,
    TauCeti.OrderedSimplicialChain.boundary_single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, relChainBotLinearEquiv_tupleRelChain]
  congr 1
  change single ((relSimplexBotEquivRealizationCell K (n + 1) σ).face j) 1 =
    TauCeti.OrderedSimplicialChain.tupleChain R (σ.vertexEmbedding ∘ j.succAbove)
  rw [← coe_vertexEmbedding_relSimplexBotEquiv K σ, ← RealizationCell.vertexEmbedding_face,
    TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding]

private def relChainBotComponentIso (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (n : ℕ) :
    (PreAbstractSimplicialComplex.relOrderedChainComplex R K.toPreAbstractSimplicialComplex ⊥).X n
      ≅ (TauCeti.orderedSimplicialChainComplex K R).X n :=
  eqToIso (PreAbstractSimplicialComplex.relOrderedChainComplex_X R
      K.toPreAbstractSimplicialComplex ⊥ n) ≪≫
    (relChainBotLinearEquiv K R n).toModuleIso ≪≫
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X R n)).symm

/-- Canonical isomorphism of chain complexes identifying
`PreAbstractSimplicialComplex.relOrderedChainComplex R K.toPreAbstractSimplicialComplex ⊥` with
`TauCeti.orderedSimplicialChainComplex K R`. -/
def relOrderedChainComplexBotIso (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    PreAbstractSimplicialComplex.relOrderedChainComplex R K.toPreAbstractSimplicialComplex ⊥ ≅
      TauCeti.orderedSimplicialChainComplex K R :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ relChainBotComponentIso K R n)
    fun i j hij ↦ by
      rw [ComplexShape.down_Rel] at hij
      subst hij
      dsimp only [relChainBotComponentIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
      rw [PreAbstractSimplicialComplex.relOrderedChainComplex_d,
        TauCeti.orderedSimplicialChainComplex_d]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      congr 1
      rw [← Category.assoc, ← Category.assoc, cancel_mono]
      apply ModuleCat.hom_ext
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearEquiv.toModuleIso_hom]
      exact relChainBotLinearEquiv_comm_boundary K R j

private lemma relOrderedChainComplexBotIso_hom_f (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] (n : ℕ) :
    (relOrderedChainComplexBotIso K R).hom.f n = (relChainBotComponentIso K R n).hom :=
  rfl

/-- Naturality of `relOrderedChainComplexBotIso` with respect to simplicial maps. -/
theorem relOrderedChainComplexBotIso_naturality {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ} (R : Type v) [Ring R]
    (f : K.toPreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex) :
    (relOrderedChainComplexBotIso K R).hom ≫ TauCeti.orderedSimplicialChainComplexMap R f =
      PreAbstractSimplicialComplex.relOrderedChainComplexMap R f f.map_face'
          (fun _ h ↦ False.elim h) ≫
        (relOrderedChainComplexBotIso L R).hom := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    relOrderedChainComplexBotIso_hom_f, relOrderedChainComplexBotIso_hom_f]
  dsimp only [relChainBotComponentIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
  rw [TauCeti.orderedSimplicialChainComplexMap_f,
    PreAbstractSimplicialComplex.relOrderedChainComplexMap_f]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  rw [← Category.assoc, ← Category.assoc, cancel_mono]
  apply ModuleCat.hom_ext
  refine lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  change TauCeti.OrderedSimplicialChain.map R f n
      (relChainBotLinearEquiv K R n (single σ 1)) =
    relChainBotLinearEquiv L R n
      (PreAbstractSimplicialComplex.relChainMap R K.toPreAbstractSimplicialComplex ⊥
        L.toPreAbstractSimplicialComplex ⊥ f n (single σ 1))
  have hsingle : relChainBotLinearEquiv K R n (single σ 1) =
      single (relSimplexBotEquivRealizationCell K n σ) 1 := by
    simp [relChainBotLinearEquiv]
  rw [hsingle, TauCeti.OrderedSimplicialChain.map_single, one_smul,
    PreAbstractSimplicialComplex.relChainMap_single, one_smul,
    relChainBotLinearEquiv_tupleRelChain, coe_vertexEmbedding_relSimplexBotEquiv]

/-- Over any field `𝔽`, the homology trace of `TauCeti.orderedSimplicialChainComplexMap 𝔽 f`
agrees with the trace of `PreAbstractSimplicialComplex.relHomologyMap 𝔽 f` on `(K, ⊥)`. -/
theorem trace_orderedSimplicialChainComplexMap_eq_relHomologyMap
    {K : AbstractSimplicialComplex ι} (𝔽 : Type v) [Field 𝔽]
    (f : K.toPreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex)
    (k : ℕ) :
    LinearMap.trace 𝔽 ((TauCeti.orderedSimplicialChainComplex K 𝔽).homology k)
        ((HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap 𝔽 f) k).hom) =
      LinearMap.trace 𝔽
        ((PreAbstractSimplicialComplex.relOrderedChainComplex 𝔽
          K.toPreAbstractSimplicialComplex ⊥).homology k)
        (PreAbstractSimplicialComplex.relHomologyMap 𝔽 f f.map_face'
          (fun _ h ↦ False.elim h) k) := by
  let isoC := relOrderedChainComplexBotIso K 𝔽
  let eIso :
      ((PreAbstractSimplicialComplex.relOrderedChainComplex 𝔽
        K.toPreAbstractSimplicialComplex ⊥).homology k) ≅
      ((TauCeti.orderedSimplicialChainComplex K 𝔽).homology k) :=
    { hom := HomologicalComplex.homologyMap isoC.hom k
      inv := HomologicalComplex.homologyMap isoC.inv k
      hom_inv_id := by
        rw [← HomologicalComplex.homologyMap_comp, isoC.hom_inv_id,
          HomologicalComplex.homologyMap_id]
      inv_hom_id := by
        rw [← HomologicalComplex.homologyMap_comp, isoC.inv_hom_id,
          HomologicalComplex.homologyMap_id] }
  let e := eIso.toLinearEquiv
  have hnat := congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ k)
    (relOrderedChainComplexBotIso_naturality 𝔽 f)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hnat
  have hconj : e.conj (PreAbstractSimplicialComplex.relHomologyMap 𝔽 f f.map_face'
      (fun _ h ↦ False.elim h) k) =
      (HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap 𝔽 f) k).hom := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      PreAbstractSimplicialComplex.relHomologyMap_def]
    have hy := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) y
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hy
    exact hy.symm
  rw [← hconj, LinearMap.trace_conj']

end AbstractSimplicialComplex
