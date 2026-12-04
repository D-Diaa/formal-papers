module

public import PaperLib.Optimization.Complementarity.SufficientMatrix

/-!
# LCP Basis Matrices, Complementary Bases, and Basic Pairs

For a finite index type `ι`, this module develops the augmented basis-matrix framework for the
linear complementarity problem `LCP(M, q)` over commutative rings and `ℝ`:

1. **LCP basis matrix and complementary bases**: the `ι × (ι ⊕ ι)` matrix
   `Complementarity.lcpBasisMatrix M = [1 | -M]`, complementary subsets
   (`Complementarity.IsComplementarySubset`), complementary bases
   (`Complementarity.IsComplementaryBasis`), active `z`-index sets (`Complementarity.zIndexSet`),
   canonical coordinate-aligned (`Complementarity.complementarySubmatrix`) and arbitrary-order
   (`Complementarity.orderedComplementarySubmatrix`) basis submatrices, and the exact determinant
   formulas `Complementarity.det_complementarySubmatrix` and
   `Complementarity.det_orderedComplementarySubmatrix` relating `det(G_{•B})` to
   `± (-1) ^ |J| * M.principalMinor J`.
2. **Basic pairs and ordered-basis compatibility**: the basic coordinate vector
   `Complementarity.basicSolVec`, the basic pair `(basicPairW, basicPairZ)`, automatic
   complementarity `Complementarity.basicPairW_mul_basicPairZ`, and inverse compatibility across
   arbitrary column orderings (`Complementarity.orderedComplementarySubmatrix_inv_mulVec`).

## Main declarations

- `Complementarity.lcpBasisMatrix`, `Complementarity.lcpBasisMatrix_def`,
  `Complementarity.lcpBasisMatrix_apply_inl`, `Complementarity.lcpBasisMatrix_apply_inr`,
  `Complementarity.lcpBasisMatrix_map`.
- `Complementarity.IsComplementarySubset`, `Complementarity.isComplementarySubset_def`,
  `Complementarity.isComplementarySubset_iff`, `Complementarity.IsComplementarySubset.card_le`.
- `Complementarity.IsComplementaryBasis`, `Complementarity.isComplementaryBasis_def`,
  `Complementarity.isComplementaryBasis_iff`,
  `Complementarity.IsComplementaryBasis.isComplementarySubset`,
  `Complementarity.IsComplementaryBasis.card_eq`,
  `Complementarity.isComplementaryBasis_iff_isComplementarySubset_and_card`.
- `Complementarity.zIndexSet`, `Complementarity.complementaryCol`,
  `Complementarity.complementaryCol_injective`, `Complementarity.complementarySubmatrix`,
  `Complementarity.complementarySubmatrix_map`, `Complementarity.orderedComplementarySubmatrix`,
  `Complementarity.basisOrderPerm`, `Complementarity.complementaryBasisSign`,
  `Complementarity.det_complementarySubmatrix`,
  `Complementarity.det_orderedComplementarySubmatrix`,
  `Complementarity.complementaryBasisSign_mul_det_orderedComplementarySubmatrix`.
- `Complementarity.basicSolVec`, `Complementarity.basicPairZ`, `Complementarity.basicPairW`,
  `Complementarity.basicPairW_mul_basicPairZ`, `Complementarity.basicPairW_sub_mulVec_basicPairZ`,
  `Complementarity.isLCPSolution_basicPairZ_iff`,
  `Complementarity.orderedComplementarySubmatrix_inv_mulVec`,
  `Complementarity.basicPairZ_eq_ordered_inv_mulVec`,
  `Complementarity.basicPairW_eq_ordered_inv_mulVec`,
  `Complementarity.isLCPSolution_basicPairZ_iff_ordered`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Complementarity

/-! ### LCP Basis Matrix, Complementary Bases, and Determinants -/

section LCPBasisMatrix

variable {ι R S : Type*}

/-- The augmented `ι × (ι ⊕ ι)` LCP basis matrix `[1 | -M]` associated with `M : Matrix ι ι R`,
with `Sum.inl c` indexing the `w`-columns (`1`) and `Sum.inr c` indexing the `z`-columns
(`-M`). -/
def lcpBasisMatrix [DecidableEq ι] [CommRing R] (M : Matrix ι ι R) :
    Matrix ι (ι ⊕ ι) R :=
  Matrix.of fun i j ↦ Sum.elim ((1 : Matrix ι ι R) i) ((-M) i) j

/-- Definitional expansion of `Complementarity.lcpBasisMatrix`. -/
theorem lcpBasisMatrix_def [DecidableEq ι] [CommRing R] (M : Matrix ι ι R) :
    lcpBasisMatrix M = Matrix.of fun i j ↦ Sum.elim ((1 : Matrix ι ι R) i) ((-M) i) j :=
  rfl

/-- Evaluation of `Complementarity.lcpBasisMatrix M` on a `w`-column `Sum.inl c`. -/
@[simp, grind =]
theorem lcpBasisMatrix_apply_inl [DecidableEq ι] [CommRing R] (M : Matrix ι ι R) (i c : ι) :
    lcpBasisMatrix M i (Sum.inl c) = (1 : Matrix ι ι R) i c :=
  rfl

/-- Evaluation of `Complementarity.lcpBasisMatrix M` on a `z`-column `Sum.inr c`. -/
@[simp, grind =]
theorem lcpBasisMatrix_apply_inr [DecidableEq ι] [CommRing R] (M : Matrix ι ι R) (i c : ι) :
    lcpBasisMatrix M i (Sum.inr c) = -M i c :=
  rfl

/-- Entrywise ring homomorphisms commute with `Complementarity.lcpBasisMatrix`. -/
theorem lcpBasisMatrix_map [DecidableEq ι] [CommRing R] [CommRing S] (M : Matrix ι ι R)
    (φ : R →+* S) :
    lcpBasisMatrix (M.map φ) = (lcpBasisMatrix M).map φ := by
  ext i (c | c)
  · by_cases hic : i = c <;> simp [hic]
  · simp

/-- The `Sum.inl c` column of `lcpBasisMatrix M` is the `c`-th standard basis vector. -/
theorem lcpBasisMatrix_col_inl [DecidableEq ι] [CommRing R] (M : Matrix ι ι R) (c : ι) :
    (lcpBasisMatrix M).col (Sum.inl c) = Pi.single c (1 : R) := by
  ext i
  by_cases hic : i = c <;>
    simp [lcpBasisMatrix, hic]

/-- The `Sum.inr c` column of `lcpBasisMatrix M` is `-M.col c`. -/
theorem lcpBasisMatrix_col_inr [DecidableEq ι] [CommRing R] (M : Matrix ι ι R) (c : ι) :
    (lcpBasisMatrix M).col (Sum.inr c) = -M.col c := by
  ext i
  rfl

/-- A subset `S : Finset (ι ⊕ ι)` is **complementary** if for every `i : ι`, `S` does not contain
both `Sum.inl i` and `Sum.inr i`. -/
def IsComplementarySubset (S : Finset (ι ⊕ ι)) : Prop :=
  ∀ i : ι, ¬ (Sum.inl i ∈ S ∧ Sum.inr i ∈ S)

/-- Definitional expansion of `Complementarity.IsComplementarySubset`. -/
theorem isComplementarySubset_def (S : Finset (ι ⊕ ι)) :
    IsComplementarySubset S ↔ ∀ i : ι, ¬ (Sum.inl i ∈ S ∧ Sum.inr i ∈ S) :=
  Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsComplementarySubset`. -/
@[simp, grind =]
theorem isComplementarySubset_iff {S : Finset (ι ⊕ ι)} :
    IsComplementarySubset S ↔ ∀ i : ι, ¬ (Sum.inl i ∈ S ∧ Sum.inr i ∈ S) :=
  Iff.rfl

/-- Any subset of a complementary subset is complementary. -/
theorem IsComplementarySubset.mono {S T : Finset (ι ⊕ ι)} (hT : IsComplementarySubset T)
    (hST : S ⊆ T) : IsComplementarySubset S :=
  fun i ⟨h1, h2⟩ ↦ hT i ⟨hST h1, hST h2⟩

/-- Inserting `Sum.inl i` into a complementary subset not containing `Sum.inr i` preserves
complementarity. -/
theorem IsComplementarySubset.insert_inl [DecidableEq ι] {S : Finset (ι ⊕ ι)}
    (hS : IsComplementarySubset S) {i : ι} (hi : Sum.inr i ∉ S) :
    IsComplementarySubset (insert (Sum.inl i) S) := by
  intro j ⟨h1, h2⟩
  rcases Finset.mem_insert.mp h1 with h1eq | h1S
  · cases h1eq
    rcases Finset.mem_insert.mp h2 with h2eq | h2S
    · cases h2eq
    · exact hi h2S
  · rcases Finset.mem_insert.mp h2 with h2eq | h2S
    · cases h2eq
    · exact hS j ⟨h1S, h2S⟩

/-- Inserting `Sum.inr i` into a complementary subset not containing `Sum.inl i` preserves
complementarity. -/
theorem IsComplementarySubset.insert_inr [DecidableEq ι] {S : Finset (ι ⊕ ι)}
    (hS : IsComplementarySubset S) {i : ι} (hi : Sum.inl i ∉ S) :
    IsComplementarySubset (insert (Sum.inr i) S) := by
  intro j ⟨h1, h2⟩
  rcases Finset.mem_insert.mp h1 with h1eq | h1S
  · cases h1eq
  · rcases Finset.mem_insert.mp h2 with h2eq | h2S
    · cases h2eq
      exact hi h1S
    · exact hS j ⟨h1S, h2S⟩

/-- Every complementary subset of `ι ⊕ ι` has cardinality at most `Fintype.card ι`. -/
theorem IsComplementarySubset.card_le [Fintype ι] {S : Finset (ι ⊕ ι)}
    (hS : IsComplementarySubset S) : S.card ≤ Fintype.card ι := by
  refine Finset.card_le_card_of_injOn (Sum.elim id id) (fun _ _ ↦ Finset.mem_univ _) ?_
  intro a ha b hb hab
  rcases a with i | i <;> rcases b with j | j
  · simp_all
  · simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hab
    subst hab
    exact False.elim (hS i ⟨ha, hb⟩)
  · simp only [Sum.elim_inr, Sum.elim_inl, id_eq] at hab
    subst hab
    exact False.elim (hS i ⟨hb, ha⟩)
  · simp_all

/-- A subset `B : Finset (ι ⊕ ι)` is a **complementary basis** if for every `i : ι`, `B` contains
exactly one of `Sum.inl i` and `Sum.inr i`. -/
def IsComplementaryBasis (B : Finset (ι ⊕ ι)) : Prop :=
  ∀ i : ι, Sum.inl i ∈ B ↔ Sum.inr i ∉ B

/-- Definitional expansion of `Complementarity.IsComplementaryBasis`. -/
theorem isComplementaryBasis_def (B : Finset (ι ⊕ ι)) :
    IsComplementaryBasis B ↔ ∀ i : ι, Sum.inl i ∈ B ↔ Sum.inr i ∉ B :=
  Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsComplementaryBasis`. -/
@[simp, grind =]
theorem isComplementaryBasis_iff {B : Finset (ι ⊕ ι)} :
    IsComplementaryBasis B ↔ ∀ i : ι, Sum.inl i ∈ B ↔ Sum.inr i ∉ B :=
  Iff.rfl

/-- Every complementary basis is a complementary subset. -/
theorem IsComplementaryBasis.isComplementarySubset {B : Finset (ι ⊕ ι)}
    (hB : IsComplementaryBasis B) : IsComplementarySubset B :=
  fun i ⟨h1, h2⟩ ↦ (hB i).mp h1 h2

/-- Every complementary basis of `ι ⊕ ι` has cardinality equal to `Fintype.card ι`. -/
theorem IsComplementaryBasis.card_eq [Fintype ι] {B : Finset (ι ⊕ ι)}
    (hB : IsComplementaryBasis B) : B.card = Fintype.card ι := by
  classical
  have himg : B.image (Sum.elim id id) = Finset.univ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hi : Sum.inr i ∈ B
    · exact ⟨Sum.inr i, hi, rfl⟩
    · exact ⟨Sum.inl i, (hB i).mpr hi, rfl⟩
  rw [← Finset.card_univ, ← himg]
  refine (Finset.card_image_of_injOn ?_).symm
  intro a ha b hb hab
  rcases a with i | i <;> rcases b with j | j
  · simp_all
  · simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hab
    subst hab
    exact False.elim ((hB i).mp ha hb)
  · simp only [Sum.elim_inr, Sum.elim_inl, id_eq] at hab
    subst hab
    exact False.elim ((hB i).mp hb ha)
  · simp_all

/-- A finite subset `B : Finset (ι ⊕ ι)` is a complementary basis if and only if it is
complementary and has cardinality `Fintype.card ι`. -/
theorem isComplementaryBasis_iff_isComplementarySubset_and_card [Fintype ι]
    {B : Finset (ι ⊕ ι)} :
    IsComplementaryBasis B ↔ IsComplementarySubset B ∧ B.card = Fintype.card ι := by
  classical
  refine ⟨fun hB ↦ ⟨hB.isComplementarySubset, hB.card_eq⟩, fun ⟨hcomp, hcard⟩ i ↦ ?_⟩
  have hinj : Set.InjOn (Sum.elim id id) (B : Set (ι ⊕ ι)) := by
    intro a ha b hb hab
    rcases a with r | r <;> rcases b with s | s
    · simp_all
    · simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hab
      subst hab
      exact False.elim (hcomp r ⟨ha, hb⟩)
    · simp only [Sum.elim_inr, Sum.elim_inl, id_eq] at hab
      subst hab
      exact False.elim (hcomp r ⟨hb, ha⟩)
    · simp_all
  have himg : B.image (Sum.elim id id) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, hcard]
  have him : i ∈ B.image (Sum.elim id id) := himg ▸ Finset.mem_univ i
  rcases Finset.mem_image.mp him with ⟨x, hxB, hx⟩
  rcases x with j | j
  · simp only [Sum.elim_inl, id_eq] at hx
    subst hx
    exact ⟨fun _ h2 ↦ hcomp j ⟨hxB, h2⟩, fun _ ↦ hxB⟩
  · simp only [Sum.elim_inr, id_eq] at hx
    subst hx
    exact ⟨fun h1 ↦ False.elim (hcomp j ⟨h1, hxB⟩), fun h2 ↦ False.elim (h2 hxB)⟩

/-- The active `z`-index set `J(B) = {i : ι | Sum.inr i ∈ B}` of `B : Finset (ι ⊕ ι)`. -/
noncomputable def zIndexSet [Fintype ι] (B : Finset (ι ⊕ ι)) : Finset ι :=
  @Finset.filter ι (fun i ↦ Sum.inr i ∈ B) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `Complementarity.zIndexSet`. -/
theorem zIndexSet_def [Fintype ι] (B : Finset (ι ⊕ ι)) :
    zIndexSet B = @Finset.filter ι (fun i ↦ Sum.inr i ∈ B) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `Complementarity.zIndexSet`. -/
@[simp, grind =]
theorem mem_zIndexSet_iff [Fintype ι] {B : Finset (ι ⊕ ι)} {i : ι} :
    i ∈ zIndexSet B ↔ Sum.inr i ∈ B := by
  classical
  simp [zIndexSet]

/-- For a complementary basis `B`, an index `i` is outside `zIndexSet B` if and only if
`Sum.inl i ∈ B`. -/
theorem IsComplementaryBasis.not_mem_zIndexSet_iff [Fintype ι] {B : Finset (ι ⊕ ι)}
    (hB : IsComplementaryBasis B) (i : ι) :
    i ∉ zIndexSet B ↔ Sum.inl i ∈ B := by
  rw [mem_zIndexSet_iff, (hB i).symm]

/-- Canonical column selector `ι → ι ⊕ ι` associated with an active `z`-index set `J : Finset ι`,
sending `i ∈ J` to `Sum.inr i` and `i ∉ J` to `Sum.inl i`. -/
def complementaryCol [DecidableEq ι] (J : Finset ι) (i : ι) : ι ⊕ ι :=
  if i ∈ J then Sum.inr i else Sum.inl i

/-- Definitional expansion of `Complementarity.complementaryCol`. -/
theorem complementaryCol_def [DecidableEq ι] (J : Finset ι) (i : ι) :
    complementaryCol J i = if i ∈ J then Sum.inr i else Sum.inl i :=
  rfl

/-- On `i ∈ J`, `Complementarity.complementaryCol J i = Sum.inr i`. -/
@[simp, grind =]
theorem complementaryCol_apply_mem [DecidableEq ι] {J : Finset ι} {i : ι} (hi : i ∈ J) :
    complementaryCol J i = Sum.inr i := by
  simp [complementaryCol, hi]

/-- On `i ∉ J`, `Complementarity.complementaryCol J i = Sum.inl i`. -/
@[simp, grind =]
theorem complementaryCol_apply_notMem [DecidableEq ι] {J : Finset ι} {i : ι} (hi : i ∉ J) :
    complementaryCol J i = Sum.inl i := by
  simp [complementaryCol, hi]

/-- `Complementarity.complementaryCol J` is injective for every `J : Finset ι`. -/
theorem complementaryCol_injective [DecidableEq ι] (J : Finset ι) :
    Function.Injective (complementaryCol J) := by
  intro i₁ i₂ h
  by_cases h₁ : i₁ ∈ J <;> by_cases h₂ : i₂ ∈ J <;> simp_all [complementaryCol]

/-- For a complementary basis `B`, `complementaryCol (zIndexSet B) i` lies in `B`. -/
theorem IsComplementaryBasis.complementaryCol_mem [Fintype ι] [DecidableEq ι]
    {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B) (i : ι) :
    complementaryCol (zIndexSet B) i ∈ B := by
  by_cases hi : i ∈ zIndexSet B
  · rw [complementaryCol_apply_mem hi]
    exact mem_zIndexSet_iff.mp hi
  · rw [complementaryCol_apply_notMem hi]
    exact (hB.not_mem_zIndexSet_iff i).mp hi

/-- The coordinate-aligned complementary basis submatrix of `lcpBasisMatrix M` determined by the
active `z`-index set `J : Finset ι`. -/
def complementarySubmatrix [DecidableEq ι] [CommRing R] (M : Matrix ι ι R) (J : Finset ι) :
    Matrix ι ι R :=
  (lcpBasisMatrix M).submatrix id (complementaryCol J)

/-- Definitional expansion of `Complementarity.complementarySubmatrix`. -/
theorem complementarySubmatrix_def [DecidableEq ι] [CommRing R] (M : Matrix ι ι R)
    (J : Finset ι) :
    complementarySubmatrix M J = (lcpBasisMatrix M).submatrix id (complementaryCol J) :=
  rfl

/-- Entrywise evaluation of `Complementarity.complementarySubmatrix`. -/
@[simp, grind =]
theorem complementarySubmatrix_apply [DecidableEq ι] [CommRing R] (M : Matrix ι ι R)
    (J : Finset ι) (r c : ι) :
    complementarySubmatrix M J r c = lcpBasisMatrix M r (complementaryCol J c) :=
  rfl

/-- On an active column `c ∈ J`, `complementarySubmatrix M J r c = -M r c`. -/
theorem complementarySubmatrix_apply_mem [DecidableEq ι] [CommRing R] (M : Matrix ι ι R)
    {J : Finset ι} {c : ι} (hc : c ∈ J) (r : ι) :
    complementarySubmatrix M J r c = -M r c := by
  simp [complementarySubmatrix_apply, hc]

/-- On an inactive column `c ∉ J`, `complementarySubmatrix M J r c = (1 : Matrix ι ι R) r c`. -/
theorem complementarySubmatrix_apply_notMem [DecidableEq ι] [CommRing R] (M : Matrix ι ι R)
    {J : Finset ι} {c : ι} (hc : c ∉ J) (r : ι) :
    complementarySubmatrix M J r c = (1 : Matrix ι ι R) r c := by
  simp [complementarySubmatrix_apply, hc]

/-- Entrywise ring homomorphisms commute with `Complementarity.complementarySubmatrix`. -/
theorem complementarySubmatrix_map [DecidableEq ι] [CommRing R] [CommRing S] (M : Matrix ι ι R)
    (J : Finset ι) (φ : R →+* S) :
    complementarySubmatrix (M.map φ) J = (complementarySubmatrix M J).map φ := by
  rw [complementarySubmatrix_def, lcpBasisMatrix_map, Matrix.submatrix_map,
    ← complementarySubmatrix_def]

/-- The basis submatrix of `lcpBasisMatrix M` ordered by an arbitrary column-indexing bijection
`τ : ι ≃ ↥B`. -/
def orderedComplementarySubmatrix [DecidableEq ι] [CommRing R] (M : Matrix ι ι R)
    (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) : Matrix ι ι R :=
  (lcpBasisMatrix M).submatrix id fun c ↦ (τ c).1

/-- Definitional expansion of `Complementarity.orderedComplementarySubmatrix`. -/
theorem orderedComplementarySubmatrix_def [DecidableEq ι] [CommRing R] (M : Matrix ι ι R)
    (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) :
    orderedComplementarySubmatrix M B τ = (lcpBasisMatrix M).submatrix id fun c ↦ (τ c).1 :=
  rfl

/-- Entrywise evaluation of `Complementarity.orderedComplementarySubmatrix`. -/
@[simp, grind =]
theorem orderedComplementarySubmatrix_apply [DecidableEq ι] [CommRing R] (M : Matrix ι ι R)
    (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) (r c : ι) :
    orderedComplementarySubmatrix M B τ r c = lcpBasisMatrix M r (τ c).1 :=
  rfl

/-- Entrywise ring homomorphisms commute with
`Complementarity.orderedComplementarySubmatrix`. -/
theorem orderedComplementarySubmatrix_map [DecidableEq ι] [CommRing R] [CommRing S]
    (M : Matrix ι ι R) (B : Finset (ι ⊕ ι)) (τ : ι ≃ ↥B) (φ : R →+* S) :
    orderedComplementarySubmatrix (M.map φ) B τ =
      (orderedComplementarySubmatrix M B τ).map φ := by
  rw [orderedComplementarySubmatrix_def, lcpBasisMatrix_map, Matrix.submatrix_map,
    ← orderedComplementarySubmatrix_def]

/-- The canonical coordinate-aligned bijection `ι ≃ ↥B` for a complementary basis `B`. -/
noncomputable def canonicalBasisEquiv [Fintype ι] [DecidableEq ι] (B : Finset (ι ⊕ ι))
    (hB : IsComplementaryBasis B) : ι ≃ ↥B where
  toFun i := ⟨complementaryCol (zIndexSet B) i, hB.complementaryCol_mem i⟩
  invFun x := Sum.elim id id x.1
  left_inv i := by by_cases hi : i ∈ zIndexSet B <;> simp [hi]
  right_inv x := by
    rcases x with ⟨y, hy⟩
    rcases y with i | i
    · have hi : i ∉ zIndexSet B := (hB.not_mem_zIndexSet_iff i).mpr hy
      ext
      simp [hi]
    · have hi : i ∈ zIndexSet B := mem_zIndexSet_iff.mpr hy
      ext
      simp [hi]

/-- Evaluation of `Complementarity.canonicalBasisEquiv`. -/
@[simp, grind =]
theorem canonicalBasisEquiv_apply [Fintype ι] [DecidableEq ι] (B : Finset (ι ⊕ ι))
    (hB : IsComplementaryBasis B) (i : ι) :
    (canonicalBasisEquiv B hB i).1 = complementaryCol (zIndexSet B) i :=
  rfl

/-- Evaluation of `(canonicalBasisEquiv B hB).symm`. -/
@[simp, grind =]
theorem canonicalBasisEquiv_symm_apply [Fintype ι] [DecidableEq ι] (B : Finset (ι ⊕ ι))
    (hB : IsComplementaryBasis B) (x : ↥B) :
    (canonicalBasisEquiv B hB).symm x = Sum.elim id id x.1 :=
  rfl

/-- The column-ordering permutation `τ_J⁻¹ ∘ τ` comparing an arbitrary complementary-basis ordering
`τ : ι ≃ ↥B` to the canonical coordinate-aligned ordering `canonicalBasisEquiv B hB`. -/
noncomputable def basisOrderPerm [Fintype ι] [DecidableEq ι] (B : Finset (ι ⊕ ι))
    (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) : Equiv.Perm ι :=
  τ.trans (canonicalBasisEquiv B hB).symm

/-- Definitional expansion of `Complementarity.basisOrderPerm`. -/
theorem basisOrderPerm_def [Fintype ι] [DecidableEq ι] (B : Finset (ι ⊕ ι))
    (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) :
    basisOrderPerm B hB τ = τ.trans (canonicalBasisEquiv B hB).symm :=
  rfl

/-- For the canonical ordering `canonicalBasisEquiv B hB`, `basisOrderPerm` is `Equiv.refl ι`. -/
@[simp]
theorem basisOrderPerm_refl [Fintype ι] [DecidableEq ι] (B : Finset (ι ⊕ ι))
    (hB : IsComplementaryBasis B) :
    basisOrderPerm B hB (canonicalBasisEquiv B hB) = Equiv.refl ι :=
  Equiv.self_trans_symm _

/-- Recovering `(τ c).1` from `complementaryCol (zIndexSet B)` via `basisOrderPerm`. -/
theorem complementaryCol_basisOrderPerm [Fintype ι] [DecidableEq ι] (B : Finset (ι ⊕ ι))
    (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) (c : ι) :
    complementaryCol (zIndexSet B) (basisOrderPerm B hB τ c) = (τ c).1 := by
  change (canonicalBasisEquiv B hB ((canonicalBasisEquiv B hB).symm (τ c))).1 = (τ c).1
  rw [Equiv.apply_symm_apply]

/-- `orderedComplementarySubmatrix M B τ` is the column permutation of
`complementarySubmatrix M (zIndexSet B)` by `basisOrderPerm B hB τ`. -/
theorem orderedComplementarySubmatrix_eq_submatrix [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (B : Finset (ι ⊕ ι)) (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) :
    orderedComplementarySubmatrix M B τ =
      (complementarySubmatrix M (zIndexSet B)).submatrix id (basisOrderPerm B hB τ) := by
  ext r c
  simp only [orderedComplementarySubmatrix_apply, Matrix.submatrix_apply, id_eq,
    complementarySubmatrix_apply, complementaryCol_basisOrderPerm]

/-- The basis sign `σ = sign(basisOrderPerm B hB τ) * (-1) ^ (zIndexSet B).card` in a commutative
ring `R`, independent of the matrix `M`. -/
noncomputable def complementaryBasisSign [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R]
    (B : Finset (ι ⊕ ι)) (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) : R :=
  (Equiv.Perm.sign (basisOrderPerm B hB τ) : R) * (-1 : R) ^ (zIndexSet B).card

/-- Definitional expansion of `Complementarity.complementaryBasisSign`. -/
theorem complementaryBasisSign_def [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R]
    (B : Finset (ι ⊕ ι)) (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) :
    complementaryBasisSign R B hB τ =
      (Equiv.Perm.sign (basisOrderPerm B hB τ) : R) * (-1 : R) ^ (zIndexSet B).card :=
  rfl

/-- The square of `Complementarity.complementaryBasisSign` equals `1`. -/
@[simp]
theorem complementaryBasisSign_sq [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R]
    (B : Finset (ι ⊕ ι)) (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) :
    complementaryBasisSign R B hB τ ^ 2 = 1 := by
  rw [complementaryBasisSign_def, mul_pow, ← pow_mul, mul_comm (zIndexSet B).card 2, pow_mul,
    neg_one_sq, one_pow, mul_one]
  have hs : (Equiv.Perm.sign (basisOrderPerm B hB τ) : ℤ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (basisOrderPerm B hB τ)) with h | h <;> simp [h]
  exact_mod_cast congrArg (Int.cast (R := R)) hs

/-- Every `Complementarity.complementaryBasisSign` equals `1` or `-1`. -/
theorem complementaryBasisSign_eq_one_or_neg_one [Fintype ι] [DecidableEq ι] (R : Type*)
    [CommRing R] (B : Finset (ι ⊕ ι)) (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) :
    complementaryBasisSign R B hB τ = 1 ∨ complementaryBasisSign R B hB τ = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (basisOrderPerm B hB τ)) with h | h <;>
    rcases Nat.even_or_odd (zIndexSet B).card with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    simp [complementaryBasisSign_def, h, hk, ← two_mul, pow_add, pow_mul]

/-- `Complementarity.complementaryBasisSign` is always a unit. -/
theorem isUnit_complementaryBasisSign [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R]
    (B : Finset (ι ⊕ ι)) (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) :
    IsUnit (complementaryBasisSign R B hB τ) :=
  ⟨⟨complementaryBasisSign R B hB τ, complementaryBasisSign R B hB τ,
      by simpa [sq] using complementaryBasisSign_sq R B hB τ,
      by simpa [sq] using complementaryBasisSign_sq R B hB τ⟩, rfl⟩

/-- Ring homomorphisms preserve `Complementarity.complementaryBasisSign`. -/
@[simp]
theorem complementaryBasisSign_map [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (φ : R →+* S) (B : Finset (ι ⊕ ι)) (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) :
    φ (complementaryBasisSign R B hB τ) = complementaryBasisSign S B hB τ := by
  simp [complementaryBasisSign_def]

/-- **Exact determinant formula for coordinate-aligned complementary basis submatrices**:
`(complementarySubmatrix M J).det = (-1 : R) ^ J.card * M.principalMinor J`. -/
theorem det_complementarySubmatrix [Fintype ι] [DecidableEq ι] [CommRing R] (M : Matrix ι ι R)
    (J : Finset ι) :
    (complementarySubmatrix M J).det = (-1 : R) ^ J.card * M.principalMinor J := by
  let e : {i // i ∈ J} ⊕ {i // i ∉ J} ≃ ι := Equiv.sumCompl (· ∈ J)
  rw [← det_submatrix_equiv_self e]
  have hblocks :
      (complementarySubmatrix M J).submatrix e e =
        Matrix.fromBlocks (-(M.submatrix (Subtype.val : {i // i ∈ J} → ι) Subtype.val)) 0
          (Matrix.of fun (r : {i // i ∉ J}) (c : {i // i ∈ J}) ↦ -M r.1 c.1) 1 := by
    ext (r | r) (c | c)
    · simp [e, complementarySubmatrix_apply, c.2]
    · have hne : r.1 ≠ c.1 := fun h ↦ c.2 (h ▸ r.2)
      simp [e, complementarySubmatrix_apply, c.2, one_apply_ne hne]
    · simp [e, complementarySubmatrix_apply, c.2]
    · by_cases hrc : r = c
      · subst hrc
        simp [e, complementarySubmatrix_apply, r.2]
      · have hne : r.1 ≠ c.1 := fun h ↦ hrc (Subtype.ext h)
        simp [e, complementarySubmatrix_apply, c.2, one_apply_ne hne, hrc]
  rw [hblocks, det_fromBlocks_zero₁₂, det_neg, det_one, mul_one, Fintype.card_coe,
    ← principalMinor_def]

/-- **Exact determinant formula for arbitrary-order complementary basis submatrices**:
`(orderedComplementarySubmatrix M B τ).det` equals
`(Equiv.Perm.sign (basisOrderPerm B hB τ) : R) * (-1 : R) ^ (zIndexSet B).card *
M.principalMinor (zIndexSet B)`. -/
theorem det_orderedComplementarySubmatrix [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (B : Finset (ι ⊕ ι)) (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) :
    (orderedComplementarySubmatrix M B τ).det =
      (Equiv.Perm.sign (basisOrderPerm B hB τ) : R) *
        (-1 : R) ^ (zIndexSet B).card * M.principalMinor (zIndexSet B) := by
  rw [orderedComplementarySubmatrix_eq_submatrix M B hB τ, det_permute',
    det_complementarySubmatrix, mul_assoc]

/-- Multiplying `(orderedComplementarySubmatrix M B τ).det` by `complementaryBasisSign R B hB τ`
recovers `M.principalMinor (zIndexSet B)` exactly. -/
theorem complementaryBasisSign_mul_det_orderedComplementarySubmatrix [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) (B : Finset (ι ⊕ ι)) (hB : IsComplementaryBasis B)
    (τ : ι ≃ ↥B) :
    complementaryBasisSign R B hB τ * (orderedComplementarySubmatrix M B τ).det =
      M.principalMinor (zIndexSet B) := by
  rw [det_orderedComplementarySubmatrix M B hB τ, ← mul_assoc, ← complementaryBasisSign_def,
    ← sq, complementaryBasisSign_sq, one_mul]

end LCPBasisMatrix

/-! ### Basic Pairs and Ordered-Basis Inverse Compatibility -/

section BasicSolutions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- General action of `complementarySubmatrix M J` on a spliced vector `if i ∈ J then z i else w i`
when `w` vanishes on `J` and `z` vanishes outside `J`. -/
theorem complementarySubmatrix_mulVec_ite {R : Type*} [CommRing R] (M : Matrix ι ι R)
    (J : Finset ι) {w z : ι → R} (hw : ∀ i ∈ J, w i = 0) (hz : ∀ i ∉ J, z i = 0) :
    (complementarySubmatrix M J) *ᵥ (fun i ↦ if i ∈ J then z i else w i) = w - M *ᵥ z := by
  ext r
  rw [Pi.sub_apply, ← one_mulVec w]
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c ∈ J
  · rw [complementarySubmatrix_apply_mem M hc]
    simp [hc, hw c hc]
  · rw [complementarySubmatrix_apply_notMem M hc]
    simp [Matrix.one_apply, hc, hz c hc]

/-- The basic coordinate vector `(complementarySubmatrix M J)⁻¹ *ᵥ q` associated with `J`. -/
noncomputable def basicSolVec (M : Matrix ι ι ℝ) (q : ι → ℝ) (J : Finset ι) : ι → ℝ :=
  (complementarySubmatrix M J)⁻¹ *ᵥ q

/-- Definitional expansion of `Complementarity.basicSolVec`. -/
theorem basicSolVec_def (M : Matrix ι ι ℝ) (q : ι → ℝ) (J : Finset ι) :
    basicSolVec M q J = (complementarySubmatrix M J)⁻¹ *ᵥ q :=
  rfl

/-- Coordinatewise evaluation of `Complementarity.basicSolVec`. -/
@[simp, grind =]
theorem basicSolVec_apply (M : Matrix ι ι ℝ) (q : ι → ℝ) (J : Finset ι) (i : ι) :
    basicSolVec M q J i = ((complementarySubmatrix M J)⁻¹ *ᵥ q) i :=
  rfl

/-- The `z`-component of the complementary basic pair associated with active set `J`. -/
noncomputable def basicPairZ (M : Matrix ι ι ℝ) (q : ι → ℝ) (J : Finset ι) (i : ι) : ℝ :=
  if i ∈ J then basicSolVec M q J i else 0

/-- Definitional expansion of `Complementarity.basicPairZ`. -/
theorem basicPairZ_def (M : Matrix ι ι ℝ) (q : ι → ℝ) (J : Finset ι) :
    basicPairZ M q J = fun i ↦ if i ∈ J then basicSolVec M q J i else 0 :=
  rfl

/-- Coordinatewise evaluation of `Complementarity.basicPairZ`. -/
@[simp, grind =]
theorem basicPairZ_apply (M : Matrix ι ι ℝ) (q : ι → ℝ) (J : Finset ι) (i : ι) :
    basicPairZ M q J i = if i ∈ J then basicSolVec M q J i else 0 :=
  rfl

/-- The `w`-component of the complementary basic pair associated with active set `J`. -/
noncomputable def basicPairW (M : Matrix ι ι ℝ) (q : ι → ℝ) (J : Finset ι) (i : ι) : ℝ :=
  if i ∈ J then 0 else basicSolVec M q J i

/-- Definitional expansion of `Complementarity.basicPairW`. -/
theorem basicPairW_def (M : Matrix ι ι ℝ) (q : ι → ℝ) (J : Finset ι) :
    basicPairW M q J = fun i ↦ if i ∈ J then 0 else basicSolVec M q J i :=
  rfl

/-- Coordinatewise evaluation of `Complementarity.basicPairW`. -/
@[simp, grind =]
theorem basicPairW_apply (M : Matrix ι ι ℝ) (q : ι → ℝ) (J : Finset ι) (i : ι) :
    basicPairW M q J i = if i ∈ J then 0 else basicSolVec M q J i :=
  rfl

/-- The basic pair `(basicPairW M q J, basicPairZ M q J)` is automatically complementary at every
coordinate `i : ι`. -/
theorem basicPairW_mul_basicPairZ (M : Matrix ι ι ℝ) (q : ι → ℝ) (J : Finset ι) (i : ι) :
    basicPairW M q J i * basicPairZ M q J i = 0 := by
  by_cases hi : i ∈ J <;> simp [hi]

/-- Whenever `complementarySubmatrix M J` is nonsingular, the basic pair satisfies
`basicPairW M q J - M *ᵥ basicPairZ M q J = q`. -/
theorem basicPairW_sub_mulVec_basicPairZ {M : Matrix ι ι ℝ} {J : Finset ι}
    (hdet : (complementarySubmatrix M J).det ≠ 0) (q : ι → ℝ) :
    basicPairW M q J - M *ᵥ basicPairZ M q J = q := by
  have hs : (fun i ↦ if i ∈ J then basicPairZ M q J i else basicPairW M q J i) =
      basicSolVec M q J := by
    ext i
    by_cases hi : i ∈ J <;> simp [hi]
  have hmul := complementarySubmatrix_mulVec_ite M J
    (w := basicPairW M q J) (z := basicPairZ M q J)
    (fun i hi ↦ by simp [hi]) (fun i hi ↦ by simp [hi])
  rw [hs] at hmul
  rw [← hmul, basicSolVec_def, mulVec_mulVec, mul_nonsing_inv _ hdet.isUnit, one_mulVec]

/-- Whenever `complementarySubmatrix M J` is nonsingular,
`M *ᵥ basicPairZ M q J + q = basicPairW M q J`. -/
theorem mulVec_basicPairZ_add_eq_basicPairW {M : Matrix ι ι ℝ} {J : Finset ι}
    (hdet : (complementarySubmatrix M J).det ≠ 0) (q : ι → ℝ) :
    M *ᵥ basicPairZ M q J + q = basicPairW M q J := by
  have h := basicPairW_sub_mulVec_basicPairZ hdet q
  ext i
  have hi := congrFun h i
  simp only [Pi.sub_apply] at hi
  simp only [Pi.add_apply]
  linarith

/-- Whenever `complementarySubmatrix M J` is nonsingular, `basicPairZ M q J` solves `LCP(M, q)`
if and only if every coordinate of `basicSolVec M q J` is nonnegative. -/
theorem isLCPSolution_basicPairZ_iff {M : Matrix ι ι ℝ} {q : ι → ℝ} {J : Finset ι}
    (hdet : (complementarySubmatrix M J).det ≠ 0) :
    IsLCPSolution M q (basicPairZ M q J) ↔ ∀ i, 0 ≤ basicSolVec M q J i := by
  have hw := mulVec_basicPairZ_add_eq_basicPairW hdet q
  rw [isLCPSolution_iff, hw]
  refine ⟨fun ⟨hz, hw_nn, _⟩ i ↦ ?_, fun hnn ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · by_cases hi : i ∈ J
    · simpa [basicPairZ_apply, hi] using hz i
    · simpa [basicPairW_apply, hi] using hw_nn i
  · by_cases hi : i ∈ J
    · simp only [basicPairZ_apply, hi, ite_true]
      exact hnn i
    · simp only [basicPairZ_apply, hi, ite_false, le_refl]
  · by_cases hi : i ∈ J
    · simp only [basicPairW_apply, hi, ite_true, le_refl]
    · simp only [basicPairW_apply, hi, ite_false]
      exact hnn i
  · rw [mul_comm]
    exact basicPairW_mul_basicPairZ M q J i

/-- Nonsingularity of `orderedComplementarySubmatrix M B τ` is equivalent to nonsingularity of
`complementarySubmatrix M (zIndexSet B)`. -/
theorem det_orderedComplementarySubmatrix_ne_zero_iff {M : Matrix ι ι ℝ} {B : Finset (ι ⊕ ι)}
    (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) :
    (orderedComplementarySubmatrix M B τ).det ≠ 0 ↔
      (complementarySubmatrix M (zIndexSet B)).det ≠ 0 := by
  rw [det_orderedComplementarySubmatrix M B hB τ, det_complementarySubmatrix, mul_assoc]
  have hu : ((Equiv.Perm.sign (basisOrderPerm B hB τ) : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (basisOrderPerm B hB τ)) with h | h <;>
      simp [h]
  simp [hu]

/-- Inverse compatibility between `orderedComplementarySubmatrix` and `basicSolVec`: the `c`-th
entry of `(orderedComplementarySubmatrix M B τ)⁻¹ *ᵥ q` equals
`basicSolVec M q (zIndexSet B) (basisOrderPerm B hB τ c)`. -/
theorem orderedComplementarySubmatrix_inv_mulVec (M : Matrix ι ι ℝ) (q : ι → ℝ)
    {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) (c : ι) :
    ((orderedComplementarySubmatrix M B τ)⁻¹ *ᵥ q) c =
      basicSolVec M q (zIndexSet B) (basisOrderPerm B hB τ c) := by
  let J := zIndexSet B
  let π := basisOrderPerm B hB τ
  by_cases hdet : (complementarySubmatrix M J).det = 0
  · have hdet_ord : (orderedComplementarySubmatrix M B τ).det = 0 := by
      by_contra hne
      exact ((det_orderedComplementarySubmatrix_ne_zero_iff hB τ).mp hne) hdet
    have hinv1 : (orderedComplementarySubmatrix M B τ)⁻¹ = 0 :=
      nonsing_inv_apply_not_isUnit _ (by simp [hdet_ord])
    have hinv2 : (complementarySubmatrix M J)⁻¹ = 0 :=
      nonsing_inv_apply_not_isUnit _ (by simp [hdet])
    simp [basicSolVec, J, hinv1, hinv2]
  · have hdet_ord : (orderedComplementarySubmatrix M B τ).det ≠ 0 :=
      (det_orderedComplementarySubmatrix_ne_zero_iff hB τ).mpr hdet
    let u : ι → ℝ := (orderedComplementarySubmatrix M B τ)⁻¹ *ᵥ q
    have hu_eq : (orderedComplementarySubmatrix M B τ) *ᵥ u = q := by
      dsimp [u]
      rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit hdet_ord), one_mulVec]
    have hperm_mul :
        (complementarySubmatrix M J) *ᵥ (u ∘ π.symm) =
          (orderedComplementarySubmatrix M B τ) *ᵥ u := by
      ext r
      simp only [mulVec, dotProduct, orderedComplementarySubmatrix_eq_submatrix M B hB τ,
        Matrix.submatrix_apply, id_eq, Function.comp_apply]
      change ∑ i : ι, complementarySubmatrix M J r i * u (π.symm i) =
        ∑ k : ι, complementarySubmatrix M J r (π k) * u k
      exact (Equiv.sum_comp π (fun i ↦ complementarySubmatrix M J r i * u (π.symm i))).symm.trans
        (Finset.sum_congr rfl fun k _ ↦ by simp)
    have hmul_comp : (complementarySubmatrix M J) *ᵥ (u ∘ π.symm) = q :=
      hperm_mul.trans hu_eq
    have hsol : u ∘ π.symm = basicSolVec M q J := by
      have h := congrArg ((complementarySubmatrix M J)⁻¹ *ᵥ ·) hmul_comp
      rwa [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hdet), one_mulVec] at h
    have hpt := congrFun hsol (π c)
    simpa [u, π] using hpt

/-- Symmetrized inverse compatibility: evaluating `(orderedComplementarySubmatrix M B τ)⁻¹ *ᵥ q`
at `(basisOrderPerm B hB τ).symm i` yields `basicSolVec M q (zIndexSet B) i`. -/
theorem orderedComplementarySubmatrix_inv_mulVec_symm (M : Matrix ι ι ℝ) (q : ι → ℝ)
    {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) (i : ι) :
    ((orderedComplementarySubmatrix M B τ)⁻¹ *ᵥ q) ((basisOrderPerm B hB τ).symm i) =
      basicSolVec M q (zIndexSet B) i := by
  simpa using orderedComplementarySubmatrix_inv_mulVec M q hB τ ((basisOrderPerm B hB τ).symm i)

/-- Expressing `basicPairZ M q (zIndexSet B) i` directly in terms of
`(orderedComplementarySubmatrix M B τ)⁻¹ *ᵥ q` for `i ∈ zIndexSet B`. -/
theorem basicPairZ_eq_ordered_inv_mulVec (M : Matrix ι ι ℝ) (q : ι → ℝ) {B : Finset (ι ⊕ ι)}
    (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) {i : ι} (hi : i ∈ zIndexSet B) :
    basicPairZ M q (zIndexSet B) i =
      ((orderedComplementarySubmatrix M B τ)⁻¹ *ᵥ q)
        (τ.symm ⟨Sum.inr i, mem_zIndexSet_iff.mp hi⟩) := by
  rw [basicPairZ_apply]
  simp only [hi, ite_true]
  rw [← orderedComplementarySubmatrix_inv_mulVec_symm M q hB τ i]
  congr 1
  change τ.symm (canonicalBasisEquiv B hB i) = τ.symm ⟨Sum.inr i, mem_zIndexSet_iff.mp hi⟩
  congr 1
  ext
  simp [canonicalBasisEquiv_apply, hi]

/-- Expressing `basicPairW M q (zIndexSet B) i` directly in terms of
`(orderedComplementarySubmatrix M B τ)⁻¹ *ᵥ q` for `i ∉ zIndexSet B`. -/
theorem basicPairW_eq_ordered_inv_mulVec (M : Matrix ι ι ℝ) (q : ι → ℝ) {B : Finset (ι ⊕ ι)}
    (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B) {i : ι} (hi : i ∉ zIndexSet B) :
    basicPairW M q (zIndexSet B) i =
      ((orderedComplementarySubmatrix M B τ)⁻¹ *ᵥ q)
        (τ.symm ⟨Sum.inl i, (hB.not_mem_zIndexSet_iff i).mp hi⟩) := by
  rw [basicPairW_apply]
  simp only [hi, ite_false]
  rw [← orderedComplementarySubmatrix_inv_mulVec_symm M q hB τ i]
  congr 1
  change τ.symm (canonicalBasisEquiv B hB i) =
    τ.symm ⟨Sum.inl i, (hB.not_mem_zIndexSet_iff i).mp hi⟩
  congr 1
  ext
  simp [canonicalBasisEquiv_apply, hi]

/-- Ordered-basis criterion for `basicPairZ M q (zIndexSet B)` to solve `LCP(M, q)`. -/
theorem isLCPSolution_basicPairZ_iff_ordered {M : Matrix ι ι ℝ} {q : ι → ℝ}
    {B : Finset (ι ⊕ ι)} (hB : IsComplementaryBasis B) (τ : ι ≃ ↥B)
    (hdet : (orderedComplementarySubmatrix M B τ).det ≠ 0) :
    IsLCPSolution M q (basicPairZ M q (zIndexSet B)) ↔
      ∀ c, 0 ≤ ((orderedComplementarySubmatrix M B τ)⁻¹ *ᵥ q) c := by
  rw [isLCPSolution_basicPairZ_iff ((det_orderedComplementarySubmatrix_ne_zero_iff hB τ).mp hdet)]
  constructor
  · intro h i
    rw [orderedComplementarySubmatrix_inv_mulVec M q hB τ i]
    exact h _
  · intro h i
    rw [← orderedComplementarySubmatrix_inv_mulVec_symm M q hB τ i]
    exact h _

end BasicSolutions

end Complementarity
