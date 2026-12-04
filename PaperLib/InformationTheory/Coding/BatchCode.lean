module

public import PaperLib.InformationTheory.Coding.BinaryHamming

/-!
# Batch Codes, Functional Batch Codes, and Binary Simplex Batch Conjectures

This module develops the generator-matrix theory of binary private information retrieval (PIR)
codes, batch codes, and functional batch codes under standard Lean axioms, connects canonical
binary simplex generator matrices to the Euclidean dual of `TauCeti.binaryHammingCode`, and states
the open functional and bounded batch conjectures for binary simplex codes together with their
combinatorial pairwise-sum equivalence and unconditional small-dimension base cases:

1. **Batch servicing predicates and codeword recovery**: `InformationTheory.CanServeRequests` and
   `InformationTheory.CanServeRequestsBounded`, monotonicity and request-restriction properties,
   and the codeword linear-combination recovery identity
   `InformationTheory.sum_vecMul_eq_dotProduct_of_sum_col_eq`.
2. **PIR, batch, and functional batch generator matrices**: `InformationTheory.IsPIRMatrix`,
   `InformationTheory.IsBatchMatrix`, and `InformationTheory.IsFunctionalBatchMatrix`, their
   inclusion hierarchy (`FunctionalBatch ⟹ Batch ⟹ PIR`), monotonicity in the batch size `t`,
   and invariance under column reindexing `G.submatrix id e`.
3. **Binary simplex generator matrices and `TauCeti` Hamming-dual bridge**:
   `InformationTheory.IsSimplexGeneratorMatrix`, uniqueness up to column bijection
   `InformationTheory.exists_equiv_submatrix_of_isSimplexGeneratorMatrix`, verification for
   `TauCeti.hammingParityCheckMatrix` and the explicit binary-expansion matrix
   `InformationTheory.simplexGeneratorMatrix`, exact row-space dimension `k`, permutation
   equivalence with `(TauCeti.binaryHammingCode k).euclideanDual`, and transfer of all batch
   servicing predicates across arbitrary simplex generator matrices.
4. **Simplex functional batch conjectures, pairwise-sum equivalence, and `k = 1, 2` base cases**:
   `InformationTheory.SimplexFunctionalBatchConjectureAt`,
   `InformationTheory.SimplexFunctionalBatchConjecture`,
   `InformationTheory.SimplexBoundedBatchConjectureAt`,
   `InformationTheory.SimplexBoundedBatchConjecture`,
   `InformationTheory.SimplexPairwiseSumConjectureAt`, and
   `InformationTheory.SimplexPairwiseSumConjecture`, equivalence between bounded size-`2` batch
   servicing and injective nonzero pairwise-sum witnesses, and unconditional proofs for `k = 1`
   and `k = 2`.

## Main declarations

* `InformationTheory.CanServeRequests`, `InformationTheory.CanServeRequestsBounded`,
  `InformationTheory.sum_vecMul_eq_dotProduct_of_sum_col_eq`.
* `InformationTheory.IsPIRMatrix`, `InformationTheory.IsBatchMatrix`,
  `InformationTheory.IsFunctionalBatchMatrix`,
  `InformationTheory.canServeRequests_submatrix_id_equiv`,
  `InformationTheory.canServeRequestsBounded_submatrix_id_equiv`,
  `InformationTheory.isPIRMatrix_submatrix_id_equiv`,
  `InformationTheory.isBatchMatrix_submatrix_id_equiv`,
  `InformationTheory.isFunctionalBatchMatrix_submatrix_id_equiv`.
* `InformationTheory.IsSimplexGeneratorMatrix`,
  `InformationTheory.exists_equiv_submatrix_of_isSimplexGeneratorMatrix`,
  `InformationTheory.isSimplexGeneratorMatrix_hammingParityCheckMatrix`,
  `InformationTheory.simplexGeneratorMatrix`,
  `InformationTheory.isSimplexGeneratorMatrix_simplexGeneratorMatrix`,
  `finrank_generatedBy_simplexGeneratorMatrix`,
  `isPermutationEquivalent_generatedBy_simplexGeneratorMatrix_euclideanDual_binaryHammingCode`.
* `InformationTheory.SimplexFunctionalBatchConjectureAt`,
  `InformationTheory.SimplexFunctionalBatchConjecture`,
  `InformationTheory.SimplexBoundedBatchConjectureAt`,
  `InformationTheory.SimplexBoundedBatchConjecture`,
  `InformationTheory.SimplexPairwiseSumConjectureAt`,
  `InformationTheory.SimplexPairwiseSumConjecture`,
  `InformationTheory.simplexBoundedBatchConjectureAt_iff_simplexPairwiseSumConjectureAt`,
  `InformationTheory.simplexBoundedBatchConjecture_iff_simplexPairwiseSumConjecture`,
  `InformationTheory.simplexBoundedBatchConjectureAt_one`,
  `InformationTheory.simplexFunctionalBatchConjectureAt_one`,
  `InformationTheory.simplexBoundedBatchConjectureAt_two`,
  `InformationTheory.simplexFunctionalBatchConjectureAt_two`.
-/

public section

open Finset Function Matrix TauCeti
open scoped Finset Matrix

namespace InformationTheory

/-! ### Batch servicing predicates and codeword linear-combination recovery -/

section ServicingPredicates

/-- A binary generator matrix `G : Matrix κ ι (ZMod 2)` **can serve** a `t`-tuple of linear request
vectors `r : Fin t → (κ → ZMod 2)` if there exist `t` pairwise disjoint column subsets `I j` whose
column sums equal `r j` for every `j : Fin t`. -/
def CanServeRequests {κ ι : Type*} (G : Matrix κ ι (ZMod 2)) {t : ℕ}
    (r : Fin t → (κ → ZMod 2)) : Prop :=
  ∃ I : Fin t → Finset ι, Pairwise (Disjoint on I) ∧ ∀ j : Fin t, ∑ i ∈ I j, G.col i = r j

/-- Explicit existential definition of `CanServeRequests`. -/
theorem canServeRequests_def {κ ι : Type*} (G : Matrix κ ι (ZMod 2)) {t : ℕ}
    (r : Fin t → (κ → ZMod 2)) :
    CanServeRequests G r =
      (∃ I : Fin t → Finset ι,
        Pairwise (Disjoint on I) ∧ ∀ j : Fin t, ∑ i ∈ I j, G.col i = r j) :=
  (rfl)

/-- Unfolding equivalence for `CanServeRequests`. -/
@[simp, grind =]
theorem canServeRequests_iff {κ ι : Type*} {G : Matrix κ ι (ZMod 2)} {t : ℕ}
    {r : Fin t → (κ → ZMod 2)} :
    CanServeRequests G r ↔
      ∃ I : Fin t → Finset ι,
        Pairwise (Disjoint on I) ∧ ∀ j : Fin t, ∑ i ∈ I j, G.col i = r j :=
  Iff.rfl

/-- Any generator matrix vacuously serves an empty batch of `0` requests. -/
theorem canServeRequests_zero {κ ι : Type*} (G : Matrix κ ι (ZMod 2))
    (r : Fin 0 → (κ → ZMod 2)) : CanServeRequests G r :=
  canServeRequests_iff.mpr ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩

/-- Pulling back a serviceable request batch along an injective index map preserves
`CanServeRequests`. -/
theorem CanServeRequests.comp_injective {κ ι : Type*} {G : Matrix κ ι (ZMod 2)}
    {t₁ t₂ : ℕ} {r : Fin t₂ → (κ → ZMod 2)} (h : CanServeRequests G r) {f : Fin t₁ → Fin t₂}
    (hf : Function.Injective f) : CanServeRequests G (r ∘ f) := by
  rcases canServeRequests_iff.mp h with ⟨I, hdisj, hsum⟩
  exact canServeRequests_iff.mpr
    ⟨I ∘ f, fun _ _ hne ↦ hdisj (hf.ne hne), fun j ↦ hsum (f j)⟩

/-- A binary generator matrix `G : Matrix κ ι (ZMod 2)` **can serve** a `t`-tuple of linear request
vectors `r : Fin t → (κ → ZMod 2)` **with recovery locality at most `w`** if there exist `t`
pairwise disjoint column subsets `I j` of cardinality at most `w` whose column sums equal `r j`. -/
def CanServeRequestsBounded {κ ι : Type*} (G : Matrix κ ι (ZMod 2)) (w : ℕ) {t : ℕ}
    (r : Fin t → (κ → ZMod 2)) : Prop :=
  ∃ I : Fin t → Finset ι,
    Pairwise (Disjoint on I) ∧ ∀ j : Fin t, #(I j) ≤ w ∧ ∑ i ∈ I j, G.col i = r j

/-- Explicit existential definition of `CanServeRequestsBounded`. -/
theorem canServeRequestsBounded_def {κ ι : Type*} (G : Matrix κ ι (ZMod 2)) (w : ℕ)
    {t : ℕ} (r : Fin t → (κ → ZMod 2)) :
    CanServeRequestsBounded G w r =
      (∃ I : Fin t → Finset ι,
        Pairwise (Disjoint on I) ∧ ∀ j : Fin t, #(I j) ≤ w ∧ ∑ i ∈ I j, G.col i = r j) :=
  (rfl)

/-- Unfolding equivalence for `CanServeRequestsBounded`. -/
@[simp, grind =]
theorem canServeRequestsBounded_iff {κ ι : Type*} {G : Matrix κ ι (ZMod 2)}
    {w t : ℕ} {r : Fin t → (κ → ZMod 2)} :
    CanServeRequestsBounded G w r ↔
      ∃ I : Fin t → Finset ι,
        Pairwise (Disjoint on I) ∧ ∀ j : Fin t, #(I j) ≤ w ∧ ∑ i ∈ I j, G.col i = r j :=
  Iff.rfl

/-- Any generator matrix vacuously serves an empty batch of `0` requests under any width bound. -/
theorem canServeRequestsBounded_zero {κ ι : Type*} (G : Matrix κ ι (ZMod 2)) (w : ℕ)
    (r : Fin 0 → (κ → ZMod 2)) : CanServeRequestsBounded G w r :=
  canServeRequestsBounded_iff.mpr ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩

/-- Serving a request batch with bounded recovery-set size implies `CanServeRequests`. -/
theorem CanServeRequestsBounded.canServeRequests {κ ι : Type*}
    {G : Matrix κ ι (ZMod 2)} {w t : ℕ} {r : Fin t → (κ → ZMod 2)}
    (h : CanServeRequestsBounded G w r) : CanServeRequests G r := by
  rcases canServeRequestsBounded_iff.mp h with ⟨I, hdisj, hI⟩
  exact canServeRequests_iff.mpr ⟨I, hdisj, fun j ↦ (hI j).2⟩

/-- `CanServeRequestsBounded` is monotone increasing in the recovery-set size bound `w`. -/
theorem CanServeRequestsBounded.mono_bound {κ ι : Type*}
    {G : Matrix κ ι (ZMod 2)} {w₁ w₂ t : ℕ} {r : Fin t → (κ → ZMod 2)}
    (h : CanServeRequestsBounded G w₁ r) (hw : w₁ ≤ w₂) :
    CanServeRequestsBounded G w₂ r := by
  rcases canServeRequestsBounded_iff.mp h with ⟨I, hdisj, hI⟩
  exact canServeRequestsBounded_iff.mpr ⟨I, hdisj, fun j ↦ ⟨(hI j).1.trans hw, (hI j).2⟩⟩

/-- Pulling back a width-bounded serviceable batch along an injective index map preserves
`CanServeRequestsBounded`. -/
theorem CanServeRequestsBounded.comp_injective {κ ι : Type*}
    {G : Matrix κ ι (ZMod 2)} {w t₁ t₂ : ℕ} {r : Fin t₂ → (κ → ZMod 2)}
    (h : CanServeRequestsBounded G w r) {f : Fin t₁ → Fin t₂} (hf : Function.Injective f) :
    CanServeRequestsBounded G w (r ∘ f) := by
  rcases canServeRequestsBounded_iff.mp h with ⟨I, hdisj, hI⟩
  exact canServeRequestsBounded_iff.mpr
    ⟨I ∘ f, fun _ _ hne ↦ hdisj (hf.ne hne), fun j ↦ hI (f j)⟩

/-- Summing the coordinates of an encoded codeword `a ᵥ* G` over a recovery set `I` with
`∑ i ∈ I, G.col i = r` recovers the requested linear functional `dotProduct r a`. -/
theorem sum_vecMul_eq_dotProduct_of_sum_col_eq {κ ι : Type*} [Fintype κ]
    (G : Matrix κ ι (ZMod 2)) (I : Finset ι) {r : κ → ZMod 2}
    (hr : ∑ i ∈ I, G.col i = r) (a : κ → ZMod 2) :
    ∑ i ∈ I, (a ᵥ* G) i = dotProduct r a := by
  change ∑ i ∈ I, dotProduct a (G.col i) = dotProduct r a
  rw [← dotProduct_sum, hr, dotProduct_comm]

end ServicingPredicates

/-! ### Standard code families (PIR, batch, functional batch) and column-bijection invariance -/

section CodeFamilies

/-- A binary generator matrix `G : Matrix κ ι (ZMod 2)` is a **`t`-PIR matrix** (`t`-server linear
multiset PIR / local reconstruction code) if every message coordinate `u : κ` can be recovered `t`
times simultaneously from pairwise disjoint column subsets. -/
def IsPIRMatrix {κ ι : Type*} [DecidableEq κ] (G : Matrix κ ι (ZMod 2)) (t : ℕ) : Prop :=
  ∀ u : κ, CanServeRequests G (fun _ : Fin t ↦ Pi.single u 1)

/-- Explicit universal definition of `IsPIRMatrix`. -/
theorem isPIRMatrix_def {κ ι : Type*} [DecidableEq κ] (G : Matrix κ ι (ZMod 2)) (t : ℕ) :
    IsPIRMatrix G t = ∀ u : κ, CanServeRequests G (fun _ : Fin t ↦ Pi.single u 1) :=
  (rfl)

/-- Unfolding equivalence for `IsPIRMatrix`. -/
@[simp, grind =]
theorem isPIRMatrix_iff {κ ι : Type*} [DecidableEq κ] {G : Matrix κ ι (ZMod 2)} {t : ℕ} :
    IsPIRMatrix G t ↔ ∀ u : κ, CanServeRequests G (fun _ : Fin t ↦ Pi.single u 1) :=
  Iff.rfl

/-- Every generator matrix is a `0`-PIR matrix. -/
theorem isPIRMatrix_zero {κ ι : Type*} [DecidableEq κ] (G : Matrix κ ι (ZMod 2)) :
    IsPIRMatrix G 0 :=
  isPIRMatrix_iff.mpr fun _ ↦ canServeRequests_zero G _

/-- `IsPIRMatrix G t` is antitone in the repetition count `t` (monotone for `t₁ ≤ t₂`). -/
theorem IsPIRMatrix.mono {κ ι : Type*} [DecidableEq κ] {G : Matrix κ ι (ZMod 2)}
    {t₁ t₂ : ℕ} (h : IsPIRMatrix G t₂) (ht : t₁ ≤ t₂) : IsPIRMatrix G t₁ := by
  rw [isPIRMatrix_iff] at h ⊢
  intro u
  exact (h u).comp_injective (Fin.castLE_injective ht)

/-- A binary generator matrix `G : Matrix κ ι (ZMod 2)` is a **`t`-batch matrix** (primitive
multiset batch code) if every `t`-tuple of message-symbol requests `u : Fin t → κ` can be served
by pairwise disjoint column subsets. -/
def IsBatchMatrix {κ ι : Type*} [DecidableEq κ] (G : Matrix κ ι (ZMod 2)) (t : ℕ) : Prop :=
  ∀ u : Fin t → κ, CanServeRequests G (fun j ↦ Pi.single (u j) 1)

/-- Explicit universal definition of `IsBatchMatrix`. -/
theorem isBatchMatrix_def {κ ι : Type*} [DecidableEq κ] (G : Matrix κ ι (ZMod 2)) (t : ℕ) :
    IsBatchMatrix G t = ∀ u : Fin t → κ, CanServeRequests G (fun j ↦ Pi.single (u j) 1) :=
  (rfl)

/-- Unfolding equivalence for `IsBatchMatrix`. -/
@[simp, grind =]
theorem isBatchMatrix_iff {κ ι : Type*} [DecidableEq κ] {G : Matrix κ ι (ZMod 2)} {t : ℕ} :
    IsBatchMatrix G t ↔ ∀ u : Fin t → κ, CanServeRequests G (fun j ↦ Pi.single (u j) 1) :=
  Iff.rfl

/-- Every generator matrix is a `0`-batch matrix. -/
theorem isBatchMatrix_zero {κ ι : Type*} [DecidableEq κ] (G : Matrix κ ι (ZMod 2)) :
    IsBatchMatrix G 0 :=
  isBatchMatrix_iff.mpr fun _ ↦ canServeRequests_zero G _

/-- Every `t`-batch matrix is a `t`-PIR matrix (specializing to constant request tuples). -/
theorem IsBatchMatrix.isPIRMatrix {κ ι : Type*} [DecidableEq κ]
    {G : Matrix κ ι (ZMod 2)} {t : ℕ} (h : IsBatchMatrix G t) : IsPIRMatrix G t :=
  isPIRMatrix_iff.mpr fun u ↦ isBatchMatrix_iff.mp h (fun _ ↦ u)

/-- If `G` is a `t₂`-batch matrix and `t₁ ≤ t₂`, then `G` is a `t₁`-batch matrix. -/
theorem IsBatchMatrix.mono {κ ι : Type*} [DecidableEq κ] {G : Matrix κ ι (ZMod 2)}
    {t₁ t₂ : ℕ} (h : IsBatchMatrix G t₂) (ht : t₁ ≤ t₂) : IsBatchMatrix G t₁ := by
  rcases Nat.eq_zero_or_pos t₁ with rfl | ht₁
  · exact isBatchMatrix_zero G
  · rw [isBatchMatrix_iff] at h ⊢
    intro u
    let u₀ : κ := u ⟨0, ht₁⟩
    let u' : Fin t₂ → κ := fun j ↦ if hj : j.1 < t₁ then u ⟨j.1, hj⟩ else u₀
    have hcomp : (fun j : Fin t₁ ↦ Pi.single (u j) (1 : ZMod 2)) =
        (fun j : Fin t₂ ↦ Pi.single (u' j) (1 : ZMod 2)) ∘ Fin.castLE ht := by
      ext j v
      simp [u', j.isLt]
    rw [hcomp]
    exact (h u').comp_injective (Fin.castLE_injective ht)

/-- A binary generator matrix `G : Matrix κ ι (ZMod 2)` is a **`t`-functional batch matrix** if
every `t`-tuple of nonzero linear request functionals `r : Fin t → (κ → ZMod 2)` can be served by
pairwise disjoint column subsets. -/
def IsFunctionalBatchMatrix {κ ι : Type*} (G : Matrix κ ι (ZMod 2)) (t : ℕ) : Prop :=
  ∀ r : Fin t → (κ → ZMod 2), (∀ j : Fin t, r j ≠ 0) → CanServeRequests G r

/-- Explicit universal definition of `IsFunctionalBatchMatrix`. -/
theorem isFunctionalBatchMatrix_def {κ ι : Type*} (G : Matrix κ ι (ZMod 2)) (t : ℕ) :
    IsFunctionalBatchMatrix G t =
      (∀ r : Fin t → (κ → ZMod 2), (∀ j : Fin t, r j ≠ 0) → CanServeRequests G r) :=
  (rfl)

/-- Unfolding equivalence for `IsFunctionalBatchMatrix`. -/
@[simp, grind =]
theorem isFunctionalBatchMatrix_iff {κ ι : Type*} {G : Matrix κ ι (ZMod 2)} {t : ℕ} :
    IsFunctionalBatchMatrix G t ↔
      ∀ r : Fin t → (κ → ZMod 2), (∀ j : Fin t, r j ≠ 0) → CanServeRequests G r :=
  Iff.rfl

/-- Every generator matrix is a `0`-functional batch matrix. -/
theorem isFunctionalBatchMatrix_zero {κ ι : Type*} (G : Matrix κ ι (ZMod 2)) :
    IsFunctionalBatchMatrix G 0 :=
  isFunctionalBatchMatrix_iff.mpr fun r _ ↦ canServeRequests_zero G r

/-- Every `t`-functional batch matrix is a `t`-batch matrix, since standard basis vectors
`Pi.single (u j) 1` are nonzero. -/
theorem IsFunctionalBatchMatrix.isBatchMatrix {κ ι : Type*} [DecidableEq κ]
    {G : Matrix κ ι (ZMod 2)} {t : ℕ} (h : IsFunctionalBatchMatrix G t) : IsBatchMatrix G t := by
  rw [isBatchMatrix_iff]
  intro u
  refine isFunctionalBatchMatrix_iff.mp h (fun j ↦ Pi.single (u j) 1) fun j hj ↦ ?_
  have h1 : (Pi.single (u j) (1 : ZMod 2) : κ → ZMod 2) (u j) = 0 := by rw [hj]; rfl
  simp at h1

/-- Every `t`-functional batch matrix is a `t`-PIR matrix. -/
theorem IsFunctionalBatchMatrix.isPIRMatrix {κ ι : Type*} [DecidableEq κ]
    {G : Matrix κ ι (ZMod 2)} {t : ℕ} (h : IsFunctionalBatchMatrix G t) : IsPIRMatrix G t :=
  h.isBatchMatrix.isPIRMatrix

/-- If `G` is a `t₂`-functional batch matrix and `t₁ ≤ t₂`, then `G` is a `t₁`-functional batch
matrix. -/
theorem IsFunctionalBatchMatrix.mono {κ ι : Type*} {G : Matrix κ ι (ZMod 2)}
    {t₁ t₂ : ℕ} (h : IsFunctionalBatchMatrix G t₂) (ht : t₁ ≤ t₂) :
    IsFunctionalBatchMatrix G t₁ := by
  rcases Nat.eq_zero_or_pos t₁ with rfl | ht₁
  · exact isFunctionalBatchMatrix_zero G
  · rw [isFunctionalBatchMatrix_iff] at h ⊢
    intro r hr
    let r₀ : κ → ZMod 2 := r ⟨0, ht₁⟩
    let r' : Fin t₂ → (κ → ZMod 2) := fun j ↦ if hj : j.1 < t₁ then r ⟨j.1, hj⟩ else r₀
    have hr' : ∀ j : Fin t₂, r' j ≠ 0 := by
      intro j
      dsimp only [r']
      split_ifs with hj
      · exact hr ⟨j.1, hj⟩
      · exact hr ⟨0, ht₁⟩
    have hcomp : r = r' ∘ Fin.castLE ht := by
      ext j v
      simp [r', j.isLt]
    rw [hcomp]
    exact (h r' hr').comp_injective (Fin.castLE_injective ht)

private lemma canServeRequests_of_submatrix_id_equiv {κ ι₁ ι₂ : Type*}
    {G : Matrix κ ι₂ (ZMod 2)} (e : ι₁ ≃ ι₂) {t : ℕ} {r : Fin t → (κ → ZMod 2)}
    (h : CanServeRequests (G.submatrix id e) r) : CanServeRequests G r := by
  rcases canServeRequests_iff.mp h with ⟨I, hdisj, hsum⟩
  refine canServeRequests_iff.mpr ⟨fun j ↦ (I j).map e.toEmbedding, ?_, ?_⟩
  · intro j₁ j₂ hne
    exact (Finset.disjoint_map e.toEmbedding).mpr (hdisj hne)
  · intro j
    rw [Finset.sum_map]
    exact hsum j

private lemma canServeRequestsBounded_of_submatrix_id_equiv {κ ι₁ ι₂ : Type*}
    {G : Matrix κ ι₂ (ZMod 2)} (e : ι₁ ≃ ι₂) {w t : ℕ}
    {r : Fin t → (κ → ZMod 2)} (h : CanServeRequestsBounded (G.submatrix id e) w r) :
    CanServeRequestsBounded G w r := by
  rcases canServeRequestsBounded_iff.mp h with ⟨I, hdisj, hI⟩
  refine canServeRequestsBounded_iff.mpr ⟨fun j ↦ (I j).map e.toEmbedding, ?_, ?_⟩
  · intro j₁ j₂ hne
    exact (Finset.disjoint_map e.toEmbedding).mpr (hdisj hne)
  · intro j
    refine ⟨?_, ?_⟩
    · rw [Finset.card_map]
      exact (hI j).1
    · rw [Finset.sum_map]
      exact (hI j).2

/-- Reindexing the columns of `G` along a bijection `e : ι₁ ≃ ι₂` preserves `CanServeRequests`. -/
theorem canServeRequests_submatrix_id_equiv {κ ι₁ ι₂ : Type*}
    (G : Matrix κ ι₂ (ZMod 2)) (e : ι₁ ≃ ι₂) {t : ℕ} (r : Fin t → (κ → ZMod 2)) :
    CanServeRequests (G.submatrix id e) r ↔ CanServeRequests G r := by
  constructor
  · exact canServeRequests_of_submatrix_id_equiv e
  · intro h
    have hsub : (G.submatrix id e).submatrix id e.symm = G := by
      ext u i
      simp
    rw [← hsub] at h
    exact canServeRequests_of_submatrix_id_equiv e.symm h

/-- Reindexing the columns of `G` along a bijection `e : ι₁ ≃ ι₂` preserves
`CanServeRequestsBounded`. -/
theorem canServeRequestsBounded_submatrix_id_equiv {κ ι₁ ι₂ : Type*}
    (G : Matrix κ ι₂ (ZMod 2)) (e : ι₁ ≃ ι₂) (w : ℕ) {t : ℕ} (r : Fin t → (κ → ZMod 2)) :
    CanServeRequestsBounded (G.submatrix id e) w r ↔ CanServeRequestsBounded G w r := by
  constructor
  · exact canServeRequestsBounded_of_submatrix_id_equiv e
  · intro h
    have hsub : (G.submatrix id e).submatrix id e.symm = G := by
      ext u i
      simp
    rw [← hsub] at h
    exact canServeRequestsBounded_of_submatrix_id_equiv e.symm h

/-- Reindexing columns along `e : ι₁ ≃ ι₂` preserves `IsPIRMatrix`. -/
theorem isPIRMatrix_submatrix_id_equiv {κ ι₁ ι₂ : Type*} [DecidableEq κ]
    (G : Matrix κ ι₂ (ZMod 2)) (e : ι₁ ≃ ι₂) (t : ℕ) :
    IsPIRMatrix (G.submatrix id e) t ↔ IsPIRMatrix G t := by
  simp only [isPIRMatrix_iff, canServeRequests_submatrix_id_equiv]

/-- Reindexing columns along `e : ι₁ ≃ ι₂` preserves `IsBatchMatrix`. -/
theorem isBatchMatrix_submatrix_id_equiv {κ ι₁ ι₂ : Type*} [DecidableEq κ]
    (G : Matrix κ ι₂ (ZMod 2)) (e : ι₁ ≃ ι₂) (t : ℕ) :
    IsBatchMatrix (G.submatrix id e) t ↔ IsBatchMatrix G t := by
  simp only [isBatchMatrix_iff, canServeRequests_submatrix_id_equiv]

/-- Reindexing columns along `e : ι₁ ≃ ι₂` preserves `IsFunctionalBatchMatrix`. -/
theorem isFunctionalBatchMatrix_submatrix_id_equiv {κ ι₁ ι₂ : Type*}
    (G : Matrix κ ι₂ (ZMod 2)) (e : ι₁ ≃ ι₂) (t : ℕ) :
    IsFunctionalBatchMatrix (G.submatrix id e) t ↔ IsFunctionalBatchMatrix G t := by
  simp only [isFunctionalBatchMatrix_iff, canServeRequests_submatrix_id_equiv]

end CodeFamilies

/-! ### Canonical binary simplex generator matrix and upstream `TauCeti` bridge -/

section SimplexGeneratorMatrix

/-- A matrix `G : Matrix (Fin k) ι (ZMod 2)` is a **binary simplex generator matrix** if its column
map `G.col : ι → (Fin k → ZMod 2)` restricts to a bijection from `Set.univ` onto the set of all
`2 ^ k - 1` nonzero binary vectors `{v : Fin k → ZMod 2 | v ≠ 0}`. -/
def IsSimplexGeneratorMatrix {k : ℕ} {ι : Type*} (G : Matrix (Fin k) ι (ZMod 2)) : Prop :=
  Set.BijOn G.col Set.univ {v : Fin k → ZMod 2 | v ≠ 0}

/-- Explicit `Set.BijOn` definition of `IsSimplexGeneratorMatrix`. -/
theorem isSimplexGeneratorMatrix_def {k : ℕ} {ι : Type*} (G : Matrix (Fin k) ι (ZMod 2)) :
    IsSimplexGeneratorMatrix G = Set.BijOn G.col Set.univ {v : Fin k → ZMod 2 | v ≠ 0} :=
  (rfl)

/-- Unfolding equivalence for `IsSimplexGeneratorMatrix`. -/
@[simp, grind =]
theorem isSimplexGeneratorMatrix_iff {k : ℕ} {ι : Type*} {G : Matrix (Fin k) ι (ZMod 2)} :
    IsSimplexGeneratorMatrix G ↔ Set.BijOn G.col Set.univ {v : Fin k → ZMod 2 | v ≠ 0} :=
  Iff.rfl

/-- Every column of a binary simplex generator matrix is nonzero. -/
theorem IsSimplexGeneratorMatrix.col_ne_zero {k : ℕ} {ι : Type*}
    {G : Matrix (Fin k) ι (ZMod 2)} (hG : IsSimplexGeneratorMatrix G) (i : ι) :
    G.col i ≠ 0 :=
  (isSimplexGeneratorMatrix_iff.mp hG).mapsTo (Set.mem_univ i)

/-- Distinct coordinate indices of a binary simplex generator matrix have distinct columns. -/
theorem IsSimplexGeneratorMatrix.col_injective {k : ℕ} {ι : Type*}
    {G : Matrix (Fin k) ι (ZMod 2)} (hG : IsSimplexGeneratorMatrix G) :
    Function.Injective G.col :=
  Set.injOn_univ.mp (isSimplexGeneratorMatrix_iff.mp hG).injOn

/-- Every nonzero vector in `Fin k → ZMod 2` occurs as a column of a binary simplex generator
matrix. -/
theorem IsSimplexGeneratorMatrix.exists_col_eq {k : ℕ} {ι : Type*}
    {G : Matrix (Fin k) ι (ZMod 2)} (hG : IsSimplexGeneratorMatrix G)
    {v : Fin k → ZMod 2} (hv : v ≠ 0) : ∃ i : ι, G.col i = v := by
  obtain ⟨i, -, hi⟩ := (isSimplexGeneratorMatrix_iff.mp hG).surjOn hv
  exact ⟨i, hi⟩

private noncomputable def simplexColEquivNonzeroBitVec {k : ℕ} {ι : Type*}
    {G : Matrix (Fin k) ι (ZMod 2)} (hG : IsSimplexGeneratorMatrix G) :
    ι ≃ NonzeroBitVec k :=
  Equiv.ofBijective (fun i ↦ ⟨G.col i, hG.col_ne_zero i⟩)
    ⟨fun _ _ h ↦ hG.col_injective (congrArg Subtype.val h),
      fun v ↦ let ⟨i, hi⟩ := hG.exists_col_eq v.2; ⟨i, Subtype.ext hi⟩⟩

/-- Any finite index set of a `k`-row binary simplex generator matrix has cardinality
`2 ^ k - 1`. -/
theorem IsSimplexGeneratorMatrix.card_eq {k : ℕ} {ι : Type*} [Fintype ι]
    {G : Matrix (Fin k) ι (ZMod 2)} (hG : IsSimplexGeneratorMatrix G) :
    Fintype.card ι = 2 ^ k - 1 := by
  rw [Fintype.card_congr (simplexColEquivNonzeroBitVec hG), card_nonzeroBitVec]

/-- Any two `k`-row binary simplex generator matrices differ by a unique column bijection
`e : ι₁ ≃ ι₂` via `G₁ = G₂.submatrix id e`. -/
theorem exists_equiv_submatrix_of_isSimplexGeneratorMatrix {k : ℕ} {ι₁ ι₂ : Type*}
    {G₁ : Matrix (Fin k) ι₁ (ZMod 2)} {G₂ : Matrix (Fin k) ι₂ (ZMod 2)}
    (h₁ : IsSimplexGeneratorMatrix G₁) (h₂ : IsSimplexGeneratorMatrix G₂) :
    ∃ e : ι₁ ≃ ι₂, G₁ = G₂.submatrix id e := by
  let e₁ := simplexColEquivNonzeroBitVec h₁
  let e₂ := simplexColEquivNonzeroBitVec h₂
  refine ⟨e₁.trans e₂.symm, ?_⟩
  ext u i
  have hcol : (e₂ (e₂.symm (e₁ i))).1 = (e₁ i).1 := congrArg Subtype.val (e₂.apply_symm_apply _)
  exact (congrFun hcol u).symm

/-- The upstream Hamming parity-check matrix `TauCeti.hammingParityCheckMatrix k` is a binary
simplex generator matrix. -/
theorem isSimplexGeneratorMatrix_hammingParityCheckMatrix (k : ℕ) :
    IsSimplexGeneratorMatrix (TauCeti.hammingParityCheckMatrix k) := by
  rw [isSimplexGeneratorMatrix_iff]
  refine ⟨fun v _ ↦ v.2, fun v₁ _ v₂ _ h ↦ NonzeroBitVec.ext h, fun w hw ↦ ?_⟩
  exact ⟨⟨w, hw⟩, Set.mem_univ _, rfl⟩

/-- The concrete `Fin (2 ^ k - 1)`-indexed **binary simplex generator matrix**, whose `j`-th column
records the `k`-bit binary expansion of the positive integer `j + 1 ∈ {1, …, 2 ^ k - 1}`. -/
def simplexGeneratorMatrix (k : ℕ) : Matrix (Fin k) (Fin (2 ^ k - 1)) (ZMod 2) :=
  Matrix.of fun i j ↦ if (j.1 + 1).testBit i.1 then 1 else 0

/-- Explicit matrix definition of `simplexGeneratorMatrix`. -/
theorem simplexGeneratorMatrix_def (k : ℕ) :
    simplexGeneratorMatrix k =
      Matrix.of fun i j ↦ if (j.1 + 1).testBit i.1 then 1 else 0 :=
  (rfl)

/-- Entrywise formula for `simplexGeneratorMatrix k`. -/
@[simp, grind =]
theorem simplexGeneratorMatrix_apply (k : ℕ) (i : Fin k) (j : Fin (2 ^ k - 1)) :
    simplexGeneratorMatrix k i j = if (j.1 + 1).testBit i.1 then 1 else 0 :=
  (rfl)

/-- `simplexGeneratorMatrix k` is a binary simplex generator matrix. -/
theorem isSimplexGeneratorMatrix_simplexGeneratorMatrix (k : ℕ) :
    IsSimplexGeneratorMatrix (simplexGeneratorMatrix k) := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hne : ∀ j : Fin (2 ^ k - 1), (simplexGeneratorMatrix k).col j ≠ 0 := by
    intro j hj
    have hlt : j.1 + 1 < 2 ^ k := by omega
    have hzero : j.1 + 1 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro m
      rw [Nat.zero_testBit]
      by_cases hm : m < k
      · have hjm : (simplexGeneratorMatrix k).col j ⟨m, hm⟩ = 0 := congrFun hj ⟨m, hm⟩
        simp only [Matrix.col_apply, simplexGeneratorMatrix_apply] at hjm
        cases hbit : (j.1 + 1).testBit m
        · rfl
        · simp [hbit] at hjm
      · exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
  have hinj : Function.Injective (simplexGeneratorMatrix k).col := by
    intro j₁ j₂ hj
    have hlt₁ : j₁.1 + 1 < 2 ^ k := by omega
    have hlt₂ : j₂.1 + 1 < 2 ^ k := by omega
    have heq : j₁.1 + 1 = j₂.1 + 1 := by
      apply Nat.eq_of_testBit_eq
      intro m
      by_cases hm : m < k
      · have hjm : (simplexGeneratorMatrix k).col j₁ ⟨m, hm⟩ =
            (simplexGeneratorMatrix k).col j₂ ⟨m, hm⟩ := congrFun hj ⟨m, hm⟩
        simp only [Matrix.col_apply, simplexGeneratorMatrix_apply] at hjm
        cases hb₁ : (j₁.1 + 1).testBit m <;> cases hb₂ : (j₂.1 + 1).testBit m
        · rfl
        · simp [hb₁, hb₂] at hjm
        · simp [hb₁, hb₂] at hjm
        · rfl
      · have h₁ : (j₁.1 + 1).testBit m = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hlt₁ (Nat.pow_le_pow_right (by decide) (by omega)))
        have h₂ : (j₂.1 + 1).testBit m = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hlt₂ (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h₁, h₂]
    exact Fin.ext (by omega)
  let f : Fin (2 ^ k - 1) → NonzeroBitVec k := fun j ↦ ⟨(simplexGeneratorMatrix k).col j, hne j⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ hinj (congrArg Subtype.val h)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_fin, card_nonzeroBitVec]⟩
  rw [isSimplexGeneratorMatrix_iff]
  refine ⟨fun j _ ↦ hne j, fun j₁ _ j₂ _ h ↦ hinj h, fun v hv ↦ ?_⟩
  obtain ⟨j, hj⟩ := hf_bij.2 ⟨v, hv⟩
  exact ⟨j, Set.mem_univ j, congrArg Subtype.val hj⟩

private lemma generatedBy_hammingParityCheckMatrix_eq_euclideanDual (k : ℕ) :
    (TauCeti.hammingParityCheckMatrix k).generatedBy =
      (TauCeti.binaryHammingCode k).euclideanDual := by
  rw [← LinearCode.isGeneratorMatrix_def,
    ← LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual]
  exact TauCeti.isParityCheckMatrix_binaryHammingCode k

/-- The row space `(simplexGeneratorMatrix k).generatedBy` is permutation equivalent to the
Euclidean dual `(TauCeti.binaryHammingCode k).euclideanDual` of the binary Hamming code. -/
theorem isPermutationEquivalent_generatedBy_simplexGeneratorMatrix_euclideanDual_binaryHammingCode
    (k : ℕ) :
    TauCeti.IsPermutationEquivalent (simplexGeneratorMatrix k).generatedBy
      (TauCeti.binaryHammingCode k).euclideanDual := by
  obtain ⟨e, he⟩ := exists_equiv_submatrix_of_isSimplexGeneratorMatrix
    (isSimplexGeneratorMatrix_simplexGeneratorMatrix k)
    (isSimplexGeneratorMatrix_hammingParityCheckMatrix k)
  rw [he, Matrix.generatedBy_submatrix_equiv, ← TauCeti.reindex_def,
    generatedBy_hammingParityCheckMatrix_eq_euclideanDual]
  exact TauCeti.isPermutationEquivalent_reindex _ e

/-- The binary simplex code `(simplexGeneratorMatrix k).generatedBy` has exact dimension `k`. -/
theorem finrank_generatedBy_simplexGeneratorMatrix (k : ℕ) :
    Module.finrank (ZMod 2) (simplexGeneratorMatrix k).generatedBy = k := by
  rw [(isPermutationEquivalent_generatedBy_simplexGeneratorMatrix_euclideanDual_binaryHammingCode
    k).finrank_eq]
  have hdual := Submodule.finrank_add_finrank_euclideanDual (TauCeti.binaryHammingCode k)
  rw [TauCeti.finrank_binaryHammingCode, TauCeti.card_nonzeroBitVec] at hdual
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  omega

/-- Any `k`-row binary simplex generator matrix `G` serves a request batch `r` if and only if
`simplexGeneratorMatrix k` serves `r`. -/
theorem IsSimplexGeneratorMatrix.canServeRequests_iff {k : ℕ} {ι : Type*}
    {G : Matrix (Fin k) ι (ZMod 2)} (hG : IsSimplexGeneratorMatrix G) {t : ℕ}
    (r : Fin t → (Fin k → ZMod 2)) :
    CanServeRequests G r ↔ CanServeRequests (simplexGeneratorMatrix k) r := by
  obtain ⟨e, rfl⟩ := exists_equiv_submatrix_of_isSimplexGeneratorMatrix hG
    (isSimplexGeneratorMatrix_simplexGeneratorMatrix k)
  exact canServeRequests_submatrix_id_equiv (simplexGeneratorMatrix k) e r

/-- Any `k`-row binary simplex generator matrix `G` serves `r` with width bound `w` if and only if
`simplexGeneratorMatrix k` serves `r` with width bound `w`. -/
theorem IsSimplexGeneratorMatrix.canServeRequestsBounded_iff {k : ℕ} {ι : Type*}
    {G : Matrix (Fin k) ι (ZMod 2)} (hG : IsSimplexGeneratorMatrix G) (w : ℕ) {t : ℕ}
    (r : Fin t → (Fin k → ZMod 2)) :
    CanServeRequestsBounded G w r ↔ CanServeRequestsBounded (simplexGeneratorMatrix k) w r := by
  obtain ⟨e, rfl⟩ := exists_equiv_submatrix_of_isSimplexGeneratorMatrix hG
    (isSimplexGeneratorMatrix_simplexGeneratorMatrix k)
  exact canServeRequestsBounded_submatrix_id_equiv (simplexGeneratorMatrix k) e w r

/-- Any `k`-row binary simplex generator matrix `G` is a `t`-PIR matrix if and only if
`simplexGeneratorMatrix k` is a `t`-PIR matrix. -/
theorem IsSimplexGeneratorMatrix.isPIRMatrix_iff {k : ℕ} {ι : Type*}
    {G : Matrix (Fin k) ι (ZMod 2)} (hG : IsSimplexGeneratorMatrix G) (t : ℕ) :
    IsPIRMatrix G t ↔ IsPIRMatrix (simplexGeneratorMatrix k) t := by
  obtain ⟨e, rfl⟩ := exists_equiv_submatrix_of_isSimplexGeneratorMatrix hG
    (isSimplexGeneratorMatrix_simplexGeneratorMatrix k)
  exact isPIRMatrix_submatrix_id_equiv (simplexGeneratorMatrix k) e t

/-- Any `k`-row binary simplex generator matrix `G` is a `t`-batch matrix if and only if
`simplexGeneratorMatrix k` is a `t`-batch matrix. -/
theorem IsSimplexGeneratorMatrix.isBatchMatrix_iff {k : ℕ} {ι : Type*}
    {G : Matrix (Fin k) ι (ZMod 2)} (hG : IsSimplexGeneratorMatrix G) (t : ℕ) :
    IsBatchMatrix G t ↔ IsBatchMatrix (simplexGeneratorMatrix k) t := by
  obtain ⟨e, rfl⟩ := exists_equiv_submatrix_of_isSimplexGeneratorMatrix hG
    (isSimplexGeneratorMatrix_simplexGeneratorMatrix k)
  exact isBatchMatrix_submatrix_id_equiv (simplexGeneratorMatrix k) e t

/-- Any `k`-row binary simplex generator matrix `G` is a `t`-functional batch matrix if and only if
`simplexGeneratorMatrix k` is a `t`-functional batch matrix. -/
theorem IsSimplexGeneratorMatrix.isFunctionalBatchMatrix_iff {k : ℕ} {ι : Type*}
    {G : Matrix (Fin k) ι (ZMod 2)} (hG : IsSimplexGeneratorMatrix G) (t : ℕ) :
    IsFunctionalBatchMatrix G t ↔ IsFunctionalBatchMatrix (simplexGeneratorMatrix k) t := by
  obtain ⟨e, rfl⟩ := exists_equiv_submatrix_of_isSimplexGeneratorMatrix hG
    (isSimplexGeneratorMatrix_simplexGeneratorMatrix k)
  exact isFunctionalBatchMatrix_submatrix_id_equiv (simplexGeneratorMatrix k) e t

end SimplexGeneratorMatrix

/-! ### Canonical open conjectures on binary simplex batch codes and small-dimension base cases -/

section SimplexBatchConjectures

/-- The **simplex functional batch conjecture at dimension `k`**: `simplexGeneratorMatrix k` is a
`2 ^ (k - 1)`-functional batch matrix. -/
def SimplexFunctionalBatchConjectureAt (k : ℕ) : Prop :=
  IsFunctionalBatchMatrix (simplexGeneratorMatrix k) (2 ^ (k - 1))

/-- Explicit definition of `SimplexFunctionalBatchConjectureAt`. -/
theorem simplexFunctionalBatchConjectureAt_def (k : ℕ) :
    SimplexFunctionalBatchConjectureAt k =
      IsFunctionalBatchMatrix (simplexGeneratorMatrix k) (2 ^ (k - 1)) :=
  (rfl)

/-- Unfolding equivalence for `SimplexFunctionalBatchConjectureAt`. -/
@[simp, grind =]
theorem simplexFunctionalBatchConjectureAt_iff {k : ℕ} :
    SimplexFunctionalBatchConjectureAt k ↔
      IsFunctionalBatchMatrix (simplexGeneratorMatrix k) (2 ^ (k - 1)) :=
  Iff.rfl

/-- The **simplex functional batch conjecture** (Zhang–Etzion–Yaakobi): for every `k ≥ 1`, the
binary `[2 ^ k - 1, k, 2 ^ (k - 1)]_2` simplex generator matrix is a `2 ^ (k - 1)`-functional
batch matrix. -/
def SimplexFunctionalBatchConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → SimplexFunctionalBatchConjectureAt k

/-- Explicit definition of `SimplexFunctionalBatchConjecture`. -/
theorem simplexFunctionalBatchConjecture_def :
    SimplexFunctionalBatchConjecture = ∀ k : ℕ, 1 ≤ k → SimplexFunctionalBatchConjectureAt k :=
  (rfl)

/-- Unfolding equivalence for `SimplexFunctionalBatchConjecture`. -/
@[simp, grind =]
theorem simplexFunctionalBatchConjecture_iff :
    SimplexFunctionalBatchConjecture ↔ ∀ k : ℕ, 1 ≤ k → SimplexFunctionalBatchConjectureAt k :=
  Iff.rfl

/-- Instantiates `SimplexFunctionalBatchConjecture` at any dimension `k ≥ 1`. -/
theorem SimplexFunctionalBatchConjecture.at_of_one_le (h : SimplexFunctionalBatchConjecture)
    {k : ℕ} (hk : 1 ≤ k) : SimplexFunctionalBatchConjectureAt k :=
  simplexFunctionalBatchConjecture_iff.mp h k hk

/-- The **bounded width-`2` simplex functional batch conjecture at dimension `k`**: every batch of
`2 ^ (k - 1)` nonzero linear requests can be served by `simplexGeneratorMatrix k` using pairwise
disjoint recovery sets of cardinality at most `2`. -/
def SimplexBoundedBatchConjectureAt (k : ℕ) : Prop :=
  ∀ r : Fin (2 ^ (k - 1)) → (Fin k → ZMod 2), (∀ j : Fin (2 ^ (k - 1)), r j ≠ 0) →
    CanServeRequestsBounded (simplexGeneratorMatrix k) 2 r

/-- Explicit definition of `SimplexBoundedBatchConjectureAt`. -/
theorem simplexBoundedBatchConjectureAt_def (k : ℕ) :
    SimplexBoundedBatchConjectureAt k =
      (∀ r : Fin (2 ^ (k - 1)) → (Fin k → ZMod 2), (∀ j : Fin (2 ^ (k - 1)), r j ≠ 0) →
        CanServeRequestsBounded (simplexGeneratorMatrix k) 2 r) :=
  (rfl)

/-- Unfolding equivalence for `SimplexBoundedBatchConjectureAt`. -/
@[simp, grind =]
theorem simplexBoundedBatchConjectureAt_iff {k : ℕ} :
    SimplexBoundedBatchConjectureAt k ↔
      ∀ r : Fin (2 ^ (k - 1)) → (Fin k → ZMod 2), (∀ j : Fin (2 ^ (k - 1)), r j ≠ 0) →
        CanServeRequestsBounded (simplexGeneratorMatrix k) 2 r :=
  Iff.rfl

/-- The **bounded width-`2` simplex functional batch conjecture** (Wang–Kiah–Cassuto–Bruck /
Hollmann–Khathuria–Riet–Skachek): for every `k ≥ 1`, `SimplexBoundedBatchConjectureAt k` holds. -/
def SimplexBoundedBatchConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → SimplexBoundedBatchConjectureAt k

/-- Explicit definition of `SimplexBoundedBatchConjecture`. -/
theorem simplexBoundedBatchConjecture_def :
    SimplexBoundedBatchConjecture = ∀ k : ℕ, 1 ≤ k → SimplexBoundedBatchConjectureAt k :=
  (rfl)

/-- Unfolding equivalence for `SimplexBoundedBatchConjecture`. -/
@[simp, grind =]
theorem simplexBoundedBatchConjecture_iff :
    SimplexBoundedBatchConjecture ↔ ∀ k : ℕ, 1 ≤ k → SimplexBoundedBatchConjectureAt k :=
  Iff.rfl

/-- Instantiates `SimplexBoundedBatchConjecture` at any dimension `k ≥ 1`. -/
theorem SimplexBoundedBatchConjecture.at_of_one_le (h : SimplexBoundedBatchConjecture) {k : ℕ}
    (hk : 1 ≤ k) : SimplexBoundedBatchConjectureAt k :=
  simplexBoundedBatchConjecture_iff.mp h k hk

/-- The **combinatorial pairwise-sum conjecture at dimension `k`**: for every `2 ^ (k - 1)`-tuple
of nonzero vectors `r j ∈ (Fin k → ZMod 2)`, there exist pairwise distinct nonzero vectors `x j`
whose nonzero sums `x j + r j ≠ 0` are pairwise distinct and disjoint from the family `x`. -/
def SimplexPairwiseSumConjectureAt (k : ℕ) : Prop :=
  ∀ r : Fin (2 ^ (k - 1)) → (Fin k → ZMod 2), (∀ j : Fin (2 ^ (k - 1)), r j ≠ 0) →
    ∃ x : Fin (2 ^ (k - 1)) → (Fin k → ZMod 2),
      Function.Injective x ∧
        (∀ j, x j ≠ 0) ∧
        (∀ i j, i ≠ j → x i + r i ≠ 0 → x j + r j ≠ 0 → x i + r i ≠ x j + r j) ∧
        (∀ i j, x j + r j ≠ 0 → x i ≠ x j + r j)

/-- Explicit definition of `SimplexPairwiseSumConjectureAt`. -/
theorem simplexPairwiseSumConjectureAt_def (k : ℕ) :
    SimplexPairwiseSumConjectureAt k =
      (∀ r : Fin (2 ^ (k - 1)) → (Fin k → ZMod 2), (∀ j : Fin (2 ^ (k - 1)), r j ≠ 0) →
        ∃ x : Fin (2 ^ (k - 1)) → (Fin k → ZMod 2),
          Function.Injective x ∧
            (∀ j, x j ≠ 0) ∧
            (∀ i j, i ≠ j → x i + r i ≠ 0 → x j + r j ≠ 0 → x i + r i ≠ x j + r j) ∧
            (∀ i j, x j + r j ≠ 0 → x i ≠ x j + r j)) :=
  (rfl)

/-- Unfolding equivalence for `SimplexPairwiseSumConjectureAt`. -/
@[simp, grind =]
theorem simplexPairwiseSumConjectureAt_iff {k : ℕ} :
    SimplexPairwiseSumConjectureAt k ↔
      ∀ r : Fin (2 ^ (k - 1)) → (Fin k → ZMod 2), (∀ j : Fin (2 ^ (k - 1)), r j ≠ 0) →
        ∃ x : Fin (2 ^ (k - 1)) → (Fin k → ZMod 2),
          Function.Injective x ∧
            (∀ j, x j ≠ 0) ∧
            (∀ i j, i ≠ j → x i + r i ≠ 0 → x j + r j ≠ 0 → x i + r i ≠ x j + r j) ∧
            (∀ i j, x j + r j ≠ 0 → x i ≠ x j + r j) :=
  Iff.rfl

/-- The **combinatorial pairwise-sum conjecture** across all positive dimensions `k ≥ 1`. -/
def SimplexPairwiseSumConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → SimplexPairwiseSumConjectureAt k

/-- Explicit definition of `SimplexPairwiseSumConjecture`. -/
theorem simplexPairwiseSumConjecture_def :
    SimplexPairwiseSumConjecture = ∀ k : ℕ, 1 ≤ k → SimplexPairwiseSumConjectureAt k :=
  (rfl)

/-- Unfolding equivalence for `SimplexPairwiseSumConjecture`. -/
@[simp, grind =]
theorem simplexPairwiseSumConjecture_iff :
    SimplexPairwiseSumConjecture ↔ ∀ k : ℕ, 1 ≤ k → SimplexPairwiseSumConjectureAt k :=
  Iff.rfl

/-- Instantiates `SimplexPairwiseSumConjecture` at any dimension `k ≥ 1`. -/
theorem SimplexPairwiseSumConjecture.at_of_one_le (h : SimplexPairwiseSumConjecture) {k : ℕ}
    (hk : 1 ≤ k) : SimplexPairwiseSumConjectureAt k :=
  simplexPairwiseSumConjecture_iff.mp h k hk

/-- Width-`2` bounded batch serviceability at dimension `k` implies functional batch
serviceability at dimension `k`. -/
theorem SimplexBoundedBatchConjectureAt.simplexFunctionalBatchConjectureAt {k : ℕ}
    (h : SimplexBoundedBatchConjectureAt k) : SimplexFunctionalBatchConjectureAt k :=
  simplexFunctionalBatchConjectureAt_iff.mpr <|
    isFunctionalBatchMatrix_iff.mpr fun r hr ↦
      (simplexBoundedBatchConjectureAt_iff.mp h r hr).canServeRequests

/-- `SimplexBoundedBatchConjecture` implies `SimplexFunctionalBatchConjecture`. -/
theorem SimplexBoundedBatchConjecture.simplexFunctionalBatchConjecture
    (h : SimplexBoundedBatchConjecture) : SimplexFunctionalBatchConjecture :=
  simplexFunctionalBatchConjecture_iff.mpr fun _ hk ↦
    (h.at_of_one_le hk).simplexFunctionalBatchConjectureAt

private lemma zmod_two_vec_add_self {κ : Type*} (v : κ → ZMod 2) : v + v = 0 := by
  have h2 : ∀ c : ZMod 2, c + c = 0 := by decide
  ext i
  exact h2 (v i)

private lemma zmod_two_vec_add_cancel_left {κ : Type*} (u v : κ → ZMod 2) :
    u + (u + v) = v := by
  rw [← add_assoc, zmod_two_vec_add_self, zero_add]

private lemma zmod_two_vec_add_eq_zero_iff {κ : Type*} {u v : κ → ZMod 2} :
    u + v = 0 ↔ u = v := by
  constructor
  · intro h
    have h' := congrArg (u + ·) h
    simpa [zmod_two_vec_add_cancel_left] using h'.symm
  · rintro rfl
    exact zmod_two_vec_add_self u

/-- `SimplexPairwiseSumConjectureAt k` implies `SimplexBoundedBatchConjectureAt k` by taking
singleton columns `{x j}` when `x j = r j` and column pairs `{x j, x j + r j}` when
`x j + r j ≠ 0`. -/
theorem SimplexPairwiseSumConjectureAt.simplexBoundedBatchConjectureAt {k : ℕ}
    (h : SimplexPairwiseSumConjectureAt k) : SimplexBoundedBatchConjectureAt k := by
  rw [simplexBoundedBatchConjectureAt_iff]
  intro r hr
  obtain ⟨x, hx_inj, hx_ne, hsum_inj, hx_ne_sum⟩ :=
    simplexPairwiseSumConjectureAt_iff.mp h r hr
  have hG := isSimplexGeneratorMatrix_simplexGeneratorMatrix k
  let idx : ∀ v : Fin k → ZMod 2, v ≠ 0 → Fin (2 ^ k - 1) :=
    fun v hv ↦ (hG.exists_col_eq hv).choose
  have hidx : ∀ (v : Fin k → ZMod 2) (hv : v ≠ 0),
      (simplexGeneratorMatrix k).col (idx v hv) = v :=
    fun v hv ↦ (hG.exists_col_eq hv).choose_spec
  let I : Fin (2 ^ (k - 1)) → Finset (Fin (2 ^ k - 1)) := fun j ↦
    if hsum : x j + r j = 0 then
      {idx (x j) (hx_ne j)}
    else
      {idx (x j) (hx_ne j), idx (x j + r j) hsum}
  have hmem : ∀ j c, c ∈ I j →
      (simplexGeneratorMatrix k).col c = x j ∨
        (x j + r j ≠ 0 ∧ (simplexGeneratorMatrix k).col c = x j + r j) := by
    intro j c hc
    dsimp only [I] at hc
    split_ifs at hc with hsum
    · rw [Finset.mem_singleton] at hc
      subst hc
      exact Or.inl (hidx (x j) (hx_ne j))
    · rw [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Or.inl (hidx (x j) (hx_ne j))
      · exact Or.inr ⟨hsum, hidx (x j + r j) hsum⟩
  refine canServeRequestsBounded_iff.mpr ⟨I, ?_, ?_⟩
  · intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
    rcases hmem j₁ c hc₁ with h₁ | ⟨hs₁, h₁⟩ <;> rcases hmem j₂ c hc₂ with h₂ | ⟨hs₂, h₂⟩
    · exact hne (hx_inj (h₁.symm.trans h₂))
    · exact hx_ne_sum j₁ j₂ hs₂ (h₁.symm.trans h₂)
    · exact hx_ne_sum j₂ j₁ hs₁ (h₂.symm.trans h₁)
    · exact hsum_inj j₁ j₂ hne hs₁ hs₂ (h₁.symm.trans h₂)
  · intro j
    dsimp only [I]
    split_ifs with hsum
    · refine ⟨by simp, ?_⟩
      rw [Finset.sum_singleton, hidx (x j) (hx_ne j), zmod_two_vec_add_eq_zero_iff.mp hsum]
    · refine ⟨(Finset.card_insert_le _ _).trans (by simp), ?_⟩
      have hne_idx : idx (x j) (hx_ne j) ≠ idx (x j + r j) hsum := by
        intro heq
        have hcol := congrArg (simplexGeneratorMatrix k).col heq
        rw [hidx (x j) (hx_ne j), hidx (x j + r j) hsum] at hcol
        exact hx_ne_sum j j hsum hcol
      rw [Finset.sum_pair hne_idx, hidx (x j) (hx_ne j), hidx (x j + r j) hsum,
        zmod_two_vec_add_cancel_left]

/-- `SimplexBoundedBatchConjectureAt k` implies `SimplexPairwiseSumConjectureAt k` by selecting
one column `x j` from each nonempty width-`≤ 2` recovery set `I j`. -/
theorem SimplexBoundedBatchConjectureAt.simplexPairwiseSumConjectureAt {k : ℕ}
    (h : SimplexBoundedBatchConjectureAt k) : SimplexPairwiseSumConjectureAt k := by
  rw [simplexPairwiseSumConjectureAt_iff]
  intro r hr
  obtain ⟨I, hdisj, hI⟩ :=
    canServeRequestsBounded_iff.mp (simplexBoundedBatchConjectureAt_iff.mp h r hr)
  have hG := isSimplexGeneratorMatrix_simplexGeneratorMatrix k
  have hne : ∀ j, (I j).Nonempty := by
    intro j
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum := (hI j).2
    rw [hempty, Finset.sum_empty] at hsum
    exact hr j hsum.symm
  let a : Fin (2 ^ (k - 1)) → Fin (2 ^ k - 1) := fun j ↦ (hne j).choose
  have ha : ∀ j, a j ∈ I j := fun j ↦ (hne j).choose_spec
  let x : Fin (2 ^ (k - 1)) → (Fin k → ZMod 2) := fun j ↦ (simplexGeneratorMatrix k).col (a j)
  have hpartner : ∀ j, x j + r j ≠ 0 →
      ∃ b ∈ I j, b ≠ a j ∧ x j + r j = (simplexGeneratorMatrix k).col b := by
    intro j hsum
    have herase_sum : x j + r j = ∑ i ∈ (I j).erase (a j), (simplexGeneratorMatrix k).col i := by
      have hsplit := Finset.add_sum_erase (I j) (simplexGeneratorMatrix k).col (ha j)
      rw [(hI j).2] at hsplit
      have hadd := congrArg (x j + ·) hsplit.symm
      simpa [x, zmod_two_vec_add_cancel_left] using hadd
    have herase_ne : ((I j).erase (a j)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at herase_sum
      exact hsum herase_sum
    have hcard_le : #((I j).erase (a j)) ≤ 1 := by
      have hc := Finset.card_erase_of_mem (ha j)
      have hle := (hI j).1
      omega
    have hcard_eq : #((I j).erase (a j)) = 1 :=
      le_antisymm hcard_le (Finset.card_pos.mpr herase_ne)
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard_eq
    have hb_mem : b ∈ (I j).erase (a j) := by rw [hb]; exact Finset.mem_singleton_self b
    rw [hb, Finset.sum_singleton] at herase_sum
    exact ⟨b, Finset.mem_of_mem_erase hb_mem, (Finset.mem_erase.mp hb_mem).1, herase_sum⟩
  refine ⟨x, ?_, fun j ↦ hG.col_ne_zero (a j), ?_, ?_⟩
  · intro i j hij
    have haij : a i = a j := hG.col_injective hij
    by_contra hne_ij
    exact Finset.disjoint_left.mp (hdisj hne_ij) (ha i) (haij ▸ ha j)
  · intro i j hij hsi hsj heq
    obtain ⟨b₁, hb₁, -, hcol₁⟩ := hpartner i hsi
    obtain ⟨b₂, hb₂, -, hcol₂⟩ := hpartner j hsj
    have hb_eq : b₁ = b₂ := hG.col_injective (hcol₁.symm.trans (heq.trans hcol₂))
    exact Finset.disjoint_left.mp (hdisj hij) hb₁ (hb_eq ▸ hb₂)
  · intro i j hsj heq
    obtain ⟨b, hb_mem, hb_ne, hcol⟩ := hpartner j hsj
    have hab : a i = b := hG.col_injective (heq.trans hcol)
    by_cases hij : i = j
    · subst hij
      exact hb_ne hab.symm
    · exact Finset.disjoint_left.mp (hdisj hij) (ha i) (hab ▸ hb_mem)

/-- Equivalence between the width-`2` bounded batch conjecture and the combinatorial pairwise-sum
conjecture at each dimension `k`. -/
theorem simplexBoundedBatchConjectureAt_iff_simplexPairwiseSumConjectureAt (k : ℕ) :
    SimplexBoundedBatchConjectureAt k ↔ SimplexPairwiseSumConjectureAt k :=
  ⟨SimplexBoundedBatchConjectureAt.simplexPairwiseSumConjectureAt,
    SimplexPairwiseSumConjectureAt.simplexBoundedBatchConjectureAt⟩

/-- `SimplexPairwiseSumConjecture` implies `SimplexBoundedBatchConjecture`. -/
theorem SimplexPairwiseSumConjecture.simplexBoundedBatchConjecture
    (h : SimplexPairwiseSumConjecture) : SimplexBoundedBatchConjecture :=
  simplexBoundedBatchConjecture_iff.mpr fun _ hk ↦
    (h.at_of_one_le hk).simplexBoundedBatchConjectureAt

/-- `SimplexBoundedBatchConjecture` implies `SimplexPairwiseSumConjecture`. -/
theorem SimplexBoundedBatchConjecture.simplexPairwiseSumConjecture
    (h : SimplexBoundedBatchConjecture) : SimplexPairwiseSumConjecture :=
  simplexPairwiseSumConjecture_iff.mpr fun _ hk ↦
    (h.at_of_one_le hk).simplexPairwiseSumConjectureAt

/-- Equivalence between `SimplexBoundedBatchConjecture` and `SimplexPairwiseSumConjecture`. -/
theorem simplexBoundedBatchConjecture_iff_simplexPairwiseSumConjecture :
    SimplexBoundedBatchConjecture ↔ SimplexPairwiseSumConjecture :=
  ⟨SimplexBoundedBatchConjecture.simplexPairwiseSumConjecture,
    SimplexPairwiseSumConjecture.simplexBoundedBatchConjecture⟩

/-- `SimplexPairwiseSumConjectureAt k` implies `SimplexFunctionalBatchConjectureAt k`. -/
theorem SimplexPairwiseSumConjectureAt.simplexFunctionalBatchConjectureAt {k : ℕ}
    (h : SimplexPairwiseSumConjectureAt k) : SimplexFunctionalBatchConjectureAt k :=
  h.simplexBoundedBatchConjectureAt.simplexFunctionalBatchConjectureAt

/-- `SimplexPairwiseSumConjecture` implies `SimplexFunctionalBatchConjecture`. -/
theorem SimplexPairwiseSumConjecture.simplexFunctionalBatchConjecture
    (h : SimplexPairwiseSumConjecture) : SimplexFunctionalBatchConjecture :=
  h.simplexBoundedBatchConjecture.simplexFunctionalBatchConjecture

/-- Unconditional dimension-`1` base case of `SimplexPairwiseSumConjectureAt`. -/
theorem simplexPairwiseSumConjectureAt_one : SimplexPairwiseSumConjectureAt 1 := by
  rw [simplexPairwiseSumConjectureAt_iff]
  intro r hr
  exact ⟨r, fun _ _ _ ↦ Fin.ext (by omega), hr,
    fun _ _ hij ↦ absurd (Fin.ext (by omega)) hij,
    fun _ j hsum ↦ absurd (zmod_two_vec_add_self (r j)) hsum⟩

/-- Unconditional dimension-`1` base case of `SimplexBoundedBatchConjectureAt`. -/
theorem simplexBoundedBatchConjectureAt_one : SimplexBoundedBatchConjectureAt 1 :=
  simplexPairwiseSumConjectureAt_one.simplexBoundedBatchConjectureAt

/-- Unconditional dimension-`1` base case of `SimplexFunctionalBatchConjectureAt`. -/
theorem simplexFunctionalBatchConjectureAt_one : SimplexFunctionalBatchConjectureAt 1 :=
  simplexBoundedBatchConjectureAt_one.simplexFunctionalBatchConjectureAt

/-- Unconditional dimension-`2` base case of `SimplexPairwiseSumConjectureAt` (`[3, 2, 2]_2`
simplex code). -/
theorem simplexPairwiseSumConjectureAt_two : SimplexPairwiseSumConjectureAt 2 := by
  rw [simplexPairwiseSumConjectureAt_iff]
  intro r hr
  by_cases h01 : r 0 = r 1
  · let v : Fin 2 → ZMod 2 := r 0
    have hv0 : v ≠ 0 := hr 0
    let w : Fin 2 → ZMod 2 :=
      if v 0 = 0 then ![1, 0] else if v 1 = 0 then ![0, 1] else ![1, 0]
    have hw0 : w ≠ 0 := by
      dsimp only [w]
      split_ifs <;> intro h <;> have h' := congrFun h 0 <;> have h'' := congrFun h 1 <;>
        simp at h' h''
    have hwv : w ≠ v := by
      dsimp only [w]
      split_ifs with hv_0 hv_1
      · intro h
        have h' := congrFun h 0
        simp [hv_0] at h'
      · intro h
        have h' := congrFun h 1
        simp [hv_1] at h'
      · intro h
        have h' := congrFun h 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h'
        exact hv_1 h'.symm
    let x : Fin 2 → (Fin 2 → ZMod 2) := fun j ↦ if j = 0 then v else w
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [x]
    · intro j
      fin_cases j <;> simp [x, hv0, hw0]
    · intro i j hij hsi hsj
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact absurd (zmod_two_vec_add_self v) (by simpa [x, v] using hsi)
      · exact absurd (zmod_two_vec_add_self v) (by simpa [x, v] using hsj)
      · exact absurd rfl hij
    · intro i j hsj heq
      fin_cases j
      · exact absurd (zmod_two_vec_add_self v) (by simpa [x, v] using hsj)
      · fin_cases i
        · have h' : v = w + v := by simpa [x, v, ← h01] using heq
          have h'' := congrArg (v + ·) h'
          rw [zmod_two_vec_add_self, add_comm w v, zmod_two_vec_add_cancel_left] at h''
          exact hw0 h''.symm
        · have h' : w = w + v := by simpa [x, v, ← h01] using heq
          have h'' := congrArg (w + ·) h'
          rw [zmod_two_vec_add_self, zmod_two_vec_add_cancel_left] at h''
          exact hv0 h''.symm
  · refine ⟨r, ?_, hr, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i _ _ hsi
      exact absurd (zmod_two_vec_add_self (r i)) hsi
    · intro _ j hsj
      exact absurd (zmod_two_vec_add_self (r j)) hsj

/-- Unconditional dimension-`2` base case of `SimplexBoundedBatchConjectureAt`. -/
theorem simplexBoundedBatchConjectureAt_two : SimplexBoundedBatchConjectureAt 2 :=
  simplexPairwiseSumConjectureAt_two.simplexBoundedBatchConjectureAt

/-- Unconditional dimension-`2` base case of `SimplexFunctionalBatchConjectureAt`. -/
theorem simplexFunctionalBatchConjectureAt_two : SimplexFunctionalBatchConjectureAt 2 :=
  simplexBoundedBatchConjectureAt_two.simplexFunctionalBatchConjectureAt

end SimplexBatchConjectures

end InformationTheory
