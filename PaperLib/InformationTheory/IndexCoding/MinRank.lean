module

public import PaperLib.InformationTheory.IndexCoding.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import PaperLib.Combinatorics.Digraph.Acyclic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Directed Index-Coding Minrank, MAIS Lower Bound, and Linear Achievability

This module develops the linear-algebraic minrank theory of index coding over arbitrary fields on
directed side-information graphs (Haemers 1979; Bar-Yossef--Birk--Jayram--Kol 2011;
Alon--Lubetzky--Stav--Weinstein--Hassidim 2020), together with the coded-side-information
linear-demand minrank:

1. **Side-information digraph constructor** (`Digraph.ofSideInfo`): constructs a digraph from a
   per-receiver side-information map `side : V → Set V`, with exact evaluation
   `(Digraph.ofSideInfo side).sideInfo i = side i \ {i}` and round-trip identity with
   `Digraph.loopless`.
2. **Fitting matrices** (`Digraph.FitsMatrix`): a matrix `A : Matrix V V F` fits a digraph `D` if
   every diagonal entry `A i i` is nonzero and every off-diagonal entry `A i j` vanishes whenever
   `¬ D.Adj i j`. We establish identity fitting, loopless invariance, monotonicity under spanning
   subdigraph inclusion, induced-subdigraph restriction, and isomorphism reindexing invariance.
3. **Minrank** (`Digraph.minRank`): the minimum rank over `F` among all matrices fitting `D`, with
   witness attainment, rank upper bound, lower-bound characterization, cardinality upper bound,
   antitonicity, loopless invariance, induced-subdigraph monotonicity, isomorphism invariance, and
   exact values on empty (`⊥`) and complete (`⊤`) digraphs.
4. **MAIS lower bound** (`Digraph.mais_le_minRank`): for every finite digraph `D` and field `F`,
   the maximum acyclic induced subgraph size satisfies `D.mais ≤ D.minRank F`, proved by ordering
   an acyclic induced vertex subset into an upper-triangular nonsingular principal submatrix.
5. **Scalar linear index coding achievability** (`Digraph.exists_linear_isIndexEncoding_minRank`):
   for every finite digraph `D` and field `F`, there exists a linear encoding matrix
   `E : Matrix (Fin (D.minRank F)) V F` such that `fun x ↦ E *ᵥ x` is a valid index encoding for
   `D`.
6. **Linear-demand minrank** (`InformationTheory.linearDemandMatrix`,
   `InformationTheory.linearDemandMinRank`): the minimum rank of `V + diag(λ) V'` over choices of
   scalar multipliers `λ : Fin K → F`, with attainment, characterization, and `min K N` upper
   bound.
7. **Concrete witnesses**: exact evaluations on the directed `3`-cycle `0 → 1 → 2 → 0`
   (`mais = 2` and `minRank F = 2` over any field `F`, specialized to `ZMod 2`), together with
   `(⊥ : Digraph (Fin 3)).minRank (ZMod 2) = 3` and `(⊤ : Digraph (Fin 3)).minRank (ZMod 2) = 1`.

All results are proved under standard Lean axioms.

## Main declarations

- `Digraph.ofSideInfo`, `Digraph.ofSideInfo_def`, `Digraph.ofSideInfo_adj`,
  `Digraph.sideInfo_ofSideInfo`, `Digraph.ofSideInfo_sideInfo`
- `Digraph.FitsMatrix`, `Digraph.fitsMatrix_def`, `Digraph.fitsMatrix_iff`,
  `Digraph.fitsMatrix_one`, `Digraph.fitsMatrix_loopless_iff`, `Digraph.FitsMatrix.mono`,
  `Digraph.Iso.fitsMatrix_reindex_iff`
- `Digraph.minRank`, `Digraph.minRank_def`, `Digraph.exists_fitsMatrix_rank_eq_minRank`,
  `Digraph.minRank_le_rank`, `Digraph.le_minRank_iff`, `Digraph.minRank_le_card`,
  `Digraph.minRank_anti`, `Digraph.minRank_loopless`, `Digraph.minRank_bot`,
  `Digraph.minRank_top`, `Digraph.Iso.minRank_eq`
- `Digraph.card_le_rank_of_isAcyclic_induce`, `Digraph.mais_le_minRank`
- `Digraph.isIndexEncoding_mulVec_of_fitsMatrix_eq_mul`,
  `Digraph.exists_linear_isIndexEncoding_minRank`
- `InformationTheory.linearDemandMatrix`, `InformationTheory.linearDemandMatrix_def`,
  `InformationTheory.linearDemandMatrix_apply`, `InformationTheory.linearDemandMinRank`,
  `InformationTheory.linearDemandMinRank_def`, `InformationTheory.exists_eq_linearDemandMinRank`,
  `InformationTheory.linearDemandMinRank_le_rank`,
  `InformationTheory.le_linearDemandMinRank_iff`, `InformationTheory.linearDemandMinRank_le_min`
- `Digraph.directedCycle3`, `Digraph.directedCycle3_mais`, `Digraph.directedCycle3_minRank`,
  `Digraph.directedCycle3_minRank_zmod_two`, `Digraph.minRank_bot_fin_three_zmod_two`,
  `Digraph.minRank_top_fin_three_zmod_two`
-/

public section

open Finset Function Matrix

namespace Digraph

/-! ### 1. Side-information digraph constructor -/

section OfSideInfo

variable {V : Type*}

/-- The digraph associated with a per-receiver side-information map `side : V → Set V`, with a
directed arc `i → j` whenever `j ∈ side i`. -/
def ofSideInfo (side : V → Set V) : Digraph V :=
  ⟨fun i j ↦ j ∈ side i⟩

/-- Definitional unfolding of `Digraph.ofSideInfo`. -/
lemma ofSideInfo_def (side : V → Set V) :
    ofSideInfo side = ⟨fun i j ↦ j ∈ side i⟩ := by rfl

/-- Adjacency characterization for `Digraph.ofSideInfo`. -/
@[simp, grind =] theorem ofSideInfo_adj (side : V → Set V) (i j : V) :
    (ofSideInfo side).Adj i j ↔ j ∈ side i := by rfl

/-- The out-neighborhood of `i` in `ofSideInfo side` is `side i`. -/
@[simp] theorem outNeighborSet_ofSideInfo (side : V → Set V) (i : V) :
    (ofSideInfo side).outNeighborSet i = side i := by
  ext j
  simp [mem_outNeighborSet_iff]

/-- The loopless side-information set of `i` in `ofSideInfo side` is `side i \ {i}`. -/
theorem sideInfo_ofSideInfo (side : V → Set V) (i : V) :
    (ofSideInfo side).sideInfo i = side i \ {i} := by
  ext j
  simp only [mem_sideInfo_iff, ofSideInfo_adj, Set.mem_sdiff, Set.mem_singleton_iff, ne_comm]

/-- Constructing a digraph from `D.sideInfo` recovers the loopless truncation `D.loopless`. -/
@[simp] theorem ofSideInfo_sideInfo (D : Digraph V) :
    ofSideInfo D.sideInfo = D.loopless := by
  ext i j
  simp [ofSideInfo_adj, mem_sideInfo_iff, loopless_adj]

/-- Monotonicity of `Digraph.ofSideInfo` in the side-information family. -/
theorem ofSideInfo_mono {s₁ s₂ : V → Set V} (h : ∀ i, s₁ i ⊆ s₂ i) :
    ofSideInfo s₁ ≤ ofSideInfo s₂ :=
  fun i _ hij ↦ h i hij

end OfSideInfo

/-! ### 2. Matrices fitting a digraph -/

section FitsMatrix

variable {V W F : Type*}

/-- A square matrix `A : Matrix V V F` *fits* a digraph `D` if all diagonal entries of `A` are
nonzero and every off-diagonal entry `A i j` vanishes whenever `¬ D.Adj i j`. -/
def FitsMatrix (D : Digraph V) {F : Type*} [Zero F] (A : Matrix V V F) : Prop :=
  (∀ i : V, A i i ≠ 0) ∧ ∀ i j : V, i ≠ j → ¬ D.Adj i j → A i j = 0

/-- Definitional unfolding of `Digraph.FitsMatrix`. -/
lemma fitsMatrix_def (D : Digraph V) {F : Type*} [Zero F] (A : Matrix V V F) :
    D.FitsMatrix A = ((∀ i : V, A i i ≠ 0) ∧ ∀ i j : V, i ≠ j → ¬ D.Adj i j → A i j = 0) := by
  rfl

/-- Logical characterization of `Digraph.FitsMatrix`. -/
@[grind =] theorem fitsMatrix_iff {D : Digraph V} [Zero F] {A : Matrix V V F} :
    D.FitsMatrix A ↔ (∀ i : V, A i i ≠ 0) ∧ ∀ i j : V, i ≠ j → ¬ D.Adj i j → A i j = 0 := by
  rfl

/-- Every diagonal entry of a matrix fitting `D` is nonzero. -/
theorem FitsMatrix.diag_ne_zero {D : Digraph V} [Zero F] {A : Matrix V V F}
    (h : D.FitsMatrix A) (i : V) : A i i ≠ 0 :=
  h.1 i

/-- Every off-diagonal non-arc entry of a matrix fitting `D` is zero. -/
theorem FitsMatrix.eq_zero_of_not_adj {D : Digraph V} [Zero F] {A : Matrix V V F}
    (h : D.FitsMatrix A) {i j : V} (hij : i ≠ j) (hadj : ¬ D.Adj i j) : A i j = 0 :=
  h.2 i j hij hadj

/-- Every nonzero off-diagonal entry `A i j` of a matrix fitting `D` corresponds to a vertex `j` in
receiver `i`'s side information. -/
theorem FitsMatrix.mem_sideInfo_of_ne_zero {D : Digraph V} [Zero F] {A : Matrix V V F}
    (h : D.FitsMatrix A) {i j : V} (hij : i ≠ j) (hA : A i j ≠ 0) : j ∈ D.sideInfo i := by
  refine ⟨?_, hij⟩
  by_contra hadj
  exact hA (h.2 i j hij hadj)

/-- The identity matrix fits every digraph over any type with `1 ≠ 0`. -/
theorem fitsMatrix_one [DecidableEq V] (D : Digraph V) [Zero F] [One F] [NeZero (1 : F)] :
    D.FitsMatrix (1 : Matrix V V F) :=
  ⟨fun i ↦ by simp [NeZero.ne], fun _ _ hij _ ↦ Matrix.one_apply_ne hij⟩

/-- Loopless truncation does not change which matrices fit a digraph. -/
@[simp] theorem fitsMatrix_loopless_iff (D : Digraph V) [Zero F] (A : Matrix V V F) :
    D.loopless.FitsMatrix A ↔ D.FitsMatrix A := by
  rw [fitsMatrix_iff, fitsMatrix_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, loopless_adj]

/-- Adding arcs to a digraph preserves the fitting-matrix property. -/
theorem FitsMatrix.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) [Zero F] {A : Matrix V V F}
    (h : D₁.FitsMatrix A) : D₂.FitsMatrix A :=
  ⟨h.1, fun i j hij hnot ↦ h.2 i j hij fun hadj ↦ hnot (hle hadj)⟩

/-- Principal submatrices of a matrix fitting `D` fit the corresponding induced subdigraphs. -/
theorem FitsMatrix.induce {D : Digraph V} [Zero F] {A : Matrix V V F}
    (h : D.FitsMatrix A) (S : Set V) :
    (D.induce S).FitsMatrix (A.submatrix Subtype.val Subtype.val) :=
  ⟨fun u ↦ h.1 u.1, fun u v huv hadj ↦
    h.2 u.1 v.1 (Subtype.coe_ne_coe.mpr huv) (fun h' ↦ hadj (Digraph.induce_adj.mpr h'))⟩

/-- Fitting-matrix characterization on the empty digraph `⊥`: diagonal matrices with nonzero
diagonal. -/
theorem fitsMatrix_bot_iff [Zero F] {A : Matrix V V F} :
    (⊥ : Digraph V).FitsMatrix A ↔ (∀ i : V, A i i ≠ 0) ∧ ∀ i j : V, i ≠ j → A i j = 0 := by
  simp [fitsMatrix_iff]

/-- Fitting-matrix characterization on the complete digraph `⊤`: arbitrary matrices with nonzero
diagonal. -/
theorem fitsMatrix_top_iff [Zero F] {A : Matrix V V F} :
    (⊤ : Digraph V).FitsMatrix A ↔ ∀ i : V, A i i ≠ 0 := by
  simp [fitsMatrix_iff]

/-- Digraph isomorphisms transport fitting matrices by simultaneous row/column reindexing. -/
theorem Iso.fitsMatrix_reindex_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) [Zero F]
    {A : Matrix V V F} :
    E.FitsMatrix (A.reindex φ.toEquiv φ.toEquiv) ↔ D.FitsMatrix A := by
  rw [fitsMatrix_iff, fitsMatrix_iff]
  constructor
  · rintro ⟨hdiag, hoff⟩
    refine ⟨fun i ↦ ?_, fun i j hij hadj ↦ ?_⟩
    · have h := hdiag (φ.toEquiv i)
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h
      exact h
    · have hne : φ.toEquiv i ≠ φ.toEquiv j := fun h ↦ hij (φ.toEquiv.injective h)
      have hnot : ¬ E.Adj (φ.toEquiv i) (φ.toEquiv j) := fun h ↦ hadj (φ.map_rel_iff.mp h)
      have h := hoff (φ.toEquiv i) (φ.toEquiv j) hne hnot
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at h
      exact h
  · rintro ⟨hdiag, hoff⟩
    refine ⟨fun w ↦ ?_, fun w₁ w₂ hw hadj ↦ ?_⟩
    · exact hdiag (φ.toEquiv.symm w)
    · have hne : φ.toEquiv.symm w₁ ≠ φ.toEquiv.symm w₂ := fun h ↦ hw (φ.toEquiv.symm.injective h)
      have hnot : ¬ D.Adj (φ.toEquiv.symm w₁) (φ.toEquiv.symm w₂) := by
        intro h
        have h' : E.Adj (φ.toEquiv (φ.toEquiv.symm w₁)) (φ.toEquiv (φ.toEquiv.symm w₂)) :=
          φ.map_rel_iff.mpr h
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
        exact hadj h'
      exact hoff (φ.toEquiv.symm w₁) (φ.toEquiv.symm w₂) hne hnot

end FitsMatrix

/-! ### 3. Directed-graph minrank -/

section MinRank

variable {V W : Type*}

/-- The **minrank** of a finite digraph `D` over a field `F`: the minimum rank of a matrix over `F`
fitting `D`. -/
noncomputable def minRank (D : Digraph V) (F : Type*) [Fintype V] [Field F] : ℕ :=
  sInf { r : ℕ | ∃ A : Matrix V V F, D.FitsMatrix A ∧ A.rank = r }

/-- Definitional unfolding of `Digraph.minRank`. -/
lemma minRank_def (D : Digraph V) (F : Type*) [Fintype V] [Field F] :
    D.minRank F = sInf { r : ℕ | ∃ A : Matrix V V F, D.FitsMatrix A ∧ A.rank = r } := by rfl

/-- The minrank of `D` over `F` is attained by some matrix fitting `D`. -/
theorem exists_fitsMatrix_rank_eq_minRank [Fintype V] (D : Digraph V) (F : Type*) [Field F] :
    ∃ A : Matrix V V F, D.FitsMatrix A ∧ A.rank = D.minRank F := by
  classical
  have hne : { r : ℕ | ∃ A : Matrix V V F, D.FitsMatrix A ∧ A.rank = r }.Nonempty :=
    ⟨(1 : Matrix V V F).rank, 1, fitsMatrix_one D, rfl⟩
  exact Nat.sInf_mem hne

/-- Any matrix fitting `D` provides an upper bound on `D.minRank F`. -/
theorem minRank_le_rank [Fintype V] {D : Digraph V} {F : Type*} [Field F] {A : Matrix V V F}
    (hA : D.FitsMatrix A) : D.minRank F ≤ A.rank :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- Lower-bound characterization for `D.minRank F`. -/
theorem le_minRank_iff [Fintype V] {D : Digraph V} {F : Type*} [Field F] {k : ℕ} :
    k ≤ D.minRank F ↔ ∀ A : Matrix V V F, D.FitsMatrix A → k ≤ A.rank := by
  refine ⟨fun hk A hA ↦ hk.trans (minRank_le_rank hA), fun h ↦ ?_⟩
  obtain ⟨A, hA, hrank⟩ := exists_fitsMatrix_rank_eq_minRank D F
  exact hrank ▸ h A hA

/-- The minrank of `D` never exceeds the number of vertices `|V|`. -/
theorem minRank_le_card [Fintype V] (D : Digraph V) (F : Type*) [Field F] :
    D.minRank F ≤ Fintype.card V := by
  classical
  exact (minRank_le_rank (fitsMatrix_one D)).trans_eq Matrix.rank_one

/-- Minrank is antitone with respect to spanning subdigraph inclusion. -/
theorem minRank_anti [Fintype V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (F : Type*) [Field F] :
    D₂.minRank F ≤ D₁.minRank F := by
  obtain ⟨A, hA, hrank⟩ := exists_fitsMatrix_rank_eq_minRank D₁ F
  exact hrank ▸ minRank_le_rank (hA.mono hle)

/-- Loopless truncation preserves minrank. -/
@[simp] theorem minRank_loopless [Fintype V] (D : Digraph V) (F : Type*) [Field F] :
    D.loopless.minRank F = D.minRank F := by
  simp only [minRank_def, fitsMatrix_loopless_iff]

/-- Induced subdigraphs have minrank at most that of the ambient digraph. -/
theorem minRank_induce_le [Fintype V] (D : Digraph V) (S : Set V) [Fintype S] (F : Type*)
    [Field F] : (D.induce S).minRank F ≤ D.minRank F := by
  obtain ⟨A, hA, hrank⟩ := exists_fitsMatrix_rank_eq_minRank D F
  exact hrank ▸ (minRank_le_rank (hA.induce S)).trans (Matrix.rank_submatrix_le A _ _)

/-- The minrank of any digraph on an empty vertex type is `0`. -/
theorem minRank_of_isEmpty [Fintype V] [IsEmpty V] (D : Digraph V) (F : Type*) [Field F] :
    D.minRank F = 0 :=
  Nat.eq_zero_of_le_zero ((minRank_le_card D F).trans_eq Fintype.card_eq_zero)

/-- Every digraph on a nonempty finite vertex set has minrank at least `1`. -/
theorem one_le_minRank [Fintype V] [Nonempty V] (D : Digraph V) (F : Type*) [Field F] :
    1 ≤ D.minRank F := by
  rw [le_minRank_iff]
  intro A hA
  obtain ⟨i⟩ := ‹Nonempty V›
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  let e : Fin 1 ↪ V := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  refine ⟨e, e, ?_⟩
  rw [Matrix.det_fin_one, Matrix.submatrix_apply]
  exact hA.diag_ne_zero i

/-- The complete digraph `⊤` on a nonempty finite vertex set has minrank `1`. -/
@[simp] theorem minRank_top [Fintype V] [Nonempty V] (F : Type*) [Field F] :
    (⊤ : Digraph V).minRank F = 1 := by
  refine le_antisymm ?_ (one_le_minRank (⊤ : Digraph V) F)
  let A : Matrix V V F := Matrix.of fun _ _ ↦ (1 : F)
  have hfit : (⊤ : Digraph V).FitsMatrix A := by
    rw [fitsMatrix_top_iff]
    intro i
    simp [A]
  have hrank : A.rank ≤ 1 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun _ _ ↦ (1 : F), Matrix.of fun _ _ ↦ (1 : F), ?_⟩
    ext i j
    simp [A, Matrix.mul_apply]
  exact (minRank_le_rank hfit).trans hrank

private theorem minRank_le_of_iso [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (F : Type*) [Field F] : E.minRank F ≤ D.minRank F := by
  obtain ⟨A, hA, hrank⟩ := exists_fitsMatrix_rank_eq_minRank D F
  have hfit : E.FitsMatrix (A.reindex φ.toEquiv φ.toEquiv) :=
    φ.fitsMatrix_reindex_iff.mpr hA
  calc E.minRank F ≤ (A.reindex φ.toEquiv φ.toEquiv).rank := minRank_le_rank hfit
    _ = A.rank := Matrix.rank_reindex φ.toEquiv φ.toEquiv A
    _ = D.minRank F := hrank

/-- Digraph isomorphisms preserve minrank over every field. -/
theorem Iso.minRank_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (F : Type*) [Field F] : D.minRank F = E.minRank F :=
  le_antisymm (minRank_le_of_iso φ.symm F) (minRank_le_of_iso φ F)

end MinRank

/-! ### 4. MAIS lower bound on minrank -/

section MaisLowerBound

variable {V : Type*}

/-- Every acyclic induced vertex subset `S` has cardinality at most the rank of any matrix fitting
`D`. -/
theorem card_le_rank_of_isAcyclic_induce [Fintype V] {D : Digraph V} {F : Type*} [Field F]
    {A : Matrix V V F} (hA : D.FitsMatrix A) {S : Finset V}
    (hS : (D.induce (S : Set V)).IsAcyclic) : S.card ≤ A.rank := by
  classical
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin (D := D.induce (S : Set V))).mp hS
  let e : Fin S.card ≃ Fin (Fintype.card (S : Set V)) := finCongr (Fintype.card_coe S).symm
  let r : Fin S.card ↪ V :=
    ⟨fun i ↦ (σ.symm (e i)).1, Subtype.val_injective.comp (σ.symm.injective.comp e.injective)⟩
  let B : Matrix (Fin S.card) (Fin S.card) F := A.submatrix r r
  have htri : B.BlockTriangular id := by
    intro i j hij
    have hne : r i ≠ r j := r.injective.ne (ne_of_gt hij)
    have hnot : ¬ D.Adj (r i) (r j) := by
      intro hadj
      have hord : σ (σ.symm (e i)) < σ (σ.symm (e j)) := hσ (Digraph.induce_adj.mpr hadj)
      simp only [Equiv.apply_symm_apply] at hord
      have hlt : i < j := Fin.lt_def.mpr (Fin.lt_def.mp hord)
      exact not_lt_of_gt hij hlt
    exact hA.eq_zero_of_not_adj hne hnot
  have hdet : B.det ≠ 0 := by
    rw [htri.det_eq_prod_diag injective_id]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hA.diag_ne_zero (r i)
  exact (Matrix.le_rank_iff_exists_det_submatrix_ne_zero).mpr ⟨r, r, hdet⟩

/-- **MAIS lower bound**: the maximum acyclic induced subgraph size of `D` never exceeds its
minrank over any field `F`. -/
theorem mais_le_minRank [Fintype V] (D : Digraph V) (F : Type*) [Field F] :
    D.mais ≤ D.minRank F := by
  obtain ⟨S, hS, hcard⟩ := D.exists_finset_isAcyclic_induce_card_eq_mais
  obtain ⟨A, hA, hrank⟩ := exists_fitsMatrix_rank_eq_minRank D F
  rw [← hcard, ← hrank]
  exact card_le_rank_of_isAcyclic_induce hA hS

/-- The empty digraph `⊥` on a finite vertex set has minrank equal to `Fintype.card V`. -/
@[simp] theorem minRank_bot [Fintype V] (F : Type*) [Field F] :
    (⊥ : Digraph V).minRank F = Fintype.card V := by
  refine le_antisymm (minRank_le_card (⊥ : Digraph V) F) ?_
  have hmais : (⊥ : Digraph V).mais = Fintype.card V := by
    rw [mais_bot, Nat.card_eq_fintype_card]
  exact hmais ▸ mais_le_minRank (⊥ : Digraph V) F

end MaisLowerBound

/-! ### 5. Scalar linear index coding achievability -/

section LinearAchievability

variable {V W : Type*}

/-- If `A = L * E` fits `D`, then linear encoding by `E` yields a valid index encoding for `D`. -/
theorem isIndexEncoding_mulVec_of_fitsMatrix_eq_mul [Fintype V] [Fintype W] {D : Digraph V}
    {F : Type*} [Field F] {A : Matrix V V F} (hA : D.FitsMatrix A)
    {L : Matrix V W F} {E : Matrix W V F} (hfac : A = L * E) :
    D.IsIndexEncoding (fun x : V → F ↦ E *ᵥ x) := by
  classical
  rw [isIndexEncoding_iff_forall_eq_of_eq_sideInfo]
  intro i x y hExy hside
  have hAxy : A *ᵥ x = A *ᵥ y := by
    rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hExy]
  have hrow : ∑ j : V, A i j * (x j - y j) = 0 := by
    have hhi : (A *ᵥ x) i = (A *ᵥ y) i := congrFun hAxy i
    simp only [Matrix.mulVec, dotProduct] at hhi
    calc ∑ j : V, A i j * (x j - y j)
        = ∑ j : V, (A i j * x j - A i j * y j) := by
          refine Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
      _ = (∑ j : V, A i j * x j) - ∑ j : V, A i j * y j := Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hhi
  have hsingle : ∑ j : V, A i j * (x j - y j) = A i i * (x i - y i) := by
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    by_cases hAij : A i j = 0
    · simp [hAij]
    · have hj : j ∈ D.sideInfo i := hA.mem_sideInfo_of_ne_zero hji.symm hAij
      rw [hside j hj, sub_self, mul_zero]
  rw [hsingle] at hrow
  exact sub_eq_zero.mp ((mul_eq_zero.mp hrow).resolve_left (hA.diag_ne_zero i))

/-- Multiplication by any matrix fitting `D` is a valid index encoding for `D`. -/
theorem isIndexEncoding_mulVec_of_fitsMatrix [Fintype V] {D : Digraph V} {F : Type*} [Field F]
    {A : Matrix V V F} (hA : D.FitsMatrix A) :
    D.IsIndexEncoding (fun x : V → F ↦ A *ᵥ x) := by
  classical
  exact isIndexEncoding_mulVec_of_fitsMatrix_eq_mul hA (L := 1) (E := A) (Matrix.one_mul A).symm

/-- **Scalar linear achievability**: every finite digraph `D` admits a linear index encoding over
any field `F` of broadcast dimension `D.minRank F`. -/
theorem exists_linear_isIndexEncoding_minRank [Fintype V] (D : Digraph V) (F : Type*) [Field F] :
    ∃ E : Matrix (Fin (D.minRank F)) V F,
      D.IsIndexEncoding (fun x : V → F ↦ E *ᵥ x) := by
  obtain ⟨A, hA, hrank⟩ := exists_fitsMatrix_rank_eq_minRank D F
  obtain ⟨L, E, hfac⟩ := Matrix.exists_eq_mul_of_rank_le A hrank.le
  exact ⟨E, isIndexEncoding_mulVec_of_fitsMatrix_eq_mul hA hfac⟩

end LinearAchievability

end Digraph

namespace InformationTheory

/-! ### 6. Coded-side-information linear-demand minrank -/

section LinearDemandMinRank

/-- The demand-combination matrix `(i, j) ↦ V i j + λ_i · V' i j` associated with demand rows `V`,
side-information rows `V'`, and scalar combination vector `lam`. -/
def linearDemandMatrix {K N : ℕ} {F : Type*} [Ring F]
    (V V' : Fin K → Fin N → F) (lam : Fin K → F) : Matrix (Fin K) (Fin N) F :=
  fun i j ↦ V i j + lam i * V' i j

/-- Definitional unfolding of `InformationTheory.linearDemandMatrix`. -/
lemma linearDemandMatrix_def {K N : ℕ} {F : Type*} [Ring F]
    (V V' : Fin K → Fin N → F) (lam : Fin K → F) :
    linearDemandMatrix V V' lam = fun i j ↦ V i j + lam i * V' i j := by rfl

/-- Entrywise evaluation of `InformationTheory.linearDemandMatrix`. -/
@[simp, grind =] theorem linearDemandMatrix_apply {K N : ℕ} {F : Type*} [Ring F]
    (V V' : Fin K → Fin N → F) (lam : Fin K → F) (i : Fin K) (j : Fin N) :
    linearDemandMatrix V V' lam i j = V i j + lam i * V' i j := by rfl

/-- The **linear-demand minrank** of `(V, V')` over a field `F`: the minimum rank of
`linearDemandMatrix V V' lam` over all multiplier vectors `lam : Fin K → F`. -/
noncomputable def linearDemandMinRank {K N : ℕ} {F : Type*} [Field F]
    (V V' : Fin K → Fin N → F) : ℕ :=
  sInf { r : ℕ | ∃ lam : Fin K → F, (linearDemandMatrix V V' lam).rank = r }

/-- Definitional unfolding of `InformationTheory.linearDemandMinRank`. -/
lemma linearDemandMinRank_def {K N : ℕ} {F : Type*} [Field F]
    (V V' : Fin K → Fin N → F) :
    linearDemandMinRank V V' =
      sInf { r : ℕ | ∃ lam : Fin K → F, (linearDemandMatrix V V' lam).rank = r } := by rfl

/-- The linear-demand minrank is attained by some multiplier vector `lam : Fin K → F`. -/
theorem exists_eq_linearDemandMinRank {K N : ℕ} {F : Type*} [Field F]
    (V V' : Fin K → Fin N → F) :
    ∃ lam : Fin K → F, (linearDemandMatrix V V' lam).rank = linearDemandMinRank V V' := by
  have hne : { r : ℕ | ∃ lam : Fin K → F, (linearDemandMatrix V V' lam).rank = r }.Nonempty :=
    ⟨(linearDemandMatrix V V' 0).rank, 0, rfl⟩
  exact Nat.sInf_mem hne

/-- Any multiplier vector `lam` yields an upper bound on `linearDemandMinRank V V'`. -/
theorem linearDemandMinRank_le_rank {K N : ℕ} {F : Type*} [Field F]
    (V V' : Fin K → Fin N → F) (lam : Fin K → F) :
    linearDemandMinRank V V' ≤ (linearDemandMatrix V V' lam).rank :=
  Nat.sInf_le ⟨lam, rfl⟩

/-- Lower-bound characterization for `linearDemandMinRank`. -/
theorem le_linearDemandMinRank_iff {K N : ℕ} {F : Type*} [Field F]
    {V V' : Fin K → Fin N → F} {k : ℕ} :
    k ≤ linearDemandMinRank V V' ↔
      ∀ lam : Fin K → F, k ≤ (linearDemandMatrix V V' lam).rank := by
  refine ⟨fun hk lam ↦ hk.trans (linearDemandMinRank_le_rank V V' lam), fun h ↦ ?_⟩
  obtain ⟨lam, hlam⟩ := exists_eq_linearDemandMinRank V V'
  exact hlam ▸ h lam

/-- The linear-demand minrank never exceeds `min K N`. -/
theorem linearDemandMinRank_le_min {K N : ℕ} {F : Type*} [Field F]
    (V V' : Fin K → Fin N → F) : linearDemandMinRank V V' ≤ min K N := by
  obtain ⟨lam, hlam⟩ := exists_eq_linearDemandMinRank V V'
  rw [← hlam, le_min_iff]
  exact ⟨Matrix.rank_le_height _, Matrix.rank_le_width _⟩

end LinearDemandMinRank

end InformationTheory

namespace Digraph

/-! ### 7. Concrete non-vacuity witnesses -/

section Witnesses

/-- The directed `3`-cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
def directedCycle3 : Digraph (Fin 3) :=
  ⟨fun i j ↦ j = i + 1⟩

/-- Definitional unfolding of `Digraph.directedCycle3`. -/
lemma directedCycle3_def : directedCycle3 = ⟨fun i j ↦ j = i + 1⟩ := by rfl

/-- Adjacency characterization for `Digraph.directedCycle3`. -/
@[simp, grind =] theorem directedCycle3_adj (i j : Fin 3) :
    directedCycle3.Adj i j ↔ j = i + 1 := by rfl

/-- The directed `3`-cycle is not acyclic. -/
private theorem not_isAcyclic_directedCycle3 : ¬ directedCycle3.IsAcyclic := by
  intro h
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin (D := directedCycle3)).mp h
  have h01 : σ 0 < σ 1 := hσ ((directedCycle3_adj 0 1).mpr (by decide))
  have h12 : σ 1 < σ 2 := hσ ((directedCycle3_adj 1 2).mpr (by decide))
  have h20 : σ 2 < σ 0 := hσ ((directedCycle3_adj 2 0).mpr (by decide))
  exact lt_irrefl (σ 0) (h01.trans (h12.trans h20))

/-- The directed `3`-cycle has maximum acyclic induced subgraph size `2`. -/
theorem directedCycle3_mais : directedCycle3.mais = 2 := by
  have hle : directedCycle3.mais ≤ 2 := by
    have hle3 : directedCycle3.mais ≤ 3 := by
      simpa using directedCycle3.mais_le_natCard
    have hne3 : directedCycle3.mais ≠ 3 := by
      intro heq
      have hcard : directedCycle3.mais = Nat.card (Fin 3) := by simpa using heq
      exact not_isAcyclic_directedCycle3
        ((Digraph.mais_eq_natCard_iff_isAcyclic (D := directedCycle3)).mp hcard)
    omega
  have hge : 2 ≤ directedCycle3.mais := by
    let S : Finset (Fin 3) := {0, 1}
    have h1 : (directedCycle3.induce ({(1 : Fin 3)} : Set (Fin 3))).IsAcyclic := by
      apply Digraph.isAcyclic_of_subsingleton_of_isLoopless
      rw [Digraph.isLoopless_iff]
      rintro ⟨v, hv⟩ hadj
      rw [Digraph.induce_adj, directedCycle3_adj] at hadj
      have hv1 : v = 1 := Set.mem_singleton_iff.mp hv
      subst hv1
      have hbad : (1 : Fin 3) = 1 + 1 := hadj
      exact absurd hbad (by decide)
    have h01 : (directedCycle3.induce (insert (0 : Fin 3) {(1 : Fin 3)})).IsAcyclic := by
      refine h1.induce_insert_of_isSource (by simp [directedCycle3_adj]) ?_
      intro v hv
      have hv1 : v = 1 := Set.mem_singleton_iff.mp hv
      subst hv1
      simp [directedCycle3_adj]
    have hS : (directedCycle3.induce (S : Set (Fin 3))).IsAcyclic := by
      have hEq : (S : Set (Fin 3)) = insert (0 : Fin 3) {(1 : Fin 3)} := by
        simp [S]
      rw [hEq]
      exact h01
    have hcard : S.card = 2 := by decide
    exact hcard ▸ hS.card_le_mais
  exact le_antisymm hle hge

/-- The directed `3`-cycle has minrank `2` over every field `F`. -/
theorem directedCycle3_minRank (F : Type*) [Field F] : directedCycle3.minRank F = 2 := by
  have hge : 2 ≤ directedCycle3.minRank F :=
    directedCycle3_mais ▸ mais_le_minRank directedCycle3 F
  let L : Matrix (Fin 3) (Fin 2) F := !![1, 0; 0, 1; -1, -1]
  let R : Matrix (Fin 2) (Fin 3) F := !![1, -1, 0; 0, 1, -1]
  let A : Matrix (Fin 3) (Fin 3) F := L * R
  have hfit : directedCycle3.FitsMatrix A := by
    rw [fitsMatrix_iff]
    refine ⟨fun i ↦ ?_, fun i j hij hadj ↦ ?_⟩
    · fin_cases i <;> simp [A, L, R]
    · fin_cases i <;> fin_cases j <;>
        simp [A, L, R, directedCycle3_adj] at hij hadj ⊢
  have hrank : A.rank ≤ 2 :=
    (Matrix.rank_le_iff_exists_eq_mul A 2).mpr ⟨L, R, rfl⟩
  exact le_antisymm ((minRank_le_rank hfit).trans hrank) hge

/-- Concrete binary witness: the directed `3`-cycle has minrank `2` over `ZMod 2`. -/
theorem directedCycle3_minRank_zmod_two : directedCycle3.minRank (ZMod 2) = 2 :=
  directedCycle3_minRank (ZMod 2)

/-- Concrete binary witness: the empty digraph on `Fin 3` has minrank `3` over `ZMod 2`. -/
theorem minRank_bot_fin_three_zmod_two : (⊥ : Digraph (Fin 3)).minRank (ZMod 2) = 3 := by
  simp

/-- Concrete binary witness: the complete digraph on `Fin 3` has minrank `1` over `ZMod 2`. -/
theorem minRank_top_fin_three_zmod_two : (⊤ : Digraph (Fin 3)).minRank (ZMod 2) = 1 := by
  simp

end Witnesses

end Digraph
