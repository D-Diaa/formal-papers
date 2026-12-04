/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Data.Finset.Sort
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.LinearAlgebra.Matrix.SymmetricRankMinor

/-!
# Symmetric and Kernel-Equivariant Matrix Rank via Characteristic Polynomials

Over an arbitrary field `K`, this module develops Mulmuley's (1987) characterization of matrix
rank via the root multiplicity of `0` in the characteristic polynomial of
`diag(1, X, ..., X ^ (m - 1)) * M` over `K[X]`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) whenever `M` and `Mᵀ` share the same right kernel
(`∀ v, M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0`) and specialized to symmetric matrices and rectangular symmetric
block lifts:

1. **Nonzero rank-size principal minor**:
   `PaperLib.Matrix.exists_principalMinor_ne_zero_of_mulVec_eq_zero_iff` and
   `PaperLib.Matrix.exists_principalMinor_ne_zero_of_isSymm` construct a principal submatrix of
   size `M.rank` with nonzero determinant.
2. **Unique minimum-index-sum rank-size principal minor**:
   `PaperLib.Matrix.exists_unique_min_sum_principalMinor_ne_zero_of_mulVec_eq_zero_iff` and
   `PaperLib.Matrix.isSymm_exists_unique_min_sum_principalMinor_ne_zero` show that the greedy
   row-pivot subset `s` of size `M.rank` satisfies `M.principalMinor s ≠ 0` and strictly minimizes
   `∑ i ∈ t, (i : ℕ)` among all `t` of cardinality `M.rank` with `M.principalMinor t ≠ 0`.
3. **Mulmuley's characteristic-polynomial rank theorem and rectangular block lift**:
   `PaperLib.Matrix.rootMultiplicity_zero_charpoly_diagonal_pow_mul_map_C_of_mulVec_eq_zero_iff`,
   `PaperLib.Matrix.rootMultiplicity_zero_charpoly_diagonal_pow_mul_map_C_of_isSymm`,
   `PaperLib.Matrix.natDegree_eq_rank_of_charpoly_diagonal_pow_mul_map_C_of_mulVec_eq_zero_iff`,
   `PaperLib.Matrix.natDegree_eq_rank_of_charpoly_diagonal_pow_mul_map_C_of_isSymm`, and
   `PaperLib.Matrix.natDegree_eq_two_mul_rank_of_charpoly_diagonal_pow_mul_blockSymm`.
4. **Boundary cases and sharpness**:
   `PaperLib.Matrix.rootMultiplicity_zero_charpoly_diagonal_pow_mul_zero`,
   `PaperLib.Matrix.rootMultiplicity_zero_charpoly_diagonal_pow_mul_one`, and
   `PaperLib.Matrix.exists_not_isSymm_charpoly_diagonal_pow_mul_ne`.

## Main results

* `PaperLib.Matrix.exists_principalMinor_ne_zero_of_mulVec_eq_zero_iff`,
  `PaperLib.Matrix.exists_principalMinor_ne_zero_of_isSymm`: existence of a nonzero principal
  minor of cardinality `M.rank` under right-kernel symmetry (`M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0`) and for
  symmetric matrices.
* `PaperLib.Matrix.exists_unique_min_sum_principalMinor_ne_zero_of_mulVec_eq_zero_iff`,
  `PaperLib.Matrix.isSymm_exists_unique_min_sum_principalMinor_ne_zero`: the greedy row-pivot
  subset uniquely minimizes the index sum among nonzero `M.rank × M.rank` principal minors.
* `PaperLib.Matrix.rootMultiplicity_zero_charpoly_diagonal_pow_mul_map_C_of_mulVec_eq_zero_iff`,
  `PaperLib.Matrix.rootMultiplicity_zero_charpoly_diagonal_pow_mul_map_C_of_isSymm`,
  `PaperLib.Matrix.natDegree_eq_rank_of_charpoly_diagonal_pow_mul_map_C_of_mulVec_eq_zero_iff`,
  `PaperLib.Matrix.natDegree_eq_rank_of_charpoly_diagonal_pow_mul_map_C_of_isSymm`: Mulmuley's
  characteristic-polynomial rank theorem for kernel-symmetric and symmetric square matrices.
* `PaperLib.Matrix.isSymm_reindex_fromBlocks_zero_transpose`,
  `PaperLib.Matrix.rank_reindex_fromBlocks_zero_transpose`,
  `PaperLib.Matrix.natDegree_eq_two_mul_rank_of_charpoly_diagonal_pow_mul_blockSymm`: symmetric
  block lift for rectangular matrices `F` of rank `rank F` via `(0, F; Fᵀ, 0)`.
* `PaperLib.Matrix.rootMultiplicity_zero_charpoly_diagonal_pow_mul_zero`,
  `PaperLib.Matrix.rootMultiplicity_zero_charpoly_diagonal_pow_mul_one`,
  `PaperLib.Matrix.exists_not_isSymm_charpoly_diagonal_pow_mul_ne`: boundary specializations at `0`
  and `1` and non-symmetric sharpness counterexample on `Fin 2` over `ℚ`.

## References

* K. Mulmuley, *A fast parallel algorithm to compute the rank of a matrix over an arbitrary field*,
  Combinatorica **7** (1987), no. 1, 101–104, doi:10.1007/bf02579205.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Chapters 0–1 (Sections 0.4, 0.7, 1.2), doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* F. R. Gantmacher, *The Theory of Matrices*, Chelsea Publishing Company (1959).
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer (2002),
  Ch. III & Ch. XIII–XIV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

matrix rank, characteristic polynomial, principal minor, symmetric matrix, Mulmuley
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Polynomial

/-! ### Principal minors under kernel symmetry -/

section SymmetricPrincipalMinor

private lemma sum_ite_mem_eq_sum_subtype {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (s : Finset ι) (f : ∀ i, i ∈ s → M) :
    (∑ j : ι, if hj : j ∈ s then f j hj else 0) = ∑ i : s, f i.1 i.2 := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ by simp [hj]),
    ← Finset.sum_coe_sort s (fun j ↦ if hj : j ∈ s then f j hj else 0)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

private lemma principalMinor_ne_zero_of_mulVec_eq_zero_iff_of_span {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] {M : Matrix ι ι K}
    (hker : ∀ v : ι → K, M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0) {s : Finset ι}
    (hli : LinearIndependent K (fun i : s ↦ M i))
    (hspan : ∀ r : ι, M r ∈ Submodule.span K (Set.range (fun i : s ↦ M i))) :
    M.principalMinor s ≠ 0 := by
  rw [principalMinor_def]
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  let w : ι → K := fun j ↦ if hj : j ∈ s then v ⟨j, hj⟩ else 0
  -- Step 1: On `s`, `M *ᵥ w` coincides with `M_{s,s} *ᵥ v = 0`.
  have hw_s : ∀ i : s, (M *ᵥ w) i.1 = 0 := by
    intro i
    have hsum : (M *ᵥ w) i.1 = ((M.submatrix (Subtype.val : s → ι) Subtype.val) *ᵥ v) i := by
      simp only [mulVec, dotProduct, submatrix_apply, w, mul_dite, mul_zero]
      exact sum_ite_mem_eq_sum_subtype s fun j hj ↦ M i.1 j * v ⟨j, hj⟩
    rw [hsum, congrFun hv_mul i, Pi.zero_apply]
  -- Step 2: Since the rows indexed by `s` span all rows of `M`, `M *ᵥ w = 0`.
  have hw_all : M *ᵥ w = 0 := by
    ext r
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan r)
    have hdot : (M *ᵥ w) r = (M r) ⬝ᵥ w := rfl
    rw [hdot, ← hc, Finsupp.sum, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hi : (M i.1) ⬝ᵥ w = (M *ᵥ w) i.1 := rfl
      rw [hi, hw_s i, mul_zero]
  -- Step 3: Kernel symmetry turns `M *ᵥ w = 0` into `∑ i : s, v i • M i.1 = 0`.
  have hw_transpose : Mᵀ *ᵥ w = 0 := (hker w).mp hw_all
  have hcomb : ∑ i : s, v i • M i.1 = 0 := by
    rw [mulVec_transpose, vecMul_eq_sum] at hw_transpose
    have hsub : ∑ j : ι, w j • M j = ∑ i : s, v i • M i.1 := by
      simpa only [w, dite_smul, zero_smul] using
        sum_ite_mem_eq_sum_subtype s fun j hj ↦ v ⟨j, hj⟩ • M j
    rwa [hsub] at hw_transpose
  exact hv_ne (funext fun i ↦ Fintype.linearIndependent_iff.mp hli v hcomb i)

/-- Every square matrix `M` over a field `K` satisfying `∀ v, M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0` admits
a principal submatrix of cardinality `M.rank` whose determinant is nonzero. -/
theorem exists_principalMinor_ne_zero_of_mulVec_eq_zero_iff {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] {M : Matrix ι ι K}
    (hker : ∀ v : ι → K, M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0) :
    ∃ s : Finset ι, s.card = M.rank ∧ M.principalMinor s ≠ 0 := by
  classical
  obtain ⟨κ, a, ha_inj, hspan_eq, hli⟩ := exists_linearIndependent' K M.row
  have : Fintype κ := Fintype.ofInjective a ha_inj
  let s : Finset ι := Finset.univ.image a
  let e : κ ≃ s := Equiv.ofBijective
    (fun k ↦ ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k)⟩)
    ⟨fun _ _ h ↦ ha_inj (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨k, rfl⟩⟩
  have hrow_eq : (fun i : s ↦ M i.1) ∘ e = M.row ∘ a := rfl
  have hli_s : LinearIndependent K (fun i : s ↦ M i.1) := by
    rw [← linearIndependent_equiv e, hrow_eq]
    exact hli
  have hspan_s : ∀ r : ι, M r ∈ Submodule.span K (Set.range (fun i : s ↦ M i.1)) := by
    intro r
    have hr : M r ∈ Submodule.span K (Set.range M.row) := Submodule.subset_span ⟨r, rfl⟩
    rw [← hspan_eq, ← hrow_eq, Set.range_comp, Equiv.range_eq_univ, Set.image_univ] at hr
    exact hr
  refine ⟨s, ?_, principalMinor_ne_zero_of_mulVec_eq_zero_iff_of_span hker hli_s hspan_s⟩
  rw [Finset.card_image_of_injective Finset.univ ha_inj, M.rank_eq_finrank_span_row, ← hspan_eq]
  exact (finrank_span_eq_card hli).symm

/-- Every symmetric matrix `M` over a field `K` admits a principal submatrix of cardinality
`M.rank` whose determinant is nonzero. -/
theorem exists_principalMinor_ne_zero_of_isSymm {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {M : Matrix ι ι K} (hM : M.IsSymm) :
    ∃ s : Finset ι, s.card = M.rank ∧ M.principalMinor s ≠ 0 :=
  exists_principalMinor_ne_zero_of_mulVec_eq_zero_iff fun v ↦ by rw [hM.eq]

private lemma linearIndependent_rows_of_principalMinor_ne_zero {ι K : Type*} [DecidableEq ι]
    [Field K] {M : Matrix ι ι K} {s : Finset ι} (hs : M.principalMinor s ≠ 0) :
    LinearIndependent K (fun i : s ↦ M i.1) := by
  rw [principalMinor_def] at hs
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let B : Matrix s s K := M.submatrix (Subtype.val : s → ι) Subtype.val
  have hmul : Bᵀ *ᵥ c = 0 := by
    ext j
    simpa [B, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congrFun hc j.1
  have hdetT : Bᵀ.det ≠ 0 := by rw [det_transpose]; exact hs
  by_contra hci
  exact hdetT (exists_mulVec_eq_zero_iff.mp ⟨c, fun h ↦ hci (congrFun h i), hmul⟩)

private noncomputable def rowPrefixSpan {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin m) (Fin m) K) (n : ℕ) : Submodule K (Fin m → K) :=
  Submodule.span K ((fun k : Fin m ↦ M k) '' {k : Fin m | (k : ℕ) < n})

private noncomputable def greedyPivotSet {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin m) (Fin m) K) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ M i ∉ rowPrefixSpan M (i : ℕ)

private lemma greedyPivotSet_prefix_spec {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin m) (Fin m) K) {n : ℕ} (hnm : n ≤ m) :
    let prefSet := (greedyPivotSet M).filter fun k : Fin m ↦ (k : ℕ) < n
    rowPrefixSpan M n = Submodule.span K (Set.range (fun i : prefSet ↦ M i.1)) ∧
      LinearIndependent K (fun i : prefSet ↦ M i.1) ∧
      Module.finrank K (rowPrefixSpan M n) = prefSet.card := by
  classical
  induction n with
  | zero =>
    have hemp : ((greedyPivotSet M).filter fun k : Fin m ↦ (k : ℕ) < 0) = ∅ := by ext k; simp
    have hsp0 : rowPrefixSpan M 0 = ⊥ := by simp [rowPrefixSpan]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsp0]; symm; rw [Submodule.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      have hi := i.2
      simp only [hemp, Finset.notMem_empty] at hi
    · rw [Fintype.linearIndependent_iff]; intro g _ i
      have hi := i.2
      simp only [hemp, Finset.notMem_empty] at hi
    · rw [hsp0, finrank_bot, hemp, Finset.card_empty]
  | succ n ih =>
    obtain ⟨ih_span, ih_li, ih_fin⟩ := ih (Nat.le_of_succ_le hnm)
    let idx : Fin m := ⟨n, hnm⟩
    let prevSet := (greedyPivotSet M).filter fun k : Fin m ↦ (k : ℕ) < n
    let nextSet := (greedyPivotSet M).filter fun k : Fin m ↦ (k : ℕ) < n + 1
    have hset_succ : {k : Fin m | (k : ℕ) < n + 1} = insert idx {k : Fin m | (k : ℕ) < n} := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff, idx]; omega
    have hspan_succ : rowPrefixSpan M (n + 1) = (K ∙ M idx) ⊔ rowPrefixSpan M n := by
      simp only [rowPrefixSpan, hset_succ, Set.image_insert_eq, Submodule.span_insert]
    by_cases hmem : M idx ∈ rowPrefixSpan M n
    · have hps_eq : nextSet = prevSet := by
        ext k
        simp only [nextSet, prevSet, greedyPivotSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hk1, hk2⟩ ↦ ⟨hk1, ?_⟩, fun ⟨hk1, hk2⟩ ↦ ⟨hk1, Nat.lt_succ_of_lt hk2⟩⟩
        by_cases hkn : (k : ℕ) = n
        · have hki : k = idx := Fin.ext hkn; subst hki; exact absurd hmem hk1
        · omega
      have hsp_eq : rowPrefixSpan M (n + 1) = rowPrefixSpan M n := by
        rw [hspan_succ,
          sup_of_le_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))]
      refine ⟨?_, ?_, ?_⟩
      · change rowPrefixSpan M (n + 1) = Submodule.span K (Set.range fun i : nextSet ↦ M i.1)
        rw [hsp_eq, ih_span, hps_eq]
      · let e : prevSet ≃ nextSet := Equiv.subtypeEquivRight fun k ↦ by rw [hps_eq]
        rw [← linearIndependent_equiv e]
        exact ih_li
      · change Module.finrank K (rowPrefixSpan M (n + 1)) = nextSet.card
        rw [hsp_eq, hps_eq, ih_fin]
    · have hnotmem : idx ∉ prevSet := by simp [prevSet, idx]
      have hps_eq : nextSet = insert idx prevSet := by
        ext k
        simp only [nextSet, prevSet, greedyPivotSet, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Fin.ext_iff, idx]
        constructor
        · rintro ⟨hk1, hk2⟩
          by_cases hkn : (k : ℕ) = n
          · exact Or.inl hkn
          · exact Or.inr ⟨hk1, by omega⟩
        · rintro (hk_eq | ⟨hk1, hk2⟩)
          · have hki : k = idx := Fin.ext hk_eq; subst hki; exact ⟨hmem, Nat.lt_succ_self _⟩
          · exact ⟨hk1, Nat.lt_succ_of_lt hk2⟩
      let e : Option prevSet ≃ nextSet :=
        { toFun := Option.elim' ⟨idx, hps_eq ▸ Finset.mem_insert_self idx _⟩ fun x ↦
            ⟨x.1, hps_eq ▸ Finset.mem_insert_of_mem x.2⟩
          invFun := fun x ↦ if hx : x.1 = idx then none else some ⟨x.1,
            (Finset.mem_insert.mp (hps_eq ▸ x.2)).resolve_left hx⟩
          left_inv := by
            rintro (_ | x)
            · simp
            · have hne : x.1 ≠ idx := fun h ↦ hnotmem (h ▸ x.2)
              simp [hne]
          right_inv := fun x ↦ by
            by_cases hx : x.1 = idx
            · simp only [hx, ↓reduceDIte]; exact Subtype.ext hx.symm
            · simp [hx] }
      have hcomp : (fun i : nextSet ↦ M i.1) ∘ e =
          Option.elim' (M idx) (fun x : prevSet ↦ M x.1) := by ext (_ | _) <;> rfl
      have hli_succ : LinearIndependent K (fun i : nextSet ↦ M i.1) := by
        rw [← linearIndependent_equiv e, hcomp, linearIndependent_option]
        refine ⟨ih_li, ?_⟩
        simp only [Option.elim'_none, Function.comp_def, Option.elim'_some]
        rwa [← ih_span]
      have hsp_succ :
          rowPrefixSpan M (n + 1) = Submodule.span K (Set.range (fun i : nextSet ↦ M i.1)) := by
        rw [hspan_succ, ih_span]
        have hrng : Set.range (fun i : nextSet ↦ M i.1) =
            insert (M idx) (Set.range (fun x : prevSet ↦ M x.1)) := by
          ext v; simp [hps_eq, eq_comm]
        rw [hrng, Submodule.span_insert]
      exact ⟨hsp_succ, hli_succ, by rw [hsp_succ, finrank_span_eq_card hli_succ, Fintype.card_coe]⟩

private lemma card_greedyPivotSet_filter_lt_orderEmb_le {m rnk : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin m) (Fin m) K} (hs_card : (greedyPivotSet M).card = rnk)
    (r : Fin rnk) :
    ((greedyPivotSet M).filter fun k : Fin m ↦
      (k : ℕ) < (greedyPivotSet M |>.orderEmbOfFin hs_card r : ℕ)).card ≤ r.1 := by
  let es : Fin rnk ↪o Fin m := (greedyPivotSet M).orderEmbOfFin hs_card
  let prefEs := (greedyPivotSet M).filter fun k : Fin m ↦ (k : ℕ) < (es r : ℕ)
  have hsub : prefEs ⊆ (Finset.univ.filter fun j : Fin rnk ↦ j.1 < r.1).image es := by
    intro x hx
    obtain ⟨j, rfl⟩ : x ∈ Set.range es := by
      rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hx).1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, es.lt_iff_lt.mp (Finset.mem_filter.mp hx).2⟩, rfl⟩
  calc prefEs.card ≤ ((Finset.univ.filter fun j : Fin rnk ↦ j.1 < r.1).image es).card :=
        Finset.card_le_card hsub
    _ = (Finset.univ.filter fun j : Fin rnk ↦ j.1 < r.1).card :=
        Finset.card_image_of_injective _ es.injective
    _ ≤ (Finset.range r.1).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
    _ = r.1 := Finset.card_range r.1

/-- For any matrix `M : Matrix (Fin m) (Fin m) K` over a field `K` satisfying
`∀ v, M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0`, there exists a unique subset `s ⊆ Finset.univ` of cardinality
`M.rank` with `M.principalMinor s ≠ 0` that minimizes the index sum `∑ i ∈ s, (i : ℕ)` among all
such subsets. -/
theorem exists_unique_min_sum_principalMinor_ne_zero_of_mulVec_eq_zero_iff {m : ℕ} {K : Type*}
    [Field K] {M : Matrix (Fin m) (Fin m) K}
    (hker : ∀ v : Fin m → K, M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0) :
    ∃ s ∈ Finset.univ.powersetCard M.rank,
      M.principalMinor s ≠ 0 ∧
        ∀ t ∈ Finset.univ.powersetCard M.rank, M.principalMinor t ≠ 0 →
          (∑ i ∈ s, (i : ℕ)) ≤ (∑ i ∈ t, (i : ℕ)) ∧
            ((∑ i ∈ s, (i : ℕ)) = (∑ i ∈ t, (i : ℕ)) ↔ t = s) := by
  classical
  -- Step 1: Show the greedy pivot set `s` has cardinality `M.rank` and nonzero principal minor.
  let s : Finset (Fin m) := greedyPivotSet M
  obtain ⟨hm_span, hm_li, hm_fin⟩ := greedyPivotSet_prefix_spec M le_rfl
  have hps_m : ((greedyPivotSet M).filter fun k : Fin m ↦ (k : ℕ) < m) = s := by ext k; simp [s]
  have hspan_m : rowPrefixSpan M m = Submodule.span K (Set.range M.row) := by
    simp only [rowPrefixSpan]; congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.is_lt, true_and, Set.mem_range]; rfl
  have hs_card : s.card = M.rank := by
    rw [← hps_m, ← hm_fin, hspan_m, M.rank_eq_finrank_span_row]
  have hs_li : LinearIndependent K (fun i : s ↦ M i.1) := by
    let e : ((greedyPivotSet M).filter fun k : Fin m ↦ (k : ℕ) < m) ≃ s :=
      Equiv.subtypeEquivRight fun k ↦ by rw [hps_m]
    rw [← linearIndependent_equiv e]
    exact hm_li
  have hs_span : ∀ r : Fin m, M r ∈ Submodule.span K (Set.range (fun i : s ↦ M i.1)) := by
    intro r
    have hr : M r ∈ rowPrefixSpan M m := by rw [hspan_m]; exact Submodule.subset_span ⟨r, rfl⟩
    rw [hm_span] at hr
    have hrng :
        Set.range (fun i : ((greedyPivotSet M).filter fun k : Fin m ↦ (k : ℕ) < m) ↦ M i.1) =
          Set.range (fun i : s ↦ M i.1) := by ext v; simp [s]
    rwa [hrng] at hr
  have hs_minor := principalMinor_ne_zero_of_mulVec_eq_zero_iff_of_span hker hs_li hs_span
  refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩, hs_minor, ?_⟩
  -- Step 2: Prove coordinatewise dominance `es r ≤ et r` for any nonzero `M.rank`-minor `t`.
  intro t ht ht_minor
  have ht_card : t.card = M.rank := (Finset.mem_powersetCard.mp ht).2
  let es : Fin M.rank ↪o Fin m := s.orderEmbOfFin hs_card
  let et : Fin M.rank ↪o Fin m := t.orderEmbOfFin ht_card
  have ht_li : LinearIndependent K (fun r : Fin M.rank ↦ M (et r)) := by
    let f : Fin M.rank → t := fun r ↦ ⟨et r, Finset.orderEmbOfFin_mem t ht_card r⟩
    exact (linearIndependent_rows_of_principalMinor_ne_zero ht_minor).comp f
      (fun _ _ hab ↦ et.injective (congrArg Subtype.val hab))
  have hle_emb : ∀ r : Fin M.rank, es r ≤ et r := by
    intro r; by_contra hlt; rw [not_le] at hlt
    let u : Fin (r.1 + 1) → Fin M.rank := fun j ↦ ⟨j.1, by omega⟩
    have hu_li : LinearIndependent K (fun j : Fin (r.1 + 1) ↦ M (et (u j))) :=
      ht_li.comp u (fun _ _ hab ↦ Fin.ext (congrArg (fun x : Fin M.rank ↦ x.1) hab))
    have hu_mem : Submodule.span K (Set.range (fun j : Fin (r.1 + 1) ↦ M (et (u j)))) ≤
        rowPrefixSpan M (es r : ℕ) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨et (u j), ?_, rfl⟩
      exact lt_of_le_of_lt (et.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ j.2))) hlt
    obtain ⟨_, _, hfin_es⟩ := greedyPivotSet_prefix_spec M (Nat.le_of_lt (es r).2)
    have hcard_lt := card_greedyPivotSet_filter_lt_orderEmb_le hs_card r
    have hcontra : r.1 + 1 ≤ r.1 := by
      calc r.1 + 1 = Fintype.card (Fin (r.1 + 1)) := (Fintype.card_fin (r.1 + 1)).symm
        _ = Module.finrank K
              (Submodule.span K (Set.range (fun j : Fin (r.1 + 1) ↦ M (et (u j))))) :=
          (finrank_span_eq_card hu_li).symm
        _ ≤ Module.finrank K (rowPrefixSpan M (es r : ℕ)) := Submodule.finrank_mono hu_mem
        _ = ((greedyPivotSet M).filter fun k : Fin m ↦ (k : ℕ) < (es r : ℕ)).card := hfin_es
        _ ≤ r.1 := hcard_lt
    omega
  -- Step 3: Deduce the index-sum inequality and uniqueness from coordinatewise dominance.
  have hsum_emb : ∀ (u : Finset (Fin m)) (hu : u.card = M.rank),
      (∑ i ∈ u, (i : ℕ)) = ∑ r : Fin M.rank, (u.orderEmbOfFin hu r : ℕ) := by
    intro u hu
    have himg : Finset.univ.image (u.orderEmbOfFin hu) = u := by ext x; simp
    conv_lhs => rw [← himg]
    exact Finset.sum_image (fun _ _ _ _ h ↦ (u.orderEmbOfFin hu).injective h)
  rw [hsum_emb s hs_card, hsum_emb t ht_card]
  refine ⟨Finset.sum_le_sum fun r _ ↦ hle_emb r, ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩⟩
  have hpoint :=
    (Finset.sum_eq_sum_iff_of_le (fun r _ ↦ Fin.le_iff_val_le_val.mp (hle_emb r))).mp heq
  have hemb_eq : es = et := by ext r; exact hpoint r (Finset.mem_univ r)
  refine Finset.ext fun x ↦ ?_
  have hxs : x ∈ s ↔ x ∈ Set.range es := by rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
  have hxt : x ∈ t ↔ x ∈ Set.range et := by rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
  rw [hxt, hxs, hemb_eq]

/-- For any symmetric matrix `M : Matrix (Fin m) (Fin m) K` over a field `K`, there exists a unique
subset `s ⊆ Finset.univ` of cardinality `M.rank` with `M.principalMinor s ≠ 0` that minimizes the
index sum `∑ i ∈ s, (i : ℕ)` among all such subsets. -/
theorem isSymm_exists_unique_min_sum_principalMinor_ne_zero {m : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin m) (Fin m) K} (hM : M.IsSymm) :
    ∃ s ∈ Finset.univ.powersetCard M.rank,
      M.principalMinor s ≠ 0 ∧
        ∀ t ∈ Finset.univ.powersetCard M.rank, M.principalMinor t ≠ 0 →
          (∑ i ∈ s, (i : ℕ)) ≤ (∑ i ∈ t, (i : ℕ)) ∧
            ((∑ i ∈ s, (i : ℕ)) = (∑ i ∈ t, (i : ℕ)) ↔ t = s) :=
  exists_unique_min_sum_principalMinor_ne_zero_of_mulVec_eq_zero_iff fun v ↦ by rw [hM.eq]

end SymmetricPrincipalMinor

/-! ### Mulmuley's characteristic-polynomial rank theorem -/

section MulmuleyCharpoly

private lemma principalMinor_diagonal_pow_mul_map_C {m : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin m) (Fin m) K) (t : Finset (Fin m)) :
    (diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) * M.map C).principalMinor t =
      Polynomial.monomial (∑ i ∈ t, (i : ℕ)) (M.principalMinor t) := by
  have hmat :
      diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) * M.map C =
        of fun (i j : Fin m) ↦ (X : K[X]) ^ (i : ℕ) * (M.map C) i j := by
    ext i j; simp [diagonal_mul]
  have hcol := principalMinor_mul_column (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) (M.map C) t
  have hmap := principalMinor_map (C : K →+* K[X]) M t
  rw [hmat, hcol, hmap, Finset.prod_pow_eq_pow_sum, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

private lemma rootMultiplicity_zero_eq_of_coeff_ne_zero {R : Type*} [CommRing R]
    {p : R[X]} {d : ℕ} (hd : p.coeff d ≠ 0) (hlt : ∀ r < d, p.coeff r = 0) :
    p.rootMultiplicity 0 = d := by
  have hp : p ≠ 0 := fun h ↦ hd (by simp [h])
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree']
  exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hd)
    (Polynomial.le_natTrailingDegree hp hlt)

/-- **Mulmuley's rank theorem under kernel symmetry**: for any matrix `M : Matrix (Fin m) (Fin m) K`
over a field `K` satisfying `∀ v, M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0` and
`D = diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ))`, the multiplicity of `0` as a root of
`(D * M.map C).charpoly` over `K[X]` equals `m - M.rank`. -/
theorem rootMultiplicity_zero_charpoly_diagonal_pow_mul_map_C_of_mulVec_eq_zero_iff {m : ℕ}
    {K : Type*} [Field K] {M : Matrix (Fin m) (Fin m) K}
    (hker : ∀ v : Fin m → K, M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0) :
    ((diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) * M.map C).charpoly).rootMultiplicity 0 =
      m - M.rank := by
  let D : Matrix (Fin m) (Fin m) K[X] := diagonal fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)
  let A : Matrix (Fin m) (Fin m) K[X] := D * M.map C
  -- Step 1: Express each coefficient of `A.charpoly` as a weighted sum of principal minors.
  have hcoeff : ∀ k ≤ m,
      A.charpoly.coeff (m - k) =
        (-1 : K[X]) ^ k * ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          Polynomial.monomial (∑ i ∈ t, (i : ℕ)) (M.principalMinor t) := by
    intro k hk
    have hsub_card : Fintype.card (Fin m) - k = m - k := by rw [Fintype.card_fin]
    have hg := A.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum
      (show k ≤ Fintype.card (Fin m) by rw [Fintype.card_fin]; exact hk)
    rw [hsub_card] at hg
    rw [hg, principalMinorSum_def]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ principalMinor_diagonal_pow_mul_map_C M t)
  -- Step 2: Isolate the unique minimum-index-sum term at degree `m - M.rank`.
  have hrk_le : M.rank ≤ m := M.rank_le_height
  obtain ⟨s, hs_mem, hs_minor, hs_min⟩ :=
    exists_unique_min_sum_principalMinor_ne_zero_of_mulVec_eq_zero_iff hker
  let w₀ : ℕ := ∑ i ∈ s, (i : ℕ)
  have hd_ne : A.charpoly.coeff (m - M.rank) ≠ 0 := by
    intro hzero
    have hcw : (A.charpoly.coeff (m - M.rank)).coeff w₀ = 0 := by rw [hzero, Polynomial.coeff_zero]
    rw [hcoeff M.rank hrk_le] at hcw
    have hneg : (-1 : K[X]) ^ M.rank = C ((-1 : K) ^ M.rank) := by simp
    rw [hneg, Polynomial.coeff_C_mul] at hcw
    have hsum_w :
        (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard M.rank,
          Polynomial.monomial (∑ i ∈ t, (i : ℕ)) (M.principalMinor t)).coeff w₀ =
          M.principalMinor s := by
      change (Polynomial.lcoeff K w₀) _ = _
      rw [map_sum, Finset.sum_eq_single s]
      · simp [w₀]
      · intro t ht hts
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
        split_ifs with hw
        · by_cases htm : M.principalMinor t = 0
          · exact htm
          · exfalso; exact hts (((hs_min t ht htm).2).mp hw.symm)
        · rfl
      · intro hns; exact (hns hs_mem).elim
    rw [hsum_w] at hcw
    exact mul_ne_zero (pow_ne_zero M.rank (neg_ne_zero.mpr one_ne_zero)) hs_minor hcw
  -- Step 3: All lower-degree coefficients vanish because `principalMinor` vanishes above `M.rank`.
  have hlt_zero : ∀ r < m - M.rank, A.charpoly.coeff r = 0 := by
    intro r hr
    have hsub : m - (m - r) = r := by omega
    rw [← hsub, hcoeff (m - r) (Nat.sub_le m r)]
    have hsum0 :
        (∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - r),
          Polynomial.monomial (∑ i ∈ t, (i : ℕ)) (M.principalMinor t)) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht_card : t.card = m - r := (Finset.mem_powersetCard.mp ht).2
      rw [_root_.Matrix.principalMinor_eq_zero_of_rank_lt M (by omega),
        Polynomial.monomial_zero_right]
    rw [hsum0, mul_zero]
  exact rootMultiplicity_zero_eq_of_coeff_ne_zero hd_ne hlt_zero

/-- **Mulmuley's symmetric matrix rank theorem**: for a symmetric matrix
`M : Matrix (Fin m) (Fin m) K` over a field `K` and
`D = diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ))`, the multiplicity of `0` as a root of
`(D * M.map C).charpoly` over `K[X]` equals `m - M.rank`. -/
theorem rootMultiplicity_zero_charpoly_diagonal_pow_mul_map_C_of_isSymm {m : ℕ} {K : Type*}
    [Field K] {M : Matrix (Fin m) (Fin m) K} (hM : M.IsSymm) :
    ((diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) * M.map C).charpoly).rootMultiplicity 0 =
      m - M.rank :=
  rootMultiplicity_zero_charpoly_diagonal_pow_mul_map_C_of_mulVec_eq_zero_iff fun v ↦ by rw [hM.eq]

/-- Extracting the non-`X`-divisible cofactor `g` of `(D * M.map C).charpoly = X ^ k * g` for a
matrix `M : Matrix (Fin m) (Fin m) K` satisfying `∀ v, M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0` recovers
`g.natDegree = M.rank`. -/
theorem natDegree_eq_rank_of_charpoly_diagonal_pow_mul_map_C_of_mulVec_eq_zero_iff {m k : ℕ}
    {K : Type*} [Field K] {M : Matrix (Fin m) (Fin m) K}
    (hker : ∀ v : Fin m → K, M *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0) {g : K[X][X]}
    (hfac : (diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) * M.map C).charpoly = X ^ k * g)
    (hg : ¬ (X ∣ g)) :
    g.natDegree = M.rank := by
  let p := (diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) * M.map C).charpoly
  have hg_ne : g ≠ 0 := fun h ↦ hg (h ▸ dvd_zero X)
  have hg_coeff0 : g.coeff 0 ≠ 0 := by rwa [Ne, ← Polynomial.X_dvd_iff]
  have hmult : p.rootMultiplicity 0 = k := by
    change (diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) * M.map C).charpoly.rootMultiplicity
      0 = k
    rw [hfac, mul_comm, Polynomial.rootMultiplicity_eq_natTrailingDegree',
      Polynomial.natTrailingDegree_mul_X_pow hg_ne,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hg_coeff0), zero_add]
  have hk_eq : k = m - M.rank := by
    rw [← hmult]
    exact rootMultiplicity_zero_charpoly_diagonal_pow_mul_map_C_of_mulVec_eq_zero_iff hker
  have hdeg_p : p.natDegree = m := by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdeg_fac : p.natDegree = k + g.natDegree := by
    dsimp [p]
    rw [hfac, Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero) hg_ne,
      Polynomial.natDegree_X_pow]
  have hrk_le : M.rank ≤ m := M.rank_le_height
  omega

/-- Extracting the non-`X`-divisible cofactor `g` of `(D * M.map C).charpoly = X ^ k * g` for a
symmetric matrix `M : Matrix (Fin m) (Fin m) K` recovers `g.natDegree = M.rank`. -/
theorem natDegree_eq_rank_of_charpoly_diagonal_pow_mul_map_C_of_isSymm {m k : ℕ} {K : Type*}
    [Field K] {M : Matrix (Fin m) (Fin m) K} (hM : M.IsSymm) {g : K[X][X]}
    (hfac : (diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) * M.map C).charpoly = X ^ k * g)
    (hg : ¬ (X ∣ g)) :
    g.natDegree = M.rank :=
  natDegree_eq_rank_of_charpoly_diagonal_pow_mul_map_C_of_mulVec_eq_zero_iff
    (fun v ↦ by rw [hM.eq]) hfac hg

/-- For any rectangular matrix `F : Matrix (Fin m) (Fin n) K`, the symmetric block lift
`((fromBlocks 0 F Fᵀ 0).reindex finSumFinEquiv finSumFinEquiv)` is symmetric. -/
theorem isSymm_reindex_fromBlocks_zero_transpose {m n : ℕ} {K : Type*} [Zero K]
    (F : Matrix (Fin m) (Fin n) K) :
    ((fromBlocks (0 : Matrix (Fin m) (Fin m) K) F Fᵀ
        (0 : Matrix (Fin n) (Fin n) K)).reindex finSumFinEquiv finSumFinEquiv).IsSymm :=
  (IsSymm.fromBlocks isSymm_zero rfl isSymm_zero).reindex finSumFinEquiv

/-- For any rectangular matrix `F : Matrix (Fin m) (Fin n) K` over a field `K`, the symmetric block
lift `((fromBlocks 0 F Fᵀ 0).reindex finSumFinEquiv finSumFinEquiv)` has rank `2 * F.rank`. -/
theorem rank_reindex_fromBlocks_zero_transpose {m n : ℕ} {K : Type*} [Field K]
    (F : Matrix (Fin m) (Fin n) K) :
    ((fromBlocks (0 : Matrix (Fin m) (Fin m) K) F Fᵀ
        (0 : Matrix (Fin n) (Fin n) K)).reindex finSumFinEquiv finSumFinEquiv).rank =
      2 * F.rank := by
  have hswap :
      fromBlocks (0 : Matrix (Fin m) (Fin m) K) F Fᵀ (0 : Matrix (Fin n) (Fin n) K) =
        (fromBlocks F (0 : Matrix (Fin m) (Fin m) K)
          (0 : Matrix (Fin n) (Fin n) K) Fᵀ).submatrix
          (Equiv.refl (Fin m ⊕ Fin n)) (Equiv.sumComm (Fin m) (Fin n)) := by
    ext (i | i) (j | j) <;> simp
  rw [rank_reindex, hswap, rank_submatrix, rank_fromBlocks_zero, rank_transpose, two_mul]

/-- **Mulmuley's rectangular matrix rank reduction**: for any `F : Matrix (Fin m) (Fin n) K` over a
field `K`, lifting `F` to the symmetric `(m + n) × (m + n)` matrix
`M = (fromBlocks 0 F Fᵀ 0).reindex finSumFinEquiv finSumFinEquiv` yields `g.natDegree = 2 * F.rank`
and `g.natDegree / 2 = F.rank` whenever `(D * M.map C).charpoly = X ^ k * g` with `¬ (X ∣ g)`. -/
theorem natDegree_eq_two_mul_rank_of_charpoly_diagonal_pow_mul_blockSymm {m n k : ℕ} {K : Type*}
    [Field K] (F : Matrix (Fin m) (Fin n) K) {g : K[X][X]}
    (hfac :
      (diagonal (fun i : Fin (m + n) ↦ (X : K[X]) ^ (i : ℕ)) *
          ((fromBlocks (0 : Matrix (Fin m) (Fin m) K) F Fᵀ
              (0 : Matrix (Fin n) (Fin n) K)).reindex
            finSumFinEquiv finSumFinEquiv).map C).charpoly =
        X ^ k * g)
    (hg : ¬ (X ∣ g)) :
    g.natDegree = 2 * F.rank ∧ g.natDegree / 2 = F.rank := by
  have hdeg := natDegree_eq_rank_of_charpoly_diagonal_pow_mul_map_C_of_isSymm
    (isSymm_reindex_fromBlocks_zero_transpose F) hfac hg
  rw [rank_reindex_fromBlocks_zero_transpose] at hdeg
  exact ⟨hdeg, by omega⟩

end MulmuleyCharpoly

/-! ### Boundary cases and non-symmetric sharpness -/

section BoundaryAndSharpness

/-- For the zero matrix `0 : Matrix (Fin m) (Fin m) K` over a field `K`, `0` is a root of
`(D * (0 : Matrix (Fin m) (Fin m) K).map C).charpoly` of multiplicity `m`. -/
theorem rootMultiplicity_zero_charpoly_diagonal_pow_mul_zero (m : ℕ) (K : Type*) [Field K] :
    ((diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) *
        (0 : Matrix (Fin m) (Fin m) K).map C).charpoly).rootMultiplicity 0 = m := by
  rw [rootMultiplicity_zero_charpoly_diagonal_pow_mul_map_C_of_isSymm isSymm_zero,
    rank_zero, Nat.sub_zero]

/-- For the identity matrix `1 : Matrix (Fin m) (Fin m) K` over a field `K`, `0` has multiplicity
`0` in `(D * (1 : Matrix (Fin m) (Fin m) K).map C).charpoly`. -/
theorem rootMultiplicity_zero_charpoly_diagonal_pow_mul_one (m : ℕ) (K : Type*) [Field K] :
    ((diagonal (fun i : Fin m ↦ (X : K[X]) ^ (i : ℕ)) *
        (1 : Matrix (Fin m) (Fin m) K).map C).charpoly).rootMultiplicity 0 = 0 := by
  rw [rootMultiplicity_zero_charpoly_diagonal_pow_mul_map_C_of_isSymm isSymm_one,
    rank_one, Fintype.card_fin, Nat.sub_self]

/-- **Sharpness counterexample**: kernel symmetry is essential in Mulmuley's theorem. On `Fin 2`
over `ℚ`, the upper-triangular nilpotent matrix `M` with `M 0 1 = 1` and `0` elsewhere is
non-symmetric of rank `1`, yet `(diagonal ![1, X] * M.map C).charpoly = X ^ 2` has `0`-root
multiplicity `2 ≠ 2 - 1`. -/
theorem exists_not_isSymm_charpoly_diagonal_pow_mul_ne :
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ,
      ¬ M.IsSymm ∧ M.rank = 1 ∧
        (diagonal (fun i : Fin 2 ↦ (X : ℚ[X]) ^ (i : ℕ)) * M.map C).charpoly = X ^ 2 ∧
        ((diagonal (fun i : Fin 2 ↦ (X : ℚ[X]) ^ (i : ℕ)) * M.map C).charpoly).rootMultiplicity 0 ≠
          2 - M.rank := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℚ) else 0
  have hnot_symm : ¬ M.IsSymm := fun h ↦ by have h01 := h.apply 0 1; simp [M] at h01
  have hrk : M.rank = 1 := by
    have hle : M.rank ≤ 1 := by
      have hsupp : Function.support M.row ⊆ ({0} : Finset (Fin 2)) := by
        intro i hi
        fin_cases i
        · simp
        · exfalso; apply hi; ext j; simp [M]
      simpa using M.rank_le_card_of_support_subset {0} hsupp
    have hne : M.rank ≠ 0 := by
      intro hrk0
      have hbot : Submodule.span ℚ (Set.range M.row) = ⊥ := by
        rw [← Submodule.finrank_eq_zero, ← M.rank_eq_finrank_span_row, hrk0]
      have hm0 : M.row 0 ∈ Submodule.span ℚ (Set.range M.row) := Submodule.subset_span ⟨0, rfl⟩
      rw [hbot, Submodule.mem_bot] at hm0
      have h01 := congrFun hm0 1
      simp [M] at h01
    omega
  have hcp : (diagonal (fun i : Fin 2 ↦ (X : ℚ[X]) ^ (i : ℕ)) * M.map C).charpoly = X ^ 2 := by
    rw [charpoly, det_fin_two]; simp [charmatrix, diagonal_mul, M, sq]
  refine ⟨M, hnot_symm, hrk, hcp, ?_⟩
  rw [hcp, hrk, Polynomial.rootMultiplicity_eq_natTrailingDegree',
    Polynomial.natTrailingDegree_X_pow]
  norm_num

end BoundaryAndSharpness

end PaperLib.Matrix
