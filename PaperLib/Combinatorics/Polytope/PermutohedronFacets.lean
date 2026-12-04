/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.IsospectralStaircase

/-!
# Permutohedron Facets, Crossing Edges, and Special-Facet Incidence Graphs

Textbook combinatorics of permutohedron facets, facet colorings, ordered-partition vertex
permutations, Hessenberg crossing edges and cut complexities, special facets of complexity-one
Hessenberg functions (`Matrix.bumpHessenberg`), and the low-dimensional special-facet incidence
graphs for `n = 4` and `n = 5`, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Throughout, `Fin n` is `0`-indexed (`{0, …, n - 1}`), and Hessenberg functions
`h : Fin n → Fin n` are written in `0`-indexed tuple notation `(h(0), …, h(n - 1))`.

## Main definitions

* **Permutohedron facets & colorings**: `PaperLib.Combinatorics.Polytope.permutohedronFacets`,
  `PaperLib.Combinatorics.Polytope.facetColor`,
  `PaperLib.Combinatorics.Polytope.permutohedronFacetsOfColor`,
  `PaperLib.Combinatorics.Polytope.permutohedronFacetPerms`.
* **Crossing edges & special facets**:
  `PaperLib.Combinatorics.Polytope.hessenbergCrossingEdges`,
  `PaperLib.Combinatorics.Polytope.hessenbergBlockEdgesLeft`,
  `PaperLib.Combinatorics.Polytope.hessenbergBlockEdgesRight`,
  `PaperLib.Combinatorics.Polytope.hessenbergCutComplexity`,
  `PaperLib.Combinatorics.Polytope.IsSpecialColor`,
  `PaperLib.Combinatorics.Polytope.specialFacets`.

## Main results

* `PaperLib.Combinatorics.Polytope.card_permutohedronFacets`,
  `PaperLib.Combinatorics.Polytope.card_permutohedronFacetsOfColor`,
  `PaperLib.Combinatorics.Polytope.card_permutohedronFacetsOfColor_succ_ne`: facet counts
  `2^n - 2` and `Nat.choose n k`.
* `PaperLib.Combinatorics.Polytope.sum_comp_mem_permutohedronFacetPerms`,
  `PaperLib.Combinatorics.Polytope.card_permutohedronFacetPerms`,
  `PaperLib.Combinatorics.Polytope.exists_mem_permutohedronFacetPerms_iff_isChain`,
  `PaperLib.Combinatorics.Polytope.inter_permutohedronFacetPerms_nonempty_iff`: supporting
  hyperplane identity, product cardinality `|S|! * (n - |S|)!`, and ordered-partition chain
  intersection criterion.
* `PaperLib.Combinatorics.Polytope.card_block_edges_add_crossing`,
  `PaperLib.Combinatorics.Polytope.hessenbergCutComplexity_eq`,
  `PaperLib.Combinatorics.Polytope.card_hessenbergCrossingEdges_tridiagonalHessenberg`,
  `PaperLib.Combinatorics.Polytope.card_hessenbergCrossingEdges_bumpHessenberg`,
  `PaperLib.Combinatorics.Polytope.isSpecialColor_bumpHessenberg_iff`,
  `PaperLib.Combinatorics.Polytope.hessenbergCutComplexity_bumpHessenberg`: cut-complexity
  dichotomy and special facet colors for `bumpHessenberg`.
* `PaperLib.Combinatorics.Polytope.specialFacets_bumpHessenberg_four`,
  `PaperLib.Combinatorics.Polytope.specialFacets_bumpHessenberg_five_zero`,
  `PaperLib.Combinatorics.Polytope.specialFacets_bumpHessenberg_five_one`,
  `PaperLib.Combinatorics.Polytope.almostCompleteBipartite_five_connected`,
  `PaperLib.Combinatorics.Polytope.specialFacets_bumpHessenberg_five_two`: explicit incidence
  graphs for `n = 4` and `n = 5` (`K_5` and `\tilde{K}_{5,5}`).

## References

* F. De Mari, C. Procesi, and M. A. Shayman, *Hessenberg Varieties*, Trans. Amer. Math. Soc.
  **332** (1992), 529–534, DOI: 10.1090/s0002-9947-1992-1043857-6.
* A. Postnikov, *Permutohedra, Associahedra, and Beyond*, Int. Math. Res. Not. IMRN (2009),
  DOI: 10.1093/imrn/rnn153.
* P. Brosnan and T. Y. Chow, *Unit interval orders and the dot action on the cohomology of
  regular semisimple Hessenberg varieties*, Adv. Math. **329** (2018), 955–1001,
  DOI: 10.1016/j.aim.2018.02.020.
-/

public section

namespace PaperLib.Combinatorics.Polytope

open _root_.Matrix
  (hessenbergEdges mem_hessenbergEdges_iff hessenbergDim hessenbergComplexity
    hessenbergComplexity_def card_hessenbergEdges_eq_hessenbergDim tridiagonalHessenberg
    tridiagonalHessenberg_apply_val bumpHessenberg bumpHessenberg_apply_self
    bumpHessenberg_apply_ne hessenbergDim_bumpHessenberg)

/-! ### 1. Permutohedron facets, coloring, and ordered-partition intersections -/

section PermutohedronFacets

variable {n : ℕ}

/-- The facets of $Pe^{n - 1}$: proper nonempty subsets $S \subsetneq \mathrm{Fin}\,n$. -/
def permutohedronFacets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S : Finset (Fin n) ↦ 0 < S.card ∧ S.card < n

/-- Membership characterization for `permutohedronFacets`. -/
theorem mem_permutohedronFacets_iff {S : Finset (Fin n)} :
    S ∈ permutohedronFacets n ↔ 0 < S.card ∧ S.card < n := by
  simp [permutohedronFacets]

/-- Exact total count of facets of $Pe^{n - 1}$: for $1 \le n$, there are $2^n - 2$ facets. -/
theorem card_permutohedronFacets (hn : 1 ≤ n) : (permutohedronFacets n).card = 2 ^ n - 2 := by
  have heq : permutohedronFacets n =
      (Finset.univ.erase (∅ : Finset (Fin n))).erase Finset.univ := by
    ext S
    simp only [mem_permutohedronFacets_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hp, hl⟩ ↦ ⟨fun h ↦ by simp [h] at hl, fun h ↦ by simp [h] at hp⟩,
      fun ⟨hnu, hne⟩ ↦ ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
        lt_of_le_of_ne (by simpa using S.card_le_univ)
          fun hc ↦ hnu (Finset.eq_univ_of_card S (by simpa using hc))⟩⟩
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ := fun h ↦ by
    have := congrArg Finset.card h
    simp at this
    omega
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]
  omega

/-- The **color** of a facet $S \subseteq \mathrm{Fin}\,n$ is its cardinality $|S|$. -/
def facetColor (S : Finset (Fin n)) : ℕ := S.card

/-- Definitional unfolding of `facetColor`. -/
theorem facetColor_def (S : Finset (Fin n)) : facetColor S = S.card := by rfl

/-- The facets of $Pe^{n - 1}$ of color `k` (empty for `k = 0` or `n ≤ k`). -/
def permutohedronFacetsOfColor (n k : ℕ) : Finset (Finset (Fin n)) :=
  (permutohedronFacets n).filter fun S ↦ S.card = k

/-- Membership characterization for `permutohedronFacetsOfColor`. -/
theorem mem_permutohedronFacetsOfColor_iff {k : ℕ} {S : Finset (Fin n)} :
    S ∈ permutohedronFacetsOfColor n k ↔ 0 < S.card ∧ S.card < n ∧ S.card = k := by
  simp [permutohedronFacetsOfColor, mem_permutohedronFacets_iff, and_assoc]

/-- Identification of `permutohedronFacetsOfColor n k` with `Finset.powersetCard k univ` for
`0 < k < n`. -/
theorem permutohedronFacetsOfColor_eq_powersetCard {k : ℕ} (hk1 : 0 < k) (hk2 : k < n) :
    permutohedronFacetsOfColor n k = Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
  ext S
  simp only [mem_permutohedronFacetsOfColor_iff, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨h.symm ▸ hk1, h.symm ▸ hk2, h⟩⟩

/-- Exact count of facets of color `k` on $Pe^{n - 1}$: for $0 < k < n$, $\binom{n}{k}$. -/
theorem card_permutohedronFacetsOfColor {k : ℕ} (hk1 : 0 < k) (hk2 : k < n) :
    (permutohedronFacetsOfColor n k).card = Nat.choose n k := by
  rw [permutohedronFacetsOfColor_eq_powersetCard hk1 hk2, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- `permutohedronFacetsOfColor n k` is empty outside the interior color range `0 < k < n`. -/
theorem permutohedronFacetsOfColor_eq_empty_of_not_mem {k : ℕ} (hk : ¬ (0 < k ∧ k < n)) :
    permutohedronFacetsOfColor n k = ∅ := by
  ext S
  simp only [mem_permutohedronFacetsOfColor_iff, Finset.notMem_empty, iff_false]
  rintro ⟨h1, h2, rfl⟩
  exact hk ⟨h1, h2⟩

/-- On $Pe^n$ ($n + 1$ eigenvalues), facets of color $k$ ($1 \le k \le n$) number
$\binom{n + 1}{k}$, strictly exceeding $\binom{n}{k}$. -/
theorem card_permutohedronFacetsOfColor_succ_ne {k : ℕ} (hk1 : 0 < k) (hk2 : k ≤ n) :
    (permutohedronFacetsOfColor (n + 1) k).card = Nat.choose (n + 1) k ∧
    Nat.choose (n + 1) k ≠ Nat.choose n k := by
  refine ⟨card_permutohedronFacetsOfColor hk1 (Nat.lt_succ_of_le hk2), ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1) with ⟨m, rfl⟩
  rw [Nat.choose_succ_succ]
  have : 0 < Nat.choose n m := Nat.choose_pos (by omega)
  omega

/-- Vertex permutations $\sigma \in S_n$ on the facet $S$: sending $\{0, \dots, |S| - 1\}$ onto
$S$. -/
def permutohedronFacetPerms (S : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ (Finset.univ.filter fun i : Fin n ↦ i.1 < S.card).image σ = S

/-- Membership characterization for `permutohedronFacetPerms`. -/
@[simp] theorem mem_permutohedronFacetPerms_iff {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ permutohedronFacetPerms S ↔
      (Finset.univ.filter fun i : Fin n ↦ i.1 < S.card).image σ = S := by
  simp [permutohedronFacetPerms]

private lemma card_filter_lt (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  have himg : (Finset.univ.filter fun i : Fin n ↦ i.1 < k).image Fin.val = Finset.range k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hm, hr⟩ ↦ hr ▸ hm, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- **Supporting hyperplane identity**: every vertex permutation `σ` on facet `S` satisfies
`∑ i < |S|, (Λ ∘ σ) i = ∑ j ∈ S, Λ j`. -/
theorem sum_comp_mem_permutohedronFacetPerms {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ permutohedronFacetPerms S) (Λ : Fin n → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < S.card), (Λ ∘ σ) i = ∑ j ∈ S, Λ j := by
  rw [mem_permutohedronFacetPerms_iff] at hσ
  change ∑ i ∈ _, Λ (σ i) = _
  rw [← Finset.sum_image (f := Λ) (fun _ _ _ _ h ↦ σ.injective h), hσ]

private lemma exists_perm_image_eq_fixing_compl {P S T : Finset (Fin n)}
    (hPT : P ⊆ T) (hST : S ⊆ T) (hcard : P.card = S.card) :
    ∃ τ : Equiv.Perm (Fin n), P.image τ = S ∧ (∀ x, x ∉ T → τ x = x) ∧
      (∀ x, x ∈ T → τ x ∈ T) := by
  have hdiff : (T \ P).card = (T \ S).card := by
    rw [Finset.card_sdiff_of_subset hPT, Finset.card_sdiff_of_subset hST, hcard]
  let e₁ : {j // j ∈ P} ≃ {j // j ∈ S} := Fintype.equivOfCardEq (by simp [hcard])
  let e₂ : {j // j ∈ T \ P} ≃ {j // j ∈ T \ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hdiff])
  let τin : Equiv.Perm {j // j ∈ T} :=
    { toFun := fun x ↦ if hx : x.1 ∈ P then ⟨(e₁ ⟨x.1, hx⟩).1, hST (e₁ ⟨x.1, hx⟩).2⟩
        else ⟨(e₂ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).1,
          (Finset.mem_sdiff.mp (e₂ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).2).1⟩
      invFun := fun y ↦ if hy : y.1 ∈ S then ⟨(e₁.symm ⟨y.1, hy⟩).1, hPT (e₁.symm ⟨y.1, hy⟩).2⟩
        else ⟨(e₂.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).1,
          (Finset.mem_sdiff.mp (e₂.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).2).1⟩
      left_inv := fun x ↦ by
        by_cases hx : x.1 ∈ P
        · simp [hx, (e₁ ⟨x.1, hx⟩).2]
        · simp [hx, (Finset.mem_sdiff.mp (e₂ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).2).2]
      right_inv := fun y ↦ by
        by_cases hy : y.1 ∈ S
        · simp [hy, (e₁.symm ⟨y.1, hy⟩).2]
        · simp [hy, (Finset.mem_sdiff.mp (e₂.symm ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).2).2] }
  let τ : Equiv.Perm (Fin n) := (Equiv.sumCompl (· ∈ T)).symm.trans
    ((Equiv.sumCongr τin (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ T)))
  have hpos : ∀ (x : Fin n) (hx : x ∈ T), τ x = (τin ⟨x, hx⟩).1 := fun x hx ↦ by
    simp [τ, Equiv.sumCompl_symm_apply_of_pos hx]
  refine ⟨τ, Finset.ext fun j ↦ ?_, fun x hx ↦ by simp [τ, Equiv.sumCompl_symm_apply_of_neg hx],
    fun x hx ↦ hpos x hx ▸ (τin ⟨x, hx⟩).2⟩
  simp only [Finset.mem_image]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hpos x (hPT hx) ▸ by simp [τin, hx, (e₁ ⟨x, hx⟩).2],
    fun hj ↦ ⟨(e₁.symm ⟨j, hj⟩).1, (e₁.symm ⟨j, hj⟩).2, ?_⟩⟩
  rw [hpos _ (hPT (e₁.symm ⟨j, hj⟩).2)]
  simp [τin, (e₁.symm ⟨j, hj⟩).2]

/-- **Product structure of a facet**: the vertex permutations on a facet $S$ biject with
$S_{|S|} \times S_{n - |S|}$, hence have cardinality $|S|! \cdot (n - |S|)!$. -/
theorem card_permutohedronFacetPerms (S : Finset (Fin n)) :
    (permutohedronFacetPerms S).card = S.card.factorial * (n - S.card).factorial := by
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < S.card
  have hI : I.card = S.card := card_filter_lt S.card (by simpa using S.card_le_univ)
  let b1 : {i // i ∈ I} ≃ {j // j ∈ S} := Fintype.equivOfCardEq (by simp [hI])
  let b2 : {i // i ∉ I} ≃ {j // j ∉ S} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hI])
  let e : {σ : Equiv.Perm (Fin n) // σ ∈ permutohedronFacetPerms S} ≃
      Equiv.Perm {j // j ∈ S} × Equiv.Perm {j // j ∉ S} :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        have hmem : ∀ i, i ∈ I ↔ σ i ∈ S := fun i ↦ by
          rw [← mem_permutohedronFacetPerms_iff.mp hσ, Finset.mem_image]
          exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨a, ha, heq⟩ ↦ σ.injective heq ▸ ha⟩
        (b1.symm.trans (Equiv.subtypeEquiv σ hmem),
          b2.symm.trans (Equiv.subtypeEquiv σ fun i ↦ not_congr (hmem i)))
      invFun := fun ⟨π₁, π₂⟩ ↦
        let σ : Equiv.Perm (Fin n) := (Equiv.sumCompl (· ∈ I)).symm.trans
          ((Equiv.sumCongr (b1.trans π₁) (b2.trans π₂)).trans (Equiv.sumCompl (· ∈ S)))
        have hpos : ∀ (i : Fin n) (hi : i ∈ I), σ i = (π₁ (b1 ⟨i, hi⟩)).1 := fun i hi ↦ by
          change (Equiv.sumCompl (· ∈ S))
            (Equiv.sumCongr (b1.trans π₁) (b2.trans π₂) ((Equiv.sumCompl (· ∈ I)).symm i)) = _
          rw [Equiv.sumCompl_symm_apply_of_pos hi]
          rfl
        ⟨σ, mem_permutohedronFacetPerms_iff.mpr <| Finset.ext fun j ↦ by
          simp only [Finset.mem_image]
          refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hpos i hi ▸ (π₁ (b1 ⟨i, hi⟩)).2,
            fun hj ↦ ⟨(b1.symm (π₁.symm ⟨j, hj⟩)).1, (b1.symm (π₁.symm ⟨j, hj⟩)).2, ?_⟩⟩
          rw [hpos _ (b1.symm (π₁.symm ⟨j, hj⟩)).2]
          simp⟩
      left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| Equiv.ext fun i ↦ by
        by_cases hi : i ∈ I <;> simp [Equiv.sumCompl_symm_apply_of_pos,
          Equiv.sumCompl_symm_apply_of_neg, hi]
      right_inv := fun ⟨π₁, π₂⟩ ↦ Prod.ext
        (Equiv.ext fun ⟨j, hj⟩ ↦ by simp [Equiv.sumCompl_symm_apply_of_pos (b1.symm ⟨j, hj⟩).2])
        (Equiv.ext fun ⟨j, hj⟩ ↦ by simp [Equiv.sumCompl_symm_apply_of_neg (b2.symm ⟨j, hj⟩).2]) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-- **Ordered-partition face characterization**: a finite family `C` of subsets of `Fin n` shares
a common vertex permutation iff `C` is a chain under `⊆`. -/
theorem exists_mem_permutohedronFacetPerms_iff_isChain {C : Finset (Finset (Fin n))} :
    (∃ σ : Equiv.Perm (Fin n), ∀ S ∈ C, σ ∈ permutohedronFacetPerms S) ↔
      ∀ S₁ ∈ C, ∀ S₂ ∈ C, S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  constructor
  · rintro ⟨σ, hσ⟩ S₁ h1 S₂ h2
    have hm1 := mem_permutohedronFacetPerms_iff.mp (hσ S₁ h1)
    have hm2 := mem_permutohedronFacetPerms_iff.mp (hσ S₂ h2)
    rcases le_total S₁.card S₂.card with hle | hle
    · left
      rw [← hm1, ← hm2]
      exact Finset.image_subset_image fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
    · right
      rw [← hm1, ← hm2]
      exact Finset.image_subset_image fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
  · intro hchain
    induction hC : C.card generalizing C with
    | zero => exact ⟨1, fun S hS ↦ absurd (Finset.card_eq_zero.mp hC ▸ hS) (Finset.notMem_empty _)⟩
    | succ m ih =>
      obtain ⟨S, hSC, hSmin⟩ :=
        Finset.exists_min_image C Finset.card (Finset.card_pos.mp (by omega))
      have hSle : ∀ U ∈ C, S ⊆ U := fun U hU ↦ (hchain S hSC U hU).elim id fun h ↦
        (Finset.eq_of_subset_of_card_le h (hSmin U hU)).symm.subset
      let C' := C.erase S
      obtain ⟨σ₀, hσ₀⟩ := ih (fun A hA B hB ↦
        hchain A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB))
        (by rw [Finset.card_erase_of_mem hSC, hC]; omega)
      let IS : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < S.card
      let P : Finset (Fin n) := IS.image σ₀
      have hPcard : P.card = S.card := by
        rw [Finset.card_image_of_injective _ σ₀.injective]
        exact card_filter_lt S.card (by simpa using S.card_le_univ)
      by_cases hC'e : C'.Nonempty
      · obtain ⟨T, hTC', hTmin⟩ := Finset.exists_min_image C' Finset.card hC'e
        have hST : S ⊆ T := hSle T (Finset.mem_of_mem_erase hTC')
        have hPT : P ⊆ T := by
          rw [← mem_permutohedronFacetPerms_iff.mp (hσ₀ T hTC')]
          exact Finset.image_subset_image fun i hi ↦ by
            simp only [IS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact lt_of_lt_of_le hi (Finset.card_le_card hST)
        obtain ⟨τ, hτP, hτfix, hτin⟩ := exists_perm_image_eq_fixing_compl hPT hST hPcard
        refine ⟨σ₀.trans τ, fun U hU ↦ ?_⟩
        by_cases hUS : U = S
        · rw [hUS, mem_permutohedronFacetPerms_iff]
          change IS.image (τ ∘ σ₀) = S
          rw [← Finset.image_image]
          exact hτP
        · have hUC' : U ∈ C' := Finset.mem_erase.mpr ⟨hUS, hU⟩
          have hTU : T ⊆ U := (hchain T (Finset.mem_of_mem_erase hTC') U hU).elim id fun h ↦
            (Finset.eq_of_subset_of_card_le h (hTmin U hUC')).symm.subset
          rw [mem_permutohedronFacetPerms_iff]
          change (Finset.univ.filter fun i : Fin n ↦ i.1 < U.card).image (τ ∘ σ₀) = U
          rw [← Finset.image_image, mem_permutohedronFacetPerms_iff.mp (hσ₀ U hUC')]
          refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_)
            (by rw [Finset.card_image_of_injective _ τ.injective])
          obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hj
          by_cases hxT : x ∈ T
          · exact hTU (hτin x hxT)
          · rw [hτfix x hxT]
            exact hxU
      · obtain ⟨τ, hτP, _, _⟩ := exists_perm_image_eq_fixing_compl
          (Finset.subset_univ P) (Finset.subset_univ S) hPcard
        refine ⟨σ₀.trans τ, fun U hU ↦ ?_⟩
        have hUS : U = S := by_contra fun hne ↦ hC'e ⟨U, Finset.mem_erase.mpr ⟨hne, hU⟩⟩
        rw [hUS, mem_permutohedronFacetPerms_iff]
        change IS.image (τ ∘ σ₀) = S
        rw [← Finset.image_image]
        exact hτP

/-- **Facet adjacency / intersection theorem**: two facets $S_1, S_2$ of $Pe^{n - 1}$ share a
common vertex iff $S_1 \subseteq S_2$ or $S_2 \subseteq S_1$. -/
theorem inter_permutohedronFacetPerms_nonempty_iff {S₁ S₂ : Finset (Fin n)} :
    (permutohedronFacetPerms S₁ ∩ permutohedronFacetPerms S₂).Nonempty ↔
      S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  have hiff := exists_mem_permutohedronFacetPerms_iff_isChain (C := ({S₁, S₂} : Finset _))
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun hord ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hσ
    exact hiff.mp ⟨σ, fun S hS ↦ by
      rcases Finset.mem_insert.mp hS with rfl | hS'
      · exact h1
      · rwa [Finset.mem_singleton.mp hS']⟩ S₁ (by simp) S₂ (by simp)
  · obtain ⟨σ, hσ⟩ := hiff.mpr fun A hA B hB ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      exacts [Or.inl Finset.Subset.rfl, hord, hord.symm, Or.inl Finset.Subset.rfl]
    exact ⟨σ, Finset.mem_inter.mpr ⟨hσ S₁ (by simp), hσ S₂ (by simp)⟩⟩

end PermutohedronFacets

/-! ### 2. Crossing edges, cut complexity, and special facets for `bumpHessenberg` -/

section SpecialFacets

variable {n : ℕ}

/-- Active strictly upper-triangular edges `(a, b) ∈ hessenbergEdges h` crossing cut `c`
(`a < c ≤ b`). -/
def hessenbergCrossingEdges (h : Fin n → Fin n) (c : ℕ) : Finset (Fin n × Fin n) :=
  (hessenbergEdges h).filter fun p ↦ p.1.1 < c ∧ c ≤ p.2.1

/-- Active edges of `h` strictly inside the upper-left `c × c` block (`a < b < c`). -/
def hessenbergBlockEdgesLeft (h : Fin n → Fin n) (c : ℕ) : Finset (Fin n × Fin n) :=
  (hessenbergEdges h).filter fun p ↦ p.2.1 < c

/-- Active edges of `h` strictly inside the lower-right `(n - c) × (n - c)` block (`c ≤ a < b`). -/
def hessenbergBlockEdgesRight (h : Fin n → Fin n) (c : ℕ) : Finset (Fin n × Fin n) :=
  (hessenbergEdges h).filter fun p ↦ c ≤ p.1.1

/-- Membership characterization for `hessenbergCrossingEdges`. -/
theorem mem_hessenbergCrossingEdges_iff {h : Fin n → Fin n} {c : ℕ} {p : Fin n × Fin n} :
    p ∈ hessenbergCrossingEdges h c ↔
      p.1 < p.2 ∧ p.2 ≤ h p.1 ∧ p.1.1 < c ∧ c ≤ p.2.1 := by
  simp [hessenbergCrossingEdges, and_assoc]

/-- Exact edge-count partition across any block cut `c`. -/
theorem card_block_edges_add_crossing (h : Fin n → Fin n) (c : ℕ) :
    (hessenbergBlockEdgesLeft h c).card + (hessenbergBlockEdgesRight h c).card +
      (hessenbergCrossingEdges h c).card = hessenbergDim h := by
  have hdLR : Disjoint (hessenbergBlockEdgesLeft h c) (hessenbergBlockEdgesRight h c) :=
    Finset.disjoint_left.mpr fun p hL hR ↦ by
      simp only [hessenbergBlockEdgesLeft, hessenbergBlockEdgesRight, Finset.mem_filter,
        mem_hessenbergEdges_iff] at hL hR
      have : p.1.1 < p.2.1 := hL.1.1
      omega
  have hdC : Disjoint (hessenbergBlockEdgesLeft h c ∪ hessenbergBlockEdgesRight h c)
      (hessenbergCrossingEdges h c) :=
    Finset.disjoint_left.mpr fun p hLR hC ↦ by
      simp only [Finset.mem_union, hessenbergBlockEdgesLeft, hessenbergBlockEdgesRight,
        hessenbergCrossingEdges, Finset.mem_filter] at hLR hC
      rcases hLR with hL | hR <;> omega
  have hunion : hessenbergBlockEdgesLeft h c ∪ hessenbergBlockEdgesRight h c ∪
      hessenbergCrossingEdges h c = hessenbergEdges h := by
    ext p
    simp only [Finset.mem_union, hessenbergBlockEdgesLeft, hessenbergBlockEdgesRight,
      hessenbergCrossingEdges, Finset.mem_filter, mem_hessenbergEdges_iff]
    refine ⟨fun h ↦ by rcases h with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩ <;> exact h1, fun h1 ↦ ?_⟩
    by_cases hb : p.2.1 < c
    · exact Or.inl (Or.inl ⟨h1, hb⟩)
    · by_cases ha : c ≤ p.1.1
      · exact Or.inl (Or.inr ⟨h1, ha⟩)
      · exact Or.inr ⟨h1, by omega, by omega⟩
  rw [← card_hessenbergEdges_eq_hessenbergDim, ← hunion, Finset.card_union_of_disjoint hdC,
    Finset.card_union_of_disjoint hdLR]

/-- Cut facet complexity of `h` at block cut `c`: `(#left + #right) - (n - 2)`. -/
def hessenbergCutComplexity (h : Fin n → Fin n) (c : ℕ) : ℤ :=
  ((hessenbergBlockEdgesLeft h c).card + (hessenbergBlockEdgesRight h c).card : ℤ) -
    ((n : ℤ) - 2)

/-- Exact identity relating cut complexity, ambient complexity, and crossing edge count. -/
theorem hessenbergCutComplexity_eq (h : Fin n → Fin n) (c : ℕ) :
    hessenbergCutComplexity h c =
      hessenbergComplexity h + 1 - (hessenbergCrossingEdges h c).card := by
  have := card_block_edges_add_crossing h c
  rw [hessenbergCutComplexity, hessenbergComplexity_def]
  omega

/-- For `tridiagonalHessenberg n` and any interior cut `0 < c < n`, the unique crossing edge is
`(c - 1, c)`. -/
theorem card_hessenbergCrossingEdges_tridiagonalHessenberg {c : ℕ} (hc1 : 0 < c) (hc2 : c < n) :
    (hessenbergCrossingEdges (tridiagonalHessenberg n) c).card = 1 := by
  have heq : hessenbergCrossingEdges (tridiagonalHessenberg n) c =
      {(⟨c - 1, by omega⟩, ⟨c, hc2⟩)} := by
    ext ⟨a, b⟩
    simp only [mem_hessenbergCrossingEdges_iff, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    refine ⟨fun ⟨hab, hle, ha, hb⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦
      ⟨Fin.lt_def.mpr (by omega), by change b.1 ≤ min (a.1 + 1) (n - 1); omega,
        by omega, by omega⟩⟩
    have h1 : b.1 ≤ min (a.1 + 1) (n - 1) := hle
    have h2 : a.1 < b.1 := hab
    omega
  rw [heq, Finset.card_singleton]

private lemma bumpHessenberg_crossing_bound {i₀ : Fin n} (hi₀ : i₀.1 + 2 < n) {a b : Fin n}
    (hle : b ≤ bumpHessenberg i₀ a) :
    (a = i₀ ∧ b.1 ≤ i₀.1 + 2) ∨ (a ≠ i₀ ∧ b.1 ≤ min (a.1 + 1) (n - 1)) := by
  by_cases ha : a = i₀
  · left
    refine ⟨ha, ?_⟩
    have : b.1 ≤ (bumpHessenberg i₀ i₀).1 := ha ▸ hle
    rwa [bumpHessenberg_apply_self hi₀] at this
  · right
    refine ⟨ha, ?_⟩
    have : b.1 ≤ (bumpHessenberg i₀ a).1 := hle
    rwa [bumpHessenberg_apply_ne ha] at this

private lemma bumpHessenberg_mem_self {i₀ : Fin n} (hi₀ : i₀.1 + 2 < n) {a b : Fin n}
    (ha : a.1 = i₀.1) (hb : b.1 ≤ i₀.1 + 2) : b ≤ bumpHessenberg i₀ a := by
  rw [Fin.ext ha]
  change b.1 ≤ (bumpHessenberg i₀ i₀).1
  rw [bumpHessenberg_apply_self hi₀]
  exact hb

private lemma bumpHessenberg_mem_ne {i₀ : Fin n} {a b : Fin n} (hne : a.1 ≠ i₀.1)
    (hb : b.1 ≤ min (a.1 + 1) (n - 1)) : b ≤ bumpHessenberg i₀ a := by
  change b.1 ≤ (bumpHessenberg i₀ a).1
  rw [bumpHessenberg_apply_ne (fun h ↦ hne (congrArg Fin.val h))]
  exact hb

/-- Exact crossing-edge count for `bumpHessenberg i₀`: `2` at `c = i₀ + 1` or `c = i₀ + 2`,
and `1` at every other interior cut `0 < c < n`. -/
theorem card_hessenbergCrossingEdges_bumpHessenberg {i₀ : Fin n} (hi₀ : i₀.1 + 2 < n) {c : ℕ}
    (hc1 : 0 < c) (hc2 : c < n) :
    (hessenbergCrossingEdges (bumpHessenberg i₀) c).card =
      if c = i₀.1 + 1 ∨ c = i₀.1 + 2 then 2 else 1 := by
  by_cases h1 : c = i₀.1 + 1
  · have hset : hessenbergCrossingEdges (bumpHessenberg i₀) c =
        {(i₀, ⟨i₀.1 + 1, by omega⟩), (i₀, ⟨i₀.1 + 2, hi₀⟩)} := by
      ext ⟨a, b⟩
      simp only [mem_hessenbergCrossingEdges_iff, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Fin.ext_iff]
      refine ⟨fun ⟨_, hle, _, _⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases bumpHessenberg_crossing_bound hi₀ hle with ⟨rfl, _⟩ | ⟨hne, _⟩
        · exact (by omega : b.1 = a.1 + 1 ∨ b.1 = a.1 + 2).imp (⟨rfl, ·⟩) (⟨rfl, ·⟩)
        · have : a.1 ≠ i₀.1 := fun h ↦ hne (Fin.ext h)
          omega
      · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact ⟨Fin.lt_def.mpr (by omega),
          bumpHessenberg_mem_self hi₀ ha (by omega), by omega, by omega⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inl h1) hn), hset, Finset.card_pair]
    intro h
    have := congrArg (fun p : Fin n × Fin n ↦ p.2.1) h
    dsimp at this
    omega
  · by_cases h2 : c = i₀.1 + 2
    · have hset : hessenbergCrossingEdges (bumpHessenberg i₀) c =
          {(i₀, ⟨i₀.1 + 2, hi₀⟩), (⟨i₀.1 + 1, by omega⟩, ⟨i₀.1 + 2, hi₀⟩)} := by
        ext ⟨a, b⟩
        simp only [mem_hessenbergCrossingEdges_iff, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, Fin.ext_iff]
        refine ⟨fun ⟨_, hle, _, _⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases bumpHessenberg_crossing_bound hi₀ hle with ⟨rfl, _⟩ | ⟨_, _⟩
          exacts [Or.inl ⟨rfl, by omega⟩, Or.inr ⟨by omega, by omega⟩]
        · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨Fin.lt_def.mpr (by omega), bumpHessenberg_mem_self hi₀ ha (by omega),
              by omega, by omega⟩
          · exact ⟨Fin.lt_def.mpr (by omega), bumpHessenberg_mem_ne (by omega) (by omega),
              by omega, by omega⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inr h2) hn), hset, Finset.card_pair]
      intro h
      have := congrArg (fun p : Fin n × Fin n ↦ p.1.1) h
      dsimp at this
      omega
    · have hset : hessenbergCrossingEdges (bumpHessenberg i₀) c =
          {(⟨c - 1, by omega⟩, ⟨c, hc2⟩)} := by
        ext ⟨a, b⟩
        simp only [mem_hessenbergCrossingEdges_iff, Finset.mem_singleton, Prod.mk.injEq,
          Fin.ext_iff]
        refine ⟨fun ⟨_, hle, _, _⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦
          ⟨Fin.lt_def.mpr (by omega), bumpHessenberg_mem_ne (by omega) (by omega),
            by omega, by omega⟩⟩
        rcases bumpHessenberg_crossing_bound hi₀ hle with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_or.mpr ⟨h1, h2⟩)), hset,
        Finset.card_singleton]

/-- Characterization of crossing-edge count `1` for `bumpHessenberg i₀`. -/
theorem card_hessenbergCrossingEdges_bumpHessenberg_eq_one_iff {i₀ : Fin n} (hi₀ : i₀.1 + 2 < n)
    {c : ℕ} (hc1 : 0 < c) (hc2 : c < n) :
    (hessenbergCrossingEdges (bumpHessenberg i₀) c).card = 1 ↔
      c ≠ i₀.1 + 1 ∧ c ≠ i₀.1 + 2 := by
  rw [card_hessenbergCrossingEdges_bumpHessenberg hi₀ hc1 hc2]
  split_ifs with h
  · constructor
    · intro h2
      omega
    · rintro ⟨hne1, hne2⟩
      exact absurd h (not_or.mpr ⟨hne1, hne2⟩)
  · simp [not_or.mp h]

/-- A facet color `c` (`0 < c < n`) is **special** for `h` if `0 < hessenbergCutComplexity h c`. -/
@[expose] def IsSpecialColor (h : Fin n → Fin n) (c : ℕ) : Prop :=
  0 < c ∧ c < n ∧ 0 < hessenbergCutComplexity h c

/-- Decidability of `IsSpecialColor`. -/
instance instDecidableIsSpecialColor (h : Fin n → Fin n) (c : ℕ) :
    Decidable (IsSpecialColor h c) :=
  decidable_of_iff (0 < c ∧ c < n ∧ 0 < hessenbergCutComplexity h c) Iff.rfl

/-- **Special facet color theorem**: for `h = bumpHessenberg i₀` (`i₀ + 2 < n`), color `c` is
special iff `0 < c < n` and `c ≠ i₀ + 1 ∧ c ≠ i₀ + 2`. -/
theorem isSpecialColor_bumpHessenberg_iff {i₀ : Fin n} (hi₀ : i₀.1 + 2 < n) (c : ℕ) :
    IsSpecialColor (bumpHessenberg i₀) c ↔ 0 < c ∧ c < n ∧ c ≠ i₀.1 + 1 ∧ c ≠ i₀.1 + 2 := by
  simp only [IsSpecialColor, hessenbergCutComplexity_eq, hessenbergComplexity_def,
    hessenbergDim_bumpHessenberg hi₀]
  refine ⟨fun ⟨hc1, hc2, hpos⟩ ↦ ⟨hc1, hc2, ?_⟩, fun ⟨hc1, hc2, hne1, hne2⟩ ↦ ⟨hc1, hc2, ?_⟩⟩
  · rw [card_hessenbergCrossingEdges_bumpHessenberg hi₀ hc1 hc2] at hpos
    split_ifs at hpos with h <;> [omega; exact not_or.mp h]
  · rw [card_hessenbergCrossingEdges_bumpHessenberg hi₀ hc1 hc2,
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_or.mpr ⟨hne1, hne2⟩))]
    omega

/-- Block-complexity dichotomy for `bumpHessenberg i₀`: cut complexity is `1` at special colors
and `0` at the two excluded colors `i₀ + 1` and `i₀ + 2`. -/
theorem hessenbergCutComplexity_bumpHessenberg {i₀ : Fin n} (hi₀ : i₀.1 + 2 < n) {c : ℕ}
    (hc1 : 0 < c) (hc2 : c < n) :
    hessenbergCutComplexity (bumpHessenberg i₀) c =
      if c = i₀.1 + 1 ∨ c = i₀.1 + 2 then 0 else 1 := by
  rw [hessenbergCutComplexity_eq, hessenbergComplexity_def, hessenbergDim_bumpHessenberg hi₀,
    card_hessenbergCrossingEdges_bumpHessenberg hi₀ hc1 hc2]
  split_ifs <;> omega

/-- The finite set of special facets of $Pe^{n - 1}$ associated to `h : Fin n → Fin n`. -/
def specialFacets (h : Fin n → Fin n) : Finset (Finset (Fin n)) :=
  (permutohedronFacets n).filter fun S ↦ IsSpecialColor h S.card

/-- Membership characterization for `specialFacets`. -/
theorem mem_specialFacets_iff {h : Fin n → Fin n} {S : Finset (Fin n)} :
    S ∈ specialFacets h ↔ 0 < S.card ∧ S.card < n ∧ 0 < hessenbergCutComplexity h S.card := by
  rw [specialFacets, Finset.mem_filter, mem_permutohedronFacets_iff, IsSpecialColor]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

end SpecialFacets

/-! ### 3. Low-dimensional special-facet incidence graphs (`n = 4` and `n = 5`) -/

section LowDimGraphs

variable {n : ℕ}

private lemma specialFacets_bumpHessenberg_eq_pair {i₀ : Fin n} (hi₀ : i₀.1 + 2 < n)
    {c₁ c₂ : ℕ} (hc : ∀ c, (0 < c ∧ c < n ∧ c ≠ i₀.1 + 1 ∧ c ≠ i₀.1 + 2) ↔ c = c₁ ∨ c = c₂) :
    specialFacets (bumpHessenberg i₀) =
      permutohedronFacetsOfColor n c₁ ∪ permutohedronFacetsOfColor n c₂ := by
  ext S
  simp only [mem_specialFacets_iff, Finset.mem_union, mem_permutohedronFacetsOfColor_iff]
  have hsp := isSpecialColor_bumpHessenberg_iff hi₀ S.card
  simp only [IsSpecialColor] at hsp
  have hcm : (0 < S.card ∧ S.card < n ∧ 0 < hessenbergCutComplexity (bumpHessenberg i₀) S.card) ↔
      S.card = c₁ ∨ S.card = c₂ := hsp.trans (hc S.card)
  rw [hcm]
  constructor
  · rintro (h | h) <;> [exact Or.inl ⟨by rw [h]; exact ((hc c₁).mpr (Or.inl rfl)).1,
        by rw [h]; exact ((hc c₁).mpr (Or.inl rfl)).2.1, h⟩;
      exact Or.inr ⟨by rw [h]; exact ((hc c₂).mpr (Or.inr rfl)).1,
        by rw [h]; exact ((hc c₂).mpr (Or.inr rfl)).2.1, h⟩]
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> [exact Or.inl h; exact Or.inr h]

private lemma card_facets_5 (k : ℕ) (hk1 : 0 < k) (hk2 : k < 5) :
    (permutohedronFacetsOfColor 5 k).card = Nat.choose 5 k :=
  card_permutohedronFacetsOfColor hk1 hk2

private lemma disjoint_facets_5 {c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) :
    Disjoint (permutohedronFacetsOfColor 5 c₁) (permutohedronFacetsOfColor 5 c₂) :=
  Finset.disjoint_left.mpr fun S h1 h2 ↦ by
    simp only [mem_permutohedronFacetsOfColor_iff] at h1 h2
    omega

/-- **$n = 4$ complexity-1 cases**: `bumpHessenberg 0` (`(2, 2, 3, 3)`) has `4` pairwise
non-nested special facets of color `3`; `bumpHessenberg 1` (`(1, 3, 3, 3)`) has `4` special facets
of color `1`. -/
theorem specialFacets_bumpHessenberg_four :
    specialFacets (bumpHessenberg (0 : Fin 4)) = permutohedronFacetsOfColor 4 3 ∧
    (specialFacets (bumpHessenberg (0 : Fin 4))).card = 4 ∧
    (∀ S₁ ∈ specialFacets (bumpHessenberg (0 : Fin 4)),
      ∀ S₂ ∈ specialFacets (bumpHessenberg (0 : Fin 4)), S₁ ≠ S₂ → ¬ (S₁ ⊂ S₂ ∨ S₂ ⊂ S₁)) ∧
    specialFacets (bumpHessenberg (1 : Fin 4)) = permutohedronFacetsOfColor 4 1 ∧
    (specialFacets (bumpHessenberg (1 : Fin 4))).card = 4 := by
  have h0 : specialFacets (bumpHessenberg (0 : Fin 4)) = permutohedronFacetsOfColor 4 3 := by
    have heq := specialFacets_bumpHessenberg_eq_pair (i₀ := (0 : Fin 4)) (by decide)
      (c₁ := 3) (c₂ := 3) (fun c ↦ by simp; omega)
    simpa only [Finset.union_idempotent] using heq
  have h1 : specialFacets (bumpHessenberg (1 : Fin 4)) = permutohedronFacetsOfColor 4 1 := by
    have heq := specialFacets_bumpHessenberg_eq_pair (i₀ := (1 : Fin 4)) (by decide)
      (c₁ := 1) (c₂ := 1) (fun c ↦ by simp; omega)
    simpa only [Finset.union_idempotent] using heq
  refine ⟨h0, by rw [h0, card_permutohedronFacetsOfColor (by decide) (by decide)]; decide, ?_,
    h1, by rw [h1, card_permutohedronFacetsOfColor (by decide) (by decide)]; decide⟩
  intro S₁ hS₁ S₂ hS₂ _ hnest
  rw [h0, mem_permutohedronFacetsOfColor_iff] at hS₁ hS₂
  rcases hnest with h | h <;> have := Finset.card_lt_card h <;> omega

/-- **$n = 5$, `bumpHessenberg 0` (`(2, 2, 3, 4, 4)`), complete graph $K_5$**:
`5` color-`4` facets (`V = 5`), `10` color-`3` facets (`E = 10`, total `15`); every color-`3`
facet lies inside `2` color-`4` facets; every color-`4` facet contains `4` color-`3` facets;
distinct color-`4` facets meet in a unique color-`3` facet (`χ = -5`, `b_1 = 6`). -/
theorem specialFacets_bumpHessenberg_five_zero :
    specialFacets (bumpHessenberg (0 : Fin 5)) =
      permutohedronFacetsOfColor 5 3 ∪ permutohedronFacetsOfColor 5 4 ∧
    (permutohedronFacetsOfColor 5 4).card = 5 ∧
    (permutohedronFacetsOfColor 5 3).card = 10 ∧
    (specialFacets (bumpHessenberg (0 : Fin 5))).card = 15 ∧
    (∀ T ∈ permutohedronFacetsOfColor 5 3,
      ((permutohedronFacetsOfColor 5 4).filter (T ⊂ ·)).card = 2) ∧
    (∀ S ∈ permutohedronFacetsOfColor 5 4,
      ((permutohedronFacetsOfColor 5 3).filter (· ⊂ S)).card = 4) ∧
    (∀ S₁ ∈ permutohedronFacetsOfColor 5 4, ∀ S₂ ∈ permutohedronFacetsOfColor 5 4, S₁ ≠ S₂ →
      S₁ ∩ S₂ ∈ permutohedronFacetsOfColor 5 3 ∧ S₁ ∩ S₂ ⊂ S₁ ∧ S₁ ∩ S₂ ⊂ S₂) := by
  have hunion := specialFacets_bumpHessenberg_eq_pair (i₀ := (0 : Fin 5)) (by decide)
    (c₁ := 3) (c₂ := 4) (fun c ↦ by simp; omega)
  have hc4 : (permutohedronFacetsOfColor 5 4).card = 5 := by
    rw [card_facets_5 4 (by decide) (by decide)]; decide
  have hc3 : (permutohedronFacetsOfColor 5 3).card = 10 := by
    rw [card_facets_5 3 (by decide) (by decide)]; decide
  refine ⟨hunion, hc4, hc3,
    by rw [hunion, Finset.card_union_of_disjoint (disjoint_facets_5 (by decide)), hc3, hc4],
    ?_, ?_, ?_⟩
  · intro T hT
    have hT3 : T.card = 3 := (mem_permutohedronFacetsOfColor_iff.mp hT).2.2
    have himg : Tᶜ.image (fun x ↦ insert x T) =
        (permutohedronFacetsOfColor 5 4).filter (T ⊂ ·) := by
      ext S
      simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_filter,
        mem_permutohedronFacetsOfColor_iff]
      refine ⟨fun ⟨x, hxT, hS⟩ ↦ hS ▸ ?_, fun ⟨⟨_, _, hS4⟩, hTS⟩ ↦ ?_⟩
      · have hc : (insert x T).card = 4 := by rw [Finset.card_insert_of_notMem hxT, hT3]
        exact ⟨⟨by omega, by omega, hc⟩, Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_insert x T, fun heq ↦ hxT (heq ▸ Finset.mem_insert_self x T)⟩⟩
      · obtain ⟨x, hxS, hxT⟩ := Finset.exists_of_ssubset hTS
        exact ⟨x, hxT, Finset.eq_of_subset_of_card_le (Finset.insert_subset hxS hTS.subset)
          (by rw [Finset.card_insert_of_notMem hxT, hT3, hS4])⟩
    rw [← himg, Finset.card_image_of_injOn, Finset.card_compl, Fintype.card_fin, hT3]
    intro x hx y _ heq
    change insert x T = insert y T at heq
    have hm : x ∈ insert y T := by rw [← heq]; exact Finset.mem_insert_self x T
    exact (Finset.mem_insert.mp hm).resolve_right (Finset.mem_compl.mp hx)
  · intro S hS
    have hS4 : S.card = 4 := (mem_permutohedronFacetsOfColor_iff.mp hS).2.2
    have himg : S.image (fun x ↦ S.erase x) = (permutohedronFacetsOfColor 5 3).filter (· ⊂ S) := by
      ext T
      simp only [Finset.mem_image, Finset.mem_filter, mem_permutohedronFacetsOfColor_iff]
      refine ⟨fun ⟨x, hxS, hT⟩ ↦ hT ▸ ?_, fun ⟨⟨_, _, hT3⟩, hTS⟩ ↦ ?_⟩
      · have hc : (S.erase x).card = 3 := by rw [Finset.card_erase_of_mem hxS, hS4]
        exact ⟨⟨by omega, by omega, hc⟩, Finset.erase_ssubset hxS⟩
      · obtain ⟨x, hxS, hxT⟩ := Finset.exists_of_ssubset hTS
        refine ⟨x, hxS, (Finset.eq_of_subset_of_card_le
          (fun a ha ↦ Finset.mem_erase.mpr
            ⟨fun hax ↦ hxT (by simpa [hax] using ha), hTS.subset ha⟩)
          (by rw [Finset.card_erase_of_mem hxS, hS4, hT3])).symm⟩
    rw [← himg, Finset.card_image_of_injOn, hS4]
    intro x hx y _ heq
    by_contra hne
    change S.erase x = S.erase y at heq
    have hm : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hne, hx⟩
    rw [← heq] at hm
    exact Finset.notMem_erase x S hm
  · intro S₁ h1 S₂ h2 hne
    have hc1 : S₁.card = 4 := (mem_permutohedronFacetsOfColor_iff.mp h1).2.2
    have hc2 : S₂.card = 4 := (mem_permutohedronFacetsOfColor_iff.mp h2).2.2
    have hu_le : (S₁ ∪ S₂).card ≤ 5 := by simpa using (S₁ ∪ S₂).card_le_univ
    have hu_gt : 4 < (S₁ ∪ S₂).card := lt_of_le_of_ne
      (hc1 ▸ Finset.card_le_card Finset.subset_union_left) fun heq ↦ hne <| by
        have h1eq : S₁ = S₁ ∪ S₂ := Finset.eq_of_subset_of_card_le
          Finset.subset_union_left (by omega)
        exact (Finset.eq_of_subset_of_card_le
          (h1eq ▸ Finset.subset_union_right) (by omega)).symm
    have hci : (S₁ ∩ S₂).card = 3 := by have := Finset.card_union_add_card_inter S₁ S₂; omega
    exact ⟨mem_permutohedronFacetsOfColor_iff.mpr ⟨by omega, by omega, hci⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
        fun h ↦ by have := congrArg Finset.card h; omega⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
        fun h ↦ by have := congrArg Finset.card h; omega⟩⟩

/-- For $n = 5$ and `bumpHessenberg 1` (`(1, 3, 3, 4, 4)`), the special-facet incidence graph is
the almost-complete bipartite graph $\tilde{K}_{5,5}$: there are `5` facets of color `1` and `5`
facets of color `4` (`10` total), and inclusion adjacency `{i} ⊂ univ.erase j ↔ i ≠ j` gives `20`
edges (`χ = -10`, `b_1 = 11`). -/
theorem specialFacets_bumpHessenberg_five_one :
    specialFacets (bumpHessenberg (1 : Fin 5)) =
      permutohedronFacetsOfColor 5 1 ∪ permutohedronFacetsOfColor 5 4 ∧
    (permutohedronFacetsOfColor 5 1).card = 5 ∧
    (permutohedronFacetsOfColor 5 4).card = 5 ∧
    (specialFacets (bumpHessenberg (1 : Fin 5))).card = 10 ∧
    (∀ i j : Fin 5, ({i} : Finset (Fin 5)) ⊂ Finset.univ.erase j ↔ i ≠ j) ∧
    (((permutohedronFacetsOfColor 5 1) ×ˢ (permutohedronFacetsOfColor 5 4)).filter
      fun p ↦ p.1 ⊂ p.2).card = 20 := by
  have hunion := specialFacets_bumpHessenberg_eq_pair (i₀ := (1 : Fin 5)) (by decide)
    (c₁ := 1) (c₂ := 4) (fun c ↦ by simp; omega)
  have hc1 : (permutohedronFacetsOfColor 5 1).card = 5 := by
    rw [card_facets_5 1 (by decide) (by decide)]; decide
  have hc4 : (permutohedronFacetsOfColor 5 4).card = 5 := by
    rw [card_facets_5 4 (by decide) (by decide)]; decide
  have hadj : ∀ i j : Fin 5, ({i} : Finset (Fin 5)) ⊂ Finset.univ.erase j ↔ i ≠ j := fun i j ↦
    ⟨fun h ↦ (Finset.mem_erase.mp (h.subset (Finset.mem_singleton_self i))).1,
     fun hij ↦ Finset.ssubset_iff_subset_ne.mpr
       ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
        fun heq ↦ by
          have := congrArg Finset.card heq
          rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin] at this
          omega⟩⟩
  refine ⟨hunion, hc1, hc4,
    by rw [hunion, Finset.card_union_of_disjoint (disjoint_facets_5 (by decide)), hc1, hc4],
    hadj, ?_⟩
  let f : Fin 5 × Fin 5 → Finset (Fin 5) × Finset (Fin 5) :=
    fun p ↦ ({p.1}, Finset.univ.erase p.2)
  have hfinj : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    refine Prod.ext (Finset.singleton_injective (congrArg Prod.fst h)) (by_contra fun hne ↦ ?_)
    have h2 : (Finset.univ.erase b : Finset (Fin 5)) = Finset.univ.erase d := congrArg Prod.snd h
    exact (Finset.notMem_erase b _) (h2 ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)
  have himg : (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 ≠ p.2).image f =
      ((permutohedronFacetsOfColor 5 1) ×ˢ (permutohedronFacetsOfColor 5 4)).filter
        fun p ↦ p.1 ⊂ p.2 := by
    ext ⟨S₁, S₂⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, mem_permutohedronFacetsOfColor_iff]
    refine ⟨fun ⟨⟨i, j⟩, hij, heq⟩ ↦ ?_, fun ⟨⟨⟨_, _, h1⟩, ⟨_, _, h4⟩⟩, hsub⟩ ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hc : (Finset.univ.erase j : Finset (Fin 5)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      exact ⟨⟨⟨by simp, by simp, Finset.card_singleton i⟩,
        ⟨by rw [hc]; omega, by rw [hc]; omega, hc⟩⟩, (hadj i j).mpr hij⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      have hcc : S₂ᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, h4]
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcc
      have hS₂ : S₂ = Finset.univ.erase j := Finset.ext fun x ↦ by
        have hxc : x ∉ S₂ ↔ x = j := by
          simpa [Finset.mem_compl, Finset.mem_singleton] using congrArg (x ∈ ·) hj
        rw [Finset.mem_erase]
        simp only [Finset.mem_univ, and_true]
        tauto
      subst hS₂
      exact ⟨(i, j), (hadj i j).mp hsub, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hfinj]
  decide

/-- Connectedness of $\tilde{K}_{5,5}$: every pair of vertices in `Fin 5 ⊕ Fin 5` is joined by a
path of length `≤ 3` in the bipartite non-equality adjacency relation. -/
theorem almostCompleteBipartite_five_connected :
    let adj : (Fin 5 ⊕ Fin 5) → (Fin 5 ⊕ Fin 5) → Prop := fun u v ↦
      match u, v with
      | Sum.inl i, Sum.inr j => i ≠ j
      | Sum.inr j, Sum.inl i => i ≠ j
      | _, _ => False
    ∀ u v : Fin 5 ⊕ Fin 5, u = v ∨ adj u v ∨ (∃ w, adj u w ∧ adj w v) ∨
      (∃ w₁ w₂, adj u w₁ ∧ adj w₁ w₂ ∧ adj w₂ v) := by
  intro adj u v
  rcases u with i | i <;> rcases v with j | j
  · by_cases hij : i = j
    · exact Or.inl (by rw [hij])
    · obtain ⟨k, hk⟩ : ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
      exact Or.inr (Or.inr (Or.inl ⟨Sum.inr k, hk.1.symm, hk.2.symm⟩))
  · by_cases hij : i = j
    · subst hij
      obtain ⟨k, m, h⟩ : ∃ k m : Fin 5, i ≠ k ∧ m ≠ k ∧ m ≠ i := by fin_cases i <;> decide
      exact Or.inr (Or.inr (Or.inr ⟨Sum.inr k, Sum.inl m, h.1, h.2.1, h.2.2⟩))
    · exact Or.inr (Or.inl hij)
  · by_cases hij : j = i
    · subst hij
      obtain ⟨k, m, h⟩ : ∃ k m : Fin 5, k ≠ j ∧ k ≠ m ∧ j ≠ m := by fin_cases j <;> decide
      exact Or.inr (Or.inr (Or.inr ⟨Sum.inl k, Sum.inr m, h.1, h.2.1, h.2.2⟩))
    · exact Or.inr (Or.inl hij)
  · by_cases hij : i = j
    · exact Or.inl (by rw [hij])
    · obtain ⟨k, hk⟩ : ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
      exact Or.inr (Or.inr (Or.inl ⟨Sum.inl k, hk.1, hk.2⟩))

/-- **$n = 5$, `bumpHessenberg 2` (`(1, 2, 4, 4, 4)`), dual complete graph $K_5$**:
the `15` special facets are the `5` facets of color `1` and the `10` facets of color `2`. -/
theorem specialFacets_bumpHessenberg_five_two :
    specialFacets (bumpHessenberg (2 : Fin 5)) =
      permutohedronFacetsOfColor 5 1 ∪ permutohedronFacetsOfColor 5 2 ∧
    (permutohedronFacetsOfColor 5 1).card = 5 ∧
    (permutohedronFacetsOfColor 5 2).card = 10 ∧
    (specialFacets (bumpHessenberg (2 : Fin 5))).card = 15 := by
  have hunion := specialFacets_bumpHessenberg_eq_pair (i₀ := (2 : Fin 5)) (by decide)
    (c₁ := 1) (c₂ := 2) (fun c ↦ by simp; omega)
  have hc1 : (permutohedronFacetsOfColor 5 1).card = 5 := by
    rw [card_facets_5 1 (by decide) (by decide)]; decide
  have hc2 : (permutohedronFacetsOfColor 5 2).card = 10 := by
    rw [card_facets_5 2 (by decide) (by decide)]; decide
  exact ⟨hunion, hc1, hc2,
    by rw [hunion, Finset.card_union_of_disjoint (disjoint_facets_5 (by decide)), hc1, hc2]⟩

end LowDimGraphs

end PaperLib.Combinatorics.Polytope
