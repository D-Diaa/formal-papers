module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleContainer
public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference
public import PaperLib.Combinatorics.HypergraphRegularity.SparseRegularityKlr
public import Mathlib.Order.Filter.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.SparseTriangleCounting
import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Regularity Inheritance, Transference, and Separation Witnesses

This module develops structural inheritance and transference theorems for sparse graph regularity
together with non-degenerate finite separation witnesses in `namespace PaperLib.SimpleGraph`:

1. **Sparse regularity slicing and upper-uniformity inheritance**: dense-subset density transfer
   (`abs_sparseDensity_sub_le_of_isSparseRegular`, `sparseDensity_sub_le_of_isSparseRegular`), the
   slicing lemma (`IsSparseRegular.subset`), subgraph/parameter monotonicity and induced
   upper-uniformity (`IsUpperUniform.mono`, `IsUpperUniform.mono_graph`, `IsUpperUniform.induce`),
   partwise internal edge bounds (`card_edgeFinset_filter_subset_le_of_isUpperUniform`), and sparse
   regularity edge-cleaning (`sparse_regularity_edge_cleaning`).
2. **Sparse triangle counting, sparse triangle removal, relative Mantel transference, and sparse
   witnesses**: deterministic subgraph triangle lower bounds from `IsKlrGoodOutcome`
   (`card_cliqueFinset_three_ge_of_isKlrGoodOutcome`), canonical `Ω(p^3 n^3)` probabilistic KŁR
   subgraph triangle counting (`probabilistic_klr_triangle_count`), sparse triangle removal in
   upper-uniform KŁR host graphs (`sparse_triangle_removal`), balanced supersaturation of
   `triangleHypergraph` (`isBalancedSupersaturated_triangleHypergraph`), relative Mantel
   transference (`relativeMantelProb`, `relativeMantelProb_def`,
   `relativeMantelProb_eq_largeIsStrongIndepProb`, `relativeMantelProb_nonneg`,
   `relativeMantelProb_le`, `tendsto_relativeMantelProb`), and non-degenerate finite witnesses
   separating `IsSparseRegular` from `IsUpperUniform` and demonstrating subgraph inheritance and
   its non-reversal (`exists_isSparseRegular_not_isUpperUniform`,
   `exists_isUpperUniform_not_isSparseRegular`, `exists_subgraph_isUpperUniform_not_reverse`).
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Section 1: Sparse Regularity Inheritance, Slicing, and Edge-Cleaning -/

section SparseInheritance

variable {V : Type*}

private lemma isSparseRegular_eps_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {ε p : ℝ}
    {X Y : Finset V} (h : G.IsSparseRegular ε p X Y) : 0 ≤ ε := by
  by_contra hlt
  push Not at hlt
  have h1 := (isSparseRegular_iff.mp h) ∅ (empty_subset X) ∅ (empty_subset Y)
    (by simp [mul_nonpos_of_nonpos_of_nonneg hlt.le (Nat.cast_nonneg #X)])
    (by simp [mul_nonpos_of_nonpos_of_nonneg hlt.le (Nat.cast_nonneg #Y)])
  linarith [abs_nonneg (G.sparseDensity p ∅ ∅ - G.sparseDensity p X Y)]

/-- On subsets `X' ⊆ X` and `Y' ⊆ Y` of relative size at least `a ≥ ε`, an `(ε, p)`-sparse-regular
pair `(X, Y)` transfers its normalized sparse density within `ε`. -/
theorem abs_sparseDensity_sub_le_of_isSparseRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε p a : ℝ} {X Y X' Y' : Finset V} (h : G.IsSparseRegular ε p X Y) (hX' : X' ⊆ X)
    (hY' : Y' ⊆ Y) (hεa : ε ≤ a) (haX : a * (#X : ℝ) ≤ (#X' : ℝ))
    (haY : a * (#Y : ℝ) ≤ (#Y' : ℝ)) :
    |G.sparseDensity p X' Y' - G.sparseDensity p X Y| ≤ ε :=
  (isSparseRegular_iff.mp h) X' hX' Y' hY'
    ((mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg _)).trans haX)
    ((mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg _)).trans haY)

/-- Lower bound on `G.sparseDensity p X' Y'` for dense subsets `X' ⊆ X`, `Y' ⊆ Y` of an
`(ε, p)`-sparse-regular pair `(X, Y)`. -/
theorem sparseDensity_sub_le_of_isSparseRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε p a : ℝ} {X Y X' Y' : Finset V} (h : G.IsSparseRegular ε p X Y) (hX' : X' ⊆ X)
    (hY' : Y' ⊆ Y) (hεa : ε ≤ a) (haX : a * (#X : ℝ) ≤ (#X' : ℝ))
    (haY : a * (#Y : ℝ) ≤ (#Y' : ℝ)) :
    G.sparseDensity p X Y - ε ≤ G.sparseDensity p X' Y' := by
  have habs := abs_sub_le_iff.mp (abs_sparseDensity_sub_le_of_isSparseRegular h hX' hY' hεa haX haY)
  linarith [habs.2]

/-- **Sparse regularity slicing lemma**: passing to subsets `X' ⊆ X` and `Y' ⊆ Y` of relative size
at least `a > 0` (`ε ≤ a`) preserves sparse regularity with tolerance `2 * ε / a`. -/
theorem IsSparseRegular.subset {G : SimpleGraph V} [DecidableRel G.Adj] {ε p a : ℝ}
    {X Y X' Y' : Finset V} (h : G.IsSparseRegular ε p X Y) (hX' : X' ⊆ X) (hY' : Y' ⊆ Y)
    (ha : 0 < a) (hεa : ε ≤ a) (haX : a * (#X : ℝ) ≤ (#X' : ℝ))
    (haY : a * (#Y : ℝ) ≤ (#Y' : ℝ)) :
    G.IsSparseRegular (2 * ε / a) p X' Y' := by
  have hε0 : 0 ≤ ε := isSparseRegular_eps_nonneg h
  rw [isSparseRegular_iff]
  intro X'' hX'' Y'' hY'' hcX hcY
  by_cases hne : X.Nonempty ∧ Y.Nonempty
  · have ha1 : a ≤ 1 := by
      have hcardX : (#X' : ℝ) ≤ (#X : ℝ) := Nat.cast_le.mpr (card_le_card hX')
      have hposX : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hne.1.card_pos
      nlinarith
    have hX'step : |G.sparseDensity p X' Y' - G.sparseDensity p X Y| ≤ ε :=
      abs_sparseDensity_sub_le_of_isSparseRegular h hX' hY' hεa haX haY
    have hcX'' : ε * (#X : ℝ) ≤ (#X'' : ℝ) := by
      have hmul : (2 * ε / a) * (a * (#X : ℝ)) ≤ (2 * ε / a) * (#X' : ℝ) :=
        mul_le_mul_of_nonneg_left haX (by positivity)
      have hdiv : (2 * ε / a) * (a * (#X : ℝ)) = 2 * ε * (#X : ℝ) := by
        field_simp [ha.ne']
      linarith [mul_nonneg hε0 (Nat.cast_nonneg (α := ℝ) #X)]
    have hcY'' : ε * (#Y : ℝ) ≤ (#Y'' : ℝ) := by
      have hmul : (2 * ε / a) * (a * (#Y : ℝ)) ≤ (2 * ε / a) * (#Y' : ℝ) :=
        mul_le_mul_of_nonneg_left haY (by positivity)
      have hdiv : (2 * ε / a) * (a * (#Y : ℝ)) = 2 * ε * (#Y : ℝ) := by
        field_simp [ha.ne']
      linarith [mul_nonneg hε0 (Nat.cast_nonneg (α := ℝ) #Y)]
    have hX''step : |G.sparseDensity p X'' Y'' - G.sparseDensity p X Y| ≤ ε :=
      (isSparseRegular_iff.mp h) X'' (hX''.trans hX') Y'' (hY''.trans hY') hcX'' hcY''
    have htri : |G.sparseDensity p X'' Y'' - G.sparseDensity p X' Y'| ≤ 2 * ε := by
      rw [← sub_add_sub_cancel (G.sparseDensity p X'' Y'') (G.sparseDensity p X Y)
        (G.sparseDensity p X' Y')]
      exact (abs_add_le _ _).trans (by rw [abs_sub_comm (G.sparseDensity p X Y)]; linarith)
    have h2ε : 2 * ε ≤ 2 * ε / a := (le_div_iff₀ ha).mpr (by nlinarith)
    exact htri.trans h2ε
  · rw [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hne
    rcases hne with rfl | rfl
    · have hX'e : X' = ∅ := subset_empty.mp hX'
      subst hX'e
      have hX''e : X'' = ∅ := subset_empty.mp hX''
      subst hX''e
      rw [G.sparseDensity_empty_left, G.sparseDensity_empty_left, sub_self, abs_zero]
      positivity
    · have hY'e : Y' = ∅ := subset_empty.mp hY'
      subst hY'e
      have hY''e : Y'' = ∅ := subset_empty.mp hY''
      subst hY''e
      rw [G.sparseDensity_empty_right, G.sparseDensity_empty_right, sub_self, abs_zero]
      positivity

/-- Parameter monotonicity for `SimpleGraph.IsUpperUniform`: increasing `η` or `b` preserves
`(η, b, p)`-upper-uniformity whenever `0 ≤ p`. -/
theorem IsUpperUniform.mono [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {η₁ η₂ b₁ b₂ p : ℝ} (h : G.IsUpperUniform η₁ b₁ p) (hη : η₁ ≤ η₂) (hb : b₁ ≤ b₂)
    (hp : 0 ≤ p) : G.IsUpperUniform η₂ b₂ p := by
  rw [isUpperUniform_iff]
  intro U W hd hU hW
  have h1 := (isUpperUniform_iff.mp h) U W hd
    ((mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)).trans hU)
    ((mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)).trans hW)
  exact h1.trans (mul_le_mul_of_nonneg_right hb hp)

/-- Subgraph monotonicity for `SimpleGraph.IsUpperUniform`: deleting edges (`H ≤ G`) preserves
`(η, b, p)`-upper-uniformity. -/
theorem IsUpperUniform.mono_graph [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hHG : H ≤ G) {η b p : ℝ} (hG : G.IsUpperUniform η b p) :
    H.IsUpperUniform η b p := by
  rw [isUpperUniform_iff]
  intro U W hd hU hW
  have hinter : H.interedges U W ⊆ G.interedges U W := fun ⟨u, v⟩ huv ↦ by
    rcases H.mem_interedges_iff.mp huv with ⟨hu, hv, hadj⟩
    exact G.mem_interedges_iff.mpr ⟨hu, hv, hHG hadj⟩
  have hdens : (H.edgeDensity U W : ℝ) ≤ (G.edgeDensity U W : ℝ) := by
    rw [Rat.cast_le, edgeDensity_def, edgeDensity_def]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hinter) (by positivity)
  exact hdens.trans ((isUpperUniform_iff.mp hG) U W hd hU hW)

/-- Induced-subgraph inheritance for `SimpleGraph.IsUpperUniform`: restricting an
`(η, b, p)`-upper-uniform graph `G` to a vertex subset `S` of size at least `c * |V|` (`c > 0`,
`0 ≤ η`) produces an `(η / c, b, p)`-upper-uniform induced graph on `↥S`. -/
theorem IsUpperUniform.induce [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {η b p c : ℝ} (hG : G.IsUpperUniform η b p) (hη : 0 ≤ η) (hc : 0 < c) {S : Finset V}
    (hS : c * (Fintype.card V : ℝ) ≤ (#S : ℝ)) :
    (G.induce (S : Set V)).IsUpperUniform (η / c) b p := by
  classical
  rw [isUpperUniform_iff]
  intro U W hd hU hW
  let ι : ↥(S : Set V) ↪ V := Function.Embedding.subtype _
  have hS' : c * (Fintype.card V : ℝ) ≤ (Fintype.card ↥(S : Set V) : ℝ) := by
    have hcard : Fintype.card ↥(S : Set V) = #S := by rw [Fintype.card_subtype]; simp
    rw [hcard]
    exact hS
  have hU_map : η * (Fintype.card V : ℝ) ≤ (#(U.map ι) : ℝ) := by
    rw [card_map]
    calc η * (Fintype.card V : ℝ)
        = (η / c) * (c * (Fintype.card V : ℝ)) := by field_simp [hc.ne']
      _ ≤ (η / c) * (Fintype.card ↥(S : Set V) : ℝ) :=
          mul_le_mul_of_nonneg_left hS' (div_nonneg hη hc.le)
      _ ≤ (#U : ℝ) := hU
  have hW_map : η * (Fintype.card V : ℝ) ≤ (#(W.map ι) : ℝ) := by
    rw [card_map]
    calc η * (Fintype.card V : ℝ)
        = (η / c) * (c * (Fintype.card V : ℝ)) := by field_simp [hc.ne']
      _ ≤ (η / c) * (Fintype.card ↥(S : Set V) : ℝ) :=
          mul_le_mul_of_nonneg_left hS' (div_nonneg hη hc.le)
      _ ≤ (#W : ℝ) := hW
  have hdens_eq :
      ((G.induce (S : Set V)).edgeDensity U W : ℝ) = (G.edgeDensity (U.map ι) (W.map ι) : ℝ) := by
    have hinter :
        #((G.induce (S : Set V)).interedges U W) = #(G.interedges (U.map ι) (W.map ι)) := by
      refine card_bij (fun x _ ↦ (x.1.1, x.2.1)) (fun x hx ↦ ?_) ?_ (fun ⟨u, v⟩ huv ↦ ?_)
      · rcases (G.induce (S : Set V)).mem_interedges_iff.mp hx with ⟨hu, hv, hadj⟩
        exact G.mem_interedges_iff.mpr ⟨mem_map.mpr ⟨x.1, hu, rfl⟩, mem_map.mpr ⟨x.2, hv, rfl⟩,
          hadj⟩
      · intro x _ y _ hxy
        ext <;> simp only [Prod.mk.injEq] at hxy ⊢ <;> [exact hxy.1; exact hxy.2]
      · rcases G.mem_interedges_iff.mp huv with ⟨hu, hv, hadj⟩
        rcases mem_map.mp hu with ⟨u', hu', rfl⟩
        rcases mem_map.mp hv with ⟨v', hv', rfl⟩
        exact ⟨⟨u', v'⟩, (G.induce (S : Set V)).mem_interedges_iff.mpr ⟨hu', hv', hadj⟩, rfl⟩
    rw [edgeDensity_def, edgeDensity_def, hinter, card_map, card_map]
  rw [hdens_eq]
  exact (isUpperUniform_iff.mp hG) (U.map ι) (W.map ι) ((Finset.disjoint_map ι).mpr hd)
    hU_map hW_map

private lemma choose_mul_mul_sub_eq_mul_mul_choose {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) :
    n.choose k * k * (n - k) = n * (n - 1) * (n - 2).choose (k - 1) := by
  have h1 : n.choose k * k = n * (n - 1).choose (k - 1) := by
    simpa [Nat.choose_one_right] using Nat.choose_mul (n := n) (k := k) (s := 1) hk1
  have h2 : (n - 1).choose (n - k) * (n - k) = (n - 1) * (n - 2).choose (n - k - 1) := by
    have hm : (n - 1) - 1 = n - 2 := by omega
    simpa [Nat.choose_one_right, hm] using
      Nat.choose_mul (n := n - 1) (k := n - k) (s := 1) (by omega)
  have hs1 : (n - 1).choose (n - k) = (n - 1).choose (k - 1) := by
    have hk_eq : (n - 1) - (k - 1) = n - k := by omega
    rw [← hk_eq, Nat.choose_symm (by omega)]
  have hs2 : (n - 2).choose (n - k - 1) = (n - 2).choose (k - 1) := by
    have hk_eq : (n - 2) - (k - 1) = n - k - 1 := by omega
    rw [← hk_eq, Nat.choose_symm (by omega)]
  rw [hs1, hs2] at h2
  nlinarith

/-- **Partwise edge bound from upper-uniformity**: in an `(η, b, p)`-upper-uniform graph
(`0 ≤ η`), any subset `U : Finset V` with `2 * η * |V| + 1 ≤ #U` spans at most
`(b * p / 2) * #U * (#U - 1)` internal edges. -/
theorem card_edgeFinset_filter_subset_le_of_isUpperUniform [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {η b p : ℝ} (hG : G.IsUpperUniform η b p)
    (hη : 0 ≤ η) {U : Finset V}
    (hU : 2 * η * (Fintype.card V : ℝ) + 1 ≤ (#U : ℝ)) :
    2 * (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ U) : ℝ) ≤
      b * p * (#U : ℝ) * ((#U : ℝ) - 1) := by
  set E_U := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ U
  by_cases hU1 : #U ≤ 1
  · have hE0 : E_U = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have hed := (mem_filter.mp he).1
      have hsub := (mem_filter.mp he).2
      rcases e with ⟨u, v⟩
      have huv : u ≠ v := G.ne_of_adj ((mem_edgeFinset.mp hed) :)
      have hcard2 : #({u, v} : Finset V) = 2 := card_pair huv
      have hle := card_le_card hsub
      rw [Sym2.toFinset_mk_eq] at hle
      omega
    have hU_eq : #U = 1 := by
      have : (1 : ℝ) ≤ (#U : ℝ) := by
        linarith [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
      have : 1 ≤ #U := by exact_mod_cast this
      omega
    simp [E_U, hE0, hU_eq]
  push Not at hU1
  set k := #U / 2
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ #U - 1 := by omega
  have hηk : η * (Fintype.card V : ℝ) ≤ (k : ℝ) := by
    have hk_ge : ((#U : ℝ) - 1) / 2 ≤ (k : ℝ) := by
      have : #U - 1 ≤ 2 * k := by omega
      have hreal : ((#U - 1 : ℕ) : ℝ) ≤ (2 * k : ℕ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hreal
      linarith
    linarith
  have hη_comp : η * (Fintype.card V : ℝ) ≤ ((#U - k : ℕ) : ℝ) := by
    have : k ≤ #U - k := by omega
    exact hηk.trans (by exact_mod_cast this)
  have hcut_each : ∀ A ∈ U.powersetCard k,
      (#(G.interedges A (U \ A)) : ℝ) ≤ b * p * (k : ℝ) * ((#U - k : ℕ) : ℝ) := fun A hA ↦ by
    have hAU := (mem_powersetCard.mp hA).1
    have hAk := (mem_powersetCard.mp hA).2
    have hcomp_card : #(U \ A) = #U - k := by rw [card_sdiff_of_subset hAU, hAk]
    have hdens := (isUpperUniform_iff.mp hG) A (U \ A) disjoint_sdiff_self_right
      (by rw [hAk]; exact hηk) (by rw [hcomp_card]; exact hη_comp)
    rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_natCast, hAk, hcomp_card] at hdens
    have hpos : (0 : ℝ) < (k : ℝ) * ((#U - k : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr (by omega))
    exact ((div_le_iff₀ hpos).mp hdens).trans_eq (by ring)
  have hsum_upper :
      ∑ A ∈ U.powersetCard k, (#(G.interedges A (U \ A)) : ℝ) ≤
        (#(U.powersetCard k) : ℝ) * (b * p * (k : ℝ) * ((#U - k : ℕ) : ℝ)) := by
    calc ∑ A ∈ U.powersetCard k, (#(G.interedges A (U \ A)) : ℝ)
        ≤ ∑ _A ∈ U.powersetCard k, (b * p * (k : ℝ) * ((#U - k : ℕ) : ℝ)) :=
          sum_le_sum hcut_each
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  let P_pair : Finset (Finset V × Sym2 V) :=
    (U.powersetCard k ×ˢ E_U).filter fun ⟨A, e⟩ ↦
      ∃ u ∈ A, ∃ v ∈ U \ A, s(u, v) = e
  have hP_left : #P_pair = ∑ A ∈ U.powersetCard k, #(G.interedges A (U \ A)) := by
    rw [show P_pair = (U.powersetCard k).biUnion fun A ↦
        (G.interedges A (U \ A)).image fun ⟨u, v⟩ ↦ (A, s(u, v)) by
      ext ⟨A, e⟩
      simp only [P_pair, mem_filter, mem_product, mem_biUnion, mem_image, mem_powersetCard,
        G.mem_interedges_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hA, he⟩, u, hu, v, hv, rfl⟩
        have hadj : G.Adj u v := mem_edgeFinset.mp (mem_filter.mp he).1
        exact ⟨A, hA, (u, v), ⟨hu, hv, hadj⟩, rfl, rfl⟩
      · rintro ⟨A', hA', ⟨u, v⟩, ⟨hu, hv, hadj⟩, rfl, rfl⟩
        have hAU := hA'.1
        refine ⟨⟨hA', mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, fun w hw ↦ ?_⟩⟩,
          u, hu, v, hv, rfl⟩
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl
        · exact hAU hu
        · exact (mem_sdiff.mp hv).1
    , card_biUnion]
    · refine sum_congr rfl fun A hA ↦ card_image_of_injOn fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq ↦ ?_
      simp only [Prod.mk.injEq, Sym2.eq_iff] at hEq
      have hdisj : Disjoint A (U \ A) := disjoint_sdiff_self_right
      rcases G.mem_interedges_iff.mp h₁ with ⟨hu₁, hv₁, _⟩
      rcases G.mem_interedges_iff.mp h₂ with ⟨hu₂, hv₂, _⟩
      rcases hEq.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hu₂ (Finset.disjoint_right.mp hdisj hv₁)
    · intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases mem_image.mp hx₂ with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
  have hP_right : #P_pair = 2 * ((#U - 2).choose (k - 1)) * #E_U := by
    have hmap : P_pair = E_U.biUnion fun e ↦
        (U.powersetCard k |>.filter fun A ↦ ∃ u ∈ A, ∃ v ∈ U \ A, s(u, v) = e).image
          fun A ↦ (A, e) := by
      ext ⟨A, e⟩
      simp only [P_pair, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hA, he⟩, u, hu, v, hv, hsuv⟩
        exact ⟨e, he, A, ⟨hA, u, hu, v, hv, hsuv⟩, rfl, rfl⟩
      · rintro ⟨e', he', A', ⟨hA', u, hu, v, hv, hsuv⟩, rfl, rfl⟩
        exact ⟨⟨hA', he'⟩, u, hu, v, hv, hsuv⟩
    rw [hmap, card_biUnion]
    · have heach : ∀ e ∈ E_U,
          #((U.powersetCard k |>.filter fun A ↦ ∃ u ∈ A, ∃ v ∈ U \ A, s(u, v) = e).image
            fun A ↦ (A, e)) = 2 * (#U - 2).choose (k - 1) := fun e he ↦ by
        rw [card_image_of_injOn fun _ _ _ _ h ↦ congrArg Prod.fst h]
        rcases e with ⟨u, v⟩
        have hadj : G.Adj u v := mem_edgeFinset.mp (mem_filter.mp he).1
        have huv : u ≠ v := G.ne_of_adj hadj
        have hsub := (mem_filter.mp he).2
        have huU : u ∈ U := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
        have hvU : v ∈ U := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))
        have hsplit : (U.powersetCard k |>.filter fun A ↦ ∃ a ∈ A, ∃ b ∈ U \ A, s(a, b) = s(u, v)) =
            ((U \ {u, v}).powersetCard (k - 1)).image (insert u) ∪
              ((U \ {u, v}).powersetCard (k - 1)).image (insert v) := by
          ext A
          simp only [mem_filter, mem_powersetCard, mem_union, mem_image, Sym2.eq_iff]
          constructor
          · rintro ⟨⟨hAU, hAk⟩, a, haA, b, hbUA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · refine Or.inl ⟨A.erase a, ⟨subset_sdiff.mpr ⟨(erase_subset a A).trans hAU, ?_⟩,
                by rw [card_erase_of_mem haA, hAk]⟩, insert_erase haA⟩
              rw [disjoint_right]
              intro x hx hm
              rcases mem_insert.mp hx with rfl | hx'
              · exact notMem_erase _ _ hm
              · rw [mem_singleton.mp hx'] at hm
                exact (mem_sdiff.mp hbUA).2 (erase_subset _ _ hm)
            · refine Or.inr ⟨A.erase a, ⟨subset_sdiff.mpr ⟨(erase_subset a A).trans hAU, ?_⟩,
                by rw [card_erase_of_mem haA, hAk]⟩, insert_erase haA⟩
              rw [disjoint_right]
              intro x hx hm
              rcases mem_insert.mp hx with rfl | hx'
              · exact (mem_sdiff.mp hbUA).2 (erase_subset _ _ hm)
              · rw [mem_singleton.mp hx'] at hm
                exact notMem_erase _ _ hm
          · rintro (⟨B, ⟨hBU, hBk⟩, rfl⟩ | ⟨B, ⟨hBU, hBk⟩, rfl⟩)
            · have hsub' := subset_sdiff.mp hBU
              have huB : u ∉ B := fun h ↦ Finset.disjoint_right.mp hsub'.2 (mem_insert_self u {v}) h
              have hvB : v ∉ B := fun h ↦ Finset.disjoint_right.mp hsub'.2 (by simp) h
              refine ⟨⟨insert_subset_iff.mpr ⟨huU, hsub'.1⟩,
                by rw [card_insert_of_notMem huB, hBk]; omega⟩,
                u, mem_insert_self u B, v, mem_sdiff.mpr ⟨hvU, fun h ↦ by
                  rcases mem_insert.mp h with hvu | hvB'
                  · exact huv hvu.symm
                  · exact hvB hvB'⟩, Or.inl ⟨rfl, rfl⟩⟩
            · have hsub' := subset_sdiff.mp hBU
              have huB : u ∉ B := fun h ↦ Finset.disjoint_right.mp hsub'.2 (mem_insert_self u {v}) h
              have hvB : v ∉ B := fun h ↦ Finset.disjoint_right.mp hsub'.2 (by simp) h
              refine ⟨⟨insert_subset_iff.mpr ⟨hvU, hsub'.1⟩,
                by rw [card_insert_of_notMem hvB, hBk]; omega⟩,
                v, mem_insert_self v B, u, mem_sdiff.mpr ⟨huU, fun h ↦ by
                  rcases mem_insert.mp h with huv' | huB'
                  · exact huv huv'
                  · exact huB huB'⟩, Or.inr ⟨rfl, rfl⟩⟩
        have hdisj_img : Disjoint (((U \ {u, v}).powersetCard (k - 1)).image (insert u))
            (((U \ {u, v}).powersetCard (k - 1)).image (insert v)) := by
          rw [Finset.disjoint_left]
          intro A hA₁ hA₂
          rcases mem_image.mp hA₁ with ⟨B₁, hB₁, rfl⟩
          rcases mem_image.mp hA₂ with ⟨B₂, hB₂, hEq⟩
          have hu_mem : u ∈ insert v B₂ := hEq ▸ mem_insert_self u B₁
          rcases mem_insert.mp hu_mem with huv' | huB₂
          · exact huv huv'
          · exact (mem_sdiff.mp ((mem_powersetCard.mp hB₂).1 huB₂)).2 (mem_insert_self u {v})
        have hc_sub : #(U \ {u, v}) = #U - 2 := by
          rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨huU, singleton_subset_iff.mpr hvU⟩),
            card_pair huv]
        rw [hsplit, card_union_of_disjoint hdisj_img, card_image_of_injOn, card_image_of_injOn,
          card_powersetCard, hc_sub, two_mul]
        · intro B₁ hB₁ B₂ hB₂ hEq
          have hv₁ : v ∉ B₁ := fun h ↦ (mem_sdiff.mp ((mem_powersetCard.mp hB₁).1 h)).2 (by simp)
          have hv₂ : v ∉ B₂ := fun h ↦ (mem_sdiff.mp ((mem_powersetCard.mp hB₂).1 h)).2 (by simp)
          exact insert_erase_invOn.2.injOn hv₁ hv₂ hEq
        · intro B₁ hB₁ B₂ hB₂ hEq
          have hu₁ : u ∉ B₁ := fun h ↦ (mem_sdiff.mp ((mem_powersetCard.mp hB₁).1 h)).2 (by simp)
          have hu₂ : u ∉ B₂ := fun h ↦ (mem_sdiff.mp ((mem_powersetCard.mp hB₂).1 h)).2 (by simp)
          exact insert_erase_invOn.2.injOn hu₁ hu₂ hEq
      rw [sum_congr rfl heach, sum_const, smul_eq_mul, mul_comm]
    · intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases mem_image.mp hx₂ with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.snd hEq).symm
  have hcast_eq : (2 * ((#U - 2).choose (k - 1)) : ℝ) * (#E_U : ℝ) ≤
      ((#U).choose k : ℝ) * (b * p * (k : ℝ) * ((#U - k : ℕ) : ℝ)) := by
    have hnat : 2 * ((#U - 2).choose (k - 1)) * #E_U =
        ∑ A ∈ U.powersetCard k, #(G.interedges A (U \ A)) := by rw [← hP_right, hP_left]
    have hreal : (2 * ((#U - 2).choose (k - 1)) : ℝ) * (#E_U : ℝ) =
        ∑ A ∈ U.powersetCard k, (#(G.interedges A (U \ A)) : ℝ) := by
      exact_mod_cast hnat
    rw [hreal]
    exact hsum_upper.trans_eq (by rw [card_powersetCard])
  have hchoose_pos : (0 : ℝ) < ((#U - 2).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ #U - 2)
  have hcomb_real : ((#U).choose k : ℝ) * (k : ℝ) * ((#U - k : ℕ) : ℝ) =
      (#U : ℝ) * ((#U : ℝ) - 1) * ((#U - 2).choose (k - 1) : ℝ) := by
    have hcomb := choose_mul_mul_sub_eq_mul_mul_choose (by omega : 2 ≤ #U) hk1 hkn
    have hcast : ((#U).choose k : ℝ) * (k : ℝ) * ((#U - k : ℕ) : ℝ) =
        (#U : ℝ) * ((#U - 1 : ℕ) : ℝ) * ((#U - 2).choose (k - 1) : ℝ) := by exact_mod_cast hcomb
    rw [Nat.cast_sub (by omega : 1 ≤ #U), Nat.cast_one] at hcast
    exact hcast
  have hbound_mul : (2 * (#E_U : ℝ)) * ((#U - 2).choose (k - 1) : ℝ) ≤
      (b * p * (#U : ℝ) * ((#U : ℝ) - 1)) * ((#U - 2).choose (k - 1) : ℝ) := by
    calc (2 * (#E_U : ℝ)) * ((#U - 2).choose (k - 1) : ℝ)
        = (2 * ((#U - 2).choose (k - 1)) : ℝ) * (#E_U : ℝ) := by ring
      _ ≤ ((#U).choose k : ℝ) * (b * p * (k : ℝ) * ((#U - k : ℕ) : ℝ)) := hcast_eq
      _ = b * p * (((#U).choose k : ℝ) * (k : ℝ) * ((#U - k : ℕ) : ℝ)) := by ring
      _ = b * p * ((#U : ℝ) * ((#U : ℝ) - 1) * ((#U - 2).choose (k - 1) : ℝ)) := by rw [hcomb_real]
      _ = (b * p * (#U : ℝ) * ((#U : ℝ) - 1)) * ((#U - 2).choose (k - 1) : ℝ) := by ring
  exact le_of_mul_le_mul_right hbound_mul hchoose_pos

private lemma two_mul_card_le_sum_interedges_of_subset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hEG : E ⊆ G.edgeFinset) (P : Finpartition (univ : Finset V))
    (hcross : ∀ e ∈ E, ∀ U ∈ P.parts, ¬ e.toFinset ⊆ U)
    {bad : Finset V → Finset V → Prop} [DecidableRel bad]
    (hbad : ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ∈ E → P.part u ≠ P.part v →
      bad (P.part u) (P.part v)) :
    2 * (#E : ℝ) ≤
      ∑ U ∈ P.parts, ∑ W ∈ P.parts,
        if U ≠ W ∧ bad U W then (#(G.interedges U W) : ℝ) else 0 := by
  classical
  let S : Finset (V × V) :=
    P.parts.biUnion fun U ↦ P.parts.biUnion fun W ↦
      if U ≠ W ∧ bad U W then G.interedges U W else ∅
  have hcardS : #S = ∑ U ∈ P.parts, ∑ W ∈ P.parts,
      if U ≠ W ∧ bad U W then #(G.interedges U W) else 0 := by
    rw [card_biUnion]
    · refine sum_congr rfl fun U _ ↦ ?_
      rw [card_biUnion]
      · refine sum_congr rfl fun W _ ↦ by split_ifs <;> simp
      · intro W₁ hW₁ W₂ hW₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro ⟨u, v⟩ h₁ h₂
        split_ifs at h₁
        · split_ifs at h₂
          · exact Finset.disjoint_left.mp (P.disjoint hW₁ hW₂ hne)
              (G.mem_interedges_iff.mp h₁).2.1 (G.mem_interedges_iff.mp h₂).2.1
          · simp at h₂
        · simp at h₁
    · intro U₁ hU₁ U₂ hU₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨u, v⟩ h₁ h₂
      rcases mem_biUnion.mp h₁ with ⟨W₁, _, hw₁⟩
      rcases mem_biUnion.mp h₂ with ⟨W₂, _, hw₂⟩
      split_ifs at hw₁
      · split_ifs at hw₂
        · exact Finset.disjoint_left.mp (P.disjoint hU₁ hU₂ hne)
            (G.mem_interedges_iff.mp hw₁).1 (G.mem_interedges_iff.mp hw₂).1
        · simp at hw₂
      · simp at hw₁
  have h2E : 2 * #E ≤ #S := by
    have hcard_prod : #(E ×ˢ ({true, false} : Finset Bool)) = 2 * #E := by
      rw [card_product, show #({true, false} : Finset Bool) = 2 by decide, mul_comm]
    rw [← hcard_prod]
    refine card_le_card_of_injOn
        (fun x ↦ match x.2 with | true => x.1.out | false => x.1.out.swap) ?_ ?_
    · rintro ⟨e, b⟩ hx
      rcases mem_product.mp hx with ⟨he, _⟩
      have heG : e ∈ G.edgeFinset := hEG he
      rcases hpair : e.out with ⟨u, v⟩
      have hsuv : s(u, v) = e := by
        have : s(e.out.1, e.out.2) = e := Quot.out_eq e
        rwa [hpair] at this
      have hadj : G.Adj u v := mem_edgeFinset.mp (hsuv.symm ▸ heG)
      have hne_part : P.part u ≠ P.part v := fun hEq ↦ by
        refine hcross e he (P.part u) (P.part_mem.mpr (mem_univ u)) fun w hw ↦ ?_
        rw [← hsuv, Sym2.mem_toFinset] at hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact P.mem_part (mem_univ _)
        · rw [hEq]; exact P.mem_part (mem_univ _)
      have hbad_uv : bad (P.part u) (P.part v) := hbad hadj (hsuv ▸ he) hne_part
      have hbad_vu : bad (P.part v) (P.part u) :=
        hbad hadj.symm (by rw [Sym2.eq_swap, hsuv]; exact he) hne_part.symm
      cases b <;> dsimp only <;> rw [hpair]
      · refine mem_biUnion.mpr ⟨P.part v, P.part_mem.mpr (mem_univ _),
          mem_biUnion.mpr ⟨P.part u, P.part_mem.mpr (mem_univ _), ?_⟩⟩
        rw [ite_eq_left ⟨hne_part.symm, hbad_vu⟩]
        exact G.mem_interedges_iff.mpr ⟨P.mem_part (mem_univ _), P.mem_part (mem_univ _),
          hadj.symm⟩
      · refine mem_biUnion.mpr ⟨P.part u, P.part_mem.mpr (mem_univ _),
          mem_biUnion.mpr ⟨P.part v, P.part_mem.mpr (mem_univ _), ?_⟩⟩
        rw [ite_eq_left ⟨hne_part, hbad_uv⟩]
        exact G.mem_interedges_iff.mpr ⟨P.mem_part (mem_univ _), P.mem_part (mem_univ _), hadj⟩
    · rintro ⟨e₁, b₁⟩ hx₁ ⟨e₂, b₂⟩ hx₂ hEq
      rcases mem_product.mp hx₁ with ⟨he₁, _⟩
      rcases mem_product.mp hx₂ with ⟨he₂, _⟩
      have hadj₁ : ¬ e₁.IsDiag := G.not_isDiag_of_mem_edgeFinset (hEG he₁)
      have hmk_out : ∀ e : Sym2 V, s(e.out.1, e.out.2) = e := fun e ↦ Quot.out_eq e
      have he_eq : e₁ = e₂ := by
        have hmk : s((match b₁ with | true => e₁.out | false => e₁.out.swap).1,
            (match b₁ with | true => e₁.out | false => e₁.out.swap).2) =
            s((match b₂ with | true => e₂.out | false => e₂.out.swap).1,
            (match b₂ with | true => e₂.out | false => e₂.out.swap).2) :=
          congrArg (fun p ↦ s(p.1, p.2)) hEq
        cases b₁ <;> cases b₂ <;> dsimp only at hmk
        · simp only [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap, hmk_out] at hmk
          exact hmk
        · simp only [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap, hmk_out] at hmk
          exact hmk
        · simp only [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap, hmk_out] at hmk
          exact hmk
        · simp only [hmk_out] at hmk
          exact hmk
      subst he_eq
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hsw : e₁.out.1 = e₁.out.2 := by
          have := congrArg Prod.fst hEq
          simpa using this.symm
        exact hadj₁ (by rw [← hmk_out e₁, Sym2.mk_isDiag_iff]; exact hsw)
      · exfalso
        have hsw : e₁.out.1 = e₁.out.2 := by
          have := congrArg Prod.fst hEq
          simpa using this
        exact hadj₁ (by rw [← hmk_out e₁, Sym2.mk_isDiag_iff]; exact hsw)
      · rfl
  have hreal : (2 * #E : ℝ) ≤ (#S : ℝ) := by exact_mod_cast h2E
  simpa [hcardS] using hreal

/-- **Sparse regularity edge-cleaning**: given tolerances `ε > 0`, `ε' > 0`, density threshold
`d ≥ 0`, upper-uniformity factor `b ≥ 1`, and `t₀ ≥ 1`, there exist `η > 0` and `T₁ ≥ t₀` such that
every `(η, b, p)`-upper-uniform graph `G` on `|V| ≥ T₁` vertices (`0 < p ≤ 1`) admits an
equipartition `P` with `t₀ ≤ #P.parts ≤ T₁` and a spanning subgraph `G' ≤ G` deleting at most
`(d / 2 + ε) * p * |V| ^ 2` edges, having no edges inside parts of `P`, and such that every part
pair `(U, W)` bridged by an edge of `G'` is `(ε', p)`-sparse-regular in `G'` with
`d ≤ G'.sparseDensity p U W`. -/
theorem sparse_regularity_edge_cleaning.{u} {ε ε' b d : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hb : 1 ≤ b) (hd : 0 ≤ d) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) :
    ∃ η : ℝ, 0 < η ∧ ∃ T₁ : ℕ, t₀ ≤ T₁ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {p : ℝ}, 0 < p → p ≤ 1 → T₁ ≤ Fintype.card V → G.IsUpperUniform η b p →
        ∃ P : Finpartition (univ : Finset V), ∃ G' ≤ G,
          P.IsEquipartition ∧ t₀ ≤ #P.parts ∧ #P.parts ≤ T₁ ∧
          (∀ [DecidableRel G'.Adj],
            (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ (d / 2 + ε) * p * (Fintype.card V : ℝ) ^ 2) ∧
          (∀ U ∈ P.parts, ∀ u ∈ U, ∀ v ∈ U, ¬ G'.Adj u v) ∧
          (∀ U ∈ P.parts, ∀ W ∈ P.parts, U ≠ W → (∃ u ∈ U, ∃ v ∈ W, G'.Adj u v) →
            ∀ [DecidableRel G'.Adj], G'.IsSparseRegular ε' p U W ∧ d ≤ G'.sparseDensity p U W) := by
  classical
  let ε₀ : ℝ := min ε' (ε / (8 * b))
  have hε₀ : 0 < ε₀ := lt_min hε' (by positivity)
  have hε₀_le : ε₀ ≤ ε' := min_le_left _ _
  have hε₀_bound : ε₀ ≤ ε / (8 * b) := min_le_right _ _
  let tStart : ℕ := max t₀ (⌈4 * b / ε⌉₊ + 1)
  have htStart : 1 ≤ tStart := le_trans ht₀ (le_max_left _ _)
  obtain ⟨η_kr, hη_kr, T_kr, hT_kr, hKR⟩ := kohayakawa_rodl_sparse_regularity.{u} hε₀ hb htStart
  have hT_kr1 : 1 ≤ T_kr := htStart.trans hT_kr
  let η : ℝ := min η_kr (1 / (4 * (T_kr : ℝ)))
  have hη : 0 < η := lt_min hη_kr (by positivity)
  let T₁ : ℕ := max T_kr (max (4 * T_kr) (⌈4 * b / ε⌉₊ + 1))
  refine ⟨η, hη, T₁, (le_max_left _ _).trans (hT_kr.trans (le_max_left _ _)), ?_⟩
  intro V _ _ G _ p hp₀ hp₁ hV hUnif
  have hUnif_kr : G.IsUpperUniform η_kr b p :=
    IsUpperUniform.mono hUnif (min_le_left _ _) le_rfl hp₀.le
  have hV_kr : T_kr ≤ Fintype.card V := (le_max_left _ _).trans hV
  obtain ⟨P, hPeq, hPlow, hPhigh, hPirr⟩ := hKR G hp₀ hp₁ hV_kr hUnif_kr
  let goodPair : Finset V → Finset V → Prop := fun U W ↦
    U ≠ W ∧ G.IsSparseRegular ε₀ p U W ∧ d ≤ G.sparseDensity p U W
  have hgood_symm : ∀ {U W}, goodPair U W → goodPair W U := fun {U W} ⟨hne, hreg, hdens⟩ ↦
    ⟨hne.symm, hreg.symm, by rwa [G.sparseDensity_comm p W U]⟩
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ goodPair (P.part u) (P.part v)
      symm := ⟨fun _ _ ⟨hadj, hg⟩ ↦ ⟨hadj.symm, hgood_symm hg⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩ }
  have hG'le : G' ≤ G := fun _ _ h ↦ h.1
  refine ⟨P, G', hG'le, hPeq, (le_max_left _ _).trans hPlow, hPhigh.trans (le_max_left _ _),
    ?_, ?_, ?_⟩
  · intro _
    set n := Fintype.card V
    set t := #P.parts
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := hT_kr1.trans hV_kr
      exact_mod_cast this
    have htpos : (0 : ℝ) < (t : ℝ) := by
      have : 1 ≤ t := htStart.trans hPlow
      exact_mod_cast this
    have htn : t ≤ n := hPhigh.trans hV_kr
    have h4t : 4 * t ≤ n := (Nat.mul_le_mul_left 4 hPhigh).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans hV))
    have ht_b : 4 * b / ε ≤ (t : ℝ) := by
      have h1 : 4 * b / ε ≤ (⌈4 * b / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 * b / ε⌉₊ : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast (show ⌈4 * b / ε⌉₊ ≤ t by
          have := (le_max_right t₀ (⌈4 * b / ε⌉₊ + 1)).trans hPlow; omega)
      exact h1.trans h2
    have hn_b : 4 * b / ε ≤ (n : ℝ) := ht_b.trans (by exact_mod_cast htn)
    have hpart_low : ∀ U ∈ P.parts, 2 * η * (n : ℝ) + 1 ≤ (#U : ℝ) := fun U hU ↦ by
      have hU_div : n / t ≤ #U := by simpa only [card_univ] using hPeq.average_le_card_part hU
      have hU_real : (n : ℝ) / (t : ℝ) - 1 ≤ (#U : ℝ) := by
        have hdm : t * (n / t) + n % t = n := Nat.div_add_mod n t
        have hmod : n % t < t := Nat.mod_lt n (by omega)
        have hnat : n ≤ t * (n / t) + t := by omega
        have hreal : (n : ℝ) ≤ (t : ℝ) * ((n / t : ℕ) : ℝ) + (t : ℝ) := by exact_mod_cast hnat
        have hdiv : (n : ℝ) / (t : ℝ) - 1 ≤ ((n / t : ℕ) : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ htpos]
          linarith
        exact hdiv.trans (by exact_mod_cast hU_div)
      have hη_le : η ≤ 1 / (4 * (t : ℝ)) :=
        (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hPhigh) (by norm_num)))
      have hηn : 2 * η * (n : ℝ) ≤ (n : ℝ) / (2 * (t : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le hnpos.le)
          (by norm_num : (0 : ℝ) ≤ 2)
        have h2 : 2 * (1 / (4 * (t : ℝ)) * (n : ℝ)) = (n : ℝ) / (2 * (t : ℝ)) := by ring
        linarith
      have h4t_real : (4 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4t
      have hgap : (n : ℝ) / (2 * (t : ℝ)) + 1 ≤ (n : ℝ) / (t : ℝ) - 1 := by
        rw [le_sub_iff_add_le, add_assoc]
        have hmul : 2 ≤ (n : ℝ) / (2 * (t : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith [show (n : ℝ) / (2 * (t : ℝ)) + (n : ℝ) / (2 * (t : ℝ)) = (n : ℝ) / (t : ℝ) by
          ring]
      linarith
    have hpart_high : ∀ U ∈ P.parts, (#U : ℝ) ≤ (n : ℝ) / (t : ℝ) + 1 := fun U hU ↦ by
      have hU_le : #U ≤ n / t + 1 := by
        simpa only [card_univ] using hPeq.card_part_le_average_add_one hU
      have hdiv : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
        rw [le_div_iff₀ htpos]
        exact_mod_cast (Nat.div_mul_le_self n t)
      have hcast : (#U : ℝ) ≤ ((n / t : ℕ) : ℝ) + 1 := by exact_mod_cast hU_le
      linarith
    have hpart_high_mul : ∀ U ∈ P.parts, (#U : ℝ) ≤ 2 * ((n : ℝ) / (t : ℝ)) := fun U hU ↦ by
      have h1 : 1 ≤ (n : ℝ) / (t : ℝ) := (one_le_div htpos).mpr (by exact_mod_cast htn)
      linarith [hpart_high U hU]
    let E_del := G.edgeFinset \ G'.edgeFinset
    let E_in := E_del.filter fun e ↦ ∃ U ∈ P.parts, e.toFinset ⊆ U
    let E_cross := E_del \ E_in
    let E_irr := E_cross.filter fun e ↦
      ∃ u v, s(u, v) = e ∧ (P.part u, P.part v) ∈ G.irregularSparsePairs ε₀ p P
    let E_low := E_cross \ E_irr
    have hE_split : (#E_del : ℝ) ≤ (#E_in : ℝ) + (#E_irr : ℝ) + (#E_low : ℝ) := by
      have hsub : E_del ⊆ E_in ∪ (E_irr ∪ E_low) := fun e he ↦ by
        by_cases hin : e ∈ E_in
        · exact mem_union_left _ hin
        · have hcr : e ∈ E_cross := mem_sdiff.mpr ⟨he, hin⟩
          by_cases hirr : e ∈ E_irr
          · exact mem_union_right _ (mem_union_left _ hirr)
          · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hcr, hirr⟩))
      have hnat : #E_del ≤ #E_in + #E_irr + #E_low := by
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 := card_union_le E_irr E_low
        omega
      exact_mod_cast hnat
    have hEin_le : (#E_in : ℝ) ≤ (ε / 4) * p * (n : ℝ) ^ 2 := by
      have hcov : E_in ⊆ P.parts.biUnion fun U ↦ G.edgeFinset.filter fun e ↦ e.toFinset ⊆ U := by
        intro e he
        rcases mem_filter.mp he with ⟨hdel, U, hU, hsub⟩
        exact mem_biUnion.mpr ⟨U, hU, mem_filter.mpr ⟨(mem_sdiff.mp hdel).1, hsub⟩⟩
      have h2sum : 2 * (#E_in : ℝ) ≤
          ∑ U ∈ P.parts, 2 * (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ U) : ℝ) := by
        rw [← mul_sum]
        have hnat : #E_in ≤ ∑ U ∈ P.parts, #(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ U) :=
          (card_le_card hcov).trans card_biUnion_le
        have hreal : (#E_in : ℝ) ≤
            ∑ U ∈ P.parts, (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ U) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hpart_sum : ∑ U ∈ P.parts, (#U : ℝ) = (n : ℝ) := by
        exact_mod_cast P.sum_card_parts.trans card_univ
      have hbound_sum : 2 * (#E_in : ℝ) ≤
          ∑ U ∈ P.parts, b * p * (#U : ℝ) * ((n : ℝ) / (t : ℝ)) := by
        refine h2sum.trans (sum_le_sum fun U hU ↦ ?_)
        have h1 := card_edgeFinset_filter_subset_le_of_isUpperUniform hUnif hη.le (hpart_low U hU)
        have h2 : (#U : ℝ) - 1 ≤ (n : ℝ) / (t : ℝ) := by linarith [hpart_high U hU]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hsimp_sum : ∑ U ∈ P.parts, b * p * (#U : ℝ) * ((n : ℝ) / (t : ℝ)) =
          b * p * (n : ℝ) * ((n : ℝ) / (t : ℝ)) := by
        simp_rw [mul_assoc, ← mul_sum]
        rw [← sum_mul, hpart_sum]
      rw [hsimp_sum] at hbound_sum
      have hbt : b / (2 * (t : ℝ)) ≤ ε / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have : 4 * b ≤ ε * (t : ℝ) := by linarith [(div_le_iff₀ hε).mp ht_b]
        linarith
      calc (#E_in : ℝ) ≤ (b / (2 * (t : ℝ))) * p * (n : ℝ) ^ 2 := by
            nlinarith [show (b / (2 * (t : ℝ))) * p * (n : ℝ) ^ 2 =
              (b * p * (n : ℝ) * ((n : ℝ) / (t : ℝ))) / 2 by
                field_simp [htpos.ne']]
        _ ≤ (ε / 4) * p * (n : ℝ) ^ 2 := by
            have : b / (2 * (t : ℝ)) ≤ ε / 4 := hbt.trans (by linarith)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hp₀.le) (sq_nonneg _)
    have hEirr_le : (#E_irr : ℝ) ≤ (ε / 4) * p * (n : ℝ) ^ 2 := by
      have hEG : E_irr ⊆ G.edgeFinset := fun e he ↦
        (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp he).1).1).1
      have hcr : ∀ e ∈ E_irr, ∀ U ∈ P.parts, ¬ e.toFinset ⊆ U := fun e he U hU hsub ↦
        (mem_sdiff.mp (mem_filter.mp he).1).2
          (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1, U, hU, hsub⟩)
      have hbad : ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ∈ E_irr → P.part u ≠ P.part v →
          (P.part u, P.part v) ∈ G.irregularSparsePairs ε₀ p P := fun u v _ he hne ↦ by
        rcases (mem_filter.mp he).2 with ⟨a, b, hab, hmem⟩
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmem
        · rw [mem_irregularSparsePairs_iff] at hmem ⊢
          rcases mem_offDiag.mp hmem.1 with ⟨ha, hb', hab_ne⟩
          exact ⟨mem_offDiag.mpr ⟨hb', ha, hab_ne.symm⟩, fun hreg ↦ hmem.2 hreg.symm⟩
      have h2 := two_mul_card_le_sum_interedges_of_subset hEG P hcr
        (bad := fun U W ↦ (U, W) ∈ G.irregularSparsePairs ε₀ p P) hbad
      have hsum_le : ∑ U ∈ P.parts, ∑ W ∈ P.parts,
            (if U ≠ W ∧ (U, W) ∈ G.irregularSparsePairs ε₀ p P then
              (#(G.interedges U W) : ℝ) else 0) ≤
            ∑ x ∈ G.irregularSparsePairs ε₀ p P, 4 * b * p * ((n : ℝ) / (t : ℝ)) ^ 2 := by
        have hrew : ∑ U ∈ P.parts, ∑ W ∈ P.parts,
              (if U ≠ W ∧ (U, W) ∈ G.irregularSparsePairs ε₀ p P then
                (#(G.interedges U W) : ℝ) else 0) =
            ∑ x ∈ G.irregularSparsePairs ε₀ p P, (#(G.interedges x.1 x.2) : ℝ) := by
          rw [← sum_product']
          rw [← sum_filter]
          refine sum_congr (Finset.ext fun ⟨U, W⟩ ↦ ?_) fun _ _ ↦ rfl
          simp only [mem_filter, mem_product, mem_irregularSparsePairs_iff, mem_offDiag]
          tauto
        rw [hrew]
        refine sum_le_sum fun ⟨U, W⟩ hx ↦ ?_
        have hoff := mem_offDiag.mp (mem_irregularSparsePairs_iff.mp hx).1
        have hUη : η * (n : ℝ) ≤ (#U : ℝ) := by linarith [hpart_low U hoff.1]
        have hWη : η * (n : ℝ) ≤ (#W : ℝ) := by linarith [hpart_low W hoff.2.1]
        have hdens := (isUpperUniform_iff.mp hUnif) U W
          (P.disjoint hoff.1 hoff.2.1 hoff.2.2) hUη hWη
        have hUpos : (0 : ℝ) < (#U : ℝ) :=
          Nat.cast_pos.mpr (P.nonempty_of_mem_parts hoff.1).card_pos
        have hWpos : (0 : ℝ) < (#W : ℝ) :=
          Nat.cast_pos.mpr (P.nonempty_of_mem_parts hoff.2.1).card_pos
        rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
          Rat.cast_natCast, div_le_iff₀ (mul_pos hUpos hWpos)] at hdens
        have hmul : (#U : ℝ) * (#W : ℝ) ≤ 4 * ((n : ℝ) / (t : ℝ)) ^ 2 := by
          have h1 := hpart_high_mul U hoff.1
          have h2' := hpart_high_mul W hoff.2.1
          nlinarith
        calc (#(G.interedges U W) : ℝ) ≤ b * p * ((#U : ℝ) * (#W : ℝ)) := by linarith
          _ ≤ b * p * (4 * ((n : ℝ) / (t : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = 4 * b * p * ((n : ℝ) / (t : ℝ)) ^ 2 := by ring
      rw [sum_const, nsmul_eq_mul] at hsum_le
      have hoff_le : (#P.parts.offDiag : ℝ) ≤ (t : ℝ) ^ 2 := by
        rw [offDiag_card]
        exact_mod_cast Nat.sub_le (t * t) t |>.trans_eq (by ring)
      have hirr_bd : (#(G.irregularSparsePairs ε₀ p P) : ℝ) ≤ ε₀ * (t : ℝ) ^ 2 :=
        hPirr.trans (mul_le_mul_of_nonneg_left hoff_le hε₀.le)
      have htot : 2 * (#E_irr : ℝ) ≤ (ε / 2) * p * (n : ℝ) ^ 2 := by
        calc 2 * (#E_irr : ℝ)
            ≤ (#(G.irregularSparsePairs ε₀ p P) : ℝ) * (4 * b * p * ((n : ℝ) / (t : ℝ)) ^ 2) :=
              h2.trans hsum_le
          _ ≤ (ε₀ * (t : ℝ) ^ 2) * (4 * b * p * ((n : ℝ) / (t : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right hirr_bd (by positivity)
          _ = 4 * ε₀ * b * p * (n : ℝ) ^ 2 := by field_simp [htpos.ne']
          _ ≤ 4 * (ε / (8 * b)) * b * p * (n : ℝ) ^ 2 := by
              have hbp : 0 ≤ b * p * (n : ℝ) ^ 2 := by positivity
              have h4 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hε₀_bound (by norm_num : (0 : ℝ) ≤ 4)) hbp
              linarith [h4]
          _ = (ε / 2) * p * (n : ℝ) ^ 2 := by
              field_simp [show (b : ℝ) ≠ 0 by linarith]
              ring
      linarith
    have hElow_le : (#E_low : ℝ) ≤ (d / 2) * p * (n : ℝ) ^ 2 := by
      have hEG : E_low ⊆ G.edgeFinset := fun e he ↦
        (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp he).1).1).1
      have hcr : ∀ e ∈ E_low, ∀ U ∈ P.parts, ¬ e.toFinset ⊆ U := fun e he U hU hsub ↦
        (mem_sdiff.mp (mem_sdiff.mp he).1).2
          (mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp he).1).1, U, hU, hsub⟩)
      have hbad : ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ∈ E_low → P.part u ≠ P.part v →
          G.sparseDensity p (P.part u) (P.part v) < d := fun u v hadj he hne ↦ by
        have hcr' : s(u, v) ∈ E_cross := (mem_sdiff.mp he).1
        have hdel : s(u, v) ∈ E_del := (mem_sdiff.mp hcr').1
        have hnotG' : ¬ G'.Adj u v := fun hadj' ↦
          (mem_sdiff.mp hdel).2 (mem_edgeFinset.mpr hadj')
        have hnot_good : ¬ goodPair (P.part u) (P.part v) := fun hg ↦ hnotG' ⟨hadj, hg⟩
        have hnot_irr : ¬ (P.part u, P.part v) ∈ G.irregularSparsePairs ε₀ p P := fun hm ↦
          (mem_sdiff.mp he).2 (mem_filter.mpr ⟨hcr', u, v, rfl, hm⟩)
        have hreg : G.IsSparseRegular ε₀ p (P.part u) (P.part v) := by
          rw [mem_irregularSparsePairs_iff] at hnot_irr
          by_contra hnr
          exact hnot_irr ⟨mem_offDiag.mpr ⟨P.part_mem.mpr (mem_univ _),
            P.part_mem.mpr (mem_univ _), hne⟩, hnr⟩
        by_contra hge
        push Not at hge
        exact hnot_good ⟨hne, hreg, hge⟩
      have h2 := two_mul_card_le_sum_interedges_of_subset hEG P hcr
        (bad := fun U W ↦ G.sparseDensity p U W < d) hbad
      have hpart_sum : ∑ U ∈ P.parts, (#U : ℝ) = (n : ℝ) := by
        exact_mod_cast P.sum_card_parts.trans card_univ
      have hsum_le : ∑ U ∈ P.parts, ∑ W ∈ P.parts,
            (if U ≠ W ∧ G.sparseDensity p U W < d then (#(G.interedges U W) : ℝ) else 0) ≤
            ∑ U ∈ P.parts, ∑ W ∈ P.parts, d * p * (#U : ℝ) * (#W : ℝ) := by
        refine sum_le_sum fun U hU ↦ sum_le_sum fun W hW ↦ ?_
        split_ifs with hUW
        · have hUpos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hU).card_pos
          have hWpos : (0 : ℝ) < (#W : ℝ) := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hW).card_pos
          have hdens : (G.edgeDensity U W : ℝ) < d * p := by
            rw [← div_lt_iff₀ hp₀]
            exact hUW.2.trans_eq' (G.sparseDensity_def p U W)
          rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
            Rat.cast_natCast, div_lt_iff₀ (mul_pos hUpos hWpos)] at hdens
          linarith
        · exact mul_nonneg (mul_nonneg (mul_nonneg hd hp₀.le) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
      have hsum_eq : ∑ U ∈ P.parts, ∑ W ∈ P.parts, d * p * (#U : ℝ) * (#W : ℝ) =
          d * p * (n : ℝ) ^ 2 := by
        simp_rw [mul_assoc, ← mul_sum, ← sum_mul, hpart_sum]
        ring
      rw [hsum_eq] at hsum_le
      linarith [h2.trans hsum_le]
    linarith
  · intro U hU u hu v hv ⟨_, hne, _⟩
    rw [P.part_eq_of_mem hU hu, P.part_eq_of_mem hU hv] at hne
    exact hne rfl
  · intro U hU W hW hUW ⟨u, hu, v, hv, _, hgood⟩ _
    rw [P.part_eq_of_mem hU hu, P.part_eq_of_mem hW hv] at hgood
    have hd_sub : ∀ X' ⊆ U, ∀ Y' ⊆ W, G'.sparseDensity p X' Y' = G.sparseDensity p X' Y' :=
      fun X' hX' Y' hY' ↦ by
        have hinter : G'.interedges X' Y' = G.interedges X' Y' := by
          ext ⟨x, y⟩
          simp only [G'.mem_interedges_iff, G.mem_interedges_iff]
          constructor
          · rintro ⟨hx, hy, hadj'⟩; exact ⟨hx, hy, hadj'.1⟩
          · rintro ⟨hx, hy, hadj⟩
            refine ⟨hx, hy, hadj, ?_⟩
            rw [P.part_eq_of_mem hU (hX' hx), P.part_eq_of_mem hW (hY' hy)]
            exact hgood
        simp only [sparseDensity_def, edgeDensity_def, hinter]
    refine ⟨?_, ?_⟩
    · rw [isSparseRegular_iff]
      intro X' hX' Y' hY' hcX hcY
      rw [hd_sub X' hX' Y' hY', hd_sub U Subset.rfl W Subset.rfl]
      exact (isSparseRegular_iff.mp (hgood.2.1.mono_eps hε₀_le)) X' hX' Y' hY' hcX hcY
    · rw [hd_sub U Subset.rfl W Subset.rfl]
      exact hgood.2.2

end SparseInheritance

/-! ### Section 2: Sparse Transference, Triangle Removal, Relative Mantel, and Witnesses -/

section SparseTransference

/-- **Deterministic KŁR triangle counting**: if `H ≤ G` on `Fin (3 * n)` has `(ε, p)`-sparse-regular
tripartite pairs `(V 0, V 1)`, `(V 0, V 2)`, `(V 1, V 2)` of sparse density at least `d`, and `G`
satisfies `(⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε d β n p G`, then `H` contains strictly more
than `β * p * n ^ 2` triangles. -/
theorem card_cliqueFinset_three_ge_of_isKlrGoodOutcome {ε d β p : ℝ} {n : ℕ}
    {G H : SimpleGraph (Fin (3 * n))} [DecidableRel H.Adj]
    (hHG : H ≤ G) (hklr : (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε d β n p G)
    {V : Fin 3 → Finset (Fin (3 * n))}
    (hVdisj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hVcard : ∀ i, #(V i) = n)
    (hreg : ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
      H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j)) :
    β * p * (n : ℝ) ^ 2 < (#(H.cliqueFinset 3) : ℝ) := by classical
  by_contra! hle
  let T := (H.cliqueFinset 3).filter fun s ↦
    (V 0 ∩ s).Nonempty ∧ (V 1 ∩ s).Nonempty ∧ (V 2 ∩ s).Nonempty
  let E_del : Finset (Sym2 (Fin (3 * n))) := T.attach.image fun s ↦
    have hs := (mem_filter.mp s.2).2; s(hs.1.choose, hs.2.1.choose)
  let H' := H.deleteEdges (E_del : Set (Sym2 (Fin (3 * n))))
  have hdel_sub : H.edgeFinset \ H'.edgeFinset ⊆ E_del := fun _ he ↦ by
    rcases mem_sdiff.mp he with ⟨heH, heNot⟩; rw [mem_edgeFinset] at heH heNot; by_contra hnot
    exact heNot ((H.edgeSet_deleteEdges (E_del : Set (Sym2 (Fin (3 * n))))).symm ▸ ⟨heH, hnot⟩)
  have hdel_le : (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 :=
    (Nat.cast_le.mpr <| (card_le_card hdel_sub).trans <| (card_image_le.trans
      (by rw [card_attach])).trans (card_filter_le _ _)).trans hle
  obtain ⟨f, hfV, hfAdj⟩ :=
    (isKlrGoodOutcome_iff.mp hklr) V hVdisj hVcard H hHG hreg H' (deleteEdges_le _) hdel_le
  let s : Finset (Fin (3 * n)) := {f 0, f 1, f 2}
  have hne : ∀ {i j : Fin 3}, i ≠ j → f i ≠ f j := fun hij hEq ↦
    Finset.disjoint_left.mp (hVdisj hij) (hfV _) (hEq ▸ hfV _)
  have hsT : s ∈ T := mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨fun _ hu _ hv huv ↦ by
    simp only [s, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact (deleteEdges_le _ : H' ≤ H) (hfAdj _ _ (by decide)),
    by rw [card_insert_of_notMem (by simp [hne (by decide : (0 : Fin 3) ≠ 1),
        hne (by decide : (0 : Fin 3) ≠ 2)]), card_pair (hne (by decide : (1 : Fin 3) ≠ 2))]⟩,
    ⟨f 0, mem_inter.mpr ⟨hfV 0, by simp [s]⟩⟩, ⟨f 1, mem_inter.mpr ⟨hfV 1, by simp [s]⟩⟩,
    ⟨f 2, mem_inter.mpr ⟨hfV 2, by simp [s]⟩⟩⟩
  have hpick : ∀ {i : Fin 3} {w}, w ∈ V i → w ∈ s → w = f i := fun {i _} hw hws ↦ by
    simp only [s, mem_insert, mem_singleton] at hws
    fin_cases i <;> rcases hws with rfl | rfl | rfl <;>
      first | rfl | exact absurd (hfV _) (Finset.disjoint_left.mp (hVdisj (by decide)) hw)
  have hs_spec := (mem_filter.mp hsT).2
  exact (deleteEdges_adj.mp (hfAdj 0 1 (by decide))).2 (mem_image.mpr ⟨⟨s, hsT⟩, mem_attach _ _,
    by simp [hpick (mem_inter.mp hs_spec.1.choose_spec).1 (mem_inter.mp hs_spec.1.choose_spec).2,
      hpick (mem_inter.mp hs_spec.2.1.choose_spec).1 (mem_inter.mp hs_spec.2.1.choose_spec).2]⟩)

/-- **Probabilistic KŁR triangle counting**: for every `0 < d ≤ 1`, there exist `δ, ε, C, c₁ > 0`
such that for `1 ≤ n` and `C * n ^ (-(1 / 2)) ≤ p ≤ 1`, with probability at least
`1 - exp (-c₁ * p * n ^ 2)` in `G(3 * n, p)`, every `(ε, p)`-regular `d`-dense tripartite subgraph
`H ≤ G(3 * n, p)` contains strictly more than `δ * p ^ 3 * n ^ 3` triangles. -/
theorem probabilistic_klr_triangle_count {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ δ > 0, ∃ ε > 0, ∃ C > 0, ∃ c₁ > 0,
      ∀ (n : ℕ), 1 ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 → C * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p →
        1 - Real.exp (-c₁ * p * (n : ℝ) ^ 2) ≤
          ∑ E ∈ (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset.powerset,
            Set.indicator
              {E | ∀ (V : Fin 3 → Finset (Fin (3 * n)))
                (H : SimpleGraph (Fin (3 * n))) [DecidableRel H.Adj],
                Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
                H ≤ edgeSampleGraph E →
                (∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
                  H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j)) →
                δ * p ^ 3 * (n : ℝ) ^ 3 < (#(H.cliqueFinset 3) : ℝ)}
              (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (3 * n))).edgeFinset) E :=
  probabilistic_sparse_klr_triangle_count hd₀ hd₁

private lemma sparseDensity_comap {U V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : U ↪ V) (p : ℝ) (A B : Finset U) :
    (G.comap φ).sparseDensity p A B = G.sparseDensity p (A.map φ) (B.map φ) := by
  classical
  have hinter : #((G.comap φ).interedges A B) = #(G.interedges (A.map φ) (B.map φ)) :=
    card_bij (fun x _ ↦ (φ x.1, φ x.2))
      (fun ⟨_, _⟩ huv ↦ let ⟨hu, hv, ha⟩ := (G.comap φ).mem_interedges_iff.mp huv
        G.mem_interedges_iff.mpr ⟨mem_map_of_mem φ hu, mem_map_of_mem φ hv, ha⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ hEq ↦ by
        simp only [Prod.mk.injEq] at hEq; exact Prod.ext (φ.injective hEq.1) (φ.injective hEq.2))
      (fun ⟨_, _⟩ hxy ↦ by
        rcases G.mem_interedges_iff.mp hxy with ⟨hx, hy, ha⟩
        rcases mem_map.mp hx with ⟨u, hu, rfl⟩; rcases mem_map.mp hy with ⟨v, hv, rfl⟩
        exact ⟨(u, v), (G.comap φ).mem_interedges_iff.mpr ⟨hu, hv, ha⟩, rfl⟩)
  rw [sparseDensity_def, sparseDensity_def, edgeDensity_def, edgeDensity_def,
    hinter, card_map, card_map]

private lemma isSparseRegular_comap {U V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : U ↪ V) {ε p : ℝ} {A B : Finset U} (h : G.IsSparseRegular ε p (A.map φ) (B.map φ)) :
    (G.comap φ).IsSparseRegular ε p A B := by classical
  rw [isSparseRegular_iff] at h ⊢
  intro X hXA Y hYB hcX hcY; rw [sparseDensity_comap, sparseDensity_comap]
  refine h (X.map φ) (map_subset_map.mpr hXA) (Y.map φ) (map_subset_map.mpr hYB) ?_ ?_ <;>
    simpa [card_map]

private lemma card_cliqueFinset_three_comap_le {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (φ : U ↪ V) :
    #((G.comap φ).cliqueFinset 3) ≤ #(G.cliqueFinset 3) :=
  card_le_card_of_injOn (fun s ↦ s.map φ)
    (fun s hs ↦ let ⟨hcl, hcard⟩ := mem_cliqueFinset_iff.mp hs
      mem_cliqueFinset_iff.mpr ⟨fun _ hx _ hy hne ↦ by
        rcases mem_map.mp (mem_coe.mp hx) with ⟨u, hu, rfl⟩
        rcases mem_map.mp (mem_coe.mp hy) with ⟨v, hv, rfl⟩
        exact hcl hu hv fun h ↦ hne (congrArg φ h), by rwa [card_map]⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective φ h)

private lemma exists_embedding_three_blocks {V : Type*} (W : Fin 3 → Finset V)
    (hWdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) {m : ℕ} (hWcard : ∀ i, #(W i) = m) :
    ∃ (φ : Fin (3 * m) ↪ V) (B : Fin 3 → Finset (Fin (3 * m))),
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ (∀ i, #(B i) = m) ∧
      ∀ i, (B i).map φ = W i := by
  classical
  let e : ∀ i : Fin 3, Fin m ≃ W i := fun i ↦ ((W i).equivFin.trans (finCongr (hWcard i))).symm
  have hg : Function.Injective (fun p : Fin 3 × Fin m ↦ (e p.1 p.2).1) :=
      fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hEq ↦ by
    dsimp only at hEq
    rcases eq_or_ne i₁ i₂ with rfl | hne
    · exact congrArg (i₁, ·) ((e i₁).injective (Subtype.ext hEq))
    · exact absurd (e i₂ k₂).2 (Finset.disjoint_left.mp (hWdisj hne) (hEq ▸ (e i₁ k₁).2))
  let φ : Fin (3 * m) ↪ V := finProdFinEquiv.symm.toEmbedding.trans ⟨_, hg⟩
  let B : Fin 3 → Finset (Fin (3 * m)) :=
    fun i ↦ univ.image fun k : Fin m ↦ finProdFinEquiv (i, k)
  refine ⟨φ, B, fun i j hij ↦ Finset.disjoint_left.mpr fun x hx hy ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases mem_image.mp hx with ⟨_, _, rfl⟩; rcases mem_image.mp hy with ⟨_, _, hEq⟩
    exact hij (congrArg Prod.fst (finProdFinEquiv.injective hEq)).symm
  · rw [card_image_of_injective _ fun _ _ h ↦
      by simpa using congrArg Prod.snd (finProdFinEquiv.injective h), card_fin]
  · have hφ : ∀ k : Fin m, φ (finProdFinEquiv (i, k)) = (e i k).1 := fun k ↦ by
      dsimp only [φ]
      rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]; rfl
    ext v; simp only [B, mem_map, mem_image, mem_univ, true_and]; constructor
    · rintro ⟨_, ⟨k, rfl⟩, h⟩; rw [← h, hφ k]; exact (e i k).2
    · intro hv; obtain ⟨k, hk⟩ := (e i).surjective ⟨v, hv⟩
      exact ⟨finProdFinEquiv (i, k), ⟨k, rfl⟩, (hφ k).trans (congrArg Subtype.val hk)⟩

/-- **Sparse triangle removal lemma**: given `0 < ε`, `1 ≤ b`, and KŁR parameters `0 < d_klr ≤ ε`,
`0 < ε_klr`, `0 < β`, there exist `η, δ > 0` and `T₁ ≥ 1` such that every `(η, b, p)`-upper-uniform
graph `G` on `|V| ≥ T₁` vertices (`0 < p ≤ 1`) satisfying the KŁR property on its `3m`-vertex
induced subgraphs with at most `δ * p * |V| ^ 2` triangles becomes triangle-free after deleting
at most `ε * p * |V| ^ 2` edges. -/
theorem sparse_triangle_removal.{u} {ε b d_klr ε_klr β : ℝ}
    (hε : 0 < ε) (hb : 1 ≤ b) (hd₀ : 0 < d_klr) (hdε : d_klr ≤ ε)
    (hε_klr : 0 < ε_klr) (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ T₁ : ℕ, 1 ≤ T₁ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {p : ℝ}, 0 < p → p ≤ 1 → T₁ ≤ Fintype.card V → G.IsUpperUniform η b p →
        (∀ m : ℕ, Fintype.card V / T₁ ≤ m → 3 * m ≤ Fintype.card V →
          ∀ φ : Fin (3 * m) ↪ V,
            (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome ε_klr d_klr β m p (G.comap φ)) →
        (#(G.cliqueFinset 3) : ℝ) ≤ δ * p * (Fintype.card V : ℝ) ^ 2 →
        ∃ G' ≤ G, G'.CliqueFree 3 ∧
          ∀ [DecidableRel G'.Adj],
            (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε * p * (Fintype.card V : ℝ) ^ 2 := by
  classical
  let d_clean : ℝ := (5 / 4 : ℝ) * d_klr; let ε_clean : ℝ := ε / 4
  let ε' : ℝ := min (ε_klr / 4) (min (d_klr / 4) (1 / 2))
  obtain ⟨η, hη, T₀, hT₀, hclean⟩ := sparse_regularity_edge_cleaning.{u}
    (by positivity : 0 < ε_clean) (lt_min (by positivity)
      (lt_min (by positivity) (by norm_num)) : 0 < ε') hb (by positivity : 0 ≤ d_clean) le_rfl
  let T₁ : ℕ := 2 * T₀; let δ : ℝ := β / (4 * (T₀ : ℝ) ^ 2)
  refine ⟨η, hη, δ, by positivity, T₁, by omega, fun {V} _ _ G _ p hp₀ hp₁ hV hUnif hklr htri ↦ ?_⟩
  obtain ⟨P, G', hG'le, hPeq, hPlow, hPhigh, hdel, hnoin, hreg_pair⟩ :=
    hclean G hp₀ hp₁ (le_trans (by omega : T₀ ≤ 2 * T₀) hV) hUnif
  refine ⟨G', hG'le, ?_, fun {_} ↦ hdel.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [d_clean, ε_clean]; linarith) hp₀.le) (sq_nonneg _))⟩
  by_contra hnotcf
  rw [cliqueFree_iff_isEmpty_copy_top_fin, not_isEmpty_iff] at hnotcf; obtain ⟨f⟩ := hnotcf
  let U : Fin 3 → Finset V := fun i ↦ P.part (f i)
  have hUmem : ∀ i : Fin 3, U i ∈ P.parts := fun i ↦ P.part_mem.mpr (mem_univ _)
  have hUne : ∀ {i j : Fin 3}, i ≠ j → U i ≠ U j := fun {i j} hij hEq ↦ hnoin (U i) (hUmem i)
    (f i) (P.mem_part (mem_univ _)) (f j) (hEq ▸ P.mem_part (mem_univ _)) (f.toHom.map_adj hij)
  have hP3 : 3 ≤ #P.parts := by
    have hinj : Function.Injective U := fun _ _ hEq ↦ by by_contra hij; exact hUne hij hEq
    simpa [card_image_of_injective _ hinj] using card_le_card
      (fun _ hx ↦ let ⟨i, _, h⟩ := mem_image.mp hx; h ▸ hUmem i : univ.image U ⊆ P.parts)
  let m : ℕ := Fintype.card V / #P.parts
  have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le hPlow).mpr (by omega)
  have hm_low : Fintype.card V / T₁ ≤ m :=
    Nat.div_le_div_left (hPhigh.trans (by omega : T₀ ≤ T₁)) hPlow
  have h3m : 3 * m ≤ Fintype.card V :=
    (Nat.mul_le_mul_right m hP3).trans (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
  have hW_ex : ∀ i : Fin 3, ∃ W ⊆ U i, #W = m := fun i ↦ exists_subset_card_eq
    (by simpa only [card_univ] using hPeq.average_le_card_part (hUmem i))
  let W : Fin 3 → Finset V := fun i ↦ (hW_ex i).choose
  obtain ⟨φ, B, hBdisj, hBcard, hBmap⟩ := exists_embedding_three_blocks W
    (fun _ _ hij ↦ (P.disjoint (hUmem _) (hUmem _) (hUne hij)).mono
      (hW_ex _).choose_spec.1 (hW_ex _).choose_spec.1)
    fun i ↦ (hW_ex i).choose_spec.2
  have hB_reg : ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
      (G'.comap φ).IsSparseRegular ε_klr p (B i) (B j) ∧
        d_klr ≤ (G'.comap φ).sparseDensity p (B i) (B j) := fun i j hij ↦ by
    obtain ⟨hreg_ij, hdens_ij⟩ := hreg_pair (U i) (hUmem i) (U j) (hUmem j) (hUne hij)
      ⟨f i, P.mem_part (mem_univ _), f j, P.mem_part (mem_univ _), f.toHom.map_adj hij⟩
    have haU : ∀ k : Fin 3, (1 / 2 : ℝ) * (#(U k) : ℝ) ≤ (#(W k) : ℝ) := fun k ↦ by
      have h1 := hPeq.card_part_le_average_add_one (hUmem k); simp only [card_univ] at h1
      have h2 : (#(U k) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : #(U k) ≤ 2 * m)
      rw [show #(W k) = m from (hW_ex k).choose_spec.2]; linarith
    have hε'_half : ε' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨isSparseRegular_comap G' φ ?_, ?_⟩
    · rw [hBmap i, hBmap j]
      have hs := IsSparseRegular.subset hreg_ij (hW_ex i).choose_spec.1 (hW_ex j).choose_spec.1
        (by norm_num) hε'_half (haU i) (haU j)
      rw [show 2 * ε' / (1 / 2 : ℝ) = 4 * ε' by ring] at hs
      exact hs.mono_eps (by linarith [min_le_left (ε_klr / 4) (min (d_klr / 4) (1 / 2))])
    · rw [sparseDensity_comap, hBmap i, hBmap j]
      have := sparseDensity_sub_le_of_isSparseRegular hreg_ij (hW_ex i).choose_spec.1
        (hW_ex j).choose_spec.1 hε'_half (haU i) (haU j)
      have hε'_d : ε' ≤ d_klr / 4 := (min_le_right _ _).trans (min_le_left _ _)
      dsimp [d_clean] at hdens_ij; linarith
  have hklr_bd := card_cliqueFinset_three_ge_of_isKlrGoodOutcome (G := G.comap φ)
    (H := G'.comap φ) (fun _ _ h ↦ hG'le h) (hklr m hm_low h3m φ) hBdisj hBcard hB_reg
  have hG'G : #((G'.comap φ).cliqueFinset 3) ≤ #((G.comap φ).cliqueFinset 3) :=
    card_le_card fun _ hs ↦ let ⟨h1, h2⟩ := mem_cliqueFinset_iff.mp hs
      mem_cliqueFinset_iff.mpr ⟨fun _ hu _ hv huv ↦ hG'le (h1 hu hv huv), h2⟩
  have hV_m : (Fintype.card V : ℝ) ≤ 2 * (T₀ : ℝ) * (m : ℝ) := by
    have h1 : Fintype.card V ≤ #P.parts * (m + 1) := by
      linarith [Nat.div_add_mod (Fintype.card V) #P.parts, Nat.mod_lt (Fintype.card V) hPlow,
        show #P.parts * (m + 1) = #P.parts * (Fintype.card V / #P.parts) + #P.parts by ring]
    exact_mod_cast h1.trans ((Nat.mul_le_mul hPhigh (by omega : m + 1 ≤ 2 * m)).trans_eq (by ring))
  have hδ_le : δ * (Fintype.card V : ℝ) ^ 2 ≤ β * (m : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hV_m 2)
      (by positivity)).trans_eq (by
        dsimp [δ]; field_simp [Nat.cast_ne_zero.mpr (by omega : T₀ ≠ 0)]; ring)
  nlinarith [mul_le_mul_of_nonneg_left hδ_le hp₀.le,
    hklr_bd.trans_le (Nat.cast_le.mpr (hG'G.trans (card_cliqueFinset_three_comap_le G φ)))]

private lemma image_coe_preimage_eq {α : Type*} [DecidableEq α] {U f : Finset α} (hf : f ⊆ U) :
    (f.preimage (Subtype.val : U → α) Subtype.coe_injective.injOn).image Subtype.val = f := by
  ext x; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hf hx, hx⟩⟩

private lemma card_top_edgeSet {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype.card (⊤ : SimpleGraph V).edgeSet = (Fintype.card V).choose 2 :=
  (Set.toFinset_card _).symm.trans (card_edgeFinset_top_eq_card_choose_two (V := V))

private lemma card_topEdgesOfGraph {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] : #(topEdgesOfGraph F) = #F.edgeFinset :=
  card_bij (fun e _ ↦ e.1) (fun _ he ↦ mem_edgeFinset.mpr ((mem_topEdgesOfGraph_iff _).mp he))
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ⟨⟨e, (by induction e using Sym2.ind; simp :
      e ∈ (⊤ : SimpleGraph V).edgeSet ↔ ¬e.IsDiag).mpr (F.not_isDiag_of_mem_edgeFinset he)⟩,
      (mem_topEdgesOfGraph_iff _).mpr (mem_edgeFinset.mp he), rfl⟩)

private lemma choose_two_real_eq {n : ℕ} (hn : 1 ≤ n) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h2r : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast
    (by rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd])
  push_cast [Nat.cast_sub hn] at h2r; linarith

/-- **Balanced supersaturation of `triangleHypergraph`**: for every `α₀ > 1 / 2`, there exist
`K ≥ 1` and `n₀ ≥ 6` such that whenever `|V| ≥ n₀`, `triangleHypergraph V` is
`(α₀, K, |V| ^ (-(1 / 2)))`-balanced supersaturated. -/
theorem isBalancedSupersaturated_triangleHypergraph {α₀ : ℝ} (hα : 1 / 2 < α₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ n₀ : ℕ, 6 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        (triangleHypergraph V).IsBalancedSupersaturated α₀ K
          ((Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ))) := by
  classical
  let δ : ℝ := α₀ - 1 / 2; have hδ : 0 < δ := sub_pos.mpr hα
  let K : ℝ := max 1 (8 / δ); let n₀ : ℕ := max 6 (⌈1 / δ⌉₊ + 2)
  refine ⟨K, le_max_left _ _, n₀, le_max_left _ _, fun {V} _ _ hnV ↦ ?_⟩
  rw [TauCeti.UniformHypergraph.isBalancedSupersaturated_iff]; intro U hU
  let n : ℕ := Fintype.card V; have hn6 : 6 ≤ n := (le_max_left _ _).trans hnV
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  rw [card_top_edgeSet] at hU
  have hN_eq : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := choose_two_real_eq (by omega)
  have hN_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [hN_eq]; nlinarith
  let F : SimpleGraph V := graphOfTopEdges U
  have hF_edges : #F.edgeFinset = #U :=
    (card_topEdgesOfGraph F).symm.trans (congrArg card (topEdgesOfGraph_graphOfTopEdges U))
  have hF_lower : (n : ℝ) ^ 2 / 8 ≤ (#F.edgeFinset : ℝ) := by
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by rw [hN_eq]; nlinarith
    rw [hF_edges]; nlinarith [show 0 ≤ ((n.choose 2 : ℕ) : ℝ) from Nat.cast_nonneg _]
  have htri_lower : (δ / 48) * (n : ℝ) ^ 3 ≤ (#(F.cliqueFinset 3) : ℝ) := by
    have h2 : 1 ≤ ((n : ℝ) - 1) * δ := (div_le_iff₀ hδ).mp (by
      have : (⌈1 / δ⌉₊ : ℝ) + 2 ≤ n := by exact_mod_cast (le_max_right 6 _).trans hnV
      linarith [Nat.le_ceil (1 / δ)])
    have hn_div : (n : ℝ) / 4 ≤ (δ / 2) * ((n.choose 2 : ℕ) : ℝ) := by rw [hN_eq]; nlinarith
    have hF_gap : (δ / 8) * (n : ℝ) ^ 2 ≤ (#F.edgeFinset : ℝ) - (n : ℝ) ^ 2 / 4 := by
      rw [hF_edges]
      nlinarith [show α₀ = 1 / 2 + δ by dsimp [δ]; ring,
        show (n : ℝ) ^ 2 / 4 - 1 / 2 * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) / 4 by rw [hN_eq]; ring]
    have h4F : (n : ℝ) / 6 ≤ (4 * (#F.edgeFinset : ℝ)) / (3 * (n : ℝ)) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    linarith [card_cliqueFinset_three_ge_of_edges F,
      mul_le_mul h4F hF_gap (by positivity) (by positivity),
      show ((n : ℝ) / 6) * ((δ / 8) * (n : ℝ) ^ 2) = (δ / 48) * (n : ℝ) ^ 3 by ring]
  let H_U : TauCeti.UniformHypergraph 3 U :=
    { edges := ((triangleHypergraph V).induce U).edges.image
        fun f ↦ f.preimage Subtype.val Subtype.coe_injective.injOn
      edge_card := fun _ he ↦ by
        rcases mem_image.mp he with ⟨f, hf, rfl⟩
        rcases TauCeti.UniformHypergraph.mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
        rw [← card_image_of_injective _ Subtype.coe_injective, image_coe_preimage_eq hfU]
        exact (triangleHypergraph V).edge_card f hfH }
  have hH_U_hom : H_U.IsHom (triangleHypergraph V) Subtype.val :=
    TauCeti.UniformHypergraph.isHom_iff.mpr fun _ he ↦ by
      rcases mem_image.mp he with ⟨f, hf, rfl⟩; have h :=
        TauCeti.UniformHypergraph.mem_induce_edges_iff.mp hf
      rw [image_coe_preimage_eq h.2]; exact h.1
  have hH_U_card : #H_U.edges = #(F.cliqueFinset 3) := by
    rw [card_image_of_injOn (fun _ hf₁ _ hf₂ hEq ↦ by
        rw [← image_coe_preimage_eq (TauCeti.UniformHypergraph.mem_induce_edges_iff.mp hf₁).2,
          ← image_coe_preimage_eq (TauCeti.UniformHypergraph.mem_induce_edges_iff.mp hf₂).2, hEq]),
      card_edges_induce_triangleHypergraph, triangleCount_def]
  have hH_U_ne : H_U.edges.Nonempty := by
    rw [← card_pos, hH_U_card]; exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) htri_lower)
  have havg_ge : (δ / 8) * (n : ℝ) ≤ H_U.avgDegree := by
    rw [TauCeti.UniformHypergraph.avgDegree_def, Fintype.card_coe, hH_U_card]
    have hU_le : (#U : ℝ) ≤ (n : ℝ) ^ 2 / 2 :=
      (Nat.cast_le.mpr ((card_le_univ U).trans_eq (by rw [card_top_edgeSet]))).trans hN_le
    have hdiv := div_le_div₀ (by positivity) (by linarith :
      3 * ((δ / 48) * (n : ℝ) ^ 3) ≤ 3 * (#(F.cliqueFinset 3) : ℝ))
      (lt_of_lt_of_le (by positivity) (hF_edges ▸ hF_lower)) hU_le
    linarith [show (3 * ((δ / 48) * (n : ℝ) ^ 3)) / ((n : ℝ) ^ 2 / 2) = (δ / 8) * (n : ℝ) by
      field_simp [hnpos.ne']; ring]
  refine ⟨H_U, hH_U_hom, hH_U_ne, fun j hj ↦ ?_⟩
  have hcodeg_le : ∀ T : Finset U,
      H_U.codegree T ≤ (triangleHypergraph V).codegree (T.image Subtype.val) := fun T ↦ by
    rw [TauCeti.UniformHypergraph.codegree_def, TauCeti.UniformHypergraph.codegree_def]
    exact card_le_card_of_injOn (fun e ↦ e.image Subtype.val)
      (fun e he ↦ mem_filter.mpr ⟨(TauCeti.UniformHypergraph.isHom_iff.mp hH_U_hom) e
        (mem_filter.mp he).1, image_subset_image (mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ image_injective Subtype.coe_injective h)
  have hKavg : (n : ℝ) ≤ K * H_U.avgDegree := by
    have : (n : ℝ) = (8 / δ) * ((δ / 8) * (n : ℝ)) := by field_simp [hδ.ne']
    linarith [mul_le_mul (le_max_right (1 : ℝ) (8 / δ)) havg_ge (by positivity) (by positivity)]
  have havg_nn : 0 ≤ H_U.avgDegree := H_U.avgDegree_nonneg
  rw [TauCeti.UniformHypergraph.maxCodegree_def]
  refine (Nat.cast_le.mpr (Finset.sup_le fun T hT ↦ Nat.le_floor ?_)).trans
    (Nat.floor_le (by positivity))
  have hTimg : #(T.image Subtype.val) = j := by
    rw [card_image_of_injective _ Subtype.coe_injective, (mem_powersetCard.mp hT).2]
  rcases mem_Icc.mp hj with ⟨_, _⟩; interval_cases j
  · simp only [Nat.sub_self, pow_zero, mul_one]
    exact (Nat.cast_le.mpr (((hcodeg_le T).trans_eq
      (codegree_triangleHypergraph_one hTimg)).trans (Nat.sub_le n 2))).trans hKavg
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) := by
      rw [← Real.rpow_add_one hnpos.ne']; norm_num
      exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    simp only [show 2 - 1 = 1 by decide, pow_one]; nlinarith [mul_le_mul_of_nonneg_left hKavg
      (by positivity : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ))), show (H_U.codegree T : ℝ) ≤ 1 from
        by exact_mod_cast (hcodeg_le T).trans (codegree_triangleHypergraph_two_le_one hTimg)]
  · have hsq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (n : ℝ) = 1 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnpos.le]
      norm_num [Real.rpow_neg_one, inv_mul_cancel₀ hnpos.ne']
    simp only [show 3 - 1 = 2 by decide]; nlinarith [mul_le_mul_of_nonneg_left hKavg
      (by positivity : 0 ≤ ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2), show (H_U.codegree T : ℝ) ≤ 1 from
        by exact_mod_cast (hcodeg_le T).trans (codegree_triangleHypergraph_three_le_one hTimg)]

/-- Probability in the Erdős–Rényi random graph `G(n, p)` that the sampled graph contains a
triangle-free subgraph with at least `β * p * (n.choose 2)` edges. -/
noncomputable def relativeMantelProb (n : ℕ) (p β : ℝ) : ℝ :=
  ∑ E ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
    Set.indicator
      {E | ∃ F : SimpleGraph (Fin n), F ≤ edgeSampleGraph E ∧ F.CliqueFree 3 ∧
        ∀ [DecidableRel F.Adj], β * p * ((n.choose 2 : ℕ) : ℝ) ≤ (#F.edgeFinset : ℝ)}
      (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset) E

/-- Definitional unfolding of `PaperLib.SimpleGraph.relativeMantelProb`. -/
lemma relativeMantelProb_def (n : ℕ) (p β : ℝ) :
    relativeMantelProb n p β =
      ∑ E ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
        Set.indicator
          {E | ∃ F : SimpleGraph (Fin n), F ≤ edgeSampleGraph E ∧ F.CliqueFree 3 ∧
            ∀ [DecidableRel F.Adj], β * p * ((n.choose 2 : ℕ) : ℝ) ≤ (#F.edgeFinset : ℝ)}
          (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset) E := by rfl

/-- `PaperLib.SimpleGraph.relativeMantelProb` equals
`(triangleHypergraph (Fin n)).largeIsStrongIndepProb`. -/
@[simp]
theorem relativeMantelProb_eq_largeIsStrongIndepProb (n : ℕ) (p β : ℝ) :
    relativeMantelProb n p β = (triangleHypergraph (Fin n)).largeIsStrongIndepProb p β := by
  classical
  rw [relativeMantelProb_def, TauCeti.UniformHypergraph.largeIsStrongIndepProb_def]
  let f : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeSet → Finset (Sym2 (Fin n)) :=
    fun Vp ↦ Vp.image Subtype.val
  have hground_eq : (⊤ : SimpleGraph (Fin n)).edgeFinset =
      (univ : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeSet).image Subtype.val := by
    ext e; simp only [mem_edgeFinset, mem_image, mem_univ, true_and, Subtype.exists]
    exact ⟨fun he ↦ ⟨e, he, rfl⟩, fun ⟨_, he, hEq⟩ ↦ hEq ▸ he⟩
  have hcard_top : Fintype.card ↥(⊤ : SimpleGraph (Fin n)).edgeSet = n.choose 2 := by
    simpa [Fintype.card_fin] using card_top_edgeSet (V := Fin n)
  have hpre_eq : ∀ E ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      f (E.preimage Subtype.val Subtype.coe_injective.injOn) = E := fun E hE ↦ by
    ext e; simp only [f, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨mem_edgeFinset.mp (hE hx), hx⟩⟩
  have hcond_iff : ∀ Vp : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeSet,
      (∃ I : Finset ↥(⊤ : SimpleGraph (Fin n)).edgeSet,
        (triangleHypergraph (Fin n)).IsStrongIndep I ∧ I ⊆ Vp ∧
        β * p * (Fintype.card ↥(⊤ : SimpleGraph (Fin n)).edgeSet : ℝ) ≤ (#I : ℝ)) ↔
      (∃ F : SimpleGraph (Fin n), F ≤ edgeSampleGraph (f Vp) ∧ F.CliqueFree 3 ∧
        ∀ [DecidableRel F.Adj], β * p * ((n.choose 2 : ℕ) : ℝ) ≤ (#F.edgeFinset : ℝ)) := fun Vp ↦ by
    constructor
    · rintro ⟨I, hI, hIVp, hIc⟩
      refine ⟨graphOfTopEdges I, fun u v hadj ↦ ?_,
        (isStrongIndep_triangleHypergraph_iff I).mp hI, fun {instF} ↦ ?_⟩
      · rcases graphOfTopEdges_adj.mp hadj with ⟨he, hmem⟩
        exact edgeSampleGraph_adj.mpr ⟨mem_image.mpr ⟨⟨s(u, v), he⟩, hIVp hmem, rfl⟩, he⟩
      · have htop : @topEdgesOfGraph _ _ _ (graphOfTopEdges I) instF = I := by
          convert topEdgesOfGraph_graphOfTopEdges I
        rw [← card_topEdgesOfGraph (F := graphOfTopEdges I), htop, ← hcard_top]; exact hIc
    · rintro ⟨F, hF_le, _, hF_card⟩
      refine ⟨topEdgesOfGraph F,
        (isStrongIndep_triangleHypergraph_iff _).mpr (by rwa [graphOfTopEdges_topEdgesOfGraph]),
        fun x hm ↦ ?_, by rw [card_topEdgesOfGraph, hcard_top]; exact hF_card⟩
      have heF := SimpleGraph.edgeSet_mono hF_le ((mem_topEdgesOfGraph_iff F).mp hm)
      have hx : x.1 ∈ f Vp := by
        induction hx1 : x.1 using Sym2.ind with
        | _ u v => rw [hx1] at heF; exact (edgeSampleGraph_adj.mp heF).1
      rcases mem_image.mp hx with ⟨e', he', h⟩; exact Subtype.ext h ▸ he'
  simp_rw [Set.indicator_apply]; rw [← sum_filter]
  refine sum_bij (fun E _ ↦ E.preimage Subtype.val Subtype.coe_injective.injOn)
    (fun E hE ↦ mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by
      rw [hcond_iff, hpre_eq E (mem_powerset.mp (mem_filter.mp hE).1)]; exact (mem_filter.mp hE).2⟩)
    (fun E₁ hE₁ E₂ hE₂ hEq ↦ by
      rw [← hpre_eq E₁ (mem_powerset.mp (mem_filter.mp hE₁).1),
        ← hpre_eq E₂ (mem_powerset.mp (mem_filter.mp hE₂).1), hEq])
    (fun Vp hVp ↦ ⟨f Vp, mem_filter.mpr ⟨mem_powerset.mpr fun e he ↦
        let ⟨e', _, hEq⟩ := mem_image.mp he; hEq ▸ mem_edgeFinset.mpr e'.2,
      (hcond_iff Vp).mp (mem_filter.mp hVp).2⟩, by
      ext ⟨e, he⟩; simp only [f, mem_preimage, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]; exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨he, hm⟩⟩⟩)
    (fun E hE ↦ by
      set Vp := E.preimage Subtype.val Subtype.coe_injective.injOn
      rw [← hpre_eq E (mem_powerset.mp (mem_filter.mp hE).1), Finset.bernoulliWeight_def,
        Finset.bernoulliWeight_def, hground_eq, ← image_sdiff univ Vp Subtype.coe_injective,
        card_image_of_injective _ Subtype.coe_injective,
        card_image_of_injective _ Subtype.coe_injective])

/-- Nonnegativity of `PaperLib.SimpleGraph.relativeMantelProb` for `p ∈ [0, 1]`. -/
theorem relativeMantelProb_nonneg (n : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (β : ℝ) :
    0 ≤ relativeMantelProb n p β := by classical
  rw [relativeMantelProb_def]; refine sum_nonneg fun E _ ↦ ?_; rw [Set.indicator_apply]
  split_ifs <;> first | exact Finset.bernoulliWeight_nonneg hp₀ hp₁ _ _ | rfl

/-- **Relative Mantel transference**: for every `0 < γ < 1 / 2`, there exist `C > 0`, `L : ℕ`, and
`n₀ ≥ 6` such that for all `n ≥ n₀` and `C * n ^ (-(1 / 2)) ≤ p ≤ 1`, the probability that
`G(n, p)` contains a triangle-free subgraph with at least `(1 / 2 + γ) * p * n.choose 2` edges is
at most `2 ^ L * exp (-(γ ^ 2 / 48) * p * n.choose 2)`. -/
theorem relativeMantelProb_le {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    ∃ C > 0, ∃ L : ℕ, ∃ n₀ : ℕ, 6 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ {p : ℝ}, p ≤ 1 → C * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p →
        relativeMantelProb n p (1 / 2 + γ) ≤
          (2 : ℝ) ^ L * Real.exp (-(γ ^ 2 / 48) * p * ((n.choose 2 : ℕ) : ℝ)) := by
  let α₀ : ℝ := 1 / 2 + γ / 2; let γ' : ℝ := γ / 2
  obtain ⟨K, hK, n₀, hn₀, hsup⟩ :=
    isBalancedSupersaturated_triangleHypergraph (α₀ := α₀) (by dsimp [α₀]; linarith)
  obtain ⟨C, hC, htrans⟩ := TauCeti.UniformHypergraph.largeIsStrongIndepProb_le.{0}
    (by decide : 2 ≤ 3) (α₀ := α₀) (by dsimp [α₀]; linarith) hK (by positivity : 0 < γ')
    (by dsimp [α₀, γ']; linarith)
  refine ⟨C, hC, TauCeti.UniformHypergraph.containerTreeDepth 3 K α₀, n₀, hn₀,
    fun n hn p hp₁ hpC ↦ ?_⟩
  have hτ₀ : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hτ₁ : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hsup_n := hsup (V := Fin n) (by simpa using hn); simp only [Fintype.card_fin] at hsup_n
  have hbd := htrans (triangleHypergraph (Fin n)) hτ₀ hτ₁ hsup_n
    (lt_of_lt_of_le (mul_pos hC hτ₀) hpC) hp₁ hpC
  rw [show Fintype.card ↥(⊤ : SimpleGraph (Fin n)).edgeSet = n.choose 2 from
    by simpa [Fintype.card_fin] using card_top_edgeSet (V := Fin n)] at hbd
  rw [relativeMantelProb_eq_largeIsStrongIndepProb,
    show (1 / 2 + γ : ℝ) = α₀ + γ' by dsimp [α₀, γ']; ring]
  simpa only [show -(γ' ^ 2 / 12) = -(γ ^ 2 / 48) by dsimp [γ']; ring] using hbd

/-- **Asymptotic relative Mantel theorem**: for every `0 < γ < 1 / 2`, there exists `C > 0` such
that for every schedule `p : ℕ → ℝ` eventually satisfying `C * n ^ (-(1 / 2)) ≤ p n ≤ 1`,
`relativeMantelProb n (p n) (1 / 2 + γ) → 0` as `n → ∞`. -/
theorem tendsto_relativeMantelProb {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    ∃ C > 0, ∀ (p : ℕ → ℝ),
      (∀ᶠ (n : ℕ) in Filter.atTop, p n ≤ 1) →
      (∀ᶠ (n : ℕ) in Filter.atTop, C * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p n) →
      Filter.Tendsto (fun n ↦ relativeMantelProb n (p n) (1 / 2 + γ))
        Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, L, n₀, hn₀, hle⟩ := relativeMantelProb_le hγ₀ hγ₁
  refine ⟨C, hC, fun p hp₁ hpC ↦ ?_⟩
  let c : ℝ := γ ^ 2 / 48; have hc : 0 < c := by positivity
  let K2 : ℝ := (2 : ℝ) ^ L; have hK2 : 0 < K2 := by positivity
  have hmul : Filter.Tendsto (fun n : ℕ ↦ -(c * (C / 4)) * (n : ℝ)) Filter.atTop Filter.atBot := by
    simpa only [neg_mul] using Filter.tendsto_neg_atBot_iff.mpr
      (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ (by simpa only [Function.comp_apply, mul_zero] using
    (Real.tendsto_exp_atBot.comp hmul).const_mul K2)
  · filter_upwards [hp₁, hpC, Filter.eventually_ge_atTop 1] with n hn₁ hnC hn1
    exact relativeMantelProb_nonneg n
      (le_trans (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_pos.mpr hn1).le _)) hnC) hn₁ _
  · filter_upwards [hp₁, hpC, Filter.eventually_ge_atTop n₀] with n hn₁ hnC hn_n₀
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by
      rw [choose_two_real_eq (by omega)]
      nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast (by omega : 2 ≤ n)]
    have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnpos,
        show -(1 / 2 : ℝ) + (2 : ℕ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one hnpos.ne']
      exact le_mul_of_one_le_left hnpos.le
        (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
    have hp_choose : (C / 4) * (n : ℝ) ≤ p n * ((n.choose 2 : ℕ) : ℝ) := by
      calc (C / 4) * (n : ℝ) ≤ (C / 4) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ 2) := by gcongr
        _ = (C * (n : ℝ) ^ (-(1 / 2 : ℝ))) * ((n : ℝ) ^ 2 / 4) := by ring
        _ ≤ p n * ((n.choose 2 : ℕ) : ℝ) := mul_le_mul hnC hchoose_ge (by positivity)
            (le_trans (mul_nonneg hC.le (Real.rpow_nonneg hnpos.le _)) hnC)
    refine (hle n hn_n₀ hn₁ hnC).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK2.le)
    have hcp := mul_le_mul_of_nonneg_left hp_choose hc.le; dsimp [c] at hcp ⊢; linarith

end SparseTransference

/-! ### Non-degenerate sparse regularity and upper-uniformity separation witnesses -/

section SparseWitnesses

private lemma singleEdge_fin4_isUpperUniform :
    ∀ [DecidableRel (SimpleGraph.fromEdgeSet ({s((0 : Fin 4), 2)} : Set (Sym2 (Fin 4)))).Adj],
      (SimpleGraph.fromEdgeSet ({s((0 : Fin 4), 2)} : Set (Sym2 (Fin 4)))).IsUpperUniform
        (1 / 2) 1 (1 / 2) := by
  intro _; rw [isUpperUniform_iff]; intro U W hd hU hW
  let G₀ := SimpleGraph.fromEdgeSet ({s((0 : Fin 4), 2)} : Set (Sym2 (Fin 4)))
  simp only [Fintype.card_fin] at hU hW; norm_num at hU hW
  have hsub : ∀ u v, (u, v) ∈ G₀.interedges U W → (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) :=
    fun u v huv ↦ Sym2.eq_iff.mp ((SimpleGraph.fromEdgeSet_adj _).mp
      (G₀.mem_interedges_iff.mp huv).2.2).1
  have hinter_le : #(G₀.interedges U W) ≤ 1 := card_le_one.mpr fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ ↦ by
    rcases hsub _ _ h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hsub _ _ h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try rfl
    · exact absurd (G₀.mem_interedges_iff.mp h₁).1
        (Finset.disjoint_right.mp hd (G₀.mem_interedges_iff.mp h₂).2.1)
    · exact absurd (G₀.mem_interedges_iff.mp h₂).1
        (Finset.disjoint_right.mp hd (G₀.mem_interedges_iff.mp h₁).2.1)
  rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, one_mul, div_le_iff₀ (by positivity)]
  have h4 : (4 : ℝ) ≤ (#U : ℝ) * (#W : ℝ) := by exact_mod_cast Nat.mul_le_mul hU hW
  linarith [show (#(G₀.interedges U W) : ℝ) ≤ 1 by exact_mod_cast hinter_le]

/-- Separation witness: `K_4` is `(1 / 4, 1)`-sparse-regular on `({0, 1}, {2, 3})` yet fails
`(1 / 4, 1, 1 / 2)`-upper-uniformity. -/
theorem exists_isSparseRegular_not_isUpperUniform :
    ∃ G : SimpleGraph (Fin 4), ∀ [DecidableRel G.Adj],
      G.IsSparseRegular (1 / 4) 1 {0, 1} {2, 3} ∧ ¬ G.IsUpperUniform (1 / 4) 1 (1 / 2) :=
  ⟨⊤, fun {_} ↦ ⟨by convert isSparseRegular_top_fin4.2, by convert not_isUpperUniform_top_fin4.2⟩⟩

/-- Separation witness: the single-edge graph `{0, 2}` on `Fin 4` is `(1 / 2, 1, 1 / 2)`-upper-
uniform yet fails `(1 / 2, 1)`-sparse-regularity on `({0, 1}, {2, 3})`. -/
theorem exists_isUpperUniform_not_isSparseRegular :
    ∃ G : SimpleGraph (Fin 4), ∀ [DecidableRel G.Adj],
      G.IsUpperUniform (1 / 2) 1 (1 / 2) ∧ ¬ G.IsSparseRegular (1 / 2) 1 {0, 1} {2, 3} :=
  ⟨SimpleGraph.fromEdgeSet {s(0, 2)},
    fun {_} ↦ ⟨singleEdge_fin4_isUpperUniform, by convert not_isSparseRegular_singleEdge_fin4.2⟩⟩

/-- Non-reversal witness for subgraph inheritance of upper-uniformity: the single-edge subgraph
`H ≤ ⊤` on `Fin 4` satisfies `(1 / 2, 1, 1 / 2)`-upper-uniformity on every subgraph `H' ≤ H`,
whereas the supergraph `⊤` fails `(1 / 2, 1, 1 / 2)`-upper-uniformity. -/
theorem exists_subgraph_isUpperUniform_not_reverse :
    ∃ G H : SimpleGraph (Fin 4), H ≤ G ∧ H ≠ ⊥ ∧
      (∀ H' ≤ H, ∀ [DecidableRel H'.Adj], H'.IsUpperUniform (1 / 2) 1 (1 / 2)) ∧
      (∀ [DecidableRel G.Adj], ¬ G.IsUpperUniform (1 / 2) 1 (1 / 2)) := by
  classical
  let H : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 2)}
  refine ⟨⊤, H, le_top, fun hbot ↦ (hbot ▸ (SimpleGraph.fromEdgeSet_adj _).mpr ⟨rfl, by decide⟩ :
      (⊥ : SimpleGraph (Fin 4)).Adj 0 2),
    fun H' hH' _ ↦ IsUpperUniform.mono_graph hH' singleEdge_fin4_isUpperUniform, fun {_} hUnif ↦ ?_⟩
  have h2 : #({0, 1} : Finset (Fin 4)) = 2 ∧ #({2, 3} : Finset (Fin 4)) = 2 := by decide
  have hdens := (isUpperUniform_iff.mp hUnif) {0, 1} {2, 3} (by decide)
    (by norm_num [h2.1]) (by norm_num [h2.2])
  have hinter : ({0, 1} : Finset (Fin 4)) ×ˢ {2, 3} =
      (⊤ : SimpleGraph (Fin 4)).interedges {0, 1} {2, 3} := by
    ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [mem_interedges_iff]
  rw [edgeDensity_def, ← hinter, card_product] at hdens; norm_num [h2.1, h2.2] at hdens

end SparseWitnesses

end PaperLib.SimpleGraph
