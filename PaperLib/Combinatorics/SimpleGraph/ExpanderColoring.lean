module

public import PaperLib.Combinatorics.Additive.DotProductIncidence
public import PaperLib.Combinatorics.SimpleGraph.BipartiteExpander

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Expander Colorings, Monochromatic Pattern Counting, and Inner-Product Colorings

This module builds on `PaperLib.Combinatorics.SimpleGraph.BipartiteExpander` and
`PaperLib.Combinatorics.Additive.DotProductIncidence` to establish:

1. **Expander colorings**: `SimpleGraph.IsExpanderColoring` and
   `SimpleGraph.IsKPartiteExpanderColoring`, requiring every color class `col u v = m` to form a
   bipartite `(1 / |M|, η)`-expander.
2. **Monochromatic pattern counting**: `SimpleGraph.monoPatternFinset` and
   `SimpleGraph.abs_card_monoPatternFinset_sub_le`, showing that for any graph `H` with at least one
   edge on `k` vertices and any symmetric `k`-partite `(N, M, η)`-expander coloring, the number of
   monochromatic `H`-copies in `∏_i U_i` lies within `3 * η * |E(H)| * |M| * N ^ k` of
   `|M| ^ (1 - |E(H)|) * ∏_i |U_i|`.
3. **Finite-field inner-product expander coloring**: `Finset.abs_card_dotProduct_eq_sub_le`
   (holding for every level `v : F`, including `v = 0`) and
   `SimpleGraph.isExpanderColoring_dotProduct`, proving via additive character orthogonality
   (`AddChar.sum_apply_dotProduct`) that `(x, y) ↦ x ⬝ᵥ y` on `Fin k → F` is an expander coloring
   with parameter `|F| ^ (-(k - 2) / 4)` in arbitrary characteristic, under standard Lean axioms.

## Main declarations

* `SimpleGraph.IsExpanderColoring`, `SimpleGraph.isExpanderColoring_def`,
  `SimpleGraph.isExpanderColoring_iff`, `SimpleGraph.IsKPartiteExpanderColoring`,
  `SimpleGraph.isKPartiteExpanderColoring_def`, `SimpleGraph.isKPartiteExpanderColoring_iff`:
  bipartite and `k`-partite expander edge-colorings.
* `SimpleGraph.monoPatternFinset`, `SimpleGraph.monoPatternFinset_def`,
  `SimpleGraph.mem_monoPatternFinset`, `SimpleGraph.monoPatternFinset_eq_biUnion`,
  `SimpleGraph.card_monoPatternFinset_eq_sum`,
  `SimpleGraph.card_monoPatternFinset_eq_prod_of_card_edgeFinset_eq_zero`,
  `SimpleGraph.abs_card_monoPatternFinset_sub_le`: monochromatic pattern finsets and counting
  lemma.
* `Finset.abs_card_dotProduct_eq_sub_le`, `SimpleGraph.isExpanderColoring_dotProduct`:
  Lindsey-type inner-product discrepancy for all targets `v : F` and expander-coloring theorem.
-/

public section

open Finset
open scoped BigOperators Matrix

namespace SimpleGraph

section ExpanderColoringDefs

/-- An edge-coloring `col : U → V → M` of the complete bipartite graph `U × V` is an
`η`-**expander coloring** if every color class `{(u, v) | col u v = m}` is a bipartite
`(|M|⁻¹, η)`-expander. -/
def IsExpanderColoring {U V M : Type*} [Fintype U] [Fintype V] [Fintype M]
    (col : U → V → M) (η : ℝ) : Prop :=
  ∀ m : M, IsBipartiteExpander (fun u v ↦ col u v = m) (Fintype.card M : ℝ)⁻¹ η

/-- Definitional unfolding of `SimpleGraph.IsExpanderColoring`. -/
theorem isExpanderColoring_def {U V M : Type*} [Fintype U] [Fintype V] [Fintype M]
    (col : U → V → M) (η : ℝ) :
    IsExpanderColoring col η =
      ∀ m : M, IsBipartiteExpander (fun u v ↦ col u v = m) (Fintype.card M : ℝ)⁻¹ η := by
  unfold IsExpanderColoring; rfl

/-- Characterization of `SimpleGraph.IsExpanderColoring`. -/
theorem isExpanderColoring_iff {U V M : Type*} [Fintype U] [Fintype V] [Fintype M]
    {col : U → V → M} {η : ℝ} :
    IsExpanderColoring col η ↔
      ∀ m : M, IsBipartiteExpander (fun u v ↦ col u v = m) (Fintype.card M : ℝ)⁻¹ η := by
  unfold IsExpanderColoring; rfl

/-- A `k`-partite edge-coloring `cols` is a `k`-**partite `η`-expander coloring** if for every
pair `i ≠ j` of distinct parts, `cols i j` is an `η`-expander coloring. -/
def IsKPartiteExpanderColoring {k : ℕ} {V : Fin k → Type*} {M : Type*}
    [∀ i, Fintype (V i)] [Fintype M]
    (cols : ∀ i j : Fin k, V i → V j → M) (η : ℝ) : Prop :=
  ∀ i j : Fin k, i ≠ j → IsExpanderColoring (cols i j) η

/-- Definitional unfolding of `SimpleGraph.IsKPartiteExpanderColoring`. -/
theorem isKPartiteExpanderColoring_def {k : ℕ} {V : Fin k → Type*} {M : Type*}
    [∀ i, Fintype (V i)] [Fintype M]
    (cols : ∀ i j : Fin k, V i → V j → M) (η : ℝ) :
    IsKPartiteExpanderColoring cols η =
      ∀ i j : Fin k, i ≠ j → IsExpanderColoring (cols i j) η := by
  unfold IsKPartiteExpanderColoring; rfl

/-- Characterization of `SimpleGraph.IsKPartiteExpanderColoring`. -/
theorem isKPartiteExpanderColoring_iff {k : ℕ} {V : Fin k → Type*} {M : Type*}
    [∀ i, Fintype (V i)] [Fintype M]
    {cols : ∀ i j : Fin k, V i → V j → M} {η : ℝ} :
    IsKPartiteExpanderColoring cols η ↔
      ∀ i j : Fin k, i ≠ j → IsExpanderColoring (cols i j) η := by
  unfold IsKPartiteExpanderColoring; rfl

/-- The finite set of tuples `v ∈ ∏_i U_i` that map all edges of `H : SimpleGraph (Fin k)` to a
single common color `m : M` under `cols`. -/
noncomputable def monoPatternFinset {k : ℕ} {V : Fin k → Type*} {M : Type*} [Fintype M]
    (H : SimpleGraph (Fin k)) (cols : ∀ i j : Fin k, V i → V j → M)
    (U : ∀ i : Fin k, Finset (V i)) : Finset (∀ i : Fin k, V i) := by
  classical
  exact {v ∈ Fintype.piFinset U | ∃ m : M, ∀ i j, H.Adj i j → cols i j (v i) (v j) = m}

/-- Definitional unfolding of `SimpleGraph.monoPatternFinset` under decidability instances. -/
theorem monoPatternFinset_def {k : ℕ} {V : Fin k → Type*} {M : Type*} [Fintype M]
    [DecidableEq M] (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (cols : ∀ i j : Fin k, V i → V j → M) (U : ∀ i : Fin k, Finset (V i)) :
    monoPatternFinset H cols U =
      {v ∈ Fintype.piFinset U | ∃ m : M, ∀ i j, H.Adj i j → cols i j (v i) (v j) = m} := by
  classical
  unfold monoPatternFinset
  congr

@[simp]
theorem mem_monoPatternFinset {k : ℕ} {V : Fin k → Type*} {M : Type*} [Fintype M]
    {H : SimpleGraph (Fin k)} {cols : ∀ i j : Fin k, V i → V j → M}
    {U : ∀ i : Fin k, Finset (V i)} {v : ∀ i : Fin k, V i} :
    v ∈ monoPatternFinset H cols U ↔
      (∀ i, v i ∈ U i) ∧ ∃ m : M, ∀ i j, H.Adj i j → cols i j (v i) (v j) = m := by
  classical
  simp [monoPatternFinset, Fintype.mem_piFinset]

/-- Decomposition of `monoPatternFinset H cols U` as the union over colors `m : M` of the
monochromatic `m`-homomorphism finsets. -/
theorem monoPatternFinset_eq_biUnion {k : ℕ} {V : Fin k → Type*} {M : Type*} [Fintype M]
    [∀ i, DecidableEq (V i)] (H : SimpleGraph (Fin k)) (cols : ∀ i j : Fin k, V i → V j → M)
    (U : ∀ i : Fin k, Finset (V i)) :
    monoPatternFinset H cols U =
      Finset.univ.biUnion fun m : M ↦
        labeledHomFinset H (fun i j u v ↦ cols i j u v = m) U := by
  classical
  ext v
  simp only [mem_monoPatternFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_labeledHomFinset]
  constructor
  · rintro ⟨hv, m, hm⟩
    exact ⟨m, hv, hm⟩
  · rintro ⟨m, hv, hm⟩
    exact ⟨hv, m, hm⟩

/-- When `H` has at least one edge, the color classes `labeledHomFinset` are pairwise disjoint, so
the monochromatic pattern count is the sum over `m : M` of the color-`m` homomorphism counts. -/
theorem card_monoPatternFinset_eq_sum {k : ℕ} {V : Fin k → Type*} {M : Type*} [Fintype M]
    (H : SimpleGraph (Fin k)) [Fintype H.edgeSet] (hH : 1 ≤ #H.edgeFinset)
    (cols : ∀ i j : Fin k, V i → V j → M) (U : ∀ i : Fin k, Finset (V i)) :
    (monoPatternFinset H cols U).card =
      ∑ m : M, (labeledHomFinset H (fun i j u v ↦ cols i j u v = m) U).card := by
  classical
  rw [monoPatternFinset_eq_biUnion, Finset.card_biUnion]
  intro m₁ _ m₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_labeledHomFinset] at hv₁ hv₂
  obtain ⟨e, he⟩ := Finset.card_pos.mp hH
  rcases e with ⟨i₀, j₀⟩
  have hadj : H.Adj i₀ j₀ := by simpa [mem_edgeFinset] using he
  exact hne ((hv₁.2 i₀ j₀ hadj).symm.trans (hv₂.2 i₀ j₀ hadj))

/-- When `H` has no edges and `M` is nonempty, every tuple in `∏_i U_i` is trivially monochromatic,
so `(monoPatternFinset H cols U).card = ∏ i, #(U i)`. -/
theorem card_monoPatternFinset_eq_prod_of_card_edgeFinset_eq_zero {k : ℕ} {V : Fin k → Type*}
    {M : Type*} [Fintype M] [Nonempty M] (H : SimpleGraph (Fin k)) [Fintype H.edgeSet]
    (hH : #H.edgeFinset = 0) (cols : ∀ i j : Fin k, V i → V j → M)
    (U : ∀ i : Fin k, Finset (V i)) :
    (monoPatternFinset H cols U).card = ∏ i : Fin k, #(U i) := by
  classical
  have hE0 : H.edgeFinset = ∅ := Finset.card_eq_zero.mp hH
  have hnot_adj : ∀ i j, ¬ H.Adj i j := by
    intro i j hij
    have hmem : s(i, j) ∈ H.edgeFinset := mem_edgeFinset.mpr hij
    rw [hE0] at hmem
    exact Finset.notMem_empty _ hmem
  have heq : monoPatternFinset H cols U = Fintype.piFinset U := by
    ext v
    simp only [mem_monoPatternFinset, Fintype.mem_piFinset, and_iff_left_iff_imp]
    intro _
    exact ⟨Classical.arbitrary M, fun i j hij ↦ absurd hij (hnot_adj i j)⟩
  rw [heq, Fintype.card_piFinset]

/-- **Monochromatic pattern counting lemma in `k`-partite expander colorings**: if `M` is nonempty,
`H : SimpleGraph (Fin k)` has at least one edge, and `cols` is a symmetric `k`-partite
`η`-expander coloring on parts of equal size `N`, then for any subsets `U i ⊆ V i`,
`|(monoPatternFinset H cols U).card - |M| ^ (1 - |E(H)|) * ∏_i |U_i|| ≤
  3 * η * |E(H)| * |M| * N ^ k`. -/
theorem abs_card_monoPatternFinset_sub_le {k N : ℕ} {V : Fin k → Type*} {M : Type*}
    [∀ i, Fintype (V i)] [Fintype M] [Nonempty M]
    (hcard : ∀ i : Fin k, Fintype.card (V i) = N)
    (H : SimpleGraph (Fin k)) [Fintype H.edgeSet] (hH : 1 ≤ #H.edgeFinset)
    (cols : ∀ i j : Fin k, V i → V j → M)
    (hcols_symm : ∀ i j x y, H.Adj i j → cols i j x y = cols j i y x)
    {η : ℝ} (hη : 0 ≤ η) (hcols : IsKPartiteExpanderColoring cols η)
    (U : ∀ i : Fin k, Finset (V i)) :
    |(monoPatternFinset H cols U).card -
        (Fintype.card M : ℝ) ^ (1 - (#H.edgeFinset : ℤ)) *
          ∏ i : Fin k, (#(U i) : ℝ)| ≤
      3 * η * (#H.edgeFinset : ℝ) * (Fintype.card M : ℝ) * (N : ℝ) ^ k := by
  classical
  have hM_pos : 0 < Fintype.card M := Fintype.card_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM_pos) with hM1 | hM2
  · have hM1' : Fintype.card M = 1 := hM1.symm
    have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp hM1'.le
    have huniv : monoPatternFinset H cols U = Fintype.piFinset U := by
      ext v
      simp only [mem_monoPatternFinset, Fintype.mem_piFinset, and_iff_left_iff_imp]
      intro _
      exact ⟨Classical.arbitrary M, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    rw [huniv, Fintype.card_piFinset, Nat.cast_prod, hM1', Nat.cast_one, one_zpow, one_mul,
      sub_self, abs_zero]
    positivity
  · have hM2' : 2 ≤ Fintype.card M := hM2
    let q : ℝ := (Fintype.card M : ℝ)
    let p : ℝ := q⁻¹
    have hq_ge : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hM2'
    have hq_pos : 0 < q := by linarith
    have hp₀ : 0 ≤ p := inv_nonneg.mpr hq_pos.le
    have hp_half : p ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ zero_lt_two hq_ge
    have hpow_id : q ^ (1 - (#H.edgeFinset : ℤ)) = q * p ^ (#H.edgeFinset) := by
      rw [sub_eq_add_neg, zpow_add₀ hq_pos.ne', zpow_one, zpow_neg, zpow_natCast, inv_pow]
    have hsum_card :
        ((monoPatternFinset H cols U).card : ℝ) =
          ∑ m : M, ((labeledHomFinset H (fun i j u v ↦ cols i j u v = m) U).card : ℝ) := by
      exact_mod_cast card_monoPatternFinset_eq_sum H hH cols U
    have hsum_exp :
        q ^ (1 - (#H.edgeFinset : ℤ)) * ∏ i : Fin k, (#(U i) : ℝ) =
          ∑ _m : M, (p ^ (#H.edgeFinset) * ∏ i : Fin k, (#(U i) : ℝ)) := by
      rw [hpow_id, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [q]; ring
    rw [show (Fintype.card M : ℝ) = q from rfl, hsum_card, hsum_exp, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heach : ∀ m : M,
        |((labeledHomFinset H (fun i j u v ↦ cols i j u v = m) U).card : ℝ) -
            p ^ (#H.edgeFinset) * ∏ i : Fin k, (#(U i) : ℝ)| ≤
          3 * η * (#H.edgeFinset : ℝ) * (N : ℝ) ^ k := by
      intro m
      refine abs_card_labeledHomFinset_sub_le_of_le_half hcard H
        (fun i j u v ↦ cols i j u v = m)
        (fun i j x y hij ↦ by rw [hcols_symm i j x y hij])
        hp₀ hp_half hη
        (fun i j hij ↦ hcols i j (H.ne_of_adj hij) m) U
    calc
      ∑ m : M,
          |((labeledHomFinset H (fun i j u v ↦ cols i j u v = m) U).card : ℝ) -
            p ^ (#H.edgeFinset) * ∏ i : Fin k, (#(U i) : ℝ)|
        ≤ ∑ _m : M, (3 * η * (#H.edgeFinset : ℝ) * (N : ℝ) ^ k) :=
          Finset.sum_le_sum fun m _ ↦ heach m
      _ = 3 * η * (#H.edgeFinset : ℝ) * q * (N : ℝ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp [q]; ring

end ExpanderColoringDefs

end SimpleGraph

namespace Finset

section DotProductDiscrepancy

variable {k : ℕ} {F : Type*} [Field F]

private lemma exists_nontrivial_addChar [Finite F] : ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  have := Fintype.ofFinite F
  have hcard : 1 < Fintype.card (AddChar F ℂ) := by
    rw [AddChar.card_eq]
    exact Fintype.one_lt_card
  exact Fintype.exists_ne_of_one_lt_card hcard 1

private lemma starRingEnd_addChar_apply [Finite F] (ψ : AddChar F ℂ) (a : F) :
    starRingEnd ℂ (ψ a) = ψ (-a) := by
  have hchar : 0 < ringChar F := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite F)
  rw [AddChar.starComp_apply hchar, AddChar.inv_apply', AddChar.map_neg_eq_inv]

private lemma norm_addChar_apply [Finite F] (ψ : AddChar F ℂ) (a : F) : ‖ψ a‖ = 1 := by
  have hsq : ((‖ψ a‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
    push_cast
    rw [← Complex.conj_mul', starRingEnd_addChar_apply, ← AddChar.map_add_eq_mul,
      neg_add_cancel, AddChar.map_zero_eq_one]
  have hsq_r : ‖ψ a‖ ^ 2 = 1 := Complex.ofReal_injective hsq
  nlinarith [norm_nonneg (ψ a)]

variable [Fintype F]

private lemma norm_sum_addChar_dotProduct_le {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) (X Y : Finset (Fin k → F)) {s : F} (hs : s ≠ 0) :
    ‖∑ x ∈ X, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y))‖ ≤
      (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ)) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let g : (Fin k → F) → ℂ := fun x ↦ ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y))
  have hterm (x : Fin k → F) :
      ((‖g x‖ ^ 2 : ℝ) : ℂ) =
        ∑ y₁ ∈ Y, ∑ y₂ ∈ Y, ψ ((s • (y₁ - y₂)) ⬝ᵥ x) := by
    push_cast
    rw [← Complex.mul_conj']
    have hconj : starRingEnd ℂ (g x) = ∑ y₂ ∈ Y, ψ (-(s * (x ⬝ᵥ y₂))) := by
      simp only [g, map_sum, starRingEnd_addChar_apply]
    rw [hconj]
    dsimp only [g]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [smul_dotProduct, sub_dotProduct, dotProduct_comm y₁ x, dotProduct_comm y₂ x, smul_eq_mul]
    ring
  have hcomplex :
      ((∑ x : Fin k → F, ‖g x‖ ^ 2 : ℝ) : ℂ) = (((#Y : ℝ) * q ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y₁; rw [Finset.sum_comm]
    have hdiag (y₁ y₂ : Fin k → F) :
        ∑ x : Fin k → F, ψ ((s • (y₁ - y₂)) ⬝ᵥ x) =
          if y₁ = y₂ then (Fintype.card F : ℂ) ^ k else 0 := by
      rw [AddChar.sum_apply_dotProduct hψ (s • (y₁ - y₂)), Fintype.card_fin]
      simp only [smul_eq_zero, sub_eq_zero, hs, false_or]
    simp_rw [hdiag]
    calc
      ∑ y₁ ∈ Y, ∑ y₂ ∈ Y, (if y₁ = y₂ then (Fintype.card F : ℂ) ^ k else 0)
        = ∑ _y₁ ∈ Y, (Fintype.card F : ℂ) ^ k :=
          Finset.sum_congr rfl fun y₁ hy₁ ↦ by
            rw [Finset.sum_ite_eq Y y₁, ite_eq_left_iff.mpr (fun h ↦ absurd hy₁ h)]
      _ = (#Y : ℂ) * (Fintype.card F : ℂ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((#Y : ℝ) * q ^ k : ℝ) : ℂ) := by
          simp [q]
  have hre : ∑ x : Fin k → F, ‖g x‖ ^ 2 = (#Y : ℝ) * q ^ k := by
    have h := congrArg Complex.re hcomplex
    simpa only [Complex.ofReal_re] using h
  have hnorm_sq : ‖∑ x ∈ X, g x‖ ^ 2 ≤ (#X : ℝ) * (#Y : ℝ) * q ^ k := by
    calc
      ‖∑ x ∈ X, g x‖ ^ 2 ≤ (∑ x ∈ X, ‖g x‖) ^ 2 := by gcongr; exact norm_sum_le X g
      _ ≤ (#X : ℝ) * ∑ x ∈ X, ‖g x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (#X : ℝ) * ∑ x : Fin k → F, ‖g x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg ‖g x‖) (Nat.cast_nonneg _)
      _ = (#X : ℝ) * (#Y : ℝ) * q ^ k := by rw [hre]; ring
  have hrhs_sq :
      (q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) ^ 2 =
        (#X : ℝ) * (#Y : ℝ) * q ^ k := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (q ^ _),
      ← Real.rpow_mul hq_pos.le]
    have hexp : ((k : ℝ) / 2) * (2 : ℕ) = ((k : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    ring
  have hnn : 0 ≤ q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ)) := by positivity
  nlinarith [sq_nonneg (‖∑ x ∈ X, g x‖ - q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ))),
    norm_nonneg (∑ x ∈ X, g x), hnorm_sq, hrhs_sq]

/-- **Lindsey-type inner-product discrepancy over finite fields**: for all `X, Y ⊆ Fin k → F`
and **every** target `v : F` (including `v = 0`),
`|#{(x, y) ∈ X × Y | x ⬝ᵥ y = v} - |X| * |Y| / |F|| ≤
  ((|F| - 1) / |F|) * |F| ^ (k / 2) * √(|X| * |Y|)`. -/
theorem abs_card_dotProduct_eq_sub_le [DecidableEq F]
    (X Y : Finset (Fin k → F)) (v : F) :
    |(#((X ×ˢ Y).filter fun p ↦ p.1 ⬝ᵥ p.2 = v) : ℝ) -
        (#X : ℝ) * (#Y : ℝ) / (Fintype.card F : ℝ)| ≤
      ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) *
        (Fintype.card F : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ)) := by
  obtain ⟨ψ, hψ_ne⟩ := exists_nontrivial_addChar (F := F)
  have hψ : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ_ne
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let Nv : ℕ := #((X ×ˢ Y).filter fun p ↦ p.1 ⬝ᵥ p.2 = v)
  have hcount :
      (Fintype.card F : ℂ) * (Nv : ℂ) =
        ∑ x ∈ X, ∑ y ∈ Y, ∑ s : F, ψ (s * (x ⬝ᵥ y - v)) := by
    have h1 :
        (∑ x ∈ X, ∑ y ∈ Y, ∑ s : F, ψ (s * (x ⬝ᵥ y - v))) =
          ∑ p ∈ X ×ˢ Y, if p.1 ⬝ᵥ p.2 = v then (Fintype.card F : ℂ) else 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [AddChar.sum_mulShift (ψ := ψ) (x ⬝ᵥ y - v) hψ]
      simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero]
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit :
      (∑ x ∈ X, ∑ y ∈ Y, ∑ s : F, ψ (s * (x ⬝ᵥ y - v))) =
        (#X : ℂ) * (#Y : ℂ) +
          ∑ s ∈ Finset.univ.erase (0 : F),
            ψ (-(s * v)) * ∑ x ∈ X, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y)) := by
    have hswap :
        (∑ x ∈ X, ∑ y ∈ Y, ∑ s : F, ψ (s * (x ⬝ᵥ y - v))) =
          ∑ s : F, ∑ x ∈ X, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y - v)) := by
      calc
        ∑ x ∈ X, ∑ y ∈ Y, ∑ s : F, ψ (s * (x ⬝ᵥ y - v))
          = ∑ x ∈ X, ∑ s : F, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y - v)) :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = ∑ s : F, ∑ x ∈ X, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y - v)) := Finset.sum_comm
    rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    congr 1
    · simp [Finset.sum_const, nsmul_eq_mul]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1; ring
  have hdiff_eq :
      ((q * (Nv : ℝ) - (#X : ℝ) * (#Y : ℝ) : ℝ) : ℂ) =
        ∑ s ∈ Finset.univ.erase (0 : F),
          ψ (-(s * v)) * ∑ x ∈ X, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y)) := by
    have hc : (Fintype.card F : ℂ) * (Nv : ℂ) - (#X : ℂ) * (#Y : ℂ) =
        ∑ s ∈ Finset.univ.erase (0 : F),
          ψ (-(s * v)) * ∑ x ∈ X, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y)) := by
      rw [hcount, hsplit]; ring
    simpa [q] using hc
  have hnorm_le :
      |q * (Nv : ℝ) - (#X : ℝ) * (#Y : ℝ)| ≤
        (q - 1) * (q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) := by
    have hnorm_eq : |q * (Nv : ℝ) - (#X : ℝ) * (#Y : ℝ)| =
        ‖∑ s ∈ Finset.univ.erase (0 : F),
          ψ (-(s * v)) * ∑ x ∈ X, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y))‖ := by
      rw [← hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    calc
      ‖∑ s ∈ Finset.univ.erase (0 : F),
          ψ (-(s * v)) * ∑ x ∈ X, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y))‖
        ≤ ∑ s ∈ Finset.univ.erase (0 : F),
            ‖ψ (-(s * v)) * ∑ x ∈ X, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y))‖ :=
          norm_sum_le _ _
      _ = ∑ s ∈ Finset.univ.erase (0 : F),
            ‖∑ x ∈ X, ∑ y ∈ Y, ψ (s * (x ⬝ᵥ y))‖ := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [norm_mul, norm_addChar_apply, one_mul]
      _ ≤ ∑ _s ∈ Finset.univ.erase (0 : F),
            (q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          exact norm_sum_addChar_dotProduct_le hψ X Y (Finset.mem_erase.mp hs).1
      _ = (q - 1) * (q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
            Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hdiv_lhs :
      |(Nv : ℝ) - (#X : ℝ) * (#Y : ℝ) / q| =
        |q * (Nv : ℝ) - (#X : ℝ) * (#Y : ℝ)| / q := by
    conv_rhs => arg 2; rw [← abs_of_pos hq_pos]
    rw [← abs_div]
    congr 1
    field_simp [hq_pos.ne']
  rw [show ((#((X ×ˢ Y).filter fun p ↦ p.1 ⬝ᵥ p.2 = v) : ℕ) : ℝ) = (Nv : ℝ) from rfl, hdiv_lhs]
  calc
    |q * (Nv : ℝ) - (#X : ℝ) * (#Y : ℝ)| / q
      ≤ (q - 1) * (q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) / q :=
        div_le_div_of_nonneg_right hnorm_le hq_pos.le
    _ = (q - 1) / q * q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ)) := by ring

end DotProductDiscrepancy

end Finset

namespace SimpleGraph

section DotProductExpanderColoring

/-- **Finite-field inner-product expander coloring**: for `2 ≤ k` and any finite field `F`, the
dot-product coloring `(x, y) ↦ x ⬝ᵥ y` on `Fin k → F` is an `η`-expander coloring with
`η = |F| ^ (-(k - 2) / 4)`. -/
theorem isExpanderColoring_dotProduct {k : ℕ} (_hk : 2 ≤ k) {F : Type*}
    [Field F] [Fintype F] :
    IsExpanderColoring (fun x y : Fin k → F ↦ x ⬝ᵥ y)
      ((Fintype.card F : ℝ) ^ (-(((k : ℝ) - 2) / 4))) := by
  classical
  rw [isExpanderColoring_iff]
  intro v
  rw [isBipartiteExpander_iff]
  intro X Y hX hY
  set q : ℝ := (Fintype.card F : ℝ)
  set η : ℝ := q ^ (-(((k : ℝ) - 2) / 4))
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hq_pos _
  have hcard_vec : (Fintype.card (Fin k → F) : ℝ) = q ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [hcard_vec] at hX hY
  have hsqrt_ge : η * q ^ k ≤ Real.sqrt ((#X : ℝ) * (#Y : ℝ)) := by
    rw [← Real.sqrt_sq (mul_nonneg hη_pos.le (pow_nonneg hq_pos.le k))]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact mul_le_mul hX hY (mul_nonneg hη_pos.le (pow_nonneg hq_pos.le k)) (Nat.cast_nonneg _)
  have hsq_id : Real.sqrt ((#X : ℝ) * (#Y : ℝ)) * Real.sqrt ((#X : ℝ) * (#Y : ℝ)) =
      (#X : ℝ) * (#Y : ℝ) :=
    Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hdisc := Finset.abs_card_dotProduct_eq_sub_le X Y v
  rw [← edgeCountBetweenRel_eq_card_filter (fun x y : Fin k → F ↦ x ⬝ᵥ y = v) X Y] at hdisc
  have hq_sub_le : (q - 1) / q ≤ 1 := by
    rw [div_le_one hq_pos]; linarith
  have hexp_id : η ^ 2 * q ^ k * q⁻¹ = q ^ ((k : ℝ) / 2) := by
    have hη_sq : η ^ 2 = q ^ (-(((k : ℝ) - 2) / 2)) := by
      dsimp [η]
      rw [← Real.rpow_natCast (q ^ _), ← Real.rpow_mul hq_pos.le]
      congr 1; push_cast; ring
    rw [hη_sq, ← Real.rpow_natCast q k, ← Real.rpow_neg_one q,
      ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1; ring
  calc
    |(edgeCountBetweenRel (fun x y : Fin k → F ↦ x ⬝ᵥ y = v) X Y : ℝ) -
        q⁻¹ * (#X : ℝ) * (#Y : ℝ)|
      = |(edgeCountBetweenRel (fun x y : Fin k → F ↦ x ⬝ᵥ y = v) X Y : ℝ) -
          (#X : ℝ) * (#Y : ℝ) / q| := by
        congr 2; ring
    _ ≤ (q - 1) / q * q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ)) := hdisc
    _ ≤ 1 * q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ)) := by
        gcongr
    _ = q ^ ((k : ℝ) / 2) * Real.sqrt ((#X : ℝ) * (#Y : ℝ)) := by rw [one_mul]
    _ = (η * q ^ k) * (η * q⁻¹ * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) := by
        rw [← hexp_id]; ring
    _ ≤ Real.sqrt ((#X : ℝ) * (#Y : ℝ)) * (η * q⁻¹ * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) :=
        mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)
    _ = η * (q⁻¹ * (#X : ℝ) * (#Y : ℝ)) := by
        calc
          Real.sqrt ((#X : ℝ) * (#Y : ℝ)) * (η * q⁻¹ * Real.sqrt ((#X : ℝ) * (#Y : ℝ)))
            = η * q⁻¹ * (Real.sqrt ((#X : ℝ) * (#Y : ℝ)) * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) := by
              ring
          _ = η * (q⁻¹ * (#X : ℝ) * (#Y : ℝ)) := by rw [hsq_id]; ring

end DotProductExpanderColoring

end SimpleGraph
