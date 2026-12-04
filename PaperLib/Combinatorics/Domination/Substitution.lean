module

public import PaperLib.Combinatorics.Domination.Join
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import PaperLib.Combinatorics.Domination.Packing
import PaperLib.Combinatorics.Domination.Product
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Domination Polynomials of Complete Graphs and Generalized Graph Substitutions

Reusable characterizations and polynomial identities for graph domination on complete graphs
$K_V = \top$, complete-graph and edgeless specializations of binary complete joins
(`SimpleGraph.join`), and generalized graph substitutions $Q[\{H_i\}]$ (`SimpleGraph.subst`) on
canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- **Complete graphs**: `SimpleGraph.isDominatingSet_top_iff`,
  `SimpleGraph.isDominatingSet_top_iff_nonempty`, `SimpleGraph.dominatingFinsets_top`,
  `SimpleGraph.dominationCount_top`, `SimpleGraph.dominationPolynomial_top`,
  `SimpleGraph.dominationPolynomial_top_eq_sum`.
- **Complete and edgeless join specializations**: `SimpleGraph.dominationPolynomial_top_join`,
  `SimpleGraph.dominationPolynomial_join_bot_bot`.
- **Generalized substitutions**: `SimpleGraph.isDominatingSet_subst_iff`,
  `SimpleGraph.isDominatingSet_subst_bot_iff`.
- **Witnesses**: `SimpleGraph.dominationPolynomial_top_fin_three`,
  `SimpleGraph.dominationPolynomial_join_bot_fin_two_three`,
  `SimpleGraph.exists_isDominatingSet_subst_bot_ne_univ`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Complete Graphs -/

section Top

variable {V : Type*}

/-- A vertex subset `S` dominates the complete graph `⊤` iff `S` is nonempty or `V` is empty. -/
theorem isDominatingSet_top_iff (S : Set V) :
    (⊤ : SimpleGraph V).IsDominatingSet S ↔ S.Nonempty ∨ IsEmpty V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases isEmpty_or_nonempty V with hV | ⟨⟨u⟩⟩
    · exact Or.inr hV
    · by_cases hu : u ∈ S
      · exact Or.inl ⟨u, hu⟩
      · obtain ⟨v, hv, _⟩ := h u hu
        exact Or.inl ⟨v, hv⟩
  · rintro (⟨v, hv⟩ | _) u hu
    · exact ⟨v, hv, Ne.symm fun h ↦ hu (h ▸ hv)⟩
    · exact isEmptyElim u

/-- On a nonempty vertex type `V`, a subset `S` dominates `⊤` iff `S` is nonempty. -/
@[simp]
theorem isDominatingSet_top_iff_nonempty [Nonempty V] (S : Set V) :
    (⊤ : SimpleGraph V).IsDominatingSet S ↔ S.Nonempty := by
  simp [isDominatingSet_top_iff, not_isEmpty_of_nonempty]

/-- The dominating finsets of a finite nonempty complete graph are all nonempty finsets. -/
@[simp]
theorem dominatingFinsets_top [Fintype V] [DecidableEq V] [Nonempty V] :
    (⊤ : SimpleGraph V).dominatingFinsets = Finset.univ.erase ∅ := by
  ext S
  simp [Finset.nonempty_iff_ne_empty]

/-- For a finite nonempty vertex type `V`, `d(⊤, i)` equals `0` at `i = 0` and `C(|V|, i)` for
`i ≥ 1`. -/
theorem dominationCount_top [Fintype V] [Nonempty V] (i : ℕ) :
    (⊤ : SimpleGraph V).dominationCount i = if i = 0 then 0 else (Fintype.card V).choose i := by
  classical
  split_ifs with hi
  · subst hi; exact (⊤ : SimpleGraph V).dominationCount_zero_of_nonempty
  · rw [dominationCount_def, ← Fintype.card_coe, ← Finset.card_univ (α := V),
      ← Finset.card_powersetCard, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          ((⊤ : SimpleGraph V).mem_dominatingSetsOfCard i S.1).mp S.2 |>.2⟩⟩
        invFun := fun S ↦ ⟨S.1, ((⊤ : SimpleGraph V).mem_dominatingSetsOfCard i S.1).mpr
          ⟨by simp [Finset.card_pos.mp ((Finset.mem_powersetCard.mp S.2).2 ▸
            Nat.pos_of_ne_zero hi)], (Finset.mem_powersetCard.mp S.2).2⟩⟩
        left_inv := fun S ↦ Subtype.ext rfl
        right_inv := fun S ↦ Subtype.ext rfl }

private lemma sum_nonempty_finsets_X_pow {V : Type*} [Fintype V] [DecidableEq V] :
    ∑ S ∈ (Finset.univ : Finset (Finset V)).erase ∅, (Polynomial.X : Polynomial ℤ) ^ S.card =
      (1 + Polynomial.X) ^ Fintype.card V - 1 := by
  classical
  have hsum : ∑ S ∈ (Finset.univ : Finset (Finset V)), (Polynomial.X : Polynomial ℤ) ^ S.card =
      (1 + Polynomial.X) ^ Fintype.card V := by
    calc ∑ S ∈ (Finset.univ : Finset (Finset V)), (Polynomial.X : Polynomial ℤ) ^ S.card
        = ∑ i ∈ Finset.range (Fintype.card V + 1),
            ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ S.card = i),
              (Polynomial.X : Polynomial ℤ) ^ S.card :=
          (Finset.sum_fiberwise_of_maps_to (fun S _ ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)) _).symm
      _ = ∑ i ∈ Finset.range (Fintype.card V + 1),
            (Polynomial.X : Polynomial ℤ) ^ i * ((Fintype.card V).choose i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfilt : (Finset.univ : Finset (Finset V)).filter (fun S ↦ S.card = i) =
              Finset.powersetCard i Finset.univ := by
            ext S; simp
          rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
            Finset.sum_const, hfilt, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
            mul_comm]
      _ = (1 + Polynomial.X) ^ Fintype.card V := by
          rw [add_comm 1 Polynomial.X, add_pow]
          simp
  rw [← Finset.add_sum_erase Finset.univ (fun S : Finset V ↦ (Polynomial.X : Polynomial ℤ) ^ S.card)
    (Finset.mem_univ ∅), Finset.card_empty, pow_zero] at hsum
  exact eq_sub_of_add_eq' hsum

/-- The domination polynomial of a finite nonempty complete graph is `(1 + X) ^ |V| - 1`. -/
theorem dominationPolynomial_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).dominationPolynomial = (1 + Polynomial.X) ^ Fintype.card V - 1 := by
  classical
  rw [dominationPolynomial_eq_sum_dominatingFinsets, dominatingFinsets_top,
    sum_nonempty_finsets_X_pow]

/-- Binomial sum expansion of the domination polynomial of a finite nonempty complete graph. -/
theorem dominationPolynomial_top_eq_sum [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).dominationPolynomial =
      ∑ i ∈ Finset.Icc 1 (Fintype.card V),
        Polynomial.C (((Fintype.card V).choose i : ℕ) : ℤ) * Polynomial.X ^ i := by
  rw [dominationPolynomial_def, dominationNumber_top]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
  simp [dominationCount_top i, hi0]

end Top

/-! ### 2. Complete and Edgeless Join Specializations -/

section JoinSpecializations

variable {V W : Type*}

/-- Domination polynomial of the join of a complete graph and a nonempty graph `H`:
$D(K_V \vee H, x) = (1 + x)^{|V| + |W|} - (1 + x)^{|W|} + D(H, x)$. -/
theorem dominationPolynomial_top_join [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (H : SimpleGraph W) :
    ((⊤ : SimpleGraph V).join H).dominationPolynomial =
      (1 + Polynomial.X) ^ (Fintype.card V + Fintype.card W) -
        (1 + Polynomial.X) ^ Fintype.card W + H.dominationPolynomial := by
  rw [dominationPolynomial_join, dominationPolynomial_top, pow_add]
  ring

/-- Domination polynomial of the complete bipartite graph $\overline{K_V} \vee \overline{K_W}$
for finite nonempty `V` and `W`. -/
theorem dominationPolynomial_join_bot_bot [Fintype V] [Fintype W] [Nonempty V] [Nonempty W] :
    ((⊥ : SimpleGraph V).join (⊥ : SimpleGraph W)).dominationPolynomial =
      ((1 + Polynomial.X) ^ Fintype.card V - 1) * ((1 + Polynomial.X) ^ Fintype.card W - 1) +
        Polynomial.X ^ Fintype.card V + Polynomial.X ^ Fintype.card W := by
  rw [dominationPolynomial_join, dominationPolynomial_bot, dominationPolynomial_bot]

end JoinSpecializations

/-! ### 3. Generalized Join / Graph Substitution -/

section Subst

variable {I : Type*} {W : I → Type*}

/-- A subset `S` dominates the graph substitution `Q.subst H` iff every fiber `i` either has an
adjacent fiber `j` (`Q.Adj i j`) meeting `S`, or has its own fiber preimage dominating `H i`. -/
theorem isDominatingSet_subst_iff (Q : SimpleGraph I) (H : ∀ i, SimpleGraph (W i))
    (S : Set (Σ i, W i)) :
    (Q.subst H).IsDominatingSet S ↔
      ∀ i, (∃ j, Q.Adj i j ∧ (Sigma.mk j ⁻¹' S).Nonempty) ∨
        (H i).IsDominatingSet (Sigma.mk i ⁻¹' S) := by
  constructor
  · intro h i
    by_cases hex : ∃ j, Q.Adj i j ∧ (Sigma.mk j ⁻¹' S).Nonempty
    · exact Or.inl hex
    · refine Or.inr fun u hu ↦ ?_
      obtain ⟨⟨j, v⟩, hv, hadj⟩ := h ⟨i, u⟩ hu
      rcases eq_or_ne i j with rfl | hij
      · exact ⟨v, hv, (subst_adj_mk_same).mp hadj⟩
      · exact False.elim (hex ⟨j, (subst_adj_mk_of_ne hij).mp hadj, ⟨v, hv⟩⟩)
  · intro h ⟨i, u⟩ hu
    rcases h i with ⟨j, hadjQ, ⟨v, hv⟩⟩ | hHi
    · have hij : i ≠ j := Q.ne_of_adj hadjQ
      exact ⟨⟨j, v⟩, hv, (subst_adj_mk_of_ne hij).mpr hadjQ⟩
    · obtain ⟨v, hv, hadjH⟩ := hHi u hu
      exact ⟨⟨i, v⟩, hv, subst_adj_mk_same.mpr hadjH⟩

/-- Specialization of `isDominatingSet_subst_iff` to edgeless fibers `H i = ⊥` (generalized join
of null graphs along `Q`). -/
theorem isDominatingSet_subst_bot_iff (Q : SimpleGraph I) (S : Set (Σ i, W i)) :
    (Q.subst (fun i ↦ (⊥ : SimpleGraph (W i)))).IsDominatingSet S ↔
      ∀ i, (∃ j, Q.Adj i j ∧ (Sigma.mk j ⁻¹' S).Nonempty) ∨ Sigma.mk i ⁻¹' S = Set.univ := by
  refine (isDominatingSet_subst_iff Q _ S).trans (forall_congr' fun i ↦ or_congr_right ?_)
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun u ↦ ?_, fun h ↦ h ▸ isDominatingSet_univ _⟩
  by_contra hu
  obtain ⟨_, _, hadj⟩ := h u hu
  exact (bot_adj _ _).mp hadj

end Subst

/-! ### 4. Nontrivial Witnesses and Sharpness -/

section Witnesses

/-- Nontrivial witness for `dominationPolynomial_top`: $D(K_3, x) = x^3 + 3x^2 + 3x$. -/
theorem dominationPolynomial_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).dominationPolynomial =
      Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X := by
  rw [dominationPolynomial_top, Fintype.card_fin]
  ring

/-- Nontrivial witness for `dominationPolynomial_join_bot_bot`:
$D(K_{2,3}, x) = x^5 + 5x^4 + 10x^3 + 7x^2$. -/
theorem dominationPolynomial_join_bot_fin_two_three :
    ((⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3))).dominationPolynomial =
      Polynomial.X ^ 5 + 5 * Polynomial.X ^ 4 + 10 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 := by
  rw [dominationPolynomial_join_bot_bot, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Sharpness witness for `isDominatingSet_subst_bot_iff`: along `Q = ⊤` on `Fin 2` with
edgeless singleton fibers `W i = Fin 1`, the single vertex `{⟨0, 0⟩}` dominates the substitution
graph even though fiber `1` has empty preimage (`≠ Set.univ`). -/
theorem exists_isDominatingSet_subst_bot_ne_univ :
    ∃ (S : Set (Σ _ : Fin 2, Fin 1)),
      ((⊤ : SimpleGraph (Fin 2)).subst (fun _ ↦ (⊥ : SimpleGraph (Fin 1)))).IsDominatingSet S ∧
        ¬ ∀ i : Fin 2, Sigma.mk i ⁻¹' S = Set.univ := by
  refine ⟨{⟨0, 0⟩}, (isDominatingSet_subst_bot_iff _ _).mpr fun i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · right
      ext u
      fin_cases u
      simp
    · left
      exact ⟨0, by decide, ⟨0, rfl⟩⟩
  · have h1 := Set.ext_iff.mp (h 1) 0
    simp at h1

end Witnesses

end SimpleGraph
