module

public import PaperLib.Combinatorics.Grid.ToroidalRect

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Planar Winding Maslov Grading and Relative Rectangle Difference Formulas

This module defines the planar northeast winding pair counts and the combinatorial Maslov grading
`Combinatorics.Grid.markingMaslov` of a toroidal grid state `x` relative to a marking permutation
`P`, proves coordinate-transpose, $180^\circ$-rotation, and simultaneous cyclic-translation
identities, and establishes the relative Maslov and doubled Alexander difference formulas across
single and composable two-step toroidal rectangles.

## Main declarations

- `Combinatorics.Grid.statePairCount`, `Combinatorics.Grid.stateMarkingCount`,
  `Combinatorics.Grid.markingStateCount`: planar northeast pair counts between grid states and
  marking permutations on `Fin n`.
- `Combinatorics.Grid.markingMaslov`: planar winding Maslov grading $M_P(x) \in \mathbb{Z}$ of a
  grid state `x` relative to a marking permutation `P`.
- `Combinatorics.Grid.markingMaslov_symm`, `Combinatorics.Grid.markingMaslov_shiftPerm`:
  coordinate-transpose and simultaneous toroidal cyclic-shift invariance of `markingMaslov`.
- `Combinatorics.Grid.markingMaslov_src_sub_dst`,
  `Combinatorics.Grid.markingMaslov_src_sub_dst_of_isEmpty`: relative Maslov difference formula
  $M_P(x) - M_P(y) = 1 - 2 n_P(r) + 2 \,\mathrm{int}(r, x)$ across any toroidal rectangle `r` and
  its empty-rectangle specialization.
- `Combinatorics.Grid.markingMaslov_diff_sub_diff`,
  `Combinatorics.Grid.markingMaslov_src_sub_dst_two_step`,
  `Combinatorics.Grid.markingMaslov_diff_sub_diff_two_step`: doubled Alexander difference formula
  $(M_O(x) - M_X(x)) - (M_O(y) - M_X(y)) = 2 (n_X(r) - n_O(r))$ and two-step telescoping formulas.
-/

@[expose] public section

namespace Combinatorics.Grid

section MarkingMaslov

/-- Planar northeast pair count $\mathcal{I}(x, y)$ between two grid states `x` and `y`: the number
of column pairs `(c₁, c₂)` in `Fin n × Fin n` with `c₁.val < c₂.val` and `(x c₁).val < (y c₂).val`.
-/
def statePairCount {n : ℕ} (x y : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val < p.2.val ∧ (x p.1).val < (y p.2).val).card

/-- Definitional expansion of `Combinatorics.Grid.statePairCount`. -/
lemma statePairCount_def {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    statePairCount x y =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1.val < p.2.val ∧ (x p.1).val < (y p.2).val).card := rfl

/-- Double-sum expression for `Combinatorics.Grid.statePairCount` over `ℕ`. -/
lemma statePairCount_eq_sum_nat {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    statePairCount x y =
      ∑ c₁ : Fin n, ∑ c₂ : Fin n,
        if c₁.val < c₂.val ∧ (x c₁).val < (y c₂).val then 1 else 0 := by
  rw [statePairCount_def, Finset.card_filter, Fintype.sum_prod_type]

/-- Double-sum expression for `Combinatorics.Grid.statePairCount` cast to `ℤ`. -/
lemma statePairCount_eq_sum {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    (statePairCount x y : ℤ) =
      ∑ c₁ : Fin n, ∑ c₂ : Fin n,
        if c₁.val < c₂.val ∧ (x c₁).val < (y c₂).val then (1 : ℤ) else 0 := by
  rw [statePairCount_eq_sum_nat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> rfl

/-- On `Fin 0`, `Combinatorics.Grid.statePairCount` vanishes. -/
@[simp, grind =] lemma statePairCount_finZero (x y : Equiv.Perm (Fin 0)) :
    statePairCount x y = 0 := by
  simp [statePairCount_def]

/-- On `Fin 1`, `Combinatorics.Grid.statePairCount` vanishes since there are no strictly ordered
column pairs. -/
@[simp, grind =] lemma statePairCount_finOne (x y : Equiv.Perm (Fin 1)) :
    statePairCount x y = 0 := by
  rw [statePairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ _ ⟨hlt, _⟩
  omega

/-- The order-reversing permutation `Fin.revPerm` has zero northeast self-pairs. -/
@[simp, grind =] lemma statePairCount_revPerm_self (n : ℕ) :
    statePairCount (Fin.revPerm : Equiv.Perm (Fin n)) Fin.revPerm = 0 := by
  rw [statePairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨c₁, c₂⟩ _ ⟨hc, hr⟩
  dsimp only at hc hr
  rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_rev] at hr
  have := c₁.isLt; have := c₂.isLt
  omega

/-- On the identity grid state `1 : Equiv.Perm (Fin n)`, twice `statePairCount 1 1` plus `n`
equals `n * n`. -/
lemma two_mul_statePairCount_one_add (n : ℕ) :
    2 * statePairCount (1 : Equiv.Perm (Fin n)) 1 + n = n * n := by
  have h1 : statePairCount (1 : Equiv.Perm (Fin n)) 1 =
      ∑ c₁ : Fin n, ∑ c₂ : Fin n, if c₁.val < c₂.val then 1 else 0 := by
    rw [statePairCount_eq_sum_nat]
    refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
    simp only [Equiv.Perm.coe_one, id_eq, and_self]
  have htot : (∑ c₁ : Fin n, ∑ c₂ : Fin n, if c₁.val < c₂.val then 1 else 0) +
      (∑ c₁ : Fin n, ∑ c₂ : Fin n, if c₂.val < c₁.val then 1 else 0) +
      (∑ c₁ : Fin n, ∑ c₂ : Fin n, if c₁ = c₂ then 1 else 0) = n * n := by
    have hpt : ∀ c₁ c₂ : Fin n,
        (if c₁.val < c₂.val then 1 else 0) + (if c₂.val < c₁.val then 1 else 0) +
          (if c₁ = c₂ then 1 else 0) = 1 := fun c₁ c₂ ↦ by
      simp only [Fin.ext_iff]; split_ifs <;> omega
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hpt]
    simp
  rw [Finset.sum_comm (f := fun c₁ c₂ : Fin n ↦ if c₂.val < c₁.val then 1 else 0)] at htot
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at htot
  rw [h1]
  omega

/-- Planar state-to-marking pair count $\mathcal{I}_{\le}(x, P)$: the number of pairs `(c₁, c₂)`
in `Fin n × Fin n` with `c₁.val ≤ c₂.val` and `(x c₁).val ≤ (P c₂).val`, placing state points at
`(c, x c)` and markings at `(c + 1/2, P c + 1/2)`. -/
def stateMarkingCount {n : ℕ} (x P : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val ≤ p.2.val ∧ (x p.1).val ≤ (P p.2).val).card

/-- Definitional expansion of `Combinatorics.Grid.stateMarkingCount`. -/
lemma stateMarkingCount_def {n : ℕ} (x P : Equiv.Perm (Fin n)) :
    stateMarkingCount x P =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1.val ≤ p.2.val ∧ (x p.1).val ≤ (P p.2).val).card := rfl

/-- Planar marking-to-state pair count $\mathcal{I}_{<}(P, x)$: the number of pairs `(c₁, c₂)` in
`Fin n × Fin n` with `c₁.val < c₂.val` and `(P c₁).val < (x c₂).val`. -/
def markingStateCount {n : ℕ} (P x : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val < p.2.val ∧ (P p.1).val < (x p.2).val).card

/-- Definitional expansion of `Combinatorics.Grid.markingStateCount`. -/
lemma markingStateCount_def {n : ℕ} (P x : Equiv.Perm (Fin n)) :
    markingStateCount P x =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1.val < p.2.val ∧ (P p.1).val < (x p.2).val).card := rfl

/-- `Combinatorics.Grid.markingStateCount` coincides identically with
`Combinatorics.Grid.statePairCount`. -/
@[simp, grind =] lemma markingStateCount_eq_statePairCount {n : ℕ} (P x : Equiv.Perm (Fin n)) :
    markingStateCount P x = statePairCount P x := rfl

/-- Integer-cast duality between non-strict state-to-marking pairs and strict marking-to-state
pairs: `(stateMarkingCount x P : ℤ) = (statePairCount P x : ℤ) + n`. -/
lemma stateMarkingCount_cast_int {n : ℕ} (x P : Equiv.Perm (Fin n)) :
    (stateMarkingCount x P : ℤ) = (statePairCount P x : ℤ) + n := by
  rw [stateMarkingCount_def, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type,
    statePairCount_eq_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm (f := fun c₁ c₂ : Fin n ↦
    if c₁.val < c₂.val ∧ (P c₁).val < (x c₂).val then (1 : ℤ) else 0)]
  have hpt : ∀ c₁ c₂ : Fin n,
      (if c₁.val ≤ c₂.val ∧ (x c₁).val ≤ (P c₂).val then (1 : ℤ) else 0) -
      (if c₂.val < c₁.val ∧ (P c₂).val < (x c₁).val then (1 : ℤ) else 0) =
      (if c₁.val ≤ c₂.val then (1 : ℤ) else 0) +
        (if (x c₁).val ≤ (P c₂).val then 1 else 0) - 1 :=
    fun c₁ c₂ ↦ by split_ifs <;> omega
  have hdiff : (∑ c₁ : Fin n, ∑ c₂ : Fin n,
      if c₁.val ≤ c₂.val ∧ (x c₁).val ≤ (P c₂).val then (1 : ℤ) else 0) -
      (∑ c₁ : Fin n, ∑ c₂ : Fin n,
        if c₂.val < c₁.val ∧ (P c₂).val < (x c₁).val then (1 : ℤ) else 0) =
      (∑ c₁ : Fin n, ∑ c₂ : Fin n, if c₁.val ≤ c₂.val then (1 : ℤ) else 0) +
      (∑ c₁ : Fin n, ∑ c₂ : Fin n, if (x c₁).val ≤ (P c₂).val then (1 : ℤ) else 0) -
      (n : ℤ) * n := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
  have hperm : (∑ c₁ : Fin n, ∑ c₂ : Fin n, if (x c₁).val ≤ (P c₂).val then (1 : ℤ) else 0) =
      ∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁.val ≤ r₂.val then (1 : ℤ) else 0 := by
    rw [Equiv.sum_comp x (fun r₁ ↦ ∑ c₂ : Fin n, if r₁.val ≤ (P c₂).val then (1 : ℤ) else 0)]
    exact Finset.sum_congr rfl fun r₁ _ ↦
      Equiv.sum_comp P (fun r₂ ↦ if r₁.val ≤ r₂.val then (1 : ℤ) else 0)
  have htri : 2 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁.val ≤ r₂.val then (1 : ℤ) else 0) =
      (n : ℤ) * n + n := by
    have hsym : (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁.val ≤ r₂.val then (1 : ℤ) else 0) +
        (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₂.val ≤ r₁.val then (1 : ℤ) else 0) =
        (n : ℤ) * n + ∑ _ : Fin n, (1 : ℤ) := by
      have hp2 : ∀ r₁ r₂ : Fin n,
          (if r₁.val ≤ r₂.val then (1 : ℤ) else 0) + (if r₂.val ≤ r₁.val then (1 : ℤ) else 0) =
          1 + if r₁ = r₂ then 1 else 0 := fun r₁ r₂ ↦ by
        simp only [Fin.ext_iff]; split_ifs <;> omega
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib, hp2, Finset.sum_add_distrib]; simp
    rw [Finset.sum_comm (f := fun r₁ r₂ : Fin n ↦ if r₂.val ≤ r₁.val then (1 : ℤ) else 0)] at hsym
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsym
    omega
  omega

/-- Duality between non-strict state-to-marking pairs and strict marking-to-state pairs:
`stateMarkingCount x P = statePairCount P x + n`. -/
@[simp, grind =] lemma stateMarkingCount_eq_statePairCount_add {n : ℕ}
    (x P : Equiv.Perm (Fin n)) :
    stateMarkingCount x P = statePairCount P x + n := by
  exact_mod_cast stateMarkingCount_cast_int x P

/-- The Maslov grading $M_P(x)$ of a toroidal grid state `x` relative to a marking permutation `P`,
defined via the planar northeast winding pairing
$\mathcal{I}(x, x) - \mathcal{I}_{\le}(x, P) - \mathcal{I}_{<}(P, x) + \mathcal{I}(P, P) + 1$. -/
def markingMaslov {n : ℕ} (P x : Equiv.Perm (Fin n)) : ℤ :=
  (statePairCount x x : ℤ) - (stateMarkingCount x P : ℤ) - (markingStateCount P x : ℤ) +
    (statePairCount P P : ℤ) + 1

/-- Definitional expansion of `Combinatorics.Grid.markingMaslov`. -/
lemma markingMaslov_def {n : ℕ} (P x : Equiv.Perm (Fin n)) :
    markingMaslov P x =
      (statePairCount x x : ℤ) - (stateMarkingCount x P : ℤ) - (markingStateCount P x : ℤ) +
        (statePairCount P P : ℤ) + 1 := rfl

/-- Reduced strict-pair expression for `Combinatorics.Grid.markingMaslov`:
$M_P(x) = \mathcal{I}(x, x) - 2\mathcal{I}(P, x) + \mathcal{I}(P, P) - n + 1$. -/
lemma markingMaslov_eq {n : ℕ} (P x : Equiv.Perm (Fin n)) :
    markingMaslov P x = (statePairCount x x : ℤ) - 2 * (statePairCount P x : ℤ) +
      (statePairCount P P : ℤ) - n + 1 := by
  rw [markingMaslov_def, stateMarkingCount_cast_int, markingStateCount_eq_statePairCount]
  ring

/-- Coordinate-transpose invariance of `Combinatorics.Grid.statePairCount`. -/
@[simp, grind =] lemma statePairCount_symm {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    statePairCount x.symm y.symm = statePairCount x y := by
  rw [statePairCount_def, statePairCount_def]
  rw [← Finset.card_map (Equiv.prodCongr x.symm y.symm).toEmbedding]
  congr 1; ext ⟨r₁, r₂⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.symm_apply_apply]
  exact and_comm

/-- Coordinate-transpose invariance of `Combinatorics.Grid.stateMarkingCount`. -/
lemma stateMarkingCount_symm {n : ℕ} (x P : Equiv.Perm (Fin n)) :
    stateMarkingCount x.symm P.symm = stateMarkingCount x P := by
  simp

/-- Coordinate-transpose invariance of `Combinatorics.Grid.markingStateCount`. -/
lemma markingStateCount_symm {n : ℕ} (P x : Equiv.Perm (Fin n)) :
    markingStateCount P.symm x.symm = markingStateCount P x := by
  simp

/-- Simultaneous $180^\circ$ grid rotation `revPermState` swaps the two arguments of
`Combinatorics.Grid.statePairCount`. -/
@[simp, grind =] lemma statePairCount_revPermState {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    statePairCount (revPermState x) (revPermState y) = statePairCount y x := by
  rw [statePairCount_eq_sum_nat, statePairCount_eq_sum_nat]
  rw [← Equiv.sum_comp Fin.revPerm fun c₁ ↦ ∑ c₂ : Fin n,
    if c₁.val < c₂.val ∧ (revPermState x c₁).val < (revPermState y c₂).val then 1 else 0]
  have hinner : ∀ c₁ : Fin n,
      (∑ c₂ : Fin n,
        if (Fin.revPerm c₁).val < c₂.val ∧
          (revPermState x (Fin.revPerm c₁)).val < (revPermState y c₂).val then 1 else 0) =
      ∑ c₂ : Fin n, if c₂.val < c₁.val ∧ (y c₂).val < (x c₁).val then 1 else 0 := fun c₁ ↦ by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    simp only [Fin.revPerm_apply, revPermState_apply, Fin.rev_rev, Fin.val_rev]
    have := c₁.isLt; have := c₂.isLt; have := (x c₁).isLt; have := (y c₂).isLt
    split_ifs <;> omega
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Coordinate-transpose invariance of `Combinatorics.Grid.markingMaslov`. -/
@[simp, grind =] lemma markingMaslov_symm {n : ℕ} (P x : Equiv.Perm (Fin n)) :
    markingMaslov P.symm x.symm = markingMaslov P x := by
  simp [markingMaslov_eq]

private lemma sum_perm_lt_val {m : ℕ} (q : Equiv.Perm (Fin (m + 1))) (r₀ : Fin (m + 1)) :
    (∑ k : Fin (m + 1), if (q k).val < r₀.val then (1 : ℤ) else 0) = r₀.val := by
  rw [Equiv.sum_comp q (fun r : Fin (m + 1) ↦ if r.val < r₀.val then (1 : ℤ) else 0)]
  have heq : (Finset.univ.filter fun j : Fin (m + 1) ↦ j.val < r₀.val).card = r₀.val := by
    have hm : (Finset.univ.filter fun j : Fin (m + 1) ↦ j.val < r₀.val) =
        (Finset.range r₀.val).attach.map
          ⟨fun x ↦ ⟨x.1, Nat.lt_trans (Finset.mem_range.mp x.2) r₀.isLt⟩,
            fun x y h ↦ Subtype.ext (Fin.mk.inj_iff.mp h)⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hj ↦ ⟨j.val, hj, rfl⟩, fun ⟨v, hv, hjv⟩ ↦ hjv ▸ hv⟩
    rw [hm, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [Finset.card_filter] at heq
  have hcast : ((∑ x : Fin (m + 1), if x.val < r₀.val then 1 else 0 : ℕ) : ℤ) = r₀.val :=
    congrArg Nat.cast heq
  rw [Nat.cast_sum] at hcast; simpa [Nat.cast_ite] using hcast

private lemma sum_perm_gt_val {m : ℕ} (q : Equiv.Perm (Fin (m + 1))) (r₀ : Fin (m + 1)) :
    (∑ k : Fin (m + 1), if r₀.val < (q k).val then (1 : ℤ) else 0) = (m : ℤ) - r₀.val := by
  have htot : (∑ k : Fin (m + 1),
      ((if (q k).val < r₀.val then (1 : ℤ) else 0) + (if q k = r₀ then 1 else 0) +
       (if r₀.val < (q k).val then 1 else 0))) = m + 1 := by
    rw [Finset.sum_congr rfl fun k _ ↦ show
      (if (q k).val < r₀.val then (1 : ℤ) else 0) + (if q k = r₀ then 1 else 0) +
        (if r₀.val < (q k).val then 1 else 0) = 1 by simp only [Fin.ext_iff]; split_ifs <;> omega]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_perm_lt_val] at htot
  have heq : (∑ k : Fin (m + 1), if q k = r₀ then (1 : ℤ) else 0) = 1 := by
    rw [Equiv.sum_comp q (fun r : Fin (m + 1) ↦ if r = r₀ then (1 : ℤ) else 0)]; simp
  omega

private lemma finRotate_trans_castSucc {m : ℕ} (q : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    ((finRotate (m + 1)).trans q) i.castSucc = q i.succ := by
  rw [Equiv.trans_apply]; apply congrArg q; ext
  rw [coe_finRotate, Fin.val_castSucc, Fin.val_succ]
  simp [Fin.castSucc_ne_last i]

/-- Transformation of `Combinatorics.Grid.statePairCount` under precomposition of both permutations
by `finRotate (m + 1)`. -/
lemma statePairCount_finRotate_trans {m : ℕ} (P x : Equiv.Perm (Fin (m + 1))) :
    (statePairCount ((finRotate (m + 1)).trans P) ((finRotate (m + 1)).trans x) : ℤ) =
      (statePairCount P x : ℤ) + (P 0).val + (x 0).val - m := by
  let P' : Equiv.Perm (Fin (m + 1)) := (finRotate (m + 1)).trans P
  let x' : Equiv.Perm (Fin (m + 1)) := (finRotate (m + 1)).trans x
  have hP_last : P' (Fin.last m) = P 0 := by rw [Equiv.trans_apply, finRotate_last]
  have hx_last : x' (Fin.last m) = x 0 := by rw [Equiv.trans_apply, finRotate_last]
  have h1 : (statePairCount P x : ℤ) + (if (P 0).val < (x 0).val then 1 else 0) =
      (∑ i : Fin m, ∑ j : Fin m,
        if i.val < j.val ∧ (P i.succ).val < (x j.succ).val then (1 : ℤ) else 0) +
      ∑ k : Fin (m + 1), if (P 0).val < (x k).val then (1 : ℤ) else 0 := by
    rw [statePairCount_eq_sum, Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ (f := fun k : Fin (m + 1) ↦
      if (0 : Fin (m + 1)).val < k.val ∧ (P 0).val < (x k).val then (1 : ℤ) else 0)]
    rw [Fin.sum_univ_succ (f := fun k : Fin (m + 1) ↦ if (P 0).val < (x k).val then (1 : ℤ) else 0)]
    have hinner : ∀ i : Fin m,
        (∑ k : Fin (m + 1),
          if i.succ.val < k.val ∧ (P i.succ).val < (x k).val then (1 : ℤ) else 0) =
        ∑ j : Fin m, if i.val < j.val ∧ (P i.succ).val < (x j.succ).val then (1 : ℤ) else 0 :=
      fun i ↦ by rw [Fin.sum_univ_succ]; simp [Fin.val_succ]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
    simp only [Fin.val_zero, lt_irrefl, false_and, ↓reduceIte, zero_add, Fin.val_succ,
      Nat.zero_lt_succ, true_and]; ring
  have h2 : (statePairCount P' x' : ℤ) + (if (P 0).val < (x 0).val then 1 else 0) =
      (∑ i : Fin m, ∑ j : Fin m,
        if i.val < j.val ∧ (P i.succ).val < (x j.succ).val then (1 : ℤ) else 0) +
      ∑ k : Fin (m + 1), if (P' k).val < (x 0).val then (1 : ℤ) else 0 := by
    rw [statePairCount_eq_sum, Fin.sum_univ_castSucc]
    have hlast : (∑ c₂ : Fin (m + 1),
        if (Fin.last m).val < c₂.val ∧ (P' (Fin.last m)).val < (x' c₂).val then (1 : ℤ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
      have := c₂.isLt; rw [Fin.val_last]; split_ifs <;> omega
    rw [hlast, add_zero]
    have hinner : ∀ i : Fin m,
        (∑ c₂ : Fin (m + 1),
          if i.castSucc.val < c₂.val ∧ (P' i.castSucc).val < (x' c₂).val then (1 : ℤ) else 0) =
        (∑ j : Fin m, if i.val < j.val ∧ (P i.succ).val < (x j.succ).val then (1 : ℤ) else 0) +
        (if (P' i.castSucc).val < (x 0).val then 1 else 0) := fun i ↦ by
      rw [Fin.sum_univ_castSucc, hx_last]
      simp only [Fin.val_castSucc, Fin.val_last, i.isLt, true_and]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [finRotate_trans_castSucc P i, finRotate_trans_castSucc x j]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) ↦
      if (P' k).val < (x 0).val then (1 : ℤ) else 0), hP_last]; ring
  have hgt := sum_perm_gt_val x (P 0); have hlt := sum_perm_lt_val P' (x 0)
  dsimp only [P', x'] at h2 hlt; omega

/-- Invariance of `Combinatorics.Grid.markingMaslov` under horizontal cyclic shifts by `finRotate`.
-/
@[simp, grind =] lemma markingMaslov_finRotate_trans {n : ℕ} (P x : Equiv.Perm (Fin n)) :
    markingMaslov ((finRotate n).trans P) ((finRotate n).trans x) = markingMaslov P x := by
  rcases n with _ | m
  · simp [markingMaslov_eq]
  · simp only [markingMaslov_eq, statePairCount_finRotate_trans]; ring

/-- Invariance of `Combinatorics.Grid.markingMaslov` under horizontal cyclic shifts by powers of
`finRotate`. -/
@[simp, grind =] lemma markingMaslov_finRotate_pow_trans {n : ℕ} (k : ℕ)
    (P x : Equiv.Perm (Fin n)) :
    markingMaslov ((finRotate n ^ k).trans P) ((finRotate n ^ k).trans x) =
      markingMaslov P x := by
  induction k with
  | zero => simp [Equiv.Perm.one_def]
  | succ k ih =>
    have hpow : ∀ q : Equiv.Perm (Fin n),
        (finRotate n ^ (k + 1)).trans q = (finRotate n).trans ((finRotate n ^ k).trans q) :=
      fun q ↦ by ext i; simp [pow_succ, Equiv.Perm.mul_apply]
    rw [hpow P, hpow x, markingMaslov_finRotate_trans, ih]

private lemma markingMaslov_finRotate_pow_symm_trans {n : ℕ} (k : ℕ)
    (Q y : Equiv.Perm (Fin n)) :
    markingMaslov ((finRotate n ^ k).symm.trans Q) ((finRotate n ^ k).symm.trans y) =
      markingMaslov Q y := by
  have h := markingMaslov_finRotate_pow_trans k
    ((finRotate n ^ k).symm.trans Q) ((finRotate n ^ k).symm.trans y)
  have hcancel : ∀ z : Equiv.Perm (Fin n),
      (finRotate n ^ k).trans ((finRotate n ^ k).symm.trans z) = z := fun z ↦ by
    ext i; simp
  rw [hcancel, hcancel] at h
  exact h.symm

/-- Invariance of `Combinatorics.Grid.markingMaslov` under vertical cyclic shifts by powers of
`finRotate`. -/
@[simp, grind =] lemma markingMaslov_trans_finRotate_pow {n : ℕ} (k : ℕ)
    (P x : Equiv.Perm (Fin n)) :
    markingMaslov (P.trans (finRotate n ^ k)) (x.trans (finRotate n ^ k)) =
      markingMaslov P x := by
  rw [← markingMaslov_symm (P.trans (finRotate n ^ k)) (x.trans (finRotate n ^ k))]
  simp only [Equiv.symm_trans]
  rw [markingMaslov_finRotate_pow_symm_trans k P.symm x.symm, markingMaslov_symm]

/-- Invariance of `Combinatorics.Grid.markingMaslov` under vertical cyclic shifts by `finRotate`. -/
@[simp, grind =] lemma markingMaslov_trans_finRotate {n : ℕ} (P x : Equiv.Perm (Fin n)) :
    markingMaslov (P.trans (finRotate n)) (x.trans (finRotate n)) = markingMaslov P x := by
  simpa using markingMaslov_trans_finRotate_pow 1 P x

/-- Simultaneous horizontal and vertical cyclic-shift invariance of
`Combinatorics.Grid.markingMaslov`. -/
@[simp, grind =] theorem markingMaslov_shiftPerm {n : ℕ} (dc dr : Fin n)
    (P x : Equiv.Perm (Fin n)) :
    markingMaslov (shiftPerm dc dr P) (shiftPerm dc dr x) = markingMaslov P x := by
  rw [shiftPerm_def, shiftPerm_def, finAddPerm_def, finAddPerm_def,
    markingMaslov_finRotate_pow_symm_trans, markingMaslov_trans_finRotate_pow]

private lemma sum_erase_pair {n : ℕ} {w e : Fin n} (hwe : w ≠ e) (f : Fin n → ℤ) :
    (∑ c : Fin n, f c) = f w + f e + ∑ c ∈ (Finset.univ.erase w).erase e, f c := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ w),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hwe.symm, Finset.mem_univ e⟩), add_assoc]

private lemma statePairCount_marking_diff_of_zero {n : ℕ} (P : Equiv.Perm (Fin n))
    (r : ToroidalRect n) (hw : r.west.val = 0) (hs : r.south.val = 0) :
    (statePairCount P r.dst : ℤ) - (statePairCount P r.src : ℤ) = -(r.markingCount P : ℤ) := by
  have hx_w : (r.src r.west).val = 0 := by rwa [← r.south_eq]
  have hy_w : (r.dst r.west).val = r.north.val := by simp
  have hy_e : (r.dst r.east).val = 0 := by rw [r.dst_east]; exact hs
  rw [statePairCount_eq_sum, statePairCount_eq_sum, ← Finset.sum_sub_distrib]
  have hmc : -(r.markingCount P : ℤ) =
      ∑ m : Fin n, if m.val < r.east.val ∧ (P m).val < r.north.val then (-1 : ℤ) else 0 := by
    rw [ToroidalRect.markingCount_def, Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsq : r.ContainsSquare m (P m) ↔ m.val < r.east.val ∧ (P m).val < r.north.val := by
      rw [ToroidalRect.containsSquare_iff,
        mem_cyclicIco_of_le (by omega : r.west.val ≤ r.east.val),
        mem_cyclicIco_of_le (by omega : r.south.val ≤ r.north.val), hw, hs]; omega
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hsq]; split_ifs <;> ring
  rw [hmc]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_sub_distrib, sum_erase_pair r.west_ne_east]
  have hrest : (∑ c ∈ (Finset.univ.erase r.west).erase r.east,
      ((if m.val < c.val ∧ (P m).val < (r.dst c).val then (1 : ℤ) else 0) -
       (if m.val < c.val ∧ (P m).val < (r.src c).val then (1 : ℤ) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hc; rw [r.dst_apply_of_ne hc.2.1 hc.1, sub_self]
  rw [hrest, add_zero, hw, hx_w, hy_w, ← r.north_eq, hy_e]; split_ifs <;> omega

private lemma statePairCount_decomp_erase {n : ℕ} {w e : Fin n} (hwe : w ≠ e)
    (z : Equiv.Perm (Fin n)) :
    (statePairCount z z : ℤ) =
      (if w.val < e.val ∧ (z w).val < (z e).val then 1 else 0) +
      (if e.val < w.val ∧ (z e).val < (z w).val then 1 else 0) +
      (∑ c ∈ (Finset.univ.erase w).erase e,
        ((if w.val < c.val ∧ (z w).val < (z c).val then (1 : ℤ) else 0) +
         (if c.val < w.val ∧ (z c).val < (z w).val then 1 else 0) +
         (if e.val < c.val ∧ (z e).val < (z c).val then 1 else 0) +
         (if c.val < e.val ∧ (z c).val < (z e).val then 1 else 0))) +
      ∑ c₁ ∈ (Finset.univ.erase w).erase e, ∑ c₂ ∈ (Finset.univ.erase w).erase e,
        if c₁.val < c₂.val ∧ (z c₁).val < (z c₂).val then 1 else 0 := by
  let f (c₁ c₂ : Fin n) : ℤ := if c₁.val < c₂.val ∧ (z c₁).val < (z c₂).val then 1 else 0
  have hf : (statePairCount z z : ℤ) = ∑ c₁ : Fin n, ∑ c₂ : Fin n, f c₁ c₂ :=
    statePairCount_eq_sum z z
  rw [hf, sum_erase_pair hwe (fun c₁ ↦ ∑ c₂ : Fin n, f c₁ c₂), sum_erase_pair hwe (f w),
    sum_erase_pair hwe (f e)]
  have hSc : (∑ c₁ ∈ (Finset.univ.erase w).erase e, ∑ c₂ : Fin n, f c₁ c₂) =
      (∑ c₁ ∈ (Finset.univ.erase w).erase e, (f c₁ w + f c₁ e)) +
      ∑ c₁ ∈ (Finset.univ.erase w).erase e, ∑ c₂ ∈ (Finset.univ.erase w).erase e, f c₁ c₂ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c₁ _ ↦ sum_erase_pair hwe (f c₁)
  rw [hSc, show f w w = 0 by simp [f], show f e e = 0 by simp [f]]
  have hmerge : (∑ c ∈ (Finset.univ.erase w).erase e, f w c) +
      (∑ c ∈ (Finset.univ.erase w).erase e, f e c) +
      (∑ c ∈ (Finset.univ.erase w).erase e, (f c w + f c e)) =
      ∑ c ∈ (Finset.univ.erase w).erase e, (f w c + f c w + f e c + f c e) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [f] at hmerge ⊢; omega

private lemma statePairCount_src_sub_dst_of_zero {n : ℕ} (r : ToroidalRect n)
    (hw : r.west.val = 0) (hs : r.south.val = 0) :
    (statePairCount r.src r.src : ℤ) - (statePairCount r.dst r.dst : ℤ) =
      1 + 2 * (r.interiorCount r.src : ℤ) := by
  have he_pos : 0 < r.east.val := by have := Fin.val_ne_of_ne r.west_ne_east; omega
  have hh_pos : 0 < r.north.val := by have := Fin.val_ne_of_ne r.south_ne_north; omega
  have hx_w : (r.src r.west).val = 0 := by rwa [← r.south_eq]
  have hy_w : (r.dst r.west).val = r.north.val := by simp
  have hy_e : (r.dst r.east).val = 0 := by rw [r.dst_east]; exact hs
  let S : Finset (Fin n) := (Finset.univ.erase r.west).erase r.east
  rw [statePairCount_decomp_erase r.west_ne_east r.src,
    statePairCount_decomp_erase r.west_ne_east r.dst]
  have hSS : (∑ c₁ ∈ S, ∑ c₂ ∈ S,
      if c₁.val < c₂.val ∧ (r.dst c₁).val < (r.dst c₂).val then (1 : ℤ) else 0) =
      ∑ c₁ ∈ S, ∑ c₂ ∈ S,
        if c₁.val < c₂.val ∧ (r.src c₁).val < (r.src c₂).val then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun c₁ hc₁ ↦ Finset.sum_congr rfl fun c₂ hc₂ ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hc₁ hc₂
    rw [r.dst_apply_of_ne hc₁.2.1 hc₁.1, r.dst_apply_of_ne hc₂.2.1 hc₂.1]
  have hcorner :
      ((if r.west.val < r.east.val ∧ (r.src r.west).val < (r.src r.east).val then (1 : ℤ) else 0) +
       (if r.east.val < r.west.val ∧ (r.src r.east).val < (r.src r.west).val then 1 else 0)) -
      ((if r.west.val < r.east.val ∧ (r.dst r.west).val < (r.dst r.east).val then 1 else 0) +
       (if r.east.val < r.west.val ∧ (r.dst r.east).val < (r.dst r.west).val then 1 else 0)) =
      1 := by rw [hw, hx_w, ← r.north_eq, hy_w, hy_e]; split_ifs <;> omega
  have hint : 2 * (r.interiorCount r.src : ℤ) =
      ∑ c ∈ S, if 0 < c.val ∧ c.val < r.east.val ∧ 0 < (r.src c).val ∧ (r.src c).val < r.north.val
        then (2 : ℤ) else 0 := by
    rw [ToroidalRect.interiorCount_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum,
      sum_erase_pair r.west_ne_east]
    have hw_not : ¬ r.ContainsInterior r.west (r.src r.west) := by simp
    have he_not : ¬ r.ContainsInterior r.east (r.src r.east) := by simp
    simp only [hw_not, he_not, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero, zero_add]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc_iff : r.ContainsInterior c (r.src c) ↔
        0 < c.val ∧ c.val < r.east.val ∧ 0 < (r.src c).val ∧ (r.src c).val < r.north.val := by
      rw [ToroidalRect.containsInterior_iff, mem_cyclicIoo, mem_cyclicIoo,
        mem_cyclicIco_of_le (by omega : r.west.val ≤ r.east.val),
        mem_cyclicIco_of_le (by omega : r.south.val ≤ r.north.val),
        ne_eq, Fin.ext_iff, ne_eq, Fin.ext_iff, hw, hs]; omega
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hc_iff]; split_ifs <;> ring
  have hS_diff : (∑ c ∈ S,
      (((if r.west.val < c.val ∧ (r.src r.west).val < (r.src c).val then (1 : ℤ) else 0) +
        (if c.val < r.west.val ∧ (r.src c).val < (r.src r.west).val then 1 else 0) +
        (if r.east.val < c.val ∧ (r.src r.east).val < (r.src c).val then 1 else 0) +
        (if c.val < r.east.val ∧ (r.src c).val < (r.src r.east).val then 1 else 0)) -
       ((if r.west.val < c.val ∧ (r.dst r.west).val < (r.dst c).val then (1 : ℤ) else 0) +
        (if c.val < r.west.val ∧ (r.dst c).val < (r.dst r.west).val then 1 else 0) +
        (if r.east.val < c.val ∧ (r.dst r.east).val < (r.dst c).val then 1 else 0) +
        (if c.val < r.east.val ∧ (r.dst c).val < (r.dst r.east).val then 1 else 0)))) =
      2 * (r.interiorCount r.src : ℤ) := by
    rw [hint]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hc
    have hcw : c ≠ r.west := hc.2.1; have hce : c ≠ r.east := hc.1
    have hcv_w : c.val ≠ 0 := by have := Fin.val_ne_of_ne hcw; omega
    have hxc_w : (r.src c).val ≠ 0 := by have := Fin.val_ne_of_ne (r.src.injective.ne hcw); omega
    have hxc_e : (r.src c).val ≠ r.north.val := Fin.val_ne_of_ne (r.src.injective.ne hce)
    have hcv_e : c.val ≠ r.east.val := Fin.val_ne_of_ne hce
    rw [r.dst_apply_of_ne hcw hce, hw, hx_w, ← r.north_eq, hy_w, hy_e]
    split_ifs <;> omega
  rw [Finset.sum_sub_distrib] at hS_diff
  dsimp only [S] at hSS hS_diff; omega

/-- **Relative Maslov Grading Formula**: for every toroidal rectangle `r` and every marking
permutation `P`, `markingMaslov P r.src - markingMaslov P r.dst` equals
`1 - 2 * r.markingCount P + 2 * r.interiorCount r.src`. -/
theorem markingMaslov_src_sub_dst {n : ℕ} (P : Equiv.Perm (Fin n)) (r : ToroidalRect n) :
    markingMaslov P r.src - markingMaslov P r.dst =
      1 - 2 * (r.markingCount P : ℤ) + 2 * (r.interiorCount r.src : ℤ) := by
  let : NeZero n := ⟨r.west.pos.ne'⟩
  let dc : Fin n := -r.west
  let dr : Fin n := -r.south
  let r' : ToroidalRect n := r.shift dc dr
  let P' : Equiv.Perm (Fin n) := shiftPerm dc dr P
  have hw' : r'.west.val = 0 := by simp [r', dc]
  have hs' : r'.south.val = 0 := by simp [r', dr]
  have hm := statePairCount_marking_diff_of_zero P' r' hw' hs'
  have hs0 := statePairCount_src_sub_dst_of_zero r' hw' hs'
  have h0 : markingMaslov P' r'.src - markingMaslov P' r'.dst =
      1 - 2 * (r'.markingCount P' : ℤ) + 2 * (r'.interiorCount r'.src : ℤ) := by
    rw [markingMaslov_eq, markingMaslov_eq]; omega
  simpa [r', P', ToroidalRect.shift_src, ToroidalRect.shift_dst, ToroidalRect.markingCount_shift,
    ToroidalRect.interiorCount_shift, markingMaslov_shiftPerm] using h0

/-- For an empty toroidal rectangle `r`, the relative Maslov difference simplifies to
`1 - 2 * r.markingCount P`. -/
lemma markingMaslov_src_sub_dst_of_isEmpty {n : ℕ} (P : Equiv.Perm (Fin n))
    {r : ToroidalRect n} (hr : r.IsEmpty) :
    markingMaslov P r.src - markingMaslov P r.dst = 1 - 2 * (r.markingCount P : ℤ) := by
  rw [markingMaslov_src_sub_dst, ToroidalRect.isEmpty_iff.mp hr]; simp

/-- Relative Maslov difference formula for any connecting rectangle `r ∈ rectsBetween x y`. -/
lemma markingMaslov_sub_of_mem_rectsBetween {n : ℕ} (P : Equiv.Perm (Fin n))
    {x y : Equiv.Perm (Fin n)} {r : ToroidalRect n} (hr : r ∈ rectsBetween x y) :
    markingMaslov P x - markingMaslov P y =
      1 - 2 * (r.markingCount P : ℤ) + 2 * (r.interiorCount x : ℤ) := by
  rcases mem_rectsBetween.mp hr with ⟨rfl, rfl⟩
  exact markingMaslov_src_sub_dst P r

/-- Relative Maslov difference formula for any empty connecting rectangle
`r ∈ emptyRectsBetween x y`. -/
lemma markingMaslov_sub_of_mem_emptyRectsBetween {n : ℕ} (P : Equiv.Perm (Fin n))
    {x y : Equiv.Perm (Fin n)} {r : ToroidalRect n} (hr : r ∈ emptyRectsBetween x y) :
    markingMaslov P x - markingMaslov P y = 1 - 2 * (r.markingCount P : ℤ) := by
  rcases mem_emptyRectsBetween.mp hr with ⟨rfl, rfl, hempty⟩
  exact markingMaslov_src_sub_dst_of_isEmpty P hempty

/-- **Doubled Alexander Difference Formula**: for any two marking permutations `O` and `X` and any
toroidal rectangle `r`, the difference of `(markingMaslov O - markingMaslov X)` across `r` equals
`2 * (r.markingCount X - r.markingCount O)`, cancelling the state interior count identically. -/
theorem markingMaslov_diff_sub_diff {n : ℕ} (O X : Equiv.Perm (Fin n)) (r : ToroidalRect n) :
    (markingMaslov O r.src - markingMaslov X r.src) -
      (markingMaslov O r.dst - markingMaslov X r.dst) =
      2 * ((r.markingCount X : ℤ) - (r.markingCount O : ℤ)) := by
  have hO := markingMaslov_src_sub_dst O r; have hX := markingMaslov_src_sub_dst X r; omega

/-- Across two composable toroidal rectangles `(r₁, r₂)` with `r₂.src = r₁.dst`, the relative
Maslov difference telescopes to
`2 - 2 * (r₁.markingCount P + r₂.markingCount P) + 2 * (Int₁ + Int₂)`. -/
lemma markingMaslov_src_sub_dst_two_step {n : ℕ} (P : Equiv.Perm (Fin n))
    {r₁ r₂ : ToroidalRect n} (hcomp : r₂.src = r₁.dst) :
    markingMaslov P r₁.src - markingMaslov P r₂.dst =
      2 - 2 * ((r₁.markingCount P : ℤ) + (r₂.markingCount P : ℤ)) +
        2 * ((r₁.interiorCount r₁.src : ℤ) + (r₂.interiorCount r₂.src : ℤ)) := by
  have h1 := markingMaslov_src_sub_dst P r₁
  have h2 := markingMaslov_src_sub_dst P r₂
  rw [← hcomp] at h1; omega

/-- Across two composable toroidal rectangles `(r₁, r₂)` with `r₂.src = r₁.dst`, the doubled
Alexander difference telescopes additively over the marking counts of `r₁` and `r₂`. -/
lemma markingMaslov_diff_sub_diff_two_step {n : ℕ} (O X : Equiv.Perm (Fin n))
    {r₁ r₂ : ToroidalRect n} (hcomp : r₂.src = r₁.dst) :
    (markingMaslov O r₁.src - markingMaslov X r₁.src) -
      (markingMaslov O r₂.dst - markingMaslov X r₂.dst) =
      2 * (((r₁.markingCount X : ℤ) + (r₂.markingCount X : ℤ)) -
        ((r₁.markingCount O : ℤ) + (r₂.markingCount O : ℤ))) := by
  have h1 := markingMaslov_diff_sub_diff O X r₁
  have h2 := markingMaslov_diff_sub_diff O X r₂
  rw [hcomp] at h2; omega

/-- Relative to itself as marking permutation, a grid state `P` on an $n \times n$ grid has Maslov
grading `1 - n`. -/
@[simp, grind =] lemma markingMaslov_self {n : ℕ} (P : Equiv.Perm (Fin n)) :
    markingMaslov P P = 1 - (n : ℤ) := by
  rw [markingMaslov_eq]; ring

/-- Concrete `[Nontrivial]` witness on `Equiv.Perm (Fin 2)` showing that `statePairCount` and
`markingStateCount` assume both positive and zero values. -/
lemma exists_statePairCount_pos_and_eq_zero :
    ∃ (_ : Nontrivial (Equiv.Perm (Fin 2))) (x y : Equiv.Perm (Fin 2)),
      0 < statePairCount x x ∧ statePairCount y y = 0 ∧
        0 < markingStateCount x x ∧ markingStateCount y y = 0 := by
  refine ⟨⟨⟨1, Equiv.swap 0 1, by decide⟩⟩, 1, Fin.revPerm, ?_, by simp, ?_, by simp⟩
  · have h := two_mul_statePairCount_one_add 2
    omega
  · rw [markingStateCount_eq_statePairCount]
    have h := two_mul_statePairCount_one_add 2
    omega

/-- Concrete `[Nontrivial]` witness on `Equiv.Perm (Fin 2)` showing that `stateMarkingCount` is
non-constant. -/
lemma exists_stateMarkingCount_ne :
    ∃ (_ : Nontrivial (Equiv.Perm (Fin 2))) (P x y : Equiv.Perm (Fin 2)),
      stateMarkingCount x P ≠ stateMarkingCount y P := by
  refine ⟨⟨⟨1, Equiv.swap 0 1, by decide⟩⟩, 1, 1, Fin.revPerm, ?_⟩
  rw [stateMarkingCount_eq_statePairCount_add, stateMarkingCount_eq_statePairCount_add]
  have h1 := two_mul_statePairCount_one_add 2
  have h2 : statePairCount (1 : Equiv.Perm (Fin 2)) Fin.revPerm = 0 := by decide
  omega

/-- Concrete `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` showing that `markingMaslov` takes
distinct integer values across states connected by an empty rectangle. -/
lemma exists_markingMaslov_ne :
    ∃ (_ : Nontrivial (Equiv.Perm (Fin 3))) (P x y : Equiv.Perm (Fin 3)),
      markingMaslov P x ≠ markingMaslov P y := by
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩
  refine ⟨hnt, 1, 1, Equiv.swap 0 1, ?_⟩
  have hr : (ToroidalRect.mkOfEndpoints (1 : Equiv.Perm (Fin 3))
      (w := 0) (e := 1) (by decide)).IsEmpty := by
    simp only [ToroidalRect.isEmpty_iff]; decide
  have hmc : (ToroidalRect.mkOfEndpoints (1 : Equiv.Perm (Fin 3))
      (w := 0) (e := 1) (by decide)).markingCount 1 = 1 := by decide
  have hdiff := markingMaslov_src_sub_dst_of_isEmpty (1 : Equiv.Perm (Fin 3)) hr
  simp only [ToroidalRect.mkOfEndpoints_src, ToroidalRect.mkOfEndpoints_dst, one_mul, hmc,
    Nat.cast_one] at hdiff
  omega

/-- Concrete `[Nontrivial]` witness on `ToroidalRect 3` exhibiting composable empty rectangles
`r₁, r₂` (`r₂.src = r₁.dst`) with non-zero two-step Maslov and doubled Alexander differences. -/
lemma exists_composable_toroidalRect_maslov_diff :
    ∃ (_ : Nontrivial (ToroidalRect 3)) (O X : Equiv.Perm (Fin 3)) (r₁ r₂ : ToroidalRect 3),
      r₂.src = r₁.dst ∧
        markingMaslov O r₁.src ≠ markingMaslov O r₂.dst ∧
        markingMaslov O r₁.src - markingMaslov X r₁.src ≠
          markingMaslov O r₂.dst - markingMaslov X r₂.dst := by
  let r₁ : ToroidalRect 3 := ToroidalRect.mkOfEndpoints 1 (w := 0) (e := 1) (by decide)
  let r₂ : ToroidalRect 3 :=
    ToroidalRect.mkOfEndpoints (Equiv.swap 0 1) (w := 1) (e := 2) (by decide)
  have hcomp : r₂.src = r₁.dst := by simp [r₁, r₂]
  have hO1 : r₁.markingCount 1 = 1 := by decide
  have hO2 : r₂.markingCount 1 = 1 := by decide
  have hX1 : r₁.markingCount (finRotate 3) = 0 := by decide
  have hX2 : r₂.markingCount (finRotate 3) = 0 := by decide
  have hi1 : r₁.interiorCount r₁.src = 0 := by decide
  have hi2 : r₂.interiorCount r₂.src = 0 := by decide
  have hm := markingMaslov_src_sub_dst_two_step (1 : Equiv.Perm (Fin 3)) hcomp
  have ha := markingMaslov_diff_sub_diff_two_step (1 : Equiv.Perm (Fin 3)) (finRotate 3) hcomp
  rw [hO1, hO2, hi1, hi2] at hm
  rw [hO1, hO2, hX1, hX2] at ha
  exact ⟨nontrivial_toroidalRect (by decide), 1, finRotate 3, r₁, r₂, hcomp, by omega, by omega⟩

end MarkingMaslov

end Combinatorics.Grid
