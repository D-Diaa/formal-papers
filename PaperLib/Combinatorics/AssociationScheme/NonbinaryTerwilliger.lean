module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Nonbinary Terwilliger Algebra of the Hamming Scheme

Foundations of the Terwilliger algebra of the nonbinary Hamming scheme $H(n, q)$ on
$\mathrm{Fin}\, n \to \mathrm{Fin}\, q$, following Gijswijt, Schrijver, and Tanaka (2006).

## Main declarations

* `AssociationScheme.hammingSupport`, `AssociationScheme.commonSupport`,
  `AssociationScheme.commonNonzero`, `AssociationScheme.terwilligerIndexPred`,
  `AssociationScheme.terwilligerIndexSet`, `AssociationScheme.hammingDist_eq_support_card`.
* `AssociationScheme.terwilligerBasis`, `AssociationScheme.boseMesnerBasis`,
  `AssociationScheme.terwilligerBasis_transpose`, `AssociationScheme.terwilligerBasis_orthogonal`,
  `AssociationScheme.boseMesnerBasis_eq_sum_terwilligerBasis`,
  `AssociationScheme.sum_terwilligerBasis_eq_allOnes`.
* `AssociationScheme.terwilligerGamma`, `AssociationScheme.terwilligerGamma_pos`,
  `AssociationScheme.card_terwilligerCell_eq_terwilligerGamma`,
  `AssociationScheme.sum_terwilligerBasis_eq_terwilligerGamma`,
  `AssociationScheme.trace_transpose_mul_terwilligerBasis`,
  `AssociationScheme.terwilligerGamma_perm_triple`.
* `AssociationScheme.HammingAutZero`, `AssociationScheme.hammingAutZeroAct`,
  `AssociationScheme.hammingAutZeroEquiv`, `AssociationScheme.permuteMatrix`,
  `AssociationScheme.avgAutZero`, `AssociationScheme.posSemidef_avgAutZero`,
  `AssociationScheme.avgAutZero_eq_sum_terwilligerBasis`.
* `AssociationScheme.terwilligerGamma_three_two`.

## References

* D. Gijswijt, A. Schrijver, and H. Tanaka, *New upper bounds for nonbinary codes based on the
  Terwilliger algebra and semidefinite programming*, J. Combin. Theory Ser. A **113** (2006),
  no. 8, 1719–1731.
-/

@[expose] public section

open scoped Matrix

namespace AssociationScheme

/-! ### Section 1: Support, Common Support, and Terwilliger Index Set -/

/-- Support of a word $x : \mathrm{Fin}\, n \to \mathrm{Fin}\, q$ (nonzero coordinates). -/
def hammingSupport {q n : ℕ} (x : Fin n → Fin q) : Finset (Fin n) :=
  Finset.univ.filter fun m ↦ (x m).val ≠ 0

lemma hammingSupport_def {q n : ℕ} (x : Fin n → Fin q) :
    hammingSupport x = Finset.univ.filter fun m ↦ (x m).val ≠ 0 := rfl

@[simp] lemma mem_hammingSupport {q n : ℕ} {x : Fin n → Fin q} {m : Fin n} :
    m ∈ hammingSupport x ↔ (x m).val ≠ 0 := by simp [hammingSupport]

lemma mem_hammingSupport_iff_ne_zero {q n : ℕ} [NeZero q] {x : Fin n → Fin q} {m : Fin n} :
    m ∈ hammingSupport x ↔ x m ≠ 0 := by
  simp only [mem_hammingSupport, ne_eq, Fin.ext_iff, Fin.val_zero]

/-- Coordinates where both words $x$ and $y$ are nonzero. -/
def commonSupport {q n : ℕ} (x y : Fin n → Fin q) : Finset (Fin n) :=
  hammingSupport x ∩ hammingSupport y

lemma commonSupport_def {q n : ℕ} (x y : Fin n → Fin q) :
    commonSupport x y = hammingSupport x ∩ hammingSupport y := rfl

@[simp] lemma mem_commonSupport {q n : ℕ} {x y : Fin n → Fin q} {m : Fin n} :
    m ∈ commonSupport x y ↔ (x m).val ≠ 0 ∧ (y m).val ≠ 0 := by simp [commonSupport]

lemma commonSupport_comm {q n : ℕ} (x y : Fin n → Fin q) :
    commonSupport x y = commonSupport y x := Finset.inter_comm _ _

/-- Coordinates where $x$ and $y$ take the same nonzero value. -/
def commonNonzero {q n : ℕ} (x y : Fin n → Fin q) : Finset (Fin n) :=
  Finset.univ.filter fun m ↦ (x m).val ≠ 0 ∧ x m = y m

lemma commonNonzero_def {q n : ℕ} (x y : Fin n → Fin q) :
    commonNonzero x y = Finset.univ.filter fun m ↦ (x m).val ≠ 0 ∧ x m = y m := rfl

@[simp] lemma mem_commonNonzero {q n : ℕ} {x y : Fin n → Fin q} {m : Fin n} :
    m ∈ commonNonzero x y ↔ (x m).val ≠ 0 ∧ x m = y m := by simp [commonNonzero]

lemma mem_commonNonzero_iff_ne_zero {q n : ℕ} [NeZero q] {x y : Fin n → Fin q} {m : Fin n} :
    m ∈ commonNonzero x y ↔ x m ≠ 0 ∧ x m = y m := by
  simp only [mem_commonNonzero, ne_eq, Fin.ext_iff, Fin.val_zero]

lemma commonNonzero_comm {q n : ℕ} (x y : Fin n → Fin q) :
    commonNonzero x y = commonNonzero y x := by ext m; simp only [mem_commonNonzero]; grind

lemma commonNonzero_subset_commonSupport {q n : ℕ} (x y : Fin n → Fin q) :
    commonNonzero x y ⊆ commonSupport x y := fun _ hm ↦ by
  simp only [mem_commonNonzero, mem_commonSupport] at hm ⊢; exact ⟨hm.1, hm.2 ▸ hm.1⟩

/-- Admissibility predicate for Terwilliger index quadruples $(i, j, t, p)$ of length $n$. -/
def terwilligerIndexPred (n i j t p : ℕ) : Prop :=
  p ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ t + n

/-- Decidability of the Terwilliger index admissibility predicate. -/
instance instDecidableTerwilligerIndexPred (n i j t p : ℕ) :
    Decidable (terwilligerIndexPred n i j t p) :=
  inferInstanceAs (Decidable (p ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ t + n))

@[simp] lemma terwilligerIndexPred_iff {n i j t p : ℕ} :
    terwilligerIndexPred n i j t p ↔ p ≤ t ∧ t ≤ i ∧ t ≤ j ∧ i + j ≤ t + n := Iff.rfl

lemma terwilligerIndexPred_of_words {q n : ℕ} (x y : Fin n → Fin q) :
    terwilligerIndexPred n (hammingSupport x).card (hammingSupport y).card
      (commonSupport x y).card (commonNonzero x y).card := by
  refine ⟨Finset.card_le_card (commonNonzero_subset_commonSupport x y),
    Finset.card_le_card Finset.inter_subset_left, Finset.card_le_card Finset.inter_subset_right, ?_⟩
  have h1 := Finset.card_union_add_card_inter (hammingSupport x) (hammingSupport y)
  have h2 : (hammingSupport x ∪ hammingSupport y).card ≤ n := by
    simpa using Finset.card_le_univ (hammingSupport x ∪ hammingSupport y)
  change (hammingSupport x ∪ hammingSupport y).card + (commonSupport x y).card = _ at h1; omega

/-- Finite set of all admissible Terwilliger index quadruples $(i, j, t, p)$ for length $n$. -/
def terwilligerIndexSet (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ
    (Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))).filter
    fun idx ↦ terwilligerIndexPred n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2

lemma terwilligerIndexSet_def (n : ℕ) :
    terwilligerIndexSet n =
      (Finset.range (n + 1) ×ˢ
        (Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))).filter
        fun idx ↦ terwilligerIndexPred n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := rfl

@[simp] lemma mem_terwilligerIndexSet {n : ℕ} {idx : ℕ × ℕ × ℕ × ℕ} :
    idx ∈ terwilligerIndexSet n ↔ terwilligerIndexPred n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by
  simp only [terwilligerIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    terwilligerIndexPred_iff]
  exact ⟨And.right, fun h ↦ ⟨⟨by omega, by omega, by omega, by omega⟩, h⟩⟩

/-- Hamming distance expressed via support, common support, and common nonzero entry counts. -/
theorem hammingDist_eq_support_card {q n : ℕ} (x y : Fin n → Fin q) :
    hammingDist x y = (hammingSupport x).card + (hammingSupport y).card -
      (commonSupport x y).card - (commonNonzero x y).card := by
  have hset : Finset.univ.filter (fun m ↦ x m ≠ y m) =
      (hammingSupport x ∪ hammingSupport y) \ commonNonzero x y := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union, mem_hammingSupport, mem_commonNonzero]; grind [Fin.ext_iff]
  have hsub : commonNonzero x y ⊆ hammingSupport x ∪ hammingSupport y :=
    (commonNonzero_subset_commonSupport x y).trans
      (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hu := Finset.card_union_add_card_inter (hammingSupport x) (hammingSupport y)
  change (hammingSupport x ∪ hammingSupport y).card + (commonSupport x y).card = _ at hu
  have hd : hammingDist x y = ((hammingSupport x ∪ hammingSupport y) \ commonNonzero x y).card := by
    rw [← hset, hammingDist]
  rw [hd, Finset.card_sdiff_of_subset hsub]; omega

/-! ### Section 2: Terwilliger Basis Matrices and Bose–Mesner Basis -/

/-- The Terwilliger algebra basis matrix $M_{i,j}^{t,p}$ on $\mathrm{Fin}\, n \to \mathrm{Fin}\, q$.
-/
def terwilligerBasis (q n i j t p : ℕ) : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ :=
  Matrix.of fun x y ↦
    if (hammingSupport x).card = i ∧ (hammingSupport y).card = j ∧
      (commonSupport x y).card = t ∧ (commonNonzero x y).card = p then 1 else 0

lemma terwilligerBasis_def (q n i j t p : ℕ) :
    terwilligerBasis q n i j t p = Matrix.of fun x y ↦
      if (hammingSupport x).card = i ∧ (hammingSupport y).card = j ∧
        (commonSupport x y).card = t ∧ (commonNonzero x y).card = p then 1 else 0 := rfl

@[simp] lemma terwilligerBasis_apply (q n i j t p : ℕ) (x y : Fin n → Fin q) :
    terwilligerBasis q n i j t p x y =
      if (hammingSupport x).card = i ∧ (hammingSupport y).card = j ∧
        (commonSupport x y).card = t ∧ (commonNonzero x y).card = p then 1 else 0 := rfl

/-- Transposing $M_{i,j}^{t,p}$ swaps $i$ and $j$. -/
theorem terwilligerBasis_transpose (q n i j t p : ℕ) :
    (terwilligerBasis q n i j t p)ᵀ = terwilligerBasis q n j i t p := by
  ext x y; simp only [Matrix.transpose_apply, terwilligerBasis_apply, commonSupport_comm y x,
    commonNonzero_comm y x]
  congr 1; exact propext ⟨fun ⟨a, b, c, d⟩ ↦ ⟨b, a, c, d⟩, fun ⟨a, b, c, d⟩ ↦ ⟨b, a, c, d⟩⟩

/-- Distinct Terwilliger basis matrices are orthogonal under the Frobenius inner product. -/
theorem terwilligerBasis_orthogonal {q n i j t p i' j' t' p' : ℕ}
    (hne : (i, j, t, p) ≠ (i', j', t', p')) :
    ((terwilligerBasis q n i j t p)ᵀ * terwilligerBasis q n i' j' t' p').trace = 0 := by
  rw [Matrix.trace]; refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun x _ ↦ ?_
  simp only [Matrix.transpose_apply, terwilligerBasis_apply]
  split_ifs with h1 h2 <;> first | exact (hne (by grind)).elim | simp

/-- The Bose–Mesner basis matrix $N_k$ of $H(n, q)$, with $(x, y)$-entry $1$ iff
$\mathrm{d}_H(x, y) = k$. -/
def boseMesnerBasis (q n k : ℕ) : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ :=
  Matrix.of fun x y ↦ if hammingDist x y = k then 1 else 0

lemma boseMesnerBasis_def (q n k : ℕ) :
    boseMesnerBasis q n k = Matrix.of fun x y ↦ if hammingDist x y = k then 1 else 0 := rfl

@[simp] lemma boseMesnerBasis_apply (q n k : ℕ) (x y : Fin n → Fin q) :
    boseMesnerBasis q n k x y = if hammingDist x y = k then 1 else 0 := rfl

lemma boseMesnerBasis_transpose (q n k : ℕ) :
    (boseMesnerBasis q n k)ᵀ = boseMesnerBasis q n k := by
  ext x y; simp [Matrix.transpose_apply, hammingDist_comm]

/-- Entry evaluation of a Terwilliger basis matrix indexed by a quadruple. -/
lemma terwilligerBasis_apply_eq_ite {q n : ℕ} (x y : Fin n → Fin q)
    (idx : ℕ × ℕ × ℕ × ℕ) :
    terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 x y =
      if ((hammingSupport x).card, (hammingSupport y).card,
        (commonSupport x y).card, (commonNonzero x y).card) = idx then 1 else 0 := by
  rcases idx with ⟨_, _, _, _⟩; simp only [terwilligerBasis_apply, Prod.mk.injEq]

/-- Each Bose–Mesner basis matrix $N_k$ decomposes as the sum of $M_{i,j}^{t,p}$ over all
admissible indices with $i + j - t - p = k$. -/
theorem boseMesnerBasis_eq_sum_terwilligerBasis (q n k : ℕ) :
    boseMesnerBasis q n k =
      ∑ idx ∈ (terwilligerIndexSet n).filter
        (fun idx ↦ idx.1 + idx.2.1 - idx.2.2.1 - idx.2.2.2 = k),
        terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by
  ext x y; rw [boseMesnerBasis_apply, Matrix.sum_apply, hammingDist_eq_support_card]
  simp_rw [terwilligerBasis_apply_eq_ite]; rw [Finset.sum_ite_eq]
  have hmem : ((hammingSupport x).card, (hammingSupport y).card,
      (commonSupport x y).card, (commonNonzero x y).card) ∈ terwilligerIndexSet n :=
    mem_terwilligerIndexSet.mpr (terwilligerIndexPred_of_words x y)
  by_cases hk : (hammingSupport x).card + (hammingSupport y).card -
      (commonSupport x y).card - (commonNonzero x y).card = k <;>
    simp [Finset.mem_filter, hmem, hk]

/-- The Terwilliger basis matrices sum to the all-ones matrix. -/
theorem sum_terwilligerBasis_eq_allOnes (q n : ℕ) :
    ∑ idx ∈ terwilligerIndexSet n, terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext x y; rw [Matrix.sum_apply, Matrix.of_apply]; simp_rw [terwilligerBasis_apply_eq_ite]
  have hmem : ((hammingSupport x).card, (hammingSupport y).card,
      (commonSupport x y).card, (commonNonzero x y).card) ∈ terwilligerIndexSet n :=
    mem_terwilligerIndexSet.mpr (terwilligerIndexPred_of_words x y)
  rw [Finset.sum_ite_eq, ite_eq_left hmem]

/-! ### Section 3: Counting Coefficients $\gamma_{i,j}^{t,p}$ and Cell Cardinalities -/

/-- The Terwilliger cell cardinality formula $\gamma_{i,j}^{t,p}$ for $H(n, q)$. -/
def terwilligerGamma (q n i j t p : ℕ) : ℕ :=
  if terwilligerIndexPred n i j t p then
    (q - 1) ^ (i + j - t) * (q - 2) ^ (t - p) *
      (n.factorial / (p.factorial * (t - p).factorial * (i - t).factorial *
        (j - t).factorial * (n + t - i - j).factorial))
  else 0

lemma terwilligerGamma_def (q n i j t p : ℕ) :
    terwilligerGamma q n i j t p =
      if terwilligerIndexPred n i j t p then
        (q - 1) ^ (i + j - t) * (q - 2) ^ (t - p) *
          (n.factorial / (p.factorial * (t - p).factorial * (i - t).factorial *
            (j - t).factorial * (n + t - i - j).factorial))
      else 0 := rfl

private lemma factorial_div_five_eq_choose {n i j t p : ℕ} (h : terwilligerIndexPred n i j t p) :
    n.factorial / (p.factorial * (t - p).factorial * (i - t).factorial *
        (j - t).factorial * (n + t - i - j).factorial) =
      n.choose t * (n - t).choose (i - t) * (n - i).choose (j - t) * t.choose p := by
  rcases h with ⟨hpt, hti, htj, hijn⟩
  have hpos : 0 < p.factorial * (t - p).factorial * (i - t).factorial *
      (j - t).factorial * (n + t - i - j).factorial := by positivity
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := n) (k := t) (by omega)
  have h2 : (n - t).choose (i - t) * (i - t).factorial * (n - i).factorial = (n - t).factorial := by
    rw [← show (n - t) - (i - t) = n - i by omega]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h3 : (n - i).choose (j - t) * (j - t).factorial * (n + t - i - j).factorial =
      (n - i).factorial := by
    rw [← show (n - i) - (j - t) = n + t - i - j by omega]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial hpt
  have hmul : n.factorial =
      (n.choose t * (n - t).choose (i - t) * (n - i).choose (j - t) * t.choose p) *
      (p.factorial * (t - p).factorial * (i - t).factorial *
        (j - t).factorial * (n + t - i - j).factorial) := by
    calc n.factorial = n.choose t * t.factorial * (n - t).factorial := h1.symm
      _ = n.choose t * (t.choose p * p.factorial * (t - p).factorial) *
            ((n - t).choose (i - t) * (i - t).factorial *
              ((n - i).choose (j - t) * (j - t).factorial * (n + t - i - j).factorial)) := by
            rw [← h4, ← h2, ← h3]
      _ = _ := by ring
  rw [hmul, Nat.mul_div_cancel _ hpos]

/-- For $q \ge 3$ and any admissible quadruple $(i, j, t, p)$, $\gamma_{i,j}^{t,p} > 0$. -/
theorem terwilligerGamma_pos {q n i j t p : ℕ} (hq : 3 ≤ q)
    (h : terwilligerIndexPred n i j t p) : 0 < terwilligerGamma q n i j t p := by
  rw [terwilligerGamma_def, ite_eq_left h, factorial_div_five_eq_choose h]
  rcases h with ⟨hpt, hti, htj, hijn⟩
  have hq1 : 0 < q - 1 := by omega
  have hq2 : 0 < q - 2 := by omega
  have hc1 := Nat.choose_pos (n := n) (k := t) (by omega)
  have hc2 := Nat.choose_pos (n := n - t) (k := i - t) (by omega)
  have hc3 := Nat.choose_pos (n := n - i) (k := j - t) (by omega)
  have hc4 := Nat.choose_pos hpt
  positivity

/-- Number of pairs $(S, T)$ of subsets of a finite set $U$ with $|S| = r_1$, $|T| = r_2$, and
$|S \cap T| = v$. -/
lemma card_subsetPairs_eq {α : Type*} [DecidableEq α] (U : Finset α) (r1 r2 v : ℕ) :
    ((U.powerset ×ˢ U.powerset).filter
      fun ST ↦ ST.1.card = r1 ∧ ST.2.card = r2 ∧ (ST.1 ∩ ST.2).card = v).card =
      if v ≤ r1 ∧ v ≤ r2 ∧ r1 + r2 ≤ v + U.card then
        U.card.choose v * (U.card - v).choose (r1 - v) * (U.card - r1).choose (r2 - v)
      else 0 := by
  let S := (U.powerset ×ˢ U.powerset).filter
    fun ST ↦ ST.1.card = r1 ∧ ST.2.card = r2 ∧ (ST.1 ∩ ST.2).card = v
  by_cases hv : v ≤ r1 ∧ v ≤ r2 ∧ r1 + r2 ≤ v + U.card
  · rw [ite_eq_left hv]; rcases hv with ⟨hvr1, hvr2, hr12⟩
    rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := U.powersetCard r1) (f := Prod.fst)
      fun ST hST ↦ by
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_powerset] at hST
        exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨hST.1.1, hST.2.1⟩)]
    have hfib : ∀ A ∈ U.powersetCard r1,
        (S.filter (fun ST ↦ ST.1 = A)).card = r1.choose v * (U.card - r1).choose (r2 - v) := by
      intro A hA; rw [Finset.mem_powersetCard] at hA
      have hbij : (S.filter (fun ST ↦ ST.1 = A)).card =
          (A.powersetCard v ×ˢ (U \ A).powersetCard (r2 - v)).card :=
        Finset.card_bij (fun ST _ ↦ (A ∩ ST.2, ST.2 \ A))
          (fun ST hST ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hST
            rcases hST with ⟨⟨⟨_, hT⟩, _, hTc, hIc⟩, rfl⟩
            rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
            exact ⟨⟨Finset.inter_subset_left, hIc⟩, fun _ hx ↦ by grind,
              by rw [Finset.card_sdiff, hTc, hIc]⟩)
          (fun ST1 h1 ST2 h2 heq ↦ by
            simp only [Finset.mem_filter, Prod.mk.injEq] at h1 h2 heq
            refine Prod.ext (h1.2.trans h2.2.symm) ?_; ext x
            have h1x := Finset.ext_iff.mp heq.1 x; have h2x := Finset.ext_iff.mp heq.2 x
            simp only [Finset.mem_inter, Finset.mem_sdiff] at h1x h2x; grind)
          (fun ⟨C, D⟩ hCD ↦ by
            rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hCD
            rcases hCD with ⟨⟨hCA, hCc⟩, ⟨hDU, hDc⟩⟩
            have hdisj : Disjoint A D := Finset.disjoint_left.mpr fun _ h1 h2 ↦
              (Finset.mem_sdiff.mp (hDU h2)).2 h1
            have hinter : A ∩ (C ∪ D) = C := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim id fun h3 ↦ (Finset.disjoint_left.mp hdisj h1 h3).elim,
                fun h ↦ ⟨hCA h, .inl h⟩⟩
            have hsdiff : (C ∪ D) \ A = D := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
              exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ (h2 (hCA h)).elim) id,
                fun h ↦ ⟨.inr h, fun h1 ↦ Finset.disjoint_left.mp hdisj h1 h⟩⟩
            refine ⟨(A, C ∪ D), ?_, by simp [hinter, hsdiff]⟩
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, and_true]
            refine ⟨⟨hA.1, Finset.union_subset (hCA.trans hA.1) (hDU.trans Finset.sdiff_subset)⟩,
              hA.2, ?_, by rw [hinter, hCc]⟩
            rw [Finset.card_union_of_disjoint (hdisj.mono_left hCA), hCc, hDc]; omega)
      rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset hA.1, hA.2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      ← mul_assoc, Nat.choose_mul hvr1]
  · rw [ite_eq_right hv]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ST hST ⟨hSc, hTc, hIc⟩ ↦ ?_)
    simp only [Finset.mem_product, Finset.mem_powerset] at hST
    have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := ST.1) (s₂ := ST.2))
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := ST.1) (s₂ := ST.2))
    have h3 := Finset.card_union_add_card_inter ST.1 ST.2
    have h4 := Finset.card_le_card (Finset.union_subset hST.1 hST.2); exact hv (by omega)

/-- For $q \ge 1$, the number of word pairs $(x, y)$ in $(\mathrm{Fin}\, m \to \mathrm{Fin}\, q)^2$
with prescribed supports $S, T$ and $p$ common nonzero coordinates. -/
lemma card_pairs_with_support_and_commonNonzero {q m : ℕ} (hq : 1 ≤ q)
    (S T : Finset (Fin m)) (p : ℕ) :
    (Finset.univ.filter fun xy : (Fin m → Fin q) × (Fin m → Fin q) ↦
      hammingSupport xy.1 = S ∧ hammingSupport xy.2 = T ∧
      (commonNonzero xy.1 xy.2).card = p).card =
      if p ≤ (S ∩ T).card then
        (S ∩ T).card.choose p * (q - 2) ^ ((S ∩ T).card - p) *
          (q - 1) ^ (S.card + T.card - (S ∩ T).card)
      else 0 := by
  have : NeZero q := ⟨by omega⟩
  let NZ : Finset (Fin q) := Finset.univ \ {0}
  have hNZ : ∀ c : Fin q, c ∈ NZ ↔ c.val ≠ 0 := fun c ↦ by
    simp only [NZ, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and, ne_eq,
      Fin.ext_iff, Fin.val_zero]
  have hNZc : NZ.card = q - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
  have hDNZc : ((NZ ×ˢ NZ) \ NZ.image fun c ↦ (c, c)).card = (q - 1) * (q - 2) := by
    have hsub : NZ.image (fun c ↦ (c, c)) ⊆ NZ ×ˢ NZ := fun _ h ↦ by
      rcases Finset.mem_image.mp h with ⟨c, hc, rfl⟩; exact Finset.mem_product.mpr ⟨hc, hc⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_product,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hNZc]
    rcases q with _ | _ | q''
    · omega
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [show (q'' + 1) * (q'' + 1) = (q'' + 1) * q'' + (q'' + 1) by ring, Nat.add_sub_cancel,
        show q'' + 1 + 1 - 2 = q'' by omega]
  by_cases hp : p ≤ (S ∩ T).card
  · rw [ite_eq_left hp]
    let W := Finset.univ.filter fun xy : (Fin m → Fin q) × (Fin m → Fin q) ↦
      hammingSupport xy.1 = S ∧ hammingSupport xy.2 = T ∧ (commonNonzero xy.1 xy.2).card = p
    have hfixed : ∀ P ∈ (S ∩ T).powersetCard p,
        (W.filter fun xy ↦ commonNonzero xy.1 xy.2 = P).card =
        (q - 2) ^ ((S ∩ T).card - p) * (q - 1) ^ (S.card + T.card - (S ∩ T).card) := by
      intro P hP; rw [Finset.mem_powersetCard] at hP; rcases hP with ⟨hPST, hPc⟩
      let F (idx : Fin m) : Finset (Fin q × Fin q) := Finset.univ.filter fun cd ↦
        (cd.1.val ≠ 0 ↔ idx ∈ S) ∧ (cd.2.val ≠ 0 ↔ idx ∈ T) ∧
          ((cd.1.val ≠ 0 ∧ cd.1 = cd.2) ↔ idx ∈ P)
      have hcard : (W.filter fun xy ↦ commonNonzero xy.1 xy.2 = P).card =
          (Fintype.piFinset F).card :=
        Finset.card_bij (fun xy _ idx ↦ (xy.1 idx, xy.2 idx))
          (fun xy hxy ↦ by
            simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff,
              mem_hammingSupport, mem_commonNonzero] at hxy
            exact Fintype.mem_piFinset.mpr fun idx ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.1.1 idx, hxy.1.2.1 idx, hxy.2 idx⟩)
          (fun _ _ _ _ h ↦ Prod.ext (funext fun idx ↦ congrArg (fun f ↦ (f idx).1) h)
            (funext fun idx ↦ congrArg (fun f ↦ (f idx).2) h))
          (fun f hf ↦ ⟨(fun idx ↦ (f idx).1, fun idx ↦ (f idx).2), by
            have h' := fun idx ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf idx)).2
            have hP' : commonNonzero (fun idx ↦ (f idx).1) (fun idx ↦ (f idx).2) = P := by
              ext idx; exact mem_commonNonzero.trans (h' idx).2.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_,
              hP' ▸ hPc⟩, hP'⟩
            · ext idx; exact mem_hammingSupport.trans (h' idx).1
            · ext idx; exact mem_hammingSupport.trans (h' idx).2.1, rfl⟩)
      rw [hcard, Fintype.card_piFinset]
      have hcoord : ∀ idx : Fin m, (F idx).card =
          (if idx ∈ (S ∩ T) \ P then q - 2 else 1) * (if idx ∈ S ∪ T then q - 1 else 1) := by
        intro idx; by_cases hPidx : idx ∈ P
        · have hST := Finset.mem_inter.mp (hPST hPidx)
          rw [ite_eq_right (by simp [hPidx]), ite_eq_left (Finset.mem_union_left T hST.1), one_mul,
            show F idx = NZ.image (fun c ↦ (c, c)) by
              ext ⟨c, d⟩; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image, hNZ, Prod.mk.injEq, hST.1, hST.2, hPidx, iff_true]; grind,
            Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hNZc]
        · by_cases hS : idx ∈ S <;> by_cases hT : idx ∈ T
          · rw [ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hS, hT⟩, hPidx⟩),
              ite_eq_left (Finset.mem_union_left T hS), mul_comm, ← hDNZc]
            congr 1; ext ⟨c, d⟩; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_sdiff, Finset.mem_product, Finset.mem_image, hNZ, Prod.mk.injEq, hS, hT,
              hPidx, iff_true, iff_false, not_and]; grind
          · rw [ite_eq_right (by simp [hT]), ite_eq_left (Finset.mem_union_left T hS), one_mul,
              show F idx = NZ.image (fun c ↦ (c, 0)) by
                ext ⟨c, d⟩; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_image, hNZ, Prod.mk.injEq, hS, hT, hPidx, iff_true, iff_false,
                  not_and]; grind [Fin.ext_iff],
              Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hNZc]
          · rw [ite_eq_right (by simp [hS]), ite_eq_left (Finset.mem_union_right S hT), one_mul,
              show F idx = NZ.image (fun d ↦ (0, d)) by
                ext ⟨c, d⟩; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_image, hNZ, Prod.mk.injEq, hS, hT, hPidx, iff_true, iff_false,
                  not_and]; grind [Fin.ext_iff],
              Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), hNZc]
          · rw [ite_eq_right (by simp [hS]), ite_eq_right (by simp [hS, hT]), one_mul,
              show F idx = {(0, 0)} by
                ext ⟨c, d⟩; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, Prod.mk.injEq, hS, hT, hPidx, iff_false, not_and]
                grind [Fin.ext_iff], Finset.card_singleton]
      simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.card_sdiff_of_subset hPST, hPc]
      have hu := Finset.card_union_add_card_inter S T
      rw [show (S ∪ T).card = S.card + T.card - (S ∩ T).card by omega]
    rw [Finset.card_eq_sum_card_fiberwise (s := W) (t := (S ∩ T).powersetCard p)
      (f := fun xy ↦ commonNonzero xy.1 xy.2) fun xy hxy ↦ by
        simp only [W, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
          ⟨hxy.1 ▸ hxy.2.1 ▸ commonNonzero_subset_commonSupport xy.1 xy.2, hxy.2.2⟩),
      Finset.sum_congr rfl hfixed, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
      mul_assoc]
  · rw [ite_eq_right hp]
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun xy _ ⟨rfl, rfl, rfl⟩ ↦
      hp (Finset.card_le_card (commonNonzero_subset_commonSupport xy.1 xy.2)))

/-- For $q \ge 1$, the number of pairs $(x, y)$ in the $(i, j, t, p)$-Terwilliger cell equals
$\gamma_{i,j}^{t,p}$. -/
theorem card_terwilligerCell_eq_terwilligerGamma {q n i j t p : ℕ} (hq : 1 ≤ q) :
    (Finset.univ.filter fun xy : (Fin n → Fin q) × (Fin n → Fin q) ↦
      (hammingSupport xy.1).card = i ∧ (hammingSupport xy.2).card = j ∧
      (commonSupport xy.1 xy.2).card = t ∧ (commonNonzero xy.1 xy.2).card = p).card =
      terwilligerGamma q n i j t p := by
  let cell := Finset.univ.filter fun xy : (Fin n → Fin q) × (Fin n → Fin q) ↦
    (hammingSupport xy.1).card = i ∧ (hammingSupport xy.2).card = j ∧
    (commonSupport xy.1 xy.2).card = t ∧ (commonNonzero xy.1 xy.2).card = p
  by_cases hpred : terwilligerIndexPred n i j t p
  · rw [terwilligerGamma_def, ite_eq_left hpred, factorial_div_five_eq_choose hpred]
    let STset := ((Finset.univ : Finset (Fin n)).powerset ×ˢ
      (Finset.univ : Finset (Fin n)).powerset).filter
      fun ST ↦ ST.1.card = i ∧ ST.2.card = j ∧ (ST.1 ∩ ST.2).card = t
    rw [Finset.card_eq_sum_card_fiberwise (s := cell) (t := STset)
      (f := fun xy ↦ (hammingSupport xy.1, hammingSupport xy.2)) fun xy hxy ↦ by
        simp only [cell, STset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, Finset.mem_powerset, Finset.subset_univ, and_self] at hxy ⊢
        exact ⟨hxy.1, hxy.2.1, hxy.2.2.1⟩]
    have hinner : ∀ ST ∈ STset,
        (cell.filter fun xy ↦ (hammingSupport xy.1, hammingSupport xy.2) = ST).card =
        t.choose p * (q - 2) ^ (t - p) * (q - 1) ^ (i + j - t) := fun ST hST ↦ by
      simp only [STset, Finset.mem_filter] at hST
      have hf : cell.filter (fun xy ↦ (hammingSupport xy.1, hammingSupport xy.2) = ST) =
          Finset.univ.filter fun xy : (Fin n → Fin q) × (Fin n → Fin q) ↦
            hammingSupport xy.1 = ST.1 ∧ hammingSupport xy.2 = ST.2 ∧
            (commonNonzero xy.1 xy.2).card = p := by
        ext xy; simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨_, _, _, hp⟩, h12⟩ ↦ ⟨congrArg Prod.fst h12, congrArg Prod.snd h12, hp⟩,
          fun ⟨h1, h2, hp⟩ ↦ ⟨⟨h1 ▸ hST.2.1, h2 ▸ hST.2.2.1,
            by rw [commonSupport_def, h1, h2, hST.2.2.2], hp⟩, Prod.ext h1 h2⟩⟩
      rw [hf, card_pairs_with_support_and_commonNonzero hq, hST.2.1, hST.2.2.1, hST.2.2.2,
        ite_eq_left hpred.1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hc := card_subsetPairs_eq (Finset.univ : Finset (Fin n)) i j t
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    change STset.card * _ = _; rw [hc, ite_eq_left ⟨hpred.2.1, hpred.2.2.1, hpred.2.2.2⟩]; ring
  · rw [terwilligerGamma_def, ite_eq_right hpred]
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun xy _ ⟨rfl, rfl, rfl, rfl⟩ ↦
      hpred (terwilligerIndexPred_of_words xy.1 xy.2))

/-- The sum of all entries of $M_{i,j}^{t,p}$ equals $\gamma_{i,j}^{t,p}$ when $q \ge 1$. -/
theorem sum_terwilligerBasis_eq_terwilligerGamma {q n i j t p : ℕ} (hq : 1 ≤ q) :
    ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q, terwilligerBasis q n i j t p x y =
      (terwilligerGamma q n i j t p : ℝ) := by
  rw [← card_terwilligerCell_eq_terwilligerGamma hq (n := n) (i := i) (j := j) (t := t) (p := p)]
  simp only [terwilligerBasis_apply]; rw [← Fintype.sum_prod_type', Finset.sum_boole]

/-- The squared Frobenius norm $\mathrm{tr}((M_{i,j}^{t,p})^{\mathsf{T}} M_{i,j}^{t,p})$ equals
$\gamma_{i,j}^{t,p}$ when $q \ge 1$. -/
theorem trace_transpose_mul_terwilligerBasis {q n i j t p : ℕ} (hq : 1 ≤ q) :
    ((terwilligerBasis q n i j t p)ᵀ * terwilligerBasis q n i j t p).trace =
      (terwilligerGamma q n i j t p : ℝ) := by
  rw [← sum_terwilligerBasis_eq_terwilligerGamma hq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, terwilligerBasis_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

lemma terwilligerGamma_zero_zero (q n : ℕ) : terwilligerGamma q n 0 0 0 0 = 1 := by
  have h : terwilligerIndexPred n 0 0 0 0 := by simp [terwilligerIndexPred]
  rw [terwilligerGamma_def, ite_eq_left h, factorial_div_five_eq_choose h]; simp

lemma terwilligerGamma_i_zero {q n i : ℕ} (hi : i ≤ n) :
    terwilligerGamma q n i 0 0 0 = (q - 1) ^ i * n.choose i := by
  have h : terwilligerIndexPred n i 0 0 0 := by simp [terwilligerIndexPred, hi]
  rw [terwilligerGamma_def, ite_eq_left h, factorial_div_five_eq_choose h]; simp

lemma terwilligerGamma_diag_eq {q n i : ℕ} (hi : i ≤ n) :
    terwilligerGamma q n i i i i = terwilligerGamma q n i 0 0 0 := by
  have h : terwilligerIndexPred n i i i i := by simp [terwilligerIndexPred]; omega
  rw [terwilligerGamma_i_zero hi, terwilligerGamma_def, ite_eq_left h,
    factorial_div_five_eq_choose h]; simp

lemma terwilligerGamma_swap_ij (q n i j t p : ℕ) :
    terwilligerGamma q n i j t p = terwilligerGamma q n j i t p := by
  have hs : terwilligerIndexPred n i j t p ↔ terwilligerIndexPred n j i t p := by
    simp only [terwilligerIndexPred_iff]; omega
  simp only [terwilligerGamma_def, hs]; split_ifs
  · congr 1
    · congr 1; rw [add_comm i j]
    · congr 1; rw [show n + t - i - j = n + t - j - i by omega]; ring
  · rfl

/-- The counting coefficient $\gamma_{i,j}^{t,p}$ depends only on $t - p$ and the unordered
multiset $\{i, j, i + j - t - p\}$. -/
theorem terwilligerGamma_perm_triple {q n i j t p i' j' t' p' : ℕ}
    (h : terwilligerIndexPred n i j t p) (h' : terwilligerIndexPred n i' j' t' p')
    (htp : t - p = t' - p')
    (hmult : ({i, j, i + j - t - p} : Multiset ℕ) = {i', j', i' + j' - t' - p'}) :
    terwilligerGamma q n i j t p = terwilligerGamma q n i' j' t' p' := by
  rcases h with ⟨hpt, hti, htj, hijn⟩; rcases h' with ⟨hpt', hti', htj', hijn'⟩
  have hsum : i + j + (i + j - t - p) = i' + j' + (i' + j' - t' - p') := by
    simpa [add_assoc] using congrArg Multiset.sum hmult
  have hS : i + j - t = i' + j' - t' := by omega
  have hR : n + t - i - j = n + t' - i' - j' := by omega
  let f : ℕ → ℕ := fun z ↦ ((i + j - t) - z).factorial
  have hmap := congrArg (fun M : Multiset ℕ ↦ (M.map f).prod) hmult
  have h1 : (({i, j, i + j - t - p} : Multiset ℕ).map f).prod =
      (j - t).factorial * (i - t).factorial * p.factorial := by
    simp [f, show i + j - t - i = j - t by omega, show i + j - t - j = i - t by omega,
      show i + j - t - (i + j - t - p) = p by omega, mul_assoc]
  have h2 : (({i', j', i' + j' - t' - p'} : Multiset ℕ).map f).prod =
      (j' - t').factorial * (i' - t').factorial * p'.factorial := by
    simp [f, show i + j - t - i' = j' - t' by omega, show i + j - t - j' = i' - t' by omega,
      show i + j - t - (i' + j' - t' - p') = p' by omega, mul_assoc]
  rw [h1, h2] at hmap
  have hden :
      p.factorial * (t - p).factorial * (i - t).factorial * (j - t).factorial *
        (n + t - i - j).factorial =
      p'.factorial * (t' - p').factorial * (i' - t').factorial * (j' - t').factorial *
        (n + t' - i' - j').factorial := by
    rw [htp, hR]
    calc _ = ((j - t).factorial * (i - t).factorial * p.factorial) *
              ((t' - p').factorial * (n + t' - i' - j').factorial) := by ring
      _ = ((j' - t').factorial * (i' - t').factorial * p'.factorial) *
            ((t' - p').factorial * (n + t' - i' - j').factorial) := by rw [hmap]
      _ = _ := by ring
  rw [terwilligerGamma_def, ite_eq_left ⟨hpt, hti, htj, hijn⟩,
    terwilligerGamma_def, ite_eq_left ⟨hpt', hti', htj', hijn'⟩, hden, hS, htp]

/-! ### Section 4: Automorphism Group $\mathrm{Aut}_0(q, n)$ and Matrix Averaging -/

/-- The zero-fixing automorphism group $\mathrm{Aut}_0(q, n) \cong S_{q-1} \wr S_n$ of $H(n, q)$. -/
abbrev HammingAutZero (q n : ℕ) :=
  Equiv.Perm (Fin n) × (Fin n → Equiv.Perm {c : Fin q // c.val ≠ 0})

/-- Action of $\pi \in \mathrm{Aut}_0(q, n)$ on $x : \mathrm{Fin}\, n \to \mathrm{Fin}\, q$. -/
def hammingAutZeroAct {q n : ℕ} (π : HammingAutZero q n) (x : Fin n → Fin q) : Fin n → Fin q :=
  fun m ↦ let v := x (π.1⁻¹ m); if h : v.val ≠ 0 then (π.2 m ⟨v, h⟩).1 else v

/-- Identity element of $\mathrm{Aut}_0(q, n)$. -/
def hammingAutZeroOne (q n : ℕ) : HammingAutZero q n := (1, fun _ ↦ 1)

/-- Wreath-product composition in $\mathrm{Aut}_0(q, n)$. -/
def hammingAutZeroComp {q n : ℕ} (π₁ π₂ : HammingAutZero q n) : HammingAutZero q n :=
  (π₁.1 * π₂.1, fun m ↦ π₁.2 m * π₂.2 (π₁.1⁻¹ m))

/-- Inverse element in $\mathrm{Aut}_0(q, n)$. -/
def hammingAutZeroInv {q n : ℕ} (π : HammingAutZero q n) : HammingAutZero q n :=
  (π.1⁻¹, fun m ↦ (π.2 (π.1 m))⁻¹)

lemma hammingAutZeroAct_one {q n : ℕ} (x : Fin n → Fin q) :
    hammingAutZeroAct (hammingAutZeroOne q n) x = x := by
  ext m; simp only [hammingAutZeroAct, hammingAutZeroOne, inv_one, Equiv.Perm.one_apply]
  split_ifs <;> rfl

lemma hammingAutZeroAct_comp {q n : ℕ} (π₁ π₂ : HammingAutZero q n) (x : Fin n → Fin q) :
    hammingAutZeroAct (hammingAutZeroComp π₁ π₂) x =
      hammingAutZeroAct π₁ (hammingAutZeroAct π₂ x) := by
  funext m; have hinv : (π₁.1 * π₂.1)⁻¹ m = π₂.1⁻¹ (π₁.1⁻¹ m) := by simp [mul_inv_rev]
  change (if h : (x ((π₁.1 * π₂.1)⁻¹ m)).val ≠ 0 then
      ((π₁.2 m * π₂.2 (π₁.1⁻¹ m)) ⟨x ((π₁.1 * π₂.1)⁻¹ m), h⟩).1 else x ((π₁.1 * π₂.1)⁻¹ m)) =
    (if h : (hammingAutZeroAct π₂ x (π₁.1⁻¹ m)).val ≠ 0 then
      (π₁.2 m ⟨hammingAutZeroAct π₂ x (π₁.1⁻¹ m), h⟩).1 else hammingAutZeroAct π₂ x (π₁.1⁻¹ m))
  by_cases h : (x (π₂.1⁻¹ (π₁.1⁻¹ m))).val ≠ 0
  · have h1 : (x ((π₁.1 * π₂.1)⁻¹ m)).val ≠ 0 := by rwa [hinv]
    have hact : hammingAutZeroAct π₂ x (π₁.1⁻¹ m) =
        (π₂.2 (π₁.1⁻¹ m) ⟨x (π₂.1⁻¹ (π₁.1⁻¹ m)), h⟩).1 := by
      simp only [hammingAutZeroAct, dite_eq_left h]
    have h2 : (hammingAutZeroAct π₂ x (π₁.1⁻¹ m)).val ≠ 0 := by
      rw [hact]; exact (π₂.2 (π₁.1⁻¹ m) ⟨x (π₂.1⁻¹ (π₁.1⁻¹ m)), h⟩).2
    rw [dite_eq_left h1, dite_eq_left h2]; apply congrArg Subtype.val
    simp only [Equiv.Perm.mul_apply, hact]
    exact congrArg (π₁.2 m) (congrArg (π₂.2 (π₁.1⁻¹ m)) (Subtype.ext (congrArg x hinv)))
  · have h1 : ¬ (x ((π₁.1 * π₂.1)⁻¹ m)).val ≠ 0 := by rwa [hinv]
    have hact : hammingAutZeroAct π₂ x (π₁.1⁻¹ m) = x (π₂.1⁻¹ (π₁.1⁻¹ m)) := by
      simp only [hammingAutZeroAct, dite_eq_right h]
    rw [dite_eq_right h1, dite_eq_right (by rw [hact]; exact h), hact, hinv]

private lemma hammingAutZeroComp_one_left {q n : ℕ} (π : HammingAutZero q n) :
    hammingAutZeroComp (hammingAutZeroOne q n) π = π := by
  ext : 1 <;> simp [hammingAutZeroComp, hammingAutZeroOne]

private lemma hammingAutZeroComp_inv_left {q n : ℕ} (π : HammingAutZero q n) :
    hammingAutZeroComp (hammingAutZeroInv π) π = hammingAutZeroOne q n := by
  ext : 1 <;> simp [hammingAutZeroComp, hammingAutZeroInv, hammingAutZeroOne]

private lemma hammingAutZeroComp_inv_right {q n : ℕ} (π : HammingAutZero q n) :
    hammingAutZeroComp π (hammingAutZeroInv π) = hammingAutZeroOne q n := by
  ext : 1 <;> simp [hammingAutZeroComp, hammingAutZeroInv, hammingAutZeroOne]

private lemma hammingAutZeroComp_assoc {q n : ℕ} (π₁ π₂ π₃ : HammingAutZero q n) :
    hammingAutZeroComp (hammingAutZeroComp π₁ π₂) π₃ =
      hammingAutZeroComp π₁ (hammingAutZeroComp π₂ π₃) := by
  ext : 1
  · exact mul_assoc _ _ _
  · funext m; simp [hammingAutZeroComp, mul_assoc]

/-- Bijection on $\mathrm{Fin}\, n \to \mathrm{Fin}\, q$ induced by $\pi \in \mathrm{Aut}_0(q, n)$.
-/
def hammingAutZeroEquiv {q n : ℕ} (π : HammingAutZero q n) :
    (Fin n → Fin q) ≃ (Fin n → Fin q) where
  toFun := hammingAutZeroAct π
  invFun := hammingAutZeroAct (hammingAutZeroInv π)
  left_inv x := by rw [← hammingAutZeroAct_comp, hammingAutZeroComp_inv_left, hammingAutZeroAct_one]
  right_inv x := by
    rw [← hammingAutZeroAct_comp, hammingAutZeroComp_inv_right, hammingAutZeroAct_one]

@[simp] lemma hammingAutZeroEquiv_apply {q n : ℕ} (π : HammingAutZero q n) (x : Fin n → Fin q) :
    hammingAutZeroEquiv π x = hammingAutZeroAct π x := rfl

lemma hammingAutZeroAct_zero {q n : ℕ} [NeZero q] (π : HammingAutZero q n) :
    hammingAutZeroAct π 0 = 0 := by ext m; simp [hammingAutZeroAct]

lemma mem_hammingSupport_hammingAutZeroAct {q n : ℕ} (π : HammingAutZero q n)
    (x : Fin n → Fin q) (m : Fin n) :
    m ∈ hammingSupport (hammingAutZeroAct π x) ↔ π.1⁻¹ m ∈ hammingSupport x := by
  simp only [mem_hammingSupport, hammingAutZeroAct]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ (π.2 m ⟨x (π.1⁻¹ m), h⟩).2⟩
  · exact ⟨fun h' ↦ (h h').elim, fun h' ↦ (h h').elim⟩

lemma card_hammingSupport_hammingAutZeroAct {q n : ℕ} (π : HammingAutZero q n)
    (x : Fin n → Fin q) :
    (hammingSupport (hammingAutZeroAct π x)).card = (hammingSupport x).card :=
  Finset.card_bij (fun m _ ↦ π.1⁻¹ m)
    (fun m hm ↦ (mem_hammingSupport_hammingAutZeroAct π x m).mp hm)
    (fun _ _ _ _ h ↦ π.1⁻¹.injective h)
    (fun m hm ↦ ⟨π.1 m, (mem_hammingSupport_hammingAutZeroAct π x (π.1 m)).mpr (by simpa using hm),
      by simp⟩)

lemma card_commonSupport_hammingAutZeroAct {q n : ℕ} (π : HammingAutZero q n)
    (x y : Fin n → Fin q) :
    (commonSupport (hammingAutZeroAct π x) (hammingAutZeroAct π y)).card =
      (commonSupport x y).card :=
  Finset.card_bij (fun m _ ↦ π.1⁻¹ m)
    (fun m hm ↦ by
      rw [commonSupport_def, Finset.mem_inter] at hm ⊢
      exact ⟨(mem_hammingSupport_hammingAutZeroAct π x m).mp hm.1,
        (mem_hammingSupport_hammingAutZeroAct π y m).mp hm.2⟩)
    (fun _ _ _ _ h ↦ π.1⁻¹.injective h)
    (fun m hm ↦ ⟨π.1 m, by
      rw [commonSupport_def, Finset.mem_inter] at hm ⊢
      rw [mem_hammingSupport_hammingAutZeroAct, mem_hammingSupport_hammingAutZeroAct]
      simpa using hm, by simp⟩)

lemma card_commonNonzero_hammingAutZeroAct {q n : ℕ} (π : HammingAutZero q n)
    (x y : Fin n → Fin q) :
    (commonNonzero (hammingAutZeroAct π x) (hammingAutZeroAct π y)).card =
      (commonNonzero x y).card := by
  have hmem : ∀ m : Fin n,
      m ∈ commonNonzero (hammingAutZeroAct π x) (hammingAutZeroAct π y) ↔
        π.1⁻¹ m ∈ commonNonzero x y := fun m ↦ by
    simp only [mem_commonNonzero, hammingAutZeroAct]
    by_cases hx : (x (π.1⁻¹ m)).val ≠ 0
    · by_cases hy : (y (π.1⁻¹ m)).val ≠ 0
      · rw [dite_eq_left hx, dite_eq_left hy]
        refine ⟨fun ⟨_, heq⟩ ↦ ⟨hx, congrArg Subtype.val ((π.2 m).injective (Subtype.ext heq))⟩,
          fun ⟨_, heq⟩ ↦ ⟨(π.2 m ⟨x (π.1⁻¹ m), hx⟩).2, congrArg (fun z ↦ (π.2 m z).1)
            (Subtype.ext heq : (⟨x (π.1⁻¹ m), hx⟩ : {c : Fin q // c.val ≠ 0}) = ⟨y (π.1⁻¹ m), hy⟩)⟩⟩
      · rw [dite_eq_left hx, dite_eq_right hy]
        exact ⟨fun ⟨_, heq⟩ ↦ (hy (heq ▸ (π.2 m ⟨x (π.1⁻¹ m), hx⟩).2)).elim,
          fun ⟨_, heq⟩ ↦ (hy (heq ▸ hx)).elim⟩
    · rw [dite_eq_right hx]
      exact ⟨fun ⟨h, _⟩ ↦ (hx h).elim, fun ⟨h, _⟩ ↦ (hx h).elim⟩
  exact Finset.card_bij (fun m _ ↦ π.1⁻¹ m) (fun m hm ↦ (hmem m).mp hm)
    (fun _ _ _ _ h ↦ π.1⁻¹.injective h)
    (fun m hm ↦ ⟨π.1 m, (hmem (π.1 m)).mpr (by simpa using hm), by simp⟩)

lemma hammingDist_hammingAutZeroAct {q n : ℕ} (π : HammingAutZero q n) (x y : Fin n → Fin q) :
    hammingDist (hammingAutZeroAct π x) (hammingAutZeroAct π y) = hammingDist x y := by
  rw [hammingDist_eq_support_card, hammingDist_eq_support_card,
    card_hammingSupport_hammingAutZeroAct, card_hammingSupport_hammingAutZeroAct,
    card_commonSupport_hammingAutZeroAct, card_commonNonzero_hammingAutZeroAct]

private lemma exists_perm_of_card_fiber_eq {α β : Type*} [Fintype α] [DecidableEq β]
    (f g : α → β) (hcard : ∀ b, (Finset.univ.filter fun a ↦ f a = b).card =
      (Finset.univ.filter fun a ↦ g a = b).card) :
    ∃ σ : Equiv.Perm α, ∀ a, g (σ a) = f a := by
  classical
  let e := fun b ↦ Fintype.equivOfCardEq (α := {a : α // f a = b}) (β := {a : α // g a = b})
    (by simpa [Fintype.card_subtype] using hcard b)
  exact ⟨((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv g), fun a ↦ (e (f a) ⟨a, rfl⟩).2⟩

private lemma exists_perm_map_pair {α : Type*} {a₁ b₁ a₂ b₂ : α}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) : ∃ e : Equiv.Perm α, e a₁ = a₂ ∧ e b₁ = b₂ := by
  classical
  let e₁ : Equiv.Perm α := Equiv.swap a₁ a₂
  have hb : e₁ b₁ ≠ a₂ := fun h ↦ h1 (e₁.injective (by simp [e₁, h]))
  refine ⟨Equiv.swap (e₁ b₁) b₂ * e₁, ?_, by simp⟩
  simp only [Equiv.Perm.mul_apply, e₁, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hb.symm h2

/-- The group $\mathrm{Aut}_0(q, n)$ acts transitively on every Terwilliger cell. -/
theorem exists_hammingAutZeroAct_eq {q n : ℕ} {x₁ y₁ x₂ y₂ : Fin n → Fin q}
    (hi : (hammingSupport x₁).card = (hammingSupport x₂).card)
    (hj : (hammingSupport y₁).card = (hammingSupport y₂).card)
    (ht : (commonSupport x₁ y₁).card = (commonSupport x₂ y₂).card)
    (hp : (commonNonzero x₁ y₁).card = (commonNonzero x₂ y₂).card) :
    ∃ π : HammingAutZero q n, hammingAutZeroAct π x₁ = x₂ ∧ hammingAutZeroAct π y₁ = y₂ := by
  let col (x y : Fin n → Fin q) (m : Fin n) : Fin 5 :=
    if (x m).val ≠ 0 then (if (y m).val ≠ 0 then if x m = y m then 0 else 1 else 2)
    else if (y m).val ≠ 0 then 3 else 4
  have hcol_card : ∀ (x y : Fin n → Fin q) (b : Fin 5),
      (Finset.univ.filter fun m ↦ col x y m = b).card = match b with
        | ⟨0, _⟩ => (commonNonzero x y).card
        | ⟨1, _⟩ => (commonSupport x y).card - (commonNonzero x y).card
        | ⟨2, _⟩ => (hammingSupport x).card - (commonSupport x y).card
        | ⟨3, _⟩ => (hammingSupport y).card - (commonSupport x y).card
        | ⟨4, _⟩ => n + (commonSupport x y).card - (hammingSupport x).card -
            (hammingSupport y).card := by
    intro x y b; fin_cases b <;> dsimp only
    · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_commonNonzero,
        col]; split_ifs <;> grind [Fin.ext_iff]
    · rw [← Finset.card_sdiff_of_subset (commonNonzero_subset_commonSupport x y)]
      congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        mem_commonSupport, mem_commonNonzero, col]; split_ifs <;> grind [Fin.ext_iff]
    · rw [commonSupport_def, ← Finset.card_sdiff_of_subset Finset.inter_subset_left]
      congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_inter, mem_hammingSupport, col]; split_ifs <;> grind [Fin.ext_iff]
    · rw [commonSupport_def, ← Finset.card_sdiff_of_subset Finset.inter_subset_right]
      congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_inter, mem_hammingSupport, col]; split_ifs <;> grind [Fin.ext_iff]
    · have hs : Finset.univ.filter (fun m ↦ col x y m = ⟨4, by decide⟩) =
          Finset.univ \ (hammingSupport x ∪ hammingSupport y) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_union, mem_hammingSupport, col]; split_ifs <;> grind [Fin.ext_iff]
      rw [hs, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      have hu := Finset.card_union_add_card_inter (hammingSupport x) (hammingSupport y)
      change (hammingSupport x ∪ hammingSupport y).card + (commonSupport x y).card = _ at hu
      have hle : (hammingSupport x ∪ hammingSupport y).card ≤ n := by
        simpa using Finset.card_le_univ (hammingSupport x ∪ hammingSupport y)
      omega
  obtain ⟨σ, hσ⟩ := exists_perm_of_card_fiber_eq (col x₁ y₁) (col x₂ y₂) fun b ↦ by
    rw [hcol_card, hcol_card]; fin_cases b <;> simp [hi, hj, ht, hp]
  have hcoord : ∀ m : Fin n, ∃ e : Equiv.Perm {c : Fin q // c.val ≠ 0},
      (if h : (x₁ (σ⁻¹ m)).val ≠ 0 then (e ⟨x₁ (σ⁻¹ m), h⟩).1 else x₁ (σ⁻¹ m)) = x₂ m ∧
      (if h : (y₁ (σ⁻¹ m)).val ≠ 0 then (e ⟨y₁ (σ⁻¹ m), h⟩).1 else y₁ (σ⁻¹ m)) = y₂ m := by
    intro m; set m1 := σ⁻¹ m
    have hc : col x₂ y₂ m = col x₁ y₁ m1 := by have := hσ m1; simpa [m1] using this
    by_cases hx1 : (x₁ m1).val ≠ 0 <;> by_cases hy1 : (y₁ m1).val ≠ 0
    · by_cases hxy1 : x₁ m1 = y₁ m1
      · have h0 : col x₂ y₂ m = 0 := by
          rw [hc]; simp only [col, ite_eq_left hx1, ite_eq_left hy1, ite_eq_left hxy1]
        have h2 : (x₂ m).val ≠ 0 ∧ (y₂ m).val ≠ 0 ∧ x₂ m = y₂ m := by
          simp only [col] at h0; split_ifs at h0 <;> simp_all
        refine ⟨Equiv.swap ⟨x₁ m1, hx1⟩ ⟨x₂ m, h2.1⟩,
          by rw [dite_eq_left hx1, Equiv.swap_apply_left], ?_⟩
        rw [dite_eq_left hy1,
          show (⟨y₁ m1, hy1⟩ : {c : Fin q // c.val ≠ 0}) = ⟨x₁ m1, hx1⟩ from Subtype.ext hxy1.symm,
          Equiv.swap_apply_left]; exact h2.2.2
      · have h1 : col x₂ y₂ m = 1 := by
          rw [hc]; simp only [col, ite_eq_left hx1, ite_eq_left hy1, ite_eq_right hxy1]
        have h2 : (x₂ m).val ≠ 0 ∧ (y₂ m).val ≠ 0 ∧ x₂ m ≠ y₂ m := by
          simp only [col] at h1; split_ifs at h1 <;> simp_all
        obtain ⟨e, he1, he2⟩ := exists_perm_map_pair
          (a₁ := (⟨x₁ m1, hx1⟩ : {c : Fin q // c.val ≠ 0})) (b₁ := ⟨y₁ m1, hy1⟩)
          (a₂ := ⟨x₂ m, h2.1⟩) (b₂ := ⟨y₂ m, h2.2.1⟩)
          (fun h ↦ hxy1 (congrArg Subtype.val h)) (fun h ↦ h2.2.2 (congrArg Subtype.val h))
        exact ⟨e, by rw [dite_eq_left hx1, he1], by rw [dite_eq_left hy1, he2]⟩
    · have h2c : col x₂ y₂ m = 2 := by
        rw [hc]; simp only [col, ite_eq_left hx1, ite_eq_right hy1]
      have h2 : (x₂ m).val ≠ 0 ∧ (y₂ m).val = 0 := by
        simp only [col] at h2c; split_ifs at h2c <;> simp_all
      exact ⟨Equiv.swap ⟨x₁ m1, hx1⟩ ⟨x₂ m, h2.1⟩,
        by rw [dite_eq_left hx1, Equiv.swap_apply_left],
        by rw [dite_eq_right hy1]; exact Fin.ext ((not_not.mp hy1).trans h2.2.symm)⟩
    · have h3c : col x₂ y₂ m = 3 := by
        rw [hc]; simp only [col, ite_eq_right hx1, ite_eq_left hy1]
      have h2 : (x₂ m).val = 0 ∧ (y₂ m).val ≠ 0 := by
        simp only [col] at h3c; split_ifs at h3c <;> simp_all
      exact ⟨Equiv.swap ⟨y₁ m1, hy1⟩ ⟨y₂ m, h2.2⟩,
        by rw [dite_eq_right hx1]; exact Fin.ext ((not_not.mp hx1).trans h2.1.symm),
        by rw [dite_eq_left hy1, Equiv.swap_apply_left]⟩
    · have h4c : col x₂ y₂ m = 4 := by
        rw [hc]; simp only [col, ite_eq_right hx1, ite_eq_right hy1]
      have h2 : (x₂ m).val = 0 ∧ (y₂ m).val = 0 := by
        simp only [col] at h4c; split_ifs at h4c <;> simp_all
      exact ⟨1, by rw [dite_eq_right hx1]; exact Fin.ext ((not_not.mp hx1).trans h2.1.symm),
        by rw [dite_eq_right hy1]; exact Fin.ext ((not_not.mp hy1).trans h2.2.symm)⟩
  choose f hf1 hf2 using hcoord; exact ⟨(σ, f), funext hf1, funext hf2⟩

/-- Conjugation of $R$ by the permutation induced by $\pi \in \mathrm{Aut}_0(q, n)$. -/
def permuteMatrix {q n : ℕ} (π : HammingAutZero q n)
    (R : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ :=
  R.submatrix (hammingAutZeroAct π) (hammingAutZeroAct π)

lemma permuteMatrix_def {q n : ℕ} (π : HammingAutZero q n)
    (R : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ) :
    permuteMatrix π R = R.submatrix (hammingAutZeroAct π) (hammingAutZeroAct π) := rfl

@[simp] lemma permuteMatrix_apply {q n : ℕ} (π : HammingAutZero q n)
    (R : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ) (x y : Fin n → Fin q) :
    permuteMatrix π R x y = R (hammingAutZeroAct π x) (hammingAutZeroAct π y) := rfl

/-- Uniform average of $R$ over $\mathrm{Aut}_0(q, n)$. -/
noncomputable def avgAutZero {q n : ℕ} (R : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ :=
  ((Fintype.card (HammingAutZero q n) : ℝ)⁻¹) • ∑ π : HammingAutZero q n, permuteMatrix π R

lemma avgAutZero_def {q n : ℕ} (R : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ) :
    avgAutZero R = ((Fintype.card (HammingAutZero q n) : ℝ)⁻¹) •
      ∑ π : HammingAutZero q n, permuteMatrix π R := rfl

lemma avgAutZero_apply {q n : ℕ} (R : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ)
    (x y : Fin n → Fin q) :
    avgAutZero R x y = ((Fintype.card (HammingAutZero q n) : ℝ)⁻¹) *
      ∑ π : HammingAutZero q n, R (hammingAutZeroAct π x) (hammingAutZeroAct π y) := by
  simp [avgAutZero, Matrix.sum_apply]

/-- Averaging over $\mathrm{Aut}_0(q, n)$ preserves positive semidefiniteness. -/
theorem posSemidef_avgAutZero {q n : ℕ} {R : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ}
    (hR : R.PosSemidef) : (avgAutZero R).PosSemidef := by
  rw [avgAutZero_def]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Matrix.posSemidef_sum Finset.univ fun π _ ↦
    (Matrix.posSemidef_submatrix_equiv (hammingAutZeroEquiv π)).mpr hR

/-- The $\mathrm{Aut}_0(q, n)$-average of any real matrix $R$ lies in the Terwilliger algebra,
with explicit expansion in the Terwilliger basis. -/
theorem avgAutZero_eq_sum_terwilligerBasis {q n : ℕ}
    (R : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ) :
    avgAutZero R =
      ∑ idx ∈ terwilligerIndexSet n,
        ((∑ x, ∑ y, terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 x y * R x y) /
          (terwilligerGamma q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 : ℝ)) •
          terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by
  ext x y; rw [avgAutZero_apply, Matrix.sum_apply]
  set i0 := (hammingSupport x).card; set j0 := (hammingSupport y).card
  set t0 := (commonSupport x y).card; set p0 := (commonNonzero x y).card
  set idx0 : ℕ × ℕ × ℕ × ℕ := (i0, j0, t0, p0)
  have hmem0 : idx0 ∈ terwilligerIndexSet n :=
    mem_terwilligerIndexSet.mpr (terwilligerIndexPred_of_words x y)
  have hsingle :
      ∑ idx ∈ terwilligerIndexSet n,
        (((∑ u, ∑ v, terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 u v * R u v) /
          (terwilligerGamma q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 : ℝ)) •
          terwilligerBasis q n idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) x y =
      (∑ u, ∑ v, terwilligerBasis q n i0 j0 t0 p0 u v * R u v) /
        (terwilligerGamma q n i0 j0 t0 p0 : ℝ) := by
    rw [Finset.sum_eq_single idx0]
    · simp [idx0, i0, j0, t0, p0]
    · intro idx _ hne; simp only [Matrix.smul_apply, smul_eq_mul, terwilligerBasis_apply_eq_ite]
      exact mul_eq_zero_of_right _ (ite_eq_right hne.symm)
    · intro hnot; exact (hnot hmem0).elim
  rw [hsingle]
  let cell : Finset ((Fin n → Fin q) × (Fin n → Fin q)) :=
    Finset.univ.filter fun uv ↦
      (hammingSupport uv.1).card = i0 ∧ (hammingSupport uv.2).card = j0 ∧
      (commonSupport uv.1 uv.2).card = t0 ∧ (commonNonzero uv.1 uv.2).card = p0
  have hcell_card : cell.card = terwilligerGamma q n i0 j0 t0 p0 := by
    by_cases hn : n = 0
    · subst hn
      have he : ∀ s : Finset (Fin 0), s.card = 0 := fun s ↦ by
        rw [Finset.eq_empty_of_isEmpty s, Finset.card_empty]
      have h0 : i0 = 0 ∧ j0 = 0 ∧ t0 = 0 ∧ p0 = 0 := ⟨he _, he _, he _, he _⟩
      rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, terwilligerGamma_zero_zero, Finset.card_eq_one]
      refine ⟨(x, y), ?_⟩; ext ⟨u, v⟩
      simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
      exact ⟨fun _ ↦ ⟨funext fun m ↦ Fin.elim0 m, funext fun m ↦ Fin.elim0 m⟩,
        fun _ ↦ ⟨he _, he _, he _, he _⟩⟩
    · exact card_terwilligerCell_eq_terwilligerGamma (Nat.succ_le_of_lt
        (lt_of_le_of_lt (Nat.zero_le _) (x ⟨0, Nat.pos_of_ne_zero hn⟩).isLt))
  let orb (π : HammingAutZero q n) := (hammingAutZeroAct π x, hammingAutZeroAct π y)
  have horb_mem : ∀ π, orb π ∈ cell := fun π ↦ by
    simp only [cell, orb, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨card_hammingSupport_hammingAutZeroAct π x, card_hammingSupport_hammingAutZeroAct π y,
      card_commonSupport_hammingAutZeroAct π x y, card_commonNonzero_hammingAutZeroAct π x y⟩
  let stab := Finset.univ.filter fun π : HammingAutZero q n ↦ orb π = (x, y)
  have hfiber_card : ∀ uv ∈ cell,
      (Finset.univ.filter fun π : HammingAutZero q n ↦ orb π = uv).card = stab.card := by
    rintro ⟨u, v⟩ huv; simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    obtain ⟨τ, hτ1, hτ2⟩ := exists_hammingAutZeroAct_eq huv.1.symm huv.2.1.symm huv.2.2.1.symm
      huv.2.2.2.symm
    refine Finset.card_bij (fun π _ ↦ hammingAutZeroComp (hammingAutZeroInv τ) π)
      (fun π hπ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab, orb, Prod.mk.injEq] at hπ ⊢
        exact ⟨by rw [hammingAutZeroAct_comp, hπ.1, ← hτ1, ← hammingAutZeroAct_comp,
            hammingAutZeroComp_inv_left, hammingAutZeroAct_one],
          by rw [hammingAutZeroAct_comp, hπ.2, ← hτ2, ← hammingAutZeroAct_comp,
            hammingAutZeroComp_inv_left, hammingAutZeroAct_one]⟩)
      (fun _ _ _ _ heq ↦ by
        have h1 := congrArg (hammingAutZeroComp τ) heq
        rwa [← hammingAutZeroComp_assoc, ← hammingAutZeroComp_assoc, hammingAutZeroComp_inv_right,
          hammingAutZeroComp_one_left, hammingAutZeroComp_one_left] at h1)
      (fun π hπ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab, orb, Prod.mk.injEq] at hπ
        exact ⟨hammingAutZeroComp τ π, by simp only [Finset.mem_filter, Finset.mem_univ, orb,
            hammingAutZeroAct_comp, hπ.1, hπ.2, hτ1, hτ2, and_self],
          by rw [← hammingAutZeroComp_assoc, hammingAutZeroComp_inv_left,
            hammingAutZeroComp_one_left]⟩)
  have hsum_R : ∑ π : HammingAutZero q n, R (hammingAutZeroAct π x) (hammingAutZeroAct π y) =
      (stab.card : ℝ) * ∑ uv ∈ cell, R uv.1 uv.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := cell) (g := orb)
      (fun π _ ↦ horb_mem π) (fun π ↦ R (orb π).1 (orb π).2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2], Finset.sum_const,
      nsmul_eq_mul, hfiber_card uv huv]
  have hcard_G : Fintype.card (HammingAutZero q n) = stab.card * cell.card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (t := cell) (f := orb)
      (fun π _ ↦ horb_mem π), Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hsum_cell :
      ∑ u, ∑ v, terwilligerBasis q n i0 j0 t0 p0 u v * R u v = ∑ uv ∈ cell, R uv.1 uv.2 := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [terwilligerBasis_apply]
  have hstab_ne : (stab.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt
    (Finset.card_pos.mpr ⟨hammingAutZeroOne q n, by simp [stab, orb, hammingAutZeroAct_one]⟩))
  have hcell_ne : (cell.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt
    (Finset.card_pos.mpr ⟨(x, y), by simp [cell, i0, j0, t0, p0]⟩))
  rw [hsum_R, hsum_cell, ← hcell_card, hcard_G, Nat.cast_mul]; field_simp [hstab_ne, hcell_ne]


/-! ### Section 5: Concrete Non-Degenerate Witness ($q = 3, n = 2$) -/

/-- Concrete evaluation of $\gamma_{i,j}^{t,p}$ for $H(2, 3)$. -/
theorem terwilligerGamma_three_two :
    terwilligerGamma 3 2 1 1 1 0 = 4 ∧ terwilligerGamma 3 2 2 1 1 1 = 8 := by
  constructor <;> decide

end AssociationScheme
