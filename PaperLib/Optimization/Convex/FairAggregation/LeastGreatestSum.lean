module

public import PaperLib.Optimization.Convex.FairAggregation.AlphaLambda
public import PaperLib.Optimization.Convex.FairAggregation.Owa
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.MeanInequalities

/-!
# Least-$k$ and Greatest-$k$ Sums, Vector Composition, and Fair Utility Calculus

Reusable optimization infrastructure for the sum of the $k$ smallest coordinates (`sumLeast`),
the sum of the $k$ largest coordinates (`sumGreatest`), their powerset infimum/supremum
characterizations and complement duality, nonsmoothness at the origin, coordinatewise-monotone
vector composition of concave/convex functions, and utility calculus for proportional fairness
(`propFair`), geometric mean (`geomMean`), harmonic mean (`harmonicMean`), and $\alpha$-fairness
(`alphaFairness`). All proofs use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Optimization.sumLeastWeights`, `PaperLib.Optimization.sumLeast`,
  `PaperLib.Optimization.sumGreatest`: least-$k$ indicator weights, least-$k$ sum, and
  greatest-$k$ sum.
- `PaperLib.Optimization.propFair`, `PaperLib.Optimization.geomMean`,
  `PaperLib.Optimization.harmonicMean`: proportional fairness, geometric mean, and harmonic mean.

## Main results

- **Powerset variational characterization and duality**:
  `PaperLib.Optimization.sumLeast_eq_inf_powersetCard`,
  `PaperLib.Optimization.sumGreatest_eq_sup_powersetCard`,
  `PaperLib.Optimization.sumLeast_eq_sum_sub_sumGreatest`,
  `PaperLib.Optimization.sumGreatest_eq_sum_sub_sumLeast`.
- **Nonsmoothness**: `PaperLib.Optimization.not_differentiableAt_sumLeast_zero`,
  `PaperLib.Optimization.not_differentiableAt_sumGreatest_zero`.
- **Vector composition and fair utility calculus**:
  `PaperLib.Optimization.concaveOn_comp_pi_of_monotoneOn`,
  `PaperLib.Optimization.convexOn_comp_pi_of_monotoneOn`,
  `PaperLib.Optimization.concaveOn_propFair_pos`,
  `PaperLib.Optimization.concaveOn_geomMean_nonneg`,
  `PaperLib.Optimization.geomMean_le_arithMean`,
  `PaperLib.Optimization.concaveOn_harmonicMean_pos`,
  `PaperLib.Optimization.harmonicMean_le_geomMean`,
  `PaperLib.Optimization.concaveOn_alphaFairness_pos`.

## References

- Włodzimierz Ogryczak, Hanan Luss, Michał Pióro, Dritan Nace, Artur Tomaszewski,
  *Fair Optimization and Networks: A Survey*, Journal of Applied Mathematics (2014), 612018.
- Laurent Massoulié, *Structural properties of proportional fairness: stability and
  insensitivity*, Annals of Applied Probability 17 (2007), 809–839.
- Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press (2004).
-/

public section

namespace PaperLib.Optimization

/-! ### Least-$k$ weights and sum of the $k$ smallest coordinates -/

section SumLeast

/-- The unnormalized OWA weight vector placing weight `1` on the `k` smallest coordinates
(`(j : ℕ) < k`) and `0` on the remaining coordinates. -/
def sumLeastWeights (p k : ℕ) : Fin p → ℝ :=
  fun j ↦ if (j : ℕ) < k then 1 else 0

/-- Definitional equality for `PaperLib.Optimization.sumLeastWeights`. -/
lemma sumLeastWeights_def (p k : ℕ) :
    sumLeastWeights p k = fun j : Fin p ↦ if (j : ℕ) < k then 1 else 0 := (rfl)

@[grind =] lemma sumLeastWeights_apply (p k : ℕ) (j : Fin p) :
    sumLeastWeights p k j = if (j : ℕ) < k then 1 else 0 := (rfl)

/-- Every entry of `sumLeastWeights p k` is nonnegative. -/
theorem sumLeastWeights_nonneg (p k : ℕ) (j : Fin p) : 0 ≤ sumLeastWeights p k j := by
  simp only [sumLeastWeights_apply]
  split_ifs <;> norm_num

/-- `sumLeastWeights p k` is nonincreasing (`Antitone`) in the rank index. -/
theorem antitone_sumLeastWeights (p k : ℕ) : Antitone (sumLeastWeights p k) := by
  intro i j hij
  simp only [sumLeastWeights_apply]
  split_ifs with hj hi
  · exact le_rfl
  · exfalso
    have : (i : ℕ) ≤ (j : ℕ) := hij
    omega
  · exact zero_le_one
  · exact le_rfl

/-- The sum of the `k` smallest coordinates of `x : Fin p → ℝ`. -/
noncomputable def sumLeast (p k : ℕ) (x : Fin p → ℝ) : ℝ :=
  owaOp (sumLeastWeights p k) x

/-- Definitional equality for `PaperLib.Optimization.sumLeast`. -/
lemma sumLeast_def (p k : ℕ) (x : Fin p → ℝ) :
    sumLeast p k x = owaOp (sumLeastWeights p k) x := (rfl)

/-- Permutation symmetry: permuting coordinates of `x` leaves `sumLeast p k x` unchanged. -/
@[simp, grind =] theorem sumLeast_comp_perm {p : ℕ} (k : ℕ) (x : Fin p → ℝ)
    (σ : Equiv.Perm (Fin p)) :
    sumLeast p k (x ∘ σ) = sumLeast p k x := by
  simp only [sumLeast_def, owaOp_comp_perm]

/-- Explicit sorted-coordinate sum formula for `sumLeast p k x`. -/
theorem sumLeast_eq_sum_sortedVec {p : ℕ} (k : ℕ) (x : Fin p → ℝ) :
    sumLeast p k x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < k), sortedVec x j := by
  rw [sumLeast_def, owaOp_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sumLeastWeights_apply]
  split_ifs <;> simp

/-- For a nondecreasing vector `x`, `sumLeast p k x` is the sum of its first `k` entries. -/
theorem sumLeast_eq_sum_of_monotone {p : ℕ} (k : ℕ) {x : Fin p → ℝ} (hx : Monotone x) :
    sumLeast p k x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < k), x j := by
  rw [sumLeast_eq_sum_sortedVec, sortedVec_eq_self_of_monotone hx]

/-- Monotonicity: coordinatewise inequalities `x j ≤ y j` imply
`sumLeast p k x ≤ sumLeast p k y`. -/
theorem sumLeast_mono {p : ℕ} (k : ℕ) {x y : Fin p → ℝ} (h : ∀ j, x j ≤ y j) :
    sumLeast p k x ≤ sumLeast p k y := by
  rw [sumLeast_def, sumLeast_def]
  exact owaOp_mono (sumLeastWeights_nonneg p k) h

/-- Concavity of `sumLeast p k` on `Fin p → ℝ`. -/
theorem concaveOn_sumLeast (p k : ℕ) : ConcaveOn ℝ Set.univ (sumLeast p k) := by
  have heq : sumLeast p k = owaOp (sumLeastWeights p k) := funext (sumLeast_def p k)
  rw [heq]
  exact concaveOn_owaOp (antitone_sumLeastWeights p k)

/-- Continuity of `sumLeast p k` on `Fin p → ℝ`. -/
theorem continuous_sumLeast (p k : ℕ) : Continuous (sumLeast p k) := by
  have heq : sumLeast p k = owaOp (sumLeastWeights p k) := funext (sumLeast_def p k)
  rw [heq]
  exact continuous_owaOp (antitone_sumLeastWeights p k)

/-- Positive homogeneity of `sumLeast p k` under nonnegative scalar multiplication. -/
theorem sumLeast_smul {p : ℕ} (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : Fin p → ℝ) :
    sumLeast p k (t • x) = t * sumLeast p k x := by
  rw [sumLeast_def, sumLeast_def, owaOp_smul _ ht x]

/-- At `k = 0`, `sumLeast p 0 x = 0`. -/
@[simp, grind =] theorem sumLeast_zero {p : ℕ} (x : Fin p → ℝ) : sumLeast p 0 x = 0 := by
  simp [sumLeast_def, owaOp_def, sumLeastWeights_apply]

/-- At `k = 1`, `sumLeast p 1 x` equals the minimum entry of `x`. -/
theorem sumLeast_one {p : ℕ} [NeZero p] (x : Fin p → ℝ) :
    sumLeast p 1 x = Finset.univ.inf' Finset.univ_nonempty x := by
  have hw : sumLeastWeights p 1 = minOwaWeights p := by
    ext j
    simp only [sumLeastWeights_apply, minOwaWeights_apply, Nat.lt_one_iff]
  rw [sumLeast_def, hw, owaOp_minOwaWeights]

/-- Whenever `p ≤ k`, `sumLeast p k x` equals the sum of all coordinates `∑ i, x i`. -/
theorem sumLeast_of_le {p k : ℕ} (hpk : p ≤ k) (x : Fin p → ℝ) :
    sumLeast p k x = ∑ i, x i := by
  rw [sumLeast_eq_sum_sortedVec]
  have hfilt : (Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < k) = Finset.univ := by
    ext j
    simp [j.isLt.trans_le hpk]
  rw [hfilt, sum_sortedVec]

/-- At `k = p`, `sumLeast p p x` equals `∑ i, x i`. -/
theorem sumLeast_self {p : ℕ} (x : Fin p → ℝ) : sumLeast p p x = ∑ i, x i :=
  sumLeast_of_le le_rfl x

/-- Relation to the $k$-average OWA operator: for `1 ≤ k`,
`sumLeast p k x = k * owaOp (kAvgOwaWeights p k) x`. -/
theorem sumLeast_eq_mul_owaOp_kAvg {p k : ℕ} (hk : 1 ≤ k) (x : Fin p → ℝ) :
    sumLeast p k x = (k : ℝ) * owaOp (kAvgOwaWeights p k) x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sumLeast_eq_sum_sortedVec, owaOp_kAvgOwaWeights, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]

/-- Monotonicity in `k` for nonnegative vectors: if `∀ j, 0 ≤ x j` and `k₁ ≤ k₂`, then
`sumLeast p k₁ x ≤ sumLeast p k₂ x`. -/
theorem sumLeast_mono_left_of_nonneg {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {x : Fin p → ℝ}
    (hx : ∀ j, 0 ≤ x j) :
    sumLeast p k₁ x ≤ sumLeast p k₂ x := by
  rw [sumLeast_def, sumLeast_def, owaOp_def, owaOp_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsort : 0 ≤ sortedVec x j := by
    rw [sortedVec_def, Function.comp_apply]
    exact hx (Tuple.sort x j)
  refine mul_le_mul_of_nonneg_right ?_ hsort
  simp only [sumLeastWeights_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact zero_le_one
  · exact le_rfl

end SumLeast

/-! ### Sum of the $k$ largest coordinates -/

section SumGreatest

/-- The sum of the `k` largest coordinates of `x : Fin p → ℝ`, defined by negation duality as
`-sumLeast p k (-x)`. -/
noncomputable def sumGreatest (p k : ℕ) (x : Fin p → ℝ) : ℝ :=
  -sumLeast p k (-x)

/-- Definitional equality for `PaperLib.Optimization.sumGreatest`. -/
lemma sumGreatest_def (p k : ℕ) (x : Fin p → ℝ) :
    sumGreatest p k x = -sumLeast p k (-x) := (rfl)

/-- Negation duality expressing `sumGreatest` via `sumLeast`. -/
theorem sumGreatest_eq_neg_sumLeast_neg {p : ℕ} (k : ℕ) (x : Fin p → ℝ) :
    sumGreatest p k x = -sumLeast p k (-x) := (rfl)

/-- Negation duality expressing `sumLeast` via `sumGreatest`. -/
theorem sumLeast_eq_neg_sumGreatest_neg {p : ℕ} (k : ℕ) (x : Fin p → ℝ) :
    sumLeast p k x = -sumGreatest p k (-x) := by
  rw [sumGreatest_def, neg_neg, neg_neg]

/-- Permutation symmetry: permuting coordinates of `x` leaves `sumGreatest p k x` unchanged. -/
@[simp, grind =] theorem sumGreatest_comp_perm {p : ℕ} (k : ℕ) (x : Fin p → ℝ)
    (σ : Equiv.Perm (Fin p)) :
    sumGreatest p k (x ∘ σ) = sumGreatest p k x := by
  rw [sumGreatest_def, sumGreatest_def]
  have hneg : -(x ∘ σ) = (-x) ∘ σ := rfl
  rw [hneg, sumLeast_comp_perm]

/-- Monotonicity: coordinatewise inequalities `x j ≤ y j` imply
`sumGreatest p k x ≤ sumGreatest p k y`. -/
theorem sumGreatest_mono {p : ℕ} (k : ℕ) {x y : Fin p → ℝ} (h : ∀ j, x j ≤ y j) :
    sumGreatest p k x ≤ sumGreatest p k y := by
  rw [sumGreatest_def, sumGreatest_def, neg_le_neg_iff]
  exact sumLeast_mono k fun j ↦ neg_le_neg (h j)

/-- Convexity of `sumGreatest p k` on `Fin p → ℝ`. -/
theorem convexOn_sumGreatest (p k : ℕ) : ConvexOn ℝ Set.univ (sumGreatest p k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [sumGreatest_def, sumGreatest_def, sumGreatest_def]
  have hneg : -(a • x + b • y) = a • (-x) + b • (-y) := by
    ext j
    simp [smul_eq_mul]
    ring
  rw [hneg]
  have hconc := (concaveOn_sumLeast p k).2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at hconc ⊢
  linarith

/-- Continuity of `sumGreatest p k` on `Fin p → ℝ`. -/
theorem continuous_sumGreatest (p k : ℕ) : Continuous (sumGreatest p k) := by
  have heq : sumGreatest p k = fun x ↦ -(sumLeast p k (-x)) := funext (sumGreatest_def p k)
  rw [heq]
  exact ((continuous_sumLeast p k).comp continuous_neg).neg

/-- Positive homogeneity of `sumGreatest p k` under nonnegative scalar multiplication. -/
theorem sumGreatest_smul {p : ℕ} (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : Fin p → ℝ) :
    sumGreatest p k (t • x) = t * sumGreatest p k x := by
  rw [sumGreatest_def, sumGreatest_def, ← smul_neg, sumLeast_smul k ht (-x)]
  ring

/-- At `k = 0`, `sumGreatest p 0 x = 0`. -/
@[simp, grind =] theorem sumGreatest_zero {p : ℕ} (x : Fin p → ℝ) : sumGreatest p 0 x = 0 := by
  simp [sumGreatest_def]

private lemma neg_inf'_neg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    -s.inf' hs (fun a ↦ -f a) = s.sup' hs f := by
  apply le_antisymm
  · rw [neg_le]
    exact Finset.le_inf' hs _ fun a ha ↦ neg_le_neg (Finset.le_sup' f ha)
  · refine Finset.sup'_le hs _ fun a ha ↦ ?_
    rw [le_neg]
    exact Finset.inf'_le (fun a ↦ -f a) ha

/-- At `k = 1`, `sumGreatest p 1 x` equals the maximum entry of `x`. -/
theorem sumGreatest_one {p : ℕ} [NeZero p] (x : Fin p → ℝ) :
    sumGreatest p 1 x = Finset.univ.sup' Finset.univ_nonempty x := by
  rw [sumGreatest_def, sumLeast_one (-x)]
  exact neg_inf'_neg Finset.univ Finset.univ_nonempty x

/-- Whenever `p ≤ k`, `sumGreatest p k x` equals the sum of all coordinates `∑ i, x i`. -/
theorem sumGreatest_of_le {p k : ℕ} (hpk : p ≤ k) (x : Fin p → ℝ) :
    sumGreatest p k x = ∑ i, x i := by
  rw [sumGreatest_def, sumLeast_of_le hpk (-x)]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_neg]

/-- At `k = p`, `sumGreatest p p x` equals `∑ i, x i`. -/
theorem sumGreatest_self {p : ℕ} (x : Fin p → ℝ) : sumGreatest p p x = ∑ i, x i :=
  sumGreatest_of_le le_rfl x

/-- Monotonicity in `k` for nonnegative vectors: if `∀ j, 0 ≤ x j` and `k₁ ≤ k₂`, then
`sumGreatest p k₁ x ≤ sumGreatest p k₂ x`. -/
theorem sumGreatest_mono_left_of_nonneg {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {x : Fin p → ℝ}
    (hx : ∀ j, 0 ≤ x j) :
    sumGreatest p k₁ x ≤ sumGreatest p k₂ x := by
  rw [sumGreatest_def, sumGreatest_def, neg_le_neg_iff, sumLeast_def, sumLeast_def,
    owaOp_def, owaOp_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsort : sortedVec (-x) j ≤ 0 := by
    rw [sortedVec_def, Function.comp_apply, Pi.neg_apply]
    exact neg_nonpos.mpr (hx (Tuple.sort (-x) j))
  refine mul_le_mul_of_nonpos_right ?_ hsort
  simp only [sumLeastWeights_apply]
  split_ifs with h2 h1
  · exact le_rfl
  · omega
  · exact zero_le_one
  · exact le_rfl

end SumGreatest

/-! ### Subset characterizations and complement duality -/

section SubsetDuality

/-- Whenever `k ≤ p`, the family of `k`-element subsets of `Finset.univ : Finset (Fin p)` is
nonempty. -/
lemma powersetCard_univ_nonempty {p k : ℕ} (hkp : k ≤ p) :
    ((Finset.univ : Finset (Fin p)).powersetCard k).Nonempty := by
  have hle : k ≤ (Finset.univ : Finset (Fin p)).card := by simpa using hkp
  rcases Finset.exists_subset_card_eq hle with ⟨C, _, hcard⟩
  exact ⟨C, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, hcard⟩⟩

private lemma card_filter_lt_fin' {p k : ℕ} (hkp : k ≤ p) :
    (Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < k).card = k := by
  have hbij :
      (Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · exact fun _ _ _ _ heq ↦ Fin.ext heq
    · intro n hn
      have hnk : n < k := Finset.mem_range.mp hn
      exact ⟨⟨n, hnk.trans_le hkp⟩, by simp [hnk], rfl⟩
  rw [hbij, Finset.card_range]

/-- Variational subset characterization of `sumLeast`: for `k ≤ p`, `sumLeast p k x` equals the
minimum sum over all `k`-element subsets of `Fin p`. -/
theorem sumLeast_eq_inf_powersetCard {p k : ℕ} (hkp : k ≤ p) (x : Fin p → ℝ) :
    sumLeast p k x =
      ((Finset.univ : Finset (Fin p)).powersetCard k).inf'
        (powersetCard_univ_nonempty hkp) (fun C ↦ ∑ i ∈ C, x i) := by
  classical
  let I : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < k)
  have hIcard : I.card = k := card_filter_lt_fin' hkp
  apply le_antisymm
  · refine Finset.le_inf' (powersetCard_univ_nonempty hkp) _ fun C hC ↦ ?_
    have hCcard : C.card = k := (Finset.mem_powersetCard.mp hC).2
    let S : Finset (Fin p) := C.map (Tuple.sort x).symm.toEmbedding
    have hScard : S.card = k := by simp [S, hCcard]
    have hsumC : ∑ i ∈ C, x i = ∑ j ∈ S, sortedVec x j := by
      rw [Finset.sum_map]
      simp only [sortedVec_def, Function.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    rw [sumLeast_eq_sum_sortedVec, hsumC]
    have hcard_diff : (I \ S).card = (S \ I).card := by
      have h1 := Finset.card_sdiff_add_card_inter I S
      have h2 := Finset.card_sdiff_add_card_inter S I
      rw [Finset.inter_comm] at h2; omega
    have hsplit1 : ∑ j ∈ I, sortedVec x j =
        ∑ j ∈ I \ S, sortedVec x j + ∑ j ∈ I ∩ S, sortedVec x j := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := I) (s₂ := S)),
        show I \ (I ∩ S) = I \ S by ext; simp]
    have hsplit2 : ∑ j ∈ S, sortedVec x j =
        ∑ j ∈ S \ I, sortedVec x j + ∑ j ∈ I ∩ S, sortedVec x j := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := I) (s₂ := S)),
        show S \ (I ∩ S) = S \ I by ext; simp]
    rw [hsplit1, hsplit2]
    refine add_le_add ?_ le_rfl
    by_cases hne : (I \ S).Nonempty
    · let m : ℝ := (I \ S).sup' hne (sortedVec x)
      rcases Finset.exists_mem_eq_sup' hne (sortedVec x) with ⟨j₀, hj₀, hm_eq⟩
      have hm_le : ∀ j' ∈ S \ I, m ≤ sortedVec x j' := fun j' hj' ↦ by
        have hj₀_lt : (j₀ : ℕ) < k := by
          simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using
            (Finset.mem_sdiff.mp hj₀).1
        have hj'_ge : k ≤ (j' : ℕ) := by
          simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using
            (Finset.mem_sdiff.mp hj').2
        dsimp only [m]; rw [hm_eq]
        exact monotone_sortedVec x (Fin.le_iff_val_le_val.mpr (hj₀_lt.le.trans hj'_ge))
      calc
        ∑ j ∈ I \ S, sortedVec x j
          ≤ (I \ S).card • m := Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ Finset.le_sup' _ hj
        _ = (S \ I).card • m := by rw [hcard_diff]
        _ ≤ ∑ j' ∈ S \ I, sortedVec x j' := Finset.card_nsmul_le_sum _ _ _ hm_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcard0 : (S \ I).card = 0 := by rw [← hcard_diff, hne, Finset.card_empty]
      rw [hne, Finset.card_eq_zero.mp hcard0]
  · let C₀ : Finset (Fin p) := I.image (Tuple.sort x)
    have hC₀ : C₀ ∈ (Finset.univ : Finset (Fin p)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Finset.card_image_of_injective I (Tuple.sort x).injective).trans hIcard⟩
    have hsumC₀ : ∑ i ∈ C₀, x i = sumLeast p k x := by
      rw [sumLeast_eq_sum_sortedVec,
        Finset.sum_image (fun a _ b _ heq ↦ (Tuple.sort x).injective heq)]
      simp only [sortedVec_def, Function.comp_apply, I]
    exact (Finset.inf'_le (fun C ↦ ∑ i ∈ C, x i) hC₀).trans_eq hsumC₀

/-- Variational subset characterization of `sumGreatest`: for `k ≤ p`, `sumGreatest p k x`
equals the maximum sum over all `k`-element subsets of `Fin p`. -/
theorem sumGreatest_eq_sup_powersetCard {p k : ℕ} (hkp : k ≤ p) (x : Fin p → ℝ) :
    sumGreatest p k x =
      ((Finset.univ : Finset (Fin p)).powersetCard k).sup'
        (powersetCard_univ_nonempty hkp) (fun C ↦ ∑ i ∈ C, x i) := by
  rw [sumGreatest_def, sumLeast_eq_inf_powersetCard hkp (-x)]
  have hneg : (fun C : Finset (Fin p) ↦ ∑ i ∈ C, (-x) i) =
      fun C : Finset (Fin p) ↦ -(∑ i ∈ C, x i) := by
    ext C; simp [Finset.sum_neg_distrib]
  rw [hneg]
  exact neg_inf'_neg _ (powersetCard_univ_nonempty hkp) (fun C ↦ ∑ i ∈ C, x i)

/-- Complement duality: `sumLeast p k x = ∑ i, x i - sumGreatest p (p - k) x`. -/
theorem sumLeast_eq_sum_sub_sumGreatest (p k : ℕ) (x : Fin p → ℝ) :
    sumLeast p k x = ∑ i, x i - sumGreatest p (p - k) x := by
  by_cases hkp : k ≤ p
  · have hpk : p - k ≤ p := Nat.sub_le p k
    have hc1 : ∀ C ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        Cᶜ ∈ (Finset.univ : Finset (Fin p)).powersetCard (p - k) := fun C hC ↦ by
      rw [Finset.mem_powersetCard] at hC ⊢
      exact ⟨Finset.subset_univ _, by simp [Finset.card_compl, hC.2]⟩
    have hc2 : ∀ D ∈ (Finset.univ : Finset (Fin p)).powersetCard (p - k),
        Dᶜ ∈ (Finset.univ : Finset (Fin p)).powersetCard k := fun D hD ↦ by
      rw [Finset.mem_powersetCard] at hD ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hD.2]; omega⟩
    rw [sumLeast_eq_inf_powersetCard hkp, sumGreatest_eq_sup_powersetCard hpk]
    apply le_antisymm
    · rw [le_sub_iff_add_le]
      have hsup : ((Finset.univ : Finset (Fin p)).powersetCard (p - k)).sup'
            (powersetCard_univ_nonempty hpk) (fun D ↦ ∑ i ∈ D, x i) ≤
            ∑ i, x i - ((Finset.univ : Finset (Fin p)).powersetCard k).inf'
              (powersetCard_univ_nonempty hkp) (fun C ↦ ∑ i ∈ C, x i) := by
        refine Finset.sup'_le (powersetCard_univ_nonempty hpk) _ fun D hD ↦ ?_
        rw [le_sub_iff_add_le]
        have hle := Finset.inf'_le (fun C ↦ ∑ i ∈ C, x i) (hc2 D hD)
        linarith [Finset.sum_add_sum_compl D x]
      linarith
    · refine Finset.le_inf' (powersetCard_univ_nonempty hkp) _ fun C hC ↦ ?_
      have hle := Finset.le_sup' (fun D ↦ ∑ i ∈ D, x i) (hc1 C hC)
      linarith [Finset.sum_add_sum_compl C x]
  · have hpk : p ≤ k := Nat.le_of_not_ge hkp
    rw [sumLeast_of_le hpk, Nat.sub_eq_zero_of_le hpk, sumGreatest_zero, sub_zero]

/-- Complement duality: `sumGreatest p k x = ∑ i, x i - sumLeast p (p - k) x`. -/
theorem sumGreatest_eq_sum_sub_sumLeast (p k : ℕ) (x : Fin p → ℝ) :
    sumGreatest p k x = ∑ i, x i - sumLeast p (p - k) x := by
  have h := sumLeast_eq_sum_sub_sumGreatest p k (-x)
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at h
  rw [sumGreatest_def, sumLeast_eq_neg_sumGreatest_neg (p - k) x]
  linarith

end SubsetDuality

/-! ### Nonsmoothness at the origin -/

section Nonsmoothness

/-- For `1 ≤ k < p`, `sumLeast p k` is not Fréchet differentiable at `0`. -/
theorem not_differentiableAt_sumLeast_zero {p k : ℕ} (hk : 1 ≤ k) (hkp : k < p) :
    ¬ DifferentiableAt ℝ (sumLeast p k) 0 := by
  intro hd
  have h_dir : ∀ v : Fin p → ℝ, fderiv ℝ (sumLeast p k) 0 v = sumLeast p k v := fun v ↦ by
    have hcomp : HasDerivAt (fun t : ℝ ↦ sumLeast p k (t • v))
        (fderiv ℝ (sumLeast p k) 0 v) 0 := by
      simpa only [Function.comp_def, one_smul] using hd.hasFDerivAt.comp_hasDerivAt_of_eq
        (x := (0 : ℝ)) (f := fun t : ℝ ↦ t • v) ((hasDerivAt_id' (0 : ℝ)).smul_const v)
        (zero_smul ℝ v).symm
    have hwithin2 : HasDerivWithinAt (fun t : ℝ ↦ sumLeast p k (t • v))
        (sumLeast p k v) (Set.Ici 0) 0 := by
      have hmul : HasDerivWithinAt (fun t : ℝ ↦ t * sumLeast p k v)
          (sumLeast p k v) (Set.Ici 0) 0 := by
        simpa only [one_mul] using
          ((hasDerivAt_id' (0 : ℝ)).mul_const (sumLeast p k v)).hasDerivWithinAt
      exact hmul.congr (fun t ht ↦ sumLeast_smul k ht v)
        (by simpa only [zero_smul, zero_mul] using sumLeast_smul k le_rfl (0 : Fin p → ℝ))
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hcomp.hasDerivWithinAt hwithin2
  let i₀ : Fin p := ⟨0, lt_of_lt_of_le hk hkp.le⟩
  let v : Fin p → ℝ := fun j ↦ if j = i₀ then 1 else 0
  have herase : (Finset.univ.erase i₀).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hsum_v : sumLeast p k v = 0 := by
    rw [sumLeast_eq_inf_powersetCard hkp.le]
    apply le_antisymm
    · rcases Finset.exists_subset_card_eq (by omega : k ≤ (Finset.univ.erase i₀).card) with
        ⟨C, hCsub, hCcard⟩
      have hzero : ∑ i ∈ C, v i = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp [v, (Finset.mem_erase.mp (hCsub hj)).1]
      exact (Finset.inf'_le (fun C ↦ ∑ i ∈ C, v i)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, hCcard⟩)).trans_eq hzero
    · exact Finset.le_inf' (powersetCard_univ_nonempty hkp.le) _ fun C _ ↦
        Finset.sum_nonneg fun j _ ↦ by dsimp only [v]; split_ifs <;> norm_num
  have hsum_neg_v : sumLeast p k (-v) ≤ -1 := by
    rw [sumLeast_eq_inf_powersetCard hkp.le]
    rcases Finset.exists_subset_card_eq (by omega : k - 1 ≤ (Finset.univ.erase i₀).card) with
      ⟨C', hC'sub, hC'card⟩
    have hi₀_not : i₀ ∉ C' := fun h ↦ (Finset.mem_erase.mp (hC'sub h)).1 rfl
    have hCmem : insert i₀ C' ∈ (Finset.univ : Finset (Fin p)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hi₀_not, hC'card]; omega⟩
    have hneg1 : ∑ i ∈ insert i₀ C', (-v) i = -1 := by
      have hrest : ∑ i ∈ C', (-v) i = 0 := Finset.sum_eq_zero fun j hj ↦ by
        simp [v, (Finset.mem_erase.mp (hC'sub hj)).1]
      rw [Finset.sum_insert hi₀_not, hrest, add_zero]; simp [v]
    exact (Finset.inf'_le (fun C ↦ ∑ i ∈ C, (-v) i) hCmem).trans_eq hneg1
  have hlin : fderiv ℝ (sumLeast p k) 0 (-v) = -(fderiv ℝ (sumLeast p k) 0 v) :=
    (fderiv ℝ (sumLeast p k) 0).map_neg v
  rw [h_dir (-v), h_dir v, hsum_v, neg_zero] at hlin
  linarith

/-- For `1 ≤ k < p`, `sumGreatest p k` is not Fréchet differentiable at `0`. -/
theorem not_differentiableAt_sumGreatest_zero {p k : ℕ} (hk : 1 ≤ k) (hkp : k < p) :
    ¬ DifferentiableAt ℝ (sumGreatest p k) 0 := by
  intro hd
  have hneg : sumLeast p k = fun x ↦ -(sumGreatest p k (-x)) :=
    funext (sumLeast_eq_neg_sumGreatest_neg k)
  have hd_least : DifferentiableAt ℝ (sumLeast p k) 0 := by
    rw [hneg]
    have hcomp : DifferentiableAt ℝ (sumGreatest p k ∘ Neg.neg) (0 : Fin p → ℝ) :=
      DifferentiableAt.comp (x := (0 : Fin p → ℝ))
        (by simpa only [neg_zero] using hd) differentiableAt_id.neg
    exact hcomp.neg
  exact not_differentiableAt_sumLeast_zero hk hkp hd_least

end Nonsmoothness

/-! ### Concave and convex vector composition and fair utility calculus -/

section CompositionAndUtilities

/-- Composition of coordinatewise concave maps with a concave, coordinatewise monotone
aggregator on `ι → ℝ` is concave. -/
theorem concaveOn_comp_pi_of_monotoneOn {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {T : Set (ι → ℝ)} {f : E → ι → ℝ} {U : (ι → ℝ) → ℝ}
    (hf : ∀ i, ConcaveOn ℝ S (fun x ↦ f x i)) (hU : ConcaveOn ℝ T U)
    (hU_mono : ∀ ⦃u v : ι → ℝ⦄, u ∈ T → v ∈ T → (∀ i, u i ≤ v i) → U u ≤ U v)
    (hmap : ∀ x ∈ S, f x ∈ T) :
    ConcaveOn ℝ S (fun x ↦ U (f x)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb_mem : a • f x + b • f y ∈ T := hU.1 (hmap x hx) (hmap y hy) ha hb hab
  have htarget_mem : f (a • x + b • y) ∈ T := hmap (a • x + b • y) (hS hx hy ha hb hab)
  have hU_conc : a • U (f x) + b • U (f y) ≤ U (a • f x + b • f y) :=
    hU.2 (hmap x hx) (hmap y hy) ha hb hab
  have hpt : ∀ i, (a • f x + b • f y) i ≤ f (a • x + b • y) i := fun i ↦ by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (hf i).2 hx hy ha hb hab
  exact hU_conc.trans (hU_mono hcomb_mem htarget_mem hpt)

/-- Composition of coordinatewise convex maps with a convex, coordinatewise monotone
aggregator on `ι → ℝ` is convex. -/
theorem convexOn_comp_pi_of_monotoneOn {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {T : Set (ι → ℝ)} {f : E → ι → ℝ} {U : (ι → ℝ) → ℝ}
    (hf : ∀ i, ConvexOn ℝ S (fun x ↦ f x i)) (hU : ConvexOn ℝ T U)
    (hU_mono : ∀ ⦃u v : ι → ℝ⦄, u ∈ T → v ∈ T → (∀ i, u i ≤ v i) → U u ≤ U v)
    (hmap : ∀ x ∈ S, f x ∈ T) :
    ConvexOn ℝ S (fun x ↦ U (f x)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb_mem : a • f x + b • f y ∈ T := hU.1 (hmap x hx) (hmap y hy) ha hb hab
  have htarget_mem : f (a • x + b • y) ∈ T := hmap (a • x + b • y) (hS hx hy ha hb hab)
  have hU_conv : U (a • f x + b • f y) ≤ a • U (f x) + b • U (f y) :=
    hU.2 (hmap x hx) (hmap y hy) ha hb hab
  have hpt : ∀ i, f (a • x + b • y) i ≤ (a • f x + b • f y) i := fun i ↦ by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (hf i).2 hx hy ha hb hab
  exact (hU_mono htarget_mem hcomb_mem hpt).trans hU_conv

/-- A nonnegative finite linear combination of concave functions on a convex set `S` is concave. -/
theorem concaveOn_finset_sum_mul {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (t : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ t, 0 ≤ w i)
    {f : ι → E → ℝ} (hf : ∀ i ∈ t, ConcaveOn ℝ S (f i)) :
    ConcaveOn ℝ S (fun x ↦ ∑ i ∈ t, w i * f i x) := by
  classical
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hfi := (hf i hi).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hfi
  calc
    a * (w i * f i x) + b * (w i * f i y)
      = w i * (a * f i x + b * f i y) := by ring
    _ ≤ w i * f i (a • x + b • y) := mul_le_mul_of_nonneg_left hfi (hw i hi)

private lemma convex_pos_cone (ι : Type*) : Convex ℝ {x : ι → ℝ | ∀ i, 0 < x i} := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    subst b
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, one_mul] using hy i
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

private lemma convex_nonneg_cone (ι : Type*) : Convex ℝ {x : ι → ℝ | ∀ i, 0 ≤ x i} :=
  fun _ hx _ hy _ _ ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Proportional fairness utility `∑ i, Real.log (x i)`. -/
noncomputable def propFair {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, Real.log (x i)

/-- Definitional equality for `PaperLib.Optimization.propFair`. -/
lemma propFair_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    propFair x = ∑ i, Real.log (x i) := (rfl)

/-- Concavity of `propFair` on `{x : ι → ℝ | ∀ i, 0 < x i}`. -/
theorem concaveOn_propFair_pos {ι : Type*} [Fintype ι] :
    ConcaveOn ℝ {x : ι → ℝ | ∀ i, 0 < x i} propFair := by
  refine ⟨convex_pos_cone ι, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [propFair_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    strictConcaveOn_log_Ioi.concaveOn.2 (hx i) (hy i) ha hb hab

/-- Coordinatewise monotonicity of `propFair` on `{x : ι → ℝ | ∀ i, 0 < x i}`. -/
theorem propFair_mono_pos {ι : Type*} [Fintype ι] {x y : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hle : ∀ i, x i ≤ y i) :
    propFair x ≤ propFair y := by
  rw [propFair_def, propFair_def]
  exact Finset.sum_le_sum fun i _ ↦ Real.log_le_log (hx i) (hle i)

/-- On `Fin p`, `propFair x` coincides with `alphaFairness 1 x`. -/
theorem propFair_fin_eq_alphaFairness_one {p : ℕ} (x : Fin p → ℝ) :
    propFair x = alphaFairness 1 x := by
  simp [propFair_def, alphaFairness_def]

/-- The geometric mean `(∏ i, x i) ^ ((Fintype.card ι : ℝ)⁻¹)` of `x : ι → ℝ`. -/
noncomputable def geomMean {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (∏ i, x i) ^ ((Fintype.card ι : ℝ)⁻¹)

/-- Definitional equality for `PaperLib.Optimization.geomMean`. -/
lemma geomMean_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    geomMean x = (∏ i, x i) ^ ((Fintype.card ι : ℝ)⁻¹) := (rfl)

/-- Nonnegativity of `geomMean x` when `∀ i, 0 ≤ x i`. -/
theorem geomMean_nonneg {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ geomMean x := by
  rw [geomMean_def]
  exact Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hx i) _

/-- Positivity of `geomMean x` when `∀ i, 0 < x i`. -/
theorem geomMean_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    0 < geomMean x := by
  rw [geomMean_def]
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hx i) _

/-- Coordinatewise monotonicity of `geomMean` on `{x : ι → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem geomMean_mono_nonneg {ι : Type*} [Fintype ι] {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hle : ∀ i, x i ≤ y i) :
    geomMean x ≤ geomMean y := by
  rw [geomMean_def, geomMean_def]
  exact Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ hx i)
    (Finset.prod_le_prod₀ (fun i _ ↦ hx i) (fun i _ ↦ hle i))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Positive homogeneity of `geomMean` on `{x : ι → ℝ | ∀ i, 0 ≤ x i}` for nonempty `ι`. -/
theorem geomMean_smul {ι : Type*} [Fintype ι] [Nonempty ι] {t : ℝ} (ht : 0 ≤ t)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    geomMean (t • x) = t * geomMean x := by
  rw [geomMean_def, geomMean_def]
  have hprod : ∏ i : ι, (t • x) i = t ^ Fintype.card ι * ∏ i : ι, x i := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
  rw [hprod, Real.mul_rpow (pow_nonneg ht _) (Finset.prod_nonneg fun i _ ↦ hx i),
    Real.pow_rpow_inv_natCast ht Fintype.card_ne_zero]

/-- Concavity of `geomMean` on `{x : ι → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem concaveOn_geomMean_nonneg {ι : Type*} [Fintype ι] :
    ConcaveOn ℝ {x : ι → ℝ | ∀ i, 0 ≤ x i} geomMean := by
  refine ⟨convex_nonneg_cone ι, fun x hx y hy a b ha hb hab ↦ ?_⟩
  by_cases hne : Nonempty ι
  · have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_w : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn0]
    have hprod := Real.prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ
      (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
      (a := fun i ↦ a * x i) (b := fun i ↦ b * y i)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hsum_w
      (fun i _ ↦ mul_nonneg ha (hx i)) (fun i _ ↦ mul_nonneg hb (hy i))
    rw [Real.finsetProd_rpow Finset.univ _ (fun i _ ↦ mul_nonneg ha (hx i)),
      Real.finsetProd_rpow Finset.univ _ (fun i _ ↦ mul_nonneg hb (hy i)),
      Real.finsetProd_rpow Finset.univ _
        (fun i _ ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)))] at hprod
    have h1 : (∏ i : ι, a * x i) ^ (Fintype.card ι : ℝ)⁻¹ = a * geomMean x := by
      simpa only [geomMean_def, Pi.smul_apply, smul_eq_mul] using geomMean_smul ha hx
    have h2 : (∏ i : ι, b * y i) ^ (Fintype.card ι : ℝ)⁻¹ = b * geomMean y := by
      simpa only [geomMean_def, Pi.smul_apply, smul_eq_mul] using geomMean_smul hb hy
    have h3 : (∏ i : ι, (a * x i + b * y i)) ^ (Fintype.card ι : ℝ)⁻¹ =
        geomMean (a • x + b • y) := by rw [geomMean_def]; rfl
    rw [h1, h2, h3] at hprod
    simpa only [smul_eq_mul] using hprod
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp only [geomMean_def, Fintype.card_eq_zero, Nat.cast_zero, inv_zero, Real.rpow_zero,
      smul_eq_mul]
    linarith

/-- Concavity of `geomMean` on `{x : ι → ℝ | ∀ i, 0 < x i}`. -/
theorem concaveOn_geomMean_pos {ι : Type*} [Fintype ι] :
    ConcaveOn ℝ {x : ι → ℝ | ∀ i, 0 < x i} geomMean :=
  concaveOn_geomMean_nonneg.subset (fun _ hx i ↦ (hx i).le) (convex_pos_cone ι)

/-- Logarithmic identity linking `geomMean` and `propFair`: for `∀ i, 0 < x i`,
`Real.log (geomMean x) = (Fintype.card ι : ℝ)⁻¹ * propFair x`. -/
theorem log_geomMean_eq {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (geomMean x) = (Fintype.card ι : ℝ)⁻¹ * propFair x := by
  rw [geomMean_def, propFair_def, Real.log_rpow (Finset.prod_pos fun i _ ↦ hx i),
    Real.log_prod (fun i _ ↦ (hx i).ne')]

/-- Lower bound on `geomMean` by the minimum entry for nonnegative vectors. -/
theorem inf'_le_geomMean {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Finset.univ.inf' Finset.univ_nonempty x ≤ geomMean x := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  have hm_nonneg : 0 ≤ m := Finset.le_inf' Finset.univ_nonempty x fun i _ ↦ hx i
  calc
    m = (m ^ Fintype.card ι) ^ ((Fintype.card ι : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hm_nonneg Fintype.card_ne_zero).symm
    _ = geomMean (fun _ : ι ↦ m) := by rw [geomMean_def, Finset.prod_const, Finset.card_univ]
    _ ≤ geomMean x := geomMean_mono_nonneg (fun _ ↦ hm_nonneg)
        (fun i ↦ Finset.inf'_le x (Finset.mem_univ i))

/-- AM--GM inequality for `geomMean`: for nonnegative `x` on nonempty finite `ι`,
`geomMean x ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i`. -/
theorem geomMean_le_arithMean {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    geomMean x ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i := by
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_w : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn0]
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset ι)
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) x
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hsum_w (fun i _ ↦ hx i)
  rw [Real.finsetProd_rpow Finset.univ x (fun i _ ↦ hx i), ← Finset.mul_sum] at h
  exact h

/-- The harmonic mean `(Fintype.card ι : ℝ) / ∑ i, (x i)⁻¹` of `x : ι → ℝ`. -/
noncomputable def harmonicMean {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) / ∑ i, (x i)⁻¹

/-- Definitional equality for `PaperLib.Optimization.harmonicMean`. -/
lemma harmonicMean_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    harmonicMean x = (Fintype.card ι : ℝ) / ∑ i, (x i)⁻¹ := (rfl)

/-- Positivity of `harmonicMean x` when `ι` is nonempty and `∀ i, 0 < x i`. -/
theorem harmonicMean_pos {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    0 < harmonicMean x := by
  rw [harmonicMean_def]
  exact div_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hx i)) Finset.univ_nonempty)

/-- Coordinatewise monotonicity of `harmonicMean` on `{x : ι → ℝ | ∀ i, 0 < x i}`. -/
theorem harmonicMean_mono_pos {ι : Type*} [Fintype ι] {x y : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hle : ∀ i, x i ≤ y i) :
    harmonicMean x ≤ harmonicMean y := by
  by_cases hne : Nonempty ι
  · rw [harmonicMean_def, harmonicMean_def]
    have hden_pos : 0 < ∑ i : ι, (y i)⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr ((hx i).trans_le (hle i))) Finset.univ_nonempty
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos
      (Finset.sum_le_sum fun i _ ↦ inv_anti₀ (hx i) (hle i))
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [harmonicMean_def]

/-- Concavity of `harmonicMean` on `{x : ι → ℝ | ∀ i, 0 < x i}`. -/
theorem concaveOn_harmonicMean_pos {ι : Type*} [Fintype ι] :
    ConcaveOn ℝ {x : ι → ℝ | ∀ i, 0 < x i} harmonicMean := by
  refine ⟨convex_pos_cone ι, fun x hx y hy a b ha hb hab ↦ ?_⟩
  by_cases hne : Nonempty ι
  · let A : ℝ := harmonicMean x
    let B : ℝ := harmonicMean y
    let C : ℝ := a * A + b * B
    have hA_pos : 0 < A := harmonicMean_pos hx
    have hB_pos : 0 < B := harmonicMean_pos hy
    have hC_pos : 0 < C := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst b; simpa [C] using hB_pos
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hA_pos) (mul_nonneg hb hB_pos.le)
    have hcomb_pos : ∀ i, 0 < (a • x + b • y) i := convex_pos_cone ι hx hy ha hb hab
    have hpt : ∀ i : ι,
        C ^ 2 / (a * x i + b * y i) ≤ a * (A ^ 2 / x i) + b * (B ^ 2 / y i) := fun i ↦ by
      have hxi : 0 < x i := hx i
      have hyi : 0 < y i := hy i
      have hden : 0 < a * x i + b * y i := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcomb_pos i
      have hsq : 0 ≤ a * b * (A * y i - B * x i) ^ 2 := by positivity
      rw [div_le_iff₀ hden]
      have hid : (a * (A ^ 2 / x i) + b * (B ^ 2 / y i)) * (a * x i + b * y i) - C ^ 2 =
          a * b * (A * y i - B * x i) ^ 2 / (x i * y i) := by
        dsimp only [C]; field_simp; ring
      linarith [show 0 ≤ (a * (A ^ 2 / x i) + b * (B ^ 2 / y i)) * (a * x i + b * y i) - C ^ 2
        from hid ▸ div_nonneg hsq (mul_pos hxi hyi).le]
    have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    have hsumA : A * ∑ i : ι, (x i)⁻¹ = (Fintype.card ι : ℝ) := div_mul_cancel₀ _
      (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hx i)) Finset.univ_nonempty).ne'
    have hsumB : B * ∑ i : ι, (y i)⁻¹ = (Fintype.card ι : ℝ) := div_mul_cancel₀ _
      (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hy i)) Finset.univ_nonempty).ne'
    have hlhs : ∑ i : ι, C ^ 2 / (a * x i + b * y i) =
        C ^ 2 * ∑ i : ι, ((a • x + b • y) i)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [div_eq_mul_inv, smul_eq_mul]
    have hrhs_eq : ∑ i : ι, (a * (A ^ 2 / x i) + b * (B ^ 2 / y i)) =
        C * (Fintype.card ι : ℝ) := by
      rw [Finset.sum_add_distrib]
      have ha_t : ∑ i : ι, a * (A ^ 2 / x i) = a * A * (A * ∑ i : ι, (x i)⁻¹) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hb_t : ∑ i : ι, b * (B ^ 2 / y i) = b * B * (B * ∑ i : ι, (y i)⁻¹) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [ha_t, hb_t, hsumA, hsumB]; dsimp only [C]; ring
    rw [hlhs, hrhs_eq] at hsum_pt
    have hden_comb : 0 < ∑ i : ι, ((a • x + b • y) i)⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hcomb_pos i)) Finset.univ_nonempty
    have hle_mul : C * ∑ i : ι, ((a • x + b • y) i)⁻¹ ≤ (Fintype.card ι : ℝ) := by
      have h' : C * (C * ∑ i : ι, ((a • x + b • y) i)⁻¹) ≤ C * (Fintype.card ι : ℝ) := by
        linarith [show C * (C * ∑ i : ι, ((a • x + b • y) i)⁻¹) =
          C ^ 2 * ∑ i : ι, ((a • x + b • y) i)⁻¹ from by ring]
      exact le_of_mul_le_mul_left h' hC_pos
    simpa only [smul_eq_mul, C, A, B, harmonicMean_def] using (le_div_iff₀ hden_comb).mpr hle_mul
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp [harmonicMean_def]

/-- Lower bound on `harmonicMean` by the minimum entry for positive vectors. -/
theorem inf'_le_harmonicMean {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Finset.univ.inf' Finset.univ_nonempty x ≤ harmonicMean x := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hx i
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    m = harmonicMean (fun _ : ι ↦ m) := by
        rw [harmonicMean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hn0, hm_pos.ne']
    _ ≤ harmonicMean x :=
        harmonicMean_mono_pos (fun _ ↦ hm_pos) (fun i ↦ Finset.inf'_le x (Finset.mem_univ i))

/-- HM--GM inequality for positive `x` on nonempty finite `ι`:
`harmonicMean x ≤ geomMean x`. -/
theorem harmonicMean_le_geomMean {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) :
    harmonicMean x ≤ geomMean x := by
  have hgm := geomMean_le_arithMean (fun i ↦ (inv_pos.mpr (hx i)).le)
  have hgeom_inv : geomMean (fun i : ι ↦ (x i)⁻¹) = (geomMean x)⁻¹ := by
    rw [geomMean_def, geomMean_def, Finset.prod_inv_distrib,
      Real.inv_rpow (Finset.prod_pos fun i _ ↦ hx i).le]
  rw [hgeom_inv] at hgm
  have hle := inv_anti₀ (inv_pos.mpr (geomMean_pos hx)) hgm
  have hharm : ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i)⁻¹)⁻¹ = harmonicMean x := by
    rw [harmonicMean_def, mul_inv, inv_inv, div_eq_mul_inv]
  rwa [inv_inv, hharm] at hle

/-- Concavity of `alphaFairness α` on `{W : Fin p → ℝ | ∀ j, 0 < W j}` for `0 ≤ α`. -/
theorem concaveOn_alphaFairness_pos {p : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ {W : Fin p → ℝ | ∀ j, 0 < W j} (alphaFairness α) := by
  refine ⟨convex_pos_cone (Fin p), fun W₁ hW₁ W₂ hW₂ a b ha hb hab ↦ ?_⟩
  simp only [alphaFairness_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    (concaveOn_alphaUtility_Ioi hα).2 (hW₁ j) (hW₂ j) ha hb hab

/-- Coordinatewise monotonicity of `alphaFairness α` on `{W : Fin p → ℝ | ∀ j, 0 < W j}`
for `0 ≤ α`. -/
theorem alphaFairness_mono_pos {p : ℕ} {α : ℝ} (hα : 0 ≤ α) {W W' : Fin p → ℝ}
    (hW : ∀ j, 0 < W j) (hle : ∀ j, W j ≤ W' j) :
    alphaFairness α W ≤ alphaFairness α W' := by
  rw [alphaFairness_def, alphaFairness_def]
  exact Finset.sum_le_sum fun j _ ↦
    (strictMonoOn_alphaUtility_Ioi hα).monotoneOn (hW j) ((hW j).trans_le (hle j)) (hle j)

/-- Concrete `Fin 3` witness verifying `sumLeast`, `sumGreatest`, subset inf/sup characterizations,
and the `harmonicMean ≤ geomMean ≤ arithMean` chain on `![1, 3, 2]`. -/
private theorem exists_sumLeast_witness :
    ∃ x : Fin 3 → ℝ,
      (∀ j, 0 < x j) ∧
      sumLeast 3 2 x = 3 ∧
      sumGreatest 3 2 x = 5 ∧
      ((Finset.univ : Finset (Fin 3)).powersetCard 2).inf'
        (powersetCard_univ_nonempty (by decide : 2 ≤ 3)) (fun C ↦ ∑ i ∈ C, x i) = 3 ∧
      ((Finset.univ : Finset (Fin 3)).powersetCard 2).sup'
        (powersetCard_univ_nonempty (by decide : 2 ≤ 3)) (fun C ↦ ∑ i ∈ C, x i) = 5 ∧
      harmonicMean x ≤ geomMean x ∧
      geomMean x ≤ (Fintype.card (Fin 3) : ℝ)⁻¹ * ∑ i, x i := by
  let x : Fin 3 → ℝ := ![1, 3, 2]
  have hx : ∀ j : Fin 3, 0 < x j := fun j ↦ by fin_cases j <;> norm_num [x]
  have hne : ((Finset.univ : Finset (Fin 3)).powersetCard 2).Nonempty :=
    powersetCard_univ_nonempty (by decide : 2 ≤ 3)
  have hinf : ((Finset.univ : Finset (Fin 3)).powersetCard 2).inf'
      hne (fun C ↦ ∑ i ∈ C, x i) = 3 := by
    refine le_antisymm ((Finset.inf'_le (fun C ↦ ∑ i ∈ C, x i) (by decide :
      ({0, 2} : Finset (Fin 3)) ∈ _)).trans_eq (by simp [x]; norm_num))
      (Finset.le_inf' hne _ fun C hC ↦ ?_)
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hC).2 with ⟨a, b, hab, rfl⟩
    fin_cases a <;> fin_cases b <;> simp_all [x] <;> norm_num
  have hsup : ((Finset.univ : Finset (Fin 3)).powersetCard 2).sup'
      hne (fun C ↦ ∑ i ∈ C, x i) = 5 := by
    refine le_antisymm (Finset.sup'_le hne _ fun C hC ↦ ?_)
      ((by simp [x]; norm_num : (5 : ℝ) = ∑ i ∈ ({1, 2} : Finset (Fin 3)), x i).trans_le
        (Finset.le_sup' (fun C ↦ ∑ i ∈ C, x i) (by decide :
          ({1, 2} : Finset (Fin 3)) ∈ _)))
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hC).2 with ⟨a, b, hab, rfl⟩
    fin_cases a <;> fin_cases b <;> simp_all [x] <;> norm_num
  refine ⟨x, hx, ?_, ?_, hinf, hsup, harmonicMean_le_geomMean hx,
    geomMean_le_arithMean (fun j ↦ (hx j).le)⟩
  · rw [sumLeast_eq_inf_powersetCard (by decide : 2 ≤ 3), hinf]
  · rw [sumGreatest_eq_sup_powersetCard (by decide : 2 ≤ 3), hsup]

end CompositionAndUtilities

end PaperLib.Optimization
