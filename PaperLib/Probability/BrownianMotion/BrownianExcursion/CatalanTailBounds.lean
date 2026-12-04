module

public import PaperLib.Probability.BrownianMotion.BrownianExcursion.LukasiewiczCycle

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Sub-Gaussian Height Tails and Left–Right Depth Balance for Catalan Trees

This module establishes two quantitative concentration estimates for uniformly sampled Catalan
binary trees `BinaryTree.treesOfNumNodesEq n` via the Łukasiewicz cycle bijection
`ProbabilityTheory.treeLukasiewiczEquiv` and `ProbabilityTheory.lukasiewiczCycleEquiv`:

1. **Sub-Gaussian height tail and uniform supremum-moment bounds**:
   combining the cycle lemma with the discrete reflection principle (`reflectMaxEndpointEquiv`),
   mirror symmetry (`BinaryTree.mirror`), and an elementary binomial tail inequality yields the
   uniform sub-Gaussian tail bound
   `(uniformCatalanTreeMeasure n : Measure _).real {e | r ≤ ‖e‖} ≤ 16 * exp (-r ^ 2 / 32)`
   for all `n : ℕ` and `r ≥ 0`, hence uniform finiteness of all integer moments
   `∫ e, ‖e‖ ^ p ∂uniformCatalanTreeMeasure n` across `n : ℕ`.
2. **Left–right depth balance**:
   an explicit path-flipping `(Fin d → Bool)` group action on pointed binary trees shows that along
   any vertex at depth `d`, the left–right turn imbalance is distributed as a symmetric Rademacher
   sum of length `d`; Hoeffding's inequality and a union bound over the `2 * n + 1` vertices prove
   that `max_v |dL(v) - dR(v)| / √(2 * n + 1) → 0` in probability.

## Main results

* `ProbabilityTheory.measureReal_norm_ge_uniformCatalanTreeMeasure_le`,
  `ProbabilityTheory.exists_uniform_norm_pow_bound_uniformCatalanTreeMeasure`.
* `ProbabilityTheory.tendsto_prob_maxDepthImbalance_ge_zero`.

## References

* P. Flajolet and A. M. Odlyzko, *The average height of binary trees and other simple trees*,
  J. Comput. System Sci. 25 (1982), 171–213, DOI:10.1016/0022-0000(82)90004-6.
* J.-F. Marckert and A. Mokkadem, *The depth first processes of Galton–Watson trees converge to
  the same Brownian excursion*, Ann. Probab. 31 (2003), 1655–1678, DOI:10.1214/aop/1055425793.
* L. Takács, *A Bernoulli excursion and its various applications*, Adv. Appl. Probab. 23 (1991),
  557–585, DOI:10.1017/s0001867800023739.

## Tags

Catalan tree, reflection principle, sub-Gaussian tail, Hoeffding inequality, depth balance
-/

public section

noncomputable section

open BinaryTree Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BinaryTree ENNReal NNReal Nat Topology

namespace PaperLib.BrownianExcursion

/-! ### 1. Reflection Principle and Uniform Sub-Gaussian Supremum Bounds -/

/-- Exact reflection count for `bridgeWords n` reaching height `≥ m`. -/
theorem card_bridgeWords_exists_ge (n m : ℕ) :
    ((bridgeWords n).filter fun ε ↦ ∃ k ≤ 2 * n + 1, (m : ℤ) ≤ binaryWalkPos 0 ε k).card =
      (2 * n + 1).choose (n + m + 1) := by
  have hxa : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
  have hya : (-1 : ℤ) ≤ (m : ℤ) := by omega
  have heq_end : 2 * (m : ℤ) - (-1 : ℤ) = 2 * ((n + m + 1 : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ) := by
    push_cast; ring
  have h1 : ((bridgeWords n).filter fun ε ↦
      ∃ k ≤ 2 * n + 1, (m : ℤ) ≤ binaryWalkPos 0 ε k).card =
      Fintype.card {ε : Fin (2 * n + 1) → Bool //
        (∃ k ≤ 2 * n + 1, (m : ℤ) ≤ binaryWalkPos 0 ε k) ∧ binaryWalkPos 0 ε (2 * n + 1) = -1} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun ε ↦ ?_)
    simp [mem_bridgeWords, and_comm]
  have h2 := Fintype.card_congr (reflectMaxEndpointEquiv (n := 2 * n + 1) hxa hya)
  have h3 : Fintype.card {ε : Fin (2 * n + 1) → Bool //
      binaryWalkPos 0 ε (2 * n + 1) = 2 * (m : ℤ) - (-1 : ℤ)} =
      (Finset.univ.filter fun ε : Fin (2 * n + 1) → Bool ↦
        binaryWalkPos 0 ε (2 * n + 1) =
          2 * ((n + m + 1 : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun ε ↦ ?_)
    simp [heq_end]
  rw [h1, h2, h3, card_filter_binaryWalkPos_end_eq]

/-- Exact reflection count for `bridgeWords n` reaching height `≤ -m`. -/
theorem card_bridgeWords_exists_le_neg (n m : ℕ) :
    ((bridgeWords n).filter fun ε ↦ ∃ k ≤ 2 * n + 1, binaryWalkPos 0 ε k ≤ -(m : ℤ)).card =
      (2 * n + 1).choose (n + m) := by
  rcases m with _ | m
  · have hall : ((bridgeWords n).filter fun ε ↦
        ∃ k ≤ 2 * n + 1, binaryWalkPos 0 ε k ≤ -((0 : ℕ) : ℤ)) = bridgeWords n := by
      refine Finset.filter_true_of_mem fun ε _ ↦ ⟨0, Nat.zero_le _, by simp⟩
    rw [hall, card_bridgeWords]
    simp
  · have hxa : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
    have hya : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
    have hneg_equiv :
        {ε : Fin (2 * n + 1) → Bool //
          (∃ k ≤ 2 * n + 1, binaryWalkPos 0 ε k ≤ -((m + 1 : ℕ) : ℤ)) ∧
            binaryWalkPos 0 ε (2 * n + 1) = -1} ≃
        {η : Fin (2 * n + 1) → Bool //
          (∃ k ≤ 2 * n + 1, ((m + 1 : ℕ) : ℤ) ≤ binaryWalkPos 0 η k) ∧
            binaryWalkPos 0 η (2 * n + 1) = 1} :=
      { toFun := fun ε ↦ ⟨fun i ↦ !(ε.val i), by
          have hneg : ∀ k, binaryWalkPos 0 (fun i ↦ !(ε.val i)) k = -binaryWalkPos 0 ε.val k :=
            fun k ↦ by simpa using binaryWalkPos_neg (0 : ℤ) ε.val k
          refine ⟨?_, by rw [hneg, ε.property.right]; norm_num⟩
          obtain ⟨k, hk, hle⟩ := ε.property.left
          exact ⟨k, hk, by rw [hneg]; omega⟩⟩
        invFun := fun η ↦ ⟨fun i ↦ !(η.val i), by
          have hneg : ∀ k, binaryWalkPos 0 (fun i ↦ !(η.val i)) k = -binaryWalkPos 0 η.val k :=
            fun k ↦ by simpa using binaryWalkPos_neg (0 : ℤ) η.val k
          refine ⟨?_, by rw [hneg, η.property.right]⟩
          obtain ⟨k, hk, hge⟩ := η.property.left
          exact ⟨k, hk, by rw [hneg]; omega⟩⟩
        left_inv := fun ε ↦ Subtype.ext (by funext i; simp)
        right_inv := fun η ↦ Subtype.ext (by funext i; simp) }
    have h1 : ((bridgeWords n).filter fun ε ↦
        ∃ k ≤ 2 * n + 1, binaryWalkPos 0 ε k ≤ -((m + 1 : ℕ) : ℤ)).card =
        Fintype.card {ε : Fin (2 * n + 1) → Bool //
          (∃ k ≤ 2 * n + 1, binaryWalkPos 0 ε k ≤ -((m + 1 : ℕ) : ℤ)) ∧
            binaryWalkPos 0 ε (2 * n + 1) = -1} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun ε ↦ ?_)
      simp [mem_bridgeWords, and_comm]
    have h2 := Fintype.card_congr hneg_equiv
    have h3 := Fintype.card_congr (reflectMaxEndpointEquiv (n := 2 * n + 1) hxa hya)
    have heq_end : 2 * ((m + 1 : ℕ) : ℤ) - (1 : ℤ) =
        2 * ((n + (m + 1) : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    have h4 : Fintype.card {η : Fin (2 * n + 1) → Bool //
        binaryWalkPos 0 η (2 * n + 1) = 2 * ((m + 1 : ℕ) : ℤ) - (1 : ℤ)} =
        (Finset.univ.filter fun η : Fin (2 * n + 1) → Bool ↦
          binaryWalkPos 0 η (2 * n + 1) =
            2 * ((n + (m + 1) : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun η ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq_end]
    rw [h1, h2, h3, h4, card_filter_binaryWalkPos_end_eq]

/-- Elementary sub-Gaussian binomial ratio bound:
`choose (2 * n + 1) (n + m) ≤ choose (2 * n + 1) n * exp (-m * (m - 1) / (2 * n + 1))`. -/
theorem choose_two_mul_add_one_le_exp (n m : ℕ) :
    ((2 * n + 1).choose (n + m) : ℝ) ≤
      ((2 * n + 1).choose n : ℝ) *
        Real.exp (-((m : ℝ) * ((m : ℝ) - 1)) / (2 * (n : ℝ) + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hle : n + m + 1 ≤ 2 * n + 1
    · have hrec : ((2 * n + 1).choose (n + m + 1) : ℝ) * ((n + m + 1 : ℕ) : ℝ) =
          ((2 * n + 1).choose (n + m) : ℝ) * ((n + 1 - m : ℕ) : ℝ) := by
        exact_mod_cast (by
          have h := Nat.choose_succ_right_eq (2 * n + 1) (n + m)
          have hsub : 2 * n + 1 - (n + m) = n + 1 - m := by omega
          rw [hsub] at h
          linarith : (2 * n + 1).choose (n + m + 1) * (n + m + 1) =
            (2 * n + 1).choose (n + m) * (n + 1 - m))
      have hden_pos : (0 : ℝ) < (n + m + 1 : ℕ) := by positivity
      have hratio_le : ((n + 1 - m : ℕ) : ℝ) / ((n + m + 1 : ℕ) : ℝ) ≤
          Real.exp (-(2 * (m : ℝ)) / (2 * (n : ℝ) + 1)) := by
        have hm_le : m ≤ n + 1 := by omega
        have h1 : ((n + 1 - m : ℕ) : ℝ) / ((n + m + 1 : ℕ) : ℝ) =
            1 - (2 * (m : ℝ)) / ((n : ℝ) + (m : ℝ) + 1) := by
          rw [Nat.cast_sub hm_le]
          push_cast
          field_simp [show (n : ℝ) + (m : ℝ) + 1 ≠ 0 by positivity]
          ring
        have h2 : (2 * (m : ℝ)) / (2 * (n : ℝ) + 1) ≤ (2 * (m : ℝ)) / ((n : ℝ) + (m : ℝ) + 1) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
          linarith
        calc ((n + 1 - m : ℕ) : ℝ) / ((n + m + 1 : ℕ) : ℝ)
            = 1 - (2 * (m : ℝ)) / ((n : ℝ) + (m : ℝ) + 1) := h1
          _ ≤ 1 - (2 * (m : ℝ)) / (2 * (n : ℝ) + 1) := by linarith
          _ = -(2 * (m : ℝ)) / (2 * (n : ℝ) + 1) + 1 := by ring
          _ ≤ Real.exp (-(2 * (m : ℝ)) / (2 * (n : ℝ) + 1)) :=
              Real.add_one_le_exp _
      have hstep : ((2 * n + 1).choose (n + m + 1) : ℝ) =
          ((2 * n + 1).choose (n + m) : ℝ) *
            (((n + 1 - m : ℕ) : ℝ) / ((n + m + 1 : ℕ) : ℝ)) := by
        rw [mul_div_assoc', eq_div_iff hden_pos.ne']
        exact hrec
      calc ((2 * n + 1).choose (n + m + 1) : ℝ)
          = ((2 * n + 1).choose (n + m) : ℝ) *
              (((n + 1 - m : ℕ) : ℝ) / ((n + m + 1 : ℕ) : ℝ)) := hstep
        _ ≤ (((2 * n + 1).choose n : ℝ) *
              Real.exp (-((m : ℝ) * ((m : ℝ) - 1)) / (2 * (n : ℝ) + 1))) *
              Real.exp (-(2 * (m : ℝ)) / (2 * (n : ℝ) + 1)) :=
            mul_le_mul ih hratio_le (by positivity) (by positivity)
        _ = ((2 * n + 1).choose n : ℝ) *
              Real.exp (-(((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) /
                (2 * (n : ℝ) + 1)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero]
      positivity

/-- Sub-Gaussian tail bound for the maximum of a uniform Łukasiewicz word of length `2 * n + 1`. -/
theorem card_lukasiewiczWords_exists_ge_le (n m : ℕ) :
    (((lukasiewiczWords n).filter fun w ↦
        ∃ k ≤ 2 * n, (2 * m : ℤ) ≤ binaryWalkPos 0 w k).card : ℝ) ≤
      (catalan n : ℝ) * (4 * Real.exp (-((m : ℝ) ^ 2) / (2 * (2 * (n : ℝ) + 1)))) := by
  have hcard_prod :
      (((lukasiewiczWords n).filter fun w ↦
          ∃ k ≤ 2 * n, (2 * m : ℤ) ≤ binaryWalkPos 0 w k).card : ℕ) * (2 * n + 1) ≤
      ((bridgeWords n).filter fun ε ↦
          ∃ k ≤ 2 * n + 1, (m : ℤ) ≤ binaryWalkPos 0 ε k).card +
        ((bridgeWords n).filter fun ε ↦
          ∃ k ≤ 2 * n + 1, binaryWalkPos 0 ε k ≤ -(m : ℤ)).card := by
    let A := (lukasiewiczWords n).filter fun w ↦ ∃ k ≤ 2 * n, (2 * m : ℤ) ≤ binaryWalkPos 0 w k
    let B₁ := (bridgeWords n).filter fun ε ↦ ∃ k ≤ 2 * n + 1, (m : ℤ) ≤ binaryWalkPos 0 ε k
    let B₂ := (bridgeWords n).filter fun ε ↦ ∃ k ≤ 2 * n + 1, binaryWalkPos 0 ε k ≤ -(m : ℤ)
    have hmul : A.card * (2 * n + 1) = (A ×ˢ (Finset.univ : Finset (Fin (2 * n + 1)))).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hmul]
    refine le_trans ?_ (Finset.card_union_le B₁ B₂)
    refine Finset.card_le_card_of_injOn
      (fun p : (Fin (2 * n + 1) → Bool) × Fin (2 * n + 1) ↦ cyclicShiftWord p.snd p.fst) ?_ ?_
    · intro p hp
      obtain ⟨hwA, _⟩ := Finset.mem_product.mp hp
      obtain ⟨hwL, ⟨k, hk_le, hwk⟩⟩ := Finset.mem_filter.mp hwA
      have hεB : cyclicShiftWord p.snd p.fst ∈ bridgeWords n :=
        cyclicShiftWord_mem_bridgeWords p.snd
          (mem_bridgeWords.mpr (mem_lukasiewiczWords.mp hwL).left)
      set ε := cyclicShiftWord p.snd p.fst
      have hw_rec : p.fst = cyclicShiftWord (leftmostMinIndex ε) ε := by
        have h := (lukasiewiczCycleEquiv n).symm_apply_apply (⟨p.fst, hwL⟩, p.snd)
        have h1 := congrArg (fun q ↦ q.fst.val) h
        simpa only [lukasiewiczCycleEquiv_symm_apply_fst_val, lukasiewiczCycleEquiv_apply_val]
          using h1.symm
      rw [hw_rec, binaryWalkPos_cyclicShiftWord _ ε (by omega)] at hwk
      have hε_end : binaryWalkPos 0 ε (2 * n + 1) = -1 := mem_bridgeWords.mp hεB
      rw [hε_end] at hwk
      change ε ∈ B₁ ∪ B₂
      rw [Finset.mem_union]
      split_ifs at hwk with hkr
      · by_cases hhi : (m : ℤ) ≤ binaryWalkPos 0 ε (k + (leftmostMinIndex ε).val)
        · exact Or.inl (Finset.mem_filter.mpr ⟨hεB, k + (leftmostMinIndex ε).val, hkr, hhi⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hεB, (leftmostMinIndex ε).val,
            (leftmostMinIndex ε).isLt.le, by omega⟩)
      · by_cases hhi : (m : ℤ) ≤ binaryWalkPos 0 ε (k + (leftmostMinIndex ε).val - (2 * n + 1))
        · exact Or.inl (Finset.mem_filter.mpr ⟨hεB, k + (leftmostMinIndex ε).val - (2 * n + 1),
            by omega, hhi⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hεB, (leftmostMinIndex ε).val,
            (leftmostMinIndex ε).isLt.le, by omega⟩)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hw₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).left).left
      have hw₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).left).left
      have hval : (lukasiewiczCycleEquiv n (⟨p₁.fst, hw₁⟩, p₁.snd)).val =
          (lukasiewiczCycleEquiv n (⟨p₂.fst, hw₂⟩, p₂.snd)).val := by
        simpa [lukasiewiczCycleEquiv_apply_val] using heq
      have hinj := (lukasiewiczCycleEquiv n).injective (Subtype.ext hval)
      have hfst : p₁.fst = p₂.fst := congrArg (fun q ↦ q.fst.val) hinj
      have hsnd : p₁.snd = p₂.snd := congrArg (fun q ↦ q.snd) hinj
      exact Prod.ext hfst hsnd
  have h1 := card_bridgeWords_exists_ge n m
  have h2 := card_bridgeWords_exists_le_neg n m
  rw [h1, h2] at hcard_prod
  have hchoose_le : (2 * n + 1).choose (n + m + 1) ≤ (2 * n + 1).choose (n + m) := by
    by_cases hle : n + m + 1 ≤ 2 * n + 1
    · have hrec := Nat.choose_succ_right_eq (2 * n + 1) (n + m)
      have hsub : 2 * n + 1 - (n + m) ≤ n + m + 1 := by omega
      nlinarith
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  have hcat_eq : ((catalan n : ℝ) * (2 * (n : ℝ) + 1)) = ((2 * n + 1).choose n : ℝ) := by
    have hbij := Fintype.card_congr (lukasiewiczCycleEquiv n)
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      card_lukasiewiczWords, card_bridgeWords] at hbij
    exact_mod_cast hbij
  have hprod_real :
      ((((lukasiewiczWords n).filter fun w ↦
          ∃ k ≤ 2 * n, (2 * m : ℤ) ≤ binaryWalkPos 0 w k).card : ℝ) * (2 * (n : ℝ) + 1)) ≤
        2 * ((2 * n + 1).choose (n + m) : ℝ) := by
    have : (((lukasiewiczWords n).filter fun w ↦
        ∃ k ≤ 2 * n, (2 * m : ℤ) ≤ binaryWalkPos 0 w k).card : ℕ) * (2 * n + 1) ≤
        2 * (2 * n + 1).choose (n + m) := by omega
    exact_mod_cast this
  have hexp_shift : Real.exp (-((m : ℝ) * ((m : ℝ) - 1)) / (2 * (n : ℝ) + 1)) ≤
      2 * Real.exp (-((m : ℝ) ^ 2) / (2 * (2 * (n : ℝ) + 1))) := by
    have hdiff : -((m : ℝ) * ((m : ℝ) - 1)) / (2 * (n : ℝ) + 1) =
        ((m : ℝ) - (m : ℝ) ^ 2 / 2) / (2 * (n : ℝ) + 1) +
          -((m : ℝ) ^ 2) / (2 * (2 * (n : ℝ) + 1)) := by
      field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity]
      ring
    rw [hdiff, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have hquad : (m : ℝ) - (m : ℝ) ^ 2 / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg ((m : ℝ) - 1)]
    have hdiv : ((m : ℝ) - (m : ℝ) ^ 2 / 2) / (2 * (n : ℝ) + 1) ≤ 1 / 2 := by
      have hden : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc ((m : ℝ) - (m : ℝ) ^ 2 / 2) / (2 * (n : ℝ) + 1)
          ≤ (1 / 2 : ℝ) / (2 * (n : ℝ) + 1) := div_le_div_of_nonneg_right hquad (by positivity)
        _ ≤ 1 / 2 := div_le_self (by norm_num) hden
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he4 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.exp_le_exp.mpr hdiv).trans hexp_half
  have hbound := hprod_real.trans
    (mul_le_mul_of_nonneg_left (choose_two_mul_add_one_le_exp n m) zero_le_two)
  rw [← hcat_eq] at hbound
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hexp_shift (show 0 ≤ 2 * ((catalan n : ℝ) *
    (2 * (n : ℝ) + 1)) by positivity)]

/-- **Uniform sub-Gaussian supremum-norm tail bound** for `uniformCatalanTreeMeasure n`:
for every `n : ℕ` and every `r ≥ 0`,
`(uniformCatalanTreeMeasure n : Measure _).real {e | r ≤ ‖e‖} ≤ 16 * exp (-r ^ 2 / 32)`. -/
theorem measureReal_norm_ge_uniformCatalanTreeMeasure_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)).real {e | r ≤ ‖e‖} ≤
      16 * Real.exp (-(r ^ 2) / 32) := by
  have hmeas_eq :
      (uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)).real {e | r ≤ ‖e‖} =
        (catalan n : ℝ)⁻¹ *
          (((BinaryTree.treesOfNumNodesEq n).filter fun t ↦
              r ≤ ‖t.normalizedInorderExcursion‖).card : ℝ) := by
    have hset : MeasurableSet {e : C(unitInterval, ℝ) | r ≤ ‖e‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    have hint := integral_uniformCatalanTreeMeasure n
      (Set.indicator {e : C(unitInterval, ℝ) | r ≤ ‖e‖} (1 : C(unitInterval, ℝ) → ℝ))
    rw [integral_indicator_one hset] at hint
    rw [hint]
    congr 1
    rw [Finset.sum_indicator_eq_sum_filter]
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Set.mem_ofPred_eq]
  rw [hmeas_eq]
  by_cases hr_small : r * Real.sqrt (2 * (n : ℝ) + 1) < 2
  · have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * (n : ℝ) + 1) := Real.sqrt_le_sqrt h1
    have hr_lt2 : r < 2 := by nlinarith
    have hprob_le1 : (catalan n : ℝ)⁻¹ *
        (((BinaryTree.treesOfNumNodesEq n).filter fun t ↦
            r ≤ ‖t.normalizedInorderExcursion‖).card : ℝ) ≤ 1 := by
      have hcat_pos : (0 : ℝ) < catalan n :=
        Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left
          (succ_mul_catalan_eq_centralBinom n ▸ Nat.centralBinom_pos n))
      have hle : (((BinaryTree.treesOfNumNodesEq n).filter fun t ↦
          r ≤ ‖t.normalizedInorderExcursion‖).card : ℝ) ≤ catalan n := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq
          (BinaryTree.treesOfNumNodesEq_card_eq_catalan n)
      exact (inv_mul_le_iff₀ hcat_pos).mpr (by linarith)
    have hexp_ge : (1 : ℝ) ≤ 16 * Real.exp (-(r ^ 2) / 32) := by
      have harg : (-1 : ℝ) ≤ -(r ^ 2) / 32 := by nlinarith
      have he : Real.exp (-1 : ℝ) ≤ Real.exp (-(r ^ 2) / 32) := Real.exp_le_exp.mpr harg
      have h16 : (1 : ℝ) ≤ 16 * Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg]
        have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        rw [← div_eq_mul_inv, one_le_div hpos]
        linarith
      linarith
    exact hprob_le1.trans hexp_ge
  · push Not at hr_small
    set m : ℕ := ⌊r * Real.sqrt (2 * (n : ℝ) + 1) / 2⌋₊
    have hm_pos : 1 ≤ m := by
      exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
    have hm_le : (2 * (m : ℝ)) ≤ r * Real.sqrt (2 * (n : ℝ) + 1) := by
      have hfl := Nat.floor_le (show 0 ≤ r * Real.sqrt (2 * (n : ℝ) + 1) / 2 by positivity)
      linarith
    have hm_ge : r * Real.sqrt (2 * (n : ℝ) + 1) / 4 ≤ (m : ℝ) := by
      have hlt := Nat.lt_floor_add_one (r * Real.sqrt (2 * (n : ℝ) + 1) / 2)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith
    have htree_card :
        (((BinaryTree.treesOfNumNodesEq n).filter fun t ↦
            r ≤ ‖t.normalizedInorderExcursion‖).card : ℕ) ≤
          2 * ((BinaryTree.treesOfNumNodesEq n).filter fun t ↦ 2 * m ≤ (maxLeftDepth t)).card := by
      let S := (BinaryTree.treesOfNumNodesEq n).filter fun t ↦
        r ≤ ‖t.normalizedInorderExcursion‖
      let A := (BinaryTree.treesOfNumNodesEq n).filter fun t ↦ 2 * m ≤ (maxLeftDepth t)
      let B := (BinaryTree.treesOfNumNodesEq n).filter fun t ↦ 2 * m ≤ (maxLeftDepth t.mirror)
      have hsub : S ⊆ A ∪ B := by
        intro t ht
        obtain ⟨ht_mem, hr_le⟩ := Finset.mem_filter.mp ht
        rw [norm_normalizedInorderExcursion_eq_maxHeight,
          BinaryTree.mem_treesOfNumNodesEq.mp ht_mem] at hr_le
        have hH_ge : 2 * r * Real.sqrt (2 * (n : ℝ) + 1) ≤ ((maxInorderHeight t) : ℝ) := by
          have hden : 0 < 2 * Real.sqrt (2 * (n : ℝ) + 1) := by positivity
          have := (le_div_iff₀ hden).mp hr_le
          linarith
        have h4m : 4 * m ≤ (maxInorderHeight t) := by
          have : (4 * m : ℝ) ≤ ((maxInorderHeight t) : ℝ) := by linarith
          exact_mod_cast this
        have hsplit := maxInorderHeight_le_add_mirror t
        rw [Finset.mem_union]
        by_cases hL : 2 * m ≤ (maxLeftDepth t)
        · exact Or.inl (Finset.mem_filter.mpr ⟨ht_mem, hL⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨ht_mem, by omega⟩)
      have hcardB : B.card = A.card := by
        refine Finset.card_bij (fun t _ ↦ t.mirror) ?_ ?_ ?_
        · intro t ht
          obtain ⟨ht_mem, hge⟩ := Finset.mem_filter.mp ht
          refine Finset.mem_filter.mpr ⟨?_, hge⟩
          rw [BinaryTree.mem_treesOfNumNodesEq, BinaryTree.numNodes_mirror]
          exact BinaryTree.mem_treesOfNumNodesEq.mp ht_mem
        · intro _ _ _ _ h; exact BinaryTree.mirror_injective h
        · intro t ht
          obtain ⟨ht_mem, hge⟩ := Finset.mem_filter.mp ht
          refine ⟨t.mirror, Finset.mem_filter.mpr ⟨?_, by simpa using hge⟩, by simp⟩
          rw [BinaryTree.mem_treesOfNumNodesEq, BinaryTree.numNodes_mirror]
          exact BinaryTree.mem_treesOfNumNodesEq.mp ht_mem
      calc S.card ≤ (A ∪ B).card := Finset.card_le_card hsub
        _ ≤ A.card + B.card := Finset.card_union_le A B
        _ = 2 * A.card := by rw [hcardB]; ring
    have hA_le_luk :
        ((BinaryTree.treesOfNumNodesEq n).filter fun t ↦ 2 * m ≤ (maxLeftDepth t)).card ≤
          ((lukasiewiczWords n).filter fun w ↦
            ∃ k ≤ 2 * n, (2 * m : ℤ) ≤ binaryWalkPos 0 w k).card := by
      refine Finset.card_le_card_of_injOn
        (fun t ↦ if ht : t ∈ BinaryTree.treesOfNumNodesEq n then
          (treeLukasiewiczEquiv n ⟨t, ht⟩).val else fun _ ↦ false) ?_ ?_
      · intro t ht
        obtain ⟨ht_mem, hge⟩ := Finset.mem_filter.mp ht
        simp only [ht_mem, ↓reduceDIte, Finset.mem_coe]
        refine Finset.mem_filter.mpr ⟨(treeLukasiewiczEquiv n ⟨t, ht_mem⟩).property, ?_⟩
        rw [treeLukasiewiczEquiv_apply_val]
        obtain ⟨k, hk, hwk⟩ := exists_binaryWalkPos_ge_maxLeftDepth t
          (BinaryTree.mem_treesOfNumNodesEq.mp ht_mem)
        exact ⟨k, hk, le_trans (by exact_mod_cast hge) hwk⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have hm₁ := (Finset.mem_filter.mp ht₁).left
        have hm₂ := (Finset.mem_filter.mp ht₂).left
        simp only [hm₁, hm₂, ↓reduceDIte] at heq
        exact congrArg Subtype.val ((treeLukasiewiczEquiv n).injective (Subtype.ext heq))
    have hcat_pos : (0 : ℝ) < catalan n :=
      Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left
        (succ_mul_catalan_eq_centralBinom n ▸ Nat.centralBinom_pos n))
    have hcard_real :
        (((BinaryTree.treesOfNumNodesEq n).filter fun t ↦
            r ≤ ‖t.normalizedInorderExcursion‖).card : ℝ) ≤
          2 * ((catalan n : ℝ) *
            (4 * Real.exp (-((m : ℝ) ^ 2) / (2 * (2 * (n : ℝ) + 1))))) := by
      have h1 : (((BinaryTree.treesOfNumNodesEq n).filter fun t ↦
          r ≤ ‖t.normalizedInorderExcursion‖).card : ℝ) ≤
          2 * (((lukasiewiczWords n).filter fun w ↦
            ∃ k ≤ 2 * n, (2 * m : ℤ) ≤ binaryWalkPos 0 w k).card : ℝ) := by
        exact_mod_cast htree_card.trans (Nat.mul_le_mul_left 2 hA_le_luk)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (card_lukasiewiczWords_exists_ge_le n m) zero_le_two)
    have hexp_le : Real.exp (-((m : ℝ) ^ 2) / (2 * (2 * (n : ℝ) + 1))) ≤
        Real.exp (-(r ^ 2) / 32) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : r ^ 2 * (2 * (n : ℝ) + 1) / 16 ≤ (m : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hm_ge 2
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
        linarith
      have hden : (0 : ℝ) < 2 * (2 * (n : ℝ) + 1) := by positivity
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 32)]
      nlinarith
    calc (catalan n : ℝ)⁻¹ *
          (((BinaryTree.treesOfNumNodesEq n).filter fun t ↦
              r ≤ ‖t.normalizedInorderExcursion‖).card : ℝ)
        ≤ (catalan n : ℝ)⁻¹ *
            (2 * ((catalan n : ℝ) *
              (4 * Real.exp (-((m : ℝ) ^ 2) / (2 * (2 * (n : ℝ) + 1)))))) :=
          mul_le_mul_of_nonneg_left hcard_real (inv_nonneg.mpr hcat_pos.le)
      _ = 8 * Real.exp (-((m : ℝ) ^ 2) / (2 * (2 * (n : ℝ) + 1))) := by
          field_simp [hcat_pos.ne']; ring
      _ ≤ 8 * Real.exp (-(r ^ 2) / 32) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ ≤ 16 * Real.exp (-(r ^ 2) / 32) := by linarith [Real.exp_pos (-(r ^ 2) / 32)]

/-- **Uniform supremum-norm moment bounds (standard Lean axioms)**:
for every `p : ℕ`, there exists `C > 0` such that
`∫ e, ‖e‖ ^ p ∂uniformCatalanTreeMeasure n ≤ C` for all `n : ℕ`. -/
theorem exists_uniform_norm_pow_bound_uniformCatalanTreeMeasure (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫ e : C(unitInterval, ℝ), ‖e‖ ^ p
        ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ))) ≤ C := by
  have hsumm : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p * Real.exp (-((k : ℝ) ^ 2) / 32) := by
    have hdom : ∀ k : ℕ, ‖((k + 1 : ℕ) : ℝ) ^ p * Real.exp (-((k : ℝ) ^ 2) / 32)‖ ≤
        (4 * ((2 : ℝ) ^ p * (32 ^ (p + 2) * ((p + 2)! : ℝ)))) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases k with _ | k
      · simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_pow, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero,
          inv_one, mul_one]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (32 : ℝ) ^ (p + 2) := one_le_pow₀ (by norm_num)
        have h3 : (1 : ℝ) ≤ ((p + 2)! : ℝ) := by exact_mod_cast Nat.factorial_pos (p + 2)
        have h23 : (1 : ℝ) ≤ (32 : ℝ) ^ (p + 2) * ((p + 2)! : ℝ) :=
          one_le_mul_of_one_le_of_one_le h2 h3
        have h123 : (1 : ℝ) ≤ (2 : ℝ) ^ p * ((32 : ℝ) ^ (p + 2) * ((p + 2)! : ℝ)) :=
          one_le_mul_of_one_le_of_one_le h1 h23
        linarith
      · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hpow : (((k + 1 + 1 : ℕ) : ℝ)) ^ p ≤ (2 : ℝ) ^ p * ((k + 1 : ℕ) : ℝ) ^ p := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ p
          push_cast; linarith
        have hexp_inv : Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / 32) ≤
            (32 ^ (p + 2) * ((p + 2)! : ℝ)) / (((k + 1 : ℕ) : ℝ) ^ (2 * (p + 2))) := by
          have hx : 0 ≤ (((k + 1 : ℕ) : ℝ) ^ 2) / 32 := by positivity
          have h := Real.pow_div_factorial_le_exp ((((k + 1 : ℕ) : ℝ) ^ 2) / 32) hx (p + 2)
          have hpos_e : 0 < Real.exp ((((k + 1 : ℕ) : ℝ) ^ 2) / 32) := Real.exp_pos _
          have hpos_k : 0 < ((k + 1 : ℕ) : ℝ) ^ (2 * (p + 2)) := by positivity
          rw [show -(((k + 1 : ℕ) : ℝ) ^ 2) / 32 = -((((k + 1 : ℕ) : ℝ) ^ 2) / 32) by ring,
            Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hpos_e hpos_k]
          rw [div_pow, ← pow_mul, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at h
          have h32 : (0 : ℝ) < (32 : ℝ) ^ (p + 2) := by positivity
          have h' := mul_le_mul_of_nonneg_left h h32.le
          rw [← mul_assoc, mul_div_cancel₀ _ h32.ne'] at h'
          linarith
        have hsq_le : ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          push_cast; nlinarith
        have hpow_le : ((k + 1 : ℕ) : ℝ) ^ p * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
            ((k + 1 : ℕ) : ℝ) ^ (2 * (p + 2)) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ hk1 (by omega)
        have hfrac : ((k + 1 : ℕ) : ℝ) ^ p / ((k + 1 : ℕ) : ℝ) ^ (2 * (p + 2)) ≤
            4 * (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          calc ((k + 1 : ℕ) : ℝ) ^ p
              = ((k + 1 : ℕ) : ℝ) ^ p * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 *
                  (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
                field_simp
            _ ≤ ((k + 1 : ℕ) : ℝ) ^ p * (4 * ((k + 1 : ℕ) : ℝ) ^ 2) *
                  (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
                gcongr
            _ = 4 * (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
                  (((k + 1 : ℕ) : ℝ) ^ p * ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
            _ ≤ 4 * (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
                  ((k + 1 : ℕ) : ℝ) ^ (2 * (p + 2)) := by
                gcongr
        calc ((k + 1 + 1 : ℕ) : ℝ) ^ p * Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / 32)
            ≤ ((2 : ℝ) ^ p * ((k + 1 : ℕ) : ℝ) ^ p) *
                ((32 ^ (p + 2) * ((p + 2)! : ℝ)) / (((k + 1 : ℕ) : ℝ) ^ (2 * (p + 2)))) :=
              mul_le_mul hpow hexp_inv (Real.exp_nonneg _) (by positivity)
          _ = ((2 : ℝ) ^ p * (32 ^ (p + 2) * ((p + 2)! : ℝ))) *
                (((k + 1 : ℕ) : ℝ) ^ p / ((k + 1 : ℕ) : ℝ) ^ (2 * (p + 2))) := by ring
          _ ≤ ((2 : ℝ) ^ p * (32 ^ (p + 2) * ((p + 2)! : ℝ))) *
                (4 * (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = (4 * ((2 : ℝ) ^ p * (32 ^ (p + 2) * ((p + 2)! : ℝ)))) *
                (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
    have hinv_summ : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
        Nat.succ_injective
      simpa only [Function.comp_def] using h
    exact Summable.of_norm_bounded (hinv_summ.mul_left _) hdom
  refine ⟨1 + 16 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ p * Real.exp (-((k : ℝ) ^ 2) / 32), by
    have hnn : 0 ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ p * Real.exp (-((k : ℝ) ^ 2) / 32) :=
      tsum_nonneg fun k ↦ by positivity
    linarith, fun n ↦ ?_⟩
  let μ : Measure C(unitInterval, ℝ) := uniformCatalanTreeMeasure n
  have hmax_ex : ∃ K : ℕ, ∀ t ∈ BinaryTree.treesOfNumNodesEq n,
      ‖t.normalizedInorderExcursion‖ < (K : ℝ) := by
    refine ⟨n + 1, fun t ht ↦ ?_⟩
    rw [norm_normalizedInorderExcursion_eq_maxHeight,
      BinaryTree.mem_treesOfNumNodesEq.mp ht]
    have hH : (maxInorderHeight t) ≤ 2 * n + 1 := by
      have := (maxInorderHeight_le_numNodes t)
      rw [BinaryTree.mem_treesOfNumNodesEq.mp ht] at this
      omega
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * (n : ℝ) + 1) := Real.sqrt_le_sqrt h1
    have hH' : ((maxInorderHeight t) : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hH
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨K, hK⟩ := hmax_ex
  have hpw : ∀ t ∈ BinaryTree.treesOfNumNodesEq n,
      ‖t.normalizedInorderExcursion‖ ^ p ≤
        ∑ k ∈ Finset.range K,
          ((k + 1 : ℕ) : ℝ) ^ p *
            Set.indicator {e : C(unitInterval, ℝ) | (k : ℝ) ≤ ‖e‖} (1 : C(unitInterval, ℝ) → ℝ)
              t.normalizedInorderExcursion := fun t ht ↦ by
    set x := ‖t.normalizedInorderExcursion‖
    let k₀ : ℕ := ⌊x⌋₊
    have hk₀_lt : k₀ < K := (Nat.floor_lt (norm_nonneg _)).mpr (hK t ht)
    have hterm : x ^ p ≤ ((k₀ + 1 : ℕ) : ℝ) ^ p *
        Set.indicator {e : C(unitInterval, ℝ) | (k₀ : ℝ) ≤ ‖e‖} (1 : C(unitInterval, ℝ) → ℝ)
          t.normalizedInorderExcursion := by
      have hmem : t.normalizedInorderExcursion ∈ {e : C(unitInterval, ℝ) | (k₀ : ℝ) ≤ ‖e‖} :=
        Nat.floor_le (norm_nonneg _)
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by exact_mod_cast (Nat.lt_floor_add_one x).le) p
    exact hterm.trans (Finset.single_le_sum (f := fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ p *
        Set.indicator {e : C(unitInterval, ℝ) | (k : ℝ) ≤ ‖e‖} (1 : C(unitInterval, ℝ) → ℝ)
          t.normalizedInorderExcursion)
      (fun k _ ↦ by
        refine mul_nonneg (by positivity) ?_
        by_cases h : t.normalizedInorderExcursion ∈ {e : C(unitInterval, ℝ) | (k : ℝ) ≤ ‖e‖}
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h])
      (Finset.mem_range.mpr hk₀_lt))
  have hint_le : (∫ e : C(unitInterval, ℝ), ‖e‖ ^ p ∂μ) ≤
      ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ p * μ.real {e | (k : ℝ) ≤ ‖e‖} := by
    rw [integral_uniformCatalanTreeMeasure]
    have hsum_le : ∑ t ∈ BinaryTree.treesOfNumNodesEq n, ‖t.normalizedInorderExcursion‖ ^ p ≤
        ∑ t ∈ BinaryTree.treesOfNumNodesEq n, ∑ k ∈ Finset.range K,
          ((k + 1 : ℕ) : ℝ) ^ p *
            Set.indicator {e : C(unitInterval, ℝ) | (k : ℝ) ≤ ‖e‖} (1 : C(unitInterval, ℝ) → ℝ)
              t.normalizedInorderExcursion :=
      Finset.sum_le_sum fun t ht ↦ hpw t ht
    calc (catalan n : ℝ)⁻¹ *
          ∑ t ∈ BinaryTree.treesOfNumNodesEq n, ‖t.normalizedInorderExcursion‖ ^ p
        ≤ (catalan n : ℝ)⁻¹ *
            ∑ t ∈ BinaryTree.treesOfNumNodesEq n, ∑ k ∈ Finset.range K,
              ((k + 1 : ℕ) : ℝ) ^ p *
                Set.indicator {e : C(unitInterval, ℝ) | (k : ℝ) ≤ ‖e‖}
                  (1 : C(unitInterval, ℝ) → ℝ) t.normalizedInorderExcursion :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ p *
            ((catalan n : ℝ)⁻¹ *
              ∑ t ∈ BinaryTree.treesOfNumNodesEq n,
                Set.indicator {e : C(unitInterval, ℝ) | (k : ℝ) ≤ ‖e‖}
                  (1 : C(unitInterval, ℝ) → ℝ) t.normalizedInorderExcursion) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]; ring
      _ = ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ p * μ.real {e | (k : ℝ) ≤ ‖e‖} := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          rw [← integral_uniformCatalanTreeMeasure,
            integral_indicator_one (isClosed_le continuous_const continuous_norm).measurableSet]
  calc (∫ e : C(unitInterval, ℝ), ‖e‖ ^ p ∂μ)
      ≤ ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ p * μ.real {e | (k : ℝ) ≤ ‖e‖} := hint_le
    _ ≤ ∑ k ∈ Finset.range K,
          ((k + 1 : ℕ) : ℝ) ^ p * (16 * Real.exp (-((k : ℝ) ^ 2) / 32)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (measureReal_norm_ge_uniformCatalanTreeMeasure_le n (Nat.cast_nonneg k)) (by positivity)
    _ = 16 * ∑ k ∈ Finset.range K,
          ((k + 1 : ℕ) : ℝ) ^ p * Real.exp (-((k : ℝ) ^ 2) / 32) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ 16 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ p * Real.exp (-((k : ℝ) ^ 2) / 32) :=
        mul_le_mul_of_nonneg_left
          (hsumm.sum_le_tsum (Finset.range K) fun k _ ↦ by positivity) (by norm_num)
    _ ≤ 1 + 16 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ p * Real.exp (-((k : ℝ) ^ 2) / 32) := by linarith

/-! ### 4. Path-Flipping Action and Left–Right Depth Balance -/


/-- List of root-to-vertex boolean addresses (`false` = left, `true` = right) in inorder traversal
of `t : BinaryTree Unit`. -/
def inorderAddrs : BinaryTree Unit → List (List Bool)
  | .nil => [[]]
  | .node _ l r =>
      ((inorderAddrs l).map (false :: ·)) ++ [[]] ++ ((inorderAddrs r).map (true :: ·))

@[simp, grind =]
theorem length_inorderAddrs (t : BinaryTree Unit) :
    (inorderAddrs t).length = 2 * t.numNodes + 1 := by
  induction t with
  | nil => simp [inorderAddrs, numNodes]
  | node u l r ihl ihr =>
    cases u
    simp only [inorderAddrs, List.length_append, List.length_map, List.length_singleton,
      numNodes, ihl, ihr]
    omega

/-- Signed left-minus-right count `dL(a) - dR(a)` of a boolean path address `a`. -/
def addrImbalance : List Bool → ℤ
  | [] => 0
  | false :: a => addrImbalance a + 1
  | true :: a => addrImbalance a - 1

/-- Every `(dL, dR, _)` in `(inorderDepthPairs t)` agrees in length and imbalance with the
corresponding address in `(inorderAddrs t)`. -/
theorem map_addr_eq_inorderDepthPairs (t : BinaryTree Unit) :
    (inorderAddrs t).map (fun a ↦ (a.length, addrImbalance a)) =
      (inorderDepthPairs t).map (fun p ↦ (p.fst + p.snd.fst, (p.fst : ℤ) - (p.snd.fst : ℤ))) := by
  induction t with
  | nil => simp [inorderAddrs, inorderDepthPairs_nil, addrImbalance]
  | node u l r ihl ihr =>
    cases u
    simp only [inorderAddrs, inorderDepthPairs_node, List.map_append, List.map_map,
      List.map_cons, List.map_nil]
    congr 1
    · congr 1
      · have h1 : ((inorderAddrs l).map ((fun a ↦ (a.length, addrImbalance a)) ∘ (false :: ·))) =
            ((inorderAddrs l).map (fun a ↦ (a.length, addrImbalance a))).map
              (fun q ↦ (q.fst + 1, q.snd + 1)) := by
          rw [List.map_map]
          refine List.map_congr_left fun a _ ↦ ?_
          simp [addrImbalance]
        rw [h1, ihl, List.map_map]
        refine List.map_congr_left fun p _ ↦ ?_
        dsimp only [Function.comp_apply]
        ext <;> push_cast <;> omega
    · have h2 : ((inorderAddrs r).map ((fun a ↦ (a.length, addrImbalance a)) ∘ (true :: ·))) =
          ((inorderAddrs r).map (fun a ↦ (a.length, addrImbalance a))).map
            (fun q ↦ (q.fst + 1, q.snd - 1)) := by
        rw [List.map_map]
        refine List.map_congr_left fun a _ ↦ ?_
        simp [addrImbalance]
      rw [h2, ihr, List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      dsimp only [Function.comp_apply]
      ext <;> push_cast <;> omega

/-- All addresses in `(inorderAddrs t)` are pairwise distinct. -/
theorem nodup_inorderAddrs (t : BinaryTree Unit) : (inorderAddrs t).Nodup := by
  induction t with
  | nil => simp [inorderAddrs]
  | node u l r ihl ihr =>
    cases u
    rw [inorderAddrs, List.append_assoc, List.nodup_append]
    refine ⟨ihl.map (fun _ _ h ↦ (List.cons.inj h).right), ?_, ?_⟩
    · rw [List.singleton_append, List.nodup_cons]
      refine ⟨fun h ↦ ?_, ihr.map (fun _ _ h ↦ (List.cons.inj h).right)⟩
      obtain ⟨_, _, hc⟩ := List.mem_map.mp h
      simp at hc
    · intro x hx y hy hxy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      rw [List.singleton_append, List.mem_cons] at hy
      rcases hy with rfl | hy
      · simp at hxy
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        simp at hxy

/-- Bitwise XOR of two boolean lists of equal length. -/
def xorList : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | b :: bs, m :: ms => (xor b m) :: xorList bs ms

@[simp]
theorem length_xorList : ∀ (a m : List Bool), (xorList a m).length = min a.length m.length
  | [], _ => by simp [xorList]
  | _ :: _, [] => by simp [xorList]
  | _ :: as, _ :: ms => by simp [xorList, length_xorList as ms, Nat.add_min_add_right]

theorem xorList_self_right : ∀ (a m : List Bool), a.length = m.length →
    xorList (xorList a m) m = a
  | [], [], _ => by simp [xorList]
  | b :: as, m :: ms, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [xorList, xorList_self_right as ms h]
    cases b <;> cases m <;> rfl

/-- Flip left/right orientation at every ancestor along address `a` according to mask `m`. -/
def flipAlong : BinaryTree Unit → List Bool → List Bool → BinaryTree Unit
  | t, [], _ => t
  | t, _, [] => t
  | .nil, _ :: _, _ :: _ => .nil
  | .node () l r, false :: as, false :: ms => (flipAlong l as ms) △ r
  | .node () l r, false :: as, true :: ms => r △ (flipAlong l as ms)
  | .node () l r, true :: as, false :: ms => l △ (flipAlong r as ms)
  | .node () l r, true :: as, true :: ms => (flipAlong r as ms) △ l

theorem numNodes_flipAlong : ∀ (t : BinaryTree Unit) (a m : List Bool),
    (flipAlong t a m).numNodes = t.numNodes
  | t, [], _ => by simp [flipAlong]
  | t, _ :: _, [] => by simp [flipAlong]
  | .nil, _ :: _, _ :: _ => by simp [flipAlong]
  | .node () l r, false :: as, false :: ms => by
    simp only [flipAlong, numNodes, numNodes_flipAlong l as ms]
  | .node () l r, false :: as, true :: ms => by
    simp only [flipAlong, numNodes, numNodes_flipAlong l as ms]; omega
  | .node () l r, true :: as, false :: ms => by
    simp only [flipAlong, numNodes, numNodes_flipAlong r as ms]
  | .node () l r, true :: as, true :: ms => by
    simp only [flipAlong, numNodes, numNodes_flipAlong r as ms]; omega

theorem xorList_mem_inorderAddrs_flipAlong :
    ∀ (t : BinaryTree Unit) (a m : List Bool),
      a ∈ (inorderAddrs t) → a.length = m.length →
      xorList a m ∈ inorderAddrs (flipAlong t a m)
  | t, [], [], _, _ => by
    cases t <;> simp [flipAlong, xorList, inorderAddrs]
  | .nil, _ :: _, _, ha, _ => by simp [inorderAddrs] at ha
  | .node () l r, false :: as, false :: ms, ha, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [inorderAddrs, List.append_assoc, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    have has : as ∈ (inorderAddrs l) := by
      rcases ha with ⟨x, hx, hcons⟩ | hc | ⟨x, _, hcons⟩
      · exact (List.cons.inj hcons).right ▸ hx
      · simp at hc
      · simp at hcons
    simp only [flipAlong, xorList, Bool.bne_false, inorderAddrs, List.append_assoc, List.mem_append,
      List.mem_map]
    exact Or.inl ⟨xorList as ms, xorList_mem_inorderAddrs_flipAlong l as ms has hlen, rfl⟩
  | .node () l r, false :: as, true :: ms, ha, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [inorderAddrs, List.append_assoc, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    have has : as ∈ (inorderAddrs l) := by
      rcases ha with ⟨x, hx, hcons⟩ | hc | ⟨x, _, hcons⟩
      · exact (List.cons.inj hcons).right ▸ hx
      · simp at hc
      · simp at hcons
    simp only [flipAlong, xorList, Bool.false_bne, inorderAddrs, List.append_assoc, List.mem_append,
      List.mem_map, List.mem_cons]
    exact Or.inr (Or.inr ⟨xorList as ms, xorList_mem_inorderAddrs_flipAlong l as ms has hlen, rfl⟩)
  | .node () l r, true :: as, false :: ms, ha, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [inorderAddrs, List.append_assoc, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    have has : as ∈ (inorderAddrs r) := by
      rcases ha with ⟨x, _, hcons⟩ | hc | ⟨x, hx, hcons⟩
      · simp at hcons
      · simp at hc
      · exact (List.cons.inj hcons).right ▸ hx
    simp only [flipAlong, xorList, Bool.bne_false, inorderAddrs, List.append_assoc, List.mem_append,
      List.mem_map, List.mem_cons]
    exact Or.inr (Or.inr ⟨xorList as ms, xorList_mem_inorderAddrs_flipAlong r as ms has hlen, rfl⟩)
  | .node () l r, true :: as, true :: ms, ha, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [inorderAddrs, List.append_assoc, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    have has : as ∈ (inorderAddrs r) := by
      rcases ha with ⟨x, _, hcons⟩ | hc | ⟨x, hx, hcons⟩
      · simp at hcons
      · simp at hc
      · exact (List.cons.inj hcons).right ▸ hx
    simp only [flipAlong, xorList, Bool.true_bne, Bool.not_true, inorderAddrs, List.append_assoc,
      List.mem_append, List.mem_map]
    exact Or.inl ⟨xorList as ms, xorList_mem_inorderAddrs_flipAlong r as ms has hlen, rfl⟩

theorem flipAlong_involutive :
    ∀ (t : BinaryTree Unit) (a m : List Bool),
      a.length = m.length →
      flipAlong (flipAlong t a m) (xorList a m) m = t
  | t, [], [], _ => by simp [flipAlong, xorList]
  | .nil, _ :: _, _ :: _, _ => by simp [flipAlong, xorList]
  | .node () l r, false :: as, false :: ms, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [flipAlong, xorList, flipAlong_involutive l as ms h]
  | .node () l r, false :: as, true :: ms, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [flipAlong, xorList, flipAlong_involutive l as ms h]
  | .node () l r, true :: as, false :: ms, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [flipAlong, xorList, flipAlong_involutive r as ms h]
  | .node () l r, true :: as, true :: ms, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [flipAlong, xorList, flipAlong_involutive r as ms h]



private lemma exp_add_exp_neg_le (x : ℝ) :
    Real.exp x + Real.exp (-x) ≤ 2 * Real.exp (x ^ 2 / 2) := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.exp t + Real.exp (-t) ≤ 2 * Real.exp (t ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have := h (-x) (neg_nonneg.mpr hx)
      simpa only [neg_neg, neg_sq, add_comm] using this
  intro t ht
  have hexp_neg : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-u)) u := fun u ↦ by
    have h := ((hasDerivAt_id u).fun_neg).exp
    simpa only [id_eq, mul_neg, mul_one] using h
  have hk : ∀ s : ℝ, 0 ≤ s → (1 - s) * Real.exp s - (1 + s) * Real.exp (-s) ≤ 0 := fun s hs ↦ by
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.exp y - (1 + y) * Real.exp (-y))
          (-(u * (Real.exp u - Real.exp (-u)))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.exp y) (-u * Real.exp u) u := by
        have h := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_mul
          (Real.hasDerivAt_exp u)
        convert h using 1
        ring
      have h2 : HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.exp (-y)) (-u * Real.exp (-u)) u := by
        have h := ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_mul (hexp_neg u)
        convert h using 1
        ring
      convert h1.fun_sub h2 using 1
      ring
    have hanti : AntitoneOn (fun y : ℝ ↦ (1 - y) * Real.exp y - (1 + y) * Real.exp (-y))
        (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hderiv u (interior_subset hu)).deriv]
          have hu0 : 0 ≤ u := interior_subset hu
          have hex : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
          nlinarith)
    have hle := hanti (Set.mem_Ici.mpr le_rfl) hs hs
    simpa using hle
  have hderivg : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2) / 2) * (Real.exp y + Real.exp (-y)))
        (Real.exp (-(u ^ 2) / 2) * ((1 - u) * Real.exp u - (1 + u) * Real.exp (-u))) u :=
    fun u _ ↦ by
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2) / 2))
          (Real.exp (-(u ^ 2) / 2) * (-u)) u := by
        have harg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-u) u := by
          have h := (((hasDerivAt_pow 2 u).fun_neg).div_const 2)
          convert h using 1
          ring
        exact harg.exp
      have h := hexp.fun_mul ((Real.hasDerivAt_exp u).fun_add (hexp_neg u))
      convert h using 1
      ring
  have hantig : AntitoneOn
      (fun y : ℝ ↦ Real.exp (-(y ^ 2) / 2) * (Real.exp y + Real.exp (-y))) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u hu ↦ (hderivg u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderivg u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hderivg u (interior_subset hu)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hk u (interior_subset hu)))
  have hgle := hantig (Set.mem_Ici.mpr le_rfl) ht ht
  have hgle' : Real.exp (-(t ^ 2) / 2) * (Real.exp t + Real.exp (-t)) ≤ 2 := by
    have h0 : Real.exp (-((0 : ℝ) ^ 2) / 2) * (Real.exp 0 + Real.exp (-(0 : ℝ))) = 2 := by
      norm_num
    linarith
  have hpos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  have hmul : Real.exp (-(t ^ 2) / 2) * Real.exp (t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -(t ^ 2) / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero]
  calc Real.exp t + Real.exp (-t)
      = (Real.exp (-(t ^ 2) / 2) * (Real.exp t + Real.exp (-t))) * Real.exp (t ^ 2 / 2) := by
        rw [mul_right_comm, hmul, one_mul]
    _ ≤ 2 * Real.exp (t ^ 2 / 2) := mul_le_mul_of_nonneg_right hgle' hpos.le

/-- Elementary Hoeffding inequality on the discrete hypercube `Fin d → Bool`:
for every `d : ℕ` and `t ≥ 0`,
`# {b : Fin d → Bool | t ≤ |∑ i, binaryStep (b i)|} ≤ 2 * 2 ^ d * exp (-t ^ 2 / (2 * d))`
(for `d ≥ 1`). -/
theorem card_rademacher_abs_sum_ge_le {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter fun b : Fin d → Bool ↦
        t ≤ |(∑ i : Fin d, (binaryStep (b i) : ℝ))|).card : ℝ) ≤
      2 * (2 : ℝ) ^ d * Real.exp (-(t ^ 2) / (2 * (d : ℝ))) := by
  have hmgf : ∀ lam : ℝ,
      (∑ b : Fin d → Bool, Real.exp (lam * ∑ i : Fin d, (binaryStep (b i) : ℝ))) ≤
        (2 : ℝ) ^ d * Real.exp ((d : ℝ) * lam ^ 2 / 2) := fun lam ↦ by
    have hprod : (∑ b : Fin d → Bool, Real.exp (lam * ∑ i : Fin d, (binaryStep (b i) : ℝ))) =
        ∏ _i : Fin d, (Real.exp lam + Real.exp (-lam)) := by
      have h1 : ∀ b : Fin d → Bool,
          Real.exp (lam * ∑ i : Fin d, (binaryStep (b i) : ℝ)) =
            ∏ i : Fin d, Real.exp (lam * (binaryStep (b i) : ℝ)) := fun b ↦ by
        rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun (_ : Fin d) (b : Bool) ↦ Real.exp (lam * (binaryStep b : ℝ)))]
      refine Finset.prod_congr rfl fun _ _ ↦ ?_
      simp
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcosh : Real.exp lam + Real.exp (-lam) ≤ 2 * Real.exp (lam ^ 2 / 2) :=
      exp_add_exp_neg_le lam
    calc (Real.exp lam + Real.exp (-lam)) ^ d
        ≤ (2 * Real.exp (lam ^ 2 / 2)) ^ d :=
          pow_le_pow_left₀ (by positivity) hcosh d
      _ = (2 : ℝ) ^ d * Real.exp ((d : ℝ) * lam ^ 2 / 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
  have honeside : ∀ lam : ℝ, 0 ≤ lam →
      ((Finset.univ.filter fun b : Fin d → Bool ↦
          t ≤ ∑ i : Fin d, (binaryStep (b i) : ℝ)).card : ℝ) * Real.exp (lam * t) ≤
        (2 : ℝ) ^ d * Real.exp ((d : ℝ) * lam ^ 2 / 2) := fun lam hlam ↦ by
    calc ((Finset.univ.filter fun b : Fin d → Bool ↦
            t ≤ ∑ i : Fin d, (binaryStep (b i) : ℝ)).card : ℝ) * Real.exp (lam * t)
        = ∑ _b ∈ Finset.univ.filter (fun b : Fin d → Bool ↦
            t ≤ ∑ i : Fin d, (binaryStep (b i) : ℝ)), Real.exp (lam * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin d → Bool ↦
            t ≤ ∑ i : Fin d, (binaryStep (b i) : ℝ)),
            Real.exp (lam * ∑ i : Fin d, (binaryStep (b i) : ℝ)) :=
          Finset.sum_le_sum fun b hb ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hb).right hlam)
      _ ≤ ∑ b : Fin d → Bool, Real.exp (lam * ∑ i : Fin d, (binaryStep (b i) : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.exp_nonneg _
      _ ≤ (2 : ℝ) ^ d * Real.exp ((d : ℝ) * lam ^ 2 / 2) := hmgf lam
  have hsymm :
      ((Finset.univ.filter fun b : Fin d → Bool ↦
          t ≤ -(∑ i : Fin d, (binaryStep (b i) : ℝ))).card) =
        ((Finset.univ.filter fun b : Fin d → Bool ↦
          t ≤ ∑ i : Fin d, (binaryStep (b i) : ℝ)).card) := by
    refine Finset.card_bij (fun b _ i ↦ !(b i)) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hneg : ∑ i : Fin d, (binaryStep (!(b i)) : ℝ) =
          -(∑ i : Fin d, (binaryStep (b i) : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      rwa [hneg]
    · intro b₁ _ b₂ _ h
      funext i
      have hi := congrFun h i
      cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all
    · intro b hb
      refine ⟨fun i ↦ !(b i), ?_, by funext i; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hneg : ∑ i : Fin d, (binaryStep (!(b i)) : ℝ) =
          -(∑ i : Fin d, (binaryStep (b i) : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [hneg, neg_neg]; exact hb
  have hunion :
      ((Finset.univ.filter fun b : Fin d → Bool ↦
          t ≤ |(∑ i : Fin d, (binaryStep (b i) : ℝ))|).card) ≤
        2 * ((Finset.univ.filter fun b : Fin d → Bool ↦
          t ≤ ∑ i : Fin d, (binaryStep (b i) : ℝ)).card) := by
    have hsub : (Finset.univ.filter fun b : Fin d → Bool ↦
          t ≤ |(∑ i : Fin d, (binaryStep (b i) : ℝ))|) ⊆
        (Finset.univ.filter fun b : Fin d → Bool ↦
          t ≤ ∑ i : Fin d, (binaryStep (b i) : ℝ)) ∪
        (Finset.univ.filter fun b : Fin d → Bool ↦
          t ≤ -(∑ i : Fin d, (binaryStep (b i) : ℝ))) := by
      intro b hb
      rw [Finset.mem_union]
      have h := (Finset.mem_filter.mp hb).right
      rcases le_abs.mp h with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ = 2 * _ := by rw [hsymm]; ring
  set lam : ℝ := t / (d : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 := honeside lam (by positivity)
  have hopt : ((Finset.univ.filter fun b : Fin d → Bool ↦
      t ≤ ∑ i : Fin d, (binaryStep (b i) : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ d * Real.exp (-(t ^ 2) / (2 * (d : ℝ))) := by
    have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
    rw [← mul_le_mul_iff_left₀ hexp_pos, mul_assoc, ← Real.exp_add]
    have hexp_eq : -(t ^ 2) / (2 * (d : ℝ)) + lam * t = (d : ℝ) * lam ^ 2 / 2 := by
      dsimp only [lam]; field_simp [hd_pos.ne']; ring
    rw [hexp_eq]
    exact h1
  have hunion_r : ((Finset.univ.filter fun b : Fin d → Bool ↦
      t ≤ |(∑ i : Fin d, (binaryStep (b i) : ℝ))|).card : ℝ) ≤
      2 * ((Finset.univ.filter fun b : Fin d → Bool ↦
        t ≤ ∑ i : Fin d, (binaryStep (b i) : ℝ)).card : ℝ) := by
    exact_mod_cast hunion
  nlinarith

/-- **Left–right depth balance in probability**: for every `ε > 0`, the probability under uniform
Catalan tree sampling that `maxDepthImbalance t ≥ ε * √(2 * n + 1)` tends to `0` as `n → ∞`. -/
theorem tendsto_prob_maxDepthImbalance_ge_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ (catalan n : ℝ)⁻¹ *
        (((BinaryTree.treesOfNumNodesEq n).filter fun t ↦
            ε * Real.sqrt (2 * (n : ℝ) + 1) ≤ ((maxDepthImbalance t) : ℝ)).card : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Choose `M ≥ 1` so the height tail `16 * exp (-M^2 / 128) < δ / 2`
  obtain ⟨M, hM_pos, hM_tail⟩ : ∃ M : ℝ, 1 ≤ M ∧ 16 * Real.exp (-(M ^ 2) / 128) < δ / 2 := by
    have hlim : Tendsto (fun x : ℝ ↦ 16 * Real.exp (-(x ^ 2) / 128)) atTop (𝓝 0) := by
      have harg : Tendsto (fun x : ℝ ↦ -(x ^ 2) / 128) atTop atBot := by
        have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        exact (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 16
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (δ / 2)
      (half_pos hδ))
    refine ⟨max 1 M₀, le_max_left _ _, ?_⟩
    have h := hM₀ (max 1 M₀) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    exact h
  -- For large `n`, `2 * (2n + 1) * exp (-ε^2 * √(2n + 1) / (2 * M)) < δ / 2`
  have hhoeff_lim : Tendsto
      (fun n : ℕ ↦ 2 * (2 * (n : ℝ) + 1) *
        Real.exp (-(ε ^ 2) * Real.sqrt (2 * (n : ℝ) + 1) / (2 * M)))
      atTop (𝓝 0) := by
    set c : ℝ := ε ^ 2 / (2 * M)
    have hc : 0 < c := by positivity
    have hstep : Tendsto (fun u : ℝ ↦ 2 * u ^ 2 * Real.exp (-(c * u))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-x)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have h2 := h1.comp (tendsto_id.const_mul_atTop hc)
      have h3 := h2.const_mul (2 / c ^ 2)
      rw [mul_zero] at h3
      refine h3.congr' (Filter.eventually_atTop.mpr ⟨1, fun u _ ↦ ?_⟩)
      dsimp only [Function.comp_apply, id_eq]
      field_simp [hc.ne']
    have hu : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
    refine (hstep.comp hu).congr' (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
    dsimp only [Function.comp_apply, c]
    rw [Real.sq_sqrt (by positivity)]
    congr 2; ring
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hhoeff_lim (δ / 2) (half_pos hδ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hcat_pos : (0 : ℝ) < catalan n :=
    Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left
      (succ_mul_catalan_eq_centralBinom n ▸ Nat.centralBinom_pos n))
  -- Split into high trees (`H(t) > M * √(2n+1)`) and bounded-height trees (`H(t) ≤ M * √(2n+1)`)
  let bad := (BinaryTree.treesOfNumNodesEq n).filter fun t ↦
    ε * Real.sqrt (2 * (n : ℝ) + 1) ≤ ((maxDepthImbalance t) : ℝ)
  let tall := (BinaryTree.treesOfNumNodesEq n).filter fun t ↦
    M / 2 ≤ ‖t.normalizedInorderExcursion‖
  let shortBad := (BinaryTree.treesOfNumNodesEq n).filter fun t ↦
    ((maxInorderHeight t) : ℝ) ≤ M * Real.sqrt (2 * (n : ℝ) + 1) ∧
      ε * Real.sqrt (2 * (n : ℝ) + 1) ≤ ((maxDepthImbalance t) : ℝ)
  have hsub : bad ⊆ tall ∪ shortBad := by
    intro t ht
    obtain ⟨ht_mem, himb⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_union]
    by_cases hH : ((maxInorderHeight t) : ℝ) ≤ M * Real.sqrt (2 * (n : ℝ) + 1)
    · exact Or.inr (Finset.mem_filter.mpr ⟨ht_mem, hH, himb⟩)
    · left
      refine Finset.mem_filter.mpr ⟨ht_mem, ?_⟩
      rw [norm_normalizedInorderExcursion_eq_maxHeight,
        BinaryTree.mem_treesOfNumNodesEq.mp ht_mem, le_div_iff₀ (by positivity)]
      linarith
  have htall_bound : (catalan n : ℝ)⁻¹ * (tall.card : ℝ) ≤ 16 * Real.exp (-(M ^ 2) / 128) := by
    have hEq : (catalan n : ℝ)⁻¹ * (tall.card : ℝ) =
        (uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)).real {e | M / 2 ≤ ‖e‖} := by
      have hset : MeasurableSet {e : C(unitInterval, ℝ) | M / 2 ≤ ‖e‖} :=
        (isClosed_le continuous_const continuous_norm).measurableSet
      have hint := integral_uniformCatalanTreeMeasure n
        (Set.indicator {e | M / 2 ≤ ‖e‖} (1 : C(unitInterval, ℝ) → ℝ))
      rw [integral_indicator_one hset] at hint
      rw [hint]
      congr 1
      rw [Finset.sum_indicator_eq_sum_filter]
      simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Set.mem_ofPred_eq, tall]
    rw [hEq]
    have h := measureReal_norm_ge_uniformCatalanTreeMeasure_le n (by positivity : 0 ≤ M / 2)
    simpa only [show -((M / 2) ^ 2) / 32 = -(M ^ 2) / 128 by ring] using h
  -- Bound `shortBad.card` via the path-flipping action on pointed trees `(t, a)` of depth `d`
  have hshort_bound : (catalan n : ℝ)⁻¹ * (shortBad.card : ℝ) ≤
      2 * (2 * (n : ℝ) + 1) *
        Real.exp (-(ε ^ 2) * Real.sqrt (2 * (n : ℝ) + 1) / (2 * M)) := by
    set D : ℕ := ⌊M * Real.sqrt (2 * (n : ℝ) + 1)⌋₊
    set θ : ℝ := ε * Real.sqrt (2 * (n : ℝ) + 1)
    have hθ_pos : 0 < θ := by positivity
    -- Count pointed trees `(t, a)` with `t ∈ treesOfNumNodesEq n`, `a ∈ (inorderAddrs t)`,
    -- `1 ≤ a.length ≤ D`, `θ ≤ |addrImbalance a|`
    let P_all (d : ℕ) : Finset (BinaryTree Unit × List Bool) :=
      (BinaryTree.treesOfNumNodesEq n).biUnion fun t ↦
        ((inorderAddrs t).toFinset.filter fun a ↦ a.length = d).image fun a ↦ (t, a)
    let P_bad (d : ℕ) : Finset (BinaryTree Unit × List Bool) :=
      (P_all d).filter fun p ↦ θ ≤ |(addrImbalance p.snd : ℝ)|
    -- For each `d ≥ 1`, double counting over masks `m : Fin d → Bool` gives Hoeffding bound
    have hlayer : ∀ d : ℕ, 1 ≤ d → d ≤ D →
        ((P_bad d).card : ℝ) ≤
          ((P_all d).card : ℝ) *
            (2 * Real.exp (-(ε ^ 2) * Real.sqrt (2 * (n : ℝ) + 1) / (2 * M))) := fun d hd hdD ↦ by
      -- Count pairs `((t, a), m)` with `(t, a) ∈ P_all d`, `m : Fin d → Bool`,
      -- `(flipAlong t a m, xorList a m) ∈ P_bad d` in two ways!
      let toList (m : Fin d → Bool) : List Bool := List.ofFn m
      have hlen_m (m : Fin d → Bool) : (toList m).length = d := List.length_ofFn
      have hbij_m : ∀ m : Fin d → Bool,
          ((P_all d).filter fun p ↦
              θ ≤ |(addrImbalance (xorList p.snd (toList m)) : ℝ)|).card =
            (P_bad d).card := fun m ↦ by
        refine Finset.card_bij
          (fun p _ ↦ (flipAlong p.fst p.snd (toList m),
            xorList p.snd (toList m))) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp_all, himb⟩ := Finset.mem_filter.mp hp
          obtain ⟨t, ht_mem, hp_im⟩ := Finset.mem_biUnion.mp hp_all
          obtain ⟨a, ha_f, hp_eq⟩ := Finset.mem_image.mp hp_im
          obtain ⟨ha_in, ha_len⟩ := Finset.mem_filter.mp ha_f
          have ha_mem : a ∈ (inorderAddrs t) := List.mem_toFinset.mp ha_in
          have hp_eq' : p = (t, a) := hp_eq.symm
          subst hp_eq'
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ?_, himb⟩
          refine ⟨flipAlong t a (toList m), ?_, Finset.mem_image.mpr ?_⟩
          · rw [BinaryTree.mem_treesOfNumNodesEq, numNodes_flipAlong]
            exact BinaryTree.mem_treesOfNumNodesEq.mp ht_mem
          · refine ⟨xorList a (toList m), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
            · exact List.mem_toFinset.mpr
                (xorList_mem_inorderAddrs_flipAlong t a (toList m) ha_mem
                  (ha_len.trans (hlen_m m).symm))
            · rw [length_xorList, ha_len, hlen_m m, min_self]
        · intro p₁ hp₁ p₂ hp₂ heq
          have hlen₁ : p₁.snd.length = (toList m).length := by
            obtain ⟨_, _, hp_im⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp₁).left
            obtain ⟨_, ha_f, hp_eq⟩ := Finset.mem_image.mp hp_im
            have := (Finset.mem_filter.mp ha_f).right
            rw [← hp_eq]; exact this.trans (hlen_m m).symm
          have hlen₂ : p₂.snd.length = (toList m).length := by
            obtain ⟨_, _, hp_im⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp₂).left
            obtain ⟨_, ha_f, hp_eq⟩ := Finset.mem_image.mp hp_im
            have := (Finset.mem_filter.mp ha_f).right
            rw [← hp_eq]; exact this.trans (hlen_m m).symm
          have hf1 : flipAlong p₁.fst p₁.snd (toList m) =
              flipAlong p₂.fst p₂.snd (toList m) := congrArg Prod.fst heq
          have hf2 : xorList p₁.snd (toList m) =
              xorList p₂.snd (toList m) := congrArg Prod.snd heq
          have ha_eq : p₁.snd = p₂.snd := by
            have := congrArg (fun x ↦ xorList x (toList m)) hf2
            rwa [xorList_self_right _ _ hlen₁,
              xorList_self_right _ _ hlen₂] at this
          have ht_eq : p₁.fst = p₂.fst := by
            have h1 := flipAlong_involutive p₁.fst p₁.snd (toList m) hlen₁
            have h2 := flipAlong_involutive p₂.fst p₂.snd (toList m) hlen₂
            rw [← h1, ← h2, hf1, hf2]
          exact Prod.ext ht_eq ha_eq
        · intro q hq
          obtain ⟨hq_all, himb⟩ := Finset.mem_filter.mp hq
          obtain ⟨t, ht_mem, hq_im⟩ := Finset.mem_biUnion.mp hq_all
          obtain ⟨a, ha_f, hq_eq⟩ := Finset.mem_image.mp hq_im
          obtain ⟨ha_in, ha_len⟩ := Finset.mem_filter.mp ha_f
          have ha_mem : a ∈ (inorderAddrs t) := List.mem_toFinset.mp ha_in
          have hq_eq' : q = (t, a) := hq_eq.symm
          subst hq_eq'
          let p := (flipAlong t a (toList m), xorList a (toList m))
          have hlen_a : a.length = (toList m).length := ha_len.trans (hlen_m m).symm
          refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ?_, ?_⟩, ?_⟩
          · refine ⟨flipAlong t a (toList m), ?_, Finset.mem_image.mpr ?_⟩
            · rw [BinaryTree.mem_treesOfNumNodesEq, numNodes_flipAlong]
              exact BinaryTree.mem_treesOfNumNodesEq.mp ht_mem
            · refine ⟨xorList a (toList m), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
              · exact List.mem_toFinset.mpr
                  (xorList_mem_inorderAddrs_flipAlong t a (toList m) ha_mem hlen_a)
              · rw [length_xorList, ha_len, hlen_m m, min_self]
          · simpa only [p, xorList_self_right a (toList m) hlen_a] using himb
          · exact Prod.ext (flipAlong_involutive t a (toList m) hlen_a)
              (xorList_self_right a (toList m) hlen_a)
      -- Double count `2^d * |P_bad d|` over pointed trees and masks
      have hdouble : (2 : ℕ) ^ d * (P_bad d).card =
          ∑ p ∈ P_all d, (Finset.univ.filter fun m : Fin d → Bool ↦
            θ ≤ |(addrImbalance (xorList p.snd (toList m)) : ℝ)|).card := by
        have h1 : (2 : ℕ) ^ d * (P_bad d).card =
            ∑ m : Fin d → Bool, ((P_all d).filter fun p ↦
              θ ≤ |(addrImbalance (xorList p.snd (toList m)) : ℝ)|).card := by
          simp_rw [hbij_m, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, smul_eq_mul]
        rw [h1]
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      -- For fixed `a` of length `d`, `m ↦ addrImbalance (xorList a m)` matches a Rademacher sum
      have hfiber : ∀ p ∈ P_all d,
          ((Finset.univ.filter fun m : Fin d → Bool ↦
              θ ≤ |(addrImbalance (xorList p.snd (toList m)) : ℝ)|).card :
                ℝ) ≤
            2 * (2 : ℝ) ^ d * Real.exp (-(θ ^ 2) / (2 * (d : ℝ))) := fun p hp ↦ by
        obtain ⟨_, _, hp_im⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨a, ha_f, hp_eq⟩ := Finset.mem_image.mp hp_im
        have ha_len : a.length = d := (Finset.mem_filter.mp ha_f).right
        rw [← hp_eq]
        dsimp only
        have hcard_eq : (Finset.univ.filter fun m : Fin d → Bool ↦
            θ ≤ |(addrImbalance (xorList a (toList m)) : ℝ)|).card =
            (Finset.univ.filter fun b : Fin d → Bool ↦
              θ ≤ |(∑ i : Fin d, (binaryStep (b i) : ℝ))|).card := by
          let aVec : Fin d → Bool := fun i ↦ a.get ⟨i.val, by rw [ha_len]; exact i.isLt⟩
          have hsum_imb : ∀ b : Fin d → Bool,
              (addrImbalance (List.ofFn fun i : Fin d ↦ !(b i)) : ℝ) =
                ∑ i : Fin d, (binaryStep (b i) : ℝ) := fun b ↦ by
            have hgen : ∀ (k : ℕ) (f : Fin k → Bool),
                (addrImbalance (List.ofFn fun i : Fin k ↦ !(f i)) : ℝ) =
                  ∑ i : Fin k, (binaryStep (f i) : ℝ) := by
              intro k
              induction k with
              | zero => intro f; simp [addrImbalance]
              | succ k ih =>
                intro f
                rw [List.ofFn_succ, Fin.sum_univ_succ]
                cases hf0 : f 0
                · simp [addrImbalance, ih (fun i ↦ f i.succ), binaryStep_false]; ring
                · simp [addrImbalance, ih (fun i ↦ f i.succ), binaryStep_true]; ring
            exact hgen d b
          have hxor_eq : ∀ m : Fin d → Bool,
              xorList a (toList m) =
                List.ofFn fun i : Fin d ↦ xor (aVec i) (m i) := fun m ↦ by
            refine List.ext_get ?_ fun i hi₁ hi₂ ↦ ?_
            · simp [length_xorList, ha_len, hlen_m m]
            · have hi_lt : i < d := by simpa [List.length_ofFn] using hi₂
              have hget_xor : ∀ (xs ys : List Bool) (j : ℕ)
                  (hj : j < (xorList xs ys).length),
                  (xorList xs ys).get ⟨j, hj⟩ =
                    xor (xs.get ⟨j, by rw [length_xorList] at hj; omega⟩)
                      (ys.get ⟨j, by rw [length_xorList] at hj; omega⟩) := by
                intro xs
                induction xs with
                | nil => intro ys j hj; simp [xorList] at hj
                | cons x xs ihx =>
                  intro ys
                  cases ys with
                  | nil => intro j hj; simp [xorList] at hj
                  | cons y ys =>
                    intro j hj
                    cases j with
                    | zero => rfl
                    | succ j => exact ihx ys j _
              rw [hget_xor a (toList m) i hi₁]
              simp [toList, aVec]
          refine Finset.card_bij (fun m _ i ↦ !(xor (aVec i) (m i))) ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            rw [← hsum_imb]
            simpa only [Bool.not_not, ← hxor_eq m] using hm
          · intro m₁ _ m₂ _ h
            funext i
            have hi := congrFun h i
            cases ha : aVec i <;> cases h1 : m₁ i <;> cases h2 : m₂ i <;> simp_all
          · intro b hb
            refine ⟨fun i ↦ xor (aVec i) (!(b i)), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              rw [hxor_eq]
              have heq : (fun i : Fin d ↦ xor (aVec i) (xor (aVec i) (!(b i)))) =
                  fun i : Fin d ↦ !(b i) := by
                funext i; cases ha : aVec i <;> cases hb' : b i <;> simp
              rw [heq, hsum_imb]
              exact hb
            · funext i; dsimp only; cases ha : aVec i <;> cases hb' : b i <;> simp
        rw [hcard_eq]
        exact card_rademacher_abs_sum_ge_le hd hθ_pos.le
      have hdouble_r : (2 : ℝ) ^ d * ((P_bad d).card : ℝ) ≤
          ((P_all d).card : ℝ) * (2 * (2 : ℝ) ^ d * Real.exp (-(θ ^ 2) / (2 * (d : ℝ)))) := by
        have hd_r : (2 : ℝ) ^ d * ((P_bad d).card : ℝ) =
            ∑ p ∈ P_all d, ((Finset.univ.filter fun m : Fin d → Bool ↦
              θ ≤ |(addrImbalance (xorList p.snd (toList m)) : ℝ)|).card :
                ℝ) := by
          exact_mod_cast hdouble
        rw [hd_r]
        exact (Finset.sum_le_sum hfiber).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hexp_d : Real.exp (-(θ ^ 2) / (2 * (d : ℝ))) ≤
          Real.exp (-(ε ^ 2) * Real.sqrt (2 * (n : ℝ) + 1) / (2 * M)) := by
        refine Real.exp_le_exp.mpr ?_
        have hd_le : (d : ℝ) ≤ M * Real.sqrt (2 * (n : ℝ) + 1) :=
          (Nat.cast_le.mpr hdD).trans (Nat.floor_le (by positivity))
        have hθ2 : θ ^ 2 = ε ^ 2 * (2 * (n : ℝ) + 1) := by
          dsimp only [θ]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hθ2]
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsqrt2 : Real.sqrt (2 * (n : ℝ) + 1) ^ 2 = 2 * (n : ℝ) + 1 :=
          Real.sq_sqrt (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hd_le (show 0 ≤ ε ^ 2 * Real.sqrt (2 * (n : ℝ) + 1)
          by positivity)]
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hdiv : ((P_bad d).card : ℝ) ≤
          ((P_all d).card : ℝ) * (2 * Real.exp (-(θ ^ 2) / (2 * (d : ℝ)))) := by
        nlinarith
      exact hdiv.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_d zero_le_two)
        (Nat.cast_nonneg _))
    -- Every `t ∈ shortBad` yields at least one pointed tree `(t, a)` in `⋃_{1 ≤ d ≤ D} P_bad d`
    have hshort_le_sum : (shortBad.card : ℕ) ≤ ∑ d ∈ Finset.Icc 1 D, (P_bad d).card := by
      have hwitness : ∀ t ∈ shortBad,
          ∃ d ∈ Finset.Icc 1 D, ∃ a ∈ (inorderAddrs t),
            a.length = d ∧ θ ≤ |(addrImbalance a : ℝ)| := fun t ht ↦ by
        obtain ⟨_, hH, himb⟩ := Finset.mem_filter.mp ht
        have himb_pos : 0 < (maxDepthImbalance t) := by
          by_contra h0
          have heq0 : (maxDepthImbalance t) = 0 := by omega
          rw [heq0] at himb; simp at himb; linarith
        obtain ⟨p, hp_mem, hp_eq⟩ :=
          exists_mem_inorderDepthPairs_eq_maxDepthImbalance t himb_pos
        have hpair_mem : (p.fst + p.snd.fst, (p.fst : ℤ) - (p.snd.fst : ℤ)) ∈
            (inorderAddrs t).map (fun a ↦ (a.length, addrImbalance a)) := by
          rw [map_addr_eq_inorderDepthPairs]
          exact List.mem_map.mpr ⟨p, hp_mem, rfl⟩
        obtain ⟨a, ha_mem, ha_eq⟩ := List.mem_map.mp hpair_mem
        have halen : a.length = p.fst + p.snd.fst := congrArg Prod.fst ha_eq
        have haimb : addrImbalance a = (p.fst : ℤ) - (p.snd.fst : ℤ) :=
          congrArg Prod.snd ha_eq
        have haimb_ge : θ ≤ |(addrImbalance a : ℝ)| := by
          rw [haimb, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hp_eq]
          exact himb
        have hlen_le_H : a.length ≤ (maxInorderHeight t) := by
          rw [halen]
          have hh_mem : p.fst + p.snd.fst ∈ t.inorderHeights := by
            rw [← map_sum_inorderDepthPairs]
            exact List.mem_map.mpr ⟨p, hp_mem, rfl⟩
          exact le_maxInorderHeight_of_mem hh_mem
        have hlen_le_D : a.length ≤ D :=
          Nat.le_floor ((Nat.cast_le.mpr hlen_le_H).trans hH)
        have hlen_pos : 1 ≤ a.length := by
          rcases Nat.eq_zero_or_pos a.length with h0 | hpos
          · have ha0 : a = [] := List.eq_nil_of_length_eq_zero h0
            rw [ha0, addrImbalance] at haimb_ge
            simp at haimb_ge; linarith
          · exact hpos
        exact ⟨a.length, Finset.mem_Icc.mpr ⟨hlen_pos, hlen_le_D⟩, a, ha_mem, rfl, haimb_ge⟩
      choose d_of hd_mem a_of ha_mem ha_len ha_imb using hwitness
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card_of_injOn
          (fun t ↦ if ht : t ∈ shortBad then (t, a_of t ht) else (.nil, [])) ?_ ?_
        · intro t ht
          have ht' : t ∈ shortBad := Finset.mem_coe.mp ht
          simp only [ht', ↓reduceDIte, Finset.mem_coe, Finset.mem_biUnion]
          refine ⟨d_of t ht', hd_mem t ht', Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ?_,
            ha_imb t ht'⟩⟩
          exact ⟨t, (Finset.mem_filter.mp ht').left, Finset.mem_image.mpr
            ⟨a_of t ht', Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (ha_mem t ht'),
              ha_len t ht'⟩, rfl⟩⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          have h₁ : t₁ ∈ shortBad := Finset.mem_coe.mp ht₁
          have h₂ : t₂ ∈ shortBad := Finset.mem_coe.mp ht₂
          simp only [h₁, h₂, ↓reduceDIte] at heq
          exact congrArg Prod.fst heq
      · intro d₁ _ d₂ _ hne
        change Disjoint (P_bad d₁) (P_bad d₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        have hlen₁ : p.snd.length = d₁ := by
          obtain ⟨_, _, him⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp₁).left
          obtain ⟨_, hf, heq⟩ := Finset.mem_image.mp him
          rw [← heq]; exact (Finset.mem_filter.mp hf).right
        have hlen₂ : p.snd.length = d₂ := by
          obtain ⟨_, _, him⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp₂).left
          obtain ⟨_, hf, heq⟩ := Finset.mem_image.mp him
          rw [← heq]; exact (Finset.mem_filter.mp hf).right
        exact hne (hlen₁.symm.trans hlen₂)
    -- Total number of pointed trees `∑_{d ∈ Icc 1 D} |P_all d| ≤ (2 * n + 1) * catalan n`
    have hsum_all : ∑ d ∈ Finset.Icc 1 D, (P_all d).card ≤ (2 * n + 1) * catalan n := by
      have hdisj : (Finset.Icc 1 D : Set ℕ).PairwiseDisjoint P_all := by
        intro d₁ _ d₂ _ hne
        change Disjoint (P_all d₁) (P_all d₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        have hlen₁ : p.snd.length = d₁ := by
          obtain ⟨_, _, him⟩ := Finset.mem_biUnion.mp hp₁
          obtain ⟨_, hf, heq⟩ := Finset.mem_image.mp him
          rw [← heq]; exact (Finset.mem_filter.mp hf).right
        have hlen₂ : p.snd.length = d₂ := by
          obtain ⟨_, _, him⟩ := Finset.mem_biUnion.mp hp₂
          obtain ⟨_, hf, heq⟩ := Finset.mem_image.mp him
          rw [← heq]; exact (Finset.mem_filter.mp hf).right
        exact hne (hlen₁.symm.trans hlen₂)
      rw [← Finset.card_biUnion hdisj]
      let allPts : Finset (BinaryTree Unit × List Bool) :=
        (BinaryTree.treesOfNumNodesEq n).biUnion fun t ↦
          (inorderAddrs t).toFinset.image fun a ↦ (t, a)
      have hsub_all : (Finset.Icc 1 D).biUnion P_all ⊆ allPts := by
        intro p hp
        obtain ⟨d, _, hp_d⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨t, ht, hp_im⟩ := Finset.mem_biUnion.mp hp_d
        obtain ⟨a, ha_f, rfl⟩ := Finset.mem_image.mp hp_im
        exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr
          ⟨a, (Finset.mem_filter.mp ha_f).left, rfl⟩⟩
      have hcard_all : allPts.card ≤ (2 * n + 1) * catalan n := by
        calc allPts.card
            ≤ ∑ t ∈ BinaryTree.treesOfNumNodesEq n,
                ((inorderAddrs t).toFinset.image fun a ↦ (t, a)).card := Finset.card_biUnion_le
          _ ≤ ∑ t ∈ BinaryTree.treesOfNumNodesEq n, (2 * n + 1) := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              calc ((inorderAddrs t).toFinset.image fun a ↦ (t, a)).card
                  ≤ (inorderAddrs t).toFinset.card := Finset.card_image_le
                _ = (inorderAddrs t).length :=
                    List.toFinset_card_of_nodup (nodup_inorderAddrs t)
                _ = 2 * n + 1 := by
                    rw [length_inorderAddrs, BinaryTree.mem_treesOfNumNodesEq.mp ht]
          _ = (2 * n + 1) * catalan n := by
              rw [Finset.sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, smul_eq_mul,
                mul_comm]
      exact (Finset.card_le_card hsub_all).trans hcard_all
    have hshort_r : (shortBad.card : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 D, ((P_bad d).card : ℝ) := by exact_mod_cast hshort_le_sum
    have hsum_all_r : ∑ d ∈ Finset.Icc 1 D, ((P_all d).card : ℝ) ≤
        (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by exact_mod_cast hsum_all
    calc (catalan n : ℝ)⁻¹ * (shortBad.card : ℝ)
        ≤ (catalan n : ℝ)⁻¹ * ∑ d ∈ Finset.Icc 1 D, ((P_bad d).card : ℝ) :=
          mul_le_mul_of_nonneg_left hshort_r (inv_nonneg.mpr hcat_pos.le)
      _ ≤ (catalan n : ℝ)⁻¹ * ∑ d ∈ Finset.Icc 1 D,
            ((P_all d).card : ℝ) *
              (2 * Real.exp (-(ε ^ 2) * Real.sqrt (2 * (n : ℝ) + 1) / (2 * M))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd ↦
            hlayer d (Finset.mem_Icc.mp hd).left (Finset.mem_Icc.mp hd).right)
            (inv_nonneg.mpr hcat_pos.le)
      _ = (catalan n : ℝ)⁻¹ *
            ((∑ d ∈ Finset.Icc 1 D, ((P_all d).card : ℝ)) *
              (2 * Real.exp (-(ε ^ 2) * Real.sqrt (2 * (n : ℝ) + 1) / (2 * M)))) := by
          rw [← Finset.sum_mul]
      _ ≤ (catalan n : ℝ)⁻¹ *
            (((2 * (n : ℝ) + 1) * (catalan n : ℝ)) *
              (2 * Real.exp (-(ε ^ 2) * Real.sqrt (2 * (n : ℝ) + 1) / (2 * M)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_all_r (by positivity))
            (inv_nonneg.mpr hcat_pos.le)
      _ = 2 * (2 * (n : ℝ) + 1) *
            Real.exp (-(ε ^ 2) * Real.sqrt (2 * (n : ℝ) + 1) / (2 * M)) := by
          field_simp [hcat_pos.ne']
  have hbad_le : (bad.card : ℝ) ≤ (tall.card : ℝ) + (shortBad.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le tall shortBad)
  have hhoeff_n : 2 * (2 * (n : ℝ) + 1) *
      Real.exp (-(ε ^ 2) * Real.sqrt (2 * (n : ℝ) + 1) / (2 * M)) < δ / 2 := by
    have h := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    exact h
  have hcomb : (catalan n : ℝ)⁻¹ * (bad.card : ℝ) ≤
      (catalan n : ℝ)⁻¹ * (tall.card : ℝ) + (catalan n : ℝ)⁻¹ * (shortBad.card : ℝ) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hbad_le (inv_nonneg.mpr hcat_pos.le)
  linarith

end PaperLib.BrownianExcursion
