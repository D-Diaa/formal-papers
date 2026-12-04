module

public import PaperLib.Optimization.Convex.FairAggregation.Owa

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Envy and the Gini Index

Reusable optimization infrastructure for pairwise envy between agent utilities, total pairwise envy,
and the normalized Gini inequality index, together with the sorted-difference identity, exact
connection to the Gini-weighted OWA operator, sharp upper bound, zero-characterization,
permutation symmetry, and positive scale invariance.

## Main definitions

- `PaperLib.Optimization.pairwiseEnvy`: pairwise envy `max 0 (w₂ - w₁)` between two utilities.
- `PaperLib.Optimization.totalEnvy`: sum of all pairwise envies across `Fin p × Fin p`.
- `PaperLib.Optimization.giniIndex`: normalized Gini inequality index.

## Main results

- **Pairwise and total envy**: `PaperLib.Optimization.pairwiseEnvy_nonneg`,
  `PaperLib.Optimization.pairwiseEnvy_self`, `PaperLib.Optimization.pairwiseEnvy_eq_zero_iff`,
  `PaperLib.Optimization.totalEnvy_comp_perm`, `PaperLib.Optimization.totalEnvy_smul`,
  `PaperLib.Optimization.totalEnvy_eq_zero_iff`, `PaperLib.Optimization.two_mul_totalEnvy`,
  `PaperLib.Optimization.totalEnvy_eq_sum_sortedVec`,
  `PaperLib.Optimization.totalEnvy_eq_sub_giniOwa`.
- **Gini index**: `PaperLib.Optimization.giniIndex_eq_one_sub_giniOwa`,
  `PaperLib.Optimization.giniIndex_nonneg`,
  `PaperLib.Optimization.giniIndex_le_sub_one_div`,
  `PaperLib.Optimization.giniIndex_lt_one`, `PaperLib.Optimization.giniIndex_single`,
  `PaperLib.Optimization.giniIndex_eq_zero_iff`,
  `PaperLib.Optimization.giniIndex_comp_perm`, `PaperLib.Optimization.giniIndex_smul`,
  `PaperLib.Optimization.giniIndex_const`.

## References

- John A. Weymark, *Generalized Gini inequality indices*, Mathematical Social Sciences 1 (1981),
  409–430, doi:10.1016/0165-4896(81)90018-4.
- Włodzimierz Ogryczak, Hanan Luss, Michał Pióro, Dritan Nace, Artur Tomaszewski,
  *Fair Optimization and Networks: A Survey*, Journal of Applied Mathematics (2014), 612018.
-/

public section

namespace PaperLib.Optimization

/-! ### Pairwise envy -/

section PairwiseEnvy

/-- The pairwise envy `max 0 (w₂ - w₁)` of an agent with utility `w₁` toward an agent with
utility `w₂`. -/
noncomputable def pairwiseEnvy (w₁ w₂ : ℝ) : ℝ :=
  max 0 (w₂ - w₁)

/-- Definitional equality for `PaperLib.Optimization.pairwiseEnvy`. -/
lemma pairwiseEnvy_def (w₁ w₂ : ℝ) :
    pairwiseEnvy w₁ w₂ = max 0 (w₂ - w₁) := by
  rw [pairwiseEnvy]

/-- Pairwise envy is always nonnegative. -/
theorem pairwiseEnvy_nonneg (w₁ w₂ : ℝ) : 0 ≤ pairwiseEnvy w₁ w₂ := by
  rw [pairwiseEnvy_def]
  exact le_max_left 0 (w₂ - w₁)

/-- Self-envy is zero. -/
@[simp, grind =] theorem pairwiseEnvy_self (w : ℝ) : pairwiseEnvy w w = 0 := by
  simp [pairwiseEnvy_def]

/-- Pairwise envy vanishes if and only if `w₂ ≤ w₁`. -/
theorem pairwiseEnvy_eq_zero_iff (w₁ w₂ : ℝ) : pairwiseEnvy w₁ w₂ = 0 ↔ w₂ ≤ w₁ := by
  rw [pairwiseEnvy_def, max_eq_left_iff, sub_nonpos]

/-- When `w₁ ≤ w₂`, pairwise envy equals `w₂ - w₁`. -/
theorem pairwiseEnvy_of_le {w₁ w₂ : ℝ} (h : w₁ ≤ w₂) :
    pairwiseEnvy w₁ w₂ = w₂ - w₁ := by
  rw [pairwiseEnvy_def, max_eq_right (sub_nonneg.mpr h)]

/-- When `w₂ ≤ w₁`, pairwise envy equals `0`. -/
theorem pairwiseEnvy_of_ge {w₁ w₂ : ℝ} (h : w₂ ≤ w₁) :
    pairwiseEnvy w₁ w₂ = 0 :=
  (pairwiseEnvy_eq_zero_iff w₁ w₂).mpr h

/-- Symmetrized pairwise envy equals the absolute difference `|w₂ - w₁|`. -/
theorem pairwiseEnvy_add_symm (w₁ w₂ : ℝ) :
    pairwiseEnvy w₁ w₂ + pairwiseEnvy w₂ w₁ = |w₂ - w₁| := by
  rcases le_total w₁ w₂ with h | h
  · rw [pairwiseEnvy_of_le h, pairwiseEnvy_of_ge h, abs_of_nonneg (sub_nonneg.mpr h), add_zero]
  · rw [pairwiseEnvy_of_ge h, pairwiseEnvy_of_le h, abs_of_nonpos (sub_nonpos.mpr h), zero_add]
    ring

/-- Positive homogeneity of pairwise envy under nonnegative scaling. -/
theorem pairwiseEnvy_smul {t : ℝ} (ht : 0 ≤ t) (w₁ w₂ : ℝ) :
    pairwiseEnvy (t * w₁) (t * w₂) = t * pairwiseEnvy w₁ w₂ := by
  rcases le_total w₁ w₂ with h | h
  · rw [pairwiseEnvy_of_le (mul_le_mul_of_nonneg_left h ht), pairwiseEnvy_of_le h]
    ring
  · rw [pairwiseEnvy_of_ge (mul_le_mul_of_nonneg_left h ht), pairwiseEnvy_of_ge h, mul_zero]

end PairwiseEnvy

/-! ### Total pairwise envy -/

section TotalEnvy

/-- The total pairwise envy `∑ j, ∑ k, pairwiseEnvy (W j) (W k)` of a utility vector
`W : Fin p → ℝ`. -/
noncomputable def totalEnvy {p : ℕ} (W : Fin p → ℝ) : ℝ :=
  ∑ j, ∑ k, pairwiseEnvy (W j) (W k)

/-- Definitional equality for `PaperLib.Optimization.totalEnvy`. -/
lemma totalEnvy_def {p : ℕ} (W : Fin p → ℝ) :
    totalEnvy W = ∑ j, ∑ k, pairwiseEnvy (W j) (W k) := by
  rw [totalEnvy]

/-- Total pairwise envy is always nonnegative. -/
theorem totalEnvy_nonneg {p : ℕ} (W : Fin p → ℝ) : 0 ≤ totalEnvy W := by
  rw [totalEnvy_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pairwiseEnvy_nonneg _ _

/-- Permutation symmetry: permuting coordinates of `W` preserves `totalEnvy W`. -/
@[simp, grind =] theorem totalEnvy_comp_perm {p : ℕ} (W : Fin p → ℝ)
    (σ : Equiv.Perm (Fin p)) :
    totalEnvy (W ∘ σ) = totalEnvy W := by
  rw [totalEnvy_def, totalEnvy_def]
  simp only [Function.comp_apply]
  calc
    ∑ j : Fin p, ∑ k : Fin p, pairwiseEnvy (W (σ j)) (W (σ k))
      = ∑ j : Fin p, ∑ k : Fin p, pairwiseEnvy (W (σ j)) (W k) :=
        Finset.sum_congr rfl fun j _ ↦ Equiv.sum_comp σ (fun k ↦ pairwiseEnvy (W (σ j)) (W k))
    _ = ∑ j : Fin p, ∑ k : Fin p, pairwiseEnvy (W j) (W k) :=
        Equiv.sum_comp σ (fun j ↦ ∑ k : Fin p, pairwiseEnvy (W j) (W k))

/-- Positive homogeneity of `totalEnvy` under nonnegative scalar multiplication. -/
theorem totalEnvy_smul {p : ℕ} {t : ℝ} (ht : 0 ≤ t) (W : Fin p → ℝ) :
    totalEnvy (t • W) = t * totalEnvy W := by
  simp only [totalEnvy_def, Pi.smul_apply, smul_eq_mul, pairwiseEnvy_smul ht, ← Finset.mul_sum]

/-- Constant vectors have zero total pairwise envy. -/
@[simp] theorem totalEnvy_const {p : ℕ} (c : ℝ) :
    totalEnvy (fun _ : Fin p ↦ c) = 0 := by
  simp [totalEnvy_def]

/-- Total pairwise envy vanishes if and only if all coordinates of `W` are equal. -/
theorem totalEnvy_eq_zero_iff {p : ℕ} (W : Fin p → ℝ) :
    totalEnvy W = 0 ↔ ∀ j k, W j = W k := by
  constructor
  · intro h j k
    rw [totalEnvy_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ pairwiseEnvy_nonneg _ _)] at h
    have hj := h j (Finset.mem_univ j)
    have hk := h k (Finset.mem_univ k)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ pairwiseEnvy_nonneg _ _)] at hj hk
    have hjk : W k ≤ W j := (pairwiseEnvy_eq_zero_iff _ _).mp (hj k (Finset.mem_univ k))
    have hkj : W j ≤ W k := (pairwiseEnvy_eq_zero_iff _ _).mp (hk j (Finset.mem_univ j))
    exact le_antisymm hkj hjk
  · intro h
    rw [totalEnvy_def]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    rw [h j k, pairwiseEnvy_self]

/-- Twice the total pairwise envy equals the double sum of pairwise absolute differences. -/
theorem two_mul_totalEnvy {p : ℕ} (W : Fin p → ℝ) :
    2 * totalEnvy W = ∑ j, ∑ k, |W k - W j| := by
  rw [totalEnvy_def, two_mul]
  nth_rw 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact pairwiseEnvy_add_symm (W j) (W k)

private lemma card_filter_lt_fin_self {p : ℕ} (r : Fin p) :
    (Finset.univ.filter fun j : Fin p ↦ j < r).card = (r : ℕ) := by
  have hbij :
      (Finset.univ.filter fun j : Fin p ↦ j < r).card = (Finset.range (r : ℕ)).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro n hn
      have hnr : n < (r : ℕ) := Finset.mem_range.mp hn
      refine ⟨⟨n, hnr.trans r.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hnr
  rw [hbij, Finset.card_range]

private lemma card_filter_gt_fin_self {p : ℕ} (r : Fin p) :
    ((Finset.univ.filter fun k : Fin p ↦ r < k).card : ℝ) = (p : ℝ) - 1 - (r : ℝ) := by
  have hle : (Finset.univ.filter fun k : Fin p ↦ k ≤ r).card = (r : ℕ) + 1 := by
    have hbij :
        (Finset.univ.filter fun k : Fin p ↦ k ≤ r).card =
          (Finset.range ((r : ℕ) + 1)).card := by
      refine Finset.card_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      · intro k₁ _ k₂ _ heq
        exact Fin.ext heq
      · intro n hn
        have hnr : n ≤ (r : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        refine ⟨⟨n, Nat.lt_of_le_of_lt hnr r.isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hnr
    rw [hbij, Finset.card_range]
  have hpart :
      (Finset.univ.filter fun k : Fin p ↦ r < k).card +
        (Finset.univ.filter fun k : Fin p ↦ k ≤ r).card = p := by
    have hnot :
        (Finset.univ.filter fun k : Fin p ↦ r < k) =
          (Finset.univ.filter fun k : Fin p ↦ ¬ k ≤ r) := by
      ext k
      simp [not_le]
    rw [hnot, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  rw [hle] at hpart
  have hcast :
      ((Finset.univ.filter fun k : Fin p ↦ r < k).card : ℝ) + ((r : ℝ) + 1) = (p : ℝ) := by
    exact_mod_cast hpart
  linarith

private lemma totalEnvy_of_monotone {p : ℕ} {V : Fin p → ℝ} (hV : Monotone V) :
    totalEnvy V = ∑ j : Fin p, (2 * (j : ℝ) + 1 - (p : ℝ)) * V j := by
  rw [totalEnvy_def]
  have hpair :
      ∀ j k : Fin p,
        pairwiseEnvy (V j) (V k) =
          (if j < k then V k else 0) - (if j < k then V j else 0) := by
    intro j k
    by_cases hjk : j < k
    · simp [hjk, pairwiseEnvy_of_le (hV hjk.le)]
    · have hkj : k ≤ j := not_lt.mp hjk
      simp [hjk, pairwiseEnvy_of_ge (hV hkj)]
  simp_rw [hpair, Finset.sum_sub_distrib]
  have hpos :
      ∑ j : Fin p, ∑ k : Fin p, (if j < k then V k else 0) =
        ∑ k : Fin p, (k : ℝ) * V k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_lt_fin_self]
  have hneg :
      ∑ j : Fin p, ∑ k : Fin p, (if j < k then V j else 0) =
        ∑ j : Fin p, ((p : ℝ) - 1 - (j : ℝ)) * V j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_gt_fin_self]
  rw [hpos, hneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Sorted-difference identity: `totalEnvy W` equals the linear combination of order statistics
`∑ j, (2 * j + 1 - p) * sortedVec W j`. -/
theorem totalEnvy_eq_sum_sortedVec {p : ℕ} (W : Fin p → ℝ) :
    totalEnvy W = ∑ j : Fin p, (2 * (j : ℝ) + 1 - (p : ℝ)) * sortedVec W j := by
  have hsort : totalEnvy (sortedVec W) = totalEnvy W := by
    rw [sortedVec_def]
    exact totalEnvy_comp_perm W (Tuple.sort W)
  rw [← hsort]
  exact totalEnvy_of_monotone (monotone_sortedVec W)

/-- Gini-OWA identity: `totalEnvy W = p * ∑ j, W j - p ^ 2 * owaOp (giniOwaWeights p) W`. -/
theorem totalEnvy_eq_sub_giniOwa {p : ℕ} (W : Fin p → ℝ) :
    totalEnvy W =
      (p : ℝ) * (∑ j, W j) - (p : ℝ) ^ 2 * owaOp (giniOwaWeights p) W := by
  by_cases hp : p = 0
  · subst hp
    simp [totalEnvy_def]
  · have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    rw [totalEnvy_eq_sum_sortedVec W, ← sum_sortedVec W, owaOp_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [giniOwaWeights_apply]
    field_simp
    ring

end TotalEnvy

/-! ### Gini index -/

section GiniIndex

/-- The normalized Gini index `totalEnvy W / (p * ∑ j, W j)` of a utility vector
`W : Fin p → ℝ`. -/
noncomputable def giniIndex {p : ℕ} (W : Fin p → ℝ) : ℝ :=
  totalEnvy W / ((p : ℝ) * ∑ j, W j)

/-- Definitional equality for `PaperLib.Optimization.giniIndex`. -/
lemma giniIndex_def {p : ℕ} (W : Fin p → ℝ) :
    giniIndex W = totalEnvy W / ((p : ℝ) * ∑ j, W j) := by
  rw [giniIndex]

/-- Gini-OWA representation of the Gini index when `1 ≤ p` and `0 < ∑ j, W j`. -/
theorem giniIndex_eq_one_sub_giniOwa {p : ℕ} (hp : 1 ≤ p) {W : Fin p → ℝ}
    (hsum : 0 < ∑ j, W j) :
    giniIndex W = 1 - (p : ℝ) * owaOp (giniOwaWeights p) W / ∑ j, W j := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum0 : ∑ j, W j ≠ 0 := hsum.ne'
  rw [giniIndex_def, totalEnvy_eq_sub_giniOwa]
  field_simp

/-- Nonnegativity of `giniIndex W` whenever every coordinate of `W` is nonnegative. -/
theorem giniIndex_nonneg {p : ℕ} {W : Fin p → ℝ} (hW : ∀ j, 0 ≤ W j) :
    0 ≤ giniIndex W := by
  rw [giniIndex_def]
  refine div_nonneg (totalEnvy_nonneg W) ?_
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hW j)

/-- Sharp population-size upper bound `giniIndex W ≤ (p - 1) / p` for `1 ≤ p`,
nonnegative `W`, and `0 < ∑ j, W j`. -/
theorem giniIndex_le_sub_one_div {p : ℕ} (hp : 1 ≤ p) {W : Fin p → ℝ}
    (hW : ∀ j, 0 ≤ W j) (hsum : 0 < ∑ j, W j) :
    giniIndex W ≤ ((p : ℝ) - 1) / (p : ℝ) := by
  have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hden_pos : 0 < (p : ℝ) * ∑ j, W j := by positivity
  have hnum : totalEnvy W ≤ ((p : ℝ) - 1) * ∑ j, W j := by
    rw [totalEnvy_eq_sum_sortedVec W, ← sum_sortedVec W, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_nonneg : 0 ≤ sortedVec W j := by
      rw [sortedVec_def]
      exact hW (Tuple.sort W j)
    have hj_le : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast j.isLt
    have hcoeff : 2 * (j : ℝ) + 1 - (p : ℝ) ≤ (p : ℝ) - 1 := by linarith
    exact mul_le_mul_of_nonneg_right hcoeff hj_nonneg
  rw [giniIndex_def, div_le_div_iff₀ hden_pos (by positivity)]
  calc
    totalEnvy W * (p : ℝ)
      ≤ (((p : ℝ) - 1) * ∑ j, W j) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = ((p : ℝ) - 1) * ((p : ℝ) * ∑ j, W j) := by ring

/-- Strict upper bound `giniIndex W < 1` for `1 ≤ p`, nonnegative `W`, and `0 < ∑ j, W j`. -/
theorem giniIndex_lt_one {p : ℕ} (hp : 1 ≤ p) {W : Fin p → ℝ}
    (hW : ∀ j, 0 ≤ W j) (hsum : 0 < ∑ j, W j) :
    giniIndex W < 1 := by
  have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hbound : ((p : ℝ) - 1) / (p : ℝ) < 1 := by
    rw [div_lt_one this]
    linarith
  exact (giniIndex_le_sub_one_div hp hW hsum).trans_lt hbound

/-- Sharpness of `giniIndex_le_sub_one_div`: a single-agent unit allocation attains
`((p : ℝ) - 1) / (p : ℝ)` for every `1 ≤ p`. -/
theorem giniIndex_single {p : ℕ} (hp : 1 ≤ p) :
    giniIndex (Pi.single (⟨0, hp⟩ : Fin p) (1 : ℝ)) = ((p : ℝ) - 1) / (p : ℝ) := by
  let e : Fin p := ⟨0, hp⟩
  let W : Fin p → ℝ := Pi.single e (1 : ℝ)
  have hsum : ∑ j, W j = 1 := by simp [W]
  have htotal : totalEnvy W = (p : ℝ) - 1 := by
    rw [totalEnvy_def]
    have hinner : ∀ j : Fin p, ∑ k : Fin p, pairwiseEnvy (W j) (W k) = if j = e then 0 else 1 := by
      intro j
      by_cases hj : j = e
      · subst hj
        refine Finset.sum_eq_zero fun k _ ↦ pairwiseEnvy_of_ge ?_
        by_cases hk : k = e <;> simp [W, hk]
      · rw [Finset.sum_eq_single e]
        · simp [W, hj, pairwiseEnvy_of_le]
        · intro k _ hke
          simp [W, hj, hke]
        · intro hmem
          exact absurd (Finset.mem_univ e) hmem
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun j : Fin p ↦ ¬ j = e).card = p - 1 := by
      have : (Finset.univ.filter fun j : Fin p ↦ ¬ j = e) = Finset.univ.erase e := by
        ext j
        simp [and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin]
    rw [hcard, Nat.cast_sub hp, Nat.cast_one]
  rw [giniIndex_def, htotal, hsum, mul_one]

/-- For `1 ≤ p` and `0 < ∑ j, W j`, `giniIndex W = 0` if and only if `W` is constant. -/
theorem giniIndex_eq_zero_iff {p : ℕ} (hp : 1 ≤ p) {W : Fin p → ℝ} (hsum : 0 < ∑ j, W j) :
    giniIndex W = 0 ↔ ∀ j k, W j = W k := by
  have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hden_ne : (p : ℝ) * ∑ j, W j ≠ 0 := by positivity
  rw [giniIndex_def, div_eq_zero_iff, or_iff_left hden_ne]
  exact totalEnvy_eq_zero_iff W

/-- Permutation symmetry: permuting coordinates of `W` leaves `giniIndex W` unchanged. -/
@[simp, grind =] theorem giniIndex_comp_perm {p : ℕ} (W : Fin p → ℝ)
    (σ : Equiv.Perm (Fin p)) :
    giniIndex (W ∘ σ) = giniIndex W := by
  rw [giniIndex_def, giniIndex_def, totalEnvy_comp_perm]
  simp only [Function.comp_apply, Equiv.sum_comp]

/-- Positive scale invariance: `giniIndex (t • W) = giniIndex W` for every `t > 0`. -/
theorem giniIndex_smul {p : ℕ} {t : ℝ} (ht : 0 < t) (W : Fin p → ℝ) :
    giniIndex (t • W) = giniIndex W := by
  rw [giniIndex_def, giniIndex_def, totalEnvy_smul ht.le]
  have hsum : ∑ j, (t • W) j = t * ∑ j, W j := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hsum]
  have hden : (p : ℝ) * (t * ∑ j, W j) = t * ((p : ℝ) * ∑ j, W j) := by ring
  rw [hden, mul_div_mul_left _ _ ht.ne']

/-- Constant vectors have zero Gini index. -/
@[simp] theorem giniIndex_const {p : ℕ} (c : ℝ) :
    giniIndex (fun _ : Fin p ↦ c) = 0 := by
  rw [giniIndex_def, totalEnvy_const, zero_div]

end GiniIndex

end PaperLib.Optimization
