module

public import PaperLib.NumberTheory.DiophantineApproximation.GoldenRatioExpansion.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Rényi Base-φ Expansions of Nonnegative Real Numbers

Every nonnegative real number `x ≥ 0` admits a unique greedy base-`φ` representation
`x = ∑' i : ℤ, e i * φ ^ i` with binary digits `e : ℤ → Fin 2` vanishing above some upper cutoff
`B : ℤ`, avoiding adjacent ones (`e i = 1 → e (i - 1) = 0`), and containing no infinite
alternating tail `(1, 0, 1, 0, ...)` descending from any index `j : ℤ`.

## Main declarations

* `PaperLib.Real.IsAdmissibleGoldenDigits`, `PaperLib.Real.isAdmissibleGoldenDigits_def`,
  `PaperLib.Real.isAdmissibleGoldenDigits_zero`, `PaperLib.Real.IsAdmissibleGoldenDigits.bddAbove`,
  `PaperLib.Real.IsAdmissibleGoldenDigits.eq_zero_of_succ_eq_one`,
  `PaperLib.Real.IsAdmissibleGoldenDigits.not_both_one`,
  `PaperLib.Real.IsAdmissibleGoldenDigits.shift`: admissibility predicate for bi-infinite binary
  digit sequences `ℤ → Fin 2`.
* `PaperLib.Real.goldenDigitsEval`, `PaperLib.Real.goldenDigitsEval_def`,
  `PaperLib.Real.goldenDigitsEval_zero`, `PaperLib.Real.IsRenyiGoldenExpansion`,
  `PaperLib.Real.isRenyiGoldenExpansion_def`: base-`φ` evaluation and Rényi expansion predicate.
* `PaperLib.Real.IsAdmissibleGoldenDigits.summable`,
  `PaperLib.Real.IsAdmissibleGoldenDigits.goldenDigitsEval_nonneg`,
  `PaperLib.Real.IsAdmissibleGoldenDigits.tsum_Iio_lt`: summability and strict sub-power bound.
* `PaperLib.Real.IsAdmissibleGoldenDigits.goldenDigitsEval_lt_of_gt_eq`,
  `PaperLib.Real.IsAdmissibleGoldenDigits.eq_of_goldenDigitsEval_eq`,
  `PaperLib.Real.IsAdmissibleGoldenDigits.goldenDigitsEval_injective`: order comparison and
  uniqueness.
* `PaperLib.Real.existsUnique_isRenyiGoldenExpansion`, `PaperLib.Real.renyiGoldenDigits`,
  `PaperLib.Real.renyiGoldenDigits_def`, `PaperLib.Real.renyiGoldenDigits_spec`,
  `PaperLib.Real.isAdmissibleGoldenDigits_renyiGoldenDigits`,
  `PaperLib.Real.goldenDigitsEval_renyiGoldenDigits`,
  `PaperLib.Real.renyiGoldenDigits_eq_of_isRenyiGoldenExpansion`,
  `PaperLib.Real.renyiGoldenDigits_zero`: greedy existence and canonical Rényi digits for `x ≥ 0`.
* `PaperLib.Real.renyiGoldenSupport`, `PaperLib.Real.renyiGoldenSupport_def`,
  `PaperLib.Real.mem_renyiGoldenSupport_iff`, `PaperLib.Real.renyiGoldenSupport_zero`,
  `PaperLib.Real.renyiGoldenSupport_nonadjacent`, `PaperLib.Real.renyiGoldenSupport_bddAbove`,
  `PaperLib.Real.tsum_renyiGoldenSupport`: canonical support `E(x)`.
* `PaperLib.Real.IsNonAdjacentIntSet`, `PaperLib.Real.isNonAdjacentIntSet_def`,
  `PaperLib.Real.isNonAdjacentIntSet_empty`, `PaperLib.Real.isNonAdjacentIntSet_singleton`,
  `PaperLib.Real.IsNonAdjacentIntSet.subset`, `PaperLib.Real.IsNonAdjacentIntSet.neg`,
  `PaperLib.Real.IsNonAdjacentIntSet.two_mul`,
  `PaperLib.Real.isAdmissibleGoldenDigits_indicator_of_finite`,
  `PaperLib.Real.renyiGoldenSupport_sum_finset`,
  `PaperLib.Real.renyiGoldenSupport_eq_coe_finset_iff`,
  `PaperLib.Real.finset_eq_of_sum_goldenRatio_zpow_eq`: non-adjacent integer sets and the finite
  non-adjacent support criterion.
* `PaperLib.Real.renyiGoldenSupport_sqrt_five`, `PaperLib.Real.renyiGoldenSupport_one_fifth`,
  `PaperLib.Real.infinite_renyiGoldenSupport_one_fifth`: canonical exponent sets for `√5` and
  `1 / 5`.

## References

* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003. DOI: `10.1017/cbo9780511546563`.
* M. Baake and U. Grimm, *Aperiodic Order*, Encyclopedia of Mathematics and its Applications 149,
  Cambridge University Press, 2013. DOI: `10.1017/cbo9781139025256`.
* A. Rényi, *Representations for real numbers and their ergodic properties*,
  Acta Mathematica Academiae Scientiarum Hungaricae (1957). DOI: `10.1007/bf02020331`.
* W. Parry, *On the beta-expansions of real numbers*,
  Acta Mathematica Academiae Scientiarum Hungaricae (1960). DOI: `10.1007/bf02020954`.
* C. Frougny and B. Solomyak, *Finite beta-expansions*,
  Ergodic Theory and Dynamical Systems (1992). DOI: `10.1017/s0143385700007057`.
-/

public section

open scoped Pointwise

noncomputable section

namespace PaperLib.Real

open _root_.Real

private theorem fin2_eq_zero_or_one (d : Fin 2) : d = 0 ∨ d = 1 := by
  match d with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private theorem fin2_coe_le_one (d : Fin 2) : (d : ℝ) ≤ 1 := by
  rcases fin2_eq_zero_or_one d with rfl | rfl <;> norm_num

/-! ### Admissible base-φ digit sequences -/

/-- A bi-infinite binary digit sequence `e : ℤ → Fin 2` is an *admissible base-`φ` digit sequence*
if it vanishes above some upper bound `B : ℤ`, never places `1` at two consecutive indices
(`e i = 1 → e (i - 1) = 0`), and contains no infinite alternating tail `(1, 0, 1, 0, ...)`
starting at any integer `j : ℤ`. -/
def IsAdmissibleGoldenDigits (e : ℤ → Fin 2) : Prop :=
  (∃ B : ℤ, ∀ i : ℤ, B < i → e i = 0) ∧
    (∀ i : ℤ, e i = 1 → e (i - 1) = 0) ∧
    ¬ ∃ j : ℤ, ∀ i : ℕ, e (j - 2 * (i : ℤ)) = 1 ∧ e (j - 2 * (i : ℤ) - 1) = 0

/-- Unfolding lemma for `PaperLib.Real.IsAdmissibleGoldenDigits`. -/
theorem isAdmissibleGoldenDigits_def (e : ℤ → Fin 2) :
    IsAdmissibleGoldenDigits e ↔
      (∃ B : ℤ, ∀ i : ℤ, B < i → e i = 0) ∧
        (∀ i : ℤ, e i = 1 → e (i - 1) = 0) ∧
        ¬ ∃ j : ℤ, ∀ i : ℕ, e (j - 2 * (i : ℤ)) = 1 ∧ e (j - 2 * (i : ℤ) - 1) = 0 :=
  Iff.rfl

/-- The identically zero sequence is an admissible base-`φ` digit sequence. -/
theorem isAdmissibleGoldenDigits_zero : IsAdmissibleGoldenDigits 0 := by
  refine ⟨⟨0, fun _ _ ↦ rfl⟩, fun _ h ↦ by simp at h, ?_⟩
  rintro ⟨j, hj⟩; have h0 := (hj 0).1; simp at h0

/-- Every admissible base-`φ` digit sequence vanishes above some integer `B : ℤ`. -/
theorem IsAdmissibleGoldenDigits.bddAbove {e : ℤ → Fin 2} (he : IsAdmissibleGoldenDigits e) :
    ∃ B : ℤ, ∀ i : ℤ, B < i → e i = 0 :=
  he.1

/-- Non-adjacency in forward form: if `e (i + 1) = 1`, then `e i = 0`. -/
theorem IsAdmissibleGoldenDigits.eq_zero_of_succ_eq_one {e : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) {i : ℤ} (hi : e (i + 1) = 1) : e i = 0 := by
  simpa [add_sub_cancel_right] using he.2.1 (i + 1) hi

/-- An admissible base-`φ` digit sequence cannot have `1` at both `i` and `i - 1`. -/
theorem IsAdmissibleGoldenDigits.not_both_one {e : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) (i : ℤ) : ¬ (e i = 1 ∧ e (i - 1) = 1) := by
  rintro ⟨h1, h2⟩; have h0 := he.2.1 i h1; rw [h0] at h2; cases h2

/-- Admissibility of base-`φ` digit sequences is invariant under integer index shifts. -/
theorem IsAdmissibleGoldenDigits.shift {e : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) (k : ℤ) :
    IsAdmissibleGoldenDigits (fun i ↦ e (i + k)) := by
  obtain ⟨⟨B, hB⟩, hnadj, htail⟩ := he
  refine ⟨⟨B - k, fun i hi ↦ hB (i + k) (by omega)⟩,
    fun i hi ↦ by simpa [show i + k - 1 = i - 1 + k by ring] using hnadj (i + k) hi, ?_⟩
  rintro ⟨j, hj⟩
  refine htail ⟨j + k, fun i ↦ ⟨?_, ?_⟩⟩
  · simpa [show j + k - 2 * (i : ℤ) = j - 2 * (i : ℤ) + k by ring] using (hj i).1
  · simpa [show j + k - 2 * (i : ℤ) - 1 = j - 2 * (i : ℤ) - 1 + k by ring] using (hj i).2

/-- Series evaluation `∑' i : ℤ, (e i : ℝ) * φ ^ i` of a binary digit sequence `e : ℤ → Fin 2`. -/
@[expose] noncomputable def goldenDigitsEval (e : ℤ → Fin 2) : ℝ :=
  ∑' i : ℤ, (e i : ℝ) * goldenRatio ^ i

/-- Unfolding lemma for `PaperLib.Real.goldenDigitsEval`. -/
theorem goldenDigitsEval_def (e : ℤ → Fin 2) :
    goldenDigitsEval e = ∑' i : ℤ, (e i : ℝ) * goldenRatio ^ i :=
  rfl

/-- Evaluating the zero digit sequence gives `0`. -/
@[simp]
theorem goldenDigitsEval_zero : goldenDigitsEval 0 = 0 := by simp [goldenDigitsEval]

/-- `e : ℤ → Fin 2` is a *Rényi `φ`-expansion* of `x : ℝ` if `e` is admissible and evaluates to
`x`. -/
def IsRenyiGoldenExpansion (x : ℝ) (e : ℤ → Fin 2) : Prop :=
  IsAdmissibleGoldenDigits e ∧ goldenDigitsEval e = x

/-- Unfolding lemma for `PaperLib.Real.IsRenyiGoldenExpansion`. -/
theorem isRenyiGoldenExpansion_def (x : ℝ) (e : ℤ → Fin 2) :
    IsRenyiGoldenExpansion x e ↔ IsAdmissibleGoldenDigits e ∧ goldenDigitsEval e = x :=
  Iff.rfl

/-! ### Summability and strict sub-power bound -/

private theorem summable_goldenRatio_zpow_sub_natCast (B : ℤ) :
    Summable (fun k : ℕ ↦ goldenRatio ^ (B - (k : ℤ))) := by
  have hr0 : 0 ≤ goldenRatio⁻¹ := inv_nonneg.mpr goldenRatio_pos.le
  have hr1 : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  convert (summable_geometric_of_lt_one hr0 hr1).mul_left (goldenRatio ^ B) using 1
  ext k; rw [sub_eq_add_neg, zpow_add₀ goldenRatio_ne_zero, zpow_neg, zpow_natCast, inv_pow]

/-- Every admissible base-`φ` digit sequence is summable against `(φ ^ i)_{i ∈ ℤ}`. -/
theorem IsAdmissibleGoldenDigits.summable {e : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) :
    Summable (fun i : ℤ ↦ (e i : ℝ) * goldenRatio ^ i) := by
  obtain ⟨B, hB⟩ := he.bddAbove
  let emb : ℕ → ℤ := fun k ↦ B - (k : ℤ)
  have hemb_inj : Function.Injective emb := fun a b hab ↦ by dsimp [emb] at hab; omega
  let g : ℤ → ℝ := fun i ↦ if i ≤ B then goldenRatio ^ i else 0
  have hg_comp : g ∘ emb = fun k : ℕ ↦ goldenRatio ^ (B - (k : ℤ)) := by
    ext k; have hle : B - (k : ℤ) ≤ B := by omega
    simp only [Function.comp_apply, g, emb, hle, ↓reduceIte]
  have hg_sum : Summable g := by
    refine (hemb_inj.summable_iff fun i hi ↦ ?_).mp
      (hg_comp ▸ summable_goldenRatio_zpow_sub_natCast B)
    have hnot : ¬ i ≤ B := fun hle ↦
      hi (⟨(B - i).toNat, by dsimp [emb]; omega⟩ : i ∈ Set.range emb)
    simp only [g, hnot, ↓reduceIte]
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) hg_sum
  by_cases hi : i ≤ B
  · simp only [g, hi, ↓reduceIte]
    exact mul_le_of_le_one_left (goldenRatio_zpow_pos i).le (fin2_coe_le_one (e i))
  · simp only [g, hi, ↓reduceIte, hB i (not_le.mp hi), Fin.val_zero, Nat.cast_zero, zero_mul,
      le_refl]

/-- The base-`φ` evaluation of any admissible digit sequence is nonnegative. -/
theorem IsAdmissibleGoldenDigits.goldenDigitsEval_nonneg {e : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) : 0 ≤ goldenDigitsEval e := by
  obtain ⟨_, _, _⟩ := he; exact tsum_nonneg fun i ↦ by positivity

private theorem finset_sum_nonadj_lt {d : ℤ → Fin 2}
    (hnadj : ∀ i : ℤ, d i = 1 → d (i - 1) = 0) :
    ∀ (N : ℕ) (m : ℤ),
      (∑ k ∈ Finset.range N, (d (m - 1 - (k : ℤ)) : ℝ) * goldenRatio ^ (m - 1 - (k : ℤ))) <
        goldenRatio ^ m := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m
    rcases N with _ | _ | N
    · exact goldenRatio_zpow_pos m
    · rw [Finset.sum_range_one]; simp only [Nat.cast_zero, sub_zero]
      calc (d (m - 1) : ℝ) * goldenRatio ^ (m - 1)
          ≤ 1 * goldenRatio ^ (m - 1) :=
            mul_le_mul_of_nonneg_right (fin2_coe_le_one _) (goldenRatio_zpow_pos _).le
        _ = goldenRatio ^ (m - 1) := one_mul _
        _ < goldenRatio ^ m := goldenRatio_zpow_strictMono (by omega)
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, sub_zero]
      rcases fin2_eq_zero_or_one (d (m - 1)) with h0 | h1
      · simp only [h0, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
        have heq : (∑ k ∈ Finset.range (N + 1),
            (d (m - 1 - ((k + 1 : ℕ) : ℤ)) : ℝ) * goldenRatio ^ (m - 1 - ((k + 1 : ℕ) : ℤ))) =
            ∑ k ∈ Finset.range (N + 1),
              (d (m - 1 - 1 - (k : ℤ)) : ℝ) * goldenRatio ^ (m - 1 - 1 - (k : ℤ)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [show m - 1 - ((k + 1 : ℕ) : ℤ) = m - 1 - 1 - (k : ℤ) by push_cast; ring]
        rw [heq]
        exact (ih (N + 1) (by omega) (m - 1)).trans (goldenRatio_zpow_strictMono (by omega))
      · have h0' : d (m - 2) = 0 := by
          simpa [show m - 1 - 1 = m - 2 by ring] using hnadj (m - 1) h1
        rw [Finset.sum_range_succ']
        have hterm1 : (d (m - 1 - ((0 + 1 : ℕ) : ℤ)) : ℝ) *
            goldenRatio ^ (m - 1 - ((0 + 1 : ℕ) : ℤ)) = 0 := by
          rw [show m - 1 - ((0 + 1 : ℕ) : ℤ) = m - 2 by ring, h0']; simp
        have heq : (∑ k ∈ Finset.range N,
            (d (m - 1 - ((k + 1 + 1 : ℕ) : ℤ)) : ℝ) *
              goldenRatio ^ (m - 1 - ((k + 1 + 1 : ℕ) : ℤ))) =
            ∑ k ∈ Finset.range N,
              (d (m - 2 - 1 - (k : ℤ)) : ℝ) * goldenRatio ^ (m - 2 - 1 - (k : ℤ)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [show m - 1 - ((k + 1 + 1 : ℕ) : ℤ) = m - 2 - 1 - (k : ℤ) by push_cast; ring]
        rw [hterm1, add_zero, h1, heq]
        simp only [Fin.val_one, Nat.cast_one, one_mul]
        have hadd := goldenRatio_zpow_add_two_eq (m - 2)
        rw [show m - 2 + 2 = m by ring, show m - 2 + 1 = m - 1 by ring] at hadd
        linarith [ih N (by omega) (m - 2)]

private theorem tsum_Iio_eq_tsum_nat (e : ℤ → Fin 2) (m : ℤ) :
    (∑' i : ℤ, if i < m then (e i : ℝ) * goldenRatio ^ i else 0) =
      ∑' k : ℕ, (e (m - 1 - (k : ℤ)) : ℝ) * goldenRatio ^ (m - 1 - (k : ℤ)) := by
  let emb : ℕ → ℤ := fun k ↦ m - 1 - (k : ℤ)
  have hemb_inj : Function.Injective emb := fun a b hab ↦ by dsimp [emb] at hab; omega
  let g : ℤ → ℝ := fun i ↦ if i < m then (e i : ℝ) * goldenRatio ^ i else 0
  have hg_comp : ∀ k : ℕ, g (emb k) =
      (e (m - 1 - (k : ℤ)) : ℝ) * goldenRatio ^ (m - 1 - (k : ℤ)) := fun k ↦ by
    have hlt : m - 1 - (k : ℤ) < m := by omega
    simp only [g, emb, hlt, ↓reduceIte]
  have hsupp : Function.support g ⊆ Set.range emb := by
    intro i hi; by_contra hnot
    have hlt : ¬ i < m := fun hlt ↦ hnot ⟨(m - 1 - i).toNat, by dsimp [emb]; omega⟩
    simp only [Function.mem_support, g, hlt, ↓reduceIte, ne_eq, not_true_eq_false] at hi
  exact (hemb_inj.tsum_eq hsupp).symm.trans (tsum_congr hg_comp)

private theorem IsAdmissibleGoldenDigits.tsum_Iio_le {e : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) (m : ℤ) :
    (∑' i : ℤ, if i < m then (e i : ℝ) * goldenRatio ^ i else 0) ≤ goldenRatio ^ m := by
  rw [tsum_Iio_eq_tsum_nat]
  have hsum : Summable (fun k : ℕ ↦
      (e (m - 1 - (k : ℤ)) : ℝ) * goldenRatio ^ (m - 1 - (k : ℤ))) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity)
      (fun k ↦ mul_le_of_le_one_left (goldenRatio_zpow_pos _).le (fin2_coe_le_one _))
      (summable_goldenRatio_zpow_sub_natCast (m - 1))
  refine hsum.tsum_le_of_sum_le fun s ↦ ?_
  have hsub : s ⊆ Finset.range (s.sup (fun k : ℕ ↦ k) + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun k : ℕ ↦ k) hk))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity).trans
    (finset_sum_nonadj_lt he.2.1 _ m).le

private theorem sum_range_goldenRatio_zpow_sub_two_mul_sub_one (j : ℤ) (n : ℕ) :
    (∑ s ∈ Finset.range n, goldenRatio ^ (j - 2 * (s : ℤ) - 1)) =
      goldenRatio ^ j - goldenRatio ^ (j - 2 * (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    have hstep := goldenRatio_zpow_sub_two_eq (j - 2 * (n : ℤ))
    rw [show j - 2 * (n : ℤ) - 2 = j - 2 * ((n : ℤ) + 1) by ring] at hstep
    linarith

/-- Strict sub-power bound: for every admissible base-`φ` digit sequence `e` and every integer
`j : ℤ`, the tail strictly below `j` sums to strictly less than `φ ^ j`. -/
theorem IsAdmissibleGoldenDigits.tsum_Iio_lt {e : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) (j : ℤ) :
    (∑' i : ℤ, if i < j then (e i : ℝ) * goldenRatio ^ i else 0) < goldenRatio ^ j := by
  classical
  have hex : ∃ s : ℕ, e (j - 1 - 2 * (s : ℤ)) = 0 := by
    by_contra h; push Not at h
    refine he.2.2 ⟨j - 1, fun s ↦ ?_⟩
    have hs1 : e (j - 1 - 2 * (s : ℤ)) = 1 := by
      rcases fin2_eq_zero_or_one (e (j - 1 - 2 * (s : ℤ))) with h0 | h1
      · exact absurd h0 (h s)
      · exact h1
    exact ⟨hs1, he.2.1 _ hs1⟩
  let i₀ : ℕ := Nat.find hex
  have hi₀_zero : e (j - 1 - 2 * (i₀ : ℤ)) = 0 := Nat.find_spec hex
  have hi₀_min : ∀ s < i₀, e (j - 1 - 2 * (s : ℤ)) = 1 := fun s hs ↦ by
    rcases fin2_eq_zero_or_one (e (j - 1 - 2 * (s : ℤ))) with h0 | h1
    · exact absurd h0 (Nat.find_min hex hs)
    · exact h1
  let f : ℕ → ℝ := fun k ↦ (e (j - 1 - (k : ℤ)) : ℝ) * goldenRatio ^ (j - 1 - (k : ℤ))
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity)
      (fun k ↦ mul_le_of_le_one_left (goldenRatio_zpow_pos _).le (fin2_coe_le_one _))
      (summable_goldenRatio_zpow_sub_natCast (j - 1))
  rw [tsum_Iio_eq_tsum_nat, ← hf_sum.sum_add_tsum_nat_add (2 * i₀ + 1)]
  have hpairs_gen : ∀ n : ℕ, (∀ s < n, e (j - 1 - 2 * (s : ℤ)) = 1) →
      (∑ k ∈ Finset.range (2 * n), f k) =
        ∑ s ∈ Finset.range n, goldenRatio ^ (j - 2 * (s : ℤ) - 1) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ihn =>
      intro hn
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : e (j - 1 - 2 * (n : ℤ)) = 1 := hn n (Nat.lt_succ_self n)
      have heven : f (2 * n) = goldenRatio ^ (j - 2 * (n : ℤ) - 1) := by
        dsimp [f]; rw [h1, show j - 1 - 2 * (n : ℤ) = j - 2 * (n : ℤ) - 1 by ring]; simp
      have hodd : f (2 * n + 1) = 0 := by
        dsimp [f]; rw [show j - 1 - (2 * (n : ℤ) + 1) = j - 1 - 2 * (n : ℤ) - 1 by ring,
          he.2.1 _ h1]; simp
      rw [ihn (fun s hs ↦ hn s (Nat.lt_succ_of_lt hs)), heven, hodd, add_zero]
  have hhead : (∑ k ∈ Finset.range (2 * i₀ + 1), f k) =
      goldenRatio ^ j - goldenRatio ^ (j - 2 * (i₀ : ℤ)) := by
    rw [Finset.sum_range_succ, show f (2 * i₀) = 0 by dsimp [f]; rw [hi₀_zero]; simp, add_zero,
      hpairs_gen i₀ hi₀_min, sum_range_goldenRatio_zpow_sub_two_mul_sub_one]
  have htail : (∑' r : ℕ, f (r + (2 * i₀ + 1))) ≤ goldenRatio ^ (j - 1 - 2 * (i₀ : ℤ)) := by
    have hle := he.tsum_Iio_le (j - 1 - 2 * (i₀ : ℤ))
    rw [tsum_Iio_eq_tsum_nat] at hle
    refine (le_of_eq ?_).trans hle
    exact tsum_congr fun r ↦ by
      dsimp [f]
      rw [show j - 1 - ((r : ℤ) + (2 * (i₀ : ℤ) + 1)) = j - 1 - 2 * (i₀ : ℤ) - 1 - (r : ℤ) by
        ring]
  rw [hhead]
  have hsub := goldenRatio_zpow_sub_one_eq (j - 2 * (i₀ : ℤ))
  rw [show j - 2 * (i₀ : ℤ) - 1 = j - 1 - 2 * (i₀ : ℤ) by ring] at hsub
  have hpos := goldenRatio_zpow_pos (j - 2 * (i₀ : ℤ) - 2)
  linarith

/-! ### Uniqueness of admissible base-φ expansions -/

private theorem goldenDigitsEval_eq_split {e : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) (j : ℤ) :
    goldenDigitsEval e =
      (∑' i : ℤ, if j < i then (e i : ℝ) * goldenRatio ^ i else 0) +
        (e j : ℝ) * goldenRatio ^ j +
        (∑' i : ℤ, if i < j then (e i : ℝ) * goldenRatio ^ i else 0) := by
  let f : ℤ → ℝ := fun i ↦ (e i : ℝ) * goldenRatio ^ i
  have hf : Summable f := he.summable
  have hgt : Summable (fun i : ℤ ↦ if j < i then f i else 0) :=
    (hf.indicator {i : ℤ | j < i}).congr fun i ↦ by simp [Set.indicator]
  have hlt : Summable (fun i : ℤ ↦ if i < j then f i else 0) :=
    (hf.indicator {i : ℤ | i < j}).congr fun i ↦ by simp [Set.indicator]
  have h2 : (∑' n : ℤ, if n = j then 0 else f n) =
      (∑' i : ℤ, if j < i then f i else 0) + (∑' i : ℤ, if i < j then f i else 0) := by
    rw [← hgt.tsum_add hlt]
    refine tsum_congr fun i ↦ ?_
    rcases lt_trichotomy i j with hlt_ij | rfl | hgt_ij
    · simp [hlt_ij, hlt_ij.ne, not_lt_of_gt hlt_ij]
    · simp
    · simp [hgt_ij, hgt_ij.ne', not_lt_of_gt hgt_ij]
  rw [goldenDigitsEval_def, hf.tsum_eq_add_tsum_ite j, h2]; ring

/-- Order comparison at the highest differing digit: if `e` and `e'` are admissible digit
sequences agreeing strictly above `j` with `e j = 0` and `e' j = 1`, then
`goldenDigitsEval e < goldenDigitsEval e'`. -/
theorem IsAdmissibleGoldenDigits.goldenDigitsEval_lt_of_gt_eq {e e' : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) (he' : IsAdmissibleGoldenDigits e') {j : ℤ}
    (hgt : ∀ i : ℤ, j < i → e i = e' i) (hj0 : e j = 0) (hj1 : e' j = 1) :
    goldenDigitsEval e < goldenDigitsEval e' := by
  rw [goldenDigitsEval_eq_split he j, goldenDigitsEval_eq_split he' j]
  have htop : (∑' i : ℤ, if j < i then (e i : ℝ) * goldenRatio ^ i else 0) =
      ∑' i : ℤ, if j < i then (e' i : ℝ) * goldenRatio ^ i else 0 :=
    tsum_congr fun i ↦ by
      by_cases hi : j < i
      · simp only [hi, ↓reduceIte, hgt i hi]
      · simp only [hi, ↓reduceIte]
  have hbot_lt := he.tsum_Iio_lt j
  have hbot'_nonneg : 0 ≤ ∑' i : ℤ, if i < j then (e' i : ℝ) * goldenRatio ^ i else 0 :=
    tsum_nonneg fun i ↦ by split_ifs <;> positivity
  rw [htop, hj0, hj1]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul, add_zero]
  linarith

/-- Two admissible base-`φ` digit sequences with the same evaluation are identical. -/
theorem IsAdmissibleGoldenDigits.eq_of_goldenDigitsEval_eq {e e' : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) (he' : IsAdmissibleGoldenDigits e')
    (h : goldenDigitsEval e = goldenDigitsEval e') : e = e' := by
  by_contra hne
  have hex : ∃ i : ℤ, e i ≠ e' i := Function.ne_iff.mp hne
  let Δ : Set ℤ := {i : ℤ | e i ≠ e' i}
  obtain ⟨B, hB⟩ := he.bddAbove
  obtain ⟨B', hB'⟩ := he'.bddAbove
  have hΔ_bdd : BddAbove Δ := ⟨max B B', fun i hi ↦ by
    by_contra hgt; push Not at hgt
    exact hi ((hB i (lt_of_le_of_lt (le_max_left B B') hgt)).trans
      (hB' i (lt_of_le_of_lt (le_max_right B B') hgt)).symm)⟩
  let j : ℤ := sSup Δ
  have hj_mem : j ∈ Δ := by
    obtain ⟨k, hk_mem, hk_gt⟩ := exists_lt_of_lt_csSup (show Δ.Nonempty from hex) (sub_one_lt j)
    have hkj : k = j := by have := le_csSup hΔ_bdd hk_mem; omega
    rwa [← hkj]
  have hgt : ∀ i : ℤ, j < i → e i = e' i := fun i hi ↦ by
    by_contra hne_i; exact not_le_of_gt hi (le_csSup hΔ_bdd hne_i)
  rcases fin2_eq_zero_or_one (e j) with h1 | h1 <;> rcases fin2_eq_zero_or_one (e' j) with h2 | h2
  · exact hj_mem (h1.trans h2.symm)
  · exact (he.goldenDigitsEval_lt_of_gt_eq he' hgt h1 h2).ne h
  · exact (he'.goldenDigitsEval_lt_of_gt_eq he (fun i hi ↦ (hgt i hi).symm) h2 h1).ne h.symm
  · exact hj_mem (h1.trans h2.symm)

/-- `PaperLib.Real.goldenDigitsEval` is injective on the set of admissible base-`φ` digit
sequences. -/
theorem IsAdmissibleGoldenDigits.goldenDigitsEval_injective :
    Set.InjOn goldenDigitsEval {e : ℤ → Fin 2 | IsAdmissibleGoldenDigits e} :=
  fun _ he _ he' h ↦ he.eq_of_goldenDigitsEval_eq he' h

/-! ### Existence via greedy φ-iteration and canonical digits -/

private theorem exists_zpow_goldenRatio_le_lt {x : ℝ} (hx : 0 < x) :
    ∃ B : ℤ, goldenRatio ^ B ≤ x ∧ x < goldenRatio ^ (B + 1) := by
  have hlog_pos : 0 < Real.log goldenRatio := Real.log_pos one_lt_goldenRatio
  let B : ℤ := ⌊Real.log x / Real.log goldenRatio⌋
  refine ⟨B, ?_, ?_⟩
  · have hle : (B : ℝ) * Real.log goldenRatio ≤ Real.log x :=
      (le_div_iff₀ hlog_pos).mp (Int.floor_le _)
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos goldenRatio_pos, mul_comm]
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hx)
  · have hlt : Real.log x < ((B : ℝ) + 1) * Real.log goldenRatio :=
      (div_lt_iff₀ hlog_pos).mp (Int.lt_floor_add_one _)
    rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one, Real.rpow_def_of_pos goldenRatio_pos,
      mul_comm]
    exact (Real.exp_log hx).symm.trans_lt (Real.exp_lt_exp.mpr hlt)

private def greedyGoldenRem (B : ℤ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 =>
    let r := greedyGoldenRem B x k
    if goldenRatio ^ (B - (k : ℤ)) ≤ r then r - goldenRatio ^ (B - (k : ℤ)) else r

private def greedyGoldenDig (B : ℤ) (x : ℝ) (k : ℕ) : Fin 2 :=
  if goldenRatio ^ (B - (k : ℤ)) ≤ greedyGoldenRem B x k then 1 else 0

private theorem greedyGoldenRem_succ (B : ℤ) (x : ℝ) (k : ℕ) :
    greedyGoldenRem B x (k + 1) =
      greedyGoldenRem B x k - (greedyGoldenDig B x k : ℝ) * goldenRatio ^ (B - (k : ℤ)) := by
  dsimp [greedyGoldenRem, greedyGoldenDig]; split_ifs <;> simp

private theorem greedyGoldenRem_bounds {B : ℤ} {x : ℝ}
    (hB1 : goldenRatio ^ B ≤ x) (hB2 : x < goldenRatio ^ (B + 1)) (k : ℕ) :
    0 ≤ greedyGoldenRem B x k ∧ greedyGoldenRem B x k < goldenRatio ^ (B - (k : ℤ) + 1) := by
  induction k with
  | zero => simpa [greedyGoldenRem] using ⟨(goldenRatio_zpow_pos B).le.trans hB1, hB2⟩
  | succ k ih =>
    rw [show B - ((k + 1 : ℕ) : ℤ) + 1 = B - (k : ℤ) by push_cast; ring]
    dsimp [greedyGoldenRem]
    split_ifs with hge
    · refine ⟨sub_nonneg.mpr hge, ?_⟩
      have hsub := goldenRatio_zpow_sub_one_eq (B - (k : ℤ) + 1)
      rw [show B - (k : ℤ) + 1 - 1 = B - (k : ℤ) by ring,
        show B - (k : ℤ) + 1 - 2 = B - (k : ℤ) - 1 by ring] at hsub
      have hlt : goldenRatio ^ (B - (k : ℤ) - 1) < goldenRatio ^ (B - (k : ℤ)) :=
        goldenRatio_zpow_strictMono (by omega)
      linarith [ih.2]
    · exact ⟨ih.1, lt_of_not_ge hge⟩

private theorem greedyGoldenDig_succ_eq_zero {B : ℤ} {x : ℝ}
    (hB1 : goldenRatio ^ B ≤ x) (hB2 : x < goldenRatio ^ (B + 1)) {k : ℕ}
    (hk : greedyGoldenDig B x k = 1) : greedyGoldenDig B x (k + 1) = 0 := by
  have hge : goldenRatio ^ (B - (k : ℤ)) ≤ greedyGoldenRem B x k := by
    by_contra hnot; simp only [greedyGoldenDig, hnot, ↓reduceIte] at hk; cases hk
  have hrem : greedyGoldenRem B x (k + 1) =
      greedyGoldenRem B x k - goldenRatio ^ (B - (k : ℤ)) := by simp [greedyGoldenRem, hge]
  have hsub := goldenRatio_zpow_sub_one_eq (B - (k : ℤ) + 1)
  rw [show B - (k : ℤ) + 1 - 1 = B - (k : ℤ) by ring,
    show B - (k : ℤ) + 1 - 2 = B - ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hsub
  have hlt2 : greedyGoldenRem B x (k + 1) < goldenRatio ^ (B - ((k + 1 : ℕ) : ℤ)) := by
    rw [hrem]; linarith [(greedyGoldenRem_bounds hB1 hB2 k).2]
  have hnot2 : ¬ goldenRatio ^ (B - ((k + 1 : ℕ) : ℤ)) ≤ greedyGoldenRem B x (k + 1) :=
    not_le_of_gt hlt2
  simp only [greedyGoldenDig, hnot2, ↓reduceIte]

private theorem sum_greedyGoldenDig_add_rem (B : ℤ) (x : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (greedyGoldenDig B x k : ℝ) * goldenRatio ^ (B - (k : ℤ))) +
      greedyGoldenRem B x N = x := by
  induction N with
  | zero => simp [greedyGoldenRem]
  | succ N ih => rw [Finset.sum_range_succ, greedyGoldenRem_succ]; linarith

private theorem hasSum_greedyGoldenDig {B : ℤ} {x : ℝ}
    (hB1 : goldenRatio ^ B ≤ x) (hB2 : x < goldenRatio ^ (B + 1)) :
    HasSum (fun k : ℕ ↦ (greedyGoldenDig B x k : ℝ) * goldenRatio ^ (B - (k : ℤ))) x := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hsub : (fun N : ℕ ↦
      ∑ k ∈ Finset.range N, (greedyGoldenDig B x k : ℝ) * goldenRatio ^ (B - (k : ℤ))) =
      fun N : ℕ ↦ x - greedyGoldenRem B x N := by
    ext N; linarith [sum_greedyGoldenDig_add_rem B x N]
  rw [hsub]
  have hr0 : 0 ≤ goldenRatio⁻¹ := inv_nonneg.mpr goldenRatio_pos.le
  have hr1 : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have hlim : Filter.Tendsto (fun N : ℕ ↦ goldenRatio ^ (B + 1) * (goldenRatio⁻¹) ^ N)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (goldenRatio ^ (B + 1))
  have hrem_lim : Filter.Tendsto (greedyGoldenRem B x) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun N ↦ (greedyGoldenRem_bounds hB1 hB2 N).1) (fun N ↦ ?_)
    have heq : goldenRatio ^ (B - (N : ℤ) + 1) = goldenRatio ^ (B + 1) * (goldenRatio⁻¹) ^ N := by
      rw [show B - (N : ℤ) + 1 = (B + 1) + -(N : ℤ) by ring, zpow_add₀ goldenRatio_ne_zero,
        zpow_neg, zpow_natCast, inv_pow]
    linarith [(greedyGoldenRem_bounds hB1 hB2 N).2]
  simpa using tendsto_const_nhds.sub hrem_lim

private theorem exists_isRenyiGoldenExpansion {x : ℝ} (hx : 0 ≤ x) :
    ∃ e : ℤ → Fin 2, IsRenyiGoldenExpansion x e := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact ⟨0, isAdmissibleGoldenDigits_zero, goldenDigitsEval_zero⟩
  · obtain ⟨B, hB1, hB2⟩ := exists_zpow_goldenRatio_le_lt hx_pos
    let e : ℤ → Fin 2 := fun i ↦ if i ≤ B then greedyGoldenDig B x (B - i).toNat else 0
    have he_top : ∀ i : ℤ, B < i → e i = 0 := fun i hi ↦ by
      have hnot : ¬ i ≤ B := not_le.mpr hi; simp only [e, hnot, ↓reduceIte]
    have he_sub : ∀ k : ℕ, e (B - (k : ℤ)) = greedyGoldenDig B x k := fun k ↦ by
      have hle : B - (k : ℤ) ≤ B := by omega
      simp only [e, hle, ↓reduceIte]; congr 1; omega
    have he_nadj : ∀ i : ℤ, e i = 1 → e (i - 1) = 0 := by
      intro i hi
      by_cases hle : i ≤ B
      · set k : ℕ := (B - i).toNat
        have hik : i = B - (k : ℤ) := by omega
        rw [hik, he_sub] at hi
        rw [show i - 1 = B - ((k + 1 : ℕ) : ℤ) by push_cast; omega, he_sub,
          greedyGoldenDig_succ_eq_zero hB1 hB2 hi]
      · simp [e, hle] at hi
    have hnat_sum : HasSum (fun k : ℕ ↦ (e (B - (k : ℤ)) : ℝ) * goldenRatio ^ (B - (k : ℤ))) x := by
      simpa [he_sub] using hasSum_greedyGoldenDig hB1 hB2
    have heval : goldenDigitsEval e = x := by
      let emb : ℕ → ℤ := fun k ↦ B - (k : ℤ)
      have hemb_inj : Function.Injective emb := fun a b hab ↦ by dsimp [emb] at hab; omega
      have hfull : HasSum (fun i : ℤ ↦ (e i : ℝ) * goldenRatio ^ i) x := by
        refine (hemb_inj.hasSum_iff fun i hi ↦ ?_).mp hnat_sum
        have hgt : B < i := by by_contra hle; exact hi ⟨(B - i).toNat, by dsimp [emb]; omega⟩
        simp [he_top i hgt]
      exact hfull.tsum_eq
    have hrem_tsum : ∀ k : ℕ, greedyGoldenRem B x k =
        ∑' r : ℕ, (e (B - ((k + r : ℕ) : ℤ)) : ℝ) * goldenRatio ^ (B - ((k + r : ℕ) : ℤ)) := by
      intro k
      have h1 := hnat_sum.summable.sum_add_tsum_nat_add k
      rw [hnat_sum.tsum_eq,
        Finset.sum_congr rfl (fun m (_ : m ∈ Finset.range k) ↦ by rw [he_sub]),
        tsum_congr (fun r : ℕ ↦ by rw [Nat.add_comm])] at h1
      linarith [sum_greedyGoldenDig_add_rem B x k]
    have he_tail : ¬ ∃ j : ℤ, ∀ i : ℕ,
        e (j - 2 * (i : ℤ)) = 1 ∧ e (j - 2 * (i : ℤ) - 1) = 0 := by
      rintro ⟨j, hj⟩
      have hj1 : e j = 1 := by simpa using (hj 0).1
      have hj_le : j ≤ B := by
        by_contra hgt; rw [he_top j (not_le.mp hgt)] at hj1; cases hj1
      have halt_sum : (∑' r : ℕ, (e (j - (r : ℤ)) : ℝ) * goldenRatio ^ (j - (r : ℤ))) =
          goldenRatio ^ (j + 1) := by
        let g : ℕ → ℝ := fun r ↦ (e (j - (r : ℤ)) : ℝ) * goldenRatio ^ (j - (r : ℤ))
        have hg_sum : Summable g :=
          Summable.of_nonneg_of_le (fun r ↦ by positivity)
            (fun r ↦ mul_le_of_le_one_left (goldenRatio_zpow_pos _).le (fin2_coe_le_one _))
            (summable_goldenRatio_zpow_sub_natCast j)
        rw [← tsum_even_add_odd (hg_sum.comp_injective fun a b hab ↦ by omega)
          (hg_sum.comp_injective fun a b hab ↦ by omega)]
        have heven : (∑' i : ℕ, g (2 * i)) = goldenRatio ^ (j + 1) := by
          convert tsum_goldenRatio_zpow_sub_two_mul_sub_one (j + 1) using 2
          ext i; dsimp [g]
          rw [(hj i).1, show j - 2 * (i : ℤ) = j + 1 - 2 * (i : ℤ) - 1 by ring]; simp
        have hodd : (∑' i : ℕ, g (2 * i + 1)) = 0 := by
          have hzero : ∀ i : ℕ, g (2 * i + 1) = 0 := fun i ↦ by
            dsimp [g]; rw [show j - (2 * (i : ℤ) + 1) = j - 2 * (i : ℤ) - 1 by ring, (hj i).2]; simp
          simp [hzero]
        rw [heven, hodd, add_zero]
      rcases hj_le.eq_or_lt with rfl | hj_lt
      · have h0 := hrem_tsum 0; simp only [greedyGoldenRem, zero_add] at h0; linarith
      · set k₀ : ℕ := (B - (j + 1)).toNat
        have hk₀ : j + 1 = B - (k₀ : ℤ) := by omega
        have he_succ : e (j + 1) = 0 := by
          rcases fin2_eq_zero_or_one (e (j + 1)) with h0 | h1
          · exact h0
          · have hcontra := he_nadj (j + 1) h1
            rw [add_sub_cancel_right, hj1] at hcontra; cases hcontra
        have hd_k₀ : greedyGoldenDig B x k₀ = 0 := by rw [← he_sub k₀, ← hk₀, he_succ]
        have hrem_lt : greedyGoldenRem B x (k₀ + 1) < goldenRatio ^ (j + 1) := by
          rw [greedyGoldenRem_succ, hd_k₀]
          simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero]
          dsimp [greedyGoldenDig] at hd_k₀
          split_ifs at hd_k₀ with hge
          · cases hd_k₀
          · rw [hk₀]; exact lt_of_not_ge hge
        have hrem_eq : greedyGoldenRem B x (k₀ + 1) = goldenRatio ^ (j + 1) := by
          rw [hrem_tsum (k₀ + 1), ← halt_sum]
          exact tsum_congr fun r ↦ by
            rw [show B - (((k₀ + 1 + r : ℕ) : ℤ)) = j - (r : ℤ) by push_cast; omega]
        linarith
    exact ⟨e, ⟨⟨B, he_top⟩, he_nadj, he_tail⟩, heval⟩

/-- **Rényi existence and uniqueness theorem**: every nonnegative real number `x ≥ 0` admits a
unique admissible base-`φ` expansion. -/
theorem existsUnique_isRenyiGoldenExpansion {x : ℝ} (hx : 0 ≤ x) :
    ∃! e : ℤ → Fin 2, IsRenyiGoldenExpansion x e := by
  obtain ⟨e, he⟩ := exists_isRenyiGoldenExpansion hx
  exact ⟨e, he, fun e' he' ↦ he'.1.eq_of_goldenDigitsEval_eq he.1 (he'.2.trans he.2.symm)⟩

/-- The canonical Rényi base-`φ` digit sequence of a real number `x` (defined for `0 ≤ x` as the
unique admissible base-`φ` expansion of `x`, and defaulted to `0` for `x < 0`). -/
@[expose] noncomputable def renyiGoldenDigits (x : ℝ) : ℤ → Fin 2 :=
  if hx : 0 ≤ x then (existsUnique_isRenyiGoldenExpansion hx).choose else 0

/-- Unfolding lemma for `PaperLib.Real.renyiGoldenDigits`. -/
theorem renyiGoldenDigits_def (x : ℝ) :
    renyiGoldenDigits x =
      if hx : 0 ≤ x then (existsUnique_isRenyiGoldenExpansion hx).choose else 0 := rfl

/-- For every `x ≥ 0`, `PaperLib.Real.renyiGoldenDigits x` is a Rényi `φ`-expansion of `x`. -/
theorem renyiGoldenDigits_spec {x : ℝ} (hx : 0 ≤ x) :
    IsRenyiGoldenExpansion x (renyiGoldenDigits x) := by
  rw [renyiGoldenDigits, dite_eq_left hx]
  exact (existsUnique_isRenyiGoldenExpansion hx).choose_spec.1

/-- For every `x ≥ 0`, `PaperLib.Real.renyiGoldenDigits x` is an admissible base-`φ` digit
sequence. -/
theorem isAdmissibleGoldenDigits_renyiGoldenDigits {x : ℝ} (hx : 0 ≤ x) :
    IsAdmissibleGoldenDigits (renyiGoldenDigits x) := (renyiGoldenDigits_spec hx).1

/-- For every `x ≥ 0`, `PaperLib.Real.renyiGoldenDigits x` evaluates to `x` in base `φ`. -/
theorem goldenDigitsEval_renyiGoldenDigits {x : ℝ} (hx : 0 ≤ x) :
    goldenDigitsEval (renyiGoldenDigits x) = x := (renyiGoldenDigits_spec hx).2

/-- Any admissible base-`φ` expansion of `x` coincides with
`PaperLib.Real.renyiGoldenDigits x`. -/
theorem renyiGoldenDigits_eq_of_isRenyiGoldenExpansion {x : ℝ} {e : ℤ → Fin 2}
    (h : IsRenyiGoldenExpansion x e) : renyiGoldenDigits x = e := by
  have hx : 0 ≤ x := h.2 ▸ h.1.goldenDigitsEval_nonneg
  exact (renyiGoldenDigits_spec hx).1.eq_of_goldenDigitsEval_eq h.1
    ((renyiGoldenDigits_spec hx).2.trans h.2.symm)

/-- The canonical Rényi base-`φ` digit sequence of `0` is identically zero. -/
@[simp]
theorem renyiGoldenDigits_zero : renyiGoldenDigits 0 = 0 :=
  renyiGoldenDigits_eq_of_isRenyiGoldenExpansion
    ⟨isAdmissibleGoldenDigits_zero, goldenDigitsEval_zero⟩

/-! ### Canonical exponent support sets and finite non-adjacent criterion -/

/-- The canonical exponent support set `E(x) = {i ∈ ℤ | renyiGoldenDigits x i = 1}` of `x : ℝ`. -/
@[expose] def renyiGoldenSupport (x : ℝ) : Set ℤ := {i : ℤ | renyiGoldenDigits x i = 1}

/-- Unfolding lemma for `PaperLib.Real.renyiGoldenSupport`. -/
theorem renyiGoldenSupport_def (x : ℝ) :
    renyiGoldenSupport x = {i : ℤ | renyiGoldenDigits x i = 1} := rfl

/-- Membership in `PaperLib.Real.renyiGoldenSupport x` characterizes indices where
`renyiGoldenDigits x` takes the value `1`. -/
@[simp]
theorem mem_renyiGoldenSupport_iff (x : ℝ) (i : ℤ) :
    i ∈ renyiGoldenSupport x ↔ renyiGoldenDigits x i = 1 := Iff.rfl

/-- The canonical exponent support set of `0` is empty. -/
@[simp]
theorem renyiGoldenSupport_zero : renyiGoldenSupport 0 = ∅ := by ext i; simp [renyiGoldenSupport]

/-- For every `x ≥ 0`, `PaperLib.Real.renyiGoldenSupport x` contains no two consecutive
integers. -/
theorem renyiGoldenSupport_nonadjacent {x : ℝ} (hx : 0 ≤ x) {i : ℤ}
    (hi : i ∈ renyiGoldenSupport x) : i - 1 ∉ renyiGoldenSupport x := by
  intro hmem
  have h0 := (isAdmissibleGoldenDigits_renyiGoldenDigits hx).2.1 i hi
  rw [mem_renyiGoldenSupport_iff, h0] at hmem; cases hmem

/-- For every `x ≥ 0`, `PaperLib.Real.renyiGoldenSupport x` is bounded above in `ℤ`. -/
theorem renyiGoldenSupport_bddAbove {x : ℝ} (hx : 0 ≤ x) :
    BddAbove (renyiGoldenSupport x) := by
  obtain ⟨B, hB⟩ := (isAdmissibleGoldenDigits_renyiGoldenDigits hx).bddAbove
  refine ⟨B, fun i hi ↦ ?_⟩; by_contra hgt
  have h0 := hB i (not_le.mp hgt); rw [mem_renyiGoldenSupport_iff, h0] at hi; cases hi

/-- For every `x ≥ 0`, summing `φ ^ i` over `i ∈ PaperLib.Real.renyiGoldenSupport x` recovers
`x`. -/
theorem tsum_renyiGoldenSupport {x : ℝ} (hx : 0 ≤ x) :
    (∑' i : renyiGoldenSupport x, goldenRatio ^ (i : ℤ)) = x := by
  rw [tsum_subtype (renyiGoldenSupport x) (fun i : ℤ ↦ goldenRatio ^ i)]
  have heq : (renyiGoldenSupport x).indicator (fun i : ℤ ↦ goldenRatio ^ i) =
      fun i : ℤ ↦ (renyiGoldenDigits x i : ℝ) * goldenRatio ^ i := by
    ext i; simp only [Set.indicator, mem_renyiGoldenSupport_iff]
    rcases fin2_eq_zero_or_one (renyiGoldenDigits x i) with h | h <;> simp [h]
  rw [heq, ← goldenDigitsEval_def, goldenDigitsEval_renyiGoldenDigits hx]

/-- A set `S : Set ℤ` is *non-adjacent* if `i ∈ S` implies `i - 1 ∉ S`. -/
def IsNonAdjacentIntSet (S : Set ℤ) : Prop := ∀ i ∈ S, i - 1 ∉ S

/-- Unfolding lemma for `PaperLib.Real.IsNonAdjacentIntSet`. -/
theorem isNonAdjacentIntSet_def (S : Set ℤ) : IsNonAdjacentIntSet S ↔ ∀ i ∈ S, i - 1 ∉ S := Iff.rfl

/-- The empty set of integers is non-adjacent. -/
theorem isNonAdjacentIntSet_empty : IsNonAdjacentIntSet ∅ := by simp [IsNonAdjacentIntSet]

/-- Every singleton `{k}` in `ℤ` is non-adjacent. -/
theorem isNonAdjacentIntSet_singleton (k : ℤ) : IsNonAdjacentIntSet {k} := by
  intro i hi hmem; simp only [Set.mem_singleton_iff] at hi hmem; omega

/-- Any subset of a non-adjacent integer set is non-adjacent. -/
theorem IsNonAdjacentIntSet.subset {S T : Set ℤ}
    (hT : IsNonAdjacentIntSet T) (hST : S ⊆ T) : IsNonAdjacentIntSet S :=
  fun i hi hmem ↦ hT i (hST hi) (hST hmem)

/-- Negating a non-adjacent integer set preserves non-adjacency. -/
theorem IsNonAdjacentIntSet.neg {S : Set ℤ} (hS : IsNonAdjacentIntSet S) :
    IsNonAdjacentIntSet (-S) := by
  intro i hi hmem; rw [Set.mem_neg] at hi hmem
  exact hS (-i + 1) (by simpa [neg_sub, sub_eq_neg_add] using hmem)
    (by simpa [show -i + 1 - 1 = -i by ring] using hi)

/-- Doubling every element of a non-adjacent integer set yields a non-adjacent integer set. -/
theorem IsNonAdjacentIntSet.two_mul {S : Set ℤ} (_hS : IsNonAdjacentIntSet S) :
    IsNonAdjacentIntSet ((fun i : ℤ ↦ 2 * i) '' S) := by
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, hb⟩; dsimp only at hb; omega

/-- The `Fin 2` indicator function of any finite non-adjacent set `S : Set ℤ` is an admissible
base-`φ` digit sequence. -/
theorem isAdmissibleGoldenDigits_indicator_of_finite {S : Set ℤ} [DecidablePred (· ∈ S)]
    (hfin : S.Finite) (hnadj : IsNonAdjacentIntSet S) :
    IsAdmissibleGoldenDigits (fun i : ℤ ↦ if i ∈ S then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, fun i _ ↦ by simp⟩
    · obtain ⟨B, hB⟩ := hfin.bddAbove
      exact ⟨B, fun i hi ↦ ite_eq_right fun hmem ↦ not_le_of_gt hi (hB hmem)⟩
  · intro i hi; have hmem : i ∈ S := by by_contra hnot; simp [hnot] at hi
    simp [hnadj i hmem]
  · rintro ⟨j, hj⟩
    rcases S.eq_empty_or_nonempty with rfl | _
    · have h0 := (hj 0).1; simp at h0
    · obtain ⟨A, hA⟩ := hfin.bddBelow
      let i : ℕ := (j - A + 1).toNat
      have hnot : j - 2 * (i : ℤ) ∉ S := fun hmem ↦
        not_le_of_gt (by omega : j - 2 * (i : ℤ) < A) (hA hmem)
      have h0 := (hj i).1; simp [hnot] at h0

/-- **Finite non-adjacent set criterion**: for every finite non-adjacent set `S : Finset ℤ`,
the canonical exponent support set of `∑ i ∈ S, φ ^ i` is `S`. -/
theorem renyiGoldenSupport_sum_finset {S : Finset ℤ}
    (hnadj : IsNonAdjacentIntSet (S : Set ℤ)) :
    renyiGoldenSupport (∑ i ∈ S, goldenRatio ^ i) = (S : Set ℤ) := by
  let e : ℤ → Fin 2 := fun i ↦ if i ∈ S then 1 else 0
  have hadm : IsAdmissibleGoldenDigits e :=
    isAdmissibleGoldenDigits_indicator_of_finite S.finite_toSet hnadj
  have heval : goldenDigitsEval e = ∑ i ∈ S, goldenRatio ^ i := by
    rw [goldenDigitsEval_def]
    have hind : (fun i : ℤ ↦ (e i : ℝ) * goldenRatio ^ i) =
        (S : Set ℤ).indicator (fun i : ℤ ↦ goldenRatio ^ i) := by
      ext i; by_cases hi : i ∈ S <;> simp [e, hi]
    rw [hind, ← tsum_subtype (S : Set ℤ) (fun i : ℤ ↦ goldenRatio ^ i)]
    exact Finset.tsum_subtype' S (fun i : ℤ ↦ goldenRatio ^ i)
  have hdig : renyiGoldenDigits (∑ i ∈ S, goldenRatio ^ i) = e :=
    renyiGoldenDigits_eq_of_isRenyiGoldenExpansion ⟨hadm, heval⟩
  ext i; simp [renyiGoldenSupport, hdig, e]

/-- For `x ≥ 0` and a finite non-adjacent `S : Finset ℤ`, `renyiGoldenSupport x = S` holds if and
only if `∑ i ∈ S, φ ^ i = x`. -/
theorem renyiGoldenSupport_eq_coe_finset_iff {x : ℝ} (hx : 0 ≤ x) {S : Finset ℤ}
    (hnadj : IsNonAdjacentIntSet (S : Set ℤ)) :
    renyiGoldenSupport x = (S : Set ℤ) ↔ ∑ i ∈ S, goldenRatio ^ i = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ renyiGoldenSupport_sum_finset hnadj⟩
  have hsum := tsum_renyiGoldenSupport hx
  rw [h, Finset.tsum_subtype' S (fun i : ℤ ↦ goldenRatio ^ i)] at hsum; exact hsum

/-- Uniqueness of finite non-adjacent base-`φ` sums: if two finite non-adjacent `Finset ℤ`s have
the same sum of `φ`-powers, they are equal. -/
theorem finset_eq_of_sum_goldenRatio_zpow_eq {S₁ S₂ : Finset ℤ}
    (h₁ : IsNonAdjacentIntSet (S₁ : Set ℤ)) (h₂ : IsNonAdjacentIntSet (S₂ : Set ℤ))
    (heq : ∑ i ∈ S₁, goldenRatio ^ i = ∑ i ∈ S₂, goldenRatio ^ i) : S₁ = S₂ := by
  apply Finset.coe_injective
  rw [← renyiGoldenSupport_sum_finset h₁, heq, renyiGoldenSupport_sum_finset h₂]

/-! ### Benchmark evaluations for √5 and 1/5 -/

/-- The canonical Rényi exponent support set of `√5` is `{1, -1}`. -/
theorem renyiGoldenSupport_sqrt_five :
    renyiGoldenSupport (Real.sqrt 5) = {1, -1} := by
  let S : Finset ℤ := {1, -1}
  have hnadj : IsNonAdjacentIntSet (S : Set ℤ) := by
    intro i hi hmem
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi hmem; omega
  have hsum : ∑ i ∈ S, goldenRatio ^ i = Real.sqrt 5 := by
    simp only [S, Finset.sum_insert (Finset.notMem_singleton.mpr (by decide : (1 : ℤ) ≠ -1)),
      Finset.sum_singleton]
    simpa using goldenRatio_zpow_add_neg_of_odd (by decide : Odd (1 : ℤ))
  rw [← (by simp [S] : (S : Set ℤ) = {1, -1}), ← hsum]; exact renyiGoldenSupport_sum_finset hnadj

private def oneFifthBlock (i : ℕ) : Finset ℤ :=
  {-20 * (i : ℤ) - 4, -20 * (i : ℤ) - 7, -20 * (i : ℤ) - 9,
    -20 * (i : ℤ) - 11, -20 * (i : ℤ) - 14, -20 * (i : ℤ) - 17}

private def oneFifthSupport : Set ℤ := ⋃ i : ℕ, (oneFifthBlock i : Set ℤ)

private theorem mem_oneFifthBlock_iff (i : ℕ) (k : ℤ) :
    k ∈ oneFifthBlock i ↔
      k = -20 * (i : ℤ) - 4 ∨ k = -20 * (i : ℤ) - 7 ∨ k = -20 * (i : ℤ) - 9 ∨
        k = -20 * (i : ℤ) - 11 ∨ k = -20 * (i : ℤ) - 14 ∨ k = -20 * (i : ℤ) - 17 := by
  simp [oneFifthBlock]

private theorem oneFifthBlock_pairwise_disjoint :
    Pairwise (fun i j ↦ Disjoint (oneFifthBlock i) (oneFifthBlock j)) := by
  intro i j hij; have hij' : (i : ℤ) ≠ (j : ℤ) := by omega
  rw [Finset.disjoint_left]; intro k hki hkj; rw [mem_oneFifthBlock_iff] at hki hkj; omega

private theorem oneFifth_block_zero_sum :
    goldenRatio ^ (-4 : ℤ) + goldenRatio ^ (-7 : ℤ) + goldenRatio ^ (-9 : ℤ) +
      goldenRatio ^ (-11 : ℤ) + goldenRatio ^ (-14 : ℤ) + goldenRatio ^ (-17 : ℤ) =
      (1 - goldenRatio ^ (-20 : ℤ)) / 5 := by
  have h20_ne : goldenRatio ^ (20 : ℤ) ≠ 0 := (goldenRatio_zpow_pos 20).ne'
  obtain ⟨hf2, hf3, hf5, hf6, hf8, hf9, hf10, hf11, hf12, hf13, hf15, hf16, hf19, hf20⟩ :
      Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 ∧ Nat.fib 8 = 21 ∧
        Nat.fib 9 = 34 ∧ Nat.fib 10 = 55 ∧ Nat.fib 11 = 89 ∧ Nat.fib 12 = 144 ∧
        Nat.fib 13 = 233 ∧ Nat.fib 15 = 610 ∧ Nat.fib 16 = 987 ∧ Nat.fib 19 = 4181 ∧
        Nat.fib 20 = 6765 := by decide
  have hpow : ∀ n : ℕ, 1 ≤ n →
      goldenRatio ^ (n : ℤ) = (Nat.fib (n - 1) : ℝ) + (Nat.fib n : ℝ) * goldenRatio :=
    fun n hn ↦ by rw [zpow_natCast]; exact goldenRatio_pow_eq_fib_add hn
  have hmul : goldenRatio ^ (20 : ℤ) *
      (goldenRatio ^ (-4 : ℤ) + goldenRatio ^ (-7 : ℤ) + goldenRatio ^ (-9 : ℤ) +
        goldenRatio ^ (-11 : ℤ) + goldenRatio ^ (-14 : ℤ) + goldenRatio ^ (-17 : ℤ)) =
      goldenRatio ^ ((16 : ℕ) : ℤ) + goldenRatio ^ ((13 : ℕ) : ℤ) +
        goldenRatio ^ ((11 : ℕ) : ℤ) + goldenRatio ^ ((9 : ℕ) : ℤ) +
        goldenRatio ^ ((6 : ℕ) : ℤ) + goldenRatio ^ ((3 : ℕ) : ℤ) := by
    simp only [mul_add, ← zpow_add₀ goldenRatio_ne_zero]; norm_num
  have h5 : 5 * (goldenRatio ^ (20 : ℤ) *
      (goldenRatio ^ (-4 : ℤ) + goldenRatio ^ (-7 : ℤ) + goldenRatio ^ (-9 : ℤ) +
        goldenRatio ^ (-11 : ℤ) + goldenRatio ^ (-14 : ℤ) + goldenRatio ^ (-17 : ℤ))) =
      goldenRatio ^ ((20 : ℕ) : ℤ) - 1 := by
    rw [hmul, hpow 16 (by decide), hpow 13 (by decide), hpow 11 (by decide), hpow 9 (by decide),
      hpow 6 (by decide), hpow 3 (by decide), hpow 20 (by decide)]
    simp only [Nat.reduceSub, hf2, hf3, hf5, hf6, hf8, hf9, hf10, hf11, hf12, hf13, hf15, hf16,
      hf19, hf20]; norm_num; ring
  have hinv : goldenRatio ^ (20 : ℤ) * (1 - goldenRatio ^ (-20 : ℤ)) =
      goldenRatio ^ ((20 : ℕ) : ℤ) - 1 := by
    rw [mul_sub, mul_one, ← zpow_add₀ goldenRatio_ne_zero]; norm_num
  apply mul_left_cancel₀ h20_ne; linarith

private theorem sum_oneFifthBlock (i : ℕ) :
    (∑ k ∈ oneFifthBlock i, goldenRatio ^ k) =
      ((1 - goldenRatio ^ (-20 : ℤ)) / 5) * (goldenRatio ^ (-20 : ℤ)) ^ i := by
  have heq : oneFifthBlock i =
      ({-4, -7, -9, -11, -14, -17} : Finset ℤ).image (fun s ↦ -20 * (i : ℤ) + s) := by
    ext k
    simp only [mem_oneFifthBlock_iff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, by rintro ⟨s, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> omega⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨-4, Or.inl rfl, by ring⟩
    · exact ⟨-7, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨-9, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
    · exact ⟨-11, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
    · exact ⟨-14, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ring⟩
    · exact ⟨-17, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by ring⟩
  rw [heq, Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hpow : goldenRatio ^ (-20 * (i : ℤ)) = (goldenRatio ^ (-20 : ℤ)) ^ i := by
    rw [← zpow_natCast (goldenRatio ^ (-20 : ℤ)) i, ← zpow_mul]
  calc goldenRatio ^ (-20 * (i : ℤ) + -4) + (goldenRatio ^ (-20 * (i : ℤ) + -7) +
        (goldenRatio ^ (-20 * (i : ℤ) + -9) + (goldenRatio ^ (-20 * (i : ℤ) + -11) +
          (goldenRatio ^ (-20 * (i : ℤ) + -14) + goldenRatio ^ (-20 * (i : ℤ) + -17)))))
      = goldenRatio ^ (-20 * (i : ℤ)) *
          (goldenRatio ^ (-4 : ℤ) + goldenRatio ^ (-7 : ℤ) + goldenRatio ^ (-9 : ℤ) +
            goldenRatio ^ (-11 : ℤ) + goldenRatio ^ (-14 : ℤ) + goldenRatio ^ (-17 : ℤ)) := by
        simp only [zpow_add₀ goldenRatio_ne_zero]; ring
    _ = ((1 - goldenRatio ^ (-20 : ℤ)) / 5) * (goldenRatio ^ (-20 : ℤ)) ^ i := by
        rw [oneFifth_block_zero_sum, hpow, mul_comm]

/-- The canonical Rényi exponent support set of `1 / 5` is the periodic union
`⋃ i : ℕ, {-20 * i - 4, -20 * i - 7, -20 * i - 9, -20 * i - 11, -20 * i - 14, -20 * i - 17}`. -/
theorem renyiGoldenSupport_one_fifth :
    renyiGoldenSupport (1 / 5 : ℝ) =
      ⋃ i : ℕ, {-20 * (i : ℤ) - 4, -20 * (i : ℤ) - 7, -20 * (i : ℤ) - 9,
        -20 * (i : ℤ) - 11, -20 * (i : ℤ) - 14, -20 * (i : ℤ) - 17} := by
  classical
  let e : ℤ → Fin 2 := fun k ↦ if k ∈ oneFifthSupport then 1 else 0
  have hadm : IsAdmissibleGoldenDigits e := by
    refine ⟨⟨-4, ?_⟩, ?_, ?_⟩
    · intro k hk
      have hnot : k ∉ oneFifthSupport := by
        simp only [oneFifthSupport, Set.mem_iUnion, Finset.mem_coe, mem_oneFifthBlock_iff]
        rintro ⟨i, h⟩; omega
      exact ite_eq_right fun h ↦ (hnot h).elim
    · intro k hk
      have hmem : k ∈ oneFifthSupport := by by_contra hnot; simp [e, hnot] at hk
      have hnot : k - 1 ∉ oneFifthSupport := by
        simp only [oneFifthSupport, Set.mem_iUnion, Finset.mem_coe, mem_oneFifthBlock_iff] at hmem ⊢
        rintro ⟨i₂, h₂⟩; obtain ⟨i₁, h₁⟩ := hmem; omega
      exact ite_eq_right fun h ↦ (hnot h).elim
    · rintro ⟨j, hj⟩
      let i : ℕ := j.natAbs + 1
      have hle : -20 * (i : ℤ) - 19 ≤ j := by dsimp only [i]; omega
      have hnot_blk : ∀ c : ℤ, c = 18 ∨ c = 19 → -20 * (i : ℤ) - c ∉ oneFifthSupport := by
        intro c _
        simp only [oneFifthSupport, Set.mem_iUnion, Finset.mem_coe, mem_oneFifthBlock_iff]
        rintro ⟨i', h⟩; omega
      let d : ℕ := (j - (-20 * (i : ℤ) - 19)).toNat
      have hd_cast : (d : ℤ) = j - (-20 * (i : ℤ) - 19) := Int.toNat_of_nonneg (by omega)
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm_cast : (d : ℤ) = 2 * (m : ℤ) := by omega
        have hidx : j - 2 * (m : ℤ) = -20 * (i : ℤ) - 19 := by
          ring_nf at hd_cast hm_cast ⊢; linarith
        have h0 := (hj m).1; rw [hidx] at h0
        exact absurd (h0.symm.trans (ite_eq_right fun h ↦ (hnot_blk 19 (Or.inr rfl) h).elim))
          (by decide)
      · have hm_cast : (d : ℤ) = 2 * (m : ℤ) + 1 := by omega
        have hidx : j - 2 * (m : ℤ) = -20 * (i : ℤ) - 18 := by
          ring_nf at hd_cast hm_cast ⊢; linarith
        have h0 := (hj m).1; rw [hidx] at h0
        exact absurd (h0.symm.trans (ite_eq_right fun h ↦ (hnot_blk 18 (Or.inl rfl) h).elim))
          (by decide)
  let F : ℕ → Finset ℤ := fun N ↦ (Finset.range N).biUnion oneFifthBlock
  have hF_sum : ∀ N : ℕ, (∑ k ∈ F N, (e k : ℝ) * goldenRatio ^ k) =
      ∑ i ∈ Finset.range N,
        ((1 - goldenRatio ^ (-20 : ℤ)) / 5) * (goldenRatio ^ (-20 : ℤ)) ^ i := by
    intro N; rw [Finset.sum_biUnion (fun i _ j _ hij ↦ oneFifthBlock_pairwise_disjoint hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sum_oneFifthBlock i]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmem : k ∈ oneFifthSupport := Set.mem_iUnion.mpr ⟨i, hk⟩; simp [e, hmem]
  have hr0 : 0 ≤ goldenRatio ^ (-20 : ℤ) := (goldenRatio_zpow_pos (-20)).le
  have hr1 : goldenRatio ^ (-20 : ℤ) < 1 := by
    simpa using goldenRatio_zpow_strictMono (show (-20 : ℤ) < 0 by decide)
  have hne : 1 - goldenRatio ^ (-20 : ℤ) ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hval : ((1 - goldenRatio ^ (-20 : ℤ)) / 5) * (1 - goldenRatio ^ (-20 : ℤ))⁻¹ =
      (1 / 5 : ℝ) := by rw [div_mul_eq_mul_div, mul_inv_cancel₀ hne]
  have hgeom : Filter.Tendsto (fun N : ℕ ↦
      ∑ i ∈ Finset.range N, ((1 - goldenRatio ^ (-20 : ℤ)) / 5) * (goldenRatio ^ (-20 : ℤ)) ^ i)
      Filter.atTop (nhds (1 / 5 : ℝ)) := by
    have hs := ((hasSum_geometric_of_lt_one hr0 hr1).mul_left
      ((1 - goldenRatio ^ (-20 : ℤ)) / 5)).tendsto_sum_nat
    rwa [hval] at hs
  have heval : goldenDigitsEval e = (1 / 5 : ℝ) := by
    apply le_antisymm
    · refine hadm.summable.tsum_le_of_sum_le fun G ↦ ?_
      let N : ℕ := G.sup (fun k ↦ (-k).toNat + 1)
      have hsub : G.filter (fun k ↦ k ∈ oneFifthSupport) ⊆ F N := by
        intro k hk; simp only [Finset.mem_filter] at hk
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hk.2
        simp only [F, Finset.mem_biUnion, Finset.mem_range]
        refine ⟨i, ?_, hi⟩
        have hleN : (-k).toNat + 1 ≤ N := Finset.le_sup (f := fun k : ℤ ↦ (-k).toNat + 1) hk.1
        rw [Finset.mem_coe, mem_oneFifthBlock_iff] at hi; omega
      have hle1 : (∑ k ∈ G, (e k : ℝ) * goldenRatio ^ k) ≤
          ∑ k ∈ F N, (e k : ℝ) * goldenRatio ^ k := by
        rw [← Finset.sum_filter_add_sum_filter_not G (fun k ↦ k ∈ oneFifthSupport)]
        have hzero : (∑ k ∈ G.filter (fun k ↦ k ∉ oneFifthSupport),
            (e k : ℝ) * goldenRatio ^ k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp only [Finset.mem_filter] at hk; simp [e, hk.2]
        rw [hzero, add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
      have hle2 : (∑ k ∈ F N, (e k : ℝ) * goldenRatio ^ k) ≤ (1 / 5 : ℝ) := by
        rw [hF_sum N]
        have hsum_i := ((summable_geometric_of_lt_one hr0 hr1).mul_left
          ((1 - goldenRatio ^ (-20 : ℤ)) / 5))
        have htsum_eq := ((hasSum_geometric_of_lt_one hr0 hr1).mul_left
          ((1 - goldenRatio ^ (-20 : ℤ)) / 5)).tsum_eq
        rw [hval] at htsum_eq; rw [← htsum_eq]
        exact hsum_i.sum_le_tsum (Finset.range N) fun i _ ↦ by
          have : 0 ≤ (1 - goldenRatio ^ (-20 : ℤ)) / 5 := by linarith
          positivity
      exact hle1.trans hle2
    · refine le_of_tendsto' hgeom fun N ↦ ?_
      rw [← hF_sum N]; exact hadm.summable.sum_le_tsum (F N) fun k _ ↦ by positivity
  have hdig : renyiGoldenDigits (1 / 5 : ℝ) = e :=
    renyiGoldenDigits_eq_of_isRenyiGoldenExpansion ⟨hadm, heval⟩
  have hsupp : renyiGoldenSupport (1 / 5 : ℝ) = oneFifthSupport := by
    rw [renyiGoldenSupport, hdig]; ext k; simp [e]
  rw [hsupp]; simp [oneFifthSupport, oneFifthBlock]

/-- The canonical Rényi exponent support set of `1 / 5` is infinite. -/
theorem infinite_renyiGoldenSupport_one_fifth :
    (renyiGoldenSupport (1 / 5 : ℝ)).Infinite := by
  rw [renyiGoldenSupport_one_fifth]
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ ↦ -20 * (i : ℤ) - 4)
    (fun a b hab ↦ by dsimp only at hab; omega) fun i ↦ ?_
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_insert _ _⟩

end PaperLib.Real
