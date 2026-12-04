module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Top Order-Statistic Densities and Conditional Disintegrations

This module develops finite-sample order-statistic chamber decompositions, densities for the top
one and top two order statistics, and exact conditional disintegrations of the remaining entries
given the maximum or the top two order statistics of an atomless i.i.d. sample.

1. **Index deletion and canonical maximizers**:
   `PaperLib.ProbabilityTheory.withoutIndex` and `PaperLib.ProbabilityTheory.withoutTwoIndices`
   remove one or two coordinates from a finite tuple in increasing order of the remaining indices,
   while `PaperLib.ProbabilityTheory.firstMaxFin` and `PaperLib.ProbabilityTheory.secondMaxFin`
   choose the smallest indices attaining the maximum and second-maximum values, with measurability
   and exact order-statistic identities.
2. **Atomless chamber disintegration and Lebesgue densities**:
   For an atomless finite product measure `(Measure.pi fun _ ↦ μ)`, ties are null and the
   `(n + 1)` (resp. `(n + 2) * (n + 1)`) strict-order chambers contribute identically via
   `MeasurableEquiv.piFinSuccAbove`. Integrating out the remaining coordinates yields the
   pushforward density formulas `maxOrderStatPDFReal` and `topTwoOrderStatPDFReal` on `ℝ`, and
   conditioning gives real Bochner integral disintegrations against `cond μ (Set.Iic x₀)` and
   `cond μ (Set.Iic x₁)`.
3. **Uniform non-vacuity witness**:
   Explicit evaluation of `maxOrderStatPDFReal`, `topTwoOrderStatPDFReal`, and the corresponding
   pushforward laws for three i.i.d. `uniformMeasure 0 1` samples.

## Main definitions

* `PaperLib.ProbabilityTheory.withoutIndex`: delete one entry from a finite tuple via
  `Fin.succAbove`.
* `PaperLib.ProbabilityTheory.withoutTwoIndices`: delete two distinct entries from a finite tuple
  in increasing order of the remaining indices.
* `PaperLib.ProbabilityTheory.firstMaxFin`: canonical smallest index attaining the maximum of a
  nonempty finite tuple.
* `PaperLib.ProbabilityTheory.secondMaxFin`: canonical smallest index distinct from `firstMaxFin`
  attaining the second largest entry of a tuple of length at least two.
* `PaperLib.ProbabilityTheory.maxOrderStatPDFReal`: marginal density formula
  `n * F(x₀) ^ (n - 1) * f(x₀)`.
* `PaperLib.ProbabilityTheory.topTwoOrderStatPDFReal`: joint density formula
  `n * (n - 1) * f(x₀) * f(x₁) * F(x₁) ^ (n - 2)` on `x₁ < x₀`.

## Main results

* `PaperLib.ProbabilityTheory.lintegral_max_and_rest_pi_eq`,
  `PaperLib.ProbabilityTheory.lintegral_max_pi_eq`: extended-real chamber disintegration given the
  maximum and marginal integral identity for the maximum order statistic.
* `PaperLib.ProbabilityTheory.map_max_orderStatistic_pi_eq_withDensity`: Lebesgue density of the
  maximum order statistic on `ℝ`.
* `PaperLib.ProbabilityTheory.integral_max_and_cond_rest_pi_eq`: Bochner conditional
  disintegration of the remaining coordinates given the maximum.
* `PaperLib.ProbabilityTheory.lintegral_topTwo_and_rest_pi_eq`: extended-real chamber
  disintegration given the top two order statistics.
* `PaperLib.ProbabilityTheory.map_topTwo_orderStatistic_pi_eq_withDensity`: joint Lebesgue density
  of the top two order statistics `(X_{(n+2)}, X_{(n+1)})` on `ℝ × ℝ`.
* `PaperLib.ProbabilityTheory.integral_topTwo_and_cond_rest_pi_eq`: Bochner conditional
  disintegration of the remaining coordinates given the top two order statistics.

## References

* H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., Wiley, 2003, §2.1–2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Tuple Index Deletion and Canonical Maximizers -/

section IndexOps

/-- Delete the entry at index `k` from a tuple `x : Fin (n + 1) → α`, returning an `n`-tuple
indexed via `k.succAbove`. -/
def withoutIndex {α : Type*} {n : ℕ} (k : Fin (n + 1)) (x : Fin (n + 1) → α) : Fin n → α :=
  fun j ↦ x (k.succAbove j)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.withoutIndex`. -/
theorem withoutIndex_def {α : Type*} {n : ℕ} (k : Fin (n + 1)) (x : Fin (n + 1) → α) :
    withoutIndex k x = fun j ↦ x (k.succAbove j) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.withoutIndex`. -/
@[simp, grind =]
theorem withoutIndex_apply {α : Type*} {n : ℕ} (k : Fin (n + 1)) (x : Fin (n + 1) → α)
    (j : Fin n) :
    withoutIndex k x j = x (k.succAbove j) :=
  (rfl)

/-- Deleting a fixed coordinate is measurable on the product space. -/
@[fun_prop]
theorem measurable_withoutIndex {α : Type*} [MeasurableSpace α] {n : ℕ} (k : Fin (n + 1)) :
    Measurable (withoutIndex (α := α) (n := n) k) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k.succAbove j)

private lemma card_univ_erase_erase {n : ℕ} {k₁ k₂ : Fin (n + 2)} (hk : k₁ ≠ k₂) :
    ((Finset.univ.erase k₁).erase k₂).card = n := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_fin]
  omega

/-- Delete two distinct indices `k₁ ≠ k₂` from a tuple `x : Fin (n + 2) → α`, indexing the
remaining `n` entries in strictly increasing order of the original indices. -/
def withoutTwoIndices {α : Type*} {n : ℕ} (k₁ k₂ : Fin (n + 2)) (hk : k₁ ≠ k₂)
    (x : Fin (n + 2) → α) : Fin n → α :=
  fun j ↦ x (((Finset.univ.erase k₁).erase k₂).orderEmbOfFin
    (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_fin]
      omega) j)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.withoutTwoIndices`. -/
theorem withoutTwoIndices_def {α : Type*} {n : ℕ} (k₁ k₂ : Fin (n + 2)) (hk : k₁ ≠ k₂)
    (x : Fin (n + 2) → α) :
    withoutTwoIndices k₁ k₂ hk x =
      fun j ↦ x (((Finset.univ.erase k₁).erase k₂).orderEmbOfFin
        (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₂⟩),
            Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_fin]
          omega) j) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.withoutTwoIndices`. -/
@[simp, grind =]
theorem withoutTwoIndices_apply {α : Type*} {n : ℕ} (k₁ k₂ : Fin (n + 2)) (hk : k₁ ≠ k₂)
    (x : Fin (n + 2) → α) (j : Fin n) :
    withoutTwoIndices k₁ k₂ hk x j =
      x (((Finset.univ.erase k₁).erase k₂).orderEmbOfFin
        (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₂⟩),
            Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_fin]
          omega) j) :=
  (rfl)

/-- Deleting `k₁` and `k₁.succAbove i` equals deleting `k₁` and then deleting `i`. -/
theorem withoutTwoIndices_succAbove {α : Type*} {n : ℕ} (k₁ : Fin (n + 2)) (i : Fin (n + 1))
    (x : Fin (n + 2) → α) :
    withoutTwoIndices k₁ (k₁.succAbove i) (Fin.succAbove_ne k₁ i).symm x =
      withoutIndex i (withoutIndex k₁ x) := by
  have hk : k₁ ≠ k₁.succAbove i := (Fin.succAbove_ne k₁ i).symm
  have hemb :
      ((Finset.univ.erase k₁).erase (k₁.succAbove i)).orderEmbOfFin (card_univ_erase_erase hk) =
        OrderEmbedding.ofStrictMono (fun j ↦ k₁.succAbove (i.succAbove j))
          ((Fin.strictMono_succAbove k₁).comp (Fin.strictMono_succAbove i)) := by
    refine (Finset.orderEmbOfFin_unique' (card_univ_erase_erase hk) fun j ↦ ?_).symm
    refine Finset.mem_erase.mpr
      ⟨?_, Finset.mem_erase.mpr ⟨Fin.succAbove_ne k₁ _, Finset.mem_univ _⟩⟩
    exact (Fin.strictMono_succAbove k₁).injective.ne (Fin.succAbove_ne i j)
  funext j
  rw [withoutTwoIndices_apply, withoutIndex_apply, withoutIndex_apply]
  exact congrArg (fun (e : Fin n ↪o Fin (n + 2)) ↦ x (e j)) hemb

/-- Deleting two distinct indices is symmetric in the two indices. -/
theorem withoutTwoIndices_swap {α : Type*} {n : ℕ} (k₁ k₂ : Fin (n + 2)) (hk : k₁ ≠ k₂)
    (x : Fin (n + 2) → α) :
    withoutTwoIndices k₁ k₂ hk x = withoutTwoIndices k₂ k₁ hk.symm x := by
  have hemb :
      ((Finset.univ.erase k₁).erase k₂).orderEmbOfFin (card_univ_erase_erase hk) =
        ((Finset.univ.erase k₂).erase k₁).orderEmbOfFin (card_univ_erase_erase hk.symm) := by
    refine (Finset.orderEmbOfFin_unique' (card_univ_erase_erase hk) fun j ↦ ?_).symm
    have hj := Finset.orderEmbOfFin_mem ((Finset.univ.erase k₂).erase k₁)
      (card_univ_erase_erase hk.symm) j
    rw [Finset.mem_erase, Finset.mem_erase] at hj ⊢
    exact ⟨hj.2.1, hj.1, hj.2.2⟩
  funext j
  rw [withoutTwoIndices_apply, withoutTwoIndices_apply]
  exact congrArg (fun (e : Fin n ↪o Fin (n + 2)) ↦ x (e j)) hemb

/-- Deleting two fixed distinct coordinates is measurable on the product space. -/
@[fun_prop]
theorem measurable_withoutTwoIndices {α : Type*} [MeasurableSpace α] {n : ℕ}
    (k₁ k₂ : Fin (n + 2)) (hk : k₁ ≠ k₂) :
    Measurable (withoutTwoIndices (α := α) (n := n) k₁ k₂ hk) :=
  measurable_pi_iff.mpr fun j ↦ by
    simpa only [withoutTwoIndices_def] using measurable_pi_apply _

section MaxIndices

variable {α : Type*} [LinearOrder α]

/-- Canonical smallest index in `Fin (n + 1)` attaining the maximum of `x : Fin (n + 1) → α`. -/
noncomputable def firstMaxFin {n : ℕ} (x : Fin (n + 1) → α) : Fin (n + 1) :=
  @Fin.find (n + 1) (fun k : Fin (n + 1) ↦ ∀ j : Fin (n + 1), x j ≤ x k)
    (Classical.decPred _)
    (by
      obtain ⟨k, -, hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
      exact ⟨k, fun j ↦ hmax j (Finset.mem_univ j)⟩)

/-- Unfolding of `PaperLib.ProbabilityTheory.firstMaxFin` via `Fin.find`. -/
theorem firstMaxFin_def {n : ℕ} (x : Fin (n + 1) → α) :
    firstMaxFin x =
      @Fin.find (n + 1) (fun k : Fin (n + 1) ↦ ∀ j : Fin (n + 1), x j ≤ x k)
        (Classical.decPred _)
        (by
          obtain ⟨k, -, hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
          exact ⟨k, fun j ↦ hmax j (Finset.mem_univ j)⟩) :=
  (rfl)

/-- Every entry of `x` is bounded above by `x (firstMaxFin x)`. -/
theorem le_firstMaxFin {n : ℕ} (x : Fin (n + 1) → α) (j : Fin (n + 1)) :
    x j ≤ x (firstMaxFin x) :=
  (@Fin.find_spec (n + 1) (fun k : Fin (n + 1) ↦ ∀ i : Fin (n + 1), x i ≤ x k)
    (Classical.decPred _)
    (by
      obtain ⟨k, -, hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
      exact ⟨k, fun i ↦ hmax i (Finset.mem_univ i)⟩)) j

/-- Evaluating `x` at `firstMaxFin x` yields the maximum order statistic. -/
theorem apply_firstMaxFin {n : ℕ} (x : Fin (n + 1) → α) :
    x (firstMaxFin x) = orderStatistic (Fin.last n) x := by
  rw [orderStatistic_last]
  exact le_antisymm
    (Finset.le_sup' x (Finset.mem_univ (firstMaxFin x)))
    (Finset.sup'_le _ _ fun j _ ↦ le_firstMaxFin x j)

/-- Any index strictly preceding `firstMaxFin x` takes a strictly smaller value. -/
theorem lt_apply_firstMaxFin_of_lt {n : ℕ} (x : Fin (n + 1) → α) {j : Fin (n + 1)}
    (hj : j < firstMaxFin x) :
    x j < x (firstMaxFin x) := by
  have hnot : ¬ ∀ i : Fin (n + 1), x i ≤ x j :=
    @Fin.find_min (n + 1) (fun k : Fin (n + 1) ↦ ∀ i : Fin (n + 1), x i ≤ x k)
      (Classical.decPred _) _ j hj
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact hi.trans_le (le_firstMaxFin x i)

/-- Characterization of `firstMaxFin x = k`: `k` attains the maximum and no smaller index does. -/
theorem firstMaxFin_eq_iff {n : ℕ} (x : Fin (n + 1) → α) (k : Fin (n + 1)) :
    firstMaxFin x = k ↔ (∀ j : Fin (n + 1), x j ≤ x k) ∧ ∀ j < k, x j < x k := by
  constructor
  · rintro rfl
    exact ⟨le_firstMaxFin x, fun j hj ↦ lt_apply_firstMaxFin_of_lt x hj⟩
  · rintro ⟨hle, hlt⟩
    rcases lt_trichotomy (firstMaxFin x) k with hmk | rfl | hkm
    · exact absurd (le_firstMaxFin x k) (not_le_of_gt (hlt (firstMaxFin x) hmk))
    · rfl
    · exact absurd hle (@Fin.find_min (n + 1) (fun m : Fin (n + 1) ↦ ∀ i, x i ≤ x m)
        (Classical.decPred _) _ k hkm)

private lemma chamber_mem_iff_firstMaxFin {n : ℕ} (k : Fin (n + 1)) (x : Fin (n + 1) → α)
    (hx : ∀ j : Fin n, x (k.succAbove j) < x k) :
    firstMaxFin x = k := by
  rw [firstMaxFin_eq_iff]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hik : i = k
    · subst hik; exact le_rfl
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      exact (hx j).le
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi.ne
    exact hx j

/-- `firstMaxFin` is measurable under the Borel/open-order measurable structure. -/
@[fun_prop]
theorem measurable_firstMaxFin [TopologicalSpace α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {n : ℕ} :
    Measurable (firstMaxFin (α := α) (n := n)) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : firstMaxFin (α := α) (n := n) ⁻¹' {k} =
      (⋂ j : Fin (n + 1), {x : Fin (n + 1) → α | x j ≤ x k}) ∩
        ⋂ (j : Fin (n + 1)) (_ : j < k), {x : Fin (n + 1) → α | x j < x k} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, firstMaxFin_eq_iff, mem_inter_iff, mem_iInter,
      mem_ofPred_eq]
  rw [hpre]
  refine (MeasurableSet.iInter fun j ↦
    measurableSet_le (measurable_pi_apply j) (measurable_pi_apply k)).inter ?_
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply k)

/-- Canonical smallest index distinct from `firstMaxFin x` in `Fin (n + 2)` attaining the
second largest value of `x : Fin (n + 2) → α`. -/
noncomputable def secondMaxFin {n : ℕ} (x : Fin (n + 2) → α) : Fin (n + 2) :=
  @Fin.find (n + 2)
    (fun k : Fin (n + 2) ↦
      k ≠ firstMaxFin x ∧ ∀ j : Fin (n + 2), j ≠ firstMaxFin x → x j ≤ x k)
    (Classical.decPred _)
    (by
      have hne : (Finset.univ.erase (firstMaxFin x)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ x hne
      rw [Finset.mem_erase] at hk
      exact ⟨k, hk.1, fun j hj ↦ hmax j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩)

/-- Unfolding of `PaperLib.ProbabilityTheory.secondMaxFin` via `Fin.find`. -/
theorem secondMaxFin_def {n : ℕ} (x : Fin (n + 2) → α) :
    secondMaxFin x =
      @Fin.find (n + 2)
        (fun k : Fin (n + 2) ↦
          k ≠ firstMaxFin x ∧ ∀ j : Fin (n + 2), j ≠ firstMaxFin x → x j ≤ x k)
        (Classical.decPred _)
        (by
          have hne : (Finset.univ.erase (firstMaxFin x)).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
            omega
          obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ x hne
          rw [Finset.mem_erase] at hk
          exact ⟨k, hk.1, fun j hj ↦ hmax j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩) :=
  (rfl)

/-- `secondMaxFin x` is distinct from `firstMaxFin x`. -/
theorem secondMaxFin_ne_firstMaxFin {n : ℕ} (x : Fin (n + 2) → α) :
    secondMaxFin x ≠ firstMaxFin x :=
  (@Fin.find_spec (n + 2)
    (fun k : Fin (n + 2) ↦
      k ≠ firstMaxFin x ∧ ∀ j : Fin (n + 2), j ≠ firstMaxFin x → x j ≤ x k)
    (Classical.decPred _) _).1

/-- Every entry other than `firstMaxFin x` is bounded above by `x (secondMaxFin x)`. -/
theorem le_secondMaxFin {n : ℕ} {x : Fin (n + 2) → α} {j : Fin (n + 2)}
    (hj : j ≠ firstMaxFin x) :
    x j ≤ x (secondMaxFin x) :=
  (@Fin.find_spec (n + 2)
    (fun k : Fin (n + 2) ↦
      k ≠ firstMaxFin x ∧ ∀ i : Fin (n + 2), i ≠ firstMaxFin x → x i ≤ x k)
    (Classical.decPred _) _).2 j hj

/-- Evaluating `x` at `secondMaxFin x` yields the second largest order statistic. -/
theorem apply_secondMaxFin {n : ℕ} (x : Fin (n + 2) → α) :
    x (secondMaxFin x) = orderStatistic (Fin.castSucc (Fin.last n)) x := by
  refine le_antisymm ?_ ?_
  · refine le_of_not_gt fun hlt ↦ ?_
    have hcard : n < (Finset.univ.filter fun i : Fin (n + 2) ↦
        x i ≤ orderStatistic (Fin.castSucc (Fin.last n)) x).card := by
      simpa [Fin.val_castSucc, Fin.val_last] using
        (orderStatistic_le_iff (Fin.castSucc (Fin.last n)) x
          (orderStatistic (Fin.castSucc (Fin.last n)) x)).mp le_rfl
    have hsub : Finset.univ.filter (fun i : Fin (n + 2) ↦
        x i ≤ orderStatistic (Fin.castSucc (Fin.last n)) x) ⊆
        (Finset.univ.erase (firstMaxFin x)).erase (secondMaxFin x) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩⟩
      · rintro rfl
        exact not_le_of_gt hlt hi.2
      · rintro rfl
        exact not_le_of_gt (hlt.trans_le (le_firstMaxFin x (secondMaxFin x))) hi.2
    have hle_card := (Finset.card_le_card hsub).trans_eq
      (card_univ_erase_erase (secondMaxFin_ne_firstMaxFin x).symm)
    omega
  · rw [orderStatistic_le_iff]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hsub : Finset.univ.erase (firstMaxFin x) ⊆
        Finset.univ.filter (fun i : Fin (n + 2) ↦ x i ≤ x (secondMaxFin x)) := by
      intro i hi
      rw [Finset.mem_erase] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_secondMaxFin hi.1⟩
    have hcard : (Finset.univ.erase (firstMaxFin x)).card = n + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    exact lt_of_lt_of_le (Nat.lt_succ_self n) (hcard.symm.le.trans (Finset.card_le_card hsub))

/-- `secondMaxFin x` is obtained by finding `firstMaxFin` after deleting `firstMaxFin x` and
lifting back via `Fin.succAbove`. -/
theorem secondMaxFin_eq_succAbove_firstMaxFin {n : ℕ} (x : Fin (n + 2) → α) :
    secondMaxFin x =
      (firstMaxFin x).succAbove (firstMaxFin (withoutIndex (firstMaxFin x) x)) := by
  let k₁ := firstMaxFin x
  let i := firstMaxFin (withoutIndex k₁ x)
  let cand := k₁.succAbove i
  have hcand_ne : cand ≠ k₁ := Fin.succAbove_ne k₁ i
  have hcand_le : ∀ j : Fin (n + 2), j ≠ k₁ → x j ≤ x cand := by
    intro j hj
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [cand, withoutIndex_apply] using le_firstMaxFin (withoutIndex k₁ x) j'
  rcases lt_trichotomy (secondMaxFin x) cand with hlt | heq | hgt
  · have hm_ne : secondMaxFin x ≠ k₁ := secondMaxFin_ne_firstMaxFin x
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hm_ne
    have hj'_lt : j' < i := by
      rw [← (Fin.strictMono_succAbove k₁).lt_iff_lt]
      simpa only [hj'] using hlt
    have hstrict : x (k₁.succAbove j') < x cand := by
      simpa only [cand, withoutIndex_apply] using
        lt_apply_firstMaxFin_of_lt (withoutIndex k₁ x) hj'_lt
    rw [hj'] at hstrict
    exact absurd (le_secondMaxFin hcand_ne) (not_le_of_gt hstrict)
  · exact heq
  · exact absurd ⟨hcand_ne, hcand_le⟩
      (@Fin.find_min (n + 2)
        (fun k : Fin (n + 2) ↦ k ≠ k₁ ∧ ∀ j : Fin (n + 2), j ≠ k₁ → x j ≤ x k)
        (Classical.decPred _) _ cand hgt)

/-- `secondMaxFin` is measurable under the Borel/open-order measurable structure. -/
@[fun_prop]
theorem measurable_secondMaxFin [TopologicalSpace α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {n : ℕ} :
    Measurable (secondMaxFin (α := α) (n := n)) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : secondMaxFin (α := α) (n := n) ⁻¹' {m} =
      ⋃ k₁ : Fin (n + 2),
        {x : Fin (n + 2) → α | firstMaxFin x = k₁} ∩
          {x : Fin (n + 2) → α | k₁.succAbove (firstMaxFin (withoutIndex k₁ x)) = m} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hm
      refine ⟨firstMaxFin x, rfl, ?_⟩
      rw [← secondMaxFin_eq_succAbove_firstMaxFin x, hm]
    · rintro ⟨k₁, hk₁, hm⟩
      rw [secondMaxFin_eq_succAbove_firstMaxFin x, hk₁, hm]
  rw [hpre]
  refine MeasurableSet.iUnion fun k₁ ↦ ?_
  refine (measurable_firstMaxFin (measurableSet_singleton k₁)).inter ?_
  have hk_meas : Measurable fun x : Fin (n + 2) → α ↦
      k₁.succAbove (firstMaxFin (withoutIndex k₁ x)) :=
    (measurable_of_countable k₁.succAbove).comp
      (measurable_firstMaxFin.comp (measurable_withoutIndex k₁))
  exact hk_meas (measurableSet_singleton m)

end MaxIndices

end IndexOps

/-! ### 2. Real-Valued Top Order-Statistic Density Formulas -/

section PDFDefs

/-- Real-valued density formula `n * F(x₀) ^ (n - 1) * f(x₀)` for the maximum order statistic of
`n` i.i.d. real random variables with CDF `F` and density `f`. -/
def maxOrderStatPDFReal (F f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) : ℝ :=
  (n : ℝ) * (F x₀) ^ (n - 1) * f x₀

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.maxOrderStatPDFReal`. -/
theorem maxOrderStatPDFReal_def (F f : ℝ → ℝ) (n : ℕ) :
    maxOrderStatPDFReal F f n = fun x₀ ↦ (n : ℝ) * (F x₀) ^ (n - 1) * f x₀ :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.maxOrderStatPDFReal`. -/
@[simp, grind =]
theorem maxOrderStatPDFReal_apply (F f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    maxOrderStatPDFReal F f n x₀ = (n : ℝ) * (F x₀) ^ (n - 1) * f x₀ :=
  (rfl)

/-- Real-valued joint density formula `n * (n - 1) * f(x₀) * f(x₁) * F(x₁) ^ (n - 2)` on
`x₁ < x₀` for the top two order statistics `(X_{(n)}, X_{(n - 1)})`. -/
def topTwoOrderStatPDFReal (F f : ℝ → ℝ) (n : ℕ) (x₀ x₁ : ℝ) : ℝ :=
  if x₁ < x₀ then (n : ℝ) * ((n : ℝ) - 1) * f x₀ * f x₁ * (F x₁) ^ (n - 2) else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.topTwoOrderStatPDFReal`. -/
theorem topTwoOrderStatPDFReal_def (F f : ℝ → ℝ) (n : ℕ) :
    topTwoOrderStatPDFReal F f n =
      fun x₀ x₁ ↦
        if x₁ < x₀ then (n : ℝ) * ((n : ℝ) - 1) * f x₀ * f x₁ * (F x₁) ^ (n - 2) else 0 :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.topTwoOrderStatPDFReal`. -/
@[simp, grind =]
theorem topTwoOrderStatPDFReal_apply (F f : ℝ → ℝ) (n : ℕ) (x₀ x₁ : ℝ) :
    topTwoOrderStatPDFReal F f n x₀ x₁ =
      if x₁ < x₀ then (n : ℝ) * ((n : ℝ) - 1) * f x₀ * f x₁ * (F x₁) ^ (n - 2) else 0 :=
  (rfl)

end PDFDefs

/-! ### 3. Atomless Chamber Disintegration and Top Order-Statistic Laws -/

section ProdIndicators

variable {α : Type*} [LinearOrder α]

private lemma prod_Iio_indicator_eq_pi (n : ℕ) (t : α) :
    (fun y : Fin n → α ↦ ∏ j : Fin n, (Set.Iio t).indicator (1 : α → ℝ≥0∞) (y j)) =
      (Set.univ.pi fun _ : Fin n ↦ Set.Iio t).indicator 1 := by
  funext y
  by_cases hy : y ∈ Set.univ.pi fun _ : Fin n ↦ Set.Iio t
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    simp only [Set.mem_univ_pi, Set.mem_Iio] at hy
    exact Finset.prod_eq_one fun j _ ↦ by simp [hy j]
  · rw [Set.indicator_of_notMem hy]
    simp only [Set.mem_univ_pi, Set.mem_Iio, not_forall, not_lt] at hy
    obtain ⟨j₀, hj₀⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [not_lt.mpr hj₀])

private lemma prod_Iio_indicator_apply (n : ℕ) (t : α) (y : Fin n → α) :
    (∏ j : Fin n, (Set.Iio t).indicator (1 : α → ℝ≥0∞) (y j)) =
      (Set.univ.pi fun _ : Fin n ↦ Set.Iio t).indicator 1 y :=
  congrFun (prod_Iio_indicator_eq_pi n t) y

private lemma prod_Iic_indicator_apply (n : ℕ) (t : α) (y : Fin n → α) :
    (∏ j : Fin n, (Set.Iic t).indicator (1 : α → ℝ≥0∞) (y j)) =
      (Set.univ.pi fun _ : Fin n ↦ Set.Iic t).indicator 1 y := by
  by_cases hy : y ∈ Set.univ.pi fun _ : Fin n ↦ Set.Iic t
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    simp only [Set.mem_univ_pi, Set.mem_Iic] at hy
    exact Finset.prod_eq_one fun j _ ↦ by simp [hy j]
  · rw [Set.indicator_of_notMem hy]
    simp only [Set.mem_univ_pi, Set.mem_Iic, not_forall, not_le] at hy
    obtain ⟨j₀, hj₀⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [not_le.mpr hj₀])

end ProdIndicators

section ChamberDisintegration

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]

private lemma ae_injective_pi (μ : Measure α) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (m : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m ↦ μ), Function.Injective x := by
  have hne : ∀ i j : Fin m, i ≠ j → ∀ᵐ x ∂(Measure.pi fun _ : Fin m ↦ μ), x i ≠ x j := by
    intro i j hij
    cases m with
    | zero => exact Fin.elim0 i
    | succ k =>
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) i
      have he : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) ↦ μ)
          (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) i
      have hdiag : MeasurableSet {p : α × (Fin k → α) | p.1 = p.2 j'} :=
        measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
      have hset : {x : Fin (k + 1) → α | ¬ x i ≠ x (i.succAbove j')} =
          e ⁻¹' {p : α × (Fin k → α) | p.1 = p.2 j'} := by
        ext x
        simp [e, Fin.removeNth_apply]
      rw [ae_iff, hset, he.measure_preimage hdiag.nullMeasurableSet,
        Measure.prod_apply_symm hdiag]
      simp
  have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin m ↦ μ), ∀ i j : Fin m, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
    · exact (hne i j hij).mono fun _ hx _ ↦ hx
  exact hall.mono fun _ hx ↦ Function.injective_iff_pairwise_ne.mpr hx

private lemma measurable_apply_firstMaxFin {n : ℕ} :
    Measurable (fun x : Fin (n + 1) → α ↦ x (firstMaxFin x)) := by
  intro s hs
  have hpre : (fun x : Fin (n + 1) → α ↦ x (firstMaxFin x)) ⁻¹' s =
      ⋃ k : Fin (n + 1), {x : Fin (n + 1) → α | firstMaxFin x = k} ∩
        ((fun x : Fin (n + 1) → α ↦ x k) ⁻¹' s) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨firstMaxFin x, rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ hk ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (measurable_firstMaxFin (measurableSet_singleton k)).inter (measurable_pi_apply k hs)

private lemma measurable_orderStatistic_last {n : ℕ} :
    Measurable (fun x : Fin (n + 1) → α ↦ orderStatistic (Fin.last n) x) := by
  have heq : (fun x : Fin (n + 1) → α ↦ orderStatistic (Fin.last n) x) =
      fun x ↦ x (firstMaxFin x) :=
    funext fun x ↦ (apply_firstMaxFin x).symm
  rw [heq]
  exact measurable_apply_firstMaxFin

private lemma measurable_withoutIndex_firstMaxFin {n : ℕ} :
    Measurable (fun x : Fin (n + 1) → α ↦ withoutIndex (firstMaxFin x) x) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  intro s hs
  have hpre : (fun x : Fin (n + 1) → α ↦ withoutIndex (firstMaxFin x) x j) ⁻¹' s =
      ⋃ k : Fin (n + 1), {x : Fin (n + 1) → α | firstMaxFin x = k} ∩
        ((fun x : Fin (n + 1) → α ↦ x (k.succAbove j)) ⁻¹' s) := by
    ext x
    simp only [mem_preimage, withoutIndex_apply, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨firstMaxFin x, rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ hk ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (measurable_firstMaxFin (measurableSet_singleton k)).inter
      (measurable_pi_apply (k.succAbove j) hs)

private lemma measurable_apply_secondMaxFin {n : ℕ} :
    Measurable (fun x : Fin (n + 2) → α ↦ x (secondMaxFin x)) := by
  intro s hs
  have hpre : (fun x : Fin (n + 2) → α ↦ x (secondMaxFin x)) ⁻¹' s =
      ⋃ k : Fin (n + 2), {x : Fin (n + 2) → α | secondMaxFin x = k} ∩
        ((fun x : Fin (n + 2) → α ↦ x k) ⁻¹' s) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨secondMaxFin x, rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ hk ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (measurable_secondMaxFin (measurableSet_singleton k)).inter (measurable_pi_apply k hs)

private lemma measurable_orderStatistic_secondLast {n : ℕ} :
    Measurable (fun x : Fin (n + 2) → α ↦ orderStatistic (Fin.castSucc (Fin.last n)) x) := by
  have heq : (fun x : Fin (n + 2) → α ↦ orderStatistic (Fin.castSucc (Fin.last n)) x) =
      fun x ↦ x (secondMaxFin x) :=
    funext fun x ↦ (apply_secondMaxFin x).symm
  rw [heq]
  exact measurable_apply_secondMaxFin

private lemma measurable_withoutTwoIndices_topTwo {n : ℕ} :
    Measurable (fun x : Fin (n + 2) → α ↦
      withoutTwoIndices (firstMaxFin x) (secondMaxFin x)
        (secondMaxFin_ne_firstMaxFin x).symm x) := by
  have heq : (fun x : Fin (n + 2) → α ↦
      withoutTwoIndices (firstMaxFin x) (secondMaxFin x)
        (secondMaxFin_ne_firstMaxFin x).symm x) =
      fun x ↦ withoutIndex (firstMaxFin (withoutIndex (firstMaxFin x) x))
        (withoutIndex (firstMaxFin x) x) := by
    funext x
    have h2 := secondMaxFin_eq_succAbove_firstMaxFin x
    have hw := withoutTwoIndices_succAbove (firstMaxFin x)
      (firstMaxFin (withoutIndex (firstMaxFin x) x)) x
    convert hw using 2
  rw [heq]
  exact measurable_withoutIndex_firstMaxFin.comp measurable_withoutIndex_firstMaxFin

private lemma lintegral_pi_Iio_mul_const (μ : Measure α) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (n : ℕ) (t : α) (c : ℝ≥0∞) :
    ∫⁻ y : Fin n → α, (∏ j : Fin n, (Set.Iio t).indicator 1 (y j)) * c
        ∂(Measure.pi fun _ ↦ μ) =
      c * μ (Set.Iic t) ^ n := by
  have hm : Measurable fun y : Fin n → α ↦
      ∏ j : Fin n, (Set.Iio t).indicator (1 : α → ℝ≥0∞) (y j) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      measurable_const.indicator ((measurable_pi_apply j) measurableSet_Iio)
  rw [lintegral_mul_const c hm, prod_Iio_indicator_eq_pi,
    lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio),
    Measure.pi_pi, Finset.prod_const, Finset.card_fin]
  have hIio : μ (Set.Iio t) = μ (Set.Iic t) :=
    measure_congr (Iio_ae_eq_Iic (μ := μ) (a := t))
  rw [hIio, mul_comm]

/-- **Chamber disintegration for the sample maximum.** Under an atomless finite product measure,
integrating any jointly measurable `ℝ≥0∞`-valued functional of `(X_{(n+1)}, X_{-(argmax)})` equals
`(n + 1)` times the integral where `x₀` is drawn from `μ` and the remaining `n` i.i.d. entries
are restricted strictly below `x₀`. -/
theorem lintegral_max_and_rest_pi_eq (μ : Measure α) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) {g : α → (Fin n → α) → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ x : Fin (n + 1) → α,
        g (orderStatistic (Fin.last n) x) (withoutIndex (firstMaxFin x) x)
        ∂(Measure.pi fun _ ↦ μ) =
      ((n + 1 : ℕ) : ℝ≥0∞) *
        ∫⁻ x₀, ∫⁻ y : Fin n → α,
          (∏ j : Fin n, (Set.Iio x₀).indicator 1 (y j)) * g x₀ y
          ∂(Measure.pi fun _ ↦ μ) ∂μ := by
  let ρ : Measure (Fin (n + 1) → α) := Measure.pi fun _ ↦ μ
  let ρn : Measure (Fin n → α) := Measure.pi fun _ ↦ μ
  let C : Fin (n + 1) → Set (Fin (n + 1) → α) :=
    fun k ↦ {x | ∀ j : Fin n, x (k.succAbove j) < x k}
  have hC (k : Fin (n + 1)) : MeasurableSet (C k) := by
    have hEq : C k = ⋂ j : Fin n, {x : Fin (n + 1) → α | x (k.succAbove j) < x k} := by
      ext x; simp [C]
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt (measurable_pi_apply (k.succAbove j)) (measurable_pi_apply k)
  have hdis : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂) := by
    intro k₁ k₂ hk
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨j₂, rfl⟩ := Fin.exists_succAbove_eq hk.symm
    obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hk
    have hlt₁ : x (k₁.succAbove j₂) < x k₁ := hx₁ j₂
    have hlt₂ : x ((k₁.succAbove j₂).succAbove j₁) < x (k₁.succAbove j₂) := hx₂ j₁
    rw [hj₁] at hlt₂
    exact (hlt₁.trans hlt₂).false
  have hcover : ∀ᵐ x ∂ρ, x ∈ ⋃ k : Fin (n + 1), C k := by
    filter_upwards [ae_injective_pi μ (n + 1)] with x hx
    refine mem_iUnion.mpr ⟨firstMaxFin x, fun j ↦ ?_⟩
    exact lt_of_le_of_ne (le_firstMaxFin x ((firstMaxFin x).succAbove j))
      (hx.ne (Fin.succAbove_ne (firstMaxFin x) j))
  have hpart : ρ = Measure.sum fun k : Fin (n + 1) ↦ ρ.restrict (C k) := by
    rw [← Measure.restrict_iUnion hdis hC, Measure.restrict_eq_self_of_ae_mem hcover]
  let F : (Fin (n + 1) → α) → ℝ≥0∞ :=
    fun x ↦ g (orderStatistic (Fin.last n) x) (withoutIndex (firstMaxFin x) x)
  have hchamber (k : Fin (n + 1)) :
      ∫⁻ x in C k, F x ∂ρ =
        ∫⁻ x₀, ∫⁻ y : Fin n → α,
          (∏ j : Fin n, (Set.Iio x₀).indicator 1 (y j)) * g x₀ y ∂ρn ∂μ := by
    let S : Set (α × (Fin n → α)) := {p | ∀ j : Fin n, p.2 j < p.1}
    have hS : MeasurableSet S := by
      have hEq : S = ⋂ j : Fin n, {p : α × (Fin n → α) | p.2 j < p.1} := by
        ext p; simp [S]
      rw [hEq]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) k
    have he : MeasurePreserving e ρ (μ.prod ρn) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) k
    have hpre : e ⁻¹' S = C k := by
      ext x
      simp [e, S, C, Fin.removeNth_apply]
    have hcongr : ∫⁻ x in C k, F x ∂ρ = ∫⁻ x in C k, g (x k) (withoutIndex k x) ∂ρ := by
      refine setLIntegral_congr_fun (hC k) fun x hx ↦ ?_
      have hmax : firstMaxFin x = k := chamber_mem_iff_firstMaxFin k x hx
      have hval : orderStatistic (Fin.last n) x = x k := by
        rw [← apply_firstMaxFin x, hmax]
      simp only [F, hval, hmax]
    rw [hcongr, ← hpre]
    have hcomp : (fun x ↦ g (x k) (withoutIndex k x)) = fun x ↦ Function.uncurry g (e x) := by
      funext x
      rfl
    rw [hcomp, he.setLIntegral_comp_preimage_emb e.measurableEmbedding (Function.uncurry g) S,
      ← lintegral_indicator hS, lintegral_prod _ (hg.indicator hS).aemeasurable]
    refine lintegral_congr fun x₀ ↦ lintegral_congr fun y ↦ ?_
    by_cases hy : ∀ j : Fin n, y j < x₀
    · have hmem : (x₀, y) ∈ S := hy
      have hprod : (∏ j : Fin n, (Set.Iio x₀).indicator (1 : α → ℝ≥0∞) (y j)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by simp [hy j]
      simp [Set.indicator_of_mem hmem, hprod]
    · have hnot : (x₀, y) ∉ S := hy
      push Not at hy
      obtain ⟨j₀, hj₀⟩ := hy
      have hprod : (∏ j : Fin n, (Set.Iio x₀).indicator (1 : α → ℝ≥0∞) (y j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [not_lt.mpr hj₀])
      simp [Set.indicator_of_notMem hnot, hprod]
  calc
    ∫⁻ x, F x ∂ρ = ∫⁻ x, F x ∂(Measure.sum fun k : Fin (n + 1) ↦ ρ.restrict (C k)) := by
      conv_lhs => rw [hpart]
    _ = ∑' k : Fin (n + 1), ∫⁻ x in C k, F x ∂ρ := lintegral_sum_measure F _
    _ = ∑ k : Fin (n + 1), ∫⁻ x in C k, F x ∂ρ := tsum_fintype _
    _ = ((n + 1 : ℕ) : ℝ≥0∞) *
          ∫⁻ x₀, ∫⁻ y : Fin n → α,
            (∏ j : Fin n, (Set.Iio x₀).indicator 1 (y j)) * g x₀ y ∂ρn ∂μ := by
      simp_rw [hchamber, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Marginal integral identity for the sample maximum.** For any measurable nonnegative
function `h : α → ℝ≥0∞`, integrating `h (orderStatistic (Fin.last n) x)` under an atomless
product measure `μ^⊗(n+1)` equals `(n + 1) * ∫⁻ x₀, h x₀ * μ (Set.Iic x₀) ^ n ∂μ`. -/
theorem lintegral_max_pi_eq (μ : Measure α) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) {h : α → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : Fin (n + 1) → α, h (orderStatistic (Fin.last n) x) ∂(Measure.pi fun _ ↦ μ) =
      ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ x₀, h x₀ * μ (Set.Iic x₀) ^ n ∂μ := by
  let g : α → (Fin n → α) → ℝ≥0∞ := fun x₀ _ ↦ h x₀
  have hg : Measurable (Function.uncurry g) := hh.comp measurable_fst
  rw [lintegral_max_and_rest_pi_eq μ n hg]
  congr 1
  refine lintegral_congr fun x₀ ↦ ?_
  exact lintegral_pi_Iio_mul_const μ n x₀ (h x₀)

private lemma measurable_measure_Iic (μ : Measure α) [IsFiniteMeasure μ] :
    Measurable fun t : α ↦ μ (Set.Iic t) := by
  have heq : (fun t : α ↦ μ (Set.Iic t)) =
      fun t ↦ ∫⁻ y : α, {p : α × α | p.2 ≤ p.1}.indicator 1 (t, y) ∂μ := by
    funext t
    have hsec : Prod.mk t ⁻¹' {p : α × α | p.2 ≤ p.1} = Set.Iic t := by
      ext y; simp
    rw [← lintegral_indicator_one measurableSet_Iic, ← hsec]
    rfl
  rw [heq]
  exact (measurable_const.indicator
    (measurableSet_le measurable_snd measurable_fst)).lintegral_prod_right'

/-- **Lebesgue density of the sample maximum on `ℝ`.** If
`μ = volume.withDensity (ENNReal.ofReal ∘ f)` is a probability measure with measurable density
`f ≥ 0`, then the pushforward law of `orderStatistic (Fin.last n)` under `μ^⊗(n+1)` has density
`maxOrderStatPDFReal (cdf μ) f (n + 1)` with respect to Lebesgue measure. -/
theorem map_max_orderStatistic_pi_eq_withDensity {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map
        (orderStatistic (Fin.last n)) =
      volume.withDensity fun x₀ ↦
        ENNReal.ofReal
          (maxOrderStatPDFReal (cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) f
            (n + 1) x₀) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have : IsProbabilityMeasure μ := hprob
  have : NullSingletonClass μ := inferInstance
  change (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (orderStatistic (Fin.last n)) =
    volume.withDensity fun x₀ ↦ ENNReal.ofReal (maxOrderStatPDFReal (cdf μ) f (n + 1) x₀)
  ext s hs
  conv_lhs =>
    rw [← lintegral_indicator_one hs,
      lintegral_map (f := s.indicator 1) (measurable_const.indicator hs)
        measurable_orderStatistic_last,
      lintegral_max_pi_eq μ n (h := s.indicator 1) (measurable_const.indicator hs)]
  conv_rhs =>
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  have hmul :
      ((n + 1 : ℕ) : ℝ≥0∞) *
          ∫⁻ x₀, s.indicator 1 x₀ * μ (Set.Iic x₀) ^ n ∂μ =
        ∫⁻ x₀, ENNReal.ofReal (f x₀) *
          (s.indicator 1 x₀ * (((n + 1 : ℕ) : ℝ≥0∞) * μ (Set.Iic x₀) ^ n)) ∂volume := by
    have hIic_meas : Measurable fun x₀ : ℝ ↦ μ (Set.Iic x₀) := measurable_measure_Iic μ
    have hind_meas : Measurable fun x₀ : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) x₀ * μ (Set.Iic x₀) ^ n :=
      (measurable_const.indicator hs).mul (hIic_meas.pow_const n)
    have hmul_meas : Measurable fun x₀ : ℝ ↦
        ((n + 1 : ℕ) : ℝ≥0∞) * (s.indicator (1 : ℝ → ℝ≥0∞) x₀ * μ (Set.Iic x₀) ^ n) :=
      measurable_const.mul hind_meas
    rw [← lintegral_const_mul _ hind_meas,
      lintegral_withDensity_eq_lintegral_mul volume hf_meas.ennreal_ofReal hmul_meas]
    refine lintegral_congr fun x₀ ↦ ?_
    dsimp only [Pi.mul_apply]
    ring
  rw [hmul]
  refine lintegral_congr fun x₀ ↦ ?_
  by_cases hx : x₀ ∈ s
  · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul, maxOrderStatPDFReal_apply,
      Nat.add_sub_cancel]
    have hcdf : μ (Set.Iic x₀) = ENNReal.ofReal (cdf μ x₀) := (ofReal_cdf μ x₀).symm
    have hnonneg_n : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
    rw [hcdf, ← ENNReal.ofReal_pow (cdf_nonneg μ x₀) n,
      ← ENNReal.ofReal_natCast (n + 1),
      ← ENNReal.ofReal_mul hnonneg_n,
      ← ENNReal.ofReal_mul (hf_nonneg x₀)]
    congr 1
    push_cast
    ring
  · simp [Set.indicator_of_notMem hx]

private lemma pi_cond_Iic_eq_smul_restrict (μ : Measure α) [IsFiniteMeasure μ]
    (n : ℕ) (t : α) :
    (Measure.pi fun _ : Fin n ↦ cond μ (Set.Iic t)) =
      ((μ (Set.Iic t))⁻¹ ^ n) •
        (Measure.pi fun _ : Fin n ↦ μ).restrict (Set.univ.pi fun _ : Fin n ↦ Set.Iic t) := by
  refine Measure.pi_eq (μ := fun _ : Fin n ↦ cond μ (Set.Iic t)) fun s hs ↦ ?_
  have hinter : (Set.univ.pi s) ∩ (Set.univ.pi fun _ : Fin n ↦ Set.Iic t) =
      Set.univ.pi fun i ↦ Set.Iic t ∩ s i := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Iic, and_comm, forall_and]
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, Measure.pi_pi,
    smul_eq_mul]
  have hpow : (μ (Set.Iic t))⁻¹ ^ n = ∏ _ : Fin n, (μ (Set.Iic t))⁻¹ := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (cond_apply measurableSet_Iic μ (s i)).symm

private lemma lintegral_pi_cond_Iic_eq (μ : Measure α) [IsFiniteMeasure μ]
    (n : ℕ) (t : α) (f : (Fin n → α) → ℝ≥0∞) :
    ∫⁻ y : Fin n → α, f y ∂(Measure.pi fun _ ↦ cond μ (Set.Iic t)) =
      ((μ (Set.Iic t))⁻¹ ^ n) *
        ∫⁻ y : Fin n → α, (∏ j : Fin n, (Set.Iic t).indicator 1 (y j)) * f y
          ∂(Measure.pi fun _ ↦ μ) := by
  rw [pi_cond_Iic_eq_smul_restrict μ n t, lintegral_smul_measure]
  congr 1
  simp_rw [prod_Iic_indicator_apply]
  rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ Set.univ.pi fun _ : Fin n ↦ Set.Iic t
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

private lemma lintegral_pi_cond_Iic_mul_pow (μ : Measure α) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (n : ℕ) (t : α) {f : (Fin n → α) → ℝ≥0∞} (hf : Measurable f) :
    μ (Set.Iic t) ^ n * ∫⁻ y : Fin n → α, f y ∂(Measure.pi fun _ ↦ cond μ (Set.Iic t)) =
      ∫⁻ y : Fin n → α, (∏ j : Fin n, (Set.Iio t).indicator 1 (y j)) * f y
        ∂(Measure.pi fun _ ↦ μ) := by
  rw [lintegral_pi_cond_Iic_eq μ n t f]
  cases n with
  | zero =>
    simp
  | succ m =>
    by_cases h0 : μ (Set.Iic t) = 0
    · have hIio : μ (Set.Iio t) = 0 :=
        (measure_congr (Iio_ae_eq_Iic (μ := μ) (a := t))).trans h0
      have hpow0 : μ (Set.Iic t) ^ (m + 1) = 0 := by simp [h0]
      have hpi0 : (Measure.pi fun _ : Fin (m + 1) ↦ μ)
          (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Iio t) = 0 := by
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_fin, hIio, zero_pow (Nat.succ_ne_zero m)]
      have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ),
          (∏ j : Fin (m + 1), (Set.Iio t).indicator (1 : α → ℝ≥0∞) (y j)) * f y = 0 := by
        have hnot : ∀ᵐ y ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ),
            y ∉ Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Iio t := by
          simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hpi0
        filter_upwards [hnot] with y hy
        simp only [Set.mem_univ_pi, Set.mem_Iio, not_forall, not_lt] at hy
        obtain ⟨j₀, hj₀⟩ := hy
        have hz : (∏ j : Fin (m + 1), (Set.Iio t).indicator (1 : α → ℝ≥0∞) (y j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [not_lt.mpr hj₀])
        rw [hz, zero_mul]
      have hm_meas : Measurable fun y : Fin (m + 1) → α ↦
          (∏ j : Fin (m + 1), (Set.Iio t).indicator (1 : α → ℝ≥0∞) (y j)) * f y :=
        (Finset.measurable_prod Finset.univ fun j _ ↦
          measurable_const.indicator ((measurable_pi_apply j) measurableSet_Iio)).mul hf
      rw [hpow0, zero_mul, eq_comm, lintegral_eq_zero_iff' hm_meas.aemeasurable]
      exact hae
    · have htop : μ (Set.Iic t) ^ (m + 1) ≠ ⊤ := ENNReal.pow_ne_top (measure_ne_top μ _)
      have hne0 : μ (Set.Iic t) ^ (m + 1) ≠ 0 := pow_ne_zero _ h0
      rw [← mul_assoc, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel hne0 htop, one_mul]
      refine lintegral_congr_ae ?_
      have hae_coord : ∀ j : Fin (m + 1), ∀ᵐ y ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ),
          y j ≠ t := by
        intro j
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) j
        have he : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ μ)
            (μ.prod (Measure.pi fun _ : Fin m ↦ μ)) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) j
        have hsing : MeasurableSet ({t} ×ˢ (Set.univ : Set (Fin m → α))) :=
          (measurableSet_singleton t).prod MeasurableSet.univ
        have hpre : {y : Fin (m + 1) → α | ¬ y j ≠ t} =
            e ⁻¹' ({t} ×ˢ (Set.univ : Set (Fin m → α))) := by
          ext y; simp [e]
        rw [ae_iff, hpre, he.measure_preimage hsing.nullMeasurableSet, Measure.prod_prod,
          measure_singleton, zero_mul]
      have hae_all : ∀ᵐ y ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ),
          ∀ j : Fin (m + 1), y j ≠ t := ae_all_iff.mpr hae_coord
      filter_upwards [hae_all] with y hy
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hlt : y j < t
      · simp [hlt, hlt.le]
      · have hnotle : ¬ y j ≤ t := fun hle ↦ hlt (lt_of_le_of_ne hle (hy j))
        simp [hlt, hnotle]

private lemma measurable_lintegral_pi_cond_Iic {β : Type*} [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) {proj : β → α} (hproj : Measurable proj)
    {h : β → (Fin n → α) → ℝ≥0∞} (hh : Measurable (Function.uncurry h)) :
    Measurable fun b : β ↦
      ∫⁻ y : Fin n → α, h b y ∂(Measure.pi fun _ ↦ cond μ (Set.Iic (proj b))) := by
  have heq : (fun b : β ↦
      ∫⁻ y : Fin n → α, h b y ∂(Measure.pi fun _ ↦ cond μ (Set.Iic (proj b)))) =
      fun b ↦ ((μ (Set.Iic (proj b)))⁻¹ ^ n) *
        ∫⁻ y : Fin n → α, (∏ j : Fin n, (Set.Iic (proj b)).indicator 1 (y j)) * h b y
          ∂(Measure.pi fun _ ↦ μ) := by
    funext b
    exact lintegral_pi_cond_Iic_eq μ n (proj b) (h b)
  rw [heq]
  refine (((measurable_measure_Iic μ).comp hproj).inv.pow_const n).mul ?_
  have hprod_meas : Measurable (fun q : β × (Fin n → α) ↦
      (∏ j : Fin n, (Set.Iic (proj q.1)).indicator (1 : α → ℝ≥0∞) (q.2 j)) * h q.1 q.2) := by
    refine (Finset.measurable_prod Finset.univ fun j _ ↦ ?_).mul hh
    have hind : (fun q : β × (Fin n → α) ↦
        (Set.Iic (proj q.1)).indicator (1 : α → ℝ≥0∞) (q.2 j)) =
        {q : β × (Fin n → α) | q.2 j ≤ proj q.1}.indicator 1 := by
      funext q
      by_cases hle : q.2 j ≤ proj q.1 <;> simp [hle]
    rw [hind]
    exact measurable_const.indicator
      (measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
        (hproj.comp measurable_fst))
  exact hprod_meas.lintegral_prod_right'

private lemma integral_disintegration_of_lintegral {Ω β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] {ν : Measure β} [IsFiniteMeasure ν]
    (κ : β → Measure γ) (hκ : ∀ b, κ b Set.univ ≤ 1)
    {T : Ω → β} {R : Ω → γ} (hT : Measurable T) (hR : Measurable R)
    {g : β → γ → ℝ} (hg : Measurable (Function.uncurry g)) {C : ℝ} (hC : ∀ b y, ‖g b y‖ ≤ C)
    (hslice_m : ∀ k : β → γ → ℝ≥0∞, Measurable (Function.uncurry k) →
      Measurable fun b ↦ ∫⁻ y, k b y ∂κ b)
    (hmatch : ∀ k : β → γ → ℝ≥0∞, Measurable (Function.uncurry k) →
      ∫⁻ b, ∫⁻ y, k b y ∂κ b ∂ν = ∫⁻ ω, k (T ω) (R ω) ∂ρ) :
    ∫ ω, g (T ω) (R ω) ∂ρ = ∫ b, (∫ y, g b y ∂κ b) ∂ν := by
  let F : Ω → ℝ := fun ω ↦ g (T ω) (R ω)
  have hF_meas : Measurable F := hg.comp (hT.prodMk hR)
  have hF_int : Integrable F ρ :=
    Integrable.of_bound hF_meas.aestronglyMeasurable C (ae_of_all _ fun _ ↦ hC _ _)
  let hpos : β → γ → ℝ≥0∞ := fun b y ↦ ENNReal.ofReal (g b y)
  let hneg : β → γ → ℝ≥0∞ := fun b y ↦ ENNReal.ofReal (-g b y)
  have hpos_m : Measurable (Function.uncurry hpos) := hg.ennreal_ofReal
  have hneg_m : Measurable (Function.uncurry hneg) := hg.neg.ennreal_ofReal
  have hpos_s : Measurable fun b ↦ ∫⁻ y, hpos b y ∂κ b := hslice_m hpos hpos_m
  have hneg_s : Measurable fun b ↦ ∫⁻ y, hneg b y ∂κ b := hslice_m hneg hneg_m
  have hbound (k : β → γ → ℝ≥0∞) (hk : ∀ b y, k b y ≤ ENNReal.ofReal (max C 0)) (b : β) :
      ∫⁻ y, k b y ∂κ b ≤ ENNReal.ofReal (max C 0) :=
    calc
      ∫⁻ y, k b y ∂κ b ≤ ∫⁻ _, ENNReal.ofReal (max C 0) ∂κ b := lintegral_mono fun y ↦ hk b y
      _ = ENNReal.ofReal (max C 0) * κ b Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal (max C 0) * 1 := mul_le_mul_right (hκ b) _
      _ = ENNReal.ofReal (max C 0) := mul_one _
  have hpos_le (b : β) (y : γ) : hpos b y ≤ ENNReal.ofReal (max C 0) :=
    ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC b y).trans (le_max_left C 0)))
  have hneg_le (b : β) (y : γ) : hneg b y ≤ ENNReal.ofReal (max C 0) :=
    ENNReal.ofReal_le_ofReal
      ((neg_le_abs _).trans ((Real.norm_eq_abs _ ▸ hC b y).trans (le_max_left C 0)))
  have hpos_int : Integrable (fun b ↦ (∫⁻ y, hpos b y ∂κ b).toReal) ν := by
    refine Integrable.of_bound hpos_s.ennreal_toReal.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun b ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right C 0) (hbound hpos hpos_le b)
  have hneg_int : Integrable (fun b ↦ (∫⁻ y, hneg b y ∂κ b).toReal) ν := by
    refine Integrable.of_bound hneg_s.ennreal_toReal.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun b ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right C 0) (hbound hneg hneg_le b)
  have hslice_eq (b : β) :
      ∫ y, g b y ∂κ b =
        (∫⁻ y, hpos b y ∂κ b).toReal - (∫⁻ y, hneg b y ∂κ b).toReal := by
    have : IsFiniteMeasure (κ b) := ⟨lt_of_le_of_lt (hκ b) ENNReal.one_lt_top⟩
    have hg_int : Integrable (g b) (κ b) :=
      Integrable.of_bound (hg.comp measurable_prodMk_left).aestronglyMeasurable C
        (ae_of_all _ fun y ↦ hC b y)
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int
  have hpos_toReal :
      ∫ b, (∫⁻ y, hpos b y ∂κ b).toReal ∂ν = (∫⁻ ω, ENNReal.ofReal (F ω) ∂ρ).toReal := by
    rw [integral_toReal hpos_s.aemeasurable (ae_of_all _ fun b ↦
      lt_of_le_of_lt (hbound hpos hpos_le b) ENNReal.ofReal_lt_top), hmatch hpos hpos_m]
  have hneg_toReal :
      ∫ b, (∫⁻ y, hneg b y ∂κ b).toReal ∂ν = (∫⁻ ω, ENNReal.ofReal (-F ω) ∂ρ).toReal := by
    rw [integral_toReal hneg_s.aemeasurable (ae_of_all _ fun b ↦
      lt_of_le_of_lt (hbound hneg hneg_le b) ENNReal.ofReal_lt_top), hmatch hneg hneg_m]
  calc
    ∫ ω, F ω ∂ρ = (∫⁻ ω, ENNReal.ofReal (F ω) ∂ρ).toReal -
        (∫⁻ ω, ENNReal.ofReal (-F ω) ∂ρ).toReal :=
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF_int
    _ = (∫ b, (∫⁻ y, hpos b y ∂κ b).toReal ∂ν) - (∫ b, (∫⁻ y, hneg b y ∂κ b).toReal ∂ν) := by
      rw [hpos_toReal, hneg_toReal]
    _ = ∫ b, (∫⁻ y, hpos b y ∂κ b).toReal - (∫⁻ y, hneg b y ∂κ b).toReal ∂ν :=
      (integral_sub hpos_int hneg_int).symm
    _ = ∫ b, (∫ y, g b y ∂κ b) ∂ν :=
      integral_congr_ae (ae_of_all _ fun b ↦ (hslice_eq b).symm)

/-- **Conditional Bochner disintegration given the sample maximum.** For any bounded jointly
measurable `g : α → (Fin n → α) → ℝ`, the expectation of
`g (orderStatistic (Fin.last n) x) (withoutIndex (firstMaxFin x) x)` under `μ^⊗(n+1)` equals
the expectation over `x₀` drawn from the law of `orderStatistic (Fin.last n)` of the conditional
expectation of `g x₀` under `(cond μ (Set.Iic x₀))^⊗n`. -/
theorem integral_max_and_cond_rest_pi_eq (μ : Measure α) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (n : ℕ) {g : α → (Fin n → α) → ℝ}
    (hg : Measurable (Function.uncurry g)) {C : ℝ} (hC : ∀ x₀ y, ‖g x₀ y‖ ≤ C) :
    ∫ x : Fin (n + 1) → α,
        g (orderStatistic (Fin.last n) x) (withoutIndex (firstMaxFin x) x)
        ∂(Measure.pi fun _ ↦ μ) =
      ∫ x₀, (∫ y : Fin n → α, g x₀ y ∂(Measure.pi fun _ ↦ cond μ (Set.Iic x₀)))
        ∂((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (orderStatistic (Fin.last n))) := by
  let ρ : Measure (Fin (n + 1) → α) := Measure.pi fun _ ↦ μ
  let ν : Measure α := ρ.map (orderStatistic (Fin.last n))
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map ρ _
  refine integral_disintegration_of_lintegral
    (fun x₀ : α ↦ Measure.pi fun _ : Fin n ↦ cond μ (Set.Iic x₀))
    (fun x₀ ↦ by
      rw [Measure.pi_univ]
      exact Finset.prod_le_one fun _ _ ↦ prob_le_one)
    measurable_orderStatistic_last measurable_withoutIndex_firstMaxFin hg hC
    (fun k hk ↦ measurable_lintegral_pi_cond_Iic μ n measurable_id hk) (fun k hk ↦ ?_)
  have hsm : Measurable fun x₀ : α ↦
      ∫⁻ y : Fin n → α, k x₀ y ∂(Measure.pi fun _ ↦ cond μ (Set.Iic x₀)) :=
    measurable_lintegral_pi_cond_Iic μ n measurable_id hk
  rw [lintegral_map hsm measurable_orderStatistic_last, lintegral_max_pi_eq μ n hsm,
    lintegral_max_and_rest_pi_eq μ n hk]
  congr 1
  refine lintegral_congr fun x₀ ↦ ?_
  rw [mul_comm, lintegral_pi_cond_Iic_mul_pow μ n x₀ (f := k x₀)
    (hk.comp (measurable_prodMk_left (x := x₀)))]

/-- **Chamber disintegration for the top two order statistics.** Under an atomless finite product
measure, integrating any jointly measurable `ℝ≥0∞`-valued functional of
`(X_{(n+2)}, X_{(n+1)}, X_{-(k₁, k₂)})` equals `(n + 2) * (n + 1)` times the iterated integral
where `x₀` is drawn from `μ`, `x₁ < x₀` is drawn from `μ` restricted to `Set.Iio x₀`, and the
remaining `n` i.i.d. entries are restricted strictly below `x₁`. -/
theorem lintegral_topTwo_and_rest_pi_eq (μ : Measure α) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (n : ℕ) {g : α → α → (Fin n → α) → ℝ≥0∞}
    (hg : Measurable (Function.uncurry (Function.uncurry g))) :
    ∫⁻ x : Fin (n + 2) → α,
        g (orderStatistic (Fin.last (n + 1)) x)
          (orderStatistic (Fin.castSucc (Fin.last n)) x)
          (withoutTwoIndices (firstMaxFin x) (secondMaxFin x)
            (secondMaxFin_ne_firstMaxFin x).symm x)
        ∂(Measure.pi fun _ ↦ μ) =
      ((n + 2 : ℕ) * (n + 1) : ℝ≥0∞) *
        ∫⁻ x₀, ∫⁻ x₁ in Set.Iio x₀, ∫⁻ y : Fin n → α,
          (∏ j : Fin n, (Set.Iio x₁).indicator 1 (y j)) * g x₀ x₁ y
          ∂(Measure.pi fun _ ↦ μ) ∂μ ∂μ := by
  let G : α → (Fin (n + 1) → α) → ℝ≥0∞ :=
    fun x₀ w ↦ g x₀ (orderStatistic (Fin.last n) w) (withoutIndex (firstMaxFin w) w)
  have hG : Measurable (Function.uncurry G) := by
    have hcomp : Function.uncurry G =
        Function.uncurry (Function.uncurry g) ∘
          fun p : α × (Fin (n + 1) → α) ↦
            ((p.1, orderStatistic (Fin.last n) p.2), withoutIndex (firstMaxFin p.2) p.2) :=
      rfl
    rw [hcomp]
    exact hg.comp
      ((measurable_fst.prodMk (measurable_orderStatistic_last.comp measurable_snd)).prodMk
        (measurable_withoutIndex_firstMaxFin.comp measurable_snd))
  have heq_integrand :
      (fun x : Fin (n + 2) → α ↦
        g (orderStatistic (Fin.last (n + 1)) x)
          (orderStatistic (Fin.castSucc (Fin.last n)) x)
          (withoutTwoIndices (firstMaxFin x) (secondMaxFin x)
            (secondMaxFin_ne_firstMaxFin x).symm x)) =
      fun x : Fin (n + 2) → α ↦
        G (orderStatistic (Fin.last (n + 1)) x) (withoutIndex (firstMaxFin x) x) := by
    funext x
    let k₁ := firstMaxFin x
    let w := withoutIndex k₁ x
    let i := firstMaxFin w
    have h2 : secondMaxFin x = k₁.succAbove i := secondMaxFin_eq_succAbove_firstMaxFin x
    have hord2 : orderStatistic (Fin.castSucc (Fin.last n)) x = orderStatistic (Fin.last n) w := by
      rw [← apply_secondMaxFin x, h2, ← apply_firstMaxFin w]
      rfl
    have hrem : withoutTwoIndices k₁ (secondMaxFin x) (secondMaxFin_ne_firstMaxFin x).symm x =
        withoutIndex i w := by
      convert withoutTwoIndices_succAbove k₁ i x using 2
    dsimp only [G]
    rw [hord2, hrem]
  rw [heq_integrand, lintegral_max_and_rest_pi_eq μ (n + 1) hG]
  have hcast : ((n + 1 + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) =
      ((n + 2 : ℕ) * (n + 1) : ℝ≥0∞) := by
    push_cast
    ring
  rw [← hcast, mul_assoc]
  congr 1
  have hinner_meas : Measurable fun x₀ : α ↦
      ∫⁻ x₁ in Set.Iio x₀, ∫⁻ y : Fin n → α,
        (∏ j : Fin n, (Set.Iio x₁).indicator 1 (y j)) * g x₀ x₁ y
        ∂(Measure.pi fun _ ↦ μ) ∂μ := by
    let Φ : (α × α) → ℝ≥0∞ := fun p ↦
      ∫⁻ y : Fin n → α,
        (∏ j : Fin n, (Set.Iio p.2).indicator 1 (y j)) * g p.1 p.2 y
        ∂(Measure.pi fun _ ↦ μ)
    have hΦ : Measurable Φ := by
      have harg : Measurable fun q : (α × α) × (Fin n → α) ↦
          (∏ j : Fin n, (Set.Iio q.1.2).indicator (1 : α → ℝ≥0∞) (q.2 j)) *
            g q.1.1 q.1.2 q.2 := by
        refine (Finset.measurable_prod Finset.univ fun j _ ↦ ?_).mul hg
        have hind : (fun q : (α × α) × (Fin n → α) ↦
            (Set.Iio q.1.2).indicator (1 : α → ℝ≥0∞) (q.2 j)) =
            {q : (α × α) × (Fin n → α) | q.2 j < q.1.2}.indicator 1 := by
          funext q
          by_cases hlt : q.2 j < q.1.2 <;> simp [hlt]
        rw [hind]
        exact measurable_const.indicator
          (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
            (measurable_snd.comp measurable_fst))
      exact harg.lintegral_prod_right'
    have hjoint : Measurable fun p : α × α ↦
        if p.2 < p.1 then Φ p else 0 :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hΦ measurable_const
    have heq : (fun x₀ : α ↦ ∫⁻ x₁ in Set.Iio x₀, Φ (x₀, x₁) ∂μ) =
        fun x₀ ↦ ∫⁻ x₁, (if x₁ < x₀ then Φ (x₀, x₁) else 0) ∂μ := by
      funext x₀
      rw [← lintegral_indicator measurableSet_Iio]
      refine lintegral_congr fun x₁ ↦ ?_
      by_cases hlt : x₁ < x₀ <;> simp [hlt]
    change Measurable fun x₀ ↦ ∫⁻ x₁ in Set.Iio x₀, Φ (x₀, x₁) ∂μ
    rw [heq]
    exact hjoint.lintegral_prod_right'
  rw [← lintegral_const_mul _ hinner_meas]
  refine lintegral_congr fun x₀ ↦ ?_
  let μ₀ : Measure α := μ.restrict (Set.Iio x₀)
  have hpi_res : (Measure.pi fun _ : Fin (n + 1) ↦ μ₀) =
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).restrict
        (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Iio x₀) :=
    (Measure.restrict_pi_pi _ _).symm
  have hlhs :
      ∫⁻ w : Fin (n + 1) → α,
        (∏ j : Fin (n + 1), (Set.Iio x₀).indicator 1 (w j)) * G x₀ w
        ∂(Measure.pi fun _ ↦ μ) =
        ∫⁻ w : Fin (n + 1) → α, G x₀ w ∂(Measure.pi fun _ ↦ μ₀) := by
    rw [hpi_res, ← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio)]
    refine lintegral_congr fun w ↦ ?_
    rw [prod_Iio_indicator_apply]
    by_cases hw : w ∈ Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Iio x₀ <;> simp [hw]
  have hg₀ : Measurable (Function.uncurry (g x₀)) :=
    hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [hlhs, lintegral_max_and_rest_pi_eq μ₀ n hg₀]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Iio fun x₁ hx₁ ↦ ?_
  have hx₁₀ : x₁ < x₀ := hx₁
  have hpi_res_n : (Measure.pi fun _ : Fin n ↦ μ₀) =
      (Measure.pi fun _ : Fin n ↦ μ).restrict (Set.univ.pi fun _ : Fin n ↦ Set.Iio x₀) :=
    (Measure.restrict_pi_pi _ _).symm
  rw [hpi_res_n, ← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy₀ : y ∈ Set.univ.pi fun _ : Fin n ↦ Set.Iio x₀
  · rw [Set.indicator_of_mem hy₀]
  · rw [Set.indicator_of_notMem hy₀]
    simp only [Set.mem_univ_pi, Set.mem_Iio, not_forall, not_lt] at hy₀
    obtain ⟨j₀, hj₀⟩ := hy₀
    have hj₁ : ¬ y j₀ < x₁ := not_lt.mpr (hx₁₀.le.trans hj₀)
    have hz : (∏ j : Fin n, (Set.Iio x₁).indicator (1 : α → ℝ≥0∞) (y j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₁])
    rw [hz, zero_mul]

/-- **Joint Lebesgue density of the top two order statistics on `ℝ`.** If
`μ = volume.withDensity (ENNReal.ofReal ∘ f)` is a probability measure with measurable density
`f ≥ 0`, then `(orderStatistic (Fin.last (n + 1)), orderStatistic (Fin.castSucc (Fin.last n)))`
under `μ^⊗(n+2)` has joint density `topTwoOrderStatPDFReal (cdf μ) f (n + 2)` with respect to
`volume.prod volume`. -/
theorem map_topTwo_orderStatistic_pi_eq_withDensity {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 2) ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map
        (fun x ↦ (orderStatistic (Fin.last (n + 1)) x,
          orderStatistic (Fin.castSucc (Fin.last n)) x)) =
      (volume.prod volume).withDensity fun p ↦
        ENNReal.ofReal
          (topTwoOrderStatPDFReal (cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) f
            (n + 2) p.1 p.2) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have : IsProbabilityMeasure μ := hprob
  have : NullSingletonClass μ := inferInstance
  let T : (Fin (n + 2) → ℝ) → ℝ × ℝ := fun x ↦
    (orderStatistic (Fin.last (n + 1)) x, orderStatistic (Fin.castSucc (Fin.last n)) x)
  have hT_meas : Measurable T :=
    measurable_orderStatistic_last.prodMk measurable_orderStatistic_secondLast
  have hpdf_meas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (topTwoOrderStatPDFReal (cdf μ) f (n + 2) p.1 p.2) := by
    refine Measurable.ennreal_ofReal ?_
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hbody : Measurable fun p : ℝ × ℝ ↦
        ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * f p.1 * f p.2 *
          (cdf μ p.2) ^ (n + 2 - 2) :=
      ((measurable_const.mul (hf_meas.comp measurable_fst)).mul
        (hf_meas.comp measurable_snd)).mul
        (((monotone_cdf μ).measurable.comp measurable_snd).pow_const _)
    exact Measurable.ite hset hbody measurable_const
  change (Measure.pi fun _ : Fin (n + 2) ↦ μ).map T =
    (volume.prod volume).withDensity fun p ↦
      ENNReal.ofReal (topTwoOrderStatPDFReal (cdf μ) f (n + 2) p.1 p.2)
  ext S hS
  have hgoal_ind :
      ((volume.prod volume).withDensity fun p ↦
          ENNReal.ofReal (topTwoOrderStatPDFReal (cdf μ) f (n + 2) p.1 p.2)) S =
        ∫⁻ x₀ : ℝ, ∫⁻ x₁ : ℝ,
          S.indicator 1 (x₀, x₁) *
            ENNReal.ofReal (topTwoOrderStatPDFReal (cdf μ) f (n + 2) x₀ x₁)
          ∂volume ∂volume := by
    rw [withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_prod _ (hpdf_meas.indicator hS).aemeasurable]
    refine lintegral_congr fun x₀ ↦ lintegral_congr fun x₁ ↦ ?_
    by_cases hp : (x₀, x₁) ∈ S <;> simp [hp]
  rw [hgoal_ind]
  conv_lhs =>
    rw [← lintegral_indicator_one hS,
      lintegral_map (f := S.indicator 1) (measurable_const.indicator hS) hT_meas]
  let g : ℝ → ℝ → (Fin n → ℝ) → ℝ≥0∞ := fun x₀ x₁ _ ↦ S.indicator 1 (x₀, x₁)
  have hg : Measurable (Function.uncurry (Function.uncurry g)) :=
    (measurable_const.indicator hS).comp measurable_fst
  rw [lintegral_topTwo_and_rest_pi_eq μ n hg]
  have hinner (x₀ : ℝ) :
      ∫⁻ x₁ in Set.Iio x₀, ∫⁻ y : Fin n → ℝ,
          (∏ j : Fin n, (Set.Iio x₁).indicator 1 (y j)) * g x₀ x₁ y
          ∂(Measure.pi fun _ ↦ μ) ∂μ =
        ∫⁻ x₁ in Set.Iio x₀, S.indicator 1 (x₀, x₁) * μ (Set.Iic x₁) ^ n ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Iio fun x₁ _ ↦ ?_
    exact lintegral_pi_Iio_mul_const μ n x₁ (S.indicator 1 (x₀, x₁))
  simp_rw [hinner]
  have hIic_meas : Measurable fun x₁ : ℝ ↦ μ (Set.Iic x₁) := measurable_measure_Iic μ
  have hslice_meas (x₀ : ℝ) : Measurable fun x₁ : ℝ ↦
      (Set.Iio x₀).indicator (fun x₁ ↦ S.indicator 1 (x₀, x₁) * μ (Set.Iic x₁) ^ n) x₁ := by
    refine Measurable.indicator ?_ measurableSet_Iio
    exact ((measurable_const.indicator hS).comp measurable_prodMk_left).mul
      (hIic_meas.pow_const n)
  have houter_meas : Measurable fun x₀ : ℝ ↦
      ∫⁻ x₁ : ℝ, ENNReal.ofReal (f x₁) *
        (Set.Iio x₀).indicator (fun x₁ ↦ S.indicator 1 (x₀, x₁) * μ (Set.Iic x₁) ^ n) x₁
        ∂volume := by
    have hjoint : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (f p.2) *
          (if p.2 < p.1 then S.indicator 1 p * μ (Set.Iic p.2) ^ n else 0) := by
      refine (hf_meas.comp measurable_snd).ennreal_ofReal.mul ?_
      exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        ((measurable_const.indicator hS).mul ((hIic_meas.comp measurable_snd).pow_const n))
        measurable_const
    have hfn : (fun x₀ : ℝ ↦
        ∫⁻ x₁ : ℝ, ENNReal.ofReal (f x₁) *
          (Set.Iio x₀).indicator (fun x₁ ↦ S.indicator 1 (x₀, x₁) * μ (Set.Iic x₁) ^ n) x₁
          ∂volume) =
        fun x₀ : ℝ ↦ ∫⁻ x₁ : ℝ, ENNReal.ofReal (f x₁) *
          (if x₁ < x₀ then S.indicator 1 (x₀, x₁) * μ (Set.Iic x₁) ^ n else 0) ∂volume := by
      funext x₀
      refine lintegral_congr fun x₁ ↦ ?_
      by_cases hlt : x₁ < x₀ <;> simp [hlt]
    rw [hfn]
    exact hjoint.lintegral_prod_right'
  have hstep1 (x₀ : ℝ) :
      ∫⁻ x₁ in Set.Iio x₀, S.indicator 1 (x₀, x₁) * μ (Set.Iic x₁) ^ n ∂μ =
        ∫⁻ x₁ : ℝ, ENNReal.ofReal (f x₁) *
          (Set.Iio x₀).indicator (fun x₁ ↦ S.indicator 1 (x₀, x₁) * μ (Set.Iic x₁) ^ n) x₁
          ∂volume := by
    rw [← lintegral_indicator measurableSet_Iio,
      lintegral_withDensity_eq_lintegral_mul volume hf_meas.ennreal_ofReal (hslice_meas x₀)]
    rfl
  have hint_meas (x₀ : ℝ) : Measurable fun x₁ : ℝ ↦
      ENNReal.ofReal (f x₁) *
        (Set.Iio x₀).indicator (fun x₁ ↦ S.indicator 1 (x₀, x₁) * μ (Set.Iic x₁) ^ n) x₁ :=
    hf_meas.ennreal_ofReal.mul (hslice_meas x₀)
  simp_rw [hstep1]
  rw [lintegral_withDensity_eq_lintegral_mul volume hf_meas.ennreal_ofReal houter_meas,
    ← lintegral_const_mul _ (hf_meas.ennreal_ofReal.mul houter_meas)]
  refine lintegral_congr fun x₀ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [← mul_assoc, ← lintegral_const_mul _ (hint_meas x₀)]
  refine lintegral_congr fun x₁ ↦ ?_
  by_cases hlt : x₁ < x₀
  · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hlt)]
    by_cases hp : (x₀, x₁) ∈ S
    · simp only [Set.indicator_of_mem hp, Pi.one_apply, one_mul, topTwoOrderStatPDFReal_apply,
        ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), Nat.add_sub_cancel, mul_assoc]
      have hcdf : μ (Set.Iic x₁) = ENNReal.ofReal (cdf μ x₁) := (ofReal_cdf μ x₁).symm
      rw [hcdf, ← ENNReal.ofReal_pow (cdf_nonneg μ x₁) n,
        ← ENNReal.ofReal_natCast (n + 2),
        ← Nat.cast_succ (R := ℝ≥0∞) n, ← ENNReal.ofReal_natCast (n + 1),
        ← ENNReal.ofReal_mul (hf_nonneg x₁), ← ENNReal.ofReal_mul (hf_nonneg x₀),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg (n + 1)),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg (n + 2))]
      congr 1; push_cast; ring
    · simp [Set.indicator_of_notMem hp]
  · simp [Set.indicator_of_notMem (mt Set.mem_Iio.mp hlt), topTwoOrderStatPDFReal_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim)]

/-- **Conditional Bochner disintegration given the top two order statistics.** For any bounded
jointly measurable `g : α → α → (Fin n → α) → ℝ`, the expectation of
`g (X_{(n+2)}) (X_{(n+1)}) (X_{-(k₁, k₂)})` under `μ^⊗(n+2)` equals the expectation over
`(x₀, x₁)` drawn from the joint law of `(X_{(n+2)}, X_{(n+1)})` of the conditional expectation of
`g x₀ x₁` under `(cond μ (Set.Iic x₁))^⊗n`. -/
theorem integral_topTwo_and_cond_rest_pi_eq (μ : Measure α) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (n : ℕ) {g : α → α → (Fin n → α) → ℝ}
    (hg : Measurable (Function.uncurry (Function.uncurry g)))
    {C : ℝ} (hC : ∀ x₀ x₁ y, ‖g x₀ x₁ y‖ ≤ C) :
    ∫ x : Fin (n + 2) → α,
        g (orderStatistic (Fin.last (n + 1)) x)
          (orderStatistic (Fin.castSucc (Fin.last n)) x)
          (withoutTwoIndices (firstMaxFin x) (secondMaxFin x)
            (secondMaxFin_ne_firstMaxFin x).symm x)
        ∂(Measure.pi fun _ ↦ μ) =
      ∫ p : α × α, (∫ y : Fin n → α, g p.1 p.2 y ∂(Measure.pi fun _ ↦ cond μ (Set.Iic p.2)))
        ∂((Measure.pi fun _ : Fin (n + 2) ↦ μ).map fun x ↦
          (orderStatistic (Fin.last (n + 1)) x,
            orderStatistic (Fin.castSucc (Fin.last n)) x)) := by
  let ρ : Measure (Fin (n + 2) → α) := Measure.pi fun _ ↦ μ
  let T : (Fin (n + 2) → α) → α × α := fun x ↦
    (orderStatistic (Fin.last (n + 1)) x, orderStatistic (Fin.castSucc (Fin.last n)) x)
  have hT_meas : Measurable T :=
    measurable_orderStatistic_last.prodMk measurable_orderStatistic_secondLast
  let ν₂ : Measure (α × α) := ρ.map T
  have : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map ρ T
  let g' : (α × α) → (Fin n → α) → ℝ := Function.uncurry g
  have hg' : Measurable (Function.uncurry g') := hg
  change ∫ x, g' (T x)
      (withoutTwoIndices (firstMaxFin x) (secondMaxFin x)
        (secondMaxFin_ne_firstMaxFin x).symm x) ∂ρ =
    ∫ p, (∫ y, g' p y ∂(Measure.pi fun _ ↦ cond μ (Set.Iic p.2))) ∂ν₂
  refine integral_disintegration_of_lintegral
    (fun p : α × α ↦ Measure.pi fun _ : Fin n ↦ cond μ (Set.Iic p.2))
    (fun p ↦ by
      rw [Measure.pi_univ]
      exact Finset.prod_le_one fun _ _ ↦ prob_le_one)
    hT_meas measurable_withoutTwoIndices_topTwo hg' (fun p y ↦ hC p.1 p.2 y)
    (fun k hk ↦ measurable_lintegral_pi_cond_Iic μ n measurable_snd hk)
    (fun k hk ↦ ?_)
  let Φ : α × α → ℝ≥0∞ := fun p ↦
    ∫⁻ y : Fin n → α, k p y ∂(Measure.pi fun _ ↦ cond μ (Set.Iic p.2))
  have hΦ_meas : Measurable Φ := measurable_lintegral_pi_cond_Iic μ n measurable_snd hk
  let GΦ : α → α → (Fin n → α) → ℝ≥0∞ := fun x₀ x₁ _ ↦ Φ (x₀, x₁)
  have hGΦ : Measurable (Function.uncurry (Function.uncurry GΦ)) := hΦ_meas.comp measurable_fst
  let k₃ : α → α → (Fin n → α) → ℝ≥0∞ := fun x₀ x₁ y ↦ k (x₀, x₁) y
  have hk₃ : Measurable (Function.uncurry (Function.uncurry k₃)) := hk
  rw [lintegral_map hΦ_meas hT_meas,
    show (fun x ↦ Φ (T x)) = fun x ↦
      GΦ (orderStatistic (Fin.last (n + 1)) x)
        (orderStatistic (Fin.castSucc (Fin.last n)) x)
        (withoutTwoIndices (firstMaxFin x) (secondMaxFin x)
          (secondMaxFin_ne_firstMaxFin x).symm x) from rfl,
    lintegral_topTwo_and_rest_pi_eq μ n hGΦ,
    show (fun x ↦ k (T x)
      (withoutTwoIndices (firstMaxFin x) (secondMaxFin x)
        (secondMaxFin_ne_firstMaxFin x).symm x)) = fun x ↦
      k₃ (orderStatistic (Fin.last (n + 1)) x)
        (orderStatistic (Fin.castSucc (Fin.last n)) x)
        (withoutTwoIndices (firstMaxFin x) (secondMaxFin x)
          (secondMaxFin_ne_firstMaxFin x).symm x) from rfl,
    lintegral_topTwo_and_rest_pi_eq μ n hk₃]
  congr 1
  refine lintegral_congr fun x₀ ↦ setLIntegral_congr_fun measurableSet_Iio fun x₁ _ ↦ ?_
  dsimp only [GΦ, Φ, k₃]
  rw [lintegral_pi_Iio_mul_const μ n x₁
      (∫⁻ y, k (x₀, x₁) y ∂Measure.pi fun _ ↦ cond μ (Set.Iic x₁)),
    mul_comm,
    lintegral_pi_cond_Iic_mul_pow μ n x₁ (f := k (x₀, x₁))
      (hk.comp (measurable_prodMk_left (x := (x₀, x₁))))]

end ChamberDisintegration

/-! ### 4. Uniform Non-Vacuity Witness (`n = 3`) -/

section Witness

private lemma uniformPDFReal_zero_one_nonneg (x : ℝ) : 0 ≤ uniformPDFReal 0 1 x := by
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · rw [uniformPDFReal_of_mem hx]; norm_num
  · rw [uniformPDFReal_of_notMem hx]

private lemma uniformMeasure_zero_one_eq_withDensity_ofReal :
    uniformMeasure 0 1 = volume.withDensity fun x ↦ ENNReal.ofReal (uniformPDFReal 0 1 x) := by
  rw [uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact uniformPDF_eq_ofReal_uniformPDFReal x

/-- Concrete evaluation of `maxOrderStatPDFReal` for three i.i.d. `uniformMeasure 0 1` samples:
`3 * x₀ ^ 2` on `Set.Ioc 0 1` and `0` elsewhere. -/
theorem maxOrderStatPDFReal_uniformMeasure_three (x₀ : ℝ) :
    maxOrderStatPDFReal (cdf (uniformMeasure 0 1)) (uniformPDFReal 0 1) 3 x₀ =
      if x₀ ∈ Set.Ioc (0 : ℝ) 1 then 3 * x₀ ^ 2 else 0 := by
  rw [maxOrderStatPDFReal_apply, cdf_uniformMeasure zero_lt_one]
  by_cases hx : x₀ ∈ Set.Ioc (0 : ℝ) 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), uniformPDFReal_of_mem hx]
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · have hn0 : ¬ x₀ ≤ 0 := not_le_of_gt hx.1
      have hn1 : ¬ (1 : ℝ) ≤ x₀ := not_le_of_gt hlt
      simp only [ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hn1 h).elim)]
      norm_num
    · norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim), uniformPDFReal_of_notMem hx]
    ring

/-- Concrete evaluation of `topTwoOrderStatPDFReal` for three i.i.d. `uniformMeasure 0 1` samples:
`6 * x₁` on `0 < x₁ < x₀ ≤ 1` and `0` elsewhere. -/
theorem topTwoOrderStatPDFReal_uniformMeasure_three (x₀ x₁ : ℝ) :
    topTwoOrderStatPDFReal (cdf (uniformMeasure 0 1)) (uniformPDFReal 0 1) 3 x₀ x₁ =
      if x₁ < x₀ ∧ x₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ x₁ ∈ Set.Ioc (0 : ℝ) 1 then 6 * x₁ else 0 := by
  rw [topTwoOrderStatPDFReal_apply, cdf_uniformMeasure zero_lt_one]
  by_cases hcond : x₁ < x₀ ∧ x₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ x₁ ∈ Set.Ioc (0 : ℝ) 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hcond.1).elim),
      uniformPDFReal_of_mem hcond.2.1, uniformPDFReal_of_mem hcond.2.2]
    have hn0 : ¬ x₁ ≤ 0 := not_le_of_gt hcond.2.2.1
    have hn1 : ¬ (1 : ℝ) ≤ x₁ := not_le_of_gt (hcond.1.trans_le hcond.2.1.2)
    simp only [ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hn1 h).elim)]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
    by_cases hlt : x₁ < x₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
      by_cases hx₀ : x₀ ∈ Set.Ioc (0 : ℝ) 1
      · have hx₁ : x₁ ∉ Set.Ioc (0 : ℝ) 1 := fun h₁ ↦ hcond ⟨hlt, hx₀, h₁⟩
        rw [uniformPDFReal_of_notMem hx₁]
        ring
      · rw [uniformPDFReal_of_notMem hx₀]
        ring
    · exact ite_eq_right_iff.mpr fun h ↦ (hlt h).elim

/-- Non-vacuity witness for `map_max_orderStatistic_pi_eq_withDensity`: the maximum of three
independent `uniformMeasure 0 1` variables has Lebesgue density `3 * x₀ ^ 2` on `Set.Ioc 0 1`. -/
theorem map_max_orderStatistic_pi_uniformMeasure_three :
    (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map (orderStatistic (Fin.last 2)) =
      volume.withDensity fun x₀ ↦
        ENNReal.ofReal (if x₀ ∈ Set.Ioc (0 : ℝ) 1 then 3 * x₀ ^ 2 else 0) := by
  have hprob :
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (uniformPDFReal 0 1 x)) := by
    rw [← uniformMeasure_zero_one_eq_withDensity_ofReal]
    infer_instance
  have h := map_max_orderStatistic_pi_eq_withDensity (measurable_uniformPDFReal (a := 0) (b := 1))
    uniformPDFReal_zero_one_nonneg hprob 2
  rw [← uniformMeasure_zero_one_eq_withDensity_ofReal] at h
  rw [h]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  change ENNReal.ofReal
      (maxOrderStatPDFReal (cdf (uniformMeasure 0 1)) (uniformPDFReal 0 1) 3 x₀) = _
  rw [maxOrderStatPDFReal_uniformMeasure_three x₀]

/-- Non-vacuity witness for `map_topTwo_orderStatistic_pi_eq_withDensity`: the top two order
statistics `(X_{(3)}, X_{(2)})` of three independent `uniformMeasure 0 1` variables have joint
Lebesgue density `6 * x₁` on `{p | p.2 < p.1 ∧ p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Ioc 0 1}`. -/
theorem map_topTwo_orderStatistic_pi_uniformMeasure_three :
    (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map
        (fun x ↦ (orderStatistic (Fin.last 2) x,
          orderStatistic (Fin.castSucc (Fin.last 1)) x)) =
      (volume.prod volume).withDensity fun p ↦
        ENNReal.ofReal
          (if p.2 < p.1 ∧ p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1 then
            6 * p.2
          else 0) := by
  have hprob :
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (uniformPDFReal 0 1 x)) := by
    rw [← uniformMeasure_zero_one_eq_withDensity_ofReal]
    infer_instance
  have h :=
    map_topTwo_orderStatistic_pi_eq_withDensity (measurable_uniformPDFReal (a := 0) (b := 1))
      uniformPDFReal_zero_one_nonneg hprob 1
  rw [← uniformMeasure_zero_one_eq_withDensity_ofReal] at h
  rw [h]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  change ENNReal.ofReal
      (topTwoOrderStatPDFReal (cdf (uniformMeasure 0 1)) (uniformPDFReal 0 1) 3 p.1 p.2) = _
  rw [topTwoOrderStatPDFReal_uniformMeasure_three p.1 p.2]

end Witness

end PaperLib.ProbabilityTheory
