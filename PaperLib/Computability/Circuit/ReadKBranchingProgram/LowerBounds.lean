/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Computability.Circuit.ReadKBranchingProgram.TrailPartition
public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Syntactic Read-`k` Branching Program Lower Bounds and Yao Lifting

Embedded-rectangle size lower bounds for nondeterministic, deterministic, read-once, and
randomized syntactic read-`k` branching programs from Borodin–Razborov–Smolensky trail partitions
and `Cslib.RandomizedCost`, plus the uniform communication discrepancy bridge, proved under
standard Lean axioms.

## Main definitions

* `syntacticReadKCost`: `Cslib.RandomizedCost` model on deterministic syntactic read-`k` BPs.

## Main results

* `nbp_accepts_measure_le_of_embedded`, `nbp_measure_lowerBound`, `nbp_card_lowerBound`,
  `nbp_log_size_lowerBound` (and `_div` variants): nondeterministic syntactic read-`k` bounds.
* `sum_mul_signVal_eq_one_sub_two_mul_errorProb`, `abs_sum_mul_signVal_le_of_embeddedPartition`,
  `bp_distributional_lowerBound`, `bp_log_size_lowerBound`, `robp_distributional_lowerBound`
  (and `_div` variants): correlation-error identity and deterministic / `ROBP` bounds.
* `syntacticReadKCost_distributional_lowerBound`, `syntacticReadKCost_lowerBound`,
  `randomizedBP_lowerBound`, `randomizedNBP_oneSided_lowerBound`: Yao distributional lifting.
* `embeddedDiscrepancy_uniform_le_of_forall_discrepancy`: communication discrepancy bridge.

## References

* A. Borodin, A. A. Razborov, and R. Smolensky, *On lower bounds for read-`k`-times branching
  programs*, Computational Complexity 3 (1993), 1–18, doi:10.1007/BF01200404, Zbl 0782.68055.
* S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  Sections 15.1–15.2, ISBN 978-3-642-24507-7, doi:10.1007/978-3-642-24508-4, Zbl 1235.94005.
* A. C.-C. Yao, *Probabilistic computations: Toward a unified measure of complexity*,
  18th Annual Symposium on Foundations of Computer Science (FOCS 1977), pp. 222–227,
  doi:10.1109/SFCS.1977.24.
-/

public section

namespace PaperLib.Computability.Circuit.ReadKBranchingProgram

open scoped ENNReal
open Cslib.BitString Cslib.BranchingPrograms Cslib.Probability

universe u v

section Helpers

private lemma toOuterMeasure_toReal_iUnion_le_sum {α : Type*} {N : ℕ} (μ : PMF α)
    (R : Fin N → Set α) : (μ.toOuterMeasure (⋃ j : Fin N, R j)).toReal ≤
      ∑ j : Fin N, (μ.toOuterMeasure (R j)).toReal :=
  have hne : ∀ j ∈ Finset.univ, μ.toOuterMeasure (R j) ≠ ⊤ :=
    fun j _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top μ (R j)
  (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) (by
    simpa only [tsum_fintype] using
      MeasureTheory.measure_iUnion_le (μ := μ.toOuterMeasure) R)).trans_eq (ENNReal.toReal_sum hne)

private lemma uniform_toOuterMeasure_toReal_eq_card_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set (ι → Bool)) [DecidablePred (· ∈ S)] :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure S).toReal =
      ((Finset.univ.filter (· ∈ S)).card : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

private lemma brs_block_two_mul_le (ι : Type*) [Fintype ι] (k a : ℕ) :
    2 * (if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0) ≤ Fintype.card ι := by
  split_ifs
  · have := Nat.div_le_div_left (a := Fintype.card ι - k * a)
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 2 ≤ k + 2 by omega)) (by norm_num)
    omega
  · omega

private lemma brs_div_two_mul_le (ι : Type*) [Fintype ι] (k : ℕ) :
    2 * (Fintype.card ι / 2 ^ (k + 3)) ≤ Fintype.card ι := by
  have := Nat.div_le_div_left (a := Fintype.card ι)
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 3 ≤ k + 3 by omega)) (by norm_num); omega

private lemma nbp_log_size_nat_of_measure_le {B A D : ℝ} {e : ℕ} (hA : 0 < A)
    (hD_nonneg : 0 ≤ D) (hle : A ≤ B ^ e * D) : Real.log (A / D) ≤ (e : ℝ) * Real.log B := by
  have hDpos : 0 < D := by
    by_contra hnot; rw [le_antisymm (not_lt.mp hnot) hD_nonneg, mul_zero] at hle; linarith
  simpa [Real.log_pow] using Real.log_le_log (div_pos hA hDpos) ((div_le_iff₀ hDpos).mpr hle)

private lemma nbp_log_div_of_measure_le {B A D : ℝ} {k a : ℕ} (_hk : 0 < k) (_ha : 1 ≤ a)
    (hA : 0 < A) (hD_nonneg : 0 ≤ D) (hle : A ≤ B ^ (k * a) * D) :
    Real.log (A / D) / (k * a : ℝ) ≤ Real.log B :=
  (div_le_iff₀ (by positivity : (0 : ℝ) < (k * a : ℝ))).mpr
    (by simpa [Nat.cast_mul, mul_comm] using nbp_log_size_nat_of_measure_le hA hD_nonneg hle)

private lemma bp_log_size_of_distributional {B D ε : ℝ} {k a : ℕ} (hε : ε < 1 / 2)
    (hD_nonneg : 0 ≤ D) (hle : 1 - 2 * ε ≤ B ^ (k * a + 1) * D) :
    Real.log ((1 - 2 * ε) / D) / (k * a + 1 : ℝ) ≤ Real.log B :=
  (div_le_iff₀ (by positivity : (0 : ℝ) < (k * a + 1 : ℝ))).mpr (by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, mul_comm] using
      nbp_log_size_nat_of_measure_le (by linarith) hD_nonneg hle)

private lemma div_pow_two_mul_le {n : ℕ} {A B M : ℝ} (hmeas : A ≤ B * (M / (2 : ℝ) ^ n)) :
    A * (2 : ℝ) ^ n ≤ B * M :=
  (mul_le_mul_of_nonneg_right hmeas (by positivity)).trans_eq (by field_simp)

private lemma bp_size_mono_lower {ι : Type u} {k a S : ℕ} {ε D : ℝ} (P : BranchingProgram ι Bool)
    (hsize : P.size ≤ S) (hD_nonneg : 0 ≤ D)
    (hbp : 1 - 2 * ε ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * D) :
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) * D :=
  hbp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast show 2 * P.size + 1 ≤ 2 * S + 1 by omega) (k * a + 1)) hD_nonneg)

private lemma nbp_size_mono_lower {ι : Type u} {V k a S : ℕ} {D : ℝ} (P : NBP ι Bool V)
    (hsize : P.size ≤ S) (hD_nonneg : 0 ≤ D) {lhs : ℝ}
    (hnbp : lhs ≤ (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * D) :
    lhs ≤ (S + V ^ 2 + 1 : ℝ) ^ (k * a) * D :=
  hnbp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast show P.size + V ^ 2 + 1 ≤ S + V ^ 2 + 1 by omega) (k * a)) hD_nonneg)

end Helpers

/-! ### Section 1: Nondeterministic Embedded-Rectangle Lower Bounds -/

section NBPLowerBounds

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **Measure bound from an embedded-rectangle cover under a monochromatic cap**. -/
theorem toOuterMeasure_le_card_mul_of_embedded_cover (μ : PMF (ι → Bool))
    (f : (ι → Bool) → Bool) {m N : ℕ} {S : Set (ι → Bool)} (R : Fin N → Set (ι → Bool))
    (hcov : S ⊆ ⋃ j : Fin N, R j) (hrect : ∀ j : Fin N, IsEmbeddedRectangle m (R j))
    (hsub : ∀ j : Fin N, R j ⊆ {x | f x = true}) {M : ℝ}
    (hcap : ∀ T : Set (ι → Bool), IsEmbeddedRectangle m T → T ⊆ {x | f x = true} →
      (μ.toOuterMeasure T).toReal ≤ M) : (μ.toOuterMeasure S).toReal ≤ (N : ℝ) * M :=
  ((Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hcov).trans
    (toOuterMeasure_toReal_iUnion_le_sum μ R)).trans (by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcap (R j) (hrect j) (hsub j))

/-- **Measure bound from an embedded-rectangle cover via embedded discrepancy**. -/
theorem toOuterMeasure_le_card_mul_embeddedDiscrepancy_of_cover (μ : PMF (ι → Bool))
    (f : (ι → Bool) → Bool) {m N : ℕ} {S : Set (ι → Bool)} (R : Fin N → Set (ι → Bool))
    (hcov : S ⊆ ⋃ j : Fin N, R j) (hrect : ∀ j : Fin N, IsEmbeddedRectangle m (R j))
    (hsub : ∀ j : Fin N, R j ⊆ {x | f x = true}) :
    (μ.toOuterMeasure S).toReal ≤ (N : ℝ) * embeddedDiscrepancy μ f m :=
  toOuterMeasure_le_card_mul_of_embedded_cover μ f R hcov hrect hsub fun _ ⟨RT, hRT⟩ hTsub ↦ by
    subst hRT; exact toOuterMeasure_toReal_le_embeddedDiscrepancy RT μ ⟨true, fun _ hx ↦ hTsub hx⟩

private lemma nbp_measure_of_partition {V k a m : ℕ} (P : NBP ι Bool V) (μ : PMF (ι → Bool))
    {f : (ι → Bool) → Bool} (hsound : ∀ x, P.Accepts x → f x = true)
    (hpart : ∃ (N : ℕ) (R : Fin N → Set (ι → Bool)),
      N ≤ (P.size + V ^ 2 + 1) ^ (k * a) ∧ (∀ j : Fin N, IsEmbeddedRectangle m (R j)) ∧
        {x : ι → Bool | P.Accepts x} = ⋃ j : Fin N, R j) :
    (μ.toOuterMeasure {x | P.Accepts x}).toReal ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * embeddedDiscrepancy μ f m := by
  obtain ⟨N, R, hN, hrect, hcov⟩ := hpart
  exact (toOuterMeasure_le_card_mul_embeddedDiscrepancy_of_cover μ f R (by rw [hcov]) hrect
    fun j x hx ↦ hsound x (by change x ∈ {y | P.Accepts y}; rw [hcov]; exact ⟨_, ⟨j, rfl⟩, hx⟩)
    ).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (embeddedDiscrepancy_nonneg _ _ _))

private lemma nbp_measure_cap_of_partition {V k a m : ℕ} (P : NBP ι Bool V) (μ : PMF (ι → Bool))
    {f : (ι → Bool) → Bool} (hf : ∀ x, P.Accepts x ↔ f x = true) (hm : 2 * m ≤ Fintype.card ι)
    {M : ℝ} (hcap : ∀ S : Set (ι → Bool), IsEmbeddedRectangle m S → S ⊆ {x | f x = true} →
      (μ.toOuterMeasure S).toReal ≤ M)
    (hpart : ∃ (N : ℕ) (R : Fin N → Set (ι → Bool)),
      N ≤ (P.size + V ^ 2 + 1) ^ (k * a) ∧ (∀ j : Fin N, IsEmbeddedRectangle m (R j)) ∧
        {x : ι → Bool | P.Accepts x} = ⋃ j : Fin N, R j) :
    (μ.toOuterMeasure {x | f x = true}).toReal ≤ (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * M := by
  obtain ⟨N, R, hN, hrect, hcov⟩ := hpart
  have hM0 : 0 ≤ M := by
    simpa using hcap ∅ (isEmbeddedRectangle_empty (ι := ι) hm) (Set.empty_subset _)
  exact (toOuterMeasure_le_card_mul_of_embedded_cover μ f R
    (fun x hx ↦ by rw [← hcov]; exact (hf x).mpr hx) hrect
    (fun j x hx ↦ (hf x).mp (by change x ∈ {y | P.Accepts y}; rw [hcov]; exact ⟨_, ⟨j, rfl⟩, hx⟩))
    hcap).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hM0)

private lemma nbp_card_of_measure_le {f : (ι → Bool) → Bool} {B D : ℝ} (hmeas :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | f x = true}).toReal ≤ B * D) :
    ((Finset.univ.filter fun x ↦ f x = true).card : ℝ) ≤ B * (2 : ℝ) ^ Fintype.card ι * D := by
  rw [uniform_toOuterMeasure_toReal_eq_card_div,
    div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι)] at hmeas
  exact hmeas.trans_eq (by ring)

private lemma uniform_card_cap_of_measure {f : (ι → Bool) → Bool} {B M : ℝ}
    (h : ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | f x = true}).toReal ≤
      B * (M / (2 : ℝ) ^ Fintype.card ι)) :
    ((Finset.univ.filter fun x ↦ f x = true).card : ℝ) ≤ B * M := by
  rw [uniform_toOuterMeasure_toReal_eq_card_div] at h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  simpa [div_mul_cancel₀ _ hpos.ne'] using div_pow_two_mul_le h

private lemma uniform_sub_cap_to_measure_cap {f : (ι → Bool) → Bool} {m : ℕ} {M : ℝ}
    (hcap : ∀ S : Finset (ι → Bool), IsEmbeddedRectangle m (S : Set (ι → Bool)) →
      (S : Set (ι → Bool)) ⊆ {x | f x = true} → (S.card : ℝ) ≤ M) :
    ∀ S : Set (ι → Bool), IsEmbeddedRectangle m S → S ⊆ {x | f x = true} →
      ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure S).toReal ≤
        M / (2 : ℝ) ^ Fintype.card ι := fun S hS hsub ↦ by
  classical
  rw [uniform_toOuterMeasure_toReal_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa only [Finset.coe_filter, Finset.mem_univ, true_and] using
    hcap (Finset.univ.filter (· ∈ S)) (by simpa using hS) (by simpa using hsub)

/-- **Embedded-rectangle measure bound for syntactic read-`k` NBPs**. -/
theorem nbp_accepts_measure_le_of_embedded {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 1 ≤ a) (μ : PMF (ι → Bool)) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    (μ.toOuterMeasure {x | P.Accepts x}).toReal ≤ (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) *
      embeddedDiscrepancy μ (fun x ↦ if P.Accepts x then true else false) m :=
  nbp_measure_of_partition P μ (fun _ hx ↦ by simp [hx]) (nbp_trailPartition P hP ha)

/-- **Division specialization of `nbp_accepts_measure_le_of_embedded`**. -/
theorem nbp_accepts_measure_le_of_embedded_div {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    (μ : PMF (ι → Bool)) :
    (μ.toOuterMeasure {x | P.Accepts x}).toReal ≤ (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) *
      embeddedDiscrepancy μ (fun x ↦ if P.Accepts x then true else false)
        (Fintype.card ι / 2 ^ (k + 3)) :=
  nbp_measure_of_partition P μ (fun _ hx ↦ by simp [hx]) (nbp_trailPartition_div P hP ha hn)

/-- **One-sided soundness measure bound for syntactic read-`k` NBPs**. -/
theorem nbp_accepts_measure_le_of_imp {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 1 ≤ a) {f : (ι → Bool) → Bool}
    (hsound : ∀ x, P.Accepts x → f x = true) (μ : PMF (ι → Bool)) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    (μ.toOuterMeasure {x | P.Accepts x}).toReal ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * embeddedDiscrepancy μ f m :=
  nbp_measure_of_partition P μ hsound (nbp_trailPartition P hP ha)

/-- **Division specialization of `nbp_accepts_measure_le_of_imp`**. -/
theorem nbp_accepts_measure_le_of_imp_div {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    {f : (ι → Bool) → Bool} (hsound : ∀ x, P.Accepts x → f x = true) (μ : PMF (ι → Bool)) :
    (μ.toOuterMeasure {x | P.Accepts x}).toReal ≤ (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) *
      embeddedDiscrepancy μ f (Fintype.card ι / 2 ^ (k + 3)) :=
  nbp_measure_of_partition P μ hsound (nbp_trailPartition_div P hP ha hn)

/-- **Nondeterministic syntactic read-`k` measure lower-bound criterion**. -/
theorem nbp_measure_lowerBound {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 1 ≤ a) {f : (ι → Bool) → Bool}
    (hf : ∀ x, P.Accepts x ↔ f x = true) (μ : PMF (ι → Bool)) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    (μ.toOuterMeasure {x | f x = true}).toReal ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * embeddedDiscrepancy μ f m := by
  rw [show ({x | f x = true} : Set (ι → Bool)) = {x | P.Accepts x} from Set.ext fun x ↦ (hf x).symm]
  exact nbp_accepts_measure_le_of_imp P hP ha (fun x hx ↦ (hf x).mp hx) μ

/-- **Division specialization of `nbp_measure_lowerBound`**. -/
theorem nbp_measure_lowerBound_div {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    {f : (ι → Bool) → Bool} (hf : ∀ x, P.Accepts x ↔ f x = true) (μ : PMF (ι → Bool)) :
    (μ.toOuterMeasure {x | f x = true}).toReal ≤ (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) *
      embeddedDiscrepancy μ f (Fintype.card ι / 2 ^ (k + 3)) := by
  rw [show ({x | f x = true} : Set (ι → Bool)) = {x | P.Accepts x} from Set.ext fun x ↦ (hf x).symm]
  exact nbp_accepts_measure_le_of_imp_div P hP ha hn (fun x hx ↦ (hf x).mp hx) μ

/-- **Monochromatic-measure-cap version of `nbp_measure_lowerBound`**. -/
theorem nbp_measure_lowerBound_of_cap {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 1 ≤ a) {f : (ι → Bool) → Bool}
    (hf : ∀ x, P.Accepts x ↔ f x = true) (μ : PMF (ι → Bool)) {M : ℝ}
    (hcap : ∀ S : Set (ι → Bool),
      IsEmbeddedRectangle (if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
        (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0) S →
      S ⊆ {x | f x = true} → (μ.toOuterMeasure S).toReal ≤ M) :
    (μ.toOuterMeasure {x | f x = true}).toReal ≤ (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * M :=
  nbp_measure_cap_of_partition P μ hf (brs_block_two_mul_le ι k a) hcap (nbp_trailPartition P hP ha)

/-- **Division specialization of `nbp_measure_lowerBound_of_cap`**. -/
theorem nbp_measure_lowerBound_of_cap_div {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    {f : (ι → Bool) → Bool} (hf : ∀ x, P.Accepts x ↔ f x = true) (μ : PMF (ι → Bool)) {M : ℝ}
    (hcap : ∀ S : Set (ι → Bool), IsEmbeddedRectangle (Fintype.card ι / 2 ^ (k + 3)) S →
      S ⊆ {x | f x = true} → (μ.toOuterMeasure S).toReal ≤ M) :
    (μ.toOuterMeasure {x | f x = true}).toReal ≤ (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * M :=
  nbp_measure_cap_of_partition P μ hf (brs_div_two_mul_le ι k) hcap
    (nbp_trailPartition_div P hP ha hn)

/-- **Uniform-cardinality version of `nbp_measure_lowerBound`**. -/
theorem nbp_card_lowerBound {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 1 ≤ a) {f : (ι → Bool) → Bool}
    (hf : ∀ x, P.Accepts x ↔ f x = true) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    ((Finset.univ.filter fun x ↦ f x = true).card : ℝ) ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * (2 : ℝ) ^ Fintype.card ι *
        embeddedDiscrepancy (PMF.uniformOfFintype (ι → Bool)) f m :=
  nbp_card_of_measure_le (nbp_measure_lowerBound P hP ha hf (PMF.uniformOfFintype (ι → Bool)))

/-- **Division specialization of `nbp_card_lowerBound`**. -/
theorem nbp_card_lowerBound_div {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    {f : (ι → Bool) → Bool} (hf : ∀ x, P.Accepts x ↔ f x = true) :
    ((Finset.univ.filter fun x ↦ f x = true).card : ℝ) ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * (2 : ℝ) ^ Fintype.card ι *
        embeddedDiscrepancy (PMF.uniformOfFintype (ι → Bool)) f (Fintype.card ι / 2 ^ (k + 3)) :=
  nbp_card_of_measure_le
    (nbp_measure_lowerBound_div P hP ha hn hf (PMF.uniformOfFintype (ι → Bool)))

/-- **Monochromatic-cardinality-cap version of `nbp_card_lowerBound`**. -/
theorem nbp_card_lowerBound_of_cap {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 1 ≤ a) {f : (ι → Bool) → Bool}
    (hf : ∀ x, P.Accepts x ↔ f x = true) {M : ℝ}
    (hcap : ∀ S : Finset (ι → Bool),
      IsEmbeddedRectangle (if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
        (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0) (S : Set (ι → Bool)) →
      (S : Set (ι → Bool)) ⊆ {x | f x = true} → (S.card : ℝ) ≤ M) :
    ((Finset.univ.filter fun x ↦ f x = true).card : ℝ) ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * M :=
  uniform_card_cap_of_measure (nbp_measure_lowerBound_of_cap P hP ha hf
    (PMF.uniformOfFintype (ι → Bool)) (uniform_sub_cap_to_measure_cap hcap))

/-- **Division specialization of `nbp_card_lowerBound_of_cap`**. -/
theorem nbp_card_lowerBound_of_cap_div {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    {f : (ι → Bool) → Bool} (hf : ∀ x, P.Accepts x ↔ f x = true) {M : ℝ}
    (hcap : ∀ S : Finset (ι → Bool),
      IsEmbeddedRectangle (Fintype.card ι / 2 ^ (k + 3)) (S : Set (ι → Bool)) →
      (S : Set (ι → Bool)) ⊆ {x | f x = true} → (S.card : ℝ) ≤ M) :
    ((Finset.univ.filter fun x ↦ f x = true).card : ℝ) ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * M :=
  uniform_card_cap_of_measure (nbp_measure_lowerBound_of_cap_div P hP ha hn hf
    (PMF.uniformOfFintype (ι → Bool)) (uniform_sub_cap_to_measure_cap hcap))

/-- **Logarithmic size lower bound for syntactic read-`k` NBPs** (with `0 < k`). -/
theorem nbp_log_size_lowerBound {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (hk : 0 < k) (ha : 1 ≤ a) {f : (ι → Bool) → Bool}
    (hf : ∀ x, P.Accepts x ↔ f x = true) (μ : PMF (ι → Bool))
    (hpos : 0 < (μ.toOuterMeasure {x | f x = true}).toReal) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    Real.log ((μ.toOuterMeasure {x | f x = true}).toReal / embeddedDiscrepancy μ f m) /
        (k * a : ℝ) ≤ Real.log (P.size + V ^ 2 + 1 : ℝ) :=
  nbp_log_div_of_measure_le hk ha hpos (embeddedDiscrepancy_nonneg μ f _)
    (nbp_measure_lowerBound P hP ha hf μ)

/-- **Division specialization of `nbp_log_size_lowerBound`** (with `0 < k`). -/
theorem nbp_log_size_lowerBound_div {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (hk : 0 < k) (ha : 10 * k * 2 ^ k ≤ a)
    (hn : 10 * k * a ≤ Fintype.card ι) {f : (ι → Bool) → Bool}
    (hf : ∀ x, P.Accepts x ↔ f x = true) (μ : PMF (ι → Bool))
    (hpos : 0 < (μ.toOuterMeasure {x | f x = true}).toReal) :
    Real.log ((μ.toOuterMeasure {x | f x = true}).toReal /
        embeddedDiscrepancy μ f (Fintype.card ι / 2 ^ (k + 3))) / (k * a : ℝ) ≤
      Real.log (P.size + V ^ 2 + 1 : ℝ) :=
  nbp_log_div_of_measure_le hk (by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; nlinarith) hpos
    (embeddedDiscrepancy_nonneg μ f _) (nbp_measure_lowerBound_div P hP ha hn hf μ)

end NBPLowerBounds

/-! ### Section 2: Deterministic Distributional Lower Bounds -/

section BPLowerBounds

/-- **Exact correlation–error identity**. -/
theorem sum_mul_signVal_eq_one_sub_two_mul_toOuterMeasure {X : Type*} [Fintype X]
    (μ : PMF X) (f g : X → Bool) :
    ∑ x : X, (μ x).toReal * signVal (f x) * signVal (g x) =
      1 - 2 * (μ.toOuterMeasure {x | g x ≠ f x}).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Cslib.Probability.PMF.sum_toReal μ,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_assoc, signVal_mul_signVal]; simp only [Set.mem_ofPred_eq, ne_eq]
  by_cases h : f x = g x <;>
    [rw [ite_eq_left h, ite_eq_right fun hne ↦ hne h.symm];
     rw [ite_eq_right h, ite_eq_left fun heq ↦ h heq.symm]] <;> ring

/-- **Exact correlation–error identity in terms of `PMF.errorProb`**. -/
theorem sum_mul_signVal_eq_one_sub_two_mul_errorProb {X : Type*} [Fintype X]
    (μ : PMF X) (f g : X → Bool) :
    ∑ x : X, (μ x).toReal * signVal (f x) * signVal (g x) =
      1 - 2 * Cslib.Probability.PMF.errorProb (fun x (h : X → Bool) ↦ f x = h x) μ g := by
  rw [Cslib.Probability.PMF.errorProb,
    show ({x | ¬ (f x = g x)} : Set X) = {x | g x ≠ f x} from Set.ext fun _ ↦ ne_comm]
  exact sum_mul_signVal_eq_one_sub_two_mul_toOuterMeasure μ f g

/-- **Triangle-inequality partition bound**. -/
theorem abs_sum_mul_signVal_le_of_embeddedPartition {ι : Type u} [Fintype ι] [DecidableEq ι]
    {m N : ℕ} (μ : PMF (ι → Bool)) (f g : (ι → Bool) → Bool)
    (R : Fin N → Set (ι → Bool)) (out : Fin N → Bool)
    (hrect : ∀ j : Fin N, IsEmbeddedRectangle m (R j))
    (hconst : ∀ j : Fin N, IsConstOn g (R j) (out j))
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j)) (huniv : (⋃ j : Fin N, R j) = Set.univ) :
    |∑ x : ι → Bool, (μ x).toReal * signVal (f x) * signVal (g x)| ≤
      (N : ℝ) * embeddedDiscrepancy μ f m := by
  classical
  have hsplit : ∑ x : ι → Bool, (μ x).toReal * signVal (f x) * signVal (g x) =
      ∑ j : Fin N, signVal (out j) *
        ∑ x : ι → Bool, if x ∈ R j then (μ x).toReal * signVal (f x) else 0 := by
    have h1 : ∑ x : ι → Bool, (μ x).toReal * signVal (f x) * signVal (g x) =
        ∑ x : ι → Bool, ∑ j : Fin N,
          if x ∈ R j then (μ x).toReal * signVal (f x) * signVal (g x) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ j : Fin N, R j by rw [huniv]; trivial)
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hjne; have hnot : x ∉ R j := fun hj ↦ Set.disjoint_left.mp (hdisj hjne) hj hj₀
        simp [hnot]
      · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx <;> [rw [hconst j x hx]; skip] <;> ring
  rw [hsplit]
  calc |∑ j : Fin N, signVal (out j) *
        ∑ x : ι → Bool, if x ∈ R j then (μ x).toReal * signVal (f x) else 0| ≤
        ∑ j : Fin N, |signVal (out j) *
          ∑ x : ι → Bool, if x ∈ R j then (μ x).toReal * signVal (f x) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, rectBias μ f (R j) := Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_mul, abs_signVal, one_mul, ← rectBias_eq_abs_sum]
    _ ≤ ∑ _j : Fin N, embeddedDiscrepancy μ f m :=
      Finset.sum_le_sum fun j _ ↦ rectBias_le_embeddedDiscrepancy μ f (hrect j)
    _ = (N : ℝ) * embeddedDiscrepancy μ f m := by simp

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

private lemma bp_distributional_of_partition {k a m : ℕ} (P : BranchingProgram ι Bool)
    (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) {ε : ℝ}
    (herr : (μ.toOuterMeasure {x | P.eval x ≠ f x}).toReal ≤ ε)
    (hpart : ∃ (N : ℕ) (R : Fin N → Set (ι → Bool)) (out : Fin N → Bool),
      N ≤ (2 * P.size + 1) ^ (k * a + 1) ∧ (∀ j : Fin N, IsEmbeddedRectangle m (R j)) ∧
        (∀ j : Fin N, IsConstOn P.eval (R j) (out j)) ∧
        Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧ (⋃ j : Fin N, R j) = Set.univ) :
    1 - 2 * ε ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * embeddedDiscrepancy μ f m := by
  obtain ⟨N, R, out, hN, hrect, hconst, hdisj, huniv⟩ := hpart
  have hcorr := abs_sum_mul_signVal_le_of_embeddedPartition
    μ f P.eval R out hrect hconst hdisj huniv
  rw [sum_mul_signVal_eq_one_sub_two_mul_toOuterMeasure] at hcorr
  exact ((show 1 - 2 * ε ≤ |1 - 2 * (μ.toOuterMeasure {x | P.eval x ≠ f x}).toReal| from
    le_trans (by linarith) (le_abs_self _)).trans hcorr).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (embeddedDiscrepancy_nonneg _ _ _))

private lemma bp_measure_cap_of_partition {k a m : ℕ} (P : BranchingProgram ι Bool)
    (μ : PMF (ι → Bool)) {f : (ι → Bool) → Bool} (hf : ∀ x, P.eval x = f x)
    (hm : 2 * m ≤ Fintype.card ι) {M : ℝ}
    (hcap : ∀ S : Set (ι → Bool), IsEmbeddedRectangle m S → IsMonochromaticOn f S →
      (μ.toOuterMeasure S).toReal ≤ M)
    (hpart : ∃ (N : ℕ) (R : Fin N → Set (ι → Bool)) (out : Fin N → Bool),
      N ≤ (2 * P.size + 1) ^ (k * a + 1) ∧ (∀ j : Fin N, IsEmbeddedRectangle m (R j)) ∧
        (∀ j : Fin N, IsConstOn P.eval (R j) (out j)) ∧
        Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧ (⋃ j : Fin N, R j) = Set.univ) :
    1 ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * M := by
  obtain ⟨N, R, out, hN, hrect, hconst, _, huniv⟩ := hpart
  have hM0 : 0 ≤ M := by
    simpa using hcap ∅ (isEmbeddedRectangle_empty (ι := ι) hm) ⟨false, fun _ hx ↦ False.elim hx⟩
  have h1 : (1 : ℝ) ≤ (N : ℝ) * M := by
    rw [show (1 : ℝ) = (μ.toOuterMeasure (⋃ j : Fin N, R j)).toReal by
      rw [huniv, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp [Cslib.Probability.PMF.sum_toReal]]
    exact (toOuterMeasure_toReal_iUnion_le_sum μ R).trans (by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        hcap (R j) (hrect j) ⟨out j, fun x hx ↦ by rw [← hf x]; exact hconst j x hx⟩)
  exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hM0)

private lemma uniform_mono_card_cap_to_measure_cap {f : (ι → Bool) → Bool} {m : ℕ} {M : ℝ}
    (hcap : ∀ S : Finset (ι → Bool), IsEmbeddedRectangle m (S : Set (ι → Bool)) →
      IsMonochromaticOn f (S : Set (ι → Bool)) → (S.card : ℝ) ≤ M) :
    ∀ S : Set (ι → Bool), IsEmbeddedRectangle m S → IsMonochromaticOn f S →
      ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure S).toReal ≤
        M / (2 : ℝ) ^ Fintype.card ι := fun S hS hmono ↦ by
  classical
  rw [uniform_toOuterMeasure_toReal_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa only [Finset.coe_filter, Finset.mem_univ, true_and] using
    hcap (Finset.univ.filter (· ∈ S)) (by simpa using hS) (by simpa using hmono)

private lemma bp_uniform_zero_err (P : BranchingProgram ι Bool) {f : (ι → Bool) → Bool}
    (hf : ∀ x, P.eval x = f x) :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | P.eval x ≠ f x}).toReal ≤ 0 := by
  rw [show {x | P.eval x ≠ f x} = (∅ : Set (ι → Bool)) from Set.ext fun x ↦ by simp [hf x]]; simp

/-- **Deterministic syntactic read-`k` distributional lower-bound criterion**. -/
theorem bp_distributional_lowerBound {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 1 ≤ a) (μ : PMF (ι → Bool))
    (f : (ι → Bool) → Bool) {ε : ℝ} (herr : (μ.toOuterMeasure {x | P.eval x ≠ f x}).toReal ≤ ε) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    1 - 2 * ε ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * embeddedDiscrepancy μ f m :=
  bp_distributional_of_partition P μ f herr (bp_trailPartition P hP ha)

/-- **Error-probability formulation of `bp_distributional_lowerBound`**. -/
theorem bp_distributional_lowerBound_errorProb {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 1 ≤ a) (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool)
    {ε : ℝ} (herr : Cslib.Probability.PMF.errorProb (fun x (h : (ι → Bool) → Bool) ↦ f x = h x)
      μ P.eval ≤ ε) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    1 - 2 * ε ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * embeddedDiscrepancy μ f m := by
  rw [Cslib.Probability.PMF.errorProb, show ({x | ¬ (f x = P.eval x)} : Set (ι → Bool)) =
    {x | P.eval x ≠ f x} from Set.ext fun _ ↦ ne_comm] at herr
  exact bp_distributional_lowerBound P hP ha μ f herr

/-- **Division specialization of `bp_distributional_lowerBound`**. -/
theorem bp_distributional_lowerBound_div {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) {ε : ℝ}
    (herr : (μ.toOuterMeasure {x | P.eval x ≠ f x}).toReal ≤ ε) :
    1 - 2 * ε ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) *
      embeddedDiscrepancy μ f (Fintype.card ι / 2 ^ (k + 3)) :=
  bp_distributional_of_partition P μ f herr (bp_trailPartition_div P hP ha hn)

/-- **Logarithmic size lower bound for deterministic syntactic read-`k` branching programs**. -/
theorem bp_log_size_lowerBound {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 1 ≤ a) (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool)
    {ε : ℝ} (hε : ε < 1 / 2) (herr : (μ.toOuterMeasure {x | P.eval x ≠ f x}).toReal ≤ ε) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    Real.log ((1 - 2 * ε) / embeddedDiscrepancy μ f m) / (k * a + 1 : ℝ) ≤
      Real.log (2 * P.size + 1 : ℝ) :=
  bp_log_size_of_distributional hε (embeddedDiscrepancy_nonneg μ f _)
    (bp_distributional_lowerBound P hP ha μ f herr)

/-- **Division specialization of `bp_log_size_lowerBound`**. -/
theorem bp_log_size_lowerBound_div {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) {ε : ℝ} (hε : ε < 1 / 2)
    (herr : (μ.toOuterMeasure {x | P.eval x ≠ f x}).toReal ≤ ε) :
    Real.log ((1 - 2 * ε) / embeddedDiscrepancy μ f (Fintype.card ι / 2 ^ (k + 3))) /
        (k * a + 1 : ℝ) ≤ Real.log (2 * P.size + 1 : ℝ) :=
  bp_log_size_of_distributional hε (embeddedDiscrepancy_nonneg μ f _)
    (bp_distributional_lowerBound_div P hP ha hn μ f herr)

/-- **Zero-error monochromatic-measure-cap lower bound for deterministic read-`k` BPs**. -/
theorem bp_measure_lowerBound_of_cap {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 1 ≤ a) (μ : PMF (ι → Bool))
    {f : (ι → Bool) → Bool} (hf : ∀ x, P.eval x = f x) {M : ℝ}
    (hcap : ∀ S : Set (ι → Bool),
      IsEmbeddedRectangle (if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
        (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0) S →
      IsMonochromaticOn f S → (μ.toOuterMeasure S).toReal ≤ M) :
    1 ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * M :=
  bp_measure_cap_of_partition P μ hf (brs_block_two_mul_le ι k a) hcap (bp_trailPartition P hP ha)

/-- **Division specialization of `bp_measure_lowerBound_of_cap`**. -/
theorem bp_measure_lowerBound_of_cap_div {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    (μ : PMF (ι → Bool)) {f : (ι → Bool) → Bool} (hf : ∀ x, P.eval x = f x) {M : ℝ}
    (hcap : ∀ S : Set (ι → Bool), IsEmbeddedRectangle (Fintype.card ι / 2 ^ (k + 3)) S →
      IsMonochromaticOn f S → (μ.toOuterMeasure S).toReal ≤ M) :
    1 ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * M :=
  bp_measure_cap_of_partition P μ hf (brs_div_two_mul_le ι k) hcap
    (bp_trailPartition_div P hP ha hn)

/-- **Zero-error uniform discrepancy lower bound for deterministic syntactic read-`k` BPs**. -/
theorem bp_card_lowerBound {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 1 ≤ a) {f : (ι → Bool) → Bool} (hf : ∀ x, P.eval x = f x) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    1 ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) *
      embeddedDiscrepancy (PMF.uniformOfFintype (ι → Bool)) f m := by
  simpa using bp_distributional_lowerBound P hP ha (PMF.uniformOfFintype (ι → Bool)) f
    (bp_uniform_zero_err P hf)

/-- **Division specialization of `bp_card_lowerBound`**. -/
theorem bp_card_lowerBound_div {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    {f : (ι → Bool) → Bool} (hf : ∀ x, P.eval x = f x) :
    1 ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) *
      embeddedDiscrepancy (PMF.uniformOfFintype (ι → Bool)) f (Fintype.card ι / 2 ^ (k + 3)) := by
  simpa using bp_distributional_lowerBound_div P hP ha hn (PMF.uniformOfFintype (ι → Bool)) f
    (bp_uniform_zero_err P hf)

/-- **Zero-error monochromatic-cardinality-cap lower bound for deterministic read-`k` BPs**. -/
theorem bp_card_lowerBound_of_cap {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 1 ≤ a) {f : (ι → Bool) → Bool}
    (hf : ∀ x, P.eval x = f x) {M : ℝ}
    (hcap : ∀ S : Finset (ι → Bool),
      IsEmbeddedRectangle (if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
        (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0) (S : Set (ι → Bool)) →
      IsMonochromaticOn f (S : Set (ι → Bool)) → (S.card : ℝ) ≤ M) :
    (2 : ℝ) ^ Fintype.card ι ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * M := by
  simpa only [one_mul] using div_pow_two_mul_le (bp_measure_lowerBound_of_cap P hP ha
    (PMF.uniformOfFintype (ι → Bool)) hf (uniform_mono_card_cap_to_measure_cap hcap))

/-- **Division specialization of `bp_card_lowerBound_of_cap`**. -/
theorem bp_card_lowerBound_of_cap_div {k a : ℕ} (P : BranchingProgram ι Bool)
    (hP : BPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    {f : (ι → Bool) → Bool} (hf : ∀ x, P.eval x = f x) {M : ℝ}
    (hcap : ∀ S : Finset (ι → Bool),
      IsEmbeddedRectangle (Fintype.card ι / 2 ^ (k + 3)) (S : Set (ι → Bool)) →
      IsMonochromaticOn f (S : Set (ι → Bool)) → (S.card : ℝ) ≤ M) :
    (2 : ℝ) ^ Fintype.card ι ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * M := by
  simpa only [one_mul] using div_pow_two_mul_le (bp_measure_lowerBound_of_cap_div P hP ha hn
    (PMF.uniformOfFintype (ι → Bool)) hf (uniform_mono_card_cap_to_measure_cap hcap))

private lemma robp_width_pow_le {n a : ℕ} {Z : Type v}
    (P : PaperLib.Computability.ROBP.{0, v, u} n Bool Z) (acc : Z → Bool) :
    (2 * (robpToBranchingProgram P acc).size + 1 : ℝ) ^ (1 * a + 1) ≤
      (2 * ((n + 1) * P.width) + 1 : ℝ) ^ (a + 1) := by
  have hsize : (2 * (robpToBranchingProgram P acc).size + 1 : ℝ) ≤
      (2 * ((n + 1) * P.width) + 1 : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.mul_le_mul_left 2 (size_robpToBranchingProgram P acc))
  simpa [one_mul] using pow_le_pow_left₀ (by positivity) hsize (a + 1)

/-- **Read-once branching program distributional lower bound** via `robpToBranchingProgram`. -/
theorem robp_distributional_lowerBound {n a : ℕ} {Z : Type v}
    (P : PaperLib.Computability.ROBP.{0, v, u} n Bool Z) (acc : Z → Bool) (ha : 1 ≤ a)
    (μ : PMF (Fin n → Bool)) (f : (Fin n → Bool) → Bool) {ε : ℝ}
    (herr : (μ.toOuterMeasure {x | acc (P.run x) ≠ f x}).toReal ≤ ε) :
    let m := if 16 * (n / a) < n - a then (n - a) / 8 else 0
    1 - 2 * ε ≤ (2 * ((n + 1) * P.width) + 1 : ℝ) ^ (a + 1) * embeddedDiscrepancy μ f m := by
  intro m
  have hbp := bp_distributional_lowerBound (k := 1) (a := a) (robpToBranchingProgram P acc)
    (isSyntacticReadOne_robpToBranchingProgram P acc) ha μ f
    (by simpa [eval_robpToBranchingProgram] using herr)
  rw [show (if 8 * 1 * 2 ^ 1 * (Fintype.card (Fin n) / a) < Fintype.card (Fin n) - 1 * a then
      (Fintype.card (Fin n) - 1 * a) / 2 ^ (1 + 2) else 0) = m by simp [m, Fintype.card_fin]] at hbp
  exact hbp.trans (mul_le_mul_of_nonneg_right (robp_width_pow_le P acc)
    (embeddedDiscrepancy_nonneg μ f m))

/-- **Division specialization of `robp_distributional_lowerBound`**. -/
theorem robp_distributional_lowerBound_div {n a : ℕ} {Z : Type v}
    (P : PaperLib.Computability.ROBP.{0, v, u} n Bool Z) (acc : Z → Bool)
    (ha : 20 ≤ a) (hn : 10 * a ≤ n) (μ : PMF (Fin n → Bool)) (f : (Fin n → Bool) → Bool) {ε : ℝ}
    (herr : (μ.toOuterMeasure {x | acc (P.run x) ≠ f x}).toReal ≤ ε) :
    1 - 2 * ε ≤
      (2 * ((n + 1) * P.width) + 1 : ℝ) ^ (a + 1) * embeddedDiscrepancy μ f (n / 16) := by
  have hbp := bp_distributional_lowerBound_div (k := 1) (a := a) (robpToBranchingProgram P acc)
    (isSyntacticReadOne_robpToBranchingProgram P acc) (by simpa using ha)
    (by simpa [Fintype.card_fin] using hn) μ f (by simpa [eval_robpToBranchingProgram] using herr)
  rw [show Fintype.card (Fin n) / 2 ^ (1 + 3) = n / 16 by rw [Fintype.card_fin]; norm_num] at hbp
  exact hbp.trans (mul_le_mul_of_nonneg_right (robp_width_pow_le P acc)
    (embeddedDiscrepancy_nonneg μ f (n / 16)))

end BPLowerBounds

/-! ### Section 3: Randomized Syntactic Read-`k` Programs and Yao Distributional Lifting -/

section YaoLifting

/-- The `Cslib.RandomizedCost` model on deterministic syntactic read-`k` branching programs over
`ι → Bool` with worst-case cost equal to node count `P.size`. -/
@[expose] def syntacticReadKCost (ι : Type u) [DecidableEq ι] (k : ℕ) :
    Cslib.RandomizedCost {P : BranchingProgram ι Bool // BPIsSyntacticReadK P k}
      (ι → Bool) Bool where
  eval P x := P.1.eval x
  cost P := P.1.size

private lemma exists_nbp_accepts_measure_ge_of_oneSided {ι : Type u} [Finite ι] {V : ℕ}
    (μ_alg : PMF (NBP ι Bool V)) (f : (ι → Bool) → Bool) {p : ℝ}
    (hsound : ∀ P ∈ μ_alg.support, ∀ x, P.Accepts x → f x = true)
    (hcomp : ∀ x, f x = true → p ≤ (μ_alg.toOuterMeasure {P | P.Accepts x}).toReal)
    (ν : PMF (ι → Bool)) : ∃ P ∈ μ_alg.support,
      p * (ν.toOuterMeasure {x | f x = true}).toReal ≤
        (ν.toOuterMeasure {x | P.Accepts x}).toReal := by
  by_cases hpos : 0 < (ν.toOuterMeasure {x | f x = true}).toReal
  · have hwitness := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff ν _).mp hpos
    let ν_pos := ν.filter {x | f x = true} hwitness
    have hfail : ∀ x ∈ ν_pos.support,
        (μ_alg.toOuterMeasure {P | ¬ P.Accepts x}).toReal ≤ 1 - p := fun x hx ↦ by
      have hc := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ_alg {P | P.Accepts x}
      change (μ_alg.toOuterMeasure {P | P.Accepts x}).toReal +
        (μ_alg.toOuterMeasure {P | ¬ P.Accepts x}).toReal = 1 at hc
      have hfx : f x = true := (by simpa [ν_pos] using hx : f x = true ∧ _).1
      linarith [hcomp x hfx]
    obtain ⟨P, hP_supp, hP_fail⟩ := Cslib.Probability.PMF.exists_mem_support_toOuterMeasure_le
      μ_alg ν_pos (fun P x ↦ ¬ P.Accepts x) hfail
    have hc2 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl ν_pos {x | P.Accepts x}
    change (ν_pos.toOuterMeasure {x | P.Accepts x}).toReal +
      (ν_pos.toOuterMeasure {x | ¬ P.Accepts x}).toReal = 1 at hc2
    have hfilter_eq : (ν_pos.toOuterMeasure {x | P.Accepts x}).toReal =
        (ν.toOuterMeasure {x | P.Accepts x}).toReal /
          (ν.toOuterMeasure {x | f x = true}).toReal := by
      classical
      let : Fintype ι := Fintype.ofFinite ι
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hx <;> [rw [Cslib.Probability.PMF.filter_apply_toReal]; skip] <;>
        [simp [hsound P hP_supp x hx]; simp]
    exact ⟨P, hP_supp, (le_div_iff₀ hpos).mp (hfilter_eq ▸ by linarith)⟩
  · obtain ⟨P, hP_supp⟩ := μ_alg.support_nonempty
    exact ⟨P, hP_supp, by
      rw [le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg, mul_zero]
      exact ENNReal.toReal_nonneg⟩

variable {ι : Type u} [DecidableEq ι]

/-- Evaluation in `syntacticReadKCost` is `BranchingProgram.eval`. -/
@[simp, grind =] theorem syntacticReadKCost_eval (k : ℕ)
    (P : {P : BranchingProgram ι Bool // BPIsSyntacticReadK P k}) (x : ι → Bool) :
    (syntacticReadKCost ι k).eval P x = P.1.eval x := rfl

/-- Cost in `syntacticReadKCost` is `BranchingProgram.size`. -/
@[simp, grind =] theorem syntacticReadKCost_cost (k : ℕ)
    (P : {P : BranchingProgram ι Bool // BPIsSyntacticReadK P k}) :
    (syntacticReadKCost ι k).cost P = P.1.size := rfl

/-- Distributional error against a Boolean function in `syntacticReadKCost`. -/
theorem syntacticReadKCost_distributionalError_eq (k : ℕ)
    (P : {P : BranchingProgram ι Bool // BPIsSyntacticReadK P k})
    (ν : PMF (ι → Bool)) (f : (ι → Bool) → Bool) :
    (syntacticReadKCost ι k).distributionalError P ν (fun x b ↦ f x = b) =
      (ν.toOuterMeasure {x | P.1.eval x ≠ f x}).toReal := by
  simp only [Cslib.RandomizedCost.distributionalError, Cslib.Probability.PMF.errorProb,
    syntacticReadKCost_eval,
    show ({x | ¬ (f x = P.1.eval x)} : Set (ι → Bool)) = {x | P.1.eval x ≠ f x} from
      Set.ext fun _ ↦ ne_comm]

/-- There exists a syntactic read-`k` branching program of cost `1`. -/
theorem syntacticReadKCost_exists_cost_one (k : ℕ) :
    ∃ P : {P : BranchingProgram ι Bool // BPIsSyntacticReadK P k},
      (syntacticReadKCost ι k).cost P = 1 :=
  ⟨⟨BranchingProgram.const ι Bool false,
    (bpIsSyntacticReadK_const (ι := ι) (α := Bool) false).mono (Nat.zero_le k)⟩, rfl⟩

/-- Public-coin randomized complexity is at most deterministic complexity. -/
theorem syntacticReadKCost_ecomplexity_le_detComplexity (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (R : (ι → Bool) → Bool → Prop) (A : Set (ι → Bool)) :
    (syntacticReadKCost ι k).ecomplexity ε R A ≤ (syntacticReadKCost ι k).detComplexity R A :=
  Cslib.RandomizedCost.ecomplexity_le_detComplexity hε

/-- Public-coin function complexity is at most deterministic complexity. -/
theorem syntacticReadKCost_ecomplexityFun_le_detComplexity (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (f : (ι → Bool) → Bool) : (syntacticReadKCost ι k).ecomplexityFun ε f ≤
      (syntacticReadKCost ι k).detComplexity (fun x b ↦ f x = b) Set.univ :=
  Cslib.RandomizedCost.ecomplexity_le_detComplexity hε

/-- Distributional complexity is at most public-coin complexity. -/
theorem syntacticReadKCost_distributionalComplexity_le_ecomplexity (k : ℕ) (ε : ℝ)
    (R : (ι → Bool) → Bool → Prop) {A : Set (ι → Bool)} {ν : PMF (ι → Bool)}
    (hν : ∀ x ∈ ν.support, x ∈ A) : (syntacticReadKCost ι k).distributionalComplexity ε R ν ≤
      (syntacticReadKCost ι k).ecomplexity ε R A :=
  Cslib.RandomizedCost.distributionalComplexity_le_ecomplexity hν

/-- Distributional complexity is at most public-coin function complexity. -/
theorem syntacticReadKCost_distributionalComplexity_le_ecomplexityFun (k : ℕ) (ε : ℝ)
    (f : (ι → Bool) → Bool) (ν : PMF (ι → Bool)) :
    (syntacticReadKCost ι k).distributionalComplexity ε (fun x b ↦ f x = b) ν ≤
      (syntacticReadKCost ι k).ecomplexityFun ε f :=
  Cslib.RandomizedCost.distributionalComplexity_le_ecomplexity (fun _ _ ↦ Set.mem_univ _)

/-- Public-coin complexity in `syntacticReadKCost` is antitone in the read budget `k`. -/
theorem syntacticReadKCost_ecomplexity_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (ε : ℝ)
    (R : (ι → Bool) → Bool → Prop) (A : Set (ι → Bool)) :
    (syntacticReadKCost ι k₂).ecomplexity ε R A ≤ (syntacticReadKCost ι k₁).ecomplexity ε R A :=
  Cslib.RandomizedCost.ecomplexity_comap_le (fun P ↦ ⟨P.1, P.2.mono hk⟩) id
    (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) (fun _ hx ↦ hx)

variable [Fintype ι]

/-- **Distributional lower bound in `syntacticReadKCost`**. -/
theorem syntacticReadKCost_distributional_lowerBound {k a S : ℕ} (ha : 1 ≤ a)
    {ε : ℝ} {f : (ι → Bool) → Bool} {ν : PMF (ι → Bool)}
    (hcomp : (syntacticReadKCost ι k).distributionalComplexity ε (fun x b ↦ f x = b) ν ≤ S) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) * embeddedDiscrepancy ν f m :=
  let ⟨P, herr, hsize⟩ := Cslib.RandomizedCost.distributionalComplexity_le_iff.mp hcomp
  bp_size_mono_lower P.1 hsize (embeddedDiscrepancy_nonneg ν f _) (bp_distributional_lowerBound
    P.1 P.2 ha ν f (by rwa [← syntacticReadKCost_distributionalError_eq k P ν f]))

/-- **Division specialization of `syntacticReadKCost_distributional_lowerBound`**. -/
theorem syntacticReadKCost_distributional_lowerBound_div {k a S : ℕ}
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    {ε : ℝ} {f : (ι → Bool) → Bool} {ν : PMF (ι → Bool)}
    (hcomp : (syntacticReadKCost ι k).distributionalComplexity ε (fun x b ↦ f x = b) ν ≤ S) :
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) *
      embeddedDiscrepancy ν f (Fintype.card ι / 2 ^ (k + 3)) :=
  let ⟨P, herr, hsize⟩ := Cslib.RandomizedCost.distributionalComplexity_le_iff.mp hcomp
  bp_size_mono_lower P.1 hsize (embeddedDiscrepancy_nonneg ν f _) (bp_distributional_lowerBound_div
    P.1 P.2 ha hn ν f (by rwa [← syntacticReadKCost_distributionalError_eq k P ν f]))

/-- **Yao distributional lifting (cost form)**. -/
theorem syntacticReadKCost_lowerBound {k a S : ℕ} (ha : 1 ≤ a) {ε : ℝ} {f : (ι → Bool) → Bool}
    (hcomp : (syntacticReadKCost ι k).ecomplexityFun ε f ≤ S) (ν : PMF (ι → Bool)) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) * embeddedDiscrepancy ν f m :=
  syntacticReadKCost_distributional_lowerBound ha
    ((syntacticReadKCost_distributionalComplexity_le_ecomplexityFun k ε f ν).trans hcomp)

/-- **Division specialization of `syntacticReadKCost_lowerBound`**. -/
theorem syntacticReadKCost_lowerBound_div {k a S : ℕ}
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι) {ε : ℝ} {f : (ι → Bool) → Bool}
    (hcomp : (syntacticReadKCost ι k).ecomplexityFun ε f ≤ S) (ν : PMF (ι → Bool)) :
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) *
      embeddedDiscrepancy ν f (Fintype.card ι / 2 ^ (k + 3)) :=
  syntacticReadKCost_distributional_lowerBound_div ha hn
    ((syntacticReadKCost_distributionalComplexity_le_ecomplexityFun k ε f ν).trans hcomp)

/-- **Logarithmic Yao size lower bound for `syntacticReadKCost`**. -/
theorem syntacticReadKCost_log_lowerBound {k a S : ℕ} (ha : 1 ≤ a)
    {ε : ℝ} (hε : ε < 1 / 2) {f : (ι → Bool) → Bool}
    (hcomp : (syntacticReadKCost ι k).ecomplexityFun ε f ≤ S) (ν : PMF (ι → Bool)) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    Real.log ((1 - 2 * ε) / embeddedDiscrepancy ν f m) / (k * a + 1 : ℝ) ≤
      Real.log (2 * S + 1 : ℝ) :=
  bp_log_size_of_distributional hε (embeddedDiscrepancy_nonneg ν f _)
    (syntacticReadKCost_lowerBound ha hcomp ν)

/-- **Division specialization of `syntacticReadKCost_log_lowerBound`**. -/
theorem syntacticReadKCost_log_lowerBound_div {k a S : ℕ}
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι) {ε : ℝ} (hε : ε < 1 / 2)
    {f : (ι → Bool) → Bool} (hcomp : (syntacticReadKCost ι k).ecomplexityFun ε f ≤ S)
    (ν : PMF (ι → Bool)) :
    Real.log ((1 - 2 * ε) / embeddedDiscrepancy ν f (Fintype.card ι / 2 ^ (k + 3))) /
        (k * a + 1 : ℝ) ≤ Real.log (2 * S + 1 : ℝ) :=
  bp_log_size_of_distributional hε (embeddedDiscrepancy_nonneg ν f _)
    (syntacticReadKCost_lowerBound_div ha hn hcomp ν)

/-- **Strict `ℕ∞` lower bound on `ecomplexityFun` in `syntacticReadKCost`**. -/
theorem lt_syntacticReadKCost_ecomplexityFun {k a S : ℕ} (ha : 1 ≤ a)
    {ε : ℝ} {f : (ι → Bool) → Bool} (ν : PMF (ι → Bool))
    (hlt : (2 * S + 1 : ℝ) ^ (k * a + 1) * embeddedDiscrepancy ν f
        (if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
          (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0) < 1 - 2 * ε) :
    (S : ℕ∞) < (syntacticReadKCost ι k).ecomplexityFun ε f := by
  by_contra hle; exact not_lt_of_ge (syntacticReadKCost_lowerBound ha (not_lt.mp hle) ν) hlt

/-- **Lower bound `(S + 1 : ℕ∞) ≤ ecomplexityFun` in `syntacticReadKCost`**. -/
theorem le_syntacticReadKCost_ecomplexityFun {k a S : ℕ} (ha : 1 ≤ a)
    {ε : ℝ} {f : (ι → Bool) → Bool} (ν : PMF (ι → Bool))
    (hlt : (2 * S + 1 : ℝ) ^ (k * a + 1) * embeddedDiscrepancy ν f
        (if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
          (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0) < 1 - 2 * ε) :
    ((S + 1 : ℕ) : ℕ∞) ≤ (syntacticReadKCost ι k).ecomplexityFun ε f := by
  simpa using Order.add_one_le_of_lt (lt_syntacticReadKCost_ecomplexityFun ha ν hlt)

/-- **Yao distributional lifting (direct `PMF` mixture form)**. -/
theorem randomizedBP_lowerBound {k a S : ℕ} (ha : 1 ≤ a)
    (μ_alg : PMF (BranchingProgram ι Bool)) (f : (ι → Bool) → Bool) {ε : ℝ}
    (hsupp : ∀ P ∈ μ_alg.support, BPIsSyntacticReadK P k ∧ P.size ≤ S)
    (herr : ∀ x : ι → Bool, (μ_alg.toOuterMeasure {P | P.eval x ≠ f x}).toReal ≤ ε)
    (ν : PMF (ι → Bool)) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) * embeddedDiscrepancy ν f m :=
  let ⟨P, hP_supp, hP_err⟩ := Cslib.Probability.PMF.exists_mem_support_toOuterMeasure_le
    μ_alg ν (fun P x ↦ P.eval x ≠ f x) (fun x _ ↦ herr x)
  bp_size_mono_lower P (hsupp P hP_supp).2 (embeddedDiscrepancy_nonneg ν f _)
    (bp_distributional_lowerBound P (hsupp P hP_supp).1 ha ν f hP_err)

/-- **Division specialization of `randomizedBP_lowerBound`**. -/
theorem randomizedBP_lowerBound_div {k a S : ℕ}
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    (μ_alg : PMF (BranchingProgram ι Bool)) (f : (ι → Bool) → Bool) {ε : ℝ}
    (hsupp : ∀ P ∈ μ_alg.support, BPIsSyntacticReadK P k ∧ P.size ≤ S)
    (herr : ∀ x : ι → Bool, (μ_alg.toOuterMeasure {P | P.eval x ≠ f x}).toReal ≤ ε)
    (ν : PMF (ι → Bool)) :
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) *
      embeddedDiscrepancy ν f (Fintype.card ι / 2 ^ (k + 3)) :=
  let ⟨P, hP_supp, hP_err⟩ := Cslib.Probability.PMF.exists_mem_support_toOuterMeasure_le
    μ_alg ν (fun P x ↦ P.eval x ≠ f x) (fun x _ ↦ herr x)
  bp_size_mono_lower P (hsupp P hP_supp).2 (embeddedDiscrepancy_nonneg ν f _)
    (bp_distributional_lowerBound_div P (hsupp P hP_supp).1 ha hn ν f hP_err)

/-- **Logarithmic size lower bound for randomized syntactic read-`k` branching programs**. -/
theorem randomizedBP_log_lowerBound {k a S : ℕ} (ha : 1 ≤ a)
    (μ_alg : PMF (BranchingProgram ι Bool)) (f : (ι → Bool) → Bool) {ε : ℝ} (hε : ε < 1 / 2)
    (hsupp : ∀ P ∈ μ_alg.support, BPIsSyntacticReadK P k ∧ P.size ≤ S)
    (herr : ∀ x : ι → Bool, (μ_alg.toOuterMeasure {P | P.eval x ≠ f x}).toReal ≤ ε)
    (ν : PMF (ι → Bool)) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    Real.log ((1 - 2 * ε) / embeddedDiscrepancy ν f m) / (k * a + 1 : ℝ) ≤
      Real.log (2 * S + 1 : ℝ) :=
  bp_log_size_of_distributional hε (embeddedDiscrepancy_nonneg ν f _)
    (randomizedBP_lowerBound ha μ_alg f hsupp herr ν)

/-- **Division specialization of `randomizedBP_log_lowerBound`**. -/
theorem randomizedBP_log_lowerBound_div {k a S : ℕ}
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    (μ_alg : PMF (BranchingProgram ι Bool)) (f : (ι → Bool) → Bool) {ε : ℝ} (hε : ε < 1 / 2)
    (hsupp : ∀ P ∈ μ_alg.support, BPIsSyntacticReadK P k ∧ P.size ≤ S)
    (herr : ∀ x : ι → Bool, (μ_alg.toOuterMeasure {P | P.eval x ≠ f x}).toReal ≤ ε)
    (ν : PMF (ι → Bool)) :
    Real.log ((1 - 2 * ε) / embeddedDiscrepancy ν f (Fintype.card ι / 2 ^ (k + 3))) /
        (k * a + 1 : ℝ) ≤ Real.log (2 * S + 1 : ℝ) :=
  bp_log_size_of_distributional hε (embeddedDiscrepancy_nonneg ν f _)
    (randomizedBP_lowerBound_div ha hn μ_alg f hsupp herr ν)

/-- **One-sided randomized NBP Yao lifting**. -/
theorem randomizedNBP_oneSided_lowerBound {V k a S : ℕ} (ha : 1 ≤ a)
    (μ_alg : PMF (NBP ι Bool V)) (f : (ι → Bool) → Bool) {p : ℝ}
    (hsupp : ∀ P ∈ μ_alg.support,
      NBPIsSyntacticReadK P k ∧ P.size ≤ S ∧ ∀ x, P.Accepts x → f x = true)
    (hcomp : ∀ x, f x = true → p ≤ (μ_alg.toOuterMeasure {P | P.Accepts x}).toReal)
    (ν : PMF (ι → Bool)) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    p * (ν.toOuterMeasure {x | f x = true}).toReal ≤
      (S + V ^ 2 + 1 : ℝ) ^ (k * a) * embeddedDiscrepancy ν f m :=
  let ⟨P, hP, hm⟩ := exists_nbp_accepts_measure_ge_of_oneSided μ_alg f
    (fun P hP ↦ (hsupp P hP).2.2) hcomp ν
  nbp_size_mono_lower P (hsupp P hP).2.1 (embeddedDiscrepancy_nonneg ν f _)
    (hm.trans (nbp_accepts_measure_le_of_imp P (hsupp P hP).1 ha (hsupp P hP).2.2 ν))

/-- **Division specialization of `randomizedNBP_oneSided_lowerBound`**. -/
theorem randomizedNBP_oneSided_lowerBound_div {V k a S : ℕ}
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    (μ_alg : PMF (NBP ι Bool V)) (f : (ι → Bool) → Bool) {p : ℝ}
    (hsupp : ∀ P ∈ μ_alg.support,
      NBPIsSyntacticReadK P k ∧ P.size ≤ S ∧ ∀ x, P.Accepts x → f x = true)
    (hcomp : ∀ x, f x = true → p ≤ (μ_alg.toOuterMeasure {P | P.Accepts x}).toReal)
    (ν : PMF (ι → Bool)) :
    p * (ν.toOuterMeasure {x | f x = true}).toReal ≤ (S + V ^ 2 + 1 : ℝ) ^ (k * a) *
      embeddedDiscrepancy ν f (Fintype.card ι / 2 ^ (k + 3)) :=
  let ⟨P, hP, hm⟩ := exists_nbp_accepts_measure_ge_of_oneSided μ_alg f
    (fun P hP ↦ (hsupp P hP).2.2) hcomp ν
  nbp_size_mono_lower P (hsupp P hP).2.1 (embeddedDiscrepancy_nonneg ν f _)
    (hm.trans (nbp_accepts_measure_le_of_imp_div P (hsupp P hP).1 ha hn (hsupp P hP).2.2 ν))

/-- **Logarithmic size lower bound for one-sided randomized syntactic read-`k` NBPs**. -/
theorem randomizedNBP_oneSided_log_lowerBound {V k a S : ℕ} (hk : 0 < k) (ha : 1 ≤ a)
    (μ_alg : PMF (NBP ι Bool V)) (f : (ι → Bool) → Bool) {p : ℝ} (hp : 0 < p)
    (hsupp : ∀ P ∈ μ_alg.support,
      NBPIsSyntacticReadK P k ∧ P.size ≤ S ∧ ∀ x, P.Accepts x → f x = true)
    (hcomp : ∀ x, f x = true → p ≤ (μ_alg.toOuterMeasure {P | P.Accepts x}).toReal)
    (ν : PMF (ι → Bool)) (hpos : 0 < (ν.toOuterMeasure {x | f x = true}).toReal) :
    let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
      (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
    Real.log (p * (ν.toOuterMeasure {x | f x = true}).toReal / embeddedDiscrepancy ν f m) /
        (k * a : ℝ) ≤ Real.log (S + V ^ 2 + 1 : ℝ) :=
  nbp_log_div_of_measure_le hk ha (mul_pos hp hpos) (embeddedDiscrepancy_nonneg ν f _)
    (randomizedNBP_oneSided_lowerBound ha μ_alg f hsupp hcomp ν)

/-- **Division specialization of `randomizedNBP_oneSided_log_lowerBound`**. -/
theorem randomizedNBP_oneSided_log_lowerBound_div {V k a S : ℕ} (hk : 0 < k)
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    (μ_alg : PMF (NBP ι Bool V)) (f : (ι → Bool) → Bool) {p : ℝ} (hp : 0 < p)
    (hsupp : ∀ P ∈ μ_alg.support,
      NBPIsSyntacticReadK P k ∧ P.size ≤ S ∧ ∀ x, P.Accepts x → f x = true)
    (hcomp : ∀ x, f x = true → p ≤ (μ_alg.toOuterMeasure {P | P.Accepts x}).toReal)
    (ν : PMF (ι → Bool)) (hpos : 0 < (ν.toOuterMeasure {x | f x = true}).toReal) :
    Real.log (p * (ν.toOuterMeasure {x | f x = true}).toReal /
        embeddedDiscrepancy ν f (Fintype.card ι / 2 ^ (k + 3))) / (k * a : ℝ) ≤
      Real.log (S + V ^ 2 + 1 : ℝ) :=
  nbp_log_div_of_measure_le hk (by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; nlinarith)
    (mul_pos hp hpos) (embeddedDiscrepancy_nonneg ν f _)
    (randomizedNBP_oneSided_lowerBound_div ha hn μ_alg f hsupp hcomp ν)

end YaoLifting

/-! ### Section 4: Communication Discrepancy Bridge -/

section CommunicationBridge

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **Uniform embedded discrepancy from slice communication discrepancy**. -/
theorem embeddedDiscrepancy_uniform_le_of_forall_discrepancy (f : (ι → Bool) → Bool) (m : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdisc : ∀ (P : VariablePartition ι m) (w : P.W → Bool),
      Cslib.Communication.discrepancy (PMF.uniformOfFintype ((P.A → Bool) × (P.B → Bool)))
        (fun xA xB ↦ f (P.combine xA xB w)) ≤ δ) :
    embeddedDiscrepancy (PMF.uniformOfFintype (ι → Bool)) f m ≤ δ := by
  by_cases hm : 2 * m ≤ Fintype.card ι
  · obtain ⟨_, ⟨R, hR⟩, hS⟩ :=
      exists_rectBias_eq_embeddedDiscrepancy (PMF.uniformOfFintype (ι → Bool)) f hm
    rw [← hS, ← hR]
    exact (rectBias_uniform_le_iSup_discrepancy R f).trans (ciSup_le (hdisc R.part))
  · rw [embeddedDiscrepancy_eq_zero_of_lt _ _ (not_le.mp hm)]; exact hδ

private lemma trans_mul_disc {f : (ι → Bool) → Bool} {m : ℕ} {lhs B δ : ℝ} (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hle : lhs ≤ B * embeddedDiscrepancy (PMF.uniformOfFintype (ι → Bool)) f m)
    (hdisc : ∀ (P : VariablePartition ι m) (w : P.W → Bool), Cslib.Communication.discrepancy
      (PMF.uniformOfFintype ((P.A → Bool) × (P.B → Bool)))
      (fun xA xB ↦ f (P.combine xA xB w)) ≤ δ) : lhs ≤ B * δ :=
  hle.trans <| mul_le_mul_of_nonneg_left
    (embeddedDiscrepancy_uniform_le_of_forall_discrepancy f m hδ hdisc) hB

/-- **Communication-discrepancy lower bound for syntactic read-`k` NBPs (measure form)**. -/
theorem nbp_measure_lowerBound_uniform_of_discrepancy {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 1 ≤ a) {f : (ι → Bool) → Bool}
    (hf : ∀ x, P.Accepts x ↔ f x = true) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdisc : ∀ (Part : VariablePartition ι (if 8 * k * 2 ^ k * (Fintype.card ι / a) <
        Fintype.card ι - k * a then (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0))
      (w : Part.W → Bool), Cslib.Communication.discrepancy
        (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | f x = true}).toReal ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * δ :=
  trans_mul_disc (by positivity) hδ
    (nbp_measure_lowerBound P hP ha hf (PMF.uniformOfFintype (ι → Bool))) hdisc

/-- **Division specialization of `nbp_measure_lowerBound_uniform_of_discrepancy`**. -/
theorem nbp_measure_lowerBound_uniform_of_discrepancy_div {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    {f : (ι → Bool) → Bool} (hf : ∀ x, P.Accepts x ↔ f x = true) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdisc : ∀ (Part : VariablePartition ι (Fintype.card ι / 2 ^ (k + 3))) (w : Part.W → Bool),
      Cslib.Communication.discrepancy (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | f x = true}).toReal ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * δ :=
  trans_mul_disc (by positivity) hδ
    (nbp_measure_lowerBound_div P hP ha hn hf (PMF.uniformOfFintype (ι → Bool))) hdisc

/-- **Communication-discrepancy lower bound for syntactic read-`k` NBPs (cardinality form)**. -/
theorem nbp_card_lowerBound_of_discrepancy {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 1 ≤ a) {f : (ι → Bool) → Bool}
    (hf : ∀ x, P.Accepts x ↔ f x = true) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdisc : ∀ (Part : VariablePartition ι (if 8 * k * 2 ^ k * (Fintype.card ι / a) <
        Fintype.card ι - k * a then (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0))
      (w : Part.W → Bool), Cslib.Communication.discrepancy
        (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    ((Finset.univ.filter fun x ↦ f x = true).card : ℝ) ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * (2 : ℝ) ^ Fintype.card ι * δ :=
  trans_mul_disc (by positivity) hδ (nbp_card_lowerBound P hP ha hf) hdisc

/-- **Division specialization of `nbp_card_lowerBound_of_discrepancy`**. -/
theorem nbp_card_lowerBound_of_discrepancy_div {V k a : ℕ} (P : NBP ι Bool V)
    (hP : NBPIsSyntacticReadK P k) (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    {f : (ι → Bool) → Bool} (hf : ∀ x, P.Accepts x ↔ f x = true) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdisc : ∀ (Part : VariablePartition ι (Fintype.card ι / 2 ^ (k + 3))) (w : Part.W → Bool),
      Cslib.Communication.discrepancy (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    ((Finset.univ.filter fun x ↦ f x = true).card : ℝ) ≤
      (P.size + V ^ 2 + 1 : ℝ) ^ (k * a) * (2 : ℝ) ^ Fintype.card ι * δ :=
  trans_mul_disc (by positivity) hδ (nbp_card_lowerBound_div P hP ha hn hf) hdisc

/-- **Communication-discrepancy lower bound for deterministic syntactic read-`k` BPs**. -/
theorem bp_distributional_lowerBound_uniform_of_discrepancy {k a : ℕ}
    (P : BranchingProgram ι Bool) (hP : BPIsSyntacticReadK P k) (ha : 1 ≤ a)
    (f : (ι → Bool) → Bool) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (herr : ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | P.eval x ≠ f x}).toReal ≤ ε)
    (hdisc : ∀ (Part : VariablePartition ι (if 8 * k * 2 ^ k * (Fintype.card ι / a) <
        Fintype.card ι - k * a then (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0))
      (w : Part.W → Bool), Cslib.Communication.discrepancy
        (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    1 - 2 * ε ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * δ :=
  trans_mul_disc (by positivity) hδ
    (bp_distributional_lowerBound P hP ha (PMF.uniformOfFintype (ι → Bool)) f herr) hdisc

/-- **Division specialization of `bp_distributional_lowerBound_uniform_of_discrepancy`**. -/
theorem bp_distributional_lowerBound_uniform_of_discrepancy_div {k a : ℕ}
    (P : BranchingProgram ι Bool) (hP : BPIsSyntacticReadK P k)
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι) (f : (ι → Bool) → Bool)
    {ε δ : ℝ} (hδ : 0 ≤ δ)
    (herr : ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | P.eval x ≠ f x}).toReal ≤ ε)
    (hdisc : ∀ (Part : VariablePartition ι (Fintype.card ι / 2 ^ (k + 3))) (w : Part.W → Bool),
      Cslib.Communication.discrepancy (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    1 - 2 * ε ≤ (2 * P.size + 1 : ℝ) ^ (k * a + 1) * δ :=
  trans_mul_disc (by positivity) hδ
    (bp_distributional_lowerBound_div P hP ha hn (PMF.uniformOfFintype (ι → Bool)) f herr) hdisc

/-- **Communication-discrepancy lower bound in `syntacticReadKCost`**. -/
theorem syntacticReadKCost_lowerBound_uniform_of_discrepancy {k a S : ℕ} (ha : 1 ≤ a)
    {ε δ : ℝ} (hδ : 0 ≤ δ) {f : (ι → Bool) → Bool}
    (hcomp : (syntacticReadKCost ι k).ecomplexityFun ε f ≤ S)
    (hdisc : ∀ (Part : VariablePartition ι (if 8 * k * 2 ^ k * (Fintype.card ι / a) <
        Fintype.card ι - k * a then (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0))
      (w : Part.W → Bool), Cslib.Communication.discrepancy
        (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) * δ :=
  trans_mul_disc (by positivity) hδ
    (syntacticReadKCost_lowerBound ha hcomp (PMF.uniformOfFintype (ι → Bool))) hdisc

/-- **Division specialization of `syntacticReadKCost_lowerBound_uniform_of_discrepancy`**. -/
theorem syntacticReadKCost_lowerBound_uniform_of_discrepancy_div {k a S : ℕ}
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι) {ε δ : ℝ} (hδ : 0 ≤ δ)
    {f : (ι → Bool) → Bool} (hcomp : (syntacticReadKCost ι k).ecomplexityFun ε f ≤ S)
    (hdisc : ∀ (Part : VariablePartition ι (Fintype.card ι / 2 ^ (k + 3))) (w : Part.W → Bool),
      Cslib.Communication.discrepancy (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) * δ :=
  trans_mul_disc (by positivity) hδ
    (syntacticReadKCost_lowerBound_div ha hn hcomp (PMF.uniformOfFintype (ι → Bool))) hdisc

/-- **Communication-discrepancy lower bound for randomized syntactic read-`k` BP mixtures**. -/
theorem randomizedBP_lowerBound_uniform_of_discrepancy {k a S : ℕ} (ha : 1 ≤ a)
    (μ_alg : PMF (BranchingProgram ι Bool)) (f : (ι → Bool) → Bool) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hsupp : ∀ P ∈ μ_alg.support, BPIsSyntacticReadK P k ∧ P.size ≤ S)
    (herr : ∀ x : ι → Bool, (μ_alg.toOuterMeasure {P | P.eval x ≠ f x}).toReal ≤ ε)
    (hdisc : ∀ (Part : VariablePartition ι (if 8 * k * 2 ^ k * (Fintype.card ι / a) <
        Fintype.card ι - k * a then (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0))
      (w : Part.W → Bool), Cslib.Communication.discrepancy
        (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) * δ :=
  trans_mul_disc (by positivity) hδ
    (randomizedBP_lowerBound ha μ_alg f hsupp herr (PMF.uniformOfFintype (ι → Bool))) hdisc

/-- **Division specialization of `randomizedBP_lowerBound_uniform_of_discrepancy`**. -/
theorem randomizedBP_lowerBound_uniform_of_discrepancy_div {k a S : ℕ}
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    (μ_alg : PMF (BranchingProgram ι Bool)) (f : (ι → Bool) → Bool) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hsupp : ∀ P ∈ μ_alg.support, BPIsSyntacticReadK P k ∧ P.size ≤ S)
    (herr : ∀ x : ι → Bool, (μ_alg.toOuterMeasure {P | P.eval x ≠ f x}).toReal ≤ ε)
    (hdisc : ∀ (Part : VariablePartition ι (Fintype.card ι / 2 ^ (k + 3))) (w : Part.W → Bool),
      Cslib.Communication.discrepancy (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    1 - 2 * ε ≤ (2 * S + 1 : ℝ) ^ (k * a + 1) * δ :=
  trans_mul_disc (by positivity) hδ
    (randomizedBP_lowerBound_div ha hn μ_alg f hsupp herr (PMF.uniformOfFintype (ι → Bool))) hdisc

/-- **Communication-discrepancy lower bound for one-sided randomized syntactic read-`k` NBPs**. -/
theorem randomizedNBP_oneSided_lowerBound_uniform_of_discrepancy {V k a S : ℕ} (ha : 1 ≤ a)
    (μ_alg : PMF (NBP ι Bool V)) (f : (ι → Bool) → Bool) {p δ : ℝ} (hδ : 0 ≤ δ)
    (hsupp : ∀ P ∈ μ_alg.support,
      NBPIsSyntacticReadK P k ∧ P.size ≤ S ∧ ∀ x, P.Accepts x → f x = true)
    (hcomp : ∀ x, f x = true → p ≤ (μ_alg.toOuterMeasure {P | P.Accepts x}).toReal)
    (hdisc : ∀ (Part : VariablePartition ι (if 8 * k * 2 ^ k * (Fintype.card ι / a) <
        Fintype.card ι - k * a then (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0))
      (w : Part.W → Bool), Cslib.Communication.discrepancy
        (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    p * ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | f x = true}).toReal ≤
      (S + V ^ 2 + 1 : ℝ) ^ (k * a) * δ :=
  trans_mul_disc (by positivity) hδ (randomizedNBP_oneSided_lowerBound ha μ_alg f hsupp hcomp
    (PMF.uniformOfFintype (ι → Bool))) hdisc

/-- **Division specialization of `randomizedNBP_oneSided_lowerBound_uniform_of_discrepancy`**. -/
theorem randomizedNBP_oneSided_lowerBound_uniform_of_discrepancy_div {V k a S : ℕ}
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι)
    (μ_alg : PMF (NBP ι Bool V)) (f : (ι → Bool) → Bool) {p δ : ℝ} (hδ : 0 ≤ δ)
    (hsupp : ∀ P ∈ μ_alg.support,
      NBPIsSyntacticReadK P k ∧ P.size ≤ S ∧ ∀ x, P.Accepts x → f x = true)
    (hcomp : ∀ x, f x = true → p ≤ (μ_alg.toOuterMeasure {P | P.Accepts x}).toReal)
    (hdisc : ∀ (Part : VariablePartition ι (Fintype.card ι / 2 ^ (k + 3))) (w : Part.W → Bool),
      Cslib.Communication.discrepancy (PMF.uniformOfFintype ((Part.A → Bool) × (Part.B → Bool)))
        (fun xA xB ↦ f (Part.combine xA xB w)) ≤ δ) :
    p * ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | f x = true}).toReal ≤
      (S + V ^ 2 + 1 : ℝ) ^ (k * a) * δ :=
  trans_mul_disc (by positivity) hδ (randomizedNBP_oneSided_lowerBound_div ha hn μ_alg f hsupp
    hcomp (PMF.uniformOfFintype (ι → Bool))) hdisc

end CommunicationBridge

/-! ### Section 5: Non-Degenerate Witnesses -/

section Witnesses

private noncomputable def parityBP200 : BranchingProgram (Fin 200) Bool :=
  robpToBranchingProgram (PaperLib.Computability.parityROBP 200) id

private def parity200 (x : Fin 200 → Bool) : Bool := (List.ofFn x).foldr bne false

private lemma foldr_bne_false_replicate (m : ℕ) :
    (List.replicate m false).foldr bne false = false :=
  Nat.recOn m rfl fun _ ih ↦ by simp [List.replicate_succ, ih]

private lemma list_ofFn_eq_true_replicate (m : ℕ) :
    List.ofFn (fun i : Fin (m + 1) ↦ decide (i = 0)) = true :: List.replicate m false := by
  rw [List.ofFn_succ]; congr 1
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [Fin.succ_ne_zero]

example : let x0 : Fin 200 → Bool := fun i ↦ decide (i = 0)
    1 ≤ (2 * parityBP200.size + 1 : ℝ) ^ 21 *
      embeddedDiscrepancy (PMF.uniformOfFintype (Fin 200 → Bool)) parity200 12 ∧
    0 < embeddedDiscrepancy (PMF.uniformOfFintype (Fin 200 → Bool)) parity200 12 ∧
    (syntacticReadKCost (Fin 200) 1).ecomplexityFun 0 parity200 ≤ parityBP200.size ∧
    0 < ((PMF.pure x0).toOuterMeasure {x | parity200 x = true}).toReal ∧
    ((PMF.pure x0).toOuterMeasure {x | parity200 x = true}).toReal ≤
      (parityBP200.toNBP.size + (parityBP200.size + 2) ^ 2 + 1 : ℝ) ^ 20 *
        embeddedDiscrepancy (PMF.pure x0) parity200 12 := by
  intro x0
  have hev : ∀ x, parityBP200.eval x = parity200 x := fun x ↦ by
    rw [parityBP200, eval_robpToBranchingProgram]; exact PaperLib.Computability.parityROBP_run 200 x
  have hsol : (syntacticReadKCost (Fin 200) 1).Solves
      (PMF.pure ⟨parityBP200, isSyntacticReadOne_robpToBranchingProgram _ id⟩) 0
      (fun x b ↦ parity200 x = b) Set.univ :=
    Cslib.RandomizedCost.solves_pure (fun x _ ↦ by simp only [syntacticReadKCost_eval, hev]) le_rfl
  have hcomp : (syntacticReadKCost (Fin 200) 1).ecomplexityFun 0 parity200 ≤ parityBP200.size :=
    (Cslib.RandomizedCost.ecomplexity_le_maxCost hsol).trans (by simp [syntacticReadKCost_cost])
  have hmain : 1 ≤ (2 * parityBP200.size + 1 : ℝ) ^ 21 *
      embeddedDiscrepancy (PMF.uniformOfFintype (Fin 200 → Bool)) parity200 12 := by
    simpa only [Fintype.card_fin, one_mul, mul_zero, sub_zero, show 200 / 2 ^ (1 + 3) = 12 by
      decide] using syntacticReadKCost_lowerBound_div (k := 1) (a := 20) (by norm_num)
      (by rw [Fintype.card_fin]) hcomp (PMF.uniformOfFintype (Fin 200 → Bool))
  have hacc : ∀ x, parityBP200.toNBP.Accepts x ↔ parity200 x = true := fun x ↦ by
    rw [parityBP200, accepts_robp_toNBP_iff, PaperLib.Computability.parityROBP_run]; rfl
  refine ⟨hmain, ?_, hcomp, (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr ⟨x0, by
    change parity200 x0 = true; dsimp only [parity200, x0]
    rw [list_ofFn_eq_true_replicate 199, List.foldr_cons, foldr_bne_false_replicate]; rfl,
    by simp⟩, ?_⟩
  · by_contra hnot
    rw [le_antisymm (not_lt.mp hnot) (embeddedDiscrepancy_nonneg _ _ _), mul_zero] at hmain
    linarith
  · simpa only [Fintype.card_fin, one_mul, show 200 / 2 ^ (1 + 3) = 12 by decide, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat] using randomizedNBP_oneSided_lowerBound_div (k := 1) (a := 20)
      (by norm_num) (by rw [Fintype.card_fin]) (PMF.pure parityBP200.toNBP) parity200 (p := 1)
      (fun P hP ↦ by
        rw [PMF.support_pure, Set.mem_singleton_iff] at hP; subst hP
        exact ⟨isSyntacticReadOne_robp_toNBP _ id, le_rfl, fun x hx ↦ (hacc x).mp hx⟩)
      (fun x hx ↦ by
        have h : parityBP200.toNBP.Accepts x := (hacc x).mpr hx; simp [h]) (PMF.pure x0)

end Witnesses

end PaperLib.Computability.Circuit.ReadKBranchingProgram
