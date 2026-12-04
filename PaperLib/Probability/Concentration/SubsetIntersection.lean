module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Subset Intersection Moments and Concentration

Finite-population hypergeometric intersection moment bounds and Chebyshev lower-tail concentration
for uniform fixed-size subsets `(Finset.univ : Finset α).powersetCard s` of a finite ambient set
`α`:

1. **Uniform subset containment counts (`card_powersetCard_filter_mem`,
   `card_powersetCard_filter_mem_pair`)**: exact counts of `s`-subsets containing a fixed element
   or a fixed pair of distinct elements.
2. **Hypergeometric intersection moments (`mean_card_inter_powersetCard`,
   `secondMoment_card_inter_powersetCard_le`, `variance_card_inter_powersetCard_le`)**:
   exact hypergeometric mean `μ = S.card * s / Fintype.card α` and negative-covariance second-moment
   (`≤ μ + μ ^ 2`) and variance (`≤ μ`) upper bounds.
3. **Chebyshev lower-tail bound (`prob_card_inter_lt_half_mean_le`)**: whenever `1 < μ`, the
   fraction of `s`-subsets `D` satisfying `(S ∩ D).card < μ / 2` is at most `4 / μ`.
4. **Non-vacuity witness (`exists_nontrivial_subsetIntersection_witness`)**: explicit witness on
   `Fin 8` with `S = {0, 1, 2, 3}` and `s = 4` (`μ = 2`), verifying exact mean, positive variance
   at most `μ`, second moment bound `μ + μ ^ 2`, and nontrivial lower-tail probability
   `0 < prob ≤ 4 / μ` (here `((S ∩ D).card : ℝ) < 1` iff `(S ∩ D).card = 0`, which occurs on
   `D = {4, 5, 6, 7}`).

## Main declarations

* `ProbabilityTheory.card_powersetCard_filter_mem`,
  `ProbabilityTheory.card_powersetCard_filter_mem_pair`.
* `ProbabilityTheory.mean_card_inter_powersetCard`,
  `ProbabilityTheory.secondMoment_card_inter_powersetCard_le`,
  `ProbabilityTheory.variance_card_inter_powersetCard_le`,
  `ProbabilityTheory.prob_card_inter_lt_half_mean_le`.
* `ProbabilityTheory.exists_nontrivial_subsetIntersection_witness`.
-/

public section

namespace ProbabilityTheory

/-! ### 1. Uniform Subset Containment Counts and Intersection Moments -/

section SubsetIntersectionMoments

private lemma card_powersetCard_filter_mem_of_mem {α : Type*} [DecidableEq α]
    {A : Finset α} {x : α} (hx : x ∈ A) {s : ℕ} (hs : 1 ≤ s) :
    ((A.powersetCard s).filter (fun D ↦ x ∈ D)).card = (A.card - 1).choose (s - 1) := by
  have hbij : ((A.powersetCard s).filter (fun D ↦ x ∈ D)).card =
      ((A.erase x).powersetCard (s - 1)).card := by
    refine Finset.card_bij (fun D _ ↦ D.erase x) (fun D hD ↦ ?_)
      (fun D₁ hD₁ D₂ hD₂ heq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hD₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hD₂).2, heq])
      (fun R hR ↦ ?_)
    · rcases Finset.mem_filter.mp hD with ⟨hDs, hxD⟩
      rcases Finset.mem_powersetCard.mp hDs with ⟨hDA, hDc⟩
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase x hDA, by rw [Finset.card_erase_of_mem hxD, hDc]⟩
    · rcases Finset.mem_powersetCard.mp hR with ⟨hRA, hRc⟩
      have hxR : x ∉ R := fun h ↦ (Finset.mem_erase.mp (hRA h)).1 rfl
      refine ⟨insert x R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hx, hRA.trans (Finset.erase_subset x A)⟩, ?_⟩,
        Finset.mem_insert_self x R⟩, Finset.erase_insert hxR⟩
      rw [Finset.card_insert_of_notMem hxR, hRc]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

/-- Among all `s`-element subsets of `Finset.univ` (`1 ≤ s`), the number of
subsets containing a fixed element `x : α` is `(Fintype.card α - 1).choose (s - 1)`. -/
theorem card_powersetCard_filter_mem {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (hs : 1 ≤ s) (x : α) :
    (((Finset.univ : Finset α).powersetCard s).filter (fun D ↦ x ∈ D)).card =
      Nat.choose (Fintype.card α - 1) (s - 1) := by
  simpa using card_powersetCard_filter_mem_of_mem (Finset.mem_univ x) hs

/-- Among all `s`-element subsets of `Finset.univ` (`2 ≤ s`), the number of
subsets containing two distinct elements `x ≠ y` is `(Fintype.card α - 2).choose (s - 2)`. -/
theorem card_powersetCard_filter_mem_pair {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (hs : 2 ≤ s) {x y : α} (hxy : x ≠ y) :
    (((Finset.univ : Finset α).powersetCard s).filter (fun D ↦ x ∈ D ∧ y ∈ D)).card =
      Nat.choose (Fintype.card α - 2) (s - 2) := by
  let U : Finset (Finset α) := (Finset.univ : Finset α).powersetCard s
  let V : Finset (Finset α) := ((Finset.univ : Finset α).erase x).powersetCard (s - 1)
  have hbij : (U.filter (fun D ↦ x ∈ D ∧ y ∈ D)).card = (V.filter (fun R ↦ y ∈ R)).card := by
    refine Finset.card_bij (fun D _ ↦ D.erase x) (fun D hD ↦ ?_)
      (fun D₁ hD₁ D₂ hD₂ heq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hD₁).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp hD₂).2.1, heq])
      (fun R hR ↦ ?_)
    · rcases Finset.mem_filter.mp hD with ⟨hDU, hxD, hyD⟩
      rcases Finset.mem_powersetCard.mp hDU with ⟨hDuniv, hDc⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase x hDuniv, by rw [Finset.card_erase_of_mem hxD, hDc]⟩,
        Finset.mem_erase.mpr ⟨hxy.symm, hyD⟩⟩
    · rcases Finset.mem_filter.mp hR with ⟨hRV, hyR⟩
      rcases Finset.mem_powersetCard.mp hRV with ⟨hRuniv, hRc⟩
      have hxR : x ∉ R := fun h ↦ (Finset.mem_erase.mp (hRuniv h)).1 rfl
      refine ⟨insert x R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self x R, Finset.mem_insert_of_mem hyR⟩,
        Finset.erase_insert hxR⟩
      rw [Finset.card_insert_of_notMem hxR, hRc]
      omega
  have hy_mem : y ∈ (Finset.univ : Finset α).erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hsub := card_powersetCard_filter_mem_of_mem hy_mem (by omega : 1 ≤ s - 1)
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hsub
  rw [hbij, hsub, Nat.sub_sub, Nat.sub_sub]

private lemma sum_card_inter_powersetCard_nat {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {s : ℕ} (hs : 1 ≤ s) :
    ∑ D ∈ (Finset.univ : Finset α).powersetCard s, (S ∩ D).card =
      S.card * Nat.choose (Fintype.card α - 1) (s - 1) := by
  let U : Finset (Finset α) := (Finset.univ : Finset α).powersetCard s
  have h1 : ∀ D ∈ U, (S ∩ D).card = ∑ x ∈ S, if x ∈ D then 1 else 0 := fun D _ ↦ by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, Finset.filter_mem_eq_inter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ x ∈ S, (∑ D ∈ U, if x ∈ D then 1 else 0) =
      Nat.choose (Fintype.card α - 1) (s - 1) := fun x _ ↦ by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    exact card_powersetCard_filter_mem hs x
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

/-- Exact mean of `(S ∩ D).card` over uniformly random `s`-subsets `D` of `Finset.univ` when
`1 ≤ s ≤ Fintype.card α`. -/
theorem mean_card_inter_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ Fintype.card α) :
    (((Finset.univ : Finset α).powersetCard s).card : ℝ)⁻¹ *
        ∑ D ∈ (Finset.univ : Finset α).powersetCard s, ((S ∩ D).card : ℝ) =
      (S.card : ℝ) * s / Fintype.card α := by
  set n : ℕ := Fintype.card α
  have hn : 1 ≤ n := hs.trans hsn
  have hsum : (∑ D ∈ (Finset.univ : Finset α).powersetCard s, ((S ∩ D).card : ℝ)) =
      (S.card : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ) := by
    exact_mod_cast sum_card_inter_powersetCard_nat S hs
  have hchoose : (n : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ) =
      (Nat.choose n s : ℝ) * (s : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (s - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hs] at h
    exact_mod_cast h
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hch_ne : (Nat.choose n s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hsn)).ne'
  rw [hsum, Finset.card_powersetCard, Finset.card_univ]
  change (Nat.choose n s : ℝ)⁻¹ * ((S.card : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ)) =
    (S.card : ℝ) * s / n
  rw [inv_mul_eq_div, div_eq_div_iff hch_ne hn_ne]
  calc (S.card : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ) * n
      = (S.card : ℝ) * ((n : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ)) := by ring
    _ = (S.card : ℝ) * ((Nat.choose n s : ℝ) * (s : ℝ)) := by rw [hchoose]
    _ = (S.card : ℝ) * s * (Nat.choose n s : ℝ) := by ring

private lemma sum_card_inter_sq_powersetCard_one {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) :
    ∑ D ∈ (Finset.univ : Finset α).powersetCard 1, (S ∩ D).card ^ 2 = S.card := by
  have h1 : ∀ D ∈ (Finset.univ : Finset α).powersetCard 1, (S ∩ D).card ^ 2 = (S ∩ D).card := by
    intro D hD
    have hDc : D.card = 1 := (Finset.mem_powersetCard.mp hD).2
    have hle : (S ∩ D).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hDc
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
    · simp [h0]
    · simp [h1']
  rw [Finset.sum_congr rfl h1, sum_card_inter_powersetCard_nat S le_rfl]
  simp

private lemma sum_card_inter_sq_powersetCard_two_le {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {s : ℕ} (hs : 2 ≤ s) :
    ∑ D ∈ (Finset.univ : Finset α).powersetCard s, (S ∩ D).card ^ 2 =
      S.card * Nat.choose (Fintype.card α - 1) (s - 1) +
        S.card * (S.card - 1) * Nat.choose (Fintype.card α - 2) (s - 2) := by
  let U : Finset (Finset α) := (Finset.univ : Finset α).powersetCard s
  have hsq : ∀ D ∈ U, (S ∩ D).card ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S, if x ∈ D ∧ y ∈ D then 1 else 0 := fun D _ ↦ by
    have hcard : (S ∩ D).card = ∑ x ∈ S, if x ∈ D then 1 else 0 := by
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, Finset.filter_mem_eq_inter]
    rw [hcard, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp [hx, hy]
  rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
  have houter : ∀ x ∈ S, (∑ D ∈ U, ∑ y ∈ S, if x ∈ D ∧ y ∈ D then 1 else 0) =
      Nat.choose (Fintype.card α - 1) (s - 1) +
        (S.card - 1) * Nat.choose (Fintype.card α - 2) (s - 2) := by
    intro x hx
    rw [Finset.sum_comm, ← Finset.add_sum_erase S _ hx]
    have hdiag : (∑ D ∈ U, if x ∈ D ∧ x ∈ D then 1 else 0) =
        Nat.choose (Fintype.card α - 1) (s - 1) := by
      simp only [and_self, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      exact card_powersetCard_filter_mem (by omega) x
    have hoff : (∑ y ∈ S.erase x, ∑ D ∈ U, if x ∈ D ∧ y ∈ D then 1 else 0) =
        (S.card - 1) * Nat.choose (Fintype.card α - 2) (s - 2) := by
      have hterm : ∀ y ∈ S.erase x, (∑ D ∈ U, if x ∈ D ∧ y ∈ D then 1 else 0) =
          Nat.choose (Fintype.card α - 2) (s - 2) := fun y hy ↦ by
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        exact card_powersetCard_filter_mem_pair hs (Finset.ne_of_mem_erase hy).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx]
    rw [hdiag, hoff]
  rw [Finset.sum_congr rfl houter, Finset.sum_const, smul_eq_mul, mul_add]
  ring

/-- Second-moment upper bound `𝔼[(S ∩ D).card ^ 2] ≤ μ + μ ^ 2` for uniformly random `s`-subsets
`D` of `Finset.univ` (`1 ≤ s ≤ Fintype.card α`), where `μ = S.card * s / Fintype.card α`. -/
theorem secondMoment_card_inter_powersetCard_le {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ Fintype.card α) :
    (((Finset.univ : Finset α).powersetCard s).card : ℝ)⁻¹ *
        ∑ D ∈ (Finset.univ : Finset α).powersetCard s, ((S ∩ D).card : ℝ) ^ 2 ≤
      ((S.card : ℝ) * s / Fintype.card α) + ((S.card : ℝ) * s / Fintype.card α) ^ 2 := by
  set n : ℕ := Fintype.card α
  set μ : ℝ := (S.card : ℝ) * s / n
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hsum : (∑ D ∈ (Finset.univ : Finset α).powersetCard 1, ((S ∩ D).card : ℝ) ^ 2) =
        (S.card : ℝ) := by
      exact_mod_cast sum_card_inter_sq_powersetCard_one S
    rw [Finset.card_powersetCard, Finset.card_univ, Nat.choose_one_right]
    change (n : ℝ)⁻¹ * (∑ D ∈ (Finset.univ : Finset α).powersetCard 1, ((S ∩ D).card : ℝ) ^ 2) ≤
      μ + μ ^ 2
    rw [hsum]
    have hμ1 : (n : ℝ)⁻¹ * (S.card : ℝ) = μ := by
      simp only [μ, Nat.cast_one, mul_one, inv_mul_eq_div]
    rw [hμ1]
    linarith [sq_nonneg μ]
  · have hn2 : 2 ≤ n := by omega
    have hsum : (∑ D ∈ (Finset.univ : Finset α).powersetCard s, ((S ∩ D).card : ℝ) ^ 2) =
        (S.card : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ) +
          (S.card : ℝ) * ((S.card : ℝ) - 1) * (Nat.choose (n - 2) (s - 2) : ℝ) := by
      have hnat := sum_card_inter_sq_powersetCard_two_le S hs2
      have hcast_sum : (∑ D ∈ (Finset.univ : Finset α).powersetCard s, ((S ∩ D).card : ℝ) ^ 2) =
          ((∑ D ∈ (Finset.univ : Finset α).powersetCard s, (S ∩ D).card ^ 2 : ℕ) : ℝ) := by
        push_cast
        rfl
      have hcast : ((S.card * Nat.choose (n - 1) (s - 1) +
          S.card * (S.card - 1) * Nat.choose (n - 2) (s - 2) : ℕ) : ℝ) =
          (S.card : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ) +
            (S.card : ℝ) * ((S.card : ℝ) - 1) * (Nat.choose (n - 2) (s - 2) : ℝ) := by
        rcases eq_or_ne S.card 0 with hS0 | hS0
        · simp [hS0]
        · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_sub (Nat.pos_of_ne_zero hS0), Nat.cast_one]
      rw [hcast_sum, hnat, hcast]
    have hch1 : (n : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ) =
        (Nat.choose n s : ℝ) * (s : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (s - 1)
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
      exact_mod_cast h
    have hch2 : ((n : ℝ) - 1) * (Nat.choose (n - 2) (s - 2) : ℝ) =
        (Nat.choose (n - 1) (s - 1) : ℝ) * ((s : ℝ) - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 2) (s - 2)
      have hn21 : n - 2 + 1 = n - 1 := by omega
      have hs21 : s - 2 + 1 = s - 1 := by omega
      rw [hn21, hs21] at h
      have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hs_sub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simpa [hn_sub, hs_sub] using congrArg (Nat.cast : ℕ → ℝ) h
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hch_pos : (0 : ℝ) < Nat.choose n s := Nat.cast_pos.mpr (Nat.choose_pos hsn)
    have hdiag : (Nat.choose n s : ℝ)⁻¹ * ((S.card : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ)) =
        μ := by
      rw [inv_mul_eq_div, div_eq_div_iff hch_pos.ne' hn_pos.ne']
      calc (S.card : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ) * n
          = (S.card : ℝ) * ((n : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ)) := by ring
        _ = (S.card : ℝ) * ((Nat.choose n s : ℝ) * (s : ℝ)) := by rw [hch1]
        _ = (S.card : ℝ) * s * (Nat.choose n s : ℝ) := by ring
    have hpair_ratio : (Nat.choose (n - 2) (s - 2) : ℝ) / (Nat.choose n s : ℝ) =
        ((s : ℝ) * ((s : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [div_eq_div_iff hch_pos.ne' (mul_pos hn_pos hn1_pos).ne']
      calc (Nat.choose (n - 2) (s - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1))
          = (n : ℝ) * (((n : ℝ) - 1) * (Nat.choose (n - 2) (s - 2) : ℝ)) := by ring
        _ = ((n : ℝ) * (Nat.choose (n - 1) (s - 1) : ℝ)) * ((s : ℝ) - 1) := by
            rw [hch2]; ring
        _ = (Nat.choose n s : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) := by
            rw [hch1]; ring
        _ = (s : ℝ) * ((s : ℝ) - 1) * (Nat.choose n s : ℝ) := by ring
    have hcov_le : ((s : ℝ) * ((s : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
        (s : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hn_pos hn1_pos) (sq_pos_of_pos hn_pos)]
      have hsn_r : (s : ℝ) ≤ n := by exact_mod_cast hsn
      have hsn_mul : (s : ℝ) * n ≤ n * n := mul_le_mul_of_nonneg_right hsn_r hn_pos.le
      nlinarith
    have hS_le : (S.card : ℝ) * ((S.card : ℝ) - 1) ≤ (S.card : ℝ) ^ 2 := by
      have hS_nonneg : (0 : ℝ) ≤ S.card := Nat.cast_nonneg S.card
      nlinarith
    have hoff_nonneg : 0 ≤ ((s : ℝ) * ((s : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hs1_nonneg : (0 : ℝ) ≤ (s : ℝ) - 1 := by
        have : (2 : ℝ) ≤ s := by exact_mod_cast hs2
        linarith
      positivity
    have hoff : (Nat.choose n s : ℝ)⁻¹ *
        ((S.card : ℝ) * ((S.card : ℝ) - 1) * (Nat.choose (n - 2) (s - 2) : ℝ)) ≤ μ ^ 2 := by
      calc (Nat.choose n s : ℝ)⁻¹ *
            ((S.card : ℝ) * ((S.card : ℝ) - 1) * (Nat.choose (n - 2) (s - 2) : ℝ))
          = ((S.card : ℝ) * ((S.card : ℝ) - 1)) *
              ((Nat.choose (n - 2) (s - 2) : ℝ) / (Nat.choose n s : ℝ)) := by ring
        _ = ((S.card : ℝ) * ((S.card : ℝ) - 1)) *
              (((s : ℝ) * ((s : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) := by
            rw [hpair_ratio]
        _ ≤ (S.card : ℝ) ^ 2 * (((s : ℝ) * ((s : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right hS_le hoff_nonneg
        _ ≤ (S.card : ℝ) ^ 2 * ((s : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcov_le (sq_nonneg _)
        _ = μ ^ 2 := by simp only [μ]; ring
    rw [Finset.card_powersetCard, Finset.card_univ]
    change (Nat.choose n s : ℝ)⁻¹ *
        (∑ D ∈ (Finset.univ : Finset α).powersetCard s, ((S ∩ D).card : ℝ) ^ 2) ≤ μ + μ ^ 2
    rw [hsum, mul_add]
    exact add_le_add hdiag.le hoff

/-- Variance upper bound `𝔼[((S ∩ D).card - μ) ^ 2] ≤ μ` for uniformly random `s`-subsets `D`
of `Finset.univ` (`1 ≤ s ≤ Fintype.card α`), where `μ = S.card * s / Fintype.card α`. -/
theorem variance_card_inter_powersetCard_le {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ Fintype.card α) :
    (((Finset.univ : Finset α).powersetCard s).card : ℝ)⁻¹ *
        ∑ D ∈ (Finset.univ : Finset α).powersetCard s,
          (((S ∩ D).card : ℝ) - (S.card : ℝ) * s / Fintype.card α) ^ 2 ≤
      (S.card : ℝ) * s / Fintype.card α := by
  let U : Finset (Finset α) := (Finset.univ : Finset α).powersetCard s
  set μ : ℝ := (S.card : ℝ) * s / Fintype.card α
  have hU_pos : (0 : ℝ) < U.card := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.cast_pos.mpr (Nat.choose_pos hsn)
  have hhexp : (∑ D ∈ U, (((S ∩ D).card : ℝ) - μ) ^ 2) =
      (∑ D ∈ U, ((S ∩ D).card : ℝ) ^ 2) -
        2 * μ * (∑ D ∈ U, ((S ∩ D).card : ℝ)) + (U.card : ℝ) * μ ^ 2 := by
    have hterm : ∀ D ∈ U, (((S ∩ D).card : ℝ) - μ) ^ 2 =
        ((S ∩ D).card : ℝ) ^ 2 - 2 * μ * ((S ∩ D).card : ℝ) + μ ^ 2 := fun D _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hmean := mean_card_inter_powersetCard S hs hsn
  have hsec := secondMoment_card_inter_powersetCard_le S hs hsn
  change (U.card : ℝ)⁻¹ * (∑ D ∈ U, (((S ∩ D).card : ℝ) - μ) ^ 2) ≤ μ
  rw [hhexp]
  have hid : (U.card : ℝ)⁻¹ * ((∑ D ∈ U, ((S ∩ D).card : ℝ) ^ 2) -
      2 * μ * (∑ D ∈ U, ((S ∩ D).card : ℝ)) + (U.card : ℝ) * μ ^ 2) =
      (U.card : ℝ)⁻¹ * (∑ D ∈ U, ((S ∩ D).card : ℝ) ^ 2) -
        2 * μ * ((U.card : ℝ)⁻¹ * (∑ D ∈ U, ((S ∩ D).card : ℝ))) +
        ((U.card : ℝ)⁻¹ * (U.card : ℝ)) * μ ^ 2 := by ring
  rw [hid, hmean, inv_mul_cancel₀ hU_pos.ne', one_mul]
  linarith

/-- Chebyshev lower-tail bound below half the mean: whenever `1 < μ` (with
`μ = S.card * s / Fintype.card α`), the fraction of `s`-subsets `D` with `(S ∩ D).card < μ / 2`
is at most `4 / μ`. -/
theorem prob_card_inter_lt_half_mean_le {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ Fintype.card α)
    (hμ : 1 < (S.card : ℝ) * s / Fintype.card α) :
    (((Finset.univ : Finset α).powersetCard s).card : ℝ)⁻¹ *
        (((Finset.univ : Finset α).powersetCard s).filter
          (fun D ↦ ((S ∩ D).card : ℝ) < ((S.card : ℝ) * s / Fintype.card α) / 2)).card ≤
      4 / ((S.card : ℝ) * s / Fintype.card α) := by
  let U : Finset (Finset α) := (Finset.univ : Finset α).powersetCard s
  set μ : ℝ := (S.card : ℝ) * s / Fintype.card α
  let F : Finset (Finset α) := U.filter (fun D ↦ ((S ∩ D).card : ℝ) < μ / 2)
  have hμ_pos : 0 < μ := lt_trans zero_lt_one hμ
  have hpt : ∀ D ∈ F, μ ^ 2 / 4 ≤ (((S ∩ D).card : ℝ) - μ) ^ 2 := fun D hD ↦ by
    have hlt : ((S ∩ D).card : ℝ) < μ / 2 := (Finset.mem_filter.mp hD).2
    nlinarith
  have hsum_F : (F.card : ℝ) * (μ ^ 2 / 4) ≤ ∑ D ∈ F, (((S ∩ D).card : ℝ) - μ) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hpt
  have hsum_U : ∑ D ∈ F, (((S ∩ D).card : ℝ) - μ) ^ 2 ≤
      ∑ D ∈ U, (((S ∩ D).card : ℝ) - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ U) fun D _ _ ↦ sq_nonneg _
  have hvar := variance_card_inter_powersetCard_le S hs hsn
  have hw_nonneg : (0 : ℝ) ≤ (U.card : ℝ)⁻¹ := by positivity
  have hmul : ((U.card : ℝ)⁻¹ * (F.card : ℝ)) * (μ ^ 2 / 4) ≤ μ := by
    calc ((U.card : ℝ)⁻¹ * (F.card : ℝ)) * (μ ^ 2 / 4)
        = (U.card : ℝ)⁻¹ * ((F.card : ℝ) * (μ ^ 2 / 4)) := by ring
      _ ≤ (U.card : ℝ)⁻¹ * ∑ D ∈ U, (((S ∩ D).card : ℝ) - μ) ^ 2 :=
          mul_le_mul_of_nonneg_left (hsum_F.trans hsum_U) hw_nonneg
      _ ≤ μ := hvar
  have hq_pos : 0 < μ ^ 2 / 4 := by positivity
  calc (U.card : ℝ)⁻¹ * (F.card : ℝ)
      ≤ μ / (μ ^ 2 / 4) := (le_div_iff₀ hq_pos).mpr hmul
    _ = 4 / μ := by field_simp [hμ_pos.ne']

end SubsetIntersectionMoments

/-! ### 2. Non-Vacuity Witness on `Fin 8` -/

section Witness

/-- Active `[Nontrivial]` witness on `Fin 8` (`S = {0, 1, 2, 3}`, `s = 4`, `μ = 2 > 1`),
verifying exact containment counts, hypergeometric mean `μ = 2`, strictly positive variance `≤ 2`,
second moment `≤ 2 + 2 ^ 2`, and nontrivial Chebyshev lower-tail probability
`0 < prob ≤ 4 / 2` (with disjoint complement `D = {4, 5, 6, 7}` in the lower tail). -/
theorem exists_nontrivial_subsetIntersection_witness :
    ∃ S : Finset (Fin 8),
      S.card = 4 ∧
      (((Finset.univ : Finset (Fin 8)).powersetCard 4).filter (fun D ↦ (0 : Fin 8) ∈ D)).card =
        Nat.choose 7 3 ∧
      (((Finset.univ : Finset (Fin 8)).powersetCard 4).filter
          (fun D ↦ (0 : Fin 8) ∈ D ∧ (1 : Fin 8) ∈ D)).card = Nat.choose 6 2 ∧
      (((Finset.univ : Finset (Fin 8)).powersetCard 4).card : ℝ)⁻¹ *
          ∑ D ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4, ((S ∩ D).card : ℝ) = 2 ∧
      0 < (((Finset.univ : Finset (Fin 8)).powersetCard 4).card : ℝ)⁻¹ *
          ∑ D ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4,
            (((S ∩ D).card : ℝ) - 2) ^ 2 ∧
      (((Finset.univ : Finset (Fin 8)).powersetCard 4).card : ℝ)⁻¹ *
          ∑ D ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4,
            (((S ∩ D).card : ℝ) - 2) ^ 2 ≤ 2 ∧
      (((Finset.univ : Finset (Fin 8)).powersetCard 4).card : ℝ)⁻¹ *
          ∑ D ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4, ((S ∩ D).card : ℝ) ^ 2 ≤
        2 + 2 ^ 2 ∧
      0 < (((Finset.univ : Finset (Fin 8)).powersetCard 4).card : ℝ)⁻¹ *
          (((Finset.univ : Finset (Fin 8)).powersetCard 4).filter
            (fun D ↦ ((S ∩ D).card : ℝ) < 1)).card ∧
      (((Finset.univ : Finset (Fin 8)).powersetCard 4).card : ℝ)⁻¹ *
          (((Finset.univ : Finset (Fin 8)).powersetCard 4).filter
            (fun D ↦ ((S ∩ D).card : ℝ) < 1)).card ≤ 4 / 2 := by
  let S : Finset (Fin 8) := {0, 1, 2, 3}
  let D₀ : Finset (Fin 8) := {4, 5, 6, 7}
  have hS_card : S.card = 4 := by decide
  have h4_le : 4 ≤ Fintype.card (Fin 8) := by decide
  have hmem1 := card_powersetCard_filter_mem (α := Fin 8) (s := 4) (by norm_num) 0
  have hmem2 := card_powersetCard_filter_mem_pair (α := Fin 8) (s := 4) (by norm_num)
    (by decide : (0 : Fin 8) ≠ 1)
  have hμ2 : (S.card : ℝ) * (4 : ℕ) / Fintype.card (Fin 8) = 2 := by
    rw [hS_card, Fintype.card_fin]
    norm_num
  have hmean := mean_card_inter_powersetCard S (by norm_num : 1 ≤ 4) h4_le
  have hsec := secondMoment_card_inter_powersetCard_le S (by norm_num : 1 ≤ 4) h4_le
  have hvar := variance_card_inter_powersetCard_le S (by norm_num : 1 ≤ 4) h4_le
  have hprob := prob_card_inter_lt_half_mean_le S (by norm_num : 1 ≤ 4) h4_le
    (by rw [hμ2]; norm_num)
  rw [hμ2] at hmean hsec hvar hprob
  have hU4_pos : (0 : ℝ) < ((Finset.univ : Finset (Fin 8)).powersetCard 4).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by norm_num))
  have hD₀_mem : D₀ ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4 := by decide
  have hD₀_inter : (S ∩ D₀).card = 0 := by decide
  have hD₀_tail : D₀ ∈ ((Finset.univ : Finset (Fin 8)).powersetCard 4).filter
      (fun D ↦ ((S ∩ D).card : ℝ) < 1) := by
    refine Finset.mem_filter.mpr ⟨hD₀_mem, ?_⟩
    rw [hD₀_inter]
    norm_num
  have hS_mem4 : S ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩
  have hS_inter : (S ∩ S).card = 4 := by
    rw [Finset.inter_self, hS_card]
  have hvar_pos :
      0 < (((Finset.univ : Finset (Fin 8)).powersetCard 4).card : ℝ)⁻¹ *
        ∑ D ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4,
          (((S ∩ D).card : ℝ) - 2) ^ 2 := by
    refine mul_pos (inv_pos.mpr hU4_pos) ?_
    have hterm : (0 : ℝ) < (((S ∩ S).card : ℝ) - 2) ^ 2 := by
      rw [hS_inter]
      norm_num
    exact hterm.trans_le (Finset.single_le_sum
      (fun D _ ↦ sq_nonneg (((S ∩ D).card : ℝ) - 2)) hS_mem4)
  have htail_pos :
      0 < (((Finset.univ : Finset (Fin 8)).powersetCard 4).card : ℝ)⁻¹ *
        (((Finset.univ : Finset (Fin 8)).powersetCard 4).filter
          (fun D ↦ ((S ∩ D).card : ℝ) < 1)).card := by
    refine mul_pos (inv_pos.mpr hU4_pos) ?_
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨D₀, hD₀_tail⟩)
  have hprob' :
      (((Finset.univ : Finset (Fin 8)).powersetCard 4).card : ℝ)⁻¹ *
        (((Finset.univ : Finset (Fin 8)).powersetCard 4).filter
          (fun D ↦ ((S ∩ D).card : ℝ) < 1)).card ≤ 4 / 2 := by
    simpa [show (2 : ℝ) / 2 = 1 by norm_num] using hprob
  exact ⟨S, hS_card, by simpa [Fintype.card_fin] using hmem1,
    by simpa [Fintype.card_fin] using hmem2, hmean, hvar_pos, hvar, hsec, htail_pos, hprob'⟩

end Witness

end ProbabilityTheory
