module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Arithmetic-Progression Boxes and Coprime Tuple Density

Elementary combinatorial and analytic-number-theoretic bounds for products of dyadic
arithmetic-progression intervals `apDyadic Q k = {u ∈ [2^k, 2^(k+1)) | u % Q = 1}` and coprime
integer counting in dyadic intervals `(⌊X / 2⌋, ⌊X⌋]`.

These bounds support elementary lower bounds for universal torsor counting functions of regular
complete toric fans without any Fano or projectivity hypothesis.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.apDyadic`, `PaperLib.AlgebraicGeometry.Toric.apDyadic_def`,
  `PaperLib.AlgebraicGeometry.Toric.mem_apDyadic_iff`: arithmetic-progression dyadic intervals
  `{u ∈ [2^k, 2^(k+1)) | u % Q = 1}`.
- `PaperLib.AlgebraicGeometry.Toric.card_apDyadic_ge`: lower bound `2^k / (2 * Q) ≤ #(apDyadic Q k)`
  for `2 ≤ Q` and `4 * Q ≤ 2^k`.
- `PaperLib.AlgebraicGeometry.Toric.card_Ioc_filter_coprime_ge`: elementary inclusion–exclusion
  lower
  bound on the number of integers in `(⌊X / 2⌋, ⌊X⌋]` coprime to `M`.
- `PaperLib.AlgebraicGeometry.Toric.exists_good_dyadic_box_tuples`: Markov lower bound yielding a
  positive
  density subset of pairwise coprime tuples with bounded prime-reciprocal sum in a product of
  dyadic arithmetic progressions.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

/-! ### 1. Dyadic Arithmetic Progressions and Coprime Interval Counting -/

section ArithmeticProgressions

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℕ) (h : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd (by simpa using h) hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.1 h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨b, hb, hpb⟩ := ih h2; exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

/-- The dyadic arithmetic-progression finset `{u ∈ [2^k, 2^(k+1)) | u % Q = 1}`. -/
def apDyadic (Q k : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun u ↦ u % Q = 1)

/-- Definitional unfolding of `apDyadic`. -/
theorem apDyadic_def (Q k : ℕ) :
    apDyadic Q k = (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun u ↦ u % Q = 1) := (rfl)

/-- Membership characterization for `apDyadic`. -/
@[grind =]
theorem mem_apDyadic_iff {Q k u : ℕ} :
    u ∈ apDyadic Q k ↔ 2 ^ k ≤ u ∧ u < 2 ^ (k + 1) ∧ u % Q = 1 := by
  simp [apDyadic_def, and_assoc]

private lemma coprime_of_mem_apDyadic {Q k u : ℕ} (hu : u ∈ apDyadic Q k) : Nat.Coprime u Q := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, (mem_apDyadic_iff.1 hu).2.2,
    Nat.gcd_one_left]

/-- Lower bound on the cardinality of a dyadic arithmetic-progression interval:
when `2 ≤ Q` and `4 * Q ≤ 2^k`, we have `2^k / (2 * Q) ≤ #(apDyadic Q k)`. -/
theorem card_apDyadic_ge {Q k : ℕ} (hQ : 2 ≤ Q) (hk : 4 * Q ≤ 2 ^ k) :
    (2 ^ k : ℝ) / (2 * (Q : ℝ)) ≤ ((apDyadic Q k).card : ℝ) := by
  set q : ℕ := 2 ^ k / Q
  have hQ0 : 0 < Q := by omega
  have hq4 : 4 ≤ q := (Nat.le_div_iff_mul_le hQ0).2 hk
  have hdiv : q * Q + 2 ^ k % Q = 2 ^ k := by
    simpa [q, Nat.mul_comm] using Nat.div_add_mod (2 ^ k) Q
  have hrem : 2 ^ k % Q < Q := Nat.mod_lt _ hQ0
  have hinj : Set.InjOn (fun j : ℕ ↦ (q + 1 + j) * Q + 1) (Finset.range (q - 1) : Set ℕ) := by
    intro j₁ _ j₂ _ hEq; dsimp only at hEq
    have h2 := Nat.eq_of_mul_eq_mul_right hQ0 (by omega : (q + 1 + j₁) * Q = (q + 1 + j₂) * Q)
    omega
  have hsub : (Finset.range (q - 1)).image (fun j : ℕ ↦ (q + 1 + j) * Q + 1) ⊆ apDyadic Q k := by
    intro u hu; rcases Finset.mem_image.1 hu with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj; rw [mem_apDyadic_iff]
    refine ⟨by nlinarith, ?_, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]⟩
    have hm1 : (q + 1 + j) * Q ≤ (2 * q - 1) * Q := Nat.mul_le_mul_right Q (by omega)
    have hm2 : (2 * q - 1) * Q + Q = 2 * (q * Q) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]; ring
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hcard_nat : q - 1 ≤ (apDyadic Q k).card := by
    rw [← Finset.card_range (q - 1), ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hmul : 2 ^ k ≤ 2 * Q * (apDyadic Q k).card := by
    have h1 : (q + 1) * Q ≤ 2 * (q - 1) * Q := Nat.mul_le_mul_right Q (by omega)
    have h2 : 2 * (q - 1) * Q = 2 * Q * (q - 1) := by ring
    have h3 := Nat.mul_le_mul_left (2 * Q) hcard_nat
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hmulR : ((2 ^ k : ℕ) : ℝ) ≤ ((2 * Q * (apDyadic Q k).card : ℕ) : ℝ) := by exact_mod_cast hmul
  push_cast at hmulR; linarith

private lemma card_apDyadic_filter_dvd_le {Q k p : ℕ} (hQ : 2 ≤ Q) (hp : 0 < p)
    (hcop : Nat.Coprime p Q) :
    ((apDyadic Q k).filter (fun u ↦ p ∣ u)).card ≤ (apDyadic Q k).card / p + 1 := by
  by_cases hempty : (apDyadic Q k).Nonempty
  · let S : Finset ℕ := (apDyadic Q k).image (fun u ↦ u / Q)
    have hS_ne : S.Nonempty := hempty.image _
    have hu_eq : ∀ u ∈ apDyadic Q k, u = (u / Q) * Q + 1 := fun u hu ↦ by
      have := Nat.div_add_mod u Q; rw [(mem_apDyadic_iff.1 hu).2.2] at this; linarith
    have hS_card : S.card = (apDyadic Q k).card :=
      Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ h ↦ by
        rw [hu_eq u₁ hu₁, hu_eq u₂ hu₂, h]
    let a : ℕ := S.min' hS_ne; let b : ℕ := S.max' hS_ne
    have hIcc_sub : Finset.Icc a b ⊆ S := fun t ht ↦ by
      rw [Finset.mem_Icc] at ht
      rcases Finset.mem_image.1 (S.min'_mem hS_ne) with ⟨u₁, hu₁, ha_eq⟩
      rcases Finset.mem_image.1 (S.max'_mem hS_ne) with ⟨u₂, hu₂, hb_eq⟩
      have h1 := mem_apDyadic_iff.1 hu₁; have h2 := mem_apDyadic_iff.1 hu₂
      have hu1 := hu_eq u₁ hu₁; rw [ha_eq] at hu1
      have hu2 := hu_eq u₂ hu₂; rw [hb_eq] at hu2
      have hmem : t * Q + 1 ∈ apDyadic Q k := mem_apDyadic_iff.2 ⟨by nlinarith, by nlinarith, by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]⟩
      exact Finset.mem_image.2 ⟨t * Q + 1, hmem, by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
          zero_add]⟩
    have hba : b - a < (apDyadic Q k).card := by
      have hle := Finset.card_le_card hIcc_sub; rw [Nat.card_Icc, hS_card] at hle
      have hab : a ≤ b := S.min'_le b (S.max'_mem hS_ne); omega
    let F := (apDyadic Q k).filter (fun u ↦ p ∣ u)
    have hf_sub : F.image (fun u ↦ (u / Q - a) / p) ⊆
        Finset.range ((apDyadic Q k).card / p + 1) := fun y hy ↦ by
      rcases Finset.mem_image.1 hy with ⟨u, hu, rfl⟩
      have hle_b : u / Q ≤ b :=
        S.le_max' _ (Finset.mem_image.2 ⟨u, (Finset.mem_filter.1 hu).1, rfl⟩)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    have hf_inj : Set.InjOn (fun u ↦ (u / Q - a) / p) (F : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ hEq; dsimp only at hEq
      have hm1 := Finset.mem_filter.1 hu₁; have hm2 := Finset.mem_filter.1 hu₂
      have ht1a : a ≤ u₁ / Q := S.min'_le _ (Finset.mem_image.2 ⟨u₁, hm1.1, rfl⟩)
      have ht2a : a ≤ u₂ / Q := S.min'_le _ (Finset.mem_image.2 ⟨u₂, hm2.1, rfl⟩)
      have hstep : ∀ x y : ℕ, a ≤ x → a ≤ y → x ≤ y →
          p ∣ (x * Q + 1) → p ∣ (y * Q + 1) → (x - a) / p = (y - a) / p → x = y :=
        fun x y hxa hya hxy hpx hpy hq ↦ by
          have hdvd_diff : p ∣ (y - x) * Q := by
            rw [← show (y * Q + 1) - (x * Q + 1) = (y - x) * Q by rw [Nat.sub_mul]; omega]
            exact Nat.dvd_sub hpy hpx
          have hdvd_yx : p ∣ y - x := hcop.dvd_of_dvd_mul_right hdvd_diff
          have hlt_p : y - x < p := by
            have hmod1 := Nat.div_add_mod (x - a) p; have hmod2 := Nat.div_add_mod (y - a) p
            have := Nat.mod_lt (y - a) hp; rw [hq] at hmod1; omega
          rcases hdvd_yx with ⟨k, hk⟩; cases k with
          | zero => simp at hk; omega
          | succ k' => nlinarith
      have h1d : p ∣ (u₁ / Q) * Q + 1 := hu_eq u₁ hm1.1 ▸ hm1.2
      have h2d : p ∣ (u₂ / Q) * Q + 1 := hu_eq u₂ hm2.1 ▸ hm2.2
      rcases le_total (u₁ / Q) (u₂ / Q) with hle | hle
      · rw [hu_eq u₁ hm1.1, hu_eq u₂ hm2.1, hstep _ _ ht1a ht2a hle h1d h2d hEq]
      · rw [hu_eq u₁ hm1.1, hu_eq u₂ hm2.1, hstep _ _ ht2a ht1a hle h2d h1d hEq.symm]
    calc F.card = (F.image (fun u ↦ (u / Q - a) / p)).card :=
          (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.range ((apDyadic Q k).card / p + 1)).card := Finset.card_le_card hf_sub
      _ = (apDyadic Q k).card / p + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.1 hempty]; simp

private lemma primeFactors_card_le_of_lt_two_pow {n k : ℕ} (hn : 0 < n) (hlt : n < 2 ^ k) :
    n.primeFactors.card ≤ k := by
  have hpow : 2 ^ n.primeFactors.card ≤ n :=
    calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt hpow hlt)).le

/-- Elementary inclusion–exclusion lower bound for the number of integers in `(⌊X / 2⌋, ⌊X⌋]`
coprime to a positive integer `M`:
`X / 2 * (1 - ∑ p ∈ M.primeFactors, 1 / p) - 1 - 2 * M.primeFactors.card ≤`
`# {n ∈ (⌊X / 2⌋, ⌊X⌋] | Nat.Coprime n M}`. -/
theorem card_Ioc_filter_coprime_ge {M : ℕ} (hM : 0 < M) {X : ℝ} (hX : 0 ≤ X) :
    X / 2 * (1 - ∑ p ∈ M.primeFactors, (1 / (p : ℝ))) - 1 - 2 * (M.primeFactors.card : ℝ) ≤
      (((Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊).filter (fun n ↦ Nat.Coprime n M)).card : ℝ) := by
  classical
  let J : Finset ℕ := Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊
  have hbad_sub : J.filter (fun n ↦ ¬ Nat.Coprime n M) ⊆
      M.primeFactors.biUnion (fun p ↦ J.filter (fun n ↦ p ∣ n)) := fun n hn ↦ by
    rcases Finset.mem_filter.1 hn with ⟨hnJ, hncop⟩
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hncop
    exact Finset.mem_biUnion.2 ⟨p, Nat.mem_primeFactors.2
      ⟨hp, dvd_trans hdvd (Nat.gcd_dvd_right n M), hM.ne'⟩,
      Finset.mem_filter.2 ⟨hnJ, dvd_trans hdvd (Nat.gcd_dvd_left n M)⟩⟩
  have hbad_card : ((J.filter (fun n ↦ ¬ Nat.Coprime n M)).card : ℝ) ≤
      ∑ p ∈ M.primeFactors, ((J.filter (fun n ↦ p ∣ n)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
  have hdvd_card : ∀ p ∈ M.primeFactors,
      ((J.filter (fun n ↦ p ∣ n)).card : ℝ) ≤ X / (2 * (p : ℝ)) + 2 := fun p hp ↦ by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp0 : 0 < p := hprime.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    let A := ⌊X / 2⌋₊; let B := ⌊X⌋₊
    have hAB : A ≤ B := Nat.floor_mono (by linarith)
    have himg : (J.filter (fun n ↦ p ∣ n)).image (fun n ↦ n / p) ⊆ Finset.Ioc (A / p) (B / p) := by
      intro q hq; rcases Finset.mem_image.1 hq with ⟨n, hn, rfl⟩
      rcases Finset.mem_filter.1 hn with ⟨hnJ, ⟨k, rfl⟩⟩
      rcases Finset.mem_Ioc.1 hnJ with ⟨hAn, hnB⟩
      refine Finset.mem_Ioc.2 ⟨?_, Nat.div_le_div_right hnB⟩
      rw [Nat.mul_div_cancel_left k hp0]; by_contra hle; push Not at hle
      have := (Nat.mul_le_mul_right p hle).trans (Nat.div_mul_le_self A p); linarith
    have hinj : Set.InjOn (fun n ↦ n / p) ((J.filter (fun n ↦ p ∣ n)) : Set ℕ) :=
      fun n₁ hn₁ n₂ hn₂ hEq ↦ by
        dsimp only at hEq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.1 hn₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.1 hn₂).2, hEq]
    have hnat_le : (J.filter (fun n ↦ p ∣ n)).card ≤ B / p - A / p := by
      rw [← Finset.card_image_of_injOn hinj, ← Nat.card_Ioc (A / p) (B / p)]
      exact Finset.card_le_card himg
    have hdiv_le : B / p - A / p ≤ (B - A) / p + 1 := by
      have h1 : B / p ≤ (B - A) / p + A / p + 1 := by
        have hadd : (B - A) + A = B := Nat.sub_add_cancel hAB
        have := Nat.div_add_mod (B - A) p; have := Nat.div_add_mod A p
        have := Nat.mod_lt (B - A) hp0; have := Nat.mod_lt A hp0
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hp0).2 (by nlinarith))
      exact Nat.sub_le_of_le_add (by omega)
    have hcast : ((J.filter (fun n ↦ p ∣ n)).card : ℝ) ≤ (((B - A) / p : ℕ) : ℝ) + 1 := by
      exact_mod_cast hnat_le.trans hdiv_le
    have hdivR : (((B - A) / p : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
    have hBA_R : ((B - A : ℕ) : ℝ) ≤ X / 2 + 1 := by
      rw [Nat.cast_sub hAB]; linarith [Nat.floor_le hX, Nat.sub_one_lt_floor (X / 2)]
    have h1p : 1 / (p : ℝ) ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < p)).2 (by linarith)
    calc ((J.filter (fun n ↦ p ∣ n)).card : ℝ) ≤ ((B - A : ℕ) : ℝ) / (p : ℝ) + 1 := by linarith
      _ ≤ (X / 2 + 1) / (p : ℝ) + 1 := by gcongr
      _ = X / (2 * (p : ℝ)) + (1 / (p : ℝ) + 1) := by ring
      _ ≤ X / (2 * (p : ℝ)) + 2 := by linarith
  have hsum_bad : ∑ p ∈ M.primeFactors, ((J.filter (fun n ↦ p ∣ n)).card : ℝ) ≤
      X / 2 * (∑ p ∈ M.primeFactors, (1 / (p : ℝ))) + 2 * (M.primeFactors.card : ℝ) := by
    calc ∑ p ∈ M.primeFactors, ((J.filter (fun n ↦ p ∣ n)).card : ℝ)
        ≤ ∑ p ∈ M.primeFactors, (X / (2 * (p : ℝ)) + 2) := Finset.sum_le_sum hdvd_card
      _ = (∑ p ∈ M.primeFactors, X / (2 * (p : ℝ))) + ∑ _p ∈ M.primeFactors, (2 : ℝ) :=
          Finset.sum_add_distrib
      _ = X / 2 * (∑ p ∈ M.primeFactors, (1 / (p : ℝ))) + 2 * (M.primeFactors.card : ℝ) := by
          rw [Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (M.primeFactors.card : ℝ) 2]
          congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hJ_card : X / 2 - 1 ≤ (J.card : ℝ) := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith [Nat.sub_one_lt_floor X, Nat.floor_le (by linarith : 0 ≤ X / 2)]
  have hsplit : (J.card : ℝ) = ((J.filter (fun n ↦ Nat.Coprime n M)).card : ℝ) +
      ((J.filter (fun n ↦ ¬ Nat.Coprime n M)).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := J)
      (p := fun n ↦ Nat.Coprime n M)).symm
  linarith

end ArithmeticProgressions

/-! ### 2. Markov Lower Bound on Dyadic Arithmetic-Progression Boxes -/

section MarkovBox

private lemma card_piFinset_filter_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Finset ℕ) (ν : ι) (P : ℕ → Prop) [DecidablePred P] :
    ((Fintype.piFinset s).filter (fun u ↦ P (u ν))).card =
      ((s ν).filter P).card * ∏ μ ∈ Finset.univ.erase ν, (s μ).card := by
  let s' := Function.update s ν ((s ν).filter P)
  have heq : (Fintype.piFinset s).filter (fun u ↦ P (u ν)) = Fintype.piFinset s' := by
    ext u; simp only [Finset.mem_filter, Fintype.mem_piFinset, s']
    constructor
    · rintro ⟨hu, hP⟩ μ; by_cases h : μ = ν
      · subst h; simpa [Function.update_self] using ⟨hu μ, hP⟩
      · simpa [Function.update_of_ne h] using hu μ
    · intro hu; refine ⟨fun μ ↦ ?_, (Finset.mem_filter.1 (by simpa using hu ν)).2⟩
      by_cases h : μ = ν
      · subst h; exact (Finset.mem_filter.1 (by simpa using hu μ)).1
      · simpa [Function.update_of_ne h] using hu μ
  rw [heq, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ν)]
  simp only [s', Function.update_self]
  congr 1; exact Finset.prod_congr rfl fun μ hμ ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hμ)]

private lemma card_piFinset_filter_two_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Finset ℕ) {ν₁ ν₂ : ι} (hne : ν₁ ≠ ν₂)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ((Fintype.piFinset s).filter (fun u ↦ P₁ (u ν₁) ∧ P₂ (u ν₂))).card =
      ((s ν₁).filter P₁).card * ((s ν₂).filter P₂).card *
        ∏ μ ∈ (Finset.univ.erase ν₁).erase ν₂, (s μ).card := by
  let s₁ := Function.update s ν₁ ((s ν₁).filter P₁)
  let s₂ := Function.update s₁ ν₂ ((s ν₂).filter P₂)
  have heq : (Fintype.piFinset s).filter (fun u ↦ P₁ (u ν₁) ∧ P₂ (u ν₂)) = Fintype.piFinset s₂ := by
    ext u; simp only [Finset.mem_filter, Fintype.mem_piFinset, s₂, s₁]
    constructor
    · rintro ⟨hu, h1, h2⟩ μ; by_cases hμ₂ : μ = ν₂
      · subst hμ₂; simpa [Function.update_self] using ⟨hu μ, h2⟩
      · rw [Function.update_of_ne hμ₂]; by_cases hμ₁ : μ = ν₁
        · subst hμ₁; simpa [Function.update_self] using ⟨hu μ, h1⟩
        · simpa [Function.update_of_ne hμ₁] using hu μ
    · intro hu; refine ⟨fun μ ↦ ?_, ?_, (Finset.mem_filter.1 (by simpa using hu ν₂)).2⟩
      · by_cases hμ₂ : μ = ν₂
        · subst hμ₂; exact (Finset.mem_filter.1 (by simpa using hu μ)).1
        · have h := hu μ; rw [Function.update_of_ne hμ₂] at h; by_cases hμ₁ : μ = ν₁
          · subst hμ₁; exact (Finset.mem_filter.1 (by simpa using h)).1
          · simpa [Function.update_of_ne hμ₁] using h
      · have h := hu ν₁; rw [Function.update_of_ne hne, Function.update_self] at h
        exact (Finset.mem_filter.1 h).2
  have hmem₂ : ν₂ ∈ Finset.univ.erase ν₁ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
  rw [heq, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ν₁),
    ← Finset.mul_prod_erase (Finset.univ.erase ν₁) _ hmem₂]
  have hs₂₁ : s₂ ν₁ = (s ν₁).filter P₁ := by simp [s₂, s₁, Function.update_of_ne hne]
  have hs₂₂ : s₂ ν₂ = (s ν₂).filter P₂ := by simp [s₂]
  rw [hs₂₁, hs₂₂, ← mul_assoc]; congr 1
  exact Finset.prod_congr rfl fun μ hμ ↦ by
    simp [s₂, s₁, Function.update_of_ne (Finset.ne_of_mem_erase hμ),
      Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hμ))]

private lemma card_piFinset_filter_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Finset ℕ) (ν : ι) (P : (ι → ℕ) → Prop) [DecidablePred P] (C : ℝ)
    (hC : ∀ u : ι → ℕ, (∀ μ ≠ ν, u μ ∈ s μ) →
      (((s ν).filter (fun x ↦ P (Function.update u ν x))).card : ℝ) ≤ C * ((s ν).card : ℝ)) :
    (((Fintype.piFinset s).filter P).card : ℝ) ≤ C * ((Fintype.piFinset s).card : ℝ) := by
  let rest : Finset ({μ : ι // μ ≠ ν} → ℕ) := Fintype.piFinset fun μ ↦ s μ.1
  let merge (f : {μ : ι // μ ≠ ν} → ℕ) (x : ℕ) (μ : ι) : ℕ :=
    if h : μ = ν then x else f ⟨μ, h⟩
  have hcard_eq : ((Fintype.piFinset s).filter P).card =
      ∑ f ∈ rest, ((s ν).filter (fun x ↦ P (merge f x))).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun u _ ↦ ⟨fun μ ↦ u μ.1, u ν⟩) ?_ ?_ ?_
    · intro u hu; rcases Finset.mem_filter.1 hu with ⟨hu_pi, hPu⟩
      refine Finset.mem_sigma.2 ⟨Fintype.mem_piFinset.2 fun μ ↦ Fintype.mem_piFinset.1 hu_pi μ.1,
        Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hu_pi ν, ?_⟩⟩
      have hEq : merge (fun μ ↦ u μ.1) (u ν) = u := by
        funext μ; dsimp only [merge]; split_ifs with h <;> [subst h; skip] <;> rfl
      rwa [hEq]
    · intro u₁ _ u₂ _ hEq; funext μ; by_cases h : μ = ν
      · subst h; exact congrArg Sigma.snd hEq
      · exact congrFun (congrArg Sigma.fst hEq) ⟨μ, h⟩
    · intro ⟨f, x⟩ hfx; rw [Finset.mem_sigma] at hfx
      refine ⟨merge f x, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun μ ↦ ?_,
        (Finset.mem_filter.1 hfx.2).2⟩, ?_⟩
      · dsimp only [merge]; split_ifs with h
        · subst h; exact (Finset.mem_filter.1 hfx.2).1
        · exact Fintype.mem_piFinset.1 hfx.1 ⟨μ, h⟩
      · ext1
        · funext ⟨μ, hμ⟩; simp [merge, hμ]
        · simp [merge]
  have hcast : (((Fintype.piFinset s).filter P).card : ℝ) =
      ∑ f ∈ rest, (((s ν).filter (fun x ↦ P (merge f x))).card : ℝ) := by exact_mod_cast hcard_eq
  rw [hcast]
  have hle : ∑ f ∈ rest, (((s ν).filter (fun x ↦ P (merge f x))).card : ℝ) ≤
      ∑ _f ∈ rest, (C * ((s ν).card : ℝ)) := by
    refine Finset.sum_le_sum fun f hf ↦ ?_
    have hfun : ∀ x, merge f x = Function.update (merge f 0) ν x := fun x ↦ by
      funext μ; by_cases h : μ = ν
      · subst h; simp [merge]
      · simp [merge, h]
    have hfilt : (s ν).filter (fun x ↦ P (merge f x)) =
        (s ν).filter (fun x ↦ P (Function.update (merge f 0) ν x)) :=
      Finset.filter_congr fun x _ ↦ by rw [hfun x]
    rw [hfilt]
    refine hC (merge f 0) fun μ hμ ↦ ?_
    have hEq : merge f 0 μ = f ⟨μ, hμ⟩ := by simp [merge, hμ]
    rw [hEq]; exact Fintype.mem_piFinset.1 hf ⟨μ, hμ⟩
  have hrest_card : rest.card * (s ν).card = (Fintype.piFinset s).card := by
    rw [Fintype.card_piFinset, Fintype.card_piFinset,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ν), mul_comm]
    congr 1
    exact Finset.prod_bij (fun μ _ ↦ μ.1) (fun μ _ ↦ Finset.mem_erase.2 ⟨μ.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun μ hμ ↦ ⟨⟨μ, Finset.ne_of_mem_erase hμ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hcast2 : (rest.card : ℝ) * ((s ν).card : ℝ) = ((Fintype.piFinset s).card : ℝ) := by
    exact_mod_cast hrest_card
  refine hle.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ C, mul_assoc, hcast2]

/-- Markov lower bound on a product of dyadic arithmetic-progression intervals: when the tail sum
of `1 / p^2` over primes `p > P₀` is at most `1 / (100 * (r + 1)^2)` and the minimum box side
`Nmin` dominates `r^2 * (Kmax + 1)`, at least half of all tuples `u ∈ ∏ ν, apDyadic Q₀ (k ν)` are
pairwise coprime and satisfy `∑_{p ∣ ∏ u_ν} 1 / p ≤ 1 / 4`. -/
theorem exists_good_dyadic_box_tuples {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₀ Q₀ Nmin Kmax : ℕ} (hQ₀ : 2 ≤ Q₀)
    (hQ₀_dvd : ∀ p : ℕ, p.Prime → p ≤ P₀ → p ∣ Q₀)
    (hQ₀_cop : ∀ p : ℕ, p.Prime → P₀ < p → Nat.Coprime p Q₀)
    (htail : ∀ S : Finset ℕ, (∀ p ∈ S, P₀ < p) →
      ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 / (100 * ((Fintype.card ι : ℝ) + 1) ^ 2))
    {k : ι → ℕ} (hNmin_pos : 0 < Nmin)
    (hNmin_le : ∀ ν : ι, Nmin ≤ (apDyadic Q₀ (k ν)).card)
    (hKmax_ge : ∀ ν : ι, k ν ≤ Kmax)
    (hsmall : 2 * ((Fintype.card ι : ℝ) ^ 2) * ((Kmax : ℝ) + 1) / (Nmin : ℝ) ≤ 1 / 8) :
    ∃ Good ⊆ Fintype.piFinset (fun ν ↦ apDyadic Q₀ (k ν)),
      (∀ u ∈ Good, Pairwise (fun ν₁ ν₂ ↦ Nat.Coprime (u ν₁) (u ν₂)) ∧
        ∑ p ∈ (∏ ν : ι, u ν).primeFactors, ((1 : ℝ) / (p : ℝ)) ≤ 1 / 4) ∧
      ((Fintype.piFinset (fun ν ↦ apDyadic Q₀ (k ν))).card : ℝ) / 2 ≤ (Good.card : ℝ) := by
  classical
  let Box : Finset (ι → ℕ) := Fintype.piFinset (fun ν ↦ apDyadic Q₀ (k ν))
  let Good : Finset (ι → ℕ) := Box.filter (fun u ↦
    Pairwise (fun ν₁ ν₂ ↦ Nat.Coprime (u ν₁) (u ν₂)) ∧
      ∑ p ∈ (∏ ν : ι, u ν).primeFactors, ((1 : ℝ) / (p : ℝ)) ≤ 1 / 4)
  refine ⟨Good, Finset.filter_subset _ _, fun u hu ↦ (Finset.mem_filter.1 hu).2, ?_⟩
  set r : ℕ := Fintype.card ι
  have hNmin_R : (0 : ℝ) < (Nmin : ℝ) := Nat.cast_pos.2 hNmin_pos
  have hdvd_small : ∀ (ν : ι) (p : ℕ), p.Prime → P₀ < p → p ≤ Nmin →
      (((apDyadic Q₀ (k ν)).filter (fun x ↦ p ∣ x)).card : ℝ) ≤
        2 * ((apDyadic Q₀ (k ν)).card : ℝ) / (p : ℝ) := fun ν p hp hpP hpN ↦ by
    have h1 : (((apDyadic Q₀ (k ν)).filter (fun x ↦ p ∣ x)).card : ℝ) ≤
        (((apDyadic Q₀ (k ν)).card / p : ℕ) : ℝ) + 1 := by
      exact_mod_cast card_apDyadic_filter_dvd_le hQ₀ hp.pos (hQ₀_cop p hp hpP) (k := k ν)
    have h2 : (((apDyadic Q₀ (k ν)).card / p : ℕ) : ℝ) ≤
        ((apDyadic Q₀ (k ν)).card : ℝ) / (p : ℝ) := Nat.cast_div_le
    have h3 : (1 : ℝ) ≤ ((apDyadic Q₀ (k ν)).card : ℝ) / (p : ℝ) :=
      (one_le_div (Nat.cast_pos.2 hp.pos)).2 (by exact_mod_cast hpN.trans (hNmin_le ν))
    linarith [show 2 * ((apDyadic Q₀ (k ν)).card : ℝ) / (p : ℝ) =
      ((apDyadic Q₀ (k ν)).card : ℝ) / (p : ℝ) + ((apDyadic Q₀ (k ν)).card : ℝ) / (p : ℝ) by ring]
  have hno_small_prime : ∀ (ν : ι) {x : ℕ}, x ∈ apDyadic Q₀ (k ν) →
      ∀ p : ℕ, p.Prime → p ∣ x → P₀ < p := fun ν x hx p hp hpdvd ↦ by
    by_contra hle; push Not at hle
    exact hp.not_dvd_one ((coprime_of_mem_apDyadic hx).gcd_eq_one ▸
      Nat.dvd_gcd hpdvd (hQ₀_dvd p hp hle))
  let Psmall : Finset ℕ := (Finset.Icc (P₀ + 1) Nmin).filter Nat.Prime
  have hPsmall_gt : ∀ p ∈ Psmall, P₀ < p := fun p hp ↦ by
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1; omega
  have htail_Psmall := htail Psmall hPsmall_gt
  let Bad₁ := Box.filter (fun u ↦ ¬ Pairwise (fun ν₁ ν₂ ↦ Nat.Coprime (u ν₁) (u ν₂)))
  have hBad₁_le : (Bad₁.card : ℝ) ≤ (Box.card : ℝ) / 4 := by
    let pairSmall (ν₁ ν₂ : ι) := Box.filter (fun u ↦ ∃ p ∈ Psmall, p ∣ u ν₁ ∧ p ∣ u ν₂)
    let pairLarge (ν₁ ν₂ : ι) :=
      Box.filter (fun u ↦ ∃ p : ℕ, p.Prime ∧ Nmin < p ∧ p ∣ u ν₁ ∧ p ∣ u ν₂)
    have hBad₁_sub : Bad₁ ⊆ Finset.univ.biUnion fun ν₁ : ι ↦
        (Finset.univ.erase ν₁).biUnion fun ν₂ ↦ pairSmall ν₁ ν₂ ∪ pairLarge ν₁ ν₂ := by
      intro u hu; rcases Finset.mem_filter.1 hu with ⟨huBox, hnot⟩
      unfold Pairwise at hnot; push Not at hnot
      obtain ⟨ν₁, ν₂, hne, hncop⟩ := hnot
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hncop
      have hp1 := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
      have hp2 := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
      have hpP := hno_small_prime ν₁ (Fintype.mem_piFinset.1 huBox ν₁) p hp hp1
      refine Finset.mem_biUnion.2 ⟨ν₁, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨ν₂, Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩, ?_⟩⟩
      by_cases hpN : p ≤ Nmin
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨huBox, p,
          Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hpN⟩, hp⟩, hp1, hp2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨huBox, p, hp, by omega, hp1, hp2⟩)
    have hpairSmall_le : ∀ (ν₁ ν₂ : ι), ν₁ ≠ ν₂ →
        ((pairSmall ν₁ ν₂).card : ℝ) ≤ (4 / (100 * ((r : ℝ) + 1) ^ 2)) * (Box.card : ℝ) :=
      fun ν₁ ν₂ hne ↦ by
        have hsub : pairSmall ν₁ ν₂ ⊆
            Psmall.biUnion fun p ↦ Box.filter (fun u ↦ p ∣ u ν₁ ∧ p ∣ u ν₂) := fun u hu ↦ by
          rcases Finset.mem_filter.1 hu with ⟨huBox, p, hp, h1, h2⟩
          exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨huBox, h1, h2⟩⟩
        have hcard_p : ∀ p ∈ Psmall,
            ((Box.filter (fun u ↦ p ∣ u ν₁ ∧ p ∣ u ν₂)).card : ℝ) ≤
              (4 / (p : ℝ) ^ 2) * (Box.card : ℝ) := fun p hp ↦ by
          have hprime := (Finset.mem_filter.1 hp).2
          have hpP := hPsmall_gt p hp
          have hpN := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2
          have hBox_split : (Box.card : ℝ) = ((apDyadic Q₀ (k ν₁)).card : ℝ) *
              ((apDyadic Q₀ (k ν₂)).card : ℝ) *
              ∏ μ ∈ (Finset.univ.erase ν₁).erase ν₂, ((apDyadic Q₀ (k μ)).card : ℝ) := by
            have hnat : Box.card = (apDyadic Q₀ (k ν₁)).card * (apDyadic Q₀ (k ν₂)).card *
                ∏ μ ∈ (Finset.univ.erase ν₁).erase ν₂, (apDyadic Q₀ (k μ)).card := by
              rw [Fintype.card_piFinset,
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ν₁),
                ← Finset.mul_prod_erase (Finset.univ.erase ν₁) _
                  (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩), mul_assoc]
            exact_mod_cast hnat
          have hcast : ((Box.filter (fun u ↦ p ∣ u ν₁ ∧ p ∣ u ν₂)).card : ℝ) =
              (((apDyadic Q₀ (k ν₁)).filter (fun x ↦ p ∣ x)).card : ℝ) *
                (((apDyadic Q₀ (k ν₂)).filter (fun x ↦ p ∣ x)).card : ℝ) *
                ∏ μ ∈ (Finset.univ.erase ν₁).erase ν₂, ((apDyadic Q₀ (k μ)).card : ℝ) := by
            exact_mod_cast card_piFinset_filter_two_coords (fun ν ↦ apDyadic Q₀ (k ν)) hne
              (fun x ↦ p ∣ x) (fun x ↦ p ∣ x)
          rw [hcast, hBox_split]
          have hmul := mul_le_mul (hdvd_small ν₁ p hprime hpP hpN) (hdvd_small ν₂ p hprime hpP hpN)
            (Nat.cast_nonneg _) (by positivity)
          have hrest_nn : 0 ≤ ∏ μ ∈ (Finset.univ.erase ν₁).erase ν₂,
              ((apDyadic Q₀ (k μ)).card : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
          exact (mul_le_mul_of_nonneg_right hmul hrest_nn).trans_eq (by ring)
        calc ((pairSmall ν₁ ν₂).card : ℝ)
            ≤ ∑ p ∈ Psmall, ((Box.filter (fun u ↦ p ∣ u ν₁ ∧ p ∣ u ν₂)).card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ p ∈ Psmall, (4 / (p : ℝ) ^ 2) * (Box.card : ℝ) := Finset.sum_le_sum hcard_p
          _ = (4 * ∑ p ∈ Psmall, (1 / (p : ℝ) ^ 2)) * (Box.card : ℝ) := by
              rw [← Finset.sum_mul, Finset.mul_sum]; congr 1
              exact Finset.sum_congr rfl fun p _ ↦ by ring
          _ ≤ (4 / (100 * ((r : ℝ) + 1) ^ 2)) * (Box.card : ℝ) := by
              rw [show 4 / (100 * ((r : ℝ) + 1) ^ 2) = 4 * (1 / (100 * ((r : ℝ) + 1) ^ 2)) by ring]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htail_Psmall (by norm_num)) (Nat.cast_nonneg _)
    have hpairLarge_le : ∀ (ν₁ ν₂ : ι), ν₁ ≠ ν₂ →
        ((pairLarge ν₁ ν₂).card : ℝ) ≤ (2 * ((Kmax : ℝ) + 1) / (Nmin : ℝ)) * (Box.card : ℝ) :=
      fun ν₁ ν₂ hne ↦ by
        refine card_piFinset_filter_fiber (fun ν ↦ apDyadic Q₀ (k ν)) ν₂
          (fun u ↦ ∃ p : ℕ, p.Prime ∧ Nmin < p ∧ p ∣ u ν₁ ∧ p ∣ u ν₂)
          (2 * ((Kmax : ℝ) + 1) / (Nmin : ℝ)) fun u hu ↦ ?_
        have hu₁_mem := hu ν₁ hne
        have hu₁_pos : 0 < u ν₁ := lt_of_lt_of_le (pow_pos two_pos _) (mem_apDyadic_iff.1 hu₁_mem).1
        let Pbig := (u ν₁).primeFactors.filter (fun p ↦ Nmin < p)
        let Qx (x : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ Nmin < p ∧
          p ∣ Function.update u ν₂ x ν₁ ∧ p ∣ Function.update u ν₂ x ν₂
        have hfib_sub : (apDyadic Q₀ (k ν₂)).filter Qx ⊆
            Pbig.biUnion fun p ↦ (apDyadic Q₀ (k ν₂)).filter (fun x ↦ p ∣ x) := fun x hx ↦ by
          rcases Finset.mem_filter.1 hx with ⟨hxA, p, hp, hpN, h1, h2⟩
          rw [Function.update_of_ne hne] at h1; rw [Function.update_self] at h2
          exact Finset.mem_biUnion.2 ⟨p,
            Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, h1, hu₁_pos.ne'⟩, hpN⟩,
            Finset.mem_filter.2 ⟨hxA, h2⟩⟩
        have hterm : ∀ p ∈ Pbig, (((apDyadic Q₀ (k ν₂)).filter (fun x ↦ p ∣ x)).card : ℝ) ≤
            (2 / (Nmin : ℝ)) * ((apDyadic Q₀ (k ν₂)).card : ℝ) := fun p hp ↦ by
          rcases Finset.mem_filter.1 hp with ⟨hpF, hpN⟩
          have hprime := Nat.prime_of_mem_primeFactors hpF
          have hpP := hno_small_prime ν₁ hu₁_mem p hprime (Nat.dvd_of_mem_primeFactors hpF)
          have h1 : (((apDyadic Q₀ (k ν₂)).filter (fun x ↦ p ∣ x)).card : ℝ) ≤
              (((apDyadic Q₀ (k ν₂)).card / p : ℕ) : ℝ) + 1 := by
            exact_mod_cast card_apDyadic_filter_dvd_le hQ₀ hprime.pos (hQ₀_cop p hprime hpP)
              (k := k ν₂)
          have h2 : (((apDyadic Q₀ (k ν₂)).card / p : ℕ) : ℝ) ≤
              ((apDyadic Q₀ (k ν₂)).card : ℝ) / (p : ℝ) := Nat.cast_div_le
          have h3 : ((apDyadic Q₀ (k ν₂)).card : ℝ) / (p : ℝ) ≤
              ((apDyadic Q₀ (k ν₂)).card : ℝ) / (Nmin : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNmin_R (by exact_mod_cast hpN.le)
          have h4 : (1 : ℝ) ≤ ((apDyadic Q₀ (k ν₂)).card : ℝ) / (Nmin : ℝ) :=
            (one_le_div hNmin_R).2 (by exact_mod_cast hNmin_le ν₂)
          linarith [show (2 / (Nmin : ℝ)) * ((apDyadic Q₀ (k ν₂)).card : ℝ) =
            ((apDyadic Q₀ (k ν₂)).card : ℝ) / (Nmin : ℝ) +
              ((apDyadic Q₀ (k ν₂)).card : ℝ) / (Nmin : ℝ) by ring]
        have hPbig_card : (Pbig.card : ℝ) ≤ (Kmax : ℝ) + 1 := by
          have h1 := (Finset.card_filter_le (u ν₁).primeFactors (fun p ↦ Nmin < p)).trans
            (primeFactors_card_le_of_lt_two_pow hu₁_pos (mem_apDyadic_iff.1 hu₁_mem).2.1)
          exact_mod_cast h1.trans (Nat.add_le_add_right (hKmax_ge ν₁) 1)
        calc (((apDyadic Q₀ (k ν₂)).filter Qx).card : ℝ)
            ≤ ∑ p ∈ Pbig, (((apDyadic Q₀ (k ν₂)).filter (fun x ↦ p ∣ x)).card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hfib_sub).trans Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ Pbig, (2 / (Nmin : ℝ)) * ((apDyadic Q₀ (k ν₂)).card : ℝ) :=
              Finset.sum_le_sum hterm
          _ = (Pbig.card : ℝ) * ((2 / (Nmin : ℝ)) * ((apDyadic Q₀ (k ν₂)).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((Kmax : ℝ) + 1) * ((2 / (Nmin : ℝ)) * ((apDyadic Q₀ (k ν₂)).card : ℝ)) :=
              mul_le_mul_of_nonneg_right hPbig_card (by positivity)
          _ = (2 * ((Kmax : ℝ) + 1) / (Nmin : ℝ)) * ((apDyadic Q₀ (k ν₂)).card : ℝ) := by ring
    set β : ℝ := 4 / (100 * ((r : ℝ) + 1) ^ 2) + 2 * ((Kmax : ℝ) + 1) / (Nmin : ℝ)
    have hBad₁_nat : Bad₁.card ≤ ∑ ν₁ : ι, ∑ ν₂ ∈ Finset.univ.erase ν₁,
        ((pairSmall ν₁ ν₂).card + (pairLarge ν₁ ν₂).card) :=
      ((Finset.card_le_card hBad₁_sub).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_union_le _ _))
    have hBad₁_R : (Bad₁.card : ℝ) ≤ (r : ℝ) ^ 2 * (β * (Box.card : ℝ)) := by
      have hcast : (Bad₁.card : ℝ) ≤ ∑ ν₁ : ι, ∑ ν₂ ∈ Finset.univ.erase ν₁,
          (((pairSmall ν₁ ν₂).card : ℝ) + ((pairLarge ν₁ ν₂).card : ℝ)) := by
        exact_mod_cast hBad₁_nat
      calc (Bad₁.card : ℝ) ≤ ∑ _ν₁ : ι, ∑ _ν₂ ∈ Finset.univ.erase _ν₁, (β * (Box.card : ℝ)) :=
            hcast.trans (Finset.sum_le_sum fun ν₁ _ ↦ Finset.sum_le_sum fun ν₂ hν₂ ↦ by
              have hne : ν₁ ≠ ν₂ := (Finset.ne_of_mem_erase hν₂).symm
              linarith [hpairSmall_le ν₁ ν₂ hne, hpairLarge_le ν₁ ν₂ hne])
        _ ≤ ∑ _ν₁ : ι, ((r : ℝ) * (β * (Box.card : ℝ))) :=
            Finset.sum_le_sum fun ν₁ _ ↦ by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcr : ((Finset.univ.erase ν₁).card : ℝ) ≤ (r : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.erase_subset ν₁ Finset.univ)
              exact mul_le_mul_of_nonneg_right hcr (by positivity)
        _ = (r : ℝ) ^ 2 * (β * (Box.card : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hcoeff : (r : ℝ) ^ 2 * β ≤ 1 / 4 := by
      have h1 : (r : ℝ) ^ 2 * (4 / (100 * ((r : ℝ) + 1) ^ 2)) ≤ 4 / 100 := by
        have hden : (0 : ℝ) < 100 * ((r : ℝ) + 1) ^ 2 := by positivity
        rw [show (r : ℝ) ^ 2 * (4 / (100 * ((r : ℝ) + 1) ^ 2)) =
            (4 * (r : ℝ) ^ 2) / (100 * ((r : ℝ) + 1) ^ 2) by ring,
          div_le_div_iff₀ hden (by norm_num)]
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have h2 : (r : ℝ) ^ 2 * (2 * ((Kmax : ℝ) + 1) / (Nmin : ℝ)) ≤ 1 / 8 := by
        simpa [mul_div_assoc', mul_assoc, mul_left_comm, mul_comm] using hsmall
      rw [show (r : ℝ) ^ 2 * β = (r : ℝ) ^ 2 * (4 / (100 * ((r : ℝ) + 1) ^ 2)) +
        (r : ℝ) ^ 2 * (2 * ((Kmax : ℝ) + 1) / (Nmin : ℝ)) by simp only [β]; ring]
      linarith
    calc (Bad₁.card : ℝ) ≤ ((r : ℝ) ^ 2 * β) * (Box.card : ℝ) := by linarith
      _ ≤ (1 / 4) * (Box.card : ℝ) := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
      _ = (Box.card : ℝ) / 4 := by ring
  let Bad₂ : Finset (ι → ℕ) := Box.filter (fun u ↦
    (1 : ℝ) / 4 < ∑ p ∈ (∏ ν : ι, u ν).primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)))
  have hBad₂_le : (Bad₂.card : ℝ) ≤ (Box.card : ℝ) / 4 := by
    let Ssmall (u : ι → ℕ) : ℝ :=
      ∑ ν : ι, ∑ p ∈ Psmall.filter (fun p ↦ p ∣ u ν), ((1 : ℝ) / (p : ℝ))
    have hSsmall_gt : ∀ u ∈ Bad₂, 1 / 8 < Ssmall u := fun u hu ↦ by
      rcases Finset.mem_filter.1 hu with ⟨huBox, hgt⟩
      have hprod_sub : (∏ ν : ι, u ν).primeFactors ⊆
          Finset.univ.biUnion fun ν ↦ (u ν).primeFactors := fun p hp ↦ by
        have hprime := Nat.prime_of_mem_primeFactors hp
        obtain ⟨ν, _, hpν⟩ := prime_dvd_finset_prod hprime Finset.univ u
          (Nat.dvd_of_mem_primeFactors hp)
        have huν : 0 < u ν :=
          lt_of_lt_of_le (pow_pos two_pos _) (mem_apDyadic_iff.1 (Fintype.mem_piFinset.1 huBox ν)).1
        exact Finset.mem_biUnion.2 ⟨ν, Finset.mem_univ _,
          Nat.mem_primeFactors.2 ⟨hprime, hpν, huν.ne'⟩⟩
      have hsum_le : ∑ p ∈ (∏ ν : ι, u ν).primeFactors, ((1 : ℝ) / (p : ℝ)) ≤
          ∑ ν : ι, ∑ p ∈ (u ν).primeFactors, ((1 : ℝ) / (p : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hprod_sub fun _ _ _ ↦ by positivity).trans
          (sum_biUnion_le_sum _ _ _ fun _ ↦ by positivity)
      have hsplit_ν : ∀ ν : ι, ∑ p ∈ (u ν).primeFactors, ((1 : ℝ) / (p : ℝ)) ≤
          (∑ p ∈ Psmall.filter (fun p ↦ p ∣ u ν), ((1 : ℝ) / (p : ℝ))) +
            ((Kmax : ℝ) + 1) / (Nmin : ℝ) := fun ν ↦ by
        have huν_mem := Fintype.mem_piFinset.1 huBox ν
        have huν_pos : 0 < u ν := lt_of_lt_of_le (pow_pos two_pos _) (mem_apDyadic_iff.1 huν_mem).1
        have h1 : (u ν).primeFactors.filter (fun p ↦ p ≤ Nmin) ⊆
            Psmall.filter (fun p ↦ p ∣ u ν) := fun p hp ↦ by
          rcases Finset.mem_filter.1 hp with ⟨hpF, hpN⟩
          have hprime := Nat.prime_of_mem_primeFactors hpF
          have hpdvd := Nat.dvd_of_mem_primeFactors hpF
          have hpP := hno_small_prime ν huν_mem p hprime hpdvd
          exact Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hpN⟩, hprime⟩, hpdvd⟩
        have h2 : ∑ p ∈ (u ν).primeFactors.filter (fun p ↦ ¬ p ≤ Nmin), ((1 : ℝ) / (p : ℝ)) ≤
            ((Kmax : ℝ) + 1) / (Nmin : ℝ) := by
          have hc : ((u ν).primeFactors.filter (fun p ↦ ¬ p ≤ Nmin)).card ≤ Kmax + 1 :=
            ((Finset.card_filter_le _ _).trans (primeFactors_card_le_of_lt_two_pow huν_pos
              (mem_apDyadic_iff.1 huν_mem).2.1)).trans (Nat.add_le_add_right (hKmax_ge ν) 1)
          have hcR : (((u ν).primeFactors.filter (fun p ↦ ¬ p ≤ Nmin)).card : ℝ) ≤
              (Kmax : ℝ) + 1 := by exact_mod_cast hc
          calc ∑ p ∈ (u ν).primeFactors.filter (fun p ↦ ¬ p ≤ Nmin), ((1 : ℝ) / (p : ℝ))
              ≤ ∑ _p ∈ (u ν).primeFactors.filter (fun p ↦ ¬ p ≤ Nmin), (1 / (Nmin : ℝ)) :=
                Finset.sum_le_sum fun p hp ↦ one_div_le_one_div_of_le hNmin_R (by
                  have := (Finset.mem_filter.1 hp).2; exact_mod_cast (by omega : Nmin ≤ p))
            _ = (((u ν).primeFactors.filter (fun p ↦ ¬ p ≤ Nmin)).card : ℝ) / (Nmin : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            _ ≤ ((Kmax : ℝ) + 1) / (Nmin : ℝ) := div_le_div_of_nonneg_right hcR hNmin_R.le
        have hpart := (Finset.sum_filter_add_sum_filter_not (u ν).primeFactors (fun p ↦ p ≤ Nmin)
          (f := fun p : ℕ ↦ ((1 : ℝ) / (p : ℝ)))).symm
        have h1_sum := Finset.sum_le_sum_of_subset_of_nonneg h1
          (f := fun p : ℕ ↦ ((1 : ℝ) / (p : ℝ))) fun _ _ _ ↦ by positivity
        rw [hpart]; linarith
      have htot_large : ∑ _ν : ι, (((Kmax : ℝ) + 1) / (Nmin : ℝ)) ≤ 1 / 8 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hr_le : (r : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by
          rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hpos
          · simp [← h0]
          · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hpos
            nlinarith
        calc (r : ℝ) * (((Kmax : ℝ) + 1) / (Nmin : ℝ))
            ≤ (2 * (r : ℝ) ^ 2) * (((Kmax : ℝ) + 1) / (Nmin : ℝ)) :=
              mul_le_mul_of_nonneg_right hr_le (by positivity)
          _ = 2 * ((r : ℝ) ^ 2) * ((Kmax : ℝ) + 1) / (Nmin : ℝ) := by ring
          _ ≤ 1 / 8 := hsmall
      have htot : ∑ ν : ι, ∑ p ∈ (u ν).primeFactors, ((1 : ℝ) / (p : ℝ)) ≤
          Ssmall u + ∑ _ν : ι, (((Kmax : ℝ) + 1) / (Nmin : ℝ)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun ν _ ↦ hsplit_ν ν
      linarith
    have hmarkov : (1 / 8) * (Bad₂.card : ℝ) ≤ ∑ u ∈ Box, Ssmall u := by
      calc (1 / 8) * (Bad₂.card : ℝ) = ∑ _u ∈ Bad₂, (1 / 8 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ Bad₂, Ssmall u := Finset.sum_le_sum fun u hu ↦ (hSsmall_gt u hu).le
        _ ≤ ∑ u ∈ Box, Ssmall u := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hexp_le : ∑ u ∈ Box, Ssmall u ≤ (1 / 50) * (Box.card : ℝ) := by
      have hswap : ∑ u ∈ Box, Ssmall u =
          ∑ ν : ι, ∑ p ∈ Psmall, (1 / (p : ℝ)) * ((Box.filter (fun u ↦ p ∣ u ν)).card : ℝ) := by
        simp only [Ssmall]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        calc ∑ u ∈ Box, ∑ p ∈ Psmall.filter (fun p ↦ p ∣ u ν), (1 / (p : ℝ))
            = ∑ u ∈ Box, ∑ p ∈ Psmall, if p ∣ u ν then (1 / (p : ℝ)) else 0 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
          _ = ∑ p ∈ Psmall, ∑ u ∈ Box, if p ∣ u ν then (1 / (p : ℝ)) else 0 := Finset.sum_comm
          _ = ∑ p ∈ Psmall, (1 / (p : ℝ)) * ((Box.filter (fun u ↦ p ∣ u ν)).card : ℝ) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hswap]
      have hcoord : ∀ (ν : ι) (p : ℕ), p ∈ Psmall →
          (1 / (p : ℝ)) * ((Box.filter (fun u ↦ p ∣ u ν)).card : ℝ) ≤
            (2 / (p : ℝ) ^ 2) * (Box.card : ℝ) := fun ν p hp ↦ by
        have hprime := (Finset.mem_filter.1 hp).2
        have hpP := hPsmall_gt p hp
        have hpN := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2
        have hBox_split : (Box.card : ℝ) = ((apDyadic Q₀ (k ν)).card : ℝ) *
            ∏ μ ∈ Finset.univ.erase ν, ((apDyadic Q₀ (k μ)).card : ℝ) := by
          have hnat : Box.card = (apDyadic Q₀ (k ν)).card *
              ∏ μ ∈ Finset.univ.erase ν, (apDyadic Q₀ (k μ)).card := by
            rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ν)]
          exact_mod_cast hnat
        have hcast : ((Box.filter (fun u ↦ p ∣ u ν)).card : ℝ) =
            (((apDyadic Q₀ (k ν)).filter (fun x ↦ p ∣ x)).card : ℝ) *
              ∏ μ ∈ Finset.univ.erase ν, ((apDyadic Q₀ (k μ)).card : ℝ) := by
          exact_mod_cast card_piFinset_filter_coord (fun μ ↦ apDyadic Q₀ (k μ)) ν (fun x ↦ p ∣ x)
        rw [hcast, hBox_split]
        have hrest_nn : 0 ≤ ∏ μ ∈ Finset.univ.erase ν, ((apDyadic Q₀ (k μ)).card : ℝ) :=
          Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hdvd_small ν p hprime hpP hpN) hrest_nn)
          (by positivity : 0 ≤ 1 / (p : ℝ))
        exact hmul.trans_eq (by ring)
      calc ∑ ν : ι, ∑ p ∈ Psmall, (1 / (p : ℝ)) * ((Box.filter (fun u ↦ p ∣ u ν)).card : ℝ)
          ≤ ∑ _ν : ι, ∑ p ∈ Psmall, (2 / (p : ℝ) ^ 2) * (Box.card : ℝ) :=
            Finset.sum_le_sum fun ν _ ↦ Finset.sum_le_sum fun p hp ↦ hcoord ν p hp
        _ = (r : ℝ) * (2 * (∑ p ∈ Psmall, (1 / (p : ℝ) ^ 2))) * (Box.card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
              Finset.mul_sum, mul_assoc]
            congr 1; congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ (r : ℝ) * (2 * (1 / (100 * ((r : ℝ) + 1) ^ 2))) * (Box.card : ℝ) := by gcongr
        _ ≤ (1 / 50) * (Box.card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hden : (0 : ℝ) < 100 * ((r : ℝ) + 1) ^ 2 := by positivity
            rw [show (r : ℝ) * (2 * (1 / (100 * ((r : ℝ) + 1) ^ 2))) =
                (2 * (r : ℝ)) / (100 * ((r : ℝ) + 1) ^ 2) by ring,
              div_le_div_iff₀ hden (by norm_num)]
            nlinarith [Nat.cast_nonneg (α := ℝ) r]
    linarith
  have hcompl : Box \ Good ⊆ Bad₁ ∪ Bad₂ := fun u hu ↦ by
    rcases Finset.mem_sdiff.1 hu with ⟨huBox, huNot⟩
    change u ∉ Box.filter _ at huNot; rw [Finset.mem_filter] at huNot; push Not at huNot
    by_cases hp : Pairwise (fun ν₁ ν₂ ↦ Nat.Coprime (u ν₁) (u ν₂))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨huBox, huNot huBox hp⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨huBox, hp⟩)
  have hdiff_nat := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : Good ⊆ Box)
  have hdiff_le := (Finset.card_le_card hcompl).trans (Finset.card_union_le _ _)
  have hcast : ((Box \ Good).card : ℝ) + (Good.card : ℝ) = (Box.card : ℝ) := by
    exact_mod_cast hdiff_nat
  have hcast2 : ((Box \ Good).card : ℝ) ≤ (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := by
    exact_mod_cast hdiff_le
  linarith

end MarkovBox

end PaperLib.AlgebraicGeometry.Toric
