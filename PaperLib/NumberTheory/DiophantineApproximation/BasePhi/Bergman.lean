module

public import PaperLib.NumberTheory.DiophantineApproximation.BasePhi.Basic
import PaperLib.NumberTheory.DiophantineApproximation.BasePhi.MultisetRep

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bergman Lucas Intervals, Closed Forms, and Recursive Structure

This module extends `PaperLib.NumberTheory.DiophantineApproximation.BasePhi.Basic` with closed-form
Bergman representations `PaperLib.Nat.bergmanRep` for Lucas numbers and their successors
($L_{2n}, L_{2n + 1}, L_{2n} + 1, L_{2n + 1} + 1$), constant-length Bergman Lucas intervals
`PaperLib.BasePhi.bergmanLambda` ($\Lambda_n$, Hart–Sanchis 1999 / Grabner et al. 1994), binary
Bergman digits `PaperLib.BasePhi.bergmanDigit`, and Dekking's Recursive Structure Theorem for
`PaperLib.Nat.bergmanRep` (`PaperLib.BasePhi.bergmanRep_lucasEven_add`,
`PaperLib.BasePhi.bergmanRep_I`, `PaperLib.BasePhi.bergmanRep_J`, `PaperLib.BasePhi.bergmanRep_K`).

## Main declarations

- `PaperLib.BasePhi.bergmanLambda`, `PaperLib.BasePhi.bergmanSubI`,
  `PaperLib.BasePhi.bergmanSubJ`, `PaperLib.BasePhi.bergmanSubK`:
  Lucas intervals $\Lambda_n$ and the three-way subdivision $I_n^B, J_n^B, K_n^B$ of
  $\Lambda_{2n + 1}$.
- `PaperLib.BasePhi.bergmanDigit`: binary digits $d_i(N) \in \{0, 1\}$ of
  `PaperLib.Nat.bergmanRep N`.
- `PaperLib.BasePhi.bergmanRep_lucasEven`, `PaperLib.BasePhi.bergmanRep_lucasOdd`,
  `PaperLib.BasePhi.bergmanRep_lucasEven_add_one`, `PaperLib.BasePhi.bergmanRep_lucasOdd_add_one`:
  closed-form Bergman supports for $L_{2n}, L_{2n + 1}, L_{2n} + 1, L_{2n + 1} + 1$.
- `PaperLib.BasePhi.bergmanLeft_eq_even_iff`, `PaperLib.BasePhi.bergmanLeft_eq_odd_iff`:
  exact characterization of $\Lambda_{2n}$ and $\Lambda_{2n + 1}$ via `PaperLib.Nat.bergmanLeft`
  and `PaperLib.Nat.bergmanRight`.
- `PaperLib.BasePhi.bergmanRep_lucasEven_add`, `PaperLib.BasePhi.bergmanRep_I`,
  `PaperLib.BasePhi.bergmanRep_J`, `PaperLib.BasePhi.bergmanRep_K`:
  Recursive Structure Theorem for `PaperLib.Nat.bergmanRep`.
-/

public section

open scoped goldenRatio

namespace PaperLib.BasePhi

/-! ### Bergman Lucas intervals and subdivisions -/

/-- The Bergman Lucas interval $\Lambda_n \subset \mathbb{N}$ of constant expansion length for
$n \ge 1$: $\Lambda_{2n} = [L_{2n}, L_{2n + 1}]$ and
$\Lambda_{2n + 1} = [L_{2n + 1} + 1, L_{2n + 2} - 1]$ (empty at $n = 0$). -/
def bergmanLambda (n : ℕ) : Set ℕ :=
  if n = 0 then ∅
  else if Even n then Set.Icc (Nat.lucas n) (Nat.lucas (n + 1))
  else Set.Icc (Nat.lucas n + 1) (Nat.lucas (n + 1) - 1)

/-- Definitional unfolding of `PaperLib.BasePhi.bergmanLambda`. -/
theorem bergmanLambda_def (n : ℕ) :
    bergmanLambda n =
      if n = 0 then ∅
      else if Even n then Set.Icc (Nat.lucas n) (Nat.lucas (n + 1))
      else Set.Icc (Nat.lucas n + 1) (Nat.lucas (n + 1) - 1) := by
  rfl

@[simp]
theorem bergmanLambda_zero : bergmanLambda 0 = ∅ := by
  simp [bergmanLambda]

theorem bergmanLambda_even {n : ℕ} (hn : 1 ≤ n) :
    bergmanLambda (2 * n) = Set.Icc (Nat.lucas (2 * n)) (Nat.lucas (2 * n + 1)) := by
  have hne : 2 * n ≠ 0 := by omega
  simp [bergmanLambda, hne]

theorem bergmanLambda_odd (n : ℕ) :
    bergmanLambda (2 * n + 1) =
      Set.Icc (Nat.lucas (2 * n + 1) + 1) (Nat.lucas (2 * n + 2) - 1) := by
  have hodd : ¬ Even (2 * n + 1) := by simp
  simp [bergmanLambda, hodd]

/-- First subinterval $I_n^B = [L_{2n + 1} + 1, L_{2n + 1} + L_{2n - 2} - 1]$ of
$\Lambda_{2n + 1}$ for $n \ge 2$. -/
def bergmanSubI (n : ℕ) : Set ℕ :=
  Set.Icc (Nat.lucas (2 * n + 1) + 1) (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) - 1)

/-- Middle subinterval $J_n^B = [L_{2n + 1} + L_{2n - 2}, L_{2n + 1} + L_{2n - 1}]$ of
$\Lambda_{2n + 1}$ for $n \ge 2$. -/
def bergmanSubJ (n : ℕ) : Set ℕ :=
  Set.Icc (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2))
    (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1))

/-- Third subinterval $K_n^B = [L_{2n + 1} + L_{2n - 1} + 1, L_{2n + 2} - 1]$ of
$\Lambda_{2n + 1}$ for $n \ge 2$. -/
def bergmanSubK (n : ℕ) : Set ℕ :=
  Set.Icc (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + 1) (Nat.lucas (2 * n + 2) - 1)

/-- Definitional unfolding of `PaperLib.BasePhi.bergmanSubI`. -/
theorem bergmanSubI_def (n : ℕ) :
    bergmanSubI n =
      Set.Icc (Nat.lucas (2 * n + 1) + 1) (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) - 1) := by
  rfl

/-- Definitional unfolding of `PaperLib.BasePhi.bergmanSubJ`. -/
theorem bergmanSubJ_def (n : ℕ) :
    bergmanSubJ n =
      Set.Icc (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2))
        (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1)) := by
  rfl

/-- Definitional unfolding of `PaperLib.BasePhi.bergmanSubK`. -/
theorem bergmanSubK_def (n : ℕ) :
    bergmanSubK n =
      Set.Icc (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + 1) (Nat.lucas (2 * n + 2) - 1) := by
  rfl

/-! ### Helper arithmetic for Lucas indices and interval partitions -/

private lemma lucas_three : Nat.lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]

private lemma lucas_four : Nat.lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_two, lucas_three]

private lemma lucas_five : Nat.lucas 5 = 11 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, Nat.lucas_add_two, lucas_three, lucas_four]

private lemma lucas_strictMono_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    Nat.lucas a < Nat.lucas b :=
  Nat.lucas_strictMonoOn ha (le_trans ha hab.le) hab

private lemma lucas_mono_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.lucas a ≤ Nat.lucas b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (lucas_strictMono_of_one_le ha hlt).le

private lemma add_two_le_lucas_add_two (k : ℕ) : k + 2 ≤ Nat.lucas (k + 2) := by
  induction k with
  | zero =>
    change 2 ≤ Nat.lucas 2
    rw [Nat.lucas_two]
    decide
  | succ k ih =>
    have h1 : 1 ≤ Nat.lucas (k + 1) := Nat.one_le_lucas _
    have h2 : Nat.lucas (k + 3) = Nat.lucas (k + 1) + Nat.lucas (k + 2) := Nat.lucas_add_two (k + 1)
    change k + 3 ≤ Nat.lucas (k + 3)
    omega

private lemma exists_lucas_gt (N : ℕ) : ∃ m : ℕ, N < Nat.lucas m := by
  refine ⟨N + 3, ?_⟩
  have h := add_two_le_lucas_add_two (N + 1)
  rw [show N + 1 + 2 = N + 3 by omega] at h
  omega

private lemma bergmanLambda_partition (N : ℕ) (hN : 2 ≤ N) :
    (∃ n ≥ 1, N ∈ bergmanLambda (2 * n)) ∨ (∃ n : ℕ, N ∈ bergmanLambda (2 * n + 1)) := by
  classical
  set m := Nat.find (exists_lucas_gt N)
  have hm_hi : N < Nat.lucas m := Nat.find_spec (exists_lucas_gt N)
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hle : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · rw [h0, Nat.lucas_zero] at hm_hi; omega
    · rw [h1, Nat.lucas_one] at hm_hi; omega
  have hm_lo : Nat.lucas (m - 1) ≤ N := by
    have hnot := Nat.find_min (exists_lucas_gt N) (show m - 1 < m by omega)
    omega
  rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
  · have hr1 : 1 ≤ r := by omega
    rw [show m - 1 = 2 * r - 1 by omega] at hm_lo
    rw [hr] at hm_hi
    by_cases hEq : N = Nat.lucas (2 * r - 1)
    · rcases eq_or_ne r 1 with rfl | hr_ne1
      · rw [show 2 * 1 - 1 = 1 by decide, Nat.lucas_one] at hEq; omega
      · left
        refine ⟨r - 1, by omega, ?_⟩
        rw [bergmanLambda_even (by omega), Set.mem_Icc, hEq]
        rw [show 2 * (r - 1) + 1 = 2 * r - 1 by omega]
        exact ⟨lucas_mono_of_one_le (by omega) (by omega), le_rfl⟩
    · right
      refine ⟨r - 1, ?_⟩
      rw [bergmanLambda_odd, Set.mem_Icc]
      rw [show 2 * (r - 1) + 2 = 2 * r by omega, show 2 * (r - 1) + 1 = 2 * r - 1 by omega]
      omega
  · have hr1 : 1 ≤ r := by omega
    left
    refine ⟨r, hr1, ?_⟩
    rw [bergmanLambda_even hr1, Set.mem_Icc]
    rw [show m - 1 = 2 * r by omega] at hm_lo
    rw [hr] at hm_hi
    omega

private lemma bergman_disjoint_even_odd_mem {N : ℕ} :
    (∀ n₁ n₂, 1 ≤ n₁ → 1 ≤ n₂ → N ∈ bergmanLambda (2 * n₁) → N ∈ bergmanLambda (2 * n₂) →
      n₁ = n₂) ∧
    (∀ n₁ n₂, N ∈ bergmanLambda (2 * n₁ + 1) → N ∈ bergmanLambda (2 * n₂ + 1) → n₁ = n₂) ∧
    (∀ n₁ n₂, 1 ≤ n₁ → N ∈ bergmanLambda (2 * n₁) → N ∉ bergmanLambda (2 * n₂ + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ h1 h2 hm1 hm2
    rw [bergmanLambda_even h1, Set.mem_Icc] at hm1
    rw [bergmanLambda_even h2, Set.mem_Icc] at hm2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := lucas_strictMono_of_one_le (by omega) (show 2 * n₁ + 1 < 2 * n₂ by omega)
      omega
    · have := lucas_strictMono_of_one_le (by omega) (show 2 * n₂ + 1 < 2 * n₁ by omega)
      omega
  · intro n₁ n₂ hm1 hm2
    rw [bergmanLambda_odd, Set.mem_Icc] at hm1 hm2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := lucas_mono_of_one_le (by omega) (show 2 * n₁ + 2 ≤ 2 * n₂ + 1 by omega)
      omega
    · have := lucas_mono_of_one_le (by omega) (show 2 * n₂ + 2 ≤ 2 * n₁ + 1 by omega)
      omega
  · intro n₁ n₂ h1 hm1 hm2
    rw [bergmanLambda_even h1, Set.mem_Icc] at hm1
    rw [bergmanLambda_odd, Set.mem_Icc] at hm2
    rcases le_or_gt n₂ (n₁ - 1) with hle | hgt
    · have := lucas_mono_of_one_le (by omega) (show 2 * n₂ + 2 ≤ 2 * n₁ by omega)
      omega
    · have := lucas_mono_of_one_le (by omega) (show 2 * n₁ + 1 ≤ 2 * n₂ + 1 by omega)
      omega

/-! ### Existence and invariants of Bergman supports -/

private lemma lucas_even_zpow (n : ℕ) :
    (Nat.lucas (2 * n) : ℝ) = φ ^ (2 * (n : ℤ)) + φ ^ (-2 * (n : ℤ)) := by
  have h := (PaperLib.Real.goldenRatio_even_pow_add_zpow_neg n).symm
  norm_cast at h ⊢

private lemma lucas_odd_zpow (n : ℕ) :
    (Nat.lucas (2 * n + 1) : ℝ) = φ ^ (2 * (n : ℤ) + 1) - φ ^ (-(2 * (n : ℤ) + 1)) := by
  have h := (PaperLib.Real.goldenRatio_odd_pow_sub_zpow_neg n).symm
  norm_cast at h ⊢

private def BergmanInvSet (N : ℕ) (S : Finset ℤ) : Prop :=
  (IsBergman S ∧ eval S = (N : ℝ)) ∧
    (∀ n ≥ 1, N ∈ bergmanLambda (2 * n) →
      S.Nonempty ∧ (∀ i ∈ S, -(2 * (n : ℤ)) ≤ i ∧ i ≤ 2 * (n : ℤ)) ∧
        2 * (n : ℤ) ∈ S ∧ -(2 * (n : ℤ)) ∈ S) ∧
    (∀ n : ℕ, N ∈ bergmanLambda (2 * n + 1) →
      S.Nonempty ∧ (∀ i ∈ S, -(2 * (n : ℤ) + 2) ≤ i ∧ i ≤ 2 * (n : ℤ) + 1) ∧
        2 * (n : ℤ) + 1 ∈ S ∧ -(2 * (n : ℤ) + 2) ∈ S ∧ (1 ≤ n → -(2 * (n : ℤ)) ∉ S))

private lemma eval_base_values :
    eval (∅ : Finset ℤ) = ((0 : ℕ) : ℝ) ∧
      eval ({0} : Finset ℤ) = ((1 : ℕ) : ℝ) ∧
      eval ({1, -2} : Finset ℤ) = ((2 : ℕ) : ℝ) ∧
      eval ({2, -2} : Finset ℤ) = ((3 : ℕ) : ℝ) ∧
      eval ({2, 0, -2} : Finset ℤ) = ((4 : ℕ) : ℝ) ∧
      eval ({3, -1, -4} : Finset ℤ) = ((5 : ℕ) : ℝ) ∧
      eval ({3, 1, -4} : Finset ℤ) = ((6 : ℕ) : ℝ) := by
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hm1 : φ ^ (-1 : ℤ) = φ - 1 := by
    rw [zpow_neg_one, Real.inv_goldenRatio]
    linarith [Real.goldenRatio_add_goldenConj]
  have hm2 : φ ^ (-2 : ℤ) = 2 - φ := by
    have hmul : φ ^ (2 : ℤ) * (2 - φ) = 1 := by
      calc
        φ ^ (2 : ℤ) * (2 - φ) = (φ + 1) * (2 - φ) := by norm_cast; rw [hsq]
        _ = -φ ^ 2 + φ + 2 := by ring
        _ = -(φ + 1) + φ + 2 := by rw [hsq]
        _ = 1 := by ring
    rw [zpow_neg]
    exact inv_eq_of_mul_eq_one_right hmul
  have hm4 : φ ^ (-4 : ℤ) = 5 - 3 * φ := by
    have hpow4 : φ ^ (4 : ℤ) = 3 * φ + 2 := by
      calc
        φ ^ (4 : ℤ) = (φ ^ 2) ^ 2 := by norm_cast; ring
        _ = (φ + 1) ^ 2 := by rw [hsq]
        _ = φ ^ 2 + 2 * φ + 1 := by ring
        _ = 3 * φ + 2 := by rw [hsq]; ring
    rw [zpow_neg, hpow4]
    have hmul : (3 * φ + 2) * (5 - 3 * φ) = 1 := by
      calc
        (3 * φ + 2) * (5 - 3 * φ) = -9 * φ ^ 2 + 9 * φ + 10 := by ring
        _ = -9 * (φ + 1) + 9 * φ + 10 := by rw [hsq]
        _ = 1 := by ring
    exact inv_eq_of_mul_eq_one_right hmul
  have hp1 : φ ^ (1 : ℤ) = φ := zpow_one φ
  have hp2 : φ ^ (2 : ℤ) = φ + 1 := by norm_cast
  have hp3 : φ ^ (3 : ℤ) = 2 * φ + 1 := by
    calc
      φ ^ (3 : ℤ) = φ ^ 2 * φ := by norm_cast
      _ = (φ + 1) * φ := by rw [hsq]
      _ = φ ^ 2 + φ := by ring
      _ = 2 * φ + 1 := by rw [hsq]; ring
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_def, Finset.sum_insert (by decide), Finset.sum_singleton, hp1, hm2]; push_cast; ring
  · rw [eval_def, Finset.sum_insert (by decide), Finset.sum_singleton, hp2, hm2]; push_cast; ring
  · rw [eval_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hp2, zpow_zero, hm2]; push_cast; ring
  · rw [eval_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hp3, hm1, hm4]; push_cast; ring
  · rw [eval_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hp3, hp1, hm4]; push_cast; ring

private lemma isNoAdjacent_pair {a b : ℤ} (hab : a + 1 ≠ b) (hba : b + 1 ≠ a) :
    IsBergman ({a, b} : Finset ℤ) := by
  intro i hi hi1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi1
  rcases hi with rfl | rfl <;> rcases hi1 with h | h <;> omega

private lemma isNoAdjacent_triple {a b c : ℤ}
    (hab : a + 1 ≠ b) (hac : a + 1 ≠ c) (hba : b + 1 ≠ a)
    (hbc : b + 1 ≠ c) (hca : c + 1 ≠ a) (hcb : c + 1 ≠ b) :
    IsBergman ({a, b, c} : Finset ℤ) := by
  intro i hi hi1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi1
  rcases hi with rfl | rfl | rfl <;> rcases hi1 with h | h | h <;> omega

private lemma bergmanInvSet_of_bounds {N : ℕ} {S : Finset ℤ} (hsup : IsBergman S ∧ eval S = (N : ℝ))
    (heven : ∀ n ≥ 1, N ∈ bergmanLambda (2 * n) →
      S.Nonempty ∧ (∀ i ∈ S, -(2 * (n : ℤ)) ≤ i ∧ i ≤ 2 * (n : ℤ)) ∧
        2 * (n : ℤ) ∈ S ∧ -(2 * (n : ℤ)) ∈ S)
    (hodd : ∀ n : ℕ, N ∈ bergmanLambda (2 * n + 1) →
      S.Nonempty ∧ (∀ i ∈ S, -(2 * (n : ℤ) + 2) ≤ i ∧ i ≤ 2 * (n : ℤ) + 1) ∧
        2 * (n : ℤ) + 1 ∈ S ∧ -(2 * (n : ℤ) + 2) ∈ S ∧ (1 ≤ n → -(2 * (n : ℤ)) ∉ S)) :
    BergmanInvSet N S :=
  ⟨hsup, heven, hodd⟩

private lemma bounds_of_le_lucas_odd {k n : ℕ} {Sk : Finset ℤ} (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (hk_le : k ≤ Nat.lucas (2 * n - 1)) (hinv : BergmanInvSet k Sk) :
    ∀ i ∈ Sk, -(2 * (n : ℤ) - 2) ≤ i ∧ i ≤ 2 * (n : ℤ) - 2 := by
  intro i hi
  rcases eq_or_ne k 1 with rfl | hk_ne1
  · have hk_eq : Sk = {0} :=
      eq_of_isBergman_of_eval_eq hinv.1.1 (isBergman_singleton 0)
      (hinv.1.2.trans eval_base_values.2.1.symm)
    rw [hk_eq, Finset.mem_singleton] at hi
    subst hi; omega
  · have hpart := bergmanLambda_partition k (by omega)
    rcases hpart with ⟨m, hm1, hmem⟩ | ⟨m, hmem⟩
    · have hm_lt : m ≤ n - 1 := by
        rw [bergmanLambda_even hm1, Set.mem_Icc] at hmem
        by_contra hlt
        have := lucas_strictMono_of_one_le (by omega) (show 2 * n - 1 < 2 * m by omega)
        omega
      have hb := (hinv.2.1 m hm1 hmem).2.1 i hi
      have hm_z : (m : ℤ) ≤ (n : ℤ) - 1 := by omega
      omega
    · have hm_lt : m + 1 ≤ n - 1 := by
        rw [bergmanLambda_odd, Set.mem_Icc] at hmem
        by_contra hlt
        have := lucas_mono_of_one_le (by omega) (show 2 * n - 1 ≤ 2 * m + 1 by omega)
        omega
      have hb := (hinv.2.2 m hmem).2.1 i hi
      have hm_z : (m : ℤ) + 1 ≤ (n : ℤ) - 1 := by omega
      omega

private lemma isBergmanSupport_lucasEven_add_helper {n k : ℕ} {Sk : Finset ℤ} (hn : 1 ≤ n)
    (hk_sup : IsBergman Sk ∧ eval Sk = (k : ℝ))
    (hb : ∀ i ∈ Sk, -(2 * (n : ℤ) - 2) ≤ i ∧ i ≤ 2 * (n : ℤ) - 2) :
    IsBergman (insert (2 * (n : ℤ)) (insert (-2 * (n : ℤ)) Sk)) ∧
      eval (insert (2 * (n : ℤ)) (insert (-2 * (n : ℤ)) Sk)) =
        ((Nat.lucas (2 * n) + k : ℕ) : ℝ) := by
  have hneg_not : -2 * (n : ℤ) ∉ Sk := fun h ↦ by have := hb _ h; omega
  have hpos_not : 2 * (n : ℤ) ∉ insert (-2 * (n : ℤ)) Sk := by
    simp only [Finset.mem_insert]
    rintro (h | h)
    · omega
    · have := hb _ h; omega
  refine ⟨?_, ?_⟩
  · have hadj1 : IsBergman (insert (-2 * (n : ℤ)) Sk) :=
      hk_sup.1.insert (fun h ↦ by have := hb _ h; omega) (fun h ↦ by have := hb _ h; omega)
    have hprev : 2 * (n : ℤ) - 1 ∉ insert (-2 * (n : ℤ)) Sk := by
      simp only [Finset.mem_insert]
      rintro (h | h)
      · omega
      · have := hb _ h; omega
    have hnext : 2 * (n : ℤ) + 1 ∉ insert (-2 * (n : ℤ)) Sk := by
      simp only [Finset.mem_insert]
      rintro (h | h)
      · omega
      · have := hb _ h; omega
    exact hadj1.insert hprev hnext
  · rw [eval_def, Finset.sum_insert hpos_not, Finset.sum_insert hneg_not, ← eval_def,
      hk_sup.2]
    push_cast
    rw [lucas_even_zpow]
    ring

private lemma inv_of_odd_prev {n k : ℕ} {Sarg : Finset ℤ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk_lt : k < Nat.lucas (2 * n - 2))
    (hSarg : BergmanInvSet (Nat.lucas (2 * n - 1) + k) Sarg) :
    (∀ i ∈ Sarg, -(2 * (n : ℤ)) ≤ i ∧ i ≤ 2 * (n : ℤ) - 1) ∧
      2 * (n : ℤ) - 1 ∈ Sarg ∧ -2 * (n : ℤ) ∈ Sarg ∧ -(2 * (n : ℤ) - 2) ∉ Sarg := by
  have hsub1 : Nat.lucas (2 * n - 2) + Nat.lucas (2 * n - 1) = Nat.lucas (2 * n) := by
    have h := (Nat.lucas_add_two (2 * n - 2)).symm
    rwa [show 2 * n - 2 + 1 = 2 * n - 1 by omega, show 2 * n - 2 + 2 = 2 * n by omega] at h
  have harg_mem : Nat.lucas (2 * n - 1) + k ∈ bergmanLambda (2 * (n - 1) + 1) := by
    rw [bergmanLambda_odd, Set.mem_Icc]
    rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, show 2 * (n - 1) + 2 = 2 * n by omega]
    omega
  have hinv_arg := hSarg.2.2 (n - 1) harg_mem
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · have := hinv_arg.2.1 i hi; rw [hcast] at this; omega
  · have := hinv_arg.2.2.1
    rwa [hcast, show 2 * ((n : ℤ) - 1) + 1 = 2 * n - 1 by ring] at this
  · have := hinv_arg.2.2.2.1
    rwa [hcast, show -(2 * ((n : ℤ) - 1) + 2) = -2 * n by ring] at this
  · have := hinv_arg.2.2.2.2 (by omega)
    rwa [hcast, show -(2 * ((n : ℤ) - 1)) = -(2 * n - 2) by ring] at this

private lemma inv_of_even_prev {n k : ℕ} {Sarg : Finset ℤ} (hn : 2 ≤ n)
    (hk_le : k ≤ Nat.lucas (2 * n - 3))
    (hSarg : BergmanInvSet (Nat.lucas (2 * n - 2) + k) Sarg) :
    (∀ i ∈ Sarg, -(2 * (n : ℤ) - 2) ≤ i ∧ i ≤ 2 * (n : ℤ) - 2) ∧
      -(2 * (n : ℤ) - 2) ∈ Sarg := by
  have hsub0 : Nat.lucas (2 * n - 3) + Nat.lucas (2 * n - 2) = Nat.lucas (2 * n - 1) := by
    have h := (Nat.lucas_add_two (2 * n - 3)).symm
    rwa [show 2 * n - 3 + 1 = 2 * n - 2 by omega, show 2 * n - 3 + 2 = 2 * n - 1 by omega] at h
  have harg_mem : Nat.lucas (2 * n - 2) + k ∈ bergmanLambda (2 * (n - 1)) := by
    rw [bergmanLambda_even (by omega), Set.mem_Icc]
    rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, show 2 * (n - 1) = 2 * n - 2 by omega]
    omega
  have hinv_arg := hSarg.2.1 (n - 1) (by omega) harg_mem
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have := hinv_arg.2.1 i hi; rw [hcast] at this; omega
  · have := hinv_arg.2.2.2
    rwa [hcast, show -(2 * ((n : ℤ) - 1)) = -(2 * n - 2) by ring] at this

private lemma isBergmanSupport_I_helper {n k : ℕ} {Sarg : Finset ℤ}
    (hn : 2 ≤ n) (hk_sup : IsBergman Sarg ∧ eval Sarg = ((Nat.lucas (2 * n - 1) + k : ℕ) : ℝ))
    (hbounds : ∀ i ∈ Sarg, -(2 * (n : ℤ)) ≤ i ∧ i ≤ 2 * (n : ℤ) - 1)
    (htop_mem : 2 * (n : ℤ) - 1 ∈ Sarg) (hbot_mem : -2 * (n : ℤ) ∈ Sarg)
    (hno_m2 : -(2 * (n : ℤ) - 2) ∉ Sarg) :
    (IsBergman ((Sarg.erase (2 * (n : ℤ) - 1)).erase (-2 * (n : ℤ)) ∪
        {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) ∧
      eval ((Sarg.erase (2 * (n : ℤ) - 1)).erase (-2 * (n : ℤ)) ∪
        {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) =
        ((Nat.lucas (2 * n + 1) + k : ℕ) : ℝ)) ∧
      (∀ i ∈ (Sarg.erase (2 * (n : ℤ) - 1)).erase (-2 * (n : ℤ)),
        -(2 * (n : ℤ) - 3) ≤ i ∧ i ≤ 2 * (n : ℤ) - 3) := by
  set S₀ := (Sarg.erase (2 * (n : ℤ) - 1)).erase (-2 * (n : ℤ))
  have hS₀_bounds : ∀ i ∈ S₀, -(2 * (n : ℤ) - 3) ≤ i ∧ i ≤ 2 * (n : ℤ) - 3 := by
    intro i hi
    have hi_mem : i ∈ Sarg := Finset.erase_subset _ _ (Finset.erase_subset _ _ hi)
    have hi_ne1 : i ≠ -2 * (n : ℤ) := (Finset.mem_erase.mp hi).1
    have hi_ne2 : i ≠ 2 * (n : ℤ) - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi_ne3 : i ≠ 2 * (n : ℤ) - 2 := fun h ↦ by
      have := hk_sup.1 i hi_mem
      rw [h, show 2 * (n : ℤ) - 2 + 1 = 2 * n - 1 by ring] at this
      exact this htop_mem
    have hi_ne4 : i ≠ -2 * (n : ℤ) + 1 := fun h ↦ by
      have := hk_sup.1 (-2 * (n : ℤ)) hbot_mem
      rw [show -2 * (n : ℤ) + 1 = i by omega] at this
      exact this hi_mem
    have hi_ne5 : i ≠ -(2 * (n : ℤ) - 2) := fun h ↦ hno_m2 (h ▸ hi_mem)
    have hb := hbounds i hi_mem
    omega
  have hadj_S₀ : IsBergman S₀ := (hk_sup.1.erase _).erase _
  have hadj_ins : IsBergman ({2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} :
      Finset ℤ) :=
    isNoAdjacent_triple (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hadj_all : IsBergman (S₀ ∪ {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) :=
    hadj_S₀.union hadj_ins fun a ha b hb ↦ by
      have ha' := hS₀_bounds a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> omega
  have hdisj_S₀ : Disjoint S₀ {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} := by
    rw [Finset.disjoint_left]
    intro x hxS₀ hxins
    have hx' := hS₀_bounds x hxS₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxins
    rcases hxins with rfl | rfl | rfl <;> omega
  have hsum_ins : eval ({2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} : Finset ℤ) =
      φ ^ (2 * (n : ℤ) + 1) + φ ^ (-2 * (n : ℤ) + 1) + φ ^ (-2 * (n : ℤ) - 2) := by
    rw [eval_def, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    ring
  have hsum_S₀ : eval S₀ + φ ^ (2 * (n : ℤ) - 1) + φ ^ (-2 * (n : ℤ)) =
      ((Nat.lucas (2 * n - 1) + k : ℕ) : ℝ) := by
    have hmem1 : -2 * (n : ℤ) ∈ Sarg.erase (2 * (n : ℤ) - 1) :=
      Finset.mem_erase.mpr ⟨by omega, hbot_mem⟩
    have h1 := Finset.add_sum_erase (Sarg.erase (2 * (n : ℤ) - 1)) (fun i ↦ φ ^ i) hmem1
    have h2 := Finset.add_sum_erase Sarg (fun i ↦ φ ^ i) htop_mem
    rw [← eval_def, ← eval_def] at h1 h2
    change φ ^ (-2 * (n : ℤ)) + eval S₀ = eval (Sarg.erase (2 * (n : ℤ) - 1)) at h1
    rw [hk_sup.2] at h2
    linarith
  have hsum_all : eval (S₀ ∪ {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) =
      ((Nat.lucas (2 * n + 1) + k : ℕ) : ℝ) := by
    rw [eval_def, Finset.sum_union hdisj_S₀, ← eval_def, ← eval_def, hsum_ins]
    have hL2n : (Nat.lucas (2 * n) : ℝ) = φ ^ (2 * (n : ℤ)) + φ ^ (-2 * (n : ℤ)) :=
      lucas_even_zpow n
    have hφ_pos : φ ^ (2 * (n : ℤ) + 1) - φ ^ (2 * (n : ℤ) - 1) = φ ^ (2 * (n : ℤ)) := by
      have := PaperLib.Real.goldenRatio_zpow_add_two (2 * (n : ℤ) - 1)
      rw [show 2 * (n : ℤ) - 1 + 2 = 2 * (n : ℤ) + 1 by ring,
        show 2 * (n : ℤ) - 1 + 1 = 2 * (n : ℤ) by ring] at this
      linarith
    have hφ_neg : φ ^ (-2 * (n : ℤ) + 1) + φ ^ (-2 * (n : ℤ) - 2) = 2 * φ ^ (-2 * (n : ℤ)) := by
      have h1 := PaperLib.Real.goldenRatio_zpow_add_two (-2 * (n : ℤ) - 2)
      have h2 := PaperLib.Real.goldenRatio_zpow_add_two (-2 * (n : ℤ) - 1)
      rw [show -2 * (n : ℤ) - 2 + 2 = -2 * (n : ℤ) by ring,
        show -2 * (n : ℤ) - 2 + 1 = -2 * (n : ℤ) - 1 by ring] at h1
      rw [show -2 * (n : ℤ) - 1 + 2 = -2 * (n : ℤ) + 1 by ring,
        show -2 * (n : ℤ) - 1 + 1 = -2 * (n : ℤ) by ring] at h2
      linarith
    have hL_nat : Nat.lucas (2 * n + 1) + k = (Nat.lucas (2 * n - 1) + k) + Nat.lucas (2 * n) := by
      have h := (Nat.lucas_add_two (2 * n - 1)).symm
      rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega] at h
      omega
    have hL_real : ((Nat.lucas (2 * n + 1) + k : ℕ) : ℝ) =
        ((Nat.lucas (2 * n - 1) + k : ℕ) : ℝ) + (Nat.lucas (2 * n) : ℝ) := by
      exact_mod_cast hL_nat
    linarith
  exact ⟨⟨hadj_all, hsum_all⟩, hS₀_bounds⟩

private lemma isBergmanSupport_J_helper {n k : ℕ} {Sarg : Finset ℤ} (hn : 2 ≤ n)
    (hk_sup : IsBergman Sarg ∧ eval Sarg = ((Nat.lucas (2 * n - 2) + k : ℕ) : ℝ))
    (hbounds : ∀ i ∈ Sarg, -(2 * (n : ℤ) - 2) ≤ i ∧ i ≤ 2 * (n : ℤ) - 2)
    (hbot_mem : -(2 * (n : ℤ) - 2) ∈ Sarg) :
    (IsBergman (Sarg.erase (-2 * (n : ℤ) + 2) ∪
        {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) ∧
      eval (Sarg.erase (-2 * (n : ℤ) + 2) ∪
        {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) =
        ((Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) + k : ℕ) : ℝ)) ∧
      (∀ i ∈ Sarg.erase (-2 * (n : ℤ) + 2), -(2 * (n : ℤ) - 4) ≤ i ∧ i ≤ 2 * (n : ℤ) - 2) := by
  set S₀ := Sarg.erase (-2 * (n : ℤ) + 2)
  have hS₀_bounds : ∀ i ∈ S₀, -(2 * (n : ℤ) - 4) ≤ i ∧ i ≤ 2 * (n : ℤ) - 2 := by
    intro i hi
    have hi_mem : i ∈ Sarg := Finset.erase_subset _ _ hi
    have hi_ne1 : i ≠ -2 * (n : ℤ) + 2 := (Finset.mem_erase.mp hi).1
    have hi_ne2 : i ≠ -2 * (n : ℤ) + 3 := fun h ↦ by
      have := hk_sup.1 (-(2 * (n : ℤ) - 2)) hbot_mem
      rw [show -(2 * (n : ℤ) - 2) + 1 = i by omega] at this
      exact this hi_mem
    have hb := hbounds i hi_mem
    omega
  have hadj_S₀ : IsBergman S₀ := hk_sup.1.erase _
  have hadj_ins : IsBergman ({2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} :
      Finset ℤ) :=
    isNoAdjacent_triple (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hadj_all : IsBergman (S₀ ∪ {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) :=
    hadj_S₀.union hadj_ins fun a ha b hb ↦ by
      have ha' := hS₀_bounds a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> omega
  have hdisj_S₀ : Disjoint S₀ {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} := by
    rw [Finset.disjoint_left]
    intro x hxS₀ hxins
    have hx' := hS₀_bounds x hxS₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxins
    rcases hxins with rfl | rfl | rfl <;> omega
  have hsum_ins : eval ({2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} : Finset ℤ) =
      φ ^ (2 * (n : ℤ) + 1) + φ ^ (-2 * (n : ℤ) + 1) + φ ^ (-2 * (n : ℤ) - 2) := by
    rw [eval_def, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    ring
  have hsum_S₀ : eval S₀ + φ ^ (-2 * (n : ℤ) + 2) =
      (Nat.lucas (2 * n - 2) : ℝ) + (k : ℝ) := by
    have h1 := Finset.add_sum_erase Sarg (fun i ↦ φ ^ i)
      (by simpa [show -(2 * (n : ℤ) - 2) = -2 * (n : ℤ) + 2 by ring] using hbot_mem)
    rw [← eval_def, ← eval_def] at h1
    change φ ^ (-2 * (n : ℤ) + 2) + eval S₀ = eval Sarg at h1
    rw [hk_sup.2] at h1
    push_cast at h1
    linarith
  have hsum_all : eval (S₀ ∪ {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) =
      ((Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) + k : ℕ) : ℝ) := by
    rw [eval_def, Finset.sum_union hdisj_S₀, ← eval_def, ← eval_def, hsum_ins]
    have hL2n1 : (Nat.lucas (2 * n + 1) : ℝ) =
        φ ^ (2 * (n : ℤ) + 1) - φ ^ (-(2 * (n : ℤ) + 1)) :=
      lucas_odd_zpow n
    have hφ_neg : -φ ^ (-2 * (n : ℤ) + 2) + φ ^ (-2 * (n : ℤ) + 1) +
        φ ^ (-2 * (n : ℤ) - 2) = -φ ^ (-(2 * (n : ℤ) + 1)) := by
      have h1 := PaperLib.Real.goldenRatio_zpow_add_two (-2 * (n : ℤ))
      have h2 := PaperLib.Real.goldenRatio_zpow_add_two (-2 * (n : ℤ) - 2)
      rw [show -2 * (n : ℤ) - 2 + 2 = -2 * (n : ℤ) by ring,
        show -2 * (n : ℤ) - 2 + 1 = -2 * (n : ℤ) - 1 by ring] at h2
      rw [show -(2 * (n : ℤ) + 1) = -2 * (n : ℤ) - 1 by ring]
      linarith
    push_cast
    linarith
  exact ⟨⟨hadj_all, hsum_all⟩, hS₀_bounds⟩

private lemma isBergmanSupport_K_helper {n k : ℕ} {Sarg : Finset ℤ} (hn : 2 ≤ n)
    (hk_sup : IsBergman Sarg ∧ eval Sarg = ((Nat.lucas (2 * n - 1) + k : ℕ) : ℝ))
    (hbounds : ∀ i ∈ Sarg, -(2 * (n : ℤ)) ≤ i ∧ i ≤ 2 * (n : ℤ) - 1)
    (hbot_mem : -2 * (n : ℤ) ∈ Sarg) :
    (IsBergman (Sarg.erase (-2 * (n : ℤ)) ∪ {2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) ∧
      eval (Sarg.erase (-2 * (n : ℤ)) ∪ {2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) =
        ((Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + k : ℕ) : ℝ)) ∧
      (∀ i ∈ Sarg.erase (-2 * (n : ℤ)), -(2 * (n : ℤ) - 2) ≤ i ∧ i ≤ 2 * (n : ℤ) - 1) := by
  set S₀ := Sarg.erase (-2 * (n : ℤ))
  have hS₀_bounds : ∀ i ∈ S₀, -(2 * (n : ℤ) - 2) ≤ i ∧ i ≤ 2 * (n : ℤ) - 1 := by
    intro i hi
    have hi_mem : i ∈ Sarg := Finset.erase_subset _ _ hi
    have hi_ne1 : i ≠ -2 * (n : ℤ) := (Finset.mem_erase.mp hi).1
    have hi_ne2 : i ≠ -2 * (n : ℤ) + 1 := fun h ↦ by
      have := hk_sup.1 (-2 * (n : ℤ)) hbot_mem
      rw [show -2 * (n : ℤ) + 1 = i by omega] at this
      exact this hi_mem
    have hb := hbounds i hi_mem
    omega
  have hadj_S₀ : IsBergman S₀ := hk_sup.1.erase _
  have hadj_ins : IsBergman ({2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} : Finset ℤ) :=
    isNoAdjacent_pair (by omega) (by omega)
  have hadj_all : IsBergman (S₀ ∪ {2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) :=
    hadj_S₀.union hadj_ins fun a ha b hb ↦ by
      have ha' := hS₀_bounds a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> omega
  have hdisj_S₀ : Disjoint S₀ {2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} := by
    rw [Finset.disjoint_left]
    intro x hxS₀ hxins
    have hx' := hS₀_bounds x hxS₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxins
    rcases hxins with rfl | rfl <;> omega
  have hsum_ins : eval ({2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} : Finset ℤ) =
      φ ^ (2 * (n : ℤ) + 1) + φ ^ (-2 * (n : ℤ) - 2) := by
    rw [eval_def, Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  have hsum_S₀ : eval S₀ + φ ^ (-2 * (n : ℤ)) = (Nat.lucas (2 * n - 1) : ℝ) + (k : ℝ) := by
    have h1 := Finset.add_sum_erase Sarg (fun i ↦ φ ^ i) hbot_mem
    rw [← eval_def, ← eval_def] at h1
    change φ ^ (-2 * (n : ℤ)) + eval S₀ = eval Sarg at h1
    rw [hk_sup.2] at h1
    push_cast at h1
    linarith
  have hsum_all : eval (S₀ ∪ {2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2}) =
      ((Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + k : ℕ) : ℝ) := by
    rw [eval_def, Finset.sum_union hdisj_S₀, ← eval_def, ← eval_def, hsum_ins]
    have hL2n1 : (Nat.lucas (2 * n + 1) : ℝ) =
        φ ^ (2 * (n : ℤ) + 1) - φ ^ (-(2 * (n : ℤ) + 1)) :=
      lucas_odd_zpow n
    have hφ_neg : φ ^ (-2 * (n : ℤ) - 2) - φ ^ (-2 * (n : ℤ)) = -φ ^ (-(2 * (n : ℤ) + 1)) := by
      have h := PaperLib.Real.goldenRatio_zpow_add_two (-2 * (n : ℤ) - 2)
      rw [show -2 * (n : ℤ) - 2 + 2 = -2 * (n : ℤ) by ring,
        show -2 * (n : ℤ) - 2 + 1 = -2 * (n : ℤ) - 1 by ring] at h
      rw [show -(2 * (n : ℤ) + 1) = -2 * (n : ℤ) - 1 by ring]
      linarith
    push_cast
    linarith
  exact ⟨⟨hadj_all, hsum_all⟩, hS₀_bounds⟩

private lemma bergmanInvSet_odd_of_sup {N n : ℕ} {S : Finset ℤ}
    (hmem : N ∈ bergmanLambda (2 * n + 1)) (hsup : IsBergman S ∧ eval S = (N : ℝ))
    (htop : 2 * (n : ℤ) + 1 ∈ S) (hbot : -(2 * (n : ℤ) + 2) ∈ S)
    (hb : ∀ i ∈ S, -(2 * (n : ℤ) + 2) ≤ i ∧ i ≤ 2 * (n : ℤ) + 1)
    (hno : 1 ≤ n → -(2 * (n : ℤ)) ∉ S) : BergmanInvSet N S := by
  have huniq := bergman_disjoint_even_odd_mem (N := N)
  refine bergmanInvSet_of_bounds hsup ?_ ?_
  · intro n' hn' hmem''
    exact False.elim (huniq.2.2 n' n hn' hmem'' hmem)
  · intro n' hmem''
    have hneq : n' = n := huniq.2.1 n' n hmem'' hmem
    subst hneq
    exact ⟨⟨2 * (n' : ℤ) + 1, htop⟩, hb, htop, hbot, hno⟩

private lemma exists_bergmanInvSet_odd {N n : ℕ} (hn2 : 2 ≤ n)
    (hmem : N ∈ bergmanLambda (2 * n + 1))
    (ih : ∀ m < N, ∃ S : Finset ℤ, BergmanInvSet m S) :
    ∃ S : Finset ℤ, BergmanInvSet N S := by
  have hmem' := hmem
  rw [bergmanLambda_odd, Set.mem_Icc] at hmem'
  have hsub1 : Nat.lucas (2 * n - 2) + Nat.lucas (2 * n - 1) = Nat.lucas (2 * n) := by
    have h := (Nat.lucas_add_two (2 * n - 2)).symm
    rwa [show 2 * n - 2 + 1 = 2 * n - 1 by omega,
      show 2 * n - 2 + 2 = 2 * n by omega] at h
  have hsub2 : Nat.lucas (2 * n - 1) + Nat.lucas (2 * n) = Nat.lucas (2 * n + 1) := by
    have h := (Nat.lucas_add_two (2 * n - 1)).symm
    rwa [show 2 * n - 1 + 1 = 2 * n by omega,
      show 2 * n - 1 + 2 = 2 * n + 1 by omega] at h
  have hsub3 : Nat.lucas (2 * n) + Nat.lucas (2 * n + 1) = Nat.lucas (2 * n + 2) :=
    (Nat.lucas_add_two (2 * n)).symm
  let k := N - Nat.lucas (2 * n + 1)
  have hk1 : 1 ≤ k := by omega
  have hk_top : k ≤ Nat.lucas (2 * n) - 1 := by omega
  by_cases hkI : k < Nat.lucas (2 * n - 2)
  · obtain ⟨Sarg, hSarg⟩ := ih (Nat.lucas (2 * n - 1) + k) (by omega)
    obtain ⟨hbounds, htop_mem, hbot_mem, hno_m2⟩ := inv_of_odd_prev hn2 hk1 hkI hSarg
    obtain ⟨hsup, hS₀⟩ :=
      isBergmanSupport_I_helper hn2 hSarg.1 hbounds htop_mem hbot_mem hno_m2
    rw [show Nat.lucas (2 * n + 1) + k = N by omega] at hsup
    refine ⟨_, bergmanInvSet_odd_of_sup hmem hsup (by simp)
      (by simp [show -(2 * (n : ℤ) + 2) = -2 * (n : ℤ) - 2 by ring]) ?_ ?_⟩
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hiS₀ | rfl | rfl | rfl
      · have := hS₀ i hiS₀; omega
      · omega
      · omega
      · omega
    · intro _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by have := hS₀ _ h; omega, by omega, by omega, by omega⟩
  · by_cases hkJ : k ≤ Nat.lucas (2 * n - 1)
    · let k' := k - Nat.lucas (2 * n - 2)
      have hsub0 : Nat.lucas (2 * n - 3) + Nat.lucas (2 * n - 2) = Nat.lucas (2 * n - 1) := by
        have h := (Nat.lucas_add_two (2 * n - 3)).symm
        rwa [show 2 * n - 3 + 1 = 2 * n - 2 by omega,
          show 2 * n - 3 + 2 = 2 * n - 1 by omega] at h
      obtain ⟨Sarg, hSarg⟩ := ih (Nat.lucas (2 * n - 2) + k') (by omega)
      obtain ⟨hbounds, hbot_mem⟩ := inv_of_even_prev hn2 (by omega) hSarg
      obtain ⟨hsup, hS₀⟩ := isBergmanSupport_J_helper hn2 hSarg.1 hbounds hbot_mem
      rw [show Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) + k' = N by omega] at hsup
      refine ⟨_, bergmanInvSet_odd_of_sup hmem hsup (by simp)
        (by simp [show -(2 * (n : ℤ) + 2) = -2 * (n : ℤ) - 2 by ring]) ?_ ?_⟩
      · intro i hi
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hiS₀ | rfl | rfl | rfl
        · have := hS₀ i hiS₀; omega
        · omega
        · omega
        · omega
      · intro _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := hS₀ _ h; omega, by omega, by omega, by omega⟩
    · let k' := k - Nat.lucas (2 * n - 1)
      obtain ⟨Sarg, hSarg⟩ := ih (Nat.lucas (2 * n - 1) + k') (by omega)
      obtain ⟨hbounds, _, hbot_mem, _⟩ := inv_of_odd_prev hn2 (by omega) (by omega) hSarg
      obtain ⟨hsup, hS₀⟩ := isBergmanSupport_K_helper hn2 hSarg.1 hbounds hbot_mem
      rw [show Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + k' = N by omega] at hsup
      refine ⟨_, bergmanInvSet_odd_of_sup hmem hsup (by simp)
        (by simp [show -(2 * (n : ℤ) + 2) = -2 * (n : ℤ) - 2 by ring]) ?_ ?_⟩
      · intro i hi
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hiS₀ | rfl | rfl
        · have := hS₀ i hiS₀; omega
        · omega
        · omega
      · intro _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := hS₀ _ h; omega, by omega, by omega⟩

private lemma exists_bergmanInvSet : ∀ N : ℕ, ∃ S : Finset ℤ, BergmanInvSet N S := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hs := eval_base_values
    by_cases hN2 : N ≤ 2
    · interval_cases N
      · refine ⟨∅, ⟨isBergman_empty, hs.1⟩, fun n hn hmem ↦ ?_, fun n hmem ↦ ?_⟩
        · rw [bergmanLambda_even hn, Set.mem_Icc] at hmem
          have := Nat.one_le_lucas (2 * n); omega
        · rw [bergmanLambda_odd, Set.mem_Icc] at hmem
          have := Nat.one_le_lucas (2 * n + 1); omega
      · refine ⟨{0}, ⟨isBergman_singleton 0, hs.2.1⟩, fun n hn hmem ↦ ?_, fun n hmem ↦ ?_⟩
        · rw [bergmanLambda_even hn, Set.mem_Icc] at hmem
          have := lucas_mono_of_one_le (by omega) (show 2 ≤ 2 * n by omega)
          rw [Nat.lucas_two] at this; omega
        · rw [bergmanLambda_odd, Set.mem_Icc] at hmem
          have := Nat.one_le_lucas (2 * n + 1); omega
      · have hmem2 : 2 ∈ bergmanLambda (2 * 0 + 1) := by
          rw [bergmanLambda_odd, Set.mem_Icc, Nat.lucas_one, Nat.lucas_two]; decide
        refine ⟨{1, -2}, bergmanInvSet_odd_of_sup hmem2
          ⟨isNoAdjacent_pair (by decide) (by decide), hs.2.2.1⟩
          (by decide) (by decide) ?_ (fun h ↦ by omega)⟩
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> omega
    · by_cases hN56 : N = 5 ∨ N = 6
      · rcases hN56 with rfl | rfl
        · have hmem5 : 5 ∈ bergmanLambda (2 * 1 + 1) := by
            rw [bergmanLambda_odd, Set.mem_Icc, lucas_three, lucas_four]; decide
          refine ⟨{3, -1, -4}, bergmanInvSet_odd_of_sup hmem5
            ⟨isNoAdjacent_triple (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hs.2.2.2.2.2.1⟩
            (by decide) (by decide) ?_ (fun _ ↦ by decide)⟩
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> omega
        · have hmem6 : 6 ∈ bergmanLambda (2 * 1 + 1) := by
            rw [bergmanLambda_odd, Set.mem_Icc, lucas_three, lucas_four]; decide
          refine ⟨{3, 1, -4}, bergmanInvSet_odd_of_sup hmem6
            ⟨isNoAdjacent_triple (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hs.2.2.2.2.2.2⟩
            (by decide) (by decide) ?_ (fun _ ↦ by decide)⟩
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> omega
      · have huniq := bergman_disjoint_even_odd_mem (N := N)
        rcases bergmanLambda_partition N (by omega) with ⟨n, hn1, hmem⟩ | ⟨n, hmem⟩
        · have hmem' := hmem
          rw [bergmanLambda_even hn1, Set.mem_Icc] at hmem'
          have hstep := (Nat.lucas_add_two (2 * n - 1)).symm
          rw [show 2 * n - 1 + 1 = 2 * n by omega,
            show 2 * n - 1 + 2 = 2 * n + 1 by omega] at hstep
          by_cases hEq : N = Nat.lucas (2 * n)
          · have hadj : IsBergman ({2 * (n : ℤ), -2 * (n : ℤ)} : Finset ℤ) :=
              isNoAdjacent_pair (by omega) (by omega)
            have hne_pair : (2 * (n : ℤ)) ≠ -2 * (n : ℤ) := by omega
            have hsum : eval ({2 * (n : ℤ), -2 * (n : ℤ)} : Finset ℤ) = (N : ℝ) := by
              rw [hEq, eval_def, Finset.sum_insert (Finset.notMem_singleton.mpr hne_pair),
                Finset.sum_singleton, lucas_even_zpow]
            refine ⟨{2 * (n : ℤ), -2 * (n : ℤ)}, bergmanInvSet_of_bounds ⟨hadj, hsum⟩ ?_ ?_⟩
            · intro n' hn' hmem''
              have hneq : n' = n := huniq.1 n' n hn' hn1 hmem'' hmem
              subst hneq
              refine ⟨⟨2 * (n' : ℤ), by simp⟩, ?_, by simp, by simp⟩
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> omega
            · intro n' hmem''
              exact False.elim (huniq.2.2 n n' hn1 hmem hmem'')
          · let k := N - Nat.lucas (2 * n)
            have hk1 : 1 ≤ k := by omega
            have hk_le : k ≤ Nat.lucas (2 * n - 1) := by omega
            have hk_lt : k < N := by have := Nat.lucas_pos (2 * n); omega
            obtain ⟨Sk, hSk⟩ := ih k hk_lt
            have hb := bounds_of_le_lucas_odd hk1 hn1 hk_le hSk
            have hsup := isBergmanSupport_lucasEven_add_helper hn1 hSk.1 hb
            have hNeq : Nat.lucas (2 * n) + k = N := by omega
            rw [hNeq] at hsup
            refine ⟨insert (2 * (n : ℤ)) (insert (-2 * (n : ℤ)) Sk),
              bergmanInvSet_of_bounds hsup ?_ ?_⟩
            · intro n' hn' hmem''
              have hneq : n' = n := huniq.1 n' n hn' hn1 hmem'' hmem
              subst hneq
              refine ⟨⟨2 * (n' : ℤ), by simp⟩, ?_, by simp, by simp⟩
              intro i hi; simp only [Finset.mem_insert] at hi
              rcases hi with rfl | rfl | hi'
              · omega
              · omega
              · have := hb i hi'; omega
            · intro n' hmem''
              exact False.elim (huniq.2.2 n n' hn1 hmem hmem'')
        · have hn2 : 2 ≤ n := by
            by_contra hlt
            have hn1 : n ≤ 1 := by omega
            interval_cases n
            · rw [bergmanLambda_odd, Set.mem_Icc, Nat.lucas_one, Nat.lucas_two] at hmem; omega
            · rw [bergmanLambda_odd, Set.mem_Icc, lucas_three, lucas_four] at hmem; omega
          exact exists_bergmanInvSet_odd hn2 hmem ih

private lemma bergmanInvSet_bergmanRep (N : ℕ) :
    BergmanInvSet N (PaperLib.Nat.bergmanRep N) := by
  obtain ⟨S, hS⟩ := exists_bergmanInvSet N
  rwa [← PaperLib.Nat.bergmanRep_eq_iff.mpr hS.1] at hS

/-- The binary $i$-th digit $d_i(N) \in \{0, 1\}$ of `PaperLib.Nat.bergmanRep N`. -/
noncomputable def bergmanDigit (N : ℕ) (i : ℤ) : ℕ :=
  if i ∈ PaperLib.Nat.bergmanRep N then 1 else 0

/-- Definitional unfolding of `PaperLib.BasePhi.bergmanDigit`. -/
theorem bergmanDigit_def (N : ℕ) (i : ℤ) :
    bergmanDigit N i = if i ∈ PaperLib.Nat.bergmanRep N then 1 else 0 := by
  rfl

@[simp, grind =]
theorem bergmanDigit_eq_one_iff {N : ℕ} {i : ℤ} :
    bergmanDigit N i = 1 ↔ i ∈ PaperLib.Nat.bergmanRep N := by
  rw [bergmanDigit_def]
  split_ifs <;> simp_all

@[simp, grind =]
theorem bergmanDigit_eq_zero_iff {N : ℕ} {i : ℤ} :
    bergmanDigit N i = 0 ↔ i ∉ PaperLib.Nat.bergmanRep N := by
  rw [bergmanDigit_def]
  split_ifs <;> simp_all

private lemma bergmanLeft_eq_of_bounds {N : ℕ} {M : ℤ}
    (hne : (PaperLib.Nat.bergmanRep N).Nonempty)
    (hb : ∀ i ∈ PaperLib.Nat.bergmanRep N, i ≤ M) (hm : M ∈ PaperLib.Nat.bergmanRep N) :
    PaperLib.Nat.bergmanLeft N = M := by
  simp only [PaperLib.Nat.bergmanLeft_def, hne, ↓reduceDIte]
  exact le_antisymm (Finset.max'_le (PaperLib.Nat.bergmanRep N) hne M hb)
    (Finset.le_max' (PaperLib.Nat.bergmanRep N) M hm)

private lemma bergmanRight_eq_of_bounds {N : ℕ} {m : ℤ}
    (hne : (PaperLib.Nat.bergmanRep N).Nonempty)
    (hb : ∀ i ∈ PaperLib.Nat.bergmanRep N, m ≤ i) (hm : m ∈ PaperLib.Nat.bergmanRep N) :
    PaperLib.Nat.bergmanRight N = m := by
  simp only [PaperLib.Nat.bergmanRight_def, hne, ↓reduceDIte]
  exact le_antisymm (Finset.min'_le (PaperLib.Nat.bergmanRep N) m hm)
    (Finset.le_min' (PaperLib.Nat.bergmanRep N) hne m hb)

/-- Closed form $\beta(L_{2n}) = \{2n, -2n\}$ for all $n \ge 1$. -/
theorem bergmanRep_lucasEven {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.Nat.bergmanRep (Nat.lucas (2 * n)) = {2 * (n : ℤ), -2 * (n : ℤ)} := by
  refine PaperLib.Nat.bergmanRep_eq_iff.mpr ⟨isNoAdjacent_pair (by omega) (by omega), ?_⟩
  have hne : (2 * (n : ℤ)) ≠ -2 * (n : ℤ) := by omega
  rw [eval_def, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
    ← PaperLib.Real.goldenRatio_even_pow_add_zpow_neg n]
  norm_cast

/-- Closed form $\beta(L_{2n} + 1) = \{2n, 0, -2n\}$ for all $n \ge 1$. -/
theorem bergmanRep_lucasEven_add_one {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.Nat.bergmanRep (Nat.lucas (2 * n) + 1) = {2 * (n : ℤ), 0, -2 * (n : ℤ)} := by
  refine PaperLib.Nat.bergmanRep_eq_iff.mpr
    ⟨isNoAdjacent_triple (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  have h1 : (2 * (n : ℤ)) ∉ ({0, -2 * (n : ℤ)} : Finset ℤ) := by simp; omega
  have h2 : (0 : ℤ) ∉ ({-2 * (n : ℤ)} : Finset ℤ) := by simp; omega
  rw [eval_def, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, zpow_zero]
  have hL := lucas_even_zpow n
  push_cast
  linarith

/-- Closed form $\beta(L_{2n + 1}) = \{2j : -n \le j \le n\}$ for all $n \in \mathbb{N}$. -/
theorem bergmanRep_lucasOdd (n : ℕ) :
    PaperLib.Nat.bergmanRep (Nat.lucas (2 * n + 1)) =
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (fun j ↦ 2 * j) := by
  refine PaperLib.Nat.bergmanRep_eq_iff.mpr ⟨?_, ?_⟩
  · intro i hi hi1
    simp only [Finset.mem_image, Finset.mem_Icc] at hi hi1
    rcases hi with ⟨j, _, rfl⟩
    rcases hi1 with ⟨k, _, hk⟩
    omega
  · induction n with
    | zero =>
      simp [eval_def]
    | succ n ih =>
      have hIcc : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert (-((n + 1 : ℕ) : ℤ))
            (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hinj : Function.Injective (fun j : ℤ ↦ 2 * j) := fun a b h ↦ by dsimp at h; omega
      have hn_not : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hneg_not : -((n + 1 : ℕ) : ℤ) ∉
          insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h_ins_not1 : 2 * (-((n + 1 : ℕ) : ℤ)) ∉
          (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))).image (fun j ↦ 2 * j) :=
        fun h ↦ hneg_not (hinj.mem_finset_image.mp h)
      have h_ins_not2 : 2 * ((n + 1 : ℕ) : ℤ) ∉
          (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (fun j ↦ 2 * j) :=
        fun h ↦ hn_not (hinj.mem_finset_image.mp h)
      rw [hIcc, Finset.image_insert, eval_def, Finset.sum_insert h_ins_not1,
        Finset.image_insert, Finset.sum_insert h_ins_not2, ← eval_def, ih]
      have hstep : Nat.lucas (2 * (n + 1) + 1) =
          Nat.lucas (2 * n + 1) + Nat.lucas (2 * (n + 1)) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
          show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.lucas_add_two]
      rw [hstep]
      have hL := lucas_even_zpow (n + 1)
      push_cast at hL ⊢
      rw [hL, show 2 * -((n : ℤ) + 1) = -2 * ((n : ℤ) + 1) by ring]
      ring

/-- Closed form
$\beta(L_{2n + 1} + 1) = \{2n + 1, -(2n + 2)\} \cup \{-(2j + 1) : 0 \le j < n\}$ for all
$n \ge 1$. -/
theorem bergmanRep_lucasOdd_add_one {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.Nat.bergmanRep (Nat.lucas (2 * n + 1) + 1) =
      insert (2 * (n : ℤ) + 1)
        (insert (-(2 * (n : ℤ) + 2))
          ((Finset.range n).image (fun j : ℕ ↦ -(2 * (j : ℤ) + 1)))) := by
  refine PaperLib.Nat.bergmanRep_eq_iff.mpr ⟨?_, ?_⟩
  · intro i hi hi1
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hi hi1
    rcases hi with rfl | rfl | ⟨j, _, rfl⟩ <;>
      rcases hi1 with h | h | ⟨k, _, hk'⟩ <;> omega
  · have h_tele : ∑ j ∈ Finset.range n, φ ^ (-(2 * (j : ℤ) + 1)) =
        1 - φ ^ (-2 * (n : ℤ)) := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep := PaperLib.Real.goldenRatio_zpow_add_two (-2 * ((n : ℤ) + 1))
        rw [show -2 * ((n : ℤ) + 1) + 2 = -2 * (n : ℤ) by ring,
          show -2 * ((n : ℤ) + 1) + 1 = -(2 * (n : ℤ) + 1) by ring] at hstep
        push_cast
        linarith
    have hdisj1 : 2 * (n : ℤ) + 1 ∉
        insert (-(2 * (n : ℤ) + 2))
          ((Finset.range n).image (fun j : ℕ ↦ -(2 * (j : ℤ) + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_image]
      rintro (h | ⟨j, _, h⟩) <;> omega
    have hdisj2 : -(2 * (n : ℤ) + 2) ∉
        (Finset.range n).image (fun j : ℕ ↦ -(2 * (j : ℤ) + 1)) := by
      simp only [Finset.mem_image, Finset.mem_range]
      rintro ⟨j, _, h⟩; omega
    have hsum_img : ∑ x ∈ (Finset.range n).image (fun j : ℕ ↦ -(2 * (j : ℤ) + 1)), φ ^ x =
        ∑ j ∈ Finset.range n, φ ^ (-(2 * (j : ℤ) + 1)) :=
      Finset.sum_image fun a _ b _ h ↦ by omega
    rw [eval_def, Finset.sum_insert hdisj1, Finset.sum_insert hdisj2, hsum_img, h_tele]
    have hL := lucas_odd_zpow n
    have hstep := PaperLib.Real.goldenRatio_zpow_add_two (-(2 * (n : ℤ) + 2))
    rw [show -(2 * (n : ℤ) + 2) + 2 = -2 * (n : ℤ) by ring,
      show -(2 * (n : ℤ) + 2) + 1 = -(2 * (n : ℤ) + 1) by ring] at hstep
    push_cast
    linarith

/-- Characterization of Bergman left/right endpoints on even Lucas intervals $\Lambda_{2n}$
($n \ge 1$). -/
theorem bergmanLeft_eq_even_iff {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    (PaperLib.Nat.bergmanLeft N = 2 * (n : ℤ) ∧
      PaperLib.Nat.bergmanRight N = -(2 * (n : ℤ))) ↔
      N ∈ bergmanLambda (2 * n) := by
  have hinv := bergmanInvSet_bergmanRep N
  constructor
  · rintro ⟨hL, _⟩
    rcases eq_or_ne N 1 with rfl | hN_ne1
    · simp only [PaperLib.Nat.bergmanLeft_one] at hL; omega
    · rcases bergmanLambda_partition N (by omega) with ⟨k, hk1, hmem⟩ | ⟨k, hmem⟩
      · have hk := hinv.2.1 k hk1 hmem
        have hL_eq : PaperLib.Nat.bergmanLeft N = 2 * (k : ℤ) :=
          bergmanLeft_eq_of_bounds hk.1 (fun i hi ↦ (hk.2.1 i hi).2) hk.2.2.1
        have hkn : k = n := by omega
        rwa [← hkn]
      · have hk := hinv.2.2 k hmem
        have hL_eq : PaperLib.Nat.bergmanLeft N = 2 * (k : ℤ) + 1 :=
          bergmanLeft_eq_of_bounds hk.1 (fun i hi ↦ (hk.2.1 i hi).2) hk.2.2.1
        omega
  · intro hmem
    have hk := hinv.2.1 n hn hmem
    exact ⟨bergmanLeft_eq_of_bounds hk.1 (fun i hi ↦ (hk.2.1 i hi).2) hk.2.2.1,
      bergmanRight_eq_of_bounds hk.1 (fun i hi ↦ (hk.2.1 i hi).1) hk.2.2.2⟩

/-- Characterization of Bergman left/right endpoints on odd Lucas intervals $\Lambda_{2n + 1}$
($n \ge 0$). -/
theorem bergmanLeft_eq_odd_iff {N n : ℕ} (hN : 1 ≤ N) :
    (PaperLib.Nat.bergmanLeft N = 2 * (n : ℤ) + 1 ∧
      PaperLib.Nat.bergmanRight N = -(2 * (n : ℤ) + 2)) ↔
      N ∈ bergmanLambda (2 * n + 1) := by
  have hinv := bergmanInvSet_bergmanRep N
  constructor
  · rintro ⟨hL, _⟩
    rcases eq_or_ne N 1 with rfl | hN_ne1
    · simp only [PaperLib.Nat.bergmanLeft_one] at hL; omega
    · rcases bergmanLambda_partition N (by omega) with ⟨k, hk1, hmem⟩ | ⟨k, hmem⟩
      · have hk := hinv.2.1 k hk1 hmem
        have hL_eq : PaperLib.Nat.bergmanLeft N = 2 * (k : ℤ) :=
          bergmanLeft_eq_of_bounds hk.1 (fun i hi ↦ (hk.2.1 i hi).2) hk.2.2.1
        omega
      · have hk := hinv.2.2 k hmem
        have hL_eq : PaperLib.Nat.bergmanLeft N = 2 * (k : ℤ) + 1 :=
          bergmanLeft_eq_of_bounds hk.1 (fun i hi ↦ (hk.2.1 i hi).2) hk.2.2.1
        have hkn : k = n := by omega
        rwa [← hkn]
  · intro hmem
    have hk := hinv.2.2 n hmem
    exact ⟨bergmanLeft_eq_of_bounds hk.1 (fun i hi ↦ (hk.2.1 i hi).2) hk.2.2.1,
      bergmanRight_eq_of_bounds hk.1 (fun i hi ↦ (hk.2.1 i hi).1) hk.2.2.2.1⟩

/-- For $N \in \Lambda_{2n + 1}$ with $n \ge 1$, the digit at exponent $-2n$ vanishes
($-2n \notin \beta(N)$). -/
theorem bergmanRep_notMem_neg_two_mul_of_mem_odd {N n : ℕ}
    (hmem : N ∈ bergmanLambda (2 * n + 1)) (hn : 1 ≤ n) :
    -(2 * (n : ℤ)) ∉ PaperLib.Nat.bergmanRep N :=
  ((bergmanInvSet_bergmanRep N).2.2 n hmem).2.2.2.2 hn

/-- Bounds on exponents of `PaperLib.Nat.bergmanRep k` for `1 ≤ k ≤ L_{2n - 1}` when `1 ≤ n`. -/
theorem bergmanRep_bounds_of_le_lucas_odd {k n : ℕ} (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (hk_le : k ≤ Nat.lucas (2 * n - 1)) :
    ∀ i ∈ PaperLib.Nat.bergmanRep k, -(2 * (n : ℤ) - 2) ≤ i ∧ i ≤ 2 * (n : ℤ) - 2 :=
  bounds_of_le_lucas_odd hk1 hn1 hk_le (bergmanInvSet_bergmanRep k)

/-- **Recursive Structure Theorem for Bergman, Part I:** for all $n \ge 1$ and
$1 \le k \le L_{2n - 1}$, $\beta(L_{2n} + k) = \{2n, -2n\} \cup \beta(k)$. -/
theorem bergmanRep_lucasEven_add {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk_le : k ≤ Nat.lucas (2 * n - 1)) :
    PaperLib.Nat.bergmanRep (Nat.lucas (2 * n) + k) =
      insert (2 * (n : ℤ)) (insert (-2 * (n : ℤ)) (PaperLib.Nat.bergmanRep k)) := by
  exact PaperLib.Nat.bergmanRep_eq_iff.mpr
    (isBergmanSupport_lucasEven_add_helper hn (bergmanInvSet_bergmanRep k).1
      (bergmanRep_bounds_of_le_lucas_odd hk1 hn hk_le))

/-- **Recursive Structure Theorem for Bergman, Part II ($I_n^B$):** for $n \ge 2$ and
$1 \le k \le L_{2n - 2} - 1$, $\beta(L_{2n + 1} + k) =
(\beta(L_{2n - 1} + k) \setminus \{2n - 1, -2n\}) \cup \{2n + 1, -2n + 1, -2n - 2\}$. -/
theorem bergmanRep_I {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk_lt : k < Nat.lucas (2 * n - 2)) :
    PaperLib.Nat.bergmanRep (Nat.lucas (2 * n + 1) + k) =
      ((PaperLib.Nat.bergmanRep (Nat.lucas (2 * n - 1) + k)).erase
        (2 * (n : ℤ) - 1)).erase (-2 * (n : ℤ)) ∪
        {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} := by
  obtain ⟨hbounds, htop_mem, hbot_mem, hno_m2⟩ :=
    inv_of_odd_prev hn hk1 hk_lt (bergmanInvSet_bergmanRep _)
  exact PaperLib.Nat.bergmanRep_eq_iff.mpr
    (isBergmanSupport_I_helper hn (bergmanInvSet_bergmanRep _).1 hbounds htop_mem hbot_mem
      hno_m2).1

/-- **Recursive Structure Theorem for Bergman, Part II ($J_n^B$):** for $n \ge 2$ and
$0 \le k \le L_{2n - 3}$, $\beta(L_{2n + 1} + L_{2n - 2} + k) =
(\beta(L_{2n - 2} + k) \setminus \{-2n + 2\}) \cup \{2n + 1, -2n + 1, -2n - 2\}$. -/
theorem bergmanRep_J {n k : ℕ} (hn : 2 ≤ n) (hk_le : k ≤ Nat.lucas (2 * n - 3)) :
    PaperLib.Nat.bergmanRep (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) + k) =
      (PaperLib.Nat.bergmanRep (Nat.lucas (2 * n - 2) + k)).erase (-2 * (n : ℤ) + 2) ∪
        {2 * (n : ℤ) + 1, -2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} := by
  obtain ⟨hbounds, hbot_mem⟩ := inv_of_even_prev hn hk_le (bergmanInvSet_bergmanRep _)
  exact PaperLib.Nat.bergmanRep_eq_iff.mpr
    (isBergmanSupport_J_helper hn (bergmanInvSet_bergmanRep _).1 hbounds hbot_mem).1

/-- **Recursive Structure Theorem for Bergman, Part II ($K_n^B$):** for $n \ge 2$ and
$1 \le k \le L_{2n - 2} - 1$, $\beta(L_{2n + 1} + L_{2n - 1} + k) =
(\beta(L_{2n - 1} + k) \setminus \{-2n\}) \cup \{2n + 1, -2n - 2\}$. -/
theorem bergmanRep_K {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk_lt : k < Nat.lucas (2 * n - 2)) :
    PaperLib.Nat.bergmanRep (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + k) =
      (PaperLib.Nat.bergmanRep (Nat.lucas (2 * n - 1) + k)).erase (-2 * (n : ℤ)) ∪
        {2 * (n : ℤ) + 1, -2 * (n : ℤ) - 2} := by
  obtain ⟨hbounds, _, hbot_mem, _⟩ :=
    inv_of_odd_prev hn hk1 hk_lt (bergmanInvSet_bergmanRep _)
  exact PaperLib.Nat.bergmanRep_eq_iff.mpr
    (isBergmanSupport_K_helper hn (bergmanInvSet_bergmanRep _).1 hbounds hbot_mem).1

end PaperLib.BasePhi
