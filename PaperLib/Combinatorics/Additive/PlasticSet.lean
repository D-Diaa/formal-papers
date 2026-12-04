module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

import CslibFrontier.Tactic.LinarithCast
import PaperLib.Combinatorics.Additive.ProgressionFree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Invariant Linear Equations, Permutation Equations, and Plastic Sets

This module develops invariant homogeneous integer linear equations (`Finset.IsInvariantEq`,
`Finset.IsLinearEqFree`), cyclic permutation equations (`Finset.permEqCoeff`), translation
averaging for common solution-free sets (`Finset.exists_common_linearEqFree_Ico`,
`Finset.exists_common_linearEqFree_Icc`, `Finset.exists_common_linearEqFree_exp`), Behrend sphere
constructions for `L(1, 2, ..., r)` (`Finset.exists_behrend_canonical_permEqFree`), base-`M` digit
lifting (`Finset.baseLift`, `Finset.isLinearEqFree_baseLift`), and dense solution-free sets for
`(α, β)`-plastic permutation equations (`Finset.IsPlasticFamily`, `Finset.IsPlasticSetFamily`,
`Finset.exists_plastic_permEqFree`, `Finset.exists_plastic_permEqFree_id`).

## Main declarations

* `Finset.IsInvariantEq`, `Finset.IsLinearEqFree`, `Finset.isLinearEqFree_translate`,
  `Finset.isLinearEqFree_comp_equiv`, `Finset.IsLinearEqFree.mono`.
* `Finset.permEqCoeff`, `Finset.sum_permEqCoeff`, `Finset.isInvariantEq_permEqCoeff`,
  `Finset.sum_permEqCoeff_mul_eq_sum_mul_sub`, `Finset.permEqCoeff_add_const`,
  `Finset.sum_permEqCoeff_update_add`.
* `Finset.exists_common_linearEqFree_Ico`, `Finset.exists_common_linearEqFree_Icc`,
  `Finset.exists_common_linearEqFree_exp`.
* `Finset.exists_behrend_canonical_permEqFree`, `Finset.baseLift`, `Finset.isLinearEqFree_baseLift`.
* `Finset.IsPlasticFamily`, `Finset.IsPlasticSetFamily`, `Finset.exists_plastic_permEqFree`,
  `Finset.exists_plastic_permEqFree_id`.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators

namespace Finset

/-! ### Invariant linear equations and solution-free sets -/

section InvariantEquations

/-- A homogeneous integer linear equation `∑ i : Fin r, a i * x i = 0` is *invariant* if
`2 ≤ r`, every coefficient `a i` is nonzero, and the coefficients sum to `0`. -/
def IsInvariantEq {r : ℕ} (a : Fin r → ℤ) : Prop :=
  2 ≤ r ∧ (∀ i : Fin r, a i ≠ 0) ∧ ∑ i : Fin r, a i = 0

theorem isInvariantEq_def {r : ℕ} (a : Fin r → ℤ) :
    IsInvariantEq a ↔ 2 ≤ r ∧ (∀ i : Fin r, a i ≠ 0) ∧ ∑ i : Fin r, a i = 0 := Iff.rfl

@[simp, grind =]
theorem isInvariantEq_iff {r : ℕ} {a : Fin r → ℤ} :
    IsInvariantEq a ↔ 2 ≤ r ∧ (∀ i : Fin r, a i ≠ 0) ∧ ∑ i : Fin r, a i = 0 := Iff.rfl

/-- A finite integer set `A : Finset ℤ` is *solution-free* for `a : Fin r → ℤ` if every solution
`x : Fin r → ℤ` to `∑ i, a i * x i = 0` with coordinates in `A` is constant (`∀ i j, x i = x j`). -/
def IsLinearEqFree {r : ℕ} (a : Fin r → ℤ) (A : Finset ℤ) : Prop :=
  ∀ x : Fin r → ℤ, (∀ i, x i ∈ A) → ∑ i : Fin r, a i * x i = 0 → ∀ i j : Fin r, x i = x j

theorem isLinearEqFree_def {r : ℕ} (a : Fin r → ℤ) (A : Finset ℤ) :
    IsLinearEqFree a A ↔
      ∀ x : Fin r → ℤ, (∀ i, x i ∈ A) → ∑ i : Fin r, a i * x i = 0 → ∀ i j : Fin r, x i = x j :=
  Iff.rfl

@[grind =]
theorem isLinearEqFree_iff {r : ℕ} {a : Fin r → ℤ} {A : Finset ℤ} :
    IsLinearEqFree a A ↔
      ∀ x : Fin r → ℤ, (∀ i, x i ∈ A) → ∑ i : Fin r, a i * x i = 0 → ∀ i j : Fin r, x i = x j :=
  Iff.rfl

/-- Every subset of an `a`-free set is `a`-free. -/
theorem IsLinearEqFree.mono {r : ℕ} {a : Fin r → ℤ} {A B : Finset ℤ}
    (hBA : B ⊆ A) (hA : IsLinearEqFree a A) : IsLinearEqFree a B :=
  fun x hx hsum ↦ hA x (fun i ↦ hBA (hx i)) hsum

@[simp]
theorem isLinearEqFree_empty {r : ℕ} (a : Fin r → ℤ) : IsLinearEqFree a ∅ :=
  fun _ hx _ i _ ↦ absurd (hx i) (notMem_empty _)

@[simp]
theorem isLinearEqFree_singleton {r : ℕ} (a : Fin r → ℤ) (c : ℤ) : IsLinearEqFree a {c} :=
  fun _ hx _ i j ↦ (mem_singleton.mp (hx i)).trans (mem_singleton.mp (hx j)).symm

/-- Simultaneous translation of variables leaves `∑ i, a i * x i` unchanged whenever
`∑ i, a i = 0`. -/
theorem sum_mul_add_eq_of_sum_eq_zero {r : ℕ} {a : Fin r → ℤ}
    (hsum : ∑ i : Fin r, a i = 0) (x : Fin r → ℤ) (d : ℤ) :
    ∑ i : Fin r, a i * (x i + d) = ∑ i : Fin r, a i * x i := by
  simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, add_zero]

/-- Translation invariance of solution-free sets for equations with zero coefficient sum. -/
theorem isLinearEqFree_translate {r : ℕ} {a : Fin r → ℤ}
    (hsum : ∑ i : Fin r, a i = 0) (A : Finset ℤ) (d : ℤ) :
    IsLinearEqFree a (A.image (· + d)) ↔ IsLinearEqFree a A := by
  refine ⟨fun hAd x hx hsol i j ↦ add_right_cancel (hAd (fun k ↦ x k + d)
    (fun k ↦ mem_image_of_mem _ (hx k))
    (by rw [sum_mul_add_eq_of_sum_eq_zero hsum x d, hsol]) i j), fun hA y hy hsol i j ↦ ?_⟩
  have hx : ∀ k : Fin r, y k - d ∈ A := fun k ↦ by
    obtain ⟨z, hz, hzd⟩ := mem_image.mp (hy k); rwa [show y k - d = z by linarith]
  have hsol' : ∑ k : Fin r, a k * (y k - d) = 0 := by
    simpa [sub_eq_add_neg] using (sum_mul_add_eq_of_sum_eq_zero hsum y (-d)).trans hsol
  linarith [hA (fun k ↦ y k - d) hx hsol' i j]

/-- Permuting variables preserves `IsLinearEqFree`. -/
theorem isLinearEqFree_comp_equiv {r : ℕ} (a : Fin r → ℤ) (σ : Equiv.Perm (Fin r))
    (A : Finset ℤ) : IsLinearEqFree (a ∘ σ) A ↔ IsLinearEqFree a A := by
  constructor
  · intro hσ x hx hsol i j
    have hsol' : ∑ k : Fin r, (a ∘ σ) k * (x ∘ σ) k = 0 := by
      simpa [Function.comp] using (Equiv.sum_comp σ (fun k ↦ a k * x k)).trans hsol
    simpa [Function.comp] using hσ (x ∘ σ) (fun k ↦ hx (σ k)) hsol' (σ.symm i) (σ.symm j)
  · intro hA x hx hsol i j
    have hsol' : ∑ k : Fin r, a k * (x ∘ σ.symm) k = 0 := by
      have hre : ∑ k : Fin r, a k * x (σ.symm k) = ∑ k : Fin r, a (σ k) * x k := by
        simpa using (Equiv.sum_comp σ (fun k ↦ a k * x (σ.symm k))).symm
      simpa [Function.comp] using hre.trans hsol
    simpa [Function.comp] using hA (x ∘ σ.symm) (fun k ↦ hx (σ.symm k)) hsol' (σ i) (σ j)

/-- Positive witness on `ℤ`: `x_0 - 2 x_1 + x_2 = 0` is invariant and `{0, 1, 3}` is free of it. -/
theorem isInvariantEq_threeAP_and_witness :
    let a : Fin 3 → ℤ := ![1, -2, 1]
    IsInvariantEq a ∧ IsLinearEqFree a ({0, 1, 3} : Finset ℤ) := by
  refine ⟨⟨by decide, fun i ↦ by fin_cases i <;> decide, by decide⟩, fun x hx hsum i j ↦ ?_⟩
  have h0 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 3 := by simpa using hx 0
  have h1 : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 3 := by simpa using hx 1
  have h2 : x 2 = 0 ∨ x 2 = 1 ∨ x 2 = 3 := by simpa using hx 2
  have hlin : x 0 - 2 * x 1 + x 2 = 0 := by
    have : ∑ k : Fin 3, (![1, -2, 1] : Fin 3 → ℤ) k * x k = x 0 - 2 * x 1 + x 2 := by
      simp [Fin.sum_univ_three]; ring
    linarith
  have hall : x 0 = x 1 ∧ x 1 = x 2 := by
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 <;> omega
  fin_cases i <;> fin_cases j <;> simp_all

/-- Negative witnesses on `ℤ`: `(1, 1)` is not invariant, and `{0, 1, 2}` is not `3`-AP-free. -/
theorem not_isInvariantEq_and_not_isLinearEqFree_witness :
    ¬ IsInvariantEq (![1, 1] : Fin 2 → ℤ) ∧
      ¬ IsLinearEqFree (![1, -2, 1] : Fin 3 → ℤ) ({0, 1, 2} : Finset ℤ) := by
  refine ⟨fun h ↦ by have := h.2.2; norm_num [Fin.sum_univ_two] at this, fun h ↦ ?_⟩
  have heq := h ![0, 1, 2] (fun i ↦ by fin_cases i <;> decide) (by decide) 0 1
  norm_num at heq

end InvariantEquations

/-! ### Cyclic permutation equations -/

section PermutationEquations

private def cycPrev {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + r - 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private def cycNext {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private theorem cycNext_cycPrev {r : ℕ} (i : Fin r) : cycNext (cycPrev i) = i := by
  ext; simp only [cycNext, cycPrev]; have hiLt := i.isLt
  by_cases hi : i.val = 0
  · rw [hi, Nat.mod_eq_of_lt (by omega : 0 + r - 1 < r),
      show 0 + r - 1 + 1 = r by omega, Nat.mod_self]
  · have h1 : (i.val + r - 1) % r = i.val - 1 := by
      rw [show i.val + r - 1 = (i.val - 1) + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hiLt]

private theorem cycPrev_cycNext {r : ℕ} (i : Fin r) : cycPrev (cycNext i) = i := by
  ext; simp only [cycNext, cycPrev]; have hiLt := i.isLt
  by_cases hi : i.val + 1 = r
  · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 0 + r - 1 < r)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < r),
      show i.val + 1 + r - 1 = i.val + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hiLt]

private def cycNextEquiv (r : ℕ) : Equiv.Perm (Fin r) :=
  ⟨cycNext, cycPrev, cycPrev_cycNext, cycNext_cycPrev⟩

/-- Coefficient vector of the cyclic permutation equation `L(u)`:
`permEqCoeff u i = u i - u ((i + r - 1) mod r)`. -/
def permEqCoeff {r : ℕ} (u : Fin r → ℤ) : Fin r → ℤ :=
  fun i ↦ u i - u ⟨(i.val + r - 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem permEqCoeff_def {r : ℕ} (u : Fin r → ℤ) (i : Fin r) : permEqCoeff u i =
    u i - u ⟨(i.val + r - 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ := rfl

@[simp, grind =]
theorem permEqCoeff_apply {r : ℕ} (u : Fin r → ℤ) (i : Fin r) : permEqCoeff u i =
    u i - u ⟨(i.val + r - 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ := rfl

/-- The coefficients of any cyclic permutation equation `L(u)` sum to `0`. -/
theorem sum_permEqCoeff {r : ℕ} (u : Fin r → ℤ) : ∑ i : Fin r, permEqCoeff u i = 0 := by
  have hrew : ∑ i : Fin r, permEqCoeff u i =
      ∑ i : Fin r, u i - ∑ i : Fin r, u ((cycNextEquiv r).symm i) := by
    simp only [permEqCoeff, Finset.sum_sub_distrib, cycNextEquiv, Equiv.coe_fn_symm_mk, cycPrev]
  rw [hrew, Equiv.sum_comp (cycNextEquiv r).symm u, sub_self]

/-- For `2 ≤ r` and injective `u : Fin r → ℤ`, the permutation equation `L(u)` is invariant. -/
theorem isInvariantEq_permEqCoeff {r : ℕ} {u : Fin r → ℤ} (hr : 2 ≤ r)
    (hu : Function.Injective u) : IsInvariantEq (permEqCoeff u) := by
  refine ⟨hr, fun i ↦ ?_, sum_permEqCoeff u⟩
  rw [permEqCoeff_apply, sub_ne_zero]; intro heq
  have hval : i.val = (i.val + r - 1) % r := congrArg Fin.val (hu heq); have hiLt := i.isLt
  by_cases hi : i.val = 0
  · rw [hi, Nat.mod_eq_of_lt (by omega : 0 + r - 1 < r)] at hval; omega
  · rw [show i.val + r - 1 = (i.val - 1) + r by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- Summation-by-parts identity:
`∑ i, permEqCoeff u i * x i = ∑ i, u i * (x i - x ((i + 1) mod r))`. -/
theorem sum_permEqCoeff_mul_eq_sum_mul_sub {r : ℕ} (u x : Fin r → ℤ) :
    ∑ i : Fin r, permEqCoeff u i * x i = ∑ i : Fin r, u i * (x i - x ⟨(i.val + 1) % r,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) := by
  have h1 : ∑ i : Fin r, permEqCoeff u i * x i =
      ∑ i : Fin r, u i * x i - ∑ i : Fin r, u (cycPrev i) * x i := by
    simp only [permEqCoeff, sub_mul, Finset.sum_sub_distrib, cycPrev]
  have h2 : ∑ i : Fin r, u (cycPrev i) * x i = ∑ i : Fin r, u i * x (cycNext i) :=
    (Equiv.sum_comp (cycNextEquiv r) (fun i ↦ u (cycPrev i) * x i)).symm.trans
      (sum_congr rfl fun i _ ↦ by simp [cycNextEquiv, cycPrev_cycNext])
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by simp only [cycNext]; ring

/-- Adding a constant to every entry of `u` leaves `permEqCoeff u` unchanged. -/
@[simp]
theorem permEqCoeff_add_const {r : ℕ} (u : Fin r → ℤ) (c : ℤ) :
    permEqCoeff (fun i ↦ u i + c) = permEqCoeff u := by funext i; simp [permEqCoeff]

/-- Single-entry increment identity for permutation equations. -/
theorem sum_permEqCoeff_update_add {r : ℕ} (u x : Fin r → ℤ) (j : Fin r) (M : ℤ) :
    ∑ i : Fin r, permEqCoeff (Function.update u j (u j + M)) i * x i =
      M * (x j - x ⟨(j.val + 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩) +
        ∑ i : Fin r, permEqCoeff u i * x i := by
  rw [sum_permEqCoeff_mul_eq_sum_mul_sub, sum_permEqCoeff_mul_eq_sum_mul_sub]
  let d : Fin r → ℤ := fun i ↦
    x i - x ⟨(i.val + 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  calc ∑ i : Fin r, Function.update u j (u j + M) i * d i
      = ∑ i : Fin r, ((if i = j then M * d j else 0) + u i * d i) :=
        sum_congr rfl fun i _ ↦ by by_cases hij : i = j <;> simp [hij, add_mul, add_comm]
    _ = M * d j + ∑ i : Fin r, u i * d i := by rw [Finset.sum_add_distrib]; simp

end PermutationEquations

/-! ### Common solution-free sets via translation averaging -/

section CommonSolutionFree

private theorem one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have hsixth : Real.exp (1 / 6 : ℝ) ≤ (6 / 5 : ℝ) := by
    have h := Real.add_one_le_exp (-(1 / 6 : ℝ)); rw [Real.exp_neg] at h
    linarith [(le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp (by linarith :
      (5 / 6 : ℝ) ≤ (Real.exp (1 / 6 : ℝ))⁻¹)]
  have hexp1 : Real.exp 1 ≤ (3 : ℝ) := by
    rw [show (1 : ℝ) = (6 : ℕ) * (1 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
    linarith [pow_le_pow_left₀ (Real.exp_pos _).le hsixth 6, show (6 / 5 : ℝ) ^ 6 ≤ 3 by norm_num]
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_trans hexp1 hx))

/-- **Exact finite averaging lemma for common solution-free sets** on `Finset.Ico (0 : ℤ) h`. -/
theorem exists_common_linearEqFree_Ico {ℓ h : ℕ} (hℓ : 1 ≤ ℓ) (hh : 1 ≤ h)
    {r : Fin ℓ → ℕ} (a : ∀ k : Fin ℓ, Fin (r k) → ℤ)
    (hsum : ∀ k : Fin ℓ, ∑ i : Fin (r k), a k i = 0)
    (A : Fin ℓ → Finset ℤ) (hsub : ∀ k : Fin ℓ, A k ⊆ Finset.Ico (0 : ℤ) (h : ℤ))
    (hfree : ∀ k : Fin ℓ, IsLinearEqFree (a k) (A k)) :
    ∃ A_common : Finset ℤ, A_common ⊆ Finset.Ico (0 : ℤ) (h : ℤ) ∧
      (∀ k : Fin ℓ, IsLinearEqFree (a k) A_common) ∧
      (∏ k : Fin ℓ, (#(A k) : ℝ)) / ((2 * (h : ℝ) - 1) ^ (ℓ - 1)) ≤ (#A_common : ℝ) := by
  classical
  cases ℓ with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    let D : Finset ℤ := Finset.Icc (-(h - 1 : ℤ)) (h - 1 : ℤ)
    have hD_card : #D = 2 * h - 1 := by dsimp only [D]; rw [Int.card_Icc]; omega
    let shifts : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦ D
    have hshifts_card : #shifts = (2 * h - 1) ^ m := by simp [shifts, hD_card]
    let S : (Fin m → ℤ) → Finset ℤ := fun d ↦
      (A 0).filter fun x ↦ ∀ k : Fin m, x ∈ (A k.succ).image (· + d k)
    have hsum_card : ∑ d ∈ shifts, #(S d) = ∏ k : Fin (m + 1), #(A k) := by
      have hswap : ∑ d ∈ shifts, #(S d) =
          ∑ x ∈ A 0, #(shifts.filter fun d ↦ ∀ k : Fin m, x ∈ (A k.succ).image (· + d k)) := by
        simp_rw [S, Finset.card_filter]; exact Finset.sum_comm
      rw [hswap, Fin.prod_univ_succ]
      have hinner : ∀ x ∈ A 0,
          #(shifts.filter fun d ↦ ∀ k : Fin m, x ∈ (A k.succ).image (· + d k)) =
            ∏ k : Fin m, #(A k.succ) := fun x hx ↦ by
        have hx_b := Finset.mem_Ico.mp (hsub 0 hx)
        have hEq : (shifts.filter fun d ↦ ∀ k : Fin m, x ∈ (A k.succ).image (· + d k)) =
            Fintype.piFinset fun k : Fin m ↦ (A k.succ).image (fun y ↦ x - y) := by
          ext d; simp only [mem_filter, shifts, Fintype.mem_piFinset, mem_image]
          refine ⟨fun ⟨_, hm⟩ k ↦ ?_, fun hm ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
          · obtain ⟨y, hy, hyx⟩ := hm k; exact ⟨y, hy, by linarith⟩
          · obtain ⟨y, hy, hyd⟩ := hm k
            have := Finset.mem_Ico.mp (hsub k.succ hy); simp only [D, mem_Icc]; omega
          · obtain ⟨y, hy, hyd⟩ := hm k; exact ⟨y, hy, by linarith⟩
        rw [hEq, Fintype.card_piFinset]
        exact prod_congr rfl fun k _ ↦ Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hexists : ∃ d ∈ shifts, ∏ k : Fin (m + 1), #(A k) ≤ #shifts * #(S d) := by
      by_contra hno; push Not at hno
      have hlt := Finset.sum_lt_sum_of_nonempty
        (Finset.card_pos.mp (by rw [hshifts_card]; exact pow_pos (by omega) m)) hno
      rw [← Finset.mul_sum, hsum_card, Finset.sum_const, smul_eq_mul] at hlt; exact lt_irrefl _ hlt
    obtain ⟨d, _, hd_bd⟩ := hexists
    refine ⟨S d, Subset.trans (Finset.filter_subset _ _) (hsub 0), fun k ↦ ?_, ?_⟩
    · refine Fin.cases ((hfree 0).mono (Finset.filter_subset _ _)) (fun j ↦ ?_) k
      exact ((isLinearEqFree_translate (hsum j.succ) (A j.succ) (d j)).mpr
        (hfree j.succ)).mono (fun x hx ↦ (mem_filter.mp hx).2 j)
    · have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) - 1 := by cast_linarith only [hh]
      rw [div_le_iff₀ (pow_pos h2h_pos m)]
      have hcast : (((2 * h - 1 : ℕ) : ℝ)) = 2 * (h : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * h)]; push_cast; ring
      have hbdR : ((∏ k : Fin (m + 1), #(A k) : ℕ) : ℝ) ≤ ((#shifts * #(S d) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hd_bd
      rw [hshifts_card] at hbdR; push_cast at hbdR; rw [hcast] at hbdR; linarith only [hbdR]

/-- Exact finite averaging lemma on `Finset.Icc (1 : ℤ) h`. -/
theorem exists_common_linearEqFree_Icc {ℓ h : ℕ} (hℓ : 1 ≤ ℓ) (hh : 1 ≤ h)
    {r : Fin ℓ → ℕ} (a : ∀ k : Fin ℓ, Fin (r k) → ℤ)
    (hsum : ∀ k : Fin ℓ, ∑ i : Fin (r k), a k i = 0)
    (A : Fin ℓ → Finset ℤ) (hsub : ∀ k : Fin ℓ, A k ⊆ Finset.Icc (1 : ℤ) (h : ℤ))
    (hfree : ∀ k : Fin ℓ, IsLinearEqFree (a k) (A k)) :
    ∃ A_common : Finset ℤ, A_common ⊆ Finset.Icc (1 : ℤ) (h : ℤ) ∧
      (∀ k : Fin ℓ, IsLinearEqFree (a k) A_common) ∧
      (∏ k : Fin ℓ, (#(A k) : ℝ)) / ((2 * (h : ℝ) - 1) ^ (ℓ - 1)) ≤ (#A_common : ℝ) := by
  let B : Fin ℓ → Finset ℤ := fun k ↦ (A k).image (· + (-1 : ℤ))
  have hB_sub : ∀ k, B k ⊆ Finset.Ico (0 : ℤ) (h : ℤ) := fun k x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; have := mem_Icc.mp (hsub k hy); rw [mem_Ico]; omega
  obtain ⟨Bc, hBc_sub, hBc_free, hBc_card⟩ := exists_common_linearEqFree_Ico hℓ hh a hsum B hB_sub
    (fun k ↦ (isLinearEqFree_translate (hsum k) (A k) (-1)).mpr (hfree k))
  refine ⟨Bc.image (· + (1 : ℤ)), fun x hx ↦ ?_,
    fun k ↦ (isLinearEqFree_translate (hsum k) Bc 1).mpr (hBc_free k), ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; have := mem_Ico.mp (hBc_sub hy); rw [mem_Icc]; omega
  · have hB_c : ∀ k, #(B k) = #(A k) := fun k ↦
      Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith)
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith)]; simpa [hB_c] using hBc_card

/-- **Asymptotic common solution-free set lemma**: for fixed `ℓ ≥ 1`, `0 < γ`, and `K > 0`, there
exists `K' > 0` such that for all `h ≥ 3`, whenever `ℓ` equations with zero coefficient sum each
have a solution-free subset of `Finset.Ico (0 : ℤ) h` of size `≥ h * exp (-K * (log h) ^ γ)`,
there is a common solution-free subset of size `≥ h * exp (-K' * (log h) ^ γ)`. -/
theorem exists_common_linearEqFree_exp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {γ K : ℝ} (hγ₀ : 0 < γ) (hK : 0 < K) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ {h : ℕ}, 3 ≤ h →
      ∀ {r : Fin ℓ → ℕ} (a : ∀ k : Fin ℓ, Fin (r k) → ℤ),
        (∀ k : Fin ℓ, ∑ i : Fin (r k), a k i = 0) →
        (∀ k : Fin ℓ, ∃ A : Finset ℤ, A ⊆ Finset.Ico (0 : ℤ) (h : ℤ) ∧
          IsLinearEqFree (a k) A ∧ (h : ℝ) * Real.exp (-K * (Real.log (h : ℝ)) ^ γ) ≤ (#A : ℝ)) →
        ∃ A_common : Finset ℤ, A_common ⊆ Finset.Ico (0 : ℤ) (h : ℤ) ∧
          (∀ k : Fin ℓ, IsLinearEqFree (a k) A_common) ∧
          (h : ℝ) * Real.exp (-K' * (Real.log (h : ℝ)) ^ γ) ≤ (#A_common : ℝ) := by
  let K' : ℝ := (ℓ : ℝ) * K + ((ℓ - 1 : ℕ) : ℝ) * Real.log 2
  have hK'_pos : 0 < K' := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [K']; cast_nlinarith only [hℓ, hK, hlog2]
  refine ⟨K', hK'_pos, fun {h} hh {r} a hsum hex ↦ ?_⟩
  choose A hA_sub hA_free hA_card using hex
  obtain ⟨Ac, hAc_sub, hAc_free, hAc_card⟩ :=
    exists_common_linearEqFree_Ico hℓ (by omega) a hsum A hA_sub hA_free
  refine ⟨Ac, hAc_sub, hAc_free, le_trans ?_ hAc_card⟩
  have hh_pos : (0 : ℝ) < (h : ℝ) := by cast_linarith only [hh]
  have hrpow1 : (1 : ℝ) ≤ (Real.log (h : ℝ)) ^ γ :=
    Real.one_le_rpow (one_le_log_of_three_le (by cast_linarith only [hh])) hγ₀.le
  have hprod_ge : ((h : ℝ) * Real.exp (-K * (Real.log (h : ℝ)) ^ γ)) ^ ℓ ≤
      ∏ k : Fin ℓ, (#(A k) : ℝ) :=
    (by simp : ((h : ℝ) * Real.exp (-K * (Real.log (h : ℝ)) ^ γ)) ^ ℓ =
      ∏ _k : Fin ℓ, ((h : ℝ) * Real.exp (-K * (Real.log (h : ℝ)) ^ γ))).trans_le
      (by gcongr with k; exact hA_card k)
  have h2h_sub_pos : (0 : ℝ) < 2 * (h : ℝ) - 1 := by cast_linarith only [hh]
  refine le_trans ?_ ((div_le_div_of_nonneg_right hprod_ge (by positivity)).trans
    (div_le_div_of_nonneg_left (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (pow_pos h2h_sub_pos _)
      (pow_le_pow_left₀ h2h_sub_pos.le (show 2 * (h : ℝ) - 1 ≤ 2 * (h : ℝ) by linarith) _)))
  have hpow_h : (h : ℝ) ^ ℓ / (h : ℝ) ^ (ℓ - 1) = (h : ℝ) := by
    rw [show (h : ℝ) ^ ℓ = (h : ℝ) ^ (ℓ - 1) * (h : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hℓ]]
    field_simp
  have hsimp : ((h : ℝ) * Real.exp (-K * (Real.log (h : ℝ)) ^ γ)) ^ ℓ / ((2 * (h : ℝ)) ^ (ℓ - 1)) =
      (h : ℝ) * Real.exp (-(ℓ : ℝ) * K * (Real.log (h : ℝ)) ^ γ -
        ((ℓ - 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
      show (2 : ℝ) ^ (ℓ - 1) = Real.exp (((ℓ - 1 : ℕ) : ℝ) * Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
    calc (h : ℝ) ^ ℓ * Real.exp ((ℓ : ℝ) * (-K * (Real.log (h : ℝ)) ^ γ)) /
          (Real.exp (((ℓ - 1 : ℕ) : ℝ) * Real.log 2) * (h : ℝ) ^ (ℓ - 1))
        = ((h : ℝ) ^ ℓ / (h : ℝ) ^ (ℓ - 1)) *
          (Real.exp ((ℓ : ℝ) * (-K * (Real.log (h : ℝ)) ^ γ)) /
            Real.exp (((ℓ - 1 : ℕ) : ℝ) * Real.log 2)) := by ring
      _ = _ := by rw [hpow_h, ← Real.exp_sub]; congr 2; ring
  rw [hsimp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh_pos.le
  have := le_mul_of_one_le_right
    (mul_nonneg (Nat.cast_nonneg (ℓ - 1)) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))) hrpow1
  dsimp only [K']; linarith

end CommonSolutionFree

/-! ### Behrend construction for the canonical permutation equation -/

section BehrendCanonical

private theorem sum_permEqCoeff_canonical {r : ℕ} (hr : 3 ≤ r) (x : Fin r → ℤ) :
    ∑ i : Fin r, permEqCoeff (fun j : Fin r ↦ (j.val : ℤ) + 1) i * x i =
      (∑ i : Fin (r - 1), x ⟨i.val + 1, by omega⟩) - ((r - 1 : ℕ) : ℤ) * x ⟨0, by omega⟩ := by
  have hcoeff0 :
      permEqCoeff (fun j : Fin r ↦ (j.val : ℤ) + 1) ⟨0, by omega⟩ = -((r - 1 : ℕ) : ℤ) := by
    rw [permEqCoeff_apply]
    simp only [show (0 + r - 1) % r = r - 1 by rw [Nat.mod_eq_of_lt (by omega)]; omega]; omega
  have hcoeff_s : ∀ i : Fin (r - 1),
      permEqCoeff (fun j : Fin r ↦ (j.val : ℤ) + 1) ⟨i.val + 1, by omega⟩ = 1 := fun i ↦ by
    rw [permEqCoeff_apply]; have hiLt := i.isLt
    simp only [show (i.val + 1 + r - 1) % r = i.val by
      rw [show i.val + 1 + r - 1 = i.val + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]]; omega
  cases r with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_succ]
    have h0 : permEqCoeff (fun j : Fin (m + 1) ↦ (j.val : ℤ) + 1) 0 = -(m : ℤ) := hcoeff0
    have hs : ∀ i : Fin m, permEqCoeff (fun j : Fin (m + 1) ↦ (j.val : ℤ) + 1) i.succ = 1 :=
      fun i ↦ hcoeff_s ⟨i.val, by simp [i.isLt]⟩
    simp only [h0, hs, one_mul, Nat.add_sub_cancel]
    rw [show ∑ i : Fin m, x i.succ = ∑ i : Fin m, x ⟨i.val + 1, by omega⟩ from
      sum_congr rfl fun i _ ↦ congrArg x (Fin.ext (by simp [Fin.val_succ])),
      neg_mul, neg_add_eq_sub]; rfl

/-- **Behrend construction for the canonical permutation equation `L(1, 2, ..., r)`**: for every
`r ≥ 3`, there exists `C > 0` such that every `H ≥ 1` admits an `L(1, 2, ..., r)`-free subset
`A ⊆ Finset.Ico (0 : ℤ) H` with `H * exp (-C * √(log H)) ≤ #A`. -/
theorem exists_behrend_canonical_permEqFree {r : ℕ} (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H → ∃ A : Finset ℤ, A ⊆ Finset.Ico (0 : ℤ) (H : ℤ) ∧
      IsLinearEqFree (permEqCoeff (fun i : Fin r ↦ (i.val : ℤ) + 1)) A ∧
      (H : ℝ) * Real.exp (-C * Real.sqrt (Real.log (H : ℝ))) ≤ (#A : ℝ) := by
  let m : ℕ := r - 1
  obtain ⟨C, hC_pos, hbeh⟩ := exists_behrend_sphere_subset m (by omega)
  refine ⟨C, hC_pos, fun H hH ↦ ?_⟩
  obtain ⟨d, n, R, S, _, _, hS, hIcc, hinj, hcard⟩ := hbeh H hH
  let Φ : (Fin n → ℕ) → ℤ := fun v ↦ (∑ j : Fin n, v j * (m * d) ^ j.val : ℕ)
  have hΦ_inj : Set.InjOn Φ S := fun u hu v hv heq ↦
    hinj hu hv (congrArg (1 + ·) (Int.ofNat.inj heq))
  refine ⟨S.image Φ, fun x hx ↦ ?_, fun x hx hsol ↦ ?_, by rwa [Finset.card_image_of_injOn hΦ_inj]⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (hIcc v hv); rw [mem_Ico]; dsimp only [Φ]; omega
  · have hsol_c := (sum_permEqCoeff_canonical hr x).symm.trans hsol
    choose v hv hΦv using fun i : Fin r ↦ mem_image.mp (hx i)
    have hsum_eq :
        ∑ i : Fin m, ∑ j : Fin n, (v ⟨i.val + 1, by omega⟩ j : ℤ) * ((m * d : ℕ) : ℤ) ^ j.val =
          (m : ℤ) * ∑ j : Fin n, (v ⟨0, by omega⟩ j : ℤ) * ((m * d : ℕ) : ℤ) ^ j.val := by
      have hcast : ∀ i : Fin r,
          x i = ∑ j : Fin n, (v i j : ℤ) * ((m * d : ℕ) : ℤ) ^ j.val := fun i ↦ by
        rw [← hΦv i]; dsimp only [Φ]; push_cast; rfl
      simpa [hcast] using sub_eq_zero.mp hsol_c
    have hsumZ : ∑ j : Fin n, ((∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ j : ℤ)) -
        (m : ℤ) * (v ⟨0, by omega⟩ j : ℤ)) * ((m * d : ℕ) : ℤ) ^ j.val = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]; rw [Finset.sum_comm]
      have hpull : ∑ j : Fin n, (m : ℤ) * (v ⟨0, by omega⟩ j : ℤ) * ((m * d : ℕ) : ℤ) ^ j.val =
          (m : ℤ) * ∑ j : Fin n, (v ⟨0, by omega⟩ j : ℤ) * ((m * d : ℕ) : ℤ) ^ j.val := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, hsum_eq, sub_self]
    have hbd : ∀ j : Fin n, |(∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ j : ℤ)) -
        (m : ℤ) * (v ⟨0, by omega⟩ j : ℤ)| < ((m * d : ℕ) : ℤ) := fun j ↦ by
      have hsum_nn : 0 ≤ ∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ j : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hsum_lt : ∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ j : ℤ) < ((m * d : ℕ) : ℤ) :=
        (Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩
          fun i _ ↦ Nat.cast_lt.mpr ((hS _ (hv _)).1 j)).trans_eq (by simp [Nat.cast_mul])
      have hv0_lt : (m : ℤ) * (v ⟨0, by omega⟩ j : ℤ) < ((m * d : ℕ) : ℤ) := by
        push_cast; exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr ((hS _ (hv _)).1 j)) (by omega)
      rw [abs_lt]; constructor <;>
        linarith [show 0 ≤ (m : ℤ) * (v ⟨0, by omega⟩ j : ℤ) by positivity]
    have hcoord : ∀ j : Fin n,
        ∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ j : ℤ) = (m : ℤ) * (v ⟨0, by omega⟩ j : ℤ) :=
      fun j ↦ sub_eq_zero.mp (eq_zero_of_sum_mul_pow_eq_zero hbd hsumZ j)
    have hsq_sum : ∑ j : Fin n, ∑ i : Fin m,
        ((v ⟨i.val + 1, by omega⟩ j : ℤ) - (v ⟨0, by omega⟩ j : ℤ)) ^ 2 = 0 := by
      have hid : ∀ j : Fin n,
          ∑ i : Fin m, ((v ⟨i.val + 1, by omega⟩ j : ℤ) - (v ⟨0, by omega⟩ j : ℤ)) ^ 2 =
            (∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ j : ℤ) ^ 2) -
              (m : ℤ) * (v ⟨0, by omega⟩ j : ℤ) ^ 2 := fun j ↦ by
        calc _ = ∑ i : Fin m, ((v ⟨i.val + 1, by omega⟩ j : ℤ) ^ 2 -
              2 * (v ⟨0, by omega⟩ j : ℤ) * (v ⟨i.val + 1, by omega⟩ j : ℤ) +
              (v ⟨0, by omega⟩ j : ℤ) ^ 2) := sum_congr rfl fun _ _ ↦ by ring
          _ = (∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ j : ℤ) ^ 2) -
              2 * (v ⟨0, by omega⟩ j : ℤ) * (∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ j : ℤ)) +
              (m : ℤ) * (v ⟨0, by omega⟩ j : ℤ) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = _ := by rw [hcoord j]; ring
      have hR : ∀ k : Fin r, ∑ j : Fin n, (v k j : ℤ) ^ 2 = (R : ℤ) := fun k ↦ by
        exact_mod_cast (hS (v k) (hv k)).2
      calc _ = ∑ j : Fin n, ((∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ j : ℤ) ^ 2) -
            (m : ℤ) * (v ⟨0, by omega⟩ j : ℤ) ^ 2) := sum_congr rfl fun j _ ↦ hid j
        _ = (∑ i : Fin m, ∑ j : Fin n, (v ⟨i.val + 1, by omega⟩ j : ℤ) ^ 2) -
            (m : ℤ) * ∑ j : Fin n, (v ⟨0, by omega⟩ j : ℤ) ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum]
        _ = 0 := by simp [hR]
    have hv_all : ∀ k : Fin r, v k = v ⟨0, by omega⟩ := fun k ↦ by
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsq_sum
      by_cases hk0 : k.val = 0
      · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
      · let i : Fin m := ⟨k.val - 1, by omega⟩; funext j
        have hdiff := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
          sq_nonneg _)).mp (hj0 j (mem_univ j)) i (mem_univ i))
        rw [show (⟨i.val + 1, by omega⟩ : Fin r) = k from Fin.ext (by dsimp only [i]; omega)]
          at hdiff; omega
    intro i j; rw [← hΦv i, ← hΦv j, hv_all i, hv_all j]

end BehrendCanonical

/-! ### Base-`M` digit lifting for single-entry coefficient updates -/

section BaseLift

/-- Base-`M` digit lifting of `A ⊆ ℤ` across `n` base-`M` digits:
`baseLift M n A = {∑ s : Fin n, d s * M ^ s | d : Fin n → A}`. -/
def baseLift (M n : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (Fintype.piFinset fun _ : Fin n ↦ A).image fun d ↦ ∑ s : Fin n, d s * (M : ℤ) ^ s.val

theorem baseLift_def (M n : ℕ) (A : Finset ℤ) : baseLift M n A =
    (Fintype.piFinset fun _ : Fin n ↦ A).image fun d ↦ ∑ s : Fin n, d s * (M : ℤ) ^ s.val := rfl

@[simp, grind =]
theorem mem_baseLift {M n : ℕ} {A : Finset ℤ} {x : ℤ} : x ∈ baseLift M n A ↔
    ∃ d : Fin n → ℤ, (∀ s : Fin n, d s ∈ A) ∧ ∑ s : Fin n, d s * (M : ℤ) ^ s.val = x := by
  simp [baseLift, Fintype.mem_piFinset]

@[simp]
theorem baseLift_zero (M : ℕ) (A : Finset ℤ) : baseLift M 0 A = {0} := by
  ext x; simp [mem_baseLift, eq_comm]

/-- For `A ⊆ [0, D)` with `D ≤ M`, `baseLift M n A ⊆ [0, M ^ n)`. -/
theorem baseLift_subset_Ico {M D n : ℕ} {A : Finset ℤ} (hDM : D ≤ M)
    (hA : A ⊆ Finset.Ico (0 : ℤ) (D : ℤ)) :
    baseLift M n A ⊆ Finset.Ico (0 : ℤ) ((M ^ n : ℕ) : ℤ) := by
  intro x hx; obtain ⟨d, hd, rfl⟩ := mem_baseLift.mp hx; rw [mem_Ico]
  refine ⟨Finset.sum_nonneg fun s _ ↦ mul_nonneg (mem_Ico.mp (hA (hd s))).1 (by positivity), ?_⟩
  have hlt : ∀ (k : ℕ) (f : Fin k → ℤ), (∀ s, f s ∈ A) →
      ∑ s : Fin k, f s * (M : ℤ) ^ s.val < ((M ^ k : ℕ) : ℤ) := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro f hf; rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      rw [show ∑ i : Fin k, f i.succ * (M : ℤ) ^ (i.val + 1) =
          (M : ℤ) * ∑ i : Fin k, f i.succ * (M : ℤ) ^ i.val by
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring]
      have hf0 : f 0 < (M : ℤ) :=
        lt_of_lt_of_le (mem_Ico.mp (hA (hf 0))).right (Int.ofNat_le.mpr hDM)
      have htail := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
      have hpow : ((M ^ (k + 1) : ℕ) : ℤ) = (M : ℤ) * ((M ^ k : ℕ) : ℤ) := by
        rw [pow_succ']; push_cast; rfl
      nlinarith only [hf0, htail, hpow, Nat.cast_nonneg (α := ℤ) M]
  exact hlt n d hd

/-- For `A ⊆ [0, D)` with `D ≤ M`, `#(baseLift M n A) = (#A) ^ n`. -/
theorem card_baseLift {M D n : ℕ} {A : Finset ℤ} (hDM : D ≤ M)
    (hA : A ⊆ Finset.Ico (0 : ℤ) (D : ℤ)) : #(baseLift M n A) = (#A) ^ n := by
  dsimp only [baseLift]; rw [Finset.card_image_of_injOn]
  · simp
  · intro d₁ hd₁ d₂ hd₂ heq; dsimp only at heq
    have hd₁' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hd₁)
    have hd₂' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hd₂)
    have hdiff : ∑ s : Fin n, (d₁ s - d₂ s) * (M : ℤ) ^ s.val = 0 := by
      simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, heq, sub_self]
    have hbd : ∀ s : Fin n, |d₁ s - d₂ s| < (M : ℤ) := fun s ↦ by
      have := mem_Ico.mp (hA (hd₁' s)); have := mem_Ico.mp (hA (hd₂' s)); rw [abs_lt]; omega
    funext s; exact sub_eq_zero.mp (eq_zero_of_sum_mul_pow_eq_zero hbd hdiff s)

/-- **Single-step base-`M` lifting**: if `A` is `permEqCoeff u`-free and every tuple in `A ^ r`
satisfies `|∑ i, permEqCoeff u i * t i| < M` (`1 ≤ M`), then `baseLift M n A` is
`permEqCoeff (Function.update u j (u j + M))`-free. -/
theorem isLinearEqFree_baseLift {r M : ℕ} {u : Fin r → ℤ} (j : Fin r) (hM : 1 ≤ M) {A : Finset ℤ}
    (hbound : ∀ t : Fin r → ℤ, (∀ i, t i ∈ A) → |∑ i : Fin r, permEqCoeff u i * t i| < (M : ℤ))
    (hfree : IsLinearEqFree (permEqCoeff u) A) :
    ∀ n : ℕ, IsLinearEqFree (permEqCoeff (Function.update u j (u j + (M : ℤ)))) (baseLift M n A)
  | 0 => by rw [baseLift_zero]; exact isLinearEqFree_singleton _ 0
  | n + 1 => by
    intro x hx hsol
    let u' : Fin r → ℤ := Function.update u j (u j + (M : ℤ))
    choose d hd hdx using fun i : Fin r ↦ mem_baseLift.mp (hx i)
    let t : Fin r → ℤ := fun i ↦ d i 0
    let q : Fin r → ℤ := fun i ↦ ∑ s : Fin n, d i s.succ * (M : ℤ) ^ s.val
    have hsplit : ∀ i : Fin r, x i = t i + (M : ℤ) * q i := fun i ↦ by
      rw [← hdx i, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, t, q]
      congr 1; rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
    have hdecomp : ∑ i : Fin r, permEqCoeff u' i * x i =
        (M : ℤ) * (∑ i : Fin r, permEqCoeff u' i * q i +
          (t j - t ⟨(j.val + 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩)) +
          ∑ i : Fin r, permEqCoeff u i * t i := by
      have h1 : ∑ i : Fin r, permEqCoeff u' i * x i =
          ∑ i : Fin r, permEqCoeff u' i * t i + (M : ℤ) * ∑ i : Fin r, permEqCoeff u' i * q i := by
        calc _ = ∑ i : Fin r, (permEqCoeff u' i * t i + (M : ℤ) * (permEqCoeff u' i * q i)) :=
              sum_congr rfl fun i _ ↦ by rw [hsplit i]; ring
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, show u' = Function.update u j (u j + (M : ℤ)) from rfl,
        sum_permEqCoeff_update_add u t j (M : ℤ)]; ring
    have hsol' := hdecomp.symm.trans hsol
    have hSt_zero : ∑ i : Fin r, permEqCoeff u i * t i = 0 := by
      set Q : ℤ := -(∑ i : Fin r, permEqCoeff u' i * q i +
        (t j - t ⟨(j.val + 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩))
      have hdiv : ∑ i : Fin r, permEqCoeff u i * t i = (M : ℤ) * Q := by dsimp only [Q]; linarith
      have hbd := abs_lt.mp (hbound t (fun i ↦ hd i 0))
      rcases lt_trichotomy Q 0 with _ | hQ | _ <;> nlinarith
    have ht_eq := hfree t (fun i ↦ hd i 0) hSt_zero
    have hdiff : t j - t ⟨(j.val + 1) % r,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ = 0 := sub_eq_zero.mpr (ht_eq j _)
    have hSq_zero : ∑ i : Fin r, permEqCoeff u' i * q i = 0 := by
      rw [hdiff, add_zero, hSt_zero, add_zero] at hsol'
      exact (mul_eq_zero.mp hsol').resolve_left (by omega)
    have hq_eq := isLinearEqFree_baseLift j hM hbound hfree n q
      (fun i ↦ mem_baseLift.mpr ⟨fun s ↦ d i s.succ, fun s ↦ hd i s.succ, rfl⟩) hSq_zero
    intro i₁ i₂; rw [hsplit i₁, hsplit i₂, ht_eq i₁ i₂, hq_eq i₁ i₂]

end BaseLift

/-! ### `(α, β)`-Plastic families and plastic permutation equations -/

section PlasticFamilies

/-- An `(α, β)`-plastic family of `r`-sets with respect to a diverging length `h : ℕ → ℕ`. -/
def IsPlasticFamily {r : ℕ} (b : ℕ → Fin r → ℕ) (h : ℕ → ℕ) (α β : ℝ) : Prop :=
  ∃ hr : 2 ≤ r, 0 < β ∧ β < α ∧ α < 1 ∧
    Filter.Tendsto (fun n ↦ (h n : ℝ)) Filter.atTop Filter.atTop ∧
    (∀ᶠ n in Filter.atTop, (∀ i : Fin r, 0 < b n i) ∧ StrictMono (b n)) ∧
    (∃ c₁ > 0, ∀ᶠ n in Filter.atTop,
      c₁ * (Real.log (h n : ℝ)) ^ β ≤ Real.log (b n ⟨0, by omega⟩ : ℝ)) ∧
    (∃ c₂ > 0, ∀ᶠ n in Filter.atTop,
      Real.log (b n ⟨r - 1, by omega⟩ : ℝ) ≤ c₂ * (Real.log (h n : ℝ)) ^ α) ∧
    (∀ i : Fin (r - 1), ∃ C > 0, ∀ᶠ n in Filter.atTop,
      Real.log (b n ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : ℝ) ≤
        C * (Real.log (b n ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℝ)) ^ α)

theorem isPlasticFamily_def {r : ℕ} (b : ℕ → Fin r → ℕ) (h : ℕ → ℕ) (α β : ℝ) :
    IsPlasticFamily b h α β ↔ ∃ hr : 2 ≤ r, 0 < β ∧ β < α ∧ α < 1 ∧
      Filter.Tendsto (fun n ↦ (h n : ℝ)) Filter.atTop Filter.atTop ∧
      (∀ᶠ n in Filter.atTop, (∀ i : Fin r, 0 < b n i) ∧ StrictMono (b n)) ∧
      (∃ c₁ > 0, ∀ᶠ n in Filter.atTop,
        c₁ * (Real.log (h n : ℝ)) ^ β ≤ Real.log (b n ⟨0, by omega⟩ : ℝ)) ∧
      (∃ c₂ > 0, ∀ᶠ n in Filter.atTop,
        Real.log (b n ⟨r - 1, by omega⟩ : ℝ) ≤ c₂ * (Real.log (h n : ℝ)) ^ α) ∧
      (∀ i : Fin (r - 1), ∃ C > 0, ∀ᶠ n in Filter.atTop,
        Real.log (b n ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : ℝ) ≤
          C * (Real.log (b n ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℝ)) ^ α) := Iff.rfl

@[simp, grind =]
theorem isPlasticFamily_iff {r : ℕ} {b : ℕ → Fin r → ℕ} {h : ℕ → ℕ} {α β : ℝ} :
    IsPlasticFamily b h α β ↔ ∃ hr : 2 ≤ r, 0 < β ∧ β < α ∧ α < 1 ∧
      Filter.Tendsto (fun n ↦ (h n : ℝ)) Filter.atTop Filter.atTop ∧
      (∀ᶠ n in Filter.atTop, (∀ i : Fin r, 0 < b n i) ∧ StrictMono (b n)) ∧
      (∃ c₁ > 0, ∀ᶠ n in Filter.atTop,
        c₁ * (Real.log (h n : ℝ)) ^ β ≤ Real.log (b n ⟨0, by omega⟩ : ℝ)) ∧
      (∃ c₂ > 0, ∀ᶠ n in Filter.atTop,
        Real.log (b n ⟨r - 1, by omega⟩ : ℝ) ≤ c₂ * (Real.log (h n : ℝ)) ^ α) ∧
      (∀ i : Fin (r - 1), ∃ C > 0, ∀ᶠ n in Filter.atTop,
        Real.log (b n ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : ℝ) ≤
          C * (Real.log (b n ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℝ)) ^ α) := Iff.rfl

/-- Specialization of `IsPlasticFamily` to `h = id`. -/
def IsPlasticSetFamily {r : ℕ} (b : ℕ → Fin r → ℕ) (α β : ℝ) : Prop := IsPlasticFamily b id α β

theorem isPlasticSetFamily_def {r : ℕ} (b : ℕ → Fin r → ℕ) (α β : ℝ) :
    IsPlasticSetFamily b α β ↔ IsPlasticFamily b id α β := Iff.rfl

@[simp, grind =]
theorem isPlasticSetFamily_iff {r : ℕ} {b : ℕ → Fin r → ℕ} {α β : ℝ} :
    IsPlasticSetFamily b α β ↔ IsPlasticFamily b id α β := Iff.rfl

/-- Positive and negative witnesses for `IsPlasticFamily` on `Fin 3 → ℕ`. -/
theorem isPlasticSetFamily_witness :
    ∃ b : ℕ → Fin 3 → ℕ,
      IsPlasticSetFamily b (1 / 2) (1 / 8) ∧
      ¬ IsPlasticSetFamily (fun (_ : ℕ) (_ : Fin 3) ↦ 1) (1 / 2) (1 / 8) := by
  let θ : Fin 3 → ℝ := ![1 / 8, 1 / 4, 1 / 2]
  let b : ℕ → Fin 3 → ℕ :=
    fun n i ↦ Nat.floor (Real.exp ((Real.log (n : ℝ)) ^ (θ i))) + i.val + 1
  have hlog_ge : ∀ (n : ℕ) (i : Fin 3), (Real.log (n : ℝ)) ^ (θ i) ≤ Real.log (b n i : ℝ) := by
    intro n i
    have hge : Real.exp ((Real.log (n : ℝ)) ^ (θ i)) ≤ (b n i : ℝ) := by
      dsimp only [b]; push_cast
      linarith [Nat.lt_floor_add_one (Real.exp ((Real.log (n : ℝ)) ^ (θ i)))]
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hge)
  have hlog_le : ∀ (n : ℕ) (i : Fin 3), 3 ≤ n →
      Real.log (b n i : ℝ) ≤ (1 + Real.log 4) * (Real.log (n : ℝ)) ^ (θ i) := fun n i hn ↦ by
    have hlog1 := one_le_log_of_three_le (x := (n : ℝ)) (by cast_linarith only [hn])
    have hθ_nn : 0 ≤ θ i := by fin_cases i <;> norm_num [θ]
    have hrpow1 := Real.one_le_rpow hlog1 hθ_nn
    have hle : (b n i : ℝ) ≤ 4 * Real.exp ((Real.log (n : ℝ)) ^ (θ i)) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ (θ i)) :=
        Real.one_le_exp (by linarith only [hrpow1])
      dsimp only [b]
      cast_linarith only [hexp1, i.isLt,
        Nat.floor_le (Real.exp_pos ((Real.log (n : ℝ)) ^ (θ i))).le]
    calc Real.log (b n i : ℝ) ≤ Real.log (4 * Real.exp ((Real.log (n : ℝ)) ^ (θ i))) :=
          Real.log_le_log (by dsimp only [b]; positivity) hle
      _ = Real.log 4 + (Real.log (n : ℝ)) ^ (θ i) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ (1 + Real.log 4) * (Real.log (n : ℝ)) ^ (θ i) := by
          linarith only [le_mul_of_one_le_right
            (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hrpow1]
  refine ⟨b, ⟨by decide, by norm_num, by norm_num, by norm_num, tendsto_natCast_atTop_atTop,
      ?_, ⟨1, by norm_num, (Filter.eventually_ge_atTop 3).mono fun n _ ↦ by
          simpa [θ] using hlog_ge n ⟨0, by decide⟩⟩,
      ⟨1 + Real.log 4, by positivity, (Filter.eventually_ge_atTop 3).mono fun n hn ↦ by
          simpa [θ] using hlog_le n ⟨2, by decide⟩ hn⟩, fun i ↦ ?_⟩, ?_⟩
  · refine (Filter.eventually_ge_atTop 3).mono fun n hn ↦ ⟨fun _ ↦ by dsimp only [b]; omega,
      fun i j hij ↦ ?_⟩
    have hlog1 := one_le_log_of_three_le (x := (n : ℝ)) (by cast_linarith only [hn])
    have hθ_le : θ i ≤ θ j := by
      fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;>
        first | omega | norm_num [θ]
    have hfl := Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hlog1 hθ_le))
    have hij' : i.val < j.val := hij; dsimp only [b]; omega
  · refine ⟨1 + Real.log 4, by positivity, (Filter.eventually_ge_atTop 3).mono fun n hn ↦ ?_⟩
    have hlog1 := one_le_log_of_three_le (x := (n : ℝ)) (by cast_linarith only [hn])
    let i0 : Fin 3 := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
    let i1 : Fin 3 := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    have hθ_half : θ i0 = θ i1 * (1 / 2 : ℝ) := by fin_cases i <;> norm_num [θ, i0, i1]
    have hC_nn : 0 ≤ 1 + Real.log 4 := by
      linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
    calc Real.log (b n i0 : ℝ) ≤ (1 + Real.log 4) * (Real.log (n : ℝ)) ^ (θ i0) := hlog_le n i0 hn
      _ = (1 + Real.log 4) * ((Real.log (n : ℝ)) ^ (θ i1)) ^ (1 / 2 : ℝ) := by
          rw [hθ_half, Real.rpow_mul (by linarith only [hlog1])]
      _ ≤ (1 + Real.log 4) * (Real.log (b n i1 : ℝ)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Real.rpow_nonneg (by linarith only [hlog1]) _)
              (hlog_ge n i1) (by norm_num)) hC_nn
  · rintro ⟨_, _, _, _, _, _, ⟨c₁, hc₁, hev⟩, _, _⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hbd := hN (max N 3) (le_max_left _ _)
    simp only [id_eq, Nat.cast_one, Real.log_one] at hbd
    have hlog_pos : 0 < Real.log ((max N 3 : ℕ) : ℝ) :=
      Real.log_pos (by cast_linarith only [le_max_right N 3])
    linarith only [hbd, mul_pos hc₁ (Real.rpow_pos_of_pos hlog_pos (1 / 8 : ℝ))]

private theorem abs_sum_permEqCoeff_lt_of_bound {r M D : ℕ} (u : Fin r → ℤ) (B : ℕ)
    (hu : ∀ i : Fin r, |u i| ≤ (B : ℤ)) {A : Finset ℤ}
    (hA : A ⊆ Finset.Ico (0 : ℤ) (D : ℤ)) (hBD : 2 * r * B * D < M)
    (t : Fin r → ℤ) (ht : ∀ i : Fin r, t i ∈ A) :
    |∑ i : Fin r, permEqCoeff u i * t i| < (M : ℤ) := by
  have hterm : ∀ i : Fin r, |permEqCoeff u i * t i| ≤ 2 * (B : ℤ) * (D : ℤ) := fun i ↦ by
    have hti := mem_Ico.mp (hA (ht i))
    have hcoeff : |permEqCoeff u i| ≤ 2 * (B : ℤ) := by
      rw [permEqCoeff_apply]
      calc _ ≤ |u i| + |u ⟨(i.val + r - 1) % r,
              Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩| := abs_sub _ _
        _ ≤ (B : ℤ) + (B : ℤ) := add_le_add (hu i) (hu _)
        _ = 2 * (B : ℤ) := by ring
    rw [abs_mul]
    exact mul_le_mul hcoeff (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
  have hsum_le : |∑ i : Fin r, permEqCoeff u i * t i| ≤ (r : ℤ) * (2 * (B : ℤ) * (D : ℤ)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp))
  have hBD' : ((2 * r * B * D : ℕ) : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr hBD
  push_cast at hBD'; linarith only [hsum_le, hBD']

private def stepSeq {r : ℕ} (u₀ : Fin r → ℤ) (j : ℕ → Fin r) (M : ℕ → ℕ) : ℕ → Fin r → ℤ
  | 0 => u₀
  | k + 1 => Function.update (stepSeq u₀ j M k) (j k) (stepSeq u₀ j M k (j k) + (M k : ℤ))

private theorem stepSeq_apply_of_inj {r : ℕ} (u₀ : Fin r → ℤ) (j : ℕ → Fin r) (M : ℕ → ℕ)
    (hinj : ∀ s₁ < r, ∀ s₂ < r, j s₁ = j s₂ → s₁ = s₂) :
    ∀ k ≤ r, ∀ i : Fin r,
      (∀ s < k, j s = i → stepSeq u₀ j M k i = u₀ i + (M s : ℤ)) ∧
      ((∀ s < k, j s ≠ i) → stepSeq u₀ j M k i = u₀ i)
  | 0, _, _ => ⟨fun _ h _ ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ rfl⟩
  | k + 1, hk, i => by
    have ih := stepSeq_apply_of_inj u₀ j M hinj k (by omega) i
    dsimp only [stepSeq]
    refine ⟨fun s hs hjs ↦ ?_, fun hall ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · rw [Function.update_of_ne (fun heq ↦ by
          have := hinj s (by omega) k (by omega) (hjs.trans heq); omega)]
        exact ih.1 s hlt hjs
      · subst hjs; rw [Function.update_self, ih.2 fun m hm hjm ↦ by
          have := hinj m (by omega) s (by omega) hjm; omega]
    · rw [Function.update_of_ne (fun h ↦ hall k (Nat.lt_succ_self k) h.symm)]
      exact ih.2 fun m hm ↦ hall m (Nat.lt_succ_of_lt hm)

private theorem exists_lifted_permEqFree_of_chain {r : ℕ}
    (u₀ : Fin r → ℤ) (j : ℕ → Fin r) (M D n : ℕ → ℕ) (H₀ : ℕ)
    (A₀ : Finset ℤ) (hA₀_sub : A₀ ⊆ Finset.Ico (0 : ℤ) (H₀ : ℤ))
    (hA₀_free : IsLinearEqFree (permEqCoeff u₀) A₀) :
    ∀ k : ℕ, (∀ s < k, 1 ≤ M s) →
      (∀ s < k, (if s = 0 then H₀ else (M (s - 1)) ^ (n (s - 1))) ≤ D s) →
      (∀ s < k, D s ≤ M s) →
      (∀ s < k, ∀ t : Fin r → ℤ, (∀ i, t i ∈ Finset.Ico (0 : ℤ) (D s : ℤ)) →
        |∑ i : Fin r, permEqCoeff (stepSeq u₀ j M s) i * t i| < (M s : ℤ)) →
      ∃ A : Finset ℤ,
        A ⊆ Finset.Ico (0 : ℤ) ((if k = 0 then H₀ else (M (k - 1)) ^ (n (k - 1)) : ℕ) : ℤ) ∧
        IsLinearEqFree (permEqCoeff (stepSeq u₀ j M k)) A ∧
        (#A₀ : ℝ) ^ (∏ s ∈ Finset.range k, n s) ≤ (#A : ℝ)
  | 0, _, _, _, _ => ⟨A₀, hA₀_sub, hA₀_free, by simp⟩
  | k + 1, hM, hHD, hDM, hbd => by
    obtain ⟨Ap, hAp_sub, hAp_free, hAp_card⟩ :=
      exists_lifted_permEqFree_of_chain u₀ j M D n H₀ A₀ hA₀_sub hA₀_free k
        (fun s hs ↦ hM s (Nat.lt_succ_of_lt hs)) (fun s hs ↦ hHD s (Nat.lt_succ_of_lt hs))
        (fun s hs ↦ hDM s (Nat.lt_succ_of_lt hs)) (fun s hs ↦ hbd s (Nat.lt_succ_of_lt hs))
    have hAp_D : Ap ⊆ Finset.Ico (0 : ℤ) (D k : ℤ) := Subset.trans hAp_sub
      (Finset.Ico_subset_Ico_right (by exact_mod_cast hHD k (Nat.lt_succ_self k)))
    refine ⟨baseLift (M k) (n k) Ap,
      by simpa [Nat.succ_sub_one] using baseLift_subset_Ico (hDM k (Nat.lt_succ_self k)) hAp_D,
      isLinearEqFree_baseLift (j k) (hM k (Nat.lt_succ_self k))
        (fun t ht ↦ hbd k (Nat.lt_succ_self k) t (fun i ↦ hAp_D (ht i))) hAp_free (n k), ?_⟩
    rw [card_baseLift (hDM k (Nat.lt_succ_self k)) hAp_D, Finset.prod_range_succ, pow_mul]
    push_cast; exact pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) _) hAp_card (n k)

private theorem density_chain_bound {r : ℕ} (hr : 1 ≤ r) (M D H_tar n : ℕ → ℕ)
    (C cardA₀ : ℝ) (hC : 0 < C)
    (hM_ge2 : ∀ s < r, 2 ≤ M s) (hD_ge2 : ∀ s < r, 2 ≤ D s) (hDM : ∀ s < r, D s ≤ M s)
    (hH_ge2 : ∀ k ≤ r, 2 ≤ H_tar k) (hH_eq : ∀ s < r, H_tar s = D s)
    (hn_def : ∀ s < r, n s = Nat.floor (Real.log (H_tar (s + 1) : ℝ) / Real.log (M s : ℝ)))
    (hA₀ : (D 0 : ℝ) * Real.exp (-C * Real.sqrt (Real.log (D 0 : ℝ))) ≤ cardA₀) :
    let eps : ℕ → ℝ := fun k ↦ C / Real.sqrt (Real.log (D 0 : ℝ)) +
      ∑ s ∈ Finset.range k, (Real.log ((M s : ℝ) / (D s : ℝ)) / Real.log (M s : ℝ) +
        Real.log (M s : ℝ) / Real.log (H_tar (s + 1) : ℝ))
    ∀ k ≤ r, (H_tar k : ℝ) * Real.exp (-eps k * Real.log (H_tar k : ℝ)) ≤
        cardA₀ ^ (∏ s ∈ Finset.range k, n s) := by
  intro eps k; induction k with
  | zero =>
    intro _; simp only [Finset.range_zero, Finset.prod_empty, pow_one, Finset.sum_empty, add_zero,
      hH_eq 0 (by omega), eps]
    have hlog_pos : 0 < Real.log (D 0 : ℝ) :=
      Real.log_pos (by cast_linarith only [hD_ge2 0 (by omega)])
    have hsq : -(C / Real.sqrt (Real.log (D 0 : ℝ))) * Real.log (D 0 : ℝ) =
        -C * Real.sqrt (Real.log (D 0 : ℝ)) := by
      nth_rw 2 [← Real.sq_sqrt hlog_pos.le]
      field_simp [(Real.sqrt_pos.mpr hlog_pos).ne']
    rwa [hsq]
  | succ k ih =>
    intro hk1; have hkr : k < r := by omega
    have hprev := ih (by omega); rw [hH_eq k hkr] at hprev
    have hDk2 : (2 : ℝ) ≤ (D k : ℝ) := by cast_linarith only [hD_ge2 k hkr]
    have hMk2 : (2 : ℝ) ≤ (M k : ℝ) := by cast_linarith only [hM_ge2 k hkr]
    have hHn2 : (2 : ℝ) ≤ (H_tar (k + 1) : ℝ) := by cast_linarith only [hH_ge2 (k + 1) hk1]
    have hlogM_pos : 0 < Real.log (M k : ℝ) := Real.log_pos (by linarith only [hMk2])
    have hlogH_pos : 0 < Real.log (H_tar (k + 1) : ℝ) := Real.log_pos (by linarith only [hHn2])
    have hlogD_le : Real.log (D k : ℝ) ≤ Real.log (M k : ℝ) :=
      Real.log_le_log (by linarith only [hDk2]) (by cast_linarith only [hDM k hkr])
    have heps_nn : 0 ≤ eps k :=
      add_nonneg (div_nonneg hC.le (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun s hs ↦ by
        have hsr : s < r := (Finset.mem_range.mp hs).trans hkr
        exact add_nonneg (div_nonneg (Real.log_nonneg ((one_le_div
          (by cast_linarith only [hD_ge2 s hsr])).mpr (by cast_linarith only [hDM s hsr])))
          (Real.log_pos (by cast_linarith only [hM_ge2 s hsr])).le)
          (div_nonneg (Real.log_pos (by cast_linarith only [hM_ge2 s hsr])).le
            (Real.log_pos (by cast_linarith only [hH_ge2 (s + 1) (by omega)])).le))
    let αk : ℝ := eps k + Real.log ((M k : ℝ) / (D k : ℝ)) / Real.log (M k : ℝ)
    have hαk_nn : 0 ≤ αk := add_nonneg heps_nn (div_nonneg
      (Real.log_nonneg ((one_le_div (by linarith only [hDk2])).mpr
        (by cast_linarith only [hDM k hkr]))) hlogM_pos.le)
    have h1 : (M k : ℝ) * Real.exp (-αk * Real.log (M k : ℝ)) ≤
        cardA₀ ^ (∏ s ∈ Finset.range k, n s) := by
      have heq : (M k : ℝ) * Real.exp (-αk * Real.log (M k : ℝ)) =
          (D k : ℝ) * Real.exp (-eps k * Real.log (M k : ℝ)) := by
        have hlin : -αk * Real.log (M k : ℝ) =
            -eps k * Real.log (M k : ℝ) - Real.log ((M k : ℝ) / (D k : ℝ)) := by
          dsimp only [αk]; field_simp [hlogM_pos.ne']; ring
        rw [hlin, Real.exp_sub, Real.exp_log (div_pos (by linarith) (by linarith))]
        field_simp [show (M k : ℝ) ≠ 0 by linarith, show (D k : ℝ) ≠ 0 by linarith]
      rw [heq]; exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (by linarith)).trans hprev
    have h2 : ((M k : ℝ) ^ (n k)) * Real.exp (-αk * ((n k : ℝ) * Real.log (M k : ℝ))) ≤
        cardA₀ ^ (∏ s ∈ Finset.range (k + 1), n s) := by
      rw [Finset.prod_range_succ, pow_mul]
      have hpow := pow_le_pow_left₀ (by positivity) h1 (n k)
      rw [mul_pow, ← Real.exp_nat_mul] at hpow
      rwa [show (n k : ℝ) * (-αk * Real.log (M k : ℝ)) =
        -αk * ((n k : ℝ) * Real.log (M k : ℝ)) by ring] at hpow
    have hn_log : (n k : ℝ) * Real.log (M k : ℝ) ≤ Real.log (H_tar (k + 1) : ℝ) := by
      rw [hn_def k hkr]
      exact (le_div_iff₀ hlogM_pos).mp (Nat.floor_le (div_nonneg hlogH_pos.le hlogM_pos.le))
    have hH_div : (H_tar (k + 1) : ℝ) / (M k : ℝ) ≤ (M k : ℝ) ^ (n k) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (M k : ℝ))]
      have hmul : Real.log (H_tar (k + 1) : ℝ) ≤ ((n k : ℝ) + 1) * Real.log (M k : ℝ) :=
        (div_le_iff₀ hlogM_pos).mp (by rw [hn_def k hkr]; exact (Nat.lt_floor_add_one _).le)
      calc (H_tar (k + 1) : ℝ) = Real.exp (Real.log (H_tar (k + 1) : ℝ)) :=
            (Real.exp_log (by linarith only [hHn2])).symm
        _ ≤ Real.exp (((n k : ℝ) + 1) * Real.log (M k : ℝ)) := Real.exp_le_exp.mpr hmul
        _ = (M k : ℝ) ^ (n k) * (M k : ℝ) := by
            rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul,
              Real.exp_log (by linarith only [hMk2])]
    refine le_trans ?_ h2
    have hrew : -eps (k + 1) * Real.log (H_tar (k + 1) : ℝ) =
        -αk * Real.log (H_tar (k + 1) : ℝ) - Real.log (M k : ℝ) := by
      dsimp only [eps, αk]; rw [Finset.sum_range_succ]; field_simp [hlogH_pos.ne']; ring
    rw [hrew, Real.exp_sub, Real.exp_log (by linarith)]
    calc (H_tar (k + 1) : ℝ) * (Real.exp (-αk * Real.log (H_tar (k + 1) : ℝ)) / (M k : ℝ))
      = ((H_tar (k + 1) : ℝ) / (M k : ℝ)) * Real.exp (-αk * Real.log (H_tar (k + 1) : ℝ)) := by ring
      _ ≤ ((M k : ℝ) ^ (n k)) * Real.exp (-αk * ((n k : ℝ) * Real.log (M k : ℝ))) :=
        mul_le_mul hH_div (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)

private theorem exists_permEqFree_of_plastic_scales {r H : ℕ} (hr : 3 ≤ r)
    (b : Fin r → ℕ) (π : Equiv.Perm (Fin r)) (C η₀ η₁ η₂ : ℝ) (hC : 0 < C)
    (hBeh : ∀ N : ℕ, 1 ≤ N → ∃ A : Finset ℤ,
      A ⊆ Finset.Ico (0 : ℤ) (N : ℤ) ∧
      IsLinearEqFree (permEqCoeff (fun i : Fin r ↦ (i.val : ℤ) + 1)) A ∧
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (#A : ℝ))
    (hb_ge : ∀ s : Fin r, 2 * r + 2 ≤ b s) (hb_mono : StrictMono b)
    (hstep_sep : ∀ s : Fin (r - 1),
      (2 * r * (b ⟨s.val, Nat.lt_of_lt_pred s.isLt⟩) + 1) *
        (b ⟨s.val, Nat.lt_of_lt_pred s.isLt⟩) ≤
        b ⟨s.val + 1, Nat.add_lt_of_lt_sub s.isLt⟩ - (r + 1))
    (hH_ge : b ⟨r - 1, by omega⟩ ≤ H)
    (hD0_ge : 4 ≤ (b ⟨0, by omega⟩ - (r + 1)) / (2 * r * r + 1))
    (hη₀ : C / Real.sqrt (Real.log (((b ⟨0, by omega⟩ - (r + 1)) / (2 * r * r + 1) : ℕ) : ℝ)) ≤ η₀)
    (hη₁ : ∀ s : Fin r,
      Real.log (4 * (r : ℝ) *
        (if s.val = 0 then (r : ℝ) else (b ⟨s.val - 1, by omega⟩ : ℝ)) + 2) /
        Real.log ((b s - (r + 1) : ℕ) : ℝ) ≤ η₁)
    (hη₂ : ∀ s : Fin r,
      Real.log (b s : ℝ) / Real.log (if hlast : s.val + 1 = r then (H : ℝ)
        else (((b ⟨s.val + 1, by omega⟩ - (r + 1)) / (2 * r * b s + 1) : ℕ) : ℝ)) ≤ η₂) :
    ∃ A : Finset ℤ,
      A ⊆ Finset.Ico (0 : ℤ) (H : ℤ) ∧
      IsLinearEqFree (permEqCoeff (fun i : Fin r ↦ (b (π i) : ℤ))) A ∧
      (H : ℝ) * Real.exp (-(η₀ + (r : ℝ) * (η₁ + η₂)) * Real.log (H : ℝ)) ≤ (#A : ℝ) := by
  let u₀ : Fin r → ℤ := fun i ↦ (i.val : ℤ) + 1
  let j : ℕ → Fin r := fun s ↦ if h : s < r then π.symm ⟨s, h⟩ else ⟨0, by omega⟩
  let M : ℕ → ℕ := fun s ↦ if h : s < r then b ⟨s, h⟩ - ((π.symm ⟨s, h⟩).val + 1) else 1
  let B : ℕ → ℕ := fun s ↦ if s = 0 then r else if h' : s - 1 < r then b ⟨s - 1, h'⟩ else r
  let D : ℕ → ℕ := fun s ↦ M s / (2 * r * B s + 1)
  let H_tar : ℕ → ℕ := fun s ↦ if s < r then D s else H
  have hM_eq : ∀ s (hs : s < r), M s = b ⟨s, hs⟩ - ((π.symm ⟨s, hs⟩).val + 1) :=
    fun s hs ↦ by simp [M, hs]
  have hM_ge_sub : ∀ s (hs : s < r), b ⟨s, hs⟩ - (r + 1) ≤ M s := fun s hs ↦ by
    rw [hM_eq s hs]; have := (π.symm ⟨s, hs⟩).isLt; omega
  have hM_le_b : ∀ s (hs : s < r), M s ≤ b ⟨s, hs⟩ := fun s hs ↦ by rw [hM_eq s hs]; omega
  have hM_ge2 : ∀ s < r, 2 ≤ M s := fun s hs ↦ by
    have := hM_ge_sub s hs; have := hb_ge ⟨s, hs⟩; omega
  have hD0_eq : (b ⟨0, by omega⟩ - (r + 1)) / (2 * r * r + 1) ≤ D 0 := by
    dsimp only [D]; simp only [B, ↓reduceIte]; exact Nat.div_le_div_right (hM_ge_sub 0 (by omega))
  have hD_ge2 : ∀ s < r, 2 ≤ D s := fun s hs ↦ by
    by_cases hs0 : s = 0
    · subst hs0; omega
    · have hs1 : s - 1 < r - 1 := by omega
      have hsep := hstep_sep ⟨s - 1, hs1⟩
      rw [show (⟨(⟨s - 1, hs1⟩ : Fin (r - 1)).val + 1, Nat.add_lt_of_lt_sub hs1⟩ : Fin r) =
        ⟨s, hs⟩ from Fin.ext (by dsimp; omega)] at hsep
      dsimp only [D]; rw [Nat.le_div_iff_mul_le (by omega),
        show B s = b ⟨s - 1, by omega⟩ by simp [B, hs0, show s - 1 < r by omega]]
      have hMs := hM_ge_sub s hs
      have hb2 : 2 ≤ b ⟨s - 1, by omega⟩ := by have := hb_ge ⟨s - 1, by omega⟩; omega
      linarith [Nat.mul_le_mul_left (2 * r * b ⟨s - 1, by omega⟩ + 1) hb2]
  have hDM : ∀ s < r, D s ≤ M s := fun s _ ↦ Nat.div_le_self _ _
  have hM_le_Htar : ∀ s < r, M s ≤ H_tar (s + 1) := fun s hs ↦ by
    by_cases hlast : s + 1 < r
    · simp only [H_tar, hlast, ↓reduceIte]; dsimp only [D]
      rw [Nat.le_div_iff_mul_le (by omega), show B (s + 1) = b ⟨s, hs⟩ by simp [B, hs]]
      have hsep := hstep_sep ⟨s, by omega⟩; have hMs1 := hM_ge_sub (s + 1) hlast
      linarith [Nat.mul_le_mul_right (2 * r * b ⟨s, hs⟩ + 1) (hM_le_b s hs)]
    · simp only [H_tar, hlast, ↓reduceIte]
      have hle := hM_le_b s hs
      have hseq : (⟨s, hs⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hseq] at hle; exact le_trans hle hH_ge
  let n : ℕ → ℕ := fun s ↦ Nat.floor (Real.log (H_tar (s + 1) : ℝ) / Real.log (M s : ℝ))
  have hpow_le : ∀ s < r, (M s) ^ (n s) ≤ H_tar (s + 1) := fun s hs ↦ by
    have hM2 : (2 : ℝ) ≤ (M s : ℝ) := by cast_linarith only [hM_ge2 s hs]
    have hMH : (M s : ℝ) ≤ (H_tar (s + 1) : ℝ) := by cast_linarith only [hM_le_Htar s hs]
    have hlogM_pos : 0 < Real.log (M s : ℝ) := Real.log_pos (by linarith only [hM2])
    have hmul : (n s : ℝ) * Real.log (M s : ℝ) ≤ Real.log (H_tar (s + 1) : ℝ) :=
      (le_div_iff₀ hlogM_pos).mp (Nat.floor_le
        (div_nonneg (Real.log_nonneg (by linarith only [hM2, hMH])) hlogM_pos.le))
    have hR : (((M s) ^ (n s) : ℕ) : ℝ) ≤ (H_tar (s + 1) : ℝ) := by
      push_cast
      calc (M s : ℝ) ^ (n s) = Real.exp ((n s : ℝ) * Real.log (M s : ℝ)) := by
            rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hM2])]
        _ ≤ Real.exp (Real.log (H_tar (s + 1) : ℝ)) := Real.exp_le_exp.mpr hmul
        _ = (H_tar (s + 1) : ℝ) := Real.exp_log (by linarith only [hM2, hMH])
    exact_mod_cast hR
  obtain ⟨A₀, hA₀_sub, hA₀_free, hA₀_card⟩ := hBeh (D 0) (by have := hD_ge2 0 (by omega); omega)
  have hj_inj : ∀ s₁ < r, ∀ s₂ < r, j s₁ = j s₂ → s₁ = s₂ := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    simp only [j, hs₁, hs₂, ↓reduceDIte] at heq; exact congrArg Fin.val (π.symm.injective heq)
  have hstep_bd : ∀ s < r, ∀ i : Fin r, |stepSeq u₀ j M s i| ≤ (B s : ℤ) := fun s hs i ↦ by
    have happ := stepSeq_apply_of_inj u₀ j M hj_inj s (by omega) i
    by_cases hex : ∃ m < s, j m = i
    · obtain ⟨m, hm, hjm⟩ := hex; rw [happ.1 m hm hjm]; have hmr : m < r := by omega
      simp only [j, hmr, ↓reduceDIte] at hjm
      have hbi : i.val + 1 ≤ b ⟨m, hmr⟩ := by have := hb_ge ⟨m, hmr⟩; have := i.isLt; omega
      have hval : u₀ i + (M m : ℤ) = (b ⟨m, hmr⟩ : ℤ) := by
        dsimp only [u₀]; rw [hM_eq m hmr, hjm, Nat.cast_sub hbi]; push_cast; ring
      rw [hval, abs_of_nonneg (Nat.cast_nonneg _),
        show B s = b ⟨s - 1, by omega⟩ by simp [B, show s ≠ 0 by omega, show s - 1 < r by omega]]
      exact_mod_cast hb_mono.monotone (Fin.mk_le_mk.mpr (by omega : m ≤ s - 1))
    · push Not at hex; rw [happ.2 hex]; dsimp only [u₀]; rw [abs_of_nonneg (by positivity)]
      have hi_le : i.val + 1 ≤ r := i.isLt
      by_cases hs0 : s = 0
      · subst hs0; simp only [B, ↓reduceIte]; exact_mod_cast hi_le
      · rw [show B s = b ⟨s - 1, by omega⟩ by simp [B, hs0, show s - 1 < r by omega]]
        have := hb_ge ⟨s - 1, by omega⟩; omega
  obtain ⟨A, hA_sub, hA_free, hA_card⟩ :=
    exists_lifted_permEqFree_of_chain u₀ j M D n (D 0) A₀ hA₀_sub hA₀_free r
      (fun s hs ↦ by have := hM_ge2 s hs; omega)
      (fun s hs ↦ by
        by_cases hs0 : s = 0
        · simp [hs0]
        · simp only [hs0, ↓reduceIte]
          have h1 := hpow_le (s - 1) (by omega)
          rwa [show H_tar (s - 1 + 1) = D s by simp [H_tar, show s - 1 + 1 = s by omega, hs]] at h1)
      hDM (fun s hs t ht ↦ abs_sum_permEqCoeff_lt_of_bound _ (B s) (hstep_bd s hs) (Subset.refl _)
        (by have hmul : (2 * r * B s + 1) * D s ≤ M s := Nat.mul_div_le (M s) (2 * r * B s + 1)
            have : 1 ≤ D s := by have := hD_ge2 s hs; omega
            nlinarith) t ht)
  have hfinal_u : stepSeq u₀ j M r = fun i : Fin r ↦ (b (π i) : ℤ) := by
    funext i; have hjm : j (π i).val = i := by simp [j, (π i).isLt]
    rw [(stepSeq_apply_of_inj u₀ j M hj_inj r le_rfl i).1 (π i).val (π i).isLt hjm]
    have hbi : i.val + 1 ≤ b (π i) := by have := hb_ge (π i); have := i.isLt; omega
    dsimp only [u₀]; rw [hM_eq (π i).val (π i).isLt, Fin.eta, Equiv.symm_apply_apply,
      Nat.cast_sub hbi]; push_cast; ring
  have hA_sub_H : A ⊆ Finset.Ico (0 : ℤ) (H : ℤ) := by
    simp only [show r ≠ 0 by omega, ↓reduceIte] at hA_sub
    have h1 := hpow_le (r - 1) (by omega)
    rw [show H_tar (r - 1 + 1) = H by simp [H_tar, show r - 1 + 1 = r by omega]] at h1
    exact Subset.trans hA_sub (Finset.Ico_subset_Ico_right (by exact_mod_cast h1))
  refine ⟨A, hA_sub_H, by rwa [hfinal_u] at hA_free, ?_⟩
  have hH2 : 2 ≤ H := by have := hb_ge ⟨r - 1, by omega⟩; omega
  have hH_ge2 : ∀ k ≤ r, 2 ≤ H_tar k := fun k hk ↦ by
    by_cases hkr : k < r <;> simp only [H_tar, hkr, ↓reduceIte]
    · exact hD_ge2 k hkr
    · exact hH2
  have hdens := density_chain_bound (by omega : 1 ≤ r) M D H_tar n C (#A₀ : ℝ) hC
    hM_ge2 hD_ge2 hDM hH_ge2 (fun s hs ↦ by simp [H_tar, hs]) (fun _ _ ↦ rfl) hA₀_card r le_rfl
  simp only [H_tar, lt_irrefl, ↓reduceIte] at hdens
  refine le_trans ?_ (le_trans hdens hA_card)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by cast_linarith only [hH2]
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by cast_linarith only [hH2])
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hH_pos.le
  have heps_le : C / Real.sqrt (Real.log (D 0 : ℝ)) +
      ∑ s ∈ Finset.range r, (Real.log ((M s : ℝ) / (D s : ℝ)) / Real.log (M s : ℝ) +
        Real.log (M s : ℝ) / Real.log (H_tar (s + 1) : ℝ)) ≤ η₀ + (r : ℝ) * (η₁ + η₂) := by
    rw [← Fin.sum_univ_eq_sum_range _ r]
    refine add_le_add (le_trans (div_le_div_of_nonneg_left hC.le
      (Real.sqrt_pos.mpr (Real.log_pos (by cast_linarith only [hD0_ge])))
      (Real.sqrt_le_sqrt (Real.log_le_log (by cast_linarith only [hD0_ge])
        (Nat.cast_le.mpr hD0_eq)))) hη₀) ?_
    have hsum_bd : ∑ s : Fin r, (Real.log ((M s.val : ℝ) / (D s.val : ℝ)) / Real.log (M s.val : ℝ) +
        Real.log (M s.val : ℝ) / Real.log (H_tar (s.val + 1) : ℝ)) ≤
        ∑ _s : Fin r, (η₁ + η₂) := Finset.sum_le_sum fun s _ ↦ add_le_add ?_ ?_
    · exact hsum_bd.trans (by simp [mul_add])
    · have hs := s.isLt
      have hMs2 : (2 : ℝ) ≤ (M s.val : ℝ) := by cast_linarith only [hM_ge2 s.val hs]
      have hDs2 : (2 : ℝ) ≤ (D s.val : ℝ) := by cast_linarith only [hD_ge2 s.val hs]
      have hsub2 : (2 : ℝ) ≤ ((b s - (r + 1) : ℕ) : ℝ) := by
        have := hb_ge s; rw [Nat.cast_sub (by omega)]; cast_linarith only [hr, this]
      have hMD : (M s.val : ℝ) / (D s.val : ℝ) ≤ 4 * (r : ℝ) * (B s.val : ℝ) + 2 := by
        have hmod : M s.val < (2 * r * B s.val + 1) * (D s.val + 1) := by
          dsimp only [D]; have := Nat.div_add_mod (M s.val) (2 * r * B s.val + 1)
          have := Nat.mod_lt (M s.val) (by omega : 0 < 2 * r * B s.val + 1); nlinarith
        rw [div_le_iff₀ (by linarith only [hDs2])]
        have hpos : (0 : ℝ) ≤ 2 * (r : ℝ) * (B s.val : ℝ) + 1 := by positivity
        cast_nlinarith only [hmod, hDs2, hpos]
      have hBs_eq : (B s.val : ℝ) =
          if s.val = 0 then (r : ℝ) else (b ⟨s.val - 1, by omega⟩ : ℝ) := by
        by_cases h0 : s.val = 0 <;> simp [B, h0, show s.val - 1 < r by omega]
      have hnum := Real.log_le_log (div_pos (by linarith only [hMs2]) (by linarith only [hDs2])) hMD
      rw [hBs_eq] at hnum
      have hnum_nn : 0 ≤ Real.log (4 * (r : ℝ) *
          (if s.val = 0 then (r : ℝ) else (b ⟨s.val - 1, by omega⟩ : ℝ)) + 2) := by
        refine Real.log_nonneg ?_
        have h0 : (0 : ℝ) ≤ 4 * (r : ℝ) *
            (if s.val = 0 then (r : ℝ) else (b ⟨s.val - 1, by omega⟩ : ℝ)) := by
          split_ifs <;> positivity
        linarith only [h0]
      exact ((div_le_div_of_nonneg_right hnum (Real.log_pos (by linarith only [hMs2])).le).trans
        (div_le_div_of_nonneg_left hnum_nn (Real.log_pos (by linarith only [hsub2]))
          (Real.log_le_log (by linarith only [hsub2])
            (Nat.cast_le.mpr (hM_ge_sub s.val hs))))).trans (hη₁ s)
    · have hs := s.isLt
      have hMs2 : (2 : ℝ) ≤ (M s.val : ℝ) := by cast_linarith only [hM_ge2 s.val hs]
      let target : ℝ := if hlast : s.val + 1 = r then (H : ℝ)
        else (((b ⟨s.val + 1, by omega⟩ - (r + 1)) / (2 * r * b s + 1) : ℕ) : ℝ)
      have htar_ge : target ≤ (H_tar (s.val + 1) : ℝ) := by
        dsimp only [target]; by_cases hlast : s.val + 1 = r
        · simp [H_tar, hlast]
        · have hlt : s.val + 1 < r := by omega
          simp only [hlast, H_tar, hlt, ↓reduceDIte, ↓reduceIte]
          dsimp only [D]; rw [show B (s.val + 1) = b s by simp [B, hs]]
          exact Nat.cast_le.mpr (Nat.div_le_div_right (hM_ge_sub (s.val + 1) hlt))
      have htar2 : (2 : ℝ) ≤ target := by
        dsimp only [target]; by_cases hlast : s.val + 1 = r
        · simp only [hlast, ↓reduceDIte]; exact Nat.cast_le.mpr hH2
        · simp only [hlast, ↓reduceDIte]
          have hsep := hstep_sep ⟨s.val, by omega⟩
          have hb2 : 2 ≤ b s := by have := hb_ge s; omega
          exact Nat.cast_le.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr
            (by linarith [Nat.mul_le_mul_left (2 * r * b s + 1) hb2]))
      have hden_le : Real.log target ≤ Real.log (H_tar (s.val + 1) : ℝ) :=
        Real.log_le_log (by linarith only [htar2]) htar_ge
      have hden_pos : 0 < Real.log target := Real.log_pos (by linarith only [htar2])
      exact ((div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith only [hMs2]) (Nat.cast_le.mpr (hM_le_b s.val hs)))
        (lt_of_lt_of_le hden_pos hden_le).le).trans
        (div_le_div_of_nonneg_left (Real.log_nonneg (by cast_linarith only [hb_ge s]))
          hden_pos hden_le)).trans (hη₂ s)
  nlinarith only [heps_le, hlogH_nn]

private theorem mul_rpow_le_of_ge {x C α k : ℝ} (hC : 0 < C) (hk : 0 < k) (hα₁ : α < 1)
    (hx : (k * C) ^ (1 / (1 - α)) ≤ x) : C * x ^ α ≤ (1 / k) * x := by
  have hkC : 0 < k * C := mul_pos hk hC
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.rpow_pos_of_pos hkC _) hx
  have hpow : k * C ≤ x ^ (1 - α) := by
    have h1 : k * C = ((k * C) ^ (1 / (1 - α))) ^ (1 - α) := by
      rw [← Real.rpow_mul hkC.le, one_div_mul_cancel (by linarith), Real.rpow_one]
    exact h1.le.trans (Real.rpow_le_rpow (Real.rpow_nonneg hkC.le _) hx (by linarith))
  have hmul : k * (C * x ^ α) ≤ x :=
    calc k * (C * x ^ α) = (k * C) * x ^ α := by ring
      _ ≤ x ^ (1 - α) * x ^ α := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx_pos.le _)
      _ = x := by rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hk]; linarith

private theorem rpow_div_self_le {x L c₁ α β δ : ℝ} (hc₁ : 0 < c₁) (hL1 : 1 ≤ L) (hα₁ : α < 1)
    (hδ : δ ≤ β * (1 - α)) (hx : c₁ * L ^ β ≤ x) :
    x ^ α / x ≤ c₁ ^ (-(1 - α)) * L ^ (-δ) := by
  have hL_pos : 0 < L := by linarith
  have hlow_pos : 0 < c₁ * L ^ β := mul_pos hc₁ (Real.rpow_pos_of_pos hL_pos β)
  have hx_pos : 0 < x := lt_of_lt_of_le hlow_pos hx
  calc x ^ α / x = x ^ (α - 1) := by rw [Real.rpow_sub hx_pos, Real.rpow_one]
    _ = (x ^ (1 - α))⁻¹ := by rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hx_pos.le]
    _ ≤ ((c₁ * L ^ β) ^ (1 - α))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hlow_pos _) (Real.rpow_le_rpow hlow_pos.le hx (by linarith))
    _ = c₁ ^ (-(1 - α)) * L ^ (-(β * (1 - α))) := by
        rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hL_pos.le β), ← Real.rpow_mul hL_pos.le,
          mul_inv, Real.rpow_neg hc₁.le, Real.rpow_neg hL_pos.le]
    _ ≤ c₁ ^ (-(1 - α)) * L ^ (-δ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
          (Real.rpow_nonneg hc₁.le _)

private theorem log_ge_quarter_of_mul_le {y q d : ℝ} (hy : 0 < y) (hd : 0 < d)
    (hmul : y ≤ d * q) (hlog_d : Real.log d ≤ (3 / 4 : ℝ) * Real.log y) :
    (1 / 4 : ℝ) * Real.log y ≤ Real.log q :=
  calc (1 / 4 : ℝ) * Real.log y ≤ Real.log y - Real.log d := by linarith
    _ = Real.log (y / d) := (Real.log_div hy.ne' hd.ne').symm
    _ ≤ Real.log q := Real.log_le_log (div_pos hy hd) ((div_le_iff₀' hd).mpr hmul)

private theorem nat_cube_bounds {r x : ℕ} (hr : 3 ≤ r) (hx : 8 * (r + 1) ^ 3 + 16 ≤ x) :
    2 * r + 2 ≤ x ∧ 4 * r ≤ x ∧ 4 * (r * x + 1) ≤ x ^ 2 ∧
      4 * (2 * r * r + 1) ≤ x - (r + 1) ∧ x ≤ 2 * (x - (r + 1)) := by
  have hpow3 : (r + 1) ^ 3 = (r + 1) * (r + 1) * (r + 1) := by ring
  rw [hpow3] at hx
  have hr2 : (r + 1) * (r + 1) ≤ (r + 1) * (r + 1) * (r + 1) := by nlinarith
  have h4 : 4 * (2 * r * r + 1) + (r + 1) ≤ x := by nlinarith
  have h5 : x + 2 * (r + 1) ≤ 2 * x := by nlinarith
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by omega, by omega⟩

private theorem plastic_step_sep {r x y : ℕ} (hr : 3 ≤ r)
    (hx : 8 * (r + 1) ^ 3 + 16 ≤ x) (hy : 8 * (r + 1) ^ 3 + 16 ≤ y)
    (hlog : Real.log (x : ℝ) ≤ (1 / 8 : ℝ) * Real.log (y : ℝ)) :
    (2 * r * x + 1) * x ≤ y - (r + 1) := by
  obtain ⟨hx2r, h4rx, _, _, _⟩ := nat_cube_bounds hr hx
  obtain ⟨hy2r, _, _, _, _⟩ := nat_cube_bounds hr hy
  have hx_pos : (0 : ℝ) < (x : ℝ) := by cast_linarith only [hr, hx2r]
  have hy_pos : (0 : ℝ) < (y : ℝ) := by cast_linarith only [hr, hy2r]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by cast_linarith only [hr]
  have h4rx2_pos : (0 : ℝ) < 4 * (r : ℝ) * (x : ℝ) ^ 2 := by positivity
  have hlog_lhs : Real.log (4 * (r : ℝ) * (x : ℝ) ^ 2) ≤ (1 / 2 : ℝ) * Real.log (y : ℝ) := by
    calc Real.log (4 * (r : ℝ) * (x : ℝ) ^ 2) ≤ Real.log ((x : ℝ) ^ 3) :=
          Real.log_le_log h4rx2_pos (by cast_nlinarith only [h4rx, sq_nonneg (x : ℝ)])
      _ = 3 * Real.log (x : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ (1 / 2 : ℝ) * Real.log (y : ℝ) := by
          linarith only [hlog, Real.log_nonneg (by cast_linarith only [hr, hy2r] : (1 : ℝ) ≤ y)]
  have hlog2 : Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (y : ℝ) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (y : ℝ) := by cast_linarith only [hr, hy2r]
    have := Real.log_le_log (by norm_num) h4; rw [Real.log_pow] at this; norm_num at this
    linarith only [this]
  have h2prod : 2 * (4 * (r : ℝ) * (x : ℝ) ^ 2) ≤ (y : ℝ) := by
    have hlp : Real.log (2 * (4 * (r : ℝ) * (x : ℝ) ^ 2)) ≤ Real.log (y : ℝ) := by
      rw [Real.log_mul two_ne_zero h4rx2_pos.ne']; linarith only [hlog2, hlog_lhs]
    exact (Real.exp_log (by positivity)).symm.trans_le
      ((Real.exp_le_exp.mpr hlp).trans (Real.exp_log hy_pos).le)
  have h2n : 2 * (4 * r * x ^ 2) ≤ y := by
    exact_mod_cast (show ((2 * (4 * r * x ^ 2) : ℕ) : ℝ) ≤ (y : ℝ) by
      push_cast; linarith only [h2prod])
  have h1 : (2 * r * x + 1) * x ≤ 4 * r * x ^ 2 := by nlinarith only [hr, hx2r]
  omega

private theorem div_mul_four_ge {r x y : ℕ} (hx : 1 ≤ x)
    (hq : 2 ≤ (y - (r + 1)) / (2 * r * x + 1)) :
    y ≤ 4 * (r * x + 1) * ((y - (r + 1)) / (2 * r * x + 1)) := by
  have hdiv := Nat.div_add_mod (y - (r + 1)) (2 * r * x + 1)
  have hmod := Nat.mod_lt (y - (r + 1)) (by omega : 0 < 2 * r * x + 1)
  have hrx : r ≤ 2 * r * x := by nlinarith only [hx]
  have hq2 := Nat.mul_le_mul_left (2 * (r * x + 1)) hq
  have hy : y ≤ (y - (r + 1)) + (r + 1) := by omega
  nlinarith only [hdiv, hmod, hrx, hq2, hy]

private theorem plastic_div_log_quarter {r x y : ℕ} (hr : 3 ≤ r)
    (hx : 8 * (r + 1) ^ 3 + 16 ≤ x) (hy : 8 * (r + 1) ^ 3 + 16 ≤ y)
    (hsep : (2 * r * x + 1) * x ≤ y - (r + 1))
    (hlog : Real.log (x : ℝ) ≤ (1 / 8 : ℝ) * Real.log (y : ℝ)) :
    (1 / 4 : ℝ) * Real.log (y : ℝ) ≤ Real.log (((y - (r + 1)) / (2 * r * x + 1) : ℕ) : ℝ) := by
  obtain ⟨hx2r, _, hx_sq, _, _⟩ := nat_cube_bounds hr hx
  obtain ⟨hy2r, _, _, _, _⟩ := nat_cube_bounds hr hy
  have hq : x ≤ (y - (r + 1)) / (2 * r * x + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [hsep])
  have h1 := div_mul_four_ge (by omega : 1 ≤ x) (by omega : 2 ≤ (y - (r + 1)) / (2 * r * x + 1))
  refine log_ge_quarter_of_mul_le (by cast_linarith only [hr, hy2r])
    (by positivity : (0 : ℝ) < 4 * ((r : ℝ) * (x : ℝ) + 1)) (by exact_mod_cast h1) ?_
  calc Real.log (4 * ((r : ℝ) * (x : ℝ) + 1)) ≤ Real.log ((x : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by cast_linarith only [hx_sq])
    _ = 2 * Real.log (x : ℝ) := by rw [Real.log_pow]; norm_num
    _ ≤ (3 / 4 : ℝ) * Real.log (y : ℝ) := by
        linarith only [hlog, Real.log_nonneg (by cast_linarith only [hr, hy2r] : (1 : ℝ) ≤ y)]

private theorem plastic_D0_log_quarter {r b0 : ℕ} (hr : 3 ≤ r)
    (hbig : 8 * (r + 1) ^ 3 + 16 ≤ b0)
    (hB0_log : 4 * Real.log (8 * ((r : ℝ) + 1) ^ 3 + 16) + 16 ≤ Real.log (b0 : ℝ)) :
    (1 / 4 : ℝ) * Real.log (b0 : ℝ) ≤ Real.log (((b0 - (r + 1)) / (2 * r * r + 1) : ℕ) : ℝ) := by
  obtain ⟨h0_2r, _, _, h0_4, _⟩ := nat_cube_bounds hr hbig
  have hq4 : 4 ≤ (b0 - (r + 1)) / (2 * r * r + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr h0_4
  have h1 := div_mul_four_ge (by omega : 1 ≤ r) (by omega : 2 ≤ (b0 - (r + 1)) / (2 * r * r + 1))
  refine log_ge_quarter_of_mul_le (by cast_linarith only [hr, h0_2r])
    (by positivity : (0 : ℝ) < 4 * ((r : ℝ) * (r : ℝ) + 1)) (by exact_mod_cast h1) ?_
  have hle := Real.log_le_log (by positivity : (0 : ℝ) < 4 * ((r : ℝ) * (r : ℝ) + 1))
    (show 4 * ((r : ℝ) * (r : ℝ) + 1) ≤ 8 * ((r : ℝ) + 1) ^ 3 + 16 by nlinarith)
  have hlog_nn := Real.log_nonneg (x := 8 * ((r : ℝ) + 1) ^ 3 + 16)
    (by linarith only [show (0 : ℝ) ≤ 8 * ((r : ℝ) + 1) ^ 3 by positivity])
  linarith only [hle, hlog_nn, hB0_log]

private theorem plastic_eta0_bound {C c₁ L B0 β δ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁) (hL : 4 ≤ L)
    (hδ : δ ≤ β / 2) (hlow : (1 / 4 : ℝ) * (c₁ * L ^ β) ≤ B0) :
    C / Real.sqrt B0 ≤ (2 * C / Real.sqrt c₁) * L ^ (-δ) := by
  have hL_pos : 0 < L := by linarith
  have hpos_low : 0 < (1 / 4 : ℝ) * (c₁ * L ^ β) :=
    mul_pos (by norm_num) (mul_pos hc₁ (Real.rpow_pos_of_pos hL_pos β))
  have hsq : Real.sqrt ((1 / 4 : ℝ) * (c₁ * L ^ β)) = (1 / 2 : ℝ) * Real.sqrt c₁ * L ^ (β / 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hc₁.le,
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_eq_rpow (L ^ β), ← Real.rpow_mul hL_pos.le, mul_assoc,
      show β * (1 / 2 : ℝ) = β / 2 by ring]
  calc C / Real.sqrt B0 ≤ C / Real.sqrt ((1 / 4 : ℝ) * (c₁ * L ^ β)) :=
        div_le_div_of_nonneg_left hC.le (Real.sqrt_pos.mpr hpos_low) (Real.sqrt_le_sqrt hlow)
    _ = (2 * C / Real.sqrt c₁) * L ^ (-(β / 2)) := by
        rw [hsq, Real.rpow_neg hL_pos.le]
        field_simp [(Real.sqrt_pos.mpr hc₁).ne', (Real.rpow_pos_of_pos hL_pos (β / 2)).ne']
    _ ≤ (2 * C / Real.sqrt c₁) * L ^ (-δ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)

/-- **Plastic permutation equations theorem**: for fixed `r ≥ 3` and any `(α, β)`-plastic family
`b : ℕ → Fin r → ℕ` with respect to `h : ℕ → ℕ`, there exist constants `0 < γ < 1` and `K > 0`
such that eventually for all `n` and every permutation `π : Equiv.Perm (Fin r)`, there is an
`L(b n ∘ π)`-free subset `A ⊆ Finset.Ico (0 : ℤ) (h n)` satisfying
`(h n : ℝ) * exp (-K * (log (h n)) ^ γ) ≤ #A`. -/
theorem exists_plastic_permEqFree {r : ℕ} (hr : 3 ≤ r) {α β : ℝ}
    {b : ℕ → Fin r → ℕ} {h : ℕ → ℕ} (hpl : IsPlasticFamily b h α β) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in Filter.atTop,
      ∀ π : Equiv.Perm (Fin r),
        ∃ A : Finset ℤ,
          A ⊆ Finset.Ico (0 : ℤ) (h n : ℤ) ∧
          IsLinearEqFree (permEqCoeff (fun i : Fin r ↦ (b n (π i) : ℤ))) A ∧
          (h n : ℝ) * Real.exp (-K * (Real.log (h n : ℝ)) ^ γ) ≤ (#A : ℝ) := by
  obtain ⟨_, hβ₀, hβα, hα₁, hh_tend, hpos_mono, ⟨c₁, hc₁, hb0_ev⟩, ⟨c₂, hc₂, hbr_ev⟩, hstep_all⟩ :=
    hpl
  obtain ⟨C_beh, hC_beh, hBeh⟩ := exists_behrend_canonical_permEqFree (r := r) hr
  choose C_i hC_i hstep_ev using hstep_all
  let C_step : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, by omega⟩, mem_univ _⟩ C_i)
  have hC_step_ge1 : 1 ≤ C_step := le_max_left _ _
  have hstep_unif : ∀ᶠ n in Filter.atTop, ∀ i : Fin (r - 1),
      Real.log (b n ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : ℝ) ≤
        C_step * (Real.log (b n ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℝ)) ^ α := by
    filter_upwards [Filter.eventually_all.mpr hstep_ev, hpos_mono] with n hn hpm i
    exact (hn i).trans (mul_le_mul_of_nonneg_right
      ((Finset.le_sup' C_i (mem_univ i)).trans (le_max_right _ _))
      (Real.rpow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (hpm.left _))) α))
  let δ : ℝ := min (β / 2) (β * (1 - α))
  have hδ_pos : 0 < δ := lt_min (by linarith) (mul_pos hβ₀ (by linarith))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let γ : ℝ := 1 - δ
  have hL_tend : Filter.Tendsto (fun n ↦ Real.log (h n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hh_tend
  have hlogb0_tend : Filter.Tendsto (fun n ↦ Real.log (b n ⟨0, by omega⟩ : ℝ))
      Filter.atTop Filter.atTop := Filter.tendsto_atTop_mono' Filter.atTop hb0_ev
    (Filter.Tendsto.const_mul_atTop hc₁ ((tendsto_rpow_atTop hβ₀).comp hL_tend))
  let η₀c : ℝ := 2 * C_beh / Real.sqrt c₁
  let η₁c : ℝ := 8 * C_step / c₁ ^ (1 - α) + 4 / c₁
  let η₂c : ℝ := 4 * C_step / c₁ ^ (1 - α) + c₂
  let K : ℝ := η₀c + (r : ℝ) * (η₁c + η₂c)
  have hc1_rpow : 0 < c₁ ^ (1 - α) := Real.rpow_pos_of_pos hc₁ _
  have hK_pos : 0 < K := by
    have : 0 < η₀c := div_pos (by linarith) (Real.sqrt_pos.mpr hc₁)
    have : 0 ≤ (r : ℝ) * (η₁c + η₂c) := by dsimp only [η₁c, η₂c]; positivity
    dsimp only [K]; linarith
  refine ⟨γ, by dsimp only [γ]; linarith, by dsimp only [γ]; linarith, K, hK_pos, ?_⟩
  have hB0_large : ∀ᶠ n in Filter.atTop, 4 * Real.log (8 * ((r : ℝ) + 1) ^ 3 + 16) +
      (8 * C_step) ^ (1 / (1 - α)) + 16 ≤ Real.log (b n ⟨0, by omega⟩ : ℝ) :=
    hlogb0_tend.eventually_ge_atTop _
  have hL_large : ∀ᶠ n in Filter.atTop, max 4 ((4 * c₂) ^ (1 / (1 - α))) ≤ Real.log (h n : ℝ) :=
    hL_tend.eventually_ge_atTop _
  have hL_rpow : ∀ᶠ n in Filter.atTop,
      max 1 (Real.log (4 * (r : ℝ) * (r : ℝ) + 2)) ≤ (Real.log (h n : ℝ)) ^ (β - δ) :=
    ((tendsto_rpow_atTop (show 0 < β - δ by
      have : δ ≤ β / 2 := min_le_left _ _; linarith)).comp hL_tend).eventually_ge_atTop _
  filter_upwards [hpos_mono, hb0_ev, hbr_ev, hstep_unif, hB0_large, hL_large, hL_rpow]
    with n hpm hb0n hbrn hstepn hB0L hLL hLrpow
  have hL_ge4 : 4 ≤ Real.log (h n : ℝ) := le_trans (le_max_left _ _) hLL
  have hL_pos : 0 < Real.log (h n : ℝ) := by linarith
  have hge_b0 : ∀ s : Fin r, Real.log (b n ⟨0, by omega⟩ : ℝ) ≤ Real.log (b n s : ℝ) := fun s ↦
    Real.log_le_log (Nat.cast_pos.mpr (hpm.left _))
      (Nat.cast_le.mpr (hpm.right.monotone (Fin.mk_le_mk.mpr (Nat.zero_le s.val))))
  have h8r_nn : (0 : ℝ) ≤ 8 * ((r : ℝ) + 1) ^ 3 := by positivity
  have hlog8r_nn : 0 ≤ Real.log (8 * ((r : ℝ) + 1) ^ 3 + 16) :=
    Real.log_nonneg (by linarith only [h8r_nn])
  have hB0_ge_Cstep : (8 * C_step) ^ (1 / (1 - α)) ≤ Real.log (b n ⟨0, by omega⟩ : ℝ) := by
    linarith only [hB0L, hlog8r_nn]
  have hB0_ge_log : 4 * Real.log (8 * ((r : ℝ) + 1) ^ 3 + 16) + 16 ≤
      Real.log (b n ⟨0, by omega⟩ : ℝ) := by
    have hnn : 0 ≤ (8 * C_step) ^ (1 / (1 - α)) :=
      Real.rpow_nonneg (by linarith only [hC_step_ge1]) _
    linarith only [hB0L, hnn]
  have hb_big : ∀ s : Fin r, 8 * (r + 1) ^ 3 + 16 ≤ b n s := fun s ↦ by
    have hR : 8 * ((r : ℝ) + 1) ^ 3 + 16 ≤ (b n s : ℝ) :=
      (Real.exp_log (by positivity)).symm.trans_le ((Real.exp_le_exp.mpr
        (le_trans (by linarith only [hB0_ge_log, hlog8r_nn]) (hge_b0 s))).trans
        (Real.exp_log (Nat.cast_pos.mpr (hpm.left s))).le)
    exact_mod_cast hR
  have hb_ge : ∀ s : Fin r, 2 * r + 2 ≤ b n s := fun s ↦ (nat_cube_bounds hr (hb_big s)).left
  have hD0_ge : 4 ≤ (b n ⟨0, by omega⟩ - (r + 1)) / (2 * r * r + 1) := by
    obtain ⟨_, _, _, h0_4, _⟩ := nat_cube_bounds hr (hb_big ⟨0, by omega⟩)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h0_4
  have hstep_ratio : ∀ i : Fin (r - 1),
      Real.log (b n ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : ℝ) ≤
        (1 / 8 : ℝ) * Real.log (b n ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : ℝ) := fun i ↦
    (hstepn i).trans (mul_rpow_le_of_ge (by linarith only [hC_step_ge1]) (by norm_num) hα₁
      (le_trans hB0_ge_Cstep (hge_b0 _)))
  have hstep_sep : ∀ s : Fin (r - 1),
      (2 * r * (b n ⟨s.val, Nat.lt_of_lt_pred s.isLt⟩) + 1) *
        (b n ⟨s.val, Nat.lt_of_lt_pred s.isLt⟩) ≤
        b n ⟨s.val + 1, Nat.add_lt_of_lt_sub s.isLt⟩ - (r + 1) := fun s ↦
    plastic_step_sep hr (hb_big _) (hb_big _) (hstep_ratio s)
  have hH_ge : b n ⟨r - 1, by omega⟩ ≤ h n := by
    have hbr_le := hbrn.trans (mul_rpow_le_of_ge hc₂ (by norm_num) hα₁
      (le_trans (le_max_right _ _) hLL))
    have hH_pos : (0 : ℝ) < (h n : ℝ) := by
      by_contra h0
      have h0' : (h n : ℝ) = 0 := by cast_linarith only [h0]
      rw [h0', Real.log_zero] at hL_ge4; linarith only [hL_ge4]
    have hbr_pos : (0 : ℝ) < (b n ⟨r - 1, by omega⟩ : ℝ) := Nat.cast_pos.mpr (hpm.left _)
    have hR : (b n ⟨r - 1, by omega⟩ : ℝ) ≤ (h n : ℝ) := (Real.exp_log hbr_pos).symm.trans_le
      ((Real.exp_le_exp.mpr (by linarith only [hbr_le, hL_ge4])).trans (Real.exp_log hH_pos).le)
    exact_mod_cast hR
  have hlog_sub_ge : ∀ s : Fin r, (1 / 4 : ℝ) * Real.log (b n s : ℝ) ≤
      Real.log ((b n s - (r + 1) : ℕ) : ℝ) := fun s ↦ by
    obtain ⟨hs2r, _, _, _, hsub2⟩ := nat_cube_bounds hr (hb_big s)
    refine log_ge_quarter_of_mul_le (Nat.cast_pos.mpr (hpm.left s)) two_pos
      (by exact_mod_cast hsub2) ?_
    have h4 : (2 : ℝ) ^ 2 ≤ (b n s : ℝ) := by cast_linarith only [hr, hs2r]
    have h2l := Real.log_le_log (by norm_num) h4; rw [Real.log_pow] at h2l; norm_num at h2l
    linarith only [h2l, Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have hlog_D0_ge := plastic_D0_log_quarter hr (hb_big ⟨0, by omega⟩) hB0_ge_log
  have hL_rpow_nn : 0 ≤ (Real.log (h n : ℝ)) ^ (-δ) := Real.rpow_nonneg hL_pos.le _
  have hη₀ : C_beh / Real.sqrt (Real.log (((b n ⟨0, by omega⟩ - (r + 1)) /
      (2 * r * r + 1) : ℕ) : ℝ)) ≤ η₀c * (Real.log (h n : ℝ)) ^ (-δ) :=
    plastic_eta0_bound hC_beh hc₁ hL_ge4 (min_le_left _ _) (by linarith only [hb0n, hlog_D0_ge])
  have hstep_div : ∀ {N D b k : ℝ}, 0 ≤ k → 0 ≤ N →
      N ≤ k * (C_step * b ^ α) → (1 / 4 : ℝ) * b ≤ D → c₁ * (Real.log (h n : ℝ)) ^ β ≤ b →
      N / D ≤ (4 * k * C_step / c₁ ^ (1 - α)) * (Real.log (h n : ℝ)) ^ (-δ) :=
    fun {N D b k} hk hN hNle hDge hblb ↦ by
      have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos hL_pos β)) hblb
      calc N / D ≤ (k * (C_step * b ^ α)) / ((1 / 4 : ℝ) * b) :=
            (div_le_div_of_nonneg_left hN (by positivity) hDge).trans
              (div_le_div_of_nonneg_right hNle (by positivity))
        _ = 4 * k * C_step * (b ^ α / b) := by ring
        _ ≤ 4 * k * C_step * (c₁ ^ (-(1 - α)) * (Real.log (h n : ℝ)) ^ (-δ)) :=
            mul_le_mul_of_nonneg_left (rpow_div_self_le hc₁ (by linarith only [hL_ge4]) hα₁
              (min_le_right _ _) hblb) (by nlinarith only [hk, hC_step_ge1])
        _ = (4 * k * C_step / c₁ ^ (1 - α)) * (Real.log (h n : ℝ)) ^ (-δ) := by
            rw [Real.rpow_neg hc₁.le, div_eq_mul_inv]; ring
  have hη₁ : ∀ s : Fin r, Real.log (4 * (r : ℝ) *
      (if s.val = 0 then (r : ℝ) else (b n ⟨s.val - 1, by omega⟩ : ℝ)) + 2) /
      Real.log ((b n s - (r + 1) : ℕ) : ℝ) ≤ η₁c * (Real.log (h n : ℝ)) ^ (-δ) := fun s ↦ by
    by_cases h0 : s.val = 0
    · simp only [h0, ↓reduceIte]; rw [show s = ⟨0, by omega⟩ from Fin.ext h0]
      have hnum_nn : 0 ≤ Real.log (4 * (r : ℝ) * (r : ℝ) + 2) :=
        Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ 4 * (r : ℝ) * (r : ℝ) by positivity])
      have h1 : Real.log (4 * (r : ℝ) * (r : ℝ) + 2) /
          Real.log ((b n ⟨0, by omega⟩ - (r + 1) : ℕ) : ℝ) ≤
          (4 / c₁) * (Real.log (h n : ℝ)) ^ (-δ) :=
        calc _ ≤ (Real.log (h n : ℝ)) ^ (β - δ) /
              ((1 / 4 : ℝ) * (c₁ * (Real.log (h n : ℝ)) ^ β)) :=
              (div_le_div_of_nonneg_left hnum_nn (by positivity)
                (by linarith only [hb0n, hlog_sub_ge ⟨0, by omega⟩])).trans
                (div_le_div_of_nonneg_right (le_trans (le_max_right _ _) hLrpow) (by positivity))
          _ = (4 / c₁) * (Real.log (h n : ℝ)) ^ (-δ) := by
              rw [show β - δ = β + (-δ) by ring, Real.rpow_add hL_pos]
              field_simp [hc₁.ne', (Real.rpow_pos_of_pos hL_pos β).ne']
      dsimp only [η₁c]
      linarith only [h1, show 0 ≤ 8 * C_step / c₁ ^ (1 - α) * (Real.log (h n : ℝ)) ^ (-δ) by
        positivity]
    · simp only [h0, ↓reduceIte]; let sp : Fin r := ⟨s.val - 1, by omega⟩
      have h4r : 4 * (r : ℝ) * (b n sp : ℝ) + 2 ≤ (b n sp : ℝ) ^ 2 := by
        obtain ⟨_, _, hsp_sq, _, _⟩ := nat_cube_bounds hr (hb_big sp)
        cast_linarith only [hsp_sq]
      have hln : Real.log (4 * (r : ℝ) * (b n sp : ℝ) + 2) ≤ 2 * Real.log (b n sp : ℝ) :=
        (Real.log_le_log (by positivity) h4r).trans (by rw [Real.log_pow]; norm_num)
      have hst : Real.log (b n sp : ℝ) ≤ C_step * (Real.log (b n s : ℝ)) ^ α := by
        have h' := hstepn ⟨s.val - 1, by omega⟩
        rwa [show (⟨s.val - 1 + 1, Nat.add_lt_of_lt_sub (by omega : s.val - 1 < r - 1)⟩ : Fin r) =
          s from Fin.ext (by dsimp; omega)] at h'
      have hnum_nn : 0 ≤ Real.log (4 * (r : ℝ) * (b n sp : ℝ) + 2) :=
        Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ 4 * (r : ℝ) * (b n sp : ℝ) by positivity])
      have hmain := hstep_div (k := 2) zero_le_two hnum_nn (by linarith only [hln, hst])
        (hlog_sub_ge s) (le_trans hb0n (hge_b0 s))
      dsimp only [η₁c]
      linarith only [hmain, show 0 ≤ (4 / c₁) * (Real.log (h n : ℝ)) ^ (-δ) by positivity]
  have hη₂ : ∀ s : Fin r, Real.log (b n s : ℝ) / Real.log (if hlast : s.val + 1 = r then (h n : ℝ)
      else (((b n ⟨s.val + 1, by omega⟩ - (r + 1)) / (2 * r * b n s + 1) : ℕ) : ℝ)) ≤
      η₂c * (Real.log (h n : ℝ)) ^ (-δ) := fun s ↦ by
    by_cases hlast : s.val + 1 = r
    · simp only [hlast, ↓reduceDIte]; rw [show s = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      have hδ1 : δ ≤ 1 - α := le_trans (min_le_right _ _) (by nlinarith only [hβ₀, hβα, hα₁])
      have h1 : Real.log (b n ⟨r - 1, by omega⟩ : ℝ) / Real.log (h n : ℝ) ≤
          c₂ * (Real.log (h n : ℝ)) ^ (-δ) :=
        calc _ ≤ (c₂ * (Real.log (h n : ℝ)) ^ α) / Real.log (h n : ℝ) :=
              div_le_div_of_nonneg_right hbrn hL_pos.le
          _ = c₂ * (Real.log (h n : ℝ)) ^ (-(1 - α)) := by
              rw [mul_div_assoc, show -(1 - α) = α - 1 by ring, Real.rpow_sub hL_pos, Real.rpow_one]
          _ ≤ c₂ * (Real.log (h n : ℝ)) ^ (-δ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge4])
                (by linarith only [hδ1])) hc₂.le
      dsimp only [η₂c]
      linarith only [h1, show 0 ≤ 4 * C_step / c₁ ^ (1 - α) * (Real.log (h n : ℝ)) ^ (-δ) by
        positivity]
    · simp only [hlast, ↓reduceDIte]; let sn : Fin r := ⟨s.val + 1, by omega⟩
      have hmain := hstep_div (k := 1) zero_le_one
        (Real.log_nonneg (Nat.one_le_cast.mpr (hpm.left _)))
        (by simpa [one_mul] using hstepn ⟨s.val, by omega⟩)
        (plastic_div_log_quarter hr (hb_big _) (hb_big _)
          (hstep_sep ⟨s.val, by omega⟩) (hstep_ratio ⟨s.val, by omega⟩))
        (le_trans hb0n (hge_b0 sn))
      dsimp only [η₂c]
      linarith only [hmain, show 0 ≤ c₂ * (Real.log (h n : ℝ)) ^ (-δ) by positivity]
  intro π
  obtain ⟨A, hA_sub, hA_free, hA_card⟩ := exists_permEqFree_of_plastic_scales hr (b n) π C_beh
    (η₀c * (Real.log (h n : ℝ)) ^ (-δ)) (η₁c * (Real.log (h n : ℝ)) ^ (-δ))
    (η₂c * (Real.log (h n : ℝ)) ^ (-δ)) hC_beh hBeh hb_ge hpm.right hstep_sep hH_ge hD0_ge
    hη₀ hη₁ hη₂
  refine ⟨A, hA_sub, hA_free, ?_⟩
  have hexp_eq : -(η₀c * (Real.log (h n : ℝ)) ^ (-δ) +
      (r : ℝ) * (η₁c * (Real.log (h n : ℝ)) ^ (-δ) + η₂c * (Real.log (h n : ℝ)) ^ (-δ))) *
      Real.log (h n : ℝ) = -K * (Real.log (h n : ℝ)) ^ γ := by
    have hrpow : (Real.log (h n : ℝ)) ^ (-δ) * Real.log (h n : ℝ) = (Real.log (h n : ℝ)) ^ γ := by
      nth_rw 2 [← Real.rpow_one (Real.log (h n : ℝ))]
      rw [← Real.rpow_add hL_pos]; dsimp only [γ]; ring_nf
    dsimp only [K]; rw [← hrpow]; ring
  rwa [hexp_eq] at hA_card

/-- Specialization of `exists_plastic_permEqFree` to the identity interval length `h n = n`. -/
theorem exists_plastic_permEqFree_id {r : ℕ} (hr : 3 ≤ r) {α β : ℝ}
    {b : ℕ → Fin r → ℕ} (hpl : IsPlasticSetFamily b α β) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ (h : ℕ) in Filter.atTop,
      ∀ π : Equiv.Perm (Fin r),
        ∃ A : Finset ℤ,
          A ⊆ Finset.Ico (0 : ℤ) (h : ℤ) ∧
          IsLinearEqFree (permEqCoeff (fun i : Fin r ↦ (b h (π i) : ℤ))) A ∧
          (h : ℝ) * Real.exp (-K * (Real.log (h : ℝ)) ^ γ) ≤ (#A : ℝ) :=
  exists_plastic_permEqFree hr hpl

end PlasticFamilies

end Finset
