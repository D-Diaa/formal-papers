module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
import PaperLib.GroupTheory.Perm.CycleGeneration
import Mathlib.GroupTheory.Perm.Closure

/-!
# Prefix Reversals, Cubic Pancake Graphs, and Hamiltonicity Conjectures

This module develops the permutation-group and Cayley-graph foundations of prefix reversals on
`Fin n`, $3$-regular cubic pancake Cayley graphs, and the Hamiltonicity conjectures of
Lovász (1970) and Sawada–Williams (2016). A $0$-indexed element `x : Fin n` corresponds to
$1$-indexed stack position `x.val + 1 ∈ {1, ..., n}` from the top of an $n$-element stack, and
`Equiv.Perm.prefixReversal n k` reverses the top `k` positions whenever `k ≤ n` (defaulting to `1`
when `k > n`).

## Main declarations

* `Equiv.Perm.prefixReversal`, `Equiv.Perm.involutive_prefixReversal`,
  `Equiv.Perm.prefixReversal_ne_one`, `Equiv.Perm.prefixReversal_injOn`,
  `Equiv.Perm.prefixReversal_two_eq_swap`, `Equiv.Perm.prefixReversal_three_eq_swap`,
  `Equiv.Perm.prefixReversal_self_mul_sub_one`, `Equiv.Perm.prefixReversal_sub_one_mul_self`,
  `Equiv.Perm.card_support_prefixReversal`, `Equiv.Perm.sign_prefixReversal`,
  `Equiv.Perm.prefixReversal_mem_alternatingGroup_iff`,
  `Equiv.Perm.closure_prefixReversal_n_sub_one_two_eq_top`,
  `Equiv.Perm.closure_prefixReversal_n_sub_one_n_sub_two_eq_top`,
  `Equiv.Perm.closure_prefixReversal_Icc_eq_top`: prefix reversal algebra, swaps, cyclic-shift
  products, support size, sign, and symmetric-group generation (including the Big-3 generating
  triple `{r_n, r_{n-1}, r_{n-2}}`).
* `SimpleGraph.cubicPancakeGraph`, `SimpleGraph.connected_cubicPancakeGraph_iff`,
  `SimpleGraph.connected_cubicPancakeGraph_sub_one_two`,
  `SimpleGraph.connected_cubicPancakeGraph_sub_one_sub_two`,
  `SimpleGraph.isRegularOfDegree_cubicPancakeGraph`: cubic pancake Cayley graphs, connectedness,
  and degree-`3` regularity.
* `Equiv.Perm.closure_prefixReversal_triple_lt_top_of_lt`,
  `Equiv.Perm.closure_prefixReversal_triple_lt_top_of_le_half`,
  `Equiv.Perm.closure_prefixReversal_triple_lt_top_of_odd`,
  `Equiv.Perm.closure_prefixReversal_triple_le_alternatingGroup_of_mod_four`,
  `Equiv.Perm.closure_prefixReversal_triple_lt_top_of_mod_four`,
  `Equiv.Perm.closure_prefixReversal_lt_top_of_dvd`,
  `Equiv.Perm.closure_prefixReversal_triple_lt_top_of_gcd_gt_one`,
  `Equiv.Perm.closure_prefixReversal_triple_lt_top_of_even`,
  `Equiv.Perm.closure_prefixReversal_triple_lt_top_of_even_odd_odd`: Bass–Sudborough combinatorial
  necessary conditions and concrete low-degree witnesses on `Fin 4`, `Fin 5`, and `Fin 6`.
* `SimpleGraph.LovaszCayleyHamiltonianConjecture`,
  `SimpleGraph.SawadaWilliamsBigThreeConjecture`,
  `SimpleGraph.lovaszCayleyHamiltonianConjecture_imp_sawadaWilliamsBigThreeConjecture`:
  Lovász's Cayley graph Hamiltonicity conjecture (L. Lovász, 1970), the Sawada–Williams Big-3
  pancake Hamiltonicity conjecture (J. Sawada and A. Williams, *Theor. Comput. Sci.* 609 (2016),
  60–75), and their implication.
-/

public section

namespace Equiv.Perm

/-! ### 1. Prefix Reversals and Their Algebraic Structure -/

/-- The `k`-prefix reversal permutation on `Fin n`: if `k ≤ n`, it reverses `{0, ..., k - 1}` via
`x ↦ k - 1 - x` and fixes all `x` with `k ≤ x.val`; if `n < k`, it is `1`. -/
def prefixReversal (n k : ℕ) : Equiv.Perm (Fin n) where
  toFun x := if h : k ≤ n ∧ x.val < k then ⟨k - 1 - x.val, by omega⟩ else x
  invFun x := if h : k ≤ n ∧ x.val < k then ⟨k - 1 - x.val, by omega⟩ else x
  left_inv x := by
    dsimp only; split_ifs with h₁ h₂
    · ext; dsimp; omega
    · exact absurd ⟨h₁.1, by dsimp; omega⟩ h₂
    · omega
  right_inv x := by
    dsimp only; split_ifs with h₁ h₂
    · ext; dsimp; omega
    · exact absurd ⟨h₁.1, by dsimp; omega⟩ h₂
    · rfl

/-- Pointwise definitional unfolding of `Equiv.Perm.prefixReversal`. -/
theorem prefixReversal_def (n k : ℕ) (x : Fin n) :
    prefixReversal n k x = if h : k ≤ n ∧ x.val < k then ⟨k - 1 - x.val, by omega⟩ else x := by
  rfl

/-- On indices `x` below `k` (`k ≤ n`), `prefixReversal n k` maps `x` to `⟨k - 1 - x.val, _⟩`. -/
theorem prefixReversal_apply_of_lt {n k : ℕ} (hk : k ≤ n) {x : Fin n} (hx : x.val < k) :
    prefixReversal n k x = ⟨k - 1 - x.val, by omega⟩ := by simp [prefixReversal_def, hk, hx]

@[simp, grind =]
theorem val_prefixReversal_apply_of_lt {n k : ℕ} (hk : k ≤ n) {x : Fin n} (hx : x.val < k) :
    (prefixReversal n k x).val = k - 1 - x.val := by rw [prefixReversal_apply_of_lt hk hx]

@[simp, grind =]
theorem prefixReversal_apply_of_le {n k : ℕ} {x : Fin n} (hx : k ≤ x.val) :
    prefixReversal n k x = x := by
  rw [prefixReversal_def]; split_ifs with h
  · omega
  · rfl

@[simp, grind =]
theorem prefixReversal_zero (n : ℕ) : prefixReversal n 0 = 1 := by ext x; simp

@[simp, grind =]
theorem prefixReversal_one (n : ℕ) : prefixReversal n 1 = 1 := by
  ext x; by_cases hx : x.val < 1
  · rw [val_prefixReversal_apply_of_lt (by omega) hx]; simp; omega
  · rw [prefixReversal_apply_of_le (by omega), one_apply]

/-- When `n < k`, `prefixReversal n k` acts as the identity permutation. -/
theorem prefixReversal_of_gt {n k : ℕ} (h : n < k) : prefixReversal n k = 1 := by
  ext x; rw [prefixReversal_def]; split_ifs with hk
  · omega
  · rfl

@[simp, grind =]
theorem prefixReversal_self (n : ℕ) : prefixReversal n n = Fin.revPerm := by
  ext x; rw [val_prefixReversal_apply_of_lt le_rfl x.isLt, Fin.revPerm_apply, Fin.val_rev]; omega

/-- Every prefix reversal `prefixReversal n k` is an involution on `Fin n`. -/
theorem involutive_prefixReversal (n k : ℕ) : Function.Involutive (prefixReversal n k) :=
  fun x ↦ (prefixReversal n k).left_inv x

@[simp, grind =]
theorem prefixReversal_mul_self (n k : ℕ) : prefixReversal n k * prefixReversal n k = 1 := by
  ext x; exact congrArg Fin.val (involutive_prefixReversal n k x)

@[simp, grind =]
theorem prefixReversal_sq (n k : ℕ) : prefixReversal n k ^ 2 = 1 := by
  rw [sq, prefixReversal_mul_self]

@[simp, grind =]
theorem prefixReversal_inv (n k : ℕ) : (prefixReversal n k)⁻¹ = prefixReversal n k :=
  inv_eq_iff_mul_eq_one.mpr (prefixReversal_mul_self n k)

@[simp, grind =]
theorem prefixReversal_symm (n k : ℕ) : (prefixReversal n k).symm = prefixReversal n k := by
  rfl

/-- Every prefix reversal of length `k` with `2 ≤ k ≤ n` is nontrivial. -/
theorem prefixReversal_ne_one {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    prefixReversal n k ≠ 1 := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩).val) h
  rw [val_prefixReversal_apply_of_lt hkn (by dsimp; omega), one_apply] at h0
  dsimp at h0; omega

/-- The family `k ↦ prefixReversal n k` is injective on the integer interval `Set.Icc 2 n`. -/
theorem prefixReversal_injOn (n : ℕ) : Set.InjOn (prefixReversal n) (Set.Icc 2 n) := by
  rintro k₁ ⟨hk₁2, hk₁n⟩ k₂ ⟨hk₂2, hk₂n⟩ h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩).val) h
  rw [val_prefixReversal_apply_of_lt hk₁n (by dsimp; omega),
    val_prefixReversal_apply_of_lt hk₂n (by dsimp; omega)] at h0
  dsimp at h0; omega

/-! ### 2. Small-Index Transpositions and Cyclic-Shift Factorizations -/

/-- For `2 ≤ n`, the `2`-prefix reversal is the adjacent transposition swapping `0` and `1`. -/
theorem prefixReversal_two_eq_swap {n : ℕ} (hn : 2 ≤ n) :
    prefixReversal n 2 = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  ext x
  by_cases hx0 : x.val = 0
  · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
    rw [hx, val_prefixReversal_apply_of_lt hn (by dsimp; omega), Equiv.swap_apply_left]; rfl
  · by_cases hx1 : x.val = 1
    · have hx : x = ⟨1, by omega⟩ := Fin.ext hx1
      rw [hx, val_prefixReversal_apply_of_lt hn (by dsimp; omega), Equiv.swap_apply_right]; rfl
    · rw [prefixReversal_apply_of_le (by omega),
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hx0) (Fin.ne_of_val_ne hx1)]

/-- For `2 ≤ n`, `prefixReversal n 2` is a transposition. -/
theorem isSwap_prefixReversal_two {n : ℕ} (hn : 2 ≤ n) : (prefixReversal n 2).IsSwap := by
  rw [prefixReversal_two_eq_swap hn]; exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, rfl⟩

/-- For `3 ≤ n`, the `3`-prefix reversal is the transposition swapping `0` and `2`. -/
theorem prefixReversal_three_eq_swap {n : ℕ} (hn : 3 ≤ n) :
    prefixReversal n 3 = Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩ := by
  ext x
  by_cases hx0 : x.val = 0
  · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
    rw [hx, val_prefixReversal_apply_of_lt hn (by dsimp; omega), Equiv.swap_apply_left]; rfl
  · by_cases hx2 : x.val = 2
    · have hx : x = ⟨2, by omega⟩ := Fin.ext hx2
      rw [hx, val_prefixReversal_apply_of_lt hn (by dsimp; omega), Equiv.swap_apply_right]; rfl
    · by_cases hx1 : x.val = 1
      · have hx : x = ⟨1, by omega⟩ := Fin.ext hx1
        rw [hx, val_prefixReversal_apply_of_lt hn (by dsimp; omega),
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; rfl
      · rw [prefixReversal_apply_of_le (by omega),
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hx0) (Fin.ne_of_val_ne hx2)]

/-- For `3 ≤ n`, `prefixReversal n 3` is a transposition. -/
theorem isSwap_prefixReversal_three {n : ℕ} (hn : 3 ≤ n) : (prefixReversal n 3).IsSwap := by
  rw [prefixReversal_three_eq_swap hn]; exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp, rfl⟩

/-- For `1 ≤ n`, composing the `(n - 1)`-prefix reversal followed by the full `n`-reversal yields
the forward cyclic rotation `finRotate n`. -/
theorem prefixReversal_self_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    prefixReversal n n * prefixReversal n (n - 1) = finRotate n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ext x
  rw [mul_apply, prefixReversal_self, Fin.revPerm_apply, Fin.val_rev, coe_finRotate]
  split_ifs with hlast
  · rw [hlast, prefixReversal_apply_of_le (by simp)]; simp
  · have hxlt : x.val < m := Fin.val_lt_last hlast
    rw [val_prefixReversal_apply_of_lt (by omega) (by simpa using hxlt)]; omega

/-- For `1 ≤ n`, composing the full `n`-reversal followed by the `(n - 1)`-prefix reversal yields
`(finRotate n)⁻¹`. -/
theorem prefixReversal_sub_one_mul_self {n : ℕ} (hn : 1 ≤ n) :
    prefixReversal n (n - 1) * prefixReversal n n = (finRotate n)⁻¹ := by
  rw [← prefixReversal_self_mul_sub_one hn, mul_inv_rev, prefixReversal_inv, prefixReversal_inv]

/-- For `2 ≤ n`, `prefixReversal n (n - 2) * prefixReversal n n` maps `0` to `n - 1`. -/
theorem val_prefixReversal_sub_two_mul_self_zero {n : ℕ} (hn : 2 ≤ n) :
    ((prefixReversal n (n - 2) * prefixReversal n n) ⟨0, by omega⟩).val = n - 1 := by
  rw [mul_apply, prefixReversal_apply_of_le]
  · simp
  · simp; omega

/-- For `2 ≤ n`, `prefixReversal n (n - 2) * prefixReversal n n` maps `1` to `n - 2`. -/
theorem val_prefixReversal_sub_two_mul_self_one {n : ℕ} (hn : 2 ≤ n) :
    ((prefixReversal n (n - 2) * prefixReversal n n) ⟨1, by omega⟩).val = n - 2 := by
  rw [mul_apply, prefixReversal_apply_of_le] <;> simp

/-- For `2 ≤ x.val`, `prefixReversal n (n - 2) * prefixReversal n n` shifts `x` down by `2`. -/
theorem val_prefixReversal_sub_two_mul_self_of_two_le {n : ℕ} {x : Fin n} (hx : 2 ≤ x.val) :
    ((prefixReversal n (n - 2) * prefixReversal n n) x).val = x.val - 2 := by
  have hx' : (Fin.revPerm x).val < n - 2 := by rw [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [mul_apply, prefixReversal_self, val_prefixReversal_apply_of_lt (by omega) hx',
    Fin.revPerm_apply, Fin.val_rev]; omega

/-! ### 3. Support Cardinality, Sign, and Alternating-Group Membership -/

private lemma val_finRotate_inv_apply {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    ((finRotate n)⁻¹ x).val = if x.val = 0 then n - 1 else x.val - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : NeZero (m + 2) := ⟨by omega⟩
  split_ifs with hx0
  · have hx : x = 0 := Fin.ext hx0
    have hinv : (finRotate (m + 2))⁻¹ 0 = Fin.last (m + 1) := by
      rw [← finRotate_last (n := m + 1)]
      exact (finRotate (m + 2)).symm_apply_apply (Fin.last (m + 1))
    rw [hx, hinv, Fin.val_last]; omega
  · exact coe_finRotate_symm_of_ne_zero (Fin.ne_of_val_ne hx0)

private lemma val_finRotate_apply_of_lt {n : ℕ} (hn : 2 ≤ n) {x : Fin n} (hx : x.val < n - 1) :
    (finRotate n x).val = x.val + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact coe_finRotate_of_ne_last (Fin.ne_of_val_ne (by rw [Fin.val_last]; omega))

private lemma val_conj_finRotate_prefixReversal_zero {n k : ℕ} (hk : k + 2 ≤ n) :
    ((finRotate n * prefixReversal n k * (finRotate n)⁻¹) ⟨0, by omega⟩).val = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hlast : (finRotate (m + 1))⁻¹ ⟨0, by omega⟩ = Fin.last m := by
    change (finRotate (m + 1))⁻¹ 0 = Fin.last m
    rw [← finRotate_last (n := m)]; exact (finRotate (m + 1)).symm_apply_apply (Fin.last m)
  rw [mul_assoc, mul_apply, mul_apply, hlast, prefixReversal_apply_of_le (by simp; omega),
    finRotate_last]; rfl

private lemma val_conj_finRotate_prefixReversal_succ {n k : ℕ} (hk : k + 2 ≤ n) :
    ((finRotate n * prefixReversal n k * (finRotate n)⁻¹) ⟨k + 1, by omega⟩).val = k + 1 := by
  have hinv := val_finRotate_inv_apply (by omega) (⟨k + 1, by omega⟩ : Fin n)
  have hk_val : ((finRotate n)⁻¹ ⟨k + 1, by omega⟩).val = k := by rw [hinv]; simp
  rw [mul_assoc, mul_apply, mul_apply, prefixReversal_apply_of_le (by omega)]
  exact congrArg Fin.val ((finRotate n).apply_symm_apply ⟨k + 1, by omega⟩)

/-- Recursive factorization of `prefixReversal n (k + 2)` (for `k + 2 ≤ n`) into the outer
transposition `swap 0 (k + 1)` multiplied by the `finRotate n`-conjugate of `prefixReversal n k`. -/
theorem prefixReversal_add_two_eq_swap_mul_conj {n k : ℕ} (hk : k + 2 ≤ n) :
    prefixReversal n (k + 2) =
      Equiv.swap ⟨0, by omega⟩ ⟨k + 1, by omega⟩ *
        (finRotate n * prefixReversal n k * (finRotate n)⁻¹) := by
  ext x
  by_cases hx0 : x.val = 0
  · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
    have hconj : (finRotate n * prefixReversal n k * (finRotate n)⁻¹) ⟨0, by omega⟩ =
        ⟨0, by omega⟩ := Fin.ext (val_conj_finRotate_prefixReversal_zero hk)
    rw [hx, val_prefixReversal_apply_of_lt hk (by dsimp; omega), mul_apply, hconj,
      Equiv.swap_apply_left]; dsimp
  · by_cases hxk1 : x.val = k + 1
    · have hx : x = ⟨k + 1, by omega⟩ := Fin.ext hxk1
      have hconj : (finRotate n * prefixReversal n k * (finRotate n)⁻¹) ⟨k + 1, by omega⟩ =
          ⟨k + 1, by omega⟩ := Fin.ext (val_conj_finRotate_prefixReversal_succ hk)
      rw [hx, val_prefixReversal_apply_of_lt hk (by dsimp; omega), mul_apply, hconj,
        Equiv.swap_apply_right]; dsimp; omega
    · have hinv : ((finRotate n)⁻¹ x).val = x.val - 1 := by
        rw [val_finRotate_inv_apply (by omega)]; split_ifs; rfl
      by_cases hlt : x.val < k + 1
      · have hprev : (prefixReversal n k ((finRotate n)⁻¹ x)).val = k - x.val := by
          rw [val_prefixReversal_apply_of_lt (by omega) (by omega), hinv]; omega
        have hrot : ((finRotate n * prefixReversal n k * (finRotate n)⁻¹) x).val =
            k + 1 - x.val := by
          rw [mul_assoc, mul_apply, mul_apply,
            val_finRotate_apply_of_lt (by omega) (by omega), hprev]; omega
        rw [val_prefixReversal_apply_of_lt hk (by omega), mul_apply,
          Equiv.swap_apply_of_ne_of_ne, hrot]
        · omega
        · exact Fin.ne_of_val_ne (by rw [hrot]; dsimp; omega)
        · exact Fin.ne_of_val_ne (by rw [hrot]; dsimp; omega)
      · have hconj : (finRotate n * prefixReversal n k * (finRotate n)⁻¹) x = x := by
          rw [mul_assoc, mul_apply, mul_apply, prefixReversal_apply_of_le (by omega)]
          exact (finRotate n).apply_symm_apply x
        rw [prefixReversal_apply_of_le (by omega), mul_apply, hconj,
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hx0) (Fin.ne_of_val_ne hxk1)]

/-- For `k + 2 ≤ n`, `swap 0 (k + 1)` and `finRotate n * prefixReversal n k * (finRotate n)⁻¹` have
disjoint supports. -/
theorem disjoint_swap_conj_prefixReversal {n k : ℕ} (hk : k + 2 ≤ n) :
    Equiv.Perm.Disjoint (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨k + 1, by omega⟩)
      (finRotate n * prefixReversal n k * (finRotate n)⁻¹) := by
  intro x
  by_cases hx0 : x = ⟨0, by omega⟩
  · exact Or.inr (hx0 ▸ Fin.ext (val_conj_finRotate_prefixReversal_zero hk))
  · by_cases hxk1 : x = ⟨k + 1, by omega⟩
    · exact Or.inr (hxk1 ▸ Fin.ext (val_conj_finRotate_prefixReversal_succ hk))
    · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hx0 hxk1)

/-- For `k ≤ n`, the support of `prefixReversal n k` has cardinality `2 * (k / 2)`. -/
theorem card_support_prefixReversal {n k : ℕ} (hk : k ≤ n) :
    (prefixReversal n k).support.card = 2 * (k / 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [prefixReversal_add_two_eq_swap_mul_conj hk,
        (disjoint_swap_conj_prefixReversal hk).card_support_mul,
        card_support_swap (Fin.ne_of_val_ne (by simp)), card_support_conj,
        ih k (by omega) (by omega)]; omega

/-- For `k ≤ n`, the sign of `prefixReversal n k` is `(-1) ^ (k / 2)`. -/
@[simp]
theorem sign_prefixReversal {n k : ℕ} (hk : k ≤ n) :
    Equiv.Perm.sign (prefixReversal n k) = (-1) ^ (k / 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp
    · have hconj_sign :
          Equiv.Perm.sign (finRotate n * prefixReversal n k * (finRotate n)⁻¹) =
            Equiv.Perm.sign (prefixReversal n k) := by
        rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign (finRotate n)), mul_assoc,
          mul_inv_cancel, mul_one]
      rw [prefixReversal_add_two_eq_swap_mul_conj hk, map_mul,
        sign_swap (Fin.ne_of_val_ne (by simp)), hconj_sign, ih k (by omega) (by omega),
        show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ']

/-- For `k ≤ n`, `prefixReversal n k` lies in `alternatingGroup (Fin n)` if and only if
`k % 4 = 0` or `k % 4 = 1`. -/
theorem prefixReversal_mem_alternatingGroup_iff {n k : ℕ} (hk : k ≤ n) :
    prefixReversal n k ∈ alternatingGroup (Fin n) ↔ k % 4 = 0 ∨ k % 4 = 1 := by
  rw [mem_alternatingGroup, sign_prefixReversal hk, neg_one_pow_eq_one_iff_even (by decide),
    Nat.even_iff]; omega

/-! ### 4. Generation of the Symmetric Group by Prefix Reversals -/

/-- For `3 ≤ n`, `{r_n, r_{n-1}, r_2}` generates `Equiv.Perm (Fin n)`. -/
theorem closure_prefixReversal_n_sub_one_two_eq_top {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.closure
      ({prefixReversal n n, prefixReversal n (n - 1), prefixReversal n 2} :
        Set (Equiv.Perm (Fin n))) = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let S : Set (Equiv.Perm (Fin (3 + m))) :=
    {prefixReversal (3 + m) (3 + m), prefixReversal (3 + m) (3 + m - 1),
      prefixReversal (3 + m) 2}
  have hrot_mem : finRotate (3 + m) ∈ Subgroup.closure S := by
    rw [← prefixReversal_self_mul_sub_one (by omega)]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [S]))
      (Subgroup.subset_closure (by simp [S]))
  have hrot_zero : finRotate (3 + m) ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
    Fin.ext (val_finRotate_apply_of_lt (by omega) (by dsimp; omega))
  have hswap_mem :
      Equiv.swap ⟨0, by omega⟩ (finRotate (3 + m) ⟨0, by omega⟩) ∈ Subgroup.closure S := by
    rw [hrot_zero, ← prefixReversal_two_eq_swap (by omega)]
    exact Subgroup.subset_closure (by simp [S])
  rw [eq_top_iff, ← closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
    (support_finRotate_of_le (by omega)) ⟨0, by omega⟩, Subgroup.closure_le]
  rintro σ (rfl | rfl)
  · exact hrot_mem
  · exact hswap_mem

/-- For `4 ≤ n`, the Big-3 prefix-reversal triple `{r_n, r_{n-1}, r_{n-2}}` generates
`Equiv.Perm (Fin n)`. -/
theorem closure_prefixReversal_n_sub_one_n_sub_two_eq_top {n : ℕ} (hn : 4 ≤ n) :
    Subgroup.closure
      ({prefixReversal n n, prefixReversal n (n - 1), prefixReversal n (n - 2)} :
        Set (Equiv.Perm (Fin n))) = ⊤ := by
  by_cases hn4 : n = 4
  · subst hn4
    exact closure_prefixReversal_n_sub_one_two_eq_top (by decide)
  have hn5 : 5 ≤ n := by omega
  let S : Set (Equiv.Perm (Fin n)) :=
    {prefixReversal n n, prefixReversal n (n - 1), prefixReversal n (n - 2)}
  have hrn : prefixReversal n n ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hrn1 : prefixReversal n (n - 1) ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hrn2 : prefixReversal n (n - 2) ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hrot : finRotate n ∈ Subgroup.closure S := by
    rw [← prefixReversal_self_mul_sub_one (by omega)]
    exact Subgroup.mul_mem _ hrn hrn1
  let a : Fin n := ⟨0, by omega⟩
  let c : Fin n := ⟨n - 3, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hcyc : [a, c, b].formPerm ∈ Subgroup.closure S := by
    let u := prefixReversal n (n - 2) * finRotate n
    let w := u * u * prefixReversal n (n - 2) * (finRotate n)⁻¹ *
      prefixReversal n (n - 2) * (finRotate n)⁻¹
    have hw_mem : w ∈ Subgroup.closure S := by
      have hu : u ∈ Subgroup.closure S := Subgroup.mul_mem _ hrn2 hrot
      have hrinv : (finRotate n)⁻¹ ∈ Subgroup.closure S := Subgroup.inv_mem _ hrot
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ hu hu) hrn2) hrinv) hrn2) hrinv
    have hval_rot_lt {x : Fin n} (hx : x.val < n - 1) : (finRotate n x).val = x.val + 1 :=
      val_finRotate_apply_of_lt (by omega) hx
    have hval_rot_eq {x : Fin n} (hx : x.val = n - 1) : (finRotate n x).val = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
      have hlast : x = Fin.last (m + 1) := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hlast, finRotate_last]; rfl
    have hval_inv_zero {x : Fin n} (hx : x.val = 0) : ((finRotate n)⁻¹ x).val = n - 1 := by
      rw [val_finRotate_inv_apply (by omega), ite_eq_left hx]
    have hval_inv_pos {x : Fin n} (hx : 0 < x.val) : ((finRotate n)⁻¹ x).val = x.val - 1 := by
      rw [val_finRotate_inv_apply (by omega), ite_eq_right (by omega)]
    have hu_lt {y : Fin n} (hy : y.val < n - 3) : (u y).val = n - 4 - y.val := by
      dsimp only [u]; rw [mul_apply, val_prefixReversal_apply_of_lt (by omega)
        (by rw [hval_rot_lt (by omega)]; omega), hval_rot_lt (by omega)]; omega
    have hu_n3 {y : Fin n} (hy : y.val = n - 3) : (u y).val = n - 2 := by
      dsimp only [u]; rw [mul_apply, prefixReversal_apply_of_le
        (by rw [hval_rot_lt (by omega)]; omega), hval_rot_lt (by omega)]; omega
    have hu_n2 {y : Fin n} (hy : y.val = n - 2) : (u y).val = n - 1 := by
      dsimp only [u]; rw [mul_apply, prefixReversal_apply_of_le
        (by rw [hval_rot_lt (by omega)]; omega), hval_rot_lt (by omega)]; omega
    have hu_n1 {y : Fin n} (hy : y.val = n - 1) : (u y).val = n - 3 := by
      dsimp only [u]; rw [mul_apply, val_prefixReversal_apply_of_lt (by omega)
        (by rw [hval_rot_eq hy]; omega), hval_rot_eq hy]; omega
    have hw_eq : w = [a, c, b].formPerm := by
      have hnodup : ([a, c, b] : List (Fin n)).Nodup := by
        simp [Fin.ext_iff, a, c, b]; omega
      ext x
      dsimp only [w]
      simp only [mul_apply]
      by_cases hx0 : x.val = 0
      · have s1 : (((finRotate n)⁻¹) x).val = n - 1 := hval_inv_zero hx0
        have s2 : (prefixReversal n (n - 2) (((finRotate n)⁻¹) x)).val = n - 1 := by
          rw [prefixReversal_apply_of_le (by omega), s1]
        have s3 : (((finRotate n)⁻¹) (prefixReversal n (n - 2) (((finRotate n)⁻¹) x))).val =
            n - 2 := by rw [hval_inv_pos (by omega), s2]; omega
        have s4 : (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
            (((finRotate n)⁻¹) x)))).val = n - 2 := by
          rw [prefixReversal_apply_of_le (by omega), s3]
        have s5 : (u (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
            (((finRotate n)⁻¹) x))))).val = n - 1 := hu_n2 s4
        have s6 : (u (u (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
            (((finRotate n)⁻¹) x)))))).val = n - 3 := hu_n1 s5
        have hrhs : [a, c, b].formPerm x = c := by
          rw [show x = a from Fin.ext hx0]
          exact List.formPerm_apply_head a c [b] hnodup
        rw [s6, hrhs]
      · by_cases hxc : x.val = n - 3
        · have s1 : (((finRotate n)⁻¹) x).val = n - 4 := by
            rw [hval_inv_pos (by omega), hxc]; omega
          have s2 : (prefixReversal n (n - 2) (((finRotate n)⁻¹) x)).val = 1 := by
            rw [val_prefixReversal_apply_of_lt (by omega) (by omega), s1]; omega
          have s3 : (((finRotate n)⁻¹) (prefixReversal n (n - 2) (((finRotate n)⁻¹) x))).val =
              0 := by rw [hval_inv_pos (by omega), s2]
          have s4 : (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
              (((finRotate n)⁻¹) x)))).val = n - 3 := by
            rw [val_prefixReversal_apply_of_lt (by omega) (by omega), s3]; omega
          have s5 : (u (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
              (((finRotate n)⁻¹) x))))).val = n - 2 := hu_n3 s4
          have s6 : (u (u (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
              (((finRotate n)⁻¹) x)))))).val = n - 1 := hu_n2 s5
          have hrhs : [a, c, b].formPerm x = b := by
            rw [show x = c from Fin.ext hxc]
            simpa using List.formPerm_apply_lt_getElem [a, c, b] hnodup 1 (Nat.lt_succ_self 2)
          rw [s6, hrhs]
        · by_cases hxb : x.val = n - 1
          · have s1 : (((finRotate n)⁻¹) x).val = n - 2 := by
              rw [hval_inv_pos (by omega), hxb]; omega
            have s2 : (prefixReversal n (n - 2) (((finRotate n)⁻¹) x)).val = n - 2 := by
              rw [prefixReversal_apply_of_le (by omega), s1]
            have s3 : (((finRotate n)⁻¹) (prefixReversal n (n - 2) (((finRotate n)⁻¹) x))).val =
                n - 3 := by rw [hval_inv_pos (by omega), s2]; omega
            have s4 : (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
                (((finRotate n)⁻¹) x)))).val = 0 := by
              rw [val_prefixReversal_apply_of_lt (by omega) (by omega), s3]; omega
            have s5 : (u (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
                (((finRotate n)⁻¹) x))))).val = n - 4 := by
              rw [hu_lt (by omega), s4]; omega
            have s6 : (u (u (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
                (((finRotate n)⁻¹) x)))))).val = 0 := by
              rw [hu_lt (by omega), s5]; omega
            have hrhs : [a, c, b].formPerm x = a := by
              rw [show x = b from Fin.ext hxb]
              exact List.formPerm_apply_getLast a (c :: [b])
            rw [s6, hrhs]
          · by_cases hxn2 : x.val = n - 2
            · have s1 : (((finRotate n)⁻¹) x).val = n - 3 := by
                rw [hval_inv_pos (by omega), hxn2]; omega
              have s2 : (prefixReversal n (n - 2) (((finRotate n)⁻¹) x)).val = 0 := by
                rw [val_prefixReversal_apply_of_lt (by omega) (by omega), s1]; omega
              have s3 : (((finRotate n)⁻¹) (prefixReversal n (n - 2) (((finRotate n)⁻¹) x))).val =
                  n - 1 := hval_inv_zero s2
              have s4 : (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
                  (((finRotate n)⁻¹) x)))).val = n - 1 := by
                rw [prefixReversal_apply_of_le (by omega), s3]
              have s5 : (u (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
                  (((finRotate n)⁻¹) x))))).val = n - 3 := hu_n1 s4
              have s6 : (u (u (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
                  (((finRotate n)⁻¹) x)))))).val = n - 2 := hu_n3 s5
              have hrhs : [a, c, b].formPerm x = x :=
                List.formPerm_apply_of_notMem (by simp [Fin.ext_iff, a, c, b]; omega)
              rw [s6, hrhs, hxn2]
            · have hlt : x.val < n - 3 := by omega
              have s1 : (((finRotate n)⁻¹) x).val = x.val - 1 := hval_inv_pos (by omega)
              have s2 : (prefixReversal n (n - 2) (((finRotate n)⁻¹) x)).val = n - 2 - x.val := by
                rw [val_prefixReversal_apply_of_lt (by omega) (by omega), s1]; omega
              have s3 : (((finRotate n)⁻¹) (prefixReversal n (n - 2) (((finRotate n)⁻¹) x))).val =
                  n - 3 - x.val := by rw [hval_inv_pos (by omega), s2]; omega
              have s4 : (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
                  (((finRotate n)⁻¹) x)))).val = x.val := by
                rw [val_prefixReversal_apply_of_lt (by omega) (by omega), s3]; omega
              have s5 : (u (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
                  (((finRotate n)⁻¹) x))))).val = n - 4 - x.val := by
                rw [hu_lt (by omega), s4]
              have s6 : (u (u (prefixReversal n (n - 2) (((finRotate n)⁻¹) (prefixReversal n (n - 2)
                  (((finRotate n)⁻¹) x)))))).val = x.val := by
                rw [hu_lt (by omega), s5]; omega
              have hrhs : [a, c, b].formPerm x = x :=
                List.formPerm_apply_of_notMem (by simp [Fin.ext_iff, a, c, b]; omega)
              rw [s6, hrhs]
    rwa [← hw_eq]
  have hac : a < c := Fin.lt_def.mpr (by dsimp [a, c]; omega)
  have hcb : c < b := Fin.lt_def.mpr (by dsimp [c, b]; omega)
  have hgcd : Nat.gcd (b.val - a.val) (Nat.gcd (c.val - a.val) n) = 1 := by
    dsimp [a, b, c]
    refine Nat.eq_one_of_dvd_one ?_
    have hd1 : Nat.gcd (n - 1) (Nat.gcd (n - 3) n) ∣ n - 1 := Nat.gcd_dvd_left _ _
    have hdn : Nat.gcd (n - 1) (Nat.gcd (n - 3) n) ∣ n :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hone : n - (n - 1) = 1 := by omega
    have hsub1 := Nat.dvd_sub hdn hd1
    rwa [hone] at hsub1
  have hsub : Subgroup.closure ({finRotate n, [a, b, c].formPerm} : Set (Equiv.Perm (Fin n))) ≤
      Subgroup.closure S := by
    rw [← closure_finRotate_formPerm_three_comm hac hcb, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact hrot
    · exact hcyc
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · rw [eq_top_iff,
      ← (closure_finRotate_formPerm_three_eq_top_iff_of_even hn_even hac hcb).mpr hgcd]
    exact hsub
  · refine eq_top_of_alternatingGroup_le_of_sign_eq_neg_one ?_ ?_
    · rw [← (closure_finRotate_formPerm_three_eq_alternatingGroup_iff_of_odd
        hn_odd hac hcb).mpr hgcd]
      exact hsub
    · obtain ⟨q, rfl⟩ := hn_odd
      by_cases hq_even : Even q
      · obtain ⟨t, rfl⟩ := hq_even
        refine ⟨prefixReversal (2 * (t + t) + 1) (2 * (t + t) + 1 - 2), hrn2, ?_⟩
        rw [sign_prefixReversal (by omega), show (2 * (t + t) + 1 - 2) / 2 = 2 * t - 1 by omega]
        exact Odd.neg_one_pow ⟨t - 1, by omega⟩
      · obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp hq_even
        refine ⟨prefixReversal (2 * (2 * t + 1) + 1) (2 * (2 * t + 1) + 1), hrn, ?_⟩
        rw [sign_prefixReversal le_rfl, show (2 * (2 * t + 1) + 1) / 2 = 2 * t + 1 by omega]
        exact Odd.neg_one_pow ⟨t, rfl⟩

/-- For every `n : ℕ`, `prefixReversal n '' Set.Icc 2 n` generates `Equiv.Perm (Fin n)`. -/
theorem closure_prefixReversal_Icc_eq_top (n : ℕ) :
    Subgroup.closure (prefixReversal n '' Set.Icc 2 n) = ⊤ := by
  rcases n with _ | _ | _ | m
  · rw [Subgroup.eq_top_iff']; intro σ; rw [Subsingleton.elim σ 1]; exact Subgroup.one_mem _
  · rw [Subgroup.eq_top_iff']
    intro σ
    have hσ : σ = 1 := by ext x; fin_cases x; simp
    rw [hσ]; exact Subgroup.one_mem _
  · rw [eq_top_iff, ← closure_isSwap, Subgroup.closure_le]
    rintro σ ⟨x, y, hxy, rfl⟩
    have hmem : prefixReversal 2 2 ∈ Subgroup.closure (prefixReversal 2 '' Set.Icc 2 2) :=
      Subgroup.subset_closure ⟨2, by simp, rfl⟩
    rw [prefixReversal_two_eq_swap (by decide)] at hmem
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact hmem
    · rwa [Equiv.swap_comm]
    · exact absurd rfl hxy
  · rw [eq_top_iff, ← closure_prefixReversal_n_sub_one_two_eq_top (n := m + 3) (by omega)]
    refine Subgroup.closure_mono ?_
    rintro σ (rfl | rfl | rfl)
    · exact ⟨m + 3, ⟨by omega, le_rfl⟩, rfl⟩
    · exact ⟨m + 3 - 1, ⟨by omega, by omega⟩, rfl⟩
    · exact ⟨2, ⟨le_rfl, by omega⟩, rfl⟩

end Equiv.Perm

namespace SimpleGraph

/-! ### 5. Cubic Pancake Graphs -/

/-- The cubic pancake graph on `Equiv.Perm (Fin n)` with parameters `(n, m, k)`, defined as the
Cayley graph generated by `{prefixReversal n n, prefixReversal n m, prefixReversal n k}`. -/
def cubicPancakeGraph (n m k : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  mulCayley
    {Equiv.Perm.prefixReversal n n, Equiv.Perm.prefixReversal n m, Equiv.Perm.prefixReversal n k}

/-- Definitional unfolding of `SimpleGraph.cubicPancakeGraph`. -/
theorem cubicPancakeGraph_def (n m k : ℕ) :
    cubicPancakeGraph n m k =
      mulCayley
        {Equiv.Perm.prefixReversal n n, Equiv.Perm.prefixReversal n m,
          Equiv.Perm.prefixReversal n k} := by
  rfl

@[simp, grind =]
theorem cubicPancakeGraph_adj (n m k : ℕ) (u v : Equiv.Perm (Fin n)) :
    (cubicPancakeGraph n m k).Adj u v ↔
      u ≠ v ∧
        u⁻¹ * v ∈
          ({Equiv.Perm.prefixReversal n n, Equiv.Perm.prefixReversal n m,
            Equiv.Perm.prefixReversal n k} : Set (Equiv.Perm (Fin n))) := by
  rw [cubicPancakeGraph_def, mulCayley_adj]
  refine and_congr_right fun _ ↦ ⟨?_, Or.inl⟩
  rintro (h | h)
  · exact h
  · have hinv : u⁻¹ * v = (v⁻¹ * u)⁻¹ := by group
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (by rw [hinv, h]; rfl)
    · exact Or.inr (Or.inl (by rw [hinv, h, Equiv.Perm.prefixReversal_inv]))
    · exact Or.inr (Or.inr (by rw [hinv, h, Equiv.Perm.prefixReversal_inv]))

@[simp, grind =]
theorem connected_cubicPancakeGraph_iff (n m k : ℕ) :
    (cubicPancakeGraph n m k).Connected ↔
      Subgroup.closure
        {Equiv.Perm.prefixReversal n n, Equiv.Perm.prefixReversal n m,
          Equiv.Perm.prefixReversal n k} = ⊤ :=
  connected_mulCayley_iff_closure_eq_top _

/-- For `3 ≤ n`, the canonical cubic pancake graph `cubicPancakeGraph n (n - 1) 2` is connected. -/
theorem connected_cubicPancakeGraph_sub_one_two {n : ℕ} (hn : 3 ≤ n) :
    (cubicPancakeGraph n (n - 1) 2).Connected :=
  (connected_cubicPancakeGraph_iff n (n - 1) 2).mpr
    (Equiv.Perm.closure_prefixReversal_n_sub_one_two_eq_top hn)

/-- For `4 ≤ n`, the Big-3 cubic pancake graph `cubicPancakeGraph n (n - 1) (n - 2)` is
connected. -/
theorem connected_cubicPancakeGraph_sub_one_sub_two {n : ℕ} (hn : 4 ≤ n) :
    (cubicPancakeGraph n (n - 1) (n - 2)).Connected :=
  (connected_cubicPancakeGraph_iff n (n - 1) (n - 2)).mpr
    (Equiv.Perm.closure_prefixReversal_n_sub_one_n_sub_two_eq_top hn)

/-- Whenever `2 ≤ k < m < n`, `cubicPancakeGraph n m k` is regular of degree `3`. -/
theorem isRegularOfDegree_cubicPancakeGraph {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hmn : m < n)
    [DecidableRel (cubicPancakeGraph n m k).Adj] :
    (cubicPancakeGraph n m k).IsRegularOfDegree 3 := by
  classical
  intro u; rw [degree]
  have hne1 {r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) : Equiv.Perm.prefixReversal n r ≠ 1 :=
    Equiv.Perm.prefixReversal_ne_one hr2 hrn
  have hset : (cubicPancakeGraph n m k).neighborFinset u =
      {u * Equiv.Perm.prefixReversal n n, u * Equiv.Perm.prefixReversal n m,
        u * Equiv.Perm.prefixReversal n k} := by
    ext v
    simp only [mem_neighborFinset, cubicPancakeGraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
    · rcases h with h | h | h
      · exact Or.inl (inv_mul_eq_iff_eq_mul.mp h)
      · exact Or.inr (Or.inl (inv_mul_eq_iff_eq_mul.mp h))
      · exact Or.inr (Or.inr (inv_mul_eq_iff_eq_mul.mp h))
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun h ↦ hne1 (by omega) le_rfl (mul_left_cancel ((mul_one u).trans h).symm),
          Or.inl (inv_mul_cancel_left _ _)⟩
      · exact ⟨fun h ↦ hne1 (by omega) (by omega) (mul_left_cancel ((mul_one u).trans h).symm),
          Or.inr (Or.inl (inv_mul_cancel_left _ _))⟩
      · exact ⟨fun h ↦ hne1 hk (by omega) (mul_left_cancel ((mul_one u).trans h).symm),
          Or.inr (Or.inr (inv_mul_cancel_left _ _))⟩
  have hmul_ne {a b : ℕ} (ha : a ∈ Set.Icc 2 n) (hb : b ∈ Set.Icc 2 n) (hab : a ≠ b) :
      u * Equiv.Perm.prefixReversal n a ≠ u * Equiv.Perm.prefixReversal n b := fun h ↦
    hab (Equiv.Perm.prefixReversal_injOn n ha hb (mul_left_cancel h))
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr (hmul_ne ⟨by omega, by omega⟩ ⟨hk, by omega⟩ (by omega))
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hmul_ne ⟨by omega, le_rfl⟩ ⟨by omega, by omega⟩ (by omega),
      hmul_ne ⟨by omega, le_rfl⟩ ⟨hk, by omega⟩ (by omega)⟩

end SimpleGraph

namespace Equiv.Perm

/-! ### 6. Bass–Sudborough Combinatorial Necessary Conditions -/

private lemma fiber_equiv_of_involutive {α β : Type*} {g : Equiv.Perm α}
    (hinv : Function.Involutive g) (f : α → β) (hf : ∀ x y : α, f x = f y → f (g x) = f (g y))
    (x y : α) : f x = f y ↔ f (g x) = f (g y) :=
  ⟨hf x y, fun h ↦ by simpa [hinv x, hinv y] using hf (g x) (g y) h⟩

/-- Bass–Sudborough no-full-reversal condition: if `2 ≤ n` and `a, b, c < n`, then all three
prefix reversals fix `n - 1`, so `Subgroup.closure {r_a, r_b, r_c} < ⊤`. -/
theorem closure_prefixReversal_triple_lt_top_of_lt {n a b c : ℕ} (hn : 2 ≤ n)
    (ha : a < n) (hb : b < n) (hc : c < n) :
    Subgroup.closure {prefixReversal n a, prefixReversal n b, prefixReversal n c} < ⊤ := by
  refine closure_lt_top_of_invariant_set (Δ := {⟨n - 1, by omega⟩}) ⟨⟨n - 1, by omega⟩, rfl⟩ ?_ ?_
  · intro huniv
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ ({⟨n - 1, by omega⟩} : Set (Fin n)) :=
      huniv ▸ Set.mem_univ _
    simp only [Set.mem_singleton_iff, Fin.ext_iff] at h0
    omega
  · intro g hg x hx
    simp only [Set.mem_singleton_iff] at hx ⊢
    rw [hx]
    rcases hg with rfl | rfl | rfl <;> exact prefixReversal_apply_of_le (by dsimp; omega)

/-- Bass–Sudborough half-length condition: if `4 ≤ n` and `2 ≤ i < j ≤ n / 2`, then
`Subgroup.closure {r_n, r_j, r_i} < ⊤`. -/
theorem closure_prefixReversal_triple_lt_top_of_le_half {n j i : ℕ} (hn : 4 ≤ n)
    (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ n / 2) :
    Subgroup.closure {prefixReversal n n, prefixReversal n j, prefixReversal n i} < ⊤ := by
  rcases Nat.even_or_odd n with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hn_pos : 0 < h + h := Nat.zero_lt_of_lt hn
    let x₁ : Fin (h + h) := ⟨0, hn_pos⟩
    let x₂ : Fin (h + h) := prefixReversal (h + h) i x₁
    let z : Fin (h + h) := ⟨h + h - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
    have hx₂_val : x₂.val = i - 1 :=
      val_prefixReversal_apply_of_lt (by omega) (Nat.zero_lt_of_lt hi)
    have hhalf {m : ℕ} (hm : m ≤ h) (u : Fin (h + h)) :
        decide ((prefixReversal (h + h) m u).val < h) = decide (u.val < h) := by
      simp only [decide_eq_decide]; by_cases hu : u.val < m
      · rw [val_prefixReversal_apply_of_lt (by omega) hu]; omega
      · rw [prefixReversal_apply_of_le (by omega)]
    refine closure_lt_top_of_fiber_equiv (fun x : Fin (h + h) ↦ decide (x.val < h))
      (x₁ := x₁) (x₂ := x₂) (z := z) ?_ ?_ ?_ ?_
    · exact Fin.ne_of_val_ne (by rw [hx₂_val]; dsimp [x₁]; omega)
    · simp only [decide_eq_decide]; rw [hx₂_val]; dsimp [x₁]; omega
    · simp only [ne_eq, decide_eq_decide]; dsimp [x₁, z]; omega
    · intro g hg x y
      rcases hg with rfl | rfl | rfl
      · refine fiber_equiv_of_involutive (involutive_prefixReversal _ _)
          (fun w : Fin (h + h) ↦ decide (w.val < h)) (fun u v huv ↦ ?_) x y
        simp only [decide_eq_decide] at huv ⊢
        rw [val_prefixReversal_apply_of_lt le_rfl u.isLt,
          val_prefixReversal_apply_of_lt le_rfl v.isLt]; omega
      · rw [hhalf (by omega) x, hhalf (by omega) y]
      · rw [hhalf (by omega) x, hhalf (by omega) y]
  · refine closure_lt_top_of_invariant_set (Δ := {⟨h, by omega⟩}) ⟨⟨h, by omega⟩, rfl⟩ ?_ ?_
    · intro huniv
      have h0 : (⟨0, by omega⟩ : Fin (2 * h + 1)) ∈ ({⟨h, by omega⟩} : Set (Fin (2 * h + 1))) :=
        huniv ▸ Set.mem_univ _
      simp only [Set.mem_singleton_iff, Fin.ext_iff] at h0
      omega
    · intro g hg x hx
      simp only [Set.mem_singleton_iff] at hx ⊢
      rw [hx]
      rcases hg with rfl | rfl | rfl
      · ext; rw [val_prefixReversal_apply_of_lt le_rfl (by dsimp; omega)]; dsimp; omega
      · exact prefixReversal_apply_of_le (by dsimp; omega)
      · exact prefixReversal_apply_of_le (by dsimp; omega)

/-- Any prefix reversal of odd length `m` preserves position parity `(·.val % 2)` on `Fin n`. -/
theorem val_prefixReversal_mod_two_of_odd {n m : ℕ} (hm : Odd m) (x : Fin n) :
    (prefixReversal n m x).val % 2 = x.val % 2 := by
  obtain ⟨q, rfl⟩ := hm
  by_cases hmn : 2 * q + 1 ≤ n
  · by_cases hx : x.val < 2 * q + 1
    · rw [val_prefixReversal_apply_of_lt hmn hx]; omega
    · rw [prefixReversal_apply_of_le (by omega)]
  · rw [prefixReversal_of_gt (by omega), one_apply]

/-- Bass–Sudborough all-odd condition: if `2 ≤ n` and `a, b, c` are all odd, then
`Subgroup.closure {r_a, r_b, r_c} < ⊤`. -/
theorem closure_prefixReversal_triple_lt_top_of_odd {n a b c : ℕ} (hn : 2 ≤ n)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    Subgroup.closure {prefixReversal n a, prefixReversal n b, prefixReversal n c} < ⊤ := by
  refine closure_lt_top_of_invariant_set (Δ := {x : Fin n | x.val % 2 = 0})
    ⟨⟨0, by omega⟩, by simp⟩ ?_ ?_
  · intro huniv
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ {x : Fin n | x.val % 2 = 0} :=
      huniv ▸ Set.mem_univ _
    simp at h1
  · intro g hg x hx
    simp only [Set.mem_ofPred] at hx ⊢
    rcases hg with rfl | rfl | rfl
    · rwa [val_prefixReversal_mod_two_of_odd ha]
    · rwa [val_prefixReversal_mod_two_of_odd hb]
    · rwa [val_prefixReversal_mod_two_of_odd hc]

/-- Bass–Sudborough alternating-group condition: if `a, b, c ≤ n` and each of `a, b, c` is
`≡ 0` or `1 (mod 4)`, then `Subgroup.closure {r_a, r_b, r_c} ≤ alternatingGroup (Fin n)`. -/
theorem closure_prefixReversal_triple_le_alternatingGroup_of_mod_four {n a b c : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (ha4 : a % 4 = 0 ∨ a % 4 = 1) (hb4 : b % 4 = 0 ∨ b % 4 = 1) (hc4 : c % 4 = 0 ∨ c % 4 = 1) :
    Subgroup.closure {prefixReversal n a, prefixReversal n b, prefixReversal n c} ≤
      alternatingGroup (Fin n) := by
  rw [Subgroup.closure_le]
  rintro g (rfl | rfl | rfl)
  · exact (prefixReversal_mem_alternatingGroup_iff ha).mpr ha4
  · exact (prefixReversal_mem_alternatingGroup_iff hb).mpr hb4
  · exact (prefixReversal_mem_alternatingGroup_iff hc).mpr hc4

/-- When `2 ≤ n`, `a, b, c ≤ n`, and each of `a, b, c` is `≡ 0` or `1 (mod 4)`, the subgroup
generated by `{r_a, r_b, r_c}` is strictly smaller than `Equiv.Perm (Fin n)`. -/
theorem closure_prefixReversal_triple_lt_top_of_mod_four {n a b c : ℕ} (hn : 2 ≤ n)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (ha4 : a % 4 = 0 ∨ a % 4 = 1) (hb4 : b % 4 = 0 ∨ b % 4 = 1) (hc4 : c % 4 = 0 ∨ c % 4 = 1) :
    Subgroup.closure {prefixReversal n a, prefixReversal n b, prefixReversal n c} < ⊤ := by
  refine lt_of_le_of_lt
    (closure_prefixReversal_triple_le_alternatingGroup_of_mod_four ha hb hc ha4 hb4 hc4) ?_
  rw [lt_top_iff_ne_top]; intro htop
  have hmem : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ∈ alternatingGroup (Fin n) := by
    rw [htop]; exact Subgroup.mem_top _
  rw [mem_alternatingGroup, sign_swap (Fin.ne_of_val_ne (by simp))] at hmem
  exact absurd hmem (by decide)

private lemma sub_one_sub_div_eq {d q a : ℕ} (hd : 0 < d) (ha : a < d * q) :
    (d * q - 1 - a) / d = q - 1 - a / d := by
  have hq : a / d + 1 ≤ q := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact ha)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hdiv : d * (a / d) + a % d = a := Nat.div_add_mod a d
  have hmod : a % d < d := Nat.mod_lt a hd
  have hmul : d * (a / d + 1 + r) = d * (a / d) + d + d * r := by ring
  have hEq : d * (a / d + 1 + r) - 1 - a = (d - 1 - a % d) + d * r := by omega
  rw [hEq, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add]; omega

/-- Common-divisor block imprimitivity: if `1 < d < n` and every `m ∈ S` satisfies `m ≤ n` and
`d ∣ m`, then `Subgroup.closure (prefixReversal n '' S) < ⊤`. -/
theorem closure_prefixReversal_lt_top_of_dvd {n d : ℕ} {S : Set ℕ} (hd1 : 1 < d) (hdn : d < n)
    (hdS : ∀ m ∈ S, m ≤ n ∧ d ∣ m) :
    Subgroup.closure (prefixReversal n '' S) < ⊤ := by
  have hd0 : 0 < d := by omega
  refine closure_lt_top_of_fiber_equiv (fun x : Fin n ↦ x.val / d)
    (x₁ := ⟨0, by omega⟩) (x₂ := ⟨1, by omega⟩) (z := ⟨d, hdn⟩)
    (Fin.ne_of_val_ne (by simp)) ?_ ?_ ?_
  · dsimp; rw [Nat.zero_div, Nat.div_eq_of_lt hd1]
  · dsimp; rw [Nat.zero_div, Nat.div_self hd0]; omega
  · rintro _ ⟨m, hmS, rfl⟩ x y
    obtain ⟨hmn, q, rfl⟩ := hdS m hmS
    refine fiber_equiv_of_involutive (involutive_prefixReversal _ _) (fun w : Fin n ↦ w.val / d)
      (fun u v huv ↦ ?_) x y
    have hlt_iff : ∀ w : Fin n, w.val < d * q ↔ w.val / d < q := fun w ↦ by
      rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hd0).symm
    by_cases hu : u.val < d * q
    · have hv : v.val < d * q := (hlt_iff v).mpr (huv ▸ (hlt_iff u).mp hu)
      rw [val_prefixReversal_apply_of_lt hmn hu, val_prefixReversal_apply_of_lt hmn hv,
        sub_one_sub_div_eq hd0 hu, sub_one_sub_div_eq hd0 hv, huv]
    · have hv : ¬ v.val < d * q := fun hv ↦ hu ((hlt_iff u).mpr (huv.symm ▸ (hlt_iff v).mp hv))
      rw [prefixReversal_apply_of_le (by omega), prefixReversal_apply_of_le (by omega), huv]

/-- For `2 ≤ k < m < n`, if `1 < Nat.gcd n (Nat.gcd m k)`, then
`Subgroup.closure {r_n, r_m, r_k} < ⊤`. -/
theorem closure_prefixReversal_triple_lt_top_of_gcd_gt_one {n m k : ℕ} (hk : 2 ≤ k)
    (hkm : k < m) (hmn : m < n) (hg : 1 < Nat.gcd n (Nat.gcd m k)) :
    Subgroup.closure {prefixReversal n n, prefixReversal n m, prefixReversal n k} < ⊤ := by
  let d := Nat.gcd n (Nat.gcd m k)
  have hdn_dvd : d ∣ n := Nat.gcd_dvd_left n (Nat.gcd m k)
  have hdmk_dvd : d ∣ Nat.gcd m k := Nat.gcd_dvd_right n (Nat.gcd m k)
  have hdm_dvd : d ∣ m := dvd_trans hdmk_dvd (Nat.gcd_dvd_left m k)
  have hdk_dvd : d ∣ k := dvd_trans hdmk_dvd (Nat.gcd_dvd_right m k)
  have hdk_le : d ≤ k := Nat.le_of_dvd (by omega) hdk_dvd
  have himg : ({prefixReversal n n, prefixReversal n m, prefixReversal n k} :
      Set (Equiv.Perm (Fin n))) = prefixReversal n '' {n, m, k} := by simp [Set.image_insert_eq]
  rw [himg]
  refine closure_prefixReversal_lt_top_of_dvd hg (by omega) ?_
  rintro x (rfl | rfl | rfl)
  · exact ⟨le_rfl, hdn_dvd⟩
  · exact ⟨by omega, hdm_dvd⟩
  · exact ⟨by omega, hdk_dvd⟩

/-- For `2 ≤ k < m < n`, if `n`, `m`, and `k` are all even, then
`Subgroup.closure {r_n, r_m, r_k} < ⊤`. -/
theorem closure_prefixReversal_triple_lt_top_of_even {n m k : ℕ} (hk : 2 ≤ k)
    (hkm : k < m) (hmn : m < n) (hn : Even n) (hm : Even m) (hke : Even k) :
    Subgroup.closure {prefixReversal n n, prefixReversal n m, prefixReversal n k} < ⊤ := by
  refine closure_prefixReversal_triple_lt_top_of_gcd_gt_one hk hkm hmn ?_
  have hdvd : 2 ∣ Nat.gcd n (Nat.gcd m k) :=
    Nat.dvd_gcd (even_iff_two_dvd.mp hn)
      (Nat.dvd_gcd (even_iff_two_dvd.mp hm) (even_iff_two_dvd.mp hke))
  have hle : 2 ≤ Nat.gcd n (Nat.gcd m k) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hdvd
  omega

/-- Parity-block imprimitivity: if `4 ≤ n` with `Even n`, `Odd m`, and `Odd k`, then
`Subgroup.closure {r_n, r_m, r_k} < ⊤`. -/
theorem closure_prefixReversal_triple_lt_top_of_even_odd_odd {n m k : ℕ} (hn4 : 4 ≤ n)
    (hn : Even n) (hm : Odd m) (hk : Odd k) :
    Subgroup.closure {prefixReversal n n, prefixReversal n m, prefixReversal n k} < ⊤ := by
  obtain ⟨h, rfl⟩ := hn
  refine closure_lt_top_of_fiber_equiv (fun x : Fin (h + h) ↦ x.val % 2)
    (x₁ := ⟨0, by omega⟩) (x₂ := ⟨2, by omega⟩) (z := ⟨1, by omega⟩)
    (Fin.ne_of_val_ne (by simp)) (by simp) (by simp) ?_
  intro g hg x y
  rcases hg with rfl | rfl | rfl
  · refine fiber_equiv_of_involutive (involutive_prefixReversal _ _)
      (fun w : Fin (h + h) ↦ w.val % 2) (fun u v huv ↦ ?_) x y
    rw [val_prefixReversal_apply_of_lt le_rfl u.isLt,
      val_prefixReversal_apply_of_lt le_rfl v.isLt]; omega
  · rw [val_prefixReversal_mod_two_of_odd hm, val_prefixReversal_mod_two_of_odd hm]
  · rw [val_prefixReversal_mod_two_of_odd hk, val_prefixReversal_mod_two_of_odd hk]

end Equiv.Perm

namespace SimpleGraph

/-! ### 7. Disconnectedness Criterion and Hamiltonicity Conjectures -/

/-- Any proper-subgroup obstruction `Subgroup.closure {r_n, r_m, r_k} < ⊤` implies that
`cubicPancakeGraph n m k` is disconnected. -/
theorem not_connected_cubicPancakeGraph_of_lt_top {n m k : ℕ}
    (h : Subgroup.closure {Equiv.Perm.prefixReversal n n, Equiv.Perm.prefixReversal n m,
      Equiv.Perm.prefixReversal n k} < ⊤) :
    ¬ (cubicPancakeGraph n m k).Connected := by
  rw [connected_cubicPancakeGraph_iff]; exact h.ne

/-- Lovász's Cayley graph Hamiltonicity conjecture (L. Lovász, "Problem 11", in *Combinatorial
Structures and Their Applications*, Gordon and Breach, 1970, pp. 243–246): every connected
undirected Cayley graph on a finite group of order at least `3` has a Hamiltonian cycle. -/
def LovaszCayleyHamiltonianConjecture.{u} : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (S : Set G),
    3 ≤ Fintype.card G → (mulCayley S).Connected → (mulCayley S).IsHamiltonian

/-- Definitional unfolding of `SimpleGraph.LovaszCayleyHamiltonianConjecture`. -/
theorem lovaszCayleyHamiltonianConjecture_def.{u} :
    LovaszCayleyHamiltonianConjecture.{u} =
      ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (S : Set G),
        3 ≤ Fintype.card G → (mulCayley S).Connected → (mulCayley S).IsHamiltonian := by
  rfl

/-- Characterization of `SimpleGraph.LovaszCayleyHamiltonianConjecture`. -/
theorem lovaszCayleyHamiltonianConjecture_iff.{u} :
    LovaszCayleyHamiltonianConjecture.{u} ↔
      ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (S : Set G),
        3 ≤ Fintype.card G → (mulCayley S).Connected → (mulCayley S).IsHamiltonian := by
  rfl

/-- The Sawada–Williams Big-3 pancake Hamiltonicity conjecture (J. Sawada and A. Williams,
"Successor rules for flipping pancakes and burnt pancakes", *Theoretical Computer Science* 609
(2016), 60–75): for every `n ≥ 4`, the cubic pancake graph `cubicPancakeGraph n (n - 1) (n - 2)`
is Hamiltonian. -/
def SawadaWilliamsBigThreeConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → (cubicPancakeGraph n (n - 1) (n - 2)).IsHamiltonian

/-- Definitional unfolding of `SimpleGraph.SawadaWilliamsBigThreeConjecture`. -/
theorem sawadaWilliamsBigThreeConjecture_def :
    SawadaWilliamsBigThreeConjecture =
      ∀ n : ℕ, 4 ≤ n → (cubicPancakeGraph n (n - 1) (n - 2)).IsHamiltonian := by
  rfl

/-- Characterization of `SimpleGraph.SawadaWilliamsBigThreeConjecture`. -/
theorem sawadaWilliamsBigThreeConjecture_iff :
    SawadaWilliamsBigThreeConjecture ↔
      ∀ n : ℕ, 4 ≤ n → (cubicPancakeGraph n (n - 1) (n - 2)).IsHamiltonian := by
  rfl

private def mulCayleyMulEquivIso {G H : Type*} [Group G] [Group H] (e : G ≃* H) (S : Set G) :
    mulCayley S ≃g mulCayley (e '' S) where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    rw [mulCayley_adj, mulCayley_adj]
    change e u ≠ e v ∧ ((e u)⁻¹ * e v ∈ e '' S ∨ (e v)⁻¹ * e u ∈ e '' S) ↔
      u ≠ v ∧ (u⁻¹ * v ∈ S ∨ v⁻¹ * u ∈ S)
    rw [← map_inv, ← map_mul, ← map_inv, ← map_mul, ne_eq, e.injective.eq_iff, ← ne_eq]
    refine and_congr_right' (or_congr ?_ ?_) <;>
      exact ⟨by rintro ⟨x, hx, hEq⟩; exact e.injective hEq ▸ hx, fun h ↦ ⟨_, h, rfl⟩⟩

/-- Lovász's Cayley graph Hamiltonicity conjecture implies the Sawada–Williams Big-3 pancake
Hamiltonicity conjecture. -/
theorem lovaszCayleyHamiltonianConjecture_imp_sawadaWilliamsBigThreeConjecture.{u}
    (hlov : LovaszCayleyHamiltonianConjecture.{u}) :
    SawadaWilliamsBigThreeConjecture := by
  intro n hn
  let G := Equiv.Perm (Fin n)
  let S : Set G :=
    {Equiv.Perm.prefixReversal n n, Equiv.Perm.prefixReversal n (n - 1),
      Equiv.Perm.prefixReversal n (n - 2)}
  let e : G ≃* ULift.{u, 0} G := MulEquiv.ulift.symm
  let iso : mulCayley S ≃g mulCayley (e '' S) := mulCayleyMulEquivIso e S
  have hcard : 3 ≤ Fintype.card (ULift.{u, 0} G) := by
    rw [Fintype.card_congr e.toEquiv.symm, Fintype.card_perm, Fintype.card_fin]
    have h4 : 24 ≤ n.factorial := Nat.factorial_le hn
    omega
  have hconn : (mulCayley S).Connected := connected_cubicPancakeGraph_sub_one_sub_two hn
  rw [cubicPancakeGraph, Iso.isHamiltonian_iff iso]
  exact hlov (ULift.{u, 0} G) (e '' S) hcard (iso.connected_iff.mp hconn)

end SimpleGraph

namespace Equiv.Perm

/-- Concrete witness on `Fin 4`: `{r_4, r_3, r_2}` generates `Equiv.Perm (Fin 4)`. -/
theorem closure_prefixReversal_four_three_two :
    Subgroup.closure ({prefixReversal 4 4, prefixReversal 4 3, prefixReversal 4 2} :
      Set (Equiv.Perm (Fin 4))) = ⊤ :=
  closure_prefixReversal_n_sub_one_two_eq_top (by decide)

/-- Sharpness witness on `Fin 4`: `{r_4, r_3, r_1}` generates a proper subgroup. -/
theorem closure_prefixReversal_four_three_one_lt_top :
    Subgroup.closure ({prefixReversal 4 4, prefixReversal 4 3, prefixReversal 4 1} :
      Set (Equiv.Perm (Fin 4))) < ⊤ :=
  closure_prefixReversal_triple_lt_top_of_even_odd_odd (by decide) (by decide) (by decide)
    (by decide)

/-- Concrete witness on `Fin 5`: `{r_5, r_4, r_2}` generates `Equiv.Perm (Fin 5)`. -/
theorem closure_prefixReversal_five_four_two :
    Subgroup.closure ({prefixReversal 5 5, prefixReversal 5 4, prefixReversal 5 2} :
      Set (Equiv.Perm (Fin 5))) = ⊤ :=
  closure_prefixReversal_n_sub_one_two_eq_top (by decide)

/-- Non-`r_2` prime-degree witness on `Fin 5`: `{r_5, r_4, r_3}` generates `Equiv.Perm (Fin 5)`. -/
theorem closure_prefixReversal_five_four_three :
    Subgroup.closure ({prefixReversal 5 5, prefixReversal 5 4, prefixReversal 5 3} :
      Set (Equiv.Perm (Fin 5))) = ⊤ := by
  let S : Set (Equiv.Perm (Fin 5)) := {prefixReversal 5 5, prefixReversal 5 4, prefixReversal 5 3}
  have hrot : finRotate 5 ∈ Subgroup.closure S := by
    rw [← prefixReversal_self_mul_sub_one (by decide)]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [S]))
      (Subgroup.subset_closure (by simp [S]))
  have hr3 : prefixReversal 5 3 ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have hprime : (Fintype.card (Fin 5)).Prime := by rw [Fintype.card_fin]; decide
  rw [eq_top_iff, ← closure_prime_cycle_swap hprime (isCycle_finRotate_of_le (by decide))
    (support_finRotate_of_le (by decide)) (isSwap_prefixReversal_three (by decide)),
    Subgroup.closure_le]
  rintro σ (rfl | rfl)
  · exact hrot
  · exact hr3

/-- All-odd obstruction witness on `Fin 5`: `{r_5, r_3, r_1}` generates a proper subgroup. -/
theorem closure_prefixReversal_five_three_one_lt_top :
    Subgroup.closure ({prefixReversal 5 5, prefixReversal 5 3, prefixReversal 5 1} :
      Set (Equiv.Perm (Fin 5))) < ⊤ :=
  closure_prefixReversal_triple_lt_top_of_odd (by decide) (by decide) (by decide) (by decide)

/-- Alternating-group obstruction witness on `Fin 5`: `{r_5, r_4, r_1}` generates a proper subgroup.
-/
theorem closure_prefixReversal_five_four_one_lt_top :
    Subgroup.closure ({prefixReversal 5 5, prefixReversal 5 4, prefixReversal 5 1} :
      Set (Equiv.Perm (Fin 5))) < ⊤ :=
  closure_prefixReversal_triple_lt_top_of_mod_four (by decide) le_rfl (by decide) (by decide)
    (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)

/-- All-even block-imprimitivity witness on `Fin 6`: `{r_6, r_4, r_2}` generates a proper subgroup.
-/
theorem closure_prefixReversal_six_four_two_lt_top :
    Subgroup.closure ({prefixReversal 6 6, prefixReversal 6 4, prefixReversal 6 2} :
      Set (Equiv.Perm (Fin 6))) < ⊤ :=
  closure_prefixReversal_triple_lt_top_of_even (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Half-length block-imprimitivity witness on `Fin 6`: `{r_6, r_3, r_2}` generates a proper
subgroup. -/
theorem closure_prefixReversal_six_three_two_lt_top :
    Subgroup.closure ({prefixReversal 6 6, prefixReversal 6 3, prefixReversal 6 2} :
      Set (Equiv.Perm (Fin 6))) < ⊤ :=
  closure_prefixReversal_triple_lt_top_of_le_half (by decide) (by decide) (by decide) (by decide)

end Equiv.Perm

namespace SimpleGraph

/-- Concrete connectedness witness on `Fin 4`: `cubicPancakeGraph 4 3 2` is connected. -/
theorem connected_cubicPancakeGraph_four : (cubicPancakeGraph 4 3 2).Connected :=
  connected_cubicPancakeGraph_sub_one_two (by decide)

/-- Concrete disconnectedness witness on `Fin 4`: `cubicPancakeGraph 4 3 1` is disconnected. -/
theorem not_connected_cubicPancakeGraph_four_three_one : ¬ (cubicPancakeGraph 4 3 1).Connected :=
  not_connected_cubicPancakeGraph_of_lt_top Equiv.Perm.closure_prefixReversal_four_three_one_lt_top

/-- Concrete connectedness witness on `Fin 5`: `cubicPancakeGraph 5 4 2` is connected. -/
theorem connected_cubicPancakeGraph_five_four_two : (cubicPancakeGraph 5 4 2).Connected :=
  connected_cubicPancakeGraph_sub_one_two (by decide)

/-- Concrete non-`r_2` connectedness witness on `Fin 5`: `cubicPancakeGraph 5 4 3` is connected. -/
theorem connected_cubicPancakeGraph_five_four_three : (cubicPancakeGraph 5 4 3).Connected :=
  (connected_cubicPancakeGraph_iff 5 4 3).mpr Equiv.Perm.closure_prefixReversal_five_four_three

/-- Concrete disconnectedness witness on `Fin 6`: `cubicPancakeGraph 6 4 2` is disconnected. -/
theorem not_connected_cubicPancakeGraph_six_four_two : ¬ (cubicPancakeGraph 6 4 2).Connected :=
  not_connected_cubicPancakeGraph_of_lt_top Equiv.Perm.closure_prefixReversal_six_four_two_lt_top

/-- Concrete disconnectedness witness on `Fin 6`: `cubicPancakeGraph 6 3 2` is disconnected. -/
theorem not_connected_cubicPancakeGraph_six_three_two : ¬ (cubicPancakeGraph 6 3 2).Connected :=
  not_connected_cubicPancakeGraph_of_lt_top Equiv.Perm.closure_prefixReversal_six_three_two_lt_top

end SimpleGraph
