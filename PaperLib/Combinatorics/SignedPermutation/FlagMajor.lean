module

public import PaperLib.Combinatorics.SignedPermutation.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Flag-Major Index and Adin–Roichman Generators on Signed Permutations

This module develops the Adin–Roichman generating family $\{\gamma_0, \dots, \gamma_{n-1}\}$ on the
hyperoctahedral group `SignedPerm n` ($B_n$), the canonical embedding `SignedPerm n →* SignedPerm
(n + 1)`, the unique normal-form bijection `SignedPerm.gammaFactEquiv` from
`∀ i : Fin n, Fin (2 * i.val + 2)` to `SignedPerm n`, the flag-major index
`SignedPerm.flagMajor`, and the Mahonian generating function identity
$$\sum_{w \in B_n} q^{\mathrm{fmaj}(w)} = \prod_{i=1}^n \sum_{j=0}^{2i-1} q^j.$$

## Main declarations

- `SignedPerm.gammaGenPerm`, `SignedPerm.gammaGen`: the Adin–Roichman generator
  $\gamma_i = s_i \cdots s_1 t_1$ in 0-based coordinates on `Fin n`, together with its order law
  `(gammaGen i) ^ (2 * i.val + 2) = 1` (`SignedPerm.gammaGen_pow_order`).
- `SignedPerm.embedSucc`: the canonical injective group homomorphism
  `SignedPerm n →* SignedPerm (n + 1)` fixing `Fin.last n` positively.
- `SignedPerm.gammaWordProd`, `SignedPerm.gammaWordProd_eq_list_prod`,
  `SignedPerm.gammaWordProd_injective`, `SignedPerm.gammaFactEquiv`: the Adin–Roichman
  factorial normal form $w = \gamma_{n-1}^{k_{n-1}} \cdots \gamma_0^{k_0}$ and its bijection with
  `SignedPerm n`.
- `SignedPerm.flagMajor`, `SignedPerm.flagMajor_le_sq`, `SignedPerm.sum_pow_flagMajor`:
  definition of the flag-major index, the sharp $n^2$ upper bound, the Mahonian product formula
  over any `[CommSemiring R]`, and concrete witnesses on `SignedPerm 2` and `SignedPerm 3`.
-/

@[expose] public section

namespace SignedPerm

section Generators

variable {n : ℕ}

/-- The underlying permutation on `Fin n` of the Adin–Roichman generator $\gamma_i$, mapping
`0 ↦ i`, `k ↦ k - 1` for `0 < k ≤ i`, and fixing `k > i`. -/
def gammaGenPerm {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n) where
  toFun k :=
    if k.val = 0 then i
    else if k ≤ i then ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
    else k
  invFun k :=
    if k = i then ⟨0, i.pos⟩
    else if hlt : k < i then
      ⟨k.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)) i.isLt⟩
    else k
  left_inv k := by
    dsimp only
    by_cases h0 : k.val = 0
    · have hk : (⟨0, i.pos⟩ : Fin n) = k := Fin.ext h0.symm
      rw [ite_eq_left h0, ite_eq_left (rfl : i = i), hk]
    · by_cases hle : k ≤ i
      · have hle_val : k.val ≤ i.val := hle
        have hlt_i : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ : Fin n) < i := by
          change k.val - 1 < i.val; omega
        have hne_i : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ : Fin n) ≠ i :=
          ne_of_lt hlt_i
        rw [ite_eq_right h0, ite_eq_left hle, ite_eq_right hne_i, dite_eq_left hlt_i]
        ext; dsimp; omega
      · have hik : i < k := lt_of_not_ge hle
        rw [ite_eq_right h0, ite_eq_right hle, ite_eq_right (ne_of_gt hik),
          dite_eq_right (not_lt_of_gt hik)]
  right_inv k := by
    dsimp only
    by_cases hi : k = i
    · rw [hi, ite_eq_left (rfl : i = i), ite_eq_left (rfl : (⟨0, i.pos⟩ : Fin n).val = 0)]
    · by_cases hlt : k < i
      · have hne0 : (⟨k.val + 1,
            Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)) i.isLt⟩ :
            Fin n).val ≠ 0 := by
          dsimp; omega
        have hle : (⟨k.val + 1,
            Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)) i.isLt⟩ :
            Fin n) ≤ i := hlt
        rw [ite_eq_right hi, dite_eq_left hlt, ite_eq_right hne0, ite_eq_left hle]
        ext; dsimp
      · have hgt : i < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi)
        have hne0 : k.val ≠ 0 := by have : i.val < k.val := hgt; omega
        rw [ite_eq_right hi, dite_eq_right hlt, ite_eq_right hne0, ite_eq_right (not_le_of_gt hgt)]

lemma gammaGenPerm_def (i k : Fin n) :
    gammaGenPerm i k =
      if k.val = 0 then i
      else if k ≤ i then ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
      else k := rfl

/-- Evaluation of `gammaGenPerm i` at `0` yields `i`. -/
@[simp, grind =] theorem gammaGenPerm_zero [NeZero n] (i : Fin n) : gammaGenPerm i 0 = i := by
  simp [gammaGenPerm_def]

/-- Evaluation of `gammaGenPerm i` at `⟨0, i.pos⟩` yields `i`. -/
@[simp, grind =] theorem gammaGenPerm_mk_zero (i : Fin n) :
    gammaGenPerm i ⟨0, i.pos⟩ = i := by
  simp [gammaGenPerm_def]

/-- Evaluation of `gammaGenPerm i` on `0 < k ≤ i` subtracts `1`. -/
@[simp, grind =] theorem gammaGenPerm_of_pos_le [NeZero n] {i k : Fin n}
    (hk0 : 0 < k) (hki : k ≤ i) : gammaGenPerm i k = k - 1 := by
  have hne0 : k.val ≠ 0 := Nat.ne_of_gt hk0
  rw [gammaGenPerm_def, ite_eq_right hne0, ite_eq_left hki]
  ext; dsimp
  rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_gt hk0)]

/-- Evaluation of `gammaGenPerm i` above `i` is the identity. -/
@[simp, grind =] theorem gammaGenPerm_of_gt {i k : Fin n} (hik : i < k) :
    gammaGenPerm i k = k := by
  have hne0 : k.val ≠ 0 := by have : i.val < k.val := hik; omega
  have hnle : ¬ k ≤ i := not_le_of_gt hik
  rw [gammaGenPerm_def, ite_eq_right hne0, ite_eq_right hnle]

/-- Natural-number value of `gammaGenPerm i k`. -/
theorem val_gammaGenPerm (i k : Fin n) :
    (gammaGenPerm i k).val =
      if k.val = 0 then i.val else if k ≤ i then k.val - 1 else k.val := by
  rw [gammaGenPerm_def]; split_ifs <;> rfl

/-- `gammaGenPerm i` coincides with `(Fin.cycleRange i)⁻¹`. -/
theorem gammaGenPerm_eq_cycleRange_inv (i : Fin n) :
    gammaGenPerm i = (Fin.cycleRange i)⁻¹ := by
  have := i.neZero
  apply Equiv.Perm.ext
  intro k
  apply (Fin.cycleRange i).injective
  change Fin.cycleRange i (gammaGenPerm i k) = Fin.cycleRange i ((Fin.cycleRange i).symm k)
  rw [Equiv.apply_symm_apply]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hpos : 0 < k := Fin.pos_iff_ne_zero.mpr hk0
    rcases le_or_gt k i with hki | hik
    · rw [gammaGenPerm_of_pos_le hpos hki, Fin.cycleRange_of_lt]
      · exact sub_add_cancel k 1
      · have hle_val : k.val ≤ i.val := hki
        have : (k - 1).val = k.val - 1 := Fin.val_sub_one_of_ne_zero hk0
        change (k - 1).val < i.val; omega
    · rw [gammaGenPerm_of_gt hik, Fin.cycleRange_of_gt hik]

/-- The Adin–Roichman generator $\gamma_i = s_i \cdots s_1 t_1 \in B_n$ in 0-based coordinates:
its underlying permutation maps `0 ↦ i`, `k ↦ k - 1` for `0 < k ≤ i`, and fixes `k > i`,
while its sign is negative solely at coordinate `0`. -/
def gammaGen {n : ℕ} (i : Fin n) : SignedPerm n :=
  ⟨gammaGenPerm i, fun k ↦ decide (k.val = 0)⟩

lemma gammaGen_def (i : Fin n) :
    gammaGen i = ⟨gammaGenPerm i, fun k ↦ decide (k.val = 0)⟩ := rfl

lemma gammaGen_perm_def (i k : Fin n) :
    (gammaGen i).perm k =
      if k.val = 0 then i
      else if k ≤ i then ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
      else k := rfl

/-- Evaluation of `(gammaGen i).perm` at `0` yields `i`. -/
@[simp, grind =] lemma gammaGen_perm_zero [NeZero n] (i : Fin n) :
    (gammaGen i).perm 0 = i := by
  rw [gammaGen_def]; simp

/-- Evaluation of `(gammaGen i).perm` at `⟨0, i.pos⟩` yields `i`. -/
@[simp, grind =] lemma gammaGen_perm_mk_zero (i : Fin n) :
    (gammaGen i).perm ⟨0, i.pos⟩ = i := by
  rw [gammaGen_def]; simp

/-- Evaluation of `(gammaGen i).perm` on `0 < k ≤ i` subtracts `1`. -/
@[simp, grind =] lemma gammaGen_perm_of_pos_le [NeZero n] {i k : Fin n}
    (hk0 : 0 < k) (hki : k ≤ i) : (gammaGen i).perm k = k - 1 := by
  rw [gammaGen_def]; simp [hk0, hki]

/-- Evaluation of `(gammaGen i).perm` above `i` fixes `k`. -/
@[simp, grind =] lemma gammaGen_perm_of_gt {i k : Fin n} (hik : i < k) :
    (gammaGen i).perm k = k := by
  rw [gammaGen_def]; simp [hik]

/-- Sign coordinate of `gammaGen i` at `k`: negative iff `k.val = 0`. -/
@[simp, grind =] lemma gammaGen_sign (i k : Fin n) :
    (gammaGen i).sign k = decide (k.val = 0) := rfl

/-- Signed value of `gammaGen i` at coordinate `0`: equals `-(i + 1)`. -/
@[simp, grind =] lemma gammaGen_signedVal_zero [NeZero n] (i : Fin n) :
    (gammaGen i).signedVal 0 = -((i.val : ℤ) + 1) := by
  rw [signedVal_def]
  simp only [gammaGen_sign, Fin.val_zero, decide_true, ↓reduceIte, gammaGen_perm_zero]
  omega

/-- Signed value of `gammaGen i` at `0 < k ≤ i`: equals `k`. -/
@[simp, grind =] lemma gammaGen_signedVal_of_pos_le {i k : Fin n}
    (hk0 : 0 < k.val) (hki : k ≤ i) : (gammaGen i).signedVal k = (k.val : ℤ) := by
  have := i.neZero
  have hk_pos : 0 < k := hk0
  have hne0 : k.val ≠ 0 := Nat.ne_of_gt hk0
  rw [signedVal_def, gammaGen_sign, decide_eq_false hne0, ite_eq_right Bool.false_ne_true,
    gammaGen_perm_of_pos_le hk_pos hki, Fin.val_sub_one_of_ne_zero (Fin.ne_of_gt hk_pos)]
  omega

/-- Signed value of `gammaGen i` at `k > i`: equals `k + 1`. -/
@[simp, grind =] lemma gammaGen_signedVal_of_gt {i k : Fin n} (hik : i < k) :
    (gammaGen i).signedVal k = (k.val : ℤ) + 1 := by
  have hne0 : k.val ≠ 0 := by have : i.val < k.val := hik; omega
  rw [signedVal_def, gammaGen_sign, decide_eq_false hne0, ite_eq_right Bool.false_ne_true,
    gammaGen_perm_of_gt hik]
  omega

private def signedShiftVal (m j : ℕ) : ℤ :=
  if j % (2 * m) < m then ((j % (2 * m) : ℕ) : ℤ) + 1
  else -(((j % (2 * m) - m : ℕ) : ℤ) + 1)

private lemma signedShiftVal_add_left_two_mul (m j : ℕ) :
    signedShiftVal m (2 * m + j) = signedShiftVal m j := by
  rw [signedShiftVal, signedShiftVal, Nat.add_mod_left]

private lemma signedShiftVal_add_half {m : ℕ} (hm : 0 < m) (j : ℕ) :
    signedShiftVal m (j + m) = - signedShiftVal m j := by
  have h2m : 0 < 2 * m := by omega
  have hrm : j % (2 * m) < 2 * m := Nat.mod_lt j h2m
  have hmod : (j + m) % (2 * m) = (j % (2 * m) + m) % (2 * m) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : m < 2 * m)]
  by_cases h : j % (2 * m) < m
  · have hlt : j % (2 * m) + m < 2 * m := by omega
    have hmod' : (j + m) % (2 * m) = j % (2 * m) + m := by rw [hmod, Nat.mod_eq_of_lt hlt]
    rw [signedShiftVal, signedShiftVal, ite_eq_left h, hmod', ite_eq_right (by omega)]
    rw [Nat.add_sub_cancel]
  · have hge : m ≤ j % (2 * m) := not_lt.mp h
    have hlt : j % (2 * m) - m < 2 * m := by omega
    have heq : j % (2 * m) + m = (j % (2 * m) - m) + 2 * m := by omega
    have hmod' : (j + m) % (2 * m) = j % (2 * m) - m := by
      rw [hmod, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [signedShiftVal, signedShiftVal, ite_eq_right h, hmod', ite_eq_left (by omega)]
    ring

private theorem gammaGen_pow_signedVal (i : Fin n) (r : ℕ) (k : Fin n) :
    ((gammaGen i) ^ r).signedVal k =
      if k ≤ i then
        signedShiftVal (i.val + 1) (2 * (i.val + 1) + k.val - r % (2 * (i.val + 1)))
      else (k.val : ℤ) + 1 := by
  set m := i.val + 1
  have hm : 0 < m := Nat.succ_pos _
  have h2m : 0 < 2 * m := by omega
  induction r generalizing k with
  | zero =>
    simp only [pow_zero, signedVal_one, Nat.zero_mod, Nat.sub_zero]
    split_ifs with hki
    · have hkm : k.val < m := Nat.lt_succ_of_le hki
      rw [signedShiftVal_add_left_two_mul, signedShiftVal,
        Nat.mod_eq_of_lt (by omega : k.val < 2 * m), ite_eq_left hkm]
    · rfl
  | succ r ih =>
    rw [pow_succ, signedVal_mul]
    by_cases hki : k ≤ i
    · rw [ite_eq_left hki]
      have hr : r % (2 * m) < 2 * m := Nat.mod_lt r h2m
      by_cases hk0 : k.val = 0
      · have := i.neZero
        have hk_eq : k = 0 := Fin.ext (by simp [hk0])
        subst hk_eq
        simp only [gammaGen_sign, Fin.val_zero, decide_true, ↓reduceIte, gammaGen_perm_zero]
        rw [ih i, ite_eq_left le_rfl, neg_one_mul, ← signedShiftVal_add_half hm]
        by_cases hr1 : r % (2 * m) + 1 < 2 * m
        · have hr_succ : (r + 1) % (2 * m) = r % (2 * m) + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt hr1]
          have harg : 2 * m + i.val - r % (2 * m) + m =
              2 * m + (2 * m + 0 - (r + 1) % (2 * m)) := by
            rw [hr_succ]; omega
          rw [harg, signedShiftVal_add_left_two_mul]
        · have hr_eq : r % (2 * m) + 1 = 2 * m := by omega
          have hr_succ : (r + 1) % (2 * m) = 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), hr_eq, Nat.mod_self]
          have harg : 2 * m + i.val - r % (2 * m) + m = 2 * m + 0 - (r + 1) % (2 * m) := by
            rw [hr_succ]; omega
          rw [harg]
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have := i.neZero
        have hk_gt : 0 < k := hk_pos
        have hperm_le : (gammaGen i).perm k ≤ i := by
          rw [gammaGen_perm_of_pos_le hk_gt hki, Fin.le_def,
            Fin.val_sub_one_of_ne_zero (Fin.ne_of_gt hk_gt)]
          have : k.val ≤ i.val := hki; omega
        have hperm_val : ((gammaGen i).perm k).val = k.val - 1 := by
          rw [gammaGen_perm_of_pos_le hk_gt hki, Fin.val_sub_one_of_ne_zero (Fin.ne_of_gt hk_gt)]
        simp only [gammaGen_sign, decide_eq_false hk0, ↓reduceIte, Bool.false_eq_true, one_mul]
        rw [ih ((gammaGen i).perm k), ite_eq_left hperm_le, hperm_val]
        by_cases hr1 : r % (2 * m) + 1 < 2 * m
        · have hr_succ : (r + 1) % (2 * m) = r % (2 * m) + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt hr1]
          have harg : 2 * m + (k.val - 1) - r % (2 * m) =
              2 * m + k.val - (r + 1) % (2 * m) := by
            rw [hr_succ]; omega
          rw [harg]
        · have hr_eq : r % (2 * m) + 1 = 2 * m := by omega
          have hr_succ : (r + 1) % (2 * m) = 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), hr_eq, Nat.mod_self]
          have harg : 2 * m + k.val - (r + 1) % (2 * m) =
              2 * m + (2 * m + (k.val - 1) - r % (2 * m)) := by
            rw [hr_succ]; omega
          rw [harg, signedShiftVal_add_left_two_mul]
    · have hik : i < k := lt_of_not_ge hki
      have hk0 : k.val ≠ 0 := by have : i.val < k.val := hik; omega
      simp only [ite_eq_right hki, gammaGen_sign, decide_eq_false hk0, Bool.false_eq_true,
        ↓reduceIte, one_mul, gammaGen_perm_of_gt hik]
      rw [ih k, ite_eq_right hki]

/-- Each Adin–Roichman generator $\gamma_i$ has order dividing `2 * i.val + 2`:
`(gammaGen i) ^ (2 * i.val + 2) = 1`. -/
@[simp, grind =] theorem gammaGen_pow_order (i : Fin n) :
    (gammaGen i) ^ (2 * i.val + 2) = 1 := by
  refine eq_one_of_forall_signedVal fun k ↦ ?_
  rw [gammaGen_pow_signedVal]
  have hmod : (2 * i.val + 2) % (2 * (i.val + 1)) = 0 := by
    rw [show 2 * i.val + 2 = 2 * (i.val + 1) by omega, Nat.mod_self]
  split_ifs with hki
  · rw [hmod, Nat.sub_zero, signedShiftVal_add_left_two_mul]
    have hlt1 : k.val < i.val + 1 := Nat.lt_succ_of_le hki
    have hlt2 : k.val < 2 * (i.val + 1) := by omega
    rw [signedShiftVal, Nat.mod_eq_of_lt hlt2, ite_eq_left hlt1]
  · rfl

/-- Exact signed value at `Fin.last n` of `(gammaGen (Fin.last n)) ^ r` for `r < 2 * n + 2`. -/
theorem gammaGen_last_pow_signedVal (n : ℕ) {r : ℕ} (hr : r < 2 * n + 2) :
    ((gammaGen (Fin.last n)) ^ r).signedVal (Fin.last n) =
      if r ≤ n then ((n - r : ℕ) : ℤ) + 1
      else -(((2 * n + 1 - r : ℕ) : ℤ) + 1) := by
  rw [gammaGen_pow_signedVal, ite_eq_left le_rfl, Fin.val_last]
  have hmod : r % (2 * (n + 1)) = r := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  by_cases hrn : r ≤ n
  · rw [ite_eq_left hrn]
    have harg : 2 * (n + 1) + n - r = 2 * (n + 1) + (n - r) := by omega
    rw [harg, signedShiftVal_add_left_two_mul]
    have hlt1 : n - r < n + 1 := by omega
    have hlt2 : n - r < 2 * (n + 1) := by omega
    rw [signedShiftVal, Nat.mod_eq_of_lt hlt2, ite_eq_left hlt1]
  · rw [ite_eq_right hrn]
    have hlt : 2 * (n + 1) + n - r < 2 * (n + 1) := by omega
    have hge : n + 1 ≤ 2 * (n + 1) + n - r := by omega
    rw [signedShiftVal, Nat.mod_eq_of_lt hlt, ite_eq_right (not_lt.mpr hge)]
    have heq : 2 * (n + 1) + n - r - (n + 1) = 2 * n + 1 - r := by omega
    rw [heq]

/-- On `Fin (2 * n + 2)`, the map `r ↦ ((gammaGen (Fin.last n)) ^ r).signedVal (Fin.last n)`
is injective. -/
theorem gammaGen_last_pow_signedVal_inj {n : ℕ} {r₁ r₂ : Fin (2 * n + 2)}
    (h : ((gammaGen (Fin.last n)) ^ r₁.val).signedVal (Fin.last n) =
      ((gammaGen (Fin.last n)) ^ r₂.val).signedVal (Fin.last n)) : r₁ = r₂ := by
  rw [gammaGen_last_pow_signedVal n r₁.isLt, gammaGen_last_pow_signedVal n r₂.isLt] at h
  ext
  split_ifs at h with h1 h2 <;> omega

end Generators

section Embedding

/-- Canonical embedding `SignedPerm n →* SignedPerm (n + 1)` acting on the first `n` coordinates
via `Fin.castSucc` and fixing `Fin.last n` positively. -/
def embedSucc {n : ℕ} : SignedPerm n →* SignedPerm (n + 1) where
  toFun a :=
    { perm :=
        { toFun := Fin.lastCases (Fin.last n) (fun i ↦ (a.perm i).castSucc)
          invFun := Fin.lastCases (Fin.last n) (fun i ↦ (a.perm.symm i).castSucc)
          left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
          right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
      sign := Fin.lastCases false a.sign }
  map_one' := by
    refine SignedPerm.ext (Equiv.Perm.ext (Fin.lastCases ?_ ?_)) (funext (Fin.lastCases ?_ ?_))
    · simp
    · intro i; simp
    · simp
    · intro i; simp
  map_mul' a b := by
    refine SignedPerm.ext (Equiv.Perm.ext (Fin.lastCases ?_ ?_)) (funext (Fin.lastCases ?_ ?_))
    · simp
    · intro i; simp
    · simp
    · intro i; simp

lemma embedSucc_def {n : ℕ} (a : SignedPerm n) :
    embedSucc a =
      ⟨{ toFun := Fin.lastCases (Fin.last n) (fun i ↦ (a.perm i).castSucc)
         invFun := Fin.lastCases (Fin.last n) (fun i ↦ (a.perm.symm i).castSucc)
         left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
         right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) },
       Fin.lastCases false a.sign⟩ := rfl

/-- Evaluation of `(embedSucc a).perm` on `k.castSucc`. -/
@[simp, grind =] lemma embedSucc_perm {n : ℕ} (a : SignedPerm n) (k : Fin n) :
    (embedSucc a).perm k.castSucc = (a.perm k).castSucc := by
  rw [embedSucc_def]; simp

/-- `(embedSucc a).perm` fixes `Fin.last n`. -/
@[simp, grind =] lemma embedSucc_perm_last {n : ℕ} (a : SignedPerm n) :
    (embedSucc a).perm (Fin.last n) = Fin.last n := by
  rw [embedSucc_def]; simp

/-- Evaluation of `(embedSucc a).sign` on `k.castSucc`. -/
@[simp, grind =] lemma embedSucc_sign {n : ℕ} (a : SignedPerm n) (k : Fin n) :
    (embedSucc a).sign k.castSucc = a.sign k := by
  rw [embedSucc_def]; simp

/-- `(embedSucc a).sign` is positive (`false`) at `Fin.last n`. -/
@[simp, grind =] lemma embedSucc_sign_last {n : ℕ} (a : SignedPerm n) :
    (embedSucc a).sign (Fin.last n) = false := by
  rw [embedSucc_def]; simp

/-- Signed value of `embedSucc a` at `k.castSucc` equals `a.signedVal k`. -/
@[simp, grind =] lemma embedSucc_signedVal_castSucc {n : ℕ} (a : SignedPerm n) (k : Fin n) :
    (embedSucc a).signedVal k.castSucc = a.signedVal k := by
  rw [signedVal_def, signedVal_def, embedSucc_sign, embedSucc_perm, Fin.val_castSucc]

/-- Signed value of `embedSucc a` at `Fin.last n` equals `n + 1`. -/
@[simp, grind =] lemma embedSucc_signedVal_last {n : ℕ} (a : SignedPerm n) :
    (embedSucc a).signedVal (Fin.last n) = (n : ℤ) + 1 := by
  rw [signedVal_def, embedSucc_sign_last, embedSucc_perm_last, Fin.val_last]
  simp

/-- Injectivity of the canonical embedding `SignedPerm.embedSucc`. -/
theorem embedSucc_injective {n : ℕ} : Function.Injective (@embedSucc n) := by
  intro a b h
  refine eq_of_forall_signedVal fun k ↦ ?_
  have hk := congrArg (fun x : SignedPerm (n + 1) ↦ x.signedVal k.castSucc) h
  simpa only [embedSucc_signedVal_castSucc] using hk

/-- Equality characterization for `embedSucc`. -/
@[simp, grind =] theorem embedSucc_inj {n : ℕ} {a b : SignedPerm n} :
    embedSucc a = embedSucc b ↔ a = b :=
  embedSucc_injective.eq_iff

/-- `embedSucc` maps `gammaGen i` to `gammaGen i.castSucc`. -/
@[simp, grind =] theorem embedSucc_gammaGen {n : ℕ} (i : Fin n) :
    embedSucc (gammaGen i) = gammaGen i.castSucc := by
  refine eq_of_forall_signedVal (Fin.lastCases ?_ fun k ↦ ?_)
  · have hlt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
    rw [embedSucc_signedVal_last, gammaGen_signedVal_of_gt hlt, Fin.val_last]
  · rw [embedSucc_signedVal_castSucc]
    by_cases hk0 : k.val = 0
    · have := i.neZero
      have hk_eq : k = 0 := Fin.ext (by simp [hk0])
      subst hk_eq
      rw [gammaGen_signedVal_zero, Fin.castSucc_zero, gammaGen_signedVal_zero, Fin.val_castSucc]
    · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hk_cast_pos : 0 < k.castSucc.val := by simpa only [Fin.val_castSucc] using hk_pos
      rcases le_or_gt k i with hki | hik
      · have hcast_le : k.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr hki
        rw [gammaGen_signedVal_of_pos_le hk_pos hki,
          gammaGen_signedVal_of_pos_le hk_cast_pos hcast_le, Fin.val_castSucc]
      · have hcast_lt : i.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hik
        rw [gammaGen_signedVal_of_gt hik, gammaGen_signedVal_of_gt hcast_lt, Fin.val_castSucc]

end Embedding

section NormalFormAndFlagMajor

private lemma list_finRange_succ_append (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  by_cases hin : i < n
  · have hlen : i < ((List.finRange n).map Fin.castSucc).length := by simp [hin]
    rw [List.getElem_append_left hlen]
    simp
  · have hi_eq : i = n := by simp only [List.length_finRange] at hi1; omega
    subst hi_eq
    have hlen : ((List.finRange i).map Fin.castSucc).length ≤ i := by simp
    rw [List.getElem_append_right hlen]
    simp; rfl

/-- Recursive product of Adin–Roichman generator powers $\gamma_{n-1}^{k_{n-1}} \cdots
\gamma_0^{k_0}$ from a sub-factorial tuple `k : ∀ i : Fin n, Fin (2 * i.val + 2)`. -/
def gammaWordProd : (n : ℕ) → (∀ i : Fin n, Fin (2 * i.val + 2)) → SignedPerm n
  | 0, _ => 1
  | n + 1, k =>
    gammaGen (Fin.last n) ^ (k (Fin.last n)).val *
      embedSucc (gammaWordProd n (fun i ↦ k i.castSucc))

@[simp, grind =] lemma gammaWordProd_zero (k : ∀ i : Fin 0, Fin (2 * i.val + 2)) :
    gammaWordProd 0 k = 1 := rfl

lemma gammaWordProd_succ (n : ℕ) (k : ∀ i : Fin (n + 1), Fin (2 * i.val + 2)) :
    gammaWordProd (n + 1) k =
      gammaGen (Fin.last n) ^ (k (Fin.last n)).val *
        embedSucc (gammaWordProd n (fun i ↦ k i.castSucc)) := rfl

/-- Evaluating `gammaWordProd n` at the zero tuple yields the identity `1 : SignedPerm n`. -/
@[simp, grind =] theorem gammaWordProd_zero_tuple (n : ℕ) :
    gammaWordProd n (fun _ ↦ 0) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gammaWordProd_succ, Fin.val_zero, pow_zero, one_mul, ih, map_one]

/-- The recursive definition `gammaWordProd n k` coincides with the descending list product
`((List.finRange n).reverse.map (fun i ↦ gammaGen i ^ (k i).val)).prod`. -/
theorem gammaWordProd_eq_list_prod (n : ℕ) (k : ∀ i : Fin n, Fin (2 * i.val + 2)) :
    gammaWordProd n k =
      ((List.finRange n).reverse.map (fun i ↦ gammaGen i ^ (k i).val)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gammaWordProd_succ, list_finRange_succ_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons]
    congr 1
    rw [ih (fun i ↦ k i.castSucc), map_list_prod]
    simp only [List.map_reverse, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    simp

/-- Injectivity of `gammaWordProd n`: every signed permutation has at most one Adin–Roichman
normal form $\gamma_{n-1}^{k_{n-1}} \cdots \gamma_0^{k_0}$. -/
theorem gammaWordProd_injective (n : ℕ) : Function.Injective (gammaWordProd n) := by
  induction n with
  | zero =>
    intro k₁ k₂ _
    exact Subsingleton.elim k₁ k₂
  | succ n ih =>
    intro k₁ k₂ h
    have hlast :
        ((gammaGen (Fin.last n)) ^ (k₁ (Fin.last n)).val).signedVal (Fin.last n) =
        ((gammaGen (Fin.last n)) ^ (k₂ (Fin.last n)).val).signedVal (Fin.last n) := by
      have hsv := congrArg (fun x : SignedPerm (n + 1) ↦ x.signedVal (Fin.last n)) h
      simpa only [gammaWordProd_succ, signedVal_mul, embedSucc_sign_last, embedSucc_perm_last,
        Bool.false_eq_true, ↓reduceIte, one_mul] using hsv
    have hk_last : k₁ (Fin.last n) = k₂ (Fin.last n) :=
      gammaGen_last_pow_signedVal_inj hlast
    rw [gammaWordProd_succ, gammaWordProd_succ, hk_last] at h
    have hcast : (fun i : Fin n ↦ k₁ i.castSucc) = (fun i : Fin n ↦ k₂ i.castSucc) :=
      ih (embedSucc_injective (mul_left_cancel h))
    funext j
    refine Fin.lastCases hk_last (fun i ↦ congrFun hcast i) j

private lemma card_gammaDomain_eq (n : ℕ) :
    Fintype.card (∀ i : Fin n, Fin (2 * i.val + 2)) = 2 ^ n * n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, pow_succ]
    ring

/-- The canonical bijection between sub-factorial coefficient tuples
`∀ i : Fin n, Fin (2 * i.val + 2)` and `SignedPerm n` induced by `gammaWordProd n`. -/
noncomputable def gammaFactEquiv (n : ℕ) : (∀ i : Fin n, Fin (2 * i.val + 2)) ≃ SignedPerm n :=
  Equiv.ofBijective (gammaWordProd n)
    ((Fintype.bijective_iff_injective_and_card (gammaWordProd n)).mpr
      ⟨gammaWordProd_injective n, by rw [card_gammaDomain_eq, SignedPerm.card_eq]⟩)

@[simp, grind =] lemma gammaFactEquiv_apply (n : ℕ) (k : ∀ i : Fin n, Fin (2 * i.val + 2)) :
    gammaFactEquiv n k = gammaWordProd n k := rfl

@[simp, grind =] lemma gammaFactEquiv_symm_gammaWordProd (n : ℕ)
    (k : ∀ i : Fin n, Fin (2 * i.val + 2)) :
    (gammaFactEquiv n).symm (gammaWordProd n k) = k :=
  (gammaFactEquiv n).symm_apply_apply k

@[simp, grind =] lemma gammaFactEquiv_symm_one (n : ℕ) :
    (gammaFactEquiv n).symm 1 = fun _ ↦ 0 := by
  rw [← gammaWordProd_zero_tuple n, gammaFactEquiv_symm_gammaWordProd]

/-- The flag-major index $\mathrm{fmaj}(w) = \sum_{i=0}^{n-1} k_i$ of a signed permutation
$w = \gamma_{n-1}^{k_{n-1}} \cdots \gamma_0^{k_0} \in B_n$. -/
noncomputable def flagMajor {n : ℕ} (w : SignedPerm n) : ℕ :=
  ∑ i : Fin n, ((gammaFactEquiv n).symm w i).val

lemma flagMajor_def {n : ℕ} (w : SignedPerm n) :
    w.flagMajor = ∑ i : Fin n, ((gammaFactEquiv n).symm w i).val := rfl

/-- The identity signed permutation has flag-major index `0`. -/
@[simp, grind =] theorem flagMajor_one (n : ℕ) : (1 : SignedPerm n).flagMajor = 0 := by
  simp [flagMajor_def]

/-- The flag-major index of an Adin–Roichman normal-form product `gammaWordProd n k` equals
the sum of its exponents `∑ i : Fin n, (k i).val`. -/
@[simp, grind =] theorem flagMajor_gammaWordProd {n : ℕ} (k : ∀ i : Fin n, Fin (2 * i.val + 2)) :
    (gammaWordProd n k).flagMajor = ∑ i : Fin n, (k i).val := by
  rw [flagMajor_def, gammaFactEquiv_symm_gammaWordProd]

/-- A signed permutation has flag-major index `0` if and only if it is the identity `1`. -/
@[simp, grind =] theorem flagMajor_eq_zero_iff {n : ℕ} (w : SignedPerm n) :
    w.flagMajor = 0 ↔ w = 1 := by
  constructor
  · intro h
    rw [flagMajor_def, Finset.sum_eq_zero_iff] at h
    have hsymm : (gammaFactEquiv n).symm w = fun _ ↦ 0 := by
      funext i
      exact Fin.ext (h i (Finset.mem_univ i))
    have hw := congrArg (gammaFactEquiv n) hsymm
    simpa only [Equiv.apply_symm_apply, gammaFactEquiv_apply, gammaWordProd_zero_tuple] using hw
  · rintro rfl; exact flagMajor_one n

private lemma sum_odd_fin_eq_sq (n : ℕ) : ∑ i : Fin n, (2 * i.val + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- Sharp $n^2$ upper bound on the flag-major index: `w.flagMajor ≤ n ^ 2` for every
`w : SignedPerm n`. -/
theorem flagMajor_le_sq {n : ℕ} (w : SignedPerm n) : w.flagMajor ≤ n ^ 2 := by
  rw [flagMajor_def, ← sum_odd_fin_eq_sq n]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlt := ((gammaFactEquiv n).symm w i).isLt
  omega

/-- The canonical embedding `embedSucc` preserves the flag-major index. -/
@[simp, grind =] theorem flagMajor_embedSucc {n : ℕ} (w : SignedPerm n) :
    (embedSucc w).flagMajor = w.flagMajor := by
  obtain ⟨k, rfl⟩ := (gammaFactEquiv n).surjective w
  let k' : ∀ i : Fin (n + 1), Fin (2 * i.val + 2) :=
    Fin.lastCases 0 fun i ↦ ⟨(k i).val, by simp only [Fin.val_castSucc]; exact (k i).isLt⟩
  have hword : embedSucc (gammaFactEquiv n k) = gammaWordProd (n + 1) k' := by
    rw [gammaFactEquiv_apply, gammaWordProd_succ]
    have hlast : k' (Fin.last n) = 0 := Fin.lastCases_last
    have hcast : (fun i : Fin n ↦ k' i.castSucc) = k := by
      funext i
      ext
      simp only [k', Fin.lastCases_castSucc]
    rw [hlast, hcast, Fin.val_zero, pow_zero, one_mul]
  rw [hword, flagMajor_gammaWordProd, gammaFactEquiv_apply, flagMajor_gammaWordProd,
    Fin.sum_univ_castSucc]
  simp [k']

/-- The flag-major index achieves its maximum value `n ^ 2` on `SignedPerm n`. -/
theorem exists_flagMajor_eq_sq (n : ℕ) : ∃ w : SignedPerm n, w.flagMajor = n ^ 2 := by
  refine ⟨gammaWordProd n fun i ↦ ⟨2 * i.val + 1, by omega⟩, ?_⟩
  rw [flagMajor_gammaWordProd]
  exact sum_odd_fin_eq_sq n

private lemma prod_fin_eq_prod_Icc {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∏ i : Fin n, f (i.val + 1) = ∏ i ∈ Finset.Icc 1 n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Mahonian generating function for the flag-major index over any commutative semiring `R`:
$\sum_{w \in B_n} q^{\mathrm{fmaj}(w)} = \prod_{i=1}^n \sum_{j=0}^{2i-1} q^j$. -/
theorem sum_pow_flagMajor {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ w : SignedPerm n, q ^ w.flagMajor) =
      ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (2 * i), q ^ j := by
  calc
    (∑ w : SignedPerm n, q ^ w.flagMajor)
        = ∑ k : ∀ i : Fin n, Fin (2 * i.val + 2), q ^ (gammaFactEquiv n k).flagMajor :=
      (Fintype.sum_equiv (gammaFactEquiv n) _ _ fun _ ↦ rfl).symm
    _ = ∑ k : ∀ i : Fin n, Fin (2 * i.val + 2), ∏ i : Fin n, q ^ (k i).val := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gammaFactEquiv_apply, flagMajor_gammaWordProd,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ (k i).val) q]
    _ = ∏ i : Fin n, ∑ x : Fin (2 * i.val + 2), q ^ x.val :=
      (Fintype.prod_sum fun (i : Fin n) (x : Fin (2 * i.val + 2)) ↦ q ^ x.val).symm
    _ = ∏ i : Fin n, ∑ j ∈ Finset.range (2 * (i.val + 1)), q ^ j := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range, show 2 * i.val + 2 = 2 * (i.val + 1) by omega]
    _ = ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (2 * i), q ^ j :=
      prod_fin_eq_prod_Icc (fun i ↦ ∑ j ∈ Finset.range (2 * i), q ^ j) n

end NormalFormAndFlagMajor

section Witnesses

/-- Concrete `SignedPerm 2` witness: `gammaGen 0` flips coordinate `0` and has `signedVal`
`(-1, +2)`. -/
theorem gammaGen_finTwo_zero_signedVal :
    (gammaGen (0 : Fin 2)).signedVal 0 = -1 ∧ (gammaGen (0 : Fin 2)).signedVal 1 = 2 := by
  refine ⟨?_, ?_⟩
  · simp
  · rw [gammaGen_signedVal_of_gt (by decide)]; rfl

/-- Concrete `SignedPerm 2` witness: `gammaGen 1` has `signedVal` `(-2, +1)`. -/
theorem gammaGen_finTwo_one_signedVal :
    (gammaGen (1 : Fin 2)).signedVal 0 = -2 ∧ (gammaGen (1 : Fin 2)).signedVal 1 = 1 := by
  refine ⟨?_, ?_⟩
  · simp
  · rw [gammaGen_signedVal_of_pos_le (by decide) le_rfl]; rfl

/-- Concrete `SignedPerm 2` non-commutativity witness: `gammaGen 0` and `gammaGen 1` do not
commute. -/
theorem gammaGen_finTwo_noncomm :
    gammaGen (0 : Fin 2) * gammaGen 1 ≠ gammaGen 1 * gammaGen 0 := by
  intro h
  have hv := congrArg (fun x : SignedPerm 2 ↦ x.signedVal 0) h
  rw [signedVal_mul, signedVal_mul] at hv
  simp only [gammaGen_sign, Fin.val_zero, decide_true, ↓reduceIte, gammaGen_perm_zero] at hv
  rw [gammaGen_signedVal_of_gt (by decide), gammaGen_signedVal_zero] at hv
  norm_num at hv

/-- Concrete `SignedPerm 2` witness: `(+2, +1)` equals `gammaGen 1 * gammaGen 0` and has
flag-major index `2`. -/
theorem flagMajor_finTwo_revPos :
    (⟨Equiv.swap 0 1, fun _ ↦ false⟩ : SignedPerm 2).flagMajor = 2 := by
  let k : ∀ i : Fin 2, Fin (2 * i.val + 2) := Fin.cons 1 (Fin.cons 1 finZeroElim)
  have heq : (⟨Equiv.swap 0 1, fun _ ↦ false⟩ : SignedPerm 2) = gammaWordProd 2 k := by
    refine eq_of_forall_signedVal fun j ↦ ?_
    rw [gammaWordProd_succ, gammaWordProd_succ, gammaWordProd_zero, map_one, mul_one]
    have hk0 : k (Fin.last 0).castSucc = 1 := rfl
    have hk1 : k (Fin.last 1) = 1 := rfl
    rw [hk1, hk0]
    simp only [Fin.val_one, pow_one, embedSucc_gammaGen, Fin.last_zero, Fin.castSucc_zero,
      show (Fin.last 1 : Fin 2) = 1 from rfl, signedVal_mul, gammaGen_sign]
    fin_cases j <;> simp [signedVal_def]
  rw [heq, flagMajor_gammaWordProd, Fin.sum_univ_two]
  rfl

private lemma finTwo_revNeg_eq :
    (⟨Equiv.swap 0 1, fun _ ↦ true⟩ : SignedPerm 2) =
      gammaWordProd 2 (Fin.cons 1 (Fin.cons 3 finZeroElim)) := by
  let k : ∀ i : Fin 2, Fin (2 * i.val + 2) := Fin.cons 1 (Fin.cons 3 finZeroElim)
  change (⟨Equiv.swap 0 1, fun _ ↦ true⟩ : SignedPerm 2) = gammaWordProd 2 k
  refine eq_of_forall_signedVal fun j ↦ ?_
  rw [gammaWordProd_succ, gammaWordProd_succ, gammaWordProd_zero, map_one, mul_one]
  have hk0 : k (Fin.last 0).castSucc = 1 := rfl
  have hk1 : k (Fin.last 1) = 3 := rfl
  rw [hk1, hk0]
  simp only [show (3 : Fin 4).val = 3 from rfl, show (1 : Fin 2).val = 1 from rfl, pow_one,
    embedSucc_gammaGen, Fin.last_zero, Fin.castSucc_zero,
    show (Fin.last 1 : Fin 2) = 1 from rfl]
  rw [signedVal_mul]
  have hpow : ∀ t : Fin 2, ((gammaGen (1 : Fin 2)) ^ 3).signedVal t =
      if t = 0 then 2 else -1 := by
    intro t
    rw [gammaGen_pow_signedVal]
    fin_cases t <;> simp [signedShiftVal]
  fin_cases j
  · have hl : (⟨Equiv.swap 0 1, fun _ ↦ true⟩ : SignedPerm 2).signedVal 0 = -2 := by
      simp [signedVal_def]
    dsimp; rw [hl]; simp [hpow]
  · have hl : (⟨Equiv.swap 0 1, fun _ ↦ true⟩ : SignedPerm 2).signedVal 1 = -1 := by
      simp [signedVal_def]
    dsimp; rw [hl]; simp [hpow]

/-- Concrete `SignedPerm 2` witness: full signed reversal `(-2, -1)` achieves the maximal
flag-major index `4` in `SignedPerm 2`. -/
theorem flagMajor_finTwo_revNeg :
    (⟨Equiv.swap 0 1, fun _ ↦ true⟩ : SignedPerm 2).flagMajor = 4 := by
  rw [finTwo_revNeg_eq, flagMajor_gammaWordProd, Fin.sum_univ_two]
  rfl

/-- Concrete `SignedPerm 3` order witness: `gammaGen 2` has `(gammaGen 2) ^ 6 = 1` while
`(gammaGen 2) ^ 3 ≠ 1`. -/
theorem gammaGen_finThree_two_order_witness :
    (gammaGen (2 : Fin 3)) ^ 6 = 1 ∧ (gammaGen (2 : Fin 3)) ^ 3 ≠ 1 := by
  refine ⟨gammaGen_pow_order (2 : Fin 3), fun h ↦ ?_⟩
  have hsv := congrArg (fun x : SignedPerm 3 ↦ x.signedVal 0) h
  rw [gammaGen_pow_signedVal, signedVal_one] at hsv
  simp [signedShiftVal] at hsv

/-- Concrete `SignedPerm 3` witness: `(gammaGen 2) ^ 3` has `flagMajor = 3`. -/
theorem flagMajor_finThree_gammaTwo_cube :
    ((gammaGen (2 : Fin 3)) ^ 3).flagMajor = 3 := by
  let k : ∀ i : Fin 3, Fin (2 * i.val + 2) :=
    Fin.cons 0 (Fin.cons 0 (Fin.cons 3 finZeroElim))
  have heq : (gammaGen (2 : Fin 3)) ^ 3 = gammaWordProd 3 k := by
    rw [gammaWordProd_succ, gammaWordProd_succ, gammaWordProd_succ, gammaWordProd_zero]
    have hk0 : k (Fin.last 0).castSucc.castSucc = 0 := rfl
    have hk1 : k (Fin.last 1).castSucc = 0 := rfl
    have hk2 : k (Fin.last 2) = 3 := rfl
    rw [hk2, hk1, hk0]
    simp
  rw [heq, flagMajor_gammaWordProd, Fin.sum_univ_three]
  rfl

/-- Concrete `SignedPerm 3` witness: the full signed reversal `signedRevRange 0 (Fin.last 2)`
achieves the maximal flag-major index `9 = 3 ^ 2` in `SignedPerm 3`. -/
theorem flagMajor_finThree_signedRevFull :
    (signedRevRange (0 : Fin 3) (Fin.last 2)).flagMajor = 9 := by
  let k : ∀ i : Fin 3, Fin (2 * i.val + 2) :=
    Fin.cons 1 (Fin.cons 3 (Fin.cons 5 finZeroElim))
  have heq : signedRevRange (0 : Fin 3) (Fin.last 2) = gammaWordProd 3 k := by
    refine eq_of_forall_signedVal fun j ↦ ?_
    rw [gammaWordProd_succ]
    have hk_tail : (fun i : Fin 2 ↦ k i.castSucc) = Fin.cons 1 (Fin.cons 3 finZeroElim) := by
      funext i; fin_cases i <;> rfl
    have hk2 : k (Fin.last 2) = 5 := rfl
    rw [hk2, hk_tail, ← finTwo_revNeg_eq, signedVal_mul]
    have hpow2 : ∀ t : Fin 3, ((gammaGen (2 : Fin 3)) ^ 5).signedVal t =
        if t = 0 then 2 else if t = 1 then 3 else -1 := by
      intro t
      rw [gammaGen_pow_signedVal]
      fin_cases t <;> simp [signedShiftVal]
    have hlhs : ∀ t : Fin 3, (signedRevRange (0 : Fin 3) (Fin.last 2)).signedVal t =
        -(3 - (t.val : ℤ)) := by
      intro t
      rw [signedVal_def, signedRevRange_sign, signedRevRange_perm,
        revRangePerm_apply_of_mem (Fin.zero_le t) (Fin.le_last t)]
      simp only [Fin.zero_le, Fin.le_last, and_self, decide_true, ↓reduceIte, Fin.val_zero,
        Fin.val_last, zero_add, neg_one_mul]
      omega
    have hperm : ∀ t : Fin 3,
        (embedSucc (⟨Equiv.swap 0 1, fun _ ↦ true⟩ : SignedPerm 2)).perm t =
          if t = 0 then 1 else if t = 1 then 0 else 2 := by
      intro t
      fin_cases t
      · exact embedSucc_perm _ 0
      · exact embedSucc_perm _ 1
      · exact embedSucc_perm_last _
    have hsign : ∀ t : Fin 3,
        (embedSucc (⟨Equiv.swap 0 1, fun _ ↦ true⟩ : SignedPerm 2)).sign t =
          if t = 2 then false else true := by
      intro t
      fin_cases t
      · exact embedSucc_sign _ 0
      · exact embedSucc_sign _ 1
      · exact embedSucc_sign_last _
    rw [hlhs, hperm, hsign]
    fin_cases j <;> simp [hpow2]
  rw [heq, flagMajor_gammaWordProd, Fin.sum_univ_three]
  rfl

end Witnesses

end SignedPerm
