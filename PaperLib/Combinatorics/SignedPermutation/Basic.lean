module

public import Mathlib.GroupTheory.Perm.Fin

/-!
# Signed Permutations, Hyperoctahedral Group, and Reversal Distance

This module develops the group theory and reversal combinatorics of signed permutations of
`Fin n`, modeled via `SignedPerm n` as the hyperoctahedral group $B_n \cong C_2 \wr S_n$
(`Equiv.Perm (Fin n)` with coordinate signs `Fin n → Bool`). It defines interval reversals
$\varrho_{i,j}$, reversal reachability, the unconditional $2n$ greedy sorting bound, and reversal
distance $d_r$.

## Main declarations

- `SignedPerm`, `SignedPerm.equivProd`, `SignedPerm.card_eq`, `SignedPerm.instGroup`,
  `SignedPerm.permHom`, `SignedPerm.signedVal`, `SignedPerm.IsNegative`: hyperoctahedral group,
  order `2 ^ n * n!`, signed values in `{±1, ..., ±n}`, and negativity predicate.
- `SignedPerm.revRangePerm`, `SignedPerm.signedRevRange`, `SignedPerm.reverseInterval`,
  `SignedPerm.reverseInterval_eq_mul_signedRevRange`: interval reversal $\varrho_{i,j}$,
  right-multiplication law, involution property, and `Fin.revPerm` bridge.
- `SignedPerm.IsReversalStep`, `SignedPerm.ReachableInSteps`,
  `SignedPerm.exists_reachableInSteps_one_le_two_mul`, `SignedPerm.exists_reachableInSteps_one`,
  `SignedPerm.reversalDist`: single-step reversal, $k$-step reachability, $2n$ sorting bound,
  reversal distance $d_r$, metric/inversion laws, and `SignedPerm 2` witnesses.
-/

@[expose] public section

/-- A signed permutation on `n` elements (element of the hyperoctahedral group
$B_n \cong C_2 \wr S_n$), given by an underlying permutation `perm : Equiv.Perm (Fin n)` and a sign
assignment `sign : Fin n → Bool` where `true` denotes a negative sign. -/
@[ext]
structure SignedPerm (n : ℕ) where
  /-- The underlying permutation on `Fin n`. -/
  perm : Equiv.Perm (Fin n)
  /-- The sign bit at each coordinate `k : Fin n` (`true` for negative, `false` for positive). -/
  sign : Fin n → Bool

namespace SignedPerm

section GroupAndValues

variable {n : ℕ}

/-- Equivalence between `SignedPerm n` and `Equiv.Perm (Fin n) × (Fin n → Bool)`. -/
def equivProd (n : ℕ) : SignedPerm n ≃ Equiv.Perm (Fin n) × (Fin n → Bool) where
  toFun a := (a.perm, a.sign)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma equivProd_apply (a : SignedPerm n) : equivProd n a = (a.perm, a.sign) := rfl

@[simp, grind =] lemma equivProd_symm_apply (p : Equiv.Perm (Fin n) × (Fin n → Bool)) :
    (equivProd n).symm p = ⟨p.1, p.2⟩ := rfl

/-- Decidable equality on `SignedPerm n` via its underlying permutation and sign vector. -/
instance instDecidableEq (n : ℕ) : DecidableEq (SignedPerm n) :=
  fun a b ↦ decidable_of_iff (a.perm = b.perm ∧ a.sign = b.sign)
    ⟨fun ⟨hp, hs⟩ ↦ SignedPerm.ext hp hs, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Finite type structure on `SignedPerm n` induced by `Equiv.Perm (Fin n) × (Fin n → Bool)`. -/
instance instFintype (n : ℕ) : Fintype (SignedPerm n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n) × (Fin n → Bool)) (equivProd n).symm

/-- The cardinality of the hyperoctahedral group `SignedPerm n` is `2 ^ n * n!`. -/
@[simp] theorem card_eq (n : ℕ) : Fintype.card (SignedPerm n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_congr (equivProd n), Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, mul_comm]

/-- The hyperoctahedral group structure on `SignedPerm n` ($B_n \cong C_2 \wr S_n$). -/
instance instGroup (n : ℕ) : Group (SignedPerm n) where
  one := ⟨1, fun _ ↦ false⟩
  mul a b := ⟨a.perm * b.perm, fun k ↦ xor (a.sign (b.perm k)) (b.sign k)⟩
  inv a := ⟨a.perm⁻¹, fun k ↦ a.sign (a.perm⁻¹ k)⟩
  mul_assoc a b c := SignedPerm.ext (mul_assoc a.perm b.perm c.perm)
    (funext fun k ↦ Bool.xor_assoc (a.sign (b.perm (c.perm k))) (b.sign (c.perm k)) (c.sign k))
  one_mul a := SignedPerm.ext (one_mul a.perm) (funext fun k ↦ Bool.false_xor (a.sign k))
  mul_one a := SignedPerm.ext (mul_one a.perm) (funext fun k ↦ Bool.xor_false (a.sign k))
  inv_mul_cancel a := SignedPerm.ext (inv_mul_cancel a.perm) (funext fun k ↦ by
    change xor (a.sign (a.perm⁻¹ (a.perm k))) (a.sign k) = false; simp)

/-- Default element of `SignedPerm n` is the identity signed permutation `1`. -/
instance instInhabited (n : ℕ) : Inhabited (SignedPerm n) := ⟨1⟩

lemma one_def (n : ℕ) : (1 : SignedPerm n) = ⟨1, fun _ ↦ false⟩ := rfl

lemma mul_def (a b : SignedPerm n) :
    a * b = ⟨a.perm * b.perm, fun k ↦ xor (a.sign (b.perm k)) (b.sign k)⟩ := rfl

lemma inv_def (a : SignedPerm n) : a⁻¹ = ⟨a.perm⁻¹, fun k ↦ a.sign (a.perm⁻¹ k)⟩ := rfl

lemma one_sign_def (n : ℕ) : (1 : SignedPerm n).sign = fun _ ↦ false := rfl

lemma mul_sign_def (a b : SignedPerm n) :
    (a * b).sign = fun k ↦ xor (a.sign (b.perm k)) (b.sign k) := rfl

lemma inv_sign_def (a : SignedPerm n) : a⁻¹.sign = fun k ↦ a.sign (a.perm⁻¹ k) := rfl

@[simp, grind =] lemma one_perm (n : ℕ) : (1 : SignedPerm n).perm = 1 := rfl

@[simp, grind =] lemma one_sign (n : ℕ) (k : Fin n) : (1 : SignedPerm n).sign k = false := rfl

@[simp, grind =] lemma mul_perm (a b : SignedPerm n) : (a * b).perm = a.perm * b.perm := rfl

@[simp, grind =] lemma mul_sign (a b : SignedPerm n) (k : Fin n) :
    (a * b).sign k = xor (a.sign (b.perm k)) (b.sign k) := rfl

@[simp, grind =] lemma inv_perm (a : SignedPerm n) : a⁻¹.perm = a.perm⁻¹ := rfl

@[simp, grind =] lemma inv_sign (a : SignedPerm n) (k : Fin n) :
    a⁻¹.sign k = a.sign (a.perm⁻¹ k) := rfl

/-- The canonical surjective group homomorphism `SignedPerm n →* Equiv.Perm (Fin n)` forgetting
the signs. -/
def permHom (n : ℕ) : SignedPerm n →* Equiv.Perm (Fin n) where
  toFun := SignedPerm.perm
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma permHom_apply (a : SignedPerm n) : permHom n a = a.perm := rfl

/-- The signed integer value at index `k : Fin n` of `a : SignedPerm n`, lying in
`{±1, ..., ±n}`. -/
def signedVal (a : SignedPerm n) (k : Fin n) : ℤ :=
  (if a.sign k then (-1 : ℤ) else 1) * (((a.perm k).val : ℤ) + 1)

lemma signedVal_def (a : SignedPerm n) (k : Fin n) :
    a.signedVal k = (if a.sign k then (-1 : ℤ) else 1) * (((a.perm k).val : ℤ) + 1) := rfl

@[simp, grind =] lemma signedVal_one (n : ℕ) (k : Fin n) :
    (1 : SignedPerm n).signedVal k = (k.val : ℤ) + 1 := by simp [signedVal_def]

/-- Every entry `a.signedVal k` of a signed permutation is nonzero. -/
theorem signedVal_ne_zero (a : SignedPerm n) (k : Fin n) : a.signedVal k ≠ 0 := by
  rw [signedVal_def]; split_ifs <;> omega

@[simp, grind =] lemma natAbs_signedVal (a : SignedPerm n) (k : Fin n) :
    (a.signedVal k).natAbs = (a.perm k).val + 1 := by
  rw [signedVal_def]; split_ifs
  · simp only [neg_one_mul, Int.natAbs_neg]; omega
  · simp only [one_mul]; omega

/-- Multiplication formula for `signedVal`: `(a * b).signedVal k` scales `a.signedVal (b.perm k)`
by the sign of `b` at `k`. -/
theorem signedVal_mul (a b : SignedPerm n) (k : Fin n) :
    (a * b).signedVal k = (if b.sign k then (-1 : ℤ) else 1) * a.signedVal (b.perm k) := by
  simp only [signedVal_def, mul_perm, Equiv.Perm.mul_apply, mul_sign]
  by_cases ha : a.sign (b.perm k) = true <;> by_cases hb : b.sign k = true <;> simp [ha, hb]

/-- A signed permutation is uniquely determined by its signed integer sequence `a.signedVal`. -/
theorem eq_of_forall_signedVal {a b : SignedPerm n}
    (h : ∀ k : Fin n, a.signedVal k = b.signedVal k) : a = b := by
  refine SignedPerm.ext (Equiv.Perm.ext fun k ↦ ?_) (funext fun k ↦ ?_)
  · have hnat := congrArg Int.natAbs (h k); simp only [natAbs_signedVal] at hnat
    exact Fin.ext (Nat.succ.inj hnat)
  · have hk := h k; simp only [signedVal_def] at hk
    by_cases ha : a.sign k = true <;> by_cases hb : b.sign k = true <;>
      simp [ha, hb] at hk ⊢ <;> omega

/-- A signed permutation whose signed integer sequence equals `1, 2, ..., n` is the identity `1`. -/
theorem eq_one_of_forall_signedVal {a : SignedPerm n}
    (h : ∀ k : Fin n, a.signedVal k = (k.val : ℤ) + 1) : a = 1 :=
  eq_of_forall_signedVal fun k ↦ (h k).trans (signedVal_one n k).symm

/-- Predicate asserting that coordinate `k : Fin n` of `a : SignedPerm n` carries a negative
sign. -/
def IsNegative (a : SignedPerm n) (k : Fin n) : Prop := a.sign k = true

lemma isNegative_def (a : SignedPerm n) (k : Fin n) : a.IsNegative k = (a.sign k = true) := rfl

@[simp, grind =] lemma isNegative_iff (a : SignedPerm n) (k : Fin n) :
    a.IsNegative k ↔ a.sign k = true := Iff.rfl

/-- Decidability of `a.IsNegative` for any `a : SignedPerm n`. -/
instance instDecidablePredIsNegative (a : SignedPerm n) : DecidablePred a.IsNegative :=
  fun k ↦ inferInstanceAs (Decidable (a.sign k = true))

/-- The identity signed permutation has no negative coordinates. -/
theorem not_isNegative_one (n : ℕ) (k : Fin n) : ¬ (1 : SignedPerm n).IsNegative k := by
  simp

/-- Equivalence between `a.IsNegative k` and `a.signedVal k < 0`. -/
theorem isNegative_iff_signedVal_lt_zero (a : SignedPerm n) (k : Fin n) :
    a.IsNegative k ↔ a.signedVal k < 0 := by
  rw [isNegative_iff, signedVal_def]; by_cases ha : a.sign k = true <;> simp [ha] <;> omega

/-- Non-vacuity witness on `SignedPerm 2`: a signed permutation with a negative coordinate. -/
theorem exists_isNegative_finTwo : ∃ (a : SignedPerm 2) (k : Fin 2), a.IsNegative k :=
  ⟨⟨1, fun k ↦ k == 0⟩, 0, rfl⟩

/-- Non-tautology witness on `SignedPerm 2`: a signed permutation with a positive coordinate. -/
theorem exists_not_isNegative_finTwo : ∃ (a : SignedPerm 2) (k : Fin 2), ¬ a.IsNegative k :=
  ⟨1, 0, by simp⟩

end GroupAndValues

section IntervalReversal

variable {n : ℕ}

/-- The interval reversal permutation on `Fin n` reversing indices `k` with `i ≤ k ≤ j` via
`k ↦ i + j - k` and fixing all indices outside `[i, j]`. Returns `1` when `j < i`. -/
def revRangePerm {n : ℕ} (i j : Fin n) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm
    (fun k ↦ if h : i ≤ k ∧ k ≤ j then
      ⟨i.val + j.val - k.val, Nat.lt_of_le_of_lt
        (Nat.sub_le_of_le_add ((Nat.add_le_add_right h.1 j.val).trans_eq (Nat.add_comm _ _)))
        j.isLt⟩
      else k)
    (fun k ↦ by
      dsimp only; split_ifs with h₁ h₂
      · ext; simp only; have hik : i.val ≤ k.val := h₁.1; have hkj : k.val ≤ j.val := h₁.2; omega
      · exfalso; apply h₂
        have hik : i.val ≤ k.val := h₁.1; have hkj : k.val ≤ j.val := h₁.2
        refine ⟨?_, ?_⟩ <;> simp only [Fin.le_def] <;> omega
      · rfl)

lemma revRangePerm_def (i j k : Fin n) :
    revRangePerm i j k = if h : i ≤ k ∧ k ≤ j then
      ⟨i.val + j.val - k.val, Nat.lt_of_le_of_lt
        (Nat.sub_le_of_le_add ((Nat.add_le_add_right h.1 j.val).trans_eq (Nat.add_comm _ _)))
        j.isLt⟩
      else k := rfl

/-- Natural-number value formula for `revRangePerm i j k`. -/
theorem val_revRangePerm (i j k : Fin n) :
    (revRangePerm i j k).val = if i ≤ k ∧ k ≤ j then i.val + j.val - k.val else k.val := by
  rw [revRangePerm_def]; split_ifs <;> rfl

/-- `revRangePerm i j` is an involution on `Fin n`. -/
theorem revRangePerm_involutive (i j : Fin n) : Function.Involutive (revRangePerm i j) :=
  (revRangePerm i j).left_inv

@[simp, grind =] lemma revRangePerm_apply_apply (i j k : Fin n) :
    revRangePerm i j (revRangePerm i j k) = k := revRangePerm_involutive i j k

/-- `revRangePerm i j` squares to the identity permutation. -/
@[simp, grind =] theorem revRangePerm_mul_self (i j : Fin n) :
    revRangePerm i j * revRangePerm i j = 1 := Equiv.Perm.ext fun k ↦ revRangePerm_apply_apply i j k

@[simp, grind =] theorem revRangePerm_inv (i j : Fin n) :
    (revRangePerm i j)⁻¹ = revRangePerm i j :=
  inv_eq_iff_mul_eq_one.mpr (revRangePerm_mul_self i j)

@[simp] theorem revRangePerm_symm (i j : Fin n) :
    (revRangePerm i j).symm = revRangePerm i j := rfl

/-- Evaluation of `revRangePerm i j` at an index `k` inside `[i, j]`. -/
theorem revRangePerm_apply_of_mem {i j k : Fin n} (hi : i ≤ k) (hj : k ≤ j) :
    revRangePerm i j k = ⟨i.val + j.val - k.val, Nat.lt_of_le_of_lt
      (Nat.sub_le_of_le_add ((Nat.add_le_add_right hi j.val).trans_eq (Nat.add_comm _ _)))
      j.isLt⟩ := by
  rw [revRangePerm_def, dite_eq_left]; exact ⟨hi, hj⟩

/-- `revRangePerm i j` fixes every index `k` outside `[i, j]`. -/
theorem revRangePerm_apply_of_not_mem {i j k : Fin n} (h : ¬ (i ≤ k ∧ k ≤ j)) :
    revRangePerm i j k = k := by
  rw [revRangePerm_def, dite_eq_right]; exact h

/-- `revRangePerm i j` maps `k` into `[i, j]` if and only if `k ∈ [i, j]`. -/
theorem mem_revRangePerm_iff {i j k : Fin n} :
    (i ≤ revRangePerm i j k ∧ revRangePerm i j k ≤ j) ↔ (i ≤ k ∧ k ≤ j) := by
  by_cases h : i ≤ k ∧ k ≤ j
  · rw [revRangePerm_apply_of_mem h.1 h.2]
    have hik : i.val ≤ k.val := h.1; have hkj : k.val ≤ j.val := h.2
    refine ⟨fun _ ↦ h, fun _ ↦ ⟨?_, ?_⟩⟩ <;> simp only [Fin.le_def] <;> omega
  · rw [revRangePerm_apply_of_not_mem h]

@[simp, grind =] lemma revRangePerm_apply_left {i j : Fin n} (hij : i ≤ j) :
    revRangePerm i j i = j := by ext; simp [val_revRangePerm, hij]

@[simp, grind =] lemma revRangePerm_apply_right {i j : Fin n} (hij : i ≤ j) :
    revRangePerm i j j = i := by ext; simp [val_revRangePerm, hij]

@[simp, grind =] theorem revRangePerm_self (i : Fin n) : revRangePerm i i = 1 := by
  ext k; by_cases hk : k = i
  · subst hk; simp
  · rw [revRangePerm_apply_of_not_mem (fun h ↦ hk (le_antisymm h.2 h.1)), Equiv.Perm.one_apply]

@[simp, grind =] theorem revRangePerm_eq_one_of_lt {i j : Fin n} (hij : j < i) :
    revRangePerm i j = 1 := by
  ext k; rw [revRangePerm_apply_of_not_mem (fun h ↦ not_lt_of_ge (h.1.trans h.2) hij),
    Equiv.Perm.one_apply]

/-- Full-interval reversal `revRangePerm 0 (Fin.last n)` on `Fin (n + 1)` coincides with
Mathlib's `Fin.revPerm`. -/
theorem revRangePerm_zero_last (n : ℕ) :
    revRangePerm (0 : Fin (n + 1)) (Fin.last n) = Fin.revPerm := by
  ext k
  simp only [val_revRangePerm, Fin.zero_le, Fin.le_last, and_self, ↓reduceIte, Fin.val_zero,
    Fin.val_last, zero_add, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- The signed interval reversal element $\varrho_{i,j} \in B_n$, reversing `[i, j]` and
negating all signs inside `[i, j]`. Equals `1` when `j < i`. -/
def signedRevRange {n : ℕ} (i j : Fin n) : SignedPerm n :=
  ⟨revRangePerm i j, fun k ↦ decide (i ≤ k ∧ k ≤ j)⟩

lemma signedRevRange_def (i j : Fin n) :
    signedRevRange i j = ⟨revRangePerm i j, fun k ↦ decide (i ≤ k ∧ k ≤ j)⟩ := rfl

@[simp, grind =] lemma signedRevRange_perm (i j : Fin n) :
    (signedRevRange i j).perm = revRangePerm i j := rfl

@[simp, grind =] lemma signedRevRange_sign (i j k : Fin n) :
    (signedRevRange i j).sign k = decide (i ≤ k ∧ k ≤ j) := rfl

/-- The signed interval reversal element `signedRevRange i j` is an involution in `SignedPerm n`. -/
@[simp, grind =] theorem signedRevRange_mul_self (i j : Fin n) :
    signedRevRange i j * signedRevRange i j = 1 := by
  refine SignedPerm.ext (by simp) (funext fun k ↦ ?_)
  simp only [mul_sign, signedRevRange_sign, signedRevRange_perm, one_sign]
  have hmem : decide (i ≤ revRangePerm i j k ∧ revRangePerm i j k ≤ j) =
      decide (i ≤ k ∧ k ≤ j) := by simp [mem_revRangePerm_iff]
  rw [hmem, Bool.xor_self]

@[simp, grind =] theorem signedRevRange_inv (i j : Fin n) :
    (signedRevRange i j)⁻¹ = signedRevRange i j :=
  inv_eq_iff_mul_eq_one.mpr (signedRevRange_mul_self i j)

@[simp, grind =] theorem signedRevRange_eq_one_of_lt {i j : Fin n} (hij : j < i) :
    signedRevRange i j = 1 := by
  refine SignedPerm.ext (by simp [hij]) (funext fun k ↦ ?_)
  simp only [signedRevRange_sign, one_sign, decide_eq_false_iff_not]
  exact fun h ↦ not_lt_of_ge (h.1.trans h.2) hij

/-- The result of applying the interval reversal $\varrho_{i,j}$ to `a : SignedPerm n`: reverses
the subarray on `[i, j]` and negates the signs of all entries in `[i, j]`. Leaves `a` unchanged
when `j < i`. -/
def reverseInterval (a : SignedPerm n) (i j : Fin n) : SignedPerm n :=
  ⟨a.perm * revRangePerm i j,
    fun k ↦ if i ≤ k ∧ k ≤ j then !(a.sign (revRangePerm i j k)) else a.sign (revRangePerm i j k)⟩

lemma reverseInterval_def (a : SignedPerm n) (i j : Fin n) :
    a.reverseInterval i j = ⟨a.perm * revRangePerm i j,
      fun k ↦ if i ≤ k ∧ k ≤ j then !(a.sign (revRangePerm i j k))
        else a.sign (revRangePerm i j k)⟩ := rfl

@[simp, grind =] lemma reverseInterval_perm (a : SignedPerm n) (i j : Fin n) :
    (a.reverseInterval i j).perm = a.perm * revRangePerm i j := rfl

@[simp, grind =] lemma reverseInterval_sign (a : SignedPerm n) (i j k : Fin n) :
    (a.reverseInterval i j).sign k =
      if i ≤ k ∧ k ≤ j then !(a.sign (revRangePerm i j k)) else a.sign (revRangePerm i j k) := rfl

/-- Applying an interval reversal to `a` coincides with right-multiplication by `signedRevRange i j`
in the hyperoctahedral group `SignedPerm n`. -/
theorem reverseInterval_eq_mul_signedRevRange (a : SignedPerm n) (i j : Fin n) :
    a.reverseInterval i j = a * signedRevRange i j := by
  refine SignedPerm.ext (by simp) (funext fun k ↦ ?_)
  simp only [reverseInterval_sign, mul_sign, signedRevRange_perm, signedRevRange_sign]
  by_cases h : i ≤ k ∧ k ≤ j <;> simp [h]

/-- Every interval reversal is an involution on `SignedPerm n`. -/
@[simp, grind =] theorem reverseInterval_reverseInterval (a : SignedPerm n) (i j : Fin n) :
    (a.reverseInterval i j).reverseInterval i j = a := by
  rw [reverseInterval_eq_mul_signedRevRange, reverseInterval_eq_mul_signedRevRange,
    mul_assoc, signedRevRange_mul_self, mul_one]

/-- Inside `[i, j]`, `reverseInterval a i j` reverses and negates the signed entries of `a`. -/
theorem signedVal_reverseInterval_of_mem {a : SignedPerm n} {i j k : Fin n}
    (hi : i ≤ k) (hj : k ≤ j) :
    (a.reverseInterval i j).signedVal k = - a.signedVal (revRangePerm i j k) := by
  rw [reverseInterval_eq_mul_signedRevRange, signedVal_mul]; simp [hi, hj]

/-- Outside `[i, j]`, `reverseInterval a i j` preserves the signed entries of `a`. -/
theorem signedVal_reverseInterval_of_not_mem {a : SignedPerm n} {i j k : Fin n}
    (h : ¬ (i ≤ k ∧ k ≤ j)) : (a.reverseInterval i j).signedVal k = a.signedVal k := by
  rw [reverseInterval_eq_mul_signedRevRange, signedVal_mul]
  simp [h, revRangePerm_apply_of_not_mem h]

@[simp, grind =] theorem reverseInterval_eq_self_of_lt {a : SignedPerm n} {i j : Fin n}
    (hij : j < i) : a.reverseInterval i j = a := by
  rw [reverseInterval_eq_mul_signedRevRange, signedRevRange_eq_one_of_lt hij, mul_one]

end IntervalReversal

section ReversalDistance

variable {n : ℕ}

/-- Single-step interval reversal relation: `b` is obtained from `a` by reversing a nonempty
interval `[i, j]` (`i ≤ j`). -/
def IsReversalStep {n : ℕ} (a b : SignedPerm n) : Prop :=
  ∃ i j : Fin n, i ≤ j ∧ b = a.reverseInterval i j

lemma isReversalStep_def (a b : SignedPerm n) :
    IsReversalStep a b = (∃ i j : Fin n, i ≤ j ∧ b = a.reverseInterval i j) := rfl

@[simp, grind =] lemma isReversalStep_iff {a b : SignedPerm n} :
    IsReversalStep a b ↔ ∃ i j : Fin n, i ≤ j ∧ b = a.reverseInterval i j := Iff.rfl

/-- Decidability of single-step interval reversal `IsReversalStep`. -/
instance instDecidableIsReversalStep (a b : SignedPerm n) : Decidable (IsReversalStep a b) :=
  decidable_of_iff (∃ i j : Fin n, i ≤ j ∧ b = a.reverseInterval i j) isReversalStep_iff.symm

/-- Any nonempty interval `[i, j]` gives a single reversal step `a → a.reverseInterval i j`. -/
theorem isReversalStep_reverseInterval (a : SignedPerm n) {i j : Fin n} (hij : i ≤ j) :
    IsReversalStep a (a.reverseInterval i j) := ⟨i, j, hij, rfl⟩

/-- `IsReversalStep` is symmetric. -/
@[symm] theorem IsReversalStep.symm {a b : SignedPerm n} (h : IsReversalStep a b) :
    IsReversalStep b a := by
  obtain ⟨i, j, hij, rfl⟩ := h; exact ⟨i, j, hij, (a.reverseInterval_reverseInterval i j).symm⟩

/-- Symmetry equivalence for `IsReversalStep`. -/
theorem isReversalStep_comm {a b : SignedPerm n} : IsReversalStep a b ↔ IsReversalStep b a :=
  ⟨IsReversalStep.symm, IsReversalStep.symm⟩

/-- Every single reversal step alters at least one sign or coordinate, so `IsReversalStep` is
irreflexive. -/
theorem not_isReversalStep_self (a : SignedPerm n) : ¬ IsReversalStep a a := by
  rintro ⟨i, j, hij, h⟩
  have hp : a.perm i = (a.reverseInterval i j).perm i := by rw [← h]
  simp only [reverseInterval_perm, Equiv.Perm.mul_apply, revRangePerm_apply_left hij] at hp
  obtain rfl : i = j := a.perm.injective hp
  have hs : a.sign i = (a.reverseInterval i i).sign i := by rw [← h]
  simp only [reverseInterval_sign, le_rfl, and_self, ↓reduceIte, revRangePerm_self,
    Equiv.Perm.one_apply] at hs
  cases hb : a.sign i <;> simp [hb] at hs

/-- Distinctness of endpoints of a single reversal step. -/
theorem IsReversalStep.ne {a b : SignedPerm n} (h : IsReversalStep a b) : a ≠ b :=
  fun hab ↦ not_isReversalStep_self a (hab ▸ h)

/-- Left multiplication in `SignedPerm n` preserves and reflects single reversal steps. -/
theorem isReversalStep_mul_left_iff (c a b : SignedPerm n) :
    IsReversalStep (c * a) (c * b) ↔ IsReversalStep a b := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨i, j, hij, h⟩ <;> refine ⟨i, j, hij, ?_⟩
  · rw [reverseInterval_eq_mul_signedRevRange, mul_assoc, ← reverseInterval_eq_mul_signedRevRange]
      at h
    exact mul_left_cancel h
  · rw [h, reverseInterval_eq_mul_signedRevRange, reverseInterval_eq_mul_signedRevRange, mul_assoc]

private lemma finTwo_ne_of_perm {a b : SignedPerm 2} (k : Fin 2) (h : a.perm k ≠ b.perm k) :
    a ≠ b := fun hab ↦ h (congrArg (fun x : SignedPerm 2 ↦ x.perm k) hab)

private lemma finTwo_ne_of_sign {a b : SignedPerm 2} (k : Fin 2) (h : a.sign k ≠ b.sign k) :
    a ≠ b := fun hab ↦ h (congrArg (fun x : SignedPerm 2 ↦ x.sign k) hab)

private lemma finTwo_not_isReversalStep {a b : SignedPerm 2}
    (h00 : b ≠ a.reverseInterval 0 0) (h01 : b ≠ a.reverseInterval 0 1)
    (h11 : b ≠ a.reverseInterval 1 1) : ¬ IsReversalStep a b := by
  rintro ⟨i, j, hij, rfl⟩
  fin_cases i <;> fin_cases j
  · exact h00 rfl
  · exact h01 rfl
  · exact absurd hij (by decide)
  · exact h11 rfl

/-- Non-vacuity witness on `SignedPerm 2`: two distinct elements linked by a reversal step. -/
theorem exists_isReversalStep_ne_finTwo : ∃ a b : SignedPerm 2, a ≠ b ∧ IsReversalStep a b :=
  ⟨1, (1 : SignedPerm 2).reverseInterval 0 1,
    (isReversalStep_reverseInterval (1 : SignedPerm 2) (by decide)).ne,
    isReversalStep_reverseInterval 1 (by decide)⟩

/-- Non-tautology witness on `SignedPerm 2`: two distinct elements not linked by any single
reversal step. -/
theorem exists_not_isReversalStep_ne_finTwo :
    ∃ a b : SignedPerm 2, a ≠ b ∧ ¬ IsReversalStep a b := by
  let a : SignedPerm 2 := ⟨Equiv.swap 0 1, fun _ ↦ false⟩
  refine ⟨a, 1, finTwo_ne_of_perm 0 (by simp [a]), finTwo_not_isReversalStep
    (finTwo_ne_of_perm 0 (by simp [a])) (finTwo_ne_of_sign 0 (by simp [a]))
    (finTwo_ne_of_perm 0 (by simp [a]))⟩

/-- `ReachableInSteps k a b` holds when `b` is obtained from `a` by a sequence of `k` interval
reversals. -/
def ReachableInSteps {n : ℕ} : ℕ → SignedPerm n → SignedPerm n → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c : SignedPerm n, IsReversalStep a c ∧ ReachableInSteps k c b

@[simp, grind =] lemma reachableInSteps_zero (a b : SignedPerm n) :
    ReachableInSteps 0 a b ↔ a = b := Iff.rfl

@[simp, grind =] lemma reachableInSteps_succ (k : ℕ) (a b : SignedPerm n) :
    ReachableInSteps (k + 1) a b ↔
      ∃ c : SignedPerm n, IsReversalStep a c ∧ ReachableInSteps k c b := Iff.rfl

/-- Decidability of `k`-step reversal reachability `ReachableInSteps k a b`. -/
instance instDecidableReachableInSteps (k : ℕ) (a b : SignedPerm n) :
    Decidable (ReachableInSteps k a b) :=
  match k with
  | 0 => inferInstanceAs (Decidable (a = b))
  | k + 1 =>
    have : DecidablePred (fun c : SignedPerm n ↦ ReachableInSteps k c b) :=
      fun c ↦ instDecidableReachableInSteps k c b
    inferInstanceAs (Decidable (∃ c : SignedPerm n, IsReversalStep a c ∧ ReachableInSteps k c b))

/-- Every signed permutation reaches itself in `0` reversal steps. -/
theorem ReachableInSteps.refl (a : SignedPerm n) : ReachableInSteps 0 a a := rfl

/-- A single reversal step witnesses `1`-step reachability. -/
theorem IsReversalStep.reachableInSteps_one {a b : SignedPerm n} (h : IsReversalStep a b) :
    ReachableInSteps 1 a b := ⟨b, h, rfl⟩

/-- Concatenation of `k`-step and `m`-step reversal chains yields a `(k + m)`-step chain. -/
theorem ReachableInSteps.trans {k m : ℕ} {a b c : SignedPerm n}
    (hab : ReachableInSteps k a b) (hbc : ReachableInSteps m b c) :
    ReachableInSteps (k + m) a c := by
  induction k generalizing a with
  | zero => rw [reachableInSteps_zero] at hab; subst hab; simpa using hbc
  | succ k ih =>
    obtain ⟨d, had, hdb⟩ := hab; rw [Nat.succ_add, reachableInSteps_succ]; exact ⟨d, had, ih hdb⟩

/-- Appending one reversal step to the end of a `k`-step chain yields a `(k + 1)`-step chain. -/
theorem ReachableInSteps.snoc {k : ℕ} {a b c : SignedPerm n}
    (hab : ReachableInSteps k a b) (hbc : IsReversalStep b c) :
    ReachableInSteps (k + 1) a c := hab.trans hbc.reachableInSteps_one

/-- `ReachableInSteps k` is symmetric. -/
@[symm] theorem ReachableInSteps.symm {k : ℕ} {a b : SignedPerm n}
    (h : ReachableInSteps k a b) : ReachableInSteps k b a := by
  induction k generalizing a with
  | zero => exact Eq.symm h
  | succ k ih => obtain ⟨c, hac, hcb⟩ := h; exact (ih hcb).snoc hac.symm

/-- Symmetry equivalence for `ReachableInSteps`. -/
theorem reachableInSteps_comm {k : ℕ} {a b : SignedPerm n} :
    ReachableInSteps k a b ↔ ReachableInSteps k b a :=
  ⟨ReachableInSteps.symm, ReachableInSteps.symm⟩

/-- Left multiplication preserves and reflects `k`-step reversal reachability. -/
theorem reachableInSteps_mul_left_iff (k : ℕ) (c a b : SignedPerm n) :
    ReachableInSteps k (c * a) (c * b) ↔ ReachableInSteps k a b := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    simp only [reachableInSteps_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, hstep, hreach⟩; refine ⟨c⁻¹ * d, ?_, ?_⟩
      · rwa [← isReversalStep_mul_left_iff c, mul_inv_cancel_left]
      · rw [← ih (c⁻¹ * d), mul_inv_cancel_left]; exact hreach
    · rintro ⟨d, hstep, hreach⟩
      exact ⟨c * d, (isReversalStep_mul_left_iff c a d).mpr hstep, (ih d).mpr hreach⟩

/-- Prefix-sorted invariant for the `2 * n` greedy sorting proof: positions `< m` agree with
the identity permutation and carry positive sign. -/
private def FixedPrefix (m : ℕ) (a : SignedPerm n) : Prop :=
  ∀ j : Fin n, j.val < m → a.perm j = j ∧ a.sign j = false

private theorem fixedPrefix_step {m : ℕ} (hm : m < n) {a : SignedPerm n} (ha : FixedPrefix m a) :
    ∃ d ≤ 2, ∃ b : SignedPerm n, ReachableInSteps d a b ∧ FixedPrefix (m + 1) b := by
  let mFin : Fin n := ⟨m, hm⟩
  let p : Fin n := a.perm.symm mFin
  have hle : mFin ≤ p := by
    by_contra hlt
    have hp_lt : p.val < m := Fin.lt_def.mp (lt_of_not_ge hlt)
    have : p = mFin := (ha p hp_lt).1.symm.trans (a.perm.apply_symm_apply mFin)
    omega
  have hstage1 : ∃ d₁ ≤ 1, ∃ a₁ : SignedPerm n,
      ReachableInSteps d₁ a a₁ ∧ a₁.perm mFin = mFin ∧ FixedPrefix m a₁ := by
    by_cases hp_eq : p = mFin
    · refine ⟨0, Nat.zero_le 1, a, ReachableInSteps.refl a, ?_, ha⟩
      nth_rw 1 [← hp_eq]; exact a.perm.apply_symm_apply mFin
    · let a₁ : SignedPerm n := a.reverseInterval mFin p
      refine ⟨1, le_rfl, a₁, (isReversalStep_reverseInterval a hle).reachableInSteps_one, ?_, ?_⟩
      · simp only [a₁, reverseInterval_perm, Equiv.Perm.mul_apply, revRangePerm_apply_left hle]
        exact a.perm.apply_symm_apply mFin
      · intro j hj
        have hnot : ¬ (mFin ≤ j ∧ j ≤ p) := fun h ↦ by have : m ≤ j.val := h.1; omega
        simp only [a₁, reverseInterval_perm, Equiv.Perm.mul_apply,
          revRangePerm_apply_of_not_mem hnot, reverseInterval_sign, hnot, ↓reduceIte]
        exact ha j hj
  obtain ⟨d₁, hd₁, a₁, hreach₁, ha₁_perm, ha₁_pref⟩ := hstage1
  have hstage2 : ∃ d₂ ≤ 1, ∃ b : SignedPerm n,
      ReachableInSteps d₂ a₁ b ∧ FixedPrefix (m + 1) b := by
    by_cases hs : a₁.sign mFin = false
    · refine ⟨0, Nat.zero_le 1, a₁, ReachableInSteps.refl a₁, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact ha₁_pref j hlt
      · obtain rfl : j = mFin := Fin.ext heq; exact ⟨ha₁_perm, hs⟩
    · have hs_true : a₁.sign mFin = true := Bool.eq_true_of_not_eq_false hs
      let b : SignedPerm n := a₁.reverseInterval mFin mFin
      refine ⟨1, le_rfl, b, (isReversalStep_reverseInterval a₁ le_rfl).reachableInSteps_one,
        fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hj_ne : j ≠ mFin := Fin.ne_of_lt hlt
        have hnot : ¬ (mFin ≤ j ∧ j ≤ mFin) := fun h ↦ hj_ne (le_antisymm h.2 h.1)
        simp only [b, reverseInterval_perm, revRangePerm_self, mul_one,
          reverseInterval_sign, hnot, ↓reduceIte, Equiv.Perm.one_apply]
        exact ha₁_pref j hlt
      · obtain rfl : j = mFin := Fin.ext heq; simp [b, ha₁_perm, hs_true]
  obtain ⟨d₂, hd₂, b, hreach₂, hb_pref⟩ := hstage2
  exact ⟨d₁ + d₂, by omega, b, hreach₁.trans hreach₂, hb_pref⟩

/-- Unconditional greedy sorting bound: every signed permutation on `n` elements can be sorted to
the identity `1` in at most `2 * n` interval reversals. -/
theorem exists_reachableInSteps_one_le_two_mul (a : SignedPerm n) :
    ∃ k ≤ 2 * n, ReachableInSteps k a 1 := by
  have hpref : ∀ m ≤ n, ∃ k ≤ 2 * m, ∃ b : SignedPerm n,
      ReachableInSteps k a b ∧ FixedPrefix m b := by
    intro m hm; induction m with
    | zero =>
      exact ⟨0, Nat.zero_le _, a, ReachableInSteps.refl a, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨k, hk, b₀, hreach₀, hpref₀⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨d, hd, b₁, hstep, hpref₁⟩ := fixedPrefix_step hm hpref₀
      exact ⟨k + d, by omega, b₁, hreach₀.trans hstep, hpref₁⟩
  obtain ⟨k, hk, b, hreach, hb⟩ := hpref n le_rfl
  have hb_eq : b = 1 :=
    SignedPerm.ext (Equiv.Perm.ext fun j ↦ (hb j j.isLt).1) (funext fun j ↦ (hb j j.isLt).2)
  subst hb_eq; exact ⟨k, hk, hreach⟩

/-- Every signed permutation on `n` elements can be sorted to `1` in finitely many reversals. -/
theorem exists_reachableInSteps_one (a : SignedPerm n) : ∃ k : ℕ, ReachableInSteps k a 1 :=
  let ⟨k, _, hk⟩ := a.exists_reachableInSteps_one_le_two_mul; ⟨k, hk⟩

/-- The reversal distance $d_r(a)$ of `a : SignedPerm n`: the minimum number of interval reversals
needed to transform `a` into the identity signed permutation `1`. -/
noncomputable def reversalDist {n : ℕ} (a : SignedPerm n) : ℕ :=
  @Nat.find _ (Classical.decPred _) a.exists_reachableInSteps_one

lemma reversalDist_def (a : SignedPerm n) :
    a.reversalDist = @Nat.find _ (Classical.decPred _) a.exists_reachableInSteps_one := rfl

/-- Any signed permutation `a` reaches `1` in `a.reversalDist` reversal steps. -/
theorem reachableInSteps_reversalDist (a : SignedPerm n) : ReachableInSteps a.reversalDist a 1 :=
  @Nat.find_spec _ (Classical.decPred _) a.exists_reachableInSteps_one

/-- Reversal distance is bounded above by the length of any sorting reversal sequence. -/
theorem reversalDist_le_of_reachableInSteps {a : SignedPerm n} {k : ℕ}
    (h : ReachableInSteps k a 1) : a.reversalDist ≤ k :=
  @Nat.find_min' _ (Classical.decPred _) a.exists_reachableInSteps_one k h

/-- Any sequence sorting `a` has length at least `a.reversalDist`. -/
theorem not_reachableInSteps_of_lt_reversalDist {a : SignedPerm n} {k : ℕ}
    (hk : k < a.reversalDist) : ¬ ReachableInSteps k a 1 :=
  @Nat.find_min _ (Classical.decPred _) a.exists_reachableInSteps_one k hk

/-- Exact characterization of `a.reversalDist = m`. -/
theorem reversalDist_eq_iff {a : SignedPerm n} {m : ℕ} :
    a.reversalDist = m ↔ ReachableInSteps m a 1 ∧ ∀ k < m, ¬ ReachableInSteps k a 1 :=
  ⟨fun h ↦ h ▸ ⟨a.reachableInSteps_reversalDist,
     fun _ hk ↦ not_reachableInSteps_of_lt_reversalDist hk⟩,
   fun ⟨hm, hlt⟩ ↦ le_antisymm (reversalDist_le_of_reachableInSteps hm)
     (le_of_not_gt fun h ↦ hlt _ h a.reachableInSteps_reversalDist)⟩

/-- Upper bound `a.reversalDist ≤ 2 * n` on reversal distance. -/
theorem reversalDist_le_two_mul (a : SignedPerm n) : a.reversalDist ≤ 2 * n :=
  let ⟨_, hk, hreach⟩ := a.exists_reachableInSteps_one_le_two_mul
  (reversalDist_le_of_reachableInSteps hreach).trans hk

/-- The identity signed permutation has reversal distance `0`. -/
@[simp] theorem reversalDist_one (n : ℕ) : (1 : SignedPerm n).reversalDist = 0 :=
  Nat.eq_zero_of_le_zero (reversalDist_le_of_reachableInSteps (ReachableInSteps.refl 1))

/-- A signed permutation has reversal distance `0` if and only if it is the identity `1`. -/
@[simp, grind =] theorem reversalDist_eq_zero_iff (a : SignedPerm n) :
    a.reversalDist = 0 ↔ a = 1 :=
  ⟨fun h ↦ by
     have hr := a.reachableInSteps_reversalDist; rw [h, reachableInSteps_zero] at hr; exact hr,
   fun h ↦ h ▸ reversalDist_one n⟩

/-- Triangle inequality for one reversal step: `IsReversalStep a b` implies
`a.reversalDist ≤ b.reversalDist + 1`. -/
theorem IsReversalStep.reversalDist_le_add_one {a b : SignedPerm n} (h : IsReversalStep a b) :
    a.reversalDist ≤ b.reversalDist + 1 :=
  reversalDist_le_of_reachableInSteps (by
    rw [Nat.add_comm]; exact h.reachableInSteps_one.trans b.reachableInSteps_reversalDist)

/-- Applying an interval reversal decreases reversal distance by at most `1`. -/
theorem reversalDist_le_reversalDist_reverseInterval_add_one (a : SignedPerm n) (i j : Fin n) :
    a.reversalDist ≤ (a.reverseInterval i j).reversalDist + 1 := by
  by_cases hij : i ≤ j
  · exact (isReversalStep_reverseInterval a hij).reversalDist_le_add_one
  · rw [reverseInterval_eq_self_of_lt (lt_of_not_ge hij)]; exact Nat.le_succ _

/-- Applying an interval reversal increases reversal distance by at most `1`. -/
theorem reversalDist_reverseInterval_le_add_one (a : SignedPerm n) (i j : Fin n) :
    (a.reverseInterval i j).reversalDist ≤ a.reversalDist + 1 := by
  simpa only [reverseInterval_reverseInterval] using
    reversalDist_le_reversalDist_reverseInterval_add_one (a.reverseInterval i j) i j

/-- Multi-step triangle inequality for reversal distance. -/
theorem ReachableInSteps.reversalDist_le_add {k : ℕ} {a b : SignedPerm n}
    (h : ReachableInSteps k a b) : a.reversalDist ≤ b.reversalDist + k :=
  reversalDist_le_of_reachableInSteps (by
    rw [Nat.add_comm]; exact h.trans b.reachableInSteps_reversalDist)

/-- Inversion preserves reversal distance: `a⁻¹.reversalDist = a.reversalDist`. -/
@[simp] theorem reversalDist_inv (a : SignedPerm n) : a⁻¹.reversalDist = a.reversalDist := by
  have hle : ∀ x : SignedPerm n, x⁻¹.reversalDist ≤ x.reversalDist := fun x ↦
    reversalDist_le_of_reachableInSteps ((reachableInSteps_mul_left_iff x.reversalDist x x⁻¹ 1).mp
      (by simpa only [mul_inv_cancel, mul_one, reachableInSteps_comm] using
        x.reachableInSteps_reversalDist))
  exact le_antisymm (hle a) (by simpa only [inv_inv] using hle a⁻¹)

/-- Submultiplicativity of reversal distance: `(a * b).reversalDist ≤ a.reversalDist +
b.reversalDist`. -/
theorem reversalDist_mul_le (a b : SignedPerm n) :
    (a * b).reversalDist ≤ a.reversalDist + b.reversalDist := by
  simpa only [mul_one] using
    ((reachableInSteps_mul_left_iff b.reversalDist a b 1).mpr
      b.reachableInSteps_reversalDist).reversalDist_le_add

private lemma finTwo_eq {a b : SignedPerm 2} (hp0 : a.perm 0 = b.perm 0)
    (hp1 : a.perm 1 = b.perm 1) (hs0 : a.sign 0 = b.sign 0) (hs1 : a.sign 1 = b.sign 1) :
    a = b :=
  SignedPerm.ext (Equiv.Perm.ext fun j ↦ by fin_cases j <;> assumption)
    (funext fun j ↦ by fin_cases j <;> assumption)

private lemma finTwo_not_dist_one {a : SignedPerm 2} (h00 : 1 ≠ a.reverseInterval 0 0)
    (h01 : 1 ≠ a.reverseInterval 0 1) (h11 : 1 ≠ a.reverseInterval 1 1) :
    ¬ ReachableInSteps 1 a 1 :=
  fun ⟨_, hd, h⟩ ↦ finTwo_not_isReversalStep h00 h01 h11 (h ▸ hd)

/-- Concrete `SignedPerm 2` witness of reversal distance `1` (full interval reversal `-2, -1`). -/
theorem reversalDist_finTwo_revNeg :
    (⟨Equiv.swap 0 1, fun _ ↦ true⟩ : SignedPerm 2).reversalDist = 1 := by
  refine reversalDist_eq_iff.mpr ⟨⟨1, ⟨0, 1, by decide, ?_⟩, rfl⟩, fun k hk ↦ ?_⟩
  · exact finTwo_eq (by simp) (by simp) (by simp) (by simp)
  · obtain rfl : k = 0 := by omega
    exact finTwo_ne_of_perm 0 (by simp)

/-- Concrete `SignedPerm 2` witness of reversal distance `1` (single sign flip `-1, +2`). -/
theorem reversalDist_finTwo_flipZero :
    (⟨1, fun k ↦ k == 0⟩ : SignedPerm 2).reversalDist = 1 := by
  refine reversalDist_eq_iff.mpr ⟨⟨1, ⟨0, 0, le_rfl, ?_⟩, rfl⟩, fun k hk ↦ ?_⟩
  · exact finTwo_eq (by simp) (by simp) (by simp) (by simp)
  · obtain rfl : k = 0 := by omega
    exact finTwo_ne_of_sign 0 (by simp)

/-- Concrete `SignedPerm 2` witness of reversal distance `2` (`-2, +1`). -/
theorem reversalDist_finTwo_revPosNeg :
    (⟨Equiv.swap 0 1, fun k ↦ k == 0⟩ : SignedPerm 2).reversalDist = 2 := by
  let c : SignedPerm 2 := ⟨Equiv.swap 0 1, fun _ ↦ true⟩
  refine reversalDist_eq_iff.mpr ⟨⟨c, ⟨1, 1, le_rfl, ?_⟩, ⟨1, ⟨0, 1, by decide, ?_⟩, rfl⟩⟩, ?_⟩
  · exact finTwo_eq (by simp [c]) (by simp [c]) (by simp [c]) (by simp [c])
  · exact finTwo_eq (by simp [c]) (by simp [c]) (by simp [c]) (by simp [c])
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · obtain rfl : k = 0 := by omega
      exact finTwo_ne_of_perm 0 (by simp)
    · exact finTwo_not_dist_one (finTwo_ne_of_perm 0 (by simp))
        (finTwo_ne_of_sign 0 (by simp)) (finTwo_ne_of_perm 0 (by simp))

/-- Concrete `SignedPerm 2` witness of reversal distance `3` (`+2, +1`, achieving the diameter of
$B_2$). -/
theorem reversalDist_finTwo_revPos :
    (⟨Equiv.swap 0 1, fun _ ↦ false⟩ : SignedPerm 2).reversalDist = 3 := by
  let a : SignedPerm 2 := ⟨Equiv.swap 0 1, fun _ ↦ false⟩
  let c₁ : SignedPerm 2 := ⟨1, fun _ ↦ true⟩
  let c₂ : SignedPerm 2 := ⟨1, fun k ↦ k == 1⟩
  refine reversalDist_eq_iff.mpr
    ⟨⟨c₁, ⟨0, 1, by decide, ?_⟩, ⟨c₂, ⟨0, 0, le_rfl, ?_⟩, ⟨1, ⟨1, 1, le_rfl, ?_⟩, rfl⟩⟩⟩, ?_⟩
  · exact finTwo_eq (by simp [c₁]) (by simp [c₁]) (by simp [c₁]) (by simp [c₁])
  · exact finTwo_eq (by simp [c₁, c₂]) (by simp [c₁, c₂]) (by simp [c₁, c₂]) (by simp [c₁, c₂])
  · exact finTwo_eq (by simp [c₂]) (by simp [c₂]) (by simp [c₂]) (by simp [c₂])
  · intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact finTwo_ne_of_perm 0 (by simp)
    · exact finTwo_not_dist_one (finTwo_ne_of_perm 0 (by simp))
        (finTwo_ne_of_sign 0 (by simp)) (finTwo_ne_of_perm 0 (by simp))
    · rintro ⟨b, ⟨i₁, j₁, h₁, rfl⟩, ⟨d, ⟨i₂, j₂, h₂, hd⟩, rfl⟩⟩
      have hd' : ((a.reverseInterval i₁ j₁).reverseInterval i₂ j₂).perm 0 = 0 ∧
          ((a.reverseInterval i₁ j₁).reverseInterval i₂ j₂).sign 0 = false ∧
          ((a.reverseInterval i₁ j₁).reverseInterval i₂ j₂).sign 1 = false := by
        rw [← hd]; simp
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [a] at h₁ h₂ hd'

end ReversalDistance
end SignedPerm
