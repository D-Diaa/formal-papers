module

public import PaperLib.Algebra.DifferentialGraded.LInfinity.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.GroupTheory.Perm.SumCongr

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Block Permutations, Zero-Insertions, and Three-Block Unshuffles

This module develops block-sum embeddings, zero-index insertion and twisting maps, unshuffle
coset representatives, three-block unshuffle factorizations, and adjacent block transpositions
on `Equiv.Perm (Fin N)` over arbitrary additive commutative groups, under standard Lean axioms.

## Main declarations

* `Equiv.Perm.blockDiagPerm`, `Equiv.Perm.blockDiagPerm_sign`, `Equiv.Perm.blockDiagPerm_mul`,
  `Equiv.Perm.blockDiagPerm_one`, `Equiv.Perm.blockDiagPerm_inv`,
  `Equiv.Perm.blockDiagPerm_apply_left_val`, `Equiv.Perm.blockDiagPerm_apply_right_val`,
  `Equiv.Perm.blockDiagPerm_apply_right_one`:
  block-diagonal product of permutations in `Perm (Fin n)` and `Perm (Fin (N - n))`.
* `Equiv.Perm.padZero`, `Equiv.Perm.twistZero`, `Equiv.Perm.mem_unshuffleFinset_padZero`,
  `Equiv.Perm.mem_unshuffleFinset_twistZero`, `Equiv.Perm.unshuffle_zero_or_n`:
  injecting `(n - 1)`- and `n`-unshuffles into `n`-unshuffles of `Fin (m + n - 1)` by placing `0`
  at index `0` or index `n`.
* `Equiv.Perm.unshuffleProj`, `Equiv.Perm.unshuffleProj_mem`,
  `Equiv.Perm.eq_of_unshuffle_mul_blockDiagPerm`:
  canonical `(n, N - n)`-unshuffle coset representative via `Tuple.sort`.
* `Equiv.Perm.IsUnshuffle3`, `Equiv.Perm.unshuffle3Finset`, `Equiv.Perm.sum_unshuffle_left`,
  `Equiv.Perm.sum_unshuffle_right`:
  two-stage unshuffle factorization over three-block unshuffles.
* `Equiv.Perm.blockSwap`, `Equiv.Perm.blockSwap_sign`, `Equiv.Perm.sum_unshuffle3_blockSwap`,
  `Equiv.Perm.sum_unshuffle_permCongr`, `Equiv.Perm.sum_unshuffle3_permCongr`:
  adjacent block transposition on three-block unshuffles with sign `(-1)^(p * q)`.
-/

public section

open scoped BigOperators

namespace Equiv.Perm

open PaperLib.Equiv.Perm

private lemma mem_unshuffle_iff {p N : ℕ} {σ : Equiv.Perm (Fin N)} :
    σ ∈ unshuffleFinset p N ↔
      (∀ ⦃a b : Fin N⦄, a.1 < p → b.1 < p → a.1 < b.1 → (σ a).1 < (σ b).1) ∧
      (∀ ⦃a b : Fin N⦄, p ≤ a.1 → p ≤ b.1 → a.1 < b.1 → (σ a).1 < (σ b).1) := by
  rw [mem_unshuffleFinset, isUnshuffle_iff]; simp only [Fin.lt_def]

/-! ### 1. Block-diagonal permutations -/

/-- Block-diagonal embedding of `α : Equiv.Perm (Fin n)` and `β : Equiv.Perm (Fin (N - n))`
into `Equiv.Perm (Fin N)` when `n ≤ N`. -/
@[expose] def blockDiagPerm (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n))) : Equiv.Perm (Fin N) :=
  (finCongr (Nat.add_sub_of_le hn)).permCongr (finSumPerm α β)

/-- Definitional unfolding of `Equiv.Perm.blockDiagPerm`. -/
theorem blockDiagPerm_def (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n))) :
    blockDiagPerm n N hn α β =
      (finCongr (Nat.add_sub_of_le hn)).permCongr (finSumPerm α β) := rfl

/-- Sign of a block-diagonal permutation `Equiv.Perm.blockDiagPerm`. -/
theorem blockDiagPerm_sign (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n))) :
    sign (blockDiagPerm n N hn α β) = sign α * sign β := by
  rw [blockDiagPerm_def, sign_permCongr, sign_finSumPerm]

/-- Multiplicativity of `Equiv.Perm.blockDiagPerm`. -/
theorem blockDiagPerm_mul (n N : ℕ) (hn : n ≤ N)
    (α₁ α₂ : Equiv.Perm (Fin n)) (β₁ β₂ : Equiv.Perm (Fin (N - n))) :
    blockDiagPerm n N hn (α₁ * α₂) (β₁ * β₂) =
      blockDiagPerm n N hn α₁ β₁ * blockDiagPerm n N hn α₂ β₂ := by
  rw [blockDiagPerm_def, blockDiagPerm_def, blockDiagPerm_def, ← finSumPerm_mul]
  ext i; simp only [mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Identity property of `Equiv.Perm.blockDiagPerm`. -/
@[simp] theorem blockDiagPerm_one (n N : ℕ) (hn : n ≤ N) : blockDiagPerm n N hn 1 1 = 1 := by
  ext i; simp [blockDiagPerm_def, Equiv.permCongr_apply]

/-- Inverse of `Equiv.Perm.blockDiagPerm`. -/
theorem blockDiagPerm_inv (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n))) :
    (blockDiagPerm n N hn α β)⁻¹ = blockDiagPerm n N hn α⁻¹ β⁻¹ :=
  (eq_inv_of_mul_eq_one_left <| by
    rw [← blockDiagPerm_mul, inv_mul_cancel, inv_mul_cancel, blockDiagPerm_one]).symm

/-- Action of `Equiv.Perm.blockDiagPerm` on the first block `i < n`. -/
theorem blockDiagPerm_apply_left_val (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n))) {i : Fin N} (hi : i.1 < n) :
    blockDiagPerm n N hn α β i = ⟨(α ⟨i.1, hi⟩).1, lt_of_lt_of_le (α ⟨i.1, hi⟩).2 hn⟩ := by
  conv_lhs =>
    rw [show i = finCongr (Nat.add_sub_of_le hn) (Fin.castAdd (N - n) ⟨i.1, hi⟩) from Fin.ext rfl]
  rw [blockDiagPerm_def, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    finSumPerm_apply_castAdd]; rfl

/-- Action of `Equiv.Perm.blockDiagPerm` on the second block `n ≤ i`. -/
theorem blockDiagPerm_apply_right_val (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n))) {i : Fin N} (hi : n ≤ i.1) :
    blockDiagPerm n N hn α β i = ⟨n + (β ⟨i.1 - n, by omega⟩).1, by omega⟩ := by
  conv_lhs =>
    rw [show i = finCongr (Nat.add_sub_of_le hn) (Fin.natAdd n ⟨i.1 - n, by omega⟩) from
      Fin.ext (by simp [Nat.add_sub_of_le hi])]
  rw [blockDiagPerm_def, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    finSumPerm_apply_natAdd]; rfl

/-- Action of `Equiv.Perm.blockDiagPerm n N hn α 1` on the second block `n ≤ i`. -/
theorem blockDiagPerm_apply_right_one (n N : ℕ) (hn : n ≤ N)
    (α : Equiv.Perm (Fin n)) {i : Fin N} (hi : n ≤ i.1) :
    blockDiagPerm n N hn α 1 i = i :=
  Fin.ext (by rw [blockDiagPerm_apply_right_val n N hn α 1 hi]; simp; omega)

/-! ### 2. Zero-padding and zero-twisting maps -/

/-- Embedding `Equiv.Perm (Fin (k - 1)) → Equiv.Perm (Fin k)` fixing `0` and shifting
`i ↦ i + 1`. -/
@[expose] def padZero {k : ℕ} (hk : 1 ≤ k) (δ : Equiv.Perm (Fin (k - 1))) :
    Equiv.Perm (Fin k) :=
  blockDiagPerm 1 k hk 1 δ

/-- Definitional unfolding of `Equiv.Perm.padZero`. -/
theorem padZero_def {k : ℕ} (hk : 1 ≤ k) (δ : Equiv.Perm (Fin (k - 1))) :
    padZero hk δ = blockDiagPerm 1 k hk 1 δ := rfl

/-- Sign invariance of `Equiv.Perm.padZero`. -/
theorem padZero_sign {k : ℕ} (hk : 1 ≤ k) (δ : Equiv.Perm (Fin (k - 1))) :
    sign (padZero hk δ) = sign δ := by
  rw [padZero_def, blockDiagPerm_sign, sign_one, one_mul]

/-- Value formula for `Equiv.Perm.padZero`. -/
theorem padZero_val {k : ℕ} (hk : 1 ≤ k) (δ : Equiv.Perm (Fin (k - 1))) (i : Fin k) :
    (padZero hk δ i).1 = if _hi : i.1 = 0 then 0 else (δ ⟨i.1 - 1, by omega⟩).1 + 1 := by
  by_cases hi : i.1 = 0
  · simp [hi, padZero_def, blockDiagPerm_apply_left_val 1 k hk 1 δ (by omega : i.1 < 1)]
  · simp [hi, padZero_def, blockDiagPerm_apply_right_val 1 k hk 1 δ (by omega : 1 ≤ i.1)]; omega

/-- Injectivity of `Equiv.Perm.padZero`. -/
theorem padZero_inj {k : ℕ} (hk : 1 ≤ k) {δ₁ δ₂ : Equiv.Perm (Fin (k - 1))}
    (h : padZero hk δ₁ = padZero hk δ₂) : δ₁ = δ₂ := Equiv.ext fun i ↦ Fin.ext <| by
  have h1 := congrArg (fun π : Equiv.Perm (Fin k) ↦ (π ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1) h
  simp only [padZero_val, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel, Fin.eta] at h1; omega

/-- Surjectivity of `Equiv.Perm.padZero` onto permutations fixing `0`. -/
theorem padZero_surj {k : ℕ} (hk : 1 ≤ k) {τ : Equiv.Perm (Fin k)}
    (h0 : τ ⟨0, hk⟩ = ⟨0, hk⟩) : ∃ δ : Equiv.Perm (Fin (k - 1)), padZero hk δ = τ := by
  have hpos (i : Fin (k - 1)) : 1 ≤ (τ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 :=
    Nat.pos_of_ne_zero fun hv ↦ by
      have := congrArg Fin.val (τ.injective ((Fin.ext hv).trans h0.symm)); simp at this
  let f : Fin (k - 1) → Fin (k - 1) := fun i ↦
    ⟨(τ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1 - 1, by
      have := (τ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).2; have := hpos i; omega⟩
  have hf : Function.Injective f := fun i j h ↦ Fin.ext <| by
    have := hpos i; have := hpos j; have := congrArg Fin.val h; dsimp [f] at this
    have hi := congrArg Fin.val (τ.injective (Fin.ext (by omega :
      (τ ⟨i.1 + 1, _⟩).1 = (τ ⟨j.1 + 1, _⟩).1)))
    dsimp only at hi; omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), Equiv.ext fun a ↦
    Fin.ext ?_⟩
  rw [padZero_val]; split_ifs with ha
  · rw [show a = ⟨0, hk⟩ from Fin.ext ha, h0]
  · have := hpos ⟨a.1 - 1, by omega⟩
    have ha' : (⟨a.1 - 1 + 1, Nat.add_lt_of_lt_sub (by have := a.2; omega)⟩ : Fin k) = a :=
      Fin.ext (by simp; omega)
    change (f ⟨a.1 - 1, by omega⟩).1 + 1 = (τ a).1; dsimp [f]; rw [ha'] at this ⊢; omega

/-- Unshuffle characterization of `Equiv.Perm.padZero`. -/
theorem mem_unshuffleFinset_padZero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (δ : Equiv.Perm (Fin (m + n - 1 - 1))) :
    padZero (by omega : 1 ≤ m + n - 1) δ ∈ unshuffleFinset n (m + n - 1) ↔
      δ ∈ unshuffleFinset (n - 1) (m + n - 1 - 1) := by
  rw [mem_unshuffle_iff, mem_unshuffle_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun a b ha hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · have h := @h1 ⟨a.1 + 1, Nat.add_lt_of_lt_sub a.2⟩ ⟨b.1 + 1, Nat.add_lt_of_lt_sub b.2⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    simp only [padZero_val, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta] at h; omega
  · have h := @h2 ⟨a.1 + 1, Nat.add_lt_of_lt_sub a.2⟩ ⟨b.1 + 1, Nat.add_lt_of_lt_sub b.2⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    simp only [padZero_val, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta] at h; omega
  · simp only [padZero_val]; split_ifs <;> try omega
    have := @h1 ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega); omega
  · simp only [padZero_val]; split_ifs <;> try omega
    have := @h2 ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega); omega

/-- Embedding `Equiv.Perm (Fin (m + n - 1 - 1)) → Equiv.Perm (Fin (m + n - 1))` placing `0`
at index `n` and shifting indices `< n` up by `1`. -/
@[expose] def twistZero {m n : ℕ} (hm2 : 2 ≤ m) (hn : 1 ≤ n)
    (δ : Equiv.Perm (Fin (m + n - 1 - 1))) : Equiv.Perm (Fin (m + n - 1)) :=
  padZero (by omega) δ * blockDiagPerm (n + 1) (m + n - 1) (by omega) (finRotate (n + 1)) 1

/-- Definitional unfolding of `Equiv.Perm.twistZero`. -/
theorem twistZero_def {m n : ℕ} (hm2 : 2 ≤ m) (hn : 1 ≤ n)
    (δ : Equiv.Perm (Fin (m + n - 1 - 1))) :
    twistZero hm2 hn δ =
      padZero (by omega) δ *
        blockDiagPerm (n + 1) (m + n - 1) (by omega) (finRotate (n + 1)) 1 := rfl

/-- Sign formula for `Equiv.Perm.twistZero`. -/
theorem twistZero_sign {m n : ℕ} (hm2 : 2 ≤ m) (hn : 1 ≤ n)
    (δ : Equiv.Perm (Fin (m + n - 1 - 1))) :
    sign (twistZero hm2 hn δ) = (-1 : ℤˣ) ^ n * sign δ := by
  rw [twistZero_def, sign_mul, padZero_sign, blockDiagPerm_sign, sign_finRotate,
    sign_one, mul_one, mul_comm, Nat.add_sub_cancel]

/-- Value formula for `Equiv.Perm.twistZero`. -/
theorem twistZero_val {m n : ℕ} (hm2 : 2 ≤ m) (hn : 1 ≤ n)
    (δ : Equiv.Perm (Fin (m + n - 1 - 1))) (i : Fin (m + n - 1)) :
    (twistZero hm2 hn δ i).1 =
      if _hi : i.1 < n then (δ ⟨i.1, by omega⟩).1 + 1
      else if _hi2 : i.1 = n then 0 else (δ ⟨i.1 - 1, by omega⟩).1 + 1 := by
  rw [twistZero_def, mul_apply]; split_ifs with hi hi2
  · have hrot : finRotate (n + 1) ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := Fin.ext <| by
      rw [coe_finRotate, ite_eq_right_iff.mpr fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega]
    rw [blockDiagPerm_apply_left_val _ _ _ _ _ (by omega : i.1 < n + 1), hrot, padZero_val]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
    exact congrArg (fun k ↦ (δ k).1 + 1) (Fin.ext rfl)
  · rw [blockDiagPerm_apply_left_val _ _ _ _ _ (by omega : i.1 < n + 1),
      show (⟨i.1, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp [hi2]),
      finRotate_last, padZero_val]; simp
  · rw [blockDiagPerm_apply_right_one _ _ _ _ (by omega : n + 1 ≤ i.1), padZero_val]
    simp only [show i.1 ≠ 0 by omega, ↓reduceDIte]

/-- Injectivity of `Equiv.Perm.twistZero`. -/
theorem twistZero_inj {m n : ℕ} (hm2 : 2 ≤ m) (hn : 1 ≤ n)
    {δ₁ δ₂ : Equiv.Perm (Fin (m + n - 1 - 1))}
    (h : twistZero hm2 hn δ₁ = twistZero hm2 hn δ₂) : δ₁ = δ₂ :=
  padZero_inj (by omega) (mul_right_cancel h)

/-- Surjectivity of `Equiv.Perm.twistZero` onto permutations sending `n ↦ 0`. -/
theorem twistZero_surj {m n : ℕ} (hm2 : 2 ≤ m) (hn : 1 ≤ n)
    {τ : Equiv.Perm (Fin (m + n - 1))} (hn0 : τ ⟨n, by omega⟩ = ⟨0, by omega⟩) :
    ∃ δ : Equiv.Perm (Fin (m + n - 1 - 1)), twistZero hm2 hn δ = τ := by
  let bp := blockDiagPerm (n + 1) (m + n - 1) (by omega) (finRotate (n + 1)) 1
  have h0 : (τ * bp⁻¹) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have hinv : (finRotate (n + 1))⁻¹ ⟨0, by omega⟩ = ⟨n, by omega⟩ :=
      (finRotate (n + 1)).symm_apply_eq.mpr finRotate_last.symm
    rw [mul_apply, show bp⁻¹ = blockDiagPerm (n + 1) (m + n - 1) (by omega)
        (finRotate (n + 1))⁻¹ 1⁻¹ from blockDiagPerm_inv _ _ _ _ _,
      blockDiagPerm_apply_left_val _ _ _ _ _ (by omega : 0 < n + 1), hinv, hn0]
  obtain ⟨δ, hδ⟩ := padZero_surj (by omega) h0
  exact ⟨δ, by rw [twistZero_def, hδ, mul_assoc, inv_mul_cancel, mul_one]⟩

/-- Unshuffle characterization of `Equiv.Perm.twistZero`. -/
theorem mem_unshuffleFinset_twistZero {m n : ℕ} (hm2 : 2 ≤ m) (hn : 1 ≤ n)
    (δ : Equiv.Perm (Fin (m + n - 1 - 1))) :
    twistZero hm2 hn δ ∈ unshuffleFinset n (m + n - 1) ↔
      δ ∈ unshuffleFinset n (m + n - 1 - 1) := by
  rw [mem_unshuffle_iff, mem_unshuffle_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun a b ha hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · have h := @h1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega)
    simp only [twistZero_val, ha, hb, ↓reduceDIte, Fin.eta] at h; omega
  · have h := @h2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega)
    simp only [twistZero_val] at h; split_ifs at h <;> try omega
    simp only [Nat.add_sub_cancel, Fin.eta] at h; omega
  · simp only [twistZero_val, ha, hb, ↓reduceDIte]
    have := @h1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega); omega
  · simp only [twistZero_val]; split_ifs <;> try omega
    have := @h2 ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega); omega

/-- Dichotomy for the preimage of `0` under an `(n, m - 1)`-unshuffle: either `τ 0 = 0` or
`m ≥ 2` and `τ n = 0`. -/
theorem unshuffle_zero_or_n {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {τ : Equiv.Perm (Fin (m + n - 1))}
    (hτ : τ ∈ unshuffleFinset n (m + n - 1)) :
    τ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∨
      (∃ _hm2 : 2 ≤ m, τ ⟨n, by omega⟩ = ⟨0, by omega⟩) := by
  rw [mem_unshuffle_iff] at hτ
  have hinv : τ (τ⁻¹ ⟨0, by omega⟩) = ⟨0, by omega⟩ := τ.apply_symm_apply _
  by_cases h0 : (τ⁻¹ ⟨0, by omega⟩).1 < n
  · left; by_contra hne
    have hlt : 0 < (τ⁻¹ ⟨0, by omega⟩).1 := Nat.pos_of_ne_zero fun hv ↦
      hne ((congrArg τ (Fin.ext hv).symm).trans hinv)
    have hmono := @hτ.1 ⟨0, by omega⟩ (τ⁻¹ ⟨0, by omega⟩) (by dsimp; omega) h0 hlt
    rw [hinv] at hmono; simp at hmono
  · right; have hm2 : 2 ≤ m := by have := (τ⁻¹ ⟨0, by omega⟩).2; omega
    refine ⟨hm2, ?_⟩; by_contra hne
    have hlt : n < (τ⁻¹ ⟨0, by omega⟩).1 := lt_of_le_of_ne (not_lt.mp h0) fun hv ↦
      hne ((congrArg τ (Fin.ext hv)).trans hinv)
    have hmono := @hτ.2 ⟨n, by omega⟩ (τ⁻¹ ⟨0, by omega⟩) (by dsimp; omega) (not_lt.mp h0) hlt
    rw [hinv] at hmono; dsimp only at hmono; omega

/-! ### 3. Unshuffle coset projection and three-block unshuffles -/

/-- Canonical `(n, N - n)`-unshuffle coset representative of `π : Equiv.Perm (Fin N)`. -/
@[expose] noncomputable def unshuffleProj (n N : ℕ) (hn : n ≤ N) (π : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N) :=
  π * blockDiagPerm n N hn (Tuple.sort (fun j : Fin n ↦ π ⟨j.1, lt_of_lt_of_le j.2 hn⟩))
    (Tuple.sort (fun k : Fin (N - n) ↦ π ⟨n + k.1, by omega⟩))

/-- Definitional unfolding of `Equiv.Perm.unshuffleProj`. -/
theorem unshuffleProj_def (n N : ℕ) (hn : n ≤ N) (π : Equiv.Perm (Fin N)) :
    unshuffleProj n N hn π =
      π * blockDiagPerm n N hn (Tuple.sort (fun j : Fin n ↦ π ⟨j.1, lt_of_lt_of_le j.2 hn⟩))
        (Tuple.sort (fun k : Fin (N - n) ↦ π ⟨n + k.1, by omega⟩)) := rfl

/-- `Equiv.Perm.unshuffleProj` lands in `unshuffleFinset n N`. -/
theorem unshuffleProj_mem (n N : ℕ) (hn : n ≤ N) (π : Equiv.Perm (Fin N)) :
    unshuffleProj n N hn π ∈ unshuffleFinset n N := by
  rw [mem_unshuffle_iff]
  let fl : Fin n → Fin N := fun j ↦ π ⟨j.1, lt_of_lt_of_le j.2 hn⟩
  let fr : Fin (N - n) → Fin N := fun k ↦ π ⟨n + k.1, by omega⟩
  refine ⟨fun a b ha hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · have hm := Tuple.monotone_sort fl (Fin.le_def.mpr hab.le : (⟨a.1, ha⟩ : Fin n) ≤ ⟨b.1, hb⟩)
    have hv (i : Fin N) (hi : i.1 < n) :
        unshuffleProj n N hn π i = fl (Tuple.sort fl ⟨i.1, hi⟩) := by
      simp [unshuffleProj_def, fl, blockDiagPerm_apply_left_val n N hn _ _ hi]
    rw [Function.comp_apply, Function.comp_apply, ← hv a ha, ← hv b hb] at hm
    exact lt_of_le_of_ne hm
      (Fin.val_ne_of_ne ((unshuffleProj n N hn π).injective.ne (Fin.ne_of_lt hab)))
  · have hm := Tuple.monotone_sort fr (Fin.le_def.mpr (by dsimp; omega) :
      (⟨a.1 - n, by omega⟩ : Fin (N - n)) ≤ ⟨b.1 - n, by omega⟩)
    have hv (i : Fin N) (hi : n ≤ i.1) :
        unshuffleProj n N hn π i = fr (Tuple.sort fr ⟨i.1 - n, by omega⟩) := by
      simp [unshuffleProj_def, fr, blockDiagPerm_apply_right_val n N hn _ _ hi]
    rw [Function.comp_apply, Function.comp_apply, ← hv a ha, ← hv b hb] at hm
    exact lt_of_le_of_ne hm
      (Fin.val_ne_of_ne ((unshuffleProj n N hn π).injective.ne (Fin.ne_of_lt hab)))

/-- Uniqueness of `(n, N - n)`-unshuffle coset representatives modulo `blockDiagPerm`. -/
theorem eq_of_unshuffle_mul_blockDiagPerm {n N : ℕ} (hn : n ≤ N)
    {σ₁ σ₂ : Equiv.Perm (Fin N)} (h₁ : σ₁ ∈ unshuffleFinset n N)
    (h₂ : σ₂ ∈ unshuffleFinset n N)
    (α : Equiv.Perm (Fin n)) (β : Equiv.Perm (Fin (N - n)))
    (heq : σ₁ = σ₂ * blockDiagPerm n N hn α β) : σ₁ = σ₂ := by
  rw [mem_unshuffle_iff] at h₁ h₂
  have hα : α = 1 := (monotone_iff _).mp fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
    by_contra hgt; push Not at hgt
    have h1 := @h₁.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ i.2 j.2 hlt
    have h2 := @h₂.1 ⟨(α j).1, by omega⟩ ⟨(α i).1, by omega⟩ (α j).2 (α i).2 hgt
    rw [heq, mul_apply, mul_apply, blockDiagPerm_apply_left_val n N hn α β i.2,
      blockDiagPerm_apply_left_val n N hn α β j.2] at h1
    exact lt_asymm h1 h2
  have hβ : β = 1 := (monotone_iff _).mp fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
    by_contra hgt; push Not at hgt
    have h1 := @h₁.2 ⟨n + i.1, by omega⟩ ⟨n + j.1, by omega⟩ (by simp) (by simp)
      (by dsimp; have := Fin.lt_def.mp hlt; omega)
    have h2 := @h₂.2 ⟨n + (β j).1, by omega⟩ ⟨n + (β i).1, by omega⟩ (by simp) (by simp)
      (by dsimp; have := Fin.lt_def.mp hgt; omega)
    rw [heq, mul_apply, mul_apply,
      blockDiagPerm_apply_right_val n N hn α β (by simp),
      blockDiagPerm_apply_right_val n N hn α β (by simp)] at h1
    simp only [Nat.add_sub_cancel_left, Fin.eta] at h1; exact lt_asymm h1 h2
  subst hα hβ; rw [heq, blockDiagPerm_one, mul_one]

/-- Predicate for `(p, q, N - p - q)`-three-block unshuffles in `Equiv.Perm (Fin N)`. -/
@[expose] def IsUnshuffle3 (p q N : ℕ) (π : Equiv.Perm (Fin N)) : Prop :=
  (∀ ⦃a b : Fin N⦄, a.1 < p → b.1 < p → a.1 < b.1 → (π a).1 < (π b).1) ∧
  (∀ ⦃a b : Fin N⦄, p ≤ a.1 → a.1 < p + q → p ≤ b.1 → b.1 < p + q →
    a.1 < b.1 → (π a).1 < (π b).1) ∧
  (∀ ⦃a b : Fin N⦄, p + q ≤ a.1 → p + q ≤ b.1 → a.1 < b.1 → (π a).1 < (π b).1)

/-- Definitional unfolding of `Equiv.Perm.IsUnshuffle3`. -/
theorem isUnshuffle3_def (p q N : ℕ) (π : Equiv.Perm (Fin N)) :
    IsUnshuffle3 p q N π =
      ((∀ ⦃a b : Fin N⦄, a.1 < p → b.1 < p → a.1 < b.1 → (π a).1 < (π b).1) ∧
      (∀ ⦃a b : Fin N⦄, p ≤ a.1 → a.1 < p + q → p ≤ b.1 → b.1 < p + q →
        a.1 < b.1 → (π a).1 < (π b).1) ∧
      (∀ ⦃a b : Fin N⦄, p + q ≤ a.1 → p + q ≤ b.1 → a.1 < b.1 → (π a).1 < (π b).1)) := rfl

/-- `Finset` of all `(p, q, N - p - q)`-three-block unshuffles in `Equiv.Perm (Fin N)`. -/
noncomputable def unshuffle3Finset (p q N : ℕ) : Finset (Equiv.Perm (Fin N)) := by
  classical
  exact Finset.univ.filter (IsUnshuffle3 p q N)

/-- Definitional unfolding of `Equiv.Perm.unshuffle3Finset`. -/
theorem unshuffle3Finset_def (p q N : ℕ) :
    unshuffle3Finset p q N = @Finset.filter (Equiv.Perm (Fin N)) (IsUnshuffle3 p q N)
      (Classical.decPred _) Finset.univ := by
  classical
  rfl

/-- Membership characterization for `Equiv.Perm.unshuffle3Finset`. -/
@[simp] theorem mem_unshuffle3Finset {p q N : ℕ} {π : Equiv.Perm (Fin N)} :
    π ∈ unshuffle3Finset p q N ↔ IsUnshuffle3 p q N π := by
  classical
  simp [unshuffle3Finset_def]

private lemma unshuffle_val_left_iff {p N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ unshuffleFinset p N) {a b : Fin N} (ha : a.1 < p) (hb : b.1 < p) :
    (σ a).1 < (σ b).1 ↔ a.1 < b.1 :=
  ⟨fun hlt ↦ lt_of_not_ge fun hle ↦ (eq_or_lt_of_le hle).elim
    (fun h ↦ hlt.ne (congrArg (fun x ↦ (σ x).1) (Fin.ext h.symm)))
    (fun h ↦ lt_asymm hlt ((mem_unshuffle_iff.mp hσ).1 hb ha h)),
   fun hab ↦ (mem_unshuffle_iff.mp hσ).1 ha hb hab⟩

private lemma unshuffle_val_right_iff {p N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ unshuffleFinset p N) {a b : Fin N} (ha : p ≤ a.1) (hb : p ≤ b.1) :
    (σ a).1 < (σ b).1 ↔ a.1 < b.1 :=
  ⟨fun hlt ↦ lt_of_not_ge fun hle ↦ (eq_or_lt_of_le hle).elim
    (fun h ↦ hlt.ne (congrArg (fun x ↦ (σ x).1) (Fin.ext h.symm)))
    (fun h ↦ lt_asymm hlt ((mem_unshuffle_iff.mp hσ).2 hb ha h)),
   fun hab ↦ (mem_unshuffle_iff.mp hσ).2 ha hb hab⟩

/-- Composition of a `(p, N - p)`-unshuffle with a `(q, N - p - q)`-unshuffle on the second block
is a `(p, q, N - p - q)`-unshuffle. -/
theorem unshuffle3_of_left {p q N : ℕ} (hpq : p + q ≤ N)
    {σ : Equiv.Perm (Fin N)} (hσ : σ ∈ unshuffleFinset p N)
    {δ : Equiv.Perm (Fin (N - p))} (hδ : δ ∈ unshuffleFinset q (N - p)) :
    σ * blockDiagPerm p N (by omega) 1 δ ∈ unshuffle3Finset p q N := by
  rw [mem_unshuffle3Finset]
  refine ⟨fun a b ha hb hab ↦ ?_, fun a b ha1 ha2 hb1 hb2 hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · simp only [mul_apply, blockDiagPerm_apply_left_val p N (by omega) 1 δ ha,
      blockDiagPerm_apply_left_val p N (by omega) 1 δ hb, one_apply]
    exact (unshuffle_val_left_iff hσ ha hb).mpr hab
  · simp only [mul_apply, blockDiagPerm_apply_right_val p N (by omega) 1 δ ha1,
      blockDiagPerm_apply_right_val p N (by omega) 1 δ hb1]
    rw [unshuffle_val_right_iff hσ (by simp) (by simp)]
    have h := (@unshuffle_val_left_iff _ _ _ hδ ⟨a.1 - p, by omega⟩ ⟨b.1 - p, by omega⟩
      (by dsimp; omega) (by dsimp; omega)).mpr (by dsimp; omega); dsimp only at h ⊢; omega
  · simp only [mul_apply,
      blockDiagPerm_apply_right_val p N (by omega) 1 δ (by omega : p ≤ a.1),
      blockDiagPerm_apply_right_val p N (by omega) 1 δ (by omega : p ≤ b.1)]
    rw [unshuffle_val_right_iff hσ (by simp) (by simp)]
    have h := (@unshuffle_val_right_iff _ _ _ hδ ⟨a.1 - p, by omega⟩ ⟨b.1 - p, by omega⟩
      (by dsimp; omega) (by dsimp; omega)).mpr (by dsimp; omega); dsimp only at h ⊢; omega

/-- Composition of a `(p + q, N - p - q)`-unshuffle with a `(p, q)`-unshuffle on the first block
is a `(p, q, N - p - q)`-unshuffle. -/
theorem unshuffle3_of_right {p q N : ℕ} (hpq : p + q ≤ N)
    {ρ : Equiv.Perm (Fin N)} (hρ : ρ ∈ unshuffleFinset (p + q) N)
    {τ' : Equiv.Perm (Fin (p + q))} (hτ' : τ' ∈ unshuffleFinset p (p + q)) :
    ρ * blockDiagPerm (p + q) N hpq τ' 1 ∈ unshuffle3Finset p q N := by
  rw [mem_unshuffle3Finset]
  refine ⟨fun a b ha hb hab ↦ ?_, fun a b ha1 ha2 hb1 hb2 hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · simp only [mul_apply, blockDiagPerm_apply_left_val (p + q) N hpq τ' 1
        (by omega : a.1 < p + q),
      blockDiagPerm_apply_left_val (p + q) N hpq τ' 1 (by omega : b.1 < p + q)]
    rw [unshuffle_val_left_iff hρ (by simp) (by simp)]
    exact (@unshuffle_val_left_iff _ _ _ hτ' ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ ha hb).mpr hab
  · simp only [mul_apply, blockDiagPerm_apply_left_val (p + q) N hpq τ' 1 ha2,
      blockDiagPerm_apply_left_val (p + q) N hpq τ' 1 hb2]
    rw [unshuffle_val_left_iff hρ (by simp) (by simp)]
    exact (@unshuffle_val_right_iff _ _ _ hτ' ⟨a.1, ha2⟩ ⟨b.1, hb2⟩ ha1 hb1).mpr hab
  · simp only [mul_apply, blockDiagPerm_apply_right_one (p + q) N hpq τ' ha,
      blockDiagPerm_apply_right_one (p + q) N hpq τ' hb]
    exact (unshuffle_val_right_iff hρ ha hb).mpr hab

/-- Left factorization of a `(p, q, N - p - q)`-unshuffle into a `(p, N - p)`-unshuffle and a
`(q, N - p - q)`-unshuffle. -/
theorem unshuffle3_exists_left {p q N : ℕ} (hpq : p + q ≤ N)
    {π : Equiv.Perm (Fin N)} (hπ : π ∈ unshuffle3Finset p q N) :
    ∃ σ ∈ unshuffleFinset p N, ∃ δ ∈ unshuffleFinset q (N - p),
      π = σ * blockDiagPerm p N (by omega) 1 δ := by
  rw [mem_unshuffle3Finset] at hπ
  let fl : Fin p → Fin N := fun j ↦ π ⟨j.1, by omega⟩
  let fr : Fin (N - p) → Fin N := fun k ↦ π ⟨p + k.1, by omega⟩
  have hα : Tuple.sort fl = 1 := Tuple.sort_eq_refl_iff_monotone.mpr fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
    exact (@hπ.1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ a.2 b.2 (Fin.lt_def.mp hlt)).le
  let σ := unshuffleProj p N (by omega) π
  have hσ := unshuffleProj_mem p N (by omega) π
  let δ := (Tuple.sort fr)⁻¹
  have hpi : π = σ * blockDiagPerm p N (by omega) 1 δ := by
    dsimp [σ]
    rw [unshuffleProj_def]
    change _ = π * blockDiagPerm p N (by omega) (Tuple.sort fl) (Tuple.sort fr) *
      blockDiagPerm p N (by omega) 1 δ
    rw [hα, _root_.mul_assoc, ← blockDiagPerm_mul, one_mul, mul_inv_cancel, blockDiagPerm_one,
      mul_one]
  have hlt (a b : Fin (N - p)) : (δ a).1 < (δ b).1 ↔ (π ⟨p + a.1, by omega⟩).1 <
      (π ⟨p + b.1, by omega⟩).1 := by
    have ha : π ⟨p + a.1, by omega⟩ = σ ⟨p + (δ a).1, by omega⟩ := by
      conv_lhs => rw [hpi, mul_apply,
        blockDiagPerm_apply_right_val p N (by omega) 1 δ (by simp)]
      exact congrArg σ (Fin.ext (by simp))
    have hb : π ⟨p + b.1, by omega⟩ = σ ⟨p + (δ b).1, by omega⟩ := by
      conv_lhs => rw [hpi, mul_apply,
        blockDiagPerm_apply_right_val p N (by omega) 1 δ (by simp)]
      exact congrArg σ (Fin.ext (by simp))
    rw [ha, hb, unshuffle_val_right_iff (σ := σ) hσ (by dsimp; omega) (by dsimp; omega)]
    dsimp only; omega
  exact ⟨σ, hσ, δ, mem_unshuffle_iff.mpr ⟨fun a b ha hb hab ↦ (hlt a b).mpr (@hπ.2.1 ⟨p + a.1,
      by omega⟩ ⟨p + b.1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)),
    fun a b ha hb hab ↦ (hlt a b).mpr (@hπ.2.2 ⟨p + a.1, by omega⟩ ⟨p + b.1, by omega⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))⟩, hpi⟩

/-- Right factorization of a `(p, q, N - p - q)`-unshuffle into a `(p + q, N - p - q)`-unshuffle
and a `(p, q)`-unshuffle. -/
theorem unshuffle3_exists_right {p q N : ℕ} (hpq : p + q ≤ N)
    {π : Equiv.Perm (Fin N)} (hπ : π ∈ unshuffle3Finset p q N) :
    ∃ ρ ∈ unshuffleFinset (p + q) N, ∃ τ' ∈ unshuffleFinset p (p + q),
      π = ρ * blockDiagPerm (p + q) N hpq τ' 1 := by
  rw [mem_unshuffle3Finset] at hπ
  let fl : Fin (p + q) → Fin N := fun j ↦ π ⟨j.1, by omega⟩
  let fr : Fin (N - (p + q)) → Fin N := fun k ↦ π ⟨p + q + k.1, by omega⟩
  have hβ : Tuple.sort fr = 1 := Tuple.sort_eq_refl_iff_monotone.mpr fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
    exact (@hπ.2.2 ⟨p + q + a.1, by omega⟩ ⟨p + q + b.1, by omega⟩ (by dsimp; omega)
      (by dsimp; omega) (by dsimp; have := Fin.lt_def.mp hlt; omega)).le
  let ρ := unshuffleProj (p + q) N hpq π
  have hρ := unshuffleProj_mem (p + q) N hpq π
  let τ' := (Tuple.sort fl)⁻¹
  have hpi : π = ρ * blockDiagPerm (p + q) N hpq τ' 1 := by
    dsimp [ρ]
    rw [unshuffleProj_def]
    change _ = π * blockDiagPerm (p + q) N hpq (Tuple.sort fl) (Tuple.sort fr) *
      blockDiagPerm (p + q) N hpq τ' 1
    rw [hβ, _root_.mul_assoc, ← blockDiagPerm_mul, mul_one, mul_inv_cancel, blockDiagPerm_one,
      mul_one]
  have hlt (a b : Fin (p + q)) : (τ' a).1 < (τ' b).1 ↔ (π ⟨a.1, by omega⟩).1 <
      (π ⟨b.1, by omega⟩).1 := by
    have ha : π ⟨a.1, by omega⟩ = ρ ⟨(τ' a).1, by omega⟩ := by
      conv_lhs => rw [hpi, mul_apply,
        blockDiagPerm_apply_left_val (p + q) N hpq τ' 1 (by simp)]
    have hb : π ⟨b.1, by omega⟩ = ρ ⟨(τ' b).1, by omega⟩ := by
      conv_lhs => rw [hpi, mul_apply,
        blockDiagPerm_apply_left_val (p + q) N hpq τ' 1 (by simp)]
    rw [ha, hb, unshuffle_val_left_iff (σ := ρ) hρ (by dsimp; omega) (by dsimp; omega)]
  exact ⟨ρ, hρ, τ', mem_unshuffle_iff.mpr ⟨fun a b ha hb hab ↦ (hlt a b).mpr
      (@hπ.1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ ha hb hab),
    fun a b ha hb hab ↦ (hlt a b).mpr (@hπ.2.1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ ha
      (by dsimp; omega) hb (by dsimp; omega) hab)⟩, hpi⟩

/-- Reindexing a double unshuffle sum over `(p, N - p)` and `(q, N - p - q)` into a single sum
over `unshuffle3Finset p q N`. -/
theorem sum_unshuffle_left {M : Type*} [AddCommGroup M] {p q N : ℕ} (hpq : p + q ≤ N)
    (F : Equiv.Perm (Fin N) → M) :
    ∑ σ ∈ unshuffleFinset p N, ∑ δ ∈ unshuffleFinset q (N - p),
        (sign σ * sign δ) • F (σ * blockDiagPerm p N (by omega) 1 δ) =
      ∑ π ∈ unshuffle3Finset p q N, sign π • F π := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ ↦ x.1 * blockDiagPerm p N (by omega) 1 x.2)
    (fun ⟨_, _⟩ hx ↦ unshuffle3_of_left hpq (Finset.mem_product.mp hx).1
      (Finset.mem_product.mp hx).2)
    (fun ⟨σ₁, δ₁⟩ h₁ ⟨σ₂, δ₂⟩ h₂ heq ↦ by
      simp only [Finset.mem_product] at h₁ h₂
      have hσ : σ₁ = σ₂ := eq_of_unshuffle_mul_blockDiagPerm (by omega) h₁.1 h₂.1 (1 * 1⁻¹)
        (δ₂ * δ₁⁻¹) (by rw [blockDiagPerm_mul, ← blockDiagPerm_inv, ← mul_assoc]
                        exact eq_mul_inv_of_mul_eq heq)
      subst hσ; have hbp := mul_left_cancel heq
      have hδ : δ₁ = δ₂ := Equiv.ext fun k ↦ Fin.ext <| by
        have hk := congrArg (fun π ↦ (π ⟨p + k.1, by omega⟩).1) hbp
        rw [blockDiagPerm_apply_right_val p N (by omega) (1 : Equiv.Perm (Fin p)) δ₁
            (i := ⟨p + k.1, by omega⟩) (by dsimp; omega),
          blockDiagPerm_apply_right_val p N (by omega) (1 : Equiv.Perm (Fin p)) δ₂
            (i := ⟨p + k.1, by omega⟩) (by dsimp; omega)] at hk
        simp only [Nat.add_sub_cancel_left, Fin.eta] at hk; omega
      simp [hδ])
    (fun π hπ ↦ by
      obtain ⟨σ, hσ, δ, hδ, rfl⟩ := unshuffle3_exists_left hpq hπ
      exact ⟨⟨σ, δ⟩, Finset.mem_product.mpr ⟨hσ, hδ⟩, rfl⟩)
    (fun ⟨_, _⟩ _ ↦ by rw [sign_mul, blockDiagPerm_sign, sign_one, one_mul])

/-- Reindexing a double unshuffle sum over `(p + q, N - p - q)` and `(p, q)` into a single sum
over `unshuffle3Finset p q N`. -/
theorem sum_unshuffle_right {M : Type*} [AddCommGroup M] {p q N : ℕ} (hpq : p + q ≤ N)
    (F : Equiv.Perm (Fin N) → M) :
    ∑ ρ ∈ unshuffleFinset (p + q) N, ∑ τ' ∈ unshuffleFinset p (p + q),
        (sign ρ * sign τ') • F (ρ * blockDiagPerm (p + q) N hpq τ' 1) =
      ∑ π ∈ unshuffle3Finset p q N, sign π • F π := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ ↦ x.1 * blockDiagPerm (p + q) N hpq x.2 1)
    (fun ⟨_, _⟩ hx ↦ unshuffle3_of_right hpq (Finset.mem_product.mp hx).1
      (Finset.mem_product.mp hx).2)
    (fun ⟨ρ₁, τ'₁⟩ h₁ ⟨ρ₂, τ'₂⟩ h₂ heq ↦ by
      simp only [Finset.mem_product] at h₁ h₂
      have hρ : ρ₁ = ρ₂ := eq_of_unshuffle_mul_blockDiagPerm hpq h₁.1 h₂.1 (τ'₂ * τ'₁⁻¹) (1 * 1⁻¹)
        (by rw [blockDiagPerm_mul, ← blockDiagPerm_inv, ← mul_assoc]
            exact eq_mul_inv_of_mul_eq heq)
      subst hρ; have hbp := mul_left_cancel heq
      have hτ' : τ'₁ = τ'₂ := Equiv.ext fun j ↦ Fin.ext <| by
        have hj := congrArg (fun π ↦ (π ⟨j.1, by omega⟩).1) hbp
        rw [blockDiagPerm_apply_left_val (p + q) N hpq τ'₁ 1
              (i := ⟨j.1, by omega⟩) (by dsimp; omega),
            blockDiagPerm_apply_left_val (p + q) N hpq τ'₂ 1
              (i := ⟨j.1, by omega⟩) (by dsimp; omega)] at hj
        dsimp only at hj; omega
      simp [hτ'])
    (fun π hπ ↦ by
      obtain ⟨ρ, hρ, τ', hτ', rfl⟩ := unshuffle3_exists_right hpq hπ
      exact ⟨⟨ρ, τ'⟩, Finset.mem_product.mpr ⟨hρ, hτ'⟩, rfl⟩)
    (fun ⟨_, _⟩ _ ↦ by rw [sign_mul, blockDiagPerm_sign, sign_one, mul_one])

/-! ### 4. Adjacent block swap and domain transport -/

/-- Permutation of `Fin N` swapping the first `p` indices with the next `q` indices while fixing
the remaining `N - (p + q)` indices. -/
@[expose] def blockSwap (p q N : ℕ) (hpq : p + q ≤ N) : Equiv.Perm (Fin N) :=
  blockDiagPerm (p + q) N hpq (finAddFlip.trans (finCongr (add_comm q p))) 1

/-- Definitional unfolding of `Equiv.Perm.blockSwap`. -/
theorem blockSwap_def (p q N : ℕ) (hpq : p + q ≤ N) :
    blockSwap p q N hpq =
      blockDiagPerm (p + q) N hpq (finAddFlip.trans (finCongr (add_comm q p))) 1 := rfl

/-- Sign of `Equiv.Perm.blockSwap`. -/
theorem blockSwap_sign (p q N : ℕ) (hpq : p + q ≤ N) :
    sign (blockSwap p q N hpq) = (-1 : ℤˣ) ^ (p * q) := by
  rw [blockSwap_def, blockDiagPerm_sign, sign_one, mul_one,
    TauCeti.sign_finAddFlip_trans_finCongr]

/-- Value formula for `Equiv.Perm.blockSwap`. -/
theorem blockSwap_val {p q N : ℕ} (hpq : p + q ≤ N) (i : Fin N) :
    (blockSwap p q N hpq i).1 =
      if i.1 < p then q + i.1 else if i.1 < p + q then i.1 - p else i.1 := by
  by_cases hi1 : i.1 < p
  · simp only [hi1, ↓reduceIte, blockSwap_def,
      blockDiagPerm_apply_left_val _ _ _ _ _ (by omega : i.1 < p + q)]
    rw [show (⟨i.1, by omega⟩ : Fin (p + q)) = Fin.castAdd q ⟨i.1, hi1⟩ from Fin.ext rfl,
      Equiv.trans_apply, finAddFlip_apply_castAdd]; simp
  · by_cases hi2 : i.1 < p + q
    · simp only [hi1, hi2, ↓reduceIte, blockSwap_def, blockDiagPerm_apply_left_val _ _ _ _ _ hi2]
      rw [show (⟨i.1, hi2⟩ : Fin (p + q)) = Fin.natAdd p ⟨i.1 - p, by omega⟩ from
          Fin.ext (by simp; omega), Equiv.trans_apply, finAddFlip_apply_natAdd]; simp
    · simp only [hi1, hi2, ↓reduceIte, blockSwap_def,
        blockDiagPerm_apply_right_one _ _ _ _ (by omega : p + q ≤ i.1)]

/-- `blockSwap p q N` and `blockSwap q p N` are mutual inverses. -/
theorem blockSwap_mul_inv {p q N : ℕ} (hpq : p + q ≤ N) (hqp : q + p ≤ N) :
    blockSwap p q N hpq * blockSwap q p N hqp = 1 := by
  ext i; simp only [mul_apply, one_apply, blockSwap_val]; split_ifs <;> omega

/-- Right multiplication by `blockSwap p q N` maps `unshuffle3Finset q p N` into
`unshuffle3Finset p q N`. -/
theorem blockSwap_mul_mem_of_mem {p q N : ℕ} (hpq : p + q ≤ N)
    {π : Equiv.Perm (Fin N)} (hπ : π ∈ unshuffle3Finset q p N) :
    π * blockSwap p q N hpq ∈ unshuffle3Finset p q N := by
  rw [mem_unshuffle3Finset] at hπ ⊢
  have hs (i : Fin N) : (π * blockSwap p q N hpq) i = π ⟨(blockSwap p q N hpq i).1,
      (blockSwap p q N hpq i).2⟩ := rfl
  refine ⟨fun a b ha hb hab ↦ ?_, fun a b ha1 ha2 hb1 hb2 hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · simpa only [hs, blockSwap_val, ha, hb, ↓reduceIte] using
      @hπ.2.1 ⟨q + a.1, by omega⟩ ⟨q + b.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  · simpa only [hs, blockSwap_val, show ¬ a.1 < p by omega, show ¬ b.1 < p by omega, ha2, hb2,
      ↓reduceIte] using @hπ.1 ⟨a.1 - p, by omega⟩ ⟨b.1 - p, by omega⟩ (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega)
  · simpa only [hs, blockSwap_val, show ¬ a.1 < p by omega, show ¬ b.1 < p by omega,
      show ¬ a.1 < p + q by omega, show ¬ b.1 < p + q by omega, ↓reduceIte] using
      @hπ.2.2 a b (by omega) (by omega) hab

/-- Reindexing a signed sum over `unshuffle3Finset p q N` via `blockSwap p q N`. -/
theorem sum_unshuffle3_blockSwap {M : Type*} [AddCommGroup M] {p q N : ℕ} (hpq : p + q ≤ N)
    (F : Equiv.Perm (Fin N) → M) :
    ∑ π ∈ unshuffle3Finset p q N, sign π • F π =
      (-1 : ℤˣ) ^ (p * q) •
        ∑ π ∈ unshuffle3Finset q p N, sign π • F (π * blockSwap p q N hpq) := by
  rw [Finset.smul_sum]; symm
  refine Finset.sum_bij (fun π _ ↦ π * blockSwap p q N hpq)
    (fun _ hπ ↦ blockSwap_mul_mem_of_mem hpq hπ) (fun _ _ _ _ h ↦ mul_right_cancel h)
    (fun π' hπ' ↦ ⟨π' * blockSwap q p N (by omega), blockSwap_mul_mem_of_mem (by omega) hπ',
      by rw [mul_assoc, blockSwap_mul_inv (by omega) hpq, mul_one]⟩)
    (fun π _ ↦ by rw [smul_smul, sign_mul, blockSwap_sign, mul_comm])

/-- Transport of a signed unshuffle sum along `finCongr hk`. -/
theorem sum_unshuffle_permCongr {M : Type*} [AddCommGroup M] {q k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (F : Equiv.Perm (Fin k₂) → M) :
    ∑ δ ∈ unshuffleFinset q k₁, sign δ • F ((finCongr hk).permCongr δ) =
      ∑ δ' ∈ unshuffleFinset q k₂, sign δ' • F δ' := by
  subst hk
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  congr 1

/-- Transport of a signed three-block unshuffle sum along `finCongr hk`. -/
theorem sum_unshuffle3_permCongr {M : Type*} [AddCommGroup M] {p q k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (F : Equiv.Perm (Fin k₂) → M) :
    ∑ π ∈ unshuffle3Finset p q k₁, sign π • F ((finCongr hk).permCongr π) =
      ∑ π' ∈ unshuffle3Finset p q k₂, sign π' • F π' := by
  subst hk
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  congr 1

end Equiv.Perm
