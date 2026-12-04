/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Logic.Equiv.Fin.Basic

/-!
# Reversed Finite-Block Inverse Indexing and Euclidean Block Permutations

This module completes the inverse evaluation and general block-swap reversal API for
`TauCeti.finSumFinRevEquiv` (`Fin p ⊕ Fin q ≃ Fin n` for `p + q = n`, keeping the first block in
order and reversing the second), establishes the injective monoid homomorphism structure and
quotient-remainder image characterization for Euclidean block permutations `Nat.blockPerm` on `ℕ`,
and develops the parallel Euclidean block-permutation API `PaperLib.Int.blockPerm` and
`PaperLib.Int.blockPermHom` on `ℤ`. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.Nat.blockPermHom`: the monoid homomorphism `Equiv.Perm ℕ →* Equiv.Perm ℕ` induced by
  `Nat.blockPerm`.
* `PaperLib.Int.blockPerm`: the width-`m` Euclidean block permutation on `ℤ` induced by a
  block-index permutation `τ : Equiv.Perm ℤ`.
* `PaperLib.Int.blockPermHom`: the monoid homomorphism `Equiv.Perm ℤ →* Equiv.Perm ℤ` induced by
  `PaperLib.Int.blockPerm`.

## Main results

* `PaperLib.Equiv.finSumFinRevEquiv_symm_apply_of_lt`,
  `PaperLib.Equiv.finSumFinRevEquiv_symm_apply_of_ge`,
  `PaperLib.Equiv.finSumFinRevEquiv_symm_castAdd`,
  `PaperLib.Equiv.finSumFinRevEquiv_symm_natAdd`: inverse evaluation of
  `TauCeti.finSumFinRevEquiv` on lower and upper index ranges and block inclusions.
* `PaperLib.Equiv.finSumFinRevEquiv_swap_general`: swapping the two summands of `Fin p ⊕ Fin q`
  reverses the concatenated order on `Fin n` without requiring `p = q`.
* `PaperLib.Nat.blockPerm_one`, `PaperLib.Nat.blockPerm_refl`, `PaperLib.Nat.blockPerm_mul`,
  `PaperLib.Nat.blockPerm_inv`, `PaperLib.Nat.blockPerm_symm`, `PaperLib.Nat.blockPermHom_def`,
  `PaperLib.Nat.blockPermHom_apply`: identity, product, and inverse laws for `Nat.blockPerm` and
  `PaperLib.Nat.blockPermHom`.
* `PaperLib.Nat.blockPerm_div`, `PaperLib.Nat.blockPerm_mod`, `PaperLib.Nat.blockPerm_injective`,
  `PaperLib.Nat.blockPermHom_injective`, `PaperLib.Nat.mem_range_blockPermHom_iff`,
  `PaperLib.Nat.swap_zero_one_notMem_range_blockPermHom`,
  `PaperLib.Nat.not_surjective_blockPermHom`, `PaperLib.Nat.blockPerm_swap_zero_one_ne_one`,
  `PaperLib.Nat.swap_zero_one_notMem_range_blockPermHom_two`,
  `PaperLib.Nat.blockPerm_two_swap_zero_one_ne_one`: quotient and remainder formulas, injectivity,
  exact image characterization of `PaperLib.Nat.blockPermHom`, non-surjectivity for `m > 1`, and
  nontriviality for all nonzero `m` (with `m = 2` corollaries).
* `PaperLib.Int.blockPerm_def`, `PaperLib.Int.blockPerm_mul_add`, `PaperLib.Int.blockPerm_one`,
  `PaperLib.Int.blockPerm_refl`, `PaperLib.Int.blockPerm_mul`, `PaperLib.Int.blockPerm_inv`,
  `PaperLib.Int.blockPerm_symm`, `PaperLib.Int.blockPermHom_def`,
  `PaperLib.Int.blockPermHom_apply`, `PaperLib.Int.blockPerm_ediv`,
  `PaperLib.Int.blockPerm_emod`, `PaperLib.Int.blockPerm_injective`,
  `PaperLib.Int.blockPermHom_injective`, `PaperLib.Int.mem_range_blockPermHom_iff`,
  `PaperLib.Int.swap_zero_one_notMem_range_blockPermHom`,
  `PaperLib.Int.not_surjective_blockPermHom`, `PaperLib.Int.blockPerm_swap_zero_one_ne_one`,
  `PaperLib.Int.swap_zero_one_notMem_range_blockPermHom_two`,
  `PaperLib.Int.blockPerm_two_swap_zero_one_ne_one`: block-action, group-homomorphism, Euclidean
  quotient/remainder, injectivity, image characterization, non-surjectivity for `m > 1`, and
  nontriviality for all nonzero `m` on `ℤ`.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions), ISBN 978-0-12-238440-0.
* [D. E. Knuth, *The Art of Computer Programming*, Vol. 1: Fundamental Algorithms][knuth1997]
  (1997), 3rd ed., Addison-Wesley, Reading, MA, Sections 1.2.4 & 1.3.3, ISBN 0-201-89683-4,
  Zbl 0895.68055.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. I, Sections 1–5, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.

## Tags

fin, equiv, bijection, block permutation, symmetric group, Euclidean division
-/

public section

namespace PaperLib

section FinSumFinRev

/-- On indices strictly below `p`, the inverse of `TauCeti.finSumFinRevEquiv p q n hpq` lands in
the left summand `Fin p` with the same underlying natural number. -/
theorem Equiv.finSumFinRevEquiv_symm_apply_of_lt (p q n : ℕ) (hpq : p + q = n) {k : Fin n}
    (hk : (k : ℕ) < p) :
    (TauCeti.finSumFinRevEquiv p q n hpq).symm k = Sum.inl ⟨k, hk⟩ := by
  apply (TauCeti.finSumFinRevEquiv p q n hpq).injective
  rw [Equiv.apply_symm_apply]
  ext
  rw [TauCeti.finSumFinRevEquiv_inl_val]

scoped[PaperLib] attribute [grind =] PaperLib.Equiv.finSumFinRevEquiv_symm_apply_of_lt

/-- On indices at least `p`, the inverse of `TauCeti.finSumFinRevEquiv p q n hpq` lands in the
right summand `Fin q` at the reversed index `n - 1 - k`. -/
theorem Equiv.finSumFinRevEquiv_symm_apply_of_ge (p q n : ℕ) (hpq : p + q = n) {k : Fin n}
    (hk : p ≤ (k : ℕ)) :
    (TauCeti.finSumFinRevEquiv p q n hpq).symm k = Sum.inr ⟨n - 1 - k, by omega⟩ := by
  apply (TauCeti.finSumFinRevEquiv p q n hpq).injective
  rw [Equiv.apply_symm_apply]
  ext
  have := k.isLt
  simp only [TauCeti.finSumFinRevEquiv_inr_val]
  omega

scoped[PaperLib] attribute [grind =] PaperLib.Equiv.finSumFinRevEquiv_symm_apply_of_ge

/-- On `Fin.castAdd q i`, the inverse of `TauCeti.finSumFinRevEquiv p q (p + q) rfl` recovers
`Sum.inl i`. -/
theorem Equiv.finSumFinRevEquiv_symm_castAdd (p q : ℕ) (i : Fin p) :
    (TauCeti.finSumFinRevEquiv p q (p + q) rfl).symm (Fin.castAdd q i) = Sum.inl i := by
  rw [Equiv.finSumFinRevEquiv_symm_apply_of_lt p q (p + q) rfl (by simp)]
  simp

scoped[PaperLib] attribute [simp, grind =] PaperLib.Equiv.finSumFinRevEquiv_symm_castAdd

/-- On `Fin.natAdd p j`, the inverse of `TauCeti.finSumFinRevEquiv p q (p + q) rfl` recovers
`Sum.inr j.rev`. -/
theorem Equiv.finSumFinRevEquiv_symm_natAdd (p q : ℕ) (j : Fin q) :
    (TauCeti.finSumFinRevEquiv p q (p + q) rfl).symm (Fin.natAdd p j) = Sum.inr j.rev := by
  rw [Equiv.finSumFinRevEquiv_symm_apply_of_ge p q (p + q) rfl (by simp)]
  congr 1
  ext
  have := j.isLt
  simp only [Fin.val_natAdd, Fin.val_rev]
  omega

scoped[PaperLib] attribute [simp, grind =] PaperLib.Equiv.finSumFinRevEquiv_symm_natAdd

/-- Swapping the two summands of `Fin p ⊕ Fin q` reverses the concatenated order on `Fin n` under
`TauCeti.finSumFinRevEquiv`, for arbitrary (not necessarily equal) block lengths `p` and `q` with
`p + q = n` and `q + p = n`. -/
theorem Equiv.finSumFinRevEquiv_swap_general {p q n : ℕ} (hpq : p + q = n) (hqp : q + p = n)
    (x : Fin p ⊕ Fin q) :
    TauCeti.finSumFinRevEquiv q p n hqp x.swap =
      (TauCeti.finSumFinRevEquiv p q n hpq x).rev := by
  rcases x with i | j
  · ext
    have := i.isLt
    simp only [Sum.swap_inl, TauCeti.finSumFinRevEquiv_inr_val,
      TauCeti.finSumFinRevEquiv_inl_val, Fin.val_rev]
    omega
  · ext
    have := j.isLt
    simp only [Sum.swap_inr, TauCeti.finSumFinRevEquiv_inl_val,
      TauCeti.finSumFinRevEquiv_inr_val, Fin.val_rev]
    omega

end FinSumFinRev

section NatBlockPerm

/-- The block permutation induced by the identity permutation `1 : Equiv.Perm ℕ` is `1`. -/
theorem Nat.blockPerm_one (m : ℕ) [NeZero m] : Nat.blockPerm m 1 = 1 := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (Nat.divModEquiv m).symm.surjective k
  simp only [Nat.divModEquiv_symm_apply, Nat.blockPerm_mul_add, Equiv.Perm.coe_one, id_eq]

scoped[PaperLib] attribute [simp] PaperLib.Nat.blockPerm_one

/-- The block permutation induced by `Equiv.refl ℕ` is `Equiv.refl ℕ`. -/
theorem Nat.blockPerm_refl (m : ℕ) [NeZero m] :
    Nat.blockPerm m (Equiv.refl ℕ) = Equiv.refl ℕ :=
  Nat.blockPerm_one m

/-- `Nat.blockPerm m` preserves permutation multiplication (composition). -/
theorem Nat.blockPerm_mul (m : ℕ) [NeZero m] (τ₁ τ₂ : Equiv.Perm ℕ) :
    Nat.blockPerm m (τ₁ * τ₂) = Nat.blockPerm m τ₁ * Nat.blockPerm m τ₂ := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (Nat.divModEquiv m).symm.surjective k
  simp only [Nat.divModEquiv_symm_apply, Equiv.Perm.coe_mul, Function.comp_apply,
    Nat.blockPerm_mul_add]

scoped[PaperLib] attribute [simp] PaperLib.Nat.blockPerm_mul

/-- The monoid homomorphism `Equiv.Perm ℕ →* Equiv.Perm ℕ` sending a block-index permutation `τ`
to the width-`m` block permutation `Nat.blockPerm m τ`. -/
def Nat.blockPermHom (m : ℕ) [NeZero m] : Equiv.Perm ℕ →* Equiv.Perm ℕ where
  toFun := Nat.blockPerm m
  map_one' := Nat.blockPerm_one m
  map_mul' := Nat.blockPerm_mul m

/-- Explicit constructor characterization of `PaperLib.Nat.blockPermHom`. -/
theorem Nat.blockPermHom_def (m : ℕ) [NeZero m] :
    Nat.blockPermHom m =
      { toFun := Nat.blockPerm m, map_one' := Nat.blockPerm_one m,
        map_mul' := Nat.blockPerm_mul m } := by
  rfl

/-- Applying `PaperLib.Nat.blockPermHom m` evaluates `Nat.blockPerm m`. -/
@[simp, grind =]
theorem Nat.blockPermHom_apply (m : ℕ) [NeZero m] (τ : Equiv.Perm ℕ) :
    Nat.blockPermHom m τ = Nat.blockPerm m τ := by
  rfl

/-- `Nat.blockPerm m` commutes with group inversion in `Equiv.Perm ℕ`. -/
theorem Nat.blockPerm_inv (m : ℕ) [NeZero m] (τ : Equiv.Perm ℕ) :
    (Nat.blockPerm m τ)⁻¹ = Nat.blockPerm m τ⁻¹ :=
  (map_inv (Nat.blockPermHom m) τ).symm

scoped[PaperLib] attribute [simp] PaperLib.Nat.blockPerm_inv

/-- `Nat.blockPerm m` commutes with `Equiv.symm`. -/
theorem Nat.blockPerm_symm (m : ℕ) [NeZero m] (τ : Equiv.Perm ℕ) :
    (Nat.blockPerm m τ).symm = Nat.blockPerm m τ.symm :=
  Nat.blockPerm_inv m τ

/-- Euclidean quotient of `Nat.blockPerm m τ k` by `m` applies `τ` to the block index `k / m`. -/
theorem Nat.blockPerm_div (m : ℕ) [NeZero m] (τ : Equiv.Perm ℕ) (k : ℕ) :
    Nat.blockPerm m τ k / m = τ (k / m) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (Nat.divModEquiv m).symm.surjective k
  have hm : 0 < m := Nat.pos_of_neZero m
  simp only [Nat.divModEquiv_symm_apply, Nat.blockPerm_mul_add]
  rw [Nat.add_comm (i * m), Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add,
    Nat.add_comm (τ i * m), Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

scoped[PaperLib] attribute [simp, grind =] PaperLib.Nat.blockPerm_div

/-- `Nat.blockPerm m τ` preserves the within-block remainder modulo `m`. -/
theorem Nat.blockPerm_mod (m : ℕ) [NeZero m] (τ : Equiv.Perm ℕ) (k : ℕ) :
    Nat.blockPerm m τ k % m = k % m := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (Nat.divModEquiv m).symm.surjective k
  simp only [Nat.divModEquiv_symm_apply, Nat.blockPerm_mul_add, Nat.mul_add_mod_of_lt j.isLt]

scoped[PaperLib] attribute [simp, grind =] PaperLib.Nat.blockPerm_mod

/-- For nonzero block width `m`, `Nat.blockPerm m` is injective. -/
theorem Nat.blockPerm_injective (m : ℕ) [NeZero m] : Function.Injective (Nat.blockPerm m) := by
  intro τ₁ τ₂ h
  ext q
  have hq := congrArg (fun σ : Equiv.Perm ℕ ↦ σ (q * m) / m) h
  simpa only [Nat.blockPerm_div, Nat.mul_div_cancel _ (Nat.pos_of_neZero m)] using hq

/-- For nonzero block width `m`, `PaperLib.Nat.blockPermHom m` is injective. -/
theorem Nat.blockPermHom_injective (m : ℕ) [NeZero m] :
    Function.Injective (Nat.blockPermHom m) :=
  Nat.blockPerm_injective m

private lemma nat_block_mul_eq (m : ℕ) (π : Equiv.Perm ℕ) (hmod : ∀ k, π k % m = k % m)
    (q : ℕ) :
    π (q * m) = (π (q * m) / m) * m := by
  have h := (Nat.div_add_mod' (π (q * m)) m).symm
  rwa [hmod, Nat.mul_mod_left, Nat.add_zero] at h

/-- A permutation `σ : Equiv.Perm ℕ` lies in the range of `PaperLib.Nat.blockPermHom m` if and
only if it preserves remainders modulo `m` everywhere and respects equality of quotients modulo
`m`. -/
theorem Nat.mem_range_blockPermHom_iff (m : ℕ) [NeZero m] (σ : Equiv.Perm ℕ) :
    σ ∈ Set.range (Nat.blockPermHom m) ↔
      (∀ k, σ k % m = k % m) ∧ ∀ k₁ k₂, k₁ / m = k₂ / m → σ k₁ / m = σ k₂ / m := by
  constructor
  · rintro ⟨τ, rfl⟩
    refine ⟨fun k ↦ Nat.blockPerm_mod m τ k, fun k₁ k₂ hk ↦ ?_⟩
    simp only [Nat.blockPermHom_apply, Nat.blockPerm_div, hk]
  · rintro ⟨hmod, hdiv⟩
    have hm : 0 < m := Nat.pos_of_neZero m
    have hmod_symm : ∀ y, σ.symm y % m = y % m := fun y ↦ by
      rw [← hmod (σ.symm y), σ.apply_symm_apply]
    let τ : Equiv.Perm ℕ :=
      { toFun := fun q ↦ σ (q * m) / m
        invFun := fun q ↦ σ.symm (q * m) / m
        left_inv := fun q ↦ by
          dsimp only
          rw [← nat_block_mul_eq m σ hmod q, σ.symm_apply_apply, Nat.mul_div_cancel _ hm]
        right_inv := fun q ↦ by
          dsimp only
          rw [← nat_block_mul_eq m σ.symm hmod_symm q, σ.apply_symm_apply,
            Nat.mul_div_cancel _ hm] }
    refine ⟨τ, ?_⟩
    ext k
    obtain ⟨⟨q, r⟩, rfl⟩ := (Nat.divModEquiv m).symm.surjective k
    simp only [Nat.divModEquiv_symm_apply, Nat.blockPermHom_apply, Nat.blockPerm_mul_add]
    have hk_div : (q * m + (r : ℕ)) / m = (q * m) / m := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add,
        Nat.mul_div_cancel _ hm]
    have hσ_div : σ (q * m + r) / m = τ q := hdiv _ _ hk_div
    have hσ_mod : σ (q * m + r) % m = r := by
      rw [hmod, Nat.mul_add_mod_of_lt r.isLt]
    calc
      τ q * m + (r : ℕ) = σ (q * m + r) / m * m + σ (q * m + r) % m := by rw [hσ_div, hσ_mod]
      _ = σ (q * m + r) := Nat.div_add_mod' _ _

/-- For any block width `m > 1`, the transposition `Equiv.swap 0 1` on `ℕ` does not lie in the
image of `PaperLib.Nat.blockPermHom m`. -/
theorem Nat.swap_zero_one_notMem_range_blockPermHom (m : ℕ) [NeZero m] (hm : 1 < m) :
    Equiv.swap (0 : ℕ) 1 ∉ Set.range (Nat.blockPermHom m) := by
  rw [Nat.mem_range_blockPermHom_iff]
  rintro ⟨hmod, _⟩
  have h0 := hmod 0
  rw [Equiv.swap_apply_left, Nat.mod_eq_of_lt hm, Nat.zero_mod] at h0
  exact one_ne_zero h0

/-- For any block width `m > 1`, `PaperLib.Nat.blockPermHom m` is not surjective. -/
theorem Nat.not_surjective_blockPermHom (m : ℕ) [NeZero m] (hm : 1 < m) :
    ¬ Function.Surjective (Nat.blockPermHom m) := by
  intro hsurj
  exact Nat.swap_zero_one_notMem_range_blockPermHom m hm (hsurj (Equiv.swap (0 : ℕ) 1))

/-- The transposition `Equiv.swap 0 1` on `ℕ` does not lie in the image of
`PaperLib.Nat.blockPermHom 2`. -/
theorem Nat.swap_zero_one_notMem_range_blockPermHom_two :
    Equiv.swap (0 : ℕ) 1 ∉ Set.range (Nat.blockPermHom 2) :=
  Nat.swap_zero_one_notMem_range_blockPermHom 2 (by omega)

/-- For any nonzero block width `m`, the block permutation of `Equiv.swap 0 1` on `ℕ` is
nontrivial. -/
theorem Nat.blockPerm_swap_zero_one_ne_one (m : ℕ) [NeZero m] :
    Nat.blockPerm m (Equiv.swap (0 : ℕ) 1) ≠ 1 := by
  intro h
  rw [← Nat.blockPerm_one m] at h
  have h0 := congrArg (fun τ : Equiv.Perm ℕ ↦ τ 0) (Nat.blockPerm_injective m h)
  simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h0
  exact one_ne_zero h0

/-- The width-`2` block permutation of `Equiv.swap 0 1` on `ℕ` is a nontrivial element of the
image of `PaperLib.Nat.blockPermHom 2`. -/
theorem Nat.blockPerm_two_swap_zero_one_ne_one :
    Nat.blockPerm 2 (Equiv.swap (0 : ℕ) 1) ≠ 1 :=
  Nat.blockPerm_swap_zero_one_ne_one 2

end NatBlockPerm

section IntBlockPerm

/-- The permutation of `ℤ` that permutes consecutive Euclidean blocks of width `m` by `τ` while
preserving the nonnegative remainder `Fin m` within each block. -/
def Int.blockPerm (m : ℕ) [NeZero m] (τ : Equiv.Perm ℤ) : Equiv.Perm ℤ :=
  (Int.divModEquiv m).symm.permCongr (Equiv.prodCongr τ (Equiv.refl (Fin m)))

/-- Unfolding characterization of `PaperLib.Int.blockPerm` via `Int.divModEquiv`. -/
theorem Int.blockPerm_def (m : ℕ) [NeZero m] (τ : Equiv.Perm ℤ) :
    Int.blockPerm m τ =
      (Int.divModEquiv m).symm.permCongr (Equiv.prodCongr τ (Equiv.refl (Fin m))) := by
  rfl

/-- `PaperLib.Int.blockPerm m τ` moves position `r : Fin m` of Euclidean block `q : ℤ` to position
`r` of block `τ q`. -/
@[simp, grind =]
theorem Int.blockPerm_mul_add (m : ℕ) [NeZero m] (τ : Equiv.Perm ℤ) (q : ℤ) (r : Fin m) :
    Int.blockPerm m τ (q * m + r) = τ q * m + r := by
  have h (k : ℤ) : k * (m : ℤ) + (r : ℤ) = (Int.divModEquiv m).symm (k, r) :=
    (Int.divModEquiv_symm_apply m (k, r)).symm
  rw [h, h, Int.blockPerm_def]
  simp [-Int.divModEquiv_symm_apply]

/-- The integer block permutation induced by `1 : Equiv.Perm ℤ` is `1`. -/
@[simp]
theorem Int.blockPerm_one (m : ℕ) [NeZero m] : Int.blockPerm m 1 = 1 := by
  ext z
  obtain ⟨⟨q, r⟩, rfl⟩ := (Int.divModEquiv m).symm.surjective z
  simp only [Int.divModEquiv_symm_apply, Int.blockPerm_mul_add, Equiv.Perm.coe_one, id_eq]

/-- The integer block permutation induced by `Equiv.refl ℤ` is `Equiv.refl ℤ`. -/
theorem Int.blockPerm_refl (m : ℕ) [NeZero m] :
    Int.blockPerm m (Equiv.refl ℤ) = Equiv.refl ℤ :=
  Int.blockPerm_one m

/-- `PaperLib.Int.blockPerm m` preserves permutation multiplication (composition). -/
@[simp]
theorem Int.blockPerm_mul (m : ℕ) [NeZero m] (τ₁ τ₂ : Equiv.Perm ℤ) :
    Int.blockPerm m (τ₁ * τ₂) = Int.blockPerm m τ₁ * Int.blockPerm m τ₂ := by
  ext z
  obtain ⟨⟨q, r⟩, rfl⟩ := (Int.divModEquiv m).symm.surjective z
  simp only [Int.divModEquiv_symm_apply, Equiv.Perm.coe_mul, Function.comp_apply,
    Int.blockPerm_mul_add]

/-- The monoid homomorphism `Equiv.Perm ℤ →* Equiv.Perm ℤ` sending an integer block-index
permutation `τ` to the width-`m` block permutation `PaperLib.Int.blockPerm m τ`. -/
def Int.blockPermHom (m : ℕ) [NeZero m] : Equiv.Perm ℤ →* Equiv.Perm ℤ where
  toFun := Int.blockPerm m
  map_one' := Int.blockPerm_one m
  map_mul' := Int.blockPerm_mul m

/-- Explicit constructor characterization of `PaperLib.Int.blockPermHom`. -/
theorem Int.blockPermHom_def (m : ℕ) [NeZero m] :
    Int.blockPermHom m =
      { toFun := Int.blockPerm m, map_one' := Int.blockPerm_one m,
        map_mul' := Int.blockPerm_mul m } := by
  rfl

/-- Applying `PaperLib.Int.blockPermHom m` evaluates `PaperLib.Int.blockPerm m`. -/
@[simp, grind =]
theorem Int.blockPermHom_apply (m : ℕ) [NeZero m] (τ : Equiv.Perm ℤ) :
    Int.blockPermHom m τ = Int.blockPerm m τ := by
  rfl

/-- `PaperLib.Int.blockPerm m` commutes with group inversion in `Equiv.Perm ℤ`. -/
@[simp]
theorem Int.blockPerm_inv (m : ℕ) [NeZero m] (τ : Equiv.Perm ℤ) :
    (Int.blockPerm m τ)⁻¹ = Int.blockPerm m τ⁻¹ :=
  (map_inv (Int.blockPermHom m) τ).symm

/-- `PaperLib.Int.blockPerm m` commutes with `Equiv.symm`. -/
theorem Int.blockPerm_symm (m : ℕ) [NeZero m] (τ : Equiv.Perm ℤ) :
    (Int.blockPerm m τ).symm = Int.blockPerm m τ.symm :=
  Int.blockPerm_inv m τ

/-- Euclidean quotient of `PaperLib.Int.blockPerm m τ z` by `(m : ℤ)` applies `τ` to the block
index `z / m`. -/
@[simp, grind =]
theorem Int.blockPerm_ediv (m : ℕ) [NeZero m] (τ : Equiv.Perm ℤ) (z : ℤ) :
    Int.blockPerm m τ z / m = τ (z / m) := by
  obtain ⟨⟨q, r⟩, rfl⟩ := (Int.divModEquiv m).symm.surjective z
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
  have hr0 : (0 : ℤ) ≤ (r : ℕ) := Int.natCast_nonneg r
  have hrm : ((r : ℕ) : ℤ) < m := Int.ofNat_lt.mpr r.isLt
  simp only [Int.divModEquiv_symm_apply, Int.blockPerm_mul_add]
  rw [Int.add_comm (q * m), Int.add_mul_ediv_right _ _ hm, Int.ediv_eq_zero_of_lt hr0 hrm,
    Int.zero_add, Int.add_comm (τ q * m), Int.add_mul_ediv_right _ _ hm,
    Int.ediv_eq_zero_of_lt hr0 hrm, Int.zero_add]

/-- `PaperLib.Int.blockPerm m τ` preserves the Euclidean remainder modulo `(m : ℤ)`. -/
@[simp, grind =]
theorem Int.blockPerm_emod (m : ℕ) [NeZero m] (τ : Equiv.Perm ℤ) (z : ℤ) :
    Int.blockPerm m τ z % m = z % m := by
  obtain ⟨⟨q, r⟩, rfl⟩ := (Int.divModEquiv m).symm.surjective z
  simp only [Int.divModEquiv_symm_apply, Int.blockPerm_mul_add]
  rw [Int.add_comm (τ q * m), Int.add_mul_emod_self_right,
    Int.add_comm (q * m), Int.add_mul_emod_self_right]

/-- For nonzero block width `m`, `PaperLib.Int.blockPerm m` is injective. -/
theorem Int.blockPerm_injective (m : ℕ) [NeZero m] : Function.Injective (Int.blockPerm m) := by
  intro τ₁ τ₂ h
  ext q
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
  have hq := congrArg (fun σ : Equiv.Perm ℤ ↦ σ (q * m) / m) h
  simpa only [Int.blockPerm_ediv, Int.mul_ediv_cancel _ hm] using hq

/-- For nonzero block width `m`, `PaperLib.Int.blockPermHom m` is injective. -/
theorem Int.blockPermHom_injective (m : ℕ) [NeZero m] :
    Function.Injective (Int.blockPermHom m) :=
  Int.blockPerm_injective m

private lemma int_block_mul_eq (m : ℕ) (π : Equiv.Perm ℤ) (hmod : ∀ z : ℤ, π z % m = z % m)
    (q : ℤ) :
    π (q * m) = (π (q * m) / m) * m := by
  have h := (Int.ediv_mul_add_emod (π (q * m)) m).symm
  rwa [hmod, Int.mul_emod_left, Int.add_zero] at h

/-- A permutation `σ : Equiv.Perm ℤ` lies in the range of `PaperLib.Int.blockPermHom m` if and
only if it preserves Euclidean remainders modulo `m` everywhere and respects equality of Euclidean
quotients modulo `m`. -/
theorem Int.mem_range_blockPermHom_iff (m : ℕ) [NeZero m] (σ : Equiv.Perm ℤ) :
    σ ∈ Set.range (Int.blockPermHom m) ↔
      (∀ z : ℤ, σ z % m = z % m) ∧ ∀ z₁ z₂ : ℤ, z₁ / m = z₂ / m → σ z₁ / m = σ z₂ / m := by
  constructor
  · rintro ⟨τ, rfl⟩
    refine ⟨fun z ↦ Int.blockPerm_emod m τ z, fun z₁ z₂ hz ↦ ?_⟩
    simp only [Int.blockPermHom_apply, Int.blockPerm_ediv, hz]
  · rintro ⟨hmod, hdiv⟩
    have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
    have hmod_symm : ∀ w, σ.symm w % m = w % m := fun w ↦ by
      rw [← hmod (σ.symm w), σ.apply_symm_apply]
    let τ : Equiv.Perm ℤ :=
      { toFun := fun q ↦ σ (q * m) / m
        invFun := fun q ↦ σ.symm (q * m) / m
        left_inv := fun q ↦ by
          dsimp only
          rw [← int_block_mul_eq m σ hmod q, σ.symm_apply_apply, Int.mul_ediv_cancel _ hm]
        right_inv := fun q ↦ by
          dsimp only
          rw [← int_block_mul_eq m σ.symm hmod_symm q, σ.apply_symm_apply,
            Int.mul_ediv_cancel _ hm] }
    refine ⟨τ, ?_⟩
    ext z
    obtain ⟨⟨q, r⟩, rfl⟩ := (Int.divModEquiv m).symm.surjective z
    have hr0 : (0 : ℤ) ≤ (r : ℕ) := Int.natCast_nonneg r
    have hrm : ((r : ℕ) : ℤ) < m := Int.ofNat_lt.mpr r.isLt
    simp only [Int.divModEquiv_symm_apply, Int.blockPermHom_apply, Int.blockPerm_mul_add]
    have hz_div : (q * m + ((r : ℕ) : ℤ)) / m = (q * m) / m := by
      rw [Int.add_comm, Int.add_mul_ediv_right _ _ hm, Int.ediv_eq_zero_of_lt hr0 hrm,
        Int.zero_add, Int.mul_ediv_cancel _ hm]
    have hσ_div : σ (q * m + r) / m = τ q := hdiv _ _ hz_div
    have hσ_mod : σ (q * m + r) % m = r := by
      rw [hmod, Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0 hrm]
    calc
      τ q * m + ((r : ℕ) : ℤ) = σ (q * m + r) / m * m + σ (q * m + r) % m := by
        rw [hσ_div, hσ_mod]
      _ = σ (q * m + r) := Int.ediv_mul_add_emod _ _

/-- For any block width `m > 1`, the transposition `Equiv.swap 0 1` on `ℤ` does not lie in the
image of `PaperLib.Int.blockPermHom m`. -/
theorem Int.swap_zero_one_notMem_range_blockPermHom (m : ℕ) [NeZero m] (hm : 1 < m) :
    Equiv.swap (0 : ℤ) 1 ∉ Set.range (Int.blockPermHom m) := by
  rw [Int.mem_range_blockPermHom_iff]
  rintro ⟨hmod, _⟩
  have h0 := hmod 0
  have h10 : (0 : ℤ) ≤ 1 := by decide
  have h1m : (1 : ℤ) < m := by omega
  rw [Equiv.swap_apply_left, Int.emod_eq_of_lt h10 h1m, Int.zero_emod] at h0
  exact one_ne_zero h0

/-- For any block width `m > 1`, `PaperLib.Int.blockPermHom m` is not surjective. -/
theorem Int.not_surjective_blockPermHom (m : ℕ) [NeZero m] (hm : 1 < m) :
    ¬ Function.Surjective (Int.blockPermHom m) := by
  intro hsurj
  exact Int.swap_zero_one_notMem_range_blockPermHom m hm (hsurj (Equiv.swap (0 : ℤ) 1))

/-- The transposition `Equiv.swap 0 1` on `ℤ` does not lie in the image of
`PaperLib.Int.blockPermHom 2`. -/
theorem Int.swap_zero_one_notMem_range_blockPermHom_two :
    Equiv.swap (0 : ℤ) 1 ∉ Set.range (Int.blockPermHom 2) :=
  Int.swap_zero_one_notMem_range_blockPermHom 2 (by omega)

/-- For any nonzero block width `m`, the block permutation of `Equiv.swap 0 1` on `ℤ` is
nontrivial. -/
theorem Int.blockPerm_swap_zero_one_ne_one (m : ℕ) [NeZero m] :
    Int.blockPerm m (Equiv.swap (0 : ℤ) 1) ≠ 1 := by
  intro h
  rw [← Int.blockPerm_one m] at h
  have h0 := congrArg (fun τ : Equiv.Perm ℤ ↦ τ 0) (Int.blockPerm_injective m h)
  simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h0
  exact one_ne_zero h0

/-- The width-`2` block permutation of `Equiv.swap 0 1` on `ℤ` is a nontrivial element of the
image of `PaperLib.Int.blockPermHom 2`. -/
theorem Int.blockPerm_two_swap_zero_one_ne_one :
    Int.blockPerm 2 (Equiv.swap (0 : ℤ) 1) ≠ 1 :=
  Int.blockPerm_swap_zero_one_ne_one 2

end IntBlockPerm

section Examples

-- Non-vacuity sanity checks on unequal blocks `Fin 2 ⊕ Fin 3` and negative integer blocks.
example :
    TauCeti.finSumFinRevEquiv 3 2 5 (by omega) ((Sum.inl (1 : Fin 2)).swap) =
      (TauCeti.finSumFinRevEquiv 2 3 5 (by omega) (Sum.inl 1)).rev ∧
    Int.blockPerm 2 (Equiv.swap (-2 : ℤ) 1) (-3) = 3 := by
  refine ⟨Equiv.finSumFinRevEquiv_swap_general (p := 2) (q := 3) (n := 5) rfl rfl _, ?_⟩
  have hz : (-3 : ℤ) = (-2 : ℤ) * (2 : ℕ) + ((1 : Fin 2) : ℕ) := by decide
  rw [hz, Int.blockPerm_mul_add, Equiv.swap_apply_left]
  decide

end Examples

end PaperLib
