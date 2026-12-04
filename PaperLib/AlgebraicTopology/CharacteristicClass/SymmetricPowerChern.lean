/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial

/-!
# Symmetric-Power Chern Polynomials and Line-Bundle Twists

This module develops the formal Chern-root calculus for line-bundle twists on arbitrary finite
index sets and for symmetric powers of rank-$2$ vector bundles under standard Lean axioms. In
particular, it establishes the root-reversal dual-twist identity relating the dual of a twisted
symmetric power to a determinant-twisted symmetric power, together with its consequences for total
Chern polynomials, individual Chern classes, power-sum and rational Chern characters,
Hirzebruch–Riemann–Roch degree pairings, low-degree explicit expansions, quadratic Chern character
and Bogomolov discriminant identities, and concrete non-vacuity and sharpness examples.

## Main definitions

- `PaperLib.AlgebraicTopology.twistRoots`: line-bundle twisted formal Chern roots
  $(x \otimes L)_i = x_i + l$.
- `PaperLib.AlgebraicTopology.symPowTwoRoots`: formal Chern roots $(k - i) x_0 + i x_1$ of the
  $k$-th symmetric power of a rank-$2$ root family.

## Main results

- `PaperLib.AlgebraicTopology.firstChernClass_twistRoots`,
  `PaperLib.AlgebraicTopology.totalChernPoly_twistRoots`,
  `PaperLib.AlgebraicTopology.chernClass_twistRoots`,
  `PaperLib.AlgebraicTopology.chernCharPow_twistRoots`,
  `PaperLib.AlgebraicTopology.chernChar_twistRoots`:
  Chern polynomial, Chern class, and Chern character formulas for line-bundle twists.
- `PaperLib.AlgebraicTopology.symPowTwoRoots_zero`,
  `PaperLib.AlgebraicTopology.symPowTwoRoots_one`,
  `PaperLib.AlgebraicTopology.symPowTwoRoots_rev`,
  `PaperLib.AlgebraicTopology.symPowTwoRoots_twistRoots`,
  `PaperLib.AlgebraicTopology.symPowTwoRoots_add_rev`:
  base cases, reversal symmetry, and line-bundle twist equivariance of rank-$2$ symmetric powers.
- `PaperLib.AlgebraicTopology.neg_twistRoots_symPowTwoRoots_comp_rev`,
  `PaperLib.AlgebraicTopology.totalChernPoly_neg_symPowTwoRoots`,
  `PaperLib.AlgebraicTopology.totalChernPoly_neg_twistRoots_symPowTwoRoots`,
  `PaperLib.AlgebraicTopology.chernClass_neg_twistRoots_symPowTwoRoots`,
  `PaperLib.AlgebraicTopology.chernCharPow_neg_twistRoots_symPowTwoRoots`,
  `PaperLib.AlgebraicTopology.chernChar_neg_twistRoots_symPowTwoRoots`,
  `PaperLib.AlgebraicTopology.totalChernPoly_neg_symPowTwoRoots_sub_add_firstChernClass`,
  `PaperLib.AlgebraicTopology.chernClass_neg_symPowTwoRoots_sub_add_firstChernClass`,
  `PaperLib.AlgebraicTopology.chernCharPow_neg_symPowTwoRoots_sub_add_firstChernClass`,
  `PaperLib.AlgebraicTopology.chernChar_neg_symPowTwoRoots_sub_add_firstChernClass`,
  `PaperLib.AlgebraicTopology.sum_chernChar_neg_twistRoots_symPowTwoRoots_mul`,
  `PaperLib.AlgebraicTopology.linearMap_sum_chernChar_neg_twistRoots_symPowTwoRoots_mul`:
  dual-versus-determinant-twist splitting-principle identities for symmetric powers of rank-$2$
  bundles and equality of linear degree pairings.
- `PaperLib.AlgebraicTopology.firstChernClass_symPowTwoRoots`,
  `PaperLib.AlgebraicTopology.two_mul_firstChernClass_symPowTwoRoots`,
  `PaperLib.AlgebraicTopology.HasTrivialFirstChern.symPowTwoRoots`,
  `PaperLib.AlgebraicTopology.totalChernPoly_symPowTwoRoots_zero`,
  `PaperLib.AlgebraicTopology.totalChernPoly_symPowTwoRoots_one`,
  `PaperLib.AlgebraicTopology.totalChernPoly_symPowTwoRoots_two`,
  `PaperLib.AlgebraicTopology.chernClass_symPowTwoRoots_two_two`,
  `PaperLib.AlgebraicTopology.topChernClass_symPowTwoRoots_two`,
  `PaperLib.AlgebraicTopology.chernClass_symPowTwoRoots_two_three`,
  `PaperLib.AlgebraicTopology.six_mul_chernCharPow_symPowTwoRoots_two`,
  `PaperLib.AlgebraicTopology.twentyFour_mul_chernClass_symPowTwoRoots_two`,
  `PaperLib.AlgebraicTopology.twelve_mul_bogomolov_symPowTwoRoots`:
  first Chern class, low-degree total Chern polynomials, quadratic power-sum, second Chern class,
  and Bogomolov discriminant scaling for symmetric powers of rank-$2$ root families.
- `PaperLib.AlgebraicTopology.exists_symPowTwoRoots_dual_twist_nontrivial_int`,
  `PaperLib.AlgebraicTopology.exists_symPowTwoRoots_dual_twist_sharp_int`,
  `PaperLib.AlgebraicTopology.exists_symPowTwoRoots_chernChar_twist_nontrivial_rat`:
  concrete non-vacuity and determinant-exponent sharpness examples over $\mathbb{Z}$ and
  $\mathbb{Q}$.

## References

- F. Hirzebruch, *Topological Methods in Algebraic Geometry*, Springer-Verlag, Berlin, 1966,
  doi:10.1007/978-3-662-30697-0.
- W. Fulton, *Intersection Theory*, 2nd ed., Springer-Verlag, New York, 1998,
  doi:10.1007/978-1-4612-1700-8.
- J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, ISBN 0-691-08122-0, doi:10.1515/9781400881826.
-/

public section

open AlgebraicTopology Polynomial

namespace PaperLib.AlgebraicTopology

section TwistRoots

section Basic

variable {ι κ R : Type*}

/-- Line-bundle twisted formal Chern roots $(x \otimes L)_i = x_i + l$. -/
@[expose] def twistRoots [Add R] (x : ι → R) (l : R) : ι → R := fun i ↦ x i + l

/-- Evaluation of `twistRoots x l` at index $i \in \iota$. -/
@[grind =] lemma twistRoots_apply [Add R] (x : ι → R) (l : R) (i : ι) :
    twistRoots x l i = x i + l := rfl

/-- Twisting by the zero class leaves the formal root family unchanged. -/
@[simp, grind =] theorem twistRoots_zero [AddMonoid R] (x : ι → R) : twistRoots x 0 = x := by
  ext i; simp [twistRoots_apply]

/-- Successive line-bundle twists add: $(x \otimes L_1) \otimes L_2 = x \otimes (L_1 + L_2)$. -/
@[simp, grind =] theorem twistRoots_twistRoots [AddSemigroup R] (x : ι → R) (l₁ l₂ : R) :
    twistRoots (twistRoots x l₁) l₂ = twistRoots x (l₁ + l₂) := by
  ext i; simp [twistRoots_apply, add_assoc]

/-- Negating a twisted root family negates both the base roots and the twisting class. -/
@[simp, grind =] theorem neg_twistRoots [AddCommGroup R] (x : ι → R) (l : R) :
    -twistRoots x l = twistRoots (-x) (-l) := by
  ext i; simp only [Pi.neg_apply, twistRoots_apply, neg_add_rev]; abel

/-- Reindexing commutes with twisting by a line-bundle class. -/
theorem twistRoots_comp_equiv [Add R] (e : ι ≃ κ) (x : κ → R) (l : R) :
    twistRoots (x ∘ e) l = twistRoots x l ∘ e := rfl

/-- Additive homomorphism functoriality of `twistRoots`. -/
theorem map_twistRoots {S F : Type*} [Add R] [Add S] [FunLike F R S] [AddHomClass F R S]
    (f : F) (x : ι → R) (l : R) :
    f ∘ twistRoots x l = twistRoots (f ∘ x) (f l) := by
  ext i; simp [twistRoots_apply, map_add]

/-- Identification of `twistRoots x l` with tensor product by a single-root line bundle. -/
theorem twistRoots_eq_tensorRoots_comp [Add R] (x : ι → R) (l : R) :
    twistRoots x l = tensorRoots x (fun _ : Unit ↦ l) ∘ (Equiv.prodPUnit ι).symm := by
  ext i; rfl

end Basic

section CommSemiring

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- First Chern class of a line-bundle twisted root family:
$c_1(x \otimes L) = c_1(x) + |\iota| \, l$. -/
@[simp, grind =] theorem firstChernClass_twistRoots (x : ι → R) (l : R) :
    firstChernClass (twistRoots x l) = firstChernClass x + (Fintype.card ι : R) * l := by
  simp [firstChernClass_def, twistRoots_apply, Finset.sum_add_distrib, nsmul_eq_mul]

/-- Total Chern polynomial of a line-bundle twisted root family:
$c_t(x \otimes L) = \sum_{j = 0}^{|\iota|} c_j(x) \, t^j (1 + l t)^{|\iota| - j}$. -/
theorem totalChernPoly_twistRoots (x : ι → R) (l : R) :
    totalChernPoly (twistRoots x l) =
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        C (chernClass x j) * X ^ j * (1 + C l * X) ^ (Fintype.card ι - j) := by
  classical
  -- Step 1: Rewrite each linear factor as `(1 + l * X) + x_i * X` and expand the product.
  have hprod : totalChernPoly (twistRoots x l) =
      ∏ i : ι, ((1 + C l * X) + C (x i) * X) := by
    rw [totalChernPoly_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [twistRoots_apply, map_add]; ring
  rw [hprod, Finset.prod_add]
  -- Step 2: Reindex `t ↦ Finset.univ \ t` to express powerset products via `card ι - s.card`.
  have hpow : ∑ t ∈ (Finset.univ : Finset ι).powerset,
        (∏ i ∈ t, (1 + C l * X)) * (∏ i ∈ Finset.univ \ t, (C (x i) * X)) =
      ∑ s ∈ (Finset.univ : Finset ι).powerset,
        (∏ i ∈ s, (C (x i) * X)) * (1 + C l * X) ^ (Fintype.card ι - s.card) := by
    refine Finset.sum_bij (fun t _ ↦ Finset.univ \ t)
      (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun t₁ ht₁ t₂ ht₂ h ↦ by
        have ht₁' := Finset.mem_powerset.mp ht₁
        have ht₂' := Finset.mem_powerset.mp ht₂
        have h1 : Finset.univ \ (Finset.univ \ t₁) = t₁ := Finset.sdiff_sdiff_eq_self ht₁'
        have h2 : Finset.univ \ (Finset.univ \ t₂) = t₂ := Finset.sdiff_sdiff_eq_self ht₂'
        rw [← h1, ← h2, h])
      (fun s hs ↦ ⟨Finset.univ \ s, Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs)⟩)
      (fun t _ ↦ ?_)
    have hcard : t.card = Fintype.card ι - (Finset.univ \ t).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hle : t.card ≤ Fintype.card ι := Finset.card_le_univ t
      omega
    rw [Finset.prod_const, hcard, mul_comm]
  -- Step 3: Group subsets by cardinality `j = s.card` and identify `chernClass x j`.
  rw [hpow]
  have hgroup : ∑ s ∈ (Finset.univ : Finset ι).powerset,
        (∏ i ∈ s, (C (x i) * X)) * (1 + C l * X) ^ (Fintype.card ι - s.card) =
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        ∑ s ∈ (Finset.univ : Finset ι).powersetCard j,
          (∏ i ∈ s, (C (x i) * X)) * (1 + C l * X) ^ (Fintype.card ι - j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (Fintype.card ι + 1))
      (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.powersetCard_eq_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hgroup]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [chernClass_eq_sum_powersetCard, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_const,
    (Finset.mem_powersetCard.mp hs).2]

private lemma coeff_one_add_C_mul_X_pow (l : R) (n k : ℕ) :
    ((1 + C l * X) ^ n).coeff k = (n.choose k : R) * l ^ k := by
  rw [add_comm 1 (C l * X), add_pow, finsetSum_coeff]
  have hterm (j : ℕ) :
      ((C l * X) ^ j * 1 ^ (n - j) * ((n.choose j : ℕ) : Polynomial R)).coeff k =
        if k = j then (n.choose j : R) * l ^ j else 0 := by
    rw [one_pow, mul_one, mul_pow, ← map_pow C, ← map_natCast C, mul_assoc, mul_comm (X ^ j),
      ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
    split_ifs
    · rw [mul_comm]
    · rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range, Nat.lt_succ_iff] at hk; omega),
      Nat.cast_zero, zero_mul]

/-- Degree-$m$ Chern class of a line-bundle twisted root family:
$c_m(x \otimes L) = \sum_{j = 0}^{m} \binom{|\iota| - j}{m - j} l^{m - j} c_j(x)$. -/
theorem chernClass_twistRoots (x : ι → R) (l : R) (m : ℕ) :
    chernClass (twistRoots x l) m =
      ∑ j ∈ Finset.range (m + 1),
        ((Fintype.card ι - j).choose (m - j) : R) * l ^ (m - j) * chernClass x j := by
  have hterm (j : ℕ) :
      (C (chernClass x j) * X ^ j * (1 + C l * X) ^ (Fintype.card ι - j)).coeff m =
        if j ≤ m then ((Fintype.card ι - j).choose (m - j) : R) * l ^ (m - j) * chernClass x j
        else 0 := by
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ j), coeff_mul_X_pow']
    split_ifs with hjm
    · rw [coeff_one_add_C_mul_X_pow, mul_comm]
    · rw [mul_zero]
  rw [chernClass_def, totalChernPoly_twistRoots, finsetSum_coeff]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro j hj hnot
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hgt : Fintype.card ι < j := by
      simp only [Finset.mem_filter, Finset.mem_range] at hnot
      omega
    rw [chernClass_eq_zero_of_card_lt x hgt, mul_zero]

/-- Binomial expansion of the power-sum Chern character of a line-bundle twisted root family:
$\mathrm{ch}_k^{\mathrm{pow}}(x \otimes L) =
\sum_{m = 0}^{k} \binom{k}{m} \, \mathrm{ch}_m^{\mathrm{pow}}(x) \, l^{k - m}$. -/
theorem chernCharPow_twistRoots (x : ι → R) (l : R) (k : ℕ) :
    chernCharPow (twistRoots x l) k =
      ∑ m ∈ Finset.range (k + 1), (k.choose m : R) * chernCharPow x m * l ^ (k - m) := by
  have heq := chernCharPow_tensorRoots x (fun _ : Unit ↦ l) k
  rw [twistRoots_eq_tensorRoots_comp, chernCharPow_comp_equiv, heq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [chernCharPow_def, Fintype.sum_unique, mul_assoc]

/-- Cauchy-convolution formula for the rational Chern character of a line-bundle twisted root
family over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem chernChar_twistRoots [Algebra ℚ R] (x : ι → R) (l : R) (n : ℕ) :
    chernChar (twistRoots x l) n =
      ∑ p ∈ Finset.antidiagonal n,
        chernChar x p.1 * (((p.2.factorial : ℚ)⁻¹ : ℚ) • l ^ p.2) := by
  have heq := chernChar_tensorRoots x (fun _ : Unit ↦ l) n
  rw [twistRoots_eq_tensorRoots_comp, chernChar_comp_equiv, heq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [chernChar_def, chernCharPow_def, Fintype.sum_unique]

end CommSemiring

end TwistRoots

section SymPowTwoRoots

section AddCommMonoid

variable {R : Type*} [AddCommMonoid R]

/-- Formal Chern roots of the $k$-th symmetric power $\mathrm{Sym}^k(x)$ of a rank-$2$ root family
$x : \mathrm{Fin}\,2 \to R$, given by $(k - i) x_0 + i x_1$ for $i \in \mathrm{Fin}\,(k + 1)$. -/
@[expose] def symPowTwoRoots (x : Fin 2 → R) (k : ℕ) : Fin (k + 1) → R :=
  fun i ↦ (k - i.val) • x 0 + i.val • x 1

/-- Evaluation of `symPowTwoRoots x k` at $i \in \mathrm{Fin}\,(k + 1)$. -/
@[grind =] lemma symPowTwoRoots_apply (x : Fin 2 → R) (k : ℕ) (i : Fin (k + 1)) :
    symPowTwoRoots x k i = (k - i.val) • x 0 + i.val • x 1 := rfl

/-- Evaluation of `symPowTwoRoots x k` at the initial index $0$. -/
@[grind =] theorem symPowTwoRoots_zero_idx (x : Fin 2 → R) (k : ℕ) :
    symPowTwoRoots x k 0 = k • x 0 := by simp [symPowTwoRoots_apply]

/-- Evaluation of `symPowTwoRoots x k` at the final index `Fin.last k`. -/
@[grind =] theorem symPowTwoRoots_last (x : Fin 2 → R) (k : ℕ) :
    symPowTwoRoots x k (Fin.last k) = k • x 1 := by simp [symPowTwoRoots_apply]

/-- The $0$-th symmetric power of any rank-$2$ root family has identically zero root. -/
@[simp, grind =] theorem symPowTwoRoots_zero (x : Fin 2 → R) :
    symPowTwoRoots x 0 = 0 := by
  ext i; fin_cases i; simp [symPowTwoRoots_apply]

/-- The $1$-st symmetric power of a rank-$2$ root family recovers the original roots. -/
@[simp, grind =] theorem symPowTwoRoots_one (x : Fin 2 → R) :
    symPowTwoRoots x 1 = x := by
  ext i; fin_cases i <;> simp [symPowTwoRoots_apply]

/-- Reversal formula for `symPowTwoRoots`: evaluating at `i.rev` swaps the weights of $x_0$ and
$x_1$. -/
theorem symPowTwoRoots_rev (x : Fin 2 → R) (k : ℕ) (i : Fin (k + 1)) :
    symPowTwoRoots x k i.rev = i.val • x 0 + (k - i.val) • x 1 := by
  have hle : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  simp [symPowTwoRoots_apply, Fin.val_rev, Nat.sub_sub_self hle]

/-- Reversing the two base roots reverses the symmetric-power root list. -/
theorem symPowTwoRoots_comp_rev (x : Fin 2 → R) (k : ℕ) :
    symPowTwoRoots (x ∘ Fin.rev) k = symPowTwoRoots x k ∘ Fin.rev := by
  ext i
  rw [Function.comp_apply, symPowTwoRoots_rev, symPowTwoRoots_apply]
  have h0 : (x ∘ Fin.rev) 0 = x 1 := rfl
  have h1 : (x ∘ Fin.rev) 1 = x 0 := rfl
  rw [h0, h1, add_comm]

/-- Sum of opposite symmetric-power roots:
$\mathrm{Sym}^k(x)_i + \mathrm{Sym}^k(x)_{\mathrm{rev}(i)} = k \cdot (x_0 + x_1)$. -/
theorem symPowTwoRoots_add_rev (x : Fin 2 → R) (k : ℕ) (i : Fin (k + 1)) :
    symPowTwoRoots x k i + symPowTwoRoots x k i.rev = k • (x 0 + x 1) := by
  have hle : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  rw [symPowTwoRoots_apply, symPowTwoRoots_rev]
  calc (k - i.val) • x 0 + i.val • x 1 + (i.val • x 0 + (k - i.val) • x 1)
    _ = ((k - i.val) • x 0 + i.val • x 0) + (i.val • x 1 + (k - i.val) • x 1) := by abel
    _ = ((k - i.val) + i.val) • x 0 + (i.val + (k - i.val)) • x 1 := by simp [add_nsmul]
    _ = k • x 0 + k • x 1 := by rw [Nat.sub_add_cancel hle, Nat.add_sub_of_le hle]
    _ = k • (x 0 + x 1) := by rw [smul_add]

/-- Line-bundle twist equivariance of symmetric powers:
$\mathrm{Sym}^k(x \otimes L) = \mathrm{Sym}^k(x) \otimes L^{\otimes k}$. -/
@[simp, grind =] theorem symPowTwoRoots_twistRoots (x : Fin 2 → R) (l : R) (k : ℕ) :
    symPowTwoRoots (twistRoots x l) k = twistRoots (symPowTwoRoots x k) (k • l) := by
  ext i
  have hle : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  simp only [symPowTwoRoots_apply, twistRoots_apply, smul_add]
  calc (k - i.val) • x 0 + (k - i.val) • l + (i.val • x 1 + i.val • l)
    _ = (k - i.val) • x 0 + i.val • x 1 + ((k - i.val) • l + i.val • l) := by abel
    _ = (k - i.val) • x 0 + i.val • x 1 + ((k - i.val) + i.val) • l := by rw [add_nsmul]
    _ = (k - i.val) • x 0 + i.val • x 1 + k • l := by rw [Nat.sub_add_cancel hle]

/-- Additive-homomorphism functoriality of `symPowTwoRoots`. -/
theorem map_symPowTwoRoots {S F : Type*} [AddCommMonoid S] [FunLike F R S]
    [AddMonoidHomClass F R S] (f : F) (x : Fin 2 → R) (k : ℕ) :
    f ∘ symPowTwoRoots x k = symPowTwoRoots (f ∘ x) k := by
  ext i; simp [symPowTwoRoots_apply, map_add, map_nsmul]

end AddCommMonoid

section AddCommGroup

variable {R : Type*} [AddCommGroup R]

/-- Negating the base roots negates the symmetric-power roots. -/
@[simp, grind =] theorem symPowTwoRoots_neg (x : Fin 2 → R) (k : ℕ) :
    symPowTwoRoots (-x) k = -symPowTwoRoots x k := by
  ext i; simp only [symPowTwoRoots_apply, Pi.neg_apply, smul_neg]; abel

end AddCommGroup

section CommSemiring

variable {R : Type*} [CommSemiring R]

private lemma sum_fin_sub {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ i : Fin (k + 1), f (k - i.val) = ∑ i : Fin (k + 1), f i.val := by
  have hrev : ∑ i : Fin (k + 1), f (k - i.val) = ∑ i : Fin (k + 1), f (Fin.revPerm i).val :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_rev]
  exact hrev.trans (Fintype.sum_equiv Fin.revPerm _ (fun i : Fin (k + 1) ↦ f i.val) fun _ ↦ rfl)

private lemma sum_fin_val (k : ℕ) :
    ∑ i : Fin (k + 1), i.val = k * (k + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ n) (k + 1), Finset.sum_range_id]
  simp [mul_comm]

private lemma sum_fin_sub_val (k : ℕ) :
    ∑ i : Fin (k + 1), (k - i.val) = k * (k + 1) / 2 := by
  rw [sum_fin_sub k (fun n ↦ n), sum_fin_val]

private lemma two_mul_half_mul_succ (k : ℕ) :
    (2 : R) * ((k * (k + 1) / 2 : ℕ) : R) = ((k * (k + 1) : ℕ) : R) := by
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' ⟨m, by omega⟩]

/-- Multiplicative form of `symPowTwoRoots` over a commutative semiring $R$:
$\mathrm{Sym}^k(x)_i = (k - i) x_0 + i x_1$. -/
theorem symPowTwoRoots_apply_mul (x : Fin 2 → R) (k : ℕ) (i : Fin (k + 1)) :
    symPowTwoRoots x k i = ((k - i.val : ℕ) : R) * x 0 + (i.val : R) * x 1 := by
  simp [symPowTwoRoots_apply, nsmul_eq_mul]

/-- Sum of opposite symmetric-power roots in terms of `firstChernClass`:
$\mathrm{Sym}^k(x)_i + \mathrm{Sym}^k(x)_{\mathrm{rev}(i)} = k \, c_1(x)$. -/
theorem symPowTwoRoots_add_rev_eq_mul_firstChernClass (x : Fin 2 → R) (k : ℕ) (i : Fin (k + 1)) :
    symPowTwoRoots x k i + symPowTwoRoots x k i.rev = (k : R) * firstChernClass x := by
  rw [symPowTwoRoots_add_rev, nsmul_eq_mul, firstChernClass_def, Fin.sum_univ_two]

/-- First Chern class of the $k$-th symmetric power of a rank-$2$ root family:
$c_1(\mathrm{Sym}^k(x)) = \frac{k(k + 1)}{2} \, c_1(x)$. -/
@[simp, grind =] theorem firstChernClass_symPowTwoRoots (x : Fin 2 → R) (k : ℕ) :
    firstChernClass (symPowTwoRoots x k) = ((k * (k + 1) / 2 : ℕ) : R) * firstChernClass x := by
  rw [firstChernClass_def, firstChernClass_def, Fin.sum_univ_two]
  simp_rw [symPowTwoRoots_apply_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_fin_sub_val, sum_fin_val, mul_add]

/-- Doubled first Chern class identity without integer division:
$2 \, c_1(\mathrm{Sym}^k(x)) = k(k + 1) \, c_1(x)$. -/
theorem two_mul_firstChernClass_symPowTwoRoots (x : Fin 2 → R) (k : ℕ) :
    2 * firstChernClass (symPowTwoRoots x k) = ((k * (k + 1) : ℕ) : R) * firstChernClass x := by
  rw [firstChernClass_symPowTwoRoots, ← mul_assoc, two_mul_half_mul_succ]

/-- `HasTrivialFirstChern` is preserved by symmetric powers of rank-$2$ root families. -/
theorem HasTrivialFirstChern.symPowTwoRoots {x : Fin 2 → R} (hx : HasTrivialFirstChern x)
    (k : ℕ) : HasTrivialFirstChern (symPowTwoRoots x k) :=
  ⟨by rw [firstChernClass_symPowTwoRoots, hx.firstChernClass_eq_zero, mul_zero]⟩

/-- Instance closure of `HasTrivialFirstChern` under `symPowTwoRoots`. -/
instance instHasTrivialFirstChernSymPowTwoRoots (x : Fin 2 → R) (k : ℕ)
    [hx : HasTrivialFirstChern x] : HasTrivialFirstChern (symPowTwoRoots x k) :=
  HasTrivialFirstChern.symPowTwoRoots hx k

/-- Total Chern polynomial of the $0$-th symmetric power: $c_t(\mathrm{Sym}^0(x)) = 1$. -/
theorem totalChernPoly_symPowTwoRoots_zero (x : Fin 2 → R) :
    totalChernPoly (symPowTwoRoots x 0) = 1 := by
  rw [symPowTwoRoots_zero, totalChernPoly_zero]

/-- Total Chern polynomial of the $1$-st symmetric power: $c_t(\mathrm{Sym}^1(x)) = c_t(x)$. -/
theorem totalChernPoly_symPowTwoRoots_one (x : Fin 2 → R) :
    totalChernPoly (symPowTwoRoots x 1) = totalChernPoly x := by
  rw [symPowTwoRoots_one]

/-- Explicit total Chern polynomial of $\mathrm{Sym}^2(x)$ in terms of $c_1(x)$ and
$c_{\mathrm{top}}(x)$. -/
theorem totalChernPoly_symPowTwoRoots_two (x : Fin 2 → R) :
    totalChernPoly (symPowTwoRoots x 2) =
      1 + C (3 * firstChernClass x) * X +
        C (2 * firstChernClass x ^ 2 + 4 * topChernClass x) * X ^ 2 +
        C (4 * firstChernClass x * topChernClass x) * X ^ 3 := by
  rw [totalChernPoly_def, firstChernClass_def, topChernClass_def, Fin.prod_univ_three,
    Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [symPowTwoRoots_apply_mul, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul,
    add_zero, zero_add]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Second Chern class of $\mathrm{Sym}^2(x)$:
$c_2(\mathrm{Sym}^2(x)) = 2 c_1(x)^2 + 4 c_{\mathrm{top}}(x)$. -/
theorem chernClass_symPowTwoRoots_two_two (x : Fin 2 → R) :
    chernClass (symPowTwoRoots x 2) 2 = 2 * firstChernClass x ^ 2 + 4 * topChernClass x := by
  rw [chernClass_def, totalChernPoly_symPowTwoRoots_two]
  simp only [coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num

/-- Top Chern class of $\mathrm{Sym}^2(x)$:
$c_{\mathrm{top}}(\mathrm{Sym}^2(x)) = 4 c_1(x) c_{\mathrm{top}}(x)$. -/
theorem topChernClass_symPowTwoRoots_two (x : Fin 2 → R) :
    topChernClass (symPowTwoRoots x 2) = 4 * firstChernClass x * topChernClass x := by
  rw [topChernClass_def, firstChernClass_def, topChernClass_def, Fin.prod_univ_three,
    Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [symPowTwoRoots_apply_mul, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul,
    add_zero, zero_add]
  ring

/-- Third Chern class of $\mathrm{Sym}^2(x)$:
$c_3(\mathrm{Sym}^2(x)) = 4 c_1(x) c_{\mathrm{top}}(x)$. -/
theorem chernClass_symPowTwoRoots_two_three (x : Fin 2 → R) :
    chernClass (symPowTwoRoots x 2) 3 = 4 * firstChernClass x * topChernClass x := by
  have h := chernClass_card (symPowTwoRoots x 2)
  rw [Fintype.card_fin] at h
  rw [h, topChernClass_symPowTwoRoots_two]

end CommSemiring

section DualTwist

variable {R : Type*} [CommRing R]

/-- Root-reversal duality identity for rank-$2$ symmetric powers:
$-\mathrm{Sym}^k(x)_{\mathrm{rev}(i)} = \mathrm{Sym}^k(x)_i - k \, c_1(x)$. -/
theorem neg_symPowTwoRoots_rev (x : Fin 2 → R) (k : ℕ) (i : Fin (k + 1)) :
    -symPowTwoRoots x k i.rev = symPowTwoRoots x k i - (k : R) * firstChernClass x := by
  have h := symPowTwoRoots_add_rev_eq_mul_firstChernClass x k i
  linear_combination -h

/-- Functional reversal identity relating the dual of $\mathrm{Sym}^k(x)$ to its determinant
twist: $(-\mathrm{Sym}^k(x)) \circ \mathrm{rev} = \mathrm{Sym}^k(x) \otimes (-k \, c_1(x))$. -/
theorem neg_symPowTwoRoots_comp_rev (x : Fin 2 → R) (k : ℕ) :
    (-symPowTwoRoots x k) ∘ Fin.rev =
      twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x) := by
  ext i
  simp only [Function.comp_apply, Pi.neg_apply, twistRoots_apply, neg_symPowTwoRoots_rev]
  ring

/-- Functional reversal identity for a line-bundle twisted rank-$2$ symmetric power:
$(-(\mathrm{Sym}^k(x) \otimes L)) \circ \mathrm{rev} =
\mathrm{Sym}^k(x) \otimes (-k \, c_1(x) - l)$. -/
theorem neg_twistRoots_symPowTwoRoots_comp_rev (x : Fin 2 → R) (k : ℕ) (l : R) :
    (-twistRoots (symPowTwoRoots x k) l) ∘ Fin.rev =
      twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x - l) := by
  ext i
  simp only [Function.comp_apply, Pi.neg_apply, twistRoots_apply]
  have h := symPowTwoRoots_add_rev_eq_mul_firstChernClass x k i
  linear_combination -h

/-- Splitting-principle total Chern polynomial duality for rank-$2$ symmetric powers:
$c_t(-\mathrm{Sym}^k(x)) = c_t(\mathrm{Sym}^k(x) \otimes (-k \, c_1(x)))$. -/
theorem totalChernPoly_neg_symPowTwoRoots (x : Fin 2 → R) (k : ℕ) :
    totalChernPoly (-symPowTwoRoots x k) =
      totalChernPoly (twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x)) := by
  rw [← totalChernPoly_comp_equiv Fin.revPerm (-symPowTwoRoots x k)]
  exact congrArg totalChernPoly (neg_symPowTwoRoots_comp_rev x k)

/-- Explicit subtraction form of `totalChernPoly_neg_symPowTwoRoots`. -/
theorem totalChernPoly_neg_symPowTwoRoots_sub (x : Fin 2 → R) (k : ℕ) :
    totalChernPoly (fun i ↦ -symPowTwoRoots x k i) =
      totalChernPoly (fun i ↦ symPowTwoRoots x k i - (k : R) * firstChernClass x) := by
  have heq : twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x) =
      fun i ↦ symPowTwoRoots x k i - (k : R) * firstChernClass x := by
    ext i; simp only [twistRoots_apply]; ring
  rw [← heq]
  exact totalChernPoly_neg_symPowTwoRoots x k

/-- Splitting-principle total Chern polynomial duality for a line-bundle twisted rank-$2$
symmetric power:
$c_t(-(\mathrm{Sym}^k(x) \otimes L)) = c_t(\mathrm{Sym}^k(x) \otimes (-k \, c_1(x) - l))$. -/
theorem totalChernPoly_neg_twistRoots_symPowTwoRoots (x : Fin 2 → R) (k : ℕ) (l : R) :
    totalChernPoly (-twistRoots (symPowTwoRoots x k) l) =
      totalChernPoly (twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x - l)) := by
  rw [← totalChernPoly_comp_equiv Fin.revPerm (-twistRoots (symPowTwoRoots x k) l)]
  exact congrArg totalChernPoly (neg_twistRoots_symPowTwoRoots_comp_rev x k l)

/-- Individual Chern class equality for the dual and determinant-twisted symmetric powers. -/
theorem chernClass_neg_symPowTwoRoots (x : Fin 2 → R) (k m : ℕ) :
    chernClass (-symPowTwoRoots x k) m =
      chernClass (twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x)) m := by
  rw [chernClass_def, chernClass_def, totalChernPoly_neg_symPowTwoRoots]

/-- Individual Chern class equality for a line-bundle twisted rank-$2$ symmetric power and its
determinant-twisted dual. -/
theorem chernClass_neg_twistRoots_symPowTwoRoots (x : Fin 2 → R) (k : ℕ) (l : R) (m : ℕ) :
    chernClass (-twistRoots (symPowTwoRoots x k) l) m =
      chernClass (twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x - l)) m := by
  rw [chernClass_def, chernClass_def, totalChernPoly_neg_twistRoots_symPowTwoRoots]

/-- Power-sum Chern character equality for the dual and determinant-twisted symmetric powers. -/
theorem chernCharPow_neg_symPowTwoRoots (x : Fin 2 → R) (k m : ℕ) :
    chernCharPow (-symPowTwoRoots x k) m =
      chernCharPow (twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x)) m := by
  rw [← chernCharPow_comp_equiv Fin.revPerm (-symPowTwoRoots x k) m]
  exact congrArg (fun y ↦ chernCharPow y m) (neg_symPowTwoRoots_comp_rev x k)

/-- Power-sum Chern character equality for a line-bundle twisted rank-$2$ symmetric power and its
determinant-twisted dual. -/
theorem chernCharPow_neg_twistRoots_symPowTwoRoots (x : Fin 2 → R) (k : ℕ) (l : R) (m : ℕ) :
    chernCharPow (-twistRoots (symPowTwoRoots x k) l) m =
      chernCharPow (twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x - l)) m := by
  rw [← chernCharPow_comp_equiv Fin.revPerm (-twistRoots (symPowTwoRoots x k) l) m]
  exact congrArg (fun y ↦ chernCharPow y m) (neg_twistRoots_symPowTwoRoots_comp_rev x k l)

/-- Rational Chern character equality for the dual and determinant-twisted symmetric powers over
a commutative $\mathbb{Q}$-algebra $R$. -/
theorem chernChar_neg_symPowTwoRoots [Algebra ℚ R] (x : Fin 2 → R) (k n : ℕ) :
    chernChar (-symPowTwoRoots x k) n =
      chernChar (twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x)) n := by
  rw [chernChar_def, chernChar_def, chernCharPow_neg_symPowTwoRoots]

/-- Rational Chern character equality for a line-bundle twisted rank-$2$ symmetric power and its
determinant-twisted dual over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem chernChar_neg_twistRoots_symPowTwoRoots [Algebra ℚ R] (x : Fin 2 → R) (k : ℕ) (l : R)
    (n : ℕ) :
    chernChar (-twistRoots (symPowTwoRoots x k) l) n =
      chernChar (twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x - l)) n := by
  rw [chernChar_def, chernChar_def, chernCharPow_neg_twistRoots_symPowTwoRoots]

private lemma neg_twistRoots_sub_add_firstChernClass_eq (x : Fin 2 → R) (k : ℕ) (b : R) :
    (fun i ↦ -(symPowTwoRoots x k i - b + firstChernClass x)) =
      -twistRoots (symPowTwoRoots x k) (firstChernClass x - b) := by
  ext i; simp only [Pi.neg_apply, twistRoots_apply]; ring

private lemma twistRoots_add_sub_succ_firstChernClass_eq (x : Fin 2 → R) (k : ℕ) (b : R) :
    (fun i ↦ symPowTwoRoots x k i + b - ((k + 1 : ℕ) : R) * firstChernClass x) =
      twistRoots (symPowTwoRoots x k) (-(k : R) * firstChernClass x - (firstChernClass x - b)) := by
  ext i; simp only [twistRoots_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Total Chern polynomial duality with line-bundle twist $b$ and determinant shift $c_1(x)$:
$c_t(-(\mathrm{Sym}^k(x) - b + c_1(x))) = c_t(\mathrm{Sym}^k(x) + b - (k + 1) c_1(x))$. -/
theorem totalChernPoly_neg_symPowTwoRoots_sub_add_firstChernClass (x : Fin 2 → R) (k : ℕ) (b : R) :
    totalChernPoly (fun i ↦ -(symPowTwoRoots x k i - b + firstChernClass x)) =
      totalChernPoly
        (fun i ↦ symPowTwoRoots x k i + b - ((k + 1 : ℕ) : R) * firstChernClass x) := by
  rw [neg_twistRoots_sub_add_firstChernClass_eq, twistRoots_add_sub_succ_firstChernClass_eq]
  exact totalChernPoly_neg_twistRoots_symPowTwoRoots x k (firstChernClass x - b)

/-- Chern class duality with line-bundle twist $b$ and determinant shift $c_1(x)$. -/
theorem chernClass_neg_symPowTwoRoots_sub_add_firstChernClass (x : Fin 2 → R) (k : ℕ) (b : R)
    (m : ℕ) :
    chernClass (fun i ↦ -(symPowTwoRoots x k i - b + firstChernClass x)) m =
      chernClass
        (fun i ↦ symPowTwoRoots x k i + b - ((k + 1 : ℕ) : R) * firstChernClass x) m := by
  rw [chernClass_def, chernClass_def,
    totalChernPoly_neg_symPowTwoRoots_sub_add_firstChernClass]

/-- Power-sum Chern character duality with line-bundle twist $b$ and determinant shift $c_1(x)$. -/
theorem chernCharPow_neg_symPowTwoRoots_sub_add_firstChernClass (x : Fin 2 → R) (k : ℕ) (b : R)
    (m : ℕ) :
    chernCharPow (fun i ↦ -(symPowTwoRoots x k i - b + firstChernClass x)) m =
      chernCharPow
        (fun i ↦ symPowTwoRoots x k i + b - ((k + 1 : ℕ) : R) * firstChernClass x) m := by
  rw [neg_twistRoots_sub_add_firstChernClass_eq, twistRoots_add_sub_succ_firstChernClass_eq]
  exact chernCharPow_neg_twistRoots_symPowTwoRoots x k (firstChernClass x - b) m

/-- Rational Chern character duality with line-bundle twist $b$ and determinant shift $c_1(x)$
over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem chernChar_neg_symPowTwoRoots_sub_add_firstChernClass [Algebra ℚ R] (x : Fin 2 → R) (k : ℕ)
    (b : R) (n : ℕ) :
    chernChar (fun i ↦ -(symPowTwoRoots x k i - b + firstChernClass x)) n =
      chernChar
        (fun i ↦ symPowTwoRoots x k i + b - ((k + 1 : ℕ) : R) * firstChernClass x) n := by
  rw [chernChar_def, chernChar_def,
    chernCharPow_neg_symPowTwoRoots_sub_add_firstChernClass]

/-- Equality of degree-$n$ Cauchy pairings (such as Hirzebruch–Riemann–Roch $\mathrm{ch} \cdot
\mathrm{td}$ degree-$n$ components) between a dual twisted symmetric power and its
determinant-twisted counterpart. -/
theorem sum_chernChar_neg_twistRoots_symPowTwoRoots_mul [Algebra ℚ R] (x : Fin 2 → R) (k : ℕ)
    (l : R) (td : ℕ → R) (n : ℕ) :
    ∑ d ∈ Finset.range (n + 1),
        chernChar (-twistRoots (symPowTwoRoots x k) l) d * td (n - d) =
      ∑ d ∈ Finset.range (n + 1),
        chernChar (twistRoots (symPowTwoRoots x k)
          (-(k : R) * firstChernClass x - l)) d * td (n - d) := by
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [chernChar_neg_twistRoots_symPowTwoRoots]

/-- Equality of any $R$-linear functional (such as a Hirzebruch–Riemann–Roch degree pairing)
evaluated on the degree-$n$ product of the rational Chern character with an arbitrary class
sequence `td` for a dual twisted symmetric power and its determinant-twisted counterpart. -/
theorem linearMap_sum_chernChar_neg_twistRoots_symPowTwoRoots_mul [Algebra ℚ R]
    {M : Type*} [AddCommMonoid M] [Module R M] (φ : R →ₗ[R] M)
    (x : Fin 2 → R) (k : ℕ) (l : R) (td : ℕ → R) (n : ℕ) :
    φ (∑ d ∈ Finset.range (n + 1),
        chernChar (-twistRoots (symPowTwoRoots x k) l) d * td (n - d)) =
      φ (∑ d ∈ Finset.range (n + 1),
        chernChar (twistRoots (symPowTwoRoots x k)
          (-(k : R) * firstChernClass x - l)) d * td (n - d)) := by
  rw [sum_chernChar_neg_twistRoots_symPowTwoRoots_mul]

/-- Equality of degree-$n$ Hirzebruch–Riemann–Roch pairings for the dual-twist pair
$-(\mathrm{Sym}^k(x) - b + c_1(x))$ and $\mathrm{Sym}^k(x) + b - (k + 1) c_1(x)$. -/
theorem linearMap_sum_chernChar_neg_symPowTwoRoots_sub_add_firstChernClass_mul [Algebra ℚ R]
    {M : Type*} [AddCommMonoid M] [Module R M] (φ : R →ₗ[R] M)
    (x : Fin 2 → R) (k : ℕ) (b : R) (td : ℕ → R) (n : ℕ) :
    φ (∑ d ∈ Finset.range (n + 1),
        chernChar (fun i ↦ -(symPowTwoRoots x k i - b + firstChernClass x)) d * td (n - d)) =
      φ (∑ d ∈ Finset.range (n + 1),
        chernChar
          (fun i ↦ symPowTwoRoots x k i + b - ((k + 1 : ℕ) : R) * firstChernClass x) d *
            td (n - d)) := by
  have hsum :
      ∑ d ∈ Finset.range (n + 1),
          chernChar (fun i ↦ -(symPowTwoRoots x k i - b + firstChernClass x)) d * td (n - d) =
        ∑ d ∈ Finset.range (n + 1),
          chernChar
            (fun i ↦ symPowTwoRoots x k i + b - ((k + 1 : ℕ) : R) * firstChernClass x) d *
              td (n - d) :=
    Finset.sum_congr rfl fun d _ ↦ by
      rw [chernChar_neg_symPowTwoRoots_sub_add_firstChernClass]
  rw [hsum]

end DualTwist

section QuadraticAndBogomolov

variable {R : Type*} [CommRing R]

private lemma six_mul_sum_sq_fin (k : ℕ) :
    6 * ∑ i : Fin (k + 1), (i.val : R) ^ 2 =
      (k : R) * ((k : R) + 1) * (2 * (k : R) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    have hcast : ∑ i : Fin (k + 1), ((i.castSucc : Fin (k + 2)).val : R) ^ 2 =
        ∑ i : Fin (k + 1), (i.val : R) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_castSucc]
    rw [hcast, ih, Fin.val_last]
    push_cast
    ring

private lemma six_mul_sum_sub_sq_fin (k : ℕ) :
    6 * ∑ i : Fin (k + 1), ((k - i.val : ℕ) : R) ^ 2 =
      (k : R) * ((k : R) + 1) * (2 * (k : R) + 1) := by
  rw [sum_fin_sub k (fun n ↦ (n : R) ^ 2), six_mul_sum_sq_fin]

private lemma six_mul_sum_sub_mul_fin (k : ℕ) :
    6 * ∑ i : Fin (k + 1), ((k - i.val : ℕ) : R) * (i.val : R) =
      (k : R) * ((k : R) + 1) * ((k : R) - 1) := by
  have hsplit : ∑ i : Fin (k + 1), ((k - i.val : ℕ) : R) * (i.val : R) =
      (k : R) * (∑ i : Fin (k + 1), (i.val : R)) - ∑ i : Fin (k + 1), (i.val : R) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle : i.val ≤ k := Nat.le_of_lt_succ i.isLt
    rw [Nat.cast_sub hle]
    ring
  have htwo : 2 * ∑ i : Fin (k + 1), (i.val : R) = (k : R) * ((k : R) + 1) := by
    rw [← Nat.cast_sum, sum_fin_val, two_mul_half_mul_succ]
    push_cast
    ring
  rw [hsplit, mul_sub]
  have hlin : 6 * ((k : R) * ∑ i : Fin (k + 1), (i.val : R)) =
      3 * (k : R) * (2 * ∑ i : Fin (k + 1), (i.val : R)) := by ring
  rw [hlin, htwo, six_mul_sum_sq_fin]
  ring

private lemma four_mul_firstChernClass_symPowTwoRoots_sq (x : Fin 2 → R) (k : ℕ) :
    4 * firstChernClass (symPowTwoRoots x k) ^ 2 =
      ((k : R) * ((k : R) + 1)) ^ 2 * firstChernClass x ^ 2 := by
  have hc1 := two_mul_firstChernClass_symPowTwoRoots x k
  push_cast at hc1
  linear_combination (2 * firstChernClass (symPowTwoRoots x k) +
    (k : R) * ((k : R) + 1) * firstChernClass x) * hc1

/-- Quadratic power-sum Chern character formula for $\mathrm{Sym}^k(x)$ over any commutative ring
$R$: $6 \, \mathrm{ch}_2^{\mathrm{pow}}(\mathrm{Sym}^k(x)) =
k(k + 1)(2k + 1) c_1(x)^2 - 2 k(k + 1)(k + 2) c_{\mathrm{top}}(x)$. -/
theorem six_mul_chernCharPow_symPowTwoRoots_two (x : Fin 2 → R) (k : ℕ) :
    6 * chernCharPow (symPowTwoRoots x k) 2 =
      (k : R) * ((k : R) + 1) * (2 * (k : R) + 1) * firstChernClass x ^ 2 -
        2 * (k : R) * ((k : R) + 1) * ((k : R) + 2) * topChernClass x := by
  have hexp : chernCharPow (symPowTwoRoots x k) 2 =
      (∑ i : Fin (k + 1), ((k - i.val : ℕ) : R) ^ 2) * x 0 ^ 2 +
        2 * (∑ i : Fin (k + 1), ((k - i.val : ℕ) : R) * (i.val : R)) * (x 0 * x 1) +
        (∑ i : Fin (k + 1), (i.val : R) ^ 2) * x 1 ^ 2 := by
    rw [chernCharPow_def]
    simp_rw [symPowTwoRoots_apply_mul, add_sq, mul_pow]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have hmid : ∑ i : Fin (k + 1), 2 * (((k - i.val : ℕ) : R) * x 0) * ((i.val : R) * x 1) =
        2 * (∑ i : Fin (k + 1), ((k - i.val : ℕ) : R) * (i.val : R)) * (x 0 * x 1) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmid]
  rw [hexp, firstChernClass_def, topChernClass_def, Fin.sum_univ_two, Fin.prod_univ_two]
  have h1 := six_mul_sum_sub_sq_fin (R := R) k
  have h2 := six_mul_sum_sub_mul_fin (R := R) k
  have h3 := six_mul_sum_sq_fin (R := R) k
  linear_combination x 0 ^ 2 * h1 + 2 * (x 0 * x 1) * h2 + x 1 ^ 2 * h3

/-- Second Chern class formula for $\mathrm{Sym}^k(x)$ over any commutative ring $R$:
$24 \, c_2(\mathrm{Sym}^k(x)) =
k(k + 1)(k - 1)(3k + 2) c_1(x)^2 + 4 k(k + 1)(k + 2) c_{\mathrm{top}}(x)$. -/
theorem twentyFour_mul_chernClass_symPowTwoRoots_two (x : Fin 2 → R) (k : ℕ) :
    24 * chernClass (symPowTwoRoots x k) 2 =
      (k : R) * ((k : R) + 1) * ((k : R) - 1) * (3 * (k : R) + 2) * firstChernClass x ^ 2 +
        4 * (k : R) * ((k : R) + 1) * ((k : R) + 2) * topChernClass x := by
  have hnewt := firstChernClass_sq_eq_chernCharPow_two_add_two_mul_chernClass_two
    (symPowTwoRoots x k)
  have hc1sq := four_mul_firstChernClass_symPowTwoRoots_sq x k
  have hch2 := six_mul_chernCharPow_symPowTwoRoots_two x k
  linear_combination -12 * hnewt + 3 * hc1sq - 2 * hch2

/-- Bogomolov discriminant scaling under symmetric powers of a rank-$2$ root family:
$12 \bigl(2(k + 1) c_2(\mathrm{Sym}^k(x)) - k \, c_1(\mathrm{Sym}^k(x))^2\bigr) =
k(k + 1)^2(k + 2)\bigl(4 c_{\mathrm{top}}(x) - c_1(x)^2\bigr)$. -/
theorem twelve_mul_bogomolov_symPowTwoRoots (x : Fin 2 → R) (k : ℕ) :
    12 * (2 * ((k : R) + 1) * chernClass (symPowTwoRoots x k) 2 -
        (k : R) * firstChernClass (symPowTwoRoots x k) ^ 2) =
      (k : R) * ((k : R) + 1) ^ 2 * ((k : R) + 2) *
        (4 * topChernClass x - firstChernClass x ^ 2) := by
  have hc2 := twentyFour_mul_chernClass_symPowTwoRoots_two x k
  have hc1sq := four_mul_firstChernClass_symPowTwoRoots_sq x k
  linear_combination ((k : R) + 1) * hc2 - 3 * (k : R) * hc1sq

end QuadraticAndBogomolov

section Witnesses

private theorem symPowTwoRoots_dual_twist_witness_int :
    totalChernPoly (-symPowTwoRoots (![1, 3] : Fin 2 → ℤ) 2) =
      totalChernPoly
        (twistRoots (symPowTwoRoots (![1, 3] : Fin 2 → ℤ) 2)
          (-(2 : ℤ) * firstChernClass (![1, 3] : Fin 2 → ℤ))) ∧
      chernClass (-symPowTwoRoots (![1, 3] : Fin 2 → ℤ) 2) 1 = -12 := by
  refine ⟨totalChernPoly_neg_symPowTwoRoots (![1, 3] : Fin 2 → ℤ) 2, ?_⟩
  rw [chernClass_one, firstChernClass_neg, firstChernClass_symPowTwoRoots, firstChernClass_def,
    Fin.sum_univ_two]
  norm_num

/-- Non-vacuity example over $\mathbb{Z}$: there exist rank-$2$ roots and $k \ge 1$ for which the
dual and determinant-twisted symmetric powers agree and have nonzero first Chern class. -/
theorem exists_symPowTwoRoots_dual_twist_nontrivial_int :
    ∃ (x : Fin 2 → ℤ) (k : ℕ),
      totalChernPoly (-symPowTwoRoots x k) =
        totalChernPoly (twistRoots (symPowTwoRoots x k) (-(k : ℤ) * firstChernClass x)) ∧
        chernClass (-symPowTwoRoots x k) 1 ≠ 0 := by
  refine ⟨![1, 3], 2, symPowTwoRoots_dual_twist_witness_int.1, ?_⟩
  rw [symPowTwoRoots_dual_twist_witness_int.2]
  norm_num

private theorem symPowTwoRoots_dual_twist_wrong_exponent_int :
    totalChernPoly (-symPowTwoRoots (![1, 3] : Fin 2 → ℤ) 2) ≠
      totalChernPoly
        (twistRoots (symPowTwoRoots (![1, 3] : Fin 2 → ℤ) 2)
          (-((2 - 1 : ℕ) : ℤ) * firstChernClass (![1, 3] : Fin 2 → ℤ))) := by
  intro heq
  have h1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) heq
  change chernClass (-symPowTwoRoots (![1, 3] : Fin 2 → ℤ) 2) 1 =
    chernClass (twistRoots (symPowTwoRoots (![1, 3] : Fin 2 → ℤ) 2)
      (-((2 - 1 : ℕ) : ℤ) * firstChernClass (![1, 3] : Fin 2 → ℤ))) 1 at h1
  rw [chernClass_one, chernClass_one, firstChernClass_neg, firstChernClass_twistRoots,
    firstChernClass_symPowTwoRoots, firstChernClass_def, Fin.sum_univ_two] at h1
  norm_num at h1

/-- Existential sharpness example over $\mathbb{Z}$ showing that the determinant exponent $-k$ in
the symmetric-power dual-twist identity cannot be lowered to $-(k - 1)$. -/
theorem exists_symPowTwoRoots_dual_twist_sharp_int :
    ∃ (x : Fin 2 → ℤ) (k : ℕ), 1 ≤ k ∧
      totalChernPoly (-symPowTwoRoots x k) ≠
        totalChernPoly
          (twistRoots (symPowTwoRoots x k) (-((k - 1 : ℕ) : ℤ) * firstChernClass x)) :=
  ⟨![1, 3], 2, by omega, symPowTwoRoots_dual_twist_wrong_exponent_int⟩

/-- Concrete non-vacuity example over $\mathbb{Q}$ for the rational Chern character of the
twisted dual symmetric power with `x = ![1, 3]`, `k = 2`, `b = 5`. -/
theorem exists_symPowTwoRoots_chernChar_twist_nontrivial_rat :
    ∃ (x : Fin 2 → ℚ) (k : ℕ) (b : ℚ),
      chernChar (fun i ↦ -(symPowTwoRoots x k i - b + firstChernClass x)) 2 =
        chernChar
          (fun i ↦ symPowTwoRoots x k i + b - ((k + 1 : ℕ) : ℚ) * firstChernClass x) 2 ∧
        chernChar (fun i ↦ -(symPowTwoRoots x k i - b + firstChernClass x)) 2 ≠ 0 := by
  refine ⟨![1, 3], 2, 5,
    chernChar_neg_symPowTwoRoots_sub_add_firstChernClass (![1, 3] : Fin 2 → ℚ) 2 5 2, ?_⟩
  rw [chernChar_def, chernCharPow_def, firstChernClass_def, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [symPowTwoRoots_apply_mul, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num

end Witnesses

end SymPowTwoRoots

end PaperLib.AlgebraicTopology
