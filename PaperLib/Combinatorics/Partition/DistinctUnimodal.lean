module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Algebra.Polynomial.LefschetzPolynomial
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Distinct-Parts Generating Polynomials and Unimodality

This module develops the distinct-parts generating polynomial
`Polynomial.distinctPartsPoly R m := ∏ i ∈ Finset.Icc 1 m, (1 + X ^ i)` over commutative semirings,
its combinatorial interpretations via subset sums and integer partitions into distinct bounded
parts, its palindromicity and self-reciprocity, Proctor's type-$B_m$ linear-algebraic proof of the
Dynkin–Hughes–Proctor unimodality theorem, and the extension to products
`∏ i ∈ Finset.Icc 1 m, (1 + X ^ i) ^ e i` with nonincreasing exponent sequences via the
Andrews–Stanley product theorem:

- Algebraic, combinatorial, and reciprocal API for `Polynomial.distinctPartsPoly`: zero/successor
  recurrences, coefficient mapping, constant term, monicity, degree `m * (m + 1) / 2` over
  nontrivial commutative semirings, evaluation `2 ^ m` at `1`, subset-sum and `Nat.Partition`
  enumerative formulas, `IsPalindromicAt`, and `IsSelfReciprocal`.
- The Dynkin–Hughes–Proctor theorem (`Polynomial.isLefschetzAt_distinctPartsPoly`,
  `Polynomial.isUnimodalFin_distinctPartsPoly`) over any ordered commutative semiring, proved via
  type-$B_m$ raising and lowering operators on `Finset (Fin m) → ℝ`, the principal
  $\mathfrak{sl}_2$ sum-of-squares identity on homogeneous weight subspaces, and dimension
  monotonicity from `LinearMap.finrank_le_finrank_of_injective`.
- Unimodality of `∏ i ∈ Finset.Icc 1 m, (1 + X ^ i) ^ e i` for antitone exponents `e` on
  `Finset.Icc 1 m` (`Polynomial.isLefschetzAt_prod_one_add_X_pow_of_antitone`), together with a
  concrete example (`distinctPartsPoly ℤ 4` at degree `10`) and a counterexample
  (`(1 + X) * (1 + X ^ 3)` at degree `4`) showing sharpness of exponent monotonicity.

## Main declarations

- `Polynomial.distinctPartsPoly`: generating polynomial `∏ i ∈ Finset.Icc 1 m, (1 + X ^ i)`.
- `Polynomial.natDegree_distinctPartsPoly`, `Polynomial.monic_distinctPartsPoly`,
  `Polynomial.eval_one_distinctPartsPoly`: degree, monicity, and evaluation at `1`.
- `Polynomial.coeff_distinctPartsPoly_eq_card_powerset`,
  `Polynomial.coeff_distinctPartsPoly_eq_card_partition`: subset-sum and distinct-parts partition
  interpretations of `(distinctPartsPoly R m).coeff k`.
- `Polynomial.isPalindromicAt_distinctPartsPoly`, `Polynomial.isSelfReciprocal_distinctPartsPoly`:
  palindromicity at `m * (m + 1) / 2` and self-reciprocity.
- `Polynomial.isLefschetzAt_distinctPartsPoly`, `Polynomial.isUnimodalFin_distinctPartsPoly`:
  the Dynkin–Hughes–Proctor unimodality theorem over ordered commutative semirings.
- `Polynomial.isLefschetzAt_prod_one_add_X_pow_of_antitone`: Lefschetz unimodality of
  `∏ i ∈ Finset.Icc 1 m, (1 + X ^ i) ^ e i` for nonincreasing exponent sequences.
- `Polynomial.isLefschetzAt_ten_distinctPartsPoly_four`,
  `Polynomial.not_isLefschetzAt_four_one_add_X_mul_one_add_X_cube`: concrete degree-`10` example
  and exponent-monotonicity sharpness counterexample.
-/

namespace Polynomial

open PaperLib.Polynomial

section DistinctPartsPolyBasic

private lemma triNum_succ (m : ℕ) :
    m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
  have h : (m + 1) * (m + 2) = m * (m + 1) + (m + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ zero_lt_two]

private lemma two_mul_triNum (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← triNum_succ, mul_add, ih]
    ring

private lemma Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_Icc_one_id (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, i = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [Icc_one_succ, Finset.sum_insert hnot, ih, add_comm, triNum_succ]

/-- The distinct-parts generating polynomial $D_m(X) = \prod_{i = 1}^m (1 + X^i) \in R[X]$ over a
commutative semiring $R$. -/
@[expose]
public noncomputable def distinctPartsPoly (R : Type*) [CommSemiring R] (m : ℕ) : R[X] :=
  ∏ i ∈ Finset.Icc 1 m, (1 + X ^ i)

/-- Definitional equality for `Polynomial.distinctPartsPoly`. -/
public lemma distinctPartsPoly_def (R : Type*) [CommSemiring R] (m : ℕ) :
    distinctPartsPoly R m = ∏ i ∈ Finset.Icc 1 m, (1 + X ^ i) :=
  rfl

/-- At $m = 0$, `distinctPartsPoly R 0` is the unit polynomial $1$. -/
@[simp, grind =]
public theorem distinctPartsPoly_zero (R : Type*) [CommSemiring R] :
    distinctPartsPoly R 0 = 1 := by
  simp [distinctPartsPoly_def]

/-- Multiplicative step recurrence $D_{m + 1}(X) = D_m(X) (1 + X^{m + 1})$. -/
public theorem distinctPartsPoly_succ (R : Type*) [CommSemiring R] (m : ℕ) :
    distinctPartsPoly R (m + 1) = distinctPartsPoly R m * (1 + X ^ (m + 1)) := by
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [distinctPartsPoly_def, distinctPartsPoly_def, Icc_one_succ, Finset.prod_insert hnot, mul_comm]

/-- Ring homomorphisms map `distinctPartsPoly R m` to `distinctPartsPoly S m`. -/
@[simp]
public theorem map_distinctPartsPoly {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (m : ℕ) :
    (distinctPartsPoly R m).map f = distinctPartsPoly S m := by
  simp only [distinctPartsPoly_def, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_pow, map_X]

/-- The constant coefficient of `distinctPartsPoly R m` equals $1$. -/
@[simp]
public theorem coeff_zero_distinctPartsPoly (R : Type*) [CommSemiring R] (m : ℕ) :
    (distinctPartsPoly R m).coeff 0 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [distinctPartsPoly_succ, mul_coeff_zero, ih, coeff_add, AddMonoidAlgebra.coeff_one_zero,
      coeff_X_pow, ite_eq_right (Nat.succ_ne_zero m).symm, add_zero, mul_one]

/-- Over any commutative semiring $R$, `distinctPartsPoly R m` is monic. -/
public theorem monic_distinctPartsPoly (R : Type*) [CommSemiring R] (m : ℕ) :
    (distinctPartsPoly R m).Monic := by
  induction m with
  | zero =>
    rw [distinctPartsPoly_zero]
    exact monic_one
  | succ m ih =>
    rw [distinctPartsPoly_succ]
    refine ih.mul ?_
    rw [add_comm, ← C_1]
    exact monic_X_pow_add_C 1 (Nat.succ_ne_zero m)

/-- Over any nontrivial commutative semiring $R$, `distinctPartsPoly R m` has exact degree
$m (m + 1) / 2$. -/
@[simp]
public theorem natDegree_distinctPartsPoly (R : Type*) [CommSemiring R] [Nontrivial R] (m : ℕ) :
    (distinctPartsPoly R m).natDegree = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmon : (1 + X ^ (m + 1) : R[X]).Monic := by
      rw [add_comm, ← C_1]
      exact monic_X_pow_add_C 1 (Nat.succ_ne_zero m)
    have hdeg : (1 + X ^ (m + 1) : R[X]).natDegree = m + 1 := by
      rw [add_comm, ← C_1, natDegree_X_pow_add_C]
    rw [distinctPartsPoly_succ, (monic_distinctPartsPoly R m).natDegree_mul hmon, ih, hdeg,
      triNum_succ]

/-- Evaluating `distinctPartsPoly R m` at $1$ yields $2^m$. -/
public theorem eval_one_distinctPartsPoly (R : Type*) [CommSemiring R] (m : ℕ) :
    (distinctPartsPoly R m).eval 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [distinctPartsPoly_succ, eval_mul, ih, eval_add, eval_one, eval_pow, eval_X, one_pow,
      one_add_one_eq_two, pow_succ]

/-- The degree-$k$ coefficient of `distinctPartsPoly R m` equals the cast to $R$ of the number of
subsets $S \subseteq \{1, \dots, m\}$ whose elements sum to $k$. -/
public theorem coeff_distinctPartsPoly_eq_card_powerset (R : Type*) [CommSemiring R] (m k : ℕ) :
    (distinctPartsPoly R m).coeff k =
      (((Finset.Icc 1 m).powerset.filter fun S ↦ ∑ i ∈ S, i = k).card : R) := by
  have hpow : ∀ S : Finset ℕ, (∏ i ∈ S, (X : R[X]) ^ i) = X ^ (∑ i ∈ S, i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
  rw [distinctPartsPoly_def, Finset.prod_one_add,
    Finset.sum_congr rfl fun S _ ↦ hpow S, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_boole]
  congr 2; ext S; simp only [Finset.mem_filter]; exact and_congr_right' eq_comm

private def powersetSumEquivPartition (m k : ℕ) :
    ((Finset.Icc 1 m).powerset.filter fun S ↦ ∑ i ∈ S, i = k) ≃
      {lam : k.Partition // lam.parts.Nodup ∧ ∀ p ∈ lam.parts, p ≤ m} where
  toFun S :=
    have hS := Finset.mem_filter.mp S.2
    ⟨⟨S.1.val,
        fun {i} hi ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp (Finset.mem_powerset.mp hS.1 hi)).1,
        by simpa using hS.2⟩,
      S.1.nodup, fun p hp ↦ (Finset.mem_Icc.mp (Finset.mem_powerset.mp hS.1 hp)).2⟩
  invFun lam :=
    ⟨⟨lam.1.parts, lam.2.1⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun p hp ↦ Finset.mem_Icc.mpr ⟨lam.1.parts_pos hp, lam.2.2 p hp⟩,
        by simpa using lam.1.parts_sum⟩⟩
  left_inv S := by ext x; rfl
  right_inv lam := by ext : 1; exact Nat.Partition.ext rfl

/-- The degree-$k$ coefficient of `distinctPartsPoly R m` equals the cast to $R$ of the number of
integer partitions of $k$ into pairwise distinct parts bounded above by $m$. -/
public theorem coeff_distinctPartsPoly_eq_card_partition (R : Type*) [CommSemiring R] (m k : ℕ) :
    (distinctPartsPoly R m).coeff k =
      (Fintype.card {lam : k.Partition // lam.parts.Nodup ∧ ∀ p ∈ lam.parts, p ≤ m} : R) := by
  rw [coeff_distinctPartsPoly_eq_card_powerset]
  congr 1
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (powersetSumEquivPartition m k)

private lemma isPalindromicAt_one_add_X_pow (R : Type*) [Semiring R] (d : ℕ) :
    IsPalindromicAt d (1 + X ^ d : R[X]) := by
  rw [isPalindromicAt_iff_coeff]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_add, coeff_one, coeff_X_pow,
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · simp only [coeff_add, coeff_one, coeff_X_pow]
    rcases eq_or_ne d 0 with rfl | hd0
    · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      rfl
    · by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.sub_zero, ite_eq_right hd0, ite_eq_left rfl,
          ite_eq_left rfl, ite_eq_right hd0.symm, zero_add, add_zero]
      · by_cases hid : i = d
        · subst hid
          rw [Nat.sub_self, ite_eq_left rfl, ite_eq_right hd0,
            ite_eq_right hd0.symm, ite_eq_left rfl, add_zero, zero_add]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right hi0, ite_eq_right hid]

/-- Over any commutative semiring $R$, `distinctPartsPoly R m` is palindromic at formal degree
$m (m + 1) / 2$. -/
public theorem isPalindromicAt_distinctPartsPoly (R : Type*) [CommSemiring R] (m : ℕ) :
    IsPalindromicAt (m * (m + 1) / 2) (distinctPartsPoly R m) := by
  induction m with
  | zero =>
    rw [distinctPartsPoly_zero]
    exact IsPalindromicAt.one_zero
  | succ m ih =>
    rw [distinctPartsPoly_succ, ← triNum_succ]
    exact ih.mul (isPalindromicAt_one_add_X_pow R (m + 1))

/-- Over any nontrivial commutative semiring $R$, `distinctPartsPoly R m` is self-reciprocal. -/
public theorem isSelfReciprocal_distinctPartsPoly (R : Type*) [CommSemiring R] [Nontrivial R]
    (m : ℕ) :
    (distinctPartsPoly R m).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, reverse, natDegree_distinctPartsPoly]
  exact (isPalindromicAt_distinctPartsPoly R m).reflect_eq

end DistinctPartsPolyBasic

section DynkinProctor

private def subsetWeight {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  ∑ r ∈ S, (r.1 + 1)

private lemma coeff_distinctPartsPoly_nat_eq_card_subsetWeight (m k : ℕ) :
    (distinctPartsPoly ℕ m).coeff k =
      Fintype.card {S : Finset (Fin m) // subsetWeight S = k} := by
  rw [coeff_distinctPartsPoly_eq_card_powerset, Nat.cast_id]
  let emb : Fin m ↪ ℕ := ⟨fun r ↦ r.1 + 1, fun a b (h : a.1 + 1 = b.1 + 1) ↦ Fin.ext (by omega)⟩
  calc
    ((Finset.Icc 1 m).powerset.filter fun S ↦ ∑ i ∈ S, i = k).card
        = (Finset.univ.filter fun S : Finset (Fin m) ↦ subsetWeight S = k).card := by
          symm
          refine Finset.card_bij (fun S _ ↦ S.map emb) ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hS ⊢
            refine ⟨fun x hx ↦ ?_, ?_⟩
            · obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hx
              have hr := r.2
              exact Finset.mem_Icc.mpr ⟨by change 1 ≤ r.1 + 1; omega, by change r.1 + 1 ≤ m; omega⟩
            · rw [Finset.sum_map]
              exact hS
          · intro S₁ _ S₂ _ hEq
            exact Finset.map_injective emb hEq
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_powerset] at hT
            let S : Finset (Fin m) := Finset.univ.filter fun r ↦ r.1 + 1 ∈ T
            have hmap : S.map emb = T := by
              ext x
              simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
              refine ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦ ?_⟩
              have hxIcc := Finset.mem_Icc.mp (hT.1 hx)
              exact ⟨⟨x - 1, by omega⟩, by simpa [Nat.sub_add_cancel hxIcc.1] using hx,
                by change (x - 1) + 1 = x; omega⟩
            refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩, hmap⟩
            have hsum : ∑ i ∈ S.map emb, i = subsetWeight S := Finset.sum_map S emb fun x ↦ x
            rw [← hsum, hmap]
            exact hT.2
    _ = Fintype.card {S : Finset (Fin m) // subsetWeight S = k} :=
          (Fintype.card_of_subtype
            (Finset.univ.filter fun S : Finset (Fin m) ↦ subsetWeight S = k)
            fun S ↦ by simp).symm

private def E_op_single {m : ℕ} (r : Fin m) :
    (Finset (Fin m) → ℝ) →ₗ[ℝ] (Finset (Fin m) → ℝ) where
  toFun v T :=
    if r.1 = 0 then
      if r ∈ T then v (T.erase r) else 0
    else
      let prev : Fin m := ⟨r.1 - 1, by omega⟩
      if r ∈ T ∧ prev ∉ T then v (insert prev (T.erase r)) else 0
  map_add' u w := by
    ext T
    dsimp only
    by_cases h0 : r.1 = 0
    · by_cases h1 : r ∈ T <;> simp [h0, h1]
    · by_cases h2 : r ∈ T ∧ (⟨r.1 - 1, by omega⟩ : Fin m) ∉ T <;> simp [h0, h2]
  map_smul' a u := by
    ext T
    dsimp only
    by_cases h0 : r.1 = 0
    · by_cases h1 : r ∈ T <;> simp [h0, h1]
    · by_cases h2 : r ∈ T ∧ (⟨r.1 - 1, by omega⟩ : Fin m) ∉ T <;> simp [h0, h2]

private def F_op_single {m : ℕ} (r : Fin m) :
    (Finset (Fin m) → ℝ) →ₗ[ℝ] (Finset (Fin m) → ℝ) where
  toFun v T :=
    if r.1 = 0 then
      if r ∉ T then v (insert r T) else 0
    else
      let prev : Fin m := ⟨r.1 - 1, by omega⟩
      if prev ∈ T ∧ r ∉ T then v (insert r (T.erase prev)) else 0
  map_add' u w := by
    ext T
    dsimp only
    by_cases h0 : r.1 = 0
    · by_cases h1 : r ∈ T <;> simp [h0, h1]
    · by_cases h2 : (⟨r.1 - 1, by omega⟩ : Fin m) ∈ T ∧ r ∉ T <;> simp [h0, h2]
  map_smul' a u := by
    ext T
    dsimp only
    by_cases h0 : r.1 = 0
    · by_cases h1 : r ∈ T <;> simp [h0, h1]
    · by_cases h2 : (⟨r.1 - 1, by omega⟩ : Fin m) ∈ T ∧ r ∉ T <;> simp [h0, h2]

private lemma erase_insert_erase_of_notMem {α : Type*} [DecidableEq α]
    {T : Finset α} {a b : α} (ha : a ∉ T) :
    (insert a (T.erase b)).erase a = T.erase b :=
  Finset.erase_insert fun h ↦ ha (Finset.mem_of_mem_erase h)

private lemma sum_E_op_single_mul {m : ℕ} (r : Fin m) (u w : Finset (Fin m) → ℝ) :
    ∑ T : Finset (Fin m), E_op_single r u T * w T =
      ∑ S : Finset (Fin m), u S * F_op_single r w S := by
  by_cases hr0 : r.1 = 0
  · simp only [E_op_single, F_op_single, LinearMap.coe_mk, AddHom.coe_mk, hr0, ↓reduceIte,
      ite_mul, zero_mul, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun T _ ↦ T.erase r) ?_ ?_ ?_ ?_
    · intro T _
      simp
    · intro T₁ hT₁ T₂ hT₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
      rw [← Finset.insert_erase hT₁, hEq, Finset.insert_erase hT₂]
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact ⟨insert r S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self r S⟩,
        Finset.erase_insert hS⟩
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [Finset.insert_erase hT]
  · let prev : Fin m := ⟨r.1 - 1, by omega⟩
    have hpr : prev ≠ r := fun h ↦ by
      have hv := congr_arg Fin.val h
      dsimp only [prev] at hv
      omega
    simp only [E_op_single, F_op_single, LinearMap.coe_mk, AddHom.coe_mk, hr0, ↓reduceIte,
      ite_mul, zero_mul, mul_ite, mul_zero]
    change (∑ T : Finset (Fin m),
        if r ∈ T ∧ prev ∉ T then u (insert prev (T.erase r)) * w T else 0) =
      ∑ S : Finset (Fin m),
        if prev ∈ S ∧ r ∉ S then u S * w (insert r (S.erase prev)) else 0
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun T _ ↦ insert prev (T.erase r)) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact ⟨Finset.mem_insert_self _ _, by simp [hpr.symm]⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
      have her : T₁.erase r = T₂.erase r := by
        rw [← erase_insert_erase_of_notMem hT₁.2, hEq, erase_insert_erase_of_notMem hT₂.2]
      rw [← Finset.insert_erase hT₁.1, her, Finset.insert_erase hT₂.1]
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨insert r (S.erase prev), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.mem_insert_self _ _, by simp [hpr]⟩
      · rw [erase_insert_erase_of_notMem hS.2, Finset.insert_erase hS.1]
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [erase_insert_erase_of_notMem hT.2, Finset.insert_erase hT.1]

private lemma E_op_single_eq_zero_of_subsetWeight {m k : ℕ} (r : Fin m)
    {v : Finset (Fin m) → ℝ} (hv : ∀ S, subsetWeight S ≠ k → v S = 0)
    {T : Finset (Fin m)} (hT : subsetWeight T ≠ k + 1) :
    E_op_single r v T = 0 := by
  dsimp only [E_op_single, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hr0 hmem hmem2
  · refine hv (T.erase r) fun hEq ↦ hT ?_
    have hins : subsetWeight (insert r (T.erase r)) = (r.1 + 1) + subsetWeight (T.erase r) :=
      Finset.sum_insert (Finset.notMem_erase r T)
    rw [Finset.insert_erase hmem, hr0] at hins
    omega
  · rfl
  · let prev : Fin m := ⟨r.1 - 1, by omega⟩
    refine hv (insert prev (T.erase r)) fun hEq ↦ hT ?_
    have h1 : subsetWeight T = (r.1 + 1) + subsetWeight (T.erase r) := by
      simpa only [subsetWeight, Finset.insert_erase hmem2.1] using
        Finset.sum_insert (f := fun x : Fin m ↦ x.1 + 1) (Finset.notMem_erase r T)
    have hnot : prev ∉ T.erase r := fun h ↦ hmem2.2 (Finset.mem_of_mem_erase h)
    have h2 : subsetWeight (insert prev (T.erase r)) = (prev.1 + 1) + subsetWeight (T.erase r) :=
      Finset.sum_insert hnot
    have hpv : prev.1 + 1 = r.1 := by
      dsimp only [prev]
      omega
    omega
  · rfl

private lemma comm_F_E_diag_zero {m : ℕ} {r : Fin m} (hr0 : r.1 = 0)
    (v : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    F_op_single r (E_op_single r v) S - E_op_single r (F_op_single r v) S =
      (1 - 2 * if r ∈ S then (1 : ℝ) else 0) * v S := by
  simp only [E_op_single, F_op_single, LinearMap.coe_mk, AddHom.coe_mk, hr0, ↓reduceIte]
  by_cases hrS : r ∈ S
  · simp [hrS, Finset.insert_erase hrS]
    ring
  · simp [hrS, Finset.erase_insert hrS]

private lemma comm_F_E_diag_pos {m : ℕ} {r : Fin m} (hr0 : r.1 ≠ 0)
    (v : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    F_op_single r (E_op_single r v) S - E_op_single r (F_op_single r v) S =
      ((if (⟨r.1 - 1, by omega⟩ : Fin m) ∈ S then (1 : ℝ) else 0) -
        (if r ∈ S then (1 : ℝ) else 0)) * v S := by
  let prev : Fin m := ⟨r.1 - 1, by omega⟩
  have hpr : prev ≠ r := fun h ↦ by have hv := congr_arg Fin.val h; dsimp only [prev] at hv; omega
  simp only [E_op_single, F_op_single, LinearMap.coe_mk, AddHom.coe_mk, hr0, ↓reduceIte]
  by_cases hpS : prev ∈ S <;> by_cases hrS : r ∈ S
  · simp [prev, hpS, hrS]
  · have hcond : r ∈ insert r (S.erase prev) ∧ prev ∉ insert r (S.erase prev) :=
      ⟨Finset.mem_insert_self _ _, by simp [hpr]⟩
    have hset : insert prev ((insert r (S.erase prev)).erase r) = S := by
      rw [erase_insert_erase_of_notMem hrS, Finset.insert_erase hpS]
    simp only [prev] at hcond hset hpS
    simp only [hpS, hrS, not_false_eq_true, not_true_eq_false, and_self, ↓reduceIte, hcond, hset]
    ring
  · have hcond : prev ∈ insert prev (S.erase r) ∧ r ∉ insert prev (S.erase r) :=
      ⟨Finset.mem_insert_self _ _, by simp [hpr.symm]⟩
    have hset : insert r ((insert prev (S.erase r)).erase prev) = S := by
      rw [erase_insert_erase_of_notMem hpS, Finset.insert_erase hrS]
    simp only [prev] at hcond hset hpS
    simp only [hpS, hrS, not_false_eq_true, not_true_eq_false, and_self, ↓reduceIte, hcond, hset]
    ring
  · simp [prev, hpS, hrS]

private lemma comm_F_E_offdiag {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (v : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    F_op_single i (E_op_single j v) S = E_op_single j (F_op_single i v) S := by
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · exact absurd (hi0.trans hj0.symm) hij_val
  all_goals
    simp only [E_op_single, F_op_single, LinearMap.coe_mk, AddHom.coe_mk, hi0, hj0, ↓reduceIte]
    split_ifs
    all_goals
      first
      | rfl
      | (congr 1; ext x;
          simp only [Finset.mem_insert, Finset.mem_erase] at *; grind [Fin.ext_iff])
      | (exfalso;
          simp only [Finset.mem_insert, Finset.mem_erase] at *; grind [Fin.ext_iff])

private noncomputable def cWeight {m : ℕ} (r : Fin m) : ℝ :=
  if r.1 = 0 then (m * (m + 1) : ℝ) / 2
  else (m * (m + 1) : ℝ) - (r.1 : ℝ) * (r.1 + 1)

private lemma cWeight_nonneg {m : ℕ} (r : Fin m) : 0 ≤ cWeight r := by
  dsimp only [cWeight]
  split_ifs with hr0
  · positivity
  · have hr1 : (r.1 : ℝ) ≤ m := Nat.cast_le.mpr (le_of_lt r.2)
    have hr2 : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg r.1
    nlinarith

private noncomputable def X_op (m : ℕ) :
    (Finset (Fin m) → ℝ) →ₗ[ℝ] (Finset (Fin m) → ℝ) :=
  ∑ r : Fin m, Real.sqrt (cWeight r) • E_op_single r

private noncomputable def XT_op (m : ℕ) :
    (Finset (Fin m) → ℝ) →ₗ[ℝ] (Finset (Fin m) → ℝ) :=
  ∑ r : Fin m, Real.sqrt (cWeight r) • F_op_single r

private lemma X_op_vec (m : ℕ) (v : Finset (Fin m) → ℝ) :
    X_op m v = ∑ r : Fin m, Real.sqrt (cWeight r) • E_op_single r v :=
  LinearMap.sum_apply Finset.univ (fun r ↦ Real.sqrt (cWeight r) • E_op_single r) v

private lemma XT_op_vec (m : ℕ) (v : Finset (Fin m) → ℝ) :
    XT_op m v = ∑ r : Fin m, Real.sqrt (cWeight r) • F_op_single r v :=
  LinearMap.sum_apply Finset.univ (fun r ↦ Real.sqrt (cWeight r) • F_op_single r) v

private lemma X_op_apply (m : ℕ) (v : Finset (Fin m) → ℝ) (T : Finset (Fin m)) :
    X_op m v T = ∑ r : Fin m, Real.sqrt (cWeight r) * E_op_single r v T := by
  rw [X_op_vec, Finset.sum_apply]; rfl

private lemma XT_op_apply (m : ℕ) (v : Finset (Fin m) → ℝ) (T : Finset (Fin m)) :
    XT_op m v T = ∑ r : Fin m, Real.sqrt (cWeight r) * F_op_single r v T := by
  rw [XT_op_vec, Finset.sum_apply]; rfl

private lemma sum_X_op_mul (m : ℕ) (u w : Finset (Fin m) → ℝ) :
    ∑ T : Finset (Fin m), X_op m u T * w T =
      ∑ S : Finset (Fin m), u S * XT_op m w S := by
  simp only [X_op_apply, XT_op_apply, Finset.sum_mul, Finset.mul_sum]
  trans ∑ r : Fin m, ∑ T : Finset (Fin m), Real.sqrt (cWeight r) * E_op_single r u T * w T
  · exact Finset.sum_comm
  symm
  trans ∑ r : Fin m, ∑ S : Finset (Fin m), u S * (Real.sqrt (cWeight r) * F_op_single r w S)
  · exact Finset.sum_comm
  symm
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  calc
    ∑ x : Finset (Fin m), Real.sqrt (cWeight r) * E_op_single r u x * w x
        = Real.sqrt (cWeight r) * ∑ x : Finset (Fin m), E_op_single r u x * w x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = Real.sqrt (cWeight r) * ∑ x : Finset (Fin m), u x * F_op_single r w x := by
          rw [sum_E_op_single_mul]
    _ = ∑ x : Finset (Fin m), u x * (Real.sqrt (cWeight r) * F_op_single r w x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma X_op_eq_zero_of_subsetWeight {m k : ℕ} {v : Finset (Fin m) → ℝ}
    (hv : ∀ S, subsetWeight S ≠ k → v S = 0)
    {T : Finset (Fin m)} (hT : subsetWeight T ≠ k + 1) :
    X_op m v T = 0 := by
  rw [X_op_apply]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [E_op_single_eq_zero_of_subsetWeight r hv hT, mul_zero]

private lemma comm_XT_X_apply (m : ℕ) (v : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    XT_op m (X_op m v) S - X_op m (XT_op m v) S =
      (((m * (m + 1) / 2 : ℕ) : ℝ) - 2 * (subsetWeight S : ℝ)) * v S := by
  have hcastM : ((m * (m + 1) / 2 : ℕ) : ℝ) = (m * (m + 1) : ℝ) / 2 := by
    have h2 : (2 : ℝ) * ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * (m + 1) := by
      exact_mod_cast two_mul_triNum m
    linarith
  have hYX :
      XT_op m (X_op m v) S =
        ∑ i : Fin m, ∑ j : Fin m,
          Real.sqrt (cWeight i) * (Real.sqrt (cWeight j) * F_op_single i (E_op_single j v) S) := by
    rw [XT_op_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [X_op_vec, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hXY :
      X_op m (XT_op m v) S =
        ∑ i : Fin m, ∑ j : Fin m,
          Real.sqrt (cWeight j) * (Real.sqrt (cWeight i) * E_op_single j (F_op_single i v) S) := by
    rw [X_op_apply]
    trans ∑ j : Fin m, ∑ i : Fin m,
        Real.sqrt (cWeight j) * (Real.sqrt (cWeight i) * E_op_single j (F_op_single i v) S)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [XT_op_vec, map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    · exact Finset.sum_comm
  have hdiag :
      XT_op m (X_op m v) S - X_op m (XT_op m v) S =
        ∑ r : Fin m,
          cWeight r * (F_op_single r (E_op_single r v) S - E_op_single r (F_op_single r v) S) := by
    rw [hYX, hXY, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (cWeight_nonneg i)]
      ring
    · intro j _ hji
      rw [comm_F_E_offdiag hji.symm v S]
      ring
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hdiag, hcastM]
  rcases m with _ | n
  · rw [Finset.eq_empty_of_isEmpty S]
    simp [subsetWeight]
  · let m := n + 1
    let d : ℕ → ℝ := fun k ↦ (m * (m + 1) : ℝ) - (k : ℝ) * (k + 1)
    let ind : Fin (n + 1) → ℝ := fun r ↦ if r ∈ S then 1 else 0
    rw [Fin.sum_univ_succ]
    have h0 :
        cWeight (0 : Fin (n + 1)) *
            (F_op_single 0 (E_op_single 0 v) S - E_op_single 0 (F_op_single 0 v) S) =
          ((m * (m + 1) : ℝ) / 2 - d 0 * ind 0) * v S := by
      rw [comm_F_E_diag_zero rfl v S]
      dsimp only [cWeight, d, ind, m]
      simp only [Fin.val_zero, ↓reduceIte]
      ring
    have hsucc : ∀ k : Fin n,
        cWeight k.succ *
            (F_op_single k.succ (E_op_single k.succ v) S -
              E_op_single k.succ (F_op_single k.succ v) S) =
          (d (k.1 + 1) * ind k.castSucc - d (k.1 + 1) * ind k.succ) * v S := by
      intro k
      have hk0 : k.succ.1 ≠ 0 := Nat.succ_ne_zero k.1
      rw [comm_F_E_diag_pos hk0 v S]
      have hprev : (⟨k.succ.1 - 1, by omega⟩ : Fin (n + 1)) = k.castSucc := by
        ext
        simp
      have hc : cWeight k.succ = d (k.1 + 1) := by
        dsimp only [cWeight, d, m]
        rw [ite_eq_right hk0, Fin.val_succ]
      rw [hprev, hc]
      dsimp only [ind]
      ring
    rw [h0, Finset.sum_congr rfl fun k _ ↦ hsucc k, ← Finset.sum_mul, ← add_mul]
    congr 1
    have hdm : d (n + 1) = 0 := by
      dsimp only [d, m]
      push_cast
      ring
    have htel :
        ((m * (m + 1) : ℝ) / 2 - d 0 * ind 0) +
            ∑ k : Fin n, (d (k.1 + 1) * ind k.castSucc - d (k.1 + 1) * ind k.succ) =
          (m * (m + 1) : ℝ) / 2 +
            ∑ r : Fin (n + 1), (d (r.1 + 1) - d r.1) * ind r := by
      have hs1 :
          ∑ r : Fin (n + 1), d (r.1 + 1) * ind r =
            (∑ k : Fin n, d (k.1 + 1) * ind k.castSucc) + 0 := by
        rw [Fin.sum_univ_castSucc]
        simp [hdm]
      have hs2 :
          ∑ r : Fin (n + 1), d r.1 * ind r =
            d 0 * ind 0 + ∑ k : Fin n, d (k.1 + 1) * ind k.succ := by
        rw [Fin.sum_univ_succ]
        simp
      have hdiff :
          ∑ r : Fin (n + 1), (d (r.1 + 1) - d r.1) * ind r =
            (∑ r : Fin (n + 1), d (r.1 + 1) * ind r) - ∑ r : Fin (n + 1), d r.1 * ind r := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ sub_mul _ _ _
      rw [hdiff, hs1, hs2, Finset.sum_sub_distrib]
      ring
    rw [htel]
    have hstep :
        ∀ r : Fin (n + 1), (d (r.1 + 1) - d r.1) * ind r = -2 * ((r.1 : ℝ) + 1) * ind r := by
      intro r
      dsimp only [d]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun r _ ↦ hstep r]
    have hw :
        ∑ r : Fin (n + 1), -2 * ((r.1 : ℝ) + 1) * ind r = -2 * (subsetWeight S : ℝ) := by
      calc
        ∑ r : Fin (n + 1), -2 * ((r.1 : ℝ) + 1) * ind r
            = -2 * ∑ r : Fin (n + 1), if r ∈ S then ((r.1 : ℝ) + 1) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp only [ind]
              split_ifs <;> ring
        _ = -2 * ∑ r ∈ S, ((r.1 : ℝ) + 1) := by
              rw [← Finset.sum_filter]
              congr 2
              ext r
              simp
        _ = -2 * (subsetWeight S : ℝ) := by
              simp [subsetWeight]
    rw [hw]
    dsimp only [m]
    push_cast
    ring

private lemma sum_sq_X_op_eq {m k : ℕ} {v : Finset (Fin m) → ℝ}
    (hv : ∀ S, subsetWeight S ≠ k → v S = 0) :
    ∑ T : Finset (Fin m), (X_op m v T) ^ 2 =
      ∑ T : Finset (Fin m), (XT_op m v T) ^ 2 +
        (((m * (m + 1) / 2 : ℕ) : ℝ) - 2 * k) * ∑ S : Finset (Fin m), (v S) ^ 2 := by
  have h1 :
      ∑ T : Finset (Fin m), (X_op m v T) ^ 2 =
        ∑ S : Finset (Fin m), v S * XT_op m (X_op m v) S := by
    simpa only [sq] using sum_X_op_mul m v (X_op m v)
  have h2 :
      ∑ T : Finset (Fin m), (XT_op m v T) ^ 2 =
        ∑ S : Finset (Fin m), v S * X_op m (XT_op m v) S := by
    have hadj := (sum_X_op_mul m (XT_op m v) v).symm
    simpa only [sq, mul_comm (X_op m (XT_op m v) _)] using hadj
  have hdiff :
      (∑ T : Finset (Fin m), (X_op m v T) ^ 2) - ∑ T : Finset (Fin m), (XT_op m v T) ^ 2 =
        (((m * (m + 1) / 2 : ℕ) : ℝ) - 2 * k) * ∑ S : Finset (Fin m), (v S) ^ 2 := by
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← mul_sub, comm_XT_X_apply]
    by_cases hSk : subsetWeight S = k
    · rw [hSk]
      ring
    · rw [hv S hSk]
      ring
  linarith

private def weightSubspace (m k : ℕ) : Submodule ℝ (Finset (Fin m) → ℝ) where
  carrier := {v | ∀ S, subsetWeight S ≠ k → v S = 0}
  add_mem' {u w} hu hw S hS := by simp [hu S hS, hw S hS]
  zero_mem' _ _ := rfl
  smul_mem' c {u} hu S hS := by simp [hu S hS]

private noncomputable def weightSubspaceEquiv (m k : ℕ) :
    weightSubspace m k ≃ₗ[ℝ] ({S : Finset (Fin m) // subsetWeight S = k} → ℝ) where
  toFun v S := v.1 S.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨fun S ↦ if h : subsetWeight S = k then f ⟨S, h⟩ else 0,
      fun S hS ↦ dite_eq_right hS⟩
  left_inv v := by
    ext S
    dsimp only
    by_cases h : subsetWeight S = k
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans (v.2 S h).symm
  right_inv f := by
    ext ⟨S, hS⟩
    exact dite_eq_left hS

private lemma finrank_weightSubspace (m k : ℕ) :
    Module.finrank ℝ (weightSubspace m k) = (distinctPartsPoly ℕ m).coeff k := by
  rw [(weightSubspaceEquiv m k).finrank_eq, Module.finrank_pi,
    coeff_distinctPartsPoly_nat_eq_card_subsetWeight]

private lemma coeff_distinctPartsPoly_nat_le_succ {m k : ℕ} (hk : 2 * k < m * (m + 1) / 2) :
    (distinctPartsPoly ℕ m).coeff k ≤ (distinctPartsPoly ℕ m).coeff (k + 1) := by
  let f : weightSubspace m k →ₗ[ℝ] weightSubspace m (k + 1) :=
    (X_op m).comp (weightSubspace m k).subtype |>.codRestrict (weightSubspace m (k + 1))
      fun v S hS ↦ X_op_eq_zero_of_subsetWeight v.2 hS
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hXv : ∀ T, X_op m v.1 T = 0 := fun T ↦ congr_fun (congr_arg Subtype.val hv) T
    have hsq := sum_sq_X_op_eq v.2
    have hX0 : ∑ T : Finset (Fin m), (X_op m v.1 T) ^ 2 = 0 :=
      Finset.sum_eq_zero fun T _ ↦ by rw [hXv T, sq, mul_zero]
    have hYnn : 0 ≤ ∑ T : Finset (Fin m), (XT_op m v.1 T) ^ 2 :=
      Finset.sum_nonneg fun T _ ↦ sq_nonneg _
    have hpos : (0 : ℝ) < ((m * (m + 1) / 2 : ℕ) : ℝ) - 2 * k := by
      have hkR : (2 : ℝ) * k < ((m * (m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hk
      linarith
    have hvnn : 0 ≤ ∑ S : Finset (Fin m), (v.1 S) ^ 2 :=
      Finset.sum_nonneg fun S _ ↦ sq_nonneg _
    have hvsum0 : ∑ S : Finset (Fin m), (v.1 S) ^ 2 = 0 := by nlinarith
    have hall0 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin m))), (v.1 S) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun S _ ↦ sq_nonneg (v.1 S)).mp hvsum0
    ext S
    exact sq_eq_zero_iff.mp (hall0 S (Finset.mem_univ S))
  rw [← finrank_weightSubspace m k, ← finrank_weightSubspace m (k + 1)]
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma isLefschetzAt_distinctPartsPoly_nat (m : ℕ) :
    IsLefschetzAt (m * (m + 1) / 2) (distinctPartsPoly ℕ m) := by
  let M := m * (m + 1) / 2
  have hpal := isPalindromicAt_distinctPartsPoly ℕ m
  rw [isLefschetzAt_iff_isModeOfFin_half]
  refine ⟨hpal, fun k ↦ Nat.zero_le _, IsModeOfFin.of_adjacent ?_ ?_⟩
  · intro i hi hik
    simp only [Fin.lt_def] at hik
    exact coeff_distinctPartsPoly_nat_le_succ (by omega)
  · intro j hj hmj
    simp only [Fin.le_iff_val_le_val] at hmj
    have hj1 : j.1 + 1 ≤ M := Nat.lt_succ_iff.mp hj
    have hj0 : j.1 ≤ M := le_of_lt (Nat.lt_of_succ_le hj1)
    rw [← hpal.coeff_sub hj1, ← hpal.coeff_sub hj0]
    have hsub : M - j.1 = M - (j.1 + 1) + 1 := by omega
    rw [hsub]
    exact coeff_distinctPartsPoly_nat_le_succ (by omega)

private lemma isLefschetzAt_map_natCast (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {d : ℕ} {p : ℕ[X]} (hp : IsLefschetzAt d p) :
    IsLefschetzAt d (p.map (Nat.castRingHom R)) := by
  rw [isLefschetzAt_iff_isModeOfFin_half]
  refine ⟨hp.isPalindromicAt.map (Nat.castRingHom R), fun k ↦ ?_, ?_⟩
  · rw [coeff_map]
    exact Nat.cast_nonneg _
  · have hm := hp.isModeOfFin_half
    refine isModeOfFin_iff.mpr ⟨fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
    · simpa only [coeff_map, eq_natCast] using Nat.mono_cast (hm.mono_left hij hjm)
    · simpa only [coeff_map, eq_natCast] using Nat.mono_cast (hm.anti_right hmi hij)

/-- **Dynkin–Hughes–Proctor Theorem**: over any ordered commutative semiring $R$, the
distinct-parts generating polynomial `distinctPartsPoly R m` is Lefschetz at degree
$m (m + 1) / 2$. -/
public theorem isLefschetzAt_distinctPartsPoly (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (m : ℕ) :
    IsLefschetzAt (m * (m + 1) / 2) (distinctPartsPoly R m) := by
  simpa only [map_distinctPartsPoly] using
    isLefschetzAt_map_natCast R (isLefschetzAt_distinctPartsPoly_nat m)

/-- Over any ordered commutative semiring $R$, the coefficient tuple of `distinctPartsPoly R m` on
`Fin (m * (m + 1) / 2 + 1)` is unimodal. -/
public theorem isUnimodalFin_distinctPartsPoly (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (m : ℕ) :
    IsUnimodalFin
      (fun i : Fin (m * (m + 1) / 2 + 1) ↦ (distinctPartsPoly R m).coeff i) :=
  (isLefschetzAt_distinctPartsPoly R m).isUnimodalFin

end DynkinProctor

section AntitoneProduct

private lemma isLefschetzAt_prod_one_add_X_pow_of_antitone_aux (m : ℕ) :
    ∀ (N : ℕ) {e : ℕ → ℕ},
      ∑ i ∈ Finset.Icc 1 m, e i = N →
      (∀ ⦃i j : ℕ⦄, i ∈ Finset.Icc 1 m → j ∈ Finset.Icc 1 m → i ≤ j → e j ≤ e i) →
      IsLefschetzAt (∑ i ∈ Finset.Icc 1 m, i * e i)
        (∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : ℤ[X]) ^ e i) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro e hN he
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have he0 : ∀ i ∈ Finset.Icc 1 m, e i = 0 := Finset.sum_eq_zero_iff.mp hN
      have hprod : ∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : ℤ[X]) ^ e i = 1 :=
        Finset.prod_eq_one fun i hi ↦ by rw [he0 i hi, pow_zero]
      have hdeg : ∑ i ∈ Finset.Icc 1 m, i * e i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [he0 i hi, mul_zero]
      rw [hprod, hdeg]
      exact IsLefschetzAt.one_zero
    · let Spos := (Finset.Icc 1 m).filter fun i ↦ 0 < e i
      have hne : Spos.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall0 : ∀ i ∈ Finset.Icc 1 m, e i = 0 := by
          intro i hi
          by_contra hpos
          have hmem : i ∈ Spos := Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hpos⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty i hmem
        have hsum0 : ∑ i ∈ Finset.Icc 1 m, e i = 0 := Finset.sum_eq_zero hall0
        omega
      let r := Spos.max' hne
      have hr_mem : r ∈ Spos := Finset.max'_mem Spos hne
      have hr_Icc : r ∈ Finset.Icc 1 m := (Finset.mem_filter.mp hr_mem).1
      have hr_pos : 0 < e r := (Finset.mem_filter.mp hr_mem).2
      have hr_le_m : r ≤ m := (Finset.mem_Icc.mp hr_Icc).2
      have he_pos_of_le : ∀ i ∈ Finset.Icc 1 r, 1 ≤ e i := by
        intro i hi
        have hi_Icc : i ∈ Finset.Icc 1 m :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hr_le_m⟩
        exact le_trans hr_pos (he hi_Icc hr_Icc (Finset.mem_Icc.mp hi).2)
      have he_zero_of_gt : ∀ i ∈ Finset.Icc 1 m, r < i → e i = 0 := by
        intro i hi hri
        by_contra hne0
        have hi_pos : i ∈ Spos := Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hne0⟩
        exact absurd (Finset.le_max' Spos i hi_pos) (not_le.mpr hri)
      let e' : ℕ → ℕ := fun i ↦ e i - 1
      have he' : ∀ ⦃i j : ℕ⦄, i ∈ Finset.Icc 1 m → j ∈ Finset.Icc 1 m → i ≤ j → e' j ≤ e' i :=
        fun _ _ hi hj hij ↦ Nat.sub_le_sub_right (he hi hj hij) 1
      have hsum_lt : ∑ i ∈ Finset.Icc 1 m, e' i < N := by
        rw [← hN]
        exact Finset.sum_lt_sum (fun i _ ↦ Nat.sub_le (e i) 1) ⟨r, hr_Icc, by dsimp [e']; omega⟩
      have hsub : Finset.Icc 1 r ⊆ Finset.Icc 1 m := fun i hi ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hr_le_m⟩
      have hprod_eq :
          ∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : ℤ[X]) ^ e i =
            (∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : ℤ[X]) ^ e' i) * distinctPartsPoly ℤ r := by
        have hDr :
            ∏ i ∈ Finset.Icc 1 m, (if i ≤ r then (1 + X ^ i : ℤ[X]) else 1) =
              distinctPartsPoly ℤ r := by
          rw [distinctPartsPoly_def]
          symm
          refine (Finset.prod_congr rfl fun i hi ↦ ?_).trans
            (Finset.prod_subset hsub fun i hi hnot ↦ ?_)
          · exact (ite_eq_left (Finset.mem_Icc.mp hi).2).symm
          · simp only [Finset.mem_Icc] at hi hnot
            exact ite_eq_right (by omega)
        rw [← hDr, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        by_cases hir : i ≤ r
        · have hi_r : i ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hir⟩
          have h1 : e' i + 1 = e i := Nat.sub_add_cancel (he_pos_of_le i hi_r)
          rw [ite_eq_left hir, ← pow_succ, h1]
        · have h0 : e i = 0 := he_zero_of_gt i hi (not_le.mp hir)
          simp [e', hir, h0]
      have hdeg_eq :
          ∑ i ∈ Finset.Icc 1 m, i * e i =
            (∑ i ∈ Finset.Icc 1 m, i * e' i) + r * (r + 1) / 2 := by
        have hsum_r :
            ∑ i ∈ Finset.Icc 1 m, (if i ≤ r then i else 0) = r * (r + 1) / 2 := by
          rw [← sum_Icc_one_id r]
          symm
          refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
            (Finset.sum_subset hsub fun i hi hnot ↦ ?_)
          · exact (ite_eq_left (Finset.mem_Icc.mp hi).2).symm
          · simp only [Finset.mem_Icc] at hi hnot
            exact ite_eq_right (by omega)
        rw [← hsum_r, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        by_cases hir : i ≤ r
        · have hi_r : i ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hir⟩
          have h1 : e' i + 1 = e i := Nat.sub_add_cancel (he_pos_of_le i hi_r)
          rw [ite_eq_left hir, ← mul_add_one, h1]
        · have h0 : e i = 0 := he_zero_of_gt i hi (not_le.mp hir)
          simp [e', hir, h0]
      rw [hprod_eq, hdeg_eq]
      exact (ih _ hsum_lt rfl he').mul (isLefschetzAt_distinctPartsPoly ℤ r)

private lemma isLefschetzAt_prod_one_add_X_pow_of_antitone_nat (m : ℕ) {e : ℕ → ℕ}
    (he : ∀ ⦃i j : ℕ⦄, i ∈ Finset.Icc 1 m → j ∈ Finset.Icc 1 m → i ≤ j → e j ≤ e i) :
    IsLefschetzAt (∑ i ∈ Finset.Icc 1 m, i * e i)
      (∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : ℕ[X]) ^ e i) := by
  let pNat : ℕ[X] := ∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : ℕ[X]) ^ e i
  let D : ℕ := ∑ i ∈ Finset.Icc 1 m, i * e i
  have hInt : IsLefschetzAt D (pNat.map (Nat.castRingHom ℤ)) := by
    have hmap : pNat.map (Nat.castRingHom ℤ) = ∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : ℤ[X]) ^ e i := by
      simp only [pNat, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_one, map_X]
    rw [hmap]
    exact isLefschetzAt_prod_one_add_X_pow_of_antitone_aux m _ rfl he
  rw [isLefschetzAt_iff_isModeOfFin_half]
  refine ⟨?_, fun k ↦ Nat.zero_le _, ?_⟩
  · rw [isPalindromicAt_iff_coeff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have hc0 : (pNat.map (Nat.castRingHom ℤ)).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hInt.isPalindromicAt.natDegree_le hk)
      rw [coeff_map, eq_natCast, Nat.cast_eq_zero] at hc0
      exact hc0
    · have hsym := hInt.isPalindromicAt.coeff_sub hk
      simpa only [coeff_map, eq_natCast, Nat.cast_inj] using hsym
  · have hm := hInt.isModeOfFin_half
    refine isModeOfFin_iff.mpr ⟨fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
    · have hle := hm.mono_left hij hjm
      simpa only [coeff_map, eq_natCast, Nat.cast_le] using hle
    · have hle := hm.anti_right hmi hij
      simpa only [coeff_map, eq_natCast, Nat.cast_le] using hle

/-- Over any ordered commutative semiring $R$, for every nonincreasing exponent sequence $e$ on
$\{1, \dots, m\}$, the product $\prod_{i = 1}^m (1 + X^i)^{e_i} \in R[X]$ is Lefschetz at degree
$\sum_{i = 1}^m i e_i$. -/
public theorem isLefschetzAt_prod_one_add_X_pow_of_antitone (R : Type*) [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] (m : ℕ) {e : ℕ → ℕ}
    (he : ∀ ⦃i j : ℕ⦄, i ∈ Finset.Icc 1 m → j ∈ Finset.Icc 1 m → i ≤ j → e j ≤ e i) :
    IsLefschetzAt (∑ i ∈ Finset.Icc 1 m, i * e i)
      (∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : R[X]) ^ e i) := by
  have hNat := isLefschetzAt_prod_one_add_X_pow_of_antitone_nat m he
  have hLift := isLefschetzAt_map_natCast R hNat
  have hmap :
      (∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : ℕ[X]) ^ e i).map (Nat.castRingHom R) =
        ∏ i ∈ Finset.Icc 1 m, (1 + X ^ i : R[X]) ^ e i := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      map_X]
  rwa [hmap] at hLift

end AntitoneProduct

section Examples

/-- Concrete example: `distinctPartsPoly ℤ 4` is Lefschetz at degree $10$. -/
public theorem isLefschetzAt_ten_distinctPartsPoly_four :
    IsLefschetzAt 10 (distinctPartsPoly ℤ 4) := by
  simpa using isLefschetzAt_distinctPartsPoly ℤ 4

/-- Counterexample showing that the nonincreasing exponent hypothesis in
`isLefschetzAt_prod_one_add_X_pow_of_antitone` cannot be dropped:
$(1 + X) (1 + X^3) \in \mathbb{Z}[X]$ is not Lefschetz at degree $4$. -/
public theorem not_isLefschetzAt_four_one_add_X_mul_one_add_X_cube :
    ¬ IsLefschetzAt 4 ((1 + X) * (1 + X ^ 3) : ℤ[X]) := by
  intro h
  have hle :=
    h.isModeOfFin_half.mono_left (i := ⟨1, by decide⟩) (j := ⟨2, by decide⟩) (by decide) le_rfl
  have hexp : ((1 + X) * (1 + X ^ 3) : ℤ[X]) = 1 + X + X ^ 3 + X ^ 4 := by ring
  change ((1 + X) * (1 + X ^ 3) : ℤ[X]).coeff 1 ≤ ((1 + X) * (1 + X ^ 3) : ℤ[X]).coeff 2 at hle
  rw [hexp] at hle
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow] at hle
  norm_num at hle

end Examples

end Polynomial
