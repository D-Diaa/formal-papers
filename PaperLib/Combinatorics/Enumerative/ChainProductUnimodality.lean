module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Unimodality, Symmetry, and Strict Middle Growth of Chain-Product Polynomials

This module develops the generating-polynomial theory of finite products of chain rank polynomials
`chainPoly R m = ∑ i ∈ Finset.range (m + 1), X ^ i` over semirings and commutative semirings.
A single multiplication by `chainPoly R m` replaces each coefficient by the sliding interval sum
`∑ r ∈ Finset.Icc (j - m) j, p.coeff r`, from which support bounds, positivity, palindromic
symmetry, and weak unimodality follow by induction on the list of chain lengths.

Ordering the chain lengths descendingly and peeling the largest chain at each inductive step
establishes Dhand's strict monotonicity criterion: if `M = ∑ i, b i`, `1 ≤ j`, `2 * j ≤ M`, and
`j + b i ≤ M` for every `i`, then `(∏ i, chainPoly ℕ (b i)).coeff (j - 1)` is strictly less than
`(∏ i, chainPoly ℕ (b i)).coeff j`. In the balanced even case `M = 2 * d` with `1 ≤ d` and
`∀ i, b i ≤ d`, this yields strict middle growth `coeff (d - 1) < coeff d`.

## Main declarations

- `Polynomial.chainPoly`, `Polynomial.chainPoly_def`, `Polynomial.coeff_chainPoly`,
  `Polynomial.chainPoly_zero`, `Polynomial.chainPoly_succ`, `Polynomial.map_chainPoly`,
  `Polynomial.natDegree_chainPoly`, `Polynomial.leadingCoeff_chainPoly`,
  `Polynomial.monic_chainPoly`, `Polynomial.coeff_mul_chainPoly`.
- `Polynomial.coeff_finset_prod_chainPoly_eq_zero_of_lt`,
  `Polynomial.coeff_finset_prod_chainPoly_pos`, `Polynomial.coeff_finset_prod_chainPoly_symm`,
  `Polynomial.coeff_finset_prod_chainPoly_mono`,
  `Polynomial.coeff_finset_prod_chainPoly_strictMono`.
- `Polynomial.coeff_prod_chainPoly_eq_zero_of_lt`, `Polynomial.coeff_prod_chainPoly_pos`,
  `Polynomial.coeff_prod_chainPoly_pos_iff`, `Polynomial.coeff_prod_chainPoly_zero`,
  `Polynomial.coeff_prod_chainPoly_sum`, `Polynomial.coeff_prod_chainPoly_symm`,
  `Polynomial.coeff_prod_chainPoly_mono_of_le`, `Polynomial.coeff_prod_chainPoly_mono`,
  `Polynomial.coeff_prod_chainPoly_strictMono`, `Polynomial.coeff_prod_chainPoly_middle_lt`.
- `Polynomial.coeff_prod_chainPoly_cast`, `Polynomial.leadingCoeff_prod_chainPoly`,
  `Polynomial.natDegree_prod_chainPoly`, and ordered-semiring transfers
  `Polynomial.coeff_prod_chainPoly_ring_*`.
- `Polynomial.chainPoly_product_witnesses`: concrete witnesses for `(chainPoly ℕ 2)^3` (`6 < 7`),
  the non-homogeneous product `[1, 2, 3]` (`5 < 6`), and sharpness of `b i ≤ d` via `[1, 3]`.
-/

public section

namespace Polynomial

/-! ### 1. Chain Polynomials and Sliding-Window Multiplication -/

section ChainPoly

/-- The chain rank polynomial $1 + X + \dots + X^m = \sum_{i = 0}^{m} X^i \in R[X]$ of a
chain of length $m$ (with $m + 1$ elements). -/
noncomputable def chainPoly (R : Type*) [Semiring R] (m : ℕ) : Polynomial R :=
  ∑ i ∈ Finset.range (m + 1), X ^ i

/-- Definitional equation for `Polynomial.chainPoly`. -/
theorem chainPoly_def (R : Type*) [Semiring R] (m : ℕ) :
    chainPoly R m = ∑ i ∈ Finset.range (m + 1), X ^ i := by rfl

/-- Coefficient extraction for `Polynomial.chainPoly`: `(chainPoly R m).coeff j` is `1` for
`j ≤ m` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_chainPoly (R : Type*) [Semiring R] (m j : ℕ) :
    (chainPoly R m).coeff j = if j ≤ m then 1 else 0 := by
  rw [chainPoly_def, ← lcoeff_apply, map_sum]
  simp_rw [lcoeff_apply, coeff_X_pow]
  by_cases hj : j ≤ m
  · have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij
    · intro h
      exact absurd hmem h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, Finset.sum_eq_zero]
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ him) hj

/-- Base case `m = 0`: `chainPoly R 0 = 1`. -/
@[simp, grind =]
theorem chainPoly_zero (R : Type*) [Semiring R] : chainPoly R 0 = 1 := by
  rw [chainPoly_def, Finset.range_one, Finset.sum_singleton, pow_zero]

/-- Successor recurrence `chainPoly R (m + 1) = chainPoly R m + X ^ (m + 1)`. -/
theorem chainPoly_succ (R : Type*) [Semiring R] (m : ℕ) :
    chainPoly R (m + 1) = chainPoly R m + X ^ (m + 1) := by
  rw [chainPoly_def, Finset.sum_range_succ, chainPoly_def]

/-- Ring-homomorphism compatibility for `Polynomial.chainPoly`. -/
@[simp, grind =]
theorem map_chainPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ) :
    (chainPoly R m).map f = chainPoly S m := by
  rw [chainPoly_def, Polynomial.map_sum, chainPoly_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Degree of `chainPoly R m` over any nontrivial semiring `R`. -/
@[simp]
theorem natDegree_chainPoly (R : Type*) [Semiring R] [Nontrivial R] (m : ℕ) :
    (chainPoly R m).natDegree = m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [chainPoly_def]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    exact (natDegree_X_pow_le i).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  · simp

/-- Leading coefficient of `chainPoly R m` is `1`. -/
@[simp]
theorem leadingCoeff_chainPoly (R : Type*) [Semiring R] (m : ℕ) :
    (chainPoly R m).leadingCoeff = 1 := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  · rw [leadingCoeff, natDegree_chainPoly, coeff_chainPoly,
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]

/-- Every `chainPoly R m` is monic. -/
theorem monic_chainPoly (R : Type*) [Semiring R] (m : ℕ) : (chainPoly R m).Monic :=
  leadingCoeff_chainPoly R m

/-- Sliding-window convolution identity: multiplying any polynomial `p` by `chainPoly R m`
sums the coefficients of `p` over `Finset.Icc (j - m) j`. -/
theorem coeff_mul_chainPoly (R : Type*) [Semiring R] (p : Polynomial R) (m j : ℕ) :
    (p * chainPoly R m).coeff j = ∑ r ∈ Finset.Icc (j - m) j, p.coeff r := by
  rw [coeff_mul]
  simp_rw [coeff_chainPoly]
  calc
    ∑ x ∈ Finset.antidiagonal j, p.coeff x.1 * (if x.2 ≤ m then (1 : R) else 0)
      = ∑ x ∈ Finset.antidiagonal j, if x.2 ≤ m then p.coeff x.1 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    _ = ∑ x ∈ (Finset.antidiagonal j).filter (fun x ↦ x.2 ≤ m), p.coeff x.1 := by
        rw [Finset.sum_filter]
    _ = ∑ r ∈ Finset.Icc (j - m) j, p.coeff r := by
        refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hanti, hle⟩
          have hsum := Finset.mem_antidiagonal.mp hanti
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro x₁ hx₁ x₂ hx₂ h
          have h₁ := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx₁).1
          have h₂ := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx₂).1
          ext <;> [exact h; omega]
        · intro r hr
          rcases Finset.mem_Icc.mp hr with ⟨hlo, hhi⟩
          refine ⟨(r, j - r), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
          · exact Finset.mem_antidiagonal.mpr (by omega)
          · dsimp only; omega
        · intro _ _; rfl

end ChainPoly

/-! ### 2. Private Inductive Core on Lists of Chain Lengths -/

section ListCore

private noncomputable def listChainProd (l : List ℕ) : Polynomial ℕ :=
  (l.map (chainPoly ℕ)).prod

private lemma listChainProd_nil : listChainProd [] = 1 := by
  simp [listChainProd]

private lemma listChainProd_cons (m : ℕ) (l : List ℕ) :
    listChainProd (m :: l) = listChainProd l * chainPoly ℕ m := by
  simp [listChainProd, mul_comm]

private lemma coeff_listChainProd_eq_zero_of_lt (l : List ℕ) :
    ∀ {j : ℕ}, l.sum < j → (listChainProd l).coeff j = 0 := by
  induction l with
  | nil =>
    intro j hj
    rw [listChainProd_nil]
    rw [List.sum_nil] at hj
    rw [coeff_one, ite_eq_right_iff]
    intro h
    omega
  | cons m rest ih =>
    intro j hj
    rw [listChainProd_cons, coeff_mul_chainPoly]
    rw [List.sum_cons] at hj
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr' := Finset.mem_Icc.mp hr
    exact ih (by omega)

private lemma coeff_listChainProd_pos (l : List ℕ) :
    ∀ {j : ℕ}, j ≤ l.sum → 0 < (listChainProd l).coeff j := by
  induction l with
  | nil =>
    intro j hj
    rw [List.sum_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [listChainProd_nil]
  | cons m rest ih =>
    intro j hj
    rw [listChainProd_cons, coeff_mul_chainPoly]
    rw [List.sum_cons] at hj
    have hmem : min j rest.sum ∈ Finset.Icc (j - m) j := by
      rw [Finset.mem_Icc]
      omega
    have hpos : 0 < (listChainProd rest).coeff (min j rest.sum) := ih (min_le_right _ _)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

private lemma coeff_mul_chainPoly_symm {p : Polynomial ℕ} {M m j : ℕ}
    (hzero : ∀ k, M < k → p.coeff k = 0) (hsymm : ∀ k ≤ M, p.coeff k = p.coeff (M - k))
    (hj : j ≤ M + m) :
    (p * chainPoly ℕ m).coeff j = (p * chainPoly ℕ m).coeff (M + m - j) := by
  rw [coeff_mul_chainPoly, coeff_mul_chainPoly]
  have htrunc : ∀ u, u ≤ M + m →
      ∑ r ∈ Finset.Icc (u - m) u, p.coeff r =
        ∑ r ∈ Finset.Icc (u - m) (min u M), p.coeff r := by
    intro u _
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun r hr₁ hr₂ ↦ ?_
    rw [Finset.mem_Icc] at hr₁ hr₂
    exact hzero r (by omega)
  rw [htrunc j hj, htrunc (M + m - j) (by omega)]
  refine Finset.sum_bij (fun r _ ↦ M - r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    omega
  · intro r₁ hr₁ r₂ hr₂ h
    rw [Finset.mem_Icc] at hr₁ hr₂
    omega
  · intro s hs
    rw [Finset.mem_Icc] at hs
    refine ⟨M - s, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    exact hsymm r (by omega)

private lemma coeff_listChainProd_symm (l : List ℕ) :
    ∀ {j : ℕ}, j ≤ l.sum → (listChainProd l).coeff j = (listChainProd l).coeff (l.sum - j) := by
  induction l with
  | nil =>
    intro j hj
    rw [List.sum_nil] at hj ⊢
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | cons m rest ih =>
    intro j hj
    rw [listChainProd_cons]
    rw [List.sum_cons] at hj ⊢
    rw [add_comm m rest.sum] at hj ⊢
    exact coeff_mul_chainPoly_symm (fun k hk ↦ coeff_listChainProd_eq_zero_of_lt rest hk)
      (fun k hk ↦ ih hk) hj

private lemma coeff_le_of_mono {p : Polynomial ℕ} {M : ℕ}
    (hmono : ∀ k, 1 ≤ k → 2 * k ≤ M → p.coeff (k - 1) ≤ p.coeff k)
    {u v : ℕ} (huv : u ≤ v) (hv : 2 * v ≤ M) : p.coeff u ≤ p.coeff v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      p.coeff u ≤ p.coeff (u + d) := ih (by omega) (by omega)
      _ ≤ p.coeff (u + d + 1) := by
        simpa using hmono (u + d + 1) (by omega) (by omega)

private lemma coeff_le_of_symm_mono {p : Polynomial ℕ} {M : ℕ}
    (hsymm : ∀ k ≤ M, p.coeff k = p.coeff (M - k))
    (hmono : ∀ k, 1 ≤ k → 2 * k ≤ M → p.coeff (k - 1) ≤ p.coeff k)
    {u v : ℕ} (huv : u ≤ v) (hsum : u + v ≤ M) : p.coeff u ≤ p.coeff v := by
  by_cases hv : 2 * v ≤ M
  · exact coeff_le_of_mono hmono huv hv
  · calc
      p.coeff u ≤ p.coeff (M - v) := coeff_le_of_mono hmono (by omega) (by omega)
      _ = p.coeff v := (hsymm v (by omega)).symm

private lemma sum_Icc_step_eq {f : ℕ → ℕ} {m j : ℕ} (hm : m < j) :
    ∑ r ∈ Finset.Icc (j - 1 - m) (j - 1), f r =
        f (j - m - 1) + ∑ r ∈ Finset.Icc (j - m) (j - 1), f r ∧
      ∑ r ∈ Finset.Icc (j - m) j, f r =
        f j + ∑ r ∈ Finset.Icc (j - m) (j - 1), f r := by
  have h1 : Finset.Icc (j - 1 - m) (j - 1) = insert (j - m - 1) (Finset.Icc (j - m) (j - 1)) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot1 : j - m - 1 ∉ Finset.Icc (j - m) (j - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have h2 : Finset.Icc (j - m) j = insert j (Finset.Icc (j - m) (j - 1)) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot2 : j ∉ Finset.Icc (j - m) (j - 1) := by
    simp only [Finset.mem_Icc]
    omega
  exact ⟨by rw [h1, Finset.sum_insert hnot1], by rw [h2, Finset.sum_insert hnot2]⟩

private lemma coeff_mul_chainPoly_mono {p : Polynomial ℕ} {M m j : ℕ}
    (hsymm : ∀ k ≤ M, p.coeff k = p.coeff (M - k))
    (hmono : ∀ k, 1 ≤ k → 2 * k ≤ M → p.coeff (k - 1) ≤ p.coeff k)
    (hj₁ : 1 ≤ j) (hj₂ : 2 * j ≤ M + m) :
    (p * chainPoly ℕ m).coeff (j - 1) ≤ (p * chainPoly ℕ m).coeff j := by
  rw [coeff_mul_chainPoly, coeff_mul_chainPoly]
  by_cases hm : j ≤ m
  · have hsub1 : j - 1 - m = 0 := by omega
    have hsub2 : j - m = 0 := by omega
    rw [hsub1, hsub2]
    have hsucc : Finset.Icc 0 j = insert j (Finset.Icc 0 (j - 1)) := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : j ∉ Finset.Icc 0 (j - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsucc, Finset.sum_insert hnot]
    exact Nat.le_add_left _ _
  · have hm' : m < j := Nat.lt_of_not_le hm
    obtain ⟨hleft, hright⟩ := sum_Icc_step_eq (f := p.coeff) hm'
    rw [hleft, hright]
    have hle := coeff_le_of_symm_mono hsymm hmono (u := j - m - 1) (v := j) (by omega) (by omega)
    exact Nat.add_le_add_right hle _

private lemma coeff_listChainProd_mono (l : List ℕ) :
    ∀ {j : ℕ}, 1 ≤ j → 2 * j ≤ l.sum →
      (listChainProd l).coeff (j - 1) ≤ (listChainProd l).coeff j := by
  induction l with
  | nil =>
    intro j hj₁ hj₂
    rw [List.sum_nil] at hj₂
    omega
  | cons m rest ih =>
    intro j hj₁ hj₂
    rw [listChainProd_cons]
    rw [List.sum_cons, add_comm m rest.sum] at hj₂
    exact coeff_mul_chainPoly_mono (fun k hk ↦ coeff_listChainProd_symm rest hk)
      (fun k hk₁ hk₂ ↦ ih hk₁ hk₂) hj₁ hj₂

private lemma coeff_listChainProd_strictMono_sorted :
    ∀ (l : List ℕ), l.Pairwise (· ≥ ·) →
      ∀ {j : ℕ}, 1 ≤ j → 2 * j ≤ l.sum → (∀ a ∈ l, j + a ≤ l.sum) →
        (listChainProd l).coeff (j - 1) < (listChainProd l).coeff j
  | [], _, j, hj₁, hj₂, _ => by
    rw [List.sum_nil] at hj₂
    omega
  | m :: rest, hpair, j, hj₁, hj₂, hmax => by
    obtain ⟨hm, hrest⟩ := List.pairwise_cons.mp hpair
    rw [listChainProd_cons, coeff_mul_chainPoly, coeff_mul_chainPoly]
    have hj_rest : j ≤ rest.sum := by
      have := hmax m List.mem_cons_self
      rw [List.sum_cons] at this
      omega
    rw [List.sum_cons] at hj₂
    by_cases hjm : j ≤ m
    · have hsub1 : j - 1 - m = 0 := by omega
      have hsub2 : j - m = 0 := by omega
      rw [hsub1, hsub2]
      have hsucc : Finset.Icc 0 j = insert j (Finset.Icc 0 (j - 1)) := by
        ext r
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : j ∉ Finset.Icc 0 (j - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsucc, Finset.sum_insert hnot]
      have hpos : 0 < (listChainProd rest).coeff j := coeff_listChainProd_pos rest hj_rest
      omega
    · have hm' : m < j := Nat.lt_of_not_le hjm
      obtain ⟨hleft, hright⟩ := sum_Icc_step_eq (f := (listChainProd rest).coeff) hm'
      rw [hleft, hright]
      let v' : ℕ := min j (rest.sum - j)
      have hv1 : 1 ≤ v' := by dsimp [v']; omega
      have hv2 : 2 * v' ≤ rest.sum := by dsimp [v']; omega
      have hvmax : ∀ a ∈ rest, v' + a ≤ rest.sum := by
        intro a ha
        have ham : a ≤ m := hm a ha
        dsimp [v']
        omega
      have hih : (listChainProd rest).coeff (v' - 1) < (listChainProd rest).coeff v' :=
        coeff_listChainProd_strictMono_sorted rest hrest hv1 hv2 hvmax
      have hleft_le : (listChainProd rest).coeff (j - m - 1) ≤
          (listChainProd rest).coeff (v' - 1) :=
        coeff_le_of_mono (fun k hk₁ hk₂ ↦ coeff_listChainProd_mono rest hk₁ hk₂)
          (by dsimp [v']; omega) (by dsimp [v']; omega)
      have hright_eq : (listChainProd rest).coeff v' = (listChainProd rest).coeff j := by
        by_cases hsplit : j ≤ rest.sum - j
        · have hv_eq : v' = j := min_eq_left hsplit
          rw [hv_eq]
        · have hv_eq : v' = rest.sum - j := min_eq_right (le_of_not_ge hsplit)
          rw [hv_eq]
          exact (coeff_listChainProd_symm rest hj_rest).symm
      have hlt : (listChainProd rest).coeff (j - m - 1) < (listChainProd rest).coeff j := by
        omega
      exact Nat.add_lt_add_right hlt _

private lemma coeff_listChainProd_strictMono (l : List ℕ) {j : ℕ} (hj₁ : 1 ≤ j)
    (hj₂ : 2 * j ≤ l.sum) (hmax : ∀ a ∈ l, j + a ≤ l.sum) :
    (listChainProd l).coeff (j - 1) < (listChainProd l).coeff j := by
  let l' := l.insertionSort (· ≥ ·)
  have hperm : List.Perm l' l := List.perm_insertionSort (· ≥ ·) l
  have hprod : listChainProd l' = listChainProd l := by
    simpa [listChainProd] using (hperm.map (chainPoly ℕ)).prod_eq
  have hsum : l'.sum = l.sum := hperm.sum_eq
  have hmax' : ∀ a ∈ l', j + a ≤ l'.sum := by
    intro a ha
    rw [hsum]
    exact hmax a (hperm.mem_iff.mp ha)
  rw [← hprod]
  exact coeff_listChainProd_strictMono_sorted l' (List.pairwise_insertionSort (· ≥ ·) l)
    hj₁ (hsum ▸ hj₂) hmax'

private lemma finset_prod_eq_listChainProd {ι : Type*} (s : Finset ι) (b : ι → ℕ) :
    ∃ l : List ℕ, (∏ i ∈ s, chainPoly ℕ (b i)) = listChainProd l ∧
      ∑ i ∈ s, b i = l.sum ∧ ∀ a ∈ l, ∃ i ∈ s, b i = a := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep (s.1.map b)
  refine ⟨l, ?_, ?_, fun a ha ↦ ?_⟩
  · rw [Finset.prod_eq_multiset_prod,
      show s.1.map (fun i ↦ chainPoly ℕ (b i)) = (s.1.map b).map (chainPoly ℕ) from
        (Multiset.map_map (chainPoly ℕ) b s.1).symm, ← hl]
    rfl
  · rw [Finset.sum_eq_multiset_sum, ← hl]
    rfl
  · have hmem : a ∈ s.1.map b := by
      rw [← hl]
      exact ha
    rcases Multiset.mem_map.mp hmem with ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

end ListCore

/-! ### 3. Finset and Fintype Product Unimodality, Symmetry, and Strict Growth -/

section ProductUnimodality

section FinsetProduct

variable {ι : Type*}

/-- Coefficients of `∏ i ∈ s, chainPoly ℕ (b i)` vanish above the total chain length
`∑ i ∈ s, b i`. -/
theorem coeff_finset_prod_chainPoly_eq_zero_of_lt (s : Finset ι) {b : ι → ℕ} {j : ℕ}
    (hj : ∑ i ∈ s, b i < j) :
    (∏ i ∈ s, chainPoly ℕ (b i)).coeff j = 0 := by
  obtain ⟨l, hprod, hsum, _⟩ := finset_prod_eq_listChainProd s b
  rw [hprod]
  exact coeff_listChainProd_eq_zero_of_lt l (hsum ▸ hj)

/-- Coefficients of `∏ i ∈ s, chainPoly ℕ (b i)` are strictly positive for `j ≤ ∑ i ∈ s, b i`.
-/
theorem coeff_finset_prod_chainPoly_pos (s : Finset ι) {b : ι → ℕ} {j : ℕ}
    (hj : j ≤ ∑ i ∈ s, b i) :
    0 < (∏ i ∈ s, chainPoly ℕ (b i)).coeff j := by
  obtain ⟨l, hprod, hsum, _⟩ := finset_prod_eq_listChainProd s b
  rw [hprod]
  exact coeff_listChainProd_pos l (hsum ▸ hj)

/-- Palindromic symmetry of `∏ i ∈ s, chainPoly ℕ (b i)` around `∑ i ∈ s, b i`. -/
theorem coeff_finset_prod_chainPoly_symm (s : Finset ι) {b : ι → ℕ} {j : ℕ}
    (hj : j ≤ ∑ i ∈ s, b i) :
    (∏ i ∈ s, chainPoly ℕ (b i)).coeff j =
      (∏ i ∈ s, chainPoly ℕ (b i)).coeff (∑ i ∈ s, b i - j) := by
  obtain ⟨l, hprod, hsum, _⟩ := finset_prod_eq_listChainProd s b
  rw [hprod, hsum]
  exact coeff_listChainProd_symm l (hsum ▸ hj)

/-- Weak unimodality up to half the total chain length for `Finset` products. -/
theorem coeff_finset_prod_chainPoly_mono (s : Finset ι) {b : ι → ℕ} {j : ℕ} (hj₁ : 1 ≤ j)
    (hj₂ : 2 * j ≤ ∑ i ∈ s, b i) :
    (∏ i ∈ s, chainPoly ℕ (b i)).coeff (j - 1) ≤ (∏ i ∈ s, chainPoly ℕ (b i)).coeff j := by
  obtain ⟨l, hprod, hsum, _⟩ := finset_prod_eq_listChainProd s b
  rw [hprod]
  exact coeff_listChainProd_mono l hj₁ (hsum ▸ hj₂)

/-- Dhand's strict monotonicity criterion for `Finset` products of chain polynomials: if
`1 ≤ j`, `2 * j ≤ M`, and `∀ i ∈ s, j + b i ≤ M` where `M = ∑ i ∈ s, b i`, then
`coeff (j - 1) < coeff j`. -/
theorem coeff_finset_prod_chainPoly_strictMono (s : Finset ι) {b : ι → ℕ} {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : 2 * j ≤ ∑ i ∈ s, b i) (hmax : ∀ i ∈ s, j + b i ≤ ∑ k ∈ s, b k) :
    (∏ i ∈ s, chainPoly ℕ (b i)).coeff (j - 1) < (∏ i ∈ s, chainPoly ℕ (b i)).coeff j := by
  obtain ⟨l, hprod, hsum, hmem⟩ := finset_prod_eq_listChainProd s b
  rw [hprod]
  refine coeff_listChainProd_strictMono l hj₁ (hsum ▸ hj₂) fun a ha ↦ ?_
  rcases hmem a ha with ⟨i, hi, rfl⟩
  rw [← hsum]
  exact hmax i hi

end FinsetProduct

section FintypeProduct

variable {ι : Type*} [Fintype ι]

/-- Coefficients of `∏ i, chainPoly ℕ (b i)` vanish whenever `∑ i, b i < j`. -/
theorem coeff_prod_chainPoly_eq_zero_of_lt {b : ι → ℕ} {j : ℕ} (hj : ∑ i, b i < j) :
    (∏ i, chainPoly ℕ (b i)).coeff j = 0 :=
  coeff_finset_prod_chainPoly_eq_zero_of_lt Finset.univ hj

/-- Coefficients of `∏ i, chainPoly ℕ (b i)` are strictly positive for `j ≤ ∑ i, b i`. -/
theorem coeff_prod_chainPoly_pos {b : ι → ℕ} {j : ℕ} (hj : j ≤ ∑ i, b i) :
    0 < (∏ i, chainPoly ℕ (b i)).coeff j :=
  coeff_finset_prod_chainPoly_pos Finset.univ hj

/-- Exact support characterization: `0 < (∏ i, chainPoly ℕ (b i)).coeff j ↔ j ≤ ∑ i, b i`. -/
theorem coeff_prod_chainPoly_pos_iff (b : ι → ℕ) (j : ℕ) :
    0 < (∏ i, chainPoly ℕ (b i)).coeff j ↔ j ≤ ∑ i, b i := by
  constructor
  · intro hpos
    by_contra hlt
    have hzero := coeff_prod_chainPoly_eq_zero_of_lt (b := b) (j := j) (Nat.lt_of_not_le hlt)
    omega
  · exact coeff_prod_chainPoly_pos

/-- Constant term of `∏ i, chainPoly ℕ (b i)` is `1`. -/
@[simp]
theorem coeff_prod_chainPoly_zero (b : ι → ℕ) :
    (∏ i, chainPoly ℕ (b i)).coeff 0 = 1 := by
  simp_rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_chainPoly,
    ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le _) h]

/-- Top coefficient `(∏ i, chainPoly ℕ (b i)).coeff (∑ i, b i)` is `1`. -/
@[simp]
theorem coeff_prod_chainPoly_sum (b : ι → ℕ) :
    (∏ i, chainPoly ℕ (b i)).coeff (∑ i, b i) = 1 := by
  have hsymm := coeff_finset_prod_chainPoly_symm (s := Finset.univ) (b := b) (j := ∑ i, b i) le_rfl
  simpa using hsymm

/-- Palindromic symmetry of `∏ i, chainPoly ℕ (b i)` around `∑ i, b i`. -/
theorem coeff_prod_chainPoly_symm {b : ι → ℕ} {j : ℕ} (hj : j ≤ ∑ i, b i) :
    (∏ i, chainPoly ℕ (b i)).coeff j = (∏ i, chainPoly ℕ (b i)).coeff (∑ i, b i - j) :=
  coeff_finset_prod_chainPoly_symm Finset.univ hj

/-- Weak unimodality: `(∏ i, chainPoly ℕ (b i)).coeff (j - 1) ≤ ...coeff j` when `1 ≤ j` and
`2 * j ≤ ∑ i, b i`. -/
theorem coeff_prod_chainPoly_mono {b : ι → ℕ} {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : 2 * j ≤ ∑ i, b i) :
    (∏ i, chainPoly ℕ (b i)).coeff (j - 1) ≤ (∏ i, chainPoly ℕ (b i)).coeff j :=
  coeff_finset_prod_chainPoly_mono Finset.univ hj₁ hj₂

/-- Monotonicity over arbitrary intervals `u ≤ v` with `2 * v ≤ ∑ i, b i`. -/
theorem coeff_prod_chainPoly_mono_of_le {b : ι → ℕ} {u v : ℕ} (huv : u ≤ v)
    (hv : 2 * v ≤ ∑ i, b i) :
    (∏ i, chainPoly ℕ (b i)).coeff u ≤ (∏ i, chainPoly ℕ (b i)).coeff v :=
  coeff_le_of_mono (fun _ hk₁ hk₂ ↦ coeff_prod_chainPoly_mono hk₁ hk₂) huv hv

/-- Dhand's strict monotonicity lemma for products of chain rank polynomials: if `1 ≤ j`,
`2 * j ≤ ∑ i, b i`, and `∀ i, j + b i ≤ ∑ k, b k`, then the coefficient at `j - 1` is strictly
smaller than the coefficient at `j`. -/
theorem coeff_prod_chainPoly_strictMono {b : ι → ℕ} {j : ℕ} (hj₁ : 1 ≤ j)
    (hj₂ : 2 * j ≤ ∑ i, b i) (hmax : ∀ i, j + b i ≤ ∑ k, b k) :
    (∏ i, chainPoly ℕ (b i)).coeff (j - 1) < (∏ i, chainPoly ℕ (b i)).coeff j :=
  coeff_finset_prod_chainPoly_strictMono Finset.univ hj₁ hj₂ fun i _ ↦ hmax i

/-- Balanced-middle strict growth: if `∑ i, b i = 2 * d`, `∀ i, b i ≤ d`, and `1 ≤ d`, then
`(∏ i, chainPoly ℕ (b i)).coeff (d - 1) < (∏ i, chainPoly ℕ (b i)).coeff d`. -/
theorem coeff_prod_chainPoly_middle_lt {b : ι → ℕ} {d : ℕ} (hsum : ∑ i, b i = 2 * d)
    (hle : ∀ i, b i ≤ d) (hd : 1 ≤ d) :
    (∏ i, chainPoly ℕ (b i)).coeff (d - 1) < (∏ i, chainPoly ℕ (b i)).coeff d := by
  refine coeff_prod_chainPoly_strictMono hd (by omega) fun i ↦ ?_
  have := hle i
  omega

end FintypeProduct

/-! ### 4. Arbitrary Commutative Semirings and Ordered Semiring Transfers -/

section RingTransfer

variable (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι]

/-- Cast identity relating chain-product coefficients over any commutative semiring `R` to
those over `ℕ`. -/
theorem coeff_prod_chainPoly_cast (b : ι → ℕ) (j : ℕ) :
    (∏ i, chainPoly R (b i)).coeff j = ((∏ i, chainPoly ℕ (b i)).coeff j : R) := by
  have hprod :
      ∏ i, chainPoly R (b i) = (∏ i, chainPoly ℕ (b i)).map (Nat.castRingHom R) := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (map_chainPoly (Nat.castRingHom R) (b i)).symm
  rw [hprod, coeff_map, Nat.coe_castRingHom]

/-- Leading coefficient of `∏ i, chainPoly R (b i)` is `1` over any commutative semiring `R`. -/
@[simp]
theorem leadingCoeff_prod_chainPoly (b : ι → ℕ) :
    (∏ i, chainPoly R (b i)).leadingCoeff = 1 :=
  monic_prod_of_monic _ _ (fun i _ ↦ monic_chainPoly R (b i))

/-- Degree of `∏ i, chainPoly R (b i)` equals `∑ i, b i` over any nontrivial commutative
semiring `R`. -/
@[simp]
theorem natDegree_prod_chainPoly [Nontrivial R] (b : ι → ℕ) :
    (∏ i, chainPoly R (b i)).natDegree = ∑ i, b i := by
  rw [natDegree_prod' _ _]
  · simp_rw [natDegree_chainPoly]
  · simp_rw [leadingCoeff_chainPoly, Finset.prod_const_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- Vanishing above `∑ i, b i` over any commutative semiring `R`. -/
theorem coeff_prod_chainPoly_ring_eq_zero_of_lt {b : ι → ℕ} {j : ℕ} (hj : ∑ i, b i < j) :
    (∏ i, chainPoly R (b i)).coeff j = 0 := by
  rw [coeff_prod_chainPoly_cast, coeff_prod_chainPoly_eq_zero_of_lt hj, Nat.cast_zero]

/-- Palindromic symmetry around `∑ i, b i` over any commutative semiring `R`. -/
theorem coeff_prod_chainPoly_ring_symm {b : ι → ℕ} {j : ℕ} (hj : j ≤ ∑ i, b i) :
    (∏ i, chainPoly R (b i)).coeff j =
      (∏ i, chainPoly R (b i)).coeff (∑ i, b i - j) := by
  rw [coeff_prod_chainPoly_cast R b j, coeff_prod_chainPoly_cast R b (∑ i, b i - j),
    coeff_prod_chainPoly_symm hj]

section Ordered

variable [PartialOrder R] [IsStrictOrderedRing R]

/-- Strict positivity of coefficients up to `∑ i, b i` over any strictly ordered commutative
semiring `R` (such as `ℤ`, `ℚ`, or `ℝ`). -/
theorem coeff_prod_chainPoly_ring_pos {b : ι → ℕ} {j : ℕ} (hj : j ≤ ∑ i, b i) :
    0 < (∏ i, chainPoly R (b i)).coeff j := by
  rw [coeff_prod_chainPoly_cast]
  exact Nat.cast_pos.mpr (coeff_prod_chainPoly_pos hj)

/-- Weak unimodality over any strictly ordered commutative semiring `R`. -/
theorem coeff_prod_chainPoly_ring_mono {b : ι → ℕ} {j : ℕ} (hj₁ : 1 ≤ j)
    (hj₂ : 2 * j ≤ ∑ i, b i) :
    (∏ i, chainPoly R (b i)).coeff (j - 1) ≤ (∏ i, chainPoly R (b i)).coeff j := by
  rw [coeff_prod_chainPoly_cast R b (j - 1), coeff_prod_chainPoly_cast R b j]
  exact Nat.mono_cast (α := R) (coeff_prod_chainPoly_mono hj₁ hj₂)

/-- Dhand's strict monotonicity criterion over any strictly ordered commutative semiring `R`. -/
theorem coeff_prod_chainPoly_ring_strictMono {b : ι → ℕ} {j : ℕ} (hj₁ : 1 ≤ j)
    (hj₂ : 2 * j ≤ ∑ i, b i) (hmax : ∀ i, j + b i ≤ ∑ k, b k) :
    (∏ i, chainPoly R (b i)).coeff (j - 1) < (∏ i, chainPoly R (b i)).coeff j := by
  rw [coeff_prod_chainPoly_cast R b (j - 1), coeff_prod_chainPoly_cast R b j]
  exact Nat.strictMono_cast (α := R) (coeff_prod_chainPoly_strictMono hj₁ hj₂ hmax)

/-- Balanced-middle strict growth over any strictly ordered commutative semiring `R`. -/
theorem coeff_prod_chainPoly_ring_middle_lt {b : ι → ℕ} {d : ℕ} (hsum : ∑ i, b i = 2 * d)
    (hle : ∀ i, b i ≤ d) (hd : 1 ≤ d) :
    (∏ i, chainPoly R (b i)).coeff (d - 1) < (∏ i, chainPoly R (b i)).coeff d := by
  rw [coeff_prod_chainPoly_cast R b (d - 1), coeff_prod_chainPoly_cast R b d]
  exact Nat.strictMono_cast (α := R) (coeff_prod_chainPoly_middle_lt hsum hle hd)

end Ordered

end RingTransfer

end ProductUnimodality

/-! ### 5. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Concrete witnesses for chain-product unimodality and sharpness of the bound `∀ i, b i ≤ d`:
1. `(chainPoly ℕ 2 * chainPoly ℕ 2 * chainPoly ℕ 2)` at `d = 3` has `[X^2] = 6 < 7 = [X^3]`.
2. The non-homogeneous product `∏ i : Fin 3, chainPoly ℕ (![1, 2, 3] i)` at `d = 3` has
   `[X^2] = 5 < 6 = [X^3]`.
3. For `![1, 3]` (`∑ = 4 = 2 * 2`, `3 > 2`), strict middle growth fails (`[X^1] = 2 = [X^2]`). -/
theorem chainPoly_product_witnesses :
    (chainPoly ℕ 2 * chainPoly ℕ 2 * chainPoly ℕ 2).coeff 2 = 6 ∧
      (chainPoly ℕ 2 * chainPoly ℕ 2 * chainPoly ℕ 2).coeff 3 = 7 ∧
      (∏ i : Fin 3, chainPoly ℕ (![1, 2, 3] i)).coeff 2 = 5 ∧
      (∏ i : Fin 3, chainPoly ℕ (![1, 2, 3] i)).coeff 3 = 6 ∧
      (∏ i : Fin 2, chainPoly ℕ (![1, 3] i)).coeff 1 = 2 ∧
      (∏ i : Fin 2, chainPoly ℕ (![1, 3] i)).coeff 2 = 2 := by
  have hc2 : (chainPoly ℕ 2 * chainPoly ℕ 2 * chainPoly ℕ 2).coeff 2 = 6 := by
    simp only [coeff_mul_chainPoly, coeff_chainPoly]
    decide
  have hc3 : (chainPoly ℕ 2 * chainPoly ℕ 2 * chainPoly ℕ 2).coeff 3 = 7 := by
    simp only [coeff_mul_chainPoly, coeff_chainPoly]
    decide
  have hnh2 : (∏ i : Fin 3, chainPoly ℕ (![1, 2, 3] i)).coeff 2 = 5 := by
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      coeff_mul_chainPoly, coeff_chainPoly]
    decide
  have hnh3 : (∏ i : Fin 3, chainPoly ℕ (![1, 2, 3] i)).coeff 3 = 6 := by
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      coeff_mul_chainPoly, coeff_chainPoly]
    decide
  have hsh1 : (∏ i : Fin 2, chainPoly ℕ (![1, 3] i)).coeff 1 = 2 := by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coeff_mul_chainPoly, coeff_chainPoly]
    decide
  have hsh2 : (∏ i : Fin 2, chainPoly ℕ (![1, 3] i)).coeff 2 = 2 := by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coeff_mul_chainPoly, coeff_chainPoly]
    decide
  exact ⟨hc2, hc3, hnh2, hnh3, hsh1, hsh2⟩

end Witnesses

end Polynomial
