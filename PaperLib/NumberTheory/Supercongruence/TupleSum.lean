module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Truncated Simplex Multi-Sums and Base-$n$ Convolution Factorization

This module develops finite multi-index simplex summation and Lucas-type base-$n$ convolution
factorization over commutative semirings and fields:

1. **Simplex index finsets and slice decomposition** (`Finset.natSimplexLe`,
   `Finset.natSimplexEq`, `Finset.natSimplexLe_eq_biUnion_natSimplexEq`,
   `Finset.sum_natSimplexLe_eq_sum_range_natSimplexEq`): models the integer $t$-simplex
   $\{x : \mathrm{Fin}\,t \to \mathbb{N} \mid \sum_i x_i \le m\}$ and its homogeneous slices
   $\{x : \mathrm{Fin}\,t \to \mathbb{N} \mid \sum_i x_i = m\}$, together with coordinate-peeling
   recursions and explicit nested-range triple ($t = 3$) and quadruple ($t = 4$) sum formulas
   (`Finset.sum_natSimplexLe_three`, `Finset.sum_natSimplexLe_four`).
2. **Recursive iterated simplex convolution** (`Finset.iteratedSimplexEqSum`,
   `Finset.sum_natSimplexEq_prod_eq_iteratedSimplexEqSum`): identifies homogeneous simplex product
   sums $\sum_{x_1 + \cdots + x_t = m} \prod_i f(x_i)$ with the $(t - 1)$-fold nested convolution
   sum.
3. **Truncated simplex collapse** (`Finset.sum_natSimplexLe_eq_pow`,
   `Finset.sum_natSimplexLe_sub_one_eq_pow`,
   `Finset.sum_natSimplexLe_sub_one_eq_pow_of_mod_eq_one`): when $t M \le m$ and $c(k) = 0$ for
   $M < k \le m$, the simplex sum $\sum_{\sum_i x_i \le m} \prod_i c(x_i)$ collapses to the pure
   power $(\sum_{k=0}^M c(k))^t$.
4. **Base-$n$ simplex convolution factorization and divisor-vanishing transfer**
   (`Finset.sum_natSimplexEq_mul_add_of_lt`, `Finset.sum_natSimplexEq_mul_add`,
   `Finset.sum_natSimplexEq_mul_add_eq_iteratedSimplexEqSum`,
   `Finset.sum_natSimplexEq_mul_add_of_div`, `Finset.sum_natSimplexLe_eq_zero_of_dvd`): under the
   carry-free vanishing window $c(r) = 0$ for $\lfloor (n - 1)/d \rfloor < r < n$ ($t \le d$) and
   base-$n$ Lucas multiplicativity $c(l n + r) = c(l n) c(r)$ ($0 \le r < n$), the homogeneous
   slice sum at $l n + k$ factors into the remainder slice sum at $k$ times the dilated quotient
   slice sum at $l$, transferring simplex vanishing from any divisor $m \mid n$ up to $n$.

## Main declarations

* `Finset.natSimplexLe`, `Finset.natSimplexEq`, `Finset.iteratedSimplexEqSum`
* `Finset.natSimplexLe_eq_biUnion_natSimplexEq`,
  `Finset.sum_natSimplexLe_eq_sum_range_natSimplexEq`,
  `Finset.sum_natSimplexEq_prod_eq_iteratedSimplexEqSum`
* `Finset.sum_natSimplexLe_three`, `Finset.sum_natSimplexLe_prod_three`,
  `Finset.sum_natSimplexLe_four`, `Finset.sum_natSimplexLe_prod_four`
* `Finset.sum_natSimplexLe_eq_pow`, `Finset.sum_natSimplexLe_sub_one_eq_pow`,
  `Finset.sum_natSimplexLe_sub_one_eq_pow_of_mod_eq_one`
* `Finset.sum_natSimplexEq_mul_add_of_lt`, `Finset.sum_natSimplexEq_mul_add`,
  `Finset.sum_natSimplexEq_mul_add_eq_iteratedSimplexEqSum`,
  `Finset.sum_natSimplexEq_mul_add_of_div`,
  `Finset.sum_natSimplexEq_mul_add_eq_iteratedSimplexEqSum_of_div`
* `Finset.sum_natSimplexLe_eq_zero_of_dvd_of_lt`, `Finset.sum_natSimplexLe_eq_zero_of_dvd`,
  `Finset.sum_natSimplexLe_eq_zero_of_dvd_of_div`
* `Finset.exists_rat_sum_natSimplexEq_mul_add_ne_zero`,
  `Finset.not_sum_natSimplexEq_mul_add_const_one`
-/

@[expose] public section

namespace Finset

/-! ### Integer Simplex Index Finsets and Slice Decompositions -/

/-- The finite integer $t$-simplex $\{x : \mathrm{Fin}\,t \to \mathbb{N} \mid \sum_i x_i \le m\}$
cut out inside the coordinate box $\{0, \dots, m\}^t$. -/
def natSimplexLe (t m : ℕ) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t ↦ Finset.range (m + 1)).filter fun x ↦ ∑ i, x i ≤ m

/-- Explicit unfolding of `Finset.natSimplexLe`. -/
theorem natSimplexLe_def (t m : ℕ) :
    natSimplexLe t m =
      (Fintype.piFinset fun _ : Fin t ↦ Finset.range (m + 1)).filter fun x ↦ ∑ i, x i ≤ m :=
  rfl

@[simp, grind =]
theorem mem_natSimplexLe {t m : ℕ} {x : Fin t → ℕ} :
    x ∈ natSimplexLe t m ↔ ∑ i, x i ≤ m := by
  simp only [natSimplexLe, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h i
  have hi : x i ≤ ∑ j, x j := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  omega

/-- The homogeneous integer simplex slice
$\{x : \mathrm{Fin}\,t \to \mathbb{N} \mid \sum_i x_i = m\}$ cut out inside $\{0, \dots, m\}^t$. -/
def natSimplexEq (t m : ℕ) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t ↦ Finset.range (m + 1)).filter fun x ↦ ∑ i, x i = m

/-- Explicit unfolding of `Finset.natSimplexEq`. -/
theorem natSimplexEq_def (t m : ℕ) :
    natSimplexEq t m =
      (Fintype.piFinset fun _ : Fin t ↦ Finset.range (m + 1)).filter fun x ↦ ∑ i, x i = m :=
  rfl

@[simp, grind =]
theorem mem_natSimplexEq {t m : ℕ} {x : Fin t → ℕ} :
    x ∈ natSimplexEq t m ↔ ∑ i, x i = m := by
  simp only [natSimplexEq, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h i
  have hi : x i ≤ ∑ j, x j := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  omega

/-- Distinct total-degree slices `natSimplexEq t r` are pairwise disjoint. -/
theorem pairwiseDisjoint_natSimplexEq (t : ℕ) {s : Set ℕ} :
    s.PairwiseDisjoint (natSimplexEq t) := by
  intro r₁ _ r₂ _ hne
  simp only [Function.onFun, Finset.disjoint_left, mem_natSimplexEq]
  intro x hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- The integer simplex `natSimplexLe t m` decomposes into the disjoint union of homogeneous slices
`natSimplexEq t r` over `r ∈ range (m + 1)`. -/
theorem natSimplexLe_eq_biUnion_natSimplexEq (t m : ℕ) :
    natSimplexLe t m = (Finset.range (m + 1)).biUnion (natSimplexEq t) := by
  ext x
  simp only [mem_natSimplexLe, mem_biUnion, mem_range, mem_natSimplexEq]
  exact ⟨fun h ↦ ⟨∑ i, x i, by omega, rfl⟩, fun ⟨_, ha, h⟩ ↦ by omega⟩

/-- Summing a function over `natSimplexLe t m` decomposes as the outer sum over `r ∈ range (m + 1)`
of its homogeneous slice sums over `natSimplexEq t r`. -/
theorem sum_natSimplexLe_eq_sum_range_natSimplexEq {M : Type*} [AddCommMonoid M] (t m : ℕ)
    (f : (Fin t → ℕ) → M) :
    ∑ x ∈ natSimplexLe t m, f x =
      ∑ r ∈ Finset.range (m + 1), ∑ x ∈ natSimplexEq t r, f x := by
  rw [natSimplexLe_eq_biUnion_natSimplexEq, sum_biUnion (pairwiseDisjoint_natSimplexEq t)]

/-- For $n \ge 1$, summing over `natSimplexLe t (n - 1)` decomposes over `r ∈ range n` into sums
over `natSimplexEq t r`. -/
theorem sum_natSimplexLe_sub_one_eq_sum_range_natSimplexEq {M : Type*} [AddCommMonoid M] (t : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (f : (Fin t → ℕ) → M) :
    ∑ x ∈ natSimplexLe t (n - 1), f x =
      ∑ r ∈ Finset.range n, ∑ x ∈ natSimplexEq t r, f x := by
  rw [sum_natSimplexLe_eq_sum_range_natSimplexEq, Nat.sub_add_cancel hn]

/-! ### Coordinate Peeling, Iterated Simplex Convolution, and Explicit Nested Sums -/

/-- Peeling off the initial coordinate `x 0` decomposes a sum over `natSimplexEq (t + 1) m` into
`s ∈ range (m + 1)` followed by `y ∈ natSimplexEq t (m - s)` via `Fin.cons s y`. -/
theorem sum_natSimplexEq_succ {M : Type*} [AddCommMonoid M] (t m : ℕ)
    (F : (Fin (t + 1) → ℕ) → M) :
    ∑ x ∈ natSimplexEq (t + 1) m, F x =
      ∑ s ∈ Finset.range (m + 1), ∑ y ∈ natSimplexEq t (m - s), F (Fin.cons s y) := by
  rw [← sum_sigma (Finset.range (m + 1)) (fun s ↦ natSimplexEq t (m - s))
    (fun p ↦ F (Fin.cons p.1 p.2))]
  refine sum_bij' (fun x _ ↦ ⟨x 0, Fin.tail x⟩) (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_natSimplexEq, Fin.sum_univ_succ] at hx
    simp only [mem_sigma, mem_range, mem_natSimplexEq, Fin.tail]
    omega
  · rintro ⟨s, y⟩ hp
    simp only [mem_sigma, mem_range, mem_natSimplexEq] at hp
    rw [mem_natSimplexEq, Fin.sum_cons]
    dsimp only
    omega
  · intro x _
    exact Fin.cons_self_tail x
  · rintro ⟨s, y⟩ _
    ext <;> simp
  · intro x _
    rw [Fin.cons_self_tail]

/-- Peeling off the initial coordinate `x 0` decomposes a sum over `natSimplexLe (t + 1) m` into
`s ∈ range (m + 1)` followed by `y ∈ natSimplexLe t (m - s)` via `Fin.cons s y`. -/
theorem sum_natSimplexLe_succ {M : Type*} [AddCommMonoid M] (t m : ℕ)
    (F : (Fin (t + 1) → ℕ) → M) :
    ∑ x ∈ natSimplexLe (t + 1) m, F x =
      ∑ s ∈ Finset.range (m + 1), ∑ y ∈ natSimplexLe t (m - s), F (Fin.cons s y) := by
  rw [← sum_sigma (Finset.range (m + 1)) (fun s ↦ natSimplexLe t (m - s))
    (fun p ↦ F (Fin.cons p.1 p.2))]
  refine sum_bij' (fun x _ ↦ ⟨x 0, Fin.tail x⟩) (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_natSimplexLe, Fin.sum_univ_succ] at hx
    simp only [mem_sigma, mem_range, mem_natSimplexLe, Fin.tail]
    omega
  · rintro ⟨s, y⟩ hp
    simp only [mem_sigma, mem_range, mem_natSimplexLe] at hp
    rw [mem_natSimplexLe, Fin.sum_cons]
    dsimp only
    omega
  · intro x _
    exact Fin.cons_self_tail x
  · rintro ⟨s, y⟩ _
    ext <;> simp
  · intro x _
    rw [Fin.cons_self_tail]

private lemma sum_natSimplexLe_one {M : Type*} [AddCommMonoid M] (m : ℕ)
    (F : (Fin 1 → ℕ) → M) :
    ∑ x ∈ natSimplexLe 1 m, F x = ∑ k ∈ Finset.range (m + 1), F (fun _ ↦ k) := by
  refine sum_bij' (fun x _ ↦ x 0) (fun k _ _ ↦ k) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_natSimplexLe, Fin.sum_univ_one] at hx
    rw [mem_range]
    omega
  · intro k hk
    rw [mem_range] at hk
    rw [mem_natSimplexLe, Fin.sum_univ_one]
    omega
  · intro x _
    ext i
    rw [Subsingleton.elim i 0]
  · intro k _
    rfl
  · intro x _
    congr 1
    ext i
    rw [Subsingleton.elim i 0]

/-- Recursive $(t - 1)$-fold nested simplex convolution sum matching
$\sum_{s_1=0}^m f(s_1) \sum_{s_2=0}^{m - s_1} f(s_2) \cdots
\sum_{s_{t-1}=0}^{m - s_1 - \cdots - s_{t-2}} f(s_{t-1}) f(m - s_1 - \cdots - s_{t-1})$ for
$t \ge 2$, with base values $f(m)$ at $t = 1$ and $\delta_{m, 0}$ at $t = 0$. -/
def iteratedSimplexEqSum {R : Type*} [CommSemiring R] : ℕ → ℕ → (ℕ → R) → R
  | 0, m, _ => if m = 0 then 1 else 0
  | 1, m, f => f m
  | t + 2, m, f => ∑ s ∈ Finset.range (m + 1), f s * iteratedSimplexEqSum (t + 1) (m - s) f

/-- Case-split unfolding of `Finset.iteratedSimplexEqSum`. -/
theorem iteratedSimplexEqSum_def {R : Type*} [CommSemiring R] (t m : ℕ) (f : ℕ → R) :
    iteratedSimplexEqSum t m f =
      match t with
      | 0 => if m = 0 then 1 else 0
      | 1 => f m
      | t + 2 => ∑ s ∈ Finset.range (m + 1), f s * iteratedSimplexEqSum (t + 1) (m - s) f := by
  cases t with
  | zero => rfl
  | succ t =>
    cases t <;> rfl

@[simp, grind =]
theorem iteratedSimplexEqSum_zero {R : Type*} [CommSemiring R] (m : ℕ) (f : ℕ → R) :
    iteratedSimplexEqSum 0 m f = if m = 0 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem iteratedSimplexEqSum_one {R : Type*} [CommSemiring R] (m : ℕ) (f : ℕ → R) :
    iteratedSimplexEqSum 1 m f = f m :=
  rfl

@[simp, grind =]
theorem iteratedSimplexEqSum_add_two {R : Type*} [CommSemiring R] (t m : ℕ) (f : ℕ → R) :
    iteratedSimplexEqSum (t + 2) m f =
      ∑ s ∈ Finset.range (m + 1), f s * iteratedSimplexEqSum (t + 1) (m - s) f :=
  rfl

/-- Explicit $3$-fold nested formula for `iteratedSimplexEqSum 3 m f`. -/
theorem iteratedSimplexEqSum_three {R : Type*} [CommSemiring R] (m : ℕ) (f : ℕ → R) :
    iteratedSimplexEqSum 3 m f =
      ∑ s₁ ∈ Finset.range (m + 1),
        f s₁ * ∑ s₂ ∈ Finset.range (m - s₁ + 1), f s₂ * f (m - s₁ - s₂) :=
  rfl

/-- Explicit $4$-fold nested formula for `iteratedSimplexEqSum 4 m f`. -/
theorem iteratedSimplexEqSum_four {R : Type*} [CommSemiring R] (m : ℕ) (f : ℕ → R) :
    iteratedSimplexEqSum 4 m f =
      ∑ s₁ ∈ Finset.range (m + 1),
        f s₁ * ∑ s₂ ∈ Finset.range (m - s₁ + 1),
          f s₂ * ∑ s₃ ∈ Finset.range (m - s₁ - s₂ + 1), f s₃ * f (m - s₁ - s₂ - s₃) :=
  rfl

/-- The homogeneous simplex product sum $\sum_{x \in \mathrm{natSimplexEq}\,t\,m} \prod_i f(x_i)$
coincides with the recursive nested convolution `iteratedSimplexEqSum t m f` for all $t, m$. -/
theorem sum_natSimplexEq_prod_eq_iteratedSimplexEqSum {R : Type*} [CommSemiring R] (t m : ℕ)
    (f : ℕ → R) :
    ∑ x ∈ natSimplexEq t m, (∏ i, f (x i)) = iteratedSimplexEqSum t m f := by
  induction t generalizing m with
  | zero =>
    rcases eq_or_ne m 0 with rfl | hm
    · have huniv : natSimplexEq 0 0 = {Fin.elim0} := by
        ext x
        simp [Subsingleton.elim x Fin.elim0]
      simp [huniv]
    · have hempty : natSimplexEq 0 m = ∅ := by
        ext x
        simp only [mem_natSimplexEq, univ_eq_empty, sum_empty, notMem_empty, iff_false]
        exact hm.symm
      simp [hempty, hm]
  | succ t ih =>
    rcases t with _ | t
    · have hone : natSimplexEq 1 m = {fun _ ↦ m} := by
        ext x
        simp only [mem_natSimplexEq, Fin.sum_univ_one, mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, h], fun h ↦ congrFun h 0⟩
      rw [hone, sum_singleton, Fin.prod_univ_one, iteratedSimplexEqSum_one]
    · rw [iteratedSimplexEqSum_add_two, sum_natSimplexEq_succ]
      refine sum_congr rfl fun s _ ↦ ?_
      have hcons : ∀ y : Fin (t + 1) → ℕ,
          (∏ i, f ((Fin.cons s y : Fin (t + 2) → ℕ) i)) = f s * ∏ j, f (y j) := fun y ↦ by
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
      simp_rw [hcons]
      rw [← mul_sum, ih (m - s)]

/-- Explicit nested triple-range expansion of $\sum_{i + j + k \le m} c(i)\,c(j)\,c(k)$ over
`natSimplexLe 3 m`. -/
theorem sum_natSimplexLe_three {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) :
    ∑ x ∈ natSimplexLe 3 m, c (x 0) * c (x 1) * c (x 2) =
      ∑ i ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (m + 1 - i),
          ∑ k ∈ Finset.range (m + 1 - i - j), c i * c j * c k := by
  rw [sum_natSimplexLe_succ]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [sum_natSimplexLe_succ, show m - i + 1 = m + 1 - i by omega]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [sum_natSimplexLe_one, show m - i - j + 1 = m + 1 - i - j by omega]
  rfl

/-- Equivalence between the indexed product $\prod_{r : \mathrm{Fin}\,3} c(x_r)$ on
`natSimplexLe 3 m` and the explicit triple-range sum. -/
theorem sum_natSimplexLe_prod_three {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) :
    ∑ x ∈ natSimplexLe 3 m, (∏ r : Fin 3, c (x r)) =
      ∑ i ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (m + 1 - i),
          ∑ k ∈ Finset.range (m + 1 - i - j), c i * c j * c k := by
  have hprod : ∀ x : Fin 3 → ℕ, (∏ r : Fin 3, c (x r)) = c (x 0) * c (x 1) * c (x 2) := by
    intro x
    rw [Fin.prod_univ_three]
  simp_rw [hprod]
  exact sum_natSimplexLe_three m c

/-- Explicit nested quadruple-range expansion of
$\sum_{j_1 + j_2 + j_3 + j_4 \le m} c(j_1)\,c(j_2)\,c(j_3)\,c(j_4)$ over `natSimplexLe 4 m`. -/
theorem sum_natSimplexLe_four {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) :
    ∑ x ∈ natSimplexLe 4 m, c (x 0) * c (x 1) * c (x 2) * c (x 3) =
      ∑ j₁ ∈ Finset.range (m + 1),
        ∑ j₂ ∈ Finset.range (m + 1 - j₁),
          ∑ j₃ ∈ Finset.range (m + 1 - j₁ - j₂),
            ∑ j₄ ∈ Finset.range (m + 1 - j₁ - j₂ - j₃), c j₁ * c j₂ * c j₃ * c j₄ := by
  rw [sum_natSimplexLe_succ]
  refine sum_congr rfl fun j₁ hj₁ ↦ ?_
  rw [mem_range] at hj₁
  rw [sum_natSimplexLe_succ, show m - j₁ + 1 = m + 1 - j₁ by omega]
  refine sum_congr rfl fun j₂ hj₂ ↦ ?_
  rw [mem_range] at hj₂
  rw [sum_natSimplexLe_succ, show m - j₁ - j₂ + 1 = m + 1 - j₁ - j₂ by omega]
  refine sum_congr rfl fun j₃ hj₃ ↦ ?_
  rw [mem_range] at hj₃
  rw [sum_natSimplexLe_one, show m - j₁ - j₂ - j₃ + 1 = m + 1 - j₁ - j₂ - j₃ by omega]
  rfl

/-- Equivalence between the indexed product $\prod_{r : \mathrm{Fin}\,4} c(x_r)$ on
`natSimplexLe 4 m` and the explicit quadruple-range sum. -/
theorem sum_natSimplexLe_prod_four {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) :
    ∑ x ∈ natSimplexLe 4 m, (∏ r : Fin 4, c (x r)) =
      ∑ j₁ ∈ Finset.range (m + 1),
        ∑ j₂ ∈ Finset.range (m + 1 - j₁),
          ∑ j₃ ∈ Finset.range (m + 1 - j₁ - j₂),
            ∑ j₄ ∈ Finset.range (m + 1 - j₁ - j₂ - j₃), c j₁ * c j₂ * c j₃ * c j₄ := by
  have hprod :
      ∀ x : Fin 4 → ℕ, (∏ r : Fin 4, c (x r)) = c (x 0) * c (x 1) * c (x 2) * c (x 3) := by
    intro x
    rw [Fin.prod_univ_four]
  simp_rw [hprod]
  exact sum_natSimplexLe_four m c

/-! ### Truncated Simplex Collapse -/

/-- If $t M \le m$ and $c(k) = 0$ for all $M < k \le m$, then the simplex multi-sum
$\sum_{x \in \mathrm{natSimplexLe}\,t\,m} \prod_i c(x_i)$ collapses to the $t$-th power
$(\sum_{k=0}^M c(k))^t$. -/
theorem sum_natSimplexLe_eq_pow {R : Type*} [CommSemiring R] {t M m : ℕ} (hm : t * M ≤ m)
    (c : ℕ → R) (hc : ∀ k, M < k → k ≤ m → c k = 0) :
    ∑ x ∈ natSimplexLe t m, (∏ i, c (x i)) = (∑ k ∈ Finset.range (M + 1), c k) ^ t := by
  let B : Finset (Fin t → ℕ) := Fintype.piFinset fun _ : Fin t ↦ Finset.range (M + 1)
  have hsub : B ⊆ natSimplexLe t m := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx
    rw [mem_natSimplexLe]
    have hle : ∑ i : Fin t, x i ≤ t * M := by
      calc
        ∑ i : Fin t, x i ≤ ∑ _ : Fin t, M := by
          refine sum_le_sum fun i _ ↦ ?_
          have hi := mem_range.mp (hx i)
          omega
        _ = t * M := by simp
    exact hle.trans hm
  have hzero : ∀ x ∈ natSimplexLe t m, x ∉ B → (∏ i, c (x i)) = 0 := by
    intro x hx hnotB
    rw [mem_natSimplexLe] at hx
    simp only [B, Fintype.mem_piFinset, mem_range, not_forall, not_lt] at hnotB
    obtain ⟨i, hi⟩ := hnotB
    have hxi_le : x i ≤ m :=
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hx
    exact prod_eq_zero (mem_univ i) (hc (x i) hi hxi_le)
  rw [← sum_subset hsub hzero]
  rw [← prod_univ_sum (fun _ : Fin t ↦ Finset.range (M + 1)) (fun _ k ↦ c k)]
  simp

/-- Truncated simplex collapse on $\{x \mid \sum_i x_i \le n - 1\}$: for $t \le d$ and $n \ge 1$
(in particular whenever $(n - 1) \bmod d = 0$), if $c(k) = 0$ for
$\lfloor (n - 1)/d \rfloor < k < n$, then
$\sum_{\sum_i x_i \le n - 1} \prod_i c(x_i) = (\sum_{k=0}^{\lfloor (n - 1)/d \rfloor} c(k))^t$. -/
theorem sum_natSimplexLe_sub_one_eq_pow {R : Type*} [CommSemiring R] {t d n : ℕ} (htd : t ≤ d)
    (hn : 1 ≤ n) (c : ℕ → R) (hc : ∀ k, (n - 1) / d < k → k < n → c k = 0) :
    ∑ x ∈ natSimplexLe t (n - 1), (∏ i, c (x i)) =
      (∑ k ∈ Finset.range ((n - 1) / d + 1), c k) ^ t := by
  have hm : t * ((n - 1) / d) ≤ n - 1 :=
    (Nat.mul_le_mul_right _ htd).trans (Nat.mul_div_le (n - 1) d)
  refine sum_natSimplexLe_eq_pow hm c fun k hk hle ↦ hc k hk ?_
  omega

/-- Specialization of `sum_natSimplexLe_sub_one_eq_pow` when $n \bmod d = 1$ (which automatically
implies $n \ge 1$ and $d \ge 2$). -/
theorem sum_natSimplexLe_sub_one_eq_pow_of_mod_eq_one {R : Type*} [CommSemiring R] {t d n : ℕ}
    (htd : t ≤ d) (hmod : n % d = 1) (c : ℕ → R)
    (hc : ∀ k, (n - 1) / d < k → k < n → c k = 0) :
    ∑ x ∈ natSimplexLe t (n - 1), (∏ i, c (x i)) =
      (∑ k ∈ Finset.range ((n - 1) / d + 1), c k) ^ t := by
  have hn : 1 ≤ n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hmod
    · omega
  exact sum_natSimplexLe_sub_one_eq_pow htd hn c hc

/-! ### Lucas-Type Base-$n$ Simplex Convolution Factorization -/

/-- General carry-free base-$n$ simplex convolution factorization: if $t M < n$, $c(r) = 0$ for
$M < r < n$, and $c(l n + r) = c(l n) c(r)$ for all $l \in \mathbb{N}$ and $r < n$, then for every
$l \in \mathbb{N}$ and $k < n$, the homogeneous slice sum at $l n + k$ factors into the slice sum
at $k$ times the dilated slice sum at $l$. -/
theorem sum_natSimplexEq_mul_add_of_lt {R : Type*} [CommSemiring R] {t M n : ℕ} (hM : t * M < n)
    (c : ℕ → R) (hc_zero : ∀ r, M < r → r < n → c r = 0)
    (hc_mul : ∀ l r, r < n → c (l * n + r) = c (l * n) * c r) (l : ℕ) {k : ℕ} (hk : k < n) :
    ∑ x ∈ natSimplexEq t (l * n + k), (∏ i, c (x i)) =
      (∑ x ∈ natSimplexEq t k, (∏ i, c (x i))) *
        (∑ s ∈ natSimplexEq t l, (∏ i, c (s i * n))) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hk
  let S := (natSimplexEq t (l * n + k)).filter fun x ↦ ∀ i, x i % n ≤ M
  let R₀ := (natSimplexEq t k).filter fun r ↦ ∀ i, r i ≤ M
  have hS : ∑ x ∈ natSimplexEq t (l * n + k), (∏ i, c (x i)) = ∑ x ∈ S, (∏ i, c (x i)) := by
    refine (sum_subset (filter_subset _ _) fun x hx hnotS ↦ ?_).symm
    simp only [mem_filter, hx, true_and, not_forall, not_le] at hnotS
    obtain ⟨i, hi⟩ := hnotS
    have hdiv : (x i / n) * n + x i % n = x i := by
      rw [mul_comm]
      exact Nat.div_add_mod (x i) n
    have hci : c (x i) = 0 := by
      rw [← hdiv, hc_mul (x i / n) (x i % n) (Nat.mod_lt _ hn),
        hc_zero (x i % n) hi (Nat.mod_lt _ hn), mul_zero]
    exact prod_eq_zero (mem_univ i) hci
  have hR₀ : ∑ r ∈ natSimplexEq t k, (∏ i, c (r i)) = ∑ r ∈ R₀, (∏ i, c (r i)) := by
    refine (sum_subset (filter_subset _ _) fun r hr hnotR₀ ↦ ?_).symm
    simp only [mem_filter, hr, true_and, not_forall, not_le] at hnotR₀
    obtain ⟨i, hi⟩ := hnotR₀
    rw [mem_natSimplexEq] at hr
    have hri_lt : r i < n :=
      ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hr.le).trans_lt hk
    exact prod_eq_zero (mem_univ i) (hc_zero (r i) hi hri_lt)
  rw [hS, hR₀, sum_mul_sum, ← sum_product']
  refine sum_bij' (fun x _ ↦ (fun i ↦ x i % n, fun i ↦ x i / n))
    (fun p _ i ↦ p.2 i * n + p.1 i) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    dsimp only [S] at hx
    simp only [mem_filter, mem_natSimplexEq] at hx
    obtain ⟨hx_sum, hx_mod⟩ := hx
    have hrem_lt : ∑ i, x i % n < n := by
      have hle : ∑ i : Fin t, x i % n ≤ t * M := by
        calc
          ∑ i : Fin t, x i % n ≤ ∑ _ : Fin t, M := sum_le_sum fun i _ ↦ hx_mod i
          _ = t * M := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact hle.trans_lt hM
    have hdecomp : (∑ i, x i / n) * n + ∑ i, x i % n = l * n + k := by
      rw [sum_mul, ← sum_add_distrib]
      refine (sum_congr rfl fun i _ ↦ ?_).trans hx_sum
      rw [mul_comm]
      exact Nat.div_add_mod (x i) n
    have hk_eq : ∑ i, x i % n = k := by
      have hmod_eq := congrArg (· % n) hdecomp
      rw [Nat.add_comm ((∑ i, x i / n) * n), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hrem_lt, Nat.add_comm (l * n), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hk] at hmod_eq
      exact hmod_eq
    have hl_eq : ∑ i, x i / n = l := by
      rw [hk_eq] at hdecomp
      exact Nat.mul_right_cancel hn (Nat.add_right_cancel hdecomp)
    dsimp only [R₀]
    simp only [mem_product, mem_filter, mem_natSimplexEq]
    exact ⟨⟨hk_eq, hx_mod⟩, hl_eq⟩
  · rintro ⟨r, s⟩ hp
    dsimp only [R₀] at hp
    simp only [mem_product, mem_filter, mem_natSimplexEq] at hp
    obtain ⟨⟨hr_sum, hr_le⟩, hs_sum⟩ := hp
    have hsum_eq : ∑ i, (s i * n + r i) = l * n + k := by
      rw [sum_add_distrib, ← sum_mul, hs_sum, hr_sum]
    have hmod_le : ∀ i, (s i * n + r i) % n ≤ M := fun i ↦ by
      have hri_lt : r i < n :=
        ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hr_sum.le).trans_lt hk
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hri_lt]
      exact hr_le i
    dsimp only [S]
    simp only [mem_filter, mem_natSimplexEq]
    exact ⟨hsum_eq, hmod_le⟩
  · intro x _
    ext i
    rw [mul_comm]
    exact Nat.div_add_mod (x i) n
  · rintro ⟨r, s⟩ hp
    dsimp only [R₀] at hp
    simp only [mem_product, mem_filter, mem_natSimplexEq] at hp
    obtain ⟨⟨hr_sum, -⟩, -⟩ := hp
    ext i
    · dsimp only
      have hri_lt : r i < n :=
        ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hr_sum.le).trans_lt hk
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hri_lt]
    · dsimp only
      have hri_lt : r i < n :=
        ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hr_sum.le).trans_lt hk
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hri_lt, zero_add]
  · intro x _
    rw [mul_comm, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    have hdiv : (x i / n) * n + x i % n = x i := by
      rw [mul_comm]
      exact Nat.div_add_mod (x i) n
    rw [← hdiv, hc_mul (x i / n) (x i % n) (Nat.mod_lt _ hn)]

/-- Base-$n$ Lucas-type simplex convolution factorization under the $\lfloor (n - 1)/d \rfloor$
vanishing window ($t \le d$): if $c(r) = 0$ for $\lfloor (n - 1)/d \rfloor < r < n$ and
$c(l n + r) = c(l n) c(r)$ for all $l \in \mathbb{N}$ and $r < n$, then for all $l \in \mathbb{N}$
and $k < n$,
$\sum_{\sum_i x_i = l n + k} \prod_i c(x_i)
= (\sum_{\sum_i x_i = k} \prod_i c(x_i)) (\sum_{\sum_i s_i = l} \prod_i c(s_i n))$. -/
theorem sum_natSimplexEq_mul_add {R : Type*} [CommSemiring R] {t d n : ℕ} (htd : t ≤ d)
    (c : ℕ → R) (hc_zero : ∀ r, (n - 1) / d < r → r < n → c r = 0)
    (hc_mul : ∀ l r, r < n → c (l * n + r) = c (l * n) * c r) (l : ℕ) {k : ℕ} (hk : k < n) :
    ∑ x ∈ natSimplexEq t (l * n + k), (∏ i, c (x i)) =
      (∑ x ∈ natSimplexEq t k, (∏ i, c (x i))) *
        (∑ s ∈ natSimplexEq t l, (∏ i, c (s i * n))) := by
  have hM : t * ((n - 1) / d) < n := by
    have hle : t * ((n - 1) / d) ≤ n - 1 :=
      (Nat.mul_le_mul_right _ htd).trans (Nat.mul_div_le (n - 1) d)
    omega
  exact sum_natSimplexEq_mul_add_of_lt hM c hc_zero hc_mul l hk

/-- Base-$n$ Lucas-type simplex convolution factorization with the dilated quotient factor written
as the recursive nested sum `iteratedSimplexEqSum t l (fun s ↦ c (s * n))`. -/
theorem sum_natSimplexEq_mul_add_eq_iteratedSimplexEqSum {R : Type*} [CommSemiring R]
    {t d n : ℕ} (htd : t ≤ d) (c : ℕ → R)
    (hc_zero : ∀ r, (n - 1) / d < r → r < n → c r = 0)
    (hc_mul : ∀ l r, r < n → c (l * n + r) = c (l * n) * c r) (l : ℕ) {k : ℕ} (hk : k < n) :
    ∑ x ∈ natSimplexEq t (l * n + k), (∏ i, c (x i)) =
      (∑ x ∈ natSimplexEq t k, (∏ i, c (x i))) *
        iteratedSimplexEqSum t l (fun s ↦ c (s * n)) := by
  rw [sum_natSimplexEq_mul_add htd c hc_zero hc_mul l hk,
    sum_natSimplexEq_prod_eq_iteratedSimplexEqSum t l (fun s ↦ c (s * n))]

/-- Field-valued ratio variant of `sum_natSimplexEq_mul_add`: over a field $K$, if $c(l n) \ne 0$
for all $l$ and $c(l n + r) / c(l n) = c(r)$ for all $l$ and $r < n$, together with $c(r) = 0$ for
$\lfloor (n - 1)/d \rfloor < r < n$ and $t \le d$, the homogeneous slice sum at $l n + k$ ($k < n$)
factors into the slice sum at $k$ times $\sum_{\sum_i s_i = l} \prod_i c(s_i n)$. -/
theorem sum_natSimplexEq_mul_add_of_div {K : Type*} [Field K] {t d n : ℕ} (htd : t ≤ d)
    (c : ℕ → K) (hc_zero : ∀ r, (n - 1) / d < r → r < n → c r = 0)
    (hc_ne : ∀ l, c (l * n) ≠ 0)
    (hc_div : ∀ l r, r < n → c (l * n + r) / c (l * n) = c r) (l : ℕ) {k : ℕ} (hk : k < n) :
    ∑ x ∈ natSimplexEq t (l * n + k), (∏ i, c (x i)) =
      (∑ x ∈ natSimplexEq t k, (∏ i, c (x i))) *
        (∑ s ∈ natSimplexEq t l, (∏ i, c (s i * n))) := by
  refine sum_natSimplexEq_mul_add htd c hc_zero (fun l' r hr ↦ ?_) l hk
  rw [(div_eq_iff (hc_ne l')).mp (hc_div l' r hr), mul_comm]

/-- Field-valued ratio variant of `sum_natSimplexEq_mul_add_eq_iteratedSimplexEqSum` expressing the
dilated quotient factor via `iteratedSimplexEqSum t l (fun s ↦ c (s * n))`. -/
theorem sum_natSimplexEq_mul_add_eq_iteratedSimplexEqSum_of_div {K : Type*} [Field K] {t d n : ℕ}
    (htd : t ≤ d) (c : ℕ → K) (hc_zero : ∀ r, (n - 1) / d < r → r < n → c r = 0)
    (hc_ne : ∀ l, c (l * n) ≠ 0)
    (hc_div : ∀ l r, r < n → c (l * n + r) / c (l * n) = c r) (l : ℕ) {k : ℕ} (hk : k < n) :
    ∑ x ∈ natSimplexEq t (l * n + k), (∏ i, c (x i)) =
      (∑ x ∈ natSimplexEq t k, (∏ i, c (x i))) *
        iteratedSimplexEqSum t l (fun s ↦ c (s * n)) := by
  rw [sum_natSimplexEq_mul_add_of_div htd c hc_zero hc_ne hc_div l hk,
    sum_natSimplexEq_prod_eq_iteratedSimplexEqSum t l (fun s ↦ c (s * n))]

/-! ### Divisor-Vanishing Transfer Corollary -/

private lemma sum_range_mul_eq_sum_range_sum_range {M : Type*} [AddCommMonoid M] (q m : ℕ)
    (F : ℕ → M) :
    ∑ r ∈ Finset.range (q * m), F r =
      ∑ l ∈ Finset.range q, ∑ k ∈ Finset.range m, F (l * m + k) := by
  rw [← sum_product']
  refine sum_bij' (fun r _ ↦ (r / m, r % m)) (fun p _ ↦ p.1 * m + p.2) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_range] at hr
    have hm_pos : 0 < m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hr
      · omega
    simp only [mem_product, mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt r hm_pos⟩
  · rintro ⟨l, k⟩ hp
    simp only [mem_product, mem_range] at hp
    rw [mem_range]
    have hl1 : l + 1 ≤ q := hp.1
    calc
      l * m + k < l * m + m := Nat.add_lt_add_left hp.2 _
      _ = (l + 1) * m := by ring
      _ ≤ q * m := Nat.mul_le_mul_right m hl1
  · intro r _
    rw [mul_comm]
    exact Nat.div_add_mod r m
  · rintro ⟨l, k⟩ hp
    simp only [mem_product, mem_range] at hp
    have hm_pos : 0 < m := Nat.zero_lt_of_lt hp.2
    ext
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hp.2, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
  · intro r _
    have hdiv : (r / m) * m + r % m = r := by
      rw [mul_comm]
      exact Nat.div_add_mod r m
    rw [hdiv]

/-- General carry-free divisor-vanishing transfer: if $t M < m$, $n \ge 1$, $m \mid n$, $c(r) = 0$
for $M < r < m$, $c(l m + r) = c(l m) c(r)$ for $r < m$, and
$\sum_{\sum_i x_i \le m - 1} \prod_i c(x_i) = 0$, then
$\sum_{\sum_i x_i \le n - 1} \prod_i c(x_i) = 0$. -/
theorem sum_natSimplexLe_eq_zero_of_dvd_of_lt {R : Type*} [CommSemiring R] {t M m n : ℕ}
    (hM : t * M < m) (hn : 1 ≤ n) (hdvd : m ∣ n) (c : ℕ → R)
    (hc_zero : ∀ r, M < r → r < m → c r = 0)
    (hc_mul : ∀ l r, r < m → c (l * m + r) = c (l * m) * c r)
    (hsum : ∑ x ∈ natSimplexLe t (m - 1), (∏ i, c (x i)) = 0) :
    ∑ x ∈ natSimplexLe t (n - 1), (∏ i, c (x i)) = 0 := by
  have hm : 1 ≤ m := Nat.pos_of_dvd_of_pos hdvd hn
  obtain ⟨q, rfl⟩ := hdvd
  rw [sum_natSimplexLe_sub_one_eq_sum_range_natSimplexEq t hn, mul_comm m q,
    sum_range_mul_eq_sum_range_sum_range]
  refine sum_eq_zero fun l _ ↦ ?_
  have hinner :
      ∑ k ∈ Finset.range m, ∑ x ∈ natSimplexEq t (l * m + k), (∏ i, c (x i)) =
        (∑ k ∈ Finset.range m, ∑ x ∈ natSimplexEq t k, (∏ i, c (x i))) *
          (∑ s ∈ natSimplexEq t l, (∏ i, c (s i * m))) := by
    rw [sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    exact sum_natSimplexEq_mul_add_of_lt hM c hc_zero hc_mul l (mem_range.mp hk)
  rw [hinner, ← sum_natSimplexLe_sub_one_eq_sum_range_natSimplexEq t hm, hsum, zero_mul]

/-- Divisor-vanishing transfer for truncated simplex multi-sums: if $t \le d$, $n \ge 1$, and
$m \mid n$, and if $c$ satisfies the base-$m$ vanishing window $c(r) = 0$ for
$\lfloor (m - 1)/d \rfloor < r < m$, base-$m$ Lucas multiplicativity
$c(l m + r) = c(l m) c(r)$ ($r < m$), and $\sum_{\sum_i x_i \le m - 1} \prod_i c(x_i) = 0$, then
$\sum_{\sum_i x_i \le n - 1} \prod_i c(x_i) = 0$. -/
theorem sum_natSimplexLe_eq_zero_of_dvd {R : Type*} [CommSemiring R] {t d m n : ℕ}
    (htd : t ≤ d) (hn : 1 ≤ n) (hdvd : m ∣ n) (c : ℕ → R)
    (hc_zero : ∀ r, (m - 1) / d < r → r < m → c r = 0)
    (hc_mul : ∀ l r, r < m → c (l * m + r) = c (l * m) * c r)
    (hsum : ∑ x ∈ natSimplexLe t (m - 1), (∏ i, c (x i)) = 0) :
    ∑ x ∈ natSimplexLe t (n - 1), (∏ i, c (x i)) = 0 := by
  have hm : 1 ≤ m := Nat.pos_of_dvd_of_pos hdvd hn
  have hM : t * ((m - 1) / d) < m := by
    have hle : t * ((m - 1) / d) ≤ m - 1 :=
      (Nat.mul_le_mul_right _ htd).trans (Nat.mul_div_le (m - 1) d)
    omega
  exact sum_natSimplexLe_eq_zero_of_dvd_of_lt hM hn hdvd c hc_zero hc_mul hsum

/-- Field-valued ratio variant of `sum_natSimplexLe_eq_zero_of_dvd`: over a field $K$, if
$t \le d$, $n \ge 1$, $m \mid n$, $c(r) = 0$ for $\lfloor (m - 1)/d \rfloor < r < m$,
$c(l m) \ne 0$ for all $l$, $c(l m + r) / c(l m) = c(r)$ for all $l$ and $r < m$, and
$\sum_{\sum_i x_i \le m - 1} \prod_i c(x_i) = 0$, then
$\sum_{\sum_i x_i \le n - 1} \prod_i c(x_i) = 0$. -/
theorem sum_natSimplexLe_eq_zero_of_dvd_of_div {K : Type*} [Field K] {t d m n : ℕ}
    (htd : t ≤ d) (hn : 1 ≤ n) (hdvd : m ∣ n) (c : ℕ → K)
    (hc_zero : ∀ r, (m - 1) / d < r → r < m → c r = 0)
    (hc_ne : ∀ l, c (l * m) ≠ 0)
    (hc_div : ∀ l r, r < m → c (l * m + r) / c (l * m) = c r)
    (hsum : ∑ x ∈ natSimplexLe t (m - 1), (∏ i, c (x i)) = 0) :
    ∑ x ∈ natSimplexLe t (n - 1), (∏ i, c (x i)) = 0 := by
  refine sum_natSimplexLe_eq_zero_of_dvd htd hn hdvd c hc_zero (fun l r hr ↦ ?_) hsum
  rw [(div_eq_iff (hc_ne l)).mp (hc_div l r hr), mul_comm]

/-! ### Non-Vacuity and Sharpness Benchmarks over $\mathbb{Q}$ -/

/-- Non-vacuity benchmark over $\mathbb{Q}$ at $d = 3$, $t = 3$, $n = 4$ ($n \bmod d = 1$,
$\lfloor (n - 1)/d \rfloor = 1$): there exists a rational sequence $c : \mathbb{N} \to \mathbb{Q}$
satisfying all hypotheses of `sum_natSimplexEq_mul_add` and `sum_natSimplexEq_mul_add_of_div` such
that the base-$4$ convolution identity at $l = 1$, $k = 2$ evaluates to a nonzero value ($72$). -/
theorem exists_rat_sum_natSimplexEq_mul_add_ne_zero :
    ∃ c : ℕ → ℚ,
      (∀ r, (4 - 1) / 3 < r → r < 4 → c r = 0) ∧
      (∀ l, c (l * 4) ≠ 0) ∧
      (∀ l r, r < 4 → c (l * 4 + r) / c (l * 4) = c r) ∧
      ∑ x ∈ natSimplexEq 3 (1 * 4 + 2), (∏ i, c (x i)) = 72 ∧
      (∑ x ∈ natSimplexEq 3 2, (∏ i, c (x i))) *
        (∑ s ∈ natSimplexEq 3 1, (∏ i, c (s i * 4))) = 72 := by
  let c : ℕ → ℚ := fun m ↦ (2 : ℚ) ^ (m / 4) * if m % 4 ≤ 1 then (((m % 4 : ℕ) : ℚ) + 1) else 0
  have hc_zero : ∀ r, (4 - 1) / 3 < r → r < 4 → c r = 0 := by
    intro r hr1 hr4
    have hmod : ¬ r % 4 ≤ 1 := by omega
    simp [c, hmod]
  have hc_mul : ∀ l r, r < 4 → c (l * 4 + r) = c (l * 4) * c r := by
    intro l r hr
    have hdiv1 : (l * 4 + r) / 4 = l := by omega
    have hmod1 : (l * 4 + r) % 4 = r := by omega
    have hdiv0 : l * 4 / 4 = l := Nat.mul_div_cancel l (by decide)
    have hmod0 : l * 4 % 4 = 0 := Nat.mul_mod_left l 4
    simp [c, hdiv1, hmod1, hdiv0, hmod0, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  have hc_ne : ∀ l, c (l * 4) ≠ 0 := by
    intro l
    have hdiv : l * 4 / 4 = l := Nat.mul_div_cancel l (by decide)
    have hmod : l * 4 % 4 = 0 := Nat.mul_mod_left l 4
    simp only [c, hdiv, hmod, Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_add, mul_one]
    exact pow_ne_zero l (by norm_num)
  refine ⟨c, hc_zero, hc_ne, fun l r hr ↦ ?_, ?_⟩
  · rw [hc_mul l r hr, mul_div_cancel_left₀ _ (hc_ne l)]
  · have hval :
        (∑ x ∈ natSimplexEq 3 2, (∏ i, c (x i))) *
          (∑ s ∈ natSimplexEq 3 1, (∏ i, c (s i * 4))) = 72 := by
      have hk : ∑ x ∈ natSimplexEq 3 2, (∏ i, c (x i)) = 12 := by
        rw [sum_natSimplexEq_prod_eq_iteratedSimplexEqSum 3 2 c]
        norm_num [iteratedSimplexEqSum, Finset.sum_range_succ, c]
      have hl : ∑ s ∈ natSimplexEq 3 1, (∏ i, c (s i * 4)) = 6 := by
        rw [sum_natSimplexEq_prod_eq_iteratedSimplexEqSum 3 1 (fun s ↦ c (s * 4))]
        norm_num [iteratedSimplexEqSum, Finset.sum_range_succ, c]
      rw [hk, hl]
      norm_num
    refine ⟨?_, hval⟩
    rw [sum_natSimplexEq_mul_add (le_refl 3) c hc_zero hc_mul 1 (by decide : 2 < 4)]
    exact hval

/-- Sharpness of the vanishing hypothesis `(n - 1) / d < r → r < n → c r = 0` in
`sum_natSimplexEq_mul_add` and `sum_natSimplexLe_sub_one_eq_pow`: for the constant sequence
$c \equiv 1 \in \mathbb{Q}$ at $d = 2$, $t = 2$, $n = 3$ ($n \bmod d = 1$, where $c(l n + r) =
c(l n) c(r)$ holds identically), both the homogeneous base-$3$ convolution factorization at
$l = 1$, $k = 0$ ($4 \ne 2$) and the truncated simplex power collapse ($6 \ne 4$) fail. -/
theorem not_sum_natSimplexEq_mul_add_const_one :
    let c : ℕ → ℚ := fun _ ↦ 1
    (∑ x ∈ natSimplexEq 2 (1 * 3 + 0), (∏ i, c (x i)) ≠
      (∑ x ∈ natSimplexEq 2 0, (∏ i, c (x i))) *
        (∑ s ∈ natSimplexEq 2 1, (∏ i, c (s i * 3)))) ∧
    (∑ x ∈ natSimplexLe 2 (3 - 1), (∏ i, c (x i)) ≠
      (∑ k ∈ Finset.range ((3 - 1) / 2 + 1), c k) ^ 2) := by
  intro c
  constructor
  · rw [sum_natSimplexEq_prod_eq_iteratedSimplexEqSum 2 (1 * 3 + 0) c,
      sum_natSimplexEq_prod_eq_iteratedSimplexEqSum 2 0 c,
      sum_natSimplexEq_prod_eq_iteratedSimplexEqSum 2 1 (fun s ↦ c (s * 3))]
    norm_num [c, iteratedSimplexEqSum, Finset.sum_range_succ]
  · rw [sum_natSimplexLe_sub_one_eq_sum_range_natSimplexEq 2 (by decide : 1 ≤ 3)]
    simp_rw [sum_natSimplexEq_prod_eq_iteratedSimplexEqSum 2 _ c]
    norm_num [c, iteratedSimplexEqSum, Finset.sum_range_succ]

end Finset
