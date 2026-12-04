module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Weighted, Multi-Factor, and Upper-Cut Chebyshev Sum Inequalities

This module develops finite-product and finite-sum preservation of `MonovaryOn`, `AntivaryOn`,
`Monovary`, and `Antivary`, weighted two-factor and multi-factor Chebyshev sum inequalities over
linearly ordered commutative semirings with additive cancellation and `ExistsAddOfLE`,
expectation-normalized multi-factor Chebyshev inequalities via `Finset.expect`, and
subtraction-free upper-cut and tail-average inequalities on finite sets and integer intervals.

## Main declarations

- `MonovaryOn.finsetProd_left`, `AntivaryOn.finsetProd_left`, `MonovaryOn.finsetProd_right`,
  `AntivaryOn.finsetProd_right`, `MonovaryOn.finsetProd_left₀`, `AntivaryOn.finsetProd_left₀`,
  `MonovaryOn.finsetProd_right₀`, `AntivaryOn.finsetProd_right₀`: finite products and sums preserve
  monovariance and antivariance on left and right.
- `MonovaryOn.sum_mul_sum_le_sum_mul_sum`, `AntivaryOn.sum_mul_sum_le_sum_mul_sum`,
  `Monovary.sum_mul_sum_le_sum_mul_sum`, `Antivary.sum_mul_sum_le_sum_mul_sum`: weighted 2-factor
  Chebyshev sum inequalities.
- `MonovaryOn.sum_mul_prod_sum_mul_le_sum_pow_mul_sum_mul_prod`,
  `MonovaryOn.prod_sum_mul_le_sum_pow_mul_sum_mul_prod`,
  `MonovaryOn.prod_sum_mul_le_sum_mul_prod`, `MonovaryOn.prod_sum_le_card_pow_mul_sum_prod`,
  `MonovaryOn.prod_expect_le_expect_prod`: weighted, unit-weight, uniform, and `Finset.expect`
  multi-factor Chebyshev inequalities.
- `Finset.card_nsmul_sum_le_card_nsmul_sum_of_monotoneOn`,
  `Finset.card_nsmul_sum_le_card_nsmul_sum_of_antitoneOn`,
  `Finset.expect_le_expect_of_monotoneOn`, `Finset.expect_le_expect_of_antitoneOn`,
  `Finset.sub_nsmul_sum_Ioc_le_sub_nsmul_sum_Ioc`, `Finset.two_mul_sum_Ioc_eq`: subtraction-free
  upper-cut average inequalities on finite sets and `Finset.Ioc` specializations.
-/

@[expose] public section

open Finset
open scoped BigOperators NNRat

section MonovaryProdLeft

variable {κ ι α β : Type*} [CommMonoid α] [Preorder α] [MulLeftMono α] [Preorder β]

/-- Finite products in a preordered commutative monoid preserve `MonovaryOn` on the left. -/
@[to_additive
/-- Finite sums in a preordered additive commutative monoid preserve `MonovaryOn` on the left. -/]
theorem MonovaryOn.finsetProd_left {s : Set ι} {t : Finset κ} {f : κ → ι → α} {g : ι → β}
    (hmono : ∀ k ∈ t, MonovaryOn (f k) g s) : MonovaryOn (fun i ↦ ∏ k ∈ t, f k i) g s :=
  fun _ hi _ hj hij ↦ Finset.prod_le_prod fun k hk ↦ hmono k hk hi hj hij

/-- Finite products in a preordered commutative monoid preserve `AntivaryOn` on the left. -/
@[to_additive
/-- Finite sums in a preordered additive commutative monoid preserve `AntivaryOn` on the left. -/]
theorem AntivaryOn.finsetProd_left {s : Set ι} {t : Finset κ} {f : κ → ι → α} {g : ι → β}
    (hanti : ∀ k ∈ t, AntivaryOn (f k) g s) : AntivaryOn (fun i ↦ ∏ k ∈ t, f k i) g s :=
  fun _ hi _ hj hij ↦ Finset.prod_le_prod fun k hk ↦ hanti k hk hi hj hij

/-- Finite products in a preordered commutative monoid preserve `Monovary` on the left. -/
@[to_additive
/-- Finite sums in a preordered additive commutative monoid preserve `Monovary` on the left. -/]
theorem Monovary.finsetProd_left {t : Finset κ} {f : κ → ι → α} {g : ι → β}
    (hmono : ∀ k ∈ t, Monovary (f k) g) : Monovary (fun i ↦ ∏ k ∈ t, f k i) g :=
  fun _ _ hij ↦ Finset.prod_le_prod fun k hk ↦ hmono k hk hij

/-- Finite products in a preordered commutative monoid preserve `Antivary` on the left. -/
@[to_additive
/-- Finite sums in a preordered additive commutative monoid preserve `Antivary` on the left. -/]
theorem Antivary.finsetProd_left {t : Finset κ} {f : κ → ι → α} {g : ι → β}
    (hanti : ∀ k ∈ t, Antivary (f k) g) : Antivary (fun i ↦ ∏ k ∈ t, f k i) g :=
  fun _ _ hij ↦ Finset.prod_le_prod fun k hk ↦ hanti k hk hij

end MonovaryProdLeft

section MonovaryProdRight

variable {κ ι α β : Type*} [Preorder α] [CommMonoid β] [LinearOrder β] [MulLeftMono β]

/-- Finite products in a linearly ordered commutative monoid preserve `MonovaryOn` on the right. -/
@[to_additive /-- Finite sums in a linearly ordered additive commutative monoid preserve
`MonovaryOn` on the right. -/]
theorem MonovaryOn.finsetProd_right {s : Set ι} {t : Finset κ} {f : ι → α} {g : κ → ι → β}
    (hmono : ∀ k ∈ t, MonovaryOn f (g k) s) : MonovaryOn f (fun i ↦ ∏ k ∈ t, g k i) s := by
  intro i hi j hj hlt
  by_contra hnot
  exact hlt.not_ge (Finset.prod_le_prod fun k hk ↦
    le_of_not_gt fun hgk ↦ hnot (hmono k hk hi hj hgk))

/-- Finite products in a linearly ordered commutative monoid preserve `AntivaryOn` on the right. -/
@[to_additive /-- Finite sums in a linearly ordered additive commutative monoid preserve
`AntivaryOn` on the right. -/]
theorem AntivaryOn.finsetProd_right {s : Set ι} {t : Finset κ} {f : ι → α} {g : κ → ι → β}
    (hanti : ∀ k ∈ t, AntivaryOn f (g k) s) : AntivaryOn f (fun i ↦ ∏ k ∈ t, g k i) s := by
  intro i hi j hj hlt
  by_contra hnot
  exact hlt.not_ge (Finset.prod_le_prod fun k hk ↦
    le_of_not_gt fun hgk ↦ hnot (hanti k hk hi hj hgk))

/-- Finite products in a linearly ordered commutative monoid preserve `Monovary` on the right. -/
@[to_additive /-- Finite sums in a linearly ordered additive commutative monoid preserve
`Monovary` on the right. -/]
theorem Monovary.finsetProd_right {t : Finset κ} {f : ι → α} {g : κ → ι → β}
    (hmono : ∀ k ∈ t, Monovary f (g k)) : Monovary f (fun i ↦ ∏ k ∈ t, g k i) := by
  rw [← monovaryOn_univ]
  exact MonovaryOn.finsetProd_right fun k hk ↦ (hmono k hk).monovaryOn Set.univ

/-- Finite products in a linearly ordered commutative monoid preserve `Antivary` on the right. -/
@[to_additive /-- Finite sums in a linearly ordered additive commutative monoid preserve
`Antivary` on the right. -/]
theorem Antivary.finsetProd_right {t : Finset κ} {f : ι → α} {g : κ → ι → β}
    (hanti : ∀ k ∈ t, Antivary f (g k)) : Antivary f (fun i ↦ ∏ k ∈ t, g k i) := by
  rw [← antivaryOn_univ]
  exact AntivaryOn.finsetProd_right fun k hk ↦ (hanti k hk).antivaryOn Set.univ

end MonovaryProdRight

section MonovaryProdLeftNonneg

variable {κ ι α β : Type*} [CommMonoidWithZero α] [Preorder α] [ZeroLEOneClass α] [PosMulMono α]
  [Preorder β]

/-- Nonnegative finite products preserve `MonovaryOn` on the left. -/
theorem MonovaryOn.finsetProd_left₀ {s : Set ι} {t : Finset κ} {f : κ → ι → α} {g : ι → β}
    (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i) (hmono : ∀ k ∈ t, MonovaryOn (f k) g s) :
    MonovaryOn (fun i ↦ ∏ k ∈ t, f k i) g s :=
  fun i hi _ hj hij ↦
    Finset.prod_le_prod₀ (fun k hk ↦ hf_nonneg k hk i hi) fun k hk ↦ hmono k hk hi hj hij

/-- Nonnegative finite products preserve `AntivaryOn` on the left. -/
theorem AntivaryOn.finsetProd_left₀ {s : Set ι} {t : Finset κ} {f : κ → ι → α} {g : ι → β}
    (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i) (hanti : ∀ k ∈ t, AntivaryOn (f k) g s) :
    AntivaryOn (fun i ↦ ∏ k ∈ t, f k i) g s :=
  fun _ hi j hj hij ↦
    Finset.prod_le_prod₀ (fun k hk ↦ hf_nonneg k hk j hj) fun k hk ↦ hanti k hk hi hj hij

/-- Nonnegative finite products preserve `Monovary` on the left. -/
theorem Monovary.finsetProd_left₀ {t : Finset κ} {f : κ → ι → α} {g : ι → β}
    (hf_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ f k i) (hmono : ∀ k ∈ t, Monovary (f k) g) :
    Monovary (fun i ↦ ∏ k ∈ t, f k i) g :=
  fun i _ hij ↦ Finset.prod_le_prod₀ (fun k hk ↦ hf_nonneg k hk i) fun k hk ↦ hmono k hk hij

/-- Nonnegative finite products preserve `Antivary` on the left. -/
theorem Antivary.finsetProd_left₀ {t : Finset κ} {f : κ → ι → α} {g : ι → β}
    (hf_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ f k i) (hanti : ∀ k ∈ t, Antivary (f k) g) :
    Antivary (fun i ↦ ∏ k ∈ t, f k i) g :=
  fun _ j hij ↦ Finset.prod_le_prod₀ (fun k hk ↦ hf_nonneg k hk j) fun k hk ↦ hanti k hk hij

end MonovaryProdLeftNonneg

section MonovaryProdRightNonneg

variable {κ ι α β : Type*} [Preorder α] [CommMonoidWithZero β] [LinearOrder β] [ZeroLEOneClass β]
  [PosMulMono β]

/-- Nonnegative finite products over a linearly ordered `CommMonoidWithZero` preserve `MonovaryOn`
on the right. -/
theorem MonovaryOn.finsetProd_right₀ {s : Set ι} {t : Finset κ} {f : ι → α} {g : κ → ι → β}
    (hg_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ g k i) (hmono : ∀ k ∈ t, MonovaryOn f (g k) s) :
    MonovaryOn f (fun i ↦ ∏ k ∈ t, g k i) s := by
  intro i hi j hj hlt
  by_contra hnot
  exact hlt.not_ge (Finset.prod_le_prod₀ (fun k hk ↦ hg_nonneg k hk j hj) fun k hk ↦
    le_of_not_gt fun hgk ↦ hnot (hmono k hk hi hj hgk))

/-- Nonnegative finite products over a linearly ordered `CommMonoidWithZero` preserve `AntivaryOn`
on the right. -/
theorem AntivaryOn.finsetProd_right₀ {s : Set ι} {t : Finset κ} {f : ι → α} {g : κ → ι → β}
    (hg_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ g k i) (hanti : ∀ k ∈ t, AntivaryOn f (g k) s) :
    AntivaryOn f (fun i ↦ ∏ k ∈ t, g k i) s := by
  intro i hi j hj hlt
  by_contra hnot
  exact hlt.not_ge (Finset.prod_le_prod₀ (fun k hk ↦ hg_nonneg k hk j hj) fun k hk ↦
    le_of_not_gt fun hgk ↦ hnot (hanti k hk hi hj hgk))

/-- Nonnegative finite products over a linearly ordered `CommMonoidWithZero` preserve `Monovary`
on the right. -/
theorem Monovary.finsetProd_right₀ {t : Finset κ} {f : ι → α} {g : κ → ι → β}
    (hg_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ g k i) (hmono : ∀ k ∈ t, Monovary f (g k)) :
    Monovary f (fun i ↦ ∏ k ∈ t, g k i) := by
  rw [← monovaryOn_univ]
  exact MonovaryOn.finsetProd_right₀ (fun k hk i _ ↦ hg_nonneg k hk i)
    fun k hk ↦ (hmono k hk).monovaryOn Set.univ

/-- Nonnegative finite products over a linearly ordered `CommMonoidWithZero` preserve `Antivary`
on the right. -/
theorem Antivary.finsetProd_right₀ {t : Finset κ} {f : ι → α} {g : κ → ι → β}
    (hg_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ g k i) (hanti : ∀ k ∈ t, Antivary f (g k)) :
    Antivary f (fun i ↦ ∏ k ∈ t, g k i) := by
  rw [← antivaryOn_univ]
  exact AntivaryOn.finsetProd_right₀ (fun k hk i _ ↦ hg_nonneg k hk i)
    fun k hk ↦ (hanti k hk).antivaryOn Set.univ

end MonovaryProdRightNonneg

section WeightedChebyshev

private lemma le_of_add_self_le {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedCancelAddMonoid α] {a b : α} (h : a + a ≤ b + b) : a ≤ b := by
  by_contra! hlt
  exact h.not_gt (add_lt_add hlt hlt)

private lemma sum_sum_mul_add_mul_cross {ι α : Type*} [CommSemiring α]
    (s : Finset ι) (w f g : ι → α) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i * g j + f j * g i) =
      (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) +
        (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.sum_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_sum_mul_add_mul_diag {ι α : Type*} [CommSemiring α]
    (s : Finset ι) (w f g : ι → α) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i * g i + f j * g j) =
      (∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) +
        (∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable {ι α : Type*} [CommSemiring α] [LinearOrder α] [IsOrderedRing α]
  [IsOrderedCancelAddMonoid α] [ExistsAddOfLE α]

/-- **Weighted Chebyshev Sum Inequality** (monovarying form) over a linearly ordered commutative
semiring with additive cancellation and `ExistsAddOfLE`. -/
theorem MonovaryOn.sum_mul_sum_le_sum_mul_sum {s : Finset ι} {w f g : ι → α}
    (hfg : MonovaryOn f g s) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i * g i := by
  have hpair : ∀ i ∈ s, ∀ j ∈ s,
      w i * w j * (f i * g j + f j * g i) ≤ w i * w j * (f i * g i + f j * g j) := by
    intro i hi j hj
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i hi) (hw j hj))
    rcases lt_trichotomy (g i) (g j) with hij | hij | hij
    · exact mul_add_mul_le_mul_add_mul (hfg hi hj hij) hij.le
    · rw [hij]
    · simpa only [add_comm] using mul_add_mul_le_mul_add_mul (hfg hj hi hij) hij.le
  have hsum := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair i hi j hj
  rw [sum_sum_mul_add_mul_cross, sum_sum_mul_add_mul_diag] at hsum
  exact le_of_add_self_le hsum

/-- **Weighted Chebyshev Sum Inequality** (antivarying form) over a linearly ordered commutative
semiring with additive cancellation and `ExistsAddOfLE`. -/
theorem AntivaryOn.sum_mul_sum_le_sum_mul_sum {s : Finset ι} {w f g : ι → α}
    (hfg : AntivaryOn f g s) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i * g i ≤
      (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) := by
  have hpair : ∀ i ∈ s, ∀ j ∈ s,
      w i * w j * (f i * g i + f j * g j) ≤ w i * w j * (f i * g j + f j * g i) := by
    intro i hi j hj
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i hi) (hw j hj))
    rcases lt_trichotomy (g i) (g j) with hij | hij | hij
    · simpa only [add_comm (f j * g j), add_comm (f j * g i)] using
        mul_add_mul_le_mul_add_mul (hfg hi hj hij) hij.le
    · rw [hij]
    · simpa only [add_comm (f i * g j)] using mul_add_mul_le_mul_add_mul (hfg hj hi hij) hij.le
  have hsum := Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair i hi j hj
  rw [sum_sum_mul_add_mul_diag, sum_sum_mul_add_mul_cross] at hsum
  exact le_of_add_self_le hsum

/-- Whole-domain weighted Chebyshev sum inequality for monovarying functions on a finite type. -/
theorem Monovary.sum_mul_sum_le_sum_mul_sum [Fintype ι] {w f g : ι → α}
    (hfg : Monovary f g) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f i) * (∑ i, w i * g i) ≤ (∑ i, w i) * ∑ i, w i * f i * g i :=
  (hfg.monovaryOn _).sum_mul_sum_le_sum_mul_sum fun i _ ↦ hw i

/-- Whole-domain weighted Chebyshev sum inequality for antivarying functions on a finite type. -/
theorem Antivary.sum_mul_sum_le_sum_mul_sum [Fintype ι] {w f g : ι → α}
    (hfg : Antivary f g) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i) * ∑ i, w i * f i * g i ≤ (∑ i, w i * f i) * (∑ i, w i * g i) :=
  (hfg.antivaryOn _).sum_mul_sum_le_sum_mul_sum fun i _ ↦ hw i

end WeightedChebyshev

section ChebyshevFamily

variable {κ ι α : Type*} [CommSemiring α] [LinearOrder α] [IsOrderedRing α]
  [IsOrderedCancelAddMonoid α] [ExistsAddOfLE α]

private lemma sum_mul_mul_le_sum_pow_succ_mul_sum_mul_prod_insert [DecidableEq κ]
    {t : Finset κ} {a : κ} (ha : a ∉ t) {s : Finset ι} {w : ι → α} {f : κ → ι → α}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf_nonneg : ∀ k ∈ insert a t, ∀ i ∈ s, 0 ≤ f k i)
    (hmono : ∀ k ∈ insert a t, MonovaryOn (f a) (f k) (s : Set ι)) {B : α} {m : ℕ}
    (hB : B ≤ (∑ i ∈ s, w i) ^ m * ∑ i ∈ s, w i * ∏ k ∈ t, f k i) :
    (∑ i ∈ s, w i * f a i) * B ≤
      (∑ i ∈ s, w i) ^ (m + 1) * ∑ i ∈ s, w i * ∏ k ∈ insert a t, f k i := by
  have ha_sum_nn : 0 ≤ ∑ i ∈ s, w i * f a i :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hw i hi) (hf_nonneg a (Finset.mem_insert_self a t) i hi)
  have h_prod : MonovaryOn (f a) (fun i ↦ ∏ k ∈ t, f k i) (s : Set ι) :=
    MonovaryOn.finsetProd_right₀
      (fun k hk i hi ↦ hf_nonneg k (Finset.mem_insert_of_mem hk) i (Finset.mem_coe.mp hi))
      fun k hk ↦ hmono k (Finset.mem_insert_of_mem hk)
  have h_cheb := h_prod.sum_mul_sum_le_sum_mul_sum hw
  calc
    (∑ i ∈ s, w i * f a i) * B
        ≤ (∑ i ∈ s, w i * f a i) * ((∑ i ∈ s, w i) ^ m * ∑ i ∈ s, w i * ∏ k ∈ t, f k i) :=
          mul_le_mul_of_nonneg_left hB ha_sum_nn
    _ = (∑ i ∈ s, w i) ^ m * ((∑ i ∈ s, w i * f a i) * ∑ i ∈ s, w i * ∏ k ∈ t, f k i) := by ring
    _ ≤ (∑ i ∈ s, w i) ^ m * ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * f a i * ∏ k ∈ t, f k i) :=
          mul_le_mul_of_nonneg_left h_cheb (pow_nonneg (Finset.sum_nonneg hw) _)
    _ = (∑ i ∈ s, w i) ^ (m + 1) * ∑ i ∈ s, w i * ∏ k ∈ insert a t, f k i := by
        simp only [Finset.prod_insert ha, pow_succ, mul_assoc]

/-- **Weighted Multi-Factor Chebyshev Inequality** (unconditional index-set form, including
`t = ∅`). -/
theorem MonovaryOn.sum_mul_prod_sum_mul_le_sum_pow_mul_sum_mul_prod
    {t : Finset κ} {s : Finset ι} {w : ι → α} {f : κ → ι → α}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, MonovaryOn (f k) (f l) (s : Set ι)) :
    (∑ i ∈ s, w i) * ∏ k ∈ t, ∑ i ∈ s, w i * f k i ≤
      (∑ i ∈ s, w i) ^ #t * ∑ i ∈ s, w i * ∏ k ∈ t, f k i := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have h_ih := ih (fun k hk ↦ hf_nonneg k (Finset.mem_insert_of_mem hk))
      fun k hk l hl ↦ hmono k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl)
    have h_step := sum_mul_mul_le_sum_pow_succ_mul_sum_mul_prod_insert ha hw hf_nonneg
      (hmono a (Finset.mem_insert_self a t)) h_ih
    calc
      (∑ i ∈ s, w i) * ∏ k ∈ insert a t, ∑ i ∈ s, w i * f k i
          = (∑ i ∈ s, w i * f a i) * ((∑ i ∈ s, w i) * ∏ k ∈ t, ∑ i ∈ s, w i * f k i) := by
            rw [Finset.prod_insert ha]; ring
      _ ≤ (∑ i ∈ s, w i) ^ (#t + 1) * ∑ i ∈ s, w i * ∏ k ∈ insert a t, f k i := h_step
      _ = (∑ i ∈ s, w i) ^ #(insert a t) * ∑ i ∈ s, w i * ∏ k ∈ insert a t, f k i := by
          rw [Finset.card_insert_of_notMem ha]

/-- **Weighted Multi-Factor Chebyshev Inequality** for nonempty `t`. -/
theorem MonovaryOn.prod_sum_mul_le_sum_pow_mul_sum_mul_prod
    {t : Finset κ} {s : Finset ι} {w : ι → α} {f : κ → ι → α}
    (ht : t.Nonempty) (hw : ∀ i ∈ s, 0 ≤ w i) (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, MonovaryOn (f k) (f l) (s : Set ι)) :
    (∏ k ∈ t, ∑ i ∈ s, w i * f k i) ≤
      (∑ i ∈ s, w i) ^ (#t - 1) * ∑ i ∈ s, w i * ∏ k ∈ t, f k i := by
  classical
  induction t using Finset.induction with
  | empty => exact absurd ht Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · simp
    · have h_ih := ih ht_ne (fun k hk ↦ hf_nonneg k (Finset.mem_insert_of_mem hk))
        fun k hk l hl ↦ hmono k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl)
      have h_step := sum_mul_mul_le_sum_pow_succ_mul_sum_mul_prod_insert ha hw hf_nonneg
        (hmono a (Finset.mem_insert_self a t)) h_ih
      have hcard : #t - 1 + 1 = #(insert a t) - 1 := by
        rw [Finset.card_insert_of_notMem ha]
        exact Nat.sub_add_cancel ht_ne.card_pos
      simpa only [Finset.prod_insert ha, hcard] using h_step

/-- Whole-domain weighted multi-factor Chebyshev inequality on a finite type `ι`. -/
theorem Monovary.prod_sum_mul_le_sum_pow_mul_sum_mul_prod [Fintype ι]
    {t : Finset κ} {w : ι → α} {f : κ → ι → α}
    (ht : t.Nonempty) (hw : ∀ i, 0 ≤ w i) (hf_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, Monovary (f k) (f l)) :
    (∏ k ∈ t, ∑ i : ι, w i * f k i) ≤
      (∑ i : ι, w i) ^ (#t - 1) * ∑ i : ι, w i * ∏ k ∈ t, f k i :=
  MonovaryOn.prod_sum_mul_le_sum_pow_mul_sum_mul_prod ht (fun i _ ↦ hw i)
    (fun k hk i _ ↦ hf_nonneg k hk i) fun k hk l hl ↦ (hmono k hk l hl).monovaryOn _

/-- **Unit-Weight Multi-Factor Chebyshev Inequality** (`∑ i ∈ s, w i = 1`, valid for all finite
`t`). -/
theorem MonovaryOn.prod_sum_mul_le_sum_mul_prod
    {t : Finset κ} {s : Finset ι} {w : ι → α} {f : κ → ι → α}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, MonovaryOn (f k) (f l) (s : Set ι)) :
    (∏ k ∈ t, ∑ i ∈ s, w i * f k i) ≤ ∑ i ∈ s, w i * ∏ k ∈ t, f k i := by
  simpa only [hw_sum, one_pow, one_mul] using
    MonovaryOn.sum_mul_prod_sum_mul_le_sum_pow_mul_sum_mul_prod hw hf_nonneg hmono

/-- Whole-domain unit-weight multi-factor Chebyshev inequality on a finite type `ι`. -/
theorem Monovary.prod_sum_mul_le_sum_mul_prod [Fintype ι]
    {t : Finset κ} {w : ι → α} {f : κ → ι → α}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (hf_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, Monovary (f k) (f l)) :
    (∏ k ∈ t, ∑ i : ι, w i * f k i) ≤ ∑ i : ι, w i * ∏ k ∈ t, f k i :=
  MonovaryOn.prod_sum_mul_le_sum_mul_prod (fun i _ ↦ hw i) hw_sum
    (fun k hk i _ ↦ hf_nonneg k hk i) fun k hk l hl ↦ (hmono k hk l hl).monovaryOn _

/-- Unconditional uniform multi-factor Chebyshev inequality valid for all finite `t`. -/
theorem MonovaryOn.card_mul_prod_sum_le_card_pow_mul_sum_prod
    {t : Finset κ} {s : Finset ι} {f : κ → ι → α}
    (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, MonovaryOn (f k) (f l) (s : Set ι)) :
    (#s : α) * ∏ k ∈ t, ∑ i ∈ s, f k i ≤ (#s : α) ^ #t * ∑ i ∈ s, ∏ k ∈ t, f k i := by
  simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using
    MonovaryOn.sum_mul_prod_sum_mul_le_sum_pow_mul_sum_mul_prod
      (w := fun _ ↦ (1 : α)) (fun _ _ ↦ zero_le_one) hf_nonneg hmono

/-- **Uniform Multi-Factor Chebyshev Inequality** for nonempty `t`. -/
theorem MonovaryOn.prod_sum_le_card_pow_mul_sum_prod
    {t : Finset κ} {s : Finset ι} {f : κ → ι → α} (ht : t.Nonempty)
    (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, MonovaryOn (f k) (f l) (s : Set ι)) :
    (∏ k ∈ t, ∑ i ∈ s, f k i) ≤ (#s : α) ^ (#t - 1) * ∑ i ∈ s, ∏ k ∈ t, f k i := by
  simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using
    MonovaryOn.prod_sum_mul_le_sum_pow_mul_sum_mul_prod
      (w := fun _ ↦ (1 : α)) ht (fun _ _ ↦ zero_le_one) hf_nonneg hmono

/-- Whole-domain uniform multi-factor Chebyshev inequality on a finite type `ι`. -/
theorem Monovary.prod_sum_le_card_pow_mul_sum_prod [Fintype ι]
    {t : Finset κ} {f : κ → ι → α} (ht : t.Nonempty)
    (hf_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, Monovary (f k) (f l)) :
    (∏ k ∈ t, ∑ i : ι, f k i) ≤ (Fintype.card ι : α) ^ (#t - 1) * ∑ i : ι, ∏ k ∈ t, f k i :=
  MonovaryOn.prod_sum_le_card_pow_mul_sum_prod ht (fun k hk i _ ↦ hf_nonneg k hk i)
    fun k hk l hl ↦ (hmono k hk l hl).monovaryOn _

/-- Uniform multi-factor Chebyshev inequality for nonnegative functions monotone on `s`. -/
theorem MonotoneOn.prod_sum_le_card_pow_mul_sum_prod [LinearOrder ι]
    {t : Finset κ} {s : Finset ι} {f : κ → ι → α} (ht : t.Nonempty)
    (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, MonotoneOn (f k) (s : Set ι)) :
    (∏ k ∈ t, ∑ i ∈ s, f k i) ≤ (#s : α) ^ (#t - 1) * ∑ i ∈ s, ∏ k ∈ t, f k i :=
  MonovaryOn.prod_sum_le_card_pow_mul_sum_prod ht hf_nonneg
    fun k hk l hl ↦ (hmono k hk).monovaryOn (hmono l hl)

/-- Uniform multi-factor Chebyshev inequality for nonnegative functions antitone on `s`. -/
theorem AntitoneOn.prod_sum_le_card_pow_mul_sum_prod [LinearOrder ι]
    {t : Finset κ} {s : Finset ι} {f : κ → ι → α} (ht : t.Nonempty)
    (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i)
    (hanti : ∀ k ∈ t, AntitoneOn (f k) (s : Set ι)) :
    (∏ k ∈ t, ∑ i ∈ s, f k i) ≤ (#s : α) ^ (#t - 1) * ∑ i ∈ s, ∏ k ∈ t, f k i :=
  MonovaryOn.prod_sum_le_card_pow_mul_sum_prod ht hf_nonneg
    fun k hk l hl ↦ (hanti k hk).monovaryOn (hanti l hl)

/-- Uniform multi-factor Chebyshev inequality for nonnegative monotone functions on finite `ι`. -/
theorem Monotone.prod_sum_le_card_pow_mul_sum_prod [LinearOrder ι] [Fintype ι]
    {t : Finset κ} {f : κ → ι → α} (ht : t.Nonempty)
    (hf_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ f k i) (hmono : ∀ k ∈ t, Monotone (f k)) :
    (∏ k ∈ t, ∑ i : ι, f k i) ≤ (Fintype.card ι : α) ^ (#t - 1) * ∑ i : ι, ∏ k ∈ t, f k i :=
  Monovary.prod_sum_le_card_pow_mul_sum_prod ht hf_nonneg
    fun k hk l hl ↦ (hmono k hk).monovary (hmono l hl)

/-- Uniform multi-factor Chebyshev inequality for nonnegative antitone functions on finite `ι`. -/
theorem Antitone.prod_sum_le_card_pow_mul_sum_prod [LinearOrder ι] [Fintype ι]
    {t : Finset κ} {f : κ → ι → α} (ht : t.Nonempty)
    (hf_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ f k i) (hanti : ∀ k ∈ t, Antitone (f k)) :
    (∏ k ∈ t, ∑ i : ι, f k i) ≤ (Fintype.card ι : α) ^ (#t - 1) * ∑ i : ι, ∏ k ∈ t, f k i :=
  Monovary.prod_sum_le_card_pow_mul_sum_prod ht hf_nonneg
    fun k hk l hl ↦ (hanti k hk).monovary (hanti l hl)

end ChebyshevFamily

section ExpectChebyshevFamily

variable {κ ι α : Type*}

/-- **Expectation Multi-Factor Chebyshev Inequality**: for nonempty `s` and arbitrary finite `t`,
`∏ k ∈ t, 𝔼 i ∈ s, f k i ≤ 𝔼 i ∈ s, ∏ k ∈ t, f k i`. -/
theorem MonovaryOn.prod_expect_le_expect_prod [CommSemiring α] [LinearOrder α] [IsOrderedRing α]
    [IsOrderedCancelAddMonoid α] [ExistsAddOfLE α] [Module ℚ≥0 α] [PosSMulMono ℚ≥0 α]
    [IsScalarTower ℚ≥0 α α] {t : Finset κ} {s : Finset ι} {f : κ → ι → α} (hs : s.Nonempty)
    (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, MonovaryOn (f k) (f l) (s : Set ι)) :
    (∏ k ∈ t, 𝔼 i ∈ s, f k i) ≤ 𝔼 i ∈ s, ∏ k ∈ t, f k i := by
  let c : α := (#s : ℚ≥0)⁻¹ • (1 : α)
  have hc_nn : 0 ≤ c := smul_nonneg (by positivity) zero_le_one
  have hc_sum : ∑ _ ∈ s, c = 1 := by
    have hne : (#s : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ≥0, smul_inv_smul₀ hne]
  have hmul_eq : ∀ g : ι → α, ∑ i ∈ s, c * g i = 𝔼 i ∈ s, g i := fun g ↦ by
    rw [Finset.expect, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, one_mul]
  simpa only [hmul_eq] using MonovaryOn.prod_sum_mul_le_sum_mul_prod
    (w := fun _ ↦ c) (fun _ _ ↦ hc_nn) hc_sum hf_nonneg hmono

/-- Whole-domain `Finset.expect` multi-factor Chebyshev inequality on a nonempty finite type `ι`. -/
theorem Monovary.prod_expect_le_expect_prod [CommSemiring α] [LinearOrder α] [IsOrderedRing α]
    [IsOrderedCancelAddMonoid α] [ExistsAddOfLE α] [Module ℚ≥0 α] [PosSMulMono ℚ≥0 α]
    [IsScalarTower ℚ≥0 α α] [Fintype ι] [Nonempty ι] {t : Finset κ} {f : κ → ι → α}
    (hf_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, Monovary (f k) (f l)) :
    (∏ k ∈ t, 𝔼 i : ι, f k i) ≤ 𝔼 i : ι, ∏ k ∈ t, f k i :=
  MonovaryOn.prod_expect_le_expect_prod Finset.univ_nonempty
    (fun k hk i _ ↦ hf_nonneg k hk i) fun k hk l hl ↦ (hmono k hk l hl).monovaryOn _

/-- Quotient-by-cardinality multi-factor Chebyshev inequality over a strictly linearly ordered
semifield with `ExistsAddOfLE`. -/
theorem MonovaryOn.prod_sum_div_card_le_sum_prod_div_card [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] [ExistsAddOfLE α] {t : Finset κ} {s : Finset ι} {f : κ → ι → α}
    (hs : s.Nonempty) (hf_nonneg : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, MonovaryOn (f k) (f l) (s : Set ι)) :
    (∏ k ∈ t, (∑ i ∈ s, f k i) / (#s : α)) ≤ (∑ i ∈ s, ∏ k ∈ t, f k i) / (#s : α) := by
  simpa only [Finset.expect_eq_sum_div_card] using
    MonovaryOn.prod_expect_le_expect_prod hs hf_nonneg hmono

/-- Whole-domain quotient-by-cardinality multi-factor Chebyshev inequality on a nonempty finite
type `ι`. -/
theorem Monovary.prod_sum_div_card_le_sum_prod_div_card [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] [ExistsAddOfLE α] [Fintype ι] [Nonempty ι]
    {t : Finset κ} {f : κ → ι → α} (hf_nonneg : ∀ k ∈ t, ∀ i, 0 ≤ f k i)
    (hmono : ∀ k ∈ t, ∀ l ∈ t, Monovary (f k) (f l)) :
    (∏ k ∈ t, (∑ i : ι, f k i) / (Fintype.card ι : α)) ≤
      (∑ i : ι, ∏ k ∈ t, f k i) / (Fintype.card ι : α) :=
  MonovaryOn.prod_sum_div_card_le_sum_prod_div_card Finset.univ_nonempty
    (fun k hk i _ ↦ hf_nonneg k hk i) fun k hk l hl ↦ (hmono k hk l hl).monovaryOn _

end ExpectChebyshevFamily

namespace Finset

section MonotoneUpperCut

/-- **Monotone Upper-Cut Sum Inequality**: for `s ⊆ t` in a preorder `ι` satisfying
`∀ x ∈ t, x ∉ s → ∀ y ∈ s, x ≤ y` and `f : ι → M` monotone on `t`,
`#s • ∑ x ∈ t, f x ≤ #t • ∑ x ∈ s, f x`. -/
theorem card_nsmul_sum_le_card_nsmul_sum_of_monotoneOn {ι M : Type*} [Preorder ι]
    [AddCommMonoid M] [Preorder M] [AddLeftMono M] {s t : Finset ι} (hst : s ⊆ t)
    (hcut : ∀ x ∈ t, x ∉ s → ∀ y ∈ s, x ≤ y) {f : ι → M} (hf : MonotoneOn f (t : Set ι)) :
    #s • ∑ x ∈ t, f x ≤ #t • ∑ x ∈ s, f x := by
  classical
  have hcross : #s • ∑ x ∈ t \ s, f x ≤ #(t \ s) • ∑ y ∈ s, f y := by
    calc
      #s • ∑ x ∈ t \ s, f x = ∑ x ∈ t \ s, ∑ _ ∈ s, f x := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_const _).symm
      _ ≤ ∑ x ∈ t \ s, ∑ y ∈ s, f y :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ by
          rw [Finset.mem_sdiff] at hx
          exact hf hx.1 (hst hy) (hcut x hx.1 hx.2 y hy)
      _ = ∑ y ∈ s, ∑ _ ∈ t \ s, f y := Finset.sum_comm
      _ = #(t \ s) • ∑ y ∈ s, f y := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_const _
  calc
    #s • ∑ x ∈ t, f x = #s • (∑ x ∈ t \ s, f x + ∑ y ∈ s, f y) := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hst]
    _ = #s • ∑ x ∈ t \ s, f x + #s • ∑ y ∈ s, f y := smul_add _ _ _
    _ ≤ #(t \ s) • ∑ y ∈ s, f y + #s • ∑ y ∈ s, f y := add_le_add_left hcross _
    _ = (#(t \ s) + #s) • ∑ y ∈ s, f y := (add_nsmul _ _ _).symm
    _ = #t • ∑ y ∈ s, f y := by rw [Finset.card_sdiff_add_card_eq_card hst]

/-- **Antitone Upper-Cut Sum Inequality**: for `s ⊆ t` in a preorder `ι` satisfying
`∀ x ∈ t, x ∉ s → ∀ y ∈ s, x ≤ y` and `f : ι → M` antitone on `t`,
`#t • ∑ x ∈ s, f x ≤ #s • ∑ x ∈ t, f x`. -/
theorem card_nsmul_sum_le_card_nsmul_sum_of_antitoneOn {ι M : Type*} [Preorder ι]
    [AddCommMonoid M] [Preorder M] [AddLeftMono M] {s t : Finset ι} (hst : s ⊆ t)
    (hcut : ∀ x ∈ t, x ∉ s → ∀ y ∈ s, x ≤ y) {f : ι → M} (hf : AntitoneOn f (t : Set ι)) :
    #t • ∑ x ∈ s, f x ≤ #s • ∑ x ∈ t, f x :=
  card_nsmul_sum_le_card_nsmul_sum_of_monotoneOn (M := Mᵒᵈ) hst hcut hf.dual_right

/-- **Monotone Upper-Cut Expectation Inequality**: for nonempty `s ⊆ t` satisfying the upper-cut
condition and `f` monotone on `t`, `𝔼 x ∈ t, f x ≤ 𝔼 x ∈ s, f x`. -/
theorem expect_le_expect_of_monotoneOn {ι M : Type*} [Preorder ι] [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] [Module ℚ≥0 M] [PosSMulMono ℚ≥0 M]
    {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t)
    (hcut : ∀ x ∈ t, x ∉ s → ∀ y ∈ s, x ≤ y) {f : ι → M} (hf : MonotoneOn f (t : Set ι)) :
    𝔼 x ∈ t, f x ≤ 𝔼 x ∈ s, f x := by
  have hs_ne : (#s : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have ht_ne : (#t : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (hs.mono hst).card_ne_zero
  have hnsmul := card_nsmul_sum_le_card_nsmul_sum_of_monotoneOn hst hcut hf
  rw [← Nat.cast_smul_eq_nsmul ℚ≥0, ← Nat.cast_smul_eq_nsmul ℚ≥0] at hnsmul
  have hscale : ((#s : ℚ≥0)⁻¹ * (#t : ℚ≥0)⁻¹) • (#s : ℚ≥0) • ∑ x ∈ t, f x ≤
      ((#s : ℚ≥0)⁻¹ * (#t : ℚ≥0)⁻¹) • (#t : ℚ≥0) • ∑ x ∈ s, f x :=
    smul_le_smul_of_nonneg_left hnsmul (by positivity)
  have hlhs : ((#s : ℚ≥0)⁻¹ * (#t : ℚ≥0)⁻¹) • (#s : ℚ≥0) • ∑ x ∈ t, f x = 𝔼 x ∈ t, f x := by
    rw [smul_smul, mul_right_comm, inv_mul_cancel₀ hs_ne, one_mul, Finset.expect]
  have hrhs : ((#s : ℚ≥0)⁻¹ * (#t : ℚ≥0)⁻¹) • (#t : ℚ≥0) • ∑ x ∈ s, f x = 𝔼 x ∈ s, f x := by
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ ht_ne, mul_one, Finset.expect]
  rwa [hlhs, hrhs] at hscale

/-- **Antitone Upper-Cut Expectation Inequality**: for nonempty `s ⊆ t` satisfying the upper-cut
condition and `f` antitone on `t`, `𝔼 x ∈ s, f x ≤ 𝔼 x ∈ t, f x`. -/
theorem expect_le_expect_of_antitoneOn {ι M : Type*} [Preorder ι] [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] [Module ℚ≥0 M] [PosSMulMono ℚ≥0 M]
    {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t)
    (hcut : ∀ x ∈ t, x ∉ s → ∀ y ∈ s, x ≤ y) {f : ι → M} (hf : AntitoneOn f (t : Set ι)) :
    𝔼 x ∈ s, f x ≤ 𝔼 x ∈ t, f x :=
  expect_le_expect_of_monotoneOn (M := Mᵒᵈ) hs hst hcut hf.dual_right

end MonotoneUpperCut

section IocSpecializations

private lemma ioc_subset_and_cut {K m n : ℕ} (hKm : K ≤ m) :
    Finset.Ioc m n ⊆ Finset.Ioc K n ∧
      ∀ x ∈ Finset.Ioc K n, x ∉ Finset.Ioc m n → ∀ y ∈ Finset.Ioc m n, x ≤ y := by
  refine ⟨Finset.Ioc_subset_Ioc_left hKm, fun x hx hnot y hy ↦ ?_⟩
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hx hnot hy
  rcases hnot with hxm | hnx
  · exact hxm.trans hy.1.le
  · exact absurd hx.2 hnx.not_ge

/-- Monotone tail-sum inequality `(n - m) • ∑ k ∈ Ioc K n, f k ≤ (n - K) • ∑ k ∈ Ioc m n, f k`. -/
theorem sub_nsmul_sum_Ioc_le_sub_nsmul_sum_Ioc {M : Type*} [AddCommMonoid M] [Preorder M]
    [AddLeftMono M] {K m n : ℕ} (hKm : K ≤ m) {f : ℕ → M}
    (hf : MonotoneOn f (Finset.Ioc K n : Set ℕ)) :
    (n - m) • ∑ k ∈ Finset.Ioc K n, f k ≤ (n - K) • ∑ k ∈ Finset.Ioc m n, f k := by
  obtain ⟨hsub, hcut⟩ := ioc_subset_and_cut (n := n) hKm
  simpa only [Nat.card_Ioc] using card_nsmul_sum_le_card_nsmul_sum_of_monotoneOn hsub hcut hf

/-- Cleared-denominator monotone tail-average inequality over a preordered ring (`K ≤ m ≤ n`). -/
theorem sub_mul_sum_Ioc_le_sub_mul_sum_Ioc {R : Type*} [Ring R] [Preorder R] [AddLeftMono R]
    {K m n : ℕ} (hKm : K ≤ m) (hmn : m ≤ n) {f : ℕ → R}
    (hf : MonotoneOn f (Finset.Ioc K n : Set ℕ)) :
    ((n : R) - (m : R)) * ∑ k ∈ Finset.Ioc K n, f k ≤
      ((n : R) - (K : R)) * ∑ k ∈ Finset.Ioc m n, f k := by
  have h := sub_nsmul_sum_Ioc_le_sub_nsmul_sum_Ioc hKm hf
  rwa [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hmn, Nat.cast_sub (hKm.trans hmn)] at h

/-- Quotient monotone tail-average inequality on `Ioc K n` over a linearly ordered field. -/
theorem div_mul_sum_Ioc_le_sum_Ioc {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {K m n : ℕ} (hKm : K ≤ m) (hmn : m ≤ n) (hKn : K < n) {f : ℕ → F}
    (hf : MonotoneOn f (Finset.Ioc K n : Set ℕ)) :
    ((n : F) - (m : F)) / ((n : F) - (K : F)) * ∑ k ∈ Finset.Ioc K n, f k ≤
      ∑ k ∈ Finset.Ioc m n, f k := by
  have hpos : 0 < (n : F) - (K : F) := sub_pos.mpr (Nat.cast_lt.mpr hKn)
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (∑ k ∈ Finset.Ioc m n, f k)]
  exact sub_mul_sum_Ioc_le_sub_mul_sum_Ioc hKm hmn hf

/-- Expectation monotone tail-average inequality on `Ioc K n` and `Ioc m n` (`K ≤ m < n`). -/
theorem expect_Ioc_le_expect_Ioc_of_monotoneOn {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] [Module ℚ≥0 M] [PosSMulMono ℚ≥0 M] {K m n : ℕ} (hKm : K ≤ m)
    (hmn : m < n) {f : ℕ → M} (hf : MonotoneOn f (Finset.Ioc K n : Set ℕ)) :
    𝔼 k ∈ Finset.Ioc K n, f k ≤ 𝔼 k ∈ Finset.Ioc m n, f k := by
  obtain ⟨hsub, hcut⟩ := ioc_subset_and_cut (n := n) hKm
  exact expect_le_expect_of_monotoneOn (Finset.nonempty_Ioc.mpr hmn) hsub hcut hf

/-- Twice the sum of `k` over `(K, n] ∩ ℕ` equals `(n - K) * (n + K + 1)` whenever `K ≤ n`. -/
theorem two_mul_sum_Ioc_eq {K n : ℕ} (hKn : K ≤ n) :
    2 * ∑ k ∈ Finset.Ioc K n, k = (n - K) * (n + K + 1) := by
  induction n, hKn using Nat.le_induction with
  | base => simp
  | succ r hKr ih =>
    rw [Finset.sum_Ioc_succ_top hKr, mul_add, ih]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKr
    rw [Nat.add_sub_cancel_left, add_assoc K d 1, Nat.add_sub_cancel_left]
    ring

/-- Over a linearly ordered field `F`, `∑ k ∈ Ioc K n, (k : F) = (n - K) * (n + K + 1) / 2` for
`K ≤ n`. -/
theorem sum_Ioc_natCast_eq {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {K n : ℕ} (hKn : K ≤ n) :
    ∑ k ∈ Finset.Ioc K n, (k : F) = ((n : F) - (K : F)) * ((n : F) + (K : F) + 1) / 2 := by
  have hnat : ((2 * ∑ k ∈ Finset.Ioc K n, k : ℕ) : F) = (((n - K) * (n + K + 1) : ℕ) : F) :=
    congrArg Nat.cast (two_mul_sum_Ioc_eq hKn)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hKn] at hnat
  push_cast at hnat
  exact eq_div_of_mul_eq two_ne_zero (by rw [mul_comm]; exact hnat)

/-- Discrete Chebyshev weighted lower bound on `Ioc K n` over a linearly ordered field `F`. -/
theorem half_add_one_mul_sum_Ioc_le_sum_Ioc_natCast_mul {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {K n : ℕ} {f : ℕ → F}
    (hf : MonotoneOn f (Finset.Ioc K n : Set ℕ)) :
    ((n : F) + (K : F) + 1) / 2 * ∑ k ∈ Finset.Ioc K n, f k ≤
      ∑ k ∈ Finset.Ioc K n, (k : F) * f k := by
  rcases le_or_gt n K with hnK | hKn
  · simp [Finset.Ioc_eq_empty_of_le hnK]
  · have hmono_id : MonotoneOn (fun k : ℕ ↦ (k : F)) (Finset.Ioc K n : Set ℕ) :=
      fun _ _ _ _ h ↦ Nat.cast_le.mpr h
    have hcheb := (hmono_id.monovaryOn hf).sum_mul_sum_le_card_mul_sum
    rw [Nat.card_Ioc, Nat.cast_sub hKn.le, sum_Ioc_natCast_eq hKn.le] at hcheb
    have hpos : 0 < (n : F) - (K : F) := sub_pos.mpr (Nat.cast_lt.mpr hKn)
    have hrearrange :
        ((n : F) - (K : F)) * (((n : F) + (K : F) + 1) / 2 * ∑ k ∈ Finset.Ioc K n, f k) =
          (((n : F) - (K : F)) * ((n : F) + (K : F) + 1) / 2) * ∑ k ∈ Finset.Ioc K n, f k := by
      ring
    exact le_of_mul_le_mul_left (hrearrange.trans_le hcheb) hpos

end IocSpecializations

end Finset
