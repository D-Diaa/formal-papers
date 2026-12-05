/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Nat.Choose.Lucas

/-!
# Hasse--Schmidt Leibniz Partitions, Uniform Tuples, and Prime-Power Binomial Divisibility

This module develops the combinatorial and algebraic Hasse--Schmidt Leibniz expansion for products
`h * Q ^ n` over arbitrary commutative semirings, together with extremal uniform partitions and
Lucas prime-power binomial divisibility bridges for abstract and limit key polynomials.

## Main definitions

* `PaperLib.Polynomial.IsHasseLeibnizPartition`, `PaperLib.Polynomial.HasseLeibnizPartition`,
  `PaperLib.Polynomial.hasseLeibnizFinset`: the predicate, bundled carrier structure, and finite
  carrier set of Hasse--Schmidt Leibniz partitions `𝒮_{b, n}` indexing tuples
  `γ = (b₀, [b₁, …, bᵣ])` with `r ≤ n`, `0 < b₁ ≤ ⋯ ≤ bᵣ`, and `b₀ + b₁ + ⋯ + bᵣ = b`.
* `PaperLib.Polynomial.symToHasseLeibnizPartition`,
  `PaperLib.Polynomial.HasseLeibnizPartition.toSym`: bijection between `𝒮_{b, n}` and symmetric
  `n`-tuples in `Sym ℕ n` with sum at most `b`.
* `PaperLib.Polynomial.HasseLeibnizPartition.multinomialCoeff`: the Leibniz multinomial coefficient
  `C(γ) = n.choose γ.len * (γ.posOrders : Multiset ℕ).countPerms`.
* `PaperLib.Polynomial.HasseLeibnizPartition.termPoly`: the elementary polynomial Leibniz term
  `hasseDeriv γ.b0 h * (γ.posOrders.map fun k ↦ hasseDeriv k Q).prod * Q ^ (n - γ.len)`.
* `PaperLib.Polynomial.HasseLeibnizPartition.uniform`: the extremal uniform partition
  `(0, [bM, …, bM])` with `b / bM` copies of `bM`.

## Main results

* `PaperLib.Polynomial.HasseLeibnizPartition.multinomialCoeff_mul_factorial_eq`,
  `PaperLib.Polynomial.HasseLeibnizPartition.dvd_multinomialCoeff_of_dvd_choose`,
  `PaperLib.Polynomial.HasseLeibnizPartition.multinomialCoeff_eq_choose_iff`: cleared-denominator
  factorial formula and binomial divisibility characterization for `C(γ)`.
* `PaperLib.Polynomial.hasseDeriv_mul_pow_eq_sum_hasseLeibnizFinset`,
  `PaperLib.Polynomial.hasseDeriv_mul_pow_eq_sum_hasseLeibnizFinset_nsmul`: the generalized
  Hasse--Schmidt Leibniz formula for `hasseDeriv b (h * Q ^ n)` over any commutative semiring.
* `PaperLib.Polynomial.HasseLeibnizPartition.div_le_len_of_lt`,
  `PaperLib.Polynomial.HasseLeibnizPartition.div_le_len`,
  `PaperLib.Polynomial.HasseLeibnizPartition.len_eq_div_iff_eq_uniform`,
  `PaperLib.Polynomial.HasseLeibnizPartition.div_lt_len_of_ne_uniform`: support-length lower bounds
  and uniqueness of the uniform partition.
* `PaperLib.Nat.Prime.choose_pow_mul_modEq`,
  `PaperLib.Nat.Prime.not_dvd_choose_pow_of_not_dvd`,
  `PaperLib.Nat.Prime.not_dvd_choose_ordProj`, `PaperLib.Nat.ordProj_lt_of_not_pow`,
  `PaperLib.Polynomial.HasseLeibnizPartition.dvd_multinomialCoeff_of_prime_pow`: Lucas congruence
  and prime-power binomial/multinomial divisibility bridges.

## References

* S. Mac Lane, *A construction for absolute values in polynomial rings*, Trans. Amer. Math. Soc.
  40 (1936), 363–395, DOI: `10.1090/s0002-9947-1936-1501879-8`.
* M. Vaquié, *Extension d'une valuation*, Trans. Amer. Math. Soc. 359 (2007), 3439–3481,
  DOI: `10.1090/s0002-9947-07-04184-0`.
* J. Novacoski and M. Spivakovsky, *Key polynomials and pseudo-convergent sequences*, J. Algebra
  495 (2018), 199–219, DOI: `10.1016/j.jalgebra.2017.11.006`.
* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN: `3-540-64243-9`.

## Tags

Hasse-Schmidt derivative, Leibniz rule, key polynomial, multinomial coefficient, Lucas congruence
-/

public section

open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### 1. Hasse--Schmidt Leibniz Partitions -/

/-- A pair `γ = (b₀, bs) : ℕ × List ℕ` is a Hasse--Schmidt Leibniz partition for total derivative
order `b` and exponent `n` if `bs.length ≤ n`, every entry of `bs` is strictly positive, `bs` is
nondecreasing (`bs.Pairwise (· ≤ ·)`), and `b₀ + bs.sum = b`. -/
@[expose]
def IsHasseLeibnizPartition (b n : ℕ) (γ : ℕ × List ℕ) : Prop :=
  γ.2.length ≤ n ∧ (∀ x ∈ γ.2, 0 < x) ∧ γ.2.Pairwise (· ≤ ·) ∧ γ.1 + γ.2.sum = b

/-- Definitional unfolding of `IsHasseLeibnizPartition`. -/
theorem isHasseLeibnizPartition_def (b n : ℕ) (γ : ℕ × List ℕ) :
    IsHasseLeibnizPartition b n γ =
      (γ.2.length ≤ n ∧ (∀ x ∈ γ.2, 0 < x) ∧ γ.2.Pairwise (· ≤ ·) ∧ γ.1 + γ.2.sum = b) := rfl

/-- Characterization of `IsHasseLeibnizPartition b n γ` in terms of its four defining invariants. -/
@[grind =]
theorem isHasseLeibnizPartition_iff {b n : ℕ} {γ : ℕ × List ℕ} :
    IsHasseLeibnizPartition b n γ ↔
      γ.2.length ≤ n ∧ (∀ x ∈ γ.2, 0 < x) ∧ γ.2.Pairwise (· ≤ ·) ∧ γ.1 + γ.2.sum = b := Iff.rfl

/-- Decidability of `IsHasseLeibnizPartition b n γ`. -/
instance instDecidableIsHasseLeibnizPartition (b n : ℕ) (γ : ℕ × List ℕ) :
    Decidable (IsHasseLeibnizPartition b n γ) :=
  inferInstanceAs
    (Decidable (γ.2.length ≤ n ∧ (∀ x ∈ γ.2, 0 < x) ∧ γ.2.Pairwise (· ≤ ·) ∧ γ.1 + γ.2.sum = b))

/-- The carrier type `𝒮_{b, n}` of Hasse--Schmidt Leibniz partitions for total derivative order
`b` and exponent `n`. -/
@[ext]
structure HasseLeibnizPartition (b n : ℕ) : Type where
  /-- The derivative order `b₀` falling on the leading factor `h` in a partition `γ`. -/
  b0 : ℕ
  /-- The sorted list `[b₁, …, bᵣ]` of positive derivative orders falling on `Q` in `γ`. -/
  posOrders : List ℕ
  /-- The support length `posOrders.length` is at most `n`. -/
  len_le' : posOrders.length ≤ n
  /-- Every entry of `posOrders` is strictly positive. -/
  pos_mem : ∀ x ∈ posOrders, 0 < x
  /-- The list `posOrders` is nondecreasing. -/
  sorted : posOrders.Pairwise (· ≤ ·)
  /-- The sum `b0 + posOrders.sum` equals `b`. -/
  sum_eq : b0 + posOrders.sum = b

/-- Decidable equality on `HasseLeibnizPartition b n`. -/
instance instDecidableEqHasseLeibnizPartition (b n : ℕ) :
    DecidableEq (HasseLeibnizPartition b n) :=
  fun x y ↦ decidable_of_iff (x.b0 = y.b0 ∧ x.posOrders = y.posOrders)
    HasseLeibnizPartition.ext_iff.symm

namespace HasseLeibnizPartition

section Basic

variable {b n : ℕ}

/-- The support length `r = γ.posOrders.length` of a partition `γ`. -/
@[expose]
def len (γ : HasseLeibnizPartition b n) : ℕ := γ.posOrders.length

/-- Unfolding lemma for `HasseLeibnizPartition.len`. -/
@[grind =]
theorem len_def (γ : HasseLeibnizPartition b n) : γ.len = γ.posOrders.length := rfl

/-- Construct a `HasseLeibnizPartition b n` from components `b₀`, `posOrders`, and invariants. -/
@[expose]
def mk' (b0 : ℕ) (posOrders : List ℕ) (len_le : posOrders.length ≤ n)
    (pos_mem : ∀ x ∈ posOrders, 0 < x) (sorted : posOrders.Pairwise (· ≤ ·))
    (sum_eq : b0 + posOrders.sum = b) : HasseLeibnizPartition b n :=
  ⟨b0, posOrders, len_le, pos_mem, sorted, sum_eq⟩

/-- Projection `b0` of `HasseLeibnizPartition.mk'`. -/
@[simp, grind =]
theorem mk'_b0 (b0 : ℕ) (posOrders : List ℕ) (hlen : posOrders.length ≤ n)
    (hpos : ∀ x ∈ posOrders, 0 < x) (hsort : posOrders.Pairwise (· ≤ ·))
    (hsum : b0 + posOrders.sum = b) : (mk' b0 posOrders hlen hpos hsort hsum).b0 = b0 := rfl

/-- Projection `posOrders` of `HasseLeibnizPartition.mk'`. -/
@[simp, grind =]
theorem mk'_posOrders (b0 : ℕ) (posOrders : List ℕ) (hlen : posOrders.length ≤ n)
    (hpos : ∀ x ∈ posOrders, 0 < x) (hsort : posOrders.Pairwise (· ≤ ·))
    (hsum : b0 + posOrders.sum = b) :
    (mk' b0 posOrders hlen hpos hsort hsum).posOrders = posOrders := rfl

/-- The support length of `γ : HasseLeibnizPartition b n` is at most `n`. -/
theorem len_le (γ : HasseLeibnizPartition b n) : γ.len ≤ n := γ.len_le'

/-- The leading derivative order `γ.b0` is at most `b`. -/
theorem b0_le (γ : HasseLeibnizPartition b n) : γ.b0 ≤ b := Nat.le.intro γ.sum_eq

/-- The sum of positive derivative orders `γ.posOrders.sum` is at most `b`. -/
theorem posOrders_sum_le (γ : HasseLeibnizPartition b n) : γ.posOrders.sum ≤ b := by
  have h := γ.sum_eq; omega

private lemma length_le_sum_of_pos : ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum
  | [], _ => le_rfl
  | a :: tl, hpos => by
    simp only [List.length_cons, List.sum_cons]
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have htl : tl.length ≤ tl.sum :=
      length_le_sum_of_pos fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    omega

/-- The support length `γ.len` is at most `γ.posOrders.sum`. -/
theorem len_le_sum (γ : HasseLeibnizPartition b n) : γ.len ≤ γ.posOrders.sum :=
  length_le_sum_of_pos γ.pos_mem

/-- The support length `γ.len` is at most `b`. -/
theorem len_le_total (γ : HasseLeibnizPartition b n) : γ.len ≤ b :=
  γ.len_le_sum.trans γ.posOrders_sum_le

/-- The trivial Hasse--Schmidt Leibniz partition `(b, [])` with empty `posOrders`. -/
@[expose]
def trivial (b n : ℕ) : HasseLeibnizPartition b n :=
  mk' b [] (Nat.zero_le n) (by simp) List.Pairwise.nil (by simp)

@[simp, grind =] theorem trivial_b0 (b n : ℕ) : (trivial b n).b0 = b := rfl

@[simp, grind =] theorem trivial_posOrders (b n : ℕ) : (trivial b n).posOrders = [] := rfl

@[simp, grind =] theorem trivial_len (b n : ℕ) : (trivial b n).len = 0 := rfl

/-- `HasseLeibnizPartition b n` is always inhabited by `trivial b n`. -/
instance instInhabited (b n : ℕ) : Inhabited (HasseLeibnizPartition b n) := ⟨trivial b n⟩

end Basic
end HasseLeibnizPartition

/-! ### 2. Finite Enumeration via `Sym ℕ n` -/

private lemma list_sort_coe_eq_self {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (l : Multiset ℕ).sort (· ≤ ·) = l :=
  (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise'
    (Multiset.pairwise_sort _ (· ≤ ·)) hl

/-- Map a symmetric `n`-tuple `k : Sym ℕ n` with `k.1.sum ≤ b` to the corresponding
Hasse--Schmidt Leibniz partition `(b - k.1.sum, sort (filter (0 < ·) k.1))`. -/
@[expose]
def symToHasseLeibnizPartition {b n : ℕ} (k : Sym ℕ n) (hk : k.1.sum ≤ b) :
    HasseLeibnizPartition b n := by
  refine HasseLeibnizPartition.mk' (b - k.1.sum) ((k.1.filter (0 < ·)).sort (· ≤ ·)) ?_ ?_
    (Multiset.pairwise_sort _ (· ≤ ·)) ?_
  · rw [Multiset.length_sort]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq k.2
  · intro x hx
    rw [Multiset.mem_sort, Multiset.mem_filter] at hx; exact hx.2
  · have hsum_filt : (k.1.filter (0 < ·)).sum = k.1.sum := by
      have hzero : (k.1.filter (fun x ↦ ¬ 0 < x)).sum = 0 :=
        Multiset.sum_eq_zero fun x hx ↦ by rw [Multiset.mem_filter] at hx; omega
      have h1 := congr_arg Multiset.sum (Multiset.filter_add_not (0 < ·) k.1)
      rw [Multiset.sum_add, hzero, add_zero] at h1; exact h1
    rw [← Multiset.sum_coe, Multiset.sort_eq, hsum_filt]; exact Nat.sub_add_cancel hk

@[simp]
theorem symToHasseLeibnizPartition_b0 {b n : ℕ} (k : Sym ℕ n) (hk : k.1.sum ≤ b) :
    (symToHasseLeibnizPartition k hk).b0 = b - k.1.sum := rfl

@[simp]
theorem symToHasseLeibnizPartition_posOrders {b n : ℕ} (k : Sym ℕ n) (hk : k.1.sum ≤ b) :
    (symToHasseLeibnizPartition k hk).posOrders = (k.1.filter (0 < ·)).sort (· ≤ ·) := rfl

/-- Convert a Hasse--Schmidt Leibniz partition `γ : HasseLeibnizPartition b n` to the symmetric
`n`-tuple obtained by padding `γ.posOrders` with `n - γ.len` zeros. -/
@[expose]
def HasseLeibnizPartition.toSym {b n : ℕ} (γ : HasseLeibnizPartition b n) : Sym ℕ n :=
  ⟨(γ.posOrders : Multiset ℕ) + Multiset.replicate (n - γ.len) 0, by
    rw [Multiset.card_add, Multiset.coe_card, Multiset.card_replicate, ← len_def]
    exact Nat.add_sub_of_le γ.len_le⟩

/-- Underlying multiset representation of `γ.toSym`. -/
theorem HasseLeibnizPartition.toSym_val {b n : ℕ} (γ : HasseLeibnizPartition b n) :
    γ.toSym.1 = (γ.posOrders : Multiset ℕ) + Multiset.replicate (n - γ.len) 0 := rfl

/-- Every partition `γ` maps into `(Finset.range (b + 1)).sym n` under `toSym`. -/
theorem HasseLeibnizPartition.toSym_mem_sym_range {b n : ℕ} (γ : HasseLeibnizPartition b n) :
    γ.toSym ∈ (Finset.range (b + 1)).sym n := by
  rw [Finset.mem_sym_iff]
  intro x hx
  have hx' : x ∈ γ.toSym.1 := Sym.mem_coe.mpr hx
  rw [toSym_val, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_replicate] at hx'
  rw [Finset.mem_range]
  rcases hx' with hx' | ⟨_, rfl⟩
  · have hle : x ≤ γ.posOrders.sum := List.le_sum_of_mem hx'
    have hsum := γ.posOrders_sum_le
    omega
  · omega

/-- The sum of entries in `γ.toSym` is at most `b`. -/
theorem HasseLeibnizPartition.toSym_sum_le {b n : ℕ} (γ : HasseLeibnizPartition b n) :
    γ.toSym.1.sum ≤ b := by
  rw [toSym_val, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, nsmul_zero, add_zero]
  exact γ.posOrders_sum_le

/-- `symToHasseLeibnizPartition` is left-inverse to `HasseLeibnizPartition.toSym`. -/
theorem symToHasseLeibnizPartition_toSym {b n : ℕ} (γ : HasseLeibnizPartition b n) :
    symToHasseLeibnizPartition γ.toSym γ.toSym_sum_le = γ := by
  have hsum : γ.toSym.1.sum = γ.posOrders.sum := by
    rw [HasseLeibnizPartition.toSym_val, Multiset.sum_add, Multiset.sum_coe,
      Multiset.sum_replicate, nsmul_zero, add_zero]
  ext
  · rw [symToHasseLeibnizPartition_b0, hsum]; have hγ := γ.sum_eq; omega
  · rw [symToHasseLeibnizPartition_posOrders, HasseLeibnizPartition.toSym_val, Multiset.filter_add]
    have hpos : Multiset.filter (0 < ·) (γ.posOrders : Multiset ℕ) = γ.posOrders :=
      Multiset.filter_eq_self.mpr fun x hx ↦ γ.pos_mem x (Multiset.mem_coe.mp hx)
    have hzero : Multiset.filter (0 < ·) (Multiset.replicate (n - γ.len) 0) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [Multiset.mem_replicate] at hx; omega
    rw [hpos, hzero, add_zero, list_sort_coe_eq_self γ.sorted]

/-- `HasseLeibnizPartition.toSym` is left-inverse to `symToHasseLeibnizPartition`. -/
theorem toSym_symToHasseLeibnizPartition {b n : ℕ} (k : Sym ℕ n) (hk : k.1.sum ≤ b) :
    (symToHasseLeibnizPartition k hk).toSym = k := by
  apply Sym.ext
  change (symToHasseLeibnizPartition k hk).toSym.1 = k.1
  rw [HasseLeibnizPartition.toSym_val, HasseLeibnizPartition.len_def,
    symToHasseLeibnizPartition_posOrders, Multiset.sort_eq, Multiset.length_sort]
  have hsplit := Multiset.filter_add_not (0 < ·) k.1
  have hzero_eq : k.1.filter (fun x ↦ ¬ 0 < x) =
      Multiset.replicate (n - (k.1.filter (0 < ·)).card) 0 := by
    have hcard : (k.1.filter (fun x ↦ ¬ 0 < x)).card = n - (k.1.filter (0 < ·)).card := by
      have hc := congr_arg Multiset.card hsplit
      rw [Multiset.card_add, k.2] at hc; omega
    rw [← hcard]
    exact Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ by rw [Multiset.mem_filter] at hx; omega⟩
  rw [← hzero_eq, hsplit]

/-- The finite set `𝒮_{b, n}` of all Hasse--Schmidt Leibniz partitions for total derivative order
`b` and exponent `n`. -/
@[expose]
def hasseLeibnizFinset (b n : ℕ) : Finset (HasseLeibnizPartition b n) :=
  (((Finset.range (b + 1)).sym n).filter fun k ↦ k.1.sum ≤ b).attach.image fun ⟨k, hk⟩ ↦
    symToHasseLeibnizPartition k (Finset.mem_filter.mp hk).2

@[simp]
theorem mem_hasseLeibnizFinset {b n : ℕ} (γ : HasseLeibnizPartition b n) :
    γ ∈ hasseLeibnizFinset b n := by
  rw [hasseLeibnizFinset, Finset.mem_image]
  exact ⟨⟨γ.toSym, Finset.mem_filter.mpr ⟨γ.toSym_mem_sym_range, γ.toSym_sum_le⟩⟩,
    Finset.mem_attach _ _, symToHasseLeibnizPartition_toSym γ⟩

/-- Finite type instance on `HasseLeibnizPartition b n` backed by `hasseLeibnizFinset b n`. -/
instance instFintypeHasseLeibnizPartition (b n : ℕ) : Fintype (HasseLeibnizPartition b n) :=
  ⟨hasseLeibnizFinset b n, mem_hasseLeibnizFinset⟩

@[simp]
theorem univ_eq_hasseLeibnizFinset (b n : ℕ) :
    (Finset.univ : Finset (HasseLeibnizPartition b n)) = hasseLeibnizFinset b n := rfl

/-! ### 3. Multinomial Coefficients and Factorial Identities -/

namespace HasseLeibnizPartition

section Multinomial

variable {b n : ℕ}

/-- The Leibniz multinomial coefficient
`C(γ) = n.choose γ.len * (γ.posOrders : Multiset ℕ).countPerms`
`= n! / ((n - r)! * ∏ x ∈ γ.posOrders.toFinset, (γ.posOrders.count x)!)`
associated to `γ : HasseLeibnizPartition b n`. -/
@[expose]
noncomputable def multinomialCoeff (γ : HasseLeibnizPartition b n) : ℕ :=
  n.choose γ.len * (γ.posOrders : Multiset ℕ).countPerms

/-- Explicit factorization `C(γ) = n.choose γ.len * (γ.posOrders : Multiset ℕ).countPerms`. -/
theorem multinomialCoeff_eq_choose_mul (γ : HasseLeibnizPartition b n) :
    γ.multinomialCoeff = n.choose γ.len * (γ.posOrders : Multiset ℕ).countPerms := rfl

/-- The binomial coefficient `n.choose γ.len` divides `γ.multinomialCoeff`. -/
theorem choose_len_dvd_multinomialCoeff (γ : HasseLeibnizPartition b n) :
    n.choose γ.len ∣ γ.multinomialCoeff := dvd_mul_right _ _

/-- Any divisor `d` of `n.choose γ.len` also divides `γ.multinomialCoeff`. -/
theorem dvd_multinomialCoeff_of_dvd_choose {d : ℕ} {γ : HasseLeibnizPartition b n}
    (hd : d ∣ n.choose γ.len) : d ∣ γ.multinomialCoeff :=
  hd.trans γ.choose_len_dvd_multinomialCoeff

private lemma countPerms_coe_mul_prod_factorial (l : List ℕ) :
    (l : Multiset ℕ).countPerms *
      (∏ x ∈ l.toFinset, (l.count x).factorial) = l.length.factorial := by
  have hsupp : (l : Multiset ℕ).toFinsupp.support = l.toFinset := by ext x; simp
  have hsum : ∑ x ∈ (l : Multiset ℕ).toFinsupp.support, (l : Multiset ℕ).toFinsupp x =
      l.length := by
    have h1 := Multiset.sum_count_eq_card (s := l.toFinset) (m := (l : Multiset ℕ))
      (fun x hx ↦ List.mem_toFinset.mpr (Multiset.mem_coe.mp hx))
    rw [hsupp]
    simpa only [Multiset.toFinsupp_apply, Multiset.coe_card] using h1
  have hprod :
      (∏ x ∈ (l : Multiset ℕ).toFinsupp.support, ((l : Multiset ℕ).toFinsupp x).factorial) =
        ∏ x ∈ l.toFinset, (l.count x).factorial := by
    rw [hsupp]
    exact Finset.prod_congr rfl fun x _ ↦ by simp
  have hspec := Nat.multinomial_spec (l : Multiset ℕ).toFinsupp.support (l : Multiset ℕ).toFinsupp
  rw [← Finsupp.multinomial_eq] at hspec
  change (∏ i ∈ (l : Multiset ℕ).toFinsupp.support, ((l : Multiset ℕ).toFinsupp i).factorial) *
      (l : Multiset ℕ).countPerms = _ at hspec
  rw [hprod, hsum, mul_comm] at hspec
  exact hspec

/-- Cleared-denominator factorial identity for `γ.multinomialCoeff`:
`C(γ) * ((n - r)! * ∏ x ∈ γ.posOrders.toFinset, (γ.posOrders.count x)!) = n!`. -/
theorem multinomialCoeff_mul_factorial_eq (γ : HasseLeibnizPartition b n) :
    γ.multinomialCoeff *
        ((n - γ.len).factorial * ∏ x ∈ γ.posOrders.toFinset, (γ.posOrders.count x).factorial) =
      n.factorial := by
  rw [multinomialCoeff_eq_choose_mul]
  calc
    n.choose γ.len * (γ.posOrders : Multiset ℕ).countPerms *
        ((n - γ.len).factorial * ∏ x ∈ γ.posOrders.toFinset, (γ.posOrders.count x).factorial)
      = n.choose γ.len *
          ((γ.posOrders : Multiset ℕ).countPerms *
            ∏ x ∈ γ.posOrders.toFinset, (γ.posOrders.count x).factorial) *
          (n - γ.len).factorial := by ring
    _ = n.choose γ.len * γ.len.factorial * (n - γ.len).factorial := by
      rw [countPerms_coe_mul_prod_factorial, len_def]
    _ = n.factorial := Nat.choose_mul_factorial_mul_factorial γ.len_le

/-- Every Leibniz multinomial coefficient `γ.multinomialCoeff` is strictly positive. -/
theorem multinomialCoeff_pos (γ : HasseLeibnizPartition b n) : 0 < γ.multinomialCoeff := by
  by_contra h
  have hfac := γ.multinomialCoeff_mul_factorial_eq
  rw [Nat.eq_zero_of_not_pos h, zero_mul] at hfac
  exact Nat.factorial_ne_zero n hfac.symm

@[simp]
theorem trivial_multinomialCoeff (b n : ℕ) : (trivial b n).multinomialCoeff = 1 := by
  simp [multinomialCoeff_eq_choose_mul]

/-- The permutation count of `γ.toSym.1` equals `γ.multinomialCoeff`. -/
theorem countPerms_toSym_eq_multinomialCoeff (γ : HasseLeibnizPartition b n) :
    γ.toSym.1.countPerms = γ.multinomialCoeff := by
  rw [multinomialCoeff_eq_choose_mul]
  have h0_not_mem : (0 : ℕ) ∉ (γ.posOrders : Multiset ℕ) := fun h0 ↦ by
    have hpos := γ.pos_mem 0 (Multiset.mem_coe.mp h0); omega
  let s : Sym ℕ (n - (n - γ.len)) :=
    ⟨γ.posOrders, by rw [Multiset.coe_card, ← len_def, Nat.sub_sub_self γ.len_le]⟩
  have h0_not_s : (0 : ℕ) ∉ s := fun h0 ↦ h0_not_mem (Sym.mem_coe.mpr h0)
  let m : Fin (n + 1) := ⟨n - γ.len, Nat.lt_succ_of_le (Nat.sub_le n γ.len)⟩
  have hfill : Sym.fill (0 : ℕ) m s = γ.toSym := by
    apply Sym.ext
    change (Sym.fill (0 : ℕ) m s : Multiset ℕ) = γ.toSym.1
    rw [Sym.coe_fill, toSym_val]; rfl
  rw [← hfill, Sym.val_eq_coe, Sym.countPerms_coe_fill_of_notMem h0_not_s]
  change n.choose (n - γ.len) * (γ.posOrders : Multiset ℕ).countPerms =
    n.choose γ.len * (γ.posOrders : Multiset ℕ).countPerms
  rw [Nat.choose_symm γ.len_le]

private lemma two_le_choose_add_of_pos {a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    2 ≤ (a + c).choose a := by
  rcases a with _ | a; · omega
  rcases c with _ | c; · omega
  have h1 : a + 1 + (c + 1) = (a + c + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have hpos1 : 0 < (a + c + 1).choose a := Nat.choose_pos (by omega)
  have hpos2 : 0 < (a + c + 1).choose (a + 1) := Nat.choose_pos (by omega)
  change 2 ≤ (a + c + 1).choose a + (a + c + 1).choose (a + 1)
  omega

private lemma countPerms_eq_one_iff_all_eq (l : List ℕ) :
    (l : Multiset ℕ).countPerms = 1 ↔ ∀ x ∈ l, ∀ y ∈ l, x = y := by
  constructor
  · intro hc x hx y hy
    by_contra hxy
    have hx_pos : 0 < Multiset.count x (l : Multiset ℕ) := Multiset.count_pos.mpr (by simpa)
    have hy_pos : 0 < (Multiset.filter (x ≠ ·) (l : Multiset ℕ)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨y, Multiset.mem_filter.mpr ⟨by simpa, hxy⟩⟩
    have hcard : Multiset.card (l : Multiset ℕ) =
        Multiset.count x (l : Multiset ℕ) + (Multiset.filter (x ≠ ·) (l : Multiset ℕ)).card := by
      conv_lhs => rw [← Multiset.filter_add_not (x = ·) (l : Multiset ℕ)]
      rw [Multiset.card_add, Multiset.filter_eq, Multiset.card_replicate]
    have hfilter := Multiset.countPerms_filter_ne x (l : Multiset ℕ)
    rw [hc, hcard] at hfilter
    have hchoose_ge := two_le_choose_add_of_pos hx_pos hy_pos
    have hcp_pos : 0 < (Multiset.filter (x ≠ ·) (l : Multiset ℕ)).countPerms := by
      rw [Multiset.countPerms, Finsupp.multinomial_eq]; exact Nat.multinomial_pos _ _
    have hmul_ge := le_trans hchoose_ge (Nat.le_mul_of_pos_right _ hcp_pos)
    omega
  · intro hall
    have hfac := countPerms_coe_mul_prod_factorial l
    rcases l with _ | ⟨a, tl⟩
    · simp
    · have hrep : (a :: tl) = List.replicate (a :: tl).length a :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ hall x hx a List.mem_cons_self⟩
      have hto : (a :: tl).toFinset = {a} := by
        ext x
        simp only [List.mem_toFinset, Finset.mem_singleton]
        exact ⟨fun hx ↦ hall x hx a List.mem_cons_self, fun hxa ↦ hxa ▸ List.mem_cons_self⟩
      rw [hto, Finset.prod_singleton] at hfac
      have hcnt : (a :: tl).count a = (a :: tl).length := by
        conv_lhs => rw [hrep]
        simp
      rw [hcnt] at hfac
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (by simpa using hfac)

/-- For `γ : HasseLeibnizPartition b n`, equality `γ.multinomialCoeff = n.choose γ.len` holds if
and only if all entries of `γ.posOrders` are equal (which includes the empty case `γ.len = 0`). -/
theorem multinomialCoeff_eq_choose_iff (γ : HasseLeibnizPartition b n) :
    γ.multinomialCoeff = n.choose γ.len ↔ ∀ x ∈ γ.posOrders, ∀ y ∈ γ.posOrders, x = y := by
  rw [multinomialCoeff_eq_choose_mul, ← countPerms_eq_one_iff_all_eq]
  have hpos : 0 < n.choose γ.len := Nat.choose_pos γ.len_le
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hpos (by simpa using h), fun h ↦ by rw [h, mul_one]⟩

end Multinomial

/-! ### 4. Elementary Polynomial Leibniz Terms -/

section TermPoly

variable {R : Type*} [CommSemiring R] {b n : ℕ}

/-- The elementary polynomial Leibniz term
`T_γ(h, Q) = hasseDeriv γ.b0 h * (γ.posOrders.map fun k ↦ hasseDeriv k Q).prod * Q ^ (n - γ.len)`
associated to `γ : HasseLeibnizPartition b n` and polynomials `h Q : R[X]`. -/
@[expose]
noncomputable def termPoly (γ : HasseLeibnizPartition b n) (h Q : R[X]) : R[X] :=
  hasseDeriv γ.b0 h * (γ.posOrders.map fun k ↦ hasseDeriv k Q).prod * Q ^ (n - γ.len)

/-- Unfolding lemma for `HasseLeibnizPartition.termPoly`. -/
theorem termPoly_def (γ : HasseLeibnizPartition b n) (h Q : R[X]) :
    γ.termPoly h Q =
      hasseDeriv γ.b0 h * (γ.posOrders.map fun k ↦ hasseDeriv k Q).prod * Q ^ (n - γ.len) := rfl

@[simp]
theorem termPoly_zero_left (γ : HasseLeibnizPartition b n) (Q : R[X]) : γ.termPoly 0 Q = 0 := by
  simp [termPoly_def]

@[simp]
theorem trivial_termPoly (b n : ℕ) (h Q : R[X]) :
    (trivial b n).termPoly h Q = hasseDeriv b h * Q ^ n := by
  simp [termPoly_def]

end TermPoly

end HasseLeibnizPartition

/-! ### 5. Generalized Hasse--Schmidt Leibniz Formula for `h * Q ^ n` -/

section LeibnizFormula

variable {R : Type*} [CommSemiring R]

private noncomputable def hasseTaylorPoly (b : ℕ) (f : R[X]) : R[X][X] :=
  ∑ i ∈ Finset.range (b + 1), C (hasseDeriv i f) * X ^ i

private lemma coeff_hasseTaylorPoly_of_le (b : ℕ) (f : R[X]) {k : ℕ} (hk : k ≤ b) :
    (hasseTaylorPoly b f).coeff k = hasseDeriv k f := by
  rw [hasseTaylorPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (b + 1)) k fun i ↦ hasseDeriv i f]
  simp [Finset.mem_range, Nat.lt_succ_of_le hk]

private lemma coeff_hasseTaylorPoly_pow (b : ℕ) (Q : R[X]) :
    ∀ n k, k ≤ b → ((hasseTaylorPoly b Q) ^ n).coeff k = hasseDeriv k (Q ^ n)
  | 0, k, _ => by
    rw [pow_zero, pow_zero, coeff_one]
    rcases k with _ | k
    · simp
    · simp [hasseDeriv_apply_one (k + 1) (Nat.succ_pos k)]
  | n + 1, k, hk => by
    rw [pow_succ, pow_succ, coeff_mul, hasseDeriv_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_sum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    rw [coeff_hasseTaylorPoly_pow b Q n ij.1 (by omega),
      coeff_hasseTaylorPoly_of_le b Q (by omega)]

private lemma multiset_prod_map_C_mul_X_pow (m : Multiset ℕ) (Q : R[X]) :
    (m.map fun i ↦ C (hasseDeriv i Q) * (X : R[X][X]) ^ i).prod =
      C (m.map fun i ↦ hasseDeriv i Q).prod * X ^ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons,
      Multiset.sum_cons, map_mul, pow_add]
    ring

private lemma coeff_sym_term {n : ℕ} (j : ℕ) (k : Sym ℕ n) (Q : R[X]) :
    ((k.1.countPerms : R[X][X]) *
        (k.1.map fun i ↦ C (hasseDeriv i Q) * (X : R[X][X]) ^ i).prod).coeff j =
      if k.1.sum = j then (k.1.countPerms : R[X]) * (k.1.map fun i ↦ hasseDeriv i Q).prod
      else 0 := by
  rw [multiset_prod_map_C_mul_X_pow, ← mul_assoc, ← C_eq_natCast (R := R[X]), ← map_mul,
    coeff_C_mul_X_pow]
  exact if_congr eq_comm rfl rfl

private lemma prod_map_hasseDeriv_toSym {b n : ℕ} (γ : HasseLeibnizPartition b n) (Q : R[X]) :
    (γ.toSym.1.map fun i ↦ hasseDeriv i Q).prod =
      (γ.posOrders.map fun i ↦ hasseDeriv i Q).prod * Q ^ (n - γ.len) := by
  rw [HasseLeibnizPartition.toSym_val, Multiset.map_add, Multiset.prod_add,
    Multiset.map_coe, Multiset.prod_coe, Multiset.map_replicate, Multiset.prod_replicate,
    hasseDeriv_zero']

/-- **Generalized Hasse--Schmidt Leibniz Formula**:
over any commutative semiring `R`, for all `b n : ℕ` and `h Q : R[X]`,
`hasseDeriv b (h * Q ^ n) = ∑ γ ∈ hasseLeibnizFinset b n, γ.multinomialCoeff * γ.termPoly h Q`. -/
theorem hasseDeriv_mul_pow_eq_sum_hasseLeibnizFinset (b n : ℕ) (h Q : R[X]) :
    hasseDeriv b (h * Q ^ n) =
      ∑ γ ∈ hasseLeibnizFinset b n, (γ.multinomialCoeff : R[X]) * γ.termPoly h Q := by
  rw [hasseDeriv_mul]
  have hstep1 :
      ∑ ij ∈ Finset.antidiagonal b, hasseDeriv ij.1 h * hasseDeriv ij.2 (Q ^ n) =
        ∑ ij ∈ Finset.antidiagonal b, ∑ k ∈ (Finset.range (b + 1)).sym n,
          if k.1.sum = ij.2 then
            hasseDeriv ij.1 h * ((k.1.countPerms : R[X]) * (k.1.map fun i ↦ hasseDeriv i Q).prod)
          else 0 := by
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_le : ij.2 ≤ b := by have hsum := Finset.mem_antidiagonal.mp hij; omega
    rw [← coeff_hasseTaylorPoly_pow b Q n ij.2 hij_le, hasseTaylorPoly, Finset.sum_pow,
      finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_sym_term ij.2 k Q, mul_ite, mul_zero]
  rw [hstep1, Finset.sum_comm]
  have hstep2 :
      ∑ k ∈ (Finset.range (b + 1)).sym n, ∑ ij ∈ Finset.antidiagonal b,
          (if k.1.sum = ij.2 then
            hasseDeriv ij.1 h * ((k.1.countPerms : R[X]) * (k.1.map fun i ↦ hasseDeriv i Q).prod)
          else 0) =
        ∑ k ∈ ((Finset.range (b + 1)).sym n).filter (fun k ↦ k.1.sum ≤ b),
          hasseDeriv (b - k.1.sum) h *
            ((k.1.countPerms : R[X]) * (k.1.map fun i ↦ hasseDeriv i Q).prod) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hle : k.1.sum ≤ b
    · rw [ite_eq_left hle, Finset.sum_eq_single (b - k.1.sum, k.1.sum)]
      · simp
      · intro ij hij hne
        have hsum := Finset.mem_antidiagonal.mp hij
        have h2 : k.1.sum ≠ ij.2 := fun heq ↦ hne (Prod.ext (by omega) heq.symm)
        exact ite_eq_right h2
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hle)) hnot
    · rw [ite_eq_right hle]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hij
      exact ite_eq_right (by omega : k.1.sum ≠ ij.2)
  rw [hstep2]
  symm
  refine Finset.sum_bij (fun γ _ ↦ γ.toSym) ?_ ?_ ?_ ?_
  · intro γ _; exact Finset.mem_filter.mpr ⟨γ.toSym_mem_sym_range, γ.toSym_sum_le⟩
  · intro γ₁ _ γ₂ _ hsym
    rw [← symToHasseLeibnizPartition_toSym γ₁, ← symToHasseLeibnizPartition_toSym γ₂]; congr 1
  · intro k hk
    have hk_le : k.1.sum ≤ b := (Finset.mem_filter.mp hk).2
    exact ⟨symToHasseLeibnizPartition k hk_le, mem_hasseLeibnizFinset _,
      toSym_symToHasseLeibnizPartition k hk_le⟩
  · intro γ _
    have hsum : γ.toSym.1.sum = γ.posOrders.sum := by
      rw [HasseLeibnizPartition.toSym_val, Multiset.sum_add, Multiset.sum_coe,
        Multiset.sum_replicate, nsmul_zero, add_zero]
    have hb0 : b - γ.toSym.1.sum = γ.b0 := by rw [hsum]; have hγ := γ.sum_eq; omega
    rw [hb0, HasseLeibnizPartition.countPerms_toSym_eq_multinomialCoeff,
      prod_map_hasseDeriv_toSym, HasseLeibnizPartition.termPoly_def]
    ring

/-- Scalar-multiple (`•`) form of the generalized Hasse--Schmidt Leibniz formula over any
commutative semiring `R`. -/
theorem hasseDeriv_mul_pow_eq_sum_hasseLeibnizFinset_nsmul (b n : ℕ) (h Q : R[X]) :
    hasseDeriv b (h * Q ^ n) =
      ∑ γ ∈ hasseLeibnizFinset b n, γ.multinomialCoeff • γ.termPoly h Q := by
  simpa only [nsmul_eq_mul] using hasseDeriv_mul_pow_eq_sum_hasseLeibnizFinset b n h Q

end LeibnizFormula

/-! ### 6. Uniform Partitions and Support-Length Minimality -/

namespace HasseLeibnizPartition

section Uniform

/-- The uniform Hasse--Schmidt Leibniz partition `(0, [bM, …, bM])` with `b / bM` copies of `bM`,
for `0 < bM`, `bM ∣ b`, and `b / bM ≤ n`. -/
@[expose]
def uniform {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b) (hle : b / bM ≤ n) :
    HasseLeibnizPartition b n :=
  mk' 0 (List.replicate (b / bM) bM) (by simpa using hle)
    (fun x hx ↦ (List.mem_replicate.mp hx).2 ▸ hbM)
    (by simp [List.pairwise_replicate])
    (by rw [zero_add, List.sum_replicate, smul_eq_mul, Nat.div_mul_cancel hdvd])

@[simp, grind =]
theorem uniform_b0 {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b) (hle : b / bM ≤ n) :
    (uniform hbM hdvd hle).b0 = 0 := rfl

@[simp, grind =]
theorem uniform_posOrders {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b) (hle : b / bM ≤ n) :
    (uniform hbM hdvd hle).posOrders = List.replicate (b / bM) bM := rfl

/-- Support length of `uniform hbM hdvd hle`. -/
@[grind =]
theorem uniform_len {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b) (hle : b / bM ≤ n) :
    (uniform hbM hdvd hle).len = b / bM := by
  rw [len_def, uniform_posOrders, List.length_replicate]

@[simp]
theorem uniform_multinomialCoeff {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b) (hle : b / bM ≤ n) :
    (uniform hbM hdvd hle).multinomialCoeff = n.choose (b / bM) := by
  have heq : (uniform hbM hdvd hle).multinomialCoeff = n.choose (uniform hbM hdvd hle).len := by
    rw [multinomialCoeff_eq_choose_iff]
    intro x hx y hy
    rw [uniform_posOrders, List.mem_replicate] at hx hy
    exact hx.2.trans hy.2.symm
  simpa only [uniform_len] using heq

@[simp]
theorem uniform_termPoly {R : Type*} [CommSemiring R] {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b)
    (hle : b / bM ≤ n) (h Q : R[X]) :
    (uniform hbM hdvd hle).termPoly h Q = h * (hasseDeriv bM Q) ^ (b / bM) * Q ^ (n - b / bM) := by
  rw [termPoly_def, uniform_b0, uniform_posOrders, uniform_len, hasseDeriv_zero',
    List.map_replicate, List.prod_replicate]

private lemma list_sum_le_length_mul {bM : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, x ≤ bM) → l.sum ≤ l.length * bM
  | [], _ => by simp
  | a :: tl, hle => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha : a ≤ bM := hle a List.mem_cons_self
    have htl : tl.sum ≤ tl.length * bM :=
      list_sum_le_length_mul fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
    omega

private lemma list_eq_replicate_of_sum_eq_length_mul {bM : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, x ≤ bM) → l.sum = l.length * bM → l = List.replicate l.length bM
  | [], _, _ => rfl
  | a :: tl, hle, hsum => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul] at hsum
    have ha : a ≤ bM := hle a List.mem_cons_self
    have htl_le : ∀ x ∈ tl, x ≤ bM := fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
    have htl_sum_le : tl.sum ≤ tl.length * bM := list_sum_le_length_mul htl_le
    have ha_eq : a = bM := by omega
    have htl_eq : tl.sum = tl.length * bM := by omega
    rw [List.length_cons, List.replicate_succ, ha_eq]
    exact congrArg (bM :: ·) (list_eq_replicate_of_sum_eq_length_mul htl_le htl_eq)

/-- If every positive order in `γ` is at most `bM`, then `γ.posOrders.sum ≤ γ.len * bM`. -/
theorem posOrders_sum_le_len_mul {b n bM : ℕ} (γ : HasseLeibnizPartition b n)
    (hbound : ∀ x ∈ γ.posOrders, x ≤ bM) : γ.posOrders.sum ≤ γ.len * bM :=
  list_sum_le_length_mul hbound

/-- If `γ.b0 = 0` and every entry of `γ.posOrders` is at most `bM`, then `b ≤ γ.len * bM`. -/
theorem le_len_mul {b n bM : ℕ} (γ : HasseLeibnizPartition b n)
    (hb0 : γ.b0 = 0) (hbound : ∀ x ∈ γ.posOrders, x ≤ bM) : b ≤ γ.len * bM := by
  have hsum := γ.sum_eq; have hle := γ.posOrders_sum_le_len_mul hbound; omega

/-- Generalized support-length lower bound: if `bM ∣ b`, `γ.b0 < bM`, and every entry of
`γ.posOrders` is at most `bM`, then `b / bM ≤ γ.len`. -/
theorem div_le_len_of_lt {b n bM : ℕ} (hdvd : bM ∣ b)
    (γ : HasseLeibnizPartition b n) (hb0 : γ.b0 < bM)
    (hbound : ∀ x ∈ γ.posOrders, x ≤ bM) : b / bM ≤ γ.len := by
  have hsum_le : γ.posOrders.sum ≤ γ.len * bM := γ.posOrders_sum_le_len_mul hbound
  have hsum_eq := γ.sum_eq
  have hdiv_mul : (b / bM) * bM = b := Nat.div_mul_cancel hdvd
  by_contra hlt
  have hle_pred : γ.len + 1 ≤ b / bM := by omega
  have hmul : (γ.len + 1) * bM ≤ (b / bM) * bM := Nat.mul_le_mul_right bM hle_pred
  rw [Nat.succ_mul, hdiv_mul] at hmul
  omega

/-- Support-length lower bound for `γ.b0 = 0`: if `0 < bM`, `bM ∣ b`, `γ.b0 = 0`, and every entry
of `γ.posOrders` is at most `bM`, then `b / bM ≤ γ.len`. -/
theorem div_le_len {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b)
    (γ : HasseLeibnizPartition b n) (hb0 : γ.b0 = 0)
    (hbound : ∀ x ∈ γ.posOrders, x ≤ bM) : b / bM ≤ γ.len :=
  γ.div_le_len_of_lt hdvd (hb0 ▸ hbM) hbound

/-- Complementary exponent upper bound: under `0 < bM`, `bM ∣ b`, `γ.b0 = 0`, and
`∀ x ∈ γ.posOrders, x ≤ bM`, we have `n - γ.len ≤ n - b / bM`. -/
theorem sub_len_le_sub_div {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b)
    (γ : HasseLeibnizPartition b n) (hb0 : γ.b0 = 0)
    (hbound : ∀ x ∈ γ.posOrders, x ≤ bM) : n - γ.len ≤ n - b / bM :=
  Nat.sub_le_sub_left (γ.div_le_len hbM hdvd hb0 hbound) n

/-- Extremal characterization of the uniform partition: under `0 < bM`, `bM ∣ b`, `b / bM ≤ n`,
`γ.b0 = 0`, and `∀ x ∈ γ.posOrders, x ≤ bM`, we have
`γ.len = b / bM ↔ γ = uniform hbM hdvd hle`. -/
theorem len_eq_div_iff_eq_uniform {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b)
    (hle : b / bM ≤ n) (γ : HasseLeibnizPartition b n) (hb0 : γ.b0 = 0)
    (hbound : ∀ x ∈ γ.posOrders, x ≤ bM) :
    γ.len = b / bM ↔ γ = uniform hbM hdvd hle := by
  constructor
  · intro hlen
    have hsum : γ.posOrders.sum = γ.posOrders.length * bM := by
      have h1 := γ.sum_eq; rw [hb0, zero_add] at h1
      rw [← len_def, hlen, Nat.div_mul_cancel hdvd, h1]
    have hrep := list_eq_replicate_of_sum_eq_length_mul hbound hsum
    apply HasseLeibnizPartition.ext
    · rw [hb0, uniform_b0]
    · rw [uniform_posOrders, ← hlen, len_def]; exact hrep
  · intro hγ; rw [hγ, uniform_len]

/-- Any non-uniform partition `γ ≠ uniform hbM hdvd hle` with `γ.b0 = 0` and entries at most `bM`
satisfies strictly `b / bM < γ.len`. -/
theorem div_lt_len_of_ne_uniform {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b)
    (hle : b / bM ≤ n) (γ : HasseLeibnizPartition b n) (hb0 : γ.b0 = 0)
    (hbound : ∀ x ∈ γ.posOrders, x ≤ bM) (hne : γ ≠ uniform hbM hdvd hle) :
    b / bM < γ.len := by
  have hge : b / bM ≤ γ.len := γ.div_le_len hbM hdvd hb0 hbound
  have hneq : γ.len ≠ b / bM := fun h ↦
    hne ((γ.len_eq_div_iff_eq_uniform hbM hdvd hle hb0 hbound).mp h)
  omega

/-- Strict complementary exponent drop for any non-uniform partition `γ ≠ uniform hbM hdvd hle`
with `γ.b0 = 0` and entries at most `bM`: `n - γ.len < n - b / bM`. -/
theorem sub_len_lt_sub_div_of_ne_uniform {b n bM : ℕ} (hbM : 0 < bM) (hdvd : bM ∣ b)
    (hle : b / bM ≤ n) (γ : HasseLeibnizPartition b n) (hb0 : γ.b0 = 0)
    (hbound : ∀ x ∈ γ.posOrders, x ≤ bM) (hne : γ ≠ uniform hbM hdvd hle) :
    n - γ.len < n - b / bM := by
  have hlt := γ.div_lt_len_of_ne_uniform hbM hdvd hle hb0 hbound hne
  have hlen_le := γ.len_le
  omega

/-- When `n = p ^ e` is a prime power and `0 < γ.len < p ^ e`, the prime `p` divides
`γ.multinomialCoeff`. -/
theorem dvd_multinomialCoeff_of_prime_pow {b p e : ℕ} (hp : p.Prime)
    (γ : HasseLeibnizPartition b (p ^ e)) (hpos : 0 < γ.len) (hlt : γ.len < p ^ e) :
    p ∣ γ.multinomialCoeff :=
  γ.dvd_multinomialCoeff_of_dvd_choose (hp.dvd_choose_pow hpos.ne' hlt.ne)

end Uniform

end HasseLeibnizPartition

/-! ### 7. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private def witnessTwoZero : HasseLeibnizPartition 2 2 := HasseLeibnizPartition.trivial 2 2

private def witnessOneOne : HasseLeibnizPartition 2 2 :=
  HasseLeibnizPartition.mk' 1 [1] (by decide) (by decide) (by decide) (by decide)

private def witnessZeroTwo : HasseLeibnizPartition 2 2 :=
  HasseLeibnizPartition.mk' 0 [2] (by decide) (by decide) (by decide) (by decide)

private def witnessZeroOneOne : HasseLeibnizPartition 2 2 :=
  HasseLeibnizPartition.mk' 0 [1, 1] (by decide) (by decide) (by decide) (by decide)

/-- Non-vacuity witness: `(0, [1, 1])` satisfies `IsHasseLeibnizPartition 2 2`. -/
private theorem exists_isHasseLeibnizPartition_two_two :
    ∃ γ : ℕ × List ℕ, IsHasseLeibnizPartition 2 2 γ :=
  ⟨(0, [1, 1]), by decide⟩

/-- Non-tautology witness: `(0, [2, 1])` fails `IsHasseLeibnizPartition 2 2` (unsorted and wrong
sum). -/
private theorem exists_not_isHasseLeibnizPartition_two_two :
    ∃ γ : ℕ × List ℕ, ¬ IsHasseLeibnizPartition 2 2 γ :=
  ⟨(0, [2, 1]), by decide⟩

/-- Non-vacuity witness showing that `hasseLeibnizFinset 2 2` contains at least the four distinct
partitions `(2, [])`, `(1, [1])`, `(0, [2])`, and `(0, [1, 1])`. -/
private theorem four_le_card_hasseLeibnizFinset_two_two :
    4 ≤ (hasseLeibnizFinset 2 2).card := by
  have hsub :
      ({witnessTwoZero, witnessOneOne, witnessZeroTwo, witnessZeroOneOne} :
          Finset (HasseLeibnizPartition 2 2)) ⊆ hasseLeibnizFinset 2 2 :=
    fun γ _ ↦ mem_hasseLeibnizFinset γ
  have hcard :
      ({witnessTwoZero, witnessOneOne, witnessZeroTwo, witnessZeroOneOne} :
          Finset (HasseLeibnizPartition 2 2)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> decide
  exact hcard ▸ Finset.card_le_card hsub

end Witnesses

end PaperLib.Polynomial

/-! ### 8. Lucas and Prime-Power Binomial Divisibility Bridges -/

namespace PaperLib.Nat

section LucasDivisibility

/-- **Lucas prime-power specialization**: for any prime `p` and natural numbers `e, u`,
`(p ^ e * u).choose (p ^ e) ≡ u [MOD p]`. -/
theorem Prime.choose_pow_mul_modEq {p : ℕ} (hp : p.Prime) (e u : ℕ) :
    (p ^ e * u).choose (p ^ e) ≡ u [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [mul_one, _root_.Nat.choose_one_right] using
    (_root_.Choose.choose_pow_mul_pow_mul_modEq_choose_nat
      (p := p) (k := e) (a := u) (b := 1))

/-- For any prime `p` and natural numbers `δ, e, u` with `δ = p ^ e * u` and `¬ p ∣ u`, the prime
`p` does not divide `δ.choose (p ^ e)`. -/
theorem Prime.not_dvd_choose_pow_of_not_dvd {p δ e u : ℕ} (hp : p.Prime)
    (hδ : δ = p ^ e * u) (hu : ¬ p ∣ u) : ¬ p ∣ δ.choose (p ^ e) := by
  rw [hδ, ← _root_.Nat.modEq_zero_iff_dvd]
  exact fun hzero ↦
    hu (_root_.Nat.modEq_zero_iff_dvd.mp ((Prime.choose_pow_mul_modEq hp e u).symm.trans hzero))

/-- For any prime `p` and positive `δ`, `p` does not divide `δ.choose (ordProj[p] δ)`. -/
theorem Prime.not_dvd_choose_ordProj {p δ : ℕ} (hp : p.Prime) (hδ : 0 < δ) :
    ¬ p ∣ δ.choose (ordProj[p] δ) :=
  Prime.not_dvd_choose_pow_of_not_dvd hp (_root_.Nat.ordProj_mul_ordCompl_eq_self δ p).symm
    (_root_.Nat.not_dvd_ordCompl hp hδ.ne')

/-- If `δ = p ^ e * u` with `0 < δ`, then `0 < u` and `p ^ e ≤ δ`. -/
theorem pos_right_and_pow_le_of_eq_pow_mul {p δ e u : ℕ} (hδ : 0 < δ) (heq : δ = p ^ e * u) :
    0 < u ∧ p ^ e ≤ δ := by
  have hu : 0 < u := by
    by_contra h
    rw [_root_.Nat.eq_zero_of_not_pos h, mul_zero] at heq; omega
  exact ⟨hu, heq ▸ _root_.Nat.le_mul_of_pos_right (p ^ e) hu⟩

/-- If `0 < δ` and `δ` is not a power of `p`, then `ordProj[p] δ < δ` (equivalently
`0 < δ - ordProj[p] δ`). -/
theorem ordProj_lt_of_not_pow {p δ : ℕ} (hδ : 0 < δ) (hnot : ∀ e : ℕ, δ ≠ p ^ e) :
    ordProj[p] δ < δ := by
  have hle : ordProj[p] δ ≤ δ := _root_.Nat.ordProj_le p hδ.ne'
  have hne : ordProj[p] δ ≠ δ := fun heq ↦ hnot (δ.factorization p) heq.symm
  omega

end LucasDivisibility

end PaperLib.Nat
