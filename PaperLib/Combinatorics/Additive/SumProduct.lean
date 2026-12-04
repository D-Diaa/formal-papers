/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Order.Filter.Defs

import PaperLib.Combinatorics.Additive.SolymosiEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Int.Interval
import Mathlib.Order.Lattice.Nat

/-!
# Sum-Product Estimates and the Erdős–Szemerédi Conjecture

This module develops the Erdős–Szemerédi minimal sum-product cardinality function
`PaperLib.Finset.sumProdMinCard` on Mathlib's pointwise iterated sumsets `r • A` and product sets
`A ^ r`, the asymptotic sum-product exponent predicate `PaperLib.Finset.SumProductExponentBound`,
the open Erdős–Szemerédi sum-product conjecture
`PaperLib.Finset.ErdosSzemerediSumProductConjecture`, and unconditional lower bounds derived from
Cauchy–Schwarz and Solymosi's multiplicative energy inequality.

## Main definitions

* `PaperLib.Finset.sumProdMinCard`: the Erdős–Szemerédi minimal `r`-fold sum-product cardinality
  over `n`-element sets of positive integers.
* `PaperLib.Finset.SumProductExponentBound`: asymptotic sum-product exponent predicate at threshold
  `1 + θ`.
* `PaperLib.Finset.ErdosSzemerediSumProductConjecture`: the open Erdős–Szemerédi sum-product
  conjecture.

## Main results

* `PaperLib.Finset.exists_finset_card_eq_sumProdMinCard`,
  `PaperLib.Finset.two_mul_sub_one_le_sumProdMinCard_two`, `PaperLib.Finset.sumProdMinCard_two_one`:
  attainment, linear lower bound, and `n = 1` evaluation of `sumProdMinCard`.
* `PaperLib.Finset.SumProductExponentBound.mono`,
  `PaperLib.Finset.ErdosSzemerediSumProductConjecture.sumProductExponentBound_one`: monotonicity of
  exponent bounds and specialization of the Erdős–Szemerédi conjecture to `θ = 1`.
* `PaperLib.Finset.card_pow_four_le_mulEnergy_mul_card_mul`,
  `PaperLib.Finset.card_sumset_sq_mul_card_prodset_ge_solymosi`,
  `PaperLib.Finset.sumProdMinCard_two_ge_solymosi`, `PaperLib.Finset.sumProdMinCard_two_ge_elekes`,
  `PaperLib.Finset.sumProdMinCard_two_ge_ford`, `PaperLib.Finset.sumProdMinCard_two_ge_nathanson`,
  `PaperLib.Finset.nathanson_sum_product_explicit`,
  `PaperLib.Finset.exists_erdos_szemeredi_sum_product`,
  `PaperLib.Finset.tendsto_sumProdMinCard_two_div_atTop`:
  Cauchy–Schwarz energy inequality, Solymosi's `4 / 3` sum-product inequality and exponent `1 / 3`,
  Elekes (`1 / 4`), Ford (`1 / 15`), and Nathanson (`1 / 31`) exponent bounds, Nathanson's explicit
  constant `0.00028 * n ^ (32 / 31)` bound, the Erdős–Szemerédi power-saving bound, and
  superlinear divergence of `sumProdMinCard 2 n / n`.

## References

* P. Erdős and E. Szemerédi, *On sums and products of integers*, Studies in Pure Mathematics,
  Birkhäuser, 1983, pp. 213–218, `doi:10.1007/978-3-0348-5438-2_19`.
* M. B. Nathanson, *On sums and products of integers*, Proc. Amer. Math. Soc. **125** (1997),
  no. 1, 9–16, `doi:10.1090/s0002-9939-97-03510-7`.
* G. Elekes, *On the number of sums and products*, Acta Arith. **81** (1997), no. 4, 365–367,
  `doi:10.4064/aa-81-4-365-367`.
* K. Ford, *Sums and products from a finite set of real numbers*, Ramanujan J. **2** (1998),
  no. 1–2, 59–66.
* J. Solymosi, *Bounding multiplicative energy by the sumset*, Adv. Math. **222** (2009), no. 2,
  402–408, `doi:10.1016/j.aim.2009.04.006`.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006, `doi:10.1017/cbo9780511755149`.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  `doi:10.1017/9781009310956`.

## Tags

additive combinatorics, sumset, product set, sum-product estimate, Solymosi inequality
-/

public section

open Finset
open scoped Pointwise Combinatorics.Additive

namespace PaperLib.Finset

/-! ### The Erdős–Szemerédi Minimal Sum-Product Cardinality -/

section SumProdMinCard

/-- The Erdős–Szemerédi minimal `r`-fold sum-product cardinality `sumProdMinCard r n`: the minimum
of `#(r • A ∪ A ^ r)` over all `n`-element sets `A ⊆ ℤ` of positive integers. -/
noncomputable def sumProdMinCard (r n : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ A : Finset ℤ, #A = n ∧ (∀ a ∈ A, 1 ≤ a) ∧ #(r • A ∪ A ^ r) = k }

/-- The set of realized sum-product cardinalities over `n`-element sets of positive integers is
nonempty, witnessed by the integer interval `{1, …, n}`. -/
theorem sumProdMinCard_set_nonempty (r n : ℕ) :
    { k : ℕ | ∃ A : Finset ℤ, #A = n ∧ (∀ a ∈ A, 1 ≤ a) ∧
      #(r • A ∪ A ^ r) = k }.Nonempty := by
  refine ⟨#((r • Icc (1 : ℤ) n) ∪ (Icc (1 : ℤ) n) ^ r), Icc (1 : ℤ) n, ?_, ?_, rfl⟩
  · rw [Int.card_Icc]
    omega
  · intro a ha
    exact (mem_Icc.mp ha).1

/-- There exists an `n`-element set `A ⊆ ℤ` of positive integers attaining `sumProdMinCard r n`. -/
theorem exists_finset_card_eq_sumProdMinCard (r n : ℕ) :
    ∃ A : Finset ℤ, #A = n ∧ (∀ a ∈ A, 1 ≤ a) ∧
      #(r • A ∪ A ^ r) = sumProdMinCard r n :=
  Nat.sInf_mem (sumProdMinCard_set_nonempty r n)

/-- Upper bound for `sumProdMinCard r n` from any `n`-element set `A ⊆ ℤ` of positive integers. -/
theorem sumProdMinCard_le_of_card {r n : ℕ} {A : Finset ℤ} (hcard : #A = n)
    (hpos : ∀ a ∈ A, 1 ≤ a) :
    sumProdMinCard r n ≤ #(r • A ∪ A ^ r) :=
  Nat.sInf_le ⟨A, hcard, hpos, rfl⟩

/-- Lower-bound characterization of `sumProdMinCard r n`. -/
theorem le_sumProdMinCard_iff {r n m : ℕ} :
    m ≤ sumProdMinCard r n ↔
      ∀ A : Finset ℤ, #A = n → (∀ a ∈ A, 1 ≤ a) → m ≤ #(r • A ∪ A ^ r) := by
  constructor
  · intro h A hcard hpos
    exact h.trans (sumProdMinCard_le_of_card hcard hpos)
  · intro h
    obtain ⟨A, hcard, hpos, heq⟩ := exists_finset_card_eq_sumProdMinCard r n
    exact heq ▸ h A hcard hpos

/-- Linear lower bound `2 * n - 1 ≤ sumProdMinCard 2 n` for all `n ≥ 1`. -/
theorem two_mul_sub_one_le_sumProdMinCard_two {n : ℕ} (hn : 1 ≤ n) :
    2 * n - 1 ≤ sumProdMinCard 2 n := by
  rw [le_sumProdMinCard_iff]
  intro A hcard _
  have hne : A.Nonempty := card_pos.mp (by omega)
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne hne
  calc 2 * n - 1 = #A + #A - 1 := by omega
    _ ≤ #(A + A) := hcd
    _ = #((2 : ℕ) • A) := by rw [two_nsmul]
    _ ≤ #((2 : ℕ) • A ∪ A ^ 2) := card_le_card subset_union_left

/-- Exact evaluation at `n = 1`: `sumProdMinCard 2 1 = 1`, witnessed by `A = {2}` since
`2 + 2 = 2 * 2 = 4`. -/
@[simp]
theorem sumProdMinCard_two_one : sumProdMinCard 2 1 = 1 := by
  apply le_antisymm
  · have hle : sumProdMinCard 2 1 ≤ #((2 : ℕ) • ({2} : Finset ℤ) ∪ ({2} : Finset ℤ) ^ 2) :=
      sumProdMinCard_le_of_card (by decide) (by decide)
    have hcard : #((2 : ℕ) • ({2} : Finset ℤ) ∪ ({2} : Finset ℤ) ^ 2) = 1 := by
      rw [two_nsmul, pow_two]
      decide
    exact hcard ▸ hle
  · simpa using two_mul_sub_one_le_sumProdMinCard_two (le_refl 1)

end SumProdMinCard

/-! ### Asymptotic Exponents and the Erdős–Szemerédi Sum-Product Conjecture -/

section SumProductExponents

/-- `PaperLib.Finset.SumProductExponentBound θ` asserts that for every `ε > 0`, there exists
`N : ℕ` such that `(n : ℝ) ^ (1 + θ - ε) ≤ (sumProdMinCard 2 n : ℝ)` for all `n ≥ N`. -/
def SumProductExponentBound (θ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ (1 + θ - ε) ≤ (sumProdMinCard 2 n : ℝ)

/-- Characterization of `PaperLib.Finset.SumProductExponentBound`. -/
theorem sumProductExponentBound_iff (θ : ℝ) :
    SumProductExponentBound θ ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ (1 + θ - ε) ≤ (sumProdMinCard 2 n : ℝ) :=
  Iff.rfl

/-- Downward monotonicity of `PaperLib.Finset.SumProductExponentBound` in the exponent `θ`. -/
theorem SumProductExponentBound.mono {θ₁ θ₂ : ℝ} (h : SumProductExponentBound θ₂)
    (hle : θ₁ ≤ θ₂) : SumProductExponentBound θ₁ := by
  rw [sumProductExponentBound_iff] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N 1).trans hn
  exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans (hN n hnN)

/-- The Erdős–Szemerédi sum-product conjecture (P. Erdős and E. Szemerédi, *On sums and products
of integers*, Studies in Pure Mathematics, Birkhäuser, 1983, pp. 213–218): for every `r ≥ 1` and
every `ε > 0`, there exists `N : ℕ` such that `(n : ℝ) ^ ((r : ℝ) - ε) < (sumProdMinCard r n : ℝ)`
for all `n ≥ N`. -/
def ErdosSzemerediSumProductConjecture : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    (n : ℝ) ^ ((r : ℝ) - ε) < (sumProdMinCard r n : ℝ)

/-- Characterization of `PaperLib.Finset.ErdosSzemerediSumProductConjecture`. -/
theorem erdosSzemerediSumProductConjecture_iff :
    ErdosSzemerediSumProductConjecture ↔
      ∀ r : ℕ, 1 ≤ r → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
        (n : ℝ) ^ ((r : ℝ) - ε) < (sumProdMinCard r n : ℝ) := Iff.rfl

/-- The Erdős–Szemerédi sum-product conjecture implies the full two-fold exponent bound `θ = 1`. -/
theorem ErdosSzemerediSumProductConjecture.sumProductExponentBound_one
    (h : ErdosSzemerediSumProductConjecture) : SumProductExponentBound 1 := by
  rw [erdosSzemerediSumProductConjecture_iff] at h
  rw [sumProductExponentBound_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := h 2 (by norm_num) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  have hexp : (1 : ℝ) + 1 - ε = ((2 : ℕ) : ℝ) - ε := by norm_num
  rw [hexp]
  exact hlt.le

end SumProductExponents

/-! ### Unconditional Sum-Product Lower Bounds via Solymosi's Theorem -/

section SolymosiSumProduct

/-- Cauchy–Schwarz inequality on multiplicative representations: `#A ^ 4 ≤ Eₘ[A] * #(A * A)` for
every finite subset `A` of a multiplicative magma. -/
theorem card_pow_four_le_mulEnergy_mul_card_mul {α : Type*} [DecidableEq α] [Mul α]
    (A : Finset α) : #A ^ 4 ≤ Eₘ[A] * #(A * A) := by
  calc #A ^ 4 = #A ^ 2 * #A ^ 2 := by ring
    _ ≤ #(A * A) * Eₘ[A] := le_card_mul_mul_mulEnergy A A
    _ = Eₘ[A] * #(A * A) := mul_comm _ _

/-- Solymosi's sum-product inequality on `ℝ`: for every nonempty finite set `A : Finset ℝ`,
`(Real.log 2 / 84) * (#A : ℝ) ^ 4 ≤ (#(A + A) : ℝ) ^ 2 * (#(A * A) : ℝ) * Real.log (2 * (#A : ℝ))`.
-/
theorem card_sumset_sq_mul_card_prodset_ge_solymosi {A : Finset ℝ} (hA : A.Nonempty) :
    (Real.log 2 / 84) * (#A : ℝ) ^ 4 ≤
      (#(A + A) : ℝ) ^ 2 * (#(A * A) : ℝ) * Real.log (2 * (#A : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcs : (#A : ℝ) ^ 4 ≤ (Eₘ[A] : ℝ) * (#(A * A) : ℝ) := by
    exact_mod_cast card_pow_four_le_mulEnergy_mul_card_mul A
  have hsol := solymosi_mulEnergy_le hA
  have hmul : (#A : ℝ) ^ 4 ≤
      (84 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * (#(A * A) : ℝ) * Real.log (2 * (#A : ℝ)) := by
    calc (#A : ℝ) ^ 4 ≤ (Eₘ[A] : ℝ) * (#(A * A) : ℝ) := hcs
      _ ≤ ((84 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ))) *
            (#(A * A) : ℝ) := by gcongr
      _ = (84 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * (#(A * A) : ℝ) *
            Real.log (2 * (#A : ℝ)) := by ring
  have hscaled := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ Real.log 2 / 84)
  have hcancel : (Real.log 2 / 84) * ((84 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * (#(A * A) : ℝ) *
      Real.log (2 * (#A : ℝ))) =
      (#(A + A) : ℝ) ^ 2 * (#(A * A) : ℝ) * Real.log (2 * (#A : ℝ)) := by
    field_simp [hlog2.ne']
  rwa [hcancel] at hscaled

private lemma card_image_intCast_add (A : Finset ℤ) :
    #(A.image (Int.cast : ℤ → ℝ) + A.image (Int.cast : ℤ → ℝ)) = #(A + A) := by
  have himg : A.image (Int.cast : ℤ → ℝ) + A.image (Int.cast : ℤ → ℝ) =
      (A + A).image (Int.cast : ℤ → ℝ) := by
    ext x
    simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Int.cast_add a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : ℝ), ⟨a, ha, rfl⟩, (b : ℝ), ⟨b, hb, rfl⟩, (Int.cast_add a b).symm⟩
  rw [himg, card_image_of_injective _ Int.cast_injective]

private lemma card_image_intCast_mul (A : Finset ℤ) :
    #(A.image (Int.cast : ℤ → ℝ) * A.image (Int.cast : ℤ → ℝ)) = #(A * A) := by
  have himg : A.image (Int.cast : ℤ → ℝ) * A.image (Int.cast : ℤ → ℝ) =
      (A * A).image (Int.cast : ℤ → ℝ) := by
    ext x
    simp only [mem_mul, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, Int.cast_mul a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : ℝ), ⟨a, ha, rfl⟩, (b : ℝ), ⟨b, hb, rfl⟩, (Int.cast_mul a b).symm⟩
  rw [himg, card_image_of_injective _ Int.cast_injective]

private lemma card_sumset_prodset_cube_ge_solymosi_int {n : ℕ} (hn : 1 ≤ n) :
    (Real.log 2 / 84) * (n : ℝ) ^ 4 ≤
      (sumProdMinCard 2 n : ℝ) ^ 3 * Real.log (2 * (n : ℝ)) := by
  obtain ⟨A, hcard, _, heq⟩ := exists_finset_card_eq_sumProdMinCard 2 n
  let B : Finset ℝ := A.image (Int.cast : ℤ → ℝ)
  have hBcard : #B = n := by
    rw [card_image_of_injective A Int.cast_injective, hcard]
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hadd_le : (#(B + B) : ℝ) ≤ (sumProdMinCard 2 n : ℝ) := by
    rw [card_image_intCast_add A, ← heq, ← two_nsmul]
    exact_mod_cast card_le_card subset_union_left
  have hmul_le : (#(B * B) : ℝ) ≤ (sumProdMinCard 2 n : ℝ) := by
    rw [card_image_intCast_mul A, ← heq, ← pow_two]
    exact_mod_cast card_le_card subset_union_right
  have hlog_nonneg : 0 ≤ Real.log (2 * (n : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsol := card_sumset_sq_mul_card_prodset_ge_solymosi hBne
  rw [hBcard] at hsol
  calc (Real.log 2 / 84) * (n : ℝ) ^ 4
      ≤ (#(B + B) : ℝ) ^ 2 * (#(B * B) : ℝ) * Real.log (2 * (n : ℝ)) := hsol
    _ ≤ (sumProdMinCard 2 n : ℝ) ^ 2 * (sumProdMinCard 2 n : ℝ) * Real.log (2 * (n : ℝ)) := by
        gcongr
    _ = (sumProdMinCard 2 n : ℝ) ^ 3 * Real.log (2 * (n : ℝ)) := by ring

private lemma log_two_mul_le_rpow {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hx : 1 ≤ x) :
    Real.log (2 * x) ≤ (2 / δ) * x ^ δ := by
  have h2x : 0 < 2 * x := by linarith
  have h1 : Real.log ((2 * x) ^ δ) ≤ (2 * x) ^ δ :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2x δ)).trans (by linarith)
  rw [Real.log_rpow h2x] at h1
  have h2 : (2 : ℝ) ^ δ ≤ 2 := by
    calc (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  have hmul : (2 * x) ^ δ ≤ 2 * x ^ δ := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
  linarith

/-- Solymosi's `4 / 3` sum-product exponent bound: `SumProductExponentBound (1 / 3)`. -/
theorem sumProdMinCard_two_ge_solymosi : SumProductExponentBound (1 / 3) := by
  intro ε hε
  -- Step 1: Choose `δ ∈ (0, 1]` with `η = 3 * ε - δ > 0` and threshold `N` absorbing `2 / δ`.
  let δ : ℝ := min (3 * ε / 2) 1
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ_le : δ ≤ 3 * ε / 2 := min_le_left _ _
  have hη : 0 < 3 * ε - δ := by linarith
  let C : ℝ := (2 / δ) / (Real.log 2 / 84)
  have hC : 0 < C := by positivity
  refine ⟨max 1 (Nat.ceil (C ^ (1 / (3 * ε - δ)))), fun n hn ↦ ?_⟩
  have hn1_nat : 1 ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hceil : C ^ (1 / (3 * ε - δ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hC_le : C ≤ (n : ℝ) ^ (3 * ε - δ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hceil hη.le
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hη.ne', Real.rpow_one] at hpow
  have hconst : 2 / δ ≤ (Real.log 2 / 84) * (n : ℝ) ^ (3 * ε - δ) := by
    have h := (div_le_iff₀ (by positivity : 0 < Real.log 2 / 84)).mp hC_le
    linarith
  -- Step 2: Chain Solymosi's cubic inequality with `log (2n) ≤ (2 / δ) * n ^ δ` and take cubes.
  have hcube : ((n : ℝ) ^ (1 + (1 / 3 : ℝ) - ε)) ^ 3 * ((2 / δ) * (n : ℝ) ^ δ) ≤
      (sumProdMinCard 2 n : ℝ) ^ 3 * ((2 / δ) * (n : ℝ) ^ δ) := by
    have hpow3 : ((n : ℝ) ^ (1 + (1 / 3 : ℝ) - ε)) ^ 3 * (n : ℝ) ^ δ =
        (n : ℝ) ^ (4 - 3 * ε + δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1
      norm_num
      ring
    have hpow4 : (n : ℝ) ^ (3 * ε - δ) * (n : ℝ) ^ (4 - 3 * ε + δ) = (n : ℝ) ^ 4 := by
      rw [← Real.rpow_add hn_pos]
      have hexp : 3 * ε - δ + (4 - 3 * ε + δ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    calc ((n : ℝ) ^ (1 + (1 / 3 : ℝ) - ε)) ^ 3 * ((2 / δ) * (n : ℝ) ^ δ)
        = (2 / δ) * (((n : ℝ) ^ (1 + (1 / 3 : ℝ) - ε)) ^ 3 * (n : ℝ) ^ δ) := by ring
      _ = (2 / δ) * (n : ℝ) ^ (4 - 3 * ε + δ) := by rw [hpow3]
      _ ≤ ((Real.log 2 / 84) * (n : ℝ) ^ (3 * ε - δ)) * (n : ℝ) ^ (4 - 3 * ε + δ) := by gcongr
      _ = (Real.log 2 / 84) * ((n : ℝ) ^ (3 * ε - δ) * (n : ℝ) ^ (4 - 3 * ε + δ)) := by ring
      _ = (Real.log 2 / 84) * (n : ℝ) ^ 4 := by rw [hpow4]
      _ ≤ (sumProdMinCard 2 n : ℝ) ^ 3 * Real.log (2 * (n : ℝ)) :=
          card_sumset_prodset_cube_ge_solymosi_int hn1_nat
      _ ≤ (sumProdMinCard 2 n : ℝ) ^ 3 * ((2 / δ) * (n : ℝ) ^ δ) := by
          gcongr
          exact log_two_mul_le_rpow hδ0 hδ1 hn1
  have hle3 : ((n : ℝ) ^ (1 + (1 / 3 : ℝ) - ε)) ^ 3 ≤ (sumProdMinCard 2 n : ℝ) ^ 3 :=
    le_of_mul_le_mul_right hcube (by positivity)
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (Nat.cast_nonneg _) hle3

/-- Elekes's `5 / 4` sum-product exponent bound `SumProductExponentBound (1 / 4)`. -/
theorem sumProdMinCard_two_ge_elekes : SumProductExponentBound (1 / 4) :=
  sumProdMinCard_two_ge_solymosi.mono (by norm_num)

/-- Ford's `16 / 15` sum-product exponent bound `SumProductExponentBound (1 / 15)`. -/
theorem sumProdMinCard_two_ge_ford : SumProductExponentBound (1 / 15) :=
  sumProdMinCard_two_ge_solymosi.mono (by norm_num)

/-- Nathanson's `32 / 31` sum-product exponent bound `SumProductExponentBound (1 / 31)`. -/
theorem sumProdMinCard_two_ge_nathanson : SumProductExponentBound (1 / 31) :=
  sumProdMinCard_two_ge_solymosi.mono (by norm_num)

/-- Explicit-constant Nathanson (1997) sum-product lower bound: for every `n ≥ 1`,
`0.00028 * n ^ (32 / 31) < sumProdMinCard 2 n`. -/
theorem nathanson_sum_product_explicit (n : ℕ) (hn : 1 ≤ n) :
    (0.00028 : ℝ) * (n : ℝ) ^ ((32 : ℝ) / 31) < (sumProdMinCard 2 n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  -- Step 1: Bound `log 2 ≥ 1 / 2` and `log (2n) ≤ (31 / 14) * n ^ (28 / 31)`.
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog_ub : Real.log (2 * (n : ℝ)) ≤ (31 / 14 : ℝ) * (n : ℝ) ^ ((28 : ℝ) / 31) := by
    have h := log_two_mul_le_rpow (δ := (28 : ℝ) / 31) (by norm_num) (by norm_num) hn1
    have hcoef : (2 : ℝ) / ((28 : ℝ) / 31) = (31 : ℝ) / 14 := by norm_num
    rwa [hcoef] at h
  -- Step 2: Combine with Solymosi's cubic inequality and cancel the positive `n ^ (28 / 31)`
  -- factor.
  have hpow4 : ((n : ℝ) ^ ((32 : ℝ) / 31)) ^ 3 * (n : ℝ) ^ ((28 : ℝ) / 31) = (n : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
    have hexp : (32 : ℝ) / 31 * (3 : ℕ) + 28 / 31 = ((4 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have hcoef_lt : (0.00028 : ℝ) ^ 3 * (31 / 14 : ℝ) < Real.log 2 / 84 := by linarith
  have hcube_lt : ((0.00028 : ℝ) * (n : ℝ) ^ ((32 : ℝ) / 31)) ^ 3 *
      ((31 / 14 : ℝ) * (n : ℝ) ^ ((28 : ℝ) / 31)) <
      (sumProdMinCard 2 n : ℝ) ^ 3 * ((31 / 14 : ℝ) * (n : ℝ) ^ ((28 : ℝ) / 31)) := by
    calc ((0.00028 : ℝ) * (n : ℝ) ^ ((32 : ℝ) / 31)) ^ 3 *
            ((31 / 14 : ℝ) * (n : ℝ) ^ ((28 : ℝ) / 31))
        = ((0.00028 : ℝ) ^ 3 * (31 / 14 : ℝ)) *
            (((n : ℝ) ^ ((32 : ℝ) / 31)) ^ 3 * (n : ℝ) ^ ((28 : ℝ) / 31)) := by ring
      _ = ((0.00028 : ℝ) ^ 3 * (31 / 14 : ℝ)) * (n : ℝ) ^ 4 := by rw [hpow4]
      _ < (Real.log 2 / 84) * (n : ℝ) ^ 4 :=
          mul_lt_mul_of_pos_right hcoef_lt (by positivity)
      _ ≤ (sumProdMinCard 2 n : ℝ) ^ 3 * Real.log (2 * (n : ℝ)) :=
          card_sumset_prodset_cube_ge_solymosi_int hn
      _ ≤ (sumProdMinCard 2 n : ℝ) ^ 3 * ((31 / 14 : ℝ) * (n : ℝ) ^ ((28 : ℝ) / 31)) := by
          gcongr
  have hlt3 : ((0.00028 : ℝ) * (n : ℝ) ^ ((32 : ℝ) / 31)) ^ 3 < (sumProdMinCard 2 n : ℝ) ^ 3 :=
    lt_of_mul_lt_mul_right hcube_lt (by positivity)
  exact lt_of_pow_lt_pow_left₀ 3 (Nat.cast_nonneg _) hlt3

/-- The Erdős–Szemerédi power-saving sum-product theorem: there exist `ε > 0` and `N : ℕ` such
that `n ^ (1 + ε) < sumProdMinCard 2 n` for all `n ≥ N`. -/
theorem exists_erdos_szemeredi_sum_product :
    ∃ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ (1 + ε) < (sumProdMinCard 2 n : ℝ) := by
  obtain ⟨N, hN⟩ := sumProdMinCard_two_ge_solymosi (1 / 12) (by norm_num)
  refine ⟨1 / 6, by norm_num, max N 2, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := (le_max_right N 2).trans hn
    exact_mod_cast (show 1 < n by omega)
  exact (Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)).trans_le (hN n hnN)

/-- Superlinear divergence of the Erdős–Szemerédi sum-product function:
`sumProdMinCard 2 n / n → +∞` as `n → ∞`. -/
theorem tendsto_sumProdMinCard_two_div_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (sumProdMinCard 2 n : ℝ) / n) Filter.atTop Filter.atTop := by
  obtain ⟨ε, hε, N, hN⟩ := exists_erdos_szemeredi_sum_product
  have hrpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hrpow
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_right N 1).trans hn
    exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ hn_pos]
  calc (n : ℝ) ^ ε * (n : ℝ) = (n : ℝ) ^ ε * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hn_pos, add_comm]
    _ ≤ (sumProdMinCard 2 n : ℝ) := (hN n hnN).le

end SolymosiSumProduct

end PaperLib.Finset
