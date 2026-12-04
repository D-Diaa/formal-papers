/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Symmetrization

/-!
# Sharp $L^1$ Khintchine and Marcinkiewicz--Zygmund Square-Function Inequalities

This module develops Walsh--Fourier calculus and the sharp factor-$2$ even Poincaré inequality on
the multiplicative sign hypercube `ι → ℤˣ`, derives the Szarek--Latała--Oleszkiewicz sharp $L^1$
Khintchine inequality with optimal constant `1 / √2` in arbitrary inner product spaces, and
establishes the measure-theoretic $L^1$ Marcinkiewicz--Zygmund square-function inequality for
mutually independent centered random variables via product symmetrization:

1. **Walsh--Fourier calculus and even Poincaré inequality
   (`namespace PaperLib.ProbabilityTheory`)**: Walsh characters
   `PaperLib.ProbabilityTheory.walshChar`, Walsh--Fourier coefficients
   `PaperLib.ProbabilityTheory.walshCoeff`, inversion
   `PaperLib.ProbabilityTheory.sum_walshCoeff_mul_walshChar`, Parseval and variance identities
   (`PaperLib.ProbabilityTheory.expect_sq_eq_sum_sq_walshCoeff`,
   `PaperLib.ProbabilityTheory.expect_sq_sub_sq_expect_eq_sum_walshCoeff`), coordinate sign flips
   `PaperLib.ProbabilityTheory.flipSign`, the discrete Dirichlet identity
   `PaperLib.ProbabilityTheory.dirichlet_hypercube`, the hypercube Poincaré inequality
   `PaperLib.ProbabilityTheory.poincare_hypercube`, and the sharp factor-`2` antipodally even
   Poincaré inequality `PaperLib.ProbabilityTheory.even_poincare_hypercube` (with odd-character
   sharpness counterexample `PaperLib.ProbabilityTheory.exists_not_even_poincare_hypercube`).
2. **Rademacher first moments and sharp $L^1$ Khintchine inequality
   (`namespace PaperLib.ProbabilityTheory`)**: uniform sign-cube first moment
   `PaperLib.ProbabilityTheory.rademacherFirstMoment`, comparison with
   `TauCeti.rademacherSecondMoment`, the sharp inner-product-space $L^1$ Khintchine bounds
   `PaperLib.ProbabilityTheory.khintchine_l1_innerProductSpace` with optimal constant `1 / √2`,
   scalar specialization `PaperLib.ProbabilityTheory.khintchine_l1_real`, and two-vector equality
   witnesses `PaperLib.ProbabilityTheory.rademacherFirstMoment_fin_two_const` and
   `PaperLib.ProbabilityTheory.rademacherFirstMoment_fin_two_one`.
3. **Measure-theoretic transfer and Marcinkiewicz--Zygmund $L^1$ inequality
   (`namespace PaperLib.ProbabilityTheory`)**: Rademacher law transfer
   `PaperLib.ProbabilityTheory.khintchine_l1_of_hasLaw_rademacherMeasure`, product-space joint
   independence `PaperLib.ProbabilityTheory.iIndepFun.sumElim_prod`, two-sided $L^1$ symmetrization
   bounds `PaperLib.ProbabilityTheory.iIndepFun.integral_abs_sum_symmetrization_bounds`, the $L^1$
   and $L^2$ Marcinkiewicz--Zygmund square-function inequalities
   `PaperLib.ProbabilityTheory.iIndepFun.marcinkiewiczZygmund_l1_of_integrable` and
   `PaperLib.ProbabilityTheory.iIndepFun.marcinkiewiczZygmund_l1`, and hypothesis-sharpness
   witnesses.

## Main declarations

* `PaperLib.ProbabilityTheory.walshChar`, `PaperLib.ProbabilityTheory.walshChar_def`,
  `PaperLib.ProbabilityTheory.walshChar_empty`, `PaperLib.ProbabilityTheory.walshChar_singleton`,
  `PaperLib.ProbabilityTheory.walshChar_mul_walshChar`, `PaperLib.ProbabilityTheory.walshChar_neg`
* `PaperLib.ProbabilityTheory.expect_walshChar`, `PaperLib.ProbabilityTheory.expect_walshChar_mul`
* `PaperLib.ProbabilityTheory.walshCoeff`, `PaperLib.ProbabilityTheory.walshCoeff_def`,
  `PaperLib.ProbabilityTheory.walshCoeff_empty`,
  `PaperLib.ProbabilityTheory.walshCoeff_eq_zero_of_odd_card`
* `PaperLib.ProbabilityTheory.sum_walshCoeff_mul_walshChar`,
  `PaperLib.ProbabilityTheory.expect_sq_eq_sum_sq_walshCoeff`,
  `PaperLib.ProbabilityTheory.expect_sq_sub_sq_expect_eq_sum_walshCoeff`
* `PaperLib.ProbabilityTheory.flipSign`, `PaperLib.ProbabilityTheory.dirichlet_hypercube`,
  `PaperLib.ProbabilityTheory.poincare_hypercube`,
  `PaperLib.ProbabilityTheory.even_poincare_hypercube`,
  `PaperLib.ProbabilityTheory.exists_not_even_poincare_hypercube`
* `PaperLib.ProbabilityTheory.rademacherFirstMoment`,
  `PaperLib.ProbabilityTheory.rademacherFirstMoment_def`,
  `PaperLib.ProbabilityTheory.rademacherFirstMoment_nonneg`,
  `PaperLib.ProbabilityTheory.rademacherFirstMoment_zero`,
  `PaperLib.ProbabilityTheory.rademacherFirstMoment_of_isEmpty`,
  `PaperLib.ProbabilityTheory.rademacherFirstMoment_comp_equiv`,
  `PaperLib.ProbabilityTheory.rademacherFirstMoment_smul`,
  `PaperLib.ProbabilityTheory.rademacherFirstMoment_le_rademacherSecondMoment`
* `PaperLib.ProbabilityTheory.khintchine_l1_innerProductSpace`,
  `PaperLib.ProbabilityTheory.khintchine_l1_real`,
  `PaperLib.ProbabilityTheory.rademacherFirstMoment_fin_two_const`,
  `PaperLib.ProbabilityTheory.rademacherFirstMoment_fin_two_one`
* `PaperLib.ProbabilityTheory.khintchine_l1_of_hasLaw_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun.sumElim_prod`,
  `PaperLib.ProbabilityTheory.iIndepFun.integral_abs_sum_symmetrization_bounds`,
  `PaperLib.ProbabilityTheory.iIndepFun.marcinkiewiczZygmund_l1_of_integrable`,
  `PaperLib.ProbabilityTheory.iIndepFun.marcinkiewiczZygmund_l1`,
  `PaperLib.ProbabilityTheory.exists_not_marcinkiewiczZygmund_l1_of_uncentered`,
  `PaperLib.ProbabilityTheory.exists_not_marcinkiewiczZygmund_l1_of_dependent`
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal symmDiff

/-! ### 1. Walsh--Fourier Calculus and Even Poincaré Inequality on `ι → ℤˣ` -/

namespace PaperLib.ProbabilityTheory

open TauCeti TauCeti.Probability

/-- Scoped `Fintype` instance on the sign hypercube `ι → ℤˣ` over `[Fintype ι]` without requiring
`[DecidableEq ι]`, at lower priority than `Pi.instFintype`. -/
scoped instance (priority := 900) instFintypeSignCube {ι : Type*} [Fintype ι] :
    Fintype (ι → ℤˣ) := by
  classical exact inferInstance

/-- Computable `Decidable (S = ∅)` on `Finset ι` via `S.card = 0`, without requiring
`[DecidableEq ι]`. -/
scoped instance (priority := 900) instDecidableFinsetEqEmpty {ι : Type*} (S : Finset ι) :
    Decidable (S = ∅) :=
  decidable_of_iff (S.card = 0) Finset.card_eq_zero

private lemma univ_signCube_eq {ι : Type*} [Fintype ι] (inst : Fintype (ι → ℤˣ)) :
    @Finset.univ (ι → ℤˣ) inst = @Finset.univ (ι → ℤˣ) instFintypeSignCube := by
  rw [Subsingleton.elim inst instFintypeSignCube]

private lemma card_units_int : Fintype.card ℤˣ = 2 := by decide

private lemma card_signCube {ι : Type*} [Fintype ι] (inst : Fintype (ι → ℤˣ)) :
    @Fintype.card (ι → ℤˣ) inst = 2 ^ Fintype.card ι := by
  classical
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, card_units_int]

private lemma cast_unit_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma cast_unit_eq_one_or_neg_one (u : ℤˣ) :
    ((u : ℤ) : ℝ) = 1 ∨ ((u : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl (by norm_num)
  · exact Or.inr (by norm_num)

section WalshChar

/-- The Walsh character `w_S(ε) = ∏ i ∈ S, ε i` on the multiplicative sign hypercube `ι → ℤˣ`
associated to a finite subset `S : Finset ι`. -/
def walshChar {ι : Type*} (S : Finset ι) (ε : ι → ℤˣ) : ℝ :=
  ∏ i ∈ S, ((ε i : ℤ) : ℝ)

/-- Defining product formula for `PaperLib.ProbabilityTheory.walshChar`. -/
theorem walshChar_def {ι : Type*} (S : Finset ι) (ε : ι → ℤˣ) :
    walshChar S ε = ∏ i ∈ S, ((ε i : ℤ) : ℝ) := by
  rfl

@[simp, grind =]
theorem walshChar_empty {ι : Type*} (ε : ι → ℤˣ) :
    walshChar (∅ : Finset ι) ε = 1 := by
  simp [walshChar_def]

@[simp, grind =]
theorem walshChar_singleton {ι : Type*} (i : ι) (ε : ι → ℤˣ) :
    walshChar {i} ε = ((ε i : ℤ) : ℝ) := by
  simp [walshChar_def]

@[simp]
theorem walshChar_one {ι : Type*} (S : Finset ι) :
    walshChar S 1 = 1 := by
  simp [walshChar_def]

/-- Every Walsh character takes values in `{±1}`, so its square is identically `1`. -/
@[simp]
theorem walshChar_sq {ι : Type*} (S : Finset ι) (ε : ι → ℤˣ) :
    walshChar S ε ^ 2 = 1 := by
  rw [walshChar_def, sq, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ cast_unit_mul_self (ε i)

/-- Multiplication of Walsh characters corresponds to symmetric difference of index sets:
`w_S(ε) * w_T(ε) = w_{S ∆ T}(ε)`. -/
theorem walshChar_mul_walshChar {ι : Type*} [DecidableEq ι] (S T : Finset ι) (ε : ι → ℤˣ) :
    walshChar S ε * walshChar T ε = walshChar (symmDiff S T) ε := by
  rw [walshChar_def, walshChar_def, walshChar_def]
  have hS : ∏ i ∈ S, ((ε i : ℤ) : ℝ) =
      (∏ i ∈ S \ T, ((ε i : ℤ) : ℝ)) * ∏ i ∈ S ∩ T, ((ε i : ℤ) : ℝ) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hT : ∏ i ∈ T, ((ε i : ℤ) : ℝ) =
      (∏ i ∈ T \ S, ((ε i : ℤ) : ℝ)) * ∏ i ∈ S ∩ T, ((ε i : ℤ) : ℝ) := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  have hinter : (∏ i ∈ S ∩ T, ((ε i : ℤ) : ℝ)) * ∏ i ∈ S ∩ T, ((ε i : ℤ) : ℝ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ cast_unit_mul_self (ε i)
  rw [hS, hT, Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  calc
    ((∏ i ∈ S \ T, ((ε i : ℤ) : ℝ)) * ∏ i ∈ S ∩ T, ((ε i : ℤ) : ℝ)) *
        ((∏ i ∈ T \ S, ((ε i : ℤ) : ℝ)) * ∏ i ∈ S ∩ T, ((ε i : ℤ) : ℝ))
      = ((∏ i ∈ S \ T, ((ε i : ℤ) : ℝ)) * ∏ i ∈ T \ S, ((ε i : ℤ) : ℝ)) *
          ((∏ i ∈ S ∩ T, ((ε i : ℤ) : ℝ)) * ∏ i ∈ S ∩ T, ((ε i : ℤ) : ℝ)) := by ring
    _ = (∏ i ∈ S \ T, ((ε i : ℤ) : ℝ)) * ∏ i ∈ T \ S, ((ε i : ℤ) : ℝ) := by
          rw [hinter, mul_one]

/-- Antipodal negation scales `walshChar S` by `(-1) ^ S.card`. -/
theorem walshChar_neg {ι : Type*} (S : Finset ι) (ε : ι → ℤˣ) :
    walshChar S (-ε) = (-1 : ℝ) ^ S.card * walshChar S ε := by
  rw [walshChar_def, walshChar_def]
  have hterm : ∀ i ∈ S, (((-ε) i : ℤ) : ℝ) = (-1 : ℝ) * ((ε i : ℤ) : ℝ) := fun i _ ↦ by
    simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]

end WalshChar

section WalshFourier

/-- Uniform sign-cube expectation of `walshChar S` is `1` when `S = ∅` and `0` otherwise. -/
theorem expect_walshChar {ι : Type*} [Fintype ι] (S : Finset ι) :
    (𝔼 ε : ι → ℤˣ, walshChar S ε) = if S = ∅ then 1 else 0 := by
  classical
  by_cases hS : S = ∅
  · subst hS
    simp
  · rw [ite_eq_right hS]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hS
    let σ : (ι → ℤˣ) ≃ (ι → ℤˣ) := Equiv.mulLeft (Pi.mulSingle i₀ (-1) : ι → ℤˣ)
    have hflip : ∀ ε : ι → ℤˣ, walshChar S (σ ε) = -walshChar S ε := fun ε ↦ by
      rw [walshChar_def, walshChar_def, ← Finset.mul_prod_erase S _ hi₀,
        ← Finset.mul_prod_erase S _ hi₀]
      have hsame : (((σ ε i₀ : ℤˣ) : ℤ) : ℝ) = -((ε i₀ : ℤ) : ℝ) := by
        simp [σ]
      have hother : ∏ j ∈ S.erase i₀, (((σ ε j : ℤˣ) : ℤ) : ℝ) =
          ∏ j ∈ S.erase i₀, ((ε j : ℤ) : ℝ) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp [σ, hne]
      rw [hsame, hother, neg_mul]
    have hexp : (𝔼 ε : ι → ℤˣ, -walshChar S ε) = 𝔼 ε : ι → ℤˣ, walshChar S ε := by
      rw [← univ_signCube_eq Pi.instFintype, ← univ_signCube_eq Pi.instFintype]
      exact Fintype.expect_equiv σ (fun ε ↦ -walshChar S ε) (fun ε ↦ walshChar S ε)
        fun ε ↦ (hflip ε).symm
    rw [Finset.expect_neg_distrib] at hexp
    linarith

/-- Orthonormality of Walsh characters on the uniform sign hypercube `ι → ℤˣ`. -/
theorem expect_walshChar_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    (𝔼 ε : ι → ℤˣ, walshChar S ε * walshChar T ε) = if S = T then 1 else 0 := by
  simp_rw [walshChar_mul_walshChar]
  rw [univ_signCube_eq Pi.instFintype, expect_walshChar]
  by_cases hST : S = T
  · subst hST
    simp
  · have hne : symmDiff S T ≠ ∅ := mt Finset.symmDiff_eq_empty.1 hST
    rw [ite_eq_right hne, ite_eq_right hST]

/-- The Walsh--Fourier coefficient `f̂(S) = 𝔼_ε [f(ε) * w_S(ε)]` of `f : (ι → ℤˣ) → ℝ`. -/
def walshCoeff {ι : Type*} [Fintype ι] (f : (ι → ℤˣ) → ℝ) (S : Finset ι) : ℝ :=
  𝔼 ε : ι → ℤˣ, f ε * walshChar S ε

/-- Defining expectation formula for `PaperLib.ProbabilityTheory.walshCoeff`. -/
theorem walshCoeff_def {ι : Type*} [Fintype ι] (f : (ι → ℤˣ) → ℝ) (S : Finset ι) :
    walshCoeff f S = 𝔼 ε : ι → ℤˣ, f ε * walshChar S ε := by
  rfl

@[simp, grind =]
theorem walshCoeff_empty {ι : Type*} [Fintype ι] (f : (ι → ℤˣ) → ℝ) :
    walshCoeff f ∅ = 𝔼 ε : ι → ℤˣ, f ε := by
  simp [walshCoeff_def]

/-- For an antipodally even function `f (-ε) = f ε`, every odd-degree Walsh--Fourier coefficient
vanishes. -/
theorem walshCoeff_eq_zero_of_odd_card {ι : Type*} [Fintype ι] {f : (ι → ℤˣ) → ℝ}
    (hf : ∀ ε, f (-ε) = f ε) {S : Finset ι} (hS : Odd S.card) :
    walshCoeff f S = 0 := by
  classical
  rw [walshCoeff_def, ← univ_signCube_eq Pi.instFintype]
  have hneg : ∀ ε : ι → ℤˣ, f (-ε) * walshChar S (-ε) = -(f ε * walshChar S ε) := fun ε ↦ by
    rw [hf ε, walshChar_neg, hS.neg_one_pow]
    ring
  have hexp := Fintype.expect_equiv (Equiv.neg (ι → ℤˣ))
    (fun ε ↦ -(f ε * walshChar S ε)) (fun ε ↦ f ε * walshChar S ε)
    fun ε ↦ (hneg ε).symm
  rw [Finset.expect_neg_distrib] at hexp
  linarith

private lemma sum_walshChar_mul_walshChar {ι : Type*} [Fintype ι] (δ ε : ι → ℤˣ) :
    (∑ S : Finset ι, walshChar S δ * walshChar S ε) =
      if δ = ε then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have huniv : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset :=
    Finset.ext fun S ↦ ⟨fun _ ↦ Finset.mem_powerset.2 (Finset.subset_univ S),
      fun _ ↦ Finset.mem_univ S⟩
  have hprod : (∑ S : Finset ι, walshChar S δ * walshChar S ε) =
      ∏ i : ι, (1 + ((δ i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ)) := by
    simp_rw [walshChar_def, ← Finset.prod_mul_distrib]
    rw [huniv, ← Finset.prod_one_add]
  rw [hprod]
  split_ifs with hδε
  · subst hδε
    have htwo : ∀ i ∈ (Finset.univ : Finset ι),
        (1 : ℝ) + ((δ i : ℤ) : ℝ) * ((δ i : ℤ) : ℝ) = 2 := fun i _ ↦ by
      rw [cast_unit_mul_self]
      norm_num
    rw [Finset.prod_congr rfl htwo, Finset.prod_const, Finset.card_univ]
  · have ⟨i₀, hi₀⟩ : ∃ i, δ i ≠ ε i := Function.ne_iff.1 hδε
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases Int.units_eq_one_or (δ i₀) with hδ | hδ <;>
      rcases Int.units_eq_one_or (ε i₀) with hε | hε
    · exact absurd (hδ.trans hε.symm) hi₀
    · rw [hδ, hε]; norm_num
    · rw [hδ, hε]; norm_num
    · exact absurd (hδ.trans hε.symm) hi₀

/-- **Walsh--Fourier inversion** on the sign hypercube `ι → ℤˣ`. -/
theorem sum_walshCoeff_mul_walshChar {ι : Type*} [Fintype ι] (f : (ι → ℤˣ) → ℝ)
    (ε : ι → ℤˣ) :
    ∑ S : Finset ι, walshCoeff f S * walshChar S ε = f ε := by
  classical
  simp_rw [walshCoeff_def, Finset.expect_mul, mul_assoc]
  rw [← Finset.expect_sum_comm]
  simp_rw [← Finset.mul_sum, sum_walshChar_mul_walshChar]
  rw [← univ_signCube_eq Pi.instFintype, Fintype.expect_eq_sum_div_card,
    card_signCube Pi.instFintype]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_pow,
    Nat.cast_ofNat]
  exact mul_div_cancel_right₀ (f ε) (by positivity)

/-- **Parseval's identity** for the Walsh--Fourier transform on `ι → ℤˣ`. -/
theorem expect_sq_eq_sum_sq_walshCoeff {ι : Type*} [Fintype ι] (f : (ι → ℤˣ) → ℝ) :
    (𝔼 ε : ι → ℤˣ, f ε ^ 2) = ∑ S : Finset ι, walshCoeff f S ^ 2 := by
  have hpoint : ∀ ε : ι → ℤˣ,
      f ε ^ 2 = ∑ S : Finset ι, walshCoeff f S * (f ε * walshChar S ε) := fun ε ↦ by
    calc
      f ε ^ 2 = f ε * ∑ S : Finset ι, walshCoeff f S * walshChar S ε := by
        rw [sq, sum_walshCoeff_mul_walshChar]
      _ = ∑ S : Finset ι, walshCoeff f S * (f ε * walshChar S ε) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ ↦ by ring
  simp_rw [hpoint]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_expect, ← walshCoeff_def, sq]

/-- **Spectral variance formula** on the sign hypercube `ι → ℤˣ`: subtracting the squared mean
removes the empty-set Walsh mode. -/
theorem expect_sq_sub_sq_expect_eq_sum_walshCoeff {ι : Type*} [Fintype ι]
    (f : (ι → ℤˣ) → ℝ) :
    (𝔼 ε : ι → ℤˣ, f ε ^ 2) - (𝔼 ε : ι → ℤˣ, f ε) ^ 2 =
      ∑ S : Finset ι with S.Nonempty, walshCoeff f S ^ 2 := by
  rw [expect_sq_eq_sum_sq_walshCoeff,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι ↦ S.Nonempty)
      (fun S ↦ walshCoeff f S ^ 2)]
  have hempty : Finset.filter (fun S : Finset ι ↦ ¬S.Nonempty) Finset.univ = {∅} :=
    Finset.ext fun S ↦ by simp
  rw [hempty, Finset.sum_singleton, walshCoeff_empty]
  ring

end WalshFourier

section Poincare

/-- Coordinate sign-flip operator flipping the `i`-th coordinate of `ε : ι → ℤˣ`. -/
def flipSign {ι : Type*} [DecidableEq ι] (i : ι) (ε : ι → ℤˣ) : ι → ℤˣ :=
  Function.update ε i (-ε i)

/-- Defining update formula for `PaperLib.ProbabilityTheory.flipSign`. -/
theorem flipSign_def {ι : Type*} [DecidableEq ι] (i : ι) (ε : ι → ℤˣ) :
    flipSign i ε = Function.update ε i (-ε i) := by
  rfl

@[simp, grind =]
theorem flipSign_same {ι : Type*} [DecidableEq ι] (i : ι) (ε : ι → ℤˣ) :
    flipSign i ε i = -ε i := by
  simp [flipSign_def]

theorem flipSign_of_ne {ι : Type*} [DecidableEq ι] {i j : ι} (h : j ≠ i) (ε : ι → ℤˣ) :
    flipSign i ε j = ε j := by
  simp [flipSign_def, h]

@[simp, grind =]
theorem flipSign_flipSign {ι : Type*} [DecidableEq ι] (i : ι) (ε : ι → ℤˣ) :
    flipSign i (flipSign i ε) = ε := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [flipSign_def]
  · simp [flipSign_def, hj]

theorem involutive_flipSign {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Involutive (flipSign i : (ι → ℤˣ) → ι → ℤˣ) :=
  flipSign_flipSign i

@[simp]
theorem walshChar_flipSign {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) (ε : ι → ℤˣ) :
    walshChar S (flipSign i ε) = if i ∈ S then -walshChar S ε else walshChar S ε := by
  split_ifs with hi
  · rw [walshChar_def, walshChar_def, ← Finset.mul_prod_erase S _ hi,
      ← Finset.mul_prod_erase S _ hi, flipSign_same]
    have hrest : ∏ j ∈ S.erase i, ((flipSign i ε j : ℤ) : ℝ) =
        ∏ j ∈ S.erase i, ((ε j : ℤ) : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [flipSign_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    simp
  · rw [walshChar_def, walshChar_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    rw [flipSign_of_ne hji]

private lemma walshCoeff_sub_flipSign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℤˣ) → ℝ) (i : ι) (S : Finset ι) :
    walshCoeff (fun ε ↦ f ε - f (flipSign i ε)) S =
      if i ∈ S then 2 * walshCoeff f S else 0 := by
  rw [walshCoeff_def, ← univ_signCube_eq Pi.instFintype]
  simp_rw [sub_mul]
  rw [Finset.expect_sub_distrib]
  have hcomp : (𝔼 ε : ι → ℤˣ, f (flipSign i ε) * walshChar S ε) =
      𝔼 ε : ι → ℤˣ, f ε * walshChar S (flipSign i ε) :=
    Fintype.expect_equiv (involutive_flipSign i).toPerm
      (fun ε ↦ f (flipSign i ε) * walshChar S ε)
      (fun ε ↦ f ε * walshChar S (flipSign i ε))
      fun ε ↦ by simp
  rw [hcomp]
  simp_rw [walshChar_flipSign]
  split_ifs with hi
  · simp_rw [mul_neg]
    rw [Finset.expect_neg_distrib, univ_signCube_eq Pi.instFintype, ← walshCoeff_def]
    ring
  · ring

/-- **Discrete Dirichlet form identity** on the sign hypercube `ι → ℤˣ`:
`(1 / 4) * ∑ i, 𝔼_ε [(f(ε) - f(flipSign i ε))^2] = ∑ S, |S| * f̂(S)^2`. -/
theorem dirichlet_hypercube {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℤˣ) → ℝ) :
    (1 / 4 : ℝ) * ∑ i : ι, (𝔼 ε : ι → ℤˣ, (f ε - f (flipSign i ε)) ^ 2) =
      ∑ S : Finset ι, (S.card : ℝ) * walshCoeff f S ^ 2 := by
  have hcoord : ∀ i : ι,
      (𝔼 ε : ι → ℤˣ, (f ε - f (flipSign i ε)) ^ 2) =
        ∑ S : Finset ι, if i ∈ S then 4 * walshCoeff f S ^ 2 else 0 := fun i ↦ by
    rw [univ_signCube_eq Pi.instFintype,
      expect_sq_eq_sum_sq_walshCoeff (fun ε ↦ f ε - f (flipSign i ε))]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [walshCoeff_sub_flipSign]
    split_ifs <;> ring
  simp_rw [hcoord]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcard : (∑ x : ι, if x ∈ S then 4 * walshCoeff f S ^ 2 else 0) =
      (S.card : ℝ) * (4 * walshCoeff f S ^ 2) := by
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  ring

/-- **Standard Poincaré inequality** on the sign hypercube `ι → ℤˣ`. -/
theorem poincare_hypercube {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℤˣ) → ℝ) :
    (𝔼 ε : ι → ℤˣ, f ε ^ 2) - (𝔼 ε : ι → ℤˣ, f ε) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ i : ι, 𝔼 ε : ι → ℤˣ, (f ε - f (flipSign i ε)) ^ 2 := by
  rw [dirichlet_hypercube, univ_signCube_eq Pi.instFintype,
    expect_sq_sub_sq_expect_eq_sum_walshCoeff, Finset.sum_filter]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  split_ifs with hS
  · have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.one_le_card.2 hS
    nlinarith [sq_nonneg (walshCoeff f S)]
  · positivity

/-- **Sharp factor-`2` Poincaré inequality for antipodally even functions** on `ι → ℤˣ`:
if `∀ ε, f (-ε) = f ε`, every singleton Walsh mode vanishes, doubling the hypercube spectral gap. -/
theorem even_poincare_hypercube {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℤˣ) → ℝ} (hf : ∀ ε, f (-ε) = f ε) :
    2 * ((𝔼 ε : ι → ℤˣ, f ε ^ 2) - (𝔼 ε : ι → ℤˣ, f ε) ^ 2) ≤
      (1 / 4 : ℝ) * ∑ i : ι, 𝔼 ε : ι → ℤˣ, (f ε - f (flipSign i ε)) ^ 2 := by
  rw [dirichlet_hypercube, univ_signCube_eq Pi.instFintype,
    expect_sq_sub_sq_expect_eq_sum_walshCoeff, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  split_ifs with hS
  · by_cases h1 : S.card = 1
    · have hodd : Odd S.card := by rw [h1]; exact odd_one
      rw [walshCoeff_eq_zero_of_odd_card hf hodd]
      simp
    · have hge1 : 1 ≤ S.card := Finset.one_le_card.2 hS
      have hge2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ S.card)
      nlinarith [sq_nonneg (walshCoeff f S)]
  · positivity

/-- Sharpness of the evenness hypothesis in `PaperLib.ProbabilityTheory.even_poincare_hypercube`:
on `Fin 1 → ℤˣ`, the odd coordinate projection `w_{{0}}` violates the factor-`2` Poincaré bound. -/
theorem exists_not_even_poincare_hypercube :
    ∃ f : (Fin 1 → ℤˣ) → ℝ,
      (1 / 4 : ℝ) * (∑ i : Fin 1, 𝔼 ε : Fin 1 → ℤˣ, (f ε - f (flipSign i ε)) ^ 2) <
        2 * ((𝔼 ε : Fin 1 → ℤˣ, f ε ^ 2) - (𝔼 ε : Fin 1 → ℤˣ, f ε) ^ 2) := by
  refine ⟨walshChar ({0} : Finset (Fin 1)), ?_⟩
  have hmean : (𝔼 ε : Fin 1 → ℤˣ, walshChar ({0} : Finset (Fin 1)) ε) = 0 := by
    rw [univ_signCube_eq Pi.instFintype, expect_walshChar,
      ite_eq_right (Finset.singleton_ne_empty (0 : Fin 1))]
  have hsq : (𝔼 ε : Fin 1 → ℤˣ, walshChar ({0} : Finset (Fin 1)) ε ^ 2) = 1 := by
    simp_rw [walshChar_sq]
    simp
  have hdir : (1 / 4 : ℝ) *
      (∑ i : Fin 1, 𝔼 ε : Fin 1 → ℤˣ,
        (walshChar ({0} : Finset (Fin 1)) ε -
          walshChar ({0} : Finset (Fin 1)) (flipSign i ε)) ^ 2) = 1 := by
    rw [Fin.sum_univ_one]
    have hdiff : ∀ ε : Fin 1 → ℤˣ,
        (walshChar ({0} : Finset (Fin 1)) ε -
          walshChar ({0} : Finset (Fin 1)) (flipSign 0 ε)) ^ 2 = 4 := fun ε ↦ by
      rw [walshChar_flipSign]
      simp only [Finset.mem_singleton, ↓reduceIte, sub_neg_eq_add]
      calc
        (walshChar ({0} : Finset (Fin 1)) ε + walshChar ({0} : Finset (Fin 1)) ε) ^ 2
          = 4 * walshChar ({0} : Finset (Fin 1)) ε ^ 2 := by ring
        _ = 4 := by rw [walshChar_sq, mul_one]
    simp_rw [hdiff]
    norm_num
  rw [hdir, hsq, hmean]
  norm_num

end Poincare

/-! ### 2. Rademacher First Moment and Sharp $L^1$ Khintchine Inequality -/

section RademacherFirstMoment

variable {ι κ 𝕜 E : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E]

/-- The Rademacher first moment `R₁(y) = 𝔼_ε ‖∑ i, ε i • y i‖` of a finite family `y` in a
seminormed abelian group `E`. -/
def rademacherFirstMoment (y : ι → E) : ℝ :=
  𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖

/-- Defining uniform sign-cube average of `PaperLib.ProbabilityTheory.rademacherFirstMoment`. -/
theorem rademacherFirstMoment_def (y : ι → E) :
    rademacherFirstMoment y = 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ := by
  rfl

/-- Rademacher first moments are nonnegative. -/
theorem rademacherFirstMoment_nonneg (y : ι → E) : 0 ≤ rademacherFirstMoment y :=
  Finset.expect_nonneg fun _ _ ↦ norm_nonneg _

/-- The zero family has Rademacher first moment zero. -/
@[simp]
theorem rademacherFirstMoment_zero : rademacherFirstMoment (0 : ι → E) = 0 := by
  simp [rademacherFirstMoment_def]

/-- A family over an empty index type has Rademacher first moment zero. -/
@[simp]
theorem rademacherFirstMoment_of_isEmpty [IsEmpty ι] (y : ι → E) :
    rademacherFirstMoment y = 0 := by
  simp [rademacherFirstMoment_def]

/-- Reindexing a family along an equivalence preserves its Rademacher first moment. -/
theorem rademacherFirstMoment_comp_equiv (e : κ ≃ ι) (y : ι → E) :
    rademacherFirstMoment (y ∘ e) = rademacherFirstMoment y := by
  classical
  rw [rademacherFirstMoment_def, rademacherFirstMoment_def,
    ← univ_signCube_eq Pi.instFintype, ← univ_signCube_eq Pi.instFintype]
  refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl ℤˣ)) _ _ fun δ ↦ ?_
  rw [← e.sum_comp]
  simp

/-- Scalar multiplication scales the Rademacher first moment by `‖c‖`. -/
theorem rademacherFirstMoment_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) (y : ι → E) :
    rademacherFirstMoment (fun i ↦ c • y i) = ‖c‖ * rademacherFirstMoment y := by
  have hs : ∀ ε : ι → ℤˣ, ∑ i, ε i • c • y i = c • ∑ i, ε i • y i := fun ε ↦ by
    rw [smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [rademacherFirstMoment_def, rademacherFirstMoment_def]
  simp_rw [hs, norm_smul, ← Finset.mul_expect]

/-- Cauchy--Schwarz comparison `R₁(y) ≤ R₂(y)` between the Rademacher first and second moments. -/
theorem rademacherFirstMoment_le_rademacherSecondMoment [DecidableEq ι] (y : ι → E) :
    rademacherFirstMoment y ≤ rademacherSecondMoment y := by
  rw [rademacherSecondMoment_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [rademacherFirstMoment_def, univ_signCube_eq (Pi.instFintype (α := ι) (β := fun _ ↦ ℤˣ))]
  have hvar := expect_sq_sub_sq_expect_eq_sum_walshCoeff (fun ε : ι → ℤˣ ↦ ‖∑ i, ε i • y i‖)
  have hsum_nonneg :
      0 ≤ ∑ S : Finset ι with S.Nonempty,
        walshCoeff (fun ε : ι → ℤˣ ↦ ‖∑ i, ε i • y i‖) S ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end RademacherFirstMoment

section InnerProductSpace

variable {ι 𝕜 H : Type*} [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
include 𝕜 in
/-- **Szarek--Latała--Oleszkiewicz sharp $L^1$ Khintchine inequality in inner product spaces**:
for any finite family `y : ι → H` in a real or complex inner product space,
`(1 / √2) * ‖WithLp.toLp 2 y‖ ≤ rademacherFirstMoment y ≤ ‖WithLp.toLp 2 y‖`. -/
theorem khintchine_l1_innerProductSpace (y : ι → H) :
    (1 / √2) * ‖WithLp.toLp 2 y‖ ≤ rademacherFirstMoment y ∧
      rademacherFirstMoment y ≤ ‖WithLp.toLp 2 y‖ := by
  classical
  refine ⟨?_, (rademacherFirstMoment_le_rademacherSecondMoment y).trans_eq
    (rademacherSecondMoment_eq_norm_toLp_two 𝕜 y)⟩
  let f : (ι → ℤˣ) → ℝ := fun ε ↦ ‖∑ i, ε i • y i‖
  have hf_even : ∀ ε : ι → ℤˣ, f (-ε) = f ε := fun ε ↦ by
    change ‖∑ i, (-ε) i • y i‖ = ‖∑ i, ε i • y i‖
    have hsum : ∑ i, (-ε) i • y i = -∑ i, ε i • y i := by
      simp [Units.smul_def]
    rw [hsum, norm_neg]
  have hf_lip : ∀ (i : ι) (ε : ι → ℤˣ), (f ε - f (flipSign i ε)) ^ 2 ≤ 4 * ‖y i‖ ^ 2 := by
    intro i ε
    have hsub : (∑ j, ε j • y j) - (∑ j, flipSign i ε j • y j) =
        ε i • y i + ε i • y i := by
      rw [← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have herase : ∑ j ∈ Finset.univ.erase i, (ε j • y j - flipSign i ε j • y j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [flipSign_of_ne (Finset.ne_of_mem_erase hj), sub_self]
      rw [herase, add_zero, flipSign_same]
      simp only [Units.smul_def, Units.val_neg, neg_zsmul, sub_neg_eq_add]
    have habs : |f ε - f (flipSign i ε)| ≤ 2 * ‖y i‖ := by
      calc
        |f ε - f (flipSign i ε)|
          ≤ ‖(∑ j, ε j • y j) - ∑ j, flipSign i ε j • y j‖ := abs_norm_sub_norm_le _ _
        _ = ‖ε i • y i + ε i • y i‖ := by rw [hsub]
        _ ≤ ‖ε i • y i‖ + ‖ε i • y i‖ := norm_add_le _ _
        _ = 2 * ‖y i‖ := by rw [norm_units_zsmul, two_mul]
    have hsq : (f ε - f (flipSign i ε)) ^ 2 ≤ (2 * ‖y i‖) ^ 2 :=
      sq_le_sq.mpr (habs.trans_eq (abs_of_nonneg (by positivity)).symm)
    linarith
  have hdir_le :
      (1 / 4 : ℝ) * (∑ i : ι, 𝔼 ε : ι → ℤˣ, (f ε - f (flipSign i ε)) ^ 2) ≤
        ∑ i : ι, ‖y i‖ ^ 2 := by
    have hexp_le : ∀ i : ι, (𝔼 ε : ι → ℤˣ, (f ε - f (flipSign i ε)) ^ 2) ≤ 4 * ‖y i‖ ^ 2 :=
      fun i ↦ Finset.expect_le Finset.univ_nonempty fun ε _ ↦ hf_lip i ε
    calc
      (1 / 4 : ℝ) * (∑ i : ι, 𝔼 ε : ι → ℤˣ, (f ε - f (flipSign i ε)) ^ 2)
        ≤ (1 / 4 : ℝ) * ∑ i : ι, 4 * ‖y i‖ ^ 2 := by
          gcongr with i
          exact hexp_le i
      _ = ∑ i : ι, ‖y i‖ ^ 2 := by
          rw [← Finset.mul_sum]
          ring
  have hpoin := (even_poincare_hypercube hf_even).trans hdir_le
  have hf_sq : (𝔼 ε : ι → ℤˣ, f ε ^ 2) = ∑ i : ι, ‖y i‖ ^ 2 :=
    expect_norm_sum_units_smul_sq 𝕜 y
  have hf_mean : (𝔼 ε : ι → ℤˣ, f ε) = rademacherFirstMoment y := by
    rw [rademacherFirstMoment_def, univ_signCube_eq Pi.instFintype]
  rw [hf_sq, hf_mean] at hpoin
  have hsq_bound : ((1 / √2) * ‖WithLp.toLp 2 y‖) ^ 2 ≤ rademacherFirstMoment y ^ 2 := by
    rw [PiLp.norm_eq_of_L2, mul_pow, div_pow, one_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    linarith
  have hnonneg_lhs : 0 ≤ (1 / √2) * ‖WithLp.toLp 2 y‖ := by positivity
  have hnonneg_rhs : 0 ≤ rademacherFirstMoment y := rademacherFirstMoment_nonneg y
  nlinarith [sq_nonneg (rademacherFirstMoment y - (1 / √2) * ‖WithLp.toLp 2 y‖)]

/-- **Sharp scalar $L^1$ Khintchine inequality**: for every finite real family `a : ι → ℝ`,
`(1 / √2) * √(∑ i, a i ^ 2) ≤ 𝔼_ε |∑ i, ε i * a i| ≤ √(∑ i, a i ^ 2)`. -/
theorem khintchine_l1_real (a : ι → ℝ) :
    (1 / √2) * √(∑ i, a i ^ 2) ≤ (𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ) * a i|) ∧
      (𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ) * a i|) ≤ √(∑ i, a i ^ 2) := by
  have h := khintchine_l1_innerProductSpace ℝ a
  have hr1 : rademacherFirstMoment a = 𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ) * a i| := by
    rw [rademacherFirstMoment_def]
    simp [Units.smul_def, Real.norm_eq_abs]
  have hl2 : ‖WithLp.toLp 2 a‖ = √(∑ i, a i ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  rwa [hr1, hl2] at h

variable (𝕜) in
include 𝕜 in
/-- **Sharpness equality witness for `1 / √2`**: for any `v : H` in an inner product space,
`rademacherFirstMoment ![v, v] = ‖v‖ = (1 / √2) * ‖WithLp.toLp 2 ![v, v]‖`. -/
theorem rademacherFirstMoment_fin_two_const (v : H) :
    rademacherFirstMoment ![v, v] = ‖v‖ ∧
      rademacherFirstMoment ![v, v] = (1 / √2) * ‖WithLp.toLp 2 ![v, v]‖ := by
  have h2v : ‖v + v‖ = 2 * ‖v‖ := by
    have hsmul : v + v = (2 : 𝕜) • v := by rw [← one_add_one_eq_two, add_smul, one_smul]
    rw [hsmul, norm_smul, RCLike.norm_ofNat]
  have hneg2v : ‖-v + -v‖ = 2 * ‖v‖ := by
    rw [← neg_add, norm_neg, h2v]
  have hr1 : rademacherFirstMoment ![v, v] = ‖v‖ := by
    rw [rademacherFirstMoment_def, ← univ_signCube_eq Pi.instFintype,
      Fintype.expect_eq_sum_div_card, card_signCube Pi.instFintype, Fintype.card_fin]
    let e : (Fin 2 → ℤˣ) ≃ ℤˣ × ℤˣ :=
      { toFun := fun ε ↦ (ε 0, ε 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun ε ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hequiv : (∑ ε : Fin 2 → ℤˣ, ‖∑ i : Fin 2, ε i • ![v, v] i‖) =
        ∑ p : ℤˣ × ℤˣ, ‖p.1 • v + p.2 • v‖ :=
      Fintype.sum_equiv e _ _ fun ε ↦ by rw [Fin.sum_univ_two]; rfl
    have hunits : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    rw [hequiv, Fintype.sum_prod_type, hunits]
    simp only [Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1), Units.smul_def, Units.val_one,
      Units.val_neg, one_zsmul, neg_one_zsmul, add_neg_cancel, neg_add_cancel, norm_zero, h2v,
      hneg2v, Nat.cast_pow, Nat.cast_ofNat]
    ring
  refine ⟨hr1, ?_⟩
  rw [hr1, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← two_mul (‖v‖ ^ 2), Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg v)]
  have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp [hne]

/-- Concrete positive real witness `y = ![1, 1]` attaining the lower constant `1 / √2` in
`PaperLib.ProbabilityTheory.khintchine_l1_innerProductSpace`. -/
theorem rademacherFirstMoment_fin_two_one :
    rademacherFirstMoment ![(1 : ℝ), 1] = 1 ∧
      rademacherFirstMoment ![(1 : ℝ), 1] = (1 / √2) * ‖WithLp.toLp 2 ![(1 : ℝ), 1]‖ ∧
      0 < rademacherFirstMoment ![(1 : ℝ), 1] := by
  obtain ⟨h1, h2⟩ := rademacherFirstMoment_fin_two_const ℝ (1 : ℝ)
  simp only [norm_one] at h1
  exact ⟨h1, h2, by linarith⟩

end InnerProductSpace

/-! ### 3. Measure-Theoretic Rademacher Transfer and Marcinkiewicz--Zygmund $L^1$ Inequality -/

private lemma integral_pi_rademacherMeasure {ι : Type*} [Fintype ι] {g : (ι → ℝ) → ℝ}
    (hg : Measurable g) :
    ∫ x, g x ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) =
      𝔼 σ : ι → ℤˣ, g (fun i ↦ ((σ i : ℤ) : ℝ)) := by
  classical
  let mUnits : MeasurableSpace ℤˣ := ⊤
  have hdiscUnits : DiscreteMeasurableSpace ℤˣ := ⟨fun _ ↦ trivial⟩
  let ν : Measure ℤˣ :=
    (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℤˣ) + (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℤˣ)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, _root_.add_apply, _root_.smul_apply, MeasurableSet.univ, Measure.dirac_apply',
      Set.indicator_univ]
    norm_num [ENNReal.inv_two_add_inv_two]
  let φ : ℤˣ → ℝ := fun u ↦ ((u : ℤ) : ℝ)
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hφ_map : ν.map φ = rademacherMeasure := by
    rw [rademacherMeasure_eq]
    simp only [ν, Measure.map_add _ _ hφ_meas, Measure.map_smul _ hφ_meas.aemeasurable,
      Measure.map_dirac' hφ_meas]
    norm_num [φ]
  let Q : Measure (ι → ℤˣ) := Measure.pi fun _ : ι ↦ ν
  have hindQ : iIndepFun (fun i (σ : ι → ℤˣ) ↦ φ (σ i)) Q :=
    (iIndepFun_pi (μ := fun _ : ι ↦ ν) fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ ↦ φ) fun _ ↦ hφ_meas
  have hlawQ : ∀ i : ι, HasLaw (fun σ : ι → ℤˣ ↦ φ (σ i)) rademacherMeasure Q := fun i ↦ by
    refine ⟨(hφ_meas.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    have heval : Q.map (fun σ : ι → ℤˣ ↦ σ i) = ν :=
      (measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq
    rw [show (fun σ : ι → ℤˣ ↦ φ (σ i)) = φ ∘ (fun σ : ι → ℤˣ ↦ σ i) from rfl,
      ← Measure.map_map hφ_meas (measurable_pi_apply i), heval, hφ_map]
  have hpi_law : HasLaw (fun (σ : ι → ℤˣ) (i : ι) ↦ φ (σ i))
      (Measure.pi fun _ : ι ↦ rademacherMeasure) Q :=
    hindQ.hasLaw_pi hlawQ
  have hν_singleton : ∀ u : ℤˣ, ν {u} = (2 : ℝ≥0∞)⁻¹ := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      · simp only [ν, _root_.add_apply, _root_.smul_apply, MeasurableSet.singleton,
          Measure.dirac_apply', Set.mem_singleton_iff, Set.indicator]
        norm_num
  have hQ_singleton : ∀ σ : ι → ℤˣ, Q {σ} = ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := fun σ ↦ by
    have hset : ({σ} : Set (ι → ℤˣ)) = Set.univ.pi fun i ↦ {σ i} := by
      ext τ
      simp [funext_iff]
    rw [hset, Measure.pi_pi]
    simp_rw [hν_singleton]
    rw [Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]
  have hQ_real : ∀ σ : ι → ℤˣ, Q.real {σ} = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := fun σ ↦ by
    rw [Measure.real, hQ_singleton σ, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  calc
    ∫ x, g x ∂(Measure.pi fun _ : ι ↦ rademacherMeasure)
      = ∫ σ, g (fun i ↦ φ (σ i)) ∂Q := by
          rw [← hpi_law.map_eq, integral_map hpi_law.aemeasurable hg.aestronglyMeasurable]
    _ = ∑ σ : ι → ℤˣ, Q.real {σ} • g (fun i ↦ φ (σ i)) :=
          integral_fintype Integrable.of_finite
    _ = 𝔼 σ : ι → ℤˣ, g (fun i ↦ φ (σ i)) := by
          simp_rw [hQ_real, smul_eq_mul, ← Finset.mul_sum]
          rw [← univ_signCube_eq Pi.instFintype, Fintype.expect_eq_sum_div_card,
            card_signCube Pi.instFintype, div_eq_inv_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **Measure-theoretic $L^1$ Khintchine inequality** for mutually independent Rademacher random
variables: if `ε : ι → Ω → ℝ` is `iIndepFun` under `P` and each `ε i` has law `rademacherMeasure`,
then `(1 / √2) * √(∑ i, a i ^ 2) ≤ ∫ ω, |∑ i, ε i ω * a i| ∂P ≤ √(∑ i, a i ^ 2)`. -/
theorem khintchine_l1_of_hasLaw_rademacherMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) (a : ι → ℝ) :
    (1 / √2) * √(∑ i, a i ^ 2) ≤ (∫ ω, |∑ i, ε i ω * a i| ∂P) ∧
      (∫ ω, |∑ i, ε i ω * a i| ∂P) ≤ √(∑ i, a i ^ 2) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hne
  · simp
  · obtain ⟨i₀⟩ := hne
    let hProbP : IsProbabilityMeasure P := (hε i₀).isProbabilityMeasure
    let g : (ι → ℝ) → ℝ := fun x ↦ |∑ i, x i * a i|
    have hg : Measurable g := by fun_prop
    have hpi : HasLaw (fun ω i ↦ ε i ω) (Measure.pi fun _ : ι ↦ rademacherMeasure) P :=
      hind.hasLaw_pi hε
    have hint_eq : (∫ ω, |∑ i, ε i ω * a i| ∂P) =
        𝔼 σ : ι → ℤˣ, |∑ i, ((σ i : ℤ) : ℝ) * a i| := by
      calc
        (∫ ω, |∑ i, ε i ω * a i| ∂P)
          = ∫ x, g x ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) := by
              rw [← hpi.map_eq, integral_map hpi.aemeasurable hg.aestronglyMeasurable]
        _ = 𝔼 σ : ι → ℤˣ, |∑ i, ((σ i : ℤ) : ℝ) * a i| :=
              integral_pi_rademacherMeasure hg
    rw [hint_eq]
    exact khintchine_l1_real a

/-- Combining two mutually independent families on `(Ω, P)` and `(Ω', Q)` along the two factors of
`(Ω × Ω', P.prod Q)` yields a mutually independent family indexed by `ι ⊕ κ`. -/
theorem iIndepFun.sumElim_prod {Ω Ω' ι κ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {Y : ι → Ω → E} {Z : κ → Ω' → E}
    (hY : iIndepFun Y P) (hZ : iIndepFun Z Q) :
    iIndepFun (Sum.elim (fun i (z : Ω × Ω') ↦ Y i z.1) (fun j (z : Ω × Ω') ↦ Z j z.2))
      (P.prod Q) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset ι := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset κ := S.preimage Sum.inr Sum.inr_injective.injOn
  let W : ι ⊕ κ → Ω × Ω' → E :=
    Sum.elim (fun i z ↦ Y i z.1) (fun j z ↦ Z j z.2)
  have hinter : (⋂ k ∈ S, W k ⁻¹' sets k) =
      (⋂ i ∈ S₁, Y i ⁻¹' sets (Sum.inl i)) ×ˢ (⋂ j ∈ S₂, Z j ⁻¹' sets (Sum.inr j)) := by
    ext ⟨ω, ω'⟩
    simp only [Set.mem_iInter, Set.mem_prod, S₁, S₂, Finset.mem_preimage, Set.mem_preimage, W]
    constructor
    · intro h
      exact ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩
    · rintro ⟨h1, h2⟩ (i | j) hk
      · exact h1 i hk
      · exact h2 j hk
  have hY_mul := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hY S₁
    (sets := fun i ↦ sets (Sum.inl i)) (fun i hi ↦ hsets (Sum.inl i) (Finset.mem_preimage.1 hi))
  have hZ_mul := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hZ S₂
    (sets := fun j ↦ sets (Sum.inr j)) (fun j hj ↦ hsets (Sum.inr j) (Finset.mem_preimage.1 hj))
  have hmarg₁ : ∀ i : ι, (P.prod Q) (W (Sum.inl i) ⁻¹' sets (Sum.inl i)) =
      P (Y i ⁻¹' sets (Sum.inl i)) := fun i ↦ by
    have hpre : W (Sum.inl i) ⁻¹' sets (Sum.inl i) = (Y i ⁻¹' sets (Sum.inl i)) ×ˢ Set.univ := by
      ext ⟨ω, ω'⟩; simp [W]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hmarg₂ : ∀ j : κ, (P.prod Q) (W (Sum.inr j) ⁻¹' sets (Sum.inr j)) =
      Q (Z j ⁻¹' sets (Sum.inr j)) := fun j ↦ by
    have hpre : W (Sum.inr j) ⁻¹' sets (Sum.inr j) = Set.univ ×ˢ (Z j ⁻¹' sets (Sum.inr j)) := by
      ext ⟨ω, ω'⟩; simp [W]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  have hS_union : S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      S₂.map ⟨Sum.inr, Sum.inr_injective⟩ :=
    Finset.ext fun x ↦ by rcases x with i | j <;> simp [S₁, S₂]
  have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.1 hx₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_map.1 hx₂ with ⟨j, _, h⟩
    cases h
  rw [hinter, Measure.prod_prod, hY_mul, hZ_mul, hS_union, Finset.prod_union hdisj,
    Finset.prod_map, Finset.prod_map]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (hmarg₁ i).symm
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (hmarg₂ j).symm

private lemma sqrt_sum_sq_le_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    √(∑ i, x i ^ 2) ≤ ∑ i, |x i| := by
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hsq : ∀ s : Finset ι, ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, |x i|) ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hnonneg : 0 ≤ ∑ i ∈ s, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have habs : x a ^ 2 = |x a| ^ 2 := (sq_abs (x a)).symm
      nlinarith [abs_nonneg (x a)]
  exact hsq Finset.univ

private lemma integral_expect_signCube {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {f : (ι → ℤˣ) → Ω → ℝ} (hf : ∀ ε, Integrable (f ε) P) :
    (∫ ω, (𝔼 ε : ι → ℤˣ, f ε ω) ∂P) = 𝔼 ε : ι → ℤˣ, ∫ ω, f ε ω ∂P := by
  classical
  rw [← univ_signCube_eq Pi.instFintype, ← univ_signCube_eq Pi.instFintype]
  simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ ↦ hf ε]

private lemma integral_prod_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) :
    (∫ z : Ω × Ω, g z.1 ∂P.prod P) = ∫ ω, g ω ∂P := by
  calc
    (∫ z : Ω × Ω, g z.1 ∂P.prod P)
      = ∫ ω, g ω ∂((P.prod P).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ ω, g ω ∂P := by rw [(measurePreserving_fst (μ := P) (ν := P)).map_eq]

private lemma integral_prod_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) :
    (∫ z : Ω × Ω, g z.2 ∂P.prod P) = ∫ ω, g ω ∂P := by
  calc
    (∫ z : Ω × Ω, g z.2 ∂P.prod P)
      = ∫ ω, g ω ∂((P.prod P).map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ ω, g ω ∂P := by rw [(measurePreserving_snd (μ := P) (ν := P)).map_eq]

private lemma integral_abs_sum_symmetrization_bounds_of_measurable {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {Y' : ι → Ω → ℝ}
    (hind' : iIndepFun Y' P) (hY'_meas : ∀ i, Measurable (Y' i))
    (hint' : ∀ i, Integrable (Y' i) P) (hmean' : ∀ i, ∫ ω, Y' i ω ∂P = 0) :
    (1 / 2 : ℝ) * (𝔼 ε : ι → ℤˣ, ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω| ∂P) ≤
        ∫ ω, |∑ i, Y' i ω| ∂P ∧
      ∫ ω, |∑ i, Y' i ω| ∂P ≤
        2 * (𝔼 ε : ι → ℤˣ, ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω| ∂P) := by
  let μ : Measure (Ω × Ω) := P.prod P
  let X : ι → Ω × Ω → ℝ := fun i z ↦ Y' i z.1
  let X' : ι → Ω × Ω → ℝ := fun i z ↦ Y' i z.2
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (hY'_meas i).comp measurable_fst
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hY'_meas i).comp measurable_snd
  have hmp₁ : MeasurePreserving Prod.fst μ P := measurePreserving_fst
  have hmp₂ : MeasurePreserving Prod.snd μ P := measurePreserving_snd
  have hid : ∀ i, IdentDistrib (X i) (X' i) μ μ := fun i ↦
    { aemeasurable_fst := (hX_meas i).aemeasurable
      aemeasurable_snd := (hX'_meas i).aemeasurable
      map_eq := by
        change μ.map ((Y' i) ∘ Prod.fst) = μ.map ((Y' i) ∘ Prod.snd)
        rw [← Measure.map_map (hY'_meas i) measurable_fst,
          ← Measure.map_map (hY'_meas i) measurable_snd, hmp₁.map_eq, hmp₂.map_eq] }
  have hind_sum : iIndepFun (Sum.elim X X') μ := iIndepFun.sumElim_prod hind' hind'
  have hintX : ∀ i, Integrable (X i) μ := fun i ↦ hmp₁.integrable_comp_of_integrable (hint' i)
  have hintX' : ∀ i, Integrable (X' i) μ := fun i ↦ hmp₂.integrable_comp_of_integrable (hint' i)
  have h0X' : ∀ i, ∫ z, X' i z ∂μ = 0 := fun i ↦ by
    change ∫ z, Y' i z.2 ∂(P.prod P) = 0
    rw [integral_prod_snd (hY'_meas i), hmean' i]
  have hconv_abs : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
      (abs_add_le _ _).trans_eq (by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩
  have hswap : ∀ ε : ι → ℤˣ,
      (∫ z, |∑ i, ((ε i : ℤ) : ℝ) * (X i z - X' i z)| ∂μ) =
        ∫ z, |∑ i, (X i z - X' i z)| ∂μ := fun ε ↦ by
    have hmap := hind_sum.map_fun_mul_sub_eq_of_identDistrib hid hX_meas hX'_meas
      (fun i ↦ ((ε i : ℤ) : ℝ)) (fun i ↦ cast_unit_eq_one_or_neg_one (ε i))
    let G : (ι → ℝ) → ℝ := fun v ↦ |∑ i, v i|
    have hG : Measurable G := by fun_prop
    have hV : Measurable fun z i ↦ ((ε i : ℤ) : ℝ) * (X i z - X' i z) :=
      Measurable.of_eval fun i ↦ measurable_const.mul ((hX_meas i).sub (hX'_meas i))
    have hD : Measurable fun z i ↦ X i z - X' i z :=
      Measurable.of_eval fun i ↦ (hX_meas i).sub (hX'_meas i)
    calc
      (∫ z, |∑ i, ((ε i : ℤ) : ℝ) * (X i z - X' i z)| ∂μ)
        = ∫ v, G v ∂(μ.map fun z i ↦ ((ε i : ℤ) : ℝ) * (X i z - X' i z)) :=
            (integral_map hV.aemeasurable hG.aestronglyMeasurable).symm
      _ = ∫ v, G v ∂(μ.map fun z i ↦ X i z - X' i z) := by rw [hmap]
      _ = ∫ z, |∑ i, (X i z - X' i z)| ∂μ :=
            integral_map hD.aemeasurable hG.aestronglyMeasurable
  have hint_absX : Integrable (fun z ↦ |∑ i, X i z|) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hintX i).abs
  have hint_absX' : Integrable (fun z ↦ |∑ i, X' i z|) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hintX' i).abs
  have hint_absDiff : Integrable (fun z ↦ |∑ i, (X i z - X' i z)|) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hintX i).sub (hintX' i)).abs
  have hmeas_sumY : Measurable (fun ω ↦ |∑ i, Y' i ω|) := by fun_prop
  have hfub₁ : (∫ z, |∑ i, X i z| ∂μ) = ∫ ω, |∑ i, Y' i ω| ∂P :=
    integral_prod_fst (g := fun ω ↦ |∑ i, Y' i ω|) hmeas_sumY
  have hfub₂ : (∫ z, |∑ i, X' i z| ∂μ) = ∫ ω, |∑ i, Y' i ω| ∂P :=
    integral_prod_snd (g := fun ω ↦ |∑ i, Y' i ω|) hmeas_sumY
  constructor
  · have hdiff_le_two :
        (∫ z, |∑ i, (X i z - X' i z)| ∂μ) ≤ 2 * ∫ ω, |∑ i, Y' i ω| ∂P := by
      have htri : ∀ z : Ω × Ω,
          |∑ i, (X i z - X' i z)| ≤ |∑ i, X i z| + |∑ i, X' i z| := fun z ↦ by
        rw [Finset.sum_sub_distrib]
        exact abs_sub _ _
      calc
        (∫ z, |∑ i, (X i z - X' i z)| ∂μ)
          ≤ ∫ z, (|∑ i, X i z| + |∑ i, X' i z|) ∂μ :=
              integral_mono hint_absDiff (hint_absX.add hint_absX') htri
        _ = (∫ z, |∑ i, X i z| ∂μ) + ∫ z, |∑ i, X' i z| ∂μ :=
              integral_add hint_absX hint_absX'
        _ = 2 * ∫ ω, |∑ i, Y' i ω| ∂P := by rw [hfub₁, hfub₂, two_mul]
    have hpoint_ε : ∀ ε : ι → ℤˣ,
        (∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω| ∂P) ≤ 2 * ∫ ω, |∑ i, Y' i ω| ∂P := fun ε ↦ by
      let Xε : ι → Ω × Ω → ℝ := fun i z ↦ ((ε i : ℤ) : ℝ) * X i z
      let Xε' : ι → Ω × Ω → ℝ := fun i z ↦ ((ε i : ℤ) : ℝ) * X' i z
      have hXε_meas : ∀ i, Measurable (Xε i) := fun i ↦ measurable_const.mul (hX_meas i)
      have hXε'_meas : ∀ i, Measurable (Xε' i) := fun i ↦ measurable_const.mul (hX'_meas i)
      have hind_ε : IndepFun (fun z i ↦ Xε i z) (fun z i ↦ Xε' i z) μ :=
        (hind_sum.indepFun_fun_sumElim hX_meas hX'_meas).comp
          (by fun_prop : Measurable fun (v : ι → ℝ) (i : ι) ↦ ((ε i : ℤ) : ℝ) * v i)
          (by fun_prop : Measurable fun (v : ι → ℝ) (i : ι) ↦ ((ε i : ℤ) : ℝ) * v i)
      have hdesym := ConvexOn.integral_comp_sum_le_integral_comp_sum_sub hconv_abs
        hind_ε hXε_meas hXε'_meas (fun i ↦ (hintX' i).const_mul _)
        (fun i ↦ by simp only [Xε', integral_const_mul, h0X' i, mul_zero])
        (integrable_finsetSum Finset.univ fun i _ ↦ (hintX i).const_mul _).abs
        (integrable_finsetSum Finset.univ fun i _ ↦
          ((hintX i).const_mul _).sub ((hintX' i).const_mul _)).abs
      have hmeas_ε : Measurable (fun ω ↦ |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) := by fun_prop
      have hfub_ε : (∫ z, |∑ i, Xε i z| ∂μ) =
          ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω| ∂P :=
        integral_prod_fst (g := fun ω ↦ |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) hmeas_ε
      have hsub_ε : (fun z ↦ |∑ i, (Xε i z - Xε' i z)|) =
          fun z ↦ |∑ i, ((ε i : ℤ) : ℝ) * (X i z - X' i z)| := by
        ext z
        simp_rw [Xε, Xε', ← mul_sub]
      rw [hfub_ε, hsub_ε, hswap ε] at hdesym
      exact hdesym.trans hdiff_le_two
    have hexp_le := Finset.expect_le Finset.univ_nonempty fun ε _ ↦ hpoint_ε ε
    linarith
  · have hdesym₀ := ConvexOn.integral_comp_sum_le_integral_comp_sum_sub hconv_abs
      (hind_sum.indepFun_fun_sumElim hX_meas hX'_meas) hX_meas hX'_meas hintX' h0X'
      hint_absX hint_absDiff
    rw [hfub₁] at hdesym₀
    have hpoint_up : ∀ ε : ι → ℤˣ,
        (∫ z, |∑ i, (X i z - X' i z)| ∂μ) ≤
          2 * ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω| ∂P := fun ε ↦ by
      rw [← hswap ε]
      have h1 : Integrable (fun z ↦ |∑ i, ((ε i : ℤ) : ℝ) * X i z|) μ :=
        (integrable_finsetSum Finset.univ fun i _ ↦ (hintX i).const_mul _).abs
      have h2 : Integrable (fun z ↦ |∑ i, ((ε i : ℤ) : ℝ) * X' i z|) μ :=
        (integrable_finsetSum Finset.univ fun i _ ↦ (hintX' i).const_mul _).abs
      have h12 : Integrable (fun z ↦ |∑ i, ((ε i : ℤ) : ℝ) * (X i z - X' i z)|) μ :=
        (integrable_finsetSum Finset.univ fun i _ ↦
          ((hintX i).sub (hintX' i)).const_mul _).abs
      have hmeas_ε : Measurable (fun ω ↦ |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) := by fun_prop
      have hf₁ := integral_prod_fst (P := P)
        (g := fun ω ↦ |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) hmeas_ε
      have hf₂ := integral_prod_snd (P := P)
        (g := fun ω ↦ |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) hmeas_ε
      have htri : ∀ z : Ω × Ω,
          |∑ i, ((ε i : ℤ) : ℝ) * (X i z - X' i z)| ≤
            |∑ i, ((ε i : ℤ) : ℝ) * X i z| + |∑ i, ((ε i : ℤ) : ℝ) * X' i z| := fun z ↦ by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib]
        exact abs_sub _ _
      calc
        (∫ z, |∑ i, ((ε i : ℤ) : ℝ) * (X i z - X' i z)| ∂μ)
          ≤ ∫ z, (|∑ i, ((ε i : ℤ) : ℝ) * X i z| + |∑ i, ((ε i : ℤ) : ℝ) * X' i z|) ∂μ :=
              integral_mono h12 (h1.add h2) htri
        _ = (∫ z, |∑ i, ((ε i : ℤ) : ℝ) * X i z| ∂μ) +
              ∫ z, |∑ i, ((ε i : ℤ) : ℝ) * X' i z| ∂μ :=
              integral_add h1 h2
        _ = 2 * ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω| ∂P := by rw [hf₁, hf₂, two_mul]
    have hexp_up : (∫ z, |∑ i, (X i z - X' i z)| ∂μ) ≤
        2 * (𝔼 ε : ι → ℤˣ, ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω| ∂P) := by
      rw [Finset.mul_expect]
      exact Finset.le_expect Finset.univ_nonempty fun ε _ ↦ hpoint_up ε
    exact hdesym₀.trans hexp_up

/-- **Two-sided $L^1$ Rademacher symmetrization--desymmetrization inequality**: for mutually
independent integrable centered real random variables `Y : ι → Ω → ℝ`, the expected absolute sum is
sandwiched within factors of `1 / 2` and `2` of its randomized sign-cube average. -/
theorem iIndepFun.integral_abs_sum_symmetrization_bounds {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ}
    (hind : iIndepFun Y P) (hint : ∀ i, Integrable (Y i) P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) :
    (1 / 2 : ℝ) * (𝔼 ε : ι → ℤˣ, ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y i ω| ∂P) ≤
        ∫ ω, |∑ i, Y i ω| ∂P ∧
      ∫ ω, |∑ i, Y i ω| ∂P ≤
        2 * (𝔼 ε : ι → ℤˣ, ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y i ω| ∂P) := by
  let Y' : ι → Ω → ℝ := fun i ↦ (hint i).aestronglyMeasurable.aemeasurable.mk (Y i)
  have hY'_meas : ∀ i, Measurable (Y' i) :=
    fun i ↦ (hint i).aestronglyMeasurable.aemeasurable.measurable_mk
  have hY'_ae : ∀ i, Y i =ᵐ[P] Y' i :=
    fun i ↦ (hint i).aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hae_all : ∀ᵐ ω ∂P, ∀ i, Y i ω = Y' i ω := ae_all_iff.2 hY'_ae
  have hsum_eq : (∫ ω, |∑ i, Y i ω| ∂P) = ∫ ω, |∑ i, Y' i ω| ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae_all] with ω hω
    simp [hω]
  have hsign_eq : ∀ ε : ι → ℤˣ,
      (∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y i ω| ∂P) =
        ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω| ∂P := fun ε ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hae_all] with ω hω
    simp [hω]
  rw [hsum_eq]
  simp_rw [hsign_eq]
  exact integral_abs_sum_symmetrization_bounds_of_measurable (hind.congr hY'_ae) hY'_meas
    (fun i ↦ (hint i).congr (hY'_ae i))
    (fun i ↦ by rw [← integral_congr_ae (hY'_ae i), hmean i])

/-- **Marcinkiewicz--Zygmund $L^1$ square-function inequality** under $L^1$ integrability:
for mutually independent integrable centered real random variables `Y : ι → Ω → ℝ` on a probability
space `(Ω, P)`,
`(1 / (2 * √2)) * ∫ ω, √(∑ i, Y i ω ^ 2) ∂P ≤ ∫ ω, |∑ i, Y i ω| ∂P` and
`∫ ω, |∑ i, Y i ω| ∂P ≤ 2 * ∫ ω, √(∑ i, Y i ω ^ 2) ∂P`. -/
theorem iIndepFun.marcinkiewiczZygmund_l1_of_integrable {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ}
    (hind : iIndepFun Y P) (hint : ∀ i, Integrable (Y i) P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) :
    (1 / (2 * √2)) * (∫ ω, √(∑ i, Y i ω ^ 2) ∂P) ≤ ∫ ω, |∑ i, Y i ω| ∂P ∧
      ∫ ω, |∑ i, Y i ω| ∂P ≤ 2 * ∫ ω, √(∑ i, Y i ω ^ 2) ∂P := by
  obtain ⟨hsym_lo, hsym_hi⟩ :=
    iIndepFun.integral_abs_sum_symmetrization_bounds hind hint hmean
  let Y' : ι → Ω → ℝ := fun i ↦ (hint i).aestronglyMeasurable.aemeasurable.mk (Y i)
  have hY'_meas : ∀ i, Measurable (Y' i) :=
    fun i ↦ (hint i).aestronglyMeasurable.aemeasurable.measurable_mk
  have hY'_ae : ∀ i, Y i =ᵐ[P] Y' i :=
    fun i ↦ (hint i).aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hae_all : ∀ᵐ ω ∂P, ∀ i, Y i ω = Y' i ω := ae_all_iff.2 hY'_ae
  have hint' : ∀ i, Integrable (Y' i) P := fun i ↦ (hint i).congr (hY'_ae i)
  have hsq_eq : (∫ ω, √(∑ i, Y i ω ^ 2) ∂P) = ∫ ω, √(∑ i, Y' i ω ^ 2) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae_all] with ω hω
    simp [hω]
  have hsign_eq : ∀ ε : ι → ℤˣ,
      (∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y i ω| ∂P) =
        ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω| ∂P := fun ε ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hae_all] with ω hω
    simp [hω]
  rw [hsq_eq]
  simp_rw [hsign_eq] at hsym_lo hsym_hi
  have hint_sq : Integrable (fun ω ↦ √(∑ i, Y' i ω ^ 2)) P := by
    have hmeas : Measurable (fun ω ↦ √(∑ i, Y' i ω ^ 2)) := by fun_prop
    refine (integrable_finsetSum Finset.univ fun i _ ↦ (hint' i).abs).mono'
      hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_sum_sq_le_sum_abs (fun i ↦ Y' i ω)
  have hint_sign : ∀ ε : ι → ℤˣ,
      Integrable (fun ω ↦ |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) P := fun ε ↦
    (integrable_finsetSum Finset.univ fun i _ ↦ (hint' i).const_mul _).abs
  have hint_r1 :
      Integrable (fun ω ↦ 𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) P := by
    classical
    rw [univ_signCube_eq Pi.instFintype]
    simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (integrable_finsetSum Finset.univ fun ε _ ↦ hint_sign ε).const_mul _
  have hfub :
      (𝔼 ε : ι → ℤˣ, ∫ ω, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω| ∂P) =
        ∫ ω, (𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) ∂P :=
    (integral_expect_signCube hint_sign).symm
  have hkhin_lo :
      (1 / √2) * (∫ ω, √(∑ i, Y' i ω ^ 2) ∂P) ≤
        ∫ ω, (𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (hint_sq.const_mul _) hint_r1 fun ω ↦ (khintchine_l1_real _).1
  have hkhin_hi :
      (∫ ω, (𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) ∂P) ≤
        ∫ ω, √(∑ i, Y' i ω ^ 2) ∂P :=
    integral_mono hint_r1 hint_sq fun ω ↦ (khintchine_l1_real _).2
  rw [hfub] at hsym_lo hsym_hi
  refine ⟨?_, ?_⟩
  · calc
      (1 / (2 * √2)) * (∫ ω, √(∑ i, Y' i ω ^ 2) ∂P)
        = (1 / 2 : ℝ) * ((1 / √2) * ∫ ω, √(∑ i, Y' i ω ^ 2) ∂P) := by ring
      _ ≤ (1 / 2 : ℝ) * ∫ ω, (𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ) * Y' i ω|) ∂P :=
          mul_le_mul_of_nonneg_left hkhin_lo (by norm_num)
      _ ≤ ∫ ω, |∑ i, Y i ω| ∂P := hsym_lo
  · exact hsym_hi.trans (mul_le_mul_of_nonneg_left hkhin_hi (by norm_num))

/-- **Marcinkiewicz--Zygmund $L^1$ square-function inequality** for mutually independent centered
$L^2$ random variables on a probability space `(Ω, P)`. -/
theorem iIndepFun.marcinkiewiczZygmund_l1 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ}
    (hind : iIndepFun Y P) (hL2 : ∀ i, MemLp (Y i) 2 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) :
    (1 / (2 * √2)) * (∫ ω, √(∑ i, Y i ω ^ 2) ∂P) ≤ ∫ ω, |∑ i, Y i ω| ∂P ∧
      ∫ ω, |∑ i, Y i ω| ∂P ≤ 2 * ∫ ω, √(∑ i, Y i ω ^ 2) ∂P :=
  iIndepFun.marcinkiewiczZygmund_l1_of_integrable hind
    (fun i ↦ (hL2 i).integrable one_le_two) hmean

/-- Nontrivial two-coordinate Rademacher witness satisfying every hypothesis of
`PaperLib.ProbabilityTheory.iIndepFun.marcinkiewiczZygmund_l1` with strictly positive $L^1$ and
square-function expectations. -/
private theorem exists_marcinkiewiczZygmund_l1_rademacher_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (Y : Fin 2 → (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun Y P ∧ (∀ i, MemLp (Y i) 2 P) ∧
        (∀ i, ∫ ω, Y i ω ∂P = 0) ∧ ∫ ω, |∑ i, Y i ω| ∂P = 1 ∧
        ∫ ω, √(∑ i, Y i ω ^ 2) ∂P = √2 := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ rademacherMeasure
  let Y : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  refine ⟨P, Y, inferInstance, iIndepFun_pi fun _ ↦ measurable_id.aemeasurable, ?_, ?_, ?_, ?_⟩
  · intro i
    have hlaw : HasLaw (Y i) rademacherMeasure P :=
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i).map_eq⟩
    have hbound : ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ 1 := by
      filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hlaw.map_eq] with ω hω
      rcases hω with h1 | h1 <;> simp [h1]
    exact MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable 1 hbound
  · intro i
    have hlaw : HasLaw (Y i) rademacherMeasure P :=
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i).map_eq⟩
    rw [hlaw.integral_eq, integral_id_rademacherMeasure]
  · have hg : Measurable (fun x : Fin 2 → ℝ ↦ |∑ i : Fin 2, x i|) := by fun_prop
    rw [show (fun ω : Fin 2 → ℝ ↦ |∑ i : Fin 2, Y i ω|) = fun x ↦ |∑ i : Fin 2, x i| from rfl,
      integral_pi_rademacherMeasure hg]
    have hr1 := (rademacherFirstMoment_fin_two_one).1
    rw [rademacherFirstMoment_def] at hr1
    simpa [Units.smul_def, Real.norm_eq_abs] using hr1
  · have hg : Measurable (fun x : Fin 2 → ℝ ↦ √(∑ i : Fin 2, x i ^ 2)) := by fun_prop
    rw [show (fun ω : Fin 2 → ℝ ↦ √(∑ i : Fin 2, Y i ω ^ 2)) =
        fun x ↦ √(∑ i : Fin 2, x i ^ 2) from rfl,
      integral_pi_rademacherMeasure hg]
    have hunit : ∀ σ : Fin 2 → ℤˣ, √(∑ i : Fin 2, (((σ i : ℤ) : ℝ)) ^ 2) = √2 := fun σ ↦ by
      rw [Fin.sum_univ_two, sq, cast_unit_mul_self, sq, cast_unit_mul_self]
      norm_num
    simp_rw [hunit]
    rw [← univ_signCube_eq Pi.instFintype]
    simp

/-- Sharpness of the centeredness hypothesis `hmean` in
`PaperLib.ProbabilityTheory.iIndepFun.marcinkiewiczZygmund_l1`: five independent constant variables
`Y i ≡ 1` satisfy `iIndepFun` and `MemLp 2` on `rademacherMeasure` while violating the factor-`2`
upper bound. -/
theorem exists_not_marcinkiewiczZygmund_l1_of_uncentered :
    ∃ Y : Fin 5 → ℝ → ℝ,
      iIndepFun Y rademacherMeasure ∧ (∀ i, MemLp (Y i) 2 rademacherMeasure) ∧
        2 * (∫ ω, √(∑ i, Y i ω ^ 2) ∂rademacherMeasure) <
          ∫ ω, |∑ i, Y i ω| ∂rademacherMeasure := by
  refine ⟨fun _ _ ↦ 1, ?_, fun _ ↦ memLp_const 1, ?_⟩
  · exact iIndepFun_of_ae_eq_const_outside_subsingleton Set.subsingleton_empty
      fun _ _ ↦ ⟨1, Filter.EventuallyEq.rfl⟩
  · have hlhs : 2 * (∫ _ : ℝ, √(∑ _ : Fin 5, (1 : ℝ) ^ 2) ∂rademacherMeasure) = 2 * √5 := by
      simp
    have hrhs : (∫ _ : ℝ, |∑ _ : Fin 5, (1 : ℝ)| ∂rademacherMeasure) = 5 := by
      norm_num
    rw [hlhs, hrhs]
    have hlt : (2 * √5) ^ 2 < (5 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 5]

/-- Sharpness of the independence hypothesis `hind` in
`PaperLib.ProbabilityTheory.iIndepFun.marcinkiewiczZygmund_l1`: on `rademacherMeasure`, the
antipodal pair `Y 0 ω = ω` and `Y 1 ω = -ω` is centered and in `MemLp 2` while violating the
`(1 / (2 * √2))` lower bound. -/
theorem exists_not_marcinkiewiczZygmund_l1_of_dependent :
    ∃ Y : Fin 2 → ℝ → ℝ,
      (∀ i, MemLp (Y i) 2 rademacherMeasure) ∧
        (∀ i, ∫ ω, Y i ω ∂rademacherMeasure = 0) ∧
        (∫ ω, |∑ i, Y i ω| ∂rademacherMeasure) <
          (1 / (2 * √2)) * ∫ ω, √(∑ i, Y i ω ^ 2) ∂rademacherMeasure := by
  let Y : Fin 2 → ℝ → ℝ := ![id, fun ω ↦ -ω]
  have hb_id : ∀ᵐ ω ∂rademacherMeasure, ‖ω‖ ≤ 1 := by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id] with ω hω
    rcases hω with rfl | rfl <;> norm_num
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact MemLp.of_bound measurable_id.aestronglyMeasurable 1 hb_id
    · change MemLp (fun ω : ℝ ↦ -ω) 2 rademacherMeasure
      refine MemLp.of_bound measurable_neg.aestronglyMeasurable 1 ?_
      filter_upwards [hb_id] with ω hω
      simpa using hω
  · intro i
    fin_cases i
    · exact integral_id_rademacherMeasure
    · change ∫ ω, -ω ∂rademacherMeasure = 0
      rw [integral_neg, integral_id_rademacherMeasure, neg_zero]
  · have hzero : (∫ ω, |∑ i : Fin 2, Y i ω| ∂rademacherMeasure) = 0 := by
      simp [Y, Fin.sum_univ_two]
    have hsq : (∫ ω, √(∑ i : Fin 2, Y i ω ^ 2) ∂rademacherMeasure) = √2 := by
      rw [integral_rademacherMeasure]
      simp only [Y, Fin.sum_univ_two, Matrix.cons_val_zero, id_eq, Matrix.cons_val_one, smul_eq_mul]
      norm_num
      ring
    rw [hzero, hsq]
    have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hval : (1 / (2 * √2)) * √2 = (1 / 2 : ℝ) := by field_simp [hne]
    linarith

end PaperLib.ProbabilityTheory
