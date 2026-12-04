module

public import PaperLib.InformationTheory.ChannelCapacity.Identification
public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import PaperLib.InformationTheory.Coding.ConstantWeightPacking

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Ahlswede–Dueck–Winter Strong Converse and Identification Capacity Theorem

This module proves the **Ahlswede–Dueck–Winter strong converse** for randomized identification over
discrete memoryless channels (Ahlswede–Dueck 1989; Ahlswede–Winter 2002), together with the
**Ahlswede–Dueck direct coding theorem** establishing that identification capacity equals Shannon's
single-letter mutual-information capacity: $C_{\mathrm{ID}}(W) = C(W)$.

1. **Finite-product PMF multiplicative Chernoff bounds**: elementary moment-generating-function
   bounds for sums of $[0, 1]$-valued functions under `PMF.pi (fun _ ↦ π)`, yielding one-sided and
   two-sided exponential concentration around the mean.
2. **Ahlswede–Dueck–Winter strong converse**: for any discrete memoryless channel `W` with finite
   nonempty input alphabet `X`, any error bounds `lam₁, lam₂ ≥ 0` with `lam₁ + lam₂ < 1`, and any
   slack `δ > 0`, every `(lam₁, lam₂)`-error-bounded `(n, N)` identification code eventually
   satisfies `N ≤ 2 ^ (2 ^ (n * (infoCapacity W + δ)))`. Consequently
   `IsAchievableIdRate W R → R ≤ infoCapacity W` and `idCapacity W ≤ infoCapacity W`.
3. **Ahlswede–Dueck coding theorem**: combining Shannon's maximum-error block coding theorem
   (`isAchievableMaxRate_of_lt_infoCapacity`) with the Ahlswede–Dueck subset packing lemma
   (`exists_maximal_subset_family`), every `0 ≤ R < infoCapacity W` is identification-achievable,
   so `idCapacity W = infoCapacity W`, and in particular
   `idCapacity (binarySymmetricChannel (1 / 4) ...) = 1 - Real.qaryEntropyBase 2 (1 / 4)`.

## Main declarations

- `InformationTheory.pmf_pi_exp_mul_sum_le`, `InformationTheory.pmf_pi_sum_ge_le_exp`,
  `InformationTheory.pmf_pi_sum_le_le_exp`, `InformationTheory.pmf_pi_abs_sum_sub_ge_le`.
- `InformationTheory.ahlswedeDueckWinter_strong_converse`,
  `InformationTheory.logb_le_of_isErrorBounded_id`,
  `InformationTheory.maxIdCodeSize_le_two_pow_two_pow`, `InformationTheory.logb_maxIdCodeSize_le`.
- `InformationTheory.IsAchievableIdRate.le_infoCapacity`,
  `InformationTheory.idCapacity_le_infoCapacity`.
- `InformationTheory.isAchievableIdRate_of_lt_infoCapacity`,
  `InformationTheory.infoCapacity_le_idCapacity`, `InformationTheory.idCapacity_eq_infoCapacity`.
- `InformationTheory.idCapacity_binarySymmetricChannel`,
  `InformationTheory.idCapacity_binarySymmetricChannel_quarter`,
  `InformationTheory.isAchievableIdRate_binarySymmetricChannel_quarter`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter Set

namespace InformationTheory

open PaperLib.InformationTheory

/-! ### Elementary finite-product PMF multiplicative Chernoff bounds -/

section FinitePMFChernoff

private lemma sum_pi_prod_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (h : ι → α → ℝ) :
    (∑ y : ι → α, (PMF.pi p y).toReal * ∏ i : ι, h i (y i)) =
      ∏ i : ι, ∑ a : α, (p i a).toReal * h i a := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i a ↦ (p i a).toReal * h i a).symm

private lemma exp_mul_le_one_add_mul_exp_sub_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℝ) :
    Real.exp (t * x) ≤ 1 + x * (Real.exp t - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm t x]; linarith

private lemma exp_le_one_add_add_two_sq {s : ℝ} (hs : s ≤ 1 / 2) :
    Real.exp s ≤ 1 + s + 2 * s ^ 2 := by
  have hpos : 0 < 1 - s := by linarith
  have hle : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  rw [Real.exp_neg] at hle
  have hinv : Real.exp s ≤ (1 - s)⁻¹ := by simpa only [inv_inv] using inv_anti₀ hpos hle
  have hpoly : 1 ≤ (1 + s + 2 * s ^ 2) * (1 - s) := by
    have : 0 ≤ s ^ 2 * (1 - 2 * s) := mul_nonneg (sq_nonneg s) (by linarith)
    linarith
  exact hinv.trans ((inv_le_iff_one_le_mul₀ hpos).mpr hpoly)

/-- Exponential moment-generating-function bound for a sum of `[0, 1]`-valued observables
evaluated across `L` independent draws from a finite probability mass function `π`. -/
theorem pmf_pi_exp_mul_sum_le {α : Type*} [Fintype α] (L : ℕ) (π : PMF α) (f : α → ℝ)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) (t : ℝ) :
    (∑ y : Fin L → α, (PMF.pi (fun _ : Fin L ↦ π) y).toReal *
      Real.exp (t * ∑ ℓ : Fin L, f (y ℓ))) ≤
        Real.exp ((L : ℝ) * (∑ u : α, (π u).toReal * f u) * (Real.exp t - 1)) := by
  set μ : ℝ := ∑ u : α, (π u).toReal * f u
  have hexp : ∀ y : Fin L → α,
      Real.exp (t * ∑ ℓ : Fin L, f (y ℓ)) = ∏ ℓ : Fin L, Real.exp (t * f (y ℓ)) := fun y ↦ by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hexp, sum_pi_prod_eq (fun _ : Fin L ↦ π) (fun _ u ↦ Real.exp (t * f u))]
  have hfac : ∀ _ℓ : Fin L,
      (∑ u : α, (π u).toReal * Real.exp (t * f u)) ≤ Real.exp (μ * (Real.exp t - 1)) := fun _ ↦
    calc
      ∑ u : α, (π u).toReal * Real.exp (t * f u)
        ≤ ∑ u : α, (π u).toReal * (1 + f u * (Real.exp t - 1)) :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
            (exp_mul_le_one_add_mul_exp_sub_one (hf0 u) (hf1 u) t) ENNReal.toReal_nonneg
      _ = ∑ u : α, ((π u).toReal + (π u).toReal * f u * (Real.exp t - 1)) :=
          Finset.sum_congr rfl fun u _ ↦ by ring
      _ = 1 + μ * (Real.exp t - 1) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, π.sum_toReal_eq_one]
      _ ≤ Real.exp (μ * (Real.exp t - 1)) := by
          linarith [Real.add_one_le_exp (μ * (Real.exp t - 1))]
  calc
    ∏ _ℓ : Fin L, ∑ u : α, (π u).toReal * Real.exp (t * f u)
      ≤ ∏ _ℓ : Fin L, Real.exp (μ * (Real.exp t - 1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) fun ℓ _ ↦ hfac ℓ
    _ = Real.exp ((L : ℝ) * μ * (Real.exp t - 1)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; ring_nf

private lemma pmf_pi_one_sided_le_exp {α : Type*} [Fintype α] (L : ℕ) (π : PMF α) (f : α → ℝ)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) {M η s : ℝ} (hs : s = 1 ∨ s = -1)
    (hμM : (∑ u : α, (π u).toReal * f u) ≤ M) (hη0 : 0 < η) (hηM : η ≤ M) :
    (∑ y : Fin L → α,
      if (L : ℝ) * η ≤ s * (∑ ℓ : Fin L, f (y ℓ) - (L : ℝ) * (∑ u : α, (π u).toReal * f u))
      then (PMF.pi (fun _ : Fin L ↦ π) y).toReal else 0) ≤
        Real.exp (-((L : ℝ) * η ^ 2 / (8 * M))) := by
  set μ : ℝ := ∑ u : α, (π u).toReal * f u
  have hM0 : 0 < M := hη0.trans_le hηM
  set t : ℝ := η / (4 * M)
  have ht0 : 0 < t := div_pos hη0 (by positivity)
  have ht12 : t ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hst12 : s * t ≤ 1 / 2 := by rcases hs with rfl | rfl <;> linarith
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hterm : ∀ y : Fin L → α,
      (if (L : ℝ) * η ≤ s * (∑ ℓ : Fin L, f (y ℓ) - (L : ℝ) * μ)
        then (PMF.pi (fun _ : Fin L ↦ π) y).toReal else 0) ≤
        Real.exp (-(s * t) * ((L : ℝ) * μ) - t * ((L : ℝ) * η)) *
          ((PMF.pi (fun _ : Fin L ↦ π) y).toReal * Real.exp ((s * t) * ∑ ℓ : Fin L, f (y ℓ))) := by
    intro y; split_ifs with hy
    · have hpow : 1 ≤ Real.exp (t * (s * (∑ ℓ : Fin L, f (y ℓ) - (L : ℝ) * μ) - (L : ℝ) * η)) :=
        Real.one_le_exp_iff.mpr (mul_nonneg ht0.le (sub_nonneg.mpr hy))
      refine (le_mul_of_one_le_right ENNReal.toReal_nonneg hpow).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    · positivity
  have hexp_st : Real.exp (s * t) - 1 - s * t ≤ 2 * t ^ 2 := by
    have := exp_le_one_add_add_two_sq hst12
    have hsq : (s * t) ^ 2 = t ^ 2 := by rw [mul_pow, hs2, one_mul]
    linarith
  have hdiff : μ * (Real.exp (s * t) - 1 - s * t) - t * η ≤ -(η ^ 2 / (8 * M)) := by
    have h1 : μ * (Real.exp (s * t) - 1 - s * t) ≤ M * (2 * t ^ 2) :=
      mul_le_mul hμM hexp_st (by linarith [Real.add_one_le_exp (s * t)]) hM0.le
    have h2 : M * (2 * t ^ 2) - t * η = -(η ^ 2 / (8 * M)) := by
      dsimp [t]; field_simp [hM0.ne']; ring
    linarith
  have hexp_bound : (L : ℝ) * μ * (Real.exp (s * t) - 1) +
      (-(s * t) * ((L : ℝ) * μ) - t * ((L : ℝ) * η)) ≤ -((L : ℝ) * η ^ 2 / (8 * M)) := by
    have hL := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg L)
    linarith [show (L : ℝ) * (μ * (Real.exp (s * t) - 1 - s * t) - t * η) =
      (L : ℝ) * μ * (Real.exp (s * t) - 1) + (-(s * t) * ((L : ℝ) * μ) - t * ((L : ℝ) * η)) by ring,
      show (L : ℝ) * -(η ^ 2 / (8 * M)) = -((L : ℝ) * η ^ 2 / (8 * M)) by ring]
  calc
    _ ≤ ∑ y : Fin L → α, Real.exp (-(s * t) * ((L : ℝ) * μ) - t * ((L : ℝ) * η)) *
          ((PMF.pi (fun _ : Fin L ↦ π) y).toReal * Real.exp ((s * t) * ∑ ℓ : Fin L, f (y ℓ))) :=
        Finset.sum_le_sum fun y _ ↦ hterm y
    _ = Real.exp (-(s * t) * ((L : ℝ) * μ) - t * ((L : ℝ) * η)) *
          ∑ y : Fin L → α, (PMF.pi (fun _ : Fin L ↦ π) y).toReal *
            Real.exp ((s * t) * ∑ ℓ : Fin L, f (y ℓ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(s * t) * ((L : ℝ) * μ) - t * ((L : ℝ) * η)) *
          Real.exp ((L : ℝ) * μ * (Real.exp (s * t) - 1)) :=
        mul_le_mul_of_nonneg_left (pmf_pi_exp_mul_sum_le L π f hf0 hf1 (s * t)) (Real.exp_pos _).le
    _ ≤ Real.exp (-((L : ℝ) * η ^ 2 / (8 * M))) := by
        rw [← Real.exp_add, add_comm]; exact Real.exp_le_exp.mpr hexp_bound

/-- Upper multiplicative Chernoff tail bound for `L` independent draws from a finite PMF `π`. -/
theorem pmf_pi_sum_ge_le_exp {α : Type*} [Fintype α] (L : ℕ) (π : PMF α) (f : α → ℝ)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) {M η : ℝ}
    (hμM : (∑ u : α, (π u).toReal * f u) ≤ M) (hη0 : 0 < η) (hηM : η ≤ M) :
    (∑ y : Fin L → α,
      if (L : ℝ) * ((∑ u : α, (π u).toReal * f u) + η) ≤ ∑ ℓ : Fin L, f (y ℓ)
      then (PMF.pi (fun _ : Fin L ↦ π) y).toReal else 0) ≤
        Real.exp (-((L : ℝ) * η ^ 2 / (8 * M))) := by
  refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_)
    (pmf_pi_one_sided_le_exp L π f hf0 hf1 (Or.inl rfl) hμM hη0 hηM)
  split_ifs with hy hy' hy' <;> first | rfl | positivity | exact absurd (by linarith) hy'

/-- Lower multiplicative Chernoff tail bound for `L` independent draws from a finite PMF `π`. -/
theorem pmf_pi_sum_le_le_exp {α : Type*} [Fintype α] (L : ℕ) (π : PMF α) (f : α → ℝ)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) {M η : ℝ}
    (hμM : (∑ u : α, (π u).toReal * f u) ≤ M) (hη0 : 0 < η) (hηM : η ≤ M) :
    (∑ y : Fin L → α,
      if ∑ ℓ : Fin L, f (y ℓ) ≤ (L : ℝ) * ((∑ u : α, (π u).toReal * f u) - η)
      then (PMF.pi (fun _ : Fin L ↦ π) y).toReal else 0) ≤
        Real.exp (-((L : ℝ) * η ^ 2 / (8 * M))) := by
  refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_)
    (pmf_pi_one_sided_le_exp L π f hf0 hf1 (Or.inr rfl) hμM hη0 hηM)
  split_ifs with hy hy' hy' <;> first | rfl | positivity | exact absurd (by linarith) hy'

/-- Two-sided multiplicative Chernoff concentration bound for `L` independent draws from a finite
PMF `π`. -/
theorem pmf_pi_abs_sum_sub_ge_le {α : Type*} [Fintype α] (L : ℕ) (π : PMF α) (f : α → ℝ)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) {M η : ℝ}
    (hμM : (∑ u : α, (π u).toReal * f u) ≤ M) (hη0 : 0 < η) (hηM : η ≤ M) :
    (∑ y : Fin L → α,
      if (L : ℝ) * η ≤ |∑ ℓ : Fin L, f (y ℓ) - (L : ℝ) * (∑ u : α, (π u).toReal * f u)|
      then (PMF.pi (fun _ : Fin L ↦ π) y).toReal else 0) ≤
        2 * Real.exp (-((L : ℝ) * η ^ 2 / (8 * M))) := by
  set μ : ℝ := ∑ u : α, (π u).toReal * f u
  have hsum : (∑ y : Fin L → α, if (L : ℝ) * η ≤ |∑ ℓ : Fin L, f (y ℓ) - (L : ℝ) * μ|
        then (PMF.pi (fun _ : Fin L ↦ π) y).toReal else 0) ≤
      (∑ y : Fin L → α, if (L : ℝ) * (μ + η) ≤ ∑ ℓ : Fin L, f (y ℓ)
        then (PMF.pi (fun _ : Fin L ↦ π) y).toReal else 0) +
      (∑ y : Fin L → α, if ∑ ℓ : Fin L, f (y ℓ) ≤ (L : ℝ) * (μ - η)
        then (PMF.pi (fun _ : Fin L ↦ π) y).toReal else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases h1 : (L : ℝ) * η ≤ |∑ ℓ : Fin L, f (y ℓ) - (L : ℝ) * μ|
    · simp only [h1, ↓reduceIte]
      rcases le_total 0 (∑ ℓ : Fin L, f (y ℓ) - (L : ℝ) * μ) with hs | hs
      · have h2 : (L : ℝ) * (μ + η) ≤ ∑ ℓ : Fin L, f (y ℓ) := by
          rw [abs_of_nonneg hs] at h1; linarith
        simp only [h2, ↓reduceIte]; split_ifs <;>
          linarith [ENNReal.toReal_nonneg (a := PMF.pi (fun _ : Fin L ↦ π) y)]
      · have h3 : ∑ ℓ : Fin L, f (y ℓ) ≤ (L : ℝ) * (μ - η) := by
          rw [abs_of_nonpos hs] at h1; linarith
        simp only [h3, ↓reduceIte]; split_ifs <;>
          linarith [ENNReal.toReal_nonneg (a := PMF.pi (fun _ : Fin L ↦ π) y)]
    · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
  linarith [pmf_pi_sum_ge_le_exp L π f hf0 hf1 hμM hη0 hηM,
    pmf_pi_sum_le_le_exp L π f hf0 hf1 hμM hη0 hηM]

end FinitePMFChernoff

/-! ### Empirical types, typical sets, and Chebyshev tail bound -/

section EmpiricalTypesAndTypicality

private def empCount {X : Type*} [DecidableEq X] {n : ℕ} (x : Fin n → X) (a : X) :
    Fin (n + 1) :=
  ⟨(Finset.univ.filter fun t : Fin n ↦ x t = a).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))⟩

private abbrev TypeVec (X : Type*) [Fintype X] (n : ℕ) :=
  {c : X → Fin (n + 1) // ∑ a : X, (c a).1 = n}

private lemma card_typeVec_le {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ) :
    Fintype.card (TypeVec X n) ≤ (n + 1) ^ Fintype.card X := by
  have hle := Fintype.card_le_of_injective (Subtype.val : TypeVec X n → (X → Fin (n + 1)))
    Subtype.val_injective
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

private def empType {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (x : Fin n → X) :
    TypeVec X n :=
  ⟨empCount x, by
    simpa [empCount] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset X)) (f := x) fun _ _ ↦ Finset.mem_univ _).symm.trans
        (Finset.card_fin n)⟩

private def typePMF {X : Type*} [Fintype X] {n : ℕ} (hn : 1 ≤ n) (c : TypeVec X n) : PMF X :=
  PMF.ofFintype (fun a ↦ ((c.1 a).1 : ℝ≥0∞) / (n : ℝ≥0∞))
    (by
      have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc2 : (∑ a : X, ((c.1 a).1 : ℝ≥0∞)) = (n : ℝ≥0∞) := by exact_mod_cast c.2
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hc2, ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n)])

private lemma toReal_typePMF_apply {X : Type*} [Fintype X] {n : ℕ} (hn : 1 ≤ n)
    (c : TypeVec X n) (a : X) :
    (typePMF hn c a).toReal = ((c.1 a).1 : ℝ) / (n : ℝ) := by
  rw [typePMF, PMF.ofFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

private def jointCount {X Y : Type*} [DecidableEq X] [DecidableEq Y] {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) (a : X) (b : Y) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ x t = a ∧ y t = b).card

private def typSet {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (n : ℕ) (W : DiscreteChannel X Y) (α : ℝ) (x : Fin n → X) : Finset (Fin n → Y) :=
  Finset.univ.filter fun y ↦
    ∀ a : X, ∀ b : Y,
      |(jointCount x y a b : ℝ) - ((empCount x a).1 : ℝ) * (W a b).toReal| ≤ α * (n : ℝ)

private lemma sum_dmcExtend_mul_jointCount_sub_sq {X Y : Type*} [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (n : ℕ) (W : DiscreteChannel X Y)
    (x : Fin n → X) (a : X) (b : Y) :
    (∑ y : Fin n → Y, (dmcExtend n W x y).toReal *
      ((jointCount x y a b : ℝ) - ((empCount x a).1 : ℝ) * (W a b).toReal) ^ 2) ≤ (n : ℝ) := by
  classical
  let g : Fin n → Y → ℝ := fun t u ↦
    if x t = a then ((if u = b then (1 : ℝ) else 0) - (W a b).toReal) else 0
  have hdiff : ∀ y : Fin n → Y,
      (jointCount x y a b : ℝ) - ((empCount x a).1 : ℝ) * (W a b).toReal =
        ∑ t : Fin n, g t (y t) := fun y ↦ by
    have hjc : (jointCount x y a b : ℝ) =
        ∑ t : Fin n, if x t = a ∧ y t = b then (1 : ℝ) else 0 := by
      rw [jointCount, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hec : ((empCount x a).1 : ℝ) = ∑ t : Fin n, if x t = a then (1 : ℝ) else 0 := by
      dsimp only [empCount]; rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hjc, hec, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hxa : x t = a <;> by_cases hyb : y t = b <;> simp [g, hxa, hyb]
  have hmean : ∀ t : Fin n, ∑ u : Y, (W (x t) u).toReal * g t u = 0 := fun t ↦ by
    by_cases hxa : x t = a
    · simp_rw [g, ite_eq_left_iff.mpr (fun h ↦ absurd hxa h), hxa, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, (W a).sum_toReal_eq_one, one_mul]
      have h1 : (∑ u : Y, (W a u).toReal * if u = b then (1 : ℝ) else 0) = (W a b).toReal := by
        simp [Finset.sum_ite_eq']
      rw [h1, sub_self]
    · simp [g, hxa]
  have hvar1 : ∀ t : Fin n, ∑ u : Y, (W (x t) u).toReal * (g t u) ^ 2 ≤ 1 := fun t ↦ by
    have hsq : ∀ u : Y, (g t u) ^ 2 ≤ 1 := fun u ↦ by
      have hw0 : 0 ≤ (W a b).toReal := ENNReal.toReal_nonneg
      have hw1 : (W a b).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using PMF.coe_le_one (W a) b)
      by_cases hxa : x t = a <;> by_cases hub : u = b <;>
        simp only [g, hxa, hub, ↓reduceIte] <;> nlinarith
    exact (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hsq u)
      ENNReal.toReal_nonneg).trans_eq (by simp [(W (x t)).sum_toReal_eq_one])
  simp_rw [hdiff]
  have hexp : ∀ y : Fin n → Y, (dmcExtend n W x y).toReal * (∑ t : Fin n, g t (y t)) ^ 2 =
      ∑ t₁ : Fin n, ∑ t₂ : Fin n, (dmcExtend n W x y).toReal * (g t₁ (y t₁) * g t₂ (y t₂)) :=
    fun y ↦ by rw [sq, Finset.sum_mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun t₁ _ ↦
      Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]
  have houter : ∀ t₁ : Fin n, (∑ y : Fin n → Y, ∑ t₂ : Fin n,
      (dmcExtend n W x y).toReal * (g t₁ (y t₁) * g t₂ (y t₂))) ≤ 1 := fun t₁ ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ t₂ : Fin n, (∑ y : Fin n → Y,
        (dmcExtend n W x y).toReal * (g t₁ (y t₁) * g t₂ (y t₂))) ≤ if t₂ = t₁ then 1 else 0 :=
      fun t₂ ↦ by
        by_cases h21 : t₂ = t₁
        · subst h21; simp only [↓reduceIte]
          have hprod_eq : ∀ y : Fin n → Y, g t₂ (y t₂) * g t₂ (y t₂) =
              ∏ t : Fin n, if t = t₂ then (g t₂ (y t)) ^ 2 else 1 := fun y ↦ by rw [← sq]; simp
          simp_rw [dmcExtend_apply, hprod_eq,
            sum_pi_prod_eq (fun t ↦ W (x t)) (fun t u ↦ if t = t₂ then (g t₂ u) ^ 2 else 1)]
          refine Finset.prod_le_one₀ (fun t _ ↦ Finset.sum_nonneg fun u _ ↦ ?_) fun t _ ↦ ?_
          · split_ifs <;> positivity
          · by_cases htt : t = t₂
            · subst htt; simp only [↓reduceIte]; exact hvar1 t
            · simp only [htt, ↓reduceIte, mul_one, (W (x t)).sum_toReal_eq_one, le_rfl]
        · simp only [h21, ↓reduceIte]
          have hprod_eq : ∀ y : Fin n → Y, g t₁ (y t₁) * g t₂ (y t₂) =
              ∏ t : Fin n, if t = t₁ then g t₁ (y t) else if t = t₂ then g t₂ (y t) else 1 :=
            fun y ↦ by
              let F : Fin n → ℝ := fun t ↦
                if t = t₁ then g t₁ (y t) else if t = t₂ then g t₂ (y t) else 1
              have h1 := (Finset.mul_prod_erase Finset.univ F (Finset.mem_univ t₁)).symm
              have h2 := (Finset.mul_prod_erase _ F
                (Finset.mem_erase.mpr ⟨h21, Finset.mem_univ _⟩)).symm
              have hrest : ∏ t ∈ (Finset.univ.erase t₁).erase t₂, F t = 1 :=
                Finset.prod_eq_one fun t ht ↦ by
                  have ht2 := (Finset.mem_erase.mp ht).1
                  have ht1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
                  simp [F, ht1, ht2]
              change _ = ∏ t : Fin n, F t
              rw [h1, h2, hrest, mul_one]; simp [F, h21]
          simp_rw [dmcExtend_apply, hprod_eq, sum_pi_prod_eq (fun t ↦ W (x t))
            (fun t u ↦ if t = t₁ then g t₁ u else if t = t₂ then g t₂ u else 1)]
          refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ t₁) ?_)
          simp only [↓reduceIte]; exact hmean t₁
    exact (Finset.sum_le_sum fun t₂ _ ↦ hpair t₂).trans_eq (by simp)
  exact (Finset.sum_le_sum fun t₁ _ ↦ houter t₁).trans_eq (by simp)

private lemma idOutProb_typSet_compl_le {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {n : ℕ} (hn : 1 ≤ n) (W : DiscreteChannel X Y)
    {α : ℝ} (hα : 0 < α) (x : Fin n → X) :
    idOutProb W (PMF.pure x) (typSet n W α x : Set (Fin n → Y))ᶜ ≤
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (α ^ 2 * (n : ℝ)) := by
  classical
  let bad : X × Y → Finset (Fin n → Y) := fun p ↦ Finset.univ.filter fun y ↦
    α * (n : ℝ) < |(jointCount x y p.1 p.2 : ℝ) - ((empCount x p.1).1 : ℝ) * (W p.1 p.2).toReal|
  have hcov : (typSet n W α x : Set (Fin n → Y))ᶜ ⊆
      ⋃ p ∈ (Finset.univ : Finset (X × Y)), (bad p : Set (Fin n → Y)) := by
    intro y hy
    simp only [Set.mem_compl_iff, Finset.mem_coe, typSet, Finset.mem_filter, Finset.mem_univ,
      true_and, not_forall, not_le] at hy
    rcases hy with ⟨a, b, hab⟩
    exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_univ _,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbad_le : ∀ p : X × Y,
      idOutProb W (PMF.pure x) (bad p : Set (Fin n → Y)) ≤ 1 / (α ^ 2 * (n : ℝ)) := fun p ↦ by
    rw [idOutProb_pure_eq_sum]
    have hsum_le : (∑ y : Fin n → Y, (bad p : Set (Fin n → Y)).indicator
        (fun z ↦ (dmcExtend n W x z).toReal) y) * (α * (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun y _ ↦ ?_).trans
        (sum_dmcExtend_mul_jointCount_sub_sq n W x p.1 p.2)
      by_cases hy : y ∈ bad p
      · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hy)]
        have hlt := (Finset.mem_filter.mp hy).2
        have hsq : (α * (n : ℝ)) ^ 2 ≤ ((jointCount x y p.1 p.2 : ℝ) -
            ((empCount x p.1).1 : ℝ) * (W p.1 p.2).toReal) ^ 2 := by
          rw [← sq_abs ((jointCount x y p.1 p.2 : ℝ) -
            ((empCount x p.1).1 : ℝ) * (W p.1 p.2).toReal)]
          exact pow_le_pow_left₀ (by positivity) hlt.le 2
        exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hy), zero_mul]; positivity
    exact ((le_div_iff₀ (by positivity)).mpr hsum_le).trans_eq (by field_simp [hα.ne', hn_pos.ne'])
  calc
    idOutProb W (PMF.pure x) (typSet n W α x : Set (Fin n → Y))ᶜ
      ≤ idOutProb W (PMF.pure x)
          (⋃ p ∈ (Finset.univ : Finset (X × Y)), (bad p : Set (Fin n → Y))) :=
        idOutProb_mono W (PMF.pure x) hcov
    _ ≤ ∑ p : X × Y, idOutProb W (PMF.pure x) (bad p : Set (Fin n → Y)) :=
        idOutProb_biUnion_le W (PMF.pure x) Finset.univ (fun p ↦ (bad p : Set (Fin n → Y)))
    _ ≤ ∑ _p : X × Y, (1 / (α ^ 2 * (n : ℝ))) := Finset.sum_le_sum fun p _ ↦ hbad_le p
    _ = (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (α ^ 2 * (n : ℝ)) := by
        simp [Finset.sum_const, Fintype.card_prod]; ring

end EmpiricalTypesAndTypicality

/-! ### Ahlswede–Dueck–Winter strong converse -/

section StrongConverse

private lemma pos_of_prod_pos_fin {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

private lemma exists_wMin {X Y : Type*} [Finite X] [Nonempty X] [Finite Y]
    (W : DiscreteChannel X Y) :
    ∃ wMin : ℝ, 0 < wMin ∧ wMin ≤ 1 ∧ ∀ a b, 0 < (W a b).toReal → wMin ≤ (W a b).toReal := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y; classical
  let S : Finset (X × Y) := Finset.univ.filter fun p ↦ 0 < (W p.1 p.2).toReal
  have hSne : S.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨b, hb⟩ := (W x₀).support_nonempty
    exact ⟨(x₀, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ENNReal.toReal_pos ((W x₀).mem_support_iff b |>.mp hb) ((W x₀).apply_ne_top b)⟩⟩
  let vals : Finset ℝ := S.image fun p ↦ (W p.1 p.2).toReal
  have hvals_ne : vals.Nonempty := hSne.image _
  refine ⟨vals.min' hvals_ne, ?_, ?_, fun a b hab ↦ Finset.min'_le vals _ (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩)⟩
  · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
    rw [← hpeq]; exact (Finset.mem_filter.mp hp).2
  · obtain ⟨p, _, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
    rw [← hpeq]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (W p.1) p.2)

private lemma exists_mix_params {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (γ₀ : ℝ≥0) (hγ : (1 - γ₀) + γ₀ = 1) (B_const α_typ qMin : ℝ),
      0 < (γ₀ : ℝ) ∧ (γ₀ : ℝ) < 1 / 2 ∧
      Real.logb 2 (1 / (1 - (γ₀ : ℝ))) ≤ δ / 4 ∧
      0 < qMin ∧ qMin ≤ 1 ∧ 0 < B_const ∧ 0 < α_typ ∧
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * α_typ * B_const ≤ δ / 4 ∧
      ∀ (p : PMF X) (a : X) (b : Y),
        let qTilde := channelOutputPMF (p.mix hγ (PMF.uniformFintype X)) W
        (1 - (γ₀ : ℝ)) * (channelOutputPMF p W b).toReal ≤ (qTilde b).toReal ∧
        (0 < (W a b).toReal →
          qMin ≤ (qTilde b).toReal ∧
          |Real.logb 2 ((W a b).toReal / (qTilde b).toReal)| ≤ B_const) := by
  obtain ⟨wMin, hw_pos, hw_le1, hw_min⟩ := exists_wMin W
  have h2pow_lt : (2 : ℝ) ^ (-(δ / 4)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let γ_real : ℝ := min (1 / 4 : ℝ) ((1 - (2 : ℝ) ^ (-(δ / 4))) / 2)
  have hγ_pos : 0 < γ_real := lt_min (by norm_num) (by linarith)
  have hγ_lt_half : γ_real < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hγ_le_gap : γ_real ≤ 1 - (2 : ℝ) ^ (-(δ / 4)) := (min_le_right _ _).trans (by linarith)
  let γ₀ : ℝ≥0 := ⟨γ_real, hγ_pos.le⟩
  have hγ_coe : (γ₀ : ℝ) = γ_real := rfl
  have hγ₀_pos : 0 < (γ₀ : ℝ) := hγ_pos
  have hγ_le1 : γ₀ ≤ 1 := NNReal.coe_le_coe.mp (hγ_lt_half.le.trans (by norm_num))
  have hγ : (1 - γ₀) + γ₀ = 1 := tsub_add_cancel_of_le hγ_le1
  have h1mγ_pos : 0 < 1 - (γ₀ : ℝ) := by rw [hγ_coe]; linarith
  have hlog_γ : Real.logb 2 (1 / (1 - (γ₀ : ℝ))) ≤ δ / 4 := by
    have hinv_le : 1 / (1 - (γ₀ : ℝ)) ≤ (2 : ℝ) ^ (δ / 4) := by
      rw [div_le_iff₀ h1mγ_pos]
      have hgap : (2 : ℝ) ^ (-(δ / 4)) ≤ 1 - (γ₀ : ℝ) := by rw [hγ_coe]; linarith
      have h1 : (1 : ℝ) = (2 : ℝ) ^ (δ / 4) * (2 : ℝ) ^ (-(δ / 4)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      exact h1.trans_le (mul_le_mul_of_nonneg_left hgap (by positivity))
    exact (Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv_le).trans_eq
      (Real.logb_rpow (by norm_num) (by norm_num))
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hX_ge1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  let qMin : ℝ := ((γ₀ : ℝ) / (Fintype.card X : ℝ)) * wMin
  have hqMin_pos : 0 < qMin := by dsimp [qMin]; positivity
  have hqMin_le_wMin : qMin ≤ wMin := by
    have hfrac : (γ₀ : ℝ) / (Fintype.card X : ℝ) ≤ 1 := by
      rw [div_le_one hX_pos, hγ_coe]; exact (hγ_lt_half.le.trans (by norm_num)).trans hX_ge1
    simpa [qMin] using mul_le_mul_of_nonneg_right hfrac hw_pos.le
  let B_const : ℝ := max 1 (Real.logb 2 (1 / qMin))
  have hB_pos : 0 < B_const := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by
    obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨b, _⟩ := (W x₀).support_nonempty
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨b⟩)
  let α_typ : ℝ := δ / (4 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * B_const)
  have hα_pos : 0 < α_typ := by dsimp [α_typ]; positivity
  have hα_bound : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * α_typ * B_const ≤ δ / 4 := by
    dsimp [α_typ]; field_simp [hX_pos.ne', hY_pos.ne', hB_pos.ne']; rfl
  refine ⟨γ₀, hγ, B_const, α_typ, qMin, hγ₀_pos, hγ_lt_half, hlog_γ, hqMin_pos,
    hqMin_le_wMin.trans hw_le1, hB_pos, hα_pos, hα_bound, fun p a b ↦ ?_⟩
  dsimp only
  have hqTilde_eq : (channelOutputPMF (p.mix hγ (PMF.uniformFintype X)) W b).toReal =
      (1 - (γ₀ : ℝ)) * (channelOutputPMF p W b).toReal +
        (γ₀ : ℝ) * (channelOutputPMF (PMF.uniformFintype X) W b).toReal := by
    rw [channelOutputPMF_mix_left, PMF.mix_apply, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ((channelOutputPMF p W).apply_ne_top b))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top
          ((channelOutputPMF (PMF.uniformFintype X) W).apply_ne_top b)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      NNReal.coe_sub hγ_le1, NNReal.coe_one]
  refine ⟨?_, fun hwab ↦ ?_⟩
  · rw [hqTilde_eq]; exact le_add_of_nonneg_right (mul_nonneg hγ₀_pos.le ENNReal.toReal_nonneg)
  · have hq_ge : qMin ≤ (channelOutputPMF (p.mix hγ (PMF.uniformFintype X)) W b).toReal := by
      rw [hqTilde_eq]
      have hunif : ((γ₀ : ℝ) / (Fintype.card X : ℝ)) * (W a b).toReal ≤
          (γ₀ : ℝ) * (channelOutputPMF (PMF.uniformFintype X) W b).toReal := by
        rw [toReal_channelOutputPMF_apply, show (γ₀ : ℝ) / (Fintype.card X : ℝ) * (W a b).toReal =
          (γ₀ : ℝ) * ((Fintype.card X : ℝ)⁻¹ * (W a b).toReal) by ring]
        refine mul_le_mul_of_nonneg_left ?_ hγ₀_pos.le
        simpa [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] using
          Finset.single_le_sum (f := fun x' : X ↦ (PMF.uniformFintype X x').toReal *
            (W x' b).toReal) (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ a)
      have hw_lb : qMin ≤ ((γ₀ : ℝ) / (Fintype.card X : ℝ)) * (W a b).toReal :=
        mul_le_mul_of_nonneg_left (hw_min a b hwab) (div_nonneg hγ₀_pos.le hX_pos.le)
      linarith [mul_nonneg h1mγ_pos.le (ENNReal.toReal_nonneg (a := channelOutputPMF p W b))]
    have hq_le1 : (channelOutputPMF (p.mix hγ (PMF.uniformFintype X)) W b).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ b)
    have hq_pos := hqMin_pos.trans_le hq_ge
    have hw_le1' : (W a b).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (W a) b)
    have hr_lo : qMin ≤ (W a b).toReal /
        (channelOutputPMF (p.mix hγ (PMF.uniformFintype X)) W b).toReal :=
      hqMin_le_wMin.trans ((hw_min a b hwab).trans
        (le_div_iff₀ hq_pos |>.mpr (mul_le_of_le_one_right hwab.le hq_le1)))
    have hr_hi : (W a b).toReal /
        (channelOutputPMF (p.mix hγ (PMF.uniformFintype X)) W b).toReal ≤ 1 / qMin :=
      (div_le_div_of_nonneg_right hw_le1' hq_pos.le).trans
        (div_le_div_of_nonneg_left zero_le_one hqMin_pos hq_ge)
    have hlog_lo : -Real.logb 2 (1 / qMin) ≤ Real.logb 2 ((W a b).toReal /
        (channelOutputPMF (p.mix hγ (PMF.uniformFintype X)) W b).toReal) := by
      rw [one_div, Real.logb_inv, neg_neg]
      exact Real.logb_le_logb_of_le (by norm_num) hqMin_pos hr_lo
    have hlog_hi : Real.logb 2 ((W a b).toReal /
        (channelOutputPMF (p.mix hγ (PMF.uniformFintype X)) W b).toReal) ≤
          Real.logb 2 (1 / qMin) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos hwab hq_pos) hr_hi
    exact ⟨hq_ge, (abs_le.mpr ⟨hlog_lo, hlog_hi⟩).trans (le_max_right _ _)⟩

private lemma dmcExtend_le_rpow_mul_pi_qTilde {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {δ : ℝ} {γ₀ : ℝ≥0} {hγ : (1 - γ₀) + γ₀ = 1}
    {B_const α_typ qMin : ℝ}
    (hlog_γ : Real.logb 2 (1 / (1 - (γ₀ : ℝ))) ≤ δ / 4) (h1mγ : 0 < 1 - (γ₀ : ℝ))
    (hqMin_pos : 0 < qMin) (hB_pos : 0 < B_const) (hα_pos : 0 < α_typ)
    (hα_bound : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * α_typ * B_const ≤ δ / 4)
    (hmix : ∀ (p : PMF X) (a : X) (b : Y),
      let qTilde := channelOutputPMF (p.mix hγ (PMF.uniformFintype X)) W
      (1 - (γ₀ : ℝ)) * (channelOutputPMF p W b).toReal ≤ (qTilde b).toReal ∧
      (0 < (W a b).toReal →
        qMin ≤ (qTilde b).toReal ∧ |Real.logb 2 ((W a b).toReal / (qTilde b).toReal)| ≤ B_const))
    {n : ℕ} (hn : 1 ≤ n) (c : TypeVec X n) (x : Fin n → X) (hxc : empType x = c)
    (y : Fin n → Y) (hy : y ∈ typSet n W α_typ x) :
    (dmcExtend n W x y).toReal ≤
      (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ / 2)) *
        (PMF.pi (fun _ : Fin n ↦
          channelOutputPMF ((typePMF hn c).mix hγ (PMF.uniformFintype X)) W) y).toReal := by
  set p_c : PMF X := typePMF hn c
  set qTilde : PMF Y := channelOutputPMF (p_c.mix hγ (PMF.uniformFintype X)) W
  set q_c : PMF Y := channelOutputPMF p_c W
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := dmcExtend n W x y)) with hzero | hpos
  · rw [← hzero]; positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdmc_prod : (dmcExtend n W x y).toReal = ∏ t : Fin n, (W (x t) (y t)).toReal := by
      rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
    have hw_t_pos : ∀ t : Fin n, 0 < (W (x t) (y t)).toReal :=
      pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg) (hdmc_prod ▸ hpos)
    have hq_t_pos : ∀ t : Fin n, 0 < (qTilde (y t)).toReal := fun t ↦
      hqMin_pos.trans_le ((hmix p_c (x t) (y t)).2 (hw_t_pos t)).1
    have hpi_prod : (PMF.pi (fun _ : Fin n ↦ qTilde) y).toReal =
        ∏ t : Fin n, (qTilde (y t)).toReal := by rw [PMF.pi_apply, ENNReal.toReal_prod]
    have hpi_pos : 0 < (PMF.pi (fun _ : Fin n ↦ qTilde) y).toReal := by
      rw [hpi_prod]; exact Finset.prod_pos fun t _ ↦ hq_t_pos t
    have hlog_eq : Real.logb 2
        ((dmcExtend n W x y).toReal / (PMF.pi (fun _ : Fin n ↦ qTilde) y).toReal) =
        ∑ a : X, ∑ b : Y,
          (jointCount x y a b : ℝ) * Real.logb 2 ((W a b).toReal / (qTilde b).toReal) := by
      rw [hdmc_prod, hpi_prod, ← Finset.prod_div_distrib, Real.logb_prod Finset.univ _
        fun t _ ↦ (div_pos (hw_t_pos t) (hq_t_pos t)).ne']
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (X × Y))) (g := fun t ↦ (x t, y t))
        (f := fun t ↦ Real.logb 2 ((W (x t) (y t)).toReal / (qTilde (y t)).toReal))
        (fun _ _ ↦ Finset.mem_univ _)
      rw [← hfib, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (x t, y t) = (a, b)),
          Real.logb 2 ((W (x t) (y t)).toReal / (qTilde (y t)).toReal) =
          ∑ _t ∈ Finset.univ.filter (fun t : Fin n ↦ x t = a ∧ y t = b),
            Real.logb 2 ((W a b).toReal / (qTilde b).toReal) :=
        Finset.sum_congr (by ext t; simp [Prod.ext_iff]) fun t ht ↦ by
          rcases Finset.mem_filter.mp ht with ⟨_, rfl, rfl⟩; rfl
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, jointCount]
    have hjc_zero_of_W : ∀ a b, (W a b).toReal = 0 → jointCount x y a b = 0 := fun a b hw0 ↦ by
      by_contra hne
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      rcases Finset.mem_filter.mp ht with ⟨_, rfl, rfl⟩; exact (hw_t_pos t).ne' hw0
    have hec_eq : ∀ a : X, (empCount x a).1 = (c.1 a).1 := fun a ↦
      congrArg (fun u : TypeVec X n ↦ (u.1 a).1) hxc
    have htyp := (Finset.mem_filter.mp hy).2
    have hstep1 : ∀ a : X, ∀ b : Y,
        (jointCount x y a b : ℝ) * Real.logb 2 ((W a b).toReal / (qTilde b).toReal) ≤
          ((c.1 a).1 : ℝ) * (W a b).toReal * Real.logb 2 ((W a b).toReal / (qTilde b).toReal) +
            α_typ * (n : ℝ) * B_const := fun a b ↦ by
      by_cases hw0 : (W a b).toReal = 0
      · rw [hjc_zero_of_W a b hw0, hw0]
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]; positivity
      · have hw_pos : 0 < (W a b).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw0)
        have hB := ((hmix p_c a b).2 hw_pos).2
        have hdiff : |(jointCount x y a b : ℝ) - ((c.1 a).1 : ℝ) * (W a b).toReal| ≤
            α_typ * (n : ℝ) := by simpa [hec_eq a] using htyp a b
        have hmul : ((jointCount x y a b : ℝ) - ((c.1 a).1 : ℝ) * (W a b).toReal) *
            Real.logb 2 ((W a b).toReal / (qTilde b).toReal) ≤ α_typ * (n : ℝ) * B_const :=
          (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
            mul_le_mul hdiff hB (abs_nonneg _) (by positivity)
        linarith
    have hstep2 : ∀ a : X, ∀ b : Y,
        ((c.1 a).1 : ℝ) * (W a b).toReal * Real.logb 2 ((W a b).toReal / (qTilde b).toReal) ≤
          (n : ℝ) * ((p_c a).toReal * (W a b).toReal *
            Real.logb 2 ((W a b).toReal / (q_c b).toReal) +
            (p_c a).toReal * (W a b).toReal * (δ / 4)) := fun a b ↦ by
      rw [show ((c.1 a).1 : ℝ) = (n : ℝ) * (p_c a).toReal from by
        rw [toReal_typePMF_apply hn c a, mul_div_cancel₀ _ hn_pos.ne']]
      by_cases hc0 : (c.1 a).1 = 0
      · have hp0 : (p_c a).toReal = 0 := by rw [toReal_typePMF_apply, hc0]; simp
        simp [hp0]
      · by_cases hw0 : (W a b).toReal = 0
        · simp [hw0]
        · have hp_pos : 0 < (p_c a).toReal := by
            rw [toReal_typePMF_apply]
            exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)) hn_pos
          have hw_pos : 0 < (W a b).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw0)
          have hqc_pos : 0 < (q_c b).toReal := by
            dsimp [q_c]; rw [toReal_channelOutputPMF_apply]
            exact lt_of_lt_of_le (mul_pos hp_pos hw_pos) (Finset.single_le_sum
              (f := fun a' : X ↦ (p_c a').toReal * (W a' b).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ a))
          have hqt_ge := (hmix p_c a b).1
          have hqt_pos : 0 < (qTilde b).toReal := (mul_pos h1mγ hqc_pos).trans_le hqt_ge
          have hdiv_le : (W a b).toReal / (qTilde b).toReal ≤
              ((W a b).toReal / (q_c b).toReal) * (1 / (1 - (γ₀ : ℝ))) :=
            (div_le_div_of_nonneg_left hw_pos.le (mul_pos h1mγ hqc_pos) hqt_ge).trans_eq
              (by field_simp [hqc_pos.ne', h1mγ.ne'])
          have hlog_le : Real.logb 2 ((W a b).toReal / (qTilde b).toReal) ≤
              Real.logb 2 ((W a b).toReal / (q_c b).toReal) + δ / 4 := by
            have := (Real.logb_le_logb_of_le (b := 2) (by norm_num) (div_pos hw_pos hqt_pos)
              hdiv_le).trans_eq (Real.logb_mul (div_pos hw_pos hqc_pos).ne'
              (div_pos one_pos h1mγ).ne')
            linarith
          have := mul_le_mul_of_nonneg_left hlog_le
            (mul_nonneg (mul_nonneg hn_pos.le hp_pos.le) hw_pos.le)
          linarith
    have hsum_all :
        Real.logb 2 ((dmcExtend n W x y).toReal / (PMF.pi (fun _ : Fin n ↦ qTilde) y).toReal) ≤
          (n : ℝ) * (infoCapacity W + δ / 2) := by
      rw [hlog_eq]
      have h1 :
          (∑ a : X, ∑ b : Y,
            (jointCount x y a b : ℝ) * Real.logb 2 ((W a b).toReal / (qTilde b).toReal)) ≤
          (∑ a : X, ∑ b : Y,
            ((c.1 a).1 : ℝ) * (W a b).toReal * Real.logb 2 ((W a b).toReal / (qTilde b).toReal)) +
            (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * α_typ * B_const * (n : ℝ) :=
        (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hstep1 a b).trans_eq (by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring)
      have hsum_prob : (∑ a : X, ∑ b : Y, (p_c a).toReal * (W a b).toReal * (δ / 4)) = δ / 4 := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have : ∀ a : X, (∑ b : Y, (W a b).toReal * (δ / 4)) = δ / 4 := fun a ↦ by
          rw [← Finset.sum_mul, (W a).sum_toReal_eq_one, one_mul]
        simp_rw [this, ← Finset.sum_mul, p_c.sum_toReal_eq_one, one_mul]
      have h2 :
          (∑ a : X, ∑ b : Y,
            ((c.1 a).1 : ℝ) * (W a b).toReal * Real.logb 2 ((W a b).toReal / (qTilde b).toReal)) ≤
            (n : ℝ) * (channelMutualInfo p_c W + δ / 4) := by
        refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hstep2 a b).trans_eq ?_
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [← channelMutualInfo_eq_sum p_c W, hsum_prob]
      nlinarith [channelMutualInfo_le_infoCapacity p_c W]
    exact (div_le_iff₀ hpi_pos).mp
      ((Real.logb_le_iff_le_rpow (by norm_num) (div_pos hpos hpi_pos)).mp hsum_all)

private lemma eventually_rpow_mul_two_pow_neg_le {s r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ (n : ℕ) in Filter.atTop, (n : ℝ) ^ s * (2 : ℝ) ^ (-(n : ℝ) * r) ≤ c := by
  have hb : 0 < r * Real.log 2 := mul_pos hr (Real.log_pos (by norm_num))
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * Real.exp (-(r * Real.log 2) * (n : ℝ)))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (r * Real.log 2) hb).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (ge_mem_nhds hc)] with n hn
  rwa [show (2 : ℝ) ^ (-(n : ℝ) * r) = Real.exp (-(r * Real.log 2) * (n : ℝ)) by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring]

private lemma exists_covering_seq_of_type {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) (qTilde : PMF Y) (α_typ K ε₁ : ℝ)
    (hK : 0 < K) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1)
    {n L : ℕ} (c : TypeVec X n) (D : Set (Fin n → Y)) (hL_pos : 1 ≤ L)
    (hbound : ∀ x : Fin n → X, empType x = c → ∀ y ∈ typSet n W α_typ x,
      (dmcExtend n W x y).toReal ≤ K * (PMF.pi (fun _ : Fin n ↦ qTilde) y).toReal)
    (hunion : ((Fintype.card X : ℝ) ^ n) *
      (2 * Real.exp (-((L : ℝ) * (ε₁ / K) ^ 2 / (8 * (1 / K))))) < 1) :
    ∃ ySeq : Fin L → (Fin n → Y), ∀ x : Fin n → X, empType x = c →
      |(1 / (L : ℝ)) * ∑ ℓ : Fin L, D.indicator (fun z ↦ if z ∈ typSet n W α_typ x
            then (dmcExtend n W x z).toReal / (PMF.pi (fun _ : Fin n ↦ qTilde) z).toReal
            else 0) (ySeq ℓ) -
          idOutProb W (PMF.pure x) (D ∩ (typSet n W α_typ x : Set (Fin n → Y)))| ≤ ε₁ := by
  classical
  let π : PMF (Fin n → Y) := PMF.pi (fun _ : Fin n ↦ qTilde)
  let πL : PMF (Fin L → (Fin n → Y)) := PMF.pi (fun _ : Fin L ↦ π)
  let X_c : Finset (Fin n → X) := Finset.univ.filter fun x ↦ empType x = c
  let f : (Fin n → X) → (Fin n → Y) → ℝ := fun x y ↦
    if y ∈ D ∧ y ∈ typSet n W α_typ x
    then (dmcExtend n W x y).toReal / (K * (π y).toReal) else 0
  have hf_bounds : ∀ x ∈ X_c, ∀ y : Fin n → Y, 0 ≤ f x y ∧ f x y ≤ 1 := fun x hx y ↦ by
    have hxc : empType x = c := (Finset.mem_filter.mp hx).2
    dsimp [f]; split_ifs with hy
    · refine ⟨by positivity, ?_⟩
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := π y)) with hpi0 | hpi_pos
      · simp [← hpi0]
      · exact div_le_one_of_le₀ (hbound x hxc y hy.2) (by positivity)
    · exact ⟨le_rfl, zero_le_one⟩
  have hmean : ∀ x ∈ X_c, (∑ y : Fin n → Y, (π y).toReal * f x y) =
      idOutProb W (PMF.pure x) (D ∩ (typSet n W α_typ x : Set (Fin n → Y))) / K := fun x hx ↦ by
    have hxc : empType x = c := (Finset.mem_filter.mp hx).2
    rw [idOutProb_pure_eq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp [f]
    by_cases hy : y ∈ D ∧ y ∈ typSet n W α_typ x
    · have hy_mem : y ∈ D ∩ (typSet n W α_typ x : Set (Fin n → Y)) :=
        ⟨hy.1, Finset.mem_coe.mpr hy.2⟩
      simp only [hy, and_self, ↓reduceIte, Set.indicator_of_mem hy_mem]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := π y)) with hpi0 | hpi_pos
      · have hdmc0 : (dmcExtend n W x y).toReal = 0 := le_antisymm
          ((hbound x hxc y hy.2).trans_eq (by rw [← hpi0, mul_zero])) ENNReal.toReal_nonneg
        rw [← hpi0, zero_mul]
        simp only [dmcExtend_apply, PMF.pi_apply] at hdmc0 ⊢
        rw [hdmc0, zero_div]
      · field_simp [hpi_pos.ne', hK.ne']
    · have hy_not : y ∉ D ∩ (typSet n W α_typ x : Set (Fin n → Y)) := fun h ↦
        hy ⟨h.1, Finset.mem_coe.mp h.2⟩
      simp only [hy, ↓reduceIte, mul_zero, Set.indicator_of_notMem hy_not, zero_div]
  have hmean_le : ∀ x ∈ X_c, (∑ y : Fin n → Y, (π y).toReal * f x y) ≤ 1 / K := fun x hx ↦ by
    rw [hmean x hx]; exact div_le_div_of_nonneg_right (idOutProb_le_one W _ _) hK.le
  let badY : (Fin n → X) → Finset (Fin L → (Fin n → Y)) := fun x ↦ Finset.univ.filter fun ySeq ↦
    (L : ℝ) * (ε₁ / K) ≤
      |∑ ℓ : Fin L, f x (ySeq ℓ) - (L : ℝ) * (∑ y : Fin n → Y, (π y).toReal * f x y)|
  have hbad_prob : ∀ x ∈ X_c, (∑ ySeq ∈ badY x, (πL ySeq).toReal) ≤
      2 * Real.exp (-((L : ℝ) * (ε₁ / K) ^ 2 / (8 * (1 / K)))) := fun x hx ↦ by
    have hch := pmf_pi_abs_sum_sub_ge_le L π (f x) (fun y ↦ (hf_bounds x hx y).1)
      (fun y ↦ (hf_bounds x hx y).2) (hmean_le x hx) (div_pos hε₁ hK)
      (div_le_div_of_nonneg_right hε₁_le hK.le)
    rwa [← Finset.sum_filter] at hch
  have hunion_prob : (∑ ySeq ∈ X_c.biUnion badY, (πL ySeq).toReal) < 1 := by
    have h1 : (∑ ySeq ∈ X_c.biUnion badY, (πL ySeq).toReal) ≤
        ∑ x ∈ X_c, ∑ ySeq ∈ badY x, (πL ySeq).toReal :=
      calc
        ∑ ySeq ∈ X_c.biUnion badY, (πL ySeq).toReal
          ≤ ∑ ySeq ∈ X_c.biUnion badY, ∑ x ∈ X_c, if ySeq ∈ badY x then (πL ySeq).toReal else 0 :=
            Finset.sum_le_sum fun ySeq hy ↦ by
              obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
              exact (by simp only [hyx, ↓reduceIte] : (πL ySeq).toReal = _).trans_le
                (Finset.single_le_sum (f := fun x' ↦ if ySeq ∈ badY x' then (πL ySeq).toReal else 0)
                  (fun _ _ ↦ by split_ifs <;> positivity) hx)
        _ ≤ ∑ ySeq : Fin L → (Fin n → Y),
              ∑ x ∈ X_c, if ySeq ∈ badY x then (πL ySeq).toReal else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        _ = ∑ x ∈ X_c, ∑ ySeq : Fin L → (Fin n → Y),
              if ySeq ∈ badY x then (πL ySeq).toReal else 0 := Finset.sum_comm
        _ = ∑ x ∈ X_c, ∑ ySeq ∈ badY x, (πL ySeq).toReal :=
            Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_filter]; simp [badY]
    have h2 : (∑ x ∈ X_c, ∑ ySeq ∈ badY x, (πL ySeq).toReal) ≤ (X_c.card : ℝ) *
        (2 * Real.exp (-((L : ℝ) * (ε₁ / K) ^ 2 / (8 * (1 / K))))) :=
      (Finset.sum_le_sum fun x hx ↦ hbad_prob x hx).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hXc_card : (X_c.card : ℝ) ≤ (Fintype.card X : ℝ) ^ n := by
      exact_mod_cast (Finset.card_le_univ X_c).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin])
    exact (h1.trans (h2.trans (mul_le_mul_of_nonneg_right hXc_card (by positivity)))).trans_lt
      hunion
  have hex_good : ∃ ySeq : Fin L → (Fin n → Y), ySeq ∉ X_c.biUnion badY := by
    by_contra hall; push Not at hall
    rw [Finset.eq_univ_iff_forall.mpr hall, πL.sum_toReal_eq_one] at hunion_prob
    exact lt_irrefl (1 : ℝ) hunion_prob
  obtain ⟨ySeq, hySeq⟩ := hex_good
  refine ⟨ySeq, fun x hxc ↦ ?_⟩
  have hx_mem : x ∈ X_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩
  have hlt : |∑ ℓ : Fin L, f x (ySeq ℓ) - (L : ℝ) * (∑ y : Fin n → Y, (π y).toReal * f x y)| <
      (L : ℝ) * (ε₁ / K) := by
    have : ySeq ∉ badY x := fun h ↦ hySeq (Finset.mem_biUnion.mpr ⟨x, hx_mem, h⟩)
    simpa [badY, Finset.mem_filter] using this
  have hL_pos_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have havg_eq :
      (1 / (L : ℝ)) * ∑ ℓ : Fin L, D.indicator (fun z ↦ if z ∈ typSet n W α_typ x
          then (dmcExtend n W x z).toReal / (π z).toReal else 0) (ySeq ℓ) =
        (K / (L : ℝ)) * ∑ ℓ : Fin L, f x (ySeq ℓ) := by
    have hcongr : (∑ ℓ : Fin L, D.indicator (fun z ↦ if z ∈ typSet n W α_typ x
          then (dmcExtend n W x z).toReal / (π z).toReal else 0) (ySeq ℓ)) =
        ∑ ℓ : Fin L, f x (ySeq ℓ) * K := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; dsimp [f]
      by_cases hD : ySeq ℓ ∈ D <;> by_cases hT : ySeq ℓ ∈ typSet n W α_typ x
      · simp only [Set.indicator_of_mem hD, hD, hT, and_self, ↓reduceIte]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := π (ySeq ℓ))) with hpi0 | hpi_pos
        · rw [← hpi0, mul_zero, div_zero, zero_mul]
        · field_simp [hpi_pos.ne', hK.ne']
      · simp only [Set.indicator_of_mem hD, hD, hT, and_false, ↓reduceIte, zero_mul]
      · simp only [Set.indicator_of_notMem hD, hD, false_and, ↓reduceIte, zero_mul]
      · simp only [Set.indicator_of_notMem hD, hD, false_and, ↓reduceIte, zero_mul]
    rw [hcongr, ← Finset.sum_mul]; ring
  have hid_eq : idOutProb W (PMF.pure x) (D ∩ (typSet n W α_typ x : Set (Fin n → Y))) =
      (K / (L : ℝ)) * ((L : ℝ) * (∑ y : Fin n → Y, (π y).toReal * f x y)) := by
    rw [hmean x hx_mem]; field_simp [hK.ne', hL_pos_real.ne']
  rw [havg_eq, hid_eq, ← mul_sub, abs_mul, abs_of_pos (div_pos hK hL_pos_real)]
  exact (mul_le_mul_of_nonneg_left hlt.le (div_pos hK hL_pos_real).le).trans_eq
    (by field_simp [hK.ne', hL_pos_real.ne'])

/-- **Ahlswede–Dueck–Winter strong converse for randomized identification**:
for any discrete memoryless channel `W` on a finite nonempty input alphabet `X`, any Type I /
Type II error bounds `lam₁, lam₂ ≥ 0` with `lam₁ + lam₂ < 1`, and any slack `δ > 0`, for all
sufficiently large blocklengths `n`, every `(lam₁, lam₂)`-error-bounded `(n, N)` identification
code satisfies `N ≤ 2 ^ (2 ^ (n * (infoCapacity W + δ)))`. -/
theorem ahlswedeDueckWinter_strong_converse {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {lam₁ lam₂ : ℝ} (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂)
    (hsum : lam₁ + lam₂ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (N : ℕ) (C : IdentificationCode X Y n N),
      C.IsErrorBounded W lam₁ lam₂ →
        (N : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ))) := by
  classical
  by_cases hsubX : Subsingleton X
  · refine Filter.Eventually.of_forall fun n N C hC ↦
      (by exact_mod_cast hC.le_one_of_subsingleton_left hsum : (N : ℝ) ≤ 1).trans
        (Real.one_le_rpow (by norm_num) (by positivity))
  by_cases hsubY : Subsingleton Y
  · refine Filter.Eventually.of_forall fun n N C hC ↦
      (by exact_mod_cast hC.le_one_of_subsingleton_right hsum : (N : ℝ) ≤ 1).trans
        (Real.one_le_rpow (by norm_num) (by positivity))
  have hcardY_pos : 1 ≤ Fintype.card Y := by
    obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨b, _⟩ := (W x₀).support_nonempty
    exact Fintype.card_pos_iff.mpr ⟨b⟩
  obtain ⟨γ₀, hγ, B_const, α_typ, qMin, _, _, hlog_γ, hqMin_pos, _, hB_pos, hα_pos, hα_bound,
    hmix⟩ := exists_mix_params W hδ
  have h1mγ : 0 < 1 - (γ₀ : ℝ) := by linarith
  let ε₁ : ℝ := (1 - lam₁ - lam₂) / 4
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; linarith
  have hε₁_le : ε₁ ≤ 1 := by dsimp [ε₁]; linarith
  have hcheb_ev : ∀ᶠ (n : ℕ) in Filter.atTop,
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (α_typ ^ 2 * (n : ℝ)) <
        (1 - lam₁ - lam₂) / 2 := by
    have hden_pos : 0 < α_typ ^ 2 * ((1 - lam₁ - lam₂) / 2) := by
      have : 0 < 1 - lam₁ - lam₂ := by linarith
      positivity
    let M₀ : ℝ := (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) /
      (α_typ ^ 2 * ((1 - lam₁ - lam₂) / 2))
    filter_upwards [eventually_gt_atTop (Nat.ceil M₀)] with n hn
    have hM₀n : M₀ < (n : ℝ) := (Nat.le_ceil M₀).trans_lt (Nat.cast_lt.mpr hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := (div_nonneg (by positivity) hden_pos.le).trans_lt hM₀n
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hden_pos).mp hM₀n]
  let c₀ : ℝ := ε₁ ^ 2 / 8
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let aX : ℝ := Real.log (Fintype.card X : ℝ) + Real.log 2 + 1
  have haX_pos : 0 < aX := by
    have := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := X) :
      (1 : ℝ) ≤ (Fintype.card X : ℝ))
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp [aX]; linarith
  have hunion_ev := eventually_rpow_mul_two_pow_neg_le (s := (1 : ℝ)) (r := δ / 4)
    (c := c₀ / aX) (by linarith) (div_pos hc₀_pos haX_pos)
  let C_poly : ℝ := 2 ^ (Fintype.card X + 1) * (Real.logb 2 (Fintype.card Y : ℝ) + 1)
  have hC_poly_pos : 0 < C_poly := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hcardY_pos : (1 : ℝ) ≤ (Fintype.card Y : ℝ))
    dsimp [C_poly]; positivity
  have hcard_ev := eventually_rpow_mul_two_pow_neg_le (s := (Fintype.card X + 1 : ℕ))
    (r := δ / 4) (c := 1 / C_poly) (by linarith) (one_div_pos.mpr hC_poly_pos)
  filter_upwards [eventually_ge_atTop 1, hcheb_ev, hunion_ev, hcard_ev] with
      n hn1 hcheb hunion_bd hcard_bd N C hC
  rcases le_or_gt N 1 with hN1 | hN2
  · exact (by exact_mod_cast hN1 : (N : ℝ) ≤ 1).trans
      (Real.one_le_rpow (by norm_num) (by positivity))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    set K : ℝ := (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ / 2))
    have hK_ge1 : 1 ≤ K := Real.one_le_rpow (by norm_num)
      (mul_nonneg hn_pos.le (add_nonneg (infoCapacity_nonneg W) (by linarith)))
    have hK_pos : 0 < K := by positivity
    let L : ℕ := ⌈K * (2 : ℝ) ^ ((n : ℝ) * (δ / 4))⌉₊
    have hL_ge : K * (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) ≤ (L : ℝ) := Nat.le_ceil _
    have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
    have hL_le : (L : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + 3 * δ / 4)) := by
      have hceil_lt := Nat.ceil_lt_add_one (a := K * (2 : ℝ) ^ ((n : ℝ) * (δ / 4))) (by positivity)
      have hKL_ge1 : 1 ≤ K * (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) := one_le_mul_of_one_le_of_one_le
        hK_ge1 (Real.one_le_rpow (by norm_num) (mul_nonneg hn_pos.le (by linarith)))
      have hK_prod : K * (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) =
          (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + 3 * δ / 4)) := by
        dsimp [K]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      linarith
    have hunion_lt : ((Fintype.card X : ℝ) ^ n) *
        (2 * Real.exp (-((L : ℝ) * (ε₁ / K) ^ 2 / (8 * (1 / K))))) < 1 := by
      have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hexp_ge : c₀ * (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) ≤
          (L : ℝ) * (ε₁ / K) ^ 2 / (8 * (1 / K)) := by
        rw [show c₀ * (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) =
          (K * (2 : ℝ) ^ ((n : ℝ) * (δ / 4))) * (ε₁ / K) ^ 2 / (8 * (1 / K)) by
          dsimp [c₀]; field_simp [hK_pos.ne']]
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_right hL_ge (by positivity)
      have hlog_lt : Real.log 2 + (n : ℝ) * Real.log (Fintype.card X : ℝ) <
          c₀ * (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) := by positivity
        rw [Real.rpow_one, neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← div_eq_mul_inv] at hunion_bd
        have h2 := (div_le_iff₀ h2pos).mp hunion_bd
        have hmul_aX : (n : ℝ) * aX ≤ c₀ * (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) :=
          (mul_le_mul_of_nonneg_right h2 haX_pos.le).trans_eq (by field_simp [haX_pos.ne'])
        have hlog2_le : Real.log 2 ≤ (n : ℝ) * Real.log 2 :=
          le_mul_of_one_le_left (Real.log_pos (by norm_num)).le hn_ge1
        dsimp [aX] at hmul_aX; nlinarith
      have hexp_bound : 2 * (Fintype.card X : ℝ) ^ n <
          Real.exp ((L : ℝ) * (ε₁ / K) ^ 2 / (8 * (1 / K))) := by
        rw [show 2 * (Fintype.card X : ℝ) ^ n =
            Real.exp (Real.log 2 + (n : ℝ) * Real.log (Fintype.card X : ℝ)) by
          rw [Real.exp_add, Real.exp_log (by norm_num), ← Real.rpow_natCast,
            Real.rpow_def_of_pos hX_pos, mul_comm (n : ℝ), mul_comm 2]]
        exact Real.exp_lt_exp.mpr (hlog_lt.trans_le hexp_ge)
      rw [show ((Fintype.card X : ℝ) ^ n) *
          (2 * Real.exp (-((L : ℝ) * (ε₁ / K) ^ 2 / (8 * (1 / K))))) =
          (2 * (Fintype.card X : ℝ) ^ n) /
            Real.exp ((L : ℝ) * (ε₁ / K) ^ 2 / (8 * (1 / K))) by rw [Real.exp_neg]; ring,
        div_lt_one (Real.exp_pos _)]
      exact hexp_bound
    have hcov_all : ∀ (c : TypeVec X n) (D : Set (Fin n → Y)),
        ∃ ySeq : Fin L → (Fin n → Y), ∀ x : Fin n → X, empType x = c →
          |(1 / (L : ℝ)) * ∑ ℓ : Fin L, D.indicator (fun z ↦ if z ∈ typSet n W α_typ x
                then (dmcExtend n W x z).toReal / (PMF.pi (fun _ : Fin n ↦
                  channelOutputPMF ((typePMF hn1 c).mix hγ (PMF.uniformFintype X)) W) z).toReal
                else 0) (ySeq ℓ) -
              idOutProb W (PMF.pure x) (D ∩ (typSet n W α_typ x : Set (Fin n → Y)))| ≤ ε₁ :=
      fun c D ↦ exists_covering_seq_of_type W
        (channelOutputPMF ((typePMF hn1 c).mix hγ (PMF.uniformFintype X)) W) α_typ K ε₁
        hK_pos hε₁_pos hε₁_le c D hL_pos
        (fun x hxc y hy ↦ dmcExtend_le_rpow_mul_pi_qTilde W hlog_γ h1mγ hqMin_pos hB_pos hα_pos
          hα_bound hmix hn1 c x hxc y hy) hunion_lt
    choose ySeq hySeq using fun (c : TypeVec X n) (j : Fin N) ↦ hcov_all c (C.decoder j)
    let φ : Fin N → TypeVec X n → (Fin L → (Fin n → Y)) × Finset (Fin L) := fun j c ↦
      (ySeq c j, Finset.univ.filter fun ℓ : Fin L ↦ ySeq c j ℓ ∈ C.decoder j)
    have hφ_inj : Function.Injective φ := by
      intro j₁ j₂ hφeq; by_contra hjne
      have hpoint : ∀ x : Fin n → X,
          idOutProb W (PMF.pure x) (C.decoder j₁) - idOutProb W (PMF.pure x) (C.decoder j₂) ≤
            2 * ε₁ + (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (α_typ ^ 2 * (n : ℝ)) := by
        intro x; set c := empType x
        have hy_eq : ySeq c j₁ = ySeq c j₂ := congrArg (fun f ↦ (f c).1) hφeq
        have hS_eq : (Finset.univ.filter fun ℓ : Fin L ↦ ySeq c j₁ ℓ ∈ C.decoder j₁) =
            (Finset.univ.filter fun ℓ : Fin L ↦ ySeq c j₂ ℓ ∈ C.decoder j₂) :=
          congrArg (fun f ↦ (f c).2) hφeq
        have hmem_iff : ∀ ℓ : Fin L, (ySeq c j₂ ℓ ∈ C.decoder j₁) ↔ (ySeq c j₂ ℓ ∈ C.decoder j₂) :=
          fun ℓ ↦ by simpa [hy_eq] using Finset.ext_iff.mp hS_eq ℓ
        have hsum_eq :
            (∑ ℓ : Fin L, (C.decoder j₁).indicator (fun z ↦ if z ∈ typSet n W α_typ x
                then (dmcExtend n W x z).toReal / (PMF.pi (fun _ : Fin n ↦
                  channelOutputPMF ((typePMF hn1 c).mix hγ (PMF.uniformFintype X)) W) z).toReal
                else 0) (ySeq c j₁ ℓ)) =
            (∑ ℓ : Fin L, (C.decoder j₂).indicator (fun z ↦ if z ∈ typSet n W α_typ x
                then (dmcExtend n W x z).toReal / (PMF.pi (fun _ : Fin n ↦
                  channelOutputPMF ((typePMF hn1 c).mix hγ (PMF.uniformFintype X)) W) z).toReal
                else 0) (ySeq c j₂ ℓ)) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [hy_eq]
          by_cases hmem : ySeq c j₂ ℓ ∈ C.decoder j₂
          · rw [Set.indicator_of_mem ((hmem_iff ℓ).mpr hmem), Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem ((hmem_iff ℓ).not.mpr hmem), Set.indicator_of_notMem hmem]
        have h1 := hySeq c j₁ x rfl; have h2 := hySeq c j₂ x rfl; rw [hsum_eq] at h1
        have htyp_diff :
            idOutProb W (PMF.pure x) (C.decoder j₁ ∩ (typSet n W α_typ x : Set (Fin n → Y))) -
              idOutProb W (PMF.pure x) (C.decoder j₂ ∩ (typSet n W α_typ x : Set (Fin n → Y))) ≤
                2 * ε₁ := by linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
        have hj1_le : idOutProb W (PMF.pure x) (C.decoder j₁) ≤
            idOutProb W (PMF.pure x) (C.decoder j₁ ∩ (typSet n W α_typ x : Set (Fin n → Y))) +
              idOutProb W (PMF.pure x) (typSet n W α_typ x : Set (Fin n → Y))ᶜ := by
          have hsub : C.decoder j₁ ⊆ (C.decoder j₁ ∩ (typSet n W α_typ x : Set (Fin n → Y))) ∪
              (typSet n W α_typ x : Set (Fin n → Y))ᶜ := fun y hy ↦ by
            by_cases hT : y ∈ (typSet n W α_typ x : Set (Fin n → Y))
            · exact Or.inl ⟨hy, hT⟩
            · exact Or.inr hT
          exact (idOutProb_mono W (PMF.pure x) hsub).trans (idOutProb_union_le _ _ _ _)
        have hj2_ge := idOutProb_mono W (PMF.pure x)
          (Set.inter_subset_left (s := C.decoder j₂) (t := (typSet n W α_typ x : Set (Fin n → Y))))
        linarith [idOutProb_typSet_compl_le hn1 W hα_pos x]
      have hdiff_enc :
          idOutProb W (C.encoder j₁) (C.decoder j₁) - idOutProb W (C.encoder j₁) (C.decoder j₂) ≤
            2 * ε₁ + (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (α_typ ^ 2 * (n : ℝ)) := by
        rw [idOutProb_eq_sum_encoder, idOutProb_eq_sum_encoder, ← Finset.sum_sub_distrib]
        calc
          ∑ x : Fin n → X, ((C.encoder j₁ x).toReal * idOutProb W (PMF.pure x) (C.decoder j₁) -
              (C.encoder j₁ x).toReal * idOutProb W (PMF.pure x) (C.decoder j₂))
            = ∑ x : Fin n → X, (C.encoder j₁ x).toReal * (idOutProb W (PMF.pure x) (C.decoder j₁) -
                idOutProb W (PMF.pure x) (C.decoder j₂)) :=
              Finset.sum_congr rfl fun x _ ↦ by ring
          _ ≤ ∑ x : Fin n → X, (C.encoder j₁ x).toReal *
                (2 * ε₁ + (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (α_typ ^ 2 * (n : ℝ))) :=
              Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpoint x) ENNReal.toReal_nonneg
          _ = _ := by rw [← Finset.sum_mul, (C.encoder j₁).sum_toReal_eq_one, one_mul]
      rw [IdentificationCode.isErrorBounded_iff] at hC
      have h1_err : 1 - lam₁ ≤ idOutProb W (C.encoder j₁) (C.decoder j₁) := by
        have := hC.1 j₁; rw [idOutProb_compl] at this; linarith
      have h2_err := hC.2 j₁ j₂ hjne
      have h2eps : 2 * ε₁ = (1 - lam₁ - lam₂) / 2 := by dsimp [ε₁]; ring
      linarith
    have hcardN : N ≤ Fintype.card (TypeVec X n → (Fin L → (Fin n → Y)) × Finset (Fin L)) := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj
    have hbase_eq : (Fintype.card Y : ℝ) ^ n * 2 =
        (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) + 1) := by
      have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr hcardY_pos
      calc
        (Fintype.card Y : ℝ) ^ n * 2
          = ((2 : ℝ) ^ Real.logb 2 (Fintype.card Y : ℝ)) ^ (n : ℝ) * (2 : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hYpos, Real.rpow_natCast, Real.rpow_one]
        _ = _ := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm (Real.logb 2 _)]
    have hN_pow : (N : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * (Fintype.card (TypeVec X n) : ℝ) *
        ((n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) + 1)) := by
      have hN_cast : (N : ℝ) ≤ (((Fintype.card Y : ℝ) ^ n * 2) ^ L) ^ Fintype.card (TypeVec X n) :=
        by exact_mod_cast hcardN.trans_eq (by
          simp [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]; ring)
      rw [hbase_eq, ← Real.rpow_natCast (_ ^ L), ← Real.rpow_natCast ((2 : ℝ) ^ _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hN_cast
      exact hN_cast.trans_eq (by congr 1; ring)
    have hexp_le : (L : ℝ) * (Fintype.card (TypeVec X n) : ℝ) *
        ((n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) + 1) ≤
          (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ)) := by
      have htv2 : (Fintype.card (TypeVec X n) : ℝ) ≤
          (2 : ℝ) ^ Fintype.card X * (n : ℝ) ^ Fintype.card X :=
        ((by exact_mod_cast card_typeVec_le n : (Fintype.card (TypeVec X n) : ℝ) ≤
          (n + 1 : ℝ) ^ Fintype.card X).trans (pow_le_pow_left₀ (by positivity)
          (by linarith) _)).trans_eq (mul_pow _ _ _)
      have hYlog_nonneg := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast hcardY_pos : (1 : ℝ) ≤ (Fintype.card Y : ℝ))
      have hlin_le : (n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) + 1 ≤
          (n : ℝ) * (Real.logb 2 (Fintype.card Y : ℝ) + 1) := by nlinarith
      have hpoly_le : (2 : ℝ) * (Fintype.card (TypeVec X n) : ℝ) *
          ((n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) + 1) ≤
            C_poly * (n : ℝ) ^ ((Fintype.card X + 1 : ℕ) : ℝ) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left htv2 (by norm_num)) hlin_le
          (by positivity) (by positivity)).trans_eq (by
          dsimp [C_poly]; rw [Real.rpow_natCast, pow_succ, pow_succ]; ring)
      have hpoly_two : C_poly * (n : ℝ) ^ ((Fintype.card X + 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) := by positivity
        rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv] at hcard_bd
        exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ h2pos).mp hcard_bd)
          hC_poly_pos.le).trans_eq (by field_simp [hC_poly_pos.ne'])
      calc
        _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + 3 * δ / 4))) *
              (Fintype.card (TypeVec X n) : ℝ) *
                ((n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hL_le (Nat.cast_nonneg _)) (by positivity)
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + 3 * δ / 4)) * (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) := by
            rw [show (2 * (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + 3 * δ / 4))) *
                (Fintype.card (TypeVec X n) : ℝ) *
                ((n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) + 1) =
                (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + 3 * δ / 4)) *
                ((2 : ℝ) * (Fintype.card (TypeVec X n) : ℝ) *
                ((n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) + 1)) by ring]
            exact mul_le_mul_of_nonneg_left (hpoly_le.trans hpoly_two) (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    exact hN_pow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)

/-- Logarithmic form of `ahlswedeDueckWinter_strong_converse`: eventually in `n`, every
`(lam₁, lam₂)`-error-bounded `(n, N)` identification code satisfies
`Real.logb 2 (N : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ))`. -/
theorem logb_le_of_isErrorBounded_id {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {lam₁ lam₂ : ℝ} (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂)
    (hsum : lam₁ + lam₂ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (N : ℕ) (C : IdentificationCode X Y n N),
      C.IsErrorBounded W lam₁ lam₂ →
        Real.logb 2 (N : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ)) := by
  filter_upwards [ahlswedeDueckWinter_strong_converse W h1 h2 hsum hδ] with n hn N C hC
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [CharP.cast_eq_zero, Real.logb_zero]; positivity
  · exact (Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))).mpr
      (hn N C hC)

/-- Eventually in `n`, the maximum `(lam₁, lam₂)`-error-bounded identification code size
`maxIdCodeSize W n lam₁ lam₂` is bounded above by `2 ^ (2 ^ (n * (infoCapacity W + δ)))`. -/
theorem maxIdCodeSize_le_two_pow_two_pow {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {lam₁ lam₂ : ℝ} (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂)
    (hsum : lam₁ + lam₂ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      (maxIdCodeSize W n lam₁ lam₂ : ℝ) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ))) := by
  filter_upwards [ahlswedeDueckWinter_strong_converse W h1 h2 hsum hδ] with n hn
  obtain ⟨C, hC⟩ := exists_code_maxIdCodeSize W n hsum
  exact hn (maxIdCodeSize W n lam₁ lam₂) C hC

/-- Logarithmic strong converse bound for `maxIdCodeSize W n lam₁ lam₂`. -/
theorem logb_maxIdCodeSize_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {lam₁ lam₂ : ℝ} (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂)
    (hsum : lam₁ + lam₂ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      Real.logb 2 (maxIdCodeSize W n lam₁ lam₂ : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + δ)) := by
  filter_upwards [logb_le_of_isErrorBounded_id W h1 h2 hsum hδ] with n hn
  obtain ⟨C, hC⟩ := exists_code_maxIdCodeSize W n hsum
  exact hn (maxIdCodeSize W n lam₁ lam₂) C hC

/-- Every achievable identification rate satisfies `R ≤ infoCapacity W`. -/
theorem IsAchievableIdRate.le_infoCapacity {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (hR : IsAchievableIdRate W R) : R ≤ infoCapacity W := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have hsum : (1 / 4 : ℝ) + 1 / 4 < 1 := by norm_num
  have hev := (((isAchievableIdRate_iff.mp hR).2 (1 / 4) h14 (1 / 4) h14 (ε / 3) (by linarith)).and
    (logb_le_of_isErrorBounded_id W h14.le h14.le hsum (by linarith : 0 < ε / 3))).and
    (Filter.eventually_ge_atTop 1)
  obtain ⟨n, ⟨⟨N, C, hN, hC⟩, hconv⟩, hn1⟩ := hev.exists
  have hle : (2 : ℝ) ^ ((n : ℝ) * (R - ε / 3)) ≤ (2 : ℝ) ^ ((n : ℝ) * (infoCapacity W + ε / 3)) :=
    hN.trans (hconv N C hC)
  have hexp : (n : ℝ) * (R - ε / 3) ≤ (n : ℝ) * (infoCapacity W + ε / 3) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle
  linarith [le_of_mul_le_mul_left hexp (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ))]

/-- **Converse inequality for identification capacity**: `idCapacity W ≤ infoCapacity W`. -/
theorem idCapacity_le_infoCapacity {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : idCapacity W ≤ infoCapacity W := by
  by_cases hne : ({R : ℝ | IsAchievableIdRate W R}).Nonempty
  · rw [idCapacity_def]; exact csSup_le hne fun _ hR ↦ hR.le_infoCapacity
  · rw [idCapacity_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact infoCapacity_nonneg W

end StrongConverse

/-! ### Ahlswede–Dueck coding theorem and identification capacity equality -/

section CodingTheoremAndBSC

private lemma pow_self_le_three_pow_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · norm_num
    · have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hstep : (1 + 1 / (k : ℝ)) ^ k ≤ (3 : ℝ) := by
        have hexp : (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
        refine hexp.trans ?_
        rw [← Real.exp_nat_mul, mul_one_div_cancel hk_real.ne']
        exact Real.exp_one_lt_three.le
      have hratio : ((k + 1 : ℕ) : ℝ) ^ k = (k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k := by
        rw [← mul_pow, show (k : ℝ) * (1 + 1 / (k : ℝ)) = (k + 1 : ℝ) by field_simp [hk_real.ne']]
        push_cast; rfl
      rw [pow_succ', hratio]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul ih hstep (by positivity) (by positivity))
        (by positivity)).trans_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

private lemma choose_le_div_pow {M' k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hkM : k ≤ M') (hlamM : lam * (M' : ℝ) ≤ (k : ℝ)) :
    (M'.choose k : ℝ) ≤ (3 / lam) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp
  · have hdesc_real : (M'.choose k : ℝ) * (k.factorial : ℝ) ≤ (M' : ℝ) ^ k := by
      exact_mod_cast (show k.factorial * M'.choose k ≤ M' ^ k by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow M' k).trans_eq' (mul_comm _ _)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hM_le : (M' : ℝ) ≤ (k : ℝ) / lam := (le_div_iff₀' hlam).mpr hlamM
    calc
      (M'.choose k : ℝ) ≤ (M' : ℝ) ^ k / (k.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hdesc_real
      _ ≤ ((k : ℝ) / lam) ^ k / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M') hM_le k) hfac_pos.le
      _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * (1 / lam) ^ k := by
          rw [div_pow, one_div, inv_pow]; ring
      _ ≤ (3 : ℝ) ^ k * (1 / lam) ^ k :=
          mul_le_mul_of_nonneg_right
            ((div_le_iff₀ hfac_pos).mpr (pow_self_le_three_pow_mul_factorial k)) (by positivity)
      _ = (3 / lam) ^ k := by rw [← mul_pow]; ring

private lemma idOutProb_map_uniformFinsetPMF {X Y Z : Type*} [Fintype Y] [DecidableEq Z]
    (W : DiscreteChannel X Y) {n : ℕ} (A : Finset Z) (hA : A.Nonempty)
    (f : Z → (Fin n → X)) (D : Set (Fin n → Y)) :
    idOutProb W ((uniformFinsetPMF A hA).map f) D =
      (∑ z ∈ A, idOutProb W (PMF.pure (f z)) D) / (A.card : ℝ) := by
  rw [idOutProb_def]
  have hrow : ∀ y : Fin n → Y,
      D.indicator
          (fun w ↦ (channelOutputPMF ((uniformFinsetPMF A hA).map f) (dmcExtend n W) w).toReal)
          y =
        (∑ z ∈ A, D.indicator (fun w ↦ (dmcExtend n W (f z) w).toReal) y) / (A.card : ℝ) := by
    intro y
    have hout :
        (channelOutputPMF ((uniformFinsetPMF A hA).map f) (dmcExtend n W) y).toReal =
          (∑ z ∈ A, (dmcExtend n W (f z) y).toReal) / (A.card : ℝ) := by
      have hbind :
          channelOutputPMF ((uniformFinsetPMF A hA).map f) (dmcExtend n W) y =
            (A.card : ℝ≥0∞)⁻¹ * ∑ z ∈ A, dmcExtend n W (f z) y := by
        rw [channelOutputPMF_def, PMF.bind_map, PMF.bind_apply, tsum_eq_sum (s := A)]
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z hz ↦ by
            dsimp only [Function.comp_apply]; rw [uniformFinsetPMF_apply_of_mem hA hz]
        · intro z hz
          dsimp only [Function.comp_apply]; rw [uniformFinsetPMF_apply_of_notMem hA hz, zero_mul]
      rw [hbind, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum fun z _ ↦ (dmcExtend n W (f z)).apply_ne_top y, inv_mul_eq_div]
    by_cases hy : y ∈ D <;> simp [hy, hout]
  simp_rw [hrow, ← Finset.sum_div, Finset.sum_comm (s := Finset.univ) (t := A)]
  congr 1; exact Finset.sum_congr rfl fun z _ ↦ (idOutProb_pure_eq_sum W (f z) D).symm

/-- **Ahlswede–Dueck coding theorem (direct part)**: every nonnegative rate `R < infoCapacity W`
is an achievable identification rate for `W`. -/
theorem isAchievableIdRate_of_lt_infoCapacity {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (hR0 : 0 ≤ R) (hR : R < infoCapacity W) :
    IsAchievableIdRate W R := by
  classical
  rw [isAchievableIdRate_iff]
  refine ⟨hR0, fun lam₁ h1 lam₂ h2 γ hγ ↦ ?_⟩
  let R' : ℝ := (R + infoCapacity W) / 2
  have hR'_pos : 0 < R' := by dsimp [R']; linarith
  obtain ⟨_, M, B, hMB, hBerr⟩ := isAchievableMaxRate_of_lt_infoCapacity hR'_pos.le
    (show R' < infoCapacity W by dsimp [R']; linarith)
  let lam : ℝ := min (lam₂ / 2) (1 / 4)
  have hlam0 : 0 < lam := lt_min (half_pos h2) (by norm_num)
  have hlam1 : lam < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let eps : ℝ := min (1 / 8 : ℝ) (lam / 24)
  have heps0 : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps1 : eps < 1 / 6 := (min_le_left _ _).trans_lt (by norm_num)
  let η : ℝ := min lam₁ (lam₂ / 2)
  have hη0 : 0 < η := lt_min h1 (half_pos h2)
  have hη_lam : lam + η ≤ lam₂ := by
    linarith [min_le_right lam₁ (lam₂ / 2), show lam ≤ lam₂ / 2 from min_le_left _ _]
  have ht_exp : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * R'))
      Filter.atTop Filter.atTop := by
    have hrate : 0 < R' * Real.log 2 := mul_pos hR'_pos (Real.log_pos (by norm_num))
    refine (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hrate)).congr' ?_
    filter_upwards with n
    rw [Function.comp_apply, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hM_atTop : Filter.Tendsto (fun n : ℕ ↦ (M n : ℝ)) Filter.atTop Filter.atTop := by
    refine tendsto_atTop_mono' _ ?_ ht_exp
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hMn1, hRn⟩ := hMB n hn
    refine (Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr hMn1)).mp ?_
    rw [mul_comm]; exact (le_div_iff₀ (by exact_mod_cast hn)).mp hRn
  let c : ℝ := (lam * eps / 2) * Real.log 2
  have hc_pos : 0 < c := by positivity
  have hlogc_ev : ∀ᶠ (n : ℕ) in Filter.atTop,
      -(Real.log c / Real.log 2) ≤ (lam * eps / 4) * (2 : ℝ) ^ ((n : ℝ) * R') :=
    (ht_exp.const_mul_atTop (by positivity : 0 < lam * eps / 4)).eventually_ge_atTop _
  have hgap_ev : ∀ᶠ (n : ℕ) in Filter.atTop,
      (2 : ℝ) ^ ((n : ℝ) * (R - γ)) ≤ (lam * eps / 4) * (2 : ℝ) ^ ((n : ℝ) * R') := by
    have ht_zero : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) * (R - γ - R')))
        Filter.atTop (nhds 0) := by
      have hrate : 0 < (R' - (R - γ)) * Real.log 2 :=
        mul_pos (by dsimp [R']; linarith) (Real.log_pos (by norm_num))
      refine (Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hrate)).inv_tendsto_atTop.congr' ?_
      filter_upwards with n
      rw [Pi.inv_apply, Function.comp_apply, ← Real.exp_neg,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    filter_upwards [ht_zero.eventually (ge_mem_nhds (by positivity : 0 < lam * eps / 4))] with n hn
    exact (by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring :
      (2 : ℝ) ^ ((n : ℝ) * (R - γ)) = _ * _).trans_le
      (mul_le_mul_of_nonneg_right hn (by positivity))
  filter_upwards [eventually_ge_atTop 1, hBerr.eventually (ge_mem_nhds hη0),
    hM_atTop.eventually_gt_atTop 6, hM_atTop.eventually_ge_atTop (1 / eps),
    hlogc_ev, hgap_ev] with n hn1 herr_le hM6 hMeps hlogc hgap
  obtain ⟨hMn1, hRn⟩ := hMB n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hM6_nat : 6 < Fintype.card (Fin (M n)) := by rw [Fintype.card_fin]; exact_mod_cast hM6
  have hepsM : 1 ≤ eps * (Fintype.card (Fin (M n)) : ℝ) := by
    rw [Fintype.card_fin]; exact (div_le_iff₀' heps0).mp hMeps
  obtain ⟨N, A, hAcard, hAinter, hN_lb⟩ :=
    exists_maximal_subset_family hM6_nat hlam0 hlam1 heps0 heps1 hepsM
  rw [Fintype.card_fin] at hAcard hAinter hN_lb
  set M' : ℕ := ⌈eps * (M n : ℝ)⌉₊
  set k : ℕ := ⌈lam * (M' : ℝ)⌉₊
  obtain ⟨hM'1, hM'M, _, hkM'⟩ := subsetPackingParams_bounds hM6_nat hlam0 hlam1 heps1
    (by simpa [Fintype.card_fin] using hepsM)
  rw [Fintype.card_fin] at hM'1 hM'M hkM'
  have hk_lb : lam * (M' : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hcho_pos : 0 < (M'.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkM')
  have hratio_ge : (2 : ℝ) ≤ (lam * (1 - eps)) / (6 * eps) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [min_le_right (1 / 8 : ℝ) (lam / 24), min_le_left (1 / 8 : ℝ) (lam / 24)]
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'1
  have hN_pow_lb : (M' : ℝ)⁻¹ * (2 : ℝ) ^ k ≤ (N : ℝ) := by
    have h1 : (3 / lam)⁻¹ ^ k ≤ (M'.choose k : ℝ)⁻¹ := by
      rw [inv_pow]; exact inv_anti₀ hcho_pos (choose_le_div_pow hlam0 hkM' hk_lb)
    have h2 : (2 : ℝ) ^ k ≤ (3 / lam)⁻¹ ^ k * ((1 - eps) / (2 * eps)) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num)
        (hratio_ge.trans_eq (by field_simp [hlam0.ne', heps0.ne']; ring)) k
    refine le_trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hM'_pos.le)) ?_
    rw [show (M' : ℝ)⁻¹ * ((3 / lam)⁻¹ ^ k * ((1 - eps) / (2 * eps)) ^ k) =
      (3 / lam)⁻¹ ^ k * (M' : ℝ)⁻¹ * ((1 - eps) / (2 * eps)) ^ k by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hM'_pos.le))
      (pow_nonneg (div_nonneg (by linarith) (by positivity)) k)).trans hN_lb
  have hM_pos_real : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn1
  have hk_ge_lam_eps_M : lam * eps * (M n : ℝ) ≤ (k : ℝ) :=
    ((mul_le_mul_of_nonneg_left (Nat.le_ceil _) hlam0.le).trans_eq' (by ring)).trans hk_lb
  have hN_main : (M n : ℝ)⁻¹ * (2 : ℝ) ^ (lam * eps * (M n : ℝ)) ≤ (N : ℝ) := by
    refine le_trans (mul_le_mul (inv_anti₀ hM'_pos (by exact_mod_cast hM'M)) ?_
      (by positivity) (inv_nonneg.mpr hM'_pos.le)) hN_pow_lb
    rw [← Real.rpow_natCast (2 : ℝ) k]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge_lam_eps_M
  have hlogM_le : Real.logb 2 (M n : ℝ) ≤
      (lam * eps / 2) * (M n : ℝ) - Real.log c / Real.log 2 := by
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hc_pos hM_pos_real)
    rw [Real.log_mul hc_pos.ne' hM_pos_real.ne'] at h1
    have h2 : Real.log (M n : ℝ) ≤ c * (M n : ℝ) - Real.log c := by linarith
    rw [Real.logb]
    exact (div_le_div_of_nonneg_right h2 hlog2.le).trans_eq
      (by dsimp [c]; field_simp [hlog2.ne'])
  have hM_ge_rpow : (2 : ℝ) ^ ((n : ℝ) * R') ≤ (M n : ℝ) := by
    refine (Real.le_logb_iff_rpow_le (by norm_num) hM_pos_real).mp ?_
    rw [mul_comm]; exact (le_div_iff₀ hn_pos).mp hRn
  have hexp_N : (2 : ℝ) ^ ((n : ℝ) * (R - γ)) ≤
      lam * eps * (M n : ℝ) - Real.logb 2 (M n : ℝ) := by
    have h_mid : (lam * eps / 2) * (2 : ℝ) ^ ((n : ℝ) * R') ≤ (lam * eps / 2) * (M n : ℝ) := by
      gcongr
    linarith
  have hlogN : (2 : ℝ) ^ ((n : ℝ) * (R - γ)) ≤ Real.logb 2 (N : ℝ) := by
    have hlog_lhs : Real.logb 2 ((M n : ℝ)⁻¹ * (2 : ℝ) ^ (lam * eps * (M n : ℝ))) =
        lam * eps * (M n : ℝ) - Real.logb 2 (M n : ℝ) := by
      rw [Real.logb_mul (inv_pos.mpr hM_pos_real).ne' (by positivity),
        Real.logb_inv, Real.logb_rpow (by norm_num) (by norm_num)]; ring
    have hlog_mono := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (mul_pos (inv_pos.mpr hM_pos_real) (by positivity)) hN_main
    linarith
  have hAne : ∀ i : Fin N, (A i).Nonempty := fun i ↦
    Finset.card_pos.mp (by rw [hAcard i]; exact hM'1)
  let C : IdentificationCode X Y n N :=
    { encoder := fun i ↦ (uniformFinsetPMF (A i) (hAne i)).map (B n).encoder
      decoder := fun i ↦ (B n).decoder ⁻¹' ((A i : Finset (Fin (M n))) : Set (Fin (M n))) }
  have hcw_le : ∀ (m : Fin (M n)) (E : Set (Fin n → Y)),
      (∀ y ∈ E, (B n).decoder y ≠ m) →
        idOutProb W (PMF.pure ((B n).encoder m)) E ≤ η := fun m E hE ↦ by
    refine le_trans ?_ ((codeWordError_le_maxBlockError W (B n) m).trans herr_le)
    rw [idOutProb_pure_eq_sum, codeWordError_def]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, ite_eq_left_iff.mpr (fun h ↦ absurd (hE y hy) h)]
    · rw [Set.indicator_of_notMem hy]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  refine ⟨N, C, hlogN, ?_⟩
  rw [IdentificationCode.isErrorBounded_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsum_le :
        (∑ m ∈ A i, idOutProb W (PMF.pure ((B n).encoder m)) (C.decoder i)ᶜ) ≤ (M' : ℝ) * η :=
      (Finset.sum_le_sum fun m hm ↦ hcw_le m (C.decoder i)ᶜ
        fun y hy heq ↦ hy (by simpa [C, heq] using hm)).trans_eq
        (by rw [Finset.sum_const, hAcard i, nsmul_eq_mul])
    have hC1 : idOutProb W (C.encoder i) (C.decoder i)ᶜ =
        (∑ m ∈ A i, idOutProb W (PMF.pure ((B n).encoder m)) (C.decoder i)ᶜ) / (M' : ℝ) := by
      simpa [C, hAcard i] using
        idOutProb_map_uniformFinsetPMF W (A i) (hAne i) (B n).encoder (C.decoder i)ᶜ
    rw [hC1]; exact ((div_le_iff₀ hM'_pos).mpr (by linarith)).trans (min_le_left _ _)
  · have hAi_sum : (∑ m ∈ A i \ A j, idOutProb W (PMF.pure ((B n).encoder m)) (C.decoder j)) +
        (∑ m ∈ A i ∩ A j, idOutProb W (PMF.pure ((B n).encoder m)) (C.decoder j)) =
        ∑ m ∈ A i, idOutProb W (PMF.pure ((B n).encoder m)) (C.decoder j) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (A i) (A j)), Finset.sdiff_union_inter]
    have hpart1 :
        (∑ m ∈ A i ∩ A j, idOutProb W (PMF.pure ((B n).encoder m)) (C.decoder j)) ≤
          lam * (M' : ℝ) :=
      ((Finset.sum_le_sum fun m _ ↦ idOutProb_le_one W _ _).trans_eq (by simp)).trans
        (hAinter i j hij).le
    have hpart2 :
        (∑ m ∈ A i \ A j, idOutProb W (PMF.pure ((B n).encoder m)) (C.decoder j)) ≤
          (M' : ℝ) * η :=
      (Finset.sum_le_sum fun m hm ↦ hcw_le m (C.decoder j)
        fun y hy heq ↦ (Finset.mem_sdiff.mp hm).2 (by simpa [C, heq] using hy)).trans
        ((by rw [Finset.sum_const, nsmul_eq_mul] : (∑ _m ∈ A i \ A j, η) = _).trans_le
          (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans_eq (hAcard i))
            hη0.le))
    have hC2 : idOutProb W (C.encoder i) (C.decoder j) =
        (∑ m ∈ A i, idOutProb W (PMF.pure ((B n).encoder m)) (C.decoder j)) / (M' : ℝ) := by
      simpa [C, hAcard i] using
        idOutProb_map_uniformFinsetPMF W (A i) (hAne i) (B n).encoder (C.decoder j)
    rw [hC2]; exact ((div_le_iff₀ hM'_pos).mpr (by linarith)).trans hη_lam

/-- **Direct inequality for identification capacity**: `infoCapacity W ≤ idCapacity W`. -/
theorem infoCapacity_le_idCapacity {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : infoCapacity W ≤ idCapacity W := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases lt_or_ge r 0 with hr_neg | hr0
  · exact hr_neg.le.trans (idCapacity_nonneg W)
  · exact (isAchievableIdRate_of_lt_infoCapacity hr0 hr).le_idCapacity

/-- **Ahlswede–Dueck identification capacity theorem**: for every discrete channel `W` with
nonempty finite input alphabet `X` and finite output alphabet `Y`, the randomized identification
capacity equals Shannon's single-letter mutual-information capacity:
`idCapacity W = infoCapacity W`. -/
theorem idCapacity_eq_infoCapacity {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : idCapacity W = infoCapacity W :=
  le_antisymm (idCapacity_le_infoCapacity W) (infoCapacity_le_idCapacity W)

/-- Identification capacity of the binary symmetric channel `binarySymmetricChannel ε hε0 hε1`
equals `1 - Real.qaryEntropyBase 2 ε`. -/
theorem idCapacity_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    idCapacity (binarySymmetricChannel ε hε0 hε1) = 1 - Real.qaryEntropyBase 2 ε :=
  (idCapacity_eq_infoCapacity _).trans (infoCapacity_binarySymmetricChannel ε hε0 hε1)

/-- Concrete identification capacity evaluation on $\mathrm{BSC}(1/4)$:
`idCapacity (binarySymmetricChannel (1 / 4) h0 h1) = 1 - Real.qaryEntropyBase 2 (1 / 4)`. -/
theorem idCapacity_binarySymmetricChannel_quarter (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1) :
    idCapacity (binarySymmetricChannel (1 / 4) h0 h1) = 1 - Real.qaryEntropyBase 2 (1 / 4) :=
  idCapacity_binarySymmetricChannel (1 / 4) h0 h1

/-- Concrete positive-rate identification achievability witness on $\mathrm{BSC}(1/4)$ at rate
`R = 1 / 10`. -/
theorem isAchievableIdRate_binarySymmetricChannel_quarter (h0 : (0 : ℝ) ≤ 1 / 4)
    (h1 : (1 / 4 : ℝ) ≤ 1) :
    IsAchievableIdRate (binarySymmetricChannel (1 / 4) h0 h1) (1 / 10) := by
  refine isAchievableIdRate_of_lt_infoCapacity (by norm_num) ?_
  rw [← operationalMaxCapacity_eq_infoCapacity]
  calc
    (1 / 10 : ℝ) < 1 - Real.qaryEntropyBase 2 (1 / 4) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h89 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h89
      have hq : Real.qaryEntropyBase 2 (1 / 4) = 2 - (3 / 4 : ℝ) * (Real.log 3 / Real.log 2) := by
        rw [Real.qaryEntropyBase_eq_logb]
        simp only [Nat.cast_ofNat, Real.logb, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one,
          show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num]
        have hl4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
          rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
        have hl34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
          rw [div_eq_mul_inv, Real.log_mul (by norm_num) (by norm_num),
            show (4 : ℝ)⁻¹ = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
        rw [hl4, hl34]; field_simp [hlog2.ne']; ring
      linarith [(lt_div_iff₀ hlog2).mpr (by linarith : (3 / 2 : ℝ) * Real.log 2 < Real.log 3)]
    _ = operationalMaxCapacity (binarySymmetricChannel (1 / 4) h0 h1) :=
        (operationalMaxCapacity_binarySymmetricChannel (1 / 4) h0 h1).symm

end CodingTheoremAndBSC

end InformationTheory

end
