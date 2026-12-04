module

public import PaperLib.RingTheory.MvFormalGroup.Basic
public import PaperLib.RingTheory.MvPowerSeries.InverseFunction
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.MvPowerSeries.Expand

import Mathlib.Algebra.CharP.Quotient
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Functional Equation Operator, Solutions, and Congruence Denominators

This module provides the foundational definitions, recursive solution, DVR specialization, and
congruence/denominator estimates for Hazewinkel's multivariate functional equation lemma, supporting
`PaperLib.RingTheory.MvFormalGroup.FunctionalEquation.Integrality`:

- `MvFormalGroup.feqOp`, `MvFormalGroup.SatisfiesFeq`, `MvFormalGroup.feqSolution`:
  the degree-truncated functional equation operator
  `∑_{1 ≤ k ≤ |d|} s k * (σ ^ k h)(X ^ (q ^ k))`, integrality predicate
  `∀ i d, coeff d (h i - feqOp q σ s h i) ∈ R`, and unique recursive solution `L_g` solving
  `L_g = g + feqOp q σ s L_g`.
- `MvFormalGroup.exists_natCast_mem_and_sigma_mul_unit_of_dvr`: automatic verification of
  `p ∈ I`, `I = Ideal.span {π}`, and `∃ u : Rˣ, σ π = u * π` for a discrete valuation ring `R` of
  characteristic `0` with residue characteristic `p`.
- `MvFormalGroup.multiIndexDiv`, `MvFormalGroup.multiIndexVal`: componentwise `q ^ k`-divisibility
  and multi-index `q`-adic valuation `v_q(e)`.
- `MvFormalGroup.pow_sub_pow_mem_pow_succ_ideal`, `MvFormalGroup.expand_map_sub_pow_mem_ideal`,
  `MvFormalGroup.pow_mul_sigma_coeff_feqSolution_mem`,
  `MvFormalGroup.substComp_sigma_feqSolution_sub_mem`: binomial congruence lifting, iterated
  Frobenius congruence, multi-index denominator bound `π ^ v_q(e) * σ^i(coeff_e(L_g)) ∈ R`, and
  forward congruence preservation modulo `I^n`.
-/

public section

open MvPowerSeries

namespace MvFormalGroup

/-! ### Functional equation operator, predicate, and recursive solution -/

section Defs

variable {K : Type*} [CommRing K] {ν τ : Type*}

/-- The degree-truncated functional equation operator
`h ↦ ∑_{k ≥ 1} s_k * (σ ^ k h)(X ^ (q ^ k))`, truncated in multi-index `d` to `1 ≤ k ≤ |d|`. -/
noncomputable def feqOp [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    (h : ν → MvPowerSeries τ K) : ν → MvPowerSeries τ K :=
  fun i d ↦ ∑ k ∈ Finset.Icc 1 d.degree, ∑ j : ν, s k i j *
    coeff d (expand (q ^ k) (pow_ne_zero k (NeZero.ne q)) (MvPowerSeries.map (σ ^ k) (h j)))

/-- Definitional formula for `MvFormalGroup.feqOp`. -/
theorem feqOp_def [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    (h : ν → MvPowerSeries τ K) :
    feqOp q σ s h = fun i d ↦ ∑ k ∈ Finset.Icc 1 d.degree, ∑ j : ν, s k i j *
      coeff d (expand (q ^ k) (pow_ne_zero k (NeZero.ne q)) (MvPowerSeries.map (σ ^ k) (h j))) :=
  by rfl

/-- Coefficientwise formula for `MvFormalGroup.feqOp`. -/
@[simp, grind =] theorem coeff_feqOp [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (h : ν → MvPowerSeries τ K) (i : ν) (d : τ →₀ ℕ) :
    coeff d (feqOp q σ s h i) = ∑ k ∈ Finset.Icc 1 d.degree, ∑ j : ν, s k i j *
      coeff d (expand (q ^ k) (pow_ne_zero k (NeZero.ne q)) (MvPowerSeries.map (σ ^ k) (h j))) :=
  by rfl

/-- Constant coefficient of `feqOp q σ s h i` vanishes. -/
@[simp] theorem constantCoeff_feqOp [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (h : ν → MvPowerSeries τ K) (i : ν) :
    constantCoeff (feqOp q σ s h i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_feqOp]
  simp

/-- Degree-`1` coefficient of `feqOp q σ s h i` vanishes when `2 ≤ q`. -/
theorem coeff_single_feqOp [Fintype ν] (q : ℕ) [NeZero q] (hq : 2 ≤ q) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (h : ν → MvPowerSeries τ K) (i : ν) (t : τ) :
    coeff (Finsupp.single t 1) (feqOp q σ s h i) = 0 := by
  classical
  rw [coeff_feqOp, Finsupp.degree_single]
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hk1 : k = 1 := by rw [Finset.mem_Icc] at hk; omega
  subst hk1
  have hnd : ¬ q ^ 1 ∣ (Finsupp.single t 1) t := by
    rw [pow_one, Finsupp.single_eq_same]
    exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hq
  rw [coeff_expand_of_not_dvd _ _ _ hnd, mul_zero]

/-- `feqOp q σ s` is additive in `h`. -/
@[simp] theorem feqOp_add [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    (h₁ h₂ : ν → MvPowerSeries τ K) :
    feqOp q σ s (h₁ + h₂) = feqOp q σ s h₁ + feqOp q σ s h₂ := by
  funext i; ext d; simp [coeff_feqOp, mul_add, Finset.sum_add_distrib]

/-- `feqOp q σ s 0 = 0`. -/
@[simp] theorem feqOp_zero [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K) (s : ℕ → Matrix ν ν K) :
    feqOp q σ s (0 : ν → MvPowerSeries τ K) = 0 := by
  funext i; ext d; simp [coeff_feqOp]

/-- `feqOp q σ s` commutes with negation. -/
@[simp] theorem feqOp_neg [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    (h : ν → MvPowerSeries τ K) : feqOp q σ s (-h) = -feqOp q σ s h := by
  funext i; ext d; simp [coeff_feqOp]

/-- `feqOp q σ s` commutes with subtraction. -/
@[simp] theorem feqOp_sub [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    (h₁ h₂ : ν → MvPowerSeries τ K) :
    feqOp q σ s (h₁ - h₂) = feqOp q σ s h₁ - feqOp q σ s h₂ := by
  rw [sub_eq_add_neg, feqOp_add, feqOp_neg, ← sub_eq_add_neg]

/-- A tuple `h : ν → MvPowerSeries τ K` **satisfies the functional equation** relative to
`(q, σ, s, R)` if `h - feqOp q σ s h` has all coefficients in `R`. -/
def SatisfiesFeq [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    (R : Subring K) (h : ν → MvPowerSeries τ K) : Prop :=
  ∀ i d, coeff d (h i - feqOp q σ s h i) ∈ R

/-- Definitional expansion of `MvFormalGroup.SatisfiesFeq`. -/
theorem satisfiesFeq_def [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    (R : Subring K) (h : ν → MvPowerSeries τ K) :
    SatisfiesFeq q σ s R h = ∀ i d, coeff d (h i - feqOp q σ s h i) ∈ R := by
  rfl

/-- Characterization of `MvFormalGroup.SatisfiesFeq`. -/
@[grind =] theorem satisfiesFeq_iff [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (R : Subring K) (h : ν → MvPowerSeries τ K) :
    SatisfiesFeq q σ s R h ↔ ∀ i d, coeff d (h i - feqOp q σ s h i) ∈ R :=
  Iff.rfl

/-- `0` satisfies the functional equation. -/
@[simp] theorem satisfiesFeq_zero [Fintype ν] (q : ℕ) [NeZero q] (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (R : Subring K) :
    SatisfiesFeq q σ s R (0 : ν → MvPowerSeries τ K) := by
  intro i d; simp

/-- Solutions of the functional equation are closed under addition. -/
theorem SatisfiesFeq.add [Fintype ν] {q : ℕ} [NeZero q] {σ : K →+* K} {s : ℕ → Matrix ν ν K}
    {R : Subring K} {h₁ h₂ : ν → MvPowerSeries τ K} (hh₁ : SatisfiesFeq q σ s R h₁)
    (hh₂ : SatisfiesFeq q σ s R h₂) : SatisfiesFeq q σ s R (h₁ + h₂) := by
  intro i d
  have hsum := add_mem (hh₁ i d) (hh₂ i d)
  convert hsum using 1
  simp only [Pi.add_apply, feqOp_add, map_sub, map_add]; ring

/-- Solutions of the functional equation are closed under negation. -/
theorem SatisfiesFeq.neg [Fintype ν] {q : ℕ} [NeZero q] {σ : K →+* K} {s : ℕ → Matrix ν ν K}
    {R : Subring K} {h : ν → MvPowerSeries τ K} (hh : SatisfiesFeq q σ s R h) :
    SatisfiesFeq q σ s R (-h) := by
  intro i d
  have hneg := neg_mem (hh i d)
  convert hneg using 1
  simp only [Pi.neg_apply, feqOp_neg, map_sub, map_neg]; ring

/-- Solutions of the functional equation are closed under subtraction. -/
theorem SatisfiesFeq.sub [Fintype ν] {q : ℕ} [NeZero q] {σ : K →+* K} {s : ℕ → Matrix ν ν K}
    {R : Subring K} {h₁ h₂ : ν → MvPowerSeries τ K} (hh₁ : SatisfiesFeq q σ s R h₁)
    (hh₂ : SatisfiesFeq q σ s R h₂) : SatisfiesFeq q σ s R (h₁ - h₂) := by
  simpa only [sub_eq_add_neg] using hh₁.add hh₂.neg

end Defs

/-! ### Multi-index divisibility and recursive solution `L_g` -/

section FeqSolution

variable {K : Type*} [CommRing K] {ν τ : Type*}

/-- Componentwise division of a multi-index `d : τ →₀ ℕ` by `m : ℕ`. -/
noncomputable def multiIndexDiv (d : τ →₀ ℕ) (m : ℕ) : τ →₀ ℕ :=
  d.mapRange (· / m) (Nat.zero_div m)

/-- Value of `multiIndexDiv d m` at a coordinate `t`. -/
@[simp, grind =] theorem multiIndexDiv_apply (d : τ →₀ ℕ) (m : ℕ) (t : τ) :
    multiIndexDiv d m t = d t / m := by
  simp [multiIndexDiv]

/-- If `m ∣ d t` for all `t`, then `m • multiIndexDiv d m = d`. -/
theorem nsmul_multiIndexDiv_eq {d : τ →₀ ℕ} {m : ℕ} (hd : ∀ t, m ∣ d t) :
    m • multiIndexDiv d m = d := by
  ext t; simp [Nat.mul_div_cancel' (hd t)]

/-- If `m ≥ 2` divides every coordinate of a nonzero multi-index `d`, then
`(multiIndexDiv d m).degree < d.degree`. -/
theorem degree_multiIndexDiv_lt {d : τ →₀ ℕ} (hd0 : d ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    (hd : ∀ t, m ∣ d t) : (multiIndexDiv d m).degree < d.degree := by
  have hmul : m • multiIndexDiv d m = d := nsmul_multiIndexDiv_eq hd
  have hdeg : d.degree = m * (multiIndexDiv d m).degree := by
    calc d.degree = (m • multiIndexDiv d m).degree := by rw [hmul]
      _ = m * (multiIndexDiv d m).degree := by rw [map_nsmul, smul_eq_mul]
  have hd_pos : 0 < d.degree := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff d).not.mpr hd0)
  have hdiv_pos : 0 < (multiIndexDiv d m).degree := by
    rcases Nat.eq_zero_or_pos (multiIndexDiv d m).degree with hz | hp
    · simp [hz] at hdeg; omega
    · exact hp
  nlinarith

/-- Recursive helper computing the coefficient of `L_g` by strong recursion on total degree. -/
noncomputable def feqSolutionCoeff [Fintype ν] (q : ℕ) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (g : ν → MvPowerSeries τ K) : ℕ → (τ →₀ ℕ) → ν → K
  | n, d, i => by
      classical
      exact match n with
      | 0 => coeff d (g i)
      | n + 1 =>
          coeff d (g i) + ∑ k ∈ Finset.Icc 1 d.degree, ∑ j : ν,
            if ∀ t, q ^ k ∣ d t then
              if (multiIndexDiv d (q ^ k)).degree < n + 1 then
                s k i j * (σ ^ k) (feqSolutionCoeff q σ s g (multiIndexDiv d (q ^ k)).degree
                  (multiIndexDiv d (q ^ k)) j)
              else 0
            else 0
  termination_by n => n

private theorem feqSolutionCoeff_eq_coeff_of_degree_le [Fintype ν] (q : ℕ) (hq : 2 ≤ q)
    (σ : K →+* K) (s : ℕ → Matrix ν ν K) (g : ν → MvPowerSeries τ K) (d : τ →₀ ℕ) (i : ν) :
    feqSolutionCoeff q σ s g d.degree d i = coeff d (g i) +
      ∑ k ∈ Finset.Icc 1 d.degree, ∑ j : ν,
        let _ := Classical.propDecidable
        if ∀ t, q ^ k ∣ d t then
          s k i j * (σ ^ k) (feqSolutionCoeff q σ s g (multiIndexDiv d (q ^ k)).degree
            (multiIndexDiv d (q ^ k)) j)
        else 0 := by
  classical
  rcases Nat.eq_zero_or_pos d.degree with hd0 | hdpos
  · have hd' : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hd0
    subst hd'; simp [feqSolutionCoeff]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
    have hqpow : ∀ k ∈ Finset.Icc 1 d.degree, 2 ≤ q ^ k := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      calc 2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk1
    have hd_ne : d ≠ 0 := by intro h0; subst h0; simp at hdpos
    conv_lhs => rw [hm, feqSolutionCoeff]
    rw [hm]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hk' : k ∈ Finset.Icc 1 d.degree := by rwa [hm]
    split_ifs with hdvd hlt
    · rfl
    · exfalso; exact hlt ((degree_multiIndexDiv_lt hd_ne (hqpow k hk') hdvd).trans_eq hm)
    · rfl

/-- The unique recursive formal power series solution `L_g` to the functional equation
`L_g = g + feqOp q σ s L_g`, constructed by strong recursion on total degree `d.degree`. -/
noncomputable def feqSolution [Fintype ν] (q : ℕ) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (g : ν → MvPowerSeries τ K) : ν → MvPowerSeries τ K :=
  fun i d ↦ feqSolutionCoeff q σ s g d.degree d i

/-- Definitional formula for `MvFormalGroup.feqSolution`. -/
theorem feqSolution_def [Fintype ν] (q : ℕ) (σ : K →+* K) (s : ℕ → Matrix ν ν K)
    (g : ν → MvPowerSeries τ K) :
    feqSolution q σ s g = fun i d ↦ feqSolutionCoeff q σ s g d.degree d i := by rfl

/-- Coefficientwise recurrence for `MvFormalGroup.feqSolution`. -/
theorem coeff_feqSolution_rec [Fintype ν] (q : ℕ) (hq : 2 ≤ q) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (g : ν → MvPowerSeries τ K) (i : ν) (d : τ →₀ ℕ) :
    coeff d (feqSolution q σ s g i) = coeff d (g i) + ∑ k ∈ Finset.Icc 1 d.degree, ∑ j : ν,
      let _ := Classical.propDecidable
      if ∀ t, q ^ k ∣ d t then
        s k i j * (σ ^ k) (coeff (multiIndexDiv d (q ^ k)) (feqSolution q σ s g j))
      else 0 :=
  feqSolutionCoeff_eq_coeff_of_degree_le q hq σ s g d i

/-- Constant coefficient of `feqSolution q σ s g i` equals `constantCoeff (g i)`. -/
@[simp] theorem constantCoeff_feqSolution [Fintype ν] (q : ℕ) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (g : ν → MvPowerSeries τ K) (i : ν) :
    constantCoeff (feqSolution q σ s g i) = constantCoeff (g i) := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change feqSolutionCoeff q σ s g (0 : τ →₀ ℕ).degree 0 i = _
  rw [show (0 : τ →₀ ℕ).degree = 0 from map_zero _, feqSolutionCoeff,
    coeff_zero_eq_constantCoeff_apply]

/-- If `g` is constant-free, then `feqSolution q σ s g` is constant-free. -/
theorem coeff_feqSolution_zero [Fintype ν] (q : ℕ) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) {g : ν → MvPowerSeries τ K}
    (hg₀ : ∀ i, constantCoeff (g i) = 0) (i : ν) :
    constantCoeff (feqSolution q σ s g i) = 0 := by
  rw [constantCoeff_feqSolution, hg₀]

private lemma coeff_expand_map_eq_ite {k : ℕ} (hk : k ≠ 0) (φ : K →+* K)
    (h : MvPowerSeries τ K) (d : τ →₀ ℕ) :
    coeff d (expand k hk (MvPowerSeries.map φ h)) =
      let _ := Classical.propDecidable
      if ∀ t, k ∣ d t then φ (coeff (multiIndexDiv d k) h) else 0 := by
  classical
  split_ifs with hd
  · conv_lhs => rw [← nsmul_multiIndexDiv_eq hd]
    rw [coeff_expand_smul, coeff_map]
  · push Not at hd; obtain ⟨t, ht⟩ := hd; exact coeff_expand_of_not_dvd k hk _ ht

/-- `feqSolution q σ s g` solves `L_g - feqOp q σ s L_g = g` when `2 ≤ q`. -/
theorem feqSolution_sub_feqOp [Fintype ν] (q : ℕ) [NeZero q] (hq : 2 ≤ q) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (g : ν → MvPowerSeries τ K) (i : ν) :
    feqSolution q σ s g i - feqOp q σ s (feqSolution q σ s g) i = g i := by
  classical
  ext d
  rw [map_sub, coeff_feqOp, coeff_feqSolution_rec q hq]
  have hsum : ∑ k ∈ Finset.Icc 1 d.degree, ∑ j : ν,
      s k i j * coeff d (expand (q ^ k) (pow_ne_zero k (NeZero.ne q))
        (MvPowerSeries.map (σ ^ k) (feqSolution q σ s g j))) =
      ∑ k ∈ Finset.Icc 1 d.degree, ∑ j : ν,
        if ∀ t, q ^ k ∣ d t then
          s k i j * (σ ^ k) (coeff (multiIndexDiv d (q ^ k)) (feqSolution q σ s g j))
        else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_expand_map_eq_ite (pow_ne_zero k (NeZero.ne q))]
    split_ifs <;> simp
  rw [hsum, add_sub_cancel_right]

/-- Uniqueness of the solution to `h - feqOp q σ s h = g` for `2 ≤ q`. -/
theorem eq_feqSolution_of_sub_feqOp [Fintype ν] (q : ℕ) [NeZero q] (hq : 2 ≤ q) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) {g h : ν → MvPowerSeries τ K}
    (hsol : ∀ i, h i - feqOp q σ s h i = g i) : h = feqSolution q σ s g := by
  classical
  funext i; ext d
  induction hn : d.degree using Nat.strong_induction_on generalizing d i with
  | _ n ih =>
    have hL : coeff d (feqSolution q σ s g i) =
        coeff d (g i) + coeff d (feqOp q σ s (feqSolution q σ s g) i) := by
      have hsub := congrArg (coeff d) (feqSolution_sub_feqOp q hq σ s g i)
      rwa [map_sub, sub_eq_iff_eq_add] at hsub
    have hH : coeff d (h i) = coeff d (g i) + coeff d (feqOp q σ s h i) := by
      have hsub := congrArg (coeff d) (hsol i)
      rwa [map_sub, sub_eq_iff_eq_add] at hsub
    rw [hH, hL]; congr 1
    rw [coeff_feqOp, coeff_feqOp]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_expand_map_eq_ite (pow_ne_zero k (NeZero.ne q)),
      coeff_expand_map_eq_ite (pow_ne_zero k (NeZero.ne q))]
    split_ifs with hdvd
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hqpow : 2 ≤ q ^ k := calc
        2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk1
      have hd0 : d ≠ 0 := by intro hdz; subst hdz; simp at hk
      have hlt : (multiIndexDiv d (q ^ k)).degree < n := by
        rw [← hn]; exact degree_multiIndexDiv_lt hd0 hqpow hdvd
      rw [ih _ hlt j _ rfl]
    · rfl

/-- `feqSolution` is additive in `g` when `2 ≤ q`. -/
theorem feqSolution_add [Fintype ν] (q : ℕ) [NeZero q] (hq : 2 ≤ q) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (g₁ g₂ : ν → MvPowerSeries τ K) :
    feqSolution q σ s (g₁ + g₂) = feqSolution q σ s g₁ + feqSolution q σ s g₂ := by
  symm
  refine eq_feqSolution_of_sub_feqOp q hq σ s fun i ↦ ?_
  rw [Pi.add_apply, feqOp_add, Pi.add_apply, add_sub_add_comm,
    feqSolution_sub_feqOp q hq, feqSolution_sub_feqOp q hq]
  rfl

/-- `feqSolution` commutes with negation when `2 ≤ q`. -/
theorem feqSolution_neg [Fintype ν] (q : ℕ) [NeZero q] (hq : 2 ≤ q) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (g : ν → MvPowerSeries τ K) :
    feqSolution q σ s (-g) = -feqSolution q σ s g := by
  symm
  refine eq_feqSolution_of_sub_feqOp q hq σ s fun i ↦ ?_
  rw [Pi.neg_apply, feqOp_neg, Pi.neg_apply, neg_sub_neg, ← neg_sub,
    feqSolution_sub_feqOp q hq]
  rfl

/-- `feqSolution` commutes with subtraction when `2 ≤ q`. -/
theorem feqSolution_sub [Fintype ν] (q : ℕ) [NeZero q] (hq : 2 ≤ q) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (g₁ g₂ : ν → MvPowerSeries τ K) :
    feqSolution q σ s (g₁ - g₂) = feqSolution q σ s g₁ - feqSolution q σ s g₂ := by
  rw [sub_eq_add_neg, feqSolution_add q hq, feqSolution_neg q hq, ← sub_eq_add_neg]

/-- Origin Jacobian of `feqSolution q σ s g` agrees with `originJacobian g` when `2 ≤ q`. -/
theorem originJacobian_feqSolution [Fintype ν] (q : ℕ) [NeZero q] (hq : 2 ≤ q) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (g : ν → MvPowerSeries τ K) :
    originJacobian (feqSolution q σ s g) = originJacobian g := by
  ext i t
  rw [originJacobian_eq_coeff_single, originJacobian_eq_coeff_single]
  have hsub := congrArg (coeff (Finsupp.single t 1)) (feqSolution_sub_feqOp q hq σ s g i)
  rwa [map_sub, coeff_single_feqOp q hq, sub_zero] at hsub

/-- If `g` has coefficients in `R` and `2 ≤ q`, then `feqSolution q σ s g` satisfies the
functional equation relative to `R`. -/
theorem satisfiesFeq_feqSolution [Fintype ν] (q : ℕ) [NeZero q] (hq : 2 ≤ q) (σ : K →+* K)
    (s : ℕ → Matrix ν ν K) (R : Subring K) {g : ν → MvPowerSeries τ K}
    (hg : ∀ i d, coeff d (g i) ∈ R) : SatisfiesFeq q σ s R (feqSolution q σ s g) := by
  intro i d; rw [feqSolution_sub_feqOp q hq]; exact hg i d

end FeqSolution

/-! ### DVR automatic hypotheses, binomial lifting, and multi-index denominators -/

section CongruenceAndDenominators

variable {K : Type*} [CommRing K]

/-- **DVR specialization**: let `R` be a discrete valuation ring of characteristic `0` whose
residue field has characteristic `p`, let `I < ⊤` be a proper ideal of `R`, and let
`σ : R →+* R` lift the `q`-th power map modulo `I` (`q = p ^ r`, `1 ≤ r`). Then `(p : R) ∈ I`,
`I = Ideal.span {π}` for a nonzero non-unit `π : R`, and `σ π = u * π` for some `u : Rˣ`. -/
theorem exists_natCast_mem_and_sigma_mul_unit_of_dvr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] {p q : ℕ} (hp : p.Prime)
    (hres : CharP (IsLocalRing.ResidueField R) p) {I : Ideal R} (hI : I ≠ ⊤)
    (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r) (σ : R →+* R) (hσ : ∀ a : R, σ a - a ^ q ∈ I) :
    (p : R) ∈ I ∧ ∃ π : R, π ≠ 0 ∧ ¬ IsUnit π ∧ I = Ideal.span {π} ∧
      ∃ u : Rˣ, σ π = (u : R) * π := by
  obtain ⟨r, hr, rfl⟩ := hq
  have hp_mem_max : (p : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff _ p]
  have h1sub_unit : IsUnit (1 - (p : R) ^ (p ^ r - 1)) := by
    have hq_gt : 1 ≤ p ^ r - 1 := by
      have hp2 : 2 ≤ p := hp.two_le
      have hpow : p ≤ p ^ r := Nat.le_self_pow (by omega) p
      omega
    have hp_pow_max : (p : R) ^ (p ^ r - 1) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.pow_mem_of_mem (IsLocalRing.maximalIdeal R) hp_mem_max _ hq_gt
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by simpa using add_mem hmem hp_pow_max
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hp_mem_I : (p : R) ∈ I := by
    have hσp : (p : R) * (1 - (p : R) ^ (p ^ r - 1)) ∈ I := by
      have h := hσ (p : R)
      rw [map_natCast] at h
      have hpow : (p : R) ^ (p ^ r) = (p : R) * (p : R) ^ (p ^ r - 1) := by
        have hpos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_add, pow_one, mul_comm]
      rw [hpow, ← mul_one_sub] at h
      exact h
    rcases h1sub_unit with ⟨v, hv⟩
    have hmul := I.mul_mem_right (v⁻¹ : Rˣ).val hσp
    rwa [← hv, mul_assoc, Units.mul_inv, mul_one] at hmul
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot; rw [hbot, Ideal.mem_bot] at hp_mem_I
    exact hp.ne_zero (Nat.cast_eq_zero.mp hp_mem_I)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨k, hkI⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI_ne_bot hϖ
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exfalso; apply hI; rw [hkI, pow_zero, Ideal.span_singleton_one]
    · exact hkpos
  have hp_ne0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨e, u1, hpu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp_ne0 hϖ
  have he_pos : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · exfalso; rw [pow_zero, mul_one] at hpu; rw [hpu] at hp_mem_max
      exact IsLocalRing.notMem_maximalIdeal.mpr u1.isUnit hp_mem_max
    · exact hepos
  have hσϖ_ne0 : σ ϖ ≠ 0 := by
    intro h0; have := congrArg σ hpu
    rw [map_natCast, map_mul, map_pow, h0, zero_pow (by omega), mul_zero] at this
    exact hp_ne0 this
  have hσu1_unit : IsUnit (σ u1) := u1.isUnit.map σ
  have hv_σϖ : IsDiscreteValuationRing.addVal R (σ ϖ) = 1 := by
    have hval_p : IsDiscreteValuationRing.addVal R (p : R) = e := by
      rw [hpu, IsDiscreteValuationRing.addVal_def' u1 hϖ e]
    have hval_σp : IsDiscreteValuationRing.addVal R (σ (p : R)) =
        e • IsDiscreteValuationRing.addVal R (σ ϖ) := by
      have hsp := congrArg σ hpu; rw [map_natCast] at hsp
      rw [map_natCast, hsp, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hσu1_unit, zero_add,
        IsDiscreteValuationRing.addVal_pow]
    rw [map_natCast, hval_p] at hval_σp
    have hfin : IsDiscreteValuationRing.addVal R (σ ϖ) ≠ ⊤ :=
      IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hσϖ_ne0
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hm, nsmul_eq_mul] at hval_σp
    have hm_eq : e = e * m := by exact_mod_cast hval_σp
    have hm1 : m = 1 := by nlinarith
    rw [← hm, hm1, Nat.cast_one]
  refine ⟨hp_mem_I, ϖ ^ k, pow_ne_zero k hϖ.ne_zero, ?_, hkI, ?_⟩
  · rw [isUnit_pow_iff (by omega : k ≠ 0)]; exact hϖ.not_isUnit
  · have hassoc : Associated (σ (ϖ ^ k)) (ϖ ^ k) := by
      rw [← IsDiscreteValuationRing.addVal_eq_iff_associated, map_pow,
        IsDiscreteValuationRing.addVal_pow, hv_σϖ, hϖ.addVal_pow, nsmul_eq_mul, mul_one]
    obtain ⟨u, hu⟩ := hassoc.symm
    exact ⟨u, by rw [← hu, mul_comm]⟩

/-- **Binomial congruence lifting** (Lemma part (i)): in any commutative `R`-algebra `S`, if
`∃ c ∈ R, (p : K) = c * π`, `q = p ^ r` (`1 ≤ r`), and `a - b ∈ (π ^ n) S` (`n ≥ 1`), then
`a ^ q - b ^ q ∈ (π ^ (n + 1)) S`. -/
theorem pow_sub_pow_mem_pow_succ_ideal {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) {S : Type*} [CommRing S] [Algebra R S]
    {a b : S} {n : ℕ} (hn : 1 ≤ n)
    (hab : (algebraMap R S ⟨π, hπ⟩) ^ n ∣ a - b) :
    (algebraMap R S ⟨π, hπ⟩) ^ (n + 1) ∣ a ^ q - b ^ q := by
  obtain ⟨r, hr, rfl⟩ := hq
  obtain ⟨c, hcR, hc_eq⟩ := hpI
  have hpi_dvd_p : (algebraMap R S ⟨π, hπ⟩) ∣ (p : S) := by
    refine ⟨algebraMap R S ⟨c, hcR⟩, ?_⟩
    rw [← map_mul]
    have hsub : (⟨π, hπ⟩ : R) * ⟨c, hcR⟩ = (p : R) := Subtype.ext (by simp [mul_comm, hc_eq])
    simp [hsub]
  have step : ∀ {x y : S} {m : ℕ}, 1 ≤ m →
      (algebraMap R S ⟨π, hπ⟩) ^ m ∣ x - y →
      (algebraMap R S ⟨π, hπ⟩) ^ (m + 1) ∣ x ^ p - y ^ p := by
    intro x y m hm ⟨w, hw⟩
    set πS := algebraMap R S ⟨π, hπ⟩
    have hx : x = y + πS ^ m * w := by rw [← hw]; ring
    have hbin : x ^ p - y ^ p =
        ∑ k ∈ Finset.Ico 1 p, (p.choose k : S) * y ^ (p - k) * (πS ^ m * w) ^ k +
          (πS ^ m * w) ^ p := by
      rw [hx, add_pow]
      have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0_not : (0 : ℕ) ∉ insert p (Finset.Ico 1 p) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]; have := hp.one_lt; omega
      have hp_not : p ∉ Finset.Ico 1 p := by simp
      rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hp_not]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.sub_self, Nat.choose_self]
      have hcomm : (∑ k ∈ Finset.Ico 1 p, y ^ k * (πS ^ m * w) ^ (p - k) * (p.choose k : S)) =
          ∑ k ∈ Finset.Ico 1 p, (p.choose k : S) * y ^ (p - k) * (πS ^ m * w) ^ k := by
        have hperm : Finset.Ico 1 p = (Finset.Ico 1 p).image (fun k ↦ p - k) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_image]
          refine ⟨fun ⟨hk1, hkp⟩ ↦ ⟨p - k, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
          rintro ⟨j, ⟨hj1, hjp⟩, rfl⟩; exact ⟨by omega, by omega⟩
        nth_rw 1 [hperm, Finset.sum_image (fun x hx y hy hxy ↦ by
          rw [Finset.mem_coe, Finset.mem_Ico] at hx hy; omega)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk; rw [Nat.sub_sub_self hk.2.le, Nat.choose_symm hk.2.le]; ring
      rw [hcomm]; ring
    rw [hbin]
    refine dvd_add (Finset.dvd_sum fun k hk ↦ ?_) ?_
    · rw [Finset.mem_Ico] at hk
      obtain ⟨t, ht⟩ := Nat.Prime.dvd_choose_self hp (by omega) hk.2
      have hpi_ch : πS ∣ (p.choose k : S) := by
        rw [ht, Nat.cast_mul]; exact dvd_mul_of_dvd_left hpi_dvd_p _
      have hpi_pow : πS ^ m ∣ (πS ^ m * w) ^ k := by
        rw [mul_pow]; refine dvd_mul_of_dvd_left ?_ _
        rw [← pow_mul]; exact pow_dvd_pow πS (Nat.le_mul_of_pos_right m hk.1)
      have hm_dvd : πS * πS ^ m ∣ (p.choose k : S) * y ^ (p - k) * (πS ^ m * w) ^ k := by
        rw [mul_assoc]; exact mul_dvd_mul hpi_ch (dvd_mul_of_dvd_right hpi_pow _)
      rwa [pow_succ']
    · rw [mul_pow, ← pow_mul]
      refine dvd_mul_of_dvd_left (pow_dvd_pow πS ?_) _; nlinarith [hp.two_le]
  have hdvd_pow : ∀ d : ℕ, 1 ≤ d →
      (algebraMap R S ⟨π, hπ⟩) ^ (n + 1) ∣ a ^ (p ^ d) - b ^ (p ^ d) := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr (Nat.zero_lt_succ d)) with h1 | hd1
      · have hd0 : d = 0 := by omega
        subst hd0; simpa using step hn hab
      · have ih' := ih (by omega)
        have hstep := step (by omega) ih'
        have hdvd : (algebraMap R S ⟨π, hπ⟩) ^ (n + 1) ∣
            (algebraMap R S ⟨π, hπ⟩) ^ (n + 2) := pow_dvd_pow _ (by omega)
        simpa [← pow_mul, ← pow_succ] using hdvd.trans hstep
  exact hdvd_pow r hr

private lemma add_pow_prime_eq_of_natCast_zero {A : Type*} [CommRing A]
    {p : ℕ} (hp : p.Prime) (hp0 : (p : A) = 0) (a b : A) :
    (a + b) ^ p = a ^ p + b ^ p := by
  have hsum : ∑ k ∈ Finset.Ico 1 p, a ^ k * b ^ (p - k) * (p.choose k : A) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      obtain ⟨t, ht⟩ := Nat.Prime.dvd_choose_self hp (by omega) hk.2
      rw [ht, Nat.cast_mul, hp0, zero_mul, mul_zero]
  rw [add_pow]
  have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ insert p (Finset.Ico 1 p) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; have := hp.one_lt; omega
  have hp_not : p ∉ Finset.Ico 1 p := by simp
  rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hp_not]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.choose_self]
  rw [hsum, add_zero, add_comm]

private def frobEndOfNatCastZero {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    (hp0 : (p : A) = 0) : A →+* A where
  toFun a := a ^ p
  map_one' := one_pow p
  map_mul' a b := mul_pow a b p
  map_zero' := zero_pow hp.ne_zero
  map_add' := add_pow_prime_eq_of_natCast_zero hp hp0

private lemma expand_p_map_pow_of_natCast_eq_zero {τ : Type*} {A : Type*} [CommRing A]
    {p : ℕ} (hp : p.Prime) (hp0 : (p : A) = 0) (f : MvPowerSeries τ A) :
    expand p hp.ne_zero (MvPowerSeries.map (frobEndOfNatCastZero hp hp0) f) = f ^ p := by
  classical
  set frob := frobEndOfNatCastZero hp hp0
  ext D
  let f0 : MvPolynomial τ A := trunc' A D f
  have hf0_pow : coeff D (f ^ p) = coeff D ((f0 : MvPowerSeries τ A) ^ p) := by
    have hcoeff_pow_gen : ∀ m : ℕ, ∀ e : τ →₀ ℕ, e ≤ D →
        coeff e (f ^ m) = coeff e ((f0 : MvPowerSeries τ A) ^ m) := by
      intro m
      induction m with
      | zero => intro e _; simp
      | succ m ih =>
        intro e he
        rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        have huD : uv.1 ≤ D := (le_iff_exists_add.mpr ⟨uv.2, huv.symm⟩).trans he
        have hvD : uv.2 ≤ D := (le_iff_exists_add'.mpr ⟨uv.1, huv.symm⟩).trans he
        rw [ih uv.1 huD, MvPolynomial.coeff_coe, coeff_trunc', ite_eq_left hvD]
    exact hcoeff_pow_gen p D le_rfl
  have hf0_exp : coeff D (expand p hp.ne_zero (MvPowerSeries.map frob f)) =
      coeff D (expand p hp.ne_zero (MvPowerSeries.map frob (f0 : MvPowerSeries τ A))) := by
    by_cases hpD : ∀ t, p ∣ D t
    · conv_lhs => rw [← nsmul_multiIndexDiv_eq hpD]
      conv_rhs => rw [← nsmul_multiIndexDiv_eq hpD]
      rw [coeff_expand_smul, coeff_expand_smul, coeff_map, coeff_map,
        MvPolynomial.coeff_coe, coeff_trunc',
        ite_eq_left (show multiIndexDiv D p ≤ D from fun t ↦ Nat.div_le_self _ _)]
    · push Not at hpD; obtain ⟨t, ht⟩ := hpD
      rw [coeff_expand_of_not_dvd p hp.ne_zero _ ht, coeff_expand_of_not_dvd p hp.ne_zero _ ht]
  rw [hf0_pow, hf0_exp]; congr 1
  have hm_map : MvPowerSeries.map frob (f0 : MvPowerSeries τ A) =
      (MvPolynomial.map frob f0 : MvPowerSeries τ A) := by
    ext e; simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  rw [hm_map, expand_eq_expand, ← MvPolynomial.coe_pow]; congr 1
  have hp_poly : (p : MvPolynomial τ A) = 0 := by
    rw [← map_natCast MvPolynomial.C, hp0, map_zero]
  induction f0 using MvPolynomial.induction_on with
  | C a => simp [frob, frobEndOfNatCastZero]
  | add P Q ihP ihQ =>
    rw [map_add, map_add, ihP, ihQ, add_pow_prime_eq_of_natCast_zero hp hp_poly]
  | mul_X P t ihP =>
    rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.expand_X, ihP, mul_pow]

private lemma expand_map_sub_pow_ring {τ : Type*} {R : Type*} [CommRing R]
    {π : R} {p q : ℕ} (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : π ∣ (p : R)) (σ : R →+* R) (hσ : ∀ a : R, π ∣ σ a - a ^ q)
    (f : MvPowerSeries τ R) :
    C π ∣ expand q (by rcases hq with ⟨r, _, rfl⟩; exact pow_ne_zero r hp.ne_zero)
      (MvPowerSeries.map σ f) - f ^ q := by
  obtain ⟨r, hr, rfl⟩ := hq
  set J : Ideal R := Ideal.span {π}
  have hpJ : (p : R) ∈ J := Ideal.mem_span_singleton.mpr hpI
  rw [C_dvd_iff_dvd_coeff]; intro D
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub,
    map_pow, map_expand, map_map]
  refine (congrArg (coeff D) (sub_eq_zero.mpr ?_)).trans (map_zero _)
  set Q := R ⧸ J
  have hp0 : (p : Q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]; exact hpJ
  let frob := frobEndOfNatCastZero hp hp0
  have hfrob_r : ∀ k : ℕ, ∀ a : Q, (frob ^ k) a = a ^ p ^ k := by
    intro k a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, pow_succ, pow_mul]; rfl
  have hcomp : (Ideal.Quotient.mk J).comp σ = (frob ^ r).comp (Ideal.Quotient.mk J) := by
    ext a; simp only [RingHom.comp_apply, hfrob_r, ← map_pow]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hσ a
  rw [hcomp, ← map_map]
  set g : MvPowerSeries τ Q := MvPowerSeries.map (Ideal.Quotient.mk J) f
  have hg_pow : ∀ k : ℕ, 1 ≤ k →
      expand (p ^ k) (pow_ne_zero k hp.ne_zero) (MvPowerSeries.map (frob ^ k) g) = g ^ p ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr (Nat.zero_lt_succ k)) with h1 | hk1
      · have hk0 : k = 0 := by omega
        subst hk0; simpa [frob] using expand_p_map_pow_of_natCast_eq_zero hp hp0 g
      · have ih' := ih (by omega)
        have hk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
        have h1 : expand p hp.ne_zero (MvPowerSeries.map frob g) = g ^ p :=
          expand_p_map_pow_of_natCast_eq_zero hp hp0 g
        have hcomp_frob : frob ^ (k + 1) = (frob ^ k).comp frob := by
          ext a; rw [RingHom.comp_apply]
          change (frob ^ (k + 1)) a = (frob ^ k) (frob a)
          rw [hfrob_r (k + 1), hfrob_r k, show frob a = a ^ p from rfl, ← pow_mul, mul_comm p _,
            ← pow_succ]
        rw [hcomp_frob, ← map_map]
        have hexp_mul : expand (p ^ (k + 1)) (pow_ne_zero (k + 1) hp.ne_zero)
            (MvPowerSeries.map (frob ^ k) (MvPowerSeries.map frob g)) =
            expand (p ^ k) hk0 (MvPowerSeries.map (frob ^ k)
              (expand p hp.ne_zero (MvPowerSeries.map frob g))) := by
          have hexp_c : expand (p ^ (k + 1)) (pow_ne_zero (k + 1) hp.ne_zero)
              (MvPowerSeries.map (frob ^ k) (MvPowerSeries.map frob g)) =
              expand (p ^ k) hk0 (expand p hp.ne_zero
                (MvPowerSeries.map (frob ^ k) (MvPowerSeries.map frob g))) := by
            rw [← AlgHom.comp_apply, ← expand_mul_eq_comp]; congr 1
          rw [hexp_c, map_expand]
        rw [hexp_mul, h1, map_pow (MvPowerSeries.map (frob ^ k)),
          map_pow (expand (p ^ k) hk0), ih', ← pow_mul, ← pow_succ]
  exact hg_pow r hr

/-- **Iterated Frobenius congruence** (Lemma part (ii)): if `h` has coefficients in `R`, then
`(σ ^ i h)(X ^ (q ^ i)) ≡ h ^ (q ^ i) (mod π R⟦τ⟧)` for every `i ≥ 1`. -/
theorem expand_map_sub_pow_mem_ideal {τ : Type*} {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσFrob : ∀ a ∈ R, ∃ b ∈ R, σ a - a ^ q = π * b)
    (h : MvPowerSeries τ K) (hh : ∀ d, coeff d h ∈ R) (i : ℕ) (hi : 1 ≤ i) :
    ∃ w : MvPowerSeries τ K, (∀ d, coeff d w ∈ R) ∧
      expand (q ^ i) (pow_ne_zero i (by rcases hq with ⟨r, _, rfl⟩; exact pow_ne_zero r hp.ne_zero))
        (MvPowerSeries.map (σ ^ i) h) - h ^ (q ^ i) = C π * w := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨r, _, rfl⟩; exact pow_ne_zero r hp.ne_zero
  set σR : R →+* R := σ.restrict R R fun _ hx ↦ hσR hx
  have hσR_sub : ∀ a : R, (⟨π, hπ⟩ : R) ∣ σR a - a ^ q := fun a ↦ by
    obtain ⟨b, hb, hbeq⟩ := hσFrob a a.2; exact ⟨⟨b, hb⟩, Subtype.ext (by simpa [σR] using hbeq)⟩
  have hpi_R_dvd_p : (⟨π, hπ⟩ : R) ∣ (p : R) := by
    obtain ⟨c, hcR, hc_eq⟩ := hpI; exact ⟨⟨c, hcR⟩, Subtype.ext (by simp [mul_comm, hc_eq])⟩
  have hind : ∀ j : ℕ, 1 ≤ j → ∀ f : MvPowerSeries τ R,
      C (⟨π, hπ⟩ : R) ∣ expand (q ^ j) (pow_ne_zero j hq0)
        (MvPowerSeries.map (σR ^ j) f) - f ^ (q ^ j) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      intro f
      rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr (Nat.zero_lt_succ j)) with h1 | hj1
      · have hj0 : j = 0 := by omega
        subst hj0; simpa using expand_map_sub_pow_ring hp hq hpi_R_dvd_p σR hσR_sub f
      · have ih' := ih (by omega) f
        have hstep1 := expand_map_sub_pow_ring hp hq hpi_R_dvd_p σR hσR_sub
          (MvPowerSeries.map (σR ^ j) f)
        have hstep1_exp : C (⟨π, hπ⟩ : R) ∣
            expand (q ^ (j + 1)) (pow_ne_zero (j + 1) hq0)
              (MvPowerSeries.map (σR ^ (j + 1)) f) -
              (expand (q ^ j) (pow_ne_zero j hq0) (MvPowerSeries.map (σR ^ j) f)) ^ q := by
          rcases hstep1 with ⟨u, hu⟩
          refine ⟨expand (q ^ j) (pow_ne_zero j hq0) u, ?_⟩
          have hu_exp := congrArg (expand (q ^ j) (pow_ne_zero j hq0)) hu
          rw [map_sub, map_mul, expand_C, ← AlgHom.comp_apply (expand (q ^ j) _) (expand q _),
            ← expand_mul_eq_comp] at hu_exp
          have hcomp : σR.comp (σR ^ j) = σR ^ (j + 1) := by rw [pow_succ', RingHom.mul_def]
          have hexp_eq : expand (q ^ j * q) (Nat.mul_ne_zero (pow_ne_zero j hq0) hq0)
              (MvPowerSeries.map σR (MvPowerSeries.map (σR ^ j) f)) =
              expand (q ^ (j + 1)) (pow_ne_zero (j + 1) hq0)
                (MvPowerSeries.map (σR ^ (j + 1)) f) := by
            rw [map_map, hcomp]; congr 1
          have hpow_exp : expand (q ^ j) (pow_ne_zero j hq0) ((MvPowerSeries.map (σR ^ j) f) ^ q) =
              (expand (q ^ j) (pow_ne_zero j hq0) (MvPowerSeries.map (σR ^ j) f)) ^ q :=
            map_pow _ _ _
          rw [hexp_eq, hpow_exp] at hu_exp; exact hu_exp
        have hstep2 : (algebraMap R (MvPowerSeries τ R) ⟨π, hπ⟩) ^ 2 ∣
            (expand (q ^ j) (pow_ne_zero j hq0) (MvPowerSeries.map (σR ^ j) f)) ^ q -
              (f ^ (q ^ j)) ^ q :=
          pow_sub_pow_mem_pow_succ_ideal hπ hp hq hpI (S := MvPowerSeries τ R) (n := 1) le_rfl
            (by simpa [MvPowerSeries.algebraMap_apply] using ih')
        have hstep2' : C (⟨π, hπ⟩ : R) ∣
            (expand (q ^ j) (pow_ne_zero j hq0) (MvPowerSeries.map (σR ^ j) f)) ^ q -
              f ^ (q ^ (j + 1)) := by
          rw [← pow_mul, ← pow_succ] at hstep2
          have hpi_al : algebraMap R (MvPowerSeries τ R) ⟨π, hπ⟩ = C (⟨π, hπ⟩ : R) := rfl
          rw [hpi_al, sq] at hstep2; exact (dvd_mul_right _ _).trans hstep2
        have hsum := dvd_add hstep1_exp hstep2'
        rwa [sub_add_sub_cancel] at hsum
  set hR : MvPowerSeries τ R := h.toSubring R hh
  obtain ⟨wR, hwR⟩ := hind i hi hR
  refine ⟨MvPowerSeries.map R.subtype wR, fun d ↦ by simp, ?_⟩
  have hcomp : R.subtype.comp (σR ^ i) = (σ ^ i).comp R.subtype := RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, RingHom.coe_pow]
    exact Function.Semiconj.iterate_right (fun b ↦ σ.coe_restrict_apply R R _ b) i a
  have hmap_eq := congrArg (MvPowerSeries.map R.subtype) hwR
  rw [map_sub, map_mul, map_C, map_expand, map_map, hcomp, ← map_map, map_toSubring,
    map_pow, map_toSubring] at hmap_eq
  exact hmap_eq

/-- The multi-index `q`-adic valuation `v_q(e) = max {k | ∀ t, q ^ k ∣ e t}` for `e ≠ 0`
(and `0` at `e = 0`). -/
noncomputable def multiIndexVal {τ : Type*} (q : ℕ) (e : τ →₀ ℕ) : ℕ := by
  classical
  exact if e = 0 ∨ q ≤ 1 then 0 else
    Finset.sup ((Finset.range (e.degree + 1)).filter fun k ↦ ∀ t, q ^ k ∣ e t) id

theorem multiIndexVal_zero {τ : Type*} (q : ℕ) :
    multiIndexVal q (0 : τ →₀ ℕ) = 0 := by
  simp [multiIndexVal]

/-- `q ^ (multiIndexVal q e)` divides every component of `e`. -/
theorem pow_multiIndexVal_dvd {τ : Type*} {q : ℕ} (hq : 2 ≤ q) (e : τ →₀ ℕ)
    (t : τ) : q ^ multiIndexVal q e ∣ e t := by
  classical
  by_cases he : e = 0
  · subst he; simp
  · have hq1 : ¬ q ≤ 1 := by omega
    rw [multiIndexVal, ite_eq_right (not_or.mpr ⟨he, hq1⟩)]
    set S := (Finset.range (e.degree + 1)).filter fun k ↦ ∀ u, q ^ k ∣ e u
    have h0S : 0 ∈ S := by simp [S]
    obtain ⟨kmax, hkmax, hsup⟩ := Finset.exists_mem_eq_sup S ⟨0, h0S⟩ id
    rw [hsup]
    exact (Finset.mem_filter.mp hkmax).2 t

/-- Characterization: if `2 ≤ q`, `e ≠ 0`, and `∀ t, q ^ k ∣ e t`, then `k ≤ multiIndexVal q e`. -/
theorem le_multiIndexVal_of_dvd {τ : Type*} {q k : ℕ} (hq : 2 ≤ q)
    {e : τ →₀ ℕ} (he : e ≠ 0) (hk : ∀ t, q ^ k ∣ e t) : k ≤ multiIndexVal q e := by
  classical
  have hlt : k < e.degree + 1 := by
    obtain ⟨t, ht⟩ := Finsupp.ne_iff.mp he
    have hpow : q ^ k ≤ e t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) (hk t)
    have hkl : k < q ^ k := Nat.lt_pow_self hq
    have hle : e t ≤ e.degree := Finsupp.le_degree t e
    omega
  have hq1 : ¬ q ≤ 1 := by omega
  rw [multiIndexVal, ite_eq_right (not_or.mpr ⟨he, hq1⟩)]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hk⟩)

/-- Dividing a nonzero multi-index `e` by `q ^ j` reduces `multiIndexVal q` by `j`. -/
theorem multiIndexVal_multiIndexDiv {τ : Type*} {q j : ℕ} (hq : 2 ≤ q)
    {e : τ →₀ ℕ} (he : e ≠ 0) (hdiv : ∀ t, q ^ j ∣ e t) :
    multiIndexVal q (multiIndexDiv e (q ^ j)) = multiIndexVal q e - j := by
  have hdiv_ne : multiIndexDiv e (q ^ j) ≠ 0 := by
    intro h0; have hmul := nsmul_multiIndexDiv_eq hdiv
    rw [h0, smul_zero] at hmul; exact he hmul.symm
  have hj_le : j ≤ multiIndexVal q e := le_multiIndexVal_of_dvd hq he hdiv
  apply le_antisymm
  · rw [Nat.le_sub_iff_add_le hj_le]
    refine le_multiIndexVal_of_dvd hq he fun t ↦ ?_
    rw [pow_add]
    have ht := pow_multiIndexVal_dvd hq (multiIndexDiv e (q ^ j)) t
    rw [multiIndexDiv_apply] at ht
    obtain ⟨c, hc⟩ := ht
    have hmul := Nat.mul_div_cancel' (hdiv t)
    rw [hc] at hmul; exact ⟨c, by rw [← hmul]; ring⟩
  · refine le_multiIndexVal_of_dvd hq hdiv_ne fun t ↦ ?_
    have hle := pow_multiIndexVal_dvd hq e t
    have hadd : q ^ j * q ^ (multiIndexVal q e - j) = q ^ multiIndexVal q e := by
      rw [← pow_add, Nat.add_sub_cancel' hj_le]
    rw [← hadd] at hle; exact (Nat.dvd_div_iff_mul_dvd (hdiv t)).mpr hle

private lemma pow_mul_sigma_pow_mem_of_unit {R : Subring K} {π : K}
    (σ : K →+* K) (hσR : Set.MapsTo σ R R) (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    (i k : ℕ) {x : K} (hx : π ^ k * x ∈ R) : π ^ k * (σ ^ i) x ∈ R := by
  obtain ⟨u, hu⟩ := hσπ
  have hσ_pow_π : ∀ j : ℕ, ∃ v : Rˣ, (σ ^ j) π = (v : K) * π := by
    intro j
    induction j with
    | zero => exact ⟨1, by simp⟩
    | succ j ih =>
      obtain ⟨v, hv⟩ := ih
      have hσv : σ (v : K) ∈ R := hσR v.val.2
      have hunit : IsUnit (⟨σ (v : K), hσv⟩ : R) := by
        refine ⟨⟨⟨σ (v : K), hσv⟩, ⟨σ (v⁻¹ : Rˣ), hσR (v⁻¹).val.2⟩, ?_, ?_⟩, rfl⟩
        · ext; change σ (v : K) * σ ((v⁻¹ : Rˣ) : K) = 1
          rw [← map_mul, show (v : K) * ((v⁻¹ : Rˣ) : K) = 1 from by
            exact_mod_cast Units.mul_inv v, map_one]
        · ext; change σ ((v⁻¹ : Rˣ) : K) * σ (v : K) = 1
          rw [← map_mul, show ((v⁻¹ : Rˣ) : K) * (v : K) = 1 from by
            exact_mod_cast Units.inv_mul v, map_one]
      obtain ⟨w, hw⟩ := hunit
      refine ⟨w * u, ?_⟩
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hv, map_mul, hu]
      have hw' : (w : K) = σ (v : K) := congrArg Subtype.val hw
      have hmul_eq : ((w * u : Rˣ) : K) = (w : K) * (u : K) := rfl
      rw [hmul_eq, hw']; ring
  obtain ⟨v, hv⟩ := hσ_pow_π i
  have hσiR : Set.MapsTo (σ ^ i) R R := by rw [RingHom.coe_pow]; exact hσR.iterate i
  have hmem : (σ ^ i) (π ^ k * x) ∈ R := hσiR hx
  rw [map_mul, map_pow, hv, mul_pow, mul_assoc] at hmem
  have hvinv : ((v⁻¹ : Rˣ) : K) ^ k ∈ R := pow_mem (v⁻¹).val.2 k
  have hmul := mul_mem hvinv hmem
  convert hmul using 1
  have hvv : ((v⁻¹ : Rˣ) : K) * (v : K) = 1 := by exact_mod_cast Units.inv_mul v
  calc π ^ k * (σ ^ i) x
      = (((v⁻¹ : Rˣ) : K) * (v : K)) ^ k * (π ^ k * (σ ^ i) x) := by rw [hvv, one_pow, one_mul]
    _ = ((v⁻¹ : Rˣ) : K) ^ k * ((v : K) ^ k * (π ^ k * (σ ^ i) x)) := by rw [mul_pow, mul_assoc]

/-- **Exact multi-index denominator bound** (Lemma part (iii)):
`π ^ multiIndexVal q e * (σ ^ i) (coeff e (feqSolution q σ s g j)) ∈ R` for every nonzero
multi-index `e` and every `i : ℕ`. -/
theorem pow_mul_sigma_coeff_feqSolution_mem {ν τ : Type*} [Fintype ν]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (σ : K →+* K) (hσR : Set.MapsTo σ R R) (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries τ K} (hg : ∀ i d, coeff d (g i) ∈ R)
    (j : ν) (e : τ →₀ ℕ) (i : ℕ) :
    π ^ multiIndexVal q e * (σ ^ i) (coeff e (feqSolution q σ s g j)) ∈ R := by
  have hq2 : 2 ≤ q := by
    obtain ⟨r, hr, rfl⟩ := hq
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  suffices hbase : ∀ (d : τ →₀ ℕ) (a : ν),
      π ^ multiIndexVal q d * coeff d (feqSolution q σ s g a) ∈ R by
    exact pow_mul_sigma_pow_mem_of_unit σ hσR hσπ i (multiIndexVal q e) (hbase e j)
  intro d
  induction hn : d.degree using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    intro a
    rw [coeff_feqSolution_rec q hq2, mul_add, Finset.mul_sum]
    refine add_mem (mul_mem (pow_mem hπ _) (hg a d)) (Subring.sum_mem _ fun k hk ↦ ?_)
    rw [Finset.mul_sum]
    refine Subring.sum_mem _ fun b _ ↦ ?_
    classical
    split_ifs with hdvd
    · have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hval_ge : k ≤ multiIndexVal q d := le_multiIndexVal_of_dvd hq2 hd0 hdvd
      have hqpow : 2 ≤ q ^ k := calc
        2 ≤ q := hq2
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk1
      have hlt : (multiIndexDiv d (q ^ k)).degree < n := by
        rw [← hn]; exact degree_multiIndexDiv_lt hd0 hqpow hdvd
      have ih_b := ih _ hlt (multiIndexDiv d (q ^ k)) rfl b
      rw [multiIndexVal_multiIndexDiv hq2 hd0 hdvd] at ih_b
      have hσ_b := pow_mul_sigma_pow_mem_of_unit σ hσR hσπ k _ ih_b
      have hpow_split : π ^ multiIndexVal q d =
          π * π ^ (k - 1) * π ^ (multiIndexVal q d - k) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow_split]
      have hrew : (π * π ^ (k - 1) * π ^ (multiIndexVal q d - k)) *
          (s k a b * (σ ^ k) (coeff (multiIndexDiv d (q ^ k)) (feqSolution q σ s g b))) =
          π ^ (k - 1) * ((π * s k a b) *
            (π ^ (multiIndexVal q d - k) *
              (σ ^ k) (coeff (multiIndexDiv d (q ^ k)) (feqSolution q σ s g b)))) := by ring
      rw [hrew]
      exact mul_mem (pow_mem hπ _) (mul_mem (hs k a b) hσ_b)
    · simp [zero_mem]

/-- **Forward congruence preservation** (Lemma part (iv)): for constant-free integral tuples
`γ, δ : ν → MvPowerSeries υ K`, if `coeff d (γ j - δ j) ∈ π ^ n * R` for all `j, d` (`n ≥ 1`),
then `coeff d (subst (γ) (map (σ ^ i) (L_g j)) - subst (δ) (map (σ ^ i) (L_g j))) ∈ π ^ n * R`
for all `i, j, d`. -/
theorem substComp_sigma_feqSolution_sub_mem {ν : Type*} [Fintype ν]
    {R : Subring K} {π : K} (hπ : π ∈ R)
    {p q : ℕ} (hp : p.Prime) (hq : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r)
    (hpI : ∃ c ∈ R, (p : K) = c * π) (σ : K →+* K) (hσR : Set.MapsTo σ R R)
    (hσπ : ∃ u : Rˣ, σ π = (u : K) * π)
    {s : ℕ → Matrix ν ν K} (hs : ∀ k i j, π * s k i j ∈ R)
    {g : ν → MvPowerSeries ν K} (hg : ∀ i d, coeff d (g i) ∈ R)
    {υ : Type*} {γ δ : ν → MvPowerSeries υ K}
    (hγ₀ : ∀ j, constantCoeff (γ j) = 0) (hδ₀ : ∀ j, constantCoeff (δ j) = 0)
    (hγR : ∀ j d, coeff d (γ j) ∈ R)
    {n : ℕ} (hn : 1 ≤ n)
    (hcong : ∀ j d, ∃ r0 ∈ R, coeff d (γ j - δ j) = π ^ n * r0)
    (i : ℕ) (j : ν) (D : υ →₀ ℕ) :
    ∃ w ∈ R, coeff D
      (substComp (fun a ↦ MvPowerSeries.map (σ ^ i) (feqSolution q σ s g a)) γ j -
       substComp (fun a ↦ MvPowerSeries.map (σ ^ i) (feqSolution q σ s g a)) δ j) =
        π ^ n * w := by
  have hq2 : 2 ≤ q := by
    obtain ⟨r, hr, rfl⟩ := hq
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have : NeZero q := ⟨by omega⟩
  have hδR : ∀ a d, coeff d (δ a) ∈ R := fun a d ↦ by
    obtain ⟨r0, hr0, heq⟩ := hcong a d
    have hsub : coeff d (γ a) - coeff d (δ a) ∈ R := by
      rw [← map_sub, heq]; exact mul_mem (pow_mem hπ n) hr0
    simpa using sub_mem (hγR a d) hsub
  let γR : ν → MvPowerSeries υ R := fun a ↦ (γ a).toSubring R (hγR a)
  let δR : ν → MvPowerSeries υ R := fun a ↦ (δ a).toSubring R (hδR a)
  have hγδ_R : ∀ a, (C (⟨π, hπ⟩ : R)) ^ n ∣ γR a - δR a := fun a ↦ by
    rw [← map_pow, C_dvd_iff_dvd_coeff]; intro d
    obtain ⟨r0, hr0, heq⟩ := hcong a d
    refine ⟨⟨r0, hr0⟩, Subtype.ext ?_⟩
    simpa [γR, δR] using heq
  have hγs : HasSubst γ := hasSubst_of_constantCoeff_zero hγ₀
  have hδs : HasSubst δ := hasSubst_of_constantCoeff_zero hδ₀
  let Lσ : ν → MvPowerSeries ν K := fun a ↦ MvPowerSeries.map (σ ^ i) (feqSolution q σ s g a)
  have hdiff_eq : coeff D (substComp Lσ γ j - substComp Lσ δ j) =
      ∑ e ∈ (Finsupp.finite_of_degree_le (σ := ν) D.degree).toFinset,
        coeff e (Lσ j) *
          coeff D ((e.prod fun a m ↦ γ a ^ m) - e.prod fun a m ↦ δ a ^ m) := by
    rw [substComp_apply, substComp_apply, map_sub, coeff_subst hγs, coeff_subst hδs]
    have hfinγ := coeff_subst_finite hγs (Lσ j) D
    have hfinδ := coeff_subst_finite hδs (Lσ j) D
    rw [← finsum_sub_distrib hfinγ hfinδ, finsum_eq_sum_of_support_subset _ (s :=
      (Finsupp.finite_of_degree_le (σ := ν) D.degree).toFinset)]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_; simp [smul_eq_mul, mul_sub]
    · intro e he
      simp only [Function.mem_support, ne_eq] at he
      simpa using show e.degree ≤ D.degree from by_contra fun hdeg ↦ by
        have hlt : D.degree < e.degree := Nat.lt_of_not_le hdeg
        apply he
        have hord_γ : (e.degree : ℕ∞) ≤ (e.prod fun a m ↦ γ a ^ m).order :=
          degree_le_order_prod_pow hγ₀ e
        have hord_δ : (e.degree : ℕ∞) ≤ (e.prod fun a m ↦ δ a ^ m).order :=
          degree_le_order_prod_pow hδ₀ e
        rw [coeff_of_lt_order ((Nat.cast_lt.mpr hlt).trans_le hord_γ),
          coeff_of_lt_order ((Nat.cast_lt.mpr hlt).trans_le hord_δ), smul_zero, sub_zero]
  change ∃ w ∈ R, coeff D (substComp Lσ γ j - substComp Lσ δ j) = π ^ n * w
  rw [hdiff_eq]
  have hterm : ∀ e : ν →₀ ℕ, ∃ w ∈ R,
      coeff e (Lσ j) * coeff D ((e.prod fun a m ↦ γ a ^ m) - e.prod fun a m ↦ δ a ^ m) =
        π ^ n * w := by
    intro e
    by_cases he0 : e = 0
    · subst he0; simp only [Finsupp.prod_zero_index, sub_self, map_zero, mul_zero]
      exact ⟨0, zero_mem R, by simp⟩
    set k := multiIndexVal q e
    set e' := multiIndexDiv e (q ^ k)
    have hdiv_e : ∀ a, q ^ k ∣ e a := pow_multiIndexVal_dvd hq2 e
    have hprod_eq : ∀ f : ν → MvPowerSeries υ K,
        (e.prod fun a m ↦ f a ^ m) = (e'.prod fun a m ↦ f a ^ m) ^ q ^ k := fun f ↦ by
      have he_eq : q ^ k • e' = e := nsmul_multiIndexDiv_eq hdiv_e
      conv_lhs => rw [← he_eq]
      have hqkn0 : q ^ k ≠ 0 := pow_ne_zero k (by omega)
      have hsupp : (q ^ k • e').support = e'.support := Finsupp.support_smul_eq hqkn0
      rw [Finsupp.prod, Finsupp.prod, hsupp, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp [mul_comm (q ^ k), pow_mul]
    have hprod_R : (C (⟨π, hπ⟩ : R)) ^ n ∣
        (e'.prod fun a m ↦ γR a ^ m) - (e'.prod fun a m ↦ δR a ^ m) := by
      have hcong_quot : ∀ a : ν,
          MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {((⟨π, hπ⟩ : R) ^ n)})) (γR a) =
          MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {((⟨π, hπ⟩ : R) ^ n)})) (δR a) :=
        fun a ↦ by
          ext d; rw [coeff_map, coeff_map, Ideal.Quotient.eq, Ideal.mem_span_singleton]
          have hdvd := hγδ_R a; rw [← map_pow, C_dvd_iff_dvd_coeff] at hdvd; simpa using hdvd d
      rw [← map_pow, C_dvd_iff_dvd_coeff]; intro d
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub,
        map_finsuppProd, map_finsuppProd]
      simp only [map_pow, hcong_quot, sub_self, map_zero]
    have hpow_lift : ∀ m : ℕ,
        (C (⟨π, hπ⟩ : R)) ^ (n + m) ∣
          (e'.prod fun a m ↦ γR a ^ m) ^ (q ^ m) -
            (e'.prod fun a m ↦ δR a ^ m) ^ (q ^ m) := by
      intro m
      induction m with
      | zero => simpa using hprod_R
      | succ m ih =>
        rw [pow_succ, pow_mul, pow_mul, show n + (m + 1) = (n + m) + 1 by omega]
        exact pow_sub_pow_mem_pow_succ_ideal hπ hp hq hpI
          (S := MvPowerSeries υ R) (n := n + m) (by omega)
          (by simpa [MvPowerSeries.algebraMap_apply, map_pow] using ih)
    obtain ⟨E, hE⟩ := hpow_lift k
    have hdiff_coeff : coeff D ((e.prod fun a m ↦ γ a ^ m) - e.prod fun a m ↦ δ a ^ m) =
        π ^ (n + k) * ((coeff D E : R) : K) := by
      rw [hprod_eq γ, hprod_eq δ]
      have hmap_sub : MvPowerSeries.map R.subtype
          ((e'.prod fun a m ↦ γR a ^ m) ^ q ^ k - (e'.prod fun a m ↦ δR a ^ m) ^ q ^ k) =
          (e'.prod fun a m ↦ γ a ^ m) ^ q ^ k - (e'.prod fun a m ↦ δ a ^ m) ^ q ^ k := by
        rw [map_sub, map_pow, map_pow, map_finsuppProd, map_finsuppProd]
        simp only [map_pow, γR, δR, map_toSubring]
      rw [← hmap_sub, hE, map_mul, map_pow, map_C, ← map_pow C, coeff_C_mul]; simp
    have hcoeff_mem := pow_mul_sigma_coeff_feqSolution_mem hπ hp hq σ hσR hσπ hs hg j e i
    refine ⟨(π ^ k * coeff e (Lσ j)) * ((coeff D E : R) : K),
      mul_mem hcoeff_mem (coeff D E).2, ?_⟩
    rw [hdiff_coeff, pow_add]; ring
  choose w hw hw_eq using hterm
  refine ⟨∑ e ∈ (Finsupp.finite_of_degree_le (σ := ν) D.degree).toFinset, w e,
    Subring.sum_mem _ fun e _ ↦ hw e, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ hw_eq e

end CongruenceAndDenominators

end MvFormalGroup
