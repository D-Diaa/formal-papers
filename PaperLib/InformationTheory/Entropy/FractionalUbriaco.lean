/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Ubriaco

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Ubriaco Fractional Order Entropy on Finite Probability Mass Functions

Ubriaco's (2009) fractional order entropy $S_q(p) = \sum_{x \in X} p(x) (-\log p(x))^q$ on a
finite probability mass function `p : PMF X`, extending
`PaperLib.InformationTheory.Entropy.Ubriaco` with the `PMF` API (`pmfUbriacoEntropy`), pointwise
and total normalization bounds $s_q(t) \le q^q e^{-q}$ (with strict attainment at $t = e^{-q}$)
and $S_q(p) \le |X| q^q e^{-q}$, reduction to `pmfShannonEntropyReal` at $q = 1$, zero-order
normalization $S_0(p) = 1$, pure-state vanishing for $q > 0$, bijection invariance, and uniform
distribution evaluation.

## Main declarations

- `InformationTheory.ubriacoEntropyFn_exp_neg`, `InformationTheory.ubriacoEntropyFn_le`,
  `InformationTheory.ubriacoEntropyFn_eq_max_iff`.
- `InformationTheory.pmfUbriacoEntropy`, `InformationTheory.pmfUbriacoEntropy_def`,
  `InformationTheory.pmfUbriacoEntropy_eq_ubriacoEntropy`,
  `InformationTheory.pmfUbriacoEntropy_one`, `InformationTheory.pmfUbriacoEntropy_zero_order`,
  `InformationTheory.pmfUbriacoEntropy_pure`, `InformationTheory.pmfUbriacoEntropy_nonneg`,
  `InformationTheory.pmfUbriacoEntropy_eq_zero_iff`,
  `InformationTheory.pmfUbriacoEntropy_map_equiv`, `InformationTheory.pmfUbriacoEntropy_uniform`,
  `InformationTheory.pmfUbriacoEntropy_le_card_mul`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace InformationTheory

section TermMaximum

/-- Exact evaluation of `ubriacoEntropyFn` at $t = e^{-q}$ for any $q \in \mathbb{R}$. -/
theorem ubriacoEntropyFn_exp_neg (q : ℝ) :
    ubriacoEntropyFn q (Real.exp (-q)) = q ^ q * Real.exp (-q) := by
  rw [ubriacoEntropyFn_def, Real.log_exp, neg_neg, mul_comm]

/-- Pointwise upper bound on `ubriacoEntropyFn`: for $t \in [0, 1]$ and $q \ge 0$,
$h_U^q(t) \le q^q e^{-q}$. -/
theorem ubriacoEntropyFn_le {q t : ℝ} (hq : 0 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ubriacoEntropyFn q t ≤ q ^ q * Real.exp (-q) := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simpa [ubriacoEntropyFn_zero_order] using ht1
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [ubriacoEntropyFn_zero]
      exact mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.exp_pos _).le
    · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
      · rw [ubriacoEntropyFn_one hq_pos.ne']
        exact mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.exp_pos _).le
      · set u := -Real.log t
        have hu : 0 < u := neg_pos.mpr (Real.log_neg ht_pos ht_lt)
        have hterm_pos : 0 < ubriacoEntropyFn q t :=
          ubriacoEntropyFn_pos q ht_pos ht_lt
        have hmax_pos : 0 < q ^ q * Real.exp (-q) :=
          mul_pos (Real.rpow_pos_of_pos hq_pos q) (Real.exp_pos (-q))
        rw [← Real.log_le_log_iff hterm_pos hmax_pos, ubriacoEntropyFn_def,
          Real.log_mul ht_pos.ne' (Real.rpow_pos_of_pos hu q).ne',
          Real.log_rpow hu,
          Real.log_mul (Real.rpow_pos_of_pos hq_pos q).ne' (Real.exp_pos (-q)).ne',
          Real.log_rpow hq_pos, Real.log_exp]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hu hq_pos)
        rw [Real.log_div hu.ne' hq_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
        have hdiv : q * (u / q - 1) = u - q := by field_simp [hq_pos.ne']
        linarith

/-- For $q > 0$ and $t \in [0, 1]$, `ubriacoEntropyFn q t = q ^ q * Real.exp (-q)` iff
$t = e^{-q}$. -/
theorem ubriacoEntropyFn_eq_max_iff {q t : ℝ} (hq : 0 < q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ubriacoEntropyFn q t = q ^ q * Real.exp (-q) ↔ t = Real.exp (-q) := by
  constructor
  · intro heq
    have hmax_pos : 0 < q ^ q * Real.exp (-q) :=
      mul_pos (Real.rpow_pos_of_pos hq q) (Real.exp_pos (-q))
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [ubriacoEntropyFn_zero] at heq; linarith
    · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
      · rw [ubriacoEntropyFn_one hq.ne'] at heq; linarith
      · set u := -Real.log t
        have hu : 0 < u := neg_pos.mpr (Real.log_neg ht_pos ht_lt)
        have hlog_eq : Real.log (ubriacoEntropyFn q t) = Real.log (q ^ q * Real.exp (-q)) :=
          congrArg Real.log heq
        rw [ubriacoEntropyFn_def,
          Real.log_mul ht_pos.ne' (Real.rpow_pos_of_pos hu q).ne',
          Real.log_rpow hu,
          Real.log_mul (Real.rpow_pos_of_pos hq q).ne' (Real.exp_pos (-q)).ne',
          Real.log_rpow hq, Real.log_exp] at hlog_eq
        have huq : u = q := by
          by_contra hne
          have hdiv_ne : u / q ≠ 1 := by
            intro h1
            apply hne
            exact (div_eq_one_iff_eq hq.ne').mp h1
          have hlt := Real.log_lt_sub_one_of_pos (div_pos hu hq) hdiv_ne
          rw [Real.log_div hu.ne' hq.ne'] at hlt
          have hmul := mul_lt_mul_of_pos_left hlt hq
          have hdiv : q * (u / q - 1) = u - q := by field_simp [hq.ne']
          linarith
        have hlog_t : Real.log t = -q := by
          have : -Real.log t = q := huq
          linarith
        rw [← Real.exp_log ht_pos, hlog_t]
  · intro ht_eq
    rw [ht_eq]
    exact ubriacoEntropyFn_exp_neg q

end TermMaximum

section PMFEntropyProperties

variable {X Y : Type*}

/-- Ubriaco's fractional order entropy $S_q(p) = \sum_{x \in X} p(x) (-\log p(x))^q$ of a
probability mass function `p : PMF X` on a finite type `X`. -/
@[expose] def pmfUbriacoEntropy [Fintype X] (q : ℝ) (p : PMF X) : ℝ :=
  ubriacoEntropy q (fun x ↦ (p x).toReal)

/-- Definitional unfolding of `pmfUbriacoEntropy`. -/
lemma pmfUbriacoEntropy_def [Fintype X] (q : ℝ) (p : PMF X) :
    pmfUbriacoEntropy q p = ∑ x : X, ubriacoEntropyFn q (p x).toReal := rfl

/-- Identification of `pmfUbriacoEntropy` with `ubriacoEntropy` on the real probability vector
`fun x ↦ (p x).toReal`. -/
lemma pmfUbriacoEntropy_eq_ubriacoEntropy [Fintype X] (q : ℝ) (p : PMF X) :
    pmfUbriacoEntropy q p = ubriacoEntropy q (fun x ↦ (p x).toReal) := rfl

private lemma pmf_toReal_isProbDist [Fintype X] (p : PMF X) :
    ProbabilityTheory.IsProbDist (fun x ↦ (p x).toReal) :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one p⟩

private lemma pmf_toReal_nonneg (p : PMF X) (x : X) : 0 ≤ (p x).toReal :=
  ENNReal.toReal_nonneg

private lemma pmf_toReal_le_one (p : PMF X) (x : X) : (p x).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)

/-- At order $q = 1$, `pmfUbriacoEntropy` reduces to discrete Shannon entropy
`pmfShannonEntropyReal`. -/
@[simp, grind =]
theorem pmfUbriacoEntropy_one [Fintype X] (p : PMF X) :
    pmfUbriacoEntropy 1 p = pmfShannonEntropyReal p := by
  simp [pmfUbriacoEntropy_def, pmfShannonEntropyReal_def]

/-- At order $q = 0$, `pmfUbriacoEntropy` equals $1$ for every finite PMF. -/
@[simp, grind =]
theorem pmfUbriacoEntropy_zero_order [Fintype X] (p : PMF X) :
    pmfUbriacoEntropy 0 p = 1 :=
  ubriacoEntropy_zero_order_of_isProbDist (pmf_toReal_isProbDist p)

/-- For $q > 0$, `pmfUbriacoEntropy` vanishes on every Dirac point mass `PMF.pure a`. -/
@[simp, grind =]
theorem pmfUbriacoEntropy_pure [Fintype X] {q : ℝ} (hq : 0 < q) (a : X) :
    pmfUbriacoEntropy q (PMF.pure a) = 0 := by
  rw [pmfUbriacoEntropy_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x = a
  · subst hx; simp [ubriacoEntropyFn_one hq.ne']
  · simp [PMF.pure_apply, hx]

/-- For any finite PMF `p` and any $q \in \mathbb{R}$, `pmfUbriacoEntropy q p` is nonnegative. -/
theorem pmfUbriacoEntropy_nonneg [Fintype X] (q : ℝ) (p : PMF X) :
    0 ≤ pmfUbriacoEntropy q p :=
  ubriacoEntropy_nonneg q (pmf_toReal_isProbDist p)

/-- For $q > 0$, `pmfUbriacoEntropy q p = 0` iff `p` is a Dirac point mass `PMF.pure a`. -/
theorem pmfUbriacoEntropy_eq_zero_iff [Fintype X] {q : ℝ} (hq : 0 < q) (p : PMF X) :
    pmfUbriacoEntropy q p = 0 ↔ ∃ a : X, p = PMF.pure a := by
  classical
  rw [pmfUbriacoEntropy_eq_ubriacoEntropy]
  refine (ubriacoEntropy_eq_zero_iff hq (pmf_toReal_isProbDist p)).trans ?_
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext x
    have hax := congrFun ha x
    by_cases hx : x = a
    · subst hx
      simp only [Pi.single_eq_same] at hax
      have hpa1 : p x = 1 := by
        rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), hax, ENNReal.ofReal_one]
      simp [hpa1]
    · simp only [Pi.single_eq_of_ne hx] at hax
      have hpx0 : p x = 0 :=
        ((ENNReal.toReal_eq_zero_iff (p x)).mp hax).resolve_right (p.apply_ne_top x)
      simp [PMF.pure_apply, hx, hpx0]
  · rintro ⟨a, rfl⟩
    refine ⟨a, funext fun x ↦ ?_⟩
    by_cases hx : x = a
    · subst hx; simp
    · simp [PMF.pure_apply, hx]

/-- `pmfUbriacoEntropy` is invariant under pushforward by an equivalence `e : X ≃ Y`. -/
theorem pmfUbriacoEntropy_map_equiv [Fintype X] [Fintype Y] (q : ℝ) (p : PMF X) (e : X ≃ Y) :
    pmfUbriacoEntropy q (p.map e) = pmfUbriacoEntropy q p := by
  rw [pmfUbriacoEntropy_def, pmfUbriacoEntropy_def]
  refine Fintype.sum_equiv e.symm _ _ fun y ↦ ?_
  have hmap : (p.map e) y = p (e.symm y) := by
    rw [PMF.map_apply, tsum_eq_single (e.symm y)]
    · simp
    · intro x hx
      have : y ≠ e x := fun h ↦ by subst h; exact hx (by simp)
      simp [this]
  rw [hmap]

/-- Evaluation of `pmfUbriacoEntropy` on the uniform PMF on a finite nonempty type `X`. -/
theorem pmfUbriacoEntropy_uniform (X : Type*) [Fintype X] [Nonempty X] (q : ℝ) :
    pmfUbriacoEntropy q (PMF.uniformFintype X) = (Real.log (Fintype.card X)) ^ q := by
  rw [pmfUbriacoEntropy_def]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    ∑ x : X, ubriacoEntropyFn q ((PMF.uniformFintype X x).toReal)
        = ∑ _x : X, ((Fintype.card X : ℝ)⁻¹ * (-Real.log ((Fintype.card X : ℝ)⁻¹)) ^ q) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ubriacoEntropyFn_def]
    _ = (Fintype.card X : ℝ) *
          ((Fintype.card X : ℝ)⁻¹ * (Real.log (Fintype.card X)) ^ q) := by
          simp [Finset.sum_const, nsmul_eq_mul, Real.log_inv]
    _ = (Real.log (Fintype.card X)) ^ q := by
          rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- Total upper bound on `pmfUbriacoEntropy`: for every finite PMF `p` on `X` and
every $q \ge 0$, $S_q(p) \le |X| q^q e^{-q}$. -/
theorem pmfUbriacoEntropy_le_card_mul [Fintype X] {q : ℝ} (hq : 0 ≤ q) (p : PMF X) :
    pmfUbriacoEntropy q p ≤ (Fintype.card X : ℝ) * (q ^ q * Real.exp (-q)) := by
  rw [pmfUbriacoEntropy_def]
  calc
    ∑ x : X, ubriacoEntropyFn q (p x).toReal
        ≤ ∑ _x : X, (q ^ q * Real.exp (-q)) :=
          Finset.sum_le_sum fun x _ ↦
            ubriacoEntropyFn_le hq (pmf_toReal_nonneg p x) (pmf_toReal_le_one p x)
    _ = (Fintype.card X : ℝ) * (q ^ q * Real.exp (-q)) := by
          simp [Finset.sum_const, nsmul_eq_mul]

end PMFEntropyProperties

end InformationTheory
