module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Jarník Sets, Continued-Fraction Criteria, and Bounded-Digit Dimensions

This module develops the continued-fraction theory of Jarník sets
$G(\alpha) = \{x \in \mathbb{R} \setminus \mathbb{Q} : \mu(x) \ge \alpha\}$ and the
bounded-partial-quotient Cantor sets
$E_M = \{x \in (0, 1) \setminus \mathbb{Q} : \forall n \ge 1,\; a_n(x) \le M\}$:

1. **Jarník sets (`Real.jarnikSet`)**: definition via `TauCeti.irrationalityExponent`,
   antitonicity in $\alpha$, coincidence with the irrationals for $\alpha \le 2$, and
   disjointness from `Real.HasBoundedPartialQuotients` (badly approximable numbers) for
   $\alpha > 2$.
2. **Convergent denominator bounds and continued-fraction irrationality exponent formula**: for
   every irrational $x$ and $n \in \mathbb{N}$, $q_n(x) \le \prod_{i=0}^{n-1} (a_{i+1}(x) + 1)$,
   together with the `GenContFract.cfDenSeq` and `GenContFract.cfDigit` companions, exact bridges
   between `Real.partialQuotient`, `Real.convergent`, `GenContFract.cfDigit`, and
   `GenContFract.cfDenSeq` on $[0, 1)$, and the limit superior identity
   $\mu(\xi) = 2 + \limsup_{k \to \infty} (\log a_{k+1}(\xi) / \log q_k(\xi))$ in
   $\mathbb{R}_{\ge 0}^\infty$.
3. **Good's criterion, sharp intersection characterization, and sharpness at $\alpha = 3$**:
   for every $\alpha \in \mathbb{R}$ (in particular $\alpha > 2$), the sufficient inclusion
   $\{x \in \mathbb{R} \setminus \mathbb{Q} : \exists^\infty n,\; q_n(x)^{\alpha - 2} <
   a_{n+1}(x)\} \subseteq G(\alpha)$, the sharp characterization
   $G(\alpha) = \bigcap_{\beta \in (2, \alpha)} \{x \in \mathbb{R} \setminus \mathbb{Q} :
   \exists^\infty n,\; q_n(x)^{\beta - 2} < a_{n+1}(x)\}$ for $\alpha > 2$ via Legendre's
   theorem and two-sided partial-quotient error bounds, and an explicit recursive continued
   fraction $x \in G(3)$ satisfying $a_{n+1}(x) \le q_n(x)$ for every $n \in \mathbb{N}$.
4. **Bounded RCF digits sets and Jarník's dimension limit**: monotonicity, disjointness from
   $G(\alpha)$ for $\alpha > 2$, and $\lim_{M \to \infty} \dim_{\mathrm{H}}(E_M) = 1$, proved via
   an infinite block-product probability measure weighted by $|I_K(w)|^{1 - \varepsilon}$ and the
   Mass Distribution Principle (`Dynamics.le_dimH_of_forall_ediam_le`).

## Main declarations

- `Real.jarnikSet`, `Real.jarnikSet_def`, `Real.mem_jarnikSet_iff`,
  `Real.jarnikSet_antitone`, `Real.jarnikSet_mono_of_le`, `Real.jarnikSet_of_le_two`,
  `Real.jarnikSet_inter_hasBoundedPartialQuotients_eq_empty`.
- `Real.den_convergent_le_prod_partialQuotient_add_one`, `Real.cfDenSeq_le_prod_add_one`,
  `Real.cfDenSeq_cfDigit_le_prod_add_one`, `Real.partialQuotient_eq_cfDigit_succ`,
  `Real.den_convergent_eq_cfDenSeq_cfDigit`,
  `Real.irrationalityExponent_eq_two_add_limsup_log_partialQuotient_div_log_den`.
- `Real.subset_jarnikSet_of_frequently_den_pow_lt_partialQuotient`,
  `Real.subset_jarnikSet_of_frequently_cfDenSeq_pow_lt_cfDigit`,
  `Real.jarnikSet_eq_iInter_frequently_den_pow_lt_partialQuotient`,
  `Real.exists_mem_jarnikSet_three_forall_partialQuotient_le_den`.
- `Real.rcfBoundedDigitsSet`, `Real.rcfBoundedDigitsSet_def`,
  `Real.mem_rcfBoundedDigitsSet_iff`, `Real.rcfBoundedDigitsSet_mono`,
  `Real.rcfBoundedDigitsSet_subset_hasBoundedPartialQuotients`,
  `Real.jarnikSet_inter_rcfBoundedDigitsSet_eq_empty`,
  `Real.dimH_rcfBoundedDigitsSet_le_one`,
  `Real.exists_ofReal_one_sub_le_dimH_rcfBoundedDigitsSet`,
  `Real.tendsto_dimH_rcfBoundedDigitsSet_Icc_one`.
-/

public section

open Filter Function GenContFract MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal

namespace Real

/-! ### Jarník Sets and Basic Order Properties -/

section JarnikSetDefs

/-- The **Jarník set** $G(\alpha) = \{x \in \mathbb{R} \setminus \mathbb{Q} : \mu(x) \ge \alpha\}$
of irrational real numbers whose irrationality exponent is at least $\alpha$. -/
def jarnikSet (α : ℝ) : Set ℝ :=
  {x : ℝ | Irrational x ∧ ENNReal.ofReal α ≤ irrationalityExponent x}

/-- Definitional equality for `Real.jarnikSet`. -/
theorem jarnikSet_def (α : ℝ) :
    jarnikSet α = {x : ℝ | Irrational x ∧ ENNReal.ofReal α ≤ irrationalityExponent x} := by
  rfl

/-- Membership characterization for `Real.jarnikSet`. -/
@[simp, grind =]
theorem mem_jarnikSet_iff {α x : ℝ} :
    x ∈ jarnikSet α ↔ Irrational x ∧ ENNReal.ofReal α ≤ irrationalityExponent x := by
  rfl

/-- The family `α ↦ jarnikSet α` is antitone on `ℝ`. -/
theorem jarnikSet_antitone : Antitone jarnikSet := fun _ _ h _ hx ↦
  ⟨hx.1, (ENNReal.ofReal_le_ofReal h).trans hx.2⟩

/-- Monotonicity (inclusion reversal) of `Real.jarnikSet` under `α ≤ β`. -/
theorem jarnikSet_mono_of_le {α β : ℝ} (h : α ≤ β) : jarnikSet β ⊆ jarnikSet α :=
  jarnikSet_antitone h

/-- For `α ≤ 2`, the Jarník set `jarnikSet α` consists of all irrational real numbers. -/
theorem jarnikSet_of_le_two {α : ℝ} (hα : α ≤ 2) : jarnikSet α = {x : ℝ | Irrational x} := by
  ext x
  simp only [mem_jarnikSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
  have h2 : ENNReal.ofReal α ≤ 2 := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hα
  exact h2.trans ((two_le_irrationalityExponent_iff x).mpr hx)

/-- For every `α > 2`, no real number with bounded partial quotients belongs to `jarnikSet α`. -/
theorem jarnikSet_inter_hasBoundedPartialQuotients_eq_empty {α : ℝ} (hα : 2 < α) :
    jarnikSet α ∩ {x : ℝ | x.HasBoundedPartialQuotients} = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_jarnikSet_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
    not_and]
  intro hx hbdd
  have hbad : BadlyApproximable x := badlyApproximable_iff_hasBoundedPartialQuotients.mpr hbdd
  have hle : ENNReal.ofReal α ≤ 2 := hbad.irrationalityExponent_eq ▸ hx.2
  have hlt : (2 : ℝ≥0∞) < ENNReal.ofReal α := by
    simpa only [ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < α)).mpr hα
  exact hlt.not_ge hle

end JarnikSetDefs

/-! ### Convergent Denominator Product Bounds and `cfDigit` Bridges -/

section DenominatorProductAndBridges

/-- **Convergent denominator upper bound**: for every irrational `ξ` and `n : ℕ`,
`q_n(ξ) ≤ ∏ i < n, (a_{i+1}(ξ) + 1)`. -/
theorem den_convergent_le_prod_partialQuotient_add_one {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    (ξ.convergent n).den ≤ ∏ i ∈ Finset.range n, (ξ.partialQuotient i + 1) := by
  induction n with
  | zero => simp [Real.convergent_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_comm]
    exact (hξ.den_convergent_succ_le_partialQuotient_add_one_mul k).trans
      (Nat.mul_le_mul_left _ ih)

/-- **Continuant denominator product upper bound**: if `1 ≤ a j` for `1 ≤ j ≤ n`, then
`cfDenSeq a n ≤ ∏ i < n, (a (i + 1) + 1)`. -/
theorem cfDenSeq_le_prod_add_one {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cfDenSeq a n ≤ ∏ i ∈ Finset.range n, (a (i + 1) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hak : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
    have hstep : cfDenSeq a (k + 1) ≤ (a (k + 1) + 1) * cfDenSeq a k := by
      rw [cfDenSeq_succ_eq_mul_add_prev, add_mul, one_mul]
      exact Nat.add_le_add_left (cfDenPrev_le_cfDenSeq hak) _
    rw [Finset.prod_range_succ, mul_comm]
    exact hstep.trans (Nat.mul_le_mul_left _ (ih hak))

/-- For irrational `x ∈ [0, 1)` and `n : ℕ`,
`cfDenSeq (cfDigit x) n ≤ ∏ i < n, (cfDigit x (i + 1) + 1)`. -/
theorem cfDenSeq_cfDigit_le_prod_add_one {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hirr : Irrational x)
    (n : ℕ) :
    cfDenSeq (cfDigit x) n ≤ ∏ i ∈ Finset.range n, (cfDigit x (i + 1) + 1) :=
  cfDenSeq_le_prod_add_one fun j hj _ ↦ (irrational_iff_forall_one_le_cfDigit hx).mp hirr j hj

/-- For irrational `x ∈ [0, 1)` and `k : ℕ`, `x.partialQuotient k = cfDigit x (k + 1)`. -/
theorem partialQuotient_eq_cfDigit_succ {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hirr : Irrational x)
    (k : ℕ) :
    x.partialQuotient k = cfDigit x (k + 1) := by
  have hcast := Real.cast_partialQuotient_of_not_terminatedAt (hirr.not_of_terminatedAt k)
  rw [of_partDens_get?_eq_cfDigit hx (hirr.not_of_terminatedAt k), Option.getD_some] at hcast
  exact_mod_cast hcast

/-- For irrational `x ∈ [0, 1)` and `n : ℕ`, `(x.convergent n).den = cfDenSeq (cfDigit x) n`. -/
theorem den_convergent_eq_cfDenSeq_cfDigit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hirr : Irrational x)
    (n : ℕ) :
    (x.convergent n).den = cfDenSeq (cfDigit x) n := by
  suffices h : ∀ k : ℕ, ((x.convergent k).den : ℝ) = (cfDenSeq (cfDigit x) k : ℝ) by
    exact_mod_cast h n
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [Real.convergent_zero]
    · rw [Real.den_convergent, cfDenSeq_one]
      have h0 : ¬(GenContFract.of x).TerminatedAt 0 := hirr.not_of_terminatedAt 0
      obtain ⟨gp, hs0⟩ := Option.ne_none_iff_exists'.mp h0
      have hb0 : (GenContFract.of x).partDens.get? 0 = some gp.b := partDen_eq_s_b hs0
      rw [of_partDens_get?_eq_cfDigit hx h0] at hb0
      have hgb : gp.b = (cfDigit x 1 : ℝ) := (Option.some.inj hb0).symm
      rw [first_den_eq hs0, hgb]
    · rw [Real.den_convergent, cfDenSeq_add_two]
      have hm : ¬(GenContFract.of x).TerminatedAt (m + 1) := hirr.not_of_terminatedAt (m + 1)
      obtain ⟨gp, hsm⟩ := Option.ne_none_iff_exists'.mp hm
      have hbm : (GenContFract.of x).partDens.get? (m + 1) = some gp.b := partDen_eq_s_b hsm
      rw [of_partDens_get?_eq_cfDigit hx hm] at hbm
      have hgb : gp.b = (cfDigit x (m + 2) : ℝ) := (Option.some.inj hbm).symm
      have hga : gp.a = 1 := of_partNum_eq_one (partNum_eq_s_a hsm)
      have hrec := (GenContFract.of x).dens_recurrence hsm rfl rfl
      rw [← Real.den_convergent x (m + 1), ← Real.den_convergent x m, hgb, hga, one_mul,
        ih (m + 1) (by omega), ih m (by omega)] at hrec
      simpa only [Nat.cast_add, Nat.cast_mul] using hrec

/-- **Continued-fraction formula for the irrationality exponent**: for every irrational `ξ : ℝ`,
`μ(ξ) = 2 + limsup_{k → ∞} (log a_{k+1}(ξ) / log q_k(ξ))` in `ℝ≥0∞`. -/
theorem irrationalityExponent_eq_two_add_limsup_log_partialQuotient_div_log_den
    {ξ : ℝ} (hξ : Irrational ξ) :
    irrationalityExponent ξ = 2 + limsup (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log (ξ.partialQuotient k : ℝ) / Real.log ((ξ.convergent k).den : ℝ))) atTop := by
  let u : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal
    (Real.log ((ξ.convergent (k + 1)).den : ℝ) / Real.log ((ξ.convergent k).den : ℝ))
  let v : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal
    (Real.log (ξ.partialQuotient k : ℝ) / Real.log ((ξ.convergent k).den : ℝ))
  let e : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal
    (Real.log 2 / Real.log ((ξ.convergent k).den : ℝ))
  have hq_tend : Tendsto (fun k : ℕ ↦ ((ξ.convergent k).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_den_convergent hξ)
  have he0 : Tendsto e atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ Real.log 2 / Real.log ((ξ.convergent k).den : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hq_tend)
    simpa only [e, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hdiv
  have hlo : ∀ᶠ k : ℕ in atTop, 1 + v k ≤ u k := by
    filter_upwards [(tendsto_den_convergent hξ).eventually_ge_atTop 2] with k hk
    have ha1 : (1 : ℝ) ≤ ξ.partialQuotient k := Nat.one_le_cast.mpr (hξ.one_le_partialQuotient k)
    have hq2 : (2 : ℝ) ≤ (ξ.convergent k).den := by exact_mod_cast hk
    have hq_pos : (0 : ℝ) < (ξ.convergent k).den := by linarith
    have hlog_pos : 0 < Real.log ((ξ.convergent k).den : ℝ) := Real.log_pos (by linarith)
    have hmul_le : (ξ.partialQuotient k : ℝ) * (ξ.convergent k).den ≤
        (ξ.convergent (k + 1)).den := by
      exact_mod_cast hξ.partialQuotient_mul_den_convergent_le k
    have hv_nonneg : 0 ≤ Real.log (ξ.partialQuotient k : ℝ) /
        Real.log ((ξ.convergent k).den : ℝ) :=
      div_nonneg (Real.log_nonneg ha1) hlog_pos.le
    have hineq : 1 + Real.log (ξ.partialQuotient k : ℝ) / Real.log ((ξ.convergent k).den : ℝ) ≤
        Real.log ((ξ.convergent (k + 1)).den : ℝ) / Real.log ((ξ.convergent k).den : ℝ) := by
      have hlog_mul : Real.log ((ξ.partialQuotient k : ℝ) * (ξ.convergent k).den) ≤
          Real.log ((ξ.convergent (k + 1)).den : ℝ) :=
        Real.log_le_log (by positivity) hmul_le
      rw [Real.log_mul (by positivity) hq_pos.ne'] at hlog_mul
      have hdiv := div_le_div_of_nonneg_right hlog_mul hlog_pos.le
      rw [add_div, div_self hlog_pos.ne'] at hdiv
      linarith
    calc 1 + v k
        = ENNReal.ofReal (1 + Real.log (ξ.partialQuotient k : ℝ) /
            Real.log ((ξ.convergent k).den : ℝ)) := by
          rw [ENNReal.ofReal_add zero_le_one hv_nonneg, ENNReal.ofReal_one]
      _ ≤ u k := ENNReal.ofReal_le_ofReal hineq
  have hhi : ∀ᶠ k : ℕ in atTop, u k ≤ (fun j ↦ 1 + v j) k + e k := by
    filter_upwards [(tendsto_den_convergent hξ).eventually_ge_atTop 2] with k hk
    have ha1 : (1 : ℝ) ≤ ξ.partialQuotient k := Nat.one_le_cast.mpr (hξ.one_le_partialQuotient k)
    have hq2 : (2 : ℝ) ≤ (ξ.convergent k).den := by exact_mod_cast hk
    have hq_pos : (0 : ℝ) < (ξ.convergent k).den := by linarith
    have hlog_pos : 0 < Real.log ((ξ.convergent k).den : ℝ) := Real.log_pos (by linarith)
    have hsucc_pos : (0 : ℝ) < (ξ.convergent (k + 1)).den :=
      by exact_mod_cast (ξ.convergent (k + 1)).pos
    have hmul_ge : ((ξ.convergent (k + 1)).den : ℝ) ≤
        2 * (ξ.partialQuotient k : ℝ) * (ξ.convergent k).den := by
      have h1 : (ξ.convergent (k + 1)).den ≤ (ξ.partialQuotient k + 1) * (ξ.convergent k).den :=
        hξ.den_convergent_succ_le_partialQuotient_add_one_mul k
      have h2 : ξ.partialQuotient k + 1 ≤ 2 * ξ.partialQuotient k := by
        have := hξ.one_le_partialQuotient k; omega
      exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)
    have hv_nonneg : 0 ≤ Real.log (ξ.partialQuotient k : ℝ) /
        Real.log ((ξ.convergent k).den : ℝ) :=
      div_nonneg (Real.log_nonneg ha1) hlog_pos.le
    have he_nonneg : 0 ≤ Real.log 2 / Real.log ((ξ.convergent k).den : ℝ) :=
      div_nonneg (Real.log_nonneg (by norm_num)) hlog_pos.le
    have hineq : Real.log ((ξ.convergent (k + 1)).den : ℝ) /
          Real.log ((ξ.convergent k).den : ℝ) ≤
        (1 + Real.log (ξ.partialQuotient k : ℝ) / Real.log ((ξ.convergent k).den : ℝ)) +
          Real.log 2 / Real.log ((ξ.convergent k).den : ℝ) := by
      have hlog_mul : Real.log ((ξ.convergent (k + 1)).den : ℝ) ≤
          Real.log (2 * (ξ.partialQuotient k : ℝ) * (ξ.convergent k).den) :=
        Real.log_le_log hsucc_pos hmul_ge
      rw [Real.log_mul (by positivity) hq_pos.ne',
        Real.log_mul (by norm_num) (by positivity)] at hlog_mul
      have hdiv := div_le_div_of_nonneg_right hlog_mul hlog_pos.le
      rw [add_div, add_div, div_self hlog_pos.ne'] at hdiv
      linarith
    calc u k
        ≤ ENNReal.ofReal ((1 + Real.log (ξ.partialQuotient k : ℝ) /
            Real.log ((ξ.convergent k).den : ℝ)) +
            Real.log 2 / Real.log ((ξ.convergent k).den : ℝ)) := ENNReal.ofReal_le_ofReal hineq
      _ = (1 + v k) + e k := by
          rw [ENNReal.ofReal_add (by positivity) he_nonneg,
            ENNReal.ofReal_add zero_le_one hv_nonneg, ENNReal.ofReal_one]
  have hlimsup_eq : limsup u atTop = 1 + limsup v atTop := by
    have hadd_const : limsup (fun k ↦ 1 + v k) atTop = 1 + limsup v atTop :=
      limsup_const_add atTop v 1 (by isBoundedDefault) (by isBoundedDefault)
    refine le_antisymm ?_ ?_
    · calc limsup u atTop
          ≤ limsup ((fun k ↦ 1 + v k) + e) atTop := limsup_le_limsup hhi
        _ = limsup (fun k ↦ 1 + v k) atTop := ENNReal.limsup_add_of_right_tendsto_zero he0 _
        _ = 1 + limsup v atTop := hadd_const
    · rw [← hadd_const]
      exact limsup_le_limsup hlo
  rw [irrationalityExponent_eq_one_add_limsup hξ, show limsup u atTop = 1 + limsup v atTop from
    hlimsup_eq, ← add_assoc, one_add_one_eq_two]

end DenominatorProductAndBridges

/-! ### Good's Criterion, Sharp Characterization, and Sharpness at `α = 3` -/

section GoodCriterionAndSharpness

/-- **Good's sufficient criterion for Jarník sets**: for every `α : ℝ`, every irrational `x`
satisfying `q_n(x) ^ (α - 2) < a_{n+1}(x)` for infinitely many `n : ℕ` lies in `jarnikSet α`. -/
theorem subset_jarnikSet_of_frequently_den_pow_lt_partialQuotient (α : ℝ) :
    {x : ℝ | Irrational x ∧
      ∃ᶠ n : ℕ in atTop, ((x.convergent n).den : ℝ) ^ (α - 2) < x.partialQuotient n} ⊆
      jarnikSet α := by
  rintro x ⟨hx, hfreq⟩
  refine ⟨hx, le_irrationalityExponent_of_liouvilleWith ?_⟩
  refine Set.Infinite.liouvilleWith_of_abs_sub_lt_rpow_neg fun hfin ↦ ?_
  obtain ⟨N, hN⟩ := (hfin.image Rat.den).bddAbove
  obtain ⟨n, hlt, hden_gt⟩ :=
    (hfreq.and_eventually ((Real.tendsto_den_convergent hx).eventually_gt_atTop N)).exists
  have hmem : x.convergent n ∈ {r : ℚ | |x - r| < (r.den : ℝ) ^ (-α)} := by
    rw [Set.mem_ofPred_eq]
    have hq_pos : (0 : ℝ) < (x.convergent n).den := by exact_mod_cast (x.convergent n).pos
    have hpow_pos : (0 : ℝ) < ((x.convergent n).den : ℝ) ^ (α - 2) := Real.rpow_pos_of_pos hq_pos _
    calc |x - x.convergent n|
        ≤ 1 / ((x.partialQuotient n : ℝ) * ((x.convergent n).den : ℝ) ^ 2) :=
          hx.abs_sub_convergent_le_one_div_partialQuotient_mul_sq n
      _ < 1 / (((x.convergent n).den : ℝ) ^ (α - 2) * ((x.convergent n).den : ℝ) ^ 2) :=
          one_div_lt_one_div_of_lt (by positivity)
            (mul_lt_mul_of_pos_right hlt (pow_pos hq_pos 2))
      _ = ((x.convergent n).den : ℝ) ^ (-α) := by
          have hsq : ((x.convergent n).den : ℝ) ^ (2 : ℕ) =
              ((x.convergent n).den : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
          rw [hsq, ← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_neg hq_pos.le, one_div]
  exact hden_gt.not_ge (hN ⟨x.convergent n, hmem, rfl⟩)

/-- Unit-interval `cfDigit` form of Good's sufficient criterion for `jarnikSet α`. -/
theorem subset_jarnikSet_of_frequently_cfDenSeq_pow_lt_cfDigit (α : ℝ) :
    {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧
      ∃ᶠ n : ℕ in atTop,
        (cfDenSeq (cfDigit x) n : ℝ) ^ (α - 2) < cfDigit x (n + 1)} ⊆
      jarnikSet α := by
  rintro x ⟨hx, hirr, hfreq⟩
  refine subset_jarnikSet_of_frequently_den_pow_lt_partialQuotient α ⟨hirr, ?_⟩
  refine hfreq.mono fun n hn ↦ ?_
  rwa [den_convergent_eq_cfDenSeq_cfDigit hx hirr n, partialQuotient_eq_cfDigit_succ hx hirr n]

private lemma rpow_neg_le_one_div_two_mul_sq_of_two_le {d δ : ℝ} (hd : 0 < d)
    (h2 : 2 ≤ d ^ (δ - 2)) :
    d ^ (-δ) ≤ 1 / (2 * d ^ 2) := by
  have hmul : 2 * d ^ 2 ≤ d ^ δ := by
    calc 2 * d ^ 2 ≤ d ^ (δ - 2) * d ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = d ^ (δ - 2) * d ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = d ^ δ := by rw [← Real.rpow_add hd, sub_add_cancel]
  rw [Real.rpow_neg hd.le, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hmul

/-- **Sharp continued-fraction characterization of Jarník sets**: for every `α > 2`,
`jarnikSet α = ⋂ β ∈ (2, α), {x | Irrational x ∧ ∃ᶠ n, q_n(x) ^ (β - 2) < a_{n+1}(x)}`. -/
theorem jarnikSet_eq_iInter_frequently_den_pow_lt_partialQuotient {α : ℝ} (hα : 2 < α) :
    jarnikSet α =
      ⋂ β ∈ Ioo (2 : ℝ) α,
        {x : ℝ | Irrational x ∧
          ∃ᶠ n : ℕ in atTop, ((x.convergent n).den : ℝ) ^ (β - 2) < x.partialQuotient n} := by
  ext x
  simp only [mem_jarnikSet_iff, mem_iInter, mem_Ioo, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hμ⟩ β ⟨h2β, hβα⟩
    refine ⟨hx, ?_⟩
    let γ : ℝ := (β + α) / 2
    let δ : ℝ := (β + γ) / 2
    have hβδ : β < δ := by dsimp only [γ, δ]; linarith
    have hδγ : δ < γ := by dsimp only [γ, δ]; linarith
    have hγα : γ < α := by dsimp only [γ]; linarith
    have hγ_lt : ENNReal.ofReal γ < irrationalityExponent x :=
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < α)).mpr hγα).trans_le hμ
    have hinf : {r : ℚ | |x - r| < (r.den : ℝ) ^ (-δ)}.Infinite :=
      (liouvilleWith_of_lt_irrationalityExponent hγ_lt).infinite_setOf_abs_sub_lt_rpow_neg hδγ
    rw [frequently_atTop]
    intro K
    have hev : ∀ᶠ d : ℕ in atTop,
        2 ≤ (d : ℝ) ^ (δ - 2) ∧ 3 ≤ (d : ℝ) ^ (δ - β) ∧ (x.convergent K).den < d := by
      have hd := tendsto_natCast_atTop_atTop (R := ℝ)
      exact (((tendsto_rpow_atTop (by linarith : 0 < δ - 2)).comp hd).eventually_ge_atTop 2).and
        ((((tendsto_rpow_atTop (by linarith : 0 < δ - β)).comp hd).eventually_ge_atTop 3).and
          (eventually_gt_atTop (x.convergent K).den))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    obtain ⟨r, hr, hNr⟩ := exists_le_den_of_infinite hinf N
    obtain ⟨h2, h3, hK⟩ := hN r.den hNr
    have hr_pos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hleg : |x - r| < 1 / (2 * (r.den : ℝ) ^ 2) :=
      hr.trans_le (rpow_neg_le_one_div_two_mul_sq_of_two_le hr_pos h2)
    obtain ⟨n, rfl⟩ := Real.exists_rat_eq_convergent hleg
    refine ⟨n, not_lt.mp fun hlt ↦ (Real.monotone_den_convergent x hlt.le).not_gt hK, ?_⟩
    set q : ℝ := ((x.convergent n).den : ℝ)
    have hq1 : 1 ≤ q := Nat.one_le_cast.mpr (x.convergent n).pos
    have hq_pos : 0 < q := by linarith
    have hcomb : 1 / ((x.partialQuotient n + 2 : ℝ) * q ^ 2) < q ^ (-δ) :=
      (hx.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent n).trans hr
    have hq_eq : q ^ (-δ) = 1 / (q ^ (δ - 2) * q ^ 2) := by
      rw [Real.rpow_neg hq_pos.le, one_div, ← Real.rpow_two q, ← Real.rpow_add hq_pos,
        sub_add_cancel]
    rw [hq_eq, one_div_lt_one_div (by positivity) (by positivity)] at hcomb
    have hqδ_lt : q ^ (δ - 2) < (x.partialQuotient n : ℝ) + 2 :=
      lt_of_mul_lt_mul_right hcomb (by positivity)
    have hqβ1 : 1 ≤ q ^ (β - 2) := Real.one_le_rpow hq1 (by linarith)
    have hstep : q ^ (β - 2) + 2 ≤ q ^ (δ - 2) := by
      calc q ^ (β - 2) + 2
          ≤ q ^ (β - 2) + 2 * q ^ (β - 2) := by linarith
        _ = 3 * q ^ (β - 2) := by ring
        _ ≤ q ^ (δ - β) * q ^ (β - 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = q ^ (δ - 2) := by rw [← Real.rpow_add hq_pos, show δ - β + (β - 2) = δ - 2 by ring]
    linarith
  · intro h
    have hmid : (2 + α) / 2 ∈ Ioo (2 : ℝ) α := ⟨by linarith, by linarith⟩
    have hx : Irrational x := (h _ hmid).1
    refine ⟨hx, le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_⟩
    rcases le_or_gt c 2 with hc2 | hc2
    · exact hc2.trans ((two_le_irrationalityExponent_iff x).mpr hx)
    · have hne_top : c ≠ ⊤ := (hc.trans ENNReal.ofReal_lt_top).ne
      have hc_gt : 2 < c.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hne_top).mpr hc2
      have hc_lt : c.toReal < α := (ENNReal.lt_ofReal_iff_toReal_lt hne_top).mp hc
      have hmem := subset_jarnikSet_of_frequently_den_pow_lt_partialQuotient c.toReal
        (h c.toReal ⟨hc_gt, hc_lt⟩)
      simpa only [ENNReal.ofReal_toReal hne_top] using hmem.2

/-- Recursive state `(q_{n-1}, q_n)` for the `α = 3` sharpness sequence with
`a 1 = ... = a 12 = 1` and `a (n + 1) = q_n / (n + 1)` for `n ≥ 12`. -/
private def jarnikThreeState : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := jarnikThreeState n
    let d := if n < 12 then 1 else p.2 / (n + 1)
    (p.2, d * p.2 + p.1)

/-- `1`-indexed partial-quotient sequence for the `α = 3` sharpness construction. -/
private def jarnikThreeDigits : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n < 12 then 1 else (jarnikThreeState n).2 / (n + 1)

private lemma jarnikThreeState_eq_cfDen (n : ℕ) :
    jarnikThreeState n = (cfDenPrev jarnikThreeDigits n, cfDenSeq jarnikThreeDigits n) := by
  induction n with
  | zero => simp [jarnikThreeState]
  | succ k ih =>
    have hdig : jarnikThreeDigits (k + 1) =
        if k < 12 then 1 else (jarnikThreeState k).2 / (k + 1) := rfl
    simp only [jarnikThreeState, cfDenPrev_succ, cfDenSeq_succ_eq_mul_add_prev, hdig, ih]

private lemma jarnikThreeState_twelve : (jarnikThreeState 12).2 = 233 := by
  decide

private lemma sq_succ_le_jarnikThreeState {n : ℕ} (hn : 12 ≤ n) :
    (n + 1) ^ 2 ≤ (jarnikThreeState n).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    rw [Nat.add_zero, jarnikThreeState_twelve]
    omega
  | succ m ih =>
    have hdiv : 12 + m + 1 ≤ (jarnikThreeState (12 + m)).2 / (12 + m + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega), ← sq]
      exact ih
    have hstep : (jarnikThreeState (12 + (m + 1))).2 =
        ((jarnikThreeState (12 + m)).2 / (12 + m + 1)) * (jarnikThreeState (12 + m)).2 +
          (jarnikThreeState (12 + m)).1 := by
      rw [← Nat.add_assoc]
      simp only [jarnikThreeState, show ¬(12 + m < 12) by omega, ↓reduceIte]
    rw [hstep]
    have hmul : 2 * (12 + m + 1) ^ 2 ≤
        ((jarnikThreeState (12 + m)).2 / (12 + m + 1)) * (jarnikThreeState (12 + m)).2 :=
      Nat.mul_le_mul (by omega) ih
    have hquad : (12 + (m + 1) + 1) ^ 2 ≤ 2 * (12 + m + 1) ^ 2 := by nlinarith
    omega

private lemma one_le_jarnikThreeDigits (i : ℕ) (hi : 1 ≤ i) : 1 ≤ jarnikThreeDigits i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  dsimp only [jarnikThreeDigits]
  split_ifs with hlt
  · exact le_rfl
  · have hsq := sq_succ_le_jarnikThreeState (by omega : 12 ≤ n)
    have hle : n + 1 ≤ (jarnikThreeState n).2 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- **Sharpness of the intersection characterization at `α = 3`**: Good's single-exponent
sufficient condition does not reverse at `α = 3`; there exists `x ∈ jarnikSet 3` satisfying
`x.partialQuotient n ≤ (x.convergent n).den` (and hence
`¬ (((x.convergent n).den : ℝ) ^ (3 - 2 : ℝ) < x.partialQuotient n)`) for every `n : ℕ`. -/
theorem exists_mem_jarnikSet_three_forall_partialQuotient_le_den :
    ∃ x : ℝ, x ∈ jarnikSet 3 ∧
      ∀ n : ℕ, x.partialQuotient n ≤ (x.convergent n).den ∧
        ¬ (((x.convergent n).den : ℝ) ^ (3 - 2 : ℝ) < x.partialQuotient n) := by
  let x : ℝ := infEvalInt 0 jarnikThreeDigits
  have hpos : ∀ i, 1 ≤ i → 1 ≤ jarnikThreeDigits i := one_le_jarnikThreeDigits
  have hirr : Irrational x := irrational_infEvalInt 0 hpos
  have hx01 : x ∈ Ico (0 : ℝ) 1 := ⟨(infEvalInt_zero_pos hpos).le, infEvalInt_zero_lt_one hpos⟩
  have hdig : ∀ n : ℕ, x.partialQuotient n = jarnikThreeDigits (n + 1) := fun n ↦ by
    rw [partialQuotient_eq_cfDigit_succ hx01 hirr n, cfDigit_infEvalInt_zero hpos (by omega)]
  have hden : ∀ n : ℕ, (x.convergent n).den = (jarnikThreeState n).2 := fun n ↦ by
    rw [den_convergent_eq_cfDenSeq_cfDigit hx01 hirr n,
      cfDenSeq_congr (b := jarnikThreeDigits) fun j hj _ ↦ cfDigit_infEvalInt_zero hpos hj]
    exact (congrArg Prod.snd (jarnikThreeState_eq_cfDen n)).symm
  refine ⟨x, ?_, fun n ↦ ?_⟩
  · rw [jarnikSet_eq_iInter_frequently_den_pow_lt_partialQuotient (by norm_num : (2 : ℝ) < 3)]
    simp only [mem_iInter, mem_Ioo, Set.mem_ofPred_eq]
    intro β ⟨h2β, hβ3⟩
    refine ⟨hirr, frequently_atTop.mpr fun N ↦ ?_⟩
    let ε : ℝ := 3 - β
    have hε : 0 < ε := sub_pos.mpr hβ3
    let t : ℝ := (2 : ℝ) ^ ε - 1
    have ht : 0 < t := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (12 / t ^ 2)
    set m : ℕ := max (max N 3) M₀
    have hm_t : 12 / t ^ 2 < (m : ℝ) := hM₀.trans_le (by exact_mod_cast le_max_right _ _)
    set n : ℕ := 4 * m + 1
    refine ⟨n, by omega, ?_⟩
    have hq_eq : (x.convergent n).den = cfDenSeq jarnikThreeDigits n := by
      rw [hden n, jarnikThreeState_eq_cfDen n]
    have ha_eq : x.partialQuotient n = (x.convergent n).den / (n + 1) := by
      rw [hdig n, hden n]
      simp only [jarnikThreeDigits, show ¬(n < 12) by omega, ↓reduceIte]
    have hq_ge_pow : 2 ^ (2 * m) ≤ (x.convergent n).den := by
      rw [hq_eq]
      have hfib := two_pow_div_two_le_cfDenSeq (a := jarnikThreeDigits) (n := n)
        fun j hj _ ↦ hpos j hj
      simpa only [n, show (4 * m + 1 - 1) / 2 = 2 * m by omega] using hfib
    have hq_pos : (0 : ℝ) < (x.convergent n).den := by exact_mod_cast (x.convergent n).pos
    have hpow_ge : (12 : ℝ) * m ≤ ((x.convergent n).den : ℝ) ^ ε := by
      have h1 : (m : ℝ) * t ≤ (1 + t) ^ m := by
        linarith [one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) m]
      have h2 : ((m : ℝ) * t) ^ 2 ≤ ((1 + t) ^ m) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (12 : ℝ) * m ≤ ((m : ℝ) * t) ^ 2 := by
        have hmt : 12 < (m : ℝ) * t ^ 2 := (div_lt_iff₀ (by positivity)).mp hm_t
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have h4 : ((1 + t) ^ m) ^ 2 = ((2 : ℝ) ^ (2 * m)) ^ ε := by
        have h1t : 1 + t = (2 : ℝ) ^ ε := by dsimp only [t]; ring
        rw [h1t, ← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ ε) (m * 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) (2 * m),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; push_cast; ring
      have h5 : ((2 : ℝ) ^ (2 * m)) ^ ε ≤ ((x.convergent n).den : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq_ge_pow) hε.le
      linarith
    have hlin : 2 * ((n : ℝ) + 1) ≤ 12 * (m : ℝ) := by
      have hnR : (n : ℝ) = 4 * (m : ℝ) + 1 := by exact_mod_cast (rfl : n = 4 * m + 1)
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have hdiv_lt : ((x.convergent n).den : ℝ) <
        2 * ((n : ℝ) + 1) * (x.partialQuotient n : ℝ) := by
      have hq_nat : (x.convergent n).den < 2 * (n + 1) * x.partialQuotient n := by
        have ha1 : 1 ≤ x.partialQuotient n := hirr.one_le_partialQuotient n
        have hdm : (x.convergent n).den =
            (n + 1) * ((x.convergent n).den / (n + 1)) + (x.convergent n).den % (n + 1) :=
          (Nat.div_add_mod (x.convergent n).den (n + 1)).symm
        have hmod : (x.convergent n).den % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
        rw [ha_eq] at ha1 ⊢
        nlinarith
      exact_mod_cast hq_nat
    have hmul_le : 2 * ((n : ℝ) + 1) * ((x.convergent n).den : ℝ) ^ (β - 2) ≤
        ((x.convergent n).den : ℝ) := by
      calc 2 * ((n : ℝ) + 1) * ((x.convergent n).den : ℝ) ^ (β - 2)
          ≤ ((x.convergent n).den : ℝ) ^ ε * ((x.convergent n).den : ℝ) ^ (β - 2) :=
            mul_le_mul_of_nonneg_right (hlin.trans hpow_ge) (by positivity)
        _ = ((x.convergent n).den : ℝ) ^ (ε + (β - 2)) := (Real.rpow_add hq_pos _ _).symm
        _ = ((x.convergent n).den : ℝ) := by
            rw [show ε + (β - 2) = 1 by dsimp only [ε]; ring, Real.rpow_one]
    exact lt_of_mul_lt_mul_left (hmul_le.trans_lt hdiv_lt) (by positivity)
  · have hnat : x.partialQuotient n ≤ (x.convergent n).den := by
      rw [hdig n, hden n]
      dsimp only [jarnikThreeDigits]
      split_ifs
      · rw [jarnikThreeState_eq_cfDen n]
        exact one_le_cfDenSeq fun j hj _ ↦ hpos j hj
      · exact Nat.div_le_self _ _
    refine ⟨hnat, ?_⟩
    rw [show (3 - 2 : ℝ) = 1 by norm_num, Real.rpow_one, not_lt]
    exact_mod_cast hnat

end GoodCriterionAndSharpness

/-! ### Bounded RCF Digits Sets and Jarník's Dimension Limit `→ 1` -/

section BoundedDigitsDimension

/-- The **bounded RCF digits Cantor set**
$E_M = \{x \in (0, 1) \setminus \mathbb{Q} : \forall n \ge 1,\; a_n(x) \le M\}$
of irrational numbers in $(0, 1)$ whose regular continued-fraction partial quotients are all at
most $M$. -/
def rcfBoundedDigitsSet (M : ℕ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | Irrational x ∧ ∀ n : ℕ, 1 ≤ n → cfDigit x n ≤ M}

/-- Definitional equality for `Real.rcfBoundedDigitsSet`. -/
theorem rcfBoundedDigitsSet_def (M : ℕ) :
    rcfBoundedDigitsSet M =
      {x ∈ Ioo (0 : ℝ) 1 | Irrational x ∧ ∀ n : ℕ, 1 ≤ n → cfDigit x n ≤ M} := by
  rfl

/-- Membership characterization for `Real.rcfBoundedDigitsSet`. -/
@[simp, grind =]
theorem mem_rcfBoundedDigitsSet_iff {M : ℕ} {x : ℝ} :
    x ∈ rcfBoundedDigitsSet M ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x ∧ ∀ n : ℕ, 1 ≤ n → cfDigit x n ≤ M := by
  rfl

/-- Monotonicity of `Real.rcfBoundedDigitsSet` in the digit bound `M`. -/
theorem rcfBoundedDigitsSet_mono : Monotone rcfBoundedDigitsSet := fun _ _ h _ hx ↦
  ⟨hx.1, hx.2.1, fun n hn ↦ (hx.2.2 n hn).trans h⟩

/-- Every number in `rcfBoundedDigitsSet M` has bounded partial quotients. -/
theorem rcfBoundedDigitsSet_subset_hasBoundedPartialQuotients (M : ℕ) :
    rcfBoundedDigitsSet M ⊆ {x : ℝ | x.HasBoundedPartialQuotients} := by
  rintro x ⟨hx01, hirr, hbd⟩
  rw [Set.mem_ofPred_eq, Real.hasBoundedPartialQuotients_iff]
  refine ⟨hirr, M, fun k ↦ ?_⟩
  rw [partialQuotient_eq_cfDigit_succ (Ioo_subset_Ico_self hx01) hirr k]
  exact hbd (k + 1) (Nat.succ_pos k)

/-- For every `α > 2` and every `M : ℕ`, `jarnikSet α` is disjoint from `rcfBoundedDigitsSet M`. -/
theorem jarnikSet_inter_rcfBoundedDigitsSet_eq_empty {α : ℝ} (hα : 2 < α) (M : ℕ) :
    jarnikSet α ∩ rcfBoundedDigitsSet M = ∅ :=
  Set.eq_empty_of_subset
    (inter_subset_inter_right _ (rcfBoundedDigitsSet_subset_hasBoundedPartialQuotients M))
    (jarnikSet_inter_hasBoundedPartialQuotients_eq_empty hα)

/-- Every bounded-digit RCF set has Hausdorff dimension at most `1`. -/
theorem dimH_rcfBoundedDigitsSet_le_one (M : ℕ) : dimH (rcfBoundedDigitsSet M) ≤ 1 :=
  Dynamics.dimH_le_one _

/-! #### Block-Concatenation Coding, Tail-Measure Sum Bounds, and Mass Distribution -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (g : ι → ℝ) (r : ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∏ i ∈ s, g i) ^ r = ∏ i ∈ s, g i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hg a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- `1`-indexed continued-fraction digit sequence from a finite word `w : Fin k → Fin M`. -/
private def wordDigits {M k : ℕ} (w : Fin k → Fin M) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ k then (w ⟨j - 1, by omega⟩).val + 1 else 1

private lemma one_le_wordDigits {M k : ℕ} (w : Fin k → Fin M) (j : ℕ) :
    1 ≤ wordDigits w j := by
  dsimp only [wordDigits]
  split_ifs <;> omega

/-- Concatenation of `K`-blocks `α : ℕ → Fin K → Fin M` into a `1`-indexed digit sequence. -/
private def concatBlocks {M K : ℕ} (hK : 0 < K) (α : ℕ → Fin K → Fin M) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (α (j / K) ⟨j % K, Nat.mod_lt j hK⟩).val + 1

private lemma one_le_concatBlocks {M K : ℕ} (hK : 0 < K) (α : ℕ → Fin K → Fin M) {i : ℕ}
    (hi : 1 ≤ i) : 1 ≤ concatBlocks hK α i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  dsimp only [concatBlocks]; omega

private lemma concatBlocks_le {M K : ℕ} (hK : 0 < K) (α : ℕ → Fin K → Fin M) {i : ℕ}
    (hi : 1 ≤ i) : concatBlocks hK α i ≤ M := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  dsimp only [concatBlocks]
  exact Nat.succ_le_of_lt (α (j / K) ⟨j % K, Nat.mod_lt j hK⟩).isLt

private lemma concatBlocks_shift_eq_wordDigits {M K : ℕ} (hK : 0 < K) (α : ℕ → Fin K → Fin M)
    (m j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    concatBlocks hK α (m * K + j) = wordDigits (α m) j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  have hr : r < K := by omega
  have hdiv : (m * K + r) / K = m := by
    rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (m * K + r) % K = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [show m * K + (r + 1) = (m * K + r) + 1 by omega]
  simp only [concatBlocks, wordDigits, Nat.le_add_left, hjK, and_self, ↓reduceDIte,
    Nat.add_sub_cancel, hdiv, hmod]

/-- Finite-prefix digit extension of `m` blocks `v : Fin m → Fin K → Fin M`. -/
private def prefixBlocks {M K m : ℕ} (hK : 0 < K) (v : Fin m → Fin K → Fin M) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ m * K then
    (v ⟨(j - 1) / K, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      ⟨(j - 1) % K, Nat.mod_lt _ hK⟩).val + 1
  else 1

private lemma one_le_prefixBlocks {M K m : ℕ} (hK : 0 < K) (v : Fin m → Fin K → Fin M) (j : ℕ) :
    1 ≤ prefixBlocks hK v j := by
  dsimp only [prefixBlocks]
  split_ifs <;> omega

private lemma prefixBlocks_eq_concatBlocks {M K m : ℕ} (hK : 0 < K) (v : Fin m → Fin K → Fin M)
    {α : ℕ → Fin K → Fin M} (hα : ∀ t : Fin m, α t.val = v t) {j : ℕ} (hj1 : 1 ≤ j)
    (hjm : j ≤ m * K) :
    prefixBlocks hK v j = concatBlocks hK α j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  have hdiv : r / K < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  simp only [prefixBlocks, concatBlocks, hj1, hjm, and_self, ↓reduceDIte, Nat.add_sub_cancel]
  rw [hα ⟨r / K, hdiv⟩]

/-- Total Lebesgue measure of level-`k` cylinders with digits in `{1, ..., M}` is at least
`(1 - 2 / (M + 2)) ^ k`. -/
private lemma one_sub_two_div_pow_le_sum_diam_wordDigits (M : ℕ) (hM : 1 ≤ M) :
    ∀ k : ℕ, (1 - 2 / ((M : ℝ) + 2)) ^ k ≤
      ∑ w : Fin k → Fin M, Metric.diam (cylinder (wordDigits w) k)
  | 0 => by
    have huniq : ∀ w : Fin 0 → Fin M, w = Fin.elim0 := fun w ↦ funext fun i ↦ Fin.elim0 i
    rw [pow_zero, Fintype.sum_eq_single Fin.elim0 (fun w hw ↦ absurd (huniq w) hw),
      diam_cylinder fun j h1 h2 ↦ by omega]
    simp
  | k + 1 => by
    let e : (Fin k → Fin M) × Fin M ≃ (Fin (k + 1) → Fin M) :=
      { toFun := fun p i ↦ if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2
        invFun := fun w ↦ (fun i ↦ w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, w ⟨k, Nat.lt_succ_self k⟩)
        left_inv := fun ⟨v, d⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt]) (by simp)
        right_inv := fun w ↦ by
          ext i
          by_cases h : i.val < k
          · simp [h]
          · have hik : i.val = k := by omega
            simp only [h, ↓reduceDIte]
            exact congrArg (fun x : Fin M ↦ x.val) (congrArg w (Fin.ext hik.symm)) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ v : Fin k → Fin M,
        (1 - 2 / ((M : ℝ) + 2)) * Metric.diam (cylinder (wordDigits v) k) ≤
          ∑ d : Fin M, Metric.diam (cylinder (wordDigits (e (v, d))) (k + 1)) := by
      intro v
      set a := wordDigits v
      have ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j := fun j _ _ ↦ one_le_wordDigits v j
      have had : ∀ (d : Fin M) (j : ℕ), 1 ≤ j → j ≤ k + 1 →
          1 ≤ Function.update a (k + 1) (d.val + 1) j := fun d j _ _ ↦ by
        by_cases hj : j = k + 1
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact one_le_wordDigits v j
      have hcongr : ∀ d : Fin M,
          cylinder (wordDigits (e (v, d))) (k + 1) =
            cylinder (Function.update a (k + 1) (d.val + 1)) (k + 1) := fun d ↦
        cylinder_congr fun j hj1 hjk ↦ by
          by_cases hjk' : j ≤ k
          · have hlt : j - 1 < k := by omega
            have hne : j ≠ k + 1 := by omega
            rw [Function.update_of_ne hne]
            dsimp only [wordDigits, a, e, Equiv.coe_fn_mk]
            simp only [hj1, hjk, hjk', and_self, ↓reduceDIte, hlt]
          · have hjeq : j = k + 1 := by omega
            subst hjeq
            dsimp only [wordDigits, e, Equiv.coe_fn_mk]
            simp only [Nat.le_add_left, le_rfl, and_self, ↓reduceDIte, Nat.add_sub_cancel,
              lt_irrefl, Function.update_self]
      set U₁ : Set ℝ := ⋃ d : Fin M, cylinder (Function.update a (k + 1) (d.val + 1)) (k + 1)
      set U₂ : Set ℝ := cylinderTailUnion a k (M + 1)
      have hsum_vol : (∑ d : Fin M, Metric.diam (cylinder (wordDigits (e (v, d))) (k + 1))) =
          (volume U₁).toReal := by
        have hpw : Pairwise (Disjoint on fun d : Fin M ↦
            cylinder (Function.update a (k + 1) (d.val + 1)) (k + 1)) := fun d₁ d₂ hne ↦
          pairwise_disjoint_cylinder_update ha (by omega : 1 ≤ d₁.val + 1)
            (by omega : 1 ≤ d₂.val + 1) (fun heq ↦ hne (Fin.ext (by omega)))
        rw [measure_iUnion hpw (fun d ↦ measurableSet_cylinder _ _), tsum_fintype,
          ENNReal.toReal_sum fun d _ ↦ by rw [volume_cylinder (had d)]; exact ENNReal.ofReal_ne_top]
        exact Finset.sum_congr rfl fun d _ ↦ by
          rw [hcongr d, diam_cylinder (had d), toReal_volume_cylinder (had d)]
      have hunion : U₁ ∪ U₂ = cylinderTailUnion a k 1 := by
        ext x
        simp only [U₁, U₂, cylinderTailUnion_def, mem_union, mem_iUnion, exists_prop]
        constructor
        · rintro (⟨d, hd⟩ | ⟨m, hm, hxm⟩)
          · exact ⟨d.val + 1, by omega, hd⟩
          · exact ⟨m, by omega, hxm⟩
        · rintro ⟨m, hm1, hxm⟩
          rcases le_or_gt m M with hmM | hmM
          · exact Or.inl ⟨⟨m - 1, by omega⟩, by simpa [show m - 1 + 1 = m by omega] using hxm⟩
          · exact Or.inr ⟨m, by omega, hxm⟩
      have hdisj : Disjoint U₁ U₂ := by
        rw [disjoint_left]
        intro x hx₁ hx₂
        simp only [U₁, mem_iUnion] at hx₁
        simp only [U₂, cylinderTailUnion_def, mem_iUnion, exists_prop] at hx₂
        obtain ⟨d, hd⟩ := hx₁
        obtain ⟨m, hm, hxm⟩ := hx₂
        exact Set.disjoint_left.mp (pairwise_disjoint_cylinder_update ha
          (by omega : 1 ≤ d.val + 1) (by omega : 1 ≤ m) (by omega)) hd hxm
      have hvol_eq : volume U₁ + volume U₂ = volume (cylinder a k) := by
        rw [← measure_union hdisj (measurableSet_cylinderTailUnion a k (M + 1)), hunion,
          volume_cylinderTailUnion_one ha]
      have hfin₁ : volume U₁ ≠ ⊤ := by
        have hle : volume U₁ ≤ volume (cylinder a k) := by rw [← hvol_eq]; exact le_self_add
        exact ne_top_of_le_ne_top (by rw [volume_cylinder ha]; exact ENNReal.ofReal_ne_top) hle
      have hfin₂ : volume U₂ ≠ ⊤ := by
        rw [volume_cylinderTailUnion ha (by omega)]; exact ENNReal.ofReal_ne_top
      have htoReal : (volume U₁).toReal + (volume U₂).toReal = (volume (cylinder a k)).toReal := by
        rw [← ENNReal.toReal_add hfin₁ hfin₂, hvol_eq]
      have htail : (volume U₂).toReal ≤ (2 / ((M : ℝ) + 2)) * (volume (cylinder a k)).toReal := by
        rw [toReal_volume_cylinderTailUnion_eq_mul ha (by omega)]
        have hrat := (tail_ratio_bounds ha (M := M + 1) (by omega)).2
        rw [show ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 2 by push_cast; ring] at hrat
        exact mul_le_mul_of_nonneg_right hrat ENNReal.toReal_nonneg
      rw [hsum_vol]
      rw [toReal_volume_cylinder ha, ← diam_cylinder ha] at htoReal htail
      linarith
    have hcoeff_nonneg : 0 ≤ 1 - 2 / ((M : ℝ) + 2) := by
      have : (2 : ℝ) / ((M : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    calc (1 - 2 / ((M : ℝ) + 2)) ^ (k + 1)
        = (1 - 2 / ((M : ℝ) + 2)) * (1 - 2 / ((M : ℝ) + 2)) ^ k := by ring
      _ ≤ (1 - 2 / ((M : ℝ) + 2)) *
            ∑ v : Fin k → Fin M, Metric.diam (cylinder (wordDigits v) k) :=
          mul_le_mul_of_nonneg_left (one_sub_two_div_pow_le_sum_diam_wordDigits M hM k)
            hcoeff_nonneg
      _ = ∑ v : Fin k → Fin M,
            (1 - 2 / ((M : ℝ) + 2)) * Metric.diam (cylinder (wordDigits v) k) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ v : Fin k → Fin M,
            ∑ d : Fin M, Metric.diam (cylinder (wordDigits (e (v, d))) (k + 1)) :=
          Finset.sum_le_sum fun v _ ↦ hinner v

/-- One-block diameter step lower bound:
`(1 / 8) * |I_{mK}(α)| * |I_K(α m)| ≤ |I_{(m+1)K}(α)|`. -/
private lemma one_div_eight_mul_diam_le_diam_block_succ {M K : ℕ} (hK : 0 < K)
    (α : ℕ → Fin K → Fin M) (m : ℕ) :
    (1 / 8 : ℝ) * Metric.diam (cylinder (concatBlocks hK α) (m * K)) *
        Metric.diam (cylinder (wordDigits (α m)) K) ≤
      Metric.diam (cylinder (concatBlocks hK α) ((m + 1) * K)) := by
  set a := concatBlocks hK α
  have ha : ∀ j, 1 ≤ j → 1 ≤ a j := fun j hj ↦ one_le_concatBlocks hK α hj
  have haw : ∀ j, 1 ≤ j → j ≤ K → 1 ≤ wordDigits (α m) j := fun j _ _ ↦ one_le_wordDigits _ j
  have hmul : cfDenSeq a ((m + 1) * K) ≤
      2 * (cfDenSeq a (m * K) * cfDenSeq (wordDigits (α m)) K) := by
    have hshift : cfDenSeq (fun i ↦ a (m * K + i)) K = cfDenSeq (wordDigits (α m)) K :=
      cfDenSeq_congr fun j hj1 hjK ↦ concatBlocks_shift_eq_wordDigits hK α m j hj1 hjK
    rw [show (m + 1) * K = m * K + K by ring, ← hshift]
    exact cfDenSeq_add_le_two_mul fun j hj _ ↦ ha j hj
  have hq1 : (0 : ℝ) < cfDenSeq a (m * K) :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ ha j hj)
  have hq2 : (0 : ℝ) < cfDenSeq (wordDigits (α m)) K := Nat.cast_pos.mpr (cfDenSeq_pos haw)
  have hq3 : (0 : ℝ) < cfDenSeq a ((m + 1) * K) :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ ha j hj)
  have hsq : 2 * (cfDenSeq a ((m + 1) * K) : ℝ) ^ 2 ≤
      8 * ((cfDenSeq a (m * K) : ℝ) ^ 2 * (cfDenSeq (wordDigits (α m)) K : ℝ) ^ 2) := by
    have hmulR : (cfDenSeq a ((m + 1) * K) : ℝ) ≤
        2 * ((cfDenSeq a (m * K) : ℝ) * (cfDenSeq (wordDigits (α m)) K : ℝ)) := by
      exact_mod_cast hmul
    nlinarith [sq_nonneg (cfDenSeq a ((m + 1) * K) : ℝ)]
  have hd1 := diam_cylinder_le_one_div_sq (a := a) (n := m * K) fun j hj _ ↦ ha j hj
  have hd2 := diam_cylinder_le_one_div_sq haw
  have hd3 := one_div_two_mul_sq_le_diam_cylinder (a := a) (n := (m + 1) * K) fun j hj _ ↦ ha j hj
  calc (1 / 8 : ℝ) * Metric.diam (cylinder a (m * K)) * Metric.diam (cylinder (wordDigits (α m)) K)
      ≤ (1 / 8 : ℝ) * (1 / (cfDenSeq a (m * K) : ℝ) ^ 2) *
          (1 / (cfDenSeq (wordDigits (α m)) K : ℝ) ^ 2) := by gcongr
    _ = 1 / (8 * ((cfDenSeq a (m * K) : ℝ) ^ 2 * (cfDenSeq (wordDigits (α m)) K : ℝ) ^ 2)) := by
        field_simp
    _ ≤ 1 / (2 * (cfDenSeq a ((m + 1) * K) : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hsq
    _ ≤ Metric.diam (cylinder a ((m + 1) * K)) := hd3

private lemma prod_block_diam_le_eight_pow_mul {M K : ℕ} (hK : 0 < K) (α : ℕ → Fin K → Fin M)
    (m : ℕ) :
    (∏ t ∈ Finset.range m, Metric.diam (cylinder (wordDigits (α t)) K)) ≤
      (8 : ℝ) ^ m * Metric.diam (cylinder (concatBlocks hK α) (m * K)) := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero, pow_zero, one_mul, zero_mul,
      diam_cylinder fun j h1 h2 ↦ by omega]
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hstep := one_div_eight_mul_diam_le_diam_block_succ hK α k
    calc (∏ t ∈ Finset.range k, Metric.diam (cylinder (wordDigits (α t)) K)) *
          Metric.diam (cylinder (wordDigits (α k)) K)
        ≤ (8 : ℝ) ^ k * Metric.diam (cylinder (concatBlocks hK α) (k * K)) *
            Metric.diam (cylinder (wordDigits (α k)) K) :=
          mul_le_mul_of_nonneg_right ih Metric.diam_nonneg
      _ = (8 : ℝ) ^ (k + 1) *
            ((1 / 8 : ℝ) * Metric.diam (cylinder (concatBlocks hK α) (k * K)) *
              Metric.diam (cylinder (wordDigits (α k)) K)) := by rw [pow_succ]; ring
      _ ≤ (8 : ℝ) ^ (k + 1) * Metric.diam (cylinder (concatBlocks hK α) ((k + 1) * K)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)

private lemma diam_concatBlocks_le_quarter_pow {M K : ℕ} (hK : 3 ≤ K) (α : ℕ → Fin K → Fin M)
    (m : ℕ) :
    Metric.diam (cylinder (concatBlocks (by omega : 0 < K) α) (m * K)) ≤ (1 / 4 : ℝ) ^ m := by
  set a := concatBlocks (by omega : 0 < K) α
  have ha : ∀ j, 1 ≤ j → 1 ≤ a j := fun j hj ↦ one_le_concatBlocks (by omega) α hj
  rcases m with _ | k
  · rw [zero_mul, pow_zero, diam_cylinder fun j h1 h2 ↦ by omega]
    simp
  · have hm : k + 1 ≤ ((k + 1) * K - 1) / 2 := by
      have : 2 * (k + 1) + 1 ≤ (k + 1) * K := by nlinarith
      omega
    have hpow : 2 ^ (k + 1) ≤ cfDenSeq a ((k + 1) * K) :=
      (Nat.pow_le_pow_right (by omega) hm).trans
        (two_pow_div_two_le_cfDenSeq fun j hj _ ↦ ha j hj)
    have hsq : ((4 : ℝ) ^ (k + 1)) ≤ (cfDenSeq a ((k + 1) * K) : ℝ) ^ 2 := by
      have hpowR : (2 : ℝ) ^ (k + 1) ≤ cfDenSeq a ((k + 1) * K) := by exact_mod_cast hpow
      rw [show (4 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ (k + 1)) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) hpowR 2
    calc Metric.diam (cylinder a ((k + 1) * K))
        ≤ 1 / (cfDenSeq a ((k + 1) * K) : ℝ) ^ 2 :=
          diam_cylinder_le_one_div_sq fun j hj _ ↦ ha j hj
      _ ≤ 1 / (4 : ℝ) ^ (k + 1) := one_div_le_one_div_of_le (by positivity) hsq
      _ = (1 / 4 : ℝ) ^ (k + 1) := by rw [one_div_pow]

private lemma wordDigits_diam_pos {M K : ℕ} (w : Fin K → Fin M) :
    0 < Metric.diam (cylinder (wordDigits w) K) := by
  have hw : ∀ j, 1 ≤ j → j ≤ K → 1 ≤ wordDigits w j := fun j _ _ ↦ one_le_wordDigits w j
  rw [diam_cylinder hw]
  have hq : (0 : ℝ) < cfDenSeq (wordDigits w) K := Nat.cast_pos.mpr (cfDenSeq_pos hw)
  have hqp : (0 : ℝ) ≤ cfDenPrev (wordDigits w) K := Nat.cast_nonneg _
  positivity

private lemma block_weight_sum_ge_eight {ε : ℝ} (hε : 0 < ε) {L M : ℕ}
    (hLε : 4 ≤ (2 * (L : ℝ)) * ε) (hM2 : 2 ≤ M) (hM4K : 4 * (2 * L + 1) ≤ M) :
    8 ≤ ∑ w : Fin (2 * L + 1) → Fin M,
      Metric.diam (cylinder (wordDigits w) (2 * L + 1)) ^ (1 - ε) := by
  set K : ℕ := 2 * L + 1
  have hterm : ∀ w : Fin K → Fin M,
      16 * Metric.diam (cylinder (wordDigits w) K) ≤
        Metric.diam (cylinder (wordDigits w) K) ^ (1 - ε) := fun w ↦ by
    have hw : ∀ j, 1 ≤ j → j ≤ K → 1 ≤ wordDigits w j := fun j _ _ ↦ one_le_wordDigits w j
    have hb : 0 < Metric.diam (cylinder (wordDigits w) K) := wordDigits_diam_pos w
    have hq : 2 ^ L ≤ cfDenSeq (wordDigits w) K := by
      simpa only [K, show (2 * L + 1 - 1) / 2 = L by omega] using two_pow_div_two_le_cfDenSeq hw
    have hsq : (2 : ℝ) ^ (2 * L) ≤ (cfDenSeq (wordDigits w) K : ℝ) ^ 2 := by
      have hqR : (2 : ℝ) ^ L ≤ cfDenSeq (wordDigits w) K := by exact_mod_cast hq
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hqR 2
    have hble : Metric.diam (cylinder (wordDigits w) K) ≤ ((2 : ℝ) ^ (2 * L))⁻¹ := by
      calc Metric.diam (cylinder (wordDigits w) K)
          ≤ 1 / (cfDenSeq (wordDigits w) K : ℝ) ^ 2 := diam_cylinder_le_one_div_sq hw
        _ ≤ 1 / (2 : ℝ) ^ (2 * L) := one_div_le_one_div_of_le (by positivity) hsq
        _ = ((2 : ℝ) ^ (2 * L))⁻¹ := one_div _
    have hinv : (2 : ℝ) ^ (2 * L) ≤ (Metric.diam (cylinder (wordDigits w) K))⁻¹ :=
      (le_inv_comm₀ (by positivity) hb).mpr hble
    have hpow : (16 : ℝ) ≤ (Metric.diam (cylinder (wordDigits w) K))⁻¹ ^ ε := by
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2 * (L : ℝ)) * ε) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hLε
        _ = ((2 : ℝ) ^ (2 * L)) ^ ε := by
            rw [← Real.rpow_natCast (2 : ℝ) (2 * L), ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
        _ ≤ (Metric.diam (cylinder (wordDigits w) K))⁻¹ ^ ε :=
            Real.rpow_le_rpow (by positivity) hinv hε.le
    calc 16 * Metric.diam (cylinder (wordDigits w) K)
        ≤ (Metric.diam (cylinder (wordDigits w) K))⁻¹ ^ ε *
            Metric.diam (cylinder (wordDigits w) K) := mul_le_mul_of_nonneg_right hpow hb.le
      _ = Metric.diam (cylinder (wordDigits w) K) ^ (-ε) *
            Metric.diam (cylinder (wordDigits w) K) ^ (1 : ℝ) := by
          rw [Real.inv_rpow hb.le, Real.rpow_neg hb.le, Real.rpow_one]
      _ = Metric.diam (cylinder (wordDigits w) K) ^ (1 - ε) := by
          rw [← Real.rpow_add hb]; congr 1; ring
  have hsum_len : (1 / 2 : ℝ) ≤ ∑ w : Fin K → Fin M, Metric.diam (cylinder (wordDigits w) K) := by
    have hbern : (1 / 2 : ℝ) ≤ (1 - 2 / ((M : ℝ) + 2)) ^ K := by
      have hx1 : (-2 : ℝ) ≤ -(2 / ((M : ℝ) + 2)) := by
        have : 2 / ((M : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hstep := one_add_mul_le_pow hx1 K
      have h4K : (4 : ℝ) * K ≤ M := by exact_mod_cast hM4K
      have hfrac : (K : ℝ) * (2 / ((M : ℝ) + 2)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith
      have hsub : 1 + (K : ℝ) * (-(2 / ((M : ℝ) + 2))) ≤ (1 - 2 / ((M : ℝ) + 2)) ^ K := by
        simpa only [sub_eq_add_neg] using hstep
      linarith
    exact hbern.trans (one_sub_two_div_pow_le_sum_diam_wordDigits M (by omega) K)
  calc (8 : ℝ) = 16 * (1 / 2) := by norm_num
    _ ≤ 16 * ∑ w : Fin K → Fin M, Metric.diam (cylinder (wordDigits w) K) :=
        mul_le_mul_of_nonneg_left hsum_len (by norm_num)
    _ = ∑ w : Fin K → Fin M, 16 * Metric.diam (cylinder (wordDigits w) K) := Finset.mul_sum _ _ _
    _ ≤ ∑ w : Fin K → Fin M, Metric.diam (cylinder (wordDigits w) K) ^ (1 - ε) :=
        Finset.sum_le_sum fun w _ ↦ hterm w

private lemma block_eval_props {M K : ℕ} (hK3 : 3 ≤ K) :
    let f : (ℕ → Fin K → Fin M) → ℝ := fun α ↦ infEvalInt 0 (concatBlocks (by omega) α)
    Set.range f ⊆ rcfBoundedDigitsSet M ∧ Continuous f ∧ Function.Injective f := by
  have hKpos : 0 < K := by omega
  let f : (ℕ → Fin K → Fin M) → ℝ := fun α ↦ infEvalInt 0 (concatBlocks hKpos α)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨α, rfl⟩
    have ha : ∀ i, 1 ≤ i → 1 ≤ concatBlocks hKpos α i := fun i hi ↦ one_le_concatBlocks hKpos α hi
    refine ⟨⟨infEvalInt_zero_pos ha, infEvalInt_zero_lt_one ha⟩, irrational_infEvalInt 0 ha,
      fun n hn ↦ ?_⟩
    rw [cfDigit_infEvalInt_zero ha hn]
    exact concatBlocks_le hKpos α hn
  · refine Dynamics.continuous_of_dist_le_mul_pow (L₀ := 1) (r := 1 / 4) (by norm_num)
      (by norm_num) fun α β m hagree ↦ ?_
    have haα : ∀ i, 1 ≤ i → 1 ≤ concatBlocks hKpos α i := fun i hi ↦ one_le_concatBlocks hKpos α hi
    have haβ : ∀ i, 1 ≤ i → 1 ≤ concatBlocks hKpos β i := fun i hi ↦ one_le_concatBlocks hKpos β hi
    have hcongr : closedCylinder (concatBlocks hKpos β) (m * K) =
        closedCylinder (concatBlocks hKpos α) (m * K) := by
      refine closedCylinder_congr fun j hj1 hjm ↦ ?_
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      have hdiv : r / K < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      simp only [concatBlocks, hagree (r / K) hdiv]
    have hα_mem := infEvalInt_zero_mem_closedCylinder haα (m * K)
    have hβ_mem : f β ∈ closedCylinder (concatBlocks hKpos α) (m * K) :=
      hcongr ▸ infEvalInt_zero_mem_closedCylinder haβ (m * K)
    calc dist (f α) (f β)
        ≤ Metric.diam (closedCylinder (concatBlocks hKpos α) (m * K)) :=
          Metric.dist_le_diam_of_mem (isCompact_closedCylinder _ _).isBounded hα_mem hβ_mem
      _ = Metric.diam (cylinder (concatBlocks hKpos α) (m * K)) := by
          rw [diam_closedCylinder fun j hj _ ↦ haα j hj, diam_cylinder fun j hj _ ↦ haα j hj]
      _ ≤ 1 * (1 / 4 : ℝ) ^ m := by
          rw [one_mul]; exact diam_concatBlocks_le_quarter_pow hK3 α m
  · intro α β hαβ
    have haα : ∀ i, 1 ≤ i → 1 ≤ concatBlocks hKpos α i := fun i hi ↦ one_le_concatBlocks hKpos α hi
    have haβ : ∀ i, 1 ≤ i → 1 ≤ concatBlocks hKpos β i := fun i hi ↦ one_le_concatBlocks hKpos β hi
    ext t r
    have hdig : cfDigit (f α) (t * K + r.val + 1) = cfDigit (f β) (t * K + r.val + 1) :=
      congrArg (fun y ↦ cfDigit y (t * K + r.val + 1)) hαβ
    rw [cfDigit_infEvalInt_zero haα (by omega), cfDigit_infEvalInt_zero haβ (by omega)] at hdig
    have hdiv : (t * K + r.val) / K = t := by
      rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hmod : (t * K + r.val) % K = r.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    simp only [concatBlocks, hdiv, hmod, Fin.eta] at hdig
    omega

private lemma block_cutset_disjoint {M K Mmax : ℕ} (hKpos : 0 < K) {r : ℝ}
    (S : Finset (Σ m : Fin (Mmax + 1), (Fin m.val → Fin K → Fin M)))
    (hS : ∀ p ∈ S,
      Metric.diam (cylinder (prefixBlocks hKpos p.2) (p.1.val * K)) < r ∧
        ∀ j : ℕ, j < p.1.val →
          r ≤ Metric.diam (cylinder (prefixBlocks hKpos p.2) (j * K))) :
    Set.Pairwise (S : Set (Σ m : Fin (Mmax + 1), (Fin m.val → Fin K → Fin M)))
      (Disjoint on fun p ↦ openCylinder (prefixBlocks hKpos p.2) (p.1.val * K)) := by
  have hsym : ∀ p₁ p₂ : Σ m : Fin (Mmax + 1), (Fin m.val → Fin K → Fin M),
      p₁ ∈ S → p₂ ∈ S → p₁ ≠ p₂ → p₁.1.val ≤ p₂.1.val →
      Disjoint (openCylinder (prefixBlocks hKpos p₁.2) (p₁.1.val * K))
        (openCylinder (prefixBlocks hKpos p₂.2) (p₂.1.val * K)) := by
    intro p₁ p₂ hp₁ hp₂ hne hle
    have hS₁ := hS p₁ hp₁
    have hS₂ := hS p₂ hp₂
    have hdiff_block :
        ∃ t : Fin p₁.1.val, p₁.2 t ≠ p₂.2 ⟨t.val, lt_of_lt_of_le t.isLt hle⟩ := by
      by_contra hsame
      push Not at hsame
      rcases hle.eq_or_lt with heq | hlt
      · apply hne
        cases p₁ with
        | mk m₁ v₁ =>
          cases p₂ with
          | mk m₂ v₂ =>
            have hm : m₁ = m₂ := Fin.ext heq
            subst hm
            congr 1; funext t; exact hsame t
      · have hcongr : cylinder (prefixBlocks hKpos p₁.2) (p₁.1.val * K) =
            cylinder (prefixBlocks hKpos p₂.2) (p₁.1.val * K) := by
          refine cylinder_congr fun j hj1 hjm ↦ ?_
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
          have hdiv₁ : i / K < p₁.1.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          simp only [prefixBlocks, hj1, hjm,
            show i + 1 ≤ p₂.1.val * K from hjm.trans (Nat.mul_le_mul_right K hle),
            and_self, ↓reduceDIte, Nat.add_sub_cancel]
          rw [hsame ⟨i / K, hdiv₁⟩]
        have hge := hS₂.2 p₁.1.val hlt
        rw [← hcongr] at hge
        exact not_le_of_gt hS₁.1 hge
    obtain ⟨t, ht⟩ := hdiff_block
    have hdiff_pos :
        ∃ r₀ : Fin K, p₁.2 t r₀ ≠ p₂.2 ⟨t.val, lt_of_lt_of_le t.isLt hle⟩ r₀ := by
      by_contra hall
      push Not at hall
      exact ht (funext hall)
    obtain ⟨r₀, hr₀⟩ := hdiff_pos
    have hle₁ : t.val * K + r₀.val + 1 ≤ p₁.1.val * K := by
      have : (t.val + 1) * K ≤ p₁.1.val * K := Nat.mul_le_mul_right K t.isLt
      nlinarith [r₀.isLt]
    have hidx_ne : prefixBlocks hKpos p₁.2 (t.val * K + r₀.val + 1) ≠
        prefixBlocks hKpos p₂.2 (t.val * K + r₀.val + 1) := by
      have hle₂ : t.val * K + r₀.val + 1 ≤ p₂.1.val * K :=
        hle₁.trans (Nat.mul_le_mul_right K hle)
      have hdiv : (t.val * K + r₀.val) / K = t.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt r₀.isLt, Nat.add_zero]
      have hmod : (t.val * K + r₀.val) % K = r₀.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r₀.isLt]
      simp only [prefixBlocks, Nat.le_add_left, hle₁, hle₂, and_self, ↓reduceDIte,
        Nat.add_sub_cancel, hdiv, hmod, Fin.eta]
      intro heq
      exact hr₀ (Fin.ext (by omega))
    have hdisj_same : Disjoint (openCylinder (prefixBlocks hKpos p₁.2) (p₁.1.val * K))
        (openCylinder (prefixBlocks hKpos p₂.2) (p₁.1.val * K)) :=
      disjoint_openCylinder_of_exists_ne (fun j _ _ ↦ one_le_prefixBlocks hKpos _ j)
        (fun j _ _ ↦ one_le_prefixBlocks hKpos _ j)
        ⟨t.val * K + r₀.val + 1, by omega, hle₁, hidx_ne⟩
    exact hdisj_same.mono_right (openCylinder_mono_subset (Nat.mul_le_mul_right K hle)
      fun j _ _ ↦ one_le_prefixBlocks hKpos _ j)
  intro p₁ hp₁ p₂ hp₂ hne
  rcases le_total p₁.1.val p₂.1.val with hle | hle
  · exact hsym p₁ p₂ hp₁ hp₂ hne hle
  · exact (hsym p₂ p₁ hp₂ hp₁ hne.symm hle).symm

private lemma block_cutset_card_le {M K Mmax : ℕ} [NeZero M] (hKpos : 0 < K) {r : ℝ}
    (hr_pos : 0 < r) {V : Set ℝ} (hV_bdd : Bornology.IsBounded V) (hV_diam : Metric.diam V = r)
    {α₀ : ℕ → Fin K → Fin M} (hα₀ : infEvalInt 0 (concatBlocks hKpos α₀) ∈ V)
    (S : Finset (Σ m : Fin (Mmax + 1), (Fin m.val → Fin K → Fin M)))
    (hdisj : Set.Pairwise (S : Set (Σ m : Fin (Mmax + 1), (Fin m.val → Fin K → Fin M)))
      (Disjoint on fun p ↦ openCylinder (prefixBlocks hKpos p.2) (p.1.val * K)))
    (hS : ∀ p ∈ S,
      1 ≤ p.1.val ∧
        Metric.diam (cylinder (prefixBlocks hKpos p.2) (p.1.val * K)) < r ∧
        (∀ j : ℕ, j < p.1.val →
          r ≤ Metric.diam (cylinder (prefixBlocks hKpos p.2) (j * K))) ∧
        (∃ α : ℕ → Fin K → Fin M,
          infEvalInt 0 (concatBlocks hKpos α) ∈ V ∧ ∀ t : Fin p.1.val, α t.val = p.2 t)) :
    let minBL : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun w : Fin K → Fin M ↦ Metric.diam (cylinder (wordDigits w) K)
    (S.card : ℝ) ≤ 4 / ((1 / 8 : ℝ) * minBL) := by
  let B := Fin K → Fin M
  let blockLen : B → ℝ := fun w ↦ Metric.diam (cylinder (wordDigits w) K)
  let minBL : ℝ := Finset.univ.inf' Finset.univ_nonempty blockLen
  have hminBL_pos : 0 < minBL :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ wordDigits_diam_pos w
  let c₁ : ℝ := (1 / 8 : ℝ) * minBL
  have hc₁_pos : 0 < c₁ := by positivity
  let pOpen : (Σ m : Fin (Mmax + 1), (Fin m.val → B)) → Set ℝ :=
    fun p ↦ openCylinder (prefixBlocks hKpos p.2) (p.1.val * K)
  set x₀ : ℝ := infEvalInt 0 (concatBlocks hKpos α₀)
  have hsub_box : ∀ p ∈ S, pOpen p ⊆ Icc (x₀ - 2 * r) (x₀ + 2 * r) := by
    intro p hp y hy
    have hSp := hS p hp
    obtain ⟨α, hαV, hαeq⟩ := hSp.2.2.2
    have hcongr_open : pOpen p = openCylinder (concatBlocks hKpos α) (p.1.val * K) :=
      openCylinder_congr fun j hj1 hjm ↦ prefixBlocks_eq_concatBlocks hKpos p.2 hαeq hj1 hjm
    have hfα_open : infEvalInt 0 (concatBlocks hKpos α) ∈ pOpen p := by
      rw [hcongr_open]
      exact infEvalInt_zero_mem_openCylinder (fun i hi ↦ one_le_concatBlocks hKpos α hi) _
    have hd_y : |y - infEvalInt 0 (concatBlocks hKpos α)| ≤ r := by
      have hb : Bornology.IsBounded (pOpen p) :=
        (isCompact_closedCylinder _ _).isBounded.subset (openCylinder_subset_closedCylinder _ _)
      have h1 : |y - infEvalInt 0 (concatBlocks hKpos α)| ≤ Metric.diam (pOpen p) := by
        simpa only [Real.dist_eq] using Metric.dist_le_diam_of_mem hb hy hfα_open
      have h2 : Metric.diam (pOpen p) =
          Metric.diam (cylinder (prefixBlocks hKpos p.2) (p.1.val * K)) := by
        dsimp only [pOpen]
        rw [diam_openCylinder fun j _ _ ↦ one_le_prefixBlocks hKpos _ j,
          diam_cylinder fun j _ _ ↦ one_le_prefixBlocks hKpos _ j]
      exact h1.trans (h2.trans_le hSp.2.1.le)
    have hd_x₀ : |infEvalInt 0 (concatBlocks hKpos α) - x₀| ≤ r := by
      simpa only [Real.dist_eq, hV_diam] using Metric.dist_le_diam_of_mem hV_bdd hαV hα₀
    have htri : |y - x₀| ≤ 2 * r := by
      calc |y - x₀| = |(y - infEvalInt 0 (concatBlocks hKpos α)) +
              (infEvalInt 0 (concatBlocks hKpos α) - x₀)| := by ring_nf
        _ ≤ |y - infEvalInt 0 (concatBlocks hKpos α)| +
              |infEvalInt 0 (concatBlocks hKpos α) - x₀| := abs_add_le _ _
        _ ≤ r + r := add_le_add hd_y hd_x₀
        _ = 2 * r := by ring
    rw [abs_le] at htri
    exact ⟨by linarith, by linarith⟩
  have hvol_ge : ∀ p ∈ S, ENNReal.ofReal (c₁ * r) ≤ volume (pOpen p) := by
    intro p hp
    have hSp := hS p hp
    obtain ⟨α, _, hαeq⟩ := hSp.2.2.2
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hSp.1
    have hcongr_k : cylinder (prefixBlocks hKpos p.2) (k * K) =
        cylinder (concatBlocks hKpos α) (k * K) :=
      cylinder_congr fun j hj1 hjk ↦
        prefixBlocks_eq_concatBlocks hKpos p.2 hαeq hj1 (hjk.trans (by nlinarith))
    have hcongr_m : cylinder (prefixBlocks hKpos p.2) (p.1.val * K) =
        cylinder (concatBlocks hKpos α) ((k + 1) * K) := by
      rw [← hk]
      exact cylinder_congr fun j hj1 hjm ↦ prefixBlocks_eq_concatBlocks hKpos p.2 hαeq hj1 hjm
    have hr_le_k : r ≤ Metric.diam (cylinder (concatBlocks hKpos α) (k * K)) := by
      rw [← hcongr_k]
      exact hSp.2.2.1 k (by omega)
    have hmin_le : minBL ≤ blockLen (α k) := Finset.inf'_le blockLen (Finset.mem_univ (α k))
    have hd_ge : c₁ * r ≤ Metric.diam (cylinder (prefixBlocks hKpos p.2) (p.1.val * K)) := by
      rw [hcongr_m]
      calc c₁ * r = (1 / 8 : ℝ) * r * minBL := by dsimp only [c₁]; ring
        _ ≤ (1 / 8 : ℝ) * Metric.diam (cylinder (concatBlocks hKpos α) (k * K)) *
              blockLen (α k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le_k (by norm_num)) hmin_le hminBL_pos.le
              (by positivity)
        _ ≤ Metric.diam (cylinder (concatBlocks hKpos α) ((k + 1) * K)) :=
            one_div_eight_mul_diam_le_diam_block_succ hKpos α k
    rw [volume_openCylinder fun j _ _ ↦ one_le_prefixBlocks hKpos _ j,
      ← diam_cylinder fun j _ _ ↦ one_le_prefixBlocks hKpos _ j]
    exact ENNReal.ofReal_le_ofReal hd_ge
  have hvol_sum : ENNReal.ofReal ((S.card : ℝ) * (c₁ * r)) ≤ ENNReal.ofReal (4 * r) := by
    calc ENNReal.ofReal ((S.card : ℝ) * (c₁ * r))
        = (S.card : ℝ≥0∞) * ENNReal.ofReal (c₁ * r) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _ ∈ S, ENNReal.ofReal (c₁ * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, volume (pOpen p) := Finset.sum_le_sum hvol_ge
      _ = volume (⋃ p ∈ S, pOpen p) :=
          (measure_biUnion_finset hdisj fun p _ ↦ measurableSet_openCylinder _ _).symm
      _ ≤ volume (Icc (x₀ - 2 * r) (x₀ + 2 * r)) := measure_mono (Set.iUnion₂_subset hsub_box)
      _ = ENNReal.ofReal (4 * r) := by rw [Real.volume_Icc]; congr 1; ring
  have hreal : (S.card : ℝ) * (c₁ * r) ≤ 4 * r :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_sum
  change (S.card : ℝ) ≤ 4 / c₁
  rw [le_div_iff₀ hc₁_pos]
  nlinarith

/-- Mass-distribution Frostman bound for any Borel measure `ν` on `ℕ → Fin K → Fin M` bounded on
length-`m` block cylinders by `|I_{mK}(α)| ^ s`. -/
private lemma block_measure_map_apply_le {M K : ℕ} [NeZero M] (hK3 : 3 ≤ K) {s : ℝ} (hs0 : 0 < s)
    (ν : Measure (ℕ → Fin K → Fin M))
    (hν_cyl : ∀ (m : ℕ) (α : ℕ → Fin K → Fin M),
      ν (Set.pi (Finset.range m : Set ℕ) fun t ↦ ({α t} : Set (Fin K → Fin M))) ≤
        ENNReal.ofReal (Metric.diam (cylinder (concatBlocks (by omega) α) (m * K)) ^ s))
    {U : Set ℝ} (hU : Metric.ediam U ≤ ENNReal.ofReal (1 / 2)) :
    let hKpos : 0 < K := by omega
    let B := Fin K → Fin M
    let minBL : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun w : B ↦ Metric.diam (cylinder (wordDigits w) K)
    let f : (ℕ → B) → ℝ := fun α ↦ infEvalInt 0 (concatBlocks hKpos α)
    ν.map f U ≤ ENNReal.ofReal (4 / ((1 / 8 : ℝ) * minBL)) * Metric.ediam U ^ s := by
  classical
  have hKpos : 0 < K := by omega
  let B := Fin K → Fin M
  let minBL : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun w : B ↦ Metric.diam (cylinder (wordDigits w) K)
  let c₁ : ℝ := (1 / 8 : ℝ) * minBL
  let f : (ℕ → B) → ℝ := fun α ↦ infEvalInt 0 (concatBlocks hKpos α)
  obtain ⟨_, hf_cont, hf_inj⟩ := block_eval_props (M := M) hK3
  dsimp only
  let V : Set ℝ := closure U
  have hle_V : ν.map f U ≤ ν (f ⁻¹' V) := by
    rw [← Measure.map_apply hf_cont.measurable isClosed_closure.measurableSet]
    exact measure_mono subset_closure
  rcases eq_zero_or_pos (Metric.ediam U) with h0 | hpos
  · have hV0 : Metric.ediam V = 0 := by rw [Metric.ediam_closure, h0]
    have hsub : (f ⁻¹' V).Subsingleton := fun α hα β hβ ↦
      hf_inj (Metric.ediam_eq_zero_iff.mp hV0 hα hβ)
    rcases Set.eq_empty_or_nonempty (f ⁻¹' V) with hemp | ⟨α₀, hα₀⟩
    · rw [hemp, measure_empty] at hle_V
      exact hle_V.trans zero_le
    · have hle_m : ∀ m : ℕ, ν.map f U ≤ ENNReal.ofReal (((1 / 4 : ℝ) ^ m) ^ s) := fun m ↦ by
        calc ν.map f U ≤ ν (f ⁻¹' V) := hle_V
          _ ≤ ν {α₀} := measure_mono (fun α hα ↦ Set.mem_singleton_iff.mpr (hsub hα hα₀))
          _ ≤ ν (Set.pi (Finset.range m : Set ℕ) fun t ↦ ({α₀ t} : Set B)) :=
              measure_mono (Set.singleton_subset_iff.mpr fun _ _ ↦ rfl)
          _ ≤ ENNReal.ofReal (Metric.diam (cylinder (concatBlocks hKpos α₀) (m * K)) ^ s) :=
              hν_cyl m α₀
          _ ≤ ENNReal.ofReal (((1 / 4 : ℝ) ^ m) ^ s) :=
              ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow Metric.diam_nonneg
                (diam_concatBlocks_le_quarter_pow hK3 α₀ m) hs0.le)
      have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((1 / 4 : ℝ) ^ m) ^ s)) atTop (𝓝 0) := by
        have hr0 : Tendsto (fun m : ℕ ↦ ((1 / 4 : ℝ) ^ s) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (Real.rpow_lt_one (by norm_num) (by norm_num) hs0)
        have hrew : ∀ m : ℕ, (((1 / 4 : ℝ) ^ m) ^ s) = ((1 / 4 : ℝ) ^ s) ^ m := fun m ↦ by
          rw [← Real.rpow_natCast (1 / 4 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        simp_rw [hrew]
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr0
      rw [nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Eventually.of_forall hle_m))]
      exact zero_le
  · rcases Set.eq_empty_or_nonempty (f ⁻¹' V) with hemp | ⟨α₀, hα₀⟩
    · rw [hemp, measure_empty] at hle_V
      exact hle_V.trans zero_le
    have hne_top : Metric.ediam U ≠ ⊤ := (hU.trans_lt ENNReal.ofReal_lt_top).ne
    set r : ℝ := (Metric.ediam U).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hpos.ne' hne_top
    have hr_le : r ≤ 1 / 2 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hU
    have hV_diam : Metric.diam V = r := by rw [Metric.diam, Metric.ediam_closure]
    have hV_bdd : Bornology.IsBounded V :=
      Metric.isBounded_iff_ediam_ne_top.mpr (by rw [Metric.ediam_closure]; exact hne_top)
    obtain ⟨Mmax, hMmax⟩ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).eventually (gt_mem_nhds hr_pos)).exists
    let Pref := Σ m : Fin (Mmax + 1), (Fin m.val → B)
    let pDiam : Pref → ℝ := fun p ↦ Metric.diam (cylinder (prefixBlocks hKpos p.2) (p.1.val * K))
    let pSym : Pref → Set (ℕ → B) := fun p ↦
      Set.pi (Finset.range p.1.val : Set ℕ) fun t ↦
        if h : t < p.1.val then ({p.2 ⟨t, h⟩} : Set B) else Set.univ
    let S : Finset Pref := Finset.univ.filter fun p ↦
      1 ≤ p.1.val ∧ pDiam p < r ∧
        (∀ j : ℕ, j < p.1.val →
          r ≤ Metric.diam (cylinder (prefixBlocks hKpos p.2) (j * K))) ∧
        (∃ α ∈ f ⁻¹' V, ∀ t : Fin p.1.val, α t.val = p.2 t)
    have hcov : f ⁻¹' V ⊆ ⋃ p ∈ S, pSym p := by
      intro α hα
      have hex : ∃ m : ℕ, Metric.diam (cylinder (concatBlocks hKpos α) (m * K)) < r :=
        ⟨Mmax, (diam_concatBlocks_le_quarter_pow hK3 α Mmax).trans_lt hMmax⟩
      set m := Nat.find hex
      have hm_lt : Metric.diam (cylinder (concatBlocks hKpos α) (m * K)) < r := Nat.find_spec hex
      have hm_le : m ≤ Mmax := Nat.find_min' hex
        ((diam_concatBlocks_le_quarter_pow hK3 α Mmax).trans_lt hMmax)
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, zero_mul, diam_cylinder fun j h1 h2 ↦ by omega] at hm_lt
        simp only [cfDenSeq_zero, Nat.cast_one, cfDenPrev_zero, Nat.cast_zero, add_zero, mul_one,
          div_one] at hm_lt
        linarith
      let v : Fin m → B := fun t ↦ α t.val
      let p : Pref := ⟨⟨m, by omega⟩, v⟩
      have hcongr_j : ∀ j ≤ m,
          cylinder (prefixBlocks hKpos v) (j * K) = cylinder (concatBlocks hKpos α) (j * K) :=
        fun j hj ↦ cylinder_congr fun i hi1 hij ↦
          prefixBlocks_eq_concatBlocks hKpos v (fun _ ↦ rfl) hi1
            (hij.trans (Nat.mul_le_mul_right K hj))
      have hpS : p ∈ S := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_univ p, hm1, ?_, fun j hj ↦ ?_, ⟨α, hα, fun _ ↦ rfl⟩⟩
        · dsimp only [pDiam, p]; rw [hcongr_j m le_rfl]; exact hm_lt
        · rw [hcongr_j j hj.le]; exact not_lt.mp (Nat.find_min hex hj)
      refine Set.mem_biUnion hpS fun t ht ↦ ?_
      have ht_lt : t < m := Finset.mem_range.mp ht
      simp only [p, ht_lt, ↓reduceDIte, Set.mem_singleton_iff, v]
    have hdisj := block_cutset_disjoint hKpos S fun p hp ↦
      ⟨(Finset.mem_filter.mp hp).2.2.1, (Finset.mem_filter.mp hp).2.2.2.1⟩
    have hcard_le : (S.card : ℝ) ≤ 4 / c₁ :=
      block_cutset_card_le hKpos hr_pos hV_bdd hV_diam hα₀ S hdisj fun p hp ↦
        (Finset.mem_filter.mp hp).2
    have hν_each : ∀ p ∈ S, ν (pSym p) ≤ ENNReal.ofReal (r ^ s) := by
      intro p hp
      have hS := (Finset.mem_filter.mp hp).2
      obtain ⟨α, _, hαeq⟩ := hS.2.2.2
      have hsym_eq : pSym p = Set.pi (Finset.range p.1.val : Set ℕ) fun t ↦ ({α t} : Set B) := by
        ext β
        simp only [pSym, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff]
        refine forall₂_congr fun t ht ↦ ?_
        simp only [ht, ↓reduceDIte, Set.mem_singleton_iff, hαeq ⟨t, ht⟩]
      have hcongr : cylinder (prefixBlocks hKpos p.2) (p.1.val * K) =
          cylinder (concatBlocks hKpos α) (p.1.val * K) :=
        cylinder_congr fun j hj1 hjm ↦ prefixBlocks_eq_concatBlocks hKpos p.2 hαeq hj1 hjm
      rw [hsym_eq]
      refine (hν_cyl p.1.val α).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← hcongr]
      exact Real.rpow_le_rpow Metric.diam_nonneg hS.2.1.le hs0.le
    calc ν.map f U ≤ ν (f ⁻¹' V) := hle_V
      _ ≤ ν (⋃ p ∈ S, pSym p) := measure_mono hcov
      _ ≤ ∑ p ∈ S, ν (pSym p) := measure_biUnion_finset_le S pSym
      _ ≤ ∑ _ ∈ S, ENNReal.ofReal (r ^ s) := Finset.sum_le_sum hν_each
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ s) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (S.card : ℝ) * ENNReal.ofReal (r ^ s) := by rw [ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (4 / c₁) * Metric.ediam U ^ s := by
          rw [← ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_toReal hne_top]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcard_le) zero_le

/-- Quantitative lower bound for Jarník's dimension limit: for every `ε > 0`, there exists `M₀`
such that `ENNReal.ofReal (1 - ε) ≤ dimH (rcfBoundedDigitsSet M)` for all `M ≥ M₀`. -/
theorem exists_ofReal_one_sub_le_dimH_rcfBoundedDigitsSet {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ENNReal.ofReal (1 - ε) ≤ dimH (rcfBoundedDigitsSet M) := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨0, fun M _ ↦ ?_⟩
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact zero_le
  let s : ℝ := 1 - ε
  have hs0 : 0 < s := sub_pos.mpr hε1
  have hs1 : s < 1 := by dsimp only [s]; linarith
  set L : ℕ := max 1 ⌈2 / ε⌉₊
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLε : 4 ≤ (2 * (L : ℝ)) * ε := by
    have hceil : 2 / ε ≤ (L : ℝ) :=
      (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast le_max_right 1 ⌈2 / ε⌉₊)
    have : 2 ≤ (L : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    linarith
  set K : ℕ := 2 * L + 1
  have hK3 : 3 ≤ K := by omega
  have hKpos : 0 < K := by omega
  refine ⟨max 2 (4 * K), fun M hM ↦ ?_⟩
  have hM2 : 2 ≤ M := (le_max_left _ _).trans hM
  have hM4K : 4 * K ≤ M := (le_max_right _ _).trans hM
  have : NeZero M := ⟨by omega⟩
  let B := Fin K → Fin M
  let blockLen : B → ℝ := fun w ↦ Metric.diam (cylinder (wordDigits w) K)
  let Z : ℝ := ∑ w : B, blockLen w ^ s
  have hZ_ge_eight : 8 ≤ Z := block_weight_sum_ge_eight hε hLε hM2 hM4K
  have hZ_pos : 0 < Z := by linarith
  let pB : PMF B := PMF.ofFintype (fun w : B ↦ ENNReal.ofReal (blockLen w ^ s / Z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun w _ ↦ div_nonneg (Real.rpow_nonneg (wordDigits_diam_pos w).le s) hZ_pos.le),
      ← Finset.sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one])
  let ν : Measure (ℕ → B) := Measure.infinitePi fun _ : ℕ ↦ pB.toMeasure
  have hν_cyl : ∀ (m : ℕ) (α : ℕ → B),
      ν (Set.pi (Finset.range m : Set ℕ) fun t ↦ ({α t} : Set B)) ≤
        ENNReal.ofReal (Metric.diam (cylinder (concatBlocks hKpos α) (m * K)) ^ s) := by
    intro m α
    rw [show ν = Measure.infinitePi fun _ : ℕ ↦ pB.toMeasure from rfl,
      Measure.infinitePi_pi _ (fun t _ ↦ MeasurableSet.singleton (α t))]
    have hterm : ∀ t ∈ Finset.range m,
        pB.toMeasure {α t} = ENNReal.ofReal (blockLen (α t) ^ s / Z) := fun t _ ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
      simp [pB]
    rw [Finset.prod_congr rfl hterm,
      ← ENNReal.ofReal_prod_of_nonneg (fun t _ ↦
        div_nonneg (Real.rpow_nonneg (wordDigits_diam_pos (α t)).le s) hZ_pos.le),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      ← finset_prod_rpow _ _ _ (fun t _ ↦ (wordDigits_diam_pos (α t)).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod_le := prod_block_diam_le_eight_pow_mul hKpos α m
    have h8s : ((8 : ℝ) ^ m) ^ s ≤ (8 : ℝ) ^ m := by
      calc ((8 : ℝ) ^ m) ^ s ≤ ((8 : ℝ) ^ m) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hs1.le
        _ = (8 : ℝ) ^ m := Real.rpow_one _
    have hpow_le : (∏ t ∈ Finset.range m, blockLen (α t)) ^ s ≤
        (8 : ℝ) ^ m * Metric.diam (cylinder (concatBlocks hKpos α) (m * K)) ^ s := by
      calc (∏ t ∈ Finset.range m, blockLen (α t)) ^ s
          ≤ ((8 : ℝ) ^ m * Metric.diam (cylinder (concatBlocks hKpos α) (m * K))) ^ s :=
            Real.rpow_le_rpow (Finset.prod_nonneg fun t _ ↦ (wordDigits_diam_pos (α t)).le)
              hprod_le hs0.le
        _ = ((8 : ℝ) ^ m) ^ s * Metric.diam (cylinder (concatBlocks hKpos α) (m * K)) ^ s :=
            Real.mul_rpow (by positivity) Metric.diam_nonneg
        _ ≤ (8 : ℝ) ^ m * Metric.diam (cylinder (concatBlocks hKpos α) (m * K)) ^ s :=
            mul_le_mul_of_nonneg_right h8s (Real.rpow_nonneg Metric.diam_nonneg s)
    have h8Z : (8 : ℝ) ^ m ≤ Z ^ m := pow_le_pow_left₀ (by norm_num) hZ_ge_eight m
    rw [div_le_iff₀ (pow_pos hZ_pos m), mul_comm _ (Z ^ m)]
    exact hpow_le.trans (mul_le_mul_of_nonneg_right h8Z (Real.rpow_nonneg Metric.diam_nonneg s))
  let f : (ℕ → B) → ℝ := fun α ↦ infEvalInt 0 (concatBlocks hKpos α)
  obtain ⟨hf_range, hf_cont, _⟩ := block_eval_props (M := M) hK3
  let μ : Measure ℝ := ν.map f
  have hμS : μ (rcfBoundedDigitsSet M) ≠ 0 := by
    have hcomp : MeasurableSet (Set.range f) := (isCompact_range hf_cont).isClosed.measurableSet
    have h1 : μ (Set.range f) = 1 := by
      rw [Measure.map_apply hf_cont.measurable hcomp, Set.preimage_range, measure_univ]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (h1 ▸ measure_mono hf_range))
  let minBL : ℝ := Finset.univ.inf' Finset.univ_nonempty blockLen
  have hminBL_pos : 0 < minBL :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ wordDigits_diam_pos w
  let C : ℝ≥0 := Real.toNNReal (4 / ((1 / 8 : ℝ) * minBL))
  have hC_ne : C ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  refine Dynamics.le_dimH_of_forall_ediam_le hs0.le μ hμS hC_ne
    (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)) fun U hU ↦ ?_
  have hbound := block_measure_map_apply_le hK3 hs0 ν hν_cyl hU
  simpa only [C, ENNReal.ofReal] using hbound

/-- **Jarník's bounded-digit Hausdorff dimension limit**:
$\lim_{M \to \infty} \dim_{\mathrm{H}}(E_M) = 1$. -/
theorem tendsto_dimH_rcfBoundedDigitsSet_Icc_one :
    Tendsto (fun M : ℕ ↦ dimH (rcfBoundedDigitsSet M)) atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun M ↦
    (dimH_rcfBoundedDigitsSet_le_one M).trans_lt hb⟩
  have ha_ne : a ≠ ⊤ := (ha.trans ENNReal.one_lt_top).ne
  have ha_lt : a.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ha_ne ENNReal.one_ne_top).mpr ha
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  let ε : ℝ := (1 - a.toReal) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨M₀, hM₀⟩ := exists_ofReal_one_sub_le_dimH_rcfBoundedDigitsSet hε
  refine eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩
  have hlt : a < ENNReal.ofReal (1 - ε) := by
    rw [← ENNReal.ofReal_toReal ha_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp only [ε]; linarith)).mpr
      (by dsimp only [ε]; linarith)
  exact hlt.trans_le (hM₀ M hM)

end BoundedDigitsDimension

end Real
