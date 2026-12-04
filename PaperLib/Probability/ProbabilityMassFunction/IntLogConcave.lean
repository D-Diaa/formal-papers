module

public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Probability.Density.Convolution
import PaperLib.Probability.Density.Statulyavichus
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Discrete Log-Concave Probability Mass Functions on the Integers

This module formalizes integer log-concave probability mass functions (`PMF.IsIntLogConcave`) on
`ℤ`, establishing their ratio monotonicity, invariance under negation and integer translation,
Hoggar's convolution closure (`PMF.IsIntLogConcave.addConv` and `PMF.IsIntLogConcave.subConv`),
mode and maximum-probability theory (`PMF.maxProb`, `PMF.rightMode`, `PMF.leftMode`), unimodality
and geometric tail decay, finiteness of all algebraic moments and discrete Shannon entropy, and
the Bobkov–Marsiglietti–Melbourne concentration–variance inequalities relating `p.maxProb` and
`√Var[id; p.toMeasure.map Int.cast]`.

## Main declarations

- `PMF.IsIntLogConcave`: predicate requiring `p.support.OrdConnected` and
  `p (k - 1) * p (k + 1) ≤ p k ^ 2` for all `k : ℤ`.
- `PMF.IsIntLogConcave.mul_succ_le_mul`, `PMF.IsIntLogConcave.addConv`,
  `PMF.IsIntLogConcave.subConv`: cross-ratio monotonicity and Hoggar's convolution closure.
- `PMF.maxProb`, `PMF.rightMode`, `PMF.leftMode`: maximum atom probability and extremal modes
  for any `p : PMF ℤ`, together with unimodality and geometric tail decay for log-concave laws.
- `PMF.IsIntLogConcave.summable_rpow_abs_mul`, `PMF.IsIntLogConcave.memLp_two_id_map_intCast`,
  `PMF.IsIntLogConcave.pmfShannonEntropy_ne_top`: integrability of arbitrary power moments,
  `L²` membership, and finiteness of discrete Shannon entropy.
- `PMF.IsIntLogConcave.one_div_four_mul_stdDev_le_maxProb`,
  `PMF.IsIntLogConcave.maxProb_le_one_div_stdDev`: Bobkov–Marsiglietti–Melbourne two-sided
  maximum-probability vs. standard-deviation bounds.
- `PMF.isIntLogConcave_uniformFinset_Icc`, `PMF.exists_isIntLogConcave_variance_ge_one`,
  `PMF.exists_isIntLogConcave_zero_one`, `PMF.not_isIntLogConcave_uniformFinset_zero_two`:
  canonical uniform interval examples and non-log-concave counterexamples.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory

namespace PMF

/-! ### Private real-series and measure utilities -/

private lemma summable_toReal (p : PMF ℤ) : Summable fun k : ℤ ↦ (p k).toReal :=
  ENNReal.summable_toReal (by simp [p.tsum_coe])

private lemma tsum_toReal_eq_one (p : PMF ℤ) : ∑' k : ℤ, (p k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private lemma toReal_apply_le_one (p : PMF ℤ) (k : ℤ) : (p k).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one k)

private lemma map_neg_apply (p : PMF ℤ) (k : ℤ) : (p.map Neg.neg) k = p (-k) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (-k)]
  · simp
  · intro x hx; simp [show k ≠ -x from fun h ↦ hx (by omega)]

private lemma map_add_apply (p : PMF ℤ) (c k : ℤ) : (p.map (· + c)) k = p (k - c) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (k - c)]
  · simp
  · intro x hx; simp [show k ≠ x + c from fun h ↦ hx (by omega)]

private lemma addConv_toReal_eq (p q : PMF ℤ) (m : ℤ) :
    ((p.addConv q) m).toReal = ∑' x : ℤ, (p x).toReal * (q (m - x)).toReal := by
  rw [PMF.addConv_apply, ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun _ ↦ ENNReal.toReal_mul
  · exact fun x ↦ ENNReal.mul_ne_top (p.apply_ne_top x) (q.apply_ne_top (m - x))

private lemma summable_addConv_term (p q : PMF ℤ) (m : ℤ) :
    Summable fun x : ℤ ↦ (p x).toReal * (q (m - x)).toReal :=
  (p.summable_toReal).of_nonneg_of_le
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (toReal_apply_le_one q (m - x)))

/-! ### 1. Integer log-concavity, ratio monotonicity, and Hoggar convolution closure -/

/-- A probability mass function `p : PMF ℤ` is integer log-concave if its support is
order-connected (no interior gaps) and `p (k - 1) * p (k + 1) ≤ p k ^ 2` for every `k : ℤ`. -/
def IsIntLogConcave (p : PMF ℤ) : Prop :=
  p.support.OrdConnected ∧ ∀ k : ℤ, p (k - 1) * p (k + 1) ≤ p k ^ 2

lemma isIntLogConcave_def (p : PMF ℤ) :
    IsIntLogConcave p = (p.support.OrdConnected ∧ ∀ k : ℤ, p (k - 1) * p (k + 1) ≤ p k ^ 2) := by
  rfl

@[simp, grind =]
lemma isIntLogConcave_iff {p : PMF ℤ} :
    IsIntLogConcave p ↔ p.support.OrdConnected ∧ ∀ k : ℤ, p (k - 1) * p (k + 1) ≤ p k ^ 2 := by
  rfl

/-- The support of an integer log-concave `PMF ℤ` is order-connected. -/
theorem IsIntLogConcave.ordConnected {p : PMF ℤ} (hp : p.IsIntLogConcave) :
    p.support.OrdConnected :=
  hp.1

/-- An integer log-concave `PMF ℤ` satisfies `p (k - 1) * p (k + 1) ≤ p k ^ 2` for all `k`. -/
theorem IsIntLogConcave.sq_ge {p : PMF ℤ} (hp : p.IsIntLogConcave) (k : ℤ) :
    p (k - 1) * p (k + 1) ≤ p k ^ 2 :=
  hp.2 k

/-- Real-valued version of `PMF.IsIntLogConcave.sq_ge`. -/
theorem IsIntLogConcave.toReal_sq_ge {p : PMF ℤ} (hp : p.IsIntLogConcave) (k : ℤ) :
    (p (k - 1)).toReal * (p (k + 1)).toReal ≤ (p k).toReal ^ 2 := by
  have hne : p k ^ 2 ≠ ⊤ := (ENNReal.pow_lt_top (p.apply_lt_top k)).ne
  have h := ENNReal.toReal_mono hne (hp.sq_ge k)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow] at h

private lemma mul_succ_le_mul_nat {p : PMF ℤ} (hp : p.IsIntLogConcave) (k : ℤ) (n : ℕ) :
    p (k + (n : ℤ) + 1) * p k ≤ p (k + (n : ℤ)) * p (k + 1) := by
  induction n with
  | zero => simpa [add_comm] using le_of_eq (mul_comm (p (k + 1)) (p k))
  | succ n ih =>
    rw [show k + ((n + 1 : ℕ) : ℤ) = k + (n : ℤ) + 1 by omega]
    by_cases hzero : p (k + (n : ℤ) + 1) = 0
    · have hmul : p (k + (n : ℤ) + 1 + 1) * p k = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
        exact (p.mem_support_iff _).mp (hp.ordConnected.out
          ((p.mem_support_iff k).mpr h2) ((p.mem_support_iff _).mpr h1) ⟨by omega, by omega⟩)
          hzero
      rw [hmul]; exact zero_le
    · have hsq := hp.sq_ge (k + (n : ℤ) + 1)
      rw [show k + (n : ℤ) + 1 - 1 = k + (n : ℤ) by omega, sq] at hsq
      have h1 : p (k + (n : ℤ) + 1) * (p (k + (n : ℤ) + 1 + 1) * p k) ≤
          p (k + (n : ℤ) + 1 + 1) * (p (k + (n : ℤ)) * p (k + 1)) := by
        rw [show p (k + (n : ℤ) + 1) * (p (k + (n : ℤ) + 1 + 1) * p k) =
          p (k + (n : ℤ) + 1 + 1) * (p (k + (n : ℤ) + 1) * p k) by ring]
        exact mul_le_mul_right ih _
      have h2 : p (k + (n : ℤ) + 1 + 1) * (p (k + (n : ℤ)) * p (k + 1)) ≤
          p (k + (n : ℤ) + 1) * (p (k + (n : ℤ) + 1) * p (k + 1)) := by
        rw [show p (k + (n : ℤ) + 1 + 1) * (p (k + (n : ℤ)) * p (k + 1)) =
          (p (k + (n : ℤ)) * p (k + (n : ℤ) + 1 + 1)) * p (k + 1) by ring]
        exact (mul_le_mul_left hsq _).trans_eq (by ring)
      exact (ENNReal.mul_le_mul_iff_right hzero (p.apply_ne_top _)).mp (h1.trans h2)

/-- Cross-ratio monotonicity for integer log-concave `PMF`s: whenever `k ≤ l`,
`p (l + 1) * p k ≤ p l * p (k + 1)` unconditionally in `ℝ≥0∞`. -/
theorem IsIntLogConcave.mul_succ_le_mul {p : PMF ℤ} (hp : p.IsIntLogConcave) {k l : ℤ}
    (hkl : k ≤ l) : p (l + 1) * p k ≤ p l * p (k + 1) := by
  rw [show l = k + ((l - k).toNat : ℤ) by omega]
  exact mul_succ_le_mul_nat hp k (l - k).toNat

/-- Real-valued cross-ratio monotonicity: whenever `k ≤ l`,
`(p (l + 1)).toReal * (p k).toReal ≤ (p l).toReal * (p (k + 1)).toReal`. -/
theorem IsIntLogConcave.toReal_mul_succ_le_mul {p : PMF ℤ} (hp : p.IsIntLogConcave) {k l : ℤ}
    (hkl : k ≤ l) : (p (l + 1)).toReal * (p k).toReal ≤ (p l).toReal * (p (k + 1)).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (p.apply_ne_top l) (p.apply_ne_top (k + 1)))
    (hp.mul_succ_le_mul hkl)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at h

/-- Every Dirac point mass `PMF.pure a` on `ℤ` is integer log-concave. -/
theorem isIntLogConcave_pure (a : ℤ) : (PMF.pure a).IsIntLogConcave := by
  refine ⟨by simpa using Set.ordConnected_singleton, fun k ↦ ?_⟩
  by_cases h1 : k - 1 = a
  · simp [PMF.pure_apply, show k + 1 ≠ a by omega]
  · simp [PMF.pure_apply, h1]

/-- Integer log-concavity is preserved under negation `k ↦ -k`. -/
theorem IsIntLogConcave.map_neg {p : PMF ℤ} (hp : p.IsIntLogConcave) :
    (p.map Neg.neg).IsIntLogConcave := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [Set.ordConnected_iff]
    rintro x hx y hy _ z ⟨hz1, hz2⟩
    rw [PMF.support_map] at hx hy ⊢
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    change -a ≤ z at hz1; change z ≤ -b at hz2
    exact ⟨-z, hp.ordConnected.out hb ha ⟨by omega, by omega⟩, neg_neg z⟩
  · simp only [map_neg_apply]
    have h := hp.sq_ge (-k)
    rwa [show -(k - 1) = -k + 1 by omega, show -(k + 1) = -k - 1 by omega, mul_comm]

/-- Integer log-concavity is preserved under translation `k ↦ k + c`. -/
theorem IsIntLogConcave.map_add {p : PMF ℤ} (hp : p.IsIntLogConcave) (c : ℤ) :
    (p.map (· + c)).IsIntLogConcave := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [Set.ordConnected_iff]
    rintro x hx y hy _ z ⟨hz1, hz2⟩
    rw [PMF.support_map] at hx hy ⊢
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    dsimp only at hz1 hz2
    exact ⟨z - c, hp.ordConnected.out ha hb ⟨by omega, by omega⟩, sub_add_cancel z c⟩
  · simp only [map_add_apply]
    have h := hp.sq_ge (k - c)
    rwa [show k - 1 - c = k - c - 1 by omega, show k + 1 - c = k - c + 1 by omega]

private lemma addConv_ordConnected {p q : PMF ℤ} (hp : p.IsIntLogConcave)
    (hq : q.IsIntLogConcave) : (p.addConv q).support.OrdConnected := by
  rw [PMF.support_addConv, Set.ordConnected_iff]
  rintro x₁ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ x₂ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ _ y ⟨hy₁, hy₂⟩
  dsimp only at hy₁ hy₂
  let mA := min a₁ a₂; let MA := max a₁ a₂; let mB := min b₁ b₂; let MB := max b₁ b₂
  have hmA : mA ∈ p.support := by rcases min_choice a₁ a₂ with h | h <;> simp [mA, h, ha₁, ha₂]
  have hMA : MA ∈ p.support := by rcases max_choice a₁ a₂ with h | h <;> simp [MA, h, ha₁, ha₂]
  have hmB : mB ∈ q.support := by rcases min_choice b₁ b₂ with h | h <;> simp [mB, h, hb₁, hb₂]
  have hMB : MB ∈ q.support := by rcases max_choice b₁ b₂ with h | h <;> simp [MB, h, hb₁, hb₂]
  have hbounds : mA ≤ a₁ ∧ a₁ ≤ MA ∧ mA ≤ a₂ ∧ a₂ ≤ MA ∧ mB ≤ b₁ ∧ b₁ ≤ MB ∧
      mB ≤ b₂ ∧ b₂ ≤ MB :=
    ⟨min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _,
     min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩
  let a := min MA (y - mB)
  exact ⟨a, hp.ordConnected.out hmA hMA ⟨by omega, min_le_left _ _⟩,
    y - a, hq.ordConnected.out hmB hMB ⟨by omega, by omega⟩, add_sub_cancel a y⟩

private lemma summable_ite_of_nonneg {f : ℤ × ℤ → ℝ} (P : ℤ × ℤ → Prop) [DecidablePred P]
    (hf : Summable f) (hf_nn : ∀ x, 0 ≤ f x) :
    Summable fun x ↦ if P x then f x else 0 :=
  hf.of_nonneg_of_le (fun x ↦ by split_ifs <;> [exact hf_nn x; exact le_rfl])
    (fun x ↦ by split_ifs <;> [exact le_rfl; exact hf_nn x])

private lemma tsum_ite_equiv (e : ℤ × ℤ ≃ ℤ × ℤ) {P Q : ℤ × ℤ → Prop} [DecidablePred P]
    [DecidablePred Q] (f g : ℤ × ℤ → ℝ) (hf : Summable fun x ↦ if P x then f x else 0)
    (hPQ : ∀ x, P (e x) ↔ Q x) (hfg : ∀ x, Q x → f (e x) = g x) :
    (∑' x, if P x then f x else 0) = (∑' x, if Q x then g x else 0) ∧
      Summable fun x ↦ if Q x then g x else 0 := by
  have heq : (fun x ↦ if P (e x) then f (e x) else 0) = fun x ↦ if Q x then g x else 0 := by
    ext x
    by_cases hx : Q x
    · simp [(hPQ x).mpr hx, hx, hfg x hx]
    · simp [mt (hPQ x).mp hx, hx]
  refine ⟨?_, (e.summable_iff.mpr hf).congr fun x ↦ congrFun heq x⟩
  rw [← e.tsum_eq (fun x ↦ if P x then f x else 0)]
  exact tsum_congr fun x ↦ congrFun heq x

private lemma cauchy_binet_addConv {a b : ℤ → ℝ} (ha_nn : ∀ x, 0 ≤ a x)
    (hb_nn : ∀ x, 0 ≤ b x) (k : ℤ)
    (hs₁ : Summable fun x : ℤ ↦ a x * b (k - x))
    (hs₂ : Summable fun x : ℤ ↦ a x * b (k - 1 - x))
    (hs₃ : Summable fun x : ℤ ↦ a x * b (k + 1 - x)) :
    (∑' x : ℤ, a x * b (k - x)) ^ 2 -
        (∑' x : ℤ, a x * b (k - 1 - x)) * (∑' x : ℤ, a x * b (k + 1 - x)) =
      ∑' x : ℤ × ℤ, if x.1 < x.2 then
        (a (x.1 + 1) * a x.2 - a x.1 * a (x.2 + 1)) *
          (b (k - 1 - x.1) * b (k - x.2) - b (k - x.1) * b (k - 1 - x.2)) else 0 := by
  let f₁ : ℤ → ℝ := fun x ↦ a x * b (k - x)
  let f₂ : ℤ → ℝ := fun x ↦ a x * b (k - 1 - x)
  let f₃ : ℤ → ℝ := fun x ↦ a x * b (k + 1 - x)
  let S : ℤ × ℤ → ℝ := fun x ↦ f₁ x.1 * f₁ x.2
  let T : ℤ × ℤ → ℝ := fun x ↦ f₂ x.1 * f₃ x.2
  have hf₁ : ∀ x, 0 ≤ f₁ x := fun x ↦ mul_nonneg (ha_nn x) (hb_nn _)
  have hf₂ : ∀ x, 0 ≤ f₂ x := fun x ↦ mul_nonneg (ha_nn x) (hb_nn _)
  have hf₃ : ∀ x, 0 ≤ f₃ x := fun x ↦ mul_nonneg (ha_nn x) (hb_nn _)
  have hS_sum : Summable S := hs₁.mul_of_nonneg hs₁ hf₁ hf₁
  have hT_sum : Summable T := hs₂.mul_of_nonneg hs₃ hf₂ hf₃
  have hS_nn : ∀ x, 0 ≤ S x := fun x ↦ mul_nonneg (hf₁ x.1) (hf₁ x.2)
  have hT_nn : ∀ x, 0 ≤ T x := fun x ↦ mul_nonneg (hf₂ x.1) (hf₃ x.2)
  have hS_eq : (∑' x, f₁ x) ^ 2 = ∑' x, S x := by
    rw [sq, tsum_mul_tsum_of_summable_norm
      (hs₁.congr fun x ↦ (Real.norm_of_nonneg (hf₁ x)).symm)
      (hs₁.congr fun x ↦ (Real.norm_of_nonneg (hf₁ x)).symm)]
  have hT_eq : (∑' x, f₂ x) * (∑' x, f₃ x) = ∑' x, T x :=
    tsum_mul_tsum_of_summable_norm
      (hs₂.congr fun x ↦ (Real.norm_of_nonneg (hf₂ x)).symm)
      (hs₃.congr fun x ↦ (Real.norm_of_nonneg (hf₃ x)).symm)
  have hS₁ := summable_ite_of_nonneg (fun x ↦ x.1 ≤ x.2) hS_sum hS_nn
  have hS₂ := summable_ite_of_nonneg (fun x ↦ x.2 + 1 < x.1) hS_sum hS_nn
  have hS₃ := summable_ite_of_nonneg (fun x ↦ x.1 = x.2 + 1) hS_sum hS_nn
  have hT₁ := summable_ite_of_nonneg (fun x ↦ x.2 ≤ x.1) hT_sum hT_nn
  have hT₂ := summable_ite_of_nonneg (fun x ↦ x.1 + 1 < x.2) hT_sum hT_nn
  have hT₃ := summable_ite_of_nonneg (fun x ↦ x.2 = x.1 + 1) hT_sum hT_nn
  have hS_split : S = fun x ↦ (if x.1 ≤ x.2 then S x else 0) +
      (if x.2 + 1 < x.1 then S x else 0) + (if x.1 = x.2 + 1 then S x else 0) := by
    ext x; by_cases h1 : x.1 ≤ x.2 <;> by_cases h2 : x.2 + 1 < x.1 <;>
      by_cases h3 : x.1 = x.2 + 1 <;> simp [h1, h2, h3] <;> omega
  have hT_split : T = fun x ↦ (if x.2 ≤ x.1 then T x else 0) +
      (if x.1 + 1 < x.2 then T x else 0) + (if x.2 = x.1 + 1 then T x else 0) := by
    ext x; by_cases h1 : x.2 ≤ x.1 <;> by_cases h2 : x.1 + 1 < x.2 <;>
      by_cases h3 : x.2 = x.1 + 1 <;> simp [h1, h2, h3] <;> omega
  obtain ⟨hU₁, hU₁s⟩ := tsum_ite_equiv
    ⟨fun x ↦ (x.1 + 1, x.2), fun x ↦ (x.1 - 1, x.2),
      fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩ S (fun x ↦ S (x.1 + 1, x.2)) hS₁
    (fun x ↦ show x.1 + 1 ≤ x.2 ↔ x.1 < x.2 by omega) (fun _ _ ↦ rfl)
  obtain ⟨hU₂, hU₂s⟩ := tsum_ite_equiv
    ⟨fun x ↦ (x.2 + 1, x.1), fun x ↦ (x.2, x.1 - 1),
      fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩ S (fun x ↦ S (x.1, x.2 + 1)) hS₂
    (fun x ↦ show x.1 + 1 < x.2 + 1 ↔ x.1 < x.2 by omega) (fun x _ ↦ by dsimp [S]; ring)
  obtain ⟨hV₁, hV₁s⟩ := tsum_ite_equiv
    ⟨fun x ↦ (x.2, x.1 + 1), fun x ↦ (x.2 - 1, x.1),
      fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩ T (fun x ↦ T (x.2, x.1 + 1)) hT₁
    (fun x ↦ show x.1 + 1 ≤ x.2 ↔ x.1 < x.2 by omega) (fun _ _ ↦ rfl)
  obtain ⟨hV₂, hV₂s⟩ := tsum_ite_equiv
    ⟨fun x ↦ (x.1, x.2 + 1), fun x ↦ (x.1, x.2 - 1),
      fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩ T (fun x ↦ T (x.1, x.2 + 1)) hT₂
    (fun x ↦ show x.1 + 1 < x.2 + 1 ↔ x.1 < x.2 by omega) (fun _ _ ↦ rfl)
  obtain ⟨hS₃_T₃, _⟩ := tsum_ite_equiv (Equiv.prodComm ℤ ℤ)
    (Q := fun x : ℤ × ℤ ↦ x.2 = x.1 + 1) S T hS₃ (fun _ ↦ Iff.rfl) (fun x hx ↦ by
      dsimp [S, T, f₁, f₂, f₃]
      rw [hx, show k - (x.1 + 1) = k - 1 - x.1 by omega,
        show k + 1 - (x.1 + 1) = k - x.1 by omega]; ring)
  rw [hS_eq, hT_eq, hS_split, hT_split, (hS₁.add hS₂).tsum_add hS₃, hS₁.tsum_add hS₂,
    (hT₁.add hT₂).tsum_add hT₃, hT₁.tsum_add hT₂, hU₁, hU₂, hV₁, hV₂, hS₃_T₃,
    show ∀ A B C D E : ℝ, A + B + E - (C + D + E) = (A + B) - (C + D) from fun _ _ _ _ _ ↦ by
      ring,
    ← hU₁s.tsum_add hU₂s, ← hV₁s.tsum_add hV₂s, ← (hU₁s.add hU₂s).tsum_sub (hV₁s.add hV₂s)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x.1 < x.2
  · simp only [hx, ↓reduceIte]; dsimp [S, T, f₁, f₂, f₃]
    rw [show k - (x.1 + 1) = k - 1 - x.1 by omega, show k - (x.2 + 1) = k - 1 - x.2 by omega,
      show k + 1 - (x.1 + 1) = k - x.1 by omega, show k + 1 - (x.2 + 1) = k - x.2 by omega]
    ring
  · simp [hx]

/-- **Hoggar's convolution closure theorem (1974)**: the independent additive convolution
`p.addConv q` of two integer log-concave `PMF`s on `ℤ` is integer log-concave. -/
theorem IsIntLogConcave.addConv {p q : PMF ℤ} (hp : p.IsIntLogConcave)
    (hq : q.IsIntLogConcave) : (p.addConv q).IsIntLogConcave := by
  refine ⟨addConv_ordConnected hp hq, fun k ↦ ?_⟩
  have hdiff : 0 ≤ ((p.addConv q) k).toReal ^ 2 -
      ((p.addConv q) (k - 1)).toReal * ((p.addConv q) (k + 1)).toReal := by
    rw [addConv_toReal_eq, addConv_toReal_eq, addConv_toReal_eq,
      cauchy_binet_addConv (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) k
        (summable_addConv_term p q k) (summable_addConv_term p q (k - 1))
        (summable_addConv_term p q (k + 1))]
    refine tsum_nonneg fun x ↦ ?_
    split_ifs with hx
    · refine mul_nonneg ?_ ?_
      · have hp' := hp.toReal_mul_succ_le_mul hx.le
        rw [mul_comm (p (x.2 + 1)).toReal, mul_comm (p x.2).toReal] at hp'
        exact sub_nonneg.mpr hp'
      · have hq' := hq.toReal_mul_succ_le_mul (show k - 1 - x.2 ≤ k - 1 - x.1 by omega)
        rw [show k - 1 - x.2 + 1 = k - x.2 by omega,
          show k - 1 - x.1 + 1 = k - x.1 by omega] at hq'
        exact sub_nonneg.mpr hq'
    · exact le_rfl
  have henn := ENNReal.ofReal_le_ofReal (sub_nonneg.mp hdiff)
  rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((p.addConv q).apply_ne_top _),
    ENNReal.ofReal_toReal ((p.addConv q).apply_ne_top _),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((p.addConv q).apply_ne_top _)] at henn

/-- Difference convolution `p.subConv q` of two integer log-concave `PMF`s on `ℤ` is integer
log-concave. -/
theorem IsIntLogConcave.subConv {p q : PMF ℤ} (hp : p.IsIntLogConcave)
    (hq : q.IsIntLogConcave) : (p.subConv q).IsIntLogConcave := by
  rw [PMF.subConv_eq_addConv_neg]
  exact hp.addConv hq.map_neg

/-! ### 2. Maximum probability, extremal modes, unimodality, and exponential tails -/

/-- Maximum atom probability of a probability mass function `p : PMF ℤ`. -/
noncomputable def maxProb (p : PMF ℤ) : ℝ :=
  sSup (Set.range fun k : ℤ ↦ (p k).toReal)

lemma maxProb_def (p : PMF ℤ) :
    p.maxProb = sSup (Set.range fun k : ℤ ↦ (p k).toReal) := by
  rfl

/-- `PMF.maxProb p` is nonnegative. -/
theorem maxProb_nonneg (p : PMF ℤ) : 0 ≤ p.maxProb :=
  Real.sSup_nonneg fun _ ⟨_, hk⟩ ↦ hk ▸ ENNReal.toReal_nonneg

private lemma bddAbove_range_toReal (p : PMF ℤ) :
    BddAbove (Set.range fun k : ℤ ↦ (p k).toReal) :=
  ⟨1, fun _ ⟨k, hk⟩ ↦ hk ▸ toReal_apply_le_one p k⟩

/-- For every `k : ℤ`, `(p k).toReal ≤ p.maxProb`. -/
theorem apply_le_maxProb (p : PMF ℤ) (k : ℤ) : (p k).toReal ≤ p.maxProb :=
  le_csSup (bddAbove_range_toReal p) ⟨k, rfl⟩

/-- `PMF.maxProb p` is strictly positive. -/
theorem maxProb_pos (p : PMF ℤ) : 0 < p.maxProb := by
  obtain ⟨k₀, hk₀⟩ := p.support_nonempty
  exact (ENNReal.toReal_pos ((p.mem_support_iff k₀).mp hk₀) (p.apply_ne_top k₀)).trans_le
    (apply_le_maxProb p k₀)

/-- `PMF.maxProb p` is at most `1`. -/
theorem maxProb_le_one (p : PMF ℤ) : p.maxProb ≤ 1 :=
  csSup_le (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ toReal_apply_le_one p k

private lemma exists_finset_above_support (p : PMF ℤ) :
    ∃ s : Finset ℤ, s.Nonempty ∧ ∃ k₀ ∈ s, ∀ k ∉ s, (p k).toReal < (p k₀).toReal := by
  classical
  obtain ⟨k₀, hk₀⟩ := p.support_nonempty
  have hpos : 0 < (p k₀).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff k₀).mp hk₀) (p.apply_ne_top k₀)
  have hfin : {k : ℤ | ¬ (p k).toReal < (p k₀).toReal}.Finite :=
    Filter.eventually_cofinite.mp
      (p.summable_toReal.tendsto_cofinite_zero.eventually (Iio_mem_nhds hpos))
  refine ⟨insert k₀ hfin.toFinset, Finset.insert_nonempty k₀ _, k₀, Finset.mem_insert_self _ _,
    fun k hk ↦ ?_⟩
  have hk0 : k ∉ hfin.toFinset := fun h ↦ hk (Finset.mem_insert_of_mem h)
  exact not_not.mp ((Set.Finite.mem_toFinset hfin).not.mp hk0)

/-- Every `p : PMF ℤ` attains its maximum probability at some integer. -/
theorem exists_apply_eq_maxProb (p : PMF ℤ) : ∃ k : ℤ, (p k).toReal = p.maxProb := by
  obtain ⟨s, hs, k₀, hk₀, hlt⟩ := exists_finset_above_support p
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image s (fun j ↦ (p j).toReal) hs
  have hle_all : ∀ j : ℤ, (p j).toReal ≤ (p k).toReal := fun j ↦
    if hj : j ∈ s then hkmax j hj else (hlt j hj).le.trans (hkmax k₀ hk₀)
  exact ⟨k, le_antisymm (apply_le_maxProb p k)
    (csSup_le (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦ hj ▸ hle_all j)⟩

/-- Maximum atom probability is invariant under negation. -/
theorem maxProb_map_neg (p : PMF ℤ) : (p.map Neg.neg).maxProb = p.maxProb := by
  simp only [maxProb_def]; congr 1; ext r; simp only [Set.mem_range, map_neg_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩⟩

/-- Maximum atom probability is invariant under translation. -/
theorem maxProb_map_add (p : PMF ℤ) (c : ℤ) : (p.map (· + c)).maxProb = p.maxProb := by
  simp only [maxProb_def]; congr 1; ext r; simp only [Set.mem_range, map_add_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - c, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k + c, by simpa using hk⟩⟩

private noncomputable def modeFinset (p : PMF ℤ) : Finset ℤ := by
  classical
  exact (exists_finset_above_support p).choose.filter fun k ↦ (p k).toReal = p.maxProb

private lemma mem_modeFinset_iff (p : PMF ℤ) (k : ℤ) :
    k ∈ modeFinset p ↔ (p k).toReal = p.maxProb := by
  classical
  obtain ⟨_, k₀, _, hlt⟩ := (exists_finset_above_support p).choose_spec
  rw [modeFinset, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hk ↦ ⟨?_, hk⟩⟩
  by_contra hnot; linarith [hlt k hnot, apply_le_maxProb p k₀]

private lemma modeFinset_nonempty (p : PMF ℤ) : (modeFinset p).Nonempty :=
  let ⟨k, hk⟩ := exists_apply_eq_maxProb p
  ⟨k, (mem_modeFinset_iff p k).mpr hk⟩

/-- The largest integer mode maximizing `p` on `ℤ`. -/
noncomputable def rightMode (p : PMF ℤ) : ℤ :=
  (modeFinset p).max' (modeFinset_nonempty p)

/-- Specification of `PMF.rightMode`: it attains `p.maxProb` and bounds all other modes above. -/
theorem rightMode_spec (p : PMF ℤ) :
    (p p.rightMode).toReal = p.maxProb ∧
      ∀ k : ℤ, (p k).toReal = p.maxProb → k ≤ p.rightMode :=
  ⟨(mem_modeFinset_iff p p.rightMode).mp (Finset.max'_mem _ _),
   fun k hk ↦ Finset.le_max' _ k ((mem_modeFinset_iff p k).mpr hk)⟩

/-- The value `(p p.rightMode).toReal` equals `p.maxProb`. -/
theorem apply_rightMode (p : PMF ℤ) : (p p.rightMode).toReal = p.maxProb :=
  (rightMode_spec p).1

/-- Any integer strictly above `p.rightMode` has probability strictly below `p.maxProb`. -/
theorem apply_succ_rightMode_lt (p : PMF ℤ) : (p (p.rightMode + 1)).toReal < p.maxProb :=
  lt_of_le_of_ne (apply_le_maxProb p _) fun heq ↦ by
    have := (rightMode_spec p).2 (p.rightMode + 1) heq; omega

/-- The smallest integer mode maximizing `p` on `ℤ`. -/
noncomputable def leftMode (p : PMF ℤ) : ℤ :=
  (modeFinset p).min' (modeFinset_nonempty p)

/-- Specification of `PMF.leftMode`: it attains `p.maxProb` and bounds all other modes below. -/
theorem leftMode_spec (p : PMF ℤ) :
    (p p.leftMode).toReal = p.maxProb ∧ ∀ k : ℤ, (p k).toReal = p.maxProb → p.leftMode ≤ k :=
  ⟨(mem_modeFinset_iff p p.leftMode).mp (Finset.min'_mem _ _),
   fun k hk ↦ Finset.min'_le _ k ((mem_modeFinset_iff p k).mpr hk)⟩

/-- The value `(p p.leftMode).toReal` equals `p.maxProb`. -/
theorem apply_leftMode (p : PMF ℤ) : (p p.leftMode).toReal = p.maxProb :=
  (leftMode_spec p).1

/-- `p.leftMode ≤ p.rightMode` for every `p : PMF ℤ`. -/
theorem leftMode_le_rightMode (p : PMF ℤ) : p.leftMode ≤ p.rightMode :=
  (rightMode_spec p).2 p.leftMode (apply_leftMode p)

/-- The predecessor of `p.leftMode` has strictly smaller probability than `p.maxProb`. -/
theorem apply_pred_leftMode_lt (p : PMF ℤ) : (p (p.leftMode - 1)).toReal < p.maxProb :=
  lt_of_le_of_ne (apply_le_maxProb p _) fun heq ↦ by
    have := (leftMode_spec p).2 (p.leftMode - 1) heq; omega

private lemma le_of_toReal_le {p : PMF ℤ} {a b : ℤ} (h : (p a).toReal ≤ (p b).toReal) :
    p a ≤ p b := by
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top a), ← ENNReal.ofReal_toReal (p.apply_ne_top b)]
  exact ENNReal.ofReal_le_ofReal h

private lemma support_mem_of_toReal_eq_maxProb {p : PMF ℤ} {m : ℤ}
    (hm : (p m).toReal = p.maxProb) : m ∈ p.support :=
  (p.mem_support_iff m).mpr fun h0 ↦ by have := maxProb_pos p; simp [h0] at hm; linarith

private lemma unimodal_left_of_mode {p : PMF ℤ} (hp : p.IsIntLogConcave) {m : ℤ}
    (hm : (p m).toReal = p.maxProb) (n : ℕ) : p (m - (n + 1 : ℤ)) ≤ p (m - (n : ℤ)) := by
  induction n with
  | zero => exact le_of_toReal_le (by simpa [hm] using apply_le_maxProb p (m - 1))
  | succ n ih =>
    have hm_supp := support_mem_of_toReal_eq_maxProb hm
    rw [show m - ((n + 1 : ℕ) : ℤ) = m - (n : ℤ) - 1 by omega,
      show m - (((n + 1 : ℕ) : ℤ) + 1) = m - (n : ℤ) - 2 by omega]
    by_cases hz : p (m - (n : ℤ)) = 0
    · have h0 : p (m - (n : ℤ) - 2) = 0 := by
        by_contra hne
        exact (p.mem_support_iff _).mp (hp.ordConnected.out
          ((p.mem_support_iff _).mpr hne) hm_supp ⟨by omega, by omega⟩) hz
      rw [h0]; exact zero_le
    · have hsq := hp.sq_ge (m - (n : ℤ) - 1)
      rw [show m - (n : ℤ) - 1 - 1 = m - (n : ℤ) - 2 by omega,
        show m - (n : ℤ) - 1 + 1 = m - (n : ℤ) by omega, sq] at hsq
      have ih' : p (m - (n : ℤ) - 1) ≤ p (m - (n : ℤ)) := by
        simpa [show m - ((n : ℤ) + 1) = m - (n : ℤ) - 1 by omega] using ih
      exact (ENNReal.mul_le_mul_iff_left hz (p.apply_ne_top _)).mp
        (hsq.trans (mul_le_mul_right ih' _))

private lemma unimodal_right_of_mode {p : PMF ℤ} (hp : p.IsIntLogConcave) {m : ℤ}
    (hm : (p m).toReal = p.maxProb) (n : ℕ) : p (m + (n : ℤ) + 1) ≤ p (m + (n : ℤ)) := by
  induction n with
  | zero => exact le_of_toReal_le (by simpa [hm] using apply_le_maxProb p (m + 1))
  | succ n ih =>
    have hm_supp := support_mem_of_toReal_eq_maxProb hm
    rw [show m + ((n + 1 : ℕ) : ℤ) = m + (n : ℤ) + 1 by omega]
    by_cases hz : p (m + (n : ℤ)) = 0
    · have h0 : p (m + (n : ℤ) + 1 + 1) = 0 := by
        by_contra hne
        exact (p.mem_support_iff _).mp (hp.ordConnected.out
          hm_supp ((p.mem_support_iff _).mpr hne) ⟨by omega, by omega⟩) hz
      rw [h0]; exact zero_le
    · have hsq := hp.sq_ge (m + (n : ℤ) + 1)
      rw [show m + (n : ℤ) + 1 - 1 = m + (n : ℤ) by omega, sq] at hsq
      exact (ENNReal.mul_le_mul_iff_right hz (p.apply_ne_top _)).mp
        (hsq.trans (mul_le_mul_left ih _))

private lemma unimodal_lt_mode {p : PMF ℤ} (hp : p.IsIntLogConcave) {m k : ℤ}
    (hm : (p m).toReal = p.maxProb) (hk : k < m) : p k ≤ p (k + 1) := by
  set n : ℕ := (m - 1 - k).toNat
  rw [show k = m - (n + 1 : ℤ) by omega, show m - (n + 1 : ℤ) + 1 = m - (n : ℤ) by omega]
  exact unimodal_left_of_mode hp hm n

private lemma unimodal_mode_le {p : PMF ℤ} (hp : p.IsIntLogConcave) {m k : ℤ}
    (hm : (p m).toReal = p.maxProb) (hk : m ≤ k) : p (k + 1) ≤ p k := by
  set n : ℕ := (k - m).toNat
  rw [show k = m + (n : ℤ) by omega]
  exact unimodal_right_of_mode hp hm n

/-- An integer log-concave `PMF` is nondecreasing strictly to the left of `p.rightMode`. -/
theorem IsIntLogConcave.apply_le_apply_succ_of_lt_rightMode {p : PMF ℤ} (hp : p.IsIntLogConcave)
    {k : ℤ} (hk : k < p.rightMode) : p k ≤ p (k + 1) :=
  unimodal_lt_mode hp (apply_rightMode p) hk

/-- An integer log-concave `PMF` is nonincreasing to the right of `p.rightMode`. -/
theorem IsIntLogConcave.apply_succ_le_apply_of_rightMode_le {p : PMF ℤ} (hp : p.IsIntLogConcave)
    {k : ℤ} (hk : p.rightMode ≤ k) : p (k + 1) ≤ p k :=
  unimodal_mode_le hp (apply_rightMode p) hk

/-- An integer log-concave `PMF` is nondecreasing strictly to the left of `p.leftMode`. -/
theorem IsIntLogConcave.apply_le_apply_succ_of_lt_leftMode {p : PMF ℤ} (hp : p.IsIntLogConcave)
    {k : ℤ} (hk : k < p.leftMode) : p k ≤ p (k + 1) :=
  unimodal_lt_mode hp (apply_leftMode p) hk

/-- An integer log-concave `PMF` is nonincreasing to the right of `p.leftMode`. -/
theorem IsIntLogConcave.apply_succ_le_apply_of_leftMode_le {p : PMF ℤ} (hp : p.IsIntLogConcave)
    {k : ℤ} (hk : p.leftMode ≤ k) : p (k + 1) ≤ p k :=
  unimodal_mode_le hp (apply_leftMode p) hk

private lemma geom_tail_of_step (a : ℕ → ℝ) {r M : ℝ} (hr0 : 0 ≤ r) (h0 : a 0 ≤ M)
    (hstep : ∀ n : ℕ, a (n + 1) ≤ r * a n) (n : ℕ) : a n ≤ r ^ n * M := by
  induction n with
  | zero => simpa using h0
  | succ n ih => exact (hstep n).trans ((mul_le_mul_of_nonneg_left ih hr0).trans_eq (by ring))

/-- Right exponential tail decay from `p.rightMode`: for `r₊ = (p (m + 1)).toReal / p.maxProb`,
`(p (m + n)).toReal ≤ r₊ ^ n * p.maxProb` for all `n : ℕ`. -/
theorem IsIntLogConcave.exp_tail_right {p : PMF ℤ} (hp : p.IsIntLogConcave) (n : ℕ) :
    (p (p.rightMode + (n : ℤ))).toReal ≤
      ((p (p.rightMode + 1)).toReal / p.maxProb) ^ n * p.maxProb := by
  let m := p.rightMode; let r := (p (m + 1)).toReal / p.maxProb
  have hm : (p m).toReal = p.maxProb := apply_rightMode p
  have hmax := maxProb_pos p
  refine geom_tail_of_step (fun k ↦ (p (m + (k : ℤ))).toReal)
    (div_nonneg ENNReal.toReal_nonneg hmax.le) (by simpa [m] using hm.le) (fun k ↦ ?_) n
  have hcross := hp.toReal_mul_succ_le_mul (show m ≤ m + (k : ℤ) by omega)
  rw [hm] at hcross
  rw [show m + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) + 1 by omega,
    show r * (p (m + (k : ℤ))).toReal =
      ((p (m + (k : ℤ))).toReal * (p (m + 1)).toReal) / p.maxProb by dsimp [r]; ring]
  exact (le_div_iff₀ hmax).mpr hcross

/-- Left exponential tail decay from `p.leftMode`: for `r₋ = (p (l - 1)).toReal / p.maxProb`,
`(p (l - n)).toReal ≤ r₋ ^ n * p.maxProb` for all `n : ℕ`. -/
theorem IsIntLogConcave.exp_tail_left {p : PMF ℤ} (hp : p.IsIntLogConcave) (n : ℕ) :
    (p (p.leftMode - (n : ℤ))).toReal ≤
      ((p (p.leftMode - 1)).toReal / p.maxProb) ^ n * p.maxProb := by
  let l := p.leftMode; let r := (p (l - 1)).toReal / p.maxProb
  have hl : (p l).toReal = p.maxProb := apply_leftMode p
  have hmax := maxProb_pos p
  refine geom_tail_of_step (fun k ↦ (p (l - (k : ℤ))).toReal)
    (div_nonneg ENNReal.toReal_nonneg hmax.le) (by simpa [l] using hl.le) (fun k ↦ ?_) n
  have hcross := hp.toReal_mul_succ_le_mul (show l - ((k + 1 : ℕ) : ℤ) ≤ l - 1 by omega)
  rw [show l - 1 + 1 = l by omega, show l - ((k + 1 : ℕ) : ℤ) + 1 = l - (k : ℤ) by omega,
    hl, mul_comm, mul_comm (p (l - 1)).toReal (p (l - (k : ℤ))).toReal] at hcross
  rw [show r * (p (l - (k : ℤ))).toReal =
    ((p (l - (k : ℤ))).toReal * (p (l - 1)).toReal) / p.maxProb by dsimp [r]; ring]
  exact (le_div_iff₀ hmax).mpr hcross

/-! ### 3. Algebraic moments, L² integrability, and finite Shannon entropy -/

private lemma summable_int_of_right_left {f : ℤ → ℝ} {m l : ℤ} (hlm : l ≤ m)
    (hR : Summable fun n : ℕ ↦ f (m + (n : ℤ)))
    (hL : Summable fun n : ℕ ↦ f (l - (n : ℤ))) : Summable f := by
  rw [← (Equiv.addLeft m).summable_iff]
  refine Summable.of_nat_of_neg_add_one hR ?_
  set δ : ℕ := (m - l).toNat
  rw [← summable_nat_add_iff δ]
  refine ((summable_nat_add_iff 1).mpr hL).congr fun n ↦ ?_
  dsimp only [Function.comp_def, Equiv.coe_addLeft]; congr 1; omega

private lemma summable_succ_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ d * r ^ n := by
  have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ d * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  have hshift := (hbase.comp_injective (add_left_injective 1)).mul_left ((2 : ℝ) ^ d)
  rw [← summable_nat_add_iff 1]
  refine hshift.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
  have hle : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle d)
    (pow_nonneg hr0 _)).trans_eq (by rw [mul_pow, mul_assoc]; rfl)

private lemma summable_pow_tail {m : ℤ} {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ)
    {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg_le : ∀ n, g n ≤ r ^ n * M)
    (f : ℕ → ℤ) (hf : ∀ n : ℕ, |(f n : ℝ)| ≤ (|(m : ℝ)| + 1) * ((n : ℝ) + 1)) :
    Summable fun n : ℕ ↦ |(f n : ℝ)| ^ d * g n :=
  ((summable_succ_pow_mul_geom hr0 hr1 d).mul_left ((|(m : ℝ)| + 1) ^ d * M)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg (abs_nonneg _) d) (hg_nn n))
    (fun n ↦ (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hf n) d) (hg_le n) (hg_nn n)
      (by positivity)).trans_eq (by rw [mul_pow]; ring))

private lemma summable_pow_abs_mul_nat {p : PMF ℤ} (hp : p.IsIntLogConcave) (d : ℕ) :
    Summable fun k : ℤ ↦ |(k : ℝ)| ^ d * (p k).toReal := by
  have hmax := maxProb_pos p
  refine summable_int_of_right_left (leftMode_le_rightMode p) ?_ ?_
  · refine summable_pow_tail (m := p.rightMode) (div_nonneg ENNReal.toReal_nonneg hmax.le)
      ((div_lt_one hmax).mpr (apply_succ_rightMode_lt p)) d
      (fun _ ↦ ENNReal.toReal_nonneg) hp.exp_tail_right _ fun n ↦ by
      push_cast; have := abs_add_le (p.rightMode : ℝ) (n : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at this
      nlinarith [abs_nonneg (p.rightMode : ℝ), Nat.cast_nonneg (α := ℝ) n]
  · refine summable_pow_tail (m := p.leftMode) (div_nonneg ENNReal.toReal_nonneg hmax.le)
      ((div_lt_one hmax).mpr (apply_pred_leftMode_lt p)) d
      (fun _ ↦ ENNReal.toReal_nonneg) hp.exp_tail_left _ fun n ↦ by
      push_cast; have := abs_sub (p.leftMode : ℝ) (n : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at this
      nlinarith [abs_nonneg (p.leftMode : ℝ), Nat.cast_nonneg (α := ℝ) n]

/-- Every real power moment `k ↦ |k| ^ r * (p k).toReal` (`r : ℝ`) of an integer log-concave
`PMF` on `ℤ` is summable. -/
theorem IsIntLogConcave.summable_rpow_abs_mul {p : PMF ℤ} (hp : p.IsIntLogConcave) (r : ℝ) :
    Summable fun k : ℤ ↦ |(k : ℝ)| ^ r * (p k).toReal := by
  let d : ℕ := Nat.ceil (max r 0)
  have hrd : r ≤ (d : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
  refine (p.summable_toReal.add (summable_pow_abs_mul_nat hp d)).of_nonneg_of_le
    (fun _ ↦ by positivity) (fun k ↦ ?_)
  have hrpow : |(k : ℝ)| ^ r ≤ 1 + |(k : ℝ)| ^ d := by
    by_cases hk : k = 0
    · subst hk; simp only [Int.cast_zero, abs_zero]
      linarith [Real.zero_rpow_le_one r, pow_nonneg (le_refl (0 : ℝ)) d]
    · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have hle := Real.rpow_le_rpow_of_exponent_le h1 hrd
      rw [Real.rpow_natCast] at hle; linarith
  exact (mul_le_mul_of_nonneg_right hrpow ENNReal.toReal_nonneg).trans_eq (by ring)

/-- The canonical embedding `Int.cast : ℤ → ℝ` is integrable against `p.toMeasure` for every
integer log-concave `p : PMF ℤ`. -/
theorem IsIntLogConcave.integrable_intCast {p : PMF ℤ} (hp : p.IsIntLogConcave) :
    Integrable (Int.cast : ℤ → ℝ) p.toMeasure := by
  refine ⟨(Measurable.of_discrete).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) (hp.summable_rpow_abs_mul 1).tsum_ofReal_lt_top
  rw [p.toMeasure_apply_singleton k (measurableSet_singleton k), Real.eNorm_eq_ofReal_abs]
  nth_rw 1 [← ENNReal.ofReal_toReal (p.apply_ne_top k)]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), Real.rpow_one]

/-- The pushforward law `p.toMeasure.map Int.cast` on `ℝ` has finite second moment (`MemLp id 2`)
for every integer log-concave `p : PMF ℤ`. -/
theorem IsIntLogConcave.memLp_two_id_map_intCast {p : PMF ℤ} (hp : p.IsIntLogConcave) :
    MemLp (id : ℝ → ℝ) 2 (p.toMeasure.map Int.cast) := by
  rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (Measurable.of_discrete).aemeasurable]
  change MemLp (Int.cast : ℤ → ℝ) 2 p.toMeasure
  rw [memLp_two_iff_integrable_sq (Measurable.of_discrete).aestronglyMeasurable]
  refine ⟨((Measurable.of_discrete : Measurable fun k : ℤ ↦ (k : ℝ) ^ 2)).aestronglyMeasurable,
    ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) (hp.summable_rpow_abs_mul 2).tsum_ofReal_lt_top
  rw [p.toMeasure_apply_singleton k (measurableSet_singleton k),
    Real.eNorm_of_nonneg (sq_nonneg _)]
  nth_rw 1 [← ENNReal.ofReal_toReal (p.apply_ne_top k)]
  rw [← ENNReal.ofReal_mul (sq_nonneg _), Real.rpow_two, sq_abs]

private lemma neg_mul_log_le_two_div_exp_mul_sqrt {t : ℝ} (ht : 0 ≤ t) :
    -t * Real.log t ≤ (2 / Real.exp 1) * Real.sqrt t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · set u : ℝ := Real.sqrt t
    have hu_pos : 0 < u := Real.sqrt_pos.mpr ht_pos
    have hlog_le := Real.log_le_sub_one_of_pos (show 0 < (u * Real.exp 1)⁻¹ by positivity)
    rw [Real.log_inv, Real.log_mul hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_le
    have hmul : 2 * u ^ 2 * (-Real.log u) ≤ 2 * u ^ 2 * (u * Real.exp 1)⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hu2 : u ^ 2 = t := Real.sq_sqrt ht
    have hlogt : Real.log t = 2 * Real.log u := by rw [← hu2, Real.log_pow]; norm_num
    have hlhs : 2 * u ^ 2 * (-Real.log u) = -t * Real.log t := by rw [hu2, hlogt]; ring
    have hrhs : 2 * u ^ 2 * (u * Real.exp 1)⁻¹ = (2 / Real.exp 1) * u := by
      have hu_ne := hu_pos.ne'; have he_ne := (Real.exp_pos 1).ne'; field_simp
    rwa [hlhs, hrhs] at hmul

private lemma sqrt_pow_eq {r : ℝ} (hr : 0 ≤ r) : ∀ n : ℕ, Real.sqrt (r ^ n) = Real.sqrt r ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg hr _), sqrt_pow_eq hr n, pow_succ]

private lemma summable_sqrt_geom_tail {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : ℕ → ℝ} (hg_le : ∀ n, g n ≤ r ^ n * M) :
    Summable fun n : ℕ ↦ Real.sqrt (g n) := by
  have hsr1 : Real.sqrt r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hr1)
  refine ((summable_geometric_of_lt_one (Real.sqrt_nonneg r) hsr1).mul_right
    (Real.sqrt M)).of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) fun n ↦
    (Real.sqrt_le_sqrt (hg_le n)).trans_eq
      (by rw [Real.sqrt_mul (pow_nonneg hr0 _), sqrt_pow_eq hr0])

private lemma summable_sqrt_toReal {p : PMF ℤ} (hp : p.IsIntLogConcave) :
    Summable fun k : ℤ ↦ Real.sqrt (p k).toReal :=
  have hmax := maxProb_pos p
  summable_int_of_right_left (leftMode_le_rightMode p)
    (summable_sqrt_geom_tail (div_nonneg ENNReal.toReal_nonneg hmax.le)
      ((div_lt_one hmax).mpr (apply_succ_rightMode_lt p)) hp.exp_tail_right)
    (summable_sqrt_geom_tail (div_nonneg ENNReal.toReal_nonneg hmax.le)
      ((div_lt_one hmax).mpr (apply_pred_leftMode_lt p)) hp.exp_tail_left)

/-- Every integer log-concave `PMF` on `ℤ` has finite discrete Shannon entropy. -/
theorem IsIntLogConcave.pmfShannonEntropy_ne_top {p : PMF ℤ} (hp : p.IsIntLogConcave) :
    InformationTheory.pmfShannonEntropy p ≠ ∞ := by
  rw [InformationTheory.pmfShannonEntropy_def]
  have hsum_term : Summable fun k : ℤ ↦ -(p k).toReal * Real.log (p k).toReal := by
    refine ((summable_sqrt_toReal hp).mul_left (2 / Real.exp 1)).of_nonneg_of_le
      (fun k ↦ by
        have h0 : 0 ≤ (p k).toReal := ENNReal.toReal_nonneg
        have h1 : (p k).toReal ≤ 1 := toReal_apply_le_one p k
        nlinarith [Real.log_nonpos h0 h1])
      (fun _ ↦ neg_mul_log_le_two_div_exp_mul_sqrt ENNReal.toReal_nonneg)
  exact hsum_term.tsum_ofReal_ne_top

/-! ### 4. Bobkov–Marsiglietti–Melbourne concentration–variance inequalities -/

private lemma uniformMeasure_conv_intCast_eq_withDensity (p : PMF ℤ) :
    (p.toMeasure.map (Int.cast : ℤ → ℝ)) ∗ TauCeti.Probability.uniformMeasure 0 1 =
      volume.withDensity fun x : ℝ ↦ p (⌈x⌉ - 1) := by
  rw [Measure.conv_comm, TauCeti.Probability.uniformMeasure_eq_withDensity,
    ProbabilityTheory.conv_withDensity_measure_eq
      (TauCeti.Probability.measurable_uniformPDF measurableSet_Ioc volume).aemeasurable]
  congr 1
  ext x
  have hmeas_sub : Measurable fun y : ℝ ↦ pdf.uniformPDF (Set.Ioc (0 : ℝ) 1) (x - y) volume :=
    (TauCeti.Probability.measurable_uniformPDF measurableSet_Ioc volume).comp
      (measurable_const.sub measurable_id)
  rw [lintegral_map hmeas_sub Measurable.of_discrete, lintegral_countable',
    tsum_eq_single (⌈x⌉ - 1)]
  · have hceil := Int.ceil_eq_iff.mp (rfl : ⌈x⌉ = ⌈x⌉)
    have hmem : x - ((⌈x⌉ - 1 : ℤ) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
      push_cast; constructor <;> linarith
    rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal,
      TauCeti.Probability.uniformPDFReal_of_mem hmem, sub_zero, inv_one, ENNReal.ofReal_one,
      one_mul, p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  · intro k hk
    have hnot : x - (k : ℝ) ∉ Set.Ioc (0 : ℝ) 1 := by
      intro hmem
      have hceil : ⌈x⌉ = k + 1 := Int.ceil_eq_iff.mpr
        (by push_cast; constructor <;> linarith [hmem.1, hmem.2])
      exact hk (by omega)
    rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal,
      TauCeti.Probability.uniformPDFReal_of_notMem hnot, ENNReal.ofReal_zero, zero_mul]

/-- **Bobkov–Marsiglietti–Melbourne lower bound (2022)**: for every integer log-concave
`p : PMF ℤ` with variance at least `1`,
`1 / (4 * √Var[id; p.toMeasure.map Int.cast]) ≤ p.maxProb`. -/
theorem IsIntLogConcave.one_div_four_mul_stdDev_le_maxProb {p : PMF ℤ} (hp : p.IsIntLogConcave)
    (hvar : 1 ≤ ProbabilityTheory.variance (id : ℝ → ℝ) (p.toMeasure.map Int.cast)) :
    1 / (4 * Real.sqrt (ProbabilityTheory.variance (id : ℝ → ℝ) (p.toMeasure.map Int.cast))) ≤
      p.maxProb := by
  let ν : Measure ℝ := p.toMeasure.map (Int.cast : ℤ → ℝ)
  let u : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ : Measure ℝ := ν ∗ u
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hu_prob : IsProbabilityMeasure u :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hμ_dens : μ = volume.withDensity fun x : ℝ ↦ p (⌈x⌉ - 1) :=
    uniformMeasure_conv_intCast_eq_withDensity p
  have hd_meas : Measurable fun x : ℝ ↦ p (⌈x⌉ - 1) :=
    Measurable.of_discrete.comp (Int.measurable_ceil.sub_const 1)
  have hμ_pdf : HasPDF (id : ℝ → ℝ) μ :=
    hasPDF_of_map_eq_withDensity measurable_id.aemeasurable _ hd_meas.aemeasurable
      (by rw [Measure.map_id, hμ_dens])
  have hμ_le : μ ≤ ENNReal.ofReal p.maxProb • volume := by
    rw [hμ_dens, ← withDensity_const]
    refine withDensity_mono (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← ENNReal.ofReal_toReal (p.apply_ne_top _)]
    exact ENNReal.ofReal_le_ofReal (apply_le_maxProb p _)
  have hμ_ess : ProbabilityTheory.densityEssSup μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ProbabilityTheory.densityEssSup_le_of_le_smul hμ_le)
  have hμ_dmax : ProbabilityTheory.densityMax μ ≤ p.maxProb :=
    ProbabilityTheory.densityMax_le_of_le_smul (maxProb_nonneg p) hμ_le
  have hν_mem : MemLp (id : ℝ → ℝ) 2 ν := hp.memLp_two_id_map_intCast
  have hu_mem : MemLp (id : ℝ → ℝ) 2 u := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact TauCeti.Probability.integrable_uniformMeasure
      ((continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hadd_meas : Measurable fun q : ℝ × ℝ ↦ q.1 + q.2 := measurable_fst.add measurable_snd
  have hμ_mem : MemLp (id : ℝ → ℝ) 2 μ := by
    change MemLp (id : ℝ → ℝ) 2 ((ν.prod u).map fun q : ℝ × ℝ ↦ q.1 + q.2)
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable hadd_meas.aemeasurable]
    exact (hν_mem.comp_fst u).add (hu_mem.comp_snd ν)
  have hμ_var : Var[id; μ] = Var[id; ν] + 1 / 12 := by
    change Var[id; (ν.prod u).map fun q : ℝ × ℝ ↦ q.1 + q.2] = Var[id; ν] + 1 / 12
    rw [ProbabilityTheory.variance_map measurable_id.aemeasurable hadd_meas.aemeasurable]
    change Var[fun q : ℝ × ℝ ↦ id q.1 + id q.2; ν.prod u] = Var[id; ν] + 1 / 12
    rw [ProbabilityTheory.variance_add_prod hν_mem hu_mem,
      TauCeti.Probability.variance_id_uniformMeasure zero_lt_one]
    norm_num
  have hstat := ProbabilityTheory.one_div_twelve_le_densityMax_sq_mul_variance_id hμ_mem hμ_ess
  have hvar_pos : 0 < Var[id; ν] := zero_lt_one.trans_le hvar
  have hvar_le : Var[id; μ] ≤ (13 / 12) * Var[id; ν] := by rw [hμ_var]; linarith
  have hdmax_sq : ProbabilityTheory.densityMax μ ^ 2 ≤ p.maxProb ^ 2 :=
    pow_le_pow_left₀ (ProbabilityTheory.densityMax_nonneg μ) hμ_dmax 2
  have hprod_ineq : 1 / 12 ≤ p.maxProb ^ 2 * ((13 / 12) * Var[id; ν]) :=
    hstat.trans ((mul_le_mul_of_nonneg_right hdmax_sq
      (ProbabilityTheory.variance_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left hvar_le (sq_nonneg _)))
  have h16 : (1 / (4 * Real.sqrt Var[id; ν])) ^ 2 ≤ p.maxProb ^ 2 := by
    have h13 : 1 / 13 ≤ p.maxProb ^ 2 * Var[id; ν] := by linarith
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hvar_pos.le,
      show (4 : ℝ) ^ 2 * Var[id; ν] = 16 * Var[id; ν] by norm_num, div_le_iff₀ (by positivity)]
    nlinarith [show (1 / 16 : ℝ) ≤ 1 / 13 by norm_num]
  have hsqrt := Real.sqrt_le_sqrt h16
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (maxProb_nonneg p)] at hsqrt

private lemma solve_geom_rec {a r c : ℝ} (h1r : 1 - r ≠ 0) (h : a = r * a + c) :
    a = c / (1 - r) :=
  (eq_div_iff h1r).mpr (by linarith)

private lemma tsum_nat_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' i : ℕ, (i : ℝ) * r ^ i = r / (1 - r) ^ 2 := by
  have hs0 := summable_geometric_of_lt_one hr0 hr1
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hs1 : Summable fun i : ℕ ↦ (i : ℝ) * r ^ i := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hrn
  have hsplit := hs1.tsum_eq_zero_add
  have hterm : (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * r ^ (i + 1)) =
      fun i : ℕ ↦ r * ((i : ℝ) * r ^ i) + r * r ^ i := by ext i; push_cast; ring
  rw [Nat.cast_zero, zero_mul, zero_add, hterm, (hs1.mul_left r).tsum_add (hs0.mul_left r),
    tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at hsplit
  exact (solve_geom_rec (sub_pos.mpr hr1).ne' hsplit).trans
    (by rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring)

private lemma tsum_nat_sq_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' i : ℕ, (i : ℝ) ^ 2 * r ^ i = r * (1 + r) / (1 - r) ^ 3 := by
  have hs0 := summable_geometric_of_lt_one hr0 hr1
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hs1 : Summable fun i : ℕ ↦ (i : ℝ) * r ^ i := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hrn
  have hs2 : Summable fun i : ℕ ↦ (i : ℝ) ^ 2 * r ^ i :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hrn
  have hsplit := hs2.tsum_eq_zero_add
  have hterm : (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ 2 * r ^ (i + 1)) =
      fun i : ℕ ↦ r * ((i : ℝ) ^ 2 * r ^ i) + (2 * r * ((i : ℝ) * r ^ i) + r * r ^ i) := by
    ext i; push_cast; ring
  rw [Nat.cast_zero, zero_pow two_ne_zero, zero_mul, zero_add, hterm,
    (hs2.mul_left r).tsum_add ((hs1.mul_left (2 * r)).add (hs0.mul_left r)),
    (hs1.mul_left (2 * r)).tsum_add (hs0.mul_left r), tsum_mul_left, tsum_mul_left,
    tsum_mul_left, tsum_nat_mul_geom hr0 hr1, tsum_geometric_of_lt_one hr0 hr1] at hsplit
  refine (solve_geom_rec (sub_pos.mpr hr1).ne' hsplit).trans ?_
  field_simp; ring

private lemma geom_tsum_sub_div {a₀ S : ℝ} (ha₀ : 0 < a₀) (hlt : a₀ < S) :
    ∑' i : ℕ, a₀ * (1 - a₀ / S) ^ i = S := by
  have hr0 : 0 < 1 - a₀ / S := sub_pos.mpr ((div_lt_one (ha₀.trans hlt)).mpr hlt)
  have hr1 : 1 - a₀ / S < 1 := sub_lt_self 1 (div_pos ha₀ (ha₀.trans hlt))
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1,
    show 1 - (1 - a₀ / S) = a₀ / S by ring, inv_div, mul_div_cancel₀ _ ha₀.ne']

private lemma nat_mul_succ_le_mul {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha_anti : Antitone a)
    (ha_lc : ∀ i : ℕ, a i * a (i + 2) ≤ a (i + 1) ^ 2) {u v : ℕ} (huv : u ≤ v) :
    a (v + 1) * a u ≤ a v * a (u + 1) := by
  set n : ℕ := v - u
  rw [show v = u + n by omega]; clear huv
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    by_cases hz : a (u + n + 1) = 0
    · have h0 : a (u + (n + 1) + 1) = 0 :=
        le_antisymm ((ha_anti (by omega : u + n + 1 ≤ u + (n + 1) + 1)).trans_eq hz) (ha_nn _)
      rw [h0, zero_mul]; exact mul_nonneg (ha_nn _) (ha_nn _)
    · have hpos : 0 < a (u + n + 1) := lt_of_le_of_ne (ha_nn _) (Ne.symm hz)
      have hsq := ha_lc (u + n)
      rw [show u + n + 2 = u + (n + 1) + 1 by omega,
        show u + n + 1 = u + (n + 1) by omega] at hsq
      have h1 : a (u + n + 1) * (a (u + (n + 1) + 1) * a u) ≤
          a (u + (n + 1) + 1) * (a (u + n) * a (u + 1)) := by
        rw [show a (u + n + 1) * (a (u + (n + 1) + 1) * a u) =
          a (u + (n + 1) + 1) * (a (u + n + 1) * a u) by ring]
        exact mul_le_mul_of_nonneg_left ih (ha_nn _)
      have h2 : a (u + (n + 1) + 1) * (a (u + n) * a (u + 1)) ≤
          a (u + n + 1) * (a (u + (n + 1)) * a (u + 1)) := by
        rw [show a (u + (n + 1) + 1) * (a (u + n) * a (u + 1)) =
          (a (u + n) * a (u + (n + 1) + 1)) * a (u + 1) by ring]
        refine (mul_le_mul_of_nonneg_right hsq (ha_nn _)).trans_eq ?_
        rw [show u + n + 1 = u + (n + 1) by omega]; ring
      exact le_of_mul_le_mul_left (h1.trans h2) hpos

private lemma single_crossing_geom {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha_anti : Antitone a)
    (ha_lc : ∀ i : ℕ, a i * a (i + 2) ≤ a (i + 1) ^ 2) (ha_sum : Summable a)
    (ha0 : 0 < a 0) (ha0_lt : a 0 < ∑' i : ℕ, a i) :
    ∃ k₀ : ℕ, (∀ i < k₀, a 0 * (1 - a 0 / ∑' j, a j) ^ i ≤ a i) ∧
      (∀ i ≥ k₀, a i ≤ a 0 * (1 - a 0 / ∑' j, a j) ^ i) := by
  classical
  set S : ℝ := ∑' j : ℕ, a j; set r : ℝ := 1 - a 0 / S
  let g : ℕ → ℝ := fun i ↦ a 0 * r ^ i
  have hr0 : 0 < r := sub_pos.mpr ((div_lt_one (ha0.trans ha0_lt)).mpr ha0_lt)
  have hr1 : r < 1 := sub_lt_self 1 (div_pos ha0 (ha0.trans ha0_lt))
  have hg_tsum : ∑' i : ℕ, g i = S := geom_tsum_sub_div ha0 ha0_lt
  by_cases hex : ∃ i : ℕ, a i < g i
  · let k₀ := Nat.find hex
    have hk₀_lt : a k₀ < g k₀ := Nat.find_spec hex
    have hk₀_min : ∀ i < k₀, g i ≤ a i := fun i hi ↦ not_lt.mp (Nat.find_min hex hi)
    have hk₀_pos : 0 < k₀ := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hk₀_lt; simp [g] at hk₀_lt
    have hpred_pos : 0 < a (k₀ - 1) :=
      (mul_pos ha0 (pow_pos hr0 _)).trans_le (hk₀_min (k₀ - 1) (Nat.sub_lt hk₀_pos zero_lt_one))
    have hratio : a k₀ < r * a (k₀ - 1) := by
      have hg_step : g k₀ = r * g (k₀ - 1) := by
        dsimp [g]; nth_rw 1 [← Nat.sub_add_cancel hk₀_pos]; rw [pow_succ]; ring
      exact hk₀_lt.trans_le (hg_step.trans_le (mul_le_mul_of_nonneg_left
        (hk₀_min (k₀ - 1) (Nat.sub_lt hk₀_pos zero_lt_one)) hr0.le))
    refine ⟨k₀, hk₀_min, fun i hi ↦ ?_⟩
    set n : ℕ := i - k₀
    rw [show i = k₀ + n by omega]; clear hi
    induction n with
    | zero => exact hk₀_lt.le
    | succ n ih =>
      have hcross := nat_mul_succ_le_mul ha_nn ha_anti ha_lc (show k₀ - 1 ≤ k₀ + n by omega)
      rw [Nat.sub_add_cancel hk₀_pos] at hcross
      have ha_step : a (k₀ + (n + 1)) ≤ r * a (k₀ + n) := by
        rw [← add_assoc]; refine le_of_mul_le_mul_right ?_ hpred_pos
        calc
          a (k₀ + n + 1) * a (k₀ - 1) ≤ a (k₀ + n) * a k₀ := hcross
          _ ≤ a (k₀ + n) * (r * a (k₀ - 1)) := mul_le_mul_of_nonneg_left hratio.le (ha_nn _)
          _ = r * a (k₀ + n) * a (k₀ - 1) := by ring
      have hg_step : g (k₀ + (n + 1)) = r * g (k₀ + n) := by
        dsimp [g]; rw [← add_assoc, pow_succ]; ring
      exact ha_step.trans ((mul_le_mul_of_nonneg_left ih hr0.le).trans_eq hg_step.symm)
  · push Not at hex
    refine ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun i _ ↦ ?_⟩
    by_contra! hlt
    have htsum_lt := Summable.tsum_lt_tsum_of_nonneg
      (fun j ↦ mul_nonneg ha0.le (pow_nonneg hr0.le j)) hex hlt ha_sum
    linarith

private lemma antitone_logConcave_geom_sq_le {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i)
    (ha_anti : Antitone a) (ha_lc : ∀ i : ℕ, a i * a (i + 2) ≤ a (i + 1) ^ 2)
    (ha_sum : Summable a) (ha0 : 0 < a 0) :
    a 0 * (∑' i, a i) ^ 2 / (2 * (∑' i, a i) - a 0) ≤ ∑' i : ℕ, a i ^ 2 := by
  set S : ℝ := ∑' i : ℕ, a i
  have ha0_le_S : a 0 ≤ S := by
    simpa [S] using ha_sum.sum_le_tsum (Finset.range 1) (fun _ _ ↦ ha_nn _)
  have ha_sq_sum : Summable fun i : ℕ ↦ a i ^ 2 :=
    (ha_sum.mul_left (a 0)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (ha_anti i.zero_le) (ha_nn i))
  rcases ha0_le_S.eq_or_lt with hEq | hlt
  · have hsingle := ha_sq_sum.sum_le_tsum (Finset.range 1) (fun _ _ ↦ sq_nonneg _)
    simp only [Finset.sum_range_one] at hsingle
    rwa [show a 0 * S ^ 2 / (2 * S - a 0) = a 0 ^ 2 by
      rw [← hEq]; have h0 := ha0.ne'; field_simp; ring]
  · set r : ℝ := 1 - a 0 / S
    let g : ℕ → ℝ := fun i ↦ a 0 * r ^ i
    have hr0 : 0 < r := sub_pos.mpr ((div_lt_one (ha0.trans hlt)).mpr hlt)
    have hr1 : r < 1 := sub_lt_self 1 (div_pos ha0 (ha0.trans hlt))
    have hg_sum : Summable g := (summable_geometric_of_lt_one hr0.le hr1).mul_left (a 0)
    have hg_tsum : ∑' i : ℕ, g i = S := geom_tsum_sub_div ha0 hlt
    have hr2_lt : r ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one r).mpr (by rwa [abs_of_pos hr0])
    have hterm : (fun i : ℕ ↦ g i ^ 2) = fun i ↦ a 0 ^ 2 * (r ^ 2) ^ i := by
      ext i; dsimp [g]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 2]
    have hg_sq_sum : Summable fun i : ℕ ↦ g i ^ 2 := by
      rw [hterm]; exact (summable_geometric_of_lt_one (sq_nonneg r) hr2_lt).mul_left (a 0 ^ 2)
    have hg_sq_tsum : ∑' i : ℕ, g i ^ 2 = a 0 * S ^ 2 / (2 * S - a 0) := by
      rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2_lt]
      have hS0 : S ≠ 0 := (ha0.trans hlt).ne'; have h2S : 2 * S - a 0 ≠ 0 := by linarith
      have hden : 1 - r ^ 2 = a 0 * (2 * S - a 0) / S ^ 2 := by dsimp [r]; field_simp; ring
      rw [hden]; have h0 : a 0 ≠ 0 := ha0.ne'; field_simp
    obtain ⟨k₀, hk₀_left, hk₀_right⟩ := single_crossing_geom ha_nn ha_anti ha_lc ha_sum ha0 hlt
    let c : ℝ := g k₀
    have hdiff_nn : ∀ i : ℕ, 0 ≤ a i ^ 2 - g i ^ 2 - 2 * c * (a i - g i) := fun i ↦ by
      rw [show a i ^ 2 - g i ^ 2 - 2 * c * (a i - g i) = (a i + g i - 2 * c) * (a i - g i) by
        ring]
      by_cases hi : i < k₀
      · have := hk₀_left i hi
        have := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hi.le) ha0.le
        exact mul_nonneg (by linarith) (by linarith)
      · have := hk₀_right i (not_lt.mp hi)
        have := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr0.le hr1.le (not_lt.mp hi)) ha0.le
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have htsum_nn : 0 ≤ ∑' i : ℕ, (a i ^ 2 - g i ^ 2 - 2 * c * (a i - g i)) :=
      tsum_nonneg hdiff_nn
    rw [(ha_sq_sum.sub hg_sq_sum).tsum_sub ((ha_sum.sub hg_sum).mul_left (2 * c)),
      ha_sq_sum.tsum_sub hg_sq_sum, tsum_mul_left, ha_sum.tsum_sub hg_sum, hg_tsum] at htsum_nn
    linarith [hg_sq_tsum]

private lemma antitone_logConcave_geom_moment_le {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i)
    (ha_anti : Antitone a) (ha_lc : ∀ i : ℕ, a i * a (i + 2) ≤ a (i + 1) ^ 2)
    (ha_sum : Summable a) (ha_sq_sum : Summable fun i : ℕ ↦ (i : ℝ) ^ 2 * a i)
    (ha0 : 0 < a 0) (ha0_lt : a 0 < ∑' i : ℕ, a i) :
    ∑' i : ℕ, (i : ℝ) ^ 2 * a i ≤
      a 0 * (1 - a 0 / ∑' i, a i) * (1 + (1 - a 0 / ∑' i, a i)) /
        (1 - (1 - a 0 / ∑' i, a i)) ^ 3 := by
  set S : ℝ := ∑' i : ℕ, a i; set r : ℝ := 1 - a 0 / S
  let g : ℕ → ℝ := fun i ↦ a 0 * r ^ i
  have hr0 : 0 < r := sub_pos.mpr ((div_lt_one (ha0.trans ha0_lt)).mpr ha0_lt)
  have hr1 : r < 1 := sub_lt_self 1 (div_pos ha0 (ha0.trans ha0_lt))
  have hg_sum : Summable g := (summable_geometric_of_lt_one hr0.le hr1).mul_left (a 0)
  have hg_tsum : ∑' i : ℕ, g i = S := geom_tsum_sub_div ha0 ha0_lt
  have hterm : (fun i : ℕ ↦ (i : ℝ) ^ 2 * g i) = fun i : ℕ ↦ a 0 * ((i : ℝ) ^ 2 * r ^ i) := by
    ext i; dsimp [g]; ring
  have hg_sq_sum : Summable fun i : ℕ ↦ (i : ℝ) ^ 2 * g i := by
    rw [hterm]
    exact (summable_pow_mul_geometric_of_norm_lt_one 2
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr0])).mul_left (a 0)
  have hg_sq_tsum : ∑' i : ℕ, (i : ℝ) ^ 2 * g i = a 0 * r * (1 + r) / (1 - r) ^ 3 := by
    rw [hterm, tsum_mul_left, tsum_nat_sq_mul_geom hr0.le hr1]; ring
  obtain ⟨k₀, hk₀_left, hk₀_right⟩ := single_crossing_geom ha_nn ha_anti ha_lc ha_sum ha0 ha0_lt
  have hdiff_nonpos : ∀ i : ℕ,
      (i : ℝ) ^ 2 * a i - (i : ℝ) ^ 2 * g i - (k₀ : ℝ) ^ 2 * (a i - g i) ≤ 0 := fun i ↦ by
    rw [show (i : ℝ) ^ 2 * a i - (i : ℝ) ^ 2 * g i - (k₀ : ℝ) ^ 2 * (a i - g i) =
      ((i : ℝ) ^ 2 - (k₀ : ℝ) ^ 2) * (a i - g i) by ring]
    by_cases hi : i < k₀
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (pow_le_pow_left₀ (Nat.cast_nonneg i) (by exact_mod_cast hi.le) 2))
        (sub_nonneg.mpr (hk₀_left i hi))
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg k₀)
          (by exact_mod_cast not_lt.mp hi) 2))
        (sub_nonpos.mpr (hk₀_right i (not_lt.mp hi)))
  have htsum_nonpos : ∑' i : ℕ,
      ((i : ℝ) ^ 2 * a i - (i : ℝ) ^ 2 * g i - (k₀ : ℝ) ^ 2 * (a i - g i)) ≤ 0 := by
    have hneg : 0 ≤
        ∑' i : ℕ, -((i : ℝ) ^ 2 * a i - (i : ℝ) ^ 2 * g i - (k₀ : ℝ) ^ 2 * (a i - g i)) :=
      tsum_nonneg fun i ↦ neg_nonneg.mpr (hdiff_nonpos i)
    rw [tsum_neg] at hneg; linarith
  rw [(ha_sq_sum.sub hg_sq_sum).tsum_sub ((ha_sum.sub hg_sum).mul_left ((k₀ : ℝ) ^ 2)),
    ha_sq_sum.tsum_sub hg_sq_sum, tsum_mul_left, ha_sum.tsum_sub hg_sum, hg_tsum] at htsum_nonpos
  linarith [hg_sq_tsum]

private lemma titu_two {x y u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (x + y) ^ 2 / (u + v) ≤ x ^ 2 / u + y ^ 2 / v := by
  rw [div_add_div _ _ hu.ne' hv.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x * v - y * u)]

private lemma tsum_nat_add_sub_shift {f : ℤ → ℝ} (hf : Summable f) (m : ℤ) :
    (∑' i : ℕ, f (m + (i : ℤ))) + (∑' j : ℕ, f (m - (j : ℤ))) = (∑' k : ℤ, f k) + f m := by
  have hf_shift : Summable fun j : ℤ ↦ f (m + j) := (Equiv.addLeft m).summable_iff.mpr hf
  have hnat : Summable fun n : ℕ ↦ f (m + (n : ℤ)) := hf_shift.comp_injective Nat.cast_injective
  have hneg : Summable fun n : ℕ ↦ f (m - (n : ℤ)) :=
    (hf_shift.comp_injective (neg_injective.comp Nat.cast_injective)).congr
      fun n ↦ by simp [sub_eq_add_neg]
  have hcomb := tsum_nat_add_neg hf_shift
  simp only [add_zero, ← sub_eq_add_neg] at hcomb
  have hshift := (Equiv.addLeft m).tsum_eq f
  simp only [Equiv.coe_addLeft] at hshift
  rw [← hnat.tsum_add hneg, hcomb, hshift]

private lemma alg_tail_sq {M S x : ℝ} (hS : S = M + x) (hd : M + 2 * x ≠ 0) :
    M * S ^ 2 / (2 * S - M) = M ^ 2 + M * x ^ 2 / (M + 2 * x) := by
  rw [hS, show 2 * (M + x) - M = M + 2 * x by ring,
    show M ^ 2 + M * x ^ 2 / (M + 2 * x) = (M ^ 2 * (M + 2 * x) + M * x ^ 2) / (M + 2 * x) by
      rw [add_div, mul_div_cancel_right₀ _ hd]]
  congr 1; ring

private lemma tsum_sq_ge_half_maxProb {p : PMF ℤ} (hp : p.IsIntLogConcave) :
    p.maxProb / 2 ≤ ∑' k : ℤ, (p k).toReal ^ 2 := by
  let m := p.rightMode; set M := p.maxProb
  have hM_pos : 0 < M := maxProb_pos p
  let aR : ℕ → ℝ := fun i ↦ (p (m + (i : ℤ))).toReal
  let aL : ℕ → ℝ := fun j ↦ (p (m - (j : ℤ))).toReal
  have haR_anti : Antitone aR := antitone_nat_of_succ_le fun n ↦ by
    have h := hp.apply_succ_le_apply_of_rightMode_le (show m ≤ m + (n : ℤ) by omega)
    simpa [aR, Nat.cast_succ, add_assoc] using ENNReal.toReal_mono (p.apply_ne_top _) h
  have haL_anti : Antitone aL := antitone_nat_of_succ_le fun n ↦ by
    have h := hp.apply_le_apply_succ_of_lt_rightMode (show m - ((n + 1 : ℕ) : ℤ) < m by omega)
    rw [show m - ((n + 1 : ℕ) : ℤ) + 1 = m - (n : ℤ) by omega] at h
    exact ENNReal.toReal_mono (p.apply_ne_top _) h
  have haR_lc : ∀ i : ℕ, aR i * aR (i + 2) ≤ aR (i + 1) ^ 2 := fun i ↦ by
    have h := hp.toReal_sq_ge (m + ((i + 1 : ℕ) : ℤ))
    rwa [show m + ((i + 1 : ℕ) : ℤ) - 1 = m + (i : ℤ) by omega,
      show m + ((i + 1 : ℕ) : ℤ) + 1 = m + ((i + 2 : ℕ) : ℤ) by omega] at h
  have haL_lc : ∀ j : ℕ, aL j * aL (j + 2) ≤ aL (j + 1) ^ 2 := fun j ↦ by
    have h := hp.toReal_sq_ge (m - ((j + 1 : ℕ) : ℤ))
    rw [show m - ((j + 1 : ℕ) : ℤ) - 1 = m - ((j + 2 : ℕ) : ℤ) by omega,
      show m - ((j + 1 : ℕ) : ℤ) + 1 = m - (j : ℤ) by omega, mul_comm] at h; exact h
  have haR_sum : Summable aR := p.summable_toReal.comp_injective fun _ _ h ↦ by omega
  have haL_sum : Summable aL := p.summable_toReal.comp_injective fun _ _ h ↦ by omega
  have haR0' : (p (m + ((0 : ℕ) : ℤ))).toReal = M := by simpa [M] using apply_rightMode p
  have haL0' : (p (m - ((0 : ℕ) : ℤ))).toReal = M := by simpa [M] using apply_rightMode p
  have hboundR := antitone_logConcave_geom_sq_le (fun _ ↦ ENNReal.toReal_nonneg) haR_anti haR_lc
    haR_sum (haR0'.symm ▸ hM_pos)
  have hboundL := antitone_logConcave_geom_sq_le (fun _ ↦ ENNReal.toReal_nonneg) haL_anti haL_lc
    haL_sum (haL0'.symm ▸ hM_pos)
  rw [haR0'] at hboundR; rw [haL0'] at hboundL
  set SR := ∑' i : ℕ, aR i; set SL := ∑' j : ℕ, aL j
  change M * SR ^ 2 / (2 * SR - M) ≤ ∑' i : ℕ, aR i ^ 2 at hboundR
  change M * SL ^ 2 / (2 * SL - M) ≤ ∑' j : ℕ, aL j ^ 2 at hboundL
  have hS_sum : SR + SL = 1 + M := by
    have h := tsum_nat_add_sub_shift p.summable_toReal m
    rwa [tsum_toReal_eq_one p, apply_rightMode p] at h
  have hp_sq_sum : Summable fun k : ℤ ↦ (p k).toReal ^ 2 :=
    p.summable_toReal.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
      rw [sq]; exact mul_le_of_le_one_right ENNReal.toReal_nonneg (toReal_apply_le_one p k)
  have hsq_sum : (∑' i : ℕ, aR i ^ 2) + (∑' j : ℕ, aL j ^ 2) =
      (∑' k : ℤ, (p k).toReal ^ 2) + M ^ 2 := by
    have h := tsum_nat_add_sub_shift hp_sq_sum m; rwa [apply_rightMode p] at h
  set x := SR - M; set y := SL - M
  have hx_nn : 0 ≤ x := by
    have h0 := haR_sum.sum_le_tsum (Finset.range 1) (fun _ _ ↦ ENNReal.toReal_nonneg)
    simp only [Finset.sum_range_one] at h0; rw [haR0'] at h0; linarith
  have hy_nn : 0 ≤ y := by
    have h0 := haL_sum.sum_le_tsum (Finset.range 1) (fun _ _ ↦ ENNReal.toReal_nonneg)
    simp only [Finset.sum_range_one] at h0; rw [haL0'] at h0; linarith
  rw [alg_tail_sq (show SR = M + x by ring) (by linarith)] at hboundR
  rw [alg_tail_sq (show SL = M + y by ring) (by linarith)] at hboundL
  have htitu := titu_two (x := x) (y := y) (u := M + 2 * x) (v := M + 2 * y)
    (by linarith) (by linarith)
  rw [show x + y = 1 - M by linarith, show M + 2 * x + (M + 2 * y) = 2 by linarith] at htitu
  have hM_mul := mul_le_mul_of_nonneg_left htitu hM_pos.le
  have hcombine : M ^ 2 + M * (1 - M) ^ 2 / 2 ≤ ∑' k : ℤ, (p k).toReal ^ 2 := by
    have hmul_eq : M * (x ^ 2 / (M + 2 * x) + y ^ 2 / (M + 2 * y)) =
        M * x ^ 2 / (M + 2 * x) + M * y ^ 2 / (M + 2 * y) := by ring
    have h1 : M * (1 - M) ^ 2 / 2 = M * ((1 - M) ^ 2 / 2) := by ring
    linarith
  have hcube : 0 ≤ M ^ 3 / 2 := by positivity
  linarith [show M ^ 2 + M * (1 - M) ^ 2 / 2 - M / 2 = M ^ 3 / 2 by ring]

private lemma toMeasure_prod_eq (p q : PMF ℤ) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  have h1 : ∀ z : ℤ × ℤ,
      (p.prod q).toMeasure {z} = (p.toMeasure.prod q.toMeasure) {z} := fun z ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
      show ({z} : Set (ℤ × ℤ)) = {z.1} ×ˢ {z.2} by ext ⟨_, _⟩; simp [Prod.ext_iff],
      Measure.prod_prod, p.toMeasure_apply_singleton _ (measurableSet_singleton _),
      q.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  refine Measure.ext fun s _ ↦ ?_
  rw [← (p.prod q).toMeasure.sum_smul_dirac, ← (p.toMeasure.prod q.toMeasure).sum_smul_dirac]
  congr 2; ext z; rw [h1 z]

private lemma map_intCast_toMeasure_subConv (p q : PMF ℤ) :
    (p.subConv q).toMeasure.map (Int.cast : ℤ → ℝ) =
      (p.toMeasure.map (Int.cast : ℤ → ℝ)) ∗
        ((q.toMeasure.map (Int.cast : ℤ → ℝ)).map Neg.neg) := by
  rw [PMF.subConv_def p q, ← PMF.toMeasure_map (fun xy : ℤ × ℤ ↦ xy.1 - xy.2)
    (p.prod q) Measurable.of_discrete, toMeasure_prod_eq,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hfun : ((Int.cast : ℤ → ℝ) ∘ fun xy : ℤ × ℤ ↦ xy.1 - xy.2) =
      (fun w : ℝ × ℝ ↦ w.1 + w.2) ∘ Prod.map (Int.cast : ℤ → ℝ) (fun y : ℤ ↦ -(y : ℝ)) := by
    ext ⟨_, _⟩; simp [sub_eq_add_neg]
  have hadd : Measurable fun w : ℝ × ℝ ↦ w.1 + w.2 := measurable_fst.add measurable_snd
  have hneg : (q.toMeasure.map fun y : ℤ ↦ -(y : ℝ)) =
      (q.toMeasure.map (Int.cast : ℤ → ℝ)).map Neg.neg := by
    rw [Measure.map_map measurable_neg Measurable.of_discrete]; rfl
  rw [hfun, ← Measure.map_map hadd ((Measurable.of_discrete).prodMap Measurable.of_discrete),
    ← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete, hneg]; rfl

private lemma subConv_self_symm (p : PMF ℤ) (k : ℤ) : p.subConv p (-k) = p.subConv p k := by
  rw [PMF.subConv_apply, PMF.subConv_apply,
    ← (Equiv.subRight k).tsum_eq fun x ↦ p x * p (x - -k)]
  exact tsum_congr fun x ↦ by simp [Equiv.subRight_apply, show x - k - -k = x by omega, mul_comm]

private lemma subConv_self_zero_toReal (p : PMF ℤ) :
    ((p.subConv p) 0).toReal = ∑' k : ℤ, (p k).toReal ^ 2 := by
  rw [PMF.subConv_apply, ENNReal.tsum_toReal_eq fun _ ↦
    ENNReal.mul_ne_top (p.apply_ne_top _) (p.apply_ne_top _)]
  exact tsum_congr fun x ↦ by rw [sub_zero, ENNReal.toReal_mul, sq]

private lemma subConv_self_apply_le_zero (p : PMF ℤ) (z : ℤ) :
    ((p.subConv p) z).toReal ≤ ((p.subConv p) 0).toReal := by
  rw [PMF.subConv_apply, ENNReal.tsum_toReal_eq
    (fun _ ↦ ENNReal.mul_ne_top (p.apply_ne_top _) (p.apply_ne_top _)), subConv_self_zero_toReal]
  have hp_sq : Summable fun x : ℤ ↦ (p x).toReal ^ 2 :=
    p.summable_toReal.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ by
      rw [sq]; exact mul_le_of_le_one_right ENNReal.toReal_nonneg (toReal_apply_le_one p x)
  have hp_sq_shift : Summable fun x : ℤ ↦ (p (x - z)).toReal ^ 2 :=
    (Equiv.subRight z).summable_iff.mpr hp_sq
  have hprod_sum : Summable fun x : ℤ ↦ (p x).toReal * (p (x - z)).toReal :=
    p.summable_toReal.of_nonneg_of_le
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (toReal_apply_le_one p _))
  have h2 := (hprod_sum.mul_left 2).tsum_le_tsum
    (fun x ↦ by nlinarith [sq_nonneg ((p x).toReal - (p (x - z)).toReal)]) (hp_sq.add hp_sq_shift)
  have hshift : ∑' x : ℤ, (p (x - z)).toReal ^ 2 = ∑' x : ℤ, (p x).toReal ^ 2 :=
    (Equiv.subRight z).tsum_eq fun x ↦ (p x).toReal ^ 2
  rw [tsum_mul_left, hp_sq.tsum_add hp_sq_shift, hshift] at h2
  rw [tsum_congr fun _ ↦ ENNReal.toReal_mul]; linarith

private lemma subConv_self_var_eq {p : PMF ℤ} (hp : p.IsIntLogConcave) :
    Var[id; (p.subConv p).toMeasure.map (Int.cast : ℤ → ℝ)] =
      2 * Var[id; p.toMeasure.map (Int.cast : ℤ → ℝ)] := by
  have hp_mem := hp.memLp_two_id_map_intCast
  have hp_neg_mem : MemLp (id : ℝ → ℝ) 2 ((p.toMeasure.map (Int.cast : ℤ → ℝ)).map Neg.neg) := by
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable measurable_neg.aemeasurable]
    exact hp_mem.neg
  have hadd : Measurable fun w : ℝ × ℝ ↦ w.1 + w.2 := measurable_fst.add measurable_snd
  rw [map_intCast_toMeasure_subConv]
  change Var[id; ((p.toMeasure.map (Int.cast : ℤ → ℝ)).prod
    ((p.toMeasure.map (Int.cast : ℤ → ℝ)).map Neg.neg)).map fun w : ℝ × ℝ ↦ w.1 + w.2] = _
  rw [ProbabilityTheory.variance_map measurable_id.aemeasurable hadd.aemeasurable]
  change Var[fun w : ℝ × ℝ ↦ id w.1 + id w.2; _] = _
  rw [ProbabilityTheory.variance_add_prod hp_mem hp_neg_mem,
    ProbabilityTheory.variance_id_map measurable_neg.aemeasurable,
    show (Neg.neg : ℝ → ℝ) = -id by rfl, ProbabilityTheory.variance_neg]; ring

private lemma subConv_self_var_tsum {p : PMF ℤ} (hp : p.IsIntLogConcave) :
    Var[id; (p.subConv p).toMeasure.map (Int.cast : ℤ → ℝ)] =
      2 * ∑' j : ℕ, (j : ℝ) ^ 2 * ((p.subConv p) j).toReal := by
  let q : PMF ℤ := p.subConv p; have hq : q.IsIntLogConcave := hp.subConv hp
  have hq_symm : ∀ k : ℤ, q (-k) = q k := subConv_self_symm p
  have hq_mean : ∫ k : ℤ, (k : ℝ) ∂q.toMeasure = 0 := by
    rw [PMF.integral_eq_tsum _ _ hq.integrable_intCast]
    have hneg : ∑' k : ℤ, (q (-k)).toReal • ((-k : ℤ) : ℝ) =
        -(∑' k : ℤ, (q k).toReal • (k : ℝ)) := by
      rw [← tsum_neg]; exact tsum_congr fun k ↦ by simp [hq_symm k, smul_eq_mul]
    have heq := (Equiv.neg ℤ).tsum_eq fun k : ℤ ↦ (q k).toReal • (k : ℝ)
    simp only [Equiv.neg_apply] at heq; rw [heq] at hneg; linarith
  have hq_sq_int : Integrable (fun k : ℤ ↦ (k : ℝ) ^ 2) q.toMeasure :=
    (memLp_two_iff_integrable_sq (Measurable.of_discrete).aestronglyMeasurable).mp
      ((memLp_map_measure_iff measurable_id.aestronglyMeasurable
        (Measurable.of_discrete).aemeasurable).mp hq.memLp_two_id_map_intCast)
  rw [ProbabilityTheory.variance_id_map (Measurable.of_discrete).aemeasurable,
    ProbabilityTheory.variance_of_integral_eq_zero (Measurable.of_discrete).aemeasurable hq_mean,
    PMF.integral_eq_tsum _ _ hq_sq_int]
  have hsum_sq : Summable fun k : ℤ ↦ (q k).toReal * (k : ℝ) ^ 2 :=
    (hq.summable_rpow_abs_mul 2).congr fun k ↦ by rw [Real.rpow_two, sq_abs, mul_comm]
  have hsplit := tsum_nat_add_sub_shift hsum_sq 0
  simp only [zero_add, zero_sub, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hsplit
  have hneg_eq : ∑' j : ℕ, (q (-(j : ℤ))).toReal * ((-(j : ℤ) : ℤ) : ℝ) ^ 2 =
      ∑' j : ℕ, (j : ℝ) ^ 2 * (q j).toReal := tsum_congr fun j ↦ by simp [hq_symm j, mul_comm]
  have hpos_eq : ∑' i : ℕ, (q (i : ℤ)).toReal * ((i : ℤ) : ℝ) ^ 2 =
      ∑' j : ℕ, (j : ℝ) ^ 2 * (q j).toReal := tsum_congr fun j ↦ by simp [mul_comm]
  rw [hpos_eq, hneg_eq] at hsplit
  have hsmul : ∑' k : ℤ, (q k).toReal • (k : ℝ) ^ 2 = ∑' k : ℤ, (q k).toReal * (k : ℝ) ^ 2 :=
    tsum_congr fun k ↦ smul_eq_mul _ _
  linarith [hsmul]

/-- **Bobkov–Marsiglietti–Melbourne upper bound (2022)**: for every integer log-concave
`p : PMF ℤ` with strictly positive variance,
`p.maxProb ≤ 1 / √Var[id; p.toMeasure.map Int.cast]`. -/
theorem IsIntLogConcave.maxProb_le_one_div_stdDev {p : PMF ℤ} (hp : p.IsIntLogConcave)
    (hvar : 0 < ProbabilityTheory.variance (id : ℝ → ℝ) (p.toMeasure.map Int.cast)) :
    p.maxProb ≤
      1 / Real.sqrt (ProbabilityTheory.variance (id : ℝ → ℝ) (p.toMeasure.map Int.cast)) := by
  let q : PMF ℤ := p.subConv p; have hq : q.IsIntLogConcave := hp.subConv hp
  have hq_symm : ∀ k : ℤ, q (-k) = q k := subConv_self_symm p
  have hq_max0 : (q 0).toReal = q.maxProb :=
    le_antisymm (apply_le_maxProb q 0)
      (csSup_le (Set.range_nonempty _) fun _ ⟨z, hz⟩ ↦ hz ▸ subConv_self_apply_le_zero p z)
  have hq_var_eq : Var[id; q.toMeasure.map (Int.cast : ℤ → ℝ)] =
      2 * Var[id; p.toMeasure.map (Int.cast : ℤ → ℝ)] := subConv_self_var_eq hp
  have hq_var_tsum : Var[id; q.toMeasure.map (Int.cast : ℤ → ℝ)] =
      2 * ∑' j : ℕ, (j : ℝ) ^ 2 * (q j).toReal := subConv_self_var_tsum hp
  let a : ℕ → ℝ := fun j ↦ (q (j : ℤ)).toReal
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun j ↦ by
    have h := unimodal_right_of_mode hq hq_max0 j
    simpa [a, Nat.cast_succ, zero_add] using ENNReal.toReal_mono (q.apply_ne_top _) h
  have ha_lc : ∀ i : ℕ, a i * a (i + 2) ≤ a (i + 1) ^ 2 := fun i ↦ by
    have h := hq.toReal_sq_ge ((i + 1 : ℕ) : ℤ)
    rwa [show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by omega,
      show ((i + 1 : ℕ) : ℤ) + 1 = ((i + 2 : ℕ) : ℤ) by omega] at h
  have ha_sum : Summable a := q.summable_toReal.comp_injective Nat.cast_injective
  have ha_sq_sum : Summable fun j : ℕ ↦ (j : ℝ) ^ 2 * a j :=
    ((hq.summable_rpow_abs_mul 2).comp_injective Nat.cast_injective).congr
      fun j ↦ by simp [a, sq_abs]
  set Mq := a 0
  have hMq_pos : 0 < Mq := by simpa [Mq, a, hq_max0] using maxProb_pos q
  have hMq_lt_one : Mq < 1 := by
    refine lt_of_le_of_ne (toReal_apply_le_one q 0) fun h1 ↦ ?_
    have hq0 : q 0 = 1 := by
      rw [← ENNReal.ofReal_toReal (q.apply_ne_top 0), show (q 0).toReal = 1 from h1,
        ENNReal.ofReal_one]
    have hq_pure : q = PMF.pure 0 := PMF.ext fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simp [hq0]
      · have hnot : k ∉ q.support := by rw [(PMF.apply_eq_one_iff q 0).mp hq0]; simpa using hk
        rw [(q.apply_eq_zero_iff k).mpr hnot, PMF.pure_apply]; simp [hk]
    have hvar0 : Var[id; q.toMeasure.map (Int.cast : ℤ → ℝ)] = 0 := by
      rw [hq_pure, PMF.toMeasure_pure, Measure.map_dirac (0 : ℤ),
        ProbabilityTheory.variance_dirac]
    linarith [hq_var_eq]
  have hS_eq : ∑' j : ℕ, a j = (1 + Mq) / 2 := by
    have h := tsum_nat_add_sub_shift q.summable_toReal 0
    rw [tsum_toReal_eq_one q] at h; simp only [zero_add, zero_sub] at h
    have hneg : ∑' j : ℕ, (q (-(j : ℤ))).toReal = ∑' j : ℕ, a j :=
      tsum_congr fun j ↦ by simp [a, hq_symm j]
    rw [show ∑' i : ℕ, (q (i : ℤ)).toReal = ∑' j : ℕ, a j from rfl, hneg,
      show (q (0 : ℤ)).toReal = Mq from rfl] at h; linarith
  have hmom := antitone_logConcave_geom_moment_le (fun _ ↦ ENNReal.toReal_nonneg) ha_anti ha_lc
    ha_sum ha_sq_sum hMq_pos
    (by rw [hS_eq, show (q ((0 : ℕ) : ℤ)).toReal = Mq from rfl]; linarith)
  rw [hS_eq] at hmom
  have hMom_bound : 2 * Mq ^ 2 * (∑' j : ℕ, (j : ℝ) ^ 2 * a j) ≤ (1 - Mq ^ 2) / 2 := by
    have h1Mq : 1 + Mq ≠ 0 := (by linarith : (0 : ℝ) < 1 + Mq).ne'; have hMq_ne := hMq_pos.ne'
    have hr_alg : Mq * (1 - Mq / ((1 + Mq) / 2)) * (1 + (1 - Mq / ((1 + Mq) / 2))) /
        (1 - (1 - Mq / ((1 + Mq) / 2))) ^ 3 = (1 - Mq ^ 2) / (4 * Mq ^ 2) := by field_simp; ring
    rw [hr_alg] at hmom
    exact (mul_le_mul_of_nonneg_left hmom (by positivity)).trans_eq (by field_simp; ring)
  have hq_var_bound : Mq ^ 2 * Var[id; q.toMeasure.map (Int.cast : ℤ → ℝ)] ≤ 1 / 2 := by
    rw [hq_var_tsum]; nlinarith [sq_nonneg Mq, hMom_bound]
  have hp_sq_le : p.maxProb / 2 ≤ Mq := by
    simpa [Mq, a, q, subConv_self_zero_toReal] using tsum_sq_ge_half_maxProb hp
  have hp_sq_var : p.maxProb ^ 2 * Var[id; p.toMeasure.map (Int.cast : ℤ → ℝ)] ≤ 1 := by
    have hmul : (p.maxProb / 2) ^ 2 * (2 * Var[id; p.toMeasure.map (Int.cast : ℤ → ℝ)]) ≤
        Mq ^ 2 * Var[id; q.toMeasure.map (Int.cast : ℤ → ℝ)] := by
      rw [hq_var_eq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (maxProb_nonneg p) (by norm_num)) hp_sq_le 2)
        (mul_nonneg (by norm_num) (ProbabilityTheory.variance_nonneg _ _))
    linarith [show (p.maxProb / 2) ^ 2 * (2 * Var[id; p.toMeasure.map (Int.cast : ℤ → ℝ)]) =
      p.maxProb ^ 2 * Var[id; p.toMeasure.map (Int.cast : ℤ → ℝ)] / 2 by ring]
  have hsq_le : p.maxProb ^ 2 ≤
      (1 / Real.sqrt (Var[id; p.toMeasure.map (Int.cast : ℤ → ℝ)])) ^ 2 := by
    rwa [div_pow, one_pow, Real.sq_sqrt hvar.le, le_div_iff₀ hvar]
  simpa only [Real.sqrt_sq (maxProb_nonneg p),
    Real.sqrt_sq (div_nonneg zero_le_one (Real.sqrt_nonneg _))] using Real.sqrt_le_sqrt hsq_le

/-! ### 5. Canonical witnesses -/

/-- Every uniform probability mass function on a nonempty integer interval `Finset.Icc a b`
(`a ≤ b`) is integer log-concave. -/
theorem isIntLogConcave_uniformFinset_Icc {a b : ℤ} (hab : a ≤ b) :
    (PMF.uniformFinset (Finset.Icc a b) (Finset.nonempty_Icc.mpr hab)).IsIntLogConcave := by
  let s : Finset ℤ := Finset.Icc a b; have hs : s.Nonempty := Finset.nonempty_Icc.mpr hab
  refine ⟨by rw [PMF.support_uniformFinset]; simpa [s] using
    (Set.ordConnected_Icc : Set.OrdConnected (Set.Icc a b)), fun k ↦ ?_⟩
  by_cases hk : k ∈ s
  · have hle1 : PMF.uniformFinset s hs (k - 1) ≤ (s.card : ℝ≥0∞)⁻¹ := by
      by_cases h1 : k - 1 ∈ s <;> simp [PMF.uniformFinset_apply, h1]
    have hle2 : PMF.uniformFinset s hs (k + 1) ≤ (s.card : ℝ≥0∞)⁻¹ := by
      by_cases h2 : k + 1 ∈ s <;> simp [PMF.uniformFinset_apply, h2]
    refine (mul_le_mul' hle1 hle2).trans_eq ?_
    rw [PMF.uniformFinset_apply_of_mem hs hk]; simp [sq]
  · simp only [s, Finset.mem_Icc] at hk
    rcases (by omega : k < a ∨ b < k) with hlt | hgt
    · rw [PMF.uniformFinset_apply_of_notMem hs
        (show k - 1 ∉ s by simp only [s, Finset.mem_Icc]; omega)]; simp
    · rw [PMF.uniformFinset_apply_of_notMem hs
        (show k + 1 ∉ s by simp only [s, Finset.mem_Icc]; omega)]; simp

private lemma uniformFinset_maxProb_eq {s : Finset ℤ} (hs : s.Nonempty) :
    (PMF.uniformFinset s hs).maxProb = (s.card : ℝ)⁻¹ := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ ?_) ?_
  · rw [← hk]; dsimp only; by_cases hmem : k ∈ s
    · rw [PMF.uniformFinset_apply_of_mem hs hmem]; simp
    · rw [PMF.uniformFinset_apply_of_notMem hs hmem]; simp
  · obtain ⟨k₀, hk₀⟩ := hs
    have h0 : ((PMF.uniformFinset s ⟨k₀, hk₀⟩) k₀).toReal = (s.card : ℝ)⁻¹ := by
      rw [PMF.uniformFinset_apply_of_mem ⟨k₀, hk₀⟩ hk₀]; simp
    exact h0 ▸ apply_le_maxProb _ k₀

private lemma uniformFinset_integral_eq {s : Finset ℤ} (hs : s.Nonempty) (f : ℤ → ℝ) :
    ∫ k : ℤ, f k ∂(PMF.uniformFinset s hs).toMeasure = (s.card : ℝ)⁻¹ * ∑ k ∈ s, f k := by
  have hint : Integrable f (PMF.uniformFinset s hs).toMeasure := by
    refine ⟨(Measurable.of_discrete).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_countable', tsum_eq_sum (s := s) fun k hk ↦ by
      rw [(PMF.uniformFinset s hs).toMeasure_apply_singleton _ (measurableSet_singleton _),
        PMF.uniformFinset_apply_of_notMem hs hk, mul_zero]]
    exact ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.mul_lt_top eNorm_lt_top (by
      rw [(PMF.uniformFinset s hs).toMeasure_apply_singleton _ (measurableSet_singleton _)]
      exact (PMF.uniformFinset s hs).apply_lt_top k)
  rw [PMF.integral_eq_tsum _ _ hint, tsum_eq_sum (s := s) fun k hk ↦ by
    rw [PMF.uniformFinset_apply_of_notMem hs hk, ENNReal.toReal_zero, zero_smul],
    show ∑ k ∈ s, ((PMF.uniformFinset s hs) k).toReal • f k =
      ∑ k ∈ s, (s.card : ℝ)⁻¹ * f k from Finset.sum_congr rfl fun k hk ↦ by
      rw [PMF.uniformFinset_apply_of_mem hs hk, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul], ← Finset.mul_sum]

/-- Nontrivial positive witness jointly satisfying `1 ≤ Var[id; p.toMeasure.map Int.cast]` and
log-concavity: the uniform law on `{-2, -1, 0, 1, 2}` has `p.maxProb = 1 / 5` and variance `2`.
-/
theorem exists_isIntLogConcave_variance_ge_one :
    ∃ p : PMF ℤ, p.IsIntLogConcave ∧
      1 ≤ ProbabilityTheory.variance (id : ℝ → ℝ) (p.toMeasure.map Int.cast) ∧
      p.maxProb = 1 / 5 := by
  let s : Finset ℤ := Finset.Icc (-2 : ℤ) 2
  have hs : s.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  let p : PMF ℤ := PMF.uniformFinset s hs
  have hp := isIntLogConcave_uniformFinset_Icc (show (-2 : ℤ) ≤ 2 by omega)
  have hs_eq : s = {-2, -1, 0, 1, 2} := by decide
  have hcard : (s.card : ℝ) = 5 := by rw [show s.card = 5 by decide]; norm_num
  have hmean : ∫ k : ℤ, (k : ℝ) ∂p.toMeasure = 0 := by
    rw [uniformFinset_integral_eq hs, hcard, hs_eq]; simp
  have hvar : Var[id; p.toMeasure.map Int.cast] = 2 := by
    rw [ProbabilityTheory.variance_id_map (Measurable.of_discrete).aemeasurable,
      ProbabilityTheory.variance_of_integral_eq_zero (Measurable.of_discrete).aemeasurable hmean,
      uniformFinset_integral_eq hs, hcard, hs_eq]; simp; norm_num
  exact ⟨p, hp, by rw [hvar]; norm_num, by rw [uniformFinset_maxProb_eq hs, hcard]; norm_num⟩

/-- Nontrivial positive witness on `{0, 1}`: the symmetric Bernoulli law on `ℤ` is integer
log-concave with `maxProb = 1 / 2` and `Var[id; p.toMeasure.map Int.cast] = 1 / 4`. -/
theorem exists_isIntLogConcave_zero_one :
    ∃ p : PMF ℤ, p.IsIntLogConcave ∧ p.maxProb = 1 / 2 ∧
      ProbabilityTheory.variance (id : ℝ → ℝ) (p.toMeasure.map Int.cast) = 1 / 4 := by
  let s : Finset ℤ := Finset.Icc (0 : ℤ) 1
  have hs : s.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  let p : PMF ℤ := PMF.uniformFinset s hs
  have hp := isIntLogConcave_uniformFinset_Icc (show (0 : ℤ) ≤ 1 by omega)
  have hs_eq : s = {0, 1} := by decide
  have hcard : (s.card : ℝ) = 2 := by rw [show s.card = 2 by decide]; norm_num
  have hp_mem : MemLp (Int.cast : ℤ → ℝ) 2 p.toMeasure :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (Measurable.of_discrete).aemeasurable).mp hp.memLp_two_id_map_intCast
  have hvar : Var[id; p.toMeasure.map Int.cast] = 1 / 4 := by
    rw [ProbabilityTheory.variance_id_map (Measurable.of_discrete).aemeasurable,
      ProbabilityTheory.variance_eq_sub hp_mem]
    change ∫ k : ℤ, (k : ℝ) ^ 2 ∂p.toMeasure - (∫ k : ℤ, (k : ℝ) ∂p.toMeasure) ^ 2 = 1 / 4
    rw [uniformFinset_integral_eq hs, uniformFinset_integral_eq hs, hcard, hs_eq]; simp; norm_num
  exact ⟨p, hp, by rw [uniformFinset_maxProb_eq hs, hcard]; norm_num, hvar⟩

/-- Negative counterexample: the uniform law on `{0, 2}` has an interior gap at `1` and is
therefore not integer log-concave. -/
theorem not_isIntLogConcave_uniformFinset_zero_two :
    ¬ (PMF.uniformFinset ({0, 2} : Finset ℤ) (by simp)).IsIntLogConcave := by
  intro hp
  have h1 : (1 : ℤ) ∈ (PMF.uniformFinset ({0, 2} : Finset ℤ) (by simp)).support :=
    hp.ordConnected.out (x := 0) (y := 2) (by simp) (by simp) ⟨by omega, by omega⟩
  simp at h1

end PMF
