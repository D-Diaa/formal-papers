module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Field.GeomSum
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Additive Binomial Tails, Mode Bounds, Modulo Discrepancy, and Averaged-Differences Azuma

This module develops four reusable concentration and distributional tools on binomial laws,
independent Bernoulli families, and heterogeneous finite product spaces:

1. **Additive binomial Chernoff and symmetric Hoeffding bounds**:
   - Lower-tail additive deviation bound
     `Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (p : ℝ) * n - lam} ≤
       exp (-lam ^ 2 / (2 * ((p : ℝ) * n)))`
     for all `n : ℕ`, `p : unitInterval`, and `0 ≤ lam`, together with its `HasLaw` transfer.
   - Two-sided Hoeffding deviation bound for arbitrary `Bin(n, p)` and its symmetric `p = 1 / 2`
     specialization `Bin(n, ⟨1 / 2, _⟩).real {k : ℕ | lam ≤ |(k : ℝ) - (n : ℝ) / 2|} ≤
     2 * exp (-2 * lam ^ 2 / n)`.
2. **Binomial unimodality and mode lower bound**:
   - Consecutive-mass monotonicity of `Bin(m, p).real {j}` around `(m + 1) * p`, showing that any
     integer `k ≤ m` with `k ≤ (m + 1) * p ≤ k + 1` (in particular, `k = m * p`) maximizes the
     binomial point mass and satisfies `1 / (m + 1) ≤ Bin(m, p).real {k}`.
3. **Modulo-`l` discrepancy for binomial and independent Bernoulli sums**:
   - Discrete Fourier root-of-unity bound
     `|Bin(n, p).real {k | k % l = h} - 1 / l| ≤
       (1 - 2 * p * (1 - p) * (1 - cos (2 * π / l))) ^ (n / 2)`
     for `0 < l` and `h < l`, transferred to `HasLaw X Bin(n, p) P`, Bernoulli product spaces, and
     arbitrary `iIndepFun` families of `Ber(1, 0, p)` random variables.
4. **Strict hyperbolic-cosine MGF bound and averaged-differences Azuma inequality**:
   - Strict inequality `cosh t < exp (t ^ 2 / 2)` for `t ≠ 0` and centered conditional `cosh` MGF
     bound for bounded zero-mean increments.
   - Prefix-averaged conditional expectation `ProbabilityTheory.averagedPrefix` on heterogeneous
     product spaces `Measure.pi μ`, proving both the `(cosh (t * K)) ^ n` MGF majorant and the
     strict two-sided concentration bound
     `(Measure.pi μ).real {x | lam < |f x - ∫ y, f y ∂Measure.pi μ|} <
       2 * exp (-lam ^ 2 / (2 * K ^ 2 * n))`
     under either prefix-difference bounds or single-coordinate averaged oscillation bounds, as well
     as `iIndepFun` transfers to general probability spaces.

## Main declarations

- `ProbabilityTheory.binomial_real_le_mean_sub_le_exp`,
  `ProbabilityTheory.binomial_real_abs_sub_mean_ge_le_exp`,
  `ProbabilityTheory.binomial_half_real_abs_sub_ge_le_exp` (and `HasLaw` variants): additive
  Chernoff and two-sided / symmetric Hoeffding bounds for binomial distributions.
- `ProbabilityTheory.binomial_real_singleton_le_of_le_mul`,
  `ProbabilityTheory.inv_add_one_le_binomial_real_singleton_of_le_mul` (and `mul_eq` / `HasLaw`
  variants): binomial unimodality and `1 / (m + 1)` mode lower bounds.
- `ProbabilityTheory.abs_binomial_sum_mod_sub_inv_le`,
  `ProbabilityTheory.abs_pi_bernoulli_sum_mod_sub_inv_le`,
  `ProbabilityTheory.abs_sum_bernoulli_mod_sub_inv_le_of_iIndepFun` (and `HasLaw` variant):
  modulo-`l` discrepancy bounds for binomial and independent Bernoulli sums.
- `ProbabilityTheory.cosh_lt_exp_sq_div_two`, `ProbabilityTheory.cosh_le_exp_sq_div_two`,
  `ProbabilityTheory.integral_exp_mul_le_cosh_of_abs_le_of_integral_eq_zero`: strict and non-strict
  hyperbolic-cosine MGF bounds.
- `ProbabilityTheory.averagedPrefix`,
  `ProbabilityTheory.integral_exp_mul_sub_integral_le_cosh_pow_of_averaged_differences`,
  `ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_averaged_differences`,
  `ProbabilityTheory.measureReal_abs_sub_integral_gt_lt_of_averaged_differences`,
  `ProbabilityTheory.measureReal_abs_sub_integral_gt_lt_of_iIndepFun` (and one-sided / update /
  `HasLaw` variants): strict averaged-differences Doob martingale Azuma-Hoeffding bounds (under
  standard Lean axioms).
- `ProbabilityTheory.exists_nontrivial_bernoulli_mod_discrepancy_witness`,
  `ProbabilityTheory.exists_nontrivial_averaged_differences_witness`: non-vacuity witnesses.
-/

public section

open MeasureTheory Real Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Additive Binomial Chernoff Bounds and Symmetric Hoeffding Specialization -/

section BinomialAdditiveAndHoeffding

/-- **Additive lower-tail Chernoff bound for `Bin(n, p)`**: for all `n : ℕ`, `p : unitInterval`,
and `0 ≤ lam`, `Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (p : ℝ) * n - lam} ≤
  exp (-lam ^ 2 / (2 * ((p : ℝ) * n)))`. -/
theorem binomial_real_le_mean_sub_le_exp (n : ℕ) (p : unitInterval) {lam : ℝ} (hlam : 0 ≤ lam) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (p : ℝ) * n - lam} ≤
      Real.exp (-lam ^ 2 / (2 * ((p : ℝ) * n))) := by
  set m : ℝ := (p : ℝ) * n
  have hm : 0 ≤ m := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  rcases eq_or_lt_of_le hm with hm0 | hm_pos
  · rw [← hm0, mul_zero, div_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · set δ : ℝ := lam / m
    have hδ : 0 ≤ δ := div_nonneg hlam hm_pos.le
    have hmul : (1 - δ) * m = m - lam := by dsimp only [δ]; field_simp [hm_pos.ne']
    have hset : {k : ℕ | (k : ℝ) ≤ m - lam} = {k : ℕ | (k : ℝ) ≤ (1 - δ) * m} := by simp_rw [hmul]
    rw [hset]
    refine (binomial_real_le_one_sub_mul_le_exp n p hδ).trans_eq ?_
    congr 1; dsimp only [δ]; field_simp [hm_pos.ne']; ring

/-- **Additive lower-tail Chernoff bound for `HasLaw X Bin(n, p) P`**. -/
theorem measureReal_le_mean_sub_le_exp_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {lam : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hlam : 0 ≤ lam) :
    P.real {ω | (X ω : ℝ) ≤ (p : ℝ) * n - lam} ≤
      Real.exp (-lam ^ 2 / (2 * ((p : ℝ) * n))) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (p : ℝ) * n - lam) MeasurableSet.of_discrete]
  exact binomial_real_le_mean_sub_le_exp n p hlam

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num⟩

private lemma coe_halfUnit : (halfUnit : ℝ) = 1 / 2 := rfl

/-- **Two-sided Hoeffding deviation bound for `Bin(n, p)`**: for all `n : ℕ`, `p : unitInterval`,
and `0 ≤ lam`, `Bin(n, p).real {k : ℕ | lam ≤ |(k : ℝ) - (p : ℝ) * n|} ≤
  2 * exp (-2 * lam ^ 2 / n)`. -/
theorem binomial_real_abs_sub_mean_ge_le_exp (n : ℕ) (p : unitInterval) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    Bin(n, p).real {k : ℕ | lam ≤ |(k : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-2 * lam ^ 2 / (n : ℝ)) := by
  let μ : Fin n → Measure Bool := fun _ ↦ Ber(true, false, p)
  let φ : Bool → ℕ := fun b ↦ Bool.rec 0 1 b
  let g : (Fin n → Bool) → ℝ := fun b ↦ ∑ i : Fin n, Nat.cast (φ (b i))
  have hg_meas : Measurable g := Finset.measurable_sum _ fun i _ ↦
    Measurable.of_discrete.comp (Measurable.of_discrete.comp (measurable_pi_apply i))
  have hg_bd : HasBoundedDifferences g (fun _ : Fin n ↦ (1 : ℝ)) :=
    hasBoundedDifferences_sum_coord (g := fun _ (b : Bool) ↦ Nat.cast (φ b))
      fun _ y y' ↦ by cases y <;> cases y' <;> norm_num [φ]
  have hindep : iIndepFun (fun i (b : Fin n → Bool) ↦ φ (b i)) (Measure.pi μ) :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ φ) (fun _ ↦ Measurable.of_discrete)
  have hsum_law :
      HasLaw (fun b : Fin n → Bool ↦ ∑ i : Fin n, φ (b i)) Bin(n, p) (Measure.pi μ) := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep
      fun i ↦ (⟨Measurable.of_discrete.aemeasurable, map_bernoulliMeasure true false φ p⟩ :
        HasLaw φ Ber((1 : ℕ), 0, p) Ber(true, false, p)).comp (measurePreserving_eval μ i).hasLaw
  have hg_law : HasLaw g Bin(ℝ, n, p) (Measure.pi μ) := by
    have hg_eq : g = fun b : Fin n → Bool ↦ ((∑ i : Fin n, φ (b i) : ℕ) : ℝ) := by
      funext b; simp [g]
    rw [hg_eq]
    exact (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).fun_comp hsum_law
  have hmcd : (Measure.pi μ).real {x | lam ≤ |((∑ i : Fin n, φ (x i) : ℕ) : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-2 * lam ^ 2 / (n : ℝ)) := by
    have h0 := hg_bd.measureReal_abs_sub_integral_ge_le μ hg_meas hlam
    rw [integral_of_hasLaw_binomial hg_law, show (∑ _ : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) by simp] at h0
    simpa [g] using h0
  exact (hsum_law.measureReal_eq (p := fun k : ℕ ↦ lam ≤ |(k : ℝ) - (p : ℝ) * n|)
    MeasurableSet.of_discrete).symm.trans_le hmcd

/-- **Two-sided Hoeffding deviation bound for `HasLaw X Bin(n, p) P`**. -/
theorem measureReal_abs_sub_mean_ge_le_exp_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {lam : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hlam : 0 ≤ lam) :
    P.real {ω | lam ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤ 2 * Real.exp (-2 * lam ^ 2 / (n : ℝ)) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ lam ≤ |(k : ℝ) - (p : ℝ) * n|)
    MeasurableSet.of_discrete]
  exact binomial_real_abs_sub_mean_ge_le_exp n p hlam

/-- **Symmetric two-sided binomial Hoeffding bound**: for all `n : ℕ` and `0 ≤ lam`,
`Bin(n, ⟨1 / 2, _⟩).real {k : ℕ | lam ≤ |(k : ℝ) - (n : ℝ) / 2|} ≤ 2 * exp (-2 * lam ^ 2 / n)`. -/
theorem binomial_half_real_abs_sub_ge_le_exp (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Bin(n, ⟨1 / 2, by norm_num⟩).real {k : ℕ | lam ≤ |(k : ℝ) - (n : ℝ) / 2|} ≤
      2 * Real.exp (-2 * lam ^ 2 / (n : ℝ)) := by
  have h1 : ∀ h : (1 / 2 : ℝ) ∈ unitInterval, (⟨1 / 2, h⟩ : unitInterval) = halfUnit :=
    fun _ ↦ Subtype.ext rfl
  have hhalf : (halfUnit : ℝ) * (n : ℝ) = (n : ℝ) / 2 := by rw [coe_halfUnit]; ring
  rw [h1 _, ← hhalf]
  exact binomial_real_abs_sub_mean_ge_le_exp n halfUnit hlam

/-- **Symmetric two-sided binomial Hoeffding bound for `HasLaw X Bin(n, p) P` with `p = 1 / 2`**. -/
theorem measureReal_abs_sub_half_ge_le_exp_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {lam : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hp : (p : ℝ) = 1 / 2) (hlam : 0 ≤ lam) :
    P.real {ω | lam ≤ |(X ω : ℝ) - (n : ℝ) / 2|} ≤ 2 * Real.exp (-2 * lam ^ 2 / (n : ℝ)) := by
  have hhalf : (p : ℝ) * (n : ℝ) = (n : ℝ) / 2 := by rw [hp]; ring
  simpa only [hhalf] using measureReal_abs_sub_mean_ge_le_exp_of_hasLaw_binomial hX hlam

end BinomialAdditiveAndHoeffding

/-! ### 2. Unimodality and Mode Lower Bound for Binomial Distributions -/

section BinomialMode

private lemma choose_mul_p_identity (m j : ℕ) (p : unitInterval) :
    ((j : ℝ) + 1) * (1 - (p : ℝ)) * Bin(m, p).real {j + 1} =
      ((m : ℝ) - (j : ℝ)) * (p : ℝ) * Bin(m, p).real {j} := by
  rw [binomial_real_singleton, binomial_real_singleton]
  by_cases hjm : j < m
  · have hchoose_r :
        (m.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (m.choose j : ℝ) * ((m : ℝ) - (j : ℝ)) := by
      have hcast : ((m.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((m.choose j * (m - j) : ℕ) : ℝ) :=
        congrArg Nat.cast (Nat.choose_succ_right_eq m j)
      push_cast [Nat.cast_sub hjm.le] at hcast; exact hcast
    rw [show m - j = (m - (j + 1)) + 1 by omega, pow_succ, pow_succ]
    linear_combination ((p : ℝ) ^ j * (p : ℝ) * (1 - (p : ℝ)) *
      (1 - (p : ℝ)) ^ (m - (j + 1))) * hchoose_r
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j + 1)]
    rcases eq_or_lt_of_le (not_lt.mp hjm) with rfl | hgt
    · simp
    · rw [Nat.choose_eq_zero_of_lt hgt]; simp

/-- **Ascending unimodality step for `Bin(m, p)`** when `j < m` and `j + 1 ≤ (m + 1) * p`. -/
theorem binomial_real_singleton_le_succ_of_le (m j : ℕ) (p : unitInterval) (hjm : j < m)
    (h : (j : ℝ) + 1 ≤ ((m : ℝ) + 1) * (p : ℝ)) :
    Bin(m, p).real {j} ≤ Bin(m, p).real {j + 1} := by
  rcases eq_or_lt_of_le (unitInterval.le_one p) with hp_eq | hp_lt
  · rw [binomial_real_singleton, hp_eq, sub_self, zero_pow (by omega : m - j ≠ 0)]
    simp only [mul_zero]; exact measureReal_nonneg
  · have hC : 0 < ((j : ℝ) + 1) * (1 - (p : ℝ)) := mul_pos (by positivity) (sub_pos.mpr hp_lt)
    refine le_of_mul_le_mul_left ?_ hC
    rw [choose_mul_p_identity m j p]
    exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg

/-- **Strict-threshold ascending unimodality step for `Bin(m, p)`** when `j + 1 < (m + 1) * p`. -/
theorem binomial_real_singleton_le_succ_of_lt (m j : ℕ) (p : unitInterval)
    (h : (j : ℝ) + 1 < ((m : ℝ) + 1) * (p : ℝ)) :
    Bin(m, p).real {j} ≤ Bin(m, p).real {j + 1} := by
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  exact binomial_real_singleton_le_succ_of_le m j p
    (by exact_mod_cast (by nlinarith : (j : ℝ) < (m : ℝ))) h.le

/-- **Descending unimodality step for `Bin(m, p)`** when `(m + 1) * p ≤ j + 1`. -/
theorem binomial_real_singleton_succ_le_of_ge (m j : ℕ) (p : unitInterval)
    (h : ((m : ℝ) + 1) * (p : ℝ) ≤ (j : ℝ) + 1) :
    Bin(m, p).real {j + 1} ≤ Bin(m, p).real {j} := by
  by_cases hjm : j < m
  · have hp1 : (p : ℝ) < 1 := by
      have : (j : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hjm
      nlinarith
    have hC : 0 < ((j : ℝ) + 1) * (1 - (p : ℝ)) := mul_pos (by positivity) (sub_pos.mpr hp1)
    refine le_of_mul_le_mul_left ?_ hC
    rw [choose_mul_p_identity m j p]
    exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
  · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : m < j + 1)]
    simp only [Nat.cast_zero, zero_mul]; exact measureReal_nonneg

/-- **Global mode maximality for `Bin(m, p)`**: if `k ≤ m` satisfies
`k ≤ (m + 1) * p ≤ k + 1`, then `Bin(m, p).real {j} ≤ Bin(m, p).real {k}` for all `j : ℕ`. -/
theorem binomial_real_singleton_le_of_le_mul (m : ℕ) (p : unitInterval) {k : ℕ}
    (hkm : k ≤ m) (hk1 : (k : ℝ) ≤ ((m : ℝ) + 1) * (p : ℝ))
    (hk2 : ((m : ℝ) + 1) * (p : ℝ) ≤ (k : ℝ) + 1) (j : ℕ) :
    Bin(m, p).real {j} ≤ Bin(m, p).real {k} := by
  rcases le_total j k with hjk | hkj
  · have hup : ∀ d : ℕ, j + d ≤ k → Bin(m, p).real {j} ≤ Bin(m, p).real {j + d} := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hdk
        refine (ih (by omega)).trans
          (binomial_real_singleton_le_succ_of_le m (j + d) p (by omega) ?_)
        have : ((j + d : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hdk
        linarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; exact hup d le_rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    induction d with
    | zero => simp
    | succ d ih =>
      refine (binomial_real_singleton_succ_le_of_ge m (k + d) p ?_).trans
        (ih (Nat.le_add_right k d))
      have : (k : ℝ) + 1 ≤ ((k + d : ℕ) : ℝ) + 1 := by push_cast; linarith
      linarith

/-- **Mode maximality at exact mean `k = m * p`**: if `(k : ℝ) = (m : ℝ) * (p : ℝ)`, then
`Bin(m, p).real {j} ≤ Bin(m, p).real {k}` for all `j : ℕ`. -/
theorem binomial_real_singleton_le_of_mul_eq (m : ℕ) (p : unitInterval) {k : ℕ}
    (hk : (k : ℝ) = (m : ℝ) * (p : ℝ)) (j : ℕ) :
    Bin(m, p).real {j} ≤ Bin(m, p).real {k} := by
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  exact binomial_real_singleton_le_of_le_mul m p
    (by exact_mod_cast (by nlinarith : (k : ℝ) ≤ (m : ℝ))) (by linarith) (by linarith) j

/-- **Mode lower bound `1 / (m + 1) ≤ Bin(m, p).real {k}`** when `k ≤ m` and
`k ≤ (m + 1) * p ≤ k + 1`. -/
theorem inv_add_one_le_binomial_real_singleton_of_le_mul (m : ℕ) (p : unitInterval) {k : ℕ}
    (hkm : k ≤ m) (hk1 : (k : ℝ) ≤ ((m : ℝ) + 1) * (p : ℝ))
    (hk2 : ((m : ℝ) + 1) * (p : ℝ) ≤ (k : ℝ) + 1) :
    (1 : ℝ) / ((m : ℝ) + 1) ≤ Bin(m, p).real {k} := by
  have hae := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(m, p)))
  have hcongr : (Set.univ : Set ℕ) =ᵐ[Bin(m, p)] Set.Iic m := by
    filter_upwards [hae] with j hj
    exact ⟨fun _ ↦ hj, fun _ ↦ trivial⟩
  have hsum_one : ∑ j ∈ Finset.range (m + 1), Bin(m, p).real {j} = 1 := by
    have h1 : Bin(m, p).real Set.univ = 1 := probReal_univ
    rw [measureReal_congr hcongr, binomial_real_Iic_eq_sum] at h1
    simpa [binomial_real_singleton] using h1
  have hle : 1 ≤ ((m : ℝ) + 1) * Bin(m, p).real {k} := by
    calc
      (1 : ℝ) = ∑ j ∈ Finset.range (m + 1), Bin(m, p).real {j} := hsum_one.symm
      _ ≤ ∑ _ ∈ Finset.range (m + 1), Bin(m, p).real {k} :=
          Finset.sum_le_sum fun j _ ↦ binomial_real_singleton_le_of_le_mul m p hkm hk1 hk2 j
      _ = ((m : ℝ) + 1) * Bin(m, p).real {k} := by simp
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- **Mode lower bound `1 / (m + 1) ≤ Bin(m, p).real {k}`** at exact integer mean
`(k : ℝ) = (m : ℝ) * (p : ℝ)`. -/
theorem inv_add_one_le_binomial_real_singleton_of_mul_eq (m : ℕ) (p : unitInterval) {k : ℕ}
    (hk : (k : ℝ) = (m : ℝ) * (p : ℝ)) :
    (1 : ℝ) / ((m : ℝ) + 1) ≤ Bin(m, p).real {k} := by
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  exact inv_add_one_le_binomial_real_singleton_of_le_mul m p
    (by exact_mod_cast (by nlinarith : (k : ℝ) ≤ (m : ℝ))) (by linarith) (by linarith)

/-- **Mode lower bound for binomial random variables**: if `HasLaw X Bin(m, p) P` and
`(k : ℝ) = (m : ℝ) * (p : ℝ)`, then `1 / (m + 1) ≤ P.real {ω | X ω = k}`. -/
theorem inv_add_one_le_measureReal_eq_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {m k : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(m, p) P) (hk : (k : ℝ) = (m : ℝ) * (p : ℝ)) :
    (1 : ℝ) / ((m : ℝ) + 1) ≤ P.real {ω | X ω = k} := by
  rw [hX.measureReal_eq (p := fun j : ℕ ↦ j = k) (measurableSet_singleton k)]
  exact inv_add_one_le_binomial_real_singleton_of_mul_eq m p hk

end BinomialMode

/-! ### 3. Modulo-l Discrepancy for Binomial and Independent Bernoulli Sums -/

section ModuloDiscrepancy

private noncomputable def modRootOfUnity (l : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (l : ℂ))

private lemma norm_modRootOfUnity (l : ℕ) : ‖modRootOfUnity l‖ = 1 := by
  have heq : modRootOfUnity l = Complex.exp (((2 * Real.pi / (l : ℝ) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [modRootOfUnity]; congr 1; push_cast; ring
  rw [heq, ← Circle.coe_exp]; exact Circle.norm_coe _

private lemma modRootOfUnity_pow (l j : ℕ) :
    modRootOfUnity l ^ j =
      Complex.exp (((2 * Real.pi * (j : ℝ) / (l : ℝ) : ℝ) : ℂ) * Complex.I) := by
  dsimp only [modRootOfUnity]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma geom_sum_modRootOfUnity {l h k : ℕ} (hl : 0 < l) (hh : h < l) :
    (∑ j ∈ Finset.range l,
        modRootOfUnity l ^ (-(h : ℤ) * (j : ℤ)) * (modRootOfUnity l ^ j) ^ k) =
      if k % l = h then (l : ℂ) else 0 := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  let θ : ℝ := 2 * Real.pi * ((k : ℝ) - (h : ℝ)) / (l : ℝ)
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw_pow : ∀ j : ℕ,
      modRootOfUnity l ^ (-(h : ℤ) * (j : ℤ)) * (modRootOfUnity l ^ j) ^ k = w ^ j := fun j ↦ by
    dsimp only [w, θ, modRootOfUnity]
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hw_pow]
  have hw_l : w ^ l = 1 := by
    dsimp only [w, θ]; rw [← Complex.exp_nat_mul]
    have hexp :
        (l : ℂ) * (((2 * Real.pi * ((k : ℝ) - (h : ℝ)) / (l : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((((k : ℤ) - (h : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
      have hl_ne : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
      push_cast; field_simp [hl_ne]
    rw [hexp, ← Circle.coe_exp, Circle.exp_int_mul_two_pi, Circle.coe_one]
  have hw_eq_one : w = 1 ↔ k % l = h := by
    dsimp only [w, θ]
    rw [← Circle.coe_exp, ← Circle.coe_one, ← Circle.ext_iff, Circle.exp_eq_one]
    constructor
    · rintro ⟨m, hm⟩
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hm' : (k : ℝ) - (h : ℝ) = (m : ℝ) * (l : ℝ) := by
        have hmul := congrArg (fun x : ℝ ↦ x * (l : ℝ)) hm
        rw [div_mul_cancel₀ _ hl_pos.ne'] at hmul
        exact mul_left_cancel₀ h2pi (by linarith)
      have hm_int : (k : ℤ) - (h : ℤ) = m * (l : ℤ) := by exact_mod_cast hm'
      have hm_nonneg : 0 ≤ m := by
        by_contra hlt; push Not at hlt
        have := mul_le_mul_of_nonneg_right (by omega : m ≤ -1) (Nat.cast_nonneg l)
        omega
      obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
      rw [show k = q * l + h by omega, Nat.mul_comm q l, Nat.mul_add_mod, Nat.mod_eq_of_lt hh]
    · intro hmod
      refine ⟨(k / l : ℕ), ?_⟩
      have hdiv : ((l * (k / l) + h : ℕ) : ℝ) = (k : ℝ) :=
        congrArg Nat.cast (by rw [← hmod]; exact Nat.div_add_mod k l)
      push_cast at hdiv
      rw [show (k : ℝ) - (h : ℝ) = ((k / l : ℕ) : ℝ) * (l : ℝ) by linarith]
      field_simp [hl_pos.ne']; rw [Int.cast_natCast]
  split_ifs with hmod
  · rw [hw_eq_one.mpr hmod]; simp
  · rw [geom_sum_eq (fun h1 ↦ hmod (hw_eq_one.mp h1)) l, hw_l]; simp

private lemma norm_one_sub_add_mul_modRootOfUnity (l j : ℕ) (p : unitInterval) :
    ‖(1 - (p : ℂ)) + (p : ℂ) * modRootOfUnity l ^ j‖ ^ 2 =
      1 - 2 * (p : ℝ) * (1 - (p : ℝ)) * (1 - Real.cos (2 * Real.pi * (j : ℝ) / (l : ℝ))) := by
  set θ : ℝ := 2 * Real.pi * (j : ℝ) / (l : ℝ)
  rw [modRootOfUnity_pow l j, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsplit : (1 - (p : ℂ)) + (p : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
      (((1 - (p : ℝ)) + (p : ℝ) * Real.cos θ : ℝ) : ℂ) +
        (((p : ℝ) * Real.sin θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hsplit, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    ((1 - (p : ℝ)) + (p : ℝ) * Real.cos θ) ^ 2 + ((p : ℝ) * Real.sin θ) ^ 2
      = (1 - (p : ℝ)) ^ 2 + 2 * (1 - (p : ℝ)) * (p : ℝ) * Real.cos θ +
          (p : ℝ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = 1 - 2 * (p : ℝ) * (1 - (p : ℝ)) * (1 - Real.cos θ) := by rw [htrig]; ring

private lemma cos_two_pi_mul_div_le {l j : ℕ} (hl : 0 < l) (hj1 : 1 ≤ j) (hjl : j < l) :
    Real.cos (2 * Real.pi * (j : ℝ) / (l : ℝ)) ≤ Real.cos (2 * Real.pi / (l : ℝ)) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hbase_le : ∀ {m : ℕ}, 1 ≤ m → 2 * m ≤ l →
      Real.cos (2 * Real.pi * (m : ℝ) / (l : ℝ)) ≤ Real.cos (2 * Real.pi / (l : ℝ)) := by
    intro m hm1 hm2
    have h1 : 2 * Real.pi / (l : ℝ) ≤ 2 * Real.pi * (m : ℝ) / (l : ℝ) := by
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hl_pos.le
    have h2 : 2 * Real.pi * (m : ℝ) / (l : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hl_pos]
      have hm_r : (2 : ℝ) * (m : ℝ) ≤ (l : ℝ) := by exact_mod_cast hm2
      nlinarith [Real.pi_pos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2 h1
  by_cases h2j : 2 * j ≤ l
  · exact hbase_le hj1 h2j
  · have hsymm : 2 * Real.pi * (j : ℝ) / (l : ℝ) =
        2 * Real.pi - 2 * Real.pi * ((l - j : ℕ) : ℝ) / (l : ℝ) := by
      rw [Nat.cast_sub hjl.le]; field_simp [hl_pos.ne']; ring
    rw [hsymm, Real.cos_two_pi_sub]
    exact hbase_le (by omega) (by omega)

private lemma zero_le_bernoulliModBase (l : ℕ) (p : unitInterval) :
    0 ≤ 1 - 2 * (p : ℝ) * (1 - (p : ℝ)) * (1 - Real.cos (2 * Real.pi / (l : ℝ))) := by
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  have hp_prod : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  have hcos_ge : -1 ≤ Real.cos (2 * Real.pi / (l : ℝ)) := Real.neg_one_le_cos _
  have hcos_le : Real.cos (2 * Real.pi / (l : ℝ)) ≤ 1 := Real.cos_le_one _
  nlinarith

/-- **Modulo-`l` discrepancy bound for `Bin(n, p)`**: for all `n, l, h : ℕ` with `0 < l` and
`h < l`, and all `p : unitInterval`,
`|Bin(n, p).real {k : ℕ | k % l = h} - 1 / l| ≤
  (1 - 2 * p * (1 - p) * (1 - cos (2 * π / l))) ^ (n / 2)`. -/
theorem abs_binomial_sum_mod_sub_inv_le (n l h : ℕ) (hl : 0 < l) (hh : h < l)
    (p : unitInterval) :
    |Bin(n, p).real {k : ℕ | k % l = h} - (1 : ℝ) / l| ≤
      (1 - 2 * (p : ℝ) * (1 - p) * (1 - Real.cos (2 * Real.pi / l))) ^ ((n : ℝ) / 2) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hl_ne_c : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hcongr : ({k : ℕ | k % l = h} : Set ℕ) =ᵐ[Bin(n, p)]
      ↑((Finset.range (n + 1)).filter (fun k ↦ k % l = h)) := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))] with k hk
    dsimp only [id_eq] at hk
    exact ⟨fun hmod ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hmod⟩),
      fun hAnd ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hAnd)).2⟩
  have hprob_sum : Bin(n, p).real {k : ℕ | k % l = h} =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
          (if k % l = h then (1 : ℝ) else 0) := by
    let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ k % l = h)
    rw [measureReal_congr hcongr, show (↑S : Set ℕ) = ⋃ k ∈ S, ({k} : Set ℕ) by ext x; simp [S],
      measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun k _ ↦ measurableSet_singleton k) (fun k _ ↦ measure_ne_top _ _), Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [binomial_real_singleton]; split_ifs <;> ring
  let ζ : ℂ := modRootOfUnity l
  have hfourier : ((Bin(n, p).real {k : ℕ | k % l = h} : ℝ) : ℂ) - (1 : ℂ) / (l : ℂ) =
      (1 / (l : ℂ)) * ∑ j ∈ Finset.Ico 1 l,
        ζ ^ (-(h : ℤ) * (j : ℤ)) * ((1 - (p : ℂ)) + (p : ℂ) * ζ ^ j) ^ n := by
    have hcast_sum : ((Bin(n, p).real {k : ℕ | k % l = h} : ℝ) : ℂ) =
        (1 / (l : ℂ)) * ∑ j ∈ Finset.range l,
          ζ ^ (-(h : ℤ) * (j : ℤ)) * ((1 - (p : ℂ)) + (p : ℂ) * ζ ^ j) ^ n := by
      rw [hprob_sum]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one, apply_ite Complex.ofReal,
        Complex.ofReal_zero]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * (p : ℂ) ^ k * (1 - (p : ℂ)) ^ (n - k) *
            (if k % l = h then (1 : ℂ) else 0) =
          (1 / (l : ℂ)) * ∑ j ∈ Finset.range l,
            (n.choose k : ℂ) * (p : ℂ) ^ k * (1 - (p : ℂ)) ^ (n - k) *
              (ζ ^ (-(h : ℤ) * (j : ℤ)) * (ζ ^ j) ^ k) := fun k _ ↦ by
        rw [← Finset.mul_sum, geom_sum_modRootOfUnity hl hh]
        split_ifs
        · field_simp [hl_ne_c]
        · simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hbinom := add_pow ((p : ℂ) * ζ ^ j) (1 - (p : ℂ)) n
      rw [add_comm ((p : ℂ) * ζ ^ j) (1 - (p : ℂ))] at hbinom
      rw [hbinom, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
    rw [hcast_sum,
      show Finset.range l = insert 0 (Finset.Ico 1 l) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, mul_zero, zpow_zero, pow_zero, mul_one, one_mul]; ring
  let B : ℝ := 1 - 2 * (p : ℝ) * (1 - (p : ℝ)) * (1 - Real.cos (2 * Real.pi / (l : ℝ)))
  have hB0 : 0 ≤ B := zero_le_bernoulliModBase l p
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  have hterm_norm : ∀ j ∈ Finset.Ico 1 l,
      ‖ζ ^ (-(h : ℤ) * (j : ℤ)) * ((1 - (p : ℂ)) + (p : ℂ) * ζ ^ j) ^ n‖ ≤
        B ^ ((n : ℝ) / 2) := by
    intro j hj; rw [Finset.mem_Ico] at hj
    have hsq : ‖(1 - (p : ℂ)) + (p : ℂ) * ζ ^ j‖ ^ 2 ≤ B := by
      rw [norm_one_sub_add_mul_modRootOfUnity l j p]
      have hcos := cos_two_pi_mul_div_le hl hj.1 hj.2
      dsimp only [B]
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hcos 1)
        (by positivity : 0 ≤ 2 * (p : ℝ) * (1 - (p : ℝ)))]
    have hnorm_le := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    rw [norm_mul, norm_pow, norm_zpow, norm_modRootOfUnity l, one_zpow, one_mul]
    calc
      ‖(1 - (p : ℂ)) + (p : ℂ) * ζ ^ j‖ ^ n ≤ (Real.sqrt B) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le n
      _ = B ^ ((n : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hB0]; congr 1; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast, hfourier, norm_mul, norm_div, norm_one,
    Complex.norm_natCast]
  have hcard : ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l 1
  calc
    (1 / (l : ℝ)) *
        ‖∑ j ∈ Finset.Ico 1 l, ζ ^ (-(h : ℤ) * (j : ℤ)) * ((1 - (p : ℂ)) + (p : ℂ) * ζ ^ j) ^ n‖
      ≤ (1 / (l : ℝ)) * (((l - 1 : ℕ) : ℝ) * B ^ ((n : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
        simpa [Nat.card_Ico] using Finset.sum_le_sum hterm_norm
    _ ≤ (1 / (l : ℝ)) * ((l : ℝ) * B ^ ((n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hB0 _))
          (by positivity)
    _ = B ^ ((n : ℝ) / 2) := by field_simp [hl_pos.ne']

/-- **Modulo-`l` discrepancy bound for `HasLaw X Bin(n, p) P`**. -/
theorem abs_measureReal_mod_sub_inv_le_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n l h : ℕ} (hl : 0 < l) (hh : h < l) {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) :
    |P.real {ω | X ω % l = h} - (1 : ℝ) / l| ≤
      (1 - 2 * (p : ℝ) * (1 - p) * (1 - Real.cos (2 * Real.pi / l))) ^ ((n : ℝ) / 2) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ k % l = h) MeasurableSet.of_discrete]
  exact abs_binomial_sum_mod_sub_inv_le n l h hl hh p

/-- **Modulo-`l` discrepancy bound on Bernoulli product spaces**: for
`μ = Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)`, `0 < l`, and `h < l`,
`|μ.real {ω : Fin n → ℕ | (∑ i, ω i) % l = h} - 1 / l| ≤
  (1 - 2 * p * (1 - p) * (1 - cos (2 * π / l))) ^ (n / 2)`. -/
theorem abs_pi_bernoulli_sum_mod_sub_inv_le (n l h : ℕ) (hl : 0 < l) (hh : h < l)
    (p : unitInterval) :
    |(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)).real {ω : Fin n → ℕ | (∑ i, ω i) % l = h} -
        (1 : ℝ) / l| ≤
      (1 - 2 * (p : ℝ) * (1 - p) * (1 - Real.cos (2 * Real.pi / l))) ^ ((n : ℝ) / 2) := by
  have hlaw : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p)
      (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin n) p
  exact abs_measureReal_mod_sub_inv_le_of_hasLaw_binomial hl hh hlaw

/-- **Modulo-`l` discrepancy bound for `iIndepFun` Bernoulli trials**: if `X : ι → Ω → ℕ` is a
finite mutually independent family of `Ber(1, 0, p)` variables under `P`, `0 < l`, and `h < l`,
then `|P.real {ω | (∑ i, X i ω) % l = h} - 1 / l| ≤
  (1 - 2 * p * (1 - p) * (1 - cos (2 * π / l))) ^ (Fintype.card ι / 2)`. -/
theorem abs_sum_bernoulli_mod_sub_inv_le_of_iIndepFun {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℕ} {p : unitInterval}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p) P)
    (l h : ℕ) (hl : 0 < l) (hh : h < l) :
    |P.real {ω | (∑ i, X i ω) % l = h} - (1 : ℝ) / l| ≤
      (1 - 2 * (p : ℝ) * (1 - p) * (1 - Real.cos (2 * Real.pi / l))) ^
        ((Fintype.card ι : ℝ) / 2) :=
  abs_measureReal_mod_sub_inv_le_of_hasLaw_binomial hl hh
    (TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX)

end ModuloDiscrepancy

/-! ### 4. Strict Hyperbolic-Cosine MGF Bound and Averaged-Differences Azuma Inequality -/

section AveragedDifferencesAzuma

private lemma cosh_lt_exp_sq_div_two_of_pos {t : ℝ} (ht : 0 < t) :
    Real.cosh t < Real.exp (t ^ 2 / 2) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  let ψ : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (x * Real.sinh x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.cosh y) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    exact (h1.sub (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
  have hψ_mono : StrictMonoOn ψ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn ?_
    rw [interior_Ici]; intro x hx
    rw [(hψ_deriv x).deriv]
    exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2) * Real.cosh x
  have hφ_deriv : ∀ x : ℝ,
      HasDerivAt φ (Real.exp (-x ^ 2 / 2) * (Real.sinh x - x * Real.cosh x)) x := fun x ↦ by
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x :=
      (((hasDerivAt_pow 2 x).neg.div_const 2).exp).congr_deriv (by dsimp; ring)
    exact (hexp.mul (Real.hasDerivAt_cosh x)).congr_deriv (by ring)
  have hφ_anti : StrictAntiOn φ (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      ((Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)).mul
        Real.continuous_cosh).continuousOn ?_
    rw [interior_Ici]; intro x hx; rw [(hφ_deriv x).deriv]
    have hx_pos : 0 < ψ x := by simpa [ψ] using hψ_mono h0_mem hx.le hx
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by dsimp only [ψ] at hx_pos; linarith)
  have hφ_lt : φ t < 1 := by simpa [φ] using hφ_anti h0_mem ht.le ht
  have hexp : Real.cosh t = Real.exp (t ^ 2 / 2) * φ t := by
    dsimp only [φ]; rw [← mul_assoc, ← Real.exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring,
      Real.exp_zero, one_mul]
  exact hexp.trans_lt (by simpa using mul_lt_mul_of_pos_left hφ_lt (Real.exp_pos _))

/-- **Strict Gaussian majorant for `Real.cosh`**: for every nonzero `t : ℝ`,
`cosh t < exp (t ^ 2 / 2)`. -/
private
theorem cosh_lt_exp_sq_div_two {t : ℝ} (ht : t ≠ 0) : Real.cosh t < Real.exp (t ^ 2 / 2) := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · simpa [Real.cosh_neg, neg_sq] using cosh_lt_exp_sq_div_two_of_pos (neg_pos.mpr ht_neg)
  · exact absurd rfl ht
  · exact cosh_lt_exp_sq_div_two_of_pos ht_pos

/-- **Gaussian majorant for `Real.cosh`**: for every `t : ℝ`, `cosh t ≤ exp (t ^ 2 / 2)`. -/
private theorem cosh_le_exp_sq_div_two (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  by_cases ht : t = 0
  · subst ht; simp
  · exact (cosh_lt_exp_sq_div_two ht).le

/-- **Centered hyperbolic-cosine MGF bound**: if `Y` is a.e. measurable on a probability space
`(β, ν)`, satisfies `|Y y| ≤ K` a.e. with `0 ≤ K`, and has mean `∫ y, Y y ∂ν = 0`, then
`∫ y, exp (t * Y y) ∂ν ≤ cosh (t * K)` for every `t : ℝ`. -/
theorem integral_exp_mul_le_cosh_of_abs_le_of_integral_eq_zero {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] {Y : β → ℝ} (hY : AEMeasurable Y ν) {K : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ᵐ y ∂ν, |Y y| ≤ K) (hmean : ∫ y, Y y ∂ν = 0) (t : ℝ) :
    ∫ y, Real.exp (t * Y y) ∂ν ≤ Real.cosh (t * K) := by
  by_cases hK0 : K = 0
  · subst hK0
    have h1 : ∀ᵐ y ∂ν, Real.exp (t * Y y) = 1 :=
      hbound.mono fun y hy ↦ by simp [abs_nonpos_iff.mp hy]
    rw [integral_congr_ae h1]; simp
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hIcc : ∀ᵐ y ∂ν, Y y ∈ Set.Icc (-K) K := hbound.mono fun _ hy ↦ abs_le.mp hy
    have hY_int : Integrable Y ν := Integrable.of_mem_Icc (-K) K hY hIcc
    let c₀ : ℝ := (K * Real.exp (t * (-K)) - (-K) * Real.exp (t * K)) / (K - (-K))
    let c₁ : ℝ := (Real.exp (t * K) - Real.exp (t * (-K))) / (K - (-K))
    calc
      ∫ y, Real.exp (t * Y y) ∂ν ≤ ∫ y, (c₀ + c₁ * Y y) ∂ν :=
        integral_mono_ae (integrable_exp_mul_of_mem_Icc hY hIcc)
          ((integrable_const c₀).add (hY_int.const_mul c₁))
          (hIcc.mono fun _ hy ↦ Real.exp_mul_le_add_mul (by linarith : -K < K) hy t)
      _ = c₀ + c₁ * ∫ y, Y y ∂ν := by
          rw [integral_add (integrable_const c₀) (hY_int.const_mul c₁),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ = Real.cosh (t * K) := by
          rw [hmean, mul_zero, add_zero]; dsimp only [c₀]; rw [Real.cosh_eq]
          field_simp [hK_pos.ne']; ring

/-- The `k`-step averaged prefix expectation of `f` under `Measure.pi μ`, fixing coordinates with
index `< k` to `x` and integrating over coordinates with index `≥ k`. -/
noncomputable def averagedPrefix {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i : Fin n, Measure (α i)) (f : (∀ i : Fin n, α i) → ℝ) (k : ℕ)
    (x : ∀ i : Fin n, α i) : ℝ :=
  ∫ z, f (fun i ↦ if i.1 < k then x i else z i) ∂Measure.pi μ

/-- Function-level unfolding of `averagedPrefix`. -/
theorem averagedPrefix_def {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i : Fin n, Measure (α i)) (f : (∀ i : Fin n, α i) → ℝ) (k : ℕ) :
    averagedPrefix μ f k = fun x ↦ ∫ z, f (fun i ↦ if i.1 < k then x i else z i) ∂Measure.pi μ :=
  by rfl

/-- Pointwise evaluation formula for `averagedPrefix`. -/
theorem averagedPrefix_apply {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i : Fin n, Measure (α i)) (f : (∀ i : Fin n, α i) → ℝ) (k : ℕ)
    (x : ∀ i : Fin n, α i) :
    averagedPrefix μ f k x = ∫ z, f (fun i ↦ if i.1 < k then x i else z i) ∂Measure.pi μ :=
  by rfl

@[simp]
theorem averagedPrefix_zero {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i : Fin n, Measure (α i)) (f : (∀ i : Fin n, α i) → ℝ) (x : ∀ i : Fin n, α i) :
    averagedPrefix μ f 0 x = ∫ z, f z ∂Measure.pi μ := by
  simp [averagedPrefix]

/-- For `n ≤ k`, all coordinates satisfy `i.1 < k`, so `averagedPrefix μ f k x = f x` on any
product of probability measures. -/
theorem averagedPrefix_of_ge {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i : Fin n, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i : Fin n, α i) → ℝ) {k : ℕ} (hk : n ≤ k) (x : ∀ i : Fin n, α i) :
    averagedPrefix μ f k x = f x := by
  have heq : ∀ z : ∀ i : Fin n, α i, (fun i ↦ if i.1 < k then x i else z i) = x := fun z ↦ by
    funext i; exact ite_eq_left_iff.mpr fun h ↦ absurd (i.isLt.trans_le hk) h
  simp [averagedPrefix, heq]

@[simp]
theorem averagedPrefix_self {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i : Fin n, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i : Fin n, α i) → ℝ) (x : ∀ i : Fin n, α i) :
    averagedPrefix μ f n x = f x :=
  averagedPrefix_of_ge μ f le_rfl x

/-- `averagedPrefix μ f k x` depends only on coordinates `x i` with `i.1 < k`. -/
theorem averagedPrefix_eq_of_eq_lt {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i : Fin n, Measure (α i)) (f : (∀ i : Fin n, α i) → ℝ) (k : ℕ)
    {x x' : ∀ i : Fin n, α i} (hxx' : ∀ i : Fin n, i.1 < k → x i = x' i) :
    averagedPrefix μ f k x = averagedPrefix μ f k x' := by
  dsimp only [averagedPrefix]; congr 1; funext z; congr 1; funext i
  split_ifs with hi
  · exact hxx' i hi
  · rfl

private lemma abs_integral_le_of_abs_le {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {g : β → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂ν| ≤ C := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦
    (Real.norm_eq_abs _).trans_le (hg x))).trans_eq (by simp)

private lemma integrable_of_abs_le {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsFiniteMeasure ν] {g : β → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hC x))

private lemma abs_le_of_abs_sub_le {a b K : ℝ} (h : |a - b| ≤ K) : |a| ≤ |b| + K := by
  linarith [abs_sub_abs_le_abs_sub a b]

private lemma splice_update_succ {n : ℕ} {α : Fin n → Type*} (i : Fin n) (x z : ∀ j, α j)
    (y : α i) :
    (fun j : Fin n ↦ if j.1 < i.1 + 1 then Function.update x i y j else z j) =
      Function.update (fun j : Fin n ↦ if j.1 < i.1 then x j else z j) i y := by
  funext j; by_cases hji : j = i
  · subst hji; simp
  · rw [Function.update_of_ne hji, Function.update_of_ne hji]
    by_cases hjlt : j.1 < i.1
    · simp [hjlt, Nat.lt_succ_of_lt hjlt]
    · have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      simp [hjlt, show ¬ j.1 < i.1 + 1 by omega]

private lemma measurable_splice_const {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (k : ℕ) (x : ∀ i : Fin n, α i) :
    Measurable (fun z : ∀ i : Fin n, α i ↦ fun i : Fin n ↦ if i.1 < k then x i else z i) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i.1 < k
  · simp [hi]
  · simpa [hi] using measurable_pi_apply i

/-- Measurability of `averagedPrefix μ f k` for any measurable observable `f`. -/
theorem measurable_averagedPrefix {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i : Fin n, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (averagedPrefix μ f k) := by
  let P := {i : Fin n // i.1 < k}
  let combine : (∀ i : P, α i.1) → (∀ i : Fin n, α i) → (∀ i : Fin n, α i) :=
    fun u z i ↦ if hi : i.1 < k then u ⟨i, hi⟩ else z i
  have hcombine_meas : Measurable (Function.uncurry combine) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i.1 < k
    · have heq : (fun q : (∀ j : P, α j.1) × (∀ j : Fin n, α j) ↦
          Function.uncurry combine q i) = fun q ↦ q.1 (⟨i, hi⟩ : P) := by
        funext q; simp [Function.uncurry, combine, hi]
      rw [heq]; exact (measurable_pi_apply (⟨i, hi⟩ : P)).comp measurable_fst
    · have heq : (fun q : (∀ j : P, α j.1) × (∀ j : Fin n, α j) ↦
          Function.uncurry combine q i) = fun q ↦ q.2 i := by
        funext q; simp [Function.uncurry, combine, hi]
      rw [heq]; exact (measurable_pi_apply i).comp measurable_snd
  have hunc : StronglyMeasurable (Function.uncurry fun u z ↦ f (combine u z)) :=
    (hf.comp hcombine_meas).stronglyMeasurable
  exact hunc.integral_prod_right.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

private lemma abs_sub_integral_le_of_averaged_differences {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} {K : ℝ}
    (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K)
    (x : ∀ j, α j) :
    |f x - ∫ y, f y ∂Measure.pi μ| ≤ (n : ℝ) * K := by
  rw [← averagedPrefix_self μ f x, ← averagedPrefix_zero μ f x,
    ← Finset.sum_range_sub (fun k ↦ averagedPrefix μ f k x) n]
  calc
    |∑ k ∈ Finset.range n, (averagedPrefix μ f (k + 1) x - averagedPrefix μ f k x)|
      ≤ ∑ k ∈ Finset.range n, |averagedPrefix μ f (k + 1) x - averagedPrefix μ f k x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range n, K :=
        Finset.sum_le_sum fun k hk ↦ hdiff ⟨k, Finset.mem_range.mp hk⟩ x
    _ = (n : ℝ) * K := by simp

private lemma abs_le_of_averaged_differences {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} {K : ℝ}
    (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K)
    (x : ∀ j, α j) :
    |f x| ≤ |∫ y, f y ∂Measure.pi μ| + (n : ℝ) * K :=
  abs_le_of_abs_sub_le (abs_sub_integral_le_of_averaged_differences μ hdiff x)

/-- Any measurable observable satisfying the averaged bounded-differences condition is globally
bounded and therefore integrable under `Measure.pi μ`. -/
theorem integrable_of_averaged_differences {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {K : ℝ} (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K) :
    Integrable f (Measure.pi μ) :=
  integrable_of_abs_le hf (|∫ y, f y ∂Measure.pi μ| + (n : ℝ) * K)
    (abs_le_of_averaged_differences μ hdiff)

/-- Integrability of `averagedPrefix μ f k` under `Measure.pi μ` for any measurable observable
with averaged bounded differences. -/
theorem integrable_averagedPrefix {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i : Fin n, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f) {K : ℝ}
    (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K) (k : ℕ) :
    Integrable (averagedPrefix μ f k) (Measure.pi μ) :=
  integrable_of_abs_le (measurable_averagedPrefix μ hf k) (|∫ y, f y ∂Measure.pi μ| + (n : ℝ) * K)
    fun _ ↦ abs_integral_le_of_abs_le (Measure.pi μ)
      fun _ ↦ abs_le_of_averaged_differences μ hdiff _

private lemma integral_update_averagedPrefix_succ_of_slice_bdd {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    (i : Fin n) (x : ∀ j, α j) {M : ℝ}
    (hslice_bdd : ∀ (y : α i) (z : ∀ j, α j),
      |f (fun j ↦ if j.1 < i.1 + 1 then Function.update x i y j else z j)| ≤ M) :
    (∫ y : α i, averagedPrefix μ f (i.1 + 1) (Function.update x i y) ∂μ i) =
      averagedPrefix μ f i.1 x := by
  let hx : (∀ j, α j) → ℝ := fun z ↦ f (fun j ↦ if j.1 < i.1 then x j else z j)
  have hhx_meas : Measurable hx := hf.comp (measurable_splice_const i.1 x)
  have hslice_eq : ∀ (y : α i) (z : ∀ j, α j),
      f (fun j ↦ if j.1 < i.1 + 1 then Function.update x i y j else z j) =
        hx (Function.update z i y) := fun y z ↦ by
    rw [splice_update_succ i x z y]; dsimp only [hx]; congr 1; funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]
  have hhx_bdd : ∀ z, |hx z| ≤ M := fun z ↦ by
    simpa only [hslice_eq (z i) z, Function.update_eq_self] using hslice_bdd (z i) z
  have hhx_int : Integrable hx (Measure.pi μ) := integrable_of_abs_le hhx_meas M hhx_bdd
  have hprod_int : Integrable (fun q : (∀ j, α j) × α i ↦ hx (Function.update q.1 i q.2))
      ((Measure.pi μ).prod (μ i)) :=
    integrable_of_abs_le (hhx_meas.comp measurable_update') M fun _ ↦ hhx_bdd _
  have hinner : ∀ y : α i,
      averagedPrefix μ f (i.1 + 1) (Function.update x i y) =
        ∫ z, hx (Function.update z i y) ∂Measure.pi μ := fun y ↦ by
    dsimp only [averagedPrefix]; congr 1; funext z; exact hslice_eq y z
  simp_rw [hinner]
  rw [← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
  exact TauCeti.integral_integral_update_pi μ i hhx_int

/-- Integrating `averagedPrefix μ f (i.1 + 1) (Function.update x i y)` over `y` against `μ i`
recovers `averagedPrefix μ f i.1 x` whenever `f` is measurable and globally bounded. -/
theorem integral_update_averagedPrefix_succ {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) (i : Fin n) (x : ∀ j, α j) :
    (∫ y : α i, averagedPrefix μ f (i.1 + 1) (Function.update x i y) ∂μ i) =
      averagedPrefix μ f i.1 x :=
  integral_update_averagedPrefix_succ_of_slice_bdd μ hf i x fun _ _ ↦ hf_bdd _

private lemma downward_bound_of_averagedPrefix_update {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {K : ℝ}
    (hupd : ∀ (i : Fin n) (x : ∀ j, α j) (y y' : α i),
      |averagedPrefix μ f (i.1 + 1) (Function.update x i y) -
        averagedPrefix μ f (i.1 + 1) (Function.update x i y')| ≤ K) :
    ∀ d : ℕ, d ≤ n →
      ∀ (x z : ∀ j, α j),
        |f (fun j ↦ if j.1 < n - d then x j else z j)| ≤
          |averagedPrefix μ f (n - d) x| + (d : ℝ) * K := by
  intro d; induction d with
  | zero =>
    intro _ x z
    have heq : (fun j : Fin n ↦ if j.1 < n - 0 then x j else z j) = x := by
      funext j; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    rw [heq, Nat.sub_zero, averagedPrefix_self]; simp
  | succ d ih =>
    intro hdn x z
    let k : ℕ := n - (d + 1)
    let i : Fin n := ⟨k, by omega⟩
    have hk_succ : k + 1 = n - d := by omega
    have hunif : ∀ (y : α i) (z' : ∀ j, α j),
        |f (fun j ↦ if j.1 < k + 1 then Function.update x i y j else z' j)| ≤
          |averagedPrefix μ f (k + 1) x| + ((d + 1 : ℕ) : ℝ) * K := fun y z' ↦ by
      have h1 := ih (by omega) (Function.update x i y) z'; rw [← hk_succ] at h1
      have h2 := abs_le_of_abs_sub_le (show |averagedPrefix μ f (k + 1) (Function.update x i y) -
        averagedPrefix μ f (k + 1) x| ≤ K by
          simpa only [i, Function.update_eq_self] using hupd i x y (x i))
      push_cast; linarith
    have havg_eq := integral_update_averagedPrefix_succ_of_slice_bdd μ hf i x hunif
    have hslice_int :
        Integrable (fun y' : α i ↦ averagedPrefix μ f (k + 1) (Function.update x i y')) (μ i) :=
      integrable_of_abs_le ((measurable_averagedPrefix μ hf (k + 1)).comp (measurable_update x))
        (|averagedPrefix μ f (k + 1) x| + K) fun y' ↦ abs_le_of_abs_sub_le (by
          simpa only [i, Function.update_eq_self] using hupd i x y' (x i))
    have hstep_z : |averagedPrefix μ f (k + 1) (Function.update x i (z i)) -
        averagedPrefix μ f k x| ≤ K := by
      rw [show averagedPrefix μ f (k + 1) (Function.update x i (z i)) =
          ∫ _ : α i, averagedPrefix μ f (k + 1) (Function.update x i (z i)) ∂μ i by simp,
        ← havg_eq, ← integral_sub (integrable_const _) hslice_int]
      exact abs_integral_le_of_abs_le (μ i) fun y' ↦ hupd i x (z i) y'
    have hih_z := ih (by omega) (Function.update x i (z i)) z; rw [← hk_succ] at hih_z
    have htri := abs_sub_abs_le_abs_sub
      (averagedPrefix μ f (k + 1) (Function.update x i (z i))) (averagedPrefix μ f k x)
    have heq : (fun j : Fin n ↦ if j.1 < k + 1 then Function.update x i (z i) j else z j) =
        fun j : Fin n ↦ if j.1 < k then x j else z j := by
      rw [splice_update_succ i x z (z i),
        ← show (fun j : Fin n ↦ if j.1 < k then x j else z j) i = z i from
          ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [i]), Function.update_eq_self]
    rw [heq] at hih_z; dsimp only [k] at hstep_z hih_z htri ⊢; push_cast at hih_z ⊢; linarith

/-- **Single-coordinate averaged oscillation implies prefix-difference bounds**: if `f` is
measurable and `|averagedPrefix μ f (i.1 + 1) (Function.update x i y) -
  averagedPrefix μ f (i.1 + 1) (Function.update x i y')| ≤ K` for all `i, x, y, y'`, then
`|averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K` for all `i, x`. -/
theorem abs_averagedPrefix_succ_sub_le_of_update {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {K : ℝ}
    (hupd : ∀ (i : Fin n) (x : ∀ j, α j) (y y' : α i),
      |averagedPrefix μ f (i.1 + 1) (Function.update x i y) -
        averagedPrefix μ f (i.1 + 1) (Function.update x i y')| ≤ K)
    (i : Fin n) (x : ∀ j, α j) :
    |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K := by
  let x₀ : ∀ j, α j := fun j ↦ Classical.choice (nonempty_of_isProbabilityMeasure (μ j))
  have hf_bdd : ∀ z : ∀ j, α j, |f z| ≤ |∫ y, f y ∂Measure.pi μ| + (n : ℝ) * K := fun z ↦ by
    simpa [Nat.sub_self, averagedPrefix_zero] using
      downward_bound_of_averagedPrefix_update μ hf hupd n le_rfl x₀ z
  have havg_eq := integral_update_averagedPrefix_succ μ hf hf_bdd i x
  have hint_slice : Integrable (fun y : α i ↦ averagedPrefix μ f (i.1 + 1) (Function.update x i y))
      (μ i) :=
    integrable_of_abs_le ((measurable_averagedPrefix μ hf (i.1 + 1)).comp (measurable_update x))
      (|∫ y, f y ∂Measure.pi μ| + (n : ℝ) * K)
      fun _ ↦ abs_integral_le_of_abs_le (Measure.pi μ) fun _ ↦ hf_bdd _
  rw [show averagedPrefix μ f (i.1 + 1) x =
      ∫ _ : α i, averagedPrefix μ f (i.1 + 1) x ∂μ i by simp,
    ← havg_eq, ← integral_sub (integrable_const _) hint_slice]
  exact abs_integral_le_of_abs_le (μ i) fun y ↦ by
    simpa only [Function.update_eq_self] using hupd i x (x i) y

/-- **Coordinatewise bounded differences imply averaged prefix-difference bounds**. -/
theorem abs_averagedPrefix_succ_sub_le_of_hasBoundedDifferences {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {c : Fin n → ℝ} (hbd : HasBoundedDifferences f c) (i : Fin n) (x : ∀ j, α j) :
    |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ c i := by
  let x₀ : ∀ j, α j := fun j ↦ Classical.choice (nonempty_of_isProbabilityMeasure (μ j))
  have hint_of_k : ∀ k : ℕ, Integrable (fun z ↦ f (fun j ↦ if j.1 < k then x j else z j))
      (Measure.pi μ) := fun k ↦
    integrable_of_abs_le (hf.comp (measurable_splice_const k x)) ((∑ j, c j) + |f x₀|)
      fun z ↦ hbd.abs_le_sum_add_abs x₀ _
  dsimp only [averagedPrefix]
  rw [← integral_sub (hint_of_k (i.1 + 1)) (hint_of_k i.1)]
  refine abs_integral_le_of_abs_le (Measure.pi μ) fun z ↦ ?_
  have heq : (fun j : Fin n ↦ if j.1 < i.1 + 1 then x j else z j) =
      Function.update (fun j : Fin n ↦ if j.1 < i.1 then x j else z j) i (x i) := by
    rw [← splice_update_succ i x z (x i), Function.update_eq_self]
  rw [heq]
  exact hasBoundedDifferences_iff.mp hbd i _ _ fun j hji ↦ Function.update_of_ne hji _ _

/-- **Hyperbolic-cosine MGF majorant under averaged bounded differences**: if `f` is measurable
and `|averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K` for all `i, x` with `0 ≤ K`,
then `∫ x, exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ ≤ (cosh (t * K)) ^ n`. -/
theorem integral_exp_mul_sub_integral_le_cosh_pow_of_averaged_differences {n : ℕ}
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : 0 ≤ K)
    (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K) (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ ≤
      (Real.cosh (t * K)) ^ n := by
  let M : ℝ := |∫ y, f y ∂Measure.pi μ| + (n : ℝ) * K
  have hF_bdd : ∀ (k : ℕ) (x : ∀ j, α j), |averagedPrefix μ f k x| ≤ M := fun _ _ ↦
    abs_integral_le_of_abs_le (Measure.pi μ) fun _ ↦ abs_le_of_averaged_differences μ hdiff _
  let G : ℕ → (∀ j, α j) → ℝ :=
    fun k x ↦ Real.exp (t * (averagedPrefix μ f k x - averagedPrefix μ f 0 x))
  have hG_int : ∀ k : ℕ, Integrable (G k) (Measure.pi μ) := fun k ↦
    integrable_of_abs_le
      (((measurable_averagedPrefix μ hf k).sub (measurable_averagedPrefix μ hf 0)).const_mul
        t |>.exp)
      (Real.exp (|t| * (2 * M))) fun x ↦ by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by linarith [hF_bdd k x, hF_bdd 0 x])) (abs_nonneg t)))
  have hind : ∀ k : ℕ, k ≤ n → ∫ x, G k x ∂Measure.pi μ ≤ (Real.cosh (t * K)) ^ k := by
    intro k; induction k with
    | zero => intro _; rw [show G 0 = fun _ ↦ 1 by funext x; simp [G]]; simp
    | succ k ih =>
      intro hkn
      have hk_lt : k < n := Nat.lt_of_succ_le hkn
      let i : Fin n := ⟨k, hk_lt⟩
      let Δ : (∀ j, α j) → ℝ := fun x ↦ averagedPrefix μ f (k + 1) x - averagedPrefix μ f k x
      have hΔ_meas : Measurable Δ :=
        (measurable_averagedPrefix μ hf (k + 1)).sub (measurable_averagedPrefix μ hf k)
      have hGk_upd : ∀ (x : ∀ j, α j) (y : α i), G k (Function.update x i y) = G k x := fun x y ↦ by
        dsimp only [G]
        rw [averagedPrefix_eq_of_eq_lt μ f k
              (fun j hj ↦ Function.update_of_ne (fun h ↦ by subst h; exact Nat.lt_irrefl _ hj) y x),
            averagedPrefix_eq_of_eq_lt μ f 0 (fun j hj ↦ absurd hj (Nat.not_lt_zero _))]
      have hGsucc_upd : ∀ (x : ∀ j, α j) (y : α i),
          G (k + 1) (Function.update x i y) =
            G k x * Real.exp (t * Δ (Function.update x i y)) := fun x y ↦ by
        rw [← hGk_upd x y]; dsimp only [G, Δ]; rw [← Real.exp_add]; congr 1; ring
      have hinner_le : ∀ x : ∀ j, α j,
          (∫ y : α i, Real.exp (t * Δ (Function.update x i y)) ∂μ i) ≤ Real.cosh (t * K) := by
        intro x
        have hFsucc_int :
            Integrable (fun y : α i ↦ averagedPrefix μ f (k + 1) (Function.update x i y)) (μ i) :=
          integrable_of_abs_le
            ((measurable_averagedPrefix μ hf (k + 1)).comp (measurable_update x)) M
            fun _ ↦ hF_bdd (k + 1) _
        have hΔy_mean : ∫ y : α i, Δ (Function.update x i y) ∂μ i = 0 := by
          have hsub : (fun y : α i ↦ Δ (Function.update x i y)) =
              fun y ↦ averagedPrefix μ f (k + 1) (Function.update x i y) -
                averagedPrefix μ f k x := funext fun y ↦ by
            dsimp only [Δ]
            rw [averagedPrefix_eq_of_eq_lt μ f k
              (fun j hj ↦ Function.update_of_ne (fun h ↦ by subst h; exact Nat.lt_irrefl _ hj) y x)]
          rw [hsub, integral_sub hFsucc_int (integrable_const _), integral_const, probReal_univ,
            one_smul]
          exact sub_eq_zero.mpr (integral_update_averagedPrefix_succ μ hf
            (abs_le_of_averaged_differences μ hdiff) i x)
        exact integral_exp_mul_le_cosh_of_abs_le_of_integral_eq_zero (μ i)
          (hΔ_meas.comp (measurable_update x)).aemeasurable hK
          (Filter.Eventually.of_forall fun y ↦ hdiff i _) hΔy_mean t
      have houter_int : Integrable
          (fun x ↦ G k x * ∫ y : α i, Real.exp (t * Δ (Function.update x i y)) ∂μ i)
          (Measure.pi μ) := by
        refine (hG_int k).mul_bdd (c := Real.cosh (t * K))
          (((hΔ_meas.comp measurable_update').const_mul t).exp.stronglyMeasurable
            |>.integral_prod_right.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
        exact hinner_le x
      rw [← TauCeti.integral_integral_update_pi μ i (hG_int (k + 1))]
      simp_rw [hGsucc_upd, integral_const_mul]
      refine ((integral_mono houter_int ((hG_int k).mul_const _) fun x ↦
          mul_le_mul_of_nonneg_left (hinner_le x) (Real.exp_pos _).le).trans_eq
        (integral_mul_const _ _)).trans ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (ih hk_lt.le) (Real.cosh_pos _).le
  simpa only [G, averagedPrefix_self, averagedPrefix_zero] using hind n le_rfl

/-- **Sub-Gaussian MGF property under averaged bounded differences** with variance proxy
`n * K.toNNReal ^ 2`. -/
theorem hasSubgaussianMGF_sub_integral_of_averaged_differences {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : 0 ≤ K)
    (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ) (n * K.toNNReal ^ 2)
      (Measure.pi μ) := by
  refine ⟨fun t ↦ integrable_of_abs_le ((hf.sub_const _).const_mul t |>.exp)
      (Real.exp (|t| * ((n : ℝ) * K))) fun x ↦ ?_, fun t ↦ ?_⟩
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (abs_sub_integral_le_of_averaged_differences μ hdiff x)
        (abs_nonneg t)))
  · rw [mgf]
    calc
      ∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ
        ≤ (Real.cosh (t * K)) ^ n :=
          integral_exp_mul_sub_integral_le_cosh_pow_of_averaged_differences μ hf hK hdiff t
      _ ≤ (Real.exp ((t * K) ^ 2 / 2)) ^ n :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_sq_div_two (t * K)) n
      _ = Real.exp (((n * K.toNNReal ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; rw [Real.coe_toNNReal K hK]; ring

/-- **Strict one-sided upper tail Azuma-Hoeffding bound under averaged bounded differences**:
for all `0 ≤ K` and `0 ≤ lam`,
`(Measure.pi μ).real {x | lam < f x - ∫ y, f y ∂Measure.pi μ} <
  exp (-lam ^ 2 / (2 * K ^ 2 * n))`. -/
theorem measureReal_sub_integral_gt_lt_of_averaged_differences {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : 0 ≤ K)
    (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Measure.pi μ).real {x | lam < f x - ∫ y, f y ∂Measure.pi μ} <
      Real.exp (-lam ^ 2 / (2 * K ^ 2 * n)) := by
  let Z : (∀ i : Fin n, α i) → ℝ := fun x ↦ f x - ∫ y, f y ∂Measure.pi μ
  have hf_int : Integrable f (Measure.pi μ) := integrable_of_averaged_differences μ hf hdiff
  have hZ_meas : Measurable Z := hf.sub_const _
  have hZ_int : Integrable Z (Measure.pi μ) := hf_int.sub (integrable_const _)
  have hZ_mean : ∫ x, Z x ∂Measure.pi μ = 0 := by
    dsimp only [Z]
    rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  change (Measure.pi μ).real {x | lam < Z x} < Real.exp (-lam ^ 2 / (2 * K ^ 2 * n))
  rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg n) hK) with hnk0 | hnk_pos
  · have hempty : {x : ∀ i : Fin n, α i | lam < Z x} = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      change ¬ (lam < Z x); rw [not_lt]
      have h0 := abs_sub_integral_le_of_averaged_differences μ hdiff x
      rw [← hnk0, abs_nonpos_iff] at h0; dsimp only [Z] at h0 ⊢; linarith
    rw [hempty]; simp [Real.exp_pos]
  have hn_r : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_left hnk_pos hK
  have hK_pos : 0 < K := pos_of_mul_pos_right hnk_pos (Nat.cast_nonneg n)
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_r
  by_cases hlam0 : lam = 0
  · subst hlam0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    by_contra hge; push Not at hge
    have heq1 : (Measure.pi μ).real {x | (0 : ℝ) < Z x} = 1 :=
      le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) hge
    have hae_pos : ∀ᵐ x ∂Measure.pi μ, 0 < Z x := by
      rw [ae_iff]; exact (measureReal_eq_zero_iff (measure_ne_top (Measure.pi μ) _)).mp (by
        rw [show {a | ¬(0 : ℝ) < Z a} = {x | (0 : ℝ) < Z x}ᶜ from rfl,
          probReal_compl_eq_one_sub (measurableSet_lt measurable_const hZ_meas), heq1, sub_self])
    have hae_false : ∀ᵐ _ : ∀ i : Fin n, α i ∂Measure.pi μ, False := by
      filter_upwards [hae_pos,
        (integral_eq_zero_iff_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le) hZ_int).mp hZ_mean]
        with x hpos hzero
      simp only [Pi.zero_apply] at hzero; linarith
    exact absurd (by rw [ae_iff] at hae_false; simp at hae_false : (Measure.pi μ) Set.univ = 0)
      (by simp)
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    let t : ℝ := lam / (K ^ 2 * (n : ℝ))
    have ht_pos : 0 < t := by positivity
    have hmarkov : Real.exp (t * lam) * (Measure.pi μ).real {x | lam < Z x} ≤
        ∫ x, Real.exp (t * Z x) ∂Measure.pi μ := by
      have hs_meas : MeasurableSet {x | lam < Z x} := measurableSet_lt measurable_const hZ_meas
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hs_meas]
      refine integral_mono ((integrable_const (Real.exp (t * lam))).indicator hs_meas)
        ((hasSubgaussianMGF_sub_integral_of_averaged_differences μ hf hK_pos.le
          hdiff).integrable_exp_mul t) fun x ↦ ?_
      by_cases hx : x ∈ {x | lam < Z x}
      · rw [Set.indicator_of_mem hx, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (le_of_lt hx) ht_pos.le
      · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
    have hmgf_lt : ∫ x, Real.exp (t * Z x) ∂Measure.pi μ <
        Real.exp ((n : ℝ) * ((t * K) ^ 2 / 2)) :=
      (integral_exp_mul_sub_integral_le_cosh_pow_of_averaged_differences μ hf hK_pos.le
        hdiff t).trans_lt ((pow_lt_pow_left₀ (cosh_lt_exp_sq_div_two (by positivity))
          (Real.cosh_pos _).le hn_pos.ne').trans_eq (Real.exp_nat_mul _ _).symm)
    calc
      (Measure.pi μ).real {x | lam < Z x}
        < Real.exp ((n : ℝ) * ((t * K) ^ 2 / 2)) / Real.exp (t * lam) :=
          (lt_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans_lt hmgf_lt)
      _ = Real.exp ((n : ℝ) * ((t * K) ^ 2 / 2) - t * lam) := (Real.exp_sub _ _).symm
      _ = Real.exp (-lam ^ 2 / (2 * K ^ 2 * (n : ℝ))) := by
          congr 1; dsimp only [t]; field_simp [hK_pos.ne', hn_r.ne']; ring

/-- **Strict one-sided lower tail Azuma-Hoeffding bound under averaged bounded differences**:
for all `0 ≤ K` and `0 ≤ lam`,
`(Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ < -lam} <
  exp (-lam ^ 2 / (2 * K ^ 2 * n))`. -/
theorem measureReal_sub_integral_lt_neg_lt_of_averaged_differences {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : 0 ≤ K)
    (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ < -lam} <
      Real.exp (-lam ^ 2 / (2 * K ^ 2 * n)) := by
  have hneg_diff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ (fun y ↦ -f y) (i.1 + 1) x -
        averagedPrefix μ (fun y ↦ -f y) i.1 x| ≤ K := fun i x ↦ by
    have havg : ∀ k : ℕ, averagedPrefix μ (fun y ↦ -f y) k x = -averagedPrefix μ f k x :=
      fun k ↦ by dsimp only [averagedPrefix]; exact integral_neg _
    rw [havg (i.1 + 1), havg i.1,
      show -averagedPrefix μ f (i.1 + 1) x - -averagedPrefix μ f i.1 x =
        -(averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x) by ring, abs_neg]
    exact hdiff i x
  rw [show {x : ∀ i : Fin n, α i | f x - ∫ y, f y ∂Measure.pi μ < -lam} =
      {x : ∀ i : Fin n, α i | lam < (-f x) - ∫ y, -f y ∂Measure.pi μ} by
    ext x; simp only [Set.mem_ofPred_eq, integral_neg]; constructor <;> intro h <;> linarith]
  exact measureReal_sub_integral_gt_lt_of_averaged_differences μ hf.neg hK hneg_diff hlam

/-- **Strict two-sided Azuma-Hoeffding concentration inequality under averaged bounded
differences**: for all `0 ≤ K` and `0 ≤ lam`,
`(Measure.pi μ).real {x | lam < |f x - ∫ y, f y ∂Measure.pi μ|} <
  2 * exp (-lam ^ 2 / (2 * K ^ 2 * n))`. -/
theorem measureReal_abs_sub_integral_gt_lt_of_averaged_differences {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : 0 ≤ K)
    (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Measure.pi μ).real {x | lam < |f x - ∫ y, f y ∂Measure.pi μ|} <
      2 * Real.exp (-lam ^ 2 / (2 * K ^ 2 * n)) := by
  have hunion : {x : ∀ i : Fin n, α i | lam < |f x - ∫ y, f y ∂Measure.pi μ|} ⊆
      {x | lam < f x - ∫ y, f y ∂Measure.pi μ} ∪
        {x | f x - ∫ y, f y ∂Measure.pi μ < -lam} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases lt_abs.mp hx with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  calc
    (Measure.pi μ).real {x | lam < |f x - ∫ y, f y ∂Measure.pi μ|}
      ≤ (Measure.pi μ).real {x | lam < f x - ∫ y, f y ∂Measure.pi μ} +
          (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ < -lam} :=
        (measureReal_mono hunion).trans (measureReal_union_le _ _)
    _ < Real.exp (-lam ^ 2 / (2 * K ^ 2 * n)) + Real.exp (-lam ^ 2 / (2 * K ^ 2 * n)) :=
        add_lt_add (measureReal_sub_integral_gt_lt_of_averaged_differences μ hf hK hdiff hlam)
          (measureReal_sub_integral_lt_neg_lt_of_averaged_differences μ hf hK hdiff hlam)
    _ = 2 * Real.exp (-lam ^ 2 / (2 * K ^ 2 * n)) := by ring

/-- **Strict two-sided Azuma-Hoeffding concentration inequality from single-coordinate averaged
oscillation bounds**. -/
theorem measureReal_abs_sub_integral_gt_lt_of_averagedPrefix_update {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : Fin n, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : 0 ≤ K)
    (hupd : ∀ (i : Fin n) (x : ∀ j, α j) (y y' : α i),
      |averagedPrefix μ f (i.1 + 1) (Function.update x i y) -
        averagedPrefix μ f (i.1 + 1) (Function.update x i y')| ≤ K)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Measure.pi μ).real {x | lam < |f x - ∫ y, f y ∂Measure.pi μ|} <
      2 * Real.exp (-lam ^ 2 / (2 * K ^ 2 * n)) :=
  measureReal_abs_sub_integral_gt_lt_of_averaged_differences μ hf hK
    (abs_averagedPrefix_succ_sub_le_of_update μ hf hupd) hlam

/-- **Strict two-sided averaged-differences Azuma-Hoeffding inequality for `iIndepFun` families**
with specified marginal laws `μ : ∀ i : Fin n, Measure (α i)`. -/
theorem measureReal_abs_sub_integral_gt_lt_of_hasLaw_pi_averaged_differences
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i : Fin n, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i : Fin n, Ω → α i} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (μ i) P)
    {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K)
    (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ K)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    P.real {ω | lam < |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} <
      2 * Real.exp (-lam ^ 2 / (2 * K ^ 2 * n)) := by
  have hpi : HasLaw (fun ω i ↦ X i ω) (Measure.pi μ) P := hindep.hasLaw_pi hX
  rw [show (∫ ω', f (fun i ↦ X i ω') ∂P) = ∫ y, f y ∂Measure.pi μ from
      hpi.integral_comp hf.aestronglyMeasurable,
    hpi.measureReal_eq (p := fun x ↦ lam < |f x - ∫ y, f y ∂Measure.pi μ|)
      (measurableSet_lt measurable_const (hf.sub_const _).norm)]
  exact measureReal_abs_sub_integral_gt_lt_of_averaged_differences μ hf hK hdiff hlam

/-- **Strict two-sided averaged-differences Azuma-Hoeffding inequality for arbitrary `iIndepFun`
families** on a probability space `(Ω, P)`, stated directly in terms of pushforward marginals
`fun i ↦ P.map (X i)`. -/
theorem measureReal_abs_sub_integral_gt_lt_of_iIndepFun
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i : Fin n, Ω → α i} (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    {f : (∀ i : Fin n, α i) → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K)
    (hdiff : ∀ (i : Fin n) (x : ∀ j, α j),
      |averagedPrefix (fun j ↦ P.map (X j)) f (i.1 + 1) x -
        averagedPrefix (fun j ↦ P.map (X j)) f i.1 x| ≤ K)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    P.real {ω | lam < |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} <
      2 * Real.exp (-lam ^ 2 / (2 * K ^ 2 * n)) := by
  let μ : ∀ i : Fin n, Measure (α i) := fun i ↦ P.map (X i)
  have hprob : ∀ i : Fin n, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  exact measureReal_abs_sub_integral_gt_lt_of_hasLaw_pi_averaged_differences P μ hindep
    (fun i ↦ ⟨(hX i).aemeasurable, rfl⟩) hf hK hdiff hlam

end AveragedDifferencesAzuma

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- **Non-vacuity witness for modulo-`l` Bernoulli discrepancy**: for `n = 2`, `l = 2`, `h = 0`,
and `p = 1 / 3`, `|Bin(2, 1/3).real {k | k % 2 = 0} - 1 / 2| = 1 / 18 ≤ 1 / 9`, matching the
Fourier bound `(1 - 2 * (1/3) * (2/3) * (1 - cos π)) ^ (2 / 2)`. -/
theorem exists_nontrivial_bernoulli_mod_discrepancy_witness :
    ∃ p : unitInterval,
      0 < (2 : ℕ) ∧ (0 : ℕ) < 2 ∧
        |Bin(2, p).real {k : ℕ | k % 2 = 0} - (1 : ℝ) / 2| = 1 / 18 ∧
        0 < |Bin(2, p).real {k : ℕ | k % 2 = 0} - (1 : ℝ) / 2| ∧
        |Bin(2, p).real {k : ℕ | k % 2 = 0} - (1 : ℝ) / 2| ≤
          (1 - 2 * (p : ℝ) * (1 - p) * (1 - Real.cos (2 * Real.pi / 2))) ^ ((2 : ℝ) / 2) := by
  let p : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  have hcongr : ({k : ℕ | k % 2 = 0} : Set ℕ) =ᵐ[Bin(2, p)] ({0} : Set ℕ) ∪ ({2} : Set ℕ) := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(2, p)))] with k hk
    dsimp only [id_eq] at hk
    simp only [Set.mem_union, Set.mem_singleton_iff]; omega
  have hprob : Bin(2, p).real {k : ℕ | k % 2 = 0} = 5 / 9 := by
    rw [measureReal_congr hcongr,
      measureReal_union (by simp : Disjoint ({0} : Set ℕ) ({2} : Set ℕ))
        (measurableSet_singleton 2),
      binomial_real_singleton, binomial_real_singleton, (rfl : (p : ℝ) = 1 / 3)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]; norm_num
  have habs_eq : |Bin(2, p).real {k : ℕ | k % 2 = 0} - (1 : ℝ) / 2| = 1 / 18 := by
    rw [hprob]; norm_num
  refine ⟨p, by norm_num, by norm_num, habs_eq, by rw [habs_eq]; norm_num, ?_⟩
  exact abs_binomial_sum_mod_sub_inv_le 2 2 0 (by norm_num) (by norm_num) p

/-- **Non-vacuity witness for the strict averaged-differences Azuma inequality**: on the nontrivial
two-bit product space `Fin 2 → Bool` with fair Bernoulli marginals, `f x = (Bool.rec 0 1 (x 0)) +
(Bool.rec 0 1 (x 1))` has mean `1`, averaged-difference bound `K = 1 / 2`, and strictly positive
tail probability `1 / 4` at `lam = 1 / 2`, strictly below
`2 * exp (-(1/2)^2 / (2 * (1/2)^2 * 2))`. -/
theorem exists_nontrivial_averaged_differences_witness :
    ∃ (μ : Fin 2 → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (μ i))
      (f : (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧
      Measurable f ∧
      (∀ (i : Fin 2) (x : Fin 2 → Bool),
        |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ (1 / 2 : ℝ)) ∧
      0 < (Measure.pi μ).real {x | (1 / 2 : ℝ) < |f x - ∫ y, f y ∂Measure.pi μ|} ∧
      (Measure.pi μ).real {x | (1 / 2 : ℝ) < |f x - ∫ y, f y ∂Measure.pi μ|} <
        2 * Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2 * 2)) := by
  let μ : Fin 2 → Measure Bool := fun _ ↦ Ber(true, false, halfUnit)
  let φ : Bool → ℝ := fun b ↦ Bool.rec 0 1 b
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ φ (x 0) + φ (x 1)
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hf_meas : Measurable f :=
    (hφ_meas.comp (measurable_pi_apply 0)).add (hφ_meas.comp (measurable_pi_apply 1))
  have h_eval_int : ∀ i : Fin 2, ∫ z : Fin 2 → Bool, φ (z i) ∂Measure.pi μ = 1 / 2 := fun i ↦ by
    rw [← integral_map (measurable_pi_apply i).aemeasurable hφ_meas.aestronglyMeasurable,
      (measurePreserving_eval μ i).map_eq]
    dsimp only [μ, φ]; rw [integral_bernoulliMeasure]; simp [coe_halfUnit]
  have hf_int : ∫ y, f y ∂Measure.pi μ = 1 := by
    dsimp only [f]
    rw [integral_add Integrable.of_finite Integrable.of_finite, h_eval_int 0, h_eval_int 1]
    norm_num
  have havg1 : ∀ x : Fin 2 → Bool, averagedPrefix μ f 1 x = φ (x 0) + 1 / 2 := fun x ↦ by
    dsimp only [averagedPrefix, f]
    rw [show (fun z : Fin 2 → Bool ↦ φ (if (0 : Fin 2).1 < 1 then x 0 else z 0) +
        φ (if (1 : Fin 2).1 < 1 then x 1 else z 1)) = fun z ↦ φ (x 0) + φ (z 1) by funext z; simp,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul, h_eval_int 1]
  have hdiff : ∀ (i : Fin 2) (x : Fin 2 → Bool),
      |averagedPrefix μ f (i.1 + 1) x - averagedPrefix μ f i.1 x| ≤ (1 / 2 : ℝ) := by
    intro i x; fin_cases i
    · simp only [zero_add, havg1 x, averagedPrefix_zero, hf_int]
      rw [show φ (x 0) + 1 / 2 - 1 = φ (x 0) - 1 / 2 by ring]; cases x 0 <;> norm_num [φ]
    · simp only [Nat.reduceAdd, averagedPrefix_self, havg1 x]
      rw [show φ (x 0) + φ (x 1) - (φ (x 0) + 1 / 2) = φ (x 1) - 1 / 2 by ring]
      cases x 1 <;> norm_num [φ]
  have hpos_prob :
      0 < (Measure.pi μ).real {x | (1 / 2 : ℝ) < |f x - ∫ y, f y ∂Measure.pi μ|} := by
    rw [hf_int]
    have hsub : ({fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) ⊆
        {x : Fin 2 → Bool | (1 / 2 : ℝ) < |f x - 1|} := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
      simp only [Set.mem_ofPred_eq, f, φ]; norm_num
    have hber : ∀ i : Fin 2, μ i ({true} : Set Bool) = ENNReal.ofReal (1 / 2) := fun _ ↦ by
      dsimp only [μ]
      rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
        ENNReal.coe_nnreal_eq]; rfl
    have hsing : (Measure.pi μ).real ({fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) = 1 / 4 := by
      rw [measureReal_def,
        show ({fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) = Set.univ.pi fun _ ↦ {true} by
          ext x; simp [funext_iff],
        Measure.pi_pi]
      simp_rw [hber, Fin.prod_univ_two, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    exact (by norm_num : (0 : ℝ) < 1 / 4).trans_le (hsing ▸ measureReal_mono hsub)
  exact ⟨μ, fun _ ↦ inferInstance, f, inferInstance, hf_meas, hdiff, hpos_prob,
    measureReal_abs_sub_integral_gt_lt_of_averaged_differences μ hf_meas (by norm_num) hdiff
      (by norm_num)⟩

end Witnesses

end ProbabilityTheory
