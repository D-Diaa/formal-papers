module

public import PaperLib.Probability.BorelCantelli.Conditional
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Moments.Azuma

/-!
# Kronecker–Van Ryzin Convergence, Azuma–Hoeffding Grid Bounds, and Truncated $L^2$ Inequalities

This module develops almost-sure convergence tools and truncated martingale inequalities used in
martingale strong laws and sequential nonparametric estimation:

1. **Kronecker bridges** (`Real.tendsto_inv_mul_sum_Icc_one_zero_of_tendsto_sum_div`,
   `Real.tendsto_inv_mul_sum_Icc_one_zero_of_summable_div`,
   `Real.tendsto_inv_mul_sum_Icc_int_zero_of_summable_div`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_range_zero_of_ae_summable_div`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_range_succ_zero_of_ae_summable_div`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_one_zero_of_ae_summable_div`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_int_zero_of_ae_summable_div`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_range_zero_of_ae_summable_abs_div`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_one_zero_of_ae_summable_abs_div`): bridging the
   deterministic Kronecker lemma from `PaperLib.Probability.BorelCantelli.Conditional` to
   `Finset.Icc 1 n`, `Finset.Icc (1 : ℤ) (n : ℤ)`, and almost-sure (and absolute-summable) forms.
2. **Tonelli series criterion and Van Ryzin's lemma**
   (`ProbabilityTheory.ae_summable_of_summable_integral`,
   `ProbabilityTheory.ae_tendsto_sum_of_summable_integral`,
   `ProbabilityTheory.ae_summable_of_summable_integral_condExp`,
   `ProbabilityTheory.ae_tendsto_sum_Icc_one_of_summable_integral_condExp`): almost-sure series
   convergence for a.e.-nonnegative integrable sequences on arbitrary and finite measure spaces.
3. **Tail truncation and combined Kronecker–Van Ryzin convergence**
   (`ProbabilityTheory.upperTailTrunc`,
   `ProbabilityTheory.norm_upperTailTrunc_le_rpow_mul`,
   `ProbabilityTheory.integrable_upperTailTrunc_of_integrable_rpow`,
   `ProbabilityTheory.integral_abs_upperTailTrunc_le`,
   `ProbabilityTheory.ae_summable_div_add_condExp_of_summable_integral_div`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_add_condExp_of_summable`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_one_add_condExp_of_summable`,
   `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_int_add_condExp_of_summable`): tail truncation
   moment bounds and combined Kronecker–Van Ryzin convergence on `Finset.range`, `Finset.Icc 1 n`,
   and `Finset.Icc (1 : ℤ) (n : ℤ)`.
4. **Azuma–Hoeffding wrappers and finite-grid Borel–Cantelli**
   (`ProbabilityTheory.hasSubgaussianMGF_sum_range_of_martingale_diff`,
   `ProbabilityTheory.azuma_hoeffding_ge_le`, `ProbabilityTheory.azuma_hoeffding_abs_ge_le`,
   `ProbabilityTheory.azuma_hoeffding_abs_ge_le_of_const_bound`,
   `ProbabilityTheory.azuma_hoeffding_abs_sum_Icc_int_sub_condExp_ge_le`,
   `ProbabilityTheory.azuma_hoeffding_abs_sum_Icc_one_sub_condExp_ge_le`,
   `ProbabilityTheory.measureReal_sup_abs_ge_le_card_mul`,
   `ProbabilityTheory.ae_tendsto_sup'_abs_zero_of_summable_card_mul`,
   `ProbabilityTheory.ae_tendsto_max_abs_sum_of_azuma`): bridging `TauCeti.Probability`'s
   Azuma–Hoeffding inequality to shifted `ℕ`- and `ℤ`-indexed martingale differences and finite
   covering-grid Borel–Cantelli limits.
5. **Chow–Teicher truncated $L^2$ inequality and Lyapunov $2p$-th moment bound**
   (`ProbabilityTheory.memLp_sub_condExp`,
   `ProbabilityTheory.integral_sub_condExp_mul_condExp_eq_zero`,
   `ProbabilityTheory.setIntegral_sub_condExp_sq_gt_le`,
   `ProbabilityTheory.setIntegral_sq_gt_le_rpow_mul`,
   `ProbabilityTheory.setIntegral_sub_condExp_sq_gt_le_rpow_mul`): $L^2$ orthogonality,
   Chow–Teicher Corollary 9.5.2 (using `ProbabilityTheory.integral_sub_condExp_sq_le` from
   `PaperLib.Statistics.Bayesian.MeanSquareError`), and $(2p)$-th moment tail control.
6. **Non-vacuity and sharpness witnesses** on the fair-coin probability space over `Bool`.

## Main declarations

* `Real.tendsto_inv_mul_sum_Icc_one_zero_of_tendsto_sum_div`,
  `Real.tendsto_inv_mul_sum_Icc_one_zero_of_summable_div`,
  `Real.tendsto_inv_mul_sum_Icc_int_zero_of_summable_div`,
  `ProbabilityTheory.sum_Icc_int_eq_sum_Icc_nat`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_range_zero_of_ae_summable_div`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_range_succ_zero_of_ae_summable_div`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_one_zero_of_ae_summable_div`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_int_zero_of_ae_summable_div`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_range_zero_of_ae_summable_abs_div`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_one_zero_of_ae_summable_abs_div`: deterministic and
  almost-sure Kronecker bridges.
* `ProbabilityTheory.ae_summable_of_summable_integral`,
  `ProbabilityTheory.ae_tendsto_sum_of_summable_integral`: Tonelli series criterion on arbitrary
  measure spaces.
* `ProbabilityTheory.ae_summable_of_summable_integral_condExp`,
  `ProbabilityTheory.ae_tendsto_sum_Icc_one_of_summable_integral_condExp`: Van Ryzin's lemma on
  finite measure spaces.
* `ProbabilityTheory.upperTailTrunc`, `ProbabilityTheory.upperTailTrunc_def`,
  `ProbabilityTheory.upperTailTrunc_apply`, `ProbabilityTheory.norm_upperTailTrunc_le_rpow_mul`,
  `ProbabilityTheory.integrable_upperTailTrunc_of_integrable_rpow`,
  `ProbabilityTheory.integral_abs_upperTailTrunc_le`,
  `ProbabilityTheory.ae_summable_div_add_condExp_of_summable_integral_div`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_add_condExp_of_summable`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_one_add_condExp_of_summable`,
  `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_int_add_condExp_of_summable`: tail truncation API
  and combined Kronecker–Van Ryzin convergence.
* `ProbabilityTheory.hasSubgaussianMGF_sum_range_of_martingale_diff`,
  `ProbabilityTheory.azuma_hoeffding_ge_le`, `ProbabilityTheory.azuma_hoeffding_abs_ge_le`,
  `ProbabilityTheory.azuma_hoeffding_abs_ge_le_of_const_bound`,
  `ProbabilityTheory.azuma_hoeffding_abs_sum_Icc_int_sub_condExp_ge_le`,
  `ProbabilityTheory.azuma_hoeffding_abs_sum_Icc_one_sub_condExp_ge_le`,
  `ProbabilityTheory.measureReal_sup_abs_ge_le_card_mul`,
  `ProbabilityTheory.ae_tendsto_sup'_abs_zero_of_summable_card_mul`,
  `ProbabilityTheory.ae_tendsto_max_abs_sum_of_azuma`: Azuma–Hoeffding wrappers and grid
  Borel–Cantelli limits.
* `ProbabilityTheory.memLp_sub_condExp`,
  `ProbabilityTheory.integral_sub_condExp_mul_condExp_eq_zero`,
  `ProbabilityTheory.setIntegral_sub_condExp_sq_gt_le`,
  `ProbabilityTheory.setIntegral_sq_gt_le_rpow_mul`,
  `ProbabilityTheory.setIntegral_sub_condExp_sq_gt_le_rpow_mul`: Chow–Teicher truncated $L^2$
  inequality and $2p$-th moment Lyapunov bound.
* `ProbabilityTheory.exists_nontrivial_vanRyzin_kronecker`,
  `ProbabilityTheory.exists_nontrivial_azuma_martingale_diff`,
  `ProbabilityTheory.exists_sharp_integral_sub_condExp_sq_and_chowTeicher`: nontrivial fair-coin
  non-vacuity and sharpness witnesses.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Deterministic and almost-sure Kronecker bridges -/

namespace Real

private lemma sum_range_succ_ite_zero (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), if k = 0 then 0 else f k) = ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    simp

/-- **Kronecker's lemma** (`Finset.Icc 1 n` partial-sum form): if `b : ℕ → ℝ` is monotone on
`Set.Ici 1` with `0 < b 1` and `b n → +∞`, and if `∑ k ∈ Finset.Icc 1 n, x k / b k → L`, then
`(b n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, x k → 0` as `n → ∞`. -/
theorem tendsto_inv_mul_sum_Icc_one_zero_of_tendsto_sum_div {x b : ℕ → ℝ} {L : ℝ}
    (hb1 : 0 < b 1) (hb_mono : MonotoneOn b (Set.Ici 1)) (hb_top : Tendsto b atTop atTop)
    (hu : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, x k / b k) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, x k) atTop (𝓝 0) := by
  let x' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else x k
  let b' : ℕ → ℝ := fun k ↦ if k = 0 then b 1 else b k
  have hb0' : 0 < b' 0 := by simp [b', hb1]
  have hb_mono' : Monotone b' := fun i j hij ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp [hi, hj]
    · have h1j : 1 ≤ j := Nat.pos_of_ne_zero hj
      simpa [b', hi, hj] using hb_mono (by simp) (by simpa using h1j) h1j
    · omega
    · simpa [b', hi, hj] using hb_mono (by simp only [Set.mem_Ici]; omega)
        (by simp only [Set.mem_Ici]; omega) hij
  have hb_top' : Tendsto b' atTop atTop :=
    hb_top.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by simp [b', Nat.ne_of_gt hn]⟩)
  have hu_succ : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), x' k / b' k) atTop (𝓝 L) := by
    refine hu.congr fun n ↦ ?_
    rw [← sum_range_succ_ite_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = 0 <;> simp [x', b', hk]
  have hmain := Real.tendsto_inv_mul_sum_range_succ_zero_of_tendsto_sum_div hb0' hb_mono' hb_top'
    ((tendsto_add_atTop_iff_nat 1).mp hu_succ)
  refine hmain.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [sum_range_succ_ite_zero]
  simp [b', Nat.ne_of_gt hn]

/-- **Kronecker's lemma** (`Finset.Icc 1 n` summable form): if `b : ℕ → ℝ` is monotone on
`Set.Ici 1` with `0 < b 1` and `b n → +∞`, and if `fun k ↦ x k / b k` is summable in `ℝ`, then
`(b n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, x k → 0` as `n → ∞`. -/
theorem tendsto_inv_mul_sum_Icc_one_zero_of_summable_div {x b : ℕ → ℝ}
    (hb1 : 0 < b 1) (hb_mono : MonotoneOn b (Set.Ici 1)) (hb_top : Tendsto b atTop atTop)
    (hs : Summable (fun k ↦ x k / b k)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.Icc 1 n, x k) atTop (𝓝 0) := by
  have hsub : Summable (fun k ↦ if k = 0 then 0 else x k / b k) :=
    (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hs).congr fun k ↦ by simp)
  have hu : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, x k / b k) atTop
      (𝓝 (∑' k, if k = 0 then 0 else x k / b k)) := by
    refine ((tendsto_add_atTop_iff_nat 1).mpr hsub.hasSum.tendsto_sum_nat).congr fun n ↦ ?_
    exact sum_range_succ_ite_zero (fun k ↦ x k / b k) n
  exact tendsto_inv_mul_sum_Icc_one_zero_of_tendsto_sum_div hb1 hb_mono hb_top hu

/-- **Kronecker's lemma** (`Finset.Icc (1 : ℤ) (n : ℤ)` summable form): if `b : ℤ → ℝ` is monotone
on `{t : ℤ | 1 ≤ t}` with `0 < b 1` and `b n → +∞`, and `k ↦ x k / b k` is summable over `ℕ`,
then `(b n)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), x t → 0` as `n → ∞`. -/
theorem tendsto_inv_mul_sum_Icc_int_zero_of_summable_div {x b : ℤ → ℝ}
    (hb1 : 0 < b 1) (hb_mono : ∀ ⦃i j : ℤ⦄, 1 ≤ i → i ≤ j → b i ≤ b j)
    (hb_top : Tendsto (fun n : ℕ ↦ b (n : ℤ)) atTop atTop)
    (hs : Summable (fun k : ℕ ↦ x (k : ℤ) / b (k : ℤ))) :
    Tendsto (fun n : ℕ ↦ (b (n : ℤ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), x t) atTop (𝓝 0) := by
  have hm : MonotoneOn (fun n : ℕ ↦ b (n : ℤ)) (Set.Ici 1) :=
    fun i hi j hj hij ↦ hb_mono (by simpa using hi) (Int.ofNat_le.mpr hij)
  refine (tendsto_inv_mul_sum_Icc_one_zero_of_summable_div
    (x := fun k : ℕ ↦ x (k : ℤ)) (b := fun k : ℕ ↦ b (k : ℤ))
    hb1 hm hb_top hs).congr fun n ↦ ?_
  congr 1
  refine Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ℤ))
    (fun t ht ↦ by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Nat.cast_injective h) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  have ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
  exact ⟨t.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

end Real

namespace ProbabilityTheory

section KroneckerBridges

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}

/-- Reindexing helper rewriting a sum over `Finset.Icc (1 : ℤ) (n : ℤ)` as a sum over
`Finset.Icc 1 n` on `ℕ`. -/
theorem sum_Icc_int_eq_sum_Icc_nat (f : ℤ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), f t = ∑ t ∈ Finset.Icc 1 n, f (t : ℤ) := by
  refine (Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ℤ))
    (fun t ht ↦ by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Nat.cast_injective h) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)).symm
  have ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
  exact ⟨t.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma sum_Icc_one_eq_sum_range_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, f t = ∑ t ∈ Finset.range n, f (t + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma summable_div_of_summable_abs_div {x b : ℕ → ℝ} (hb : ∀ t, 0 ≤ b t)
    (hs : Summable (fun t ↦ |x t| / b t)) : Summable (fun t ↦ x t / b t) := by
  refine Summable.of_norm (hs.congr fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hb t)]

/-- Almost-sure **Kronecker lemma** (`Finset.range n` form) on an arbitrary measure space. -/
theorem ae_tendsto_inv_mul_sum_range_zero_of_ae_summable_div {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hs : ∀ᵐ ω ∂P, Summable (fun t ↦ X t ω / b t)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (b n)⁻¹ * ∑ t ∈ Finset.range n, X t ω) atTop (𝓝 0) :=
  hs.mono fun _ hω ↦ Real.tendsto_inv_mul_sum_range_zero_of_summable_div hb0 hb_mono hb_top hω

/-- Almost-sure **Kronecker lemma** (`Finset.range (n + 1)` form) on an arbitrary measure space. -/
theorem ae_tendsto_inv_mul_sum_range_succ_zero_of_ae_summable_div {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hs : ∀ᵐ ω ∂P, Summable (fun t ↦ X t ω / b t)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (b n)⁻¹ * ∑ t ∈ Finset.range (n + 1), X t ω) atTop (𝓝 0) :=
  hs.mono fun _ hω ↦
    Real.tendsto_inv_mul_sum_range_succ_zero_of_summable_div hb0 hb_mono hb_top hω

/-- Almost-sure **Kronecker lemma** (`Finset.Icc 1 n` form) on an arbitrary measure space. -/
theorem ae_tendsto_inv_mul_sum_Icc_one_zero_of_ae_summable_div {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hb1 : 0 < b 1) (hb_mono : MonotoneOn b (Set.Ici 1)) (hb_top : Tendsto b atTop atTop)
    (hs : ∀ᵐ ω ∂P, Summable (fun t ↦ X t ω / b t)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (b n)⁻¹ * ∑ t ∈ Finset.Icc 1 n, X t ω) atTop (𝓝 0) :=
  hs.mono fun _ hω ↦ Real.tendsto_inv_mul_sum_Icc_one_zero_of_summable_div hb1 hb_mono hb_top hω

/-- Almost-sure **Kronecker lemma** (`Finset.Icc (1 : ℤ) (n : ℤ)` form) on an arbitrary measure
space. -/
theorem ae_tendsto_inv_mul_sum_Icc_int_zero_of_ae_summable_div {X : ℤ → Ω → ℝ} {b : ℤ → ℝ}
    (hb1 : 0 < b 1) (hb_mono : ∀ ⦃i j : ℤ⦄, 1 ≤ i → i ≤ j → b i ≤ b j)
    (hb_top : Tendsto (fun n : ℕ ↦ b (n : ℤ)) atTop atTop)
    (hs : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ X (t : ℤ) ω / b (t : ℤ))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (b (n : ℤ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), X t ω)
      atTop (𝓝 0) :=
  hs.mono fun _ hω ↦ Real.tendsto_inv_mul_sum_Icc_int_zero_of_summable_div hb1 hb_mono hb_top hω

/-- Almost-sure **Kronecker lemma** (`Finset.range n` form) under a.e. absolute summability. -/
theorem ae_tendsto_inv_mul_sum_range_zero_of_ae_summable_abs_div {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hs : ∀ᵐ ω ∂P, Summable (fun t ↦ |X t ω| / b t)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (b n)⁻¹ * ∑ t ∈ Finset.range n, X t ω) atTop (𝓝 0) :=
  ae_tendsto_inv_mul_sum_range_zero_of_ae_summable_div hb0 hb_mono hb_top
    (hs.mono fun _ hω ↦ summable_div_of_summable_abs_div
      (fun t ↦ (hb0.trans_le (hb_mono (Nat.zero_le t))).le) hω)

/-- Almost-sure **Kronecker lemma** (`Finset.Icc 1 n` form) under a.e. absolute summability. -/
theorem ae_tendsto_inv_mul_sum_Icc_one_zero_of_ae_summable_abs_div {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hb1 : 0 < b 1) (hb_mono : MonotoneOn b (Set.Ici 1)) (hb_top : Tendsto b atTop atTop)
    (hs : ∀ᵐ ω ∂P, Summable (fun t ↦ |X t ω| / b t)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (b n)⁻¹ * ∑ t ∈ Finset.Icc 1 n, X t ω) atTop (𝓝 0) :=
  ae_tendsto_inv_mul_sum_Icc_one_zero_of_ae_summable_div hb1 hb_mono hb_top <| hs.mono fun ω hω ↦ by
    have hs1 : Summable (fun t ↦ |X (t + 1) ω| / b (t + 1)) := (summable_nat_add_iff 1).mpr hω
    have hs1' : Summable (fun t ↦ X (t + 1) ω / b (t + 1)) :=
      summable_div_of_summable_abs_div
        (fun t ↦ (hb1.trans_le (hb_mono (by simp) (by simp) (by omega))).le) hs1
    exact (summable_nat_add_iff 1).mp hs1'

end KroneckerBridges

/-! ### Tonelli series criterion and Van Ryzin's lemma -/

section VanRyzin

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Tonelli series criterion**: on any measure space `P`, an a.e.-nonnegative integrable
sequence with summable expectations is almost everywhere summable. -/
theorem ae_summable_of_summable_integral {ξ : ℕ → Ω → ℝ}
    (h_int : ∀ t, Integrable (ξ t) P) (h_nonneg : ∀ t, 0 ≤ᵐ[P] ξ t)
    (h_sum : Summable (fun t ↦ ∫ ω, ξ t ω ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun t ↦ ξ t ω) := by
  have hf_ae : ∀ t, AEMeasurable (fun ω ↦ ENNReal.ofReal (ξ t ω)) P :=
    fun t ↦ (h_int t).aemeasurable.ennreal_ofReal
  have h_lt : ∫⁻ ω, ∑' t, ENNReal.ofReal (ξ t ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum hf_ae]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (h_int _) (h_nonneg _)]
    exact h_sum.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hf_ae) h_lt,
    ae_all_iff.mpr h_nonneg] with ω hω_lt hω_nn
  exact (ENNReal.summable_toReal hω_lt.ne).congr fun t ↦ ENNReal.toReal_ofReal (hω_nn t)

/-- Partial-sum convergence form of the **Tonelli series criterion**. -/
theorem ae_tendsto_sum_of_summable_integral {ξ : ℕ → Ω → ℝ}
    (h_int : ∀ t, Integrable (ξ t) P) (h_nonneg : ∀ t, 0 ≤ᵐ[P] ξ t)
    (h_sum : Summable (fun t ↦ ∫ ω, ξ t ω ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ t ∈ Finset.range n, ξ t ω) atTop (𝓝 (∑' t, ξ t ω)) :=
  (ae_summable_of_summable_integral h_int h_nonneg h_sum).mono
    fun _ hω ↦ hω.hasSum.tendsto_sum_nat

/-- **Van Ryzin's lemma**: on a finite measure space, if `ξ t` are integrable, a.e.-nonnegative,
and `∑' t, ∫ P[ξ (t + 1) | ℱ t] ∂P` converges for sub-`σ`-algebras `ℱ t ≤ m₀`, then
`t ↦ ξ t ω` is almost everywhere summable. -/
theorem ae_summable_of_summable_integral_condExp [IsFiniteMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} (hm : ∀ t, ℱ t ≤ m₀) {ξ : ℕ → Ω → ℝ}
    (h_int : ∀ t, Integrable (ξ t) P) (h_nonneg : ∀ t, 0 ≤ᵐ[P] ξ t)
    (h_sum : Summable (fun t ↦ ∫ ω, (P[ξ (t + 1) | ℱ t]) ω ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun t ↦ ξ t ω) := by
  have h_sum' : Summable (fun t ↦ ∫ ω, ξ t ω ∂P) :=
    (summable_nat_add_iff 1).mp (h_sum.congr fun t ↦ integral_condExp (hm t))
  exact ae_summable_of_summable_integral h_int h_nonneg h_sum'

/-- Partial-sum `Finset.Icc 1 n` convergence form of **Van Ryzin's lemma**. -/
theorem ae_tendsto_sum_Icc_one_of_summable_integral_condExp [IsFiniteMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} (hm : ∀ t, ℱ t ≤ m₀) {ξ : ℕ → Ω → ℝ}
    (h_int : ∀ t, Integrable (ξ t) P) (h_nonneg : ∀ t, 0 ≤ᵐ[P] ξ t)
    (h_sum : Summable (fun t ↦ ∫ ω, (P[ξ (t + 1) | ℱ t]) ω ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ t ∈ Finset.Icc 1 n, ξ t ω) atTop (𝓝 (∑' t, ξ (t + 1) ω)) := by
  refine (ae_summable_of_summable_integral_condExp hm h_int h_nonneg h_sum).mono fun ω hω ↦ ?_
  have hω' : Summable (fun t ↦ ξ (t + 1) ω) := (summable_nat_add_iff 1).mpr hω
  exact hω'.hasSum.tendsto_sum_nat.congr fun n ↦
    (sum_Icc_one_eq_sum_range_succ (fun t ↦ ξ t ω) n).symm

end VanRyzin

/-! ### Tail truncation and combined Kronecker–Van Ryzin convergence -/

section TailTruncationAndKroneckerVanRyzin

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}

/-- Upper-tail truncation `Z⁺(ω) = Z(ω) · 1_{|Z(ω)| ≥ M}` retaining magnitudes at least `M`. -/
noncomputable def upperTailTrunc (Z : Ω → ℝ) (M : ℝ) : Ω → ℝ :=
  {ω | M ≤ |Z ω|}.indicator Z

/-- Definitional unfolding of `ProbabilityTheory.upperTailTrunc`. -/
theorem upperTailTrunc_def (Z : Ω → ℝ) (M : ℝ) :
    upperTailTrunc Z M = {ω | M ≤ |Z ω|}.indicator Z := rfl

@[simp, grind =]
theorem upperTailTrunc_apply (Z : Ω → ℝ) (M : ℝ) (ω : Ω) :
    upperTailTrunc Z M ω = if M ≤ |Z ω| then Z ω else 0 := rfl

/-- Pointwise moment control on the upper-tail truncation: for `M > 0` and `τ ≥ 0`,
`‖upperTailTrunc Z M ω‖ ≤ |Z ω| ^ (τ + 1) * M ^ (-τ)`. -/
theorem norm_upperTailTrunc_le_rpow_mul {M τ : ℝ} (hM : 0 < M) (hτ : 0 ≤ τ)
    (Z : Ω → ℝ) (ω : Ω) :
    ‖upperTailTrunc Z M ω‖ ≤ |Z ω| ^ (τ + 1) * M ^ (-τ) := by
  rw [upperTailTrunc_apply]
  split_ifs with hω
  · have hZpos : 0 < |Z ω| := hM.trans_le hω
    have hdiv : 1 ≤ (|Z ω| / M) ^ τ := Real.one_le_rpow ((one_le_div hM).mpr hω) hτ
    have hrpow : 1 ≤ |Z ω| ^ τ * M ^ (-τ) := by
      rw [Real.div_rpow hZpos.le hM.le, div_eq_mul_inv, ← Real.rpow_neg hM.le] at hdiv
      exact hdiv
    calc
      ‖Z ω‖ = |Z ω| * 1 := by rw [Real.norm_eq_abs, mul_one]
      _ ≤ |Z ω| * (|Z ω| ^ τ * M ^ (-τ)) := mul_le_mul_of_nonneg_left hrpow hZpos.le
      _ = |Z ω| ^ (τ + 1) * M ^ (-τ) := by
        rw [Real.rpow_add hZpos, Real.rpow_one]
        ring
  · rw [norm_zero]
    positivity

/-- Integrability of `upperTailTrunc Z M` from integrability of `|Z| ^ (τ + 1)` for `M > 0`,
`τ ≥ 0`. -/
theorem integrable_upperTailTrunc_of_integrable_rpow {Z : Ω → ℝ} {M τ : ℝ}
    (hM : 0 < M) (hτ : 0 ≤ τ) (hZ_meas : AEStronglyMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ |Z ω| ^ (τ + 1)) P) :
    Integrable (upperTailTrunc Z M) P := by
  have hs : NullMeasurableSet {ω | M ≤ |Z ω|} P :=
    (continuous_abs.measurable.comp_aemeasurable hZ_meas.aemeasurable).nullMeasurable
      measurableSet_Ici
  refine (hZ_int.mul_const (M ^ (-τ))).mono' (hZ_meas.indicator₀ hs)
    (ae_of_all _ fun ω ↦ norm_upperTailTrunc_le_rpow_mul hM hτ Z ω)

/-- Integral bound for the absolute upper-tail truncation:
`∫ |upperTailTrunc Z M| ∂P ≤ (∫ |Z| ^ (τ + 1) ∂P) * M ^ (-τ)`. -/
theorem integral_abs_upperTailTrunc_le {Z : Ω → ℝ} {M τ : ℝ}
    (hM : 0 < M) (hτ : 0 ≤ τ) (hZ_meas : AEStronglyMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ |Z ω| ^ (τ + 1)) P) :
    ∫ ω, |upperTailTrunc Z M ω| ∂P ≤ (∫ ω, |Z ω| ^ (τ + 1) ∂P) * M ^ (-τ) := by
  have hint := (integrable_upperTailTrunc_of_integrable_rpow hM hτ hZ_meas hZ_int).abs
  refine (integral_mono hint (hZ_int.mul_const (M ^ (-τ))) fun ω ↦ ?_).trans_eq
    (integral_mul_const _ _)
  simpa [Real.norm_eq_abs] using norm_upperTailTrunc_le_rpow_mul hM hτ Z ω

/-- Combined Kronecker–Van Ryzin summability: if `ξ t ≥ 0` a.e. are integrable on a finite measure
space, `𝒢 t ≤ m₀`, `b t > 0`, and `∑' t, (∫ ξ t ∂P) / b t < ∞`, then
`t ↦ (ξ t ω + P[ξ t | 𝒢 t] ω) / b t` is almost everywhere summable. -/
theorem ae_summable_div_add_condExp_of_summable_integral_div [IsFiniteMeasure P]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ t, 𝒢 t ≤ m₀) {ξ : ℕ → Ω → ℝ}
    (h_int : ∀ t, Integrable (ξ t) P) (h_nonneg : ∀ t, 0 ≤ᵐ[P] ξ t)
    {b : ℕ → ℝ} (hb : ∀ t, 0 < b t)
    (h_sum : Summable (fun t ↦ (∫ ω, ξ t ω ∂P) / b t)) :
    ∀ᵐ ω ∂P, Summable (fun t ↦ (ξ t ω + (P[ξ t | 𝒢 t]) ω) / b t) := by
  refine ae_summable_of_summable_integral (fun t ↦ ((h_int t).add integrable_condExp).div_const _)
    (fun t ↦ ?_) ?_
  · filter_upwards [h_nonneg t, condExp_nonneg (h_nonneg t)] with ω h1 h2
    exact div_nonneg (add_nonneg h1 h2) (hb t).le
  · refine (h_sum.mul_left 2).congr fun t ↦ ?_
    rw [integral_div, integral_add (h_int t) integrable_condExp, integral_condExp (h𝒢 t)]
    ring

/-- Combined **Kronecker–Van Ryzin** almost-sure limit (`Finset.range (n + 1)` form). -/
theorem ae_tendsto_inv_mul_sum_add_condExp_of_summable [IsFiniteMeasure P]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ t, 𝒢 t ≤ m₀) {ξ : ℕ → Ω → ℝ}
    (h_int : ∀ t, Integrable (ξ t) P) (h_nonneg : ∀ t, 0 ≤ᵐ[P] ξ t)
    {b : ℕ → ℝ} (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (h_sum : Summable (fun t ↦ (∫ ω, ξ t ω ∂P) / b t)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (b n)⁻¹ * ∑ t ∈ Finset.range (n + 1),
      (ξ t ω + (P[ξ t | 𝒢 t]) ω)) atTop (𝓝 0) :=
  ae_tendsto_inv_mul_sum_range_succ_zero_of_ae_summable_div hb0 hb_mono hb_top <|
    ae_summable_div_add_condExp_of_summable_integral_div h𝒢 h_int h_nonneg
      (fun t ↦ hb0.trans_le (hb_mono (Nat.zero_le t))) h_sum

/-- Combined **Kronecker–Van Ryzin** almost-sure limit (`Finset.Icc 1 n` form, allowing `b 0 = 0`
such as `b t = t`). -/
theorem ae_tendsto_inv_mul_sum_Icc_one_add_condExp_of_summable [IsFiniteMeasure P]
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ t, 𝒢 t ≤ m₀) {ξ : ℕ → Ω → ℝ}
    (h_int : ∀ t, Integrable (ξ t) P) (h_nonneg : ∀ t, 0 ≤ᵐ[P] ξ t)
    {b : ℕ → ℝ} (hb1 : 0 < b 1) (hb_mono : MonotoneOn b (Set.Ici 1))
    (hb_top : Tendsto b atTop atTop)
    (h_sum : Summable (fun t ↦ (∫ ω, ξ t ω ∂P) / b t)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (b n)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
      (ξ t ω + (P[ξ t | 𝒢 t]) ω)) atTop (𝓝 0) := by
  let ξ' : ℕ → Ω → ℝ := fun t ω ↦ if t = 0 then 0 else ξ t ω
  let b' : ℕ → ℝ := fun t ↦ if t = 0 then b 1 else b t
  have h_int' : ∀ t, Integrable (ξ' t) P := fun t ↦ by
    by_cases ht : t = 0
    · simp [ξ', ht]
    · simpa [ξ', ht] using h_int t
  have h_nn' : ∀ t, 0 ≤ᵐ[P] ξ' t := fun t ↦ by
    by_cases ht : t = 0
    · exact ae_of_all _ fun _ ↦ by simp [ξ', ht]
    · simpa [ξ', ht] using h_nonneg t
  have hb' : ∀ t, 0 < b' t := fun t ↦ by
    by_cases ht : t = 0
    · simp [b', ht, hb1]
    · simpa [b', ht] using hb1.trans_le (hb_mono (by simp) (by simp only [Set.mem_Ici]; omega)
        (by omega))
  have h_sum' : Summable (fun t ↦ (∫ ω, ξ' t ω ∂P) / b' t) :=
    (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr h_sum).congr fun t ↦ by
      simp [ξ', b'])
  have h_as := ae_summable_div_add_condExp_of_summable_integral_div h𝒢 h_int' h_nn' hb' h_sum'
  have h_summ : ∀ᵐ ω ∂P, Summable (fun t ↦ (ξ t ω + (P[ξ t | 𝒢 t]) ω) / b t) := by
    refine h_as.mono fun ω hω ↦
      (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hω).congr fun t ↦ ?_)
    have hξ : ξ' (t + 1) = ξ (t + 1) := funext fun _ ↦ by simp [ξ']
    simp [b', hξ]
  exact ae_tendsto_inv_mul_sum_Icc_one_zero_of_ae_summable_div hb1 hb_mono hb_top h_summ

/-- Combined **Kronecker–Van Ryzin** almost-sure limit (`Finset.Icc (1 : ℤ) (n : ℤ)` form). -/
theorem ae_tendsto_inv_mul_sum_Icc_int_add_condExp_of_summable [IsFiniteMeasure P]
    {𝒢 : ℤ → MeasurableSpace Ω} (h𝒢 : ∀ t, 𝒢 t ≤ m₀) {ξ : ℤ → Ω → ℝ}
    (h_int : ∀ t, Integrable (ξ t) P) (h_nonneg : ∀ t, 0 ≤ᵐ[P] ξ t)
    {b : ℤ → ℝ} (hb1 : 0 < b 1) (hb_mono : ∀ ⦃i j : ℤ⦄, 1 ≤ i → i ≤ j → b i ≤ b j)
    (hb_top : Tendsto (fun n : ℕ ↦ b (n : ℤ)) atTop atTop)
    (h_sum : Summable (fun t : ℕ ↦ (∫ ω, ξ (t : ℤ) ω ∂P) / b (t : ℤ))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (b (n : ℤ))⁻¹ *
      ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), (ξ t ω + (P[ξ t | 𝒢 t]) ω)) atTop (𝓝 0) := by
  have hm : MonotoneOn (fun n : ℕ ↦ b (n : ℤ)) (Set.Ici 1) :=
    fun i hi j hj hij ↦ hb_mono (by simpa using hi) (Int.ofNat_le.mpr hij)
  refine (ae_tendsto_inv_mul_sum_Icc_one_add_condExp_of_summable
    (𝒢 := fun t : ℕ ↦ 𝒢 (t : ℤ)) (fun t ↦ h𝒢 _)
    (ξ := fun t : ℕ ↦ ξ (t : ℤ)) (fun t ↦ h_int _) (fun t ↦ h_nonneg _)
    hb1 hm hb_top h_sum).mono fun ω hω ↦ hω.congr fun n ↦ ?_
  congr 1
  exact (sum_Icc_int_eq_sum_Icc_nat (fun t ↦ ξ t ω + (P[ξ t | 𝒢 t]) ω) n).symm

end TailTruncationAndKroneckerVanRyzin

/-! ### Azuma–Hoeffding wrappers and finite-grid Borel–Cantelli -/

section AzumaAndGridBorelCantelli

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}

private def shiftDiff (D : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 => D t

private def shiftBound (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) : ℕ → ℝ≥0
  | 0 => 0
  | t + 1 => NNReal.mk (c t) (hc t)

private lemma stronglyAdapted_shiftDiff {ℱ : Filtration ℕ m₀} {D : ℕ → Ω → ℝ}
    (h_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t)) :
    StronglyAdapted ℱ (shiftDiff D) := by
  rintro (_ | t)
  · exact stronglyMeasurable_const
  · exact h_adapted t

private lemma sum_range_succ_shiftDiff (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range (n + 1), shiftDiff D i ω = ∑ t ∈ Finset.range n, D t ω := by
  rw [Finset.sum_range_succ']
  simp [shiftDiff]

private lemma sum_range_succ_shiftBound_sq (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (shiftBound c hc i : ℝ) ^ 2 = ∑ t ∈ Finset.range n, c t ^ 2 := by
  rw [Finset.sum_range_succ']
  simp [shiftBound]

/-- Shifted-index `HasSubgaussianMGF` wrapper bridging
`TauCeti.Probability.hasSubgaussianMGF_sum_range_of_mem_Icc`. -/
theorem hasSubgaussianMGF_sum_range_of_martingale_diff [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} {D : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (h_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t))
    (hc : ∀ t, 0 ≤ c t) (h_bound : ∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ c t)
    (h_mart : ∀ t, P[D t | ℱ t] =ᵐ[P] 0) (n : ℕ) :
    HasSubgaussianMGF (fun ω ↦ ∑ t ∈ Finset.range n, D t ω)
      (∑ t ∈ Finset.range n, NNReal.mk ((c t) ^ 2) (sq_nonneg (c t))) P := by
  have hsub := TauCeti.Probability.hasSubgaussianMGF_sum_range_of_mem_Icc (μ := P)
    (Y := shiftDiff D) (a := fun i ↦ -(shiftBound c hc i : ℝ))
    (b := fun i ↦ (shiftBound c hc i : ℝ)) (stronglyAdapted_shiftDiff h_adapted) (n + 1)
    (fun i _ ↦ by
      cases i with
      | zero => exact ae_of_all _ fun _ ↦ by simp [shiftDiff, shiftBound]
      | succ k => filter_upwards [h_bound k] with ω hω; exact abs_le.mp hω)
    (by simp [shiftDiff]) (fun i _ ↦ h_mart i)
  convert hsub.congr (ae_of_all _ fun ω ↦ sum_range_succ_shiftDiff D n ω) using 1
  symm
  apply NNReal.eq
  push_cast
  rw [Finset.sum_range_succ']
  have h0 : (‖(shiftBound c hc 0 : ℝ) - -(shiftBound c hc 0 : ℝ)‖ / 2) ^ 2 = 0 := by
    simp [shiftBound]
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro t _
  simp only [shiftBound, sub_neg_eq_add, Real.norm_eq_abs, NNReal.coe_mk]
  rw [abs_of_nonneg (by linarith [hc t])]
  ring

/-- One-sided **Azuma–Hoeffding inequality** for shifted martingale differences, bridging
`TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences`. -/
theorem azuma_hoeffding_ge_le [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
    {D : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (h_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t))
    (hc : ∀ t, 0 ≤ c t) (h_bound : ∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ c t)
    (h_mart : ∀ t, P[D t | ℱ t] =ᵐ[P] 0) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ t ∈ Finset.range n, D t ω} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ t ∈ Finset.range n, c t ^ 2)) := by
  have h := TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences
    (μ := P) (Y := shiftDiff D) (b := shiftBound c hc)
    (stronglyAdapted_shiftDiff h_adapted) (n + 1)
    (fun i _ ↦ by
      cases i with
      | zero => exact ae_of_all _ fun _ ↦ by simp [shiftDiff, shiftBound]
      | succ k => exact h_bound k)
    (by simp [shiftDiff]) (fun i _ ↦ h_mart i) hε
  simpa only [sum_range_succ_shiftDiff, sum_range_succ_shiftBound_sq] using h

/-- Two-sided **Azuma–Hoeffding inequality** for shifted martingale differences, bridging
`TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences`. -/
theorem azuma_hoeffding_abs_ge_le [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
    {D : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (h_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t))
    (hc : ∀ t, 0 ≤ c t) (h_bound : ∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ c t)
    (h_mart : ∀ t, P[D t | ℱ t] =ᵐ[P] 0) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ t ∈ Finset.range n, D t ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ t ∈ Finset.range n, c t ^ 2)) := by
  have h := TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
    (μ := P) (Y := shiftDiff D) (b := shiftBound c hc)
    (stronglyAdapted_shiftDiff h_adapted) (n + 1)
    (fun i _ ↦ by
      cases i with
      | zero => exact ae_of_all _ fun _ ↦ by simp [shiftDiff, shiftBound]
      | succ k => exact h_bound k)
    (by simp [shiftDiff]) (fun i _ ↦ h_mart i) hε
  simpa only [sum_range_succ_shiftDiff, sum_range_succ_shiftBound_sq] using h

/-- Constant-bound specialization of the two-sided **Azuma–Hoeffding inequality**. -/
theorem azuma_hoeffding_abs_ge_le_of_const_bound [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
    {D : ℕ → Ω → ℝ} {c : ℝ}
    (h_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t))
    (hc : 0 ≤ c) (h_bound : ∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ c)
    (h_mart : ∀ t, P[D t | ℱ t] =ᵐ[P] 0) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ t ∈ Finset.range n, D t ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (n : ℝ) * c ^ 2)) := by
  have h := azuma_hoeffding_abs_ge_le h_adapted (fun _ ↦ hc) h_bound h_mart n hε
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] using h

private lemma ae_abs_condExp_le_const [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {f : Ω → ℝ} (hf_int : Integrable f P) {M : ℝ}
    (hf_bdd : ∀ᵐ ω ∂P, |f ω| ≤ M) :
    ∀ᵐ ω ∂P, |(P[f | m]) ω| ≤ M := by
  have h1 := condExp_mono (m := m) (integrable_const (-M)) hf_int
    (hf_bdd.mono fun _ hω ↦ (abs_le.mp hω).1)
  have h2 := condExp_mono (m := m) hf_int (integrable_const M)
    (hf_bdd.mono fun _ hω ↦ (abs_le.mp hω).2)
  rw [condExp_const hm (-M)] at h1
  rw [condExp_const hm M] at h2
  filter_upwards [h1, h2] with ω hlo hhi
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- `ℤ`-indexed **Azuma–Hoeffding inequality** on `Finset.Icc (1 : ℤ) (n : ℤ)` for centered
differences `D t - P[D t | ℱ (t - 1)]`, bridging
`TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences`. -/
theorem azuma_hoeffding_abs_sum_Icc_int_sub_condExp_ge_le [IsProbabilityMeasure P]
    {ℱ : ℤ → MeasurableSpace Ω} (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {D : ℤ → Ω → ℝ} {M : ℝ} (n : ℕ) (hM : 0 ≤ M)
    (hD_meas : ∀ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), StronglyMeasurable[ℱ t] (D t))
    (hD_bound : ∀ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), ∀ᵐ ω ∂P, |D t ω| ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ),
      (D t ω - (P[D t | ℱ (t - 1)]) ω)|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (n : ℝ) * (2 * M) ^ 2)) := by
  let ℱ' : Filtration ℕ m₀ :=
    { seq := fun k ↦ ℱ (k : ℤ)
      mono' := fun _ _ h ↦ hℱ_mono (Int.ofNat_le.mpr h)
      le' := fun k ↦ hℱ_le (k : ℤ) }
  let Δ : ℕ → Ω → ℝ := fun t ω ↦
    if t < n then D (t + 1 : ℤ) ω - (P[D (t + 1 : ℤ) | ℱ (t : ℤ)]) ω else 0
  have hmem : ∀ t (ht : t < n), ((t + 1 : ℤ)) ∈ Finset.Icc (1 : ℤ) (n : ℤ) :=
    fun t ht ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hΔ_adap : ∀ t, StronglyMeasurable[ℱ' (t + 1)] (Δ t) := fun t ↦ by
    by_cases ht : t < n
    · simp only [Δ, ht, ↓reduceIte]
      have hcast : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by omega
      change StronglyMeasurable[ℱ ((t + 1 : ℕ) : ℤ)] _
      rw [hcast]
      exact (hD_meas _ (hmem t ht)).sub
        (stronglyMeasurable_condExp.mono (hℱ_mono (by omega)))
    · simp only [Δ, ht, ↓reduceIte]
      exact stronglyMeasurable_const
  have hD_int : ∀ t (ht : t < n), Integrable (D (t + 1 : ℤ)) P := fun t ht ↦
    Integrable.of_bound ((hD_meas _ (hmem t ht)).mono (hℱ_le _)).aestronglyMeasurable M
      ((hD_bound _ (hmem t ht)).mono fun _ hω ↦ by simpa [Real.norm_eq_abs] using hω)
  have hΔ_bdd : ∀ t, ∀ᵐ ω ∂P, |Δ t ω| ≤ 2 * M := fun t ↦ by
    by_cases ht : t < n
    · have hce := ae_abs_condExp_le_const (hℱ_le (t : ℤ)) (hD_int t ht) (hD_bound _ (hmem t ht))
      filter_upwards [hD_bound _ (hmem t ht), hce] with ω h1 h2
      simpa only [Δ, ht, ↓reduceIte] using
        (abs_sub (D (t + 1 : ℤ) ω) ((P[D (t + 1 : ℤ) | ℱ (t : ℤ)]) ω)).trans (by linarith)
    · exact ae_of_all _ fun _ ↦ by simp only [Δ, ht, ↓reduceIte, abs_zero]; positivity
  have hΔ_mart : ∀ t, P[Δ t | ℱ' t] =ᵐ[P] 0 := fun t ↦ by
    by_cases ht : t < n
    · have hce : P[P[D (t + 1 : ℤ) | ℱ (t : ℤ)] | ℱ (t : ℤ)] =
          P[D (t + 1 : ℤ) | ℱ (t : ℤ)] :=
        condExp_of_stronglyMeasurable (hℱ_le _) stronglyMeasurable_condExp integrable_condExp
      simp only [Δ, ht, ↓reduceIte, ℱ']
      refine (condExp_sub (hD_int t ht) integrable_condExp _).trans ?_
      rw [hce]
      exact ae_of_all _ fun ω ↦ by simp
    · have h0 : Δ t = 0 := funext fun ω ↦ by simp [Δ, ht]
      rw [h0, condExp_zero]
  have haz := azuma_hoeffding_abs_ge_le_of_const_bound hΔ_adap (by positivity : 0 ≤ 2 * M)
    hΔ_bdd hΔ_mart n hε
  refine le_of_eq_of_le ?_ haz
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  suffices hsum : ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), (D t ω - (P[D t | ℱ (t - 1)]) ω) =
      ∑ t ∈ Finset.range n, Δ t ω by rw [hsum]
  rw [sum_Icc_int_eq_sum_Icc_nat, sum_Icc_one_eq_sum_range_succ]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt : t < n := Finset.mem_range.mp ht
  simp [Δ, hlt, Nat.cast_add]

/-- `ℕ`-indexed **Azuma–Hoeffding inequality** on `Finset.Icc 1 n` for centered differences
`D t - P[D t | ℱ (t - 1)]`, bridging `TauCeti.Probability` Azuma–Hoeffding. -/
theorem azuma_hoeffding_abs_sum_Icc_one_sub_condExp_ge_le [IsProbabilityMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {D : ℕ → Ω → ℝ} {M : ℝ} (n : ℕ) (hM : 0 ≤ M)
    (hD_meas : ∀ t ∈ Finset.Icc 1 n, StronglyMeasurable[ℱ t] (D t))
    (hD_bound : ∀ t ∈ Finset.Icc 1 n, ∀ᵐ ω ∂P, |D t ω| ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ t ∈ Finset.Icc 1 n, (D t ω - (P[D t | ℱ (t - 1)]) ω)|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (n : ℝ) * (2 * M) ^ 2)) := by
  let ℱz : ℤ → MeasurableSpace Ω := fun t ↦ ℱ t.toNat
  let Dz : ℤ → Ω → ℝ := fun t ↦ D t.toNat
  have hℱz_mono : Monotone ℱz := fun i j hij ↦ hℱ_mono (Int.toNat_le_toNat hij)
  have hℱz_le : ∀ t, ℱz t ≤ m₀ := fun t ↦ hℱ_le t.toNat
  have hDz_meas : ∀ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), StronglyMeasurable[ℱz t] (Dz t) := by
    intro t ht
    have htn : t.toNat ∈ Finset.Icc 1 n := by
      have := Finset.mem_Icc.mp ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact hD_meas _ htn
  have hDz_bound : ∀ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), ∀ᵐ ω ∂P, |Dz t ω| ≤ M := by
    intro t ht
    have htn : t.toNat ∈ Finset.Icc 1 n := by
      have := Finset.mem_Icc.mp ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact hD_bound _ htn
  have h := azuma_hoeffding_abs_sum_Icc_int_sub_condExp_ge_le hℱz_mono hℱz_le n hM
    hDz_meas hDz_bound hε
  refine le_of_eq_of_le ?_ h
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  suffices hsum : ∑ t ∈ Finset.Icc 1 n, (D t ω - (P[D t | ℱ (t - 1)]) ω) =
      ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), (Dz t ω - (P[Dz t | ℱz (t - 1)]) ω) by rw [hsum]
  rw [sum_Icc_int_eq_sum_Icc_nat]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hprev : ((t : ℤ) - 1).toNat = t - 1 := by omega
  simp [Dz, ℱz, hprev]

/-- Finite-grid union bound: `P.real {ω | ∃ j ∈ S, ε ≤ |Y j ω|} ≤ S.card * a` whenever each
pointwise tail has real measure at most `a`. -/
theorem measureReal_sup_abs_ge_le_card_mul {ι : Type*}
    (S : Finset ι) (Y : ι → Ω → ℝ) {ε a : ℝ}
    (ha : ∀ j ∈ S, P.real {ω | ε ≤ |Y j ω|} ≤ a) :
    P.real {ω | ∃ j ∈ S, ε ≤ |Y j ω|} ≤ (S.card : ℝ) * a := by
  have hset : {ω | ∃ j ∈ S, ε ≤ |Y j ω|} = ⋃ j ∈ S, {ω | ε ≤ |Y j ω|} := by
    ext ω; simp
  rw [hset]
  calc
    P.real (⋃ j ∈ S, {ω | ε ≤ |Y j ω|})
      ≤ ∑ j ∈ S, P.real {ω | ε ≤ |Y j ω|} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ S, a := Finset.sum_le_sum ha
    _ = (S.card : ℝ) * a := by simp

/-- Finite-grid Borel–Cantelli almost-sure convergence for `Finset.sup'` maxima. -/
theorem ae_tendsto_sup'_abs_zero_of_summable_card_mul [IsFiniteMeasure P] {ι : Type*}
    (S : ℕ → Finset ι) (hs_ne : ∀ n, (S n).Nonempty) (Y : ℕ → ι → Ω → ℝ) (a : ℝ → ℕ → ℝ)
    (h_tail : ∀ ε > 0, ∀ n, ∀ j ∈ S n, P.real {ω | ε ≤ |Y n j ω|} ≤ a ε n)
    (h_sum : ∀ ε > 0, Summable (fun n ↦ ((S n).card : ℝ) * a ε n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (S n).sup' (hs_ne n) (fun j ↦ |Y n j ω|)) atTop (𝓝 0) := by
  let εk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hεk : ∀ k, 0 < εk k := fun k ↦ by positivity
  have h_ae : ∀ k : ℕ, ∀ᵐ ω ∂P,
      ∀ᶠ n in atTop, (S n).sup' (hs_ne n) (fun j ↦ |Y n j ω|) < εk k := by
    intro k
    let E : ℕ → Set Ω := fun n ↦ {ω | εk k ≤ (S n).sup' (hs_ne n) (fun j ↦ |Y n j ω|)}
    have hE_le : ∀ n, P.real (E n) ≤ ((S n).card : ℝ) * a (εk k) n := fun n ↦ by
      have hEq : E n = {ω | ∃ j ∈ S n, εk k ≤ |Y n j ω|} := by
        ext ω; simp [E, Finset.le_sup'_iff]
      rw [hEq]
      exact measureReal_sup_abs_ge_le_card_mul (S n) (Y n) (h_tail (εk k) (hεk k) n)
    have h_summ : Summable (fun n ↦ P.real (E n)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hE_le (h_sum (εk k) (hεk k))
    have h_ne_top : ∑' n, P (E n) ≠ ⊤ := by
      have h_eq : ∀ n, ENNReal.ofReal (P.real (E n)) = P (E n) := fun n ↦
        ENNReal.ofReal_toReal (measure_ne_top P (E n))
      simp_rw [← h_eq]
      exact h_summ.tsum_ofReal_ne_top
    filter_upwards [ae_eventually_notMem h_ne_top] with ω hω
    exact hω.mono fun n hn ↦ lt_of_not_ge hn
  filter_upwards [ae_all_iff.mpr h_ae] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hk' : εk k < δ := by simpa [εk, one_div] using hk
  refine eventually_atTop.mp ((hω k).mono fun n hn ↦ ?_)
  have hnn : 0 ≤ (S n).sup' (hs_ne n) (fun j ↦ |Y n j ω|) :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun j ↦ |Y n j ω|) (hs_ne n).choose_spec)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hn.trans hk'

/-- Combined **Azuma–Hoeffding + finite-grid Borel–Cantelli** theorem: uniform almost-sure
convergence to zero of grid maxima of martingale-difference partial sums. -/
theorem ae_tendsto_max_abs_sum_of_azuma [IsProbabilityMeasure P] {ι : Type*}
    (S : ℕ → Finset ι) (hs_ne : ∀ n, (S n).Nonempty)
    {𝒢 : ℕ → ι → Filtration ℕ m₀} {D : ℕ → ι → ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (h_adapted : ∀ n, ∀ j ∈ S n, ∀ t : ℕ, StronglyMeasurable[(𝒢 n j) (t + 1)] (D n j t))
    (hc_nonneg : ∀ n, 0 ≤ c n)
    (h_bound : ∀ n, ∀ j ∈ S n, ∀ t : ℕ, ∀ᵐ ω ∂P, |D n j t ω| ≤ c n)
    (h_mart : ∀ n, ∀ j ∈ S n, ∀ t : ℕ, P[D n j t | (𝒢 n j) t] =ᵐ[P] 0)
    (h_sum : ∀ ε > 0, Summable (fun n ↦ ((S n).card : ℝ) *
      Real.exp (-ε ^ 2 / (2 * (n : ℝ) * (c n) ^ 2)))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (S n).sup' (hs_ne n)
      (fun j ↦ |∑ t ∈ Finset.range n, D n j t ω|)) atTop (𝓝 0) :=
  ae_tendsto_sup'_abs_zero_of_summable_card_mul S hs_ne
    (fun n j ω ↦ ∑ t ∈ Finset.range n, D n j t ω)
    (fun ε n ↦ 2 * Real.exp (-ε ^ 2 / (2 * (n : ℝ) * (c n) ^ 2)))
    (fun ε hε n j hj ↦ azuma_hoeffding_abs_ge_le_of_const_bound (h_adapted n j hj)
      (hc_nonneg n) (h_bound n j hj) (h_mart n j hj) n hε.le)
    (fun ε hε ↦ (h_sum ε hε).mul_left 2 |>.congr fun n ↦ by ring)

end AzumaAndGridBorelCantelli

/-! ### Chow–Teicher truncated $L^2$ inequality and $2p$-th moment Lyapunov bound -/

section ChowTeicherAndLyapunov

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}

/-- Conditional centering preserves `MemLp` for every exponent `1 ≤ p`. -/
theorem memLp_sub_condExp {V : Ω → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hV : MemLp V p P) :
    MemLp (fun ω ↦ V ω - (P[V | m]) ω) p P :=
  hV.sub (hV.condExp hp)

/-- $L^2$ orthogonality of conditional centering: `∫ (V - P[V | m]) * P[V | m] ∂P = 0`. -/
theorem integral_sub_condExp_mul_condExp_eq_zero [IsFiniteMeasure P]
    (hm : m ≤ m₀) {V : Ω → ℝ} (hV : MemLp V 2 P) :
    ∫ ω, (V ω - (P[V | m]) ω) * (P[V | m]) ω ∂P = 0 := by
  have hcond : MemLp (P[V | m]) 2 P := hV.condExp (by norm_num)
  have hprod : Integrable (fun ω ↦ V ω * (P[V | m]) ω) P := hV.integrable_mul hcond
  have hsq : Integrable (fun ω ↦ (P[V | m]) ω * (P[V | m]) ω) P := hcond.integrable_mul hcond
  have hpull : P[fun ω ↦ V ω * (P[V | m]) ω | m] =ᵐ[P]
      fun ω ↦ (P[V | m]) ω * (P[V | m]) ω :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hprod
      (hV.integrable one_le_two)
  have heq : ∫ ω, V ω * (P[V | m]) ω ∂P = ∫ ω, (P[V | m]) ω * (P[V | m]) ω ∂P := by
    rw [← integral_condExp hm]
    exact integral_congr_ae hpull
  simp_rw [sub_mul]
  rw [integral_sub hprod hsq, heq, sub_self]

/-- **Chow–Teicher Corollary 9.5.2** (truncated $L^2$ inequality for conditional centering):
`∫_{ε < |V - P[V | m]|} (V - P[V | m])^2 ∂P ≤ 4 * ∫_{ε / 4 < |V|} V^2 ∂P`. -/
theorem setIntegral_sub_condExp_sq_gt_le [IsFiniteMeasure P]
    (hm : m ≤ m₀) {V : Ω → ℝ} (hV : MemLp V 2 P)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ ω in {ω | ε < |V ω - (P[V | m]) ω|}, (V ω - (P[V | m]) ω) ^ 2 ∂P ≤
      4 * ∫ ω in {ω | ε / 4 < |V ω|}, V ω ^ 2 ∂P := by
  let s : Set Ω := {ω | ε / 4 < |V ω|}
  let E : Set Ω := {ω | ε < |V ω - (P[V | m]) ω|}
  have hs_null : NullMeasurableSet s P :=
    (continuous_abs.measurable.comp_aemeasurable
      hV.aestronglyMeasurable.aemeasurable).nullMeasurable measurableSet_Ioi
  let V₁ : Ω → ℝ := sᶜ.indicator V
  let V₂ : Ω → ℝ := s.indicator V
  have hV₁ : MemLp V₁ 2 P := hV.indicator hs_null.compl
  have hV₂ : MemLp V₂ 2 P := hV.indicator hs_null
  have hsum : V = V₁ + V₂ := by
    ext ω; by_cases hω : ω ∈ s <;> simp [V₁, V₂, hω]
  have hce_add : P[V | m] =ᵐ[P] P[V₁ | m] + P[V₂ | m] := by
    rw [hsum]; exact condExp_add (hV₁.integrable one_le_two) (hV₂.integrable one_le_two) m
  have hV₁_bdd : ∀ ω, |V₁ ω| ≤ ε / 4 := fun ω ↦ by
    by_cases hω : ω ∈ s
    · simp [V₁, hω, (by positivity : 0 ≤ ε / 4)]
    · simpa [V₁, s, hω] using le_of_not_gt hω
  have hce_V₁ := ae_abs_condExp_le_const hm (hV₁.integrable one_le_two) (ae_of_all _ hV₁_bdd)
  have h_ae_eq : ∀ᵐ ω ∂P.restrict E,
      ε < |V ω - (P[V | m]) ω| := by
    have hdiff : AEStronglyMeasurable (fun ω ↦ V ω - (P[V | m]) ω) P :=
      hV.aestronglyMeasurable.sub (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
    have hE_null : NullMeasurableSet E P :=
      (continuous_abs.measurable.comp_aemeasurable hdiff.aemeasurable).nullMeasurable
        measurableSet_Ioi
    exact ae_restrict_mem₀ hE_null
  have hpt : ∀ᵐ ω ∂P.restrict E,
      (V ω - (P[V | m]) ω) ^ 2 ≤ 4 * (V₂ ω - (P[V₂ | m]) ω) ^ 2 := by
    filter_upwards [ae_restrict_of_ae hce_add, ae_restrict_of_ae hce_V₁, h_ae_eq] with
      ω hadd hce1 hωE
    have hU₁ : |V₁ ω - (P[V₁ | m]) ω| ≤ ε / 2 :=
      (abs_sub _ _).trans (by linarith [hV₁_bdd ω])
    have hdecomp : V ω - (P[V | m]) ω = (V₁ ω - (P[V₁ | m]) ω) + (V₂ ω - (P[V₂ | m]) ω) := by
      have h1 : V ω = V₁ ω + V₂ ω := congr_fun hsum ω
      have h2 : (P[V | m]) ω = (P[V₁ | m]) ω + (P[V₂ | m]) ω := hadd
      linarith
    have htri : |V ω - (P[V | m]) ω| ≤ ε / 2 + |V₂ ω - (P[V₂ | m]) ω| := by
      rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add hU₁ le_rfl)
    have h2 : |V ω - (P[V | m]) ω| ≤ 2 * |V₂ ω - (P[V₂ | m]) ω| := by linarith
    have hsq : (V ω - (P[V | m]) ω) ^ 2 ≤ (2 * |V₂ ω - (P[V₂ | m]) ω|) ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (abs_nonneg _)] using h2)
    have h4 : (2 * |V₂ ω - (P[V₂ | m]) ω|) ^ 2 = 4 * (V₂ ω - (P[V₂ | m]) ω) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    exact hsq.trans_eq h4
  have hU_sq := (memLp_sub_condExp (m := m) (by norm_num) hV).integrable_sq.integrableOn (s := E)
  have hU₂_sq := ((memLp_sub_condExp (m := m) (by norm_num) hV₂).integrable_sq.const_mul 4)
  calc
    ∫ ω in E, (V ω - (P[V | m]) ω) ^ 2 ∂P
      ≤ ∫ ω in E, 4 * (V₂ ω - (P[V₂ | m]) ω) ^ 2 ∂P :=
        integral_mono_ae hU_sq hU₂_sq.integrableOn hpt
    _ ≤ ∫ ω, 4 * (V₂ ω - (P[V₂ | m]) ω) ^ 2 ∂P :=
        setIntegral_le_integral hU₂_sq (ae_of_all _ fun _ ↦ by positivity)
    _ = 4 * ∫ ω, (V₂ ω - (P[V₂ | m]) ω) ^ 2 ∂P := integral_const_mul _ _
    _ ≤ 4 * ∫ ω, V₂ ω ^ 2 ∂P := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        simpa only [Pi.zero_apply, sub_zero] using
          integral_sub_condExp_sq_le hm hV₂ (Z := 0)
            aestronglyMeasurable_const (MemLp.zero (p := 2))
    _ = 4 * ∫ ω in s, V ω ^ 2 ∂P := by
        rw [← integral_indicator₀ hs_null]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        by_cases hω : ω ∈ s <;> simp [V₂, hω]

/-- $(2p)$-th moment Lyapunov tail-square bound on an arbitrary measure space:
for `1 ≤ p`, `δ > 0`, and `|V|^(2*p)` integrable,
`∫_{δ < |V|} V^2 ∂P ≤ δ^(-(2*p - 2)) * ∫ |V|^(2*p) ∂P`. -/
theorem setIntegral_sq_gt_le_rpow_mul {V : Ω → ℝ} {p δ : ℝ}
    (hp : 1 ≤ p) (hδ : 0 < δ) (hVp : Integrable (fun ω ↦ |V ω| ^ (2 * p)) P) :
    ∫ ω in {ω | δ < |V ω|}, V ω ^ 2 ∂P ≤
      δ ^ (-(2 * p - 2)) * ∫ ω, |V ω| ^ (2 * p) ∂P := by
  let s : Set Ω := {ω | δ < |V ω|}
  have hV_sq_eq : ∀ ω, V ω ^ 2 = (|V ω| ^ (2 * p)) ^ (1 / p) := fun ω ↦ by
    rw [← Real.rpow_mul (abs_nonneg _), mul_assoc, mul_one_div_cancel (by linarith), mul_one,
      Real.rpow_two, sq_abs]
  have hV_sq_ae : AEStronglyMeasurable (fun ω ↦ V ω ^ 2) P := by
    simp_rw [hV_sq_eq]
    exact (hVp.aemeasurable.pow_const (1 / p)).aestronglyMeasurable
  have hs_null : NullMeasurableSet s P := by
    have h_abs_ae : AEMeasurable (fun ω ↦ |V ω|) P := by
      have h1 : (fun ω ↦ |V ω|) = fun ω ↦ (|V ω| ^ (2 * p)) ^ (1 / (2 * p)) := by
        ext ω
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (by linarith), Real.rpow_one]
      rw [h1]; exact hVp.aemeasurable.pow_const _
    exact h_abs_ae.nullMeasurable measurableSet_Ioi
  have hpt : ∀ ω ∈ s, V ω ^ 2 ≤ δ ^ (-(2 * p - 2)) * |V ω| ^ (2 * p) := fun ω hω ↦ by
    have hV_pos : 0 < |V ω| := hδ.trans hω
    have hdiv : 1 ≤ (|V ω| / δ) ^ (2 * p - 2) :=
      Real.one_le_rpow ((one_le_div hδ).mpr hω.le) (by linarith)
    have hrpow : 1 ≤ |V ω| ^ (2 * p - 2) * δ ^ (-(2 * p - 2)) := by
      rw [Real.div_rpow hV_pos.le hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le] at hdiv
      exact hdiv
    calc
      V ω ^ 2 = |V ω| ^ (2 : ℝ) * 1 := by simp [sq_abs]
      _ ≤ |V ω| ^ (2 : ℝ) * (|V ω| ^ (2 * p - 2) * δ ^ (-(2 * p - 2))) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = δ ^ (-(2 * p - 2)) * |V ω| ^ (2 * p) := by
          rw [mul_comm (|V ω| ^ (2 * p - 2)), ← mul_assoc, mul_comm (|V ω| ^ (2 : ℝ)), mul_assoc,
            ← Real.rpow_add hV_pos]
          ring_nf
  have h_rhs : Integrable (fun ω ↦ δ ^ (-(2 * p - 2)) * |V ω| ^ (2 * p)) P :=
    hVp.const_mul _
  have h_lhs : IntegrableOn (fun ω ↦ V ω ^ 2) s P := by
    refine h_rhs.integrableOn.mono' hV_sq_ae.restrict ?_
    refine (ae_restrict_mem₀ hs_null).mono fun ω hω ↦ ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (V ω))] using hpt ω hω
  calc
    ∫ ω in s, V ω ^ 2 ∂P
      ≤ ∫ ω in s, δ ^ (-(2 * p - 2)) * |V ω| ^ (2 * p) ∂P :=
        integral_mono_ae h_lhs h_rhs.integrableOn ((ae_restrict_mem₀ hs_null).mono hpt)
    _ ≤ ∫ ω, δ ^ (-(2 * p - 2)) * |V ω| ^ (2 * p) ∂P :=
        setIntegral_le_integral h_rhs (ae_of_all _ fun _ ↦ by positivity)
    _ = δ ^ (-(2 * p - 2)) * ∫ ω, |V ω| ^ (2 * p) ∂P := integral_const_mul _ _

/-- Combined **Chow–Teicher + Lyapunov $(2p)$-th moment** bound on a finite measure space:
for `1 ≤ p`, `ε > 0`, `AEStronglyMeasurable V P`, and `|V|^(2*p)` integrable,
`∫_{ε < |V - P[V | m]|} (V - P[V | m])^2 ∂P ≤ 4 * (ε / 4)^(-(2*p - 2)) * ∫ |V|^(2*p) ∂P`. -/
theorem setIntegral_sub_condExp_sq_gt_le_rpow_mul [IsFiniteMeasure P]
    (hm : m ≤ m₀) {V : Ω → ℝ} {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hV_meas : AEStronglyMeasurable V P)
    (hVp : Integrable (fun ω ↦ |V ω| ^ (2 * p)) P) :
    ∫ ω in {ω | ε < |V ω - (P[V | m]) ω|}, (V ω - (P[V | m]) ω) ^ 2 ∂P ≤
      4 * (ε / 4) ^ (-(2 * p - 2)) * ∫ ω, |V ω| ^ (2 * p) ∂P := by
  have h2p_pos : 0 < 2 * p := by linarith
  have hq : MemLp V (ENNReal.ofReal (2 * p)) P := by
    rw [← integrable_norm_rpow_iff hV_meas (ENNReal.ofReal_pos.mpr h2p_pos).ne'
      ENNReal.ofReal_ne_top]
    simpa only [ENNReal.toReal_ofReal h2p_pos.le, Real.norm_eq_abs] using hVp
  have hle : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * p) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hV2 : MemLp V 2 P := hq.mono_exponent hle
  calc
    ∫ ω in {ω | ε < |V ω - (P[V | m]) ω|}, (V ω - (P[V | m]) ω) ^ 2 ∂P
      ≤ 4 * ∫ ω in {ω | ε / 4 < |V ω|}, V ω ^ 2 ∂P :=
        setIntegral_sub_condExp_sq_gt_le hm hV2 hε
    _ ≤ 4 * ((ε / 4) ^ (-(2 * p - 2)) * ∫ ω, |V ω| ^ (2 * p) ∂P) := by
        gcongr; exact setIntegral_sq_gt_le_rpow_mul hp (by positivity) hVp
    _ = 4 * (ε / 4) ^ (-(2 * p - 2)) * ∫ ω, |V ω| ^ (2 * p) ∂P := by ring

end ChowTeicherAndLyapunov

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private lemma condExp_bot_bool (f : Bool → ℝ) :
    fairBoolMeasure[f | ⊥] =ᵐ[fairBoolMeasure] fun _ ↦ ∫ b, f b ∂fairBoolMeasure := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le (integrable_bernoulliMeasure _ _ _ _)
    (fun s _ _ ↦ (integrableOn_const (hs := by finiteness))) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
  · simp
  · simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul]
    rfl

/-- Non-vacuity witness for Kronecker–Van Ryzin convergence on `Bool`: exhibits a non-constant
nonnegative integrable process with positive conditional expectations `P[ξ t | ⊥] = 1` and
summable weighted means `b t = (t + 1)^2` whose `Icc 1 n` averages converge a.s. to `0`. -/
theorem exists_nontrivial_vanRyzin_kronecker :
    ∃ (P : Measure Bool) (𝒢 : ℕ → MeasurableSpace Bool) (ξ : ℕ → Bool → ℝ) (b : ℕ → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, 𝒢 t ≤ (inferInstance : MeasurableSpace Bool)) ∧
      (∀ t, Integrable (ξ t) P) ∧ (∀ t, 0 ≤ᵐ[P] ξ t) ∧
      0 < b 1 ∧ MonotoneOn b (Set.Ici 1) ∧ Tendsto b atTop atTop ∧
      (∀ t, P[ξ t | 𝒢 t] =ᵐ[P] fun _ ↦ 1) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (b n)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
        (ξ t ω + (P[ξ t | 𝒢 t]) ω)) atTop (𝓝 0) := by
  let P := fairBoolMeasure
  let 𝒢 : ℕ → MeasurableSpace Bool := fun _ ↦ ⊥
  let ξ : ℕ → Bool → ℝ := fun _ b ↦ if b then 2 else 0
  let b : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1) ^ 2
  have hP : IsProbabilityMeasure P := by dsimp [P, fairBoolMeasure]; infer_instance
  have h_int : ∀ t, Integrable (ξ t) P := fun _ ↦ integrable_bernoulliMeasure _ _ _ _
  have h_nn : ∀ t, 0 ≤ᵐ[P] ξ t := fun _ ↦ ae_of_all _ fun c ↦ by cases c <;> norm_num [ξ]
  have hb1 : 0 < b 1 := by norm_num [b]
  have hb_mono : MonotoneOn b (Set.Ici 1) := fun i _ j _ hij ↦
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1) 2
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_ce : ∀ t, P[ξ t | 𝒢 t] =ᵐ[P] fun _ ↦ 1 := fun t ↦ by
    refine (condExp_bot_bool (ξ t)).trans (ae_of_all _ fun _ ↦ ?_)
    dsimp [P, fairBoolMeasure, ξ]
    rw [integral_bernoulliMeasure]; norm_num
  have h_sum : Summable (fun t ↦ (∫ ω, ξ t ω ∂P) / b t) := by
    have hint : ∀ t, ∫ ω, ξ t ω ∂P = 1 := fun t ↦ by
      dsimp [P, fairBoolMeasure, ξ]; rw [integral_bernoulliMeasure]; norm_num
    simp_rw [hint]
    exact ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).congr
      fun t ↦ by simp [b, one_div]
  exact ⟨P, 𝒢, ξ, b, hP, fun _ ↦ bot_le, h_int, h_nn, hb1, hb_mono, hb_top, h_ce,
    ae_tendsto_inv_mul_sum_Icc_one_add_condExp_of_summable (fun _ ↦ bot_le) h_int h_nn
      hb1 hb_mono hb_top h_sum⟩

/-- Non-vacuity witness for Azuma–Hoeffding on `Bool`: exhibits a bounded conditionally centered
martingale difference attaining strictly positive tail probability `1 / 2 ≤ exp (-1 / 2)`. -/
theorem exists_nontrivial_azuma_martingale_diff :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (D : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable[ℱ (t + 1)] (D t)) ∧
      (∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ 1) ∧ (∀ t, P[D t | ℱ t] =ᵐ[P] 0) ∧
      0 < P.real {ω | 1 ≤ ∑ t ∈ Finset.range 1, D t ω} ∧
      P.real {ω | 1 ≤ ∑ t ∈ Finset.range 1, D t ω} ≤ Real.exp (-1 ^ 2 / (2 * 1 ^ 2)) := by
  let P := fairBoolMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else (inferInstance : MeasurableSpace Bool)
      mono' := fun i j hij ↦ by
        by_cases hi : i = 0
        · simp [hi]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      le' := fun n ↦ by by_cases hn : n = 0 <;> simp [hn] }
  let D : ℕ → Bool → ℝ := fun t b ↦ if t = 0 then (if b then 1 else -1) else 0
  have hP : IsProbabilityMeasure P := by dsimp [P, fairBoolMeasure]; infer_instance
  have h_adap : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t) := fun t ↦ by
    have hF : ℱ (t + 1) = (inferInstance : MeasurableSpace Bool) := by simp [ℱ]
    rw [hF]
    exact (measurable_of_countable (D t)).stronglyMeasurable
  have h_bdd : ∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ 1 := fun t ↦ ae_of_all _ fun b ↦ by
    by_cases ht : t = 0 <;> cases b <;> simp [D, ht]
  have h_mart : ∀ t, P[D t | ℱ t] =ᵐ[P] 0 := fun t ↦ by
    cases t with
    | zero =>
      refine (condExp_bot_bool (D 0)).trans (ae_of_all _ fun _ ↦ ?_)
      dsimp [P, fairBoolMeasure, D]; rw [integral_bernoulliMeasure]; norm_num
    | succ k =>
      have hk : D (k + 1) = 0 := by ext b; simp [D]
      rw [hk, condExp_zero]
  have h_meas : P.real {ω | 1 ≤ ∑ t ∈ Finset.range 1, D t ω} = 1 / 2 := by
    have hset : {ω | 1 ≤ ∑ t ∈ Finset.range 1, D t ω} = ({true} : Set Bool) := by
      ext (_ | _) <;> simp [D]
    rw [hset]
    dsimp [P, fairBoolMeasure]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (Set.mem_singleton true) (by simp)]
  have haz := azuma_hoeffding_ge_le h_adap (fun _ ↦ zero_le_one) h_bdd h_mart 1 zero_le_one
  refine ⟨P, ℱ, D, hP, h_adap, h_bdd, h_mart, by linarith, ?_⟩
  simpa using haz

/-- Sharpness and non-vacuity witness for $L^2$ contraction and Chow–Teicher Cor. 9.5.2 on
`Bool`: `V = ±1` gives exact equality `∫ (V - P[V | ⊥])^2 ∂P = 1 = ∫ V^2 ∂P` and strictly
positive truncated set integral `1 ≤ 4`. -/
theorem exists_sharp_integral_sub_condExp_sq_and_chowTeicher :
    ∃ (P : Measure Bool) (m : MeasurableSpace Bool) (V : Bool → ℝ),
      IsProbabilityMeasure P ∧ m ≤ (inferInstance : MeasurableSpace Bool) ∧ MemLp V 2 P ∧
      ∫ ω, (V ω - (P[V | m]) ω) ^ 2 ∂P = ∫ ω, V ω ^ 2 ∂P ∧
      0 < ∫ ω in {ω | (1 / 2 : ℝ) < |V ω - (P[V | m]) ω|}, (V ω - (P[V | m]) ω) ^ 2 ∂P ∧
      ∫ ω in {ω | (1 / 2 : ℝ) < |V ω - (P[V | m]) ω|}, (V ω - (P[V | m]) ω) ^ 2 ∂P ≤
        4 * ∫ ω in {ω | (1 / 8 : ℝ) < |V ω|}, V ω ^ 2 ∂P := by
  let P := fairBoolMeasure
  let V : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hP : IsProbabilityMeasure P := by dsimp [P, fairBoolMeasure]; infer_instance
  have hV : MemLp V 2 P := (memLp_top_of_bound
    (measurable_of_countable V).stronglyMeasurable.aestronglyMeasurable 1
    (ae_of_all _ fun b ↦ by cases b <;> simp [V])).mono_exponent le_top
  have hce : P[V | ⊥] =ᵐ[P] 0 := by
    refine (condExp_bot_bool V).trans (ae_of_all _ fun _ ↦ ?_)
    dsimp [P, fairBoolMeasure, V]; rw [integral_bernoulliMeasure]; norm_num
  have hsq : ∫ ω, (V ω - (P[V | ⊥]) ω) ^ 2 ∂P = ∫ ω, V ω ^ 2 ∂P := by
    refine integral_congr_ae (hce.mono fun ω hω ↦ by simp [hω])
  have hpos : 0 < ∫ ω in {ω | (1 / 2 : ℝ) < |V ω - (P[V | ⊥]) ω|},
      (V ω - (P[V | ⊥]) ω) ^ 2 ∂P := by
    have hset : P.restrict {ω | (1 / 2 : ℝ) < |V ω - (P[V | ⊥]) ω|} = P := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      filter_upwards [hce] with ω hω
      cases ω <;> simp [V, hω] <;> norm_num
    rw [hset, hsq]
    have h1 : (fun ω ↦ V ω ^ 2) = fun _ ↦ (1 : ℝ) := by ext b; cases b <;> simp [V]
    rw [h1, integral_const, probReal_univ]
    norm_num
  have hct := setIntegral_sub_condExp_sq_gt_le (m := ⊥) bot_le hV (by norm_num : (0 : ℝ) < 1 / 2)
  have h8 : (1 / 2 : ℝ) / 4 = 1 / 8 := by norm_num
  rw [h8] at hct
  exact ⟨P, ⊥, V, hP, bot_le, hV, hsq, hpos, hct⟩

end Witnesses

end ProbabilityTheory
