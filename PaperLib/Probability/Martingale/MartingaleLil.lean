module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Martingale.MaximalAzuma
import PaperLib.Probability.Martingale.Transform.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Bounded-Difference Martingale Upper LIL and Backward Fluctuation Inequalities

This module establishes the upper law of the iterated logarithm (LIL) for discrete-time
bounded-difference martingales, Hu–Zhang–He backward running-maximum fluctuation inequalities,
and nontrivial dependent and unbounded-difference witnesses under standard Lean axioms:

1. **Bounded-difference martingale upper LIL**:
   - `MeasureTheory.Martingale.ae_eventually_abs_sub_zero_le_of_predictable_Icc`: for any
     discrete-time real martingale `Z` with predictable increment enclosures
     `Z (k + 1) - Z k ∈ [a k, b k]` a.s. satisfying `b k - a k ≤ 2 * c k` a.s. and
     `∑ k < n, c k ^ 2 ≤ σ ^ 2 * n` (`0 ≤ σ`), every `ε > 0` yields
     `|Z n ω - Z 0 ω| ≤ (1 + ε) * √2 * σ * √(n * log (log n))` eventually almost surely.
   - `MeasureTheory.Martingale.ae_eventually_abs_sub_zero_le_of_abs_le` and
     `MeasureTheory.Martingale.exists_ae_eventually_abs_sub_zero_le_of_abs_le`: uniform
     bounded-difference specializations `|Z (k + 1) - Z k| ≤ b` a.s., together with the strong
     law corollary `MeasureTheory.Martingale.ae_tendsto_sub_zero_div_atTop_of_abs_le`.
   - `MeasureTheory.Martingale.ae_eventually_norm_sub_zero_le_of_norm_le` and
     `MeasureTheory.Martingale.exists_ae_eventually_norm_sub_zero_le_of_norm_le`:
     `EuclideanSpace ℝ ι` (`[Fintype ι]`) vector martingale upper LIL via coordinate projections.
2. **Hu–Zhang–He backward running-maximum fluctuation inequalities**:
   - `MeasureTheory.Martingale.measureReal_exists_le_abs_sub_ge_le_of_bounded_diff`: for
     `L ≤ n` and `r > 0`,
     `P.real {ω | ∃ m ≤ L, r ≤ |Z n ω - Z (n - m) ω|} ≤ 2 * exp (-(r / 2)^2 / (2 * L * b^2))`.
   - `MeasureTheory.Martingale.measureReal_exists_ge_abs_sub_div_ge_le_of_bounded_diff` and
     `MeasureTheory.Martingale.tendsto_iSup_measureReal_exists_ge_abs_sub_div_ge_atTop`:
     dyadic-peeling exponential decay of `P.real {∃ m ∈ [L, n], ε ≤ |Z n - Z (n - m)| / m}`
     uniformly in `n` as `L → ∞`.
3. **Non-vacuity and sharpness witnesses**:
   - `MeasureTheory.exists_nontrivial_martingale_lil_witness`: a nontrivial dependent asymmetric
     biased-coin bounded-difference martingale satisfying the predictable-interval upper LIL.
   - `MeasureTheory.exists_martingale_unbounded_diff_violating_lil`: a genuine martingale with
     linearly growing deterministic increment scale violating every `O(√(n * log (log n)))` bound.

## Main declarations

* `MeasureTheory.Martingale.ae_eventually_abs_sub_zero_le_of_predictable_Icc`,
  `MeasureTheory.Martingale.ae_eventually_abs_sub_zero_le_of_abs_le`,
  `MeasureTheory.Martingale.exists_ae_eventually_abs_sub_zero_le_of_abs_le`,
  `MeasureTheory.Martingale.ae_tendsto_sub_zero_div_atTop_of_abs_le`
* `MeasureTheory.Martingale.ae_eventually_norm_sub_zero_le_of_norm_le`,
  `MeasureTheory.Martingale.exists_ae_eventually_norm_sub_zero_le_of_norm_le`
* `MeasureTheory.Martingale.measureReal_exists_le_abs_sub_ge_le_of_bounded_diff`,
  `MeasureTheory.Martingale.measureReal_exists_ge_abs_sub_div_ge_le_of_bounded_diff`,
  `MeasureTheory.Martingale.tendsto_iSup_measureReal_exists_ge_abs_sub_div_ge_atTop`
* `MeasureTheory.exists_nontrivial_martingale_lil_witness`,
  `MeasureTheory.exists_martingale_unbounded_diff_violating_lil`
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-! ### 1. Bounded-difference martingale upper LIL -/

section BoundedDiffMartingaleLil

private lemma three_gt_exp_one : Real.exp 1 < (3 : ℝ) :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (three_gt_exp_one.trans_le hx)

private lemma log_log_mono_of_three_le {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.log x) ≤ Real.log (Real.log y) :=
  Real.log_le_log (by linarith [one_lt_log_of_three_le hx]) (Real.log_le_log (by linarith) hxy)

private lemma martingale_condExp_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) (k : ℕ) :
    P[fun ω ↦ Z (k + 1) ω - Z k ω | ℱ k] =ᵐ[P] 0 := by
  have hsub := condExp_sub (hZ.integrable (k + 1)) (hZ.integrable k) (ℱ k)
  have hZk : P[Z k | ℱ k] = Z k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hZ.stronglyMeasurable k) (hZ.integrable k)
  filter_upwards [hsub, hZ.condExp_ae_eq (Nat.le_succ k)] with ω hs hmg
  change P[Z (k + 1) - Z k | ℱ k] ω = 0
  rw [hs, Pi.sub_apply, hmg, hZk, sub_self]

private lemma ae_zero_sub_of_predictable_Icc_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Martingale Z ℱ P) {a b : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (ha : ∀ k, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, c k ^ 2 ≤ 0) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, Z n ω - Z 0 ω = 0 := by
  have hstep : ∀ k : ℕ, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω = 0 := fun k ↦ by
    have hck_sq : c k ^ 2 ≤ ∑ j ∈ Finset.range (k + 1), c j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hck0 : c k = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (hck_sq.trans (hsum (k + 1))) (sq_nonneg _))
    have habs := (ProbabilityTheory.ae_abs_le_of_mem_Icc_condExp_eq_zero (ℱ.le k) (ha k) (hb k)
      ((hZ.integrable (k + 1)).sub (hZ.integrable k)) (hbound k) (hwidth k)
      (martingale_condExp_sub_eq_zero hZ k)).2.2
    filter_upwards [habs] with ω hω
    exact abs_eq_zero.mp (le_antisymm (by simpa [hck0] using hω) (abs_nonneg _))
  filter_upwards [ae_all_iff.mpr hstep] with ω hω n
  induction n with
  | zero => exact sub_self (Z 0 ω)
  | succ k ih => linarith [hω k]

private lemma sqrt_nSeq_mul_log_log_le {δ : ℝ} (hδ : 0 < δ) {k n : ℕ}
    (hk3 : 3 ≤ k) (hnprev16 : 16 ≤ Nat.ceil ((1 + δ) ^ (k - 1)))
    (hnk16 : 16 ≤ Nat.ceil ((1 + δ) ^ k))
    (h_dr : 1 ≤ δ * (1 + δ) ^ k)
    (h_ll_log2 : Real.log 2 / δ ≤ Real.log (Real.log (Nat.ceil ((1 + δ) ^ (k - 1)) : ℝ)))
    (hprev_lt : Nat.ceil ((1 + δ) ^ (k - 1)) < n) :
    Real.sqrt ((Nat.ceil ((1 + δ) ^ k) : ℝ) *
        Real.log (Real.log (Nat.ceil ((1 + δ) ^ k) : ℝ))) ≤
      (1 + δ) ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let r : ℝ := 1 + δ
  let nSeq : ℕ → ℕ := fun j ↦ Nat.ceil (r ^ j)
  have hr : 1 < r := by linarith
  have hlog_r_pos : 0 < Real.log r := Real.log_pos hr
  have hn_pos : ∀ j, 1 ≤ nSeq j := fun j ↦ Nat.ceil_pos.mpr (pow_pos (by linarith) j)
  have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
  have hll_k_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
    lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hnk16)
  have hll_prev_pos : 0 < Real.log (Real.log (nSeq (k - 1) : ℝ)) :=
    lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hnprev16)
  have hnk_le_rk1 : (nSeq k : ℝ) ≤ r ^ (k + 1) := by
    have hnk_lt : (nSeq k : ℝ) < r ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiff : r ^ (k + 1) = r ^ k + δ * r ^ k := by rw [pow_succ]; dsimp only [r]; ring
    linarith
  have hnk_le_r2 : (nSeq k : ℝ) ≤ r ^ 2 * (nSeq (k - 1) : ℝ) := by
    have hprev_ge : r ^ (k - 1) ≤ (nSeq (k - 1) : ℝ) := Nat.le_ceil _
    calc
      (nSeq k : ℝ) ≤ r ^ (k + 1) := hnk_le_rk1
      _ = r ^ 2 * r ^ (k - 1) := by
        rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
      _ ≤ r ^ 2 * (nSeq (k - 1) : ℝ) := mul_le_mul_of_nonneg_left hprev_ge (by positivity)
  have h_log_le : Real.log (nSeq k : ℝ) ≤ 2 * Real.log (nSeq (k - 1) : ℝ) := by
    have hk_nat : (k + 1 : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hk_cast]
      have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    calc
      Real.log (nSeq k : ℝ) ≤ Real.log (r ^ (k + 1)) := Real.log_le_log hnk_pos hnk_le_rk1
      _ = (k + 1 : ℝ) * Real.log r := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * ((k - 1 : ℕ) : ℝ) * Real.log r :=
        mul_le_mul_of_nonneg_right hk_nat hlog_r_pos.le
      _ = 2 * Real.log (r ^ (k - 1)) := by rw [Real.log_pow]; ring
      _ ≤ 2 * Real.log (nSeq (k - 1) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.le_ceil _))
          (by norm_num)
  have hnprev3 : 3 ≤ nSeq (k - 1) := by
    have h1 : 16 ≤ nSeq (k - 1) := hnprev16
    omega
  have hnk3 : 3 ≤ nSeq k := by
    have h1 : 16 ≤ nSeq k := hnk16
    omega
  have h_log_prev_pos : 0 < Real.log (nSeq (k - 1) : ℝ) :=
    lt_trans zero_lt_one (one_lt_log_of_three_le (by exact_mod_cast hnprev3))
  have h_log2_le : Real.log 2 ≤ δ * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left h_ll_log2 hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at h1
  have hll_le : Real.log (Real.log (nSeq k : ℝ)) ≤
      r * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
    calc
      Real.log (Real.log (nSeq k : ℝ))
        ≤ Real.log (2 * Real.log (nSeq (k - 1) : ℝ)) :=
          Real.log_le_log (lt_trans zero_lt_one (one_lt_log_of_three_le
            (by exact_mod_cast hnk3))) h_log_le
      _ = Real.log 2 + Real.log (Real.log (nSeq (k - 1) : ℝ)) :=
          Real.log_mul (by norm_num) h_log_prev_pos.ne'
      _ ≤ (1 + δ) * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by linarith
  have hr3_le : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr.le (by norm_num)
  have h_prod_le :
      (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) ≤
        r ^ 4 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) := by
    calc
      (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))
        ≤ (r ^ 2 * (nSeq (k - 1) : ℝ)) * (r * Real.log (Real.log (nSeq (k - 1) : ℝ))) :=
          mul_le_mul hnk_le_r2 hll_le hll_k_pos.le (by positivity)
      _ = r ^ 3 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) := by ring
      _ ≤ r ^ 4 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) :=
          mul_le_mul_of_nonneg_right hr3_le (by positivity)
  have h_mono_n :
      (nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ)) ≤
        (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    have hn_ge : (nSeq (k - 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hprev_lt.le
    exact mul_le_mul hn_ge
      (log_log_mono_of_three_le (by exact_mod_cast hnprev3) hn_ge)
      hll_prev_pos.le (Nat.cast_nonneg n)
  calc
    Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))
      ≤ Real.sqrt (r ^ 4 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        Real.sqrt_le_sqrt (h_prod_le.trans (mul_le_mul_of_nonneg_left h_mono_n (by positivity)))
    _ = Real.sqrt ((r ^ 2) ^ 2 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by ring_nf
    _ = r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Upper law of the iterated logarithm for martingales with predictable interval bounds**:
if `Z` is a discrete-time real martingale on a probability space whose increments satisfy
`Z (k + 1) - Z k ∈ [a k, b k]` a.s. (`a k, b k` `ℱ k`-strongly measurable) with
`b k - a k ≤ 2 * c k` a.s. and `∑ k < n, c k ^ 2 ≤ σ ^ 2 * n` (`0 ≤ σ`), then for every
`ε > 0`, almost surely eventually
`|Z n ω - Z 0 ω| ≤ (1 + ε) * √2 * σ * √(n * log (log n))`. -/
theorem Martingale.ae_eventually_abs_sub_zero_le_of_predictable_Icc {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) {a b : ℕ → Ω → ℝ} (c : ℕ → ℝ) {σ ε : ℝ}
    (ha : ∀ k, StronglyMeasurable[ℱ k] (a k))
    (hb : ∀ k, StronglyMeasurable[ℱ k] (b k))
    (hbound : ∀ k, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω))
    (hwidth : ∀ k, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, c k ^ 2 ≤ σ ^ 2 * (n : ℝ))
    (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |Z n ω - Z 0 ω| ≤
        (1 + ε) * Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  by_cases hσ0 : σ = 0
  · subst hσ0
    have hsum0 : ∀ n, ∑ k ∈ Finset.range n, c k ^ 2 ≤ 0 := fun n ↦ by
      simpa using hsum n
    filter_upwards [ae_zero_sub_of_predictable_Icc_zero hZ ha hb hbound hwidth hsum0] with ω hω
    exact Eventually.of_forall fun n ↦ by simp [hω n]
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
  let δ : ℝ := min (ε / 10) (1 / 10)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_tenth : δ ≤ 1 / 10 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 10 := min_le_left _ _
  let r : ℝ := 1 + δ
  have hr : 1 < r := by linarith
  have hlog_r_pos : 0 < Real.log r := Real.log_pos hr
  let nSeq : ℕ → ℕ := fun k ↦ Nat.ceil (r ^ k)
  have hn_mono : Monotone nSeq := fun _ _ hkl ↦ Nat.ceil_mono (pow_le_pow_right₀ hr.le hkl)
  have hn_pos : ∀ k, 1 ≤ nSeq k := fun k ↦ Nat.ceil_pos.mpr (pow_pos (by linarith) k)
  have hn_cast_top : Tendsto (fun k ↦ (nSeq k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_ceil (r ^ k)) (tendsto_pow_atTop_atTop_of_one_lt hr)
  have hn_top : Tendsto nSeq atTop atTop := tendsto_natCast_atTop_iff.mp hn_cast_top
  let β : ℕ → ℝ := fun k ↦
    (1 + δ) * Real.sqrt 2 * σ * Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))
  let E : ℕ → Set Ω := fun k ↦ {ω : Ω | ∃ j ≤ nSeq k, β k < |Z j ω - Z 0 ω|}
  have h_pow_top : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  have h_ll_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq k : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hn_cast_top
  have h_ll_prev_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq (k - 1) : ℝ)))
      atTop atTop :=
    h_ll_top.comp (tendsto_sub_atTop_nat 1)
  have h_ev : ∀ᶠ k : ℕ in atTop,
      3 ≤ k ∧ 16 ≤ nSeq (k - 1) ∧ 16 ≤ nSeq k ∧
      1 ≤ δ * r ^ k ∧
      Real.log 2 / δ ≤ Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
    refine (eventually_ge_atTop 3).and <|
      ((hn_top.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop 16).and <|
      (hn_top.eventually_ge_atTop 16).and <|
      ((h_pow_top.const_mul_atTop hδ_pos).eventually_ge_atTop 1).and
      (h_ll_prev_top.eventually_ge_atTop (Real.log 2 / δ))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h_ev
  have h_E_le : ∀ k ≥ K₀,
      P.real (E k) ≤ 2 * (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
    intro k hk
    obtain ⟨hk3, _, hnk16, _, _⟩ := hK₀ k hk
    have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
    have hll_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
      lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hnk16)
    have hβ_nn : 0 ≤ β k := by dsimp only [β]; positivity
    have h_azuma :=
      hZ.measureReal_exists_le_abs_sub_gt_le_of_predictable_Icc_of_measurable (nSeq k)
        (a := a) (b := b) (c := fun j _ ↦ c j) (V := σ ^ 2 * (nSeq k : ℝ))
        (fun j _ ↦ ha j) (fun j _ ↦ hb j) (fun _ _ ↦ stronglyMeasurable_const)
        (fun j _ ↦ hbound j) (fun j _ ↦ hwidth j) (ae_of_all _ fun _ ↦ hsum (nSeq k)) hβ_nn
    have h_exp_arg : (1 + δ) * Real.log (Real.log (nSeq k : ℝ)) ≤
        β k ^ 2 / (2 * (σ ^ 2 * (nSeq k : ℝ))) := by
      have h_β_sq : β k ^ 2 =
          (1 + δ) ^ 2 * 2 * σ ^ 2 * (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) := by
        dsimp only [β]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (mul_nonneg hnk_pos.le hll_pos.le)]
        ring
      have h_sq_ge : (1 + δ) ≤ (1 + δ) ^ 2 := by nlinarith
      calc
        (1 + δ) * Real.log (Real.log (nSeq k : ℝ))
          ≤ (1 + δ) ^ 2 * Real.log (Real.log (nSeq k : ℝ)) :=
              mul_le_mul_of_nonneg_right h_sq_ge hll_pos.le
        _ = β k ^ 2 / (2 * (σ ^ 2 * (nSeq k : ℝ))) := by
              rw [h_β_sq]; field_simp [hnk_pos.ne', hσ_pos.ne']
    have h_neg : -β k ^ 2 / (2 * (σ ^ 2 * (nSeq k : ℝ))) ≤
        -(1 + δ) * Real.log (Real.log (nSeq k : ℝ)) := by
      rw [neg_div, neg_mul, neg_le_neg_iff]
      exact h_exp_arg
    have h_log_nk : (k : ℝ) * Real.log r ≤ Real.log (nSeq k : ℝ) := by
      calc
        (k : ℝ) * Real.log r = Real.log (r ^ k) := (Real.log_pow r k).symm
        _ ≤ Real.log (nSeq k : ℝ) :=
            Real.log_le_log (pow_pos (by linarith) k) (Nat.le_ceil _)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_exp_le :
        Real.exp (-β k ^ 2 / (2 * (σ ^ 2 * (nSeq k : ℝ)))) ≤
          (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
      calc
        Real.exp (-β k ^ 2 / (2 * (σ ^ 2 * (nSeq k : ℝ))))
          ≤ Real.exp (-(1 + δ) * Real.log (Real.log (nSeq k : ℝ))) := Real.exp_le_exp.mpr h_neg
        _ = (Real.log (nSeq k : ℝ)) ^ (-(1 + δ)) := by
            rw [Real.rpow_def_of_pos (lt_trans zero_lt_one
              (one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq k))))]
            congr 1; ring
        _ ≤ ((k : ℝ) * Real.log r) ^ (-(1 + δ)) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hlog_r_pos) h_log_nk (by linarith)
        _ = (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
            rw [Real.mul_rpow hk_pos.le hlog_r_pos.le, mul_comm]
    calc
      P.real (E k) ≤ 2 * Real.exp (-β k ^ 2 / (2 * (σ ^ 2 * (nSeq k : ℝ)))) := h_azuma
      _ ≤ 2 * ((Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ))) := by gcongr
      _ = 2 * (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by ring
  have h_sum_E : Summable (fun k ↦ P.real (E k)) := by
    have h_p : Summable (fun k : ℕ ↦
        2 * (Real.log r) ^ (-(1 + δ)) * ((k + K₀ : ℕ) : ℝ) ^ (-(1 + δ))) := by
      have hp := ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)).comp_injective
        (add_left_injective K₀)).mul_left (2 * (Real.log r) ^ (-(1 + δ)))
      refine hp.congr fun k ↦ ?_
      simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg (k + K₀))]
    refine (summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ h_E_le (k + K₀) (Nat.le_add_left K₀ k)) h_p)
  have h_ae_notMem : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ E k := by
    have h_eq : (fun k ↦ ENNReal.ofReal (P.real (E k))) = fun k ↦ P (E k) :=
      funext fun _ ↦ ofReal_measureReal
    have h_ne_top : (∑' k, P (E k)) ≠ ∞ := by
      simpa only [h_eq] using h_sum_E.tsum_ofReal_ne_top
    exact ae_eventually_notMem h_ne_top
  filter_upwards [h_ae_notMem] with ω hω
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω
  let K : ℕ := max K₀ K₁
  rw [eventually_atTop]
  refine ⟨nSeq K + 1, fun n hn ↦ ?_⟩
  have hex : ∃ k : ℕ, n ≤ nSeq k := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hn_top.eventually_ge_atTop n)
    exact ⟨k, hk k le_rfl⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_spec : n ≤ nSeq k := Nat.find_spec hex
  have hk_gt : K < k := by
    by_contra hle
    have := hk_spec.trans (hn_mono (not_lt.mp hle))
    omega
  have hk_ge_K₀ : K₀ ≤ k := (le_max_left K₀ K₁).trans hk_gt.le
  have hk_ge_K₁ : K₁ ≤ k := (le_max_right K₀ K₁).trans hk_gt.le
  have hk_pred_lt : nSeq (k - 1) < n := lt_of_not_ge (Nat.find_min hex (by omega))
  have h_not_in := hK₁ k hk_ge_K₁
  simp only [E, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h_not_in
  have h_le_β : |Z n ω - Z 0 ω| ≤ β k := h_not_in n hk_spec
  obtain ⟨hk3, hnprev16, hnk16, h_dr, h_ll_log2⟩ := hK₀ k hk_ge_K₀
  have h_sqrt_le := sqrt_nSeq_mul_log_log_le hδ_pos hk3 hnprev16 hnk16 h_dr h_ll_log2 hk_pred_lt
  have h_factor_le : (1 + δ) * r ^ 2 ≤ 1 + ε := by
    dsimp only [r]
    have h1 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
    have h2 : (1 + δ) * (1 + δ) ^ 2 ≤ (1 + δ) * (1 + 3 * δ) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (1 + δ) * (1 + 3 * δ) ≤ 1 + 5 * δ := by nlinarith
    linarith
  calc
    |Z n ω - Z 0 ω| ≤ β k := h_le_β
    _ = (1 + δ) * Real.sqrt 2 * σ *
          Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) := rfl
    _ ≤ (1 + δ) * Real.sqrt 2 * σ *
          (r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left h_sqrt_le (by positivity)
    _ = ((1 + δ) * r ^ 2) *
          (Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by ring
    _ ≤ (1 + ε) * (Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_right h_factor_le (by positivity)
    _ = (1 + ε) * Real.sqrt 2 * σ *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring

/-- **Sharp `ε`-form upper LIL for bounded-difference martingales**: if `Z` is a discrete-time
real martingale on a probability space with `|Z (k + 1) - Z k| ≤ b` a.s. for all `k`, then for
every `ε > 0`, almost surely eventually
`|Z n ω - Z 0 ω| ≤ (1 + ε) * √2 * b * √(n * log (log n))`. -/
theorem Martingale.ae_eventually_abs_sub_zero_le_of_abs_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) {b ε : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ b) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |Z n ω - Z 0 ω| ≤
        (1 + ε) * Real.sqrt 2 * b * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨ω₀, hω₀⟩ := (hb 0).exists
  have hb_nn : 0 ≤ b := (abs_nonneg _).trans hω₀
  exact hZ.ae_eventually_abs_sub_zero_le_of_predictable_Icc (fun _ ↦ b)
    (a := fun _ _ ↦ -b) (b := fun _ _ ↦ b)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun k ↦ (hb k).mono fun ω hω ↦ abs_le.mp hω)
    (fun _ ↦ ae_of_all _ fun _ ↦ by linarith)
    (fun n ↦ by simp [mul_comm]) hb_nn hε

/-- **Existential constant form of the bounded-difference martingale upper LIL**: if
`|Z (k + 1) - Z k| ≤ b` a.s. for all `k`, there exists a deterministic constant `C > 0` such that
almost surely eventually `|Z n ω - Z 0 ω| ≤ C * √(n * log (log n))`. -/
theorem Martingale.exists_ae_eventually_abs_sub_zero_le_of_abs_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) {b : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ b) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |Z n ω - Z 0 ω| ≤ C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨ω₀, hω₀⟩ := (hb 0).exists
  have hb_nn : 0 ≤ b := (abs_nonneg _).trans hω₀
  refine ⟨2 * Real.sqrt 2 * (b + 1), by positivity, ?_⟩
  filter_upwards [hZ.ae_eventually_abs_sub_zero_le_of_abs_le hb zero_lt_one] with ω hω
  refine hω.mono fun n hn ↦ hn.trans ?_
  calc
    (1 + 1) * Real.sqrt 2 * b * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
      = 2 * Real.sqrt 2 * b * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
    _ ≤ 2 * Real.sqrt 2 * (b + 1) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        gcongr
        linarith

/-- **Strong law of large numbers for bounded-difference martingales** deduced from the upper LIL:
if `|Z (k + 1) - Z k| ≤ b` a.s. for all `k`, then `(Z n ω - Z 0 ω) / (n : ℝ) → 0` almost
surely. -/
theorem Martingale.ae_tendsto_sub_zero_div_atTop_of_abs_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) {b : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ b) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (Z n ω - Z 0 ω) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hae⟩ := hZ.exists_ae_eventually_abs_sub_zero_le_of_abs_le hb
  have hlim : Tendsto (fun n : ℕ ↦
      C * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ProbabilityTheory.tendsto_sqrt_mul_log_log_div_atTop.const_mul C
  filter_upwards [hae] with ω hω
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hlim)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn hn_pos.le

private lemma martingale_proj_euclideanSpace {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → EuclideanSpace ℝ ι} (hM : Martingale M ℱ P) (i : ι) :
    Martingale (fun n ω ↦ M n ω i) ℱ P := by
  let π := EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i
  refine ⟨fun n ↦ π.continuous.comp_stronglyMeasurable (hM.stronglyMeasurable n),
    fun j k hjk ↦ ?_⟩
  have hcomm := π.comp_condExp_comm (m := ℱ j) (hM.integrable k)
  have hmg := (hM.condExp_ae_eq hjk).mono fun ω hω ↦ congrArg π hω
  exact hcomm.symm.trans hmg

private lemma abs_apply_le_norm_euclideanSpace {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (i : ι) : |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  exact (Real.sqrt_sq_eq_abs (x i)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg x)))

/-- **Sharp `ε`-form upper LIL for bounded-difference `EuclideanSpace ℝ ι` martingales**: if `M`
is a discrete-time `EuclideanSpace ℝ ι` martingale with `‖M (k + 1) - M k‖ ≤ b` a.s. for all
`k`, then for every `ε > 0`, almost surely eventually
`‖M n ω - M 0 ω‖ ≤ √(Fintype.card ι) * (1 + ε) * √2 * b * √(n * log (log n))`. -/
theorem Martingale.ae_eventually_norm_sub_zero_le_of_norm_le {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → EuclideanSpace ℝ ι} (hM : Martingale M ℱ P) {b ε : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ b) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ‖M n ω - M 0 ω‖ ≤
        Real.sqrt (Fintype.card ι) * (1 + ε) * Real.sqrt 2 * b *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have h_coord : ∀ i : ι, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |M n ω i - M 0 ω i| ≤
        (1 + ε) * Real.sqrt 2 * b * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    intro i
    have hb_i : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω i - M k ω i| ≤ b := fun k ↦
      (hb k).mono fun ω hω ↦
        (abs_apply_le_norm_euclideanSpace (M (k + 1) ω - M k ω) i).trans hω
    exact (martingale_proj_euclideanSpace hM i).ae_eventually_abs_sub_zero_le_of_abs_le hb_i hε
  filter_upwards [ae_all_iff.mpr h_coord] with ω hω
  rw [← eventually_all] at hω
  refine hω.mono fun n hn ↦ ?_
  let K : ℝ := (1 + ε) * Real.sqrt 2 * b * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  obtain ⟨ω₀, hω₀⟩ := (hb 0).exists
  have hb_nn : 0 ≤ b := (norm_nonneg _).trans hω₀
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have h_sum_sq : ‖M n ω - M 0 ω‖ ^ 2 ≤ (Fintype.card ι : ℝ) * K ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : ι, (M n ω i - M 0 ω i) ^ 2
        ≤ ∑ _i : ι, K ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hn i) 2
      _ = (Fintype.card ι : ℝ) * K ^ 2 := by simp
  calc
    ‖M n ω - M 0 ω‖
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * K ^ 2) := Real.le_sqrt_of_sq_le h_sum_sq
    _ = Real.sqrt (Fintype.card ι) * K := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hK_nn]
    _ = Real.sqrt (Fintype.card ι) * (1 + ε) * Real.sqrt 2 * b *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        dsimp only [K]; ring

/-- **Existential constant upper LIL for bounded-difference `EuclideanSpace ℝ ι` martingales**:
if `M` is a discrete-time `EuclideanSpace ℝ ι` martingale with `‖M (k + 1) - M k‖ ≤ b` a.s. for
all `k`, then there exists `C > 0` such that almost surely eventually
`‖M n ω - M 0 ω‖ ≤ C * √(n * log (log n))`. -/
theorem Martingale.exists_ae_eventually_norm_sub_zero_le_of_norm_le {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → EuclideanSpace ℝ ι} (hM : Martingale M ℱ P) {b : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ b) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ‖M n ω - M 0 ω‖ ≤ C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨ω₀, hω₀⟩ := (hb 0).exists
  have hb_nn : 0 ≤ b := (norm_nonneg _).trans hω₀
  let C : ℝ := (Real.sqrt (Fintype.card ι) + 1) * (2 * Real.sqrt 2 * (b + 1))
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hM.ae_eventually_norm_sub_zero_le_of_norm_le hb zero_lt_one] with ω hω
  refine hω.mono fun n hn ↦ hn.trans ?_
  have hle : Real.sqrt (Fintype.card ι) * (1 + 1) * Real.sqrt 2 * b ≤ C := by
    dsimp only [C]
    have h1 : Real.sqrt (Fintype.card ι) ≤ Real.sqrt (Fintype.card ι) + 1 := by linarith
    have h2 : (1 + 1) * Real.sqrt 2 * b ≤ 2 * Real.sqrt 2 * (b + 1) := by
      calc
        (1 + 1) * Real.sqrt 2 * b = 2 * Real.sqrt 2 * b := by ring
        _ ≤ 2 * Real.sqrt 2 * (b + 1) := by gcongr; linarith
    calc
      Real.sqrt (Fintype.card ι) * (1 + 1) * Real.sqrt 2 * b
        = Real.sqrt (Fintype.card ι) * ((1 + 1) * Real.sqrt 2 * b) := by ring
      _ ≤ (Real.sqrt (Fintype.card ι) + 1) * (2 * Real.sqrt 2 * (b + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)

end BoundedDiffMartingaleLil

/-! ### 2. Hu–Zhang–He backward running-maximum fluctuation inequalities -/

section HuZhangHeBackward

/-- **Hu–Zhang–He backward running-maximum tail bound**: if `Z` is a discrete-time real
martingale with `|Z (k + 1) - Z k| ≤ b` a.s., then for every `L ≤ n` and `r > 0`,
`P.real {ω | ∃ m ≤ L, r ≤ |Z n ω - Z (n - m) ω|} ≤ 2 * Real.exp (-(r / 2)^2 / (2 * L * b^2))`. -/
theorem Martingale.measureReal_exists_le_abs_sub_ge_le_of_bounded_diff {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) {b : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ b)
    {L n : ℕ} (hLn : L ≤ n) {r : ℝ} (hr : 0 < r) :
    P.real {ω | ∃ m ≤ L, r ≤ |Z n ω - Z (n - m) ω|} ≤
      2 * Real.exp (-(r / 2) ^ 2 / (2 * (L : ℝ) * b ^ 2)) := by
  let s : ℕ := n - L
  let ℱ' : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℱ (s + k)
      mono' := fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_left hij s)
      le' := fun k ↦ ℱ.le (s + k) }
  let Y : ℕ → Ω → ℝ := fun k ω ↦ Z (s + k) ω
  have hY : Martingale Y ℱ' P :=
    ⟨fun k ↦ hZ.stronglyMeasurable (s + k),
      fun i j hij ↦ hZ.condExp_ae_eq (Nat.add_le_add_left hij s)⟩
  have hY_azuma := hY.measureReal_exists_le_abs_sub_ge_le_of_predictable_Icc_of_measurable L
    (a := fun _ _ ↦ -b) (b := fun _ _ ↦ b) (c := fun _ _ ↦ b) (V := (L : ℝ) * b ^ 2)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun k _ ↦ (hb (s + k)).mono fun ω hω ↦ by
      simpa only [Y, Nat.add_assoc] using Set.mem_Icc.mpr (abs_le.mp hω))
    (fun _ _ ↦ ae_of_all _ fun _ ↦ by linarith)
    (ae_of_all _ fun _ ↦ by simp) (half_pos hr)
  have hsub : {ω | ∃ m ≤ L, r ≤ |Z n ω - Z (n - m) ω|} ⊆
      {ω | ∃ k ≤ L, r / 2 ≤ |Y k ω - Y 0 ω|} := by
    rintro ω ⟨m, hmL, hrm⟩
    have hn_eq : s + L = n := by dsimp only [s]; omega
    have hnm_eq : s + (L - m) = n - m := by dsimp only [s]; omega
    have htri : r ≤ |Y L ω - Y 0 ω| + |Y (L - m) ω - Y 0 ω| := by
      calc
        r ≤ |Z n ω - Z (n - m) ω| := hrm
        _ = |(Y L ω - Y 0 ω) - (Y (L - m) ω - Y 0 ω)| := by
            simp only [Y, hn_eq, hnm_eq, Nat.add_zero, sub_sub_sub_cancel_right]
        _ ≤ |Y L ω - Y 0 ω| + |Y (L - m) ω - Y 0 ω| := abs_sub _ _
    by_cases hL_ge : r / 2 ≤ |Y L ω - Y 0 ω|
    · exact ⟨L, le_rfl, hL_ge⟩
    · exact ⟨L - m, Nat.sub_le L m, by linarith⟩
  refine (measureReal_mono hsub).trans (hY_azuma.trans_eq ?_)
  rw [mul_assoc]

private lemma succ_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- **Hu–Zhang–He uniform-in-`n` backward normalized maximal fluctuation bound**: if `Z` is a
discrete-time real martingale with `|Z (k + 1) - Z k| ≤ b` a.s. (`0 < b`), then for all
`1 ≤ L`, `n : ℕ`, and `ε > 0`,
`P.real {ω | ∃ m ∈ Finset.Icc L n, ε ≤ |Z n ω - Z (n - m) ω| / (m : ℝ)} ≤
  (2 / (1 - Real.exp (-ε ^ 2 / (16 * b ^ 2)))) * Real.exp (-(ε ^ 2 * (L : ℝ)) / (16 * b ^ 2))`. -/
theorem Martingale.measureReal_exists_ge_abs_sub_div_ge_le_of_bounded_diff {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) {b : ℝ} (hb_pos : 0 < b)
    (hb : ∀ k, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ b)
    {L n : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ m ∈ Finset.Icc L n, ε ≤ |Z n ω - Z (n - m) ω| / (m : ℝ)} ≤
      (2 / (1 - Real.exp (-ε ^ 2 / (16 * b ^ 2)))) *
        Real.exp (-(ε ^ 2 * (L : ℝ)) / (16 * b ^ 2)) := by
  let q₀ : ℝ := Real.exp (-ε ^ 2 / (16 * b ^ 2))
  have hq₀_lt_one : q₀ < 1 := Real.exp_lt_one_iff.mpr (by
    rw [neg_div, neg_lt_zero]; positivity)
  have hq₀_den_pos : 0 < 1 - q₀ := sub_pos.mpr hq₀_lt_one
  by_cases hLn : L ≤ n
  swap
  · have h_empty : Finset.Icc L n = ∅ := Finset.Icc_eq_empty hLn
    simp only [h_empty, Finset.notMem_empty, false_and, exists_false, ofPred_false,
      measureReal_empty]
    positivity
  let q : ℝ := Real.exp (-(ε ^ 2 * (L : ℝ)) / (16 * b ^ 2))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_le_q₀ : q ≤ q₀ := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL_ge (sq_nonneg ε)
  have hq_lt_one : q < 1 := hq_le_q₀.trans_lt hq₀_lt_one
  have hq_den_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  let Lblock : ℕ → ℕ := fun j ↦ min n (2 ^ (j + 1) * L)
  let rblock : ℕ → ℝ := fun j ↦ ε * ((2 ^ j * L : ℕ) : ℝ)
  let S : ℕ → Set Ω := fun j ↦ {ω | ∃ m ≤ Lblock j, rblock j ≤ |Z n ω - Z (n - m) ω|}
  have h_sub :
      {ω | ∃ m ∈ Finset.Icc L n, ε ≤ |Z n ω - Z (n - m) ω| / (m : ℝ)} ⊆
        ⋃ j ∈ Finset.range (n + 1), S j := by
    rintro ω ⟨m, hm, hdiv⟩
    rw [Finset.mem_Icc] at hm
    have hex : ∃ j : ℕ, m < 2 ^ (j + 1) * L := by
      refine ⟨n, ?_⟩
      have h_pow : n < 2 ^ (n + 1) := lt_trans (Nat.lt_two_pow_self) (by
        rw [pow_succ']
        have : 0 < 2 ^ n := Nat.two_pow_pos n
        omega)
      have h_mul : 2 ^ (n + 1) ≤ 2 ^ (n + 1) * L := Nat.le_mul_of_pos_right _ hL
      omega
    classical
    let j : ℕ := Nat.find hex
    have hj_lt : m < 2 ^ (j + 1) * L := Nat.find_spec hex
    have hj_le_n : j ≤ n := Nat.find_min' hex (by
      have h_pow : n < 2 ^ (n + 1) := lt_trans (Nat.lt_two_pow_self) (by
        rw [pow_succ']
        have : 0 < 2 ^ n := Nat.two_pow_pos n
        omega)
      have h_mul : 2 ^ (n + 1) ≤ 2 ^ (n + 1) * L := Nat.le_mul_of_pos_right _ hL
      omega)
    have hj_lo : 2 ^ j * L ≤ m := by
      by_cases hj0 : j = 0
      · rw [hj0]; simpa using hm.1
      · have hlt : j - 1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.zero_lt_one
        have hnot := not_lt.mp (Nat.find_min hex hlt)
        rwa [show j - 1 + 1 = j by omega] at hnot
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hL hm.1)
    have h_abs_ge : rblock j ≤ |Z n ω - Z (n - m) ω| := by
      have h1 : ε * (m : ℝ) ≤ |Z n ω - Z (n - m) ω| := (le_div_iff₀ hm_pos).mp hdiv
      have h2 : ((2 ^ j * L : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj_lo
      exact (mul_le_mul_of_nonneg_left h2 hε.le).trans h1
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_n), ?_⟩
    exact ⟨m, le_min hm.2 hj_lt.le, h_abs_ge⟩
  have h_block : ∀ j : ℕ, P.real (S j) ≤ 2 * q ^ (j + 1) := fun j ↦ by
    have hr_pos : 0 < rblock j := by
      dsimp only [rblock]
      have hpow_pos : (0 : ℝ) < ((2 ^ j * L : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos j) hL)
      positivity
    have h_tail := hZ.measureReal_exists_le_abs_sub_ge_le_of_bounded_diff hb
      (L := Lblock j) (n := n) (min_le_left _ _) hr_pos
    have hL_ge : 1 ≤ Lblock j :=
      le_min (hL.trans hLn) (hL.trans (Nat.le_mul_of_pos_left L (Nat.two_pow_pos _)))
    have hLj_pos : (0 : ℝ) < (Lblock j : ℝ) := Nat.cast_pos.mpr hL_ge
    have hpow_pos : (0 : ℝ) < ((2 ^ j * L : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos j) hL)
    have hLj_le : (Lblock j : ℝ) ≤ 2 * ((2 ^ j * L : ℕ) : ℝ) := by
      have hnat : Lblock j ≤ 2 * (2 ^ j * L) := by
        refine (min_le_right _ _).trans_eq ?_
        rw [pow_succ', mul_assoc]
      exact_mod_cast hnat
    have hden_le : 2 * (Lblock j : ℝ) * b ^ 2 ≤ 4 * ((2 ^ j * L : ℕ) : ℝ) * b ^ 2 := by
      nlinarith [sq_nonneg b]
    have hden_pos : 0 < 2 * (Lblock j : ℝ) * b ^ 2 := by positivity
    have hexp_ge1 : (ε ^ 2 * ((2 ^ j * L : ℕ) : ℝ)) / (16 * b ^ 2) ≤
        (rblock j / 2) ^ 2 / (2 * (Lblock j : ℝ) * b ^ 2) := by
      have h_eq1 : (rblock j / 2) ^ 2 / (4 * ((2 ^ j * L : ℕ) : ℝ) * b ^ 2) =
          (ε ^ 2 * ((2 ^ j * L : ℕ) : ℝ)) / (16 * b ^ 2) := by
        dsimp only [rblock]
        have hx0 : ((2 ^ j * L : ℕ) : ℝ) ≠ 0 := hpow_pos.ne'
        have hb0 : b ≠ 0 := hb_pos.ne'
        field_simp
        ring
      rw [← h_eq1]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    have h_j1_le : ((j + 1 : ℕ) : ℝ) ≤ (2 ^ j : ℝ) := by
      exact_mod_cast succ_le_two_pow j
    have hexp_ge2 : ((j + 1 : ℕ) : ℝ) * ((ε ^ 2 * (L : ℝ)) / (16 * b ^ 2)) ≤
        (ε ^ 2 * ((2 ^ j * L : ℕ) : ℝ)) / (16 * b ^ 2) := by
      have h_cast : ((2 ^ j * L : ℕ) : ℝ) = (2 ^ j : ℝ) * (L : ℝ) := by push_cast; ring
      rw [h_cast]
      have h_eq : (ε ^ 2 * ((2 ^ j : ℝ) * (L : ℝ))) / (16 * b ^ 2) =
          (2 ^ j : ℝ) * ((ε ^ 2 * (L : ℝ)) / (16 * b ^ 2)) := by ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right h_j1_le (by positivity)
    have h_q_pow : q ^ (j + 1) =
        Real.exp (-(((j + 1 : ℕ) : ℝ) * ((ε ^ 2 * (L : ℝ)) / (16 * b ^ 2)))) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hexp_mono :
        Real.exp (-(rblock j / 2) ^ 2 / (2 * (Lblock j : ℝ) * b ^ 2)) ≤ q ^ (j + 1) := by
      rw [h_q_pow]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_le_neg_iff]
      exact hexp_ge2.trans hexp_ge1
    exact h_tail.trans (mul_le_mul_of_nonneg_left hexp_mono (by norm_num))
  have h_sum_geom : ∑ j ∈ Finset.range (n + 1), (2 : ℝ) * q ^ (j + 1) ≤
      (2 / (1 - q₀)) * q := by
    have h_geom : ∑ j ∈ Finset.range (n + 1), q ^ j ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq_lt_one.ne]
      have h_eq_div : (q ^ (n + 1) - 1) / (q - 1) = (1 - q ^ (n + 1)) / (1 - q) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [h_eq_div]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_nn _)) hq_den_pos.le
    calc
      ∑ j ∈ Finset.range (n + 1), (2 : ℝ) * q ^ (j + 1)
        = (2 * q) * ∑ j ∈ Finset.range (n + 1), q ^ j := by
            simp_rw [pow_succ', ← mul_assoc, ← Finset.mul_sum]
      _ ≤ (2 * q) * (1 / (1 - q)) := mul_le_mul_of_nonneg_left h_geom (by positivity)
      _ = (2 / (1 - q)) * q := by ring
      _ ≤ (2 / (1 - q₀)) * q := by
            refine mul_le_mul_of_nonneg_right ?_ hq_nn
            exact div_le_div_of_nonneg_left (by norm_num) hq₀_den_pos (by linarith)
  calc
    P.real {ω | ∃ m ∈ Finset.Icc L n, ε ≤ |Z n ω - Z (n - m) ω| / (m : ℝ)}
      ≤ P.real (⋃ j ∈ Finset.range (n + 1), S j) := measureReal_mono h_sub (measure_ne_top P _)
    _ ≤ ∑ j ∈ Finset.range (n + 1), P.real (S j) :=
        measureReal_biUnion_finset_le (Finset.range (n + 1)) S
    _ ≤ ∑ j ∈ Finset.range (n + 1), 2 * q ^ (j + 1) :=
        Finset.sum_le_sum fun j _ ↦ h_block j
    _ ≤ (2 / (1 - q₀)) * q := h_sum_geom

/-- **Uniform convergence to zero in the Hu–Zhang–He backward fluctuation inequality**: under
`|Z (k + 1) - Z k| ≤ b` a.s. (`0 < b`), for every `ε > 0`,
`⨆ n : ℕ, P.real {ω | ∃ m ∈ Finset.Icc L n, ε ≤ |Z n ω - Z (n - m) ω| / (m : ℝ)} → 0`
as `L → ∞`. -/
theorem Martingale.tendsto_iSup_measureReal_exists_ge_abs_sub_div_ge_atTop {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ : Martingale Z ℱ P) {b : ℝ} (hb_pos : 0 < b)
    (hb : ∀ k, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ b) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℕ ↦
        ⨆ n : ℕ, P.real {ω | ∃ m ∈ Finset.Icc L n, ε ≤ |Z n ω - Z (n - m) ω| / (m : ℝ)})
      atTop (𝓝 0) := by
  let C : ℝ := 2 / (1 - Real.exp (-ε ^ 2 / (16 * b ^ 2)))
  let c : ℝ := ε ^ 2 / (16 * b ^ 2)
  have hc_pos : 0 < c := by positivity
  have hlim : Tendsto (fun L : ℕ ↦ C * Real.exp (-c * (L : ℝ))) atTop (𝓝 0) := by
    have h_arg : Tendsto (fun L : ℕ ↦ -c * (L : ℝ)) atTop atBot := by
      have h1 := tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc_pos)
      exact h1.congr fun L ↦ by simp [neg_mul]
    have h2 := (Real.tendsto_exp_atBot.comp h_arg).const_mul C
    simpa only [Function.comp_apply, mul_zero] using h2
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun L ↦ le_ciSup_of_le (bddAbove_def.mpr ⟨1, fun _ ⟨n, hn⟩ ↦
      hn ▸ measureReal_le_one⟩) 0 measureReal_nonneg
  · filter_upwards [eventually_ge_atTop 1] with L hL
    refine ciSup_le fun n ↦ ?_
    have h_eq : -(ε ^ 2 * (L : ℝ)) / (16 * b ^ 2) = -c * (L : ℝ) := by
      dsimp only [c]; ring
    simpa only [C, h_eq] using
      hZ.measureReal_exists_ge_abs_sub_div_ge_le_of_bounded_diff hb_pos hb hL hε

end HuZhangHeBackward

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def boolPrefixFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq n := ⨆ (k : ℕ) (_ : k < n),
    MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hk ↦ hk.trans_le hmn
  le' _ := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

private lemma measurable_boolPrefixFiltration_of_lt {k n : ℕ} (hk : k < n) :
    Measurable[boolPrefixFiltration n] (fun ω : ℕ → Bool ↦ ω k) :=
  Measurable.mono (comap_measurable (fun ω : ℕ → Bool ↦ ω k))
    (le_iSup₂_of_le k hk le_rfl) le_rfl

private lemma indep_boolPrefixFiltration_eval (μ : Measure Bool) [IsProbabilityMeasure μ]
    (n : ℕ) :
    ProbabilityTheory.Indep (boolPrefixFiltration n)
      (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance)
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hind : ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k)
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  have hfin := hind.indepFun_finset (Finset.range n) {n}
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) fun k ↦ measurable_pi_apply k
  refine ProbabilityTheory.indep_of_indep_of_le_left
    (ProbabilityTheory.indep_of_indep_of_le_right hfin ?_) ?_
  · refine Measurable.comap_le ?_
    have heq : (fun ω : ℕ → Bool ↦ ω n) =
        (fun g : ({n} : Finset ℕ) → Bool ↦ g ⟨n, Finset.mem_singleton_self n⟩) ∘
          (fun ω (i : ({n} : Finset ℕ)) ↦ ω i) := rfl
    rw [heq]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  · refine iSup₂_le fun k hk ↦ ?_
    refine Measurable.comap_le ?_
    have heq : (fun ω : ℕ → Bool ↦ ω k) =
        (fun g : Finset.range n → Bool ↦ g ⟨k, Finset.mem_range.mpr hk⟩) ∘
          (fun ω (i : Finset.range n) ↦ ω i) := rfl
    rw [heq]
    exact (measurable_pi_apply _).comp (comap_measurable _)

private lemma measurable_bool_fn (f : Bool → ℝ) : Measurable f :=
  fun _ _ ↦ trivial

private lemma martingale_sum_eval_of_integral_eq_zero (μ : Measure Bool) [IsProbabilityMeasure μ]
    (f : ℕ → Bool → ℝ) (hzero : ∀ k, ∫ b, f k b ∂μ = 0) :
    Martingale (fun n (ω : ℕ → Bool) ↦ ∑ k ∈ Finset.range n, f k (ω k))
      boolPrefixFiltration (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
  let S : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, f k (ω k)
  have hadp : StronglyAdapted boolPrefixFiltration S := fun n ↦ by
    have heq : S n = ∑ k ∈ Finset.range n, fun ω : ℕ → Bool ↦ f k (ω k) := by
      ext ω; simp [S]
    rw [heq]
    refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
    have hmk : Measurable[boolPrefixFiltration n] (fun ω : ℕ → Bool ↦ f k (ω k)) :=
      (measurable_bool_fn (f k)).comp
        (measurable_boolPrefixFiltration_of_lt (Finset.mem_range.mp hk))
    exact hmk.stronglyMeasurable
  have hint : ∀ n, Integrable (S n) P := fun n ↦ by
    have heq : S n = ∑ k ∈ Finset.range n, fun ω : ℕ → Bool ↦ f k (ω k) := by
      ext ω; simp [S]
    rw [heq]
    refine integrable_finsetSum' _ fun k _ ↦ Integrable.of_bound
      ((measurable_bool_fn (f k)).comp (measurable_pi_apply k)).aestronglyMeasurable
      (max |f k true| |f k false|) (ae_of_all _ fun ω ↦ ?_)
    cases ω k <;> simp
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
  have hsub : S (k + 1) - S k = fun ω : ℕ → Bool ↦ f k (ω k) := by
    ext ω; simp [S, Finset.sum_range_succ]
  rw [hsub]
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance]
      (fun ω : ℕ → Bool ↦ f k (ω k)) :=
    ((measurable_bool_fn (f k)).comp (comap_measurable _)).stronglyMeasurable
  have hce := condExp_indep_eq (measurable_pi_apply k).comap_le (boolPrefixFiltration.le k)
    hsm (indep_boolPrefixFiltration_eval μ k).symm
  have hint_eq : ∫ ω, f k (ω k) ∂P = 0 := by
    have hev : MeasurePreserving (fun ω : ℕ → Bool ↦ ω k) P μ :=
      measurePreserving_eval_infinitePi _ k
    have hmap : ∫ ω, f k (ω k) ∂P = ∫ b, f k b ∂P.map (fun ω : ℕ → Bool ↦ ω k) :=
      (integral_map hev.measurable.aemeasurable
        (measurable_bool_fn (f k)).aestronglyMeasurable).symm
    rw [hmap, hev.map_eq, hzero k]
  filter_upwards [hce] with ω hω
  exact hω.trans hint_eq

/-- **Nontrivial dependent asymmetric bounded-difference martingale LIL witness**: on the infinite
product space `(ℕ → Bool, Ber(1/3)^ℕ)`, there exist a filtration `ℱ`, a martingale `Z` with
`Z 0 = 0`, non-independent increments `¬ IndepFun (Z 1 - Z 0) (Z 2 - Z 1) P`, and asymmetric
predictable intervals `[a k, b k]` (`a k + b k ≠ 0`) with bounded total variance rate `3 ^ 2`
satisfying the upper LIL. -/
theorem exists_nontrivial_martingale_lil_witness :
    ∃ (P : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (Z a b : ℕ → (ℕ → Bool) → ℝ) (c : ℕ → ℝ),
      IsProbabilityMeasure P ∧
      Martingale Z ℱ P ∧
      Z 0 = 0 ∧
      Z 1 (fun _ ↦ true) ≠ Z 1 (fun _ ↦ false) ∧
      ¬ ProbabilityTheory.IndepFun
        (fun ω ↦ Z 1 ω - Z 0 ω) (fun ω ↦ Z 2 ω - Z 1 ω) P ∧
      (∀ k, StronglyMeasurable[ℱ k] (a k)) ∧
      (∀ k, StronglyMeasurable[ℱ k] (b k)) ∧
      (∀ k, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω)) ∧
      (∀ k, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k) ∧
      (∀ k ω, a k ω + b k ω ≠ 0) ∧
      (∀ n, ∑ k ∈ Finset.range n, c k ^ 2 ≤ (3 : ℝ) ^ 2 * (n : ℝ)) ∧
      (∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        |Z n ω - Z 0 ω| ≤
          (1 + ε) * Real.sqrt 2 * 3 *
            Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 3, by constructor <;> norm_num⟩
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
  let f : ℕ → Bool → ℝ := fun _ b ↦ if b then 2 else -1
  let S : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, f k (ω k)
  have hS : Martingale S boolPrefixFiltration P := by
    refine martingale_sum_eval_of_integral_eq_zero μ f fun k ↦ ?_
    dsimp only [μ, f]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    norm_num
  let H : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ if k ≤ 1 then 1 else if ω 0 then 1 else 2
  have hH_meas : ∀ k, StronglyMeasurable[boolPrefixFiltration k] (H (k + 1)) := fun k ↦ by
    cases k with
    | zero =>
      have heq : H 1 = fun _ ↦ (1 : ℝ) := by ext ω; simp [H]
      rw [heq]
      exact stronglyMeasurable_const
    | succ j =>
      have heq : H (j + 2) = fun ω : ℕ → Bool ↦ if ω 0 then 1 else 2 := by
        ext ω; simp [H]
      rw [heq]
      have hmk : Measurable[boolPrefixFiltration (j + 1)]
          (fun ω : ℕ → Bool ↦ if ω 0 then (1 : ℝ) else 2) :=
        (measurable_bool_fn fun b : Bool ↦ if b then (1 : ℝ) else 2).comp
          (measurable_boolPrefixFiltration_of_lt (Nat.succ_pos j))
      exact hmk.stronglyMeasurable
  have hH_bdd : ∀ k, ∀ᵐ ω ∂P, |H (k + 1) ω| ≤ (2 : ℝ) := fun _ ↦
    ae_of_all _ fun ω ↦ by dsimp only [H]; split_ifs <;> norm_num
  let Z : ℕ → (ℕ → Bool) → ℝ := martingaleTransform H S
  have hZ : Martingale Z boolPrefixFiltration P :=
    hS.martingaleTransform_of_bdd hH_meas hH_bdd
  let a : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ -H (k + 1) ω
  let b : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ 2 * H (k + 1) ω
  let c : ℕ → ℝ := fun _ ↦ 3
  have ha : ∀ k, StronglyMeasurable[boolPrefixFiltration k] (a k) :=
    fun k ↦ (hH_meas k).neg
  have hb : ∀ k, StronglyMeasurable[boolPrefixFiltration k] (b k) :=
    fun k ↦ (hH_meas k).const_mul 2
  have hbound : ∀ k, ∀ᵐ ω ∂P, Z (k + 1) ω - Z k ω ∈ Set.Icc (a k ω) (b k ω) := fun k ↦
    ae_of_all _ fun ω ↦ by
      have hinc : Z (k + 1) ω - Z k ω = H (k + 1) ω * f k (ω k) := by
        simp [Z, S, Finset.sum_range_succ]
      rw [hinc]
      dsimp only [a, b, H, f]
      cases ω 0 <;> cases ω k <;> split_ifs <;> constructor <;> norm_num
  have hwidth : ∀ k, ∀ᵐ ω ∂P, b k ω - a k ω ≤ 2 * c k := fun k ↦
    ae_of_all _ fun ω ↦ by
      dsimp only [a, b, c, H]
      cases ω 0 <;> split_ifs <;> norm_num
  have hasym : ∀ k ω, a k ω + b k ω ≠ 0 := fun k ω ↦ by
    dsimp only [a, b, H]
    cases ω 0 <;> split_ifs <;> norm_num
  have hsum : ∀ n, ∑ k ∈ Finset.range n, c k ^ 2 ≤ (3 : ℝ) ^ 2 * (n : ℝ) := fun n ↦ by
    simp [c, mul_comm]
  have hnot_indep : ¬ ProbabilityTheory.IndepFun
      (fun ω ↦ Z 1 ω - Z 0 ω) (fun ω ↦ Z 2 ω - Z 1 ω) P := by
    intro hind
    have hm := congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul {2} {4}
      (measurableSet_singleton 2) (measurableSet_singleton 4))
    simp only [← measureReal_def, ENNReal.toReal_mul] at hm
    have hZ10 : (fun ω : ℕ → Bool ↦ Z 1 ω - Z 0 ω) = fun ω ↦ if ω 0 then 2 else -1 := by
      ext ω; simp [Z, martingaleTransform_succ, S, H, f]
    have hZ21 : (fun ω : ℕ → Bool ↦ Z 2 ω - Z 1 ω) =
        fun ω ↦ (if ω 0 then (1 : ℝ) else 2) * (if ω 1 then 2 else -1) := by
      ext ω; simp [Z, S, Finset.sum_range_succ, H, f]
    have hpre1 : (fun ω ↦ Z 1 ω - Z 0 ω) ⁻¹' {2} = Set.pi ({0} : Finset ℕ) fun _ ↦ {true} := by
      ext ω
      rw [hZ10]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_singleton, Set.mem_pi,
        forall_eq]
      cases ω 0 <;> norm_num
    have hpre2 : (fun ω ↦ Z 2 ω - Z 1 ω) ⁻¹' {4} =
        Set.pi ({0, 1} : Finset ℕ) fun i ↦ if i = 0 then {false} else {true} := by
      ext ω
      rw [hZ21]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_pi, Set.mem_insert_iff, forall_eq_or_imp, forall_eq]
      cases ω 0 <;> cases ω 1 <;> simp <;> norm_num
    have hinter : (fun ω ↦ Z 1 ω - Z 0 ω) ⁻¹' {2} ∩ (fun ω ↦ Z 2 ω - Z 1 ω) ⁻¹' {4} = ∅ := by
      rw [hpre1, hpre2, Set.eq_empty_iff_forall_notMem]
      rintro ω ⟨h1, h2⟩
      have ht : ω 0 = true := by simpa using h1 0 (by simp)
      have hf : ω 0 = false := by simpa using h2 0 (by simp)
      exact absurd (ht.symm.trans hf) (by decide)
    have hμ_true : μ.real {true} = 1 / 3 := by
      dsimp only [μ]
      rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton _) (by simp) (by simp)]
    have hμ_false : μ.real {false} = 2 / 3 := by
      dsimp only [μ]
      rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
        (measurableSet_singleton _) (by simp) (by simp)]
      norm_num
    have hp1 : P.real ((fun ω ↦ Z 1 ω - Z 0 ω) ⁻¹' {2}) = 1 / 3 := by
      rw [hpre1, measureReal_def]
      dsimp only [P]
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _), Finset.prod_singleton]
      simpa only [← measureReal_def] using hμ_true
    have hp2 : P.real ((fun ω ↦ Z 2 ω - Z 1 ω) ⁻¹' {4}) = (2 / 3) * (1 / 3) := by
      rw [hpre2, measureReal_def]
      dsimp only [P]
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ by split_ifs <;> exact measurableSet_singleton _),
        Finset.prod_insert (by simp), Finset.prod_singleton, ENNReal.toReal_mul]
      simp only [↓reduceIte, one_ne_zero, ← measureReal_def]
      rw [hμ_false, hμ_true]
    rw [hinter, measureReal_empty, hp1, hp2] at hm
    norm_num at hm
  have hZ0 : Z 0 = 0 := by ext ω; simp [Z]
  have hZ1_ne : Z 1 (fun _ ↦ true) ≠ Z 1 (fun _ ↦ false) := by
    simp [Z, martingaleTransform_succ, S, H, f]; norm_num
  have hlil : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |Z n ω - Z 0 ω| ≤
        (1 + ε) * Real.sqrt 2 * 3 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    fun _ hε ↦ hZ.ae_eventually_abs_sub_zero_le_of_predictable_Icc c ha hb hbound hwidth hsum
      (by norm_num) hε
  exact ⟨P, boolPrefixFiltration, Z, a, b, c, inferInstance, hZ, hZ0, hZ1_ne, hnot_indep, ha, hb,
    hbound, hwidth, hasym, hsum, hlil⟩

/-- **Unbounded-difference martingale violating the LIL**: on `(ℕ → Bool, Ber(1/2)^ℕ)`, the
martingale `Z n ω = ∑ k < n, (k + 1) * (±1)` has unbounded increments and for every `c : ℝ` fails
`|Z n ω - Z 0 ω| ≤ c * √(n * log (log n))` eventually almost surely. -/
theorem exists_martingale_unbounded_diff_violating_lil :
    ∃ (P : Measure (ℕ → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (Z : ℕ → (ℕ → Bool) → ℝ),
      IsProbabilityMeasure P ∧
      Martingale Z ℱ P ∧
      Z 0 = 0 ∧
      Z 1 (fun _ ↦ true) ≠ Z 1 (fun _ ↦ false) ∧
      (¬ ∃ b : ℝ, ∀ k, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ b) ∧
      (∀ c : ℝ, ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        |Z n ω - Z 0 ω| ≤
          c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
  let f : ℕ → Bool → ℝ := fun k b ↦ (k + 1 : ℝ) * (if b then 1 else -1)
  let Z : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, f k (ω k)
  have hZ : Martingale Z boolPrefixFiltration P := by
    refine martingale_sum_eval_of_integral_eq_zero μ f fun k ↦ ?_
    dsimp only [μ, f]
    rw [integral_const_mul, ProbabilityTheory.integral_bernoulliMeasure]
    norm_num
  have h_inc : ∀ k ω, |Z (k + 1) ω - Z k ω| = (k + 1 : ℝ) := fun k ω ↦ by
    have hsub : Z (k + 1) ω - Z k ω = f k (ω k) := by simp [Z, Finset.sum_range_succ]
    rw [hsub]
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    cases ω k <;> simp
  have h_unbdd : ¬ ∃ b : ℝ, ∀ k, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ b := by
    rintro ⟨b, hb⟩
    obtain ⟨k, hk⟩ := exists_nat_gt b
    obtain ⟨ω, hω⟩ := (hb k).exists
    rw [h_inc k ω] at hω
    linarith
  have h_viol : ∀ c : ℝ, ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |Z n ω - Z 0 ω| ≤ c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    intro c hc
    obtain ⟨ω, hω⟩ := hc.exists
    have h_lim : Tendsto (fun n : ℕ ↦
        (2 * |c| + 1) * (Real.sqrt (((n + 1 : ℕ) : ℝ) *
          Real.log (Real.log ((n + 1 : ℕ) : ℝ))) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h1 := ProbabilityTheory.tendsto_sqrt_mul_log_log_div_atTop.comp
        (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_apply, mul_zero] using h1.const_mul (2 * |c| + 1)
    have h_ev : ∀ᶠ n : ℕ in atTop,
        16 ≤ n ∧
        |Z n ω - Z 0 ω| ≤ c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
        |Z (n + 1) ω - Z 0 ω| ≤
          c * Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ))) ∧
        (2 * |c| + 1) * (Real.sqrt (((n + 1 : ℕ) : ℝ) *
          Real.log (Real.log ((n + 1 : ℕ) : ℝ))) / ((n + 1 : ℕ) : ℝ)) < 1 :=
      (eventually_ge_atTop 16).and <| hω.and <|
        ((tendsto_add_atTop_nat 1).eventually hω).and
        (h_lim.eventually (Iio_mem_nhds zero_lt_one))
    obtain ⟨n, hn16, hn_le, hn1_le, hlt⟩ := h_ev.exists
    have hll_n_pos : 0 < Real.log (Real.log (n : ℝ)) :=
      lt_trans zero_lt_one (ProbabilityTheory.one_lt_log_log_of_sixteen_le hn16)
    have h_mono : (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ)) := by
      have h_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      exact mul_le_mul h_le
        (log_log_mono_of_three_le (by exact_mod_cast (by omega : 3 ≤ n)) h_le)
        hll_n_pos.le (by positivity)
    have hc_le : c ≤ |c| := le_abs_self c
    have h_bound1 : |Z n ω - Z 0 ω| ≤
        |c| * Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ))) :=
      hn_le.trans (mul_le_mul hc_le (Real.sqrt_le_sqrt h_mono) (Real.sqrt_nonneg _)
        (abs_nonneg c))
    have h_bound2 : |Z (n + 1) ω - Z 0 ω| ≤
        |c| * Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ))) :=
      hn1_le.trans (mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg _))
    have h_tri : ((n + 1 : ℕ) : ℝ) ≤
        2 * |c| * Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ))) := by
      calc
        ((n + 1 : ℕ) : ℝ) = |Z (n + 1) ω - Z n ω| := by
            simpa [Nat.cast_add, Nat.cast_one] using (h_inc n ω).symm
        _ = |(Z (n + 1) ω - Z 0 ω) - (Z n ω - Z 0 ω)| := by ring_nf
        _ ≤ |Z (n + 1) ω - Z 0 ω| + |Z n ω - Z 0 ω| := abs_sub _ _
        _ ≤ 2 * |c| * Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ))) := by
            linarith
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h_div : 1 ≤
        (2 * |c| + 1) * (Real.sqrt (((n + 1 : ℕ) : ℝ) *
          Real.log (Real.log ((n + 1 : ℕ) : ℝ))) / ((n + 1 : ℕ) : ℝ)) := by
      have h1 : 1 ≤ (2 * |c| *
          Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ)))) /
            ((n + 1 : ℕ) : ℝ) :=
        (one_le_div hn1_pos).mpr h_tri
      have h2 : (2 * |c| *
          Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ)))) /
            ((n + 1 : ℕ) : ℝ) ≤
          (2 * |c| + 1) * (Real.sqrt (((n + 1 : ℕ) : ℝ) *
            Real.log (Real.log ((n + 1 : ℕ) : ℝ))) / ((n + 1 : ℕ) : ℝ)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith)
          (div_nonneg (Real.sqrt_nonneg _) hn1_pos.le)
      exact h1.trans h2
    linarith
  have hZ0 : Z 0 = 0 := by ext ω; simp [Z]
  have hZ1_ne : Z 1 (fun _ ↦ true) ≠ Z 1 (fun _ ↦ false) := by
    simp [Z, f]; norm_num
  exact ⟨P, boolPrefixFiltration, Z, inferInstance, hZ, hZ0, hZ1_ne, h_unbdd, h_viol⟩

end Witnesses

end MeasureTheory

end
