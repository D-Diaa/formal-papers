module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Upper Hartman–Wintner Law of the Iterated Logarithm (under standard Lean axioms)

This module proves the sharp upper bound of the Hartman–Wintner law of the iterated logarithm
(1941) for independent identically distributed centered real-valued random variables with finite
second moment (`MemLp (X 0) 2 μ`), entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Deterministic analytic bounds**: monotonicity of `x ↦ x / log (log x)` on `[16, ∞)`, the
   harmonic-square-root bound `∑_{i=1}^m 1 / √i ≤ 2 √m`, the middle-truncation quadrature bound
   `∑_{16 ≤ i < N} x · 1_{a_i < x ≤ √i} / √(i log log i) ≤ C_δ x^2`, and a nonnegative
   Kronecker lemma.
2. **Varying-bound upper LIL**: an Ottaviani + Bennett/Bernstein geometric-block upper LIL for
   independent centered sequences satisfying `|Y_i| ≤ 2 δ √(N / log log N)` for `i < N`.
3. **Upper Hartman–Wintner LIL**: decomposing `X_i` at thresholds `a_i = δ √(i / log log i)` and
   `b_i = √i`, combining the varying-bound core with first Borel–Cantelli on the large tail and
   Tonelli + Kronecker on the middle truncation and expectation shifts.

## Main declarations

- `ProbabilityTheory.iIndepFun.ae_eventually_abs_sum_range_le_of_memLp_two`:
  sharp upper Hartman–Wintner LIL for i.i.d. centered `L^2` sequences.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 1. Deterministic analytic helpers -/

section DeterministicHelpers

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr
    ((lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le hx)

private lemma one_lt_log_log_of_sixteen_le_real {x : ℝ} (hx : 16 ≤ x) :
    1 < Real.log (Real.log x) := by
  have h16 : (1 : ℝ) < Real.log (Real.log (16 : ℕ)) :=
    one_lt_log_log_of_sixteen_le le_rfl
  have hlog16 : 0 < Real.log (16 : ℝ) :=
    lt_trans zero_lt_one (one_lt_log_of_three_le (by norm_num))
  exact h16.trans_le (Real.log_le_log hlog16 (Real.log_le_log (by norm_num) (by simpa using hx)))

private lemma log_log_mono_of_three_le {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.log x) ≤ Real.log (Real.log y) :=
  Real.log_le_log (lt_trans zero_lt_one (one_lt_log_of_three_le hx))
    (Real.log_le_log (by linarith) hxy)

private lemma monotoneOn_div_log_log :
    MonotoneOn (fun x : ℝ ↦ x / Real.log (Real.log x)) (Ici (16 : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 16) ?_ ?_ ?_
  · intro x hx
    have hx16 : 16 ≤ x := hx
    have hlog_pos : 0 < Real.log x := lt_trans zero_lt_one (one_lt_log_of_three_le (by linarith))
    have hll_pos : 0 < Real.log (Real.log x) :=
      lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le_real hx16)
    exact (continuousAt_id.div
      ((Real.continuousAt_log hlog_pos.ne').comp (Real.continuousAt_log (by linarith)))
      hll_pos.ne').continuousWithinAt
  · intro x hx
    have hx16 : 16 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
    have hlog_pos : 0 < Real.log x := lt_trans zero_lt_one (one_lt_log_of_three_le (by linarith))
    have hll_pos : 0 < Real.log (Real.log x) :=
      lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le_real hx16)
    exact (differentiableAt_id.div
      ((Real.differentiableAt_log hlog_pos.ne').comp x (Real.differentiableAt_log (by linarith)))
      hll_pos.ne').differentiableWithinAt
  · intro x hx
    have hx16 : 16 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
    have hlog1 : 1 < Real.log x := one_lt_log_of_three_le (by linarith)
    have hll1 : 1 < Real.log (Real.log x) := one_lt_log_log_of_sixteen_le_real hx16
    have hd_log : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (by linarith)
    have hd_ll : HasDerivAt (fun t : ℝ ↦ Real.log (Real.log t))
        ((Real.log x)⁻¹ * x⁻¹) x :=
      (Real.hasDerivAt_log (by linarith)).comp x hd_log
    have hd : HasDerivAt (fun t : ℝ ↦ t / Real.log (Real.log t))
        ((1 * Real.log (Real.log x) - x * ((Real.log x)⁻¹ * x⁻¹)) /
          Real.log (Real.log x) ^ 2) x :=
      (hasDerivAt_id x).div hd_ll (by linarith)
    rw [hd.deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have hinv : x * ((Real.log x)⁻¹ * x⁻¹) = (Real.log x)⁻¹ := by
      field_simp [(by linarith : x ≠ 0)]
    rw [one_mul, hinv]
    have hinv_lt : (Real.log x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlog1
    linarith

private lemma sum_Icc_inv_sqrt_le (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (Real.sqrt (i : ℝ))⁻¹ ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_split, Finset.sum_insert (by simp)]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hsm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      have hsq : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (m : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt hm1_pos.le, Real.sq_sqrt (Nat.cast_nonneg m)]
          push_cast; ring
        linarith
      have hsum_le : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
      have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
      have h1 : (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ =
          2 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by field_simp [hsm1_pos.ne']
      rw [h1]
      calc
        2 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ))
          ≤ 2 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) hsum_pos hsum_le
        _ = 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
            field_simp [hsum_pos.ne']; linarith
    linarith

private lemma sum_middle_trunc_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) (hx : 0 ≤ x)
    (N : ℕ) :
    ∑ i ∈ Finset.Ico 16 N,
      (if δ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < x ∧ x ≤ Real.sqrt (i : ℝ)
        then x / Real.sqrt ((i : ℝ) * Real.log (Real.log (i : ℝ))) else 0) ≤
      (2 * Real.sqrt (Real.log (Real.log (4 / δ ^ 4) + 2) + 1) / δ) * x ^ 2 := by
  let A : ℝ := Real.log (4 / δ ^ 4) + 2
  let K : ℝ := Real.log A + 1
  have h4δ : (4 : ℝ) ≤ 4 / δ ^ 4 := by
    rw [le_div_iff₀ (pow_pos hδ0 4)]
    have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    linarith
  have hlog4δ_pos : 0 < Real.log (4 / δ ^ 4) := Real.log_pos (by linarith)
  have hA_gt : 2 < A := by dsimp only [A]; linarith
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith)
  have hK_gt : 1 < K := by dsimp only [K]; linarith
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hzero : ∀ i ∈ Finset.Ico 16 N,
        (if δ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < (0 : ℝ) ∧
            (0 : ℝ) ≤ Real.sqrt (i : ℝ)
          then (0 : ℝ) / Real.sqrt ((i : ℝ) * Real.log (Real.log (i : ℝ))) else 0) = 0 := by
      intro i _; simp
    rw [Finset.sum_eq_zero hzero]
    positivity
  · let u : ℝ := max (x ^ 2) 16
    have hu16 : 16 ≤ u := le_max_right _ _
    have hu_x2 : x ^ 2 ≤ u := le_max_left _ _
    have hlog_u : 1 < Real.log u := one_lt_log_of_three_le (by linarith)
    have hll_u : 1 < Real.log (Real.log u) := one_lt_log_log_of_sixteen_le_real hu16
    let M : ℝ := (K / δ ^ 2) * x ^ 2 * Real.log (Real.log u)
    have hM_nn : 0 ≤ M := by positivity
    let S : Finset ℕ := (Finset.Ico 16 N).filter fun i ↦
      δ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < x ∧ x ≤ Real.sqrt (i : ℝ)
    have hS_sub : S ⊆ Finset.Icc 1 (Nat.floor M) := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi
      obtain ⟨⟨hi16, _⟩, hlt, _⟩ := hi
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have hll_i : 1 < Real.log (Real.log (i : ℝ)) := one_lt_log_log_of_sixteen_le hi16
      have hlog_i_pos : 0 < Real.log (i : ℝ) :=
        lt_trans zero_lt_one (one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ i)))
      have hlog_le_2sqrt : Real.log (i : ℝ) ≤ 2 * Real.sqrt (i : ℝ) := by
        have hsq : Real.log (i : ℝ) = 2 * Real.log (Real.sqrt (i : ℝ)) := by
          rw [Real.log_sqrt hi_pos.le]; ring
        have h1 : Real.log (Real.sqrt (i : ℝ)) ≤ Real.sqrt (i : ℝ) :=
          (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hi_pos)).trans (by linarith)
        linarith
      have hll_le_2sqrt : Real.log (Real.log (i : ℝ)) ≤ 2 * Real.sqrt (i : ℝ) :=
        ((Real.log_le_sub_one_of_pos hlog_i_pos).trans (by linarith)).trans hlog_le_2sqrt
      have hsq_lt : δ ^ 2 * ((i : ℝ) / Real.log (Real.log (i : ℝ))) < x ^ 2 := by
        have hsq1 : (δ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ)))) ^ 2 < x ^ 2 :=
          pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
        rw [mul_pow, Real.sq_sqrt (div_nonneg hi_pos.le (by linarith))] at hsq1
        exact hsq1
      have hi_lt_ll : (i : ℝ) < (x ^ 2 / δ ^ 2) * Real.log (Real.log (i : ℝ)) := by
        have h1 : δ ^ 2 * (i : ℝ) < x ^ 2 * Real.log (Real.log (i : ℝ)) := by
          have := (mul_lt_mul_iff_of_pos_right (by linarith : 0 < Real.log (Real.log (i : ℝ)))).mpr
            hsq_lt
          rwa [mul_div_assoc', div_mul_cancel₀ _ (by linarith)] at this
        rw [div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hδ0 2)]
        linarith
      have hsqrt_lt : Real.sqrt (i : ℝ) < 2 * u / δ ^ 2 := by
        have h1 : Real.sqrt (i : ℝ) ^ 2 < (x ^ 2 / δ ^ 2) * (2 * Real.sqrt (i : ℝ)) := by
          rw [Real.sq_sqrt hi_pos.le]
          exact hi_lt_ll.trans_le (mul_le_mul_of_nonneg_left hll_le_2sqrt (by positivity))
        have h2 : Real.sqrt (i : ℝ) < 2 * x ^ 2 / δ ^ 2 := by
          have hpos := Real.sqrt_pos.mpr hi_pos
          have hmul : Real.sqrt (i : ℝ) * Real.sqrt (i : ℝ) <
              (2 * x ^ 2 / δ ^ 2) * Real.sqrt (i : ℝ) := by
            have hsq' : Real.sqrt (i : ℝ) ^ 2 = Real.sqrt (i : ℝ) * Real.sqrt (i : ℝ) := sq _
            have hrhs : x ^ 2 / δ ^ 2 * (2 * Real.sqrt (i : ℝ)) =
                (2 * x ^ 2 / δ ^ 2) * Real.sqrt (i : ℝ) := by ring
            linarith
          exact lt_of_mul_lt_mul_right hmul hpos.le
        exact h2.trans_le (div_le_div_of_nonneg_right (by linarith) (sq_nonneg δ))
      have hi_lt_u2 : (i : ℝ) < (4 / δ ^ 4) * u ^ 2 := by
        have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rw [Real.sq_sqrt hi_pos.le] at hsq
        convert hsq using 1
        ring
      have hlog_i_le : Real.log (i : ℝ) ≤ A * Real.log u := by
        have h1 : Real.log (i : ℝ) ≤ Real.log ((4 / δ ^ 4) * u ^ 2) :=
          Real.log_le_log hi_pos hi_lt_u2.le
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
        dsimp only [A]
        nlinarith
      have hll_i_le : Real.log (Real.log (i : ℝ)) ≤ K * Real.log (Real.log u) := by
        have h1 : Real.log (Real.log (i : ℝ)) ≤ Real.log (A * Real.log u) :=
          Real.log_le_log hlog_i_pos hlog_i_le
        rw [Real.log_mul (by linarith) (by linarith)] at h1
        dsimp only [K]
        nlinarith
      have hi_le_M : (i : ℝ) ≤ M := by
        dsimp only [M]
        have h1 := hi_lt_ll.le.trans (mul_le_mul_of_nonneg_left hll_i_le (by positivity))
        exact h1.trans_eq (by ring)
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hi_le_M⟩
    calc
      ∑ i ∈ Finset.Ico 16 N,
          (if δ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ))) < x ∧ x ≤ Real.sqrt (i : ℝ)
            then x / Real.sqrt ((i : ℝ) * Real.log (Real.log (i : ℝ))) else 0)
        = ∑ i ∈ S, x / Real.sqrt ((i : ℝ) * Real.log (Real.log (i : ℝ))) := by
            rw [Finset.sum_filter]
      _ ≤ ∑ i ∈ S, (x / Real.sqrt (Real.log (Real.log u))) * (Real.sqrt (i : ℝ))⁻¹ := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi
            obtain ⟨⟨hi16, _⟩, _, hle⟩ := hi
            have hu_le_i : u ≤ (i : ℝ) := by
              refine max_le ?_ (by exact_mod_cast hi16)
              have := pow_le_pow_left₀ hx_pos.le hle 2
              rwa [Real.sq_sqrt (Nat.cast_nonneg i)] at this
            have hll_le : Real.log (Real.log u) ≤ Real.log (Real.log (i : ℝ)) :=
              log_log_mono_of_three_le (by linarith) hu_le_i
            have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
            calc
              x / Real.sqrt ((i : ℝ) * Real.log (Real.log (i : ℝ)))
                = x / (Real.sqrt (i : ℝ) * Real.sqrt (Real.log (Real.log (i : ℝ)))) := by
                    rw [Real.sqrt_mul hi_pos.le]
              _ ≤ x / (Real.sqrt (i : ℝ) * Real.sqrt (Real.log (Real.log u))) :=
                    div_le_div_of_nonneg_left hx_pos.le
                      (mul_pos (Real.sqrt_pos.mpr hi_pos) (Real.sqrt_pos.mpr (by linarith)))
                      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hll_le) (Real.sqrt_nonneg _))
              _ = (x / Real.sqrt (Real.log (Real.log u))) * (Real.sqrt (i : ℝ))⁻¹ := by
                    ring
      _ = (x / Real.sqrt (Real.log (Real.log u))) * ∑ i ∈ S, (Real.sqrt (i : ℝ))⁻¹ := by
            rw [Finset.mul_sum]
      _ ≤ (x / Real.sqrt (Real.log (Real.log u))) *
            ∑ i ∈ Finset.Icc 1 (Nat.floor M), (Real.sqrt (i : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity
      _ ≤ (x / Real.sqrt (Real.log (Real.log u))) * (2 * Real.sqrt (Nat.floor M : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le _) (by positivity)
      _ ≤ (x / Real.sqrt (Real.log (Real.log u))) * (2 * Real.sqrt M) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hM_nn)) (by norm_num)
      _ = (2 * Real.sqrt K / δ) * x ^ 2 := by
            have hsqrtM : Real.sqrt M =
                (Real.sqrt K / δ) * x * Real.sqrt (Real.log (Real.log u)) := by
              dsimp only [M]
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                Real.sqrt_div (by linarith), Real.sqrt_sq hδ0.le, Real.sqrt_sq hx_pos.le]
            rw [hsqrtM]
            have hll_pos : 0 < Real.sqrt (Real.log (Real.log u)) :=
              Real.sqrt_pos.mpr (by linarith)
            field_simp [hll_pos.ne', hδ0.ne']

private lemma tendsto_sum_Ico_div_of_summable_div {u b : ℕ → ℝ} {N₀ : ℕ}
    (hu : ∀ i, 0 ≤ u i) (hb_pos : ∀ i ≥ N₀, 0 < b i)
    (hb_mono : ∀ ⦃i j⦄, N₀ ≤ i → i ≤ j → b i ≤ b j)
    (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun i ↦ u (i + N₀) / b (i + N₀))) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Ico N₀ n, u i) / b n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h_tsum : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k, u (i + N₀) / b (i + N₀))
      atTop (𝓝 (∑' i, u (i + N₀) / b (i + N₀))) := hsum.hasSum.tendsto_sum_nat
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp h_tsum.cauchySeq (ε / 2) (by positivity)
  let C : ℝ := ∑ i ∈ Finset.Ico N₀ (M + N₀), u i
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hu i
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hb_top.eventually_ge_atTop (2 * (C + 1) / ε))
  refine ⟨max (M + N₀) N₁, fun n hn ↦ ?_⟩
  have hnM : M + N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_right _ _).trans hn
  have hbn_pos : 0 < b n := hb_pos n (by omega)
  have hsplit : ∑ i ∈ Finset.Ico N₀ n, u i = C + ∑ i ∈ Finset.Ico (M + N₀) n, u i := by
    dsimp only [C]
    exact (Finset.sum_Ico_consecutive u (by omega : N₀ ≤ M + N₀) hnM).symm
  have htail_le : (∑ i ∈ Finset.Ico (M + N₀) n, u i) / b n ≤
      ∑ i ∈ Finset.Ico (M + N₀) n, u i / b i := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_ge : M + N₀ ≤ i := (Finset.mem_Ico.mp hi).1
    have hi_le : i ≤ n := (Finset.mem_Ico.mp hi).2.le
    exact div_le_div_of_nonneg_left (hu i) (hb_pos i (by omega)) (hb_mono (by omega) hi_le)
  have htail_eq : ∑ i ∈ Finset.Ico (M + N₀) n, u i / b i =
      (∑ j ∈ Finset.range (n - N₀), u (j + N₀) / b (j + N₀)) -
        (∑ j ∈ Finset.range M, u (j + N₀) / b (j + N₀)) := by
    have h1 := Finset.sum_Ico_eq_sub (fun j ↦ u (j + N₀) / b (j + N₀))
      (show M ≤ n - N₀ by omega)
    rw [← h1]
    refine Finset.sum_bij (fun i _ ↦ i - N₀) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro j hj; refine ⟨j + N₀, ?_, by omega⟩; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi; rw [Nat.sub_add_cancel (by omega)]
  have htail_lt : ∑ i ∈ Finset.Ico (M + N₀) n, u i / b i < ε / 2 := by
    rw [htail_eq]
    have hdist := hM (n - N₀) (by omega) M le_rfl
    rw [Real.dist_eq] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hC_lt : C / b n < ε / 2 := by
    have hbn_ge : 2 * (C + 1) / ε ≤ b n := hN₁ n hn1
    have h1 : C < (ε / 2) * b n := by
      have : C + 1 ≤ (ε / 2) * b n := by
        have := mul_le_mul_of_nonneg_left hbn_ge (by positivity : 0 ≤ ε / 2)
        have heq : ε / 2 * (2 * (C + 1) / ε) = C + 1 := by field_simp [hε.ne']
        linarith
      linarith
    exact (div_lt_iff₀ hbn_pos).mpr h1
  have h_nn : 0 ≤ (∑ i ∈ Finset.Ico N₀ n, u i) / b n :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ hu i) hbn_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nn, hsplit, add_div]
  linarith

end DeterministicHelpers

/-! ### 2. Varying-bound core upper LIL -/

section UpperLIL

private lemma ae_eventually_abs_sum_range_le_of_varying_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0) {σ δ ε : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hε : 0 < ε)
    (hvar : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ σ ^ 2)
    (hbd : ∀ N ≥ 16, ∀ i < N, ∀ᵐ ω ∂μ,
      |Y i ω| ≤ 2 * δ * Real.sqrt ((N : ℝ) / Real.log (Real.log (N : ℝ))))
    (hδ_small : 2 * Real.sqrt 2 * (1 + min (ε / 10) (1 / 10)) * δ ≤
      3 * min (ε / 10) (1 / 10) * σ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, Y i ω| ≤
        (1 + ε) * Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let η : ℝ := min (ε / 10) (1 / 10)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_tenth : η ≤ 1 / 10 := min_le_right _ _
  have hη_le_eps : η ≤ ε / 10 := min_le_left _ _
  let r : ℝ := 1 + η
  have hr : 1 < r := by linarith
  have hlog_r_pos : 0 < Real.log r := Real.log_pos hr
  let nSeq : ℕ → ℕ := fun k ↦ Nat.ceil (r ^ k)
  have hn_mono : Monotone nSeq := fun _ _ hkl ↦ Nat.ceil_mono (pow_le_pow_right₀ hr.le hkl)
  have hn_pos : ∀ k, 1 ≤ nSeq k := fun k ↦ Nat.ceil_pos.mpr (pow_pos (by linarith) k)
  have hn_cast_top : Tendsto (fun k ↦ (nSeq k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_ceil (r ^ k)) (tendsto_pow_atTop_atTop_of_one_lt hr)
  have hn_top : Tendsto nSeq atTop atTop := tendsto_natCast_atTop_iff.mp hn_cast_top
  let α : ℕ → ℝ := fun k ↦ 2 * σ * Real.sqrt (nSeq k : ℝ)
  let β : ℕ → ℝ := fun k ↦
    (1 + η) * Real.sqrt 2 * σ * Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))
  let E : ℕ → Set Ω := fun k ↦
    {ω : Ω | ∃ j ≤ nSeq k, α k + β k ≤ |∑ i ∈ Finset.range j, Y i ω|}
  have h_ll_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq k : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hn_cast_top
  have h_ll_prev_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq (k - 1) : ℝ))) atTop atTop :=
    h_ll_top.comp (tendsto_sub_atTop_nat 1)
  have h_ev : ∀ᶠ k : ℕ in atTop,
      3 ≤ k ∧ 16 ≤ nSeq (k - 1) ∧ 16 ≤ nSeq k ∧
      1 ≤ η * r ^ k ∧
      Real.log 2 / η ≤ Real.log (Real.log (nSeq (k - 1) : ℝ)) ∧
      2 / η ^ 2 ≤ Real.log (Real.log (nSeq k : ℝ)) := by
    refine (eventually_ge_atTop 3).and <|
      ((hn_top.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop 16).and <|
      (hn_top.eventually_ge_atTop 16).and <|
      (((tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hη_pos).eventually_ge_atTop 1).and <|
      (h_ll_prev_top.eventually_ge_atTop (Real.log 2 / η)).and
      (h_ll_top.eventually_ge_atTop (2 / η ^ 2))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h_ev
  have h_memLp : ∀ i, MemLp (Y i) 2 μ := fun i ↦ by
    let N := max 16 (i + 1)
    exact MemLp.of_bound ((hY i).measurable_mk.aestronglyMeasurable.congr (hY i).ae_eq_mk.symm)
      (2 * δ * Real.sqrt ((N : ℝ) / Real.log (Real.log (N : ℝ))))
      (by simpa [Real.norm_eq_abs] using hbd N (le_max_left _ _) i (by omega))
  have h_E_le : ∀ k ≥ K₀,
      μ.real (E k) ≤ (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + η)) * (k : ℝ) ^ (-(1 + η)) := by
    intro k hk
    obtain ⟨hk3, _, hnk16, _, _, _⟩ := hK₀ k hk
    have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
    have hll_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnk16)
    have hβ_pos : 0 < β k := by dsimp only [β]; positivity
    have h_tail : ∀ j ≤ nSeq k,
        μ.real {ω | α k ≤ ‖∑ i ∈ Finset.Ico j (nSeq k), Y i ω‖} ≤ 1 / 4 := by
      intro j hj
      let s := Finset.Ico j (nSeq k)
      have hsq : Integrable (fun ω ↦ ‖∑ i ∈ s, Y i ω‖ ^ 2) μ := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (memLp_finsetSum s fun i _ ↦ h_memLp i).integrable_sq
      have hortho : ∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ :=
        TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (fun i _ ↦ h_memLp i)
          (fun i _ ↦ hmean i) (fun i _ l _ hil ↦ hind.indepFun hil)
      have hvar_sum : ∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ 2 ∂μ ≤ (nSeq k : ℝ) * σ ^ 2 := by
        rw [hortho]
        calc
          ∑ i ∈ s, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ := by
            simp only [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ _i ∈ s, σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hvar i
          _ = (s.card : ℝ) * σ ^ 2 := by simp
          _ ≤ (nSeq k : ℝ) * σ ^ 2 := by
            gcongr; exact_mod_cast (show s.card ≤ nSeq k by rw [Nat.card_Ico]; omega)
      have hα_pos : 0 < α k := by dsimp only [α]; positivity
      have hα_sq : α k ^ 2 = 4 * (nSeq k : ℝ) * σ ^ 2 := by
        dsimp only [α]; rw [mul_pow, mul_pow, Real.sq_sqrt hnk_pos.le]; ring
      have h_meas := TauCeti.meas_ge_le_integral_norm_sq_div_sq hsq hα_pos
      have h_real : μ.real {ω | α k ≤ ‖∑ i ∈ s, Y i ω‖} ≤
          (∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ 2 ∂μ) / α k ^ 2 := by
        simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦
          sq_nonneg _) (sq_pos_of_pos hα_pos).le)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
          h_meas
      calc
        μ.real {ω | α k ≤ ‖∑ i ∈ s, Y i ω‖}
          ≤ (∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ 2 ∂μ) / α k ^ 2 := h_real
        _ ≤ ((nSeq k : ℝ) * σ ^ 2) / (4 * (nSeq k : ℝ) * σ ^ 2) := by
            rw [hα_sq]; exact div_le_div_of_nonneg_right hvar_sum (by positivity)
        _ = 1 / 4 := by field_simp [hnk_pos.ne', hσ.ne']
    have h_ott : μ.real (E k) ≤
        (4 / 3 : ℝ) * μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), Y i ω|} := by
      have h1 := measureReal_exists_add_le_norm_sum_range_le_of_tail_le hY hind (nSeq k)
        (α := α k) (β := β k) (c := 1 / 4) h_tail
      simp only [Real.norm_eq_abs] at h1
      linarith
    let b_k : ℝ := 2 * δ * Real.sqrt ((nSeq k : ℝ) / Real.log (Real.log (nSeq k : ℝ)))
    have hb_k_pos : 0 < b_k := by dsimp only [b_k]; positivity
    have h_bern : μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), Y i ω|} ≤
        2 * Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b_k * β k / 3))) := by
      let v_k : ℝ := ∑ i ∈ Finset.range (nSeq k), ∫ ω, Y i ω ^ 2 ∂μ
      have hv_nn : 0 ≤ v_k := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      rcases hv_nn.eq_or_lt with hv0 | hv_pos
      · have hzero := TauCeti.ae_sum_eq_zero_of_sum_integral_sq_eq_zero
          (fun i _ ↦ h_memLp i) hv0.symm
        have hnull : μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), Y i ω|} = 0 := by
          rw [measureReal_eq_zero_iff]
          refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero)
          intro heq; rw [Set.mem_ofPred_eq] at hω; rw [heq, abs_zero] at hω; linarith
        rw [hnull]; positivity
      · have hv_le : v_k ≤ (nSeq k : ℝ) * σ ^ 2 := by
          calc
            v_k ≤ ∑ _i ∈ Finset.range (nSeq k), σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hvar i
            _ = (nSeq k : ℝ) * σ ^ 2 := by simp
        have h1 := (hind.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
          (s := Finset.range (nSeq k)) (fun i _ ↦ hY i) (fun i _ ↦ hmean i)
          (fun i hi ↦ hbd (nSeq k) hnk16 i (Finset.mem_range.mp hi)) hb_k_pos hv_pos
            hβ_pos.le).trans
          (mul_le_mul_of_nonneg_left
            (exp_neg_bennettRate_le_exp_neg_bernstein hb_k_pos hv_pos hβ_pos.le) (by norm_num))
        refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h_bβ : b_k * β k / 3 ≤ η * ((nSeq k : ℝ) * σ ^ 2) := by
      have hprod : b_k * β k =
          2 * Real.sqrt 2 * (1 + η) * δ * σ * (nSeq k : ℝ) := by
        dsimp only [b_k, β]
        rw [Real.sqrt_div hnk_pos.le, Real.sqrt_mul hnk_pos.le]
        have hll_sq_pos : 0 < Real.sqrt (Real.log (Real.log (nSeq k : ℝ))) :=
          Real.sqrt_pos.mpr hll_pos
        have hnk_sq : Real.sqrt (nSeq k : ℝ) * Real.sqrt (nSeq k : ℝ) = (nSeq k : ℝ) :=
          Real.mul_self_sqrt hnk_pos.le
        field_simp [hll_sq_pos.ne']
        nlinarith [hnk_sq]
      rw [hprod]
      have := mul_le_mul_of_nonneg_right hδ_small (by positivity : 0 ≤ σ * (nSeq k : ℝ))
      dsimp only [η] at this ⊢
      linarith
    have h_exp_arg : (1 + η) * Real.log (Real.log (nSeq k : ℝ)) ≤
        β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b_k * β k / 3)) := by
      have h_β_sq : β k ^ 2 =
          (1 + η) ^ 2 * 2 * σ ^ 2 * (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) := by
        dsimp only [β]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (mul_nonneg hnk_pos.le hll_pos.le)]
        ring
      calc
        (1 + η) * Real.log (Real.log (nSeq k : ℝ))
          = β k ^ 2 / (2 * (1 + η) * (nSeq k : ℝ) * σ ^ 2) := by
              rw [h_β_sq]; field_simp [hnk_pos.ne', hσ.ne']
        _ ≤ β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b_k * β k / 3)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h_exp_le :
        Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b_k * β k / 3))) ≤
          (Real.log r) ^ (-(1 + η)) * (k : ℝ) ^ (-(1 + η)) := by
      have h_neg : -β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b_k * β k / 3)) ≤
          -(1 + η) * Real.log (Real.log (nSeq k : ℝ)) := by
        rw [neg_div, neg_mul, neg_le_neg_iff]; exact h_exp_arg
      have h_log_nk : (k : ℝ) * Real.log r ≤ Real.log (nSeq k : ℝ) := by
        calc
          (k : ℝ) * Real.log r = Real.log (r ^ k) := (Real.log_pow r k).symm
          _ ≤ Real.log (nSeq k : ℝ) :=
            Real.log_le_log (pow_pos (by linarith) k) (Nat.le_ceil _)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      calc
        Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b_k * β k / 3)))
          ≤ Real.exp (-(1 + η) * Real.log (Real.log (nSeq k : ℝ))) := Real.exp_le_exp.mpr h_neg
        _ = (Real.log (nSeq k : ℝ)) ^ (-(1 + η)) := by
            rw [Real.rpow_def_of_pos (lt_trans zero_lt_one
              (one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq k))))]
            congr 1; ring
        _ ≤ ((k : ℝ) * Real.log r) ^ (-(1 + η)) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hlog_r_pos) h_log_nk (by linarith)
        _ = (Real.log r) ^ (-(1 + η)) * (k : ℝ) ^ (-(1 + η)) := by
            rw [Real.mul_rpow hk_pos.le hlog_r_pos.le, mul_comm]
    calc
      μ.real (E k) ≤ (4 / 3 : ℝ) * μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), Y i ω|} := h_ott
      _ ≤ (4 / 3 : ℝ) * (2 * Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + b_k * β k / 3)))) :=
          mul_le_mul_of_nonneg_left h_bern (by norm_num)
      _ ≤ (4 / 3 : ℝ) * (2 * ((Real.log r) ^ (-(1 + η)) * (k : ℝ) ^ (-(1 + η)))) := by gcongr
      _ = (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + η)) * (k : ℝ) ^ (-(1 + η)) := by ring
  have h_sum_E : Summable (fun k ↦ μ.real (E k)) := by
    have h_p : Summable (fun k : ℕ ↦
        (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + η)) * ((k + K₀ : ℕ) : ℝ) ^ (-(1 + η))) := by
      have hp := ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + η)).comp_injective
        (add_left_injective K₀)).mul_left ((8 / 3 : ℝ) * (Real.log r) ^ (-(1 + η)))
      refine hp.congr fun k ↦ ?_
      simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg (k + K₀))]
    exact (summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ h_E_le (k + K₀) (Nat.le_add_left K₀ k)) h_p)
  have h_ae_notMem : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E k := by
    have h_eq : (fun k ↦ ENNReal.ofReal (μ.real (E k))) = fun k ↦ μ (E k) :=
      funext fun k ↦ ofReal_measureReal
    have h_ne_top : (∑' k, μ (E k)) ≠ ∞ := by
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
    by_contra hle; have := hk_spec.trans (hn_mono (not_lt.mp hle)); omega
  have hk_pred_ge : nSeq (k - 1) < n :=
    lt_of_not_ge (Nat.find_min hex (show k - 1 < k by omega))
  have h_not_in := hK₁ k ((le_max_right K₀ K₁).trans hk_gt.le)
  simp only [E, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h_not_in
  have h_lt : |∑ i ∈ Finset.range n, Y i ω| < α k + β k := h_not_in n hk_spec
  obtain ⟨hk3, hnprev16, hnk16, h_dr, h_ll_log2, h_ll_α⟩ :=
    hK₀ k ((le_max_left K₀ K₁).trans hk_gt.le)
  have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
  have hll_k_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnk16)
  have hll_prev_pos : 0 < Real.log (Real.log (nSeq (k - 1) : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnprev16)
  have h_α_le : α k ≤
      η * Real.sqrt 2 * σ * Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) := by
    have h2_le : 2 ≤ η ^ 2 * Real.log (Real.log (nSeq k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left h_ll_α (sq_nonneg η)
      rwa [mul_div_cancel₀ _ (sq_pos_of_pos hη_pos).ne'] at h1
    refine le_of_sq_le_sq ?_ (by positivity)
    calc
      α k ^ 2 = 2 * σ ^ 2 * (nSeq k : ℝ) * 2 := by
        dsimp only [α]; rw [mul_pow, mul_pow, Real.sq_sqrt hnk_pos.le]; ring
      _ ≤ 2 * σ ^ 2 * (nSeq k : ℝ) * (η ^ 2 * Real.log (Real.log (nSeq k : ℝ))) :=
          mul_le_mul_of_nonneg_left h2_le (by positivity)
      _ = (η * Real.sqrt 2 * σ *
            Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt (mul_nonneg hnk_pos.le hll_k_pos.le)]; ring
  have hnk_le_rk1 : (nSeq k : ℝ) ≤ r ^ (k + 1) := by
    have hnk_lt : (nSeq k : ℝ) < r ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiff : r ^ (k + 1) = r ^ k + η * r ^ k := by rw [pow_succ]; dsimp only [r]; ring
    linarith
  have hnk_le_r2 : (nSeq k : ℝ) ≤ r ^ 2 * (nSeq (k - 1) : ℝ) := by
    calc
      (nSeq k : ℝ) ≤ r ^ (k + 1) := hnk_le_rk1
      _ = r ^ 2 * r ^ (k - 1) := by rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
      _ ≤ r ^ 2 * (nSeq (k - 1) : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hll_le : Real.log (Real.log (nSeq k : ℝ)) ≤ r * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
    have hk_nat : (k + 1 : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have h_log_le : Real.log (nSeq k : ℝ) ≤ 2 * Real.log (nSeq (k - 1) : ℝ) := by
      calc
        Real.log (nSeq k : ℝ) ≤ Real.log (r ^ (k + 1)) := Real.log_le_log hnk_pos hnk_le_rk1
        _ = (k + 1 : ℝ) * Real.log r := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 2 * ((k - 1 : ℕ) : ℝ) * Real.log r :=
            mul_le_mul_of_nonneg_right hk_nat hlog_r_pos.le
        _ = 2 * Real.log (r ^ (k - 1)) := by rw [Real.log_pow]; ring
        _ ≤ 2 * Real.log (nSeq (k - 1) : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.le_ceil _))
              (by norm_num)
    have h_log_prev_pos : 0 < Real.log (nSeq (k - 1) : ℝ) :=
      lt_trans zero_lt_one
        (one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq (k - 1))))
    have h_log2_le : Real.log 2 ≤ η * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left h_ll_log2 hη_pos.le
      rwa [mul_div_cancel₀ _ hη_pos.ne'] at h1
    calc
      Real.log (Real.log (nSeq k : ℝ))
        ≤ Real.log (2 * Real.log (nSeq (k - 1) : ℝ)) :=
          Real.log_le_log (lt_trans zero_lt_one (one_lt_log_of_three_le
            (by exact_mod_cast (by omega : 3 ≤ nSeq k)))) h_log_le
      _ = Real.log 2 + Real.log (Real.log (nSeq (k - 1) : ℝ)) :=
          Real.log_mul (by norm_num) h_log_prev_pos.ne'
      _ ≤ (1 + η) * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by linarith
  have h_sqrt_nk_le :
      Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) ≤
        r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have h_mono_n :
        (nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ)) ≤
          (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      have hn_ge : (nSeq (k - 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_pred_ge.le
      exact mul_le_mul hn_ge
        (log_log_mono_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq (k - 1))) hn_ge)
        hll_prev_pos.le (Nat.cast_nonneg n)
    have h_prod_le :
        (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) ≤
          r ^ 4 * ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      calc
        (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))
          ≤ (r ^ 2 * (nSeq (k - 1) : ℝ)) * (r * Real.log (Real.log (nSeq (k - 1) : ℝ))) :=
            mul_le_mul hnk_le_r2 hll_le hll_k_pos.le (by positivity)
        _ = r ^ 3 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) := by ring
        _ ≤ r ^ 4 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le (by norm_num)) (by positivity)
        _ ≤ r ^ 4 * ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left h_mono_n (by positivity)
    calc
      Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))
        ≤ Real.sqrt ((r ^ 2) ^ 2 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h_factor_le : (1 + 2 * η) * r ^ 2 ≤ 1 + ε := by dsimp only [r]; nlinarith
  calc
    |∑ i ∈ Finset.range n, Y i ω|
      ≤ α k + β k := h_lt.le
    _ ≤ (1 + 2 * η) * Real.sqrt 2 * σ *
          Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) := by
        dsimp only [β] at *; linarith
    _ ≤ (1 + 2 * η) * Real.sqrt 2 * σ *
          (r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left h_sqrt_nk_le (by positivity)
    _ = ((1 + 2 * η) * r ^ 2) *
          (Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by ring
    _ ≤ (1 + ε) * (Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_right h_factor_le (by positivity)
    _ = (1 + ε) * Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring

/-! ### 3. Truncation tail summability helpers -/

private lemma ae_eventually_large_tail_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hmem : MemLp (X 0) 2 μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop, |X i ω| ≤ Real.sqrt (i : ℝ) := by
  let X0 : Ω → ℝ := (hident 0).aemeasurable_fst.mk (X 0)
  have hX0_meas : Measurable X0 := (hident 0).aemeasurable_fst.measurable_mk
  have hX0_ae : X 0 =ᵐ[μ] X0 := (hident 0).aemeasurable_fst.ae_eq_mk
  have hsq_int0 : Integrable (fun ω ↦ X0 ω ^ 2) μ :=
    hmem.integrable_sq.congr (hX0_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hsum_tail : Summable (fun i : ℕ ↦ μ.real {ω | Real.sqrt (i : ℝ) < |X i ω|}) := by
    refine (summable_nat_add_iff 1).mp (summable_of_sum_range_le (fun _ ↦ measureReal_nonneg)
      (c := ∫ ω, X0 ω ^ 2 ∂μ) fun N ↦ ?_)
    have hident_meas : ∀ i : ℕ, μ.real {ω | Real.sqrt (i : ℝ) < |X i ω|} =
        μ.real {ω | Real.sqrt (i : ℝ) < |X0 ω|} := fun i ↦ by
      have hm : MeasurableSet {x : ℝ | Real.sqrt (i : ℝ) < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have h1 := (hident i).measure_mem_eq hm
      have h2 : μ {ω | Real.sqrt (i : ℝ) < |X 0 ω|} = μ {ω | Real.sqrt (i : ℝ) < |X0 ω|} :=
        measure_congr (hX0_ae.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω])
      simp only [measureReal_def, Set.preimage_ofPred_eq] at h1 ⊢
      rw [h1, h2]
    have h_m : ∀ i : ℕ, MeasurableSet {ω | Real.sqrt (i : ℝ) < |X0 ω|} := fun i ↦
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hX0_meas)
    have h_int_ind : ∀ i : ℕ,
        Integrable ({ω' | Real.sqrt (i : ℝ) < |X0 ω'|}.indicator (1 : Ω → ℝ)) μ := fun i ↦
      (integrable_const (1 : ℝ)).indicator (h_m i)
    have h_eq : ∑ i ∈ Finset.range N, μ.real {ω | Real.sqrt ((i + 1 : ℕ) : ℝ) < |X (i + 1) ω|} =
        ∫ ω, (∑ i ∈ Finset.range N,
          ({ω' | Real.sqrt ((i + 1 : ℕ) : ℝ) < |X0 ω'|}.indicator (1 : Ω → ℝ) ω)) ∂μ := by
      rw [integral_finsetSum (Finset.range N) (fun i _ ↦ h_int_ind (i + 1))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hident_meas (i + 1), integral_indicator_one (h_m (i + 1))]
    rw [h_eq]
    refine integral_mono (integrable_finsetSum _ fun i _ ↦ h_int_ind (i + 1)) hsq_int0 fun ω ↦ ?_
    let S := (Finset.range N).filter fun i ↦ Real.sqrt ((i + 1 : ℕ) : ℝ) < |X0 ω|
    have h1 : (∑ i ∈ Finset.range N,
        ({ω' | Real.sqrt ((i + 1 : ℕ) : ℝ) < |X0 ω'|}.indicator (1 : Ω → ℝ) ω)) =
        (S.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : Real.sqrt ((i + 1 : ℕ) : ℝ) < |X0 ω|
      · rw [Set.indicator_of_mem h, Pi.one_apply, ite_eq_left_iff.mpr fun nh ↦ absurd h nh]
      · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    rw [h1]
    have hS_sub : S ⊆ Finset.range (Nat.floor (X0 ω ^ 2)) := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_range] at hi ⊢
      have hsq : ((i + 1 : ℕ) : ℝ) < X0 ω ^ 2 := by
        have hlt := pow_lt_pow_left₀ hi.2 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rw [Real.sq_sqrt (Nat.cast_nonneg (i + 1)), sq_abs] at hlt
        exact hlt
      have hle : i + 1 ≤ Nat.floor (X0 ω ^ 2) := Nat.le_floor hsq.le
      omega
    calc
      (S.card : ℝ) ≤ ((Finset.range (Nat.floor (X0 ω ^ 2))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hS_sub
      _ = (Nat.floor (X0 ω ^ 2) : ℝ) := by simp
      _ ≤ X0 ω ^ 2 := Nat.floor_le (sq_nonneg _)
  have h_eq : (fun i : ℕ ↦ ENNReal.ofReal (μ.real {ω | Real.sqrt (i : ℝ) < |X i ω|})) =
      fun i : ℕ ↦ μ {ω | Real.sqrt (i : ℝ) < |X i ω|} := funext fun _ ↦ ofReal_measureReal
  have h_ne_top : (∑' i : ℕ, μ {ω | Real.sqrt (i : ℝ) < |X i ω|}) ≠ ∞ := by
    simpa only [h_eq] using hsum_tail.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem h_ne_top] with ω hω
  exact hω.mono fun i hi ↦ not_lt.mp hi

private lemma summable_large_tail_exp_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hmem : MemLp (X 0) 2 μ) :
    Summable (fun k : ℕ ↦
      (∫ ω, (if Real.sqrt ((k + 16 : ℕ) : ℝ) < |X (k + 16) ω| then |X (k + 16) ω| else 0) ∂μ) /
        Real.sqrt (((k + 16 : ℕ) : ℝ) * Real.log (Real.log ((k + 16 : ℕ) : ℝ)))) := by
  let scale : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hscale_pos : ∀ i ≥ 16, 0 < scale i := fun i hi ↦
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
      (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hi)))
  let g : ℕ → ℝ → ℝ := fun i x ↦ if Real.sqrt (i : ℝ) < |x| then |x| else 0
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    continuous_abs.measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_const
  have hg_int : ∀ i, Integrable (fun ω ↦ g i (X 0 ω) / scale i) μ := fun i ↦
    ((hmem.integrable one_le_two).abs.mono
      ((hg_meas i).comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [g, Real.norm_eq_abs, Function.comp_apply]; split_ifs <;> simp)).div_const _
  refine summable_of_sum_range_le
    (fun k ↦ div_nonneg (integral_nonneg fun ω ↦ by split_ifs <;> positivity)
      (hscale_pos _ (by omega)).le) (c := 2 * ∫ ω, X 0 ω ^ 2 ∂μ) fun N ↦ ?_
  have h_eq : ∑ k ∈ Finset.range N,
      (∫ ω, g (k + 16) (X (k + 16) ω) ∂μ) / scale (k + 16) =
      ∫ ω, (∑ k ∈ Finset.range N, g (k + 16) (X 0 ω) / scale (k + 16)) ∂μ := by
    rw [integral_finsetSum (Finset.range N) (fun k _ ↦ hg_int (k + 16))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hident_k := ((hident (k + 16)).comp (hg_meas (k + 16))).integral_eq
    rw [integral_div]
    exact congrArg (· / scale (k + 16)) hident_k
  rw [h_eq]
  calc
    ∫ ω, (∑ k ∈ Finset.range N, g (k + 16) (X 0 ω) / scale (k + 16)) ∂μ
      ≤ ∫ ω, 2 * X 0 ω ^ 2 ∂μ := by
        refine integral_mono (integrable_finsetSum _ fun k _ ↦ hg_int (k + 16))
          (hmem.integrable_sq.const_mul 2) fun ω ↦ ?_
        let x := |X 0 ω|
        have hx_nn : 0 ≤ x := abs_nonneg _
        let S : Finset ℕ := (Finset.Ico 16 (N + 16)).filter fun i ↦ Real.sqrt (i : ℝ) < x
        have hS_sub : S ⊆ Finset.Icc 1 (Nat.floor (x ^ 2)) := by
          intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_Ico] at hi
          have hsq : (i : ℝ) < x ^ 2 := by
            have hlt := pow_lt_pow_left₀ hi.2 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (Nat.cast_nonneg i)] at hlt
          exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hsq.le⟩
        have h_reindex : ∑ k ∈ Finset.range N, g (k + 16) (X 0 ω) / scale (k + 16) =
            ∑ i ∈ S, x / scale i := by
          rw [Finset.sum_filter]
          refine Finset.sum_bij (fun k _ ↦ k + 16) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
          · intro k₁ _ k₂ _ h; omega
          · intro i hi
            simp only [Finset.mem_Ico] at hi
            refine ⟨i - 16, ?_, by omega⟩
            simp only [Finset.mem_range]; omega
          · intro k _; dsimp only [g, x]; split_ifs <;> simp
        rw [h_reindex]
        calc
          ∑ i ∈ S, x / scale i
            ≤ ∑ i ∈ S, x * (Real.sqrt (i : ℝ))⁻¹ := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi16 : 16 ≤ i := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
              rw [div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr
                (Nat.cast_pos.mpr (by omega))) ?_) hx_nn
              exact Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg i)
                (one_lt_log_log_of_sixteen_le hi16).le)
          _ = x * ∑ i ∈ S, (Real.sqrt (i : ℝ))⁻¹ := by rw [Finset.mul_sum]
          _ ≤ x * ∑ i ∈ Finset.Icc 1 (Nat.floor (x ^ 2)), (Real.sqrt (i : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hS_sub
                fun _ _ _ ↦ by positivity) hx_nn
          _ ≤ x * (2 * Real.sqrt (Nat.floor (x ^ 2) : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le _) hx_nn
          _ ≤ x * (2 * Real.sqrt (x ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.sqrt_le_sqrt (Nat.floor_le (sq_nonneg x))) (by norm_num)) hx_nn
          _ = 2 * X 0 ω ^ 2 := by
              rw [Real.sqrt_sq hx_nn]; dsimp only [x]
              have hsq : |X 0 ω| ^ 2 = X 0 ω ^ 2 := sq_abs _
              nlinarith
    _ = 2 * ∫ ω, X 0 ω ^ 2 ∂μ := integral_const_mul 2 _

private lemma summable_middle_trunc_exp_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hmem : MemLp (X 0) 2 μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Summable (fun k : ℕ ↦
      (∫ ω, (if δ * Real.sqrt (((k + 16 : ℕ) : ℝ) / Real.log (Real.log ((k + 16 : ℕ) : ℝ))) <
          |X (k + 16) ω| ∧ |X (k + 16) ω| ≤ Real.sqrt ((k + 16 : ℕ) : ℝ)
        then |X (k + 16) ω| else 0) ∂μ) /
        Real.sqrt (((k + 16 : ℕ) : ℝ) * Real.log (Real.log ((k + 16 : ℕ) : ℝ)))) := by
  let scale : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hscale_pos : ∀ i ≥ 16, 0 < scale i := fun i hi ↦
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
      (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hi)))
  let a : ℕ → ℝ := fun i ↦ δ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ)))
  let g : ℕ → ℝ → ℝ := fun i x ↦ if a i < |x| ∧ |x| ≤ Real.sqrt (i : ℝ) then |x| else 0
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    continuous_abs.measurable.ite
      ((measurableSet_lt measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const))
      measurable_const
  have hg_int : ∀ i, Integrable (fun ω ↦ g i (X 0 ω) / scale i) μ := fun i ↦
    ((hmem.integrable one_le_two).abs.mono
      ((hg_meas i).comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [g, Real.norm_eq_abs, Function.comp_apply]; split_ifs <;> simp)).div_const _
  let Cδ : ℝ := 2 * Real.sqrt (Real.log (Real.log (4 / δ ^ 4) + 2) + 1) / δ
  refine summable_of_sum_range_le
    (fun k ↦ div_nonneg (integral_nonneg fun ω ↦ by split_ifs <;> positivity)
      (hscale_pos _ (by omega)).le) (c := Cδ * ∫ ω, X 0 ω ^ 2 ∂μ) fun N ↦ ?_
  have h_eq : ∑ k ∈ Finset.range N,
      (∫ ω, g (k + 16) (X (k + 16) ω) ∂μ) / scale (k + 16) =
      ∫ ω, (∑ k ∈ Finset.range N, g (k + 16) (X 0 ω) / scale (k + 16)) ∂μ := by
    rw [integral_finsetSum (Finset.range N) (fun k _ ↦ hg_int (k + 16))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hident_k := ((hident (k + 16)).comp (hg_meas (k + 16))).integral_eq
    rw [integral_div]
    exact congrArg (· / scale (k + 16)) hident_k
  rw [h_eq]
  calc
    ∫ ω, (∑ k ∈ Finset.range N, g (k + 16) (X 0 ω) / scale (k + 16)) ∂μ
      ≤ ∫ ω, Cδ * X 0 ω ^ 2 ∂μ := by
        refine integral_mono (integrable_finsetSum _ fun k _ ↦ hg_int (k + 16))
          (hmem.integrable_sq.const_mul Cδ) fun ω ↦ ?_
        have h_reindex : ∑ k ∈ Finset.range N, g (k + 16) (X 0 ω) / scale (k + 16) =
            ∑ i ∈ Finset.Ico 16 (N + 16),
              (if a i < |X 0 ω| ∧ |X 0 ω| ≤ Real.sqrt (i : ℝ)
                then |X 0 ω| / scale i else 0) := by
          refine Finset.sum_bij (fun k _ ↦ k + 16) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
          · intro k₁ _ k₂ _ h; omega
          · intro i hi
            simp only [Finset.mem_Ico] at hi
            refine ⟨i - 16, ?_, by omega⟩
            simp only [Finset.mem_range]; omega
          · intro k _; dsimp only [g]; split_ifs <;> simp
        rw [h_reindex]
        simpa only [sq_abs] using sum_middle_trunc_le hδ0 hδ1 |X 0 ω| (abs_nonneg _) (N + 16)
    _ = Cδ * ∫ ω, X 0 ω ^ 2 ∂μ := integral_const_mul Cδ _

private lemma ae_summable_of_summable_integral_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → Ω → ℝ}
    (hF_nn : ∀ k ω, 0 ≤ F k ω) (hF_int : ∀ k, Integrable (F k) μ)
    (hF_sum : Summable (fun k : ℕ ↦ ∫ ω, F k ω ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ F k ω) := by
  have hF_aem : ∀ k : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal (F k ω)) μ := fun k ↦
    (hF_int k).aemeasurable.ennreal_ofReal
  have h_lint : (∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (F k ω) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hF_aem]
    have h_eq : (fun k : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (F k ω) ∂μ) =
        fun k : ℕ ↦ ENNReal.ofReal (∫ ω, F k ω ∂μ) := by
      ext k
      exact (ofReal_integral_eq_lintegral_ofReal (hF_int k) (ae_of_all _ (hF_nn k))).symm
    rw [h_eq]
    exact hF_sum.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hF_aem) h_lint] with ω hω
  refine summable_of_sum_range_le (fun k ↦ hF_nn k ω)
    (c := (∑' k : ℕ, ENNReal.ofReal (F k ω)).toReal) fun N ↦ ?_
  have hnn : 0 ≤ ∑ k ∈ Finset.range N, F k ω := Finset.sum_nonneg fun k _ ↦ hF_nn k ω
  have hle : ENNReal.ofReal (∑ k ∈ Finset.range N, F k ω) ≤
      ∑' k : ℕ, ENNReal.ofReal (F k ω) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hF_nn k ω]
    exact sum_le_tsum (Finset.range N)
  rw [← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono hω.ne hle

private lemma ae_eventually_abs_sum_range_le_of_decomp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y Z W : ℕ → Ω → ℝ} {v σ ε : ℝ}
    (hv_nn : 0 ≤ v) (hσ_pos : 0 < σ) (hσ_def : σ = Real.sqrt v) (hε : 0 < ε)
    (hY16 : ∀ ω, ∑ i ∈ Finset.range 16, Y i ω = 0)
    (hdecomp : ∀ i ≥ 16, ∀ ω,
      X i ω = Y i ω + (Z i ω - ∫ ω', Z i ω' ∂μ) + (W i ω - ∫ ω', W i ω' ∂μ))
    (hY_lil : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, Y i ω| ≤
        (1 + ε / 2) * Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
    (hW_zero : ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop, W i ω = 0)
    (hZ_ae_sum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
      |Z (k + 16) ω| / Real.sqrt (((k + 16 : ℕ) : ℝ) * Real.log (Real.log ((k + 16 : ℕ) : ℝ)))))
    (hEZ_sum : Summable (fun k : ℕ ↦
      (∫ ω, |Z (k + 16) ω| ∂μ) /
        Real.sqrt (((k + 16 : ℕ) : ℝ) * Real.log (Real.log ((k + 16 : ℕ) : ℝ)))))
    (hEW_sum : Summable (fun k : ℕ ↦
      (∫ ω, |W (k + 16) ω| ∂μ) /
        Real.sqrt (((k + 16 : ℕ) : ℝ) * Real.log (Real.log ((k + 16 : ℕ) : ℝ))))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        (1 + ε) * Real.sqrt (2 * v * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let scale : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hscale_pos : ∀ i ≥ 16, 0 < scale i := fun i hi ↦
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
      (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hi)))
  have hscale_mono : ∀ ⦃i j⦄, 16 ≤ i → i ≤ j → scale i ≤ scale j := fun i j hi hij ↦
    Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hij)
      (log_log_mono_of_three_le (by exact_mod_cast (by omega : 3 ≤ i)) (by exact_mod_cast hij))
      (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hi)).le (Nat.cast_nonneg j))
  have hscale_top : Tendsto scale atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 16] with n hn
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg n)
      (one_lt_log_log_of_sixteen_le hn).le)
  have hEW_tendsto : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Ico 16 n, ∫ ω, |W i ω| ∂μ) / scale n)
      atTop (𝓝 0) :=
    tendsto_sum_Ico_div_of_summable_div (u := fun i ↦ ∫ ω, |W i ω| ∂μ) (b := scale) (N₀ := 16)
      (fun i ↦ integral_nonneg fun _ ↦ abs_nonneg _) hscale_pos hscale_mono hscale_top hEW_sum
  have hEZ_tendsto : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Ico 16 n, ∫ ω, |Z i ω| ∂μ) / scale n)
      atTop (𝓝 0) :=
    tendsto_sum_Ico_div_of_summable_div (u := fun i ↦ ∫ ω, |Z i ω| ∂μ) (b := scale) (N₀ := 16)
      (fun i ↦ integral_nonneg fun _ ↦ abs_nonneg _) hscale_pos hscale_mono hscale_top hEZ_sum
  let γ : ℝ := (ε / 2) * Real.sqrt 2 * σ / 4
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨N_EZ, hN_EZ⟩ := eventually_atTop.mp (hEZ_tendsto.eventually (Iic_mem_nhds hγ_pos))
  obtain ⟨N_EW, hN_EW⟩ := eventually_atTop.mp (hEW_tendsto.eventually (Iic_mem_nhds hγ_pos))
  filter_upwards [hY_lil, hW_zero, hZ_ae_sum] with ω hY_ev hW_ev hZ_sum
  have hZ_tendsto : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Ico 16 n, |Z i ω|) / scale n)
      atTop (𝓝 0) :=
    tendsto_sum_Ico_div_of_summable_div (u := fun i ↦ |Z i ω|) (b := scale) (N₀ := 16)
      (fun i ↦ abs_nonneg _) hscale_pos hscale_mono hscale_top hZ_sum
  obtain ⟨M_W, hM_W⟩ := eventually_atTop.mp hW_ev
  have hW_const : ∀ n ≥ max 16 M_W,
      ∑ i ∈ Finset.Ico 16 n, |W i ω| ≤ ∑ i ∈ Finset.Ico 16 (max 16 M_W), |W i ω| := fun n hn ↦ by
    rw [← Finset.sum_Ico_consecutive (fun i ↦ |W i ω|) (le_max_left 16 M_W) hn]
    have hzero : ∑ i ∈ Finset.Ico (max 16 M_W) n, |W i ω| = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hM_W i ((le_max_right 16 M_W).trans (Finset.mem_Ico.mp hi).1), abs_zero]
    linarith
  let C_init : ℝ := |∑ i ∈ Finset.range 16, X i ω| +
    ∑ i ∈ Finset.Ico 16 (max 16 M_W), |W i ω|
  have h_init_tendsto : Tendsto (fun n : ℕ ↦ C_init / scale n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale_top
  obtain ⟨N_Y, hN_Y⟩ := eventually_atTop.mp hY_ev
  obtain ⟨N_init, hN_init⟩ := eventually_atTop.mp (h_init_tendsto.eventually (Iic_mem_nhds hγ_pos))
  obtain ⟨N_Z, hN_Z⟩ := eventually_atTop.mp (hZ_tendsto.eventually (Iic_mem_nhds hγ_pos))
  rw [eventually_atTop]
  refine ⟨max (max (max N_Y (max 16 M_W)) (max N_init N_Z)) (max N_EZ N_EW), fun n hn ↦ ?_⟩
  have hn_Y : N_Y ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hn
  have hn16 : max 16 M_W ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hn
  have hn_init : N_init ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    ((le_max_left _ _).trans hn)
  have hn_Z : N_Z ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    ((le_max_left _ _).trans hn)
  have hn_EZ : N_EZ ≤ n := le_trans (le_max_left _ _) ((le_max_right _ _).trans hn)
  have hn_EW : N_EW ≤ n := le_trans (le_max_right _ _) ((le_max_right _ _).trans hn)
  have hn16' : 16 ≤ n := (le_max_left 16 M_W).trans hn16
  have hsc_pos : 0 < scale n := hscale_pos n hn16'
  have h_decomp : ∑ i ∈ Finset.range n, X i ω =
      (∑ i ∈ Finset.range 16, X i ω) + (∑ i ∈ Finset.range n, Y i ω) +
        (∑ i ∈ Finset.Ico 16 n, (Z i ω - ∫ ω', Z i ω' ∂μ)) +
        (∑ i ∈ Finset.Ico 16 n, (W i ω - ∫ ω', W i ω' ∂μ)) := by
    have hYsplit : ∑ i ∈ Finset.range n, Y i ω = ∑ i ∈ Finset.Ico 16 n, Y i ω := by
      have := Finset.sum_Ico_consecutive (fun i ↦ Y i ω) (Nat.zero_le 16) hn16'
      rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico, hY16 ω, zero_add] at this
      exact this.symm
    have hXsplit : ∑ i ∈ Finset.range n, X i ω =
        (∑ i ∈ Finset.range 16, X i ω) + ∑ i ∈ Finset.Ico 16 n, X i ω := by
      have := Finset.sum_Ico_consecutive (fun i ↦ X i ω) (Nat.zero_le 16) hn16'
      simpa only [Finset.range_eq_Ico] using this.symm
    rw [hXsplit, hYsplit, add_assoc, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ (hdecomp i (Finset.mem_Ico.mp hi).1 ω).trans
      (add_assoc _ _ _)
  have hZ_tri : |∑ i ∈ Finset.Ico 16 n, (Z i ω - ∫ ω', Z i ω' ∂μ)| ≤
      (∑ i ∈ Finset.Ico 16 n, |Z i ω|) + ∑ i ∈ Finset.Ico 16 n, ∫ ω', |Z i ω'| ∂μ := by
    calc
      |∑ i ∈ Finset.Ico 16 n, (Z i ω - ∫ ω', Z i ω' ∂μ)|
        ≤ ∑ i ∈ Finset.Ico 16 n, |Z i ω - ∫ ω', Z i ω' ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico 16 n, (|Z i ω| + ∫ ω', |Z i ω'| ∂μ) :=
          Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans
            (add_le_add_right abs_integral_le_integral_abs _)
      _ = (∑ i ∈ Finset.Ico 16 n, |Z i ω|) + ∑ i ∈ Finset.Ico 16 n, ∫ ω', |Z i ω'| ∂μ :=
          Finset.sum_add_distrib
  have hW_tri : |∑ i ∈ Finset.Ico 16 n, (W i ω - ∫ ω', W i ω' ∂μ)| ≤
      (∑ i ∈ Finset.Ico 16 n, |W i ω|) + ∑ i ∈ Finset.Ico 16 n, ∫ ω', |W i ω'| ∂μ := by
    calc
      |∑ i ∈ Finset.Ico 16 n, (W i ω - ∫ ω', W i ω' ∂μ)|
        ≤ ∑ i ∈ Finset.Ico 16 n, |W i ω - ∫ ω', W i ω' ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico 16 n, (|W i ω| + ∫ ω', |W i ω'| ∂μ) :=
          Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans
            (add_le_add_right abs_integral_le_integral_abs _)
      _ = (∑ i ∈ Finset.Ico 16 n, |W i ω|) + ∑ i ∈ Finset.Ico 16 n, ∫ ω', |W i ω'| ∂μ :=
          Finset.sum_add_distrib
  have h_rearr : ∀ a b c d e f : ℝ, ((a + b) + (c + d)) + (e + f) = b + (a + e) + c + d + f :=
    fun _ _ _ _ _ _ ↦ by ring
  have h_abs_le : |∑ i ∈ Finset.range n, X i ω| ≤
      |∑ i ∈ Finset.range n, Y i ω| + C_init +
        (∑ i ∈ Finset.Ico 16 n, |Z i ω|) +
        (∑ i ∈ Finset.Ico 16 n, ∫ ω', |Z i ω'| ∂μ) +
        (∑ i ∈ Finset.Ico 16 n, ∫ ω', |W i ω'| ∂μ) := by
    rw [h_decomp]
    calc
      |(∑ i ∈ Finset.range 16, X i ω) + (∑ i ∈ Finset.range n, Y i ω) +
          (∑ i ∈ Finset.Ico 16 n, (Z i ω - ∫ ω', Z i ω' ∂μ)) +
          (∑ i ∈ Finset.Ico 16 n, (W i ω - ∫ ω', W i ω' ∂μ))|
        ≤ |(∑ i ∈ Finset.range 16, X i ω) + (∑ i ∈ Finset.range n, Y i ω) +
            (∑ i ∈ Finset.Ico 16 n, (Z i ω - ∫ ω', Z i ω' ∂μ))| +
            |∑ i ∈ Finset.Ico 16 n, (W i ω - ∫ ω', W i ω' ∂μ)| := abs_add_le _ _
      _ ≤ (|(∑ i ∈ Finset.range 16, X i ω) + (∑ i ∈ Finset.range n, Y i ω)| +
            |∑ i ∈ Finset.Ico 16 n, (Z i ω - ∫ ω', Z i ω' ∂μ)|) +
            ((∑ i ∈ Finset.Ico 16 n, |W i ω|) +
              ∑ i ∈ Finset.Ico 16 n, ∫ ω', |W i ω'| ∂μ) :=
          add_le_add (abs_add_le _ _) hW_tri
      _ ≤ ((|∑ i ∈ Finset.range 16, X i ω| + |∑ i ∈ Finset.range n, Y i ω|) +
            ((∑ i ∈ Finset.Ico 16 n, |Z i ω|) +
              ∑ i ∈ Finset.Ico 16 n, ∫ ω', |Z i ω'| ∂μ)) +
            ((∑ i ∈ Finset.Ico 16 (max 16 M_W), |W i ω|) +
              ∑ i ∈ Finset.Ico 16 n, ∫ ω', |W i ω'| ∂μ) :=
          add_le_add (add_le_add (abs_add_le _ _) hZ_tri)
            (add_le_add_left (hW_const n hn16) _)
      _ = |∑ i ∈ Finset.range n, Y i ω| + C_init + (∑ i ∈ Finset.Ico 16 n, |Z i ω|) +
            (∑ i ∈ Finset.Ico 16 n, ∫ ω', |Z i ω'| ∂μ) +
            (∑ i ∈ Finset.Ico 16 n, ∫ ω', |W i ω'| ∂μ) :=
          h_rearr _ _ _ _ _ _
  have h1 : C_init ≤ γ * scale n := (div_le_iff₀ hsc_pos).mp (hN_init n hn_init)
  have h2 : ∑ i ∈ Finset.Ico 16 n, |Z i ω| ≤ γ * scale n := (div_le_iff₀ hsc_pos).mp (hN_Z n hn_Z)
  have h3 : ∑ i ∈ Finset.Ico 16 n, ∫ ω', |Z i ω'| ∂μ ≤ γ * scale n :=
    (div_le_iff₀ hsc_pos).mp (hN_EZ n hn_EZ)
  have h4 : ∑ i ∈ Finset.Ico 16 n, ∫ ω', |W i ω'| ∂μ ≤ γ * scale n :=
    (div_le_iff₀ hsc_pos).mp (hN_EW n hn_EW)
  have hsqrt_eq : Real.sqrt (2 * v * (n : ℝ) * Real.log (Real.log (n : ℝ))) =
      Real.sqrt 2 * σ * scale n := by
    rw [hσ_def]; dsimp only [scale]
    have h1' : 2 * v * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
        (2 * v) * ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
    rw [h1', Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  rw [hsqrt_eq]
  have hYn' : |∑ i ∈ Finset.range n, Y i ω| ≤ (1 + ε / 2) * Real.sqrt 2 * σ * scale n :=
    hN_Y n hn_Y
  have h4γ : 4 * (γ * scale n) = (ε / 2) * Real.sqrt 2 * σ * scale n := by dsimp only [γ]; ring
  calc
    |∑ i ∈ Finset.range n, X i ω|
      ≤ |∑ i ∈ Finset.range n, Y i ω| + C_init + (∑ i ∈ Finset.Ico 16 n, |Z i ω|) +
          (∑ i ∈ Finset.Ico 16 n, ∫ ω', |Z i ω'| ∂μ) +
          (∑ i ∈ Finset.Ico 16 n, ∫ ω', |W i ω'| ∂μ) := h_abs_le
    _ ≤ (1 + ε / 2) * Real.sqrt 2 * σ * scale n + γ * scale n + γ * scale n +
          γ * scale n + γ * scale n :=
        add_le_add (add_le_add (add_le_add (add_le_add hYn' h1) h2) h3) h4
    _ = (1 + ε / 2) * Real.sqrt 2 * σ * scale n + 4 * (γ * scale n) := by ring
    _ = (1 + ε / 2) * Real.sqrt 2 * σ * scale n + (ε / 2) * Real.sqrt 2 * σ * scale n := by
        rw [h4γ]
    _ = (1 + ε) * (Real.sqrt 2 * σ * scale n) := by ring

namespace iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Upper Hartman–Wintner law of the iterated logarithm**: for i.i.d. centered real-valued
random variables `(X i)` with finite second moment (`MemLp (X 0) 2 μ`), for every `ε > 0`,
almost surely eventually
`|∑ i ∈ Finset.range n, X i ω| ≤ (1 + ε) * √(2 * E[X_0^2] * n * log (log n))`. -/
theorem ae_eventually_abs_sum_range_le_of_memLp_two
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmem : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        (1 + ε) * Real.sqrt (2 * (∫ ω', X 0 ω' ^ 2 ∂μ) * (n : ℝ) *
          Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let v : ℝ := ∫ ω', X 0 ω' ^ 2 ∂μ
  have hv_nn : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have hmem_all : ∀ i, MemLp (X i) 2 μ := fun i ↦ (hident i).memLp_iff.mpr hmem
  have hint_all : ∀ i, Integrable (X i) μ := fun i ↦ (hmem_all i).integrable one_le_two
  have hmean_all : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦ (hident i).integral_eq.trans hmean
  have hvar_all : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = v := fun i ↦
    ((hident i).comp (measurable_id.pow_const 2)).integral_eq
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have h0 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 := fun i ↦ by
      have hsq : ∫ ω, X i ω ^ 2 ∂μ = 0 := (hvar_all i).trans hv0.symm
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hmem_all i).integrable_sq).1 hsq
      filter_upwards [hae] with ω hω
      simpa using hω
    filter_upwards [ae_all_iff.mpr h0] with ω hω
    exact Eventually.of_forall fun n ↦ by
      rw [Finset.sum_eq_zero fun i _ ↦ hω i, abs_zero]
      positivity
  let σ : ℝ := Real.sqrt v
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv_nn
  let η : ℝ := min ((ε / 2) / 10) (1 / 10)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  let δ : ℝ := min 1 (3 * η * σ / (2 * Real.sqrt 2 * (1 + η)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_small : 2 * Real.sqrt 2 * (1 + η) * δ ≤ 3 * η * σ := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (3 * η * σ / (2 * Real.sqrt 2 * (1 + η))))
      (by positivity : 0 ≤ 2 * Real.sqrt 2 * (1 + η))
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  let a : ℕ → ℝ := fun i ↦ δ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ)))
  let b : ℕ → ℝ := fun i ↦ Real.sqrt (i : ℝ)
  let fT : ℕ → ℝ → ℝ := fun i x ↦ if i < 16 then 0 else if |x| ≤ a i then x else 0
  let fZ : ℕ → ℝ → ℝ := fun i x ↦ if i < 16 then 0 else if a i < |x| ∧ |x| ≤ b i then x else 0
  let fW : ℕ → ℝ → ℝ := fun i x ↦ if i < 16 then 0 else if b i < |x| then x else 0
  have hfT_meas : ∀ i, Measurable (fT i) := fun i ↦ by
    dsimp only [fT]; split_ifs
    · exact measurable_const
    · exact measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const
  have hfZ_meas : ∀ i, Measurable (fZ i) := fun i ↦ by
    dsimp only [fZ]; split_ifs
    · exact measurable_const
    · exact measurable_id.ite ((measurableSet_lt measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const)) measurable_const
  have hfW_meas : ∀ i, Measurable (fW i) := fun i ↦ by
    dsimp only [fW]; split_ifs
    · exact measurable_const
    · exact measurable_id.ite (measurableSet_lt measurable_const continuous_abs.measurable)
        measurable_const
  let T : ℕ → Ω → ℝ := fun i ω ↦ fT i (X i ω)
  let Y : ℕ → Ω → ℝ := fun i ω ↦ T i ω - ∫ ω', T i ω' ∂μ
  let Z : ℕ → Ω → ℝ := fun i ω ↦ fZ i (X i ω)
  let W : ℕ → Ω → ℝ := fun i ω ↦ fW i (X i ω)
  have hT_int : ∀ i, Integrable (T i) μ := fun i ↦
    (hint_all i).mono
      ((hfT_meas i).comp_aemeasurable (hident i).aemeasurable_fst).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp only [T, fT, Real.norm_eq_abs]; split_ifs <;> simp)
  have hZ_int : ∀ i, Integrable (Z i) μ := fun i ↦
    (hint_all i).mono
      ((hfZ_meas i).comp_aemeasurable (hident i).aemeasurable_fst).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp only [Z, fZ, Real.norm_eq_abs]; split_ifs <;> simp)
  have hW_int : ∀ i, Integrable (W i) μ := fun i ↦
    (hint_all i).mono
      ((hfW_meas i).comp_aemeasurable (hident i).aemeasurable_fst).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp only [W, fW, Real.norm_eq_abs]; split_ifs <;> simp)
  have hindY : iIndepFun Y μ :=
    hind.comp (fun i x ↦ fT i x - ∫ ω', T i ω' ∂μ) fun i ↦ (hfT_meas i).sub measurable_const
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦
    ((hfT_meas i).sub measurable_const).comp_aemeasurable (hident i).aemeasurable_fst
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i ↦ by
    dsimp only [Y]; rw [integral_sub (hT_int i) (integrable_const _), integral_const]; simp
  have hY_var : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ σ ^ 2 := fun i ↦ by
    have hT_mem : MemLp (T i) 2 μ :=
      (hmem_all i).mono
        ((hfT_meas i).comp_aemeasurable (hident i).aemeasurable_fst).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by dsimp only [T, fT, Real.norm_eq_abs]; split_ifs <;> simp)
    have h1 : ∫ ω, Y i ω ^ 2 ∂μ = (∫ ω, T i ω ^ 2 ∂μ) - (∫ ω, T i ω ∂μ) ^ 2 := by
      let c := ∫ ω, T i ω ∂μ
      have h_sub_int : Integrable (fun ω ↦ T i ω ^ 2 - 2 * c * T i ω) μ :=
        hT_mem.integrable_sq.sub ((hT_int i).const_mul (2 * c))
      have h_exp : (fun ω ↦ Y i ω ^ 2) = fun ω ↦ (T i ω ^ 2 - 2 * c * T i ω) + c ^ 2 := by
        ext ω; dsimp only [Y, c]; ring
      rw [h_exp, integral_add h_sub_int (integrable_const (c ^ 2)),
        integral_sub hT_mem.integrable_sq ((hT_int i).const_mul (2 * c)),
        integral_const_mul, integral_const]
      simp only [smul_eq_mul, probReal_univ, one_mul]
      dsimp only [c]; ring
    have h2 : ∫ ω, T i ω ^ 2 ∂μ ≤ ∫ ω, X i ω ^ 2 ∂μ :=
      integral_mono hT_mem.integrable_sq (hmem_all i).integrable_sq fun ω ↦ by
        dsimp only [T, fT]; split_ifs <;> simp [sq_nonneg]
    rw [h1, hσ_sq, ← hvar_all i]
    nlinarith [sq_nonneg (∫ ω, T i ω ∂μ)]
  have hY_bd : ∀ N ≥ 16, ∀ i < N, ∀ᵐ ω ∂μ,
      |Y i ω| ≤ 2 * δ * Real.sqrt ((N : ℝ) / Real.log (Real.log (N : ℝ))) := fun N hN i hi ↦ by
    have haN_nn : 0 ≤ a N := by dsimp only [a]; positivity
    have hT_le : ∀ ω, |T i ω| ≤ a N := fun ω ↦ by
      dsimp only [T, fT]
      split_ifs with h1 h2
      · simp [haN_nn]
      · refine h2.trans ?_
        dsimp only [a]
        have hi16 : 16 ≤ i := not_lt.mp h1
        have hmono := monotoneOn_div_log_log (show (16 : ℝ) ≤ (i : ℝ) by exact_mod_cast hi16)
          (show (16 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN) (by exact_mod_cast hi.le)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono) hδ_pos.le
      · simp [haN_nn]
    have hmean_le : |∫ ω', T i ω' ∂μ| ≤ a N := by
      calc
        |∫ ω', T i ω' ∂μ| ≤ ∫ ω', |T i ω'| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ω', a N ∂μ := integral_mono (hT_int i).abs (integrable_const _) hT_le
        _ = a N := by simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
    refine ae_of_all _ fun ω ↦ ?_
    calc
      |Y i ω| ≤ |T i ω| + |∫ ω', T i ω' ∂μ| := abs_sub _ _
      _ ≤ a N + a N := add_le_add (hT_le ω) hmean_le
      _ = 2 * δ * Real.sqrt ((N : ℝ) / Real.log (Real.log (N : ℝ))) := by dsimp only [a]; ring
  have hY_lil := ae_eventually_abs_sum_range_le_of_varying_bound hindY hY_meas hY_mean hσ_pos
    hδ_pos (by positivity : 0 < ε / 2) hY_var hY_bd hδ_small
  let scale : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hscale_pos : ∀ i ≥ 16, 0 < scale i := fun i hi ↦
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
      (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hi)))
  have hEW_sum : Summable (fun k : ℕ ↦ (∫ ω, |W (k + 16) ω| ∂μ) / scale (k + 16)) := by
    refine (summable_large_tail_exp_div hident hmem).congr fun k ↦ ?_
    congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hk16 : ¬ k + 16 < 16 := by omega
    simp only [W, fW, b, hk16, ↓reduceIte]; split_ifs <;> simp
  have hEZ_sum : Summable (fun k : ℕ ↦ (∫ ω, |Z (k + 16) ω| ∂μ) / scale (k + 16)) := by
    refine (summable_middle_trunc_exp_div hident hmem hδ_pos hδ_le_one).congr fun k ↦ ?_
    congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hk16 : ¬ k + 16 < 16 := by omega
    simp only [Z, fZ, a, b, hk16, ↓reduceIte]; split_ifs <;> simp
  have hZ_ae_sum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ |Z (k + 16) ω| / scale (k + 16)) :=
    ae_summable_of_summable_integral_nonneg
      (fun k ω ↦ div_nonneg (abs_nonneg _) (hscale_pos _ (by omega)).le)
      (fun k ↦ (hZ_int (k + 16)).abs.div_const _)
      (hEZ_sum.congr fun k ↦ (integral_div _ _).symm)
  have hW_zero : ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop, W i ω = 0 := by
    filter_upwards [ae_eventually_large_tail_zero hident hmem] with ω hω
    filter_upwards [hω, eventually_ge_atTop 16] with i hi hi16
    have h16 : ¬ i < 16 := not_lt.mpr hi16
    have hgt : ¬ b i < |X i ω| := not_lt.mpr hi
    simp only [W, fW, h16, hgt, ↓reduceIte]
  have h_pt_sum : ∀ i ≥ 16, ∀ ω', X i ω' = T i ω' + Z i ω' + W i ω' := fun i hi ω' ↦ by
    have hi16 : ¬ i < 16 := not_lt.mpr hi
    simp only [T, Z, W, fT, fZ, fW, hi16, ↓reduceIte]
    by_cases h1 : |X i ω'| ≤ a i
    · have h2 : ¬ a i < |X i ω'| := not_lt.mpr h1
      have h3 : ¬ b i < |X i ω'| := by
        have hab : a i ≤ b i := by
          dsimp only [a, b]
          have hll : 1 < Real.log (Real.log (i : ℝ)) := one_lt_log_log_of_sixteen_le hi
          calc
            δ * Real.sqrt ((i : ℝ) / Real.log (Real.log (i : ℝ)))
              ≤ 1 * Real.sqrt ((i : ℝ) / 1) :=
                mul_le_mul hδ_le_one (Real.sqrt_le_sqrt
                  (div_le_div_of_nonneg_left (Nat.cast_nonneg i) zero_lt_one hll.le))
                  (Real.sqrt_nonneg _) zero_le_one
            _ = Real.sqrt (i : ℝ) := by simp
        exact not_lt.mpr (h1.trans hab)
      simp [h1, h2, h3]
    · have h1' : a i < |X i ω'| := lt_of_not_ge h1
      by_cases h2 : |X i ω'| ≤ b i
      · have h3 : ¬ b i < |X i ω'| := not_lt.mpr h2
        simp [h1, h1', h2, h3]
      · have h3 : b i < |X i ω'| := lt_of_not_ge h2
        simp [h1, h2, h3]
  have h_mean_decomp : ∀ i ≥ 16, ∀ ω,
      X i ω = Y i ω + (Z i ω - ∫ ω', Z i ω' ∂μ) + (W i ω - ∫ ω', W i ω' ∂μ) := fun i hi ω ↦ by
    have hTZ_int : Integrable (fun ω' ↦ T i ω' + Z i ω') μ := (hT_int i).add (hZ_int i)
    have hsum_int : (∫ ω', T i ω' ∂μ) + (∫ ω', Z i ω' ∂μ) + (∫ ω', W i ω' ∂μ) = 0 := by
      rw [← integral_add (hT_int i) (hZ_int i), ← integral_add hTZ_int (hW_int i)]
      simpa only [← h_pt_sum i hi] using hmean_all i
    dsimp only [Y]
    linarith [h_pt_sum i hi ω]
  have hY16_zero : ∀ ω, ∑ i ∈ Finset.range 16, Y i ω = 0 := fun ω ↦
    Finset.sum_eq_zero fun i hi ↦ by
      have hi16 : i < 16 := Finset.mem_range.mp hi
      have hTi : T i = 0 := by ext ω'; simp only [T, fT, hi16, ↓reduceIte, Pi.zero_apply]
      simp [Y, hTi]
  exact ae_eventually_abs_sum_range_le_of_decomp hv_nn hσ_pos rfl hε hY16_zero h_mean_decomp
    hY_lil hW_zero hZ_ae_sum hEZ_sum hEW_sum

end iIndepFun

end UpperLIL

end ProbabilityTheory
