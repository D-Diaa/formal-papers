module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Binomial Scenario Tails, Hypergeometric Counting, and Boolean Interval Partitions

Reusable combinatorial and analytic foundations for convex scenario optimization: lower binomial
tails `PaperLib.ChanceConstrained.scenarioBinomialTail`, explicit Chernoff-type sample-complexity
upper bounds `PaperLib.ChanceConstrained.scenarioSampleBound`, hypergeometric scenario tails
`PaperLib.ChanceConstrained.hypergeomScenarioTail`, exact and order-bounded Boolean-cube
interval-partition counting on `Finset (Fin M)`, and the asymptotic convergence of normalized
hypergeometric scenario tails to `PaperLib.ChanceConstrained.scenarioBinomialTail`.

## Main definitions

- `PaperLib.ChanceConstrained.scenarioBinomialTail`
- `PaperLib.ChanceConstrained.scenarioSampleBound`
- `PaperLib.ChanceConstrained.hypergeomScenarioTail`

## Main results

- `PaperLib.ChanceConstrained.scenarioBinomialTail_succ_left`
- `PaperLib.ChanceConstrained.antitoneOn_scenarioBinomialTail`
- `PaperLib.ChanceConstrained.antitone_scenarioBinomialTail_left`
- `PaperLib.ChanceConstrained.scenarioBinomialTail_lt_of_scenarioSampleBound_le`
- `PaperLib.ChanceConstrained.scenarioBinomialTail_le_of_scenarioSampleBound_le`
- `PaperLib.ChanceConstrained.hypergeomScenarioTail_eq_sum_Icc`
- `PaperLib.ChanceConstrained.card_powersetCard_compl_topSet_eq`
- `PaperLib.ChanceConstrained.card_powersetCard_compl_topSet_ge_le`
- `PaperLib.ChanceConstrained.tendsto_hypergeomScenarioTail_div_choose`

## References

- M. C. Campi and S. Garatti, *The Exact Feasibility of Randomized Solutions of Uncertain Convex
  Programs*, SIAM J. Optim. 19(3), 1211–1230 (2008), DOI: 10.1137/07069821x.
- M. C. Campi and S. Garatti, *A Sampling-and-Discarding Approach to Chance-Constrained
  Optimization: Feasibility and Optimality*, J. Optim. Theory Appl. 148, 257–280 (2010),
  DOI: 10.1007/s10957-010-9754-6.
-/

public section

open Filter Set
open scoped Finset Topology

namespace PaperLib.ChanceConstrained

/-! ### Scenario binomial tail and monotonicity -/

/-- The lower binomial tail `∑ i ∈ range d, N.choose i * ε ^ i * (1 - ε) ^ (N - i)` bounding the
out-of-sample violation probability tail of a `d`-dimensional convex scenario program with `N`
independent scenarios at violation level `ε`. -/
noncomputable def scenarioBinomialTail (N d : ℕ) (ε : ℝ) : ℝ :=
  ∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)

theorem scenarioBinomialTail_def (N d : ℕ) (ε : ℝ) :
    scenarioBinomialTail N d ε =
      ∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) := by rfl

@[simp, grind =]
theorem scenarioBinomialTail_zero_right (N : ℕ) (ε : ℝ) :
    scenarioBinomialTail N 0 ε = 0 := by
  simp [scenarioBinomialTail_def]

/-- One-step recurrence of `scenarioBinomialTail` in the support-dimension parameter `d`. -/
theorem scenarioBinomialTail_succ_right (N d : ℕ) (ε : ℝ) :
    scenarioBinomialTail N (d + 1) ε =
      scenarioBinomialTail N d ε + (N.choose d : ℝ) * ε ^ d * (1 - ε) ^ (N - d) := by
  rw [scenarioBinomialTail_def, Finset.sum_range_succ, ← scenarioBinomialTail_def]

/-- One-step downward recurrence of `scenarioBinomialTail` in the sample-size parameter `N`
whenever `1 ≤ d`. -/
theorem scenarioBinomialTail_succ_left {N d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    scenarioBinomialTail (N + 1) d ε =
      scenarioBinomialTail N d ε - (N.choose (d - 1) : ℝ) * ε ^ d * (1 - ε) ^ (N + 1 - d) := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp only [scenarioBinomialTail_def, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, Nat.sub_self,
      Nat.add_sub_cancel, pow_one]
    rw [pow_succ]
    ring
  | succ m hm ih =>
    rw [scenarioBinomialTail_succ_right (N + 1) m ε, scenarioBinomialTail_succ_right N m ε, ih]
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have hchoose : ((N + 1).choose m : ℝ) = (N.choose (m - 1) : ℝ) + (N.choose m : ℝ) := by
      conv_lhs => rw [hm_eq]
      rw [Nat.choose_succ_succ', Nat.cast_add, ← hm_eq]
    rw [hchoose]
    rcases lt_or_ge N m with hNm | hmN
    · simp only [Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt hNm, Nat.cast_zero, zero_mul,
        add_zero, sub_zero]
      ring
    · have hsub1 : N + 1 - m = (N - m) + 1 := Nat.succ_sub hmN
      have hsub2 : N + 1 - (m + 1) = N - m := Nat.succ_sub_succ_eq_sub N m
      simp only [Nat.add_sub_cancel, hsub1, hsub2, pow_succ]
      ring

/-- At violation level `ε = 0`, `scenarioBinomialTail N d 0 = 1` whenever `1 ≤ d`. -/
theorem scenarioBinomialTail_zero_eps {N d : ℕ} (hd : 1 ≤ d) :
    scenarioBinomialTail N d 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [scenarioBinomialTail_def, Finset.sum_range_succ']
  simp

/-- At violation level `ε = 1`, `scenarioBinomialTail N d 1 = 0` whenever `d ≤ N`. -/
theorem scenarioBinomialTail_one_eps {N d : ℕ} (hdN : d ≤ N) :
    scenarioBinomialTail N d 1 = 0 := by
  rw [scenarioBinomialTail_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsub : N - i ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_lt_of_le hi hdN)
  simp [zero_pow hsub]

/-- Full binomial sum identity `∑ i ∈ range (N + 1), N.choose i * ε ^ i * (1 - ε) ^ (N - i) = 1`. -/
private lemma sum_range_succ_choose_eps (N : ℕ) (ε : ℝ) :
    ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) = 1 := by
  calc
    ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)
      = ∑ i ∈ Finset.range (N + 1), ε ^ i * (1 - ε) ^ (N - i) * (N.choose i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = (ε + (1 - ε)) ^ N := (add_pow ε (1 - ε) N).symm
    _ = 1 := by ring

/-- When `N < d`, every binomial coefficient above `N` vanishes and `scenarioBinomialTail` equals
`1` for all `ε : ℝ`. -/
theorem scenarioBinomialTail_eq_one_of_lt {N d : ℕ} (hNd : N < d) (ε : ℝ) :
    scenarioBinomialTail N d ε = 1 := by
  calc
    scenarioBinomialTail N d ε
      = ∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) :=
        scenarioBinomialTail_def N d ε
    _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) := by
        refine (Finset.sum_subset (M := ℝ) (Finset.range_mono (Nat.succ_le_of_lt hNd))
          fun i hi hiN ↦ ?_).symm
        rw [Finset.mem_range] at hi hiN
        have hNi : N < i := by omega
        simp [Nat.choose_eq_zero_of_lt hNi]
    _ = 1 := sum_range_succ_choose_eps N ε

/-- For `ε ∈ [0, 1]`, `scenarioBinomialTail N d ε` is nonnegative. -/
theorem scenarioBinomialTail_nonneg {N d : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    0 ≤ scenarioBinomialTail N d ε := by
  rw [scenarioBinomialTail_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hsub : 0 ≤ 1 - ε := sub_nonneg.mpr h1
  positivity

/-- For `ε ∈ [0, 1]`, `scenarioBinomialTail N d ε ≤ 1`. -/
theorem scenarioBinomialTail_le_one {N d : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    scenarioBinomialTail N d ε ≤ 1 := by
  rcases lt_or_ge N d with hNd | hdN
  · exact (scenarioBinomialTail_eq_one_of_lt hNd ε).le
  · calc
      scenarioBinomialTail N d ε
        = ∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) :=
          scenarioBinomialTail_def N d ε
      _ ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (N := ℝ)
            (Finset.range_mono (Nat.le_succ_of_le hdN)) fun i _ _ ↦ ?_
          have hsub : 0 ≤ 1 - ε := sub_nonneg.mpr h1
          positivity
      _ = 1 := sum_range_succ_choose_eps N ε

/-- Monotonicity of `scenarioBinomialTail` in the support-dimension bound `d` for `ε ∈ [0, 1]`. -/
theorem scenarioBinomialTail_mono_dimension {N d₁ d₂ : ℕ} {ε : ℝ}
    (hd : d₁ ≤ d₂) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    scenarioBinomialTail N d₁ ε ≤ scenarioBinomialTail N d₂ ε := by
  rw [scenarioBinomialTail_def, scenarioBinomialTail_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (N := ℝ) (Finset.range_mono hd) fun i _ _ ↦ ?_
  have hsub : 0 ≤ 1 - ε := sub_nonneg.mpr h1
  positivity

/-- Continuity of the polynomial `ε ↦ scenarioBinomialTail N d ε` on `ℝ`. -/
theorem continuous_scenarioBinomialTail (N d : ℕ) : Continuous (scenarioBinomialTail N d) := by
  unfold scenarioBinomialTail
  fun_prop

/-- Exact telescoping derivative of `scenarioBinomialTail N d` when `1 ≤ d` and `d ≤ N`. -/
private lemma hasDerivAt_scenarioBinomialTail {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (ε : ℝ) :
    HasDerivAt (scenarioBinomialTail N d)
      (-(d : ℝ) * (N.choose d : ℝ) * ε ^ (d - 1) * (1 - ε) ^ (N - d)) ε := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ε := by
      convert (hasDerivAt_const ε (1 : ℝ)).sub (hasDerivAt_id' ε) using 1
      ring
    have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ N) ((N : ℝ) * (1 - ε) ^ (N - 1) * (-1)) ε :=
      h1.pow N
    have heq : scenarioBinomialTail N 1 = fun x : ℝ ↦ (1 - x) ^ N := by
      ext x
      simp [scenarioBinomialTail_def]
    rw [heq]
    refine hpow.congr_deriv ?_
    simp [Nat.choose_one_right]
  | succ m hm ih =>
    have hmN : m ≤ N := Nat.le_of_succ_le hdN
    have h_ih := ih hmN
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ε := by
      convert (hasDerivAt_const ε (1 : ℝ)).sub (hasDerivAt_id' ε) using 1
      ring
    have hterm1 : HasDerivAt (fun x : ℝ ↦ x ^ m) ((m : ℝ) * ε ^ (m - 1)) ε := by
      convert (hasDerivAt_id' ε).pow m using 1
      ring
    have hterm2 :
        HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (N - m))
          ((N - m : ℕ) * (1 - ε) ^ (N - m - 1) * (-1)) ε :=
      h1.pow (N - m)
    have hprod :
        HasDerivAt (fun x : ℝ ↦ (N.choose m : ℝ) * x ^ m * (1 - x) ^ (N - m))
          ((N.choose m : ℝ) *
            ((m : ℝ) * ε ^ (m - 1) * (1 - ε) ^ (N - m) +
              ε ^ m * ((N - m : ℕ) * (1 - ε) ^ (N - m - 1) * (-1)))) ε := by
      convert (hterm1.mul hterm2).const_mul (N.choose m : ℝ) using 1
      ext x
      simp only [Pi.mul_apply]
      ring
    have heq :
        scenarioBinomialTail N (m + 1) =
          fun x ↦ scenarioBinomialTail N m x + (N.choose m : ℝ) * x ^ m * (1 - x) ^ (N - m) := by
      ext x
      exact scenarioBinomialTail_succ_right N m x
    rw [heq]
    refine (h_ih.add hprod).congr_deriv ?_
    have hchoose : ((N.choose (m + 1) * (m + 1) : ℕ) : ℝ) = ((N.choose m * (N - m) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N m
    push_cast at hchoose ⊢
    have hsub_eq : N - m - 1 = N - (m + 1) := by omega
    rw [hsub_eq]
    linear_combination ε ^ m * (1 - ε) ^ (N - (m + 1)) * hchoose

/-- For all `N, d : ℕ`, `scenarioBinomialTail N d` is antitone on `[0, 1]`. -/
theorem antitoneOn_scenarioBinomialTail (N d : ℕ) :
    AntitoneOn (scenarioBinomialTail N d) (Icc 0 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro x _ y _ _
    simp
  · rcases lt_or_ge N d with hNd | hdN
    · intro x _ y _ _
      simp [scenarioBinomialTail_eq_one_of_lt hNd]
    · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (continuous_scenarioBinomialTail N d).continuousOn
        (fun x _ ↦
          (hasDerivAt_scenarioBinomialTail hd hdN x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_scenarioBinomialTail hd hdN x).deriv]
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
      have hnonneg : 0 ≤ (d : ℝ) * (N.choose d : ℝ) * x ^ (d - 1) * (1 - x) ^ (N - d) := by
        positivity
      linarith

/-- For `ε ∈ [0, 1]`, `N ↦ scenarioBinomialTail N d ε` is antitone on `ℕ`. -/
theorem antitone_scenarioBinomialTail_left {d : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Antitone (fun N ↦ scenarioBinomialTail N d ε) := by
  refine antitone_nat_of_succ_le fun N ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [scenarioBinomialTail_succ_left hd ε]
    have hsub : 0 ≤ 1 - ε := sub_nonneg.mpr h1
    have hterm : 0 ≤ (N.choose (d - 1) : ℝ) * ε ^ d * (1 - ε) ^ (N + 1 - d) := by positivity
    linarith

/-! ### Explicit Chernoff-type sample-complexity bound -/

/-- Explicit upper bound `(2 / ε) * (d + log (1 / β))` on the number of scenarios required for
`scenarioBinomialTail N d ε ≤ β`. -/
noncomputable def scenarioSampleBound (d : ℕ) (ε β : ℝ) : ℝ :=
  (2 / ε) * ((d : ℝ) + Real.log (1 / β))

theorem scenarioSampleBound_def (d : ℕ) (ε β : ℝ) :
    scenarioSampleBound d ε β = (2 / ε) * ((d : ℝ) + Real.log (1 / β)) := by rfl

@[simp, grind =]
theorem scenarioSampleBound_one_right (d : ℕ) (ε : ℝ) :
    scenarioSampleBound d ε 1 = (2 / ε) * (d : ℝ) := by
  simp [scenarioSampleBound_def]

/-- Algebraic Chernoff-type upper bound `scenarioBinomialTail N d ε ≤ 2 ^ (d - 1) * (1 - ε / 2) ^ N`
for `1 ≤ d ≤ N` and `ε ∈ [0, 1]`. -/
theorem scenarioBinomialTail_le_two_pow_mul_one_sub_half_pow
    {N d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hdN : d ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    scenarioBinomialTail N d ε ≤ (2 : ℝ) ^ (d - 1) * (1 - ε / 2) ^ N := by
  have hsub : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hhalf : 0 ≤ ε / 2 := by linarith
  rw [scenarioBinomialTail_def]
  calc
    ∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)
      ≤ ∑ i ∈ Finset.range d,
          (2 : ℝ) ^ (d - 1) * ((N.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (N - i)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hid : i ≤ d - 1 := by rw [Finset.mem_range] at hi; omega
        have h2pow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) hid
        have heps : ε ^ i ≤ (2 : ℝ) ^ (d - 1) * (ε / 2) ^ i := by
          calc
            ε ^ i = (2 : ℝ) ^ i * (ε / 2) ^ i := by rw [← mul_pow]; ring
            _ ≤ (2 : ℝ) ^ (d - 1) * (ε / 2) ^ i :=
              mul_le_mul_of_nonneg_right h2pow (pow_nonneg hhalf i)
        have hmul := mul_le_mul_of_nonneg_right heps
          (by positivity : 0 ≤ (N.choose i : ℝ) * (1 - ε) ^ (N - i))
        linarith
    _ = (2 : ℝ) ^ (d - 1) *
          ∑ i ∈ Finset.range d, (N.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (N - i) := by
        rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (d - 1) *
          ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (N - i) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (N := ℝ)
          (Finset.range_mono (Nat.le_succ_of_le hdN)) fun i _ _ ↦ by positivity
    _ = (2 : ℝ) ^ (d - 1) * (1 - ε / 2) ^ N := by
        congr 1
        calc
          ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (N - i)
            = ∑ i ∈ Finset.range (N + 1), (ε / 2) ^ i * (1 - ε) ^ (N - i) * (N.choose i : ℝ) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (ε / 2 + (1 - ε)) ^ N := (add_pow (ε / 2) (1 - ε) N).symm
          _ = (1 - ε / 2) ^ N := by ring

/-- Exponential Chernoff-type upper bound on `scenarioBinomialTail N d ε` for `1 ≤ d ≤ N` and
`ε ∈ [0, 1]`. -/
theorem scenarioBinomialTail_le_exp
    {N d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hdN : d ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    scenarioBinomialTail N d ε ≤ Real.exp (((d - 1 : ℕ) : ℝ) * Real.log 2 - (N : ℝ) * ε / 2) := by
  refine (scenarioBinomialTail_le_two_pow_mul_one_sub_half_pow hd hdN hε0 hε1).trans ?_
  have hexp1 : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(ε / 2))
  have hpow : (1 - ε / 2) ^ N ≤ Real.exp (-(N : ℝ) * (ε / 2)) := by
    calc
      (1 - ε / 2) ^ N ≤ (Real.exp (-(ε / 2))) ^ N := pow_le_pow_left₀ (by linarith) hexp1 N
      _ = Real.exp ((N : ℝ) * (-(ε / 2))) := (Real.exp_nat_mul (-(ε / 2)) N).symm
      _ = Real.exp (-(N : ℝ) * (ε / 2)) := by ring_nf
  have h2pow : (2 : ℝ) ^ (d - 1) = Real.exp (((d - 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [h2pow]
  refine (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Strict sample-complexity bound `scenarioBinomialTail N d ε < β` when `1 ≤ d`,
`ε, β ∈ (0, 1]`, and `scenarioSampleBound d ε β ≤ N`. -/
theorem scenarioBinomialTail_lt_of_scenarioSampleBound_le
    {N d : ℕ} {ε β : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hN : scenarioSampleBound d ε β ≤ (N : ℝ)) :
    scenarioBinomialTail N d ε < β := by
  have hlogβ_nonneg : 0 ≤ Real.log (1 / β) :=
    Real.log_nonneg (one_le_div hβ0 |>.mpr hβ1)
  have hdN_real : (d : ℝ) ≤ (N : ℝ) := by
    have h2 : (1 : ℝ) ≤ 2 / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) + Real.log (1 / β) := by positivity
    calc
      (d : ℝ) ≤ 1 * ((d : ℝ) + Real.log (1 / β)) := by linarith
      _ ≤ (2 / ε) * ((d : ℝ) + Real.log (1 / β)) :=
        mul_le_mul_of_nonneg_right h2 hd_nonneg
      _ ≤ (N : ℝ) := hN
  have hdN : d ≤ N := Nat.cast_le.mp hdN_real
  refine (scenarioBinomialTail_le_exp hd hdN hε0.le hε1).trans_lt ?_
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  have hd_log : ((d - 1 : ℕ) : ℝ) * Real.log 2 < (d : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc
      ((d - 1 : ℕ) : ℝ) * Real.log 2 ≤ ((d - 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 hnonneg
      _ = (d : ℝ) - 1 := by rw [mul_one, hd_sub]
      _ < (d : ℝ) := by linarith
  have hN_half : (d : ℝ) - Real.log β ≤ (N : ℝ) * ε / 2 := by
    rw [scenarioSampleBound_def, one_div, Real.log_inv] at hN
    have hmul := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ ε / 2)
    have hsimp : (2 / ε) * ((d : ℝ) + -Real.log β) * (ε / 2) = (d : ℝ) - Real.log β := by
      field_simp [hε0.ne']
      ring
    linarith
  have hexp_lt : ((d - 1 : ℕ) : ℝ) * Real.log 2 - (N : ℝ) * ε / 2 < Real.log β := by linarith
  calc
    Real.exp (((d - 1 : ℕ) : ℝ) * Real.log 2 - (N : ℝ) * ε / 2)
      < Real.exp (Real.log β) := Real.exp_lt_exp.mpr hexp_lt
    _ = β := Real.exp_log hβ0

/-- Explicit sample-complexity guarantee `scenarioBinomialTail N d ε ≤ β` whenever `ε, β ∈ (0, 1]`
and `scenarioSampleBound d ε β ≤ N`. -/
theorem scenarioBinomialTail_le_of_scenarioSampleBound_le
    {N d : ℕ} {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hN : scenarioSampleBound d ε β ≤ (N : ℝ)) :
    scenarioBinomialTail N d ε ≤ β := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hβ0.le]
  · exact (scenarioBinomialTail_lt_of_scenarioSampleBound_le hd hε0 hε1 hβ0 hβ1 hN).le

/-! ### Hypergeometric scenario tail and hockey-stick / Chu--Vandermonde identity -/

/-- The hypergeometric scenario tail
`∑ i ∈ range d, (k - 1 + i).choose i * (M - k - i).choose (N - i)` governing the finite-pool
violation count on `M` scenarios when sampling `N` scenarios in dimension `d` at threshold `k`. -/
def hypergeomScenarioTail (M N d k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, (k - 1 + i).choose i * (M - k - i).choose (N - i)

theorem hypergeomScenarioTail_def (M N d k : ℕ) :
    hypergeomScenarioTail M N d k =
      ∑ i ∈ Finset.range d, (k - 1 + i).choose i * (M - k - i).choose (N - i) := by rfl

@[simp, grind =]
theorem hypergeomScenarioTail_zero_right (M N k : ℕ) :
    hypergeomScenarioTail M N 0 k = 0 := by
  simp [hypergeomScenarioTail_def]

/-- One-step downward recurrence of `hypergeomScenarioTail` in the violation threshold `k`. -/
private lemma hypergeomScenarioTail_step_k
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hk : 1 ≤ k) (hkMN : k + N ≤ M) :
    hypergeomScenarioTail M N d k =
      hypergeomScenarioTail M N d (k + 1) +
        (k + d - 1).choose (d - 1) * (M - d - k).choose (N - d) := by
  let u : ℕ → ℕ
    | 0 => 0
    | j + 1 => (k + j).choose j * (M - k - 1 - j).choose (N - 1 - j)
  have h_step : ∀ i ∈ Finset.range d,
      (k - 1 + i).choose i * (M - k - i).choose (N - i) + u i =
        (k + 1 - 1 + i).choose i * (M - (k + 1) - i).choose (N - i) + u (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.add_sub_cancel]
    cases i with
    | zero =>
      simp only [u, Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right, one_mul]
      have hM : M - k = (M - k - 1) + 1 := by omega
      have hN : N = (N - 1) + 1 := by omega
      have hMk1 : M - (k + 1) = M - k - 1 := by omega
      nth_rw 1 [hM]
      nth_rw 1 [hN]
      rw [Nat.choose_succ_succ', hMk1, ← hN, add_comm]
    | succ j =>
      simp only [u]
      have hk1 : k - 1 + (j + 1) = k + j := by omega
      have hM1 : M - k - (j + 1) = M - k - 1 - j := by omega
      have hN1 : N - (j + 1) = N - 1 - j := by omega
      have hM2 : M - (k + 1) - (j + 1) = M - k - 1 - (j + 1) := by omega
      rw [hk1, hM1, hN1, hM2]
      have hlhs :
          (k + j).choose (j + 1) * (M - k - 1 - j).choose (N - 1 - j) +
              (k + j).choose j * (M - k - 1 - j).choose (N - 1 - j) =
            (k + (j + 1)).choose (j + 1) * (M - k - 1 - j).choose (N - 1 - j) := by
        rw [← add_mul, add_comm ((k + j).choose (j + 1)), ← Nat.choose_succ_succ' (k + j) j]
        ring_nf
      have hrhs :
          (k + (j + 1)).choose (j + 1) * (M - k - 1 - (j + 1)).choose (N - 1 - j) +
              (k + (j + 1)).choose (j + 1) * (M - k - 1 - (j + 1)).choose (N - 1 - (j + 1)) =
            (k + (j + 1)).choose (j + 1) * (M - k - 1 - j).choose (N - 1 - j) := by
        rw [← mul_add]
        congr 1
        have hMa : M - k - 1 - j = (M - k - 1 - (j + 1)) + 1 := by omega
        have hNa : N - 1 - j = (N - 1 - (j + 1)) + 1 := by omega
        rw [hMa]
        nth_rw 2 [hNa]
        rw [Nat.choose_succ_succ', ← hNa, add_comm]
      exact hlhs.trans hrhs.symm
  have hsum := Finset.sum_congr rfl h_step
  simp only [Finset.sum_add_distrib, ← hypergeomScenarioTail_def] at hsum
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Finset.sum_range_succ' u m, Finset.sum_range_succ (fun i ↦ u (i + 1)) m] at hsum
  have hu0 : u 0 = 0 := rfl
  have hud :
      u (m + 1) =
        (k + (m + 1) - 1).choose (m + 1 - 1) * (M - (m + 1) - k).choose (N - (m + 1)) := by
    simp only [u, Nat.add_sub_cancel]
    congr 2 <;> omega
  rw [hu0, add_zero, hud] at hsum
  omega

/-- Hockey-stick / Chu--Vandermonde summation identity expressing `hypergeomScenarioTail M N d k`
as `∑ r ∈ Icc k (M - N), (r + d - 1).choose (d - 1) * (M - d - r).choose (N - d)`. -/
theorem hypergeomScenarioTail_eq_sum_Icc
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k) :
    hypergeomScenarioTail M N d k =
      ∑ r ∈ Finset.Icc k (M - N), (r + d - 1).choose (d - 1) * (M - d - r).choose (N - d) := by
  suffices ∀ t k : ℕ, 1 ≤ k → M + 1 - N - k ≤ t →
      hypergeomScenarioTail M N d k =
        ∑ r ∈ Finset.Icc k (M - N), (r + d - 1).choose (d - 1) * (M - d - r).choose (N - d) by
    exact this (M + 1 - N - k) k hk le_rfl
  intro t
  induction t with
  | zero =>
    intro k hk htk
    have hk_gt : M - N < k := (Nat.sub_lt_iff_lt_add hNM).mpr (by omega)
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hypergeomScenarioTail_def]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hlt : M - k - i < N - i := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  | succ t ih =>
    intro k hk htk
    rcases lt_or_ge (M - N) k with hk_gt | hk_le
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hypergeomScenarioTail_def]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hlt : M - k - i < N - i := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · have hkMN : k + N ≤ M := by
        have := (Nat.le_sub_iff_add_le hNM).mp hk_le
        omega
      rw [hypergeomScenarioTail_step_k hd hdN hk hkMN,
        ih (k + 1) (by omega) (by omega),
        ← Finset.Ico_add_one_right_eq_Icc k (M - N),
        ← Finset.Ico_add_one_right_eq_Icc (k + 1) (M - N),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : k < M - N + 1), add_comm]

/-! ### Boolean-cube interval partitions and violation counting -/

/-- Upper-unitriangular binomial system uniqueness on `0, ..., K`. -/
private lemma eq_of_sum_choose_sub_eq
    {K : ℕ} {f g : ℕ → ℕ}
    (hsys : ∀ j ≤ K,
      ∑ r ∈ Finset.range (K + 1), f r * (K - r).choose j =
        ∑ r ∈ Finset.range (K + 1), g r * (K - r).choose j) :
    ∀ s ≤ K, f s = g s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hsK
    have hspec := hsys (K - s) (Nat.sub_le K s)
    have htrim : ∀ h : ℕ → ℕ,
        ∑ r ∈ Finset.range (K + 1), h r * (K - r).choose (K - s) =
          (∑ r ∈ Finset.range s, h r * (K - r).choose (K - s)) + h s := by
      intro h
      have hsub : Finset.range (s + 1) ⊆ Finset.range (K + 1) :=
        Finset.range_mono (Nat.succ_le_succ hsK)
      rw [← Finset.sum_subset (M := ℕ) hsub]
      · rw [Finset.sum_range_succ, Nat.choose_self, mul_one]
      · intro r hr hrs
        rw [Finset.mem_range] at hr hrs
        have hlt : K - r < K - s := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [htrim f, htrim g] at hspec
    have hpre :
        ∑ r ∈ Finset.range s, f r * (K - r).choose (K - s) =
          ∑ r ∈ Finset.range s, g r * (K - r).choose (K - s) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [ih r hr (by omega)]
    rw [hpre] at hspec
    exact Nat.add_left_cancel hspec

/-- Complete binomial identity `∑ r ∈ range (M - d + 1), (r + d - 1).choose (d - 1) *
(M - d - r).choose (m - d) = M.choose m` for `1 ≤ d ≤ m ≤ M`. -/
private lemma sum_range_choose_mul_choose_eq_choose
    {M m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (hmM : m ≤ M) :
    ∑ r ∈ Finset.range (M - d + 1), (r + d - 1).choose (d - 1) * (M - d - r).choose (m - d) =
      M.choose m := by
  have hsub : Finset.range (M - m + 1) ⊆ Finset.range (M - d + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset (M := ℕ) hsub]
  · rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.sub_zero, Nat.choose_self, one_mul]
    have hIcc :
        ∑ k ∈ Finset.range (M - m), (k + 1 + d - 1).choose (d - 1) *
            (M - d - (k + 1)).choose (m - d) =
          ∑ r ∈ Finset.Icc 1 (M - m), (r + d - 1).choose (d - 1) * (M - d - r).choose (m - d) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ hab
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _
        rfl
    rw [hIcc, ← hypergeomScenarioTail_eq_sum_Icc hd hdm hmM le_rfl, hypergeomScenarioTail_def]
    simp only [Nat.sub_self, zero_add, Nat.choose_self, one_mul]
    clear hsub hIcc
    induction d, hd using Nat.le_induction with
    | base =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
      have hM : M = (M - 1) + 1 := by omega
      have hm : m = (m - 1) + 1 := by omega
      nth_rw 3 [hM]
      nth_rw 3 [hm]
      rw [Nat.choose_succ_succ', ← hm, add_comm]
    | succ s hs ih =>
      rw [Finset.sum_range_succ]
      have hstep :
          (M - (s + 1)).choose (m - (s + 1)) + (M - 1 - s).choose (m - s) =
            (M - s).choose (m - s) := by
        have hM1 : M - 1 - s = M - (s + 1) := by omega
        have hM2 : M - s = (M - (s + 1)) + 1 := by omega
        have hm2 : m - s = (m - (s + 1)) + 1 := by omega
        rw [hM1, hM2]
        nth_rw 2 [hm2]
        rw [Nat.choose_succ_succ', ← hm2, add_comm]
      have rearr :
          (∑ x ∈ Finset.range s, (M - 1 - x).choose (m - x) + (M - 1 - s).choose (m - s)) +
              (M - (s + 1)).choose (m - (s + 1)) =
            (∑ x ∈ Finset.range s, (M - 1 - x).choose (m - x)) +
              ((M - (s + 1)).choose (m - (s + 1)) + (M - 1 - s).choose (m - s)) := by
        omega
      rw [rearr, hstep]
      exact ih (by omega)
  · intro r hr hrm
    rw [Finset.mem_range] at hr hrm
    have hlt : M - d - r < m - d := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Cardinality of `m`-subsets lying in a Boolean interval `[B, S]` with `#B = d`. -/
private lemma card_powersetCard_interval
    {M m d : ℕ} (hdm : d ≤ m) {B S : Finset (Fin M)} (hBS : B ⊆ S) (hB : #B = d) :
    #{W ∈ (Finset.univ : Finset (Fin M)).powersetCard m | B ⊆ W ∧ W ⊆ S} =
      (M - d - (M - #S)).choose (m - d) := by
  have hSM : #S ≤ M := by
    simpa using Finset.card_le_univ S
  have hSB : #(S \ B) = M - d - (M - #S) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBS, hB]
    omega
  rw [← hSB, ← Finset.card_powersetCard (m - d) (S \ B)]
  refine Finset.card_bij (fun W _ ↦ W \ B) ?_ ?_ ?_
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hW ⊢
    refine ⟨Finset.sdiff_subset_sdiff hW.2.2 Subset.rfl, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hW.2.1, hW.1, hB]
  · intro W₁ hW₁ W₂ hW₂ heq
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hW₁ hW₂
    rw [← Finset.sdiff_union_of_subset hW₁.2.1, ← Finset.sdiff_union_of_subset hW₂.2.1, heq]
  · intro E hE
    rw [Finset.mem_powersetCard] at hE
    have hdisj : Disjoint E B :=
      Finset.disjoint_of_subset_left hE.1 Finset.sdiff_disjoint
    refine ⟨E ∪ B, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_right,
        Finset.union_subset (hE.1.trans Finset.sdiff_subset) hBS⟩
      rw [Finset.card_union_of_disjoint hdisj, hE.2, hB]
      omega
    · exact Finset.union_sdiff_cancel_right hdisj

/-- Fiber cardinality and root-count formula `c r = (r + d - 1).choose (d - 1)` for exact
order-`d` Boolean interval partitions above cardinality `d`. -/
private lemma card_roots_compl_topSet_eq
    {M d : ℕ} (hd : 1 ≤ d) (hdM : d ≤ M)
    {botSet topSet : Finset (Fin M) → Finset (Fin M)}
    (h_mem : ∀ W, botSet W ⊆ W ∧ W ⊆ topSet W)
    (h_exact : ∀ W, d ≤ #W → #(botSet W) = d)
    (h_interval : ∀ U W, botSet W ⊆ U → U ⊆ topSet W →
      botSet U = botSet W ∧ topSet U = topSet W) :
    let roots := {B ∈ (Finset.univ : Finset (Fin M)).powersetCard d | botSet B = B}
    (∀ {W : Finset (Fin M)}, d ≤ #W → botSet W ∈ roots ∧ topSet (botSet W) = topSet W) ∧
    (∀ {m : ℕ}, d ≤ m → ∀ B ∈ roots,
      #{W ∈ (Finset.univ : Finset (Fin M)).powersetCard m | botSet W = B} =
        (M - d - (M - #(topSet B))).choose (m - d)) ∧
    (∀ r ≤ M - d, #{B ∈ roots | M - #(topSet B) = r} = (r + d - 1).choose (d - 1)) := by
  let roots : Finset (Finset (Fin M)) :=
    {B ∈ (Finset.univ : Finset (Fin M)).powersetCard d | botSet B = B}
  have hroot_mem : ∀ {W : Finset (Fin M)}, d ≤ #W →
      botSet W ∈ roots ∧ topSet (botSet W) = topSet W := by
    intro W hW
    have hid := h_interval (botSet W) W Subset.rfl ((h_mem W).1.trans (h_mem W).2)
    exact ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h_exact W hW⟩, hid.1⟩, hid.2⟩
  have hfiber : ∀ {m : ℕ} (hdm : d ≤ m) (B : Finset (Fin M)), B ∈ roots →
      #{W ∈ (Finset.univ : Finset (Fin M)).powersetCard m | botSet W = B} =
        (M - d - (M - #(topSet B))).choose (m - d) := by
    intro m hdm B hB
    simp only [roots, Finset.mem_filter, Finset.mem_powersetCard] at hB
    have hfilt :
        {W ∈ (Finset.univ : Finset (Fin M)).powersetCard m | botSet W = B} =
          {W ∈ (Finset.univ : Finset (Fin M)).powersetCard m | B ⊆ W ∧ W ⊆ topSet B} := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · rintro ⟨hWm, rfl⟩
        exact ⟨hWm, (h_mem W).1, (hroot_mem (hdm.trans_eq hWm.2.symm)).2.symm ▸ (h_mem W).2⟩
      · rintro ⟨hWm, hBW, hWS⟩
        exact ⟨hWm, (h_interval W B (hB.2.symm ▸ hBW) hWS).1.trans hB.2⟩
    rw [hfilt]
    exact card_powersetCard_interval hdm (h_mem B).2 hB.1.2
  have h_r_bound : ∀ B ∈ roots, M - #(topSet B) ∈ Finset.range (M - d + 1) := by
    intro B hB
    simp only [roots, Finset.mem_filter, Finset.mem_powersetCard] at hB
    have hcard : d ≤ #(topSet B) := hB.1.2 ▸ Finset.card_le_card (h_mem B).2
    rw [Finset.mem_range]
    omega
  refine ⟨hroot_mem, hfiber, eq_of_sum_choose_sub_eq fun j hj ↦ ?_⟩
  have hmM : d + j ≤ M := by omega
  have hc_sum :
      ∑ r ∈ Finset.range (M - d + 1),
        #{B ∈ roots | M - #(topSet B) = r} * (M - d - r).choose j = M.choose (d + j) := by
    calc
      ∑ r ∈ Finset.range (M - d + 1), #{B ∈ roots | M - #(topSet B) = r} * (M - d - r).choose j
        = ∑ r ∈ Finset.range (M - d + 1),
            ∑ B ∈ roots with M - #(topSet B) = r, (M - d - (M - #(topSet B))).choose j := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
      _ = ∑ B ∈ roots, (M - d - (M - #(topSet B))).choose j :=
          Finset.sum_fiberwise_of_maps_to h_r_bound _
      _ = ∑ B ∈ roots,
            #{W ∈ (Finset.univ : Finset (Fin M)).powersetCard (d + j) | botSet W = B} := by
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          simpa [Nat.add_sub_cancel_left] using (hfiber (Nat.le_add_right d j) B hB).symm
      _ = #((Finset.univ : Finset (Fin M)).powersetCard (d + j)) := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext W
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            refine ⟨fun ⟨_, _, hW, _⟩ ↦ hW, fun hW ↦ ?_⟩
            have hWm := (Finset.mem_powersetCard.mp hW).2
            exact ⟨botSet W, (hroot_mem ((Nat.le_add_right d j).trans_eq hWm.symm)).1, hW, rfl⟩
          · exact fun _ _ _ _ hne ↦
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      _ = M.choose (d + j) := by simp
  have h2 := sum_range_choose_mul_choose_eq_choose hd (Nat.le_add_right d j) hmM
  simpa [Nat.add_sub_cancel_left] using hc_sum.trans h2.symm

/-- Exact Boolean-cube interval-partition counting theorem: when every subset of cardinality at
least `d` has `#(botSet W) = d`, the number of `N`-subsets `A` with `k ≤ M - #(topSet A)` equals
`hypergeomScenarioTail M N d k`. -/
theorem card_powersetCard_compl_topSet_eq
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k)
    {botSet topSet : Finset (Fin M) → Finset (Fin M)}
    (h_mem : ∀ W, botSet W ⊆ W ∧ W ⊆ topSet W)
    (h_exact : ∀ W, d ≤ #W → #(botSet W) = d)
    (h_interval : ∀ U W, botSet W ⊆ U → U ⊆ topSet W →
      botSet U = botSet W ∧ topSet U = topSet W) :
    #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet A)} =
      hypergeomScenarioTail M N d k := by
  obtain ⟨hroot_mem, hfiber, hc_eq⟩ :=
    card_roots_compl_topSet_eq hd (hdN.trans hNM) h_mem h_exact h_interval
  let roots : Finset (Finset (Fin M)) :=
    {B ∈ (Finset.univ : Finset (Fin M)).powersetCard d | botSet B = B}
  have hmaps :
      ∀ B ∈ {B ∈ roots | k ≤ M - #(topSet B)}, M - #(topSet B) ∈ Finset.Icc k (M - d) := by
    intro B hB
    obtain ⟨hBr, hkB⟩ := Finset.mem_filter.mp hB
    have hBcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hBr).1).2
    have hcard : d ≤ #(topSet B) := hBcard ▸ Finset.card_le_card (h_mem B).2
    exact Finset.mem_Icc.mpr ⟨hkB, by omega⟩
  rw [hypergeomScenarioTail_eq_sum_Icc hd hdN hNM hk]
  calc
    #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet A)}
      = ∑ B ∈ {B ∈ roots | k ≤ M - #(topSet B)},
          #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | botSet A = B} := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext A
          constructor
          · intro hA
            obtain ⟨hAN, hkA⟩ := Finset.mem_filter.mp hA
            have hr := hroot_mem (hdN.trans_eq (Finset.mem_powersetCard.mp hAN).2.symm)
            exact Finset.mem_biUnion.mpr
              ⟨botSet A, Finset.mem_filter.mpr ⟨hr.1, hr.2.symm ▸ hkA⟩,
                Finset.mem_filter.mpr ⟨hAN, rfl⟩⟩
          · intro hA
            obtain ⟨B, hBs, hAf⟩ := Finset.mem_biUnion.mp hA
            obtain ⟨_, hkB⟩ := Finset.mem_filter.mp hBs
            obtain ⟨hAN, hBA⟩ := Finset.mem_filter.mp hAf
            have htop := (hroot_mem (hdN.trans_eq (Finset.mem_powersetCard.mp hAN).2.symm)).2
            exact Finset.mem_filter.mpr ⟨hAN, (hBA ▸ htop) ▸ hkB⟩
        · exact fun _ _ _ _ hne ↦
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    _ = ∑ B ∈ {B ∈ roots | k ≤ M - #(topSet B)},
          (M - d - (M - #(topSet B))).choose (N - d) :=
        Finset.sum_congr rfl fun B hB ↦ hfiber hdN B (Finset.mem_filter.mp hB).1
    _ = ∑ r ∈ Finset.Icc k (M - d),
          ∑ B ∈ roots with M - #(topSet B) = r, (M - d - (M - #(topSet B))).choose (N - d) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        congr 1
        ext B
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ (Finset.mem_Icc.mp hr).1⟩, h.2⟩⟩
    _ = ∑ r ∈ Finset.Icc k (M - d),
          #{B ∈ roots | M - #(topSet B) = r} * (M - d - r).choose (N - d) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
    _ = ∑ r ∈ Finset.Icc k (M - N), (r + d - 1).choose (d - 1) * (M - d - r).choose (N - d) := by
        symm
        refine (Finset.sum_subset (M := ℕ)
            (Finset.Icc_subset_Icc_right (Nat.sub_le_sub_left hdN M)) ?_).trans
          (Finset.sum_congr rfl fun r hr ↦ by rw [hc_eq r (Finset.mem_Icc.mp hr).2])
        intro r hr hrN
        rw [Finset.mem_Icc] at hr hrN
        simp [Nat.choose_eq_zero_of_lt (by omega : M - d - r < N - d)]

/-- Single interval-splitting step along an element `x ∈ topSet W₀ \ botSet W₀` when
`#(botSet W₀) < d ≤ #W₀`, strictly decreasing `∑ U, (#(topSet U) - #(botSet U))` without decreasing
`M - #(topSet A)` for any `A`. -/
private lemma exists_split_interval_partition
    {M d : ℕ}
    {botSet topSet : Finset (Fin M) → Finset (Fin M)}
    (h_mem : ∀ W, botSet W ⊆ W ∧ W ⊆ topSet W)
    (h_card : ∀ W, #(botSet W) ≤ d)
    (h_interval : ∀ U W, botSet W ⊆ U → U ⊆ topSet W →
      botSet U = botSet W ∧ topSet U = topSet W)
    {W₀ : Finset (Fin M)} (hW₀_ge : d ≤ #W₀) (hW₀_lt : #(botSet W₀) < d) :
    ∃ botSet' topSet' : Finset (Fin M) → Finset (Fin M),
      (∀ W, botSet' W ⊆ W ∧ W ⊆ topSet' W) ∧
      (∀ W, #(botSet' W) ≤ d) ∧
      (∀ U W, botSet' W ⊆ U → U ⊆ topSet' W →
        botSet' U = botSet' W ∧ topSet' U = topSet' W) ∧
      (∀ A, topSet' A ⊆ topSet A) ∧
      (∑ U : Finset (Fin M), (#(topSet' U) - #(botSet' U))) <
        ∑ U : Finset (Fin M), (#(topSet U) - #(botSet U)) := by
  let B₀ := botSet W₀
  let S₀ := topSet W₀
  have hB₀_lt : #B₀ < d := hW₀_lt
  have hBS₀ : B₀ ⊆ S₀ := (h_mem W₀).1.trans (h_mem W₀).2
  have hcard_lt : #B₀ < #S₀ :=
    lt_of_lt_of_le hB₀_lt (hW₀_ge.trans (Finset.card_le_card (h_mem W₀).2))
  have hsdiff_ne : (S₀ \ B₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hBS₀]
    omega
  obtain ⟨x, hx⟩ := hsdiff_ne
  rw [Finset.mem_sdiff] at hx
  let inI : Finset (Fin M) → Prop := fun U ↦ B₀ ⊆ U ∧ U ⊆ S₀
  classical
  let botSet' : Finset (Fin M) → Finset (Fin M) :=
    fun U ↦ if inI U then (if x ∈ U then insert x B₀ else B₀) else botSet U
  let topSet' : Finset (Fin M) → Finset (Fin M) :=
    fun U ↦ if inI U then (if x ∈ U then S₀ else S₀.erase x) else topSet U
  refine ⟨botSet', topSet', ?_, ?_, ?_, ?_, ?_⟩
  · intro U
    by_cases hU : inI U
    · by_cases hxU : x ∈ U
      · simp [botSet', topSet', hU, hxU, Finset.insert_subset_iff, hU.1, hU.2]
      · simp [botSet', topSet', hU, hxU, hU.1, Finset.subset_erase, hU.2]
    · simp [botSet', topSet', hU, h_mem U]
  · intro U
    by_cases hU : inI U
    · by_cases hxU : x ∈ U
      · simp only [botSet', hU, hxU, ↓reduceIte]
        rw [Finset.card_insert_of_notMem hx.2]
        omega
      · simp only [botSet', hU, hxU, ↓reduceIte]
        omega
    · simp [botSet', hU, h_card U]
  · intro U W hBU hUS
    by_cases hW : inI W
    · by_cases hxW : x ∈ W
      · simp only [botSet', topSet', hW, hxW, ↓reduceIte] at hBU hUS ⊢
        have hxU : x ∈ U := hBU (Finset.mem_insert_self x B₀)
        have hU : inI U := ⟨(Finset.subset_insert x B₀).trans hBU, hUS⟩
        simp [hU, hxU]
      · simp only [botSet', topSet', hW, hxW, ↓reduceIte] at hBU hUS ⊢
        have hxU : x ∉ U := fun h ↦ Finset.notMem_erase x S₀ (hUS h)
        have hU : inI U := ⟨hBU, hUS.trans (Finset.erase_subset x S₀)⟩
        simp [hU, hxU]
    · simp only [botSet', topSet', hW, ↓reduceIte] at hBU hUS ⊢
      have hid := h_interval U W hBU hUS
      have hU : ¬ inI U := by
        intro hU_in
        have hid₀ := h_interval U W₀ hU_in.1 hU_in.2
        have hBW_eq : botSet W = B₀ := hid.1.symm.trans hid₀.1
        have hSW_eq : topSet W = S₀ := hid.2.symm.trans hid₀.2
        exact hW ⟨hBW_eq ▸ (h_mem W).1, hSW_eq ▸ (h_mem W).2⟩
      simp [hU, hid.1, hid.2]
  · intro A
    by_cases hA : inI A
    · have hSA : topSet A = S₀ := (h_interval A W₀ hA.1 hA.2).2
      by_cases hxA : x ∈ A
      · simp [topSet', hA, hxA, hSA]
      · simp [topSet', hA, hxA, hSA, Finset.erase_subset]
    · simp [topSet', hA]
  · refine Finset.sum_lt_sum ?_ ⟨W₀, Finset.mem_univ W₀, ?_⟩
    · intro U _
      by_cases hU : inI U
      · have hid := h_interval U W₀ hU.1 hU.2
        by_cases hxU : x ∈ U
        · simp only [botSet', topSet', hU, hxU, ↓reduceIte, hid.1, hid.2]
          rw [Finset.card_insert_of_notMem hx.2]
          change #S₀ - (#B₀ + 1) ≤ #S₀ - #B₀
          omega
        · simp only [botSet', topSet', hU, hxU, ↓reduceIte, hid.1, hid.2]
          rw [Finset.card_erase_of_mem hx.1]
          change (#S₀ - 1) - #B₀ ≤ #S₀ - #B₀
          omega
      · simp [botSet', topSet', hU]
    · have hW₀_in : inI W₀ := h_mem W₀
      by_cases hxW₀ : x ∈ W₀
      · simp only [botSet', topSet', hW₀_in, hxW₀, ↓reduceIte]
        rw [Finset.card_insert_of_notMem hx.2]
        change #S₀ - (#B₀ + 1) < #S₀ - #B₀
        omega
      · simp only [botSet', topSet', hW₀_in, hxW₀, ↓reduceIte]
        rw [Finset.card_erase_of_mem hx.1]
        change (#S₀ - 1) - #B₀ < #S₀ - #B₀
        omega

/-- Boolean-cube interval-partition upper bound: for any interval partition `(botSet, topSet)` of
`Finset (Fin M)` of order `#(botSet W) ≤ d`, the number of `N`-subsets `A` with
`k ≤ M - #(topSet A)` is at most `hypergeomScenarioTail M N d k`. -/
theorem card_powersetCard_compl_topSet_ge_le
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k)
    {botSet topSet : Finset (Fin M) → Finset (Fin M)}
    (h_mem : ∀ W, botSet W ⊆ W ∧ W ⊆ topSet W)
    (h_card : ∀ W, #(botSet W) ≤ d)
    (h_interval : ∀ U W, botSet W ⊆ U → U ⊆ topSet W →
      botSet U = botSet W ∧ topSet U = topSet W) :
    #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet A)} ≤
      hypergeomScenarioTail M N d k := by
  suffices ∀ (P : ℕ) (botSet topSet : Finset (Fin M) → Finset (Fin M)),
      (∀ W, botSet W ⊆ W ∧ W ⊆ topSet W) →
      (∀ W, #(botSet W) ≤ d) →
      (∀ U W, botSet W ⊆ U → U ⊆ topSet W → botSet U = botSet W ∧ topSet U = topSet W) →
      (∑ U : Finset (Fin M), (#(topSet U) - #(botSet U))) = P →
      #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet A)} ≤
        hypergeomScenarioTail M N d k by
    exact this _ botSet topSet h_mem h_card h_interval rfl
  intro P
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    intro botSet topSet h_mem h_card h_interval hP
    by_cases hexact : ∀ W : Finset (Fin M), d ≤ #W → #(botSet W) = d
    · exact (card_powersetCard_compl_topSet_eq hd hdN hNM hk h_mem hexact h_interval).le
    · push Not at hexact
      obtain ⟨W₀, hW₀_ge, hW₀_ne⟩ := hexact
      have hW₀_lt : #(botSet W₀) < d := lt_of_le_of_ne (h_card W₀) hW₀_ne
      obtain ⟨botSet', topSet', h_mem', h_card', h_int', h_sub, h_lt⟩ :=
        exists_split_interval_partition h_mem h_card h_interval hW₀_ge hW₀_lt
      rw [hP] at h_lt
      have hmono :
          #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet A)} ≤
            #{A ∈ (Finset.univ : Finset (Fin M)).powersetCard N | k ≤ M - #(topSet' A)} := by
        refine Finset.card_le_card fun A hA ↦ ?_
        simp only [Finset.mem_filter] at hA ⊢
        have hle : #(topSet' A) ≤ #(topSet A) := Finset.card_le_card (h_sub A)
        exact ⟨hA.1, le_trans hA.2 (Nat.sub_le_sub_left hle M)⟩
      exact hmono.trans (ih _ h_lt botSet' topSet' h_mem' h_card' h_int' rfl)

/-! ### Asymptotic convergence of hypergeometric scenario tails to binomial scenario tails -/

/-- Real falling-factorial representation `(r! : ℝ) * (n.choose r : ℝ) = ∏ j ∈ range r, (n - j)`. -/
private lemma factorial_mul_choose_eq_prod_sub (n r : ℕ) :
    (r.factorial : ℝ) * (n.choose r : ℝ) = ∏ j ∈ Finset.range r, ((n : ℝ) - (j : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h := Nat.choose_succ_right_eq n r
    rcases lt_or_ge n r with hnr | hrn
    · have h1 : n.choose r = 0 := Nat.choose_eq_zero_of_lt hnr
      have h2 : n.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]
    · have hcast : ((n.choose (r + 1) * (r + 1) : ℕ) : ℝ) = ((n.choose r * (n - r) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast [Nat.cast_sub hrn] at hcast
      rw [Nat.factorial_succ]
      push_cast
      linear_combination (r.factorial : ℝ) * hcast

/-- Finite-range product limit helper on `ℝ`. -/
private lemma tendsto_prod_range {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (r : ℕ)
    (hf : ∀ j ∈ Finset.range r, Tendsto (fun M ↦ f j M) atTop (nhds (g j))) :
    Tendsto (fun M ↦ ∏ j ∈ Finset.range r, f j M) atTop (nhds (∏ j ∈ Finset.range r, g j)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Finset.prod_range_succ]
    refine (ih fun j hj ↦ hf j (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))).mul
      (hf r (Finset.mem_range.mpr (Nat.lt_succ_self r)))

/-- Finite-range sum limit helper on `ℝ`. -/
private lemma tendsto_sum_range {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (d : ℕ)
    (hf : ∀ i ∈ Finset.range d, Tendsto (fun M ↦ f i M) atTop (nhds (g i))) :
    Tendsto (fun M ↦ ∑ i ∈ Finset.range d, f i M) atTop (nhds (∑ i ∈ Finset.range d, g i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Finset.sum_range_succ]
    refine (ih fun i hi ↦ hf i (Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))).add
      (hf d (Finset.mem_range.mpr (Nat.lt_succ_self d)))

/-- Normalized polynomial limit `(n M).choose r / M ^ r → c ^ r / r!` whenever `n M / M → c`. -/
private lemma tendsto_choose_div_pow
    {n : ℕ → ℕ} {c : ℝ} (r : ℕ)
    (hn : Tendsto (fun M ↦ (n M : ℝ) / (M : ℝ)) atTop (nhds c)) :
    Tendsto (fun M ↦ ((n M).choose r : ℝ) / (M : ℝ) ^ r) atTop
      (nhds (c ^ r / (r.factorial : ℝ))) := by
  have hprod :
      Tendsto (fun M : ℕ ↦ (∏ j ∈ Finset.range r, ((n M : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ))) /
          (r.factorial : ℝ))
        atTop (nhds ((∏ _j ∈ Finset.range r, (c - 0)) / (r.factorial : ℝ))) := by
    refine Tendsto.div_const ?_ _
    refine tendsto_prod_range r fun j _ ↦ hn.sub ?_
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simp only [sub_zero, Finset.prod_const, Finset.card_range] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hfac0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hprod_eq :
      ∏ j ∈ Finset.range r, ((n M : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ)) =
        (∏ j ∈ Finset.range r, ((n M : ℝ) - (j : ℝ))) / (M : ℝ) ^ r := by
    calc
      ∏ j ∈ Finset.range r, ((n M : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ))
        = ∏ j ∈ Finset.range r, (((n M : ℝ) - (j : ℝ)) / (M : ℝ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [sub_div]
      _ = (∏ j ∈ Finset.range r, ((n M : ℝ) - (j : ℝ))) / ∏ _j ∈ Finset.range r, (M : ℝ) :=
          Finset.prod_div_distrib _ _
      _ = (∏ j ∈ Finset.range r, ((n M : ℝ) - (j : ℝ))) / (M : ℝ) ^ r := by
          simp
  rw [hprod_eq, ← factorial_mul_choose_eq_prod_sub]
  field_simp [hM0, hfac0]

/-- Limit `(M - k M - i : ℕ) / M → 1 - ε` under truncated natural subtraction when `ε ≤ 1`. -/
private lemma tendsto_natSub_div_atTop
    {k : ℕ → ℕ} {ε : ℝ} (hε1 : ε ≤ 1) (i : ℕ)
    (hk_lim : Tendsto (fun M ↦ (k M : ℝ) / (M : ℝ)) atTop (nhds ε)) :
    Tendsto (fun M : ℕ ↦ ((M - k M - i : ℕ) : ℝ) / (M : ℝ)) atTop (nhds (1 - ε)) := by
  have h_in : Tendsto (fun M : ℕ ↦ 1 - (k M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ))
      atTop (nhds (1 - ε - 0)) :=
    (tendsto_const_nhds.sub hk_lim).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h_in
  have h_max := h_in.max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [max_eq_left (sub_nonneg.mpr hε1)] at h_max
  refine h_max.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  rcases le_or_gt (k M + i) M with hle | hgt
  · have hcast : ((M - k M - i : ℕ) : ℝ) = (M : ℝ) - (k M : ℝ) - (i : ℝ) := by
      rw [Nat.sub_sub, Nat.cast_sub hle, Nat.cast_add]; ring
    have hdiv : ((M : ℝ) - (k M : ℝ) - (i : ℝ)) / (M : ℝ) =
        1 - (k M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ) := by field_simp [hM_ne]
    have hnonneg : 0 ≤ 1 - (k M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ) := by
      rw [← hdiv, ← hcast]; exact div_nonneg (Nat.cast_nonneg _) hM_pos.le
    rw [hcast, hdiv, max_eq_left hnonneg]
  · have hzero : M - k M - i = 0 := by omega
    have hneg : 1 - (k M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ) ≤ 0 := by
      have hlt_real : (M : ℝ) < (k M : ℝ) + (i : ℝ) := by exact_mod_cast hgt
      have hdiv : 1 - (k M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ) =
          ((M : ℝ) - ((k M : ℝ) + (i : ℝ))) / (M : ℝ) := by field_simp [hM_ne]; ring
      rw [hdiv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hM_pos.le
    simp [hzero, max_eq_right hneg]

/-- Asymptotic convergence `hypergeomScenarioTail M N d (k M) / M.choose N →
scenarioBinomialTail N d ε` as `M → ∞` whenever `1 ≤ k M ≤ M` eventually and
`k M / M → ε ∈ [0, 1]`. -/
theorem tendsto_hypergeomScenarioTail_div_choose
    {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {k : ℕ → ℕ} (hk1 : ∀ᶠ M in Filter.atTop, 1 ≤ k M ∧ k M ≤ M)
    (hk_lim : Filter.Tendsto (fun M ↦ (k M : ℝ) / (M : ℝ)) Filter.atTop (nhds ε)) :
    Filter.Tendsto
      (fun M ↦ (hypergeomScenarioTail M N d (k M) : ℝ) / (M.choose N : ℝ))
      Filter.atTop (nhds (scenarioBinomialTail N d ε)) := by
  have hM_lim : Tendsto (fun M : ℕ ↦ (M.choose N : ℝ) / (M : ℝ) ^ N) atTop
      (nhds (1 / (N.factorial : ℝ))) := by
    simpa only [one_pow] using tendsto_choose_div_pow N
      ((tendsto_const_nhds (x := (1 : ℝ))).congr' (by
        filter_upwards [eventually_gt_atTop 0] with M hM
        exact (div_self (Nat.cast_ne_zero.mpr hM.ne')).symm))
  have hNfac_ne : (1 : ℝ) / (N.factorial : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
  have hterm : ∀ i ∈ Finset.range d,
      Tendsto (fun M : ℕ ↦
        (((k M - 1 + i).choose i : ℝ) * ((M - k M - i).choose (N - i) : ℝ)) /
          (M.choose N : ℝ))
        atTop (nhds ((N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i))) := by
    intro i hi
    have hiN : i ≤ N := le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hdN)
    have ha : Tendsto (fun M : ℕ ↦ ((k M - 1 + i : ℕ) : ℝ) / (M : ℝ)) atTop (nhds ε) := by
      have h_in : Tendsto (fun M : ℕ ↦ (k M : ℝ) / (M : ℝ) - 1 / (M : ℝ))
          atTop (nhds (ε - 0)) :=
        hk_lim.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h_in
      have h_max := (h_in.max (tendsto_const_nhds (x := (0 : ℝ)))).add
        ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      rw [max_eq_left hε0, add_zero] at h_max
      refine h_max.congr' ?_
      filter_upwards [hk1, eventually_gt_atTop 0] with M hM1 hM0
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
      have hnonneg : 0 ≤ (k M : ℝ) / (M : ℝ) - 1 / (M : ℝ) := by
        rw [← sub_div]
        exact div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hM1.1)) hM_pos.le
      rw [max_eq_left hnonneg, Nat.cast_add, Nat.cast_sub hM1.1, Nat.cast_one]
      field_simp [hM_pos.ne']
    have hb := tendsto_natSub_div_atTop hε1 i hk_lim
    have h_quot := ((tendsto_choose_div_pow i ha).mul (tendsto_choose_div_pow (N - i) hb)).div
      hM_lim hNfac_ne
    have h_target :
        (ε ^ i / (i.factorial : ℝ) * ((1 - ε) ^ (N - i) / ((N - i).factorial : ℝ))) /
            (1 / (N.factorial : ℝ)) =
          (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) := by
      have hi_fac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hNi_fac : ((N - i).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - i))
      have hN_fac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hchoose : (N.choose i : ℝ) * (i.factorial : ℝ) * ((N - i).factorial : ℝ) =
          (N.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiN
      field_simp [hi_fac, hNi_fac, hN_fac]
      linear_combination ε ^ i * (1 - ε) ^ (N - i) * hchoose.symm
    rw [h_target] at h_quot
    refine h_quot.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM0
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0.ne'
    have hpow_eq : (M : ℝ) ^ i * (M : ℝ) ^ (N - i) = (M : ℝ) ^ N := by
      rw [← pow_add, Nat.add_sub_of_le hiN]
    change (((k M - 1 + i).choose i : ℝ) / (M : ℝ) ^ i *
        (((M - k M - i).choose (N - i) : ℝ) / (M : ℝ) ^ (N - i))) /
        ((M.choose N : ℝ) / (M : ℝ) ^ N) = _
    rw [div_mul_div_comm, hpow_eq]
    exact div_div_div_cancel_right₀ (pow_ne_zero N hM_ne) _ _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [scenarioBinomialTail_def]
  refine (tendsto_sum_range (m + 1) hterm).congr fun M ↦ ?_
  simp only [hypergeomScenarioTail_def, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul]

end PaperLib.ChanceConstrained
