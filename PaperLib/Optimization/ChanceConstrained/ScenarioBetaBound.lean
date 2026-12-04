module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Scenario-Approach Binomial-Beta Tail and Expected-Violation Identities

Reusable analytic and combinatorial infrastructure for the scenario-approach binomial tail
probability bound, its exact Beta density derivative, first-moment expectations, and
relative-variation-distance (RVD) rescaled expected-violation identities:

1. **Binomial PMF polynomial**: `ChanceConstrained.binomPMF`, nonnegativity on `[0, 1]`, unit sum
   over `{0, ..., N}`, endpoint values at `0` and `1`, and continuity.
2. **Scenario-approach binomial tail bound**: `ChanceConstrained.scenarioTailBound` as the partial
   binomial sum `∑ i ∈ Finset.range d, binomPMF N i ε`, boundary values at `d = 0`, `ε = 0`, and
   `ε = 1`, `[0, 1]` range bounds, and continuity.
3. **Scenario-approach Beta density**: `ChanceConstrained.scenarioBetaDensity`, telescoping
   derivative identity `ChanceConstrained.hasDerivAt_one_sub_scenarioTailBound`, unit mass
   `ChanceConstrained.integral_scenarioBetaDensity`, first moment
   `ChanceConstrained.integral_mul_scenarioBetaDensity`, and direct tail integral
   `ChanceConstrained.integral_scenarioTailBound`.
4. **RVD-rescaled Beta density and expected violation**: `ChanceConstrained.rvdScenarioBetaDensity`,
   scaling identity, chain-rule derivative
   `ChanceConstrained.hasDerivAt_one_sub_scenarioTailBound_div`, closed-form RVD Beta first moment
   `ChanceConstrained.integral_mul_rvdScenarioBetaDensity` via binomial expansion of
   `(1 - M⁻¹) + M⁻¹ * (1 - ε)`, and combined expected-violation integral
   `ChanceConstrained.integral_scenarioTailBound_div`.

## Main declarations

- `ChanceConstrained.binomPMF`, `ChanceConstrained.binomPMF_def`,
  `ChanceConstrained.binomPMF_nonneg`, `ChanceConstrained.sum_binomPMF_eq_one`,
  `ChanceConstrained.binomPMF_zero_right`, `ChanceConstrained.binomPMF_one_right`,
  `ChanceConstrained.continuous_binomPMF`.
- `ChanceConstrained.scenarioTailBound`, `ChanceConstrained.scenarioTailBound_def`,
  `ChanceConstrained.scenarioTailBound_zero_dim`, `ChanceConstrained.scenarioTailBound_at_zero`,
  `ChanceConstrained.scenarioTailBound_at_one`, `ChanceConstrained.scenarioTailBound_nonneg`,
  `ChanceConstrained.scenarioTailBound_le_one`, `ChanceConstrained.continuous_scenarioTailBound`.
- `ChanceConstrained.scenarioBetaDensity`, `ChanceConstrained.scenarioBetaDensity_def`,
  `ChanceConstrained.scenarioBetaDensity_zero_dim`, `ChanceConstrained.scenarioBetaDensity_nonneg`,
  `ChanceConstrained.continuous_scenarioBetaDensity`,
  `ChanceConstrained.hasDerivAt_one_sub_scenarioTailBound`,
  `ChanceConstrained.integral_scenarioBetaDensity`,
  `ChanceConstrained.integral_mul_scenarioBetaDensity`,
  `ChanceConstrained.integral_scenarioTailBound`.
- `ChanceConstrained.rvdScenarioBetaDensity`, `ChanceConstrained.rvdScenarioBetaDensity_def`,
  `ChanceConstrained.rvdScenarioBetaDensity_zero_dim`,
  `ChanceConstrained.rvdScenarioBetaDensity_eq_div_mul`,
  `ChanceConstrained.continuous_rvdScenarioBetaDensity`,
  `ChanceConstrained.hasDerivAt_one_sub_scenarioTailBound_div`,
  `ChanceConstrained.integral_mul_rvdScenarioBetaDensity`,
  `ChanceConstrained.integral_scenarioTailBound_div`,
  `ChanceConstrained.scenarioBetaBound_witness_two_one_two`.
-/

@[expose] public section

namespace ChanceConstrained

/-! ### 1. Binomial PMF polynomial -/

section BinomPMF

/-- Binomial PMF polynomial `(N.choose l : ℝ) * α ^ l * (1 - α) ^ (N - l)`. -/
def binomPMF (N l : ℕ) (α : ℝ) : ℝ :=
  (N.choose l : ℝ) * α ^ l * (1 - α) ^ (N - l)

/-- Definitional unfolding of `binomPMF`. -/
theorem binomPMF_def (N l : ℕ) (α : ℝ) :
    binomPMF N l α = (N.choose l : ℝ) * α ^ l * (1 - α) ^ (N - l) := rfl

/-- Nonnegativity of `binomPMF N l α` for `0 ≤ α ≤ 1`. -/
theorem binomPMF_nonneg {N l : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    0 ≤ binomPMF N l α :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)) (pow_nonneg (sub_nonneg.mpr h1) _)

/-- Total-mass identity: summing `binomPMF N i α` over `i ∈ Finset.range (N + 1)` gives `1` for
every `α : ℝ`. -/
theorem sum_binomPMF_eq_one (N : ℕ) (α : ℝ) :
    ∑ i ∈ Finset.range (N + 1), binomPMF N i α = 1 := by
  have h := (add_pow α (1 - α) N).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [binomPMF_def]
  ring

/-- Evaluation of `binomPMF N l` at `0`: equals `1` if `l = 0` and `0` otherwise. -/
theorem binomPMF_zero_right (N l : ℕ) :
    binomPMF N l 0 = if l = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [binomPMF_def]
  · simp [binomPMF_def, hl.ne']

/-- Evaluation of `binomPMF N l` at `1` for `l ≤ N`: equals `1` if `l = N` and `0` otherwise. -/
theorem binomPMF_one_right {N l : ℕ} (hl : l ≤ N) :
    binomPMF N l 1 = if l = N then 1 else 0 := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · simp [binomPMF_def]
  · have hsub : 0 < N - l := Nat.sub_pos_of_lt hlt
    simp [binomPMF_def, hlt.ne, hsub.ne']

/-- Continuity of `α ↦ binomPMF N l α` on `ℝ`. -/
theorem continuous_binomPMF (N l : ℕ) : Continuous (binomPMF N l) := by
  rw [show binomPMF N l = fun α ↦ (N.choose l : ℝ) * α ^ l * (1 - α) ^ (N - l) from
    funext (binomPMF_def N l)]
  fun_prop

end BinomPMF

/-! ### 2. Scenario-approach binomial tail bound -/

section ScenarioTailBound

/-- Scenario-approach binomial tail bound `∑ i ∈ Finset.range d, binomPMF N i ε`. -/
def scenarioTailBound (N d : ℕ) (ε : ℝ) : ℝ :=
  ∑ i ∈ Finset.range d, binomPMF N i ε

/-- Definitional unfolding of `scenarioTailBound`. -/
theorem scenarioTailBound_def (N d : ℕ) (ε : ℝ) :
    scenarioTailBound N d ε = ∑ i ∈ Finset.range d, binomPMF N i ε := rfl

/-- Zero-dimension evaluation of `scenarioTailBound`: `scenarioTailBound N 0 ε = 0`. -/
@[simp, grind =]
theorem scenarioTailBound_zero_dim (N : ℕ) (ε : ℝ) :
    scenarioTailBound N 0 ε = 0 := by
  simp [scenarioTailBound_def]

/-- Evaluation of `scenarioTailBound N d` at `0` for `1 ≤ d`: equals `1`. -/
theorem scenarioTailBound_at_zero {N d : ℕ} (hd : 1 ≤ d) :
    scenarioTailBound N d 0 = 1 := by
  rw [scenarioTailBound_def]
  simp_rw [binomPMF_zero_right]
  rw [Finset.sum_ite_eq' (Finset.range d) 0 (fun _ ↦ (1 : ℝ)),
    ite_eq_left (Finset.mem_range.mpr hd)]

/-- Evaluation of `scenarioTailBound N d` at `1` for `d ≤ N`: equals `0`. -/
theorem scenarioTailBound_at_one {N d : ℕ} (hdN : d ≤ N) :
    scenarioTailBound N d 1 = 0 := by
  rw [scenarioTailBound_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hiN : i < N := lt_of_lt_of_le (Finset.mem_range.mp hi) hdN
  rw [binomPMF_one_right hiN.le, ite_eq_right hiN.ne]

/-- Nonnegativity of `scenarioTailBound N d ε` for `0 ≤ ε ≤ 1`. -/
theorem scenarioTailBound_nonneg {N d : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    0 ≤ scenarioTailBound N d ε := by
  rw [scenarioTailBound_def]
  exact Finset.sum_nonneg fun _ _ ↦ binomPMF_nonneg h0 h1

/-- Upper bound `scenarioTailBound N d ε ≤ 1` for `d ≤ N + 1` and `0 ≤ ε ≤ 1`. -/
theorem scenarioTailBound_le_one {N d : ℕ} (hdN : d ≤ N + 1) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    scenarioTailBound N d ε ≤ 1 := by
  rw [scenarioTailBound_def, ← sum_binomPMF_eq_one N ε]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdN) fun _ _ _ ↦
    binomPMF_nonneg h0 h1

/-- Continuity of `ε ↦ scenarioTailBound N d ε` on `ℝ`. -/
theorem continuous_scenarioTailBound (N d : ℕ) : Continuous (scenarioTailBound N d) := by
  rw [show scenarioTailBound N d = fun ε ↦ ∑ i ∈ Finset.range d, binomPMF N i ε from
    funext (scenarioTailBound_def N d)]
  exact continuous_finsetSum _ fun i _ ↦ continuous_binomPMF N i

end ScenarioTailBound

/-! ### 3. Scenario-approach Beta density and moment identities -/

section ScenarioBetaDensity

/-- Scenario-approach Beta density
`(d : ℝ) * (N.choose d : ℝ) * ε ^ (d - 1) * (1 - ε) ^ (N - d)`. -/
def scenarioBetaDensity (N d : ℕ) (ε : ℝ) : ℝ :=
  (d : ℝ) * (N.choose d : ℝ) * ε ^ (d - 1) * (1 - ε) ^ (N - d)

/-- Definitional unfolding of `scenarioBetaDensity`. -/
theorem scenarioBetaDensity_def (N d : ℕ) (ε : ℝ) :
    scenarioBetaDensity N d ε =
      (d : ℝ) * (N.choose d : ℝ) * ε ^ (d - 1) * (1 - ε) ^ (N - d) := rfl

/-- Zero-dimension evaluation of `scenarioBetaDensity`: `scenarioBetaDensity N 0 ε = 0`. -/
@[simp, grind =]
theorem scenarioBetaDensity_zero_dim (N : ℕ) (ε : ℝ) :
    scenarioBetaDensity N 0 ε = 0 := by
  simp [scenarioBetaDensity_def]

/-- Nonnegativity of `scenarioBetaDensity N d ε` for `0 ≤ ε ≤ 1`. -/
theorem scenarioBetaDensity_nonneg {N d : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    0 ≤ scenarioBetaDensity N d ε :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg h0 _))
    (pow_nonneg (sub_nonneg.mpr h1) _)

/-- Continuity of `ε ↦ scenarioBetaDensity N d ε` on `ℝ`. -/
theorem continuous_scenarioBetaDensity (N d : ℕ) : Continuous (scenarioBetaDensity N d) := by
  rw [show scenarioBetaDensity N d =
      fun ε ↦ (d : ℝ) * (N.choose d : ℝ) * ε ^ (d - 1) * (1 - ε) ^ (N - d) from
    funext (scenarioBetaDensity_def N d)]
  fun_prop

private lemma hasDerivAt_binomPMF_of_lt {N i : ℕ} (hi : i < N) (ε : ℝ) :
    HasDerivAt (binomPMF N i)
      (scenarioBetaDensity N i ε - scenarioBetaDensity N (i + 1) ε) ε := by
  have hsub1 : N - i - 1 = N - (i + 1) := Nat.sub_sub N i 1
  have hchoose : (N.choose i : ℝ) * ((N - i : ℕ) : ℝ) =
      ((i + 1 : ℕ) : ℝ) * (N.choose (i + 1) : ℝ) := by
    exact_mod_cast (Nat.choose_succ_right_eq N i).symm.trans (mul_comm _ _)
  have h1sub : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (N - i))
      (((N - i : ℕ) : ℝ) * (1 - ε) ^ (N - (i + 1)) * (-1)) ε := by
    rw [← hsub1]
    exact ((hasDerivAt_id ε).const_sub (1 : ℝ)).pow (N - i)
  cases i with
  | zero =>
    have hfn : binomPMF N 0 = fun t : ℝ ↦ (1 - t) ^ N := funext fun t ↦ by
      simp [binomPMF_def]
    rw [hfn]
    convert h1sub using 1
    simp [scenarioBetaDensity_def, Nat.choose_one_right]
  | succ k =>
    have hfn : binomPMF N (k + 1) =
        fun t : ℝ ↦ (N.choose (k + 1) : ℝ) * (t ^ (k + 1) * (1 - t) ^ (N - (k + 1))) :=
      funext fun t ↦ by rw [binomPMF_def, mul_assoc]
    rw [hfn]
    have hderiv := ((hasDerivAt_pow (k + 1) ε).mul h1sub).const_mul (N.choose (k + 1) : ℝ)
    convert hderiv using 1
    simp only [scenarioBetaDensity_def, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hchoose' : (N.choose (k + 1) : ℝ) * ((N - (k + 1) : ℕ) : ℝ) =
        ((k + 1 + 1 : ℕ) : ℝ) * (N.choose (k + 2) : ℝ) := hchoose
    push_cast at hchoose'
    linear_combination (1 - ε) ^ (N - (k + 2)) * ε ^ (k + 1) * hchoose'

/-- Telescoping derivative identity: for `1 ≤ d ≤ N`, the derivative of
`t ↦ 1 - scenarioTailBound N d t` at `ε` is `scenarioBetaDensity N d ε`. -/
theorem hasDerivAt_one_sub_scenarioTailBound {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (ε : ℝ) :
    HasDerivAt (fun t ↦ 1 - scenarioTailBound N d t) (scenarioBetaDensity N d ε) ε := by
  cases d with
  | zero => exact absurd hd (by omega)
  | succ d =>
    have hsum : HasDerivAt (scenarioTailBound N (d + 1))
        (∑ i ∈ Finset.range (d + 1),
          (scenarioBetaDensity N i ε - scenarioBetaDensity N (i + 1) ε)) ε := by
      have hfn : scenarioTailBound N (d + 1) =
          fun t ↦ ∑ i ∈ Finset.range (d + 1), binomPMF N i t :=
        funext (scenarioTailBound_def N (d + 1))
      rw [hfn]
      exact HasDerivAt.fun_sum fun i hi ↦
        hasDerivAt_binomPMF_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hdN) ε
    have htele : ∑ i ∈ Finset.range (d + 1),
        (scenarioBetaDensity N i ε - scenarioBetaDensity N (i + 1) ε) =
        -scenarioBetaDensity N (d + 1) ε := by
      rw [Finset.sum_range_sub' (fun i ↦ scenarioBetaDensity N i ε) (d + 1),
        scenarioBetaDensity_zero_dim, zero_sub]
    rw [htele] at hsum
    simpa using hsum.const_sub (1 : ℝ)

/-- Unit mass of `scenarioBetaDensity N d` over `[0, 1]` for `1 ≤ d ≤ N`. -/
theorem integral_scenarioBetaDensity {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∫ ε in (0 : ℝ)..1, scenarioBetaDensity N d ε = 1 := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_one_sub_scenarioTailBound hd hdN t)
    ((continuous_scenarioBetaDensity N d).intervalIntegrable 0 1)
  rw [hint, scenarioTailBound_at_one hdN, scenarioTailBound_at_zero hd]
  norm_num

private lemma mul_scenarioBetaDensity_eq {N d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    ε * scenarioBetaDensity N d ε =
      ((d : ℝ) / ((N : ℝ) + 1)) * scenarioBetaDensity (N + 1) (d + 1) ε := by
  have hpow : ε * ε ^ (d - 1) = ε ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hchoose : ((N : ℝ) + 1) * (N.choose d : ℝ) =
      ((N + 1).choose (d + 1) : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N d
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [scenarioBetaDensity_def, scenarioBetaDensity_def, Nat.add_sub_cancel,
    Nat.add_sub_add_right]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    ε * ((d : ℝ) * (N.choose d : ℝ) * ε ^ (d - 1) * (1 - ε) ^ (N - d))
        = (d : ℝ) * (N.choose d : ℝ) * (ε * ε ^ (d - 1)) * (1 - ε) ^ (N - d) := by ring
    _ = (d : ℝ) * (N.choose d : ℝ) * ε ^ d * (1 - ε) ^ (N - d) := by rw [hpow]
    _ = (d : ℝ) / ((N : ℝ) + 1) *
          (((N : ℝ) + 1) * (N.choose d : ℝ) * ε ^ d * (1 - ε) ^ (N - d)) := by
        rw [← mul_assoc ((d : ℝ) / ((N : ℝ) + 1)), ← mul_assoc ((d : ℝ) / ((N : ℝ) + 1)),
          ← mul_assoc ((d : ℝ) / ((N : ℝ) + 1)), div_mul_cancel₀ _ hN]
    _ = (d : ℝ) / ((N : ℝ) + 1) *
          (((d : ℝ) + 1) * ((N + 1).choose (d + 1) : ℝ) * ε ^ d * (1 - ε) ^ (N - d)) := by
        rw [hchoose]
        ring

/-- First moment of `scenarioBetaDensity N d` over `[0, 1]` for `1 ≤ d ≤ N`: equals
`d / (N + 1)`. -/
theorem integral_mul_scenarioBetaDensity {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∫ ε in (0 : ℝ)..1, ε * scenarioBetaDensity N d ε = (d : ℝ) / ((N : ℝ) + 1) := by
  have hfn : (fun ε ↦ ε * scenarioBetaDensity N d ε) =
      fun ε ↦ ((d : ℝ) / ((N : ℝ) + 1)) * scenarioBetaDensity (N + 1) (d + 1) ε :=
    funext (mul_scenarioBetaDensity_eq hd)
  rw [hfn, intervalIntegral.integral_const_mul,
    integral_scenarioBetaDensity (Nat.le_add_left 1 d) (Nat.add_le_add_right hdN 1), mul_one]

/-- Direct integral of `scenarioTailBound N d` over `[0, 1]` for `d ≤ N`: equals `d / (N + 1)`. -/
theorem integral_scenarioTailBound {N d : ℕ} (hdN : d ≤ N) :
    ∫ ε in (0 : ℝ)..1, scenarioTailBound N d ε = (d : ℝ) / ((N : ℝ) + 1) := by
  cases d with
  | zero => simp
  | succ d =>
    have hd : 1 ≤ d + 1 := Nat.succ_pos d
    have huv := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun t ↦ t) (u' := fun _ ↦ (1 : ℝ))
      (v := scenarioTailBound N (d + 1)) (v' := fun t ↦ -scenarioBetaDensity N (d + 1) t)
      (fun t _ ↦ hasDerivAt_id t)
      (fun t _ ↦ by
        have h := (hasDerivAt_one_sub_scenarioTailBound hd hdN t).const_sub (1 : ℝ)
        simpa [sub_sub_cancel] using h)
      (continuous_const.intervalIntegrable 0 1)
      ((continuous_scenarioBetaDensity N (d + 1)).neg.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, sub_zero, scenarioTailBound_at_one hdN, mul_zero,
      mul_neg, intervalIntegral.integral_neg] at huv
    linarith [integral_mul_scenarioBetaDensity hd hdN]

end ScenarioBetaDensity

/-! ### 4. RVD-scaled Scenario Beta density and expected-violation integral -/

section RVDScenarioBeta

/-- RVD-rescaled scenario-approach Beta density
`(d : ℝ) / M * (N.choose d : ℝ) * (ε / M) ^ (d - 1) * (1 - ε / M) ^ (N - d)`. -/
noncomputable def rvdScenarioBetaDensity (N d : ℕ) (M : ℝ) (ε : ℝ) : ℝ :=
  (d : ℝ) / M * (N.choose d : ℝ) * (ε / M) ^ (d - 1) * (1 - ε / M) ^ (N - d)

/-- Definitional unfolding of `rvdScenarioBetaDensity`. -/
theorem rvdScenarioBetaDensity_def (N d : ℕ) (M : ℝ) (ε : ℝ) :
    rvdScenarioBetaDensity N d M ε =
      (d : ℝ) / M * (N.choose d : ℝ) * (ε / M) ^ (d - 1) * (1 - ε / M) ^ (N - d) := rfl

/-- Zero-dimension evaluation of `rvdScenarioBetaDensity`: `rvdScenarioBetaDensity N 0 M ε = 0`. -/
@[simp, grind =]
theorem rvdScenarioBetaDensity_zero_dim (N : ℕ) (M ε : ℝ) :
    rvdScenarioBetaDensity N 0 M ε = 0 := by
  simp [rvdScenarioBetaDensity_def]

/-- Scaling relation `rvdScenarioBetaDensity N d M ε = M⁻¹ * scenarioBetaDensity N d (ε / M)`. -/
theorem rvdScenarioBetaDensity_eq_div_mul (N d : ℕ) (M ε : ℝ) :
    rvdScenarioBetaDensity N d M ε = M⁻¹ * scenarioBetaDensity N d (ε / M) := by
  rw [rvdScenarioBetaDensity_def, scenarioBetaDensity_def, div_eq_mul_inv]
  ring

/-- Continuity of `ε ↦ rvdScenarioBetaDensity N d M ε` on `ℝ`. -/
theorem continuous_rvdScenarioBetaDensity (N d : ℕ) (M : ℝ) :
    Continuous (rvdScenarioBetaDensity N d M) := by
  rw [show rvdScenarioBetaDensity N d M = fun ε ↦ M⁻¹ * scenarioBetaDensity N d (ε / M) from
    funext (rvdScenarioBetaDensity_eq_div_mul N d M)]
  exact continuous_const.mul ((continuous_scenarioBetaDensity N d).comp (continuous_id.div_const M))

/-- Chain-rule derivative identity: for `1 ≤ d ≤ N` and `M ≠ 0`, the derivative of
`t ↦ 1 - scenarioTailBound N d (t / M)` at `ε` is `rvdScenarioBetaDensity N d M ε`. -/
theorem hasDerivAt_one_sub_scenarioTailBound_div {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {M : ℝ} (hM : M ≠ 0) (ε : ℝ) :
    HasDerivAt (fun t ↦ 1 - scenarioTailBound N d (t / M))
      (rvdScenarioBetaDensity N d M ε) ε := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / M) M⁻¹ ε := by
    have hq := (hasDerivAt_id ε).fun_div (hasDerivAt_const ε M) hM
    exact hq.congr_deriv (by simp; field_simp [hM])
  have hcomp := (hasDerivAt_one_sub_scenarioTailBound hd hdN (ε / M)).comp ε hdiv
  rw [mul_comm, ← rvdScenarioBetaDensity_eq_div_mul] at hcomp
  exact hcomp

private lemma mul_rvdScenarioBetaDensity_eq_sum {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {M : ℝ} (hM : M ≠ 0) (ε : ℝ) :
    ε * rvdScenarioBetaDensity N d M ε =
      ∑ i ∈ Finset.Icc d N, binomPMF N i M⁻¹ * (ε * scenarioBetaDensity i d ε) := by
  have hpow_d : (ε / M) * (ε / M) ^ (d - 1) = (ε / M) ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hsplit : 1 - ε / M = M⁻¹ * (1 - ε) + (1 - M⁻¹) := by
    rw [div_eq_mul_inv]
    ring
  have hmain : ε * rvdScenarioBetaDensity N d M ε =
      (d : ℝ) * (N.choose d : ℝ) * (ε / M) ^ d *
        (M⁻¹ * (1 - ε) + (1 - M⁻¹)) ^ (N - d) := by
    rw [rvdScenarioBetaDensity_def, ← hsplit]
    calc
      ε * ((d : ℝ) / M * (N.choose d : ℝ) * (ε / M) ^ (d - 1) * (1 - ε / M) ^ (N - d))
          = (d : ℝ) * (N.choose d : ℝ) * ((ε / M) * (ε / M) ^ (d - 1)) *
              (1 - ε / M) ^ (N - d) := by ring
      _ = (d : ℝ) * (N.choose d : ℝ) * (ε / M) ^ d * (1 - ε / M) ^ (N - d) := by
          rw [hpow_d]
  rw [hmain, add_pow (M⁻¹ * (1 - ε)) (1 - M⁻¹) (N - d), Finset.mul_sum]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have hlen : N + 1 - d = N - d + 1 := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ N - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub1 : N - (d + j) = N - d - j := (Nat.sub_sub N d j).symm
  have hsub2 : d + j - d = j := Nat.add_sub_cancel_left d j
  have hchoose : (N.choose (d + j) : ℝ) * ((d + j).choose d : ℝ) =
      (N.choose d : ℝ) * ((N - d).choose j : ℝ) := by
    exact_mod_cast (by simpa [hsub2] using Nat.choose_mul (Nat.le_add_right d j) (n := N))
  have hpow_eps : ε * ε ^ (d - 1) = ε ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  rw [binomPMF_def, scenarioBetaDensity_def, hsub1, hsub2]
  have hpow_M : (ε / M) ^ d * (M⁻¹ * (1 - ε)) ^ j =
      M⁻¹ ^ (d + j) * ε ^ d * (1 - ε) ^ j := by
    rw [div_eq_mul_inv, mul_pow, mul_pow, pow_add]
    field_simp [hM]
  calc
    (d : ℝ) * (N.choose d : ℝ) * (ε / M) ^ d *
        ((M⁻¹ * (1 - ε)) ^ j * (1 - M⁻¹) ^ (N - d - j) * ((N - d).choose j : ℝ))
        = (d : ℝ) * ((N.choose d : ℝ) * ((N - d).choose j : ℝ)) *
            ((ε / M) ^ d * (M⁻¹ * (1 - ε)) ^ j) * (1 - M⁻¹) ^ (N - d - j) := by ring
    _ = (d : ℝ) * ((N.choose (d + j) : ℝ) * ((d + j).choose d : ℝ)) *
          (M⁻¹ ^ (d + j) * ε ^ d * (1 - ε) ^ j) * (1 - M⁻¹) ^ (N - d - j) := by
        rw [hchoose, hpow_M]
    _ = (N.choose (d + j) : ℝ) * M⁻¹ ^ (d + j) * (1 - M⁻¹) ^ (N - d - j) *
          ((d : ℝ) * ((d + j).choose d : ℝ) * (ε * ε ^ (d - 1)) * (1 - ε) ^ j) := by
        rw [hpow_eps]
        ring
    _ = (N.choose (d + j) : ℝ) * M⁻¹ ^ (d + j) * (1 - M⁻¹) ^ (N - d - j) *
          (ε * ((d : ℝ) * ((d + j).choose d : ℝ) * ε ^ (d - 1) * (1 - ε) ^ j)) := by ring

/-- Exact RVD Beta first-moment identity for `1 ≤ d ≤ N` and `M ≠ 0`:
`∫ ε in 0..1, ε * rvdScenarioBetaDensity N d M ε =
∑ i ∈ Finset.Icc d N, binomPMF N i M⁻¹ * (d / (i + 1))`. -/
theorem integral_mul_rvdScenarioBetaDensity {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {M : ℝ} (hM : M ≠ 0) :
    ∫ ε in (0 : ℝ)..1, ε * rvdScenarioBetaDensity N d M ε =
      ∑ i ∈ Finset.Icc d N, binomPMF N i M⁻¹ * ((d : ℝ) / ((i : ℝ) + 1)) := by
  have hfn : (fun ε ↦ ε * rvdScenarioBetaDensity N d M ε) =
      fun ε ↦ ∑ i ∈ Finset.Icc d N, binomPMF N i M⁻¹ * (ε * scenarioBetaDensity i d ε) :=
    funext (mul_rvdScenarioBetaDensity_eq_sum hd hdN hM)
  rw [hfn, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      integral_mul_scenarioBetaDensity hd (Finset.mem_Icc.mp hi).1]
  · intro i _
    exact (continuous_const.mul
      (continuous_id.mul (continuous_scenarioBetaDensity i d))).intervalIntegrable 0 1

/-- Combined expected-violation integral for the RVD-rescaled scenario tail bound (`d ≤ N`,
`M ≠ 0`):
`∫ ε in 0..1, scenarioTailBound N d (ε / M) =
(∑ i ∈ Finset.Icc d N, binomPMF N i M⁻¹ * (d / (i + 1))) + scenarioTailBound N d M⁻¹`. -/
theorem integral_scenarioTailBound_div {N d : ℕ} (hdN : d ≤ N) {M : ℝ} (hM : M ≠ 0) :
    ∫ ε in (0 : ℝ)..1, scenarioTailBound N d (ε / M) =
      (∑ i ∈ Finset.Icc d N, binomPMF N i M⁻¹ * ((d : ℝ) / ((i : ℝ) + 1))) +
        scenarioTailBound N d M⁻¹ := by
  cases d with
  | zero => simp
  | succ d =>
    have hd : 1 ≤ d + 1 := Nat.succ_pos d
    have huv := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun t ↦ t) (u' := fun _ ↦ (1 : ℝ))
      (v := fun t ↦ scenarioTailBound N (d + 1) (t / M))
      (v' := fun t ↦ -rvdScenarioBetaDensity N (d + 1) M t)
      (fun t _ ↦ hasDerivAt_id t)
      (fun t _ ↦ by
        have h := (hasDerivAt_one_sub_scenarioTailBound_div hd hdN hM t).const_sub (1 : ℝ)
        simpa [sub_sub_cancel] using h)
      (continuous_const.intervalIntegrable 0 1)
      ((continuous_rvdScenarioBetaDensity N (d + 1) M).neg.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, sub_zero, one_div, mul_neg,
      intervalIntegral.integral_neg] at huv
    linarith [integral_mul_rvdScenarioBetaDensity hd hdN hM]

end RVDScenarioBeta

/-! ### 5. Concrete nontrivial evaluation witness -/

section Witness

/-- Concrete sanity witness at `N = 2`, `d = 1`, `M = 2`: verifies `scenarioTailBound`,
`integral_scenarioTailBound`, and `integral_scenarioTailBound_div` against explicit rational
values (`1 / 4`, `1 / 3`, and `7 / 12`). -/
theorem scenarioBetaBound_witness_two_one_two :
    scenarioTailBound 2 1 (1 / 2) = 1 / 4 ∧
      (∫ ε in (0 : ℝ)..1, scenarioTailBound 2 1 ε) = 1 / 3 ∧
      (∫ ε in (0 : ℝ)..1, scenarioTailBound 2 1 (ε / 2)) = 7 / 12 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [scenarioTailBound_def, binomPMF_def]
    norm_num
  · rw [integral_scenarioTailBound (by omega)]
    norm_num
  · rw [integral_scenarioTailBound_div (by omega) (by norm_num)]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc]
    simp [scenarioTailBound_def, binomPMF_def]
    norm_num

end Witness

end ChanceConstrained
