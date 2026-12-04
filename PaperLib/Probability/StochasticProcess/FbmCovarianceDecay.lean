module

public import PaperLib.Probability.StochasticProcess.FbmVariation
public import PaperLib.Probability.LongRangeDependence.KaramataToeplitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fractional Gaussian Noise Autocovariance Decay and 4-Cycle Trace Bounds

Explicit second-difference decay upper bounds and `H = 3 / 4` lower bounds for the fractional
Gaussian noise unit-increment autocovariance sequence `fbmIncrementCorr H`, a discrete 4-cycle
Young inequality bounding the fourth trace `fbmTraceQuadPow4 H n` in terms of the `ℓ^{4/3}`
norm of `fbmIncrementCorr H`, and the four-regime Nourdin--Peccati Berry--Esseen rate bound
`√(8 * fbmTraceQuadPow4 H n) / hermitePartialSumVar (fbmIncrementCorr H) 2 n ≤`
`fbmQuadVarRate c_H H n` across `0 < H < 5 / 8`, `H = 5 / 8`, `5 / 8 < H < 3 / 4`, and `H = 3 / 4`.

## Main declarations

* `ProbabilityTheory.exists_abs_fbmIncrementCorr_le`: uniform power-law decay upper bound
  `|fbmIncrementCorr H d| ≤ C * (d + 1) ^ (2 * H - 2)` for `0 < H ≤ 3 / 4`.
* `ProbabilityTheory.fbmIncrementCorr_three_quarters_ge`: explicit pointwise lower bound
  `(3 / 8) * (d + 1) ^ (-1 / 2) ≤ fbmIncrementCorr (3 / 4) d`.
* `ProbabilityTheory.exists_variance_fbmQuadVarCentered_three_quarters_ge`,
  `ProbabilityTheory.exists_variance_fbmQuadVarCentered_three_quarters_ge_process`: logarithmic
  variance lower bound `c₀ * n * log n ≤ hermitePartialSumVar (fbmIncrementCorr (3 / 4)) 2 n`
  for `n ≥ 2`.
* `ProbabilityTheory.two_mul_le_hermitePartialSumVar_fbmIncrementCorr`: universal variance lower
  bound `2 * n ≤ hermitePartialSumVar (fbmIncrementCorr H) 2 n` for `0 < H ≤ 1`.
* `ProbabilityTheory.fbmTraceQuadPow4` (`_def`, `_apply`, `_zero`, `_eq_sum_sq`, `_nonneg`):
  trace of the fourth power of the `n × n` fractional Gaussian noise Toeplitz correlation matrix.
* `ProbabilityTheory.fbmTraceQuadPow4_le_mul_sum_rpow`: discrete 4-cycle Young inequality
  `fbmTraceQuadPow4 H n ≤ n * (2 * ∑ d < n, |fbmIncrementCorr H d| ^ (4 / 3)) ^ 3`.
* `ProbabilityTheory.exists_fbmTraceQuadPow4_div_le_fbmQuadVarRate`,
  `ProbabilityTheory.exists_fbmTraceQuadPow4_div_variance_le_fbmQuadVarRate`: four-regime upper
  bound by `fbmQuadVarRate c_H H n` for `0 < H ≤ 3 / 4` and `n ≥ 2`.
* `ProbabilityTheory.fbmTraceQuadPow4_half`, `ProbabilityTheory.fbmTraceQuadPow4_half_two`,
  `ProbabilityTheory.not_exists_variance_log_lower_bound_half`,
  `ProbabilityTheory.not_exists_fbmTraceQuadPow4_div_le_fbmQuadVarRate_of_three_quarters_lt`,
  `ProbabilityTheory.not_fbmTraceQuadPow4_div_le_fbmQuadVarRate_one`: explicit non-vacuity and
  sharpness witnesses.
-/

universe u

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Second-Difference Autocovariance Decay and Variance Lower Bounds -/

section CovarianceBounds

private lemma fbmIncrementCorr_eq_mul_rpow_of_two_le (H : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    ∃ ξ : ℝ, (d : ℝ) - 1 < ξ ∧ ξ < (d : ℝ) + 1 ∧
      fbmIncrementCorr H d = H * (2 * H - 1) * ξ ^ (2 * H - 2) := by
  have hx : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let g : ℝ → ℝ := fun t ↦ (t + 1) ^ (2 * H) - t ^ (2 * H)
  let g' : ℝ → ℝ := fun t ↦ 2 * H * (t + 1) ^ (2 * H - 1) - 2 * H * t ^ (2 * H - 1)
  have hg_cont : ContinuousOn g (Set.Icc ((d : ℝ) - 1) d) :=
    ((continuousOn_id.add continuousOn_const).rpow_const fun t ht ↦
      Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [ht.1])).sub
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp only [id_eq]; linarith [ht.1]))
  have hg_deriv : ∀ t ∈ Set.Ioo ((d : ℝ) - 1) d, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 := ((hasDerivAt_id' t).add_const 1).rpow_const (p := 2 * H)
      (Or.inl (by linarith [ht.1]))
    have h2 := (hasDerivAt_id' t).rpow_const (p := 2 * H) (Or.inl (by linarith [ht.1]))
    convert h1.sub h2 using 1
    dsimp only [g']
    ring
  obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (d : ℝ) - 1 < d)
    hg_cont hg_deriv
  have hg_diff : g d - g ((d : ℝ) - 1) = 2 * fbmIncrementCorr H d := by
    dsimp only [g]
    rw [fbmIncrementCorr_apply, abs_of_nonneg (by linarith : 0 ≤ (d : ℝ) - 1)]
    have hxx : (d : ℝ) - 1 + 1 = d := by ring
    rw [hxx]
    ring
  have hslope1 : g' η = 2 * fbmIncrementCorr H d := by
    rw [hη_eq, hg_diff, show (d : ℝ) - ((d : ℝ) - 1) = 1 by ring, div_one]
  have hh_cont : ContinuousOn (fun t : ℝ ↦ t ^ (2 * H - 1)) (Set.Icc η (η + 1)) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp only [id_eq]; linarith [ht.1, hη.1])
  have hh_deriv : ∀ t ∈ Set.Ioo η (η + 1),
      HasDerivAt (fun v : ℝ ↦ v ^ (2 * H - 1)) ((2 * H - 1) * t ^ (2 * H - 2)) t := fun t ht ↦ by
    convert (hasDerivAt_id' t).rpow_const (p := 2 * H - 1)
      (Or.inl (by linarith [ht.1, hη.1])) using 1
    rw [show 2 * H - 1 - 1 = 2 * H - 2 by ring]
    ring
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (2 * H - 1))
    (fun t ↦ (2 * H - 1) * t ^ (2 * H - 2)) (by linarith : η < η + 1) hh_cont hh_deriv
  have hslope2 : (η + 1) ^ (2 * H - 1) - η ^ (2 * H - 1) = (2 * H - 1) * ξ ^ (2 * H - 2) := by
    rw [show (η + 1) ^ (2 * H - 1) - η ^ (2 * H - 1) =
        ((η + 1) ^ (2 * H - 1) - η ^ (2 * H - 1)) / ((η + 1) - η) by ring, ← hξ_eq]
  refine ⟨ξ, hη.1.trans hξ.1, hξ.2.trans (by linarith [hη.2]), ?_⟩
  have heq : 2 * fbmIncrementCorr H d = 2 * (H * (2 * H - 1) * ξ ^ (2 * H - 2)) := by
    calc 2 * fbmIncrementCorr H d = g' η := hslope1.symm
      _ = 2 * H * ((η + 1) ^ (2 * H - 1) - η ^ (2 * H - 1)) := by dsimp only [g']; ring
      _ = 2 * (H * (2 * H - 1) * ξ ^ (2 * H - 2)) := by rw [hslope2]; ring
  linarith

/-- Uniform second-difference decay upper bound: for `0 < H ≤ 3 / 4`, there exists `C > 0` such
that `|fbmIncrementCorr H d| ≤ C * (d + 1) ^ (2 * H - 2)` for all `d : ℕ`. -/
theorem exists_abs_fbmIncrementCorr_le {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 3 / 4) :
    ∃ C > 0, ∀ d : ℕ, |fbmIncrementCorr H d| ≤ C * ((d : ℝ) + 1) ^ (2 * H - 2) := by
  let C : ℝ := max ((2 : ℝ) ^ (2 - 2 * H)) (|H * (2 * H - 1)| * (3 : ℝ) ^ (2 - 2 * H))
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) (le_max_left _ _)
  refine ⟨C, hC_pos, fun d ↦ ?_⟩
  by_cases hd : d ≤ 1
  · have hseq := isStationaryCenteredGaussianSeq_eval_fbmIncrementLaw hH0 (by linarith : H ≤ 1)
    have habs : |fbmIncrementCorr H d| ≤ 1 := hseq.abs_r_le_one d
    have hd2 : ((d : ℝ) + 1) ≤ 2 := by
      have : (d : ℝ) ≤ 1 := by exact_mod_cast hd
      linarith
    have hrpow : (2 : ℝ) ^ (2 * H - 2) ≤ ((d : ℝ) + 1) ^ (2 * H - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hd2 (by linarith)
    have hprod : (2 : ℝ) ^ (2 - 2 * H) * (2 : ℝ) ^ (2 * H - 2) = 1 := by
      rw [← Real.rpow_add two_pos, show (2 - 2 * H) + (2 * H - 2) = 0 by ring, Real.rpow_zero]
    calc |fbmIncrementCorr H d| ≤ 1 := habs
      _ = (2 : ℝ) ^ (2 - 2 * H) * (2 : ℝ) ^ (2 * H - 2) := hprod.symm
      _ ≤ (2 : ℝ) ^ (2 - 2 * H) * ((d : ℝ) + 1) ^ (2 * H - 2) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (by positivity) _)
      _ ≤ C * ((d : ℝ) + 1) ^ (2 * H - 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨ξ, hξ_lo, _, hcorr⟩ := fbmIncrementCorr_eq_mul_rpow_of_two_le H hd2
    have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hξ_ge : ((d : ℝ) + 1) / 3 ≤ ξ := by linarith
    have hξ_pos : 0 < ξ := lt_of_lt_of_le (by positivity) hξ_ge
    have hrpow_le : ξ ^ (2 * H - 2) ≤ (((d : ℝ) + 1) / 3) ^ (2 * H - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hξ_ge (by linarith)
    have hdiv_rpow : (((d : ℝ) + 1) / 3) ^ (2 * H - 2) =
        (3 : ℝ) ^ (2 - 2 * H) * ((d : ℝ) + 1) ^ (2 * H - 2) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        show (2 - 2 * H : ℝ) = -(2 * H - 2) by ring, Real.rpow_neg (by positivity), div_eq_mul_inv,
        mul_comm]
    have habs_eq : |fbmIncrementCorr H d| = |H * (2 * H - 1)| * ξ ^ (2 * H - 2) := by
      rw [hcorr, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξ_pos _)]
    calc |fbmIncrementCorr H d| = |H * (2 * H - 1)| * ξ ^ (2 * H - 2) := habs_eq
      _ ≤ |H * (2 * H - 1)| * (((d : ℝ) + 1) / 3) ^ (2 * H - 2) :=
          mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg _)
      _ = |H * (2 * H - 1)| * (3 : ℝ) ^ (2 - 2 * H) * ((d : ℝ) + 1) ^ (2 * H - 2) := by
          rw [hdiv_rpow]; ring
      _ ≤ C * ((d : ℝ) + 1) ^ (2 * H - 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

/-- Pointwise lower bound at `H = 3 / 4`:
`(3 / 8) * (d + 1) ^ (-(1 / 2)) ≤ fbmIncrementCorr (3 / 4) d` for all `d : ℕ`. -/
theorem fbmIncrementCorr_three_quarters_ge (d : ℕ) :
    (3 / 8 : ℝ) * ((d : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ fbmIncrementCorr (3 / 4) d := by
  rcases d with _ | _ | d
  · rw [fbmIncrementCorr_zero (by norm_num)]
    norm_num
  · rw [fbmIncrementCorr_apply]
    have h2_32 : (2 : ℝ) ^ (2 * (3 / 4 : ℝ)) = 2 * Real.sqrt 2 := by
      rw [show (2 : ℝ) * (3 / 4 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have h2_neg : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have h8 : 8 * Real.sqrt 2 ≤ 13 := by nlinarith [hsq, hsqrt_pos]
    have h0_rpow : |(1 : ℝ) - 1| ^ (2 * (3 / 4 : ℝ)) = 0 := by
      rw [sub_self, abs_zero, Real.zero_rpow (by norm_num : (2 : ℝ) * (3 / 4 : ℝ) ≠ 0)]
    push_cast
    rw [one_add_one_eq_two, Real.one_rpow, h2_32, h0_rpow, h2_neg]
    rw [show (3 / 8 : ℝ) * (Real.sqrt 2)⁻¹ = 3 / (8 * Real.sqrt 2) by ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hsq, h8]
  · have hd2 : 2 ≤ d + 2 := by omega
    obtain ⟨ξ, hξ_lo, hξ_hi, hcorr⟩ := fbmIncrementCorr_eq_mul_rpow_of_two_le (3 / 4) hd2
    have hd_real : (2 : ℝ) ≤ (d + 2 : ℕ) := by exact_mod_cast hd2
    have hξ_pos : 0 < ξ := by linarith
    have hrpow : (((d + 2 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ ξ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ_hi.le (by norm_num)
    rw [hcorr]
    norm_num only
    exact mul_le_mul_of_nonneg_left hrpow (by norm_num)

private lemma sum_toeplitz_diag_shift_le (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (n m : ℕ) (hm : m < n) :
    ∑ d ∈ Finset.Ico 1 (m + 1), ((n : ℝ) - d) * f d ≤
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (Int.natAbs ((i : ℤ) - j)) := by
  let S := (Finset.Ico 1 (m + 1)).sigma fun d ↦ Finset.range (n - d)
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.2 + p.1)
  have hS_inj : Set.InjOn φ S := fun ⟨d₁, i₁⟩ _ ⟨d₂, i₂⟩ _ hp ↦ by
    simp only [φ, Prod.mk.injEq] at hp
    obtain ⟨rfl, hi⟩ := hp
    have : d₁ = d₂ := by omega
    subst this
    rfl
  have hS_sub : S.image φ ⊆ Finset.range n ×ˢ Finset.range n := fun q hq ↦ by
    obtain ⟨⟨d, i⟩, hdi, rfl⟩ := Finset.mem_image.mp hq
    simp only [S, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hdi
    simp only [φ, Finset.mem_product, Finset.mem_range]
    omega
  have hsum_eq : ∑ d ∈ Finset.Ico 1 (m + 1), ((n : ℝ) - d) * f d =
      ∑ p ∈ S, f (Int.natAbs (((φ p).1 : ℤ) - (φ p).2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d ≤ n := by
      have := (Finset.mem_Ico.mp hd).2
      omega
    have hcongr : ∑ i ∈ Finset.range (n - d),
        f (Int.natAbs (((φ ⟨d, i⟩).1 : ℤ) - (φ ⟨d, i⟩).2)) =
        ∑ _i ∈ Finset.range (n - d), f d := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [φ]
      rw [show (i : ℤ) - ((i + d : ℕ) : ℤ) = -(d : ℤ) by push_cast; ring, Int.natAbs_neg,
        Int.natAbs_natCast]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hdn]
  calc ∑ d ∈ Finset.Ico 1 (m + 1), ((n : ℝ) - d) * f d
      = ∑ p ∈ S, f (Int.natAbs (((φ p).1 : ℤ) - (φ p).2)) := hsum_eq
    _ = ∑ q ∈ S.image φ, f (Int.natAbs ((q.1 : ℤ) - q.2)) :=
        (Finset.sum_image (f := fun q : ℕ × ℕ ↦ f (Int.natAbs ((q.1 : ℤ) - q.2))) hS_inj).symm
    _ ≤ ∑ q ∈ Finset.range n ×ˢ Finset.range n, f (Int.natAbs ((q.1 : ℤ) - q.2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ hf _
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (Int.natAbs ((i : ℤ) - j)) :=
        Finset.sum_product ..

private lemma sum_Ico_inv_add_one_ge (m : ℕ) :
    Real.log ((m : ℝ) + 2) - Real.log 2 ≤ ∑ d ∈ Finset.Ico 1 (m + 1), 1 / ((d : ℝ) + 1) := by
  have hterm : ∀ d : ℕ, Real.log ((d : ℝ) + 2) - Real.log ((d : ℝ) + 1) ≤ 1 / ((d : ℝ) + 1) := by
    intro d
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    rw [← Real.log_div hd2.ne' hd1.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hd2 hd1)).trans_eq (by field_simp [hd1.ne']; ring)
  have htel : ∑ d ∈ Finset.Ico 1 (m + 1),
      (Real.log (((d + 1 : ℕ) : ℝ) + 1) - Real.log ((d : ℝ) + 1)) =
      Real.log ((m : ℝ) + 2) - Real.log 2 := by
    have hsub := Finset.sum_Ico_sub (fun d : ℕ ↦ Real.log ((d : ℝ) + 1)) (by omega : 1 ≤ m + 1)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hsub
  calc Real.log ((m : ℝ) + 2) - Real.log 2
      = ∑ d ∈ Finset.Ico 1 (m + 1),
          (Real.log (((d + 1 : ℕ) : ℝ) + 1) - Real.log ((d : ℝ) + 1)) := htel.symm
    _ ≤ ∑ d ∈ Finset.Ico 1 (m + 1), 1 / ((d : ℝ) + 1) :=
        Finset.sum_le_sum fun d _ ↦ by
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hterm d

/-- Variance lower bound at `H = 3 / 4`: there exists `c₀ > 0` such that for every `n ≥ 2`,
`c₀ * n * log n ≤ hermitePartialSumVar (fbmIncrementCorr (3 / 4)) 2 n`. -/
theorem exists_variance_fbmQuadVarCentered_three_quarters_ge :
    ∃ c₀ > 0, ∀ {n : ℕ}, 2 ≤ n →
      c₀ * (n : ℝ) * Real.log n ≤ hermitePartialSumVar (fbmIncrementCorr (3 / 4)) 2 n := by
  refine ⟨3 / 64, by norm_num, fun {n} hn ↦ ?_⟩
  let m : ℕ := n / 2
  have hm1 : 1 ≤ m := by omega
  have hmn : m < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcube_nat : 8 * n ≤ (m + 2) ^ 3 := by
    have h2m : n ≤ 2 * m + 1 := by omega
    have hm_sq : m ≤ m ^ 2 := by nlinarith [hm1]
    calc 8 * n ≤ 8 * (2 * m + 1) := by omega
      _ = 16 * m + 8 := by ring
      _ ≤ m ^ 3 + 6 * m ^ 2 + 12 * m + 8 := by nlinarith [hm_sq]
      _ = (m + 2) ^ 3 := by ring
  have hcube : (n : ℝ) ≤ (((m : ℝ) + 2) / 2) ^ 3 := by
    have hreal : (8 : ℝ) * n ≤ ((m : ℝ) + 2) ^ 3 := by exact_mod_cast hcube_nat
    linarith
  have hlog_le : Real.log n ≤ 3 * (Real.log ((m : ℝ) + 2) - Real.log 2) := by
    have hm2_pos : (0 : ℝ) < ((m : ℝ) + 2) / 2 := by positivity
    calc Real.log n ≤ Real.log ((((m : ℝ) + 2) / 2) ^ 3) := Real.log_le_log hn_pos hcube
      _ = (3 : ℕ) * Real.log (((m : ℝ) + 2) / 2) := by rw [Real.log_pow]
      _ = 3 * (Real.log ((m : ℝ) + 2) - Real.log 2) := by
          rw [Real.log_div (by positivity) two_ne_zero]; norm_num
  have hlog_sum : (1 / 3 : ℝ) * Real.log n ≤ ∑ d ∈ Finset.Ico 1 (m + 1), 1 / ((d : ℝ) + 1) :=
    (by linarith : (1 / 3 : ℝ) * Real.log n ≤ Real.log ((m : ℝ) + 2) - Real.log 2).trans
      (sum_Ico_inv_add_one_ge m)
  have hterm_ge : ∀ d ∈ Finset.Ico 1 (m + 1),
      ((n : ℝ) / 2) * ((9 / 64 : ℝ) * (1 / ((d : ℝ) + 1))) ≤
        ((n : ℝ) - d) * (fbmIncrementCorr (3 / 4) d) ^ 2 := fun d hd ↦ by
    have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hd).2
    have hnd : (n : ℝ) / 2 ≤ (n : ℝ) - d := by
      have : 2 * (d : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * d ≤ n)
      linarith
    have hcorr := fbmIncrementCorr_three_quarters_ge d
    have hsq : (9 / 64 : ℝ) * (1 / ((d : ℝ) + 1)) ≤ (fbmIncrementCorr (3 / 4) d) ^ 2 := by
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hrpow_sq : (((d : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / ((d : ℝ) + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd1.le,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg hd1.le, Real.rpow_one,
          one_div]
      calc (9 / 64 : ℝ) * (1 / ((d : ℝ) + 1))
          = ((3 / 8 : ℝ) * ((d : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 2 := by
            rw [mul_pow, hrpow_sq]; norm_num
        _ ≤ (fbmIncrementCorr (3 / 4) d) ^ 2 :=
            sq_le_sq' (by linarith [Real.rpow_nonneg hd1.le (-(1 / 2 : ℝ)), hcorr]) hcorr
    exact mul_le_mul hnd hsq (by positivity) (by linarith)
  have hsum_ge :
      (3 / 128 : ℝ) * (n : ℝ) * Real.log n ≤
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (fbmIncrementCorr (3 / 4) (Int.natAbs ((i : ℤ) - j))) ^ 2 := by
    calc (3 / 128 : ℝ) * (n : ℝ) * Real.log n
        = ((n : ℝ) / 2) * (9 / 64 : ℝ) * ((1 / 3 : ℝ) * Real.log n) := by ring
      _ ≤ ((n : ℝ) / 2) * (9 / 64 : ℝ) * ∑ d ∈ Finset.Ico 1 (m + 1), 1 / ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog_sum (by positivity)
      _ = ∑ d ∈ Finset.Ico 1 (m + 1), ((n : ℝ) / 2) * ((9 / 64 : ℝ) * (1 / ((d : ℝ) + 1))) := by
          simp_rw [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ d ∈ Finset.Ico 1 (m + 1), ((n : ℝ) - d) * (fbmIncrementCorr (3 / 4) d) ^ 2 :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (fbmIncrementCorr (3 / 4) (Int.natAbs ((i : ℤ) - j))) ^ 2 :=
          sum_toeplitz_diag_shift_le (fun d ↦ (fbmIncrementCorr (3 / 4) d) ^ 2)
            (fun _ ↦ sq_nonneg _) n m hmn
  rw [hermitePartialSumVar_apply, Nat.factorial_two, Nat.cast_ofNat]
  linarith

/-- Universal lower bound `2 * n ≤ hermitePartialSumVar (fbmIncrementCorr H) 2 n` for `0 < H ≤ 1`.
-/
theorem two_mul_le_hermitePartialSumVar_fbmIncrementCorr {H : ℝ} (hH0 : 0 < H) (_hH1 : H ≤ 1)
    (n : ℕ) :
    2 * (n : ℝ) ≤ hermitePartialSumVar (fbmIncrementCorr H) 2 n := by
  rw [hermitePartialSumVar_apply, Nat.factorial_two, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j))) ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hdiag : (fbmIncrementCorr H (Int.natAbs ((i : ℤ) - i))) ^ 2 = 1 := by
          rw [sub_self, Int.natAbs_zero, fbmIncrementCorr_zero hH0.ne', one_pow]
        calc (1 : ℝ) = (fbmIncrementCorr H (Int.natAbs ((i : ℤ) - i))) ^ 2 := hdiag.symm
          _ ≤ ∑ j ∈ Finset.range n,
                (fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j))) ^ 2 :=
              Finset.single_le_sum
                (f := fun j : ℕ ↦ (fbmIncrementCorr H (Int.natAbs ((i : ℤ) - (j : ℤ)))) ^ 2)
                (fun _ _ ↦ sq_nonneg _) hi

/-- Process-level variance lower bound at `H = 3 / 4`: there exists `c₀ > 0` independent of `(B, P)`
such that `c₀ * n * log n ≤ Var[fbmQuadVarCentered B (3 / 4) n; P]` for every fractional Brownian
motion `B` with `H = 3 / 4` and every `n ≥ 2`. -/
theorem exists_variance_fbmQuadVarCentered_three_quarters_ge_process :
    ∃ c₀ > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFractionalBrownianMotion (3 / 4) B P → ∀ {n : ℕ}, 2 ≤ n →
        c₀ * (n : ℝ) * Real.log n ≤ Var[fbmQuadVarCentered B (3 / 4) n; P] := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_variance_fbmQuadVarCentered_three_quarters_ge
  refine ⟨c₀, hc₀, ?_⟩
  intro Ω _ B P hB n hn
  rw [variance_fbmQuadVarCentered_eq_hermitePartialSumVar hB (by norm_num) (by omega)]
  exact hbound hn

end CovarianceBounds

/-! ### 2. 4-Cycle Trace and Discrete Young Inequality -/

section TraceYoung

/-- Trace of the fourth power of the `n × n` fractional Gaussian noise increment correlation
matrix: `∑_{i, j, k, l < n} ρ_H(|i - j|) ρ_H(|j - k|) ρ_H(|k - l|) ρ_H(|l - i|)`. -/
noncomputable def fbmTraceQuadPow4 (H : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
    fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j)) *
    fbmIncrementCorr H (Int.natAbs ((j : ℤ) - k)) *
    fbmIncrementCorr H (Int.natAbs ((k : ℤ) - l)) *
    fbmIncrementCorr H (Int.natAbs ((l : ℤ) - i))

/-- Definitional expansion of `ProbabilityTheory.fbmTraceQuadPow4`. -/
theorem fbmTraceQuadPow4_def (H : ℝ) :
    fbmTraceQuadPow4 H = fun n : ℕ ↦
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j)) *
        fbmIncrementCorr H (Int.natAbs ((j : ℤ) - k)) *
        fbmIncrementCorr H (Int.natAbs ((k : ℤ) - l)) *
        fbmIncrementCorr H (Int.natAbs ((l : ℤ) - i)) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.fbmTraceQuadPow4`. -/
@[simp, grind =]
theorem fbmTraceQuadPow4_apply (H : ℝ) (n : ℕ) :
    fbmTraceQuadPow4 H n =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j)) *
        fbmIncrementCorr H (Int.natAbs ((j : ℤ) - k)) *
        fbmIncrementCorr H (Int.natAbs ((k : ℤ) - l)) *
        fbmIncrementCorr H (Int.natAbs ((l : ℤ) - i)) := by rfl

/-- At `n = 0`, `fbmTraceQuadPow4 H 0 = 0`. -/
theorem fbmTraceQuadPow4_zero (H : ℝ) : fbmTraceQuadPow4 H 0 = 0 := by
  simp [fbmTraceQuadPow4_apply]

/-- Frobenius-norm-squared identity: `fbmTraceQuadPow4 H n = tr((Σ_n ^ 2) ^ 2) = ∑_{i, k < n}
(Σ_n ^ 2)_{i, k} ^ 2`. -/
theorem fbmTraceQuadPow4_eq_sum_sq (H : ℝ) (n : ℕ) :
    fbmTraceQuadPow4 H n =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (∑ j ∈ Finset.range n,
          fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j)) *
            fbmIncrementCorr H (Int.natAbs ((j : ℤ) - k))) ^ 2 := by
  let a : ℕ → ℕ → ℝ := fun p q ↦ fbmIncrementCorr H (Int.natAbs ((p : ℤ) - q))
  have ha_symm : ∀ p q, a p q = a q p := fun p q ↦ by
    simp only [a]
    rw [← Int.natAbs_neg, neg_sub]
  rw [fbmTraceQuadPow4_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hswap : ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
      a i j * a j k * a k l * a l i =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
        (a i j * a j k) * (a i l * a l k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ha_symm k l, ha_symm l i]
    ring
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sq, Finset.sum_mul_sum]

/-- `fbmTraceQuadPow4 H n` is always nonnegative. -/
theorem fbmTraceQuadPow4_nonneg (H : ℝ) (n : ℕ) : 0 ≤ fbmTraceQuadPow4 H n := by
  rw [fbmTraceQuadPow4_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma four_mul_le_pow_four_sum (x y z w : ℝ) :
    4 * (x * y * z * w) ≤ x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (z ^ 2 - w ^ 2), sq_nonneg (x * y - z * w)]

private lemma sum_row_le_two_mul (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (n : ℕ) (p : ℕ)
    (hp : p ∈ Finset.range n) :
    ∑ q ∈ Finset.range n, f (Int.natAbs ((p : ℤ) - q)) ≤ 2 * ∑ d ∈ Finset.range n, f d := by
  let A := (Finset.range n).filter (fun q ↦ p ≤ q)
  let B := (Finset.range n).filter (fun q ↦ q < p)
  have hsplit : ∑ q ∈ Finset.range n, f (Int.natAbs ((p : ℤ) - q)) =
      (∑ q ∈ A, f (Int.natAbs ((p : ℤ) - q))) + ∑ q ∈ B, f (Int.natAbs ((p : ℤ) - q)) := by
    simpa only [A, B, not_le] using
      (Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun q ↦ p ≤ q)
        (fun q ↦ f (Int.natAbs ((p : ℤ) - q)))).symm
  have hp_lt : p < n := Finset.mem_range.mp hp
  have hA : ∑ q ∈ A, f (Int.natAbs ((p : ℤ) - q)) ≤ ∑ d ∈ Finset.range n, f d := by
    have hinj : Set.InjOn (fun q ↦ q - p) A := fun q₁ hq₁ q₂ hq₂ hq ↦ by
      have h1 := (Finset.mem_filter.mp hq₁).2
      have h2 := (Finset.mem_filter.mp hq₂).2
      dsimp only at hq
      omega
    have hsub : A.image (fun q ↦ q - p) ⊆ Finset.range n := fun d hd ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
      have hqn := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_range.mpr (by omega)
    have hcongr : ∑ q ∈ A, f (Int.natAbs ((p : ℤ) - q)) = ∑ q ∈ A, f (q - p) :=
      Finset.sum_congr rfl fun q hq ↦ by
        have hqp : p ≤ q := (Finset.mem_filter.mp hq).2
        rw [show (p : ℤ) - q = -((q - p : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hcongr, ← Finset.sum_image (f := f) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
  have hB : ∑ q ∈ B, f (Int.natAbs ((p : ℤ) - q)) ≤ ∑ d ∈ Finset.range n, f d := by
    have hinj : Set.InjOn (fun q ↦ p - q) B := fun q₁ hq₁ q₂ hq₂ hq ↦ by
      have h1 := (Finset.mem_filter.mp hq₁).2
      have h2 := (Finset.mem_filter.mp hq₂).2
      dsimp only at hq
      omega
    have hsub : B.image (fun q ↦ p - q) ⊆ Finset.range n := fun d hd ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
      have hqp := (Finset.mem_filter.mp hq).2
      exact Finset.mem_range.mpr (by omega)
    have hcongr : ∑ q ∈ B, f (Int.natAbs ((p : ℤ) - q)) = ∑ q ∈ B, f (p - q) :=
      Finset.sum_congr rfl fun q hq ↦ by
        have hqp : q < p := (Finset.mem_filter.mp hq).2
        rw [show (p : ℤ) - q = ((p - q : ℕ) : ℤ) by omega, Int.natAbs_natCast]
    rw [hcongr, ← Finset.sum_image (f := f) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
  linarith

private lemma sum4_chain_le (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
      f (Int.natAbs ((i : ℤ) - j)) * f (Int.natAbs ((j : ℤ) - k)) *
        f (Int.natAbs ((k : ℤ) - l)) ≤
      (n : ℝ) * (2 * ∑ d ∈ Finset.range n, f d) ^ 3 := by
  let S := 2 * ∑ d ∈ Finset.range n, f d
  have hS : 0 ≤ S := mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ hf _)
  have hrow : ∀ p ∈ Finset.range n, ∑ q ∈ Finset.range n, f (Int.natAbs ((p : ℤ) - q)) ≤ S :=
    fun p hp ↦ sum_row_le_two_mul f hf n p hp
  have hstep1 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      ∑ l ∈ Finset.range n,
        f (Int.natAbs ((i : ℤ) - j)) * f (Int.natAbs ((j : ℤ) - k)) *
          f (Int.natAbs ((k : ℤ) - l)) ≤
        f (Int.natAbs ((i : ℤ) - j)) * f (Int.natAbs ((j : ℤ) - k)) * S := fun i _ j _ k hk ↦ by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow k hk) (mul_nonneg (hf _) (hf _))
  have hstep2 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        f (Int.natAbs ((i : ℤ) - j)) * f (Int.natAbs ((j : ℤ) - k)) *
          f (Int.natAbs ((k : ℤ) - l)) ≤
        f (Int.natAbs ((i : ℤ) - j)) * S ^ 2 := fun i hi j hj ↦ by
    calc ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
            f (Int.natAbs ((i : ℤ) - j)) * f (Int.natAbs ((j : ℤ) - k)) *
              f (Int.natAbs ((k : ℤ) - l))
        ≤ ∑ k ∈ Finset.range n,
            f (Int.natAbs ((i : ℤ) - j)) * f (Int.natAbs ((j : ℤ) - k)) * S :=
          Finset.sum_le_sum fun k hk ↦ hstep1 i hi j hj k hk
      _ = (f (Int.natAbs ((i : ℤ) - j)) * S) *
            ∑ k ∈ Finset.range n, f (Int.natAbs ((j : ℤ) - k)) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (f (Int.natAbs ((i : ℤ) - j)) * S) * S :=
          mul_le_mul_of_nonneg_left (hrow j hj) (mul_nonneg (hf _) hS)
      _ = f (Int.natAbs ((i : ℤ) - j)) * S ^ 2 := by ring
  have hstep3 : ∀ i ∈ Finset.range n,
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        f (Int.natAbs ((i : ℤ) - j)) * f (Int.natAbs ((j : ℤ) - k)) *
          f (Int.natAbs ((k : ℤ) - l)) ≤
        S ^ 3 := fun i hi ↦ by
    calc ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
            f (Int.natAbs ((i : ℤ) - j)) * f (Int.natAbs ((j : ℤ) - k)) *
              f (Int.natAbs ((k : ℤ) - l))
        ≤ ∑ j ∈ Finset.range n, f (Int.natAbs ((i : ℤ) - j)) * S ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ hstep2 i hi j hj
      _ = S ^ 2 * ∑ j ∈ Finset.range n, f (Int.natAbs ((i : ℤ) - j)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ S ^ 2 * S := mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg S)
      _ = S ^ 3 := by ring
  calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          f (Int.natAbs ((i : ℤ) - j)) * f (Int.natAbs ((j : ℤ) - k)) *
            f (Int.natAbs ((k : ℤ) - l))
      ≤ ∑ _i ∈ Finset.range n, S ^ 3 := Finset.sum_le_sum fun i hi ↦ hstep3 i hi
    _ = (n : ℝ) * S ^ 3 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum4_shift (s : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, F i j k l =
      ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, ∑ i ∈ s, F i j k l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum4_add4 (s : Finset ℕ) (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s,
        (f₁ i j k l + f₂ i j k l + f₃ i j k l + f₄ i j k l) =
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, f₁ i j k l) +
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, f₂ i j k l) +
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, f₃ i j k l) +
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, f₄ i j k l) := by
  simp only [Finset.sum_add_distrib]

/-- **Discrete 4-cycle Young inequality**: for all `H : ℝ` and `n : ℕ`,
`fbmTraceQuadPow4 H n ≤ n * (2 * ∑ d < n, |fbmIncrementCorr H d| ^ (4 / 3)) ^ 3`. -/
theorem fbmTraceQuadPow4_le_mul_sum_rpow (H : ℝ) (n : ℕ) :
    fbmTraceQuadPow4 H n ≤
      (n : ℝ) * (2 * ∑ d ∈ Finset.range n, |fbmIncrementCorr H d| ^ ((4 : ℝ) / 3)) ^ 3 := by
  let a : ℕ → ℝ := fun d ↦ |fbmIncrementCorr H d|
  let c : ℕ → ℝ := fun d ↦ (a d) ^ ((1 : ℝ) / 3)
  let b : ℕ → ℝ := fun d ↦ (a d) ^ ((4 : ℝ) / 3)
  have ha_nonneg : ∀ d, 0 ≤ a d := fun _ ↦ abs_nonneg _
  have hb_nonneg : ∀ d, 0 ≤ b d := fun d ↦ Real.rpow_nonneg (ha_nonneg d) _
  have hc3 : ∀ d, (c d) ^ 3 = a d := fun d ↦ by
    dsimp only [c]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (ha_nonneg d)]
    norm_num
  have hc4 : ∀ d, (c d) ^ 4 = b d := fun d ↦ by
    dsimp only [c, b]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (ha_nonneg d)]
    norm_num
  let d1 (i j : ℕ) : ℕ := Int.natAbs ((i : ℤ) - j)
  have hpoint : ∀ i j k l : ℕ,
      4 * (fbmIncrementCorr H (d1 i j) * fbmIncrementCorr H (d1 j k) *
        fbmIncrementCorr H (d1 k l) * fbmIncrementCorr H (d1 l i)) ≤
        b (d1 i j) * b (d1 j k) * b (d1 k l) + b (d1 j k) * b (d1 k l) * b (d1 l i) +
        b (d1 k l) * b (d1 l i) * b (d1 i j) + b (d1 l i) * b (d1 i j) * b (d1 j k) := by
    intro i j k l
    let u1 := c (d1 i j) * c (d1 j k) * c (d1 k l)
    let u2 := c (d1 j k) * c (d1 k l) * c (d1 l i)
    let u3 := c (d1 k l) * c (d1 l i) * c (d1 i j)
    let u4 := c (d1 l i) * c (d1 i j) * c (d1 j k)
    have hle_abs : fbmIncrementCorr H (d1 i j) * fbmIncrementCorr H (d1 j k) *
        fbmIncrementCorr H (d1 k l) * fbmIncrementCorr H (d1 l i) ≤
        a (d1 i j) * a (d1 j k) * a (d1 k l) * a (d1 l i) := by
      simpa only [a, abs_mul] using
        le_abs_self (fbmIncrementCorr H (d1 i j) * fbmIncrementCorr H (d1 j k) *
          fbmIncrementCorr H (d1 k l) * fbmIncrementCorr H (d1 l i))
    have hprod : u1 * u2 * u3 * u4 = a (d1 i j) * a (d1 j k) * a (d1 k l) * a (d1 l i) := by
      calc u1 * u2 * u3 * u4
          = (c (d1 i j)) ^ 3 * (c (d1 j k)) ^ 3 * (c (d1 k l)) ^ 3 * (c (d1 l i)) ^ 3 := by
            dsimp only [u1, u2, u3, u4]; ring
        _ = a (d1 i j) * a (d1 j k) * a (d1 k l) * a (d1 l i) := by
            rw [hc3, hc3, hc3, hc3]
    have hu1 : u1 ^ 4 = b (d1 i j) * b (d1 j k) * b (d1 k l) := by
      dsimp only [u1]; rw [mul_pow, mul_pow, hc4, hc4, hc4]
    have hu2 : u2 ^ 4 = b (d1 j k) * b (d1 k l) * b (d1 l i) := by
      dsimp only [u2]; rw [mul_pow, mul_pow, hc4, hc4, hc4]
    have hu3 : u3 ^ 4 = b (d1 k l) * b (d1 l i) * b (d1 i j) := by
      dsimp only [u3]; rw [mul_pow, mul_pow, hc4, hc4, hc4]
    have hu4 : u4 ^ 4 = b (d1 l i) * b (d1 i j) * b (d1 j k) := by
      dsimp only [u4]; rw [mul_pow, mul_pow, hc4, hc4, hc4]
    have ham := four_mul_le_pow_four_sum u1 u2 u3 u4
    linarith [hle_abs, hprod, hu1, hu2, hu3, hu4, ham]
  let M := (n : ℝ) * (2 * ∑ d ∈ Finset.range n, b d) ^ 3
  have hchain := sum4_chain_le b hb_nonneg n
  have hT1 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      ∑ l ∈ Finset.range n, b (d1 i j) * b (d1 j k) * b (d1 k l) ≤ M := hchain
  have hT2 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      ∑ l ∈ Finset.range n, b (d1 j k) * b (d1 k l) * b (d1 l i) ≤ M := by
    rw [sum4_shift]
    exact hchain
  have hT3 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      ∑ l ∈ Finset.range n, b (d1 k l) * b (d1 l i) * b (d1 i j) ≤ M := by
    rw [sum4_shift, sum4_shift]
    exact hchain
  have hT4 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      ∑ l ∈ Finset.range n, b (d1 l i) * b (d1 i j) * b (d1 j k) ≤ M := by
    rw [sum4_shift, sum4_shift, sum4_shift]
    exact hchain
  have hsum4 : 4 * fbmTraceQuadPow4 H n ≤ 4 * M := by
    rw [fbmTraceQuadPow4_apply, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
            ∑ l ∈ Finset.range n,
              4 * (fbmIncrementCorr H (d1 i j) * fbmIncrementCorr H (d1 j k) *
                fbmIncrementCorr H (d1 k l) * fbmIncrementCorr H (d1 l i))
        ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
            ∑ l ∈ Finset.range n,
              (b (d1 i j) * b (d1 j k) * b (d1 k l) + b (d1 j k) * b (d1 k l) * b (d1 l i) +
                b (d1 k l) * b (d1 l i) * b (d1 i j) + b (d1 l i) * b (d1 i j) * b (d1 j k)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hpoint i j k l
      _ = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
              ∑ l ∈ Finset.range n, b (d1 i j) * b (d1 j k) * b (d1 k l)) +
            (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
              ∑ l ∈ Finset.range n, b (d1 j k) * b (d1 k l) * b (d1 l i)) +
            (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
              ∑ l ∈ Finset.range n, b (d1 k l) * b (d1 l i) * b (d1 i j)) +
            (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
              ∑ l ∈ Finset.range n, b (d1 l i) * b (d1 i j) * b (d1 j k)) :=
          sum4_add4 (Finset.range n) _ _ _ _
      _ ≤ 4 * M := by linarith [hT1, hT2, hT3, hT4]
  linarith

end TraceYoung

/-! ### 3. Four-Regime Berry–Esseen Trace Rate Bound -/

section TraceRate

private lemma sum_Ico_add_one_rpow_neg_le_of_one_lt {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Ico 1 n, ((d : ℝ) + 1) ^ (-α) ≤ 1 / (α - 1) := by
  have hterm : ∀ d ∈ Finset.Ico 1 n,
      (α - 1) * ((d : ℝ) + 1) ^ (-α) ≤ (d : ℝ) ^ (1 - α) - ((d : ℝ) + 1) ^ (1 - α) := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Ico.mp hd).1
    have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Set.Icc (d : ℝ) ((d : ℝ) + 1)) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp only [id_eq]; linarith [ht.1])
    have hf_deriv : ∀ t ∈ Set.Ioo (d : ℝ) ((d : ℝ) + 1),
        HasDerivAt (fun v : ℝ ↦ v ^ (1 - α)) ((1 - α) * t ^ (-α)) t := fun t ht ↦ by
      convert (hasDerivAt_id' t).rpow_const (p := 1 - α)
        (Or.inl (by linarith [ht.1])) using 1
      rw [show 1 - α - 1 = -α by ring]
      ring
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
      (fun t ↦ (1 - α) * t ^ (-α)) (by linarith : (d : ℝ) < (d : ℝ) + 1) hf_cont hf_deriv
    have hξ_pos : 0 < ξ := by linarith [hξ.1]
    have hrpow : ((d : ℝ) + 1) ^ (-α) ≤ ξ ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
    have hslope : (d : ℝ) ^ (1 - α) - ((d : ℝ) + 1) ^ (1 - α) = (α - 1) * ξ ^ (-α) := by
      have h1 : ((d : ℝ) + 1) ^ (1 - α) - (d : ℝ) ^ (1 - α) = (1 - α) * ξ ^ (-α) := by
        rw [show ((d : ℝ) + 1) ^ (1 - α) - (d : ℝ) ^ (1 - α) =
            (((d : ℝ) + 1) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (((d : ℝ) + 1) - d) by ring, ← hξ_eq]
      linarith
    rw [hslope]
    exact mul_le_mul_of_nonneg_left hrpow (sub_pos.mpr hα).le
  have htel : ∑ d ∈ Finset.Ico 1 n,
      ((d : ℝ) ^ (1 - α) - ((d + 1 : ℕ) : ℝ) ^ (1 - α)) = 1 - (n : ℝ) ^ (1 - α) := by
    have hsub := Finset.sum_Ico_sub (fun d : ℕ ↦ (d : ℝ) ^ (1 - α)) hn
    have h1 : (1 : ℝ) ^ (1 - α) = 1 := Real.one_rpow _
    calc ∑ d ∈ Finset.Ico 1 n, ((d : ℝ) ^ (1 - α) - ((d + 1 : ℕ) : ℝ) ^ (1 - α))
        = -∑ d ∈ Finset.Ico 1 n, (((d + 1 : ℕ) : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = -((n : ℝ) ^ (1 - α) - ((1 : ℕ) : ℝ) ^ (1 - α)) := by rw [hsub]
      _ = 1 - (n : ℝ) ^ (1 - α) := by rw [Nat.cast_one, h1]; ring
  have hsum : ∑ d ∈ Finset.Ico 1 n, (α - 1) * ((d : ℝ) + 1) ^ (-α) ≤ 1 - (n : ℝ) ^ (1 - α) := by
    calc ∑ d ∈ Finset.Ico 1 n, (α - 1) * ((d : ℝ) + 1) ^ (-α)
        ≤ ∑ d ∈ Finset.Ico 1 n, ((d : ℝ) ^ (1 - α) - ((d : ℝ) + 1) ^ (1 - α)) :=
          Finset.sum_le_sum hterm
      _ = 1 - (n : ℝ) ^ (1 - α) := by
          simpa only [Nat.cast_add, Nat.cast_one] using htel
  rw [← Finset.mul_sum] at hsum
  have hn_nonneg : 0 ≤ (n : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  exact (le_div_iff₀ (sub_pos.mpr hα)).mpr (by linarith)

private lemma sum_range_add_one_rpow_eq {β : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ β = 1 + ∑ d ∈ Finset.Ico 1 n, ((d : ℝ) + 1) ^ β := by
  have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_add, Real.one_rpow]

private lemma sum_add_one_rpow_neg_le_of_one_lt {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) ≤ 1 + 1 / (α - 1) := by
  rw [sum_range_add_one_rpow_eq hn]
  linarith [sum_Ico_add_one_rpow_neg_le_of_one_lt hα hn]

private lemma sum_add_one_rpow_neg_le_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) ≤ (n : ℝ) ^ (1 - α) / (1 - α) := by
  have hterm : ∀ d ∈ Finset.Ico 1 n,
      (1 - α) * ((d : ℝ) + 1) ^ (-α) ≤ ((d : ℝ) + 1) ^ (1 - α) - (d : ℝ) ^ (1 - α) := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Ico.mp hd).1
    have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Set.Icc (d : ℝ) ((d : ℝ) + 1)) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp only [id_eq]; linarith [ht.1])
    have hf_deriv : ∀ t ∈ Set.Ioo (d : ℝ) ((d : ℝ) + 1),
        HasDerivAt (fun v : ℝ ↦ v ^ (1 - α)) ((1 - α) * t ^ (-α)) t := fun t ht ↦ by
      convert (hasDerivAt_id' t).rpow_const (p := 1 - α)
        (Or.inl (by linarith [ht.1])) using 1
      rw [show 1 - α - 1 = -α by ring]
      ring
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
      (fun t ↦ (1 - α) * t ^ (-α)) (by linarith : (d : ℝ) < (d : ℝ) + 1) hf_cont hf_deriv
    have hξ_pos : 0 < ξ := by linarith [hξ.1]
    have hrpow : ((d : ℝ) + 1) ^ (-α) ≤ ξ ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
    have hslope : ((d : ℝ) + 1) ^ (1 - α) - (d : ℝ) ^ (1 - α) = (1 - α) * ξ ^ (-α) := by
      rw [show ((d : ℝ) + 1) ^ (1 - α) - (d : ℝ) ^ (1 - α) =
          (((d : ℝ) + 1) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (((d : ℝ) + 1) - d) by ring, ← hξ_eq]
    rw [hslope]
    exact mul_le_mul_of_nonneg_left hrpow (sub_pos.mpr hα1).le
  have htel : ∑ d ∈ Finset.Ico 1 n,
      (((d + 1 : ℕ) : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) = (n : ℝ) ^ (1 - α) - 1 := by
    have hsub := Finset.sum_Ico_sub (fun d : ℕ ↦ (d : ℝ) ^ (1 - α)) hn
    simpa only [Nat.cast_one, Real.one_rpow] using hsub
  have hico : ∑ d ∈ Finset.Ico 1 n, ((d : ℝ) + 1) ^ (-α) ≤
      ((n : ℝ) ^ (1 - α) - 1) / (1 - α) := by
    have hsum : ∑ d ∈ Finset.Ico 1 n, (1 - α) * ((d : ℝ) + 1) ^ (-α) ≤ (n : ℝ) ^ (1 - α) - 1 := by
      calc ∑ d ∈ Finset.Ico 1 n, (1 - α) * ((d : ℝ) + 1) ^ (-α)
          ≤ ∑ d ∈ Finset.Ico 1 n, (((d : ℝ) + 1) ^ (1 - α) - (d : ℝ) ^ (1 - α)) :=
            Finset.sum_le_sum hterm
        _ = (n : ℝ) ^ (1 - α) - 1 := by
            simpa only [Nat.cast_add, Nat.cast_one] using htel
    rw [← Finset.mul_sum] at hsum
    exact (le_div_iff₀ (sub_pos.mpr hα1)).mpr (by linarith)
  rw [sum_range_add_one_rpow_eq hn]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  calc 1 + ∑ d ∈ Finset.Ico 1 n, ((d : ℝ) + 1) ^ (-α)
      ≤ 1 + ((n : ℝ) ^ (1 - α) - 1) / (1 - α) := by linarith
    _ = ((n : ℝ) ^ (1 - α) - α) / (1 - α) := by field_simp [h1α.ne']; ring
    _ ≤ (n : ℝ) ^ (1 - α) / (1 - α) := by
        exact div_le_div_of_nonneg_right (by linarith) h1α.le

private lemma sum_add_one_inv_le_three_mul_log {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-1 : ℝ) ≤ 3 * Real.log n := by
  have hterm : ∀ d ∈ Finset.Ico 1 n,
      1 / ((d : ℝ) + 1) ≤ Real.log ((d : ℝ) + 1) - Real.log d := fun d hd ↦ by
    have hd1 : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ico.mp hd).1
    have hd2 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [← Real.log_div hd2.ne' hd1.ne']
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hd2 hd1)
    exact (by field_simp [hd1.ne', hd2.ne']; ring : 1 / ((d : ℝ) + 1) =
      1 - (((d : ℝ) + 1) / d)⁻¹).symm ▸ hlog
  have htel : ∑ d ∈ Finset.Ico 1 n, (Real.log ((d + 1 : ℕ) : ℝ) - Real.log d) = Real.log n := by
    have hsub := Finset.sum_Ico_sub (fun d : ℕ ↦ Real.log d) (by omega : 1 ≤ n)
    simpa only [Nat.cast_one, Real.log_one, sub_zero] using hsub
  have hico : ∑ d ∈ Finset.Ico 1 n, ((d : ℝ) + 1) ^ (-1 : ℝ) ≤ Real.log n := by
    calc ∑ d ∈ Finset.Ico 1 n, ((d : ℝ) + 1) ^ (-1 : ℝ)
        = ∑ d ∈ Finset.Ico 1 n, 1 / ((d : ℝ) + 1) :=
          Finset.sum_congr rfl fun d _ ↦ by
            rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div]
      _ ≤ ∑ d ∈ Finset.Ico 1 n, (Real.log ((d : ℝ) + 1) - Real.log d) :=
          Finset.sum_le_sum hterm
      _ = Real.log n := by simpa only [Nat.cast_add, Nat.cast_one] using htel
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos two_pos
    linarith
  have hlogn : 1 ≤ 2 * Real.log n := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.log_le_log two_pos hn2]
  rw [sum_range_add_one_rpow_eq (by omega : 1 ≤ n)]
  linarith

/-- **Four-regime Nourdin–Peccati trace rate bound**: for every `0 < H ≤ 3 / 4`, there exists
`c_H > 0` such that for all `n ≥ 2`,
`√(8 * fbmTraceQuadPow4 H n) / hermitePartialSumVar (fbmIncrementCorr H) 2 n ≤`
`fbmQuadVarRate c_H H n`. -/
theorem exists_fbmTraceQuadPow4_div_le_fbmQuadVarRate {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 3 / 4) :
    ∃ c_H > 0, ∀ {n : ℕ}, 2 ≤ n →
      Real.sqrt (8 * fbmTraceQuadPow4 H n) /
        hermitePartialSumVar (fbmIncrementCorr H) 2 n ≤
        fbmQuadVarRate c_H H n := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_fbmIncrementCorr_le hH0 hH1
  let α : ℝ := (8 - 8 * H) / 3
  have hbase : ∀ n : ℕ, 8 * fbmTraceQuadPow4 H n ≤
      64 * C ^ 4 * (n : ℝ) * (∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α)) ^ 3 := fun n ↦ by
    have hsum : ∑ d ∈ Finset.range n, |fbmIncrementCorr H d| ^ ((4 : ℝ) / 3) ≤
        C ^ ((4 : ℝ) / 3) * ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      calc |fbmIncrementCorr H d| ^ ((4 : ℝ) / 3)
          ≤ (C * ((d : ℝ) + 1) ^ (2 * H - 2)) ^ ((4 : ℝ) / 3) :=
            Real.rpow_le_rpow (abs_nonneg _) (hC d) (by norm_num)
        _ = C ^ ((4 : ℝ) / 3) * (((d : ℝ) + 1) ^ (2 * H - 2)) ^ ((4 : ℝ) / 3) :=
            Real.mul_rpow hC_pos.le (Real.rpow_nonneg hd_pos.le _)
        _ = C ^ ((4 : ℝ) / 3) * ((d : ℝ) + 1) ^ (-α) := by
            rw [← Real.rpow_mul hd_pos.le]
            congr 2
            dsimp only [α]
            ring
    have hS_nonneg : 0 ≤ ∑ d ∈ Finset.range n, |fbmIncrementCorr H d| ^ ((4 : ℝ) / 3) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hC43 : (C ^ ((4 : ℝ) / 3)) ^ 3 = C ^ 4 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hC_pos.le, ← Real.rpow_natCast C 4]
      congr 1; norm_num
    calc 8 * fbmTraceQuadPow4 H n
        ≤ 8 * ((n : ℝ) *
            (2 * ∑ d ∈ Finset.range n, |fbmIncrementCorr H d| ^ ((4 : ℝ) / 3)) ^ 3) :=
          mul_le_mul_of_nonneg_left (fbmTraceQuadPow4_le_mul_sum_rpow H n) (by norm_num)
      _ ≤ 8 * ((n : ℝ) *
            (2 * (C ^ ((4 : ℝ) / 3) * ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α))) ^ 3) := by
          gcongr
      _ = 64 * C ^ 4 * (n : ℝ) * (∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α)) ^ 3 := by
          rw [mul_pow, mul_pow, hC43]; ring
  rcases lt_trichotomy H (5 / 8) with hlt | rfl | hgt
  · have hα_gt : 1 < α := by dsimp only [α]; linarith
    let M₁ : ℝ := 1 + 1 / (α - 1)
    have hM₁_pos : 0 < M₁ := add_pos zero_lt_one (div_pos zero_lt_one (sub_pos.mpr hα_gt))
    let K₁ : ℝ := 8 * C ^ 2 * Real.sqrt (M₁ ^ 3)
    have hK₁_pos : 0 < K₁ := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hC_pos))
      (Real.sqrt_pos.mpr (pow_pos hM₁_pos 3))
    refine ⟨K₁ / 2, half_pos hK₁_pos, fun {n} hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hS_le : ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) ≤ M₁ :=
      sum_add_one_rpow_neg_le_of_one_lt hα_gt hn1
    have hS_nonneg : 0 ≤ ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    have hnum : Real.sqrt (8 * fbmTraceQuadPow4 H n) ≤ K₁ * Real.sqrt n := by
      have h8 : 8 * fbmTraceQuadPow4 H n ≤ (64 * C ^ 4 * M₁ ^ 3) * (n : ℝ) := by
        calc 8 * fbmTraceQuadPow4 H n
            ≤ 64 * C ^ 4 * (n : ℝ) * (∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α)) ^ 3 := hbase n
          _ ≤ 64 * C ^ 4 * (n : ℝ) * M₁ ^ 3 := by gcongr
          _ = (64 * C ^ 4 * M₁ ^ 3) * (n : ℝ) := by ring
      calc Real.sqrt (8 * fbmTraceQuadPow4 H n)
          ≤ Real.sqrt ((64 * C ^ 4 * M₁ ^ 3) * (n : ℝ)) := Real.sqrt_le_sqrt h8
        _ = Real.sqrt ((8 * C ^ 2) ^ 2 * M₁ ^ 3) * Real.sqrt n := by
            rw [Real.sqrt_mul (by positivity)]; congr 2; ring
        _ = K₁ * Real.sqrt n := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hvar : 2 * (n : ℝ) ≤ hermitePartialSumVar (fbmIncrementCorr H) 2 n :=
      two_mul_le_hermitePartialSumVar_fbmIncrementCorr hH0 (by linarith) n
    rw [fbmQuadVarRate_of_lt_five_eighths _ hH0 hlt]
    calc Real.sqrt (8 * fbmTraceQuadPow4 H n) / hermitePartialSumVar (fbmIncrementCorr H) 2 n
        ≤ (K₁ * Real.sqrt n) / (2 * (n : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hvar
      _ = (K₁ / 2) * (1 / Real.sqrt n) := by
          have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
          field_simp [hsqrt_ne, hn_pos.ne']
          linarith [hsq]
  · let K₂ : ℝ := 8 * C ^ 2 * Real.sqrt 27
    have hK₂_pos : 0 < K₂ := by positivity
    refine ⟨K₂ / 2, half_pos hK₂_pos, fun {n} hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hα_eq : α = 1 := by dsimp only [α]; norm_num
    have hS_le : ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) ≤ 3 * Real.log n := by
      rw [hα_eq]
      exact sum_add_one_inv_le_three_mul_log hn
    have hS_nonneg : 0 ≤ ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    have hnum : Real.sqrt (8 * fbmTraceQuadPow4 (5 / 8) n) ≤
        K₂ * Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2) := by
      have h8 : 8 * fbmTraceQuadPow4 (5 / 8) n ≤
          ((8 * C ^ 2) ^ 2 * 27) * (n : ℝ) * (Real.log n) ^ 3 := by
        calc 8 * fbmTraceQuadPow4 (5 / 8) n
            ≤ 64 * C ^ 4 * (n : ℝ) * (∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α)) ^ 3 := hbase n
          _ ≤ 64 * C ^ 4 * (n : ℝ) * (3 * Real.log n) ^ 3 := by gcongr
          _ = ((8 * C ^ 2) ^ 2 * 27) * (n : ℝ) * (Real.log n) ^ 3 := by ring
      have hlog_sqrt : Real.sqrt ((Real.log n) ^ 3) = (Real.log n) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (Real.log n) 3, Real.sqrt_eq_rpow, ← Real.rpow_mul hlog_nonneg]
        congr 1; norm_num
      calc Real.sqrt (8 * fbmTraceQuadPow4 (5 / 8) n)
          ≤ Real.sqrt (((8 * C ^ 2) ^ 2 * 27) * (n : ℝ) * (Real.log n) ^ 3) :=
            Real.sqrt_le_sqrt h8
        _ = Real.sqrt ((8 * C ^ 2) ^ 2 * 27) * Real.sqrt n * Real.sqrt ((Real.log n) ^ 3) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        _ = K₂ * Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hlog_sqrt]
    have hvar : 2 * (n : ℝ) ≤ hermitePartialSumVar (fbmIncrementCorr (5 / 8)) 2 n :=
      two_mul_le_hermitePartialSumVar_fbmIncrementCorr hH0 (by norm_num) n
    rw [fbmQuadVarRate_five_eighths]
    calc Real.sqrt (8 * fbmTraceQuadPow4 (5 / 8) n) /
            hermitePartialSumVar (fbmIncrementCorr (5 / 8)) 2 n
        ≤ (K₂ * Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2)) / (2 * (n : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hvar
      _ = (K₂ / 2) * ((Real.log n) ^ ((3 : ℝ) / 2) / Real.sqrt n) := by
          have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hsqrt_ne, hn_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
          ring
  · rcases hH1.eq_or_lt with rfl | hlt2
    · obtain ⟨c₀, hc₀_pos, hvar⟩ := exists_variance_fbmQuadVarCentered_three_quarters_ge
      let K₄ : ℝ := 8 * C ^ 2 * Real.sqrt 27
      have hK₄_pos : 0 < K₄ := by positivity
      refine ⟨K₄ / c₀, div_pos hK₄_pos hc₀_pos, fun {n} hn ↦ ?_⟩
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hα_eq : α = 2 / 3 := by dsimp only [α]; norm_num
      have hS_le : ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [hα_eq]
        have h := sum_add_one_rpow_neg_le_of_lt_one (α := 2 / 3) (by norm_num) (by norm_num) hn1
        have h13 : (1 - (2 / 3 : ℝ)) = 1 / 3 := by norm_num
        rw [h13] at h
        linarith
      have hS_nonneg : 0 ≤ ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
      have hn13_cube : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]
        norm_num
      have hnum : Real.sqrt (8 * fbmTraceQuadPow4 (3 / 4) n) ≤ K₄ * (n : ℝ) := by
        have h8 : 8 * fbmTraceQuadPow4 (3 / 4) n ≤ ((8 * C ^ 2) ^ 2 * 27) * (n : ℝ) ^ 2 := by
          calc 8 * fbmTraceQuadPow4 (3 / 4) n
              ≤ 64 * C ^ 4 * (n : ℝ) * (∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α)) ^ 3 := hbase n
            _ ≤ 64 * C ^ 4 * (n : ℝ) * (3 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by gcongr
            _ = ((8 * C ^ 2) ^ 2 * 27) * (n : ℝ) ^ 2 := by
                rw [mul_pow, hn13_cube]; ring
        calc Real.sqrt (8 * fbmTraceQuadPow4 (3 / 4) n)
            ≤ Real.sqrt (((8 * C ^ 2) ^ 2 * 27) * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt h8
          _ = Real.sqrt ((8 * C ^ 2) ^ 2 * 27) * Real.sqrt ((n : ℝ) ^ 2) :=
              Real.sqrt_mul (by positivity) ((n : ℝ) ^ 2)
          _ = K₄ * (n : ℝ) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
                Real.sqrt_sq hn_pos.le]
      rw [fbmQuadVarRate_three_quarters]
      calc Real.sqrt (8 * fbmTraceQuadPow4 (3 / 4) n) /
              hermitePartialSumVar (fbmIncrementCorr (3 / 4)) 2 n
          ≤ (K₄ * (n : ℝ)) / (c₀ * (n : ℝ) * Real.log n) :=
            div_le_div₀ (by positivity) hnum (by positivity) (hvar hn)
        _ = (K₄ / c₀) * (1 / Real.log n) := by
            field_simp [hc₀_pos.ne', hn_pos.ne', hlog_pos.ne']
    · have hα_pos : 0 < α := by dsimp only [α]; linarith
      have hα_lt : α < 1 := by dsimp only [α]; linarith
      let M₃ : ℝ := 1 / (1 - α)
      have hM₃_pos : 0 < M₃ := div_pos zero_lt_one (sub_pos.mpr hα_lt)
      let K₃ : ℝ := 8 * C ^ 2 * Real.sqrt (M₃ ^ 3)
      have hK₃_pos : 0 < K₃ := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hC_pos))
        (Real.sqrt_pos.mpr (pow_pos hM₃_pos 3))
      refine ⟨K₃ / 2, half_pos hK₃_pos, fun {n} hn ↦ ?_⟩
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hS_le : ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) ≤
          M₃ * (n : ℝ) ^ (1 - α) :=
        (sum_add_one_rpow_neg_le_of_lt_one hα_pos hα_lt hn1).trans_eq (by dsimp only [M₃]; ring)
      have hS_nonneg : 0 ≤ ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
      have hn_pow : (n : ℝ) * ((n : ℝ) ^ (1 - α)) ^ 3 = (n : ℝ) ^ (8 * H - 4) := by
        calc (n : ℝ) * ((n : ℝ) ^ (1 - α)) ^ 3
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 - α) * (3 : ℕ)) := by
                rw [Real.rpow_one, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]
          _ = (n : ℝ) ^ (1 + (1 - α) * (3 : ℕ)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (8 * H - 4) := by congr 1; dsimp only [α]; push_cast; ring
      have hn_sqrt : Real.sqrt ((n : ℝ) ^ (8 * H - 4)) = (n : ℝ) ^ (4 * H - 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      have hnum : Real.sqrt (8 * fbmTraceQuadPow4 H n) ≤ K₃ * (n : ℝ) ^ (4 * H - 2) := by
        have h8 : 8 * fbmTraceQuadPow4 H n ≤
            ((8 * C ^ 2) ^ 2 * M₃ ^ 3) * (n : ℝ) ^ (8 * H - 4) := by
          calc 8 * fbmTraceQuadPow4 H n
              ≤ 64 * C ^ 4 * (n : ℝ) * (∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ (-α)) ^ 3 := hbase n
            _ ≤ 64 * C ^ 4 * (n : ℝ) * (M₃ * (n : ℝ) ^ (1 - α)) ^ 3 := by gcongr
            _ = ((8 * C ^ 2) ^ 2 * M₃ ^ 3) * ((n : ℝ) * ((n : ℝ) ^ (1 - α)) ^ 3) := by
                rw [mul_pow]; ring
            _ = ((8 * C ^ 2) ^ 2 * M₃ ^ 3) * (n : ℝ) ^ (8 * H - 4) := by rw [hn_pow]
        calc Real.sqrt (8 * fbmTraceQuadPow4 H n)
            ≤ Real.sqrt (((8 * C ^ 2) ^ 2 * M₃ ^ 3) * (n : ℝ) ^ (8 * H - 4)) :=
              Real.sqrt_le_sqrt h8
          _ = Real.sqrt ((8 * C ^ 2) ^ 2 * M₃ ^ 3) * Real.sqrt ((n : ℝ) ^ (8 * H - 4)) :=
              Real.sqrt_mul (by positivity) ((n : ℝ) ^ (8 * H - 4))
          _ = K₃ * (n : ℝ) ^ (4 * H - 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hn_sqrt]
      have hvar : 2 * (n : ℝ) ≤ hermitePartialSumVar (fbmIncrementCorr H) 2 n :=
        two_mul_le_hermitePartialSumVar_fbmIncrementCorr hH0 (by linarith) n
      have hdiv_pow : (n : ℝ) ^ (4 * H - 2) / (n : ℝ) = 1 / (n : ℝ) ^ (3 - 4 * H) := by
        calc (n : ℝ) ^ (4 * H - 2) / (n : ℝ)
            = (n : ℝ) ^ (4 * H - 2) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((4 * H - 2) - 1) := (Real.rpow_sub hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(3 - 4 * H)) := by congr 1; ring
          _ = 1 / (n : ℝ) ^ (3 - 4 * H) := by rw [Real.rpow_neg hn_pos.le, one_div]
      rw [fbmQuadVarRate_of_five_eighths_lt_of_lt_three_quarters _ hgt hlt2]
      calc Real.sqrt (8 * fbmTraceQuadPow4 H n) / hermitePartialSumVar (fbmIncrementCorr H) 2 n
          ≤ (K₃ * (n : ℝ) ^ (4 * H - 2)) / (2 * (n : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hvar
        _ = (K₃ / 2) * ((n : ℝ) ^ (4 * H - 2) / (n : ℝ)) := by ring
        _ = (K₃ / 2) * (1 / (n : ℝ) ^ (3 - 4 * H)) := by rw [hdiv_pow]

/-- Process-level four-regime trace rate bound: for every `0 < H ≤ 3 / 4`, there exists
`c_H > 0` independent of `(B, P)` such that for every fractional Brownian motion `B` with Hurst
parameter `H` and every `n ≥ 2`,
`√(8 * fbmTraceQuadPow4 H n) / Var[fbmQuadVarCentered B H n; P] ≤ fbmQuadVarRate c_H H n`. -/
theorem exists_fbmTraceQuadPow4_div_variance_le_fbmQuadVarRate {H : ℝ} (hH0 : 0 < H)
    (hH1 : H ≤ 3 / 4) :
    ∃ c_H > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFractionalBrownianMotion H B P → ∀ {n : ℕ}, 2 ≤ n →
        Real.sqrt (8 * fbmTraceQuadPow4 H n) / Var[fbmQuadVarCentered B H n; P] ≤
          fbmQuadVarRate c_H H n := by
  obtain ⟨c_H, hc_H, hbound⟩ := exists_fbmTraceQuadPow4_div_le_fbmQuadVarRate hH0 hH1
  refine ⟨c_H, hc_H, ?_⟩
  intro Ω _ B P hB n hn
  rw [variance_fbmQuadVarCentered_eq_hermitePartialSumVar hB hH0.ne' (by omega)]
  exact hbound hn

end TraceRate

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma fbmIncrementCorr_half (d : ℕ) :
    fbmIncrementCorr (1 / 2) d = if d = 0 then 1 else 0 := by
  rcases d with _ | d
  · simpa only [↓reduceIte] using fbmIncrementCorr_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)
  · rw [ite_eq_right (Nat.succ_ne_zero d), fbmIncrementCorr_apply]
    have hge : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
      linarith
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_one,
      abs_of_nonneg hge]
    push_cast
    ring

private lemma fbmIncrementCorr_half_natAbs (i j : ℕ) :
    fbmIncrementCorr (1 / 2) (Int.natAbs ((i : ℤ) - j)) = if i = j then 1 else 0 := by
  rw [fbmIncrementCorr_half]
  simp only [Int.natAbs_eq_zero, sub_eq_zero, Int.natCast_inj]

private lemma hermitePartialSumVar_half (n : ℕ) :
    hermitePartialSumVar (fbmIncrementCorr (1 / 2)) 2 n = 2 * (n : ℝ) := by
  rw [hermitePartialSumVar_apply, Nat.factorial_two, Nat.cast_ofNat]
  simp_rw [fbmIncrementCorr_half_natAbs]
  have hrow : ∀ i ∈ Finset.range n,
      ∑ j ∈ Finset.range n, (if i = j then (1 : ℝ) else 0) ^ 2 = 1 := fun i hi ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun h ↦ absurd hi h)]
    simp
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- At `H = 1 / 2` (standard Brownian increments), the 4-cycle trace simplifies to the identity
matrix trace `fbmTraceQuadPow4 (1 / 2) n = n`. -/
theorem fbmTraceQuadPow4_half (n : ℕ) : fbmTraceQuadPow4 (1 / 2) n = n := by
  rw [fbmTraceQuadPow4_eq_sum_sq]
  have hinner : ∀ i k : ℕ, (∑ j ∈ Finset.range n,
      fbmIncrementCorr (1 / 2) (Int.natAbs ((i : ℤ) - j)) *
        fbmIncrementCorr (1 / 2) (Int.natAbs ((j : ℤ) - k))) =
      if i ∈ Finset.range n ∧ i = k then 1 else 0 := fun i k ↦ by
    simp_rw [fbmIncrementCorr_half_natAbs]
    by_cases hi : i ∈ Finset.range n
    · by_cases hik : i = k
      · subst hik
        rw [ite_eq_left ⟨hi, rfl⟩, Finset.sum_eq_single i
          (fun j _ hji ↦ by simp [hji.symm]) (fun h ↦ absurd hi h)]
        simp
      · rw [ite_eq_right (fun h ↦ hik h.2)]
        exact Finset.sum_eq_zero fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; simp [hik]
          · simp [hij]
    · rw [ite_eq_right (fun h ↦ hi h.1)]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        simp [hij]
  simp_rw [hinner]
  have hrow : ∀ i ∈ Finset.range n,
      ∑ k ∈ Finset.range n, (if i ∈ Finset.range n ∧ i = k then (1 : ℝ) else 0) ^ 2 = 1 :=
    fun i hi ↦ by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm]) (fun h ↦ absurd hi h)]
      simp [hi]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Explicit non-vacuity computation at `H = 1 / 2` and `n = 2`: `fbmTraceQuadPow4 (1 / 2) 2 = 2`,
`hermitePartialSumVar (fbmIncrementCorr (1 / 2)) 2 2 = 4`, and the ratio equals `1`. -/
theorem fbmTraceQuadPow4_half_two :
    fbmTraceQuadPow4 (1 / 2) 2 = 2 ∧
      hermitePartialSumVar (fbmIncrementCorr (1 / 2)) 2 2 = 4 ∧
      Real.sqrt (8 * fbmTraceQuadPow4 (1 / 2) 2) /
        hermitePartialSumVar (fbmIncrementCorr (1 / 2)) 2 2 = 1 := by
  have htr : fbmTraceQuadPow4 (1 / 2) 2 = 2 := by simpa using fbmTraceQuadPow4_half 2
  have hvar : hermitePartialSumVar (fbmIncrementCorr (1 / 2)) 2 2 = 4 := by
    rw [hermitePartialSumVar_half]; norm_num
  refine ⟨htr, hvar, ?_⟩
  rw [htr, hvar, show (8 : ℝ) * 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Sharpness of the `H = 3 / 4` logarithmic variance lower bound: for `H = 1 / 2`,
`hermitePartialSumVar (fbmIncrementCorr (1 / 2)) 2 n = 2 * n`, so no `c₀ > 0` satisfies
`c₀ * n * log n ≤ hermitePartialSumVar (fbmIncrementCorr (1 / 2)) 2 n` for all `n ≥ 2`. -/
theorem not_exists_variance_log_lower_bound_half :
    ¬ ∃ c₀ > 0, ∀ {n : ℕ}, 2 ≤ n →
      c₀ * (n : ℝ) * Real.log n ≤ hermitePartialSumVar (fbmIncrementCorr (1 / 2)) 2 n := by
  rintro ⟨c₀, hc₀, hbound⟩
  have htend : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((htend.eventually_gt_atTop (2 / c₀)).and
    (eventually_ge_atTop 2))
  obtain ⟨hlog, hN2⟩ := hN N le_rfl
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hle := hbound hN2
  rw [hermitePartialSumVar_half N] at hle
  have hlt : 2 * (N : ℝ) < c₀ * (N : ℝ) * Real.log N := by
    have h1 : 2 < c₀ * Real.log N := (div_lt_iff₀' hc₀).mp hlog
    nlinarith [hN_pos]
  linarith

private lemma one_le_fbmTraceQuadPow4 {H : ℝ} (hH : H ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ fbmTraceQuadPow4 H n := by
  rw [fbmTraceQuadPow4_eq_sum_sq]
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  let g : ℕ → ℕ → ℝ := fun i k ↦ ∑ j ∈ Finset.range n,
    fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j)) *
      fbmIncrementCorr H (Int.natAbs ((j : ℤ) - k))
  have hinner : 1 ≤ g 0 0 := by
    have h0eq : fbmIncrementCorr H (Int.natAbs (((0 : ℕ) : ℤ) - (0 : ℕ))) *
        fbmIncrementCorr H (Int.natAbs (((0 : ℕ) : ℤ) - (0 : ℕ))) = 1 := by
      rw [sub_self, Int.natAbs_zero, fbmIncrementCorr_zero hH, one_mul]
    calc (1 : ℝ) = fbmIncrementCorr H (Int.natAbs (((0 : ℕ) : ℤ) - (0 : ℕ))) *
            fbmIncrementCorr H (Int.natAbs (((0 : ℕ) : ℤ) - (0 : ℕ))) := h0eq.symm
      _ ≤ g 0 0 :=
          Finset.single_le_sum
            (f := fun j : ℕ ↦ fbmIncrementCorr H (Int.natAbs (((0 : ℕ) : ℤ) - (j : ℤ))) *
              fbmIncrementCorr H (Int.natAbs ((j : ℤ) - ((0 : ℕ) : ℤ))))
            (fun j _ ↦ by
              have hsymm : Int.natAbs (((0 : ℕ) : ℤ) - (j : ℤ)) =
                  Int.natAbs ((j : ℤ) - ((0 : ℕ) : ℤ)) := by
                rw [← Int.natAbs_neg ((j : ℤ) - ((0 : ℕ) : ℤ)), neg_sub]
              rw [hsymm]
              exact mul_self_nonneg _) h0
  have hterm0 : (1 : ℝ) ≤ (g 0 0) ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
      _ ≤ (g 0 0) ^ 2 := pow_le_pow_left₀ zero_le_one hinner 2
  calc (1 : ℝ) ≤ (g 0 0) ^ 2 := hterm0
    _ ≤ ∑ k ∈ Finset.range n, (g 0 k) ^ 2 :=
        Finset.single_le_sum (f := fun k : ℕ ↦ (g 0 k) ^ 2) (fun _ _ ↦ sq_nonneg _) h0
    _ ≤ ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, (g i k) ^ 2 :=
        Finset.single_le_sum (f := fun i : ℕ ↦ ∑ k ∈ Finset.range n, (g i k) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h0

/-- Failure of the `fbmQuadVarRate` bound above `H = 3 / 4`: for any `3 / 4 < H ≤ 1`,
`fbmQuadVarRate c_H H n = 0` whereas the normalized trace ratio remains strictly positive. -/
theorem not_exists_fbmTraceQuadPow4_div_le_fbmQuadVarRate_of_three_quarters_lt
    {H : ℝ} (hH : 3 / 4 < H) (hH1 : H ≤ 1) :
    ¬ ∃ c_H > 0, ∀ {n : ℕ}, 2 ≤ n →
      Real.sqrt (8 * fbmTraceQuadPow4 H n) /
        hermitePartialSumVar (fbmIncrementCorr H) 2 n ≤
        fbmQuadVarRate c_H H n := by
  rintro ⟨c_H, _, hbound⟩
  have hle := hbound (n := 2) le_rfl
  rw [fbmQuadVarRate_of_three_quarters_lt c_H hH 2] at hle
  have htr : 0 < Real.sqrt (8 * fbmTraceQuadPow4 H 2) :=
    Real.sqrt_pos.mpr (by
      linarith [one_le_fbmTraceQuadPow4 (by linarith : H ≠ 0) (by omega : 1 ≤ 2)])
  have hvar : 0 < hermitePartialSumVar (fbmIncrementCorr H) 2 2 :=
    lt_of_lt_of_le (by positivity)
      (two_mul_le_hermitePartialSumVar_fbmIncrementCorr (by linarith) hH1 2)
  exact absurd (div_pos htr hvar) (not_lt.mpr hle)

/-- Boundary failure of `fbmQuadVarRate` at `n = 1` in the logarithmic regimes `H = 5 / 8` and
`H = 3 / 4`, where `log 1 = 0` while the normalized trace ratio equals `√2`. -/
theorem not_fbmTraceQuadPow4_div_le_fbmQuadVarRate_one (c : ℝ) :
    ¬ (Real.sqrt (8 * fbmTraceQuadPow4 (5 / 8) 1) /
        hermitePartialSumVar (fbmIncrementCorr (5 / 8)) 2 1 ≤ fbmQuadVarRate c (5 / 8) 1) ∧
    ¬ (Real.sqrt (8 * fbmTraceQuadPow4 (3 / 4) 1) /
        hermitePartialSumVar (fbmIncrementCorr (3 / 4)) 2 1 ≤ fbmQuadVarRate c (3 / 4) 1) := by
  have hpos : ∀ {H : ℝ}, 0 < H → H ≤ 1 →
      0 < Real.sqrt (8 * fbmTraceQuadPow4 H 1) /
        hermitePartialSumVar (fbmIncrementCorr H) 2 1 := fun {H} hH0 hH1 ↦ by
    have htr : 0 < Real.sqrt (8 * fbmTraceQuadPow4 H 1) :=
      Real.sqrt_pos.mpr (by linarith [one_le_fbmTraceQuadPow4 hH0.ne' le_rfl])
    have hvar : 0 < hermitePartialSumVar (fbmIncrementCorr H) 2 1 :=
      lt_of_lt_of_le (by positivity)
        (two_mul_le_hermitePartialSumVar_fbmIncrementCorr hH0 hH1 1)
    exact div_pos htr hvar
  constructor
  · rw [fbmQuadVarRate_five_eighths, Nat.cast_one, Real.log_one,
      Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), zero_div, mul_zero]
    exact not_le.mpr (hpos (H := 5 / 8) (by norm_num) (by norm_num))
  · rw [fbmQuadVarRate_three_quarters, Nat.cast_one, Real.log_one, div_zero, mul_zero]
    exact not_le.mpr (hpos (H := 3 / 4) (by norm_num) (by norm_num))

end Witnesses

end ProbabilityTheory
