module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Topology.Algebra.InfiniteSum.Module

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrete Stein and Invertible Sylvester–Lyapunov Operator Equations

For bounded linear operators `A : E →L[ℂ] E` and `B : F →L[ℂ] F` on complex Banach spaces `E`
and `F` whose spectra lie in the open unit disk `Metric.ball (0 : ℂ) 1`, this module establishes
absolute operator-norm convergence of the discrete Stein series
`∑' n : ℕ, (A ^ n) ∘L C ∘L (B ^ n)`, proves existence and uniqueness of solutions to the discrete
Stein equation `X - A ∘L X ∘L B = C`, and deduces existence, uniqueness, and explicit series
formulas for the associated invertible Sylvester–Lyapunov equations `Z ∘L u - A ∘L Z = C`,
`Z ∘L u⁻¹ - A ∘L Z = C`, and `u ∘L Z - Z ∘L B = C`.

## Main declarations

* `ContinuousLinearMap.steinSeries`, `ContinuousLinearMap.steinSeries_def`: the discrete Stein
  series `∑' n : ℕ, (A ^ n) ∘L C ∘L (B ^ n)` and its definitional unfolding lemma.
* `ContinuousLinearMap.steinSeries_zero_right`, `ContinuousLinearMap.steinSeries_zero_left`,
  `ContinuousLinearMap.steinSeries_zero_mid`, `ContinuousLinearMap.steinSeries_neg`,
  `ContinuousLinearMap.steinSeries_smul`, `ContinuousLinearMap.steinSeries_add`,
  `ContinuousLinearMap.steinSeries_sub`, `ContinuousLinearMap.steinSeries_apply`: algebraic and
  evaluation API.
* `ContinuousLinearMap.exists_norm_pow_le_of_spectrum_subset_ball`,
  `ContinuousLinearMap.tendsto_pow_atTop_nhds_zero_of_spectrum_subset_ball`,
  `ContinuousLinearMap.summable_pow_comp_comp_pow`, `ContinuousLinearMap.hasSum_steinSeries`:
  Gelfand spectral-radius power decay and summability of the Stein series.
* `ContinuousLinearMap.steinSeries_sub_comp`,
  `ContinuousLinearMap.sub_pow_comp_comp_pow_eq_sum`,
  `ContinuousLinearMap.eq_steinSeries_of_sub_comp_eq`,
  `ContinuousLinearMap.sub_comp_eq_iff_eq_steinSeries`,
  `ContinuousLinearMap.existsUnique_stein_solution`: existence and uniqueness for the discrete
  Stein equation `X - A ∘L X ∘L B = C`.
* `ContinuousLinearMap.steinSeries_comp_sub_comp`,
  `ContinuousLinearMap.eq_steinSeries_of_comp_sub_comp_eq`,
  `ContinuousLinearMap.existsUnique_sylvester_solution`,
  `ContinuousLinearMap.steinSeries_comp_inv_sub_comp`,
  `ContinuousLinearMap.eq_steinSeries_of_comp_inv_sub_comp_eq`,
  `ContinuousLinearMap.existsUnique_lyapunov_inv_solution`,
  `ContinuousLinearMap.comp_steinSeries_sub_comp`,
  `ContinuousLinearMap.eq_steinSeries_of_comp_sub_comp_right_eq`,
  `ContinuousLinearMap.existsUnique_sylvester_left_solution`: existence, uniqueness, and explicit
  formulas for invertible Sylvester–Lyapunov operator equations.
* `ContinuousLinearMap.steinSeries_smul_id_complex`: closed-form scalar witness on `ℂ`.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace ContinuousLinearMap

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The discrete Stein operator series `∑' n : ℕ, (A ^ n) ∘L C ∘L (B ^ n)` associated with bounded
operators `A : E →L[ℂ] E`, `B : F →L[ℂ] F`, and `C : F →L[ℂ] E`. -/
def steinSeries (A : E →L[ℂ] E) (B : F →L[ℂ] F) (C : F →L[ℂ] E) : F →L[ℂ] E :=
  ∑' n : ℕ, (A ^ n) ∘L C ∘L (B ^ n)

/-- Definitional expansion of `ContinuousLinearMap.steinSeries`. -/
theorem steinSeries_def (A : E →L[ℂ] E) (B : F →L[ℂ] F) (C : F →L[ℂ] E) :
    steinSeries A B C = ∑' n : ℕ, (A ^ n) ∘L C ∘L (B ^ n) := by rfl

@[simp]
theorem steinSeries_zero_right (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    steinSeries A B (0 : F →L[ℂ] E) = 0 := by
  simp [steinSeries_def]

@[simp]
theorem steinSeries_zero_left (B : F →L[ℂ] F) (C : F →L[ℂ] E) :
    steinSeries (0 : E →L[ℂ] E) B C = C := by
  rw [steinSeries_def]
  have hterm : (fun n : ℕ ↦ ((0 : E →L[ℂ] E) ^ n) ∘L C ∘L (B ^ n)) =
      fun n : ℕ ↦ if n = 0 then C else 0 := by
    ext n
    cases n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
  rw [hterm, tsum_ite_eq]

@[simp]
theorem steinSeries_zero_mid (A : E →L[ℂ] E) (C : F →L[ℂ] E) :
    steinSeries A (0 : F →L[ℂ] F) C = C := by
  rw [steinSeries_def]
  have hterm : (fun n : ℕ ↦ (A ^ n) ∘L C ∘L ((0 : F →L[ℂ] F) ^ n)) =
      fun n : ℕ ↦ if n = 0 then C else 0 := by
    ext n
    cases n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
  rw [hterm, tsum_ite_eq]

@[simp]
theorem steinSeries_neg (A : E →L[ℂ] E) (B : F →L[ℂ] F) (C : F →L[ℂ] E) :
    steinSeries A B (-C) = -steinSeries A B C := by
  simp [steinSeries_def, tsum_neg]

/-- Left-right sandwiching `X ↦ A ∘L X ∘L B` as a continuous linear endomorphism of `F →L[ℂ] E`. -/
private def sandwichCLM (A : E →L[ℂ] E) (B : F →L[ℂ] F) : (F →L[ℂ] E) →L[ℂ] (F →L[ℂ] E) :=
  (ContinuousLinearMap.compL ℂ F E E A).comp ((ContinuousLinearMap.compL ℂ F F E).flip B)

private theorem sandwichCLM_apply (A : E →L[ℂ] E) (B : F →L[ℂ] F) (X : F →L[ℂ] E) :
    sandwichCLM A B X = A ∘L X ∘L B := rfl

private theorem unit_mul_inv_comp (u : (F →L[ℂ] F)ˣ) :
    (u : F →L[ℂ] F) ∘L (↑u⁻¹ : F →L[ℂ] F) = ContinuousLinearMap.id ℂ F := by
  rw [← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def]

private theorem unit_inv_mul_comp (u : (F →L[ℂ] F)ˣ) :
    (↑u⁻¹ : F →L[ℂ] F) ∘L (u : F →L[ℂ] F) = ContinuousLinearMap.id ℂ F := by
  rw [← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def]

/-- Telescoping partial-sum identity for any solution of the discrete Stein equation
`X - A ∘L X ∘L B = C`. -/
theorem sub_pow_comp_comp_pow_eq_sum {A : E →L[ℂ] E} {B : F →L[ℂ] F} {C X : F →L[ℂ] E}
    (hX : X - A ∘L X ∘L B = C) (n : ℕ) :
    X - (A ^ n) ∘L X ∘L (B ^ n) = ∑ k ∈ Finset.range n, (A ^ k) ∘L C ∘L (B ^ k) := by
  induction n with
  | zero =>
    simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← hX]
    have hstep : (A ^ n) ∘L (X - A ∘L X ∘L B) ∘L (B ^ n) =
        (A ^ n) ∘L X ∘L (B ^ n) - (A ^ (n + 1)) ∘L X ∘L (B ^ (n + 1)) := by
      have hA : A ^ (n + 1) = (A ^ n) ∘L A := by
        rw [pow_succ, ContinuousLinearMap.mul_def]
      have hB : B ^ (n + 1) = B ∘L (B ^ n) := by
        rw [pow_succ', ContinuousLinearMap.mul_def]
      rw [hA, hB, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [hstep]
    abel

end Basic

section PowerDecay

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- If `spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1`, then by Gelfand's spectral radius formula there
exists `r ∈ (0, 1)` such that `‖A ^ n‖ ≤ r ^ n` for all sufficiently large `n : ℕ`. -/
theorem exists_norm_pow_le_of_spectrum_subset_ball {A : E →L[ℂ] E}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, ‖A ^ n‖ ≤ r ^ n := by
  by_cases hE : Subsingleton E
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Filter.Eventually.of_forall fun n ↦ ?_⟩
    have : Subsingleton (E →L[ℂ] E) := inferInstance
    rw [Subsingleton.elim (A ^ n) 0, norm_zero]
    positivity
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    have : Nontrivial (E →L[ℂ] E) := by
      obtain ⟨x, hx⟩ := exists_ne (0 : E)
      exact ⟨1, 0, fun h ↦ hx (by simpa using DFunLike.congr_fun h x)⟩
    obtain ⟨z₀, hz₀, hz₀_rad⟩ := _root_.spectrum.exists_nnNorm_eq_spectralRadius A
    have hz₀_lt : ‖z₀‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hA hz₀
    let r : ℝ := (‖z₀‖ + 1) / 2
    have hr_gt : ‖z₀‖ < r := by dsimp [r]; linarith
    have hr_lt : r < 1 := by dsimp [r]; linarith
    have hr_pos : 0 < r := (norm_nonneg z₀).trans_lt hr_gt
    have hlt_enn : spectralRadius ℂ A < ENNReal.ofReal r := by
      rw [← hz₀_rad, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by simpa using hr_gt)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((_root_.spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A).eventually_lt_const
        hlt_enn)
    refine ⟨r, ⟨hr_pos, hr_lt⟩, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
    have hroot : ‖A ^ n‖ ^ (1 / (n : ℝ)) < r :=
      (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hN n ((le_max_left N 1).trans hn))
    calc
      ‖A ^ n‖ = (‖A ^ n‖ ^ (1 / (n : ℝ))) ^ (n : ℝ) := by
        rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ r ^ (n : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hroot.le hn_pos.le
      _ = r ^ n := Real.rpow_natCast r n

/-- If `spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1`, then `A ^ n → 0` in operator norm as `n → ∞`. -/
theorem tendsto_pow_atTop_nhds_zero_of_spectrum_subset_ball {A : E →L[ℂ] E}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ A ^ n) atTop (𝓝 0) := by
  obtain ⟨r, ⟨hr0, hr1⟩, hbound⟩ := exists_norm_pow_le_of_spectrum_subset_ball hA
  refine squeeze_zero_norm' hbound (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)

/-- If both `A : E →L[ℂ] E` and `B : F →L[ℂ] F` have spectra contained in the open unit disk, then
the discrete Stein series `fun n : ℕ ↦ (A ^ n) ∘L C ∘L (B ^ n)` is summable in operator norm for
every bounded operator `C : F →L[ℂ] E`. -/
theorem summable_pow_comp_comp_pow {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1)
    (C : F →L[ℂ] E) :
    Summable (fun n : ℕ ↦ (A ^ n) ∘L C ∘L (B ^ n)) := by
  obtain ⟨rA, ⟨hrA0, hrA1⟩, hboundA⟩ := exists_norm_pow_le_of_spectrum_subset_ball hA
  obtain ⟨rB, ⟨hrB0, hrB1⟩, hboundB⟩ := exists_norm_pow_le_of_spectrum_subset_ball hB
  have hprod0 : 0 ≤ rA * rB := mul_nonneg hrA0.le hrB0.le
  have hprod1 : rA * rB < 1 := by
    calc
      rA * rB < 1 * 1 := mul_lt_mul'' hrA1 hrB1 hrA0.le hrB0.le
      _ = 1 := one_mul 1
  refine .of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one hprod0 hprod1).mul_left ‖C‖) ?_
  filter_upwards [hboundA, hboundB] with n hnA hnB
  calc
    ‖(A ^ n) ∘L C ∘L (B ^ n)‖ ≤ ‖A ^ n‖ * ‖C ∘L (B ^ n)‖ := opNorm_comp_le _ _
    _ ≤ ‖A ^ n‖ * (‖C‖ * ‖B ^ n‖) :=
      mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ rA ^ n * (‖C‖ * rB ^ n) := by
      gcongr
    _ = ‖C‖ * (rA * rB) ^ n := by
      rw [mul_pow]; ring

/-- Under the open-unit-disk spectral hypotheses, `steinSeries A B C` is the sum of the series
`fun n : ℕ ↦ (A ^ n) ∘L C ∘L (B ^ n)`. -/
theorem hasSum_steinSeries {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1)
    (C : F →L[ℂ] E) :
    HasSum (fun n : ℕ ↦ (A ^ n) ∘L C ∘L (B ^ n)) (steinSeries A B C) :=
  (summable_pow_comp_comp_pow hA hB C).hasSum

/-- Linearity in the right-hand side `C` under the spectral hypotheses. -/
theorem steinSeries_add {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1)
    (C₁ C₂ : F →L[ℂ] E) :
    steinSeries A B (C₁ + C₂) = steinSeries A B C₁ + steinSeries A B C₂ := by
  rw [steinSeries_def, steinSeries_def, steinSeries_def]
  have hterm : (fun n : ℕ ↦ (A ^ n) ∘L (C₁ + C₂) ∘L (B ^ n)) =
      fun n : ℕ ↦ (A ^ n) ∘L C₁ ∘L (B ^ n) + (A ^ n) ∘L C₂ ∘L (B ^ n) := by
    ext n
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [hterm, (summable_pow_comp_comp_pow hA hB C₁).tsum_add (summable_pow_comp_comp_pow hA hB C₂)]

/-- Subtraction in the right-hand side `C` under the spectral hypotheses. -/
theorem steinSeries_sub {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1)
    (C₁ C₂ : F →L[ℂ] E) :
    steinSeries A B (C₁ - C₂) = steinSeries A B C₁ - steinSeries A B C₂ := by
  rw [sub_eq_add_neg, steinSeries_add hA hB, steinSeries_neg, ← sub_eq_add_neg]

/-- Scalar homogeneity in the right-hand side `C` under the spectral hypotheses. -/
theorem steinSeries_smul {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1)
    (c : ℂ) (C : F →L[ℂ] E) :
    steinSeries A B (c • C) = c • steinSeries A B C := by
  rw [steinSeries_def, steinSeries_def]
  have hterm : (fun n : ℕ ↦ (A ^ n) ∘L (c • C) ∘L (B ^ n)) =
      fun n : ℕ ↦ c • ((A ^ n) ∘L C ∘L (B ^ n)) := by
    ext n
    simp [ContinuousLinearMap.smul_comp]
  rw [hterm, (summable_pow_comp_comp_pow hA hB C).tsum_const_smul]

/-- Pointwise evaluation of `steinSeries A B C` on a vector `x : F`. -/
theorem steinSeries_apply {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1)
    (C : F →L[ℂ] E) (x : F) :
    steinSeries A B C x = ∑' n : ℕ, (A ^ n) (C ((B ^ n) x)) := by
  rw [steinSeries_def]
  exact ((ContinuousLinearMap.apply ℂ E x).map_tsum (summable_pow_comp_comp_pow hA hB C))

end PowerDecay

section SteinEquation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Existence for the discrete Stein equation:** if `spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1` and
`spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1`, then `steinSeries A B C` satisfies
`X - A ∘L X ∘L B = C`. -/
theorem steinSeries_sub_comp {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1)
    (C : F →L[ℂ] E) :
    steinSeries A B C - A ∘L steinSeries A B C ∘L B = C := by
  have hsum : Summable (fun n : ℕ ↦ (A ^ n) ∘L C ∘L (B ^ n)) :=
    summable_pow_comp_comp_pow hA hB C
  have hsplit : steinSeries A B C = C + ∑' n : ℕ, (A ^ (n + 1)) ∘L C ∘L (B ^ (n + 1)) := by
    rw [steinSeries_def, hsum.tsum_eq_zero_add]
    simp [ContinuousLinearMap.one_def]
  have hshift : A ∘L steinSeries A B C ∘L B = ∑' n : ℕ, (A ^ (n + 1)) ∘L C ∘L (B ^ (n + 1)) := by
    change sandwichCLM A B (steinSeries A B C) = _
    rw [steinSeries_def, (sandwichCLM A B).map_tsum hsum]
    congr 1
    ext n
    rw [sandwichCLM_apply]
    have hA' : A ^ (n + 1) = A ∘L (A ^ n) := by rw [pow_succ', ContinuousLinearMap.mul_def]
    have hB' : B ^ (n + 1) = (B ^ n) ∘L B := by rw [pow_succ, ContinuousLinearMap.mul_def]
    rw [hA', hB']
    simp only [ContinuousLinearMap.comp_assoc]
  rw [hshift, hsplit, add_sub_cancel_right]

/-- **Uniqueness for the discrete Stein equation:** if `spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1` and
`spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1`, then any solution `X` of `X - A ∘L X ∘L B = C` equals
`steinSeries A B C`. -/
theorem eq_steinSeries_of_sub_comp_eq {A : E →L[ℂ] E} {B : F →L[ℂ] F} {C X : F →L[ℂ] E}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1)
    (hX : X - A ∘L X ∘L B = C) :
    X = steinSeries A B C := by
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (A ^ k) ∘L C ∘L (B ^ k))
      atTop (𝓝 (steinSeries A B C)) :=
    (hasSum_steinSeries hA hB C).tendsto_sum_nat
  have hlim_rem : Tendsto (fun n : ℕ ↦ (A ^ n) ∘L X ∘L (B ^ n)) atTop (𝓝 0) :=
    (summable_pow_comp_comp_pow hA hB X).tendsto_atTop_zero
  have hlim_lhs : Tendsto (fun n : ℕ ↦ X - (A ^ n) ∘L X ∘L (B ^ n)) atTop (𝓝 X) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim_rem
  have hlim_eq : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (A ^ k) ∘L C ∘L (B ^ k)) atTop (𝓝 X) :=
    hlim_lhs.congr (sub_pow_comp_comp_pow_eq_sum hX)
  exact tendsto_nhds_unique hlim_eq hlim_rhs

/-- Characterization of solutions to the discrete Stein equation `X - A ∘L X ∘L B = C`. -/
theorem sub_comp_eq_iff_eq_steinSeries {A : E →L[ℂ] E} {B : F →L[ℂ] F} {C X : F →L[ℂ] E}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1) :
    X - A ∘L X ∘L B = C ↔ X = steinSeries A B C :=
  ⟨eq_steinSeries_of_sub_comp_eq hA hB, fun h ↦ h ▸ steinSeries_sub_comp hA hB C⟩

/-- **Existence and uniqueness for the discrete Stein equation:** if `A` and `B` have spectra in
the open unit disk, then `X - A ∘L X ∘L B = C` has a unique solution `X : F →L[ℂ] E`. -/
theorem existsUnique_stein_solution {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1) (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1)
    (C : F →L[ℂ] E) :
    ∃! X : F →L[ℂ] E, X - A ∘L X ∘L B = C :=
  ⟨steinSeries A B C, steinSeries_sub_comp hA hB C, fun _ hX ↦
    eq_steinSeries_of_sub_comp_eq hA hB hX⟩

end SteinEquation

section InvertibleSylvester

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Explicit solution of the right-invertible Sylvester equation `Z ∘L u - A ∘L Z = C`:**
when `spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1` and `u : (F →L[ℂ] F)ˣ` satisfies
`spectrum ℂ (↑u⁻¹ : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1`, the Stein series
`steinSeries A (↑u⁻¹) (C ∘L (↑u⁻¹))` solves `Z ∘L u - A ∘L Z = C`. -/
theorem steinSeries_comp_sub_comp {A : E →L[ℂ] E} {u : (F →L[ℂ] F)ˣ}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1)
    (hu : spectrum ℂ (↑u⁻¹ : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1) (C : F →L[ℂ] E) :
    steinSeries A (↑u⁻¹ : F →L[ℂ] F) (C ∘L (↑u⁻¹ : F →L[ℂ] F)) ∘L (u : F →L[ℂ] F) -
      A ∘L steinSeries A (↑u⁻¹ : F →L[ℂ] F) (C ∘L (↑u⁻¹ : F →L[ℂ] F)) = C := by
  have h := congrArg (fun T : F →L[ℂ] E ↦ T ∘L (u : F →L[ℂ] F))
    (steinSeries_sub_comp hA hu (C ∘L (↑u⁻¹ : F →L[ℂ] F)))
  simpa only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
    unit_inv_mul_comp, ContinuousLinearMap.comp_id] using h

/-- **Uniqueness for the right-invertible Sylvester equation `Z ∘L u - A ∘L Z = C`:**
any solution `Z` equals `steinSeries A (↑u⁻¹) (C ∘L (↑u⁻¹))`. -/
theorem eq_steinSeries_of_comp_sub_comp_eq {A : E →L[ℂ] E} {u : (F →L[ℂ] F)ˣ}
    {C Z : F →L[ℂ] E} (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1)
    (hu : spectrum ℂ (↑u⁻¹ : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1)
    (hZ : Z ∘L (u : F →L[ℂ] F) - A ∘L Z = C) :
    Z = steinSeries A (↑u⁻¹ : F →L[ℂ] F) (C ∘L (↑u⁻¹ : F →L[ℂ] F)) := by
  apply eq_steinSeries_of_sub_comp_eq hA hu
  have h := congrArg (fun T : F →L[ℂ] E ↦ T ∘L (↑u⁻¹ : F →L[ℂ] F)) hZ
  simpa only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
    unit_mul_inv_comp, ContinuousLinearMap.comp_id] using h

/-- **Existence and uniqueness for the right-invertible Sylvester equation:** if
`spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1` and `u : (F →L[ℂ] F)ˣ` has
`spectrum ℂ (↑u⁻¹ : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1`, then `Z ∘L u - A ∘L Z = C` has a unique
solution `Z : F →L[ℂ] E`. -/
theorem existsUnique_sylvester_solution {A : E →L[ℂ] E} {u : (F →L[ℂ] F)ˣ}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1)
    (hu : spectrum ℂ (↑u⁻¹ : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1) (C : F →L[ℂ] E) :
    ∃! Z : F →L[ℂ] E, Z ∘L (u : F →L[ℂ] F) - A ∘L Z = C :=
  ⟨steinSeries A (↑u⁻¹ : F →L[ℂ] F) (C ∘L (↑u⁻¹ : F →L[ℂ] F)),
    steinSeries_comp_sub_comp hA hu C,
    fun _ hZ ↦ eq_steinSeries_of_comp_sub_comp_eq hA hu hZ⟩

/-- **Explicit solution of the inverse-unit Lyapunov equation `Z ∘L u⁻¹ - A ∘L Z = C`:**
when `spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1` and `u : (F →L[ℂ] F)ˣ` satisfies
`spectrum ℂ (u : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1`, the Stein series
`steinSeries A (u : F →L[ℂ] F) (C ∘L (u : F →L[ℂ] F))` solves `Z ∘L u⁻¹ - A ∘L Z = C`. -/
theorem steinSeries_comp_inv_sub_comp {A : E →L[ℂ] E} {u : (F →L[ℂ] F)ˣ}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1)
    (hu : spectrum ℂ (u : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1) (C : F →L[ℂ] E) :
    steinSeries A (u : F →L[ℂ] F) (C ∘L (u : F →L[ℂ] F)) ∘L (↑u⁻¹ : F →L[ℂ] F) -
      A ∘L steinSeries A (u : F →L[ℂ] F) (C ∘L (u : F →L[ℂ] F)) = C := by
  simpa only [inv_inv] using steinSeries_comp_sub_comp (u := u⁻¹) hA (by simpa only [inv_inv]) C

/-- **Uniqueness for the inverse-unit Lyapunov equation `Z ∘L u⁻¹ - A ∘L Z = C`:**
any solution `Z` equals `steinSeries A (u : F →L[ℂ] F) (C ∘L (u : F →L[ℂ] F))`. -/
theorem eq_steinSeries_of_comp_inv_sub_comp_eq {A : E →L[ℂ] E} {u : (F →L[ℂ] F)ˣ}
    {C Z : F →L[ℂ] E} (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1)
    (hu : spectrum ℂ (u : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1)
    (hZ : Z ∘L (↑u⁻¹ : F →L[ℂ] F) - A ∘L Z = C) :
    Z = steinSeries A (u : F →L[ℂ] F) (C ∘L (u : F →L[ℂ] F)) := by
  simpa only [inv_inv] using
    eq_steinSeries_of_comp_sub_comp_eq (u := u⁻¹) hA (by simpa only [inv_inv]) hZ

/-- **Existence and uniqueness for the inverse-unit Lyapunov equation:** if
`spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1` and `u : (F →L[ℂ] F)ˣ` has
`spectrum ℂ (u : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1`, then `Z ∘L u⁻¹ - A ∘L Z = C` has a unique
solution `Z : F →L[ℂ] E`. -/
theorem existsUnique_lyapunov_inv_solution {A : E →L[ℂ] E} {u : (F →L[ℂ] F)ˣ}
    (hA : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) 1)
    (hu : spectrum ℂ (u : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1) (C : F →L[ℂ] E) :
    ∃! Z : F →L[ℂ] E, Z ∘L (↑u⁻¹ : F →L[ℂ] F) - A ∘L Z = C :=
  ⟨steinSeries A (u : F →L[ℂ] F) (C ∘L (u : F →L[ℂ] F)),
    steinSeries_comp_inv_sub_comp hA hu C,
    fun _ hZ ↦ eq_steinSeries_of_comp_inv_sub_comp_eq hA hu hZ⟩

/-- **Explicit solution of the left-invertible Sylvester equation `u ∘L Z - Z ∘L B = C`:**
when `u : (E →L[ℂ] E)ˣ` satisfies `spectrum ℂ (↑u⁻¹ : E →L[ℂ] E) ⊆ Metric.ball (0 : ℂ) 1` and
`spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1`, the Stein series
`steinSeries (↑u⁻¹) B ((↑u⁻¹) ∘L C)` solves `u ∘L Z - Z ∘L B = C`. -/
theorem comp_steinSeries_sub_comp {u : (E →L[ℂ] E)ˣ} {B : F →L[ℂ] F}
    (hu : spectrum ℂ (↑u⁻¹ : E →L[ℂ] E) ⊆ Metric.ball (0 : ℂ) 1)
    (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1) (C : F →L[ℂ] E) :
    (u : E →L[ℂ] E) ∘L steinSeries (↑u⁻¹ : E →L[ℂ] E) B ((↑u⁻¹ : E →L[ℂ] E) ∘L C) -
      steinSeries (↑u⁻¹ : E →L[ℂ] E) B ((↑u⁻¹ : E →L[ℂ] E) ∘L C) ∘L B = C := by
  have h := congrArg (fun T : F →L[ℂ] E ↦ (u : E →L[ℂ] E) ∘L T)
    (steinSeries_sub_comp hu hB ((↑u⁻¹ : E →L[ℂ] E) ∘L C))
  simpa only [ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc,
    unit_mul_inv_comp, ContinuousLinearMap.id_comp] using h

/-- **Uniqueness for the left-invertible Sylvester equation `u ∘L Z - Z ∘L B = C`:**
any solution `Z` equals `steinSeries (↑u⁻¹) B ((↑u⁻¹) ∘L C)`. -/
theorem eq_steinSeries_of_comp_sub_comp_right_eq {u : (E →L[ℂ] E)ˣ} {B : F →L[ℂ] F}
    {C Z : F →L[ℂ] E} (hu : spectrum ℂ (↑u⁻¹ : E →L[ℂ] E) ⊆ Metric.ball (0 : ℂ) 1)
    (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1) (hZ : (u : E →L[ℂ] E) ∘L Z - Z ∘L B = C) :
    Z = steinSeries (↑u⁻¹ : E →L[ℂ] E) B ((↑u⁻¹ : E →L[ℂ] E) ∘L C) := by
  apply eq_steinSeries_of_sub_comp_eq hu hB
  have h := congrArg (fun T : F →L[ℂ] E ↦ (↑u⁻¹ : E →L[ℂ] E) ∘L T) hZ
  simpa only [ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc,
    unit_inv_mul_comp, ContinuousLinearMap.id_comp] using h

/-- **Existence and uniqueness for the left-invertible Sylvester equation:** if `u : (E →L[ℂ] E)ˣ`
satisfies `spectrum ℂ (↑u⁻¹ : E →L[ℂ] E) ⊆ Metric.ball (0 : ℂ) 1` and
`spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1`, then `u ∘L Z - Z ∘L B = C` has a unique solution
`Z : F →L[ℂ] E`. -/
theorem existsUnique_sylvester_left_solution {u : (E →L[ℂ] E)ˣ} {B : F →L[ℂ] F}
    (hu : spectrum ℂ (↑u⁻¹ : E →L[ℂ] E) ⊆ Metric.ball (0 : ℂ) 1)
    (hB : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1) (C : F →L[ℂ] E) :
    ∃! Z : F →L[ℂ] E, (u : E →L[ℂ] E) ∘L Z - Z ∘L B = C :=
  ⟨steinSeries (↑u⁻¹ : E →L[ℂ] E) B ((↑u⁻¹ : E →L[ℂ] E) ∘L C),
    comp_steinSeries_sub_comp hu hB C,
    fun _ hZ ↦ eq_steinSeries_of_comp_sub_comp_right_eq hu hB hZ⟩

end InvertibleSylvester

section Witness

/-- Concrete scalar specialization on `ℂ`: for complex scalars `a, b` with `‖a‖ < 1` and `‖b‖ < 1`,
the Stein series of the scalar multiplication operators `a • id`, `b • id`, and `c • id` equals
`(c * (1 - a * b)⁻¹) • id`. -/
theorem steinSeries_smul_id_complex {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (c : ℂ) :
    steinSeries (a • ContinuousLinearMap.id ℂ ℂ) (b • ContinuousLinearMap.id ℂ ℂ)
      (c • ContinuousLinearMap.id ℂ ℂ) =
      (c * (1 - a * b)⁻¹) • ContinuousLinearMap.id ℂ ℂ := by
  have hspec : ∀ z : ℂ, ‖z‖ < 1 →
      spectrum ℂ (z • ContinuousLinearMap.id ℂ ℂ) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz w hw
    have hw' : w = z := by
      have : w ∈ spectrum ℂ (algebraMap ℂ (ℂ →L[ℂ] ℂ) z) := by
        simpa only [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def] using hw
      simpa only [_root_.spectrum.scalar_eq, Set.mem_singleton_iff] using this
    simpa only [hw', Metric.mem_ball, dist_zero_right] using hz
  symm
  refine eq_steinSeries_of_sub_comp_eq (hspec a ha) (hspec b hb) ?_
  have hab : 1 - a * b ≠ 0 := by
    intro h0
    have hnorm : ‖a * b‖ = 1 := by
      have h1 : a * b = 1 := sub_eq_zero.mp h0 |>.symm
      rw [h1, norm_one]
    have hlt : ‖a * b‖ < 1 := by
      rw [norm_mul]
      calc
        ‖a‖ * ‖b‖ < 1 * 1 := mul_lt_mul'' ha hb (norm_nonneg a) (norm_nonneg b)
        _ = 1 := one_mul 1
    exact hlt.ne hnorm
  ext
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  field_simp [hab]

end Witness

end ContinuousLinearMap
