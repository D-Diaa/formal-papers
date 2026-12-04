module

public import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Basic

import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.ChiarenzaFrasca
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
# Pointwise Hedberg–Morrey Inequality, Adams's Theorem, and Power-Law Witnesses

This module establishes the pointwise Hedberg–Morrey inequality controlling `TauCeti.rieszPotential`
by a geometric mean of `TauCeti.maximalFunction` and `MeasureTheory.eMorreySeminorm`, deduces
Adams's fractional integral theorem for both `TauCeti.rieszPotential` and
`MeasureTheory.fractionalMaximalFunction` on Morrey spaces under the scaling
`q⁻¹ = p⁻¹ - α / (finrank ℝ E - lam)`, and provides nontrivial positive and negative power-law
witnesses on `ℝ` (`|x| ^ (-1 / 4) ∈ ℳ^{2, 1 / 2}(ℝ) \ L^2(ℝ)` and `|x| ^ (-1) ∉ ℳ^{2, 1 / 2}(ℝ)`).

## Main declarations

* `MeasureTheory.exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eMorreySeminorm_rpow`:
  pointwise Hedberg–Morrey inequality for `TauCeti.rieszPotential`.
* `MeasureTheory.eMorreySeminorm_fractionalMaximalFunction_le_rieszPotential`: Morrey domination of
  `fractionalMaximalFunction` by `TauCeti.rieszPotential`.
* `MeasureTheory.exists_eMorreySeminorm_rieszPotential_le`,
  `MeasureTheory.exists_eMorreySeminorm_fractionalMaximalFunction_le`: Adams's fractional integral
  theorem for Riesz potentials and fractional maximal operators on Morrey spaces.
* `MeasureTheory.MemMorrey.rieszPotential`, `MeasureTheory.MemMorrey.fractionalMaximalFunction`:
  `MemMorrey` mapping properties under Adams's scaling.
* `MeasureTheory.memMorrey_abs_rpow_neg_quarter_and_not_memLp`,
  `MeasureTheory.not_memMorrey_abs_rpow_neg_one`: nontrivial positive and negative power-law
  witnesses on `ℝ`.
-/

@[expose] public section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Pointwise Hedberg–Morrey Inequality and Adams's Fractional Integral Theorem
(`thm:ha-chiarenza-frasca-adams`) -/

section Adams

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ENorm F]

/-- Dyadic shell decomposition of `TauCeti.rieszPotential` around `x` at splitting scale `R > 0`. -/
private lemma rieszPotential_le_tsum_shells [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : α ≤ finrank ℝ E) (f : E → F) (x : E) {R : ℝ} (hR : 0 < R) :
    TauCeti.rieszPotential μ α f x ≤
      ∑' k : ℤ, ENNReal.ofReal ((R * 2 ^ k) ^ (α - finrank ℝ E)) *
        ∫⁻ y in ball x (2 * (R * 2 ^ k)), ‖f y‖ₑ ∂μ := by
  have hnull : ({x}ᶜ : Set E) =ᵐ[μ] univ := by simp [ae_eq_univ, measure_singleton]
  have hshell (r : ℝ) (hr : 0 < r) :
      ∫⁻ y in ball x (2 * r) \ ball x r, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ ≤
        ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ := by
    refine (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_).trans
      ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le
        (mul_le_mul_right (lintegral_mono_set sdiff_subset) _))
    have hy' : r ≤ ‖x - y‖ := by simpa [mem_ball', dist_eq_norm, norm_sub_rev] using hy.2
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hr.trans_le hy')]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr hy' (sub_nonpos.mpr hα))
  calc TauCeti.rieszPotential μ α f x
    _ = ∫⁻ y in {x}ᶜ, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ := by
        rw [setLIntegral_congr hnull, setLIntegral_univ, TauCeti.rieszPotential_def]
    _ ≤ ∫⁻ y in ⋃ k : ℤ, ball x (2 * (R * 2 ^ k)) \ ball x (R * 2 ^ k),
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ :=
        lintegral_mono_set (by
          rw [← closedBall_zero, ← Metric.iUnion_ball_diff_ball_mul_zpow x hR one_lt_two]
          exact (iUnion_congr fun k ↦ by
            rw [zpow_add_one₀ two_ne_zero, ← mul_assoc, mul_comm _ (2 : ℝ)]).subset)
    _ ≤ ∑' k : ℤ, ∫⁻ y in ball x (2 * (R * 2 ^ k)) \ ball x (R * 2 ^ k),
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ := lintegral_iUnion_le _ _
    _ ≤ _ := tsum_le_tsum fun k ↦ hshell _ (mul_pos hR (zpow_pos two_pos k))

/-- Two-scale dyadic Hedberg–Morrey bound for `TauCeti.rieszPotential` at splitting radius
`R > 0`. -/
private lemma rieszPotential_le_add_morrey [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {α p lam : ℝ} (hαn : α ≤ finrank ℝ E) (hp : 1 ≤ p) (f : E → F) (x : E) {R : ℝ} (hR : 0 < R) :
    TauCeti.rieszPotential μ α f x ≤
      (ENNReal.ofReal (2 ^ (finrank ℝ E : ℝ)) * μ (ball (0 : E) 1) *
        (ENNReal.ofReal (2 ^ α)⁻¹ * (1 - ENNReal.ofReal (2 ^ α)⁻¹)⁻¹)) *
          ENNReal.ofReal (R ^ α) * TauCeti.maximalFunction μ f x +
      (μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
        ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) - lam) / p)) *
          (1 - ENNReal.ofReal (2 ^ (α - ((finrank ℝ E : ℝ) - lam) / p)))⁻¹) *
            ENNReal.ofReal (R ^ (α - ((finrank ℝ E : ℝ) - lam) / p)) *
              eMorreySeminorm μ p lam f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set s : ℝ := n - lam
  set M := TauCeti.maximalFunction μ f x
  set N := eMorreySeminorm μ p lam f
  let g : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((R * 2 ^ k) ^ (α - n)) *
    ∫⁻ y in ball x (2 * (R * 2 ^ k)), ‖f y‖ₑ ∂μ
  have hpow (c ex : ℝ) (hc : 0 ≤ c) (k : ℤ) : ENNReal.ofReal (c * (R * 2 ^ k) ^ ex) =
      ENNReal.ofReal c * ENNReal.ofReal (R ^ ex) * ENNReal.ofReal ((2 ^ ex) ^ k) := by
    rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_intCast_mul (by norm_num),
      mul_comm (k : ℝ), Real.rpow_mul_intCast (by norm_num), ← mul_assoc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc]
  have hnear (m : ℕ) : g (-(m + 1)) ≤
      ENNReal.ofReal (2 ^ n) * μ (ball (0 : E) 1) * ENNReal.ofReal (R ^ α) * M *
        ENNReal.ofReal (2 ^ α)⁻¹ ^ (m + 1) := by
    let rm : ℝ := R * 2 ^ (-(m + 1 : ℤ))
    have hrm : 0 < rm := by positivity
    have h1 : g (-(m + 1)) ≤ ENNReal.ofReal (2 ^ n * rm ^ α) * μ (ball (0 : E) 1) * M := by
      dsimp only [g]
      calc ENNReal.ofReal (rm ^ (α - n)) * ∫⁻ y in ball x (2 * rm), ‖f y‖ₑ ∂μ
        _ ≤ ENNReal.ofReal (rm ^ (α - n)) * (μ (ball x (2 * rm)) * M) :=
            mul_le_mul_right (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
              (by positivity) measure_ball_lt_top.ne) _
        _ = ENNReal.ofReal (2 ^ n * rm ^ α) * μ (ball (0 : E) 1) * M := by
            rw [μ.addHaar_ball x (by positivity), ← Real.rpow_natCast (2 * rm),
              ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              Real.mul_rpow zero_le_two hrm.le]
            congr 3; rw [mul_left_comm, ← Real.rpow_add hrm]; congr 1; dsimp only [n]; ring_nf
    refine h1.trans_eq ?_
    rw [hpow (2 ^ n) α (Real.rpow_nonneg zero_le_two _) (-(m + 1 : ℤ)), zpow_neg, ← inv_zpow,
      ← Nat.cast_add_one, zpow_natCast,
      ENNReal.ofReal_pow (inv_nonneg.mpr (Real.rpow_nonneg zero_le_two _))]
    ring
  have hfar (m : ℕ) : g m ≤
      μ (closedBall (0 : E) 1) ^ (1 - 1 / p) * ENNReal.ofReal (2 ^ (n - s / p)) *
        ENNReal.ofReal (R ^ (α - s / p)) * N * ENNReal.ofReal (2 ^ (α - s / p)) ^ m := by
    let rm : ℝ := R * 2 ^ (m : ℤ)
    have hrm : 0 < rm := by positivity
    have h1 : g m ≤ μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
        ENNReal.ofReal (2 ^ (n - s / p) * rm ^ (α - s / p)) * N := by
      dsimp only [g]
      calc ENNReal.ofReal (rm ^ (α - n)) * ∫⁻ y in ball x (2 * rm), ‖f y‖ₑ ∂μ
        _ ≤ ENNReal.ofReal (rm ^ (α - n)) *
              (μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
                ENNReal.ofReal ((2 * rm) ^ (n - s / p)) * N) :=
            mul_le_mul_right ((lintegral_mono_set ball_subset_closedBall).trans
              (setLIntegral_closedBall_le_morrey μ hp f x (by positivity))) _
        _ = μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
              ENNReal.ofReal (2 ^ (n - s / p) * rm ^ (α - s / p)) * N := by
            have hre : ENNReal.ofReal (rm ^ (α - n)) * ENNReal.ofReal ((2 * rm) ^ (n - s / p)) =
                ENNReal.ofReal (2 ^ (n - s / p) * rm ^ (α - s / p)) := by
              rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hrm.le,
                mul_left_comm, ← Real.rpow_add hrm]
              congr 2; ring_nf
            calc ENNReal.ofReal (rm ^ (α - n)) *
                  (μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
                    ENNReal.ofReal ((2 * rm) ^ (n - s / p)) * N)
              _ = μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
                    (ENNReal.ofReal (rm ^ (α - n)) *
                      ENNReal.ofReal ((2 * rm) ^ (n - s / p))) * N := by ring
              _ = _ := by rw [hre]
    refine h1.trans_eq ?_
    rw [hpow (2 ^ (n - s / p)) (α - s / p) (Real.rpow_nonneg zero_le_two _) (m : ℤ), zpow_natCast,
      ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_two _)]
    ring
  calc TauCeti.rieszPotential μ α f x
    _ ≤ ∑' k : ℤ, g k := rieszPotential_le_tsum_shells μ hαn f x hR
    _ = ∑' m : ℕ, g m + ∑' m : ℕ, g (-(m + 1)) := by
        rw [← tsum_nat_add_neg_add_one CompleteLattice.summable, Summable.tsum_add
          CompleteLattice.summable CompleteLattice.summable]
    _ ≤ ∑' m : ℕ, μ (closedBall (0 : E) 1) ^ (1 - 1 / p) * ENNReal.ofReal (2 ^ (n - s / p)) *
            ENNReal.ofReal (R ^ (α - s / p)) * N * ENNReal.ofReal (2 ^ (α - s / p)) ^ m +
          ∑' m : ℕ, ENNReal.ofReal (2 ^ n) * μ (ball (0 : E) 1) * ENNReal.ofReal (R ^ α) * M *
            ENNReal.ofReal (2 ^ α)⁻¹ ^ (m + 1) :=
        add_le_add (tsum_le_tsum hfar) (tsum_le_tsum hnear)
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.tsum_geometric_add_one, add_comm]
        ring

/-- **Pointwise Hedberg–Morrey inequality**: for `0 < α`, `1 ≤ p`, `0 ≤ lam < finrank ℝ E`, and
`α * p < finrank ℝ E - lam`, there exists `C > 0` such that
`I_α f(x) ≤ C * (M_μ f(x)) ^ (1 - θ) * ‖f‖_{ℳ^{p, λ}} ^ θ` with `θ = α * p / (finrank ℝ E - lam)`
for every `f : E → F` and `x : E`. -/
theorem exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eMorreySeminorm_rpow
    (μ : Measure E) [μ.IsAddHaarMeasure] {α p lam : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hlam₀ : 0 ≤ lam) (hlam : lam < finrank ℝ E)
    (hαp : α * p < finrank ℝ E - lam) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : E → F) (x : E),
      TauCeti.rieszPotential μ α f x ≤
        C * TauCeti.maximalFunction μ f x ^ (1 - α * p / (finrank ℝ E - lam)) *
          eMorreySeminorm μ p lam f ^ (α * p / (finrank ℝ E - lam)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : (0 : ℝ) < finrank ℝ E := lt_of_le_of_lt hlam₀ hlam
  have : Nontrivial E := Module.finrank_pos_iff.mp (by exact_mod_cast hn_pos)
  set n : ℝ := (finrank ℝ E : ℝ)
  set s : ℝ := n - lam
  have hs_pos : 0 < s := sub_pos.mpr hlam
  set θ : ℝ := α * p / s
  have hθ₀ : 0 < θ := div_pos (mul_pos hα hp0) hs_pos
  have hθ₁ : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hs_pos).mpr hαp)
  have hαn : α ≤ n := by linarith [le_mul_of_one_le_right hα.le hp]
  have hβ_neg : α - s / p < 0 := by rw [sub_neg, lt_div_iff₀ hp0]; exact hαp
  let C_near : ℝ≥0∞ := ENNReal.ofReal (2 ^ n) * μ (ball (0 : E) 1) *
    (ENNReal.ofReal (2 ^ α)⁻¹ * (1 - ENNReal.ofReal (2 ^ α)⁻¹)⁻¹)
  let C_far : ℝ≥0∞ := μ (closedBall (0 : E) 1) ^ (1 - 1 / p) *
    ENNReal.ofReal (2 ^ (n - s / p)) * (1 - ENNReal.ofReal (2 ^ (α - s / p)))⁻¹
  let C₀ : ℝ≥0∞ := C_near + C_far
  have hρ : ENNReal.ofReal (2 ^ α)⁻¹ < 1 :=
    ENNReal.ofReal_lt_one.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hα))
  have hσ : ENNReal.ofReal (2 ^ (α - s / p)) < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβ_neg)
  have hC₀_ne0 : C₀ ≠ 0 := fun h ↦ by
    have h1 := (add_eq_zero.mp h).1
    refine mul_ne_zero (mul_ne_zero (by positivity) (measure_ball_pos μ 0 one_pos).ne')
      (mul_ne_zero (by positivity) (ENNReal.inv_ne_zero.mpr ?_)) h1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hC₀_top : C₀ ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne')),
     ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hp hp0.le))
        measure_closedBall_lt_top.ne) ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hσ).ne')⟩
  refine ⟨C₀.toNNReal, ENNReal.toNNReal_pos hC₀_ne0 hC₀_top, fun f x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC₀_top]
  set M := TauCeti.maximalFunction μ f x
  set N := eMorreySeminorm μ p lam f
  have hsplit_R (R : ℝ) (hR : 0 < R) :
      TauCeti.rieszPotential μ α f x ≤
        C_near * ENNReal.ofReal (R ^ α) * M + C_far * ENNReal.ofReal (R ^ (α - s / p)) * N :=
    rieszPotential_le_add_morrey μ hαn hp f x hR
  rcases eq_or_ne M 0 with hM₀ | hM₀
  · have hzero : TauCeti.rieszPotential μ α f x = 0 := by
      refine le_antisymm ((rieszPotential_le_tsum_shells μ hαn f x one_pos).trans ?_) zero_le
      refine (tsum_eq_zero_iff.mpr fun k ↦ ?_).le
      have h2k : (0 : ℝ) < 2 * (1 * (2 : ℝ) ^ k) :=
        mul_pos two_pos (mul_pos one_pos (zpow_pos two_pos k))
      have hb : ∫⁻ y in ball x (2 * (1 * 2 ^ k)), ‖f y‖ₑ ∂μ = 0 :=
        le_antisymm ((TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction h2k
          measure_ball_lt_top.ne).trans_eq (by change _ * M = 0; rw [hM₀, mul_zero])) zero_le
      rw [hb, mul_zero]
    rw [hzero]; exact zero_le
  have hMθ_ne0 : M ^ (1 - θ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hM₀ h; linarith]
  rcases eq_or_ne N ∞ with hNt | hNt
  · rw [hNt, ENNReal.top_rpow_of_pos hθ₀, ENNReal.mul_top (mul_ne_zero hC₀_ne0 hMθ_ne0)]
    exact le_top
  rcases eq_or_ne N 0 with hN₀ | hN₀
  · have hM_zero : M = 0 := by
      refine le_antisymm (TauCeti.maximalFunction_le fun r hr ↦ ?_) zero_le
      have hint0 : ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ = 0 :=
        le_antisymm (((lintegral_mono_set ball_subset_closedBall).trans
          (setLIntegral_closedBall_le_morrey μ hp f x hr)).trans_eq
            (by change _ * N = 0; rw [hN₀, mul_zero])) zero_le
      simp [setLAverage_eq, hint0]
    exact (hM₀ hM_zero).elim
  rcases eq_or_ne M ∞ with hMt | hMt
  · have hNθ_ne0 : N ^ θ ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hN₀ h; linarith]
    rw [hMt, ENNReal.top_rpow_of_pos hθ₁, ENNReal.mul_top hC₀_ne0, ENNReal.top_mul hNθ_ne0]
    exact le_top
  have ha : 0 < M.toReal := ENNReal.toReal_pos hM₀ hMt
  have hb : 0 < N.toReal := ENNReal.toReal_pos hN₀ hNt
  have hval : ENNReal.ofReal ((N.toReal / M.toReal) ^ θ * M.toReal) = M ^ (1 - θ) * N ^ θ := by
    have : (N.toReal / M.toReal) ^ θ * M.toReal = M.toReal ^ (1 - θ) * N.toReal ^ θ := by
      rw [Real.div_rpow hb.le ha.le, Real.rpow_sub ha, Real.rpow_one]; field_simp
    rw [this, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ha.le hθ₁.le,
      ← ENNReal.ofReal_rpow_of_nonneg hb.le hθ₀.le, ENNReal.ofReal_toReal hMt,
      ENNReal.ofReal_toReal hNt]
  let R : ℝ := (N.toReal / M.toReal) ^ (p / s)
  have hR₀ : 0 < R := by positivity
  have hnear_opt : ENNReal.ofReal (R ^ α) * M = M ^ (1 - θ) * N ^ θ := by
    rw [← hval, ← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal ha.le, ← Real.rpow_mul (by positivity)]
    congr 3; dsimp only [θ]; ring
  have hfar_opt : ENNReal.ofReal (R ^ (α - s / p)) * N = M ^ (1 - θ) * N ^ θ := by
    rw [← hval, ← ENNReal.ofReal_toReal hNt, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal hb.le, ← Real.rpow_mul (by positivity)]
    have hexp : p / s * (α - s / p) = θ - 1 := by dsimp only [θ]; field_simp
    rw [hexp, Real.rpow_sub_one (by positivity)]
    congr 1; field_simp
  calc TauCeti.rieszPotential μ α f x
    _ ≤ C_near * ENNReal.ofReal (R ^ α) * M + C_far * ENNReal.ofReal (R ^ (α - s / p)) * N :=
        hsplit_R R hR₀
    _ = C₀ * M ^ (1 - θ) * N ^ θ := by
        rw [mul_assoc C_near, hnear_opt, mul_assoc C_far, hfar_opt]; dsimp only [C₀]; ring

/-- Morrey domination of `fractionalMaximalFunction` by `TauCeti.rieszPotential`:
`‖M_{μ, α} f‖_{ℳ^{q, λ}} ≤ (μ (ball 0 1))⁻¹ * ‖I_α f‖_{ℳ^{q, λ}}`. -/
theorem eMorreySeminorm_fractionalMaximalFunction_le_rieszPotential
    (μ : Measure E) [μ.IsAddHaarMeasure] {α q : ℝ} (hα : α ≤ finrank ℝ E) (hq : 0 < q)
    (lam : ℝ) (f : E → F) :
    eMorreySeminorm μ q lam (fractionalMaximalFunction μ α f) ≤
      (μ (ball (0 : E) 1))⁻¹ * eMorreySeminorm μ q lam (TauCeti.rieszPotential μ α f) := by
  have hinv_nn : (μ (ball (0 : E) 1))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (measure_ball_pos μ 0 one_pos).ne'
  let c : ℝ≥0 := ((μ (ball (0 : E) 1))⁻¹).toNNReal
  have hc_enorm : ‖c‖ₑ = (μ (ball (0 : E) 1))⁻¹ := ENNReal.coe_toNNReal hinv_nn
  calc eMorreySeminorm μ q lam (fractionalMaximalFunction μ α f)
    _ ≤ eMorreySeminorm μ q lam (c • TauCeti.rieszPotential μ α f) :=
        eMorreySeminorm_mono_ae hq (.of_forall fun x ↦ by
          rw [Pi.smul_apply, eNorm_smul, eNorm_eq_self, hc_enorm]
          exact fractionalMaximalFunction_le_rieszPotential μ hα f x)
    _ = (μ (ball (0 : E) 1))⁻¹ * eMorreySeminorm μ q lam (TauCeti.rieszPotential μ α f) := by
        rw [eMorreySeminorm_const_smul hq, hc_enorm]

/-- **Adams's fractional integral theorem on Morrey spaces**: for `0 < α`, `1 < p`,
`0 ≤ lam < finrank ℝ E`, `α * p < finrank ℝ E - lam`, and `q⁻¹ = p⁻¹ - α / (finrank ℝ E - lam)`,
there exists `K` such that `‖I_α f‖_{ℳ^{q, λ}} ≤ K * ‖f‖_{ℳ^{p, λ}}` for every `f` with
`AEMeasurable (‖f ·‖ₑ) μ`. -/
theorem exists_eMorreySeminorm_rieszPotential_le
    (μ : Measure E) [μ.IsAddHaarMeasure] {α p q lam : ℝ} (hα : 0 < α) (hp : 1 < p)
    (hlam₀ : 0 ≤ lam) (hlam : lam < finrank ℝ E) (hαp : α * p < finrank ℝ E - lam)
    (hpq : q⁻¹ = p⁻¹ - α / (finrank ℝ E - lam)) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ {f : E → F}, AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      eMorreySeminorm μ q lam (TauCeti.rieszPotential μ α f) ≤
        K * eMorreySeminorm μ p lam f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn_pos : (0 : ℝ) < finrank ℝ E := lt_of_le_of_lt hlam₀ hlam
  have : Nontrivial E := Module.finrank_pos_iff.mp (by exact_mod_cast hn_pos)
  set s : ℝ := (finrank ℝ E : ℝ) - lam
  have hs_pos : 0 < s := sub_pos.mpr hlam
  set θ : ℝ := α * p / s
  have hθ₀ : 0 < θ := div_pos (mul_pos hα hp0) hs_pos
  have hθ₁ : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hs_pos).mpr hαp)
  have hqinv_eq : q⁻¹ = (1 - θ) / p := by rw [hpq]; dsimp only [θ]; field_simp
  have hq_pos : 0 < q := inv_pos.mp (hqinv_eq ▸ div_pos hθ₁ hp0)
  have hqp : (1 - θ) * q = p := by
    have h1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq_pos.ne'
    rw [hqinv_eq] at h1
    calc (1 - θ) * q = q * ((1 - θ) / p) * p := by field_simp
      _ = p := by rw [h1, one_mul]
  obtain ⟨C₁, -, hC₁⟩ := exists_rieszPotential_le_mul_maximalFunction_rpow_mul_eMorreySeminorm_rpow
    (F := F) μ hα hp.le hlam₀ hlam hαp
  obtain ⟨C₂, -, hC₂⟩ := exists_eMorreySeminorm_maximalFunction_le (F := F) μ hp hlam
  let K : ℝ≥0 := (C₁ + 1) * (C₂ + 1) ^ (1 - θ)
  have hK_nn_pos : 0 < K := mul_pos (add_pos_of_nonneg_of_pos C₁.coe_nonneg one_pos)
    (NNReal.rpow_pos (add_pos_of_nonneg_of_pos C₂.coe_nonneg one_pos))
  have hK_pos : 0 < (K : ℝ≥0∞) := ENNReal.coe_pos.mpr hK_nn_pos
  refine ⟨K, hK_nn_pos, fun {f} hf ↦ ?_⟩
  set N := eMorreySeminorm μ p lam f
  rcases eq_or_ne N ∞ with hNt | hNt
  · rw [hNt, ENNReal.mul_top hK_pos.ne']; exact le_top
  have hCF : eMorreySeminorm μ p lam (TauCeti.maximalFunction μ f) ≤ (C₂ + 1 : ℝ≥0) * N :=
    ((hC₂ hf).1.trans (hC₂ hf).2).trans
      (mul_le_mul_left (by exact_mod_cast le_add_of_nonneg_right zero_le_one) _)
  rw [← ENNReal.rpow_le_rpow_iff hq_pos, eMorreySeminorm_rpow_eq hq_pos]
  refine eMorreySeminormPow_le_iff.mpr fun x₀ r hr ↦ ?_
  have hpt : ∀ y : E, ‖TauCeti.rieszPotential μ α f y‖ₑ ^ q ≤
      (((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * N ^ θ) ^ q * ‖TauCeti.maximalFunction μ f y‖ₑ ^ p := fun y ↦ by
    simp only [eNorm_eq_self]
    have hC₁_le : (C₁ : ℝ≥0∞) ≤ ((C₁ + 1 : ℝ≥0) : ℝ≥0∞) :=
      by exact_mod_cast le_add_of_nonneg_right zero_le_one
    refine (ENNReal.rpow_le_rpow ((hC₁ f y).trans
      (mul_le_mul_left (mul_le_mul_left hC₁_le _) _)) hq_pos.le).trans_eq ?_
    rw [show (((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * TauCeti.maximalFunction μ f y ^ (1 - θ) * N ^ θ) =
      (((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * N ^ θ) * TauCeti.maximalFunction μ f y ^ (1 - θ) by ring,
      ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, hqp]
  have hconst_top : (((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * N ^ θ) ^ q ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hq_pos.le
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ₀.le hNt))
  calc ENNReal.ofReal (r ^ (-lam)) *
        ∫⁻ y in closedBall x₀ r, ‖TauCeti.rieszPotential μ α f y‖ₑ ^ q ∂μ
    _ ≤ ENNReal.ofReal (r ^ (-lam)) *
          ((((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * N ^ θ) ^ q *
            ∫⁻ y in closedBall x₀ r, ‖TauCeti.maximalFunction μ f y‖ₑ ^ p ∂μ) :=
        mul_le_mul_right ((lintegral_mono hpt).trans_eq
          (lintegral_const_mul' _ _ hconst_top)) _
    _ = (((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * N ^ θ) ^ q *
          (ENNReal.ofReal (r ^ (-lam)) *
            ∫⁻ y in closedBall x₀ r, ‖TauCeti.maximalFunction μ f y‖ₑ ^ p ∂μ) :=
        mul_left_comm _ _ _
    _ ≤ (((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * N ^ θ) ^ q *
          eMorreySeminormPow μ p lam (TauCeti.maximalFunction μ f) :=
        mul_le_mul_right (le_eMorreySeminormPow x₀ hr) _
    _ ≤ (((C₁ + 1 : ℝ≥0) : ℝ≥0∞) * N ^ θ) ^ q * (((C₂ + 1 : ℝ≥0) : ℝ≥0∞) * N) ^ p := by
        rw [← eMorreySeminorm_rpow_eq hp0]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow hCF hp0.le) _
    _ = ((K : ℝ≥0∞) * N) ^ q := by
        have hK_rpow : ((K : ℝ≥0∞) ^ q) =
            ((C₁ + 1 : ℝ≥0) : ℝ≥0∞) ^ q * ((C₂ + 1 : ℝ≥0) : ℝ≥0∞) ^ p := by
          dsimp only [K]
          rw [ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
          congr 1
          rw [ENNReal.coe_rpow_of_nonneg _ hθ₁.le, ← ENNReal.rpow_mul, hqp]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, hK_rpow, ← ENNReal.rpow_mul]
        have hN_pow : N ^ (θ * q) * N ^ p = N ^ q := by
          have hexp : θ * q + p = q := by linarith [hqp]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hθ₀.le hq_pos.le) hp0.le, hexp]
        calc ((C₁ + 1 : ℝ≥0) : ℝ≥0∞) ^ q * N ^ (θ * q) *
              (((C₂ + 1 : ℝ≥0) : ℝ≥0∞) ^ p * N ^ p)
          _ = ((C₁ + 1 : ℝ≥0) : ℝ≥0∞) ^ q * ((C₂ + 1 : ℝ≥0) : ℝ≥0∞) ^ p *
                (N ^ (θ * q) * N ^ p) := by ring
          _ = _ := by rw [hN_pow]

private lemma adams_exponent_pos {α p q s : ℝ} (hp : 0 < p) (hs : 0 < s) (hαp : α * p < s)
    (hpq : q⁻¹ = p⁻¹ - α / s) : 0 < q := by
  have hqinv : q⁻¹ = (1 - α * p / s) / p := by rw [hpq]; field_simp
  exact inv_pos.mp (hqinv ▸ div_pos (sub_pos.mpr ((div_lt_one hs).mpr hαp)) hp)

/-- **Adams's theorem for `fractionalMaximalFunction` on Morrey spaces**: under the Adams scaling
`q⁻¹ = p⁻¹ - α / (finrank ℝ E - lam)` (`0 < α`, `1 < p`, `0 ≤ lam < finrank ℝ E`,
`α * p < finrank ℝ E - lam`), both `(μ (ball 0 1))⁻¹ * ‖I_α f‖_{ℳ^{q, λ}}` and
`‖M_{μ, α} f‖_{ℳ^{q, λ}}` are bounded by `K * ‖f‖_{ℳ^{p, λ}}`. -/
theorem exists_eMorreySeminorm_fractionalMaximalFunction_le
    (μ : Measure E) [μ.IsAddHaarMeasure] {α p q lam : ℝ} (hα : 0 < α) (hp : 1 < p)
    (hlam₀ : 0 ≤ lam) (hlam : lam < finrank ℝ E) (hαp : α * p < finrank ℝ E - lam)
    (hpq : q⁻¹ = p⁻¹ - α / (finrank ℝ E - lam)) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ {f : E → F}, AEMeasurable (fun y ↦ ‖f y‖ₑ) μ →
      eMorreySeminorm μ q lam (fractionalMaximalFunction μ α f) ≤
        (μ (ball (0 : E) 1))⁻¹ * eMorreySeminorm μ q lam (TauCeti.rieszPotential μ α f) ∧
      (μ (ball (0 : E) 1))⁻¹ * eMorreySeminorm μ q lam (TauCeti.rieszPotential μ α f) ≤
        K * eMorreySeminorm μ p lam f := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (by exact_mod_cast lt_of_le_of_lt hlam₀ hlam)
  have hq_pos : 0 < q := adams_exponent_pos (zero_lt_one.trans hp) (sub_pos.mpr hlam) hαp hpq
  have hαn : α ≤ finrank ℝ E := by linarith [le_mul_of_one_le_right hα.le hp.le]
  obtain ⟨K₀, hK₀_pos, hK₀⟩ :=
    exists_eMorreySeminorm_rieszPotential_le (F := F) μ hα hp hlam₀ hlam hαp hpq
  have hinv_nn : (μ (ball (0 : E) 1))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (measure_ball_pos μ 0 one_pos).ne'
  have hinv_pos : 0 < ((μ (ball (0 : E) 1))⁻¹).toNNReal :=
    ENNReal.toNNReal_pos (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne) hinv_nn
  refine ⟨((μ (ball (0 : E) 1))⁻¹).toNNReal * K₀, mul_pos hinv_pos hK₀_pos, fun {f} hf ↦
    ⟨eMorreySeminorm_fractionalMaximalFunction_le_rieszPotential μ hαn hq_pos lam f, ?_⟩⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hinv_nn, mul_assoc]
  exact mul_le_mul_right (hK₀ hf) _

/-- If `f ∈ ℳ^{p, λ}(E, G; μ)` under Adams's hypotheses, then the real-valued Riesz potential
`x ↦ (I_α f x).toReal` belongs to `ℳ^{q, λ}(E, ℝ; μ)`. -/
theorem MemMorrey.rieszPotential {G : Type*} [NormedAddCommGroup G] {μ : Measure E}
    [μ.IsAddHaarMeasure] {α p q lam : ℝ} (hα : 0 < α) (hp : 1 < p) (hlam₀ : 0 ≤ lam)
    (hlam : lam < finrank ℝ E) (hαp : α * p < finrank ℝ E - lam)
    (hpq : q⁻¹ = p⁻¹ - α / (finrank ℝ E - lam)) {f : E → G} (hf : MemMorrey μ p lam f) :
    MemMorrey μ q lam (fun x ↦ (TauCeti.rieszPotential μ α f x).toReal) := by
  have hq_pos : 0 < q := adams_exponent_pos (zero_lt_one.trans hp) (sub_pos.mpr hlam) hαp hpq
  obtain ⟨K, -, hK⟩ := exists_eMorreySeminorm_rieszPotential_le (F := G) μ hα hp hlam₀ hlam hαp hpq
  refine ⟨(TauCeti.aemeasurable_rieszPotential hf.1.eNorm).ennreal_toReal.aestronglyMeasurable,
    (eMorreySeminorm_mono_ae hq_pos (.of_forall fun x ↦ by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)).trans_lt
      ((hK hf.1.eNorm).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩

/-- If `f ∈ ℳ^{p, λ}(E, G; μ)` under Adams's hypotheses, then the real-valued centered fractional
maximal function `x ↦ (M_{μ, α} f x).toReal` belongs to `ℳ^{q, λ}(E, ℝ; μ)`. -/
theorem MemMorrey.fractionalMaximalFunction {G : Type*} [NormedAddCommGroup G] {μ : Measure E}
    [μ.IsAddHaarMeasure] {α p q lam : ℝ} (hα : 0 < α) (hp : 1 < p) (hlam₀ : 0 ≤ lam)
    (hlam : lam < finrank ℝ E) (hαp : α * p < finrank ℝ E - lam)
    (hpq : q⁻¹ = p⁻¹ - α / (finrank ℝ E - lam)) {f : E → G} (hf : MemMorrey μ p lam f) :
    MemMorrey μ q lam (fun x ↦ (MeasureTheory.fractionalMaximalFunction μ α f x).toReal) := by
  have hq_pos : 0 < q := adams_exponent_pos (zero_lt_one.trans hp) (sub_pos.mpr hlam) hαp hpq
  obtain ⟨K, -, hK⟩ := exists_eMorreySeminorm_fractionalMaximalFunction_le
    (F := G) μ hα hp hlam₀ hlam hαp hpq
  have hKf := hK hf.1.eNorm
  have hmeas := measurable_fractionalMaximalFunction_of_sFinite α hf.1.eNorm
  refine ⟨hmeas.ennreal_toReal.aestronglyMeasurable,
    (eMorreySeminorm_mono_ae hq_pos (.of_forall fun x ↦ by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le)).trans_lt
      ((hKf.1.trans hKf.2).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩

end Adams

/-! ### 2. Nontrivial Positive and Negative Power-Law Witnesses on `ℝ` -/

section Witnesses

/-- Positive non-`L^p` Morrey witness on `ℝ`: the power law `x ↦ |x| ^ (-1 / 4)` belongs to
`ℳ^{2, 1 / 2}(ℝ, ℝ; volume)` with `0 < eMorreySeminorm < ∞`, yet does not belong to `L^2(ℝ)`. -/
theorem memMorrey_abs_rpow_neg_quarter_and_not_memLp :
    MemMorrey volume 2 (1 / 2) (fun x : ℝ ↦ |x| ^ (-(1 / 4 : ℝ))) ∧
    0 < eMorreySeminorm volume 2 (1 / 2) (fun x : ℝ ↦ |x| ^ (-(1 / 4 : ℝ))) ∧
    ¬ MemLp (fun x : ℝ ↦ |x| ^ (-(1 / 4 : ℝ))) 2 volume := by
  let f : ℝ → ℝ := fun x ↦ |x| ^ (-(1 / 4 : ℝ))
  have hf_meas : AEStronglyMeasurable f volume :=
    (measurable_norm.pow_const (-(1 / 4 : ℝ))).aestronglyMeasurable
  have hanti : Antitone (fun d : ℝ ↦ ENNReal.ofReal d ^ (-(1 / 2 : ℝ))) := fun a b hab ↦
    _root_.ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hab) (by norm_num)
  have hae_sq : ∀ᵐ y : ℝ ∂volume, ‖f y‖ₑ ^ (2 : ℝ) = ‖(0 : ℝ) - y‖ₑ ^ (-(1 / 2 : ℝ)) := by
    have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume := by simp [mem_ae_iff]
    filter_upwards [h0] with y hy
    have hy0 : 0 < |y| := abs_pos.mpr hy
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy0 _), ← Real.rpow_mul hy0.le,
      show -(1 / 4 : ℝ) * 2 = -(1 / 2 : ℝ) by norm_num,
      zero_sub, eNorm_neg, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hy0]
  have hpow_le : eMorreySeminormPow volume 2 (1 / 2) f ≤ 4 := by
    refine eMorreySeminormPow_le_iff.mpr fun x r hr ↦ ?_
    have hvol_eq : volume (closedBall x r) ≤ volume (closedBall (0 : ℝ) r) := by
      rw [Real.volume_closedBall, Real.volume_closedBall]
    have h1 : ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ y in closedBall x r, ENNReal.ofReal (dist 0 y) ^ (-(1 / 2 : ℝ)) ∂volume := by
      refine lintegral_congr_ae (ae_restrict_of_ae (hae_sq.mono fun y hy ↦ ?_))
      dsimp only
      rw [hy, dist_eq_norm, ofReal_norm]
    have h2 : ∫⁻ y in closedBall (0 : ℝ) r, ENNReal.ofReal (dist 0 y) ^ (-(1 / 2 : ℝ)) ∂volume =
        ENNReal.ofReal (4 * r ^ (1 / 2 : ℝ)) := by
      have hcongr : (∫⁻ y in closedBall (0 : ℝ) r,
          ENNReal.ofReal (dist 0 y) ^ (-(1 / 2 : ℝ)) ∂volume) =
            ∫⁻ y in closedBall (0 : ℝ) r, ‖(0 : ℝ) - y‖ₑ ^ (-(1 / 2 : ℝ)) ∂volume :=
        lintegral_congr fun y ↦ by rw [dist_eq_norm, ofReal_norm]
      rw [hcongr, TauCeti.setLIntegral_closedBall_enorm_sub_rpow (by simp; norm_num) hr.le 0]
      congr 1
      have hvol1 : volume.real (ball (0 : ℝ) 1) = 2 := by simp [Measure.real, Real.volume_ball]
      rw [finrank_self, Nat.cast_one, hvol1,
        show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num]
      ring
    calc ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ (2 : ℝ) ∂volume
      _ ≤ ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (4 * r ^ (1 / 2 : ℝ)) := by
          rw [h1, ← h2]
          exact mul_le_mul_right
            (TauCeti.setLIntegral_le_setLIntegral_closedBall_of_antitone hanti
              measurableSet_closedBall 0 hvol_eq) _
      _ = 4 := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hr,
            neg_add_cancel, Real.rpow_zero, mul_one, ENNReal.ofReal_ofNat]
  have hpow_pos : 0 < eMorreySeminormPow volume 2 (1 / 2) f := by
    have h1 := le_eMorreySeminormPow (μ := volume) (p := 2) (lam := 1 / 2) (f := f) 0 one_pos
    have hval : ∫⁻ y in closedBall (0 : ℝ) 1, ‖f y‖ₑ ^ (2 : ℝ) ∂volume = 4 := by
      rw [lintegral_congr_ae (ae_restrict_of_ae hae_sq),
        TauCeti.setLIntegral_closedBall_enorm_sub_rpow (by simp; norm_num) zero_le_one 0,
        finrank_self, Nat.cast_one, show volume.real (ball (0 : ℝ) 1) = 2 by
          simp [Measure.real, Real.volume_ball]]
      norm_num
    rw [Real.one_rpow, ENNReal.ofReal_one, one_mul, hval] at h1
    exact lt_of_lt_of_le (by norm_num) h1
  have h4_ne : eMorreySeminormPow volume 2 (1 / 2) f ≠ ∞ := (hpow_le.trans_lt (by norm_num)).ne
  refine ⟨⟨hf_meas, ENNReal.rpow_lt_top_of_nonneg (by positivity) h4_ne⟩,
    ENNReal.rpow_pos hpow_pos h4_ne, fun hlp ↦ ?_⟩
  have hint_compl :
      IntegrableOn (fun x : ℝ ↦ ‖x‖ ^ (-(1 / 2 : ℝ))) (closedBall (0 : ℝ) 1)ᶜ volume := by
    have hfin := hlp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
      hlp.aestronglyMeasurable] at hfin
    simp only [ENNReal.toReal_ofNat] at hfin
    have hlt_int : ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ) ∂volume < ∞ := by
      by_contra htop
      rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.top_rpow_of_pos (by norm_num)] at hfin
      exact lt_irrefl _ hfin
    refine ⟨(measurable_norm.pow_const _).aestronglyMeasurable,
      (lintegral_mono_ae (ae_restrict_of_ae ?_)).trans_lt
        ((setLIntegral_le_lintegral _ _).trans_lt hlt_int)⟩
    have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume := by simp [mem_ae_iff]
    filter_upwards [h0] with x hx
    have hx0 : 0 < |x| := abs_pos.mpr hx
    simp only [f, Real.norm_eq_abs, Real.eNorm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx0 _), ← Real.rpow_mul hx0.le]
    norm_num
  have hiff := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := ℝ) (mu := volume)
    (s := -(1 / 2 : ℝ)) one_pos).mp hint_compl
  rw [finrank_self, Nat.cast_one] at hiff; linarith

/-- Negative witness on `ℝ`: the stronger singularity `x ↦ |x| ^ (-1)` fails to belong to
`ℳ^{2, 1 / 2}(ℝ, ℝ; volume)`. -/
theorem not_memMorrey_abs_rpow_neg_one :
    ¬ MemMorrey volume 2 (1 / 2) (fun x : ℝ ↦ |x| ^ (-1 : ℝ)) := by
  intro hf
  have hpow_lt := hf.eMorreySeminormPow_lt_top two_pos
  have hb := (le_eMorreySeminormPow (μ := volume) (p := 2) (lam := 1 / 2)
    (f := fun x : ℝ ↦ |x| ^ (-1 : ℝ)) 0 one_pos).trans_lt hpow_lt
  simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at hb
  have hball_lt : ∫⁻ x in ball (0 : ℝ) 1, ‖‖x‖ ^ (-2 : ℝ)‖ₑ ∂volume < ∞ := by
    refine (lintegral_mono_ae (ae_restrict_of_ae ?_)).trans_lt
      ((lintegral_mono_set ball_subset_closedBall).trans_lt hb)
    have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume := by simp [mem_ae_iff]
    filter_upwards [h0] with x hx
    have hx0 : 0 < |x| := abs_pos.mpr hx
    simp only [Real.norm_eq_abs, Real.eNorm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx0 _), ← Real.rpow_mul hx0.le]
    norm_num
  have hint_ball : IntegrableOn (fun x : ℝ ↦ ‖x‖ ^ (-2 : ℝ)) (ball (0 : ℝ) 1) volume :=
    ⟨(measurable_norm.pow_const (-2 : ℝ)).aestronglyMeasurable, hball_lt⟩
  have hiff := (TauCeti.integrableOn_norm_rpow_ball_iff (E := ℝ) (mu := volume)
    (s := (-2 : ℝ)) one_pos).mp hint_ball
  rw [finrank_self, Nat.cast_one] at hiff; linarith

end Witnesses

end MeasureTheory
